import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2607348 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 109964048269376) (lf 286727) (lf 286727)) (lf 1532079) (lf 15906513101) (lf 2039929)) (node (lf 25840603766799) (lf 837769598330101906) (lf 1540282755446358038) (lf 3260709)) (node (lf 270359) (lf 139100905971885) (lf 53332690001999) (lf 3318163)) (node (lf 106113677893777) (lf 1630279) (lf 893035) (lf 92369580261406))) (node (node (node (lf 13221568645) (lf 15033983072) (lf 13221568645) (lf 13221568645)) (lf 8707709976289488437388) (lf 13893165199) (lf 14020088513050138345532)) (node (lf 82209907429036952849055752) (lf 105015642742935) (lf 123709622493385) (lf 3211569)) (node (lf 981886983952621714) (lf 12953575611) (lf 123709823844512) (lf 3482023)) (node (lf 12148088997) (lf 127008023109831) (lf 15906480301) (lf 12885426211))) (node (node (node (lf 13355901063) (lf 117661971955796) (lf 13355901063) (lf 13355901063)) (lf 16040452239) (lf 15101206729) (lf 8120967233)) (node (lf 434195) (lf 136352328220840) (lf 14698569883) (lf 3350935)) (node (lf 86441664369572614550765582) (lf 12953575601) (lf 13208364209916567371846) (lf 86871082516496)) (node (lf 127005338443943) (lf 119311039013063) (lf 130857723298000) (lf 116559507521576))) (node (node (node (lf 110510650499207) (lf 136354475212896) (lf 110510650499207) (lf 110510650499207)) (lf 12953460909) (lf 14698569875) (lf 3244303)) (node (lf 3691175943) (lf 68723570810925) (lf 139103053766869) (lf 3293515)) (node (lf 4362346527) (lf 1613893) (lf 1908967) (lf 10469269532)) (node (lf 97318121824421) (lf 876635) (lf 2056403) (lf 12080472116)))) (node (node (node (node (lf 1597573) (lf 126456722931776) (lf 1597573) (lf 1597573)) (lf 7315267629) (lf 8707854109071898083468) (lf 2056315)) (node (lf 113809185431687) (lf 1098981675319574692) (lf 119311441649815) (lf 3260711)) (node (lf 32437673631771) (lf 9298023808194401697948) (lf 12913153249393756454942) (lf 3514795)) (node (lf 864779649745649808) (lf 47833655336967) (lf 1941739) (lf 10603749406))) (node (node (node (lf 882795696314450053) (lf 1597547) (lf 882795696314450053) (lf 882795696314450053)) (lf 7449485359) (lf 53331750412361) (lf 1139548161054703804)) (node (lf 7674566190327676371080) (lf 16711606453) (lf 1008925627905638600) (lf 3391797)) (node (lf 121508719730843) (lf 12953575583) (lf 1859683) (lf 3375481)) (node (lf 11611185285) (lf 8486466154191170060422) (lf 16040911055) (lf 14362001443))) (node (node (node (lf 2751537159) (lf 15772319828) (lf 2751537159) (lf 2751537159)) (lf 35737416605737) (lf 8265082710607389065360) (lf 3227907)) (node (lf 696349) (lf 16845873339) (lf 53332555817045) (lf 3547567)) (node (lf 105014032031887) (lf 12953559201) (lf 128108608413863) (lf 100065222246416)) (node (lf 127005875364007) (lf 114912455598217) (lf 130857454665904) (lf 11275165736))) (node (node (node (lf 110512261111941) (lf 138553901154406) (lf 110512261111941) (lf 110512261111941)) (lf 12953460881) (lf 1531274456545771588) (lf 3277077)) (node (lf 47832446984211) (lf 106115557187741) (lf 139103322218709) (lf 3211601)) (node (lf 4362346525) (lf 11953868503918561476612) (lf 16712016103) (lf 105563585773596)) (node (lf 8560081976655523119240) (lf 1695939) (lf 1728691) (lf 12214362166)))) (node (node (node (node (lf 106662426886276) (lf 138551351017536) (lf 106662426886276) (lf 106662426886276)) (lf 11879686309) (lf 7449747535) (lf 2056411)) (node (lf 783713206245908614) (lf 1396149973036711974) (lf 118761685827734) (lf 3506473)) (node (lf 120407194837147) (lf 35738356244535) (lf 6510321745) (lf 3408231)) (node (lf 417827) (lf 98530627489893313900199942) (lf 2072813) (lf 117658348077086))) (node (node (node (lf 4764852231) (lf 16913031292) (lf 4764852231) (lf 4764852231)) (lf 11879702695) (lf 14027448521) (lf 2048238)) (node (lf 188435) (lf 12953493673) (lf 1117015867454554312) (lf 3408183)) (node (lf 8117414157133615939724) (lf 105015642808479) (lf 15906414757) (lf 3539321)) (node (lf 30239724216359) (lf 40136939708425) (lf 16040714415) (lf 16643981347))) (node (node (node (lf 4899020805) (lf 126458199326806) (lf 4899020805) (lf 4899020805)) (lf 11215908654132681343016) (lf 5704933395) (lf 3326211)) (node (lf 5704687645) (lf 12550824091) (lf 53332555767837) (lf 3342663)) (node (lf 855771900802187414) (lf 565315) (lf 1044962122311188646) (lf 109960827043856)) (node (lf 1035927981531652230) (lf 8560262138234951729288) (lf 811091) (lf 105565196386356))) (node (node (node (lf 1155085) (lf 138555109113976) (lf 1155085) (lf 1155085)) (lf 3959873587) (lf 1098999269854716114) (lf 3490073)) (node (lf 118208171532435) (lf 139100906021021) (lf 139103322218653) (lf 3359063)) (node (lf 6510092321) (lf 14295834821) (lf 1908937) (lf 116558702215196)) (node (lf 876589) (lf 1679437) (lf 16712114389) (lf 117659958689846)))) (node (node (node (node (lf 565253) (lf 14228676692) (lf 565253) (lf 565253)) (lf 11611185293) (lf 7449862223) (lf 8389615709)) (node (lf 82208726765350394861289480) (lf 11437260579116744491030) (lf 136903762043093) (lf 3244331)) (node (lf 837756402579759250) (lf 34638307647519) (lf 123709890961569) (lf 3211631)) (node (lf 29139809902597) (lf 113812943986823) (lf 16980484269) (lf 138549069316126))) (node (node (node (lf 13355786375) (lf 126457259802696) (lf 13355786375) (lf 13355786375)) (lf 11745419407) (lf 123709085556937) (lf 16779165886)) (node (lf 12013756563) (lf 105565331554472) (lf 8255168603) (lf 3309885)) (node (lf 52231030448159) (lf 7084410014100092207262) (lf 1099005867595432100) (lf 3391869)) (node (lf 56627600613383) (lf 12101532526851584983048) (lf 16040960209) (lf 105564391079976))) (node (node (node (lf 40134926016521) (lf 138552827412566) (lf 40134926016521) (lf 40134926016521)) (lf 12953460911) (lf 14698586323) (lf 3547567)) (node (lf 5838659603) (lf 68723570860085) (lf 105181121531399715726917660) (lf 3539273)) (node (lf 1318945) (lf 1614019) (lf 66527500755017) (lf 126453501706256)) (node (lf 10920940892388331929636) (lf 745549) (lf 2056437) (lf 116560312827956))) (node (node (lf 95118293049477) (lf 12550840499) (lf 1761367) (lf 3522847)) (node (lf 118209782210711) (lf 106115557073053) (lf 139103053652125) (lf 3539287)) (node (lf 123705863954589) (lf 117111747289221) (lf 15638012073) (lf 10469859356)) (node (lf 10994736881380318609442) (lf 5167947789) (lf 16980549813) (lf 136351656640566))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116561118134336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128655344124076) (lf 14832738501) (lf 25233924200)) (node (lf 9961593105863934074886) (lf 1482805) (lf 1540278906820018198) (lf 3309861)) (node (lf 188425) (lf 139100905971869) (lf 53332690001951) (lf 3342687)) (node (lf 123705863938193) (lf 47834058006599) (lf 909419) (lf 98966650126366))) (node (node (node (lf 11074117765) (lf 15435874371) (lf 11074117765) (lf 11074117765)) (lf 1433647) (lf 16040714383) (lf 139105067180221)) (node (lf 97316511015049) (lf 855784546461073558) (lf 136904298930389) (lf 3326257)) (node (lf 1286173) (lf 12953575607) (lf 123709823778976) (lf 3359091)) (node (lf 11342749829) (lf 127008023044231) (lf 1957999) (lf 1597475))) (node (node (node (lf 13356032135) (lf 123159530176596) (lf 13356032135) (lf 13356032135)) (lf 8781505959783715618958) (lf 123709085524113) (lf 3162371)) (node (lf 696339) (lf 4228358203) (lf 16846119067) (lf 3375425)) (node (lf 105014166282395) (lf 12953575585) (lf 13208364209916567371814) (lf 9663963152)) (node (lf 127005875314855) (lf 114912455614601) (lf 130857723297968) (lf 117659019165736))) (node (node (node (lf 110512261111943) (lf 138553498501216) (lf 110512261111943) (lf 110512261111943)) (lf 11879686289) (lf 8043744303020015894674) (lf 3293455)) (node (lf 5838659591) (lf 68723570810909) (lf 121510733455517) (lf 3342667)) (node (lf 6509830175) (lf 46734412161093) (lf 16712016103) (lf 92369446043676)) (node (lf 11879653543) (lf 12175328519692063703106) (lf 2056371) (lf 136351522422836)))) (node (node (node (node (lf 1204359) (lf 12885778496) (lf 1204359) (lf 1204359)) (lf 4094009381) (lf 1695823) (lf 2072827)) (node (lf 96217938927759) (lf 1499191) (lf 118761685926086) (lf 3375401)) (node (lf 10404369013426366930962) (lf 9298023808194401632412) (lf 1843297) (lf 3539297)) (node (lf 1008911880453079196) (lf 56629748359175) (lf 1958123) (lf 13087522846))) (node (node (node (lf 1105927) (lf 16643981379) (lf 1105927) (lf 1105927)) (lf 4228243495) (lf 53331750363153) (lf 1139548161054572732)) (node (lf 7674638256168252850316) (lf 12953510057) (lf 1117015867454570708) (lf 3473717)) (node (lf 846764701413228684) (lf 105015911309471) (lf 13060772241828601151522) (lf 3408249)) (node (lf 12148056197) (lf 8486466157489704943750) (lf 16040911023) (lf 15033172003))) (node (node (node (lf 4899020807) (lf 136353669906516) (lf 4899020807) (lf 4899020807)) (lf 26941055115281) (lf 1728595) (lf 3252619)) (node (lf 434181) (lf 12819325107) (lf 68725718605909) (lf 3178821)) (node (lf 105014031999119) (lf 12953460897) (lf 131407143297191) (lf 105562780467216)) (node (lf 127005875298439) (lf 119311039013001) (lf 129757943038128) (lf 136350717116456))) (node (node (node (lf 110512261177481) (lf 16643981419) (lf 110512261177481) (lf 110512261177481)) (lf 1466419) (lf 121510599237829) (lf 3375385)) (node (lf 47832447049751) (lf 139101174472891) (lf 123709890928797) (lf 3375445)) (node (lf 6509830173) (lf 117111747322053) (lf 15638257865) (lf 10469531676)) (node (lf 385069) (lf 1794255) (lf 1126034062429536434) (lf 13087719478)))) (node (node (node (node (lf 73733) (lf 13422362691) (lf 73733) (lf 73733)) (lf 12685025453) (lf 6375989319) (lf 2056379)) (node (lf 927837190414786694) (lf 1396149973036711958) (lf 118211594469526) (lf 3522857)) (node (lf 120407060603027) (lf 35738356211759) (lf 6510223393) (lf 3457383)) (node (lf 811043) (lf 98531217785703672605851654) (lf 1941709) (lf 123155906297886))) (node (node (node (lf 4765048839) (lf 116561655005256) (lf 4765048839) (lf 4765048839)) (lf 12819243183) (lf 15101206735) (lf 16779165886)) (node (lf 221203) (lf 16711688373) (lf 1794139) (lf 3473719)) (node (lf 990895282651873420) (lf 12819292335) (lf 1099008067021586628) (lf 3187075)) (node (lf 56628003282983) (lf 57729796874249) (lf 16040911055) (lf 16912449571))) (node (node (node (lf 40134925950981) (lf 14362173526) (lf 40134925950981) (lf 40134925950981)) (lf 11215908654132681342992) (lf 6107619411) (lf 3350935)) (node (lf 10182981059645553131524) (lf 16845856923) (lf 68725987057693) (lf 3375433)) (node (lf 855771900802187406) (lf 581699) (lf 1071984270166769830) (lf 116557896908816)) (node (lf 1384489) (lf 8560262142083443769480) (lf 811059) (lf 12080144436))) (node (node (lf 86321394720901) (lf 3691405331) (lf 1098997070630109380) (lf 3522841)) (node (lf 118209782145171) (lf 106115557138605) (lf 139103053717709) (lf 3408215)) (node (lf 87046201075363972919820304) (lf 117111478853765) (lf 1908905) (lf 117658213859356)) (node (lf 385059) (lf 5436448837) (lf 16712114357) (lf 123157516910646)))) (node (node (node (node (lf 4630814725) (lf 14362001475) (lf 4630814725) (lf 4630814725)) (lf 15906218149) (lf 14027448519) (lf 8389615677)) (node (lf 82209907356971112272592904) (lf 12819292327) (lf 123709622509769) (lf 3260715)) (node (lf 981871590655615122) (lf 11732417495893935505438) (lf 123709890896033) (lf 3244399)) (node (lf 10773096719422698307588) (lf 127008023060679) (lf 15906480301) (lf 11274616867))) (node (node (node (lf 11208351879) (lf 13422649416) (lf 11208351879) (lf 11208351879)) (lf 16040452263) (lf 14027432137) (lf 8389599329)) (node (lf 14161240211) (lf 1116998272919437480) (lf 6376087579) (lf 3211583)) (node (lf 52231030431759) (lf 1581121) (lf 1099008066618687652) (lf 3416479)) (node (lf 56628540203047) (lf 12101532530700077023240) (lf 16040960177) (lf 11274838056))) (node (node (node (lf 4899282953) (lf 126458870415456) (lf 4899282953) (lf 4899282953)) (lf 11879702673) (lf 14295916691) (lf 3383707)) (node (lf 2080563207) (lf 35738221977629) (lf 123709890978005) (lf 3162443)) (node (lf 2214846493) (lf 1630403) (lf 66527500754985) (lf 136349106503696)) (node (lf 10920940888539839889416) (lf 647235) (lf 2007267) (lf 117659824472116))) (node (node (lf 918828891648401540) (lf 12148170899) (lf 52232641470535) (lf 3211553)) (node (lf 118209782145159) (lf 139101174472877) (lf 9298167940976811278492) (lf 3178845)) (node (lf 106113677910161) (lf 13758931077) (lf 16712016073) (lf 136349911810076)) (node (lf 1433773) (lf 100344827939109294114897932) (lf 2007253) (lf 138550679928886))))) (node (node (node (node (node (lf 1106053) (lf 117660629778496) (lf 1106053) (lf 1106053)) (lf 1417261) (lf 15906480325) (lf 16712016089)) (node (lf 9961593105864873598982) (lf 1387141674136125476) (lf 1540282755446259734) (lf 3326245)) (node (lf 153933775552520) (lf 139100905906333) (lf 52232909938719) (lf 3375457)) (node (lf 123708011454621) (lf 56630151028807) (lf 876643) (lf 100066161770526))) (node (node (node (lf 13221601413) (lf 15436636262) (lf 13221601413) (lf 13221601413)) (lf 3288719399) (lf 1071971074416623758) (lf 139104127525053)) (node (lf 97317584773257) (lf 12953510069) (lf 136903762026697) (lf 3277107)) (node (lf 4093878299) (lf 106115691307167) (lf 123709555343520) (lf 3391859)) (node (lf 99517413499013) (lf 7896134315035445444742) (lf 1648378493627121710) (lf 13422362659))) (node (node (node (lf 1122313) (lf 126458065109076) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 14027399313) (lf 3187075)) (node (lf 237573) (lf 12819341499) (lf 1126020867820241050) (lf 3506497)) (node (lf 105014166282391) (lf 106115691323553) (lf 13208337187768711561254) (lf 92368640737296)) (node (lf 127004935774343) (lf 119310502125705) (lf 1071986469257216176) (lf 123156577386536))) (node (node (node (lf 92918464454789) (lf 15435915366) (lf 92918464454789) (lf 92918464454789)) (lf 12953460905) (lf 1744981) (lf 3457297)) (node (lf 5838921751) (lf 95507501207548606221221916) (lf 139103053766813) (lf 3539277)) (node (lf 53330676293663) (lf 46734143692805) (lf 15638257865) (lf 98966515908636)) (node (lf 11879653541) (lf 1695949) (lf 1859795) (lf 138550545711156)))) (node (node (node (node (lf 1597575) (lf 15772155968) (lf 1597575) (lf 1597575)) (lf 3020201997) (lf 5436465223) (lf 16980599003)) (node (lf 113810124972175) (lf 34638307680295) (lf 118761685926038) (lf 3408169)) (node (lf 87421711769747) (lf 9298023808193998979228) (lf 6510338141) (lf 3342691)) (node (lf 303139) (lf 56630687948871) (lf 2056427) (lf 109961766567966))) (node (node (node (lf 2617319431) (lf 16644595832) (lf 2617319431) (lf 2617319431)) (lf 7449468967) (lf 12396644407632502292496) (lf 1139548160517701820)) (node (lf 7674638256168252850312) (lf 16711688375) (lf 1117012018962530504) (lf 3522869)) (node (lf 990879889489084556) (lf 12819325111) (lf 1892579) (lf 3473785)) (node (lf 810742502202318980) (lf 1646665) (lf 1958095) (lf 15435874339))) (node (node (node (lf 40134925950983) (lf 138552693194836) (lf 40134925950983) (lf 40134925950983)) (lf 35737416605713) (lf 5839167571) (lf 3260675)) (node (lf 696325) (lf 12819325083) (lf 53332555767885) (lf 3227973)) (node (lf 7010483411371519295630) (lf 869299194305052832) (lf 1071984270166999238) (lf 9664225296)) (node (lf 819750800968704134) (lf 8560262142083443769540) (lf 1007715) (lf 138549740404776))) (node (node (node (lf 756683911430455428) (lf 16644923512) (lf 756683911430455428) (lf 756683911430455428)) (lf 3691421747) (lf 9003002018649834406084) (lf 3408153)) (node (lf 47832446984199) (lf 103916399665309) (lf 139103322218701) (lf 3391829)) (node (lf 4362346513) (lf 13758963909) (lf 15638257833) (lf 13087506460)) (node (lf 368675) (lf 1794243) (lf 16980582645) (lf 109963377180726)))) (node (node (node (node (lf 4630585349) (lf 13423370312) (lf 4630585349) (lf 4630585349)) (lf 15906250925) (lf 7449731143) (lf 16846119099)) (node (lf 9346855575561) (lf 1396146124410372118) (lf 123709622509781) (lf 3162411)) (node (lf 120409073885339) (lf 35738356211743) (lf 12986944728738600452128) (lf 3506535)) (node (lf 1351717) (lf 118211393167559) (lf 1941677) (lf 126454441230366))) (node (node (node (lf 10134560903) (lf 117661166649416) (lf 10134560903) (lf 10134560903)) (lf 16040468655) (lf 123709085573265) (lf 2048190)) (node (lf 10403111059) (lf 16711590057) (lf 6376104027) (lf 3506487)) (node (lf 990895282853224588) (lf 12819292319) (lf 1099008067021586596) (lf 3219847)) (node (lf 30239321546759) (lf 12101532530700077023300) (lf 16040911023) (lf 98967321215016))) (node (node (node (lf 2751602697) (lf 15772336214) (lf 2751602697) (lf 2751602697)) (lf 11879702697) (lf 5839151123) (lf 3482023)) (node (lf 1237015) (lf 9224227824150620029082) (lf 68725718556749) (lf 3457353)) (node (lf 855771900802154638) (lf 680003) (lf 1071983720075411622) (lf 117657408552976)) (node (lf 57727112241189) (lf 8560262142083443753096) (lf 679987) (lf 13087703092))) (node (node (lf 95118293082253) (lf 92484965266054652776169490) (lf 1098999269653364932) (lf 3244315)) (node (lf 100615985488007) (lf 106115557138589) (lf 121510330736797) (lf 3473751)) (node (lf 88521357631633) (lf 13490495621) (lf 16712016073) (lf 123155772080156)) (node (lf 483375) (lf 6241787981) (lf 2072821) (lf 126456051843126)))) (node (node (node (node (lf 9463472261) (lf 14362894422) (lf 9463472261) (lf 9463472261)) (lf 15906349229) (lf 16040730831) (lf 8389500989)) (node (lf 82209907429028706310520840) (lf 12819292311) (lf 136904298930391) (lf 3309867)) (node (lf 981886983952629915) (lf 11732412989545260630046) (lf 123709823844560) (lf 3285391)) (node (lf 10773132750418740527108) (lf 118210990497927) (lf 16980484301) (lf 12080021539))) (node (node (node (lf 13355835527) (lf 136352864600136) (lf 13355835527) (lf 13355835527)) (lf 12819226767) (lf 15101206733) (lf 8389599297)) (node (lf 945853788618670227) (lf 136351657132200) (lf 16846135515) (lf 3277119)) (node (lf 86440483642843358226989070) (lf 11806208975238779502624) (lf 1099008067021340836) (lf 3383707)) (node (lf 56628540137479) (lf 12101532530700077006856) (lf 16040927441) (lf 13087604776))) (node (node (node (lf 79791760605864921497911300) (lf 15033262176) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879686313) (lf 14698602707) (lf 3178761)) (node (lf 3691241495) (lf 68723839311925) (lf 139103322218715) (lf 3195211)) (node (lf 53328528793629) (lf 1728707) (lf 57731273269289) (lf 138548129792016)) (node (lf 10920940892388331929608) (lf 745551) (lf 2007251) (lf 123157382692916))) (node (node (lf 918828892453707908) (lf 12550856883) (lf 52232641372183) (lf 3195173)) (node (lf 819742003734659206) (lf 139101174472861) (lf 9298154428528259072156) (lf 3211615)) (node (lf 123705863954577) (lf 14295801989) (lf 16712016041) (lf 138548935098396)) (node (lf 1532077) (lf 14027432133) (lf 2007221) (lf 12885450816))))) (node (node (node (node (node (lf 1204357) (lf 123158187999296) (lf 1204357) (lf 1204357)) (lf 3288703013) (lf 13758931085) (lf 136905574121688)) (node (lf 87420906365063) (lf 12685058213) (lf 12617996332616565440534) (lf 3211559)) (node (lf 1269787) (lf 7084401006900703232156) (lf 52232641437727) (lf 3490145)) (node (lf 123708011454609) (lf 56630687899719) (lf 1007723) (lf 105563719991326))) (node (node (node (lf 13221798021) (lf 1925187) (lf 13221798021) (lf 13221798021)) (lf 4228259887) (lf 1712209) (lf 1139548161054703836)) (node (lf 6493974569610265067656) (lf 12282405033) (lf 136904298930377) (lf 3375413)) (node (lf 121506840682651) (lf 12953575599) (lf 1013430876934635680) (lf 3252619)) (node (lf 12148121765) (lf 8486430125394151096454) (lf 1958119) (lf 14227767331))) (node (node (node (lf 1140924423) (lf 14227955796) (lf 1140924423) (lf 1140924423)) (lf 35737416622121) (lf 15101206673) (lf 3195139)) (node (lf 434205) (lf 12685107355) (lf 1810525) (lf 3522881)) (node (lf 105014032031895) (lf 12953559217) (lf 13208364209916567142438) (lf 98965710602256)) (node (lf 100617059360903) (lf 119311039013061) (lf 130857723101360) (lf 126455112319016))) (node (node (node (lf 110510650499205) (lf 136354877866086) (lf 110510650499205) (lf 110510650499205)) (lf 11879653521) (lf 6241820741) (lf 3522833)) (node (lf 30238650327059) (lf 106115557187765) (lf 123709890928845) (lf 3178833)) (node (lf 2214830097) (lf 11953832472922519257092) (lf 15638257833) (lf 100066027552796)) (node (lf 97318121808009) (lf 1679555) (lf 1859763) (lf 105565330604086)))) (node (node (node (node (lf 1597587) (lf 136352327729216) (lf 1597587) (lf 1597587)) (lf 7315234853) (lf 6376005711) (lf 16980598971)) (node (lf 113810124955783) (lf 34638307581975) (lf 972895731106496662) (lf 3457321)) (node (lf 102815008792731) (lf 1564735) (lf 6510338081) (lf 3359079)) (node (lf 319523) (lf 56630687883271) (lf 1941613) (lf 116558836432926))) (node (node (node (lf 4764803079) (lf 16912449603) (lf 4764803079) (lf 4764803079)) (lf 7449600047) (lf 123709085573321) (lf 1139544861982818492)) (node (lf 7674638256168252833928) (lf 16711606441) (lf 1117015867454570696) (lf 3359031)) (node (lf 990895282853224602) (lf 12819325087) (lf 15637979301) (lf 3506553)) (node (lf 1368103) (lf 44535120453701) (lf 1958063) (lf 1925155))) (node (node (node (lf 2751537157) (lf 123159664394326) (lf 2751537157) (lf 2751537157)) (lf 35737416572945) (lf 6107603027) (lf 3293443)) (node (lf 696373) (lf 16845889723) (lf 68725987057749) (lf 3342661)) (node (lf 720663361889681550) (lf 1597507) (lf 1071984270166999206) (lf 13087408144)) (node (lf 1035923583082487942) (lf 8560226109437932765320) (lf 1007667) (lf 100067638165556))) (node (node (node (lf 900812293645844612) (lf 16912449643) (lf 900812293645844612) (lf 900812293645844612)) (lf 3959857203) (lf 990910679573217476) (lf 3473689)) (node (lf 100615985488019) (lf 139100906021045) (lf 123709890863261) (lf 3473749)) (node (lf 6509830161) (lf 112713432342661) (lf 2040041) (lf 109961632350236)) (node (lf 483373) (lf 1053962173398220994) (lf 2040053) (lf 116560447045686)))) (node (node (node (node (lf 303109) (lf 14227767363) (lf 303109) (lf 303109)) (lf 12684992677) (lf 5302181903) (lf 2072701)) (node (lf 44531361898505) (lf 1396149973036613654) (lf 119311441764553) (lf 3195179)) (node (lf 102815008776339) (lf 34638576148511) (lf 123709890961617) (lf 3539303)) (node (lf 29140078370853) (lf 127007486189767) (lf 16980484301) (lf 136350046027806))) (node (node (node (lf 11208302727) (lf 123158724870216) (lf 11208302727) (lf 11208302727)) (lf 12819226791) (lf 14027448465) (lf 1949886)) (node (lf 12013723795) (lf 16711688361) (lf 6241869851) (lf 3522871)) (node (lf 1302559) (lf 12819226783) (lf 1062977070576468132) (lf 3375485)) (node (lf 56628540153895) (lf 12101424440460528091144) (lf 16040714415) (lf 100066832859176))) (node (node (node (lf 4899086345) (lf 136353804124246) (lf 4899086345) (lf 4899086345)) (lf 106114751783057) (lf 14430150867) (lf 3514795)) (node (lf 3691175955) (lf 1548349) (lf 68725718556701) (lf 3490121)) (node (lf 855771350710796430) (lf 811075) (lf 1908841) (lf 123154966773776)) (node (lf 10920688686960707141640) (lf 647245) (lf 1666398938913718322) (lf 109963242962996))) (node (node (lf 112710479126669) (lf 12282405043) (lf 1098999269854716100) (lf 3490079)) (node (lf 118208171532423) (lf 139101174472885) (lf 139103053717661) (lf 3490135)) (node (lf 106113677910173) (lf 14295867589) (lf 16712016041) (lf 126454307012636)) (node (lf 876603) (lf 7315497029) (lf 16980549845) (lf 12214689846)))) (node (node (node (node (lf 11074084997) (lf 15033172035) (lf 11074084997) (lf 11074084997)) (lf 15906218125) (lf 16040714439) (lf 8389369917)) (node (lf 82209907429036952849072136) (lf 12282290327) (lf 136903762043081) (lf 3178801)) (node (lf 981886983818403986) (lf 106115691405471) (lf 1013430876934635680) (lf 3342703)) (node (lf 11611218085) (lf 127007083520135) (lf 16980484269) (lf 12214255651))) (node (node (node (lf 11208417415) (lf 138551887888456) (lf 11208417415) (lf 11208417415)) (lf 16040583343) (lf 14027432081) (lf 8389402689)) (node (lf 237587) (lf 136352328237224) (lf 14832853147) (lf 3309887)) (node (lf 86441664369572614550798358) (lf 12953575613) (lf 1892455) (lf 85771570872336)) (node (lf 88859811120685952352403462) (lf 114912455614661) (lf 16040730801) (lf 109962437656616))) (node (node (node (lf 92918464454791) (lf 15772418144) (lf 92918464454791) (lf 92918464454791)) (lf 106114751766673) (lf 14430134419) (lf 3211535)) (node (lf 5838725143) (lf 68723839311917) (lf 123709890977949) (lf 3244363)) (node (lf 2214846481) (lf 1859779) (lf 66527500509225) (lf 86871887822876)) (node (lf 10920940892388331913224) (lf 745539) (lf 2056419) (lf 126455917625396))) (node (node (lf 1171471) (lf 12550824083) (lf 1540282755446358086) (lf 3227941)) (node (lf 963870385950048390) (lf 103915996946589) (lf 53332690034775) (lf 3277151)) (node (lf 123708011454623) (lf 7822338331541218279556) (lf 15638012073) (lf 10603487262)) (node (lf 1925293) (lf 14832771277) (lf 16443416757) (lf 13087801408))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1202439c38708fd 0x8640954875889a 0xc9c1014877842e 0x1bc424248798642) (w 0x21ee082866b0cb6 0x1764316487d8a06 0x140c242462d8c5e 0x21fe39e86f08c5f)) (q (w 0x22062a285d30529 0x195432b87130d6a 0x6dc24286f50dee 0x1aba32ac3870aba) (w 0x220e33586578e7a 0x14f239cc73b0e71 0x24a29bc5370bb6 0x178431842418482))) (q (q (w 0x22162c886268a7b 0x19aa443c5f70c1a 0x1754240488990fe 0x11dc2ee846e9117) (w 0x189c2f0847088df 0x9b414944778bee 0x189a447c0eb111b 0x224e2fb88918c16)) (q (w 0x113444ac0eb0905 0x22661b98472912f 0x742317c0df0c5d 0x1a2244dc2370536) (w 0x17b444846898e3a 0x22763f187e51123 0x213244fc5910fc9 0xc9410148a18b22)))) (q (q (q (w 0x12943ec4325863e 0x200a451c7e30fae 0x22964078801094a 0x1baa453c60b0c55) (w 0x224a378c6f10e7a 0x110428e48a98b22 0x22b62fc88a69157 0x1c8c2eb48af85ee)) (q (w 0x17b430347238cb6 0x22ce2f886069163 0x1f6445ac4570919 0xca431a48b78fb6) (w 0x1c4c39086f49173 0x22f632b86a69177 0x2002376c73b0dd9 0x14ca45fc7b90af2))) (q (q (w 0x1c2438348c18b22 0x230e1b5846c8e0f 0x1452462c60b0c51 0x11ba25bc4bb096e) (w 0x164431644bb86d6 0x17b42fb884a918f 0x232e2d782029193 0xbac17d88cd8b16)) (q (w 0x1f5a467c6290b86 0x42468c83d0be6 0x16bc2e148d3873a 0x235e22b847091ab) (w 0x18aa46cc32902a9 0x80a46dc3030bf2 0x1cec35448dd8422 0x20b641680108d53))))) (q (q (q (q (w 0x237e27c85970c59 0x80a196c32d0405 0xd6c46948e18b3e 0x238e39e870e91a7) (w 0x148234ec69d03f1 0x13c446d48e5897e 0x53e088814e91cf 0x23a623081130989)) (q (w 0x23ae32d870f0a81 0x4246cc17f11b1 0x13d425d478b8f16 0x23b61b884728977) (w 0x23be1fe84010a65 0x14e2478c63f1005 0x18542f548f386e2 0x17c425288ec91eb))) (q (q (w 0x23e6252860691ef 0x192247dc60b0c61 0xc34c88fd8e4e 0xbbc180820291ff) (w 0xc47e86de9203 0x9b414248fd87c6 0x241613682909207 0x241e17883050405)) (q (w 0x2f2328c6530ca1 0x9f42f540bd84f6 0x242638486f68ca7 0x1b2c1b3490b8d6a) (w 0x18fc3f346cb8c8a 0x243e2f78606921b 0xfba488c5930a65 0x17242e1841b0b36)))) (q (q (q (w 0x80c0f1891386b6 0x18443098237039a 0x10c31886370b1a 0x18da2a4c54b0a92) (w 0x8542e049158536 0x24542a449178b92 0x126430345498a96 0x242c242454b8be2)) (q (w 0x24663098202922b 0x121448dc90b0529 0x172248ec0e504da 0x37c43e491f8836) (w 0x1d340ba876a90fb 0x1b5e38486d69243 0x1d92339c6590ce5 0x192400149238192))) (q (q (w 0x17bc29946498c96 0x249608781508c97 0x23d2493c0550209 0x196434948f588ba) (w 0x1ade32c86b68d27 0x4c2494c1c10405 0x19643564131821e 0x1ab647f81f88cb3)) (q (w 0x9fe309827f0bd5 0xa4234cc69903f1 0x16c1dc48ff8ba6 0x1b7e36f83e29257) (w 0x80a173c2e70405 0x1da4496c2ff05da 0x444262492f901a 0x164429a49318c22)))))) (q (q (q (q (q (w 0x24d6064876e9267 0x1b5249bc01f00dd 0x24e633786d58e42 0xa0249dc0cf1245) (w 0x1d4110493d8172 0x25061358288927f 0x250e02d80570e89 0x1da24a2c59f0a69)) (q (w 0x19b24a3c17102d6 0x190c00149498dda 0x1c8434746458c8a 0x190a4a5c66f0d1f) (w 0x120a321c0030d96 0x246c24146cb9112 0x246e072826d1113 0x1d5248cc58d1231))) (q (q (w 0x384082494d80aa 0x21f60b1887c929f 0xa5a4a8c27d05a9 0x182c3194953862a) (w 0x201415687f092ab 0x256606f878492af 0xeda4adc26d0529 0x257e23a895d86c2)) (q (w 0xc2a4b0c37d0a71 0x18e2185c21d0592 0x1abc14a4963866a 0x1abe06e865b8cb6) (w 0x4124b2c0750155 0x98c05549399272 0x25a61be847492cf 0xf524b5c37d08dd)))) (q (q (q (w 0xdc4236496d86e2 0x25c6197863892df 0x17aa39ec73d0da5 0x25c24b9c2d305a2) (w 0x8e404949758c26 0xb8e17187688127 0xa644bbc90b0905 0xb9e17982e68533)) (q (w 0xc2618481fd0619 0x170a186c45708e5 0x772200c5c90802 0x17442a0497980b6) (w 0x3243b3497b8906 0x25fe04580ac92fb 0x4d24c0c52d0aa1 0x1174245498380ea))) (q (q (w 0x261e079882c930b 0x1d424c4c3230c69 0x80a4c5c05b00aa 0x153a174c2e905f2) (w 0x12fc08f498d8a5a 0x1c2438a8544931f 0x120c14c86f70ba6 0x1bde39087128533)) (q (w 0x149a389c4330a49 0x14824c8c43d09de 0x15ec419499389be 0x14be2978472932b) (w 0x1ca2121c08b0485 0x15c42e4499790fe 0x43c16a49998882 0x22d624a88b49337))))) (q (q (q (q (w 0x26762af855b1071 0x8dc150803f0399 0x267e2c886288543 0x2686422844d10a1) (w 0xa46ec23311b9 0x15842a846518ca2 0xe1c2a349a38a5a 0x269e0458154934b)) (q (w 0xcb24d4c0870159 0x168c31c432d8666 0xb242f549ab861e 0x1b1e36486c6935b) (w 0x18ca4d7c08d0849 0xec05349b19232 0x1cf41dc4037806e 0xdb4299470f8e1e))) (q (q (w 0xbac101473d8b26 0x14b42a642eb85f6 0x26d612c82ea9367 0x246233cc6c90cf1) (w 0x26de31b86350b5e 0xa4c4dcc30f0c69 0x26f62e786091377 0x18d24dfc5df0a75)) (q (w 0x270648c8203065e 0x24a120c4230481 0xd6c1d540938076 0xe9e1ad83a68757) (w 0x118a1d2c35b0749 0xd641bf446386ba 0xea61ad83a886ff 0xc2a49ec2d11279)))) (q (q (q (w 0x63c0df430b8c46 0x9d60c88274837f 0xd9a1b4c35106d1 0xd4c1c8436786a2) (w 0xe4e1a983928723 0x14aa2d2c5830b49 0x6340cd452b8b0a 0x6760c6819c8337)) (q (w 0x2512311c5fb11e5 0x17ec4b048f38bea 0x25860758952928b 0xa0ffc1ff1225) (w 0x191c001464f8c9e 0xe32680028c8f 0x7e2326c69503f1 0x1a6c0fc46958d2e))) (q (q (w 0x9d6352827483f3 0xf8a34bc6db07c5 0x1b841f1469b8dba 0xf8e37183e28d4b) (w 0x14aa1fdc6e507f5 0x1c942eb452b8e1a 0x1c8433245d78e76 0x19c638486708ccb)) (q (w 0x199a33bc7090ced 0x1ccc32646678d92 0x1a5e39986968c9b 0x191a33ec7350cf9) (w 0x1cd434a46478e6a 0x1a6e39a869a8d2b 0x1b3233fc7270cfd 0x1c7434046c98e4e))))))) (q (q (q (q (q (q (w 0xe38e80028d03 0x198a0fcc71d03f1 0x1c0432746638e02 0x1a9638086a48c9f) (w 0x1a8a342c6c10d09 0xfa400846a38d82 0xd761ae801087d3 0x421acc3590021)) (q (w 0x20a400846c18f46 0xd3e1a780108d9b 0x421adc35b0021 0xf9c008435f86be) (w 0xfb61f6801087cf 0x4236dc7bd0021 0x206400846dd902a 0x1b8e3ff80108dc3))) (q (q (w 0x42372c8310021 0x1fac0084701903a 0x1c3641280108e13 0x4238ec8210021) (w 0x1d3c00847218faa 0x463b680108e4b 0xfba007c00f07dd 0x341f740098012)) (q (w 0xfbe0c9852a801b 0x16b4006800906b9 0x16242cb845b0a7a 0x13a4238847708b2) (w 0xb743be44778bee 0x15c44b642db85b6 0x3c416452b8882 0x16264368009001a)))) (q (q (q (w 0x1c9e18a80eb0525 0x172c307825d060d 0x17d42c8862d0c4e 0x10f42e047338ae6) (w 0x15fc1e947358b26 0xe1c3ef473b8882 0x169c2e1474f8fae 0x8fc19c476d8ada)) (q (w 0x1e8e30588fb0c6a 0x121422a83890c91 0x141435247bd8902 0x10cc28e46a58a0e) (w 0x1e3418a87ec8fab 0x16540e089188fd7 0x169c3b686330a9e 0x18b23ffc5730a5a))) (q (q (w 0x113c47e481589ee 0x182c31a445188a2 0x97c12b82029033 0x208606b8648903b) (w 0x266a412c1b70a85 0x168c318482984f2 0x1ab613886ac9063 0x21b60c7818d03b1)) (q (w 0x35c47ec2730525 0x244e347872c81af 0x25b619183290f09 0x5524e1c5d50525) (w 0xca440c49c5810e 0x19a60018668938f 0x27263a581750ed1 0x122a4e5c1b70a89))))) (q (q (q (q (w 0x2fc32749cd872a 0x3400786e2939f 0x19c05749d18012 0x1844d449d380e6) (w 0x2756194834c9353 0x36e02480db0209 0x412410c0e11041 0x5dc3a049d780b6)) (q (w 0x37414949d98302 0x277633c813e93b7 0xb0c18d81f90d79 0x674327868283f3) (w 0x274c4d4882c8587 0x22662ff88988d7b 0x26a607880f71059 0x11a24c3c0fb130d))) (q (q (w 0x23124e9c35506a2 0x9dc15f49df8b32 0x3243b449e18512 0x27960bb89d493c7) (w 0x1936129864d0d3d 0x123234fc6970dcd 0x90a373c457092e 0xcd440c42438662)) (q (w 0x27a62d388fa93cf 0x24024a0c1951281 0x76a4f5c58b0476 0x27524f6c18f031a) (w 0x19a406949ef82f6 0xbdc17a877c81a7 0x27c633987308cd3 0x18d24f9c603020a)))) (q (q (q (w 0x169c2e449f5866a 0x27e602d81da93ef 0x18aa4fdc00f0e11 0xbdc4fec2890bc6) (w 0x17e44fe49ff8bf2 0x28062d3863693fb 0x169c2b5839b0a99 0x281619a87989407)) (q (w 0xf3a503c45708e9 0x16c1dd4a09888a 0x10a621483ba9417 0xef2506c02706b1) (w 0x1244a74a0f8856 0x284636b872e929f 0x20424e8c80d13a1 0x262509c6410c76))) (q (q (w 0x22e43cc4099810a 0x285e1348748942b 0x23ea50cc0dd0529 0xc044ef4a1b8b5a) (w 0x10dc05543018bf2 0x3c1ad4a1d811a 0x26dc130834c943f 0x1a72510c32902ee)) (q (w 0x153a123c2470492 0x1c02511c5ab0392 0x21540078009001a 0x1af60ba86bc90ab) (w 0x182c180832d0c69 0x289e22b8492944b 0x1622227c44f08d1 0x26da514c4f909ca)))))) (q (q (q (q (q (w 0x21e44d84a2b90f2 0x76a4d8c26104b2 0x5ec1a64a2d836e 0x8ec101417b84d2) (w 0x177c30785510a9a 0x28be316862b0b32 0x28c6218843b0b11 0x2702519c60f0c51)) (q (w 0xc0440c88fb047e 0x24042cc8628946b 0x3343244a378406 0x283206dc0db0186) (w 0x169c4c64a0d801a 0x15244d94a398ad2 0x28e62b48a390b4e 0x26da51dc6b70e2d))) (q (q (w 0xbfc4968a3d866e 0x4144418296947f 0x11c2521c0dd1483 0x290a522c4570932) (w 0xc0c46f4a43862a 0x7744a58104948f 0x98412c82029297 0x162c2c686309493)) (q (w 0x1636357866a8b17 0x124a357c5b50c6d 0x293606a8a4b8702 0x287a527c4cf0ff5) (w 0xa2250fc395073a 0x8ec0e64a5184f2 0xf32529c5510a9a 0x124252ac3d30042)))) (q (q (q (w 0xd721cec39d01f6 0x25c41014a5788be 0x25c6131825b1232 0x29662cb84f31125) (w 0x296e12d808b0155 0x29762d783370c65 0x1e424b8c9710b91 0x15c5074a5f81ba)) (q (w 0x29864e98816941f 0x298e06e83150525 0x299606e83150281 0x299e18981bb0521) (w 0x2084534c1bd0529 0x29ae34e86990c9e 0x1046208840d0a81 0x2bc04380730dc5))) (q (q (w 0x1c642d24a6d815a 0x2b400e80aa94df 0x254e06e8952803b 0x15262a685490a9d) (w 0x482538c41f074d 0x10bc2924a73816a 0x29de2fa888494eb 0x18f43e64a798c1a)) (q (w 0x29f62ca887894f7 0x172a53fc5a71361 0x17ec2394a818b26 0x2a1631d87cc9507) (w 0x2312543c59f0c59 0x17e417b8a898b22 0x1efc2ac87c69517 0x2a3e31d87ca951b))))) (q (q (q (q (w 0x11d2548c075015d 0x69c29a4a9388b2 0x14c423a4a958b2a 0x238619b88e08a63) (w 0x1f3254bc52d0a69 0x6ac36d4a998c7e 0x2a761b8846e9537 0x121254fc4270b8d)) (q (w 0x13dc4534aa1870e 0x14b42a44aa385fa 0x38c3284aa58ac6 0x1b7c1f187bd01b2) (w 0x2a9e45d85408f7b 0x11b245dc8bb0a89 0x12844b74aa988ae 0x2a762508a9c92df))) (q (q (w 0x25ea555c49511ad 0x18da4bdc87f11c6 0x1b4c1dd4aad846a 0x2ac622085ca955f) (w 0xa4c06b81bb0d59 0x10bc28e46ad852e 0x2ad622085249567 0x6441484ab78936)) (q (w 0x3942414ab9831e 0x2af602b874c9577 0xd4c2138447076e 0x2af40824abf86a2) (w 0x2b0e0ac81831583 0x17aa562c6570e51 0xe9c2f78ac78a5a 0x2b2e2f884709593)))) (q (q (q (w 0x1daa566c13701f9 0x1e240888acf818e 0x130424680b5159a 0x130c1f58ac9093e) (w 0x13042458283127a 0x2b3606788169593 0x205a564cac90932 0x123424c8ad18192)) (q (w 0x130c47480b50ed6 0x181a569c4bf0982 0x11c45684ad58aea 0x123407e81110ed6) (w 0x2b4c2f984bf0982 0x274a569cac90fa6 0x37426781051292 0x44446d8789105e))) (q (q (w 0x16c0b880c90ed6 0x1264409881f102e 0x1eec569849f093a 0x1f4c15982b50ffa) (w 0x12fc26187e91592 0x2b2631f882e9293 0x1f4a569c4cf13a5 0xad43dd4ad7819e)) (q (w 0x1dac088878895b3 0x9b4063872715b7 0x2b7415a87d295bb 0x5c4082805b0f76) (w 0x130c13689ba95bb 0x2aec37c86b701ca 0x2b6a56fc35306aa 0x1eea56dc16302d6)))))))) (q (q (q (q (q (q (q (w 0x2b8615a810500b6 0x39456f87d315b6 0x204c55d86f90ce6 0x2b6e40d835306aa) (w 0x16c2918427076d 0xad457087bb02b2 0x12fc56fc35106a6 0x1b5437c867301ca)) (q (w 0xd4c1aa8abb0dea 0x128c5654ae3903e 0x2b8c3e980cf102e 0x13044098adb103e) (w 0x22aa56dc81b097e 0x2b2a571c4bf094e 0x2b2e25f84c1094a 0x20bc3b588db15ad))) (q (q (w 0x2b2c40b8ad30192 0x207c55d86f30dda 0xd541a98adb15c6 0x2b2e40d84bf0986) (w 0x15f441189cb0f75 0xd5c1a985570ad2 0x18fc3fe4adb8dee 0x1fa44a48aca95c7)) (q (w 0xd541a98aba9293 0x2b9615987d29597 0xc9c573c5af0c6d 0x2bae2cc8a2a95d3) (w 0xd3c09a80791455 0x209c08982f5030a 0x3243b54079897e 0x1eea03cc0790227)))) (q (q (q (w 0x180c2af8aed8562 0x206c55d887f0e52 0x11c425084951026 0xd4c03c88170bfe) (w 0x1e625f84c106aa 0x2bbe2ac84a11025 0x1bcc35b89bd0bad 0x394578cabb0df2)) (q (w 0x9b41ab835506a6 0x5fc05a80fc95e7 0x130424a8521091a 0x1ca43014af5897e) (w 0x2bcc40d4af790fe 0x1e43e98af515e7 0x2b344a4882b0fd2 0x20ac3f480790fa6))) (q (q (w 0x126c28e40799292 0x2aec40d4af58882 0x11ba57dc49515f3 0x3743c4437386e6) (w 0x18d44de832915fb 0xbac575862c95ff 0x207c31d8ae9105e 0x20ac25f882700f2)) (q (w 0x130c44240799292 0x2c064178ae9897e 0x204a581c4470a45 0x17d45804b058882) (w 0xd4c44a4b01905e 0x18f4580489586aa 0x252441580790ffa 0x25260d5828880f3))))) (q (q (q (q (w 0x182c4138ae7146d 0x16cc1cb854c9603 0x2c262d38630960f 0x1be2585c6410ff9) (w 0x190440f49dd93ba 0xd4c4ee8486961b 0x17d4313448786aa 0x2c3e3058a7693bb)) (q (w 0x1db429a81e10a9d 0x208c2fa852d0b4e 0x155c2af85590f76 0x1bb439585910c06) (w 0x16b431b4b1193a6 0x47400782cd1627 0x2c5627884ed0236 0x1bc644a86f113a5))) (q (q (w 0x225605d80b50919 0x274e0078009069d 0x17d44cf4b178866 0xb1c17a811e9633) (w 0x207c31d882e9637 0xd4c2af83b8963b 0x14b45294b1f86a2 0x156c40988230736)) (q (w 0x2c863dd85570abe 0x18b2591c21b0359 0x2c9e2c88b2585fa 0x2ca61ab83531395) (w 0x2c5a595c60b1109 0x22bc4174b17887a 0x15945294b2d8c76 0x80c43c86ae94a7)))) (q (q (q (w 0x2ca4411852d12e6 0x2c84301872911c6 0x1abe3dd87e9104e 0x208c2208a7f13ed) (w 0x155c2af855b1026 0x2aec43f87290c06 0x18ec40f86af1036 0x6841a787bb0176)) (q (w 0xd4c2fe81ab034e 0x20bc3f48355104e 0x2b9c17346af9516 0x2c864138289067e) (w 0x4845248b1b13c9 0x2c8413c827b023e 0x1e441386af0bfa 0x275413282bc8d5f))) (q (q (w 0x180431d881f02fe 0xbac52e811c9643 0x182c54482c705fa 0x209c31d882f0bea) (w 0x182c17d86289513 0x2adc1d34b2f8bea 0x29cc0c280bb0926 0x16b42d3811d0242)) (q (w 0x2cc631a86310652 0xd3406e830f0525 0x2cce4f281850f12 0x9b45998b210239) (w 0x2b3a590c7e90fa6 0x175c3588b2105f2 0x2cbc4178b310c12 0x28ac0fe82610b2a)))))) (q (q (q (q (q (w 0x9b41ab8355104e 0x207c35787d30fd2 0x2cba544c0791512 0x2bbc4114b218b3e) (w 0x13ac13287ff0a42 0x7543b587bb030a 0x207c5308285018e 0x75631d86190c36)) (q (w 0x205c0638aa30ed5 0x75441785f5019e 0x1ca41498603061e 0x1adc32c86ed0bae) (w 0x39437c86f310fe 0x2a2440d891b1576 0x9b41ab835506a6 0x75635787d30fd2))) (q (q (w 0x18660ea863d0ff9 0x20ba357cabf1609 0x182c47346198c32 0xa240d082be9513) (w 0x17e405c86010606 0x2c5416388a68173 0xcdc5804abf823a 0x182c55f8117146e)) (q (w 0x17e44138641103e 0x2afe2ac8822822f 0x1ff403c80b9022d 0x11c205cc61903aa) (w 0x205c48485f715f6 0x1e2453180cf0d6a 0xd541a9810d09e2 0x207c567826d0176)))) (q (q (q (w 0x1fa405c87d30c82 0x2e630c81d50ffa 0x45e27485f71109 0x17dc27489690bc2) (w 0x239c3b54885869e 0x182c06780c90fa6 0x2e430c8885102e 0x2e60ea87fd161a)) (q (w 0x7560fe82011381 0x1866413811f0236 0xb1c4838a5d0241 0x182c30c84f70c56) (w 0x121a442c5ed104e 0x2522243c0eb0a06 0x15bc30349498606 0x33c4a487d292d3))) (q (q (w 0x297230cc6190bda 0x18641a749498c16 0x2e44158885102e 0xc0c56b461980f2) (w 0x209c4708818910b 0xb4418185ed0c52 0xb44090811f0bc6 0x20ac03c8619127a)) (q (w 0x17b44cf42d18172 0x238624c848c8c33 0x18624cfc26d13b5 0x252448046198c16) (w 0x22140894acf8fa6 0x225424c8817110b 0x209c0638ace912b 0x476163876b023a))))) (q (q (q (q (w 0x5842518487103d 0x4a43c48471062a 0x221440b811d021a 0x17b408388951036) (w 0x31c3e9411d8176 0xbf417b876b112b 0xb4430c811d0ffa 0x2e441580790fd2)) (q (w 0x11c42018472823b 0x18fc15987fc85a3 0x1dac40f80c70fa6 0x4745644619905e) (w 0x1adc4dd4ac9903e 0x1f4c55d826d0df2 0x115c40d82b301ca 0xd541a984730bc2))) (q (q (w 0xe8424549bb8be2 0x1ff41be89ba959f 0x2e4415834f1592 0x2bcc57249bb8fd2) (w 0x20bc4dd849915c6 0x2e4415811d103e 0x2bc440d49bb8fd2 0xd541a980dd11c2)) (q (w 0x206a564c26d06ae 0x121e18a848711c2 0x238605d80b51591 0xacc3fe8163090d) (w 0x4343c488e10fa6 0x18644dd80bb016a 0x2e441581070fd2 0x2ca2243c81f023a)))) (q (q (q (w 0x9b439146198aba 0xad431887d30c12 0x1bac47186190f76 0xe8456988131046) (w 0x1234249849f083e 0x2c4a470c35706aa 0x238405a80fd028e 0x207c3f480b91056)) (q (w 0x121c40b811d105e 0x23861668634828f 0x206c0a385ad0a79 0x127c51c83a6828f) (w 0x26ee05d848d0926 0x177c0d48a5d0405 0x164c2b7864b0a6e 0x2882564c82706f6))) (q (q (w 0x28ac0fe811f05f2 0x209c4dd863f0ffa 0x2b22572c82f103e 0x2d41a7800903aa) (w 0x75640d882715ca 0x26ea169c2d311c1 0x754169812114e6 0x20ac03c81471036)) (q (w 0x243a03cc11d0172 0x28e441141478af6 0x1bac43f8aca83ab 0x207c4ddcad311c3) (w 0x121c40b811d105e 0x2c5a03cc7e900f2 0x15a4303411d904e 0xd4c24e8af8890f))))))) (q (q (q (q (q (q (w 0x6142914a7386aa 0x131c0728ade9593 0x129c530881b1026 0x11ba56fc49d0946) (w 0x17c45664ae589ce 0x2e4577c82b0c0e 0x2b362518acc95e3 0x1adc2eb860915fd)) (q (w 0xae459487170e22 0xd5c1aa85770f76 0x1fa43e9826d0aae 0x2b3457885631046) (w 0x2e441580790fa6 0x1bb436a8ade8e23 0x1be437986f50ce6 0x29ce2f9860714e6))) (q (q (w 0x2ca438a89091575 0x15dc2b187bb1046 0xd541a98a730aae 0x2b3624e896894e7) (w 0x1c442f98a731036 0x1fa405c882b00f2 0x18d4194812080f3 0x2e616985e108ba)) (q (w 0x1c4624580410919 0x1c42539c2b515ad 0x186256fc4570932 0x204c02d855d0e1e) (w 0x29cc3dd8607093e 0x205c1a883530bda 0x29cc3dd4af195be 0x2b4c37588e30c32)))) (q (q (q (w 0x127424f881f1026 0x1c442ee860695e7 0x205c578882f15e6 0x19dc35a4af195be) (w 0x298c18a813f15e7 0x2bc43f44af981ba 0x1532578c56f00f2 0xe8c57dc52d0b4e)) (q (w 0x2c0624e860695ff 0x15bc5788aff1045 0x5e42904af180f2 0x2c1627b8b2695ff) (w 0x1d342d386af12e1 0x1ff40b0816d0f12 0x209c30282b315c2 0x1b5437c867301ca))) (q (q (w 0xd4c1aa8abb0dea 0x1522570c4a71026 0x2b62586c6330bbe 0x1f4c37a86f70c32) (w 0x128c40b8acb019e 0x207c56cc4a71026 0x2c5e1438534962b 0x238623288e114c1)) (q (w 0x2b02594c0570209 0x19cc389815902fa 0xd541a98abb0df2 0x13ac006811b01ca) (w 0x12fc470881709ce 0x2c540058827098e 0x1abc28e48e1903e 0x2aec37a8ac18daa))))) (q (q (q (q (w 0x207c1aa835311c2 0x238640d8823162a 0x208c58a88ab103d 0x2cbe40d88e11026) (w 0x13bc0938a750019 0x209c59784bf0236 0x208c58a881f0016 0x49e40d88e11026)) (q (w 0x176431a81431569 0x204c09385750c0e 0x1e440f8b1511c2 0x208c3f48af11036) (w 0x6dc48d41279472 0xacc15b87d30f76 0x22c20a1c35506a6 0x131c53048e18aea))) (q (q (w 0x1f4c3b58303118e 0x2b4c06780c9105e 0x205c55d86f30dda 0xd541a98147094a) (w 0x49c3f48af11036 0x1c544848aca962b 0x99c2e44b2f8c32 0x109c21585a30e9a)) (q (w 0xd441a983b50a82 0x3940824b3186ae 0xecc0a187fd02e2 0x2b6c59886f90ce6) (w 0x2b2c37a86d50dee 0x20bc0a18ae28767 0x2af20a1c5cb0b22 0x2b743fe4abd84ce)))) (q (q (q (w 0x10fc21b800d056e 0x50c07280570e9a 0x2b6c1d983b7157a 0x1bd435b86730daa) (w 0x2cbc3dd8acb0df2 0x209c1a98b151026 0x2bc440d807906a2 0x49c51c88230fd2)) (q (w 0x50e2fd88ec824f 0xece30784c3023d 0x180a1dbc43107a9 0x12fc45348ed8abe) (w 0x2a8c08c811b058e 0x2a8e31d882f0bee 0x18ec55189c7105d 0x2bac4624aa38016))) (q (q (w 0x18ec41782fd104e 0x20bc2fa88170226 0x1e45858aa30c76 0x47a551c1271056) (w 0xecc31582c715d2 0x1e400585f709d2 0x1dac5688aa3103e 0x2af62788b0e8767)) (q (w 0xece551881f0766 0x1f4c0678117102d 0x2b5a56ec60b11ce 0x1c42571c60b11ce) (w 0x2bcc1494ae98bc2 0x18f44174aeb827e 0x49c41583b315e3 0x180c5088b1e8767)))))) (q (q (q (q (q (w 0x12fc4554a118abe 0x2c2e273852095e7 0x32453a8817001a 0x2bcc08d817f104e) (w 0xecc3fe800b0ed6 0x2c5603c8aa3103e 0x209c53a89910019 0x1ff458a818515e6)) (q (w 0x1e4551881f0766 0x292409489e49323 0x43c0bf88270a42 0x2bce2df834c8253) (w 0xca431b82c70a4a 0x5fc09488e5023e 0x2b0433741298016 0x61c3a68057020a))) (q (q (w 0x46c0ad84bf11ca 0x46e3c488130ed6 0x2b0626384eb14c1 0x61447282d30241) (w 0x4a43c480dd0236 0xecc3fe800b1322 0x1fa403c8aa3103e 0x1b4c2ac88ea8237)) (q (w 0x168c2d386af1046 0x130c25f86310a46 0xd5c1a982d30242 0x4a60c2882b1026) (w 0x1bc426384410a45 0x126c250881b102e 0x4a63c481850252 0x180a261c4a115a1)))) (q (q (q (w 0x7f451546d3957e 0x46641381290232 0x18dc39485a70da5 0x206c55d887f0652) (w 0x4a61aa8353092a 0x1dac261881315a2 0xf424944c39056 0x12b407b88d90172)) (q (w 0x20ac08c88130252 0x2b0429140b98016 0x2aec37986ed0882 0x130c05c849b1036) (w 0x1ff408d811902fe 0x49c551881f0766 0xd541a980790016 0xbd409740798fd2))) (q (q (w 0x2b7441740b9830a 0x1f4c05c87fd0c7a 0x1dac3768ac1019e 0x205c55d80c90de6) (w 0xd4c24d84a11036 0x4663f4807906aa 0x46e0bc8afd1585 0x49e31e8ae3105d)) (q (w 0x20bc08bc60b022d 0x131c4ee41298c7a 0x20bc3058b110b22 0x204c09488170c7a) (w 0x2e43b541298232 0x33c26380c90fa6 0x172a1d9c81714c2 0x9944fb44c384ca))))) (q (q (q (q (w 0x157c2ac87bb1046 0x1abe35786030aae 0x1bd443f86d50e52 0xd4c24a881b1576) (w 0x1aba369c81306aa 0x1bbc37686d50e56 0x1fa403c86d30766 0x4a43fe81191026)) (q (w 0x4a602c8a108233 0xd72357c05b1421 0x7c1e6845b0072 0x14ac1b8896f0c46) (w 0x1abe35788130882 0x1ff431e8b2b105d 0x205c064876b030a 0xac43fe46af8d5e))) (q (q (w 0x14d42c8882f0c7a 0x46435787bb0342 0x3408e46af8bfa 0x4643578520823b) (w 0x19cc08d81128d5f 0x44e2ac86030e62 0x1ff406481270ed5 0x1e439586ed0766)) (q (w 0x22ac409411b88ca 0x1abc29688230226 0x44e3f481190a42 0x17940898471102d) (w 0x44e2fe81190d5e 0x1b5c409805b163d 0x204c3dd86190e2a 0x15842b885731046)))) (q (q (q (w 0x11c2089c7e90226 0x13a4578412788b6 0x180c39586ed14c2 0x240446243b3898e) (w 0x16442e585c1046a 0xecc2ab85fd104e 0x8d657881130a36 0x11402b852b1025)) (q (w 0x46c3398817020a 0x46e0ac81190e62 0x209c2e585951455 0x46c30185570696) (w 0x61c3c4874d01ba 0x146c11a87fd02fe 0x274a08dc1130fd2 0x4a45764235801a))) (q (q (w 0x110422388130e9a 0x4a608d81190a4a 0x4721d9c5911465 0x2bc208ec433104e) (w 0xffc08e46af89ba 0x46c08c8524823b 0x4a43fe86af023a 0x169c2e041138226)) (q (w 0x47641382348237 0x50a094c2330b8d 0x182c58c423588b6 0x205c0898ad68d5f) (w 0x18f423b882e8da7 0x13ac29081850ffa 0x131208cc6d30232 0x44c44a44778c22))))))))) (q (q (q (q (q (q (q (q (w 0x18da089c1190ed6 0xe5c1e64119883a 0x1bbe1b883cc8da7 0x208a378c4390a39) (w 0x15a440988958c32 0x17cc4b448ab8af6 0x1f4c0898aee91cb 0x44c41588e50ade)) (q (w 0x23ae22e871091cb 0x1f4c56c8ae11045 0x1fa424e881b019e 0x20ac47284a3102e) (w 0xb7414241138226 0x23964dd88169047 0x23924b4c49f028d 0x44c40f87e9094a))) (q (q (w 0x51e0a389691036 0x129440b88850d5d 0x51e0a3882f11c2 0x2252442c56f121d) (w 0x2b4c3758a3911c6 0x23962638b0e912b 0x243e21f8077015d 0x99c0f48877136d)) (q (w 0x15c3b5874d1242 0x4140638789008a 0xadc3fe817114c6 0x246c14981af061e) (w 0xd4c15a87d304da 0x1adc072807906aa 0x1bd456d86f90ce6 0x207c0a388131596)))) (q (q (q (w 0x75203cc7e90226 0x1bdc03c87bb0c32 0x204c3f48acb0dea 0xc0c4634079828e) (w 0x182c1818b1883ab 0x186444a882e8c33 0x207c3f480c90ed6 0x2b5c0a388130226)) (q (w 0x1e440d854b102e 0x155c38788aa8e9b 0xd441a9805b0e9a 0x51e0a388130fd2) (w 0x15f403c854b1035 0x205a03cc1470f76 0x51c3dd807914e6 0x51e21885c880f3))) (q (q (w 0x1c3e2e5841d0b85 0xe5421885710ddd 0x1d362d885c28ddf 0x122a3f4c5ad0b91) (w 0x4642e34877874e 0x18941758259064e 0x47435785ad104e 0x1ff441784e109e6)) (q (w 0x44c40f86410c76 0x20ba08ec0791056 0x44c40f863b0d5e 0x1f4a413c0791056) (w 0xbf417b876b01a2 0x18ec3fe882f104e 0x20ac089881f0c82 0x47608e881700f2))))) (q (q (q (q (w 0x1e441581131639 0x3444548816912b 0x1f4c41382fd0ed6 0x207c32087fd165a) (w 0x47403c882b0226 0xdc45544079912a 0x47622e848c8227 0x2622413c5e50a65)) (q (w 0x2c8c29948958c16 0x22a62ee85e50a72 0xd4c30189970905 0x17dc23648ab86aa) (w 0x974558491b89d2 0x168c4aa49218b2a 0x265e10c81ac9323 0x280a4ddc3350545))) (q (q (w 0x26d42e149d38a5a 0xa524dac5911632 0x3c37049dd9116 0x2126424800d0012) (w 0x24b4414c32f1051 0x98c12d82031232 0x12341d18a569423 0xe41d54a338922)) (q (w 0x295e1e683d5083e 0x6b2459c4a31165 0x192c10b8a61804e 0x231c31385df0a6a) (w 0xc0c3b44a738b22 0x27560bf89d49547 0x2aa621784390019 0x195c072888b0525)))) (q (q (q (w 0xb141014abf90fe 0x2b063158627043a 0x14ea089c5fb0225 0x139c4614ac38b42) (w 0xa5401984829187 0x1cc439486b710fe 0x6444114acb81da 0x242443a4823831a)) (q (w 0x169c3d64ad18d6a 0x2b662bb879a95af 0x1eaa4f8c9f10c05 0x15d43d24adb8c7e) (w 0x16c1c3887c95bb 0x6340c789f895c3 0x2b8e31e87b093f3 0x1eaa4c6c1c91319))) (q (q (w 0x169c4cc4aed8c76 0x2bc63d58a7f15df 0x1ebc31e8a250f65 0x1e8257ec2a90f62) (w 0x231257ecafd054a 0x164454b4b118b2e 0x15643d681a1162b 0x206258ec5570bf2)) (q (w 0x150a58fcab9061e 0xa52591c6b30dee 0x63c596c603158a 0x1cb43014b2f8322) (w 0x3c3604b318d1e 0x1492360c009001a 0x3243b04b33888e 0x147259ac60b11ce)))))) (q (q (q (q (q (w 0x1e9c250844109d2 0x157c3cd4b35966a 0x180c59a87a5163a 0x1e7c58f86570e52) (w 0xac43cd4b1d95fa 0x13b40d5837e966f 0x164445985350a66 0x15743d6852d118e)) (q (w 0x155c15a879b0f4a 0x2ce658e87b10bf2 0x2ce459dc4a70c0d 0x2c743d885f90aae) (w 0x2cee2ab8b3a9673 0x2cf62fc8b1d0f62 0x1e942ae8b150f59 0x1e6c59c8287167a))) (q (q (w 0x1ec42fc8557056a 0x3243d34b15963a 0x182c47388b30ec2 0x270259ccb1d0f62) (w 0x25244808b3d93be 0x17e43d789530efe 0x16c0ed868b0cae 0x63c58a8b350f4a)) (q (w 0x2c5657e879f031a 0x1e8259ac0e50529 0x1ec458a8b3f8566 0x1ec459c8ad9163a) (w 0x18643b04ad9963a 0x23e43d34b158192 0x264258ac5f9162a 0x238c55c8543061e)))) (q (q (q (w 0x16c0ed868b0cae 0x1eb458a87a50aba 0x1e6c0c9818d031e 0x264657e879f056a) (w 0x270455cc1a711e5 0x16c521877f0b6a 0x127c2968aa50f4a 0x5c43d7818f0f52)) (q (w 0xad43cd82b30f42 0x2bf43cf8ad90f56 0x2c562fc89910c0e 0x1dfc18185b51679) (w 0x21d406485030ec2 0x1e9425287a7154a 0x19c4484810500b6 0x2c5407282950d6a))) (q (q (w 0x1e840b889910c0e 0x1ebc0c8818f0566 0x1eac2fc8afd0f3e 0x264615a879b15b2) (w 0x76c56ec05b15b9 0x26462b78990962b 0x2c7622b84970285 0x19043d082f71631)) (q (w 0x26443d88ad90f56 0x169c4aa49918c16 0x2cbe0728b2e95b3 0x121e24e85f3090d) (w 0x151406a83810921 0x63c32b88e3052a 0x2c5259cc1930322 0x181c2ab8b390d16))))) (q (q (q (q (w 0x63c24e84870f5a 0x17cc57e879f031a 0x18da243c2b50f36 0x121c56d468b8b46) (w 0x26443d982b30f42 0x64422685d6890f 0x2b5c3184adb8326 0x2b6c55d8609070e)) (q (w 0x129c3d387a5089a 0x1ac42f986071166 0x39414a86b51212 0x2bf43cf84870f52) (w 0x27b256bc191031e 0x2b5c56dc55715ba 0x39414a86b30d1e 0x6440c782b50f36))) (q (q (w 0x121c3d48afd0f3e 0x6440c78b34890f 0x264431f87b295af 0x121e59f84870f56) (w 0x2b764c887b315c6 0x121c3d8855f166d 0x1e8258acadd0f42 0x1e6c59bcadd0562)) (q (w 0x180c398869313f2 0x2ce624387b1162a 0x14b459c8a030f49 0x2bf4597879e9673) (w 0x2c5457ec4870f62 0x2bc258acb390f52 0x121c3d887af0c76 0x2b743d089910f66)))) (q (q (q (w 0x180a4c8cb150f4a 0x2cdc3cd8b158ab6 0x121c3d889910f5a 0x1b4435182529673) (w 0x151402a84150722 0x238c43689ed0a86 0x2ce439887290d26 0x7b40c98001031e)) (q (w 0x156c56e8afd03e6 0x26443d68b370f36 0x27e2000c4870f62 0x1e6c2ad80011662) (w 0x1eb424387b1166e 0x208c3ce40019322 0x128457641ed8002 0xe4622581f38286))) (q (q (w 0x1ebc27a84e30d81 0xdc42fd8474890f 0x157c0f987a48d47 0x27e41c887a483e7) (w 0x7cc30187310d26 0x175c22582ad0f62 0x1e6c3d381910326 0x1aa40f687a10556)) (q (w 0x27e415b879a8723 0x2cbc3d888f70f4a 0x39414a86b30d1e 0x1db2411c191031e) (w 0x1eb413287ff14fa 0x1ebc15b87b10ab2 0xc94243898290db 0x2a943bf87430b52))))))) (q (q (q (q (q (q (w 0x22cc3d5816302de 0x1eb41228159069a 0x15740eb81050f62 0x21b43cd805b0abe) (w 0x155c0c687af031e 0x7cc47b87b083af 0x13ac0c2852683e7 0x1eac243c4410942)) (q (w 0x1e6c15b87b10c76 0x208c0eb87a503e6 0x1ad43b0868f0ce2 0xa5406382d70d66) (w 0xe443cf80e5050a 0x175c22581ed0f42 0x64c0c68191031e 0x1aa43d380010f3a))) (q (q (w 0x51e2d681468327 0x1eb20ebc5f111f1 0xa120f6c55d1472 0x64435481930c36) (w 0x64e000879d031a 0x18ec3d28af10f59 0x1ec4301855f0ab6 0x1ebc15582ad0f36)) (q (w 0x1eac56d88b283e7 0x1ec4157879b0c7e 0x1e9c0f987a10c7a 0x7ce0c9872b0d1a) (w 0x63c0f98b350f3d 0x63e0c986b10322 0x63a0c9c5a70a91 0x63e000879d019e)))) (q (q (q (w 0x7ce00080cf0f39 0xe463158949120d 0x112e0f988b30f4d 0x18ac30dc4f70ec1) (w 0x1a3614282d7018e 0xadc063861b14e5 0x1e9c2fb80010f3a 0x186e0c787b303e6)) (q (w 0x182c31582d70509 0x1aa4063876109ee 0x6340c88ad70d62 0x1e9c2fb80010f3a) (w 0x1d0e0c787b303e6 0x1dfc3b084f70721 0x19c408280df018e 0x17dc000879d0f5e))) (q (q (w 0x182c02d81f30f4e 0x27e21c8c18f0f66 0x1e6c1c8869103da 0x1e943a1879f055e) (w 0x17dc30384a502e2 0x63c3d981f30f4e 0x186c3d0844b0f56 0x1cac30141ed8ade)) (q (w 0x13dc31543918d52 0x186e2d782ea8897 0x1ebc30589b51632 0x180c3d085570d23) (w 0x13dc46347438c82 0xcb440c477f8ec2 0x1ebc4538893043a 0x149a3cdc4e90bee))))) (q (q (q (q (w 0x1e7a3d2c4410942 0x1a9c32b8ad70f36 0x13a445382d7050a 0x1e9c2fb818d0322) (w 0x1e740c787b303e6 0x1cac3a1479b8002 0x1ec40c787b30d52 0x1a343cd87ab03da)) (q (w 0x17dc0c681910c16 0x63c3d981f30f4e 0x18c20c7c0010f3a 0x15a40c941ed8bbe) (w 0x1a362b7854a8327 0x63c3d481f30f4e 0x1b063d786c083e7 0x1a4632086910f41))) (q (q (w 0x13e43a1c02706fd 0x17d431685350a66 0x1e9c2fb844a8f37 0x64414280cf05ae) (w 0x112e000879d031a 0xccc1968907150d 0x1eb63d784f11032 0x1ec43d686910f55)) (q (w 0x22f4225469183e6 0x1a443cf860b163e 0x165c21e85ca8897 0x112c06387608d23) (w 0x2c62225c0010f3a 0x1dfc3d3479f85fa 0xa1406780c705ae 0x43ce818d0322)))) (q (q (q (w 0x155c0f987b10722 0x2b8a0c6c7b30896 0xe9a0c8c18d03e6 0x261447586310b4e) (w 0x1c4c21e86c10c22 0x63c3d48ab70a4a 0x125406787a68723 0x1e740c787a90722)) (q (w 0x1ec40c68aed0002 0x614576418f83e6 0x7cc3d880c70ec2 0x6340c780010f3a) (w 0xfba000c1910f42 0x17b4462418d86ae 0x6462f88a44831f 0x14aa089c4970225))) (q (q (w 0x9a44f741f38942 0xe462fd896e86af 0x1bba1d9c5f50765 0x138444343ef892e) (w 0x14ae0b08a648897 0x2be2360c49b1565 0x17bc53946ef82c2 0x1dfe2fc8a368ec3)) (q (w 0x22c23cec17514d9 0x15bc3b047a18946 0x132426683e28ec3 0x406289ce8993) (w 0x27f42f085308f4f 0xc0c27b862b0c5a 0x1ea60078a0c8a63 0x190a3d5c99d1519)))))) (q (q (q (q (q (w 0x98c2e546438002 0x140c51a87868f5b 0x16a42a447af901a 0x139440489d10a93) (w 0x179c14a88db036e 0x1ec6523826b0bc6 0x1ece30684e511b5 0x181c2ef849f0f35)) (q (w 0x17b440285911632 0x208e0ea84f70606 0x1e6c2d883c70b81 0x177c10186070c96) (w 0x16441d98b19034e 0x1ec414483030bda 0x39443a86f90d6e 0x17b440688230f5e))) (q (q (w 0x1f9c15a87b90606 0x201c27b88030552 0x291c4e881d509e2 0x18b23cdc56f0f66) (w 0x109c1dd47b1880a 0x13cc27089d08f67 0x16ac2d48901145e 0x21fc4ee81af0aa6)) (q (w 0x20241c0866b0cae 0x16c32a887b020a 0x1e6c4a385ed101a 0x3943d088070f5e) (w 0xaa43f3854b100a 0x21fc4ee46558ade 0x229430347a18cae 0x17b430087b90caa)))) (q (q (q (w 0x195615a856f08ca 0x1da432a80c91005 0x110425646558f36 0x150a3cdc5210a46) (w 0x8a411387af91fe 0x8a61c38540844f 0x14222a0c60b0bd5 0x208e34d880d8dfa)) (q (w 0x11a2436c3870905 0x194432183e30996 0x81c0ce48878002 0x33c06182c29127) (w 0x7740ed8207019a 0x21d2161c00100b6 0x13bc29148bd95ee 0x125448d48db887a))) (q (q (w 0x37c282848091ef 0xe4e368839291ff 0xbc368c0cd0ca2 0x246e00080c3020a) (w 0xa5c06b80330da1 0x21fc55d891b0272 0x1cc439486b70ce6 0x37c2268603117a)) (q (w 0x179423a46d18002 0x58408245db8bb6 0x19124b7c0df1237 0x400146458002) (w 0x191e00086468007 0x1942228c00108a1 0x432446518002 0x193e000864e8c93))))) (q (q (q (q (w 0x1a6234ec0010d39 0x434a46998002 0x91e00082468d2b 0x36a326c0010c99) (w 0x406940db8002 0x7e600081f881a7 0x29aa410c0011041 0x435649838002)) (q (w 0x600087bc8d5b 0x171610d82110b89 0x1ef602e86450cb9 0x66e0cd864f0d05) (w 0x3c004800d0e39 0x19441f1485f90be 0x26d60c0834c9323 0x238c14a85d30a85))) (q (q (w 0x273e39887290d6e 0x170a4eecac50c05 0x3cc24649ed8ae6 0x16442e549ef88be) (w 0x1ec620187b093f3 0x1dc230dc61b12a9 0x283606789fd818e 0x28be10f821d0269)) (q (w 0x5e14280170335 0x66e10e82150699 0x8560fd8201060d 0x7160e283a30aa1) (w 0x28de28084ff0dbd 0xa4a31cc32d0c71 0x217a522c26d01ca 0x15842a74a478c76)))) (q (q (q (w 0x180c48981dc94cb 0x29ae0db89049227 0x29b60db80dd052d 0x21da539c15f0209) (w 0x77253ecadf08ae 0x3943d04a87836e 0xe4e3288392951b 0x2a9614a85d51575)) (q (w 0x298629a8a610a65 0x148a56bc2d70511 0x270c55d4adb89d6 0x1cc435b80e51387) (w 0x23da56ec72910fe 0x1f405448f788ae 0x2b7e187863680fb 0x21b2571c1950509))) (q (q (w 0xf41d34aed90fe 0x9be137828495e3 0xda257cc2710521 0x193c1234afd8d9e) (w 0x1a7e34f842c963f 0x19221dec05b0779 0x1942597c699036a 0x11c2598c0d901c6)) (q (w 0xb45524b358bf6 0x1942552c0e5005e 0x13c45924b378066 0x3ac4458726964b) (w 0x3b4324488b8a06 0x2ce601981dc81db 0x2cc4328838f0905 0xd9c25a844e967b)))))))) (q (q (q (q (q (q (q (w 0x73a227c6cf07c6 0xcd40aa803b0472 0x1d7a59fc1791376 0x1c8a5a0c7671376) (w 0x9d62c381f704ea 0x12aa5a1c5a50a85 0x2d161e883cf0882 0x194424180491671)) (q (w 0xcd431b4b399662 0x161413a4b478b4e 0x1fec152881084eb 0x2a8e17b8aa29693) (w 0x2d2e3b382a50ed1 0x2d363f389e70f0d 0x4442218aa90481 0x23640a885230c6e))) (q (q (w 0x6fa120c58b02fe 0x23660ed81df044a 0x2d3e26f84ef13a1 0x2a263b38a890fe5) (w 0x13fc47f8b4d054a 0x120c01981da96a3 0x27825a9c0e30092 0x1e724f0c5f91546)) (q (w 0x27e23cec6e300c2 0x18643b349f98ae2 0x2d5e13b89ba96ab 0x231a5acc7fb0f32) (w 0x4343ce4b5b898e 0x27242788443025e 0x145404d88070e96 0x11a432183f307f2)))) (q (q (q (w 0x914400808516b6 0x77c0d98387071a 0x6540d581db11b2 0x1a4c30089e11546) (w 0x1cac37687310cce 0x1a1c32f872f0e0e 0x21fc23f83530c8e 0x1e1c22686030e52)) (q (w 0x2cfc403479d8ed2 0x135423483f30a2a 0x14fc1c3838d110e 0x1cbc383872b0dda) (w 0x21fc226847f06a6 0x7ac0df49c98e52 0x2364449819d03ba 0x9dc4e48810837f))) (q (q (w 0x1f9c3c387690f3a 0xc13a88bd01aa 0x1a1c3278683037e 0x113423f83530c8e) (w 0x1cc4349872910fe 0xcf23cec2830c06 0x7bc0f5820b063a 0x1e4a0f5c893033a)) (q (w 0xc0c45689bb09e2 0x7be5aa82771682 0x6bc0f7863d16b1 0x1e7432081eb03b6) (w 0x191c32786bb0d06 0x32406681010206 0x1cc434986c70506 0x38c06c80e501aa))))) (q (q (q (q (w 0x11fc1a988bd01be 0x180c394887f089a 0xbde17b8b5a83df 0x2d2c4b682f50699) (w 0xa943fd431d8676 0x164459287f28f3b 0x11a432183f30a2a 0x1bb4152876705ee)) (q (w 0xe1c39787070e56 0x1a1c3278683037e 0x1cc434983530c8e 0x21fc226847f0506) (w 0x1e1217bc6030e52 0x284152874906ae 0xd3246cc2831126 0x914042809b13b2))) (q (q (w 0x23640ed81df044a 0xfe45a5896d05ea 0x221c26a846907e6 0xe1c1c682f71692) (w 0x1a1c3418275037e 0x191c32780030cbe 0x32406681010206 0x37c1a981ef0676)) (q (w 0x11fc07280d901c6 0x1a4c141844d117a 0x1cac37687310cce 0x26e301872910fe) (w 0x9d4505840f07c5 0xd4459880030c86 0x7be23e80d901ca 0x201c3b48277167d)))) (q (q (q (w 0x1e1a112c7e70f0e 0x6bc31e87e716ae 0x113c26c84190a8e 0x238c39586ed146e) (w 0x194406f80d50192 0x9d432286fb0c92 0x6fc22687290006 0x191c343864f0d06)) (q (w 0x39407180cd0186 0x12d414187310d26 0x1cbc36b84670772 0xbde23e81030c06) (w 0xbdc1eb84cd0a11 0x1bf406f809b096a 0x38c06680c30c8e 0x77c127842c85ef))) (q (q (w 0xf74505822503d6 0x3540f78a370c86 0x1aec324847d01be 0x14fc00182750dd2) (w 0x1a1c3278683037e 0xa0c07280e30c8e 0x1bf406f850883d7 0x284a112c0e30c8e)) (q (w 0xf641128641169a 0xbdc23481eb07ae 0x1a4c3638729089a 0x1b5c39586ed0e62) (w 0x32404d86030e5e 0x37c07280c3019a 0x1e4a0f5c1030202 0x285a112c177030a)))))) (q (q (q (q (q (w 0x91403880a1054a 0xbd4112831d026a 0x12d41f1840f1696 0x1882038c33b098e) (w 0x77c0ce820f0416 0x2d24112831d048a 0x7bc25c8b511696 0x113451b807108d2)) (q (w 0x38c072887f0506 0x1422038c33b01be 0x82e1ec80a187ae 0x18ec5a482a516a9) (w 0x7ac19d80710416 0x192437e868304ea 0x191c32780030ca2 0x1a4c3948283089a))) (q (q (w 0x1ce437687310cce 0x180c39786d70e56 0x30c06680c90136 0x40406f80e301ca) (w 0x1a240df40718206 0x1bf437f853f0cfa 0xa0c40f8509167e 0x9dc3c483df07b6)) (q (w 0x186441741eb80f2 0x1c43b581eb15a6 0x39407180df0206 0x1bb4398869301aa) (w 0x32404d86030e56 0x224c5a94071819a 0x7ae3428b390ca2 0x1a04001819d16a5)))) (q (q (q (w 0xe43f81f104ea 0x22ac0f587030a11 0x1cc434980cd0186 0x1c424184130506) (w 0x12d4226872910fe 0xc26486030136 0x7ac04d84830826 0x33406180711156)) (q (w 0x1cc4349872910fe 0x83e22682830c06 0x83c13ac28b057d 0x754408420f8c02) (w 0x60c3cd41d58ed2 0x2c3c3be88630eba 0x7544b780550c02 0x119400183e309aa))) (q (q (w 0x7ac064867308f2 0x21fc06680c31156 0x180c39886930e52 0xbde263844d0506) (w 0x202c0ea84d507c5 0x29b41c941d5898e 0x25bc18a894f00b6 0x140c17b81d502c2)) (q (w 0x19cc35b84b5041e 0x26c24184130192 0x30c03888ab03d6 0x1a4c394887f019a) (w 0x113414186030e62 0x1a1c34181be83ab 0xe1c1c486470c9e 0x14241ec844f00b6))))) (q (q (q (q (w 0x104c39586ed0006 0x22ac0f587030906 0x1ca443f80cd0186 0x113430187310d26) (w 0x1c404d860104ea 0x143c082420f8506 0x1142b883d085ef 0x2a1c44981da863b)) (q (w 0x193c1c98683036e 0x200418e82f687af 0x19cc40583e306c6 0x7ac24184130702) (w 0x33406180711156 0x1cc4349872910fe 0x75423483610506 0x1134301872b0dda))) (q (q (w 0x142c255809b09fe 0x11943008479041e 0xf3a107c20f0c82 0x10942b889990146) (w 0x148c26f89d10b5a 0x57c3a580a38886 0x1cc4339810502b2 0x1ca443f84830702)) (q (w 0x20041f8876906c2 0x1cac376846906c6 0x28a18ec44d0c06 0xc7402a874b0306) (w 0xf8c1f883631002 0xe044058769100e 0x1a4c45581eb0906 0x11a41b082830e62)))) (q (q (q (w 0x21fc47f872b0dda 0x28e22686030e52 0x2d1218ec58b1449 0xc7441f43db8ae2) (w 0x180431e83db0fda 0xd841c0847908ca 0x1cac3768469008a 0x1134394887f0906)) (q (w 0x1cc4339896f00b6 0x6dc4b043df8c06 0x16c024839307be 0x83c28180a312de) (w 0x1cc433986b703aa 0x22ac06180cd0192 0x21fc03884830826 0x26c22686030e52))) (q (q (w 0x2b2c4a08b528147 0x1ca443f87310d26 0x104c25a850883ab 0x22ac0f587030906) (w 0x1ca443f80cd0186 0xa0c30187310d26 0xf64284420f889a 0x1b3c241841306ce)) (q (w 0x21fc45581eb0e06 0xa0c39886930e52 0x180c39586ed08d2 0x83404e43df889a) (w 0x9c434e824b03be 0x14241f084b90e46 0x5cc0df81b1010a 0x197c33d86870d06))))))) (q (q (q (q (q (w 0x634323864f0586 0xe1c1d78389020a 0x83c23483df00b6 0x1cac37686670ce6) (w 0x1c0c24184130192 0x33406188ab03d6 0x1cc4349872910fe 0xcec22682830c06)) (q (w 0x7544128392810b 0x1de400185fd05ea 0x1a4c14185830b0a 0xe39488e30e62) (w 0x2d0a04ec8af0ff5 0x29b414a83190ba6 0x2740b9c6d1036e 0xc1f184d5054a))) (q (q (w 0x1c7c24188e30d6e 0x1cc434988ab03d6 0x1ca443f88ff0506 0xe263844d0c06) (w 0x56436f851f10b9 0x414324842707ea 0x16c1c483bd095a 0x131c2338003075a)) (q (w 0x19cc23c84650c02 0x32439786d70e62 0x120c45580c3019a 0x180c394887f11fe) (w 0x224c0ee4003889a 0xcec5a5409d83b6 0x1840a389fa831b 0x57c3a48a1700ce)))) (q (q (q (w 0x15c426f8045020a 0x1fb40c2879b07b6 0x18040c682a50fe6 0x1cc4339847908ca) (w 0x1ca443f84830702 0x1cac376846906c2 0x5cc2c5844d0c06 0x238c35b836707e2)) (q (w 0x22ac0f5871f0d9e 0x1cc4349872910fe 0x1cac37684690506 0x21ba0b9c44d0c06) (w 0xb94310852109e2 0x7c442e87790d72 0x5642c0858703ee 0x12b408283e30c9e))) (q (q (w 0xeb402d83630712 0x23fc001846902e6 0x11e42328601010a 0x1cac39c86ed0ce6) (w 0x7ac24184130192 0x21fc06680c31156 0x180c39886930e52 0xe19d844d0506)) (q (w 0x2161528b550ff5 0x9c42a1822f0635 0x6dc14b82950ba6 0x75432383930d76) (w 0x1adc33480850bfa 0x21fc24188e30e62 0x22ac31d833b0e52 0x21402d82f6810b))))) (q (q (q (q (w 0x104c05180030a06 0x33406180710906 0x19cc43f809b0192 0x113430187310e52) (w 0x39415287b68007 0x1edc4f38a7a80e3 0x26e31e84d8810b 0x1c43dc80850f01)) (q (w 0x1c600180e501be 0xe3c3e3852d14a5 0x1efc32180a38056 0x2120b9c3810f76) (w 0x2163dc860104ea 0x1e020c6c6471019 0xf6c3df4085810a 0x2144b780450762))) (q (q (w 0x11e4232860106c2 0x120c1c087310ce6 0x180c394887f00e2 0x21600187b9089a) (w 0x1eec34b86fb0135 0x21fc24184130f92 0x229a04dc4b50f72 0x26c26a87cd0606)) (q (w 0x17f40428469098e 0x3243b1872b0dda 0x1ca443f807110ea 0x1904001844d0c06) (w 0x1e02042c0030f72 0x19441f188ff1442 0x1f243dd81730712 0x120c20980c3019a)))) (q (q (q (w 0x21fc0388875089a 0xbd415286030e52 0xc0648763010a 0xa240868a9a8137) (w 0x2b2c368826b0f02 0x194459e802b0712 0x131c25a80b907c6 0x1f243dd809b08d2)) (q (w 0x30c066872b0dda 0x21d422684830826 0x180c394887f00e2 0x1d8c17a82a50f6e) (w 0x1f1404285fd0192 0x1eec0c6409b8006 0xe0405140b98826 0x5ce134834c8147))) (w 0x1d14356820510f2 0x1f243dd815f0272 0x18d8b16 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,56826646987983072070380302455825514500),(1,54710091988563471920439337),(4,1053962173398220933),(6,1053962173398220935),(7,1053962173398220947),(8,702641815212294172),(11,6247145584145743035067464222392326),(14,7674638256168252850309),(27,6494006103054195196039),(56,54710091988563471920439319),(60,1491011),(62,4219246329085289787507094672441476),(66,58035117819528148075339861),(73,113260906021007),(76,370272078236985594391291418254612587675654),(77,448185073570311966920175951948),(78,732948758678933967724783665156),(80,12913153249393756446750),(81,60755237807130517224882183),(92,27915735258040994806122047535008759812),(94,945855437886111891),(105,25389877416327517323706372),(107,170428463505427),(109,119996218156275477900427295),(118,119989097627488584571437060),(137,120960709206217),(139,16980386005),(140,14027448510),(141,129757943226576),(142,120411020517526),(147,1098999269854716051),(148,1071986467646464175),(152,66497856896837421320347788),(161,118761551708361),(163,127557242003632),(167,8080394567646874615950),(185,869299194304921745),(189,869299194304913553),(198,231987171337159960192838373661553236668777225556901892),(199,139104932954300),(200,136903963369685),(201,16711999714),(205,1067459227310989472),(206,1315079681447600132),(223,402943177485957363023024755741180993519620),(226,8560329705974398263431),(235,136904768659657),(245,556758782783325891885875440008203553882116),(246,1949923),(247,309073252166776763560103640762858303289454459520860164),(249,123709353959560),(252,32038895686789422668677150),(255,8781695134059420057773),(261,1576312652513779742),(266,864795044384989340),(274,869283249305419806),(275,886458763716739078921877053478),(276,108202919607636519910301769),(282,118761551634579),(288,557139516014960345132813230230),(289,71937838568131166416920721),(291,14905446628855839596585),(311,1387141674538803236),(319,1099002567986733203),(332,2109625640725028670359478737354774),(336,105014636109975),(360,1098997070630109389),(361,1532059),(365,1134992872366907445),(369,7084252354570109820981),(371,1053948428361834670),(372,1053948428361777309),(373,1139539361538744494),(384,16980025517),(388,1135012671898681500),(389,1130533811484336284),(390,1098997070764351684),(398,16980041909),(402,1053948428495978655),(406,128655679742124),(423,80273342496835),(427,106115489849489),(428,108311694327940),(429,109411205955716),(430,116008275722372),(431,124804368744580),(436,1459212463857246212),(441,990910679573143685),(447,954875284611965060),(456,1013430876733325513),(457,252563344724350999821138575364),(462,972895730502393991),(466,963883583378350214),(467,1035941177416278150),(468,1035945575462789254),(469,1035945575865442438),(473,16980082875),(475,8560262141533687939208),(491,27038940035552090550680900675133361399526603145220),(493,74961296977444191730172040),(497,15053020595190753755202),(499,112709740839044),(500,113809252466820),(502,120406322233476),(503,118211795869897),(509,130567973429475023482552332),(512,130857454641328),(520,13208337187768711651407),(532,99135754568059523376398344),(549,16980336853),(551,67797524066767954539052582949081333764),(552,262468981064678267941168398340),(561,981902380739747986),(567,120960776315076),(571,120960977617050),(579,1013427027637182621),(603,12986944727088527310875),(605,972894631259349149),(609,1062977069368484009),(612,123314344747336099095494722),(661,10551960984264655495182),(663,9003060565444990222501),(664,1139544860438995101),(667,129757942939812),(670,1949907),(672,1139544861311647922),(676,127558852821199),(677,136904768676053),(708,1117012568181407864),(709,235),(710,1265541735216627743),(722,201218077605934),(738,1071984268623061157),(747,1878068121400131634),(749,124809335447748),(780,16980025501),(781,1139539361538752701),(785,1044959372659728548),(790,139104060407996),(791,1540284404713701407),(796,1126030764431302828),(801,22972247214609227875139588),(802,1751936540138848260),(803,1769950938648330244),(804,1787965337157812228),(805,1121526065158439108),(806,32038895664264827462058000),(807,1823994134176776196),(808,1842008532686258180),(809,9224471039422762541239),(810,1139547607808778304),(811,3383607),(812,3547445),(813,1860016886029533206),(817,3318031),(818,3481873),(819,3547409),(820,869298644079050780),(824,3514649),(825,3547417),(827,3514655),(828,3547423),(831,3252517),(837,1556591),(838,16711868629),(839,3481897),(840,1139538264174731440),(841,3547433),(842,1769972931565568044),(844,1783483730447679532),(845,14499618272979467206722),(846,1819512527466643500),(847,262472305868950137102397882384),(849,120960574963913),(850,122407650373614628820762655),(852,3416373),(854,51509735027119074808543427315323944964),(855,2072764),(859,3547447),(862,5030552625516973389041000359534712),(864,1013430876867518665),(867,3547457),(868,3252549),(869,1265559329550417942),(870,80273342496875),(872,20106683059411697638486179453252067359),(873,70126220906302428560302276),(874,3481929),(875,3514697),(877,756685010740740136),(878,900800198816596040),(879,14610298737421724516418),(880,954843394345042004),(881,864771401797632064),(882,1134987379439861884),(883,118211795820694),(886,3416405),(887,3468280650073100247066),(888,1013430876934611145),(891,3481959),(896,963850593599782998),(899,3514721),(900,819735405523927094),(902,1035908187637710950),(903,129757943029936),(904,118761685926023),(905,123709555335328),(910,1008886589873487968),(912,810728206269186100),(914,657604719426961424),(915,11437373174605322534943),(921,76472675594872015193186460),(922,130857454805197),(924,3416445),(925,8302007721203017785480),(926,1099005867595505865),(929,954875284611965093),(934,1062977069301235887),(935,8486403092793753395252),(944,1139547609687818408),(950,129757875667113),(959,9335178529859219923118),(965,711649014467035166),(973,9150598491436738052256),(974,1135013221117165622),(975,139104999710877),(976,15237433991081509568534),(977,1139516271324741790),(978,1013430876733251744),(979,222655534047238),(980,8634058124478226407589),(981,1035937876733272169),(982,1062977069368320145),(983,886458763938104537795170590758),(984,139101979844796),(985,12102005421855090458632),(990,178283314408939000453610389508),(1002,123709823844559),(1012,127557309161648),(1013,7379517371482253041727),(1023,127006345134249),(1034,1139540462392541341),(1036,2072766),(1038,1053948428160475281),(1040,1787965339640979460),(1041,262472306053458110236139733022),(1043,1099008067021463748),(1044,9224218816401206665373),(1046,1116972980930379896),(1048,2048111),(1060,981901280825409620),(1066,981902380337037398),(1071,1008926177124515936),(1078,12618036865013211799574),(1081,12618036868861838114889),(1082,1540282755446382614),(1083,69521204589670402503540870),(1084,128655814025388),(1085,3468379737510031573000),(1086,436896997308620808),(1087,3383639),(1088,886458763716739087168616841238),(1089,2547993),(1090,2040024),(1091,3791296842547661555304992802129661419673665540),(1092,26297162157928486757777430),(1093,103374594995273491332653087),(1094,1396149973036736534),(1095,11437373172956055117855),(1096,139104932954332),(1098,16980123831),(1099,12617964806318856790047),(1100,7969952822025367494789),(1101,126456656355462),(1102,8707854093673298853940),(1103,130304208502836),(1104,130306355986516),(1105,8006697641899207491636),(1106,8006751685094735937600),(1107,139104597278908),(1108,8560239617486827618436),(1110,139102986404021),(1112,139104932921560),(1113,136904768757973),(1114,123709488275606),(1115,7969804170244597121076),(1116,16778797215),(1117,12654934865557425012774),(1118,4464580491881843695638),(1119,1049444271125954600),(1120,1139544861714432196),(1121,73752777004220180550230217),(1122,139104597409980),(1123,16980345020),(1124,139104663568468),(1125,131407344517292),(1126,16040542380),(1127,76473782561670217097289904),(1128,1103491867922202676),(1129,968384434159108228),(1130,129757942775983),(1131,1098999269854732501),(1133,123708816752797),(1134,1053947328648847525),(1135,139101979771037),(1136,139104932790473),(1137,3383655),(1138,2072669),(1139,1139548159779184797),(1140,1126020867819806867),(1141,120411020517511),(1142,206716306792489),(1143,1099005867595538637),(1144,954868682508214356),(1145,1139538264241578148),(1146,9003029041897000100018),(1147,1139534415213011140),(1148,1121530463204843721),(1149,2072814),(1150,1396149973036482579),(1151,1540281106178916383),(1152,1139539361270243502),(1153,1387141674270367780),(1154,1396149973036736550),(1155,1139539361270186141),(1156,3514711),(1157,2810167),(1158,864791192402665526),(1159,7563957791726800871560),(1160,1099005867595505860),(1161,4464580466589988864008),(1162,1400671166997774358),(1163,130857454665901),(1164,16845750444),(1165,1261043631872196616),(1166,3468379737511575330854),(1167,1071984268556165296),(1168,1044958822098378921),(1169,98966516178996),(1170,7010605009111549714582),(1171,1261030437799772177),(1172,8634116660276118233255),(1173,12101532526851584983081),(1174,1053946228801650845),(1175,7084401004151520624668),(1176,990912328638914717),(1177,1139544861714432164),(1178,109961632456776),(1179,900812295524917382),(1180,180871810433032),(1181,12080873557),(1182,100067639189659),(1183,71333560125763489279221905),(1185,92368641007625),(1186,1044959372659425413),(1187,105563586043937),(1188,16979976351),(1189,31433842382079912250097672),(1190,963849490866184201),(1191,1261038134985228295),(1192,9224227824150620070042),(1193,1396151622304055327),(1194,16980492478),(1195,1121513960731312182),(1196,819741999438938135),(1197,1396146124611698710),(1198,12101951365465422479368),(1199,6653234531235698502208761184698376),(1200,11437373174605322436639),(1201,137454926880927),(1202,62870636653085369849487502),(1203,7674624745369370738828),(1204,16711868617),(1205,120960776315013),(1206,106115690315806),(1207,1261055728781877256),(1208,8781704148955860033681),(1209,1099002567986733211),(1210,15973441695),(1211,1400667318371532822),(1212,10920940906132697063462),(1213,124825649627337670324174870),(1214,100066027806774),(1215,62870636662092569238446216),(1216,127558852591782),(1217,421967749342159459622661963987299036446724),(1218,120411020517574),(1219,9150553435095270719608),(1220,16778797239),(1221,109960826789897),(1222,1071984270166646959),(1223,995397782700515474),(1224,262470492037476332790507159556),(1225,1013430327178428573),(1226,1121524414547656776),(1227,810740302977540228),(1228,130856984846512),(1229,75564874335441879278280861),(1230,1035937873579024425),(1231,1396149973036736543),(1232,1035945576267300947),(1233,15503769766),(1234,108202919607636519171989542),(1235,7010550965916021211281),(1236,9150553421901131186296),(1237,16778125375),(1238,9003029036947452944562),(1239,8781587041620981964945),(1240,130857588760753),(1241,130857454854342),(1242,7121298999746992775313),(1243,1556652),(1244,2048063),(1245,824256599485046934),(1246,170432557146134),(1247,1130537662727880868),(1248,128654538801311),(1249,103374594950228149008785430),(1250,7010483411371250819207),(1251,16980123807),(1253,108202698242201285109932073),(1254,972895731106570441),(1255,113945317250806005604073494),(1256,981897982156210240),(1257,15503909065),(1258,1013416031648350367),(1259,1261048030589878294),(1261,1396149973036711967),(1262,20871848040),(1263,139104597016749),(1265,105563585945664),(1266,869298093987979421),(1267,16980041887),(1268,2072807),(1269,1139542110049312935),(1270,130857722839209),(1271,118761685704851),(1272,18858582120),(1273,544992731664138248),(1274,16778715295),(1275,127558852673712),(1276,139102181204144),(1278,116558702215221),(1279,1139531664957284516),(1280,1892542),(1281,127008761372873),(1282,1135012121739755550),(1283,1098999269787607236),(1284,8560194582591139094664),(1285,12101532530700077023273),(1286,14228357173),(1287,12101532540045925842961),(1288,8633891475346074869905),(1289,138551350992993),(1290,1135044558003863582),(1292,1396146124410372127),(1293,2072783),(1294,7637744768021773295756),(1295,70730204196258027646017668),(1296,106115489849501),(1297,1044962122311065775),(1299,118211795796118),(1300,9335169515514481582200),(1301,15705055404),(1302,89464348038150891455676424),(1303,1067474069577007261),(1304,1117012568382709880),(1305,1040450275608019076),(1306,139103925870751),(1307,119687567288493311217205314),(1308,2040039),(1309,2941239),(1310,11745460383),(1311,1053946228801527965),(1312,2287643984012358369288),(1313,2398324448454615752712),(1314,1396163717401862197),(1315,8265123243004034785401),(1316,128655813984433),(1317,118211594076231),(1318,118211593429015),(1319,9297978721614351212598),(1320,1098981675722252452),(1322,8560262142083443769477),(1323,591805464962424588981524570308),(1324,16980287693),(1325,7674633752569565028492),(1326,16778649759),(1327,963857187447693335),(1328,73753182904654541010337960),(1329,1396151622304153631),(1330,130857387704486),(1331,11437445232199360462895),(1332,11437445226701466550279),(1333,11437445230550093045801),(1334,11437445230550092947487),(1335,215511728767022),(1336,1076486768202145926),(1337,1261024939570503688),(1338,1013428677307343008),(1339,16980590812),(1340,16980345051),(1342,75264118746180303827091656),(1343,128658364178609),(1344,127557309145264),(1345,118761551708356),(1346,1134999473195065384),(1347,89464348038150891925479432),(1348,9334872255941459755036),(1349,16980123829),(1350,1860038328989442086),(1351,1116985074954018856),(1352,62870636653085369849487496),(1353,1098999270056042692),(1354,1099005867595309229),(1355,1099008067021627556),(1356,1134999471584190504),(1358,123709823819977),(1359,130857722839121),(1360,12618036868861838041110),(1362,12618969110134265028615),(1363,12654961887705280823366),(1364,8634089656273023344775),(1365,1099002018902237397),(1366,12752134319),(1367,15200585535083281694728),(1368,1062977070509400240),(1369,1013430876934627529),(1370,123709555286176),(1371,123709488177312),(1372,1139538264241643693),(1373,1540278906820018231),(1374,16980385949),(1375,1860038328989499447),(1376,76473782561669116780339374),(1377,9003029034199143522468),(1378,3088695),(1379,1126034062765080754),(1380,1013430876397641885),(1382,136905574064343),(1383,1040450275608510671),(1384,1400671166997897238),(1386,136905573990601),(1387,1098977826827436093),(1388,16980435134),(1389,1013427028106674333),(1390,1697904892972613687),(1391,1949759),(1392,3800466176181677662239),(1393,1387199398966370354),(1394,1013428677710028996),(1395,1556655),(1396,138003206561927),(1397,232751467765222564116929134614),(1398,15237474523479968129046),(1399,127008694149296),(1400,1035941177416278159),(1401,8818485025670910410912),(1402,123709823836361),(1403,23019331688),(1404,1396149973305188390),(1405,15571148998),(1406,1837514832556367876),(1407,1013430876934234269),(1408,1121530463204942039),(1409,123709823385745),(1410,139102516682909),(1411,1044962122311262409),(1412,2048231),(1413,1013428677710028960),(1414,130857454854334),(1415,2072796),(1416,139104597156028),(1417,1695934),(1418,206716307038249),(1419,9003074085040837599413),(1420,16980590780),(1421,8043649714781443809426),(1422,14430150857),(1423,2150098845719447346883892655210500),(1424,16980123821),(1425,11474370266987869519910),(1426,1139540463197888669),(1427,139102986444957),(1428,1261048029985816593),(1429,16980541660),(1430,4464580470438883541014),(1431,17613609726801645310645872814238875652),(1432,1842020080779714564),(1433,123709554950289),(1434,120960776315090),(1435,15089756444154457636868),(1437,1121530462734983273),(1439,569520426900938313425690534038),(1440,53803323994527478711566364),(1442,614088385079247602024996962440),(1443,15503646879),(1447,8302030241949530955840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2607348,get4 s2607348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2607348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4140eac04507b5 0x28c1c980b9031a 0x18041b083630f7e 0x1adc3dd847908ca) (w 0x30c06687310ce6 0x113424184130702 0x1ca443f807110ea 0xbd415287b70c06)) (q (w 0x1d8c04287c5030a 0x26c1ec80030192 0x12b4221807a80e3 0x28bc29085230356) (w 0x4d43e68b2513fe 0x1c423484c709aa 0x1f140c2809b07e2 0x113423c84650c02))) (q (q (w 0xbd4301872b0dda 0xc0648763010a 0x1c430c8a8480e3 0xe00180c90ec6) (w 0x1f3c3c189e70fc9 0xc16040718c7a 0x3c39040858c02 0x22e42f189ba8137)) (q (w 0x1f3c3c1809d035e 0x193c34180cf0206 0x39406a87310d26 0x22f406f80e301b2) (w 0x21fc226847f06a6 0x21406686030e52 0xbe44db40858006 0x227c31340a39442)))) (q (q (q (w 0xeb425640b98c16 0x14241ec844f0a42 0x1f4c232878302f2 0x63638187dd0fc2) (w 0x1f9427885f50171 0x18f406787dd1276 0x2e600180cf0fa2 0x10bc221800900f5)) (q (w 0x87c2ce860d095a 0x18ac29181350a42 0x13c459282fd0bea 0x26a0f8c58b030a) (w 0x46404dc009001a 0x12b4292818d07fe 0xf64259844f075a 0x1f4c23c846507ba))) (q (q (w 0x162c3ee81850fc2 0x11a42638240831b 0x35407181ef0fae 0x104c20784831416) (w 0x1f4c43f844d07c6 0x1e0c0c680a10fc2 0x6b2050c7030fba 0x14e4004834d0422)) (q (w 0x18842b885ad05ae 0xd841b183f70fae 0xf8c1f884d508d2 0x1844050850711fe) (w 0x18dc2ec85df0c12 0x1ce437683230c6a 0x1f940c2872f0dae 0x119423c893b03e2))))) (q (q (q (q (w 0x1a4c394887f03d6 0x1f8422680c30e62 0x180c39580850fa6 0x33c3ee80b90c02) (w 0x2820c6c58b0006 0xf5a050c7830652 0x1f5c368838f03aa 0x1354234836106c6)) (q (w 0x104c05088ff07c6 0x6343e78abb0702 0x7ac05c81f10fca 0x30c3e987e10fba) (w 0x11e423280cf1276 0x1bb43988693089a 0x1b5c394887f0e56 0x180400186030e5e))) (q (q (w 0x190a042c0cd010a 0x1324234851507e6 0x1a0c0df8387071a 0x2cc4323864f0d0e) (w 0x1f8406681010206 0x1cac37687310d26 0x364072872f0e0e 0x11fc1a988bd01c6)) (q (w 0x180c394887f089a 0x279c15e40a1819e 0x40631d87e48173 0x28428187830172) (w 0x33c04280030c02 0x21406787b4810b 0x11041e640038006 0x2e658787e48143)))) (q (q (q (w 0x40e1b283831321 0x2c0a0c6c1cb0aa1 0x15c41e641bf8306 0x7ae2b08afa83ab) (w 0x1b7a0f7c58b0659 0x14da0f8c4d50996 0x9ba0fbc5910ae2 0x2c3c408420f85b2)) (q (w 0x92e3cf87648483 0x40a137c03b039d 0x232a081c3630712 0x85c4db88fb058a) (w 0x162c3058b1903ee 0xb0e0bc879a84eb 0x14ec172c023132d 0x14b42d38a6485ef))) (q (q (w 0xcb60db854685fb 0x26a1b3c4c70171 0x2e426e84ed1436 0x170204dc58b0fba) (w 0x22543e840b9883e 0x177c29943898f9e 0xec62da88fa875f 0x23f21dec5610a65)) (q (w 0xbf443443d781d2 0xef21ecc1af036e 0x162c43c43bd8a5a 0x80e2c5820287bb) (w 0x241a192c58b0649 0x162c49643df8b16 0xb9e2c582e687c3 0x2372174c58b05d1)))))) (q (q (q (q (q (w 0x162c17543f58b16 0xfde2c5890085d7 0x221fcc58b1381 0x162c40e40098b16) (w 0x362c5800c8833 0x28d2007c58b001d 0x162c4d8442d8b16 0x113e2c5877e8887)) (q (w 0x28fa233c58b1455 0x162c524447d8b16 0x13262c589708973 0x287a266c58b14fd) (w 0x162c56044d98b16 0x143e2c58a108a13 0x1ea228fc58b1551 0x162c31c45818b16))) (q (q (w 0x18e62c589288b6b 0x2122c5c58b0c35 0xca4500408583a6 0x197e00487208c37) (w 0x1f92189c3130d39 0x3c38443898712 0x3c372467b8012 0x10bc28f80090cfb)) (q (w 0x3438644398872 0x2cca28fc009001e 0x33c3e84681830e 0x33c15587ce8d0b) (w 0x1dd40bf875e8d0f 0x16bc4cc4689844a 0x1ae615880028d2f 0x18dc4f285af05d1)))) (q (q (q (w 0x40235dc32904ca 0x16541ee46d1819e 0x3c006865e8dd3 0x40c3eb81470cbf) (w 0x236c26f87830a0a 0x9942b9879b0d76 0x6143e9847908ca 0x1bb443f84691576)) (q (w 0x1f74301872b0e52 0x24ec34380c3019e 0x1ae400186010da2 0x165429a4687889a) (w 0x1aee2b986b9833e 0x67c368c5950a6d 0xb5c31046fb8ae6 0x179c2c789bd0512))) (q (q (w 0x6842b985390a6e 0x1ce423483610bfa 0x1cc439586b70dda 0xa9c3f380e50c06) (w 0x1a1404287b91022 0x26da343c687089a 0xac412546fd83de 0x182c00180c9019e)) (q (w 0x3c36d424b8d0e 0x22fc1e846db8012 0xe041b080450dff 0x11a455d81031002) (w 0x1c1e3fe80c3089a 0x5bc3a5806b0dfd 0x40c4008707020a 0x11a455d83610702))))) (q (q (q (q (w 0x39433986ed10fe 0x1f9c398872b0e52 0x12ac06182a70c06 0x11e4232850b09fe) (w 0x2143dc87fd0c02 0x278a035c44d0d0a 0x1a14035880711ce 0x1ae343824b0c16)) (q (w 0x2b9a125ca5d07f1 0x13fe1fb84ab866e 0x1f3a343c3370405 0x33c3c146ff819e) (w 0x194401784828e0f 0x1c8e15380028e3f 0x25ba3b5c64100d5 0x113406180df0e3e))) (q (q (w 0xf5c59b84828e3f 0xf8c18a80eb12c2 0x3433e477f9046 0x1a45a2467d8012) (w 0x12b405e857f0dca 0x1494047814b0292 0x10cc21286370a7a 0x5e446d867d0b5a)) (q (w 0x1dfc25985050f32 0x2aec3be83810826 0x113423c84650192 0x1e62047c8630c02) (w 0x1142ef896f0496 0x15cc37d83db0a72 0xe0441f81a10bfa 0x640478abb06c6)))) (q (q (q (w 0x1bb443f846906c2 0x1cac39486b70ce6 0x1f343fd86030e62 0x113423c84650c7a) (w 0x1dac03580850c02 0x33c3f2401980f2 0x1ac00c863d011f 0x208c38f83e28033)) (q (w 0x92e06787dc8297 0x621b1c63d00d5 0x661b1808f0e46 0x14da1b1c16d0e7d) (w 0xd841edc5730b22 0x180c39586ed08d2 0xc00c844d0342 0x34455e87668967))) (q (q (w 0x6425987cf0fe6 0x185c04d471f8ed6 0x1cfe3b584b30032 0x2143e28abd0ec5) (w 0xf6c16b8ae28eff 0x9b4068877f1632 0x182c3b5871f0e7e 0xd8439886590032)) (q (w 0x180c39586ed08d2 0xf7c316471f889a 0x7bc2cc893b09e2 0x206406783330fba) (w 0x18b4272885e8e7f 0x16b41ef859911be 0x1dae199877503de 0x12cc38f86410e7d))))))) (q (q (q (q (q (q (w 0x22b200cc06b0032 0x143400c406b89fe 0x13fe15887e68967 0x1c7e2268af71575) (w 0x104c31e800309fe 0x135403c84b51046 0x21fc0a5473f8032 0x1cc439480cd0ce6)) (q (w 0x1e400c84b50c06 0x52e00184ff0a0e 0x30c0668aa50ca1 0x19223bfc0eb020a) (w 0xf5c14b8033019a 0x19cc43f877f0272 0x180c39887290d6e 0x52c019c0eb0e3e))) (q (q (w 0x1e428383e30dbe 0x1cfc00c84b509aa 0x11e416187988273 0x1df443184c70c02) (w 0x17f40d08ad68297 0x9ac356824d067a 0x15c18a87270726 0x414408875d154a)) (q (w 0x1c7c0ac81850306 0x19cc35b86c701ca 0x180c394887f0e62 0x334061814b0f36) (w 0x218c3be871f0826 0x11e423281390ff6 0x1e400c84c70c02 0x6209cc0c90006)))) (q (q (q (w 0x4e6259813911ca 0x4e20a5c63d100d 0xcc41141398e46 0x133c26a81f107c6) (w 0x1c7c2098019096a 0x4e400c87d306ce 0x19cc02381048067 0x33406187310ca2)) (q (w 0x141c06f860307c6 0x5e40c187830e8e 0x11943cd87d302b2 0x12d4263860108f2) (w 0x1d9426a84b30fba 0xd9e09c801909ae 0x18d419985f50a11 0x1f3c1b387e50c16))) (q (q (w 0x6426381390066 0xce141824a8033 0x4e612a825d0405 0x1e1a1b3c57f03d2) (w 0x621ebc179030a 0xcac1014019819e 0x1c8c27f43318662 0x12ce15587d08827)) (q (w 0xe00184130f9e 0x22f2209c0cf0c82 0x6420984b581ca 0x13fe3ce87e48827) (w 0xeac38fc41f0c61 0x1dfe27289d08e7f 0x17223c4c139028d 0x34008479f8b5e))))) (q (q (q (q (w 0xa3d4c009001e 0x2a22001c019096a 0x1c2406c7fb0192 0x18f4406407181be) (w 0x6445e80710e46 0x6425a80030826 0x6604d87e48007 0x1c6220857f0b91)) (q (w 0x1b6a001c0cf0005 0x3433d409b801a 0x12d644f89ec8827 0x19ee07780f50e39) (w 0x1b6e06180cd0ca1 0x80a391c4330a45 0xeba406c331124a 0x29dc2b985910bea))) (q (q (w 0xa241818778875f 0x18f443785f90192 0x1cac2eb826b0342 0x113415886031016) (w 0x2143e485850b0e 0xe06780030fc2 0x1dd2042c0c90ef5 0x67c47945858192)) (q (w 0x175e2d5854e8b0f 0x10cc3bcc4df0b11 0x2076292852111b6 0x208e10189191051) (w 0x2462412c1831039 0x22ec55d4829922e 0x224e223852690f3 0x189412a85b10b8d)))) (q (q (q (w 0x15cc29a48ab87ee 0x167c10148ad8b22 0xf8e36d83e28b3f 0xa661c781bd0531) (w 0x1622457c8b90f05 0x236c31b84df0b5a 0x68c1bf48bb8f36 0x177c325853507fa)) (q (w 0x22f62f785770c4e 0x1d3c2d18aa710d9 0x14a429686310fbe 0xfe245fc3ad0bbe) (w 0xa9c3fc48cb947a 0x19aa46cc2b50006 0x260443348dd95da 0x2aec43681af0702))) (q (q (w 0x19ac18a887f1482 0x15c0bc81050f2e 0x15cc3ad881d02da 0x119441e84ad104a) (w 0x394430844d08f2 0x1de240ec003010a 0xcbc3c4477989de 0x5e43cd88bb0ef2)) (q (w 0x9544cc47898afe 0xce431a48258b5e 0xa2c14485e304f2 0x14da45dc08507c2) (w 0x22ea46fc59306da 0x17f40d08789104a 0x11e42328085103a 0xc158880f10c2)))))) (q (q (q (q (q (w 0x20761fb8b188f13 0x203a3c4c78911b1 0x22ee001863f0562 0x22ec43886190109) (w 0x186615a80030f12 0xeea3c4c503115d 0x2c0c213874700ae 0x1bd436a84c70a46)) (q (w 0x1bd622680e510da 0x188414c82df0d59 0x192c4db858f061e 0x11a41b083650df6) (w 0x1bcc39c86ed0fa6 0x1be435b89bd117e 0x181c25387d710da 0x18fc3ee857d0bde))) (q (q (w 0x1f9422682b70fa2 0x1f8c15787cf01ca 0x1d1a14cc6190006 0x60c082836580ae) (w 0x1bd414c46ad82b2 0x21b437c86730d5a 0x39449d87df0e9e 0x181c25387d7089a)) (q (w 0x15f415787cf0bde 0xadc3e8863f0fba 0x186400187e30fca 0xc30c87e31472) (w 0x80c31c85d68533 0x4e42d784b48c73 0x248c30b82f107be 0x186414c860b1632)))) (q (q (q (w 0x1374276865e8533 0xf5420d83aa896b 0x8ac0fc43d187a2 0x16542e341f9852a) (w 0x149a37ac5ad0c33 0x1de43cd48af887a 0x22ee21d85ca8f37 0x1c9a45fc4a71569)) (q (w 0x242c39348d984da 0x16542e54897912e 0x23ce0bc88be91cf 0x3ac2818ad10e4d) (w 0xc4e188831291fb 0x240627883df114d 0x17d453b85df1159 0xf7c09c874c920f))) (q (q (w 0x4e4387490b85e2 0x15cc2c8890b0766 0x13e427285891217 0x24962eb82029247) (w 0x1834219843d0b01 0x29dc4838733075e 0x241e1ef862a8e67 0x20623bfc4f90efd)) (q (w 0xf72494cb2107ba 0x19543e8492d9642 0x249e0b789268cab 0x1d1a4a0c2610b95) (w 0x129c56a4971924e 0x265e26e809a9323 0x1f3a4ccc2ad0f6d 0x20624d8c2b3055a))))) (q (q (q (q (w 0x2c644dec3df0666 0x33c32a49c18c16 0x277c1fc49c99252 0x276640c833707ee) (w 0x277e3f984a70fd9 0x154a4f0c17f0f01 0x6ac29c49ed8462 0x10c42e549fb86ea)) (q (w 0x183425c836d0b02 0x24ca4ffc5350a66 0x177c4ff49338bea 0x16442fa8b190766) (w 0x11044fc49ff8ae2 0x2400686dc93f3 0x24a43424a11801e 0x16ac21885c0942f))) (q (q (w 0xecc306820313a2 0x27b250fc5911632 0x16ac2e085c3077e 0x14cc1b68a1f07ee) (w 0x2004404852d1572 0x17e42ab855f0ab6 0xf241b345ab8b22 0x20042e185cb13d6)) (q (w 0xfdc177855904aa 0x177c2968b191012 0x1ee40d083db0a6a 0xc2ab85910b56) (w 0x17e44e48929101e 0x96c4bf4367942e 0x176408a84c48793 0x16c42e041158bba)))) (q (q (q (w 0x16ae10885ca898b 0x25fe5308535078e 0x192a4e4c1ef1031 0xf7a4bfc56f12fe) (w 0x17d430588c514ba 0x26f449d49eb8b22 0xae44bf85df1632 0x15bc30380cf0fae)) (q (w 0x16442fa83670676 0x29842d5853492ff 0x18a427285df1462 0x15c42c885f50c5a) (w 0x298410885348c53 0x28c4262858893db 0x177c53b84f909ca 0x18a418283df14c2))) (q (q (w 0x13162b885910bea 0x20f426280d10ef5 0x181a262c97f0fc6 0xcbc34346298952) (w 0x25fe51182028d0f 0x192c29a87b10e85 0x16442f68b190bbe 0x13c449d47b18ade)) (q (w 0x17b42b784790c52 0x13141d6876108ca 0x3444de877a898b 0xaec26287e30d5e) (w 0xaee26283670676 0x167a262c561152d 0x13e4313459f8c1e 0x12408244f98b3a)))))))) (q (q (q (q (q (q (q (w 0x18ac2cf862c8b3b 0xc1e16283068b3f 0xa1250bc2170a75 0x13042314197832e) (w 0x9f432982d50176 0xb562f68b108177 0x14c2260c57111bd 0x5f458145318bfa)) (q (w 0x237e2f789908ca7 0x27ea456c5f51159 0x15ac58349918bfa 0x13e62fa84f893f7) (w 0x23fa1aac35508a1 0xd44321445188a6 0x23fe2ad8a868c87 0xe4a50fc49914f9))) (q (q (w 0xf84411439386a6 0x24062fa89009047 0x89a081c3530205 0xca405142278376) (w 0xd4e1aa88868147 0x182c47d85af1039 0x20764ec87a286ab 0x172a15dc3550575)) (q (w 0xa8a1aac8bd04aa 0x248c58748878bc6 0x23062b888c0917b 0xcc619889a71019) (w 0x19aa406ca3b0a89 0x4440a8465b8cb6 0x21e42e988889247 0x1141e7487981ca)))) (q (q (q (w 0x14541f98642934f 0x20762fc881c8c87 0x18da4ecc23705f9 0x16442b885c30466) (w 0x182c58c83f70b5e 0x14b42b185489443 0x158e06487628a93 0xce2512c1790a45)) (q (w 0x27ac49d4339858a 0x28be25488b09457 0x42c02e8097096d 0x192432286750cba) (w 0x2584295813f005a 0x1c1435b867912de 0x2afc13886f90cd6 0x1bfc18a88fd0902))) (q (q (w 0x48c0e9844d055e 0x140c1b381711276 0x37c06180cd0496 0xaec3e98a2b0e0e) (w 0x155c51783ad019e 0x11e406787e10532 0xa62016c2bb08ca 0xaec06787e11676)) (q (w 0xd5202ec5ed005a 0x13c42328617113e 0x155c02e893b1202 0xaec06787e10532) (w 0x3243bb402d805a 0xaec15a802c80bb 0xaec45e8084805b 0x156c42d402d805a))))) (q (q (q (q (w 0x28843d540978f8a 0xc18081ef15b2 0xd9c19d82c1057e 0xd9a125c02d0c02) (w 0x18e214cc02d0c82 0x1db215dc13903fe 0x17d426282fd03c2 0x1dd20f0c24b0b22)) (q (w 0xa644f582c181a2 0x23144de82c086ab 0xa662c885f50532 0x23143d182c51031) (w 0xd9c19d83550532 0x1f7214cc5910bea 0xb41b382990c82 0x1ccc2d684b48533))) (q (q (w 0x27e42e082551202 0x1f7c2ac87d70882 0x16440f08299019e 0xd9c19d80030aae) (w 0x23520f0c24b005a 0xfdc2c880030aae 0x177c58c82ef0272 0x78401681a1115a)) (q (w 0x3c3c5402d8496 0x3c004835e83c3 0x2340aa424b801a 0x137427688488533) (w 0x14b42b286228583 0x1384279858886ab 0x12de119820286cf 0x131627084f30f51)))) (q (q (q (w 0x68c4a2452b89ee 0x13c43b846458a5a 0x13dc483465d89d2 0xf5c3b446ff8bee) (w 0x1cce12781de87af 0xddc006800f06b1 0xbc1c948bd86fa 0xe4e1f983b8805f)) (q (w 0x2ca22cec0e30b39 0x140401748d582da 0x11d2017c4810906 0x3944ac436b86d6) (w 0x1384279865e8907 0x9401080a88a03 0x15c4413814291fb 0x209e2fb859106e2))) (q (q (w 0x1e82196c68b0659 0x6dc5964901836e 0x162a483c26d0ab6 0x14524acc2fb07ba) (w 0x27ae2638625153e 0xaf24fcca1b13a1 0x3ac4804a2b8506 0x28d607289069203)) (q (w 0x190452c844b13f1 0x2454393444b9252 0x2c3a393c26d01d6 0x31c3bd891589ee) (w 0xf1c2e4444b8896 0x21fc550880093f3 0x27ac2e187050ae2 0x9042c88ae70466)))))) (q (q (q (q (q (w 0x1da40ae85030c2e 0x16bc3c380eb0a62 0x2022120c7d107ee 0x1f441fb82410762) (w 0x1f9a120c60b1632 0x1f4418082411392 0x906320844b1252 0x249a4e4c9cf0c05)) (q (w 0x271c12049cf81ca 0x28ee1978b12938f 0x12ac270844f13a2 0x1f443058a5900d6) (w 0x112c3208241138e 0x20c33182468483 0x121408484170062 0x2424127813f0282))) (q (q (w 0x1b0c35a833d0cee 0x3ac0db890112c2 0x21fc4454031862a 0xec443340838cae) (w 0xfdc11180310213 0x574281886b05ae 0x203c3e585310ef6 0x2c643cb831d0ff2)) (q (w 0x27e2018c7e30c16 0x11d423884af0afe 0x21fc550883c8283 0x27ac45587050862) (w 0x1dec0ae850306ce 0x57617781390a62 0xec63ad80571079 0x11e40ae853d0281)))) (q (q (q (w 0xc743fc80eb0bee 0xc42d782ef0272 0x1f8c1fb850b0f2e 0x1abc3f183f70212) (w 0x90422587e31516 0xd9c51d82028063 0x1f8c180806b0956 0xc6018844b0482)) (q (w 0x1424035c0c70989 0xae44de82151032 0x2062084c5f70c16 0x24540a0c2150672) (w 0x1aa084c109055e 0x17dc084862b09ee 0x84c2e3406b8c16 0x286c03541098b32))) (q (q (w 0x197a035c9290062 0x85428484e11436 0x63c52c860b0bee 0x7bc19985990dfe) (w 0x2cc377415d8c16 0x109c3f440b384e6 0x131c27085150cbe 0x34c09181410c56)) (q (w 0x15c3a382670166 0x25bc45180130096 0x15f433587050c0e 0x5743e782b90106) (w 0x1f4428181651032 0x24a403587d30f06 0x18042fb802d14b2 0x1ed2035c0310c16))))) (q (q (q (q (w 0xcd414040b3856e 0xd742f58819065e 0x17dc004800d06be 0x138450d800f0c16) (w 0x1ae0358a59161e 0xeea069c57b11f1 0x183445e41419272 0x20320aeca77075e)) (q (w 0x59644482950ba2 0x181c143846b0a6d 0x2c3c2c8856f1632 0x59210ac60b0bee) (w 0x1aa0b2c8790baa 0x25ba018c031042a 0x59c082406b80b6 0x138450d885e842b))) (q (q (w 0x45c0188a59161e 0x45e175859e8063 0x217a120c3291625 0x80a197c4e109e6) (w 0x183c2c381390e9a 0xce62b985910bbe 0x2ca21d7c3270c6d 0xce40ae441782ce)) (q (w 0x3940b2415d94ee 0x592225c1b702cb 0xeba262c1b7070e 0xc3c34543af8b6e) (w 0x1ca456e897b0a13 0x1284559453181ca 0x167e25086f08b0f 0x175655f866b12dd)))) (q (q (q (w 0x231c3b085df162d 0x183e2b7859114ee 0x19aa315c56f1165 0xe044e146638f42) (w 0x19ac2a9865710fe 0x3945208105035e 0x190449488028aa7 0x1312377c02d0062)) (q (w 0x15bc31444c58aba 0x1bbc42585f508f2 0x18a601680311086 0x9943058573119d) (w 0x185c32088031142 0xadc42546ef8bea 0xb401888430dde 0xb041d782ea8ddf))) (q (q (w 0x16442fa8b0f118a 0xbae018802d0c52 0xb14119844f060d 0x16b431b85c70212) (w 0x231427882c10866 0xbac450860b161e 0x17d401680310c2e 0x162c4ff41098c52)) (q (w 0x27f2119c109125a 0x2c643ec82b9137a 0x424119860b1442 0x1bbc119c031005a) (w 0x7a43538ae285d7 0x1e3c11b83cb0106 0x16bc4a489550b92 0xb5c17883df0272))))))) (q (q (q (q (q (q (w 0x22c4063877104da 0xad43ec82af0fde 0x212c08483ad132a 0x8cc17588030c82) (w 0x2c64018802d1086 0x245c0f740838c16 0x17042d682c08467 0x228458784410ae2)) (q (w 0x424018802d0c2e 0x1a1c58940318106 0x42602c87328107 0x54a12dc25b0405) (w 0x3a407642eb811a 0xed400a836881d3 0xe1c29840158776 0x32c060865081db))) (q (q (w 0x15e41b883ce85e3 0x8a62d18228860f 0x1f5a1d7c5790c45 0x24aa1dac7df0ab2) (w 0x27843dc43cb870e 0xda459886ce889f 0x3160b480c5020a 0xf32278c4591261)) (q (w 0x14c22bcc3d50072 0x3a4534458b8e9e 0xc4418986990c9e 0x10c421d800881d3) (w 0x17060ad81048623 0xe3c43d462981be 0x122a377c0e30092 0x7fc10146f18936)))) (q (q (q (w 0x18443098a230a9a 0x169c26686330bbe 0x1cce2b086ff8646 0x2382069c5f101a5) (w 0x1254245474d893e 0x15bc458480d88ae 0x16a62d489b290f3 0x2cba444c5dd0915)) (q (w 0x174423f488b8362 0xa52207c411081e 0x304065888b1042 0x10c0e6441184da) (w 0x29e223fc54f0a9a 0x1c441d3482189ba 0x41452683ba9143 0x1cc439786730dae))) (q (q (w 0x5b40b087409157 0x22c602182a28e83 0xbee2cc82fb0c59 0x27322ccc41f0b8d) (w 0x29541ae462d8936 0xe54316839d13de 0x29ca217c49b085e 0x341d348c580aa)) (q (w 0xd7424548cf8836 0x277414b48e186b6 0x240621e865e91f3 0xea2278c4e309e1) (w 0x3cc1ac49158912 0x4c082492b81f6 0x6f41c781648027 0x111413180ae82cb))))) (q (q (q (q (w 0x7ac02182fc815f 0x22f4273846c925b 0x65e17081969263 0x1fba49cc5ff1555) (w 0x25ea4a4c7f1005a 0xc43ed48319062 0x26ce29e86f0932b 0x16b44e3c3a70925)) (q (w 0x277631a86370bc2 0x106c1d349e181aa 0x27ac0bf852493d7 0x27e6246848b01fa) (w 0x24e24ffc4db0a41 0xc8c31b493989d6 0x27e61d389f9083e 0x1502511c0f90661))) (q (q (w 0x193a2a0c2770bf2 0x2a0a51dc0c3019a 0x17fc2364a3d892a 0x184c15d854c947f) (w 0x169c2b685df0c22 0xc443842bb9612 0x294e2ff8a929493 0x191a52ac0dd124d)) (q (w 0x29d44244a618182 0x129c27784eb09be 0x16a61d085a894cb 0x22a2534c1b712b5) (w 0x15bc4884a7586e2 0x29d653a81429223 0x12c0de865b0209 0x136c27388ce8cb7)))) (q (q (q (w 0x28b2467c5210a4a 0x138c0044a2d80b6 0x17fc2394a7989ea 0x29f605a812a94f7) (w 0x29ea090c4bf0241 0x136c5294a7b88b6 0xe7c03083ce94ff 0x7e41494061888a)) (q (w 0xda61f9836883f3 0x22ea541c4e308e1 0x15cc2e548bb8b36 0xfac27d4a858b26) (w 0xe540044a8987ca 0xddc57244d989b2 0x2a4e26d865e9517 0x2a5e3f2868d1329))) (q (q (w 0x2a5c54dc0c90fb1 0x197c2db88fa952f 0x1d9427c83df09ca 0x180444e818f152e) (w 0x80a0c7c7e50c16 0x227c0c7489d847e 0x91454389b0831f 0x22bc32f489f869a)) (q (w 0x12d64108713096a 0x1e0a410c4331201 0x22be187832914da 0x2272480c49d1109) (w 0xb142e585c9043a 0x1c4c5858a92913b 0x24ea543c4950a42 0xba41a64a97830a)))))) (q (q (q (q (q (w 0x222e138888a953f 0x1f5c2628a390fbd 0x26c43ed8185117e 0x22fe3f182b70f6a) (w 0x184449387890cc5 0x111421d865f0e8e 0x2a7a331c0e50862 0x1d1c31982690b5e)) (q (w 0x19ac35b8927115e 0x1e2443a87a10df2 0x1f640db87dd01ca 0x13143eb857b03ae) (w 0x1f6c45f8a390fbe 0x1f8c15b87b51362 0x16bc45d891883af 0x12e40a385c90cbe))) (q (q (w 0x25c2457c6130c22 0x75c3d081810cd6 0x15ec33188af0f12 0x1f7c26281b70fae) (w 0x39445f87dd1472 0x1f6c15b89b10f6a 0x127c3eb41d78fc6 0x15bc2a186070aba)) (q (w 0x1f7c50c85d30bde 0x238c31985a30b4e 0x2904335830f0cae 0x1d1c06e8055124e) (w 0x5640bb81810f06 0x1f8c0eb89010fba 0x1f7c2ae889e8cc7 0x18cc2d782e90b4e)))) (q (q (q (w 0x2904337830f0d1e 0x1f740b1805b13ae 0x28c3c180dd1202 0x198e33187e303ae) (w 0x75c33189690fad 0x127c56a46638fc6 0xe2c00d864e893f 0x19342a2869d141e)) (q (w 0x7742e98273040e 0x1a3c36a8295145a 0xc5c18c865711c6 0x1574520866b0cde) (w 0x127c3eb805b13ae 0x3740db86630bb2 0x1f7c19d87e10fa6 0x28c3c181631472))) (q (q (w 0x1f8c0eb89010fba 0x1f8c05987e31362 0x2ce06a88b68037 0x2a6a0ebc8850fc5) (w 0x1d943f181d70932 0x6c49d46638036 0xc3c58647898fb2 0x13143ef85a70aa6)) (q (w 0x26c430287b500b6 0x228c33187db056e 0x128c3ee816b08ca 0x1f8c3c4801b0eca) (w 0x44432f401b83ae 0x154e308863283af 0x198e2b8843b1501 0x9140ec81950981))))) (q (q (q (q (w 0x4043ee47898cc6 0x228e31d801a913f 0xd34457c403142d 0x1f7454b843d0a46) (w 0x16b432f859b1146 0x18dc2ec85df0c22 0xc8c37e89890712 0x74c15e833b0516)) (q (w 0x119a1c4c01b0c02 0xe261c488b784c2 0x44c1f788c31525 0x22fe24a84570bf6) (w 0x230e2fd89310cbd 0x17ec46184db08e1 0x125445f83b5159e 0x2dc2f548bf88ae))) (q (q (w 0x115c23884bd1466 0xef205bc52d0bf6 0x24c645e88c38b26 0x1c8405b85a90cbe) (w 0x14b43da81c50c8a 0x155c3eb83b50abe 0x140408040b78bf6 0x2de05b811307de)) (q (w 0x1c8435c827f0c71 0x17ec3da81c50c8a 0x1f5c1da855f0a5a 0x155c22b80b7092e) (w 0x2dc45f87dc816f 0x261447583a6816f 0x44e07c84928203 0x12e028804b0c91)))) (q (q (q (w 0x14631d88fb0fc9 0x1420e2c1a3075d 0x146c25a4051883a 0x14602887dd0a2e) (w 0x139413fc93b0fb1 0xffc028865f0a02 0x7ac49683a480a3 0x227a1d7c3b5074f)) (q (w 0x137c49d405180a2 0x12d63ec80511042 0x2082280c2bb0f69 0x14602884b509b6) (w 0x9fa25ac53d0915 0x9fe3ee84db09be 0x3943c183350f9d 0x9fc410451b81be))) (q (q (w 0x106c25a427f8fba 0x16541de44b5883a 0x1f4431f827e8c73 0x1443f1801b031e) (w 0x9fe078872080a3 0x16a2322c2691369 0x5d451146b98ac2 0x14940288520913f)) (q (w 0x3dc19489c4917f 0x58c0b787830e8e 0xe64183497182b2 0x18fc3ee430780c6) (w 0x26d6273865e9363 0x287213fc0f704fd 0x5bc59449c580ea 0x54404681d6941f))))))))) (q (q (q (q (q (q (q (q (w 0x14405541d782aa 0xbe409581350292 0xc7c192841900ea 0x1f443c1876503ae) (w 0x5640b8816302d6 0xeec1b483b88293 0xc7e2fd8a0683af 0x95c20c82e90261)) (q (w 0x29c010831e8263 0xba4086808b0e42 0x25c40988135025a 0x2a1c3ee81630f06) (w 0x9fc0a4413182b2 0x1e0c098807700e6 0x56454387dd02c6 0x5bc3a3816b0eca))) (q (q (w 0x4c60ac8a870fba 0xe043eb80570281 0x61c2208747084e 0x203445f80d50a3a) (w 0x2dc22b8495091a 0x281a098c1310036 0x27ca0a4c5fb06fa 0x23342da425780b6)) (q (w 0xc7e26d89b484ff 0x210c50d82c1161d 0xb0631e8641109a 0x96012840706fd) (w 0x4e21dcc0cb14c1 0x4e62e486310c26 0x12da203c40d081d 0x532206c2c50426)))) (q (q (q (w 0x9f408782a30126 0x17ec17b84088127 0x31c3b9414d8b26 0x1d1a207c7db05ef) (w 0x105e06387d7082e 0x106c0ee82450b91 0xbf42d383a5035e 0x10662b081eb125a)) (q (w 0xe9205ec29f0179 0x107c25bc00f0e7a 0x2c2fe852d0aa2 0x3a39ec46108be) (w 0x14d4202837f13f6 0x14b405d82870a72 0x116c2f080070bfa 0x153a05dc46108be))) (q (q (w 0x14b405d829b0e7a 0x107c07984b68177 0x2c2a8854f0546 0x2ec2f582cf0c2a) (w 0x2f42fe852d04ee 0x17f429680bb12e6 0x72454a82028177 0x2f605d85fd0a5a)) (q (w 0x69c29a821d0511 0x2f449281c98bfa 0x2ee13b852d0176 0xa2410184631359) (w 0x14d41d2859507d6 0x17f400281ab1322 0x15344c681cb06b6 0x2ec13b852d0a9e))))) (q (q (q (q (w 0x14b40e440bd8b4e 0x17f454a41c984ee 0x14e44a28358843b 0x15340e5835b0356) (w 0x2ec2fe852d0a9e 0x63205ec5a7017a 0x23d44bf418d8746 0x6ac29c837b0012)) (q (w 0x17f413b81c906b6 0xe84296818d0176 0x2ee2b080bd15f6 0x2f62fe81a71585) (w 0xa1416d82e31021 0x17ec45e8532831b 0x212c01688568393 0xa6e17284088397))) (q (q (w 0x26a167c45908e5 0x18e216dc4db09ce 0x1ee2171c5fb06e2 0x17ec56342e58576) (w 0x136c27385888747 0x3944bb8296880b 0x13a41974461889a 0x118e0208914865f)) (q (w 0x167a25bc17d0531 0x18444c4453589ce 0x167e2f789108aa3 0x28f2030c56b00c1) (w 0x17bc307461588ae 0xf2e2ae83ca8c1f 0xcc231cc40d1139 0x1574516433182ea)))) (q (q (q (w 0x22762fe82888e7b 0xea2070c0e10cb5 0xd44062465b93f2 0x20fc2ac8868818b) (w 0x1fb42ac87f486a3 0x1df441283e0919b 0x24562ca8ab09223 0xa6e2c9829b0981)) (q (w 0x1c1a473c26111cd 0x230a383c93b02f2 0xd6c0f548c386da 0x3c0068009124b) (w 0x25142c9811a928b 0x1104001855713f6 0x1844584411b8a5a 0x25ce26f8a2492e3))) (q (q (w 0x2b2208dc9710235 0xac449d497789be 0xc2ad80c90ec6 0x11044bb805d12ff) (w 0x874101498d8236 0x26b614485e704f2 0x1f442fe81a1125e 0x20944f18123019e)) (q (w 0x2634404855b0f72 0x46c00185570c7a 0x17f40d089ac931b 0x2094064808f1222) (w 0x2446434855b0f9a 0xc2ab802d131a 0x156c3dc498d8236 0xb448849ad9012)))))) (q (q (q (q (q (w 0x244608d80030aae 0x684132863d0d09 0x33c32f46858982 0x26340a389d10562) (w 0x18f400185570cc6 0x16b409c49b59222 0xc2ab863d13a2 0x24443428265131a)) (q (w 0x110a342c9b50882 0x26c4dac1470b5a 0x155c4bf818511b6 0x18f43dc898d0006) (w 0x1a14488811b0f8e 0x236c4da851e8d0b 0x18f44d6805d030a 0x155c34281d30ab6))) (q (q (w 0x24444c6811b0006 0x1a161b089a68237 0x153a488c4cd13ed 0x8c62ef89190462) (w 0x245c219843d1289 0x153e2ab85a712e2 0x18440f4889b0c69 0xdfc00280090042)) (q (w 0x67c2e58433087a 0x1eac12e85950df6 0x1bf4010c5570a9e 0x153e23280030236) (w 0x2c2431b89d91231 0x10cc212489b8b4e 0x223c068875e928b 0x137c0c686a70cae)))) (q (q (q (w 0x18c20c6c26d005a 0x10f4006897f8c22 0x1eac2ab81390866 0xc08d80211136) (w 0x1564508498d88ca 0x99c04849a78a3e 0x10cc21285c9047a 0x2444bf89a68123)) (q (w 0x1a1c4c683a90e6a 0x1eac2ab84790c6e 0x46c23280211136 0x15643bb40918006) (w 0xc068823d8ede 0x14e40128132884b 0x137c08a84770bca 0xed208ac2c5059a))) (q (q (w 0x155c08a8425113a 0xb1444d85ad134e 0x2442d782030596 0xc08d84650042) (w 0x6fc03d8132822b 0x68c1da8425031a 0xb1408a81950342 0xc3c1ee8687059a)) (q (w 0x80c2a788cd0f56 0x2442d689a70b5e 0x46c23280211136 0x12b428e407b8006) (w 0x8403d89b68123 0x1ee08d800308ca 0x10f423c86010121 0x24608d846500f6))))) (q (q (q (q (w 0x14dc0d080d10769 0x2442778403047a 0x226c3d5807b0b26 0xc2ab84650042) (w 0x157c3e6407b8236 0x3cc4e34091907e 0x2c6c52841158016 0x46e2ff8a7f023e)) (q (w 0x203c401807b1009 0x13ac2518afe8267 0x136c2738a10831b 0x137c088812e8597) (w 0x236c31885ad1422 0x181448b411182f2 0x28442d684330a4a 0xfe446d81110c22))) (q (q (w 0x1f5c255817908fa 0x44603d883d019e 0x172429c83f50c6d 0xd8450886050b5a) (w 0x1b7c23483f10a4a 0x60c06d845103e2 0x1bb43388909088e 0x1ac435a838d1316)) (q (w 0x6dc53684611482 0x184c30881931072 0x1134409883b0bbe 0x2344072802d107e) (w 0xb3603d883d019e 0x18c426f85ad1421 0x114436f83f1037e 0x262c338890901b6)))) (q (q (q (w 0x118452086b5071a 0x204c41d81b714da 0x2c2441c40db81ca 0x1fac0b082cd01b6) (w 0x1f5c3c682b31002 0x1efc3f680cf0222 0x1f5a06dc07b107a 0x1ec41e82a9019e)) (q (w 0xb365898a108223 0x36e49a811101b5 0x1df2088c03110a1 0x230c33e44258062) (w 0x11fa2a7c5d90c22 0x169c29682fd0472 0x74c2ab855b10d2 0x181645088888473))) (q (q (w 0x1d72409c2b5011d 0x128c303489b80ae 0x1f342be85ef109a 0x1752409c7cd1026) (w 0x14822eac31500b6 0x15241d3452189d6 0x11e440984c510d2 0x2b3442c4549875a)) (q (w 0x17bc46f883f0a92 0x1fec154818e8a93 0x213406785491027 0x18522a4c8850946) (w 0x238c44048a186fa 0x2c5439887290d6e 0xea2440c55b036e 0x2642468c00b046a))))))) (q (q (q (q (q (q (w 0x31c37287e50ae2 0x179433e877d0732 0x23440a184db09d6 0x21342508a9d1516) (w 0x21642a4887100f6 0x116426d839091a3 0x234629f88d08723 0xdc41c8843903a9)) (q (w 0x1ec42684a111a2 0x75642c854910e2 0x23e221cc16f0eb9 0x1d405748d181ca) (w 0x152403d8870815f 0x27941308822931b 0x269e28187990956 0x24227fc0e509fd))) (q (q (w 0x9a411c80ad088a 0x249c3ae82a50302 0x41402282b10f9a 0x13fc43a86f90ce6) (w 0x23c3be8669134e 0x263443180cf0192 0x26344318a130006 0x12ac174423990e2)) (q (w 0x5bc3ae832902f6 0x5ac3be81711022 0x218c11c81630f32 0x1ba43ff417b931a) (w 0x5ea11cc2650eda 0x13243cc44ff9472 0x1d7443a84450a06 0x290435a80551212)))) (q (q (q (w 0xacc4088171052e 0x6dc072898d10c6 0x2b7c0bd82a90ff6 0x18d42ef821c8993) (w 0x2b444a946e987f2 0x1d723b6c0e50a06 0x14dc02a83c70f5a 0xc3c2ca81a71482)) (q (w 0x1db43cc86e907f2 0x3940db84c90b5e 0xaa440887fb02e2 0x181c4c688630566) (w 0x3a2264c17b0bde 0x13fc43440e994ce 0x5ec2ba84c889ff 0x1f34262883f011e))) (q (q (w 0x13260bd881309fe 0x18d227fc5a71619 0xa0c04745758c22 0x1244a5408f8992) (w 0x63a024c1b901c6 0x23c067817b056a 0x8d41e281ea811f 0xdc403080670dca)) (q (w 0x1f342ad88690122 0x12f413d83a28373 0x14b44c88a530dca 0x1df211ac45906e2) (w 0x1f9435184e3018e 0xf1633e8459046a 0x1840dc83cf072e 0x155c2fd83711186))))) (q (q (q (q (w 0x244222855b10d2 0x280c42c40618f9a 0x184426817b0373 0x21a429680910c02) (w 0x7aa030c7cd0ab6 0x11641b884730782 0x17ec46184310cfa 0x156c434808f109a)) (q (w 0xa020bdc0910f9a 0x1e64003897512c6 0x116443e81ad0746 0x153c33e8381046a) (w 0x2c1c49681eb0b4e 0x230c17183550a5a 0x1843ae80550bf6 0x156c434808f109a))) (q (q (w 0x1e2ab80910f9a 0xe4425086d30cf9 0x230c0bd800710c6 0x23c42685fb06e2) (w 0x156c43480910aae 0x21a429681b90f9a 0x1e3e680910ab6 0x21342fd88c30789)) (q (w 0xe5c1cf8859011e 0x11fa030c1eb0736 0x24b443440918ac2 0x12c41bb80bc82f7) (w 0x1784233848d0cfa 0x285412085750bbe 0x3744f941b98f32 0xa0649487e4846b)))) (q (q (q (w 0xe4c1dd42e39146 0x1c6438d869b0096 0x57c3c143938b4a 0xe7e0ac88be8737) (w 0x177c41082330c65 0x64e0c985a712e2 0x18da1c1c3830851 0x1aec4db43a38a36)) (q (w 0xc3c4dc85ef0bbe 0xeb451c874f08c2 0x15f445987d90f9e 0x1f440c7863f0fba) (w 0x1cea1e2c6010036 0x11845208381008a 0x2b541cf85d91372 0x1f641e287d7094e))) (q (q (w 0x1f3c072857d1166 0x6c3e8863f0fba 0x6c15c818f0c02 0x21fc4e143c58c02) (w 0xde423744298cae 0x11ce1b083ca86f3 0x1d3a23fc57d1165 0x1f7a25ec53f11be)) (q (w 0x148a25ec4bd0576 0x2a142d6865f09be 0x1d1c13384470b92 0x3243b286ad11aa) (w 0x180400d87d10afa 0x2aec37c867301ca 0x11fc3ec844d097a 0x93419e44c98f9e)))))) (q (q (q (q (q (w 0xa4c138869d05be 0x26e451d80c30f7a 0xe7c2ec81050026 0x13243eb84a715aa) (w 0x28e43ef81bd0376 0xf1436386b70ce6 0x39425e8abb0df2 0x63c3e987e10f9e)) (q (w 0x74c300801b0fa2 0xabc23f87d9089a 0x96e131825a849b 0x53a0c9c5690325) (w 0x24ec383878300fe 0x5044b7809f01aa 0x5b412786730cce 0x208450587470db2))) (q (q (w 0x1d3c02d8427088e 0x53e3ef855d075a 0x6740d9820d0131 0x1a4c33381df03ba) (w 0x16b41d1886c8133 0x1a0c33080990df2 0x3340618a3b0c92 0x124226805b0fa6)) (q (w 0x25cc32f840b0aba 0x1e0c0bc88db0f06 0x24ec127814f0fbe 0x180400d87d102da) (w 0x25ba024c24d0f6a 0x271204cc0df0d96 0xcc446d865f04c6 0x14da0cec17d12e6)))) (q (q (q (w 0x251405485bb126e 0x234039801d11fa 0x3d4077865f0e42 0x22fc0ce88db08c6) (w 0x1d1c0be893b12e6 0x53c04c87830092 0x1f4445987d9089a 0x1ed402d86010036)) (q (w 0x64c1d6874f049a 0x180400d82b90ade 0x237c3eb4049849a 0x177430240498092) (w 0x12448087da8153 0x53e51d869c8093 0x1f440c780491361 0x188a00dc6010036))) (q (q (w 0x1262f288a9003e 0x282a0bec5950b85 0x1d44b3418f8abe 0x18f44f487e48327) (w 0x1f8c50083230fa2 0x190400c419d8036 0x6600d87e30c7a 0x12ca00ac6c90029)) (q (w 0x156c3da81b38032 0x6c3f1819d0fbe 0x77e06f8484833b 0xe243ec8b13063d) (w 0x1f4419182ab0f6a 0x37c4f9420d8032 0x1f6409887db049b 0x6cc3da838900aa))))) (q (q (q (q (w 0x5fc0c387830e8e 0x643e8819d02b2 0x148c106801b0fc6 0x1f442a88821041a) (w 0xb8c3ee419d8032 0x67600c87d1033a 0x190431d82810fa1 0x6ce3ee801b0fc6)) (q (w 0x836132856d13ed 0x162a00cc0190fa1 0x1f3c00d87e3076a 0xe6a140c7df033a) (w 0x184402b88ab1172 0x111c410874708ba 0xb8e0d98019084e 0xcc600c88e708cd))) (q (q (w 0x1d943168673082d 0x6140c3831f0e62 0x4c422b86030166 0x11e405b8495117e) (w 0x119400d87e30366 0x1fc092813c8167 0x19e439c89450c42 0x2b74398872b0702)) (q (w 0xc3c2c7815b0c06 0x171c3c185570c12 0x110c2e486310c6e 0x13ac2d682410eca) (w 0x642638051063e 0x39400d87e30366 0x27ca05bc19d0f9e 0x5640c3855706ca)))) (q (q (q (w 0x148c22185c90fae 0x6421985ad0b0e 0x49600d87e30366 0x1f5c140805b0a01) (w 0x2dc4f981b3153a 0x1f6c07289950fca 0x1f3c30180190166 0x4c600d87e3033a)) (q (w 0x25c4410820d0579 0x4c40ac87a50502 0x1f9405b81b30c06 0x1f6c00d87e3132a) (w 0x4c60ce80190166 0x2a7400d83af0fc5 0x6cc05b81250262 0x6743e787db01ca))) (q (q (w 0x6405989950fca 0x1442b983308167 0x643ec83890f6a 0x248401040518166) (w 0x1f8c00c84670aae 0x24ea05bc1b30036 0x2bd43eb82e31592 0x1ed405b860300a2)) (q (w 0x1f6403d83890fb6 0x1f8c0d980190166 0x57c4f940198036 0x1084578401b80ae) (w 0x2ce2d6885480a3 0x10cc31b840d0b8d 0x137427688550b5a 0x182c53b85911632)))))))) (q (q (q (q (q (q (q (w 0x4960648772816f 0x6dc3c4885512ee 0x1a4c2b889b50882 0x214458a855b0e62) (w 0x4c622085711222 0xd3406882e90ee5 0x2094490801907ba 0x4c43e182b104ca)) (q (w 0x33c00c41318ae2 0x1e420d9c2b1033b 0x836187832914da 0xd3415e8ae705cd) (w 0x214447f8245041a 0x1cc435b86930832 0x1f0c2af805b0c06 0x180409888350366))) (q (q (w 0x280442841318516 0x169c29680908367 0x836152819c8123 0x532098c1310fe2) (w 0x22f442a85db087a 0x154420784eb0e46 0x1804515414d854a 0x9a44a688fe8503)) (q (w 0xb9c00c42e3848a 0xb8c140834d05cf 0x2c543f887310d26 0x4c442087c3029a) (w 0x103a098ca0110a2 0xac4132834d05d2 0x4c631b85af0262 0x21445368ac51629)))) (q (q (q (w 0x5363f887c30122 0x111c2ac801b0ea9 0x248442885cb106a 0x3740a682390ae6) (w 0x1fc43c884b90b2a 0xc8c194832107ba 0x2014098830f064e 0x4c605b88590c7a)) (q (w 0x18ec402892910b1 0x4c6098884f0c82 0x536220856b1221 0x2ca140c3430261) (w 0x2a7429a863709b6 0x20d42ac801a8167 0x1dcc06488410166 0xa040c38755030a))) (q (q (w 0x213c0bf879101ba 0x4c449488590c76 0xac615880188167 0x4c40c282a5081d) (w 0x18ec42780b30fe2 0xa040d9892910b2 0x216405b884e8167 0x2cc402863d0c82)) (q (w 0xc6c13882948167 0xbc28181b711a2 0xbe02780e50902 0xba098c56500c1) (w 0x21fc54686bf08f6 0x6e2017c7a70d6e 0x6e630081b38dce 0xba140c0e504ad))))) (q (q (q (q (w 0x8bc3988729017e 0x23444e4860313e6 0x39441781b70896 0xbe431816b0502) (w 0x1d7406e805513e5 0x5640bb81810f32 0x3740dc8858817f 0x1544f980d501ca)) (q (w 0x5cc3ae886302de 0x1c3be80bf0cd2 0x8720b9c7cd0f3a 0x1d720dcc52d0ac2) (w 0x2954022883f015e 0x58c4f8810513ae 0xf74194879901ba 0x218c0b9877d017e))) (q (q (w 0x2be00387cd0f3a 0x1d43cc88c50eb9 0xc9205fc3dd0652 0x27c405f41738372) (w 0x3940c284eb026a 0x12e205fc93910b2 0x9a43ae410f821e 0xd340878799118a)) (q (w 0x27c40c284eb025e 0x24e442c80e5017e 0x1f34334877d015e 0x2722057c79d000e) (w 0x12544ff40bf836e 0xa04098883e821f 0x4c600387cd025f 0x59441f81d5005d)))) (q (q (q (w 0x20fa017c859098a 0x5964f889d7163a 0x14920eac79901ba 0x4c443442818942) (w 0x754098c859005e 0x1f3419d879902b6 0x756057879d000e 0x1e740038131015d)) (q (w 0x19f2098c33b0f9a 0xbc43485ff1262 0xd403e42e38676 0x46c07f81a70356) (w 0xf9425b8153016a 0x11ac0b9808d086a 0xa2c21a85230a4a 0xbc43481d50246))) (q (q (w 0xcec3e6879d000e 0x2bc09881670eba 0xbcc12f834c80fb 0xb8c26d8b02816b) (w 0x1f343ce800700fa 0x2bc09881670eba 0x218c0b5812e80fb 0x2164017886900fa)) (q (w 0x1e7400387cd0676 0x2804028407d815e 0x95c06a81550926 0x5ac58e883f0652) (w 0x1b9207fc45710c6 0x22d407880f71142 0x1f340ea807d01fe 0x59203ec0af000e)))))) (q (q (q (q (q (w 0x1f34003807d02b2 0x1e640bf81b281e3 0x180407880d501ba 0x3c63ce807d0686) (w 0x3c40178a0110d1 0x1c057807d0686 0xbe3e6879d0676 0xbe01782b310e1)) (q (w 0x245a03ec4d11099 0x146424640af8b46 0xc441a40f182a2 0x2ee05d801881ff) (w 0x213208dc2731115 0x62091c859011e 0x220c4e7412f8566 0x9a40db8753052a))) (q (q (w 0x39427f834d108a 0x4ac03a87528263 0x19c43b88107124e 0x58c28180c715d6) (w 0xca4522878f0d6a 0x15ec098830f07ba 0x39413682b70f82 0xba4222879e8263)) (q (w 0x31c49387710ea6 0x6dc14a86b50ce2 0xd1c19f84ff108a 0x1fbc13680e50262) (w 0x15ec06788410f82 0x4bc06982ad056e 0x5462c68a548263 0x20d2098c9690261)))) (q (q (q (w 0x27b20b2c8330a96 0x184450841738b76 0x16541ee86330232 0x110c2e185c90802) (w 0x31c3b741198ade 0x1e320d9c2e90357 0x31c3b7899b02a2 0x5cc3a889190bce)) (q (w 0xd3413482610972 0x16bc3df826d0506 0x4d42718a1082a3 0x262c3b78075087e) (w 0x33c52080c71066 0x16540b180dd0b96 0xd0419483dd0f1a 0x16b40d98151061e))) (q (q (w 0x20e40db81190b5e 0xab43f6856f1472 0x4bc09887bf0bde 0x152c3e14119856e) (w 0x33c42141318f82 0x5ce44284a702a3 0x127441a82b701b5 0x5cc4198837110a)) (q (w 0x5ce315883681b7 0x34c097811901b6 0x36e097811901b6 0x59208cc1850355) (w 0x28620b2c0cf139e 0x195c51c8839036e 0x6043a881650cd6 0x59613680c70ede))))) (q (q (q (q (w 0x5943c681770355 0x1fb42b78119106e 0x36c15b87bf055a 0x59606787c08233) (w 0x33c0a385751091 0x34c1a586630686 0x4bc06d81190af6 0x184447488d281b7)) (q (w 0x6ae0c285208233 0x620d9c3990799 0x203427e41d5854a 0x13bc004425f8d82) (w 0x6144c987130a4e 0xfac1ca825e85c7 0x984331425f87ca 0x154437e80090637))) (q (q (w 0x225424d82e304be 0x98445d425f8882 0xf3c0a683aa85c7 0x1400f83e50882) (w 0x97c2b884c106de 0x15445898008829b 0x1dc20a6c14d0646 0x212212fc77300f6)) (q (w 0x1544589885500f6 0x31c00c431f8646 0x2c4c3d482a50643 0xc7c24383230aa2) (w 0x24ac1ad83cc863f 0xf32198c0fb01e6 0x1364006800f06b2 0x126c2178331023a)))) (q (q (q (w 0x53418f84410ae2 0xb8c0d684c0863f 0xa9615582a50ae2 0xb8e428807b1089) (w 0xc7a198c2651509 0x27ca0a6c14d054a 0xcc43df87ab1316 0x10f40ac818701be)) (q (w 0x139c21e88350a46 0xf941d342a58f1a 0x5fc29142a5854a 0x139c21e82a502ff) (w 0x154416642a5829a 0x5341528323059b 0x12541658b34854b 0x196c40642cb88ae))) (q (q (w 0x1c441658acf13de 0x5341528457092a 0xc8c46d82cc854b 0x20cc49a814d030a) (w 0x1dc20a6c14d054a 0x124a152c4cf09a6 0xc442742cb89b2 0xc7e0608016859b)) (q (w 0x1e12198c54910c5 0x275a19fc5031172 0xd0641f879902c6 0x22090c1210255) (w 0x4d2095c4ef09be 0x3fc41f434787c2 0xad615a801881ff 0xde21a5c27b0511))))))) (q (q (w 0xa5a1b2c00914f2 0xa2c03c82930236 0xa4e2d986368237 0x2a0a1b7c4370b91) (w 0x654481437988b2 0x22c19b81528713 0xcde5a789e282a7 0x297a1ccc0cd0235)) (w 0x241ae439b81ca 0x178c2978288873f 0x1d1c6310a7a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,56826646987983072070380302455825514500),(1,66527433515093),(3,1134999473396588649),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(9,153933775552517),(10,983023526947101451548082380870),(11,6247145584145743035067464222392326),(12,1474612),(13,4464580480333212991505),(14,7674638256168252850309),(16,8301989706253074374761),(18,116561655931021),(22,16979255381),(23,9298118385985264091260),(24,2072663),(25,123151745458229),(27,6494006103054195196039),(36,574468561313742256951499489417),(37,1787969188669833225),(40,126457260597391),(46,126454307012693),(48,1135034664949981308),(53,10330568534581466963999),(56,1071980419862626473),(60,1491011),(61,123703179010133),(62,9298113844446847803421),(65,13892944031),(66,136349911810133),(71,138546787311701),(72,127005808246952),(73,4178646852091206847815849136537744),(75,8486511172590022500448),(76,3210102802482175664136),(77,981897982156013608),(78,732948758678933967724783665156),(80,8560302678878136615108),(81,12953313437),(84,9039940542793661399240),(87,127557308883055),(89,14362288214),(90,7121298995898500776081),(91,139103322161238),(92,1062977069368598727),(93,15503646772),(94,1017926228882399405),(95,36574064795469738422902806),(98,693272719235784888020457725960),(105,16711852233),(107,170428463505427),(109,16711688264),(112,3800358072196891148295),(116,3456759802611396243640586916833859183545827332),(118,13909313462568936349751),(120,557139818763000644047639625878),(127,117661166960712),(128,8486488680986473775304),(129,262470492369558262365773406226),(132,89464347903048400192700433),(135,1013430327111753888),(136,139103657705574),(137,968389381894627487),(138,69521167673662057521537171),(139,1139544860908855470),(140,66499000721093323551645828),(141,767554863178799545422083964932),(142,120411020517526),(144,547226323740569427308912459916),(145,138552828133500),(146,117658213859413),(147,1098999269854716051),(148,1071986467646464175),(149,1013431426018943109),(151,16711688244),(152,9187523476185655443496),(153,9150598488138068787264),(156,130857454665897),(160,31435023117833409923301384),(161,118761551708361),(163,127557242003632),(164,120960709206149),(165,1008911878036856928),(166,1013416031312355400),(167,32039670463549668084514822),(168,123159530176565),(169,788217906391629969),(174,139102986608809),(178,116559507267624),(185,1121513418626170952),(189,138547525812326),(190,130857454403757),(191,1013430876397641887),(198,1121520016568869021),(199,12101609091893742321705),(200,136903963369685),(201,7674624745370176069774),(203,11363757328498919055401),(205,1067459227310989472),(206,1474645),(213,1013428677709930653),(217,70125667467950870096281735),(220,15503630509),(223,123709823361169),(226,1017930627264356485),(228,8707908162163903733966),(229,1139547059529613432),(234,12953509940),(235,812186592599899355134134648836),(239,1540282755446259743),(240,65894058146376852752597022),(245,1892550),(246,1949923),(247,12819292332),(248,119688268305299409180672066),(249,123709353959560),(251,139101711401124),(252,6287809439765410196378456122703894),(255,8781695134059420057773),(257,12483674284),(261,1576312652513779742),(262,12953509973),(263,1387177408666705956),(266,1261023840058875912),(270,127558516908205),(274,869283249305419806),(275,108210298305266000844955695),(276,108207678867607536974618697),(280,9261337509272361509036),(281,1071984268623208631),(282,4464580470437675524104),(284,15503728809),(286,8486403079601895841820),(288,13893116063),(289,71937838568131166416920721),(291,14905446628855839596585),(293,124809201172684),(294,4464580488029861568520),(299,4464580480333884162070),(301,12483698833),(303,8301998720048258031644),(311,1035923583082487951),(314,16980189380),(319,137451437220012),(320,1013427028107010208),(329,15503843518),(332,7637807818416556523665),(333,66498594847687705466667176),(336,105014636109975),(338,954848891298914397),(344,12953395252),(346,16711491636),(349,1892521),(352,116556353404993),(353,74961702841849758124073117),(357,8043748805519661932694),(358,139103255052384),(359,1098998720098902212),(360,1098997070630109389),(361,1532059),(362,139104932700348),(365,8302030245798761267240),(369,8486515701484524347494),(370,127006478434344),(371,106115557081140),(372,106115557081245),(373,7637807818416556556433),(376,224854557499398),(379,117658213859381),(381,139102986444973),(382,1892518),(384,16980025517),(387,7859249837935705792647),(388,1135012671898681500),(389,1130533811484336284),(390,1098997070764351684),(392,119860794826885),(393,14905446628856175190060),(397,112713432309933),(398,16980041909),(399,762591013689665897835383816198),(400,1474589),(402,106115691282591),(406,108205871086688311559249961),(407,1139532216055480416),(408,138555176222816),(411,8302030241949530366016),(412,139105066934441),(415,75564984988835240177492022),(416,693322591705857941982692057110),(419,8117382639633007091852),(421,1098981675319459987),(423,80273342496835),(424,9298194951023394496617),(425,462804790350056340991316879557594156417028),(426,127007888842916),(427,106115489849489),(428,108311694327940),(429,109411205955716),(430,116008275722372),(431,124804368744580),(433,702640711069343772),(434,8043753310768690602117),(435,9335169515514951745656),(436,1459212464192790532),(437,9003002017000365596873),(439,1071984268555976849),(441,990910679573143685),(444,1098998720098902173),(447,954875284611965060),(449,99135754568063921825587208),(452,1387199398966386741),(456,123709756711113),(457,446468910588905716490641411514944192888850),(460,767554864027381304057630367766),(461,117658347823127),(462,972895730502393991),(463,8043730788922128744582),(465,73753256696128940132499637),(466,963883583378350214),(467,127007955992776),(468,1035945575462789254),(469,1035945575865442438),(472,1117002668415320073),(473,16980082875),(475,8560262141533687939208),(476,216058464477190),(478,134156258173124),(484,7674633752569565028488),(485,12101528030948740333609),(488,574473699433001609407595872390),(491,8301899612812734611484),(492,1134975279509610535),(493,139101375635620),(494,12953575596),(495,139100905914525),(496,103915996954781),(497,32039855016569795229794310),(499,112709740839044),(500,113809252466820),(502,120406322233476),(503,118211795869897),(506,105015844151461),(507,139100905971886),(508,11678351519),(509,130567973429475023482552332),(512,130857454641328),(514,9150598491986426708088),(515,108211478896886720404004943),(518,12819341489),(520,8052884167513039545321917522477097),(521,981897982156128310),(530,85770229178396),(532,15237402456538739040278),(534,16980025503),(540,1134986279256858657),(545,15973490865),(551,8301791526421677801502),(552,188022595969055),(560,3210116313280856645670),(563,1581228),(567,120960776315076),(569,12101951378110745747497),(571,120960977617050),(574,103915996831901),(577,100066162040855),(579,1013427027637182621),(591,136905573982409),(597,1433759),(602,118761685917903),(604,12953534641),(605,972894631259349149),(608,13758963876),(609,1062977069368484009),(610,463918595274367017),(614,15503728817),(620,981902929958609095),(632,120410818732189),(636,139104999809181),(644,909375),(647,815248850004713617),(655,1035947774888738918),(661,1139532216055480348),(663,9003060565444990222501),(664,13909313462568936325175),(667,129757942939812),(670,1949907),(672,1139534964633034933),(680,14698422455),(681,15973703870),(689,92369446412328),(698,1794238),(700,8560262142083443753095),(704,981897982156251301),(706,123155772080213),(708,1117012568181407864),(716,1062963875161890992),(718,1261055727171272711),(719,136904365940932),(722,201218077605934),(724,127558852731087),(725,1062977069368320165),(730,137454926880940),(736,1261024940040306696),(738,1071984268623061157),(746,28412966823211121684848671),(747,1044962122311000230),(749,124809335447748),(775,139104932823208),(778,123709488275652),(780,130855843791021),(781,15503728799),(785,1044959372659728548),(788,1261055726500159496),(789,16711950549),(791,1540284404713701407),(796,127557309030589),(801,58487999441028387955943174269621551108),(802,869299194304897169),(803,1769950938648330244),(804,1787965337157812228),(805,1121526065158439108),(806,32038895664264827462058000),(807,1823994134176776196),(808,1842008532686258180),(809,123709823377553),(810,1139547607807819828),(811,3383607),(812,3547445),(814,1139534415614607388),(817,13758963888),(818,3481873),(824,3514649),(825,3547417),(827,3514655),(828,3547423),(829,8264965591174996852832),(830,1135026966690889852),(831,3252517),(832,123709555220625),(834,8560226109437931724809),(835,12819202207),(836,869283245211238428),(837,1556591),(838,16711868629),(839,3481897),(840,1139538264174731440),(841,3547433),(842,1769972931565568044),(843,123708548448431),(844,1783483730447679532),(846,1819512527466643500),(847,262472305868950137102397882384),(849,120960574963913),(850,122407650373614628820762655),(852,3416373),(855,2072764),(859,3547447),(860,15503909071),(862,5030552625516973389041000359534712),(867,3547457),(870,80273342496875),(872,127556503576740),(874,3481929),(875,3514697),(877,224855832674310),(878,900800198816596040),(879,14610298737421724516418),(880,954843394345042004),(881,864771401797632064),(882,1134987379439861884),(883,118211795820694),(886,3416405),(887,3800452665380647993351),(888,1013428127752855750),(890,114363102265517),(891,3481959),(893,13154754729),(894,1499308),(895,127558852550839),(896,963850593599782998),(900,819735405523927094),(902,1035908187637710950),(903,129757943029936),(904,118761685926023),(905,123709555335328),(910,1008886589873487968),(911,16778911943),(913,123709823770784),(914,657604719426961424),(915,28412966809700322802835487),(921,15503728823),(922,130857454805197),(924,3416445),(926,10920936402533539455012),(927,1126026365042745478),(928,86871082803233),(929,954875284611965093),(934,139104932782281),(944,1139547609687818408),(949,76473376643203860638990364),(956,9150598491985956544632),(959,9335047910077265846336),(965,711649014467035166),(973,614086269459063279170169839736),(976,15237433991081509568534),(977,1139516271324741790),(980,981897982155915292),(981,1035937876733272169),(983,886458763938104537795170590758),(984,1139547609151111356),(985,12102005421855090458632),(1002,123709823844559),(1012,127557309161648),(1013,7379517371482253041727),(1030,123709488275654),(1034,1139540462392541341),(1036,2072766),(1038,1139516271324741813),(1041,815247201609703581),(1043,139102718173385),(1044,1130534363924660398),(1046,1116972980930379896),(1048,124830814715678308998627350),(1060,981901280825409620),(1066,981902380337037398),(1071,1008926177124515936),(1078,12618036865013211799574),(1081,12618036868861838114889),(1082,1540282755446382614),(1083,69521204589670402503540870),(1084,16980582616),(1085,3468379737510031573000),(1086,436896997308620808),(1087,3383639),(1088,4464575975085928947734),(1089,2547993),(1090,2040024),(1091,1130507972356915350),(1092,134704671678662),(1094,1396149973036736534),(1095,11437373172956055117855),(1096,139104932954332),(1097,1013430876934242449),(1099,26297272838398426908868639),(1100,7969952822025367494789),(1101,1134986279256662025),(1102,103366241173668),(1103,7932924204995587580049),(1106,8006751685094735937600),(1107,139104597278908),(1108,8560239617486827618436),(1109,933471777132081942896702652424),(1110,139103388901540),(1111,73753182877630196144906413),(1112,7342659925882862485639),(1113,136904768757973),(1114,123709488275606),(1115,1581233),(1116,16778797215),(1118,119861063303365),(1120,1139544861311574212),(1121,134155922415817),(1122,1261030437732663313),(1123,16980345020),(1124,139104663568468),(1125,1409183),(1126,8486403093895547002934),(1127,69521536635568977767620768),(1130,1261048032200409105),(1131,1098999269854732501),(1132,11437373174605322559519),(1133,123708816752797),(1134,10367534088020646502422),(1135,16711950537),(1136,972895726811005060),(1137,3383655),(1138,2072669),(1141,120411020517511),(1142,206716306792489),(1143,1099005867595538637),(1144,954868682508214356),(1145,1121520015763562653),(1146,9003029041897000100018),(1147,1139534415213011140),(1148,4464580474287509782550),(1149,2072814),(1151,89464975227449398050234376),(1152,16711950551),(1153,1387141674270367780),(1154,1396149973036736550),(1155,4464575966839457521686),(1156,3514711),(1157,139102113833117),(1158,864791192402665526),(1159,7563957791726800871560),(1160,127558852673729),(1161,4464580466589988864008),(1162,1044958822098403501),(1163,130857454665901),(1164,16845750444),(1165,1261043631872196616),(1166,3468379737511575330854),(1167,1071984268556165296),(1169,8080529676185585819798),(1170,127003392000132),(1172,2072769),(1174,1892487),(1175,7084401004151520624668),(1176,9003051559345247076557),(1177,139103792021668),(1180,1013428127954018461),(1182,100067639189659),(1183,71333560125763489279221905),(1184,1062977069368484013),(1185,92368641007625),(1186,1071980420265459854),(1187,105563586043937),(1188,1139528367697477686),(1189,31433842382079912250097672),(1191,1261038134985228295),(1192,9224227824150620070042),(1193,1396151622304055327),(1194,16980492478),(1195,1121513960731312182),(1196,16980123837),(1197,1396146124611698710),(1198,12101951365465422479368),(1199,6653234531235698502208761184698376),(1200,11437373174605322436639),(1202,62870636653085369849487502),(1203,7674624745369370738828),(1204,16711868617),(1205,120960776315013),(1206,106115690315806),(1207,1261055728781877256),(1208,1892571),(1209,1013430326641549469),(1211,1013430326641827997),(1212,10920940906132697063462),(1213,124825649627337670324174870),(1214,100066027806774),(1215,1949915),(1216,127558852591782),(1217,421967749342159459622661963987299036446724),(1218,120411020517574),(1219,9150553435095270719608),(1220,16778797239),(1221,109960826789897),(1223,995397782700515474),(1224,1044959371854258309),(1227,76472860120867245636517928),(1228,1121502421362065448),(1229,75564874335441879278280861),(1230,1035937873579024425),(1231,1396149973036736543),(1232,1035945576267300947),(1233,15503769766),(1234,108202919607636519171989542),(1236,9150553421901131186296),(1237,16778125375),(1239,8781587041620981964945),(1241,1071980420802355398),(1243,1556652),(1245,824256599485046934),(1246,139100905988253),(1247,1130537662727880868),(1248,16980041885),(1252,36574064795469738422878230),(1253,108202698242201285109932073),(1254,972895731106570441),(1255,10330613578273650974737),(1256,981897982156210240),(1257,15503909065),(1258,1013416031648350367),(1259,1261048030589878294),(1261,1396149973036711967),(1262,8486470657790193090694),(1263,9187455929888497270838),(1264,8486470657790192959511),(1265,105563585945664),(1266,869298093987979421),(1267,16980041887),(1268,2072807),(1269,1035942826683719814),(1271,118761685704851),(1272,18858582120),(1273,544992731664138248),(1274,16778715295),(1275,127558852673712),(1277,127008761307337),(1278,116558702215221),(1279,1013430327178862752),(1280,1892542),(1282,1135012121739755550),(1284,8560194582591139094664),(1285,12101532530700077023273),(1286,14228357173),(1287,1261061226876813329),(1289,138551350992993),(1290,1135044558003863582),(1292,1396146124410372127),(1293,2072783),(1294,7637744768021773295756),(1295,9187514494833447780552),(1296,16980189365),(1299,118211795796118),(1300,9335169515514481582200),(1301,136351657033781),(1303,76473745614132275872170184),(1304,1117012568382709880),(1306,4464575984431777882153),(1307,119687567288493311217205314),(1308,2040039),(1309,222656809418758),(1311,8117540287063797563573),(1312,2287643984012358369288),(1313,2398324448454615752712),(1314,1396163717401862197),(1315,8265123243004034785401),(1316,136347764326487),(1317,118211594076231),(1318,118211593429015),(1319,9297978721614351212598),(1323,591805464962424588981524570308),(1324,16980287693),(1325,7674633752569565028492),(1326,16778649759),(1329,1396151622304153631),(1330,75263934301249864729862228),(1332,11437445226701668032534),(1333,11437445230550093045801),(1334,11437445230550092947487),(1335,215511728767022),(1336,1076486768202145926),(1337,1261024939570503688),(1338,70125667490465568288735364),(1339,16980590812),(1340,995412629462950021),(1341,972894630655205523),(1342,6936696433976968110220),(1343,1013430326977396917),(1346,114362968047785),(1348,1135030266232430748),(1351,1116985074954018856),(1352,62870636653085369849487496),(1356,1134999471584190504),(1358,123709823819977),(1359,7121298993149788815517),(1366,12752134319),(1367,15200585535083281694728),(1371,123709488177312),(1373,1540278906820018231),(1383,1040450275608510671),(1389,1013427028106674333),(1392,3800466176181677662239),(1395,1556655),(1396,138003206561927),(1399,127008694149296),(1401,8818485025670910410912),(1402,123709823836361),(1404,1396149973305188390),(1406,1837514832556367876),(1408,1121530463204942039),(1409,123709823385745),(1410,139102516682909),(1411,1044962122311262409),(1412,2048231),(1413,1013428677710028960),(1415,2072796),(1416,139104597156028),(1417,1695934),(1418,206716307038249),(1420,16980590780),(1422,14430150857),(1423,2150098845719447346883892655210500),(1425,11474370266987869519910),(1427,139102986444957),(1429,16980541660),(1439,569520426900938313425690534038),(1440,53803323994527478711566364),(1443,15503646879),(1447,8302030241949530955840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2607348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29021d7c0dd1235 0x3741a043b582c2 0xe7e006839e878b 0x3fe252849901fd) (w 0x1a62205c0db1001 0x6c414580790822 0x9b40728657052a 0x1f020d8c26d032e)) (q (w 0x2a2207c803056e 0x2a62ec88890e3e 0x11a21b1c16906c5 0x62208c44d099e) (w 0x105e06782a98552 0x67217ac2f50031 0x4c623c81310566 0x106631780a30f01))) (q (q (w 0x1914217c2f908cd 0x4bc522830f0897 0x1adc3398a0f0e8a 0x1f1c1c384190df2) (w 0x1f0c07280db1472 0xacc19044198f8a 0x592159c4190ec6 0x266409782b30c56)) (q (w 0xacc2b781308567 0x2c2c389809a8263 0xace19d844f13fe 0x2a3a186c37d0619) (w 0x24a43e643218262 0x165423343218642 0x155c37f87aa86fb 0xb441b584ae8833)))) (q (q (q (w 0xdae25c89e485a3 0x1eca231c0df0035 0xb6c3e38523070e 0x113c19482411402) (w 0x1cbc36b84630f02 0x12543e1833b0c06 0x1d1409887cb0f8a 0x280223dc3211286)) (q (w 0x106417e8091046e 0x158448844198f56 0x10643df847b088e 0x4c43e583210f8a) (w 0x2c4c16d852288ff 0xe1c29887b70646 0x111c0c3847f0f8e 0x1f0c20c860308f6))) (q (q (w 0x1f1409887cb092a 0x1f1223dc7bf0642 0x6a23fc3210d02 0x1edc3d5848181ba) (w 0x1d14159855112e2 0xc843e2847b08fe 0x121609887cb0f7e 0xacc3e1841908c5)) (q (w 0x1f1423d847f0e8a 0x4c43e587bf0642 0x1eac2d381fe8833 0x354130801b0aae) (w 0x22d422b848b08ce 0x11fc3a284850832 0x4c43e5847b0566 0xace3df83210f8a))))) (q (q (q (q (w 0x1efc240820d0f6d 0x1f2c3e084670042 0xc843e282b30262 0x177c457809a8833) (w 0x2c4c1a6819b0bb2 0x9842a883231312 0x1f140c38b0308ce 0x2d415e419b8642)) (q (w 0x6ec0de814e816b 0x6bc17e87c6829f 0x276c14b8271029e 0x1cc435b80b5061e) (w 0x66c3db80dd0c06 0x1eec20c8745030e 0x119c01082050f92 0xacc09887cb0f82))) (q (q (w 0x3c205ac3210f8a 0x3e408a8523023e 0xbcc04d82bd087a 0x28c50085750bc2) (w 0xca445c824113aa 0xcec05a8781089e 0x1f0c233826103fa 0x1f2c15987c100f6)) (q (w 0x2d619087c50262 0x1f0a078c07b0f81 0xa043e0807b156e 0x6142b1419b8882) (w 0x4c43e580b50336 0x2c4a0dec3210f8a 0xb6c54e42818686 0x66c0de87c10502)))) (q (q (q (w 0x1f2c19087c5016a 0x7403740b58262 0xe44f5401d815a 0x14403a8965014e) (w 0x1444f5801c8337 0x128407887ca803b 0x24e400c4051894e 0x181c2f9819c81e3)) (q (w 0x67631587c10ade 0x1fc265810b0279 0x91410480ad0c42 0x53c33a82df067a) (w 0x173c13880450096 0xc5404c89610186 0x1b1c0728161112e 0x1ce437c86790d6e))) (q (q (w 0xe1c55d86f30192 0x287404d407f889a 0x143c4b988db00ea 0x1fc3c084ab1046) (w 0x1d143b184470306 0x1be433988d50192 0x5940728abb0032 0x4c43dc87c90f76)) (q (w 0x113451c87c7070e 0x1eda03fc7c30f82 0x1efc3e0807f082e 0x1f340ce80510946) (w 0x14648087c30062 0x286c58784ed132d 0x26605a87b880ff 0x1fc3e640b58c7a)))))) (q (q (q (q (q (w 0x14602887cb016a 0x1443e286410131 0x16bc094863280ff 0xffc2b786388133) (w 0x1f2c2cb889105aa 0x7205ac81900fe 0xdfc0c58493000a 0x14dc22489e7053a)) (q (w 0x85c2b785cb0572 0xb1420683f70406 0x1d3450f845d0c4a 0x23ec40c823f1472) (w 0x26c2f68b2b09ca 0x4c401887c31436 0x1ec4028807f0f96 0x1d3450d8a39143e))) (q (q (w 0xc43e1807f0f96 0x4c43dc8a99016a 0x1443e2807f0f96 0x1461f58100803b) (w 0x26fa03fc27b0031 0x17ec498409b8bb2 0x40619a8574816b 0x62085c8db1091)) (q (w 0x69400c412985fe 0x53e17980188263 0x620b2c2890031 0x17e400c418b8bfa) (w 0x6962ff8018833b 0x620dec2a70031 0x9e400c420984ee 0x8fe1768018842f)))) (q (q (q (w 0x6213bc2ef0031 0x69c00c41a18342 0x9e614182b8834f 0xc220d6c2830359) (w 0xa1c00c427b8506 0xa1e18180188503 0x62144c92f0031 0xa0c49e429d87c2)) (q (w 0xace1fb8018854f 0x6215cc31d0031 0x10b400c42bd8602 0xb6e44c801885ab) (w 0x1d8216fc47d0031 0xa0c45442ed8506 0xbce287801885df 0x6217fc8230031))) (q (q (w 0x264400c4301903a 0xc2651080188607 0x6218ec89d0031 0x29fc00c4321947e) (w 0xf8653d801886ff 0xa6a1f5c5410031 0x2f400c429b8506 0x87610e8018817b)) (q (w 0x62024c2830091 0xa0c53a434b8696 0xbe01780188507 0x620dcc1b90031) (w 0xd1c00c43a38746 0x212c51c88448033 0xfde39e80da868f 0xbdc42084f705d9))))) (q (q (q (q (w 0x1a3c1fb42ed819e 0x214415b87c30d56 0xbde19d89571472 0xfde2e583fd0a6d) (w 0x21540ee8593048a 0x15bc589855d00b6 0xbdc0ca857501b6 0x195c3478905061e)) (q (w 0x6dc09786a70d56 0xadc3e1833b12ae 0xfda17bca3910a2 0x22cc42743f78b26) (w 0x33c31088410a22 0xc942e6834d05ae 0x168c2c785950a86 0x6dc21385c90b96))) (q (q (w 0xadc3e180db0aba 0x1dcc0bb8a3910a2 0x4bc4948859018e 0x1ce42b7833b12ae) (w 0x5de35986f70d62 0x4bc06380a30ee5 0xc9619d89570736 0x1e4411182e913c9)) (q (w 0x41450781630c9a 0x65c42988b3109e 0x9142b780c70ee6 0x16c359868f03ba) (w 0x19c406788410aba 0x6dc13682950d6a 0x24a442c82f7064a 0x28e4428833b12ae)))) (q (q (q (w 0xadc3e180db025e 0x191c1c58a0a8447 0x94c3c886a102ee 0x41450780c102c6) (w 0x22cc111884f03ea 0x33c0cc82451082 0x1b54338873d03ba 0xa5435986b50d1e)) (q (w 0x157402d856f064a 0x21440db881b01b6 0x9b417b81971472 0x24a442c833b12ae) (w 0x5de09782b70f86 0x65e006800903c1 0x66610b823f02c9 0x21c20eec4df037d))) (q (q (w 0x136424741e18c7e 0x126c38880fd023a 0x7d60bc88da823b 0x238c14885d31395) (w 0x88e39887290d6e 0x275a085c9730215 0x9b40b182951106 0x2404097884301ba)) (q (w 0x36c15b87c1036e 0x1e3a11fca39108a 0x1fc08e42538146 0xb4047411d8bd2) (w 0x96c0958188805b 0x10f42e3851d0a4a 0x12241d089d10b36 0xa840fe85df0aaa))))))) (q (q (q (q (q (q (w 0xaec37e8b090c6e 0x1b8c07c85a712e2 0x2742047c0f301f6 0x88a150c4e709b6) (w 0xc3c1964223836e 0x88e394822311c6 0x272415dc9ab052d 0x124437880d50bc2)) (q (w 0x1cc435b81b70936 0x2bd217bc55b0c06 0x200c17b8395066e 0x97c3bd42f7963a) (w 0x486090813484bf 0x14ca09ac1fd05f2 0xc961b685930ae2 0xc462b8831107a9))) (q (q (w 0x170a196c17710ad 0x201219bc955081a 0x2cc196417782ee 0x87c014432d900a) (w 0x2ca014c1a90a76 0xc442b421f8062 0x92c2c881c8872b 0x11640a143fd89f6)) (q (w 0x10c420bc3fd081b 0xdc41e683ff0882 0x103427d44198ae2 0x10b654483ab1186) (w 0x10642fd84790062 0x2c74059444f8a16 0xb32227c44f08c7 0x17ec216447b89d2)))) (q (q (q (w 0x10b6227847b0832 0x27ec00f800f06b5 0x4e2227c52d06aa 0x2942e4447b8882) (w 0x11ec03680a58a4a 0xdc42b8844114ae 0x7cc1c884e7089e 0x50a1c8c419085a)) (q (w 0x1a61b880690092 0x15c421681f30722 0x230c1d54391963a 0x79c038442d87ca) (w 0x2a2420f85c5035a 0xf441d583c300d2 0x2c7420c857106e2 0xe5c202841680e3))) (q (q (w 0x1064216857100e2 0xc458e83910bf6 0x1c658e839110ae 0x107c052813900d9) (w 0xeac1e180691512 0x1c41aa81f707a2 0x2c7420c857106e2 0x7cc27d407181a6)) (q (w 0xa0c2f28063064a 0x141678143104e 0x15c41b885fb00e2 0x32002c37108de) (w 0xd741928063076e 0x49c2f2845905de 0xdc42fd846d12d6 0x10c418340638ae2))))) (q (q (q (q (w 0x116c1cf82ef06ba 0x6ca038c57106e2 0x50a093c00d0862 0x18c27a84e300e2) (w 0x1a41884139800a 0x1403184e30272 0xfa2002c57106e2 0x17941cf81270606)) (q (w 0x17ec25d814306f2 0xdc400283e10ae2 0xc8422083fc80c7 0xf9c1f4835d079a) (w 0x141f0857106b6 0x15e2031c06306e2 0xb6a034c1270876 0x18a093c3030bca))) (q (q (w 0x14093837100d2 0x18ec3fd40058ae2 0x16206800480c7 0x1a6241839b0fe1) (w 0xbe31d802f1425 0x93451a896d0ae9 0x1d74003886900aa 0x18ec509802f0cfa)) (q (w 0x1d72003c0b3003a 0x125c003816f0c76 0x14222843b0862 0x7ac0028497043e) (w 0xff2003c0050782 0x2042093c4f709c2 0x2cc320803108ce 0x18ec1b880070df6)))) (q (q (q (w 0xe7a003c005092e 0x1dd209cc45b08b2 0x50e06386a309c6 0x1bec31e8467100d) (w 0x125c166886306e2 0x6ce00284a1000e 0x1fcc3ba80e50429 0x50c35181d509c6)) (q (w 0x216c58a87310ce6 0xf0431e81eb100e 0xb34431884f10be 0x1d5c3e28055092e) (w 0x10c409c8007088a 0x6cc00284a10876 0x201c0a182b0800f 0x125c16688630c7a))) (q (q (w 0x51a0d9c0050942 0x15c431e880704ca 0x128424b82cd10c6 0x110c40341e7800a) (w 0x51e2d6863d028e 0x125c16688630ae2 0x201a0f9c0050942 0x217c2c9863d0986)) (q (w 0x1c2b881b303ce 0x128424b82cd10c6 0x1c40d041b3800a 0x11643118325038a) (w 0x15c42fd81b30bca 0x28d42da87f28367 0xf3c4fd841f10b6 0x124192839f0052)))))) (q (q (q (q (q (w 0x179422d845905de 0x15c41b885fb0bc2 0x1f1424b884f000e 0xa600284a10366) (w 0x216c51a86fd0fe5 0x6b400f83cf072e 0x1c2b883710b2a 0x125c42781b30f8a)) (q (w 0xf3a024c0050942 0x15c41b8801f0172 0x2e44a081ac8173 0x201c00385710092) (w 0xb3443181b30c7a 0x12600284a1092e 0x13d405cc0c70ee9 0x6cc00383710536))) (q (q (w 0x50a0e2c0050942 0x12840e2885f0052 0x15d2014c049000a 0xdc429b859503de) (w 0x213c51a87f30ae2 0x1f14014835510b6 0x1425084970366 0x217c2d685b48093)) (q (w 0x165451a87f30092 0x188c29b885b0bbe 0xdc401483550982 0x1f1424b884f0ae2) (w 0xa600284a10366 0x177c308832510bd 0x10602088b08093 0xb3443181d50295)))) (q (q (q (w 0xa400284a1092e 0x272435b82ba8287 0x25c58a81b70e62 0x52e07287c510b6) (w 0x4e41ad807f0bd5 0x230c49681eb0606 0x7cc024814b0a5a 0x15c42fd81430fe6)) (q (w 0x142508497109e 0x14da014c0290366 0x21a203fc595034e 0x18ec0178061146a) (w 0xa42b88031003a 0x1861b88274805f 0x1424b802f0165 0x1c622c8070805f))) (q (q (w 0x1bec01484671425 0xbc231803106e2 0x9fc13d8950805f 0x184427184bf08ce) (w 0x125c10f414383de 0x92a0a5ca13000a 0x7bc0a186330b5a 0x14dc2ca80630bbe)) (q (w 0xdc426081f70c46 0x50e01780290ae2 0x15c437e85950b55 0x18a0a1c143000e) (w 0x125c0a187f10062 0x50e002802f0052 0x50c01481d51425 0x1fc233414380c2))))) (q (q (q (q (w 0x18a0d9c3710ae2 0xbc0a1806380c2 0x18c01441438052 0x107c2da402f805e) (w 0x1c42ca801f079e 0x14cc19285e10272 0x17ec2ed86a30c46 0x50c003857106e2)) (q (w 0x7540a54007805e 0x1e014802f000e 0x6cc00fc63f1149 0x12844308465075a) (w 0xa600284a5000e 0x218423283ad003d 0x1425084a5000e 0x18e0ea880e805f))) (q (q (w 0x6bc0db82fd10cd 0x215c0148a488287 0x1424b84a5000e 0x18fc233880e8053) (w 0x15c41b885370b2a 0x18443884a110c2 0x52e00284a5000e 0x138c0d9c0c70ef5)) (q (w 0x8442e58a31038b 0x1c014814b0b2a 0x52e2b88005094a 0x6cc27a8b130b11) (w 0xa40a583dd038a 0x7c00284a5000e 0x11941d6806110e2 0x129400384a110c2)))) (q (q (q (w 0xbc524401f800a 0x125c252800710ae 0x1c43514005800a 0x68c014801f0cc6) (w 0x1a8a003c00504ca 0xdc42b8801f05de 0x119a003c0070052 0x1600280070352)) (q (w 0x15c400285db0c45 0xbc2002c01f06e2 0x178416840078b3a 0x59200fc4f50bb2) (w 0x69c0b240298262 0x18624c8878805f 0x148a038c2071205 0x1bf2098c2e715e6))) (q (q (w 0x1314419414b834e 0x162451c851e8347 0x79e158801c838b 0x3a4147845510d9) (w 0x223a074c28b00f2 0x1a7c00a41f3862e 0x6f400e40158dbe 0x84652787ee83ef)) (q (w 0x1f6152807d0ef9 0x1fcc3f7807b0fe1 0x87e0e982ec842b 0x181c23583090951) (w 0x183c2c885ed0a6e 0x15bc10f81d3016e 0x9ee10f83088497 0x49a13fc2810f61)))))))) (q (q (q (q (q (q (q (w 0x9ec13f84f31436 0x15bc10f860f0496 0x72093c0b703a6 0x57400e41a18342) (w 0x286c42a415d824e 0x5760ae84f309c2 0x192c2c0836d0951 0x183419c8607115a)) (q (w 0x16442be85ed0bbe 0xf6c0f28a84843f 0x21020f2c40307fe 0x139442a424b8192) (w 0x79412587731216 0x7405b821f14ee 0x18ca05bc15d024e 0x104401641278476))) (q (q (w 0xbcc54882fe82bb 0xad400e41e58792 0x92e31d871c843f 0x247a13dc5770039) (w 0x7ac2d383a7099a 0x100442f427f8ac2 0x169c4bf86b90ac2 0x8e40484281899a)) (q (w 0x122048c3270646 0xa042b0827f160e 0x24431985df0bb2 0x3ac3d040498b4e) (w 0x3ae13082208123 0x5540fd8087039d 0x62043c335113e 0x6627a801f024e)))) (q (q (q (w 0x16dc03384af06c9 0x13c40398243014e 0x98c01b401f8116 0x13ac0df403780ea) (w 0x1d453e812080cf 0x1e5a039c1fd0252 0x9ba053c78f0006 0xcd40aa81bd0116)) (q (w 0xa2c1b1875f1682 0x5a40b081590412 0xccc11d86368243 0x14f42494127839e) (w 0x64c211842102ab 0x1e3c21a807b0f22 0x137c27784eb032e 0xaa40f78797037e))) (q (q (w 0x1d040ac81270546 0x5841048121167e 0x10d40448966824f 0x1d426f84ef001a) (w 0x18d2044c1ef037e 0xa8c0e380371232 0x2cfc3a081270112 0x6f409081590412)) (q (w 0xc00c8842806f 0x217c427809700ee 0xa640de808710c2 0xcd44dd89230552) (w 0xdc3ba87570f26 0x5c40b681590412 0x7a00cc16902c2 0x7e19a82a9155a))))) (q (q (q (q (w 0x7c17f829d0051 0x25c0018843034a 0x82414f82a910c2 0x6f407c884f0cf6) (w 0x7e3ba87570f26 0x1bc03d82a90d79 0x13ac0f2810b05e6 0x1c045898653088e)) (q (w 0xa60de83350e4a 0x2c4c0fa85750011 0x3e407a80ef0052 0x5840b48019003e) (w 0xcd40ac816d02e2 0xaa403380a68053 0xaa43cb40378f22 0x1e5400e80370ab6))) (q (q (w 0x2c4c0954037837a 0x1e2c03981ef037e 0x1d0401b80f301f6 0x5a400c801f0052) (w 0x5640b6817102c2 0x1ea408f82ea8053 0xaa412f84e709b6 0x263c0a9403783fa)) (q (w 0xdc1fc406f8402 0x3bc329833500de 0xa41b1875f01f2 0x5840b48019003e) (w 0x660ac816d02e2 0x7e0b881610f25 0x1d5a00cc0bb0031 0x5843cb402982e2)))) (q (q (q (w 0x1be15b801c806f 0x128c039c0cf0fdd 0x22613f88cc810f 0x6c3b380670e91) (w 0x1fc43f680df018e 0x1fe410a84a10112 0x2302033c50b010e 0x24a437240878bea)) (q (w 0x29e01886e4812f 0x1c7403086411059 0xd6404b86e311ee 0x18605387010dca) (w 0x1b82053c57f0039 0x18603080ef819e 0xd2a07ac031016d 0x5b4014410b834a))) (q (q (w 0x2d61f280b48053 0x452090c5ed1655 0xaa4180411588be 0x24e1958092824f) (w 0x72052c4470149 0x99400e412b84ba 0x64e2b9801c82a7 0x720cbc5670039)) (q (w 0xaac00e41bd855e 0x796133801c838f 0x720f7c2550039 0x19400e41e383c6) (w 0x17e02f801c80cb 0x720e0c1c10039 0x67c00e41c38386 0x760f4801c833f)))))) (q (q (q (q (q (w 0x73a0e6c1d30399 0x74c0d641cf83a6 0x7a60e982be835b 0x28aa036c1d300d9) (w 0x74c13c420183a6 0x8e60d283a283a7 0x2c7a11dc5830725 0xa5c14880e704e2)) (q (w 0xb543c540e7862a 0x76c029804d01ce 0xd3c36681b703b2 0x14ec0ca80870dba) (w 0x180c39886930d6e 0x1c340c980970dc6 0x155c2b7882d077a 0xd7c1ac85910a66))) (q (q (w 0x13603086e5033a 0xd7c02683eb0e11 0x136372835d00c2 0x75437140538c76) (w 0x33c4f9801900c3 0x20b437080d500b6 0xd741ad84930dba 0x155c2b881930ade)) (q (w 0x25e07e8492810f 0x21e043835d06b6 0x65429d85951195 0x1c24100818b0e7a) (w 0x21c0c9835906be 0x1c3430187310d26 0x15bc41685570ac2 0xd6c08985710dba)))) (q (q (q (w 0x2382043c08706ba 0x20b4029871d092a 0x1932043c0870ade 0x12044a98a1904e2) (w 0x39e30187310d6e 0x14e42fd80ef0315 0xd641af873d032a 0x76630187310d26)) (q (w 0xd6c0ec81130e11 0x44e3c5808706ba 0x291c050c49b0141 0x1c3408981d98dba) (w 0xf9c1ad8359124a 0x13404383e907da 0x62c0d085388227 0x1c7430a80ee8487))) (q (q (w 0xd7c089824300a6 0x1c32089c08706b2 0x28436e855903d6 0x21c1ad83590e3a) (w 0x95631f86e28143 0x134089863b0141 0x44e03782548143 0xfb4480885f009a)) (q (w 0x28441683e707d2 0x6b4097825484bb 0x14e442f821b04ba 0x20b42f789010c96) (w 0x1341ac835f0142 0x21c1f483ed07ce 0x97631f804c8143 0x20b204bc6fd012d))))) (q (q (q (q (w 0x97438e8b010c7a 0x976043818b009a 0x1c3439e81d50e11 0xd6c0ed81af1346) (w 0xd7c0c58539032a 0x1b8c02d808706b2 0x2c5441641db84ba 0x1cb40f5812f0e1a)) (q (w 0x97437181db0d1e 0x86c0d641db86b6 0x17bc325853904bb 0xd741ad809684c7) (w 0x7240774265826e 0xd7c1f483ed0b2a 0x21c0ed80a104ca 0x14e412e853283b7))) (q (q (w 0x18ec089882c84bb 0x1b42132c1db009a 0xd6c1ac8097033e 0x28409b808706ba) (w 0x25c2af81da812f 0xd6c026835903b2 0x21c1f483ed07ce 0x9942ae8112810f)) (q (w 0x240442f81c5009a 0x1b741f383e907da 0x21e043882d12d2 0x90a04bc2370399) (w 0x15bc13140a18326 0x4606380108227 0xd642fd835d08e9 0x7142758010838b)))) (q (q (q (w 0x44029871c8023 0x20b4089806e80a7 0xd7c1ac86e300a6 0x4438e804d0c7e) (w 0x1ec125401181de 0x295c052806c80a7 0x1104253821f07aa 0x28e400883590af6)) (q (w 0x1314154870880db 0x1b436e8011014b 0x28451c870d08f2 0x1b6008835f06b2) (w 0x440528011043d 0x952052ca390e1a 0x1b438e80a501b6 0x1c02036c82d009a))) (q (q (w 0x2772036c06d010e 0x182052c3291402 0x1b4008804d0c7a 0x1c04029806c80c3) (w 0xa5a026c04d010e 0x249438640538a12 0x1b740308709098a 0x13437080050142)) (q (w 0xd7c00880870e02 0x1441f404d86b2 0x4ac0cf801c80c3 0x3be0d2816480db) (w 0x15342aa81cd032d 0x44e58485a70bbe 0x21920d2c12902c9 0x80a0e2c86b1472))))))) (q (q (q (q (q (q (w 0x77a0e6c12b03de 0x76641e8857070e 0x76e2c983770a6d 0x164c0a981930b95) (w 0x8c0d641df887a 0x8e29d84090432 0xdca0f7c43d0b26 0x138c08c421994f2)) (q (w 0x4661f78219130a 0x86631e8049100d 0x2182121c5bf12fd 0x1441b424b910a) (w 0x98e0ca801c84ab 0x3a2132c6cf06d1 0xc4c57c40e9851a 0x952123c249048e))) (q (q (w 0x2caa124c85b0ab2 0x27a44314267865e 0xf1c245426f8432 0x9d431c8271877e) (w 0x286c42f845d1032 0xdb413a42798d5e 0x9c42e5427584f2 0x119c0cf85950a6e)) (q (w 0x54c331885f08ba 0x218c31e8147100e 0x20dc2ad855704ea 0x51e137885b0ab2) (w 0x172a138c03303cd 0x9c4421427586fa 0xc443182190492 0x8640a380b28433)))) (q (q (q (w 0x51c1664219900e 0x51e10c863d10c6 0x51c2ad826f10b5 0x86627c8774828f) (w 0x119a124c41b0b31 0x10bc3ba426f829e 0x72137c26f018e 0x260c05382e10712)) (q (w 0xc5c41b80c1008a 0x564112801b13e6 0x8ac322834d0eae 0x32c1878153035e) (w 0x207c446890712b6 0x31c3ba86b710ba 0x9b430187310cb2 0x37405187928037))) (q (q (w 0x216c06387750036 0x253c32340a78092 0xd3438c81590026 0x9cc18784430b4a) (w 0xa5c2d18415045e 0x1adc44080bf052a 0x6dc30187310ce6 0x88c2f08a4a8027)) (q (w 0x3743c983290c6a 0x180c0f3801301aa 0x12442d881f014e 0x8963228756814f) (w 0x73e0248ae7039d 0xc8c115c8871311 0x1e4c06a88c4845f 0x28c3228757045e))))) (q (q (q (q (w 0x1cc433980c70eea 0x7540e381cf0c06 0x3ec11741cf8646 0x9c60218a26845f) (w 0x3ec0198843045e 0x29c3f981cf03aa 0xdaa019c86304de 0x1e4c34482410126)) (q (w 0x1d5c02a89f301be 0xc8c06387750c8a 0x1dd2049c1c703aa 0x57c0b387931336) (w 0x9843ab891904fa 0xd3413482590972 0x892053c32302b2 0x31c4f9877500aa))) (q (q (w 0x71c053809301aa 0x14a049c32303aa 0x1cc40db80bf0d6e 0x39400d860303ce) (w 0x12442d80930fe6 0x14c41c382548037 0x210c024885b0c06 0xbe405c40038006)) (q (w 0x75442784670036 0xcc42780030fe6 0xe0a3892910c6 0x296414385851085) (w 0x286c305885f1632 0x168c05f87f28037 0xaf400d897f0dfa 0x169c4bf801a8067)))) (q (q (q (w 0x1fca00dc03310b6 0x1e4c00d80dd0572 0x26200dc86305aa 0x2c4431382b307fe) (w 0xce0ce860b0b2e 0x210a024c2c50765 0x1dac58780d109c2 0x1cc435b8a6b0fe6)) (q (w 0x2c24187885b162a 0x14e305897f1032 0x217c52c80d11085 0x217c10c8a1b00a6) (w 0x286c305801b00a6 0x17dc133401b90c6 0x16bc1ef40539436 0x3440c983370eea))) (q (q (w 0x210c00d85910d5e 0x1e8a00dc86300a6 0xb5440c82b90092 0x201c31e88630036) (w 0x25fa001c1470006 0xacc4e8801b8b5e 0x1264ac8a1b0066 0x1384029c0d11005)) (q (w 0x286c587877f0ed2 0x24e357804912b2 0x24c4e88a5900a5 0x286c587877f0ed2) (w 0x1904357804912b2 0x156c00940498006 0x2fc0c9401390d2 0x33c0ea87fb01ba)))))) (q (q (q (q (q (w 0x155c2d185a710d2 0x28c3cc85cb0b8e 0x1fea029c63b1426 0xd4406781d50902) (w 0x20fc50980a30f32 0x10fc3ae892d0c76 0x24e31d80530876 0x3425a84310961)) (q (w 0x23aa04cc97f0b8e 0x2642d6800d0962 0x119409180930c02 0x29e001863b0092) (w 0x29c1e380cf00fd 0x342de846711d6 0x24c04c85ad00a6 0x11940918a130c02))) (q (q (w 0x14e001863b0092 0x124029837d1425 0xf643fd40538006 0x33c02a81d51226) (w 0x9a4434875d0ab6 0x14c1228153099a 0x124001863b1426 0x24e064877c80a7)) (q (w 0xc024863b00a6 0x26601f827080a7 0x1912048c5030121 0x12044cf875d061e) (w 0xb5c3be89e50f32 0x196435b8903018e 0x29e2ac86030e62 0x7401c8035144d)))) (q (q (q (w 0x2cc04c80a7032a 0x71c30187fb01da 0x20fc2ac815303ce 0x18ec509884d000a) (w 0x47c01e8156806b 0x15d407b8613144e 0x1e6450a83290146 0x64c01a400b8016)) (q (w 0x2bf201ac63b02f6 0xf2c28980070196 0x1b5c01cc3871416 0x1cc439783f10ce6) (w 0x75408088ed001a 0x180a01ec2410ab6 0xe1c01e87fb0446 0x2c1968005107e))) (q (q (w 0x20bc50986410f32 0xd42ad863b109a 0xf6570832c8017 0x1b3c0eb8381144d) (w 0x32c06a86d70ca2 0x23b44f9872f0162 0x16c426802b105e 0x75411a87fa8057)) (q (w 0x156c0b1805b0056 0x1441f803d107e 0x2c4968869109a 0x14c01a892d10d2) (w 0x124509863b0c82 0xeb413f400b8006 0x1b5c01c81d48057 0x23b4398872f0ce6))))) (q (q (q (q (w 0x9042ba867d07e2 0x2b843fd879912da 0x157c0158869098a 0x284c320832d105e) (w 0x184001863b0092 0xc31d8049109a 0xd6030884c8057 0x35401cc0a50f31)) (q (w 0xeb4437890701ce 0x89c39e8207036e 0x238c02d869311fe 0x1cc435b855f0e52) (w 0x14e09b83c4807b 0x232c2f1814f01dd 0xf40298799142a 0x19cc349873d032a))) (q (q (w 0xf643483ad0e62 0x1e6450c888300a5 0x21a401e8b1480a7 0xc8c4f08340807b) (w 0x4dc07c80388133 0x23b439886730132 0xf61d6803d0ff6 0x1e6204cc16313e5)) (q (w 0x16c04c40a58c36 0x29404cc0dd0abe 0xd401e87330ff6 0x284c31d802b109a) (w 0xae00580030092 0x15d42f0831b0595 0x1e6450a80391196 0x6dc4e480d501ba)))) (q (q (q (w 0x168c2d388690ab6 0xd623281230c6e 0x33c17389d30025 0x1e6404c80dd107e) (w 0x20bc01a8329064e 0x1fea009c4650246 0x18ec0158013041a 0x2c00180491426)) (q (w 0xae06781e68027 0xe201ac00506a1 0x39406e80b30dce 0xe6509863b01aa) (w 0x5f42d381d100d9 0x1ad43388105008a 0xc3c1ee8327111a 0xf60e387fb02a6))) (q (q (w 0x19143ae805700c1 0x31c4f9877d05d2 0x18dc2d785a7006a 0x16bc200403d807a) (w 0x13c41ab867d05d2 0x58c3be87990482 0xe401e816b0872 0x54c0c981c70ff6)) (q (w 0x2c009802b109a 0xc31d80491426 0x124509801303ce 0x7042eb40038006) (w 0x6dc3d7400b832e 0x1ca447187310d6e 0x3400780868027 0x2c3c27684dd0012))))))))) (q (q (q (q (q (q (q (q (w 0xc405980031436 0x24cc34887428057 0xb242ef81cd0a66 0x17d42c888c714ee) (w 0x93c47f40318326 0x9c0d6403980b2 0x165409585ca804f 0x9ac0b2403d8326)) (q (w 0x1e6431c8a630093 0x1bf446589b70ff6 0x64c0c5863d007a 0x22aa02cc1a10056) (w 0x1d7422e805702da 0x109c21e84470cfa 0x1bf410481a480c3 0xe408487fb032a))) (q (q (w 0x3243be81bf0eba 0x1adc31e818b00b2 0xac30187310d26 0xac31e883f0006) (w 0x16621980608073 0xd4406786030072 0x18f41608869107e 0x69201cc02b0006)) (q (w 0x1bf410480618296 0x6fc3a584810fce 0x62c064876907ae 0x33c2ac80030a46) (w 0x324144406d9002 0x69c03f80250442 0x16e416982031006 0x90c23b85af0b7a)))) (q (q (q (w 0x10f44e8845d12fe 0x2024067806d0866 0xe600180391006 0x1143ae81e50039) (w 0x254c1d78481035e 0x1bf446587fb0f32 0xac0c981a1007a 0x28ec123406d8c7a)) (q (w 0x6dc11188ff0716 0x180c39886930d6e 0xa743be408780b6 0x52c0fd80c902ca) (w 0x21c3fd86fd0412 0x21bc417818b00da 0x19cc35b802b0c7a 0x33c02c86030e62))) (q (q (w 0x21a441f83510c06 0xac001863d0582 0x1b6388887680b3 0xc3c31c804913b5) (w 0x232c4db87e70f0e 0x64c0d0803d0dfa 0x18437e40498316 0x16b431885e303d2)) (q (w 0x33c0c58601169e 0x33c02489e30006 0x156430187310d6e 0x1445a784fc80c3) (w 0x18428b8433087a 0x16440188011012 0xe601580030072 0x27bc03f83750099))))) (q (q (q (q (w 0x26ca02cc6fd073a 0x137c33e84d90b5a 0xb040498af509de 0xc01580390c7a) (w 0xbdc02c87e680c3 0x180c39886b70092 0xc220849b0ae2 0x47431c81648093)) (q (w 0x130437e88cb136e 0x156c0d0803d0316 0x202406780490aae 0xe422080611006) (w 0x18f409940398006 0xc30080390246 0xc2c07740398056 0x31c2e482490a5e))) (q (q (w 0x2a43be818904b6 0x22d458981450836 0x178c3ea84eb0e26 0x203420f86310c26) (w 0x2c7424a845700da 0x12601580030072 0x1724124830b0471 0x1da40c4825b018e)) (q (w 0x13ac30980490c7a 0x2c4c3ea8631028a 0x1b4389841b083e 0x125458e88b5101a) (w 0x12601c800308ae 0xf2c00380cb04c9 0x148c01e8159031e 0xeea003c3870006)))) (q (q (q (w 0x16621384471136 0x13ac1f980c50849 0x1c02d818f0796 0x1fec37e8059007a) (w 0x1cbc07686730dae 0x119400186030e62 0x2cc1c3882f0072 0xac31e88690092)) (q (w 0x186076860280b3 0x18f443480490166 0x2c4c45e40878056 0x40419a89f50136) (w 0xf4223875c8127 0x1e64126805b00ae 0x69c2ca80930032 0x2cc01c80030dfa))) (q (q (w 0x164015863d0092 0x18f401580870ff6 0xac31e883f06a2 0xeec02b874a8033) (w 0x1bf40038427088e 0x3b433986d70fce 0xc30187310e5e 0xe1c3fe803908ca)) (q (w 0x20242ac80490166 0x1f9a003c0191002 0x95a02cc55900c2 0xc291803d02b2) (w 0x15c4188aae80c3 0x111c4e8874b0c22 0x1842138433087a 0x69c049878701be)))))) (q (q (q (q (q (w 0xe1c01c8003000e 0x16437e85950ab2 0x12405988011012 0x31c18e40078032) (w 0x18c41fa82130bc6 0x2c4c2d687690c32 0x1c15084eb0866 0x1bf40fe80390006)) (q (w 0x2cc400880900b2 0xe400280190092 0x1ae439a867c800f 0x8dc41440198ac2) (w 0xbf400c83a50836 0x25c42b0892d03d6 0xc2d386371612 0x6631e80070056))) (q (q (w 0x2bbc48b82310c61 0x6401cc4410ad6 0x6600385a70006 0x2744024c5610e69) (w 0xc00c85a712e2 0x23c0894059800e 0x251424982370076 0x177c02c83a10aaa)) (q (w 0x4cc584853d0c6e 0x1c30085a70006 0x2d1c3c3403b8032 0x27cc07280df0fce) (w 0x12540ac80b300b6 0x274421e851d0a46 0x157c01d89710542 0x2004001800705ca)))) (q (q (q (w 0x245c11840198032 0x158401dc5a713ee 0xc58480190866 0x1c2d38039000e) (w 0x293411140078006 0x3741cc4019817e 0x6a41bd809a8073 0x14c430140598b42)) (q (w 0x21a426287fa80c3 0x18dc20f806c810f 0x23e22b8495101a 0x24007800d0021) (w 0x2960c288da8133 0x18d430881df0131 0x29e0018b13000e 0x1adc4ed80cf0f1d))) (q (q (w 0x1cc13686030e62 0xf740108329061e 0x860018007014e 0x8601086010401) (w 0x168c31a85e10031 0x31c3bb40198c6e 0x1c01081e6814f 0x104c00c8b148043)) (q (w 0x2c4c31a86110a3e 0x109c0af88aa8153 0x7744bb845d0e92 0x2e621986f48163) (w 0x2c5420980b112f9 0x1fb43fa896d00b6 0xf7413080b90fde 0x84003899d0152))))) (q (q (q (q (w 0x3540aa40b18006 0x4c14b83810b46 0x1cc435b81b70446 0x211401c87948027) (w 0x1cc435b801310ca 0xf7419482050c06 0x1c05480b1061e 0x1fba01cc021133a)) (q (w 0x1c01c80a512fa 0x17442240a98006 0x2674301801900bb 0xc3c009805c8033) (w 0x29405486030032 0xc010899d0072 0x15640304013800e 0x85403d8833070e))) (q (q (w 0x142c00980b305c6 0xd1430c40138006 0x233c1ee89eb0b5a 0x2034047871100da) (w 0x1c0018457092a 0x31c5a040198026 0x35403480df09e2 0x168c4d2897b035e)) (q (w 0x136c23b8637054e 0xe1c0ef80990272 0x238c58987ed0fea 0x4c05986030e52) (w 0x8600c8003000e 0x1dbc01cc185153d 0x1c0a980ed018e 0x29a02ec00315ce)))) (q (q (q (w 0x54c573805d0072 0x180c0108003000e 0x8f2010c0190166 0x845738039018e) (w 0x86001800702a6 0x19c06381ab0ecd 0x1cc435b8a4512da 0x2cc00980030c06)) (q (w 0xe6003830f0032 0x4f435280810d39 0x187c0af83fb027e 0x1e343a882d90c3a) (w 0x1762ac831f1076 0x1e543ac805714e5 0x25402e40619072 0x57c082813d008e))) (q (q (w 0x1842ac878d0ea2 0x19dc26d8477020e 0x4e41b086a90ce2 0x1ac435a86b70132) (w 0x109c21984470a6e 0x67c01e8595111a 0xd413680e503be 0x81401c85570112)) (q (w 0x8418783dd0652 0xac003801300f2 0x79c00c80b30006 0x31c3b34021800e) (w 0x120c418403592ee 0x139c0f7817f0bbe 0x17ec21380350132 0xe1c1e583bb06c2))))))) (q (q (q (q (q (q (w 0x1ca43f687f500b6 0x4c301872f0dae 0x844ce80b3000e 0x1e5201ac0190006) (w 0x29c0d884f1062e 0x28d4522886910ca 0x1cc432c86b70056 0x11e4ce86030e52)) (q (w 0x1e5402ec1f30361 0x394534886910ca 0x264273843d02fe 0x1adc32c8035008e) (w 0x2c4c30187310e52 0x2cc00980070056 0x844ce80030032 0xae010899d0072))) (q (q (w 0x5201ac36106fd 0x1e1424188c508a2 0xd420984e702fe 0x63c1f98427080e) (w 0x21fc47186d70796 0x1cc4394872f0ce6 0x1fb43fa8b15070e 0x119403c850b0fee)) (q (w 0x844ce80030026 0x6405980070056 0x39434580be802b 0x18dc0ac8130806b) (w 0x16c26d89f315ce 0x267401a88390a3e 0x1c07280031626 0x1ddc17a834c8073)))) (q (q (q (w 0x1d640ac815b04d2 0x1e5402d848113e6 0x10f40bf80351072 0x54072803909ce) (w 0x267400180131626 0x2cc003802b0042 0x6dc47c402b8032 0xe626d8522806b)) (q (w 0xe43bb80a50a3d 0x16c0c384470c52 0xd441c879500c2 0x2e400a80e513e2) (w 0xc3c1ee832904c2 0x2cc010899d0056 0x1c00180130032 0x34004804c8027))) (q (q (w 0x28040094009801e 0x155401f8492801b 0x177c2d3853d0226 0x166c2e3400f9612) (w 0x660048015887a 0x149425683a1001d 0x6419384330686 0x180400683dd04c2)) (q (w 0x169c0018971000e 0x10cc30c400d8026 0x9842d389710132 0xc0098a0107ba) (w 0x178c077400f800e 0x53c2e38b090436 0x54004800f0866 0x3450083dd04c2))))) (q (q (q (q (w 0xc00989710b4e 0x77c004400d800e 0x342a883231626 0x124a007c0070006) (w 0x16400880fb0082 0x4542f085e30dfa 0xc8c58980091312 0x6bc11540138aa2)) (q (w 0x168c4bd854701aa 0x1ca447185930b8e 0x2cc17188ed070e 0x534007899d0026) (w 0xc8c5898009087a 0xc003800d0aa2 0x4c13086fc8027 0x7ba009c007001a))) (q (q (w 0x177c2ec84e706ee 0x240ea8989002b 0x3c2a883231626 0x1c00681d50026) (w 0x169c024400f8006 0x15445898009001e 0x1c001800d0646 0x43c5858008801b)) (q (w 0x2007c4950e26 0x643984530196 0x984009c5711229 0xc00684670033) (w 0x29c42454003800e 0x18d431b85e115d2 0x362ba8008800f 0x23400440219626)))) (q (q (q (w 0x2421987e88057 0xd60c981a107ee 0x2201fc63f0fe5 0x11e2d3897f0b52) (w 0x286c019897f0011 0x11e20080468067 0x19e0a985a7032e 0x25c417e81e30069)) (q (w 0xc5c18c869880f7 0x2b3c00440818236 0xba044c5e10c22 0x23d2017c18b0252) (w 0x1304004408d842e 0x25650287fa811f 0x25e17e892d012d 0x1abc01985af0565))) (q (q (w 0x25c402480088067 0xe0c00040498b4e 0x1384004400180b6 0x4b408680108133) (w 0x13d403b805f00ca 0x72008c1e5121e 0x17ec18640658326 0x2a606e85c0814f)) (q (w 0x5d4487802b0159 0xac21b80088057 0xae0ba81e5121e 0x16c4056c8ef0011) (w 0x2c62e585c30bbe 0x482059c0b50b11 0x23940f040b5898e 0x46425d85888173)))))) (q (q (q (q (q (w 0x2fe22b8497139a 0x192a059c6b90165 0x29dc2ef8933004e 0x2132013c56f0b22) (w 0x18fc05c868d0242 0x210a05cc0cf098e 0x33c05c868d1202 0x10f40448b08818b)) (q (w 0x131c3ea851d00da 0x212c24a8b1d08ae 0x22605c80c510c2 0x5e439181f50011) (w 0x22606780888173 0x10f4004897100a1 0x14628e87d50882 0x31640384cf1021))) (q (q (w 0x200a068c2fb004d 0x164405840c5818a 0x133c42240b194ee 0x64406240e790d2) (w 0x8fc12940c5898e 0x3b4267805281db 0x84413681b70146 0x1f406d83ad055a)) (q (w 0x1bc3468a3901ce 0x14e04480b5018a 0x14c0a884990495 0x131c593880e80a7) (w 0x1f602981b30112 0x29dc0c9860d0161 0x1122058c11702a6 0x8840ed841d00ea)))) (q (q (q (w 0x16540cf803d0b86 0x119c0c9815305f2 0x212c269877b017e 0x218403e8871099e) (w 0x2d60298089101e 0x289c2f1804113b9 0xc8c4c389890e66 0x203c05f81490402)) (q (w 0x134c3bd80b50112 0x1f443884cf1096 0x10602984c710c2 0x235a029c0cf1095) (w 0x135c42584950bf6 0x24a443884c70ef6 0x1f60208089101e 0x1f40c2800f00a5))) (q (q (w 0x24040208089101e 0x1c3c1b3400f8082 0x54c05881930b22 0x71c3fc40418bee) (w 0x33c020884a80fb 0x13d427180088083 0x2c605181b28113 0x2d616c82e10d31)) (q (w 0x10ac04f813b0a29 0x1d6c0b1883d0762 0x81c05a8902813f 0x267c04f831904a2) (w 0x1aa432b86650e16 0x19b4335866f0ce6 0x374435875b141e 0x29f4513409f907a))))) (q (q (q (q (w 0xbe403a819b026a 0x27c0c0844b07ba 0x3841dc86490d42 0x30442580bf107a) (w 0x20ac00780cf0196 0x58c13681530676 0x2c43cb806710ce 0x10443881b310c2)) (q (w 0x28a4587400f80fa 0x10631f88711436 0x3c0d98861101e 0x19e2b88274801f) (w 0x242de84f50045 0x18442d688bd0392 0xc8c4c486370bbe 0x3c23385950402))) (q (q (w 0x14c40785fb0366 0x3e0d988610082 0x142011c00500a5 0x14c007849509d6) (w 0x1334023400f8366 0x200a020c5610b4e 0x8fc3c74047819e 0x1d6346800e80a3)) (q (w 0x177c30880ad0b95 0x90445c82610b2a 0x27e2f7856f1196 0x1cc04f80cf00a1) (w 0x1460078075055a 0x1444428499008d 0x18fc41f4047801e 0x16bc1ef8a0c80a3)))) (q (q (q (w 0x1a343d88591066e 0x18fc434407584f6 0x2b631f884c813f 0x1a3403a80bf819e) (w 0x1a344e08a0c80eb 0x2fc19d807503a6 0x11e00780470d1a 0x11c346890102a1)) (q (w 0x3e0078969001e 0x3c023ca4910ad 0x246402c825c80eb 0x3c1ca40598bb2) (w 0x2c6058880e817f 0x192062c00f04fd 0x21c41708903032a 0x1140608b051306))) (q (q (w 0x21f406581af0376 0x20ac13681f3123a 0x2c43cb850310d6 0x54c0078857070e) (w 0x31c3bd807d101e 0x33c570884b101e 0x76437c86b70cb2 0x2c43cb850310ce)) (q (w 0x196007883d10ae 0x19403ec0c5101d 0x17632b805c80cb 0x257a032c02300c9) (w 0x41433785fb0daa 0x6fc09c84270762 0x13ac39180a515b6 0x1dec0c2883d070e)))))))) (q (q (q (q (q (q (w 0x3c42b80df018e 0x218440780b10f2e 0x2b6a052c05300ca 0x203c063877b030a) (w 0x2940af875b088e 0x19443080b10f2e 0x3142568524818b 0x2940af875b088e)) (q (w 0x1e5c063877b030a 0x203c03288610162 0x1f603e8867001e 0x31c3bd848700a5) (w 0x1f4407806510c2 0x14c05f81e080a7 0x26f4453406590c2 0x13ac27880b880fb))) (q (q (w 0x29603280cf1096 0x2c619a81f50041 0x12b2052c0a50365 0x109c4ae40b995b6) (w 0xf42ca819f0a6e 0x260205fc3870326 0x70c2d3897103fe 0x4ac05f8867032e)) (q (w 0x1b5446c87f90dfa 0x25bc335866f0cae 0x3c42b8053107a 0x60c05c8524817f) (w 0x1e5c05f83b1088e 0x19400781b3014a 0x2fe239809a8173 0x18d400a86110b11)))) (q (q (q (w 0x93c19e830f1626 0x212c27581bf0eb6 0x1b14063877b019e 0x1e5c01b806b0ce2) (w 0x20f442b80b9014a 0x1d416e8065001e 0x1f200ac02300a6 0x8e23288c909ee)) (q (w 0x14e51c80e50fe9 0x19600a800f01e9 0x5451c800f0221 0x1d600a8a3910d2) (w 0x142c00780f50661 0x2dc42c407d802a 0x2de07a8810814b 0x2e600a800f02ed))) (q (q (w 0x2445e85db0b3d 0x31608083351626 0x54052863f0171 0x18ac42740b9801e) (w 0x3c00a88410172 0x3d43fd40b9819e 0x2da073c015001e 0x540378015001e)) (q (w 0x1be0378014816f 0x163c30487370c41 0xc3c2e186310852 0xfc40048b130b5a) (w 0x1d2a076ca370a1a 0x3de02280570056 0x12ac076812b07f1 0x9ec070887b0c92))))) (q (q (q (q (w 0x3941368015070e 0x3b606080cb0172 0xea42d68437135d 0xac008805f0012) (w 0x3c0ac816f0e96 0x17e27880151472 0x19ac170865703f1 0x3dc02f810501da)) (q (w 0x202c1d6813709e2 0x31c3b480e504da 0x2e400a8a391012 0x240c0f2826280bf) (w 0x6ec32c874b016a 0x11402b804b035e 0x18bc43e891d0df2 0x30402f87870a06))) (q (q (w 0x202440587e7070e 0x103c03c806f100e 0x9ec05c8a39037a 0x200a025c0b7002a) (w 0x17e06d880101a6 0x200a025c0150096 0x9ec025806f1166 0x1d72025c0cf002a)) (q (w 0xae02280570056 0xfe414a820501d1 0x12ac32b887f0852 0x13c401581050cd6) (w 0xae437838701ca 0xac3cc85030e4d 0x194198877d02e2 0x31c1c3826d0196)))) (q (q (q (w 0x12c05c801500ea 0x15e517884c8057 0x9ec00783ad0056 0x3fc303402b802a) (w 0x1be00a827b0be2 0xac03780f51099 0x12a015c015001e 0x1a9c00b406f8c7e)) (q (w 0xe1c07283130852 0xcf200bc26d01c2 0x1aa43618285040e 0x298c18a86b10cae) (w 0x5c10288cb0f26 0x32c13680e10c9e 0xdba03ac85d0182 0x79400880090b5a))) (q (q (w 0x56400f802909e2 0x1bc42d877500ea 0x2e403c827b018e 0x12c16e80151472) (w 0x34c31f88368023 0x4602580150022 0x185c00880ad1085 0x262008c04b0056)) (q (w 0x17c447d8b2b0b5a 0x44073402994b2 0x12c00887f30c7e 0xc4063865c8023) (w 0xeb400a827b1166 0x5413d88b28057 0x1a9c038833c8063 0x26da037c4290d86)))))) (q (q (q (w 0x5c102806f061e 0x38406580c10c9e 0x211c16e80e504da 0x16b40044017870e) (w 0x111c0f281dd0b92 0x5b43c7875303ea 0x31c3b8801702c2 0xac1988031108a)) (q (w 0x28e403c804b04f6 0x2e4008850b002a 0xae03e8010802f 0xf4c00e80430e7d) (w 0xcf40ca8045048a 0x19c4361890312de 0x1ac435a86570d52 0x17643c78a63062a))) (q (w 0x3c506860711e6 0x2e41368a3904f6 0x54253804b05ba 0xac01888330882) (w 0xec011002e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,31243254964457614526550465528636101085502569357353),(1,121),(2,1745097),(3,1035946675981058238),(4,14631420108),(5,127008761045032),(6,13826097342),(7,14429388853),(8,8264961066130395799592),(9,123708548448429),(10,16643981365),(11,55010552389385822306476072),(12,123708548587693),(13,1794223),(14,55010552389375926567501856),(15,123155906043937),(16,1671358),(17,1139527815995302008),(18,116561655931021),(19,9335174018562070585385),(20,16980582613),(22,8322211925),(23,97868145991732),(24,1013427022200217640),(25,2072628),(26,1013429774737375272),(27,1116979577060073505),(28,1013430326977495200),(29,138004280434896),(30,13960060968),(31,1008906380478259254),(32,15503909057),(35,136353804157048),(36,15503990990),(37,65974993068072),(38,9798992004),(40,1135017063770292289),(41,1121496369619197975),(43,616564265526762257295688564820),(44,621516025757650213495638499369),(46,8377397775155182643883748484259871),(47,136894835392576),(48,84633293776104745180381206),(49,1116993320955412532),(50,16979525685),(51,114362699751600),(52,117659959279639),(53,10330568534581466963999),(54,8486475169637500305608),(57,116560446799925),(60,1491011),(61,127008692928552),(63,127556503576628),(64,8032601757908981983470255819898884),(65,13892944031),(66,136349911810133),(67,76170812957718852141654057),(68,121510330744989),(70,9003029041897000099892),(71,119860593500324),(72,15237447501880391680031),(73,1062966622330060959),(74,1135012117779759134),(75,127006412292137),(77,138004548583588),(78,732948758678933967724783665156),(79,1135033556780458049),(80,124257967702056),(81,12953313437),(82,136903559970902),(83,118761685950597),(84,1261038134314115080),(87,127557308883055),(88,123707340349597),(89,9150625511935057764472),(92,8053768245),(93,15503646772),(94,1017926228882333748),(95,812164534573992128075023327273),(98,1121517267789996191),(104,9335174018563479871529),(105,16711852233),(107,170428463505427),(109,16711688264),(117,8707732500884695056524),(119,959370086669647924),(120,1013428127953821748),(122,16980582614),(128,14698340511),(129,262470492369558262365773406226),(133,959370085729984564),(145,138552828133500),(146,117658213859413),(147,1139547607808819252),(148,103915459944500),(151,16711688244),(153,9150598488138068787264),(156,117112150016204),(160,31435023117833409923301384),(161,1116958681976872999),(167,106115557072948),(174,1531277205459083332),(185,1121513418626170952),(197,2007092),(198,1121520016568869021),(201,1908776),(204,1098981124422737972),(208,11073388584),(209,64080447601123426092638249),(211,11611185204),(216,8377397775155182643885397886017577),(220,15503564852),(222,16711606312),(226,8053940326),(229,1139547059529613432),(230,12483698728),(233,105565330513961),(237,127557644689572),(238,123709756252305),(242,11879456808),(243,12952436776),(244,136352328237097),(246,1949923),(248,119688268305299409180672066),(251,12281348136),(257,12483674284),(260,12282388532),(261,1576312652513779742),(263,1387177408666705956),(267,12550823988),(270,127558516842548),(271,16710533160),(276,108207678867607536974618697),(281,1071984268623208631),(285,54500599432166288004794450710660235282),(288,13893116063),(301,12483698833),(303,9150598488138068492316),(315,139100906020916),(319,127007955943617),(323,139100905775156),(329,15503843518),(340,16711606324),(353,74961702841849758124073117),(367,103914520420404),(372,106115557081245),(377,797224555756265524),(378,106115556941876),(383,783720903834050612),(388,16980189236),(402,134155586871497),(406,14362001472),(415,75564984988835240177492022),(419,116556286443604),(425,462804790350056340991316879557594156417028),(427,106115489849489),(461,117658347823127),(467,127007955992776),(473,16980082875),(474,19647332212721736380235784),(492,1134975279509610535),(494,12953575596),(497,32039855016569795229794310),(514,9150598491986426708088),(517,136902620020800),(532,15237402456538739040278),(560,3210116313280856645670),(563,1581228),(571,120960977617050),(591,136905573982409),(597,1433759),(610,463918595274367017),(661,1139532216055480348),(681,15973703870),(698,1794238),(719,136904365940932),(746,28412966823211121684848671),(789,16711950549),(796,127557309030589),(801,58487999441028387955943174269621551108),(804,1787965337157812228),(810,1139547607807819828),(811,3383607),(824,3514649),(825,3547417),(831,3252517),(834,8560226109437931724809),(835,12819202207),(838,16711868629),(839,3481897),(841,3547433),(842,1769972931565568044),(843,123708548448431),(852,3416373),(860,15503909071),(874,3481929),(875,3514697),(877,224855832674310),(886,3416405),(887,3800452665380647993351),(894,1499308),(904,118761685926023),(905,123709555335328),(926,10920936402533539455012),(956,9150598491985956544632),(973,614086269459063279170169839736),(984,1139547609151111356),(1013,7379517371482253041727),(1030,123709488275654),(1034,1139540462392541341),(1046,1116972980930379896),(1048,124830814715678308998627350),(1078,12618036865013211799574),(1082,1540282755446382614),(1085,3468379737510031573000),(1087,3383639),(1090,2040024),(1097,1013430876934242449),(1114,123709488275606),(1115,1581233),(1116,16778797215),(1118,119861063303365),(1122,1261030437732663313),(1125,1409183),(1130,1261048032200409105),(1134,10367534088020646502422),(1135,16711950537),(1137,3383655),(1144,954868682508214356),(1152,16711950551),(1156,3514711),(1158,864791192402665526),(1172,2072769),(1183,71333560125763489279221905),(1187,105563586043937),(1188,1139528367697477686),(1189,31433842382079912250097672),(1196,16980123837),(1204,16711868617),(1206,106115690315806),(1212,10920940906132697063462),(1213,124825649627337670324174870),(1214,100066027806774),(1221,109960826789897),(1232,1035945576267300947),(1236,9150553421901131186296),(1253,108202698242201285109932073),(1255,10330613578273650974737),(1258,1013416031648350367),(1259,1261048030589878294),(1263,9187455929888497270838),(1265,105563585945664),(1266,869298093987979421),(1269,1035942826683719814),(1278,116558702215221),(1280,1892542),(1284,8560194582591139094664),(1293,2072783),(1304,1117012568382709880),(1307,119687567288493311217205314),(1308,2040039),(1312,2287643984012358369288),(1313,2398324448454615752712),(1314,1396163717401862197),(1325,7674633752569565028492),(1326,16778649759),(1330,75263934301249864729862228),(1334,11437445230550092947487),(1335,215511728767022),(1383,1040450275608510671),(1392,3800466176181677662239),(1412,2048231),(1413,1013428677710028960),(1415,2072796),(1417,1695934),(1425,11474370266987869519910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2607348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x5a42938a650ee1 0x129c220801d02b2 0x12c00b80311066 0x1fba00bc011002a) (w 0x6f400880170062 0x2022008c0cf002a 0x5e00a8a391252 0x1fcc4a484e901a1)) (q (w 0x3c00b84c50fce 0x5e00880b9002a 0x74a00ec0db03a5 0x76c004402b8676) (w 0x9042ba81950ade 0x29143ca820f061e 0x1aa432b805d0362 0x2194008866d0cd6))) (q (q (w 0x28e43fa80b91012 0x10fc0554031802a 0xba4004808b00ee 0x279412083290aea) (w 0x5640b182690f2a 0xc44e789d70eb2 0xa404380c70eee 0x1fd402980cf108a)) (q (w 0x4400a8a391012 0x177c02c40298172 0x15bc19f88bd0956 0x241c3805b10f6) (w 0x1e14120896d0aea 0x2e400884c515c2 0x32c3244043802a 0x12e3fb8079146e)))) (q (q (q (w 0x1c5436b89090001 0x8a431940018aba 0x167a02cc5df0a52 0x16402ec009117a) (w 0x364071804b0002 0x1fdc2ae80790086 0x25b42ba800907e2 0x131457087850482)) (q (w 0x600a80b90022 0x1dc21f8a5b05d1 0x5ac3a4876706ae 0x2212021c15902de) (w 0x2402180010952 0x1e144b682410aea 0xa42628ae10fce 0x2e400a800f0a16))) (q (q (w 0x182000c3ad0022 0x13ac0c2818d1126 0x21143bb80310946 0x14c42d80cf018e) (w 0x5c04383ad1012 0x5451c80b90002 0x18ac3f940178022 0x400b84c500e6)) (q (w 0xac00880b9002a 0x4400a801d0022 0x415688088003 0x9a00bc0151472) (w 0x5427b8815060a 0x18ac40f401d8b22 0x140b94027802a 0xae15688028053))))) (q (q (q (q (w 0xc658980890189 0xab43c38769066a 0x54000802b018e 0x2e4008801715c2) (w 0xab43158806802f 0x54000802b002e 0x5e067801500be 0x31c3bb801d013d)) (q (w 0x5451c80170022 0xae00a8a39108a 0x1df45878a1b0a55 0x1e6404a80308087) (w 0x41458043003a 0x2b8406380150022 0x4400b802b0c7e 0x15bc02b401d8172))) (q (q (w 0x54007863f003a 0x7628583ad002e 0x28e4422862b10b5 0x18d2015c01d002a) (w 0x404589805d0bbe 0x43158793066a 0x1512018c015003a 0x21b411d85d1045a)) (q (w 0x21fc471897b0daa 0x19bc28385050182 0x584035887b0cd6 0x16c00b803101be) (w 0xac1c380110aba 0x2c44fe40318172 0x7401888430002 0x25ec05786fc8087)))) (q (q (q (w 0x1ac0a0866b084e 0x10c3c780df02c2 0x5400080310ade 0x442ae805b002e) (w 0x4605c802b070e 0x740088027102d 0x2c4c2d682328023 0x460678010803b)) (q (w 0x31c3b7802300a1 0x5c000801101a6 0x18fc0914001802a 0x5c007800100ca) (w 0x5400880288003 0x237c421400f8002 0x54000800f1066 0x600180cf0022))) (q (q (w 0x10cc149801d012d 0x2c22007c3a70ac2 0x4602484330076 0x1c4c58580390011) (w 0x5e0008032802b 0x22f410180010119 0x6e435c800b0142 0x2e000818b0a5a)) (q (w 0x21c200ec00103cd 0x5e00b80030d1a 0x11a011c4c510cd 0x87a013c0170006) (w 0xc6013802b8002 0x1441f82a9010d 0x5c01380a51472 0xeca018c0010062)))))) (q (q (q (q (q (w 0xc201cc00104ee 0x5e00b802701ea 0x9e135819501dd 0x203a018c63f002d) (w 0xc430803103ce 0x18e4085403b8002 0x1c44406882d13d6 0x64c0ed800b0042)) (q (w 0x29c22b80050342 0xc42b803b092a 0xc4430400b8002 0x11e00e880e8087) (w 0x3ba010c30f0041 0x4e423b8217058e 0x16b401a8203080a 0x111c01e85c90b5e))) (q (q (w 0x19ac46a875b03ca 0x39441e83870852 0x76c01080050016 0xc01d81930342) (w 0x44433400b8002 0xc0c9800b0043 0x2e00180470076 0x400180f10085)) (q (w 0xa54013873c8077 0x19ac33786570d1e 0x58c0828001036e 0x16c051879701ba) (w 0x1dec17a80f110c2 0x10443340278002 0x2c01d880f004e 0xc002877b107a)))) (q (q (q (w 0x22f42ef80bc804f 0x22e446585750012 0xee00083290482 0x150c34a838514dd) (w 0x1cf42e982071396 0x195c471868f052a 0x19ac3378319062e 0x3740548a411296)) (q (w 0x18fc407803b0f2e 0x5ac02d886b002e 0x20f42ae81b7004e 0x9e0058003000a) (w 0x2cc2d380970aa5 0x2c145802710ce 0x7a2013c00310ae 0x1cf40ca810b0692))) (q (q (w 0xc3c14b86b30d1e 0x6dc14580151626 0x26a407e89eb0002 0x1c44036880d01aa) (w 0x2c145853f116a 0x29c22b8005107a 0x215c0138861092a 0x101423840158006)) (q (w 0x125400a8867159e 0x215c22b802710c2 0x5600080030316 0x11e4145827f03d1) (w 0x2c00a84c510ce 0x2e0018005107a 0x29c07980fb0099 0x1fe200ac495116a))))) (q (q (q (q (w 0x4001800b03ee 0x215c00a8042804f 0x18c001800b0ff2 0x400580030ff2) (w 0x20c436a80be802b 0x37c035866b0cde 0x1e5a01dc3870aba 0x69c2ca803b0126)) (q (w 0x20f400a80270dfa 0x1fe405d8867000a 0x18c00080030016 0x4001800b0ff2) (w 0x2a00ac68d0017 0xc44274027910a 0x5400580270946 0x9c00a832c804f))) (q (q (w 0x410f800a802b 0x131431f8028804f 0x2c00a8027002e 0xa431f885a8053) (w 0x2c51c80170c56 0x5c315803e8053 0x202200bc00b0052 0x102c01384c5025e)) (q (w 0x40058a39000a 0x1f9a002c017002a 0x2c00b8005025e 0xaa400540058002) (w 0xba002c001000a 0x2e000821d0bce 0x5631f803310e1 0x5e000801d101e)))) (q (q (q (w 0x5600080030029 0x58c3ad83570f2d 0xc3c520402782de 0x1d6c30880550c6a) (w 0x22dc03384451462 0x50c051879701ba 0xa600082f5004e 0x29041878a01000d)) (q (w 0x9c051879701ba 0x441e805b05ea 0x215c13f8022800f 0xa441e84b1000e) (w 0x5c00a880f0286 0xc3fc80050a16 0xc002884b010a 0x1a1c041800c800f))) (q (q (w 0x40c58325043a 0x69c2ca893e801b 0x5646582f305be 0x400283091099) (w 0xb44b480a4802f 0x49a00bc007002e 0x21343d8803912b2 0x20fa011c001000a)) (q (w 0x1df2013c0010066 0x1e6446580c90016 0x16c01983d91486 0x15bc0b8802b004e) (w 0x2042011c0010046 0x409780230caa 0x1ec4143897c8047 0x5c01187ef0ff6))))))) (q (q (q (q (q (q (w 0x5e0008007000a 0x2972011c00511e1 0x400682ff0bbe 0x30c321815c801b) (w 0x1bbc3758705019a 0x1e1c0b185030122 0x20144f1800b001a 0x202401581b712d2)) (q (w 0x28e401184cf0c7e 0x24341d680db0ade 0x5c00383ad01b6 0x9e000812e8047) (w 0xa6000821f000d 0x251c3a580150f0d 0x56000816f02c6 0x274103867f0101))) (q (q (w 0x33432b868f0e7a 0x275c4a5866b0cde 0x15740db805b01ba 0x2c3b440318002) (w 0xc43c388cb0192 0x202c4048029002a 0x28e431f840b1006 0x15bc0118027002e)) (q (w 0x9c4868005000e 0x292003c007002e 0x40944015805a 0x8e000814e802f) (w 0x822014c0010315 0x40d3402d8002 0xce00082a88063 0x87201cc00105fd)))) (q (q (q (w 0x40dc403b8002 0x1060008198807f 0x682021c00100fd 0x401a40478002) (w 0xbe000802e806b 0xea000c00100f5 0x290a024c8cb03da 0x25e200fc793003e)) (q (w 0x5c3498221048a 0x3242a187750e2e 0xec2d180250a52 0x12401885950086) (w 0x16c2ae801f1196 0xac0db849f106e 0x210c0148027100e 0x28e442d856f000a))) (q (q (w 0x5e003800310c2 0x2c4c2ba8031011d 0xc3c18a8793001a 0x28243ab403b8ade) (w 0x11a4462804506c2 0x3426a820b003e 0x21d400583530e06 0x242406680c30db6)) (q (w 0xe341c786ed0ce2 0x118435886b50702 0x131441b803b052e 0x3243ba802b036e) (w 0x216c2b7885d00f2 0x210c22680e51472 0x201a006c005000e 0x54427800d004e))))) (q (q (q (q (w 0x210c0018861002e 0xd2006c007000a 0x1040e682030036 0x64c02380290016) (w 0x14001884b010a 0x290a00ac00d1202 0x5200bc797006e 0xcec006890103d2)) (q (w 0x48c07a81ca8037 0x68c420401f800a 0xe62558038806f 0xf40e686970405) (w 0x32412f80410882 0x14014802b1096 0x77401a403b808e 0x19cc46a875b03ca))) (q (q (w 0x219c12f886d0df2 0x39422680010192 0xac4258857107a 0xb0a000c0050076) (w 0xc5458987970ef2 0x1a142344035861e 0x192401c81f1002e 0x1bb406680c30016)) (q (w 0xe041c6838f0d62 0x97c01a8461052e 0x50c00880c910ce 0x21ac42b80e5089a) (w 0x400f80051096 0x4646f84410ae2 0x20f4262800f10cd 0xed43c8400f90ae)))) (q (q (q (w 0x2c01c40178736 0x1442081250017 0x1e4418a8016806b 0x214402d81b7006a) (w 0x5e2b78a39106a 0x18c42e4861304b5 0xd4c1f880090b5a 0x1bb4061844703ba)) (q (w 0xe341c7898b009e 0x29b42308a410d62 0x2c3c687eb02c2 0x131441d80c90ede) (w 0x1e400281b7006e 0x13541f1400981ca 0x6d406b810308d2 0x141437686570852))) (q (q (w 0x19b43358a410a0e 0x1ac18a81610baa 0x3243bb800b0f2a 0x26841a3883900b6) (w 0x5c0728009038a 0x440078a390ade 0x6c001801f0002 0x60068079000a)) (q (w 0xc3c2d18b2314d9 0x157429486350c62 0x20f43cb853b0136 0x219c00989d5004a) (w 0x9842ca802301d6 0x50c2338031007e 0x240400a8003101e 0x400680050052)))))) (q (q (q (w 0x202451c81328013 0x131446f840a8023 0xcb400281330056 0x2140c2879a8027) (w 0x641ee8b131096 0x7426280db107a 0xcb400680030026 0x4e00280090002)) (q (w 0xeb42b880db0041 0x74013800e802b 0xc0098011002a 0x3400280010012) (w 0x1a446e806a8003 0x25f2004c7f10f0a 0x1f9c22680090016 0x1fd401387f113be))) (q (q (w 0x15bc480802b110a 0x1fcc00187f91472 0x1c00280010fde 0xc019884a8003) (w 0x212002c001000a 0x1bf4000802d005e 0xe0018001000a 0x180330001)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h12 h44 h58 h59 h64 h76 h81 h92 h111 h114 h120 h123 h127
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2607348 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4067,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1066 85),(R u101 Z1934 101),Z3052⟩,⟨Z308,(R Z1282 u81 81),(R (R Z2193 u44 44) u59 59),Z3493⟩,⟨(R u12 (R u10 Z566 10) 12),Z1544,Z2387,Z3756⟩,⟨Z817,Z1765,(R u37 (R u21 Z2710 21) 37),Z3963⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4086,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1128,(R u101 Z1997 101),(R Z3183 u58 58)⟩,⟨Z379,Z1384,Z2260,Z3546⟩,⟨(R Z670 u69 69),(R u127 Z1583 127),(R (R Z2484 u111 111) u128 128),Z3830⟩,⟨(R u114 Z924 114),Z1808,(R u114 Z2798 114),Z3987⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4114,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1171 85),(R u120 Z2054 120),(R u64 Z3283 64)⟩,⟨(R u12 (R u10 Z462 10) 12),(R u92 (R Z1446 u76 76) 92),(R u101 Z2320 101),Z3613⟩,⟨Z749,(R u92 Z1637 92),(R Z2615 u59 59),Z3897⟩,⟨Z969,Z1849,(R (R u120 Z2906 120) u128 128),Z4023⟩⟩,⟨⟨⟨Z174,Z4138,Z174,Z174⟩,(R u120 Z1223 120),(R u121 Z2109 121),Z3385⟩,⟨(R u12 Z520 12),Z1518,Z2361,Z3668⟩,⟨(R u12 Z783 12),Z1712,(R u120 (R u114 Z2674 114) 120),Z3941⟩,⟨Z1016,(R u37 Z1885 37),(R u121 Z2940 121),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4072,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1080 21),Z1957,Z3105⟩,⟨Z333,(R Z1339 u74 74),Z2205,Z3503⟩,⟨Z621,Z1549,(R Z2406 u63 63),Z3763⟩,⟨(R Z824 u76 76),Z1774,(R u101 (R u85 Z2736 85) 101),Z3967⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4093,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u21 Z1133 21),Z2016,(R Z3206 u128 128)⟩,⟨Z401,(R u92 Z1424 92),(R Z2271 u76 76),Z3564⟩,⟨Z707,(R u127 Z1589 127),Z2488,Z3858⟩,⟨(R u114 Z928 114),Z1815,(R u120 Z2838 120),Z3997⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4119,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1193,Z2059,Z3321⟩,⟨(R u12 (R u10 Z472 10) 12),(R u85 Z1482 85),Z2330,Z3620⟩,⟨Z764,(R u92 Z1644 92),Z2630,Z3902⟩,⟨Z980,Z1857,(R (R u120 Z2910 120) u128 128),Z4028⟩⟩,⟨⟨⟨Z183,Z4152,Z183,Z183⟩,(R u120 Z1228 120),(R (R Z2138 u44 44) u58 58),Z3417⟩,⟨Z528,Z1529,Z2367,Z3690⟩,⟨(R u12 Z789 12),(R Z1737 u50 50),(R u120 Z2678 120),Z3946⟩,⟨Z1038,(R u101 Z1894 101),(R u121 Z2944 121),Z4051⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4077,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1103 85),(R u37 Z1961 37),(R u127 (R u121 Z3143 121) 127)⟩,⟨(R Z347 u69 69),(R (R Z1363 u28 28) u59 59),(R (R Z2221 u111 111) u123 123),Z3514⟩,⟨Z648,Z1554,(R u64 Z2449 64),Z3786⟩,⟨(R u21 (R u1 Z847 1) 21),Z1787,(R u120 (R u114 Z2790 114) 120),Z3971⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4100,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1156 85),(R u120 Z2043 120),(R (R u127 (R (R Z3258 u111 111) u123 123) 127) u128 128)⟩,⟨(R u10 (R u1 Z408 1) 10),(R u92 Z1431 92),(R Z2275 u76 76),Z3574⟩,⟨Z721,Z1596,(R u114 Z2586 114),Z3864⟩,⟨Z941,Z1822,(R u120 Z2842 120),Z4011⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4126,(R u12 Z156 12),(R u12 Z156 12)⟩,(R Z1204 u56 56),(R u57 Z2074 57),Z3327⟩,⟨(R u10 Z478 10),(R u85 Z1490 85),Z2342,Z3651⟩,⟨(R Z773 u111 111),(R u37 (R u1 Z1666 1) 37),(R Z2644 u123 123),Z3906⟩,⟨(R Z988 u81 81),Z1868,(R u57 Z2926 57),Z4035⟩⟩,⟨⟨⟨Z247,Z4165,Z247,Z247⟩,(R u57 Z1248 57),(R Z2166 u74 74),Z3437⟩,⟨Z551,Z1536,Z2371,Z3716⟩,⟨(R u12 Z796 12),(R u114 Z1752 114),(R u120 (R u114 Z2685 114) 120),Z3950⟩,⟨(R u21 Z1048 21),Z1905,(R u121 Z2975 121),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4082,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u85 Z1108 85),(R u37 Z1972 37),(R u64 Z3161 64)⟩,⟨Z374,(R Z1367 u59 59),Z2252,Z3521⟩,⟨(R Z665 u69 69),Z1570,Z2474,Z3820⟩,⟨Z897,Z1798,(R u120 Z2794 120),Z3979⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4107,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1167 85),Z2048,(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨(R u65 Z449 65),(R u92 (R Z1441 u76 76) 92),(R u37 Z2290 37),Z3603⟩,⟨Z734,Z1600,(R u114 Z2591 114),Z3874⟩,⟨Z946,(R Z1842 u44 44),(R u120 Z2888 120),Z4019⟩⟩,⟨⟨⟨Z160,Z4131,Z160,Z160⟩,(R u120 Z1217 120),(R u121 Z2096 121),Z3339⟩,⟨(R u12 Z516 12),Z1507,Z2353,Z3660⟩,⟨Z777,(R u101 (R u65 Z1692 65) 101),Z2655,Z3911⟩,⟨(R Z1011 u28 28),(R u37 Z1875 37),(R u121 Z2931 121),Z4039⟩⟩,⟨⟨Z290,(R u121 Z1268 121),Z2170,Z3467⟩,⟨Z557,Z1540,Z2375,Z3724⟩,⟨Z807,Z1756,(R u114 Z2689 114),Z3955⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1912 37),(R u121 Z2979 121),Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4068,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1936 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨(R Z323 u5 5),Z1288,(R (R Z2194 u44 44) u59 59),Z3495⟩,⟨(R u12 (R u10 Z567 10) 12),Z1545,Z2389,Z3757⟩,⟨Z818,Z1770,(R u37 (R u21 Z2716 21) 37),Z3964⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4089,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1129,(R u101 Z2000 101),Z3193⟩,⟨Z385,(R Z1393 u123 123),Z2261,Z3551⟩,⟨Z671,(R u127 Z1586 127),(R (R Z2485 u111 111) u128 128),Z3833⟩,⟨(R u114 Z925 114),Z1811,Z2806,Z3990⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4115,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1180,Z2055,Z3317⟩,⟨(R u12 (R u10 Z463 10) 12),(R u21 Z1449 21),(R u101 Z2322 101),Z3614⟩,⟨Z753,(R u92 Z1638 92),(R Z2616 u59 59),Z3898⟩,⟨Z971,Z1851,(R (R u120 Z2907 120) u128 128),Z4024⟩⟩,⟨⟨⟨Z177,Z4139,Z177,Z177⟩,(R u120 Z1224 120),Z2112,Z3388⟩,⟨(R u12 Z521 12),Z1519,Z2362,Z3670⟩,⟨(R u12 Z784 12),Z1723,(R u114 Z2675 114),Z3943⟩,⟨(R u92 Z1020 92),(R u37 (R Z1888 u5 5) 37),(R u121 Z2941 121),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4073,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1081 21),Z1958,(R u127 (R u121 Z3132 121) 127)⟩,⟨Z334,Z1341,(R (R Z2217 u111 111) u123 123),Z3508⟩,⟨(R Z643 u5 5),Z1550,Z2435,Z3764⟩,⟨(R Z826 u76 76),Z1775,(R u101 (R u85 Z2742 85) 101),Z3968⟩⟩,⟨⟨⟨Z88,Z4097,Z88,Z88⟩,(R u21 Z1140 21),Z2029,(R Z3207 u128 128)⟩,⟨Z403,(R u92 Z1425 92),(R Z2272 u76 76),Z3568⟩,⟨(R Z718 u74 74),Z1591,(R Z2511 u50 50),Z3859⟩,⟨(R u114 Z929 114),Z1817,(R u120 Z2839 120),Z3999⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4121,(R u12 Z150 12),(R u12 Z150 12)⟩,Z1194,Z2064,Z3322⟩,⟨(R u12 (R u10 Z473 10) 12),(R u85 Z1484 85),Z2335,Z3632⟩,⟨Z767,(R u92 Z1649 92),Z2639,Z3903⟩,⟨Z982,Z1862,(R (R u120 Z2911 120) u128 128),Z4031⟩⟩,⟨⟨⟨Z186,Z4156,Z186,Z186⟩,Z1235,Z2154,Z3432⟩,⟨Z531,Z1530,Z2368,Z3707⟩,⟨(R u12 Z790 12),Z1749,(R u120 Z2679 120),Z3947⟩,⟨(R u21 Z1044 21),(R u101 Z1895 101),(R (R u121 Z2945 121) u123 123),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4079,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u85 Z1104 85),(R u37 Z1969 37),(R u127 (R u121 Z3144 121) 127)⟩,⟨(R Z349 u69 69),(R (R Z1364 u28 28) u59 59),(R (R Z2222 u111 111) u123 123),Z3515⟩,⟨Z651,Z1558,(R u64 Z2455 64),Z3789⟩,⟨(R u21 (R u1 Z849 1) 21),Z1788,(R u120 (R u114 Z2791 114) 120),Z3972⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4103,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1157 85),(R u120 Z2045 120),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨(R u10 (R u1 Z411 1) 10),(R u92 Z1433 92),Z2276,Z3577⟩,⟨(R Z722 u74 74),(R u127 Z1597 127),(R u114 Z2588 114),Z3866⟩,⟨Z943,Z1837,(R u127 Z2849 127),Z4013⟩⟩,⟨⟨⟨Z157,Z4127,Z157,Z157⟩,(R Z1206 u56 56),(R u57 Z2076 57),Z3328⟩,⟨(R u10 Z484 10),(R u85 Z1493 85),Z2345,Z3652⟩,⟨(R Z774 u111 111),(R u37 (R u1 Z1672 1) 37),(R Z2645 u123 123),Z3907⟩,⟨Z989,Z1869,(R u57 Z2927 57),Z4036⟩⟩,⟨⟨Z284,(R u57 Z1251 57),(R Z2167 u74 74),Z3439⟩,⟨Z554,Z1537,Z2372,Z3718⟩,⟨Z801,Z1753,(R u120 (R u114 Z2686 114) 120),Z3951⟩,⟨(R u21 Z1049 21),(R u37 Z1906 37),(R u121 Z2976 121),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4083,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1109 85),(R u101 Z1985 101),(R u64 Z3162 64)⟩,⟨Z375,(R u92 Z1372 92),Z2254,Z3522⟩,⟨(R Z666 u69 69),(R Z1577 u63 63),Z2476,Z3821⟩,⟨(R Z906 u50 50),Z1799,(R u120 Z2795 120),Z3981⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4108,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1168 85),(R u120 Z2049 120),(R u64 Z3276 64)⟩,⟨(R u65 Z450 65),(R u92 Z1442 92),(R u37 Z2291 37),Z3608⟩,⟨Z744,Z1606,(R u114 Z2592 114),Z3875⟩,⟨Z954,(R Z1843 u44 44),(R u120 Z2889 120),Z4020⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4134,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u120 Z1218 120),(R u121 Z2100 121),Z3341⟩,⟨(R u12 Z517 12),Z1512,Z2356,Z3661⟩,⟨(R u12 Z778 12),(R u101 (R u65 Z1698 65) 101),Z2656,Z3915⟩,⟨(R Z1013 u28 28),(R u37 Z1878 37),(R u121 Z2932 121),Z4040⟩⟩,⟨⟨(R Z296 u69 69),(R u121 Z1271 121),Z2181,Z3470⟩,⟨Z558,Z1541,Z2379,Z3742⟩,⟨Z811,(R u114 Z1757 114),(R u120 Z2690 120),Z3958⟩,⟨(R u85 Z1060 85),Z1931,(R u121 (R u114 Z2980 114) 121),Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4069,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1076,(R u101 Z1937 101),(R u92 Z3098 92)⟩,⟨(R Z326 u5 5),(R (R Z1310 u28 28) u58 58),(R (R Z2195 u44 44) u59 59),Z3496⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z1546,Z2395,Z3758⟩,⟨Z819,Z1771,(R u37 (R u21 Z2719 21) 37),Z3965⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4090,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1130 21),(R Z2009 u111 111),Z3204⟩,⟨Z396,(R u92 Z1421 92),Z2263,Z3559⟩,⟨(R u10 Z677 10),Z1587,(R (R Z2486 u111 111) u128 128),Z3835⟩,⟨Z926,Z1813,(R (R Z2830 u56 56) u63 63),Z3993⟩⟩,⟨⟨⟨Z141,Z4117,Z141,Z141⟩,Z1182,(R u120 Z2056 120),Z3318⟩,⟨(R u12 (R u10 Z470 10) 12),(R u85 Z1475 85),(R Z2325 u111 111),Z3618⟩,⟨Z756,Z1640,(R Z2618 u59 59),Z3900⟩,⟨Z972,Z1853,(R u120 Z2908 120),Z4025⟩⟩,⟨⟨⟨Z179,Z4148,Z179,Z179⟩,(R u120 Z1226 120),Z2117,Z3395⟩,⟨(R u12 Z522 12),Z1521,Z2365,Z3679⟩,⟨Z787,Z1727,(R u114 Z2676 114),Z3944⟩,⟨(R u92 Z1026 92),(R u101 Z1889 101),(R u121 Z2942 121),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4074,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1082 21),(R u37 Z1959 37),(R u121 Z3137 121)⟩,⟨Z335,Z1352,(R (R Z2219 u111 111) u123 123),Z3509⟩,⟨Z645,Z1552,(R u64 Z2438 64),Z3774⟩,⟨(R u21 (R u1 Z836 1) 21),Z1782,(R u101 (R u85 Z2746 85) 101),Z3969⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4098,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1142 21),(R Z2035 u56 56),(R Z3208 u128 128)⟩,⟨Z404,(R u92 Z1427 92),(R Z2273 u76 76),Z3570⟩,⟨(R Z719 u74 74),(R u127 Z1592 127),(R u121 (R u114 Z2516 114) 121),Z3862⟩,⟨(R Z930 u81 81),Z1818,(R u127 (R u120 Z2840 120) 127),Z4003⟩⟩,⟨⟨⟨Z151,Z4122,Z151,Z151⟩,Z1196,(R u57 Z2067 57),Z3323⟩,⟨(R u12 (R u10 Z474 10) 12),(R u85 Z1487 85),Z2340,Z3635⟩,⟨Z771,(R Z1656 u128 128),(R Z2641 u123 123),Z3904⟩,⟨(R Z983 u81 81),Z1865,(R u57 Z2923 57),Z4032⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4157,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u57 Z1239 57),Z2164,Z3433⟩,⟨Z532,Z1532,Z2369,Z3708⟩,⟨(R u12 Z794 12),(R u114 Z1750 114),(R u120 Z2680 120),Z3948⟩,⟨(R u21 Z1045 21),(R u101 Z1898 101),(R u121 Z2973 121),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4080,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1106 85),(R u37 Z1970 37),(R u121 Z3150 121)⟩,⟨Z354,(R (R Z1365 u28 28) u59 59),Z2250,Z3517⟩,⟨Z654,Z1559,(R Z2457 u44 44),Z3791⟩,⟨Z883,Z1796,(R u120 (R u114 Z2792 114) 120),Z3974⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4104,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1159 85),Z2046,(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128)⟩,⟨(R u65 Z443 65),(R u92 Z1435 92),(R u37 Z2278 37),Z3578⟩,⟨(R Z723 u74 74),(R u127 Z1598 127),(R u114 Z2589 114),Z3868⟩,⟨Z944,(R Z1839 u44 44),(R u127 Z2850 127),Z4017⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4128,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u120 Z1215 120),(R u57 Z2080 57),Z3335⟩,⟨Z512,Z1496,Z2346,Z3656⟩,⟨(R Z775 u111 111),(R u37 (R u1 Z1677 1) 37),(R Z2646 u123 123),Z3908⟩,⟨Z993,Z1870,(R u57 Z2928 57),Z4037⟩⟩,⟨⟨Z287,Z1256,(R Z2168 u74 74),Z3445⟩,⟨Z555,Z1538,Z2373,Z3721⟩,⟨Z805,(R u114 Z1754 114),(R u114 Z2687 114),Z3952⟩,⟨(R u21 Z1050 21),(R u37 Z1907 37),(R u121 (R u114 Z2977 114) 121),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4084,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1111 85),(R u101 Z1987 101),(R u64 Z3173 64)⟩,⟨Z376,(R u92 Z1373 92),Z2255,Z3524⟩,⟨(R Z668 u69 69),(R Z1579 u63 63),(R (R Z2482 u111 111) u128 128),Z3823⟩,⟨(R Z908 u50 50),Z1800,(R u114 Z2796 114),Z3983⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4111,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1169 85),(R u120 Z2051 120),(R u64 Z3277 64)⟩,⟨(R Z455 u74 74),(R u92 (R Z1444 u76 76) 92),(R u101 Z2310 101),Z3610⟩,⟨Z745,(R Z1627 u28 28),(R u114 Z2593 114),Z3881⟩,⟨Z956,(R Z1844 u44 44),(R u120 Z2891 120),Z4021⟩⟩,⟨⟨⟨Z164,Z4135,Z164,Z164⟩,(R u120 Z1221 120),(R u121 Z2102 121),Z3351⟩,⟨(R u12 Z518 12),Z1513,Z2358,Z3663⟩,⟨Z781,(R u101 (R u65 Z1703 65) 101),Z2657,Z3916⟩,⟨(R Z1014 u28 28),(R u37 Z1879 37),(R u121 Z2933 121),Z4041⟩⟩,⟨⟨(R Z298 u69 69),(R u121 Z1274 121),Z2188,Z3489⟩,⟨(R Z559 u76 76),Z1542,Z2380,Z3752⟩,⟨Z812,(R u114 Z1758 114),(R u120 Z2691 120),Z3959⟩,⟨(R u85 Z1062 85),(R u101 Z1932 101),(R u121 (R u114 Z2981 114) 121),Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4070,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1077 21),(R u101 Z1938 101),(R (R Z3099 u123 123) u128 128)⟩,⟨Z331,(R u92 Z1325 92),(R Z2196 u59 59),Z3500⟩,⟨Z618,Z1547,Z2400,Z3762⟩,⟨Z823,Z1773,(R u37 (R u21 Z2720 21) 37),Z3966⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4092,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1131 21),Z2011,(R Z3205 u128 128)⟩,⟨Z400,(R u92 Z1422 92),Z2266,Z3563⟩,⟨Z701,(R u127 Z1588 127),(R Z2487 u128 128),Z3854⟩,⟨(R u114 Z927 114),Z1814,(R u127 (R u120 Z2837 120) 127),Z3995⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4118,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1187,(R u120 Z2057 120),Z3319⟩,⟨(R u12 (R u10 Z471 10) 12),(R u85 Z1481 85),Z2329,Z3619⟩,⟨Z762,(R u92 Z1643 92),(R Z2619 u59 59),Z3901⟩,⟨Z979,Z1855,(R (R u120 Z2909 120) u128 128),Z4027⟩⟩,⟨⟨⟨Z180,Z4151,Z180,Z180⟩,(R u120 Z1227 120),(R u10 Z2135 10),Z3399⟩,⟨Z524,Z1527,Z2366,Z3689⟩,⟨(R u12 Z788 12),(R Z1735 u50 50),(R u114 Z2677 114),Z3945⟩,⟨Z1027,(R u101 Z1890 101),(R u121 Z2943 121),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4076,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1083 21),(R u37 Z1960 37),(R u121 Z3138 121)⟩,⟨Z344,Z1358,(R Z2220 u123 123),Z3512⟩,⟨Z647,Z1553,(R u64 Z2445 64),Z3784⟩,⟨(R u21 (R u1 Z842 1) 21),Z1785,Z2753,Z3970⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4099,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1144 21),Z2042,(R Z3210 u128 128)⟩,⟨Z405,(R u92 Z1429 92),(R Z2274 u76 76),Z3572⟩,⟨(R Z720 u74 74),(R u127 Z1595 127),(R u114 Z2583 114),Z3863⟩,⟨Z936,Z1819,(R u127 (R u120 Z2841 120) 127),Z4006⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4124,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1199,(R u57 Z2070 57),Z3325⟩,⟨(R u12 (R u10 Z475 10) 12),(R u85 Z1488 85),Z2341,Z3641⟩,⟨(R Z772 u111 111),Z1659,(R Z2642 u123 123),Z3905⟩,⟨(R Z985 u81 81),Z1867,(R u57 Z2925 57),Z4034⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4158,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u57 Z1242 57),(R Z2165 u74 74),Z3436⟩,⟨Z550,Z1533,Z2370,Z3712⟩,⟨(R u12 Z795 12),Z1751,(R u120 (R u114 Z2684 114) 120),Z3949⟩,⟨(R u21 Z1046 21),(R u101 (R Z1904 u69 69) 101),(R u121 (R u114 Z2974 114) 121),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4081,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u85 Z1107 85),(R u37 Z1971 37),Z3158⟩,⟨Z360,(R (R Z1366 u28 28) u59 59),Z2251,Z3519⟩,⟨Z656,Z1565,Z2472,Z3792⟩,⟨Z894,Z1797,(R u120 Z2793 120),Z3978⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4105,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1166 85),(R u120 Z2047 120),(R (R u127 (R (R Z3262 u111 111) u123 123) 127) u128 128)⟩,⟨(R u65 Z446 65),(R u92 Z1438 92),(R u37 Z2285 37),Z3579⟩,⟨Z724,(R u127 Z1599 127),(R u114 Z2590 114),Z3873⟩,⟨Z945,(R Z1840 u44 44),(R u127 Z2852 127),Z4018⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4130,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1216,(R u121 Z2093 121),Z3337⟩,⟨(R u12 Z515 12),Z1500,Z2348,Z3658⟩,⟨(R Z776 u111 111),(R u37 (R u1 Z1678 1) 37),Z2647,Z3909⟩,⟨(R Z1010 u28 28),(R u37 Z1873 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4038⟩⟩,⟨⟨Z288,(R u121 Z1265 121),(R Z2169 u74 74),Z3465⟩,⟨Z556,Z1539,Z2374,Z3722⟩,⟨Z806,(R u114 Z1755 114),(R u114 Z2688 114),Z3954⟩,⟨(R u21 Z1057 21),(R u37 Z1911 37),(R u121 Z2978 121),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4085,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1112 85),(R u101 Z1996 101),(R u64 Z3174 64)⟩,⟨Z378,(R u92 Z1375 92),Z2257,Z3545⟩,⟨(R Z669 u69 69),Z1582,(R Z2483 u111 111),Z3825⟩,⟨(R u114 Z922 114),Z1801,(R u114 Z2797 114),Z3985⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4112,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1170 85),(R u120 Z2053 120),(R u64 Z3280 64)⟩,⟨(R u12 (R u10 Z460 10) 12),(R u92 (R Z1445 u76 76) 92),(R u101 Z2311 101),Z3611⟩,⟨Z747,(R u92 Z1633 92),Z2594,Z3896⟩,⟨Z962,Z1845,(R u120 Z2895 120),Z4022⟩⟩,⟨⟨⟨Z173,Z4136,Z173,Z173⟩,Z1222,(R u121 Z2106 121),Z3384⟩,⟨(R u12 Z519 12),Z1515,Z2359,Z3665⟩,⟨(R u12 Z782 12),(R u101 (R u65 Z1704 65) 101),Z2667,Z3940⟩,⟨(R Z1015 u28 28),(R u37 Z1882 37),(R u121 Z2939 121),Z4043⟩⟩,⟨⟨Z300,(R u121 Z1280 121),(R (R Z2191 u44 44) u59 59),Z3491⟩,⟨(R Z562 u76 76),Z1543,Z2383,Z3754⟩,⟨Z813,Z1760,(R u120 Z2692 120),Z3961⟩,⟨(R u85 Z1064 85),(R u101 Z1933 101),(R u121 Z2982 121),Z4066⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
