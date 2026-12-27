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
private def s2581226 : Store4 := (node (node (node (node (node (lf 57349) (lf 11879702673) (lf 139103322218701) (lf 9664380944)) (node (lf 82209907429028706310520840) (lf 1564735) (lf 15906480301) (lf 12080144436)) (node (lf 981886983818403986) (lf 12101532526851584983048) (lf 3473689) (lf 835670)) (node (lf 56628540203047) (lf 14027432137) (lf 3342667) (lf 56628540203047))) (node (node (lf 4630814725) (lf 1387137825643986964) (lf 52232641437727) (lf 116558702215196)) (node (lf 5704491029) (lf 4362592289) (lf 130857454665904) (lf 15033172022)) (node (lf 52231030431767) (lf 1695949) (lf 3162407) (lf 16913358972)) (node (lf 8560081976655523119240) (lf 1531270608053633044) (lf 3539287) (lf 8560081976655523119240))) (node (node (lf 13355786375) (lf 4228341787) (lf 15839592644) (lf 123155906297886)) (node (lf 3691241495) (lf 1630403) (lf 8389369917) (lf 138551351017536)) (node (lf 4362346513) (lf 14832771277) (lf 3424565) (lf 4362346513)) (node (lf 3020201997) (lf 15034163412) (lf 3506535) (lf 3020201997))) (node (node (lf 756683911430455428) (lf 106115557187741) (lf 1908937) (lf 98967321215016)) (node (lf 17044376608787) (lf 47834058006599) (lf 3227907) (lf 16913031292)) (node (lf 811043) (lf 14027448519) (lf 3506497) (lf 811043)) (node (lf 12819243183) (lf 68725987057749) (lf 3342715) (lf 12819243183)))) (node (node (node (lf 1597573) (lf 11879686289) (lf 121510330736797) (lf 15771762704)) (node (lf 7674638256168252850316) (lf 34638576148511) (lf 1958063) (lf 12080300084)) (node (lf 85835946946058649289785356) (lf 128106595147913) (lf 3293467) (lf 15033221216)) (node (lf 88859811120685952352403462) (lf 123709085524113) (lf 3211601) (lf 88859811120685952352403462))) (node (node (lf 13221568645) (lf 103366241058964) (lf 53332690051105) (lf 10469859356)) (node (lf 46732801187861) (lf 12953575613) (lf 811091) (lf 983094)) (node (lf 855771900802187414) (lf 1925327) (lf 3522857) (lf 855771900802187414)) (node (lf 876589) (lf 120960776315076) (lf 3342685) (lf 876589))) (node (node (lf 2751537159) (lf 104466222637210) (lf 15839297700) (lf 138549069316126)) (node (lf 5838921751) (lf 46734412128261) (lf 16980476092) (lf 14228676692)) (node (lf 106113677910173) (lf 15906611405) (lf 3408183) (lf 106113677910173)) (node (lf 15906250925) (lf 6376104027) (lf 3482023) (lf 15906250925))) (node (node (lf 918828891648401540) (lf 139100906021021) (lf 893035) (lf 13087604776)) (node (lf 10404369013426501148690) (lf 56630687883271) (lf 3326211) (lf 13422608456)) (node (lf 10773096719422698307588) (lf 16040714383) (lf 3227973) (lf 10773096719422698307588)) (node (lf 16040583343) (lf 51132995575837) (lf 3383707) (lf 16040583343)))) (node (node (node (lf 106662426886276) (lf 3691421747) (lf 8265136760400524181660) (lf 10469269532)) (node (lf 10403094675) (lf 12953575611) (lf 16040960177) (lf 12080578612)) (node (lf 121508719730843) (lf 8560226109437932765320) (lf 3490079) (lf 138553498501216)) (node (lf 10920940892388331929636) (lf 6107603027) (lf 3424597) (lf 10920940892388331929636))) (node (node (lf 13221666949) (lf 1396149973036613654) (lf 123709823844560) (lf 98966650126366)) (node (lf 117108525670533) (lf 12953460897) (lf 25233924200) (lf 109964048269376)) (node (lf 35736342749213) (lf 1679437) (lf 3309867) (lf 35736342749213)) (node (lf 10994736881380318609442) (lf 990910679573102740) (lf 3342687) (lf 10994736881380318609442))) (node (node (lf 2751602697) (lf 35738221977629) (lf 13208364209916567371846) (lf 12885426211)) (node (lf 2214780949) (lf 13758963909) (lf 8389599329) (lf 15033983072)) (node (lf 123708011454623) (lf 5436465223) (lf 3326269) (lf 123708011454623)) (node (lf 12684992653) (lf 6376087579) (lf 3375481) (lf 12684992653))) (node (node (lf 9961593105864873598982) (lf 106115557073053) (lf 1941739) (lf 123156577386536)) (node (lf 120407060603027) (lf 109964519030918) (lf 3383707) (lf 138551887888456)) (node (lf 11342749829) (lf 12396644407632502292496) (lf 3342663) (lf 11342749829)) (node (lf 35737416605737) (lf 139103322218715) (lf 86871082516496) (lf 35737416605737)))) (node (node (node (lf 2483134469) (lf 92484965266054652776169490) (lf 53332690034775) (lf 105563585773596)) (node (lf 5704425491) (lf 12819226783) (lf 130857723298000) (lf 1597494)) (node (lf 8117414157133615890572) (lf 745549) (lf 3227941) (lf 16912449638)) (node (lf 97318121824421) (lf 1744981) (lf 3359063) (lf 97318121824421))) (node (node (lf 4764803079) (lf 1474728) (lf 123709555343520) (lf 13087522846)) (node (lf 1237015) (lf 581699) (lf 2072701) (lf 12885737536)) (node (lf 6509830175) (lf 6241755205) (lf 3277107) (lf 6509830175)) (node (lf 1417261) (lf 1540282755446358038) (lf 3539297) (lf 1417261))) (node (node (lf 110510650499207) (lf 68723570810909) (lf 66527500755017) (lf 15033172003)) (node (lf 153933104447496) (lf 14295867589) (lf 211114555015232) (lf 1925187)) (node (lf 123708011454609) (lf 7449731143) (lf 3309887) (lf 123708011454609)) (node (lf 3288719399) (lf 53332555817045) (lf 3506553) (lf 3288719399))) (node (node (lf 927837190414786694) (lf 139100905971885) (lf 1941709) (lf 11275272232)) (node (lf 120409073868947) (lf 40136939708425) (lf 3358995) (lf 15772319828)) (node (lf 1368103) (lf 15101206735) (lf 3195211) (lf 1368103)) (node (lf 11215908654132681342992) (lf 139103053766813) (lf 9664225296) (lf 11215908654132681342992))))) (node (node (node (node (lf 286727) (lf 11879686313) (lf 123709890863261) (lf 123154966773776)) (node (lf 82209907429036952849055752) (lf 35738356244535) (lf 1957999) (lf 13087703092)) (node (lf 981886983952621714) (lf 12101532530700077023240) (lf 3490073) (lf 1925206)) (node (lf 56628540137479) (lf 15101206733) (lf 3457357) (lf 56628540137479))) (node (node (lf 9463472261) (lf 1387141674136010772) (lf 12913153249393756454942) (lf 10469687324)) (node (lf 3556941829) (lf 35738221944865) (lf 129757943038128) (lf 835638)) (node (lf 86440483642843358226989070) (lf 1794253) (lf 3211559) (lf 16912449656)) (node (lf 385069) (lf 12544200348022960848916) (lf 3178845) (lf 385069))) (node (node (lf 13355835527) (lf 12819341499) (lf 15839592612) (lf 10604036126)) (node (lf 5838725143) (lf 1613893) (lf 14020088513050138345532) (lf 13422362691)) (node (lf 6509830161) (lf 14832738501) (lf 3506485) (lf 6509830161)) (node (lf 7315234853) (lf 14564360392) (lf 3539303) (lf 7315234853))) (node (node (lf 1155085) (lf 139101174472891) (lf 1908905) (lf 11274731560)) (node (lf 32437673631771) (lf 56630687899719) (lf 3252619) (lf 116561655005256)) (node (lf 1351717) (lf 16040730831) (lf 3522881) (lf 1351717)) (node (lf 16040468655) (lf 53332555767837) (lf 3391869) (lf 16040468655)))) (node (node (node (lf 1204359) (lf 12953460905) (lf 139103053717661) (lf 9664659472)) (node (lf 7674638256168252850312) (lf 34638307647519) (lf 16040714415) (lf 123157382692916)) (node (lf 85837127663781805736280084) (lf 119311039013061) (lf 3326235) (lf 15033262176)) (node (lf 11678310534) (lf 14027399313) (lf 3260753) (lf 11678310534))) (node (node (lf 11074117765) (lf 1396149973036711974) (lf 6510338081) (lf 10469965852)) (node (lf 46732801122309) (lf 12953575601) (lf 811059) (lf 16912449590)) (node (lf 855771900802154638) (lf 1794243) (lf 3162411) (lf 855771900802154638)) (node (lf 385059) (lf 120960776315028) (lf 3211615) (lf 385059))) (node (node (lf 4899020807) (lf 1548349) (lf 57731273482311) (lf 11274616867)) (node (lf 47832446984211) (lf 11953832472922519257092) (lf 16980345020) (lf 704579)) (node (lf 123705863954589) (lf 14832738445) (lf 3506487) (lf 123705863954589)) (node (lf 12684992677) (lf 8255152219) (lf 3359091) (lf 12684992677))) (node (node (lf 918828892453707908) (lf 106115557138605) (lf 909419) (lf 109962437656616)) (node (lf 87421711769747) (lf 98530627489893313900199942) (lf 3350935) (lf 13422649416)) (node (lf 10773132750418740527108) (lf 1071971074416623758) (lf 3342661) (lf 10773132750418740527108)) (node (lf 16040452239) (lf 68725718556701) (lf 3178881) (lf 16040452239)))) (node (node (node (lf 872488965) (lf 3959857203) (lf 9298167940976811344028) (lf 92369446043676)) (node (lf 1220629) (lf 12953575599) (lf 16040730801) (lf 138550545711156)) (node (lf 103914386137229) (lf 8560262138234951729288) (lf 3211553) (lf 876646)) (node (lf 10920940888539839889416) (lf 5704933395) (lf 3473749) (lf 10920940888539839889416))) (node (node (lf 13221798021) (lf 11437260579116744491030) (lf 1013430876934635680) (lf 10603642910)) (node (lf 117110136348821) (lf 869299194305052832) (lf 8389615707) (lf 116561118134336)) (node (lf 53328528793629) (lf 5436448837) (lf 3326251) (lf 53328528793629)) (node (lf 1433773) (lf 52232641470535) (lf 3375457) (lf 1433773))) (node (node (lf 4899086345) (lf 68723839311925) (lf 13208364209916567371814) (lf 13422362659)) (node (lf 1543675913) (lf 14295834821) (lf 8389599297) (lf 835651)) (node (lf 106113677893777) (lf 6376005711) (lf 3162431) (lf 106113677893777)) (node (lf 15906349229) (lf 14832853147) (lf 3408249) (lf 15906349229))) (node (node (lf 87420906365063) (lf 139101174472877) (lf 1958123) (lf 11275124776)) (node (lf 120409073885339) (lf 113263053914246) (lf 3211535) (lf 14227783764)) (node (lf 12148121765) (lf 12396644407632502259728) (lf 3457353) (lf 12148121765)) (node (lf 26941055115281) (lf 123709890977949) (lf 92368640737296) (lf 26941055115281)))) (node (node (node (lf 4630618117) (lf 1482805) (lf 53332690001999) (lf 10469531676)) (node (lf 46732801122323) (lf 1581121) (lf 130857723297968) (lf 13422362678)) (node (lf 1302559) (lf 745551) (lf 3260709) (lf 983147)) (node (lf 11342766245) (lf 51132995510293) (lf 3408215) (lf 11342766245))) (node (node (lf 4764852231) (lf 1573032) (lf 1013430876934635680) (lf 109961766567966)) (node (lf 2080563219) (lf 680003) (lf 8389615709) (lf 12885778496)) (node (lf 2214830097) (lf 5167947789) (lf 3309875) (lf 2214830097)) (node (lf 3288703013) (lf 1540278906820018198) (lf 3342691) (lf 3288703013))) (node (node (lf 110512261111943) (lf 95507501207548606221221916) (lf 66527500754985) (lf 835619)) (node (lf 153933775552520) (lf 14295801989) (lf 3162371) (lf 983107)) (node (lf 303139) (lf 5302181903) (lf 3326271) (lf 303139)) (node (lf 4228243495) (lf 68725718605909) (lf 3539321) (lf 4228243495))) (node (node (lf 927837191354310790) (lf 139100905971869) (lf 1941677) (lf 138549740404776)) (node (lf 837756402579759250) (lf 44535120437257) (lf 3490067) (lf 14228062292)) (node (lf 30239724216359) (lf 123709085573265) (lf 3244363) (lf 30239724216359)) (node (lf 11879702697) (lf 123709890928845) (lf 13087408144) (lf 11879702697))))) (node (node (node (node (lf 9518817198302440767492) (lf 106114751766673) (lf 139103322218653) (lf 9664512016)) (node (lf 6493974569610265067656) (lf 35738356211759) (lf 1648378493627121710) (lf 109963242962996)) (node (lf 1286173) (lf 12101532530700077006856) (lf 3522841) (lf 983126)) (node (lf 88859811084653856798556166) (lf 123709085556881) (lf 3539277) (lf 88859811084653856798556166))) (node (node (lf 10000343173) (lf 12685058213) (lf 1843297) (lf 123155772080156)) (node (lf 5704425477) (lf 4362477601) (lf 1007699) (lf 876598)) (node (lf 86441664369572614550798358) (lf 1925325) (lf 3309863) (lf 86441664369572614550798358)) (node (lf 368675) (lf 1531274456545656852) (lf 3244381) (lf 368675))) (node (node (lf 1122313) (lf 12685107355) (lf 129757942939812) (lf 15771877406)) (node (lf 3691175943) (lf 46734412161093) (lf 139104127525053) (lf 13423370312)) (node (lf 6510092321) (lf 15906480325) (lf 3522869) (lf 6510092321)) (node (lf 11879686309) (lf 15034163400) (lf 3285391) (lf 11879686309))) (node (node (lf 95118293082253) (lf 103916399665309) (lf 15638012073) (lf 105564391079976)) (node (lf 50029859676187) (lf 47833655336967) (lf 3260675) (lf 13422477384)) (node (lf 29140078370853) (lf 16040714439) (lf 3547567) (lf 29140078370853)) (node (lf 12819226791) (lf 68725987057693) (lf 3416479) (lf 12819226791)))) (node (node (node (lf 1597575) (lf 11879653521) (lf 139103053652125) (lf 138548129792016)) (node (lf 7674638256168252833928) (lf 11732417495893935505438) (lf 16040714415) (lf 12080431156)) (node (lf 85837127663780156267462668) (lf 114912455598217) (lf 3391773) (lf 15772418144)) (node (lf 1384489) (lf 15101206673) (lf 3375445) (lf 1384489))) (node (node (lf 13221601413) (lf 1396149973036711958) (lf 12986944728738600452128) (lf 138548935098396)) (node (lf 117108525670547) (lf 12953575585) (lf 679987) (lf 12885450816)) (node (lf 1318945) (lf 1925339) (lf 3244331) (lf 1318945)) (node (lf 876591) (lf 118761551593620) (lf 3277151) (lf 876591))) (node (node (lf 2751537157) (lf 68723570860085) (lf 57731273252903) (lf 12080021539)) (node (lf 47832447049751) (lf 11953868503918561476612) (lf 139104060407996) (lf 1597526)) (node (lf 106113677910161) (lf 15906480269) (lf 3522871) (lf 106113677910161)) (node (lf 11611185293) (lf 6376087635) (lf 3391859) (lf 11611185293))) (node (node (lf 25840603766799) (lf 106115557138589) (lf 876643) (lf 116559507521576)) (node (lf 102815008792731) (lf 98531217785703672605851654) (lf 3416479) (lf 15772221512)) (node (lf 11611218085) (lf 1712209) (lf 3211591) (lf 11611218085)) (node (lf 1450033) (lf 105181121531399715726917660) (lf 3211649) (lf 1450033)))) (node (node (node (lf 1409359877) (lf 3959873587) (lf 9298167940976811278492) (lf 98966515908636)) (node (lf 1946329107) (lf 12953575583) (lf 15906709713) (lf 12885426230)) (node (lf 8117414157133615939732) (lf 8560262142083443753096) (lf 3326241) (lf 1925222)) (node (lf 10920940892388331929608) (lf 6107619411) (lf 3490133) (lf 10920940892388331929608))) (node (node (lf 1105927) (lf 12953493673) (lf 123709823844512) (lf 105563719991326)) (node (lf 117110136283269) (lf 1597507) (lf 8389615675) (lf 12885606464)) (node (lf 2214846481) (lf 6241787981) (lf 3522863) (lf 2214846481)) (node (lf 1925293) (lf 52232641372183) (lf 3490145) (lf 1925293))) (node (node (lf 40134926016521) (lf 33538661785629) (lf 13208337187768711561254) (lf 14227767331)) (node (lf 1261025489326342152) (lf 117111478853765) (lf 8389402689) (lf 1597542)) (node (lf 123705863938193) (lf 7449747535) (lf 3211583) (lf 123705863938193)) (node (lf 15906218125) (lf 14765744282) (lf 3449251) (lf 15906218125))) (node (node (lf 96217938927759) (lf 139101174472861) (lf 1941613) (lf 11275165736)) (node (lf 102815008776339) (lf 1646665) (lf 3293455) (lf 123159530176596)) (node (lf 12148056197) (lf 123709085573321) (lf 3490121) (lf 12148056197)) (node (lf 35737416605713) (lf 139103053766869) (lf 9664118800) (lf 35737416605713)))) (node (node (node (lf 2483200005) (lf 1387141674136125476) (lf 53332690001951) (lf 13087506460)) (node (lf 1946329093) (lf 35738356260897) (lf 1071986469257216176) (lf 14227767350)) (node (lf 52231030448159) (lf 876635) (lf 3309861) (lf 1925240)) (node (lf 97318121808009) (lf 1531274456545771588) (lf 3473751) (lf 97318121808009))) (node (node (lf 4764917767) (lf 12886376616) (lf 13060772241828601151522) (lf 116558836432926)) (node (lf 3691175955) (lf 811075) (lf 8389615677) (lf 15772155968)) (node (lf 4362346525) (lf 100344827939109294114897932) (lf 3375413) (lf 4362346525)) (node (lf 4094042157) (lf 1540282755446259734) (lf 3359079) (lf 4094042157))) (node (node (lf 110510650499205) (lf 95509714830349899919622172) (lf 57731273269289) (lf 983075)) (node (lf 153933775536136) (lf 7822338331541218279556) (lf 3187075) (lf 1597560)) (node (lf 319523) (lf 7449862223) (lf 3350935) (lf 319523)) (node (lf 7449600047) (lf 51133398294557) (lf 3187075) (lf 7449600047))) (node (node (lf 9346855575561) (lf 139100905906333) (lf 16980484301) (lf 12080037940)) (node (lf 981871590655615122) (lf 12101532530700077023300) (lf 3375385) (lf 138552693194836)) (node (lf 30239321546759) (lf 14027448465) (lf 3260747) (lf 30239321546759)) (node (lf 106114751783057) (lf 139103322218709) (lf 109960827043856) (lf 106114751783057))))) (node (node (node (node (lf 1106053) (lf 12953460909) (lf 139103053717709) (lf 9664552976)) (node (lf 7674638247921714299016) (lf 35738356211743) (lf 1958095) (lf 116560312827956)) (node (lf 51131384569883) (lf 114912455614601) (lf 3195163) (lf 16912449622)) (node (lf 88859811120682653817520134) (lf 15101206729) (lf 3178833) (lf 88859811120682653817520134))) (node (node (lf 11074084997) (lf 12148056213) (lf 6510338141) (lf 10469818396)) (node (lf 5704687637) (lf 11806208975238779502624) (lf 1007667) (lf 1925174)) (node (lf 86441664369572614550765582) (lf 1794255) (lf 3457321) (lf 86441664369572614550765582)) (node (lf 483373) (lf 121510599237829) (lf 3277149) (lf 483373))) (node (node (lf 1140924423) (lf 12819325083) (lf 15570862244) (lf 10604183582)) (node (lf 5838659591) (lf 46734143692805) (lf 16980476124) (lf 14227767363)) (node (lf 87046201075363972919820304) (lf 13758931085) (lf 3359031) (lf 87046201075363972919820304)) (node (lf 12685025453) (lf 1794139) (lf 3342703) (lf 12685025453))) (node (node (lf 95118293049477) (lf 139100906021045) (lf 15638012073) (lf 11274838056)) (node (lf 10404369013426501156891) (lf 56630687948871) (lf 3293443) (lf 123158724870216)) (node (lf 29139809902597) (lf 13893165199) (lf 3178821) (lf 29139809902597)) (node (lf 12819226767) (lf 68725718556749) (lf 3441021) (lf 12819226767)))) (node (node (node (lf 1597587) (lf 12953460881) (lf 9298167940976811344076) (lf 86871887822876)) (node (lf 82814444134824463330082835) (lf 11732412989545260630046) (lf 16040960209) (lf 12080472116)) (node (lf 85837127663781805736230924) (lf 8560262142083443769540) (lf 3522845) (lf 15033368672)) (node (lf 57727112241161) (lf 5839167571) (lf 3391829) (lf 57727112241161))) (node (node (lf 11074183301) (lf 1396146124410372118) (lf 123709890896033) (lf 92369580261406)) (node (lf 117110136283283) (lf 12953559217) (lf 1666398938913718322) (lf 13087801408)) (node (lf 2214846493) (lf 1053962173398220994) (lf 3260715) (lf 2214846493)) (node (lf 876603) (lf 120960574849172) (lf 3318163) (lf 876603))) (node (node (lf 4899020805) (lf 35738221977645) (lf 56631493189671) (lf 442403)) (node (lf 47832446984199) (lf 117111747322053) (lf 1949886) (lf 15033172035)) (node (lf 123705863954577) (lf 8707854109071898083468) (lf 3309885) (lf 123705863954577)) (node (lf 15906218149) (lf 8255168603) (lf 3252619) (lf 15906218149))) (node (node (lf 9961593105863934074886) (lf 139101174472885) (lf 1007723) (lf 11274993704)) (node (lf 120407194837147) (lf 113812943986823) (lf 3547567) (lf 13422755912)) (node (lf 12148088997) (lf 53331750412361) (lf 3293511) (lf 12148088997)) (node (lf 35737416622121) (lf 123709890978005) (lf 3342721) (lf 35737416622121)))) (node (node (node (lf 4630585349) (lf 3691405331) (lf 9298167940976408625308) (lf 10469425180)) (node (lf 3556941843) (lf 12819325087) (lf 15906709681) (lf 548918)) (node (lf 8117414157133615939724) (lf 647245) (lf 3195173) (lf 983142)) (node (lf 10920940892388331913224) (lf 5839151123) (lf 3539285) (lf 10920940892388331913224))) (node (node (lf 2617319431) (lf 12886376616) (lf 123709823778976) (lf 10603749406)) (node (lf 810733704834072708) (lf 565315) (lf 13946297033705294348346) (lf 123158187999296)) (node (lf 4362346527) (lf 5436448781) (lf 3326257) (lf 4362346527)) (node (lf 128655344124076) (lf 1540282755446358086) (lf 3514795) (lf 128655344124076))) (node (node (lf 4899282953) (lf 68723570810925) (lf 1908841) (lf 704547)) (node (lf 153933775552532) (lf 13490495621) (lf 8120967233) (lf 876611)) (node (lf 123708011454621) (lf 6375989319) (lf 3277119) (lf 123708011454621)) (node (lf 1433647) (lf 1810525) (lf 3473785) (lf 1433647))) (node (node (lf 783713206245908614) (lf 103915996946589) (lf 2072813) (lf 15771959336)) (node (lf 120409073901723) (lf 44535120453701) (lf 3522833) (lf 14227914836)) (node (lf 810742502202318980) (lf 14027448521) (lf 3162443) (lf 810742502202318980)) (node (lf 35737416572945) (lf 121510733455517) (lf 105562780467216) (lf 35737416572945)))) (node (node (node (lf 4630683653) (lf 1387141674136125460) (lf 52232909938719) (lf 109961632350236)) (node (lf 3557007381) (lf 4362592317) (lf 130857723101360) (lf 704566)) (node (lf 52231030431771) (lf 12175328519692063703106) (lf 3326245) (lf 16912449643)) (node (lf 11342749833) (lf 1531274456545771540) (lf 3490135) (lf 11342749833))) (node (node (lf 4765048839) (lf 4228358203) (lf 15906414757) (lf 10603905054)) (node (lf 5838659603) (lf 1614019) (lf 8389500989) (lf 12885884992)) (node (lf 6509830173) (lf 14027432133) (lf 3391797) (lf 6509830173)) (node (lf 4094009381) (lf 123709622493385) (lf 3457383) (lf 4094009381))) (node (node (lf 110512261177481) (lf 106115557187765) (lf 66527500509225) (lf 16912449571)) (node (lf 1269787) (lf 1630279) (lf 3195139) (lf 16912449603)) (node (lf 417827) (lf 6375989263) (lf 3375425) (lf 417827)) (node (lf 91277957943850287122137102) (lf 53332555767885) (lf 3219847) (lf 91277957943850287122137102))) (node (node (lf 82209907356971112272592904) (lf 7084401006900703232156) (lf 16980484269) (lf 105565196386356)) (node (lf 981886983952629915) (lf 12101424440460528091144) (lf 3408153) (lf 15033172054)) (node (lf 56628540153895) (lf 123709085556937) (lf 3293515) (lf 56628540153895)) (node (lf 12953460911) (lf 123709890928797) (lf 116557896908816) (lf 12953460911))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18aa25bc46f096d 0xe3c1dc47258816 0xa4414981b68e4f 0x13c42cc83bc8e53) (w 0x1cae20e80db09fa 0x87a396c34700d1 0x1662397c211014e 0x12ac11747318bd2)) (q (w 0x17a42a3473388aa 0x8b439bc4fd0e6b 0x1ce6053821101ae 0x1e22f1c5e50bc5) (w 0x32406b407983d6 0x1cf60b782288e77 0x13f239fc477098d 0x1d0e1dc87418e62))) (q (q (w 0x8b23a2c4ad0771 0x1d2606687478422 0xeea3a5c38f073d 0xb541d6474d819a) (w 0x27c10f42d5816a 0x1d4625682510e9f 0x1bf23a9c4770d25 0x1794286475588ee)) (q (w 0x16642f4858c8a1b 0x191c0a886be8b33 0xe1c21847578e1e 0x1d6e13784ca8eb3) (w 0x12ba3aec5990741 0x15022e5c4f10b96 0x17242ce45418baa 0x1cd429e45bf8b7e)))) (q (q (q (w 0x1d862f2858e8ebf 0x1d8e33284650d61 0x16422dac5b70b69 0x177c28345918baa) (w 0x175610882208a0f 0xc7c29885af0afd 0x122424d47658362 0x14ca3b4c4770ecf)) (q (w 0x174a299c1b109d6 0x4aa3b5c53f0bca 0x9ec265412b852a 0x1dbe20583aa8edb) (w 0x423b8c5e50a7d 0x16dc2a146dd8dba 0x8843bac5950ee7 0x16dc2ca47778742))) (q (q (w 0x1de63b085d28b2b 0xe822dec5e90b79 0x14c40d8477b895a 0x1df61e984348a63) (w 0xf523b6c4050ed9 0x544095477f81e2 0x8b427685488257 0x1e062ea82110a7e)) (q (w 0x179a31cc6390021 0xb4c1d645418a82 0x1e1616984468f07 0x14b43c3c5cf09c1) (w 0x9e40db4789800a 0x1e1c2bd478b84ce 0x8723c3c31f000a 0x9f40db478d8422))))) (q (q (q (q (w 0x13ac274427d84d2 0x13ae2db859e89d3 0x159c165478f8a96 0xc7c2bb856789ba) (w 0x1e4e12582b28f23 0x72625081c90931 0xef43cac78f045d 0x1caa3cbc0c90422)) (q (w 0x16dc2ba472b8186 0x141627785048aeb 0x179a3ccc0a10c29 0x138400245918b22) (w 0x14406d44e189c6 0x14a6277852889c7 0x45a2a6c4ef0a99 0x29c2ea411781da))) (q (q (w 0x13be27785448bcf 0x6c22a2c7890361 0x15c180452d8a5a 0x1e6e09680dc8f13) (w 0x6da2bdc57b063d 0x9940db425f84be 0x1af430c827784ee 0x1e7e07783d48f3b)) (q (w 0x14fe29f85e509fd 0x15ca3d0c0a70441 0x29c3cc45738b92 0x1e8e3b084fe8f33) (w 0x1e9e06e87a58742 0x137626e84db0009 0x13b6276858f073d 0x136a293c5c90a4d)))) (q (q (q (w 0xeea26dc0050ace 0x3242b3c73b0e82 0x1e541dd458f871e 0xe7c3d180d68f2b) (w 0x56c0af87a08f53 0x1eae02886008f43 0x35a395c1390e55 0xa1c11847ad8126)) (q (w 0x1ec606186328f5f 0x8ba3d9c53f0441 0xb0c17f47b58422 0x151c11747b7875e) (w 0x1dcc10f44f189e2 0xb6c1d745478a06 0x1dce169831485b7 0x18623dcc2d30751))) (q (q (w 0x1e3c1dd47bb84b2 0x97a119c2330f1f 0x1d7c10f425f84d6 0xeec254845084d7) (w 0x1ef61f5874a8ebf 0xfac1cf47bf8142 0x1f0e16986ee8f83 0x1f163938599073d)) (q (w 0x9c61308271036d 0xb8c3a585990775 0x170422a47c7871e 0x8cc2cf84ab0b6e) (w 0x164426142338776 0xe0c201843a8b23 0xe8e3ba83a28b3f 0xef43e4c7310ba1)))))) (q (q (q (q (q (w 0xe1c23084a08f97 0x1f3e07682488f9b 0xe7a3e8c249036d 0x116c37447798ef2) (w 0x11dc26447d388be 0x1f5e1a6806a8fab 0x1c5a274c4e90009 0x15942b147d982fe)) (q (w 0x9cc13181b68ac7 0x1f0605487c08fb7 0x1aaa3e2c38f0f89 0x1e23eec649019a) (w 0xb4396407986d2 0xbce16082f28e5b 0xbc216ec2bf05b9 0x5740c342f18582))) (q (q (w 0x6260ae8188830f 0x8620c2c15d0309 0xadc166421982be 0xb2e15b82ca859b) (w 0xbb2175c2b905d5 0x11ac24242ed8572 0x10f6236843c890b 0x5aa0b4c15b02d1)) (q (w 0x3343d7416b82b6 0x139e27380048f5f 0x1226fc4df0009 0x13e4047400589ca) (w 0x23e27d808e89cb 0x6c227cc52b0361 0x14d40ef41b18a5e 0x13ee29c821883bf)))) (q (q (q (w 0xc7a10cc53b0431 0x15e418f452b8aee 0x14d62be831e8a5f 0xc7a29cc57f063d) (w 0x160c19e431f8b02 0xcf62c2833c8a77 0x12ba21ec5bb0879 0x178425b44af8b9a)) (q (w 0x13962f484e4896f 0x14ea257c5e5095d 0x16dc281453b8b92 0x14462db85108a07) (w 0x143a047c5b7011d 0x159427b450f8aca 0x77e2b281de89ef 0x14822a9c5dd0aa5))) (q (q (w 0x177427c45218bba 0x14ae2ee852a89f3 0x137a28bc5df0a2d 0x177c29744df8bbe) (w 0x14662e785188a5f 0x146a2b2c5cf0ad1 0x17142c5451b8b8a 0x162e280048ad3)) (q (w 0x14d20d8c5c50361 0x16bc27a45358b8a 0x14262d7850889eb 0x139a2b7c5af0add) (w 0x16bc29c44e78b5e 0x156e2ae855a8a73 0x142a28fc55d0a3d 0x15742a8450b8aba))))) (q (q (q (q (w 0x14562ae85148aa3 0x4229bc55d0a6d 0xad400842bf857e 0xb061608010856b) (w 0x42195c32b0021 0x1b14008455d8cd2 0x15e636480108aef 0x422bec6af0021)) (q (w 0x1b34008457f8dc2 0x160e34c80108b03 0x422c2c6d50021 0x1a0c008458b8da2) (w 0x16de2fd80108b5f 0xcba008c61d0021 0x24197400f801e 0x36006832e8013))) (q (q (w 0xeaa197c1610879 0x94c316443d87fa 0x11843b945bb84a2 0x3c36e45c5870e) (w 0x172638e8009001a 0x173614380cd0459 0x12622e7c54d0459 0x132a2eec4790706)) (q (w 0x1dac10f45df83a6 0x1a14171868c8bc3 0xe5c17284e08bcb 0x14e22f4c3b9077a) (w 0x10c229cc421083e 0xe443c345fb86f2 0x1e8c1d243938726 0x1d843bd821e874b)))) (q (q (q (w 0x7f40db461d8ee2 0x2f42704205840a 0x1a0e0bf84528cd3 0x6422a2c2150a89) (w 0xe7a34cc15d02b6 0x85c11646af8142 0x18ca05ec0bd0d8b 0x2ec06b46c9852a)) (q (w 0x12b411640bb8132 0xd1e1a3806a8d9b 0x1152368c0c101b5 0x2d415a46d582fe) (w 0xfd42e440b5815e 0xd2626484cb0692 0x15f2370c09509cd 0x1dae004800d001e))) (q (q (w 0xaca3b9c17d045d 0x314334477b852a 0x19a602b80da818b 0x1f7e0a981490be1) (w 0x155a3f0c0c10459 0x6c611f828d0362 0x14722abc2810565 0xe723f1c16b09ce)) (q (w 0x13223f2c2bb056e 0x5243bd47e788fe 0x161e29585868fd3 0x11523f5c1630451) (w 0x56c0c947ed8956 0x5343bd47ef82ba 0x13405280dc8ef7 0x9bc136862c8fe3))))))) (q (q (q (q (q (q (w 0x1fd628285da8fe7 0x64a3fbc4b101b6 0x3c2c147f980ae 0x1ff613782288ff7) (w 0x17623ffc0570605 0x1af43b548018aea 0x135c26886c08ed7 0x201610785f49007)) (q (w 0xeb213cc2790fcd 0x7c42984807857e 0x342c041ef83de 0x7c6381800f0012) (w 0xaca1c8c3910739 0x1f9a404c20f029a 0x170a3f3c1b70f16 0x1cdc11845c38a9a))) (q (q (w 0x1cde14380c101b6 0x202e10381ff036d 0x131a057c0af0759 0x18fa23ec47d080e) (w 0x1f94363480d8182 0x304143822c901f 0x204e0c581a09023 0x139c0628183045d)) (q (w 0x114240ac5310a5a 0x114a1aac35506a2 0xc8c20948178906 0x8c0354323882e) (w 0x10e2011c0890116 0x11e4251441386ea 0x2066268867a882f 0x19ca40dc26f0fa9)))) (q (q (q (w 0x110a40ec66b08b2 0x157240fc47b02e6 0xdb424f482182ea 0x209617183bc9047) (w 0x9d4413c40b0995 0x2fc06384e89053 0x20ae2bd831f0bd2 0x1ee22dfc5bf08a9)) (q (w 0x16f43af482d877e 0xe1c251475f8e62 0x2f40c08544905f 0x10e22a2c231045a) (w 0xf341cf4831870e 0x3241dd43cd8792 0xbfc02985f89067 0xadc15c836d071a))) (q (q (w 0x14409a86d085ff 0x83c07685f90c6e 0x1742368c6d91016 0x84410f48358e6a) (w 0xf8c1d280d6906f 0x35a1d2c0a1027e 0x51406b4839813e 0xaec15c88329077)) (q (w 0x20fe3ba821e907b 0xa4c420c489099d 0x46403381b71087 0x3cc1368157056a) (w 0x24c050861b01e2 0xaec36c858d0742 0x1b2a033c3d3056e 0x19e0338731107a))))) (q (q (q (q (w 0x117c078c2350ccd 0x20cc39885d10962 0xeac1df86c30d96 0xae403386c7016a) (w 0x1b0a033c3d30576 0xeac422c459077e 0x12f410f80930da6 0x16842cd84ef095e)) (q (w 0xaf415d82b91066 0x174425848478422 0x20cc42388498e62 0xf4c36582bb0572) (w 0x1b6c34b80670d02 0x172c25e872e908f 0xe842cb858d09de 0xaec42386c7014e))) (q (q (w 0x1a0410882bd056e 0x211e36d869700ce 0x13bc397824b0995 0xaec05383a10b2e) (w 0x20cc365484b856e 0x14f4427c731109b 0x186c428c09f043e 0x1b7c265824b04ea)) (q (w 0xf4c15d82b9108e 0x1a5c03386810422 0x1f6c26540678db6 0x1b3c26888430dbe) (w 0x1b6c1e986d900ce 0x87c128861a80cf 0xad434080b10422 0x2c60498091016a)))) (q (q (q (w 0x1b7c421c3d30e7d 0x214e1c68436908f 0x1d3242ac3870d85 0x211a3a6c2bb0572) (w 0x1b6c03386ad09a6 0x1b6442087e680cf 0x215e26b86ac908f 0x1b4a42cc4d70d9d)) (q (w 0x133a42dc4b108b2 0x3c123885d890e 0x101420080fd01fe 0x1d342cc87e490bf) (w 0x3c00482b48b33 0x87a430c3790e9b 0x134436f48638152 0x117c18048658d9e))) (q (q (w 0x1332180c2b70572 0x219e23b84cd84ea 0x1b5615e82b90da9 0x1b7a430c38310c1) (w 0x1b4a434c4d10eb6 0x1cc42e884b108b6 0x5bc33386cb1066 0x21ae34b82bb0572)) (q (w 0x8a4154884104bd 0x1632435c86b0db2 0x2d436383a1109e 0xaec15c886b0126) (w 0x1b4a05ac697056e 0x55c1ff8435108a 0x203c10f809f0c36 0x134425d84bd0d9e)))))) (q (q (q (q (q (w 0x27c414861a908b 0x844397821f0d8e 0x21ae12587d4909f 0x12c442286df109e) (w 0x13bc3b084af0ba2 0x20cc2d0859b0e62 0xaf415d82b90d96 0x2d434086970422)) (q (w 0x2d426986ac816b 0xbfe17f8854908b 0x8ea422c8450dbd 0x24413d822902de) (w 0x217c12284ca8123 0xa6442340ff81fe 0x1b3c07f80f50fce 0x168207ac6d909ae))) (q (q (w 0x24407a40ff8b9e 0x211405a86ad00ce 0x152c275884c80cf 0xae407586371022) (w 0x2142048c2110576 0xae4048861b04a2 0x19c34082110576 0x19e05a86ad0d2e)) (q (w 0x168427780b105b5 0xaec15c86cb1066 0x2c61fe873e8123 0x24615a83fd0121) (w 0x284340876d0c35 0x166c3b083a1014e 0xaec15c86cb1066 0x1a5c04886c7056e)))) (q (q (q (w 0x19c42280b50d5a 0x19e05a86ad10b2 0x1f82048c0a70b1d 0xe8c10f40b58422) (w 0x3d615b82bb0152 0xaec15c813f0acd 0xf8c07a42b58192 0xb6e22e86d481eb)) (q (w 0x10da1d1c6d910c1 0x1d7441e456782ae 0x19e03386da8b9f 0x111a36ac14f0871) (w 0x52c21a475d85ba 0xaec05383a0908b 0x8942214847856e 0x14c06d42258992))) (q (q (w 0x15cc17f8430909b 0x9141e984ca909f 0x1b7c41480fb01fa 0x217400640fb89a2) (w 0x1b7c1e98407052a 0x1b6426880fb10d2 0xad436540fb8016 0x1b7c414861b013e)) (q (w 0x3ee07d868109a2 0x1f9415ac3d70995 0x166c30d876104ea 0xadc064883d074a) (w 0x1b1c36584d10dbe 0x1b6c033885701f6 0x210c08040fb8d2e 0x2c1fe84cb048a))))) (q (q (q (q (w 0xe9607d86cf00ce 0xadc15d80a10b9d 0xe943f2c6c70b9f 0x1cfa1d2c6970c36) (w 0x1b3c1d2883d880a 0x2c436343a581f6 0x1d843b68681108e 0xae415d88330b36)) (q (w 0x1db442586809087 0xe94365484b880a 0x214626986de874b 0xc021d2c6db074a) (w 0x200622f84b11002 0x10d23acc3d30eb1 0x104c363800d07f6 0x54436586d90b9e))) (q (q (w 0x2c30d875901fa 0x3ec36783a50d5a 0x3242ac69700ce 0x104e36c84130b3e) (w 0x82c28286d10ccd 0xae441982b30b42 0x167e12382450576 0x21540ab87590825)) (q (w 0x3ec36783a50d5a 0x4443f4441380ce 0x54436c84351016 0x124c159411181da) (w 0x133c12284390927 0x4443be8101052a 0x1402080c00b02a2 0x17e402980db109e)))) (q (q (q (w 0x4bc1e9877d02b2 0x18dc361861b01fa 0xf5c1ff880e81fb 0x40c2cf86ca8223) (w 0x30407e81570efa 0x2c20981010c6e 0x3ec36783a50d5a 0xbfa033c69700ce)) (q (w 0xffc2ce84370ae6 0xae436583c31066 0x10da07ec1570576 0x1b1c2cc83d7070e) (w 0x55c07e83bf0d96 0x1f9436540fd8c6e 0x174442d4101877e 0x40e36588330e62))) (q (q (w 0x3f430d81010d86 0x3f636d82bb0572 0x1b0c15d82b90205 0x1b6c30d81010207) (w 0xbfe08186da8203 0x1d841c38111086d 0xbfc36588330b36 0x19c07e81510202)) (q (w 0x3ec36783a50d5a 0x19e34b82bb0572 0x3ee0ab826d0229 0x1ab426988430dbd) (w 0x211c049868101f6 0x186c3b081110742 0x1b1c41985cf0b36 0xaec15c83bf0d96)))))))) (q (q (q (q (q (q (q (w 0x3f634b8067056e 0x406269884b0dbd 0x44623b83d7098d 0x28434080fb0c35) (w 0xe8442383d70126 0x1b1c15b82bb101e 0xe9610584a285ff 0x3f607e81030d2d)) (q (w 0x2002081c0551001 0x20b4361441380ae 0x1e9406b44138826 0x1e9a2ccc2b70576) (w 0x186c2fc80a100a2 0xadc15d814b029e 0x1cfc36f459d825a 0x186c0ab86ad09a6))) (q (q (w 0x18dc06085990142 0x4b420986c70b3a 0x134c11a86ac8827 0x5bc22184770dbe) (w 0x104e34b84130cce 0x10d21d1c00d0745 0x186a209c0fd0826 0xe8435680a10202)) (q (w 0xaec2e9876105fe 0xe6434b8067056e 0x1b0c02b83008203 0x199c16d85c10aea) (w 0x118423186d30d86 0x214216dc6970826 0x174c3b0880f07fa 0x132217fc3d70962)))) (q (q (q (w 0x128c24c81e30f16 0xbfc22b86d908ee 0x78e42882db085e 0x11402985c50d85) (w 0x40428286c701b6 0x40609680fd0bb6 0x1ca4244825f0fa1 0x1b6425184a108f6)) (q (w 0x40425884570562 0x56431b85f90182 0x10bc0f186ad02a2 0x40616d869700ce) (w 0x3c20f1c00d0e99 0xe3436185f90206 0x40407e8439070e 0xde436c83a281e3))) (q (q (w 0xbfe1f888508207 0x10e2081c3410205 0xbfc081810101fa 0x3c616d80f10d5a) (w 0xe82080c6d903c5 0x78e15b82bb107e 0x8443ea824b014e 0x1b1c07886810d2e)) (q (w 0x163425e85ca85b7 0x1b7c05383a103c6 0xaf415b82bb05b6 0x3c434086970422) (w 0x10f436f41e38d8e 0x140c06b84d30126 0x18dc40880c10a96 0x4b40ab814b0d5a))))) (q (q (q (q (w 0x84407e83ff086a 0x78c07886810d2e 0x19e03383d485b7 0x17ec08083830861) (w 0x9aa033c0fd00ce 0xa0431b80b5013e 0x121c21c84cf02a2 0x40426982590d5a)) (q (w 0xfbc1fd81030dbe 0x84407e806707fa 0x78c07886810d2e 0x133a033c2db0c36) (w 0x12bc2a440b586c6 0x3f61bf843081e3 0x872033c0670db5 0x9ec3ea410384a6))) (q (q (w 0xb6e1bb84a083c7 0xbfe25183630935 0x1282180c48b0935 0x2d424f4341890e) (w 0x13143ed81ff0526 0x4043ea84870db2 0x1ab436f83f5080e 0x19c36784d709a2)) (q (w 0x1f5436f41018db6 0x1b6c03386cf09a2 0x1a0410880f483ff 0x92c13a826f0c36) (w 0x134435686df03fe 0x19c367869709ae 0x3d608086c70db6 0x19e36d806710c9)))) (q (q (q (w 0x19e03380f50e7d 0xae425887c90775 0xff426340f58576 0x11ec101882e8203) (w 0xd8e053873a83ff 0x15e21d1c745045d 0x1be40068009001e 0x10be14b87ce8827)) (q (w 0xc541b2804105e5 0xcc0bb443d861e 0x26c05584e8897b 0xdd41bf800c8b33) (w 0x3243a2822c8b3b 0x6da2cfc7310e6a 0x132c26381d30486 0x173e09788388b83))) (q (q (w 0x1464067877302d1 0x1466298852d09ce 0x1cc4117803f0775 0x33c2ed85d10a9a) (w 0x56c0af8102819f 0x17e63fa84b08207 0xb8c395461b81ae 0x5743fc463780ae)) (q (w 0x134c32e469782b6 0x1b1e3fa80dc8d87 0x8ba365c4590cb5 0x574368c4b1106a) (w 0x175c25846d382be 0x32432b45278a4e 0x175e0af815d045e 0x4f4050873b0cad)))))) (q (q (q (q (q (w 0x152c281876d0c22 0x10c236cc64f0bae 0x1be61df838707fa 0x194a36cc6d90caa) (w 0x174425886d90d96 0x175e32785d70e6a 0x175c36cc81b0ca1 0x1d36064822e8baf)) (q (w 0x1b622ebc5d70cb9 0x19742eb865909ae 0x1b4e06486d28baf 0xb7236cc483099d) (w 0xf843a54345868a 0x1dce40b84ce8eb3 0x175e2eb86c30cbd 0x1b0e2eb82350ca1))) (q (q (w 0x1df632e86d30c9d 0x12c23d2c13b01b9 0x1b0c32587a788b6 0x7e23e4c65d0cb6) (w 0xd6417585710a6e 0x1fbc229845500a2 0x174429485bd0d32 0xc0ae87c90bb6)) (q (w 0x1df40d581a502c2 0x1b0c325845b0bae 0x1a5a001c65d0cb6 0x192c22d80030a4e) (w 0xe32d865d0d86 0x40e00181030c99 0x19720d2c2d3075d 0x1b2c32e41ab8da6)))) (q (q (q (w 0xffc0ab843a83f3 0x1964175c387077e 0x7e4329865d09a2 0x88404f86110356) (w 0x57c08186510c9e 0x1954001864d02b6 0x121c16d41038ee2 0x5743a6864e8357)) (q (w 0x40c2a4815d82be 0x165425d839e8207 0x1e8429e85430b96 0x57c081838f014e) (w 0x40e001864d02c2 0xe7c1eb873f0cbd 0xc3268103014e 0x21ac10e4161871e))) (q (q (w 0xc326815b02be 0x197c0b0859709de 0x102c30841618206 0x884125809f0996) (w 0xefc21d41f9843a 0x14f439a815c85b7 0x19540ad815f03f2 0x1934081865f02c2)) (q (w 0x1dd41cf40038006 0xce01982dc8207 0x1f52001c0030cad 0xaf4197415b84ea) (w 0x57e1df85c482bb 0xc7a0b0c20f0ef5 0x1b820fcc3d907be 0x209a04ec003013a))))) (q (q (q (q (w 0x1f4c40e427584f6 0x12c430e85d2857b 0xd662f084b0865f 0x88a21dc00309b5) (w 0xf5c125839f0eea 0x1f1225dc4c70992 0x1cc41d144db8192 0xe1c1e143a38e6a)) (q (w 0x1c9a29bc435086e 0x11422e2c0d70e82 0x32406c45d785c6 0x184625582208bc3) (w 0xedc05f82e70f0d 0x108a30ec0030e4e 0x1936297864b8b56 0xe72327c2e30775))) (q (q (w 0x13a421d831f07b6 0x85c11746518006 0x6ec0b546538196 0x29c04c87e28cab) (w 0x64c06c81bb014a 0x6ee0018057032a 0x16da32bc8490e4d 0x18240068009001e)) (q (w 0xe0c20184368cb3 0x30c20f83b88cb7 0x15c62b882ec8cbb 0x35c01c80a509d2) (w 0x197e00180bb01b6 0x137c05282c90741 0xfc176856d0a5e 0x197c08e8231017a)))) (q (q (q (w 0x14143b087311066 0x174c2e8841f0a9a 0xe3c25886570bb6 0x36a05ec0030186) (w 0x1372164c0c3026e 0xc00244dd8006 0x137e00184de800b 0x13a21c9c0030725)) (q (w 0xc27044e98006 0x139e00184e689c3 0x14ca297c0030a61 0xc29645318006) (w 0x13e600184f88a5b 0x1d92299c0030bd1 0xc0f7456d8006 0x6c600181b083df))) (q (q (w 0x2052062c0030189 0xc2a245e98006 0x197e001882a8a8b 0x14622ccc0030b31) (w 0x71424e40038006 0x139c28e41c5839e 0x3242e2449d82d2 0x24006858a8a33)) (q (w 0xc7a34bc70d001e 0x54c159469989d2 0x8bc25584528d87 0x176c2e8854d0b7a) (w 0x1b4e41a84b08d97 0x1882370c4630935 0x1d360538741813e 0x1d960ea81d30231))))))) (q (q (q (q (q (q (w 0x87410f801d0939 0x1dee06185c4803b 0x1df620d84190af5 0x8b23c3c25110c5) (w 0x19da3d0c2110192 0xe1c24c47c98416 0x13223e8c47108e6 0xcc22147e388e2)) (q (w 0xce23883250882 0x8ca3f2c4d10e41 0xf5c3e34233819a 0x1f2622d87c88f8f) (w 0x1fbe0bf80c10461 0x11c420884c70fc9 0xcb419283290d2e 0x1f9609a80da8823))) (q (q (w 0x1f44208840f0231 0x110c01984bd044e 0x11c41968325036a 0x5fc353440f8fc6) (w 0x12c42ed8529032a 0x1184208c6ed00aa 0x19dc0da872d081e 0xc9419683290cb2)) (q (w 0x1542938196836b 0x112423081630dda 0x11c40da80558882 0xcb419486590cee) (w 0x7b402a41b5864a 0xca4107865908e2 0x15638e8325065a 0x6d402a82d30821)))) (q (q (q (w 0x19dc0f682b1055e 0xcb4194820f0cb2 0x15638e87c9064a 0x133a0dac0a701b1) (w 0x5fc0ca42af88e6 0x15610580548563 0x1c52192c2e305f9 0x3241d1405580aa)) (q (w 0xcb627485708653 0x103e11784ad1065 0x1c32208c24b0451 0xffc21b44bd89ae) (w 0x196623884c68ae3 0x324366c6cd1065 0x174439885db0a9a 0x19641fe80328e5b))) (q (q (w 0x135c390870d0fa2 0x1c7402a86bd09a6 0x133a02ac4630067 0x1f2623986598502) (w 0x15342de87ed0455 0x5fc25885db0ba2 0xb8c3e487150d4e 0x118437687150e06)) (q (w 0xcc22b80550cee 0x58c10e40338e3a 0x8ae398864e80ab 0xcc23884730dc1) (w 0xa543f786448ddb 0x176c2a682af0502 0xcc24d84570962 0x19dc38e847108e6))))) (q (q (q (q (w 0x1af438a86a70dda 0x161e2c38370855f 0x504386838d0c11 0x134c38e4645828a) (w 0x158c15346a7855e 0x12c43f185db0496 0xe3430481f70f92 0x19dc35387210e3a)) (q (w 0xabc322849b08ae 0xcc2388473093e 0x1b8438e82af097a 0xce019847108e6) (w 0xc12157c0a7065d 0x5f4270430580ae 0x31c274417d8a5a 0xdc207432f817e))) (q (q (w 0xf0a01bc0c90072 0x103e21b84350712 0x1332238c24101cd 0x31c06c4473880a) (w 0xfc0ca44bd8092 0x4dc061861a899b 0x13a417483ba8c13 0x13ec2e54645865e)) (q (w 0x114a27dc46f035e 0x169c1f64485890a 0x1cc17945358a6a 0x1ce188808b06ce) (w 0xcbc1e685a907d9 0x174439883bb076e 0xe7c1d08339056e 0xd9e2e98761071e)))) (q (q (q (w 0xc4c18883870781 0x19de18d83ec8b4f 0x13a41dd80490999 0x11b427d44cd865e) (w 0xe242ce807889f7 0x4a421b84cf01de 0x1e601981510256 0x64c0cb81d90311)) (q (w 0x4a61c4843681df 0x4ae34d85f50d42 0x1a9e30b876d0d41 0xd9c2d183570a55) (w 0xe8419c83cd07da 0x174c3b0838f073e 0x186c19781f886cf 0xe3c1cf84290836))) (q (q (w 0x14ae25885d30ec2 0x64a35ec4190d4d 0x31c02483bb007e 0x5ac0d382188093) (w 0x14741e580ef0b96 0x15c170865f0a46 0x10ec26f84e702ba 0x31c05f80c9065e)) (q (w 0xce439883b70572 0x195c06486948433 0x197e0f186168797 0x843f882a5032d) (w 0xb8c21d86e1802e 0x13ec10c46ed8572 0x31c05f80c9000a 0x86639883b70572)))))) (q (q (q (q (q (w 0x862376c3390dd9 0xe841e586ed0dc2 0x14a4282821b073e 0xedc2e987610bb6) (w 0x12c42e88731071e 0xf2e32b80c7017e 0x5ac0ca81a30311 0xa9a077c0ef0caa)) (q (w 0x69c0d181bf051e 0x1aaa0c4c65502d6 0x28434a865f09a6 0x65632b80c90796) (w 0xe7c0d1c26f0569 0x12c42e98761071e 0x864171843a851f 0xedc15c80c7017e))) (q (q (w 0xaca10cc3390e62 0xad630b86c904da 0x4b40f686ab0f7a 0x5c01087f1032e) (w 0xe7c1d0828f0432 0x176c29485050436 0x30c06485d30ec2 0x12c42e8838f0cae)) (q (w 0x11dc23986a08433 0xe7421d8333085a 0x174c3b086170346 0x3bc17185d90b6a) (w 0x137c29184e70a3a 0x86c2ed85290572 0x1744398838f076e 0x58431941a38962)))) (q (q (q (w 0x86c32a80830bea 0x1fc3ef82b282c3 0x65c0ec81ed00e2 0x1b2413681610326) (w 0xe74199833b0c2e 0x68c355865107ce 0x13ec07782e305ce 0x1427985230a3a)) (q (w 0x34406984df09ce 0x65410c80a1014a 0x2fc06380c30572 0xe3c32b83b70192) (w 0x176c27b85290436 0x174439885d30ec2 0xd4c18f407f8962 0x1421d84fb0ffe))) (q (q (w 0x2fc06482b7065e 0xa9434a4161876a 0x840cb87f10192 0xce40b080170a52) (w 0x176c28284bd073e 0x17642ba807f079a 0xe3c1d0821b0ba2 0x65625885d30ec2)) (q (w 0x65c0f6812d0569 0x68e25885db0a52 0x6540d1813b0255 0x843f8812d0852) (w 0x30c0b082c7002e 0x15d42e8821b0192 0x12f403f83cd0bb2 0xce41eb85db0a0a))))) (q (q (q (q (w 0x1d841c7839f0742 0x181a095c4b10ba6 0x1e44375870b0252 0x134028812d0852) (w 0x36430d835700ae 0xadc19c812b0776 0xe7c1d083cd07ae 0x1d842ed8505071e)) (q (w 0x12c42e887310ba6 0x134c34a412980fe 0x2843be83ed0257 0x13ec26e85a309c2) (w 0x2641c785d1000a 0x86c06480c7014a 0x108a0cac4b10792 0xf240ca831707be))) (q (q (w 0x137c2d580c300fe 0x31c09480a50132 0x65c0fb8370832b 0xc6c3ff86950312) (w 0x30c0b0877d0876 0x16242aa84e1076a 0x139c28e800509f6 0x86c06480c709be)) (q (w 0x16ac06184228313 0x1a520d1c0c709be 0xc5c18c81a309ae 0xe3c0ca839d0312) (w 0x176c29485630ba2 0x17642ba85d30ec2 0x264052807f0962 0x4a406980d10192)))) (q (q (q (w 0x5240ab86408313 0x18c0418804832b 0x65415a811903da 0xc7c1a9861704da) (w 0x130a031c3d70792 0x65c0b581c3037e 0x1aac0ca82b503da 0x5841e786bd0c2e)) (q (w 0xe3c3be8063073a 0x30c06380c90436 0xc6418b842280c7 0x58632f86aa8107) (w 0x624031808309a2 0x13842d5851d09f6 0x137c273800509d2 0x14a42e8821b071e))) (q (q (w 0x178c3b085db09ee 0x12c42ec85750ba6 0x294050809300fe 0x30c06380c90132) (w 0x19c09480d301a2 0x13a432a804880c7 0x122041c51f099a 0x13ec28d800502d6)) (q (w 0x36a002c7310352 0x11842d340c78856 0x14a43f5804881a3 0x1262e887310bb6) (w 0xeec1ab83c90845 0x26407a80830b62 0x14a42e88731014a 0xe3c10d84b10bb6))))))))) (q (q (q (q (q (q (q (q (w 0xb2c18c842281a7 0x16c42b583bb06ae 0x174439880f50106 0xe7410d85db0a52) (w 0xe3c25885d30ec2 0x65c0e0808082d7 0x172c10a852f03e6 0x1c4211831d079e)) (q (w 0x14740a380ef02f6 0x6ec27985130a46 0x36c0ae84df09ce 0x15c17182f705ca) (w 0x1414069839d02d6 0x2842e9876109ee 0x20c2d883bb06ae 0x1cc4052809901ea))) (q (q (w 0x12c42ed85290ba2 0x1c614d838f0436 0x9b402486830659 0x11ac2368629000a) (w 0x16f42ed85290436 0x1d6c35540058ba2 0xa2c255848481a7 0x2f40bf87ef045e)) (q (w 0xc7c1f380d301df 0xeec2de854d000a 0x14a407a80830b8e 0x1cc432e821b0bb6) (w 0xf5c1c784b10ba2 0x15ec219870a81a7 0x13841b68335025a 0xb9418283c301b6)))) (q (q (q (w 0xe6c06982f500ae 0x176c282839907ae 0x28404985d90aea 0xeec07a8099014a) (w 0x12c42e887310cba 0x6ac3fd40d3871e 0x17d4402805d00b2 0xfcc02280db026a)) (q (w 0x55c29b80d108c2 0xe6430b86a10d36 0xeec16f85db0a0a 0xe7416185d10e62) (w 0xe3c25885d30ec2 0x1419880ef0066 0xeec2de854d0596 0x3d404185c70ad6))) (q (q (w 0x176c29485d10e62 0x174c3b0839d0436 0x1c7a002c38f0962 0x96c2618435080a) (w 0x6a438586290a9e 0x4b4234846f035e 0xf0c06d831f09ce 0xbd402b82c505ca)) (q (w 0x1974069839d000a 0x1d84282839900e2 0x28404985d30bc6 0x3d404183bb06ae) (w 0x174439880a50132 0x86c25885db0a52 0xa32002c29b071e 0x12ac10a845303ba))))) (q (q (q (q (w 0x15540bf8231045e 0x58402484df065a 0x16f42ed854d0fe6 0xa6c2e887310776) (w 0x12607a809309a2 0x10740248057018d 0xeec1ab823b000a 0x284052809900c6)) (q (w 0x1414398807f0252 0xe3c25885db0ba2 0x1260648662800b 0x10ea02cc0050cae) (w 0x1e4202ec01705f2 0x3641ab801705f2 0x5c06e40638776 0x176c282852b0852))) (q (q (w 0x1d841c783a1073e 0x18a038c4b10ba6 0x199c02c83cd0092 0x1cc42ed85050cea) (w 0xe7c1d083390ba2 0x12c42e98761071e 0xf340314059800a 0xe7c1d083390e4e)) (q (w 0x140244063871e 0x1fe17486728093 0x192a041c6670876 0x34e1ab80c789be) (w 0x29404182e30ce5 0x1241c783bb0132 0x16425885d10e62 0x3ac4104083800a)))) (q (q (q (w 0xb9405e862f0452 0xc7c2748645006a 0xe741eb83c901f6 0x1d8433a86670106) (w 0xd5c04c80a50ba6 0x124393838f0776 0x198c25885d10e62 0x24c050861304da)) (q (w 0x14338823b00b2 0xd5c33380c6806b 0x2f610782b28107 0x17cc2a281b90e52) (w 0x19d43338135023a 0x11406840c78066 0xcb404180c701b6 0xb0c162866b00fe))) (q (q (w 0x14142a686670732 0xb7c04c80a50bb6 0x1c9c1c783bb06ae 0x12c42e887310092) (w 0x19c40ab826d0cc6 0x16405086130476 0x12601a8319000a 0x5d41e1838900d1)) (q (w 0x1ff43b28435086e 0xf9c08c867b08e6 0xcc4024839d07ae 0xe643388157006a) (w 0x24c2e98761071e 0x184c11d826d0962 0xd600280590142 0x184c01a81e31031)))))) (q (q (q (q (q (w 0x1600280590142 0x1a4a01ac0a70cf9 0x1411c404989a2 0x1e41e18434800b) (w 0x1a4a02cc29502a2 0xb8434c40698e7e 0x5544294079858e 0x20e42985fc80ff)) (q (w 0x31e237846d0b95 0x15ea068c461061d 0x19da075c3e707b6 0x1cfc36040ef862e) (w 0x4a60ad861481f7 0x1e616282e500f1 0x11dc0adc4610881 0x5860a5853682bb))) (q (q (w 0x1a2047c0cb011d 0x32c362406987ae 0x5ae01987288197 0x9f20c4c033036d) (w 0xcc13b41958066 0x68e019825e832f 0x1f6a0d4c03304e1 0xcc3c541af8066)) (q (w 0x260198008836f 0x320ddc0330409 0xcc007400d8066 0x6fe01987e6801f) (w 0x17020e0c0331015 0xcc2ce41c38066 0x7660c680048067 0x78e25a82150b95)))) (q (q (q (w 0x19320f9c0090b5d 0x160a102c56d0512 0x15fa10cc009001e 0xcc004825b801e) (w 0x1612019c37f06ea 0x97e004800f001a 0x29c138c7790961 0x33a13ec67f04ef)) (q (w 0xa3e2cc80cf8422 0x12152c4890f99 0x12240d442b5846a 0xa5410584cf0fd2) (w 0xb1e0538048858b 0x7ce007800d03e5 0x107c03c86850356 0xb1432d83f30c62))) (q (q (w 0xe6410584630a6e 0xe7441981570d02 0x174c2e887610e62 0x264053868b0962) (w 0x141638799006a 0xe3c138838f056a 0xad623d8444806b 0x111a162c46302da)) (q (w 0xe74161816f08c6 0xb1e25885d30ec2 0xe3c13e81d90cca 0x8d40944035806a) (w 0x9c400280a1014e 0x1572094c035071e 0x1c2165c009001e 0x1d8c18940718d5a))))) (q (q (q (q (w 0xb7c161804505c3 0xe7441980790d62 0xb963568099071e 0x50c2fb805f05c1) (w 0x1e435882e501b6 0xe7441982c305be 0x32428287610e62 0x1a542ed85d30ba2)) (q (w 0xf0403880990962 0x1ab41cc84250832 0x1c61c781d90cca 0x1db430c80a104e1) (w 0xe3c13e80710d6e 0x210201ac0350252 0x4a60db80718532 0xa3a138c2990311))) (q (q (w 0xe41dd427d871e 0x135c01a428f89d2 0x30c14782c88533 0x96a147c38f0132) (w 0x19ea12dc009001a 0x7641c784d3058e 0x113c0c242c7806a 0xb96053869285c3)) (q (w 0x174c3b0839f09a6 0xd41c782c70962 0x1934147831e806b 0xb1e053868a851f) (w 0xbde23184770889 0x174c3b0839d0586 0xd41c7816f0962 0x20f430b42f9800a)))) (q (q (q (w 0xe7c33e86a10152 0xbe425885d30ec2 0xc1614c8035071e 0x12e43a984630881) (w 0xb0c01a81d90cc2 0x12c42e98761073a 0x184a17cc38f05f2 0xc5e0ec8671107a)) (q (w 0x1f5417b824b00a9 0xbe410880a9062e 0x13bc01a8299060a 0xe7c1ce82c30bb6) (w 0xe3c25885d30ec2 0x15609484ca806b 0x1a5214cc4270069 0x212441942f9846a))) (q (q (w 0x1417c8305871e 0xf24326835709a6 0xc5e01a83e700ce 0x2942828731051d) (w 0x12c430485db0ba2 0x108403380350792 0x13a2147c00505f2 0x36c05d80a5006e)) (q (w 0x18a05dc0cd0e76 0x8c401f84e1014a 0x1cc405d811d0196 0x17442a685050ec2) (w 0xc1425885db0ba6 0x15ec14780bb819a 0xf9c0338421063e 0xa3e18b80350792))))))) (q (q (q (q (q (q (w 0x1c441eb81610c91 0x5bc20843178c5a 0xcb42a281f5054e 0x183401b8053050e) (w 0x55c0aa80db0d82 0x158c0648305025a 0x1cc42ed85050a9a 0xc5c29b84b10ba2)) (q (w 0xe8404980a50132 0x14d42e983390ec2 0x18b418283570962 0xe6414786ab0e22) (w 0xd41e483d7071e 0x1932147c00500ce 0x32430d8357025e 0xfa435580a1060a))) (q (q (w 0xd41e4828f07d6 0x44401a428f80ce 0xa3e14c828f0223 0x193218bc4d30c69) (w 0xf9c075831f0176 0xd5c01a83c907c2 0x1a0403480bb860a 0x212034c28f006a)) (q (w 0x1a433e408580ea 0x2ec3504069851e 0xa3e01a83e10d9e 0xc7e0fd82030311) (w 0x13840658471011d 0x9f411083a10042 0x17641c780cf0422 0x1d842ed84ef0a9a)))) (q (q (q (w 0x18a065c50b0ba6 0x30c2e7432f8192 0xa6408887108663 0x16641d04111851e) (w 0x193421183390b62 0x32c2d2428f8792 0xf2414780ef0b52 0x174c3b0838f019e)) (q (w 0x185c02c86948197 0x1cc41dd80b90c66 0xf5c1c783990ba2 0xf241f3864d06ae) (w 0x12c40888425006a 0x1304157405989a6 0x1a401a8059056e 0x2040de825c80b3))) (q (q (w 0x154428a81470426 0x16a406e82210446 0x3bc00b80210036 0xa3c1d0835306be) (w 0x141427784f70ec2 0xd9c2ed85d30002 0xd41c780a70962 0x6e088842500d2)) (q (w 0x148427c818703bd 0x1144151829d049e 0xd7c1ae85a30426 0x884308822306ae) (w 0x429a83ed01ba 0xd9c19c80170042 0x16f442383a10036 0x174428284ef0ec2))))) (q (q (q (q (w 0x29c25885db0ba6 0xf240ec838f00b2 0x4442128069006a 0x1d8439880628003) (w 0x174c2e880f50a0a 0x29c25880c30bb6 0x18ca000c00100d2 0x6e29b869502a2)) (q (w 0x1e1c25584510d45 0x19341ab835d0036 0x13bc3b085bd108e 0x12c42ed85d30ba2) (w 0x10941e483d70732 0x41f480690222 0x4bc30d4059806a 0x2a402c80818186))) (q (q (w 0x2ea000c0690002 0x172a02cc00100ce 0x137c25b852305c2 0xe84055809b04fa) (w 0xeec14582890672 0x3343a48535045e 0x76402c80cb0842 0x44421280350792)) (q (w 0x19c108838f019e 0x174c3b085db0a9a 0x425885d10e62 0x23c24e405980d2) (w 0xe84010810704aa 0x16405485d5043e 0x174c2ec84ef0ec2 0x33c10880670bb6)))) (q (q (q (w 0xe3c03480010962 0x19f2000c03503b2 0x135c010c00505f2 0x1661c78276806b) (w 0x1aaa02ec05d01b9 0x17da034c61710ce 0x11402f80dd0286 0x1a435887630626)) (q (w 0xedc161807905be 0x1d8439888470742 0x174c2e880bf0a0a 0x12c432b80a70bb6) (w 0xf5c1ec83e107c6 0x40ec838f00b2 0x10941cc83c1000a 0x195a002c4d7006a))) (q (q (w 0x400280358192 0x3c0068010800b 0xd401040598012 0x58431940218002) (w 0x1a8a034c6170186 0xe8406e80170c3a 0xfa41ee80a1027a 0xf415c86ab0d4e)) (q (w 0x1a9a03cc38f076e 0xe3c35580790d5e 0x176c282865709a6 0x174439885d30ec2) (w 0x14000867d0962 0x8600080350042 0x1e61c384670941 0x1400080350d41)))))) (q (q (q (q (q (w 0xf5c061801a800b 0x12c42e98761073e 0x432b838f0732 0xd40108005014e) (w 0x29c010401b8002 0x1a409e805c811f 0x211c2ed85050732 0x174439883b7007a)) (q (w 0xe841cf833907ae 0x12c42e98761071e 0x6c0478657017e 0xd40008021000a) (w 0x3416540018002 0x6e0068218800b 0x10da010c1db0309 0x1a94000403d86f2))) (q (q (w 0xdc00b80d280bb 0xde1d080d90c12 0x284114827b0c51 0x135c38f80370126) (w 0x1cc410b816f09a6 0x15342828761095e 0x174c2e880c9060a 0x8d425886bb0bb6)) (q (w 0x11b418e846f071e 0x1a3c0ec86750dae 0x17401a805d0002 0x12c406385d0806b) (w 0x9642c840378422 0x1a9202ec7c107d6 0xe3c0008035006e 0xd6050862a8003)))) (q (q (q (w 0x172201bc3390a69 0x10bc0c4406987e6 0xe843d1873a811f 0x16fc419409b871e) (w 0x7ec245849e8157 0x18a05cc1b7098a 0x1d8428180bb89d6 0x110a05fc5490a96)) (q (w 0xd12065c47708c6 0xc622384430062 0x1a2067c4051089 0x7ec3e640698806) (w 0xb4422240ef8912 0xa5c18f40f588f2 0x44609d87a8820f 0x51e1f8840103e5))) (q (q (w 0xc4c18a836105e5 0x32405f87a0830b 0x6f61688310830f 0x1cc4281859500c5) (w 0x29c397853d0a86 0x6c60ed81b080c7 0x766243847b093d 0x128a0efc0690a6d)) (q (w 0x32403142138702 0x86609b80d680c7 0xc4212ec0c90f51 0x173213bc04505be) (w 0xa1c39c427b8422 0x3fc393427d826e 0xa3e0ca84ca81ff 0x18ac05481030f0d))))) (q (q (q (q (w 0xc0214cc3d7080a 0x1f541348195063e 0xfe42e4846308ee 0xd5c01b4195881a) (w 0x26c2c787a9078e 0xdfc1ba81410b92 0x103c21b83c30c16 0x12e41c78399019e)) (q (w 0x52c08280c90db6 0x13bc39740378e1e 0x1c9c07f829d0b42 0x32410880a70a32) (w 0x1e1c29f83628137 0xda067c211027a 0x29c1c7870f0532 0x32413e86470422))) (q (q (w 0xde067862b0136 0x1dc4298824f0e5d 0x13fc0fc8283050a 0x20ec20d87390f52) (w 0xa043c940cf828a 0x7e602f807281ff 0x33a10cc0c30431 0x26c0538067071e)) (q (w 0x50c271409b8192 0x61e0538186819f 0x93e10880bf045d 0x1d9a134c53f01b1) (w 0x1f5413181af0382 0x1aa2131c45708ee 0x92c38d86db00c6 0x18e3ea826f0d22)))) (q (q (q (w 0x15da131c2630001 0x9be0078009001a 0x88a13ec12d0aad 0x165419742838a7e) (w 0x150c39880c70a06 0xe3c108872f0a7a 0x18e1318062850b 0x98e05380670509)) (q (w 0x1a52142c45b0d71 0x19fc3ea824b04c6 0x5bc221429980c6 0x115c23b82850cca) (w 0xa6403186bf0002 0x11fc14b818880c7 0x11fc0e3849a8533 0x3ce07983d4853b))) (q (q (w 0x8da138c29704e1 0x9fa11bc0630536 0x72c22442a38486 0x39e1e880e68397) (w 0xd1a157c1650439 0x118407a402d805a 0x53e0a7885281eb 0x197215bc2bb0725)) (q (w 0x116c15842cb872a 0xb8615c832c8563 0x202047c197011d 0xadc3284081813e) (w 0x34e15c80d2856f 0x8ca17cc0570bc1 0x11dc1124233850e 0xddc24584a0844b)))))))) (q (q (q (q (q (q (q (w 0x1c6c04d80368603 0xde34886a900c6 0x121c0d58107099d 0x41e038828e8137) (w 0x11520cac1950e7d 0x118411243058b86 0x1f5201bc0370dde 0x5fc11986470252)) (q (w 0xdc38b82e308ba 0x4a63548063071e 0x1cfa112c0c90d51 0xdc11287170f8e) (w 0x8ce09e80d6806f 0x1e5218ec4f109f9 0x2ae06480ab0956 0x19e2196c0450621))) (q (q (w 0x28430941298252 0x4a60948236865f 0xd211bc0a10c4d 0xde0948037032a) (w 0x19c4094c45b0e11 0x18c14d823a832b 0xdc26b80628477 0x8743ba839c866b)) (q (w 0x32c22081630586 0x8441eb824b08ee 0xcd4350873f0992 0x11dc0008457071e) (w 0x1a2a19ac0370476 0xdc031833509ae 0x12ec0b180ca80c7 0x1cfc202879908ee)))) (q (q (q (w 0xcd6031823b071e 0x126439f8487028d 0x1a3422c8685070e 0x115c23b8063066a) (w 0x32a01bc0370002 0xde11d803702de 0x18e10c80c30e85 0x131a065c0510c15)) (q (w 0x100420941478bbe 0x101c2e4423b87e2 0x7840c4433587ea 0xfd420380588673) (w 0xcee205828e80b3 0xa01cc03905c1 0x504426400382ca 0x19c108800285c3))) (q (q (w 0xd163bf800e8007 0xd1e20580930349 0xee41dd841b0071 0xd7606487b08073) (w 0x92c12887250995 0xd7e0bf83a284a3 0x8440bf831d01ad 0x95410f43618192)) (q (w 0x167c14582890a62 0xcc427f84fd0ee2 0x95620e809f0422 0x88c084801902d1) (w 0xa340d3823f0482 0x1e8411781db04aa 0x13f428687710e6a 0x8441b080d709fe))))) (q (q (q (q (w 0x27c09f86a90192 0x17ac2f785170aa6 0x20a426c862b0bda 0x1c5c38d84b90536) (w 0x24c3b7862a8033 0x167c27e82190662 0xbda084c41d050e 0x1d440b1864f0f86)) (q (w 0x19e43b887310446 0x8cc1b084ff09fa 0x41a0b4c0c9013e 0x191c0b4862b0816) (w 0x4260a282510212 0x18c27f87710ea1 0x1aa2031c09f0662 0x42638b86bf0212))) (q (q (w 0x121c19a83d50b91 0x4220b4c47d099e 0x14fc41b40198032 0xbfc02c410981ae) (w 0x16639f847708c6 0x27c09f886b0211 0x82c02c41a78192 0x5fc36840599052)) (q (w 0x184a119c21108b6 0x69c313823300b2 0x1dba02cc8290192 0x20430d86190126) (w 0x92c0498108834f 0x116435887d50f06 0x69e0668139034e 0x51c26580f704fd)))) (q (q (q (w 0x21743b583f507aa 0x8fe23e80710676 0xdb41bb83250d61 0xeb40e3849f0586) (w 0x13bc2ba88370126 0x115c25885db0bb2 0x121c264829d0496 0xfd40c4876b08fe)) (q (w 0x1c411f81c3052e 0x16435c81a70c6a 0x185a02cc47d0436 0x1da40d741a78102) (w 0x69c10584570faa 0x69e41481a68483 0x9040d3845b0cc5 0x10b20d3c6331052))) (q (q (w 0x9061eb84c51046 0x69e02c81a70d45 0x201a128c071035d 0x34004800f016e) (w 0x11f412884cb07ea 0x69c14a885d1052 0x135c02c86950436 0x86c11c40198032)) (q (w 0x1cc43a2821e80b3 0x35c27f84fd0ee2 0x956061809f034f 0x210213fc0cd06bd) (w 0x1f5413981af02d6 0x94612887d484e7 0xa2e06687cb0961 0x1862119c0c90465)))))) (q (q (q (q (q (w 0x4e412a80d7068e 0x176c28283c50186 0x109433282850962 0xa161258635083a) (w 0xb8c22c828b0d29 0xeba145c6350d72 0x7ec24484a10616 0x1864049840b051e)) (q (w 0x30c09c8255034e 0xa1414586b108ce 0x1f5431a841d0496 0x11fc0e584c884ab) (w 0xa5c0e18189074e 0x135c12a823f00e2 0x8fe13980190436 0x18c315840b0e7d))) (q (q (w 0x191c20e86470d7e 0x624122816880c7 0x6220a3c1470386 0x131442e82970396) (w 0x1c40a38335074e 0x132414c885c828f 0x18c03881470692 0x6600c8273047e)) (q (w 0x1ac2031c30b0941 0x16cc2308731104a 0x21040f082410936 0x107425c80fb08ee) (w 0x33413a86190266 0x19fc0db84890c6a 0x9cc34a87d50d72 0x12c207dc4d70032)))) (q (q (q (w 0x32406741478d96 0x70e12880fa82d3 0x1dac0e5c29710b9 0x15403883f5037e) (w 0x3ec0e1867f08fa 0x7ba07dc01909ae 0xd6c01d806f09ea 0x49409383bd01c6)) (q (w 0xa9c28884eb03ee 0x9fc3d7855f0a96 0x1c5c14380cd02fe 0x1c6c12581b703ae) (w 0x9d43158133083a 0x191c35486bf0cf2 0x18a01dc6910faa 0xebc1d583c508ce))) (q (q (w 0x1cc441286ee80c7 0x90405c85b306ee 0x18ac099841d066a 0x1be133831f04ea) (w 0x2e630580530ddd 0x13f410c809300c5 0xa1c066806f0b3e 0x1224133831f0d52)) (q (w 0x191c20e86bf0076 0x1c5c34881b7084a 0x64348881b0faa 0x72c0c4403b81f6) (w 0x9e402a8071066a 0xec00c80fb0d22 0x11fc0e3849e8033 0x15614180dc8077))))) (q (q (q (q (w 0x1e5411784a90609 0x1a5a031c0ab095a 0x4041fa82a910ba 0x11dc23e873f0992) (w 0x36a037c23d0032 0xdf430140ab8276 0xa9c0f681f7093e 0xa1c3d787350abe)) (q (w 0x5fc03886410262 0x1a5c24487090d42 0x13241fa824b036e 0x206c35b847d0e7e) (w 0x64338862508ee 0x1be058806f04ea 0x1a5a06ec29510b9 0x38e39f83f5080e))) (q (q (w 0x126c05a8243063d 0x38c3ea84870932 0x1bc00c847708c6 0x1be14984ce8033) (w 0x69a05ac09f106d 0x2c400c40e38186 0x18e06480628033 0xb8c03140b182fe)) (q (w 0x123403740fb82fe 0x40614086d880df 0x3242e8872d0ebe 0x3f61df80fc824f) (w 0xbe2098c26b0f41 0x9cc35941338f66 0x69e01b801909ae 0x1bea07dc45d01f5)))) (q (q (q (w 0xdc00c86f5034e 0x8ec03781ae834f 0x1be23b873f0992 0x6be00c8037034e) (w 0x90c0f081bf0545 0x121c267849f0076 0x1324202823b06f2 0x12e40d787550e7e)) (q (w 0x660d380370032 0xee0d982010045 0x8e04481d10045 0xeda0d3c13f0e75) (w 0xea0d7c2b90576 0x5c166403b80ea 0x26a00bc30305fa 0xb8c093409b88ce))) (q (q (w 0x6fe2b78524836f 0xef20e1c4650f09 0x72e39883a3089a 0x74634684590d09) (w 0x49a0ebc2e30f11 0xe0400441e18bca 0x4bc06d41ef86ee 0x1b1c25841f78186)) (q (w 0x47409080d68403 0x4860bd817c823b 0xd541a984a9076d 0x484062822e82fb) (w 0x31610880970146 0xfac10f85410985 0x2ea090c2590152 0x1f0205dc5030b2a))))))) (q (q (q (q (q (w 0x80210cc0a9107e 0x17c211dc0510276 0x17da11ec141026e 0x8f611e8635026a) (w 0x8c211fc0510fc9 0xe0c0f942418da6 0x9561fb879e84a3 0x35a05ac2590169)) (q (w 0x18a00ac0db002a 0x232031c18305d2 0x682104c38b0412 0x99e0b884470052) (w 0xaba045c1590115 0x844098426b84ae 0xfac1c787a88263 0x9e600c868884eb))) (q (q (w 0x1c8a13fc0570369 0x30406742838032 0x86612c8218850b 0x4ca145c17f0f69) (w 0xfbc1d741338422 0xa4e1ff82da851f 0x17625384ad00b9 0x17410c84a50241)) (q (w 0xb41a684448243 0x1204109402d80d6 0x11e423184a280d7 0xc9c20a42138706) (w 0x7ac03d42978642 0x194c1cb80f080f7 0x7a40c440f1842e 0x7ae00380b683d3)))) (q (q (q (w 0x18c210bc37904a1 0x94614082950fde 0x128c25081d303d1 0x6a415941d38486) (w 0xbe43d1874a83d3 0xa76268868a8533 0xa8e2308381082d 0x7b40c8816301e9)) (q (w 0x12434541918546 0x1ee1b4807a8093 0x122154c38703a1 0xaa6154804984f2) (w 0x1a4c14e83ef042d 0x1a24000868704f2 0x8a10bc6910552 0x8e0fe814d00ea))) (q (q (w 0x7ca14ec20f0d85 0x2c0f542a987f6 0x6ec0d481168017 0x15c3fb411783fa) (w 0x7ae1f782a88377 0x5f2123c2470671 0x71c19c417d86a2 0x27c31141c78486)) (q (w 0x1e6c21b42438d12 0x1b02154c36d05f6 0x87610e85bb0f76 0x1c12157c38f0431) (w 0x1215cc6fb006e 0x8215dc3ef07f6 0x1e92010c2ed037e 0x113411841bf813e))))) (q (q (q (q (w 0xfbc1fd85c8859b 0x3243c7823085b7 0xfec07e42ed871e 0x75e22e81d681fb) (w 0x820e9c1c703a5 0x54c08b4021807e 0x45e0d78532807f 0x1c620d7c0a104e9)) (q (w 0x1a8a13ac6f108b2 0x8217bc69b08b2 0x20cc393818f06ae 0x427f859b0bc2) (w 0xe7a010c0c9071e 0x1dc43b0872f0982 0x2fc117822d0042 0x3241c780a70422))) (q (q (w 0x6d413b83ba8043 0x13fc0008457071e 0x3bc0cb418f8b36 0x11ec41741978c5a) (w 0x68c136803a836b 0xee10788090546 0x159a02ec05d0431 0x4b43d4421987e6)) (q (w 0x98c12584c10566 0x5ac11a87990c2a 0x184c10584a308f6 0xe1c0008457071e) (w 0x14ec32642f98192 0xa3408681ad097e 0x156c00980e906e6 0x16c432285070ad2)))) (q (q (q (w 0x78c16185ab0b5a 0xc4421182310ca6 0xb7c1ab844d0896 0x1cc42f08833008a) (w 0x4bc2a685050a1e 0x165c2c685930276 0x1efc05087c50f52 0x109422d82f907d6)) (q (w 0xbd40008457071e 0x4e26980c9070e 0x181432182950075 0x1ea4096813b025e) (w 0x841f5868d0077 0x4c3898627046e 0xe1c17a838f0432 0x3a60648067078e))) (q (w 0x5bc23d82d70059 0xb7c2518311011a 0x20cc106805f0cfe 0x13bc39885f7016a) (w 0x165c2c6812d0276 0xfac3df80a10f52 0x422b838f0c32 0x2d8192))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,421967749017621098016838501415330152333316),(2,981897982156013608),(4,119860593524869),(5,98966516703367),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(9,2509107453928489301678241581070859153936236599),(10,153933775552517),(11,812186592599899358982828531782),(12,2072663),(13,119860593524790),(14,6247145584145743035067464222392326),(16,20771641868175471513260388637492043829),(17,515044718680813029445344657553),(22,283148330026256012399952757438763420352567),(24,1044951675205615765),(25,9298172442926567202940),(26,85769960726549),(27,16979255381),(28,56826565865771390820551685318968942596),(29,283148330046568116242831064950610438832148),(30,123709823770784),(31,66498041319241612252029068),(36,123157382897716),(42,2213847999418753777672),(44,1376309),(46,4612172453921891459101),(49,468430991934283783),(51,67),(52,1013431426018943096),(53,1044947826982125741),(55,1139534415011520596),(56,1433759),(57,4706034071859284608583636526178440),(60,1071980419862626473),(61,131402243891334),(63,123709823361169),(64,4464580488031270854685),(65,8302025735049220522000),(66,53199193144132843315757192),(69,68009752068149049088393352),(71,815247201609703581),(72,3210116313280386867232),(77,113812943741087),(78,1823994134915096582),(85,1261023840058875912),(87,972894630655205523),(88,3837386685926659776553),(90,1387177408398270493),(92,109960827437065),(93,129661205255272506666958868),(94,869299194304921745),(95,93997893576640946013126676),(98,65969227100266819955277148344132378645),(99,227056332455986),(101,79172890599433),(103,1261061224729329681),(104,972891882211819716),(105,237713202851742565558676144132),(110,13893116063),(113,28412966764657727915679764),(115,10404391531424638009371),(116,4564084439314476283812584985632823),(117,119688268305299409180672066),(119,123708548440233),(120,4501446954581060010003),(121,120960977428637),(122,13758963876),(125,463918595274367017),(126,123709353992393),(127,869291495843684413),(128,909375),(129,1391662868097286164),(131,139102986166429),(132,2213857015963857371156),(136,27808430166940115481559057),(139,119998505593084561550655492),(142,1261060126694170644),(144,563009332753899549),(147,13909313462568936325175),(148,1008872844031688745),(149,105561505865782),(152,3210012724991399206932),(153,26296830048980065459666964),(163,36574064795469738422878230),(167,123709823377553),(173,15839338692),(174,16980189380),(175,123709353959560),(176,1013430876665798813),(180,10330613578273650974737),(181,12953575596),(190,108211478896886720404004943),(194,8560262138234817020038),(195,32039744336098754963103797),(196,12483674284),(199,8437997438931191718851814116204566),(200,10921395840067563757606),(202,1008898683628757088),(203,623989789293627378918193332252),(209,106115557138606),(210,120960574890132),(211,10330613578273650876436),(212,106115557081245),(213,127557242003632),(215,4612077878326361038870),(216,32038895686789422534418462),(218,1044958822098403501),(219,13909313462568936349751),(221,4464580480333884162070),(222,8560226111637157363848),(223,1261037034668171272),(224,12953534641),(225,117111478624420),(226,1071984268623061157),(227,12819341489),(228,130857454665901),(229,124825465155388385798840342),(232,900818889641631796),(233,127557309030589),(235,12101528030948740333609),(236,114363102265517),(239,8301989709550737137784),(240,933467242553453756260047839284),(241,15237573608719084118071),(244,7121298993149788815517),(245,8302030245798761365556),(247,119860794826885),(248,119860593524822),(249,981897982156111924),(251,1261055726500159496),(252,4706034071859284608588584395726993),(255,1044958822098378921),(256,544992731664121864),(258,144295676237479092629783422816950273032236),(260,7416370328337436999816),(265,123708816883881),(267,121510062096436),(268,1013430326641827997),(270,93096586134116489985671204),(274,8053776407),(277,15237474523479968129046),(281,4464575984431777882153),(283,85768752766997),(285,4464580462740892712977),(286,105563720646689),(287,1261030437732663313),(288,4464580474287509782550),(289,98966516187157),(291,105015240130715),(295,2150150845246021605861959821082644),(296,767581162075199117013652242473),(298,120410818732189),(301,1135026966690889852),(302,27808503967456348474703892),(303,119860593524838),(305,391859900852396085),(307,1044931881915957381),(308,169876023050248),(309,11363757328498919055401),(311,981897982156275784),(312,12819202207),(313,2072769),(314,1135017065582633065),(315,8560226109437797523465),(316,16980017204),(317,11437373174605322559519),(318,869298093987192865),(319,10330559527381406916630),(321,8322482263),(322,10330613560680525324305),(325,11437445226701668032534),(327,1013430326977396884),(329,8301994214252627624093),(331,1135030266232430748),(332,27808503967451400672452628),(334,869299194304897169),(337,13758963888),(338,123708548448431),(340,84633109398693664669605908),(343,4612077878327770497053),(344,89464975227449398050234376),(346,127556503576740),(347,462804790350056340991316879557594156417028),(348,16980279416),(349,8302030245798761267240),(350,109962438058089),(351,108311694327940),(352,109411205955716),(354,13154754729),(355,1008905279020638229),(356,1261055728781877256),(357,188022595969055),(358,93695625300299038488715286),(362,972894630990749829),(365,1013431426489106552),(366,954875284611965060),(368,1261048032200409105),(370,1135006070466060309),(373,1013427027637182621),(374,3210116313280856645670),(376,13423403142),(377,13826056326),(379,109959283810358),(383,129757943029936),(384,1044948926493753519),(395,864777998263328798),(398,1265541735216627734),(401,1135030266232471708),(404,1860038328989442086),(405,120406322233476),(406,8560226109437932765193),(407,756690505009790997),(410,1139532216055480440),(414,130567973429475023482552332),(416,127557309161648),(418,990905181410664595),(428,4464580473187864035348),(430,10603913239),(456,1531274456948449348),(465,15237433991081509568534),(466,1062977069368484009),(521,981901280825409620),(542,8818588621107931717828),(585,8818485025670910410912),(621,3468402264857574301716),(624,1787965337157812228),(626,124824616366432827151122451),(630,1878051627853299732),(631,3547445),(641,3514649),(642,3547417),(644,3318043),(647,3547421),(648,3514655),(652,3468379745757912367124),(659,19932323944),(660,3547433),(662,1783483730447679532),(663,1819512527466643500),(668,122407650373614628820762655),(675,1265544484197122068),(678,3547447),(690,3252549),(691,1013430876397641885),(694,262470492037476332793191841836),(696,1013427028106674333),(697,3481929),(698,3514697),(699,900800198816596040),(700,954843394345042004),(701,14610298737421724516418),(702,864771401797632064),(703,1134987379439861884),(704,80273342496854),(705,80273342496822),(706,80273342496870),(707,262472305868950137102397882384),(709,1008886589873487968),(711,3210116313280386695188),(714,3514709),(731,657604719426961424),(734,3383655),(738,3468379745756368781332),(740,119860593524856),(746,1387138925356941332),(747,108202919607636519910301769),(750,130857454805197),(752,1261055728110698504),(755,1387155418165714980),(756,421967749342159459622661963987299036446724),(764,18858582120),(765,123709823844559),(781,544992731664138260),(795,3800466176181677662239),(796,711649014467035166),(807,12618036865013211799574),(809,1396163716931960851),(812,1949759),(813,123708816752797),(820,1261048030589878294),(843,1008926177124515936),(844,262470492037476332790507159556),(868,106115690315806),(870,103374594950228149008785430),(874,1013428677374107793),(876,1556591),(878,80273342496888),(892,139103322153161),(917,436896997308620808),(919,1387155418501275701),(920,3383639),(921,886458763716739087168616841238),(922,3383607),(923,2398324448454615752712),(924,3136225745947647541270),(925,1261055728110796820),(926,103366241099924),(927,2072796),(928,954848888547090453),(931,1396149973036736534),(932,11437373172956055117855),(934,116558701961237),(935,1387141674136125469),(939,725145517147291678),(940,12544348973408069525524),(942,8560244125485843644548),(943,124825649627337670324174870),(944,3416405),(949,981897982156210240),(952,3416373),(953,13208724497886757011494),(955,25692699239112873404039188),(957,3468379745756368855060),(960,2287643992258964013076),(961,118761551634580),(962,127557644656804),(966,1387141674270367780),(971,3468379737511575330854),(972,98966516178965),(974,7084401004151520624668),(976,1396163717401862197),(979,206716307038249),(980,3394583760613008392212),(981,79170608898057),(982,153941627371542),(983,11437373174605322436639),(986,1396146124611698710),(987,812155164550267817068918784008),(988,120960776315081),(991,1531292598621872157),(994,3468402264857574031380),(999,855787295844065437),(1001,109959283810345),(1002,2072764),(1003,1067447680156934276),(1004,65974388989991),(1006,1134993975838171159),(1008,1396149973036711967),(1010,1261024939570503688),(1012,869298093987979421),(1015,11437445230550092947487),(1017,869298644079050780),(1019,544992731664138248),(1023,12101532530700077023273),(1025,138551350992993),(1028,869299194304913553),(1030,86867190407191),(1033,70124191575281692797108358),(1039,15570739373),(1044,139102516682909),(1046,123709823819977),(1047,1062977070509400240),(1048,123709555286176),(1049,1540278906820018231),(1050,3088695),(1051,1387141674270367764),(1056,1556655),(1065,123709823385745),(1070,1695934)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2581226,get4 s2581226 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2581226 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xe840b782c3088d 0x13fc13187610cfe 0xe3c3d4873b0982 0x116c33280c908ae) (w 0x8a202fc4d30002 0x29c33f816f0f3a 0x10dc096805f0126 0x3bc016810507e6)) (q (w 0x3a435c845b0cca 0xb61c3800109a6 0x1ebc150801501a5 0x84434982350d82) (w 0xba4118822f0ca6 0x1cc40e58833089a 0x165c2c6854d0a0a 0x56064845b0cf6))) (q (q (w 0x28417281970e79 0x5bc223408d8126 0x34e11782110d26 0x4b4069844d0b1d) (w 0xe841eb82c3086e 0x5404680bf073e 0x1c6422d867b0192 0xdc212802d0e3e)) (q (w 0xe1c0008457071e 0x19f200ac067078e 0x128c11a847500ba 0x1a5410c820b0c2e) (w 0x422b838f09a6 0x198c01b86ab070e 0x5400086a308b6 0x1ae422d8664802b)))) (q (q (q (w 0xa04166858e805b 0x834267809b047a 0x115c0d584870416 0xa7c3d0405d8192) (w 0x82c34986c104c6 0x96c07a82a302de 0x23406480bf00ba 0x1c6422d867b0d56)) (q (w 0x401b871f0dbe 0x179c33f405d802a 0x20cc2d084d309de 0xc4416f812b071e) (w 0x422b820b033a 0x3d40b7816305a2 0x63c26084ec811b 0x8d40f98263014e))) (q (q (w 0x343b580c9057e 0x6ac00d800f0012 0x115c1518015071e 0x17426983870002) (w 0x24c39e867e81a7 0x74c11e805f0e72 0x324267809b0502 0x1dac34a86b9090e)) (q (w 0x54000845709a6 0x174046820d0416 0x133a02fc0d3070e 0x2360d584870556) (w 0x4c0ab865b000a 0x199400a800108ae 0x4e02e867309a6 0xbb4002828110b9))))) (q (q (q (q (w 0x55c15b81830cb6 0xe7c309801f0132 0x166c3b087bf0722 0x32400a838f0776) (w 0x19cc33a84d30cca 0xf6c18c831b05ea 0x1200fc05d0026 0xb2c317865b01ba)) (q (w 0x55c15b858d0e62 0xc6c33a832f014a 0x6f4002409b8632 0x18bc2f080dd008a) (w 0x1f142cb841f0a0a 0xba4078809b073e 0x7c16f844d0896 0x199400983db0966))) (q (q (w 0x198c33980c909a6 0x422b838f00be 0x17400a838705ea 0x23412f400580ce) (w 0xea009c1570cb6 0x4c313823707d6 0x1a3406484d3005a 0x116c38986a30042)) (q (w 0xe3c0338005031a 0xe1c17a800108ae 0xcb2002c05d002a 0xa440940138586) (w 0x128c1c182dd000e 0x80c23d82c502da 0x5622b81b3057a 0x128423c81990eb9)))) (q (q (q (w 0x66c223401f8932 0x1c00f838305ba 0x133c1cc81e50316 0xe7c054860e803f) (w 0x150c39a85950e92 0xf5c1f9821d0a7a 0x86108838f006e 0x1e043ee80cd062d)) (q (w 0x58c0b781d1014e 0xdc1c182dd088e 0xa0417b82bd08ae 0x54267827102d6) (w 0x1c1cc8001000a 0xee01083d4805b 0x29c02ec1030ba9 0xc5c3ee405f87ae))) (q (q (w 0x1cd404dc22d0e92 0x17ea066c21d0a7a 0xec006805f0786 0x111c0b1816f03a2) (w 0x128423c824705ba 0xe3c003802d0932 0xa0417b82bd08ae 0x54267827102d6)) (q (w 0xb61cc8001000a 0xee12f845904dd 0x12840f3820d00ed 0x33202fc37906d6) (w 0xd1203bc211006e 0x74419580770042 0xaf40b1816f02e2 0x4002803b05ee)))))) (q (q (q (q (q (w 0x165c2a6809a8043 0x7441eb8211073a 0x71c123822907aa 0xc416182dd04ce) (w 0x17c01d8021088e 0x7c01682f10bba 0x133c140816b04e2 0xaf422b838f006e)) (q (w 0x141cc801505ee 0x116431340158002 0xf0c218401f8c3e 0x141cc83d30043) (w 0x174054801e805b 0xb41ea83d707e6 0x74416e8441091e 0xe3c0b1816f02e2))) (q (q (w 0xec17b82bd08ae 0x141cc8015090e 0x1c409402d8002 0x110c16e80290922) (w 0xaf422b802d088e 0x122400280010732 0xe0c0104007802a 0x560028399000e)) (q (w 0x5bc0e880a900b9 0xd0c00f844502c6 0x11e400a83d70806 0xe3c15e82f7000e) (w 0x16002800108ae 0x1e35f86b30d6a 0x9ba00ac2590e9d 0x812010c37b070a)))) (q (q (q (w 0x8bc1dc835703b6 0x1cd439888330f42 0x19ea014c0c90422 0x116c38c402d8032) (w 0xee0cf81c28063 0x1cca02ec3ff0869 0x176c2e8854d0b7a 0x17e22d817f0f4e)) (q (w 0x1bf41df80930f05 0x1de3838723000a 0xb4c05782d50afd 0x2a61f7882c8137) (w 0x1c8c002815f0df9 0x1a4c32c8746815f 0x10f427e87350136 0x11418480410bc2))) (q (q (w 0x1dc0548033015e 0x1bf41df80c905a6 0x1063838723000a 0xb4c054803301a1) (w 0x1437e83bf0082 0x902019c7070e46 0x19410440418192 0x26e002872280ef)) (q (w 0x19ea057c0c90d55 0xb9411a80318062 0x109c3d440cd8002 0x334057838f0b8a) (w 0x1c8c04d87111006 0x33603881a8815f 0x50c30682951012 0x4fc31681450d82))))) (q (q (q (q (w 0x1c4405781390c92 0x5fc127409b8136 0x29c3bd40af8192 0x2261a5808881a3) (w 0x1b32069c4d30d21 0x1ffa074c7350e62 0x159400b40f188be 0x3d606183bc802f)) (q (w 0x1f5a024c0490d21 0x9e4349410383aa 0x782069c67f01a6 0x1a3433e869103a2) (w 0x1a4441681d0821b 0x20b4086412b8092 0x1a44024812b0962 0x1e412886608257))) (q (q (w 0x12c42ed810d0a9a 0x5ac10381c908ae 0x85c0f58487099e 0x34c344868d0256) (w 0x34e33e86910092 0x34c34380050d11 0x1fda024c6910092 0xa4a069c053026a)) (q (w 0x1f8431f410d8296 0x7c2095c281052a 0x71c24f4145890e 0x7c42438379099e) (w 0x11dc3ea83f10802 0x4ac3b941718e7e 0x2841cf84ad0952 0x86421b862307ae)))) (q (q (q (w 0xe1c0bf819103e2 0x1d842de8461011a 0x174c2e8854d0a52 0x1c043d3845b0bb6) (w 0x4840d48622811b 0x20bc0b584750566 0x82c07781ff0092 0x1184046866f046a)) (q (w 0x153409582b2811b 0x12c41ac85db0496 0x12422c80a70422 0x3be11a820b0e02) (w 0xa0414a87ef0c7d 0x8e442081a28257 0xac40f6812b0566 0x176c2a685290e02))) (q (q (w 0x19bc22f80570962 0x1a7c04686e501de 0x83c3d582b0811b 0x68c02440ef83da) (w 0x3bc02c82b30257 0x1e9c34f85db0a52 0xd62077c7010cde 0x2a412186e508b2)) (q (w 0x8440f8824b0352 0x12410982b30d3e 0x121c07782350416 0x1c0404686f30912) (w 0x20d43d3408d899e 0x1a7c33787010fde 0x1164069860081df 0x1c0425186e5071a))))))) (q (q (q (q (q (q (w 0x304077846303fe 0x1a7c31f81c108f6 0xa0414a829102d6 0x1c1c26986b5011a) (w 0x9cc383408d82e2 0x1bfc26b84d10d6a 0x3be156808d811a 0x3f426783ef0289)) (q (w 0x116406940fd905a 0x28437980fd0dca 0x56430081570c46 0x54431f80c101de) (w 0x9cc38384d10dfe 0x8d402440ef811a 0x19bc3b880b501fb 0x186c06b845b09fe))) (q (q (w 0x3040ab8623025a 0x1bfc0a8863f01de 0x9cc383808d09a2 0x1bfa046c7010d3e) (w 0x134c26b870702e2 0x8ba046c08d0d6a 0x5fc020828d042a 0x3241dc8039083a)) (q (w 0xca42ac83b3009a 0xe604e854d0e62 0x6ea026c5270325 0x25401c409d8192) (w 0x186c0ee85db0ba2 0x1040a384b10fee 0x32436f817f0162 0xe6388813f013a)))) (q (q (q (w 0x183406080510fed 0x4b40a481530c92 0x1fdc06487068083 0x1834388814300a2) (w 0x18b402087f3017a 0x25633d86ab0062 0x11437880770c19 0x17e406d8669050a)) (q (w 0xa5432480c10272 0x254316804102d6 0xc433d86ab0e22 0x192411f860c8083) (w 0x17e40b5829500ca 0x55c05983ff0232 0x702032c7070192 0x83c306407781da))) (q (q (w 0xacc03b8649047e 0x17e40ab83ff022a 0x10438380c900ca 0x19ec3f9862d0166) (w 0x51a020c6ab0062 0xcc01c406582fe 0x1c1c07d80630de2 0xe61df84388067)) (q (w 0x19ec14d80330e31 0x1c8c02086ab0062 0x6a401f80848063 0x1c1c04d86fc8067) (w 0x31c08e81b0807f 0x1e8412b822f0772 0xe3c10888370192 0x165c27785050a9a))))) (q (q (q (q (w 0x29c3ac858d0e62 0x1760ab805c8083 0x922031c2ef061d 0x1d0203bc18902d6) (w 0x1aa042c0490f32 0x14310406b840e 0x1420940958c46 0x1437b409d83e2)) (q (w 0x83c04540b18e02 0x2f60a884368117 0x72063c0190dfd 0x1d6200ec21f012e) (w 0xdc37f40ed814e 0x10626a804081df 0x5941f383db0051 0x9fc099829909fa))) (q (q (w 0xdc04d838f00ce 0x1bd2014c0a70192 0x32440640ef81de 0x139408f80e6822b) (w 0x59c0018117072e 0x14bc06285090266 0x1e8439880670a5a 0x32439a822f02f6)) (q (w 0x9a400a40038422 0x4bc08440c5813e 0x188431e825901cf 0xa042c21b010a) (w 0xe108801504d6 0x44208bc26d0091 0xb2088c38f0142 0xb633c866f09a2)))) (q (q (q (w 0x36208cc1c10fd1 0x198a051c04f0146 0x12c433982e3024e 0x19ac33c866f057a) (w 0x30606080d2823b 0x19b408fc0050cdd 0x19e201cc3870072 0x47e0168671023e)) (q (w 0x20b2099c2ad10b9 0x47c33681330576 0xb4338811d0072 0x2cc024402d8cf2) (w 0x134c01686648073 0x19ec00c866e805b 0x122016c679005a 0x86c05b40b38452))) (q (q (w 0x4761138048816f 0x12208fc2650091 0x5cc024413382de 0x51e0ba8048828b) (w 0xb1a0a4c21b02ed 0x23c02441538436 0x59640f8048811f 0x122005c21b0015)) (q (w 0x14c0df40318062 0x128c19f84448093 0x47c059416788f2 0x8e011812a823f) (w 0x1c8a0b7c3f300fd 0x52c32d417189aa 0x26e01b809a82e7 0x35a04ac0950c55)))))) (q (q (q (q (q (w 0x11e40ad41758a8e 0x7bc18a415b85a2 0x234382417788c2 0x60e00c808c82f7) (w 0x1820c5c0190e09 0xe2c3c180250076 0x11841698313061e 0x63e14b82f28077)) (q (w 0x234212803b0032 0x64e1fe80c68323 0x6440c9818f0075 0x6741b284a0831f) (w 0x73c05b8149001e 0x111c2208783004e 0x2a41c3846105a6 0xec0c7815f07f6))) (q (q (w 0x960128782804f 0x7140a4819d00f1 0xc1c012829706ca 0x1184169818505e6) (w 0x9c38280190076 0x9e23082d3088e 0xea4013800b0f05 0xddc031400b85a6)) (q (w 0x67c0304027801a 0xc4c18787850716 0x9c3c180ad0582 0x2c3dc840907ee) (w 0x5da013c2d308c2 0x1ee41fb8027004a 0x1aaa005c2d30016 0x45434f402589a2)))) (q (q (q (w 0x65411d402786ba 0xee31286030ce2 0x2c3c1811d0f09 0xc4401400b88c2) (w 0x8cc355403189a2 0xb426880310e32 0x1102030c183011a 0x18e0b584cf091e)) (q (w 0x23426b80190d82 0xb4c03082c508c2 0xfdc312406189a2 0x1e6049809f034a) (w 0xb1426980630d6d 0x31c388846105a6 0x2b600583bf00c2 0x80412a81350c81))) (q (q (w 0x180c33880510076 0x324055403b832a 0x6941fb86a10c4a 0x176c282803b0126) (w 0x1bfc34b87090f4e 0xe2c301867100a2 0xefc1c0837700c2 0x42201dc0ad0016)) (q (w 0x3f435080518192 0x7e432040618d6e 0x4b409d812f0c06 0x3f437f825900c2) (w 0x1adc16984610416 0x3ca030c00b077e 0x1e4030862507ee 0x1284244818901fa))))) (q (q (q (q (w 0x118426986b70416 0xefc06387110076 0x18616982c50016 0x134c35b820b0355) (w 0xefc063871108c2 0x82c15140798016 0x134c1d286b68157 0x18403c869708f2)) (q (w 0x31c388803b08c2 0x1112030c00b077e 0x13203cc47b028a 0x3240bf805f04ee) (w 0x58c3508709032a 0x19c437f803b088e 0x118400583bf00c2 0x8cc38c404d85a6))) (q (q (w 0x6401684d10062 0xb4c0ae4031809a 0xc6018808c80bf 0x27c084824b00ed) (w 0xfdc1e9862d027e 0x12c421581ca80c3 0x1dc428185d301ae 0x24c2ea853d0a86)) (q (w 0x96c2448061034a 0x82c0d584a10e32 0xec06484d11006 0x6416982c5009a) (w 0x1e140998163011a 0xc60ad803108c2 0x56c12480f70829 0x1c40c4812b011e)))) (q (q (q (w 0x118403c800b077e 0x17c012403b85a6 0x1e12012c031009a 0x135435f403188c2) (w 0xefc012870f009b 0x135438740618016 0x2b600583bf004a 0x692079c16b0099)) (q (w 0x1074323803b023a 0x1e401880f30972 0x1c3c38282d308c2 0xee0058025077e) (w 0xbcc0218103010d 0x83c18884a30356 0x5a406d860b008a 0xca2021c7050192))) (q (q (w 0x10c043c4fd0fb2 0x1c142308105027e 0x182c04380ce8087 0x18ac08b80c9053a) (w 0x2b435f803b0086 0x4cc33c80f3028e 0x118403c86a90062 0xefc387870505a6)) (q (w 0x132021c00b004a 0x50c1b6842d0076 0x182c06785050b72 0x4cc33c80430716) (w 0x1c1435480c90062 0x2c01283bf0e1e 0x69401c862a8077 0x1c3c01d83d707ca)))))))) (q (q (q (q (q (q (q (w 0xa0c00583bf004a 0x110201cc0250e0a 0x1184169803b88f6 0x96404f80508087) (w 0xfdc31586a9027e 0x32c02a40798e46 0x2ac1518679041e 0x105409f8259013e)) (q (w 0x156391870f0c56 0x154204885d0b91 0x1c3c021816b00f2 0x17c01c8705077e) (w 0xc40b1800b004a 0x1c3c02f8723009a 0xc60058025077e 0x9438280610505))) (q (q (w 0x191c08980328087 0x18ac02282b30c16 0x4b40a181390502 0x14409881a701b2) (w 0x24c11185430a06 0x9f406b40338192 0x150c39a85030f42 0xcc110824b0a7a)) (q (w 0x24c35480c90422 0x1c141df870f034a 0x2c012803102c6 0x2e021820b0072) (w 0xb4c230803b0291 0x692005c00b0072 0x1e14018800b005e 0x1d4044400b88c2)))) (q (q (q (w 0x534095802303fa 0x4ac24984368047 0x28409e825c804b 0xbe04d83eb071e) (w 0x1d22018c0fd0059 0x161c00b40338512 0x1434f40178af6 0x1ea201cc6a10d3a)) (q (w 0x4cc016403b895a 0x13605381748087 0x162a02ac00b0df5 0x5ac159405f89a2) (w 0x1d61ff807e80c3 0x180430580050bfd 0x861c4802080f3 0x18aa043c1370c8d))) (q (q (w 0x1d42fa4089827a 0x30c04080d30c2e 0xefc17b869f0d36 0x1d621286a90072) (w 0x662bf80190b01 0x26a050c4670059 0xe3404540ab81da 0x8e08b80228117)) (q (w 0xb2056c1af0135 0x82c01640cb8406 0x3b6231802c81a7 0xb2079c20d0059) (w 0x16c01640fd83f6 0x40e0b6802c80b7 0xb2082c19f0059 0x6340a4402d8342))))) (q (q (q (q (w 0x1660c680588227 0x6208ac4d10031 0x10c223411d89a6 0x4ce26986dc8257) (w 0x111c22081cf0225 0x4f608182b4826f 0x16da095c0ed0255 0x4ec22c84390042)) (q (w 0x8440288359025a 0xfbc36e85850b06 0x441d8809f04b2 0xafc00c805d016e) (w 0x4cc2be40218b02 0x160a010c0190042 0x2de2c082810f42 0x4dc08984970891))) (q (q (w 0x2f2099c0d3040e 0x58c2238449092a 0x4cc159824b0446 0xafc2a684ef016e) (w 0x1b7408e857d02a2 0x12c422c8584816f 0x1b7405b85db0267 0x2de01083bf0aee)) (q (w 0x1282099c1330aed 0xe34045807b01da 0x11402b85b701a6 0x141406b80d9026a) (w 0x18e406181330bb6 0x160408e857d016e 0x8436e83bf0aee 0x24c15f83ae80f7)))) (q (q (q (w 0x2d42c1407b80f6 0x4409985db09de 0xefc36e807b07fe 0x162a008c0190042) (w 0x4636e8011022a 0x64010c00500bd 0x1b7400885790b02 0x160401086dc8023)) (q (w 0x40411840198032 0x160c07d85848043 0x15e4005812b0aee 0xafc00885810032) (w 0x32c07e81888033 0x1c1417180f480bf 0xb64222407b8dde 0x3b4251408b88f2))) (q (q (w 0x2de1c1847901a6 0xd3c0e6802b0225 0xae1c184790892 0x116407ac00b0dcd) (w 0x54c12740fd8e12 0x1b3c016803102f2 0x1dda080c0c90e16 0x58c021821102a6)) (q (w 0xe3c161830d0202 0x44c09e80628227 0xc8a031c0d30d42 0x3e403b83d504c2) (w 0xb5c080805b0032 0x10f423d843f0312 0x18c25084a30912 0xf0406386f50d42)))))) (q (q (q (q (q (w 0x6ac15186970dfe 0x1adc22b80fd01a6 0x134c063871080b7 0x1c2202dc12900b6) (w 0x16e02d86e708b2 0x3d2010c54d0041 0x1c24258812705c6 0x1bfc35080010dea)) (q (w 0x19434e400180b6 0xe6401f405b8dee 0x18e000818309a2 0x12c435581b70119) (w 0x1bf400586f108b2 0x18c268871909a2 0x9d2000c0010306 0x1bc35940638016))) (q (q (w 0x11ec06584a280df 0x134c003407781da 0x31e0c18001007e 0x234065c1b70961) (w 0x1aac0c184d30e32 0x1bc413a84d30306 0x1a5207ac18309a6 0x1ac435c84590196)) (q (w 0x31c00580f5011a 0x32e09384b0818f 0x24007800d0021 0x3d60ab865a8023) (w 0x3e638c80b50c4d 0x32a07ec37903b1 0x1437182e308b2 0x109404680b10072)))) (q (q (q (w 0x5430b40cb8002 0x175c01384ab04aa 0x4426784830ebe 0x1a6c35182e3016e) (w 0x176c277885d0d56 0x23425885d10b7a 0x40c180c70196 0x4060ab81e8802b)) (q (w 0x6dc37880b50c3e 0x13bc06380d30306 0x44e00088410bb6 0x2104089810101f1) (w 0x406380d30306 0x12c400a85db09de 0x4ec0414015811a 0x32404f8109025a))) (q (q (w 0x1812041c25908b2 0x424029812d10a6 0x1ba4064809f018a 0x40400f82590106) (w 0x84400883ef1082 0x5403182f7016e 0x32c04680d310ba 0x560008183018e)) (q (w 0x1d4040805d0c2d 0x176c2a687a10d92 0x23406580010962 0x14ba00fc0c70502) (w 0x494091853900da 0x12fc2608135067a 0x1bac31d85fd049a 0x1f9200ec459003a))))) (q (q (q (q (w 0x1ba4321860500a6 0x11c03e801c80a7 0x17f409a80db0246 0x37c02984590c76) (w 0x140c28883ef07aa 0x153400882c30ee2 0xe3422285490a96 0x11ec3a3836d06f2)) (q (w 0x32405b810300ee 0x115c17b80630422 0x5ac14a81b9003e 0x32c03380150502) (w 0x2340008183018e 0x185a00ac0c70062 0xf1c10c80170092 0x763528067084a))) (q (q (w 0x7400883fb0055 0xb0c199836d02fa 0x15c17181d70606 0x14141cc869b0d46) (w 0x17442de87310bb6 0x32c25885d90aea 0x543e9808d018e 0xa24321401d8002)) (q (w 0x1ba407c800304aa 0x8cc3d087190e26 0x176c277854d0306 0xae3e984b10ba2) (w 0x1ba432180330005 0x32414587190e26 0x441fd8383017a 0x1534277801d0056)))) (q (q (q (w 0x217425885db0ba2 0x23406580c70306 0x7c00a87d30002 0xaa2001c0150fa6) (w 0xb0c1f7828f0126 0x8fc16580168023 0xfec05e863306ba 0xdb40be80110036)) (q (w 0x15d40eb80f10666 0x176428287310b7a 0x1e9c17185db0ba2 0x1094352869b0d46) (w 0x4065839900ce 0x23406380150fa6 0x32436c80648023 0x133c0968024802f))) (q (q (w 0x15c1f787f71082 0x1f4c00b86e904be 0x31c064800110ba 0x189c08b82b28037) (w 0x1814096812f041e 0x190c02b80c10fee 0xe0c05e80170dd2 0x44064801b07f6)) (q (w 0x1f4c00080cb10ba 0x2340638003002a 0x5e0bf82408007 0x97a00dc3ef086d) (w 0x7dc00d862701ea 0x14c02b8159071a 0x17e400b86e90c86 0x81c07e80110192))))))) (q (q (q (q (q (q (w 0xc140816b052a 0x32c04680150fa6 0x62001c0c70002 0x26007800d0012) (w 0x1cd401681790f69 0x2d4062853d008a 0xefc418400d8422 0x1ac10c809c801f)) (q (w 0x6ac06381a900c2 0x41c384a10912 0x10fc03940118006 0x144082813b00f2) (w 0x1d340428259001a 0xe40648011012a 0xe1c05080d3105e 0x31c0c184250dfa))) (q (q (w 0xc000808d000a 0x2c41198038801b 0x234007800d0023 0x360018001084a) (w 0x1aac34e81210c2d 0x9c0028084801f 0x11d4007808d007e 0x60c05080d3105e)) (q (w 0x340a881570006 0x22006c001018e 0x128421e82cf0152 0xe1c05080d30356) (w 0x31c000800d077e 0x11840da400d8006 0x44046400f840e 0x2c0068001084a)))) (q (q (q (w 0x3606380310006 0x1e9c02d80210bb5 0x32437b817f08b6 0x340468039000a) (w 0xc0058001084a 0x241bc83408003 0xe076804302ce 0x22002c0ed0059)) (q (w 0x260a5803d02e6 0x3b423b82ff0669 0x159a006c0d30e7e 0x4ec06a401180d2) (w 0x1c1200ac60b0172 0x27c07340178506 0x13f4256822a8033 0x3a407f88368037))) (q (q (w 0x36427f84fd0ee2 0x5400d80c4803b 0x27c37787050172 0x1c3c16d814e802b) (w 0x96400a8051027e 0x1fa200ac705013e 0x34c00a862b019a 0x374377870501f6)) (q (w 0x1c5c0c587230d52 0x34c07f40158d7e 0x1d5c01487a10e5e 0x2ec020854b0a86) (w 0x1afc38d86db0d52 0x1bec382809b014e 0x894377811b002a 0x10404d40158e0a))))) (q (q (q (q (w 0x1c14354801500aa 0x40418081de8037 0x844157862b01a6 0x1c14050800b0df6) (w 0x61a00fc2730e46 0x2c37d801f0502 0x1aa4382871b0db6 0x6c387875700b2)) (q (w 0x5600a811b0d7e 0x38419b836f0d31 0x42c087842d01ca 0x34391825907ca) (w 0x27c06a804b009e 0x30c35f871b0db6 0x54323841d0272 0x58c002400d8e0a))) (q (q (w 0x17a439182570f1a 0x60402280971052 0x1cac06b80a302f2 0x1b6c10880330f2e) (w 0x107409c80c30e36 0x1c1417180150c8e 0x18ac35486bf01a6 0x2ac31b86fb001a)) (q (w 0x13bc28787610b66 0x166c398854d0a0a 0x107438b807b0b42 0x1bbc38280150c8e) (w 0x4e40688054800b 0x1c1400a8647083a 0x96400c4005800a 0x24c2b987b6801b)))) (q (q (q (w 0x2e406d801d0a02 0xffc2b8807f06da 0x18ac0ab86ef05c6 0x191c38280c3001a) (w 0x1afc1398723002a 0x1bea00cc0050e1e 0x1bbc17180190122 0x55c2b840198e0a)) (q (w 0x1c14061800d0c56 0xe3435f82730e46 0x191c00c81350c16 0x6e002870f002a) (w 0xe3400d83c30871 0x55c00c81350c16 0x191c061800d0c56 0x1c3c1398723002a))) (q (q (w 0x1aa438286bf000a 0x16435f80d30e2e 0x34c0d580108033 0x1c3c35f83870142) (w 0x1bec05380af000a 0x1b6c006862b05d6 0x5432380c30e36 0x1c3c13987230e0a)) (q (w 0x1aa400c86bf000a 0x62c0b840058e2e 0x46387800d800a 0x27c00ac0510d51) (w 0x94c382862b0112 0x2200cc005002e 0x13437d83ff04aa 0x1c1435482110192)))))) (q (q (q (q (q (w 0x1400b82530022 0x15c41e140098032 0xe340a586d50037 0x1400481410c16) (w 0x1aa2004c0190022 0xb2427e873504f6 0x10e200ec705000a 0x2e41c681550036)) (q (w 0x640048647003a 0x1be415c40098022 0x5600a87048023 0x1c3c20e81070c8d) (w 0x1c8c15c80110816 0x6426a80118e0a 0x5200dc0050012 0x2400c801104a6))) (q (q (w 0xffc4164015800a 0x1bec0538014803b 0x6400d870f003a 0xa8409840158012) (w 0x4412987050d52 0x7437d80a7000a 0x2400c801b0e1e 0xf5c26d4011802a)) (q (w 0x43437d84370d52 0x561c387050296 0x54323808701c5 0x6400880090e0a) (w 0x1c3c002801704a6 0x29c02a4005801a 0x462002c009000a 0x107432382950f9e)))) (q (q (q (w 0xdc03780ee8013 0x160008004801b 0x3ec38b40118062 0x13540008016802b) (w 0x6401886be8033 0x6e00280010e1e 0x62200ec0110d7d 0x17241ea80f702ca)) (q (w 0x191c42e807105b6 0x7e0028281050e 0x91409687ad0165 0x62416d885307aa) (w 0x128424484870006 0x182c079838d00ee 0xb8c07484fd05c2 0x2c0bd80c90dde))) (q (q (w 0x3b4021808b003e 0x1c5c00280010036 0x6e000801d0002 0x6c00ac01502f5) (w 0x1aa4000800b0dde 0x140b2400b8002 0x135404d87048037 0x2c37d80110d7e)) (q (w 0x5ac14e860a803b 0xe8c27e801b019e 0x118438280c90012 0x2600281170fb2) (w 0x2400ac0150ddd 0x1aa400e80190d7e 0x32405640098002 0xec18e40198e0a))))) (q (q (q (q (w 0x4fc00c401d81ae 0x24315800b0df6 0x23a004c0010d52 0x140114019800a) (w 0x86002811e803f 0xa011c0050085 0x43874003800a 0x21c39b40058012)) (q (w 0x1c400c40258c8e 0xa9c0fa80788033 0x78c2b0807f0ada 0x140c1eb83e70982) (w 0x1cec3d4844f09fa 0x2541c780c90b1e 0x622013c181005e 0xe1c03b805f054a))) (q (q (w 0x108401387ae8053 0x24c28c80bf083e 0x21c14380290042 0x1c5c04a80190c8e) (w 0x1c14064802f00ee 0x2c1c386fb0e36 0xa010c023002e 0xb8430580f302de)) (q (w 0x25432785a10a0a 0x3241c7802f0e2e 0x8437d87050dde 0x1a40b040038016) (w 0xa04143885d0c8e 0x94009839c8043 0x6c270801901d6 0x2fc3b080a50132)))) (q (q (q (w 0xb7c17382e90a92 0x25401082ed0462 0xe3c3ec802f0e2e 0x1bec38d87050192) (w 0x118400180170016 0x40018015070e 0x53a001c00500ce 0x4e1c68809003e)) (q (w 0x2541eb811100f1 0x2c00340138026 0x560ab81de800f 0xd41f5812f0039) (w 0x1bec0648015012a 0x6400980bc802b 0x5ac42e80150c8e 0x1bec3778387001e))) (q (q (w 0x1c008817f01f6 0xfc06480050002 0x24001817b001a 0xe00087170016) (w 0x180010d51 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h44 h58 h59 h64 h76 h81 h92 h111 h114 h120 h123 h127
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
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2581226 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u120 Z1218 120),Z2369,(R Z3908 u107 107)⟩,⟨Z376,Z1553,(R u120 Z2795 120),Z4036⟩,⟨(R Z669 u69 69),(R Z1842 u44 44),Z3436,(R (R Z4126 u107 107) u115 115)⟩,⟨Z954,(R u120 Z2049 120),Z3670,Z954⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1312 u28 28) u58 58),Z2400,Z3950⟩,⟨(R u12 Z472 12),(R u64 Z1616 64),(R (R u120 Z2910 120) u128 128),(R Z4056 u91 91)⟩,⟨Z743,(R u101 Z1889 101),Z3498,Z4159⟩,⟨Z1038,(R (R Z2141 u44 44) u58 58),Z3724,Z1038⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1461 21),(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3972⟩,⟨(R u12 Z518 12),(R u101 (R u65 Z1698 65) 101),(R u64 Z3174 64),Z4077⟩,⟨(R u12 Z794 12),(R u101 Z1933 101),Z3566,(R u12 Z794 12)⟩,⟨(R u21 Z1082 21),(R (R (R Z2272 u76 76) u107 107) u124 124),Z3791,(R u21 Z1082 21)⟩⟩,⟨⟨(R Z188 u76 76),Z1529,(R u120 (R u114 Z2685 114) 120),Z4017⟩,⟨Z619,Z1770,Z3321,Z4100⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1985 101),Z3618,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1157 85),Z2341,Z3872,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u120 Z1224 120),Z2373,Z3913⟩,⟨Z403,Z1565,(R u127 (R u120 Z2841 120) 127),(R Z4040 u107 107)⟩,⟨Z692,Z1854,Z3447,(R Z4134 u115 115)⟩,⟨Z962,Z2055,Z3690,Z962⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1339 u89 89) u122 122),Z2439,Z3955⟩,⟨Z478,(R u92 Z1633 92),(R u57 Z2926 57),(R (R Z4062 u91 91) u124 124)⟩,⟨(R Z773 u111 111),(R u101 Z1896 101),Z3515,(R Z773 u111 111)⟩,⟨(R u21 Z1048 21),(R (R Z2164 u105 105) u122 122),Z3749,(R u21 Z1048 21)⟩⟩,⟨⟨(R u12 Z149 12),(R (R Z1496 u89 89) u125 125),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3979⟩,⟨(R u12 Z522 12),Z1730,(R (R (R Z3206 u122 122) u125 125) u128 128),Z4082⟩,⟨Z806,(R u101 Z1939 101),Z3574,Z806⟩,⟨(R u85 Z1106 85),(R u37 Z2278 37),Z3830,(R u85 Z1106 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1536,(R u37 (R u21 Z2710 21) 37),Z4021⟩,⟨(R Z644 u5 5),Z1785,Z3327,(R Z4107 u115 115)⟩,⟨(R Z906 u50 50),(R u101 Z2000 101),Z3635,(R Z906 u50 50)⟩,⟨(R u85 Z1170 85),Z2347,Z3881,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u57 Z1239 57),Z2377,Z3941⟩,⟨(R u65 Z437 65),(R u127 Z1583 127),(R u120 Z2889 120),(R Z4047 u124 124)⟩,⟨Z707,Z1867,Z3465,Z4139⟩,⟨(R Z1011 u28 28),(R u57 Z2070 57),Z3710,(R Z1011 u28 28)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1366 u28 28) u59 59),(R (R Z2482 u111 111) u128 128),Z3964⟩,⟨Z503,(R u92 Z1649 92),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4067⟩,⟨Z780,Z1905,Z3524,Z780⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2169 u122 122),Z3757,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u12 Z158 12),Z1512,(R Z2615 u59 59),Z3987⟩,⟨(R u12 Z566 12),(R u114 Z1750 114),(R u64 Z3276 64),Z4086⟩,⟨Z813,(R u37 Z1959 37),Z3604,Z813⟩,⟨(R u85 Z1110 85),(R u37 Z2291 37),Z3858,(R u85 Z1110 85)⟩⟩,⟨⟨(R Z326 u5 5),Z1540,(R u101 (R u85 Z2736 85) 101),Z4025⟩,⟨Z651,(R (R Z1815 u107 107) u115 115),Z3341,Z4112⟩,⟨(R u114 Z925 114),(R Z2035 u56 56),Z3651,(R u114 Z925 114)⟩,⟨Z1193,Z2358,Z3897,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1256,Z2383,Z3946⟩,⟨(R u12 Z463 12),(R u127 Z1599 127),(R (R u120 Z2906 120) u128 128),(R Z4052 u91 91)⟩,⟨Z723,(R u37 Z1875 37),Z3491,(R Z4152 u115 115)⟩,⟨Z1016,Z2117,Z3716,Z1016⟩⟩,⟨⟨(R u1 Z92 1),(R (R u92 (R (R Z1444 u76 76) u91 91) 92) u124 124),(R (R Z2486 u111 111) u128 128),Z3968⟩,⟨Z512,(R u37 (R u1 Z1672 1) 37),Z3158,(R Z4072 u115 115)⟩,⟨(R u12 Z784 12),(R u37 Z1910 37),Z3559,(R u12 Z784 12)⟩,⟨Z1076,(R (R Z2193 u44 44) u59 59),Z3764,Z1076⟩⟩,⟨⟨Z174,Z1519,Z2655,Z3999⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u114 Z1755 114),(R u64 (R (R Z3286 u56 56) u63 63) 64),Z4092⟩,⟨Z823,(R u37 Z1970 37),Z3611,Z823⟩,⟨(R u21 Z1130 21),Z2330,Z3863,(R u21 Z1130 21)⟩⟩,⟨⟨(R Z349 u69 69),Z1544,(R u120 (R u114 Z2791 114) 120),(R Z4031 u124 124)⟩,⟨Z663,Z1822,Z3401,Z4119⟩,⟨Z936,(R u120 Z2045 120),Z3663,Z936⟩,⟨(R Z1206 u56 56),Z2365,Z3904,(R Z1206 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u120 Z1221 120),Z2370,Z3909⟩,⟨Z379,Z1554,Z2806,Z4037⟩,⟨(R Z670 u69 69),(R Z1843 u44 44),Z3437,(R Z4128 u107 107)⟩,⟨Z956,(R u120 Z2051 120),Z3675,Z956⟩⟩,⟨⟨(R u65 Z62 65),(R (R Z1314 u28 28) u58 58),(R Z2406 u63 63),(R Z3951 u107 107)⟩,⟨(R u12 Z473 12),Z1620,(R (R u120 Z2911 120) u128 128),(R (R Z4058 u91 91) u115 115)⟩,⟨Z745,(R u101 Z1891 101),Z3500,(R Z4165 u124 124)⟩,⟨(R u21 Z1044 21),(R Z2142 u58 58),Z3742,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1475 85),(R (R u114 (R Z2589 u113 113) 114) u122 122),(R Z3974 u115 115)⟩,⟨(R u12 Z519 12),Z1712,(R Z3183 u58 58),Z4079⟩,⟨(R u12 Z795 12),(R u101 Z1936 101),Z3569,(R u12 Z795 12)⟩,⟨(R u21 Z1083 21),(R (R (R Z2273 u76 76) u107 107) u124 124),Z3792,(R u21 Z1083 21)⟩⟩,⟨⟨Z247,Z1530,(R u120 (R u114 Z2686 114) 120),(R Z4018 u91 91)⟩,⟨Z621,Z1773,Z3322,Z4103⟩,⟨Z883,(R u101 Z1987 101),Z3619,Z883⟩,⟨(R u85 Z1159 85),Z2342,Z3874,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u120 Z1226 120),Z2374,(R Z3915 u124 124)⟩,⟨Z404,Z1570,(R u120 Z2842 120),Z4041⟩,⟨Z694,Z1855,Z3449,Z4135⟩,⟨(R (R (R Z988 u81 81) u91 91) u115 115),(R u120 Z2056 120),Z3692,(R (R (R Z988 u81 81) u91 91) u115 115)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1363 u28 28) u59 59),(R u64 Z2445 64),(R Z3958 u124 124)⟩,⟨Z479,(R u92 Z1637 92),(R u57 Z2927 57),(R Z4063 u91 91)⟩,⟨(R Z775 u111 111),(R u101 Z1898 101),Z3517,(R Z775 u111 111)⟩,⟨(R u21 Z1049 21),(R (R Z2166 u105 105) u122 122),Z3752,(R u21 Z1049 21)⟩⟩,⟨⟨(R u12 Z150 12),Z1500,Z2597,Z3981⟩,⟨Z528,(R Z1735 u50 50),(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z4083 u107 107)⟩,⟨Z807,(R u101 Z1940 101),Z3578,Z807⟩,⟨(R u85 Z1107 85),(R u37 Z2284 37),Z3833,(R u85 Z1107 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1537,(R u37 (R u21 Z2716 21) 37),Z4022⟩,⟨Z645,Z1787,Z3328,Z4108⟩,⟨(R Z908 u50 50),(R Z2009 u111 111),Z3641,(R Z908 u50 50)⟩,⟨(R u85 Z1171 85),Z2348,Z3887,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u57 Z1242 57),Z2378,Z3943⟩,⟨Z459,(R u127 Z1588 127),(R u120 Z2895 120),Z4048⟩,⟨Z714,Z1868,Z3470,(R Z4148 u115 115)⟩,⟨(R Z1013 u28 28),(R u57 Z2074 57),Z3712,(R Z1013 u28 28)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1367 u59 59),(R Z2483 u111 111),(R Z3965 u91 91)⟩,⟨Z504,(R Z1656 u128 128),(R u57 Z3111 57),Z4068⟩,⟨Z781,(R u37 Z1906 37),Z3525,Z781⟩,⟨(R u85 Z1060 85),Z2181,Z3758,(R u85 Z1060 85)⟩⟩,⟨⟨(R u12 Z159 12),Z1513,(R Z2616 u59 59),Z3993⟩,⟨(R u12 Z567 12),(R u114 Z1752 114),(R u64 Z3277 64),(R Z4089 u115 115)⟩,⟨Z817,(R u37 Z1960 37),Z3606,Z817⟩,⟨(R u85 Z1111 85),(R u101 Z2311 101),Z3859,(R u85 Z1111 85)⟩⟩,⟨⟨Z331,Z1541,(R u101 (R u85 Z2742 85) 101),(R Z4027 u115 115)⟩,⟨Z654,(R (R Z1817 u107 107) u115 115),Z3384,(R Z4114 u107 107)⟩,⟨(R u114 Z927 114),(R Z2036 u56 56),Z3656,(R u114 Z927 114)⟩,⟨Z1194,Z2359,Z3900,Z1194⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1288,Z2387,Z3947⟩,⟨Z469,Z1606,(R (R u120 Z2907 120) u128 128),(R Z4053 u91 91)⟩,⟨Z724,(R u37 Z1879 37),Z3493,(R Z4156 u124 124)⟩,⟨(R u92 Z1017 92),Z2135,Z3718,(R u92 Z1017 92)⟩⟩,⟨⟨(R u1 Z101 1),(R (R u92 (R (R Z1445 u76 76) u91 91) 92) u124 124),(R Z2487 u128 128),Z3969⟩,⟨(R u12 Z513 12),(R u37 (R u1 Z1677 1) 37),(R u64 Z3161 64),Z4073⟩,⟨(R u12 Z788 12),(R u37 Z1912 37),Z3560,(R u12 Z788 12)⟩,⟨(R u21 Z1077 21),(R (R Z2194 u44 44) u59 59),Z3774,(R u21 Z1077 21)⟩⟩,⟨⟨Z177,Z1521,Z2656,(R Z4003 u115 115)⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),(R u114 Z1758 114),Z3317,(R Z4097 u124 124)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1971 37),Z3612,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1140 21),Z2335,Z3864,(R u21 Z1140 21)⟩⟩,⟨⟨(R Z352 u69 69),Z1545,(R u120 (R u114 Z2792 114) 120),Z4032⟩,⟨(R Z665 u69 69),Z1831,Z3408,(R Z4121 u124 124)⟩,⟨Z941,Z2046,Z3665,Z941⟩,⟨(R u120 Z1215 120),Z2366,Z3905,(R u120 Z1215 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1222,Z2371,(R Z3911 u115 115)⟩,⟨Z400,Z1558,(R (R Z2830 u56 56) u63 63),Z4038⟩,⟨Z671,(R Z1844 u44 44),Z3439,(R (R Z4130 u107 107) u124 124)⟩,⟨Z959,Z2052,Z3679,Z959⟩⟩,⟨⟨(R u65 Z63 65),(R u92 Z1325 92),Z2435,Z3952⟩,⟨(R u12 Z474 12),(R u64 Z1626 64),(R u57 Z2924 57),(R Z4059 u91 91)⟩,⟨Z747,(R u101 Z1892 101),Z3505,Z747⟩,⟨(R u21 Z1045 21),(R (R Z2143 u44 44) u58 58),Z3745,(R u21 Z1045 21)⟩⟩,⟨⟨Z141,(R u85 Z1481 85),(R u114 (R Z2590 u113 113) 114),Z3976⟩,⟨(R u12 Z520 12),Z1723,Z3204,Z4080⟩,⟨(R u12 Z796 12),(R u101 Z1937 101),Z3570,(R u12 Z796 12)⟩,⟨(R u85 Z1103 85),(R (R (R Z2274 u76 76) u107 107) u124 124),Z3823,(R u85 Z1103 85)⟩⟩,⟨⟨Z287,Z1532,(R u114 Z2689 114),Z4019⟩,⟨Z622,Z1774,Z3323,(R Z4104 u107 107)⟩,⟨Z894,(R u101 Z1996 101),Z3620,Z894⟩,⟨(R u85 Z1166 85),Z2345,Z3875,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u120 Z1227 120),Z2375,Z3916⟩,⟨Z405,(R Z1577 u63 63),(R u127 Z2852 127),(R Z4043 u115 115)⟩,⟨Z696,Z1857,Z3452,Z4136⟩,⟨Z989,(R u120 Z2057 120),Z3707,Z989⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1364 u28 28) u59 59),(R Z2457 u44 44),Z3959⟩,⟨Z492,(R u92 Z1638 92),(R u57 Z2928 57),Z4065⟩,⟨Z777,(R u101 Z1901 101),Z3521,Z777⟩,⟨(R u21 Z1052 21),(R (R Z2167 u105 105) u122 122),Z3754,(R u21 Z1052 21)⟩⟩,⟨⟨(R u12 Z155 12),Z1507,Z2604,Z3983⟩,⟨Z531,(R Z1737 u50 50),(R (R Z3210 u122 122) u128 128),(R Z4084 u107 107)⟩,⟨Z811,(R u101 Z1941 101),Z3579,Z811⟩,⟨(R u85 Z1108 85),(R u37 Z2287 37),Z3835,(R u85 Z1108 85)⟩⟩,⟨⟨Z308,Z1538,(R u37 (R u21 Z2719 21) 37),Z4023⟩,⟨Z647,Z1788,Z3331,Z4109⟩,⟨(R u114 Z922 114),Z2011,Z3644,(R u114 Z922 114)⟩,⟨Z1182,Z2353,Z3888,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z1248 57),Z2379,Z3944⟩,⟨(R u12 Z460 12),(R u127 Z1589 127),(R u120 Z2897 120),(R Z4050 u91 91)⟩,⟨Z720,Z1870,Z3475,(R Z4149 u115 115)⟩,⟨(R Z1014 u28 28),(R u57 Z2076 57),Z3713,(R Z1014 u28 28)⟩⟩,⟨⟨Z88,(R u92 Z1431 92),(R (R Z2484 u111 111) u128 128),Z3966⟩,⟨Z505,Z1659,(R u57 Z3112 57),(R Z4069 u107 107)⟩,⟨(R u12 Z782 12),(R u37 Z1907 37),Z3543,(R u12 Z782 12)⟩,⟨(R u85 Z1064 85),Z2188,Z3762,(R u85 Z1064 85)⟩⟩,⟨⟨Z160,Z1517,(R Z2618 u59 59),Z3995⟩,⟨(R (R u12 Z587 12) u44 44),Z1753,(R u64 Z3280 64),(R Z4090 u115 115)⟩,⟨Z818,(R u37 Z1961 37),Z3608,Z818⟩,⟨(R u85 Z1112 85),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3861,(R u85 Z1112 85)⟩⟩,⟨⟨Z334,Z1542,Z2753,Z4028⟩,⟨Z656,Z1818,Z3388,Z4115⟩,⟨(R u114 Z929 114),Z2042,Z3658,(R u114 Z929 114)⟩,⟨Z1196,Z2361,(R Z3902 u91 91),Z1196⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1310 u28 28) u58 58),Z2389,Z3948⟩,⟨(R u12 Z470 12),Z1609,(R u120 Z2908 120),(R Z4054 u91 91)⟩,⟨Z734,(R u37 Z1885 37),Z3495,(R Z4157 u124 124)⟩,⟨Z1027,(R (R Z2138 u44 44) u58 58),Z3721,Z1027⟩⟩,⟨⟨(R u1 Z103 1),(R (R u92 (R Z1446 u76 76) 92) u124 124),(R Z2511 u50 50),Z3970⟩,⟨(R u12 Z515 12),(R u37 (R u1 Z1678 1) 37),(R u64 Z3162 64),Z4074⟩,⟨(R u12 Z789 12),Z1931,Z3563,(R u12 Z789 12)⟩,⟨(R u21 Z1078 21),(R (R Z2195 u44 44) u59 59),Z3784,(R u21 Z1078 21)⟩⟩,⟨⟨Z180,Z1524,Z2657,(R Z4011 u124 124)⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),Z1760,Z3318,(R Z4098 u124 124)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1972 37),Z3613,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1144 21),Z2336,Z3866,(R u21 Z1144 21)⟩⟩,⟨⟨Z354,Z1546,(R u120 Z2793 120),(R Z4034 u91 91)⟩,⟨(R Z666 u69 69),(R Z1839 u44 44),Z3432,Z4122⟩,⟨Z944,(R u120 Z2047 120),Z3666,Z944⟩,⟨Z1216,Z2367,Z3906,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u120 Z1223 120),Z2372,Z3912⟩,⟨Z402,Z1559,(R u127 (R u120 Z2840 120) 127),Z4039⟩,⟨Z681,Z1851,Z3443,(R Z4131 u107 107)⟩,⟨Z960,(R u120 Z2054 120),Z3689,Z960⟩⟩,⟨⟨(R u65 Z64 65),(R u92 Z1328 92),(R u64 Z2438 64),(R Z3954 u115 115)⟩,⟨(R u12 Z475 12),(R Z1627 u28 28),(R u57 Z2925 57),(R Z4060 u91 91)⟩,⟨Z749,(R u101 Z1895 101),Z3512,Z749⟩,⟨(R u21 Z1046 21),Z2154,Z3746,(R u21 Z1046 21)⟩⟩,⟨⟨(R u12 Z146 12),(R u85 Z1487 85),(R (R u114 (R Z2591 u113 113) 114) u122 122),(R Z3978 u124 124)⟩,⟨(R u12 Z521 12),Z1727,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4081⟩,⟨Z801,(R u101 Z1938 101),Z3572,Z801⟩,⟨(R u85 Z1104 85),Z2276,Z3825,(R u85 Z1104 85)⟩⟩,⟨⟨Z290,Z1533,(R u120 Z2692 120),Z4020⟩,⟨(R Z642 u5 5),Z1782,Z3325,Z4105⟩,⟨Z897,(R u101 Z1997 101),Z3632,Z897⟩,⟨(R u85 Z1169 85),Z2346,Z3876,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z1228 120),Z2376,Z3940⟩,⟨Z429,(R Z1579 u63 63),(R u120 Z2888 120),Z4044⟩,⟨Z697,Z1865,Z3458,(R Z4138 u124 124)⟩,⟨Z999,(R u57 Z2067 57),Z3708,Z999⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1365 u28 28) u59 59),Z2476,Z3963⟩,⟨Z495,(R u92 Z1643 92),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4066⟩,⟨(R u12 Z778 12),(R u101 (R Z1904 u69 69) 101),Z3522,(R u12 Z778 12)⟩,⟨(R u21 Z1057 21),(R (R Z2168 u105 105) u122 122),Z3756,(R u21 Z1057 21)⟩⟩,⟨⟨(R u12 Z156 12),Z1511,Z2610,(R Z3985 u91 91)⟩,⟨Z532,Z1749,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z4085⟩,⟨Z812,Z1957,Z3603,Z812⟩,⟨(R u85 Z1109 85),(R u37 Z2290 37),Z3854,(R u85 Z1109 85)⟩⟩,⟨⟨(R Z323 u5 5),Z1539,(R u37 (R u21 Z2720 21) 37),(R Z4024 u107 107)⟩,⟨Z648,Z1798,Z3339,(R Z4111 u124 124)⟩,⟨(R u114 Z924 114),Z2016,Z3649,(R u114 Z924 114)⟩,⟨Z1187,Z2356,Z3892,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z1251 57),Z2381,(R Z3945 u91 91)⟩,⟨(R u12 Z462 12),(R u127 Z1595 127),(R u120 Z2898 120),(R Z4051 u91 91)⟩,⟨Z721,(R u37 Z1873 37),Z3489,(R (R Z4151 u115 115) u124 124)⟩,⟨(R Z1015 u28 28),(R u57 Z2080 57),Z3715,(R Z1015 u28 28)⟩⟩,⟨⟨(R u1 Z91 1),(R (R u92 (R Z1442 u91 91) 92) u124 124),(R (R Z2485 u111 111) u128 128),Z3967⟩,⟨(R Z506 u76 76),(R u37 (R u1 Z1666 1) 37),(R Z3129 u63 63),Z4070⟩,⟨(R u12 Z783 12),(R u37 Z1909 37),Z3551,(R u12 Z783 12)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R Z2191 u44 44) u59 59),Z3763,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨(R u12 Z161 12),Z1518,Z2647,(R Z3997 u107 107)⟩,⟨(R (R (R u12 Z588 12) u28 28) u44 44),(R u114 Z1754 114),(R u64 Z3283 64),Z4091⟩,⟨Z819,(R u37 Z1969 37),Z3610,Z819⟩,⟨Z1129,Z2329,Z3862,Z1129⟩⟩,⟨⟨(R Z347 u69 69),Z1543,(R u120 (R u114 Z2790 114) 120),Z4029⟩,⟨Z660,Z1819,Z3399,(R Z4117 u115 115)⟩,⟨(R Z930 u81 81),(R u120 Z2043 120),Z3661,(R Z930 u81 81)⟩,⟨Z1199,Z2362,Z3903,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1311 u28 28) u58 58),Z2395,Z3949⟩,⟨(R u12 Z471 12),(R u64 Z1610 64),(R (R u120 Z2909 120) u128 128),(R (R Z4055 u91 91) u107 107)⟩,⟨Z740,(R u37 (R Z1888 u5 5) 37),Z3496,Z4158⟩,⟨(R u92 Z1029 92),(R (R Z2140 u44 44) u58 58),Z3722,(R u92 Z1029 92)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1449 21),(R u114 Z2586 114),(R Z3971 u107 107)⟩,⟨(R u12 Z516 12),(R u101 (R u65 Z1692 65) 101),(R u64 Z3173 64),(R Z4076 u124 124)⟩,⟨(R u12 Z790 12),(R u101 Z1932 101),Z3564,(R u12 Z790 12)⟩,⟨(R u21 Z1081 21),Z2260,Z3789,(R u21 Z1081 21)⟩⟩,⟨⟨Z186,Z1527,Z2667,Z4013⟩,⟨Z618,Z1765,Z3319,Z4099⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1973 37),Z3614,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1154,Z2340,Z3868,Z1154⟩⟩,⟨⟨Z375,Z1547,(R u120 Z2794 120),Z4035⟩,⟨(R Z668 u69 69),(R Z1840 u44 44),Z3433,(R Z4124 u107 107)⟩,⟨Z945,Z2048,Z3668,Z945⟩,⟨(R u120 Z1217 120),Z2368,Z3907,(R u120 Z1217 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
