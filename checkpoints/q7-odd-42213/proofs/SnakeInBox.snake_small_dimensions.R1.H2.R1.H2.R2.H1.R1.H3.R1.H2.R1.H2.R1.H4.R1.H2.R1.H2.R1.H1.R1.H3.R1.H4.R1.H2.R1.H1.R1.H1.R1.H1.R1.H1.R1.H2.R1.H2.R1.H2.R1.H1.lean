import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2691909 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 86871082516496) (lf 57349) (lf 57349)) (lf 4094042157) (lf 47833655336967) (lf 60480052543558)) (node (node (lf 94567664820356) (lf 136353669906516) (lf 94567664820356) (lf 94567664820356)) (lf 132504104607913) (lf 495439944778039310) (lf 7584211047)) (node (lf 963870385950048390) (lf 136901614297257) (lf 46734747664404) (lf 2056315)) (node (lf 95119098552453) (lf 4228243487) (lf 105181121531399715726983244) (lf 3162391))) (node (node (node (lf 9463472261) (lf 1835104) (lf 9463472261) (lf 9463472261)) (lf 8707709976289488437388) (lf 1035941177416278150) (lf 136904835916005)) (node (lf 7674638256168252850312) (lf 12282388627) (lf 62128917192783) (lf 62129856946225)) (node (lf 4093911053) (lf 16845873339) (lf 5839044630) (lf 563017030879117372)) (node (lf 56628540153895) (lf 292768064666468384) (lf 123710025162911) (lf 3162411))) (node (node (node (lf 4764917767) (lf 126455112319016) (lf 4764917767) (lf 4764917767)) (lf 16040583343) (lf 14027399305) (lf 132506789159081)) (node (lf 1220629) (lf 103915996881045) (lf 132506252353743) (lf 8892402629997261095088)) (node (lf 8191210140627843072142) (lf 4362575917) (lf 16711950537) (lf 8255299647)) (node (lf 819750800968704134) (lf 9445602264933595545776) (lf 17248821471) (lf 3342661))) (node (node (node (lf 40134925950983) (lf 116561118134336) (lf 40134925950983) (lf 40134925950983)) (lf 62126769446929) (lf 3984911095072614285324) (lf 13429788193594314162220)) (node (lf 47832446984211) (lf 105015777091735) (lf 6107603027) (lf 2056403)) (node (lf 123708011454609) (lf 1135012671898730668) (lf 53332555817045) (lf 1157563659344150720)) (node (lf 128105521160329) (lf 11953940561512800755716) (lf 59930162274341) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 109960827043856) (lf 1106053) (lf 1106053)) (lf 7315365933) (lf 12027664488512367419398) (lf 131407277777095)) (node (node (lf 113810124972175) (lf 138552827412566) (lf 113810124972175) (lf 113810124972175)) (lf 8855301943827497320592) (lf 14027448463) (lf 7449927759)) (node (lf 120409073901723) (lf 136902151184553) (lf 14295916693) (lf 1007707)) (node (lf 125905424130181) (lf 106115691372719) (lf 123709890928845) (lf 3293463))) (node (node (node (lf 10000375941) (lf 2031736) (lf 10000375941) (lf 10000375941)) (lf 7449485359) (lf 44535120453641) (lf 132506789404873)) (node (lf 1812127763) (lf 32988906012708) (lf 44535388905489) (lf 62129789829168)) (node (lf 414364152811913228) (lf 16845856923) (lf 14430036119) (lf 141304224768189)) (node (lf 10846928735012546469894) (lf 35738154827808) (lf 1008928926708973774) (lf 3309867))) (node (node (node (lf 11208302727) (lf 109963242962996) (lf 11208302727) (lf 11208302727)) (lf 35737416622121) (lf 181425459019852) (lf 9150666052578913616040)) (node (lf 3556941829) (lf 846776247694688404) (lf 132506252353741) (lf 1007715)) (node (lf 6509830175) (lf 68723570810925) (lf 136354475966664) (lf 901182)) (node (lf 26940786663461) (lf 9445602263833815416992) (lf 15101304993) (lf 3293511))) (node (node (node (lf 9740205138888510980100) (lf 126456722931776) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 97318524493969) (lf 14832738501) (lf 132507057823917)) (node (lf 47832446984199) (lf 105015642742935) (lf 14430150867) (lf 1728691)) (node (lf 29140078370853) (lf 4362592315) (lf 6241869909) (lf 3187075)) (node (lf 8560118005452542083208) (lf 117111478853765) (lf 59380406452260) (lf 3178861)))) (node (node (node (node (lf 1089541) (lf 1294366) (lf 1089541) (lf 1089541)) (lf 11879686285) (lf 113812943986823) (lf 131407143297191)) (node (node (lf 927837190414786694) (lf 126459138850916) (lf 927837190414786694) (lf 927837190414786694)) (lf 3557187603) (lf 16040845519) (lf 132507192058031)) (node (lf 119859250970779) (lf 1116998273120764072) (lf 14295802005) (lf 16846119099)) (node (lf 810742502202318980) (lf 105015642808479) (lf 1008927827197329612) (lf 3227941))) (node (node (node (lf 13221666949) (lf 109961766567966) (lf 13221666949) (lf 13221666949)) (lf 11879702695) (lf 43985364631560) (lf 128108608430249)) (node (lf 10403094675) (lf 32988905898004) (lf 53331750363153) (lf 132507192107241)) (node (lf 34636696870935) (lf 4362575931) (lf 14430150857) (lf 141304224653501)) (node (lf 96218610196615) (lf 106115691323553) (lf 1843297) (lf 3211583))) (node (node (node (lf 13355835527) (lf 105565330604086) (lf 13355835527) (lf 13355835527)) (lf 35737416605737) (lf 14631420108) (lf 62129722662957)) (node (lf 117110136283283) (lf 34638307581975) (lf 123709085524113) (lf 811059)) (node (lf 4362346513) (lf 139101174472891) (lf 14832853203) (lf 141304224686305)) (node (lf 26391030824968) (lf 42336097181701) (lf 9445746397716005126304) (lf 3244363))) (node (node (node (lf 92918464454789) (lf 116561655005256) (lf 92918464454789) (lf 92918464454789)) (lf 132503030849681) (lf 15906480269) (lf 139104127590605)) (node (lf 118208171532435) (lf 9076626847213796245654) (lf 14430134419) (lf 16712130743)) (node (lf 55528088969221) (lf 4362592303) (lf 6510321749) (lf 3252619)) (node (lf 483373) (lf 125908377182341) (lf 1062977070778040516) (lf 3244399)))) (node (node (node (node (lf 2483200005) (lf 1572928) (lf 2483200005) (lf 2483200005)) (lf 15906218149) (lf 118211393151111) (lf 9076843046387410583718)) (node (node (lf 6493974569610265067656) (lf 138553901154406) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12282405043) (lf 1712209) (lf 131957436039342)) (node (lf 6241345557) (lf 8254906427) (lf 47834326425623) (lf 68726792364093)) (node (lf 30239724216359) (lf 1581121) (lf 1135030266232471756) (lf 3211559))) (node (node (node (lf 1543577607) (lf 109962437656616) (lf 1543577607) (lf 1543577607)) (lf 12819226791) (lf 114912455614601) (lf 136904835899561)) (node (lf 14161207443) (lf 103915996995733) (lf 101553901283135817486237712) (lf 132507057856689)) (node (lf 7010483411371519295630) (lf 8389107771) (lf 16711868617) (lf 1153060609606910140)) (node (lf 127004935774343) (lf 106115557105825) (lf 6510215200) (lf 3350935))) (node (node (node (lf 7305658333200028598407) (lf 125356540198966) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62126769446957) (lf 7315529805) (lf 68726792429645)) (node (lf 116560313360516) (lf 34088551759894) (lf 8265082710607389065360) (lf 2023651)) (node (lf 10625756967207516225552) (lf 139101174472877) (lf 14698569883) (lf 141303956250817)) (node (lf 101716705222821) (lf 55531042086981) (lf 15504023779) (lf 3178833))) (node (node (node (lf 900799099506311300) (lf 138551887888456) (lf 900799099506311300) (lf 900799099506311300)) (lf 106114751766673) (lf 7449747535) (lf 1080994217999302828)) (node (lf 118209782210711) (lf 101717107974313) (lf 51132995624981) (lf 1117028512710705334)) (node (lf 10773132750418941878276) (lf 4228341791) (lf 68725718556749) (lf 3326211)) (node (lf 1532079) (lf 1630279) (lf 1062977070777794724) (lf 3252619))))) (node (node (node (node (node (lf 155653) (lf 92368640737296) (lf 155653) (lf 155653)) (lf 7315267629) (lf 56629748359175) (lf 60480052543526)) (node (node (lf 112161729912964) (lf 138552693194836) (lf 112161729912964) (lf 112161729912964)) (lf 132504104607889) (lf 14027448519) (lf 62129856897071)) (node (lf 1269787) (lf 106115288703145) (lf 50583239688212) (lf 1024123)) (node (lf 125905692598437) (lf 96111964126363120197550110) (lf 123709890978005) (lf 3211543))) (node (node (node (lf 10000343173) (lf 1867876) (lf 10000343173) (lf 10000343173)) (lf 1433647) (lf 1035945575865442438) (lf 128108608659657)) (node (lf 7674638256168252833928) (lf 837769598330101906) (lf 53331750412305) (lf 62129856716849)) (node (lf 6241624097) (lf 12819325083) (lf 14430134471) (lf 68726725247036)) (node (lf 56627600613383) (lf 35738289143856) (lf 123710025097375) (lf 3195179))) (node (node (node (lf 4765048839) (lf 131952670539816) (lf 4765048839) (lf 4765048839)) (lf 16040452239) (lf 8560226109437932765320) (lf 8855486620552901755048)) (node (lf 3556941843) (lf 846777897163571364) (lf 123709085573265) (lf 9445818464107209818288)) (node (lf 8191210140077751713934) (lf 68723839311917) (lf 123159665344712) (lf 999534)) (node (lf 1035923583082487942) (lf 9445602264933595545760) (lf 15101321377) (lf 3162439))) (node (node (node (lf 22541129293829) (lf 117660629778496) (lf 22541129293829) (lf 22541129293829)) (lf 91880723694654925561987088) (lf 14027432133) (lf 13429788191944442740780)) (node (lf 30238650327047) (lf 101717107859607) (lf 5704933395) (lf 2056371)) (node (lf 123156108132496) (lf 1135012671898681516) (lf 68725987057755) (lf 1157563658807279808)) (node (lf 6789194545579406164104) (lf 11953940565911115702276) (lf 59380406698052) (lf 3228003)))) (node (node (node (node (lf 1204357) (lf 116557896908816) (lf 1204357) (lf 1204357)) (lf 7315234829) (lf 12027736546106405347334) (lf 131407277777063)) (node (node (lf 113811198713999) (lf 125359358771296) (lf 113811198713999) (lf 113811198713999)) (lf 1466419) (lf 14966972615) (lf 7449927727)) (node (lf 120409073868947) (lf 864792845495992488) (lf 117112149942421) (lf 1007675)) (node (lf 99517413499013) (lf 106115691372703) (lf 139103322218709) (lf 3326231))) (node (node (node (lf 11074117765) (lf 2064508) (lf 11074117765) (lf 11074117765)) (lf 4228243495) (lf 44535120437257) (lf 132506789404841)) (node (lf 3422740499) (lf 32988906012692) (lf 62128917192781) (lf 508967238280806448)) (node (lf 1302559) (lf 9224227824150620029082) (lf 118211661586583) (lf 139105067180253)) (node (lf 10847144907794660253702) (lf 106115691421881) (lf 1008928926708973726) (lf 3326251))) (node (node (node (lf 13355786375) (lf 125356405981236) (lf 13355786375) (lf 13355786375)) (lf 26941189333009) (lf 1695949) (lf 1941613)) (node (lf 5704425477) (lf 846777897163456660) (lf 123709085556881) (lf 1007699)) (node (lf 35736342749201) (lf 8389107765) (lf 6241869907) (lf 141304224751857)) (node (lf 26391030841380) (lf 1613893) (lf 17248821457) (lf 3342663))) (node (node (node (lf 92918464454791) (lf 131954281152576) (lf 92918464454791) (lf 92918464454791)) (lf 132503030849705) (lf 15906480325) (lf 139104396091597)) (node (lf 10256632915856606773254) (lf 7010591510958326464662) (lf 14698586323) (lf 1126035161941164210)) (node (lf 55528357437477) (lf 35738356211759) (lf 8389369947) (lf 3195139)) (node (lf 8560118009301034123400) (lf 125907571875973) (lf 130307766132901) (lf 3309933)))) (node (node (node (node (lf 1409359877) (lf 1376296) (lf 1409359877) (lf 1409359877)) (lf 15906250925) (lf 127008023060679) (lf 9076870068535266394310)) (node (node (lf 927837191354310790) (lf 131956697071716) (lf 927837191354310790) (lf 927837191354310790)) (lf 3959873587) (lf 14966972559) (lf 132507191861423)) (node (lf 119859250946194) (lf 1531963) (lf 121510330671253) (lf 138555311210682)) (node (lf 1026915284316102788) (lf 864796144299327662) (lf 1135030266232520916) (lf 3309861))) (node (node (node (lf 13221798021) (lf 117658348077086) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 43985364615176) (lf 136905372803301)) (node (lf 12013707411) (lf 101716973740197) (lf 62127843385361) (lf 132507192107217)) (node (lf 279240771163602958) (lf 68723839311931) (lf 16711868629) (lf 141304224522429)) (node (lf 127005338443943) (lf 141300197744817) (lf 53332555735073) (lf 3277119))) (node (node (node (lf 11208417415) (lf 116560447045686) (lf 11208417415) (lf 11208417415)) (lf 26941055115281) (lf 1679437) (lf 68727060930637)) (node (lf 117110136283269) (lf 34088551858214) (lf 132505178546321) (lf 679987)) (node (lf 6509830161) (lf 139100906021045) (lf 16846135515) (lf 141304224686273)) (node (lf 101716168335525) (lf 55531042054213) (lf 1859683) (lf 3260747))) (node (node (node (lf 110510650499205) (lf 125357748158536) (lf 110510650499205) (lf 110510650499205)) (lf 106114751766697) (lf 8707854109071898083468) (lf 139104127590573)) (node (lf 118209782145171) (lf 9076653869361651826838) (lf 14698569875) (lf 16577781975)) (node (lf 29140078338053) (lf 4362592287) (lf 68725987057741) (lf 3260675)) (node (lf 163831125229612) (lf 954875284611965060) (lf 1062977070778040484) (lf 3285391)))) (node (node (node (node (lf 4630683653) (lf 1638472) (lf 4630683653) (lf 4630683653)) (lf 12684992653) (lf 127007486173319) (lf 9076870068535266164902)) (node (node (lf 7674566190327676371080) (lf 136355548954736) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550840499) (lf 53331750412361) (lf 131407076245678)) (node (lf 2214764557) (lf 4501284810151336230938) (lf 5839142982) (lf 68727664902236)) (node (lf 25841275035655) (lf 35738356260913) (lf 123710025195735) (lf 3227943))) (node (node (node (lf 2617319431) (lf 116559507521576) (lf 2617319431) (lf 2617319431)) (lf 11745419407) (lf 13490512009) (lf 128108474212521)) (node (lf 12013756563) (lf 103916265447589) (lf 101553901350691461298487312) (lf 132507057660081)) (node (lf 8191075032088930599054) (lf 35738221977645) (lf 15101239497) (lf 1153060609606779068)) (node (lf 127005875364007) (lf 141300197728417) (lf 53332488618016) (lf 3178821))) (node (node (node (lf 1122313) (lf 131953610063926) (lf 1122313) (lf 1122313)) (lf 35737416572945) (lf 6241755205) (lf 68726792429613)) (node (lf 1237015) (lf 101717107957927) (lf 8855378520966094717072) (lf 2023635)) (node (lf 106113677910161) (lf 139100905971885) (lf 16846119067) (lf 141303956119745)) (node (lf 101716168319113) (lf 46734412128261) (lf 15436906723) (lf 3211601))) (node (node (node (lf 900812293645844612) (lf 123159530176596) (lf 900812293645844612) (lf 900812293645844612)) (lf 132504104607917) (lf 7449731143) (lf 1135039063399170220)) (node (lf 118209782145159) (lf 136901614297269) (lf 51132995510293) (lf 2039929)) (node (lf 10773348923201055662084) (lf 34638307647519) (lf 6241820749) (lf 3350935)) (node (lf 12483674284) (lf 47834058006599) (lf 1892455) (lf 3187075))))) (node (node (node (node (node (lf 155655) (lf 98965710602256) (lf 155655) (lf 155655)) (lf 4094009381) (lf 56630687948871) (lf 56631426072614)) (node (node (lf 87420906365063) (lf 123159664394326) (lf 87420906365063) (lf 87420906365063)) (lf 8855301943827497320616) (lf 14966989007) (lf 7584211023)) (node (lf 6107160603) (lf 136902151184565) (lf 14832804051) (lf 8389615707)) (node (lf 99517145063557) (lf 106115691405495) (lf 139103322218715) (lf 3227927))) (node (node (node (lf 11074084997) (lf 1884262) (lf 11074084997) (lf 11074084997)) (lf 3288719399) (lf 1646665) (lf 128108608659625)) (node (lf 1204243) (lf 1482805) (lf 53331750395977) (lf 62129722499121)) (node (lf 6241624085) (lf 16845889723) (lf 14430134423) (lf 141304224768237)) (node (lf 56628540203047) (lf 35738289143840) (lf 122610245099679) (lf 3244331))) (node (node (node (lf 9597689991) (lf 138549740404776) (lf 9597689991) (lf 9597689991)) (lf 8781505959783715618958) (lf 647245) (lf 9150634525732254580904)) (node (lf 5704425491) (lf 846777897163571348) (lf 132505178595473) (lf 9445818464106941382832)) (node (lf 1318945) (lf 8389140541) (lf 136353804878024) (lf 8188182590)) (node (lf 1035927981531652230) (lf 9445602264933595480224) (lf 15101305041) (lf 3211591))) (node (node (node (lf 40134925950981) (lf 123158187999296) (lf 40134925950981) (lf 40134925950981)) (lf 91882494649641645491191824) (lf 14832771277) (lf 139104396091621)) (node (lf 47830836371463) (lf 105015642841255) (lf 6107619411) (lf 1859795)) (node (lf 123158188531870) (lf 1564735) (lf 6510321755) (lf 1157561459784024256)) (node (lf 8560118009301034123428) (lf 125907840344261) (lf 59380406698020) (lf 3309923)))) (node (node (node (node (lf 1204359) (lf 125353990062096) (lf 1204359) (lf 1204359)) (lf 11879686309) (lf 12027736550504854511622) (lf 128108608413863)) (node (node (lf 96217938911367) (lf 126458870415456) (lf 96217938911367) (lf 96217938911367)) (lf 3691421747) (lf 16040714439) (lf 13503521126143398363182)) (node (lf 102265185853586) (lf 1116994424628740264) (lf 14832804037) (lf 16980599003)) (node (lf 125906229502117) (lf 106115691307167) (lf 139103322218701) (lf 3211553))) (node (node (node (lf 13221601413) (lf 92369580261406) (lf 13221601413) (lf 13221601413)) (lf 7449468967) (lf 43985364631620) (lf 136904835915977)) (node (lf 5570224147) (lf 29140413874196) (lf 53331750395921) (lf 62129789599792)) (node (lf 34636831121435) (lf 1548349) (lf 9076798001593970114710) (lf 139105067180221)) (node (lf 10847144912193109417990) (lf 106115691421857) (lf 1008928926440472734) (lf 3178801))) (node (node (node (lf 10134610055) (lf 126455917625396) (lf 10134610055) (lf 10134610055)) (lf 62125695688745) (lf 1794253) (lf 68727060930661)) (node (lf 5704687637) (lf 1499191) (lf 132505178579089) (lf 1007667)) (node (lf 53328528793617) (lf 8389107757) (lf 8255152219) (lf 141304224751841)) (node (lf 22542538801160) (lf 46734412161093) (lf 15101206689) (lf 3162443))) (node (node (node (lf 110510650499207) (lf 136352327729216) (lf 110510650499207) (lf 110510650499207)) (lf 106114751783057) (lf 13758931085) (lf 139104396091565)) (node (lf 10256777031044682629126) (lf 9076653869361651925158) (lf 14295916691) (lf 16712130791)) (node (lf 29139809902597) (lf 35738356211743) (lf 53332555767885) (lf 3219847)) (node (lf 8560118009301034107016) (lf 125908377247941) (lf 128108474179749) (lf 3342701)))) (node (node (node (node (lf 2483101701) (lf 1474612) (lf 2483101701) (lf 2483101701)) (lf 12684992677) (lf 127007083520135) (lf 9076870068535266394278)) (node (node (lf 1187857) (lf 138553766936676) (lf 1187857) (lf 1187857)) (lf 3691405331) (lf 16040714383) (lf 131407143362735)) (node (lf 2214813717) (lf 4228358203) (lf 990909030104334484) (lf 2072701)) (node (lf 1026919682631049348) (lf 864796144299262110) (lf 1135030266232520908) (lf 3326245))) (node (node (node (lf 7231862348606289805445) (lf 100066832859176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702671) (lf 114912455614661) (lf 132506789388489)) (node (lf 14161191059) (lf 101716973740181) (lf 62128917192721) (lf 141303419363505)) (node (lf 88521357582479) (lf 4094124085) (lf 15101255881) (lf 139104127525053)) (node (lf 100616656707719) (lf 141300197744801) (lf 6510313552) (lf 3309887))) (node (node (node (lf 13355901063) (lf 117659958689846) (lf 13355901063) (lf 13355901063)) (lf 62125695672361) (lf 5436448837) (lf 68727060930605)) (node (lf 116558232961156) (lf 34088551858198) (lf 132506252353681) (lf 67076786634802)) (node (lf 6510092321) (lf 106115557138605) (lf 14832853147) (lf 141304224555201)) (node (lf 92919941079177) (lf 46734143692805) (lf 6913040483) (lf 3293515))) (node (node (node (lf 110512261111941) (lf 131954818023496) (lf 110512261111941) (lf 110512261111941)) (lf 97318390276241) (lf 1695823) (lf 130307497500845)) (node (lf 100615985488007) (lf 9076653868811560468630) (lf 981902380739747986) (lf 16577781943)) (node (lf 55528894341157) (lf 34638576148511) (lf 6510321741) (lf 3293443)) (node (lf 1433773) (lf 1026932878649892996) (lf 1044961022799544484) (lf 3309935)))) (node (node (node (node (lf 4630814725) (lf 1736788) (lf 4630814725) (lf 4630814725)) (lf 15906349229) (lf 127008023044231) (lf 9076870067985174806694)) (node (node (lf 7674638247921714299016) (lf 138554572243056) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12148170899) (lf 62127843434569) (lf 1974385)) (node (lf 4093911061) (lf 12819341499) (lf 5839142934) (lf 68727664902204)) (node (lf 56628003282983) (lf 35738356260897) (lf 123710025195679) (lf 3309863))) (node (node (node (lf 4764803079) (lf 117659019165736) (lf 4764803079) (lf 4764803079)) (lf 16040452263) (lf 14027399365) (lf 136905372803273)) (node (lf 14161240211) (lf 103916265447573) (lf 132505178595529) (lf 9445818464107210014928)) (node (lf 8191210140627843104918) (lf 4362575925) (lf 16711950549) (lf 1139548160517701820)) (node (lf 127005338427527) (lf 141300197695665) (lf 15101321437) (lf 3227973))) (node (node (node (lf 22541129293831) (lf 138550679928886) (lf 22541129293831) (lf 22541129293831)) (lf 62126769446953) (lf 7315497029) (lf 68726792233005)) (node (lf 30238650327059) (lf 101717107957911) (lf 1728595) (lf 2023603)) (node (lf 123705863954577) (lf 864795044787683500) (lf 9224371956933029675162) (lf 141303419248833)) (node (lf 128105521160357) (lf 55531042021381) (lf 1876069) (lf 3342673))) (node (node (node (lf 5167521805) (lf 126458065109076) (lf 5167521805) (lf 5167521805)) (lf 132503030833297) (lf 5302181903) (lf 1135037413527748780)) (node (lf 819742003734659206) (lf 106115288719529) (lf 50583239802948) (lf 17249018041)) (node (lf 10773348927599370608644) (lf 4228309039) (lf 8389369941) (lf 3211529)) (node (lf 1417261) (lf 56630151028807) (lf 61029808365639) (lf 3219847))))) (node (node (node (node (node (lf 141838207991812) (lf 105562780467216) (lf 141838207991812) (lf 141838207991812)) (lf 7315234853) (lf 56630687883271) (lf 60480052314150)) (node (node (lf 96217938927759) (lf 126458199326806) (lf 96217938927759) (lf 96217938927759)) (lf 8855234388183685070992) (lf 16040730831) (lf 7584210991)) (node (lf 120407194820755) (lf 136901614280873) (lf 14295916741) (lf 8389615675)) (node (lf 125906229469349) (lf 106115691405471) (lf 139103053766869) (lf 3277079))) (node (node (node (lf 13221568645) (lf 1966192) (lf 13221568645) (lf 13221568645)) (lf 4228259887) (lf 40136939708425) (lf 136905372803303)) (node (lf 1543675923) (lf 33538661720085) (lf 62127843418185) (lf 62129789829200)) (node (lf 270233571573268492) (lf 12550824091) (lf 14967038151) (lf 141304224768221)) (node (lf 56628540137479) (lf 35738289045536) (lf 122609976598687) (lf 3260715))) (node (node (node (lf 10134560903) (lf 105565196386356) (lf 10134560903) (lf 10134560903)) (lf 1450033) (lf 745551) (lf 9150666052579047833768)) (node (lf 46732801122323) (lf 828761849185206420) (lf 132505178579145) (lf 9445818463007429755056)) (node (lf 4362346527) (lf 4094074925) (lf 136354475983048) (lf 999486)) (node (lf 1384489) (lf 9445602264933327044768) (lf 17248821469) (lf 3227975))) (node (node (node (lf 40134926016521) (lf 125357211287616) (lf 40134926016521) (lf 40134926016521)) (lf 106114751783081) (lf 15906513101) (lf 132507057823949)) (node (lf 47832447049751) (lf 100617327796375) (lf 5839151123) (lf 1859763)) (node (lf 1351717) (lf 35738356244535) (lf 68725718605909) (lf 3162371)) (node (lf 8560081976655523119240) (lf 125908377215173) (lf 55531914428452) (lf 3342691)))) (node (node (node (node (lf 9798992004) (lf 131951059927056) (lf 9798992004) (lf 9798992004)) (lf 12685025453) (lf 127007486189767) (lf 127008828350631)) (node (node (lf 927828394321764486) (lf 138553498501216) (lf 927828394321764486) (lf 927828394321764486)) (lf 3959857203) (lf 13893165199) (lf 132507192058063)) (node (lf 119857371898002) (lf 1116998273120780456) (lf 14832803989) (lf 16980598971)) (node (lf 125906229436549) (lf 105015911309471) (lf 139103053717709) (lf 3178789))) (node (node (node (lf 11074183301) (lf 98966650126366) (lf 11074183301) (lf 11074183301)) (lf 7449600047) (lf 40136872591368) (lf 136904835915945)) (node (lf 10134659219) (lf 270245118056103956) (lf 62128917192777) (lf 62129655382064)) (node (lf 34636831121431) (lf 35738222026805) (lf 15101255893) (lf 141304224653533)) (node (lf 100617059377319) (lf 106115691389105) (lf 1004422578034032798) (lf 3309875))) (node (node (node (lf 11208351879) (lf 131953475846196) (lf 11208351879) (lf 11208351879)) (lf 62126769446959) (lf 1794255) (lf 62129722662989)) (node (lf 46732801122309) (lf 34638307680279) (lf 132506252353737) (lf 811091)) (node (lf 53330676293663) (lf 106115557187765) (lf 549489738181656602) (lf 141304224751809)) (node (lf 26391030841352) (lf 55530505183301) (lf 17248821409) (lf 3195211))) (node (node (node (lf 110512261111943) (lf 138551351017536) (lf 110512261111943) (lf 110512261111943)) (lf 132504104607919) (lf 15906611405) (lf 132507057627309)) (node (lf 100615985488019) (lf 9076653869361651925142) (lf 14698602707) (lf 16712130775)) (node (lf 55528894308389) (lf 4362592311) (lf 68725987057749) (lf 3227907)) (node (lf 385069) (lf 125907840311429) (lf 130307497435301) (lf 3211631)))) (node (node (node (node (lf 4630585349) (lf 1490998) (lf 4630585349) (lf 4630585349)) (lf 11611185293) (lf 127008023109831) (lf 8781695141208057757862)) (node (node (lf 44532435656713) (lf 136354877866086) (lf 44532435656713) (lf 44532435656713)) (lf 11289668611578937106450) (lf 8781650092566125265038) (lf 131957436235982)) (node (lf 4093911067) (lf 4228341811) (lf 1761367) (lf 68727732019293)) (node (lf 1368103) (lf 860289795624386718) (lf 1135028616763703500) (lf 3162407))) (node (node (node (lf 1105927) (lf 105564391079976) (lf 1105927) (lf 1105927)) (lf 16040468655) (lf 13490512069) (lf 132506789388457)) (node (lf 10403111059) (lf 103915996995749) (lf 101553310987325458780586000) (lf 132507057856721)) (node (lf 122606218043535) (lf 68723570860085) (lf 16711950551) (lf 1153060609606910172)) (node (lf 127005875314855) (lf 106115557171377) (lf 6510313504) (lf 3326271))) (node (node (node (lf 13356032135) (lf 123157516910646) (lf 13356032135) (lf 13356032135)) (lf 35737416605713) (lf 6241787981) (lf 62129722466349)) (node (lf 116560313360530) (lf 30239925518358) (lf 8855446076609906966728) (lf 2056439)) (node (lf 53330676293649) (lf 139101174472885) (lf 16846151899) (lf 141303956250849)) (node (lf 128105521160359) (lf 55530236715013) (lf 194620404039779) (lf 3342667))) (node (node (node (lf 110512261177481) (lf 136352864600136) (lf 110512261177481) (lf 110512261177481)) (lf 132503030833321) (lf 5436465223) (lf 139104127393965)) (node (lf 118208171532423) (lf 106115288719541) (lf 1744981) (lf 16577650871)) (node (lf 55528894275589) (lf 4228341815) (lf 8389402717) (lf 3318163)) (node (lf 1532077) (lf 1026937276964839556) (lf 1062975421309026468) (lf 3342703)))) (node (node (node (node (lf 2508919334607006007301) (lf 1753174) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 15906218125) (lf 963883583378350214) (lf 132506789404901)) (node (lf 7674638256168252850316) (lf 12550856883) (lf 44535523123217) (lf 62129856946257)) (node (lf 6241394709) (lf 12685107355) (lf 47834259308566) (lf 68727664771132)) (node (lf 30239321546759) (lf 35738221944865) (lf 123710025162959) (lf 3326247))) (node (node (node (lf 2617434119) (lf 123156577386536) (lf 2617434119) (lf 2617434119)) (lf 12819226767) (lf 13490495625) (lf 136905372803241)) (node (lf 7748434236364146507923) (lf 101716973625493) (lf 114912858284177) (lf 9445818464107210014896)) (node (lf 8191210140627843104910) (lf 68723839311925) (lf 16711852233) (lf 1153060608667254972)) (node (lf 127005875298439) (lf 7121298999747529801888) (lf 15101321425) (lf 3293509))) (node (node (node (lf 40133315338247) (lf 109964048269376) (lf 40133315338247) (lf 40133315338247)) (lf 62125695639569) (lf 7315628109) (lf 13429734148748914294828)) (node (lf 47830836371475) (lf 105015777091751) (lf 5839167571) (lf 2056419)) (node (lf 123708011454623) (lf 1135012671898730676) (lf 1810525) (lf 1157563659344281792)) (node (lf 128105521225897) (lf 11953868503918762827780) (lf 59930162520133) (lf 3277149))) (node (node (node (lf 3020005381) (lf 131955623329876) (lf 3020005381) (lf 3020005381)) (lf 106114751733905) (lf 7449731087) (lf 1957999)) (node (lf 963857191810515078) (lf 136902151184567) (lf 50583239802900) (lf 1153058410315186360)) (node (lf 99517413531813) (lf 4228309023) (lf 8389369933) (lf 3326217)) (node (lf 3288703013) (lf 56630687899719) (lf 61029808136231) (lf 1179664))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x227e0a3836d0749 0x146a450c3ff0a35 0x3a400348a3880a 0x1b7417948a581c2) (w 0xa6417742eb85d6 0x229e381874685e7 0x137c28e48a986fe 0x1c6c36584fc9157)) (q (w 0x22be3658746915b 0xb5a458c6310885 0x1482459c6050da2 0x66416948b587fe) (w 0x1e940bd81f306fa 0x1dbc3b487710f1e 0x24245bc0070ece 0x1b9c30a48b98486))) (q (q (w 0x1a043a248bb8dba 0x22fe36682d4917b 0x1b4c28e48c18e8e 0x231614682d49187) (w 0x137c27f48c781ce 0x232e381871e9193 0x233616481db0589 0x233e26f80e70a39)) (q (w 0x2346150829f0225 0x234e3a7874d10c9 0x234c447875b10dd 0x234e36b8736911f) (w 0xe1e1c3838d03f5 0x20a440d853f1039 0x235e26f851a91ab 0x179a46cc7fd0f9d)))) (q (q (q (w 0xbf440c48db8d9e 0x186246ec8171026 0xc2441448df8826 0x1d0a470c8131032) (w 0x1b2c3a148e38e06 0x2062473c51b11cb 0x1402474c8130606 0x1c0c3a248eb89be)) (q (w 0x23be1b7874691db 0x1c3c19548f18e06 0x23d60bf81fa91e7 0x7ea47bc6dd0589) (w 0xa3415648f984e6 0x23f600a801311f7 0x1cfa47fc2810791 0x1ddc3c449018cca))) (q (q (w 0x1e2637187388eef 0x1f52481c6810d59 0x7cc22487a90fc2 0x241e0da82f0920b) (w 0x2426068829d0589 0x239a485c0d1001d 0xf0223fc47d08fe 0xd5c39d490d8502)) (q (w 0x7cc3bd87aa921f 0x244636885e68f57 0x1e12489c70f03f5 0x1a043a447858ff2) (w 0x1e2e3bd878a922b 0x1cfa48bc20d03f5 0x1bd430d49198cd6 0x6bc175491b836e))))) (q (q (q (q (w 0x247e325873e923b 0xbc2490c7090e8d 0x1d1a491c6db0dd2 0x1c342ae49258d9a) (w 0x24a614582f0924f 0x7ca495c6d30a01 0x6e40f547a98f52 0x19fc3a4492d8c62)) (q (w 0x19b413b86c6925f 0x24ce457851c9263 0x7aa49ac6f705e1 0x242a49bc6410502) (w 0xdbc1d2493981a6 0x24f614682aa9277 0x205a49fc7030e39 0xb4a4a0c81505f6))) (q (q (w 0xf9c2fa494386de 0x59c0b78823128b 0x252638886ea928f 0xaaa4a5c34b0551) (w 0x53c408494d8da6 0x112446c87ee929f 0x1b3447748d98d1a 0xea24a9c94312a3)) (q (w 0x5040a28955867a 0x25661b983a692af 0x255e4ab8811029e 0x255a4adc6c5048e) (w 0x204c4ad882704ba 0x205c171830105be 0x255e0cb89531282 0x256e0a081450b71)))) (q (q (q (w 0x256c4aec0e71021 0x209c25782d701b6 0x8e4118828d0d8a 0xbfc0e08815102e) (w 0x238440c81c7060a 0x65c37d86fd12ae 0x257e4ad881092af 0x205c29088a901b6)) (q (w 0x258625782390376 0x258e1bc838103e5 0x1dba4b2c0670ffd 0x1c3d289678ff2) (w 0x2b4072896312d3 0x7f428d85210e8e 0x204400781fb0022 0xbbc4ad82a1053e))) (q (q (w 0x1d1c06d836507f2 0xfe40e381c10a42 0x20ac38184af00ae 0x36c1b2895e92b7) (w 0x12bc29087471152 0x86433d495f8e06 0x7b24b1c5f10bea 0x25ae33d82130432)) (q (w 0x205a4b6c7130dd5 0x256c40981b712be 0x20643a7882b12c2 0x120c24589570dfe) (w 0x14fc40d841f091e 0x1bb41fc80570c22 0x256e299881f0c1a 0x14524afc35b03f5)))))) (q (q (q (q (q (w 0xb1c16586e90e66 0x6dc4a9881692c3 0x5bc0e5496f832e 0x25ce017819092e3) (w 0x208c2f885f50ce6 0x204c49c881512e2 0x25de32586ae92eb 0x258440a49798be2)) (q (w 0x72c411816702de 0xd4c4af496192f2 0x65c4ba896092bf 0x1d8c307860d00ae) (w 0x9742d8869d0732 0xf2c21649619026 0x12bc4ad896f12c2 0x120c24589570dfe))) (q (q (w 0x14fc40d841f091e 0x1bb41fc80570c22 0x256e299881f0c1a 0x4fa4b0c3f90859) (w 0x153c2db8103028a 0x1f3c224856309ca 0x1a3440887ef0eda 0x1d0c1b2837306e2)) (q (w 0x1f42081c703114e 0x259e224800712ce 0x2584081c4a50205 0xdc43464961903e) (w 0x25be38188a70e86 0x25d617788d10285 0x25d4172838f12d9 0x1c40b80e51022)))) (q (q (q (w 0x20aa172c0db114a 0x5c21841038206 0x1db43f7896e914b 0x137405682e50ed6) (w 0x229428d85211056 0x207c1fc89610206 0x11d4227881b1056 0x15c20f848b091e)) (q (w 0x209c3ac874b1032 0x255c37f85fb12b6 0x107c24784830916 0x14fc40d8533103e) (w 0x1bb402b86110c1e 0xfc44b140ad8c1a 0xb9614682a88207 0xb1a3b6c7f90fa1))) (q (q (w 0x51405048a58532 0x256e33885f092af 0xb4a4b0c6710be5 0xa34169496d8da2) (w 0x15c40aa85ba92df 0x209c257881912eb 0x1d2c3a780ad103a 0x25ee0b785e692f3)) (q (w 0x2fa3bcc77b0ef1 0x1b3c2f1477b853a 0x10b24bfc4fd12fb 0x192c38d498187a6) (w 0x8540fd49838e06 0xbcc16382c5071e 0xa7c37549858532 0x15bc1a2871e930f))))) (q (q (q (q (w 0x1d6440c80ad103a 0x26264bc882b0e06 0x12bc415856f0b69 0x2b440e8989104e) (w 0x5542db497992f2 0x262e38087469313 0x207a4c6c29f03f5 0x25e440d841311ae)) (q (w 0x25e61fc80ad103a 0x25ba4c7c7030e35 0x1b3c280499186de 0x265638686ea9327) (w 0x15c44cbc0cd09fd 0x137c1fc851a9333 0xb4a4cdc0ad103a 0x254c40c499d8d9a))) (q (q (w 0x65c40a8941060a 0x25e430686ed0dfe 0xa340cb8942933f 0x268e0a488109343) (w 0xaaa4d2c1450282 0x12c42dd49a78696 0x56c3ff85711353 0x17a24d5c81b0282)) (q (w 0xdfc16949ad82de 0x8e44d289ab1022 0x206418481c10476 0x65c166828d1342) (w 0x149c294841300ae 0x1bb437f899b103e 0x20744cf89790c1a 0x9741d449a1815a)))) (q (q (q (w 0x20ac2b7871a934b 0x119c32584510e1a 0x26ae38086c50d7e 0x209c4d582470751) (w 0x2b440e8611134a 0x206419e81b71026 0x1bac20b899f05fe 0x25e429186ff05b6)) (q (w 0x266c40f860d0dda 0xbfc40c81550c1e 0x1bb437f89a1102e 0x204a056c9790c1a) (w 0x334281460f836e 0xf4c42f497987a6 0x193442d499b90ce 0xcfc1d4485990b2))) (q (q (w 0x268632a871c933f 0x73a4d5c5770b6d 0x12d42dc49af84ba 0x26ce1e984fc9363) (w 0x1dbe3b8876f000d 0x1dc611c82310781 0x26d615686d309fd 0x26de11c82310789)) (q (w 0x1afc36284670cf9 0x252627789488cfb 0x1c6a4dcc7ab0fed 0x263417749bb88ba) (w 0x304281498d8376 0x26fe14c82c2937b 0x263414f83250dd5 0x7ea4e0c1bb03f6))))))) (q (q (q (q (q (q (w 0xd943a249c38366 0x271e2578430938b 0x10b24b4c96903e5 0x1e940f949c9895e) (w 0x272e36485e28f4b 0x7ea3e8c7d10891 0x1b2c38f49cd869e 0x16ea4e8c4fd139f)) (q (w 0x15c428149d3895e 0x275e12e897093ab 0x1ea4ecc02f0589 0x85416249db804a) (w 0x12bc25a880893bb 0x277e14582c89013 0x17ca4f0c2fb137d 0x15c42db49e38ce6))) (q (q (w 0x1da43b3800693cb 0x1da62b884fe8ecf 0xcaa4f3c0db0a41 0x14fc20f49e9853e) (w 0x27b610e835c93d7 0x8bc34683691371 0xb5a4f7c7430e8e 0xfc42fa49f1851a)) (q (w 0x27d60b781cc93e7 0x1c7a13ac2750145 0x27e615589f78d9a 0x1baa4fdc28b05dd) (w 0x27aa4fec4ed0542 0x1c0c39049eb8a66 0x16da4ffc64b0e43 0x193438d4a018292)))) (q (q (q (w 0x26e64dc868c9407 0xc9e19483270dd5 0xca632a83490e39 0xea2048c23b0121) (w 0x1b2c28d4a0584b6 0x28261938112940f 0xd824e6c3551399 0x7dc1b14a0b842a)) (q (w 0x15dc2da435f86be 0x1a1c3a14363895e 0x283e17d86fe941b 0x1792508c3730e8d) (w 0x28561568a138da2 0x285e066857d1191 0x286628f86cf0c01 0x1ce4371820d0585))) (q (q (w 0x21c0504a1b8426 0x287e3408742943b 0x1bb431387570dfd 0x7d40fb83949443) (w 0x18842ec86189447 0x2407f4a258dda 0x9041cb4a278016 0xa644ec89e0872f)) (q (w 0xf4c46d850093b3 0x28ae079800e9453 0x1c6a2e1c5c30a59 0x266c2804a2d8d92) (w 0x28be2ea86029337 0x7dc14d81930585 0x15402b82f09463 0x28d624686989467))))) (q (q (q (q (w 0x28de344868b1209 0x185251cc6cf0c09 0x1a043004a3b8bb2 0x28fe34086a8947b) (w 0x209a520c6c90c01 0x9ec1c34a438d02 0x232a522c3c30792 0x29261a58a478afa)) (q (w 0x1872525c64d0e39 0x293e33f8a4d87f2 0xbc2528c64d0bd1 0x282a529c19701b6) (w 0x282e16382c5063a 0x19c52ac4b30865 0xf2413c838694af 0x21c1224a598786))) (q (q (w 0x1cec37182c494b7 0x13f4280855f0182 0xe2413d81fa94bb 0x297e1e183c9070a) (w 0x147a530c1bb05d9 0x162c06a4a639472 0x7ea532c7550e76 0xf2c2f34a67870a)) (q (w 0x8c01282ca94d3 0xba402981c094d7 0x199439c42e98472 0x245e119891694db) (w 0x245a537c04b0c31 0xf2416282cb0536 0x29c637382c2922f 0x10ca3bcc779000d)))) (q (q (q (w 0x9bc4e64a7380ce 0x29de0df82f094eb 0xf1c53cc3891399 0xc741ca4a7b8792) (w 0x29fe0c782c694fb 0xbc2540c23d05d9 0x8e614c82f30472 0x2a0e36b870f03f6)) (q (w 0xbca530c6f514c1 0x8e453e4a858dea 0x27741634a7d85e6 0x65c1b282ea93bb) (w 0x97412d880e950f 0x2a261b282ec901f 0x1812545c23105d5 0x2a3e1ff8a8d8baa))) (q (q (w 0x2a4632587010e79 0xa12549c7031421 0x261453e4a95841a 0x261614c82c50472) (w 0x291a53ec2190e7d 0x97c4134a97865a 0x13c04c4a998ffe 0xe1c1e34a9b8092)) (q (w 0x12cc3ff4a9d82be 0x199c1f285f0953f 0xd641a881fa9543 0x2a962ec86129547) (w 0x2a2e1c48a8b078d 0x201e403825f10d5 0xf84224876d0f79 0x29ec53a8a5e8edb)))))) (q (q (q (q (q (w 0xd5413d83c894f7 0x2aa636f85f6954f 0x245c1e14aab8e6e 0xf4c44a491786ae) (w 0x85c0c9487990f2 0x125445c48958056 0x24602780909173 0x24b2507c6f1141d)) (q (w 0xbec4ec492d80de 0x286e1ad8a1a93b3 0x29624c6c6f51319 0x1bd44e04a5982b6) (w 0x1dd63ba80069383 0x1a3b5c76b000d 0x1e840f940078ee6 0x1e863d181f28ee7))) (q (q (w 0xa5a0f9c7a703e5 0x1f3422442978f5e 0x1e9e3e784488f47 0x11223d7c7d30891) (w 0x1f5c22447cd8faa 0x1f3e3f185d68893 0x175a3e9c7e70bad 0x1fec3c045d78fca)) (q (w 0x1e5e3fd87968f03 0x1dca3e1c7fb0f85 0x1fec3d147738ff6 0x1dae3fe876a8f47) (w 0x1e9a3d0c7fd0f41 0x1fe43c847a78ffa 0x1e6e3fc879a8f23 0x1f1a3dec7f90f79)))) (q (q (q (w 0x1fe43e747c78ff2 0x1e3f980068f9f 0x1eba0f9c7f303e5 0x1f843df47af8fe6) (w 0x1f263f087c88f7f 0x1f323bac7e10ee9 0x1ee43db47cd8fc2 0x1e563dc87948f6f)) (q (w 0x1dfa3cfc7b90f3d 0x2634175477f8f72 0x1f560b78a148f73 0x1f5e391864b0bed) (w 0x1f860b789110551 0x1f8e148828f12d1 0x1f9615882ab02da 0x18623f3ca130551))) (q (q (w 0x1fe60db87f38dea 0x1fee33c821d0e75 0xe923fec37f118d 0x263619e88c786e6) (w 0x284e42483ff1099 0x148427384010edd 0x12a42304a158a3a 0x19642bf83cf00fa)) (q (w 0x213c340884c80fb 0x2ab60c282c6909b 0x1fec39b4aaf8532 0x2ac61e585e28ff7) (w 0xaa2559c4b30d5d 0x9e45334ab582de 0x299e1e483c304da 0x9b455bc389078d))))) (q (q (q (q (w 0x145255cca671546 0x1b3455a4abb8796 0x19fc3a24abd9496 0x1b7c380861d157f) (w 0x2b0e01782c29583 0x7ec518ca310536 0xf241e18a1b0466 0x28b42f24ac5922e)) (q (w 0x138c2708966945b 0x2b262578432958f 0x1b3c16581670bcd 0x2b2e28184fd0182) (w 0x11bc566c2190cf1 0x1b7439c873b0586 0x24ac1554acf8dae 0x1cec109891295a3))) (q (q (w 0x68c4b449138e7e 0x19fc3544ad3833a 0x2b161ab8ac495ab 0xb1401782190325) (w 0x1cfc39d86e30586 0x2b660cb81ca95af 0x28c41624adb82ce 0x9b40fd4a318536)) (q (w 0xd941df4add84f2 0x1a040d0860295bf 0x1a6430e4ae18baa 0x1284255844895c7) (w 0x2b9e371873c95cb 0x2fa574c1a1145d 0x198a575c4f101e2 0xb52576c7cd0fd6)))) (q (q (q (w 0xe2c1774aef852a 0xa6417b80f915e3 0x158427e4af38dee 0x15862b085b695eb) (w 0x26fa57bc55f123d 0x11bc33c4af985ee 0x177c36a4afb8e72 0x2bfe11b8a9495fb)) (q (w 0x16da580c70f0e75 0x2c165728b038aca 0x1812583c46d0105 0xdfc3a44b098342) (w 0x28f62ea8a3c9617 0x1a9c548ca910e85 0x2c3e0cf82d6961b 0xe0a588c64b0d4d))) (q (q (w 0xbdc1df4b138e16 0x2c5e17b82ee962b 0x1d1a58ac38b1629 0x1a043534b1986f2) (w 0x2c763818a4a9637 0x28b6326856f1459 0x1c7a58fc3650789 0x2c8e19c8b218e0e)) (q (w 0x263a592c655131d 0x3ec5154b278c9a 0x89c11487449457 0x89c11487489653) (w 0x2cb633f86c29657 0xb2c1648299061d 0x1e8c3f48660965f 0x2cce10184591663)))))))) (q (q (q (q (q (q (q (w 0x73259ac2031661 0x26745944b3782ce 0x1eb24cec227044a 0x99613287ad8ee6) (w 0x12e43ecc7a30fb1 0x2cee1bb82d29673 0x2cea59ec2030cc1 0x1de43e04b3b8526)) (q (w 0xb1259fc01b07be 0x296a5a0c29905ee 0x59c4ef4b438722 0x2d1611e895e93bf) (w 0xb4a5a3c6d10c09 0xf644bf4b49844e 0x18a43604b4b8cb2 0x2d3e0208604969b))) (q (q (w 0x2d025a8c5d50bc9 0xfc5a74b5386ae 0x2d5622a83de969f 0x1f425abc5d50bc5) (w 0xd5c4df4b598936 0x117c2f44b5b85ee 0x19b41c34b5d88b6 0x2d86371873a96bf)) (q (w 0x2d961ab8b638592 0x2cf45b3c7ab0fd9 0x2da63858746967b 0x1b442f14b6b86d2) (w 0x2dbe22f85e296db 0x2d3a5b8c4130c25 0x13a428a4b738baa 0x2dde269844296eb)))) (q (q (q (w 0x16e45bcc4790e85 0x2df61b483a496f7 0x2c5a5bfc9cb0e39 0xcc0074b178532) (w 0x2e0e2ea86d49703 0x64a5c2c1bb05e9 0x640e64b878cda 0x2e2e37b8b169713)) (q (w 0xbd25c6c3650e8d 0xd141d44b8f81f2 0x2e4e0b385e89723 0x1a325cac32d1195) (w 0x1c2c3a247f18fe2 0x271633f89c4972f 0x13143478417092d 0xbd25ccc5a70112))) (q (q (w 0x22b25cdc0db032e 0x197a5cec45508b2 0x25a25cfc7cd0fd6 0x2d7c36349698686) (w 0xccc5be4ba1878a 0x92412887a896fb 0x1a440dd86149747 0x2e9e5b58904974b)) (q (w 0xb525d4c4e109f9 0x56c1e2495192a2 0x56c5d04bab8506 0x2e863a9828309a6) (w 0x1754574847b0c09 0x19fc3a14bad8342 0x184c11e81fa975f 0x19b436f870f0c32))))) (q (q (q (q (w 0x16525d8c73f0e76 0x1c3c39c4595889e 0x2ed623c8b389767 0xbec4df89d90325) (w 0x2ee63368738976f 0x2bd25ddc1fb12be 0x15bc2db4af589c2 0x9ec13781fa977b)) (q (w 0x2b2c19689d0977f 0x15bc326897e9783 0x25461b789509787 0x1864309823d0381) (w 0x2f1e1b98748978b 0x72a561cac30589 0x1c0c45e4bc98342 0x2f362a987129797))) (q (q (w 0x179451781c90d51 0x2f46043809e979f 0x28c04d80871529 0x144e28982c897a7) (w 0x1ce45618b870585 0x2f3a5c3c6d70dba 0x1a625e7c5d50d02 0x11ac1fa4bd5890e)) (q (w 0x2f66021840897af 0xb5a5edc1a505a5 0x11dc3004bdd834e 0x8404f4bdf88f2) (w 0x81c0bc4be18142 0x2f9619f871c97c7 0x13d25f3c3250e25 0x11342c94be98172)))) (q (q (q (w 0xf9c0c945938b32 0x1c3c380ea8b33 0x2fb625885b897d7 0x20a5f7c0e90355) (w 0x2fc604f80a10042 0x1aa25f9c15513c9 0x1d4439b4bf58c9a 0x9843258ab297ef)) (q (w 0x2fee332873697f3 0xd445518bbf156d 0xf4c5e04a5f94be 0x29de37a8a769783) (w 0x1472537c04914dd 0x192c2f14bfd8d96 0x15dc1a588ca97ff 0x8f430881c29803))) (q (q (w 0x1d4c52f4c0380ae 0x301625785b894bf 0x140a603c4b50b75 0x2e1c5674c0987a6) (w 0xfa61f48598959f 0x16663b387bb07c1 0x2e1e16389dd0325 0x2412605c6730e79)) (q (w 0x1d1c23d86870e16 0x1452606c51b0e92 0x28e44504c0f89d6 0x19a40c685f29473) (w 0x304e37686fe9823 0x305637686270dfd 0x305e30980ad0c29 0x17ca60cc14f0b71)))))) (q (q (q (q (q (w 0x18cc37f4c1b8bb2 0x18842ec85f0983b 0x30865c08514983f 0x3a540c2411501) (w 0x30960778c2381ea 0x3072613c1bf1449 0x14c0e14c298e96 0x30b60cb82ea9857)) (q (w 0x1bb431085d9182d 0x1bb431086fe985f 0x30ce34287429863 0xfec23fc47f0901) (w 0x234c61444818d0a 0x29ac04e48d38cca 0x179a11fc23f0326 0x2b741df4c3587a6))) (q (q (w 0x162c39f4c3782b6 0x30ee26786c69873 0x23fa55cc1611571 0x176437548ff8606) (w 0x30fe1b782d4987b 0x2e02620c33f1579 0x310e16582c5053a 0x1d3c4874c458a2a)) (q (w 0x31261218140988f 0x23aa625c14d1361 0x55449d4c4d819a 0x1742627c33d1277) (w 0x232a628c75109aa 0x103c3094c53868a 0x315e3798b7098ab 0xaaa62cc4990859)))) (q (q (q (w 0x8640c84c5b819a 0x317e066850098bb 0x31860c383030595 0xb12631c5ef0a29) (w 0x96c1d34c65860a 0x6f4248869898cf 0x14b2634c6190c26 0x19942f94c6b81ee)) (q (w 0x31be15d85f298db 0xaaa4a9c1a112a5 0x10642964c71867a 0x1c3c2ad81128833) (w 0x31d624c85b498e7 0x77616281dd0591 0x269a63bc33d1279 0xa0436349a7851a))) (q (q (w 0x2ece3328bb298f3 0x249a63dc5d90be9 0x51c1d349278b36 0x1d54487436d86da) (w 0x31fe1b783a298fb 0x2682640c6e10e6d 0xa3461f49a18686 0x320e10e867a987f)) (q (w 0x4f2642c25d0d59 0x1e140764c8786ca 0x322e18286fe9913 0x2552646c6930d7d) (w 0x71c3224c8f82aa 0x324e0aa83a49923 0x17c264ac1b903d1 0x317637285f518ba))))) (q (q (q (q (w 0x1cf264bc1b703d1 0x1d44480497792ee 0x326e37b82f49933 0xbc264ec74b0dfd) (w 0x51c4c64c9f836e 0x32863138c9c931b 0x642651c79b0359 0xbe41624ca5842e)) (q (w 0xbe40c388a4994f 0x32ae28885f49953 0x32b6318807503d1 0xb0a657c2370d31) (w 0x23e2658c1870536 0x9ac0f548f984ce 0x1bd41764cb38366 0x261e37a8986996b))) (q (q (w 0x32de1bb837d1209 0x85465cc0330321 0x32f62f98cbb8be2 0x199448087370dbe) (w 0x8b40d44cbf8e96 0x1fe2660c6010c0a 0x15bc4e84cc38bb2 0x13b4068877a998b)) (q (w 0x16142778926998f 0x257c60581fa924f 0x44a664c391071e 0xc740fd43238646) (w 0x332e39d8737043a 0x2ce05982b50545 0x86015802103c5 0x1c7a15ac7e30555)))) (q (q (q (w 0x745f547e38692 0xaac158828d0522 0x19d42fb4ccd89f6 0x330e3128cc28ceb) (w 0xd2415482070e45 0xb5c021851e8e47 0x11dc2054ccf81d2 0x2ab60698aac99a3)) (q (w 0x1452483c0fb120d 0x6ec51d4a6994d2 0x334e32585e49477 0x147266ac5711401) (w 0xd1438e48e591ca 0x163433c873899af 0x336e0c689e299b3 0x1a6266ec78b15c9))) (q (q (w 0x17645b84cdf892a 0x338622e842c96e3 0xfca671c2371469 0x1c0c50f4ce588d6) (w 0xc0c1a78cb099cf 0x1854246841e99d3 0x33b61f3851499d7 0x1122677cceb0ff1)) (q (w 0xa7c1764cf18f6e 0x33d6196891e99e7 0x33de238821f0cf1 0x145267cc50d183d) (w 0x48c2da4cfb8dc2 0x9a61348a1c99fb 0x2dec503c477140d 0x28ee37a8a3a943b))))))) (q (q (q (q (q (q (w 0x239267fc4990b71 0x36c3738521149e 0x293e37a82eb05da 0x2bda680c33d0561) (w 0x121c34d4af7865a 0xfca681c6bf0d8e 0x13243634d058066 0x4742db4d078cd6)) (q (w 0x2aba685c1251a13 0x1bb460b4aaf85f2 0x34363768c3c982f 0x241a469c74b11a5) (w 0x18ac65949078dee 0x2cce3528b329967 0x29ea5a5c5791695 0x1d5455c4a7b85ee))) (q (q (w 0x2b0636b8ac09573 0x3622cac44b0b29 0x16b206bc0d70016 0x186a06cc5ab089e) (w 0x32fa2d5c6170db2 0x15e45ce45ad8c66 0x120624e84808c2f 0x2d6a30dc16f11f5)) (q (w 0x17544bd4b9d82fe 0x2d8c3708c62997f 0x206a687c73b0e7e 0x2bdc4d6496592ca) (w 0x1b5257bc7e11366 0x38416787790fa6 0x1474453840107fe 0x5dc1564d118a36)))) (q (q (q (w 0x1bc418086fe9a27 0x19b413e86c69a2b 0x34663478c169a2f 0x1baa68dc63f1939) (w 0x11ac39f4d1d8bb6 0x34862348d049a3f 0x234c2f88d238be6 0x18fc68a4d258cca)) (q (w 0x89c4b686029a4f 0xffc300496d8452 0x2aea695c5d51a53 0x146c2168d2d89ba) (w 0x19b41ad873e9a5f 0xf3c32785e29a63 0x10dc28a4d338d9e 0xa5416b4d359272))) (q (q (w 0x26ec27e4d3781c2 0x6c4b44d398af2 0x25a627f84fd0e3e 0x5f269dc3fb11ad) (w 0x15dc4d44d3d83fe 0x35060a48c049a7f 0x24ce073837f1265 0x20060a481531001)) (q (w 0x350e112822d0d59 0x2bb26a2c6cb1865 0x351e35386ad0406 0x3b2653c299194d) (w 0x352616a82d3007e 0x179422e86511209 0x39c16c4d4b8bce 0x1c243a14d4d86fe))))) (q (q (q (q (w 0x35460ae813a9a9f 0x102a45fc8bf0e89 0x130c2284d538f96 0x19cc39b4d558996) (w 0x1b9428a4d578ff6 0x16e422b85b68dcb 0x356e299881e9ab3 0x1d2c6934d5d9052)) (q (w 0x1dd43ce81aa9a4f 0x2dc63118b709abf 0x35861b9814f0749 0x358e59c82571209) (w 0x205c41586f11939 0x359e072851c9acb 0x35a637d8d5d1039 0x18526b5c8bb05e1))) (q (q (w 0x35b62ec81b70c4a 0x1c3c17881af03f5 0x1b026b7c6d70dc6 0x1e4a6b8c219041a) (w 0x6a26b9c17b0eea 0x1ab26bac7a50f36 0xd9c5d14d77895e 0x26aa6bcc3a50752)) (q (w 0xa740074d7b82aa 0x1b1a535c2c314d6 0x11a468f4d7d8cca 0x1cfc38685909a3f) (w 0x5bc1564d7f8e72 0x7ac01281e49b03 0x361637187369b07 0x2a7e4138a9f1035)))) (q (q (q (w 0x35ca6c3c9c30b55 0x35ce15482ab0032 0x362610e82130789 0xaa26c5c3fb0a35) (w 0xbe44df4d8d82ea 0x364620e86189b1f 0x1a326c9c6f30372 0xcf462d4d958452)) (q (w 0x365e1e6896698b7 0x2ab264fc6f5193d 0x5bc4da4aad85f2 0x366e0cb86149b33) (w 0x107a6cec6f51ad9 0x28cc30e404b8096 0x1f443e3840a9b3f 0x31ae20e8c6a9b43))) (q (q (w 0x25ba6d1c4df132d 0x1a046bb4da58342 0x36a632a89049b4f 0xbba6d5c1a1039d) (w 0x502615c2ed1856 0x2dc089405380a6 0x1de46a94dad827e 0x36be1968b1c9aa7)) (q (w 0x36c617a83f913cd 0xfca6d9c6f50c3a 0x32e42f84db58062 0x38428e4db78be6) (w 0x36ee2af85ba9b73 0x25626dec5910e79 0x2c40074dbf828e 0x157c2db4dc18062)))))) (q (q (q (q (q (w 0x15a42bd87d09b87 0x24941694dc58ede 0x372619e83a29b8f 0x372e29b8541083d) (w 0x76616281d90591 0x17920bcc01902f1 0x24126e6c2050412 0x22bc4504dcf845e)) (q (w 0x374e0d089709ba3 0x2d1e0d08b471285 0x375619983431209 0x28e26ebc3d3197d) (w 0x3a45314dd987fe 0x1e443d24a63880e 0x1c142b3871a9bb7 0x3e4491852c9bbb))) (q (q (w 0x377e36e82c29247 0x1e726e4c3651b91 0x158c51b4de18eea 0x37960b382b09bc7) (w 0x34a26f3c3ff1479 0x16d26f4c8a10d9e 0x193c4824deb895e 0x1442104ded8ca2)) (q (w 0x37c61e985009bdf 0x178a6f9c56f1781 0xaa25f1c5e717c6 0x1a243a14df5851e) (w 0xf4c2b38ba89bef 0x37ee272851a9bf3 0x17fc0e64dfd87fe 0x38063ba8ba29bff)))) (q (q (q (w 0x380e0b5825103a1 0x179a25dc7d90975 0x2a323ecc17107ba 0x2e5a546c1a3080e) (w 0x351428d4e0586d2 0xc544764e0788ee 0x4744654e09920a 0x38362be871a9c17)) (q (w 0x73a707c3391209 0x67c3b74e118456 0x9741d14e138f4a 0x1c1c19b871c9c2b) (w 0x386634387a49c2f 0x107a70dc2f905e5 0x9641d14e1d80aa 0x1ab410186a69c3f))) (q (q (w 0x388e17e83c69c43 0x3896385828f0635 0x1e62713c3cf0859 0x115c3534e298f42) (w 0x6aa715c6530e36 0xda43d44e299c52 0xe2c7114e2d86e2 0x38be52088bc9c47)) (q (w 0x34e2718c0e712a1 0xcf463f4e3389be 0x38de37a82f49c6b 0x38e615881690fc9) (w 0x112271dc11f0749 0x13543614e3d88f6 0x390636486029c7f 0x2412721c681143e))))) (q (q (q (q (w 0x2c142dc4e4588f2 0x391e0d08dd8960b 0x16e2724c11f1279 0x3a43b74e4b8292) (w 0x298e0d38a629c9b 0x393e115822f0c05 0xe8c4b781c90551 0x352400387869ca3)) (q (w 0x39561b78da49ca7 0x2b2a72bc3d50a05 0xf4c46d4e5987a6 0x396e0ab8c6691b7) (w 0x397662d86d31331 0x102c01e8043039d 0x1f142b487a69cbf 0x11e426f851b1cbe))) (q (q (w 0x116c12e86a90d5e 0x398626f84ff0a02 0x398e1d483411c59 0x39961d3811d0745) (w 0x13f2733c0e90ef1 0x238a5b7c3d916de 0x39ae28d8e6988f6 0x146a731ce63074d)) (q (w 0x1c1438f4e6d99a2 0x196c38e4e6f8ace 0xa5e18b82969ce3 0x7340e882250359) (w 0x2d6c01780d49ce7 0x10c0e64e7596a6 0xd5c3aa8ad69cef 0x1cf438087429cf3)))) (q (q (q (w 0x18d43a88d7c9cf7 0x39f6383871c9afb 0x5f40e781ef0359 0x1d1273fce731a7a) (w 0xf346a94e8186de 0x34f40e74e838892 0x109c2cc4d3d839a 0x2e8c7314e85802e)) (q (w 0x3402743cb6b1cc7 0x17fc3a44d0182de 0x238c23d89049d13 0xcec0ba82b09d17) (w 0x1d242a68e3c9d1b 0x38f63ba8e2d0e8e 0x1b5c48989b705e9 0x3a3e3aa873b078a))) (q (q (w 0x238c453822f1d15 0xe8c7018e2c9d17 0x3a1c0a8812300d2 0x11243e6877f1746) (w 0x39844134e9196d6 0x39ec39d864b0ea2 0x14041e984ff0abe 0x1d0c380882109be)) (q (w 0x6ec14c8e369cc3 0x39841b7895f102e 0x10143a4882506ca 0x36c4158e9108f6) (w 0x146c02084ff08b6 0x14041e983dd1156 0xd0c7384e3789be 0x38dc3818e8b1cc3))))))))) (q (q (q (q (q (q (q (q (w 0x146c40a881916d6 0x137c27f850108b6 0x2ac5c1840a9c6f 0x11243e887790f8e) (w 0x104471870308f6 0x13fc2b48e369707 0x233c4084e3789be 0x1a2c14987a89ce3)) (q (w 0x2d4457486d502d6 0x19ac4134e918baa 0x11d423d86a708a2 0x1f147488d5319a2) (w 0x205c070876b0eea 0x1c0438682f70c96 0xd5c63e8e790e7e 0x2054410882b0eaa))) (q (q (w 0x22ac749c5dd0082 0xf4c1ee84df0a36 0x3a542b38b829d2b 0x157c28d88ab1c6e) (w 0xf4c1ee84ff08b6 0x1b525c1c4df0a02 0x15346a7840b0bfa 0x5440344447888e)) (q (w 0x1db42028e871cfe 0x1f0c3ca877f088e 0x1eec3e087bf0f2e 0x116c2cc83e10156) (w 0x1f4a1f0c51b0082 0x65c36a8d3d0f2a 0x19fc5f5861d0156 0x111e2a68d4f1422)))) (q (q (q (w 0x1f443c7879b1cfd 0x176437a84470f46 0xfec21383ff104a 0xfe422d881707c2) (w 0xf86411851b0082 0x16642a68d3b0fa1 0xf8407088ef0ede 0x137c28d804108b6)) (q (w 0x13446be43e19156 0x96c12e87ff104e 0x7440d81d1048e 0x20ac1f083d5002e) (w 0x6b21f0c8231042 0x81c3cf81cb0bfe 0xd0c23d871d0892 0x23c438181ef04a2))) (q (q (w 0xf842b38e8b11c6 0x146c020845b16d6 0x13fc28088ab09be 0x57c73843e189be) (w 0x187458b89b7102e 0x1d1c412867f06ca 0x209c0fd8a1f0e86 0x1c3c39f89010ce6)) (q (w 0x1d5436b86df0e02 0x146c1fc835718fa 0x344473f444789be 0x1c0c3b6842707fe) (w 0x1346224879f0f2a 0x5c00e8dff1b41 0x238c23d84d107aa 0x36c223882b0ace))))) (q (q (q (q (w 0x146c020845b0abe 0x208c40a88ab09be 0x140441083e11032 0x16aa1f0c4df09fe) (w 0xccc73e44d1925e 0xf541fd89668a9b 0x1e5e12a8c0c8f2b 0x1f0e1ab87550791)) (q (w 0x38f21f0cb8307c1 0x674482492f8ef2 0x328c3d24b83880a 0x13fc2b883e09947) (w 0x2a1c48a43e189be 0x6fc30c4d119c86 0x1c045c682ee9a77 0xe240fd4d7d8dae))) (q (q (w 0x38de1778dff870a 0x1cfc5b1864b1725 0x2e4e0658dc496c7 0x7425c4c0131711) (w 0x2e4a6e2c0130032 0x29c1b7874908f6 0x22ac26f851b0082 0x39cc1b98e889c7b)) (q (w 0x1e943bb879b01d6 0x73412482511746 0x29c00980191b8a 0x49446347778082) (w 0x38f43bb8beb023e 0xf84053881916d6 0x22ac26f851b0082 0x1d545b188228eef)))) (q (q (q (w 0x38f61ab8821088e 0x38f2738c7991ce5 0x20ac27d855f0182 0x22ac3bb80db0afa) (w 0x3aa3bbc2a507c2 0x2e8c08e814718fe 0x29c40c8b6b1d0e 0x11243848e909c7b)) (q (w 0x26cc1ec85e11aa6 0x1de427e8d3d039a 0x3a0a73fc7750f26 0xb44741c1a11242) (w 0x1dac3c18e3c9d0f 0x13f400d80a70eea 0x137c28d80410eee 0x38f615283e11156))) (q (q (w 0x2c8c1a6822f0f49 0x3a2652388e3114e 0x3a4a748cb53102d 0x36c22388231366) (w 0x13f400d851b1156 0xa941f084df0eee 0x111e41087151c7a 0xa4c749c24b0f49)) (q (w 0x39fc169842700d2 0x1dac3be876f09fa 0xd941c381fd1d06 0x1de427e8247078a) (w 0xb4c0898c868efb 0xb24145829b053a 0x1df474381cb02ce 0x161422884750b46)))))) (q (q (q (q (q (w 0x1d540af84470b1a 0x1de406d88211022 0x1043bb84fd0036 0x22ac05384df0a36) (w 0x38f474888cf06ae 0x111e15283e10182 0x24823bece891055 0xf3469e879505a2)) (q (w 0x1043ba879307a6 0x1e4e45584df0a36 0x1043b784470ef9 0x29c27e851b0036) (w 0xa941f084df1156 0xcec15844478eee 0xe6c492477782d2 0x7415682b103a2))) (q (q (w 0xa4462d439b802e 0x116c3bb839b125e 0x137c28d80410a02 0x1e923bec8151156) (w 0xa9c19d81cb045a 0x2e8c1b983a30e92 0x31c3b7877517d6 0x1df427f492f819e)) (q (w 0x137c28d8041125e 0x1df65b588151156 0x1e945d1833b18fd 0x1402497c76f0eea) (w 0x66449780cf0736 0x2dac3be80e11322 0x10422388151032 0xe6e45584df0a36)))) (q (q (q (w 0x1df60b482010561 0x1e92497c70b1631 0x112258cc77d1656 0x1d243a3847b0e12) (w 0x1b446e68e84990f 0x5a415682b103a2 0x2c6464383810f4a 0x80c0e84b19925e)) (q (w 0x1a046a7876c9c7b 0x248273fc3ff080a 0x166445b879506ee 0x38447d816f02d2) (w 0x22ac28d8041051a 0x137c27f850108b6 0x3a1650f8e729d07 0x137c28d84270f25))) (q (q (w 0x111e22388148f27 0x1de43b78b1917d5 0x116c455851b0082 0x2c6626f84ff0a02) (w 0x57c5b0cb611d1d 0xaac408832d0716 0x1d5406d829101be 0x209c3cc8e849d0f)) (q (w 0x8041128c990f42 0x208c366828f065a 0xab415881d1039a 0x2c640b683dd002e) (w 0x146c02088171d0e 0x13fc2af85011156 0x5b47414e8589be 0x3347428e8391f6))))) (q (q (q (q (w 0x2bde1e98af69d0b 0x22da743c37716d1 0xf12744c28d02d2 0x3a141cd4e8f8506) (w 0x19cc2fb439b888e 0x3a260b78e889d0b 0x3a2a1cdc39b1041 0xaac4158567066e)) (q (w 0x140422d851b0522 0x2e0a745c4df09fe 0x1e943cd8e730ad2 0x74414782250efa) (w 0x5b400b82ad039a 0x116c455851b0082 0x1df626f84ff0a02 0xa4415681691d15))) (q (q (w 0x153a3bec77d1632 0x4c423d87d10ace 0x1c0c45388e31a72 0x31c3b78beb1056) (w 0x146c020877d019e 0x1623bec8ab09be 0x3347414b19810a 0xe6e1cd84470efa)) (q (w 0x2794065814917d5 0x3a4440a4447814e 0xa5c23d87cc8efb 0xa5e36689250e86) (w 0x137c28d8041088d 0x2b8425c44479156 0x11dc22a859919a2 0x13f42da81530f26)))) (q (q (q (w 0x15c44f287cb0fba 0x137c28d80410ef2 0x11de22388ab014e 0x1f3412a87f51b29) (w 0x321c23d870b0f56 0x6842b687490e8e 0x13f457a8b2b05a2 0x6c00c8dc5039a)) (q (w 0xf8422384770026 0xe6c26f851b1156 0x1c2c18a874687c3 0x137c4cc83e088ef) (w 0x1f342eb439b8736 0x95412687a487c3 0x15b622f86628973 0x1e4e2bc85670fa1))) (q (q (w 0x17e23e5c2531d25 0x37d23eec6650c6a 0x11f409947f5866e 0x46608f81191726) (w 0x4ce16983190da9 0x2aaa18cc04f0385 0x1994480832d1bca 0xf34200879488fb)) (q (w 0x365624c8a728f2b 0x7326f2c03d1ced 0x379428f803f0072 0x1d443a988649bcb) (w 0xae0158ca490cb 0x32960b483470561 0x10ba6fac19d0c0d 0xea273bc40100c2))))))) (q (q (q (q (q (q (w 0x1b7c2f84e83823e 0x2e4e0628b929d17 0x1742749c61f0be1 0x3845774e958992) (w 0x7400b81cc95df 0x10ca74bcd370ef2 0x19cc0c840138026 0x38ee0928e3a9d33)) (q (w 0x12e2749c5d91d25 0xa4c36a4e9b8f22 0x4ce14981329d3b 0x5f21cdc1c70735) (w 0x29c5f54e9f840e 0x3a8e17b88169d43 0x3a72752c98f1055 0x57c40847078e0e))) (q (q (w 0x15bc4644e9d9042 0x3aa607a82ea9d4f 0x1ea2755c25d0d5d 0x8ac4764ead86d6) (w 0x1c5c57e4eaf845a 0x2054748882a8e2f 0x2e4c2804afd9032 0x13f471d85009727)) (q (w 0x3ac61cd88129d23 0x2a72759c28d199d 0x3ad63ae8281154e 0x18dc0c186690be5) (w 0x1f5e1e587d69d6f 0x23e275cc0390861 0x11743534ebb86a2 0x33a43878cd89d7b)))) (q (q (q (w 0x99c50d88f91226 0x1f0e1ab87c311fe 0xf241e1838511f1 0x2a8c47c8ab691ff) (w 0x330250dc8ff06a2 0x1b341544ab7969e 0x336617c8eb09983 0x1ea263dc62518f5)) (q (w 0x1c7a674c32f0676 0x100428f4ebf9982 0x3b0e2ea85e69d83 0x22c2762c0cd1029) (w 0x3b02458c4bf081e 0x61c63d4ec781d2 0x9ac13b81fa9d93 0x3b3632081e71d97))) (q (q (w 0x3b02767ccc310d1 0x61c6c74ed181ca 0xe441c781fa9b1f 0x388e75d8e229da7) (w 0x1cfa223c4471d4d 0x59c2f24ea7842a 0x3b56382854e9d77 0x1b1276bc4990865)) (q (w 0x2e4a267c4cf0c82 0x15a426f83fb0f2a 0x3b6619d8d8c9727 0x217443c8cc31131) (w 0x21e61ee896690bb 0x226647f8a8b1545 0xe9a545c299193d 0x1fe21b5c36b049e))))) (q (q (q (q (w 0x18c476dcc9f0dce 0x3b7e11581aa9dbb 0x2bf2770cd3715de 0x382c5de4447888e) (w 0x26c44134e0b8ade 0xefc3a987ff028a 0x2340d8805900d6 0x7ec00783870782)) (q (w 0xa740bf818511f2 0xd5c16282cb0536 0x233c4088e0b1056 0x205440c88e9088e) (w 0x36c758839b0182 0x137c28d83f91156 0x32d2046c4df0ed2 0x13ec5284447836e))) (q (q (w 0xb2c41181671406 0x209c54b80c118c2 0x20844088e9d1d6a 0x1b9c1764a518e06) (w 0x1f0e3aa87c2952f 0x3aa2630c8211056 0x388c47f4e0b836a 0x6bc4e688f691ff)) (q (w 0xc0c40b82eb1c36 0x36c45383650182 0x233c52848f79156 0x2bf247bc30311ee) (w 0x233c74e4a518182 0x23dc52888cf98c2 0x23de7588303011a 0x1c5c36a85fd0bad)))) (q (q (q (w 0x1d0c23b8e7d062e 0x17f46d043178e06 0xa5c38bc7950daa 0x8bc020838301be) (w 0x1d0c23d87cd0f6a 0x1c5a3cac4df0a36 0xc5c3ca80e1059e 0x1d0c020847b0f9a)) (q (w 0x15e42b385010a36 0x1c0c45388c91156 0x1754669431789be 0x2a2c6b788250e72) (w 0x363c0b380af1046 0x1d545ad8b9d1cea 0x2084415881706ae 0x3ac457e830309ee))) (q (q (w 0x1c5e47b8317011a 0x1c5a3cac8791045 0xc0c47b8317119e 0x2472046c08d1d62) (w 0xd6c18bc95f1da6 0x21e676581ea8e2f 0x23fa046c08d1031 0x2052467c75502be)) (q (w 0x9cc1c3408d811a 0xd4447c8a9c91ef 0x18dc0ca48ff86b2 0x26fa528c1e303d6) (w 0xf546cb4c6192be 0x140425380129adf 0x1fdc1ed840b0d1a 0x1e7c3d3876b0f92)))))) (q (q (q (q (q (w 0x8b40d587990f3a 0x371c384847b0bfe 0xdbc47780e10e92 0x137c28d80410736) (w 0x309418b40139156 0xc5e5578ca713ba 0x20aa1edc0ef001d 0xc5e4088299062e)) (q (w 0x1e7e4138b1b1049 0x18ec2fa87dd0bb2 0x115422e8823030e 0x1de440d844907b2) (w 0x1fde1e5801b1ade 0x6a47668a43145d 0xd4c4af8223035e 0x3540c280231586))) (q (q (w 0xa642058779014a 0x11243b6881b102e 0x1e9c3e287cd0f3a 0x2bc38b8d8e8817) (w 0x441ee80d51046 0x1a1c3a2471789ee 0x147c01c842e955f 0x1e4c4b44b1b8802)) (q (w 0x229c07583710f0a 0x1045b58a930e06 0x29c45584df0a36 0x1e4e45584df0a02) (w 0x205c4128cd91515 0x36c75883ff1b2f 0x386e45584df0a36 0x146c471847b0f25)))) (q (q (q (w 0x30418b479389be 0x462711c4df0a02 0x205c66c8e2306e6 0x13f428d80411d62) (w 0x22ac26f8501014e 0x25a208cc08d0f26 0xa5a3c9c0a709f6 0x36842fe86d50156)) (q (w 0x11ec3c988c90ace 0x229c4718e3306e2 0x146c0208b6b0e06 0xa5e04688ab09be) (w 0x365c38484050fed 0x3a822feca111056 0x36c02085fd0036 0x22ac05384df0a36))) (q (q (w 0x46414b808d1d62 0xc5c75845fd9c36 0x205c08c8e1b052e 0x20ac38b88108f27) (w 0x1fde0208bea8e2f 0x205a4b4c4df0a36 0x25a475887930e2e 0x4644558e1b052e)) (q (w 0x1c5c66c88168e2f 0x1d445fd88228e2f 0x24543bc882707ba 0x20ac6cb8701190e) (w 0x1c5c50883731042 0x146c02080db1d62 0x386c14b88ab09be 0x17f4464845b0abe))))) (q (q (q (q (w 0x102a38bc119011a 0x102e2ea86d50e12 0x208c41381870fb9 0xc5c202840b1cfe) (w 0x20ac6cb881b19b2 0xc06f80ab102e 0x3ac41cd84f70e2e 0x137c28d804101b6)) (q (w 0x386c14b83cb1156 0x4642fe88c908b6 0x4c2fe88c90ae2 0x28d46b64003811a) (w 0x2052009c6f51986 0x23662680038006 0x327c21d829f10f1 0x46632081b71dba))) (q (q (w 0x206214bc2070551 0x17421cdc82b119e 0xe8a205c7510982 0x285c00145fd9652) (w 0x1e4e34386a88e2f 0x312243cc39b1041 0x1fe430a8a350722 0x25a63158eda9193)) (q (w 0x3332624c2a51d89 0x3136020898d067a 0x2fec31b86651d15 0x137c626851a99b3) (w 0x266a626c0031156 0x37c74e499b9d9e 0xbf43aa8b931132 0x10941ff885d1336)))) (q (q (q (w 0xfe406d85b109f6 0x217626f851b0082 0x37c33284050f29 0x19044088c3b104a) (w 0x21e43aa828112d2 0x16c441588271036 0xbf402083f901b6 0x1e5626f851b1032)) (q (w 0xd9417581b71049 0x34446d0847b0e92 0x15a43ca881905fa 0x146c0208c4d10ba) (w 0x1c5c26f88ab01b6 0x792046c08d08b6 0x208238bcd83032a 0x368c40b808d0ae2))) (q (q (w 0x12f434d408d8006 0x2360468eb08f2b 0x321a22bc4570859 0x1de43b787a506fa) (w 0xab423b801d040a 0x317c27d845b199a 0xa3446b88ab01c2 0xc3fe84df1d66)) (q (w 0xc26f8997011a 0x2365df83c48007 0x137e3178ceb0c31 0x282a27dca350c29) (w 0x7aa42ec2c512be 0x9dc08c88798096 0x90451a848d03f6 0xbac31788bb0ff2)))))))) (q (q (q (q (q (q (q (w 0x1bc4178829f0dce 0x226600887748233 0x278a455c62f1825 0xd1452349978306) (w 0x282e34886149337 0x1742523c5a30815 0x1a4c3614b9388ce 0x313622c842c9877)) (q (w 0x7ea62fc75117f5 0x18c464a4c8793c6 0xb0c3258ae6992b 0x32c45388c86999b) (w 0x7a40f6823112be 0x272e4e58a02990f 0x17ca658c691182d 0x17a2675c5f519ca))) (q (q (w 0x19fc30a4d6d8ca2 0x61c6434d978e8a 0x368e5948792990f 0x17d42f9803119c9) (w 0x32560378c9499cb 0xb14165829b11e9 0x311c36b86fe91eb 0x6943014c478e9e)) (q (w 0x194c6d446838d06 0x386e3648d4a9b53 0x357a711c22d0e89 0x77c0504e339a86) (w 0xfcc4b141df83c2 0x1234765887883c3 0x327c4b4829f1176 0xdc42fe4879836e)))) (q (q (q (w 0x25a612787928bfb 0x16aa73ecad50c29 0x6dc08c4e7f8cfe 0x126412386ae8233) (w 0x3ac620089669d17 0x17d226fc1b709bd 0x28cc0074ecf8db2 0x15e42b389049db7)) (q (w 0x2b7e1968ade9dbb 0x33ca5b3cb670cbd 0xfca679c8f90766 0x12340254ee38992) (w 0x39b673685b49dcb 0x1b1a1c8c39105e9 0x1bc426f4ee7898e 0x16c1fc844289bf))) (q (q (w 0x3bae31c8d149dd3 0x2412776c6390dfd 0x10ec0f54eef82ea 0x259a778c1b70ff2) (w 0x39fa203c407080a 0x12d43564e7f87f2 0x3bd604480a09de7 0x1d2277bcddb02f5)) (q (w 0xd9c7564ef98d0a 0x3ab61b9891486cf 0x303277dc2671225 0x282c0fd4efd8956) (w 0x3b4c17a86e7053e 0x37fc1e04eff8dea 0x3c0617e82810cda 0x462781c1571361))))) (q (q (q (q (w 0x31ec41141198602 0x349c4134f0587a6 0x23de47b83c29e0f 0x2962784cbaf182d) (w 0x23dc1e44f0b865a 0x3a2247bc15f11fe 0x8cc48948ff82da 0x157c744c3c90786)) (q (w 0x2234618888a9e1b 0x3c3e12381d09117 0x206c412862d1825 0x1cfc32589ac8c5b) (w 0x3c4623a84509827 0x7ec789c69508a1 0x122c24185d09e2b 0x147406d8d108917))) (q (q (w 0x17540b785e49e2f 0x146c6a784069e33 0x2b142e48ad6880f 0x157c4894f1b86ae) (w 0x3c7e3a788189e3b 0x9e43878afb1225 0x2bee1e28add04da 0x299c1e3835115b9)) (q (w 0x2b3a790c38b02b6 0x2b3e3a7830506ae 0x30ae17687711855 0x3c8e1588cf50fa9) (w 0x2a261458a891249 0xf02134c07704d1 0x1b125afc73916be 0xd6468f4f258d1e)))) (q (q (q (w 0x17cc0198cb907e6 0x1764332861f0be2 0x1a1c3428e1a9973 0x386e49787490e8e) (w 0x16d2793c0db1509 0x3a642fa4f298942 0x63c2fa4e998be2 0x2a8c1e24f2b87d6)) (q (w 0x114425e86c69e5b 0x17c43868bbf07ca 0x3cc647c81ea9e5f 0x29b45d986df1e5d) (w 0x62463d4f2f8cca 0x1c3c4f44c7b87d6 0x3cd627d86189e67 0x6dc5ce8dff1969))) (q (q (w 0x1cf279bc3030532 0x18d47974f398cf2 0x233e17e88ce9e5f 0x23279dcb9d1bfd) (w 0x11c03c4f3d870e 0x3bee77d83c49e7f 0x1c5e17e81af0e2d 0x2a8a7a0c55f08f9)) (q (w 0x2efa7a1c6bf0d22 0xf944ad4f459766 0x3d1e25e8f2492b7 0x7ea7a4c66b0d8d) (w 0x1c3c60b8f4b8d22 0x7ea7a6c66d0dbe 0x2e9439f8f4f8cda 0x3d4639d86df0e1e)))))) (q (q (q (q (q (w 0x3d4e336820f0d7d 0x31526b5c6f51ad5 0x8c435f4c558d1e 0x3d5e34986bc9eab) (w 0x30b27aac23d1ea9 0x1b1a616c1cb1da6 0x17cc21e8f59841a 0x176460f843d9b6e)) (q (w 0x176460f8d230c66 0x32f45364d238c66 0x1d2c33286d70db2 0x10f42f84cbd8c66) (w 0x3d642f9443d8c66 0x65c73f4f599b6e 0x1d0c1b48a369eb7 0x2e940fd4f5d8e8e))) (q (q (w 0x34127afc6df0e1e 0x1b7c2f885f31a3e 0x18cc332874b14da 0x3d8e16689409ec3) (w 0x3c2260dc61f1835 0xa12784c6df0e02 0x3d96051809b046a 0x16e27b3ced30f71)) (q (w 0x6644eb4f698946 0x1cdc36f8db69ed7 0x3dbe1b887e49edb 0x3a827b8c8ff0551) (w 0x37840d64f738082 0x1cdc23387fa9bc3 0xe460dd83909eeb 0x247bbc3f31d31)))) (q (q (q (w 0x19cc75389e29ef3 0x3dee1278ce89d4f 0xaa27bec4011d41 0x1bd41c84f7f82d2) (w 0x2f42ac84f48723 0xa7c4c3832b017b 0x3e0603081ce8ab3 0x2ab2583c02d160d)) (q (w 0x1bcc5b84aad8532 0x2a2e17c8a8a96e3 0x22c2683c7511a0d 0xc1462348b180ee) (w 0x2e9637a8ba4988f 0x2cf262ac62918a9 0x1bdc4914b3d8406 0x1f0e18187c29247))) (q (q (w 0x3d3250dc2fd1435 0xbe418b4f4d8c4e 0x3ad61818eb4862f 0x3bc2679c3bd19e5) (w 0x1d4c7804ef18c62 0x34963198d249e03 0x35f24b6c1a512d9 0x147704d7d8dc6)) (q (w 0x3c6e3aa8f1a9dc3 0x3ad243cc62b10f1 0x1d5447b4eb582be 0x32863768ca091ef) (w 0x349231ec63d1939 0x29b2692cc290db2 0x259a7c1c66518de 0x3d3a4b3c4a700ca))))) (q (q (q (q (w 0x3d3e39d873f0e1e 0x232242dcd2510b5 0xbd2464c1b70dea 0x3872692c6d70dc6) (w 0x36746618879091a 0x1a143408d5290f3 0x3e1610486a89c3b 0x347c35e869112bd)) (q (w 0x17c40c783f30992 0x1d4430f85d91836 0x259c2174f878cca 0x6f45124967885a) (w 0xd4c5184f89882a 0x3e3633584509f17 0xe827c7c6870e91 0x134c13443a18682))) (q (q (w 0x3e464af88f484d3 0x146c6e38f5b0e91 0x10d423183f29eb7 0x3e4e1b78f5a886b) (w 0xbba7cac6d71415 0x306a7cbc6d90dce 0x1d2265dc5d91976 0x1b9c33f82f506ca)) (q (w 0xfe406d86190b56 0x3e6637a851b0a3a 0x14727cdc0db193d 0x1fde7c9851b0fee) (w 0x2c064af8b0103f5 0x1a44659804b1b0d 0x1b7c39d4cb383f2 0x3e7e12080129f3b)))) (q (q (q (w 0x3c8a7d0c42511a9 0x34044114f2382de 0x1ea2680c8151026 0x146a7c7ce2d1f1e) (w 0x1f243e68cd10a96 0x1f2601d81ac8a97 0x10f2668c53d1041 0x10f62ec874b0cca)) (q (w 0x19942d68cf90a85 0x33e429e8d2299f3 0x33e63a586650b5a 0x187c3328cbb1931) (w 0x161c2c784509a47 0x12bc33f86ac9f47 0x20844138c2f04ba 0x14fc29e881b19f2))) (q (q (w 0x34044148813103a 0x2c62680c0030a2e 0x54c3ff4b1980da 0x268e4d18f211f4b) (w 0x20842578fa78b72 0x328429e862d104e 0x207440c82ff0e9e 0x340400185fb102e)) (q (w 0x340634886c48c5b 0x9b61e2826d1225 0x3d42316c62d1051 0x2b92489c6f50c52) (w 0x354c28d84e50ef2 0x261a6a9c5b90942 0x2b742ec870f0a0a 0x27ea4c3c3c515f6))))))) (q (q (q (q (q (q (w 0x3ea615589fb86ca 0x2b927d5ca1d0b71 0x39b62da8e6d09ca 0x2c660df84151631) (w 0x23927d6c28b05e9 0x20427d7c5211c3a 0xcb410e88c71ece 0x208a7d8c73b0e6e)) (q (w 0xac460d8fb382de 0x19b439e832d042a 0x92423c8ba69f6b 0xd941d389210e92) (w 0x3ec43b28fb50f72 0x16dc2dc8d590abe 0x1ddc2d886fb1afa 0x20640aa88131032))) (q (q (w 0x22bc23d8dce8ecb 0x147429088e509ca 0x5546e7cb6b1ab2 0xc443bb876501b6) (w 0x1bec40988151032 0x37fc0dd8fac8ecb 0xcb41ac8aa30556 0x6ec0fd4fad8dea)) (q (w 0x208c17a86731f63 0x192c3a387d506ca 0x1cfc37187010e1e 0x3ed637a88130e76) (w 0x39ee325869f1cf5 0x1b4c1488de51aa5 0x251c74c82ad0022 0x208c2ec83e70c46)))) (q (q (q (w 0x301440d8e7b0faa 0x157c7da8753104e 0x3eb440e85b70b72 0xc2fd88130eca) (w 0xe2c7474fb7902a 0x5240a988110ffe 0xe2c4c34e8f828a 0x12d40a487ff1022)) (q (w 0x5147da855f0b6a 0x20747d68e8f104e 0x17647d949878006 0x3c02d89fd039a) (w 0x65c1de8be10142 0x4e446882f505de 0x2044044838b1632 0x126425a81490ffe))) (q (q (w 0x37ac2da84511036 0x157c39385870b1e 0x514001881d0dea 0x33f2393c753104e) (w 0x5bc3ea82b11cf6 0x2c666f28bea91a3 0xab400886d30522 0xf9c31189471d32)) (q (w 0xc40e8813102a 0x8bc3d549478bb2 0x351c224828f124a 0x48c2b285750556) (w 0x206c2578deb0902 0x32944688823128e 0x1d4c41387270292 0x36c7d68fb7130e))))) (q (q (q (q (w 0x1d9440988150e2a 0x206a393c8170c5a 0x184c3d28623142a 0x22bc23b867f045e) (w 0x5bc41185d911ca 0xab4155816902da 0x147429088c307f2 0x204c40b86f50e4e)) (q (w 0x3dec1d34727902a 0x1cea3b2ce2d074a 0x39ca468c58b1afa 0x65c494494782da) (w 0x24a60b789d7055a 0x261e674816d0ee9 0x275e2d180890281 0x33f62c2858d08a1))) (q (q (w 0x351e2ec86231289 0x35f633883ed0bed 0x2342747c36504d9 0x2c6a468c6fb0622) (w 0x4ac5558beb0796 0xd741ca881b0ce6 0x208c18e81bb0a76 0x5b40b782ef05e2)) (q (w 0xa2c369829102ce 0x234419682ab0562 0x205c37a88151026 0x207439388210b16) (w 0x18b437d83110006 0x3724177439581b6 0x3d9c339873d0dc6 0x261a468c25d0dea)))) (q (q (q (w 0x1b343a482ad0d0e 0x37c0978a110746 0x261e12e895901ca 0xcb415589fb0745) (w 0x208c4c3881111a2 0x1d44413825d1252 0x1bd440a8813072a 0x1c9c410858b102e)) (q (w 0xc4440c8003103a 0xe5606d862d0df6 0x147c1d184011edd 0x348c40d882704ba) (w 0x1b4c0b788230a76 0x20742c582ab0562 0x1c9c41087770006 0xe5440c8813102a))) (q (q (w 0x18b65fe8a10872b 0x205440c833d0729 0x6ec34a8db2872b 0x19c46ff81fb08a2) (w 0x1c343ea88230ce6 0x1cec32586e30e1e 0x204c40a8c391f3a 0x2074410858b0eaa)) (q (w 0x3b0440d47778006 0x88c3698e390a76 0x3eb455182ab01b6 0x20841ca8777065a) (w 0x20544098817103a 0x34521cac0030e4e 0x1543fc47278c5e 0x65226fc62f09be)))))) (q (q (q (q (q (w 0x1dde0f28d830432 0x7ea468ccaf03cd 0x1bd467749298466 0x129c3534987836e) (w 0xd6438b8aa293f7 0x14ec7a8828110f2 0x1d542c586f505fa 0xc243a788aa90f3)) (q (w 0x2ff612c8e2c9637 0x33be2ec818913e5 0x19fc2d588bb1b61 0x1b2c457874306ca) (w 0x23426d8c6f51f32 0xab43fc8167091a 0x6dc14586e71176 0x372636f8cca91a3))) (q (q (w 0x29bc4c38075001d 0x1bd437382a111a2 0x3b4c0c08c9691a3 0x3d4077800f05c2) (w 0x3b067cf8d9c9c73 0x3bfc17a89c51ea5 0x13ec56049c58dea 0x13ee1b28ccb1b92)) (q (w 0x332e19883410f51 0x2ff61d28bfd0751 0x193c1e784a708c1 0x3d4e384854e9b93) (w 0x193c4fd4f6f89ca 0x1ea24fdcd4f0892 0x24427bdc335068e 0x5de0bb8d1307ae)))) (q (q (q (w 0x1de415a868713f5 0xaac158829102ea 0x139469987d0856b 0x2446240851d142a) (w 0x33a2699c0170bcd 0x1d963b28bfd03de 0x23447ccc0f50721 0x17643128013130e)) (q (w 0x147c3698c708027 0xcf415a48d18802 0x208c46881770902 0x145c31688110026) (w 0x23464138425102e 0x206c001853b1039 0x1ffa468c8d11f3f 0xaaa7d6cc5102a2))) (q (q (w 0x18ac7a8832d1186 0x205c37a88d10ea2 0x2346001881d0b16 0x20527dac53b1035) (w 0x234640c839511a2 0x1b4c7dbc0410a35 0x5dc24082ab056a 0x4c411833d056b)) (q (w 0x4e41384250a2e 0x33a441181770ee9 0x19fc34382ab1b3a 0x37c0978749124a) (w 0x209c009881101ca 0x3ee6001881d1f6a 0x208a009c013102d 0x1d240bb867f1b3a))))) (q (q (q (q (w 0x39406f83730eea 0x209c3b280131022 0xe547da88171f72 0x4e001881d102a) (w 0x1b3450889c51021 0x3d4419682ab0516 0x1bd400987510c56 0x20541ca8817036e)) (q (w 0x36c001881d0b16 0x271614f82f48027 0x4e40c801311a1 0x206c4118d131221) (w 0x18c431288c3104e 0x23460db8db10c56 0xe7e196839f12ed 0x205a4bbc28f0555))) (q (q (w 0x262c1cf48d191a2 0x301415a855f073a 0x206c4118deb095e 0x18ac3188625104e) (w 0x208446881b71b62 0x205c1ca88190026 0x1b9c65a4013902a 0xfe433f83650c3a)) (q (w 0x147429088e5115e 0xbf40db82b58dea 0x19fc526851a873b 0xd943738749115e) (w 0xe7406d82eb05e2 0x6dc37a801305fa 0xea2009c395102e 0xe5619d82b103fe)))) (q (q (q (w 0x20540098c771031 0x208c6898d5e873b 0x1d14339803f045a 0xe1c4b782d515de) (w 0x1c040e38efb06ca 0x3a2439d873f061a 0x24f44088e9d065a 0x205414682cd0ffa)) (q (w 0x17ec2d887550b16 0xe740098003103a 0x145c2128546873f 0x270c33b845091a3) (w 0x19fc3098615081e 0x1c04387870d0e86 0x1cec39f8f9d0dae 0x1dc77a4a4d8c62))) (q (q (w 0x54c24c87ff04fe 0x16dc2da8451028a 0x29342af85870b1e 0xc40e88d11036) (w 0x5147864a4d9042 0x206c25885b90b6a 0x296441187ff1a8e 0x2934409830d0c36)) (q (w 0x207416687fd1022 0x23ec0b3839d0006 0xe7c410893d065a 0x301277ac013102a) (w 0x3d6a77dcdeb0246 0x10c2904f0d915e 0x3b827adc0e905ae 0x1ea43d287750f36)))))))))) (q (q (q (q (q (w 0x204c3188f0d06fa 0x208c6898f5b0c36 0x11dc77d881b1a8e 0x81477a8753104e) (w 0x208447d8167127a 0x20742fd839d073e 0x4c40a828d0006 0x3b8629e881c873f)) (q (w 0x2fbc4c84ef58006 0x14342fa4fb9987e 0xab419681670e76 0x17643108f090556) (w 0x20841468d811046 0x4c58d88131dea 0xe7c1ce874f102a 0x3db2009c003103a))) (q (q (w 0x355426d439d9d4e 0x2b0428a84630906 0xe7e2c586e10e1a 0x1b5c36f87011b2d) (w 0x79c02585aa9aab 0x174420586bb0d66 0x1544644d978c56 0x18942ec8cc3130e)) (q (w 0x185424684509193 0x14544e183ed0c32 0x1b5c370870f0e1a 0x36ca77ac6250bb2) (w 0x1b7c3718701175e 0x239a5c6c701171a 0x330c6ce83f90cfe 0x2ebe0ae8c5091cf)))) (q (q (q (w 0x22ea3f3c16f0fcd 0xad2784cd850d6e 0xfb422842b581b6 0x3ef60db8db09f77) (w 0x1b943fc4fbf8c56 0x10cc21883cb07f2 0x10c41e78eb09f83 0x34b42174eb18866)) (q (w 0x285423d87f09a5b 0xbaa3f8c52111ca 0x1dac7384fc380aa 0x2a1e06d8a869ce3) (w 0x22ba7e2c1bb1719 0x1fc4472851d045e 0xd041988f8e8fe3 0x65c65a4f8f97fa))) (q (q (w 0x355c18f835c9f8f 0x1c34275855d0e76 0x174426584c308a2 0x34b428d435d8b16) (w 0x1de450a80390802 0x114422984490fa2 0x26a696c5a30b3a 0xfd47e4c02d004e)) (q (w 0x147c0ef8f9a9f97 0x1b9437484dd130e 0xdc2008fcb0a2a 0x208c6e484490ef2) (w 0x109441385171192 0x9c13a81fa83bf 0x77c1fa8087005a 0x9d621285171192))))) (q (q (q (q (w 0x9641278e250f51 0x261e08a811d1cca 0x285415481690f49 0xdc44eb80db1186) (w 0x204c12e83a306ca 0x209c261808903be 0x129c32b846083bf 0x1dbc1b887d10f4a)) (q (w 0x204c12e8e770746 0x4242e583cb04ea 0x1c34275855d0a2a 0x34b441381df08a2) (w 0x77e001881d0b16 0x10bc3698ed907c5 0x285420080390a36 0x1de44c38e2d0f7a))) (q (q (w 0x114c22487cd0fa2 0x1ffc1ae8b6b03be 0x4740a2839902a2 0x4547b78d2d0236) (w 0x120406480c3023e 0x20842c58827102a 0x4c0608003103a 0x11741038aec83bf)) (q (w 0x295c5598eb103a2 0x10943ff8a9912ca 0x3af473b4275904e 0x9143b587a70cfe) (w 0xedc3c681bb010e 0x2ae413681591546 0x204c24c8275012a 0xe2c3aa88cf0ba2)))) (q (w 0x4ac38a81df1032 0x4547b78d2d028a 0x120406480c3023e 0x20842c58827102a) (w 0x4c0608003103a 0x9741278d5e83bf 0x30fc63f899101d2 0x6bb)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,712789),(3,220453289377796),(9,1139537711398051860),(16,6789194545579405975685),(21,98967322140813),(37,963883583378350217),(41,67102393503549038198374535),(62,563005483926495249),(70,77380144655278989490208928),(72,113260906021007),(86,1121523314164293729),(89,837771247731761301),(94,117661972979867),(107,14228553877),(108,123160269340830),(129,623994323909329235074650570885),(140,9187518997881305768086),(153,441397847418920998),(187,454903698095767557),(188,10773132750418941878293),(236,6936791021115759992980),(238,8597029514596345782420),(239,42041703716986454029121693568400433185),(240,5111761501465225093730987721425028),(249,220455974060076),(284,9076626847213997645974),(287,20828717869472982687118714755260691850276870693004),(306,33852284393686771224117264),(308,72845197011121893276901521),(310,633901772789642017670159401105),(314,326695000863266699767518799671407470067716),(331,490925348289396781),(346,8523224525001704267863),(370,32989040255012),(372,105014636109975),(373,855785096552431766),(377,9076653869361651949718),(395,6752323575428915626014),(396,1035923583082487951),(401,119859586490514),(403,1108009767241474203),(404,563017031214342189),(430,2292164851277187899076103377141764),(431,138551351550132),(433,68727060832329),(435,1819489987813892140),(437,508942495712141344),(438,35737819283487),(451,106115691282591),(456,8523220018653901873302),(458,292763115857379348),(459,1076465326785740958),(461,68008866579393667404890176),(462,5192923327529889708911492072898728),(463,344407464720707777944934814762385200545854),(464,292768063861137440),(493,824246153117745284),(496,3763586205431351590988),(500,7859218307238809895077),(515,33249260460539739130445828),(517,76473450434700800018735264),(524,74357129229057803783684231),(538,954878033323925636),(542,626472924403044530714580517032),(547,8523251547150365376681),(548,224306412503116),(555,418877101442646084),(571,499771),(574,633901773564567414845756317716),(575,495443793135919174),(576,62128246087753),(581,9445746396615621009568),(604,1783487578738401321),(605,33853465129440271045066768),(615,77380144857960215047700649),(616,1044962120431878206),(623,616563963369094323335022846103),(637,42540427923886075243452760258650685606),(649,66801010733996155004666020),(677,8214628457357676143618125837434886),(678,68726725025851),(684,5071174397523272421231499501068471),(688,53332421550112),(694,13429788191944442880044),(713,138553499295956),(714,138553499295951),(716,30225949719762040749342724),(725,1071984270166769830),(726,76473745654667421699965096),(737,74357239909522245437104278),(747,222108194734179),(766,67074571862063),(775,127005875298344),(779,68725181653069),(781,454893802491289620),(790,47833118138390),(798,9335174032860353470648),(826,8449626711987856973988),(830,633901471333153050184327233708),(833,508963389318815791),(882,1022438075987951764),(899,563003834994483255),(907,4706083587042524787242653369860265),(912,68726725247036),(913,563000534513369133),(915,1153058409308151977),(946,1819516376227160096),(947,213856219611140),(948,53332018872340),(949,216055242866692),(950,30226466255621554296102916),(951,218254266122244),(952,9445602263833815408807),(953,213858904293420),(954,222652312633348),(955,586853704731351957705168593062),(956,224851335888900),(957,7748447747163028619411),(958,1139516818529370164),(959,3350793),(960,3186967),(962,3252503),(964,1153060608666992819),(965,3350807),(968,3252517),(969,62129655119919),(970,8892407130296810021038),(971,279801652919540077064142331945),(973,3252519),(975,131956831256656),(976,216057927548972),(977,213861052039244),(978,217707194990636),(979,216060075294796),(980,222105241501740),(981,224854020571180),(982,167679415926828),(983,220458121805900),(987,3350847),(988,8523251547150365327510),(990,3252549),(991,3318085),(993,9335065917328211648672),(995,3252551),(996,10847144912193109417993),(997,1783457341564592145),(998,222657145061452),(999,218259904036963),(1000,217709342736460),(1001,224307217989731),(1002,486444288650321940),(1003,69219341839917901509337148),(1004,454917444138770437),(1006,9335137994714801275044),(1008,454900949786730537),(1009,563017029805056045),(1010,18135842856281025699545094),(1011,486444289120182313),(1016,4132530087506586288132),(1017,8560329705973257527462),(1018,68723436593188),(1019,574473996904601992119080599556),(1020,8560329705973257527465),(1021,77380587633869427754893516),(1022,47832447229983),(1024,86871083065377),(1027,8855301925678172479529),(1028,900799097895395409),(1031,1080943079768596521),(1062,1080990366486618164),(1068,8855464076159572877366),(1069,5132066193082262229881420199624758),(1070,58035486826500206619902100),(1074,1157564208629153856),(1084,344405803023453769970917233110680618827945),(1093,77380439942792452984569952),(1095,1157562001754161216),(1098,125355601207437),(1100,222660030251014),(1103,35738154885151),(1104,56630687973449),(1105,56630687973455),(1106,828762948898160788),(1107,1024062),(1108,8389058591),(1109,1153058409308160169),(1110,563009333223923780),(1111,679998),(1112,8523328117690751852689),(1113,463909248217432086),(1114,56630687899670),(1115,2028384578034299038793861311807492),(1116,131401304367238),(1117,1071984270166614182),(1118,67077793439806),(1119,60477300727830),(1120,4161200150),(1121,5838888982),(1122,34088551882774),(1123,35738154696735),(1124,39881525677209560994782205536271335583),(1125,8389361724),(1126,6936791021115222950025),(1127,9335065917328345866399),(1128,136354474942537),(1129,9335174030110769250488),(1130,8053751880),(1131,5839167558),(1132,33854018585810625662386222),(1133,454910297179234340),(1134,101709120978984),(1135,74357498236005668642955430),(1136,101712879157288),(1137,1024110),(1138,7382687766),(1139,1040457420286271575),(1140,101716972797992),(1141,47834460618772),(1142,8389509182),(1143,8187813943),(1144,8389140535),(1145,9334908288592877338778),(1146,6936804533563708219540),(1147,9335065917328412975263),(1148,106115355779241),(1149,30240126828564),(1150,30240126607365),(1151,17531453764973553806098438),(1152,9445872508951536042172),(1153,62129319837744),(1154,3320765255823988736044),(1155,7932928714643804070023),(1156,959370087072440467),(1157,959366236432547972),(1158,77380144655278989490192553),(1159,9445872513898734166197),(1160,4169419072054378020868),(1161,633901773564576422045347709111),(1162,7584145470),(1163,77380587377133459514589332),(1164,9445872508950931939516),(1165,8781695141206178586793),(1166,7010591510958125162646),(1167,1153060607593250925),(1168,745534),(1169,67103315980377507874783391),(1170,507955),(1171,1139534415481462938),(1172,105015844151468),(1173,46733808001044),(1174,8523301086745796616327),(1175,483359),(1176,77380587593332631719485609),(1177,5838921759),(1178,7932928714643804045462),(1179,72845197092194933510815880),(1180,117110136283270),(1181,53330676514871),(1182,32989040254996),(1183,8389492796),(1184,136901613240372),(1185,35737819299878),(1186,8560320698775009566884),(1187,727939572700690847966047551493),(1188,9076816018191838306482),(1189,68723033915428),(1190,45633759518740),(1191,86867928686625),(1192,4362526742),(1193,56629211357225),(1194,35737685065760),(1195,7674638247921714266145),(1196,35737349390367),(1197,9335097462319832735945),(1198,86867257516055),(1199,139100905971886),(1200,9335097462319832735908),(1201,76171182117838041390874820),(1202,109960826789897),(1203,2292135137996457148764911801876486),(1204,62129655259183),(1205,623994324093810174514053849224),(1206,56628540219439),(1207,34088551882790),(1208,454892702644117542),(1209,810742502202318997),(1210,53332018856001),(1211,32989308690452),(1212,454914145604149301),(1213,454917442998018089),(1214,59380406575172),(1215,486444291267928132),(1216,454910296977907782),(1217,15905824860),(1218,74356022284786947610296468),(1220,6510313537),(1221,2056254),(1222,4362510367),(1223,8389492828),(1224,35737819324454),(1225,54431530385428),(1226,9335160511064878760114),(1227,9335097462319832473769),(1228,53332018872373),(1229,8389304385),(1230,3691388975),(1231,562985691106377760),(1232,563017031214440493),(1233,77380587377133459648290849),(1234,508942496047636512),(1235,68723168157716),(1236,436899746289025041),(1237,8389402656),(1238,486444289657053225),(1239,508942494772543496),(1240,62128916791313),(1241,454914145604223049),(1242,414377898519330836),(1243,9445602263833211363488),(1244,33854018585804027250196524),(1245,563017029805252677),(1246,81919790981188),(1247,846777897297813668),(1248,571996610207115187458072174742),(1249,1040433780048076967),(1250,9076653871010919268502),(1251,508960089106333704),(1252,508960089106333764),(1253,4612194984565687418948),(1254,106115557138606),(1255,68725651431484),(1256,563000536661000252),(1257,508960090381426720),(1258,53332018757652),(1259,68009715161141307633746065),(1260,1121499673590669445),(1261,900812295524917382),(1262,828761849185280148),(1263,846776245680496677),(1264,1121499673590669476),(1265,9335097462319832473764),(1266,6510256160),(1267,10134151238),(1268,9224227824150620070042),(1269,1121513419029667974),(1270,1067458677488173236),(1271,4501510013223724130348),(1272,30240126844950),(1273,8560320698775009263749),(1274,454892702174330888),(1275,68725651243059),(1276,563000534983155732),(1277,15053052131384805146697),(1278,9224480046622218576019),(1279,130300517253180),(1280,6510313503),(1281,563017031214735452),(1282,292766963879641105),(1283,67625804243023),(1284,9076816017641746686098),(1285,74357830281905344559308966),(1286,8188207151),(1287,1153058409375260853),(1288,8187813919),(1289,8486403092793753395252),(1290,1787976885721022468),(1291,68725315903541),(1292,495452589698629654),(1293,9445872482560169549984),(1294,436896998047211552),(1295,8188207207),(1296,1121528813870391480),(1297,105565935476894),(1298,1121523316177813670),(1299,117658348609669),(1300,454910296507842580),(1301,118209782145156),(1302,4612194980717128228900),(1303,60480052568102),(1304,8412562077158187901096),(1305,9076694401758298259591),(1306,131957435981998),(1307,4095641104608263618604),(1308,463918595274489894),(1309,8781695141208258961583),(1310,62129320009798),(1311,62129655570480),(1312,67627347927110),(1313,16107036775),(1314,77380144655277889709932703),(1315,76473450434699699634307231),(1316,8389304373),(1317,563017031214735420),(1318,42540427928835115022181088883748626519),(1319,8523251547150365278295),(1320,4888516330822665503396764843049092),(1321,9076626847213795205143),(1322,508946894630821896),(1323,508946894631018513),(1324,9445602263833815277713),(1325,71938096822548198350643345),(1326,633901771609009859601386586180),(1327,9335137974922451017888),(1328,8523251547150365376687),(1329,56630687752199),(1330,626473226044032464683850154116),(1331,77378373745326616365760657),(1332,66498779337617297264885796),(1333,6936804533563036868742),(1334,9445872513900143747260),(1335,9076843046387410083975),(1336,1022420481855627428),(1337,360328106927792145),(1338,1085473625753428145),(1339,8523224525002509566087),(1340,869299744128032949),(1341,9445818439364641202336),(1342,9445872497403912102053),(1343,8449437547608159715461),(1344,9076874545743393079471),(1345,76473819184913246393303190),(1346,8523251547150365401238),(1347,828762940978290711),(1348,1107986675685179443),(1349,1040432131384615062),(1350,463926292795170823),(1351,463926292795432998),(1352,1139531664621158509),(1353,8389140511),(1354,8855301943827497287845),(1355,9076820505846466666662),(1356,131951059410985),(1357,6494006103054195196039),(1358,77379554359465331444252831),(1359,131954818285649),(1360,8892375604550803497161),(1361,139101174472878),(1362,9076870068535266418886),(1363,77380144655275690485457056),(1364,1130533264211607716),(1365,77380587570812985120686244),(1366,959367338091946117),(1367,67077793103919),(1368,108309143920738),(1370,454896551270432809),(1371,88859848212345678522023959),(1372,9335065917328413089937),(1373,990909030103941189),(1374,4612194980714644938793),(1375,16040017982),(1376,1130530513351917630),(1377,846777897163571333),(1378,633901773084789919550507647136),(1379,3136320334185749331972),(1380,508960089106317320),(1381,56826302738913760392159300),(1382,1080994217999302821),(1383,76473745681688467896443048),(1384,382843355748802580),(1385,31131979875570177766735876),(1386,131399223705648),(1387,633901773084911518939671339176),(1388,91812442480676),(1389,91820294275113),(1390,106115355779217),(1391,7121271971551084273725),(1392,508963389520142377),(1393,609139043400997661833436709030),(1394,1837530776884428881),(1395,1139540462862303411),(1396,495452590638030889),(1397,7932901679850289528979),(1398,37480722248671019093557292),(1399,47832917008403),(1400,74356059178275094828146838),(1401,968380035039142047),(1402,53332421550148),(1403,633901768398830479986183807017),(1404,869298094457921700),(1405,5192923328738667792424151628906641),(1406,666600918867165236),(1407,8855513621256522236069),(1408,9445872497403442348204),(1409,6510305312),(1410,224307956162592),(1411,13221855373),(1412,463924642386993193),(1413,7382425631),(1414,9335043396576731840592),(1415,247725470047715335),(1416,130299712094288),(1417,96114140846670166331080734),(1418,58337607596435821894566047),(1419,9076667383459068944534),(1420,1764772674006149489206113163427844),(1421,1139547610426122409),(1422,68727060865084),(1423,9445602263833278414911),(1424,68725651243067),(1425,8389361723),(1426,68727060791341),(1427,68727060865116),(1428,8187682863),(1429,401455),(1430,9445818463005818880111),(1431,74960485212607560323203220),(1432,37480832969667857997201452),(1433,4575283472122811891761),(1434,37480832969667857997201457),(1435,90712461066248),(1436,33853243727977340482420752),(1437,3959873574),(1438,37480832969660160073408558),(1439,25390246441303524251942918),(1440,869298094457921684),(1441,71937838568131166416920721),(1442,1139542110049312935),(1443,463909248888660009),(1444,247725470584791078),(1445,68726255427661),(1446,72846562344937013135351984),(1447,56631425687559),(1448,59380540940324),(1449,1139516820879220884),(1450,11953868506667541897220),(1451,59380540940356),(1452,14610258205025279508553),(1453,1139516820879220900),(1454,55531578957860),(1455,5192923331761461956805541234081951),(1456,42540427871886547525338012640223690902),(1457,633901772789619494721535385668),(1458,77380587498735597255950484),(1459,33853944789819433645621292),(1460,507963),(1461,532539),(1462,59380406452275),(1463,454917444139106381),(1464,1071983720276877513),(1465,56631627014151),(1466,990910129817288852),(1467,72846340826363998915141768),(1468,8187945039),(1469,67076719501344),(1470,68723839295520),(1471,563009333827764284),(1472,108312969494662),(1473,2089311044680134223620899460161575),(1474,74357461157846294518423702),(1475,68915560935102388437680260),(1476,22542538678277),(1477,7932969250889076744342),(1478,1130530512345284695),(1479,74356870862035935812698271),(1480,68723839205408),(1481,77379997225459182223335584),(1482,12684599388),(1483,7382483003),(1484,8892371093253319286929),(1485,9076653868811559428119),(1486,9334921796642577686697),(1487,33853944789827131569438764),(1488,626470506219228780348556173457),(1489,1819489987478298665),(1490,8892375605650314944687),(1491,3320765255824458498092),(1492,50583642480708),(1493,77380144655278989489987729),(1494,463926292258414633),(1495,76473450434700800018342033),(1496,5192923330552536312854939442921660),(1497,9445872508951535780027),(1498,33854018531762482197364752),(1499,75264044833085625088704680),(1500,9445872513900143411373),(1501,77380587633869974691815598),(1502,68725986992160),(1503,132504104681649),(1504,55617265986633109827395657),(1505,4612194980717128228932),(1506,609136625549358428175966994566),(1507,7382507551),(1508,463901001410486308),(1509,68727060881470),(1510,138555311235258),(1511,508966138433806377),(1512,62870636662092569238446220),(1513,39881059090164791792718440508716843144),(1514,131957436063918),(1515,1067478469435760772),(1516,12027664488512367419431),(1517,463904850171019311),(1518,463901001544548359),(1519,56631426162767),(1520,7674638256168252850309),(1521,88255311515560969450618884),(1522,563017030878896181),(1523,138555311210687),(1524,981902380739747991),(1525,1992383480595044417540),(1526,53331213156369),(1527,727939573918184966781059522583),(1528,62871669684270893737582734),(1529,6510256193),(1530,563012083211083824),(1531,9335178533710866424028),(1532,1067415238993256465),(1533,9445872513900143747292),(1534,1819516376227217440),(1535,130298906689604),(1536,8389402677),(1537,131404995559591),(1538,62128917127200),(1539,508960090381090833),(1540,454914145604149268),(1541,9335178527112722612397),(1542,34155475209904794563493932),(1543,990912328840544404),(1544,8892375604550803300525),(1545,633901772789619450735701172265),(1546,1153058409979633848),(1547,9187550532977523703905),(1548,53331683188767),(1549,1085497268072390820),(1550,9445854497302611009720),(1551,1121526065091354820),(1552,66498779337626646268231814),(1553,824246153117843588),(1554,100615985488004),(1555,9187519006128649724039),(1556,9335174032860353700024),(1557,42540285907390561996526975170991505576),(1558,455617249159663426611051831332),(1559,1121527164602982497),(1560,1153058409308528824),(1561,8188207183),(1562,454917444139032612),(1563,58337681405932864185557137),(1564,9445872506202488479932),(1565,77380144848943670346776751),(1566,9224480049372071608498),(1567,35737819324438),(1568,4612194980714980483113),(1569,7268863942938726662278),(1570,544758000333941088814342766726),(1571,9335174025162362724533),(1572,5704687637),(1573,62128916783121),(1574,490934695480574020),(1575,53330676473909),(1576,76473450434700800018350225),(1577,8389361729),(1578,9076883578784056991945),(1579,8781695141208057897161),(1580,114903864623172),(1581,46733606690866),(1582,70126147096801536703266948),(1583,9335178533710396661980),(1584,9334881264245931360420),(1585,71637304411861567680061588),(1586,9187347846801680384148),(1587,292768063391268881),(1588,609139043437913678975786860679),(1589,74357461301979076927676551),(1590,9335137996365948010660),(1591,71335183677961894706487477),(1592,35737685082132),(1593,139105066508434),(1594,14026547292),(1595,35737819324436),(1596,77380144848956864553558185),(1597,1040457421494231173),(1598,9335178524913699397813),(1599,35738154885168),(1600,1153060608667254995),(1601,1135039063399170237),(1602,508967236401635369),(1603,76473118411300978417803400),(1604,14647102120587555913734),(1605,9445854497302006735029),(1606,77380144848956864486310063),(1607,53330676457520),(1608,9150634525732254580777),(1609,53330676531260),(1610,8523301086745326813319),(1611,70126220762173494038659208),(1612,9335137994716412084412),(1613,7932955736241568268438),(1614,9335174032860353724600),(1615,8523224525002509721750),(1616,1139547611097522360),(1617,30829748465705265861550086),(1618,29140078370836),(1619,846777347407683732),(1620,1031424932129874068),(1621,8560320698775009263765),(1622,69822882502617717389164677),(1623,131957436039345),(1624,75264524646616316440338529),(1625,40047699464041621140919992578110488745),(1626,8523251547150365376678),(1627,3320765255824324354092),(1628,42540427911503954656738780763856994472),(1629,596758434119240263244606505128),(1630,76473745681695617137934504),(1631,463926291520200745),(1632,67623992074276),(1633,1040457421293019305),(1634,563003285440069692),(1635,959366236768223379),(1636,626473226191728016115015000223),(1637,222105711386670),(1638,76472675504795624666333293),(1639,391858251249369095),(1640,16711852128),(1641,130298906689572),(1642,6510256159),(1643,68727664902209),(1644,77380587593330983257538729),(1645,9335097462319832539309),(1646,1256566424953634897),(1647,131957435777167),(1648,490936345016475718),(1649,131957435982001),(1650,70126147164364328548991125),(1651,8389533799),(1652,1819489987679658030),(1653,70126147164364328548991108),(1654,8449599694789079015572),(1655,8560329707623531487365),(1656,175378145067084),(1657,77682560577619534850367654),(1658,1153060607592603709),(1659,131957302001805),(1660,5132066196709740795620991763382440),(1661,1130524467044843668),(1662,139103322218702),(1663,14026547232),(1664,77380144830941916288123055),(1665,77380144848956866029813934),(1666,954875284611965093),(1667,9335137996365679403184),(1668,53332488462357),(1669,6510059541),(1670,9224493560170953719986),(1671,633901773121805020831254225044),(1672,828762946817368167),(1673,454892702778163205),(1674,1153058409375260841),(1675,77380587593332631719485585),(1676,75264524646616316440600673),(1677,9335174032860353331369),(1678,9224480048822248685746),(1679,1153060606586691772),(1680,995412079304810661),(1681,626470506182461410585037144232),(1682,1130507972356915350),(1683,1139547611097129129),(1684,495452590436966473),(1685,495452590638293065),(1686,2509137403264079011572608015360222747439546372),(1687,66498779058360583853776966),(1688,9445872508950931742893),(1689,454917440850173957),(1690,66498779337646440900370566),(1691,47832447107091),(1692,563017029335531597),(1693,74357498236005667501957255),(1694,88255274414892394825711620),(1695,563003284634468369),(1696,62128917127199),(1697,62127776063527),(1698,7583981647),(1699,1040457422299799716),(1700,84023517582450822507380754),(1701,279804977871408416812245041188),(1702,47832447107103),(1703,901211),(1704,68010268423848631332905102),(1705,2292164854300314158882468329996292),(1706,1130531065322324030),(1707,77380587633869427217891501),(1708,6510190624),(1709,16711852118),(1710,14295171158),(1712,53330676514847),(1713,18611017558423014092934938014148599854),(1714,9187564043773250863158),(1715,47834258989063),(1716,16710811732),(1717,71939646596753318401589398),(1718,508962287793840164),(1719,27203967239142594794635270),(1720,8892402627796626940069),(1721,247606143699950350403966746630),(1722,17531416839961858464342022),(1723,508967237542551600),(1724,14905261978522136944672),(1725,8389402689),(1726,9335083949870810767524),(1727,77380587570810235804811452),(1728,454892702778335252),(1729,8560118009301034123397),(1730,1153060608667254963),(1731,71939646596761015184359593),(1732,9445800424966601416864),(1733,47834259382345),(1734,454896551270432813),(1735,1031427681043259561),(1736,74357498236005668642668679),(1737,8560329705974398263431),(1738,941292458858586129),(1739,191585055290438824689991082540767019997303627431837856),(1740,3726656680787848798228),(1741,9076870068535266394151),(1742,1071983720276615337),(1743,4990062091780815605130976052953223),(1744,30830929165428868883472390),(1745,67077793480751),(1746,463904850171043881),(1747,508963389251854384),(1748,37783101318059662709833774),(1749,463901001410486280),(1750,549711270910478344857154936974),(1751,103912238358629),(1752,1044962119425245271),(1753,589329282504707861550000816215),(1754,954875284611965077),(1755,71335183677961894102401192),(1756,47834259185683),(1757,121502545084448),(1758,626473226450000462390811525308),(1759,4362469407),(1760,108312298430598),(1761,14831853600),(1762,26391030702085),(1763,4161200166),(1764,4169419074803425943564),(1765,1121520016099434630),(1766,55531914371117),(1767,3579060199204315201558),(1768,56630687899710),(1769,3800484172986658979881),(1770,37782252628212986168188974),(1771,3800484189480675614761),(1772,56630687899686),(1773,161082346160172),(1774,68726725238869),(1775,1112492474403037348),(1776,30829600855720029130375172),(1777,309518561313305554164793163820),(1778,391858250309730311),(1779,508963389520404553),(1780,60480052453449),(1781,62128917282889),(1782,34156176249234388490338350),(1783,1035941177416278159),(1784,454910297112125460),(1785,55617265986633110162939977),(1786,495452588557590569),(1787,8188125263),(1788,563005484866117705),(1789,6107619398),(1790,56630956449865),(1791,106115691372716),(1792,19647184611749197334495236),(1793,454899299512557576),(1794,7382507579),(1795,62128246104143),(1796,309518258602149726851275538476),(1797,7010591510957722427527),(1798,68727664902229),(1799,37782252628212985899630636),(1800,283753167957860360),(1801,143617668984422448746939432964),(1802,508942496182009897),(1803,68726724976693),(1804,1783487582295244844),(1805,4169419073702907379743),(1806,34156249905595844747378692),(1807,508942496182009901),(1808,62129789599789),(1809,67074370428967),(1811,454907547997511750),(1812,30829748429675369062522886),(1813,563017031214809165),(1814,222105711403052),(1815,508967237945180222),(1816,47833118335007),(1817,279805279438555332391464910852),(1818,35737819324464),(1819,74356059178275094828253334),(1820,574474000741979680196294533256),(1821,51131653275669),(1822,490917101146767368),(1823,77380144857966263972266129),(1824,67627347927078),(1825,7584145446),(1826,33551012273072582468943916),(1827,463918595274367017),(1828,418867754385711137),(1829,6510215199),(1830,14647106637931078631428),(1831,56631426015279),(1832,19647332235249081842548777),(1833,212944427136656478618158940164),(1834,463906499438485545),(1835,414377899861377029),(1836,56826302738913760392159305),(1837,436884902143926289),(1838,53332018733109),(1839,98531217785703672605704233),(1840,563017030409134125),(1841,1819489987478233120),(1842,35738289045525),(1843,15089828495700107870212),(1844,8389255239),(1845,68725315878991),(1846,8276030289351413577713770916544518),(1847,68725584339004),(1848,252556090025577527100190015492),(1849,88859811120683203371794438),(1850,9335007370533190148242),(1851,391853304319385607),(1852,626466576952146184164456439976),(1853,9335043396576731832401),(1854,609136625549358410579149946928),(1855,1044962118283944007),(1856,67077591801911),(1857,418870503500283925),(1858,9335083949869669654692),(1859,483383),(1860,77380587498735597725876384),(1861,114910844297324),(1862,454899300049461268),(1863,633901772789642016568768602175),(1864,382851052867166270),(1865,1085497268072390852),(1866,77380144799411771899748512),(1867,123615875099843272185790470),(1868,626467786025566774630070681732),(1869,1319616817119240233),(1870,106113677393950),(1871,10773389486384832880644),(1872,1992383480595245744132),(1873,106115288703030),(1874,16912318556),(1875,77380587552798587014054061),(1876,7010591510957521100935),(1877,508966136890007593),(1878,62129319714847),(1879,8388993063),(1880,2048746225472978488259036617703428),(1881,391858251249393671),(1882,8892344059559182409887),(1883,1085493419445690537),(1884,360328107061862407),(1885,90716957876322),(1887,563000534983155748),(1888,8855477612801408032937),(1889,56631627382820),(1890,12080291861),(1891,391858252457369607),(1892,1040457421158785193),(1893,132503634845865),(1894,72845197060661489580671112),(1895,1112516666678870180),(1896,391858252457172999),(1897,105015642783903),(1898,563000537063768090),(1899,114903864606728),(1900,454899300049502253),(1901,74356280539203979342659716),(1902,37782363340203724858834988),(1903,10847144917140509089798),(1904,16711950420),(1905,72846082621492610465308804),(1906,1076477972109123721),(1907,77380144848956864352297136),(1908,8560226109437797523465),(1909,1153058409173934249),(1910,9445854497301805334697),(1911,250091091644622525645818544165),(1912,69823804916390844010201257),(1913,508967237542346769),(1914,5132071145447509560596275303620756),(1915,30225285519868054475153412),(1916,7583948862),(1917,62128917127229),(1918,279803768650427388405402288172),(1919,596757225156310956348273844374),(1920,76473450488728050480898217),(1921,62128917061649),(1922,69822697967620231667458117),(1923,1139547607204700272),(1924,5192923329041268353362563037552806),(1925,9445602261633114185789),(1926,1044962112981942327),(1927,97309530816520),(1928,14631403599),(1929,1076487319165960367),(1930,8818584118607547416748),(1931,6789226039986243690578),(1932,486445391383273513),(1933,76472970819338938235658408),(1934,9445872479810987868253),(1935,141304224751680),(1936,77380587377133459648798865),(1937,77380587498685011130130452),(1938,77380144830941916288377008),(1939,8523251547150365401111),(1940,62128917282895),(1941,8560320698774204096645),(1942,77380587377136757714043040),(1943,77380587593330981982445756),(1944,70124818818631641123307656),(1945,9334908288592877379738),(1946,74357793388417197140197542),(1947,9335092938926110187689),(1948,626473226597592430477972045996),(1949,9334921801040758481065),(1950,633898145016036473604085645471),(1951,900802948266795140),(1952,633901773564567401644704571412),(1953,5192923329041194570895914067009712),(1954,77380587593330981445533873),(1955,77380144830941916221218992),(1956,77380587593332631719747760),(1957,1085498917339480236),(1958,76473819477679111768170593),(1959,9445872508950931800238),(1960,5192923330552536312854939442839735),(1961,50583642456090),(1962,9445818463007429484711),(1963,77380144848956864553672879),(1964,5192893616968946859784893688610984),(1965,47832447205383),(1966,4501469474229873811500),(1967,626473529050466816413817823404),(1968,76473745654667421163258044),(1969,136901614297140),(1970,4868293345967529398097962876371080),(1971,8523224525002106986646),(1972,53331615809553),(1973,34155880939180379420876841),(1974,5192923327529889708908190853595304),(1975,50583642497050),(1976,148570336168010611489771765766),(1977,2619680869340852428804),(1978,77380587633869427754893521),(1979,42041541452770861791971978035911262340),(1980,42041541452770861791971978035911262343),(1981,222105442885678),(1982,215423632351545004155738431492),(1983,270245118056177705),(1984,328789163828887559),(1985,5192923331761462132468469508546741),(1986,508967235126427693),(1987,626470506182461410584500437173),(1988,9187519006128850985095),(1989,9335079424828760301736),(1990,1139543212782469326),(1991,222108932644896),(1992,9334881263145949929620),(1993,8560329629549413802039),(1994,75868987556423631027691686),(1995,1022421581367271574),(1996,8523220018653901873287),(1998,1153060608063275196),(1999,15100207176),(2000,13489864788),(2001,139103053717710),(2002,9664471073),(2003,77380587377133459648290896),(2004,609122116668293273752850309140),(2005,53332153065504),(2006,626470505961068953750324387873),(2007,34155364461853368654020612),(2008,1040433780786299047),(2009,125347882672165),(2010,15101239368),(2011,47834258923527),(2012,727939573918230007726008025128),(2013,1031444175731146949),(2014,1044962119425269847),(2015,1085494516071604311),(2016,38552297659139003187809657206296092680),(2017,7342659926432953974919),(2018,1130530512345358423),(2019,8523251547150365376551),(2020,7674732831760427630725)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2691909,get4 s2691909 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2691909 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b7c30e81d70c25 0x18946c341d78dae 0x1cec3fd8d5706a2 0x9d440988f703ae) (w 0x1c5426184870906 0x1d54001881d0b16 0x11843d341d78932 0x56432583cb0f1a)) (q (w 0x13ac04a87370a2a 0x75c22884db0e1a 0x174424c84250256 0x34b40a288190eaa) (w 0xc40e88210b16 0x119c6408514812b 0x174404a815988c6 0x205c1ae88190eaa))) (q (q (w 0x4740a285fb03be 0x4547b78d2d0236 0x120406480c3023e 0x20842c58827102a) (w 0x4c0608003103a 0x46e3518d2e812b 0x27ec69688c91045 0x1eac0ae811b1a9e)) (q (w 0x10041b488130ffe 0x9741308259049e 0xcf44aa8775074a 0x30428b80c90186) (w 0x209c3b28481084a 0xc40e858b012a 0x46e4108013102a 0x3ee20efc4e50a39)))) (q (q (q (w 0x97412787a50f36 0xe941d3832f0676 0x17ec08d881706de 0x25604a8827102a) (w 0x1c3433f8b110e6d 0x2a8c22881bb1686 0x9b426184cb076e 0x174424c82751572)) (q (w 0x20742c587151a5a 0x57c41384810006 0x233c409838b0eaa 0x146c7be851c8237) (w 0x324061811b09ca 0x46e09580c1059a 0x119c38681d708a1 0x20742c58c390e76))) (q (q (w 0x262127c7550006 0x41c0808047160e 0x13ac2ae81410a2a 0x136c22880870e1a) (w 0xd64212851703ae 0x93c1db83ab1546 0x1d540af8d2d0ba2 0x9d6001881d0b16)) (q (w 0x9d426d8add078d 0xd440ac838703ae 0x34b42e8824f06b2 0x1094001881d0b16) (w 0x1e920acc75502be 0xddc2eb8f7b1b1a 0x1b5434387750ede 0x1c246a78eb30e8e))))) (q (q (q (q (w 0x12042fd815909ca 0x32440b828d104e 0x25440c811b0186 0x208440a80130182) (w 0xc40e88211f6a 0x46e0a28fac812b 0x1dd402fc05f1f81 0x95c40987a90c56)) (q (w 0x17443ff849904b6 0x5663a8858b18a2 0x18ac3ba84a900bd 0x95c40987a9120a) (w 0x5640ae87ff04b6 0xe941d4837106d2 0x20742c58d2d0236 0x3dcc28d405f8006))) (q (q (w 0x2de208dc4e50fe2 0xfec6c58d2f0d96 0x20742c5805f02b3 0x30c19e811b0006) (w 0x3042fd82cd0192 0x1a7440a812b0026 0x26740e481aa80bf 0x1e6419e8e650552)) (q (w 0x26441b7828d0ed6 0x30fc07480e10192 0x4c2fd805f102e 0x1264758405f902a) (w 0x34b462885d112ca 0x1d44001881d0b16 0x208c08d8159084a 0x204c69180c90186)))) (q (q (q (w 0x3042fd82cd119e 0x20742c588150026 0x57c34e812b0006 0xc344e18d968237) (w 0x2f5c1c383c70066 0x145408483590d76 0x157439d873718be 0x1324228870d09d6)) (q (w 0x57c52387510ba2 0x1a4436141598b16 0x30e43878aa3177e 0x16fc228866b17ee) (w 0x291c08d81590b3a 0x109402f881902be 0x162c00980c10a2e 0x3ed43a88003103a))) (q (q (w 0xc40e8821012a 0x2564c6881480bf 0x1abc35686571c31 0x46e3e884b9094e) (w 0x5663b780e51429 0x6dc4738b8d0ff5 0x1f4408d84531026 0x72a0ebc8270902)) (q (w 0x1ee446e84b902d2 0x1e943cc81fd035a 0x1a1c3b580db06ca 0x353c768851d0e8e) (w 0x5640eb84e50e12 0x20643aa80c90186 0x1ff44978817012a 0x162c40a80130bf6)))))) (q (q (q (q (q (w 0x3ed44138003103a 0x21e20ebc003103a 0x19b4583424f8c56 0x1c342758bf70a2a) (w 0x28c05084930b5e 0x13540b082830ba2 0x1d442c5805b12ca 0x1fc40728e7084af)) (q (w 0x348c411816f04ae 0x145c166824f1026 0x20742c580c10bf6 0x25440c869d0006) (w 0x30c064881103ae 0x25621288150026 0x25440b80e70fe1 0x20440eb869d0bf6))) (q (q (w 0x3ed440a80130192 0xc40e882100be 0x25608f8dea80bf 0x18c47de41d7980a) (w 0x95e7508fae849f 0xf46768fb30399 0x147429084dd0086 0x5bc6a3882284eb)) (q (w 0x342c154435d82ce 0x95c1ae8de50da6 0x206c413824f1026 0x75c06180c9059a) (w 0x205440e805f104e 0x95e09580030026 0x39b2230c4e71b71 0x1de46a987c5023e)))) (q (q (q (w 0x3d6c23080c90ed6 0x17ec12b8817051a 0x205402f882703ae 0x39413a42578026) (w 0x5242db8d530abe 0x93c40980c90186 0x207400980c10bf6 0x206c41388150006)) (q (w 0x4c02f882703ae 0x205a127c2571022 0x95c408824f0ffa 0x2c0c5ac424f902a) (w 0x234212bcd590b72 0x1b4c15442758b62 0x1142249c33d0fee 0x91c2c3858f1e8e))) (q (q (w 0x1d4c55181cb1226 0x2054409835d0c52 0x32406184928997 0x206c1ae86290256) (w 0xc40e8fbf1026 0x1d244908bb48927 0xdcc60c8d591cb6 0x20642498811129e)) (q (w 0x36c40cb81bb0996 0x204c13a881b0c52 0xc40e80131f7e 0x3b32249c69d102a) (w 0x59c36285ab0872 0x2a8c15489c30d22 0x2934196835906a2 0x10e63a986290502))))) (q (q (q (q (w 0x5141378f1d0b6d 0xaa419683c30782 0x10e4409830d06ba 0xd941b788190ea6) (w 0x9d440d86291e1a 0x205c14687fd1022 0x17c2d8824f0926 0x17e40a8003103a)) (q (w 0x146a127c25d191d 0x22bc3a481971cfe 0x209a13ac36f1286 0x207429e882103ae) (w 0x235402f80130006 0x75e001805f0df6 0x2fac21cc0610399 0x17ec6d887f1032e))) (q (q (w 0x30c19e8d61059a 0x2064411816f0192 0x349c17f881319f2 0x14f441088150a2e) (w 0x2354313869d0026 0xc40e853f0df6 0x124e02f81d71942 0x2ad213ac28d04e9)) (q (w 0x6644b744cb823a 0x132c12b455d86fa 0xa343f880e90ede 0x33e441180c30192) (w 0x9d440c88e11636 0x235429f8493102e 0x75c34e8ca10c4e 0x1bec40a85fb0a2e)))) (q (q (q (w 0x207402f853d1042 0x2412009c0130006 0x984401405f8aea 0x1843ba41d784ba) (w 0x1cdc14f89ec84eb 0x124e69282f50e76 0x3eea02cc49500b1 0x355456086490836)) (q (w 0x16430e44cb8e1a 0x285408d40598836 0x26a2d7c51d09ca 0x3a458745bf810a) (w 0x175c74388fe8baf 0xcb43f046bb851a 0x1fc61c881fa8f1b 0x1f843fbc0c11575))) (q (q (w 0x19b479e48799e46 0x232639d873f0e1e 0x3dec06180c90ee9 0x1b8c38787f091a3) (w 0x1fc639f873b0ce6 0x30ea473c28d1569 0x23de55187350772 0x2cfa489c0c91a25)) (q (w 0x32ea4c3c2b10522 0x26b24f6c6650c3e 0x129471347f78fee 0x13743678a68949b) (w 0xa0418183c094d3 0xc0c0bf82c29567 0x144e28985f6961f 0x2d7c1c386e3161d))))))) (q (q (q (q (q (q (w 0xd5c14083031566 0x14540058bd6961f 0x206a059c0b30546 0x20440738825116a) (w 0xc247764b11902e 0x203625a880c9687 0x204c40881a11a99 0x1bc440b86ed104a)) (q (w 0x2de63fe881096b3 0x2a3a5c6c6d30a35 0x23da5dac2ed032e 0x161c2c78451098a) (w 0x2d443258bb51b0a 0x23de52f816f075a 0x1314361867f0c01 0x1cfc2c3858f08a2))) (q (q (w 0x23dc1e08dff0cda 0x58c40d828307fe 0x175417f8a5f0c7a 0x204c2d88823102e) (w 0x328231ecb5916f2 0x23de40b882505fe 0x29b231ecb790c7a 0x33e45884b598dbe)) (q (w 0x32f4614853f05fe 0x1dba31ec5170c7a 0xddc3d2826500c6 0x34dc2eb855d0406) (w 0x374c78c896f039a 0x18e0b7828d0342 0x26a2588c32d0551 0x26a65d587ff02a6)))) (q (q (q (w 0x19b439d83870abe 0x34642284b799e9a 0x1ce42c3858f0dbe 0x23545888b790e7e) (w 0x5bc03188250c4e 0x1a7437d80031046 0x18e409828d0732 0x235425883ff0861)) (q (w 0x3c8429f87ff12ca 0x1bec001881705fe 0x18c47b80631026 0x1afc243845080c7) (w 0x1b7c53683b70d8e 0x161c2c7850d0be2 0x19943198cbd1852 0x18c31e43b78b5a))) (q (q (w 0x14342f84063876e 0x18f633288d3076f 0x2fec66c870d1f75 0x3eec3868bfa91ef) (w 0x30bc60f868f0a1a 0x245eb4b118cca 0x2f5e566873896f3 0x19b435b823f02c5)) (q (w 0x225439c8b5f1776 0xf0463282cb0dc6 0x2b5c6458bbf0a1e 0xc145628acf1f16) (w 0x1b6431e423f86ae 0x18cc567cc290c7b 0x8fe40c8305047e 0x319416586e317ad))))) (q (q (q (q (w 0xc1456b858f0a1e 0xf2c4d64b5f86ae 0x26b6370864b0a2a 0x1b843688cd317ed) (w 0x5bc2c58879156a 0x30e44d6873a97af 0x3c8c0608bd7065a 0x30423e49ad8b16)) (q (w 0x12443614bd78a2a 0x17dc4b985149833 0x1b0c3498aa29853 0x31961a88bbf0982) (w 0xd445518bbf1875 0x32060d08a8e9877 0x2d6c17b8ac30325 0x291a647c3570532))) (q (q (w 0x32ee49988111d3a 0x1c3473c8ea308a2 0xd5c61c866b121e 0x2aec5b14cbd8b16) (w 0x336648786e106ae 0x33e60b883d70bcd 0x2a3a685caa31e9d 0x294e1ff852114a6)) (q (w 0x265c7658c8d03f5 0x18dc33286df0e1e 0x18ac0d985aa991b 0xa8c20f86eb0df2) (w 0x178c00580090ba6 0x30428a83cb07ea 0x1cec325832d0556 0x113438684eb17ee)))) (q (q (q (w 0x1b0a1fac1f90b16 0xfd4228866b0992 0x2ca1fac281099e 0x1bac35887770a76) (w 0x162c38684eb17ee 0x2094695881a8167 0x114468386410993 0x8f42ed86f90166)) (q (w 0xa341fa867f0d22 0x342c0fc82810a2e 0x205441182cd0b16 0x289c79f8a508167) (w 0x1c5c0d7891d0c82 0xbf44678ab91bfe 0x205a1fac1f50502 0x162c68583f50166))) (q (q (w 0x323447b40b38a2e 0x176e6d68140899f 0x1a540de841b0c39 0x61c37182c2837b) (w 0x106e1ab8303121e 0x1ac61e28caf0c29 0x31ba37cc2f71cf1 0x234c48085ad0dbe)) (q (w 0x16b6319866517f6 0x7423bbc69b0d85 0x2c02467c80f12ca 0x3e1c65c48d39a62) (w 0x31be1378aa294a3 0x32363ba83770f51 0x22d445082d1115d 0x4c4124cb99bb2)))))) (q (q (q (q (q (w 0x2102696c2a51a33 0x4c4484d2f8026 0x1b4c76c8d749123 0x7d41388bf09a9b) (w 0x1b0c3368bf09aa7 0x1ffc34782830112 0x145c2a34d5f88a2 0x3a8c5624d878df6)) (q (w 0x35e41118cca9b1b 0x15943e68d311602 0x16dc6ac849b0abe 0x16ea6bcc1550b72) (w 0xe9a252c4a50aea 0x1f347314d978492 0x16e450e8dad9606 0x1947014db99ab2))) (q (q (w 0x1a343f7876b0f42 0x1d246e38d8b045a 0xdbc23080e9115e 0x1a365b58c8112a2) (w 0x6644a189df0395 0x2e8c63f832d1996 0x10cc59981d08fdf 0x1dd40b880650bd2)) (q (w 0x25463e683cf1cee 0x16dc59f855f1825 0x1e324efc0031ab2 0x379405389df167e) (w 0x3c8c0608a690a3a 0xc6ac85b70abe 0x2804408478d82de 0x1cdc0608cfa93bf)))) (q (q (q (w 0x2cb46a74a699e46 0x54c3ff8b390506 0x16d45ef84990d3a 0x192c22e8a690abe) (w 0x175465f8b510796 0x5bc1528013104a 0x1e3640c84250f1a 0x6f40b58b511049)) (q (w 0x1d1c0078451196e 0x2c0c325866b16f6 0x1c0438680d101a6 0x2c0439f8f9d0dae) (w 0xd5c698890f19b2 0x35642db855f102a 0x6841b28dc6965b 0x357c3ff88251756))) (q (q (w 0x16d424c814502a6 0x23242af85870b1e 0x514408881506ae 0x1e3440c8933165a) (w 0x3a8c56b4b2d9026 0x16dc2af881506ae 0x5146c688149673 0x2cb4409878d1672)) (q (w 0xd5c56b478d9032 0x208c3c68d86965b 0x2dac6dc478d9042 0x55459fc8131673) (w 0x1e36410878d16f7 0x365a5d1c6291e8d 0xddc7b84c1386e2 0x336614685d708c2))))) (q (q (q (q (w 0x16e40a285db1001 0x126424484c5090a 0x2e6c45a44859876 0x2144434885f1bb2) (w 0xf9c7dd8cd9090a 0x36141528bd713da 0x1c3c37086d70cca 0xd94480832d0e1a)) (q (w 0x12165fd87010e8e 0x1b0c4248a1318b1 0x30a45df86350796 0xd5c1ac89ed1eda) (w 0x1b8436f89010cca 0x121440c8bfb0e1e 0x2fec38087430cfe 0x175c5b488fe890b))) (q (q (w 0xa342308cd90552 0x161c61d84509093 0x3d143614a138b1e 0x29b438087430cfe) (w 0x126440c86651426 0x1216242855f0b6a 0x1b7c1ac83571b6d 0x284e3328bfb1202)) (q (w 0x12163c684851025 0x2da655582c10a29 0xea41238cff0d85 0x19943a1867f02aa) (w 0x24041968bfb0e02 0x2e6c2af89889737 0x1216410878d090a 0x2f423c6c27103f5)))) (q (q (q (w 0x200c416898995ba 0xd4455181530292 0x20ba5cdc145106e 0x54c0a488051312) (w 0x262642383511546 0x2f46043815b013d 0x2f5e19687e71045 0x2d440e887c90395)) (q (w 0x24bc3d5816b04aa 0x2f444174c599266 0x1f34224879d18b2 0x20141118add1606) (w 0x211c4d883511546 0x204c5eb884f1096 0x114c32585b9143a 0x87433c847108ce))) (q (q (w 0x2e6c5eb8988905f 0x119c238882f028a 0x20be325821d0cf2 0x212e4218a1f1a5d) (w 0x208a426c0131099 0x212c426832d10f2 0x1cdc37087010e86 0xd5c40c482f905e)) (q (w 0x20be242882f1097 0x21e656e808b17e1 0x5140a984991006 0xd6455185b70b6a) (w 0x157c41b8fa306a2 0x32458c48038b1e 0x1b4c14682911186 0x5bc55a81490562)))))))) (q (q (q (q (q (q (q (w 0x2faa41bc867108e 0x230c00d8de5025e 0xac436989250522 0x21243f0816f156a) (w 0xd4443c8aa2825f 0x12d4402884786b2 0x2032402c499109e 0x20140978893108e)) (q (w 0x51424c883708a2 0x212c19685b70b6a 0x157c2c3858f1006 0x3c8a097c485105e) (w 0x34243ea47f78fee 0x287c44847d58fce 0x1f9e39d87011126 0x192c3f387f71099))) (q (q (w 0x1c043a186e10e7e 0x24cc75147e78e76 0x209c4d887fe8fef 0x200c0ad826c9007) (w 0x151a3fbc7f71022 0x2d9428a821907d2 0x112c2d4813e87d3 0x7ec33c8801046a)) (q (w 0x5146c483c504da 0xfa406887f70226 0x1f9c56b874706ca 0x1b84380870f0e1a) (w 0x1bec28b873f0e76 0x4fe242812f1026 0x213a136cd890cf1 0x178c0b78455181a)))) (q (q (q (w 0x224a2d4c8af0bca 0x19e40fe85a91dfa 0x1c0436487390c96 0x16a63a38921115e) (w 0x1f9e0098a431049 0x9b439c87010e86 0x16d40a285a906ca 0x224228426d8b6e)) (q (w 0x1c0439c821f013e 0xd941d783870e8e 0x2b144ef8fa515f6 0x16dc2da81450932) (w 0x157c2c3858f04da 0x12140978813027e 0x178c0b88b54825f 0x397c28d86cf0bca))) (q (q (w 0x1a8c3e887bd0f8e 0x16e46ac8c051606 0x4bc40c413f979e 0x87e6a787cc825f) (w 0x9b61d48bfd0d46 0x28741368dad1085 0x5545b585b91ab2 0x9b6242812f065a)) (q (w 0x24142a584e51f6d 0x7ec0fe8dcf1c5a 0x210441a8db30376 0x287c47783650cfe) (w 0x1c0438787470e86 0x1cec7ce89690dc6 0x30142af8e7b143a 0x2dac2db85b91ab2))))) (q (q (q (q (w 0x1f322a5c84302aa 0x16a66ac8f8f1606 0x5545b58db90a95 0x4be242812f04da) (w 0x1b4c4618fb70fc9 0x1abc1558ca50452 0x9b62d9811f0d4e 0x30c3698d670edd)) (q (w 0x5a465282a90192 0x2c0c11187d1120a 0x24bc6ac832d1546 0x287a2a5c5b9143a) (w 0x20942d9c9151626 0x2c0c22487b70026 0x16e450e8d591092 0x2a8c19683570446))) (q (q (w 0x204c40a854b104e 0x1b34619454b86ae 0x159465282ab15da 0x9b62ba811f04da) (w 0xaac154816d1d41 0x239436686c9169e 0x1f9c00988250e86 0x21241ab832d0292)) (q (w 0xd5c4098815065a 0x3c5a2a5c4850a96 0x20623f2ca1f0d96 0x1b2c450454b8a96) (w 0x209a406ca1f100b 0x2b74401482f890a 0x209400987f70782 0x1c3c50f874706ca)))) (q (q (q (w 0x16dc2af873b0e02 0x1fde2a58485105e 0x2c7a417c1bf1969 0x1c043578747048e) (w 0x157c39f873b0c96 0x209241ac4af1bd6 0x20de39d8701143e 0x68457287b70b65)) (q (w 0x390c48a8d4f0456 0x16d450088250fce 0x1ede00988370abe 0x3c3f3c1bd08a1) (w 0xfa406880d31083 0x1b5c370870d1602 0x3e7441b86730ce2 0x1bec28b873f0e76))) (q (q (w 0x121441388130f6e 0x390a1f4c12f0a96 0x16c78748378342 0x59c0c6844317e2) (w 0x2246a38623081e 0x209440d845107ce 0x3a8c207c145106e 0x16d44ef8a590932)) (q (w 0x157c2c3858f1f4a 0x204c41a87b707d2 0x152c0978485104e 0x4be40c87f7028a) (w 0x4bc2428b391085 0x16a21f4c12f02aa 0xfa40aa85b90942 0x2b02097c821025e)))))) (q (q (q (q (q (w 0x146447243e986ca 0x152e3408a3d1e2e 0x9e664782791629 0xea41d2825906cd) (w 0x285406f815886cf 0x4bc3a9881882b3 0x47c15845a98b62 0x261c3f047b78246)) (q (w 0x33723fbc16f156a 0xa4446180eb0a9e 0x360430d86cd0da6 0xec3fb811d022e) (w 0x12bc352897103a2 0x1edc2da87d50956 0x2b2201dc14902de 0x2e0a352c06507ae))) (q (q (w 0x245432887f7062a 0x2f3c51e8a8d1c86 0x20946ac8c051606 0xa9400988270076) (w 0x954482403b8006 0x1d0c354870b049a 0x157c50e8e7b027e 0x35642db85b91606)) (q (w 0x1184733413f8006 0x1f544618f5a8fab 0x352a41ac4610ef2 0x146c36788af06ee) (w 0x20d400081711b42 0x9e2423c44915c2 0x1f54488427986ae 0x1a942ba85650892)))) (q (q (q (w 0x211a3eacdeb0902 0x2c32424c6870d0a 0x211c25085b50abe 0x211e424874906fa) (w 0x12ae25585750b69 0x387435181710395 0x147416885b50082 0x24846a785650a36)) (q (w 0x11843ea884709ca 0x3e944088279102e 0xd5c09f81450292 0x209c01d84ab102a) (w 0x204c2d488231032 0x4fe0aa8b388077 0xea13cc0871aa5 0x9441d4403b96f6))) (q (q (w 0x8ac2d945758682 0x1b022d9ce43122a 0xb4447247d58cfe 0x37141048126908f) (w 0x1ea412a807f147e 0x1c2c06f8131080e 0x16cc472819d0d96 0x20dc7218915143e)) (q (w 0x1ebc3d987cd0d02 0x16dc2b285b90942 0x14740208da080ff 0x1941f141278a36) (w 0x4c625789c7085a 0x2a140e582d1102d 0x351c00982bf02ce 0x36c40d882519da))))) (q (q (q (q (w 0xd943518e5f0a42 0x1b2c26e88af0e86 0x1fc3d381270f8a 0x157c2b284af0942) (w 0x16a42db85b9104e 0x1fe6ac803b1026 0x7447398255196d 0x1de40328ac9003a)) (q (w 0x112440684e7115e 0x1e5a093c7cd0f3a 0x7474b81d105a2 0x112441a80651592) (w 0x101e24081270a3a 0x191a136c12304d9 0x59c2fb85f90bb2 0x1abc0e883cb0c96))) (q (q (w 0x109412f806714e6 0x4bc3a9882684bf 0xe2c79344a18b62 0x49c40b8ea30a3a) (w 0x1eec0988401080e 0x159441288150f46 0x120440684ab04da 0x204c0a488111bd6)) (q (w 0x177400187150942 0x49e40c807f0076 0x228c6a78cf10b65 0x287c3658681106e) (w 0x1b474585be8263 0x34415f800f077e 0x103c25f845084db 0x303a200c81b1f4a)))) (q (q (q (w 0x9b457e84010e5e 0xd5c04183870c96 0x6342f8895b054a 0x351c3118013031e) (w 0x12ac09888250bb2 0x204c40d881107ce 0x1c540a48fa5104e 0x4bc0938753028a)) (q (w 0x206401d807f0b62 0x1b3c55b85208077 0xea03fc8a107fe 0xee01d8155167e) (w 0x49e49088af1819 0x1e4a098c1231c91 0x5cc7bd8aed133a 0x32448988fb127a))) (q (q (w 0x2c0c58287cd106a 0x5ce6ac8fab051a 0x1b243288cb70e8d 0x2b2400a85e70bd2) (w 0x1594224883507ae 0x9b625584811bd6 0x1f42200c3810e91 0x1b2c272879b1bee)) (q (w 0x358a203c8a100fe 0xcf44aa83a5044e 0xdac66542279606 0x31e21b3c7cd06ce) (w 0x7f4093440f8ea6 0x128612c87aa824f 0xe1c45781fd1819 0x36ec47b44bf86ca))))))) (q (q (q (q (q (q (w 0x103c35f8499090e 0x199431b87530502 0x16ce0708e4c8b53 0x10c4216801707c5) (w 0x1e4e061893c8b7f 0x20d42d489131045 0x2c0c0b98449104e 0x35647d5803b0e2a)) (q (w 0x1d4c5874173851a 0x9fc25f83be8f2f 0x1e5c413880302b6 0x20541ab88e91606) (w 0x24cc4088d5902e6 0x5ce40c803b038e 0x1e5c25fc9331021 0x9a45518ba08f2f))) (q (q (w 0x9a60a286411f4a 0x390c34088471229 0x32e440d8269104e 0xec1528013104a) (w 0xe1a134c9331022 0x9fc1df8365024e 0x1e5c4138fa50956 0x9a440a835711d2)) (q (w 0xec0e389331022 0x49e40c8173028a 0x206c411826d104d 0x3e4c31886250c56) (w 0x1d2428d85ff104a 0xec1b78dc7115e 0x24c438b4127824e 0x1d4c14086411a16)))) (q (q (q (w 0x1f9441341738b52 0x101c40d817304d3 0x16dc6ac84990abe 0xa9400988250b72) (w 0xec0e388dd1032 0x209a0b9c127102e 0x22d42a5881b126e 0x6d417580db008e)) (q (w 0x20946c7800f1046 0xd5c79d8aad01a2 0x206440a877d1e6e 0x205c01d81c711ba) (w 0x297c134426d824e 0x5cc0098145104a 0x237440c826d054a 0x49c40b803b038e))) (q (q (w 0x18ec1f3844282e7 0x356411385b884d3 0x87a113cb6b1f56 0x101c11387650d02) (w 0x4c4128d591f56 0x49c01d81c7054a 0x18ec643421f82e6 0x9b66ac8406844f)) (q (w 0x24740da890b1f21 0x101e55682f905d6 0x18b44088e0b07b5 0x2ab417c840701b6) (w 0x358c1d08a36880f 0x228c34585b91ab2 0xd9449088af0e92 0x71c5b5826d080e))))) (q (q (q (q (w 0x49c40b803b02e6 0x2092136c21f102a 0xec413826d1f7e 0x208a136c127102e) (w 0x1ffc03b82270a96 0xbe4406881b1e06 0x2a2c0db82b4844f 0x9b41138825056b)) (q (w 0xec10f881505f2 0x5540b98127102e 0x1d4c559403b82e6 0x24da093c3571e76) (w 0x118c2f841739eaa 0x205a10fc4d708ce 0x9ac68042279266 0x74c17a426d91a6))) (q (q (w 0xe8637386d91f2e 0x204c41189ad1029 0x32f440c446390ca 0xec432848508c6) (w 0x204c4d688228a97 0x320441145a98ea2 0x206c4098817104a 0x219429d84848ecb)) (q (w 0x2052242c7650076 0x254c42b45a98b52 0x1df601d888d107e 0x12163b284850a76) (w 0xec097877d10c9 0x20947238812825f 0x1df6097853b1036 0x1e5e6328fbb1851)))) (q (q (q (w 0x30e43be885106b2 0x1b8438686df0ea2 0x162c242866517ee 0x1d4461c884b025e) (w 0x1df609784850cca 0x2fdc3d1c70111dd 0x121440b858b0cca 0x2842097c77d025e)) (q (w 0x139c5f54485900a 0x2faa3bec8a1116a 0x139c5a782a902da 0x228445a86d30d9e) (w 0x200e01d88208f77 0x1e5a402c7751995 0xd6436f86e10e1a 0x20643328c9918be))) (q (q (w 0x1d442c5803b08c6 0x212c64c44639006 0x200c2c584630a96 0x16a62d4880288c7) (w 0x20923cbc15d12c9 0xcb440a881b0f76 0x317c3808a111932 0xb342d488130b16)) (q (w 0x16a62318803025e 0x17545468cf90ef9 0x206c4128823090a 0x204c0978463059a) (w 0x1a4c11886c28efb 0x30944698ed31a4a 0x10ba3ddcd31105a 0x20441ff8a470f2e)))))) (q (q (q (q (q (w 0x13043dd881b104a 0x28441e583f11f76 0x1b84380870d16d2 0x1df43328c9918be) (w 0x162c09784630b52 0x200c29d88030ea2 0x209c6f38822825f 0x16a6406882688c7)) (q (w 0x4bc68c877d9036 0x1eee3aa88188f2f 0x2a641b281610789 0x1a0451f8745048e) (w 0x192c38088271026 0x162c63e83571872 0x209409788030f2e 0x20d60ae85d08f2f))) (q (q (w 0x200c3dd87971031 0x118e09784628f2f 0x180c6a78e051705 0x2f3c328864f147a) (w 0x21d443985d50d02 0x1e5c09784631072 0x1ab422c87a688c7 0x6a412c8799147e)) (q (w 0xda41b8836f1aea 0x353c364803f117a 0x1a046948a190c0e 0x20fe1ff88430902) (w 0x160405380a90251 0x1f7c104820b01d6 0x11243d78aed0f16 0x353c64284590346)))) (q (q (q (w 0x1a0451f8a190c0e 0x254c413825d0902 0x1c541ff883f090a 0x2a62ee803b0006) (w 0x12dc1d4809703a1 0x2bb43ed8209040e 0x321422c8e070f4e 0x1a0412e8d4f147e)) (q (w 0x1774054883910ea 0x4bc01d871508c6 0xcf43f040978f2e 0x25e04b88248153) (w 0x200a075c3cb1555 0x25e04b81298a76 0x2ca097c0f505e9 0x145c1fa88171976))) (q (q (w 0x162c685803b0df6 0x49c11388108167 0xec43280b31d6a 0x2ce40180971032) (w 0x209c340853b0991 0x2ce40180b31046 0x200c1b78dd11f69 0x353440a420b8166)) (q (w 0x22d42038b731142 0x205c0e3836506d2 0x3744695868b151e 0x25c411853b1036) (w 0x2ce10588030166 0x82e2c584cf18bd 0xfd650c82d10c0d 0x206a203c8650415))))) (q (q (q (q (w 0x1a0429d83f507fe 0x2cc4018407104e 0x205a1fac03b012e 0xfd446e88270fca) (w 0x2cc4018407038e 0x3ed21fac03b012e 0x1a043a286c91a52 0x200c20383f5104e)) (q (w 0xfd605980970076 0x2452105c7510415 0x195c51f440786de 0x35d43cc82590f4e) (w 0x2864303803f0352 0x1a046a783ff0902 0x1b2445e837106d2 0x101c29d881b1a52))) (q (q (w 0x200c10588270d02 0x2cc04b81c707ea 0xe144f44097904a 0x6a600980968167) (w 0xfd61b483310749 0x118e4a18bef05a9 0x121639e8acd0591 0x204c411868d1035)) (q (w 0x2ac225bc54b0d3a 0x2fdc2e986e50c96 0x1bd42c58f5f174a 0x4dc09a85d08993) (w 0xdcc17a82451022 0x9e43ff413786ca 0x5140a381511022 0x1adc35c8137074a)))) (q (q (q (w 0xcb409bc7510cd6 0x13247e28bf70e76 0xa6437a8d311046 0x234c04b81bb0d22) (w 0x6a4401858b0ea2 0x9e62a584b7102e 0x3d442d582bd1465 0x1a440df82990dea)) (q (w 0xfa45fb44c991a6 0xaf409b882f1466 0x6fc14c86f5065a 0x1d4426488d30d22) (w 0x1c3433587e6826f 0x4dc39d873f1f3a 0x1bd43a8800f11a6 0x34c2a584b7102e))) (q (q (w 0x162c04b827901a2 0x145209bc8030352 0x86437086791a3e 0xd5c5b28c7d0e7e) (w 0x6a440c858b0eaa 0x1ac213cc1371006 0x6f64db81bd071a 0xba402785a30275)) (q (w 0x362433b84fb08a2 0x204474e81bd1602 0xd5c7ce873f001e 0x31f438686d70eaa) (w 0xec63e8c731266 0x1924401858b012e 0x6a406980d10df6 0x6f609b82791032))))))))) (q (q (q (q (q (q (q (q (w 0x39e213cca7d1601 0x162c0de88191d46 0x25420dec8030352 0x48c08b87ef1ede) (w 0x31fc1d38aef0662 0x209c12e836f0902 0x1c5440988231036 0xba60d481bd026e)) (q (w 0x3bc00780110b5d 0xe441b480db01ea 0xcb44af83a30023 0x2aea1c8c25d0532) (w 0xfa639d8b630dc2 0x25c6df88110722 0x2f4a25bc48104ba 0x225446781d100b6))) (q (q (w 0x20441c88b2f02ce 0x12dc2e585cf1b7e 0x205c413825d0902 0x1bec40988231036) (w 0x200c0d4858b012e 0xba40de8399026e 0x9e64af827885d3 0x3a5c0328171003d)) (q (w 0x2414224876f0332 0x4847b78dc90236 0xd041988123022e 0xdbc63f8aef074e) (w 0x25a4482401f84ba 0x1cf47b78dc90c96 0xcc409181170242 0xe8c1d38d5503fa)))) (q (q (q (w 0xe4417a83651da6 0x1bd414c81bf01ea 0x36fc408801f102e 0x3c12e8481006e) (w 0x204c411881b104e 0x34406986fb0c92 0x4dc0de82e90182 0x200c0d4858b012e)) (q (w 0x4ba00fc8030a76 0x89c74e4121837e 0xec40c8f370f86 0x7c0d48803012e) (w 0x4be0fc88d28077 0x32cc02582bb03cd 0x3b2c34884c10b56 0x18ac39d88d304da))) (q (q (w 0x162c698812f1386 0x282c58041378ea2 0x18ac09b86d70dbe 0x162c698812f1386) (w 0x200c04b85170ea2 0x27a097c01f0352 0x1fec7ba873708e2 0x1454583809e826f)) (q (w 0x21c09b86e1073e 0x91c13081450ffe 0x257c63f83a51386 0xfa4196835b06a6) (w 0xdbc41188270b16 0x78c03587fe826f 0xaf463f824704c2 0x1cea0dec32d0582))))) (q (q (q (q (w 0x3c0dc81bd0f46 0x204409b80d101a6 0x7c2c580971c62 0x6a440188270076) (w 0x3446114137825e 0x36c31683171022 0x4dc40b8a8b155a 0x7c0d480970e2a)) (q (w 0x2c1c28a41378076 0x172c007809f09da 0xaec0f5422780e2 0x1ac113426d83ce) (w 0x89c2e580a0844f 0x9840a287ff010e 0x257c63f83a5048e 0xdbc2c5832d06b6))) (q (q (w 0x119c23880a2844f 0x22ec242873d119a 0xdbc23142619aaa 0x1b4475d82c88583) (w 0x27ec35082c10516 0xfd43d087ab0f32 0xe941b583a70402 0x208c0e380970bf6)) (q (w 0x38c440882270902 0xdbc40d812f104e 0x6a400f803b026e 0x2e5c25042e99006) (w 0xc5e4b489fb0d52 0x19fc13088bb03b1 0x355439e864b062e 0x129c7b7890483b3)))) (q (q (q (w 0x48c08b83410662 0x9864b48c7f0d5e 0x3c07488990f39 0xa2c14e82d50582) (w 0x2de41b78aef0bf6 0x1454573864b12d2 0x200c2c580970dd2 0xec00f81c70352)) (q (w 0x1cf45fc87fe81d3 0x3a40ee8d5503b2 0x1204411858b012e 0x209c7188811044e) (w 0x4dc1b7881b025e 0x200c0d4801f0076 0xb22074c2e9028a 0x250c7c8828b03a6))) (q (q (w 0x89c07481970366 0x200c04b88271022 0x4dc097801f0352 0x2db2074c03b1c62) (w 0x27ec1eb82c10d42 0x1e843d587750f32 0xe9c1fa82011996 0xdbc57783a506d6)) (q (w 0x1c0455741d38902 0x192c7b7873d1bda 0x98409181170662 0x255a0ecc36f18fe) (w 0x2140ec82470b96 0x74c0a887ff00d6 0x120401b81b9037a 0x206c4138811001e)))))) (q (q (q (q (q (w 0x3a406880d31046 0x162c04b85fb1c62 0x7c0e381a91006 0xee01d8137025e) (w 0x25c40b82f90569 0x14ec01d801f0352 0x318c39e401f9006 0xb2201dc6e30dd2)) (q (w 0x2012074c73d0bde 0x72c0e8819900ca 0x212c687412f98fe 0x7c40181a90b16) (w 0x2cbc01d82c4826f 0x200c3dd81368077 0x19cc42081fa826f 0x1b5c387870d0ce2))) (q (q (w 0x1d541ab8c7d0e7e 0x4dc06880d31032 0x200c0d4858b0bb2 0x17da09bc097003e) (w 0x1c942fb41bd87e2 0x74e1b28cc90996 0x187c3328f551f29 0x31fa0ecc5d918be)) (q (w 0x4dc409882704ba 0x7743a881d883bb 0x7c04b832d12be 0x77640181a90b16) (w 0x1bec166830f0076 0x4dc1cc81a90b16 0x204201dc01f1006 0xa646df83a30022)))) (q (q (q (w 0x209c40b825d0902 0x162c0ec81a91026 0x4dc04b801f1006 0x6a44af832d0076) (w 0x6f60c781bc8023 0x3c0eccf991021 0x1bd414c89fd1b7e 0x1764413881704ba)) (q (w 0x25c0d48813003e 0x1d443988729037a 0x6a42ec895f0022 0x25c00f8803026e) (w 0x37c31640118076 0x1dac052800f03b2 0x17ec11187c90f32 0x17ac73e40df902e))) (q (q (w 0x7ec387873d0c96 0x194030819701be 0x1bd414c81d10396 0x1764413881704ba) (w 0x59c2c58c99012e 0x7c0c6818f1026 0x4459780df8352 0xe640d486fb0076)) (q (w 0x982008c803026e 0x4bc1d38167199a 0x209c01b825d0902 0xdbc5778813001e) (w 0xb3418781dd1932 0x34400f858b0df6 0xe640d4801101a6 0x367a01dc803026e))))) (q (q (q (q (w 0x3c37a81bb1502 0xae415e895f102e 0x34404b801f0bb2 0xbd2097c1a901a6) (w 0x204407a87f103a6 0xa640df825d1b7e 0x37c00788270dea 0x176437d8813102e)) (q (w 0x4bc64c80d301a2 0x25c0d480110076 0x200c00f858b026e 0x16c76b40119036) (w 0x22ec11b81e68077 0x37e4e181fb14de 0x21c136803b17e1 0x5441d187ff048e))) (q (q (w 0x38c41d28811028a 0x3b241e5832d06de 0x18944cb83531386 0xee4af88170bb2) (w 0xa7414d80df001d 0xec07440df8dba 0x35f42c58ca91dea 0x3b2406f8803026e)) (q (w 0x33bc4cb81a9030e 0x7c2ec80110c4a 0x1bd437540e9812e 0x37c2f9872d0076) (w 0x17643128997030e 0x1ffc03581e68077 0xe941d18151048e 0x1e6449282c080d7)))) (q (q (q (w 0x1ac1a083310f42 0x71c413836f12d2 0x6e431285fb030e 0x3c01d8d8f102e) (w 0x82c07480d10a16 0x192c6be8ec919de 0x18942ec81870be6 0x7c40180110352)) (q (w 0x4a440d8137012e 0x1d2c3a9886c8023 0xee406886a803f 0x21dc44b880d1135) (w 0xec42f406b803e 0x7c035874f10d2 0xea42728b34803f 0xee0aa88a108ea))) (q (q (w 0x20644068063104d 0x209400888291042 0x2054008801f1036 0x18e0088828803f) (w 0x163c228833d0075 0xf2c1e78a690b0e 0x5bc5a885e70c96 0x1a7438a88230baa)) (q (w 0x209201dc813104a 0x7c410803b0b52 0x20a43a585a8803f 0x209400f80110077) (w 0x20a200fc8151036 0x25e008806b8a7a 0x1bc4529401f803e 0x250440b829901bf))))))) (q (q (q (q (q (q (w 0x18c11f882312a6 0x3a600f82a51026 0x190c00f8a0f0ec9 0x4401d80e900c6) (w 0x7e04b881b104a 0xee25781550b71 0xa946508d791281 0x204c40d874b0026)) (q (w 0x3a60318821003e 0x4a640d803b104d 0x2082097c9211c35 0x18a074c0e90252) (w 0x2062094c0e91e3e 0x4a4074801316be 0x4a094c01f00c6 0x3a4094874b047e))) (q (q (w 0x18c29e801f00c6 0x3a61e98bc2803f 0x29fa094c16f1869 0x1a3c552413781a6) (w 0x74e26e852c8353 0x13fa0ecc2ff15e1 0x1d2c58841dd929a 0x82e19e8d6083cf)) (q (w 0x24ea113c0150395 0x664709423f868a 0x9b63258be484c3 0xad63b7856b0fa1) (w 0x1a3c2948a33083d 0xae630a861905e2 0x70215ec1a5145d 0xb0630a861300ae)))) (q (q (q (w 0x2a9c5228a751539 0xc5e008881c85d3 0xc40f436b8006 0x218400888628723) (w 0xfa6297881c873f 0xbd21c9c2410725 0xc7c39d43f580ae 0x12163868463821a)) (q (w 0x12866ff8b8503f5 0x108425083590e75 0x2dc08580bb0a5a 0x113c0af8485001a) (w 0x1c3437b89270b0a 0x1d542cd853509de 0x19b41ac873e896f 0x14b421084a10993))) (q (q (w 0x3405b810b0176 0x113422784db090a 0x108205bc4ef0dee 0x3408580bb0942) (w 0xc7c5b040bb889e 0x355c6ff80bb021a 0x1c3437b844d0a52 0x14d42e880b718a2)) (q (w 0x166c2c28755124e 0x14b40798462816f 0x1bdc493870d016e 0x1d542cd858509de) (w 0x21c56e8f2c816f 0x22e47848c9a8177 0x108405d84db0122 0x3e40a0852d00a2))))) (q (q (q (q (w 0x113422781090716 0x249c05b84ef0dee 0x16143aa85d10a6a 0x14640f84b70b36) (w 0x1440018ee11051 0x207a028c05106d6 0x25c40e409186d6 0x1b5c0578a64812f)) (q (w 0xa1c3b882ed05d6 0x6346ff83c11e8a 0xbc14c83570eaa 0xbdc55c8b5316b6) (w 0x25c1f4881e816f 0x2ee297881e812f 0x38da085c59f0815 0xa645ce8e7501e6))) (q (q (w 0x442086c6f705fa 0x3cc17780bf070a 0xc7e37b82a109e2 0xbf41d6891d1545) (w 0x10861e98a5486d7 0x118e6c1807903d5 0x3cca242c3d316ad 0xec61d888f90772)) (q (w 0x19cc40d84211045 0x78c110805b00ea 0x1d12010c1810042 0x20941dcc6811c82) (w 0x37fc0108197036e 0x209c17e83c106ca 0x1b8c2e4873a8043 0xbf407d890706d6)))) (q (q (q (w 0x1b0a1b5c7551436 0x172439f4421891a 0x843aa8a1b1e02 0x43c1d88ab90ffe) (w 0xdac00787551436 0x13dc08680d7063e 0x1c541cc839b012e 0x1e7a010c05105fa)) (q (w 0x206c54f8a551e0a 0x78c02d8075004e 0x1ffc41382af02ce 0x208c24288248943) (w 0x190431b862b1036 0x3614145864b0942 0x6bc2e482ed1b06 0x8419683ad1546))) (q (q (w 0x205455c8ec50dee 0x1d5450d810f0762 0x35c18f836b001e 0xe6c04b84f7021a) (w 0x14417e87150732 0x8604b8003103e 0x20a2086c391012d 0x3c6a18fc10d0a6e)) (q (w 0x208a1b5c02105ee 0x205476288131b32 0x157c010809706d6 0x208c791881486d7) (w 0x25c3aa8ec51026 0xdae010836b0df2 0x1e7c30e82e31d11 0x1cec32586e10a5a)))))) (q (q (q (q (q (w 0xe6e37b873f1f3a 0xeb62ec8fb10c39 0x191c7b6864b0f3d 0xe6c1a88359075a) (w 0x174424c84870906 0x14dc37b87550216 0x167c010836b016e 0x2a7c481410b821a)) (q (w 0x32621cdc8271532 0x20941cd86651876 0x5842e687551026 0x209c54f825e8737) (w 0xec6409881b0ffe 0x42c0b0839b1a46 0xdac05b810d0a6e 0x59c075410b8042))) (q (q (w 0x1cfc19682b115a2 0x42c76284510ce2 0xdac05b80510eaa 0x2dc40a80970042) (w 0x2052075c02106d6 0x42e010836b016e 0x209c3018a511049 0x66c0e7824d0452)) (q (w 0xaac3e680611ef6 0x1b4c36784e1158e 0x5b428184ff079a 0x206c2288475136a) (w 0x42c27b87551026 0x3ac2af858d1d8a 0x84028836b016e 0x860868535012e)))) (q (q (q (w 0x24f2028c48308a1 0x3ae19680b7819a 0x1bb42ec86210c25 0x66e1ac83868217) (w 0xdae0fb81f9050d 0x11221cdc3491efd 0x3cc05f44a18ac6 0x97a05fc4f10542)) (q (w 0x1fb4331425f8966 0x18842fa44b38f56 0x1ee41208d6a896f 0x3582265c1f50376) (w 0xa7c5df44cf867e 0x13ee19f83a289b7 0x1bec285c80d11a9 0xc043178c968a97))) (q (q (w 0x162e013896a8b03 0x59c366826d0bf1 0x9b619f82b10556 0x166e001801110f5) (w 0x16a609486cf1be1 0x5ac5a882030395 0x172e3328c1a8b5f 0x10b222bc45b08ad)) (q (w 0x17da2f3cbdf07fa 0x33456845ef8ce2 0x100c3b7462d867a 0x69c20186068c87) (w 0x191e27184fe834f 0x13fa32bc15317d9 0x1eb41314663939e 0x19de2bb898e84c7))))) (q (q (q (q (w 0x1802346c377172d 0x2742350c60317b2 0x122c20f46b18fae 0x157c48f85e28917) (w 0xcb428186b78d9e 0x8f434c46b99be2 0x1a8237cc6190c26 0xa9c5bf46a18f8e)) (q (w 0x1ca61e98df10bd2 0xce41a68da31209 0x1cc6525857f0ad6 0x105c375855b08a1) (w 0x187c64147658bb2 0x6f417b8b2f0bea 0xa6453f83f1031e 0xc9a3cbc5d91952))) (q (q (w 0x110a3cfccc709da 0x8642338191004a 0x206a3d1c9630be2 0x321424e87ad8a6a) (w 0x15a42bd87d10d0a 0x2084001881f1032 0x36a41a6871c8f5f 0x1b2c4d947bb8f56)) (q (w 0x263c61987308f8f 0x1c6a398c64d0e06 0x15f45e047c78f8e 0x1f5e4fb8ab48f93) (w 0xea23edc1571409 0x13f23efc25b0296 0x3e443b147e591b6 0x6a620b81a88fcf)))) (q (q (q (w 0x2623f7c1a113e1 0x3072244c0a30912 0x1bc417f87f18eb2 0x200e33385f08ff7) (w 0xb5a402c25d1aed 0x97427d48398342 0x21060fa8698907f 0x210e10482030751)) (q (w 0x34fa423c5d90fe5 0x5441d4484982a6 0xf2c7a0484b868a 0x12da426c50109fe) (w 0x16947dd44b78bb2 0x21461ab8c82909f 0x215e10081ff0561 0x16ea0a5c14b18cd))) (q (q (w 0x3b9a30bc56f0c2e 0x90c049485f8cde 0x1a8635087a490cb 0x3d22433c64b12fd) (w 0x28d46b544cd899a 0x2d42265c5290996 0x21a63288a3f03fe 0x17cc2fa846b0b15)) (q (w 0x2f4193458b8312 0x21ae1498260817b 0x36da26dc4db0781 0x21b635381f50c96) (w 0x1aba439c4af0d4d 0x15c245487584aa 0x18842ec810b0c2a 0x1c4a02bc6ed0a82)))))))) (q (q (q (q (q (w 0x42e19386eb0ab6 0x21de37b83851389 0x21e61378aa31e89 0x3a4a0d4c6f30351) (w 0x22467dd888d8cce 0xa8a33bc64b0ced 0x91c360489383f2 0x3e437b852c912f)) (q (w 0x219624a88649133 0x16fa44dc6691d25 0x1a0471745bf8f7a 0x228e5a78bdc8f7b) (w 0x14b243cc75310f1 0x186245cc6e905ce 0x104c2ec8623047a 0x8f634b86990de6))) (q (q (w 0x10b20d4c61f0351 0x11ee24d874308f6 0x10b4219803d0819 0x1a5e24d85b4881b) (w 0x23362ec86251b25 0x1bdc15080f305e1 0x1bc208826891cb 0xa0c3ae8e3e91df)) (q (w 0x240e727874491ef 0x11dc48283430705 0x1c0c3a388e3045e 0x2baa483c7cd0f6a) (w 0xfc45ba4107820e 0x126e24d85b89217 0xfca48ec2410d31 0x37c248fc02d08da)))) (q (q (q (w 0xf4c326892592fa 0x8c023800e924f 0x83c4944931815e 0x139c4b34929863a) (w 0x97c413494d89ca 0x94c70749519026 0x74449f8dfb044a 0x3a4c0b3864b039a)) (q (w 0x12a424f83cb0bea 0x187c2ec8431085e 0x255e33f88e2893f 0xfe44b4c1970b56) (w 0x19fc6a78e0892d7 0x10cc24c84a90d8a 0x17d432583cb127e 0x25ac0e681671836))) (q (q (w 0x92c12988190eba 0x187c2ec824704b6 0x73a125c3fb1046 0x127c1fc824b12d2) (w 0x208c4a889650c3e 0x4441588130ffe 0x206c297881f1052 0xf7a125c53d0a76)) (q (w 0x105469d4017802e 0x315422842538dea 0x11bc33d855307bf 0x27f42f8818d0a2a) (w 0xf9c6a384ed01a2 0x94c795800f0dea 0x2b5462b449f8bb2 0x211412e88eb1112))))) (q (q (q (q (w 0x363c44e886f0182 0x8743348af90592 0x17d42f983cb0c96 0x220c14c85d9031a) (w 0x185224fc623093e 0x156416282df123a 0x1dea254c2990dea 0x227614c82c505c6)) (q (w 0x17640c6849f19d5 0x23ae12082f4893f 0x254637a81bb1476 0x114420f8aa10951) (w 0x1fcc17a848d063a 0x3414c85d90dea 0x2d427884ed0dc2 0xb12254c4f30172))) (q (q (w 0x25a614c831d05be 0xfcc1efc3df0cf5 0xaec2fa85f308d6 0x1bd42ac8a8506a6) (w 0x1b840fb800b0bb2 0x13cc05c84f109da 0x25a4254861489e7 0x176437a80b509e6)) (q (w 0x1144550841e8953 0xbd42468a3501e6 0x1c4400687f30c2a 0xa6425486eb064a) (w 0x13ce0fc86f50bb2 0x17d42f9846b07bd 0x2bc54282bf19ca 0xc94279889d01a2)))) (q (q (w 0xc9c38783210e22 0x1bd40fb84a90dd6 0x21821efc2990bb2 0x1c7438d857d068a) (w 0x2d424f86eb0e02 0x8741648af901a2 0x63466d85f30c96 0x176437a81bb03f6)) (q (w 0x2d61ef800b0532 0xafc2f986691239 0x254417a82f103f6 0x12341ef8299015e) (w 0x176405a86150fe6 0x874164449f8dea 0x254c18d0be6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,712789),(3,220453289377796),(8,139102516093015),(9,139103724535895),(11,11953868503918762827785),(15,9335079439123485098071),(16,139103321989303),(21,98967322140813),(29,62128917127233),(37,963883583378350217),(40,119860794851527),(41,67102393503549038198374535),(43,5192913424614001442187910292619424),(44,609136323133350497794323972231),(47,29319882625419318772744236),(49,139104865656919),(53,15101239416),(62,563005483926495249),(63,10847149433936490709032),(70,77380144655278989490208928),(72,16980295801),(74,508960089106030613),(75,16980385876),(84,454900950122274857),(86,1121523314164293729),(89,9224241334949502181530),(90,70126220964835478075662483),(91,46733271162933),(93,15101239382),(94,9076816015442857910427),(95,968374535534575763),(107,14228553877),(108,123160269340830),(111,616549756904131678184795725897),(116,4612194980717128228937),(117,103909553528885),(129,623994323909329235074650570885),(131,8080642276071874658451),(133,9298267022916855414939),(134,16980386006),(140,9187518997881305768086),(141,119687825511375798970826793),(144,74357461157846294518292615),(147,9335137974922383892649),(148,3726683702386955296809),(151,508962287391113247),(152,51130982113313),(153,441397847418920998),(155,8449568153646822473861),(159,53332152950825),(165,292768063391260689),(172,1787976885721096196),(185,42540184510209611642191548987187994760),(187,454903698095767557),(188,10773132750418941878293),(205,1139516821416157343),(211,495452588758982663),(212,1085494519158989007),(222,8707894651364685815941),(233,9076798001593164415059),(235,756683909819277361),(236,75264708938390276567982230),(238,414377898989232148),(239,6107619350),(240,5111761501465225093730987721425028),(243,76473745654668521815842913),(249,220455974060076),(261,53330676457503),(271,594281345004146902877802709192),(275,216195324652363781),(284,9076626847213997645974),(286,8855513641600037798089),(287,68725986828343),(293,8523409189079235035236),(295,508960088569323561),(297,8560329705973458854023),(299,217709812457504),(303,614090803484090946724127121425),(304,17531453724441157293981700),(305,19344953156848290564997136),(306,33852284393686771224117264),(308,69218862422772157221511304),(310,70126147029208501911461908),(314,14942191485018731257860),(316,9445872497403442348197),(331,490925348289396781),(346,37782363308677425270931460),(348,40878649505574645177692573188757012646),(350,495452590638030895),(352,609138438975003871658447847592),(370,32989040255012),(372,633898146196650611220726153375),(373,855785096552431766),(377,9076653869361651949718),(395,139096341798996),(396,1035923583082487951),(399,16980385912),(401,119859586490514),(403,1108009767241474203),(404,563017031214342189),(430,8523355139278918459429),(431,138551351550132),(433,68727060832329),(435,34155475169369098644021280),(437,1080966726785761424),(438,35737819283487),(451,106115691282591),(456,1753173),(457,1076465876877131958),(458,292763115857379348),(459,1076465326785740958),(461,562979093835259945),(462,5192923327529889708911492072898728),(463,9335016377178527531072),(464,8375677594009993519254),(470,609138438938101360918879723692),(472,9150666050378011050128),(475,8707908163813708112085),(476,62129319690278),(493,824246153117745284),(495,70126220964837677233250451),(496,3763586205431351590988),(500,15101255764),(506,74356280566225577106915463),(512,7382360095),(515,62129319714871),(517,76473450434700800018735264),(518,98531217821736868141146180),(519,76473450484245892672528553),(524,74357129229057803783684231),(525,77380587539282838114705577),(528,77380144848943670346965168),(538,954878033323925636),(540,328785315336847367),(542,626472924403044530714580517032),(547,8523251547150365376681),(548,224306412503116),(555,51132458672198),(560,5838921747),(561,574464631308591724591334948998),(571,499771),(573,549492486155345988),(574,633901773564567414845756317716),(575,495443793135919174),(576,62128246087753),(578,486445391383535689),(580,7637744768020833730696),(581,633893310308999296356407574662),(585,42540427923880029138430493289587458198),(589,53331616145440),(591,70126220964835478075515027),(592,15053106167432971141196),(594,53331481927712),(596,70126147164347284642439316),(597,7584096333),(601,37480722248663321169739820),(603,1121523316177797284),(604,1783487578738401321),(605,33853465129440271045066768),(607,10603913271),(612,9445872508950931841197),(613,594281345077884325831166582950),(614,77380587593332631518183569),(615,563003284097769503),(616,1044962120431878206),(621,633898145016045481903657509043),(623,616563963369094323335022846103),(637,562985691710398512),(645,540494084604354644),(649,4787215711312250152694669966196900),(677,1121458436535148628),(678,68726725025851),(684,5071174397523272421231499501068471),(686,30240126918697),(688,53332421550112),(694,13429788191944442880044),(698,35737148137504),(704,9187518980837935972488),(709,623994323909329235072704127109),(713,138553499295956),(714,138553499295951),(716,30225949719762040749342724),(717,1139533859148005463),(724,3726625148993387438100),(725,1071984270166769830),(726,77380587629366377950445736),(727,463926289976598566),(729,1787976884513071108),(735,119989577323913041765015622),(737,74357239909522245437104278),(741,1139543212379906212),(747,391843407506776071),(749,67103426624814251081195662),(755,463924642991120452),(759,9335083949870273822884),(766,67074571862063),(775,127005875298344),(779,563003285440143392),(781,454893802491289620),(790,46733808115765),(798,626472924624450497246515601592),(801,14647178705423942434820),(803,50583239294995),(811,6510157841),(817,563000536660934676),(826,8449626711987856973988),(827,15905824865),(830,633901471333153050184327233708),(833,508963389318815791),(838,7382458423),(843,53332488609865),(848,2231320101671632306830276930420780),(850,4169419077551936315397),(856,69219341839917901509468220),(859,77380587354569825738973252),(860,633901768398830475038046003220),(861,3209981195944777261074),(882,1022438075987951764),(892,74357793388417197140459718),(899,563003834994483255),(907,4706083587042524787242653369860265),(912,68726725247036),(913,563000534513369133),(915,1153058409308151977),(916,37782916814587380084842549),(920,8389533797),(946,4990044760015396988735327860834459),(947,213856219611140),(948,53332018872340),(949,216055242866692),(950,30226466255621554296102916),(951,218254266122244),(952,9445602263833815408807),(953,213858904293420),(954,222652312633348),(955,633898146602645627224366383278),(956,224851335888900),(957,7748447747163028619411),(958,131954817949783),(959,3350793),(960,3186967),(962,3252503),(964,1153060608666992819),(965,3350807),(966,1085469776657350801),(968,3252517),(969,32989040254995),(970,8892407130296810021038),(971,41875712476804072622985496182511534213),(973,3252519),(975,74357276793990548076806291),(976,216057927548972),(977,343044507402265591544174252189366915236005),(978,217707194990636),(979,216060075294796),(980,222105241501740),(981,224854020571180),(982,15101255752),(983,119690740200532133456551977),(987,51130847756321),(988,8523251547150365327510),(989,1012672735568818532255474860078),(990,62129319755838),(991,3318085),(993,9335065917328211648672),(995,4612172462718655832137),(996,6789217039383924482121),(997,1783457341564592145),(998,222657145061452),(999,218259904036963),(1000,217709342736460),(1001,224307217989731),(1002,8892393620597372223599),(1003,4612140932571314167849),(1004,454917444138770437),(1005,436884902009708561),(1006,9335137994714801275044),(1007,292766963879632913),(1008,454900949786730537),(1009,563017029805056045),(1010,3726656680789191196708),(1011,5213173547064266558391782328311956),(1015,463901001746030614),(1016,9187586566722210504888),(1017,8560329705973257527462),(1018,68723436593188),(1019,250089278182088114108220383238),(1020,8560329705973257527465),(1021,1121528813735911607),(1022,47832447229983),(1024,86871083065377),(1025,8892375604550803497156),(1026,4169459609948582846505),(1027,8855301925678172479529),(1028,900799097895395409),(1030,62129319895113),(1031,1080943079768596521),(1047,8523251547150365376647),(1050,77379554490089513994674321),(1051,62129319632937),(1052,463901001544704022),(1055,4612194960923569856553),(1056,131957436039341),(1057,59927746158624),(1059,8560329707622524969126),(1060,68725986893841),(1061,68723839205393),(1062,633901773564567340621071032340),(1063,69219231389185426411004063),(1064,8855504620655411175605),(1067,29140346839060),(1068,8855464076159572877366),(1069,5132066193082262229881420199624758),(1070,58035486826500206619902100),(1071,77380144830927622167199917),(1074,131402243891334),(1075,1067408643198722116),(1076,62129320009773),(1077,16624611785777595736539140),(1078,4706086072896130666837051257503824),(1081,508967238280945737),(1082,508966136889843753),(1083,7932969249239809179798),(1084,1139543212245393585),(1093,77380439942792452984569952),(1094,1085494519158907076),(1095,1157562001754161216),(1096,72846304058987637320040653),(1097,819754100241850514),(1098,125355601207437),(1099,8892402629997261094961),(1100,8191322758108935544991),(1101,1085494519158833325),(1103,35738154885151),(1104,56630687973449),(1105,463924641380319239),(1106,828762948898160788),(1107,1024062),(1108,8389058591),(1109,1153058409308160169),(1110,563009333223923780),(1111,679998),(1112,8523328117690751852689),(1113,463909248217432086),(1114,56630687899670),(1115,2028384578034299038793861311807492),(1116,74357129229051205103542439),(1117,1071984270166614182),(1118,67077793439806),(1119,60477300727830),(1120,4161200150),(1121,5838888982),(1122,34088551882774),(1123,35738154696735),(1124,633901773564526867605167014047),(1125,8389361724),(1126,1040457422433755271),(1127,8855337954475258486820),(1128,274748717414916102),(1129,9445872508950931742894),(1130,8053751880),(1131,5839167558),(1132,33854018585810625662386222),(1133,454910297179234340),(1134,101709120978984),(1135,74357498236005668642955430),(1136,101712879157288),(1137,1024110),(1138,968375087236694163),(1139,454896551404675113),(1140,101716972797992),(1141,74357756274223527499186326),(1142,8389509182),(1143,69218862422775455957721223),(1144,8389140535),(1145,9334908288592877338778),(1146,6936804533563708219540),(1147,8892402629996791210129),(1148,106115355779241),(1149,30240126828564),(1150,30240126607365),(1151,17531453764973553806098438),(1152,9445872508951536042172),(1153,549499634591744047),(1154,3320765255823988736044),(1155,37782252628212985899696158),(1156,959370087072440467),(1157,8449599695888791535749),(1158,77380144655278989490192553),(1159,9445872513898734166197),(1160,4169419072054378020868),(1161,55528894382085),(1162,7584145470),(1163,77380587377133459514589332),(1164,9445872508950931939516),(1165,8781695141206178586793),(1166,131957436039359),(1167,116561655931021),(1168,745534),(1169,67103315980377507874783391),(1170,3984951630217771253780),(1171,4612194980716322824212),(1172,12819341489),(1173,46733808001044),(1174,8523301086745796616327),(1175,483359),(1176,10134659209),(1177,5838921759),(1178,7932928714643804045462),(1179,72845197092194933510815880),(1180,117110136283270),(1181,53330676514871),(1182,32989040254996),(1183,8389492796),(1184,136901613240372),(1185,35737819299878),(1186,8560320698775009566884),(1187,727939572700690847966047551493),(1188,9076816018191838306482),(1189,68723033915428),(1190,2292127711867563191954186176897030),(1191,86867928686625),(1192,70126220964835477874401430),(1193,56629211357225),(1194,35737685065760),(1195,1958013),(1196,35737349390367),(1197,9335097462319832735945),(1198,86867257516055),(1199,139100905971886),(1200,9335097462319832735908),(1201,76171182117838041390874820),(1202,109960826789897),(1203,2292135137996457148764911801876486),(1206,56628540219439),(1207,34088551882790),(1208,454892702644117542),(1209,810742502202318997),(1210,53332018856001),(1211,32989308690452),(1212,454914145604149301),(1213,454917442998018089),(1215,486444291267928132),(1216,454910296977907782),(1217,15905824860),(1218,74356022284786947610296468),(1221,2056254),(1222,4362510367),(1223,8389492828),(1224,35737819324454),(1225,54431530385428),(1226,9335160511064878760114),(1228,53332018872373),(1229,8389304385),(1230,3691388975),(1231,562985691106377760),(1232,563017031214440493),(1233,77380587377133459648290849),(1234,508942496047636512),(1235,68723168157716),(1236,5192893603971444587741012646658121),(1237,8389402656),(1239,508942494772543496),(1241,454914145604223049),(1242,414377898519330836),(1244,33854018585804027250196524),(1245,563017029805252677),(1246,81919790981188),(1247,846777897297813668),(1248,571996610207115187458072174742),(1251,508960089106333704),(1252,508960089106333764),(1253,4612194984565687418948),(1254,106115557138606),(1256,563000536661000252),(1257,508960090381426720),(1258,53332018757652),(1259,68009715161141307633746065),(1260,1121499673590669445),(1261,900812295524917382),(1262,828761849185280148),(1263,10603995228),(1264,1121499673590669476),(1265,9335097462319832473764),(1266,6510256160),(1267,10134151238),(1269,1121513419029667974),(1270,76473450461726243993059496),(1271,4501510013223724130348),(1272,30240126844950),(1273,8560320698775009263749),(1274,454892702174330888),(1276,563000534983155732),(1278,9224480046622218576019),(1279,130300517253180),(1280,6510313503),(1281,563017031214735452),(1283,67625804243023),(1284,9076816017641746686098),(1285,74357830281905344559308966),(1286,8188207151),(1287,1153058409375260853),(1289,633901773564580930594052513960),(1291,68725315903541),(1293,9445872482560169549984),(1296,1121528813870391480),(1297,105565935476894),(1298,1121523316177813670),(1299,117658348609669),(1300,454910296507842580),(1301,118209782145156),(1302,4612194980717128228900),(1304,8412562077158187901096),(1305,9076694401758298259591),(1306,131957435981998),(1307,4095641104608263618604),(1308,463918595274489894),(1311,62129655570480),(1312,67627347927110),(1314,77380144655277889709932703),(1316,8389304373),(1318,454916893846347846),(1319,8523251547150365278295),(1323,508946894631018513),(1324,9445602263833815277713),(1325,71938096822548198350643345),(1326,633901771609009859601386586180),(1328,8523251547150365376687),(1329,56630687752199),(1331,77378373745326616365760657),(1333,6936804533563036868742),(1334,9445872513900143747260),(1335,9076843046387410083975),(1336,1022420481855627428),(1339,8523224525002509566087),(1340,869299744128032949),(1341,9445818439364641202336),(1343,8449437547608159715461),(1344,9076874545743393079471),(1345,76473819184913246393303190),(1346,8523251547150365401238),(1347,828762940978290711),(1348,1107986675685179443),(1350,463926292795170823),(1352,1139531664621158509),(1353,8389140511),(1354,8855301943827497287845),(1355,9076820505846466666662),(1356,131951059410985),(1357,6494006103054195196039),(1359,131954818285649),(1361,139101174472878),(1364,1130533264211607716),(1367,67077793103919),(1370,454896551270432809),(1374,4612194980714644938793),(1375,16040017982),(1377,846777897163571333),(1379,3136320334185749331972),(1380,508960089106317320),(1381,56826302738913760392159300),(1383,76473745654669071571656888),(1384,382843355748802580),(1385,31131979875570177766735876),(1386,131399223705648),(1387,633901773084911518939671339176),(1388,91812442480676),(1389,91820294275113),(1390,106115355779217),(1391,7121271971551084273725),(1392,508963389520142377),(1393,609139043400997661833436709030),(1396,495452590638030889),(1401,968380035039142047),(1402,53332421550148),(1403,633901768398830479986183807017),(1404,869298094457921700),(1406,666600918867165236),(1407,8855513621256522236069),(1409,6510305312),(1412,463924642386993193),(1413,7382425631),(1418,58337607596435821894566047),(1419,9076667383459068944534),(1421,1139547610426122409),(1422,68727060865084),(1424,68725651243067),(1425,8389361723),(1426,68727060791341),(1427,68727060865116),(1428,8187682863),(1429,401455),(1430,633901773084911521688450408616),(1432,37480832969667857997201452),(1433,4575283472122811891761),(1435,90712461066248),(1437,3959873574),(1438,37480832969660160073408558),(1440,869298094457921684),(1441,9445854497301805408425),(1442,1139542110049312935),(1443,463909248888660009),(1444,247725470584791078),(1445,68726255427661),(1446,72846562344937013135351984),(1448,59380540940324),(1449,1139516820879220884),(1451,59380540940356),(1452,9445872508951536099516),(1453,1139516820879220900),(1454,55531578957860),(1458,77380587498735597255950484),(1459,33853944789819433645621292),(1463,454917444139106381),(1464,1071983720276877513),(1465,56631627014151),(1466,990910129817288852),(1467,72846340826363998915141768),(1470,68723839295520),(1472,108312969494662),(1475,68915560935102388437680260),(1476,22542538678277),(1477,7932969250889076744342),(1478,5839044659),(1479,74356870862035935812698271),(1480,68723839205408),(1481,77379997225459182223335584),(1482,12684599388),(1484,8892371093253319286929),(1487,33853944789827131569438764),(1488,626470506219228780348556173457),(1489,9445818460256972906672),(1490,8892375605650314944687),(1491,3320765255824458498092),(1492,50583642480708),(1493,77380144655278989489987729),(1494,463926292258414633),(1495,76473450434700800018342033),(1496,5192923330552536312854939442921660),(1497,9445872508951535780027),(1498,4989943235330579381096770515427401),(1499,75264044833085625088704680),(1500,9445872513900143411373),(1501,77380587633869974691815598),(1502,68725986992160),(1503,132504104681649),(1506,609136625549358428175966994566),(1507,7382507551),(1508,463901001410486308),(1509,68727060881470),(1510,138555311235258),(1514,131957436063918),(1517,463904850171019311),(1519,56631426162767),(1520,7674638256168252850309),(1521,88255311515560969450618884),(1522,563017030878896181),(1523,138555311210687),(1524,981902380739747991),(1525,1992383480595044417540),(1526,53331213156369),(1528,62871669684270893737582734),(1529,6510256193),(1530,563012083211083824),(1533,9445872513900143747292),(1535,130298906689604),(1536,8389402677),(1537,131404995559591),(1538,62128917127200),(1539,508960090381090833),(1540,454914145604149268),(1541,9335178527112722612397),(1544,8892375604550803300525),(1545,35737282355232),(1546,1153058409979633848),(1547,9187550532977523703905),(1548,77380144848951916751347888),(1549,1085497268072390820),(1550,9445854497302611009720),(1551,1121526065091354820),(1552,66498779337626646268231814),(1554,100615985488004),(1555,9187519006128649724039),(1557,42540285907390561996526975170991505576),(1558,455617249159663426611051831332),(1559,1121527164602982497),(1560,1153058409308528824),(1561,8188207183),(1563,58337681405932864185557137),(1566,9224480049372071608498),(1567,35737819324438),(1568,4612194980714980483113),(1569,7268863942938726662278),(1570,544758000333941088814342766726),(1571,9335174025162362724533),(1572,5704687637),(1573,62128916783121),(1574,490934695480574020),(1575,53330676473909),(1576,76473450434700800018350225),(1577,8389361729),(1578,9076883578784056991945),(1581,46733606690866),(1582,70126147096801536703266948),(1584,9334881264245931360420),(1587,292768063391268881),(1588,609139043437913678975786860679),(1589,74357461301979076927676551),(1590,9335137996365948010660),(1591,1139543209829441713),(1592,35737685082132),(1593,139105066508434),(1594,14026547292),(1595,35737819324436),(1597,1040457421494231173),(1599,35738154885168),(1600,3800484190580187258921),(1601,1135039063399170237),(1602,508967236401635369),(1604,14647102120587555913734),(1605,9445854497302006735029),(1606,19042611007968290875162628),(1608,9150634525732254580777),(1609,53330676531260),(1610,8523301086745326813319),(1612,9335137994716412084412),(1613,7932955736241568268438),(1614,9335174032860353724600),(1615,8523224525002509721750),(1616,1139547611097522360),(1617,30829748465705265861550086),(1618,29140078370836),(1619,846777347407683732),(1620,1031424932129874068),(1621,8560320698775009263765),(1622,69822882502617717389164677),(1623,131957436039345),(1624,75264524646616316440338529),(1626,8523251547150365376678),(1627,3320765255824324354092),(1631,463926291520200745),(1632,67623992074276),(1633,1040457421293019305),(1634,563003285440069692),(1635,959366236768223379),(1637,222105711386670),(1639,391858251249369095),(1640,16711852128),(1641,130298906689572),(1642,6510256159),(1643,68727664902209),(1645,9335097462319832539309),(1647,131957435777167),(1648,490936345016475718),(1649,131957435982001),(1650,70126147164364328548991125),(1651,8389533799),(1652,1819489987679658030),(1654,8449599694789079015572),(1657,77682560577619534850367654),(1658,1153060607592603709),(1659,131957302001805),(1662,139103322218702),(1665,77380144848956866029813934),(1666,954875284611965093),(1667,9335137996365679403184),(1669,9445872508950931841198),(1670,9224493560170953719986),(1672,828762946817368167),(1673,454892702778163205),(1674,1153058409375260841),(1675,77380587593332631719485585),(1677,9335174032860353331369),(1678,9224480048822248685746),(1679,1153060606586691772),(1680,995412079304810661),(1683,1139547611097129129),(1686,139095066730549),(1689,454917440850173957),(1690,66498779337646440900370566),(1691,47832447107091),(1692,563017029335531597),(1693,74357498236005667501957255),(1694,88255274414892394825711620),(1696,62128917127199),(1697,62127776063527),(1698,7583981647),(1699,1040457422299799716),(1700,84023517582450822507380754),(1701,279804977871408416812245041188),(1704,68010268423848631332905102),(1708,6510190624),(1709,16711852118),(1710,14295171158),(1714,9187564043773250863158),(1716,16710811732),(1717,71939646596753318401589398),(1718,508962287793840164),(1719,27203967239142594794635270),(1720,8892402627796626940069),(1721,247606143699950350403966746630),(1722,17531416839961858464342022),(1723,508967237542551600),(1725,8389402689),(1726,9335083949870810767524),(1727,77380587570810235804811452),(1728,454892702778335252),(1729,8560118009301034123397),(1735,1031427681043259561),(1736,74357498236005668642668679),(1738,941292458858586129),(1741,9076870068535266394151),(1742,1071983720276615337),(1746,463904850171043881),(1747,508963389251854384),(1748,37783101318059662709833774),(1749,463901001410486280),(1751,103912238358629),(1752,1044962119425245271),(1753,589329282504707861550000816215),(1754,954875284611965077),(1755,71335183677961894102401192),(1758,626473226450000462390811525308),(1759,4362469407),(1760,108312298430598),(1761,14831853600),(1762,26391030702085),(1763,4161200166),(1765,1121520016099434630),(1766,55531914371117),(1768,56630687899710),(1770,37782252628212986168188974),(1771,3800484189480675614761),(1772,56630687899686),(1773,161082346160172),(1774,68726725238869),(1775,1112492474403037348),(1776,30829600855720029130375172),(1777,309518561313305554164793163820),(1778,391858250309730311),(1780,60480052453449),(1781,62128917282889),(1783,1035941177416278159),(1784,454910297112125460),(1785,55617265986633110162939977),(1786,495452588557590569),(1787,8188125263),(1788,563005484866117705),(1789,6107619398),(1790,56630956449865),(1791,106115691372716),(1792,19647184611749197334495236),(1794,7382507579),(1798,68727664902229),(1800,283753167957860360),(1802,508942496182009897),(1803,68726724976693),(1807,508942496182009901),(1808,62129789599789),(1809,67074370428967),(1812,30829748429675369062522886),(1813,563017031214809165),(1814,222105711403052),(1817,279805279438555332391464910852),(1818,35737819324464),(1819,74356059178275094828253334),(1820,574474000741979680196294533256),(1821,51131653275669),(1822,490917101146767368),(1823,77380144857966263972266129),(1824,67627347927078),(1825,7584145446),(1826,33551012273072582468943916),(1827,463918595274367017),(1829,6510215199),(1832,19647332235249081842548777),(1833,212944427136656478618158940164),(1834,463906499438485545),(1835,414377899861377029),(1836,56826302738913760392159305),(1838,53332018733109),(1840,563017030409134125),(1842,35738289045525),(1844,8389255239),(1845,68725315878991),(1847,68725584339004),(1851,391853304319385607),(1856,67077591801911),(1857,418870503500283925),(1858,9335083949869669654692),(1859,483383),(1860,77380587498735597725876384),(1862,454899300049461268),(1863,633901772789642016568768602175),(1864,382851052867166270),(1865,1085497268072390852),(1866,77380144799411771899748512),(1868,626467786025566774630070681732),(1869,1319616817119240233),(1870,106113677393950),(1871,10773389486384832880644),(1872,1992383480595245744132),(1873,106115288703030),(1874,16912318556),(1875,77380587552798587014054061),(1876,7010591510957521100935),(1877,508966136890007593),(1878,62129319714847),(1879,8388993063),(1883,1085493419445690537),(1884,360328107061862407),(1887,563000534983155748),(1888,8855477612801408032937),(1889,56631627382820),(1890,12080291861),(1891,391858252457369607),(1895,1112516666678870180),(1897,105015642783903),(1898,563000537063768090),(1901,74356280539203979342659716),(1902,37782363340203724858834988),(1903,10847144917140509089798),(1905,72846082621492610465308804),(1906,1076477972109123721),(1908,8560226109437797523465),(1909,1153058409173934249),(1911,250091091644622525645818544165),(1912,69823804916390844010201257),(1913,508967237542346769),(1915,30225285519868054475153412),(1916,7583948862),(1917,62128917127229),(1919,596757225156310956348273844374),(1923,1139547607204700272),(1925,9445602261633114185789),(1928,14631403599),(1929,1076487319165960367),(1930,8818584118607547416748),(1932,486445391383273513),(1937,77380587498685011130130452),(1938,77380144830941916288377008),(1940,62128917282895),(1941,8560320698774204096645),(1943,77380587593330981982445756),(1944,70124818818631641123307656),(1946,74357793388417197140197542),(1948,626473226597592430477972045996),(1953,5192923329041194570895914067009712),(1957,1085498917339480236),(1961,50583642456090),(1962,9445818463007429484711),(1963,77380144848956864553672879),(1964,5192893616968946859784893688610984),(1966,4501469474229873811500),(1967,626473529050466816413817823404),(1968,76473745654667421163258044),(1969,136901614297140),(1970,4868293345967529398097962876371080),(1971,8523224525002106986646),(1972,53331615809553),(1973,34155880939180379420876841),(1975,50583642497050),(1979,42041541452770861791971978035911262340),(1980,42041541452770861791971978035911262343),(1981,222105442885678),(1984,328789163828887559),(1985,5192923331761462132468469508546741),(1986,508967235126427693),(1988,9187519006128850985095),(1990,1139543212782469326),(1992,9334881263145949929620),(1998,1153060608063275196),(1999,15100207176),(2000,13489864788),(2001,139103053717710),(2002,9664471073),(2003,77380587377133459648290896),(2004,609122116668293273752850309140),(2010,15101239368),(2013,1031444175731146949),(2017,7342659926432953974919),(2019,8523251547150365376551),(2020,7674732831760427630725)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2691909 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ce4ad870d08a1 0x1c4c226843712c5 0x2e420f86eb09e6 0x7ec505895101e6) (w 0x1854246849f0952 0x341ef80b50fe6 0x2d614c85d90dea 0x63c7958ce514fd)) (q (w 0xf7e001881c8173 0xc46728253001d 0x17640c684a90bea 0x151224fc0b50532) (w 0x1fcc51984a985f6 0x176437a8253037e 0x13ce05a800f0532 0x13cc79584a90171))) (q (q (w 0x114205cc2990bb2 0x1bac2758fbb1006 0x107c02a82f5064a 0x30440fd82990c22) (w 0x1bd405c85d9174a 0x63c00744a98d1e 0x3a2a2c1bf09e7 0x6fc2a2880393e6)) (q (w 0x2d425486190a8b 0x12a637a80b90bb2 0x200e007818f1005 0x2d42ec85450c29) (w 0x28d22a2c6f50172 0x6fc3f9805512a2 0x2d414c85d91006 0x3a05cc5450172)))) (q (q (q (w 0x2e425482531e56 0x2e605a85d90a8a 0x12a62ec80b51005 0x151637a841d1a75) (w 0x11441a9868f0cf5 0x2e041f782c90be6 0x1fce2ec800f0062 0x25243f984f30be9)) (q (w 0x184c0dd849f03f6 0x2d414c86f50c32 0x176405c85450952 0x282c396867a8fe7) (w 0x13bc0fd86eb0376 0xfbc16484511292 0x63c2fa85f319ca 0xa6437a849f001e))) (q (q (w 0x17642a284a9016a 0x2e43f984170826 0xc943388712816b 0x4443bd40b9889a) (w 0x17dc0c682bf1da6 0x12a615f80be893f 0x1cb605a861f104d 0x17ba3bdc4ef1329)) (q (w 0x17be0c7845107de 0x259c3b787af1751 0x12bc409806500c2 0x206c217842d093a) (w 0xc9424f80a50796 0xbdc64d86eb0ce2 0x239407984f108a2 0x1bd43bd85ef001e))))) (q (q (q (q (w 0x189431182990bb2 0x107405a860d07f2 0x20aa192c72d082e 0x206224fc64b0e3a) (w 0x17dc24f882b068a 0x1bac0c783ef0e02 0xbdc079852b001e 0x176437a82ed05ea)) (q (w 0x107405a860d0532 0x3d941d8449f864a 0x2e429186ea8a57 0x127c14c85d90dea) (w 0x63c1f785f68a47 0x13c45f386ea8f5f 0x1bd429187af001e 0x113420e82990bb2))) (q (q (w 0x17da226c49f064a 0x29fc56180311906 0x1bd44728edb031e 0x183430f82990bb2) (w 0xe9440c449f816a 0x10b440d4523828a 0x148c2e884990f5f 0x15241b2875f065a)) (q (w 0x2741d8452385ee 0x83c04987af0932 0x148c5c7836103ea 0x1bac16485530aae) (w 0xf2c48f80270062 0x11442fb894909de 0xa642ec86f5031e 0x1894310861f0c46)))) (q (q (q (w 0x107405a860d07f2 0x113424f82f7082e 0x12a42fb4093864a 0x3c1f984f10eca) (w 0xa642ec86f50126 0x127c20e80b50c46 0x20aa049c325089a 0x13bc37587011c1a)) (q (w 0x1134049864b08a2 0x105c14c85d90dea 0x3fa049c81d064a 0x32d451982f10716) (w 0xc9614c86f505ee 0x24e40e80930721 0x3b4c17a805507b5 0x113614c818f031a))) (q (q (w 0xc944848a791969 0x2112192c29905ee 0x441d1825d114e 0x36ca24fc3651052) (w 0x2d430686090bb2 0x1894310849f0532 0xcb439680b50126 0x189412e8812893f)) (q (w 0x3d92254c72d016a 0x14542e484ef8106 0x6344ed8547119e 0xb243cb81670bda) (w 0x24e426e844b0906 0x36c02a851f083e 0xc941fc86210532 0x24c24f88130022)))))) (q (q (q (q (q (w 0x188c312861f0c1a 0xd14415449f816a 0x127c17a83650746 0x2d430682990022) (w 0x20a425480930dea 0x206440f80b50c42 0x24c05a860d064a 0x154c2378450864b)) (q (w 0x44224fc90b037a 0xfb405c85f7089a 0x1e7c64d87650ab6 0x127c00780f3198e) (w 0x105c27489390dd6 0x18340498325083a 0x2d414c85d90dea 0x14542c787128127))) (q (q (w 0x2e62ad84e907da 0x2e422885a70221 0x331c3cf852d0ab6 0x13a4375809301e6) (w 0x2e637a85d90532 0xb24395846f1905 0x446485818f037a 0x187464d84911239)) (q (w 0x1bd407d81bf0a5a 0x4460698110864b 0x44400780d10171 0x1bd427486eb064a) (w 0x2d430f82990bb2 0xd6c16440b98126 0x6ec4754111831a 0xa6437a81fb075a)))) (q (q (q (w 0x44438943258126 0x331c3cf855b064a 0x1bd44fe80d10532 0x1f7c3ff444d8bb2) (w 0x11be40988191022 0x273424fca810759 0xbdc5a089dd069e 0x12a604982990dea)) (q (w 0x2774190849f03f5 0x34404982991212 0x148e2ec86f513fa 0x1c342abcd7d08a1) (w 0x18740fd869506c2 0x344254809305c6 0x1bd44fe8321089a 0x156e29182bb0bb2))) (q (q (w 0x83c10d8bd50139 0x2c03d855b03ea 0x148c171861d10ca 0x3404985d90dea) (w 0x3bc06884a908de 0x188c30f8625089a 0x1714277420f816a 0x14542a385c90b12)) (q (w 0x83c16485ed031a 0x188430f829908de 0x1ec07784ed0172 0x188c0068625089a) (w 0x344254800b016a 0x1714041852a841f 0x14542a385c90b12 0xcb416485ed031a))))) (q (q (q (q (w 0x188430f8299041e 0x189403d84ed0172 0x2c05a8623001a 0x1a62107c0d10952) (w 0x1874226c713089e 0x8740de800f037e 0x7d40fb818d0592 0x187c14c85d90dea)) (q (w 0x11be1078093016a 0x14542f683610591 0x176414c86eb179a 0x92a277c0b50dea) (w 0x14542a385c917e2 0xb2422584950bda 0xc84142869917aa 0x177430e84ef03f2))) (q (q (w 0x187c31286210c46 0x1bac05c8093016a 0x92e37a85d90532 0xeb419084f30591) (w 0x11bc125860b037e 0x1bac1078093016a 0x92e37a85d90532 0x3eec228858f0a29)) (q (w 0x4441d681fb0d2a 0x24c125870d0e1e 0x1bd42ec82990dd6 0xaec2ab83608497) (w 0x163c39e436189d6 0x13be476882a88df 0x13ce408881906e6 0x3c07a845108de)))) (q (q (q (w 0xd84164818f0bd6 0x7ec33f8a810d2a 0x176437a83ad064a 0x83c04980b50532) (w 0xd8612584eb0dc2 0x207c0088a931055 0x20a440888190172 0x4821d6c0b50c42)) (q (w 0x26bc41341218dea 0x24fc43745239026 0x1bd417a81970a46 0x192c275844b0bde) (w 0xd402d82c9065a 0x6f4312818f08e2 0x83c14c8121001e 0xfb42ec861f0496))) (q (q (w 0x7e434c4035816a 0x1874225861f0243 0x2d404985d90dea 0x92c42083608497) (w 0x12a422580b50c3e 0x24c2ec86f50c3a 0x148e0c686748497 0x187c37a81bf15c5)) (q (w 0x7e42258093016a 0x17641f6852306c2 0xb8c125452b8952 0x29fc1d68ed3006a) (w 0xa64254852b001e 0x17641f68523041e 0xafc6be84f2806b 0x7ec07a8a8105ee))))))) (q (q (q (q (q (q (w 0x187433f8121064a 0xd4069800f037e 0x2d430f82990dea 0x148c225820f0126) (w 0x2be201ac5d907da 0x4866ff89cd031a 0x207c00888e31055 0x2e405a86211052)) (q (w 0x24c0df861d0cfe 0xd8205cc6f50bb2 0x12a4164867306a6 0x34c0c781bd0f2e) (w 0x176401a80b9001e 0x83c05a86210532 0x20bc5408120806b 0x6fc30e829905ee))) (q (q (w 0x2e604985d90dea 0x1bd454282390241 0xd5424f41bd85ee 0x3c561834f139a) (w 0x12a405c81bd015e 0x24c14c86f505ee 0x6f607d8a768173 0x207c278810b017d)) (q (w 0x176400182990dea 0x3c07d8390817f 0x207a085c29914fe 0x3f241d8420f81f6) (w 0x5141c880f910ca 0xb242fb832d134a 0x192c107800f031e 0x19fc64286a90932)))) (q (q (q (w 0x1bd408582e30c3a 0x24c31182990bb2 0x187c310825d0006 0x2fc05a86250e5a) (w 0x20ac2be86b08217 0xa642ec82c9065a 0x187448e82f4841f 0x16c0cb80590497)) (q (w 0x63c0e881cb001e 0xa642ec86f502ce 0x83c04980b50c3e 0x1cb412e80bf0216) (w 0x207405a86251026 0xd143314059806a 0x2074060882b0afa 0x2e440c8059006a))) (q (q (w 0x6ec1718c6080b3 0x19cc47981fa817f 0xc4170810f0bee 0x1a544af82c90586) (w 0x63c2f780bf0c3a 0x1dec07d80f9001e 0x24c14c85d90dea 0xe4440e403180b2)) (q (w 0xc601a8031017f 0xd401880f3017d 0xd6c68f85228063 0x17042cf832508a2) (w 0x1bac29685490e1e 0xc405f877b09e2 0x188c3108093006a 0x176414c8059016a))))) (q (q (q (q (w 0x6fc125410b8dea 0x2fc3bd85ef001e 0x187c04980350062 0x176414c8059016a) (w 0x3a12107c10b0dea 0x171c39e424b831a 0xa404e42e18e72 0xa1406a80230762)) (q (w 0xb842f586730592 0x1a5424a848712be 0x14b4370810b0532 0x2fc107859f0dea) (w 0xd405c80590062 0x24c311861f0c42 0x201a06ac0b50c4a 0xd3e4b281cf101e))) (q (q (w 0xd8604484c30139 0x43c1b0834f1025 0xa1401480230656 0x19cc16482df064a) (w 0x3c170818f1586 0x65c0dd81bf12be 0x14b437080d50c3a 0xc405f877b0b3e)) (q (w 0x189404980350172 0x16405a86230c3e 0x42c37a85d90532 0x188401a8549041e) (w 0x17c2014c0b50c46 0x11b460f40319f76 0x25944e3403588e2 0x27202cc81b104e)))) (q (q (q (w 0x166409805915fe 0x3b52049c3d312fd 0xc4205ac4e10ace 0x2e617a82eb0532) (w 0x226a06ac25b1095 0x8d42ed410b87ce 0x172a087c36b050e 0x83e3328e931a42)) (q (w 0x3b1a11ac6cd1285 0x3b7c16b42878da6 0xf4462642e185aa 0x1ea422b8775131e) (w 0x1c72192c68b146e 0xd3e1a183a30406 0x118445084e50649 0xffc53188a706ee))) (q (q (w 0x197c1eb842c864b 0xd863e6848108f2 0x115c4c7845919c1 0x11e475c876e86d7) (w 0x1394273890506c2 0x1fb447185210a36 0xd863d487ab0f4a 0x229c1d6c22f11c5)) (q (w 0xf460ae89d68763 0x2e3a0ecc6f103b1 0xe2409044578dee 0x11b63a98f2e8243) (w 0x3d7a238c7531a15 0x7d438b449f8dae 0x13ce3a98a128953 0x1f92174c75d05d1)))))) (q (q (q (q (q (w 0x1bd415c452387a6 0x97e0e3825e8573 0x14ae1508c7b001d 0x155e6ff82fd088d) (w 0xb022adc3e51119 0x8c636086150462 0x1b52160c3eb0885 0x81c17243e187c2)) (q (w 0x1eea2e0c349127e 0x1c7a2e3c4490e06 0x1d6464545db8ade 0xbdc6ff82ec8bd7) (w 0x2c006807a8bdb 0x17be5a481ca801b 0x8bc34f84791371 0x229c47185b5146e))) (q (q (w 0x188c1f585f48c13 0x176431188de8c17 0x2aa4536460d8de6 0x3b7230ec7530cca) (w 0x10d411846638666 0x1bcc309818f030e 0x187c7498c1b0bb2 0x10d60a88c668463)) (q (w 0x19d6001801110f9 0x47e08e811f1195 0x7ea34fc47911c5 0x1ac6373829f1d6e) (w 0x8ae115822f0c0d 0x40471c8301088d 0x1be2080c00b144e 0x6844594717883e)))) (q (q (q (w 0x6dc77882b88e5b 0x3bc4265804a8573 0x1fe447c8f31091a 0xc04373829f1176) (w 0x240f0404b836e 0x176437c8bc50896 0x1d967b58ce88ebf 0x1e5e17288d111f5)) (q (w 0x1e7e6768d3512e5 0x37446ec8a870a41 0x138c6b747af87fe 0x1eee28184ff09c2) (w 0x23023efc2991269 0x15c444147e586fe 0x37c422f8ac68fe7 0x3522401c3d30a06))) (q (q (w 0x138c2248cb70f16 0x24fa403c6d309c2 0x232a407c65b1b9a 0x158c7b785b7022e) (w 0x351c56d8614905f 0x1e32420c6230bb2 0x1b44584427d84fa 0x112432f8ddc8f1b)) (q (w 0x60465647ed8fda 0x2116421893e8303 0x181a110c91f0441 0x8ac1d382250452) (w 0x212e3258cd68c0f 0x15cc2da84590e35 0x134c03b826890df 0x2363a9808c84d3))))) (q (q (q (q (w 0x21d23f6c7ab0fd9 0x6842d748758caa 0x45e08b80b490fb 0x26046f883f903a5) (w 0x226e3258092911b 0x98a0e2c0490389 0x98e35386ad0406 0x32da44ec48f1bdd)) (q (w 0x22bc3a1834708f2 0x1b2c2708455127a 0x16d406689990a06 0x28c45df44558ae2) (w 0x11e6140835710f2 0x3912450c90115ad 0x24bc6ac85b90402 0x231c5e38b2b1242))) (q (q (w 0x22ce1b9814f074e 0x20522f7c1990bdd 0xd5c40a48c1939a 0x116e22d89ba919f) (w 0xdbc0d082350e89 0x176430f8c10846b 0x237e3488a5a8e8b 0x1c2c14983770635)) (q (w 0xa1e14385d68637 0x32da3f9c5770fe5 0x32d2475c8af1a8a 0x21aa479c1b71d82) (w 0x15bc2dd486b852a 0xd5c23c83c891f3 0xe343348d029217 0x2fa49ac3af070e)))) (q (q (q (w 0x25a627b89518a72 0x25ae37d88d51036 0x1e5636387950d7d 0x1b1c3ca844102e5) (w 0x14fc4a841738502 0x1e561be8bda8883 0x20524b9c5a71131 0x136c615497d85ee)) (q (w 0x26061a5893e89b7 0x2fa13dc27b10bd 0x3a924c3c53b0a6a 0x29ec40a49898c96) (w 0x2efc3378776932b 0x112c1c28dff0712 0x265e17e89368cdf 0x206a4d6c64b127d))) (q (q (w 0x4b405a49af930e 0x11dc2db886f0c12 0x263c1048703114e 0x2eec40a40b58ade) (w 0x49c1ab88a0825b 0x243223bc75305ee 0x81c15848a185fa 0x1822486c349127e)) (q (w 0xce4417898f10de 0x15dc38188cb069a 0x2794298881c8c13 0x207c57988110292) (w 0x232a417c8150c12 0x20aa4d8c8a715be 0x33b2417c81b105e 0x20bc41049b78abe)))))))) (q (q (q (q (q (q (q (w 0x18a4337482f935e 0x35fa337c4c710be 0x64c336866f0a1e 0x11dc561846d0782) (w 0xd5c5ad8b5308f2 0xa644178753024e 0x26bc413881505ee 0x14c440f41279036)) (q (w 0x1b0a23bc01105ef 0x11dc6bf482f957e 0x19b41c28bbf0cde 0x206c4d787531bfe) (w 0xe161c48aa3104e 0x19be4098f191045 0x1d4c2af873f0c96 0xa0c3ff485f904e))) (q (q (w 0x16dc0a2814d078a 0x2284093885f1022 0x206c2368753070a 0x26bc4108825104e) (w 0x19d633a8886829b 0x221242fc011103d 0x5bc46e459b8b36 0x13fc00e84e30b32)) (q (w 0x11cc2af89b50a06 0x114c263866b1a3e 0x11cc2c8847088e7 0x70c00480370102) (w 0x7dc05988770212 0x3e43a982cd0732 0x2ee40fd40378a62 0x136c5d580370103)))) (q (q (q (w 0xde3a988a10dee 0x1cac22584c70eed 0x1c342388bbf0b22 0xda084c7530e1e) (w 0x207404882a51d8a 0x53404885310212 0x206c1c28127135e 0x15542c84037904e)) (q (w 0x14c439c81098cd6 0x2cc238881f0ea6 0x1d4c04082a50026 0x315413d84508103) (w 0x20436f870d093e 0x26bc01b86290dea 0x209c40d8753024e 0x134269808e806f))) (q (q (w 0x91436282f5026a 0x1a440dd8ba30dce 0x20631486f5174a 0x2082047c66f1049) (w 0x26d2059c55f13be 0x208c40e816f1d8a 0x24429882a51026 0xe1445081270abe)) (q (w 0x209c40d846d0ea6 0x1cfc325808e826b 0x9bc0468081026a 0x2284236803703f2) (w 0x209c3a981271036 0x4c40f4037870a 0x6ec2d58413026b 0x53615286290d22))))) (q (q (q (q (w 0x72a047caa3011e 0x3343fb8b3d0346 0x2ad4158845d051e 0x208c412816f0fc2) (w 0x206c0a6808f1026 0x2a8c111832d0e2a 0x23e0938827006e 0x1b9c04884570165)) (q (w 0x19942798db71eaa 0x206c4d7808f0c6a 0xe143a98127054a 0x209c01b8aa306b2) (w 0x2043328172811f 0xbf43208a1b0952 0xdc551826f011e 0x1d4c09382a51036))) (q (q (w 0x378a040c385104e 0x1ec41c1408f8ae6 0x1d8a048c8a70f42 0x1d6434c40b38a7a) (w 0x17cc1f6867a829b 0x64431085d9096e 0x9163a78c8a82e7 0x16b2137c2a30ef5)) (q (w 0xcc771427b841e 0x79c21e827a8547 0x1ad435882b883cf 0x18845d283011dd6) (w 0x3f0c613427b8bb2 0x35ec41542b9837e 0x11ce26f8118870b 0x1764376844d13f9)))) (q (q (q (w 0xa40b981f703ea 0x127e33d8db682e7 0x18842ec8cdf182d 0x131e24384d68953) (w 0x305c26384a90139 0x12a62d886210bb2 0x6dc66184cb08e5 0x131e31085d90602)) (q (w 0xe9a265cc030995 0x3d9c3dc894f06ca 0x3434254852503ae 0x278c392828509af) (w 0x2e04013802d0be6 0x150c2a28c310732 0xa47bb800b0b62 0x17643108385098e))) (q (q (w 0x9454a84d689b7 0x12dc33987250056 0x3ddc45c84db183e 0x1be40dd844b0922) (w 0x30c42a184cb0c32 0x176460b85b10dda 0x131c1c283990c42 0x202435544d78052)) (q (w 0x2a540ebc4a903ae 0x12dc325802b004a 0xe6460b867f183e 0xe1426380291eee) (w 0x75a015c5d90c42 0x17cc4f1864b050a 0xac5c08027005a 0x12442968f7709e2)))))) (q (q (q (q (q (w 0x1be40dd82e30896 0x305c33f86ed0c32 0xa426383850732 0x18842ec854509ae) (w 0x50c2aa84928057 0x9745e3882c83af 0x2f1c41842858d56 0x149c0eb8285095e)) (q (w 0x1dec16e83990dfa 0x36dc325867108a2 0x28d448e81f50486 0x1bb401584171806) (w 0x18842ec8c170cfe 0x135c01484c7070a 0x205c4138951017e 0xa409a83848057))) (q (q (w 0xae40b802b0a66 0xac3a58d2703cd 0xae40b8029070a 0xa469389ed1ec1) (w 0xac3fd881883af 0xac40c41e7902e 0x40c0b9800e8057 0x53451a844b184e)) (q (w 0x30c43a786210bb2 0xae420f410385fe 0x6ec34a8241144a 0xbfc299853f0206) (w 0x202c52b88708207 0x23ca0b9c83b10fe 0x12e17f86210096 0x209c40d856f1bd5)))) (q (q (q (w 0x20ac28b85391ad2 0xa1617f8c310e9e 0x28446a88011779 0xed41d98425087e) (w 0x2c17781d903c2 0x1bac14284f517d2 0x127c4b181f7089a 0x2f54225844f092a)) (q (w 0x1bb437d8a81029a 0x305c02581030052 0x30c43a7882b0bb2 0x1e8a0ecc62105fe) (w 0x235c1f5860b07f2 0x1764129881f001e 0x1c5a142c6210052 0x8640c8844b0012))) (q (q (w 0x1bb460f84b712c6 0x150a15cc6210bb2 0x12c08185b1050a 0x30c43a785d9182e) (w 0x764150862105fe 0x1be424888b8850b 0x207414284cb0c32 0xbfc025810303b2)) (q (w 0x1bb460b81e70056 0xae40b86210bb2 0x223c025ca4910f5 0x1d6c01488150732) (w 0x27f20ecc2ff1862 0x3c22781f70e26 0xfc40df841f093e 0xae430a861307da))))) (q (q (q (q (w 0x1bb40ec853f0206 0x1fec01486210bb2 0x40e17f8c310e9e 0x223c08185330095) (w 0x1d6c01488150732 0x2082081c2ff1862 0xfbc22841d98a6e 0xa1601581d883cf)) (q (w 0x84c04e8a4902e5 0x27601980270be6 0xf2c1f9891f093e 0xae42258483091e) (w 0x205429e85411b96 0x18540df86130052 0x5ce2ec86ed0c42 0x127c68681f70e25))) (q (q (w 0xae4225844f0a0e 0x18842ec853f13d6 0x1d8c44582db0096 0x40c2ee85fb02e6) (w 0x6fc3098029102a 0x176437686210c2a 0x127c04e81e082e7 0x1be42258487092a)) (q (w 0x205431085d90dda 0xa415c891f0796 0x127a04ec5410a7a 0x28d40fa8db708d6) (w 0x17642a082b9013a 0x5cc41080290c42 0x205c01582851056 0x205c0148285026a)))) (q (q (q (w 0x10f41db81d6813b 0x17643a586650b5a 0x2f920b9c0290c42 0x285c43141d78e06) (w 0x15620fbc81510c2 0x75c40a42138e22 0x192c410853703ee 0x20ac0818029183e)) (q (w 0x3d620ebccd102e6 0x15a0fbc5f30546 0x14dc2e285cd0d66 0xb7c10942858eae) (w 0xd7c248861908a2 0x1bb42e880570916 0x2401486210bb2 0x91c4cf881880af))) (q (q (w 0x1c440f3868f0d8a 0x79e01488150c42 0xb7c2278dcb1449 0x79c686832b09ea) (w 0x5cc02b814506be 0x24005829f1442 0x2f4142866707e6 0x1d5c0fb866903f6)) (q (w 0x18842a08ba50052 0x15e37685d90a6e 0x165c38885511a19 0x199c0fd829f00ae) (w 0x15043ab81f70cd2 0x17643108ba50052 0x33440eb804b02e6 0x20ac0818029102a))))))) (q (q (q (q (q (q (w 0xac40b809d02e6 0x23cc129852a8057 0xc046ce827b098e 0x176431088170056) (w 0x18546718ef08057 0xc0431786ed0ff2 0x32541ed4057836e 0x6dc0c0820d1446)) (q (w 0x22c204ec6e7088e 0x3b4c1448a2707ee 0x112c0db8cf3013a 0x1b9c54084470d32) (w 0x155c3f38194813b 0x12c40089aa817b 0x5fc58d88151056 0x3bc05780bd1446))) (q (q (w 0x7ac4968077001e 0x2a0404e8d8303ca 0x1504376853f036e 0x111c29c81191a2a) (w 0xc0431780570dce 0x83411980bc8097 0x3c2c081eb015e 0x246c20a843b0202)) (q (w 0x15c37384470096 0x34542a085390232 0x12e0db83010c5e 0x1b9c3fc852908e5) (w 0xc0437682ed05d6 0x36f202bc62f036e 0x24a451187630cf2 0x248c5158d8319e6)))) (q (q (q (w 0x6dc37685330a6e 0x1244227844b1a2a 0x1b9c64f86df123a 0x15c1208a350ff2) (w 0xc04317802b0096 0x2f609a8762813b 0xb0c287820d1e71 0x150c3b180bd1f22)) (q (w 0x40e00188628203 0x24a4080853d017d 0x27437681b719e6 0x28d43fc86df0dce) (w 0x15c120891d0896 0xac0258d150602 0xd9427d409d8c5e 0x1d34415824700ae))) (q (q (w 0x2054317804b1a2a 0x85c1da809e8203 0xc7447a41199446 0x2bc08c81fb032a) (w 0x11c03c800f01de 0x2746c181e503d6 0x12545ea8d15036e 0x1fe43738c9f123a)) (q (w 0x12c02b8241146a 0x1e6180862f0056 0x345467981010179 0x27637681b70c5e) (w 0x218c43080130165 0x329c04ec09d0206 0x345467980ff015e 0x24a437681b70c5e))))) (q (q (q (q (w 0x272059c04b00ae 0x3b4c76d802313ba 0x33cc05980ef1c72 0x1542948d15036e) (w 0x18bc180804b00ae 0x173c0b240238dda 0x3bc08c855717e2 0x360c0f28463001e)) (q (w 0x34540db83010046 0x123c241844b00ae 0x12c3178529083e 0x246c6b588bb00aa) (w 0xac18081b700f2 0x1dd2011c8170c5e 0x2062025cdf109c6 0x14dc05f405785fe))) (q (q (w 0xe2453040798a7a 0x2ce009882a813b 0x208c02b881f1882 0xbec40a88270056) (w 0x2f60118813102e 0x206a07fc5331039 0x14cc40e83d30a72 0xbec40a80bd0152)) (q (w 0x204c02b802b1046 0x14b2054c023102e 0x206a05ec4170b4e 0x8c40941018b52) (w 0x4663a78fa68207 0x14e40b2cc051035 0x46440c814f104e 0x2a429c881b095e)))) (q (q (q (w 0x20aa08cc817104e 0x208c40d811901d2 0x209c01585391ad2 0x1f1c40d41198a2e) (w 0x208c326856f0a72 0x20741e989d4829f 0x261453b80c11272 0x204440d80f915e6)) (q (w 0x14e414c86ed1046 0x6061e9862c82e7 0x35a440a8ec50201 0x4640b988230a72) (w 0x145c05488170056 0x2744e641018206 0x4a2081c29913b2 0x4661e980cd1326))) (q (q (w 0x15cc2b184810f99 0x1c0c50685b50f52 0x2af41a48337095e 0x207440f801f1056) (w 0x209c080881b0232 0xac411802b0046 0x5bc516881c8253 0x208c29f82a50166)) (q (w 0x2ce01588270252 0x204c0598101103d 0x14fc0b240b38046 0x2c5404c88008253) (w 0x83453b8047009a 0x2edc4f0800f112a 0x2745c389cd01a2 0x1360a282990206)))))) (q (q (q (q (q (w 0x4a402681551031 0x4040598815017e 0x205c011802b0152 0x8e03c8821104e) (w 0x2082026ca491055 0x1c9c40b409980f2 0x2a676285a8813b 0x27440980b39046)) (q (w 0x189c40b8a0f102a 0x14cc40e802b0046 0x283c09a41019036 0x20ac40b80230c4e) (w 0x1f5a080c4410202 0x205402b8577067e 0x208c0808627141e 0x26404e88130056))) (q (q (w 0xae0118817182a 0x2764f783fb06c1 0x40634784170b55 0xac081c7591031) (w 0x1d2c41541298046 0x8e011802b026b 0x4a40118d7b0131 0x1bb431385ea8047)) (q (w 0x4a6005826e8057 0x1a645e2844b1ef1 0x25d20b2c5d9146a 0x19344e54173895e) (w 0x6de1b18826832b 0x206c58d87591056 0x14f441088ab0a7e 0x14fc01d881a83af)))) (q (q (q (w 0x75c40c853d1042 0x32741c241e7903a 0x75c40c81e7104e 0x14f4410862f0dda) (w 0x8fc01141d7903a 0x71c37d88e103cf 0x20ac0098d5c83ef 0xc1c40e86fb03ee)) (q (w 0x75e0eb881d19a2 0x75a0fbc1671a95 0x79c410420d8722 0x274a0f3c20d0a6e) (w 0x20ac650882702aa 0x14e440d830703ce 0x15c410685371042 0x8340eb85371042))) (q (q (w 0xa347628c7083cf 0x8c0f3881503ae 0x20ac0a781d683cf 0x206429b88211636) (w 0x53e413820d03ce 0x90c231815b0281 0x204429485270c22 0x1be40a68caf123a)) (q (w 0x162c0f0844b1152 0x17644668b43185e 0x18bc01186ed029e 0x71c37d88e109ee) (w 0x20ac0eb85371042 0x14e40f388191636 0x5145de414d841a 0x7861968cc4829f))))) (q (q (q (q (w 0x208c1e9814f0792 0x5343ac82810fe2 0x20ac41085391036 0x1bb440c8b1b0a6e) (w 0x79c470820d03ae 0x1ca20a6c1c70df6 0x19340ca892709f2 0x2a60548814829f)) (q (w 0x65616a886b05b1 0x75e19f828d1ca1 0x4a67bb812908a1 0x30ba0f3cacb1029) (w 0x4a106c09912ae 0x4e376874f1916 0x1884009820d1055 0x252c41540139032))) (q (q (w 0x8c1468425003e 0x4c411881502de 0x83640e814d1026 0x20ac106802b036d) (w 0x53440e8013003e 0xc04c84251032 0x209c0748d688027 0x356a015c0130132)) (q (w 0xc1459640e98026 0x53440980a90e9e 0x207440c882b0bba 0x204a054c02b01d2) (w 0xd5c72c41198232 0x157c08c8815060a 0x20ac074881d0152 0xae40c814d0056)))) (q (q (q (w 0xb34376869502c9 0x3cd2054c6210046 0x1644056877b1126 0x2c0048671178a) (w 0x140c1e58e99183e 0x14cc6458d691d8a 0x8c16686ed0e9e 0x207c40c814d0b62)) (q (w 0x208c31085d90026 0x2b62af80990056 0x16c437d8d5d0b25 0x4c05680e98132) (w 0x1d7c4368a34815b 0x466413867f0bb2 0x2a433881f90251 0x4643a7839d02ca))) (q (q (w 0x206401182cd0dda 0x534257881f084a 0x26461786210bb2 0x209c0158823015a) (w 0x370462140a98026 0x192c0a08c1f0776 0x204448e82430286 0x28d429485270d4e)) (q (w 0x1d7c4548417083a 0xc146458c471056 0x19fc0568d5b0152 0xac4118621185e) (w 0xb343768827095e 0x20640a680990046 0xae009881f084a 0x20540a685ad0099))))))))) (q (q (q (q (q (q (q (q (w 0x14cc40e86ed0bd6 0xac31388190eb2 0x204c0598013103e 0x53437685eb102a) (w 0x189c40c8533103a 0x2a6009881f0056 0x2b6054801301d1 0x2a4056820f0165)) (q (w 0x17ac40a8533103a 0x4c40f802b0c4e 0x53440986ed084a 0x262009c96b1032) (w 0xae0118013047e 0x8a054c36f03ad 0x206a056c01306de 0x78456540b3900a))) (q (q (w 0x14142c840e98ade 0x14a40a141198aa2 0x1be405f85a50aaa 0x1a54121850d08a2) (w 0xacc1c981fb096e 0x1bb408c8d0d0536 0x2f1c4088cdb0b62 0xb3418585d91f06)) (q (w 0xac4158c310732 0x8c0a680130c42 0x46604c8c2f0cfe 0x289440284371035) (w 0x1cec15d8b45096e 0x204c7c188270232 0x18842ec802b1056 0xc2c04c8c2f0cfe)))) (q (q (q (w 0x53401182cd1862 0x3c5208cc0130732 0x30bc08c870d0e1e 0x30c41858cdb0132) (w 0xe640a68023059a 0x1884015882b0026 0xaec68f41198bb2 0x4643388961183e)) (q (w 0x8c1668c310616 0x20ac0098399029a 0x46631085d90056 0xfe40e8805b00b1) (w 0x1be410f81670486 0x256c4b080350d32 0xe642d886ed0896 0x26461786210bb2))) (q (q (w 0x4643a5882704ba 0x204c009802b1056 0xadc39e4035829a 0x1c342c384eb187a) (w 0x2fc29c83f280b3 0x4a41f380b28253 0x53440980130066 0x4a604c8c2f0cfe)) (q (w 0x206c29c8945017d 0x18842ec8129100a 0x20ac08c874b104e 0x53400988130056) (w 0xd404c8c2f0cfe 0x2fc275879e8253 0x201440d85391f12 0x1bb422786990df2))))) (q (q (q (q (w 0x1d2c41386210bb2 0x19fc0a680131026 0x1cbc25b8099185e 0x4a460f86730232) (w 0x2ca0a1c02b1056 0x3cd45e280490886 0x114434a848d090e 0x209c01a81290286)) (q (w 0x30bc33f81190e96 0x208c41585d90c42 0x26416686ed1026 0x4c011802b029a) (w 0x33c13a8764806b 0x16a455a81d1018e 0x4a059c28d02de 0x207440d809902e6))) (q (q (w 0x174c65888d2818f 0x2644bf85e30abe 0x206c01a881d07a6 0x209c3a58627102a) (w 0x466015882b018e 0x9c439b846509b1 0x1af435f81010dbe 0x16c43488f55182e)) (q (w 0x305a094c74b0c4e 0x1ce436f8701157e 0x464325812912be 0x209c31380ad0e96) (w 0x26405f8815018e 0x2ca04cc02b1056 0xc2c650882704ba 0xb3440e8099054a)))) (q (q (q (w 0x20ac01180130732 0x534409881b0056 0x7c6ad4013806a 0x53401a85dd0026) (w 0x14fc009c02b1056 0xaa2009c01312a2 0xa5c38e4023867e 0xc1c40a402b8692)) (q (w 0x2b441e5826c806b 0xe6437d88e08133 0x2ce1828814815b 0x1f42063c6811615) (w 0x333c3b78d730cb2 0x1b2c38280c30192 0x1c8c38f893d0e42 0x1c7a08cc28d0696))) (q (q (w 0x4661a58119140e 0x232a094cac31029 0xf0a05ac56f016a 0x20520a1c3c718de) (w 0x32dc483414d91d2 0x1a7c2da4165914e 0x1a1c59586ac82e7 0x2845f0807a836f)) (q (w 0x75e4228e2c80f7 0x7863328fbb1d25 0xaa0fcc29d1029 0x2ca4356420d8da6) (w 0x1d4c26442138d0e 0x39e0738838843f 0x3302119c207147d 0x210c1d48be503fe)))))) (q (q (q (q (q (w 0x129c21942418676 0x2ac28f424388b6 0x1dbc115894d07c2 0x38ac5fa84290856) (w 0x2ca455782130236 0x18424087030d0e 0x15fc2e3425380ca 0x12041298da9131e)) (q (w 0x3aac32687ce84a7 0x1ecc05583830daa 0x7cc3ba81590b66 0x10a443a87a90f4a) (w 0x229c40683b10a3a 0x1c0c12984e50a36 0x20520f9c06500c2 0x5fc40a418b8316))) (q (q (w 0x94e161881482ff 0x2052137c2c71029 0xb1440a427185e6 0x9ee1aa881484eb) (w 0x2052142c2c91029 0x34440a42898596 0x34e069881481a3 0x205214bc2bf1029)) (q (w 0x61440a429d8606 0xa8e17c8814830b 0x205214cc2991029 0xd4c40a429b8536) (w 0x61e0c388148567 0x20520c6c18d1029 0xa94188418f831e 0xae6152830c856f)))) (q (q (q (w 0x20520c8c2a50321 0x26fc40a42bb86b6 0xb0e52e8814857f 0x2052162c95f1029) (w 0x8e440a42c7930a 0xb2653888148473 0x2052165c9171029 0x2e2c40a42dd962e)) (q (w 0xb8e5ad881485bf 0x2052179caf91029 0x2d9440a42f995e6 0xc0e622881485f7) (w 0x3172182c90f1029 0x32a440a4307854a 0xc3645288148617 0x205206bc2a501ad))) (q (q (w 0x377c40a42a594d6 0xc766f988148623 0x20521a9ca831029 0x2a1440a43559d46) (w 0xd6e42e881486af 0x20521afcd8f1029 0x336c40a43638f86 0xe4e7958814870b)) (q (w 0x20521cec41b1029 0x9e440a43b38a26 0xed6469881484f3 0x2052174c2e91029) (w 0x242440a43b790a2 0x48609088148777 0x2052088c1111029 0x4dc40a43c99272))))) (q (q (q (q (w 0x92e1258814826f 0x2052014c0291029 0x8c440a43db8bda 0xfae3ef88148463) (w 0x20521f7c7c91029 0x17ac40a43f79216 0x105623c881487f7 0x205220dc7451029)) (q (w 0x16440a40e981d2 0x916122881480b3 0x10ae1ee892b1a25 0x27c10b81f90509) (w 0x35441d783870646 0x3bba10bc3d10112 0x1b24457812f16de 0x1d2434386850e8e))) (q (q (w 0x1a7c7348430886f 0xdd41bd87a88863 0x1c3ba878701da 0x15dc08c85b4800f) (w 0x9847c087748233 0x19546ed8e9e86eb 0x232c415437b8c9a 0x10fe3c682d2887b)) (q (w 0x24fa223ccb711d9 0x5a41a481cb0406 0x1b8c6da8284889b 0x29b4236861d08d2) (w 0x118e46787531202 0x205a232c52f10a9 0x20ac41084698042 0x11ce1b8837d1032)))) (q (q (q (w 0x1a11ec23d16e1 0x138c16b82d31146 0x68421f44798da6 0x67c07182d6887f) (w 0x12360b48e3c8917 0xf9433386350be1 0x140c22e880687cb 0xcf4431445d89fe)) (q (w 0x124e22f865e891f 0x369a24fca491ad1 0x61c2fc44a984ba 0x66c52244b78c76) (w 0x25ba0a1c7530286 0x3b2117c22d045e 0x250c16c8041052a 0x26e43c281a1087e))) (q (q (w 0x124a020c36f0f4a 0x7c43fa8e1702de 0xba60af82e88927 0x131e1a5857713f1) (w 0x16ea02fc56500bd 0x131a25ac4b502a6 0x156c21144c78182 0x12f447744c98896)) (q (w 0x13b42288307001e 0x3e92183c63507ce 0x12f624c85b909a6 0x132e75f80c1136d) (w 0x9b61f3833f04da 0x1142265c4cb0561 0x13ac22844d38b0e 0x14ec25e882089af))))))) (q (q (q (q (q (q (w 0x132e19f84ca897b 0x110c024804705e9 0xfd602a83f489b3 0x136e334818d0bf1) (w 0x208226fc7031095 0x20ac33b84f38a76 0x103c24744f58cca 0x44415440f9112)) (q (w 0x21bc0b2440f881e 0x207c41284e51bee 0x1c0c2e088a90daa 0x12dc14682a9081e) (w 0x3a4c27984bd0a62 0x17e40b385f10ba6 0x59631a83e709ea 0x1812207c6091055))) (q (q (w 0x221c0d081cd1dd2 0x44207448f907a 0x174c0b38165091e 0x13d42f88e930bf2) (w 0x12f4298863507ce 0x13ac183416589e6 0x103e4ff85f8860f 0xf9c265833f02ce)) (q (w 0x20ac282855f0c6a 0x123e298881f0022 0xa042db81451361 0x20ac247881911ba) (w 0x13cc298881f0022 0x123e0e3855f02ca 0xf9c3ee89890bf1 0x165225bc55f0c6a)))) (q (q (q (w 0xb9c4e044cb8a76 0x36c437a8c3d05b6 0x108c2a9881f0bb2 0x132428284cb08a2) (w 0x18d41f380250886 0x6440048531097a 0x1a6a16dc48f096e 0x42c6b882e78b2a)) (q (w 0x14ec31a82db03ea 0x14c442f84b7097a 0x205a085c165102e 0x8dc173416582ca) (w 0x263c32586c70d7a 0x8de3b0882b0abe 0x180c0e5867f112d 0x309476980b9032e))) (q (q (w 0x1b642e988b31066 0x17c40b3818f107a 0x1f74008839f0cea 0x49c18582370cca) (w 0x13dc21281650052 0x14ec29f85310d3a 0x136c28784f3097a 0x2e61f386350216)) (q (w 0x20aa085c3f509b1 0x2e3415641279356 0xb6e40f83f9046f 0xbac7698801024d) (w 0x110c13481db03aa 0x30425e80af05b6 0x13cc33281670a62 0xf9c2f886690322))))) (q (q (q (q (w 0x18d40b28945005e 0x18d44a2802f001e 0x9b44cb8862815f 0x110c1fc82371112) (w 0x64405781b500de 0x59c01786650cd2 0x18d41f389450be2 0x14240608165097a)) (q (w 0xe840c840af8a62 0x19fc1b280db1ae2 0xbdc3a187471186 0x12f431a82ad0d9a) (w 0x59c05780c102ca 0x131c415402f805e 0x13cc1f3802f0fba 0x2be1b288a6805f))) (q (q (w 0x11240478df50f55 0x24fc2b185730692 0x221c41e8e17131e 0x110c1fc851b1112) (w 0x199423a8c55004a 0x135c18381890c96 0x17c41f286db09ba 0xbc3728ced128a)) (q (w 0x12f4298863507ce 0x13ba017c0b909e6 0x36402284970cfe 0x10441b28ed30886) (w 0x135c332800f0216 0xf941c986db09da 0x14ec3728ced0be2 0x18d426d80b9097a)))) (q (q (q (w 0x594017829907ce 0x19dc2f8408f8a62 0x42c1e440b98db2 0x18d425e80af0172) (w 0x13cc047829907ce 0x11dc4158165005e 0x1ccc7ab82c4805f 0xbc27b8fa0811f)) (q (w 0x4844be82ea805f 0x36651582de8173 0x272085c1d70749 0xeb4490409d8e06) (w 0x1a5c3f48b9f0ee6 0x35d2093c7190cbe 0xcbc4bb40438086 0x1aa410483a282cb))) (q (q (w 0x135441a41d584b2 0xc54104812683af 0x176c2b7898f10de 0xb92093c703114e) (w 0x2374175423783fe 0x390212cc399059a 0x84e34082131a86 0x33462d86d31099)) (q (w 0x2ca41128e4084d3 0x13c4079852c844b 0xfc462426d8dee 0x38b4649403f92de) (w 0xb7e4ce8cca85b7 0x10aa173c9bd0509 0x2ffc39e40cf819e 0x10b217bc7010d92)))))) (q (q (q (q (q (w 0x2cda183ce690d3e 0x369421f8463084e 0x199474988250342 0x206c1bf83d31046) (w 0xc2e27b83cb102e 0x16342c28f110f75 0x37447f43158abe 0x23ec462803f066a)) (q (w 0xc121cfc37f016e 0x122a1d0c7551316 0x157c18a84ff0da6 0x206c1bf839f0742) (w 0x844098535102e 0x119c028852c873f 0x174436b86e10e1a 0x13fc2af83050e7e))) (q (q (w 0xb6416980db0da6 0x233c01088170eaa 0x34f41bb8e9a80a3 0x67c03080511f02) (w 0xe821d6c021102e 0x1ffc1d683151d1e 0x1bec3aa882704be 0x23218ac8cf1046)) (q (w 0x118c5d9818d070e 0x1d5427b88cf062a 0x208c29a881b0b42 0x2dc78587fe811b) (w 0xae40a1882704be 0xf4c1ea8823011a 0x204474e85351036 0x1d542d88813102e)))) (q (q (q (w 0x2361cf86fb0042 0x20a418ac0110175 0x2b74087439f8a7a 0xf0c1e3835106b2) (w 0xdfc4088e9d0286 0x234280414386ca 0x14b2046c4dd1892 0xe8641286f3082e)) (q (w 0x231406d808d1b4a 0x113c3aa85b10286 0xe7c05f859f103a 0xb3437d82b91026) (w 0x228c6248802811b 0xa342ea80cf090a 0x15a42bd8904819f 0x1e3c0bd80010f76))) (q (q (w 0x23ec19a83470ee6 0x33c0a1cc49016e 0x71c23a828d0f2a 0x206c1cf881d011a) (w 0x11cc0a140cf930e 0x189430c819705a6 0x1c542d888230bb2 0x50e0e38475051a)) (q (w 0xf4c62486b9016d 0x1bcc20b814302f7 0x1d5404680cf104a 0x2fc40e89871036) (w 0x2072046c31f073e 0xcb449e80cf9892 0x1d542c6866b0e7e 0x5ee0bd88228287))))) (q (q (q (q (w 0x11442c2870d17f6 0x2344c387551036 0xc7c18a8143103a 0x1cfc338817a8287) (w 0x3ac40d87550b1a 0x5ee4c3839f103a 0x11442c2870d0e75 0x1d5440e80eb02f6)) (q (w 0x1cfa046c39f011a 0x208a075c58d1726 0x10cc12f817b87a6 0x206c41387ff153e) (w 0xf4c2f4431592ca 0x94c0b3881b1046 0x1cfc1ce86e30c96 0xd8c14e85c9060a))) (q (q (w 0x25c04688cf0eaa 0x19fc24b431f930e 0x2fc404581fa86c7 0x884125408b8896) (w 0x1c3c56e808b031a 0x88646787390dbe 0x3402381131aa1 0x208a023c0a100f6)) (q (w 0x6841d0407b9366 0x137416a82d301b6 0x206c050c07b0da6 0x16f42af881306ca) (w 0x44e4c38097063e 0x1ea21cec17b0a05 0x5ac291437586ea 0xdf41bb83751046)))) (q (q (q (w 0x284271839d1b8a 0xf14123881b00f6 0x23446787550226 0x25c18f8813130e) (w 0x1ee2de85c90abe 0x14a43258ad5092d 0x43c04482170442 0xf144088879104e)) (q (w 0x16144c3836506fe 0x1ec18f85c50b7a 0x13dc2e480c10596 0x2343aa88cf012e) (w 0x14a41b188be8143 0x43c044821701b6 0x4147a9410f875e 0x38c3b7811b09c2))) (q (q (w 0x43c40881138fca 0x16142af8879104e 0x204c23a85c50b7a 0x1ec0f881fd063e) (w 0x25c2e480c10596 0x43e0468755119e 0x19945d983970d85 0x20440898217904e)) (q (w 0x28408783c5070e 0x157c18f8813059a 0x1ec23a85c50b92 0x1d5404688cf012e) (w 0x3e02050c1f103fa 0x2843dd810f833e 0x204c04b84750abe 0x67c02840a1863e)))))))) (q (q (q (q (q (q (w 0x17242af808d0f76 0xc7c40980970b7a 0xf141c3821680a3 0x204c166824704aa) (w 0x1ec2e285c9063e 0x7f43aa808d119e 0x1406287ba8227 0x19cc56e808a800b)) (q (w 0x259413082210626 0x1d9a045c1d10396 0x22c0be878f021e 0x172427b87550142) (w 0x1403d85dd0b8a 0x157c23a831f1026 0x22e04b8987011a 0x20c02d80a312c9))) (q (q (w 0x4440b3818f039a 0x20e169828b050a 0x1bcc3e981d30da9 0x20943bc870b082e) (w 0x6840cf826110d6 0x36c2ee80c10106 0xf141b28051032a 0x163404582470226)) (q (w 0x1ec2e285bd0b92 0x204c0028755119e 0x2342af8475063e 0x1eea002c097130e) (w 0x157c00280010196 0x261c40d809708ea 0x162c6858508a2 0x1cfc182870d1f19)))) (q (q (q (w 0x2042028c8cf0eaa 0x1ee2d0874706fe 0x3ac041c1610629 0x14dc028845100f6) (w 0x1c3438088cf130e 0x1d540468005060a 0x14618f8813012e 0x3f432284170b85)) (q (w 0x2c004815f0d8a 0x102c2608bbf0d26 0x112c3aa86790326 0x20a005c2190b3e) (w 0x204c29b8097130e 0x130c18a407b863e 0x199403dc07b0ba2 0x30417d82790016))) (q (q (w 0x1cfc29b8987059a 0x1c3c37086d7119e 0x1d540468005060a 0x167c18f8813012e) (w 0x14dc03d400b80a2 0x25c3aa8005130e 0x1442cf831f1026 0x208c185892480f7)) (q (w 0x3264205815f1022 0x1442cf800b00f6 0xc7c4098987059a 0x1439f864b012e) (w 0x206c04688cf0eaa 0x25c27b80bf130e 0x79c35b82c2800b 0x4405f400b87a6))))) (q (q (q (q (w 0xdf4711896e80a3 0xa4398882280f7 0x206a041cce7104a 0xda4410853b013a) (w 0x24fc45385770afe 0x20742fd83451196 0xa44118e610006 0x17f2045c8190e06)) (q (w 0x1c0c40c808b068a 0x10f42bb84f28117 0x2364158819068a 0x16fa04bc2031eb9) (w 0x11fa050c7d10976 0x38b2075c69f0d12 0x25c05083a31cc2 0x3ac3e6810b02a2))) (q (q (w 0x232c49f8dfb0aee 0x206c1ff836b068a 0x1c0c40c84f7011a 0xf7c415808b104a) (w 0x145c028882b0106 0x20e66582da80a3 0x2c0c252849b0891 0x350440d408b8f56)) (q (w 0x1cf441386e119da 0x206a046caa308e2 0x3f640f80978a62 0x232085c0111a82) (w 0x8441081491b86 0x208466a881c811b 0x2341c588110042 0x19cc1c588110712)))) (q (q (q (w 0x143c39f408d9bfe 0x209a087c0d70ce6 0x1d4c41481118216 0x23406b810f0e9e) (w 0xe2c4088dff0242 0x8441083891546 0x10dc0b382e2811b 0x35e4978921025e)) (q (w 0x20a44138111103a 0x20841b2874f0ea6 0x208c1c588110042 0x35c413410f811a) (w 0x25ec46e40d79046 0x5144d186c9132a 0x157c1e985b70e8e 0x35c34e821f006e))) (q (q (w 0x844108399059a 0x2a01bc823103a 0x346c40983d3197e 0x2c48a88268017) (w 0xbfc29c88251036 0x1bdc01b88290026 0x2e411881d017e 0x35a400f8c051e0d)) (q (w 0x109427b80211042 0x4446e1821e803f 0x84410801f1052 0x20840858080803f) (w 0x268c00f88d50042 0x7e27b80211042 0x1c043648cd30e71 0x25f446e816f0e8e)))))) (q (q (w 0x208c1cc82cd003e 0x2a8c046810f0016 0x20446ff838906ca 0x14bc410400b8716) (w 0x2c057882a803f 0xde60088208017 0x3bca046c35f1025 0x35e41387ff1532)) (q (w 0xdbc74086cb1d21 0x2b740ad83c68217 0x140108854821f 0x44e0f688128223) (w 0x1fb206cc12101b1 0x61c409412f9a72 0x2d40b98806830f 0x2e7))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,712789),(2,139103321989175),(3,212944729368084356829397696516),(5,12953575607),(6,109962438271113),(8,139102516093015),(9,2040039),(11,11953868503918762827785),(15,14430150752),(16,139103321989303),(17,562985691106394148),(20,127008962437172),(21,563017027187785773),(23,132506520821961),(24,71335183677961896652873934),(26,136901614182452),(27,15033409589),(29,62128917127233),(31,34088551882759),(32,152464945163502311546685179008287045394462),(33,21460573363691889757585447),(35,2509136041802203018347078125176060371537109134),(37,122407465861130195111559172),(38,16912130101),(40,864791741889962036),(41,67102393503549038198374535),(43,136901614297152),(44,5132058767558347808823805551616052),(47,3579087227949844643884),(49,139104865656919),(53,15101239416),(60,2040033),(61,67073900716079),(62,563005483926495249),(63,10847149433936490709032),(64,9334921796638550655048),(65,1819507580134080556),(69,3578997144961375633440),(70,1031427681042202664),(71,5132046388157991812474359244103732),(72,37781293307437064820981790),(73,486444291267928137),(74,508960089106030613),(75,14430150728),(76,574473393843658245207314833428),(78,170159794863445433416895061316957062414380),(80,18611220419660878860834362446597111824),(84,562985691240636457),(86,136902151184424),(87,1564797),(89,136902151184436),(90,68725986992159),(91,46733271162933),(92,8449478081103512387636),(93,15101239382),(94,74357461270451130555687062),(95,1753300),(99,62129319632927),(103,14227513365),(104,117107988783156),(105,117107988668468),(106,68723839148049),(107,1080943082788888617),(108,8449577165794013380660),(111,616549756904131678184795725897),(115,3800421122591674408991),(116,55615199843208263807565876),(117,563006584109260870),(126,14294892616),(127,16711868500),(128,8892375605649576943782),(129,141303956250688),(131,8080642276071874658451),(132,76473450488745095125958811),(133,495442692818870327),(134,16980386006),(135,77378373754334915199230097),(136,1139534415145738326),(137,8560118009300698333224),(139,562999986905128993),(140,4612122915423690072104),(141,119687825511375798970826793),(143,8388878357),(144,1031430430359216180),(147,4612190476567745044553),(148,846777896961876020),(150,77380587633869974691758132),(151,20771662165439751099645084773223088172),(152,51130982113313),(153,441397847418920998),(154,141303956250748),(155,8449568153646620778548),(159,53332152950825),(161,9335137992515239993397),(165,292768063391260689),(166,101709120962600),(167,37783101282028116576337973),(172,1787976885721096196),(178,35738087759892),(185,2535541388632547240735489061740588),(187,454903698095767557),(188,10773132750418941878293),(189,125350030417989),(191,95119098552372),(192,454910296508080181),(194,92919806599220),(195,125905154768936),(197,95118829854772),(198,125905692565556),(199,125905155432500),(200,774711505958502453),(202,2287643987311497232388),(205,1139516821416157343),(211,495452588758982663),(212,1085494519158989007),(219,7583957039),(222,8523364137141049639047),(226,1035927981531652233),(234,508967235394977837),(235,77380144799411771899371665),(236,16711868512),(238,414377898989232148),(239,6107619350),(240,76473450461726245939486926),(243,56826302378620841930293300),(249,37783101218971123716530185),(251,408554368845263309126966394926),(252,12013690932),(261,53330676457503),(262,563017029201076269),(263,76473450461726246140805320),(265,62129319837743),(271,1139543211641413805),(274,60480052142127),(275,216195324652363781),(277,56629546967087),(279,61026586763311),(280,4888650045273899197649841059971124),(281,508963385963290661),(282,495452588222111785),(283,270246217769164845),(284,9076626847213594787892),(286,8855477612803018834121),(287,68725986828343),(288,562985691106353184),(289,4612235519709502054408),(290,9335174032859749425204),(293,9335083949869669654580),(295,508960088569323561),(297,846777896962129972),(299,217709812457504),(300,7121298996997542559784),(303,74962256284648831390654481),(304,17531453724441157293981700),(305,279807697290302658488111005712),(306,33852284393686771224117264),(308,77380587593330974196768821),(310,999917328065290387),(311,828760198978109492),(312,9076653869361651695668),(314,846777896961998900),(317,106115557072948),(318,132503634845841),(322,846774597487591476),(323,391853303446970375),(324,846777896022474804),(331,101715899752500),(332,12282388532),(333,12550823988),(334,106115288604724),(337,101717107875892),(338,6936804524215376068660),(345,139100906020916),(346,37782363308677425270931460),(347,1116998273120665653),(348,1116994424628641845),(349,139100905906228),(350,495452590638030895),(351,846777897297674292),(352,70126147083293487807922309),(354,139100905914420),(355,74356022284786945529905204),(356,1022420481855488052),(365,1819507580134195244),(366,9076667383459068690484),(367,1819489987679674417),(368,88859811125191751070040070),(369,1139516820879081524),(370,32989040255012),(371,56826081301418733940015156),(372,8892344059559383654452),(373,855785096552431766),(377,869298094457782324),(379,9335043396577402855492),(380,968380035038961716),(381,77380587498735596114968628),(385,544758000333941088812128059444),(386,9445872513898734166068),(387,68724778934340),(390,828762947757178932),(392,1112492474402897972),(395,139096341798996),(396,1035923583082487951),(397,32989308706842),(398,55615199843208263807606836),(401,119859586490514),(402,37783027504060120504393772),(403,1108009767241474203),(404,563017031214342189),(423,563017027993190445),(425,76473819184913245789143092),(426,106115287662644),(427,8523251547150365147188),(429,58035486826498557083811892),(430,8523355139278918459429),(432,2535571097681963826411982419247148),(435,34155475169369098644021280),(437,68724644716614),(438,35737819283487),(442,1480759518735630159382039777918980),(445,309519165997400627436425879556),(450,9335097462319832473652),(451,106115691282591),(456,1753173),(457,8560320698774203703348),(458,292763115857379348),(461,562979093835259945),(472,1024047),(473,4787215711312250152694669764755508),(474,9445872508950931685428),(475,8855504620655411175476),(476,62129319690278),(477,959370087072161844),(484,117107988676660),(488,8301967182756440096913),(493,74356059173768746019110964),(495,1736791),(496,302088200883787143912926838834),(500,15101255764),(501,7932928714642998607924),(503,6788964824609578360884),(507,77380587593311189632024628),(509,9187586566722411831348),(512,7382360095),(515,62129319714871),(518,98531217821736868141146180),(519,70126147029229946415054908),(522,9335137974922450968628),(524,74357129229057803783684231),(525,1085494519158644788),(528,77380144848943670346965168),(536,68724778934280),(538,35738288988177),(540,328785315336847367),(543,463909248687333417),(544,2040009),(547,37782990552020230328475692),(548,224306412503116),(550,562979093499682854),(554,53332018651189),(555,7932955736241568268447),(557,68727664648261),(558,2211010453760302005698900166688788),(560,5838921747),(561,76473450452709699157786676),(562,1013427026361237558),(564,139103321989174),(566,9335137994714801250492),(567,9335178530960543686844),(568,1139543211641413806),(569,68176163889199),(572,2089330851418863430236513585381380),(573,549492486155345988),(574,633901773564567414845756317716),(576,62128246087753),(580,7637744768020833730696),(581,247725470047789063),(582,490921499461754888),(585,110016861775403971802210345),(589,53331616145440),(591,136897586970677),(592,15053106167432971141196),(594,53331481927712),(596,4169428084751191253033),(597,7584096333),(601,37480722248663321169739820),(602,62128917282833),(604,1783487578738401321),(607,10603913271),(614,77380587593332631518183569),(615,563003284097769503),(616,1044962120431878206),(617,1139532216055480524),(619,117112150016204),(623,15905824833),(645,540494084604354644),(657,454914145604149284),(674,8560329705974398378119),(677,1121458436535148628),(678,68726725025851),(685,1085494519158907081),(686,30240126918697),(688,53332421550112),(694,13429788191944442880044),(698,35737148137504),(716,30225949719762040749342724),(717,1139533865389334624),(725,1071984270166769830),(727,463926289976598566),(729,1787976884513071108),(736,68723168157741),(739,37783101232484672585809966),(741,1139543212379906212),(747,391843407506776071),(749,563017030140862524),(755,463924642991120452),(759,247725470450524196),(766,67074571862063),(771,463909248888594464),(772,8389402711),(774,1040457422434017446),(775,127005875298344),(779,563003285440143392),(781,454893802491289620),(790,46733808115765),(798,626472924624450497246515601592),(801,14647178705423942434820),(803,50583239294995),(811,6510157841),(817,309513120482948917892873568300),(830,633901471333153050184327233708),(833,508963389318815791),(838,7382458423),(843,53332488609865),(848,2231320101671632306830276930420780),(850,4169419077551936315397),(861,3209981195944777261074),(892,74357793388417197140459718),(899,563003834994483255),(918,463909248217456662),(920,8389533797),(947,213856219611140),(948,53332018872340),(949,216055242866692),(950,30226466255621554296102916),(951,218254266122244),(952,9445602263833815408807),(953,213858904293420),(954,222652312633348),(957,9335160511064878801074),(958,131954817949783),(959,3350793),(960,3186967),(964,1153060608666992819),(965,3350807),(968,3252517),(969,32989040254995),(970,56628540227631),(971,247727119650816006),(973,3252519),(978,217707194990636),(979,216060075294796),(980,222105241501740),(981,224854020571180),(982,15101255752),(983,828762943663038537),(987,51130847756321),(988,8523251547150365327510),(989,3394583758416736583686),(990,62129319755838),(991,3318085),(997,1783457341564592145),(998,222657145061452),(999,218259904036963),(1000,217709342736460),(1001,224307217989731),(1002,8892393620597372223599),(1003,4612140932571314167849),(1004,454917444138770437),(1005,436884902009708561),(1008,454900949786730537),(1009,563017029805056045),(1010,3691241494),(1015,463901001746030614),(1017,138552692973661),(1018,68723436593188),(1019,250089278182088114108220383238),(1021,1121528813735911607),(1022,47832447229983),(1027,212951379493263056944465543198),(1030,62129319895113),(1031,68726255534125),(1047,77380144848943668265959486),(1051,62129319632937),(1055,4612194960923569856553),(1056,609138438938101369166222458921),(1059,8560329707622524969126),(1060,68725986893841),(1063,69219231389185426411004063),(1067,29140346839060),(1068,8855464076159572877366),(1069,5132066193082262229881420199624758),(1074,131402243891334),(1075,1067408643198722116),(1076,62129320009773),(1081,508967238280945737),(1082,563012081197359145),(1084,1139543212245393585),(1086,463926290647719977),(1094,4990022472861050915551807011364884),(1096,72846304058987637320040653),(1100,8191322758108935544991),(1101,1067408643198722121),(1102,126457260597391),(1103,35738154885151),(1105,463924641380319239),(1107,1024062),(1108,8389058591),(1110,563009333223923780),(1111,679998),(1113,6510092319),(1114,56630687899670),(1115,2028384578034299038793861311807492),(1117,1071984270166614182),(1118,67077793439806),(1120,106115557081140),(1123,35738154696735),(1124,633901773564526867605167014047),(1125,8389361724),(1127,139101174472756),(1128,274748717414916102),(1130,8053751880),(1132,33854018585810625662386222),(1133,454910297179234340),(1134,101709120978984),(1135,596756921412191515098672783505),(1137,1024110),(1138,968375087236694163),(1139,454896551404675113),(1141,4169369530259655286828),(1142,8389509182),(1144,8389140535),(1147,8892402629996791210129),(1148,563003285440167968),(1149,30240126828564),(1150,30240126607365),(1152,9445872508951536042172),(1153,549499634591744047),(1154,3320765255823988736044),(1158,68723033874452),(1160,4169419072054378020868),(1161,55528894382085),(1162,7584145470),(1164,9445872508950931939516),(1168,745534),(1172,12819341489),(1175,483359),(1176,10134659209),(1177,5838921759),(1178,5192893615759947253175826593030303),(1179,72845197092194933510815880),(1181,53330676514871),(1182,32989040254996),(1183,8389492796),(1184,136901613240372),(1185,35737819299878),(1187,727939572700690847966047551493),(1188,9076816018191838306482),(1193,56629211357225),(1194,35737685065760),(1195,1958013),(1196,35737349390367),(1198,86867257516055),(1200,9335097462319832735908),(1202,109960826789897),(1203,2292135137996457148764911801876486),(1204,16711753813),(1205,2039880),(1206,56628540219439),(1207,34088551882790),(1208,454892702644117542),(1209,7933045821429597528223),(1211,32989308690452),(1212,454914145604149301),(1214,106115288719412),(1215,486444291267928132),(1216,8389492789),(1217,15905824860),(1222,4362510367),(1223,8389492828),(1224,35737819324454),(1225,54431530385428),(1228,53332018872373),(1229,8389304385),(1230,3691388975),(1232,563017031214440493),(1233,77380587377133459648290849),(1234,508942496047636512),(1235,68723168157716),(1236,5192893603971444587741012646658121),(1237,8389402656),(1238,15905824828),(1239,1843272),(1240,7121271971551084781660),(1242,414377898519330836),(1244,33854018585804027250196524),(1252,508960089106333764),(1256,563000536661000252),(1257,508960090381426720),(1267,10134151238),(1272,30240126844950),(1273,8560320698775009263749),(1274,454892702174330888),(1280,6510313503),(1281,563017031214735452),(1284,9076816017641746686098),(1285,74357830281905344559308966),(1300,454910296507842580),(1301,118209782145156),(1307,4095641104608263618604),(1308,463918595274489894),(1311,62129655570480),(1312,67627347927110),(1316,8389304373),(1318,454916893846347846),(1319,8523251547150365278295),(1324,9445602263833815277713),(1331,77378373745326616365760657),(1334,9445872513900143747260),(1335,9076843046387410083975),(1348,1107986675685179443),(1350,463926292795170823),(1352,1139531664621158509),(1353,8389140511),(1355,9076820505846466666662),(1356,131951059410985),(1357,6494006103054195196039),(1361,139101174472878),(1367,67077793103919),(1370,454896551270432809),(1374,4612194980714644938793),(1380,508960089106317320),(1383,76473745654669071571656888),(1384,382843355748802580),(1385,31131979875570177766735876),(1388,91812442480676),(1392,508963389520142377),(1396,495452590638030889),(1402,53332421550148),(1403,633901768398830479986183807017),(1406,666600918867165236),(1409,6510305312),(1413,7382425631),(1422,68727060865084),(1424,68725651243067),(1425,8389361723),(1426,68727060791341),(1427,68727060865116),(1428,8187682863),(1432,37480832969667857997201452),(1433,4575283472122811891761),(1437,3959873574),(1443,463909248888660009),(1445,68726255427661),(1446,72846562344937013135351984),(1448,59380540940324),(1451,59380540940356),(1452,9445872508951536099516),(1454,55531578957860),(1459,33853944789819433645621292),(1464,1071983720276877513),(1465,56631627014151),(1466,990910129817288852),(1467,72846340826363998915141768),(1470,68723839295520),(1472,108312969494662),(1476,22542538678277),(1478,5839044659),(1480,68723839205408),(1482,12684599388),(1484,8892371093253319286929),(1487,33853944789827131569438764),(1488,626470506219228780348556173457),(1489,9445818460256972906672),(1490,8892375605650314944687),(1491,3320765255824458498092),(1492,50583642480708),(1493,77380144655278989489987729),(1494,463926292258414633),(1495,76473450434700800018342033),(1496,5192923330552536312854939442921660),(1497,9445872508951535780027),(1498,4989943235330579381096770515427401),(1503,132504104681649),(1508,463901001410486308),(1509,68727060881470),(1519,56631426162767),(1521,88255311515560969450618884),(1522,563017030878896181),(1525,1992383480595044417540),(1526,53331213156369),(1529,6510256193),(1530,563012083211083824),(1533,9445872513900143747292),(1535,130298906689604),(1536,8389402677),(1538,62128917127200),(1539,508960090381090833),(1540,454914145604149268),(1541,9335178527112722612397),(1545,35737282355232),(1548,77380144848951916751347888),(1549,1085497268072390820),(1550,9445854497302611009720),(1552,66498779337626646268231814),(1558,455617249159663426611051831332),(1561,8188207183),(1563,58337681405932864185557137),(1567,35737819324438),(1572,5704687637),(1573,62128916783121),(1575,53330676473909),(1576,76473450434700800018350225),(1577,8389361729),(1588,609139043437913678975786860679),(1589,74357461301979076927676551),(1590,9335137996365948010660),(1592,35737685082132),(1593,139105066508434),(1594,14026547292),(1595,35737819324436),(1599,35738154885168),(1600,3800484190580187258921),(1601,1135039063399170237),(1602,508967236401635369),(1604,14647102120587555913734),(1606,19042611007968290875162628),(1608,9150634525732254580777),(1609,53330676531260),(1612,9335137994716412084412),(1613,7932955736241568268438),(1617,30829748465705265861550086),(1618,29140078370836),(1621,8560320698775009263765),(1623,131957436039345),(1626,8523251547150365376678),(1627,3320765255824324354092),(1631,463926291520200745),(1637,222105711386670),(1640,16711852128),(1642,6510256159),(1650,70126147164364328548991125),(1651,8389533799),(1658,1153060607592603709),(1659,131957302001805),(1662,139103322218702),(1666,954875284611965093),(1667,9335137996365679403184),(1672,828762946817368167),(1675,77380587593332631719485585),(1677,9335174032860353331369),(1678,9224480048822248685746),(1686,139095066730549),(1689,454917440850173957),(1691,47832447107091),(1696,62128917127199),(1698,7583981647),(1700,84023517582450822507380754),(1708,6510190624),(1710,14295171158),(1714,9187564043773250863158),(1718,508962287793840164),(1721,247606143699950350403966746630),(1723,508967237542551600),(1725,8389402689),(1726,9335083949870810767524),(1727,77380587570810235804811452),(1728,454892702778335252),(1736,74357498236005668642668679),(1738,941292458858586129),(1741,9076870068535266394151),(1746,463904850171043881),(1748,37783101318059662709833774),(1749,463901001410486280),(1751,103912238358629),(1759,4362469407),(1762,26391030702085),(1763,4161200166),(1768,56630687899710),(1770,37782252628212986168188974),(1771,3800484189480675614761),(1772,56630687899686),(1776,30829600855720029130375172),(1778,391858250309730311),(1780,60480052453449),(1781,62128917282889),(1784,454910297112125460),(1787,8188125263),(1788,563005484866117705),(1790,56630956449865),(1791,106115691372716),(1792,19647184611749197334495236),(1794,7382507579),(1800,283753167957860360),(1802,508942496182009897),(1803,68726724976693),(1807,508942496182009901),(1808,62129789599789),(1812,30829748429675369062522886),(1814,222105711403052),(1817,279805279438555332391464910852),(1818,35737819324464),(1819,74356059178275094828253334),(1821,51131653275669),(1823,77380144857966263972266129),(1824,67627347927078),(1825,7584145446),(1827,463918595274367017),(1829,6510215199),(1833,212944427136656478618158940164),(1834,463906499438485545),(1835,414377899861377029),(1838,53332018733109),(1840,563017030409134125),(1842,35738289045525),(1844,8389255239),(1845,68725315878991),(1847,68725584339004),(1851,391853304319385607),(1857,418870503500283925),(1859,483383),(1860,77380587498735597725876384),(1862,454899300049461268),(1865,1085497268072390852),(1866,77380144799411771899748512),(1870,106113677393950),(1872,1992383480595245744132),(1875,77380587552798587014054061),(1876,7010591510957521100935),(1878,62129319714847),(1879,8388993063),(1889,56631627382820),(1895,1112516666678870180),(1897,105015642783903),(1898,563000537063768090),(1902,37782363340203724858834988),(1906,1076477972109123721),(1915,30225285519868054475153412),(1916,7583948862),(1917,62128917127229),(1919,596757225156310956348273844374),(1929,1076487319165960367),(1937,77380587498685011130130452),(1938,77380144830941916288377008),(1940,62128917282895),(1946,74357793388417197140197542),(1953,5192923329041194570895914067009712),(1957,1085498917339480236),(1966,4501469474229873811500),(1968,76473745654667421163258044),(1969,136901614297140),(1971,8523224525002106986646),(1972,53331615809553),(1981,222105442885678),(1984,328789163828887559),(1986,508967235126427693),(1998,1153060608063275196),(1999,15100207176),(2000,13489864788),(2001,139103053717710),(2002,9664471073),(2004,609122116668293273752850309140),(2010,15101239368),(2013,1031444175731146949),(2019,8523251547150365376551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2691909 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcaa0e9c75307ed 0x7a440941ed8536 0x85e49b881283d3 0x2aba10cc5ef0f2d) (w 0x1164259422188e6 0xb0e043831884f3 0x2082165c1471021 0x14440f42ff82aa)) (q (w 0xc2e514881a80a3 0x59c0c685351046 0xb141ad82bf0182 0x207476980af1056) (w 0x3e4297823904e2 0xe6414c80510dee 0xbfa189c2ff0596 0x1e6189882900f2))) (q (q (w 0x3e464d82c30281 0xc8c006809a8587 0x14d4023813b0422 0x3626185a10112) (w 0x138c24e842912cd 0x3046f8888d09c2 0x72c0e78167050a 0x206c12e83d31f02)) (q (w 0x16845d78535104e 0xb144118cfd103a 0xb0c0cb81bb0052 0x51414c8c9b07a2) (w 0x3e437b82a31026 0x20a4028852f0b42 0xbfc1cc80791ec6 0x1142023c1510ffe)))) (q (q (q (w 0x362c68585001a 0x399409188af09fd 0x2ebc413825d1c2a 0xd94769838f001a) (w 0xa8c4098145008e 0x5443ff85a101f2 0xe64028852f103a 0x1e47b1882905fe)) (q (w 0x344cd882a801b 0x20a4028852f103a 0x1e47b1839905fe 0x192c417400d8596) (w 0x1463208812808f 0x1e640983091a35 0xf6a04dc44b1121 0x1a2c15e41518532))) (q (q (w 0x84611482248377 0x23a112c7030bf9 0x1014075408f8e6a 0x8a631f881281d7) (w 0x204a139c2731025 0x5fc409427784ee 0x99e133881282ff 0x204a13fc27f1025)) (q (w 0x18e440942818502 0xb0e31b8812857b 0x204a165c6251025 0x18ac40943098c76) (w 0xc5631888128627 0x204a180c3011025 0xa7440942fd85fa 0x9ae1358812853b))))) (q (q (q (q (w 0x204a03bc0771025 0x1bc409407180e2 0x6160c2881280df 0x204a151c2a31025) (w 0x6c440941af835e 0x6ce0d988128363 0x204a0dcc1b91025 0x62440941838306)) (q (w 0x1d603a88128313 0x204a0edc1db1025 0xd440941b5836a 0x7960f28812806b) (w 0x204a0f1c1e31025 0x71c0e041eb83d6 0x70e0e381c28383 0x6420c9c1c70325))) (q (q (w 0x71c1874191838e 0xc660e38648861f 0xae215bc1c7056d 0x1a7412f41c7838e) (w 0x48609082dc84bf 0xae61a4848d127d 0x7aa16ec1870be9 0x183c30c431f8502)) (q (w 0x14403b8b7686b7 0xd8e345890286bf 0xb721c4c0611c01 0xe4003438f8586) (w 0xd6e37a835a8073 0x9621cbc9ad0bf1 0xbf41e342598c1e 0x1b4c6f2439d8502)))) (q (q (q (w 0x263a1cfc2a90fee 0x3a1d0c6590afe 0x9601281db11ca 0xf020edc2fd063d) (w 0x4c412431f853a 0x9dc13581fa875b 0x27d41c4897087b7 0x199c1f685f88713)) (q (w 0x107c02a87b887cb 0x1561ad8dff05fa 0x1160518045013d 0x2604465856b1b51) (w 0x40f989468147 0xbf43078a4e87eb 0x206c412815907ea 0x1e943cd8819102e))) (q (q (w 0x339c1d8832906ca 0x1ff43818a93114e 0x20aa1fac811125e 0xc1fa8317862e) (w 0x4032894687eb 0x28a0acc79b02b2 0x6240f240a38696 0x160c2c4845087ef)) (q (w 0x6d407d82ea880b 0x104619d8e1e8817 0xb2c2ec818913e5 0x9de13b8112883f) (w 0x7f40b482511859 0xc360c3830c8847 0x7ae307831303d5 0x9345fa822d12e1)))))) (q (q (q (q (q (w 0x7400d88fa845b 0x109e19b8976803b 0x10ae30782cb108d 0x792216c5b31221) (w 0x23b221bc2ed1252 0x238a21ec3710d16 0x5d42f24443946e 0x164018444b8cb6)) (q (w 0x11b4107861f0352 0x19942e585d91202 0x1082227c6f3119e 0x306429644218906) (w 0x73402e826488b3 0x1e5c061826112e2 0x36042f78347066a 0xa3448988e702de))) (q (q (w 0x23040d7815088cf 0x15c44da415184f6 0x102213dc16f019a 0x16643e28605088a) (w 0x191c3b586cf15a6 0x26d40b689990a06 0x3340ee8347066a 0x2404236820e8813)) (q (w 0x2bda222c6651e86 0x111223ac16f11b6 0x1cea222c8790c3e 0x94c37184778a1e) (w 0x11fe467829d0512 0x282a22cc42108b1 0x1ce2241c3130366 0x341c6824485919e)))) (q (q (q (w 0x1b7c1ed85f118da 0x19944808bfb0642 0x2ffc35f43218586 0x1a44241826b0ba6) (w 0x84429426b8626 0x31b21edc861000a 0x61c047848d96b2 0xcc0c8408f8586)) (q (w 0x5421941919d4e 0x20ac524881c8867 0xbcc0bf8dfe891f 0xbce1408151063e) (w 0x60e33981830be5 0xfaa24bc17f057d 0xfae15181b501f6 0xaee15182bb092d))) (q (q (w 0x2b22234c4691055 0x9da24bc01d11fa 0x1b9c173427782fe 0xb9e2fc85f30796) (w 0xf2c207449d8c96 0x1dc089440f93a2 0x301c3ff407784fe 0xcb424e44b79f4a)) (q (w 0x109c1a48ef6893b 0xbd225dc93d11f6 0x12bc71944bd81de 0xf4c0a744c3892e) (w 0x53e413881b1046 0x33942358c830511 0xb2c0c385f30bea 0xf2c45644c78bb2))))) (q (q (q (q (w 0x105c22844c98c96 0x11ac1db82888997 0x61c2f985f519ca 0x136614e85d90596) (w 0x1b4007843b04d9 0x8ec0e1406d80e6 0x8ee130843880e7 0x2064006825d1721)) (q (w 0x252221cc8171056 0x371472b443b8536 0xa5427186d489b7 0x13ae146821889bb) (w 0x1c0b68b8911f5 0x36943f781a101ba 0x1ca003c28d0916 0x89c0e7404f809e))) (q (q (w 0xa5405382d680e7 0x1c742bc8b66814f 0xa341cd42278e3e 0x1c7c104871a852b) (w 0x122e19b8b2085af 0x13b612883430751 0x10621cfc16f073d 0x25b4665441981ee)) (q (w 0x13ce0dc8d9089df 0x13d60f88b9f1c2d 0x114227ccfbb16e9 0x8bc3a444c5898a) (w 0x3e440844fb86fa 0x141e0d78aa28a0b 0x16c4284c6fb0a91 0x19fc6cd8dc68a1b)))) (q (q (q (w 0x180a287cb0b06fe 0x21ca289c6cf0346 0xff4520451d9522 0x241228fcdf70d12) (w 0x732200ca370802 0x35da292c0610346 0x11ea293c687049a 0x5b45cf87bf07c6)) (q (w 0x124c3fa8ab50fd6 0x7c41478e17066e 0xf8e2b185730e06 0x220423dc5171ab9) (w 0x15c407f44938ae2 0xb2c2f940ff8926 0x14a615e86fe8927 0x762295c5a7109d))) (q (q (w 0x3a07fc82901fe 0x1bcc635841f883e 0x1bcc635454189d2 0x3c65783f68a87) (w 0x15144728615082e 0x1bdc2ec860f06b6 0x15f440e43f78596 0x154e34186a08aa3)) (q (w 0xf02078c0f10a59 0xe2c283c2eb0a0e 0x141a2abc2fd01f2 0xd243d2450785fa) (w 0x13c64d4559866e 0x13e44e88990dd2 0x11404f886511ed 0xe2c6ff821b043a))))))) (q (q (q (q (q (q (w 0x13540b08a67078e 0x13c0a040458eba 0x27e06681dc809f 0xa3406180c91ca5) (w 0x33419e81dc82c3 0x38c06e876e819b 0x208c604881a81bb 0x14a429980cf103a)) (q (w 0x206405686ef0e9e 0x206c4e9882681c7 0x38c10dc2ff1042 0x38e414853701fe) (w 0x20840718c011055 0x35da071c8290a6e 0xd9419683c5048e 0x2de3408da5016e))) (q (q (w 0x2dc40b80571345 0x1d3c0098825028a 0x20744e9821b1032 0x207402685330a6e) (w 0x3e402740b78a66 0x2de05b881a809f 0x6760ce8211039d 0x14dc41080b7104d)) (q (w 0x2de41480ff01c6 0x31da04fc32d013d 0x14e441440e3819e 0x1e440c40b7816e) (w 0x127a03cc82b0dde 0x20a405b80790a2e 0x7940e2811280f3 0x208c6eb881c838b)))) (q (q (q (w 0x25e440e4211875a 0x18cc23d821b9046 0x20a405b896b01fe 0x207404f8f60843b) (w 0x1c7c19689a8813f 0x22a43818811126a 0x4c60e809f1056 0x1d64299896b0dde)) (q (w 0x27e299896b0422 0x27c10d87fb102d 0x1e407f821d0a66 0x76441480b712d6) (w 0x207203cc8191052 0x20a407f8533019a 0x1e6414853900f2 0x18540fa869500a9))) (q (q (w 0xb2c37a860f1e6a 0x176424940558bb2 0x185205bc64b013f 0x3362ec860f0596) (w 0x183c1898a9706b5 0x238a07fc6f505fa 0x183c77f41d991b2 0x86e13981fa8423)) (q (w 0xf0c1e382671545 0x55e0ab8bec843b 0x10aa1adc1051da9 0x9cc33d43c387f2) (w 0xab2139c1130be6 0x205a156c2a911a2 0x1df441243c7989e 0x20a403c881f0026))))) (q (q (q (q (w 0x8740cd8a588857 0x1e440f40ad815a 0x66c0018fa08337 0x339c413419b8856) (w 0x1d4037800e843b 0x39e14680e680eb 0x1bfa056c15b0159 0x31b2180c6f10602)) (q (w 0x3072215cbfb0dbe 0x40c414447b8c7a 0x195c3ff44938336 0x300441580ad093f) (w 0x2b641484931032 0x66c1148301078d 0x20a21e3c0ad1052 0xf1c6bd819b026a))) (q (q (w 0xc0440b40ad815a 0x20443fe8103026b 0x66c1148079103e 0x257461f41039052) (w 0x8a403c881f026a 0x20aa09ac8290336 0x4d43a58811099e 0x2b408188290336)) (q (w 0x20a472383ac815b 0x127a081c079103e 0x2c5da829f021e 0x40c40b86f100ae) (w 0x1d6403c881f075a 0x40e414819b1032 0x208c3fd8e47102d 0xeb40cd88190206)))) (q (q (q (w 0x40e03c881f1052 0x2efc1e0832d1569 0x208c5da828b053e 0x1bc402b800b0ff6) (w 0x66c40c88170eb2 0x1e440f8829075a 0x207c41483ad01ce 0x2b4081881100f2)) (q (w 0x1afc14f827c80af 0x65c06d867f05ea 0xd946ec85211bd2 0x18cc332833d1926) (w 0x1bc40ab87ff07fe 0x4c4128953102e 0x20a43a58079103e 0x244c5f540e78336))) (q (q (w 0x14845b986d309ce 0x207c4a983ff0a36 0x20a4009882500f2 0x39e09580e71046) (w 0x40e03c88b5103d 0x8e5f5816d0045 0x139c01181a31bb1 0x207c1ff89530a36)) (q (w 0x20ac5c6810300f2 0x4c41283ff01ce 0x207c02b80ad1052 0x2042011c12b00f2) (w 0x8e02b80230416 0x15e40d802f1045 0x20a4668802311a9 0x1e440f8003103a)))))) (q (q (q (q (q (w 0x1e619f80988047 0xf40ff80a51ae5 0x2b244e486af0a82 0x20441e5864b0a56) (w 0x176428785f50be6 0x208c25786f30596 0x151c41388251042 0x59c14684250df6)) (q (w 0x24fa04cc02305ca 0x2b64128823016e 0x130c0b0803913e1 0x30c56489c9007a) (w 0xf62af8dea8073 0x350401c83cb0a2a 0x13a40ba80c10032 0x26458e8317103e))) (q (q (w 0xb9415588271042 0x6627b8023051a 0x15cc2b18c330f99 0x1c0c19b8b270f52) (w 0x209c77d88208073 0x109401185090032 0x26601f8e288033 0x2de117896d1aed)) (q (w 0x1e4a073c2011f09 0x1a343d2876f1df6 0x1a0405b8e21034e 0x209c41084af092e) (w 0xbf41fb40198032 0x3e4688405580aa 0x207c6a08504816f 0x20640058259149e)))) (q (q (q (w 0x183c410882711ba 0x209401d8019102e 0x98a081c821104e 0x2dc4088c4b125e) (w 0xec340881711ba 0x40c4068213103e 0x644138821095e 0xd641c3810e8033)) (q (w 0x31ca01dca5906a2 0xf2c6058b750162 0x2aba058caa303f6 0x8a05bc24d1c22) (w 0x4c46f541038a1a 0x1062087c817180a 0x37408d41318b4e 0x24bc3f289211df2))) (q (q (w 0x3e8c058411b86fe 0x105c04383271392 0x14b40a0813d07f2 0x21e2ec84e90de6) (w 0x11443db81671af9 0x21c2d285a71bd6 0xac2043c1450bb2 0x21c411816f1df6)) (q (w 0x93c7d288190016 0x3e42128103104e 0x21e00c88211056 0x20840438095104d) (w 0x21c6a08810810f 0x34b440f8c05021e 0x209441388211056 0x1eda043c8211802))))) (q (q (q (q (w 0x390c6f585b90392 0x21c3408d77095e 0x6641380191042 0x2452043c11110c5) (w 0x8cc158409588e6 0xf6c44140b190ae 0x18040218602821f 0x21e04388888087)) (q (w 0x2c634080e70161 0xefc14f82670435 0x44617e838b05da 0x3a09ac12b07e9) (w 0x8ac476413d8a86 0xdac4868a37120a 0x109c1ff80eb1bfa 0x11a4002882a82af))) (q (q (w 0x640d1c9a70337 0x1540a783e88393 0x207c0e4819b102e 0x53e00c8825084a) (w 0x1b541708519085d 0x1f3c000801d002a 0x1e6c47d828d0976 0x10b2000c93d0ab2)) (q (w 0x1ec2ac800102ee 0x208a000c703127a 0x183c02a81111b5e 0x400ac8170dea) (w 0x10940a783f502be 0x66c41288270046 0x14bc06740018032 0x15600c881f0002)))) (q (q (q (w 0xd2c17281670159 0x10b2056c0190336 0xa9c2ac85e9003a 0x1ec0568b1d0c9a) (w 0x640cd87030002 0x57c00a882700aa 0x66c412882707ea 0x8c21280550032)) (q (w 0x24f408a83a48003 0x13ec714832f0636 0x250c1b78411007e 0x3c4c79a4015851a) (w 0xb2c066877b12c2 0x59c30786f30bb2 0xcf415582b10516 0x209400088191056))) (q (q (w 0x740c08822803b 0x440c852f103a 0x205c29780cf0032 0x440c8019002a) (w 0x1e200ac81f104e 0xb2c297881d1892 0x5419f8b1d1046 0x20644128019103e)) (q (w 0xd8200ac8270002 0x205c41186530786 0x24fc11283691342 0x229c38188f1163a) (w 0x20ac19f8827104a 0x440c80151a5a 0x66c20388188003 0x5600088270032)))))))) (q (q (q (q (q (q (q (w 0x1b3436882210085 0x16c40588c710d02 0x1a040cd88191c0a 0x14bc40e8c49104e) (w 0x440f8019002a 0x76297848e802b 0x6400a80438e2a 0x339c18b4015903e)) (q (w 0x8c00088270006 0x97471a4001802a 0x400c819b1032 0x3ea470a4015904e) (w 0x1bcc0008827067a 0x415b80cf0a0a 0x206429780230df6 0x5440b8dbf0032))) (q (q (w 0x640cd881904ba 0x10c4128001104e 0xf8200ac019103e 0x139c070805583be) (w 0x24fc17286530d76 0xd2c55e8703051a 0x441388170902 0x1e600a8d2d1056)) (q (w 0xca40f980b70121 0x139c02a407b8e06 0xf2c73b82b51d42 0x194c41185d90bee) (w 0x2af40b3816d0c96 0x109c3fa8e170916 0x1c0c03d8337051e 0x209400088270902)))) (q (q (q (w 0xe6400a8d2d1056 0x28a02ac079059a 0x20fc240837106d2 0x441380551032) (w 0x4d400a8d2d1056 0x8c00a8827084a 0x20746eb84b2802b 0x254282852f0846)) (q (w 0x1bec15b85b11022 0x395440b825d147e 0x1a0464284a71c0a 0x66c40c8015103e) (w 0x209c01180010032 0x206400a88271d5a 0xc5a000c0190336 0x8c00080198006))) (q (q (w 0x410e80148003 0x161c2628d168003 0x56c5d588c9070e 0x6cc46f40158ea6) (w 0x5401d8aa30756 0xc4c1408753099a 0x151437381bc80ab 0xbf40ed81e5004a)) (q (w 0x9630783130502 0xc8203cc09b08a1 0x24fa03dc751041e 0x24204ac3490cb6) (w 0xb0c24640918fea 0x28e6ff85068137 0x1f32027c5a1009d 0x2b62528b030936))))) (q (q (q (q (w 0x3e940a480551021 0x206400087a9015a 0x40422840b19056 0xb4c2c78587032e) (w 0x2de111837d08e2 0x20ac05b83350161 0x205c49e828d0626 0x269c0008819004a)) (q (w 0x207c40c8025102e 0x2082058c001104a 0x9440b80b10346 0x4412881f1032) (w 0x20840a1804c8163 0x1094058881d0a1a 0x207c40c8025102e 0x1360118001104a))) (q (q (w 0x2c649e820511f5 0x3360b385cb1055 0x9440b80b10099 0x207c41280011032) (w 0x2c60aa80ac809b 0x2c43668b290f51 0x3860aa8c7112aa 0x1b3c5688cf50bc5)) (q (w 0x1ec4118df107a6 0x1d4467e852f103a 0xc4c3078101084a 0x384410407b8002) (w 0x326a03dc16500f6 0xdcc070c28b0a0a 0xcfc45380af0556 0x40403d882a8203)))) (q (q (q (w 0x209463b88170c1e 0x208a03dc81f009a 0x3a34158890d019a 0x13403d833b0002) (w 0x161c238404d904a 0x1994241807b8062 0x1bcc18981a90bb2 0x4067d280ac819b)) (q (w 0x264169405580aa 0x1ea402a881106fe 0x26614688250002 0x20440d580550f39) (w 0xddc49782d3007e 0x208408180b70132 0xc4c212882b0336 0x20940128817051a))) (q (q (w 0x207c40c8c010002 0x134067881f003e 0x1d4c0668444807f 0x2661a382e480ab) (w 0x20ac02a882302ea 0x401288170b82 0x207c4128819007e 0xcf405882da804b)) (q (w 0x1562978821007f 0x1340678025103e 0xcec11b8c7e809b 0x20442828210816f) (w 0x2dc40b898d0626 0x2094000804d03fa 0x1afa012c025103e 0xc4c49f864b12ae)))))) (q (q (q (q (q (w 0x34b44158001104a 0x20843ae834b004a 0xa04696882b0232 0x22ea026c0250002) (w 0x7ac65a80ff1dca 0x205c46e860f0016 0x33640c82810626 0x145c066804d1031)) (q (w 0x942128001104a 0x3d4077841e809b 0x7f404a82111046 0x2044001881d013a) (w 0x89440b836908be 0x229c465893f1526 0x2094189869d11e2 0x34b4415833f0002))) (q (q (w 0x4ea012c025009a 0xb542d3808901b6 0x161c1b284510646 0x29446483c50b1e) (w 0x2b43ba81451f4a 0xa3400087531ef6 0x524056404d865a 0x134408892f0f52)) (q (w 0x208c2ea81771146 0x24f40b3832d0136 0x20ac3a9828111f6 0x109441081030002) (w 0x20640cd80250f2a 0x22dc3cb404d851a 0x1afc33f81a70d1a 0xb0c33280c30192)))) (q (q (q (w 0xa3401280011046 0x32464681608113 0x293420040958186 0x25bc49086890bfe) (w 0x254497837f1616 0x13404485d51146 0x1d4c140828d0f2a 0x9441080011056)) (q (w 0x13640f88190336 0x2a8c49782230115 0x155c4d183c11022 0x13440b88dd0016) (w 0x20ac0cd87531042 0x440c8281103e 0x300400e8820809b 0x7640f804d0e2a))) (q (q (w 0x4316826902f5 0x14344108751009b 0x20ac02a8089903a 0x7440f8001084a) (w 0x158c5d340558046 0x3d72045c7031bee 0x22c00f881d1cde 0xcfc4658be508be)) (q (w 0x7402a843d0e06 0x134a00ec81f004a 0x10ac35f8aa30d26 0xb0c332809b07ca) (w 0xa040b381751046 0x7202ac0010ea6 0x304610408b8132 0x1c42af82af03c6))))) (q (q (q (q (w 0x58c0d785b71512 0x3cc007832d1546 0xe7420589a30782 0x2c37b80a30aae) (w 0x154045881711ba 0x1d4c410810309d2 0x207c212882b0336 0x2064140801d03fa)) (q (w 0xa8471b40558002 0x112a038c6f701e6 0x9c1cb408b8baa 0x208c16181890226) (w 0x102c038800f0116 0x170440b88dd0016 0x206414080550692 0x7f440f80250002))) (q (q (w 0x190c3024027803a 0x115c6fb81970fa2 0xaa414586cd0da2 0x2c0c06180c903fe) (w 0x5541ca8955094a 0x20440fe8ed30676 0x205c29788211166 0x9c012801d016e)) (q (w 0x42128089103e 0x3a0a02ac023004e 0x232c49f890d0406 0x9c19d80551056) (w 0xc94223401d803a 0x37f41ff836b01d6 0x37f43d3879900fe 0xc5c1ff80eb06d6)))) (q (q (q (w 0x8c012801d0006 0x205c46e87ae804f 0xc18b80270b82 0x15600e8023004a) (w 0x1fe381820d0a35 0x9c120811f02ad 0x74001831700aa 0x208a00ec023004a)) (q (w 0xb9447381670b96 0x1ea012c01d0002 0x176430f8665174a 0x105c4b940278352) (w 0x161c50084511022 0x3045ba855f0b1e 0x5bc3f082b10796 0x9440b80271046))) (q (q (w 0x7408184e90002 0xfb42694027884a 0x6a43328e931202 0x434e846680ab) (w 0x25cc408407b803a 0x163c2c38a0108a2 0x3dea044c4e90abe 0x11c408e8223015a)) (q (w 0x222045c7531e46 0x22c2c785870996 0x9c19680551046 0x1d4c212801d0206) (w 0x208c03d88170002 0x40c013832d00aa 0x20640cd87531042 0x1564158001084a))))))) (q (q (q (q (q (q (w 0x8542c3870d1815 0x176430f85cb0062 0x65c1c4407b8cda 0xa3c148801b05e2) (w 0x2ad43f082b10516 0x3d9c03d882302de 0x1ffc40b8b990a0a 0x1bcc00087db004a)) (q (w 0x40c37d8399056e 0x744598811084a 0x6a40f040258046 0x9619e802480f7) (w 0x19947498cfd0321 0x6a42ec861f0b96 0x11d41f4408b8ea2 0x43a8808b1046))) (q (q (w 0x94410408b803a 0x15641580550116 0x1c0c5948eaf12e1 0x20946008054812b) (w 0x209402180548133 0x1ea2021c0991042 0xddc408803b0202 0x36942ae8007038e)) (q (w 0x8c00e86fb059a 0x43a9881f0086 0x24bc02f8a00800f 0x25cc23888110446) (w 0x1d4c27484210112 0x2fec38684f880ab 0x3047dd847c80bf 0x3e8c5fd805f0e1a)))) (q (q (q (w 0x21e4003881700aa 0x40c00087530cca 0x207c021851f084a 0xd8c14882ac800f) (w 0x2cc43f487090ece 0x2d441e783d70cc2 0x5bc65f85d50a4a 0x208428f80071046)) (q (w 0x74000869d0336 0x1e415881f0086 0x1d44297804d1039 0x2064000803f1042) (w 0x1e40f882b000e 0x1a01fc3e30915 0x123c40f801f1802 0x9a003c0070e2a))) (q (q (w 0x20840128819068e 0x20ac003881f0116 0x9e1c18746804b 0x1ed4013814904ad) (w 0x30c36687750ede 0x329427582ad0192 0x5a429281ef03e2 0x66c410801d000e)) (q (w 0x9e01288251032 0xd941b9819701c1 0x205c1d181cb0552 0x207c72a82510676) (w 0x9c00e800702d2 0x238a012c025104a 0x1e7415a81ad0d12 0x1f8c38e87750cba))))) (q (q (q (q (w 0xd2403080650522 0xa541cd844d0e06 0x1c0f780250572 0x59c60d4007803a) (w 0x260427588230c96 0x434e828708ce 0x740038003062e 0xf2c18340258046)) (q (w 0x117c2b58e93173e 0xd2c4c088cb0c96 0xc18b88230d3a 0x9e0008023000e) (w 0x9c0b780950121 0xc18b8825004a 0x9600e80070046 0xe041bc81590f49))) (q (q (w 0xc5c01288a71152 0x8c00e80070006 0x1840328de0804b 0xae414a844d0522) (w 0x1c0c012802b03de 0x740038003062e 0x117c04e40258046 0x24fc465822506d2)) (q (w 0xa2c7e34027914e 0xac1b28817089a 0x1c0c45380a9004e 0x941cc833f056e) (w 0x434e86fb104a 0x740038003062e 0xfc3d440258046 0x2412015c0030762)))) (q (q (q (w 0x28427a8067033a 0x1fd4221403f86d6 0x1f34015803f02de 0xc6fe80eb06d6) (w 0x941ff807f07fe 0x740038003062e 0x601180010d3a 0x1342003c0871109)) (q (w 0x761b78991032e 0x502012ced308ad 0x2dc411e84950b4e 0xc008810e8057) (w 0x1282003c59b000e 0x19645ab403f8ae6 0x8b401c404388b6 0xe63818329157a))) (q (q (w 0xca2026cd451cd5 0xe7a02ac39b0d9a 0x17e0b787d716ba 0x26ba03fc0010f59) (w 0x25a01bc0370002 0x15c40ee40878002 0x21c044c81d019e 0x22e40f807f1042)) (q (w 0x2072048c00101f9 0x266204accd5010e 0x16ec25184ad100e 0x3e94048881d0ae2) (w 0x1440958ba10ffe 0x209c1a3807f1042 0x20440b832d1036 0x20ac045833d1032)))))) (q (q (q (q (q (w 0x8c000881f006e 0x26404a88108133 0x26640f807f1042 0x26e00582fd077d) (w 0x56c04d8455102d 0x15c425a87ff04fe 0x66c4108091103a 0xcb41a5833d1032)) (q (w 0x207a045c0990116 0x254410407f80fe 0x207c045881100fe 0x2dc433f8b0a80ff) (w 0x2bc15084bc8117 0x3e7a04ac6f50c1e 0x266410807f0002 0x26e00089af1041))) (q (q (w 0x8c27b8c01062d 0xc40e809900fe 0x339c412407f80fe 0x21c13d881c8133) (w 0x21e04d807f1046 0x397440c409d903e 0x274017881d0102 0x26c41380011036)) (q (w 0x20601b882b0046 0x440d802f01c5 0x11b419680888143 0x20440b80a11032) (w 0x27401780371056 0x209c04d80011036 0xc1a5805e805f 0x1fc01780190002)))) (q (q (q (w 0x15c1ef40378046 0x4413802f006e 0x1b4160800e805f 0x6fc24880d704da) (w 0x183411e867f090e 0x206c209862316e2 0xbc34e809b0002 0x144c204403780fe)) (q (w 0x20742ee85711332 0xdc41286810a62 0x207c043807f005e 0xde04d80011036) (w 0x1fc30d8091019d 0xaa02fc037102e 0x25bc0ad80f706ca 0x65c40c80d70382))) (q (q (w 0x74408867f0d2a 0x22c5b8860d047a 0x104c02f88230c46 0x1a7404d80011036) (w 0x205c03f802f103e 0x266440e401d806e 0x1a0430186cf0a62 0x205c00e88250342)) (q (w 0x440d881f006e 0x7603f802f0136 0xfc42086a30b69 0x238c41187ab0cfe) (w 0x26c01c804d0762 0x206c1ae87f500aa 0xbc001881d0002 0x8c00e801900fe))))) (q (q (q (q (w 0x8c00c80990dea 0x862015c01d005e 0x2074000881b06ba 0xac40b828d0bae) (w 0x26400e807f0006 0x8c017801d0032 0x7636582208003 0x1ea413181530159)) (q (w 0x10c2011c68d1c42 0x1cc3b5402b80ca 0x3b4020878304a2 0xb6420182930156) (w 0x6845a3868b1286 0xbe1b782350d12 0xde0fd80010875 0x6a4241838f1f76))) (q (q (w 0x437985d90836 0x24ec27783a68073 0x1061b782ff0162 0x10440c875308fd) (w 0x14bc01c8821104a 0x207c298881b030e 0xd9a01cc0010022 0x3be449082ff094a)) (q (w 0x20641b788271042 0x106008881f0a5e 0x12bc34082130045 0x209416584f28047) (w 0xb2418883c90046 0x233c14e88210512 0x209c02083990336 0x14c440d81870072)))) (q (q (q (w 0x44158011103e 0xfac1e4830c8073 0xe440b804d8546 0x44158011103e) (w 0x136000804c8073 0xf9c1848ecf086d 0x2341518299030e 0x1642e540558002)) (q (w 0x433286f300f6 0xfc4295813c80b3 0x34c06c405f89d2 0x1ce459802e80db) (w 0x7341c38bab12c9 0xecc4088167031a 0x1e242af86df1402 0x1d4c467890114da))) (q (q (w 0x20940d080731032 0x4434e866500b2 0x209202cc001084a 0x1644138073906e) (w 0x17c29580f080f7 0x1941fc811b1022 0x13a41e58ac91392 0x1694504407f8de6)) (q (w 0x21407b85430272 0x392c408815b070e 0xf45ba80d10792 0x1bcc2ec807f0496) (w 0x97c25787ff00f6 0x1bec02c88270082 0xf02020c00109d2 0x1d4c43c88cf06aa))))))))) (q (q (q (q (q (q (q (q (w 0x16600088170016 0x1ee05885750105 0x16440c800d1826 0x1fe0008041102e) (w 0x12a440c806d15f9 0xa4412807f104e 0x25c4158041102e 0x207c00f80010072)) (q (w 0x3574008c82b0022 0x11dc14240398a2e 0x10600086dd0dae 0x4171818f01b1) (w 0x1fe37980bc80db 0x10aa040c0111051 0x40c387510586 0xaf401a8ace8107))) (q (q (w 0x152c41340858002 0x4c41284f7010a 0x2cc4a98818810b 0x1d2c319847b1282) (w 0x40428013104a 0x2142858826810b 0x4c412801109ee 0xe44158081103e)) (q (w 0x41598bb28023 0x401a85288073 0xdbc45380108103 0x14442fb40859032) (w 0x192c19682890592 0x442bb898f1196 0x21414e801f0002 0x21e0008187103e)))) (q (q (q (w 0x22641284df013d 0x15c476834f064a 0x440c387030bba 0x222045c00106de) (w 0xdbc04588271796 0x21c0c380111032 0xba425f40898002 0x29bc152408b8002)) (q (w 0x11ac1db82730622 0x1764165809f05ba 0x209c4718681104a 0xa7430488210116) (w 0x1c540c380870112 0x1e92043c0010022 0x1a2c20180ab1912 0x23b421f82d905a6))) (q (q (w 0x1940be40898342 0x1e946d581cb0f22 0x684044837d04ca 0x7e408340898002) (w 0x3a4c018805f0a22 0x20942ec81a90c3e 0xb5c591864b0112 0x20442bb8849131e)) (q (w 0xe6438188211152 0x177402b869d103e 0x207c29780010022 0x1eac01f8dea8063) (w 0x30cc43a88a706ee 0x4438184af0a4e 0x209c298801f1036 0x209200fc81f0062))))) (q (q (q (q (w 0x36543ff40319c8e 0x14540eb85d10796 0x260a01fc4d7080a 0x17e2e886bd0abe) (w 0xfe2028e95007d 0xfc260868f00bd 0x168c2ce8078807f 0xfc14b8caa80bf)) (q (w 0x3a743ae808b00be 0x176430f86091042 0x15c49988110062 0x400f80110bba) (w 0x1b543e784b88063 0x77c16882cf039e 0x7cc12185c709ca 0x238c34388a706ee))) (q (q (w 0x339c29d881b0902 0xc441386091042 0x17740438085003e 0xd6a00fc0110e06) (w 0x205a018c4e50ad6 0x6d402a403f809a 0xa8c186881b0792 0xf22026c001102e)) (q (w 0xc3405782eb036a 0x400888170546 0x36c45a882480ab 0x13440b80550052) (w 0xfe000803f103e 0x2084026cd7b1031 0x156000801106aa 0x4dc0578a2b04e1)))) (q (q (q (w 0x205c14c86f700aa 0x14bc000881f0022 0x205a02ac01f103e 0x18244104057803e) (w 0x241202fc01100aa 0x3ac6fe836b16fa 0x3427683ff0c0e 0x65c51c40798002)) (q (w 0xffc03c88190172 0x1e60008029104a 0x209403c80db1169 0x15c014805f1f6a) (w 0x15400f803f0022 0x12744c740118002 0x2fcc40e401f881e 0x7e000801e807f))) (q (q (w 0x206202ac011007d 0x124152405788c6 0x232c08981e5065a 0x20ac3f988190502) (w 0x440a682c3030e 0x61c00880570002 0x185c5b340498002 0x2f2422e896d023e)) (q (w 0x263c10480b51bee 0x15e38185db0672 0x156c2288691006d 0x176437981a916e2) (w 0xdc02b8824806f 0x192c1738167031a 0x1fcc2ed898f065a 0x17744158703103a)))))) (q (q (q (q (q (w 0x431a869d0022 0x2064467846c806f 0x206a01bc001006e 0x1774415881d024e) (w 0x1d0416940578022 0x16d202fc6cd1c82 0x1e0c076872d0852 0x1eec03280a70ed6)) (q (w 0x1a5c0d08525039a 0x2404412855f1402 0x118c3a9844f02ce 0x207440d8819119e) (w 0x1a74008803700ae 0xde00088170092 0x1dc00887f3096d 0x441381870612))) (q (q (w 0x7ec0d881e88093 0x60c1c98075001e 0x94c16481f90536 0x61c1848049119e) (w 0x8c41240498002 0x534024881b09b2 0x207c01b8827102e 0x400880551032)) (q (w 0x1db408e85608047 0x11740b984fd0036 0x263c61982d70ca6 0x1fcc38180b51196) (w 0x4440e85dd1056 0x7040ad80528037 0x1254408838701ae 0xe1433f84910d2a)))) (q (q (q (w 0x183411e8b710a1e 0x20942ec86f30c46 0x2064212801b106e 0x205c40f8037104e) (w 0x4401185490002 0xf7a00dc0550b62 0x6e00d80238022 0xde2fa84c90be5)) (q (w 0x2062024c0111039 0x3d84122832d1276 0x437780110c66 0x207c220882b104e) (w 0x14e00d80490006 0x1104029894110b5 0x400d80111056 0xfec11f881880a7))) (q (q (w 0x18cc001881f0dde 0x4440e801b102e 0x14e413800100a6 0x204401d8a990d59) (w 0x1d3c34080c70102 0x12bc059869d1056 0xeb440c89691036 0x12bc47c80010dde)) (q (w 0x16d201dc9691036 0x1d3c4678e890abe 0x440c80b31056 0x12bc01d814519ce) (w 0xe441d689691036 0x14c00d804900aa 0x1304047401b902e 0x20843a8808319fa))))) (q (q (q (q (w 0x62a01dc0010036 0x413740538002 0x196000827480af 0x25f203ac0010165) (w 0x414240798002 0x20e00082888103 0xa62042c00101a5 0x414d40878002)) (q (w 0x23e000818e8117 0x532048c001119d 0x415f40978002 0x27600089408137) (w 0xb1204fc0011181 0x411c40a18002 0x29e00082c88147 0xb8a054c00103cd))) (q (q (w 0x409640ab8002 0x2ce00082fa815b 0xc0a05bc0010251 0x418240bd8002) (w 0x31e00082a48187 0xd4a064c0010639 0x41aa40cd8002 0x3460008356819f)) (q (w 0xed2069c00115f9 0x41dd40d78002 0x36e00082c681b3 0xf22070c00117c5) (w 0x401440e38002 0x3ae00082308053 0x74a076c00107dd 0x420a40ef8002)))) (q (q (q (w 0x3d6000841a81e3 0xbe2074c00101d1 0x417440fd8002 0x2e600080b881ff) (w 0xb72080c00106f5 0x401a41038002 0x41e0008186806b 0x482087c0010539)) (q (w 0x40f641118002 0x46600081848227 0xa8a006c0010019 0x40bf411b8002) (w 0x236000808c823b 0xc7a08fc0010619 0x415d41218002 0x4a60008276824f))) (q (q (w 0x1212095c00102f1 0x4179412d8002 0x4de00083ea826b 0x131a09cc00102a1) (w 0x421c413b8002 0x31fc09183a68003 0xec413412386de 0x91c71f403b9056)) (q (w 0xbc21a8dbf0ffe 0x8d429a867f1036 0x66c3a8881906de 0x443328821017e) (w 0x124001882b0036 0x153201dc8270076 0x15e42b38edd173e 0x1a2c344834f003e))))))) (q (q (q (q (q (q (w 0xdbc38185dd11da 0x12401d82c3020e 0x4f65ca8770803f 0xa040f281c50aa2) (w 0x7c40c80970eba 0xb0c08385fb0022 0x7e00d803b1042 0xd3c3698293025d)) (q (w 0xdbc4a1843d1cd2 0x4be38181a1168e 0xf140338247039d 0x232c16b832d0112) (w 0xddc1bf8e9d0aa2 0x14d440d88a706ca 0x1c0c09788190eba 0xec00885dd0a2e))) (q (q (w 0x6c41081a10092 0x209c0248391003e 0xee00d8820803f 0x4407a8f4b01d5) (w 0x1d4440f8039104a 0x19e41580030cca 0x114c476837d16cd 0x3a4c07583f30cfe)) (q (w 0xdc16b864b011e 0x14d42a88b23131e 0x187c001881f0e06 0x177403388250bb2) (w 0xec00f80490022 0xde06e8194803f 0x3fa00fc01f104d 0x159c0ec4067821e)))) (q (q (q (w 0x7c40b40898af2 0x23e29a803a803f 0x1fa4353856d09f9 0x24143b984a7079a) (w 0x1b2c38483fd034a 0x75445e87bd0772 0x2064340868d06de 0xec00285dd1036)) (q (w 0x12400f882b011e 0xa2c040408f904a 0x65c0d989430142 0x2064085867f0c2a) (w 0xb2c0818ce50796 0x23c2ec86f30a6a 0x20ac00281070022 0x264047c0490076))) (q (q (w 0x1a1c3314099803e 0x263c49f8c3303fa 0x192c235867b11c6 0x4ec2f9881d012e) (w 0x176429a82cb0206 0x23c38a87030132 0x41c00f869d0022 0x741ba408f8076)) (q (w 0x7626d864709fe 0x7204cc7ad0075 0x399409183310682 0x4404c881d1c2a) (w 0x7c12e836f0036 0x4142a7401b811e 0x76384856909c2 0x20ac002c0051031))))) (q (q (q (q (w 0x1ea200dc01b0076 0x7a01dc255049a 0x140a039c08f00e6 0x1dd2065c3d50196) (w 0x137406581010476 0x2c943d587a90fa6 0xddc1be857d0e36 0x1242fd8703114e)) (q (w 0x23c2ee80730132 0x2fa00dc01f0036 0x6e40b801b0022 0x15f400d8b950119) (w 0x4e440c401f8092 0x1ce00d808d0dee 0x20ac28280a30141 0x234196811b118e))) (q (q (w 0x7c00d86f7001a 0x1cc00fc0490722 0x78c49880b880e7 0x218404f8267035e) (w 0x47c04681070022 0x7e00f801b0236 0x7e00f80730721 0x1ab451f80e704f1)) (q (w 0x17744d28c131c0a 0x7c00d825d001a 0x15441040738d02 0x236380882e80ab) (w 0xcb43ff8a6d09aa 0x2564463814b048e 0x19943a8800d06e6 0x2b2047c01f0036)))) (q (q (q (w 0x33f434984590dc2 0x1ffc26a8baf0d86 0x16843a8824704b6 0x32642e4804e8133) (w 0xea41d3832d06ca 0x23c28288110132 0xa400f86f7001a 0x1d4401c86650036)) (q (w 0x154413882b0a6a 0xa403988248073 0x89a01cc0390036 0x13b438185dd068a) (w 0x340248c1316fa 0xb34000801f0036 0x7c00d87150732 0x6011881f0072))) (q (q (w 0x16401cc0b51055 0x206440888271042 0x124000801b059a 0x154409e81c2809f) (w 0x4443ae82ed01f6 0x209c00580790336 0x21c008804f1032 0x1bdc000801f0052)) (q (w 0x1b401c40118036 0x440c88111042 0x66a00fc01b0092 0x7c40c882519ce) (w 0x6c014881f0022 0x3f440c40118002 0x6c011881f0022 0x22cc40840018002)))))) (q (q (q (q (q (w 0x324c16f83a68023 0x206c1b781550162 0x207c40e88170a62 0x3a00dc8211032) (w 0x36a00fc0d9016e 0x1bdc08d813701c6 0x14c403d881a8047 0x3e4011800d1826)) (q (w 0x15a008c011103a 0x6a011c0850232 0x2064410881f0022 0x22bc6f8401197e6) (w 0x1e3a00dc36f1c76 0x81c0958d490f02 0x25fc29186d309c6 0xa61e984fd0a06))) (q (q (w 0x4441040498036 0x2b6401240119032 0x21c0fe825102d6 0x13e0878216804b) (w 0x2804380855f0185 0x301441387530e8e 0xdfc0a485311036 0x241202ac8171022)) (q (w 0x3be449081fd036e 0xd941c384af0956 0x9fc07783bf104e 0x3a1c32b87ff02b6) (w 0x48202bc091021e 0x16604882810ea6 0x20a036c11d070d 0x364071800f0232)))) (q (q (q (w 0x14c402b881a80e7 0x1cc09b881700aa 0x156087882b0122 0x1ffc0ad827f1361) (w 0x2044298881b1092 0x207402a85771402 0x4740e24055821e 0x1ce1c6838700af)) (q (w 0x47408c8071001d 0x42038c137021e 0x236202ac82100aa 0x206c6ac8d410936) (w 0x371c0d081990a62 0x5241bf8b0b1242 0x169c020841880f3 0x30c3368fa30326))) (q (q (w 0x2404884e9025a 0x1142004c0010ea6 0x1c340988fa31232 0x13a43a980090dae) (w 0x33dc54d40098122 0x3e9423783bd0b56 0x1b7c7ce867f028a 0x31a428e85b908a2)) (q (w 0x150c20e8fa30b4a 0x12bc41286f300fe 0x24413831915c2 0x206c04884e901ee) (w 0x208c03c88110a62 0x12c43ff40418002 0x157c1c385bb1756 0x24409680c30cda))))) (q (q (q (q (w 0xcc0c9407b8ea6 0xce000821f0a2a 0x1b1c361868f1921 0x3e8c39585bb0932) (w 0x2045df80330abe 0x24403d86e30e1e 0xce00087531036 0x163c5cc8c910029)) (q (w 0x5147d288c91f46 0x24427487530066 0x1be200ac0010a62 0x2cc37383bd0912) (w 0x3c5c0802d0102 0x10343e2876b014a 0x30cc02d806107f2 0xf2c17b8ac91392))) (q (q (w 0x1a9407180910a2a 0x209441384af1046 0x5147d2803d0002 0x2b8441286f3180a) (w 0x38c00a88270632 0x14c440d84e90082 0x441180791022 0x1a142b281f6805b)) (q (w 0x14742da85d3014e 0x1fc6348fa31d0e 0x20943798543083a 0xc645708527095e) (w 0x13a407b8009104e 0x2044298881b0122 0x26000882300f2 0x14c25b8387186d)))) (q (q (q (w 0x20c2af808b104e 0x2f400f800f002a 0xb406c800901c6 0x1e440884e90122) (w 0x19fc63a86c08013 0x192c4128c9115d2 0x5600087030e36 0x229c471837d1371)) (q (w 0xa0c00a85fb003f 0x206c42486970ffe 0x2c8c413865b0a62 0x1c0c2bb87310e36) (w 0x4441180091056 0x26ac06940098002 0xbbc0a480fb01c6 0x1bdc07e800b1022))) (q (q (w 0x2440b80cf010e 0x1540088399103a 0x45c2b040099042 0x12643ea88ec802b) (w 0x3e947b485bb196e 0x2094209835f0ffe 0x14432580150886 0x209c38d83cb0502)) (q (w 0xd3419c8b4b01d2 0x208c08788cb0e62 0x13a00ac0010e06 0x52016c06f0372) (w 0x5627b882b0fe6 0xa0402c805100e5 0x2f7c1314033821e 0x21a425a868d0aa6)))))))) (q (q (q (q (q (q (w 0xcc41386810d06 0xb3441285d50ae2 0x335440883991046 0x4a2019c001084a) (w 0xb41c3811d018e 0xc54048810f00b2 0x1dc03683be805b 0x15c425b815b04fe)) (q (w 0xcc18a802d104e 0x24466a8811021e 0x560088009002a 0x20ac04885710151) (w 0x5440d83d30192 0x4408780091046 0x2ac01c40158002 0x205c07e80711022))) (q (q (w 0x20840088009002a 0x1f2c02e876e802b 0x72c0e6899d04ca 0x177c26e870704c2) (w 0x5cc27e83dd0bc2 0x2d2c4c78a0305ae 0x13dc41587f30e06 0xb600083991046)) (q (w 0x114c1ec88671afd 0x4cc51b403389ee 0x2ba42d785d508f2 0x155408940398342) (w 0x1cac228838703f6 0x1b1c348866b0cda 0x3e942dd84990d8a 0x104c5d18bb11742)))) (q (q (q (w 0x1d4c04886f30c52 0x158408a854e807b 0x201c3ec84ff0072 0x2eb42d785d500be) (w 0xe62b88a010342 0x1c3c19581090259 0x3c45df83af0116 0x18a42098bb1007a)) (q (w 0xf637987530122 0x1a5c57a816b1661 0x206c1e980930a46 0xcc01c8825007a) (w 0x1c5427b88270ea6 0x2804408802d0122 0xce00088230ae2 0xe61ec864f12fd))) (q (q (w 0x1b2c3288c33100d 0x15c401c84fd12fe 0x20455781f6807b 0xa2c36686d10526) (w 0x10606080c51a92 0x1da432386d31a91 0x1a2020c5710082 0x5ac0e581d1033e)) (q (w 0x1041bb8cb70076 0x11243e6877f0f16 0xf41ee8039096a 0x13fa01dc5711402) (w 0x1584270854f022a 0xea020c5710e12 0xf4794804107a6 0x2442b88a010066))))) (q (q (q (q (w 0xb60008823005a 0x205c07e8cd51021 0x21f4044402d805a 0xb441040339dba) (w 0x207c0088009002a 0x2062008c5330013 0x208a00ac011007e 0x2a2016c0010192)) (q (w 0xf4c016882b0122 0x207400085711046 0x4400a896b00ea 0x2640f88210012) (w 0x24008c0191051 0x3aa2016c04d002b 0x209201dc11b036a 0x20641b788d51ba2))) (q (q (w 0xe4400486fb0026 0xf60048517005a 0x209c01a82291ac9 0xb6026802d007a) (w 0xd600480631055 0xc01a813f10c1 0x2201ac009005a 0xd601a803d8c12)) (q (w 0x37a01fc3651ba1 0x254c04e8817010e 0x14fc40d8823104a 0xd4009802d0012) (w 0x241ef88190002 0x243048014805b 0x3c401f83c0806b 0x1d641d680750122)))) (q (q (q (w 0x19f40fa8056807f 0x19fc64082810452 0xb3401f882b11c6 0x208c1d680750026) (w 0x2ed2009c0010eb2 0x205c04386f10016 0xeb441388230026 0x24000896b00ea)) (q (w 0x208a005c02d006a 0x142c1d640138002 0x2c27b80150df6 0x22005c03d0012) (w 0x26410800b07be 0x14bc004400b8176 0x3845998432802b 0x17545ab85e71d86))) (q (q (w 0x33f42e28f24805b 0x1bcc189826b01ae 0x206c1e9802d104a 0xcc43d287910a6a) (w 0x227c123899d0682 0x209c3a8801d06da 0x7600480131056 0x7429a80491035)) (q (w 0x2c0098009103a 0xdc3d2401d86de 0x36fc1a083310492 0x11a016c36f113e) (w 0x1f640b885e90d92 0x36fc016824707ba 0xdbc0a587ff09aa 0x3142016c0090ea2)))))) (q (q (q (w 0x1ffc0ae8b9919fa 0x206c0178825086a 0xb440885a10a6a 0xdbc00e8827103a) (w 0x207c415800b0026 0x14d4185401d8012 0x26c03281670182 0x28a016c087103a)) (q (w 0xcb405088c70a0a 0x34004802d005f 0x4c40b811b0dee 0x1d440468738805b) (w 0x38ec4c940358012 0x206c1e980930bc6 0x135401a864b0a6a 0x231c3ff8247065a))) (q (q (w 0x241b9814b12b2 0x226a01bc00d103a 0x13545d780350abe 0x10d419682470ffe) (w 0xd600483a5074e 0x16845d783d119f9 0x259412d81ce807b 0x115c0cb803d0ffe)) (q (w 0x14d440d803506ca 0xdc40885050b42 0x205c40e8087001a 0x207c00e802d104e) (w 0x2c00980091056 0x3b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,229),(1,712789),(2,139103320932407),(3,9335016339795132284992),(4,224),(5,1744982),(6,12281454625),(8,16644014167),(9,100),(10,1761493),(11,11953868503918762827785),(12,8322490455),(13,3726661184388818542647),(14,68177237819457),(15,37783064393039719487168556),(16,139103321989303),(17,959367887646138408),(18,64986515028745166287904809),(19,309518863507821922682539573292),(20,2048751176931088619793173048524830),(21,562993389029892101),(23,626472016749259951985232715808),(24,68725584355359),(25,20771459314106918098460128258046672937),(28,508962289404780621),(29,855784545185751080),(33,563017030543646797),(34,72846082535910472508899473),(37,122407465861130195111559172),(51,1085491218207727656),(53,15101239416),(62,563005483926495249),(64,103366039732372),(67,1499315),(74,8523220008206662082600),(75,12415664168),(87,1564797),(91,103366442500229),(102,9335183005970855198870),(103,12953526326),(104,1040435979876753558),(106,68723839148049),(118,828731057691598921),(127,1085491218207932575),(134,16980386006),(135,12953526312),(141,12416639016),(147,139100503253032),(154,9445840983751728226344),(155,118209782013992),(205,15101075580),(221,56631627276335),(320,132504104607784),(323,391853303446970375),(363,68727664771117),(387,68724778934340),(391,1116998273120780329),(432,2535571097681963826411982419247148),(464,8389435469),(472,1024047),(495,1736791),(500,15101255764),(545,4612149938672131063852),(548,224306412503116),(555,7932955736241568268447),(560,5838921747),(562,1013427026361237558),(680,14228103261),(775,127005875298344),(920,8389533797),(954,222652312633348),(980,222105241501740),(981,224854020571180),(1031,68726255534125),(1068,8855464076159572877366),(1107,1024062),(1108,8389058591),(1111,679998),(1123,35738154696735),(1132,33854018585810625662386222),(1137,1024110),(1138,968375087236694163),(1141,4169369530259655286828),(1144,8389140535),(1175,483359),(1183,8389492796),(1196,35737349390367),(1223,8389492828),(1234,508942496047636512),(1239,1843272),(1267,10134151238),(1350,463926292795170823),(1353,8389140511),(1437,3959873574),(1446,72846562344937013135351984),(1470,68723839295520),(1492,50583642480708),(1545,35737282355232),(1577,8389361729),(1600,3800484190580187258921),(1617,30829748465705265861550086),(1627,3320765255824324354092),(1678,9224480048822248685746),(1689,454917440850173957),(1691,47832447107091),(1718,508962287793840164),(1770,37782252628212986168188974),(1788,563005484866117705),(1814,222105711403052),(1840,563017030409134125),(1844,8389255239),(1859,483383),(1889,56631627382820),(1902,37782363340203724858834988),(1984,328789163828887559),(2010,15101239368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2691909 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x74005855118a5 0x2044454819a8017 0x76004810f01fe 0xddc65b803305ad) (w 0x229c6fc830706fa 0x14d440e881b07a6 0x207c00e83a10a5e 0x66c38188270026)) (q (w 0x76004800b1032 0x33c4d780ed07d1 0x2440c819b003a 0x2e005881f0026) (w 0x2394066860f1a39 0x2dc00784f101e6 0x1bdc08d8137024e 0x205a00ec001010e))) (q (q (w 0x25c08d802d91e2 0x2092019c00b0032 0xec0078443012a 0x34057802316fa) (w 0x15ac4788817010e 0x39844088c530afe 0x6440e87031526 0x2c00980330006)) (q (w 0x196c1ff8360801f 0x1ffc49f882500fa 0x4d4022832d0dea 0xd9440b83c1135e) (w 0x229c454892f0762 0x1d7403382811022 0x4c00780191032 0x20a4019800b0012)))) (q (q (q (w 0x16c4003882a801f 0x6400540078a2e 0x8e1cc830e8033 0x9c33f8b4d1035) (w 0x91c26a88e3104a 0xea43ff84430c96 0x3542bf856b127e 0x345be8c53068a)) (q (w 0x1c0c73080090046 0x4c005800f0032 0x39a44f380d08047 0x15ac2218449104a) (w 0x2df43d58c530afe 0xb400680af1826 0x643818e610046 0x660058013001e))) (q (q (w 0x6400580070011 0x73400b8ec2800f 0x1ea43e0877502e2 0x203c69b8b3b0f56) (w 0x2a340dd80430342 0x4c00185d51902 0x1dd200bc7030016 0x1ea4230801f0056)) (q (w 0xa1c1d88e870016 0x24fa00bc00b002e 0x3ed400b865b069a 0x4c0078009102e) (w 0x203c2214017800e 0x34cc0e6401f8baa 0x1ea43ba8ca302e2 0x1b3c27380e5101e))))) (q (q (q (q (w 0x2364734851b0a42 0x24bc4718031003e 0x2c1d082cd0762 0x33c07f401f8026) (w 0xb3400f88111032 0x640078009002e 0x2c001881d000e 0xf7c004853d1052)) (q (w 0x35b2001c8270016 0x14d440f400782d6 0x494280400b8012 0x20741e988af09fa) (w 0x208c40d88c7002a 0x51c1b98009021a 0x3e415800b0002 0xa45d4800711d5))) (q (q (w 0xf4c00d803909fa 0x208c40d852f103a 0x241b7800b021a 0x4007882b0006) (w 0x3b744294007902e 0x1a1c34283330686 0x263c471893f08ca 0xc34e800910b2)) (q (w 0x1c4788001000e 0x46c017801c800f 0x12a007c6f7001a 0x206c40e80c11f02) (w 0x5c4005852f0102 0x65c71681cb02ce 0xd944088457004a 0x26941d38959065a)))) (q (q (q (w 0x207c411800f04ba 0x3404380030012 0x3752003c001000e 0x20742b386870d0a) (w 0x544c788e3127e 0x207c411864d0742 0x400180071056 0x20ac00280088003)) (q (w 0x205c0108818800b 0x4004882b000a 0x4c39880028003 0x1bec00880018002) (w 0x1ac00980030e62 0xf7c00040038012 0x6 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h14 h28 h44 h47 h52 h58 h59 h63 h64 h76 h108 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2691909 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3897,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1078 21),Z1774,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4121,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1226,(R (R Z1983 u47 47) u167 167),(R u63 Z2811 63)⟩,⟨(R Z562 u76 76),Z1429,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3105⟩,⟨Z921,(R u63 Z1573 63),Z2350,Z3422⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3931 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1128,(R Z1814 u97 97),Z2675⟩,⟨Z404,(R u121 Z1277 121),Z2019,Z2863⟩,⟨(R u14 Z685 14),(R u85 Z1482 85),(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),(R (R Z3182 u64 64) u190 190)⟩,⟨Z945,(R (R Z1627 u28 28) u160 160),Z2415,Z3517⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4027,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1170 85),(R u108 Z1862 108),Z2692⟩,⟨Z459,Z1331,Z2045,Z2908⟩,⟨Z775,(R u14 Z1514 14),(R u108 Z2266 108),(R u63 Z3226 63)⟩,⟨(R Z983 u81 81),Z1654,(R u108 Z2467 108),Z3641⟩⟩,⟨⟨⟨Z151,Z4068,Z151,Z151⟩,Z1202,(R Z1931 u166 166),(R Z2777 u53 53)⟩,⟨Z528,Z1373,(R u57 Z2070 57),(R u121 Z2940 121)⟩,⟨Z823,(R Z1550 u78 78),Z2330,(R Z3313 u127 127)⟩,⟨Z1035,(R Z1735 u33 33),Z2560,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3906,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1085 21),(R Z1787 u33 33),Z2626⟩,⟨⟨Z335,Z4131,Z335,Z335⟩,Z1232,(R u101 Z1988 101),(R u63 Z2823 63)⟩,⟨Z660,Z1438,(R u108 Z2147 108),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z925,Z1584,Z2366,Z3428⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3937 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1133 21),Z1825,Z2679⟩,⟨(R u1 Z417 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2024,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R (R u14 Z696 14) u142 142),(R u85 Z1493 85),(R u108 Z2205 108),Z3188⟩,⟨(R Z957 u17 17),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2429 u127 127),Z3524⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4038,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1187,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2699⟩,⟨(R u14 Z476 14),(R Z1339 u122 122),Z2051,(R u57 Z2923 57)⟩,⟨(R u14 Z781 14),Z1518,(R u108 (R Z2275 u76 76) 108),(R (R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨Z990,Z1658,(R u108 Z2474 108),Z3649⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4072,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1214,(R u101 Z1936 101),Z2792⟩,⟨Z532,Z1384,(R u121 Z2093 121),(R u121 Z2944 121)⟩,⟨Z894,(R u63 Z1557 63),(R u14 Z2336 14),Z3318⟩,⟨Z1039,Z1753,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3810⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3919 u12 12) u76 76),Z35,Z35⟩,(R u85 Z1105 85),Z1798,Z2639⟩,⟨⟨(R Z349 u69 69),Z4141,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1245 57),(R u101 Z1998 101),Z2839⟩,⟨(R (R Z668 u69 69) u78 78),(R Z1446 u76 76),(R u108 Z2158 108),(R u121 Z3150 121)⟩,⟨(R Z930 u81 81),Z1596,(R Z2377 u78 78),Z3491⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3969,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1156 85),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2683⟩,⟨(R u65 Z437 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2029,Z2886⟩,⟨Z736,(R u14 Z1503 14),(R u108 Z2251 108),Z3199⟩,⟨Z968,Z1640,Z2435,Z3608⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4050,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1193,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2766⟩,⟨Z495,Z1358,Z2055,(R u57 Z2927 57)⟩,⟨(R u14 Z791 14),Z1530,(R u101 Z2307 101),Z3304⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1725,Z2485,Z3665⟩⟩,⟨⟨⟨Z179,Z4103,Z179,Z179⟩,Z1218,(R u101 Z1941 101),Z2796⟩,⟨Z551,Z1391,(R u121 Z2106 121),(R u121 Z3029 121)⟩,⟨Z899,(R u63 Z1562 63),(R u14 Z2342 14),Z3322⟩,⟨(R u21 Z1046 21),Z1758,(R Z2588 u122 122),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z3925 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1109 85),Z1809,Z2644⟩,⟨⟨Z400,Z4152,Z400,Z400⟩,(R u121 Z1265 121),Z2011,(R (R Z2856 u117 117) u127 127)⟩,⟨(R u14 Z678 14),(R u21 Z1462 21),Z2185,Z3178⟩,⟨Z941,Z1606,(R Z2381 u78 78),Z3500⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4022,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1166 85),Z1851,Z2688⟩,⟨(R u65 Z447 65),Z1320,Z2034,Z2898⟩,⟨Z771,(R u14 Z1510 14),(R u108 Z2257 108),(R Z3206 u122 122)⟩,⟨Z972,Z1646,(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3613⟩⟩,⟨⟨⟨Z139,Z4057,Z139,Z139⟩,Z1197,(R u37 Z1908 37),Z2770⟩,⟨(R (R Z511 u76 76) u78 78),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2059,(R u121 Z2936 121)⟩,⟨(R Z802 u12 12),Z1541,(R u101 Z2320 101),Z3308⟩,⟨Z1026,Z1729,(R u121 Z2516 121),Z3689⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4112,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1222,(R u37 Z1961 37),(R Z2802 u117 117)⟩,⟨Z557,Z1422,Z2124,(R Z3050 u127 127)⟩,⟨(R Z904 u17 17),(R u63 Z1569 63),Z2346,Z3327⟩,⟨(R u85 Z1066 85),Z1765,(R Z2593 u122 122),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3900,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1080 21),Z1775,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4122,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1228,(R u101 Z1985 101),Z2813⟩,⟨Z618,Z1431,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z922,Z1574,Z2356,Z3424⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3932 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1129,(R Z1817 u97 97),Z2676⟩,⟨Z405,(R Z1282 u81 81),Z2020,Z2869⟩,⟨(R u14 Z687 14),(R u85 Z1487 85),(R u108 Z2198 108),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z946,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2417,Z3519⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4030,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1171 85),Z1867,Z2696⟩,⟨(R u14 Z465 14),(R Z1336 u122 122),Z2046,Z2909⟩,⟨Z776,Z1515,(R u108 (R Z2271 u76 76) 108),(R (R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨(R Z985 u81 81),Z1655,(R u108 Z2468 108),Z3642⟩⟩,⟨⟨⟨Z153,Z4069,Z153,Z153⟩,Z1203,(R u101 Z1932 101),(R Z2778 u53 53)⟩,⟨Z529,Z1375,(R u57 Z2074 57),(R u121 Z2941 121)⟩,⟨(R (R Z825 u76 76) u78 78),(R Z1552 u78 78),Z2332,(R Z3314 u127 127)⟩,⟨Z1036,(R Z1737 u33 33),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3907,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1086 21),(R Z1788 u33 33),Z2627⟩,⟨⟨Z336,Z4133,Z336,Z336⟩,Z1235,(R u101 Z1995 101),(R u63 Z2824 63)⟩,⟨Z663,(R Z1441 u76 76),Z2152,(R u63 (R u57 Z3118 57) 63)⟩,⟨Z926,Z1585,Z2367,Z3430⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3938 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1140 21),Z1831,Z2680⟩,⟨(R u1 Z420 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2025,(R (R Z2883 u64 64) u184 184)⟩,⟨Z724,Z1496,Z2211,Z3192⟩,⟨(R Z959 u17 17),Z1633,(R Z2431 u127 127),Z3525⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4042,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1188,(R u101 Z1889 101),Z2753⟩,⟨(R u14 Z477 14),(R Z1340 u122 122),Z2052,(R u57 Z2924 57)⟩,⟨Z785,(R u14 Z1519 14),(R u37 Z2281 37),Z3301⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1712,(R u108 Z2478 108),Z3651⟩⟩,⟨⟨⟨Z173,Z4075,Z173,Z173⟩,Z1215,(R u101 Z1937 101),Z2793⟩,⟨(R Z533 u12 12),Z1388,(R u121 Z2096 121),(R (R u121 Z2945 121) u122 122)⟩,⟨Z896,Z1558,(R u14 Z2339 14),Z3319⟩,⟨Z1040,Z1754,Z2580,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z3922 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1106 85),Z1799,Z2641⟩,⟨⟨(R Z352 u69 69),Z4144,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u57 Z1248 57),(R u101 Z1999 101),Z2842⟩,⟨(R (R Z669 u69 69) u78 78),Z1447,Z2161,(R (R Z3155 u117 117) u127 127)⟩,⟨(R Z932 u81 81),(R Z1601 u127 127),(R Z2378 u78 78),Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3971,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1157 85),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2684⟩,⟨(R u65 Z440 65),Z1316,Z2030,Z2888⟩,⟨(R (R Z748 u47 47) u143 143),Z1504,(R u108 Z2252 108),Z3200⟩,⟨Z969,Z1641,Z2450,Z3610⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4054,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1194,Z1905,Z2767⟩,⟨Z505,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2056,(R u57 Z2928 57)⟩,⟨(R u14 Z792 14),Z1533,(R u101 Z2310 101),Z3305⟩,⟨Z1017,Z1726,Z2488,Z3666⟩⟩,⟨⟨⟨Z180,Z4106,Z180,Z180⟩,Z1219,Z1957,Z2797⟩,⟨Z554,Z1392,(R u121 Z2109 121),(R u121 Z3039 121)⟩,⟨Z900,(R u63 Z1563 63),Z2343,Z3323⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z1760 u97 97),(R Z2589 u122 122),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z3928 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1110 85),Z1810,Z2645⟩,⟨⟨Z401,Z4162,Z401,Z401⟩,(R u121 Z1268 121),Z2016,(R (R Z2858 u117 117) u127 127)⟩,⟨(R u14 Z682 14),(R Z1470 u157 157),(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z942,Z1608,Z2409,Z3501⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4023,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1167 85),(R u108 Z1853 108),Z2689⟩,⟨(R u65 Z449 65),Z1325,Z2035,Z2901⟩,⟨Z772,Z1511,(R u108 Z2260 108),(R Z3207 u122 122)⟩,⟨Z980,Z1648,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3632⟩⟩,⟨⟨⟨Z141,Z4061,Z141,Z141⟩,Z1199,(R u37 Z1910 37),Z2771⟩,⟨Z512,Z1369,Z2060,(R u121 Z2937 121)⟩,⟨Z811,Z1544,(R u101 Z2322 101),Z3309⟩,⟨Z1029,Z1730,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3690⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4115,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1223,(R u37 Z1970 37),(R Z2803 u117 117)⟩,⟨Z558,Z1424,Z2135,Z3052⟩,⟨(R Z906 u17 17),Z1570,(R u14 Z2347 14),Z3328⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1770,Z2594,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3901,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1081 21),Z1782,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z331,Z4124,Z331,Z331⟩,Z1230,(R u101 Z1986 101),(R u63 Z2814 63)⟩,⟨(R u14 Z622 14),Z1433,(R u108 Z2144 108),(R u57 Z3111 57)⟩,⟨Z923,Z1580,Z2358,Z3425⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3933 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1130 21),Z1818,Z2677⟩,⟨Z406,Z1288,Z2022,Z2875⟩,⟨(R u14 Z690 14),(R u85 Z1488 85),(R u108 Z2200 108),Z3186⟩,⟨Z954,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2421,Z3521⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4032,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1180,(R u37 Z1873 37),Z2697⟩,⟨(R u14 Z466 14),(R Z1337 u122 122),Z2047,Z2910⟩,⟨Z777,(R u14 Z1516 14),(R u108 (R Z2273 u76 76) 108),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z988 u81 81),Z1656,(R u108 Z2472 108),Z3644⟩⟩,⟨⟨⟨Z157,Z4070,Z157,Z157⟩,Z1206,(R u101 Z1933 101),Z2790⟩,⟨Z530,Z1378,(R u57 Z2076 57),(R u121 Z2942 121)⟩,⟨(R (R Z826 u76 76) u78 78),Z1553,(R u14 Z2333 14),(R Z3315 u127 127)⟩,⟨Z1037,Z1750,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3910,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1103 85),(R Z1791 u33 33),Z2630⟩,⟨⟨Z343,Z4134,Z343,Z343⟩,(R u57 Z1239 57),(R u101 Z1996 101),(R Z2829 u53 53)⟩,⟨(R (R Z665 u69 69) u78 78),(R Z1444 u76 76),(R u108 Z2154 108),(R u121 Z3137 121)⟩,⟨Z927,Z1587,Z2369,Z3470⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3963,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1142 21),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2681⟩,⟨(R u1 Z421 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2026,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z727,Z1500,Z2222,Z3193⟩,⟨(R Z962 u17 17),Z1635,(R Z2433 u127 127),Z3545⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4043,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1189,(R u101 Z1891 101),Z2764⟩,⟨(R u14 Z478 14),Z1341,Z2053,(R u57 Z2925 57)⟩,⟨Z786,(R u14 Z1520 14),(R u37 Z2284 37),Z3302⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1723,(R u108 Z2479 108),Z3661⟩⟩,⟨⟨⟨Z174,Z4076,Z174,Z174⟩,Z1216,(R u101 Z1938 101),Z2794⟩,⟨(R Z534 u12 12),Z1389,(R u121 Z2100 121),(R u121 Z3027 121)⟩,⟨Z897,Z1559,Z2340,Z3320⟩,⟨Z1041,Z1755,Z2583,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z3923 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1107 85),Z1801,Z2642⟩,⟨⟨Z353,Z4146,Z353,Z353⟩,(R u57 Z1251 57),(R u101 Z2000 101),Z2851⟩,⟨(R u14 Z672 14),(R u21 Z1449 21),(R Z2168 u122 122),Z3158⟩,⟨(R Z934 u81 81),(R Z1603 u127 127),(R Z2379 u78 78),Z3496⟩⟩,⟨⟨⟨Z87,Z4018,Z87,Z87⟩,(R u85 Z1158 85),Z1845,Z2685⟩,⟨(R u65 Z441 65),Z1317,Z2031,Z2894⟩,⟨Z755,(R u14 Z1506 14),(R u108 Z2254 108),Z3204⟩,⟨Z970,Z1642,(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3611⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4055,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1195,(R u37 Z1906 37),Z2768⟩,⟨(R (R Z507 u76 76) u78 78),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2057,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u14 Z793 14),Z1537,(R u101 Z2311 101),Z3306⟩,⟨Z1018,Z1727,(R u57 Z2490 57),Z3668⟩⟩,⟨⟨⟨Z183,Z4110,Z183,Z183⟩,Z1220,Z1958,Z2798⟩,⟨Z555,Z1393,(R Z2112 u97 97),(R u121 Z3040 121)⟩,⟨Z901,Z1565,(R u14 Z2344 14),Z3325⟩,⟨(R u85 Z1060 85),(R Z1761 u97 97),(R Z2591 u122 122),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z3929 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1111 85),Z1811,Z2646⟩,⟨⟨Z402,Z4163,Z402,Z402⟩,(R u121 Z1271 121),Z2017,Z2859⟩,⟨(R u14 Z683 14),(R u85 Z1475 85),(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z943,Z1609,Z2412,Z3505⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4024,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1168 85),(R u108 Z1855 108),Z2690⟩,⟨(R u65 Z450 65),Z1326,Z2043,Z2906⟩,⟨Z773,(R u14 Z1512 14),(R u108 Z2261 108),(R Z3209 u122 122)⟩,⟨Z981,Z1650,(R u108 Z2462 108),Z3635⟩⟩,⟨⟨⟨Z147,Z4063,Z147,Z147⟩,Z1200,(R u37 Z1911 37),Z2773⟩,⟨Z524,Z1370,Z2064,(R u121 Z2938 121)⟩,⟨Z812,(R Z1547 u78 78),Z2325,Z3310⟩,⟨Z1030,Z1732,Z2541,Z3696⟩⟩,⟨⟨⟨(R u14 Z262 14),Z4117,(R u14 Z262 14),(R u14 Z262 14)⟩,Z1224,(R u37 Z1971 37),(R Z2804 u117 117)⟩,⟨(R Z559 u76 76),Z1425,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u108 Z3097 108)⟩,⟨(R Z908 u17 17),(R u63 Z1571 63),(R u14 Z2348 14),Z3352⟩,⟨Z1076,Z1771,Z2606,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3903,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1083 21),Z1785,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z334,Z4126,Z334,Z334⟩,Z1231,(R u101 Z1987 101),(R u63 Z2815 63)⟩,⟨Z657,Z1435,(R u108 Z2145 108),(R u57 Z3112 57)⟩,⟨Z924,Z1582,Z2361,Z3427⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3936 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1131 21),Z1822,Z2678⟩,⟨(R u1 Z408 1),Z1305,Z2023,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R (R u14 Z692 14) u142 142),(R u85 Z1490 85),(R u108 Z2201 108),Z3187⟩,⟨Z956,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2426,Z3522⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4035,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1182,(R u37 Z1879 37),Z2698⟩,⟨Z469,(R Z1338 u122 122),Z2049,Z2911⟩,⟨(R u14 Z780 14),(R u14 Z1517 14),(R u108 (R Z2274 u76 76) 108),(R (R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨Z989,Z1657,(R u108 Z2473 108),Z3645⟩⟩,⟨⟨⟨Z160,Z4071,Z160,Z160⟩,Z1213,(R u101 Z1934 101),Z2791⟩,⟨Z531,Z1381,(R u57 Z2080 57),(R u121 Z2943 121)⟩,⟨Z883,Z1554,Z2335,Z3317⟩,⟨Z1038,Z1752,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3774⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3914,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1104 85),Z1797,Z2636⟩,⟨⟨(R Z348 u69 69),Z4139,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u57 Z1242 57),(R u101 Z1997 101),Z2838⟩,⟨(R (R Z666 u69 69) u78 78),(R Z1445 u76 76),(R u108 Z2156 108),(R u121 Z3138 121)⟩,⟨Z929,Z1591,Z2372,Z3488⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3964,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1144 21),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2682⟩,⟨(R u65 Z434 65),(R (R Z1313 u58 58) u154 154),Z2028,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z730,Z1501,(R u108 Z2250 108),Z3198⟩,⟨Z967,Z1637,(R Z2434 u127 127),Z3560⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4046,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1191,(R u101 Z1895 101),Z2765⟩,⟨Z479,Z1353,Z2054,(R u57 Z2926 57)⟩,⟨Z787,Z1527,(R (R Z2299 u47 47) u173 173),Z3303⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1724,(R u108 Z2480 108),Z3663⟩⟩,⟨⟨⟨Z177,Z4077,Z177,Z177⟩,Z1217,(R u101 Z1939 101),Z2795⟩,⟨Z550,Z1390,(R u121 Z2102 121),(R u121 Z3028 121)⟩,⟨Z898,(R u63 Z1560 63),Z2341,Z3321⟩,⟨(R u21 Z1044 21),Z1757,Z2586,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z3924 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1108 85),Z1808,Z2643⟩,⟨⟨Z371,Z4151,Z371,Z371⟩,(R Z1256 u17 17),Z2009,(R (R Z2853 u117 117) u127 127)⟩,⟨(R u14 Z674 14),(R u21 Z1458 21),Z2170,Z3166⟩,⟨Z936,(R Z1605 u127 127),(R Z2380 u78 78),Z3498⟩⟩,⟨⟨⟨Z88,Z4019,Z88,Z88⟩,(R u85 Z1159 85),(R u108 Z1846 108),Z2686⟩,⟨(R u65 Z443 65),Z1319,Z2033,Z2897⟩,⟨Z768,Z1507,(R u108 Z2255 108),(R Z3205 u122 122)⟩,⟨Z971,Z1643,(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3612⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4056,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1196,(R u37 Z1907 37),Z2769⟩,⟨(R (R Z508 u76 76) u78 78),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2058,(R u121 Z2935 121)⟩,⟨Z797,Z1539,(R u101 Z2316 101),Z3307⟩,⟨Z1024,Z1728,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3670⟩⟩,⟨⟨⟨Z186,Z4111,Z186,Z186⟩,Z1221,(R u37 Z1959 37),Z2799⟩,⟨Z556,Z1421,Z2117,(R u121 Z3041 121)⟩,⟨Z903,(R u63 Z1566 63),(R u14 Z2345 14),Z3326⟩,⟨(R u85 Z1062 85),(R Z1763 u97 97),(R Z2592 u122 122),Z3825⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),(R (R Z3930 u12 12) u76 76),(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1112 85),(R Z1813 u97 97),Z2674⟩,⟨Z403,(R u121 Z1274 121),Z2018,Z2862⟩,⟨(R u14 Z684 14),(R u85 Z1481 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z944,Z1620,Z2413,Z3506⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4025,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1169 85),(R u108 Z1859 108),Z2691⟩,⟨Z455,Z1328,Z2044,Z2907⟩,⟨Z774,Z1513,(R u108 Z2263 108),(R Z3210 u122 122)⟩,⟨Z982,Z1653,(R u108 Z2466 108),Z3639⟩⟩,⟨⟨⟨Z148,Z4067,Z148,Z148⟩,Z1201,(R u37 Z1913 37),(R Z2776 u53 53)⟩,⟨Z525,Z1372,(R u57 Z2067 57),(R u121 Z2939 121)⟩,⟨Z813,(R Z1549 u78 78),Z2329,(R Z3312 u127 127)⟩,⟨Z1033,(R Z1734 u33 33),Z2547,Z3746⟩⟩,⟨⟨⟨(R u14 Z264 14),Z4120,(R u14 Z264 14),(R u14 Z264 14)⟩,Z1225,(R u37 Z1974 37),Z2806⟩,⟨(R Z560 u76 76),Z1427,(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3100 u122 122)⟩,⟨Z920,(R u63 Z1572 63),(R u14 Z2349 14),Z3359⟩,⟨(R u21 Z1077 21),Z1773,Z2613,(R (R Z3895 u12 12) u76 76)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
