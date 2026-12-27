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
private def s2691904 : Store4 := (node (node (node (node (node (lf 57349) (lf 106115557187765) (lf 1135037413527748780) (lf 57349)) (node (lf 30238650327059) (lf 127008023060679) (lf 141304224686305) (lf 30238650327059)) (node (lf 56627600613383) (lf 5839151123) (lf 3309923) (lf 56627600613383)) (node (lf 106114751783081) (lf 6376087583) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 13221568645) (lf 96111964126363120197550110) (lf 62129789829200) (lf 13221568645)) (node (lf 119857371898002) (lf 181425459019852) (lf 3227927) (lf 119857371898002)) (node (lf 22542538801160) (lf 47834259308566) (lf 1490998) (lf 22542538801160)) (node (lf 29140480991253) (lf 9445746397716005126304) (lf 29140480991253) (lf 29140480991253))) (node (node (lf 40134925950981) (lf 106115557105825) (lf 2072825) (lf 40134925950981)) (node (lf 4362346527) (lf 5436465223) (lf 3260715) (lf 4362346527)) (node (lf 4094042157) (lf 8255168603) (lf 138552693194836) (lf 4094042157)) (node (lf 101717107859607) (lf 60480052543558) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 3422740499) (lf 55531042021381) (lf 68727732019293) (lf 3422740499)) (node (lf 55528088969221) (lf 53331750395921) (lf 3227975) (lf 55528088969221)) (node (lf 11879702695) (lf 6510321741) (lf 11879702695) (lf 11879702695)) (node (lf 104466222637210) (lf 62129722662989) (lf 104466222637210) (lf 104466222637210)))) (node (node (node (lf 1204357) (lf 139101174472877) (lf 7584210991) (lf 1204357)) (node (lf 47830836371463) (lf 963883583378350214) (lf 3162371) (lf 47830836371463)) (node (lf 10847144907794660253702) (lf 51132995510293) (lf 3309933) (lf 10847144907794660253702)) (node (lf 106114751766673) (lf 6375989279) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 1543577607) (lf 106115691372703) (lf 132507192107185) (lf 1543577607)) (node (lf 4093911061) (lf 1679437) (lf 3178789) (lf 4093911061)) (node (lf 6789194545579406164104) (lf 15101255893) (lf 1753174) (lf 6789194545579406164104)) (node (lf 29140413874196) (lf 59930162520101) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 110512261177481) (lf 9445602264933595480224) (lf 2072789) (lf 110512261177481)) (node (lf 4362346513) (lf 7449731143) (lf 3326257) (lf 4362346513)) (node (lf 7315234853) (lf 14967070875) (lf 7315234853) (lf 7315234853)) (node (lf 101167352037526) (lf 130857454854342) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 84672462880915) (lf 1026937276964864197) (lf 68727664771132) (lf 84672462880915)) (node (lf 10773348923201055662084) (lf 101553901350691461298487312) (lf 3244363) (lf 10773348923201055662084)) (node (lf 16040452263) (lf 8389369941) (lf 16040452263) (lf 16040452263)) (node (lf 4094124085) (lf 62129722466349) (lf 4094124085) (lf 4094124085)))) (node (node (node (lf 2483101701) (lf 4362592311) (lf 132507192058063) (lf 2483101701)) (node (lf 10256777031044682629126) (lf 44535120453641) (lf 3252619) (lf 10256777031044682629126)) (node (lf 127005875314855) (lf 50583239688212) (lf 3342703) (lf 127005875314855)) (node (lf 132504104607889) (lf 1008928926708908190) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 4765048839) (lf 860289795624386718) (lf 9445818463007429755056) (lf 4765048839)) (node (lf 1302559) (lf 6241755205) (lf 3326245) (lf 1302559)) (node (lf 385069) (lf 15101239497) (lf 1966192) (lf 385069)) (node (lf 34638307680279) (lf 55531914428452) (lf 34638307680279) (lf 34638307680279))) (node (node (lf 112159850864772) (lf 46734412161093) (lf 1745077) (lf 112159850864772)) (node (lf 123708011454623) (lf 4058707078566841466894) (lf 3211583) (lf 123708011454623)) (node (lf 8707709976289488437388) (lf 68725987057755) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 106115288719529) (lf 128108608659625) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 46732801122323) (lf 56630687899719) (lf 1153060608667254972) (lf 46732801122323)) (node (lf 125905424130181) (lf 123709085524113) (lf 3178833) (lf 125905424130181)) (node (lf 35737416605737) (lf 1008927827197329612) (lf 35737416605737) (lf 35737416605737)) (node (lf 4362575925) (lf 13429788193594314162220) (lf 4362575925) (lf 4362575925)))) (node (node (node (lf 4630683653) (lf 4228341791) (lf 131407076245678) (lf 4630683653)) (node (lf 10404369013426501148690) (lf 43985364631560) (lf 3350935) (lf 10404369013426501148690)) (node (lf 1384489) (lf 47834326425623) (lf 1179664) (lf 1384489)) (node (lf 3959873587) (lf 53332622934048) (lf 3959873587) (lf 3959873587))) (node (node (lf 13356032135) (lf 35738289045536) (lf 811091) (lf 13356032135)) (node (lf 122606352326811) (lf 14832738501) (lf 3326247) (lf 122606352326811)) (node (lf 1532077) (lf 136354475966664) (lf 109964048269376) (lf 1532077)) (node (lf 30239925518358) (lf 61029808365639) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 927837190414786694) (lf 46734143692805) (lf 8389615675) (lf 927837190414786694)) (node (lf 29140078370853) (lf 62127843434569) (lf 3178821) (lf 29140078370853)) (node (lf 7449485359) (lf 8389369947) (lf 7449485359) (lf 7449485359)) (node (lf 4094124083) (lf 132506789159081) (lf 4094124083) (lf 4094124083))) (node (node (lf 46732801122309) (lf 56630687883271) (lf 8188182622) (lf 46732801122309)) (node (lf 30239724216359) (lf 5839167571) (lf 3293535) (lf 30239724216359)) (node (lf 62126769446953) (lf 6510338135) (lf 62126769446953) (lf 62126769446953)) (node (lf 4094074925) (lf 139104396091565) (lf 4094074925) (lf 4094074925))))) (node (node (node (node (lf 155655) (lf 139101174472891) (lf 1957999) (lf 155655)) (node (lf 47830836371475) (lf 127007083520135) (lf 141304224686273) (lf 47830836371475)) (node (lf 56628540203047) (lf 12470404365078758055954) (lf 3342691) (lf 56628540203047)) (node (lf 106114751783057) (lf 6376054863) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 11074117765) (lf 106115691405495) (lf 62129789829168) (lf 11074117765)) (node (lf 119859250970779) (lf 1794253) (lf 3277079) (lf 119859250970779)) (node (lf 26391030841352) (lf 51682885550102) (lf 1572928) (lf 26391030841352)) (node (lf 33538661720085) (lf 6913040483) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 40134926016521) (lf 7121298999747529801888) (lf 2040021) (lf 40134926016521)) (node (lf 6509830175) (lf 6376005711) (lf 3309867) (lf 6509830175)) (node (lf 7315267629) (lf 4501428942933745877018) (lf 138553766936676) (lf 7315267629)) (node (lf 855785096552431766) (lf 60480052543526) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 5570224147) (lf 11953868503918762827780) (lf 68726792364093) (lf 5570224147)) (node (lf 55528894341157) (lf 62127843385361) (lf 3293511) (lf 55528894341157)) (node (lf 16040468655) (lf 8389402717) (lf 16040468655) (lf 16040468655)) (node (lf 1548349) (lf 62129722662957) (lf 1548349) (lf 1548349)))) (node (node (node (lf 1204359) (lf 1564735) (lf 7449927759) (lf 1204359)) (node (lf 47832447049751) (lf 1035941177416278150) (lf 3187075) (lf 47832447049751)) (node (lf 10847144912193109417990) (lf 50583239802948) (lf 3342701) (lf 10847144912193109417990)) (node (lf 132504104607917) (lf 105784551419033653416149022) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 4764803079) (lf 106115691307167) (lf 9445818464107210014896) (lf 4764803079)) (node (lf 6241394709) (lf 5436448837) (lf 3227941) (lf 6241394709)) (node (lf 8560118009301034123428) (lf 14430150857) (lf 1835104) (lf 8560118009301034123428)) (node (lf 32988905898004) (lf 59930162274341) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 900812294115631238) (lf 9445602264933327044768) (lf 2072757) (lf 900812294115631238)) (node (lf 6509830161) (lf 5302181903) (lf 3277107) (lf 6509830161)) (node (lf 7315365933) (lf 122060556427418) (lf 7315365933) (lf 7315365933)) (node (lf 104465886920854) (lf 130857454854310) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 1220629) (lf 1630279) (lf 563017030879117372) (lf 1220629)) (node (lf 10773348927599370608644) (lf 132505178595529) (lf 3260747) (lf 10773348927599370608644)) (node (lf 35737416622121) (lf 8389369933) (lf 35737416622121) (lf 35737416622121)) (node (lf 68723570860085) (lf 68726792429645) (lf 68723570860085) (lf 68723570860085)))) (node (node (node (lf 4630585349) (lf 4362592303) (lf 132507192058031) (lf 4630585349)) (node (lf 118209782145171) (lf 44535120437257) (lf 3260675) (lf 118209782145171)) (node (lf 127005875364007) (lf 1761367) (lf 3252619) (lf 127005875364007)) (node (lf 3691421747) (lf 1843297) (lf 3691421747) (lf 3691421747))) (node (node (lf 11208351879) (lf 1581121) (lf 1007715) (lf 11208351879)) (node (lf 34636831121435) (lf 7315497029) (lf 3211559) (lf 34636831121435)) (node (lf 483373) (lf 16711950549) (lf 2031736) (lf 483373)) (node (lf 34638307581975) (lf 59380406452260) (lf 34638307581975) (lf 34638307581975))) (node (node (lf 112161729937549) (lf 55530505183301) (lf 2039929) (lf 112161729937549)) (node (lf 123708011454609) (lf 16040714439) (lf 3277119) (lf 123708011454609)) (node (lf 1433647) (lf 6510321755) (lf 1433647) (lf 1433647)) (node (lf 106115288703145) (lf 132506789404873) (lf 106115288703145) (lf 106115288703145))) (node (node (lf 3556941829) (lf 47833655336967) (lf 8255299679) (lf 3556941829)) (node (lf 1026919682631073957) (lf 132505178546321) (lf 3211601) (lf 1026919682631073957)) (node (lf 26941055115281) (lf 1826911) (lf 26941055115281) (lf 26941055115281)) (node (lf 68723839311925) (lf 13429788191944442740780) (lf 68723839311925) (lf 68723839311925)))) (node (node (node (lf 4630814725) (lf 4228309039) (lf 1974385) (lf 4630814725)) (node (lf 120409073901723) (lf 43985364615176) (lf 3178761) (lf 120409073901723)) (node (lf 26940786663461) (lf 52232641372183) (lf 1294366) (lf 26940786663461)) (node (lf 3691405331) (lf 53332622835744) (lf 3691405331) (lf 3691405331))) (node (node (lf 1122313) (lf 35738154827808) (lf 811059) (lf 1122313)) (node (lf 8191210140627843072142) (lf 15906480325) (lf 3162411) (lf 8191210140627843072142)) (node (lf 12483674284) (lf 6376104027) (lf 125357211287616) (lf 12483674284)) (node (lf 34088551759894) (lf 61029808365607) (lf 34088551759894) (lf 34088551759894))) (node (node (lf 2951695233922430500872) (lf 55530236715013) (lf 1007707) (lf 2951695233922430500872)) (node (lf 55528357437477) (lf 53331750412305) (lf 3227973) (lf 55528357437477)) (node (lf 4228243495) (lf 68725987057749) (lf 4228243495) (lf 4228243495)) (node (lf 4228341811) (lf 9150666052578913616040) (lf 4228341811) (lf 4228341811))) (node (node (lf 116560313360530) (lf 12027736546106405347334) (lf 8188182590) (lf 116560313360530)) (node (lf 56628003282983) (lf 6107603027) (lf 3318163) (lf 56628003282983)) (node (lf 62125695639569) (lf 6510338127) (lf 62125695639569) (lf 62125695639569)) (node (lf 68723570810925) (lf 132507057627309) (lf 68723570810925) (lf 68723570810925))))) (node (node (node (node (lf 141838207991812) (lf 106115557138605) (lf 7584211047) (lf 141838207991812)) (node (lf 47832446984211) (lf 127008023109831) (lf 141304224555201) (lf 47832446984211)) (node (lf 56628540137479) (lf 1744981) (lf 3178861) (lf 56628540137479)) (node (lf 132504104607919) (lf 52232641437727) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 7231862348606289805445) (lf 106115691405471) (lf 62129789599792) (lf 7231862348606289805445)) (node (lf 4093911067) (lf 1794255) (lf 3326231) (lf 4093911067)) (node (lf 26391030824968) (lf 14430036119) (lf 1638472) (lf 26391030824968)) (node (lf 32988906012708) (lf 194620404039779) (lf 32988906012708) (lf 32988906012708))) (node (node (lf 9740205138888510980100) (lf 9445602264933595545776) (lf 2039989) (lf 9740205138888510980100)) (node (lf 53328528793617) (lf 7449747535) (lf 3326251) (lf 53328528793617)) (node (lf 4094009381) (lf 14967087323) (lf 138553901154406) (lf 4094009381)) (node (lf 104465954168998) (lf 56631426072614) (lf 104465954168998) (lf 104465954168998))) (node (node (lf 3025491222364862709779) (lf 11953940561512800755716) (lf 68727664902236) (lf 3025491222364862709779)) (node (lf 55528894275589) (lf 62128917192721) (lf 3162443) (lf 55528894275589)) (node (lf 12819226791) (lf 68725718556749) (lf 12819226791) (lf 12819226791)) (node (lf 35738222026805) (lf 68727060930637) (lf 35738222026805) (lf 35738222026805)))) (node (node (node (lf 9798992004) (lf 4362592315) (lf 7449927727) (lf 9798992004)) (node (lf 47832446984199) (lf 1646665) (lf 3195139) (lf 47832446984199)) (node (lf 100617059377319) (lf 50583239802900) (lf 3211631) (lf 100617059377319)) (node (lf 106114751733905) (lf 123710025195735) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 2617434119) (lf 105015911309471) (lf 8892402629997261095088) (lf 2617434119)) (node (lf 6241624085) (lf 6241787981) (lf 3260709) (lf 6241624085)) (node (lf 8560118009301034123400) (lf 15101255881) (lf 1867876) (lf 8560118009301034123400)) (node (lf 846777897163456660) (lf 59380406698052) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 900812294115631236) (lf 9445602263833815416992) (lf 1876181) (lf 900812294115631236)) (node (lf 6510092321) (lf 7449862223) (lf 3309875) (lf 6510092321)) (node (lf 15906250925) (lf 1810525) (lf 15906250925) (lf 15906250925)) (node (lf 106115288719541) (lf 1071984270166769830) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 3556941843) (lf 47834058006599) (lf 563017030879117372) (lf 3556941843)) (node (lf 95119098552453) (lf 132505178579145) (lf 3293515) (lf 95119098552453)) (node (lf 26941189333009) (lf 139103322218715) (lf 26941189333009) (lf 26941189333009)) (node (lf 8389107771) (lf 68726792429613) (lf 8389107771) (lf 8389107771)))) (node (node (node (lf 4630618117) (lf 4362592287) (lf 131407143362735) (lf 4630618117)) (node (lf 118209782210711) (lf 43985364631620) (lf 3293443) (lf 118209782210711)) (node (lf 127005875298439) (lf 52232641470535) (lf 3187075) (lf 127005875298439)) (node (lf 3959857203) (lf 53332690051105) (lf 3959857203) (lf 3959857203))) (node (node (lf 11208417415) (lf 35738289143856) (lf 1007699) (lf 11208417415)) (node (lf 34636696870935) (lf 7315628109) (lf 3227943) (lf 34636696870935)) (node (lf 163831125229612) (lf 16711950537) (lf 2064508) (lf 163831125229612)) (node (lf 34088551858214) (lf 1062977070777794724) (lf 34088551858214) (lf 34088551858214))) (node (node (lf 9961593105864873598982) (lf 42336097181701) (lf 1024123) (lf 9961593105864873598982)) (node (lf 123156108132496) (lf 1712209) (lf 3309887) (lf 123156108132496)) (node (lf 3288719399) (lf 68725718605909) (lf 3288719399) (lf 3288719399)) (node (lf 1116998273120764072) (lf 132506789404841) (lf 1116998273120764072) (lf 1116998273120764072))) (node (node (lf 5704425477) (lf 56629748359175) (lf 8255168575) (lf 5704425477)) (node (lf 1026919682631049348) (lf 132506252353681) (lf 3227987) (lf 1026919682631049348)) (node (lf 62125695672361) (lf 6510338139) (lf 62125695672361) (lf 62125695672361)) (node (lf 68723839311917) (lf 139104396091621) (lf 68723839311917) (lf 68723839311917)))) (node (node (node (lf 9463472261) (lf 4228309023) (lf 62129856946257) (lf 9463472261)) (node (lf 120409073868947) (lf 14027399305) (lf 3211535) (lf 120409073868947)) (node (lf 26940786663433) (lf 51682885648454) (lf 1376296) (lf 26940786663433)) (node (lf 11289668611578937106450) (lf 53332488618016) (lf 11289668611578937106450) (lf 11289668611578937106450))) (node (node (lf 22541129293831) (lf 106115691421857) (lf 679987) (lf 22541129293831)) (node (lf 8191210140077751713934) (lf 14832738445) (lf 3195179) (lf 8191210140077751713934)) (node (lf 1417261) (lf 8255152219) (lf 126456722931776) (lf 1417261)) (node (lf 105015777091751) (lf 56631493189671) (lf 105015777091751) (lf 105015777091751))) (node (node (lf 1543675923) (lf 55531042086981) (lf 1007675) (lf 1543675923)) (node (lf 29139809902597) (lf 53331750395977) (lf 3293509) (lf 29139809902597)) (node (lf 7449468967) (lf 6510321749) (lf 7449468967) (lf 7449468967)) (node (lf 12685107355) (lf 1941613) (lf 12685107355) (lf 12685107355))) (node (node (lf 116560313360516) (lf 118211393167559) (lf 8188051518) (lf 116560313360516)) (node (lf 30239321546759) (lf 5704933395) (lf 3162467) (lf 30239321546759)) (node (lf 91882494582086001678942224) (lf 6510338079) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8389107765) (lf 139104127590573) (lf 8389107765) (lf 8389107765))))) (node (node (node (node (lf 1106053) (lf 139101174472885) (lf 7584211023) (lf 1106053)) (node (lf 30238650327047) (lf 127008023044231) (lf 141303419248833) (lf 30238650327047)) (node (lf 10846928735012546469894) (lf 51132995624981) (lf 3244397) (lf 10846928735012546469894)) (node (lf 106114751766697) (lf 6376054815) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 1105927) (lf 106115691372719) (lf 62129655382064) (lf 1105927)) (node (lf 6241624091) (lf 14631420108) (lf 3277083) (lf 6241624091)) (node (lf 101716168319113) (lf 122060220711062) (lf 1736788) (lf 101716168319113)) (node (lf 32988906012692) (lf 59930162520133) (lf 32988906012692) (lf 32988906012692))) (node (node (lf 110512261111941) (lf 9445602264933595545760) (lf 2072805) (lf 110512261111941)) (node (lf 53330676293663) (lf 6375989319) (lf 3178801) (lf 53330676293663)) (node (lf 3020201997) (lf 14832853147) (lf 3020201997) (lf 3020201997)) (node (lf 104465954168982) (lf 60480052314150) (lf 104465954168982) (lf 104465954168982))) (node (node (lf 10403111059) (lf 11953940565911115702276) (lf 68727664902204) (lf 10403111059)) (node (lf 10773132750418941878276) (lf 101553901283135817486237712) (lf 3195211) (lf 10773132750418941878276)) (node (lf 11745419407) (lf 6241820749) (lf 11745419407) (lf 11745419407)) (node (lf 68723839311931) (lf 68727060930605) (lf 68723839311931) (lf 68723839311931)))) (node (node (node (lf 1409359877) (lf 35738356211759) (lf 13503521126143398363182) (lf 1409359877)) (node (lf 10256632915856606773254) (lf 40136939708425) (lf 3227907) (lf 10256632915856606773254)) (node (lf 100616656707719) (lf 46734747664404) (lf 3285391) (lf 100616656707719)) (node (lf 132504104607913) (lf 122609976598687) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 4764917767) (lf 105015642808479) (lf 9445818464106941382832) (lf 4764917767)) (node (lf 270233571573268492) (lf 7315529805) (lf 3309861) (lf 270233571573268492)) (node (lf 8560118009301034107016) (lf 16711950551) (lf 1884262) (lf 8560118009301034107016)) (node (lf 1499191) (lf 59380406698020) (lf 1499191) (lf 1499191))) (node (node (lf 94567664820356) (lf 1613893) (lf 1876149) (lf 94567664820356)) (node (lf 106113677910161) (lf 7449731087) (lf 3326259) (lf 106113677910161)) (node (lf 15906349229) (lf 53332555817045) (lf 15906349229) (lf 15906349229)) (node (lf 101717107974313) (lf 127558852591782) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 5704425491) (lf 56630151028807) (lf 68726725247036) (lf 5704425491)) (node (lf 125906229469349) (lf 132506252353737) (lf 3342667) (lf 125906229469349)) (node (lf 62125695688745) (lf 139103322218701) (lf 62125695688745) (lf 62125695688745)) (node (lf 35738221977645) (lf 13429734148748914294828) (lf 35738221977645) (lf 35738221977645)))) (node (node (node (lf 2483200005) (lf 4228341815) (lf 131957436039342) (lf 2483200005)) (node (lf 118209782145159) (lf 40136872591368) (lf 3326211) (lf 118209782145159)) (node (lf 1035923583082487942) (lf 52232641470487) (lf 3219847) (lf 1035923583082487942)) (node (lf 3557187603) (lf 53332622934096) (lf 3557187603) (lf 3557187603))) (node (node (lf 13355901063) (lf 35738289143840) (lf 1007667) (lf 13355901063)) (node (lf 88521357615255) (lf 15906513101) (lf 3309863) (lf 88521357615255)) (node (lf 1433773) (lf 136353804878024) (lf 138550679928886) (lf 1433773)) (node (lf 34088551858198) (lf 1892455) (lf 34088551858198) (lf 34088551858198))) (node (node (lf 96217938927759) (lf 55531042054213) (lf 8389615707) (lf 96217938927759)) (node (lf 1351717) (lf 53331750412361) (lf 3350935) (lf 1351717)) (node (lf 4228259887) (lf 6241869909) (lf 4228259887) (lf 4228259887)) (node (lf 4228358203) (lf 132506789388457) (lf 4228358203) (lf 4228358203))) (node (node (lf 5704687637) (lf 56630687948871) (lf 7449862207) (lf 5704687637)) (node (lf 1368103) (lf 8855378520966094717072) (lf 3211615) (lf 1368103)) (node (lf 62126769446957) (lf 53332690001999) (lf 62126769446957) (lf 62126769446957)) (node (lf 8389140541) (lf 139104396091597) (lf 8389140541) (lf 8389140541)))) (node (node (node (lf 11074084997) (lf 4228243487) (lf 62129856946225) (lf 11074084997)) (node (lf 102265185853586) (lf 8560226109437932765320) (lf 3211543) (lf 102265185853586)) (node (lf 26391030841380) (lf 51682885648406) (lf 1474612) (lf 26391030841380)) (node (lf 1482805) (lf 15101304993) (lf 1482805) (lf 1482805))) (node (node (lf 40134925950983) (lf 106115691323553) (lf 67076786634802) (lf 40134925950983)) (node (lf 1318945) (lf 8707854109071898083468) (lf 3244331) (lf 1318945)) (node (lf 3288703013) (lf 6376087635) (lf 138551887888456) (lf 3288703013)) (node (lf 105015777091735) (lf 61029808136231) (lf 105015777091735) (lf 105015777091735))) (node (node (lf 3422724115) (lf 46734412128261) (lf 2072701) (lf 3422724115)) (node (lf 55528894308389) (lf 62127843418185) (lf 3342661) (lf 55528894308389)) (node (lf 7449600047) (lf 68725987057741) (lf 7449600047) (lf 7449600047)) (node (lf 12819325083) (lf 68727060930661) (lf 12819325083) (lf 12819325083))) (node (node (lf 1237015) (lf 127007486189767) (lf 7382745150) (lf 1237015)) (node (lf 56628540153895) (lf 6107619411) (lf 3228003) (lf 56628540153895)) (node (lf 91882494649641645491191824) (lf 6376087639) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8389107757) (lf 1080994217999302828) (lf 8389107757) (lf 8389107757))))))
set_option maxRecDepth 65536 in
private def p2691904 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11f22a3c2710639 0x152e10e854988aa 0x11f22a6c2f9063d 0x3e40da454f886a) (w 0x12fc07481350436 0x123c24584910952 0x11ea2a8c0050912 0x10dc0db4553880a)) (q (w 0x155e0c981b68aab 0xbe418645598116 0x157622a84688ab7 0x896112822b0275) (w 0xc72115c3a30781 0x145c273455f85f2 0x154150849d0ac3 0x10e41d840558002))) (q (q (w 0x14740e88522893b 0x115423c45638a42 0x159e21a84788acb 0x74c2914569863a) (w 0xbe4187456b8a3a 0x15be22a847a8adb 0x4ea2b8c21108f9 0x64c0d44187830e)) (q (w 0x15d61fa84708ae7 0xa8426184fb09d9 0x43c0e44577826a 0xb2c16785688af3) (w 0xb3e0c782448597 0x131609a84990989 0x12822b4c43b0761 0x101423f44a18a26)))) (q (q (q (w 0x129624c84a48af7 0x11c22bec10d0385 0x116c23e457f87ba 0x160e21b847c8b03) (w 0x4d22c2c43d061d 0x121c21744c38986 0xf640c7812c8b0f 0x162e0c981a68b13)) (q (w 0xc722c6c45508cd 0x10f40d3458f86f2 0xa842b0850c8b23 0x8ea2c9c40f0a1b) (w 0x85411c459583e2 0x1666289848e8b2f 0x47a2cdc005097e 0x1664274459d81be))) (q (q (w 0x6922ccc2a1000a 0x144c274459f8326 0x168e0c981b48b43 0x125a2d2c0df0761) (w 0x10e41d644978932 0x11a22d3c30b0933 0x115423245a983ee 0x16b603b830c8b57)) (q (w 0x10dc0da45af86ba 0x16ce061851a8b63 0xeca2dac1fd034d 0x44428e45b781be) (w 0x14ec12b85388b73 0x14ee1f384668a73 0x122ddc2570615 0x912247c491091e))))) (q (q (q (q (w 0xc320b2c16502c2 0x1002248c1a9087a 0xade215842f056e 0x1442200c257052d) (w 0xacc23245bd898a 0x166e2cd81348b7f 0xeb225fc4bf0269 0x13a415045c18866)) (q (w 0x806100813a89d3 0xc2c2e1c43508d1 0x171e1ae83988b8b 0x122624584890009) (w 0x16f2245c35d0619 0x11f40af840f041a 0x37c09045c988f2 0x173621b84688b97))) (q (q (w 0xe62235c45508d5 0xf7c23245cf8186 0x16f62de840e8ba3 0x174e1f381fb08cd) (w 0x13de150856109ed 0xc720b3c16700b1 0x8141004561886a 0xe1c10a847c8403)) (q (w 0x7f41b484688bab 0x6a421d83ae8baf 0x176e1b4855a8bb3 0x10e41e045dd80ee) (w 0xda418645df8642 0x178e20284788bc3 0x105a29cc539061d 0x10342bb42d385a6)))) (q (q (q (w 0x10e41e245e58816 0x17a61c3854a8bcf 0xf022f5c4050845 0x62c11245ed8866) (w 0x15722f7c247049a 0x17ce0fe85f186d2 0xeca2fac3df08cd 0xb8c14d45f787be)) (q (w 0x4ea2fcc04305c7 0x93411182270316 0xda418545fb848e 0x17fe2f383208bfb) (w 0x1522300c2230275 0x9c41904603870e 0x125e24b80048c0b 0x802303c1850401))) (q (q (w 0x806126824b044e 0x70a304c271078d 0x70a305c0f70416 0xe8c1e2460d82c2) (w 0x175622a85d48c1f 0x14c2308c1e30be1 0x92a0bdc51902f6 0x4ea309c0d1044a)) (q (w 0x92a30ac2090406 0x136a306c2270c1a 0x168613282a10b42 0x80610086070bf5) (w 0x185e102818b0499 0x14fe29f82570a85 0xb2a019c03302cd 0x125400241678706)))))) (q (q (q (q (q (w 0x123624680048597 0x4d2002c4930009 0x12f409a44938976 0x4d62608134892b) (w 0x67225dc4cb0339 0x133c0ce44bd899a 0x130627282a0833b 0xa82265c4e70541)) (q (w 0x13b415044cd89d6 0xa8627782a0899f 0xe92181c4f50605 0x140c1d244e589fe) (w 0x13ae28083a489cf 0x124a1d2c4fd0749 0x145426044938a2a 0xe9628a83a48983))) (q (q (w 0x1252246c5170919 0x145c26544958a2e 0x12ae28984aa8997 0x136a25ac5130969) (w 0x144c27044db8a26 0xc0e289830289c3 0x12b2272c51309c9 0x143c00244ad8a1e)) (q (w 0x4d62878134800b 0x1372266c50f0999 0x13ec27144dd89f6 0x13b627d84f889c7) (w 0x133a165c4fb0595 0x135c25844cf89f6 0x12e626b84b88963 0x672264c4d70991)))) (q (q (q (w 0x37c2ec419d89ae 0x37c2b481a489af 0x13d608883ce89df 0x8da27cc21d0ab1) (w 0x13f60f884fb842a 0xc8c1808273091d 0x37c0d244ff863e 0x60c0c486008a03)) (q (w 0x92a281c24d048e 0x18540c1850f844e 0x10dc28045138a06 0x35c1d845158bea) (w 0xc2c0358439035a 0x16140d345178622 0x6240c1813a8a87 0x15661ba85808307))) (q (q (w 0x1616267850907e5 0x71a2ecc19b036d 0x18060e680950452 0xd3c30cc3750731) (w 0x186e1a6857e869f 0x10fa30ec43d036d 0xd4c30c461f874e 0x18661be847e86a7)) (q (w 0x11f2310c0fd0371 0x11542fa46238432 0x189e22c84688c4b 0xf7c2d5462983da) (w 0x55c0ac847a8c57 0x55c0ac847e8c5b 0x130428283f08c5f 0x5542d8862c8a0b))))) (q (q (q (q (w 0x124c26345b182ae 0x1304278417f82fe 0xfc2173c2e70927 0x125c26f44c78286) (w 0x6d2131c01904c6 0x9742d3415782ae 0x79c31344df87d6 0x18c601783c489e3)) (q (w 0xf02319c3a3075d 0xb43184635859a 0x18de1d183ac8c63 0x18e615882b50765) (w 0x142a112c3f90449 0x131e263863b898a 0x18f6106845d08f9 0xf2231fc2b50759))) (q (q (w 0xbcc14f46418502 0x190e1068236853f 0xea623083a9087d 0xeca322c5c108cd) (w 0xe8c21f446388c6 0x192608981ca8c8f 0x1522325c0170241 0x2540e5464d86fa)) (q (w 0x72c01c83268c9f 0xaac15785a68073 0x194622e847a8b4f 0x194e267850907dd) (w 0x10c22cdc1f50b35 0x190a112c249044a 0x5c426141e783ce 0x44c1e5416b82d6)))) (q (q (q (w 0x18f42bb46438826 0x195e17d830a8cab 0x19660c880cf0491 0x64417980cf0449) (w 0xd8c2d442258906 0xdec1ba84ce8cb7 0x197e1ad83988cbb 0x19860c581850275)) (q (w 0x198e28b81e30b89 0xeb213ec27d054d 0x85430c46658556 0x199e22a85528c33) (w 0x6d231ac26f0c69 0x39a081c20f0206 0x7cc23340e78292 0x14251808e841f))) (q (q (w 0x19ae03f81c28cd3 0x143a336c3df0845 0x17ec10186150cc2 0x198e12b86628bf7) (w 0x19be1b181fd0ab9 0x15322fdc4830bf5 0x1364132408b8116 0x179c2a346718912)) (q (w 0xd601a81168bcf 0xb42339c0f70385 0x101c136816782ce 0x19d612b83b085a3) (w 0x144a33bc2ef0861 0xcfc186451381a6 0x1dc2b6433f8676 0x120417a83a08adb))))))) (q (q (q (q (q (q (w 0x19e60fb855c85eb 0x69a13fc27f0791 0x1dc18743c980ee 0x3bc0e981ac8cf7) (w 0x19f60f881a681df 0x16d233fc1f10b15 0xe341a545b58326 0x1a0610882348697)) (q (w 0x109229dc1f50a75 0x33411b468382f2 0x15d624085748d0b 0x13f2343c1110391) (w 0x58c20b44fd8182 0x6060c0818682c7 0x61e15a833b0541 0x1a2610b821b0aed))) (q (q (w 0xf041e2815d020d 0x1c403c84968d17 0x17161ad85c48d1b 0x4a21a5c36d0695) (w 0x19a200ec023003a 0x6ac0c981970036 0x13d2011c309034e 0x52423744f587a2)) (q (w 0xc82237c1fb034a 0x1a3e04681b90062 0x173a2bcc0970af1 0xacc14a45cf86ba) (w 0x1a4e0f1857e8d23 0x186a34ac1f10355 0xd9426f461b83c6 0x8060e6820089bf)))) (q (q (q (w 0xb42289c4850a25 0x1c02642d18706 0x2403e404b8096 0xab42d3400980f6) (w 0x1ee16c82d0809b 0x16da03ec3a30b49 0xb4627785bb0c36 0x6c424b84e7087d)) (q (w 0x15241398271010a 0x6a22d3c31d063e 0xbe42dd45b781ca 0xaee15d84708c37) (w 0x10e412983e10759 0xa841aa830a84a7 0x6e234bc4970ce2 0xc2a34cc0850336))) (q (q (w 0x166a34dc3650b7e 0xc3418584690032 0x1a7609f80ea8b37 0x1a7e0aa815d0849) (w 0x108421281430b09 0x6d401680908b0b 0xf8c2bb4091836e 0xf8e1d883af0566)) (q (w 0x1a8622d837f08f1 0x15da2aac55508f5 0xe62351c37f0706 0x126a352c39b055a) (w 0xb2c25744898912 0x12d4083449b81d2 0xae415d4107897e 0xaee06f81a88573))))) (q (q (q (q (w 0x1a9e096801f0255 0x6940d380170935 0x53c0a682488937 0x11e41618420829b) (w 0x68c1d9414f880e 0x692354c257061e 0x56420746ab81c6 0xf260f883c88d5b)) (q (w 0x1242357c2510b31 0x138413d46b181be 0xeec0da46b389d2 0x1ad617c85ac8777) (w 0x15da35bc0ff0b45 0xd40e346b987ce 0x11d421f4035838a 0x1af6042831e8d77))) (q (q (w 0x13a22cbc0c10b2d 0x1afe247835706ce 0xeba360c5830369 0x151a361c1450296) (w 0x95c03e46c58a9e 0x179e13885e680fb 0x17fa022c4890089 0x12fa13cc279011a)) (q (w 0x82c33544898956 0x17fe16584b68957 0x198a335c257061d 0x6540d246c786b6) (w 0xdec20584788d93 0x95c1aa86568d97 0xbfc1bf831c8caf 0xefc09046cd84e2)))) (q (q (q (w 0x1b46165816a8d9f 0x1942249c49305d1 0x3dc0e246d3841a 0x1b5e054855c8dab) (w 0x1b6616184070849 0x123a36dc15b0245 0x8d207ec4bf01fa 0xcec23246dd82f2)) (q (w 0x7ac23346df88ae 0x102425f46e188b2 0x1b960e781c68dc7 0x178a373c1410aed) (w 0x1a1c14546e988aa 0x1bb60bb82348dd7 0x1082377c1d10495 0x1bc61f28465055a))) (q (q (w 0x1bce109820d0985 0x154a377c2290ddd 0xbe434d45538bda 0x1bd60f886808bdb) (w 0xf0a37bc0ab046d 0x10142f186f98866 0x1bf616285768df7 0x9e237fc08d091d)) (q (w 0x57c1e14105820a 0x46c0d2470182b6 0x128a08dc2350b46 0x1ada002c091000a) (w 0x95c24e44a38422 0x1ade3758326893b 0x9ec01580310245 0x1c0e16383208dd7)))))) (q (q (q (q (q (w 0x18fe12e863f0615 0x1c1616382c90ac9 0x1c1e1aa845708d1 0xc2a384c3ed08cd) (w 0x76c25e425d84ba 0x4940aa810a8e17 0xc4090470d8242 0x1c461d585aa8e1f)) (q (w 0x16aa389c45908cd 0x4c408547158566 0x1c3434e80eb0246 0x1c66108847a8e2f) (w 0xb2c25984af0e2d 0x1a74091471b891a 0xa3c338471d8242 0x37c34a471f8026))) (q (q (w 0x159416485768d2b 0x11542f682a08e43 0x6aa391c37f0706 0x1c82392c1ef01c6) (w 0x1c862b2854902be 0x1c22393c44b0a69 0x191c13d470983ea 0x13a424b84e100c2)) (q (w 0x159422a82c90542 0x1c9c28f4647805e 0x1ca41aa86468e53 0xc34158831d0a9a) (w 0xbe4187825704c2 0x9c42d387168c8f 0x12c422a85a1051e 0x1aca2d3c2a10972)))) (q (q (q (w 0x964009801b0d9e 0xd542b282c90b4e 0xbc158844b0a6a 0x147c2a682f9063a) (w 0x169e17c830d061e 0x139c25484b90e2d 0x9b42cc46cf874a 0x191c2d3472b84b2)) (q (w 0x9dc07d85768b4f 0x1bec305857a8c8f 0x45608a83ce8df7 0x1cb611182270275) (w 0x1d435f472f838e 0x192e007864a8d7f 0xa82398c3690e4d 0x57c25f473384a2))) (q (q (w 0x15942a4862903fe 0x5b425f45f18be2 0x112c2f8853482db 0xc7400c802f091e) (w 0xbe42a6805d0616 0x169e398819f0b4e 0x17c606c81ef0355 0x1cc606c81410355)) (q (w 0x12fa311c45d0c45 0xa8239ac7310c5e 0x11fc23e82c908b6 0x10ec361871e8e6f) (w 0x3640d481ab024a 0x1cd439b821f097e 0x50c092471f8c46 0x1cac10b85808e6b))))) (q (q (q (q (w 0x37c06c86710aa2 0xbc0c980850ae6 0xc3c158854d063a 0x1c3239cc2f9061a) (w 0x95c38d473b8bc6 0x169c28f471b8032 0x6ac0a583f08b4f 0x19a21f8c0df09ae)) (q (w 0xbc24b848f0e3e 0xc3c158854d063a 0x14b238fc2f9061a 0x6a406f873d888e) (w 0x12cc39d473f832e 0x5542ba84950a62 0x10dc0ca81e30282 0x6ac09281210a5a))) (q (q (w 0x37413080130352 0xc74017873f0e3e 0xc341a6830f0a9a 0x37439c457585f2) (w 0x1dc2ba87398ae6 0xb4612b82d08aeb 0x15460c980d90aa1 0x15422bac5750b4d)) (q (w 0x15d4295455181be 0xd540f587208aeb 0xc740cb81a70a6a 0xbe4186830f0562) (w 0x1c341ab86468e43 0x55439884bf096a 0x6a40908125032a 0xc7401780dd0026)))) (q (q (q (w 0xc3418782b10a9a 0x364390412585f2 0x49438f81970352 0x13a41aa8342824b) (w 0x159434d80b50592 0x19a429a84550a92 0x49403c8071091e 0x153417c831d005e)) (q (w 0x2d403b8738816b 0x147a05ac5750b4e 0xb2426741258896 0x10dc2c184790e16) (w 0x11740eb847c8aeb 0xbe42d785a68b07 0x133c27540b5816a 0x191e275843e8b4f))) (q (q (w 0x1a6e0ba816f097d 0x1c2e1b2835509d1 0x4820b6c17302d9 0x12fc0b68155008a) (w 0x7ac3644045891e 0x9c4147871a82e7 0x11640f6846c8d93 0x1e406e85728e37)) (q (w 0x1c86399830a8e3f 0x1caa0b5c19502d5 0x1c3a395c25104e6 0xa4090402b8056) (w 0xae0158321005a 0x7c41e4816b0469 0x17c415884cf0de6 0xa8431c825c82d7)))))))) (q (q (q (q (q (q (q (w 0x17c639e853484bb 0x65c1f8848f0a0d 0xc3c0d4863904c2 0x9721f8c0df061a) (w 0xfc4346837f0706 0xbe42f880df0056 0xcfc0b5425d816a 0x5e436c830d061e)) (q (w 0x97405a82f900ee 0x5402a805a82d7 0x14640bd84090026 0xa3417885850b42) (w 0x3441d0833705aa 0xc4c182852b0a36 0xe1c1bc841b06e6 0x56291838306fe))) (q (q (w 0x5429184850a55 0xc34187834d0562 0xde40b582f908a6 0x14d403b825d016a) (w 0x61c0cb8496802b 0xc3c26b81a904c2 0xc8202ac0df061a 0x65c16383850cd2)) (q (w 0xc3c0d4805504c2 0xac03b80df05f2 0x2d417c801501be 0x15440428064802b) (w 0x1a3c38f81e9014e 0xbe41868193034e 0x177400a80770ae6 0x9cc01f8296802b)))) (q (q (q (w 0x1814147871680ab 0x1014323405b8642 0x1374257406588e6 0xb414c871d04ca) (w 0xb1c16183210052 0xb419040a78002 0x12bc139803f0e3a 0x405384cf0b42)) (q (w 0x5ee00a872882d7 0x16a12ec0ab0475 0x16e02e84af096e 0xbe433486c90641) (w 0x133c02d82f18032 0xbe400c825102d6 0x1afa02dc0190b42 0xcde02a825180de))) (q (q (w 0x1aec19fc0850bb1 0x3c14d43858336 0x2b605686f687e3 0x10fa239c45f02f5) (w 0x52407544af8332 0x10fc0ec84ba81d7 0x3ac25484ad074a 0x16c1a086df0e0e)) (q (w 0xac001801902f6 0xbe405a8015014e 0x10fc14786ce8007 0xbc402e805f0642) (w 0x29e00c801505f2 0x17c26c83a5087d 0xd04053869704ca 0x5405a82f900b6))))) (q (q (q (q (w 0x29e001801902f6 0x29c381805d0cd1 0xbe400c80b50006 0xb4014871c8007) (w 0xac34e86eb0642 0x5ec38a8002814f 0x73429040038612 0x2d41c3800281d7)) (q (w 0xe17c817b0bfa 0xe120ecc4970e45 0xa84274849709ca 0xbe41bf838302d6) (w 0x6400180b5002a 0xacc2d585348007 0xe18484730006 0x1d41288337014d))) (q (q (w 0xa8427484b109c2 0xbe4185833b002a 0xc1858367016a 0xe05a838305f2) (w 0x146a053c459095d 0x16a0b5c52b01a2 0xdfc1c184550bda 0xbe41b4830b070e)) (q (w 0x76202dc015016a 0x3fc34c82790c96 0x14d400180b500b6 0xe0bd85db08e6) (w 0x187a02dc179084d 0x115439185ab033a 0x2d417c830b0c52 0x156c0378003002a)))) (q (q (q (w 0x5740ad856e802b 0x676230861e816b 0x47a00ac3690029 0x11602284bf01f2) (w 0x123c1d383ed014e 0x116247804483b3 0x11421981ff08d9 0xac0ec871b075e)) (q (w 0xc2c03780750e22 0xbe41b485e10b76 0xe0bd8003002a 0x147200ac251061d) (w 0x64c34740458006 0x63c30b861282f7 0xa414c41d9890e 0xa3e101818084f3))) (q (q (w 0x93412382230301 0x18540c0850e848f 0x1a2a126c2470406 0x10dc0d242f18c62) (w 0x73e0e78044866f 0x147a1a0c3bd0211 0x13d429e436780ee 0xd061a0843e870b)) (q (w 0x8b6117822d0275 0xd0a117c28f0ddd 0x1cac00a428f88ae 0x561ab82f904da) (w 0x14dc29f84f50a89 0x11661308598874b 0x1186123860d0c29 0x125a236c15b0211)))))) (q (q (q (q (q (w 0x1b5c32f447380ea 0x147c393837906b6 0x17da254c2f90916 0x14b406b85d10612) (w 0x184403580ef035a 0x146c0b581d90a62 0x114035c4550a56 0x176c29183870952)) (q (w 0xc2b540ef8a3e 0x3be39380ef0a3e 0x147a0d6c22f048d 0x86c1a040ef81de) (w 0x7660db81b908ea 0x152410586e50a41 0x1aa117c54d00fe 0x1ca40e9822f0116))) (q (q (w 0x1ae02280ef0952 0x67421f83b909d5 0x11e42c1871303b6 0xee4359408b88aa) (w 0x15d40cec72b087e 0x57c01782210106 0x11e416484cf09aa 0x6720edc2f9063a)) (q (w 0x22c0ed80850362 0x11e401782c9099e 0xd941aa830f063a 0x11542a4855b0a9a) (w 0x3bc035872905f2 0x22e22c852c80d7 0x6b2035c06b0a45 0x147a077c48501a2)))) (q (q (q (w 0x125c390406b80d6 0x1be03a806f04a2 0x97c13d80150615 0x12dc265848d09c6) (w 0x57401881090966 0xc842aa81bb077e 0x3c14b407585f2 0x1aba007c259061e)) (q (w 0xb7c1f8419d84b2 0x97c13d840f061e 0x132c24684e30a22 0x42425984b70972) (w 0x116c16483bf02ba 0x15c4042847f0d82 0xc7401780030422 0x12f2084c54d05f2))) (q (q (w 0x16ac1d3843f00be 0x6418485a109e2 0x17f402fc4cf08aa 0x176c1c1837f05f2) (w 0x6b622a806b0bda 0x6b4139806f0bb5 0xbe4190838306fe 0xeb400b80e680df)) (q (w 0x14b429783a30762 0x1be0378726802f 0x17c00bc4b1002d 0xdfc00182f90e46) (w 0x115403585ed0706 0x1bc03f8687089e 0x17e0228521039e 0x14b43918257002d))))) (q (q (q (q (w 0x1a1c227805f0006 0x14840e7806f00fe 0x5e39385db008a 0xe0c1bf800300e9) (w 0x1c8a02fc211067e 0x234108833f08e6 0x176c035801700be 0x102423d40178e4e)) (q (w 0x1284385859a80bf 0x11542a4808f0426 0xc74017863d0baa 0xc3c02e854d05f2) (w 0x1a1a037c54d05f2 0x9c4290852f039e 0xbe418e807f008a 0x1ba03ac0170a9a))) (q (q (w 0xbe418e85650592 0x1be03580170e4e 0x23e02e83090b35 0xee421f80610ae9) (w 0x23c2ad83550d66 0x15942f682130592 0xbc31e84550a92 0x1ac2a682f9063a)) (q (w 0x5c03a806f0e4e 0x147c03580170212 0x692035c56d002f 0x1ab411a406f8292) (w 0x3bc291407588f6 0x108c174408f8a6a 0xa406484770532 0x51c19080af046a)))) (q (q (q (w 0x1cac04c8149027e 0x65c0ca80e9033a 0xbe40f883c90356 0xe1c1bc80170006) (w 0x129c26584f30612 0xac415084b1099a 0x95c12c838306fe 0x26631682348053)) (q (w 0x2be39286f30d46 0x108a073c5dd002d 0x2bc13240ef8812 0x6ac21b81950036) (w 0x5c01481f10792 0x130426c84cf0612 0xa61bf83830562 0x23a057c08f0a55))) (q (q (w 0xa4295851b0ac6 0x1ac1c383790006 0xd9c2ad402981ce 0x148400b819f0052) (w 0x67c1b34029808a 0x13f40f880228213 0x153417c831d005e 0x14e20a3c0170052)) (q (w 0x20c0b541ad870a 0x744242801508c2 0xa3413883a5035a 0x9ac03f83930612) (w 0x5617c831d005e 0x20c1fa82770115 0xf6428d86770a5e 0x2bc242818f0d0e))))))) (q (q (q (q (q (q (w 0xe4c29a85310a4a 0x148c0e8802f00fe 0x14ba045c2f9063a 0x11fc10581c30222) (w 0x74437d86b30592 0x541ab808b0a46 0x1fc18e802f028e 0x39c01482f90a9a)) (q (w 0x4aa00ac06b0562 0x14aa014c6a701ea 0x1ad4290801506ba 0xbac20c4015802e) (w 0x5600a8044805f 0x10fc27386a90d55 0x11d410b8495030e 0x6dc25984b902b6))) (q (q (w 0xc6c13881d90372 0x1161c1819305f2 0xa84035c2ad0529 0x3c0428497033a) (w 0x5ec00180450642 0xdfc00b801505f2 0xef413d400f8706 0x12dc23a84e3087e)) (q (w 0xc6c0ec81b9036e 0x6c2cc40458706 0x1dc18781a90562 0x3c0228321010a) (w 0x64c001837f0706 0x5400b82f902f6 0x12fc10d87368007 0x6c0a28497091e)))) (q (q (q (w 0xac401181a90b06 0x1534042867b0612 0x5ec0c980030abe 0x5400b84f905f2) (w 0xe00b82f90b5a 0xf2a007c6610491 0xc299401585a6 0x8e1578294802f)) (q (w 0x3ba022c5c10ba1 0xf9435c408b8c5a 0x39e21983e2815f 0xdc2077c15d08f5) (w 0x84c04c40f5868a 0xd941aa85768133 0x51e31d83ee828b 0x15da0aec2ed0861))) (q (q (w 0x1224074417b81c6 0x67610a857a81d3 0x9120d6c22d0395 0x7440c783f90e5a) (w 0x5e22080168363 0xeba0e7c0dd0aa1 0x60a0ecc3a301be 0x33c281824b0406)) (q (w 0x59401a41db8452 0x1a4c26b4035838a 0x104421741658356 0x102420380e68407) (w 0x39e311847f08fa 0xf3a117c6150491 0x4340144015802a 0xbac101402983a2))))) (q (q (q (q (w 0x91e208827e8407 0x5860b481610855 0x5a608f822d0ce5 0x11f423c820d0bc9) (w 0x96616d839a84a3 0x692085c5ff0215 0xf4c123425f81b2 0x9960a184c6848f)) (q (w 0x6c2126c1d10499 0x1042cc41b18906 0x52c211427385be 0xa54139829684f7) (w 0x59606f816484e7 0x76c13fc0cb0a31 0x82c0e341db8b66 0xb4e06e870c855b))) (q (q (w 0xba61b6836f054d 0xdfc17f845b0685 0x7a40fc84c285d7 0x16dc12d856885f3) (w 0x94c27440e581ca 0x1ec18f84ff05fe 0xc260ca81a684a7 0x7bc0d5813f0475)) (q (w 0xd0622485268637 0x1fc3054343802e 0xdfc17f831e80ff 0x10941f486e2868b) (w 0x13a434d82df084e 0x123c04484fe86af 0xdbe226852c8113 0x18821c2c3010d79)))) (q (q (q (w 0xc5c032408d811a 0x117432881b708fa 0x2340e782cb042e 0x1cc16540658326) (w 0x1402046c2f900da 0x1cc2db41cf8326 0x6ac0cb826285f3 0x4dc09c823084c7)) (q (w 0xb741b0839c8463 0x80e1e9820285bb 0x151a0a6c14d07fd 0x2221b0c5e3086a) (w 0x13ba041c4ff0106 0x22606f850104c6 0x10b2070c0e1023d 0xbc419142638806))) (q (q (w 0xbc62a382710872 0x99a1d2c0850dfd 0x4e14c82950026 0x18120b0c1610b11) (w 0x6cc1e343b18c3a 0x88c0f041b38bbe 0x39e2c080e68773 0x3f21dec5910619)) (q (w 0xf7410740fd81f2 0x17bc30386128793 0x77404f43e38c2e 0x14a21f4c0b700ce) (w 0xca429343f1802e 0x11c4223814c881f 0x106604a8528829b 0x8f430a83e90af9)))))) (q (q (q (q (q (w 0x27c03386b687d3 0x111c2bc83ff0272 0x7441f484710362 0x3404b803887d3) (w 0x111c13480f3004a 0x27c09c81df00a6 0x192409d40258546 0x95c2fc40398e5a)) (q (w 0x1464298852d0a3a 0x111c1fc83410a4a 0xa2c01c820908e2 0x2c033809d064e) (w 0x241f4804b004a 0xa8c15280d101a6 0xca41a5836d0896 0x14e242838d065a))) (q (q (w 0x34e1fc820908e1 0x274193828b0072 0x12c012800b00ce 0x2415182a505ee) (w 0xf2c14540258896 0x111c00581bd07b6 0x62420b809f0492 0x12e09b81390412)) (q (w 0x2c04e80390515 0x7740a6400b854a 0x1cb40058039813e 0xa8c15283250096) (w 0x9417a8513065e 0xca419683a1049a 0xe341b684850696 0x24c0df80388017)))) (q (q (q (w 0x144c17a800b064e 0xca41a582a3004a 0xe341b683a1065a 0x8ba005c485049a) (w 0x72a012c0570306 0x25405d80250066 0x2c152809b0452 0x14c1c684850696)) (q (w 0x14a2005c3430a52 0xca429440258686 0xe6049872e8067 0x71c03482230145) (w 0x95c171404b8126 0x60412081e080a7 0x14c2964057847e 0xec02383fd0a4a))) (q (q (w 0x3b400e812902a2 0x101437c847a803b 0x3dc088852f0077 0x914105872d003a) (w 0x15e200ec53103a2 0xe7c238404783a2 0x74242824d0362 0x28402b85130a32)) (q (w 0x11c0068485049a 0xc1422580090096 0x117c119808f0682 0x712004c00b03a2) (w 0x2411e8615021a 0x14a40e88485049a 0x14ca004c341002e 0x1ac4296400b865e))))) (q (q (q (q (w 0x112c28f83670a3a 0x761a680090682 0x147429681650a3d 0x112c1a0848506ce) (w 0x262238009003a 0x97a00ec0770b15 0xdac2bb404783f6 0x131428583f28097)) (q (w 0x15e0f9823480a7 0x35c21b83c90769 0x19e0f981ab034e 0x36c3198143023d) (w 0xbfc19d831c80d3 0x1ae158806a811f 0x102c04ec4f70715 0x7c403b8542813f))) (q (q (w 0x1c403c80048143 0xb1c2bb40058326 0x28e13a848e80f3 0x1c603882fd0619) (w 0x101433384ab0bbd 0x36e10b86508177 0x10e41a6857f0759 0x3b633581e30622)) (q (w 0x19ac1d981a30c89 0x22c2bb40f384ae 0xdac1ac81ed03fe 0xcb4292408b8bea) (w 0x2bc0ff8466821b 0x53c0454111898a 0x22e1ef84550b56 0x1402094c3690cc5)))) (q (q (q (w 0x1274185414d8b9a 0x7fc1ac804a82cb 0x5e402b404b83da 0x52c0a1823a80af) (w 0x50409f81aa8303 0x5761fd815c8307 0x3f20c4c3690c35 0x5d421341a78332)) (q (w 0x6c611181ca82eb 0x154a0dec4db0025 0xdf42e341bf880a 0xb2414a41dd8186) (w 0x77e1bd82d708f2 0x19aa049c0930391 0x78612b83df0932 0x82617f830104e5))) (q (q (w 0x149a111c2830229 0xa1c08a422f8006 0x8f60fb8522822b 0x149a11fc0030a51) (w 0xd54147424187e2 0xcec2c9424d85f6 0x11ec0ac841f059a 0x83c15a823508fa)) (q (w 0x97e0f9855d08aa 0x119c03a82b50a19 0x11a419d84550aba 0x15bc2a482cd08aa) (w 0x6dc23681b880eb 0x9a60fb80748373 0xb2c2d582550045 0x10342f284c300d6))))))))) (q (q (q (q (q (q (q (q (w 0x8d40a184668047 0xeec05341f583ea 0xdfc01183170332 0x9c42a4833f0762) (w 0xbfc0114255820a 0x85c23b83850a8e 0x8e138810504aa 0xb141f7825b0529)) (q (w 0x1a42082c4cf00f6 0x1ae03585ab055e 0x4141628279091d 0xc7417f83010aee) (w 0x1a8c28585650646 0x41626184c5097e 0x9562a4815f0ac9 0xf8a014c1370051))) (q (q (w 0x95c0b2425b890e 0x9ce2d3843e82cb 0x7ec2c681490b3d 0xa8422a811084eb) (w 0x55e0ab811e8223 0x57c20e82c50b79 0x15242b283970bca 0x2a4055855c84f3)) (q (w 0xb1416185648153 0x56c0af83c68157 0x57e06e849682b7 0x2362cf808d0ae5) (w 0x1b142f3807f0645 0x150203fc27106f2 0x1294048428386ba 0xbec17e82a10d12)))) (q (q (q (w 0x1b0c2c64287887a 0x2942ae428b87da 0xde41a882eb0732 0xa8e1bc8254851f) (w 0x1632152c4550cb5 0xb5c1cd42c38302 0xe5c1578464858f 0x120c00742af86be)) (q (w 0x5d61f38174801f 0x932034c0ff00d1 0xb1434440a5814a 0x162c2a7847903f2) (w 0xc4421a82fb0556 0xd741cb80770b5e 0xe6c0a086fc81ff 0x18bc2ac86230d4a))) (q (q (w 0x31c11c84fb0c32 0x3e40ab40c7842a 0x81e103851e82af 0xa0a11cc2b10b7d) (w 0x66c0d3428386c6 0x10c4017842a834f 0xbc14e8160805f 0x147a017c18f0862)) (q (w 0x7f42c64161839a 0x5760c5815c839b 0xcb40c5c23f0a4d 0x80428f423f8662) (w 0xa761ee858c8403 0x147a11fc23f0a49 0x2cc12642ab8be6 0x160c1cc82af04f2))))) (q (q (q (q (w 0x52c22a837d0a92 0xb3a059c35b0b56 0x5240d5424d83a2 0x146a158c1fb0b1a) (w 0xdf41bc85290c02 0x16ac15782788593 0x15740ff81ed051e 0x149a13cc36308aa)) (q (w 0x146c06185c70656 0xb2413c85290c02 0x14ac29285350a3e 0x30e28f844b047e) (w 0xb9a13ec27d064d 0x11fc06282c5009a 0x15641be8399072e 0x14ac293851b0a5a))) (q (q (w 0x111c114820b047e 0xfe42388449069a 0x185429884830e5a 0x764296404d844e) (w 0x11c41ee81d98a3a 0xa3e2988483069a 0x31412481910a31 0x146c1be8399017e)) (q (w 0x13412680c3051e 0x14bc29884470906 0x158a062c23f0a56 0x6c17e867101be) (w 0xd342488311061a 0xbb41fb82b9057e 0xe3c13e428f8552 0x9c027828f054e)))) (q (q (q (w 0x6c404d8117000e 0x6bc11981390772 0x142013c0950906 0x45c0a88007057a) (w 0xd3424881cb01ae 0x198409d83f908e2 0xd404a8659004e 0x67c1b38483049a)) (q (w 0x941958527004a 0x149402680c3018a 0x2dc06a40078a62 0x64433081c70772) (w 0x9e24185fb048a 0xf4c21486410481 0xd2405c8390806b 0xa041e781c1064e))) (q (q (w 0x91c01a82490482 0xf4c24184710892 0x159c1864035804e 0xc9c1b9852706ce) (w 0x19041e784030382 0xf4c0cf82810656 0xd4294834d004e 0x2f2013c3430772)) (q (w 0x3d406a83470832 0xbcc111805906e2 0x57423884310892 0x3c09d820307f2) (w 0x120c1a180270cc2 0x30c11f800707a6 0x1e2988525009a 0x14ba007c3d30c85)))))) (q (q (q (q (q (w 0xd9c248402783b2 0x1474296852701be 0xd34012832b033e 0x120c026824d0186) (w 0xd62988525088e 0xd423883dd004d 0x9342238007001e 0x14c424180c30a4a)) (q (w 0xa040124007809a 0xf4c2098113079a 0x9e30a8027006b 0x2241328101023d) (w 0x6ac159819500ee 0x14bc06f84ef0a02 0xd4013851d0a5a 0x54c0f1845f0a4a))) (q (q (w 0x30c29880070c2a 0xfd40174027888e 0x7441ec8029001e 0x1c30a8185004e) (w 0x120c061819f0a4a 0x1344110400f8a62 0xa62a48027892a 0x14d2017c2570141)) (q (w 0xaac29340358be6 0x110429a8443088a 0x17241368104809b 0x104414283cc809f) (w 0x1161ef804480a3 0x6dc0da802d0009 0x78c2e240058326 0x78418380f280b3)))) (q (q (q (w 0x6ea022c3df008a 0x46a04dc1b7034e 0x147a05bc1f30326 0x84405b40b98a2e) (w 0xd6c02c8516816f 0x2f622d809c80b3 0x11542fa804b0c55 0x30e1bd83968097)) (q (w 0x1be0fd806f08cd 0x19e2a1824f00cd 0x123c24d83eb09d1 0x115c03680730d1e) (w 0x11a42c5846b086a 0x3160c981fd08de 0x31423482c10ac1 0x2cc2ae40d583fa))) (q (q (w 0x2ac06140b386b6 0xe0c10d81108187 0x15942b780db0de2 0x31a06bc4550d42) (w 0xb0c37940c786fa 0x3ce21e806e81b7 0x3d6204862d0849 0x17aa069c48301a5)) (q (w 0x4fc19b41018292 0x7bc0c0823b041e 0x8e416f829a8227 0x9cc0308320822f) (w 0xa4c247815b0412 0xd5c378866d0522 0x1024316805f01ea 0x10401f807b08aa))))) (q (q (q (q (w 0x16ac1b581108237 0x44603d811b015e 0x10fc02d83df09c9 0xe9426980610442) (w 0x12fc09a82cb0106 0xc7c14881750986 0xc742a4836104aa 0x115408882ff06fe)) (q (w 0x147a02dc041007e 0x114428f4061840a 0x46e227851e8223 0x75209ac1d30a3d) (w 0x180428f4139833e 0x546363851e8277 0x147a075c0eb0a3d 0x4a428f415384b6))) (q (q (w 0x16602c851e8253 0x153c073863f02f5 0x1024203847d0866 0xb3404e40e788fe) (w 0x57622a847b0a92 0x1b7c0eb862d0dcd 0x15bc2c6814f0846 0x53e22a86f10aca)) (q (w 0xe5a062c3630189 0xd8c062837701aa 0x3562ae8534818b 0x15bc2a48359013d) (w 0xdac2ae409f8aba 0x15ba04fc1f7013e 0x50c2c641758d12 0x5ee06c81fb023e)))) (q (q (q (w 0x148200bc0170a69 0x14d429581818012 0x616109821b0a46 0x5920c8c0d90e69) (w 0xfba0b2c25708c6 0x5cc37080df056a 0x3440a9419f8266 0xb94065839c81a3)) (q (w 0x54e198852a8197 0x8da0d3c37904f1 0x115402740db81b6 0x6ee1be86228363) (w 0x5dc0d281490845 0xc4083417783de 0x41e0f283088063 0x1be20e0c13f0b3d))) (q (q (w 0x3d620280f50d3e 0x194c0a382cd0da5 0xe041c482a0828f 0x18b40aa86f883a7) (w 0x168c016855682ab 0x7563798684805b 0xc3c0f982fb0a09 0x170c28241d78a86)) (q (w 0x14120ecc2fb060e 0xc2c1d4843f067a 0x75c0d181a103b2 0x2ac14a41498292) (w 0x95c39e41a18e0a 0xcb4198824083af 0x424076801c83b3 0x42429340ed84ae))))))) (q (q (q (q (q (q (w 0x111c076852c83c3 0x149c0ec84850a4a 0x76609280ed8892 0x3be10d80ef0b45) (w 0x1bc436982130d45 0x14ec20286670dd2 0x22c29641e588aa 0x6c429242038236)) (q (w 0x83429586a30662 0x163403a836306d6 0x149c1db81f70aba 0x46c29687090006) (w 0x2620d8c52308aa 0x115429181b103ee 0x3541b181528363 0x35629a852303ee))) (q (q (w 0x132414c811d02f9 0x51c0c384930c1e 0x9c40a182510706 0x13a424981bc823b) (w 0x102c1c1816682a7 0x1c2437940ab8156 0x32408e8153046a 0xd8c05584cf01b6)) (q (w 0x15742c68099011e 0x1494138806b03ee 0x1154291830501aa 0x8bc29a81b10a5e) (w 0xc4c01285350406 0x23e1958524804b 0x39c09240d58a52 0x149c06dc1bb0ab2)))) (q (q (q (w 0x82c24185310892 0x146c004852b06fa 0x39e223852d0452 0x14b41be80db0a61) (w 0x158a06dc0090a56 0x76c21982010b4a 0x95c1cc847d017e 0x106c0698007069a)) (q (w 0xdf411981af01b6 0x14b429380090a56 0x1c2208532800f 0x185422380e70892) (w 0x146c39682270416 0xca429540078452 0xca43018528817f 0x14d4114851b0416))) (q (q (w 0x193429540d3800e 0x8a428d820b01a6 0x14aa069c0070a6a 0xd408d40db8cde) (w 0x39e0698527000e 0x47611f85d70251 0x158c06f816509dd 0x8fc12b811d02c2)) (q (w 0x14cc2938233035e 0x4762968455009a 0x39c08e80b30a55 0x1c29a80d30a4e) (w 0x148a003c2290a36 0x34e22a80070b52 0x27c0be86950049 0x132406080c9015a))))) (q (q (q (q (w 0xad40c38653072a 0x8f411b858d046a 0x7d420580d30676 0x82c2a4856f081a) (w 0x9622a80070a46 0x82c01282690a45 0x12c2964025800e 0x1014204825f0236)) (q (w 0x942a4856f059a 0x9600385230416 0x1472025c21104bd 0x30c143409f825e) (w 0xb342de40b38166 0x30e0c2805e8183 0x552064c3d90a39 0x115404c40d382b2))) (q (q (w 0x2ae13b80aa8133 0x1472073c18d0a39 0xf5c28e411d831e 0x5561e8851c825f) (w 0x14720acc3d50a39 0x4d428e416183a2 0x126024851c826b 0x1472078c0f10a39)) (q (w 0x43c28e4127824e 0x4ae095851c821f 0x4e2096c12d0a39 0x6442c641198232) (w 0x474096413983f6 0x5962dc83ce825b 0x1260648049053d 0xed20b3c03f0da1)))) (q (q (q (w 0x584125417d853a 0x10f40154187823a 0x16aa015c1a50112 0x32044c3eb06d6) (w 0x7e00f81270126 0x912093c1610259 0x59c2ce412d826a 0xdc0e341678b96)) (q (w 0x59439681610512 0x121c0978430806f 0xd64057418d823a 0xb4a0c7c1cd0aba) (w 0x7120c8c00100b6 0x20c0c881610b72 0x148c29085250a5e 0x174c10584bf096a))) (q (q (w 0x175430186e904aa 0xe1c31184f908aa 0xd0429a41918a36 0x64600181910363) (w 0x20c000804105a5 0x7f40c74083896a 0x6ee078812a831f 0x25e08780970385)) (q (w 0x5a2087c1ef0dd9 0x36609e80d902e2 0x5a600d80190ae5 0xa820b8c1eb0611) (w 0x2bc1f2817302be 0x15426d8266815f 0xf9405784e90002 0x5541e7405587be)))))) (q (q (q (q (q (w 0xe9412940af8b72 0x84c206856e82bf 0x15943808078837b 0xe8c2f2847b0456) (w 0x38c1d7407988aa 0xf40bf40e387da 0x1b407e859d0242 0x55c0fc81e9011a)) (q (w 0xbe40e780df0576 0xd74248408d8326 0xb420abc0df00ee 0x149a0e1c0df093a) (w 0x18220e3c5350be6 0x60429a41cd81ee 0x5c40fd80e88303 0x1120e8c58b0ae6))) (q (q (w 0x14c4292852d04ae 0x66c17e843e808b 0x11e0c980468337 0x52e234814b08c9) (w 0xaa0edc1eb0c4d 0x194c370402b81be 0x25428d41f58266 0xc440b4848c812b)) (q (w 0xb40488005093e 0xce2002c0710326 0x77a016c39308a6 0x37432984dd04ce) (w 0x67c0b985010a12 0x4cc0ca86e103d6 0x1c61a8835f08aa 0xa1400681630375)))) (q (q (q (w 0x59408a80930796 0xe2a048c1550b72 0xda4293409384de 0x7ac0fd84be8267) (w 0x7e40f480e882c7 0x1dc00e81a901de 0x204247401d8326 0x34c0914077810e)) (q (w 0x73405d408181f6 0xda043c271080a 0x541e58137082a 0x159200ac1550b72) (w 0x16e40d640378b26 0x2be13580ae8177 0x199a069c04d0a65 0x19a074c4050366))) (q (q (w 0x112429a406783e6 0x4de0a0827a8247 0x506203837b08f1 0x5600a81610121) (w 0x158c29180070389 0x17a048c5210b72 0x34a02fc16f0db6 0xa340b2c449005a)) (q (w 0x14ac337852b0a6a 0xb7c05e857a82df 0x3d40c280c305b2 0x60c08081aa817b) (w 0x6fc22d809281eb 0x24e20282110e32 0xc61e080310785 0x3d6202813701e9))))) (q (q (q (q (w 0x4060b082290389 0x15ba09bc0b10321 0x9e01385490182 0x17942bb815b0add) (w 0x2ac366806b0562 0x14d2060c17104e2 0x16d40b8c18103b2 0x114207418182de)) (q (w 0x6040b88521002a 0x5bc297828d0a52 0x6e418c8296802b 0x40b48011087e) (w 0x15cc0c981d109ca 0x62c58163096a 0xe941298477036d 0x3bc0b1800101ca))) (q (q (w 0x11540c980d70b16 0x14842dc81008003 0x540c88001008b 0x14bc29880d3051a) (w 0x782000c16f02e2 0x5bc29480010652 0xc1b78526802b 0x396069801501af)) (q (w 0x18e40b486a302bd 0x7ac0d181630766 0x39431283df0c56 0x11542e9800101de) (w 0x14c400a816f02e2 0x14bc2988191008a 0x6069828d002a 0x14b200ac4470a69)))) (q (q (q (w 0xca42938015005e 0x14a40b780010a46 0x149c0848066805f 0x189429681550652) (w 0x5bc294802f03e6 0x14c400085230a5e 0xf940578104805f 0x83429d85210a5a)) (q (w 0x12c312858d0132 0x14c4297825f08aa 0xbc1a1853503e6 0x24a000c0010a46) (w 0x130c2bd84ed09fa 0x64c081821102ee 0x5c429186d30726 0x4298840502de))) (q (q (w 0x10ec0618030805f 0x3d433e8405086e 0x5c429186d30726 0x149c0848531080a) (w 0x14a40b7802f0652 0xca40e3402f8002 0xbc022c45f0063 0x21a017c52902de)) (q (w 0x3a40f285210ac6 0x14c400181b104e2 0x601780d30002 0x5c429181790de9) (w 0xbe298800102de 0x14c40f882ad0db9 0x408c80950002 0x165c29180d308a6)))))))) (q (q (q (q (q (q (q (w 0x148c0bc802f0a42 0x4298816f02e2 0xbe0b78529008a 0xc04042834504e5) (w 0x167c1f280dd00ca 0x145422a81930b1a 0x14c4290807b03fa 0xbc1a185350002)) (q (w 0x17c35180288097 0x11542e9805b022e 0x7ac28a836e8053 0x14d400085310052) (w 0xbc00185270686 0x12c0d7823301a6 0x84c106818e8053 0xa4291805700f6))) (q (q (w 0xd0c29a80010a62 0x14c41468137005e 0x14a014c0d3005e 0xca406c852700fa) (w 0xe4c28d80bd012a 0x5e42f584530232 0xb7c36984a30a42 0xa429484050d06)) (q (w 0x40b781710a46 0x1312025c53101a6 0x74c087803b01f6 0xb7c025819d042a) (w 0x14c420286830da6 0x5c429180290002 0xc0d8403b82de 0xee069803b0097)))) (q (q (q (w 0x177c0ad805d00a9 0x3042028667029e 0x34c001807b0d9a 0xa401d802f04e2) (w 0x7a000c0010a62 0x584093812b022a 0x7e2dc8159023a 0xa60fd83ed0b19)) (q (w 0x133a013c173004d 0xb741a9865d058e 0x14842da8122805f 0x14bc2948523003e) (w 0x3b401a403b8002 0xec293802d0a56 0x148c00f8521051a 0x34c000852f0a52))) (q (q (w 0xb6066802e803f 0xb421b862d0985 0xbe066867d0b2a 0x10e42a186930759) (w 0x111c296866b04ae 0x120417483290a4e 0x40ac85b900a2 0xd4017852a806b)) (q (w 0x2540e5402f820e 0x34c12f8025042a 0x940178534804b 0x14bc33f85210b72) (w 0x17c2012c529003e 0x7c01287250562 0x5c40b2852a803f 0x19bc012c28d0a6a))))) (q (q (q (q (w 0x78429480bf0a46 0xb40ea402f803e 0xb6194852b03e2 0x7c0f0802f0a52) (w 0x7bc0e08680803f 0x146c04a80ba806b 0x4f401a852109fa 0xbc294852f003e)) (q (w 0x159418a8294803f 0x100c16a83a90756 0x113421584310a5a 0x15742cf858d07ba) (w 0x14d4000852f02b2 0x7c00185270686 0x121c0fe819301a6 0xd0c29a80c50a56))) (q (q (w 0x148c00f8001023a 0x13a017c52f0122 0xdba01dc4550d46 0xc293803b0052) (w 0x163404c820d056a 0x420d825f0aba 0xbc1a1853503e6 0x148a00fc0d3003e)) (q (w 0xc42954025804a 0x14a4012845f0cde 0x149c0eb80a0805f 0x14a429a802d0063) (w 0xe540f3402d805e 0x1b2c1a886550aee 0x18d40a4404f88aa 0x51c1d182570cea)))) (q (q (q (w 0x2fc293870704a2 0x157410782b5009e 0xb40de845503e6 0x7c000841b005e) (w 0xe8c071402d8a52 0x27c010817c805f 0xbc296812f01e2 0x1c04b8039001a)) (q (w 0x7ec13a85210ac6 0x4291811d004a 0xb409e8529003e 0x13a405183c4801b) (w 0x10ec32786cb01ee 0x1cc09f81a5086e 0x165416e835300da 0x8b40f780cd0636))) (q (q (w 0x14ac063851b027a 0xb401a85210652 0xc4294800d003e 0x50c12e4021801a) (w 0x14d42ae858d0562 0xb400681ef0042 0x2ac0118174801b 0x86366827100d6)) (q (w 0x14ac0b58487030d 0xbc4003807f070e 0x12cc01085210ac6 0x2ac03586cd0996) (w 0xc0d882710002 0x148c069801f001a 0x14ac16a818c8043 0xf7426c807f0026)))))) (q (q (q (q (q (w 0x130429085630a5a 0xa403586cd0b1a 0x9c400080ab04ea 0x6c401081fb0a46) (w 0x34069801f0006 0x133c37980ac8027 0x1ac366855d0182 0x6c40f982710156)) (q (w 0x34c00f800d0006 0x3cc2c740218026 0x2a4060402388aa 0x6c400980210226) (w 0x34c00f800d0006 0x340e7873c801b 0x72407b81668027 0x6ac0ca81970032))) (q (q (w 0x14b406f850109de 0x4c2908095088e 0x31c22982330232 0x4e0f880d3001a) (w 0x111c29681c3081d 0x6600680010902 0x9400c80130a55 0x2d42ce40138a6a)) (q (w 0x4a00cc4550c5a 0x114009401f8cde 0x4e294801f0a56 0xdba00fc07103b5) (w 0x149c000841b011a 0x34c00680130006 0x34c06b80128043 0x37c00c8026804b)))) (q (q (q (w 0xc0d88021004a 0x106c006801301a6 0x20c25f40198002 0xe1c2f4821f0432) (w 0xc0d880190c06 0x66069800d0026 0x65c01f80410215 0x4c409c804702f6)) (q (w 0x6c422a801900de 0x34c00680130006 0x83415a803a8033 0x1d42c6855d0132) (w 0x148436a817a8043 0x1d405b80210416 0x6411981f30232 0x6c4000841b08a6))) (q (q (w 0x34c00680130006 0xa8c00f84c28033 0x15da00fc0d30006 0x54c0fa80430102) (w 0x5cc03c402180d6 0x133c00f802101be 0xc36680ab00d6 0x54a00fc27101a6)) (q (w 0xbc09c80230086 0x1b34055806b003e 0x6413880d30006 0x3400980030362) (w 0x606980010836 0x361f086650841 0x4e11c83eb0c6d 0xaa00cc11d0b0d))))) (q (q (q (q (w 0x7e06f814d0c72 0x34a010c0010219 0x8e06d8001047e 0xef2012c001011d) (w 0x9429381e106ba 0x9e29480210a56 0x149a014c00101a9 0xae1be85cf004a)) (q (w 0xb6c17082870b5d 0xa4293835d073a 0x2c4112851904fe 0x7e4010852b0192) (w 0x14840f185250a62 0x9c0f88523001e 0x429480230a6a 0xac28d400f81a6))) (q (q (w 0x14a4010852b001e 0x1c0b08242801f 0xa1c23b800c800f 0x148400280ff003a) (w 0x50407380cf000e 0x10d421c801b0a32 0x124424583110196 0xa429381e106ba)) (q (w 0x7e429181710a56 0x9c0f181fd03e2 0x14a2002c0b1001e 0xac29540078042) (w 0x14a4002851b000e 0xc4c198818a800b 0x34c00280010a4a 0x8fc29540078a56)))) (q (q (q (w 0x6c2006c0d30002 0x149c00383050cde 0x1606980050006 0x14b401281570a4d) (w 0x1e294800d000a 0x1e00380230029 0x400181fd003d 0x34c00280070096)) (q (w 0x6069800701ae 0x409240058236 0x360008060800f 0x81a007c0010221) (w 0x405c40158002 0x7600081508037 0x1ca200fc00101d5 0x409440218002))) (q (q (w 0x9600080588047 0x342013c0010275 0x409a40298002 0x6000812c8057) (w 0xda016c0770135 0xbe1b28355013a 0x149a018c1d90a45 0x137c0ae400f801e)) (q (w 0xdec12c40358cae 0x14ac1528020806f 0xdd405240398a46 0x98c2b7403b869e) (w 0xdc1ce868905aa 0xa04024851904fe 0xf7401d80790a5e 0x1194127811d0192))))))) (q (q (q (q (q (w 0x7b426f80250a62 0xac2ae808b03fe 0xa0c00284550a5a 0x3c00383050a6a) (w 0xd7400d40258072 0x95c00e8535002a 0x3c29680250a4a 0x5600280390056)) (q (w 0x148401381dd0a35 0xe400780150037 0xf424740158a56 0x4842d8817f02da) (w 0x66c05380fd023e 0xc2c13083ab074e 0x16ac2e8814b0166 0x14d4141845509be))) (q (q (w 0x14119852d060a 0xba003c01b000e 0x14aa00dc14500d2 0xe40078015000e) (w 0x12c29940078a52 0x1c0d38007002b 0x142964007809a 0x1e003852a803b)) (q (w 0x4cc33c40258066 0x62010c021004a 0x19d200cc2ef0192 0x1dc18184010022) (w 0x6d40db8063077e 0x1e42748199014e 0x11541d180130516 0x15241c083890ade)))) (q (q (q (w 0x8c40004011843a 0x442974001801a 0x6415b852502b2 0x5c422f856f0806) (w 0xa4000851b043a 0x121c0d7811d0056 0x1a000c005000e 0x3840164005865a)) (q (w 0x13a409880f90c5a 0x3610e801d0b26 0x3400280110a49 0x152c2b783890702) (w 0x40448455043a 0x1c29181710a62 0x1600e80210a52 0x85c344801b0295))) (q (q (w 0xd432b81a10436 0xcb4293852504ae 0x404480050652 0x14c400e85290726) (w 0x84291817108aa 0x8c2074001800e 0x5c4000801f047e 0x14a400e80070a46)) (q (w 0x1c294800b0042 0x4001800e8003 0x1c19980038a66 0xcd40c48524800b) (w 0x1c0028527002e 0x60018001003a 0xe29a8031000d 0xc29080090a45))))) (w 0xe01080070a6a 0xc00e808b0001 0x40458453002a 0x268533003a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2691904 : (runProg 5 (evenMask 217) (s2691904,get4 s2691904 0) p2691904).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  intro h12 h14 h28 h44 h52 h58 h59 h63 h64 h76 h108 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2691904 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1527,(R Z2804 u117 117),(R u1 Z3 1)⟩,⟨Z524,Z1799,Z3304,Z524⟩,⟨Z946,(R u57 Z2080 57),Z3773,Z946⟩,⟨Z1213,(R u63 Z2398 63),Z1213,Z1213⟩⟩,⟨⟨(R u65 Z65 65),Z1574,(R (R (R Z2880 u52 52) u64 64) u184 184),(R u65 Z65 65)⟩,⟨(R (R Z666 u69 69) u78 78),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3425,(R (R Z666 u69 69) u78 78)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3924 u12 12) u76 76),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1296,Z2485,Z1296,Z1296⟩⟩,⟨⟨Z157,Z1646,(R u122 (R u121 Z2973 121) 122),Z157⟩,⟨(R u14 Z780 14),(R u37 Z1959 37),Z3522,(R u14 Z780 14)⟩,⟨(R u21 Z1078 21),(R u37 Z2290 37),Z4122,(R u21 Z1078 21)⟩,⟨Z1375,(R (R (R Z2615 u52 52) u59 59) u179 179),Z1375,Z1375⟩⟩,⟨⟨(R u1 Z420 1),Z1732,Z3166,(R u1 Z420 1)⟩,⟨Z899,Z2026,Z3645,Z899⟩,⟨(R u85 Z1156 85),(R u14 Z2344 14),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R (R Z1496 u89 89) u125 125),Z2765,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1541,(R u63 Z2815 63),(R u65 Z21 65)⟩,⟨Z530,(R Z1813 u97 97),Z3317,Z530⟩,⟨(R Z959 u17 17),Z2135,Z3816,(R Z959 u17 17)⟩,⟨Z1222,(R u63 Z2402 63),Z1222,Z1222⟩⟩,⟨⟨(R u1 Z90 1),Z1585,Z2889,(R u1 Z90 1)⟩,⟨(R u14 Z683 14),Z1905,Z3488,(R u14 Z683 14)⟩,⟨Z1036,(R u108 Z2250 108),(R (R Z3930 u12 12) u76 76),Z1036⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2548,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z186,Z1656,(R u122 (R u121 Z2978 121) 122),Z186⟩,⟨(R u14 Z791 14),(R u37 Z1970 37),Z3551,(R u14 Z791 14)⟩,⟨(R u21 Z1083 21),(R u101 Z2317 101),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R (R Z1391 u89 89) u123 123),(R (R Z2641 u113 113) u123 123),(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R Z1759 u97 97),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R Z455 u89 89) u105 105)⟩,⟨(R Z906 u17 17),Z2035,Z3665,(R Z906 u17 17)⟩,⟨(R u85 Z1168 85),(R u14 Z2348 14),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u14 Z1506 14),Z2769,(R u14 Z1506 14),(R u14 Z1506 14)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u63 Z1560 63),Z2838,(R u1 Z38 1)⟩,⟨(R Z534 u12 12),Z1825,Z3322,(R Z534 u12 12)⟩,⟨Z971,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3825,Z971⟩,⟨Z1228,(R Z2432 u127 127),Z1228,Z1228⟩⟩,⟨⟨(R u1 Z104 1),(R Z1605 u127 127),Z2911,(R u1 Z104 1)⟩,⟨Z724,(R u37 Z1910 37),Z3496,Z724⟩,⟨(R u21 Z1044 21),(R u108 Z2260 108),(R (R Z3936 u12 12) u76 76),(R u21 Z1044 21)⟩,⟨Z1353,(R (R (R Z2565 u52 52) u58 58) u178 178),Z1353,Z1353⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z1723,(R u122 (R u121 Z2982 121) 122),(R (R Z295 u69 69) u78 78)⟩,⟨Z813,(R Z1983 u167 167),Z3608,Z813⟩,⟨Z1128,Z2332,Z1128,Z1128⟩,⟨Z1425,Z2677,Z1425,Z1425⟩⟩,⟨⟨Z469,Z1773,(R Z3208 u125 125),Z469⟩,⟨Z925,Z2055,Z3689,Z925⟩,⟨Z1193,(R Z2377 u78 78),Z1193,Z1193⟩,⟨(R u14 Z1512 14),(R Z2777 u53 53),(R u14 Z1512 14),(R u14 Z1512 14)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u63 Z1569 63),(R (R Z2858 u117 117) u127 127),(R u1 Z44 1)⟩,⟨(R Z644 u5 5),(R (R (R Z1843 u44 44) u52 52) u164 164),Z3328,(R Z644 u5 5)⟩,⟨Z989,Z2185,(R (R Z3895 u12 12) u76 76),Z989⟩,⟨(R u57 Z1248 57),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2926 57),(R u65 Z130 65)⟩,⟨Z754,(R u101 Z1936 101),Z3506,Z754⟩,⟨(R u85 Z1062 85),(R u108 (R Z2275 u76 76) 108),Z4067,(R u85 Z1062 85)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2606,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R Z349 u69 69),Z1727,(R u57 Z3112 57),(R Z349 u69 69)⟩,⟨Z894,Z2017,Z3632,Z894⟩,⟨(R u21 Z1133 21),(R u14 Z2339 14),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u21 Z1452 21),Z2692,(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩,⟨⟨Z479,Z1785,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z479⟩,⟨Z941,(R u57 Z2067 57),Z3755,Z941⟩,⟨Z1200,(R u63 Z2388 63),Z1200,Z1200⟩,⟨(R u14 Z1517 14),Z2794,(R u14 Z1517 14),(R u14 Z1517 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1530,Z2806,(R u1 Z9 1)⟩,⟨Z525,Z1801,Z3305,Z525⟩,⟨Z954,(R Z2086 u33 33),Z3774,Z954⟩,⟨Z1216,(R u63 Z2399 63),Z1216,Z1216⟩⟩,⟨⟨(R u65 Z67 65),Z1580,(R (R (R Z2881 u52 52) u64 64) u184 184),(R u65 Z67 65)⟩,⟨(R (R Z668 u69 69) u78 78),(R u101 Z1891 101),Z3427,(R (R Z668 u69 69) u78 78)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3925 u12 12) u76 76),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1305,(R u57 Z2490 57),Z1305,Z1305⟩⟩,⟨⟨Z160,Z1653,(R u122 (R u121 Z2975 121) 122),Z160⟩,⟨(R u14 Z781 14),(R u37 Z1960 37),Z3524,(R u14 Z781 14)⟩,⟨(R u21 Z1080 21),(R Z2299 u173 173),Z4146,(R u21 Z1080 21)⟩,⟨(R Z1388 u89 89),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z1388 u89 89),(R Z1388 u89 89)⟩⟩,⟨⟨(R u1 Z421 1),(R Z1734 u33 33),Z3178,(R u1 Z421 1)⟩,⟨Z901,Z2030,Z3649,Z901⟩,⟨(R u85 Z1159 85),(R u14 Z2345 14),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1500,Z2766,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1553,(R u63 Z2823 63),(R u65 Z25 65)⟩,⟨Z531,(R Z1814 u97 97),Z3318,Z531⟩,⟨(R Z962 u17 17),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3817,(R Z962 u17 17)⟩,⟨Z1223,Z2404,Z1223,Z1223⟩⟩,⟨⟨(R u1 Z92 1),Z1587,Z2907,(R u1 Z92 1)⟩,⟨(R u14 Z684 14),(R u37 Z1906 37),Z3491,(R u14 Z684 14)⟩,⟨Z1037,(R u108 Z2251 108),(R (R Z3931 u12 12) u76 76),Z1037⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2560,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z192 u76 76),Z1657,(R u122 (R u121 Z2979 121) 122),(R Z192 u76 76)⟩,⟨(R u14 Z792 14),(R u37 Z1971 37),Z3559,(R u14 Z792 14)⟩,⟨(R u21 Z1085 21),(R (R Z2325 u105 105) u125 125),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R (R Z1393 u89 89) u123 123),(R (R Z2642 u113 113) u123 123),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨Z459,Z1765,(R (R Z3182 u64 64) u190 190),Z459⟩,⟨(R Z908 u17 17),Z2043,Z3666,(R Z908 u17 17)⟩,⟨Z1187,(R u14 Z2349 14),Z1187,Z1187⟩,⟨Z1507,Z2770,Z1507,Z1507⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u63 Z1562 63),Z2839,(R u1 Z39 1)⟩,⟨Z554,Z1831,Z3323,Z554⟩,⟨Z980,Z2170,Z3854,Z980⟩,⟨(R u57 Z1239 57),Z2435,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z126 65),Z1606,(R u57 Z2923 57),(R u65 Z126 65)⟩,⟨Z727,(R u37 Z1911 37),Z3500,Z727⟩,⟨(R u21 Z1046 21),(R u108 Z2261 108),(R (R Z3937 u12 12) u76 76),(R u21 Z1046 21)⟩,⟨Z1358,(R (R (R Z2567 u52 52) u58 58) u178 178),Z1358,Z1358⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z1724,Z3052,(R (R Z297 u69 69) u78 78)⟩,⟨Z823,(R u101 Z1996 101),Z3610,Z823⟩,⟨Z1129,(R u14 Z2333 14),Z1129,Z1129⟩,⟨Z1431,Z2679,Z1431,Z1431⟩⟩,⟨⟨(R u14 Z476 14),Z1774,(R u63 Z3225 63),(R u14 Z476 14)⟩,⟨(R Z931 u81 81),Z2056,Z3690,(R Z931 u81 81)⟩,⟨Z1194,Z2382,Z1194,Z1194⟩,⟨Z1513,(R Z2778 u53 53),Z1513,Z1513⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u63 Z1571 63),Z2859,(R u1 Z45 1)⟩,⟨Z660,(R (R (R Z1844 u44 44) u52 52) u164 164),Z3351,Z660⟩,⟨Z990,Z2188,(R (R Z3919 u12 12) u76 76),Z990⟩,⟨(R u57 Z1251 57),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨Z141,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 Z2927 57),Z141⟩,⟨Z775,(R u101 Z1937 101),Z3517,Z775⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z2278 37),Z4071,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2607,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R Z376 u136 136),Z1728,(R u63 (R u57 Z3117 57) 63),(R Z376 u136 136)⟩,⟨Z896,Z2020,Z3635,Z896⟩,⟨(R u21 Z1140 21),Z2341,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u21 Z1458 21),Z2699,(R u21 Z1458 21),(R u21 Z1458 21)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z1788 u33 33),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R (R Z508 u76 76) u78 78)⟩,⟨Z943,(R u57 Z2070 57),Z3756,Z943⟩,⟨Z1201,(R u63 Z2390 63),Z1201,Z1201⟩,⟨Z1518,Z2795,Z1518,Z1518⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1537,(R u63 Z2811 63),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z528,Z1808,Z3306,Z528⟩,⟨Z956,Z2117,Z3810,Z956⟩,⟨Z1217,Z2400,Z1217,Z1217⟩⟩,⟨⟨Z87,Z1582,(R (R (R Z2884 u52 52) u64 64) u184 184),Z87⟩,⟨(R u14 Z674 14),(R u101 Z1895 101),Z3430,(R u14 Z674 14)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u108 Z2205 108),(R (R Z3928 u12 12) u76 76),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2511 u17 17) u33 33) u53 53),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z163 u12 12),Z1654,(R u122 (R u121 Z2976 121) 122),(R Z163 u12 12)⟩,⟨Z786,(R u37 Z1961 37),Z3525,Z786⟩,⟨(R u21 Z1081 21),(R u101 Z2304 101),Z4152,(R u21 Z1081 21)⟩,⟨(R (R Z1389 u89 89) u123 123),(R (R (R Z2618 u52 52) u59 59) u179 179),(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩⟩,⟨⟨(R Z429 u137 137),(R Z1735 u33 33),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z429 u137 137)⟩,⟨Z903,Z2031,Z3661,Z903⟩,⟨(R u85 Z1166 85),Z2346,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1501,Z2767,Z1501,Z1501⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u63 Z1557 63),(R u63 Z2824 63),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z532,Z1818,Z3319,Z532⟩,⟨Z967,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3820,Z967⟩,⟨Z1225,Z2409,Z1225,Z1225⟩⟩,⟨⟨(R u1 Z102 1),Z1591,Z2908,(R u1 Z102 1)⟩,⟨(R u14 Z690 14),(R u37 Z1907 37),Z3493,(R u14 Z690 14)⟩,⟨Z1040,(R u108 Z2254 108),(R (R Z3932 u12 12) u76 76),Z1040⟩,⟨(R Z1335 u89 89),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z1335 u89 89),(R Z1335 u89 89)⟩⟩,⟨⟨(R Z193 u76 76),Z1658,(R u122 (R u121 Z2980 121) 122),(R Z193 u76 76)⟩,⟨(R u14 Z793 14),(R u37 Z1972 37),Z3560,(R u14 Z793 14)⟩,⟨(R u85 Z1106 85),Z2329,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1421,(R Z2643 u113 113),Z1421,Z1421⟩⟩,⟨⟨(R u14 Z465 14),Z1770,(R (R Z3183 u58 58) u190 190),(R u14 Z465 14)⟩,⟨Z921,Z2049,Z3668,Z921⟩,⟨Z1188,Z2358,Z1188,Z1188⟩,⟨(R u14 Z1510 14),Z2771,(R u14 Z1510 14),(R u14 Z1510 14)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u63 Z1563 63),Z2851,(R u1 Z42 1)⟩,⟨Z557,(R (R (R Z1839 u44 44) u52 52) u164 164),Z3325,Z557⟩,⟨Z982,Z2181,Z3866,Z982⟩,⟨(R u57 Z1242 57),Z2439,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z2924 57),(R u65 Z128 65)⟩,⟨Z736,(R u37 Z1913 37),Z3501,Z736⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u108 Z2266 108),(R (R Z3938 u12 12) u76 76),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2590 u113 113),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R Z326 u5 5),Z1725,(R u63 (R u57 Z3106 57) 63),(R Z326 u5 5)⟩,⟨(R (R Z825 u76 76) u78 78),Z2011,Z3611,(R (R Z825 u76 76) u78 78)⟩,⟨(R u21 Z1130 21),Z2335,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R Z1446 u76 76),Z2680,(R Z1446 u76 76),(R Z1446 u76 76)⟩⟩,⟨⟨(R u14 Z477 14),Z1775,(R u63 Z3227 63),(R u14 Z477 14)⟩,⟨(R Z934 u81 81),Z2057,Z3701,(R Z934 u81 81)⟩,⟨Z1195,(R u63 Z2385 63),Z1195,Z1195⟩,⟨Z1515,Z2790,Z1515,Z1515⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u63 Z1572 63),Z2862,(R u65 Z62 65)⟩,⟨Z663,(R u108 Z1862 108),Z3384,Z663⟩,⟨Z995,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3922 u12 12) u76 76),Z995⟩,⟨(R Z1256 u17 17),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z1256 u17 17),(R Z1256 u17 17)⟩⟩,⟨⟨Z147,Z1635,(R u57 Z2928 57),Z147⟩,⟨Z776,(R u101 Z1940 101),Z3519,Z776⟩,⟨Z1076,(R u37 Z2284 37),Z4072,Z1076⟩,⟨Z1372,Z2610,Z1372,Z1372⟩⟩,⟨⟨(R u1 Z408 1),Z1729,(R u63 (R u57 Z3118 57) 63),(R u1 Z408 1)⟩,⟨Z897,Z2022,Z3639,Z897⟩,⟨(R u21 Z1142 21),(R u14 Z2342 14),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u85 Z1481 85),Z2753,(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z1796,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R (R Z511 u76 76) u78 78)⟩,⟨Z944,(R u57 Z2074 57),Z3765,Z944⟩,⟨Z1205,(R u63 Z2392 63),Z1205,Z1205⟩,⟨(R u14 Z1519 14),Z2797,(R u14 Z1519 14),(R u14 Z1519 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1539,(R u63 Z2814 63),(R u65 Z19 65)⟩,⟨Z529,Z1811,Z3310,Z529⟩,⟨(R Z957 u17 17),Z2124,Z3813,(R Z957 u17 17)⟩,⟨Z1219,(R u63 Z2401 63),Z1219,Z1219⟩⟩,⟨⟨Z88,Z1584,(R (R (R Z2885 u52 52) u64 64) u184 184),Z88⟩,⟨(R u14 Z681 14),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3446,(R u14 Z681 14)⟩,⟨Z1029,(R (R Z2222 u105 105) u123 123),(R (R Z3929 u12 12) u76 76),Z1029⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2547,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z183,Z1655,(R u122 (R u121 Z2977 121) 122),Z183⟩,⟨Z787,(R u37 Z1969 37),Z3545,Z787⟩,⟨(R u21 Z1082 21),(R u101 Z2311 101),(R u21 Z1082 21),(R u21 Z1082 21)⟩,⟨(R (R Z1390 u89 89) u123 123),(R (R (R Z2619 u52 52) u59 59) u179 179),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩⟩,⟨⟨(R u65 Z443 65),(R Z1737 u33 33),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u65 Z443 65)⟩,⟨(R Z904 u17 17),Z2034,Z3663,(R Z904 u17 17)⟩,⟨(R u85 Z1167 85),(R u14 Z2347 14),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1504,Z2768,Z1504,Z1504⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1558,(R Z2829 u53 53),(R u1 Z37 1)⟩,⟨(R Z533 u12 12),Z1822,Z3321,(R Z533 u12 12)⟩,⟨Z970,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3823,Z970⟩,⟨Z1226,Z2426,Z1226,Z1226⟩⟩,⟨⟨(R u1 Z103 1),Z1596,Z2910,(R u1 Z103 1)⟩,⟨(R (R u14 Z692 14) u142 142),(R u37 Z1908 37),Z3495,(R (R u14 Z692 14) u142 142)⟩,⟨Z1041,(R u108 Z2255 108),(R (R Z3933 u12 12) u76 76),Z1041⟩,⟨Z1341,(R (R (R Z2563 u52 52) u58 58) u178 178),Z1341,Z1341⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z1712,(R u122 (R u121 Z2981 121) 122),(R (R Z294 u69 69) u78 78)⟩,⟨Z811,(R u37 Z1974 37),Z3561,Z811⟩,⟨(R u85 Z1111 85),Z2330,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1422,(R (R Z2644 u113 113) u123 123),Z1422,Z1422⟩⟩,⟨⟨(R u14 Z466 14),Z1771,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u14 Z466 14)⟩,⟨Z924,Z2054,Z3670,Z924⟩,⟨Z1189,Z2369,Z1189,Z1189⟩,⟨Z1511,(R Z2776 u53 53),Z1511,Z1511⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u63 Z1566 63),(R (R Z2856 u117 117) u127 127),(R u1 Z43 1)⟩,⟨Z558,(R (R (R Z1842 u44 44) u52 52) u164 164),Z3327,Z558⟩,⟨(R Z985 u81 81),Z2183,Z3868,(R Z985 u81 81)⟩,⟨(R u57 Z1245 57),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u57 Z2925 57),(R u65 Z129 65)⟩,⟨Z751,(R u101 Z1934 101),Z3505,Z751⟩,⟨(R u85 Z1060 85),(R u108 (R Z2273 u76 76) 108),Z4063,(R u85 Z1060 85)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2594,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z334,Z1726,(R u57 Z3111 57),Z334⟩,⟨Z883,Z2016,Z3613,Z883⟩,⟨(R u21 Z1131 21),(R u14 Z2336 14),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u21 Z1449 21),Z2686,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨(R u14 Z478 14),Z1782,(R u63 Z3231 63),(R u14 Z478 14)⟩,⟨Z936,Z2060,Z3752,Z936⟩,⟨Z1197,Z2387,Z1197,Z1197⟩,⟨(R u14 Z1516 14),Z2793,(R u14 Z1516 14),(R u14 Z1516 14)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u63 Z1573 63),Z2863,(R u65 Z64 65)⟩,⟨(R (R Z665 u69 69) u78 78),Z1867,Z3424,(R (R Z665 u69 69) u78 78)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3923 u12 12) u76 76),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1288,(R u108 Z2474 108),Z1288,Z1288⟩⟩,⟨⟨Z151,Z1640,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z151⟩,⟨Z777,Z1957,Z3521,Z777⟩,⟨(R u21 Z1077 21),(R u37 Z2287 37),Z4112,(R u21 Z1077 21)⟩,⟨Z1373,Z2613,Z1373,Z1373⟩⟩,⟨⟨(R u1 Z414 1),Z1730,Z3158,(R u1 Z414 1)⟩,⟨Z898,Z2023,Z3641,Z898⟩,⟨(R u21 Z1144 21),Z2343,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u85 Z1487 85),Z2764,(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨Z512,Z1797,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z512⟩,⟨Z945,(R u57 Z2076 57),Z3769,Z945⟩,⟨Z1206,(R u63 Z2394 63),Z1206,Z1206⟩,⟨(R u14 Z1520 14),(R Z2802 u117 117),(R u14 Z1520 14),(R u14 Z1520 14)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2691904 ok2691904)
