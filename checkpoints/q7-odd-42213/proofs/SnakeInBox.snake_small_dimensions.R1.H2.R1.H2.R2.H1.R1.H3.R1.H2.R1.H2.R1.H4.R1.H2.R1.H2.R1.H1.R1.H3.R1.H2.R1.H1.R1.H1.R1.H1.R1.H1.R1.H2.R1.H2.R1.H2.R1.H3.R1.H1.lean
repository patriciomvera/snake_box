import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16912728094) (lf 57349) (lf 57349)) (lf 1053944579064430754) (lf 647235) (lf 2089087)) (node (node (lf 9887797121271134789636) (lf 12885778496) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 106114751766697) (lf 778311) (lf 3260709)) (node (lf 14496727176) (lf 35738221977645) (lf 8121032805) (lf 3244363)) (node (lf 1351717) (lf 70922862583869) (lf 1080995317913600174) (lf 3408249))) (node (node (node (lf 1597587) (lf 15302156388) (lf 1597587) (lf 1597587)) (lf 11611185293) (lf 6241755149) (lf 9408965512754617893054)) (node (node (lf 26939175854089) (lf 2064451) (lf 26939175854089) (lf 26939175854089)) (lf 12282405043) (lf 6241755165) (lf 3391789)) (node (lf 33537051025429) (lf 139101174472877) (lf 66528037642281) (lf 3408215)) (node (lf 125906229502117) (lf 1597507) (lf 1085498367919587536) (lf 3473791))) (node (node (node (lf 13221601413) (lf 109962437656616) (lf 13221601413) (lf 13221601413)) (lf 91277957943850287122137102) (lf 14966989007) (lf 3416479)) (node (node (lf 1204243) (lf 16107044971) (lf 1204243) (lf 1204243)) (lf 103366241173668) (lf 14967054545) (lf 3506487)) (node (lf 2214846491) (lf 35738356146207) (lf 893035) (lf 3514795)) (node (lf 1384489) (lf 125907571875973) (lf 1859763) (lf 15771762704))) (node (node (node (lf 40134926016521) (lf 16912908340) (lf 40134926016521) (lf 40134926016521)) (lf 62126769446959) (lf 132505178595529) (lf 3326229)) (node (lf 10537312389) (lf 4228358203) (lf 130307766132963) (lf 3440961)) (node (lf 35736342749213) (lf 140200686117047) (lf 139104396091597) (lf 3309933)) (node (lf 1044928033423917192) (lf 44535120437257) (lf 16712007896) (lf 10469859356)))) (node (node (node (node (lf 155655) (lf 12080021539) (lf 155655) (lf 155655)) (lf 7315267629) (lf 876635) (lf 69827243532351)) (node (node (lf 918828891648401540) (lf 16913006656) (lf 918828891648401540) (lf 918828891648401540)) (lf 132504104607917) (lf 2040025) (lf 3227943)) (node (lf 10404369013426366930962) (lf 11658630518499585654812) (lf 7584161865) (lf 3359055)) (node (lf 55528894308389) (lf 11806492703664705601584) (lf 70926084202545) (lf 3506553))) (node (node (node (lf 2483101701) (lf 16107462768) (lf 2483101701) (lf 2483101701)) (lf 15906218125) (lf 15906480325) (lf 70926621089857)) (node (node (lf 44532435656713) (lf 125357748158536) (lf 44532435656713) (lf 44532435656713)) (lf 12282388627) (lf 6376087583) (lf 3227955)) (node (lf 51129505521685) (lf 139100905906333) (lf 132506789388489) (lf 3539287)) (node (lf 1368103) (lf 1614019) (lf 1085497268139327664) (lf 85771570872336))) (node (node (node (lf 7231862348606289805445) (lf 136350717116456) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040468655) (lf 16040714439) (lf 3211529)) (node (node (lf 417811) (lf 2064491) (lf 417811) (lf 417811)) (lf 103366241058964) (lf 1818832) (lf 3178813)) (node (lf 52231030448159) (lf 69823216705567) (lf 1941739) (lf 3506533)) (node (lf 26940786647049) (lf 1630279) (lf 17114783927) (lf 139647641436176))) (node (node (node (lf 9731907719) (lf 13087719478) (lf 9731907719) (lf 9731907719)) (lf 35737416605713) (lf 16174948557) (lf 3277079)) (node (lf 253971) (lf 4228341811) (lf 1044961022799544484) (lf 3178821)) (node (lf 1297071879269629980) (lf 105015911309471) (lf 8855504637150434525356) (lf 3342703)) (node (lf 368675) (lf 12101532526851584983048) (lf 8255135803) (lf 139648446742556)))) (node (node (node (node (lf 1106053) (lf 12885426211) (lf 1106053) (lf 1106053)) (lf 4094009357) (lf 1679437) (lf 14093889002893577273406)) (node (node (lf 9961593105864873598982) (lf 15301640259) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 7084346957107568115856) (lf 8255152219) (lf 3424553)) (node (lf 120407194837147) (lf 106115557187741) (lf 7047028777) (lf 3293521)) (node (lf 88253503491431971867082756) (lf 11806492703664571285536) (lf 111225898279995991999184944) (lf 3277179))) (node (node (node (lf 4630683653) (lf 2064547) (lf 4630683653) (lf 4630683653)) (lf 3288719375) (lf 1695823) (lf 3195139)) (node (node (lf 82209907429036952849072136) (lf 16913072200) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 29140480991253) (lf 12913288357382577569822) (lf 3391797)) (node (lf 85835946946058649289785356) (lf 9298010295745849426076) (lf 128108474212521) (lf 3244381)) (node (lf 2751782919) (lf 1613893) (lf 203417839222834) (lf 98965710602256))) (node (node (node (lf 319495) (lf 105565196386356) (lf 319495) (lf 319495)) (lf 12819226767) (lf 1712209) (lf 3326221)) (node (node (lf 1946329107) (lf 136355548954736) (lf 1946329107) (lf 1946329107)) (lf 4228309031) (lf 827491) (lf 3326269)) (node (lf 6375858207) (lf 96114251527134608856891438) (lf 62129722662989) (lf 3424615)) (node (lf 10920940892388331913224) (lf 4899528711) (lf 25233981561) (lf 92369446043676))) (node (node (node (lf 11342520453) (lf 131953610063926) (lf 11342520453) (lf 11342520453)) (lf 62125695639569) (lf 16174948497) (lf 3522845)) (node (lf 450567) (lf 94905178124558541550665754) (lf 6644359207) (lf 3342661)) (node (lf 303139) (lf 140200551833775) (lf 69826572574799) (lf 3457393)) (node (lf 483363) (lf 7969930299079227113608) (lf 16980598971) (lf 100066161770526)))) (node (node (node (node (lf 1204359) (lf 1335363) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 6241755205) (lf 1148555360443678910)) (node (node (lf 96217938911367) (lf 16107044931) (lf 96217938911367) (lf 96217938911367)) (lf 3959857203) (lf 14967070875) (lf 3244331)) (node (lf 981871590655615122) (lf 106115557138605) (lf 66527500738633) (lf 3473749)) (node (lf 125905692598437) (lf 12953567420) (lf 132507192107241) (lf 3359103))) (node (node (node (lf 11074084997) (lf 100066832859176) (lf 11074084997) (lf 11074084997)) (lf 7449468967) (lf 7449731143) (lf 3293443)) (node (node (lf 936828446616682632) (lf 131956697071716) (lf 936828446616682632) (lf 936828446616682632)) (lf 1387137825643986964) (lf 14966972575) (lf 3359031)) (node (lf 103364630364308) (lf 69823350956091) (lf 136904835670185) (lf 3211615)) (node (lf 96218610196615) (lf 6778626117) (lf 2023603) (lf 13087408144))) (node (node (node (lf 891803995215036551) (lf 125356405981236) (lf 891803995215036551) (lf 891803995215036551)) (lf 35737416622121) (lf 12396716465226540220488) (lf 3326223)) (node (node (lf 3556941829) (lf 139654620758136) (lf 3556941829) (lf 3556941829)) (lf 135252682399922) (lf 13134568226422340206660) (lf 3309887)) (node (lf 122058542669978) (lf 106115691405471) (lf 13429720636300764741676) (lf 3178861)) (node (lf 97318121808009) (lf 113263053914246) (lf 136905708339416) (lf 10469531676))) (node (node (node (lf 13490266249) (lf 12885450816) (lf 13490266249) (lf 13490266249)) (lf 97318524493969) (lf 22817767492) (lf 3244321)) (node (lf 14496727176) (lf 1548349) (lf 1612345847780524070) (lf 3457353)) (node (lf 1351843) (lf 9371810785588751548590) (lf 110621361578709332567638062) (lf 3391859)) (node (lf 1532077) (lf 647245) (lf 139105000063164) (lf 109961766567966))))) (node (node (node (node (node (lf 155653) (lf 139648580960286) (lf 155653) (lf 155653)) (lf 1417261) (lf 745551) (lf 70927023824991)) (node (node (lf 86321394720901) (lf 15772155968) (lf 86321394720901) (lf 86321394720901)) (lf 97318390276241) (lf 22952001606) (lf 3309861)) (node (lf 32437673631771) (lf 35738221977629) (lf 7047258185) (lf 3260747)) (node (lf 29140078370853) (lf 35738221944865) (lf 1144045712696787118) (lf 3424633))) (node (node (node (lf 873787397950718084) (lf 1925155) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218149) (lf 14027432133) (lf 70927023808625)) (node (node (lf 44531361898505) (lf 2064579) (lf 44531361898505) (lf 44531361898505)) (lf 12550840499) (lf 1567303803656044572) (lf 3522861)) (node (lf 51129237069845) (lf 139101174472861) (lf 62129453998121) (lf 3424599)) (node (lf 125906229436549) (lf 565315) (lf 1085498367919587504) (lf 3506559))) (node (node (node (lf 11074183301) (lf 125355600674856) (lf 11074183301) (lf 11074183301)) (lf 11879702695) (lf 16040730831) (lf 3547567)) (node (node (lf 172051) (lf 16108052592) (lf 172051) (lf 172051)) (lf 103366241173652) (lf 14899937488) (lf 3522871)) (node (lf 2214846479) (lf 69823350956079) (lf 909419) (lf 3375461)) (node (lf 26940786663461) (lf 918844288368394372) (lf 1126035161941164210) (lf 131951059927056))) (node (node (node (lf 9740061023700435124228) (lf 139650057355316) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 35737416605737) (lf 16174948559) (lf 3162391)) (node (lf 12147990677) (lf 4094124083) (lf 130307766132901) (lf 3473729)) (node (lf 35736342749201) (lf 106115691307167) (lf 139104396091565) (lf 3342701)) (node (lf 1044931881915957384) (lf 12101532530700077023300) (lf 2056315) (lf 131951865233436)))) (node (node (node (node (lf 286727) (lf 12080930868) (lf 286727) (lf 286727)) (lf 4094009381) (lf 12175328519692063703106) (lf 69826438225983)) (node (node (lf 918828892453707908) (lf 139650862661696) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751733905) (lf 16711885001) (lf 3309863)) (node (lf 10404369013426501148690) (lf 11658617006051033448476) (lf 7584161833) (lf 3178833)) (node (lf 55528088969221) (lf 11806492703664705601568) (lf 70926084186161) (lf 3539321))) (node (node (node (lf 4630585349) (lf 16643981347) (lf 4630585349) (lf 4630585349)) (lf 1433647) (lf 13758931085) (lf 1729453183866896448)) (node (node (lf 82209907356971112272592904) (lf 13422649416) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 6863008549520194945170) (lf 8523604047) (lf 3277107)) (node (lf 51131384602653) (lf 7084401006900703232156) (lf 132506789388457) (lf 3359067)) (node (lf 30239724216359) (lf 1630403) (lf 1007715) (lf 9663963152))) (node (node (node (lf 1105927) (lf 16912810024) (lf 1105927) (lf 1105927)) (lf 12819226791) (lf 16040845519) (lf 3326217)) (node (node (lf 10403094675) (lf 2064619) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 14899937488) (lf 3244349)) (node (lf 2080595983) (lf 69823216672815) (lf 1958123) (lf 3539301)) (node (lf 10920940892388331929636) (lf 5302198343) (lf 2039929) (lf 86871887822876))) (node (node (node (lf 11342520455) (lf 109963377180726) (lf 11342520455) (lf 11342520455)) (lf 62126769446957) (lf 14027432081) (lf 3293463)) (node (lf 450579) (lf 8254906427) (lf 1062975421309026468) (lf 3227973)) (node (lf 1297071879269629968) (lf 140200551866551) (lf 1957999) (lf 3375473)) (node (lf 483373) (lf 12101532530700077023240) (lf 13946306040904549089338) (lf 10940039198)))) (node (node (node (node (lf 1204357) (lf 12886237248) (lf 1204357) (lf 1204357)) (lf 7315365933) (lf 5436448837) (lf 14093889002892771967038)) (node (node (lf 87420906365063) (lf 15302418532) (lf 87420906365063) (lf 87420906365063)) (lf 8855301943827497320616) (lf 6241869851) (lf 3457321)) (node (lf 102814874558611) (lf 139101174472891) (lf 66528037642341) (lf 3342673)) (node (lf 88255274378863047984037892) (lf 106115691421873) (lf 111225344864161882050265136) (lf 3309947))) (node (node (node (lf 4630814725) (lf 17046683683) (lf 4630814725) (lf 4630814725)) (lf 7449485359) (lf 5436465223) (lf 3227907)) (node (node (lf 82209907429036952849055752) (lf 139651399532616) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 33538661720085) (lf 17114587355) (lf 3473717)) (node (lf 85837127663781805736280076) (lf 1564735) (lf 136905372803273) (lf 3277149)) (node (lf 3691372583) (lf 5167980613) (lf 2056439) (lf 100065222246416))) (node (node (node (lf 581639) (lf 12080144436) (lf 581639) (lf 581639)) (lf 16040583343) (lf 62127843434569) (lf 3162383)) (node (node (lf 3556941843) (lf 16913399920) (lf 3556941843) (lf 3556941843)) (lf 1396149973036711974) (lf 1876069) (lf 3162431)) (node (lf 86441664369572614550798350) (lf 96114251527134608856825886) (lf 62129722662957) (lf 3457383)) (node (lf 97318121824421) (lf 647239) (lf 25233924200) (lf 98966515908636))) (node (node (node (lf 13490004101) (lf 136351656640566) (lf 13490004101) (lf 13490004101)) (lf 62126769446929) (lf 8855378520966094717072) (lf 3522847)) (node (lf 1252030385236361222) (lf 12819341499) (lf 7449665575) (lf 3375433)) (node (lf 319523) (lf 140200551833759) (lf 69826572574767) (lf 3482023)) (node (lf 876603) (lf 8560262138234951729288) (lf 17114816731) (lf 105563719991326)))) (node (node (node (node (lf 1335431) (lf 13422362659) (lf 1335431) (lf 1335431)) (lf 11879686285) (lf 7315497029) (lf 1148555360443547838)) (node (node (lf 927837190414786694) (lf 16107724912) (lf 927837190414786694) (lf 927837190414786694)) (lf 3557187603) (lf 16846119067) (lf 3260715)) (node (lf 981886983818403986) (lf 106115557138589) (lf 66527500738601) (lf 3490133)) (node (lf 99517145063557) (lf 106115624304816) (lf 132507192107217) (lf 3383707))) (node (node (node (lf 13221568645) (lf 105564391079976) (lf 13221568645) (lf 13221568645)) (lf 4228243471) (lf 5302181903) (lf 3318163)) (node (node (lf 936845489248256140) (lf 136354743648356) (lf 936845489248256140) (lf 936845489248256140)) (lf 11363464594523139899412) (lf 17114587295) (lf 3408183)) (node (lf 103364630364300) (lf 35738356211759) (lf 1117024664621449416) (lf 3293535)) (node (lf 100616656707719) (lf 6778560517) (lf 2056419) (lf 109960827043856))) (node (node (node (lf 1122313) (lf 12080472116) (lf 1122313) (lf 1122313)) (lf 26941189333009) (lf 12396576851988690042896) (lf 3522833)) (node (node (lf 10182836931262867980292) (lf 17047715966) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 135252212596902) (lf 13134568226422340206628) (lf 3350935)) (node (lf 999903581552459918) (lf 140200686117051) (lf 139104396091621) (lf 3195245)) (node (lf 128104984289445) (lf 1646665) (lf 16712122600) (lf 13087506460))) (node (node (node (lf 7379454313395251101828) (lf 13087801408) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132503030849705) (lf 186923151294484) (lf 3293473)) (node (lf 1769620) (lf 35738222026805) (lf 1612349146718060582) (lf 3490121)) (node (lf 1368227) (lf 9371810785588751483038) (lf 140203907735759) (lf 3539315)) (node (lf 1433763) (lf 630851) (lf 16980590780) (lf 125354929586206))))) (node (node (node (node (node (lf 286725) (lf 11274616867) (lf 286725) (lf 286725)) (lf 3288703013) (lf 876623) (lf 70927023824959)) (node (node (lf 112710479126669) (lf 131954281152576) (lf 112710479126669) (lf 112710479126669)) (lf 132503030833321) (lf 16711885001) (lf 3326245)) (node (lf 50029859676187) (lf 35738221912093) (lf 7047258153) (lf 3293515)) (node (lf 55528357437477) (lf 70922862567473) (lf 1974385) (lf 3449251))) (node (node (node (lf 1089541) (lf 1335403) (lf 1089541) (lf 1089541)) (lf 12684992653) (lf 15906513101) (lf 70927023808577)) (node (node (lf 18143082815497) (lf 17046683715) (lf 18143082815497) (lf 18143082815497)) (lf 12148170899) (lf 1826911) (lf 3522863)) (node (lf 51131384569883) (lf 139100905971885) (lf 66527500509225) (lf 3473751)) (node (lf 6641602578041397330052) (lf 581699) (lf 1085498367919390896) (lf 3539327))) (node (node (node (lf 13221666949) (lf 11275165736) (lf 13221666949) (lf 13221666949)) (lf 12819243183) (lf 14027448463) (lf 3383707)) (node (node (lf 3422724115) (lf 16643981419) (lf 3422724115) (lf 3422724115)) (lf 99517749035156) (lf 14899937488) (lf 3359035)) (node (lf 4228128799) (lf 69823350956063) (lf 876643) (lf 3391845)) (node (lf 22542605918217) (lf 1026930679425286276) (lf 17114800375) (lf 136349106503696))) (node (node (node (lf 9740205138888510980100) (lf 105565330604086) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 26941055115281) (lf 14027448465) (lf 3211543)) (node (lf 12147925125) (lf 4094124059) (lf 1062977070778040516) (lf 3522881)) (node (lf 35736342732817) (lf 140200686117039) (lf 139104127590605) (lf 3211631)) (node (lf 1044931881915941000) (lf 12101424440460528091144) (lf 8523833435) (lf 136349911810076)))) (node (node (node (node (lf 548883) (lf 12214255651) (lf 548883) (lf 548883)) (lf 3020201997) (lf 1794255) (lf 14093889002893577404510)) (node (node (lf 25840603766799) (lf 13422362691) (lf 25840603766799) (lf 25840603766799)) (lf 132504104607913) (lf 1794139) (lf 3375401)) (node (lf 87421711769747) (lf 11658630518499183001628) (lf 8121032777) (lf 3211601)) (node (lf 55528894341157) (lf 96718788228421268288176160) (lf 62129722499121) (lf 3187075))) (node (node (node (lf 4630618117) (lf 16644333688) (lf 4630618117) (lf 4630618117)) (lf 3288719399) (lf 15906480269) (lf 3162371)) (node (node (lf 82209907429028706310520840) (lf 131954818023496) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 1482805) (lf 6375989279) (lf 3309875)) (node (lf 51131384569877) (lf 9298023808194401697964) (lf 136904835899593) (lf 3391835)) (node (lf 3154452519) (lf 1728707) (lf 1007667) (lf 10939924496))) (node (node (node (lf 73735) (lf 139649252048936) (lf 73735) (lf 73735)) (lf 11745419407) (lf 16040714383) (lf 3178765)) (node (node (lf 945853788618653843) (lf 17046683755) (lf 945853788618653843) (lf 945853788618653843)) (lf 4228309043) (lf 1769680) (lf 3277117)) (node (lf 4228112411) (lf 69823216607263) (lf 2056427) (lf 3359079)) (node (lf 10920940888539839889416) (lf 5302198343) (lf 206716776947816) (lf 10469269532))) (node (node (node (lf 13490004103) (lf 125356540198966) (lf 13490004103) (lf 13490004103)) (lf 35737416572945) (lf 16174948553) (lf 3244315)) (node (lf 253959) (lf 3959840795) (lf 1062977070777794724) (lf 3260741)) (node (lf 1297071879269613584) (lf 140200551866527) (lf 8523751535) (lf 3408241)) (node (lf 483375) (lf 12101532530700077006856) (lf 17114833147) (lf 92369580261406)))) (node (node (node (node (lf 1335429) (lf 548899) (lf 1335429) (lf 1335429)) (lf 90673421238059478307602444) (lf 6241787981) (lf 14093884496544365527102)) (node (node (lf 96217938927759) (lf 876611) (lf 96217938927759) (lf 96217938927759)) (lf 1466419) (lf 8255168603) (lf 3522857)) (node (lf 120407194820755) (lf 139100906021045) (lf 62129454227529) (lf 3375445)) (node (lf 88255274414894044026257412) (lf 106115624304816) (lf 111225898279995991730552880) (lf 3342715))) (node (node (node (lf 9463472261) (lf 17046986878) (lf 9463472261) (lf 9463472261)) (lf 4228243495) (lf 6376005711) (lf 3252619)) (node (node (lf 114910844559497) (lf 15301697636) (lf 114910844559497) (lf 114910844559497)) (lf 1387141674136125476) (lf 14967070879) (lf 3506485)) (node (lf 103914386186389) (lf 35738356244535) (lf 136905372803241) (lf 3293533)) (node (lf 88858040197222780681601030) (lf 6778593349) (lf 2023651) (lf 105562780467216))) (node (node (node (lf 11208302727) (lf 13087703092) (lf 11208302727) (lf 11208302727)) (lf 16040452239) (lf 62127843418185) (lf 3244303)) (node (node (lf 1946329093) (lf 139654083887216) (lf 1946329093) (lf 1946329093)) (lf 104465887019174) (lf 59930162520133) (lf 3244351)) (node (lf 122608365592731) (lf 96114251522628260181950494) (lf 13429734148749317144652) (lf 3506535)) (node (lf 128104447402149) (lf 581639) (lf 206716776947816) (lf 100066027552796))) (node (node (node (lf 11342585993) (lf 16912924726) (lf 11342585993) (lf 11342585993)) (lf 91882494649641645491191824) (lf 119860928987282) (lf 3178785)) (node (lf 14563844233) (lf 12685107355) (lf 1612349146718289990) (lf 3408201)) (node (lf 417827) (lf 140200551768223) (lf 8523735119) (lf 3539313)) (node (lf 10994736881380318609442) (lf 8560262142083443769480) (lf 17114816699) (lf 10603749406)))) (node (node (node (node (lf 1597575) (lf 13423108168) (lf 1597575) (lf 1597575)) (lf 15906250925) (lf 5167947789) (lf 1148555359906676926)) (node (node (lf 927837191354318991) (lf 16643981379) (lf 927837191354318991) (lf 927837191354318991)) (lf 3959873587) (lf 1126021967331868826) (lf 3309867)) (node (lf 981886983952621714) (lf 139101174472885) (lf 57731139051561) (lf 3539285)) (node (lf 125906229469349) (lf 12953567408) (lf 132507057856721) (lf 3408255))) (node (node (node (lf 10000375941) (lf 11274838056) (lf 10000375941) (lf 10000375941)) (lf 7449600047) (lf 7449862223) (lf 3326211)) (node (node (lf 936845489248256136) (lf 16913301604) (lf 936845489248256136) (lf 936845489248256136)) (lf 1387141674136010772) (lf 140202699612319) (lf 3424567)) (node (lf 103364630315148) (lf 35738356211743) (lf 1080992018976014504) (lf 3318163)) (node (lf 100617059360903) (lf 97926681079912863791333380) (lf 2056403) (lf 125353990062096))) (node (node (node (lf 40134925950983) (lf 131953475846196) (lf 40134925950983) (lf 40134925950983)) (lf 62125695688745) (lf 12396716465226540220432) (lf 3178773)) (node (lf 10537312403) (lf 135252682399910) (lf 13134550210374361710628) (lf 3375425)) (node (lf 122058542669966) (lf 106115691372719) (lf 132507057823949) (lf 3244397)) (node (lf 128104447385737) (lf 44535120453701) (lf 16712122584) (lf 109961632350236))) (node (node (node (lf 24740957921293) (lf 109964048269376) (lf 24740957921293) (lf 24740957921293)) (lf 106114751783057) (lf 22817767444) (lf 3326241)) (node (lf 14496727176) (lf 35738222026781) (lf 1908841) (lf 3162443)) (node (lf 1466531) (lf 1581121) (lf 140203907735727) (lf 3252619)) (node (lf 1532079) (lf 745549) (lf 139105000063164) (lf 131951999451166))))) (node (node (node (node (node (lf 548869) (lf 11275624488) (lf 548869) (lf 548869)) (lf 4094042157) (lf 745539) (lf 70927023726687)) (node (node (lf 112710479093893) (lf 136352327729216) (lf 112710479093893) (lf 112710479093893)) (lf 106114751766673) (lf 1777865) (lf 3211559)) (node (lf 50031738740763) (lf 33538661785629) (lf 8121098345) (lf 3342667)) (node (lf 29139809902597) (lf 11806208975238779502624) (lf 62129856946225) (lf 3473785))) (node (node (node (lf 1409359877) (lf 16107044899) (lf 1409359877) (lf 1409359877)) (lf 15906349229) (lf 14027432077) (lf 70927023743041)) (node (node (lf 26940249612297) (lf 17047249022) (lf 26940249612297) (lf 26940249612297)) (lf 12550856883) (lf 8523604059) (lf 3244337)) (node (lf 33537319477269) (lf 139100905971869) (lf 136905372803301) (lf 3490135)) (node (lf 8412490009117514285188) (lf 811075) (lf 1085498367650955440) (lf 3342721))) (node (node (node (lf 13221798021) (lf 131952670539816) (lf 13221798021) (lf 13221798021)) (lf 11879702671) (lf 14966972615) (lf 3178761)) (node (node (lf 221203) (lf 16644923512) (lf 221203) (lf 221203)) (lf 846776247694688404) (lf 1818840) (lf 3440955)) (node (lf 6375612447) (lf 69823216705591) (lf 1007723) (lf 3457381)) (node (lf 26940786663433) (lf 1026932878448541828) (lf 16712130743) (lf 16912613392))) (node (node (node (lf 9740205152082650513412) (lf 12214362166) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 62125695672361) (lf 14027432137) (lf 3227927)) (node (lf 810733704834072708) (lf 8254890043) (lf 1062977070778040484) (lf 3547567)) (node (lf 1297054836638056464) (lf 140200686117023) (lf 139104127590573) (lf 3285391)) (node (lf 385069) (lf 99135754491495030974873608) (lf 8523833403) (lf 16912711708)))) (node (node (node (node (lf 9518817198302440767492) (lf 12215148598) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315234853) (lf 1053962173398220994) (lf 14093889002893577404478)) (node (node (lf 9961593105863934074886) (lf 13423370312) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 132503030800529) (lf 6376104027) (lf 3408169)) (node (lf 102815008792731) (lf 106115557187765) (lf 8121032745) (lf 3244369)) (node (lf 55528894275589) (lf 11806492703664705503264) (lf 111225898279995991999184976) (lf 3219847))) (node (node (node (lf 2483200005) (lf 2064419) (lf 2483200005) (lf 2483200005)) (lf 4228259887) (lf 1062963875027648652) (lf 3187075)) (node (node (lf 82209907429036952849072140) (lf 136352864600136) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 33538661834773) (lf 8523603999) (lf 3375413)) (node (lf 51131384569869) (lf 9298023808194401632412) (lf 136904835899561) (lf 3178845)) (node (lf 3691323431) (lf 1859779) (lf 811059) (lf 92368640737296))) (node (node (node (lf 4764803079) (lf 100067638165556) (lf 4764803079) (lf 4764803079)) (lf 16040452263) (lf 8781650092566125265038) (lf 3244301)) (node (node (lf 1220629) (lf 17047576702) (lf 1220629) (lf 1220629)) (lf 3691405351) (lf 1859683) (lf 3309885)) (node (lf 4228112399) (lf 96111964126363120197550110) (lf 1941613) (lf 3408231)) (node (lf 10920940892388331929608) (lf 598087) (lf 206716776947816) (lf 10940022812))) (node (node (node (lf 9731907717) (lf 12214689846) (lf 9731907717) (lf 9731907717)) (lf 62126769446953) (lf 14027399313) (lf 3277083)) (node (lf 450591) (lf 8254873627) (lf 7449894983) (lf 3293509)) (node (lf 1335331) (lf 105015642808479) (lf 7584210991) (lf 3441009)) (node (lf 876591) (lf 8560262142083443769540) (lf 16980599003) (lf 98966650126366)))) (node (node (node (node (lf 1597573) (lf 1597475) (lf 1597573) (lf 1597573)) (lf 11879686309) (lf 7315529805) (lf 1148555360443678942)) (node (node (lf 113810124972175) (lf 1925187) (lf 113810124972175) (lf 113810124972175)) (lf 3691421747) (lf 12765696389844770185242) (lf 3162411)) (node (lf 837756402579759250) (lf 139100906021021) (lf 62129454227497) (lf 3391829)) (node (lf 99517413531813) (lf 106115624304816) (lf 111225898279994892218925104) (lf 3416479))) (node (node (node (lf 10000343173) (lf 98967321215016) (lf 10000343173) (lf 10000343173)) (lf 3154436111) (lf 6375989319) (lf 3260675)) (node (node (lf 792713258540826760) (lf 15772450916) (lf 792713258540826760) (lf 792713258540826760)) (lf 1387141674136125460) (lf 17114587343) (lf 3522869)) (node (lf 86321998758028) (lf 35738356244511) (lf 132506789159081) (lf 3342685)) (node (lf 100617059377319) (lf 4899512325) (lf 2023635) (lf 9664225296))) (node (node (node (lf 11208351879) (lf 109963242962996) (lf 11208351879) (lf 11208351879)) (lf 1450033) (lf 62127843385361) (lf 3293455)) (node (node (lf 3557007381) (lf 16913465464) (lf 3557007381) (lf 3557007381)) (lf 1107989974220161190) (lf 55531981545509) (lf 3277119)) (node (lf 122056462254222) (lf 106115691405495) (lf 13429734148749316948012) (lf 3539303)) (node (lf 128104984289447) (lf 113263121064130) (lf 136905775456473) (lf 105563585773596))) (node (node (node (lf 13490069641) (lf 139650191573046) (lf 13490069641) (lf 13490069641)) (lf 106114751783081) (lf 6241689621) (lf 3211553)) (node (lf 1212552) (lf 12819325083) (lf 1612349146718289958) (lf 3424585)) (node (lf 811043) (lf 7084410014100092207262) (lf 8523735087) (lf 3359091)) (node (lf 1433773) (lf 8560262142083443753096) (lf 16980590828) (lf 13087522846)))) (node (node (node (node (lf 1335443) (lf 15301640227) (lf 1335443) (lf 1335443)) (lf 12684992677) (lf 7315628109) (lf 1148553160883421374)) (node (node (lf 9346855575561) (lf 16644595832) (lf 9346855575561) (lf 9346855575561)) (lf 92484965266054652776169490) (lf 6241869853) (lf 3326251)) (node (lf 1286173) (lf 106115557073053) (lf 66528037642313) (lf 3359063)) (node (lf 125905424130181) (lf 12953551024) (lf 132507057660081) (lf 3441023))) (node (node (node (lf 11074117765) (lf 13087604776) (lf 11074117765) (lf 11074117765)) (lf 7449468943) (lf 100949364644900102929432590) (lf 3350935)) (node (node (lf 936845489248239752) (lf 139653278580836) (lf 936845489248239752) (lf 936845489248239752)) (lf 103915996881045) (lf 140202699514015) (lf 3473719)) (node (lf 1302559) (lf 69823350956087) (lf 1117024664621220008) (lf 3342687)) (node (lf 783718705347707014) (lf 125907840344261) (lf 2056371) (lf 9664552976))) (node (node (node (lf 40134925950981) (lf 136351522422836) (lf 40134925950981) (lf 40134925950981)) (lf 35737416622097) (lf 14027448521) (lf 3227925)) (node (lf 12147925139) (lf 1107989974220161190) (lf 13134568226422339960868) (lf 3408193)) (node (lf 18144022470673) (lf 106115691372703) (lf 132507057823917) (lf 3260781)) (node (lf 792726454291169416) (lf 40136939708425) (lf 136905708339416) (lf 125354795368476))) (node (node (node (lf 9887797121270329483268) (lf 125357211287616) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132504104607919) (lf 22817570836) (lf 3178789)) (node (lf 1769608) (lf 33539064504349) (lf 7584161893) (lf 3195211)) (node (lf 1859747) (lf 35738356260913) (lf 140203773255855) (lf 3375481)) (node (lf 1532067) (lf 876621) (lf 16980476092) (lf 136350046027806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe2a2f5c5470bd5 0x21c246ec161067a 0x16e416e48df8a0e 0xa8416c42d585aa) (w 0xd6c1b2820085bb 0x1d163cb874486b7 0x10ac04448e18eda 0x238e3cd871e8857)) (q (w 0x1e6c35c48e58de6 0xd2c0d582d291cf 0x19fc34c819303ea 0x18b4319862f0c6a) (w 0x95404d48e9801e 0x189c2b6860e91d7 0x16dc2de861691db 0x4f417a811c91df))) (q (q (w 0x17b42fb48f1826e 0x23d63cd879891e7 0x2174430855b10b1 0x23e62d985f691ef) (w 0xd661ac83630401 0x22ba1b1c4d109e9 0x17ea47dc489090e 0x14e42f048fd8bda)) (q (w 0x1c7c3cd871491ff 0x11ee241847b1203 0x2352481c7970dbd 0x17842e288b30a66) (w 0x1d9c3af49058bba 0x241e23684c28ebf 0x11fa484c31d11f9 0x16c2480c4831202)))) (q (q (q (w 0x18423bbc6450eee 0xc942fd490b8c4a 0x1dcc392490d8bda 0xdcc16c490f8ea6) (w 0x1e5c38b49118b92 0x240e48186b09227 0x22ca48ac48710f9 0x121c3fc4917890e)) (q (w 0x246e2f685f89233 0x1b7248ec33f0c21 0x1994079491f8f36 0x248e29985e09243) (w 0x802492c5b90585 0x122c42f49278502 0x8dc169492990ae 0xa341cf492b8476))) (q (q (w 0x1ae635c82d2925b 0x1f72497c46d0999 0xa5c15c4931890e 0x24d63cd876a9267) (w 0x171c2ef49378e9a 0x24e62ad85fe8bbf 0x1c1231dc63b0cd5 0x7d4205869d0e7a)) (q (w 0x24ee2e385dc8cd7 0x17ea49ec43b0905 0xd9c1ce493f863a 0x250e17c85fa9283) (w 0x1a7e0fa863f0d3d 0x174435887970f01 0x172416c49459266 0x25260dd82d4928f))))) (q (q (q (q (w 0xd9c0ae494b86be 0x253e2d784dc929b 0x8024a8c3270bf5 0x3bc3f649538be2) (w 0x199e3be866692ab 0x1ac24abc2170401 0x227c01149598f2e 0x15842ff489f905a)) (q (w 0x1c6c3a086b492b7 0xa5c23f82b912bb 0x1d1c3b9871892bf 0x258e26e847f12c3) (w 0xb524b2c3270585 0xdac1004967836e 0x247e48f879892d3 0x79238dc7410e35))) (q (q (w 0x7824b5c19d051a 0x17fa4b6c17902f6 0x1e143c1496f8a9e 0x173c4b9c6e112e3) (w 0x1e024bbc38f12eb 0x25ee23f89799226 0x874100497d8ba2 0x26063cd874c92ff)) (q (w 0x156c2d149838e86 0x261e2e482da930b 0x177234ec69d03e9 0x12ec26549898b8a) (w 0x1e6649a87989317 0x16a2224c4490b05 0x253249ac563050a 0x1fdc011494d8976)))) (q (q (q (w 0xa844b247f78fd6 0x2636191839e92cb 0xb4a4c7c07701f1 0x1e5c3474991867e) (w 0x38408046b18d62 0x1a443c286e09327 0x1c8e3c287228d23 0x1bda4cac4830f3e)) (q (w 0x17b430b49978f0a 0x1e7c3c286bc9333 0x1a643be86328d7b 0xc94100499b801e) (w 0x191438f8482933b 0x267618a899c933f 0xb124d0c77d0e01 0x1e5c37a49a38542))) (q (q (w 0x159427349a58e2e 0x26a614b82d2934f 0x26ae18b83290401 0xde24d6c18909b9) (w 0xde60ae815705ee 0x11e231ec63f0c79 0x80231fc6410e2e 0xb0c1b48641843e)) (q (w 0x26be15082dd058a 0x72a393c7410e4d 0x26ce28b89b18312 0x26a24dac2a70401) (w 0xd5c1cc49b7867e 0x21fc1da887c9373 0x17d62fa82009377 0xd6237dc7410df5)))))) (q (q (q (q (q (w 0x1d061cf839d063e 0x3a4dec3b508f1 0x1ae2319c6350c66 0x90c1cd46358c8a) (w 0xed442c46458496 0xed443546b990ae 0xa8416049bf90da 0x1a5632186949383)) (q (w 0xb4c361c6430d85 0x1ade32186b69387 0x27161dd83b71151 0x7d24cdc99b03e9) (w 0x16bc16946998d32 0x1c06380840a938f 0x1dc24e4c30f0401 0x14541f147718ee6))) (q (q (w 0x44424e49cb876a 0x1bd24e6c5f3097a 0x9bc4d949cf8e8a 0x165c321877493a3) (w 0x87c16146438dca 0x1be63b986f893a7 0x139a4eac9a508fd 0x16b430849d78ace)) (q (w 0x18bc316800e93b3 0x18be3b986928c5b 0x18622fac54d0be9 0x1bcc4e546938bda) (w 0x276e3cd868c9397 0xfaa4eec0750179 0x16c07b49df80b6 0x278e126809a93c3)))) (q (q (q (w 0x8024f2c0790201 0xc644e449e78436 0xa3e14789dc9393 0x17624eec7990b21) (w 0x1a540e549e9890a 0x12bc1a2861093d7 0xae42d784da93db 0x13d42d5861493df)) (q (w 0x17e427182c093e3 0x17842ee85b30b72 0x16fc10b82c089c7 0xd624f9c21d0bf2) (w 0x15b430649f58342 0x40c082866a93ef 0x1e663cc859493f3 0xfb24fdc7850f3d))) (q (q (w 0xed423f49a5934a 0xe7c10b82c893fb 0x1c7e4ed871e93ff 0x272618e88cb1391) (w 0x2806188831f0401 0x11fa501c4bb0c35 0x69c1604a059376 0x1d3a0fcc1f90546)) (q (w 0x273c1f44a078f2e 0x15d42bb866a939f 0x239647283e88aef 0x16523b7c7850edd) (w 0xe416247858ed6 0x1642504c0e50202 0xd7450048e191c2 0x26e2505c39d073e))))) (q (q (q (q (w 0xa2413f82011402 0x16ac27a4a0b9416 0x283e23384cc941b 0x17e24b0c96109b1) (w 0x27ec3a84a118a9e 0xe7c14483588ea3 0x1dcc3a949fb8732 0x1c5e50387168ea7)) (q (w 0x281e1ed86b908fd 0x264a3a6c9db0e99 0x12bc400499380e6 0x1dcc3a349db91b6) (w 0x3fc01b80fa8e8f 0x1bde3b786f6806f 0xd623b9c2430739 0x284e1cc839f050e))) (q (q (w 0x33c2fd85bf0585 0x284426f4a1588fe 0xb2416181810b7e 0xd7414482009423) (w 0x285e1cc839f06ae 0xb5a50cc3570401 0x11f250dc5c906c2 0x13ea4bcc5cd12f2)) (q (w 0x156c2fc4a1d8e9a 0x28861e788ac943f 0xa8c4abc24512ad 0x288e1cf82c30592) (w 0xb02512c4a502b9 0x17041624a278b82 0xe7412486189453 0x10942664a2b86b6)))) (q (q (q (w 0x18f631e800e945b 0xfb2517c21d09d5 0x1dcc16b4a3180c2 0x3bc3fe477386ba) (w 0x2540ae4a3390e2 0xdee179837a946b 0xb124b4c37112d1 0x93c16b4a378346)) (q (w 0x17b41b886191473 0x92c16d4a3b8b92 0x184a51ec2a105ba 0x189c2b6838d123e) (w 0x28fe51e8200923f 0x13da520c5b30be2 0x28f41bd4a4389a2 0x274c162437b85ba))) (q (q (w 0x1dbe3b7878293a7 0x17ea3c1c7810b99 0x291e2ee8a458b66 0x247a4eac9d507d1) (w 0xb5248fc4af068a 0x292e0d48a498666 0x9b43e14a4d8c26 0x1b9c3724a4f84de)) (q (w 0xb54126815c8dcb 0x90c16a4a5186de 0x29564b482dc94a7 0xf3c52bc4d109f1) (w 0x247e0b0891e94b3 0xb0c51e89af06f5 0x172452a437b8542 0xd842e482dc935f))))))) (q (q (q (q (q (q (w 0x296e1e783e894ab 0x29761508a3b1339 0x297e3e3827111a5 0x184a530c3590739) (w 0x129426347518ea2 0x2996243885694c7 0x299e19083130401 0x29a60fb81fd0661)) (q (w 0x29ae53382490d25 0x294e1ae8a530739 0xb52536c3cf0905 0x9c44424a6f86be) (w 0x1b9c3394a718f6a 0x248e24289228ce7 0x29ce2e88973071d 0x187c30d857d0be9))) (q (q (w 0x102c4d086ea94eb 0x18a446a49a1877a 0x18a44694a778c4a 0x29ee150891094f3) (w 0x29f640080ef10e9 0x29fe18c8289073d 0x2a062fb85bb09d5 0x17d4100836d0c35)) (q (w 0x16fc2a485f89507 0xc741cc82c31446 0x2a1631188da9447 0x187630e85b30c3d) (w 0x187e45883b51179 0x88601f8221034d 0x10aa475c44d11d5 0x15c4f140418082)))) (q (q (q (w 0x8860bc82208857 0x160a155c17d0555 0xeac1ec45838a96 0x16062a5858087b3) (w 0x11d21ebc3ab07ad 0xea41e343ad875a 0xf0e1d483c2878f 0x6fa1e2c3a90789)) (q (w 0x15242b441bf82f6 0x69e0bc81a688eb 0x11220d2c1790349 0x171c16e44498a96) (w 0x15a60bc89568a97 0x15622aac5410aa9 0x15042ab45598a82 0x6d60b981b48aaf))) (q (q (w 0xef214fc175053d 0x5c40c843bd8746 0x15e62a185788323 0x6520c9c1710325) (w 0x140c52c419582e2 0x278e19289f292af 0x24f20fcc1ff03f1 0x150c2bb41ff8956)) (q (w 0x23a60b888e88aef 0x3a31cc639001d 0x18dc00746318c62 0x18de34b81f4801f) (w 0x8520fac69b03e9 0x1a8c10a46978d42 0x9063528240842b 0xa7a34dc6a9053d))))) (q (q (q (q (w 0x1ab414f46a18d56 0x1a8e36282f0853f 0x102a178c6c705e1 0x1bfc20546a58dfa) (w 0x1aae381840a8d53 0x102a356c7050815 0x1c2421f440b8e0e 0x1b163958496887f)) (q (w 0x16c224bc72d092d 0x1dec2d846c78ef2 0x1bf63c885ea8b63 0x17aa37fc7950bd5) (w 0x1e6c35145eb8f26 0x10fe3cd843e8d47 0x1a5a362c79b0d89 0x1e5c24b46978f2e))) (q (q (w 0x1b1e3cb86c6892f 0x196a338c6e70ce1 0x1b9c10a465b8dce 0x9063738240842b) (w 0x194a369c78d0da5 0x1e3433146538f1a 0x18de3c686368cc7 0x1d6a352c78d0d49)) (q (w 0x1e3c31846e78f1e 0x1aa63c786a88c63 0x1a2232fc77d0cbd 0x1df437546898efa) (w 0x1a6e3be869a8dd7 0x1bb2340c7670d01 0x1d9c00746ed8ece 0x7d63b381f4801f)))) (q (q (q (w 0x195a355c7670d55 0x1cf433d46578e7a 0x1bbe39e86ee8cf7 0x1cd2381c73d0e21) (w 0x1cf439d47058e7a 0x18e639e86388e0f 0x1962356c73d0d59 0x1b6c34246598db6)) (q (w 0x192e36d864a8d0b 0x1b42330c6db0cc1 0x1b6c32846d18db6 0x19f636d867c8ca3) (w 0x8a1d4c3a90045 0xe8401146db902e 0xeae1d580228743 0x8a1d7c3af0045))) (q (q (w 0x224c0114709907e 0x1cae44780228e23 0x8a396c87b0045 0x229c01147359146) (w 0x1cf644d80228e77 0x8a3adc8690045 0x1ee4011476790aa 0x8e3ed80228ef3)) (q (w 0x103a010c021081d 0x742074017802e 0x103e0b786da803b 0xeba1d0c8190741) (w 0x201c38443af82fe 0x1c2641087108db7 0x1cb2388c81d0e55 0x20c439a472b9026)))))) (q (q (q (q (q (w 0x1cd641a873a8e5b 0x1d6a39dc8290e79 0x202c3b3473d901e 0x1d9e3d687788eb7) (w 0x29aa011c7cf0045 0x6244f743938726 0x1dee4ba83908ef3 0xad23bec18909bd)) (q (w 0x266a3c6c189129e 0xadc0c3829b0532 0x3bc432478f857a 0x274c01c81a68f23) (w 0x1d143c64793858a 0x8444f478d92b2 0x1e564638017003a 0x16a42f882850655))) (q (q (w 0x14ac2ad85ff0bee 0x12cc25b801c8f2f 0x15b45268a428f37 0x11d411385fa8f5b) (w 0x1f6e4b489468f73 0x174440bc9730715 0x1dea41fc625068a 0x25ec2e948558606)) (q (w 0x173a43dc0d710d3 0x205e3128345102e 0xfd6236853707e9 0x215a41fc303107d) (w 0x94c1bb488f879e 0xdde2f689990c36 0x22ca449c56d10b9 0x21da44dc8bf076a)))) (q (q (q (w 0x25da451c345067a 0x2372453c62904e6 0x66c16248dd92ea 0x189446d493d8542) (w 0x1ee63dc85f6928f 0x253e25b84630985 0x115c2e6876f0b2d 0xd941ce476f8a3e)) (q (w 0x28621c9ca670726 0xe7c1cc827d050e 0x25d61ae839c92e7 0x25ce4b98a6704fa) (w 0xb021c9c3930731 0x7e415189778086 0x278c122820103f3 0x25ee511839f0732))) (q (q (w 0xb244f1c2210279 0x27ce489847e93df 0x17fc2fd821d12a5 0x6b40d8899a92a7) (w 0x29662f6861a949b 0x69a4bdc31d12f5 0xb0416180430446 0x29ae2ff85fb0b7e)) (q (w 0x7e615181f90585 0x9f6143827d0401 0x1642143c1af1485 0x72a543c5410a86) (w 0x1f12544c17302e2 0x231e41688c704fa 0x2a2e35687610ab1 0x244c546c0cf08fd))))) (q (q (q (q (w 0x21dc1b387f0951f 0xd7c1b088029523 0x16c0e84a919522 0x6bc27c4a938302) (w 0x74010872a952b 0x16b41694a97802e 0x5c00e87349533 0x153c2c74a9b919e)) (q (w 0x13442b684f4953b 0xd261a48610953f 0x5c40bb84db103d 0x2a8e2b6858e9543) (w 0x183a09dc11d0275 0x11e2552c22f0466 0x8cc3094aa78746 0x1d642ab4aa9845e))) (q (q (w 0x105c556c6a51557 0x2ab2557c5410412 0x2ac61048aad8a82 0x8bc1168a991549) (w 0x2ace01884de9533 0x155a55ac34705a5 0xa7455a4ab78412 0x2ae615082c2956b)) (q (w 0x136a55dc37314b1 0x16bc27c4abd8a8a 0x5cc0b881cc957f 0x2b0e02984f89583) (w 0x2b16119822d1485 0x136c563c7470f0d 0x13d2564c4d10ba6 0x1f9a565c437087a)))) (q (q (q (w 0xe5c566c31d0636 0x2b4618e8ab8959f 0x2aca561c0511585 0xc744e04ab38316) (w 0x106420f84de95a7 0x2b5e1a7860e95ab 0xb1c56cc5bf0bf5 0x2adc34f876295b7)) (q (w 0x150c3064add8a82 0x179c4854adf8a8e 0x24244664ae18672 0x1362571c8c91102) (w 0x13445614ae5883e 0x2ba617e813095cf 0x2af2575c54f0bed 0x11c1d44abd8a82))) (q (q (w 0x2bb626887768753 0x1c22577c02f0399 0x2bc600b8021003a 0x2722579c6fb0f11) (w 0xea257ac31d1062 0x1fc09943a982f2 0x220e4418a9695ef 0xe3a54bc4130c7d)) (q (w 0x151426c4af98682 0x179c3074afb8a82 0x2bfe2bd899895fb 0x174c580c7530f0d) (w 0xc942b1891a9607 0x7e60fc8200960b 0x1a72583c1a905bd 0xe5a584c25904c6)))))))) (q (q (q (q (q (q (q (w 0x25a430d4b0b86ba 0x7e2586c5ed160a 0x17bc3ca41f9933a 0xa1c21c84f8961f) (w 0x2c460d784d10a0a 0x17e2589c5f10bf1 0x2c56100899d0ac6 0x1cf21d4c01d0751)) (q (w 0x18d43464b17803a 0x73c34883868c6b 0x2c661938ada8d23 0x233e46780211535) (w 0x80254dc18509b9 0xb02144c28904fe 0xc6c58dc17d02f2 0x7439d4b1d8f9e))) (q (q (w 0xb0a58fc8c30042 0x94c2c0497792ee 0x15f41ba86189643 0x2c962e285d89647) (w 0x2be2163c2a5058d 0x1c6c23c4af984be 0x6cc1694b278e92 0x20c3954b298676)) (q (w 0x2cae05e80bf0126 0x2232596c1810589 0x2cbe1d283a307c6 0x2ee05e80350175) (w 0x13da598c1b705ad 0x19a40794b338ad6 0x38c1614b35801e 0x2ce622f84ca966f)))) (q (q (q (w 0x94404d4b3b8972 0x2cf625a815902ae 0x2cfe22f84670042 0x1e7259ec40d1679) (w 0x1b436d4b418d8e 0x2d0e07d80ff01be 0x2d1603980e50201 0x27fe1ad831913fd)) (q (w 0x1a4a5a3ca231095 0x156c2fb4b498b92 0x2d3625284829697 0x1ea5a7c4891275) (w 0xe625a8c0e70032 0x2d4e1af8a5314ce 0xe4e1b085c90725 0xc4c533828912e9))) (q (q (w 0x1dc42c74b55942e 0x2d66244898896af 0x15616d805501f9 0x2802037c06f0201) (w 0x3fa515c31f1456 0x15b43094b5b80d2 0x2d7e06f86da96bb 0x13a25b0c50d1081)) (q (w 0x1ba41de4b639452 0x23ac3104b658c5a 0x93612681be96cf 0x5725b4c5670bf9) (w 0x16fc5b34b6b8136 0x2db606789e096cf 0x18fa5b7c47f07da 0x149c2ed4b71876a))))) (q (q (q (q (w 0x28e61298a3896e7 0x2dd62f68a5d0bf5 0x255a5bbc44b0b01 0x7fc21f4b799302) (w 0x7fe47185710796 0x2dca21fc90f09e9 0x280247cc55b11f2 0xd9c1cc861d0492)) (q (w 0x28e42fa47418e82 0x2dce4b4861d0c36 0x140c5bdc3b512c5 0x24244254b7d89a2) (w 0x17c41118a3e96ff 0x27042fd85ff0b66 0x27041ab85688447 0x2e0623685a8947f))) (q (q (w 0x2e0e16a805702b9 0x11fa5c2c953073d 0x33c4e9496192c2 0x2e261398594970f) (w 0x2e2e26884ff09b5 0xb4a5c6c48f08f9 0x28625c7c17302ea 0x15a250cc3971616)) (q (w 0x2e461cf839905ee 0x2e4e3ec81110fe9 0x2e56264845107c9 0x1fd25cbc4510991) (w 0x12642634b9981de 0x131a5cec4891737 0x4445cc4b9f8912 0x257415b4ba18fb2)))) (q (q (q (w 0x2e962be861c9747 0x2e9e30e825502b9 0xe8c4be80d71741 0x23ac23885809743) (w 0x25341b3861d04aa 0x3bc30187f5114a 0xe9447187770906 0x33c07b4ba9874e)) (q (w 0xf945b6847e9757 0x11445d486f30e2a 0x121c4468ba10992 0xe8c1d28297098e) (w 0x12645ce889d081a 0x25ac44c440d90ce 0x147c02d883d1122 0xf9427e85250a32))) (q (q (w 0xf961d183a507c6 0x11fc0678a231141 0x22341f286f51226 0x13242638451090e) (w 0x214c24c83a31032 0xf965ce889d081a 0x1362206c77f0ba5 0x153c2ad88910a32)) (q (w 0x13624b5c3a70746 0xe8c28085d3158e 0x153c2ad8891074e 0x2db624d8ac78bee) (w 0x1a7c39f84b10905 0xcfc19a833d04d6 0xbe41c583910676 0x225440a8401074a)))))) (q (q (q (q (q (w 0x147c597433d880e 0x1a7e228846f111a 0x1b94471833d0bf5 0x126c2e8878b0efe) (w 0x22845b688990c52 0x2a9c094847e867b 0x3bc3fa81110fb2 0x17443c089130746)) (q (w 0x5945c948158c52 0x11c4264489582c6 0x1edc40a88991727 0x219c24c833d112a) (w 0xf9443c8b9d113a 0xf9628d84dc867b 0x17da40ac19d0591 0x1144262489592d6))) (q (q (w 0x5c04388f092d7 0x8444b83a10232 0x33c5318900810f 0xe94243807301f2) (w 0x118c00b41198746 0x2ea644c84691743 0x132422883e30a3e 0xe942e887890df6)) (q (w 0x46444683a3112e 0x2ea42644119894a 0x129408c88970c52 0xcf443c83a50906) (w 0x1b1c38385ea8233 0xcfc19a82cd0962 0x2a9c09681290716 0x1e2c3c086e51226)))) (q (q (q (w 0xe8c200897d0ba2 0x82200c407074e 0x132444c846908c6 0x120c25284010c52) (w 0xfa2200c897074a 0x10043ec470795e6 0x4fc08c83a1021a 0x219c19e88791732)) (q (w 0x12ec23480868233 0x225c26384cd129e 0x121c44a888c810f 0x228444c85ed010e) (w 0x33c3128629114a 0x1d143bf847f0ba2 0x46439088e31226 0x21e43c833d0746))) (q (q (w 0x46601080170741 0x7dc045440188c6 0x253e17b83988117 0x174a5d4c0d7056d) (w 0x14941f44bad95e6 0xf925d7c3a3074a 0xf961d383a30312 0x22325d8c3230bfd)) (q (w 0x16c5ca4bb3890e 0xe9424184a501ee 0x1bec3bf88e30746 0x26325cac88d0f12) (w 0x121c5ca4bb5851a 0x244c1d1847f019e 0xe9454a4bb78f02 0x2edc07d4a95874e))))) (q (q (q (q (w 0xe8c3c08913151a 0x15742258020976f 0x5542d485a7023a 0x10020aac2f70982) (w 0x554264840188d2 0x224444c828d073a 0x149428c851f107a 0x13f444b8487111a)) (q (w 0x1294067890082ab 0xe940aa84c701f6 0xcf45db85d30746 0x2e441644087810e) (w 0x15763c085d282ab 0x159c2f683210bf1 0x2ede2f689509723 0x1dda547ca8f0f01))) (q (q (w 0x3e25dcc3a70bc6 0x38409e8035806a 0x12e421280169777 0x2ef62448b9f099a) (w 0x22341f385151121 0xe437988991502 0x11a42118a0f00b6 0x114400b80f91772)) (q (w 0x2ef426684b90bee 0x214c14b8489173e 0x47408d8327026a 0xe8c44b83a505ea) (w 0x17c45de811c8073 0xe444b85ff0bf6 0x21c44e833d10ce 0x16fc4a840398742)))) (q (q (q (w 0xcf624480fa823b 0xe641cf824512fd 0xf9e4a788971032 0x14563bb86af056d) (w 0x3da4a7c0cb0679 0x253c01c497f80ea 0x2a5201cc087113a 0x225c20040878a22)) (q (w 0x253e24485e08803 0xfa25dec4bb1731 0xe44504bbf8df6 0x2f062ad84e68073) (w 0x269e4d383c309d1 0xbd41938b9d0235 0x12942614b9d948e 0x122400c8b9c9787))) (q (q (w 0x1c545dc85fa973b 0x33c073847f026a 0x4d642982970746 0x120c5cfc4a5173d) (w 0x1ac0804bc5874a 0x1c943a98087107a 0x4400c8135178a 0x21e4508b9d0912)) (q (w 0x171430b8b210c35 0x2c863618990826b 0x2cec5078b9b0039 0x21c4468b99112e) (w 0x21e43380390912 0x46a5cdc55b1141 0xe5224dc5f10936 0x2d2c44c4b9d86b2))))))) (q (q (q (q (q (q (w 0x2cbc28c851f1122 0x131c2288487111a 0x1c6425286f90992 0xe8c1d2847f1202) (w 0x5525e2c0190936 0x33c06b8853063a 0x5563ec8897178a 0x244c1c58129154d)) (q (w 0x17443c587810dca 0xccc1ba88a50c4a 0x45c04c849902ba 0xbe417a899d0236) (w 0x214c00c88971032 0x126c2fd87d901ae 0x46e0aa88790032 0x118c2348b6d0039))) (q (q (w 0x129431488990992 0x21e408d890112fa 0xe8c44b83a502aa 0xe6043889d0072) (w 0x147c5dc88951131 0x36c4468b2f052e 0x131c3308451090e 0x128c25287370992)) (q (w 0x238c37d8aa70906 0x1dfc3c489130e8a 0xe942e8897d0f02 0xfec1d1800d000e) (w 0x17b4563400d880e 0x189431488a51132 0x227401c811f001a 0x174a006c867010e)))) (q (q (q (w 0xf9c2ff40878a0e 0xe400688790646 0xe658084f4801b 0x1b1a08dca2d0bfd) (w 0x2bcc5d74155852e 0x22821f3c5250ba6 0x12ec264400d801a 0x12662528b9687f7)) (q (w 0x238c37d8483165e 0x174c44ac77f0f12 0xb12553c487074a 0x14345534ac7833a) (w 0x1682553c487111a 0x17b45a54af38492 0x100600e84009603 0x13342f7846908c6))) (q (q (w 0x228444b855b0bee 0x174a5d7caa716db 0x11442664a8f951e 0x2a525e2c6fb165e) (w 0x146c2e94a959606 0x2f26553892e978f 0x174c5e2cbc50f11 0x22445e4888d0a32)) (q (w 0x22925d7caa7175e 0x7408c4bc98c4a 0x2a5654a883c8233 0x1002589c55b1625) (w 0x462200c463112e 0x14c454a4119912e 0x33c07c4a9589fa 0x2f36489847f1797))))) (q (q (q (q (w 0x1b404383a30f02 0x117c54a83f6810f 0x2a5654a8866979f 0x2f3c54a83d907e5) (w 0x2a9c5d78899010e 0x37c07c43d990ce 0x21c1ec83c10742 0xf065538baf1132)) (q (w 0x12943fa8b3f0989 0x1dfc471848301de 0x20f41d085210ba6 0xf0403c807700e6) (w 0x3444b83a5010e 0x2ebc44c8aa710ce 0x144c1d18868810f 0x2ebc44c80cf1122))) (q (q (w 0xa9416243c1810e 0x3e403680730742 0x1e043a284dd0302 0x144c1d383a30b9e) (w 0x18a451188788743 0x206445083a107b3 0x22445d78899154e 0x1732043c3c1010e)) (q (w 0xf64446851f178a 0x226455388191142 0x17321d0c087175e 0xf061d183a50e0e) (w 0xe821ecc9130ab9 0x21c446851f151e 0x21e1d18baf1132 0x146444c8a1f1121)))) (q (q (q (w 0x24bc44643a18a3e 0x1a0437e43a18742 0x144c29086230326 0x2262003c407000e) (w 0x82c45080070742 0x174c2e882f905ce 0x1e0449982b70bc6 0x1c5448986b70eee)) (q (w 0xe8c067847f0e3a 0x101e4298297074e 0x157606b81390fb1 0x1e042e98bb90741) (w 0x157423f87151226 0x214c14b800d0746 0x219c5538087080e 0x15765d1847e8743))) (q (q (w 0x2ef45e446818746 0x1f6419184c710f2 0xe8417c868101ae 0x214c4338297154e) (w 0x11a426643a1810e 0xe861d088a08e0f 0xfc4488b9b09d9 0x104044851909fa)) (q (w 0x11b4238888d165e 0x133409c822508a2 0x35c3ec81370e0e 0x1e2448986fb08fe) (w 0xe8c1d085d10f02 0x21c2038853001a 0x222020c867154e 0x2d342624035806a)))))) (q (q (q (q (q (w 0xd61d280350d3e 0x22941d0c33f0711 0x13143db8bbd04e6 0xbe401a8427010a) (w 0x1f6409b8139044a 0x238c37d847f01ae 0x1dfc3c486e51226 0x18a42e8878b0f02)) (q (w 0x101c429800d0746 0x22644338aa7010e 0xc8c45040358082 0x21c203800d0272) (w 0xd443c8867154e 0x174c00385d0806b 0x1adc3bb87811266 0x1c5448982ff060e))) (q (q (w 0x35c23f86810e3a 0x1e14b83a70746 0x226400380350fb1 0x21c42988670082) (w 0x12cc2f9849c800f 0x1104221861c806b 0x46425a8b988083 0x177444e40858882)) (q (w 0x1bec5974087800e 0xf6c28484f50eaa 0x22942b683a7074a 0x127408c44078b8a) (w 0x34203888d08be 0x16dc2d984cd08a2 0x466003889d010e 0x46444c849d0801)))) (q (q (q (w 0x16dc2d984cd001a 0x13344338085010e 0x227420385dc801b 0x119c4468451000e) (w 0x133400684691132 0x1e003889d0912 0x3ea006c26f0b29 0x1e43c9408581c6)) (q (w 0x4661938938810f 0x10062f68327143d 0xfda203c06d01f1 0x2a3407d442788da) (w 0x1e0448983a3093b 0x1a7e1d18a8c8d03 0x12763c089130939 0x2282340c6810ba1))) (q (q (w 0x188c43c88a50726 0x1c44b88190c52 0x20645aa88a08e0f 0x22623ecc007112e) (w 0x3fa3fac70716da 0x1fd4340486780da 0x1a042ef889c8d03 0x2d3c00345df800e)) (q (w 0x1e0402d8bcc8d03 0x1fd61d185cd0782 0x3ea546c05b01fd 0x12742e64a8f819e) (w 0xe8c29488990e0e 0x1a0444e85df09fa 0x13f438387f4893b 0xf9a3fac88d113a))))) (q (q (q (q (w 0x2264295883d151a 0x127444685df0fea 0x22721f3c681113a 0x1c1c44c449d8912) (w 0x15b401c85cc8bbf 0x14341d383a50c46 0x244c5d5847e8073 0x17341e0878100b6)) (q (w 0x21e21e0c50d0746 0xf0431288a116aa 0x225c40c80391132 0x1f642ef4039800e) (w 0x226458088a08783 0x177e1e088790c52 0x244c23f80cf1729 0x22942ef85cd0f02))) (q (q (w 0x14341ed83a30072 0xf9c24e83e71766 0xf9e57584d88073 0xfda24ec36105a9) (w 0x223441e846d00f2 0x144c28c851b1132 0x1a0444e80391122 0x9b41e0887887ef)) (q (w 0x1a543c081d10b9e 0xf940c4874b0e8a 0x1e403b883d0f6e 0x2244340889d00b6) (w 0x13f41fb45df8072 0x22345d683e887ef 0xe8c1d2805b0bbe 0x3fc1fb8681113a)))) (q (q (q (w 0x14641d288948bbf 0x22742ef8487111a 0x174c01c88910d02 0x177c243888d0a32) (w 0xe44488681113a 0x18945ba88a48bbf 0x20641e088791142 0x214c340889d112e)) (q (w 0x13721e0c0070bbe 0x244c3a2869f165a 0xe444883a70746 0x1c2ef88530542) (w 0xf04340889d0f06 0x14645d983f6874f 0x1a0444e80391122 0x11407e43a7874e))) (q (q (w 0x58441f43c18076 0x67406f82c487ef 0x1a7e03c80fe8bbf 0x121c07f4707890e) (w 0x21e04380fc8f07 0xe8c1d28bc31201 0xf1c2118087019e 0xe9c01c84870782)) (q (w 0x3ea1e0c0070542 0x1a7c41e4423890e 0x11fc38c874707ca 0xf044298423019e) (w 0x1a0444e83a3090e 0x3da1e0c0391122 0xf041e280450076 0x2bfa01cc3a70072))))))))) (q (q (q (q (q (q (q (q (w 0x12bc079403b896e 0xf060ce89a2874f 0x2ca419a80c31335 0xa8c16043c585a6) (w 0x9dc49343e5833a 0xf3c0e283e88d03 0x123c20547b792ae 0x11c0d247d9883e)) (q (w 0x139c272821f008f 0x206619387d68feb 0xafc0f2824303c1 0x8e40da483f933a) (w 0x18f2446c4f509f2 0x1562448c0d301b2 0x2da410048958312 0x225e1b78369133a))) (q (q (w 0x16f62de85b71405 0x226622f84670039 0x802493c9691691 0x17dc11382f385e6) (w 0x5c58f4a958bf6 0x10ac16a48c39186 0xa6c0198b34954f 0x11dc15b82bd052e)) (q (w 0x1a74078863895d7 0x954226858095ff 0x28ac2df877284ab 0x17241b083991402) (w 0x13e43a68a888ee7 0x149c41383cf04de 0x28ae0bb817309fa 0x207a2f5c6ad0bd5)))) (q (q (q (w 0x143c28088050782 0x2cbe10c81de963f 0x11f2598c35d1661 0xf3c27c4b35970e) (w 0x13da59fc17702e6 0xed426e4b498ada 0xb5a5a6c17702e2 0xb144e981d512d2)) (q (w 0x1724150882302de 0x103c0dd82da83ab 0x17240ea80df01ca 0x1b9c32441d58542) (w 0x2d3420d80650aae 0x1b9e40f8aa109ba 0x28ec5828a1f03f1 0xa84411816f14ba))) (q (q (w 0x9c454441f98bda 0x65c0ed8a189477 0x2b4c18e882302de 0x2d5441341db905e) (w 0x5bc4b987ab1476 0x1e1c2e94a199046 0x76c4028a190c5e 0x20bc27e8b4f1056)) (q (w 0x286627e85ce83b7 0x1b9a51dcb330b49 0x5dc0b8800b000a 0x156c51d400b83d2) (w 0x9b43d584710016 0x260454481cd04ae 0x1e043bf86950e8a 0x20cc3128a190f16))))) (q (q (q (q (w 0x5c40b9858503f2 0x13f45a7882b02ee 0x7040ed8811105e 0x2d3c50c882a8017) (w 0x18a4544862f0f0e 0x20ac005882704de 0x76c40884fd169e 0x207c5a6881a8017)) (q (w 0x1d1427e852b0a6e 0x1dfc50c41e98f02 0x5cc2b684f71302 0x189441384fd02ee) (w 0x75441981db1022 0x2d3c415800b100a 0x1b9e072893c83f3 0x189450c81e903f1))) (q (q (w 0x2d3c41581d51066 0x2c40281db1022 0x1d142a78aa08017 0x20bc2e687810bfa) (w 0x207c40885010c4a 0x78415f819d147e 0x6ec03582d503c6 0x208c06f80e5081e)) (q (w 0x16cc0058b4f1056 0x21a005c5c91066 0x260459f881b090e 0xf0458f82a10efe) (w 0x7565a7882b0016 0x20440edcad1105d 0x2c7c0ea85cd0c4a 0x20cc5a7882b0016)))) (q (q (q (w 0xd5c1bd400b8b92 0x268c0cb89af0402 0xb7451e882302de 0x39420741d58016) (w 0x6ec0ea81e981be 0x2e150800b05b6 0x20ba0eac35d12cd 0x7e6411816f133a)) (q (w 0xb523d5c5191035 0x73249ec1b706de 0x17543c5869513c2 0x5cc0ed88110c4a) (w 0x20cc005880502e2 0x2d3c4158b1f0b92 0xf2402c41db947a 0x26040e684f900b6))) (q (q (w 0x1e2c3bf82510d2a 0x39420785d305aa 0x5dc0b8817301be 0x2d3c415850f03b6) (w 0x7a2005c00b100a 0x7e40ed800b037a 0x6f61ec847c8017 0x208c0b78223105d)) (q (w 0x9bc544400b8016 0x206c299882683b7 0x5cc27b8b3f0ada 0x20420fcc4fd02ee) (w 0x1b0c523831d1322 0x178441981f90eae 0x20340ba81731312 0x2c0c59f400b8016)))))) (q (q (q (q (q (w 0x2c41584fd0447 0x1a545468ac0881f 0x20ac40285d30f16 0x1a7c40d45d58016) (w 0x103e27e85d5081e 0x3fc03581e901f5 0x140441541e98baa 0x20fa2eac1e90016)) (q (w 0x206c5148a2700f2 0x5bc2ad850d09ce 0x209a41fc19d1046 0x175440f883f0a0e) (w 0x7a4207800b1056 0x103c2878804881f 0x2e005882b03d2 0x1224415850d0445))) (q (q (w 0x2c0f4c4871036 0x88e24485dc8017 0x5cc4c88b591065 0xccc5c7440f82ea) (w 0x1d463a884f68bab 0xf0a41fc5350bb5 0xc641ad44298852 0x5dc0b98b489433)) (q (w 0x2e005882e9477 0x20ca51ec06b01ed 0x2d32523c5c51476 0x207c4ab89839306) (w 0x5cc29985271036 0x12142f04ac189fa 0xef437686fc963f 0x156c413851f0c46)))) (q (q (q (w 0x7c4002881f0bee 0x2032002c5e3105e 0x26343e641f18baa 0x95c1c280d71022) (w 0x1adc54482b50572 0x143c2e9878b0d2a 0x20240ba882f02e2 0xe64408451f8016)) (q (w 0xe0617c83330702 0x5bc4c689b90d01 0x25bc55045d59046 0x20443148827143e) (w 0xe045c7880d0baa 0xae417c80d70f9a 0x1e0435b8745056a 0x5c40ba85d30f16))) (q (q (w 0x1bf60058809105e 0xc8c2ea81f10731 0x26e6243892e83e3 0x144c599c81b104e) (w 0x106424880050a32 0x1f3406b847d08fe 0x20bc005880903e2 0x26e4286881a800b)) (q (w 0x144088629104e 0x239c28f88050dfa 0x5dc0ba87770bc6 0x7c61918398800b) (w 0x144e216822908e9 0x1adc28cc9430569 0x5c40ba85d10f16 0x279228fc00b1012))))) (q (q (q (q (w 0x147c41746fd890e 0x5dc0ba87770bc6 0x2cca002c82b000a 0x1a0228fc5210a4a) (w 0x20144c6839905ee 0x208c0b781390a3e 0x207c4dc87aa8a3f 0x20cc41385ed143e)) (q (w 0x2042292c6250c52 0x1f3429280cf0a3e 0xad42e980d705f2 0x1abc3bf85d10572) (w 0x20bc0b88175000a 0x16415800b1012 0x146c4138a1f103d 0x1eac40f451f8a42))) (q (q (w 0x18a44138a1f0dfa 0x2e3c40685d51022 0x1f3428f88050702 0x174c06780d705f2) (w 0x5c40ba82b9056a 0xe5a1c0c00b1012 0xe042e8451f85f2 0x1adc3bb87810bc6)) (q (w 0x1c7438a89130d86 0x5dc0ba882b000a 0x2cfc40d4005905e 0xaec3578981090a) (w 0xbe419187cd01ae 0x2c404817102ea 0xe0627e85c70bba 0x1b1c419874f1475)))) (q (q (q (w 0x5dc0ba85e30bda 0xe042fd852589fa 0x171c2ed8ac1104e 0x120a1c0c82f000a) (w 0x1b1c3938b8f0c12 0x1d5c3a787550d86 0x26241e78b3f1066 0x13f40bb817503d2)) (q (w 0x95c28f41e9800a 0x2e3c54482b50666 0x5d436186950d6e 0x147e005880902e2) (w 0x17e4349836514cd 0x291c2a788330ad6 0x1d5c55081f909ee 0x14b4402851f0e96))) (q (q (w 0x14940f4881b0a72 0x5cc27e8ac1104e 0x140bb882302de 0x2034002894f105e) (w 0xdfc15a416f8702 0x1a5435b8b8f1512 0x144459f87570d86 0x2c404817102ea)) (q (w 0x20cc35d89b683d3 0x5cc2f185ed0d8e 0x2c404817702ea 0x5bc0f4881082ef) (w 0x1aec4ac851883d3 0x17642e28833136e 0x5cc0f4881b0916 0x5dc002817102ea))))))) (q (q (q (q (q (q (w 0x2c404816f1022 0x18bc0ed4173905e 0x2b0420788270d7e 0x2044002817309fa) (w 0x260c59f417382de 0x14bc29c881f1036 0x20144a7817789fa 0x176a0b9c00502e6)) (q (w 0x176a0bbc5c702ee 0x5cc40681db8b8e 0x28ac40d41e9800a 0x17742a7848b1542) (w 0x1d1415a82f90bf2 0x1494544868f12b2 0x13f4560882704de 0x171c0bb880503d2))) (q (q (w 0x5bc4088173101a 0x2c404817102ea 0x131a002c82f000a 0x1104266400b8976) (w 0x5c617c896e82df 0x16a20b9c05b0399 0x132a0bac56108d2 0x16c1f6417788e2)) (q (w 0x7e62808a5683d3 0x1f621b2c50115cd 0x13fc54f43818a82 0x11062808ac8881f) (w 0x2be228cc58d155d 0x1504545451f82c6 0x17562e48b0c8a4b 0x7fa304c20b1129)))) (q (q (q (w 0x17245b941ff8956 0x177e15285de8eaf 0x2a5a143c505050d 0x114c0ff47ab882a) (w 0x1f360c4894483ff 0x26b23ecc19715a5 0x841d4480589a2 0x20262878b608753)) (q (w 0x144e2ff85130279 0xb840618ac31335 0x72c15c82b5045e 0x1b0c34a86b71352) (w 0x203600281af052e 0x20340e582070569 0x6bc14b86950d6e 0x8f431a81ca901b))) (q (q (w 0xa1c0d78505158a 0x2b0c06186388c6b 0x1d1415c84dd0062 0x1c14b868f12b2) (w 0x14140c484d10596 0x9c15c4811800a 0x1c14b86b7101a 0x161c55b480d8596)) (q (w 0x1d2c26e84db0836 0x20440e681cb101a 0x141434e86370eb2 0xa5c31a84d1035e) (w 0x1414385430312 0x16c62f485b08c6b 0x18d42d8841b1559 0x137426d85870412))))) (q (q (q (q (w 0xb2c003880d0e96 0x72c14385431622 0x13440d78505039a 0x63e0c782b88b63) (w 0x20361da89a508f1 0x402408c00516c9 0x149c2dc81018f26 0x12242f085dd0a6a)) (q (w 0x17bc4a8481b819e 0x16cc41f8a6a903f 0x208e19389511272 0x1372413c71712ad) (w 0x260437c87470f6e 0x13444de87150e32 0x222c2ba84f48f6f 0x2ab42fb83cd0bda))) (q (q (w 0x137426c81850a9e 0x134443c87470ea6 0xf3438c8a04879b 0x1edc24f84a11036) (w 0x208c3eb85851376 0x21fc29a883b09fa 0x253c299887d0a4e 0x206e29a81da879b)) (q (w 0xb4a411c5c91575 0x13da415c2e105c6 0x8ce119822f138e 0x1344417c3cf09e9) (w 0x20fe54288d29067 0x17fa43cc8b715e1 0x29d244ac563064a 0x26642be8227152a)))) (q (q (q (w 0x17dc2b088790966 0x208445b803b11fa 0x14427d403b8bda 0x102c31e83d10ada) (w 0x22de002898103fe 0x21fc45e83230a25 0x2002289c5850c52 0x218443a88db14f6)) (q (w 0x41c0a782f09287 0x109423a41078bd2 0x6400880e685e3 0x1aa439c84b08023) (w 0x39e45288cd0033 0x25162b686230b21 0x14316865d01b5 0x120c21a83ea8cbb))) (q (q (w 0x8140ca49838796 0x1be072806e9337 0x1d9a4d2c1b903bd 0x1f0400e80170042) (w 0x5be0b784c68f83 0x26b607580f10cb9 0x13224e3c4690991 0x280a4f2c45f096e)) (q (w 0x8242924a0386ce 0xbca515c58f0b2a 0x4dc09c8251044a 0x184a09bc15902ae) (w 0x129c30642258f32 0x12ac33542f38bca 0x5a3ccc005094e 0x17da51dc46b08ca)))))) (q (q (q (q (q (w 0x295e3dc8a478ace 0x15da4fcc00513f1 0x143c74577800a 0x29360028a4c8f1f) (w 0x3a316c0050c59 0x14318400f800a 0x18f6002863c8c63 0x18e2319c0050c65)) (q (w 0x1434e4639800a 0x1a6600286988d3b 0x7d231bc0050c6d 0x1433541f5800a) (w 0x29d60028b088cd7 0xf12542c00515b9 0x1457543c5800a 0x224600288909513))) (q (q (w 0x54a002c00515fd 0xf3c2074a8b811e 0x136c20d8556952f 0x2a7e0c484d1100a) (w 0x17c416d81b70401 0x191a550c5b30b7e 0x18e43414aaf8c5a 0x184a560c1931577)) (q (w 0x12442f54ac98956 0x17ae48986c708fa 0x102a56ec4d116f5 0xcd453a4ae78c7a) (w 0x6f219ac38b0722 0x156c2d44aeb819e 0x17da57cc46d15e3 0x89c09e4aff8b7e)))) (q (q (q (w 0x273c26c4b098452 0xadc0178ac0939f 0xf2c2414b0d856a 0x18c44904b338956) (w 0x7dc0fe832a9243 0x2cfe061865c83fb 0xb543ed81b71369 0x26d60728a368fb7)) (q (w 0x2ea2310c9690c41 0xecc5734a378606 0x2f1c4f5878a9693 0x2d360d789a893d7) (w 0x17da155c2ab0b85 0x152646585490a9a 0x73a2a6c52d163d 0x84c31a45c3835e))) (q (q (w 0xa5c5a682b5068e 0x1a344c088e712b2 0x624347874509b6 0x14f231ac50509a2) (w 0x1ac40e848cb890a 0x139c02384e4963f 0x127c2508700808f 0xe8232ec6330cba)) (q (w 0x267c3bf43a18c4a 0x23d44ec82d2933f 0x2d863c5877f0d86 0xf3c4cfc99f0b99) (w 0x2db624081f896cb 0x2dce105821309b5 0x26425bdc9030711 0x1e2c36181af157e))))) (q (q (q (q (w 0x20125c3c77f1302 0x2abc0324805876a 0x2afe55f82d2955f 0x11f25c7c6c31302) (w 0x16e41604b959796 0x2e6e52681ca9733 0xcfc5c3848116c1 0x173e2e78b87835e)) (q (w 0x74e0eb81d309d9 0x1eda0ebc1810569 0x1d345214ba38a22 0x60415e49b19362) (w 0x2eb649b882e9753 0xf3c5d7c99513ed 0x2ee60c084ea9767 0x7425deca4d09f1))) (q (q (w 0x13725e1c18504c6 0x7e25e2c18b0776 0x13725e4c1b107aa 0xce457e4bcb805e) (w 0x15443d58596979b 0x2f4623784c4979f 0x16525e9c26f0711 0x10542cb4bd58ada)) (q (w 0xd0c19c869c97af 0x2f6e1af839c97b3 0x28362b68a0d11d9 0x16ac0d48a4911d9) (w 0x4f2524c82f09f6 0x60c5ec4bdd8112 0x9b4030838903a2 0x2f8621c840a97bf)))) (q (q (q (w 0x3da5f1c1a909f5 0x16ac27b47938f26 0x2f9e2b689f717cb 0x13da5f4c06107d5) (w 0x2c1a5f5c235047a 0x1a5415a81cb052a 0x1cbc2514bed8d6e 0x12ac5f8c6a517df)) (q (w 0x10d42ca4bf3971a 0xc145ec4bf5887a 0x14c59f4bf78ef6 0x174c3bf88e30906) (w 0x154c3cc4bf98072 0x182c2ca85910f56 0xce654383390686 0xe225fdc4bb1045))) (q (q (w 0x2ff65398127824e 0x18f25ffc4030945 0x11e2600c0eb01e2 0x123c23c4c039022) (w 0x3016378840b077a 0x1a540d8804d039d 0x932603c5d30f16 0x30260ae824d80ae)) (q (w 0xa7c17482e30711 0x302e17686c485d3 0x2b961dc8ae508f1 0x151c0f986a10eed) (w 0x29dc5db8a788d43 0x172401d4c0d8fc6 0x303e43688bd117e 0x290c0fc84390af1)))))))) (q (q (q (q (q (q (q (w 0x1da455b84410386 0x290a608cac50ec6 0x304e2a18abd038a 0x1ff260ac6291819) (w 0x29dc53c887117f6 0x12ec5c94c178c52 0x306e2a286a09833 0x2b9a60ec3b908f1)) (q (w 0x307e14380eb0a86 0x2062610c4b91105 0x302c14f4819863a 0x2fec4454c0b8b5a) (w 0x23aa611c8650fe6 0x1874088846f1132 0x12ec4a681590992 0x25443ea4c258a92))) (q (q (w 0x12ac2568c22984f 0x30ae18e8a6a9853 0x30b60ca81eb053d 0x2bc2617c6231455) (w 0x46446a4af18a52 0x100443b4c31917e 0x100643687d510e2 0x2042619c62313ed)) (q (w 0x29bc4004c35879e 0x18945c34c3790ea 0x170c4cd81cc9873 0x30ee31c8683035e) (w 0x30f646d8c310fd1 0x30fe43a890910ed 0x31060e6899b039d 0x310e01583df1021)))) (q (q (q (w 0x211c551c6231545 0x311e1808a9e988b 0x1e043a28c130815 0x304e1d2877f1302) (w 0x29d45fbcbf714e5 0x218a624cae10c4a 0x213c3f7886117f6 0x313618182bc9897)) (q (w 0x163a627c4f30c25 0x843ad4c518c46 0x315620484a298a7 0x2b9262bc3d30cd5) (w 0x18e414f4c5989a2 0xe942798c2e98b7 0x63415e4c5d839a 0x12445f0418d8602))) (q (q (w 0x18945ec890b0c26 0x191416f4be18c72 0x17ec1cd85b312a6 0x32457646458a92) (w 0x189448e89ed1242 0x884163872a923b 0x2eec07c813d00da 0x222448a80e31032)) (q (w 0x2472110c87d0fae 0x120c02988f50072 0x88442842c791c6 0x1dfc248849f058e) (w 0xed41dd84d30ba6 0xe245e18bd8858f 0x31240b2812b00ca 0x102c356864b14ea))))) (q (q (q (q (w 0x24763128ae10072 0x3045a288670e55 0x317e1e984829787 0x26e44424c6191c6) (w 0x102a632c62318c7 0x24545e1863d18c2 0x120c029803910fa 0x31861da83bb11c6)) (q (w 0xe4352891d17dd 0x1b94630891d87a6 0x106447a878b0d2a 0x1dfc471848300a6) (w 0x2fbe1da83bb0ba6 0xb1c5f7891d10a1 0x23d43c586950dca 0x120c029847d0832))) (q (q (w 0xed41dd877f11c6 0x174c3c0891308fe 0x22c40718b18858f 0x26e40c0891d8fba) (w 0xa7c0f585570882 0x1ddc06486390ec2 0xe43148c0d09a2 0x238c24180530832)) (q (w 0xba41378c1097df 0x1ddc06486390c7a 0x14c01c898109a2 0x1064471848317de) (w 0x30344dc891c85d3 0x1a74185856f0712 0x29d40e58181030a 0x6bc3bb82cd053a)))) (q (q (q (w 0x18e436784d1050e 0xe411082e901d6 0x238c24180531302 0x5c629422189a6) (w 0x1334507889905d3 0x88435c848702de 0x1dfc2468491093e 0x174c3c586950dca)) (q (w 0x15241da83bb09a6 0x18f41e9840a8443 0x1fe45fd88b28617 0x26e460b46cf90d6) (w 0x11040e18a42923b 0x2ac61378ab10af2 0x2ac41c4891d0d9d 0x17ac0f682fd05d6))) (q (q (w 0x250c2688c230eee 0x3ac06480e90946 0x1aa431e872f0eca 0x1b9401c840b0d4a) (w 0x10643bf89810f16 0xed41dd805308fa 0x174c3c0891308fe 0x21945ba888a8bd7)) (q (w 0x1d962a488131112 0x1fca042c0850fd1 0x247648a888b0016 0x11fc11083d30bd5) (w 0xb1c3c0891308fa 0x174c3bf88e30906 0xb1e314800c8443 0x1b439645eb90ba)))))) (q (q (q (q (q (w 0x2d1407d80ff01be 0x2ac6615861f090e 0x188c5ea4b7589a6 0x2f562e987870ee2) (w 0x218c3cd84b305d1 0x11bc3d8827117aa 0x2174266816f08a2 0x121c4dc84c7141e)) (q (w 0x15242698b750d72 0x2dd61b38c2485d3 0xc6e071831b13dd 0x244c23f82e90441) (w 0x1a82110c5d30f02 0x1ddc064800f183e 0x151c20284090a8a 0x260401c83bb0442))) (q (q (w 0x244c23e847f0832 0x238c24180530f02 0x1dda110c5d30efe 0x124417982e989de) (w 0xf4c4d0440591ea 0x204406484050813 0x120c02984190072 0x120c1e7862511c6)) (q (w 0x13cc0e546a191c6 0x21f448a8bc293df 0x38c4b24bc39022 0x21441e78bc292cb) (w 0xe435080530832 0x174c3bf88e30906 0x188c5a588848d43 0xccc2d984f30c26)))) (q (q (q (w 0x6a415082d505b6 0x2f0c0d788649787 0x120c428887f1112 0x1a6c2028c5697ab) (w 0x18941318b870d32 0x7341168bd515c2 0xc015803303a2 0x1e2c34a80390d42)) (q (w 0x238c241841911ea 0x310234dc5d30efe 0x12443bb84f1151a 0x1bc434283d31342) (w 0x1b3c2438419077a 0x1a8607489430192 0xe4029881101d6 0x1d925f7c3cf0832))) (q (q (w 0x3036428891d01de 0x30f44c3840110e9 0x2164580885c8803 0x1002612c86110c6) (w 0x124424f8777052a 0x27e419b81528803 0x128c079808f02c2 0x19ac39786670cb2)) (q (w 0xe435287010816 0x199e27881cc8cb3 0x199c20083d30cb1 0x7340d4822d00a6) (w 0x744137826304da 0x30341378c25035e 0xac01981d1039a 0x1a545f78003076e))))) (q (q (q (q (w 0x120c20c878b0ce6 0x1a6c2e9877f11c6 0x204401981cc8803 0x196662183cf035e) (w 0x1a6e1db83cb15cd 0x11fa5f7c487131d 0x1e04489847d0802 0x3102200c2210ba6)) (q (w 0x1bc43bb868509e2 0x26841de80c90922 0x303602984191022 0x314e42b89b910b9) (w 0x18543118333159e 0x2b3e248849f05e6 0xc7457a8a5310e9 0x9c422d4c57873e))) (q (q (w 0x31760e88c5d08b7 0x1c2c62e8c5718a5 0x95c2798acf0d4a 0x303401981d1039a) (w 0x1dc447a878b0d2a 0xf4c1e784190f0e 0x174c3bf88e30906 0x7ac0f3834e8e17)) (q (w 0x185412b81cb032a 0x1a1427884ef159e 0x1ba437887770da6 0xef406480e90922) (w 0x1c2c0158c431342 0x1e2c34a83cf07a6 0x120c029841911ea 0xdf42e9877f11c6)))) (q (q (q (w 0x99c2ac858e8e17 0x3ac32c4acf8c46 0x314e20c8053181b 0x1e2c34a8c0d0e15) (w 0x238c24180530832 0x24fa385c5d30efe 0x295416d88db0b66 0x213a606cc3f0542)) (q (w 0x12766068863093a 0x1bbc606c3cf0779 0xcc4cd868318af 0x310a62ec1cf039a) (w 0x317401583df0d42 0x106401c849d0352 0xc741cf46a180a6 0x236c4a0880098bb))) (q (q (w 0x121c0054c6198ba 0x318442b88630fde 0x1c2c62986a098cf 0x120c3c586950072) (w 0x1a862e9877f11c6 0xe72042c9170109 0x1524042839f1432 0x2dd442b4085963a)) (q (w 0x21443187d30fde 0x11fc3508400810b 0x174c3c0891308fa 0x189456f44018442) (w 0x18a41378a868d43 0x230458088c88e17 0x233458ec70b1433 0x1e1c3b888f50d42))))))) (q (q (q (q (q (q (w 0x15a25bac5d30efe 0x317416083990be2 0x23242b4c31d127e 0x1ddc14a8b751102) (w 0x151c2a2885b116a 0x174c3bf82210802 0x18f45f042218a92 0x1f5c4b288648803)) (q (w 0x6b43354b759112 0x259443b4be187a6 0x29ec3fe4c538fd2 0xb9c3bb4c6990e2) (w 0x2c044a887de98d7 0xd8416c4c6d8bda 0x1f9c48487e898df 0x292c5ae4c718636))) (q (q (w 0x31c45ba4a4b97ce 0x29062a48a4098e3 0xd5c1ae817b0401 0x31ce2a482d905b6) (w 0x35424f84a115cd 0x11dc0678a1098eb 0x174c3c087450442 0x16ac54d869898ef)) (q (w 0x10e4564860d068e 0x35463a822b0c66 0xe463b8819133a 0x1d1411080c308ee) (w 0x238c24180530f02 0x174c3bf88f515be 0x73254dc5491026 0x1a54013802f17aa)))) (q (q (q (w 0x1dfc47a88e30f16 0x2b3c2ca4ac98ba6 0x31d43b184330872 0x2b2459f863d0942) (w 0x1e1c3b880c30072 0x2b7c471848300a6 0x2b262e9877f11ea 0x1f5c567c3cb18e9)) (q (w 0x22144dc811910fa 0xe454d887f1592 0x120c02982210186 0x1dfc47188f515be) (w 0x9c5774a9b8ba6 0x9c01781d09593 0x2f561e98c7495df 0x31de440803916ea))) (q (q (w 0x319440c8acf10f9 0xe463b8a9b142a 0x244c11080c308ee 0x238c24180530f02) (w 0x222444085d30efe 0x3cc1a28c4e9537 0x2bbc0e68a750c76 0x14c0618027005e)) (q (w 0x4a40968816959f 0x173c5678b3f1242 0x2a6c3508ae10c4a 0x1a5411080c30072) (w 0x120c02988f50f16 0x173e2e9877f11c6 0x23f41e58c751031 0x205e4458881123a))))) (q (q (q (q (w 0x131c22883ed1229 0x205c4444a9b8992 0x30c01c876501de 0x1dfc471848300a6) (w 0x17b461347658ba6 0x309e1508986902f 0x21d2627cc53102e 0x236a63bc947184e)) (q (w 0x313c63cc875184e 0x9c01781cd0352 0x174c3c5869517f2 0x3c60d8bd4989f) (w 0xe462780d518f7 0x238c24180530186 0x2842627c5d30efe 0x28463f48c31064e))) (q (q (w 0x1f2c3d48c190fc5 0x234a3d4ca11176e 0x284640087c71832 0x30c63fc8c190f75) (w 0x31f62a385450eed 0x236a618c9b91861 0x9bc3d48a119422 0x33c5fc8aef04da)) (q (w 0x1d143c5869508ee 0x174c62780ef0f02 0x29dc4dc88b28f53 0x233463a83350796) (w 0x35431c812d0252 0x31d457d88b498ff 0x11dc5808c310796 0x12ec1ba8a349863)))) (q (q (q (w 0x20a43e18a33133a 0x30c136826f1862 0x28d62a488fd00a6 0xe1c1668c7d17a9) (w 0x14c061812d0252 0x1d1451a8c7e9863 0x30c07782cb0f02 0x238c2418c3100a6)) (q (w 0x174c3bf878b0dca 0x9b41378a110072 0x313c07787a91862 0x88401c85cf0eca) (w 0x238c241878b0dca 0x28522e7c5d30efe 0x2ae443a4a11863a 0xab411080cf159a))) (q (q (w 0xe540bc89f4946b 0x1f9c53e82c90636 0x284451a82cb159a 0x33c5fc8aef04ae) (w 0xab42e7822108ee 0x1e04489878b0d2a 0x163a18dc5490ba6 0x28424fac4330872)) (q (w 0x121c4584a1188ee 0x31d407d83cb146b 0x14c18d8a111192 0x30c48988e30906) (w 0x174c2e787810efe 0xab411080cf0072 0x3f45e181728637 0xf3c43e8915010e)))))) (q (q (q (q (q (w 0x219415082c50302 0x5ce0b08c4881fb 0xab460d892101fa 0x14c007863911ea) (w 0x3f601c88e30906 0x24544dc898f14e1 0x284626989bd1376 0x16c1ef89151729)) (q (w 0x120c3c0891308f2 0x732538c77f11c6 0x1a54508899b035e 0x1e0448984790f16) (w 0x120c02986390d06 0x174c3bf88e314e2 0x2cfc07e8a710b86 0xc401c848300a6))) (q (q (w 0xc6c3c0891308f2 0x33c061878b0d2a 0x1dfc47182ad0442 0x29d45fe4a118ba6) (w 0x1a845708625067e 0x2f0e1d9840a972b 0x33c07e8b951421 0x2cfc06186390d2a)) (q (w 0x1e0448984790062 0x120c02980390636 0x1b943bf88f511c6 0xab411085d30f16) (w 0x24840b9888881fb 0x3c31c88f51836 0x1dfc471848300a6 0x2222508c0390ba6)))) (q (q (q (w 0x1b9407e8a11172a 0x18e459f88f50f16 0x1e0448984790062 0xab411080c30636) (w 0x238c24180530072 0x288a07ec5d30efe 0x1a6218dc31d1636 0x27840e8425b84b6)) (q (w 0x60462e82571423 0x884067831d0592 0x174c3c58695055a 0xf3c45840fd81fa) (w 0x3ec618c487172b 0x1dfc47184831893 0x238c5364c7f8ba6 0x320e2e9877f1903))) (q (q (w 0x88406780fd18fd 0xc0415e40fd855a 0xdfc4ec4c7f8306 0xcc15c82bd03a2) (w 0x8e434c4c858056 0x184c15983010396 0x248453a83450712 0x36406986330c72)) (q (w 0x32142004c878072 0x189423f8c7f0832 0x29d418083a08803 0x321631986390d32) (w 0x2cfc490863902e5 0x30c0298039159e 0x18945c3862515c2 0x3f4110885b10a2))))) (q (q (q (q (w 0x120c47a878b0d2a 0x5ce2e9877f11c6 0x2b3e0c182070579 0x1a621a4c5e70691) (w 0x102a554cacf1552 0x184c30884390bca 0x16bc5b98c42970f 0x60c15c82bd03a2)) (q (w 0x2aa45c3834d0d32 0xf3c43e4aa98692 0x16c10481d09887 0xfc40c48779153e) (w 0xf6c243846d077a 0x2aa431188851886 0x1e2c35b86950802 0xec41e488f50e8a))) (q (q (w 0x244c23e847f0832 0x1d8c37886330f02 0x238c24180530c7a 0x220254fc5d30efe) (w 0x2a7c49046a18d42 0x238c24180530072 0x174c3bf88f50d42 0x15b417989a0953f)) (q (w 0x322631183cf07a6 0x322e43f8939110a 0x184c2f2843917e1 0x2f62485c6251216) (w 0x315e51b890b18ae 0x6240c182f91916 0x2a7c14d82b9056e 0x120c3c586b70072)))) (w 0x1dfc47a86a111c6 0x244c23e847f0832 0x54fc5d30f02 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,262463237744594295481530728452),(3,1491011),(5,17114529951),(6,911162558709727164256689332265),(7,1805979735667294212),(8,98966516703367),(11,1053962173398220933),(12,311992929939422357805041467422),(14,1053962173398220935),(16,1053962173398220947),(17,702641815212294172),(26,140202431103130),(27,1769605),(28,67),(29,9408979023553701380196),(32,140201759989950),(35,71335183677961894102401192),(42,9076770962401871954055),(55,118759403692165),(66,58337164617812942398930972),(67,8412688185644134318228),(69,918830541721149572),(93,936845489248256133),(115,76771438552926975259410462),(126,54710092015594416674422825),(128,8412688174648816631956),(131,126940568637205895073488911),(140,1139543212245295261),(141,139102718107836),(142,139100369084573),(147,792320313167227023218662678549),(154,9408965514404019552462),(155,70730351531495095107010708),(157,65893393982525407459688588),(170,1878068121399910453),(183,1769679),(184,16979435581),(185,475419754656027827444652605481),(186,1139543212446818480),(187,132506051084433),(198,11363649248705133256724),(199,11363649242107861958661),(200,10773132750418941878276),(201,10773348923201055662084),(202,10773348927599370608644),(210,810742502202318980),(211,1026915284316102788),(218,10846928735012546469894),(222,66527433555988),(223,95668787273862),(233,8707894634869595381927),(234,106115154436265),(235,1387199398966370354),(237,16712007863),(244,12101681162682389569604),(248,139101174481053),(250,1806001728584532012),(252,1612355193830686758),(254,864795044384989340),(255,1860056472676327497),(266,130870204740245898366582796),(272,50779349004306304832184340),(273,2040054),(274,2596462900193605457090606491222064),(281,108210298305239612163219494),(288,130870278536229392593764366),(294,11275657359),(298,16108085391),(301,119687567112827634096349201),(318,8633945523490613641361),(323,1612349146516611113),(324,8892384591956164354210),(327,1085481870748164238),(335,14905230450026009223186),(341,619044376919470616649068347538),(355,911160443089542838655633596457),(362,12752183462),(366,135252682399925),(372,1860053723762974770),(376,1080994217999343788),(377,1720445434923434075),(389,262470491963666838497532100612),(397,139101174407316),(410,8194885800189954724829349793832992),(412,4650206290807966624812617752350180830123384880),(414,2039956),(420,14093889002891697938463),(428,8633945526239057166495),(429,9408893426020367302818),(433,1612349146718314566),(434,196820702371847),(443,631425893670432554441829171358),(444,76774980764688875326267534),(445,628947897528820497584986800276),(448,15053034108739421585474),(457,9408979016953410019490),(464,96718751587136349269319728),(467,10256961714365613096966),(468,8634058124478226407589),(469,896305396087570564),(470,14631461010),(471,124804368744580),(478,11953940561512800755716),(480,1031424932129874068),(481,112163609419908),(482,421967748591707827500592728362994609733636),(483,125358017388676),(486,9335174030108285902912),(491,13826064583),(492,22885113960),(498,1031427681311695017),(499,107603733124160381808033860),(506,8892303531561723437192),(507,4686017966014822866973),(509,17114464415),(512,1287477336712408598465836011303401074795778398695700672282783048155142),(514,124826313813701618007859250),(515,118760745894023),(516,2150183033198569311719959208411140),(517,15053020595190753755202),(518,27649843304),(519,1612358493171130438),(529,1646740),(531,8892375597402300121224),(532,130305551278212),(533,113260906021007),(543,1544795152307732550),(544,66527702065188),(548,139654017376430),(557,831929861542903520504553283625),(570,1080994217999302828),(573,423388947205881876),(587,15385134048311526514714),(588,778321),(589,1139548704904274066),(590,869285996003770420),(625,9335174023512826806453),(649,68914564662276679229382756),(650,4501446939737518915604),(652,4021795576570601553969),(655,11806492703663698731025),(658,32946918338680239438708780),(676,235),(677,136901949841589),(678,16711983305),(682,1639371844329701452),(683,1639371844329504812),(684,1639370194458083372),(686,306277763567206420),(692,1139539361538678962),(699,38387490355314592152240172),(700,13503584177088541343790),(704,131957436039342),(705,139654017433774),(728,886454532365473789395949920292),(734,140201894068383),(737,10920940896237092413448),(743,3894670828974691033363693313622057),(746,631425893486019173392735183010),(751,125906229469331),(757,61149356030105994762009228171599577129),(762,1148555905367113890),(772,110016271317446433922424869),(782,140203706269886),(783,138553767559237),(784,5172633493308538258687149508755618),(790,1751936540138848260),(791,3481897),(792,1769950938648330244),(793,1787965337157812228),(794,10957937992465178337321),(795,1751958533056086060),(796,1823994134176776196),(797,3318039),(798,1842008532686258180),(799,27985150020),(800,8633927509091902857378),(801,97021019899522999416127536),(802,76471679389625042762875042),(805,3350793),(808,3350797),(809,3186959),(811,3318031),(812,402911604426765493359100950997161499312134),(813,3547409),(814,2150165698410872832571265144373252),(815,3252501),(816,3350805),(817,3186967),(819,89464348020145289039216648),(821,262470492037476332793191841836),(824,3547421),(825,3547423),(829,3318049),(830,3350817),(832,8633945523490613698722),(834,3350821),(836,3252519),(840,2109531549725444853037173026586632),(841,1148557009711120574),(842,3547433),(843,126034501461787381667758092),(844,1783483730447679532),(845,2150158270166432550494117516427270),(846,1819512527466643500),(847,14497161385),(848,14094177233269661982814),(849,124826092160020613624643610),(850,14352044320389790793794),(852,14499618272979467206722),(853,14794766178158820032578),(854,14942340130748496445506),(856,2531625),(859,3547445),(860,1026930678283411508),(862,3137847),(865,3547447),(866,15237560095721850101786),(867,229256362475570),(871,9334953290496572047390),(872,3350845),(873,3187007),(877,756685010740740136),(882,3547457),(883,100617462030469),(885,3252549),(886,3285317),(887,3318085),(891,3023177),(892,3481929),(893,3514697),(894,13490266260),(895,1837537925454839866),(896,14610298737421724516418),(897,3318097),(898,3318109),(899,1646761),(900,1026900988382969956),(901,111225640025577310529265705),(904,900800198816596040),(907,2941269),(909,3514709),(911,2810153),(913,3449175),(915,3514711),(917,864771401797632064),(918,138548264091780),(922,1143994578694602878),(925,1080944183911415920),(926,819735405523927094),(928,77077655076564336978944157),(930,3416421),(931,3481957),(934,2941225),(936,316951037510582239310199111718),(937,3481959),(939,77077655076558840494653602),(941,810728206269186100),(943,3285357),(946,3894670816280969927410086979305493),(947,657604719426961424),(951,38690090848700107722194961),(952,3481969),(953,9408893426019830349981),(955,227057339220018),(956,881506399244266231986032812052),(957,38690090808144070703448096),(958,107598382910851808959569961),(961,1646728),(962,124524082295756912652320816),(966,126034354072493372836585513),(967,51177427936563469212387987541813526534),(968,105565330604063),(969,1026920232789541012),(970,1117012568181407864),(971,626470506108579840553397854364),(972,314468810017930061361778638892),(973,1148546562806874247),(980,246385371446122141955693079240657439260693),(981,27985059917),(982,7748766888976145620096114215395422),(987,3837377681476385538089),(988,1139548160786202828),(992,981897982155816976),(998,38690090794627773793378324),(1004,9334921796642577686697),(1005,77077654932443652016119970),(1018,71335183677961894706446504),(1019,711649014467035166),(1026,13134550210372683866153),(1028,109962438058089),(1030,3837377681476855341064),(1032,247610980104290664207699984388),(1034,1031427680908943508),(1035,9408978988365301334044),(1036,1139514621720789020),(1037,136905372393641),(1039,139102919237789),(1041,1148557008100057247),(1043,187473511129126),(1045,1396149423549374502),(1047,1612349146718289993),(1049,1612349146718314569),(1055,1144052859924390009),(1066,316949223900316223354356105245),(1075,14497161351),(1076,66527433359380),(1084,1026940575633997924),(1085,544992734080311325),(1089,981897982156210240),(1094,886453928013438110653714071558),(1095,109963242954804),(1096,1842008535035191302),(1097,1080962875139153972),(1098,139104395632813),(1099,5132068670474125223925816122163359),(1100,1053962173599522951),(1101,1144039663100477509),(1103,1116972980930379896),(1105,1144014365272825887),(1107,36574175475913290428973073),(1115,562167573939998187117336524166015591006212),(1121,1080983771162443888),(1123,9150454357554480742416),(1125,9187559540726332858536),(1127,1144034165945630846),(1134,316949223900316227203116556317),(1135,1080963974248079414),(1136,107901352276055761768742960),(1137,3383639),(1138,12654934849062871531528),(1139,3383607),(1140,28318010464902690997973752619012672195767316824068),(1141,131401304367238),(1142,14093884496544566616126),(1143,140203706269907),(1144,8043492071200085131404),(1145,17114833132),(1146,3383679),(1147,1067452075250319412),(1148,139104932995301),(1149,14563606600),(1150,17114833084),(1151,136903694819497),(1152,51681744683028),(1153,2629941),(1154,1121515062927687752),(1155,132506051084489),(1156,140204712665269),(1157,4259615216468468461198438954293855456258932764),(1158,140204712566957),(1159,2941271),(1160,140200014921887),(1161,3416405),(1162,119309897105472),(1163,139652540383304),(1164,119307615404062),(1165,140204713017532),(1166,864760402520047646),(1167,38387564029692099004981277),(1168,2435213428603421245444),(1169,16712081609),(1170,135802303979668),(1171,77078356124919273377595554),(1172,977380083239551028),(1173,1396146124410445839),(1174,132504104698025),(1175,16175005897),(1176,119307481186332),(1177,1387138925356941332),(1178,9335137996364538290345),(1179,3023207),(1180,139104396026044),(1181,16711876791),(1182,100617059377311),(1183,139104999710901),(1184,140200685994143),(1185,1134976378954219550),(1186,111225861422538290866487344),(1187,1144052852475240513),(1188,104465886945415),(1189,869295344739147911),(1190,140200685854862),(1191,2040040),(1192,139104999612573),(1193,9335106446975810519202),(1194,92369580384296),(1195,196819359965222),(1196,3416373),(1197,139104395829436),(1198,2793781),(1199,306275014788022292),(1200,3984965149814424109076),(1201,3837377684774584614932),(1202,139100503318685),(1203,104465886994601),(1204,9408893424920318804130),(1205,14899937361),(1206,127554691555464),(1207,16980082797),(1208,3449209),(1209,9335106449724992143505),(1210,106115154444463),(1211,103366241173637),(1212,576527279736979476),(1213,76473192193778621430956194),(1214,70376864907284),(1215,11342610577),(1216,3383655),(1217,12619050184275017670664),(1218,9335137999664684245168),(1219,140200014921894),(1220,17114800344),(1221,140202229760159),(1222,139101174366365),(1223,118760745894033),(1224,11437553318590417354790),(1225,118760745967749),(1226,25703465030),(1227,3449161),(1228,1148557009711120606),(1229,10773348927599706152964),(1230,9335106447525834768546),(1231,576527279736995910),(1232,2150183033198643116711202311913476),(1233,100617461989524),(1234,6494042136800291520647),(1235,76473118411324069437014148),(1236,1396149973036736550),(1237,9335106447525364908189),(1238,2435217944298347732996),(1239,9408893420522138075298),(1240,33249297417062336535273510),(1241,89464680070535919931039782),(1242,125906229543045),(1243,11437553318590417379366),(1244,1974473),(1245,1026930679088717888),(1246,186923755470921),(1247,1026930678417629238),(1248,103366375415972),(1249,1950092727203282982),(1250,125357747904517),(1251,16175055053),(1252,869298644079460514),(1253,15200626079025269907526),(1254,1148538315596882077),(1255,267426484283635815526437519368),(1256,89464680070542517336350758),(1257,99517749108884),(1258,3837251568591855321096),(1259,9335097462319832473764),(1260,14093889002891697963059),(1261,139654889455711),(1262,115759370103550851404333104),(1263,12101681162682389569606),(1264,1212425),(1265,8412562066711552172180),(1266,17114456265),(1267,8633913993345218396301),(1268,136905708339401),(1269,36573843420999817516859428),(1270,14093889002893577035807),(1271,89464606297080319579594788),(1272,945894393560854487196217425982),(1273,27984953364),(1274,111225898279994892218916935),(1275,14093889002893577429086),(1276,2150128559605231334346751075393563),(1277,8892384591956298449055),(1278,186923755315220),(1279,77077654945958849548664980),(1280,8633945525139679756445),(1281,1148555360443310239),(1282,12544812900801583775764),(1283,12544812889798481444884),(1284,118759403962501),(1285,8892384591955962904733),(1286,945894393560867997993488883774),(1287,14497194185),(1288,10921139081558731595812),(1289,8633945524589118611601),(1290,1531362974144831556),(1291,8892384591956298621090),(1292,140203101388907),(1293,1148524020133937318),(1294,1337629569448460326),(1295,1139548160853319868),(1296,131954818023495),(1297,1139516820744847508),(1298,104464276111455),(1299,124807187701924),(1300,124806717800596),(1301,500916914047738640329096488782097111679042),(1302,15906570445),(1303,8449626707038779580580),(1304,99135754491495030840434705),(1305,131953610440816),(1306,16913211464),(1307,1387144422915194909),(1308,1108016912255041711),(1309,1053962173599064197),(1310,11342610567),(1311,70729281750959153810415793),(1312,9335183005420965167266),(1313,1612349146718314534),(1314,16980566204),(1315,139105000005805),(1316,63477898354492282171850119130596819009),(1317,945894395626970900890638942302),(1318,262463237744544753136515039236),(1319,1080943079768596521),(1320,122058073039007),(1321,12953510063),(1322,140200686051509),(1323,1139548160786006189),(1324,1148557009710989502),(1325,1477237857281671176),(1326,77078356106880135856562338),(1327,1135039057156775977),(1328,8633945517992719958175),(1329,1769567),(1330,119309091799092),(1331,9335106449725394895010),(1332,1135011022027219100),(1333,1139536062668251304),(1334,22952001609),(1335,106115154362527),(1336,13909709774388678098953),(1337,4722911454162846089248),(1338,14905446628855839596585),(1339,1144046255405473857),(1340,1135039056150732865),(1341,140200014946463),(1342,16912924830),(1343,132504104640685),(1344,1139540463466348708),(1345,631423777607526361175199858847),(1346,33853944681723146380099628),(1347,13577380161132121882672),(1348,762599174271048242202402865158),(1349,389327891109150983242244042177918917541894),(1350,1769481),(1351,1769493),(1352,869299739899117598),(1353,10921215660898096906281),(1354,9335178529859555410082),(1355,1612358493171130441),(1356,115463853331053361089617967),(1357,99140108427516626990530568),(1358,111229919737759704493654096),(1359,344397659372054195594693541047958285484036),(1360,76473819410093227157823650),(1361,111225861422538290866487376),(1362,14093889002893576904751),(1363,927845989125062799),(1364,755980327032287872711354854366622154640948331762930694619690758022249832855519238),(1365,1747458235386396716),(1366,33853944744784538091667500),(1367,21763099804354644795244548),(1368,1026926830060634181),(1369,107598382910851807147368453),(1370,1396185707433091110),(1371,1639371844329504817),(1372,103366375415956),(1373,1319590975911280644),(1374,1603340298196131876),(1375,108210298305247859372908582),(1376,247607956756593339174915981316),(1377,196819561496583),(1378,1612345847981678639),(1379,1031423832416919700),(1380,10920940888539839766533),(1381,1612345847780728911),(1382,106115557138460),(1383,11363433067126389547028),(1384,1139516820879220884),(1385,1139516820879220900),(1386,13134550210374026240036),(1387,520004296064489325491672697546132056031262),(1388,16980082867),(1389,1139514071965794452),(1390,468429891482976276),(1391,1720445434923409502),(1392,14093884495993535733819),(1393,99514258907200),(1394,13135613061535890161741),(1395,262470492037476332790507159556),(1396,703169589535524665697258078220),(1397,81921737293916),(1398,227057339244594),(1399,10920940892388331790341),(1400,9335137994715271078064),(1401,8892393620597372231855),(1402,106115557138606),(1403,386605299826214757733571640212996665507844),(1404,9335137996365947805872),(1405,1603340298196131908),(1406,14093889002892771704891),(1407,16980476083),(1408,140204713058533),(1409,24093073512),(1410,1148557009375109293),(1411,1107989974220161063),(1412,130303739011220),(1413,869298094457880751),(1414,51177306242105847302383458256748167174),(1415,9335183041156771053688),(1416,1612344197237891113),(1417,1139543212245352635),(1418,626473226634512921529914081442),(1419,579421832443704358700487573558),(1420,1139510222534189204),(1421,12617949347),(1422,911200946384194095080381358121),(1423,11400556238304780255240),(1424,15975452360722967052326),(1425,9408965512754818834591),(1426,140204444549336),(1427,23958618180),(1428,1396151622304153647),(1429,4219216619733235869011128433573952),(1430,99517748903973),(1431,6973648475517619568776),(1432,9076667379610442653865),(1433,188025011822665),(1434,1531323391055077468),(1435,103366241173661),(1436,122060287893705),(1437,118761148981407),(1438,986375739904491654),(1439,2435204420304856203268),(1440,210564664803378),(1441,7969898762884705452072),(1442,118760746164357),(1443,7121258456354290565160),(1444,2150158270770895451292580360273924),(1445,139105000104165),(1446,1396149973036736553),(1447,2039991),(1448,495230423574843420504071676036),(1449,9335106449724992143519),(1450,9335137997463043367074),(1451,128453091209504457738747984),(1452,2089209),(1453,14496702599),(1454,14093889002892973293630),(1455,6678478041342865866792),(1456,113945981437170503245029414),(1457,8560320682280187363476),(1458,576527279736995913),(1459,631423777164660390964994629766),(1460,1139548160047677613),(1461,67102983902949884914958470),(1462,1612355193830891558),(1463,12545263207980246573124),(1464,229254953140297),(1465,13134550210374361653293),(1466,864790638552858652),(1467,131957436178606),(1468,227055929729062),(1469,11400664334043095466032),(1470,55530236444692),(1471,1148524019999637544),(1472,1085497268139270320),(1473,999903583163113607),(1474,9335106449725327786146),(1475,67798375982450341819159346552366448702),(1476,911162558709727164256689332241),(1477,1603343596999450660),(1478,186923352809492),(1479,130881457452301340566282278),(1480,1148557008569901229),(1481,16175054993),(1482,16913072199),(1483,1818705),(1484,135802303979684),(1485,402911936814869315272106374953688254005252),(1486,70729281737441757120184479),(1487,2039903),(1488,8892384605701603426437),(1489,454914144798801961),(1490,1148550411030347951),(1491,1148539963522277535),(1492,1387199398966370324),(1493,1114133),(1494,1661888742619365449),(1495,4722938507100114632774),(1496,139104060186781),(1497,4722938507100114632777),(1498,1139543209829277853),(1499,140204712566941),(1500,1062975421309026341),(1501,118759873552517),(1502,487301963811341286000979146616945768546308),(1503,15827774829740914409480),(1504,9335137996365948010660),(1505,123314344715802654561312834),(1506,13134550210374361489413),(1507,206716307021865),(1508,1612355193830449159),(1509,107598235323386771133341701),(1510,14093889002892771729467),(1511,1032553218662287141958863921200),(1512,122060287844497),(1513,96718788444595699803717673),(1514,262471398473541570393417072646),(1515,911162558709718157058307104816),(1516,14905541226988472623148),(1517,106115154444447),(1518,61662153550823260205219972),(1519,36906484864752656242797881522467237937995651031057),(1520,2150158270166358740993775751208999),(1521,1612380483202383942),(1522,1612356293946572838),(1523,945894393597824541485775437862),(1524,99135754491495030974652433),(1525,1612345847780466735),(1526,71949455215093597053727734357408686116),(1527,13490094225),(1528,32039965719552235623956508),(1529,6896333734051585950770118976045076),(1530,111225898279992692591681584),(1531,67128610250040862891164607874255290397),(1532,36573843389476818275966980),(1533,140204712583327),(1534,792320315233275877970602598421),(1535,1567303802917847068),(1536,224854557515780),(1537,6896266881057523100728178394578948),(1538,67797524066769466065261982709740748804),(1539,544992732738035719),(1540,999903582156546207),(1541,8377635450273033844062937831333906),(1542,11953940561512733646852),(1543,1085492862978392118),(1544,67797889199666280854604207399996104745),(1545,67798274510973343066913610578572681225),(1546,8855252377839759532060),(1547,8855018186257331568670),(1548,140203907080337),(1549,15238812103562534223890),(1550,186923755470925),(1551,59485001557597738060211486389254012932),(1552,8228229753756299026496),(1553,9334917261699016212510),(1554,810717209676251188),(1555,140200014946470),(1556,9334917244657592696886),(1557,1139536063003795624),(1558,8194816467083355486296141260275716),(1559,4103510000078896115692321176743685211910930498),(1560,16913211463),(1561,14093884496545103880286),(1562,247610980067397176060280881156),(1563,1135013220109959198),(1564,113945944516666255821168681),(1565,402911604426740729721984663024306829180932),(1566,9371761210253755842588),(1567,869294795788369974),(1568,6004316231099598000573751083728900),(1569,109964048261184),(1570,7464520996142242140348623136358440),(1571,7383678542890939551948776709464105),(1572,16912646215),(1573,810717205783543838),(1574,11363487112520337170452),(1575,30076339287856706781700809289680363541),(1576,911162256773433679878044844112),(1577,9372085499664435429404),(1578,1567311500438765596),(1579,157161152781449457200072625001776745010302987237269361675353817092),(1580,1603468391300767821),(1581,163425616602537183589726994436),(1582,139101174407344),(1583,22952001615),(1584,869294245697011742),(1585,110513804410944),(1586,7416455879686718693440),(1587,7121235915260368945182),(1588,9408920441015759192094),(1589,1860040526267899954),(1590,9408979020800894730268),(1591,1148553157863202994),(1592,68915450196062556742139932),(1593,1107991623487602860),(1594,262471398731795987425350795270),(1595,76169005104744785628373046),(1596,1135006623040782390),(1597,562161923869055847555388785327993295781892),(1598,27716837426),(1599,11363487112520941248532),(1600,27716730953),(1601,66527433572425),(1602,239464030278880823362531608179477474485511243004166148),(1603,2341892665910546181901139472242133088654345040331739930630),(1604,519972560604078426242473276247592399290372)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ac49981890cb1 0x14c3c586b70d2a 0x10643bf88e30906 0x1e04489847d08fe) (w 0xe454f86598ba6 0x24e46198884953f 0xaf443f85ad05f2 0x61c1dd84010572)) (q (w 0x11f423f8a9f0006 0x1e2c35b86950072 0x120c02987811226 0x1dfc47a86a111c6) (w 0x31946214a9f8ba6 0x24e42b9888498cb 0x8ac1a689ab0c26 0x6240c1887f0d32))) (q (q (w 0xc22645c5491026 0x1d1426f878d0426 0xad41a689d8991b 0x323e36583090d32) (w 0x2214238855b0b49 0x95c13282670f6a 0x22122d2c56b13de 0xad462882f91272)) (q (w 0x128c2d6841f082a 0x323c2d282f30c1a 0xd246458c8d10fe 0x1a543c0847718ca) (w 0x1e1c3b8878b0d6e 0x23d435088e30906 0x1f5c36585d30efe 0x318c43e45a581ae)))) (q (q (q (w 0x323c0e883cf04ce 0x29c463283491916 0x1adc34a87d70b4a 0x1a8447184830f16) (w 0x35c2e9877f11ea 0x2b843128c868b4b 0x1a5437289210b4a 0x18cc47a86a10f16)) (q (w 0x14c06988910e6e 0x174c3bf88e30906 0x169601c8a9f01b2 0x33c07d83cf1229) (w 0x26dc0d58c8493df 0x1b9401c89ef15c2 0x120c029878b0d86 0x1dfc47a86a111c6))) (q (q (w 0x5cc06980d90ba6 0x5cc54f85a5136f 0x3ec243888e82e7 0x174c3bf88e30906) (w 0x6bc16945a5819e 0x8824f7c347053a 0x14a41f74a718b4a 0x29c21f7c48708da)) (q (w 0x84c2ab40fd81fa 0x6243bc82bd153f 0x2aa43118c3518a3 0x1d143c586b70d2a) (w 0x11f423f841911ea 0x1d8c31987811226 0x238c24180530c7a 0x2302554c5d30efe))))) (q (q (q (q (w 0x21bc56f862316aa 0x248256fc549104a 0x120c02980391552 0x2aa62e9877f11c6) (w 0x21b445c8821142d 0x16fc6394a178a92 0x159c2fd88710b66 0x285e2ff8a171272)) (q (w 0xadc0c482f91912 0xe4554829b0572 0x238c241878b0d6e 0x244c23e847f0832) (w 0x1dfc47a8adf0f02 0x30cc50b4c638ba6 0xae415e85ad05f2 0x1adc63181870776))) (q (q (w 0x11fc3bf88f50f16 0x19642e987811226 0x188c1794c338072 0x1104279840b156e) (w 0x16c0e881cd07a6 0x1e2c34a83b901ee 0x1d8c2e9877f11ea 0x1df40b8878c956f)) (q (w 0x1d140c48ab702e3 0x22e23bec5d30f02 0x1524436882116aa 0x1f741f787e2956f) (w 0x318c1918a1698c7 0x106c5518c63956e 0xec41e783bd0826 0x1bc406c80d70792)))) (q (q (q (w 0x16cc6394c659122 0x1f8c2ad8b4b15fe 0x285c19183210faa 0x15cc3094a17956e) (w 0x188c1a48699069a 0x18cc06b8183142e 0x36447a8adf0efa 0x14c067889101a6)) (q (w 0x174c3bf88e30906 0x1e1c3b88c64990b 0x224447a8adf0efa 0x238c2418053019e) (w 0x128a632c5d30efe 0x13cc4a282f3083e 0xd2464782670396 0x319423c8a170c46))) (q (q (w 0x2b7c490877d190a 0x244c3c586b70d2a 0x1e1c3b888f50f02 0x18cc06b80cf06fa) (w 0x14c06c88910e6e 0x174c3bf88e30906 0x1df601c8c3301a6 0x7444a2c0af155d)) (q (w 0x84601c82070422 0xa5c56fc1890b61 0x60c10882b498cb 0xd2c1a386990122) (w 0xef41fc8413169a 0x195444886f1079e 0xe406980d90c66 0x23a2108c29718fa)))))) (q (q (q (q (q (w 0x72a642c2970306 0x321e1848207035e 0x31944f78c85056a 0x1b2c3be829718fa) (w 0x35c06c80d30c66 0x1a5436180391866 0x14c4c0878b0d6e 0x174c3bf88e30906)) (q (w 0x5ce07e817306fa 0x22223bec1891909 0x315c4444c338c4a 0x11fc20c88e30906) (w 0x1a843c0891308fa 0x1e2c35b877f11ea 0x60c554829b0ba6 0x1a8401c81870312))) (q (q (w 0x315e2e9877f11ea 0xae414d84011111 0x1a5401c86a118ae 0x14c47a878b0d6e) (w 0x11f43bf88e30906 0x10062e987811226 0xf7c350ca3501fd 0x95c0d481cf00b6)) (q (w 0x20041af839505aa 0xadc17c83df90ea 0x1adc34a829b01d2 0x1dfc47184830f16) (w 0x174c3c0891308fe 0x127c1844a358802 0x18dc3648be118af 0xa64642c22d159e)))) (q (q (q (w 0xae415e81cd03a2 0x1adc34a81870056 0x1dfc47184830f16 0x244c23e847f0832) (w 0x2aa2644c5d30f02 0x10041be8c89146a 0x3122200c8c90072 0x238c2418401019e)) (q (w 0x1962200c5d30efe 0x3f40b98401136e 0xdf464349b78072 0x27bc3be82b5136e) (w 0x35c06c86330d96 0x100414b80eb0cb2 0x14c0b980fd1192 0x1a5435b88e30906))) (q (q (w 0x174c3c5877f0d86 0x2dd442840fd8072 0x10065f081cc82e7 0x179e2f382e10c21) (w 0xb4418482070395 0x2c044384659867e 0x30d24dbc877137e 0x28d620c89ef8312)) (q (w 0x8d4095812502a5 0x26cc34e8309046e 0x31445b986290b16 0x16bc14c88110ef2) (w 0x28d415c82bd079e 0x18cc31c87630d96 0x1a5401c89210c7a 0x1d143c586b70ce6))))) (q (q (q (q (w 0x244c23e847f0832 0x238c24180530f02 0x1fea092c5d30efe 0x26ce43688bf17f6) (w 0x20d443b8a910c89 0x305c2df85ed1846 0x19164d989390bf6 0x11c4234801d0135)) (q (w 0x1524264815d08c6 0x187453c85f30afa 0x12ec1b988890c36 0x21d440083df0b92) (w 0x62417c864511b6 0xa6c07482b9056e 0x10043648c568137 0x2b3c11683850c6e))) (q (q (w 0xaf40e681d10532 0x4940c3802b0572 0x120c04d84190072 0x11f423f877f11c6) (w 0x1a5435b87811226 0x230204dc5d30f16 0x18a450c41259602 0xa5445a8c6f1102)) (q (w 0x233463e87790b92 0x1dfc04d854110de 0x1e043a2878b0d6e 0x61c4f7409b8ba6) (w 0x14c2f9c4190072 0xf3c55781d08c8b 0x18e434c8a750a3e 0x14c01c89210c66)))) (q (q (q (w 0x124c54580f293df 0x100432b863b0806 0x29d4136837f0706 0xac0e681d1045a) (w 0xae415e829913de 0x106401c8c7f0c8a 0x2f840e5437f80a6 0x1a64184825d093e)) (q (w 0x20443bc8b730aae 0x18cc3b186cb079e 0x10643a286950c7a 0x1e04489847d08fe) (w 0x1dfc471848300a6 0xae414c85af057a 0xe0e2e9878b0d6e 0xac0e68c8503a1))) (q (q (w 0xae415e82990706 0x1b9401c837f0be6 0x1e2c35b86730d2a 0x244c23e847f0832) (w 0x238c24180530f02 0xdfe04d85d30efe 0x13bc2c888fd11a9 0x26cc275854f0ab6)) (q (w 0x12443bb84cf0762 0x234c30485908707 0x13bc37783ef0ec2 0x22f41e783bd1162) (w 0xec424887770706 0x6240c083c90832 0xef21c1c25905f2 0x1ccc35286ed0796))))))) (q (q (q (q (q (q (w 0x100620c84a30e5e 0xe0c34c86eb1819 0xe451b82fb0802 0xe0e0c181890832) (w 0xc2436686ed1819 0x116405745f38832 0x1960e7859100ca 0x159c41a8a611005)) (q (w 0x308c4d984eb11fa 0xf7c44446098a92 0x156403282570c12 0x1c3c048808102d2) (w 0x192c328867d0ec2 0x1bc437786eb0ca6 0xef427784f10dd2 0x1ddc0f684cf079e))) (q (q (w 0x100420184910be6 0xbe420c83b10072 0x127c1e7840887bf 0x6240c1838307be) (w 0x3a415c82b70302 0xe41bf80030536 0x1e2c32d86b70d2a 0x11fc20c87870ee2)) (q (w 0x14c3c0891308fa 0x174c3bf88e30906 0x2c74440409b8136 0x172414a88b518de) (w 0x21bc4668c7d0ef2 0x1d143b8809b0a82 0x1e043bf87870d6e 0x3f411085d30f16)))) (q (q (q (w 0x2abc0b183868137 0x29d434c81cf0682 0xdfe01c86390c66 0x13c41bf83370d45) (w 0x12442498777079e 0xac40c180d901a6 0x29341bf43838566 0x26e445c437f8072)) (q (w 0x121c26643df9152 0x1f0c456840188de 0x17ce5a583de8813 0x17cc304c9b91161) (w 0x70c1c381630812 0x26043bb84f70bc6 0x233c48b816e8be7 0x19165a58b010bde))) (q (q (w 0xf7a325c26d0811 0x192c30486458c8a 0x16ac3518141070e 0x7b419b85790be6) (w 0xfe420883cf06fe 0xac415983830946 0x1dfc06b81890306 0x174c3c586950dca)) (q (w 0x1cdc06980d91242 0xe402988910ed2 0xb7c43b46098c52 0x19465a58b010b66) (w 0x21c4329c5c917d9 0xf7a32bc62914ee 0x194c43a46518ca2 0xccc32b865111b6))))) (q (q (q (q (w 0x2abc0d48163070e 0xabc53a81d10396 0x1a5437282950532 0x194631480390c72) (w 0x194e18082fb1735 0x194432bc2b5070a 0x1a5406980d9079e 0xe42e9878b0d6e)) (q (w 0x137c54f878c8ca3 0x1d14304865115aa 0x36449085d30f02 0x14c448876301a6) (w 0x182631484770072 0x1824328c3ff18a9 0x14c448873701ae 0x144c3ef46098072))) (q (q (w 0xb7e2e482de8a27 0x1b363ea832310c9 0x172430d8b770d25 0x1bae2f685fb0d9a) (w 0x1b34493824f05a9 0x1bac2fd81f703f6 0x3ea375c5490bda 0x108c45846f1922e)) (q (w 0x28d627985928e1f 0xd844094a9f8386 0x15242e48693124e 0xd8440989689553) (w 0x1bae3758acf8a92 0x17ec2fb86cd044e 0x1614378870f0bda 0x35c06783cf0c56)))) (q (q (q (w 0x2c7601c88910f4e 0x976133825d0d31 0xad25b9c41f0ab1 0x99412d4b7598d6) (w 0x1f843b9888084b7 0x1524412886f119a 0x14c3048b1c84cb 0x1a8c0a083868c13)) (q (w 0x17cc32285ab0c96 0xfbc45845f3866e 0x15e42f988bd14f2 0xfe4208837f03da) (w 0xac415983cf1022 0x1a54372877f0306 0x34c49083c90f16 0x14c448876901b2))) (q (q (w 0x182423c83b10072 0x18a42e987811226 0x29d434b837e87df 0xe431c8299055e) (w 0x106c20e86570be7 0x1b941f783cf1022 0x24843c586b70d2a 0xe406980d900a6)) (q (w 0x1e04489860908f2 0x286445a43ef8ba6 0xfbe31483ef119a 0xe1c609814d092d) (w 0x744557816307a6 0x16b414c82af14ea 0x24843c586950dca 0x2af401c80530c72)))))) (q (q (q (q (q (w 0x125e3c087450312 0xee424b8c470569 0x18a41f78189076a 0x1d8c3a2878b0d6e) (w 0x36406980531122 0x120c30484790072 0x1e04489877f11c6 0x15bc2c943ef8ba6)) (q (w 0x1b3224bc25d0d32 0x17b42fd8a571552 0x17ec37586cc8c8b 0x133c27585670bda) (w 0x2a7c322856b09ee 0x18ac2c285130e1e 0x1bc420884130836 0x33c0c083cf1022))) (q (q (w 0x34c3c387711302 0x14c44887a701b2 0x182423c83b10072 0x244c3bf88e30906) (w 0x35c1f785d30f02 0x192e0b68a8a8a27 0x2abc14c866716e9 0x15ac2c9827104ba)) (q (w 0x18ac2c2870f0c8a 0x1bc420884130836 0x33c28983cf1022 0x1dc43c586b70d2a) (w 0x22443d386330f0e 0xe406980d900a6 0x238c241860908f2 0x174c3c089130efe)))) (q (q (q (w 0x144e06b83ef04ca 0x96c1168aaf0399 0x8b601c86330d32 0x2244304c7a70c55) (w 0x120c1f7803900a6 0x3f404d877f11c6 0xb9c57643ef8ba6 0x1e2c34a8a108c8b)) (q (w 0x26c06785d30312 0x195c2c58b8a8caf 0x1d14289818907de 0x26c07e85d30f02) (w 0x3f42e78c2487df 0xe1c0a681328a27 0x266c182820d029b 0x29322c5c161032a))) (q (q (w 0x53c1c3830505fa 0x7440e58aaf015e 0x4ca2e7c1610072 0x173c1c28a750206) (w 0xf3c4088413083a 0x5843418c1b0b16 0x2cfc4908639001e 0xe428984790062)) (q (w 0x30c314837d07de 0x19c434a86e50136 0x1e04489878b0cb6 0x1dfc471848300a6) (w 0xe45ea458b8ba6 0x238c24180530186 0x1a622e7c5d30efe 0x73a19bc3370682))))) (q (q (q (q (w 0x54c0468237155e 0xe1c17e81210d32 0xe4319833702c2 0x9b40818af68683) (w 0xee41a0838514ea 0x306c2e78479137a 0x18e400781610c9e 0x61459f89210c66)) (q (w 0x30c1f78039005e 0x19cc34a86e50136 0x1e04489878b0ce2 0x1dfc471848300a6) (w 0x13722e7c58b0ba6 0x26c23b865789a2 0x162c2e987810e8a 0x1f40a646eb8b9e))) (q (q (w 0x7441a08aaf060a 0x30440b080c30072 0xee459f89210c7a 0x1bac23c89bd0062) (w 0x14c2c585cf157a 0x1d1447189810906 0x1a5433986711226 0x1e043bf80c30dca)) (q (w 0xe431485d30f16 0x1f61f7809b01fa 0x48c63a843b02a5 0x18f430441238252) (w 0xba42c9414d8072 0x20441fe84130dfe 0x48c23c814d079e 0x79c107829f06a2)))) (q (q (q (w 0x306c0ca899b03d6 0x18e400786d50d06 0x2cfc490863d0c66 0x19cc0618039005e) (w 0x1dc43c089130f16 0x238c24180530f0e 0x5ca091c5d30efe 0x1d94428414d893a)) (q (w 0x162e18d85a485d3 0x120c06782e91892 0x16962e9877f11c6 0x21922e7ca350395) (w 0x6a42c58851184e 0x173c1388aaf1882 0x1e1c3b8862b0e1e 0x1e9c06786f10246))) (q (q (w 0x104c31c86830c7a 0xf3c01888110836 0x1e0448985a508f2 0xe43c5869500a6) (w 0x174c3bf88e30906 0x162c38741238186 0xe459f8c750796 0x120c02980c3019e)) (q (w 0x2bec174877f11c6 0x174c3c0874508ee 0x6a40a6458b8246 0x354013802f039a) (w 0x1e2c34a858b029b 0xc6c538458b8ba6 0xb0a2d2c09b019e 0x204c2e7c2a114ba)))))))) (q (q (q (q (q (q (q (w 0x1bc42d2885110ca 0x1e04489858b137a 0x1f41f781230ba6 0x152407e809b019e) (w 0x48c2c589bd0e1e 0x3f42e987811226 0x1f41f7809b019e 0x15e45f286a280fb)) (q (w 0x96453a81238282 0xe241c583f90386 0xacc1c183370946 0x18cc4c081830562) (w 0x1da406180d90c72 0xe444887370ca2 0x2ffa1c1c0d700a6 0xabc3bd43ef87f2))) (q (q (w 0x2abc27881630eee 0x162e01c81d10396 0xcdc17d82990d45 0x124c2c5826314ea) (w 0xe431c86330922 0xbec53a8b9a8b4b 0x107c2f982b50602 0x18e42d284a30842)) (q (w 0x2f4a2d2c0390ca2 0x60c1598383066e 0x1e0432883cf0b4a 0x1adc34a86e50efe) (w 0x248406b85cd0f16 0x36444887370c66 0xe0e01c80c300a6 0x7b40e1826f0245)))) (q (q (q (w 0xcdc1bf83890716 0x26040c182b10566 0x48e01c80c30c66 0xdfe18082fb13dd) (w 0x107409185f3056a 0x20441fc83ff0836 0x30c06c8921079e 0x14c01c88910ed2)) (q (w 0xa6453a858a8247 0x2af41bf82b50b5a 0x11e40918189137a 0x1a54372877f0706) (w 0x1d14489878b0d6e 0x18e449085cd0f02 0xe4061805301b2 0x8d411b81528247))) (q (q (w 0x8c41178152846f 0x19cc34a82370396 0x8dc1a88a8a846f 0x51412042378ce6) (w 0x73c557808d00ca 0x18c4324865b0d2a 0x5b40a9437f8072 0x8be12d8231045e)) (q (w 0x19e4339869906fe 0xe4319864f0102 0x116405582748463 0xdfc22d858e86ff) (w 0x51403281c906ff 0x8c40f681070d46 0x124c3bb84f109de 0x128c2ac80810922))))) (q (q (q (q (w 0x1a9c327865b0d2a 0xfbc31886490c66 0x2ba083c03900a6 0x2abc0468241028a) (w 0x196c34a8039039e 0x4243bb84ef045e 0x19cc37f8a4d0d32 0x14c31986790cda)) (q (w 0x25140e7408d8072 0x13c40a58141045f 0x14c01c87770d46 0x5b40a180ac8463) (w 0x54c059808e8287 0xbbc27b81c50286 0x19544c082310b56 0xe402986330cf2))) (q (q (w 0x13c40e7408f83da 0xbac0578777155e 0x15e40478145029e 0x7b401c80530b2e) (w 0x15e4138864a811f 0x1ddc27b82ef05d6 0x1a8a0a1c1ed1302 0x1a8a0a0c1450282)) (q (w 0x504055814f0296 0x16ac277858f04ea 0x23c0e181c90286 0x1054046c08d03da) (w 0x41c1fe8421083e 0x1a540c182b10566 0x1d8c389865b0ce6 0x1a9c33c86550ed2)))) (q (q (q (w 0x14c39b83ef0c66 0x72a047c0c30072 0x41e01c8a4d045a 0x5062ca85550d2d) (w 0x502052c0a9014a 0x2940a9809f0146 0x7440e58aaf09e6 0x5b411b409f8072)) (q (w 0xd4404f80a384b6 0xa64157810703ce 0x195436a86730d2a 0xe413286330cf2) (w 0x96c1708152813f 0x2abc0e580a70142 0xad43bb866709e2 0x128c2488493013e))) (q (q (w 0x18cc35b86730d2a 0x27e01c83ef04ca 0x42408380a30429 0x1b5434a8299055e) (w 0x18cc33c866d0caa 0x72a051c2650072 0x1bfc103877709e2 0x2840a940a58612)) (q (w 0x13c455781cb014e 0xb8417287770cce 0xad405280a785ce 0xff4210841f0146) (w 0x1a541f7808f013e 0x1cdc49086b70ce6 0x30c31986cb0ec6 0x3204132803900a6)))))) (q (q (q (q (q (w 0x1dc43c589710f02 0xe406c88910f0e 0x238c241812300a6 0x23e06b85cd0efe) (w 0x60c15882b30119 0x1da432d86730d2a 0x18cc35386790caa 0x236061803900a6)) (q (w 0xe431986cb0149 0x23405182b5014e 0xff4209841b083a 0x11e41e7881107f2) (w 0x1adc3398695011e 0x1dc43c089130f16 0x36449088910f0e 0x99401c80c300a6))) (q (q (w 0x1dfc47184830246 0x2842046c0d70b9a 0x62422081070412 0x48c13283cf019e) (w 0x1e2c34a80d701b2 0x120c02980fd011a 0x26c061877f11c6 0xad2047c07d0b9a)) (q (w 0x62404782990c8a 0x1adc04d80fd011a 0x1f42e6877f0f16 0x29d417e838a811b) (w 0x18e43198341066e 0x1dea047c1610072 0x306c0478263060a 0x2fe4490800f02c2)))) (q (q (q (w 0x1a5437280c30072 0x120c029878b0ce6 0x23e2e6877f11c6 0x313c42b8bef0f61) (w 0xc4577847904da 0x33c07e83cf011e 0x244c3c586950136 0x1dfc47184830f02)) (q (w 0x23e046807d0b9a 0x9d204fc039045d 0x2fe2051c0ab0b1e 0x238c241805318f6) (w 0xe406185cd0efe 0x2bc0a58132814b 0x13c40e78aaf02be 0x104c14f86ff0eee))) (q (q (w 0x7ac105820d07fa 0x18f449081951022 0x14c01c86390d06 0x8fc0af8152814f) (w 0x73c5218aaf047a 0x18cc34c8105149a 0x17a43bb40a98072 0x102c60580a9020b)) (q (w 0x61426b83b907a6 0x18f44908981014e 0x14c0078c1b0c72 0x1a62053ca110072) (w 0x102c5628c0b020a 0x18e4319863d1302 0xf4c054c00f1836 0x8144cd84d70772))))) (q (q (q (q (w 0x42601c86390d06 0x2abc37f86670eed 0x18cc31e829f04b6 0xe40078c1b0c72) (w 0x3104279858e8247 0x18cc3538aaf04ea 0x50601c86390d06 0x54c3bb80a10ccd)) (q (w 0x4cc17082e305ce 0x7b4081814102be 0x106c20e812303d6 0xe440883fd0826) (w 0x260412e8c108143 0x18cc31e85cd0efe 0x2a2081c3b90072 0x40c0f583d309a2))) (q (q (w 0x29c08480a10772 0x306c1e780a508f2 0xe45fc8921001e 0x19cc34a80c3019e) (w 0x244c3c5865b0ce2 0x14c3c387710f02 0x17343bf88e30906 0x1a5404d80fd029a)) (q (w 0x23403e85cd0f16 0x6ac34c407d811e 0xc0417d808d8396 0x23e14b82b5070a) (w 0x11f423f84191021 0x2860d783c48137 0x2961fc83ef1805 0x60c1e780a10135)))) (q (q (q (w 0x1a54361808f0312 0x1e04489878b0d6e 0x174c3bf829718fa 0xb9c37f408f8c66) (w 0x62404d40a78922 0x12ec48c40a99266 0x3e2081c0f90992 0x11440814109922e)) (q (w 0x164a091c4970207 0xbac3bb84ef0206 0x170c02d81090246 0x2d340c1829718fa) (w 0x40c12b839c8207 0x2d34199891d16e6 0x1dc434a86c30c56 0x1d8c319877f0f0e))) (q (q (w 0x33c047863d0f4e 0x1e0448983cf0152 0xe42e9878b0d6e 0x233a081c1830312) (w 0xe7448e4109896a 0x7b4048809f04ae 0x1e9c63e862b092e 0x19e40b486550c7a)) (q (w 0x2d3419980390c66 0x104c20d841d035e 0x40c23c881107f2 0x1b0c07781890306) (w 0x1e1c3b8865b0d2a 0x35c047877f052e 0x1e0448983cf0152 0x3c42e9878b0d6e))))))) (q (q (q (q (q (q (w 0x72a054c03901d6 0x18ac0d7882b04ba 0x31f431e87a70c66 0x2a415a8039052e) (w 0x3c40758039011e 0x1e2c35b86950d86 0x23e2e9877f052e 0x2a606c81871265)) (q (w 0x2a43e683cf0135 0xbec53a808c8207 0x23614b82b50602 0x292091cbc308f1) (w 0x192052c63d0e6e 0x105404f40658102 0x8f403281338842 0x193c31e87131256))) (q (q (w 0xe431886490c66 0x1ddc27780648283 0x1404882eb0266 0x18f43898c7d0282) (w 0x192431986550c9e 0x19601c81af0c62 0x28a040c08106fd 0x13bc0408421082a)) (q (w 0x1404882eb0eee 0x2dcc03282330392 0x1d8c3898c7d1302 0x1a9c32a864f0c7a) (w 0x18cc33c8169035e 0x8ec04840658072 0x1ddc277858e8103 0x1405582eb04ea)))) (q (q (q (w 0x107404f82330392 0x11e440884130836 0x60c050816900ca 0x19e414b8c7d1302) (w 0x2d3404081af0d4e 0x18cc32a80d7014a 0x20ac11640658072 0x1940e582b5040e)) (q (w 0x2b7c14b8c7d035e 0xf3c14b89811226 0xe4054808f0206 0x1b0c07880ef01d6) (w 0x1e2c32d86b70d2a 0x1dc43bf87811226 0x1ff2032c5d30f0e 0x31d2040c8011602))) (q (q (w 0x23e1da89bd15f6 0x1e2c34a89e11875 0x3c407580cf0ba6 0x120c03282210072) (w 0x3f42e9877f11c6 0x4841c3409180fa 0x5942d682cd0d8a 0xa74082409f8142)) (q (w 0x27c315856f0d32 0x2abc0c28c750816 0x170c4f5854315ca 0x26040d7828709a2) (w 0xe431e87a70c66 0x1d14641809118be 0x1a5407580f10d86 0x8845fc878b0dca))))) (q (q (q (q (w 0x1dfc471848300ca 0x174c3c0891301fa 0x2eac110409f80fa 0x1dfc471848300ca) (w 0x16c03e85d301fa 0x1da42bc82868147 0x96462f80a58c7a 0x1dfc47189810c52)) (q (w 0x3c404f80910ba6 0x3f403e80eb0072 0xb4c17587768157 0x40e14e81c309ae) (w 0x2ac3158589050d 0x174c3bf8981013e 0x3c431e87a701fa 0x24403e80eb0072))) (q (q (w 0x29656280a4813f 0x23a055cae310b5 0x28c2e1408f8796 0x1f42e9878b0d2a) (w 0x1a6408184408147 0x2b1413385430b0e 0x18cc4c080a5050e 0x2443c586c307a6)) (q (w 0x1dfc471848301fa 0x1f407580f10ba6 0xba2052c0a30072 0x4b4094833518ce) (w 0x95c052847915f6 0x1e2c37280ef0146 0x244047809f0c72 0x3f4032822117f2)))) (q (q (q (w 0x1d143bf88e30906 0x3c42e987811226 0x24601c807d01d6 0x2bbc1be826f0a25) (w 0xc423c878b0d2a 0x120c03282210122 0x244c07e877f11c6 0x27e03e85d30f02)) (q (w 0x318443183fb0fdd 0x95c077809f05d2 0x11e43c5869515de 0x19411080910062) (w 0x3f43bf88e30906 0x1f42e987811226 0x1e2437d83ed08a2 0x88404880270062))) (q (q (w 0x3f4471848300ca 0x27e03e85d30efe 0x218c3f78c1910b9 0x9b413787a90f62) (w 0x28c04282e88147 0x354077809f010b 0x1e2c34a8aef04ae 0x884048803108f2)) (q (w 0x1dfc471848300ca 0x174c3c0891301fa 0x9b4186409f80fa 0x1b4438186a308ba) (w 0x14643b187610926 0x16341048557150a 0x28e23c83cb07da 0x16ac05182570109)))))) (q (q (q (q (q (w 0x27c5e28ab315aa 0x11e40d582d1059e 0xbc57780d5039a 0x88404880270062) (w 0x238c37d848300ca 0x3bc34a89130e8a 0x1e2c3c0877f0f12 0x3f401c807d0ba6)) (q (w 0x19655b887e805f 0x1fa443b8a0b11a9 0x128a03ec549106a 0x18f43998187189a) (w 0x3a4076840b0d56 0x21645a89b3095a 0x159c2e4896914b1 0x2d2c2fb882910e2))) (q (q (w 0x214048c5490bda 0x11445f44085894a 0x26e426487c71162 0x214469809f9726) (w 0x21625280390902 0x212051c29914e9 0x1e2437d878b0d6e 0x11fc23e8419171a)) (q (w 0x2162e987811226 0x24443688230ff5 0xb7c02b81be814b 0x186c30e85bf0afa) (w 0x2ea454040578b92 0x3f62ad893905f2 0x17f415c85bb1771 0x2a2407982f90536)))) (q (q (q (w 0xef2081c3b10072 0x40c000804d07d6 0x2352081c4190902 0x21446d88bf01fa) (w 0x1e2c35b847f0762 0x2162e987811226 0x15f42cd89ab0bfd 0x1f7c2e489990992)) (q (w 0x1524410886d1172 0xecc1e8869a820b 0x41604881048243 0x21aa099c0d7094a) (w 0x22420a0c7f91046 0xecc0a1c40b01da 0x52e2438906828b 0x53625684a90289))) (q (q (w 0x15e1b9805702b9 0x13243e384511461 0x15c400814d1726 0x2324252814b1162) (w 0x53e43a88d300af 0x1e2437d80390266 0x21601780850ba6 0x118c099c5ef119d)) (q (w 0x156c4e384c90bee 0x236c45f815391aa 0x21601784a5010a 0xc0c3b0870507dd) (w 0xaf456a8557155a 0x11f43bc8b8d18fe 0x52c0a0415f8312 0x12b425481428283))))) (q (q (q (q (w 0xed41dc81410287 0x5c20b6c4a50072 0x208c3fe41718e8a 0xee40b6814310e2) (w 0x2af4252803902e2 0x174c3c087450312 0x65602681cc82db 0x1bec0a7c16d029d)) (q (w 0x244c3a2815f0f12 0x174c3c586b70f02 0x226a0b6c039005e 0x5c626981711372) (w 0x23520cac0510329 0x2140b688db02e2 0xe22042c5d30f02 0x128c1818a370146))) (q (q (w 0x1ab43558bd90e66 0x230407e88c88147 0xec420c80a3116a 0x5b623e847f18fe) (w 0xfac1598bdf08b9 0x1c34090805d032a 0x1ab435489a11122 0x5c606980d90816)) (q (w 0xe241c5826d02cd 0x6fe0c182b317b2 0x17bc23180170349 0x2a045a584c90652) (w 0x22a43ee855b1272 0xecc0e1c5490296 0x2fb20f3c3b10822 0xccc3df85b304da)))) (q (q (q (w 0xac41578b931696 0x31f445a886f0c1e 0x7b647a85470a86 0xab401c81e702e1) (w 0x17bc3e041e781ae 0x13243de84631696 0x2e841e142079726 0x2d2c2f7814b0992)) (q (w 0x81c51881c307be 0x1bec156802f094a 0x10542a485d30f12 0x79c23c8bf10822) (w 0x1dfc34a84a503da 0x5b406b87890df6 0xbc25384ab0c4a 0x1adc3c08913010a))) (q (q (w 0xe42e9878b0dca 0x22b42438b3883cf 0x10441d988c303db 0xa4a104c8c102e2) (w 0x2e40ae821b06de 0x1f0c2328097017a 0x7b41f68a3100b6 0x2fc420884151186)) (q (w 0x4dc088820908f2 0x20a443887e30ffa 0x1a5425281e71182 0x12bc1be87890df6) (w 0x18940b680d7019e 0x21401784a70956 0x1b9435b87811226 0x152401c85d30f16))))))))) (q (q (q (q (q (q (q (w 0x5c41d9870e83cf 0xf8a0b8c8c9019e 0x52c45841ed879e 0x11e45f8841503da) (w 0x79c46488d302e2 0x129401c816d01ae 0x1e2c35b86950dca 0x1e2437d87811226)) (q (w 0xbc25584a70ba6 0x30720b6c0850c4a 0x18f40b8c40b15aa 0x2af40ca80d901a6) (w 0x12ac0b6818902be 0xbc01c8085094e 0x244c3c586b70d2a 0x2162e987810e8a))) (q (q (w 0x27a0afc0fd00c9 0xec40af814b172a 0x22e404888d482db 0x11fc0b681e791a6) (w 0x15c43a416d894a 0x21c43b987e280af 0x152446a8829110a 0x1f603e888a8413)) (q (w 0xe4104810500ad 0x5b406b807d094a 0x21c45a987fc80af 0x15240af8829110a) (w 0x5b6553815c82bf 0x13241af847108c6 0x222443a88d31002 0x57e23f83b102be)))) (q (q (q (w 0x118c2f78a171105 0x1942648b4b08d2 0x221210ac0d70413 0x85606b8215142e) (w 0xd7c505817b05a9 0x21d446988010fce 0x57c06b82151112 0x15242528057095e)) (q (w 0x3144319875c80af 0xae456a83bb0536 0x57e0c4847d08fe 0x57c06b814f00f9) (w 0x21402b8189032a 0xbc34a87890df6 0x1adc3c089130e8a 0x1f601c85d30f16))) (q (q (w 0x1f425384ab02e1 0x2af40ca815f1122 0xe404280570312 0x1e2c35b8695005e) (w 0x1bec3c087451226 0xe2202bc5d30f12 0xc0c42a84b10292 0x1aa439c8bf10146)) (q (w 0x11fc5c68c7f0832 0x9bc5fa870b08fa 0x106c2cb407d8c52 0x28e4d080858826) (w 0x12a406c8bf5029a 0x2fc420f8bd68293 0x12a40a48479029f 0x1f220a4c0d717ea))))) (q (q (q (q (w 0x17b40e88a3b00c2 0x17dc0c0821f034a 0x165c2a78a810bfe 0x132424384510d9e) (w 0x12341378549098e 0xec44d982ad094a 0x1ce404286a882bf 0x2fd401c815f0962)) (q (w 0x123c0a7415f84de 0x95430e414f97ea 0x20041b9815d0b0a 0x11e40af88db10ea) (w 0x129401c8149029e 0xe220afc0d704de 0x182c20d85250602 0x9bc5fa800d0b2e))) (q (q (w 0x22440df819482e3 0x104c20586ad0cfa 0x57c23c84a702e2 0x1f406b8149029e) (w 0x9bc314870b17ea 0x1a54372802f0072 0x1e04489878b0d6e 0x15c2e987870ee2)) (q (w 0x5261b08a5880fb 0x3b431e415f8b92 0xaf415b81870536 0x20d45c241718816) (w 0x6fe2a488fd1116 0x222443a83610731 0x19ac11581bf11b6 0x5c417c82ff060e)))) (q (q (q (w 0x106401c84ad17e2 0xa6452684f682e3 0x61c0c185af0536 0xbe42b582bd056e) (w 0x5b20dfc8fd0c3a 0x200c073843112e6 0x2a440df883510ee 0x152425280391846)) (q (w 0x280c2df8c6e82db 0x222443a88010b92 0x26040b8816d11b6 0xe4c437416d8832) (w 0x209446688811192 0x2e340b641718a92 0x5b60b8847d08fe 0x17240dfc6cd11f9))) (q (q (w 0x7c43f4421594b2 0x7c66118a91042a 0x172452c8a57159d 0x131a0dfc1bf0bda) (w 0x10440df8215922e 0x12b4254814d1342 0x35c252803903e2 0x5ec16b422181b2)) (q (w 0xd842e4877302fa 0x236c44488750fce 0x28c43e4422d8a92 0x21dc263891712e6) (w 0x10540df888b106a 0x12a423c8bf10822 0x8b40f88221095a 0xe40b8816d01ae)))))) (q (q (q (q (q (w 0x5b62a48585094a 0xba0dfc05b039d 0x1e2c35b877f02da 0x1e2437d87811226) (w 0x5b603e80570ba6 0x7bc2a186d315ad 0x2fc4397854703e6 0x1741f541ef8946)) (q (w 0x11442b68a2a83e3 0x129c25280390992 0x2e5c2c742218956 0x882117c5410a86) (w 0x244c23e847f0832 0x174c3c387710f02 0x15c0b68623005e 0x129c45b89a08443))) (q (q (w 0x8c606980d90956 0x220c43e89151671 0x129411884110766 0x1a41d542339102) (w 0x25c595844f0176 0x163c3da856b08ca 0x105412b82711106 0x7bc0a78411083e)) (q (w 0x444086823308f2 0x22043f987d7026e 0x23d425280391026 0x33c25584a7095e) (w 0x1f2a04bc54901ae 0x2ee4c6839d06be 0x21ac119c487098d 0x106c2cb82570176)))) (q (q (q (w 0x129411883b30826 0x2c5a118c0d7095e 0x1194088810d0106 0x1ecc2648139027a) (w 0x2ec3f886cd0faa 0x53c208825704e2 0x8bc118847903de 0x88406780d7012e)) (q (w 0x1e0448984a50072 0x1e1c3b8877f11ea 0x129c257807d0ba6 0x5b4311802f0956) (w 0xb5202bc54900ae 0x276c04bc35f1812 0x180402b888910ea 0xbc252807d02da))) (q (q (w 0x1f614d863c80af 0x1de415c83bb0702 0x2ee0c4847d08fe 0xeec14d84ad1241) (w 0xe423f82b90176 0xa6408340bb8312 0xee40a18920820f 0x2ec06980d9157a)) (q (w 0x1adc3c089130e8a 0x1a540c481950072 0x128a0a1c5d30f16 0x50c23c8ad5091e) (w 0x2ec06b88910e6e 0xe402b8189032a 0x1e2c35b8695005e 0x174c3c087451226))))) (q (q (q (q (w 0x1cbc075862c80af 0x13ea05dc4190946 0xf3c20581ab087a 0x3ac04d863d000a) (w 0x31f4054898105fe 0xadc5c680f10efe 0x11f423f8419052e 0x24cc0c187811226)) (q (w 0x2ec2e9878b0d6e 0x244c23e847f171a 0x1e2c35b80a90f02 0x282002c5d301e2) (w 0x1a54361808d0306 0x18cc31c877f18fa 0xa5c078800501a6 0x1e2c35b80a90072))) (q (q (w 0x8f42bc408d8ba6 0xf3c0d78b4d09f6 0x260420183fd180a 0x2863b4829718fa) (w 0x6bc05dc98109f5 0x1cfc2588437087a 0x187427488be8287 0xd4c41582b50302)) (q (w 0x13ec199856b0ade 0x133c0d78b4d0a7e 0x1ddc2c283db079e 0xff424a80a1180a) (w 0x260425281430806 0x34c00786d71122 0xa5c63e80ef0762 0x2d3430584fa8143)))) (q (q (q (w 0x284108816d835e 0x35c4c080ef02d2 0xe4069862d0cea 0x224407781428143) (w 0x50c240816c8287 0x2340508479091e 0x196c34a86c30b96 0x1dfc4c087811226)) (q (w 0x1adc054802f000a 0x15c2e980f10f16 0x260463240058072 0x1a543bf8057000a) (w 0x2482002c5d30f16 0x34c06c8039029a 0x52c43e405798fa 0x17241b0861a811b))) (q (q (w 0x19a425680f28143 0xe4448800f0816 0xfa2007c0d301b2 0xe2a054c3d100ba) (w 0x19ec36b816706aa 0x13ea0a1c69d03ea 0x32431e4169835e 0x6ae0b080f28193)) (q (w 0x127443289871115 0x4c40d583a703df 0x1ccc35486650946 0x7340d480390d56) (w 0xb414f82ed05c6 0x32400180330056 0xa5401c86ad0816 0x2e343c586710d2a))))))) (q (q (q (q (q (q (w 0x244c23e847f0832 0x16bc56585d30f02 0x1a0c61640c99302 0x10dc21a81f08357) (w 0x6ac37786ad077a 0x3240048001032a 0x11f423f8b8d0832 0x1e2434a89130df6)) (q (w 0xe42e9878b0f02 0x17da004c005005e 0x24e42ad83251482 0x8ba0d5c8250193) (w 0x230438581710c46 0x12943c387710356 0x23320f8c8c910de 0x174a0fac8c10baa))) (q (q (w 0xbc42d88b503e2 0x2420641f1800a 0x27e4574400983e2 0x7440d6826314ea) (w 0xcc015802d039a 0x12c40b080e90c7a 0x1aa42058bf10e72 0x53a016c4190d5a)) (q (w 0x31b40528c1504de 0x7c6252803918a6 0x2d2c41a8a4110ed 0x18a40488211912a) (w 0x8440f34221982e 0x88400681e78122 0x12b462589431366 0xe40168435087a)))) (q (q (q (w 0x5e4320402d894a 0x17dc54081fd0be2 0x152442c88f70bfe 0x9b40b2877a8423) (w 0x29ac5c982f90f7a 0x5e452042219172 0x156c44a8b4b1502 0x17bc44b422f8762)) (q (w 0x24c23288c302ba 0x8c62a4882908d6 0x184059812f0ef5 0x8c452787c302ca) (w 0x26d439d84c908a2 0x2ce150822f0ffa 0x68c2348463162d 0x2d2c54085ef0992))) (q (q (w 0xec405988710ab6 0xec410882210a92 0x225a059c11f06fa 0x24c0ae81570936) (w 0x5945fb41578a92 0x2ca110c62504da 0x102c4d0863d0182 0x2ce01c841917e2)) (q (w 0x2ca001c00301e5 0xc32d8005094a 0x12bc31286a90cca 0xbc25585d30f16) (w 0x742059c4190072 0x16441f08525041e 0x746137856d001a 0x2f41b4836f13cd))))) (q (q (q (q (w 0x1a404980b902ba 0x11c44da872d0036 0x1f1c46988010542 0x2cc43088bd10ea) (w 0x268431e80c103a2 0x2fc433282210006 0x189435686a90816 0xe401684af0956)) (q (w 0x19c434a8005094a 0x243bf8c7d0f16 0xbc5c687870ee2 0x244c23e847f0832) (w 0xb62a485d30f02 0x1aa439c80ed0961 0xef437786828167 0x13402883eb1882))) (q (q (w 0x2e60008437086a 0x1a0c02e80511881 0x405c86ad1342 0x213c0a488508003) (w 0x24fc43240b990c6 0x16fc2dc80b90542 0x218415088748173 0x7340d481ef0172)) (q (w 0x3a431e80330056 0x2e625280390962 0xd7c57f85b305b1 0x23dc3f788510bee) (w 0x8bc4424149909e 0x28fc1cf41d190fe 0x15240e8831d0732 0x219418e893883a3)))) (q (q (q (w 0x5240e8886d10e2 0xb8403f81308293 0x16ac307834f03d6 0x13d40b581ad018e) (w 0xf841ee84571882 0x5242b68623185e 0x2604338863d1342 0x1a0c3c3877111ea)) (q (w 0x193433b86ad0db2 0x1ce405c84af0d4a 0x42058bf10d52 0x1dfc63e86fb0832) (w 0x11fc5c6847d0072 0x1e2c34a87811226 0x199400185d30f12 0x1aa439c80b9095e))) (q (q (w 0x1bec20c80010816 0x11f401c877f18fa 0x1e04489847f171a 0x174c3c4878b0d2a) (w 0x5741268c368007 0x2004444807f86be 0x2e4257800310ea 0x1294354840b0e72)) (q (w 0x11f420c8001005a 0x1e04489847f171a 0x2463e87890df6 0x174c3c586950efe) (w 0xe01c802f000a 0x30a427d81a90939 0x10f425584ad1286 0x40168003086e)))))) (q (q (q (q (q (w 0x11f423f8b8d0832 0x244c4c08c7d0df6 0x1e043bf87890d2a 0xbc01c85d30f16) (w 0x2ff2001c009000a 0x29640a780098666 0x30942e4826f0c52 0x1294431885b109e)) (q (w 0x3440768c74805b 0x30f2063cbf10173 0x6ac4604149820a 0x31c45a886f02d7) (w 0x129401c81490942 0x53a0d5c4ad091e 0x9bc31480c70942 0x123c25681ab0e16))) (q (q (w 0x1b943c38771005a 0x31e01c85d30f16 0x1dea0d5c1e71365 0x7c4094c12d0252) (w 0x6ac385826f0c52 0x129401c802d018e 0x1e1c3b8878b0dca 0x5e44d7402d8ba6)) (q (w 0x236c15089a313a6 0x31e2a4886110ea 0x164420982130a49 0x9bc314800d0712) (w 0x185c199856b184a 0x213c2f685c90c36 0x457341d190c6 0x21ba0f3c4a9095a)))) (q (q (q (w 0x7ae2a4882503ea 0x2460488c0f1171 0x23544598917120d 0x79c1d9809103df) (w 0xc401c814901a2 0x129406780c703d6 0xc406181e68123 0x1c2c1378629010a)) (q (w 0x12b425481d10122 0x1a5437284a50072 0x1dc43c486fb0f16 0x31c01684790f0e) (w 0x174c3c08913019e 0x24601c8920810b 0x6ac62541498062 0x165a0d5c0cf018e))) (q (q (w 0x7462fb854f172e 0x243e541eb8bda 0x17b42e48bfb0c36 0x34460381488013) (w 0x17b44a880090faa 0x262e9878b0dca 0x21dc4d18a9301ed 0x6ac13786290012)) (q (w 0xb423c80851896 0x244c3c58695094a 0x33c06385d30f02 0x213c0af88508013) (w 0x173c445402d90c6 0xb418d88651026 0x33c25280c70012 0x30c0a440098a92))))) (q (q (q (q (w 0x21601c83b30002 0x11440a4ca310f61 0x215c04284c91726 0x216c252885d0296) (w 0xe404280a28357 0x4a40a740a395de 0x28e13780a308f2 0x1a5401c885b0356)) (q (w 0x1bec3c089130f16 0x174c3c387710f12 0x189425584a7095e 0x2144d041298012) (w 0x6520d5c0310072 0x7d64d181f18302 0x7cc63e80c518b6 0x1f72062c0cf0072))) (q (q (w 0x10220f9c7e30296 0x34431c8221040e 0xb140c0819503e6 0x1a54067803912ca) (w 0x84e15085d30f16 0x84a117c5bb09c9 0x104404284a50062 0x12ac01880c50356)) (q (w 0x1e2437d84af094e 0x174c3c586950efe 0x2140a5886a818b 0x1294062886f10e2) (w 0x1e2437d878b0d2a 0x31625384af0ba6 0x7ca0d5c0d118e9 0x104420a82071462)))) (q (q (q (w 0x6540d58bf10fc6 0x33c4b282c50302 0x1e2c34a80390542 0x244c23c87890df6) (w 0x22d2103c5d30f02 0x5ae252820702d6 0x52c0d580a910d5 0x21b443881190faa)) (q (w 0x129401c816b10de 0x244c23c87890df6 0x129c06285d30f02 0x31609480090956) (w 0x1894062870b0145 0x244c3c586950072 0x1dc43c486fb0f02 0x129c25785d30f0e))) (w 0x3ea051c0090956 0x33c42d808514ca 0x18b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,29964084219869897922299794948073158763280775585799),(1,50779349004309603501285396),(2,756671264831479849),(3,1491011),(4,2555883222985378622110634606927893),(5,17114529951),(6,911162558709727164256689332265),(7,262472003637472702251283947526),(8,98966516703367),(11,1053962173398220933),(12,311992929939422357805041467422),(14,1053962173398220935),(16,1053962173398220947),(17,702641815212294172),(22,76472749255711228795732020),(23,756671264831815721),(26,140202431103130),(27,1769605),(28,67),(29,9408979023553701380196),(32,140201759989950),(35,71335183677961894102401192),(42,9076770962401871954055),(43,8376870396981046209215120262995974),(50,9335079383591436156982),(55,118759403692165),(62,15089733919010300411908),(63,623988882304087734021698011166),(64,1148543809664974878),(66,245465777929174203779479920213708622170041946189578261),(67,8412688185644134318228),(69,918830541721149572),(70,1085489568872464448),(71,484618584794857915629669166567912533803014),(72,243210873760432132),(75,999905232430629023),(77,841829452516177347846678298628),(79,99141215452902304906788905),(80,1148555358832697527),(81,42039289795781761154727796478054834197),(82,77078356052794603559370782),(83,1837537925454864445),(84,12101532526851450544135),(85,69276413722676),(89,311992929939422357805041467399),(92,32039965665502440005541909),(93,1860047126223437862),(98,29964084320593478530897580132973720584360502214677),(99,1134988478413979700),(100,9335137994713593192610),(115,76771438552926975259410462),(126,93096623248321160916934676),(128,8412688174648816631956),(129,134947645836279571489699980175395772440966451355086116109605388308),(130,77078356052794603559370780),(131,3300654586387531112788223635154066083208544260),(132,9371950405424745013374),(140,1139543212245295261),(141,139102718107836),(142,139100369084573),(144,32039854962522750940889106),(145,1010261834662661672072936759362),(146,1148557008569237611),(147,792320313167227023218662678549),(153,9372085538152712339582),(154,9408965514404019552462),(155,70730351531495095107010708),(157,65893393982525407459688588),(160,77078356138423467739889694),(161,29231460165830690841557085234641550628831948406800),(162,2150158270770895451292582709288981),(164,6653076051937057425175750910574633),(165,16175055049),(166,262472003010251885144837447701),(167,61147084234341886817455780249299451932),(169,9372085526059157536880),(170,1878068121399910453),(171,344403808978517141016717056294917327954055),(175,1148557008100139191),(180,13208364209914352427049),(182,7261870199318887070955812499660841),(183,1769679),(184,69276413722678),(185,864726316451528732),(186,1139543212446818480),(187,132506051084433),(198,11363649248705133256724),(199,11363649242107861958661),(200,10773132750418941878276),(201,10773348923201055662084),(202,1333122667058069511),(210,810742502202318980),(211,1026915284316102788),(213,32039965665502439871258630),(218,10846928735012546469894),(222,66527433555988),(223,10921089541962830520358),(225,42041723977119484424598674904806129692),(232,911200342696502413969435983920),(233,8707894634869595381927),(234,106115154436265),(235,1387199398966370354),(237,16712007863),(243,245465777929174203779479885550178485670301930342203396),(244,12101681162682389569604),(245,911200947270092685726280646704),(246,1477237857751474244),(247,1144036359599423560),(248,1333156206390616071),(249,999884886699999260),(250,89467262975046440018321415),(252,1612355193830686758),(254,864795044384989340),(255,1860056472676327497),(260,626470505849893027371916115996),(264,626456904327923993935335948340),(266,139652875927624),(272,8194407953219170559360770983043089),(273,2040054),(274,2596462900193605457090606491222064),(278,1134976379625324572),(279,1130533264413204676),(281,1818825),(298,16108085391),(301,14610298719827592028177),(318,8633945523490613641361),(324,8892384591956164354210),(327,1085481870748164238),(341,619044376919470616649068347538),(355,911160443089542838655633596457),(362,12752183462),(366,135252682399925),(376,1080994217999343788),(377,1720445434923434075),(389,262470491963666838497532100612),(397,139101174407316),(411,14610298723676822274079),(412,4650206290807966624812617752350180830123384880),(414,2039956),(420,14093889002891697938463),(428,8633945526239057166495),(429,9408893426020367302818),(433,1612349146718314566),(434,196820702371847),(443,631425893670432554441829171358),(444,76774980764688875326267534),(445,628947897528820497584986800276),(457,9408979016953410019490),(464,96718751587136349269319728),(468,8634058124478226407589),(470,14631461010),(471,124804368744580),(478,11953940561512800755716),(480,1031424932129874068),(481,112163609419908),(482,421967748591707827500592728362994609733636),(483,125358017388676),(486,9335174030108285902912),(491,13826064583),(492,22885113960),(498,1031427681311695017),(499,107603733124160381808033860),(503,191321265004572),(506,8892303531561723437192),(507,4686017966014822866973),(512,1646737),(514,124826313813701618007859250),(515,118760745894023),(517,15053020595190753755202),(519,1612358493171130438),(529,1646740),(531,8892375597402300121224),(532,130305551278212),(533,113260906021007),(543,1544795152307732550),(548,139654017376430),(570,1080994217999302828),(573,423388947205881876),(588,778321),(625,9335174023512826806453),(650,4501446939737518915604),(655,11806492703663698731025),(658,32946918338680239438708780),(676,235),(677,136901949841589),(678,16711983305),(684,1639370194458083372),(686,306277763567206420),(692,1139539361538678962),(699,38387490355314592152240172),(700,13503584177088541343790),(704,131957436039342),(705,139654017433774),(728,886454532365473789395949920292),(734,140201894068383),(751,125906229469331),(755,14093889002891697954875),(757,61149356030105994762009228171599577129),(762,1148555905367113890),(782,140203706269886),(783,138553767559237),(784,5172633493308538258687149508755618),(790,1751936540138848260),(791,3481897),(792,1769950938648330244),(793,1787965337157812228),(794,10957937992465178337321),(795,1751958533056086060),(796,1823994134176776196),(797,3318039),(798,1842008532686258180),(799,27985150020),(801,97021019899522999416127536),(809,3300654586387409448044185314602606844367224836),(811,1603338648727093284),(812,430166095800033789939768870539885099122716),(813,3547409),(814,2150165698410872832571265144373252),(815,3252501),(816,3350805),(817,3186967),(821,262470492037476332793191841836),(824,3547421),(829,3318049),(832,8633945523490613698722),(834,3350821),(836,3252519),(840,2109531549725444853037173026586632),(841,1148557009711120574),(842,3547433),(844,1783483730447679532),(845,2150158270166432550494117516427270),(846,1819512527466643500),(847,14497161385),(848,16912547912),(850,14352044320389790793794),(852,14499618272979467206722),(853,14794766178158820032578),(854,14942340130748496445506),(856,2531625),(859,3547445),(860,1026930678283411508),(862,3137847),(865,3547447),(867,229256362475570),(870,9334903781686459678748),(871,9334953290496572047390),(877,756685010740740136),(882,3547457),(883,100617462030469),(886,3285317),(891,3023177),(892,3481929),(893,3514697),(894,13490266260),(895,1837537925454839866),(896,14610298737421724516418),(898,3318109),(899,1646761),(900,1026900988382969956),(901,111225640025577310529265705),(903,16912646216),(904,900800198816596040),(907,2941269),(909,3514709),(911,2810153),(913,3449175),(915,3514711),(917,864771401797632064),(918,138548264091780),(922,1143994578694602878),(925,1080944183911415920),(926,819735405523927094),(928,77077655076564336978944157),(930,3416421),(931,3481957),(934,2941225),(936,316951037510582239310199111718),(937,3481959),(939,77077655076558840494653602),(941,810728206269186100),(943,3285357),(947,657604719426961424),(951,38690090848700107722194961),(952,3481969),(955,227057339220018),(956,881506399244266231986032812052),(957,38690090808144070703448096),(958,3456788386828252150479121295447848218536230916),(961,1646728),(962,124524082295756912652320816),(966,126034354072493372836585513),(967,51177427936563469212387987541813526534),(968,105565330604063),(969,1026920232789541012),(970,1117012568181407864),(971,626470506108579840553397854364),(972,314468810017930061361778638892),(973,1148546562806874247),(981,27985059917),(982,7748766888976145620096114215395422),(987,3837377681476385538089),(988,1139548160786202828),(1004,9334921796642577686697),(1005,77077654932443652016119970),(1018,71335183677961894706446504),(1019,711649014467035166),(1026,13134550210372683866153),(1028,109962438058089),(1030,3837377681476855341064),(1032,247610980104290664207699984388),(1034,1031427680908943508),(1035,9408978988365301334044),(1036,1139514621720789020),(1037,136905372393641),(1039,139102919237789),(1041,1148557008100057247),(1043,187473511129126),(1047,1612349146718289993),(1049,1612349146718314569),(1055,1144052859924390009),(1066,316949223900316223354356105245),(1075,14497161351),(1076,66527433359380),(1084,1026940575633997924),(1085,544992734080311325),(1089,981897982156210240),(1094,886453928013438110653714071558),(1095,109963242954804),(1096,1842008535035191302),(1097,1080962875139153972),(1098,139104395632813),(1100,1053962173599522951),(1101,1144039663100477509),(1103,1116972980930379896),(1105,1144014365272825887),(1107,36574175475913290428973073),(1121,1080983771162443888),(1123,9150454357554480742416),(1125,9187559540726332858536),(1127,1144034165945630846),(1134,316949223900316227203116556317),(1135,1080963974248079414),(1136,107901352276055761768742960),(1137,3383639),(1138,12654934849062871531528),(1139,3383607),(1140,28318010464902690997973752619012672195767316824068),(1141,131401304367238),(1142,14093884496544566616126),(1143,140203706269907),(1144,8043492071200085131404),(1145,17114833132),(1146,3383679),(1147,1067452075250319412),(1148,139104932995301),(1149,14563606600),(1150,17114833084),(1151,136903694819497),(1152,51681744683028),(1153,2629941),(1154,1121515062927687752),(1155,132506051084489),(1156,140204712665269),(1157,4259615216468468461198438954293855456258932764),(1158,140204712566957),(1159,2941271),(1160,140200014921887),(1161,3416405),(1162,119309897105472),(1163,139652540383304),(1164,119307615404062),(1165,140204713017532),(1167,38387564029692099004981277),(1168,2435213428603421245444),(1169,16712081609),(1170,135802303979668),(1171,77078356124919273377595554),(1172,977380083239551028),(1173,1396146124410445839),(1174,132504104698025),(1175,16175005897),(1176,119307481186332),(1177,1387138925356941332),(1178,9335137996364538290345),(1179,3023207),(1180,139104396026044),(1181,16711876791),(1182,100617059377311),(1184,140200685994143),(1185,1134976378954219550),(1187,1144052852475240513),(1188,104465886945415),(1189,869295344739147911),(1190,140200685854862),(1191,2040040),(1192,139104999612573),(1193,9335106446975810519202),(1194,92369580384296),(1195,196819359965222),(1196,3416373),(1197,139104395829436),(1198,2793781),(1199,306275014788022292),(1200,3984965149814424109076),(1201,3837377684774584614932),(1202,139100503318685),(1203,104465886994601),(1204,9408893424920318804130),(1205,14899937361),(1206,127554691555464),(1207,16980082797),(1210,106115154444463),(1211,103366241173637),(1212,576527279736979476),(1213,76473192193778621430956194),(1214,70376864907284),(1215,11342610577),(1216,3383655),(1217,12619050184275017670664),(1218,9335137999664684245168),(1219,140200014921894),(1220,17114800344),(1221,140202229760159),(1222,139101174366365),(1223,118760745894033),(1224,11437553318590417354790),(1225,118760745967749),(1226,25703465030),(1227,3449161),(1228,1148557009711120606),(1230,9335106447525834768546),(1231,576527279736995910),(1232,2150183033198643116711202311913476),(1233,100617461989524),(1234,6494042136800291520647),(1235,76473118411324069437014148),(1236,1396149973036736550),(1237,9335106447525364908189),(1238,2435217944298347732996),(1239,9408893420522138075298),(1240,33249297417062336535273510),(1243,76471937607979188051550262),(1244,1974473),(1245,1026930679088717888),(1246,186923755470921),(1247,1026930678417629238),(1248,103366375415972),(1249,1950092727203282982),(1250,125357747904517),(1251,16175055053),(1252,869298644079460514),(1253,15200626079025269907526),(1254,1148538315596882077),(1255,267426484283635815526437519368),(1256,89464680070542517336350758),(1257,99517749108884),(1258,3837251568591855321096),(1259,9335097462319832473764),(1260,14093889002891697963059),(1261,139654889455711),(1262,115759370103550851404333104),(1263,12101681162682389569606),(1264,1212425),(1265,8412562066711552172180),(1266,17114456265),(1268,136905708339401),(1270,14093889002893577035807),(1272,945894393560854487196217425982),(1273,27984953364),(1274,111225898279994892218916935),(1275,14093889002893577429086),(1277,8892384591956298449055),(1278,186923755315220),(1279,77077654945958849548664980),(1280,8633945525139679756445),(1282,12544812900801583775764),(1283,12544812889798481444884),(1284,118759403962501),(1285,8892384591955962904733),(1286,945894393560867997993488883774),(1287,14497194185),(1289,8633945524589118611601),(1290,1531362974144831556),(1293,1148524020133937318),(1294,1337629569448460326),(1295,1139548160853319868),(1296,131954818023495),(1297,1139516820744847508),(1298,104464276111455),(1299,124807187701924),(1300,124806717800596),(1301,500916914047738640329096488782097111679042),(1302,15906570445),(1303,8449626707038779580580),(1304,99135754491495030840434705),(1305,131953610440816),(1307,1387144422915194909),(1308,1108016912255041711),(1310,11342610567),(1312,9335183005420965167266),(1313,1612349146718314534),(1314,16980566204),(1315,139105000005805),(1316,63477898354492282171850119130596819009),(1317,945894395626970900890638942302),(1318,262463237744544753136515039236),(1319,1080943079768596521),(1320,122058073039007),(1321,12953510063),(1322,140200686051509),(1324,1148557009710989502),(1325,1477237857281671176),(1326,77078356106880135856562338),(1327,1135039057156775977),(1328,8633945517992719958175),(1329,1769567),(1331,9335106449725394895010),(1332,1135011022027219100),(1333,1139536062668251304),(1334,22952001609),(1335,106115154362527),(1337,4722911454162846089248),(1339,1144046255405473857),(1340,1135039056150732865),(1341,140200014946463),(1342,16912924830),(1343,132504104640685),(1344,1139540463466348708),(1345,631423777607526361175199858847),(1347,13577380161132121882672),(1348,762599174271048242202402865158),(1350,1769481),(1351,1769493),(1354,9335178529859555410082),(1355,1612358493171130441),(1356,115463853331053361089617967),(1357,99140108427516626990530568),(1358,111229919737759704493654096),(1360,76473819410093227157823650),(1361,111225861422538290866487376),(1362,14093889002893576904751),(1365,1747458235386396716),(1367,21763099804354644795244548),(1368,1026926830060634181),(1370,1396185707433091110),(1372,103366375415956),(1373,1319590975911280644),(1374,1603340298196131876),(1375,108210298305247859372908582),(1376,247607956756593339174915981316),(1377,196819561496583),(1379,1031423832416919700),(1380,10920940888539839766533),(1381,1612345847780728911),(1382,106115557138460),(1383,1148522920622260288),(1384,1139516820879220884),(1385,1139516820879220900),(1386,13134550210374026240036),(1388,16980082867),(1389,1139514071965794452),(1390,468429891482976276),(1392,14093884495993535733819),(1394,13135613061535890161741),(1395,262470492037476332790507159556),(1397,81921737293916),(1400,9335137994715271078064),(1401,8892393620597372231855),(1402,106115557138606),(1404,9335137996365947805872),(1405,1603340298196131908),(1406,14093889002892771704891),(1407,16980476083),(1408,140204713058533),(1409,24093073512),(1410,1148557009375109293),(1411,1107989974220161063),(1412,130303739011220),(1413,869298094457880751),(1414,51177306242105847302383458256748167174),(1415,9335183041156771053688),(1416,1612344197237891113),(1417,1139543212245352635),(1418,626473226634512921529914081442),(1420,1139510222534189204),(1421,12617949347),(1423,11400556238304780255240),(1424,15975452360722967052326),(1425,9408965512754818834591),(1426,140204444549336),(1427,23958618180),(1428,1396151622304153647),(1430,99517748903973),(1431,6973648475517619568776),(1432,9076667379610442653865),(1433,188025011822665),(1434,1531323391055077468),(1435,103366241173661),(1437,118761148981407),(1438,986375739904491654),(1440,210564664803378),(1441,7969898762884705452072),(1442,118760746164357),(1443,7121258456354290565160),(1444,2150158270770895451292580360273924),(1445,139105000104165),(1446,1396149973036736553),(1447,2039991),(1448,495230423574843420504071676036),(1450,9335137997463043367074),(1451,128453091209504457738747984),(1452,2089209),(1453,14496702599),(1454,14093889002892973293630),(1455,6678478041342865866792),(1456,113945981437170503245029414),(1457,8560320682280187363476),(1458,576527279736995913),(1459,631423777164660390964994629766),(1460,1139548160047677613),(1461,67102983902949884914958470),(1462,1612355193830891558),(1463,12545263207980246573124),(1464,229254953140297),(1465,1639370194458222636),(1468,227055929729062),(1469,11400664334043095466032),(1470,55530236444692),(1471,1148524019999637544),(1472,1085497268139270320),(1473,999903583163113607),(1475,67798375982450341819159346552366448702),(1476,911162558709727164256689332241),(1477,1603343596999450660),(1478,186923352809492),(1479,130881457452301340566282278),(1480,1148557008569901229),(1481,16175054993),(1482,16913072199),(1483,1818705),(1484,135802303979684),(1486,70729281737441757120184479),(1487,2039903),(1489,454914144798801961),(1490,1148550411030347951),(1491,1148539963522277535),(1493,1114133),(1494,1661888742619365449),(1495,4722938507100114632774),(1496,139104060186781),(1497,4722938507100114632777),(1498,1139543209829277853),(1499,140204712566941),(1501,118759873552517),(1502,487301963811341286000979146616945768546308),(1503,15827774829740914409480),(1504,9335137996365948010660),(1506,13134550210374361489413),(1507,206716307021865),(1508,1612355193830449159),(1509,107598235323386771133341701),(1510,14093889002892771729467),(1511,1032553218662287141958863921200),(1512,122060287844497),(1516,14905541226988472623148),(1517,106115154444447),(1518,61662153550823260205219972),(1520,2150158270166358740993775751208999),(1521,1612380483202383942),(1523,945894393597824541485775437862),(1525,1612345847780466735),(1527,13490094225),(1528,32039965719552235623956508),(1529,6896333734051585950770118976045076),(1530,111225898279992692591681584),(1533,140204712583327),(1536,224854557515780),(1547,8855018186257331568670),(1551,59485001557597738060211486389254012932),(1552,8228229753756299026496),(1553,9334917261699016212510),(1554,810717209676251188),(1557,1139536063003795624),(1559,4103510000078896115692321176743685211910930498),(1560,16913211463),(1561,1135012667871715449),(1563,1135013220109959198),(1564,113945944516666255821168681),(1567,869294795788369974),(1568,6004316231099598000573751083728900),(1569,109964048261184),(1570,7464520996142242140348623136358440),(1573,810717205783543838),(1577,9372085499664435429404),(1580,1603468391300767821),(1582,139101174407344),(1584,869294245697011742),(1585,5131939913223915736634934755246108),(1588,9408920441015759192094),(1589,1860040526267899954),(1592,68915450196062556742139932),(1593,1107991623487602860),(1594,262471398731795987425350795270),(1595,76169005104744785628373046),(1596,1135006623040782390),(1598,27716837426),(1599,11363487112520941248532),(1600,27716730953),(1601,66527433572425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2204042891501f5 0x31606780c50636 0xe7405a84450855 0x3dc26482d502ba) (w 0x213c3f7885106be 0x4a65968194816b 0x219444081f50355 0x11e405a831b02e6)) (q (w 0x129401c80a3018a 0x244c3c58695019e 0x174c3c486fb0f02 0x2425584a7095e) (w 0x22c40428a5a8147 0x3dc07d805b090e 0x12bc25380a31192 0x1e2434a86fb0012))) (q (q (w 0xbc06785d30f16 0x742001c003000a 0x30942f6826f0c52 0x4ac539400990c6) (w 0x217413783a1010b 0x1ab411087b11726 0x12ac19f862517e2 0x1dc437284a50012)) (q (w 0x10645c6885b0f0e 0x1e04489847d08fe 0x79a004c5d30f16 0x5a2051c6fb01d2) (w 0xd9c30e888f0ad6 0x316075863c816b 0x2d443184ab0816 0x215c1db80a30fde)))) (q (q (q (w 0x2442884c7090e 0x129401c885b0002 0x1dfc4c0878b0d2a 0x10645c687890df6) (w 0x1e04489847d08fe 0x10f40b440098ba6 0x1c2c09240a3886e 0x28c0738019116a)) (q (w 0x1dc43bf89811872 0x28c00c40b58f0e 0x732051c0390156 0x3ac31e80330056) (w 0x4092c40b035e 0x15a2095c4ab0072 0x4ac63e8881052a 0x1a5400480b50146))) (q (q (w 0x1bec3bf89810f16 0x11fc20c8b8d0f12 0x174c3c0891308fa 0x262a4803901de) (w 0x2bd2051ca790019 0xd9c4a68399048e 0x234c051888918c2 0x10dc21a843d013e)) (q (w 0x1bec25288db0032 0x23243c387710f12 0x12ac092409f9002 0x23244308001013e) (w 0x2e3420c80ef0012 0x1a5401c847d08fe 0x1bec3c089130f16 0x222a000c5d30f12))))) (q (q (q (q (w 0xe62004c8351446 0x223a04fc54913fe 0x2443140a387b6 0x2d62a4835a8013) (w 0xd62092c5490401 0x15244d5412b8a92 0x5ce2a48a0082d7 0x25a20e8c54913f5)) (q (w 0x152450941e78a92 0x8062a48a6083eb 0x2672103c54914cd 0x152454142138a92) (w 0x8de2a4837a8463 0x26ba11dc54914b9 0x152400b423d8a92 0x9062a4897a802f))) (q (q (w 0x9f2126c54912a5 0x152400e42598a92 0x862a48020803b 0x2c5212ec5490f35) (w 0x15244ff42658a92 0x9c62a4828884cf 0xe4a13ac54916a9 0x1524505427d8a92)) (q (w 0xa262a48756850f 0x2a52149c5490e81 0x1524493429f8a92 0xb362a48680855f) (w 0x4da169c5491131 0x15245ce41378a92 0xb7e2a483a885af 0x1f6a170c5490c41)))) (q (q (q (w 0x152455042e38a92 0x71c55a825a85cb 0x71e01c8633155e 0x248212dc29d18d5) (w 0x1ec2173c0390186 0x9244e442e99726 0x36a04fc09f073a 0xe420586610186)) (q (w 0x27c30e42eb8062 0x2784620426784ce 0x2b24078862d0cfe 0x174c3c5869501d6) (w 0x140678003035e 0x1d6a176c1c10072 0x400142ef802e 0xbb40e08005005e))) (q (q (w 0x1f2c53d87e88003 0x9bc2cb40038faa 0xc2650d873c85db 0x1c04186cbc90c65) (w 0x36c2688bc4866b 0xb8651c82e081b7 0x221206dc65f01b5 0x30c23e408d811a)) (q (w 0xd062e987811226 0x250c625831b1845 0xb601688608637 0xc6c25684a90669) (w 0x12ac19a431b8072 0xee41a0831b094e 0xe4002802f0776 0x1dfc4c080010382)))))) (q (q (q (q (q (w 0x1e04489847d019e 0x1e0448984790ba6 0x6bc5b643358ba6 0x9021a7c9810683) (w 0xd3c3bf42419636 0xbc19a8001178e 0x8ec53543358382 0x2224432888b069f)) (q (w 0x35418d43519026 0x128423f80cf01a2 0xb41a88c711562 0x1e043bf89131302) (w 0x134c19a84a50ba6 0x70401780050002 0xc6e11986b8805b 0x37c39543519562))) (q (q (w 0x24544338b4501f6 0xed41a888511376 0x1fc400435189a6 0x81a03fcc2b10ea) (w 0x294c1cc82d502f6 0x218442787ef06be 0x33c3c9407f80fe 0x174c3c0891308fe)) (q (w 0x1fc42888650542 0x1401684af06a2 0x134c0e0802f094a 0x6ac23f402d8002) (w 0x2b945e28c1e80ff 0xe42688b111792 0x26043c087451226 0xb40008bc70efe)))) (q (q (q (w 0x7040178335091e 0x3044c9872c805b 0xcd624380db0fce 0xcd40688bc90c79) (w 0x121c380840b00aa 0x12b425482a10b92 0x250c43a88db1162 0xe4002802f10c2)) (q (w 0x26f43bf89810e8a 0xee41dd847d019e 0x174c3c0891308f2 0x205a02ac0010382) (w 0xe629800312ca 0x17dc236846708e9 0xcd62f6890d0986 0x21dc1a8c2a1010d))) (q (q (w 0x5c010873c86a7 0xb140bc823a86ab 0xd4a1acc2a10586 0xd4e3678487066a) (w 0x260440b80d10619 0x1c041dd847d0efe 0x244c23c83b9095a 0x12a400085d30f02)) (q (w 0xc360e08039005e 0x274c16281790511 0xbc252830d0542 0x1e04489847d019e) (w 0x18ca186c1c10ba6 0xa8406882c503e2 0x1c04186887718a6 0xe41a984ad0952))))) (q (q (q (q (w 0x1a54269802f094a 0x11f406789bd0f16 0x244c23c83b90776 0x40e085d30f02) (w 0x11b42f541f180aa 0x15ac186c4cb08a2 0x215c2e484871332 0x1540f8884f10c6)) (q (w 0x1dc401784a5000a 0x1e0448989bd0f0e 0x40e0802d0ba6 0x11442b682c680ab) (w 0x12944dc84c510e2 0xbc2e987870ee2 0x15443584870382 0x174c3c08913137a))) (q (q (w 0x21a0f8c001005a 0x18cc06887dd1262 0x25941628181032a 0x1a5426981f10542) (w 0x12ac38083bb0f16 0xe425384790772 0x11f406780550e1e 0x174c3c08913137a)) (q (w 0x6560e0802f0002 0x8843ad80c101b5 0x3e43d8806d00e6 0x65442b8487131e) (w 0x129c25587010d5a 0x11e406783b900aa 0x14017847d137a 0x1d1448980010072)))) (q (q (q (w 0x70401685d30f02 0x1b6067870e80ab 0x2e4c4698a79179d 0xfb451881c90f8e) (w 0x6ac5f88ad50f56 0xe423b806d0152 0x1e043a28001094a 0x1e1c3b887890df6)) (q (w 0x12b4247802d0ba6 0x18ca036c1c1005e 0x2f2438080db81d2 0x1b423f83bb0772) (w 0x401c8943095a 0x1dfc4c087811226 0xbc02a848f0ba6 0xcd2036c1c1000a))) (q (q (w 0x13644df8195890e 0x17b42fb854f09a2 0x72626984a510ee 0x7c621b843d06c5) (w 0xe400184a10031 0x5ec4c34003891e 0xb1e150890d0512 0xe406781290355)) (q (w 0x4a62e9878b0d2a 0x39439a804b01b5 0x245c459808701be 0x11fc1dd83b50e02) (w 0xb1c62984a10252 0x72415081f10006 0x4269803900da 0x26043c087451226))))))) (q (q (q (q (q (q (w 0x15424785d30efe 0xe0e0802f094a 0x1b63a2891318b1 0x281a0e4c4870619) (w 0x215c35c80a90356 0x15ac0368bf10392 0x312c2e484ad1332 0xc430884f10c6)) (q (w 0x134c2528039000a 0x1bec3c089130002 0x174c3c387710f12 0xbc02a848f005a) (w 0x7a407b40038382 0x1eac071870f0393 0xe45f887e70772 0x1fa0f4c861091e))) (q (q (w 0x1004458861f0152 0x128435682210f8e 0x134c01c800503d2 0x1bec3c089130002) (w 0x15424785d30f12 0xc0e0802f0956 0x2141c441e9805a 0x1f52042c26f0672)) (q (w 0x11fc06789a31632 0x2fc456a83b90302 0xba186c7451226 0x1e040008039010a) (w 0x1e1c3b8878b0dca 0x21631281c10ba6 0xcd63d98b9310e1 0x2d6a19cc2a10f25)))) (q (q (q (w 0x1cec3e188ad090e 0x2e4c4dc87ba86a7 0xce406f80e506a6 0xa84094847f076a) (w 0x1ab41108085066a 0x129401c830d0942 0x1e04489800109a6 0x12ac02a848f0ba6)) (q (w 0xb400181c1005e 0x52442b412983d2 0xbb442e89b91726 0x2fc41dc87ab083e) (w 0x217411082e88293 0x52425080850d5a 0xc25586250252 0xe40028055091e))) (q (q (w 0x1e04000802f094a 0x1e1c3b887890df6 0xe0e0802d0ba6 0x5c002c0210e59) (w 0xb6233845f05a6 0x1dfc4c08341005d 0x7042e980010006 0xed411988aa8007)) (q (w 0x174c3c0874515f6 0xbc25280010006 0x27241cc40018382 0xbe1468bda8007) (w 0x1fda02ac0011095 0x10d41f140858036 0x3c44484129886e 0xa3453f82008293))))) (q (q (q (q (w 0x5400d872c83d3 0xe7c18c80b48443 0x2d41cc42e9873a 0xba413b82811392) (w 0x1c441ec89bc85d3 0x1e429b842685db 0x21f448a83b1061b 0x2d8a19ac9bd08f2)) (q (w 0xbba1a0c19d0a56 0x2d2177c021003a 0xd4e1cc839f0502 0xd6e0be81790589) (w 0xdee25280cf04ce 0x1f9a110c01f0441 0xa4e25288010526 0x1e04489814508f1))) (q (q (w 0x12a437e85d31162 0x35c01c8293095a 0x154067837b10c2 0x157c27640558442) (w 0x236a0a2c52b0332 0x5ec184405580aa 0x7c0be80150036 0x15602a81bc8443)) (q (w 0x24444bf8b6702b9 0xa4e2e48a3d06e6 0xf3c0d9856f09f5 0xfe41fe84b08613) (w 0x15602a888886f7 0x4ac1bfc2cd0729 0xe0e3b885908703 0x1b6a1c2c3130599)))) (q (q (q (w 0x21021c9c0170042 0x244c4de82338466 0xe9e00085d30f02 0xea605a82cd0739) (w 0xeae1a983210626 0x5400d86fd05d9 0xbb606783ab003e 0xf7618e8b1b06a5)) (q (w 0x6f21efc80b0755 0x129402a83a705da 0xe9e19188fc85db 0x27c41b80d70fa2) (w 0x244c30e847d019e 0x174c5c88781016a 0x27e00088071086 0x5400d83a70045))) (q (q (w 0xf7c06b83ab003e 0xbb404f83dd037a 0xb3204fc055094a 0x26341cc813905ee) (w 0x2406b87e90646 0x932004c835019e 0x9de18e8c5d04ee 0xe7c1cc83570599)) (q (w 0x81c166897485db 0xe9e17682f78626 0x27c42680090379 0x8c2004c0550002) (w 0xdd45d2409f9646 0x16e416182318426 0x27e2f68b05013e 0x2ae21eec4d109b5)))))) (q (q (q (q (q (w 0xa8c1bb43f98476 0x3bc3f943fb8b72 0xffe1ba8ba687fb 0x219447e821307fa) (w 0x33c40984a507f2 0x220c21285f687fb 0xdd42de8041139a 0x1e443f944018bda)) (q (w 0x1724567861a8813 0xca40b584010812 0x35c3eb84c911fa 0x204c25283fd10a2) (w 0x15444581bd0bda 0xa4c40040098012 0xff603a87ba80ab 0x22c2200c0ef0031))) (q (q (w 0x3dc37e805b1306 0x26b2204c0011096 0x89c197840d823e 0x28a416284eb0546) (w 0x1bf430f819d102a 0xdf4000884b10ea 0x33c15680070012 0x244c23c80310762)) (q (w 0xcbe4bc85cd0f02 0x1600b801d0009 0xec41a086fd0c3d 0x244c23e8479019e) (w 0x29e442585d30f02 0xcbe0048001065e 0xad458682050711 0xc040d98698884f)))) (q (q (q (w 0x2ec168842705f6 0x10f437e861f09a6 0x44258401086e 0xa5c077837b0c66) (w 0x1dbc2bc40bb8e7e 0xb443bd84fb02ce 0x2c342138205041e 0x1a72215c297056a)) (q (w 0x10ac220c2fb0602 0x187c45884d31652 0x2ec20184810dfa 0x18cc31c80ef0cf2) (w 0x52407882970ed2 0x21d443080d701a6 0x1b9400380011096 0x26043c586b70d86))) (q (q (w 0x11e401880cf0efe 0x174c3c0891308fa 0xcb205dc009065e 0x44409c815906da) (w 0x12942008431000a 0xcb6077880106fa 0xdd41b688310249 0x1234002857b0c3a)) (q (w 0x52c30f8145065a 0x3bc400837b138e 0x35c0a487e70e7e 0x29e4425887510c2) (w 0x33c1d880bb128e 0x1e04489847d08f2 0x4003832f0ba6 0xbaa05dc009094a))))) (q (q (q (q (w 0x1c04059863301a2 0x241c53c40b38062 0x121c37e80cf12f2 0x52e000884b0c3e) (w 0xb2c63b81a903f1 0x121c03c83f483f3 0xf241e788b1065b 0x1e042e68a7903f2)) (q (w 0x11e438a89131302 0x2425284d30296 0x52e05d80011096 0x52c45e8aeb0781) (w 0x52e000884b0176 0x1bf4400814d1161 0x11f423c80cf0526 0x174c43087811226))) (q (q (w 0x212c45088db0296 0x2ee25280010176 0x8ac26d85530d31 0xb0c16282130302) (w 0x1b1c3198295053a 0x1e043a284d106ca 0x52e2e9877f1302 0x13b20fcc57d0425)) (q (w 0x1b1a149c52b0ab6 0xe44d6429d852a 0x21340ca8840865f 0x65605d84a50002) (w 0x7c21fac6fd137d 0x174c3bf84039302 0x113e37e87dc888b 0xe437e814b1159)))) (q (q (q (w 0x226a0a5c09f06b6 0x21c3fc44598dfa 0x30c0a5891907f6 0x33c1ad84d306fa) (w 0x116e37e87f88297 0x12a424a814b08b1 0x33c1fa84450802 0xe405d8009094a)) (q (w 0xed41dc83bb032a 0x121c186414b89a6 0x52e0a581bc832b 0xfec16281810cad) (w 0x11e20dec35b013e 0x29620a5c14b07b2 0x84c2dc83fb06ea 0x6741ad8815058a))) (q (q (w 0x84c0dc81e0861b 0x1ac4388a1f0a56 0x25e439e86290036 0x177c18680cf01ca) (w 0x20e443685ed033a 0x11161be800110ee 0xdb430e825502b9 0x84c5b48255824a)) (q (w 0x25541b6c5ed07fe 0x11d60008843100e 0x15f43f683750c39 0x287c17c821311ba) (w 0x17b44a887d108ea 0x4403884d1086 0xffc3fd4475894a 0x1f7c17c821311ba)))))))) (q (q (q (q (q (q (q (w 0x17b4186895111fa 0x277a248c35b06fa 0xf3c26480f708a2 0x28a427485311166) (w 0x11d424888bf033a 0x174c3c486fb094a 0x255223ac3b1019e 0x84c2be861d06ea)) (q (w 0x210c42385ed143e 0x1fea248c807109a 0xc3445c809f01de 0xd0453b449386b6) (w 0x18a42488493117e 0x11e406783b108ea 0x174c3c0891308fa 0x1294000814b088a))) (q (q (w 0x52e05d800906fa 0xb862f685c905c1 0x1e0414489131669 0x4403884d0ba6) (w 0x245c04342898542 0x22fc23c89bd1136 0x1d1c22c84dc810f 0x22fc26880870e32)) (q (w 0xa8416283c10302 0x52c14482c715d6 0xd52043c0bb094a 0x15c477804b139a) (w 0x163c14c84650ad6 0x153c2b281430f66 0x17dc130826b04e6 0x53431481eb0fe2)))) (q (q (q (w 0xbe443589bf136e 0x132447e848708a2 0x213c06b87d5098e 0x1e2c3728007094a) (w 0x11e43c387710efe 0x174c3c0891308fa 0x2ec2f68009010e 0x26a411c859080af)) (q (w 0xc0434c833b04c2 0x135426b82b505f6 0x100c00c84950d8e 0x7c400c4143852e) (w 0x52e4c08777092a 0x23f20a1c6290285 0x135c15a81eb85f2 0x1dfc35b80bb0296))) (q (q (w 0x11e40a4873f06f6 0x1e04489847d000e 0x1e2c02b829701de 0xffc0b5414b8ba6) (w 0x20843fd81f191fa 0x129418d80ef0296 0x174c3c0891308f2 0x52e02b80bb010e)) (q (w 0x8e641b86fd0d71 0xdec4de814303e5 0x1cfc31980ef0fbe 0x52407880d701a6) (w 0x1294000814b0472 0x1e2c35b86c3000e 0x33c3c387710efe 0x244c23e84790062))))) (q (q (q (q (w 0x2404385d30f02 0x14ac272414b80ae 0x8e62698c2483e7 0x2fd44c1827300c5) (w 0x1872130c6290002 0x153c14f858f0ad6 0x13242fb81fd08a2 0x952144c5ed11fa)) (q (w 0xc6e2b3825587fe 0xdf440586290511 0x103411c8289894a 0x1e1c3b880070176) (w 0x244c23e84790062 0x2404385d30f02 0x1fb211cc14b00ae 0x440387d103e2))) (q (q (w 0xc0434c433b894a 0x1204184842b05f6 0x1b94000862904c2 0x1dfc4c088e30d6e) (w 0x1e1c3b887890df6 0x524319876901ae 0x19d4323878b01de 0x34c2e980f10c5a)) (q (w 0x1044e688c28613 0x159409283750b7a 0x20418b83291052 0x23f42648b010bee) (w 0xbe40eb40818bda 0x2043f18a1f0526 0xdec408833b0612 0x35c069873f01de)))) (q (q (q (w 0x8e40a480f1052e 0x17b402b814b09a6 0x1adc00380bb094a 0x11e401883b10f16) (w 0x174c3c0891308fa 0x50c0f740578012 0xc431984a5137a 0x244c23e80d308f2)) (q (w 0x204418481528103 0x3bc1bd8081117e 0x52407880d30e7e 0xc402b887710c6) (w 0x244c3b8847d08f2 0x1dfc3c386c30d6e 0x1c2e9878b0f02 0x21c05d8009094a))) (q (q (w 0x2060b588fc80af 0x215c23c87171065 0x2e020a1c4d30d72 0x158c14281430a6e) (w 0x202c612885d03ce 0x50e2b58001106e 0x1ff40a089bd0149 0xd8c1ea800e814b)) (q (w 0x29425481050772 0x260423e847901ae 0x174c3c0877f1226 0x266452c856b0286) (w 0x15c2e482cb1046 0x29625280bb010e 0x1bf442b83b30165 0x20dc62584ad0952)))))) (q (q (q (q (q (w 0x15c01c82cb0002 0x11e44bc80cf010e 0x18a42e687811226 0x1fda059c009014a) (w 0x23f40b5801f002a 0x2fec3f687cb147a 0x4162e48a5906e2 0x50600f80150e21)) (q (w 0x1bf43ee88fd02d6 0x4140a68233147a 0x2cc06b8a5906e2 0x1e04067891308f2) (w 0x29431485cd12f2 0x129400085c90072 0x2602b80bb0012 0x4dc038810d0e69))) (q (q (w 0x22cc0a6880301ee 0x35c3f48a3d0dfa 0x244c23e8479019e 0x20d443185d30f02) (w 0x21c004884d114a 0x23f2004c4a50002 0xb8410940578462 0xa8455c835b13a6)) (q (w 0x2965ab8786810f 0x1732059c8171285 0x305c634854f014a 0x15c21a843d0bee) (w 0x30fc00c85ed1846 0x203c05984a110ea 0x2424784a50fe2 0x1bf445840a5800e)))) (q (q (q (w 0x2edc22740b39096 0x9c1f680b30466 0x1bec23f80cf065e 0x174c3c087891226) (w 0x400c84150832 0x1c004848f094a 0x1cc36d40bb814a 0x121c26280f905a6)) (q (w 0x7942cf84ec80e7 0x10220a1c52b0992 0xf8a0a5c0e3176e 0x52c2638931076e) (w 0x1bec07880eb0c5a 0x174c3bf878911c6 0x10dc21a83ef0e5e 0x1c00484a50176))) (q (q (w 0x2dfc41d40bb814a 0x1cb400f82668297 0xffc109414d9112 0x17ec1ad87f302a7) (w 0x1ac0a685ed1212 0x40a580f700e2 0x1cb400d82e8829b 0x204c0a941d79112)) (q (w 0x17b448485fb0fe6 0x53406f80e503ae 0x9520a5c0010296 0x1fb402b814d921a) (w 0x1fe20ebc8071096 0xd6c4c1821307fe 0x102407b805b11fa 0x425281d70dfa))))) (q (q (q (q (w 0x9840a188d28473 0xedc0ce86310c92 0x3fc24388b10c3e 0x1e1c3b8872d00d6) (w 0x12940eb80eb01e2 0xec407280df0002 0x1bec11c80cf08fe 0x244c3bf88e30f12)) (q (w 0x20a20a1c5d30f02 0x77c2ce82570b26 0x99e2a7817b12da 0xddc00e85b70069) (w 0x84c1ff87f7022e 0xc5415f80f504ce 0x17ec26484c7084a 0x3940a185ed0bee))) (q (q (w 0x1dc40eb823901be 0x1e243c388e30df6 0x52c1be85d30efe 0x642188435087a) (w 0x29405d811f0942 0x2424784a50002 0x14c40f040a5800e 0x91402040bb833a)) (q (w 0x6e421281df003a 0x6ac4b14035806a 0xfd40c080ed09a2 0x1c18682c510da) (w 0x205c0008839095a 0x129409f800907f6 0x132403580348083 0x39415f873d022e)))) (q (q (q (w 0xddc2db804101be 0x47c2fb83150426 0x30fc2f6881711fa 0x441c880f10ea) (w 0xd6052813f094a 0x106484883105d1 0xd605280ef0069 0x212a052c1bb130d)) (q (w 0x23f208bc001058e 0xb2c06341438476 0x394052872c8297 0x45c150814b01be) (w 0xd601a84a5058e 0x45e3aa805b177d 0xd4c188831f0751 0x8e61ef88508297))) (q (q (w 0x99e07783ff0fdd 0xb1e250848f0801 0xec41da82890421 0x214c3e982c70252) (w 0x1dc43c486fb06fa 0x20dc11c85d30f0e 0x131c24388570002 0xd400484a510c2)) (q (w 0x129443082670102 0x77a108c0351016 0x121c35c8199145e 0xb6c07f81e70b82) (w 0xec40dd806b05aa 0x374070847f0eb6 0x8e62e4880b019e 0x186c133c371053d))))))) (q (q (q (q (q (q (w 0xb4e2e482898bda 0x11fc1f183d10355 0x1e043c489130df6 0x1724144886085c3) (w 0xd44058211109e 0xa140924035894a 0x3ac319421184f6 0xae423f80330613)) (q (w 0x1adc07882970292 0xc363c089130f16 0x9f202ac0551095 0x252c39642218442) (w 0xc4642588011112 0x252415480e10e59 0x20041b9891100aa 0x224423f40559096))) (q (q (w 0x6425884190e7e 0xc3439842a9891e 0x3c415483ef0e6e 0x202186c7811226) (w 0x13d218fca5906e2 0x52c432432f8b5e 0xcee40788390faa 0xd4e48a869f10f9)) (q (w 0xe7453482810be9 0x2861b082ed0142 0x8b40af881305a5 0xdc625280010676) (w 0x1f3c2e482890fcd 0x13c15442898faa 0x244c09483ed07c6 0x13e3c486fb0f02)))) (q (q (q (w 0x9ac3af8b730b1d 0x18a40a78733087a 0x26dc1da84a317e2 0x21ac43a848f0832) (w 0x121c228886b03da 0xe425284c70992 0x1e1c3b887890df6 0x53e00483710ba6)) (q (w 0x1f2135c48717a1 0x3c23f82b7076e 0xe4256840b01da 0x38404282d280fb) (w 0x1545fd810501ba 0x201c18f884a810b 0x50416940e18b92 0x28f437e81ed1162))) (q (q (w 0x106423f80cf01c2 0x2142568bf1082a 0x123c2528001029e 0x1bec3c089130072) (w 0xa2400485d30f12 0x2b2c00c4085894a 0x20e45fd87ec81c3 0xeac43a41059096)) (q (w 0x20ea0a0c80f10ca 0x53e425883902be 0x28641880a11111 0x57c52c881304cd) (w 0x5042e480a10bda 0xab42528001029e 0x2860428035023e 0x12b438080ed0c65))))) (q (q (q (q (w 0x16bc14d803301c2 0x1adc4c08a37057a 0x21ec2e9878b0efe 0x35c25080a10606) (w 0x242478039010a 0x6c4754085806a 0x25040a5861d0516 0x21f43fc894d06ce)) (q (w 0x24077830c8143 0x2142e982cb000e 0x135c0c940e1806a 0x18b437f867f0eee) (w 0xbfc18380eb0c7a 0x24cc15b847f0066 0x1adc48980e101ae 0x1c3c587810efe))) (q (q (w 0xb2c2e980f1052e 0x123c0008035010a 0x6744e040358012 0xdbc1b48124810b) (w 0x245c34f88b281c3 0x22941db80da8297 0xc8c17640db81da 0x57e1c28bda829f)) (q (w 0x222a0f6c10f06fd 0x99e43b8835074e 0x27205cc8a50171 0xfc402c845f04a2) (w 0x134405d88be813b 0x252404e83c9111a 0x37c39a804b0376 0x245c45980790dfa)))) (q (q (q (w 0x260423f83b101b6 0x21343c0877f1226 0x27640188770002 0x9ac23f80db1165) (w 0x1a243c0809d1226 0x6405c85d3027e 0x229424784a50e02 0x1b9c0048c530942)) (q (w 0x21dc000884d11b6 0xdbc1094019806a 0x6a404282d5013b 0x20d41b184fb117e) (w 0x10f425688031606 0x21dc000884d086e 0x6601a88db0032 0x1284181807d0429))) (q (q (w 0x1064027814a80fb 0x229424780e7082a 0x105420c8b6e8173 0x1f44528bf10296) (w 0x1adc24784a50172 0x1bec3c089130f16 0x6443185d30f12 0x442688db04ce)) (q (w 0x2a7203ec009006a 0x3f408188d514ee 0x226c1d88477076a 0xf6c02786630dda) (w 0xfbc0a5872f0e66 0x1bec3c586b7114a 0x10d43c387710f12 0x174c03e84ad087a)))))) (q (q (q (q (q (w 0x236c133801910c6 0x2401a8001109a 0x2a242d78ac2809f 0x13c181887b146e) (w 0x1adc4c0807d095a 0x218c2e9878b0efe 0x213400482670032 0xd446d88a50002)) (q (w 0x13e07788028033 0x2cda03ec42d0111 0x222a05cc327023a 0xb1a05dc83504ee) (w 0x2405c87e9114a 0x36e00c803511b6 0x191c149826111a9 0xac44d862d033a))) (q (q (w 0xf6c4c181290762 0x36c07580f10296 0x1e1c47186fb0ee2 0x2ec2e9877f0f12) (w 0x236c4528001109a 0x11ca05dc019006a 0x17fc0e88487084a 0xbe426384c903ea)) (q (w 0x28dc21882b71116 0x200c18682a901ae 0x1e0435b891301de 0x174c07882970f16) (w 0x236c00c80bb10c6 0x2401a88a5106a 0x3641734009894a 0x20e452a883a8033)))) (q (q (q (w 0xb8a01ac001106e 0x9f442540bb83ce 0x36e40388391076 0x1dda073c56311e5) (w 0x29e31e84d7014e 0x40e2f685610bed 0xae415b818f014d 0x26402c40a788fe)) (q (w 0x74011411d8372 0x12f425f80170042 0x8e3e7810300ae 0x49452182a7160d) (w 0x79c157856b0afa 0x201c58080e71086 0x87c2ff40e78b92 0x14dc142856303ca))) (q (q (w 0x2194174884e831f 0x274c56741d1901e 0x85615085c905ba 0x85406f80e50e55) (w 0xa844c38a550376 0x21820e8c03503a2 0xd410ac85107be 0xffc001403583a2)) (q (w 0x3bc3f684bb06ce 0x4403883b106e 0xd0419a887e8007 0x1c520e8c4790762) (w 0x43409b42519902 0x120c04787d704c3 0x244c3a288e3140a 0x26ec54d86f50de6))))) (q (q (q (q (w 0x1ac39585df10fe 0xe407b805b00e2 0x99e1a983db1026 0x22242f682130bf5) (w 0x3bc3f984bb07fe 0xd400180411026 0xe01a8003042a 0x5f40bd8987101d)) (q (w 0x10625d809e806b 0x1c43de85df0ecd 0x223a0bec06b00ea 0x213c11c82158dfa) (w 0x4343ad4239906e 0x3dc09b807100d6 0xd044df42859016 0x187a144c3b110e2))) (q (q (w 0xaa614483c106b2 0x441c81431095 0xf3c43542c7806a 0xa844e9823c85bb) (w 0x238c24182dd05c7 0xd42e6877f05d3 0x12cc12e835485ff 0x11e4174871484bb)) (q (w 0x1bf417f86290552 0xcb416e42e9806a 0x1cb217fc3c910e2 0xb6c0dd873b160a) (w 0xbfc2e482a1047a 0x1c5431488e30906 0x37c072847d12f2 0xd416382e9019e)))) (q (q (q (w 0x1fb425d81d685d3 0x53625d814c83af 0xf3c3fc430786b6 0x12ec04f8306861b) (w 0x1bf45ca835b061a 0x11f424180cf03ae 0x1e043bf891311c6 0x417480ef0ba6)) (q (w 0x85204fc0090006 0x238c23e8483019e 0x174c3c0877f1226 0x24000809f106e) (w 0x11b429b85a6813f 0xba60dd872c842b 0xc363aa87270905 0x1d140de84b704b9))) (q (q (w 0x40c5a5872110da 0xaa417f88710906 0x40e16383f90bda 0x6f647182dd0905) (w 0x40c31485cd0efe 0xdf437e80c707f2 0x240018035058e 0x21d41748c78818f)) (q (w 0x18a41e4899e8207 0x9ec123887100b2 0x1cf403581b903be 0x23f411d82bf0426) (w 0x31c06f80e50206 0x2400182c7006a 0x31e37e8b9480b3 0x1a82081c00103ae))))))))) (q (q (q (q (q (q (q (q (w 0x106424f806b0d36 0x39423f87e70e5a 0x40c06780e301be 0x40e00081d70072) (w 0x11fa020c35b0081 0x1fe43fd83b5011e 0x25445a580410f96 0x1a6c03f40418bda)) (q (w 0x1fe250849f0796 0x10418387cb0ff2 0x17b44a880390dfa 0x84c035811c8083) (w 0x23e414873b1466 0x8c24f83d30e01 0x8e2f689510072 0x1f2c3fc849f0241))) (q (q (w 0x271431980230477 0x254401c8b4b032a 0x8e20c83b10bda 0xfcc1f8853105e1) (w 0x77a12ec079090e 0x11440bd859704ae 0x131c264825501ea 0x18a412e823b0976)) (q (w 0x11fc1d88023011e 0x33c06f80e5057e 0x254447e854f0082 0x40c2f6890d0bee) (w 0x1dc424183c903ae 0x3c4489874511c6 0x1dfc3c380ef01d6 0x16416585d30f02)))) (q (q (q (w 0x2400180390002 0x1e40c74023813e 0x1fc38388568083 0x238c24182390fa6) (w 0x17343c0877f1226 0x20dc01c885d0c52 0xc344ab40598002 0x6a40208857111e)) (q (w 0x158c6128aff05b6 0x3b407480590b0a 0x213c62585c90176 0x21844058001106e) (w 0x24001809f0046 0x1fc04087d28007 0xffc241848710ae 0x12ec48988e3098e))) (q (q (w 0x174c3f787810efe 0xc07780eb01e2 0x27c011880b10c2 0x26a001c0090072) (w 0x11f415c80a70066 0xbec34e402388fe 0x115c5c44041961a 0x23e0d484f680b3)) (q (w 0xe6c092821b0279 0xffc0ac8173021e 0x1fb43e884bb06ce 0x28204fc8071076) (w 0x2863ee87f90976 0x3d64798b090175 0x8b411088130fae 0x282081c0db0676))))) (q (q (q (q (w 0x27c24186fd079e 0x174c3bf80ef11c6 0x406780d70206 0xe7204fc0030012) (w 0x2812050c3610502 0x17b41ed8251148e 0x2ec050888906a6 0x406d8141006a)) (q (w 0x82c0538ac08143 0xadc23e847f0066 0x3ac35b89131266 0x3c43c587810efe) (w 0x27c05082970ba6 0xe400180090002 0xe2c1348336813f 0x1eba050c1630ef6))) (q (q (w 0x59a06dc84117de 0xf3c06d40ad815a 0x18a42b5859104e6 0x153c5848847055e) (w 0x212c3e888f301ce 0x1f7206dc8071072 0x11040504103879e 0x2c2447940a18a3e)) (q (w 0x2ec5ca81030283 0x36c37e82dd006a 0x1dc43bf89810002 0x35c06785d30f0e) (w 0x58e25d81f081b7 0x201c42587ed0fa2 0xffc40e8080831f 0x31c1e787f90976)))) (q (q (q (w 0x33c000818f0dfa 0x238c24180db01de 0x2404f85d30efe 0x1bf4081800301ae) (w 0x35c06d80ef031e 0x238c2418001019e 0x27c00485d30efe 0x97c05840c78006)) (q (w 0x19c219843b0d3a 0x26c3248701031a 0xcc31886390c66 0x127c03f8299057a) (w 0x1ebc0748a370606 0x14c01c81050fa2 0x2c623f847d0832 0x283c06dc01d0725))) (q (q (w 0x8cc42084b7090e 0x27d45f8848d079e 0x23cc423854f0c52 0x1dc44c0803901ce) (w 0x11fc23e84190f0e 0x212c3c08913018e 0x1dfc47184830002 0x39e04f80090ba6)) (q (w 0x1dc237848707e1 0x58403f80b11082 0x41407480e7023e 0x1adc01c80011072) (w 0x14c1e4878b0cb6 0x244c23f83b108fa 0x238c24180c70f02 0x27c00485d30efe)))))) (q (q (q (q (q (w 0x12ec400407f8006 0x1b3a02ac87500aa 0x22c202ac0550e0e 0x741aa40b18e0e) (w 0x12cc06e813a81cf 0xb4c0a083290452 0xa5416c836b11e6 0x15409f80e90046)) (q (w 0xd405d85c90072 0x1f74058870710d6 0x8e02983cf0e0e 0xa6c15e80330615) (w 0x8c51b8303093e 0x1adc01c800100fe 0x238c24180530f16 0x11f420c80090efe))) (q (q (w 0x1e0448980c708fe 0x8e001809f0ba6 0x29c01983011581 0xa5c0758933056e) (w 0x31c23e847f0046 0x244c471848300a6 0x1e2c3c0877f0d6e 0xc01c809f0ba6)) (q (w 0x492001c0090002 0xe5c585802386ae 0xd63ec831d051a 0xc000814b1099) (w 0x1dfc4718483079e 0x2152001c0090ba6 0x2d145a1400984e6 0x1560008837090e)))) (q (q (q (w 0x440380cf168d 0x27e600883880ff 0x129c3f6840b012e 0x29b441e84a5095e) (w 0x11fc23e8419076e 0x1544208b3300fe 0x1e043bf891311c6 0x441d88370ba6)) (q (w 0x43c1c040558006 0xa84639407f8272 0x5e40cb8a2310ea 0x30da04bc2c9124a) (w 0xc7457a8875036e 0x9dc43a40a7812e 0x20c2081c80f018f 0x84a082c17915a6))) (q (q (w 0x43e4098ab9127a 0x252439580cb02b1 0x27044bb819701c2 0xbb2065c2a11026) (w 0xb8431f413b82be 0x17343e3878108ae 0x234c41f828b0fce 0x187c0f482d700fe)) (q (w 0x1bf413b88b113b6 0xb2440a8179032e 0xc25580390c02 0x6ac31e812280ff) (w 0x1e0448980f10247 0x3440f4883f0b9a 0x20c405989db01aa 0x29c03f831d159a))))) (q (q (q (q (w 0xe43008001019e 0xc25784ab094e 0x3161db80c48283 0x244c205847f01e2) (w 0x17344bc87810942 0x2cc4ed81e9107e 0x29c18e8acd1062 0xe4300800100fe)) (q (w 0xc25784ab094e 0x9dc188407f8282 0x11fa053c103020a 0x316489840b018a) (w 0x121c3c084a11162 0x20fc07f85cd12f2 0x1cb40f4804b00d6 0x180413b89db0fce))) (q (q (w 0xc25584a70072 0x39406f80e30282 0x2bd458d410380fe 0x394053810303f6) (w 0x402a807f01be 0x1caa03fc003095e 0xb24161819b054a 0x3540688122814f)) (q (w 0x41603880f68207 0x40c50285df0e56 0xe43c0891301e2 0x137a091c6fd10fa) (w 0x11443a385a90a9e 0x5060e8880d0e32 0x6040a080f10355 0x26ec162805b03ba)))) (q (q (q (w 0x177c15280f710fe 0x9ec37e887d0072 0x48c2e68623110a 0x12ac08788651032) (w 0x28f40538213094e 0x222400184af0fe6 0x1be454d410f9026 0x26ec502805b0e32)) (q (w 0x1cac2ef810f01ee 0x129437e8a3d020a 0x32c04e8948821f 0x37c072872b1026) (w 0x1e0425080c4813b 0x12ac25385cd12f2 0x67414940c58006 0x21fa065c3b11376))) (q (q (w 0x2692091c19d1066 0x16fc15182650422 0x48e40981230582 0xafc0dc827b03bd) (w 0x1c544c081230426 0x181c44280cb08fe 0x27443280c50c46 0x12c035835307b6)) (q (w 0x37c07287d70e56 0x222408780cf01c6 0x15403f88130fe6 0xc25784a50072) (w 0xe7c140812a80ff 0xb34100409d8732 0x27604e83210626 0x202c42887ef10c2))))))) (q (q (q (q (q (q (w 0x15400184af00fe 0x8e1ae802280ff 0x4ac16481d90729 0x65c0bc8a7d01ee) (w 0x24b441f40c58592 0xb2c13b80c4821f 0x25e1648179012e 0xb340ea820114f9)) (q (w 0xc641878af51062 0x25e02a8097063a 0x1cb40358c3101fd 0x48e58d8276818b) (w 0x1dfc47180c50905 0x1804091810f0b9a 0x1ac0ef40c58006 0x20c439682cd0372))) (q (q (w 0xc741878af5057e 0x25c06f80e5018a 0x32a04bc07f00aa 0x310a062c3b1032a) (w 0x31448083c9065a 0x29a065c623110a 0x153c4e740a7947a 0x7742d183cf09a2)) (q (w 0xb5407b825300b6 0xf040db82c510fe 0x12d4610410f8542 0xb140ee817504ce) (w 0x1c4035872b054a 0x3c407580f70fe6 0x844087886501de 0x2d943118885018a)))) (q (q (q (w 0x222405383150426 0x25c40986fd10fa 0x29e001805500fe 0x1dfc4718a6d06a5) (w 0x33c44480cb0b9a 0x1540018097014e 0x3bc427407f80fe 0x218404e87ef074e)) (q (w 0x1fc02a88511016 0x20e4078830880ab 0x201c41e8925046e 0x84c528809e80ff) (w 0xedc205870100fe 0x3dc02d83e90766 0x108c420884b0902 0x1e2437d837d0c02))) (q (q (w 0x201c41e86250b9a 0x1fb425584a7094a 0x1fe0008003095e 0x16204bc48710cd) (w 0x211c3d7809f8ada 0xed4421893902ae 0x294404b82131082 0x1fb425288071072)) (q (w 0xedc04b8840814f 0x212c05380eb0c7a 0x1b6c250804b0816 0x3944bc847f0fa2) (w 0x1fc06780e301be 0x1e1c3b887811226 0x129c41e86250b9a 0x400184af0956))))) (q (q (q (q (w 0x29e243840680ff 0xedc23f802707d1 0x32e1db8b48818b 0x210203fc07f00a9) (w 0x2d82071c3cf0846 0x23d419f861309e6 0x17343bf88e30906 0x2102087c0030c4a)) (q (w 0x39436d8097079e 0x1fc24180e301be 0x17343bf88e30002 0x1fe00180550c4a) (w 0x21aa04bc3271429 0x1c438840e38dfa 0x982091c6fd01ee 0x7220a0c711003e))) (q (q (w 0x52e2e687890df6 0x55e0718965089d 0x2fc420a814b0166 0xfa20a5c0390002) (w 0x1e2437d83d1009a 0x259c1b7845a82bf 0x63e1ad8ab90426 0x57c0cdc70f01c6)) (q (w 0x173423b814b0356 0x129c25780550c4a 0xe403f80030956 0x129c1d982ea8297) (w 0x244c0a584790956 0x15431285cd0f02 0x55c38741d18006 0x2ae20abc07f03a2)))) (q (q (q (w 0x1fec52881d18426 0x7561ad83c10c3e 0x25fc0ebc4570f65 0x1341f581d50512) (w 0xf6c1da81030242 0x12bc25287890df6 0xe403f84ab094e 0x1e04489814b08f2)) (q (w 0xc02a86250b9a 0x12bc0cd815701a2 0x7520a5c07f0006 0x1cf20abc3b507b6) (w 0x26fc51e85df020a 0xb52082c3db02ae 0x4140cd415781c2 0x1e04489814b08fe))) (q (q (w 0x129402a86250b9a 0x41603f8003095e 0x6ec0ef821901c1 0x674042806b1292) (w 0x52e41888bd0e5a 0x25244e0819701c1 0x2084384819b8426 0x23b20eac0e501be)) (q (w 0x15b4199882f0b56 0x84c0bd882905aa 0x7540ce80850526 0x24f406f80e50296) (w 0x84c12281de8297 0x1ac4a481bb03ab 0x1fec3fb819d010a 0x37c0a588010fd6)))))) (q (q (q (q (q (w 0xd0c0da414b81ca 0x15b42d584fb11da 0xa4c43883cf111a 0x21d439e819d0096) (w 0xf6c1da814b137e 0x1dfc47a89810002 0x11fc1d880e501be 0x17343c08913019e)) (q (w 0x6c0cd414b8c4a 0x66e38387108037 0x66c4a4836f0035 0x219c3fb401b8162) (w 0x6e00d87f91232 0x6c0ecc70710d5 0x1ab4345814b0037 0x3944bc847f0832))) (q (q (w 0x244c08280cf01be 0x15431285cd0f02 0xc25584a7095e 0x312082c03900fe) (w 0x1e2437d87811226 0x1fe40358140818b 0x35437e80f7089e 0x40c4d6414b804a)) (q (w 0x244c06580c508fe 0x18942e680eb0f02 0x77e07880550006 0x48a0f4c6fd1151) (w 0xee40f485df147a 0x26b420581ab08f2 0x3c401c814b0c7a 0x14c451e87108247)))) (q (q (q (w 0x6742ef8a2909d2 0x18f401283bb03d2 0x11fc1d884190816 0x1e04489812312f2) (w 0x3ac03f84af094a 0x77c07886250b9a 0xe408280550902 0x9600184a70956)) (q (w 0x48e3ee89310d3d 0x6741498a0d1159 0x1e0c1d888b1138a 0x102c31e819b00d6) (w 0x3944bc847f0832 0x77c01280cf01be 0xcfc075848101e2 0x129c2558039020a))) (q (q (w 0x23d44c087811226 0x15431285cd0efe 0x2d92012c07f0006 0x15401280030c4a) (w 0x48c04b80b2820b 0x4490803101aa 0x14c1d287811226 0x17343bf88e30906)) (q (w 0x25e00186250186 0x2ce0f483c101c5 0x102c31e80311795 0x184c21c80b315ca) (w 0x27b41a285ab0bca 0x1e043a28913012e 0x14c1d2807f11ea 0x17343bf88e30906))))) (q (q (q (q (w 0x189401280c3020a 0x2c2018c00300aa 0x18f45c34097831e 0xfd404b834501d2) (w 0x189405984d30776 0x120c02983a511ea 0x25e423f841911c6 0x1dfc3c089130062)) (q (w 0x15431280250b9a 0xc6082807f0006 0x2c45108b4b1151 0x9a40be80ff090e) (w 0x2d742bb8305071a 0x2e1c0b0863d0776 0x178c2f286131216 0x6c4f6834501d2))) (q (q (w 0x23d4570878b0dca 0x238c2418053074a 0xc31285cd0efe 0x3944bc847f0832) (w 0x41401880cf01be 0x9403f87811226 0xc02a86250b9a 0x27dc2f28bf08037)) (q (w 0x43c00d403187a6 0x20da00dc055004a 0x57c08187d3050a 0x129c252800110a6) (w 0x6c25787ef0956 0x1e04489847f019e 0xc02a86250b9a 0x1fe37e8856804b)))) (q (q (q (w 0x244c23f80cf004a 0x15431285cd0f02 0x6c0018001106e 0x23dc26781f2804b) (w 0xfac22b8ac310ba 0x1d6c06080cb0242 0x28f43d8805b00e2 0x2604067897f01ee)) (q (w 0x17343c486fb0efe 0x129c42980550c4a 0xed435c83b10956 0x20dc001870710ae) (w 0x25e012801b0002 0x484059cb9707d5 0x16c038875b0182 0x215c42980f7147a))) (q (q (w 0x13405940c38e0e 0x1e2437d80cb01ab 0x18942e6801b10a6 0x74a082c00300aa) (w 0xa0c2c881570a9e 0x11443d880bf04ae 0x21742b68c2f00b2 0x1c401e80430526)) (q (w 0x223c08280c10eb6 0x2fc408f80c30022 0xed404b897910c2 0x1c1c42b86b90766) (w 0x1e1c3b887890df6 0x214c02a86250b9a 0x213c4058001106e 0x1fbc25584a7094a)))))))) (q (q (q (q (w 0xec400d8003095e 0x6c0514025804a 0x17343bf88e30906 0xc02a8625004a) (w 0x33c000883700fe 0x17343c0891308fe 0x6c02a80030c4a 0x12d425c82ee807b)) (q (w 0x1fe06786fc8087 0x30ba04bc001106e 0xfc43d682f308a2 0xcb4243885d1126) (w 0x25e420c807910a6 0x23d44c083d3012e 0xec41e487870ee2 0x1dfc4718483111e))) (q (q (w 0xc02a86250b9a 0x6c0008837109e 0x128a012c025007a 0x1ec439988a702ca) (w 0x11b423786ab10ba 0x25e423f84cb0832 0x215c24386fd019e 0x129c255848103be)) (q (w 0x9419f810f094a 0x244c00d8853106e 0x15431285cd0f02 0x11fa00dc0030002) (w 0x1e040af89130032 0xc257801b0b9a 0x1fcc13a87fc804b 0x22f201ec8010fd6)))) (q (q (q (w 0x14400c405580ca 0x244c4c0847f09f6 0x11441f186f50de6 0x9430384c9079e) (w 0xc25784a50036 0x19604e8864804b 0x1fe407b80710281 0x35c51e86fd089e)) (q (w 0x5ec5374097819e 0x21a2051c3530276 0x12bc252801b012e 0x22b2012c003004a) (w 0x1322017c353005e 0x10540e440bf88c6 0x1cc420815f001e 0x1f4413081370222))) (q (w 0x11fc23c80cf01ae 0x1e043c489130df6 0x9440387ed0ba6 0x12bc252801b0002) (w 0x7c003094e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8121024553),(1,69277353590888),(2,138553096519884),(3,1491011),(4,2596448044912912495935494509797393),(5,17114529951),(6,911162558709727164256689332265),(7,4464589504579193307190),(8,98966516703367),(11,119860593524869),(12,243223518949580806),(13,66527567872052),(14,119860593524871),(16,119860593524883),(17,869299743725289634),(22,138553096544457),(23,60453043250258192148004928),(24,519972726879272356978646127402216506015772),(26,76473450290564168848580770),(27,1769605),(28,67),(29,9408979023553701380196),(30,824245600744112158),(32,36906350801662212663832040549811604140545234059270),(33,1004414879170551860),(35,71335183677961894102401192),(39,139648580960311),(42,1026882294403039286),(43,77078356138423475055640735),(44,911162558709727164256219570193),(50,76471273466665533715251254),(54,229255154540621),(55,118759403692165),(57,67103426674343950572208168),(62,1067447679351627908),(63,13490266133),(64,1148557004878659741),(66,1031427681043259561),(67,9408979010355669147796),(69,918830541721149572),(70,999904677909299264),(71,1612380483202383970),(72,243210873760432132),(75,8191115516650042146837),(77,841829452516177347846678298628),(78,1139516819939541151),(79,911162559226249509118969126929),(80,549962108220715932685030918568973785358353),(81,9334876752948245364800),(82,1148518522240180359),(83,13490094215),(84,12101532526851450544135),(85,69276413722676),(86,47857724861754079292008819604152483848),(88,16912818248),(89,12102063968650246275080),(90,1148524020670759074),(92,16980025501),(93,1148518521837527202),(95,16175055055),(98,1697914239022841861),(99,7121262967101213392950),(100,9335137994713593192610),(101,262470492037462823644113813510),(106,12102063968650246275079),(109,981897982156013608),(112,860288145685758111),(113,819748050846679094),(115,981897982156128310),(122,77078355877185558334906516),(126,93096623248321160916934676),(128,8412688174648816631956),(129,6896281735733605406964057800613894),(131,3300654586387531112788223635154066083208544260),(132,9371950405424745013374),(135,4464589504579126173751),(139,13245379295251911983172),(140,1139543212245295261),(141,139102718107836),(142,7305698876043176247431),(144,32039854962522750940889106),(146,102266259734690),(147,792320313167227023218662678549),(148,12101532538946816909380),(149,869299742987010207),(153,9372085538152712339582),(154,9408965514404019552462),(155,8191084039288386699412),(157,9334921796641772290207),(161,1148557005482795170),(162,1085493417432424617),(164,1842008535169671189),(166,9408979020251139424415),(167,9334921796641772290205),(169,77078356052836940193743007),(170,1878068121399910453),(171,824253300950188191),(177,1148557004073328797),(180,13208364209914352427049),(181,1139514621251829917),(182,7261870199318887070955812499660841),(183,1769679),(184,69276413722678),(185,869298643609600157),(186,1139543212446818480),(187,132506051084433),(198,11363649248705133256724),(200,10773132750418941878276),(201,10773348923201055662084),(202,132504641634473),(210,810742502202318980),(211,1026915284316102788),(213,32039965665502439871258630),(218,10846928735012546469894),(222,1860096609481375798),(223,10921089541962830520358),(225,42041723977119484424598674904806129692),(227,421971238626510478211339006128324262019076),(232,9334876759546322501780),(234,5131922579947303091869184901267592),(235,6715263423304461525046),(236,100066900115510),(237,16712007863),(243,1148522920622260386),(245,17114832957),(246,477902286077325450119790960795),(247,1144036359599423560),(250,869298093048455313),(252,77078356138432821441503394),(254,864795044384989340),(255,1860056472676327497),(256,869291496649801887),(259,1139516821281816738),(260,626470505849893027371916115996),(264,1085469776657326242),(265,1139514621721690274),(266,1085498365570318505),(273,2040054),(274,2596462900193605457090606491222064),(279,1130533264413204676),(280,631425893485965112055130505375),(281,122057065562152),(283,76775866208404963610345620),(286,1148518522441531554),(288,9335079428127563620520),(294,1139514071697440930),(298,9408920463559774978207),(300,869296994543485073),(301,1860040526267899959),(304,8191084039288386650259),(309,14899814545),(312,1085473625552068770),(314,1139543209829392546),(315,1139516820744904866),(318,1148557006153900194),(323,1085473625350619293),(327,1085481870748164238),(329,9335137994714465509540),(334,229260187877474),(335,1139548157497426082),(341,619044376919470616649068347538),(343,9408979019151762096290),(358,869296994543542434),(361,1148557008100057250),(362,12752183462),(367,981897982156251301),(369,1148518522441449620),(370,9335183005420361162914),(371,243210873961758724),(374,869298094457823394),(377,1720445434923434075),(379,9334921799941246754978),(389,262470491963666838497532100612),(397,631425893449139199895105978527),(406,132504641650857),(407,1612349146718060595),(412,1026921332502495380),(414,2039956),(420,14093889002891697938463),(423,77078356079855239423131810),(424,8412688185644268560532),(425,105564458254400),(434,196820702371847),(438,631425893449103167247044853919),(443,631425893670432554441829171358),(444,76774980764688875326267534),(449,128453091209504457738747952),(464,96718751587136349269319728),(467,1139516820879122594),(470,14631461010),(471,124804368744580),(478,11953940561512800755716),(480,1031424932129874068),(481,112163609419908),(482,421967748591707827500592728362994609733636),(483,125358017388676),(486,9335174030108285902912),(491,13826064583),(492,22885113960),(494,1603340847951945764),(498,1031427681311695017),(499,107603733124160381808033860),(503,191321265004572),(507,4686017966014822866973),(508,9408978988915058032788),(510,900812843401150480),(514,124826313813701618007859250),(517,15053020595190753755202),(519,1612358493171130438),(531,29233467235619820632305282683280144284232951414790),(532,130305551278212),(543,1544795152307732550),(544,14905446628856040955950),(548,139654017376430),(573,423388947205881876),(588,778321),(625,9335174023512826806453),(650,4501446939737518915604),(658,32946918338680239438708780),(677,136901949841589),(678,16711983305),(684,1639370194458083372),(686,306277763567206420),(704,131957436039342),(705,139654017433774),(728,886454532365473789395949920292),(751,125906229469331),(755,14093889002891697954875),(782,140203706269886),(783,138553767559237),(790,1751936540138848260),(791,3481897),(792,1769950938648330244),(793,1787965337157812228),(794,10957937992465178337321),(795,1751958533056086060),(796,1823994134176776196),(797,3318039),(798,1842008532686258180),(801,97021019899522999416127536),(809,3300654586387409448044185314602606844367224836),(812,430166095800033789939768870539885099122716),(813,3547409),(814,2150165698410872832571265144373252),(821,262470492037476332793191841836),(824,3547421),(829,3318049),(834,3350821),(836,3252519),(840,2109531549725444853037173026586632),(841,1148557009711120574),(842,3547433),(844,1783483730447679532),(846,1819512527466643500),(850,14352044320389790793794),(852,14499618272979467206722),(853,14794766178158820032578),(854,14942340130748496445506),(856,2531625),(859,3547445),(860,1026930678283411508),(862,3137847),(865,3547447),(867,229256362475570),(870,9334903781686459678748),(877,756685010740740136),(882,3547457),(883,100617462030469),(891,3023177),(892,3481929),(893,3514697),(894,13490266260),(896,14610298737421724516418),(898,3318109),(899,1646761),(900,1026900988382969956),(904,900800198816596040),(907,2941269),(909,3514709),(911,2810153),(913,3449175),(915,3514711),(918,138548264091780),(925,1080944183911415920),(926,819735405523927094),(930,3416421),(931,3481957),(934,2941225),(936,316951037510582239310199111718),(937,3481959),(952,3481969),(955,227057339220018),(956,881506399244266231986032812052),(958,3456788386828252150479121295447848218536230916),(962,124524082295756912652320816),(966,126034354072493372836585513),(967,51177427936563469212387987541813526534),(970,1117012568181407864),(971,626470506108579840553397854364),(972,314468810017930061361778638892),(987,3837377681476385538089),(988,1139548160786202828),(1018,71335183677961894706446504),(1026,13134550210372683866153),(1028,109962438058089),(1032,247610980104290664207699984388),(1037,136905372393641),(1039,139102919237789),(1043,187473511129126),(1047,1612349146718289993),(1049,1612349146718314569),(1055,1144052859924390009),(1075,14497161351),(1084,1026940575633997924),(1089,981897982156210240),(1095,109963242954804),(1096,1842008535035191302),(1097,1080962875139153972),(1098,139104395632813),(1101,1144039663100477509),(1103,1116972980930379896),(1105,1144014365272825887),(1121,1080983771162443888),(1123,9150454357554480742416),(1125,9187559540726332858536),(1127,1144034165945630846),(1135,1080963974248079414),(1136,107901352276055761768742960),(1137,3383639),(1138,12654934849062871531528),(1139,3383607),(1140,28318010464902690997973752619012672195767316824068),(1144,8043492071200085131404),(1145,17114833132),(1146,3383679),(1148,139104932995301),(1149,14563606600),(1150,17114833084),(1151,136903694819497),(1152,51681744683028),(1153,2629941),(1154,1121515062927687752),(1157,4259615216468468461198438954293855456258932764),(1159,2941271),(1161,3416405),(1162,119309897105472),(1164,119307615404062),(1165,140204713017532),(1167,38387564029692099004981277),(1168,2435213428603421245444),(1169,16712081609),(1172,977380083239551028),(1173,1396146124410445839),(1174,132504104698025),(1175,16175005897),(1178,9335137996364538290345),(1179,3023207),(1180,139104396026044),(1181,16711876791),(1188,104465886945415),(1191,2040040),(1195,196819359965222),(1196,3416373),(1197,139104395829436),(1198,2793781),(1199,306275014788022292),(1200,3984965149814424109076),(1201,3837377684774584614932),(1202,139100503318685),(1203,104465886994601),(1205,14899937361),(1206,127554691555464),(1207,16980082797),(1211,103366241173637),(1212,576527279736979476),(1214,70376864907284),(1215,11342610577),(1216,3383655),(1218,9335137999664684245168),(1220,17114800344),(1221,140202229760159),(1222,139101174366365),(1224,11437553318590417354790),(1226,25703465030),(1227,3449161),(1228,1148557009711120606),(1232,2150183033198643116711202311913476),(1233,100617461989524),(1234,6494042136800291520647),(1235,76473118411324069437014148),(1236,1396149973036736550),(1238,2435217944298347732996),(1240,33249297417062336535273510),(1244,1974473),(1245,1026930679088717888),(1246,186923755470921),(1247,1026930678417629238),(1249,1950092727203282982),(1251,16175055053),(1252,869298644079460514),(1253,15200626079025269907526),(1254,1148538315596882077),(1256,89464680070542517336350758),(1257,99517749108884),(1258,3837251568591855321096),(1259,9335097462319832473764),(1260,14093889002891697963059),(1262,115759370103550851404333104),(1264,1212425),(1265,8412562066711552172180),(1266,17114456265),(1268,136905708339401),(1272,945894393560854487196217425982),(1273,27984953364),(1278,186923755315220),(1282,12544812900801583775764),(1283,12544812889798481444884),(1284,118759403962501),(1287,14497194185),(1294,1337629569448460326),(1295,1139548160853319868),(1298,104464276111455),(1299,124807187701924),(1301,500916914047738640329096488782097111679042),(1302,15906570445),(1304,99135754491495030840434705),(1307,1387144422915194909),(1310,11342610567),(1312,9335183005420965167266),(1314,16980566204),(1315,139105000005805),(1316,63477898354492282171850119130596819009),(1317,945894395626970900890638942302),(1318,262463237744544753136515039236),(1319,1080943079768596521),(1320,122058073039007),(1321,12953510063),(1322,140200686051509),(1324,1148557009710989502),(1327,1135039057156775977),(1329,1769567),(1333,1139536062668251304),(1334,22952001609),(1335,106115154362527),(1337,4722911454162846089248),(1342,16912924830),(1344,1139540463466348708),(1347,13577380161132121882672),(1348,762599174271048242202402865158),(1350,1769481),(1351,1769493),(1355,1612358493171130441),(1356,115463853331053361089617967),(1361,111225861422538290866487376),(1362,14093889002893576904751),(1365,1747458235386396716),(1373,1319590975911280644),(1374,1603340298196131876),(1375,108210298305247859372908582),(1379,1031423832416919700),(1384,1139516820879220884),(1388,16980082867),(1389,1139514071965794452),(1390,468429891482976276),(1394,13135613061535890161741),(1395,262470492037476332790507159556),(1400,9335137994715271078064),(1401,8892393620597372231855),(1404,9335137996365947805872),(1405,1603340298196131908),(1406,14093889002892771704891),(1408,140204713058533),(1410,1148557009375109293),(1412,130303739011220),(1415,9335183041156771053688),(1417,1139543212245352635),(1423,11400556238304780255240),(1424,15975452360722967052326),(1426,140204444549336),(1427,23958618180),(1430,99517748903973),(1431,6973648475517619568776),(1432,9076667379610442653865),(1437,118761148981407),(1438,986375739904491654),(1440,210564664803378),(1445,139105000104165),(1446,1396149973036736553),(1447,2039991),(1448,495230423574843420504071676036),(1452,2089209),(1453,14496702599),(1454,14093889002892973293630),(1455,6678478041342865866792),(1458,576527279736995913),(1461,67102983902949884914958470),(1464,229254953140297),(1468,227055929729062),(1469,11400664334043095466032),(1470,55530236444692),(1473,999903583163113607),(1475,67798375982450341819159346552366448702),(1477,1603343596999450660),(1478,186923352809492),(1479,130881457452301340566282278),(1480,1148557008569901229),(1481,16175054993),(1484,135802303979684),(1487,2039903),(1489,454914144798801961),(1493,1114133),(1494,1661888742619365449),(1495,4722938507100114632774),(1496,139104060186781),(1497,4722938507100114632777),(1498,1139543209829277853),(1501,118759873552517),(1502,487301963811341286000979146616945768546308),(1504,9335137996365948010660),(1510,14093889002892771729467),(1516,14905541226988472623148),(1518,61662153550823260205219972),(1520,2150158270166358740993775751208999),(1521,1612380483202383942),(1523,945894393597824541485775437862),(1525,1612345847780466735),(1527,13490094225),(1528,32039965719552235623956508),(1529,6896333734051585950770118976045076),(1561,1135012667871715449),(1570,7464520996142242140348623136358440),(1585,5131939913223915736634934755246108),(1593,1107991623487602860),(1594,262471398731795987425350795270),(1598,27716837426),(1599,11363487112520941248532),(1600,27716730953),(1601,66527433572425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd7c0b981ed02b1 0x294441488850fc6 0xfac2c8845c804b 0xe2402681650c16) (w 0x83c102820d0262 0x64c06581210216 0x28dc15e829b0532 0x1adc33886fb0ee2)) (q (w 0x1e2c3c487870dca 0x431283030b9a 0x1c3423b84af0036 0x1a14355866f0d52) (w 0x12ac25384190816 0xed41db83a30006 0x440708b6a8183 0xfac02d80f712da))) (q (q (w 0x1324228846308e2 0x30e528852b028a 0x416414813b1109 0xf3c02a80c311a6) (w 0x6d411a860e8187 0x20bc27d85ab00a2 0x4ea085c3cf0ada 0x48e4dd861f1042)) (q (w 0x204c44281450249 0x6a416a8a6f06d2 0x1e242e6860709f6 0x30c37986fb1302) (w 0x30e1e784a514a2 0x1dfc4c088f50215 0x48c06186230b9a 0xed45f8811f0182)))) (q (q (q (w 0xec400d82ad0002 0x129c20c86a90d0e 0x3c1d180030956 0xd94319410b8e0e) (w 0xaf414d80331342 0x1dfc35b8981146e 0x189418185cd0f16 0x1c0423b801b0006)) (q (w 0x2fc405183a30832 0x12ac20c810b0162 0xc253800f0746 0x3041d387f28147) (w 0x10642558bf10fd6 0x12bc40083a3094e 0x2a941c4410b8006 0x4c60c68bd90f32))) (q (q (w 0x28c0858919098d 0x3c00184af094a 0x48402d80b28147 0x1e240698bab0df6) (w 0xe8c00d85cd12f2 0x42e41882868167 0x9410480c31866 0xec400d82ad01ae)) (q (w 0x2cc31281230c46 0xc25380a3094a 0x960078707076a 0x30e0bc82931061) (w 0x5140618be302ad 0x4ec082883e8277 0x9423e87151302 0x188c3038123079e))))) (q (q (q (q (w 0x18041da80b30c4a 0x28c38383b1094a 0x9600184a7001e 0x25e43128623005d) (w 0x6c3838025012e 0x28c00184af094a 0x1894311803c804b 0x1bf405987f8805f)) (q (w 0x940178979019e 0x129c25784a50146 0x22012c00f0006 0x9ac43887b302ca) (w 0x1894060886b032a 0x941d884a50036 0x129c20c84ab17e2 0x26001800f0746))) (q (q (w 0x21c2017c80f00c9 0x124149808303ae 0x134038819f07d6 0x4844df804b0e7a) (w 0x12ac25383db0196 0x34c00783a30762 0x9842e687890df6 0x129400d80d70faa)) (q (w 0x18940048979019e 0x12bc3f88875005e 0x38c012880f0006 0x18940048979019e) (w 0x943f88875005e 0xef2004c003095e 0x16b414c80330262 0x1adc47a8a37057a)))) (q (q (q (w 0x17343c5877f0dca 0x6c31280c10606 0x1a9437486ad08ee 0xc25384ab0832) (w 0x10645f840258746 0xd7c1038398805f 0x20e4403883b14a2 0x10640128bf0807b)) (q (w 0xe8c00184ab094e 0x32c09080d4804b 0x4dc08880731082 0x34c06b87d104c2) (w 0xf4012847d019e 0x1e2448986fb1096 0x201c3f685d30f02 0x12ac00783a30012))) (q (q (w 0x425284af094e 0x332004c01b0006 0x1c443ee80dd0226 0x5ec09285b70e0e) (w 0x252416a896705b2 0xfb41fe400f83b2 0x2e1c031841501ee 0x1b9401c83450142)) (q (w 0x1bec3bf88f50f16 0xf637e85cd0f12 0x49415383cf001d 0x259c34c817b0406) (w 0x3e199834d05aa 0x2c443e856d18c5 0x105457283c307da 0x18445c385ab0822)))))) (q (q (q (q (q (w 0x16c038800f0c26 0xd24324803d01ee 0x18c431c86330c7a 0xf2402986fd05ce) (w 0x33c06980d701b2 0x23d437d847f0906 0x1e24489874511c6 0x42e687810efe)) (q (w 0xe4004801b0006 0x1264728482801f 0x12e41f810b0fcd 0xe9a024c3cf0091) (w 0x2c443e8711003e 0x3dc02d80710092 0x240678a3d0dfa 0x136001800f0c4a))) (q (q (w 0x2c41a9881d074d 0x1961e780638e0e 0x3c312804d1202 0x222007c0090006) (w 0x2ec409e842d1612 0x1c403a88650d9a 0x19243ea80f7007a 0x18c431c86330c7a)) (q (w 0x35c06c80531242 0x11fc24180cf01a6 0x1e043bf891311c6 0x6c00180010b9a) (w 0x3c43a80390012 0x1361e78900807b 0x263443587d501ae 0x2194438828d1372)))) (q (q (q (w 0xc01e86250c46 0x3c43a80090036 0xfdc1818a88801f 0xa6c202403d8746) (w 0xf4c31d86ad01e6 0xd14544830117b2 0x10641d1803d1216 0x238c241805311ea)) (q (w 0x1adc471848300ca 0xc2e6878b0efe 0xf600780090036 0x1ce13a814f0fc5) (w 0x8ba032c62500c9 0x20e5a5852b0ab6 0x18946198885140a 0x30c41440978c46))) (q (q (w 0x12e039804a8147 0x5141ce83570661 0x47c17b883f051a 0x15405182ed0096) (w 0x18041ed83b5012e 0x18c31186250762 0x19424187211226 0xab4001803d0c4a)) (q (w 0x3c23b80090036 0x1960048b64807b 0x22c44568bb50fb9 0x20c438407390fa) (w 0xf6c4df80650c46 0x21d400783b10006 0x1a243804097807a 0x134424f8beb036a))))) (q (q (q (q (w 0xf4c0188b5d17ce 0x14c1f9853110da 0x260447a84830792 0x188c2e6877f11c6) (w 0x4243819510e2 0xe8c1d880090006 0x21ac03c800f0832 0x21c2007c03d012e)) (q (w 0xf64328875176a 0x18c07b80a107f9 0x6431986391902 0x238c37e848300a6) (w 0x17343c5877f0dca 0x34c06780390012 0x3c1ec847d01b2 0x20c44240198036))) (q (q (w 0x154051804b1866 0x188c37e8073076a 0x33c06b80190c4a 0xf6423c847d0762) (w 0x6c00780030c02 0x33c64080e28033 0x242e689790efe 0x6f2025c00f0032)) (q (w 0x11f41298715042a 0xe7c1ce80d7040e 0x21c401e828d0faa 0x12c312862310ca) (w 0x3c00c880f10ea 0x3e004801b0006 0x21044dc8a4b108d 0x260441c800300ca)))) (q (q (q (w 0x3c2e9877f11ea 0x211a004c0090002 0x188c41d884b04ea 0x201c41c80090c4a) (w 0x260018001001e 0x32c205841507c5 0xf3c06280eb0c7a 0x1bec165800701e2)) (q (w 0x129c00485d30f12 0x29ca007c0030956 0xcfc54c892b015a 0x109c18080408033) (w 0x19c00c806d007b 0x105421086790c8e 0x2fc4319862d0c72 0xb2c003847f01b2))) (q (q (w 0x1e04489865b0dca 0xcfc361877f11ea 0x174c3c586b7146e 0x129c0778025052e) (w 0x3c400780eb0956 0x2400d80010006 0x25fc0388088804b 0xc8c584813d1756)) (q (w 0x22c43ee887d1762 0x35c5f886fd0822 0xcc5734041819e 0x10423f82b90832) (w 0x12ac00780eb004a 0x1c0788297094e 0x1e0448986b70596 0x6c00185d30f16))))))) (q (q (q (q (q (q (w 0x27445840258012 0x28f40388711003e 0x1bf43fc887d1756 0x10623f801f819e) (w 0x18cc34c834b170d 0x179c019820b0c7a 0x106454482b90097 0x3ac641804108ee)) (q (w 0xa5c0128483021e 0x1adc165800701e2 0x23d447187811226 0x174c3c580ef0efe) (w 0x96004801b0006 0xae415b84190095 0xb2c003829708fe 0xcfc00c803c8083))) (q (q (w 0x661658007052e 0x6455186fd00e5 0xee420e84130836 0x12ac065840b00ce) (w 0x1adc3728001094e 0x1dc43bf88f50cb6 0x1e2c36180ef0f0e 0x35c06784790006)) (q (w 0x18cc33c86390292 0x3c406c862d0c8e 0x11f406982cb000e 0x174c3c08913004a) (w 0x1f200cc01b0012 0x25fc584813d002a 0x22c45d88323013a 0x1bf43ee87f910fa)))) (q (q (q (w 0x43c1e78015819e 0x11f406b80190906 0x238c3c08913004a 0x6c2e980ef0efe) (w 0x3c11940198012 0x3e00c8001094a 0x104c20d81c31889 0x102c42584110772)) (q (w 0x34c06b81490196 0x3c23c847d0762 0x425284a70956 0xb2c00380f1055a) (w 0x1e1c3b887811226 0x2400d80030ba6 0x2eec36d400f8032 0x4e40868487014e))) (q (q (w 0x35c3e8884b0646 0x320c0208841019e 0x1e0448986b701e2 0x1dfc471848311ea) (w 0x3c087883b01d6 0x174c3c580ef0fda 0x4004801b0006 0x2c245ee40258032)) (q (w 0x2fbc5d88a0f1776 0xf64258323090e 0x35c1e787d11082 0x20ec012847d019e) (w 0x640078483021e 0x238c3c089130002 0x2400d85d30efe 0x18f420a840a801f))))) (q (q (q (q (w 0x1bec06580c507c6 0x135c40840198f12 0x11fc15c84190066 0x21044dc8846804b) (w 0x9406b80150083 0x1c07880010032 0x3bc48986b70596 0x12ac25386230c4a)) (q (w 0x3ac3c086030d8e 0xa5c00780030902 0x6c00485d30f16 0x1f4401e808c8033) (w 0x33c06b80151082 0x6423c847d0196 0x129425384ab01d6 0xb2c00380f10002))) (q (q (w 0x174c07787811226 0x188c31280090036 0x320c00ac003001e 0x1a640d989a88033) (w 0x1b1c12d86330c0a 0xadc01280330416 0xa5c00f847f0572 0x10448982cb000e)) (q (w 0x1e0407880010032 0x1e2c36180ef0d6e 0xc00786230c4a 0x6c07585d30efe) (w 0x26e442040198012 0xf3c00f80408037 0x54241801908fa 0x3bc00786250c46)))) (q (q (q (w 0x1e043bf891311c6 0x400180090ba6 0x1dfc4c0882e8007 0x262a285430b9a) (w 0x220446480351181 0x209400486250c46 0x3e0008003108a 0x5644082771191)) (q (w 0x1dfc47a860f067e 0x150c2a388250b9a 0x6431280148033 0x40018845104a) (w 0x43838844802b 0x54437800f1156 0x23a007c00310b6 0x260416d85450a86))) (q (q (w 0xc2e680158efe 0x232458288c08033 0x295411e88810c52 0x21bc2e482a10032) (w 0x3c466885b104a 0x33c563401f8006 0x9657d847f116a 0x9445583b10329)) (q (w 0x1b1c4c08295105e 0x1e043bf89130e8a 0x151c31485d31182 0x442285450a86) (w 0x13da012c00310b6 0x1dfc3638981059e 0x150c2a385cd0f02 0x94001801f0a8a)))))) (q (q (q (q (q (w 0x3e001800f0156 0x33c37e80091155 0x7e0018001108a 0x163a004c0090005) (w 0x65424388c112d6 0x1dc425285430a82 0xec442285cd0f0e 0x244c000801f08fe)) (q (w 0x2445585cd0f02 0x172446640018006 0x150c000860d0032 0x21bc14a877f11ea) (w 0x17343c086c7052e 0xc00785450a8e 0x174c63e877e8003 0xa7400a4009852e))) (q (q (w 0x23342e985c90f02 0x42a285470c4a 0xc007800910de 0x232413a88c0802b) (w 0x22040b888250c46 0x4004886f002a 0x202a000c003001e 0x27a2001c1791346)) (q (w 0x294410940098a72 0xa8406782c311ae 0xa844e980e10a96 0x2d3c42f400f819e) (w 0x3c5a787fe802b 0x12bc0678003002a 0x23fa007c4a50002 0x21c46b4019890a)))) (q (q (q (w 0x2d3c067800111b2 0x960678236803f 0x5200fc4a5003d 0x3e007801f0002) (w 0xed400ac9e10091 0x445d86fd115e 0x7e067800f0782 0x171c0018601046d)) (q (w 0x7e00f837d019e 0x2164241890f081d 0x21740ed852f111e 0x171c00780091036) (w 0x3e000801f10be 0xa844e9823d11b1 0x8f4012401f819e 0xa8400f85c713a6))) (q (q (w 0x7e1be80cf0002 0x218c0008b5910bd 0xc007801f004b 0x2b4446b400f819e) (w 0x8da00fc0cf110e 0x171c15089d318e6 0x18040678003003e 0xd619e885e803f)) (q (w 0x221a00fc0cf003e 0x222a01ec8d914aa 0x2cc44e44041847a 0x171c16189d30082) (w 0xd406782a1007a 0x33c001800f003e 0x2cb456e40038002 0x22ec15086fd115e))))) (q (q (q (q (w 0x2e62007c0010782 0x75200fc197165e 0x235c5228035857e 0x1ac4a481bb05b6) (w 0xa8407280df113e 0xc0078001105a 0x37c052889e801f 0x2d3c007403d81ca)) (q (w 0x1d4c3d18be6801f 0x281a020c7250e4e 0x103a024c859104e 0x223c42c8a070e2e) (w 0x76c42e88570a5e 0x942e3881b0012 0xc007800110be 0x26150803c8007))) (q (q (w 0x2543ca821312b5 0x11c414784b9096a 0x22ba007c82d1726 0x12e43ca40258e0e) (w 0x12e25c80be807b 0x244c078810308fd 0xe3436e86df03fe 0x10942644053867e)) (q (w 0x17b425d87b90bee 0x19ac11f805880ab 0x196c0ff8771015e 0x11fc38e87150e32) (w 0x4b418282fd025e 0x128422b827300a6 0x14ec0f24053893e 0x16610982bf04f2)))) (q (q (q (w 0xde2031c2790499 0x2dc260846b0116 0x24c02c8063017a 0x15406f80e5113e) (w 0x1d4007897f01fe 0x16638380b9105a 0x39415f89a5113d 0x2cf2031c0f701be)) (q (w 0x7740ba4065822a 0x37c03282c50f2a 0x1c4035889f054a 0x20b4109827b00c6) (w 0x15843ca406391ae 0x18c2fd85ff0bde 0x2362031c8d70096 0x18c468805500a6))) (q (q (w 0xed402c87c502ca 0x2e438387e5115e 0x235c2698873000e 0x18a029c00106fa) (w 0x1f12007c8d7001e 0x15402c88d9013e 0x3c468802506fa 0x944de87190ee2)) (q (w 0x14c00088d709a6 0x16625e879480a7 0x14c031c0ef0ffd 0x9da029c00110e6) (w 0x235c0298887105a 0x40a029c0030002 0x1c444f4065894e 0x139a033ca3d01ee)))))))) (q (q (q (q (q (q (q (w 0x492036c55b0a56 0x111c0ae40738ace 0x26408e803507ae 0xb0203ac2130372) (w 0x227c035807515b2 0x20b4383806701ca 0x49203ac19d0bbe 0x403a407d93ae)) (q (w 0x22ec46b80ef0ffe 0xc000887300a6 0xf94513807c8007 0x7840f282430426) (w 0x1f603580fe80a7 0x1cb2043c5350bc1 0x3ec06f80e500fa 0x17da03ec0030912))) (q (q (w 0xfa2045c7b9145a 0x2361da83cf151a 0x88c047c5b30115 0x25624480870127) (w 0x197204bc6e50ee9 0xfa44de8129004e 0x238c37d871b0906 0x3ac07887430e92)) (q (w 0x13441e78add09ba 0x2c9c26e4027876a 0x1f404a80028133 0x6744b68052812b) (w 0x1ac1d789a680a7 0x6742ef805300e2 0x1f400180950a5e 0x22a001c0030032)))) (q (q (q (w 0x88c2f085b30a5e 0x114214407d810e 0x16e416284e909ce 0x14bc0ce85db0b6a) (w 0x2565a08afc808b 0x1f204fc00310c1 0x217c04f807d8912 0x1e52001c0010006)) (q (w 0xac23f409f939a 0x1d4c3d189f08057 0x15d424187250e4e 0xfe2050c3d30956) (w 0x2582004c82d0012 0x3b44578c750196 0xf1c268819501d2 0x2d2c2a785611176))) (q (q (w 0x22543ff8a410bee 0x189c05088d1001e 0x221c24f800911b2 0x259437382770fca) (w 0x28e000882d11ae 0x60426883b50131 0xa841e082c51176 0x22ec1da847a8133)) (q (w 0xd43ff8085095e 0x1ac16d801f02ae 0x37c44f89490376 0x20b41e78099019e) (w 0x9400086e70542 0x28c46b800911b2 0x2601c800110e6 0x2d3c4388489010d))))) (q (q (q (q (w 0x189c5a78876803f 0x203c0638864806b 0x7c5ac8035169e 0x259c06f81d0803f) (w 0x252446b86e7113e 0x21cc41680090666 0x260018001003e 0x1ffa00fc0df113d)) (q (w 0x3e00080ef001e 0x1b4038806b075d 0x6742ef852b00a6 0x3bc02a87fe806b) (w 0x14c03a806280a7 0x234431388d90002 0x3e00088d7001e 0x235c0078277110d))) (q (q (w 0x441680090006 0x3e25f80588007 0x11fc38c86f90119 0x9c0c082c5019e) (w 0x22f41658007076a 0x1142ee85b91162 0xc00480190912 0x2184001c00300fa)) (q (w 0x403e885e8013 0x2c92001c0030012 0x159c0954009890a 0x1372022c5f90732) (w 0x1d14363847f0562 0x446b40559226 0x1ae067833c80b3 0x19e416826100cd)))) (q (q (q (w 0xfa2038ca250905 0x10fa03ac05b0196 0x1e8c52540858b56 0x21e39287270ea6) (w 0x132408884630f29 0x2364e3882d026e 0x20ca04cc4b30f29 0x16c4ea40a38ada)) (q (w 0x122419e80ff019e 0x14bc30f83cf014b 0x16400c88b1129e 0x1661ea830a8033) (w 0x2922053c4430269 0x15b41e7898111ea 0xf3c04384828157 0xfa2043c8d111b2))) (q (q (w 0x1b0c37c88e90052 0x1c7438c830105f6 0xa5c4af847f0aba 0x129c2f28bb2815b) (w 0x3c407580ad0196 0x2be19f83cf0142 0x2c61e483b11201 0xae404d803308fd)) (q (w 0xe22019c9591226 0x1154205409b8c86 0x1bdc2c740b39122 0x11e420f841507c6) (w 0x3c444880cb0816 0xc06983cf0ada 0x2de48984a70956 0x11fc23e83b317e1)))))) (q (q (q (q (q (w 0x129c2558913016e 0xf8c05980ac816f 0x3ac07884810196 0x12ac25380b70dea) (w 0x26545ae40ad8006 0x64a059c33f079e 0x2de15b82b90602 0xbe23f802f08f9)) (q (w 0x236425780670ffd 0x19e252882d05a6 0x2e64b185af0575 0x234205ec8fb098d) (w 0x2344c088d90146 0xf8c3ff86f302c6 0x1324439845101de 0x1f944578067076a))) (q (q (w 0x20b406780d700fe 0x19e24084a50002 0x28e23f895d0171 0x132447d845107c5) (w 0x11fc38c86f9098e 0x2e41da80bc8173 0x64001848100ce 0x283a033c4a50002)) (q (w 0x2ca05fc8af11f6 0x19c00a40b38c4e 0x1fc45783b5019e 0x3d443940158002) (w 0x20b40b187ff01de 0x1361da804c8183 0x1e52061c001004a 0x30a062cb3b096a)))) (q (q (q (w 0x21ca00ac01500ce 0x30e3ff806781de 0x221c063c09d074e 0x2d2c2348b0e819b) (w 0xecc51540d58096 0x15b4379876b07c6 0x35446886270156 0x22ec44e84c908a2)) (q (w 0x129c3ff800111b2 0x129446c84ab095e 0x2ae0008707115e 0x2ec52c81f7053d) (w 0x129441685ed0b92 0x120400088730156 0x234431380ac8157 0x22bc060808d11b2))) (q (q (w 0x33c06b807f0fca 0x3bc3ff84a5113a 0xc00c80150156 0x17b452340ad8002) (w 0x12ac04188d904aa 0x1ad438d8b8d0196 0xedc31c8683016e 0x2b405c83b1017a)) (q (w 0x3bc07880eb0ffe 0x129424080ab052e 0x20b444e80030382 0x400c80151176) (w 0x2d2c2dd806c8157 0x23443138086815b 0x664172408791b2 0x2de2ad85f7015a))))) (q (q (q (q (w 0x2dc30080870049 0x2ea012c001105a 0x9446c85ed148e 0x96000882d10e6) (w 0x2d2c2d485f10421 0x20b4295855b01aa 0x1fc05988ae810f 0x5445d80ab004a)) (q (w 0x31203fc0010032 0x22bc47d80bd017e 0x189c03f80ae8167 0x2cc44e808711a2) (w 0x2ac01280ef0ffe 0x6400180151176 0x89c12a40038002 0x17b425d88fd0bee))) (q (q (w 0x1ffc043800311b2 0x20b4055802501de 0x400c80151176 0x44168019019a) (w 0x16dc2bf809e8007 0x5ac1ba861b0c3a 0x20b42fb85fb0aca 0x159400740158bda)) (q (w 0x3e2f680150bee 0x17bc231846905bd 0x2d2c05687970106 0xefc11785f6802b) (w 0x122426540258aca 0x2ebc042848280ff 0xf9a042c56d079e 0x1563a280550bc6)))) (q (q (q (w 0x66001807d0031 0x15626883b500a9 0x1b60bc806d1051 0x27e1e783b50149) (w 0x16c2052ca450445 0xae435780ab9302 0x2b614b81890c6a 0x22a057c1870ef9)) (q (w 0x210405cc9230a9a 0x172c47d85dd0b66 0x8140c388e8817b 0x2d340e781cd068e) (w 0x3fc35d868f00b6 0xa5c07580f10066 0x23ec01c80ad035e 0x172c47d80bd151e))) (q (q (w 0x9645a840c180fa 0xc8418983230402 0xdc3f68045018b 0x201c07780ff067a) (w 0x210c11185b30912 0x27e1ed82ad013e 0x238c4c0816d0905 0xbe405240cd91ce)) (q (w 0x1abc03580dd856e 0x3041e7809f019a 0xad204fc29700fa 0x2d341a380af0cb2) (w 0xa5c36186950d6e 0x71c38d802a8183 0xae40e581cd0d6a 0x1a3c5a68347015e))))))) (q (q (q (q (q (q (w 0xa5c01c80330d76 0x3ac015c0ad035e 0xf3c233887c8067 0x1ca425a84831106) (w 0x129407780c10fe6 0x1224263816f099a 0x364069862d0d92 0x20ec01c80f101ae)) (q (w 0x220a056c07d013e 0x46c263816f096a 0x1abc3f982b705f2 0xac1e780cd01de) (w 0x3c4056848901d6 0x1f414b809f1076 0x27e0c48adc8057 0x176c24585c710d5))) (q (q (w 0x149c43840ad8bc2 0x1b342fd40af90da 0x88c060c5b30b8e 0x22a071c02b01ae) (w 0x171c43589230a5a 0x23ec05685dd0b66 0xcbc06e40e58b96 0x1ca439286b70ea6)) (q (w 0x1ec06281f481bb 0xdc07f87f10022 0x37424184af067a 0x2bc060856d023e) (w 0x27c244894f0446 0xf6c1568839101e 0x38c5a780e5079e 0x2192008c02b00fa)))) (q (q (q (w 0x460158011169e 0x1d2c3a186950155 0xa5c268818909b6 0x1ee5c880b48057) (w 0x8741cc812b009d 0x21dc191898d0bf2 0x17142e388350fd2 0x2ae06b82230b66)) (q (w 0x22fc2fb854f0055 0x21dc24585e10a5a 0x17142e3884d1166 0x28a05ac2230b66) (w 0x1c2051c3b50312 0x1abc1ce88e3048e 0xc8410382b70256 0x3bc401804505f2))) (q (q (w 0xf3c04f8297117e 0x171c426883510ee 0x2d411185b30b8a 0x116008807d0156) (w 0x17b430c844b14b1 0x2ae245898880e3 0x440228b591115 0x11647d85dc8023)) (q (w 0x24a405c40b58b96 0x16cc2fd831d10ae 0x2d600885cb016a 0xf6c42c86b90f6d) (w 0x3fc06287ee8173 0x253c2eb80ef006e 0x29418e880b109e 0xf6c19e82230b8e))))) (q (q (q (q (w 0x296008807d016a 0x2d6245854d0125 0x3fc25584a700e9 0x3ac37d87270906) (w 0x5a4244875501e2 0x222c43283cf0ada 0x21f411185c50b8e 0x21441e68885016a)) (q (w 0x1f400880a51076 0xe8c06540118072 0x283c02184c680eb 0x1f629689e88087) (w 0x22d4052c3b512c1 0x13dc16886148183 0x131a062c74f0f3a 0x20bc25288ab090a))) (q (q (w 0x151c0aa874f018a 0x902062c5450a86 0xc74244827709c6 0x233443780c510b6) (w 0x220411185c50b8e 0x21aa008c011104a 0x12242ec40c5890a 0x4427e894e8197)) (q (w 0x37610e85fe8023 0x20b41cc839f0046 0x9d403340e38002 0x39605987ff105a) (w 0xefc16f84610b51 0x139c27285ef04e2 0x1fb4077883881d3 0x146c5e0882081e7)))) (q (q (q (w 0x13f40bc817f100e 0x25b416681e281eb 0x2c4c2dd80e881ef 0x25b2074c55b143e) (w 0x16c2082c81d00f2 0x62435f862f0ea6 0x2cc3ff410b852e 0x43e439810d81de)) (q (w 0x38e08680e310e5 0x141446880e91175 0x44627e882d0a16 0x38c08880c71091) (w 0x31e00888af105a 0x201c42380e91085 0xe9c43840e39082 0x27449687fd01de))) (q (q (w 0x427e80e3020a 0x428785070a02 0x3c401940c7818e 0xcc52988728067) (w 0x2314001884901ae 0x43413e88728067 0x20b4103803311b2 0xc7442f83230fca)) (q (w 0x2342019c011018e 0xe72071c50b01ca 0xb3403c80f70496 0x22bc41680e31092) (w 0x81c189803309fa 0xce00880c7105a 0x38e4208af91085 0x1e407b824f0429)))))) (q (q (q (q (q (w 0x3bc1d3886a81cb 0x38c04e80e50ff2 0x38e00084fd04e2 0x1ff40db80ef11bd) (w 0x211c03c809d01ee 0xc4c10380e3115a 0x201a03cc00109fa 0x13f40638079020a)) (q (w 0x428085070a1e 0x8c06140338066 0x374011c82d0256 0x1e60088399073e) (w 0x1bcc52980cd10e5 0x2344030845707d6 0x8c1ce827f118e 0xada011c511079e))) (q (q (w 0xa5c03081cf0d62 0x21cc12b88c7035e 0x236403d827d073a 0x144405188bb0046) (w 0x8e42f80d7105a 0x22ec46882531309 0x13f42818509073a 0x8c4248003059a)) (q (w 0xc8c18e82070fca 0x1e417c83210626 0x4441688c50066 0x8c28680008047) (w 0x25bc3bc40238066 0x2342019c9590e8a 0x11b4578407989fe 0x70407a882880f7)))) (q (q (q (w 0x74388409d8a42 0x200bc021002e 0x147404f401d8a02 0x30e28188ba8147) (w 0x24ba063c50911a1 0x336011887d122a 0x406685071109 0x14340118011110e)) (q (w 0x8c00888870002 0xabc015886a8023 0x246c2a785630b32 0x14cc40e88a91166) (w 0x1214459402389fa 0x171c47d85d8819b 0x12d42b088ce81bb 0x200c0f785f90972))) (q (q (w 0x3342ec80ef0b66 0x2c92071c58510ee 0x37407180e58912 0x14cc00440238046) (w 0x26011885710c6 0x8e19f810b1699 0x32a06ec8a910d6 0x3a629980e3948a)) (q (w 0x240088b4f01ba 0x2407488568013 0x3a628283dc8013 0x17dc359854f0e8e) (w 0x11207ac189057a 0x18bc0e540458b8e 0xad41e286b304c6 0x6bc08580d901e2))))) (q (q (q (q (w 0x233443b80f5052e 0x442ec8b250b66 0x3342828189000e 0x33606585c5117e) (w 0x35c3fc81630fb9 0x21ac2f680f501de 0x14cc40e88a91166 0x372066c2f9019a)) (q (w 0x4402280cd1372 0x26e442b40098012 0x26e445740098012 0x1fd450f40098012) (w 0x149c2ad85b30b6a 0x24065c5270196 0x11c10b84e6819b 0xa4447d817681bb))) (q (q (w 0x287c2c182190896 0x92458080dd0b76 0x156c03d846d0b42 0x441be88af0a52) (w 0x2600d8009019a 0x16bc14d82991779 0x18420a845c8037 0x1edc1f483e307de)) (q (w 0x22443898737079e 0x5bc09940cd8152 0x17fc2ce84cc81ef 0x332071c0e30912) (w 0x38c17c878d0dea 0x147404f83b501ae 0x245a780070b0a 0xee2e2803a800f)))) (q (q (q (w 0x1b043938a630905 0xcfc24483cf169a 0x1c436803b117e 0x1e0048011169e) (w 0x1d143168aab09b1 0x1d3c07880eb0942 0x62c0248957135a 0x9c26881af030a)) (q (w 0x14745a7884f0172 0x216c42988590d72 0x241ed8585000e 0x129403f40078196) (w 0x1c841f1848308a2 0x140c1e780550dea 0x210a013c837076a 0x2400380270196))) (q (q (w 0x120c24c83e2800f 0x1d0c3a488e30df6 0x14741da83cf100a 0x9c49c88ba804f) (w 0x120c5f9847c8077 0x1abc35a88e30e36 0x1261d883b301fa 0x1adc02acc7f0f1d)) (q (w 0x11fc4ea871d00ba 0x1e52024c0110092 0x23c406a804b085e 0x2a040d28013007e) (w 0x4e5a585ef0ab6 0x1294257808d0ffd 0x117201fc3cf0906 0x1054389873707de))))))))) (q (q (q (q (q (q (q (q (w 0xfa41f1889100c2 0x244c37c84790152 0xec401f87210e4a 0xf3c02480cf0026) (w 0x23642dd804709fa 0x5ac5808b4b0456 0x23142c2811f0652 0x22ec2ad882d113a)) (q (w 0x212401d82f9004e 0x4e004800710be 0x13e44ea805f1499 0x1d3c2d7829b0532) (w 0x13f44f9855d079e 0x87c54084e70762 0x16ec2f8832b0406 0x2274462837d1696))) (q (q (w 0x9c45d855b0022 0x1f9406b803b05f2 0x1c424801310be 0x122c49d40078012) (w 0x2b2004c8ad10e2 0x1642009c93b1196 0x4c43b40278eda 0x17b446a85170056)) (q (w 0x4e2ff85fb0a9e 0x3d2011c0230011 0xae2f688fd05f2 0x154c526403b91aa) (w 0xa6c14c89d101d2 0x178c3bb862f0e8e 0xaf407a86af0d66 0x258c1dd801305f2)))) (q (q (q (w 0x62445288cd09a2 0xac008803b0a2e 0x17b450787b88027 0x4c45488bf090a) (w 0xae01180108027 0x17fc019854f004d 0x2af402c40278a2e 0x1d1c14d840f05e6)) (q (w 0x1acc28a898111ea 0x3d415e85e30d5e 0xeec1dc802705f2 0x13442b689630746) (w 0x189c28b826f0312 0x4e009802b0022 0x2cec50784b510f1 0x2d3c4364027898e))) (q (q (w 0x9e01387fb01de 0x1c00988a9090a 0xae2c086928027 0x22cc0458a0f01ed) (w 0x1ee4507853c8067 0x1c01985ed164a 0x23845c5403391f6 0x178c14c80948077)) (q (w 0x154c2fb8a4d17b2 0x18e401d85410a9e 0x13442b689b10362 0x8c13785170c4e) (w 0x22a2011c0390312 0x1c0198023004e 0x23ec06980d90022 0x12d406d40138026))))) (q (q (q (q (w 0x8e2638a0f02de 0x3bc013cb4f1071 0x210424280230fda 0x18e422040138026) (w 0xae414d81068067 0x1ca01fc68d0d5e 0x171c03e40498be2 0x15942fb404b90ee)) (q (w 0x233c25a804e80b3 0x14b4012816f098e 0x5a012c8b30096 0x1640b784c70966) (w 0x17b42e285d90a5a 0x5e00988fb004a 0x962fb85bb008d 0xe2463f83430f1d))) (q (q (w 0xf540208482808f 0x230a020c50b0362 0x1ff459d84c7096a 0x16cc00480ef00b2) (w 0x1fc2004c52d0bb2 0x114425a82251146 0x131c0b784cd01ce 0x1804285856d00b2)) (q (w 0x2d72025c62704de 0x12c19f8b4d0d7a 0x14b42ec85c70b66 0x2453180110c4e) (w 0x171c01180f28013 0x2629680090bb2 0x114419f84a50449 0x142c2b6886b098e)))) (q (q (q (w 0x9bc3138b4f099a 0x23ec0048841115a 0x5c00980070022 0x164420b85248013) (w 0x2ac4314013801a 0x2c8200bc00910ae 0x184c3a887a50b5e 0x2d3c427833f035e)) (q (w 0x20dc28580110c4e 0x12bc02187ee8047 0x5c44984850046 0x24003885d10ae) (w 0x5e35b8c7e8013 0x5ac2fd80490bfd 0xadc07580328047 0x2d3c43b829701e2))) (q (q (w 0x1adc489847f076e 0x4424187290e42 0xce1e788cd114a 0x15bc0d6875309f5) (w 0x148c24180330e4a 0xce46a8b9f079e 0x1ca407c8695037d 0x131c0d784a50906)) (q (w 0x33c2448b4f10ee 0x148c13783cf0066 0x73a019c01111aa 0xbe43c7805d0362) (w 0x31fc01185fb0456 0x10e39486950d6e 0xaaa024c53d01c9 0x13842598021075a)))))) (q (q (q (q (q (w 0x2c94005816f06ee 0x17dc2e28489169e 0x17b402c85fb062e 0x441ed837d0092) (w 0x28dc1db801a8017 0x1adc4f9875318fe 0x6e39487210e4a 0xa7a010c0710055)) (q (w 0x1ca43618b4d101e 0xccc5a783cf0906 0x862e285ed0042 0xdf401081fd11f9) (w 0x110c03f40218022 0x842528999026a 0x2e2e285ed0016 0x12ec4c580a71331))) (q (q (w 0x2e00580328043 0x20e407780210fd9 0x17142f68489169e 0x4a005c00b109a) (w 0x1c6435b877118fe 0xbc009c26f0e3a 0xe22010c4ab094e 0x1c7400986e50c16)) (q (w 0x2a1a015c62704de 0xce2a18545175a 0x12631385230109 0xa5c0d78b210e51) (w 0x1294024887114da 0x442448b4f098e 0x12e53180848093 0x272a024c0490015)))) (q (q (q (w 0x13e1e5845303fe 0x189c28484890095 0x440058049108e 0x14945ec809a8017) (w 0x5c3ba40498d5a 0x5e13785950092 0x1e12024c0970711 0x12e22981ff0ae2)) (q (w 0x218a02cc45507c5 0x1c004800b16b2 0x1ce24484cc80bb 0x11440b489370019) (w 0x223c5a78073109e 0x148c02e86271126 0xf6c005885d106e 0x2600380110012))) (q (q (w 0x131c05f89e50131 0x2446c88af11f6 0x17615986528017 0x2f82039cb7b0579) (w 0x23d420782f3179a 0x15441dd803f1302 0xec4b181b10aa6 0x23140c484d11362)) (q (w 0x44313826f113a 0x15b4424850b10be 0x2c003800911a2 0x4431380208077) (w 0xbcc1e980128043 0x1c5447188f50906 0xfe2b6850b0c4e 0x128c2ac89dd05e5))))) (q (q (q (q (w 0x2f6431b87050eb2 0x73a03ec6270686 0x1d6402d8637035a 0x16441e4855907e2) (w 0x1a5439187710906 0x1e943cf87a108a2 0x106403e8b5d044a 0xfc23f847d0762)) (q (w 0xc0c18082fb0042 0x142c008862704de 0xc4241407d8ada 0x11a018c8e311ea) (w 0x106401886dd0d5e 0x10401f847f08fa 0x44313826f0042 0x2682018c56d0a16))) (q (q (w 0x11e0508073030e 0x5941f880770f89 0x341c883c908a2 0x238c3b886df0906) (w 0x15435786b312b2 0x106424f80470686 0xfc23f847d0762 0x9bc44e88c50082)) (q (w 0x142c0088627115e 0x25ac00b403f8ada 0x4c23f847d0832 0xfc25284ab094e) (w 0xec47d807d0062 0x2274462850b0ada 0x189c457885f1092 0x1c00488d10016)))) (q (q (q (w 0x23ec07d400b8022 0x2362005c00b019e 0xc6004801383d6 0xa7c30d80710131) (w 0x23f42fb81fd0aca 0x15201dc5ed105a 0x3b40a383871206 0x8ac53687ff02a2)) (q (w 0x440408043001e 0x22ec416889d118a 0xea007c5ed0146 0x17da01dc37d0b92) (w 0x21cc07787ff0636 0x6c53684a50076 0xf3c009800f0fca 0x227446288d90bda))) (q (q (w 0x2344291826f105a 0x212405188bb000e 0x24005801110be 0xe3c5188166801f) (w 0x1be433d83b308aa 0x1c6422087990dca 0xbc2b9860b0e3a 0x12c25784a70042)) (q (w 0xbec18083030c4e 0x4413785230146 0x217c44e88c5010a 0x189c424800b0a46) (w 0x1c00488d1001e 0x14941c140138022 0x1cc1c481830dc6 0x2c7c63f401b84de))))))) (q (q (q (q (q (q (w 0xf8400d8bd90306 0x11fc1d986ad002e 0x15b404284a70056 0x3c313804b0026) (w 0x217c44e88c50146 0x2c291801104de 0x1c00488d11092 0x1745268a1c801f)) (q (w 0xbec01883cf0ada 0x9bc44e88c50602 0x212400585230022 0x34c06c800711a2) (w 0x4e004885f001e 0x23cc40285651175 0x29b43ca87210e8a 0x296403884a50966))) (q (q (w 0x172447e832903ce 0x1f944688523105a 0x58c3ff401781ae 0x236400b887301de) (w 0x2c424882d000e 0x217c00780d70fca 0x60c34e40178012 0x276431c8573056a)) (q (w 0x256407683490c26 0xe2436e86df11ea 0x189c13784af068a 0x860bf806c8037) (w 0xdb2015c5090109 0xed45d1402f8976 0x1c540e28b788063 0x226c4fe8b7d13aa)))) (q (q (q (w 0x14441e783db117e 0x24142c280928077 0x22cc2a688b30916 0x1a5454681ce807f) (w 0x10e07788768083 0x5bc26385650211 0x16cc02188030bee 0xfc01d82230912)) (q (w 0xee5a78b59109a 0x29aa01fc82713f9 0x248c0474043864e 0x21ac06282230a9a) (w 0x1e942d789c2808f 0x1562b68b5d0ea2 0x1a4202ec9230169 0x16c036c16504da))) (q (q (w 0x1c445ad80ff0f76 0x28240d382c501be 0x29143ee82f9064a 0x23ec2ee80430b72) (w 0x23e445481af0a0a 0x1740088047067e 0x1c6004803b008a 0x138c00682f90091)) (q (w 0x1784265853d08a2 0x15b402a88fb094a 0x9bc19f81af0a16 0x4403888ad0c4e) (w 0x2401d8045008e 0x2752022c0bd00ba 0xfa023c3db137e 0x2bc0238b7d038a))))) (q (q (q (q (w 0xf3c27e858511f2 0x189c531802a808f 0x12242f0804710e2 0x2b9a023c011169e) (w 0x2642024c45500be 0x29426f85af038a 0x17c31e840b082e 0x14741da89d507c6)) (q (w 0x1d1c37c871d0d86 0xfa02ac9fd0e32 0xf3c02a405d835e 0x2bec53684a70956) (w 0x238c3a380eb01e2 0xed44fe87150e32 0x1b43de40558022 0x16c06f870916b6))) (q (q (w 0x6bc07f80fb1412 0xbe427e80550fbe 0x10c2dc8a450bc2 0xcfc01c82230912) (w 0x23e4021c0470022 0x29b4020872880ab 0x189c0154041835e 0xce01988c080b7)) (q (w 0x3c4019807508fd 0xe2436f891301d6 0x3fc03a81168067 0xf3c07880eb09f6) (w 0x189c30388c1035e 0x10425384ab0066 0x37c39d4041867e 0x293c0378b5b01f6)))) (q (q (q (w 0x13f417c804104de 0x10c24485e109c6 0x106008804700aa 0x2aec0c84027804e) (w 0xa4052820f01d6 0xed45be84d113aa 0x2d7a014c0f1079e 0x282407d87af00d2)) (q (w 0x129c019827301fe 0x211c17c86270056 0xa442188f909c6 0x17842dc84fd0142) (w 0x9c19f84890446 0xec0228041107a 0x260088009055a 0x13f429c88ab0031))) (q (q (w 0x9c47d85e0804f 0x151406040278012 0x13f429780190a82 0x260048027129e) (w 0xa00cc4b50079 0x2446280278a06 0xc28180b28053 0xce00488c5001e)) (q (w 0x2ca01dc509115d 0x22ec04388d10a12 0x231400780030066 0x2c40ca40338012) (w 0x22bc03c803d865a 0x23140078003009a 0xcc3ff88d9095e 0xec404140418012)))))) (q (q (q (q (q (w 0x29b4390891308fe 0x3c257803d115e 0x1ffc46c80411176 0x22ba01ec0090066) (w 0x234431387070056 0x4446c84af007a 0x2401987ff001e 0x11b449a80ba807b)) (q (w 0x10428188ae8083 0x13f44168b011176 0x1c1c01d404190e6 0xf4077804111a2) (w 0x3c01980030ffe 0x17f2007c009118a 0x29aa019c3b1045e 0x12bc3ff8a510426))) (q (q (w 0x238c0148a6d094a 0x20b426989fd0e2a 0x22bc43988d9001e 0x2d2a014c0091372) (w 0x32445d403b9482 0x21cc007882d0052 0x142400140298012 0xa402d88d0807b)) (q (w 0xa6457801111b2 0x3ec01b8867003d 0x7e004800f090e 0x22ba014c0090052) (w 0x3845c1403796fa 0x227c01b88bb0342 0xb0c4bb818101be 0x1ffc52882130582)))) (q (q (q (w 0x7c01484a5095e 0x3c41688730542 0x43400fc00911b2 0x1c52014c00907b6) (w 0x7a01bc71d171e 0x2401488af00ba 0x10401388488083 0x2401488af118a)) (q (w 0x11f424f8074804f 0x28401b80eb08fe 0xf3c28881af01e2 0xd408c88490fca) (w 0x3c46280271176 0x2364008801f067e 0x244688029115e 0x1be402c840a804f))) (q (q (w 0x11fc02f87190c7a 0x3c4240807513aa 0xac253852301d6 0x12c00f889d118a) (w 0x148c008862704de 0x236401488af004e 0x1241f4401f8012 0x2122020c52307c6)) (q (w 0x2314013801f007a 0x7e0048029115e 0x20b447e81f9055d 0x12ec02b4027960a) (w 0x7c013810e8053 0x244688009001e 0x255c58088ba807b 0x6bc53687250ea6))))) (q (q (q (q (w 0x3c00f802710e6 0x8c450f40438012 0xfc07788bb0ffe 0xf402184a5035e) (w 0x9c43985ed105a 0x24007801f11a2 0xf401a80c2804f 0x234401388490006)) (q (w 0x9e0078009118a 0x3c004882d0285 0x5343ff403d803e 0x20b401e887301de) (w 0x161400f800f0012 0x2840d54009804e 0x7e093838e801f 0x2b6a013c82d05c5))) (q (q (w 0x1b7a01ec32713c6 0xfe00f81ab16e2 0x22020c0750081 0x1d3c54b404380d6) (w 0x14741da88d10f1a 0x2c0098017000e 0x22ec021885f1092 0x33c01e400b8086)) (q (w 0xa201ec00b0012 0x18c0058043105a 0x20b4005834f10e6 0x14c43940298086) (w 0xa4416800b069e 0x3c01840298086 0xce4439833f01e2 0x2c44e88c5019e)))) (q (q (q (w 0xa446c80110fca 0xf447d88490a3a 0x3e02188bb0012 0x2cc3ff835100cd) (w 0x131c23480188063 0xa840804045899a 0x1143ff80ef10e6 0x2400580cf001e)) (q (w 0x3c401f400f8086 0xce4439403f867e 0x2314067804f007e 0x1f9400588bb113a) (w 0x23643138009007a 0x44021884904de 0x22bc47d8030807b 0xa400788d1007a))) (q (q (w 0x24021800b019e 0x3e00c84c88017 0x6625d81531235 0x20b415089d30075) (w 0x1b0c3a98abe8053 0x29b2018c7290e4a 0x3c401b803100ca 0x21cc19f81af0142)) (q (w 0xf3c00c88d90052 0x156c08c87e50a22 0x231400480cf000e 0x2c424882d113a) (w 0x6602180b30022 0x260427d80510121 0x26c006833f0ed6 0x132401284510a9e)))))))) (q (q (q (q (w 0x15b401184a503ee 0x14fc3f2802b079e 0x35c06980d90c4e 0x2442f8013002e) (w 0xf6c09f800b105a 0x2344291801104de 0x10c05988490032 0x10c416802e801b)) (q (w 0x11943ca40258016 0x68c2b28089001e 0x7dc56d85ff027a 0x20b40118327103e) (w 0x2944252802a801f 0x20b415082c30426 0xbe2f281028057 0x184425384810081))) (q (q (w 0x244c4cb80f1005e 0x1b7436f86e111ea 0xac439833f003e 0x12c00787e501a2) (w 0x3401288d90c4e 0x64468826f0a46 0x2406780b30022 0x10c424889d118a)) (q (w 0x6c468400d8016 0x440098017000e 0x34c424889d118a 0x10c42f800901b2) (w 0x1e021800d0ffe 0x24067802900cd 0x10c00687ff0016 0x9c033400b800e)))) (q (q (q (w 0x343ff8009019e 0x247a007c043000e 0x259416187e505f2 0x236407788730542) (w 0x2c468826f001e 0x212400480cf0022 0x1c021800d0ffe 0x2e04380c2800f)) (q (w 0x20b428180b71175 0x22ba006c6fd115e 0x21cc03186fd0016 0x1c4628003001a) (w 0x31c0218009019e 0x2406786fd115e 0x10c46280070006 0x143c28088428007))) (q (w 0x13f4019897c800f 0x211a004c0030002 0x2005c5070a1e 0x2132003c003000e) (w 0x274403400d8a1e 0x1f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,991336),(1,2072696),(2,138553096519884),(3,16980410536),(4,9335115476715791450132),(5,131952670613609),(6,1144006672785547369),(7,1139503075641204841),(8,2072640),(10,76473450452698703169134748),(14,991333),(16,1139536611148849264),(17,1139536611484385437),(22,138553096544457),(26,1139543212245295273),(28,67),(61,1139543212245459120),(91,9335137994713593094306),(110,71335183677961894102442152),(146,102266259734690),(180,13208364209914352427049),(265,1139514621721690274),(329,9335137994714465509540),(406,132504641650857),(414,2039956),(464,96718751587136349269319728),(531,29233467235619820632305282683280144284232951414790),(548,139654017376430),(705,139654017433774),(859,3547445),(882,3547457),(899,1646761),(907,2941269),(911,2810153),(934,2941225),(1028,109962438058089),(1161,3416405),(1180,139104396026044),(1191,2040040),(1244,1974473),(1278,186923755315220),(1327,1135039057156775977),(1334,22952001609),(1342,16912924830),(1355,1612358493171130441),(1401,8892393620597372231855),(1408,140204713058533),(1447,2039991),(1452,2089209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1652298 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0xc0008b010019 0x56c3f8400d800e 0xccc1a282f505b2 0x16d42e081250896) (w 0x160c22683890742 0x95c06e82190492 0x2024236807b0b42 0x18042ad800f09fa)) (q (w 0x18942e8878b0dca 0x2bcc03d401385f2 0x4c109880908da 0x1c2ad800d1272) (w 0x4007801109fa 0xc000800b0006 0x2e00e8002800f 0x2c28689b91151))) (q (q (w 0xa4a005c0030002 0xbe41d882bd0302 0x156c003800908fe 0x1e04489878b0d6e) (w 0xcb2004c0030ba2 0x1ec2d0827b0892 0x14342ad88b308da 0x427e80070016)) (q (w 0x360058b010006 0x3e2c28021016d 0xcfc14b80f1084d 0x17443c586b70dca) (w 0x26e443540138c4a 0xbe400780130a1a 0xe400480d31272 0x4008800d0c4a)))) (q (q (q (w 0x134c00381c10006 0x8c00a40098016 0x143442b807b04f6 0x400580210012) (w 0x1c001801106fa 0xd400540098b0a 0x22b2004c0070012 0x2428680070e0e)) (q (w 0x428380030002 0x1d340b440038006 0x14344584007839e 0xc28388d28013) (w 0xc00489b90002 0x1c5c4fe40018002 0xcf446d80cf152e 0x234c45e88b116b2))) (q (q (w 0x253c29c852f0a6a 0x2d3c53e40099096 0x29b438f81ce8017 0x12945a78875035e) (w 0x1f1c263852300c2 0x11a423588d314be 0x3645884890012 0x6bc2b683cf000d)) (q (w 0x1f1c0308b4f10ea 0x118c23288d314be 0x178400684fd000a 0x1224004802d1162) (w 0x131a002cb5911b6 0x13342448005096a 0x235a002c00b0912 0x180050002))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h28 h42 h43 h44 h51 h58 h59 h62 h76 h80 h92 h110 h112 h122 h128
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u48 := (R u112 Z2435 112)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3979 u62 62),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1878 37),Z3211⟩,⟨⟨(R Z272 u5 5),Z4073,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1219,(R u43 (R u11 Z2188 11) 43),Z3493⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z1511,(R u51 Z2649 51),Z3665⟩,⟨Z883,Z1610,(R Z2855 u115 115),Z3859⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4002,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1108 85),(R u37 Z1914 37),Z3263⟩,⟨⟨Z359,(R Z4099 u62 62),Z359,Z359⟩,(R u121 Z1265 121),(R u42 Z2347 42),Z3528⟩,⟨Z677,Z1541,Z2665,Z3718⟩,⟨Z927,Z1659,(R Z2906 u128 128),Z3884⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4022,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1154,(R u101 Z1986 101),Z3331⟩,⟨⟨Z406,Z4154,Z406,Z406⟩,(R (R Z1336 u92 92) u122 122),(R u112 Z2466 112),Z3578⟩,⟨(R u11 Z725 11),Z1561,(R u37 (R u21 Z2710 21) 37),Z3763⟩,⟨Z989,Z1754,(R u121 Z2943 121),Z3913⟩⟩,⟨⟨⟨Z160,(R Z4048 u62 62),Z160,Z160⟩,Z1191,Z2043,Z3420⟩,⟨(R u76 Z496 76),(R u21 Z1449 21),Z2568,Z3616⟩,⟨Z780,Z1586,Z2793,Z3816⟩,⟨(R Z1039 u92 92),Z1831,(R (R (R Z3104 u92 92) u122 122) u128 128),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3983,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1080 21),(R u37 Z1885 37),Z3227⟩,⟨⟨(R Z296 u69 69),(R Z4077 u62 62),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1223,(R u112 (R u76 Z2268 76) 112),Z3501⟩,⟨(R Z643 u5 5),(R Z1524 u62 62),(R u51 Z2653 51),Z3680⟩,⟨Z898,(R Z1628 u28 28),Z2868,Z3863⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4010,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1112 85),(R u101 Z1937 101),Z3282⟩,⟨⟨Z371,Z4106,Z371,Z371⟩,(R u121 Z1277 121),(R u43 Z2395 43),Z3557⟩,⟨Z684,Z1546,Z2685,Z3724⟩,⟨Z936,(R u101 (R u65 Z1692 65) 101),(R Z2911 u128 128),Z3896⟩⟩,⟨⟨⟨Z87,Z4031,Z87,Z87⟩,(R u85 Z1159 85),(R u101 Z1996 101),Z3352⟩,⟨⟨(R u11 (R u1 Z420 1) 11),(R Z4158 u62 62),(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,(R (R Z1340 u92 92) u122 122),(R (R u112 (R (R Z2485 u80 80) u110 110) 112) u128 128),Z3598⟩,⟨Z734,Z1569,(R u101 (R u85 Z2736 85) 101),Z3782⟩,⟨Z1001,Z1765,(R u121 Z3038 121),Z3917⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4052,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1196,(R u112 Z2051 112),Z3427⟩,⟨(R u43 (R u11 Z525 11) 43),(R u21 Z1458 21),(R Z2591 u122 122),Z3632⟩,⟨(R (R Z800 u12 12) u48 48),Z1591,Z2802,Z3825⟩,⟨(R u21 Z1045 21),(R Z1842 u44 44),(R u57 Z3124 57),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3987,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1084 21),Z1905,(R Z3234 u59 59)⟩,⟨⟨(R Z326 u5 5),Z4087,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1229,(R u37 Z2284 37),Z3510⟩,⟨Z648,Z1529,(R u51 Z2657 51),Z3694⟩,⟨Z904,(R Z1632 u28 28),Z2881,Z3870⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4014 u62 62),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1132 21),Z1958,Z3319⟩,⟨⟨Z378,(R Z4112 u62 62),Z378,Z378⟩,Z1296,(R Z2406 u48 48),Z3564⟩,⟨Z692,Z1551,Z2689,Z3745⟩,⟨(R u51 Z946 51),Z1712,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3901⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z4035,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,(R u85 Z1169 85),Z2011,Z3380⟩,⟨⟨(R u42 Z466 42),Z4162,(R u42 Z466 42),(R u42 Z466 42)⟩,(R u11 Z1358 11),(R u57 (R u51 Z2490 51) 57),Z3604⟩,⟨(R u11 Z743 11),Z1575,Z2765,Z3787⟩,⟨(R Z1015 u28 28),(R u43 Z1774 43),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59),Z3943⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4061,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1201,(R u112 Z2057 112),Z3458⟩,⟨(R u43 (R u11 Z532 11) 43),Z1470,(R u51 Z2610 51),Z3641⟩,⟨(R u21 (R u1 Z836 1) 21),Z1597,Z2814,Z3829⟩,⟨(R u21 Z1053 21),Z1866,(R u121 Z3138 121),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3991,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1104 85),(R u37 Z1910 37),(R Z3259 u128 128)⟩,⟨⟨Z343,Z4095,Z343,Z343⟩,(R u57 Z1242 57),(R u101 Z2317 101),Z3521⟩,⟨(R Z666 u69 69),Z1537,Z2661,Z3712⟩,⟨Z922,(R (R (R Z1655 u80 80) u92 92) u128 128),Z2886,Z3880⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4018,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1142 21),(R u37 Z1970 37),Z3325⟩,⟨⟨(R Z401 u80 80),Z4144,(R Z401 u80 80),(R Z401 u80 80)⟩,(R (R Z1312 u28 28) u58 58),(R u112 Z2417 112),Z3572⟩,⟨(R (R Z720 u80 80) u110 110),Z1557,Z2693,Z3752⟩,⟨Z968,(R u42 Z1729 42),(R u121 Z2938 121),Z3905⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4042,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1187,(R Z2032 u48 48),Z3390⟩,⟨⟨(R u42 Z479 42),Z4166,(R u42 Z479 42),(R u42 Z479 42)⟩,(R (R Z1390 u75 75) u92 92),(R Z2562 u58 58),Z3611⟩,⟨(R (R Z773 u75 75) u80 80),Z1582,(R Z2778 u62 62),Z3810⟩,⟨Z1027,(R (R Z1817 u107 107) u115 115),(R (R Z3099 u122 122) u128 128),Z3947⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4065,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1214,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3471⟩,⟨(R (R u76 (R Z613 u75 75) 76) u80 80),Z1500,(R (R u51 Z2618 51) u59 59),Z3656⟩,⟨(R u85 (R u65 Z862 65) 85),Z1601,Z2830,Z3835⟩,⟨(R u85 Z1062 85),(R u37 Z1873 37),(R (R Z3206 u122 122) u128 128),Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3980,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1076,(R u37 Z1879 37),Z3214⟩,⟨⟨Z284,Z4074,Z284,Z284⟩,Z1220,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3495⟩,⟨Z621,Z1512,(R u51 Z2650 51),Z3666⟩,⟨Z894,Z1620,(R Z2858 u115 115),Z3860⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4006,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1109 85),(R u101 Z1932 101),Z3269⟩,⟨⟨Z360,(R Z4100 u62 62),Z360,Z360⟩,(R u121 Z1268 121),(R (R Z2353 u48 48) u62 62),Z3534⟩,⟨Z678,Z1542,Z2666,Z3719⟩,⟨Z929,(R u37 (R u1 Z1666 1) 37),(R Z2907 u128 128),Z3885⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4026,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1156 85),(R u101 Z1987 101),Z3339⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z4155,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,(R (R Z1337 u92 92) u122 122),(R (R u112 (R Z2482 u110 110) 112) u128 128),Z3579⟩,⟨(R u11 Z729 11),Z1562,(R u37 (R u21 Z2716 21) 37),Z3775⟩,⟨Z990,(R Z1760 u106 106),(R (R u121 Z2945 121) u122 122),Z3914⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4049,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1193,(R u112 Z2045 112),Z3422⟩,⟨(R u76 Z497 76),(R u21 Z1452 21),Z2580,Z3617⟩,⟨Z785,Z1587,Z2794,Z3817⟩,⟨(R Z1040 u92 92),(R Z1839 u44 44),Z3105,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3984,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1081 21),(R u37 (R Z1888 u5 5) 37),Z3231⟩,⟨⟨(R Z298 u69 69),Z4078,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1225,(R u76 Z2269 76),Z3505⟩,⟨(R Z644 u5 5),(R Z1525 u62 62),(R u51 Z2654 51),Z3689⟩,⟨Z899,(R Z1629 u28 28),Z2874,Z3864⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4011,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1129,(R u101 Z1938 101),(R (R Z3288 u48 48) u62 62)⟩,⟨⟨Z375,Z4108,Z375,Z375⟩,Z1282,(R u43 Z2399 43),Z3559⟩,⟨Z687,Z1547,Z2686,Z3733⟩,⟨Z941,(R u101 (R u65 Z1698 65) 101),(R u57 Z2923 57),Z3898⟩⟩,⟨⟨⟨Z88,(R Z4032 u62 62),Z88,Z88⟩,(R u85 Z1166 85),(R u101 Z1998 101),Z3359⟩,⟨⟨(R u65 Z437 65),(R Z4159 u62 62),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1341,(R (R u112 (R Z2486 u80 80) 112) u128 128),Z3601⟩,⟨(R u11 Z735 11),Z1571,(R u101 (R u85 Z2742 85) 101),Z3783⟩,⟨(R Z1011 u28 28),(R u43 Z1770 43),Z3052,Z3940⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4053,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1197,(R u112 Z2052 112),Z3428⟩,⟨(R u43 (R u11 Z528 11) 43),(R u21 Z1462 21),(R Z2592 u122 122),Z3635⟩,⟨(R (R Z802 u12 12) u48 48),Z1592,Z2806,Z3826⟩,⟨(R u21 Z1046 21),(R Z1843 u44 44),(R Z3129 u62 62),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3988,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1085 21),(R u37 Z1906 37),(R Z3236 u59 59)⟩,⟨⟨Z331,Z4088,Z331,Z331⟩,Z1230,(R u37 Z2285 37),Z3512⟩,⟨Z650,Z1530,Z2658,Z3696⟩,⟨Z906,Z1634,Z2882,Z3871⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4015,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1133 21),(R u37 Z1959 37),Z3321⟩,⟨⟨Z379,Z4113,Z379,Z379⟩,Z1305,(R u112 Z2411 112),Z3568⟩,⟨Z695,Z1553,Z2690,Z3746⟩,⟨(R u51 Z954 51),(R u42 Z1723 42),(R u121 Z2935 121),Z3902⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z4036,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,(R u85 Z1170 85),Z2017,Z3382⟩,⟨⟨(R u42 Z469 42),(R Z4163 u62 62),(R u42 Z469 42),(R u42 Z469 42)⟩,(R (R Z1363 u28 28) u59 59),Z2541,Z3606⟩,⟨Z748,Z1577,Z2766,Z3789⟩,⟨Z1016,(R u51 (R u43 Z1782 43) 51),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z3944⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4062,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1202,Z2060,Z3467⟩,⟨(R (R u11 Z533 11) u12 12),(R u85 Z1475 85),(R u51 Z2613 51),Z3652⟩,⟨(R u21 (R u1 Z842 1) 21),Z1598,Z2815,Z3830⟩,⟨(R u21 Z1057 21),Z1868,(R u121 Z3143 121),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3993,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1105 85),(R u37 Z1911 37),(R Z3260 u128 128)⟩,⟨⟨(R Z349 u69 69),Z4096,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1245 57),(R u101 Z2322 101),Z3522⟩,⟨(R Z669 u69 69),Z1538,Z2662,Z3713⟩,⟨Z923,(R (R Z1656 u80 80) u128 128),Z2888,Z3881⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4019,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1143 21),(R u37 Z1971 37),Z3326⟩,⟨⟨(R Z403 u80 80),Z4145,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1313 u58 58),(R u112 Z2418 112),Z3574⟩,⟨(R (R Z721 u80 80) u110 110),Z1558,(R Z2694 u115 115),Z3755⟩,⟨Z970,(R u42 Z1732 42),(R u121 Z2939 121),Z3906⟩⟩,⟨⟨⟨Z141,Z4044,Z141,Z141⟩,Z1188,(R Z2033 u48 48),Z3399⟩,⟨⟨(R Z480 u12 12),(R Z4167 u62 62),(R Z480 u12 12),(R Z480 u12 12)⟩,(R (R Z1391 u75 75) u92 92),(R Z2563 u58 58),Z3613⟩,⟨(R Z774 u80 80),Z1583,Z2790,Z3811⟩,⟨Z1028,Z1818,(R (R (R Z3100 u92 92) u122 122) u128 128),Z3948⟩⟩,⟨⟨⟨Z190,Z4066,Z190,Z190⟩,Z1215,(R (R u42 (R Z2139 u41 41) 42) u44 44),Z3473⟩,⟨(R (R (R u76 (R Z614 u75 75) 76) u80 80) u92 92),Z1501,(R (R u51 Z2619 51) u59 59),Z3658⟩,⟨(R u85 (R u65 Z868 65) 85),Z1603,Z2840,Z3841⟩,⟨(R u85 Z1065 85),(R u37 Z1874 37),(R (R (R Z3207 u110 110) u122 122) u128 128),Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3981,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1077 21),(R u37 Z1880 37),Z3215⟩,⟨⟨Z288,Z4075,Z288,Z288⟩,Z1221,(R u112 Z2266 112),Z3496⟩,⟨Z622,Z1514,(R u51 Z2651 51),Z3668⟩,⟨Z896,Z1621,Z2859,Z3861⟩⟩,⟨⟨⟨Z35,Z4007,Z35,Z35⟩,(R u85 Z1110 85),(R u101 Z1934 101),Z3271⟩,⟨⟨Z364,Z4101,Z364,Z364⟩,(R u121 Z1271 121),Z2382,Z3543⟩,⟨Z681,Z1544,Z2667,Z3721⟩,⟨Z930,(R u37 (R u1 Z1672 1) 37),(R Z2909 u128 128),Z3886⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4028,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1157 85),(R u101 Z1988 101),Z3341⟩,⟨⟨(R u1 Z414 1),Z4156,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1338 u92 92) u122 122),(R u112 (R (R Z2483 u80 80) u110 110) 112),Z3589⟩,⟨(R u11 Z730 11),Z1563,(R u37 (R u21 Z2719 21) 37),Z3776⟩,⟨Z992,(R Z1762 u106 106),(R u121 Z3026 121),Z3915⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4050,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1194,(R u112 Z2046 112),Z3424⟩,⟨(R u76 Z499 76),(R u21 Z1455 21),(R Z2588 u122 122),Z3619⟩,⟨Z791,Z1588,Z2796,Z3820⟩,⟨(R Z1041 u92 92),(R Z1840 u44 44),(R u57 Z3117 57),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3985,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1082 21),(R u101 Z1895 101),(R Z3232 u59 59)⟩,⟨⟨Z308,Z4079,Z308,Z308⟩,Z1226,Z2276,Z3508⟩,⟨Z645,(R Z1526 u62 62),(R u51 Z2655 51),Z3690⟩,⟨Z901,Z1630,Z2875,Z3866⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4012,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1130 21),(R u101 Z1941 101),Z3317⟩,⟨⟨Z376,Z4110,Z376,Z376⟩,Z1288,(R u43 Z2400 43),Z3560⟩,⟨Z690,Z1548,Z2687,Z3735⟩,⟨(R u51 Z943 51),(R u101 (R u65 Z1703 65) 101),(R u57 Z2925 57),Z3899⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z4033,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,(R u85 Z1167 85),(R u101 Z2000 101),Z3372⟩,⟨⟨(R Z455 u75 75),Z4160,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u11 Z1353 11),(R (R u112 (R (R Z2487 u80 80) u110 110) 112) u128 128),Z3602⟩,⟨(R u11 Z736 11),Z1573,(R u101 (R u85 Z2746 85) 101),Z3784⟩,⟨(R Z1013 u28 28),(R u51 Z1771 51),(R (R (R Z3073 u44 44) u58 58) u59 59),Z3941⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4057,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1199,(R u112 Z2054 112),Z3445⟩,⟨(R u43 (R u11 Z530 11) 43),(R u21 Z1464 21),(R Z2593 u122 122),Z3637⟩,⟨(R (R Z803 u12 12) u48 48),Z1595,(R u51 Z2811 51),Z3827⟩,⟨(R u21 Z1050 21),(R Z1844 u44 44),(R u121 Z3132 121),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3989,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1102,(R u37 Z1907 37),(R Z3237 u59 59)⟩,⟨⟨Z334,Z4091,Z334,Z334⟩,Z1235,(R u37 Z2290 37),Z3515⟩,⟨Z657,Z1533,Z2659,Z3707⟩,⟨Z908,(R (R Z1653 u80 80) u92 92),Z2884,Z3872⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4016,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1140 21),(R u37 Z1960 37),Z3322⟩,⟨⟨Z398,Z4142,Z398,Z398⟩,(R (R Z1310 u28 28) u58 58),(R u112 Z2412 112),Z3569⟩,⟨Z703,Z1554,Z2691,Z3747⟩,⟨Z957,(R u42 Z1726 42),(R u121 Z2936 121),Z3903⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4037,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1171 85),Z2023,Z3385⟩,⟨⟨(R u42 Z477 42),Z4164,(R u42 Z477 42),(R u42 Z477 42)⟩,(R (R Z1388 u75 75) u92 92),Z2547,Z3609⟩,⟨Z766,Z1579,(R Z2774 u62 62),Z3791⟩,⟨Z1019,(R u51 (R u43 Z1785 43) 51),(R (R (R Z3077 u28 28) u44 44) u59 59),Z3945⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4063 u62 62),(R u76 Z184 76),(R u76 Z184 76)⟩,Z1206,(R (R Z2112 u106 106) u107 107),Z3469⟩,⟨(R u76 Z606 76),(R u85 Z1481 85),(R (R u51 Z2615 51) u59 59),Z3653⟩,⟨(R u21 (R u1 Z847 1) 21),Z1599,(R u51 Z2823 51),Z3832⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1869,(R u121 Z3144 121),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3994,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1106 85),(R u37 Z1912 37),(R Z3261 u128 128)⟩,⟨⟨(R Z350 u69 69),Z4097,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u57 Z1248 57),(R Z2325 u110 110),Z3524⟩,⟨(R Z670 u69 69),Z1539,Z2663,Z3715⟩,⟨Z924,(R (R (R Z1657 u80 80) u92 92) u128 128),Z2897,Z3882⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4020,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1144 21),(R u37 Z1972 37),Z3327⟩,⟨⟨(R Z404 u80 80),(R Z4146 u62 62),(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R Z1314 u28 28) u58 58),Z2424,Z3575⟩,⟨(R (R Z723 u80 80) u110 110),Z1559,(R Z2696 u115 115),Z3756⟩,⟨Z979,Z1735,(R u121 Z2940 121),Z3910⟩⟩,⟨⟨⟨Z151,Z4046,Z151,Z151⟩,Z1189,(R Z2035 u48 48),Z3412⟩,⟨(R u76 Z486 76),(R (R Z1392 u75 75) u92 92),(R Z2565 u58 58),Z3614⟩,⟨(R (R Z775 u75 75) u80 80),Z1584,Z2791,Z3813⟩,⟨Z1031,Z1819,(R (R (R Z3101 u92 92) u122 122) u128 128),Z3949⟩⟩,⟨⟨⟨Z261,Z4067,Z261,Z261⟩,Z1216,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3475⟩,⟨(R (R u76 (R Z615 u75 75) 76) u92 92),Z1503,Z2647,Z3661⟩,⟨(R u85 (R u65 Z873 65) 85),Z1606,Z2841,Z3854⟩,⟨(R u85 Z1066 85),(R u37 Z1875 37),(R (R Z3209 u110 110) u122 122),Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3982,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1078 21),(R u37 Z1882 37),Z3219⟩,⟨⟨Z291,Z4076,Z291,Z291⟩,Z1222,(R u112 (R u76 Z2267 76) 112),Z3500⟩,⟨Z634,Z1517,(R u51 Z2652 51),Z3670⟩,⟨Z897,(R Z1627 u28 28),Z2863,Z3862⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4009,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1111 85),(R u101 Z1935 101),Z3273⟩,⟨⟨Z370,Z4102,Z370,Z370⟩,(R u121 Z1274 121),(R u43 Z2394 43),Z3547⟩,⟨Z683,Z1545,Z2684,Z3722⟩,⟨Z932,(R u37 (R u1 Z1678 1) 37),(R Z2910 u128 128),Z3892⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4030,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1158 85),(R u101 Z1995 101),Z3351⟩,⟨⟨(R u11 (R u1 Z417 1) 11),Z4157,(R u11 (R u1 Z417 1) 11),(R u11 (R u1 Z417 1) 11)⟩,(R Z1339 u122 122),(R (R u112 (R (R Z2484 u80 80) u110 110) 112) u128 128),Z3593⟩,⟨(R u11 Z731 11),Z1566,(R u37 (R u21 Z2720 21) 37),Z3780⟩,⟨Z995,(R Z1763 u106 106),(R u121 Z3029 121),(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4051,(R Z165 u12 12),(R Z165 u12 12)⟩,Z1195,(R u112 Z2048 112),Z3425⟩,⟨(R Z510 u106 106),(R u21 Z1456 21),(R Z2589 u122 122),Z3620⟩,⟨(R (R Z799 u12 12) u48 48),Z1589,Z2797,Z3823⟩,⟨(R u21 Z1044 21),Z1841,(R u57 Z3118 57),(R Z3959 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3986,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1083 21),(R u101 (R Z1904 u69 69) 101),(R Z3233 u59 59)⟩,⟨⟨(R Z323 u5 5),Z4080,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1227,(R u37 Z2278 37),Z3509⟩,⟨Z647,Z1527,(R u51 Z2656 51),Z3691⟩,⟨Z903,(R Z1631 u28 28),Z2880,Z3868⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4013 u62 62),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1131 21),(R Z1957 u110 110),Z3318⟩,⟨⟨Z377,Z4111,Z377,Z377⟩,Z1294,(R u43 Z2401 43),Z3563⟩,⟨Z691,Z1550,Z2688,Z3742⟩,⟨(R u51 Z945 51),(R u101 (R u65 Z1704 65) 101),(R u57 Z2927 57),Z3900⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4034,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1168 85),Z2009,Z3375⟩,⟨⟨Z459,Z4161,Z459,Z459⟩,(R u11 Z1355 11),Z2488,Z3603⟩,⟨(R u11 Z741 11),Z1574,Z2753,Z3786⟩,⟨(R Z1014 u28 28),(R u51 (R u43 Z1773 43) 51),(R (R (R Z3074 u28 28) u58 58) u59 59),Z3942⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4059,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1200,(R u112 Z2055 112),Z3446⟩,⟨(R u43 (R u11 Z531 11) 43),(R u21 Z1467 21),(R u51 Z2606 51),Z3639⟩,⟨Z830,Z1596,(R u51 Z2813 51),Z3828⟩,⟨(R u21 Z1052 21),Z1865,(R u121 Z3137 121),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3990,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1103 85),(R u37 Z1908 37),(R Z3258 u128 128)⟩,⟨⟨Z335,Z4092,Z335,Z335⟩,(R u57 Z1239 57),(R Z2299 u41 41),Z3517⟩,⟨(R Z665 u69 69),Z1536,Z2660,Z3708⟩,⟨Z920,(R (R Z1654 u92 92) u128 128),Z2885,Z3875⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4017,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1141 21),(R u37 Z1969 37),Z3323⟩,⟨⟨(R Z400 u80 80),Z4143,(R Z400 u80 80),(R Z400 u80 80)⟩,(R (R Z1311 u28 28) u58 58),(R u112 Z2416 112),Z3570⟩,⟨(R (R Z719 u80 80) u110 110),Z1556,Z2692,Z3749⟩,⟨Z967,(R u42 Z1727 42),(R u121 Z2937 121),Z3904⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4038,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1182,Z2030,Z3388⟩,⟨⟨(R u42 Z478 42),(R Z4165 u62 62),(R u42 Z478 42),(R u42 Z478 42)⟩,(R Z1389 u92 92),Z2551,Z3610⟩,⟨(R (R Z772 u75 75) u80 80),Z1580,(R Z2777 u62 62),Z3792⟩,⟨Z1022,(R (R Z1812 u107 107) u115 115),Z3086,Z3946⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4064,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1213,(R u42 Z2135 42),Z3470⟩,⟨(R (R (R u76 (R Z612 u75 75) 76) u80 80) u92 92),(R u85 Z1487 85),(R (R u51 Z2616 51) u59 59),Z3654⟩,⟨(R u21 (R u1 Z849 1) 21),Z1600,(R u51 Z2824 51),Z3833⟩,⟨(R u85 Z1060 85),Z1870,(R (R (R Z3205 u110 110) u122 122) u128 128),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4001,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1107 85),(R u37 Z1913 37),(R Z3262 u128 128)⟩,⟨⟨Z354,Z4098,Z354,Z354⟩,Z1256,(R u42 Z2336 42),Z3525⟩,⟨Z671,Z1540,Z2664,Z3716⟩,⟨Z925,(R (R (R Z1658 u80 80) u92 92) u128 128),Z2901,Z3883⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4021,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1145 21),Z1983,Z3328⟩,⟨⟨(R Z405 u80 80),Z4147,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1331,Z2428,Z3577⟩,⟨Z724,Z1560,(R Z2698 u115 115),Z3757⟩,⟨(R Z985 u115 115),Z1750,(R u121 Z2941 121),Z3912⟩⟩,⟨⟨⟨Z157,Z4047,Z157,Z157⟩,Z1190,(R u112 Z2042 112),Z3415⟩,⟨(R u76 Z488 76),(R Z1393 u75 75),(R Z2567 u58 58),Z3615⟩,⟨Z779,Z1585,Z2792,Z3814⟩,⟨(R Z1036 u92 92),Z1822,(R (R Z3102 u92 92) u122 122),Z3953⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4071,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1217,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3488⟩,⟨(R (R (R u76 (R Z616 u75 75) 76) u80 80) u92 92),Z1506,(R u51 Z2648 51),Z3663⟩,⟨(R u85 (R u65 Z875 65) 85),Z1608,Z2852,Z3858⟩,⟨(R u85 Z1069 85),(R u37 Z1876 37),(R (R (R Z3210 u110 110) u122 122) u128 128),Z3978⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
