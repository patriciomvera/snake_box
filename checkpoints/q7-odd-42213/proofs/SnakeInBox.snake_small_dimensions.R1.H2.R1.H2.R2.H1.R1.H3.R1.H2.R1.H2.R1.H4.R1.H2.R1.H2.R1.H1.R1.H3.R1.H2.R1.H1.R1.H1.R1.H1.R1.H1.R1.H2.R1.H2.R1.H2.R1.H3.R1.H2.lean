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
private def s1652298 : Store4 := (node (node (node (node (node (lf 57349) (lf 62126769446959) (lf 1558312547588464666) (lf 3359035)) (node (lf 82209907356971112272592904) (lf 4094124083) (lf 62129454227529) (lf 3408241)) (node (lf 18144022470673) (lf 7084410014100092207262) (lf 111225898279995991730552880) (lf 109961766567966)) (node (lf 128104447385737) (lf 745551) (lf 70927023808625) (lf 15772074038))) (node (node (lf 4630585349) (lf 97318390276241) (lf 17114587355) (lf 3408201)) (node (lf 10182836931262867980292) (lf 35738221977629) (lf 136905372803241) (lf 3187075)) (node (lf 1351717) (lf 12953567420) (lf 2023635) (lf 1335363)) (node (lf 1925295) (lf 1679557) (lf 3547567) (lf 13423370312))) (node (node (lf 891803995215036551) (lf 3691405331) (lf 55531981545509) (lf 3490133)) (node (lf 1769608) (lf 7084401006900703232156) (lf 62129722662989) (lf 100065222246416)) (node (lf 125906229436549) (lf 6778560517) (lf 136905708339416) (lf 17046986878)) (node (lf 15906250925) (lf 16040714439) (lf 3522847) (lf 15772221512))) (node (node (lf 13490069641) (lf 99517816152213) (lf 1612349146718289990) (lf 3457381)) (node (lf 1302559) (lf 106115691405495) (lf 8523735119) (lf 10469531676)) (node (lf 26940786663461) (lf 40136939708425) (lf 139105000063164) (lf 12080144436)) (node (lf 11879702695) (lf 14027399313) (lf 3391789) (lf 2064619)))) (node (node (node (lf 9518817198302440767492) (lf 35737416605713) (lf 1794205) (lf 3350935)) (node (lf 936828446616682632) (lf 3959840795) (lf 57731139051561) (lf 3539313)) (node (lf 1297054836638056464) (lf 35738356260913) (lf 1085498367919587536) (lf 136350046027806)) (node (lf 1044931881915957384) (lf 1925325) (lf 1729453183866896448) (lf 139650191573046))) (node (node (lf 11074084997) (lf 106114751733905) (lf 17114587295) (lf 3539273)) (node (lf 12147925125) (lf 106115557187765) (lf 1117020815994978472) (lf 3416479)) (node (lf 55528894308389) (lf 565315) (lf 1859763) (lf 15301640227)) (node (lf 3288703013) (lf 1695823) (lf 3244301) (lf 1925187))) (node (node (lf 40134926016521) (lf 12148170899) (lf 13134550210374361710628) (lf 3424599)) (node (lf 10404369013426366930962) (lf 35738356244511) (lf 139104396091621) (lf 109960827043856)) (node (lf 30239724216359) (lf 918844288368394372) (lf 16712007896) (lf 11274838056)) (node (lf 1433647) (lf 62127843434569) (lf 3326241) (lf 139651399532616))) (node (node (lf 9887797121270329483268) (lf 99517749035156) (lf 1908841) (lf 3408231)) (node (lf 6375612447) (lf 106115691372703) (lf 140203907735727) (lf 10469859356)) (node (lf 10920940892388331929636) (lf 12101532530700077023240) (lf 69826438225983) (lf 12080472116)) (node (lf 12819226791) (lf 2785348) (lf 3277107) (lf 16913399920)))) (node (node (node (lf 1204359) (lf 62126769446929) (lf 16980222109) (lf 3473729)) (node (lf 3422724115) (lf 12685107355) (lf 66527500509225) (lf 3252619)) (node (lf 303139) (lf 11806492703664705601584) (lf 1085498367650955440) (lf 11275624488)) (node (lf 483375) (lf 1925339) (lf 3227907) (lf 125357211287616))) (node (node (lf 13221666949) (lf 7084346957107568115856) (lf 1827025) (lf 3293515)) (node (lf 253959) (lf 106115557138605) (lf 909419) (lf 3441023)) (node (lf 88253503491431971867082756) (lf 1630403) (lf 17114783927) (lf 1925283)) (node (lf 3020201997) (lf 6375989319) (lf 3227925) (lf 16643981379))) (node (node (lf 9731907719) (lf 33538661834773) (lf 1062977070778040484) (lf 3359067)) (node (lf 981886983818403986) (lf 69823350956087) (lf 139104127590605) (lf 136349106503696)) (node (lf 3691372583) (lf 5302198343) (lf 8255135803) (lf 11275165736)) (node (lf 7449485359) (lf 12396716465226540220432) (lf 3375401) (lf 136354743648356))) (node (node (lf 9961593105864873598982) (lf 1396149973036711974) (lf 7047258153) (lf 3539303)) (node (lf 4228112399) (lf 140200686117023) (lf 1974385) (lf 16912711708)) (node (lf 10920940892388331913224) (lf 8560262142083443769540) (lf 14093889002892771967038) (lf 16912908340)) (node (lf 16040583343) (lf 778311) (lf 3473717) (lf 17047715966)))) (node (node (node (lf 1597587) (lf 132503030849705) (lf 8523604047) (lf 3227973)) (node (lf 3556941843) (lf 35738222026805) (lf 136904835899593) (lf 3449251)) (node (lf 1351843) (lf 11806492703664571285536) (lf 811059) (lf 12215148598)) (node (lf 1532077) (lf 7315529805) (lf 3318163) (lf 136352327729216))) (node (node (lf 581639) (lf 3691421747) (lf 827491) (lf 3375445)) (node (lf 1212552) (lf 139101174472877) (lf 1958123) (lf 9663963152)) (node (lf 125905692598437) (lf 5167980613) (lf 25233981561) (lf 16644333688)) (node (lf 90673421238059478307602444) (lf 100949364644900102929432590) (lf 3244315) (lf 17046683715))) (node (node (lf 9731907717) (lf 1387141674136125460) (lf 7449894983) (lf 3342687)) (node (lf 10478020867438799962132) (lf 69823216705591) (lf 8523751535) (lf 10940022812)) (node (lf 100617059360903) (lf 581639) (lf 16980598971) (lf 16912810024)) (node (lf 4228243471) (lf 14027448465) (lf 3522857) (lf 16108052592))) (node (node (lf 113811198697607) (lf 135252212596902) (lf 8121032777) (lf 3342701)) (node (lf 122056462254222) (lf 105015642808479) (lf 70926084186161) (lf 98966650126366)) (node (lf 97318121824393) (lf 8560262142083443753096) (lf 1148555360443547838) (lf 13087719478)) (node (lf 35737416622121) (lf 2040025) (lf 3408183) (lf 35737416622121))))) (node (node (node (node (lf 286725) (lf 35737416605737) (lf 1827035) (lf 3244349)) (node (lf 82209907429028706310520840) (lf 4094124059) (lf 62129454227497) (lf 3441009)) (node (lf 35736342749213) (lf 9371810785588751548590) (lf 111225898279994892218925104) (lf 125354929586206)) (node (lf 128104984289417) (lf 745539) (lf 70927023808577) (lf 131953610063926))) (node (node (lf 2483200005) (lf 132503030833321) (lf 14967070879) (lf 3424585)) (node (lf 12147925139) (lf 35738221912093) (lf 132506789159081) (lf 3219847)) (node (lf 29140078370853) (lf 12953567408) (lf 2023603) (lf 1597603)) (node (lf 1532067) (lf 15906480325) (lf 3383707) (lf 15301640259))) (node (node (lf 1122313) (lf 92484965266054652776169490) (lf 59930162274341) (lf 3539285)) (node (lf 14496727176) (lf 9298023808194401632412) (lf 62129722662957) (lf 105562780467216)) (node (lf 6641602578041397330052) (lf 97926681079912863791333380) (lf 16712122600) (lf 98967321215016)) (node (lf 12684992677) (lf 16040845519) (lf 3178785) (lf 131954818023496))) (node (node (lf 13490266249) (lf 103915996881045) (lf 1612349146718289958) (lf 3506533)) (node (lf 2214846491) (lf 106115691405471) (lf 8523735087) (lf 13087506460)) (node (lf 22542605918217) (lf 44535120437257) (lf 2089087) (lf 13087703092)) (node (lf 12819243183) (lf 16174948497) (lf 3522861) (lf 17046683755)))) (node (node (node (lf 1106053) (lf 35737416572945) (lf 2072781) (lf 3375425)) (node (lf 936845489248256136) (lf 8254873627) (lf 66528037642313) (lf 3359091)) (node (lf 1297071879269629980) (lf 70922862583869) (lf 1085498367919587504) (lf 16912728094)) (node (lf 1044931881915941000) (lf 1695939) (lf 3162371) (lf 12885450816))) (node (node (lf 13221568645) (lf 132504104607913) (lf 140202699612319) (lf 3162443)) (node (lf 810733704834072708) (lf 106115557187741) (lf 1117024664621220008) (lf 3359103)) (node (lf 55528088969221) (lf 581699) (lf 1126035161941164210) (lf 15302156388)) (node (lf 4094042157) (lf 5436465223) (lf 3244303) (lf 1925315))) (node (node (lf 9740061023700435124228) (lf 12550856883) (lf 13134568226422339960868) (lf 3473751)) (node (lf 87421711769747) (lf 69823350956091) (lf 132507057823917) (lf 125353990062096)) (node (lf 3154452519) (lf 1026930679425286276) (lf 2056315) (lf 13087604776)) (node (lf 3288719399) (lf 62127843418185) (lf 3178789) (lf 15301697636))) (node (node (lf 918828892453707908) (lf 103366241058964) (lf 7584161893) (lf 3424615)) (node (lf 2080595983) (lf 140200686117047) (lf 132507191861423) (lf 15771861020)) (node (lf 89464347790445215167578120) (lf 12101532530700077006856) (lf 14093889002893577404510) (lf 15772057652)) (node (lf 11745419407) (lf 22817570836) (lf 3309875) (lf 139654083887216)))) (node (node (node (lf 1335431) (lf 91882494649641645491191824) (lf 1826911) (lf 3522881)) (node (lf 945853788618653843) (lf 12819325083) (lf 136905372803301) (lf 3375481)) (node (lf 319523) (lf 11806492703664705601568) (lf 1085497268139327664) (lf 12080021539)) (node (lf 876603) (lf 1053962173398220994) (lf 3252619) (lf 12885778496))) (node (node (lf 13221798021) (lf 8855301943827497320616) (lf 1777873) (lf 3342667)) (node (lf 450591) (lf 106115557138589) (lf 876643) (lf 3506559)) (node (lf 88255274378863047984037892) (lf 1728707) (lf 2039929) (lf 16107044899)) (node (lf 7315234853) (lf 7449731143) (lf 3326229) (lf 16644595832))) (node (node (lf 110510650499207) (lf 29140480991253) (lf 1044961022799544484) (lf 3391835)) (node (lf 1286173) (lf 35738356146207) (lf 139104127590573) (lf 16912613392)) (node (lf 100617059377319) (lf 598087) (lf 13946306040904549089338) (lf 15771959336)) (node (lf 4228243495) (lf 14027448521) (lf 3408169) (lf 16913301604))) (node (node (lf 87420906365063) (lf 104465887019174) (lf 8121098345) (lf 3178861)) (node (lf 6375858207) (lf 105015911309471) (lf 70926084202605) (lf 139648446742556)) (node (lf 97318121824421) (lf 7969930299079227113608) (lf 14093884496544365527102) (lf 139650057355316)) (node (lf 16040452239) (lf 22952001606) (lf 3506485) (lf 16040452239)))) (node (node (node (lf 873787397950718084) (lf 106114751783057) (lf 6375989279) (lf 3293509)) (node (lf 1946329093) (lf 35738222026781) (lf 136904835899561) (lf 3473785)) (node (lf 1368227) (lf 106115691421873) (lf 203417839222834) (lf 12885426211)) (node (lf 1925293) (lf 7315497029) (lf 3326211) (lf 16913006656))) (node (node (lf 11208302727) (lf 3959857203) (lf 1053967672365564066) (lf 3391829)) (node (lf 14496727176) (lf 139101174472861) (lf 1925347) (lf 10939924496)) (node (lf 99517145063557) (lf 6778593349) (lf 25233924200) (lf 2064419)) (node (lf 11879686309) (lf 16040730831) (lf 3375389) (lf 17047249022))) (node (node (lf 11342520453) (lf 1387137825643986964) (lf 7449894951) (lf 3514795)) (node (lf 10478020867438799962124) (lf 69823216672815) (lf 7584210991) (lf 92369446043676)) (node (lf 819750800968704162) (lf 113812943986823) (lf 17114816699) (lf 139649252048936)) (node (lf 7449600047) (lf 14027432137) (lf 3162411) (lf 16643981419))) (node (node (lf 927837190414786694) (lf 135252682399910) (lf 8121032745) (lf 3285391)) (node (lf 122058542669978) (lf 140200551833775) (lf 111225898279995991999184976) (lf 100066161770526)) (node (lf 128104984289447) (lf 647245) (lf 1148555359906676926) (lf 109963377180726)) (node (lf 26941189333009) (lf 16711885001) (lf 3424567) (lf 26941189333009))))) (node (node (node (node (lf 548869) (lf 26941055115281) (lf 1794259) (lf 3244351)) (node (lf 82209907429036952849072140) (lf 8254890043) (lf 66527500738633) (lf 3457393)) (node (lf 35736342749201) (lf 9371810785588751483038) (lf 132507192107241) (lf 15771877406)) (node (lf 792726454291169416) (lf 12175328519692063703106) (lf 70927023743041) (lf 136351656640566))) (node (node (lf 4630683653) (lf 106114751766673) (lf 17114587343) (lf 3457353)) (node (lf 10537312389) (lf 33538661785629) (lf 136904835670185) (lf 3277179)) (node (lf 55528357437477) (lf 12953551024) (lf 2056419) (lf 13422362659)) (node (lf 1925307) (lf 1941709) (lf 3178761) (lf 15302418532))) (node (node (lf 40134925950983) (lf 12282405043) (lf 13134568226422340206660) (lf 3359063)) (node (lf 32437673631771) (lf 1564735) (lf 13429734148749316948012) (lf 9664225296)) (node (lf 8412490009117514285188) (lf 125907840344261) (lf 16712122584) (lf 100066832859176)) (node (lf 15906218149) (lf 16040714383) (lf 3244321) (lf 136352864600136))) (node (node (lf 7379454313395251101828) (lf 103366241173668) (lf 1612345847780524070) (lf 3539301)) (node (lf 2214846479) (lf 140200686117051) (lf 110621361578709332567638062) (lf 109961632350236)) (node (lf 26940786663433) (lf 12101532530700077023300) (lf 70927023726687) (lf 109963242962996)) (node (lf 11879702671) (lf 8855378520966094717072) (lf 3522863) (lf 17047576702)))) (node (node (node (lf 1335429) (lf 62126769446953) (lf 1679517) (lf 3408193)) (node (lf 1204243) (lf 94905178124558541550665754) (lf 66528037642281) (lf 3391859)) (node (lf 1297071879269613584) (lf 70922862567473) (lf 8892402629997261095088) (lf 139648580960286)) (node (lf 368675) (lf 1794255) (lf 3187075) (lf 13087801408))) (node (node (lf 10000375941) (lf 132503030800529) (lf 140202699514015) (lf 3195211)) (node (lf 253971) (lf 139101174472891) (lf 1925227) (lf 3383707)) (node (lf 55528894341157) (lf 811075) (lf 17114800375) (lf 1925155)) (node (lf 7315267629) (lf 6376005711) (lf 3522833) (lf 16107044931))) (node (node (lf 9740205138888510980100) (lf 1482805) (lf 130307766132901) (lf 3490135)) (node (lf 981871590655615122) (lf 35738356211759) (lf 139104396091597) (lf 15771762704)) (node (lf 3691323431) (lf 1026932878448541828) (lf 8523833435) (lf 109962437656616)) (node (lf 4228259887) (lf 44535388905489) (lf 3260709) (lf 15772450916))) (node (node (lf 25840603766799) (lf 1499191) (lf 8121032805) (lf 3457383)) (node (lf 4228112411) (lf 106115691307167) (lf 1080995317913600174) (lf 131951865233436)) (node (lf 10920940888539839889416) (lf 119311039013061) (lf 14093889002893577404478) (lf 131953475846196)) (node (lf 16040452263) (lf 2785300) (lf 3375413) (lf 16913465464)))) (node (node (node (lf 1597575) (lf 106114751783081) (lf 8523604059) (lf 3547567)) (node (lf 1220629) (lf 9224227824150620029082) (lf 132506789388489) (lf 3408249)) (node (lf 417827) (lf 96718788228421268288176160) (lf 1007715) (lf 12080930868)) (node (lf 10994736881380318609442) (lf 1679437) (lf 3260675) (lf 15772155968))) (node (node (lf 73735) (lf 8855301943827497320592) (lf 14899937488) (lf 3359055)) (node (lf 450567) (lf 139101174472885) (lf 1007723) (lf 3539327)) (node (lf 88255274414894044026257412) (lf 1859779) (lf 206716776947816) (lf 16107462768)) (node (lf 4094009357) (lf 5302181903) (lf 3211543) (lf 2064451))) (node (node (lf 11342520455) (lf 33538661720085) (lf 1062975421309026468) (lf 3211615)) (node (lf 33537051025429) (lf 69823350956079) (lf 8855504637150434525356) (lf 86871887822876)) (node (lf 96218610196615) (lf 4899528711) (lf 17114833147) (lf 131952670539816)) (node (lf 3154436111) (lf 132505178595529) (lf 3424553) (lf 139653278580836))) (node (node (lf 96217938927759) (lf 1107989974220161190) (lf 7584161865) (lf 3195245)) (node (lf 86441664369572614550798350) (lf 140200551866551) (lf 62129856946257) (lf 10940039198)) (node (lf 92919941079177) (lf 8560262138234951729288) (lf 1148555360443678942) (lf 105565330604086)) (node (lf 8781505959783715618958) (lf 16711885001) (lf 3522869) (lf 8781505959783715618958)))) (node (node (node (lf 1409359877) (lf 132504104607919) (lf 8523603999) (lf 3342661)) (node (lf 3557007381) (lf 33539064504349) (lf 128108474212521) (lf 3506553)) (node (lf 1466531) (lf 106115624304816) (lf 2056439) (lf 12886237248)) (node (lf 1433763) (lf 5167947789) (lf 3350935) (lf 139650862661696))) (node (node (lf 11208351879) (lf 3557187603) (lf 1876069) (lf 3424597)) (node (lf 1769620) (lf 139100905971885) (lf 2056427) (lf 92368640737296)) (node (lf 125906229469349) (lf 4899512325) (lf 206716776947816) (lf 2064547)) (node (lf 12685025453) (lf 14027448463) (lf 3440925) (lf 125357748158536))) (node (node (lf 13490004101) (lf 11363464594523139899412) (lf 6644359207) (lf 3375461)) (node (lf 10537312397) (lf 96114251527134608856891438) (lf 69826572574799) (lf 100066027552796)) (node (lf 783718705347707014) (lf 113263053914246) (lf 16980598973) (lf 100067638165556)) (node (lf 7449468943) (lf 16174948557) (lf 3244331) (lf 16644923512))) (node (node (lf 26939175854089) (lf 1107989974220161190) (lf 7047028777) (lf 3342703)) (node (lf 999903581552459918) (lf 140200551833759) (lf 111225898279995991999184944) (lf 105563719991326)) (node (lf 97318121808009) (lf 745549) (lf 1148553160883421374) (lf 125356540198966)) (node (lf 62125695688745) (lf 1794139) (lf 3473719) (lf 62125695688745))))) (node (node (node (node (lf 286727) (lf 62125695672361) (lf 2072795) (lf 3277119)) (node (lf 82209907429036952849055752) (lf 8254906427) (lf 66527500738601) (lf 3482023)) (node (lf 35736342732817) (lf 1581121) (lf 132507057856689) (lf 131951999451166)) (node (lf 1044928033423917192) (lf 1794253) (lf 70926621089857) (lf 16912924726))) (node (node (lf 10000343173) (lf 132504104607917) (lf 14966972575) (lf 3490121)) (node (lf 12147990677) (lf 11658630518499585654812) (lf 1080992018976014504) (lf 3342715)) (node (lf 29139809902597) (lf 1597507) (lf 2056371) (lf 13423108168)) (node (lf 1053944579064430754) (lf 1679501) (lf 3211529) (lf 876611))) (node (node (lf 40134925950981) (lf 12550840499) (lf 13134568226422340206628) (lf 3408215)) (node (lf 50029859676187) (lf 35738356244535) (lf 13429720636300764741676) (lf 13087408144)) (node (lf 1368103) (lf 125907571875973) (lf 136905708339416) (lf 105564391079976)) (node (lf 15906349229) (lf 1712209) (lf 3293473) (lf 16913072200))) (node (node (lf 24740957921293) (lf 103366241173652) (lf 1612349146718060582) (lf 3359079)) (node (lf 4228128799) (lf 106115691372719) (lf 140203907735759) (lf 125354795368476)) (node (lf 26940786647049) (lf 12101532526851584983048) (lf 69827243532351) (lf 125356405981236)) (node (lf 16040468655) (lf 119860928987282) (lf 3244337) (lf 136355548954736)))) (node (node (node (lf 1597573) (lf 62125695639569) (lf 2072733) (lf 3440961)) (node (lf 172051) (lf 12819341499) (lf 62129453998121) (lf 3539315)) (node (lf 1335331) (lf 11806208975238779502624) (lf 1085498367919390896) (lf 11274616867)) (node (lf 483373) (lf 1925327) (lf 3195139) (lf 109964048269376))) (node (node (lf 11074183301) (lf 132504104607889) (lf 1827033) (lf 3244363)) (node (lf 450579) (lf 139100906021045) (lf 893035) (lf 3408255)) (node (lf 55528894275589) (lf 1614019) (lf 16712130743) (lf 1335403)) (node (lf 4094009381) (lf 7449747535) (lf 3178773) (lf 16107724912))) (node (node (lf 9740205152082650513412) (lf 33538661834789) (lf 1062977070778040516) (lf 3539287)) (node (lf 981886983952629915) (lf 35738356211743) (lf 139104396091565) (lf 131951059927056)) (node (lf 2751782919) (lf 1630279) (lf 8523833403) (lf 125355600674856)) (node (lf 3288719375) (lf 62127843385361) (lf 3309861) (lf 131956697071716))) (node (node (lf 9961593105863934074886) (lf 4228309031) (lf 7047258185) (lf 3506535)) (node (lf 6375596059) (lf 140200686117039) (lf 1144045712696787118) (lf 136349911810076)) (node (lf 10920940892388331929608) (lf 128107132035209) (lf 14093889002893577273406) (lf 136351522422836)) (node (lf 12819226767) (lf 22817570836) (lf 3391797) (lf 139654620758136)))) (node (node (node (lf 1335443) (lf 97318524493969) (lf 6376087583) (lf 3178821)) (node (lf 1946329107) (lf 1548349) (lf 132506789388457) (lf 3424633)) (node (lf 811043) (lf 11806492703664705503264) (lf 1007667) (lf 12214255651)) (node (lf 1433773) (lf 5436448837) (lf 3293443) (lf 131954281152576))) (node (node (lf 319495) (lf 1466419) (lf 1859683) (lf 3211601)) (node (lf 1252030385236361222) (lf 106115557073053) (lf 1941739) (lf 3342721)) (node (lf 99517413531813) (lf 1613893) (lf 206716776947816) (lf 16643981347)) (node (lf 7315365933) (lf 7449862223) (lf 3293463) (lf 2064579))) (node (node (lf 13490004103) (lf 1387141674136125476) (lf 1062977070777794724) (lf 3318163)) (node (lf 33537319477269) (lf 69823350956063) (lf 1957999) (lf 10469269532)) (node (lf 100616656707719) (lf 647239) (lf 16980599003) (lf 136350717116456)) (node (lf 7449468967) (lf 16174948559) (lf 3457321) (lf 16107044971))) (node (node (lf 113810124955783) (lf 135252682399922) (lf 7584161833) (lf 3309933)) (node (lf 104464276209806) (lf 140200551866527) (lf 62129856946225) (lf 92369580261406)) (node (lf 128104447402149) (lf 8560262142083443769480) (lf 1148555360443678910) (lf 12214362166)) (node (lf 1450033) (lf 1777865) (lf 3359031) (lf 1450033)))) (node (node (node (lf 2483101701) (lf 106114751766697) (lf 12913288357382577569822) (lf 3375433)) (node (lf 3556941829) (lf 35738221977645) (lf 136905372803273) (lf 3539321)) (node (lf 1859747) (lf 106115624304816) (lf 2023651) (lf 1597475)) (node (lf 1532079) (lf 1712333) (lf 3416479) (lf 13422362691))) (node (node (lf 13356032135) (lf 3959873587) (lf 59930162520133) (lf 3473749)) (node (lf 14496727176) (lf 139100905971869) (lf 1941613) (lf 98965710602256)) (node (lf 125906229502117) (lf 6778626117) (lf 136905775456473) (lf 17046683683)) (node (lf 11879686285) (lf 14966972615) (lf 3522845) (lf 13422649416))) (node (node (lf 11342585993) (lf 1387141674136010772) (lf 7449665575) (lf 3391845)) (node (lf 12684861589) (lf 96114251527134608856825886) (lf 69826572574767) (lf 105563585773596)) (node (lf 1384489) (lf 1646665) (lf 16980484285) (lf 105565196386356)) (node (lf 91277957943850287122137102) (lf 16174948553) (lf 3309867) (lf 2064491))) (node (node (lf 26940249612297) (lf 4228358203) (lf 66528037642341) (lf 3375473)) (node (lf 122058542669966) (lf 140200551768223) (lf 111225344864161882050265136) (lf 10603749406)) (node (lf 128104984289445) (lf 876621) (lf 9408965512754617893054) (lf 12214689846)) (node (lf 35737416622097) (lf 8255168603) (lf 3522871) (lf 35737416622097))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4a2a9c4b50aa5 0x1e0a3f9c103059e 0x148c13d47f588e6 0x91413b427384e6) (w 0xb9417781a684f7 0x197e354865e85cb 0x1ab432247f78d02 0x17da3fdc61f0ff3)) (q (w 0x52413847fd8d5a 0x1774099819505b6 0x16442c685930b96 0x1ea3ffc0090b16) (w 0x13642b6480183e6 0x1ab435548038b0a 0x1dc42648766900b 0xbb40d348078eda))) (q (q (w 0x10e423042e385c6 0xfe41fb87c485db 0x202e25285489013 0xfac32286ad0c71) (w 0x1aa430643eb87e6 0x1f2424f87ea901b 0x203e2a285490a5a 0x1a2e2d1868b0a35)) (q (w 0x1402408c5830add 0x1a1c325481388e6 0x1ff42f648158cda 0x14c417e8276902f) (w 0x206e354863a9033 0x1d1c3cc849b0f21 0x203640685ee903b 0x16f62de86990c79)))) (q (q (q (w 0x1f2231ec3f70f1d 0xfdc380481f87ee 0x208e2aa85609043 0x4dc09e87cd034d) (w 0x1ab430548258232 0x16d62da80b6904f 0x99a414c49f0a91 0x87c0d3482b8a46)) (q (w 0x1d941fd876e905b 0x7640ea8270905f 0x20ce11583249063 0x1b9241ac5f704e1) (w 0x8e412d483787ee 0x199c356867e9073 0x151e29785469077 0x18c22ccc5990b6d))) (q (q (w 0x6541c285df0cae 0x20f627481a68b6f 0xfca41fc52f0a89 0x14c413b43b5876a) (w 0x210e0ab82729083 0x1bda422c1570081 0x6ec0d348478166 0x212e35485ee9093)) (q (w 0x1ece39c87b30035 0x2136320865b0be5 0x8e41f7884f84b6 0x1984343863e90a3) (w 0x215622483ef10a7 0x9ca42bc2bf04cd 0xbd40d3485982a6 0x1aae41386aa85eb))))) (q (q (q (q (w 0x61a320c65b0c81 0x1a5a413c1190236 0x14dc42dc60f0d32 0x217e40d869490bb) (w 0x1ab4333486187de 0x142a432c65d10c7 0x14c413c450b8992 0x177e2ef819490cf)) (q (w 0x10d2434c52d0a89 0xf04277486b8852 0x100c1d0839290db 0x144a437c435077e) (w 0x215a438c4cf0446 0xaec1924857848a 0x21d603080ba90e7 0x174a43bc2d104e1))) (q (q (w 0x30a2f7c5ef0d52 0x1a6430740a5814a 0x1a6432445d58baa 0x188a324c3f30d62) (w 0x15542ba48798d32 0x1ac434c85fa90f7 0x177434885908bf7 0xaf40d3487d8012)) (q (w 0x168c32283f290ff 0x21fe157887e9103 0x9a2441c6910c5d 0x1aa43104885848a) (w 0x134422848878c76 0x222e11c82709113 0x166a446c1290891 0x924049459b8b3a)))) (q (q (q (w 0x167c31d83e88127 0xbcc0e181a68b3b 0x91413d826904ce 0xfa419b844e8b3f) (w 0x193632d864c911f 0x120c448c12902d1 0x92e12581a69127 0xc8244ac2d11115)) (q (w 0xcec3c7489785c2 0x156c0d348998f22 0x189e32d86268ab7 0xc9419182b705c5) (w 0x226e19d83e88cb7 0x16462c985910011 0x1d9a2c9c5a31069 0x1dea2d1c7650676))) (q (q (w 0x99241ac77d0676 0x16842ec489d848a 0x17fe2d085fe8bb3 0x16842fa489f84e2) (w 0x21f643e81948beb 0x9c22eec5dd0329 0x18bc1c248a18a32 0x228e15481a68c5f)) (q (w 0xd92342c6870d09 0x224a240c33b0902 0x197c2e94893841a 0x140c2d08688914b) (w 0x70c13345a18c26 0x18963438624914f 0x1142454c88707dd 0x145c2b748ab89a6)))))) (q (q (q (q (q (w 0x16342c58008915b 0x163634385d68b17 0x15da2adc4bd0ab5 0x1ab42e845d78aaa) (w 0xfb22fbc5f7115f 0x10c05c48b1812a 0x1ee0f5807a9167 0x228a45ac0630185)) (q (w 0x70c16148a38562 0x22e61fa8540916f 0x197245dc5d902d1 0xb5c2b748bd8d5a) (w 0x146422348bf883a 0x14542b948c184b6 0x86c45148c388c2 0x992462c3230642))) (q (q (w 0x14742918561089a 0x992226c5490a8a 0x7042b085270376 0x232626c856a918f) (w 0xdaa358c6990d61 0x17640b54887910e 0x232e19d83ee82d7 0x233619281bb04d5)) (q (w 0x1912467c41d0fdd 0x1f8445148d1915e 0xadc0d348d3856a 0x22641f742ab8556) (w 0x91c0a2826491ab 0x1aa433448d78332 0x236e01f827891b3 0x1a0a3fdc7fb06cd)))) (q (q (q (w 0x19fc28046838d32 0x30c01482688cff 0x1fdc27e46998152 0xc9417382aa8fef) (w 0xaac44b48dd8646 0x2374113821d034e 0x237e28a846091bb 0x1f62470c0c70801)) (q (w 0x1112471c7c1093e 0x12fc2b048e590a6 0x194435685ba91cf 0x16ee06388e101b2) (w 0xb8a335c6b10cd5 0x1ac61908325044e 0x18ea336c6870cd9 0x168c1f7463b91b2))) (q (q (w 0xf5c21a48d986be 0x199e457866691c3 0x1c2a052c05d0149 0x1982457c7f1083a) (w 0x9c05e46618d0e 0xa3c45b46878182 0x188a45bc26904ce 0x78419146238d06)) (q (w 0xac445182e311d3 0xc9411282e291d7 0x1d40fa48ed8642 0x228c47582e30436) (w 0x112a03ac8ed0562 0x99c090852711ce 0x70419241f584d6 0xb9c11381a691cf))))) (q (q (q (q (w 0x23ae190832505c2 0x9aa477c2e1034d 0xfb2013c0270052 0x23c629a885f90be) (w 0x1f82479c4c90ac1 0x22f432248f58ac2 0x21260f188488c8b 0xc94133826b048e)) (q (w 0x23de20980fe917b 0xdaa47cc52904c9 0x14a413448fb879e 0xc8c0f3857691fb) (w 0x166c00448ff85ca 0xdae024836a8b37 0x23a617388e904e9 0xbd2182c28f0609))) (q (q (w 0x50413442f585f6 0x24060f682748283 0x14c42aa82fb0aee 0x9ec0f4827885f7) (w 0x1aac2b84903848a 0x1aae2c284d9062a 0x14742ac8903034d 0x14043118368920b)) (q (w 0x118a311c3cf09b2 0x240c18249078872 0x229c134430584f6 0x1a0e3418696914f) (w 0x135234bc6950a69 0x158422681c50816 0x151429182650a3a 0x22a645483669213)))) (q (q (q (w 0x242e20e82d70d55 0x51c486c2c504e5 0x83410586ce921f 0x184e30a86128d9f) (w 0xbe413981eb01fd 0x244e0f082729223 0x119248ac2f504f5 0x24661a989178872)) (q (w 0x242a219c4330a1d 0x167c182491b8206 0xc1612282671206 0x9ea2cfc5311229) (w 0xd9a48ac2eb0a62 0xbec43f491d86a6 0x83c3f4491f848a 0xb8c19149218da6))) (q (q (w 0x19ae33585709247 0x69a492c3f70ec9 0x175a493c2b9055a 0xc8a494c92703ce) (w 0xfca495c2e71226 0xba4139492d86a6 0x170630a85c0925f 0xc5a414c3f51051)) (q (w 0x156a498c53910b6 0x24ce2be857909d2 0xd0c1c288830c31 0x160c2c387ea8c33) (w 0x24d62c387e89107 0x1e1a49bc2451031 0xc9249cc70b0166 0x15e249dc2b1044e))))))) (q (q (q (q (q (q (w 0x24f62ad81a705ee 0x22f429384b70ac1 0x22f615a832104ce 0x15f249fc5810fe1) (w 0x1f4a2bdc57b0a3a 0x20022bec7c70676 0xf403d4801878a 0x56e08d815a80f7)) (q (w 0xd72277c4b909dd 0x12e427643318662 0x10ee19a843a86bb 0xd32199c33307cd) (w 0xcbc1a4434d865e 0xd2e197834a8693 0x13520aec11b02b9 0x4640a243e7896e))) (q (q (w 0x50e08c8142828b 0x9ea26ac4b910d9 0x46442444ed8a5e 0x131e25784c69093) (w 0x90a262c4af0989 0xca41a14243822a 0x4c608881308687 0x4ca272c4b109c9)) (q (w 0x44409a41338222 0x21b62378918826b 0x21ba463c2bd118d 0x68c46b486f865e) (w 0xed620c83b48347 0x188a2ddc4170b75 0x4443ff462388ea 0x165e2cb80088fff)))) (q (q (q (w 0x222c7c58f0011 0x176c0ca40098b2a 0x16562f081b8832b 0x77a0dcc5e30371) (w 0x17a412141df8bca 0x90e2f582428bb7 0xe12146c6010519 0x18b41c245e18c56)) (q (w 0x179631883848bc7 0xee21c2c6330709 0x194420043b98c6a 0x100632984008bd3) (w 0x146a2f5c68d0a35 0x1a942a9451b8d1e 0x154e35385528c03 0xee2146c6ad0519))) (q (q (w 0x1ab42f443b98d5a 0x165635485948bd3 0x17aa200c6a90801 0x18542df45eb8d52) (w 0x16b630a85ac8b7f 0x77a0dcc6150371 0x1a840ca41df8c2a 0x178635085e0832b)) (q (w 0x163a30ac6a30ce9 0x1a8c2f1458f8d46 0x16c634885b08bc7 0x222e6c67b0b99) (w 0x195c2e340098cf6 0x186e32b861a8b8f 0x17922cbc6570b2d 0x18242d945e58cae))))) (q (q (q (q (w 0x172630485c88b67 0x6a304c7ab0035 0xcbc00d438b8716 0x18ae38f801a865f) (w 0x6a193c3270035 0x1d2c00d4335866a 0x18c63d2801a8c5b 0x6a319c7a10035)) (q (w 0x1edc00d46358f1a 0x194e3dd801a8ca3 0x6a32bc7af0035 0x1d8c00d46758ef2) (w 0x1a36363801a8cf7 0xe4a00dc6e30035 0x1c8c1c940198032 0x3e00783928d1f))) (q (q (w 0x1a3a00ac0150725 0x1cc430443938e62 0x10ee08f843a8c13 0xc9a315c10f0c55) (w 0x47c19a43278e42 0x18b6388862c866b 0x18ca318c72b0c61 0x1c7431a46338e4e)) (q (w 0x194639e86508c6b 0x195a329c7410ca5 0x1c6433a46578e6a 0x19ee38a867a8ceb) (w 0x6a346c6bb0d19 0xc6c494401b8db2 0x1a4609488c08d1f 0x21f218cc85d0631)))) (q (q (q (w 0x49c350c23d0476 0x512351c25f04b2 0xa613488a70052 0x3c00a80190f65) (w 0x109400a46a58fba 0xbd442046a78842 0x1ab642d83128d53 0xdda35dc8610a75)) (q (w 0x1d92363c3df0946 0x7c418046e386a6 0x1c7e2aa887b0af2 0x1f22391c4d90ed9) (w 0x1e22398c7d50676 0x1fca3a5c2d7059e 0x4ec134476390ba 0x160c3f84779848a))) (q (q (w 0x14d434185028f1b 0xc8a341c48b079e 0x1a3e493868f05de 0xc8410d822511dd) (w 0xb9c19147a1864a 0x1e84493821b0f4b 0x1a3e34783208f43 0x91c017c02f04c9)) (q (w 0x78c0d381a38346 0x22f41928321118e 0xe940e283e68f57 0x1474291856104ca) (w 0x1ede40d83ee8f5f 0x1eee0a5814f10f9 0x1eaa3f9c5550af1 0x68c13347ab856a)))))) (q (q (q (q (q (w 0x86c0d341a3848e 0x534231421b844a 0x241a112c43909b2 0x12c427e485b829a) (w 0x4440b4485d895e 0x86c36848618226 0x131a460c7390fba 0xfba263c5e50cee)) (q (w 0x235e40d8677812a 0x24663c482f10df5 0x246417482eb0e19 0x15841d283e69233) (w 0x250602181709253 0x53423249438242 0x5400c8634928b 0x145c1384947801e))) (q (q (w 0x3c00a86529293 0x136423046538fca 0x111c394494b8872 0x13ea4a6c111022e) (w 0x7442b6494f89b2 0xca41f44951839a 0x178433984c492a7 0x25244a845e1895e)) (q (w 0x9c24a4c1cd0396 0x6b4262495585b2 0x255611f895492af 0x1fca4acc24504cd) (w 0x12cc223495b85fa 0x257e28c846492bb 0x2586089811102d9 0x241a4b1c03908c9)))) (q (q (q (w 0x1a6a4b2c1d10396 0x10e429d84470cc2 0xad415986f092cf 0x25a615a89588567) (w 0x22724b1c03712c5 0x12c42b5496b856a 0x153c408496d896a 0x10e44b148118596)) (q (w 0x2576257895c92df 0x1a2a197c033065d 0x133c0a249718872 0x25d6011816c92e7) (w 0x3c00c80150c61 0x25e6313869c92ef 0x25ee15a873d11a5 0x36a197c119065d))) (q (q (w 0x1e544a3406980d2 0x25f61698316928f 0x25fe25784b30889 0x21ea4c0c54f0ad9) (w 0x19b434d498389ce 0x133c41149858a76 0x68c0d34987857a 0x7e410185de9313)) (q (w 0x262e173831e83f3 0x15544c382f50af1 0x262643f8988931b 0x11924c7c66702dd) (w 0x10e4238885b0766 0x15642b04991829a 0x21fc26785609327 0x541974995834e))))) (q (q (q (q (w 0x164e2c985d0865f 0x17560b785d5061d 0x194e3f280190ca5 0x10e40a6898f08c9) (w 0x7c4451498f88e2 0x1d64768075118a 0x89e113821d034d 0x228e08e811904c9)) (q (w 0x1f6400c80150cad 0x10ee25d843a918b 0x265e1bb802b06e1 0xd72017c02f04cd) (w 0xd341b9499983e2 0x13a417f85769337 0x267e2968540933b 0x1584017897304c9))) (q (q (w 0x25f24b9c51d0a46 0x19041f441ff83fe 0x54413846638cc6 0xeac230497d859a) (w 0x48413443ab875e 0xca41b2879e875f 0x54c13a49a18656 0x269626b84629347)) (q (w 0x10d24d3c14704e5 0x1aa4d4c42707a6 0x6fc01683a701ba 0xcc2016c0890116) (w 0xac4466408b877e 0x22f43ac40dd85ca 0xe9e29885d6837f 0x14aa466c1c51045)))) (q (q (q (w 0xfe441f49ab8666 0x2ac0088064935b 0xbac298868e935f 0x249c11387a48d1f) (w 0x188a4d8c8eb055a 0xfe4434462386a6 0x9e401d80be9367 0x16602c80c2936b)) (q (w 0xade15b88ff0555 0x15c247fc0510181 0x28c31649b789b2 0x26ee23c874c9373) (w 0x114a4b9c9730f5d 0x185c1a149bd91fa 0x20042bf46178b16 0x7ae0f5815c9003))) (q (q (w 0x1672400c5271001 0x124c2a149bf8676 0x24060f889009383 0xee24e1c86310d9) (w 0x1fe426e8351076a 0xee640a8460876b 0xc842bd81e70555 0x156a32dc65b05e2)) (q (w 0xbd42bd85791202 0x271619d88548ab7 0x21224e3c43908de 0x3fa4e4c89d05c2) (w 0xfba4e5c273007a 0x25445349cd91ca 0x27461088500939f 0x274e21c846b088d)))))))) (q (q (q (q (q (q (q (w 0x9c24eac3df0869 0x23ba4ebc113022a 0x962477c31f1316 0x13a42bd49d9909a) (w 0x15ec0f980fe93b7 0x277e04a80b893bb 0x9aa4f0c4870891 0x25e41b349e3827a)) (q (w 0x1a5423c853a93cb 0xfdc3cf89531036 0x139c212857a92a7 0x33406780190526) (w 0xc9a066c40f0816 0xf5c4f3c019001e 0x1ed24f4c7a9073e 0xca42ce49eb881e))) (q (q (w 0x10d41de80fe93db 0x27be04e8258877b 0x14ea4f8c40b0f69 0x12441b349f392f2) (w 0x27824fac3290656 0x278619683290252 0x21ca4fbc3f70f3d 0xcac4a249f98456)) (q (w 0x1a5429d4945865a 0x155415c856093f7 0x235c34a49fd89a6 0xcb4194888c91af) (w 0xcb42a5868a93ff 0x280e2aa899c9403 0x962502c3f90179 0x2e2503c68b0bda)))) (q (q (q (w 0x135c2304a0980be 0x28361fc85489417 0x1142507c62706cd 0xd242294a118992) (w 0x124c2a448899112 0x15d44cc85789427 0x17fc43b49998a5a 0x285e4378378942b)) (q (w 0x14ea50cc9a91331 0x8e412c4a1b88e6 0x14ec4bc89f4943b 0x4f413449798922) (w 0x287e0f3850893eb 0x14ea4f4c01513d1 0x26144a248d791ae 0x2886243853a928b))) (q (q (w 0x1ed24f6c9ed0d29 0x23cc3da4a238ab2 0x544f34a239446 0x14441d283c3144b) (w 0x289e20187a90a26 0x125c4a2c9450e91 0x21fc3da4a2988d2 0x264a515c7a90e42)) (q (w 0x28ac51149938992 0x1c841118219034e 0x289c21a4a238f52 0xf5c3d489e8944f) (w 0x28ae20387b493d3 0x289a516c39f13d1 0x28b451489531446 0x14ea511c7771456))))) (q (q (q (q (w 0x288c3a489ed08f6 0x109435389e69447 0x160c3da87b90816 0x28b421a89ed0a72) (w 0x1ed2353c7a91456 0x28824f3c833056a 0x1e2c4f3874913da 0x254c51187a30d4e)) (q (w 0x279e3d48a248d4f 0x2516234849d1289 0xfbc511c0950175 0xca434a8a259036) (w 0xde250dc0571436 0x1dda513c3d3128a 0xcc41ba4945928a 0x1eb450d8a27128a))) (q (q (w 0xdd63bb89530d4e 0xd1c19380a30175 0x1a9c3d68a1b06ea 0x27b429d434792a6) (w 0x18c3a4848d06eb 0xd1e35387ad068e 0x1e8c23f83290d75 0xd1c35387ad012a)) (q (w 0xc9c12482688d77 0x48405d805700ba 0x14dc34a865f0892 0xc9e23f832d0652) (w 0x25162c388bd0f15 0x254c39087b5064e 0xd1c3d186a70f5a 0x27b429a43278d76)))) (q (q (q (w 0x1ed44a2879f0916 0xc9c35387ad0e42 0xcac4f28534868f 0x206c4fd46bb8652) (w 0x122c46b8346928b 0x1a9c3d683270f3e 0x23cc3d143278652 0xd1e24584850f5a)) (q (w 0x1d240318a170d8d 0x23cc1ef87a313c2 0xd1c3cf84690f52 0x4cc2e68600868f) (w 0x1423f848d0b02 0x19841a340058706 0xd1e19483ef0c7e 0xe0e04e840f0dc1))) (q (q (w 0x1a5429d8a01068d 0xe0c1f786391036 0xc9c3b082390652 0xfba1a3c77712a6) (w 0x1736194848b93b2 0x8e41a382970706 0x1ed419387610eee 0xe0e1688310868f)) (q (w 0x20e429d80050a71 0xa942fa868b0d2a 0x190c31c881b053a 0xca404e83ef0b9a) (w 0x1b82002c239065a 0xd1c3d6800513d6 0x1619387610eee 0x10d4213842313cd)))))) (q (q (q (q (q (w 0x27c43bb80b30dfe 0x142a287b0853b 0x19bc31389a0864f 0xcac1af847508c2) (w 0x14b43dc84d9065a 0xf4c51589e6868f 0xa741e383470f3e 0xc9e00287b1064e)) (q (w 0xc9c3d68a2b13d1 0xd1c2a24327853a 0x1e7c1e380050f62 0xc9c1ee87ad07b6) (w 0x143d883f9053a 0xa761068500800b 0x23ca193c0630051 0x115a1a3c555057e))) (q (q (w 0x139c28443dd8242 0x18061ef83788b9b 0xca4353c6770179 0x19da370c6951036) (w 0x206c35346778652 0x1b8429c46a78d2a 0x1ee434787b48dc3 0x1c842c385810f16)) (q (w 0x1ed237fc0050f52 0x143d487211362 0x28b42e689e68eef 0x1ed4264840b080e) (w 0x1ddc3c585830f72 0x3022e6c6ff0f5a 0x173437048d780ae 0x17342a387b08b9b)))) (q (q (q (w 0x26b40024547800a 0x1a540218a248b9b 0x1aee19485350d76 0x2f2370c0430181) (w 0x1a9c29a49a1812a 0xca424a87ad0dfe 0x17343d8854708d2 0x11a437f86ba8d4f)) (q (w 0x25e235dc79f0f62 0x1eb424b87490dc2 0x1a9c3cf85470d76 0xc422a3c5cd0f62) (w 0xfe43d846a7858a 0x1ddc37f87ac8d77 0x1aec4a985468eef 0x18c1bc45478a8e))) (q (q (w 0x1eb43cf874907be 0x1e8c23f8485090e 0xde62e687b10a8e 0x14dc10587770f15) (w 0x197c2ec869502e2 0x1b144f081290cca 0x10c03180610e92 0x151c3d185cd0f62)) (q (w 0xde6234837888ff 0x11fc3cf89f306cd 0x1ec4194832b0086 0x11fe06083790b9a) (w 0xfdc3cf848506e9 0x1e8c2e687b108fe 0x33414a43758a8e 0x26344ca82f50842))))) (q (q (q (q (w 0x24dc17d8987123e 0x160c3dc85310aaa 0x1bfc3c587b50f5a 0x1ec43d487210eee) (w 0xdd43b082450b9a 0xebc22440cd800a 0xca440d865f0cee 0x9142a387a3065a)) (q (w 0x1a5c00283750ec2 0x33606685cd0f62 0x1e8c24289f706f1 0x3342e687b10a8e) (w 0xac01880be819b 0x4f40518268852b 0xdd603180c0865b 0xc9c05f437987ee))) (q (q (w 0xa541d0834c864f 0xa56066854707ee 0x2e223fc3f70179 0xa541a580310056) (w 0x260a015c0cd0a8e 0x4f444240cd884a 0x265c1d1834c852b 0x23c43e434b86e2)) (q (w 0x151e138897d058e 0x173609e824704c9 0xd3233bc2151059 0x58c1b346978062) (w 0x50a35dc86d06a6 0x113c0e181438066 0xafc36f46c588a2 0x62c0f081868dff)))) (q (q (q (w 0x166a390c87f04c6 0x3423bbc099013e 0xf6c00a42938526 0xbd41d3478b87a6) (w 0x1f6400788c4874f 0x1a8635082588f3f 0x229a07cc29301f1 0x2d42cb42938152)) (q (w 0xf141ae47ad8bbe 0x149c47441f383e6 0xbac19082ab056e 0x199c43042ab8a62) (w 0x1ccc1a9820d08ca 0x45c08984690926 0x1c3c14a8728856f 0x6121aec47b08da))) (q (q (w 0xb9c4d1482d837a 0x23a64e783ec918b 0x45c089835308c9 0x25e626c846292a7) (w 0x45c088833b0891 0x5dc17a82749307 0x1cb40878269114e 0x9e20bbc531048a)) (q (w 0x28c054862b02ae 0x5de122853102ee 0x13426286150b4d 0x253422489830736) (w 0x23cc4c445a78e52 0x43c48f82fb130e 0x18562aa82450e5a 0x23ba4c4c20f10c1))))))) (q (q (q (q (q (q (w 0x1cb4087813702fe 0x23be39d896b056a 0x1ae44c489b10e65 0x2626396810f0f42) (w 0x26242c6869b0a75 0x26b439b88ef0e1e 0x14da477c73b08d2 0x2694287499788d2)) (q (w 0x1c00185a69347 0xe0c681170222 0xf8c00184c91345 0x5b40fb820b0d72) (w 0x176432f886310c2 0x265c34f86950d26 0x13c430a873f0b06 0x1cdc08b81110226))) (q (q (w 0x1c6c39d8469135a 0x1cda001c15f11de 0x163434d89ad132e 0x1ccc106858710c2) (w 0x11a44d687370006 0x1c92001c8ef0e36 0x128c003c7291306 0x1a5432f8469092e)) (q (w 0x218c3498996831b 0x45c08984d908c6 0x1c6c2c1873308d2 0x1c3c0bb873f11de) (w 0x169e4d687370006 0x169a30ac0a90ef1 0x1cfc2c18997031a 0x1c6c4d6873702ee)))) (q (q (q (w 0xe001870f11de 0x1c6c236858311e1 0x98c09e89c90e52 0x1541398189030e) (w 0x28c054862b02ae 0x26b439b872d012a 0xe298873f0006 0x254c39283f7064d)) (q (w 0xd74122869310c6 0x26b439b8003052a 0x6364b4873a82ef 0x5dc29a85830e36) (w 0x26b439b800306ba 0xc12001c5310e7e 0x4dc2cf81a705c2 0x240c396810f110a))) (q (q (w 0x18aa0bbc00304f6 0x5dc2d3c0a30152 0x914001827902ae 0x5de1ef850c8007) (w 0x1cea286c2e710b1 0x1ae6396810f10fe 0x9ca242c4850e49 0x5b23bcc15305f2)) (q (w 0x14f434f85d91166 0x44c0c6871b0b06 0x1cfc001870f0222 0x26b439b835d0a62) (w 0xd3c020418d9206 0x218c0b684650086 0x1a7c34981ef0bb2 0x2a4315853b04e6))))) (q (q (q (q (w 0x45c08881130146 0x26b439b847b031a 0x169a020c0030e1e 0x1060c6804102b2) (w 0x1c3c4d6847b0e6d 0x10435c40038006 0x5664a283ec8083 0x914133818d812a)) (q (w 0x26b439b80410006 0x10610688608007 0x1364392849f0e65 0x45c089846312a6) (w 0x127c00341ef88d2 0x1c6a003c4690926 0x1c48482b510ee 0x19c433485ff0cbe))) (q (q (w 0x21a42a4873f03de 0x1c5c39681150226 0x26144a940038006 0xc39b8469000f) (w 0x1764370896086bb 0x1cdc387853b0d3e 0xdd4392462b8006 0xd76234862b06ba)) (q (w 0x30402a85a70179 0x11b439b45a78c56 0x1c82315c5a70006 0x1c9447e88f900c6) (w 0x43c264847908a2 0x1cca35cc13d0e5a 0x18ac39486b908e6 0x169c1ae80030e6e)))) (q (q (q (w 0xd7423d870e86bb 0xe00187370b4e 0xfe439b8479000d 0xc003c3f70e4a) (w 0xd7609f88aa8007 0x1cfa2d3c3f90a89 0x45408988771366 0x19ae33584628c57)) (q (w 0x25e21d1c3a30691 0x173235cc1170226 0xc39d47218552 0x23be02a80b88007) (w 0x242629686b90e7d 0x21b4432c8651305 0x127c24987250e52 0x15224b0c4690226))) (q (q (w 0xc8438d497987ea 0xc2e14b82c50616 0x43c43988970ced 0x103c36b48978e5a) (w 0x265e12d8983813a 0x1c4c39d898307d9 0xfdc45a49838006 0x1ccc4798728916b)) (q (w 0x1ca24d1c48d090e 0x1ccc47988b5090a 0x1c5c44b871b0b0e 0x268c387830b13ae) (w 0x25404e82970dae 0x45412d82570a76 0xc2e00187130222 0x14e2242c297063d)))))) (q (q (q (q (q (w 0x1a2c34a854b0616 0x18e440d85ff0bea 0x45439b89830c86 0x1c92185c73b022e) (w 0x17b443183f512a6 0xaec36b809d04ba 0x1c4c0888115052e 0x11a429785450006)) (q (w 0x1cfc33486b88daf 0x4542a585550bd6 0x26222a5c469022e 0x1c3c4a986710bb2) (w 0x11a4185873b0936 0x1cde429889a8d73 0x11a435c8729129a 0x1ae41fd87248d73))) (q (q (w 0x12fc185852f0a8a 0x1ccc36b854b0ac2 0xc2c297854312c2 0x159c1f946b98e76) (w 0x17fc2f5864d13ae 0x1cfc33886690cde 0x1c434835312a6 0xc2c2348117022a)) (q (w 0xb140fb8484800f 0x17d44eb886104ae 0x44408a85ff0bb2 0x249a242c0030e26) (w 0x135c2b085d705de 0x118c48484bf0e7e 0x1994338894d03de 0x129424c870f090a)))) (q (q (q (w 0x1ccc2a580070e4a 0x43c089846912c2 0x1cec18581170e5a 0x1ae438b830b141a) (w 0x21841848256800f 0x17fc2ec85f513ae 0x45423e89530ce2 0x1c6c00187130222)) (q (w 0x212c4cb410f800e 0x14b439f88950bf2 0x43c39283fb0a82 0xc2c08881150226) (w 0xc38980070e36 0x1634020410f8e76 0x258431587330bfa 0x1c6c185810f08d2))) (q (q (w 0x21944a94041800e 0x126c25287290e4a 0x1c3c506810f88d2 0x150a020c30b0082) (w 0x150a087c52f021e 0x10438b81138a5e 0xadc39241178616 0x151425f83fb129a)) (q (w 0x197c12b82970ac2 0x152c43085d31096 0x11a44b08733041a 0x14bc087870f022e) (w 0x1c38d80410e2e 0xc3898111022a 0xfb2001c73b0616 0xcc1a44007909a))))) (q (q (q (q (w 0x1061f184348067 0x245a087c3a10d2d 0x11b44b7411188da 0x45e23b8224822b) (w 0x259a0f7c46b1295 0x4140ff422588da 0xade25784c683ff 0xed2177c5311319)) (q (w 0x14c42ad43098832 0xcb6124832c8617 0xc221dac47110b5 0x4dc4b543098792) (w 0x131e21c888c890b 0x26ea197c019065d 0x258c43e454b88f6 0x95c0e6827f011e))) (q (q (w 0x17d4445816904b6 0x53411c85ff0bb2 0x6ac12b455b8006 0x17642fa855b02d2) (w 0x5a22adc14d0472 0x11c44b281db0b26 0x165a2b3c3b5029a 0x11240128963011e)) (q (w 0x174c425865f04b6 0x10e413680050472 0x164e00184710252 0x17d42ad801d04b5) (w 0x156e13680050472 0x111c1cd84f712ad 0x5a42ad86650892 0x654339859302da)))) (q (q (q (w 0x10e40a684710bbe 0x12c409482390ace 0x146a0cac003076a 0xe6c2f0451b8aa2) (w 0x13dc0d681950a36 0x156c3328449088e 0x12c44c8826d000a 0x11c40b68169076a)) (q (w 0x96a28dc439029a 0x221c1f4455b825e 0x185a2c9c33b0acf 0x213412f45e18006) (w 0x158414b861787da 0x1a5e501893c8c57 0x1b7a35cc0290185 0x18ec43646d7881e))) (q (q (w 0x198435d84488e1f 0x18e431f88630c4a 0x11a435dc4391136 0x22643c784a10e8e) (w 0x1c4e2498791093e 0x113c22883a10065 0x1c4c50647178992 0x1c6e25081128e27)) (q (w 0x9c2392c53112b5 0x118a394c27f0502 0x7460e881cd1142 0x10e4396c35308c1) (w 0x1cee49f87e88e67 0x14aa39fc7cd12ed 0x1cfa295c5550a62 0x214e06684070816))))))))) (q (q (q (q (q (q (q (q (w 0xd5426c803708cd 0x218c18483850b36 0x103c3e9485b8006 0x1fc449b870a90c3) (w 0x2aa432c7710f0e 0x107a43ec0110016 0x13f2443c5e30caa 0x282446c4d90b02)) (q (w 0x16be001858b0b5e 0xd441f983ad06d1 0x22860d48134912f 0x61202cc0a900b1) (w 0x6cc262490982aa 0x3c00c868c922f 0x16ba346c6cd002a 0x266a49bc0af016a))) (q (q (w 0x15aa029c00b00a6 0x16da2b5c54d082a 0x24fe00184150832 0x1eea351c0030d45) (w 0xc2c547bb8006 0x2600180088b17 0x166a2c7c0030b1d 0xc2c8459b8006)) (q (w 0x165e00185968b23 0x17722efc0030bbd 0xc2db45dd8006 0x7e600181f88b6f) (w 0x1a822a3c0030a8d 0xc3bb46a18006 0xe00187ac8eef 0x7ba3d6c06f01e9)))) (q (q (q (w 0xe6c262494b86a6 0x4a421c84c7088e 0x9e40a981a6898b 0x253628e85270ab2) (w 0x173a4a9c58b0b49 0x2586099895b8b2e 0xe124b3c4391389 0x1324289496f8b36)) (q (w 0x25824c1c3df12ef 0x258612b82590046 0xb022c7c58f0b69 0x16ba0cbc197033e) (w 0x54c125419f811e 0x502125c2730d52 0xbd42bf41418152 0x16be15089ee8aff))) (q (q (w 0x14ea2dac33912dd 0x12f447a44918922 0x1d4a18dc31b096e 0x1422354c7d90456) (w 0x262625b84b907be 0x263625b84bd0ac1 0xe24227803308a1 0x1a7a019c4bb096e)) (q (w 0x1c1245dca211176 0x53444549918166 0x11cc23d86a8932f 0x15241b680328d53) (w 0x12e4249844f0a12 0xca1b6c4bb096e 0xcdc48e499b9312 0x189c0b8812108aa))))) (q (q (q (q (w 0x14ec34f869d0bb2 0x1f0402484bb096e 0x1d4c0fb899b092a 0xe441c7822f0d1a) (w 0xdb43ee86a90712 0x10a44c8878086db 0x175c4cdc57b0a62 0x160447849a38972)) (q (w 0x1dac04e89a30fca 0x11dc15d82b50dd6 0x12f44cd85769347 0x268c3f0499b8972) (w 0x1f6418d87dd0642 0x268e3a987cd06da 0x1cb24bcc49912f1 0x17d443182590a32))) (q (q (w 0x2741f686430c72 0x263414b89790f82 0x1dac37584d908ee 0x1f844c682bb056a) (w 0x268c1b687d90ea6 0x14b42bb436d8f9a 0x268c1b687e5134b 0xdb618d84b9097a)) (q (w 0x4a43b5897b04c9 0x6840fb88bb0242 0x148c2988781029a 0x1f743a984710aee) (w 0x12f425c831b134a 0x5340b748bb86da 0xb640db81949347 0x212c11c899704ae)))) (q (q (q (w 0x111c2e888630ffa 0x10e409485d30cbe 0xcec35d419588e2 0x1f844bd898c934b) (w 0x269c0b449bb8342 0x7dc29d869f0bb2 0xdb409484710636 0x269e4dd876b0ea6)) (q (w 0x1a34338804902d5 0x1f64471822f10da 0xe441c7838903ee 0x5ae3a9836d08e2) (w 0x5ac27883f5094d 0x151413981470a86 0xc6c4d387dd0a5e 0x26ec3b58129087a))) (q (q (w 0x5a20b5c36d0ea6 0x1e040a6822f832a 0x26ec3b5812902d6 0x1d4c1b6847103ee) (w 0x266a0b5c8bb0fca 0x175c3f0431b8636 0xf3c1bc87c086db 0x14dc34d86851026)) (q (w 0xe3c114868d03ee 0x1aa426c83890722 0x5ac11587d90b02 0x302114c31b0fca) (w 0x1f7450683f90306 0x5c20b5c16b0452 0x50c22742298bde 0xa5c47a414388a2)))))) (q (q (q (q (q (w 0x14de0b984508637 0x18221b6c4b906d9 0x2f2346c0a30152 0x22c413346a98146) (w 0x12e41f185089027 0x66c1188233096e 0x160c1c148b18342 0x1f3441284508707)) (q (w 0x12ec25b81a50342 0x22064408692904b 0x17fc40288ad04e1 0x1baa456c69f0d26) (w 0xa8445dc7e1081e 0x1ac04448f58622 0x226440853480d7 0x12dc25e831b0621))) (q (q (w 0x22060b5879503ee 0x16da044c3530111 0xe640db83ab12fa 0x260428b85150a9a) (w 0x1364401888d0a02 0x7dc3d484ad08e6 0xb4440288630ffa 0x22ea1d5c16b0f2a)) (q (w 0x8b4366888d820e 0xe0c18b83ab0fb2 0x5ac3ca81f705a2 0x1a6c342869f0c26) (w 0x14541f884608757 0x11cc26c88030ae2 0x1e54366822d0fb2 0x8b6402886302d6)))) (q (q (q (w 0x1e540fb888d062d 0x1a7c309822d02d6 0x8b61d58781121a 0x15ea1d5c2971025) (w 0xb3c38284b90852 0x1f942988781058a 0x1e5429c8693045a 0xeac188446182d6)) (q (w 0x184c29181f708c2 0x14e434a881b0d3e 0x151a230c16b0f2a 0x4b409780b504de) (w 0x12b4188825704b2 0x1e5411c81f70f52 0x2642c8481382d6 0x2d447883e9004a))) (q (q (w 0x204c14f82990bba 0x184c3d484ad08da 0x25f434a881b0bea 0x17fc0b587950472) (w 0x223c3e644ad8d3e 0x1e04230876b095a 0x8b440d87e50a62 0x12dc29c86950d26)) (q (w 0x9cc3c0422d8976 0xb140b5879505a2 0x11842bb87e488c3 0x23d425c84bd058a) (w 0x14e434f861303ee 0x1186116816b0f2a 0x7dc353822d06d9 0x1a7c309816b0f2a))))) (q (q (q (q (w 0x1a9a1b6c46d0a6a 0x12b60b5879503ee 0xe0c3c0824504e9 0x184c1b687e5095a) (w 0x7dc23685350d3e 0x1dac116816b0f2a 0xfc4088422d88c2 0x12b6122827886db)) (q (w 0x14d434a881b0755 0x61a1d5c82508da 0x8b41d580b904c2 0x986230876b104a) (w 0x98401380550c11 0x8b414b83ab0492 0x9e230876b104a 0x8b60d781b7088d))) (q (q (w 0xd9419d80330f99 0x14ec3e0869d0c4e 0x1f041e3847906a6 0x161c3ec89890a12) (w 0x1e5425b84b9004e 0x14bc256402782d6 0x9c1fc87dc8067 0xeae406831084c3)) (q (w 0x98401385490fb9 0x534094822e804f 0x257c43b422f88e2 0x218c34f85ff029a) (w 0x9c45842618d26 0xcec263402782d6 0x1364a9804c88c3 0x2a422a83890691)))) (q (q (q (w 0xb02256c4bb096e 0x12b43f0898d01be 0x5ac0d2819b0172 0x9c0c1817f093a) (w 0x1e04167870481bf 0x15dc2bd85310852 0x5fe25c84bd058a 0x218c0c1c95f04e1)) (q (w 0x1a7c34982c18bfe 0x5fc3c0814d0a76 0x1242167c16b0f2a 0x104c1f987f90d26) (w 0x12f416785310aea 0x12543e083530972 0x66c06f87530466 0x9c234816b0342))) (q (q (w 0xb3e51183ec81bf 0x1a5440d83f700c2 0x66c11884a90a76 0x14cc0b584690342) (w 0xc4414b85608923 0x7dc254c4b7097a 0x184c0b5879502fe 0x9c234853b0d3e)) (q (w 0x226c3e044ad8fc2 0x12b42c387d90946 0x124429d86951036 0x9c234816b0f2a) (w 0x1cca06fc0df0f9a 0x1114240c48109ea 0x192c32f86250cda 0xd4c19d83f30c8e))))))) (q (q (q (q (q (q (w 0x1f343e087d90872 0x11a424d84a50942 0xfcc3228460888b 0x1f341a980330ed6) (w 0x8cc278849311c6 0x10a418084450ea6 0x14b42bb85750826 0x12f40cd80df0fba)) (q (w 0x5ac0d281a10972 0x269206fc02708d2 0x124c3e6875308d2 0x66c11984f111c6) (w 0xc0601381a102d6 0x19a2019c0330ed5 0x11a43968445937e 0x1f3421c84a50f82))) (q (q (w 0x12843ec84d90936 0x37c3f280270602 0x124629182648603 0x22b2256c7bb02d1) (w 0x534168826107e2 0xc44486878084c3 0x1a7c30981f70706 0x1e542c184690a7a)) (q (w 0x9c06f87e502d6 0x12f418d83010fba 0xfc1984027896e 0xec0bc815c807f) (w 0x12dc0bd85368077 0x57206fc0270976 0xd3c363823100a6 0xe240cd843d0222)))) (q (q (q (w 0x9c01d814702d6 0xdda029c3df0342 0x14c3e68495007e 0x9c01d838f07be) (w 0x5cc22b403f8342 0xb405d417382f6 0xd240b9823107c6 0xe240cd800b007a)) (q (w 0x9c01d816b096e 0x37c0ae402d8342 0x9c0d087cd005a 0x14d43498863007e) (w 0x21b40b587950b06 0x9c0a3803f0f82 0x160c29a869310c6 0x1f32016c16b0f2a))) (q (q (w 0x1364483803f81be 0x218c01687d90466 0x6840cd85350d26 0x1e542c18027028e) (w 0xfc3a9402d82d6 0xb401fc47b08da 0x5ce1a987c0805b 0x15a4440417987ee)) (q (w 0x218c0bc846707e6 0x1a7c34986130ff2 0x160c016803f0a6a 0x9c0a3816b0f2a) (w 0x1e540bf8880805b 0x184c01687e502d6 0x1aa016c5390d3e 0x5741f1800b007a))))) (q (q (q (q (w 0x1f6406f840f0462 0x1f3401685870fc2 0x5ac3ca83890336 0x2e0d080270076) (w 0x8cc1f0817b06ed 0x5ac0cd8053046a 0x4441a781a10076 0x5e40b98027028e)) (q (w 0x14ec34988630222 0x9c0a3800b08da 0xb609082568017 0xee0058a0d0fb9) (w 0x224201fc02702f6 0x238c3e68461114a 0x51c0fb84690926 0x1d4c00587dd004e))) (q (q (w 0x6840cd823309e2 0xee01d816b007e 0x26aa029c47d0d75 0x12f401d876b048a) (w 0x57400884bb0722 0x68401f815b0a5e 0x2e00587dd004e 0x9e4488667120d)) (q (w 0x96201dc863022d 0x1bac01fc09d000e 0x1e0411c82bb052e 0xad43b585a70a5e) (w 0x21a2035c7e1131a 0x12841c78999085e 0x1cca06fc4bd141a 0x37c3f284d9088a)))) (q (q (q (w 0x1f0424d87cd08d2 0x283425087d9094a 0x56e41d872c81bf 0xca06fc0df0ea5) (w 0x197c0b78461028e 0xd9431486210bb2 0x82c4c787810676 0xd4c1f186cd0092)) (q (w 0x37c035879508d2 0x283424987cd11c6 0x1f6425c850f078e 0x16da019c00b096e) (w 0x23220b5c4c30982 0xa5c18841738c92 0x19c43f087af0c26 0xb4411781170ed6))) (q (q (w 0x834278852f0f02 0x37c03587950066 0x15143e689b30fca 0xd4c0b9417b87f2) (w 0x1f8430984a88337 0x5341a984670ce2 0x169c297878105a2 0x5ec24c87c109b2)) (q (w 0x283423489b30fca 0x1ac3ca8033041a 0x21a43f240df81be 0xcc1fc80df0b0a) (w 0x1192019c06b0f2a 0xd04224406b8f76 0xd6408840df8256 0x8c224412b829e)))))) (q (q (q (q (q (w 0x8be165898082f7 0x8ce16a82cb0bbd 0x2f211ac2e90645 0x5e43e088d70d1a) (w 0x2614233417986a6 0xc0601987dd09b2 0xf8c218807b01fd 0x5e418087d90a1e)) (q (w 0xb5c3828273028e 0x12dc1c784b9058a 0x237c401407b8016 0x20140bc830189b2) (w 0x1f7429d869310c6 0xc4a0bcc07b0066 0xf8c14b86cd020e 0x5e43ec850f131a))) (q (q (w 0x12e429e869f0c26 0xcc3ee800b096e 0x1e5403d840f0dd6 0xc4406b88f080f7) (w 0x5e601987dd062e 0x1a34068807301ed 0xe440d28a090146 0x83410887530d9a)) (q (w 0x103c375861302f2 0x1ce4dd87950fc2 0xcc3ee869f0a75 0x3dc039899081ef) (w 0x158c0d081a50606 0x1f8403d878105a2 0x1ab2039c9bb0f2a 0xa5c366853b020e)))) (q (q (q (w 0x1f64287898d07c6 0x2c25b84b900e6 0x103c37580330fba 0x1f8403d878105a2) (w 0x1e542c189bb0f2a 0x1ce01987dd1376 0x200a03dc09511e1 0x119c28a8147121a)) (q (w 0x48c11940f78e5a 0x82c024831102e2 0x68640d83ec82f3 0x27401981590fb9) (w 0x1dac0d2c40f0dd6 0x10ca039c7e100e6 0xc0e00584b70972 0x1d4a18dc14708cd))) (q (q (w 0x83404a86cd1412 0xc4c18888f1020e 0x26343ec82970b0e 0x103c0bf83030dd6) (w 0x14ec34f86130f2a 0x1f943f080330fba 0x206c4d083ec82ff 0xcc3ee853b0d2a)) (q (w 0x1ce4dd807302fe 0x1cc3b581a50fc1 0x1f640bb87c080e7 0x12dc25c847308f2) (w 0x11a401987dd0016 0xa405c400b80e6 0x1ce28a84628067 0x177a0bbc4d91192))))) (q (q (q (q (w 0xeb4280417f824a 0xa8c11941a5876e 0xe40cf43038632 0x14ec34987f907e6) (w 0x10a439243898056 0x35e06b8310871f 0x2d42cd43919262 0x17841f443e3815e)) (q (w 0x18741a183e88863 0x53c01a816e8867 0x111629d869f0bb2 0x7ae07f803d03d5) (w 0xfa2144c2890bd1 0x176c3454461867e 0x214a232c4b50326 0x1df43e987d50a62))) (q (q (w 0x4441d984e48953 0x255c1128161120e 0x12de4b286790cfa 0x12c44ae8163120d) (w 0x119625984648973 0x90a25dc2b50dfd 0x1e72144c5170512 0x12f63ba86fd071e)) (q (w 0x25da263c40f0db9 0xd1c3c444f5892a 0x14de3be86dd0f06 0x14f63c3892f0e15) (w 0x5b22edc2d10ad9 0x173c0a689a31142 0x103c37945e98b2e 0x1b62314c7f10c13)))) (q (q (q (w 0xd1e00582ef068e 0x19160b688a102dd 0x1312324c581129d 0x1eec44944c5853e) (w 0x197c25c83848ce3 0xcac34988630d2a 0xc0e18189308973 0x1a36408858303f2)) (q (w 0x1be43b8838f0ee5 0x117c2b846a78eba 0x1b3600c867a8d5b 0x1b32375c5970485) (w 0x97a366c00f002a 0xe12096c29f025a 0x1f2237fc59b06ae 0x1c163bd8701071e))) (q (q (w 0x1d4e3b685870539 0x494271823f0bbd 0x10e411283b50d16 0x1164345476b90c6) (w 0x1e5605388568f03 0x25ba3d4c45d02d9 0xc921a8c33d06a2 0x160c4b647c1856a)) (q (w 0x161c106885c8f9b 0xd5c0a585b68fb3 0x1bcc3ca87888297 0x1f86142868a8fbb) (w 0x5de0bb890f136d 0x69a3f2c00b1209 0x9e417082e70236 0x25d2401c00b04ee)))))))) (q (q (q (q (q (q (q (w 0x8c0b8480d803a 0xb5c3564813803a 0x5b40fc8599016e 0x23c00e80231026) (w 0x91443340b78072 0x1ab63c687870b33 0x209625a84b30d15 0x18d2346c1030d19)) (q (w 0xc9c05f814100ae 0xd4c049878f0c7a 0x99c29082af019e 0x1dd41228305080e) (w 0x163c070868d0e3a 0x2014126856308ca 0xfcc01c80090b2e 0x2c069802b0ff2))) (q (q (w 0xd8431e82ce8127 0x1a5440d83e90086 0x33e34987f907e6 0x160c16881f90721) (w 0x1daa070c7cd1022 0xcfc22183850a9a 0x166c1f4864502da 0xe12167c5970b9e)) (q (w 0x53416743618672 0x101c06789470752 0x24c07087930816 0x23c2cb85d9012a) (w 0x206c1f48025033e 0xfcc01c802b0d2a 0x184c34988050ff2 0x9340ac853b0d3e)))) (q (q (q (w 0x163c346879a8127 0x242cb880508ca 0x1a4c3fc83f30072 0x1e6a067c02b0a76) (w 0x184c04980cf01c2 0x165c0cf88050d3e 0x1a5440d83e9004a 0xac1268159011e)) (q (w 0x1a4c3fc83f30072 0x228c45e40938a76 0x7ec2ee40cf856a 0x7ee459817081c3) (w 0x9ac09087c103ee 0x17640ac8095056a 0x24e049853b0d3e 0xfdc167c3530f8d))) (q (q (w 0xfcc290c0bd0887 0x1dae29d86930ff2 0x1daa42bc7f91259 0x24e0ac80950126) (w 0x1dae091829f04bd 0xa7c0b481d70bb9 0xb5c188857104aa 0x16442cb858f03f2)) (q (w 0x2206015809f0132 0x17740fc829f0705 0x1a32446c5910b2e 0x2dc0cf858f0b2e) (w 0x204404780390056 0x1d7c2c182610b06 0x176404981590ed2 0x1fe41f988050d3e))))) (q (q (q (q (w 0x1e3a05bc53b0d26 0x1f343c9426186a6 0x1f3604e86d68d1b 0x1f3440885831101) (w 0x1a3434f85d90c26 0x1fe41f98039100a 0x22060ac853b0d26 0x25405e83530c79)) (q (w 0x22540a4888c9123 0x184c01588911022 0xfcc01c869f0bfe 0x1a4c402868d0ff2) (w 0x2dc04c809f0a76 0x2de05b81591102 0xfcc05e83f70dc5 0x25429d86930ff2))) (q (q (w 0x8fc0a682708d1b 0x1a340ac481185b2 0xf7c24a83709103 0x24c440437187ee) (w 0x16044d887d68127 0x2c397877f12da 0x255c2c0856a911b 0xd5c112845f070a)) (q (w 0x2e4021817102da 0x201434f85d9067e 0xfa433c853b0d26 0x14ec34a881b0252) (w 0x1cac4d887ce9123 0x1bb2452c00b0efa 0x229420786e506e2 0xd0c1cb839b0c92)))) (q (q (q (w 0x2741a7833706a6 0xfa43bb861d013e 0x1a6c34286951036 0x1ddc402888d1122) (w 0x1fe41f98039012a 0xac0ac853b0d26 0x2246042804c911b 0xac0d581b502e2)) (q (w 0x22c6094851a836b 0x6d412b48bb8472 0xb642ee80710246 0xdec1cb899705b6) (w 0x1ddc30e83530686 0x26404f85910b56 0x6d611c88250056 0xb6e11c81230ffd))) (q (q (w 0xa9c0d5814d02d1 0x22ec40882db04ae 0x180c4468239104a 0x27404f80990b22) (w 0x17642ff802b02b2 0xe4431869f0bea 0x14ec34987f907e6 0x24e04980b7060e)) (q (w 0x1e6a05bc12905b5 0x25429042db8b06 0x1a4c3fc83f302b2 0x1c0a049c0930a76) (w 0x14863be87d5071e 0x7fc1a9804d02e1 0x16442cb85dd03f2 0x187601c802b0b1e)))))) (q (q (q (q (q (w 0xb4c0268105061d 0x16440fc85dd02de 0xac3dd802b0b2e 0xa7c14c84ac9023) (w 0x1b9a256c257061a 0x14c413e486190c2 0x1b7415d877484fb 0x232640f80bc911b)) (q (w 0x13fa46fc47f0f8d 0x23d60b088e388be 0x175c1d382eb0e39 0xbd22ebc00b0a62) (w 0x241600582eb0e3a 0x7f610381fd0bb9 0x3823f0c7e104ad 0xaac3c940e1840a))) (q (q (w 0x1cbc3bf87e30dd2 0x103c37342058016 0x243e20786e4921b 0x24be264849508ad) (w 0x24bc4a7c40f0dd9 0x254e090890d121e 0x1f4c49a83710f8d 0xd3c04e835312a6)) (q (w 0x1a5440d83e9066e 0x20424a9c5870a76 0x8ec12881f90b2a 0x12b42cac02b0b2e) (w 0xd4c2f0839b073a 0x17d42ec861312a6 0x27c01c858f0d3e 0x206c1f4802b0132)))) (q (q (q (w 0x1f7a256c53b0d2a 0x27425686e9081e 0x12e40768400895b 0x1340828357061e) (w 0x8ec12881f902e2 0x1a7c2ec86130a2e 0xac01c85970b1e 0x1a5432f812912ba)) (q (w 0x100426282568803 0x12b4094833b067e 0x197c34f85f50b0e 0x26401c87770cf2) (w 0xfcc1f4802b013e 0x1a5440d86930ff2 0x136c27f44018a76 0x131a256c1fd0bba))) (q (q (w 0x12e636b89fd0bae 0x157c2638905063d 0x10dc22a84d30dae 0x135c27f846303ee) (w 0x218446f88f50972 0x23241cb839b0b12 0x25409083530bc2 0x26434d868510c6)) (q (w 0xe43bb86b7013e 0xfcc1f483370056 0x1a5440d86930ff2 0x131604e84010a76) (w 0x1cac37382ab0f21 0x1eb22ebc00b0efa 0x1ea43f04679821a 0x83c0fe804d0476))))) (q (q (q (q (w 0x237c25c84d709fe 0xe5c1cd85d70b12 0x13141a985e11192 0x1a7c2fa85d9012a) (w 0x1adc2c8869b0d0a 0x26404f80390eee 0x1fe41f983e90056 0x14ec34a881b0d26)) (q (w 0x12e604e8401040a 0x3840e5804d02d9 0x72e01585910bba 0x1ddc262c6b70b11) (w 0xfcc200802b0072 0x24c0ac86930ff2 0xa144b844018a76 0x1a7c2ec81fa8baf))) (q (q (w 0x56404a853b0252 0x1f8427c89d28fc3 0x197c25c81290802 0x564049853b0d2a) (w 0xc3c07680da8803 0x228415181b101db 0x1eea25cc103026a 0x3c418782a30536)) (q (w 0x5c40b4804d010a 0x36a3f0c1030056 0x1f8418681f9018a 0xd4c2f08397073a) (w 0x40c2e784650972 0x67c2c785970012 0x100401583e9004a 0x17643098159011e)))) (q (q (q (w 0x206c34f85ad0b7e 0x1fe41f980390d2a 0x177225cc53b0d26 0x5ba164c2c905a6) (w 0x3d403681d5009a 0xc3c14d80d50bba 0xac2c882c90206 0x82c062806881ab)) (q (w 0xcfc06a830d03f2 0x16a423283e91136 0x16442cb80090206 0x8c092819f0b1e) (w 0x56404784010056 0x16fc2e085d90c26 0xe434a881b0d3e 0x14ec34987f907e6))) (q (q (w 0x19c07640698972 0x5c406a804d0546 0x12dc081808f0056 0xcfc0cf858f0b36) (w 0x25741f4889b004a 0xfcc01c84b900d2 0x206c32f87f910c6 0x184c2ec85c10b7e)) (q (w 0x1a7c34a8693011e 0x24c01585870a76 0x1312033c40102b2 0x13fa034c02b0b36) (w 0xdf41cb85530f02 0xfa403483530bc2 0x22840c781b30486 0x166c2cb85cf026a))))))) (q (q (q (q (q (q (w 0x206c047802b0046 0xe434d86850d2a 0x14ec34987f907e6 0x1a6067868c8047) (w 0x1dd2076c8e302d1 0x51c034875f0b32 0x3b4107804d0c8a 0x1a6c342858911be)) (q (w 0x1adc04a88c90046 0xe5c2cb85cf0b36 0xd4c01285e10736 0xe434a881b07d2) (w 0xfcc015869f0bb2 0x23c29d86930ff2 0x25406788808047 0x247c133406982b2))) (q (q (w 0x1c740cfc24501db 0x2324034875f0eea 0x14ec34a881b1136 0x25403384010046) (w 0x237c005809302b2 0x1a5440d80231136 0x56404a80930a76 0xa32011c0670802)) (q (w 0x19e07184e500e6 0x41434582510631 0x5c40b4804d08ba 0x83403340698056) (w 0xc44189819102c2 0x94c12a82c91022 0x23c2c888630246 0xa6430e40678056)))) (q (q (q (w 0x165412b8073853e 0xdfc1cd839d00ce 0x163c1a985e106f6 0x1ddc33e808f013e) (w 0x1a2033c0390056 0x95c28b823b03f2 0x4a444d895d00e6 0x184c34983e900ce)) (q (w 0x206c34f85f50bb2 0x163c29a86950cbe 0x23c01c809f0b2e 0x75407a40678056) (w 0x73407a406983a6 0x17640348169039e 0xb743d640698b82 0x3d2034c5c100d2))) (q (q (w 0x3840e781cd021a 0x77c073808480e7 0xac0b7804d00da 0x116403985ad0bb2) (w 0x1eec2ee80c90d16 0x17142dc85c10aa6 0x1b601580390b22 0x38c039c89102dd)) (q (w 0x1a2c146845d01d6 0x20a0b8c0390056 0x1ba072c10d01ca 0x58c07280f5010e) (w 0x5c428a828b08c6 0x16442e285ab10c6 0x1be0c8802b0072 0x1a2c026845d02dd))))) (q (q (q (q (w 0x39c0788287010a 0xe428184e500de 0x19e2037c1910056 0xa2c14384e5041e) (w 0x644431868b08c6 0x39c071828c810f 0x3c4075828c81c7 0x13ec10980e30102)) (q (w 0x59c043851508b2 0x1b40c8806f02c2 0x1eec0e5816880db 0x434034406f8056) (w 0x32403781b901c2 0x18142ec823b04a2 0x16442e285b90b56 0x5a2034c2050056))) (q (q (w 0x154c0d5868b08ba 0x1f407a4087854e 0x1174026816900fe 0x9fc141868b0f52) (w 0x954036407f850a 0x17042ec812304a6 0x17142d5867d0b5a 0xac01c85910bce)) (q (w 0x180c043406d811e 0x95c03f802b0b22 0xe6c1ce806d00d2 0x17841bd837d072e) (w 0x17042ec83e906a6 0x1a5440d869f0bea 0x163c3bb869b0d0a 0xac0478039013e)))) (q (q (q (w 0x1fe41f98067040a 0x1a604e85350d26 0x89403781ad03f5 0x8141a980950252) (w 0x176404e809f00ce 0xe404980690d3e 0x23c34987f907e6 0x19e011853502b2)) (q (w 0x19c11d85d704ad 0x56404980690252 0x14d4349869f0bea 0xa6c18940678046) (w 0x164406a82c903f2 0x1a6081802b0b2e 0x1a410182a30631 0x163c004810308ca))) (q (q (w 0x184c047802b0712 0xe434f85c10bb2 0x14d434987f907e6 0x1b601283e880d3) (w 0x206c0ac835300d2 0x1a4c3fc83f30d2a 0x1a603380230a6a 0x36a039c02b00e5)) (q (w 0x134080808501d6 0x154c345845d02de 0x6c41be83970486 0x4d42f0818f035e) (w 0x165c2e7859b0b1e 0x3d203fc0390056 0x1340ed81dd0202 0x31c3dd816f120e)))))) (q (q (w 0x21601585910bba 0x214043c5510d15 0xcfc1ab83850512 0x218c03f81250882) (w 0x11942cb859b0b1e 0x7ec01580390012 0xa2404385dc80ff 0x166c431838512ca)) (w 0x2423285970b22 0x110419f8357010b 0x165c2e781a91142 0x878056))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,262463237744594295481530728452),(2,1491011),(3,2531348),(4,1805979735667294212),(5,235),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(17,4759804963752889466921),(19,33249297417062336535273510),(20,8412530547011919970441),(21,67),(22,1387199398966370354),(23,103366241173637),(25,1026920232789541012),(29,15237582624165951103017),(31,32988906012701),(32,132506051084433),(38,21763099804354644795244548),(41,55530236706857),(44,118759403692165),(51,4464580491879628841001),(52,4464580491880367046697),(53,487301963811341286000979146616945768546308),(54,22817185797),(55,402911936814884170552430212050848497844228),(57,221518342828355277054247029325927264733150741308424196),(58,8633945520740827914385),(61,81922207195240),(63,11402682600592535041589556637458222322934141196390739557084793398041395204),(66,2531760464776454940051761947215298481812817811427446276100),(67,4605245456581081961534595200987767299341598724),(68,576527279736995913),(69,14966907014),(73,572023680109625385),(82,118760745967749),(91,3456788386828252150479121295447848218536230916),(102,1148557009711145167),(103,139101174407316),(107,792320313167227023218662678549),(110,77077654945958849548664980),(111,13134550210374361489413),(112,14610298719827592028177),(118,631425893227535050239481495700),(123,63477898354492282171850119130596819009),(124,67103426629303007033049230),(135,15302434965),(136,1612355193830686758),(137,16712007863),(138,196820702371847),(139,13208440776057900425257),(149,1612355193830449159),(150,11363649248705133256724),(152,10773132750418941878276),(153,10773348923201055662084),(160,125906229543045),(161,71335183677961894102401192),(162,1026915284316102788),(165,2150158270166358740993775751208999),(172,8121024532),(173,1661888742619365449),(174,95668787273862),(181,2292182188181463838263381710028846),(185,4722938507100114632774),(187,945894395626970900890638942302),(188,36906484864752656242797881522467237937995651031057),(189,107598235323386771133341701),(191,122105418945716624359235621),(193,108210298305247859372908582),(198,10000212072),(202,10957937992465178337321),(203,864795044384989340),(205,4722938507100114632777),(207,77078356106876837187305620),(208,3416084),(209,1026924081684324520),(210,111225898279992692591681584),(218,169913914643974307510654800872896870256904277148451487425056907270),(223,7121258456354290565160),(229,3300654586387531125167019565098061517612433412),(232,108210298305239612163219494),(245,999903582156546207),(247,1612358493171130438),(249,16108085391),(250,881489779466072385641662685252),(252,14905446628855839596585),(254,14610330271413866733609),(255,11806492703663698731025),(258,567512381216178204),(269,8633945523490613641361),(274,66527702065188),(275,8892384591956164354210),(276,11400556238304780255240),(278,13134550210374361653293),(279,14093889002892771729467),(281,14905541226988472623148),(282,106115154444447),(289,14905230450026009223186),(293,77077654932443652016119970),(304,109964048261184),(313,12752183462),(317,135252682399925),(318,1148522370866495654),(329,99517749108869),(330,1031424932129874068),(334,911162558709727164256689332265),(341,9408893426019830349981),(345,106115557138460),(347,32946918338680239438708780),(352,130881457452301340566282278),(356,14610298723676822274079),(359,16913072199),(365,1135012667871715449),(369,8633945526239057166495),(370,9408893426020367302818),(374,1612349146718314566),(375,631425893486019173392735183010),(378,9408893424920318804130),(381,1148557005482770607),(384,945894393560867997993488883774),(385,67128610250040862891164607874255290397),(386,628947897528820497584986800276),(388,1860056472676327497),(389,77077655076558840494653602),(396,38690090808144070703448096),(397,1612380483202383942),(403,8412688185644134318228),(406,125906229469331),(407,8634058124478226407589),(408,13826056326),(409,14631461010),(410,124804368744580),(417,11953940561512800755716),(419,631425893485996655394598330396),(420,112163609419908),(421,71637415128356456089854150),(422,125358017388676),(424,2150158270166432550494117516427270),(430,9335097462319832539309),(432,123314344715802654561312834),(437,99135754491495030840434705),(438,1612355193830891558),(440,1085493417768173764),(442,14497161385),(444,1646761),(449,96718751587136349269319728),(450,15053020595190753755202),(452,36573843389476818275966980),(453,932334193106534532),(455,140204712583327),(456,792320315233275877970602598421),(457,119860593524899),(465,130305551278212),(467,77078356124919273377595554),(469,11400664334043095466032),(471,99517748903973),(474,1612349146516611113),(476,1544795152307732550),(478,999917878425141407),(494,1062977070777794597),(497,224854557515780),(499,1080994217999302828),(501,51681744683028),(536,841829452663778347322886373380),(537,15054074443000982339588),(541,1868003),(545,16913211463),(546,544992732738035719),(550,9335174023512826806453),(560,22817841229),(562,15238812103562534223890),(575,1646740),(576,886464204214995786619224137798),(578,9334921796642577686697),(581,306277763567206420),(584,135802303979684),(596,1085492862978392118),(598,65804249997894573310258161159298711593),(603,67797889199666280854604207399996104745),(605,1139514621720789020),(606,9334917261699016212510),(611,139100435169308),(618,139654017376430),(626,13503584177088541343790),(630,136901949841589),(631,139654017433774),(634,9335137994715271078064),(645,9335137999664684245168),(646,106115154436265),(653,886454532365473789395949920292),(656,9335079391288017469470),(661,9408979012556504359090),(667,626452672681483754541674840092),(670,1135013220109959198),(675,421967748591707827500592728362994609733636),(677,109962438058089),(681,1837537925454839866),(685,11363649242107861958661),(691,468418346611146760),(693,1720445434923434075),(701,140203706269886),(702,138553767559237),(703,5172633493308538258687149508755618),(709,1751936540138848260),(710,3481897),(711,2435213428603421245444),(712,1787965337157812228),(713,468429891953041416),(715,1823994134176776196),(717,1842008532686258180),(718,3416132),(719,9408893420522138075298),(720,97021019899522999416127536),(721,1026930678283411508),(723,2040054),(726,3547409),(727,1387144422915194909),(728,3252501),(729,3350805),(730,2150158270770895451292580360273924),(731,262470492037476332793191841836),(733,36875595075901176875819028),(734,2793757),(735,3547421),(736,3547423),(739,3318049),(740,3350817),(742,1031427681311695017),(746,2109531549725444853037173026586632),(748,3547433),(749,115457138711704186097508407),(750,1783483730447679532),(751,1819512527466643500),(752,247610980104290664207699984388),(753,14499618272979467206722),(754,14942340130748496445506),(756,402911604426740729721984663024306829180932),(757,229256362475570),(759,2531625),(762,3547445),(763,2548009),(765,3137847),(767,3547447),(768,8892375597402300121224),(772,139654956302364),(777,3547457),(778,100617462030469),(779,32988905898004),(780,2150183033198643116711202311913476),(781,3318085),(785,38690312209609749105352712),(786,3481929),(787,3514697),(788,17046683676),(789,9335178530949804883988),(790,756685010740740136),(791,14610298737421724516418),(792,1026900988382969956),(793,900800198816596040),(794,864771401797632064),(797,2941269),(798,119309897105472),(800,3514709),(802,6004316231099598000573751083728900),(804,111225861422538290866487376),(806,3514711),(808,138548264091780),(809,1144034165945630846),(811,1080944183911415920),(813,77077655076564336978944157),(815,3416421),(816,3481957),(817,2924612),(819,2941225),(821,316951037510582239310199111718),(822,3481959),(824,3300664114626700120080608254662740416550551556),(826,819735405523927094),(827,8633945523490613698722),(829,810728206269186100),(831,124524082295756912652320816),(833,38690090848700107722194961),(834,3481969),(835,1769605),(837,227057339220018),(839,9408979016953410019490),(840,881506399244266231986032812052),(843,5172640920948884651433240422531231),(844,118759403962501),(848,51177427936563469212387987540404125700),(849,51177427936563469212387987541813526534),(850,1117012568181407864),(851,810717205783543838),(852,14496997523),(853,314470925601171357020625174560),(854,76169005104744785628373046),(856,8892384591956298449055),(860,8412688174648816631956),(861,468429891483238441),(866,71335183677961894706446504),(867,8892303531561723437192),(870,8634058124478226268212),(871,1080943079768596521),(875,139101106339868),(880,1769481),(881,109963242954804),(885,163425616602537183589726994436),(895,262470491963666838497532100612),(898,9334953290496572047390),(903,187473511129126),(905,136905372467264),(907,9335137996365948010696),(909,136905372393641),(911,631425893670432554441829171358),(912,1031430430090764457),(913,1080962875139153972),(914,1148557008100057247),(916,1396149423549374502),(918,1612349146718289993),(920,1144039663100477509),(921,1612349146718314569),(923,23958691913),(925,1144052859924390009),(927,1026940575633997924),(933,1144014365272825887),(937,61149356030105994762009228171599577129),(945,316949223900316227203116556317),(949,11363487112520941248532),(955,1842008535035191302),(956,100617059377311),(965,1053962173599522951),(966,1144052852475240513),(970,139100503318685),(975,1080983771162443888),(976,9335106449724992143505),(978,106115154444463),(980,89464348020145289039216648),(981,76473192193778621430956194),(983,9335165022361691324597),(985,1116972980930379896),(987,27984953364),(989,262463237744544753136515039236),(992,139101174407344),(998,1139516263136403477),(1004,111225640025577310529265705),(1006,9372085499664435429404),(1010,9335183005420965167266),(1017,1148557009710989502),(1018,1080963974248079414),(1019,107901352276055761768742960),(1020,3383639),(1021,12654934849062871531528),(1022,3383607),(1023,28318010464902690997973752619012672195767316824068),(1024,631423777164660390964994629766),(1025,1107991623487602860),(1026,3383679),(1027,1067452075250319412),(1028,14563606600),(1029,136903694819497),(1030,10920940888539839766533),(1031,1121515062927687752),(1033,10920940892388331790341),(1034,2941271),(1035,2548021),(1036,140200014921887),(1037,3416405),(1038,8597047495454515265576),(1039,139652540383304),(1040,119307615404062),(1041,140204713017532),(1042,27716837426),(1043,127554691555464),(1044,16712081609),(1045,135802303979668),(1046,6973648475517619568776),(1047,977380083239551028),(1048,1396146124410445839),(1049,132504104698025),(1050,1026930678417629238),(1051,119307481186332),(1052,1387138925356941332),(1053,3023207),(1054,77077913407565104177053858),(1055,16711876791),(1056,140200484724914),(1057,104465886945415),(1058,7305734904839054360711),(1059,92369580384296),(1060,1053947328648847525),(1061,3416373),(1062,2793781),(1063,1535756613347213332),(1064,306275014788022292),(1065,9408979023553701380196),(1066,3837377684774584614932),(1067,27716730953),(1068,104465886994601),(1069,562167573939998187117336524166015591006212),(1070,13577380161132121882672),(1071,3088404),(1073,3383655),(1074,1134976378954219550),(1075,140200014921894),(1076,17114800344),(1077,140202229760159),(1078,196819359965222),(1079,1053961074020769989),(1080,9335137996364538290345),(1081,139101174366365),(1082,118760745894033),(1083,11437553318590417354790),(1084,3449161),(1085,1148557009711120606),(1086,98966516703367),(1087,9335106447525834768546),(1089,1144046255405473857),(1090,100617461989524),(1091,311992929939422357805041467422),(1092,76473118411324069437014148),(1093,1396149973036736550),(1094,9334903781686459678748),(1095,1531353631249178850),(1097,89464680070542517336350758),(1098,11437553318590417379366),(1099,12619050184275017670664),(1100,1026930679088717888),(1101,22817841225),(1102,103366375415972),(1103,1950092727203282982),(1105,12617949347),(1106,9335079428122462683190),(1107,99517749108884),(1108,3837251568591855321096),(1109,9335097462319832473764),(1110,113945981437170503245029414),(1111,139654889455711),(1112,108209781782894749682122793),(1113,1212425),(1114,13490266260),(1115,76169411045732989051043988),(1116,136905708339401),(1117,13209201877794769248297),(1118,1139516820744847508),(1119,14093889002893577035807),(1120,9150454357554480742416),(1121,945894393560854487196217425982),(1122,9076667379610442653865),(1123,139100369068205),(1125,186923755315220),(1126,1148557005818273957),(1127,1144050652847792159),(1128,2810153),(1129,869298644079460514),(1130,12544812900801583775764),(1131,14497161351),(1132,12544812889798481444884),(1133,1107994922022486151),(1134,8892384591955962904733),(1135,16912646216),(1136,132506051084495),(1138,12581165904211053658180),(1139,130305081442477),(1140,186929124884653),(1141,8892384591956298621090),(1142,8633945524589118611601),(1143,11342610567),(1144,70376865202196),(1145,1139548160853319868),(1147,104464276111455),(1148,124807187701924),(1149,99136086640974748669059080),(1150,124806717800596),(1151,14496702599),(1152,1108016912255041711),(1153,135252212621487),(1154,1148522920622260288),(1156,6494042136800291520647),(1157,38387564029692099004989471),(1158,139103522553884),(1159,139101643276316),(1160,122058073039007),(1161,104465887010991),(1162,140200686051509),(1163,1639371844329504805),(1164,869299739899117598),(1165,38387564029692099004981277),(1166,1477237857281671176),(1167,77078356106880135856562338),(1168,1135039057156775977),(1169,8633945517992719958175),(1170,119309091799092),(1171,9335106449725394895010),(1172,9335178533160573436076),(1173,12953510063),(1174,22952001609),(1175,9335137994714801275044),(1176,4722911454162846089248),(1177,77078097884006443725979810),(1178,1135039056150732865),(1179,2435217944298347732996),(1180,16912924830),(1181,132504104640685),(1182,631423777607526361175199858847),(1183,314468810017930061361778638892),(1184,10921089541962830520356),(1185,10921215660898096906281),(1186,22885113960),(1187,981897982156210240),(1188,115463853331053361089617967),(1189,1612358493171130441),(1190,76473819410093227157823650),(1191,139104327958556),(1192,14093889002893576904751),(1194,1396185707433091110),(1196,103366375415956),(1197,1319590975911280644),(1198,1603340298196131876),(1200,51177306242105847302383458256748167174),(1201,196819561496583),(1202,1612345847981678639),(1203,468429891482976276),(1204,1139516820879220884),(1205,1139516820879220900),(1207,262470492037476332790507159556),(1209,9335165015761937146024),(1212,16711983305),(1213,106115557138606),(1214,1396151622304153647),(1215,1603340298196131908),(1216,14093889002892771704891),(1217,9335137996365947805872),(1219,1148557009375109293),(1221,869298094457880751),(1223,3726557585103036686344),(1225,1139543212245352635),(1226,626473226634512921529914081442),(1227,1396149973036736553),(1228,9408965514404019552462),(1230,9408965512754818834591),(1231,140204444549336),(1232,1769493),(1233,10920940896237092413448),(1234,57181383237673),(1236,118761148981407),(1238,2039991),(1239,495230423574843420504071676036),(1240,9335137997463043367074),(1241,2089209),(1242,9076770962401871954055),(1243,14093889002892973293630),(1244,6678478041342865866792),(1246,8560320682280187363476),(1247,27985223753),(1248,136905708413157),(1249,227055929729062),(1251,55530236444692),(1253,999903583163113607),(1254,3984965149814424109076),(1256,911162558709727164256689332241),(1257,1603343596999450660),(1258,132506051084489),(1261,1148550411030347951),(1262,1148539963522277535),(1263,1114133),(1265,1031427680908943508),(1274,1031423832416919700),(1276,1139543209829277853),(1278,1148557008569901229),(1279,13134550210372281212969),(1281,9408979023553700946079),(1282,2039956),(1283,4501446939737518915604),(1284,11342610577),(1285,1612420065218281542),(1286,2040040),(1287,15827774829740914409480),(1288,9335137996365948010660),(1289,136905372770520),(1290,15975452360722967052326),(1292,631424987086829389200185958559),(1294,1387141674270367764),(1295,8892393620597372231855),(1296,206716307021865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1342a987a90d15 0x16442cd824301c2 0xac00484650b2e 0x191422f84fa818f) (w 0x16442f3804d0426 0x32601585970b9e 0x3d4345807d0f51 0x36c13f8281050a)) (q (w 0x64406280c90202 0xe6c1ce80c7031e 0xac2f0837d072e 0x218c0fe84b680fb) (w 0x16442cd85350d26 0x212062c33f0056 0x3140c783570872 0x1fc043807d067e))) (q (q (w 0x24232835307d2 0x25401583890b1e 0x16fc2e085d9011e 0x1a5440d869f0b5a) (w 0xfcc01c869b0d0a 0x1b429a86930ff2 0x1a5440d81590126 0x1a403380230a6a)) (q (w 0x5a40a485dc8047 0xc3414f829900cf 0x151a034c23904ae 0xdec218407d829a) (w 0x48c03e83ec80ff 0x17d42ec85ff00d2 0x209434a881b0d3e 0x164429d86930472)))) (q (q (q (w 0x1b7c207879a80d3 0x21e2af8454810b 0x1cc0fb83230109 0x1624256819100e2) (w 0x16ac2cd86b7104a 0xac2c885c50216 0xe740a68997058a 0x17841bd83970736)) (q (w 0x2cc094812307d2 0x1a142d685d90bfe 0x1a434982390d36 0x206c1a983ed013a) (w 0x2d429d869f0d2a 0x5a2042c02b015e 0x16240a6872903fa 0x20942cd86b70b22))) (q (q (w 0x1b52062c02b0472 0x95a063c70b081e 0xac0348085018a 0x17642ff80b5015e) (w 0x1a4c11c869f0bea 0x49c41c40698a76 0x7e40334085813e 0x8e412b829f0532)) (q (w 0x3161b083e880cf 0x13ea038c1d900e1 0xa1c109868b08b2 0x7440b380030102) (w 0xe5c1cd839d00e6 0x1f408583e90bc2 0x8e441288630246 0x1c40a685e70b8a))))) (q (q (q (q (w 0x16ac04e807f132e 0x72a038c02b0b22 0x5a412b81ab0e52 0x8e4412814d00e2) (w 0x8e4431881b1162 0x21403483ed06a6 0x17fc05a80b3015e 0x1a7c2d685f50bb2)) (q (w 0x1a1434986951036 0x17a2034c53b0d36 0x14ec34f85d91166 0xac05a80af012a) (w 0x1fe41f9806902b2 0x8c049853b0d26 0x10c4ef815880d3 0x19f427283b480e3))) (q (q (w 0xa1c34540738b36 0x584220807f84e2 0x25940394081847e 0x176403889a280e7) (w 0x1c6011853b0d3e 0x13dc2ee80810449 0xed44b282070962 0xd5c2c8886300e6)) (q (w 0x24c034869f0bfe 0x14ec34987f907e6 0xac01180af016a 0x1a5440d83e900e2) (w 0x206c0ac806d0a76 0x1e42011c53b0d2a 0x23743f54069914a 0x2c3a086f30f12)))) (q (q (q (w 0x9f401e815c80e3 0x15e42bd852709d2 0x103c374403d8a62 0x243c090892e80e7) (w 0xe1411d833904ae 0xc3c2cd859703f2 0x27c07480f30162 0x27403983370132)) (q (w 0xd42040c4170836 0x20f2049c33906aa 0x147c499887b051e 0x24bc22781190386) (w 0x155447984c9092a 0x10dc50540c98016 0x4841e384550a1e 0x5bc0b6836903ee))) (q (q (w 0xfc42c78037006a 0x243c04084c90056 0xac47982970192 0x26404f88630826) (w 0x253c04e83370aaa 0x1dea040c09d121a 0xfa206ac7010e4a 0x2c43bb40818102)) (q (w 0x38e19c80db870a 0x38a072c3f713a9 0x3fa073c41b082e 0xfa201ec2fd007a) (w 0x1f1c01e870b01ce 0xf63ef841301ca 0x204075c7870fd2 0x17d42ec86130056)))))) (q (q (q (q (q (w 0x1a4c34a881b0d3e 0x56429d869d0c4e 0x56404e86290046 0x35607280d48103) (w 0x36e20d841701b5 0xac19d833f01aa 0x1c9438340d58826 0xcfc06a80db0f06)) (q (w 0x2574209802b0b3a 0x14ec34a865f0252 0x3c601a816c81ab 0xfb406ac0d501d5) (w 0x8c29d86951036 0xdc07840eb8056 0x274075862881e3 0x1a5440d808107da))) (q (q (w 0x5e41e840818a76 0x114078836904aa 0x18643bb86370126 0x27c1c285e50bc6) (w 0x82c08440eb8132 0x95411983110626 0x39448740f38246 0x3ac080c33901eb)) (q (w 0x1cc1f4809d0056 0x1a7431385d90826 0x10642c183ed013a 0x206c0408023082a) (w 0x14ec34f86130d2a 0x206c1f6809d129e 0x237a086c53b0d2a 0x1f7c04a80eb0672)))) (q (q (q (w 0xac1f6810d07d2 0x206c34f85d90c26 0x14ec34e86270d2a 0x160c0118419082a) (w 0x11841c240eb8102 0x27c04c859b021b 0x4a41f6895d01e2 0x20420a841901d6)) (q (w 0x1a7c2ec80230056 0x14ec34a865f1036 0x208c298888c8103 0x246403884c90fe6) (w 0x1c2075c4bd0a42 0x243436b890f0192 0x104c01580eb01ce 0x3ae19b809d040a))) (q (q (w 0x3ac3f8803d0f0d 0xaac376403d8056 0x1fac39a87970f06 0x1c43ce40eb8016) (w 0x3ac01e83e880e3 0x258a01ec3ed013a 0x3c40908455086e 0x1cc26483850eee)) (q (w 0xcdc04e802b121a 0x253c04e83e90202 0x46c13940eb813a 0x1c2c37882e911ba) (w 0x3ac3cd87870fd2 0x105420c83ed013a 0x218c209803d083a 0x354038403d8016))))) (q (q (q (q (w 0x20401e83ed013a 0x206c01186930bb2 0xac29d869f0d2a 0x105420c810c80e3) (w 0x3c41f6877700e2 0x20401e812912ba 0x1a7c2ec80230056 0x1a4c34a865f1036)) (q (w 0xe6c281403d8a76 0x20630c8071872e 0x105c04f81a501ce 0xe3c36e40d587d2) (w 0x27420780c70de6 0x13c40f9857a81d7 0x1e1c38582fd01fe 0xac06a80eb0fe2))) (q (q (w 0xc42075c20d0826 0x15a41cd82b7053e 0x8340d2829d0a06 0x1ddc07980f08203) (w 0xe5c1c285e50b92 0x3ac1f484150202 0x6941f6809d01aa 0xac10685870fb2)) (q (w 0x1a7c2ec86130046 0x1a6c34286951036 0x1fca06ac03d0a76 0x1dfa075c53105d6) (w 0x1f8c3c987df0d1e 0x1a2a079c00b0e5e 0xbac36b4101849e 0x182426385310fe6)))) (q (q (q (w 0x9d2086c09d0826 0x14c4155811d0236 0x1e6c3c386f105d6 0x274086800b0fe2) (w 0x1a5440d802307da 0x97a086c0d50a76 0x1862092c123054a 0x27c20c841510b6)) (q (w 0xba436a41358132 0x7dc26388730646 0x4d41cb839b0a06 0x1cc1f4809d083a) (w 0xac0ac809d0f9a 0x1a1434986951036 0x8c06a853b0d36 0xf601e810d0b02))) (q (q (w 0x22bc17481eb04e5 0x158c01e879b0f0e 0x8c20980d5021a 0x35611d806e807b) (w 0x257419f80db0b1d 0x197c1f68099013e 0x3c401586951036 0x14ec34f85d90252)) (q (w 0x206c011803d07d2 0x1f201ec53b0d2a 0x17642ff80670246 0x16442cb8693104a) (w 0x8e405a81590132 0x1a7c2fa80850056 0x76c27240678a76 0xd4c0a6899708ce))))))) (q (q (q (q (q (q (w 0x218c1c0837d0866 0x218c233407d8cfa 0xec41db814d01b7 0x1f52086c659083e) (w 0x95c090857b08a6 0x135c26d82df0e52 0x265c2558467058a 0xd7c1a98437029a)) (q (w 0x1f4219868b09e2 0x104c086837d07fe 0x24303877710c6 0x8e405983370132) (w 0x265c2b484668013 0x240da807d829a 0x27443180b30216 0xac04c858b0b86))) (q (q (w 0x17fc299806707d2 0x1a5440d85ad0bb2 0x21401181590d26 0x14ec05a869f0bea) (w 0x218c45d4009807a 0x1764349803d0012 0xd9a004c53b0d3e 0x119a01ec355008a)) (q (w 0xbbc3f14067829a 0x41c18140858fae 0x107a085c5830416 0x4362f186550162) (w 0x19141a1861b0b9d 0xeb401a803706d2 0x191209ac0010762 0x18642e78045006e)))) (q (q (q (w 0x600081350bca 0x167a01bc2c50721 0x91444288a70232 0x2c3b887870fe2) (w 0x102c06686cc808b 0x2c3b9876d080e 0xe5c0db82b6826b 0x161c14e831109fa)) (q (w 0xb1426b8135041a 0x155429885790aea 0x25ba0a4c7730eba 0x58620b841b0002) (w 0x2c39780850efd 0x940478160810b 0x1e541a386ec82c3 0x59e3148537121a))) (q (q (w 0x12a417780c90e4d 0x1cd407641718016 0x3b6005824502e2 0x1df43bd80c90f05) (w 0xf0428440c981da 0xf7c1b8865301db 0x1f2420384c9092a 0xce406487d50fd6)) (q (w 0xac0428161072a 0xcdc04a80450826 0x161c03881608193 0x52406487d9041a) (w 0x104c015841b082e 0x189c34f85d90c26 0xfa434d86850d3a 0x1a5440d8095008a))))) (q (q (q (q (w 0xe4c17740718a76 0x1c9443d870709ce 0x163a064c00b0a62 0x1a5a0a4c0250056) (w 0x484043851f023e 0x261c479814901e2 0x102c06487830df6 0x25c29083370aaa)) (q (w 0x25402286a702ce 0x3c40a440c98016 0x2543c488850242 0x58420380c882c3) (w 0x1143538167012e 0xdc36a40c9812a 0x1554298838f0af2 0x25c2228148806f))) (q (q (w 0x184c20780370dba 0x2e201bc53b0d3e 0xdc3c488851286 0x1a9c064820d0b0e) (w 0x176420983e900e2 0x14ec34a881b0d3e 0x1d7a01bc095008a 0x1c63b9875d01d6)) (q (w 0x1dd438e819f0f39 0x11401b8071019e 0xde00580950826 0xce4000808f0291) (w 0x1d941f480018056 0x1da4209876d01ca 0xac0008080808b 0x1c610683e91026)))) (q (q (q (w 0x1a7c2ec8769008a 0x1a7431386951036 0x107429d869b0d0a 0xdc2c18419082a) (w 0x20609080f0808b 0x209404886eb110a 0x24604a802b0326 0x32637680e50dc9)) (q (w 0x25c09080f10b1d 0x104c01580c904d2 0x1764122841d012a 0x4207853b0d3e) (w 0x107420a80250122 0x1764349869d0c4e 0x1dea048c53b0d3e 0x1dfc3c1800101ca))) (q (q (w 0x1a7c2ec84130122 0x107429d869d0c4e 0x167434a4091882a 0x2440a4c53b01d7) (w 0x1c2022c045006e 0x17642c180450fb2 0x189c34a881b0d3e 0x14ec34d86850d3a)) (q (w 0xdc20c8415083a 0x449280bc808b 0x2f2038c0950ed2 0x33c3c980010c7a) (w 0x1141f4809500e2 0x1a5440d869f0bb2 0x107429d869d0c4e 0x2472022c037082a)))))) (q (q (q (q (q (w 0x10c1fb87c70002 0x1143ef80b9017a 0x189c01b841d082a 0x14ec34f869d0bb2) (w 0x5640048023012a 0x1d0445e879c8003 0x2c06e8320806f 0xde01b8772808b)) (q (w 0x69a038c00b05c9 0x2c43740918016 0x59e00582e282c3 0x21220b8c00b0d61) (w 0x2c17a41798016 0x64600588ea831f 0x248a0c9c00b11d9 0x2c493419f8016))) (q (q (w 0x6ae005887e834f 0xc120d6c00b1279 0x2c48f41af8016 0x6d6005859e8363) (w 0x1eaa007c00b001d 0x2c10d41b78016 0x5600580148373 0xbba00cc00b0031)) (q (w 0x2c4ca41cb8016 0x37600580dc839b 0x89a03ac00b00e9 0x2c4d841cf8016) (w 0x74e005868e83a3 0xc2a0eac00b11b9 0x2c32d41d98016 0x77600587a083b7)))) (q (q (q (w 0x19da0efc00b074d 0x2c3c541eb8016 0x7ee005832e83f3 0x92a0fec00b0afd) (w 0x2c4a642058016 0x1cbc45e87928017 0x5944aa80e0840f 0x1360158591009a)) (q (w 0x163a03fc23f00fd 0x234a070c02b011e 0x116022832303ce 0xe142d9808f0141) (w 0x15ea0b2c0250056 0x191206ec0dd008a 0x2d42c585cb1166 0x1a7c2ec80af101a))) (q (q (w 0x254000814d0a76 0x60af802b0012 0x562109c00f0cf5 0x4ac2c840018002) (w 0x37a112c62f0437 0x7f2050c0a10872 0x16c405041fd9202 0x206c04783ec8143)) (q (w 0x12f2113c53b0d2a 0x33e43286a7019e 0x33c20d84170449 0x106411240cf8056) (w 0xcfc11380cf082a 0xac00480230682 0x1a4c431800102be 0x1a5440d83ed012a))))) (q (q (q (q (w 0x1a5440d83e90a76 0x5341b640cf8a76 0x6da113c863044b 0x26a44a342439146) (w 0x1a4a125c4070816 0x33c0008a21044e 0x29432840cf8046 0xfdc05086f1011a)) (q (w 0x25c095859a814b 0x18bc1c289b5014a 0x105c122853107ee 0x1e1c3f887c70836) (w 0x24011877110ca 0x1a4c431865f0056 0xd041f680951136 0x1a5440d83e9067e))) (q (q (w 0x296000815f0a76 0x1e24095c245064d 0x3c00c8674844f 0x26a4128c1f9049f) (w 0x94e1fb86fb10d6 0x99c13481190361 0x102c1298271848a 0x1c141fb8227080e)) (q (w 0x131c04b821a844f 0xd041f6869310c6 0xfa419f841b0c5e 0x429d86951036) (w 0x86e0158023082e 0x229c134811903b1 0x8c209821b048a 0x1a5440d83ed012a)))) (q (q (q (w 0x2042c8421b8a76 0x1f74122809704d2 0x105c317821b0f12 0x8c01582270836) (w 0x226c34f85d9087a 0xcfc1a083ed012a 0x14ec34a881b07d2 0x1d4a040c0a50002)) (q (w 0x135c21a83c707be 0x1d9429883f710f6 0x294040875d0ee6 0x1a1401184130012) (w 0x1a5440d889b0d36 0x40af80cf0a76 0x1b041f084348103 0x1dec1fb84c70216))) (q (q (w 0xcfc20c85e50826 0x237c015841507d2 0x226c1f680950102 0x33c29d86951036) (w 0xc9a052c0230002 0x164404b86e5106e 0x1e54134812101e2 0x176421e80a5048a)) (q (w 0x106431783410d3e 0xac20a83e9067e 0xfb404a808111be 0x14ec34a881b1136) (w 0x282052c0230002 0x174085867b011a 0x21d405d86bf00ae 0x1794052876507ee)))))))) (q (q (q (q (q (q (q (w 0x20420a84190c5e 0x226c1f48095067e 0xac004802307da 0x1a5432f881b0002) (w 0x1760af80cf0a76 0x2061d883b705d9 0x1942019c2450065 0x7e400780a18032)) (q (w 0x5fa052c3db07a6 0x3943f540cf8b2e 0x894011410b8f92 0x402e869310c6) (w 0x1cbc0db405d8a76 0x1f641da808482ff 0x1a4c34d88630d0a 0x104c0bf87930a76))) (q (q (w 0x12c4000843d0046 0x1f7c0af80090ed2 0x176c3bf402380ba 0x25410380330b06) (w 0x12c425a843d07da 0x1a54349881b100a 0x1da43ef80230a76 0x57c004800100ba)) (q (w 0x2646983208003 0x1d62011c22b0469 0x2d43bb405d8002 0x8ac49d819e810b) (w 0x34009865082ff 0xc941588070836f 0x1c419042078646 0x81c10a821f11a6)))) (q (q (q (w 0x18cc4a2889a840f 0x18c2518600842b 0x1e3c31e83370437 0x1802112c89b07d2) (w 0x26f2113c4a3021e 0x84a129c13d092e 0x1c2109c019002a 0x9d61908325043e)) (q (w 0x9f608e811904d1 0x376209809501ba 0x1bc20dbc017036d 0x76e209870b03b6) (w 0x1a5440d80e307d1 0x105c45a853b0f8e 0x27401581db0836 0x17404a80dd0ee2))) (q (q (w 0x132c22b405d836e 0x1fc206ec4970272 0x15e202ec15900ba 0x14c417e88190a4e) (w 0x282440080fe81c7 0x14c447782fd1032 0x54426d84668273 0xdf420f41b786a6)) (q (w 0x1743cd41db86f6 0x9fe34284fc80bb 0x18b2140c2ad03d5 0x7e4141c00f0032) (w 0x10d420383d303f3 0x226c3a683f70816 0x429d86951036 0x1c40f58322850b))))) (q (q (q (q (w 0xa1e13a82b9055a 0x3400988b50429 0x85604a8287002e 0x9d615a88a304e9) (w 0x562144c715050d 0x104c02e8285042a 0xa1620786da842b 0x1143a1828b813a)) (q (w 0x206c2bd83ed012a 0x14ec4fe869500e2 0x11600087110e9e 0x34009840f0035) (w 0xa2404e8287002e 0x854022827502b2 0x182200dc05d0826 0x25401b8045813a))) (q (q (w 0x1c842ac8928806f 0x1f0441988c703d6 0xb840f54215856a 0x1e92146c3250642) (w 0xa3415681a703d6 0x6c01b81588537 0x26740d6401b80ba 0x6ac17f89da806f)) (q (w 0xdc29182670547 0x111a01bc555130e 0x6c44ac42a58872 0x148c123871e854f) (w 0xb4e05986fc8557 0xe941f38a030359 0x208c29182ab026e 0xa9c4f1826704d6)))) (q (q (q (w 0xb7617f89dc835b 0x1dd40d681ab05a6 0x43a38413054e 0x1d7a169c0950e3a) (w 0x3fa169c2d30f9a 0x56203bc07701f2 0x6c02e879d05a6 0x17602f86c88037)) (q (w 0x24da02fc0b3110d 0x71c16180f981a6 0x23f41348455048e 0x22d42be813d13c6) (w 0xc1c00087590f0e 0x25412680050036 0x206c1f48025066e 0x71e47885350d2a))) (q (q (w 0x28600780150141 0xcdc12988b50af9 0x206c1f683e9012a 0x24d43ac853b0d2a) (w 0x71e00d8001038e 0x95c4b081a90621 0xa7c0a885dc8587 0x36c13782c30532)) (q (w 0xedc45a857d087a 0x43ac805f0762 0x8e405981db0b22 0x1a0c27240db8cb2) (w 0x9bc18c84670212 0x258416181a90366 0x177a137c23904ae 0x9bc169c299053e)))))) (q (q (q (q (q (w 0x15f43e3843d12fa 0x36c1c083f1116a 0x16442cb80b30b8a 0x21405a82390cfa) (w 0x1e1c3b8809d0132 0x184c00280010eb2 0x218c34f85f50bfe 0xfa401280950d26)) (q (w 0x14ec34a881b07da 0x28206dc01b038e 0xb7e02f83a90812 0xbfc17b873d0121) (w 0xff405084e70af6 0x3942be80dd05be 0x2cc38581db081a 0x27404286f10cb2))) (q (q (w 0x24d43ac87870ee2 0xfa419b80db0f1a 0x14ec34a881b07da 0x104c0008005038e) (w 0x25c0b240db8036 0x94317810d0b22 0x23c4113893481cb 0xfdc03188b5012a)) (q (w 0x43600087590afa 0x9b435681470221 0xfdc03186c68223 0xd3c1a987c7038f) (w 0x1a5429a89350222 0xfa431c881b10c6 0x1d6400d843d021a 0xa52086c0db0002)))) (q (q (q (w 0x36c08687d3031a 0x1f1a086c0010eb2 0x4e445a870b01ce 0x206c1f683e9012a) (w 0x43429d87710d2a 0x36c3ac87b50fe2 0x177206dc4130002 0x4840e484470986)) (q (w 0x8fc13382690356 0x4542f58591046e 0x218c34a865f0872 0x6aa086c53b0d26) (w 0x132422b411189d2 0x8dc2f54115892e 0x21ac4d481f88273 0x105c02f41f987ee))) (q (q (w 0x7e437b82278836 0x1d143a684070816 0xac06d80010eb6 0xb7e45a8834847f) (w 0x1a4c040c8630101 0x22d437242e38a76 0x22d408687c285cb 0x43601b827d0056)) (q (w 0x1c02174c8b50e61 0x43441082ab064e 0x9f421e8307011e 0x22d4380410d812a) (w 0xffc08682e885d7 0xb7c171805f082e 0x36c00d8413012a 0xcfc1a0823f0056))))) (q (q (q (q (w 0x86a02fc43d0676 0x17c0ac410d87ee 0xbfc3f9405f8292 0x9a40d585230556) (w 0x56609e827d13c6 0x125c0d58155030d 0x4c02a878311e6 0x2a447886750b0e)) (q (w 0x4f41968159012a 0x1e243a2877d0aaa 0x3fa10dc3070002 0x24417b857b03e6) (w 0x8fc2698560847f 0xaae2aa82dd0356 0x43a78711108e 0x1bdc17f857a85bf))) (q (q (w 0xa5c0d5876309d2 0x103c36d82df11e6 0x1c443ad874f0aaa 0x1c0a16fc4130002) (w 0xa5c0d5876305ba 0x56420781ad0dce 0x21a171c27d060e 0x1f5409e89e311fa)) (q (w 0x25420982df05c6 0xbfc42342df866e 0x23cc0d584e90af6 0x1d6c3a787550aaa) (w 0x2cc38142e38e22 0x5643e7803705db 0x94c441415984fa 0x161c17181590faa)))) (q (q (q (w 0xfa404a833705be 0x14ec34a881b07da 0x104c000805f0436 0x17e06d801b060e) (w 0x5662aa853103f9 0x1a540ec881b11d1 0x4388875b0a76 0x7cc42241d9848a)) (q (w 0xcd40e5805511b6 0x101c199852b023e 0x14c413880a310f6 0x72e0ec8615048a) (w 0x226c398881f064d 0x11220f9c7d507d2 0x7cc31f866105d2 0xa5409087d50872))) (q (q (w 0x72c0c6824504d2 0x36c209805f03b2 0x63604e84c680bf 0x1a5440d83ed0eba) (w 0x76606d805f0a76 0x80444581d709f9 0xa6414f85dd059a 0x17ac21f844104ae)) (q (w 0x8e4040888707fe 0x22d448740818b0e 0x7ce20780da83af 0x7f63a188b50b45) (w 0x76c44d80810191 0x19642c880b30dce 0x21405a809d0132 0x104c00081f303fa))))))) (q (q (q (q (q (q (w 0x1a7c2fa85ff000a 0x25434d86850d26 0x206c1f683e9004a 0x6c02f853b0d2a) (w 0x2cc37c408183b2 0x7ce24b844e8193 0x4d43b688070a3e 0x84402541fd887a)) (q (w 0x161c00081a5112e 0x86e16e823e834b 0x21ea166c4f109a6 0x21c28f84371416) (w 0x65c1f8823f0386 0x13c419b82cd1046 0x21e20983070e2a 0xce404382270df1))) (q (q (w 0x3e445a876503fa 0x1406d80010e86 0xcdc04a869310c6 0x206c1f683e9004a) (w 0x6c02f853b0d2a 0xa12043c08103b2 0xa7c2ee40f98002 0xfc40db826f0532)) (q (w 0x184c0008587034a 0x1a4c43187f90bea 0x1a6c342869d0c4e 0x2142c8867d013a) (w 0x170c2d2869f0166 0x26429d80b50b16 0x45414b802c832f 0x65c20786ed11e6)))) (q (q (q (w 0x2cc0ed85e101f2 0x8e404e80990cb2 0x10f40438085016a 0x36c2aa81d90102) (w 0xcdc34f85f5000a 0x206c1f683e9004a 0xb600d853b0d2a 0xb4040c0450ee5)) (q (w 0x14ec34a881b07da 0x4d2016c05f01b6 0x22d43e140878a62 0x31c07380f50eaa) (w 0xfb41f48095013a 0x21c29d86951036 0xb401580010e4a 0x21e20980db00be))) (q (q (w 0x22d43b2833901c9 0x1d0c353841b082e 0xb4015826d0002 0xfa4478809500be) (w 0x161c29a86951036 0x31a072c01b010e 0x75c14240f5871e 0x39404e80f501ce)) (q (w 0x1a5404a881b07d2 0x21c2c3853511e2 0x36c00d80010056 0x1141f6401b805a) (w 0x1dcc29d86951036 0x6e06d805f0036 0x9f445381590355 0x1f1a016c24512b2))))) (q (q (q (q (w 0x6aa02fc759116a 0x55c433408785ba 0x19bc0218a0e81b7 0x864111809081cb) (w 0x3d6057859081cf 0x3e631e83750f1d 0x24209ac13d1139 0x1f220acc2f905e6)) (q (w 0xa320cbc81f06ea 0xa0411a41a58576 0x70e059870c836f 0x1d1a070c09f01c1) (w 0x43a18745122a 0x7660c7820483af 0x1d720edc121088d 0x7f638c8775040e))) (q (q (w 0x14c413d88a71209 0x2a431a4205848a 0x24540ab82050146 0x75c0fe824510ce) (w 0x1d7c144877083fb 0x75e0fe81d7040b 0x10a417882dd0011 0x1d1c3a180b30dee)) (q (w 0x1e42004c0010e22 0xfa419b8253044a 0x81c13a873c83fb 0x1e6c01b8796840f) (w 0xcb43c88593079e 0x16c02a86c30c6a 0x1c7405c8a090086 0x215c31c42258852)))) (q (q (q (w 0x89404a822787da 0x2cc10386fd01f2 0x81400d81d70012 0x1c62004c1d70012) (w 0x46e08e811b10ce 0x20d208ec8b50dc5 0x75e19b878304a6 0x75c14a82710af9)) (q (w 0x28c00a862c840b 0xa4c21284210816 0x9140da81cb114e 0x46c00087450eb2) (w 0x81e1a9877a8397 0x89612288a70369 0x8d63fc83f3040e 0x8fe08d85350d26))) (q (q (w 0x8141f482350c71 0x46c45a823f0b0e 0x1e0c0e38206840b 0x261c3284235869e) (w 0x6d413c81570cae 0xfcc11a8531048a 0x23c431c85870ff2 0x25405180a907da)) (q (w 0x46e08d81cb040a 0x226c3a784c90555 0x102c41181f90e9a 0x10a416e81ab080e) (w 0x72e38887590dee 0x10a40d682bd0435 0xd4c38041ad84fa 0x10a401b81ac83f3)))))) (q (q (q (q (q (w 0x22d4167827d03f2 0xfb41f980950396 0x1a54349881b0ff2 0x408d80b30a76) (w 0x2600d8009060e 0xfb41f980950239 0x1a54349881b0ff2 0x400487430a76)) (q (w 0x128c28840098036 0x81c1f9403787be 0xa642ef411b8ff2 0xf3c4e8411d92c2) (w 0x72e0a38462835b 0xc6418982090591 0x20c0844105820a 0x7e614287588107))) (q (q (w 0x412102c3530dc9 0x812082c1ff05a6 0x7e445a82cf081e 0xfcc04e80950002) (w 0x6c29d86930ff2 0x5414140098012 0x8161bc87c683ff 0xfb2103c015049d)) (q (w 0x14ec34a881b0012 0x82617080908013 0xad4115831f1316 0xd044b7421b890a) (w 0x40cb875a846b 0x1fe41f983530012 0x2600d853b0d26 0x43888095037d)))) (q (q (q (w 0x65e1f187448037 0x1a5440d801b07d9 0x43a387430a76 0x1e1c12288028037) (w 0x20ac08c8137117a 0x54c29e41bf84d6 0x6fc15a897b0f0e 0x93e10a8786847f)) (q (w 0x1c744ac87790355 0x6de0db828c84a7 0x1cec075c0eb0a69 0x854457857d02fe) (w 0x9ac4f18119116a 0x312137c0090ac6 0x206c05a80c58b36 0x5fc39d85350d2a))) (q (q (w 0x17c457809b012e 0x9bc15a82b30e7a 0x158c0008095047e 0x107420c84150056) (w 0x1cec478405f8012 0x158c10a88af02fe 0x228a02fc05f0012 0x6c02f819d12f6)) (q (w 0x4ec124863480bf 0x31209dc26b04ce 0x2e204dc09b012e 0xcb431a80c580b6) (w 0x206c05a809b11aa 0x22d43c7802b0d2a 0x144c25f844a82ff 0x164c31f83c70cc2))))) (q (q (q (q (w 0x6760c0812103fa 0x1e4444c82690086 0x18d419682490172 0x16043cb8219018a) (w 0x6ac25d817f0a6a 0x94c3c787750276 0x106420a88b511de 0x2420e86fd0e3a)) (q (w 0x4f408a417f8f36 0x1e420fec3371132 0x242211fc13d0e66 0x149c12381cd01ce) (w 0x73638e823f04ca 0x98c0aa82190309 0x18e443181cd0356 0x15943cb81fd07de))) (q (q (w 0x3e41af88f10b02 0x28c054863500aa 0x1c743cd817f012a 0x17e004801b00be) (w 0xc84192821f02cd 0xab40f5819e82ff 0x1dc40bfc17f0572 0x17c38a875f0df2)) (q (w 0x17e00d8009083a 0xc720e6c2e70411 0x2e40b3826b02fa 0x9ac09b81191272) (w 0x826419873a82fb 0x6fc136821502f9 0x24e20bec26b0232 0x1cf40f5850d033e)))) (q (q (q (w 0xad415882a912f6 0x3020bec01b02fa 0x6fe32880550886 0xfca10fc8a30429) (w 0x14d434987f9037e 0x242b1821f0412 0x55402a8184837f 0x1cf432881eb0413)) (q (w 0xad4154897b04c6 0x5f405180a9037e 0x7f20bec05f0036 0x9820dfc337021a) (w 0x6fc1f5834f038e 0x4ea0fec5810f2e 0x674134413b91de 0x18d419682490f22))) (q (q (w 0x2e4021805b00aa 0x16043cb81bf01ce 0x1e6c09d82af0112 0x5f438e88b50f1e) (w 0x4ee004801b00be 0x1a4c3fc892d01f1 0x2543cd81fd0a6a 0x6c004817d0276)) (q (w 0x2cc3ae405f80be 0x1dc40bf86f90536 0x17c00d875f0e2a 0x1d1405a80f48037) (w 0x1c443a4882b035e 0x6ac488819680bf 0xcf41c2862f00be 0x2e402183670672))))))))) (q (q (q (q (q (q (q (q (w 0x11fc3a6875907e2 0x1a7431383070ac6 0x1c443a485830a6a 0x1bdc20c84150826) (w 0x17e0008009083a 0x17a07ac3f711ad 0x17e004858300f6 0xcf41f7801d06cd)) (q (w 0x4ee19e85b4803b 0x1d3202fc05f0035 0x65e1a9817d88fe 0xb442b8845f1159) (w 0x1a4c3fc83f3100a 0x67600485830a6a 0x18b407a83530e99 0xfcc0cb80a30152))) (q (q (w 0x1a4c3fc800100be 0x2400d85830a6a 0x65e45a877a80bf 0x22d405c805b0c65) (w 0x65c3ca82e4837f 0x216417c82ea83fb 0x65c13e89590356 0xce40b2421f91be)) (q (w 0x206c1f48419082a 0x6c2c185350d2a 0x7f446f41658012 0x25620b2c05f02ca) (w 0x15f438189110356 0x1b020fec27d052a 0x7f40eb8a09079e 0x26c049803506d2)))) (q (q (q (w 0x1a74313835f0676 0x106420a841d0826 0x206c1f4802b00be 0x6c2c185350d2a) (w 0x87c0b280970012 0xd602f8009083a 0x59619d835f03f9 0x23bc19680c50ce9)) (q (w 0x3161af8165106a 0x87a0b2c15904e5 0x206c01a83ef018a 0x6c2c185350d2a) (w 0x17c004841d0826 0x6ac0f18184806b 0x160c03d8034818b 0x7201ac0090036))) (q (q (w 0x1a7431386951036 0xfbc04d8936803b 0x1a5440d813b003a 0x242c18535015e) (w 0x1ef200ec0b50036 0x23bc0df41d7916a 0xfa419f81d7065a 0xac036859b070a)) (q (w 0x1a5440d88f1016a 0x160c29a80af00be 0xd400d83f1003a 0x2420a84190056) (w 0x2400d858300f6 0x242c18088803b 0x163a01ac01b003a 0xcac34a881b00da))))) (q (q (q (q (w 0x1a4c3fc83f30072 0x242c1808f0a6a 0x75c14a819680db 0x166c012817a8113) (w 0xecc0448461070a 0xb5c28a854d0ae2 0x197c40d806d117e 0xcac02f88050d2a)) (q (w 0x1a4c3fc83f30072 0x7404780350a6a 0x23c4004801b0b06 0x1ec004801b0b06) (w 0x674004801b0b06 0x3aa00ec01b003a 0xd6004801b0b06 0x1db4403843703e5))) (q (q (w 0x24c1b483cf12c6 0x16c33d808d0276 0x2e447786bf0086 0x1a4c43180951412) (w 0x160c29a869d0c4e 0x106420a87610036 0x1d9419d85a3066e 0x43a1800906f2)) (q (w 0x160c4788035003a 0x84a01ac0090036 0x22d202fc423084e 0x43a1806d812a) (w 0x1fe41f986e311e2 0x6c2c185350d26 0x6e01a801d0012 0x1bd437e81d10e0d)))) (q (q (q (w 0x1a43e9401d8e16 0x1a60bf8774806b 0x8e07c80230f85 0x1ee39a81b70f2d) (w 0x22642be872b036d 0x2364a883108113 0x374065815901f5 0xcdc207857d0ca2)) (q (w 0x1caa047c8ef06f2 0x23c08c873d022a 0x103c3f4408f866e 0x5d40b2408f811e) (w 0x1b9c37680dd022a 0xcdc04786d90de2 0x277c42d808f80b6 0x1a4c04a8099013a))) (q (q (w 0x6c004853511e2 0xcec19c833d0652 0x32e39e81d48127 0x25404e808f13bd) (w 0x104c04985810036 0x52419d8009082a 0x46408a873c811f 0x3ac18d816481d7)) (q (w 0x1ec39d40dd81ba 0xfb431c886301ba 0x15940448353011e 0xcec04985830b02) (w 0xde419b84130ac6 0x1ee00484150292 0x8a044c09d121d 0x22447885830b02)))))) (q (q (q (q (q (w 0x6c1bc807b040a 0x27406340238012 0x7203dc01b11e2 0x8c03d85830b02) (w 0x1a200ec009083a 0x63400d40238e32 0x1e1c011858311e2 0x74004841d0df6)) (q (w 0x8e26f84fc803b 0x1a63ac828b07d9 0x7429d86951036 0xfca00ec01b0002) (w 0x32c378407b8ff6 0xd4c03d408f8e76 0x3e4393829a80f7 0xfaa049c379040a))) (q (q (w 0x69437640c786a6 0x3ac39a40cb83a2 0x23e065808e81bb 0x1f1c3e189f90dc9) (w 0x71404840cb8f1e 0x1e1c4fc878281d7 0x41402e40f98eea 0x165c42b80930172)) (q (w 0xfcc01c80e10b22 0x1a4c30987f9116a 0xac00e85350d3e 0xfb404f8099012a) (w 0xb6a01cc01b128a 0xd406e808f0dae 0x160445a80cb0676 0x25404e80390b06)))) (q (q (q (w 0x25141f483ed066e 0xd600d80090ac6 0x1a4c04a8857032d 0xd400e853511e2) (w 0x18e401b811a8073 0x2740d383ed03e2 0x8ac36e83250646 0x16043ba878301f2)) (q (w 0x1c643c380390b06 0x7400d8009006a 0x25442b817c806b 0x1a4c34a881b07da) (w 0x7400080350a76 0x20c40418930803b 0x47201ac2d11292 0x1f1a01cc2c3053e))) (q (q (w 0x16c319801702fe 0x1c043c789df11de 0xe202ec095116a 0x1411c82d1006a) (w 0x22d4065403584da 0xe5c1cd80350c92 0xe14027833f073a 0x420a84190276)) (q (w 0x20142d685f50c26 0x2cc34d86850d26 0xfa4004869f0bfe 0x165c042809d012a) (w 0x162c2d285910b8a 0x9b400280b5013e 0x1a5440d83ed0132 0xd600d801d0a76))))) (q (q (q (q (w 0x25445a890f0f8d 0xd41f983530073 0x1a5440d83ed013a 0x6c29d86930ff2) (w 0x1a5440d800100d2 0x7e201ac01b0a76 0xfb409d809d0072 0x105420c80af07d2)) (q (w 0x9b400280b50002 0x6c29d86951036 0x7e201cc009003a 0xfb404e835300ba) (w 0xd42c1803907e6 0x1a4c40d87f90166 0x6c00e853b0d2a 0x1cb2004c0010012))) (q (q (w 0x12c429a869310c6 0x86c3eb401b8966 0x160c2c087930fbe 0x243a8872f0036) (w 0x8543ef401d8002 0x15b416880358f26 0x1cbc29a8693100a 0xd201cc4b1096a)) (q (w 0x1d4439780390b06 0x1d4201ac0010012 0x743df800106f2 0x243b480350efe) (w 0x12cc25881ca803b 0x12cc258872c806b 0xd413c40398012 0x14d401ac69310c6)))) (q (q (q (w 0x261c3eb404f8012 0x6d43c985870fbe 0x14c4122804f122a 0x1f8c3b4872f0efe) (w 0x27d2027c009003a 0x25fc1f787cb012a 0x9a40ed85e080bb 0x12bc1f68095004a)) (q (w 0x13c12087a706fe 0x17ac11b805d0072 0x206c32f84b3096a 0x218c00087510d2a) (w 0x243b485350d26 0x432012c04f016a 0x1cb402e87bf066e 0x197c2f58863046e))) (q (q (w 0x1f5c34a86931036 0x12c425a85870a76 0x1da400087510966 0x9d43c940398012) (w 0x1d4401287df0072 0x743f187690002 0x6c3df401d8012 0x43a88095116a)) (q (w 0x1a4a000c8f10012 0x6e11c853b104a 0x14c434a81390069 0x12d42c187e30a76) (w 0x6c3bf80010966 0x1f5a012c009003a 0x1cbc2c087df03a2 0x1dfc012879301e6))))))) (q (q (q (q (q (q (w 0x2400e80010036 0x46444287148003 0x6e25288b88013 0x99c3f689110355) (w 0x5642768245012a 0x7604a8245114e 0x1c22012c9ad0edd 0x24012801d135a)) (q (w 0x104c000841d012a 0xd61fa880a803b 0x43f7802d0fd9 0x6ba016c9ad012a) (w 0x104c0164039812a 0xb40008024805b 0x22cc03d401d803a 0x22d43e2833b004b))) (q (q (w 0x7414a80010fa2 0x158c0d7402d812a 0xc1c04a852f0012 0x20540f7402d805a) (w 0x126c371876707e6 0x6c38d876d0226 0xb43b7852f003a 0x6d43f7401d8002)) (q (w 0xb604a8245114e 0x14bc45381b50071 0x2540008245005a 0x26cc3b7402d860e) (w 0xb401cc7730002 0x7604a8009003a 0x2543cc89690fd9 0x229c40181ae805b)))) (q (q (q (w 0x24016852f048a 0x1dba016c563012a 0x254016804f940a 0x1fbc48a8798805b) (w 0x1a60da879c80bb 0x229c03488c511a5 0x91402e852f04ce 0x74016804f012a)) (q (w 0x2600080950012 0x22d43e283af12cd 0x414a87d1048a 0x4dc4168490803b) (w 0x13e13180c4805b 0x1f1419b810d0f5d 0x48421c896710aa 0x13c09a889d0fa2))) (q (q (w 0x210c0ab82790fda 0x2a405187b300aa 0x740008739048a 0x36c3d9401d8012) (w 0x7202ec0a90146 0x6ac45b401d935a 0x18ec0f7406984ce 0x1b8c3b388d900f7)) (q (w 0x44c3b687650936 0xe4297871b0036 0x2400e80010ede 0x6e122805c8013) (w 0x1f1200ec04306cd 0x109c352403986f2 0x864275850e80bb 0x1eca041c1ab0abe))))) (q (q (q (q (w 0x21605180a900ee 0x109c1eb808303ea 0x1ce4203840b0d4a 0x23ea047c7ed081e) (w 0x282405c86d10086 0x102c3528427010a 0x103c04787e7080e 0x226c31f86250cc2)) (q (w 0x43f680390676 0x24e21586a4811f 0x1e1404780b30e11 0x26a047c0090002) (w 0x16c3d940c5882a 0x1142065c8ef0172 0xdda06dc4c9092e 0x21435240dd893a))) (q (q (w 0x304203840b085e 0x32c05487b300aa 0x242065c40f065a 0x406540e19156) (w 0x1f443f680b30e12 0x240008785011e 0x173447c80e0811f 0x61c0c581e10356)) (q (w 0x4f4031849d0197 0x3ce02a80c081c3 0x194207cc4a10a91 0x2f405180a901e6) (w 0x169a07dc08f07f2 0xfba082c2690a46 0x20d43c1835300f6 0x1b841b3407b8ef6)))) (q (q (q (w 0x18ca089c33b06a6 0x18fc312811301e6 0x28c05483f907da 0x1a22079c105012a) (w 0x6b418a81158c26 0x7dc10b86cb020e 0x6ac16884d90412 0x1f543e78791052e)) (q (w 0x3e42d382150f5e 0x1b9c39583f91366 0x28c0548631081e 0x3cc3de877d020a) (w 0x41633181f481e7 0xcec21c87370891 0x47633184488237 0xfe42a48181017d))) (q (q (w 0xfe407c87ae817f 0x169c05f8263026f 0x3ec047800901e6 0x4f441380ca8013) (w 0x15419a8888817f 0x4f419680bf00b6 0x3ec04780090936 0x1c02004c08f006a)) (q (w 0x1aac485841301fa 0x7dc10b86c9020e 0x1e40aa8209009e 0x4c02a80150356) (w 0x28c054863301a2 0xabc14b86e504d2 0x30a009c2b50f1e 0xb44009818104c6)))))) (q (q (q (q (q (w 0xad4203840b0f1e 0x148c24d840f0f5e 0x3e42d385490f86 0x4e434877b0f92) (w 0x114c22880310745 0x150c28f852304d2 0x118a018c49b027a 0xfa203cc4db02a2)) (q (w 0x18ec1f440cb91ca 0x1db43b385a303de 0x152407c87730936 0xd437183f91366) (w 0x400480d18ede 0x8601083ee8013 0x193433686b31185 0x106427083f30c96))) (q (q (w 0x6c15340f386ae 0x48408d401b8e72 0x91414a82690fa2 0x1f4419d83ea8273) (w 0x13c3848135083a 0x15413c802d02ca 0x28c3d9884302ae 0x1ce41a98139012a)) (q (w 0xe40008615048a 0x1e143f6801b0fde 0xfe407c401b8002 0x13e4d68783005b) (w 0x161409ac9ad0f11 0x1c6412787748273 0x13c4d98139135a 0x20a00dc0090036)))) (q (q (q (w 0x13cc399408387ae 0x28c3d9414990c6 0x55611587e682a3 0x36c02d80550669) (w 0x4f41968497017e 0x16e1a987c480ab 0x1faa049c42d0125 0xb404740bf9366)) (q (w 0x18fc312811282af 0x126c3e7889b0227 0xd41fc87c30a92 0x242c2808f02ae) (w 0x32c0a4863882eb 0x1cc43e484391136 0x126c25289b30faa 0x5d40ab80bf141a))) (q (q (w 0xfba004c009011e 0x48413480950226 0xad440e833b0236 0x15240098523026e) (w 0xd41fc85a70062 0x6c136815f0002 0x26047800901f6 0x26004800101a1)) (q (w 0x267a009c35b0029 0x102c109401b87ea 0x134c0b34031880e 0x2142047c5610642) (w 0xb5404640d1825e 0x97c096812f0d42 0x183435786430bea 0x1fb2046c3ef0f6e))))) (q (q (q (q (w 0x80401140fb8002 0x215408086388047 0x254502410187de 0x46e47b83f28227) (w 0xd9a096c14710d9 0xee2097c0430276 0x1acc0bb41378a2a 0x51e325864d0cda)) (q (w 0x432071c42901c5 0x5261ef81c702c2 0xc3a0abc3f513a9 0x10a450c4161858a) (w 0x25402188a882eb 0x5de1fc8a050182 0x5ee21c81131399 0x126c2be835302ed))) (q (q (w 0x3ec01a87c7141a 0x5f61ac86fe81f7 0x3da0c0c3bb1331 0x13641a98863100a) (w 0xd4c0a383f281ef 0xd9a0a3c7e70fde 0x17fc31287ff003e 0x190c31f829f0532)) (q (w 0x8e442883ef0916 0x10542a6819a8317 0x2d4057818b0276 0x636168835301e6) (w 0x65e1a7833707d5 0x4ca0cdc5a10621 0x4ce12c825b053e 0x3420cec33f0469)))) (q (q (q (w 0x40404640d18682 0x8f40ce85190a2e 0x17742608022811b 0x156c2cd8591070a) (w 0x190c14f82990bea 0x1a040ce83ef0916 0x972011c08d0342 0x1a92046c8550a32)) (q (w 0x1a92080c4070816 0x102c21a84070776 0x13e44e6419d9012 0xcec12c830f0a32) (w 0x1c24081887b033a 0x14c43f982c5071e 0x1fbc20786ef0542 0x1c220cec0010b0a))) (q (q (w 0x1e640bf8287119e 0x103c37741a58e72 0x40d7c09d035b 0x1b441108164836f) (w 0xc5407481070e12 0x234090818503ee 0xb1420786ef0542 0x4b41b382730086)) (q (w 0x184c2fa88630c4a 0xfbc32186390c7e 0x1ce41bc87c50676 0x3a60db83f10002) (w 0x5961f7884d0119 0x141c005828f0ac1 0x6140c3822301ce 0x1bbc150808d0242)))))))) (q (q (q (q (q (w 0x9cc02187e7081e 0x18940968367033a 0x18fc30985f510c6 0xcec1f786430c72) (w 0x1ce41bc80e90f8a 0x6940db83f10826 0xa840d6400b8002 0x1a92073c48b011b)) (q (w 0x202420589a9080e 0x39c19d80e98f8a 0x1e1411c80b30e12 0x240d281b70016) (w 0x94005c00101f6 0x1b43e2833b012a 0xcec06340258002 0x9400580010072))) (q (q (w 0x9605987848017 0x5fc14d806d8e12 0x3fa096c799018f 0x21c42848159078a) (w 0x3fe24b84c907ae 0x18e407f80f70fcd 0x101c20583ed0d4a 0x1ce43f7841d0e12)) (q (w 0xde43e284130fa2 0x16f41f640f78002 0xa8408180ef01b2 0x103c07186ef0e12) (w 0x43c281af01ee 0x240d780fa81b3 0x1c09940e38002 0x3a419e85970b9e)))) (q (q (q (w 0x2bc38480e301ce 0x36411c80b3016a 0x2c3d8800902be 0x51a06cc00101f6) (w 0xe43f787e70b0a 0x16c1f940e38ac6 0x18e41e087f9038e 0x2741eb83ed0a12)) (q (w 0x101c20586ef0d4a 0x38c24b84c9081e 0x18c06e405b8002 0xfcc1a987c51012) (w 0x1fe443d83bb0782 0xfb43528639084a 0x1bbc04e84070816 0x16c3f78531081e))) (q (q (w 0x16ba02dc0010f0a 0x103c377809d000e 0x16c071c23901bb 0x2c3e8800901b2) (w 0x3ec096800101f6 0x44c005c0010e72 0x36607c87c280b7 0x10d2073c63907d1)) (q (w 0x4dc1f940ef87f2 0x3de26c835302e6 0xd9c1b283cd0095 0x166c31085a5070a) (w 0x62c06881a10b16 0x362025c02b0276 0xfc402540d19012 0x106420a80b5015e))))) (q (q (q (q (w 0x36602d800902be 0x17ac2b9845b1129 0x19342a685ff0d66 0xfcc025864f0c8e) (w 0x2d4057835301e6 0x8e416880d101b2 0x57c0008035009e 0x12e02d800b0012)) (q (w 0x1df2068c0350ef5 0xfe42a4849b00f6 0x2c1af84f1135a 0x34203dc04b00b6) (w 0x4068c809107e 0xc0203dc07b0016 0xfc40d086690d5e 0x1ec168804b00b6))) (q (q (w 0x26dc0d086ae81b3 0x12c2c2805b01b2 0x1202025c07b05a2 0x27342ce86210cd2) (w 0x81a02dc33b0872 0x16a03dc4070816 0x126c1a987d5008a 0xd405f85490f92)) (q (w 0xd64d9802d07f2 0x1674310801d0171 0x3ea00ec3530676 0x24025800b006a) (w 0x12e24d8a0c806b 0x16c2d3852f0efa 0x3441a9804f0226 0x36c39a404f8002)))) (q (q (q (w 0x2cc38040b98232 0x202c3c7872702fe 0x5da05fc5331012 0xbb4068c3530676) (w 0x1cac055801c81b3 0x3640bf8017001a 0x36004804b049a 0x1e5c2a4805b1039)) (q (w 0x1b7c01683f9013a 0xd4c299815f001a 0x103c004804f017e 0x36431851a8013) (w 0x4a40ca825b0bda 0x49c05b40178472 0x5ac19f817a803b 0x153c11683570b6e))) (q (w 0x9640f780790a9a 0x17d4431868b0cc2 0xfb432186390c7e 0x103c21c86db013a) (w 0x20a44bc87550e9e 0xb611c802b0e9a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,991336),(1,262463237744594295481530728452),(2,1491011),(3,2531348),(4,1139547606264643648),(5,16644382824),(6,1022627936686865619634853584932),(7,119860593524869),(9,981896882443313287),(10,119860593524871),(11,4685927888524717400084),(12,119860593524883),(13,140204444549321),(14,421971238626495623837783361260723659489286),(16,186918318972933),(17,95792573233500768411877307777189289287049259524440070),(18,136351656640543),(19,33249297417062336535273510),(20,8412530547011919970441),(21,67),(22,42041886102675514252357155563120271400),(23,103366241173637),(24,139102046814260),(25,1026921332502495380),(26,92915846938689),(27,1085498365570318505),(28,136350784225352),(29,15237582624165951103017),(30,12101532526851450544135),(31,32988906012701),(32,132506051084433),(34,1144053402029170709),(38,421971238626510478211339006128324262019076),(41,55530236706857),(42,1139543212245295273),(44,118759403692165),(45,4169432590549841920020),(46,9150589483137300160632),(47,1004414879170551860),(51,13208364209914352427049),(52,475426707971995715189270085780),(53,487301963811341286000979146616945768546308),(54,136351656951928),(55,402911936814884170552430212050848497844228),(56,1148524020670759074),(57,16979419164),(58,869294244757758097),(59,67103426701360601070977159),(61,139102046830646),(62,7261870199318887070955812499660841),(63,15238406774648604123174),(64,1144053405653647381),(65,76473450353617862166651042),(66,5030587292977151910263733504614520),(67,77078356052836940193743007),(68,1139520661719785493),(69,14966907014),(70,9335169459979681243189),(71,76473782494092580233691295),(72,102266259734690),(73,9408956492908697215096),(77,6896281735733605406964057800613894),(80,138553096519884),(82,138553096544457),(92,9335083949867857633392),(98,56494765949350591555292981641659719686),(99,9335169500118835806328),(100,98966650150964),(101,486445941139456068),(102,1148557009711145167),(103,17614319630945720442027993338986151940),(104,136896177807433),(106,3300654586387531112788223635154066083208544260),(107,792320313167227023218662678549),(109,9335137994716478775460),(110,9335169459979681177650),(111,13134550210374361489413),(112,9335083936124767641762),(113,9335169459979681194037),(114,13245379295251911983172),(115,3375172),(116,1139547055837872200),(117,1067455377946484898),(118,8892393620597372477639),(119,16711925968),(120,1333122667058069511),(121,69825968332862),(122,1646727),(123,4722938502151708328009),(127,5132046386042002630203142768443551),(128,139104865599608),(130,76471494881629913486237764),(133,1144036359599423560),(134,132504641634473),(135,15302434965),(136,77078356138432821441503394),(137,2039829),(138,3023169),(139,13208440776057900425257),(141,1540335536836821062),(142,468429893160960036),(146,11363433064927097757716),(149,8412688185644268560532),(151,446473230579892017467228348887890103779334),(152,10773132750418941878276),(154,139654687866934),(156,9372067456677751300150),(157,262470492037462823644113813510),(160,125906229543045),(161,71335183677961894102401192),(162,1026915284316102788),(164,132505648308393),(165,2150158270166358740993775751208999),(168,9150400294015101599864),(170,9150454352606141546608),(171,136905372713161),(172,860288145685758111),(173,1661888742619365449),(174,95668787273862),(176,11806776430441095626784),(178,31435797858561011438878740),(179,869299742987010207),(181,2292182188181463838263381710028846),(184,1085473625686163615),(186,77078245493997727771074719),(188,105015844151461),(190,32039854976033549621280772),(191,1139516819939541151),(192,77078245493997729314750673),(193,108210298305247859372908582),(198,1427420574925851351199403155952654592936157204),(199,1148522920622260386),(200,1085473625686335650),(201,869298093048455313),(203,109414628179988),(205,2596428236361126722893403149271088),(207,869291496649801887),(208,3416084),(209,1026924081684324520),(211,1139516821281816738),(213,1139514621721690274),(214,139104864895004),(215,1139547053220077589),(216,9408978992213727289506),(218,1148518522441531554),(220,869296994543485073),(225,139648580960311),(227,132504641650857),(230,869299743725289634),(231,1085473625552068770),(232,1139543209829392546),(233,1148557006153900194),(236,1148518521837527202),(238,1139516820879065233),(239,9408979019151762096290),(245,869296994543542434),(247,1612358493171130438),(253,981897982156251301),(255,981897982156013608),(259,981897982156128310),(266,1139516820744904866),(274,1148518522441449620),(275,6308831252),(276,11400556238304780255240),(279,14093889002892771729467),(281,14905541226988472623148),(289,9335079428127563620520),(293,9335025389330349940800),(296,65894168835873787528790070),(318,12148039828),(319,128453091209504457738747952),(322,139099495530524),(325,1139503068258566165),(333,1139516820879122594),(334,911162558709727164256689332265),(337,631425893485965112055130505375),(338,1603340847951945764),(341,631425893449103167247044853919),(347,32946918338680239438708780),(352,130881457452301340566282278),(361,14905446628856040955950),(381,1148557005482770607),(388,1860056472676327497),(403,8412688185644134318228),(408,13826056326),(409,14631461010),(410,124804368744580),(420,112163609419908),(421,71637415128356456089854150),(422,125358017388676),(430,9335097462319832539309),(437,99135754491495030840434705),(444,1646761),(449,96718751587136349269319728),(450,15053020595190753755202),(453,932334193106534532),(455,140204712583327),(469,11400664334043095466032),(478,999917878425141407),(494,1062977070777794597),(499,1080994217999302828),(541,1868003),(550,9335174023512826806453),(611,139100435169308),(618,139654017376430),(631,139654017433774),(634,9335137994715271078064),(645,9335137999664684245168),(653,886454532365473789395949920292),(661,9408979012556504359090),(675,421967748591707827500592728362994609733636),(677,109962438058089),(685,11363649242107861958661),(691,468418346611146760),(693,1720445434923434075),(701,140203706269886),(709,1751936540138848260),(710,3481897),(713,468429891953041416),(717,1842008532686258180),(721,1026930678283411508),(723,2040054),(727,1387144422915194909),(733,36875595075901176875819028),(739,3318049),(746,2109531549725444853037173026586632),(748,3547433),(754,14942340130748496445506),(759,2531625),(762,3547445),(763,2548009),(765,3137847),(767,3547447),(772,139654956302364),(777,3547457),(779,32988905898004),(785,38690312209609749105352712),(786,3481929),(787,3514697),(789,9335178530949804883988),(792,1026900988382969956),(793,900800198816596040),(797,2941269),(798,119309897105472),(800,3514709),(806,3514711),(808,138548264091780),(809,1144034165945630846),(811,1080944183911415920),(816,3481957),(819,2941225),(821,316951037510582239310199111718),(822,3481959),(824,3300664114626700120080608254662740416550551556),(831,124524082295756912652320816),(834,3481969),(835,1769605),(840,881506399244266231986032812052),(844,118759403962501),(849,51177427936563469212387987541813526534),(850,1117012568181407864),(852,14496997523),(860,8412688174648816631956),(861,468429891483238441),(866,71335183677961894706446504),(867,8892303531561723437192),(871,1080943079768596521),(880,1769481),(881,109963242954804),(903,187473511129126),(905,136905372467264),(907,9335137996365948010696),(913,1080962875139153972),(914,1148557008100057247),(918,1612349146718289993),(920,1144039663100477509),(927,1026940575633997924),(933,1144014365272825887),(949,11363487112520941248532),(970,139100503318685),(975,1080983771162443888),(983,9335165022361691324597),(985,1116972980930379896),(989,262463237744544753136515039236),(998,1139516263136403477),(1010,9335183005420965167266),(1017,1148557009710989502),(1018,1080963974248079414),(1019,107901352276055761768742960),(1020,3383639),(1022,3383607),(1023,28318010464902690997973752619012672195767316824068),(1026,3383679),(1028,14563606600),(1031,1121515062927687752),(1035,2548021),(1037,3416405),(1041,140204713017532),(1042,27716837426),(1043,127554691555464),(1044,16712081609),(1045,135802303979668),(1047,977380083239551028),(1049,132504104698025),(1050,1026930678417629238),(1051,119307481186332),(1053,3023207),(1055,16711876791),(1056,140200484724914),(1061,3416373),(1063,1535756613347213332),(1065,9408979023553701380196),(1066,3837377684774584614932),(1070,13577380161132121882672),(1071,3088404),(1073,3383655),(1076,17114800344),(1077,140202229760159),(1080,9335137996364538290345),(1081,139101174366365),(1083,11437553318590417354790),(1084,3449161),(1085,1148557009711120606),(1086,98966516703367),(1095,1531353631249178850),(1097,89464680070542517336350758),(1102,103366375415972),(1103,1950092727203282982),(1108,3837251568591855321096),(1114,13490266260),(1116,136905708339401),(1120,9150454357554480742416),(1121,945894393560854487196217425982),(1125,186923755315220),(1126,1148557005818273957),(1128,2810153),(1131,14497161351),(1136,132506051084495),(1139,130305081442477),(1145,1139548160853319868),(1151,14496702599),(1153,135252212621487),(1158,139103522553884),(1159,139101643276316),(1160,122058073039007),(1161,104465887010991),(1163,1639371844329504805),(1165,38387564029692099004981277),(1168,1135039057156775977),(1173,12953510063),(1174,22952001609),(1180,16912924830),(1181,132504104640685),(1183,314468810017930061361778638892),(1184,10921089541962830520356),(1189,1612358493171130441),(1191,139104327958556),(1197,1319590975911280644),(1203,468429891482976276),(1205,1139516820879220900),(1207,262470492037476332790507159556),(1209,9335165015761937146024),(1212,16711983305),(1214,1396151622304153647),(1215,1603340298196131908),(1216,14093889002892771704891),(1217,9335137996365947805872),(1219,1148557009375109293),(1223,3726557585103036686344),(1225,1139543212245352635),(1227,1396149973036736553),(1228,9408965514404019552462),(1231,140204444549336),(1232,1769493),(1234,57181383237673),(1236,118761148981407),(1238,2039991),(1239,495230423574843420504071676036),(1241,2089209),(1243,14093889002892973293630),(1244,6678478041342865866792),(1247,27985223753),(1248,136905708413157),(1249,227055929729062),(1251,55530236444692),(1253,999903583163113607),(1254,3984965149814424109076),(1257,1603343596999450660),(1278,1148557008569901229),(1279,13134550210372281212969),(1282,2039956),(1283,4501446939737518915604),(1286,2040040),(1288,9335137996365948010660),(1289,136905372770520),(1290,15975452360722967052326),(1294,1387141674270367764),(1295,8892393620597372231855)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xb640d481270ffd 0x10c4cb816f02da 0x68406085f90ba6 0x53411c80af016a) (w 0x2684404802b002e 0x242998809005a 0x67c0dc89ae805b 0x12e15c82ad0576)) (q (w 0x281434386f7011e 0xfe438880b30182 0x3443a785a70a3a 0xfca027c35f049a) (w 0x1ff43fc886300fa 0x18e408983ec80f3 0xb41a9804f00f2 0x213c1f6402d8012))) (q (q (w 0x1343208020809f 0x96c0b4816d0be6 0x174c4cb82d9003a 0x8e401581a10bf2) (w 0x1360578021829a 0xfb203ec02d0f99 0xd4c03c80ab8c72 0x2d403e80af0042)) (q (w 0x86004802d0e8e 0x1dea016c12912cd 0x15242a183fb0a5e 0x1df4249878280fb) (w 0x2fe29784c6816f 0x346010809d0b4e 0x3663bd84990ef9 0x18ac1f3855f11cd)))) (q (q (q (w 0x4a441484990816 0x14bc3a2877b01b2 0x202403e85450a3a 0x68432340f98a66) (w 0x194025819281f7 0x1a1c06086fb10fa 0x3ec1f9841d140a 0xfe42d380bf01a6)) (q (w 0xd4c1af824d0e32 0x2406889ad01f2 0x26b43ba40d18042 0x32010c02101a2) (w 0x111c332865d0bb2 0x3611c84390252 0x70a038c9fd00e1 0x15840e0832102ce))) (q (q (w 0x1bcc3c482bb10e6 0x1474296852f0e82 0x32068c09d0b4e 0x1f54094862b097e) (w 0x1e241fd85490932 0x14b4297875b0f92 0x592069c5a70a3a 0x46a07cc33b0252)) (q (w 0x17b419187f903ca 0xae40d3825902ce 0x2cc386808f052e 0xd4c01682390faa) (w 0x14bc3ad87410f12 0x34c2d3851d0a5a 0x346010800901a2 0x1fca03fc7fd00fd))))) (q (q (q (q (w 0x34e2aa85770786 0x1e7207dc3fb10d1 0x8601080d11366 0x14cc068c8090a89) (w 0x127c47383e68237 0x20bc1d285490932 0x14cc13385610eca 0x2cc4d486f8825b)) (q (w 0x1d9441781338062 0x14bc09682b50eba 0x25408d851d0a46 0x1db2096c0210a66) (w 0xfb424f86390076 0x1d743b2882f0a92 0x14cc4b987670e86 0xfec226403b8a5e))) (q (q (w 0x1d94404844c826f 0xee299803b12f2 0x1dcc3e4813712e5 0x19a201dc11b0076) (w 0x10e439184630342 0x25e42a48767093e 0x1d943b9882f029a 0xec15a87430eba)) (q (w 0x14cc096811b0a5e 0x41201dc0210012 0x168c35d41058676 0x1d0a08dc35f0ece) (w 0x25cc3b385a30d76 0x23c064412d86be 0x1132047c7150eba 0x1474096808f07f2)))) (q (q (q (w 0x1be2047c5a70a5e 0x2cc34380c10096 0x1c543ae8a0d0a7e 0x169c297808f056a) (w 0x2401d835f140a 0x1bf2010c9b30042 0x14bc3ba80b30496 0x4ba01dc3fb0a8a)) (q (w 0xfcc0608419082a 0x2d405786270c9a 0x136403383f90cde 0x14bc3ce877506a6) (w 0xec3c785a70a5a 0x843a387130f2e 0x2152004c02b0012 0x101c12840218a32))) (q (q (w 0x7fa01dc4351352 0xca409d404b880e 0x3264d48030811f 0x18fc2fa86610d21) (w 0x17d412f412d8c86 0x4de24c88b8825f 0x1f2c0a3c33b1399 0x27441280aa82cb)) (q (w 0x113412140ab8472 0x1da415a83f9042a 0x1dfc20786e90156 0x1cbc3c985a70a5e) (w 0xfe42a040098012 0x5b61fd874c8157 0x2600484691419 0x1e04f80070ab5)))))) (q (q (q (q (q (w 0x3020b9c4030d49 0xfb432185d91282 0x4a420786ef013a 0x1f9c0ee86d1041e) (w 0x5de000873903a2 0x27c1a08021000d 0x1ce40e88024800f 0x144a010c0e90e12)) (q (w 0x73c1a281fb07aa 0x5ee228844f0aae 0x1c442438a110e55 0x4662348119023e) (w 0x61641381eb0311 0x23cc4c9852502f5 0x18c413417b8992 0x19b428d41878e4e))) (q (q (w 0x8e409485fd0b1a 0x2cc07487088313 0x5da0cac7850317 0x1e1400587571012) (w 0x149c13c41778316 0x134c0ae85610a3a 0x3d419081cd05ce 0x1f1439c81770fa2)) (q (w 0x3d60c587850016 0x90c09f81cd0641 0x1dbc0ca873912d6 0x1f4207ac00b01ea) (w 0x11dc23887e702f6 0x1d5a0aec4690e72 0x1ce407a815d018e 0x1d3a063c0090f8a)))) (q (q (q (w 0x1d34388875502f6 0x2cc14d878281eb 0x61c0bf88330e0e 0x11b4000846901ea) (w 0x31c000847b08e6 0x13605a804c818f 0x274026892b0f09 0x3d63ed800b0eae)) (q (w 0x1fbc0c581d30f09 0x1bbc39c81a701ea 0x31c15a876f0576 0x843f340f58012) (w 0x7a4191402188ee 0x1d5c0f58063030a 0x11a43e287390042 0x1ce40d382ad01ea))) (q (q (w 0x1d3a010c009018e 0xda07ac74d1306 0xde031818503da 0x1c04059829b0ef5) (w 0x73c07a817f006e 0x1fd201bc00108d2 0x61438381530166 0x1f0c3aa806302fe)) (q (w 0x11a415681a7006e 0x61c38840378002 0x11ec23480c7006e 0x84000846d08e6) (w 0x23cc292888e8043 0x5c403640378992 0x1b2063c7390322 0x1b639c8167039a))))) (q (q (q (q (w 0x164c19b84570fa1 0x230402483cf0ace 0x1b40cc81bb0382 0xc9406387e70956) (w 0x11f40af835f0642 0xc9423a8154818f 0x8406387570016 0x1e43c240c78012)) (q (w 0xf3c1b4861f1256 0x87446087e70092 0x11f41a9806d0646 0x5bc2f7825880db) (w 0x23040a682390092 0x74c191878503ee 0x1f4403687ef00e2 0x27439c847d01f2))) (q (q (w 0x7c4285406d8ede 0x11d419187d10fce 0x2c0f5846908de 0x69c377806d0eae) (w 0xae415682bb056a 0x1ce401080c7052e 0x11e4000406d8012 0x13d2010c02100da)) (q (w 0x46439a406d87be 0x2038c48d02be 0x101419940c788da 0x3e6244802c81eb) (w 0x1f4208cc4270779 0x18f40a4415388de 0x423d87470f1e 0x55601080090f32)))) (q (q (q (w 0x40aa84730f2d 0x11e401080090f32 0x8400487990002 0x77c006877a8013) (w 0x208c25f84cf0a0a 0x127c39387bd0f92 0xfd43e4402188d2 0x14bc404854082ab)) (q (w 0x108c266865282bb 0x1c340858561084e 0x5542a080b30a3a 0x267a085c4f10f12) (w 0x840ae810b07f2 0x1dcc24f801a8043 0x265a00dc0210eca 0x4b2010c2d10312))) (q (q (w 0x1dea085c3ed08e2 0x131a0aec7bd0042 0x42c04e8471001a 0x265a085c561097e) (w 0x8e416885af102e 0x42c0b3c77d121a 0x57424f80ab0a3a 0x6e00d8009135a)) (q (w 0x42e24f852f1171 0xd2c01883bf02ad 0xfd41ef851d0ac2 0x6c3b2849f0156) (w 0x55e23882a48037 0x18ac2f884bf0cc2 0x3420bbc12904be 0x16340b440d18a5e))))))) (q (q (q (q (q (q (w 0x95c2a385f10406 0x5340c4809f016a 0x1f8c3c481770472 0x242a0899f0a3a) (w 0x5542388129000a 0x556055852d0faa 0x1f242aa808902ed 0xa5c0aa849f0f7a)) (q (w 0x27401084c68113 0x14740b3800902ee 0x2240ae849f0156 0x6c14b800901a2) (w 0x22608587648037 0x2243ae83f50265 0x15e200dc01b0eca 0x77c0c784e702e6))) (q (q (w 0x1ce441184cf099a 0x1c92044c5310aaa 0x104405687090126 0xa7c14c86ef00de) (w 0x3c430b87db0542 0x68442a85d30682 0x10e423881290012 0x1fbc20786ef013a)) (q (w 0x24e00d87d10ede 0x2b40be854d0b75 0x1074150810307e6 0x3a420787090dde) (w 0x21543238341067e 0x243d887db0342 0x6bc21c84710252 0x6c3b787d10126)))) (q (q (q (w 0x23ca00dc01b032a 0x132428e851f0d8a 0xb1c00140938926 0x17fc4cb897d015e) (w 0x13c3218123024e 0x2aa001c23907da 0x6c049c4930126 0x14c406681008157)) (q (w 0x50c0dd845081e3 0x8c440480408217 0x23cc27781bd0786 0x79c078810b0a4a) (w 0x132403683df0a12 0x2418387c5092a 0x2ac0ca801b0156 0x26a4205804a8037))) (q (q (w 0x1d14020c0b30dee 0x127c1fa85410a5e 0x6e00d87570e9a 0x27420789a50dcd) (w 0xb600d8489005a 0x2432055c52d10a5 0xd4c03c85ed0b5e 0x8e405587d508fa)) (q (w 0x244d6802d0efa 0x122408d402d8036 0x24c00d802d0ece 0xf1c20980ee805b) (w 0x1884323836507e6 0xcec2378353137e 0x2ac049874e8157 0x3e2016c01b005a))))) (q (q (q (q (w 0x138c3964093835e 0xcdc234803d0d46 0x97c090845508a2 0x17d44318625024a) (w 0xfb432186390c7e 0x1464377809d0542 0x149406e840f0fde 0x1ec43ed88f31046)) (q (w 0x24c3e884c90012 0x11f41a9806a807b 0x18e4091812710c6 0x146411e823b0c56) (w 0x1f6c06e855d07da 0x1f4426480090f62 0x1bbc04e803d0126 0xb43ab840f0ede))) (q (q (w 0x1f8c338401b8036 0x55a016c7eb0f72 0xa640168823097e 0x19842ec812904be) (w 0x190c2fa876b0c7e 0x11c4003402d87da 0x4a4027823d005a 0xf62618546805b)) (q (w 0x1f0c3c183fb107d 0x190c14b812e80d7 0xb609483ed005a 0xf2010c02100d5) (w 0x6240a6800d016a 0x22006c6dd0472 0x26b43be40218042 0xb60168008807b)))) (q (q (q (w 0x1f2c00480030079 0x1eea016c02d0f46 0x12bc261889313fe 0x8f411d85d90cc2) (w 0x1c321863f025a 0x120c09483ed009e 0xf2003c0090042 0x1f2c3e78477009a)) (q (w 0x1e00d802d000e 0x32010c7f713a5 0x1b9c37489ad0906 0x27c015840f0dda) (w 0x2400d8007013a 0x364d68744800f 0x1d1405981750ded 0xb61fa8555135a))) (q (q (w 0x3cc2a680af0045 0x8e416880b5140e 0x1d6c2c289ad0e8a 0x103c36d82a1005a) (w 0x1d34004843908d6 0x1d3c3aa87490ea2 0x1e00d80070516 0x17b412d823d01a9)) (q (w 0xf7431540238ba2 0x4da016c4d10742 0x14bc09b403d8a5a 0x14b43f180030f12) (w 0x13600484990a82 0x1efc4d680030ef5 0x240158809009a 0x1264487404d800e)))))) (q (q (q (q (q (w 0x2024304852d0a82 0x136026809d000e 0x1343a6803d0eb5 0x6842fc403d800e) (w 0x2403582d1132e 0x2fc0398002809b 0x81a027c0090542 0xb4437d8119080e)) (q (w 0x183418882c50e96 0x16142b180090342 0x1474016804d041a 0x150402780090a5e) (w 0x1bea026c02b0932 0xa84487403b8076 0xb440d0860d0622 0x16144d6877b0012))) (q (q (w 0x202402687c3041a 0x6c003803d0012 0x1bdc4d4804a809b 0x14bc01687450166) (w 0x12641fa81370a3a 0xb6003804d0e9a 0xb444cb85fb136d 0x12642a0852f098e)) (q (w 0xea025c0090b0a 0x17dc037403b8816 0x11dc05a899700e6 0x13612a829f0532) (w 0x212c4c0801d04ad 0x1ff4402882509b2 0xc4405a860b0c1a 0xec11c82d1009a)))) (q (q (q (w 0x16140258413083a 0x1504297894f041a 0x27c04e80090932 0x274142802b0132) (w 0xb404e8809121e 0x1e01e80070036 0xa7427e8399056d 0x1d9407d8772803b)) (q (w 0x146450a402d800e 0x5342b8866b0d6a 0x16144d6875d05a2 0xee3a184770012) (w 0xec20e80c90df1 0x1d94016872307ea 0x1e003801b0eda 0xa016c5f50ed5))) (q (q (w 0x2409a87e30f72 0xeec0774003808a 0x89c209887b1332 0x39a01dc52d0aaa) (w 0x60443d403d8276 0x1b54022c42910d6 0xfe44d686dd0166 0x14b401d809d081e)) (q (w 0x1bda001c0030aaa 0x26b43a280b3008a 0x1d6c296855507f2 0x1dac00e40038006) (w 0x190c31f85f50d0a 0x10541f6801d841a 0x15a4188403b8832 0x834321801d0c26))))) (q (q (q (q (w 0x56c42e40458b0a 0x16ba025c4b10966 0xd4c11c80790bda 0x136376878308fa) (w 0xc2426c856b0039 0xac07c8639100a 0xfb40048585091e 0x2420789ad009a)) (q (w 0x2d401e404d8006 0x3dc03c8419082a 0x12c20786dd06a6 0x253c247820d0b0a) (w 0x27404c802b135a 0xf60018009009a 0x11d402d818d0019 0x16143a4875106a6))) (q (q (w 0x24001803d0eaa 0x66a001c03d0516 0xf62f282b70466 0x140401e802d0d11) (w 0x454188402d841a 0xc2426e867e807b 0xf2c1b2404d8792 0xc4d98772809f)) (q (w 0x17a02dc01b000e 0xa7202fc0ef0816 0x1d741e380671076 0x107437c89ad00be) (w 0x161439186e301ee 0x1db43a1848f00b6 0x24003835f0006 0x40c0d640038036)))) (q (q (q (w 0x34c3098160800f 0x102c1f686a50c86 0x1e14298805b880e 0x103c37782a10166) (w 0x1dbc0748709000e 0x2400d87e7041a 0x6bc00187ef0eae 0x97a003c0030ede)) (q (w 0x8bc0a5405f8756 0x218c40281ef0ad6 0x130c26083410046 0x9c0108855029e) (w 0x1ec43ed81290872 0x1dbc0048585041a 0x1f9c26c875708ee 0x86003801b0006))) (q (q (w 0x8e00485850075 0xfcc2b583570039 0x161431c87f9100a 0x8c1f684d908ee) (w 0x8426c84770012 0x1c3b787570f62 0x1e00d80030fce 0x1c04a88090179)) (q (w 0x760468008800f 0x14c4384810300b5 0x1e12010c6ef071e 0x103c010802781c6) (w 0x1f9c10687ef003a 0x243b787570036 0xdac084401d8006 0x171c19c83cb062e)))))))) (q (q (q (q (q (q (q (w 0xb4c49f86130c4a 0x137c2b486430c7e 0x161420e802307da 0x3e414c829f0542) (w 0x3dc004820d091e 0x123c3b787b10fb6 0x742c28757000e 0x2400d80030fce)) (q (w 0x184415b827e8043 0x83402f83110246 0x48c114876a8047 0xb41b180230466) (w 0x1141f783390bca 0x8426c80f7082a 0x3e400e8585009a 0x8343b787b10fb6))) (q (q (w 0x1d5c003848f0012 0x1e00d80030fce 0x76001876f035e 0x2e2010c2450281) (w 0xfdc0a44023823e 0x460088076805b 0x1c5a01dc4af02d5 0x9f403440458926)) (q (w 0x17e23a80f680b7 0xaaa034c38d0109 0xcec029406b8852 0x461c6801080a7) (w 0x270a034c0a700d1 0x271c454863902c6 0xd7c3ea87311196 0x33a037c47d06a6)))) (q (q (q (w 0x2bc0b480b501be 0x18fc2ec807f0cc2 0x7241f686430c72 0x8342d387af0356) (w 0x11c41fd880f09e2 0x1f8c3a087d50872 0x1ce3e48009029a 0x1de15f80a71055)) (q (w 0x1ce3e4897900e5 0x1164e0851f0089 0x1e62ec86e102dd 0x11f40a683ed0c86) (w 0x1143f5820d07f2 0x1e24039835f00de 0x26cc00280090eb6 0x232a037c003135a))) (q (q (w 0xb2c01d40738e1e 0x1a14188856b09fa 0x18fc1d48613100a 0xfb410386430c72) (w 0x1364203840b0392 0xa5c0d5820d0272 0x25cc23480d90f06 0x169c03e89791052)) (q (w 0x158c00487190ef6 0x26a43cf4005800a 0x218c05981170e0e 0x1c0a01dc3ed0c72) (w 0xec39f80b31352 0xee1fa84070816 0x19ac35a8519113d 0xea03ec4d9136e))))) (q (q (q (q (w 0x344002882912f2 0x175201dc00300de 0x10c03fc1070416 0x18cc47f80c10d92) (w 0x1a640a282690146 0x25cc3728297057a 0x20242a2840f0a46 0x1143de814d08e2)) (q (w 0xec004800505a2 0x216001806f01a2 0x113414e82970079 0x152421a84a7078e) (w 0x136403e88090826 0x834168814d08ee 0x2404287c30b0a 0xc03780d1000a))) (q (q (w 0x10400640058076 0x16002874d02da 0xee1af88351151 0xec4e3816300e5) (w 0xd7c2788045016e 0xe2a01dc35308d2 0x2f410380a30022 0x1bec34c84070816)) (q (w 0x161402f8413083a 0x1dc2a4803b0f06 0x1c642d383f90a46 0x25ba008c009135a) (w 0x21da01dc3cb008e 0x51c225851902c6 0x11c2cd83850732 0x122419d88a906ca)))) (q (q (q (w 0x198431286430bfe 0x1ca01ec8cb0c7e 0xd4c01e4041829a 0x25fc49684150832) (w 0x1fe433080af016a 0xcec46586390c7e 0x1fc365403d8012 0x10c051863111fe)) (q (w 0x53406080bd0d32 0xa5c234803d0dce 0x103c29189730a92 0xb4401585a707f2) (w 0x114015c0110012 0x1e4327403d86be 0x17a03bc14d125a 0x12c3eb40798b0a))) (q (q (w 0x1f604783ee8097 0x206c05780b50096 0x392025c3110c1a 0x2bc23380c1011e) (w 0x1f5c0a68353016a 0x106402585850aca 0x1de1688077082a 0x23fc05e80a30cad)) (q (w 0x1dc10686cf00b2 0x15242268469052e 0x4401e802b07f2 0x3600680118012) (w 0x6cc057895b0261 0x10e4454801f028e 0x2d41a9833b138e 0x1af402889b8803f)))))) (q (q (q (q (q (w 0x8440608699017a 0x161402f84150096 0x1142268755052e 0x11a4079801f0e9e) (w 0xfe42d385490a46 0x443a4800d05a2 0x934037800506be 0xd2001c0090006)) (q (w 0x1623484a50f7e 0x2400288090a91 0x33403d40058006 0x12bc2598164801b) (w 0x2834234849b006a 0xe0048003000a 0x2a002c42300b9 0x7e001801188de))) (q (q (w 0x102c00280ff0d49 0x1f4423a87e7080e 0x1ce41bc87c508de 0xae00180070016) (w 0x9a01ac4750f89 0xc004876f0056 0x71c0cb810c804f 0xac11387c48057)) (q (w 0x1c243f78007083a 0x1f1201ec003004e 0x1f9c2c2837900be 0x243f7841d007a) (w 0xc0138709000e 0xf7c43881d8807b 0x12e0788784808b 0x12c3f383790069)))) (q (q (q (w 0x2c384803d0166 0x1e0018007004e 0x1ecc1a7805706ed 0x1fe405180a907e6) (w 0x1c1f68639064e 0x9e00183f707be 0x32c08e8395122d 0x19cc1b98337069a)) (q (w 0x1ecc1a7858b00ae 0x28c05483f301be 0x18fc19387f90cc2 0xfb405680b10c72) (w 0x11a421c843d0f62 0x10740158757004e 0x10f41fb80e90e12 0xc3c282450fde))) (q (q (w 0xf7c1af84f1000e 0x244292835c804f 0x79c0d5899311e6 0x1b426484950a12) (w 0x1ce41ef80270fa2 0x402013c0070006 0x24440d5810500d2 0x24b4209841d0e12)) (q (w 0x1fe400f87570912 0x1c39c88cb0c72 0x9c3e287850fde 0x4fc3f2401f8006) (w 0xae12288f304ca 0x13ac28781791225 0xd24352845507ae 0x240c28f840b080e))))) (q (q (q (q (w 0x8401581ab055e 0x9c00f87d10992 0xc3c280070e72 0x8623a800a803f) (w 0x1fbc00f80790fcd 0x54200fc7c50012 0xfdc05e868711ae 0x7c013c003000e)) (q (w 0x271c3e2401f8006 0x4fc0ac89ca806b 0x28c3d980350fa2 0x994133802f0242) (w 0x107438489110356 0x914013801f0826 0x1fbc00387390f0a 0xd7c0c5801f8006))) (q (q (w 0xb0431c40278006 0x10400f402f8c86 0xd600180270f8a 0x1f1401a80110ead) (w 0xfb2008c003004e 0xd4c23e814d005e 0x443e880550eae 0x2400f82d1000e)) (q (w 0x1f9c01387c50fde 0x13c1c240118006 0x11c31f859b0c4a 0xfc404788a907de) (w 0x105424780af016a 0x7c3d887db00be 0x242c2820d009a 0x9c3e28011091e)))) (q (q (q (w 0xd9a00fc0030fde 0xd624783650076 0x4400f80210ead 0x4600180270f8a) (w 0x1ce4044811103bd 0x440ca801f930e 0xc3f38003000e 0x1c2415188f2804f)) (q (w 0x53403980b30fa2 0x1ce401382270826 0x1f9c00f87850aaa 0x7e00180070022) (w 0x2c013805502a5 0xc3f3801f0eae 0x3d4295401f800e 0x28c132813f0876))) (q (q (w 0x6d4420805b0356 0x91429887951206 0xc1c00187390f0a 0x62c00880070012) (w 0x68c07540278006 0xbec0d882651046 0x38423587d08077 0x6c4466889c807b)) (q (w 0x1c0018739036a 0x14c3e840418022 0x1e14059870900d6 0x1c00187390082) (w 0x9c00f84f10022 0x9c01080030eae 0xdca001c003003e 0xea003c0c3021e))))))) (q (q (q (q (q (q (w 0x3b41984011848a 0x127436383df0992 0x8606b8316803f 0x1832013c7390449) (w 0xd201dc021137e 0x44c0014035811e 0x1b9404e87648083 0x12e0298756808f)) (q (w 0x1e140c580410fa2 0x10439c801d0022 0x1f4402588088023 0x4ac012404b8082) (w 0x2382027c0e90e12 0x162058101000a 0x2cc3c282450d71 0x25402580050e12))) (q (q (w 0x12e0208003003a 0x1e1201dc2d10075 0x1f4404a803b0066 0xc20786ef003a) (w 0x1d5c10687ef0b0a 0x13a019c0090082 0x1f9c01987c51012 0x7404a80110096)) (q (w 0x208a008c0030082 0x2442019c429010e 0x91413381ab085e 0x19b40c1403b8e72) (w 0x12e327864b0bfe 0xbc02580c51259 0xb440a680f3016a 0xcc3f7803b0f0a)))) (q (q (q (w 0x103c377847d06a6 0x25400d84c9000a 0x1ce43d887db0006 0x3a400480110eae) (w 0x1ce403540058082 0x17a00dc0110082 0x99c0d589110826 0x26a019c739048a)) (q (w 0xfc401a403b8a9a 0x2d401d856f082a 0x183c402881b10f2 0xb44010860b0c1a) (w 0x1bbc04b80330f0a 0x1fbc2c2804d081e 0x834247801d0036 0x3a400480050fce))) (q (q (w 0x1ec43ed8003012a 0x15ea002c0410eae 0xf5c273850f03c6 0x208c08081ab084a) (w 0xaa00dc4c90e72 0x1e1428481e70356 0x2cc24a806d07be 0x8626487390f8a)) (q (w 0x7dc08083d70a1d 0x9141338297061e 0x230c26b80250992 0x1934309866d0d66) (w 0xd4c496864f0c96 0x107416b802108fa 0x1bbc081801b0fde 0x1d5c0018095081e))))) (q (q (q (q (w 0x10400287090022 0x92008c009003a 0x1c240018095004e 0x6e020801d000a) (w 0x99c37782971235 0x2cc3c282450f2a 0x1f9c106801b0fde 0xc04a80090022)) (q (w 0x10400287090eae 0x6bc0014005803a 0xe020876f0082 0x1f44005846f0071) (w 0x104001800500aa 0x11d401e87c48023 0x2c00180110fce 0xe0208739000a))) (q (q (w 0x1623d846d0e9d 0x2e001885f0a71 0x46239847b0ea9 0x1600180050001) (w 0x1c4200dc47b0eb5 0x11ec0ff401d80e2 0x1424203840b09ce 0x11a42a5801b07be)) (q (w 0x1400180010992 0x9dc07e86fa8037 0xf0c16282d70522 0xe0c28f85290122) (w 0x79c27783c50622 0x14240fb810b037a 0x11a42a583df00da 0x184c2b184c9003a)))) (q (q (q (w 0xa5c2c185390d3e 0xf7c50f806c8043 0xdc01081ab0a96 0x160c29c86951036) (w 0x11a400284c90036 0xc000801d0012 0x1600180010022 0x1ef2008c0c70005)) (q (w 0x140088479005a 0x71a008c0030002 0x1b4284821909aa 0x11e426487c907be) (w 0x423480050022 0xcd406d401b8006 0x48400780150032 0x18ac203840b019a))) (q (q (w 0x1400d85550a62 0x243a00ec0110992 0x7404e8081008a 0xc000846908f2) (w 0x1427880110046 0x147c50e800c803b 0x48432180db0bea 0xa5c2aa862b07da)) (q (w 0x7a006c4c91046 0x20dc0e380630026 0x103c006809d008e 0x11e400d84070816) (w 0x440028001003a 0x22d4023400d8006 0x2c04a8479081e 0x4004800d0b06)))))) (q (q (q (q (q (w 0x71a004c0050006 0xf7c28480310782 0x132400484790eca 0xc00084690022) (w 0x3c19a4009800a 0x23cc04180150032 0x36c203840b0a4a 0x24008813d0046)) (q (w 0x1f0a004c00509e2 0x2423c800506f2 0x423980030002 0xaa40e740038006) (w 0x1649d8171033e 0x19a004c0030ca1 0x1dc2005c16f0cce 0x11e43e3400d8006))) (q (q (w 0xc23987e8801f 0xb43ac40118002 0x44000800308f6 0x60008003001e) (w 0x2544a5863b1195 0x1f1c4d98a050fe2 0x126c25087e90fa6 0x3e3ac8a0d094a)) (q (w 0x24b2008c9ad1271 0x53423e83530096 0x23fc35480088027 0x82c02486228013) (w 0x284c02987d2802b 0xfe400780150fd2 0x1f4c1a9898e802b 0x16142a487e90926)))) (q (q (q (w 0x3c024820b002a 0x164004401587f2 0x21a43f880150da6 0x23c1b3400987f2) (w 0x3cc2fe84150c4a 0x11f41a989970026 0x1f7c04a80bb0086 0x560578771016a)) (q (w 0x3cc017841500f9 0x53423e83530026 0x2d43ef80af002a 0xfe400482d1001e) (w 0x4e3c3879b0013 0x53449688d102dd 0x13641a9800a802b 0x1244d68787029a))) (q (q (w 0xf643f489210da6 0xe7c23480a107ae 0x3c05287c70a92 0x2e4d987f107f2) (w 0x12450985930fa5 0xf1c00786d307ca 0x8e401f40198f8e 0x1d40c98771052e)) (q (w 0x15243cd84690032 0x1fc439e87c70012 0x1bc41c3838d1366 0x2e1fc800b0812) (w 0x2c2a4836f0181 0x20fc3c3400b87f2 0x1f4a005c3f90016 0x1fc40078979002e))))) (q (q (q (w 0x1a1c4d740179366 0x27400b80bd0182 0x1bc4007815f0ee2 0x108c21380a1081a) (w 0x1e1c1fc800b01de 0x28c0144017935a 0x66032865112f2 0x543cd80051241)) (q (w 0x6402b87c70012 0x3c0af873d0086 0x3bc20989b30fe2 0x1e1c2a484690016) (w 0x15142918699135a 0xfe406083f9002e 0x104c04e8226800b 0x2843e3840d0de2))) (q (q (w 0x2c0778423084e 0x20fc03a80128013 0x1cf43e38009001a 0x144d987f107f2) (w 0x18404580068013 0x1447f800912f2 0x441fc800b01de 0x1400087ec800b)) (w 0x6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1191,(R (R Z2299 u41 41) u46 46),Z3589⟩,⟨Z375,(R u21 Z1452 21),Z2659,Z3827⟩,⟨Z779,Z1600,Z2884,Z3969⟩,⟨Z1031,(R u37 Z1879 37),Z3269,Z4060⟩⟩,⟨⟨(R u1 Z39 1),Z1220,(R u112 Z2411 112),Z3653⟩,⟨(R Z480 u12 12),Z1512,Z2691,Z3866⟩,⟨Z883,(R (R (R Z1655 u80 80) u92 92) u128 128),(R u121 Z2937 121),Z3991⟩,⟨(R u85 Z1068 85),(R u110 (R u101 Z1936 101) 110),Z3339,Z4080⟩⟩,⟨⟨(R Z139 u75 75),(R u57 Z1251 57),Z2551,Z3713⟩,⟨(R (R (R u76 (R Z616 u75 75) 76) u80 80) u92 92),Z1547,Z2765,Z3902⟩,⟨Z929,(R u42 Z1732 42),(R (R Z3099 u122 122) u128 128),Z4016⟩,⟨(R u85 Z1106 85),(R u101 Z1996 101),Z3467,Z4109⟩⟩,⟨⟨(R u76 Z185 76),Z1322,(R (R u51 Z2615 51) u59 59),Z3780⟩,⟨Z724,Z1580,(R u51 Z2823 51),Z3947⟩,⟨Z990,Z1822,(R (R Z3206 u122 122) u128 128),Z4036⟩,⟨(R u85 Z1156 85),(R u112 Z2055 112),Z3528,(R Z4159 u62 62)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1196,(R u112 (R u110 Z2359 110) 112),Z3613⟩,⟨(R Z401 u80 80),(R u21 Z1464 21),Z2663,Z3832⟩,⟨(R (R Z799 u12 12) u48 48),Z1608,(R Z2906 u128 128),Z3978⟩,⟨(R Z1040 u92 92),(R u101 Z1892 101),(R (R Z3288 u48 48) u62 62),Z4064⟩⟩,⟨⟨(R u65 Z64 65),Z1225,(R u112 Z2418 112),Z3660⟩,⟨(R u76 Z499 76),Z1527,(R Z2697 u115 115),Z3875⟩,⟨Z898,(R u37 (R u1 Z1666 1) 37),(R u121 Z2943 121),Z4001⟩,⟨(R u21 Z1077 21),Z1958,Z3375,Z4092⟩⟩,⟨⟨Z160,(R u121 Z1271 121),(R Z2565 u58 58),Z3719⟩,⟨(R Z643 u5 5),Z1556,Z2790,Z3906⟩,⟨Z941,(R Z1760 u106 106),(R (R (R Z3104 u92 92) u122 122) u128 128),Z4020⟩,⟨Z1129,Z2017,Z3475,Z4113⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1338 u92 92) u122 122),Z2647,Z3786⟩,⟨(R u11 Z731 11),Z1585,Z2841,Z3955⟩,⟨(R Z1011 u28 28),(R Z1843 u44 44),Z3231,Z4044⟩,⟨(R u85 Z1166 85),(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u46 46) u58 58),Z3559,(R Z4163 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1202,(R u110 Z2375 110),Z3617⟩,⟨(R u1 Z414 1),(R u85 Z1481 85),Z2667,Z3854⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1628 u28 28),(R Z2910 u128 128),Z3982⟩,⟨(R u21 Z1050 21),(R u101 Z1901 101),Z3321,Z4071⟩⟩,⟨⟨(R u65 Z70 65),Z1229,(R u112 (R u110 Z2463 110) 112),Z3668⟩,⟨(R u43 (R u11 Z530 11) 43),Z1537,(R u37 (R u21 Z2716 21) 37),Z3883⟩,⟨Z904,(R u101 (R u65 Z1698 65) 101),(R u121 Z3038 121),Z4008⟩,⟨(R u21 Z1082 21),(R u37 Z1969 37),Z3415,Z4097⟩⟩,⟨⟨(R u76 Z172 76),Z1294,(R Z2589 u122 122),Z3733⟩,⟨(R Z669 u69 69),Z1560,Z2796,Z3915⟩,⟨(R u51 Z954 51),(R u43 Z1770 43),(R u57 Z3124 57),Z4028⟩,⟨(R u21 Z1133 21),(R Z2035 u48 48),Z3508,Z4145⟩⟩,⟨⟨(R Z326 u5 5),(R (R Z1363 u28 28) u59 59),(R u51 Z2651 51),Z3792⟩,⟨(R u11 Z741 11),Z1589,Z2859,(R Z3959 u62 62)⟩,⟨(R Z1015 u28 28),Z1865,(R Z3236 u59 59),(R Z4048 u62 62)⟩,⟨(R u85 Z1170 85),(R u43 (R u11 Z2188 11) 43),Z3568,(R Z4167 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1215,(R u43 Z2399 43),Z3635⟩,⟨(R u42 Z469 42),Z1501,Z2687,Z3861⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1632 u28 28),(R u57 Z2927 57),Z3986⟩,⟨(R u85 Z1062 85),(R u37 Z1908 37),Z3326,Z4076⟩⟩,⟨⟨(R u11 (R u1 Z103 1) 11),(R u57 Z1239 57),(R u57 (R u51 Z2490 51) 57),Z3707⟩,⟨(R (R (R u76 (R Z612 u75 75) 76) u80 80) u92 92),Z1541,(R u101 (R u85 Z2742 85) 101),Z3898⟩,⟨Z922,(R u42 Z1723 42),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59),Z4012⟩,⟨Z1102,Z1983,Z3445,Z4101⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z1311 u28 28) u58 58),(R u51 Z2606 51),Z3757⟩,⟨(R Z694 u46 46),Z1566,(R u51 Z2811 51),Z3942⟩,⟨Z979,(R u51 (R u43 Z1785 43) 51),(R u121 Z3138 121),(R Z4032 u62 62)⟩,⟨(R u21 Z1143 21),(R u112 Z2046 112),Z3515,Z4155⟩⟩,⟨⟨Z345,(R (R Z1391 u75 75) u92 92),(R u51 Z2655 51),Z3817⟩,⟨(R (R Z772 u75 75) u80 80),Z1596,Z2874,Z3964⟩,⟨Z1021,Z1870,(R Z3260 u128 128),Z4052⟩,⟨Z1187,(R u112 (R u76 Z2268 76) 112),Z3574,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1193,(R u110 (R u101 Z2304 101) 110),Z3601⟩,⟨Z376,(R u21 Z1455 21),Z2660,Z3828⟩,⟨Z780,Z1601,Z2885,Z3973⟩,⟨Z1034,(R u37 Z1882 37),Z3271,Z4061⟩⟩,⟨⟨(R u1 Z43 1),Z1221,(R u112 Z2412 112),Z3654⟩,⟨(R u76 Z488 76),Z1514,Z2692,Z3868⟩,⟨Z894,(R (R (R Z1657 u80 80) u92 92) u128 128),(R u121 Z2938 121),Z3992⟩,⟨(R u85 Z1069 85),(R u101 Z1937 101),Z3341,Z4087⟩⟩,⟨⟨Z141,Z1256,Z2560,Z3715⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z1550,Z2766,Z3903⟩,⟨Z930,Z1735,(R (R (R Z3100 u92 92) u122 122) u128 128),Z4017⟩,⟨(R u85 Z1107 85),(R u101 Z1998 101),Z3469,Z4110⟩⟩,⟨⟨(R u76 Z187 76),Z1331,(R (R u51 Z2616 51) u59 59),Z3782⟩,⟨(R u11 Z725 11),Z1582,(R u51 Z2824 51),Z3948⟩,⟨Z992,Z1831,Z3211,Z4037⟩,⟨(R u85 Z1157 85),(R u112 Z2057 112),Z3534,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1199,(R u112 (R u110 Z2369 110) 112),Z3614⟩,⟨(R Z404 u80 80),(R u21 Z1467 21),Z2664,Z3833⟩,⟨(R (R Z800 u12 12) u48 48),Z1610,(R Z2907 u128 128),(R Z3979 u62 62)⟩,⟨(R Z1041 u92 92),(R u101 Z1894 101),Z3317,Z4065⟩⟩,⟨⟨(R u65 Z65 65),Z1226,Z2424,Z3661⟩,⟨(R Z510 u106 106),Z1529,(R Z2698 u115 115),Z3880⟩,⟨Z899,(R u37 (R u1 Z1672 1) 37),(R (R u121 Z2945 121) u122 122),Z4002⟩,⟨(R u21 Z1078 21),(R u37 Z1959 37),Z3385,Z4094⟩⟩,⟨⟨(R Z162 u12 12),(R u121 Z1274 121),(R Z2567 u58 58),Z3721⟩,⟨Z645,Z1557,Z2792,Z3910⟩,⟨(R u51 Z943 51),(R Z1762 u106 106),Z3105,Z4021⟩,⟨(R u21 Z1130 21),Z2023,Z3488,Z4142⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1340 u92 92) u122 122),(R u51 Z2648 51),Z3787⟩,⟨(R u11 Z735 11),Z1586,Z2842,Z3956⟩,⟨Z1012,(R Z1844 u44 44),(R Z3232 u59 59),Z4045⟩,⟨(R u85 Z1167 85),(R (R (R u42 (R Z2139 u41 41) 42) u44 44) u46 46),Z3560,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1206,Z2382,Z3619⟩,⟨(R Z455 u75 75),(R u85 Z1487 85),Z2684,Z3858⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1629 u28 28),(R Z2911 u128 128),Z3983⟩,⟨(R u21 Z1057 21),(R u101 (R Z1904 u69 69) 101),Z3322,Z4073⟩⟩,⟨⟨(R u65 Z71 65),Z1230,(R u112 (R u110 Z2472 110) 112),Z3670⟩,⟨(R u43 (R u11 Z531 11) 43),Z1538,(R u37 (R u21 Z2719 21) 37),Z3885⟩,⟨Z906,(R u101 (R u65 Z1703 65) 101),Z3052,Z4009⟩,⟨(R u21 Z1083 21),(R u37 Z1970 37),Z3420,Z4098⟩⟩,⟨⟨Z174,Z1296,(R Z2591 u122 122),Z3735⟩,⟨Z671,Z1561,Z2797,(R Z3916 u62 62)⟩,⟨Z967,(R u51 (R u43 Z1773 43) 51),(R Z3129 u62 62),Z4029⟩,⟨(R u21 Z1140 21),(R u112 Z2042 112),Z3509,(R Z4146 u62 62)⟩⟩,⟨⟨Z331,(R (R Z1388 u75 75) u92 92),(R u51 Z2652 51),Z3810⟩,⟨(R u11 Z743 11),Z1591,Z2861,Z3960⟩,⟨Z1016,Z1866,(R Z3237 u59 59),Z4049⟩,⟨(R u85 Z1171 85),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3569,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1216,(R u43 Z2400 43),Z3639⟩,⟨(R u42 Z477 42),Z1503,Z2688,Z3862⟩,⟨(R u85 (R u65 Z868 65) 85),Z1634,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3987⟩,⟨(R u85 Z1064 85),(R u37 Z1911 37),Z3327,(R Z4077 u62 62)⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1242 57),(R Z2537 u115 115),Z3708⟩,⟨(R (R u76 (R Z613 u75 75) 76) u80 80),Z1542,(R u101 (R u85 Z2745 85) 101),Z3899⟩,⟨Z923,(R u42 Z1726 42),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R Z4013 u62 62)⟩,⟨(R u85 Z1103 85),(R u101 Z1987 101),Z3451,Z4102⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z1312 u28 28) u58 58),(R u51 Z2607 51),Z3763⟩,⟨(R Z695 u46 46),Z1571,(R u51 Z2813 51),Z3943⟩,⟨(R Z984 u115 115),Z1798,(R u121 Z3144 121),Z4033⟩,⟨(R u21 Z1144 21),(R u112 Z2048 112),Z3517,Z4156⟩⟩,⟨⟨(R Z349 u69 69),(R (R Z1392 u75 75) u92 92),(R u51 Z2656 51),Z3823⟩,⟨(R (R Z773 u75 75) u80 80),Z1597,Z2880,Z3965⟩,⟨Z1022,(R u37 Z1873 37),(R Z3261 u128 128),Z4053⟩,⟨Z1188,(R u76 Z2269 76),Z3575,Z1188⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1194,(R u110 (R u101 Z2307 101) 110),Z3609⟩,⟨Z377,(R u21 Z1456 21),Z2661,Z3829⟩,⟨Z785,Z1603,Z2886,Z3976⟩,⟨(R Z1036 u92 92),(R u37 (R Z1888 u5 5) 37),Z3273,Z4062⟩⟩,⟨⟨(R u1 Z44 1),Z1222,(R u112 Z2416 112),Z3656⟩,⟨(R u76 Z496 76),Z1517,Z2693,Z3870⟩,⟨Z896,(R (R (R Z1658 u80 80) u92 92) u128 128),(R u121 Z2939 121),Z3993⟩,⟨(R u85 Z1073 85),(R u110 (R u101 Z1939 101) 110),Z3351,Z4088⟩⟩,⟨⟨Z151,(R u121 Z1265 121),(R Z2562 u58 58),Z3716⟩,⟨Z621,Z1553,(R Z2777 u62 62),Z3904⟩,⟨Z932,Z1750,(R (R (R Z3101 u92 92) u122 122) u128 128),Z4018⟩,⟨(R u85 Z1109 85),(R u101 Z2000 101),Z3471,Z4111⟩⟩,⟨⟨Z190,(R (R Z1336 u92 92) u122 122),(R (R u51 Z2618 51) u59 59),Z3783⟩,⟨(R u11 Z729 11),Z1583,Z2830,Z3949⟩,⟨Z995,(R Z1839 u44 44),Z3219,Z4038⟩,⟨(R u85 Z1158 85),Z2060,Z3543,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1200,(R u112 (R u110 Z2370 110) 112),Z3615⟩,⟨Z406,Z1470,Z2665,Z3835⟩,⟨(R (R Z803 u12 12) u48 48),Z1621,Z2908,Z3980⟩,⟨(R u21 Z1045 21),(R u101 Z1895 101),Z3318,Z4066⟩⟩,⟨⟨(R u65 Z66 65),Z1227,Z2428,Z3663⟩,⟨(R u43 (R u11 Z525 11) 43),Z1530,Z2700,Z3881⟩,⟨Z901,(R u37 (R u1 Z1678 1) 37),(R u121 Z3026 121),Z4006⟩,⟨(R u21 Z1080 21),(R u37 Z1960 37),Z3399,Z4095⟩⟩,⟨⟨(R Z163 u12 12),Z1288,Z2580,Z3722⟩,⟨(R Z666 u69 69),Z1558,Z2793,Z3913⟩,⟨(R u51 Z945 51),(R Z1763 u106 106),(R u57 Z3117 57),Z4022⟩,⟨(R u21 Z1131 21),Z2024,Z3493,Z4143⟩⟩,⟨⟨Z308,Z1341,(R u51 Z2649 51),Z3789⟩,⟨(R u11 Z736 11),Z1587,(R Z2855 u115 115),Z3957⟩,⟨(R Z1013 u28 28),Z1855,(R Z3233 u59 59),Z4046⟩,⟨(R u85 Z1168 85),(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u46 46) u58 58),Z3563,(R Z4165 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1213,(R u43 Z2394 43),Z3620⟩,⟨Z459,Z1496,Z2685,Z3859⟩,⟨(R u21 (R u1 Z847 1) 21),Z1630,(R u57 Z2923 57),Z3984⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1905,Z3323,Z4074⟩⟩,⟨⟨(R u11 (R u1 Z90 1) 11),Z1232,(R (R u112 (R Z2486 u80 80) 112) u128 128),Z3680⟩,⟨(R u43 (R u11 Z532 11) 43),Z1539,(R u37 (R u21 Z2720 21) 37),Z3886⟩,⟨Z908,(R u101 (R u65 Z1704 65) 101),(R (R (R Z3073 u44 44) u58 58) u59 59),Z4010⟩,⟨(R u21 Z1084 21),(R u37 Z1971 37),Z3424,(R Z4099 u62 62)⟩⟩,⟨⟨(R u76 Z175 76),Z1305,(R Z2592 u122 122),Z3752⟩,⟨Z677,Z1562,Z2802,Z3940⟩,⟨Z968,(R u43 Z1774 43),(R u121 Z3132 121),Z4030⟩,⟨(R u21 Z1141 21),Z2043,Z3510,Z4147⟩⟩,⟨⟨Z334,(R Z1389 u92 92),(R u51 Z2653 51),Z3811⟩,⟨Z748,Z1592,Z2862,Z3962⟩,⟨Z1018,Z1868,(R Z3258 u128 128),Z4050⟩,⟨Z1180,(R u112 Z2266 112),Z3570,Z1180⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1217,(R u43 Z2401 43),Z3641⟩,⟨(R u42 Z478 42),Z1506,Z2689,Z3863⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1653 u80 80) u92 92),(R u121 Z2935 121),Z3988⟩,⟨(R u85 Z1065 85),(R u37 Z1912 37),Z3328,Z4078⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1245 57),Z2541,Z3710⟩,⟨(R (R (R u76 (R Z614 u75 75) 76) u80 80) u92 92),Z1544,(R u101 (R u85 Z2746 85) 101),Z3900⟩,⟨Z924,(R u42 Z1727 42),(R (R (R Z3077 u28 28) u44 44) u59 59),(R Z4014 u62 62)⟩,⟨(R u85 Z1104 85),(R u101 Z1988 101),Z3454,Z4106⟩⟩,⟨⟨(R u76 Z182 76),(R Z1313 u58 58),(R u51 Z2610 51),Z3775⟩,⟨(R u110 Z715 110),Z1575,Z2814,Z3945⟩,⟨(R Z985 u115 115),(R (R Z1817 u107 107) u115 115),(R u110 Z3194 110),Z4034⟩,⟨(R u21 Z1145 21),(R u112 Z2051 112),Z3521,Z4157⟩⟩,⟨⟨Z359,(R Z1393 u75 75),(R u51 Z2657 51),Z3825⟩,⟨(R Z774 u80 80),Z1598,Z2881,Z3966⟩,⟨Z1027,(R u37 Z1875 37),(R Z3262 u128 128),Z4057⟩,⟨Z1189,Z2276,Z3577,Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1195,(R u112 (R u110 Z2358 110) 112),Z3610⟩,⟨Z379,(R u21 Z1462 21),Z2662,Z3830⟩,⟨Z791,Z1606,Z2898,Z3977⟩,⟨(R Z1039 u92 92),(R u101 Z1891 101),Z3282,(R Z4063 u62 62)⟩⟩,⟨⟨(R u65 Z63 65),Z1223,(R u112 Z2417 112),Z3658⟩,⟨(R u76 Z497 76),(R Z1524 u62 62),(R Z2696 u115 115),Z3872⟩,⟨Z897,Z1659,(R u121 Z2941 121),Z3994⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u110 (R u101 Z1940 101) 110),Z3352,Z4091⟩⟩,⟨⟨Z157,(R u121 Z1268 121),(R Z2563 u58 58),Z3718⟩,⟨Z622,Z1554,(R Z2778 u62 62),Z3905⟩,⟨Z936,Z1754,(R (R Z3102 u92 92) u122 122),Z4019⟩,⟨(R u85 Z1111 85),Z2011,Z3473,(R Z4112 u62 62)⟩⟩,⟨⟨Z261,(R (R Z1337 u92 92) u122 122),(R (R u51 Z2619 51) u59 59),Z3784⟩,⟨(R u11 Z730 11),Z1584,Z2840,Z3953⟩,⟨Z1001,(R Z1842 u44 44),Z3227,Z4042⟩,⟨(R u85 Z1159 85),(R (R Z2112 u106 106) u107 107),Z3547,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1201,(R u112 (R u110 Z2371 110) 112),Z3616⟩,⟨(R u11 (R u1 Z408 1) 11),(R u85 Z1475 85),Z2666,Z3841⟩,⟨Z830,(R Z1627 u28 28),(R Z2909 u128 128),Z3981⟩,⟨(R u21 Z1046 21),(R u101 Z1896 101),Z3319,Z4067⟩⟩,⟨⟨(R u65 Z69 65),Z1228,(R u112 (R u110 Z2462 110) 112),Z3665⟩,⟨(R u43 (R u11 Z528 11) 43),Z1533,(R u37 (R u21 Z2710 21) 37),Z3882⟩,⟨Z903,(R u101 (R u65 Z1692 65) 101),(R u121 Z3029 121),Z4007⟩,⟨(R u21 Z1081 21),(R u37 Z1961 37),Z3412,Z4096⟩⟩,⟨⟨(R Z165 u12 12),Z1293,(R Z2588 u122 122),Z3724⟩,⟨(R Z668 u69 69),Z1559,Z2794,Z3914⟩,⟨(R u51 Z946 51),Z1765,(R u57 Z3118 57),Z4026⟩,⟨(R u21 Z1132 21),Z2030,Z3495,Z4144⟩⟩,⟨⟨(R Z323 u5 5),(R u11 Z1358 11),(R u51 Z2650 51),Z3791⟩,⟨(R u11 Z737 11),Z1588,(R Z2858 u115 115),Z3958⟩,⟨(R Z1014 u28 28),Z1863,(R Z3234 u59 59),Z4047⟩,⟨(R u85 Z1169 85),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3564,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1214,(R u43 Z2395 43),Z3632⟩,⟨(R u42 Z466 42),Z1500,Z2686,Z3860⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1631 u28 28),(R u57 Z2925 57),Z3985⟩,⟨(R u85 Z1060 85),(R u37 Z1906 37),Z3325,Z4075⟩⟩,⟨⟨(R u11 (R u1 Z102 1) 11),Z1235,Z2488,Z3690⟩,⟨(R (R u11 Z533 11) u12 12),Z1540,(R u101 (R u85 Z2736 85) 101),Z3892⟩,⟨Z920,Z1712,(R (R (R Z3074 u28 28) u58 58) u59 59),Z4011⟩,⟨(R u21 Z1085 21),(R u37 Z1972 37),Z3428,(R Z4100 u62 62)⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z1310 u28 28) u58 58),(R Z2593 u122 122),Z3756⟩,⟨Z683,Z1563,Z2806,Z3941⟩,⟨Z970,(R u51 (R u43 Z1782 43) 51),(R u121 Z3137 121),Z4031⟩,⟨(R u21 Z1142 21),(R u112 Z2045 112),Z3512,Z4154⟩⟩,⟨⟨Z344,(R (R Z1390 u75 75) u92 92),(R u51 Z2654 51),Z3816⟩,⟨(R (R Z771 u75 75) u80 80),Z1595,Z2863,Z3963⟩,⟨Z1019,Z1869,(R Z3259 u128 128),Z4051⟩,⟨Z1182,(R u112 (R u76 Z2267 76) 112),Z3572,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1219,(R Z2406 u48 48),Z3652⟩,⟨(R u42 Z479 42),Z1511,Z2690,Z3864⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z1654 u92 92) u128 128),(R u121 Z2936 121),Z3990⟩,⟨(R u85 Z1066 85),(R u110 (R u101 Z1933 101) 110),Z3331,Z4079⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1248 57),Z2547,Z3712⟩,⟨(R (R u76 (R Z615 u75 75) 76) u92 92),Z1545,Z2753,Z3901⟩,⟨Z927,(R u42 Z1729 42),Z3086,Z4015⟩,⟨(R u85 Z1105 85),(R u101 Z1995 101),Z3458,Z4108⟩⟩,⟨⟨(R u76 Z184 76),(R (R Z1314 u28 28) u58 58),(R u51 Z2613 51),Z3776⟩,⟨(R u110 Z716 110),Z1577,Z2815,Z3946⟩,⟨Z989,Z1818,(R u110 Z3204 110),Z4035⟩,⟨Z1154,(R u112 Z2054 112),Z3524,(R Z4158 u62 62)⟩⟩,⟨⟨Z370,(R u21 Z1449 21),Z2658,Z3826⟩,⟨(R (R Z775 u75 75) u80 80),Z1599,Z2882,Z3967⟩,⟨Z1028,(R u37 Z1876 37),Z3263,Z4059⟩,⟨Z1190,(R u37 Z2290 37),Z3579,Z1190⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
