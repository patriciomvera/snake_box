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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131953475846196) (lf 57349) (lf 57349)) (lf 12819226767) (lf 14027448465) (lf 3293455)) (node (node (lf 87420906365063) (lf 16913465464) (lf 87420906365063) (lf 87420906365063)) (lf 16711590057) (lf 827491) (lf 3375425)) (node (lf 51131384569883) (lf 106115691405471) (lf 1925347) (lf 3211631)) (node (lf 3691372583) (lf 8560262142083443753096) (lf 17114783927) (lf 136349911810076))) (node (node (node (lf 1089541) (lf 13087801408) (lf 1089541) (lf 1089541)) (lf 62125695639569) (lf 1777865) (lf 3522847)) (node (lf 82209907429036952849055752) (lf 12819341499) (lf 7449894983) (lf 3162443)) (node (lf 2214846479) (lf 35738221944865) (lf 8523751535) (lf 3449251)) (node (lf 483375) (lf 5436448837) (lf 16980598971) (lf 11274616867))) (node (node (node (lf 7231862348606289805445) (lf 16107044931) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3557187603) (lf 6241755165) (lf 3260715)) (node (lf 10537312403) (lf 106115557187741) (lf 8121032745) (lf 3408215)) (node (lf 1297071879269629980) (lf 1859779) (lf 70926084202545) (lf 3539327)) (node (lf 7315267629) (lf 14832738445) (lf 14093889002893577404478) (lf 1925155))) (node (node (node (lf 13490004103) (lf 15772450916) (lf 13490004103) (lf 13490004103)) (lf 1387141674136010772) (lf 17114587355) (lf 3359031)) (node (lf 50029859676187) (lf 35738356244511) (lf 136904835899561) (lf 3514795)) (node (lf 55528088969221) (lf 647239) (lf 1085498367650955440) (lf 136349106503696)) (node (lf 15906218125) (lf 16040714439) (lf 3195139) (lf 109962437656616)))) (node (node (node (node (lf 155655) (lf 105565330604086) (lf 155655) (lf 155655)) (lf 35737416622121) (lf 16174948553) (lf 3227925)) (node (lf 113810124955783) (lf 2039977) (lf 55531981545509) (lf 3522881)) (node (lf 51129237020685) (lf 140200686117023) (lf 62129722662957) (lf 3408241)) (node (lf 26940786663461) (lf 876621) (lf 25233981561) (lf 92369580261406))) (node (node (node (lf 4630618117) (lf 15772155968) (lf 4630618117) (lf 4630618117)) (lf 106114751783057) (lf 6376104027) (lf 3326241)) (node (lf 936845489248239752) (lf 1548349) (lf 1612349146718289958) (lf 3293515)) (node (lf 2080595983) (lf 11806492703664705601568) (lf 8523735119) (lf 3187075)) (node (lf 10994736881380318609442) (lf 7315497029) (lf 139104127525053) (lf 12214255651))) (node (node (node (lf 581639) (lf 2064451) (lf 581639) (lf 581639)) (lf 12148170899) (lf 139103053766813) (lf 3522861)) (node (lf 810733704834072708) (lf 106115557138605) (lf 62129454227497) (lf 3539287)) (node (lf 319523) (lf 4899512325) (lf 111225898279995991999184944) (lf 10939924496)) (node (lf 4094009357) (lf 5436465223) (lf 1148555360443678942) (lf 16107462768))) (node (node (node (lf 13490069641) (lf 139653278580836) (lf 13490069641) (lf 13490069641)) (lf 3691405351) (lf 17114587295) (lf 3506487)) (node (lf 87421711769747) (lf 69823350956087) (lf 132506789159081) (lf 3506533)) (node (lf 88255274414894044026257412) (lf 1646665) (lf 811059) (lf 10469269532)) (node (lf 3288719375) (lf 16040714383) (lf 3293443) (lf 131952670539816)))) (node (node (node (node (lf 1106053) (lf 125356540198966) (lf 1106053) (lf 1106053)) (lf 62126769446959) (lf 6241689621) (lf 3227927)) (node (lf 44531361898505) (lf 4094124059) (lf 13134550210374361710628) (lf 3260741)) (node (lf 85837127663781805736280076) (lf 140200551833775) (lf 139104396091621) (lf 3539313)) (node (lf 10920940892388331929636) (lf 745539) (lf 136905708339416) (lf 10603749406))) (node (node (node (lf 9463472261) (lf 139650862661696) (lf 9463472261) (lf 9463472261)) (lf 132504104607917) (lf 12765696389844770185242) (lf 3326245)) (node (lf 945853788618653843) (lf 35738221977645) (lf 7584161893) (lf 3293521)) (node (lf 86441664369572614550798350) (lf 106115624304816) (lf 140203907735727) (lf 3342715)) (node (lf 1433763) (lf 14027432133) (lf 1139548160517701820) (lf 548899))) (node (node (node (lf 40134925950983) (lf 125357748158536) (lf 40134925950983) (lf 40134925950983)) (lf 33538661834789) (lf 139103053652125) (lf 3277107)) (node (lf 450591) (lf 139101174472861) (lf 66528037642313) (lf 3244381)) (node (lf 1368227) (lf 125907840344261) (lf 132507192107241) (lf 105562780467216)) (node (lf 12685025453) (lf 7449731143) (lf 1148553160883421374) (lf 2064547))) (node (node (node (lf 9887797121271134789636) (lf 16644923512) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1107989974220161190) (lf 14832836817) (lf 3178813)) (node (lf 837756402579759250) (lf 69823216705591) (lf 1117024664621220008) (lf 3424615)) (node (lf 125906229436549) (lf 99135754491495030974873608) (lf 2023635) (lf 100066027552796)) (node (lf 7449468967) (lf 62127843418185) (lf 3416479) (lf 100067638165556)))) (node (node (node (node (lf 1335431) (lf 136351656640566) (lf 1335431) (lf 1335431)) (lf 35737416605713) (lf 186923151294484) (lf 3277083)) (node (lf 82209907356971112272592904) (lf 8254906427) (lf 1062977070778040484) (lf 3408201)) (node (lf 990895282651873428) (lf 9371810785588751483038) (lf 139104127590605) (lf 3252619)) (node (lf 15637815465) (lf 1925325) (lf 8255135803) (lf 131951999451166))) (node (node (node (lf 13221601413) (lf 15302418532) (lf 13221601413) (lf 13221601413)) (lf 8855301943827497320616) (lf 16846119067) (lf 3457321)) (node (lf 1946329093) (lf 11658630518499585654812) (lf 8121098345) (lf 3473749)) (node (lf 35736342749213) (lf 811075) (lf 1144045712696787118) (lf 3408255)) (node (lf 1053944579064430754) (lf 14832738501) (lf 70927023824959) (lf 13422362659))) (node (node (node (lf 9740061023700435124228) (lf 136352864600136) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1387141674136125476) (lf 8523604047) (lf 3424565)) (node (lf 1777801) (lf 7084401006900703232156) (lf 136905372803301) (lf 3211615)) (node (lf 29140078370853) (lf 1630279) (lf 1085498367919587536) (lf 125353990062096)) (node (lf 11611185293) (lf 14966989007) (lf 70926621089857) (lf 100066832859176))) (node (node (node (lf 918828891648401540) (lf 17047576702) (lf 918828891648401540) (lf 918828891648401540)) (lf 2039991) (lf 14899970256) (lf 3162431)) (node (lf 981886983952621714) (lf 96111964126363120197550110) (lf 876643) (lf 3244397)) (node (lf 30239724216359) (lf 8560262142083443769540) (lf 1859795) (lf 125354795368476)) (node (lf 11879702695) (lf 12396716465226540220432) (lf 3211529) (lf 109963242962996))))) (node (node (node (node (node (lf 155653) (lf 136351522422836) (lf 155653) (lf 155653)) (lf 16040583343) (lf 14027432137) (lf 3326223)) (node (node (lf 96217938927759) (lf 139654620758136) (lf 96217938927759) (lf 96217938927759)) (lf 2039989) (lf 1876069) (lf 3408193)) (node (lf 33537319477269) (lf 106115691372703) (lf 2056427) (lf 3285391)) (node (lf 88858040197222780681601030) (lf 647245) (lf 2039929) (lf 16912711708))) (node (node (node (lf 1409359877) (lf 109964048269376) (lf 1409359877) (lf 1409359877)) (lf 62126769446929) (lf 2040025) (lf 3178785)) (node (lf 936828446616682632) (lf 12685107355) (lf 6644359207) (lf 3195211)) (node (lf 4228128799) (lf 70922862567473) (lf 7584210991) (lf 3473785)) (node (lf 876591) (lf 6241787981) (lf 17114816731) (lf 11275624488))) (node (node (node (lf 1105927) (lf 16107724912) (lf 1105927) (lf 1105927)) (lf 3959873587) (lf 1567303803656044572) (lf 3309867)) (node (lf 12147925139) (lf 139101174472891) (lf 7047028777) (lf 3424599)) (node (lf 1297071879269613584) (lf 1613893) (lf 70926084186161) (lf 3342721)) (node (lf 4094009381) (lf 15906480269) (lf 14093889002893577273406) (lf 1335403))) (node (node (node (lf 11342520453) (lf 131956697071716) (lf 11342520453) (lf 11342520453)) (lf 846776247694688404) (lf 14967070879) (lf 3408183)) (node (lf 50031738740763) (lf 69823350956091) (lf 128108474212521) (lf 3375461)) (node (lf 55528894341157) (lf 581639) (lf 1085497268139327664) (lf 16912613392)) (node (lf 1433647) (lf 13893165199) (lf 3227907) (lf 125355600674856)))) (node (node (node (node (lf 548871) (lf 12214362166) (lf 548871) (lf 548871)) (lf 26941189333009) (lf 14027399313) (lf 3326229)) (node (lf 927837190414786694) (lf 1116998272919437480) (lf 59930162274341) (lf 3547567)) (node (lf 51131384569877) (lf 140200551866551) (lf 13429734148749317144652) (lf 3441009)) (node (lf 22542605918217) (lf 647235) (lf 25233924200) (lf 98966650126366))) (node (node (node (lf 2483200005) (lf 131954281152576) (lf 2483200005) (lf 2483200005)) (lf 132504104607919) (lf 8255152219) (lf 3178789)) (node (lf 1204243) (lf 35738222026805) (lf 1612345847780524070) (lf 3342667)) (node (lf 4228112411) (lf 11806492703664705503264) (lf 8523735087) (lf 3219847)) (node (lf 1433773) (lf 5167947789) (lf 139105000063196) (lf 12215148598))) (node (node (node (lf 13355786375) (lf 2064579) (lf 13355786375) (lf 13355786375)) (lf 12550856883) (lf 16980353229) (lf 3522863)) (node (lf 253971) (lf 139101174472885) (lf 66527500738633) (lf 3359067)) (node (lf 417827) (lf 6778626117) (lf 111225344864161882050265136) (lf 92368640737296)) (node (lf 7315365933) (lf 6376005711) (lf 1148555360443678910) (lf 16643981347))) (node (node (node (lf 13490266249) (lf 16107044971) (lf 13490266249) (lf 13490266249)) (lf 4228309031) (lf 140202699612319) (lf 3522871)) (node (lf 102815008792731) (lf 35738356146207) (lf 136904835670185) (lf 3539301)) (node (lf 125905692598437) (lf 40136939708425) (lf 203417839222834) (lf 10940022812)) (node (lf 7449485359) (lf 8781650092566125265038) (lf 3318163) (lf 136350717116456)))) (node (node (node (node (lf 1204357) (lf 12214689846) (lf 1204357) (lf 1204357)) (lf 35737416605737) (lf 22817767492) (lf 3277079)) (node (lf 18143082815497) (lf 8254890043) (lf 13134568226422339960868) (lf 3293509)) (node (lf 103914386186389) (lf 140200551833759) (lf 132507057823917) (lf 3359091)) (node (lf 10920940888539839889416) (lf 876635) (lf 2056315) (lf 109961766567966))) (node (node (node (lf 11074084997) (lf 13422362691) (lf 11074084997) (lf 11074084997)) (lf 132503030800529) (lf 14967087323) (lf 3227943)) (node (lf 1220629) (lf 35738221977629) (lf 8121032805) (lf 3342673)) (node (lf 122056462254222) (lf 1597507) (lf 132507191861423) (lf 3416479)) (node (lf 1532079) (lf 14832771277) (lf 139104060407996) (lf 1597475))) (node (node (node (lf 40133315338245) (lf 13422649416) (lf 40133315338245) (lf 40133315338245)) (lf 33538661834773) (lf 1826911) (lf 3309875)) (node (lf 450567) (lf 139100905971885) (lf 66528037642281) (lf 3277149)) (node (lf 1466531) (lf 125907571875973) (lf 132507192107217) (lf 9664225296)) (node (lf 11879686285) (lf 5302181903) (lf 70927023808625) (lf 17046683683))) (node (node (node (lf 86321394720901) (lf 2064491) (lf 86321394720901) (lf 86321394720901)) (lf 1499317) (lf 122060556402896) (lf 3244349)) (node (lf 981871590655615122) (lf 69823216705567) (lf 1925227) (lf 3457383)) (node (lf 6641602578041397330052) (lf 12101532526851584983048) (lf 2056419) (lf 105563585773596)) (node (lf 4228243471) (lf 62127843385361) (lf 3547567) (lf 105565196386356)))) (node (node (node (node (lf 1597575) (lf 16912924726) (lf 1597575) (lf 1597575)) (lf 62126769446957) (lf 778311) (lf 3375389)) (node (lf 82209907429028706310520840) (lf 3959840795) (lf 1044961022799544484) (lf 3424585)) (node (lf 990895282651824268) (lf 1581121) (lf 139104127590573) (lf 3375481)) (node (lf 385069) (lf 1794255) (lf 13946306040904549089338) (lf 136350046027806))) (node (node (node (lf 11074183301) (lf 876611) (lf 11074183301) (lf 11074183301)) (lf 1466419) (lf 9224371956933029675162) (lf 3522857)) (node (lf 3557007381) (lf 11658617006051033448476) (lf 7584161865) (lf 3490133)) (node (lf 35736342749201) (lf 1614019) (lf 1974385) (lf 3441023)) (node (lf 1417261) (lf 15906480325) (lf 70927023726687) (lf 13423108168))) (node (node (node (lf 9740205138888510980100) (lf 16913072200) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1387141674136125460) (lf 6375989279) (lf 3473717)) (node (lf 14496727176) (lf 9298023808194401697964) (lf 132506789388489) (lf 3293535)) (node (lf 55528357437477) (lf 5302198343) (lf 1085498367919587504) (lf 9664552976)) (node (lf 15906218149) (lf 16040730831) (lf 1729453183866896448) (lf 105564391079976))) (node (node (node (lf 25840603766799) (lf 136355548954736) (lf 25840603766799) (lf 25840603766799)) (lf 12953493673) (lf 14899937488) (lf 3244351)) (node (lf 1286173) (lf 96114251527134608856891438) (lf 1007723) (lf 3260781)) (node (lf 3154452519) (lf 7969930299079227113608) (lf 1126035161941164210) (lf 10469859356)) (node (lf 11879702671) (lf 14027448521) (lf 3326217) (lf 125356405981236))))) (node (node (node (node (node (lf 286725) (lf 16912908340) (lf 286725) (lf 286725)) (lf 16040452239) (lf 16174948557) (lf 3522833)) (node (node (lf 113810124972175) (lf 17047715966) (lf 113810124972175) (lf 113810124972175)) (lf 1581225) (lf 59930162520133) (lf 3440961)) (node (lf 51129505521685) (lf 140200686117047) (lf 1941613) (lf 3342703)) (node (lf 783718705347707014) (lf 630851) (lf 206716776947816) (lf 139648446742556))) (node (node (node (lf 2483101701) (lf 125357211287616) (lf 2483101701) (lf 2483101701)) (lf 91882494649641645491191824) (lf 16711885001) (lf 3244321)) (node (lf 936845489248256140) (lf 12819325083) (lf 7449665575) (lf 3244363)) (node (lf 6375612447) (lf 11806208975238779502624) (lf 69826572574799) (lf 3506553)) (node (lf 483363) (lf 7315529805) (lf 17114816699) (lf 12080021539))) (node (node (node (lf 73735) (lf 16643981379) (lf 73735) (lf 73735)) (lf 92484965266054652776169490) (lf 16980353243) (lf 3326251)) (node (lf 10537312389) (lf 139100906021045) (lf 66528037642341) (lf 3473751)) (node (lf 1335331) (lf 5167980613) (lf 62129722499121) (lf 85771570872336)) (node (lf 3020201997) (lf 8707854109071898083468) (lf 14093889002892771967038) (lf 1925283))) (node (node (node (lf 13490004101) (lf 136354743648356) (lf 13490004101) (lf 13490004101)) (lf 1499191) (lf 17114587343) (lf 3424567)) (node (lf 10404369013426366930962) (lf 35738356211759) (lf 136905372803273) (lf 3391845)) (node (lf 55528894275589) (lf 113812943986823) (lf 1007715) (lf 139647641436176)) (node (lf 3288719399) (lf 16040845519) (lf 3252619) (lf 11275165736)))) (node (node (node (node (lf 548883) (lf 13087719478) (lf 548883) (lf 548883)) (lf 62125695688745) (lf 16174948497) (lf 3162391)) (node (lf 9346855575561) (lf 4228358203) (lf 13134568226422340206660) (lf 3178821)) (node (lf 85835946946058649289785356) (lf 140200551866527) (lf 13429734148749316948012) (lf 3457393)) (node (lf 26940786663433) (lf 745551) (lf 206716776947816) (lf 100066161770526))) (node (node (node (lf 4630683653) (lf 136352327729216) (lf 4630683653) (lf 4630683653)) (lf 132503030833321) (lf 6241869851) (lf 3260709)) (node (lf 172051) (lf 35738222026781) (lf 1612349146718060582) (lf 3359055)) (node (lf 4228112399) (lf 11806492703664571285536) (lf 110621361578709332567638062) (lf 3277179)) (node (lf 1532077) (lf 7315628109) (lf 139105000063164) (lf 12885426211))) (node (node (node (lf 11208351879) (lf 17046683715) (lf 11208351879) (lf 11208351879)) (lf 6863008549520194945170) (lf 14832738461) (lf 3244337)) (node (lf 450579) (lf 106115557073053) (lf 66527500738601) (lf 3391835)) (node (lf 811043) (lf 6778560517) (lf 111225898279995991730552880) (lf 98965710602256)) (node (lf 90673421238059478307602444) (lf 7449747535) (lf 1148555360443547838) (lf 16644333688))) (node (node (node (lf 24740957921293) (lf 16108052592) (lf 24740957921293) (lf 24740957921293)) (lf 1396149973036711974) (lf 140202699514015) (lf 3359035)) (node (lf 120407194837147) (lf 69823350956079) (lf 1080992018976014504) (lf 3359079)) (node (lf 125906229469349) (lf 44535120437257) (lf 2056439) (lf 92369446043676)) (node (lf 4228243495) (lf 1712209) (lf 3326211) (lf 16912810024)))) (node (node (node (node (lf 1597573) (lf 15772074038) (lf 1597573) (lf 1597573)) (lf 26941055115281) (lf 22817767444) (lf 3293463)) (node (lf 26940249612297) (lf 4228341811) (lf 130307766132963) (lf 3342661)) (node (lf 846763051944411276) (lf 140200551768223) (lf 139104396091597) (lf 3391859)) (node (lf 10920940892388331929608) (lf 12175328519692063703106) (lf 8523833435) (lf 125354929586206))) (node (node (node (lf 13221568645) (lf 13423370312) (lf 13221568645) (lf 13221568645)) (lf 132504104607889) (lf 14832853147) (lf 3375401)) (node (lf 1946329107) (lf 35738221912093) (lf 7047258185) (lf 3375445)) (node (lf 122058542669978) (lf 565315) (lf 140203773255855) (lf 3359103)) (node (lf 1925295) (lf 15906513101) (lf 2089087) (lf 1335363))) (node (node (node (lf 40134925950981) (lf 15772221512) (lf 40134925950981) (lf 40134925950981)) (lf 29140480991253) (lf 8523604059) (lf 3375413)) (node (lf 1252030385236361222) (lf 139100905971869) (lf 62129453998121) (lf 3293533)) (node (lf 1859747) (lf 918844288368394372) (lf 132507057856721) (lf 13087408144)) (node (lf 15906250925) (lf 7449862223) (lf 70927023808577) (lf 17046986878))) (node (node (node (lf 112710479126669) (lf 2064619) (lf 112710479126669) (lf 112710479126669)) (lf 1581239) (lf 122060556402896) (lf 3309885)) (node (lf 981886983952629915) (lf 69823216672815) (lf 893035) (lf 3539303)) (node (lf 8412490009117514285188) (lf 12101532530700077023240) (lf 2056403) (lf 10469531676)) (node (lf 7449600047) (lf 12396716465226540220488) (lf 3383707) (lf 12080144436)))) (node (node (node (node (lf 1597587) (lf 139650191573046) (lf 1597587) (lf 1597587)) (lf 35737416572945) (lf 22952001606) (lf 3440925)) (node (lf 82209907429036952849072140) (lf 8254873627) (lf 1062975421309026468) (lf 3457353)) (node (lf 1302559) (lf 35738356260913) (lf 8855504637150434525356) (lf 3408249)) (node (lf 483373) (lf 1053962173398220994) (lf 17114833147) (lf 16912728094))) (node (node (node (lf 13221666949) (lf 1925187) (lf 13221666949) (lf 13221666949)) (lf 3691421747) (lf 1810525) (lf 3162411)) (node (lf 3556941829) (lf 11658630518499183001628) (lf 7584161833) (lf 3539285)) (node (lf 35736342732817) (lf 1630403) (lf 62129856946257) (lf 3473791)) (node (lf 3288703013) (lf 13758931085) (lf 69826438225983) (lf 15301640227))) (node (node (node (lf 9740205152082650513412) (lf 139651399532616) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 1387137825643986964) (lf 8523603999) (lf 3506485)) (node (lf 1269787) (lf 1564735) (lf 132506789388457) (lf 3318163)) (node (lf 29139809902597) (lf 598087) (lf 8892402629997261095088) (lf 15771762704)) (node (lf 12684992653) (lf 14027448463) (lf 3162371) (lf 11274838056))) (node (node (node (lf 9961593105863934074886) (lf 16913399920) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1581237) (lf 14765719760) (lf 3277119)) (node (lf 33537051025429) (lf 96114251527134608856825886) (lf 1941739) (lf 3309933)) (node (lf 3691323431) (lf 8560262138234951729288) (lf 17114800375) (lf 15771861020)) (node (lf 16040468655) (lf 132505178595529) (lf 3244301) (lf 12080472116))))) (node (node (node (node (node (lf 548869) (lf 139650057355316) (lf 548869) (lf 548869)) (lf 1450033) (lf 14027432081) (lf 3178773)) (node (lf 96217938911367) (lf 2040001) (lf 59930162520101) (lf 3473729)) (node (lf 51131384602653) (lf 106115691307167) (lf 62129722662989) (lf 3375473)) (node (lf 1384489) (lf 745549) (lf 206716776947816) (lf 10603487262))) (node (node (node (lf 4630585349) (lf 12885778496) (lf 4630585349) (lf 4630585349)) (lf 132503030849705) (lf 1794139) (lf 3293473)) (node (lf 936845489248256136) (lf 16845856923) (lf 1612349146718289990) (lf 3260747)) (node (lf 52231030448159) (lf 11806492703664705601584) (lf 69826572574767) (lf 3539321)) (node (lf 876603) (lf 6241755205) (lf 139105067049149) (lf 12080930868))) (node (node (node (lf 319495) (lf 16644595832) (lf 319495) (lf 319495)) (lf 12550840499) (lf 14832853149) (lf 3391789)) (node (lf 12147990677) (lf 139100906021021) (lf 62129454227529) (lf 3490135)) (node (lf 303139) (lf 6778593349) (lf 111225898279995991999184976) (lf 9663963152)) (node (lf 7315234853) (lf 1695823) (lf 14093884496544365527102) (lf 16107044899))) (node (node (node (lf 11342585993) (lf 16913301604) (lf 11342585993) (lf 11342585993)) (lf 4228309043) (lf 14966972575) (lf 3473719)) (node (lf 10404369013426501148690) (lf 35738356211743) (lf 136905372803241) (lf 3457381)) (node (lf 88255274378863047984037892) (lf 113263053914246) (lf 1007667) (lf 86871887822876)) (node (lf 4228259887) (lf 14966972559) (lf 3260675) (lf 15771959336)))) (node (node (node (node (lf 9518817198302440767492) (lf 109963377180726) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 35737416622097) (lf 119860928987282) (lf 3211543)) (node (lf 26939175854089) (lf 4094124083) (lf 13134568226422340206628) (lf 3227973)) (node (lf 85837127663781805736280084) (lf 105015642808479) (lf 13429720636300764741676) (lf 3482023)) (node (lf 26940786647049) (lf 876623) (lf 16712130793) (lf 105563719991326))) (node (node (node (lf 4630814725) (lf 16913006656) (lf 4630814725) (lf 4630814725)) (lf 106114751766673) (lf 8255168603) (lf 3309861)) (node (lf 417811) (lf 33539064504349) (lf 1908841) (lf 3211601)) (node (lf 6375858207) (lf 12953559217) (lf 140203907735759) (lf 3309947)) (node (lf 1925293) (lf 6241755149) (lf 139104999932092) (lf 12886237248))) (node (node (node (lf 1122313) (lf 17047249022) (lf 1122313) (lf 1122313)) (lf 1482805) (lf 16980353181) (lf 3227955)) (node (lf 253959) (lf 139101174472877) (lf 57731139051561) (lf 3178845)) (node (lf 1351843) (lf 97926681079912863791333380) (lf 111225898279994892218925104) (lf 100065222246416)) (node (lf 11879686309) (lf 6375989319) (lf 1148555359906676926) (lf 2064419))) (node (node (node (lf 9887797121270329483268) (lf 16643981419) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819292339) (lf 14967087321) (lf 3440955)) (node (lf 102814874558611) (lf 69823350956063) (lf 1117020815994978472) (lf 3408231)) (node (lf 125905424130181) (lf 12101532530700077023300) (lf 2023651) (lf 98966515908636)) (node (lf 3154436111) (lf 62127843434569) (lf 3350935) (lf 139649252048936)))) (node (node (node (node (lf 1204359) (lf 131953610063926) (lf 1204359) (lf 1204359)) (lf 62125695672361) (lf 22817570836) (lf 3244315)) (node (lf 44532435656713) (lf 4228341787) (lf 1062977070778040516) (lf 3375433)) (node (lf 990878240020267148) (lf 7084410014100092207262) (lf 139104396091565) (lf 3539315)) (node (lf 10920940892388331913224) (lf 1695949) (lf 8523833403) (lf 15771877406))) (node (node (node (lf 11074117765) (lf 15301640259) (lf 11074117765) (lf 11074117765)) (lf 7084346957107568115856) (lf 14967070875) (lf 3408169)) (node (lf 3556941843) (lf 33538661785629) (lf 7047258153) (lf 3391829)) (node (lf 122058542669966) (lf 581699) (lf 1080995317913600174) (lf 3383707)) (node (lf 1925307) (lf 14027432077) (lf 70927023824991) (lf 1597603))) (node (node (node (lf 40134926016521) (lf 131954818023496) (lf 40134926016521) (lf 40134926016521)) (lf 33538661720085) (lf 6376087583) (lf 3391797)) (node (lf 1777813) (lf 139100905906333) (lf 66527500509225) (lf 3342685)) (node (lf 1351717) (lf 1026932878448541828) (lf 132506789224625) (lf 109960827043856)) (node (lf 12684992677) (lf 100949364644900102929432590) (lf 70927023743041) (lf 98967321215016))) (node (node (node (lf 112710479093893) (lf 17046683755) (lf 112710479093893) (lf 112710479093893)) (lf 1499305) (lf 14899970264) (lf 3326269)) (node (lf 981886983818403986) (lf 69823216607263) (lf 909419) (lf 3178861)) (node (lf 1368103) (lf 12101532530700077006856) (lf 2056371) (lf 109961632350236)) (node (lf 91277957943850287122137102) (lf 12396576851988690042896) (lf 3178761) (lf 13087703092)))) (node (node (node (node (lf 873787397950718084) (lf 12885450816) (lf 873787397950718084) (lf 873787397950718084)) (lf 62126769446953) (lf 16711885001) (lf 3522845)) (node (lf 82209907429036952849072136) (lf 94905178124558541550665754) (lf 1062977070777794724) (lf 3490121)) (node (lf 2214846491) (lf 70922862583869) (lf 1957999) (lf 3424633)) (node (lf 876589) (lf 1679437) (lf 16980599003) (lf 139648580960286))) (node (node (node (lf 13221798021) (lf 1925315) (lf 13221798021) (lf 13221798021)) (lf 3959857203) (lf 6241869853) (lf 3244331)) (node (lf 10182836931262867980292) (lf 106115557187765) (lf 8121032777) (lf 3359063)) (node (lf 1297054836638056464) (lf 1728707) (lf 62129856946225) (lf 3506559)) (node (lf 4094042157) (lf 15906611405) (lf 14093889002893577404510) (lf 15302156388))) (node (node (node (lf 9731907719) (lf 15301697636) (lf 9731907719) (lf 9731907719)) (lf 11363464594523139899412) (lf 12913288357382577569822) (lf 3522869)) (node (lf 32437673631771) (lf 35738356244535) (lf 136904835899593) (lf 3342687)) (node (lf 55528894308389) (lf 4899528711) (lf 1085498367919390896) (lf 131951059927056)) (node (lf 15906349229) (lf 14966972615) (lf 3187075) (lf 13087604776))) (node (node (node (lf 9961593105864873598982) (lf 139654083887216) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1482921) (lf 1859683) (lf 3350935)) (node (lf 51129237069845) (lf 96114251522628260181950494) (lf 1958123) (lf 3342701)) (node (lf 2751782919) (lf 8560262142083443769480) (lf 16712130743) (lf 131951865233436)) (node (lf 12819226791) (lf 16174948559) (lf 3244303) (lf 15772057652))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xca22cdc4fb0b35 0x205a443c13905ce 0x76408a48898972 0x1ccc372411583ae) (w 0x1e2445c7090dcb 0x1cdc35f43bd877a 0x223e39b8660911b 0x6a417a817904d9)) (q (w 0x1794315863f02ce 0x3c2ee85e30bbe 0x224e102808a9123 0x22562eb85210b81) (w 0x225e2b885750b91 0x45c08d82a301f1 0x119c231839c9133 0x22762ce85aa9137))) (q (q (w 0x1f6a44fc7370e69 0x1fea450c82d0512 0x228e40088050a22 0x229613f827d0fb5) (w 0xc0618083070371 0x2162183c481094d 0x16ba453c4230842 0x1cdc35a48a98b3a)) (q (w 0x1c8430e48ab8d7e 0x1ccc341461d8cb2 0x22b614388a08cb3 0x228445682850fd5) (w 0x1bee38186fa9143 0x22a2456c40908e5 0x22ac20b48af8596 0x1c4c2b548ab883a)))) (q (q (q (w 0xa0c3f547138bea 0x17542e148b184fe 0x167416985ae9167 0x1bcc38786c4916b) (w 0x22e64478654916f 0x202245dc7330d6d 0x1f6245ec7db04ee 0x22f645e8275050a)) (q (w 0x208a45fc6590cad 0x108442e48c18842 0x231621087929187 0x22c43eb82891005) (w 0x231e2ce85ac9163 0x1a02464c2e90b85 0x183c06a48cb8e6e 0x1dcc142876c919b))) (q (q (w 0x7cc0f7826c919f 0x234e330826c91a3 0x1dda46ac40908f9 0x8f412e48d78842) (w 0x236e39b870691b3 0x14442d948dd8dda 0x17ae2f5861491bf 0x22943f982850fad)) (q (w 0x190c36e86a88c2b 0x6e2452c1a9072a 0xf4c20e48e18a62 0x239615485ae91c7) (w 0x19160d485ef0c89 0x239e32b87330e39 0x4da474c8d90b12 0x15a424848eb8612))))) (q (q (q (q (w 0x23be16a85ae91db 0x1e22478c5a10371 0x1c6430848f381a2 0x1f5c13b87f08c23) (w 0x9fc13987d891eb 0x9dc3b848f591ea 0x1ccc32b48f78eda 0x1f34423801e91f3)) (q (w 0x1f9413b8812908f 0x9dc144881891f7 0x114428a85b291fb 0x1aec370865c91ff) (w 0x105c481c25d1203 0x1c3c35c4905847a 0x124420b89078dce 0xc2e18581b89213))) (q (q (w 0x1aea465c8cb0e69 0x14142d946bb8dc2 0x2436390871e9217 0x24462c3890f8d0a) (w 0x22ec38e49138656 0x162448bc417122b 0x246e39b86ec9233 0x175c43d491d8dc6)) (q (w 0x190e32181a8923f 0x1cd2490c46908f5 0x113c477473591b6 0x248e1f0853891b7) (w 0xf7c21983b90739 0x23aa492c47b08fa 0x1a406d48eb88d2 0x9e414187f0924f)))) (q (q (q (w 0x24ae174826c9253 0x195e32b87330c6d 0x1b0a496c1570321 0x107439d86c38e42) (w 0x24c6390869a925f 0x1992499c59d0b91 0x178a332c73b0e42 0x24d6007863f0e32)) (q (w 0x107249bc2d30371 0x24da35fc5f50d7e 0x1c6435242c5858a 0x1adc3998698926f) (w 0x24ee11e826c9273 0x24f616382d70371 0x17b249fc15f0921 0x1adc20945ed8bde))) (q (q (w 0x75c0dc45ef8be2 0x104c1a184968be3 0x1b1e37086c69283 0x13244a1c15f0321) (w 0x251e174893a928b 0x252641283471045 0x1a7a2d2c5a50371 0xd1c209469f8dc2)) (q (w 0x17942f1800e8dc3 0x17962fa88d28bc7 0x7e60ff81f90661 0x4d20ffc3ed0ab1) (w 0xd1c3fd45f581d6 0xd1c40748d38ff2 0x17cc31d494b9022 0x19ae2f9866a8c77)))))) (q (q (q (q (q (w 0x6a232fc5f30cbd 0x18fc0d44935926a 0x25362b4826c8c7f 0x6e2352c6a50729) (w 0x1c3c38642bf857e 0xd1c263836e8e1b 0x11ac076843a929f 0x87c4a249518b46)) (q (w 0x153c2f9871092a7 0x1c3c34e45f38d12 0x24e649c84168d3b 0x170a4aac2d10ecd) (w 0x177400749578ace 0x1c3c31c45dd8bbe 0x18e618285ca8bbf 0xe722d2c5030b49))) (q (q (w 0x16742e5495981da 0x196632c86b692b7 0xc624aec697129d 0x18d2077c0e901de) (w 0x198633083198e6e 0xafa4afc2e71275 0x1cd42a442bf8592 0x258620f85908593)) (q (w 0x4dc09a83e312b1 0x6421f1c33d1136 0xbbc2e1489b8c76 0x15a4247495988ba) (w 0x15942e3496384ba 0x14842df45c7894e 0x37c07088a492cb 0x1cd639a854c92cf)))) (q (q (q (w 0x105a4b4c7210e75 0x21d415f496b868e 0xb340dc42bf8596 0x11a42e642c18582) (w 0x25b64a48416859b 0x1c2a4b7c7330ddd 0x1c1c2a6470b8e42 0x222e44585488e43)) (q (w 0x25c6225840308f9 0x12324b9c0e10861 0x1cdc30d4907920e 0x3844b9810f0d96) (w 0x186e4b486f081c3 0x1ada378c70f0de5 0x234c20b46b792de 0xffc23d46f386d2))) (q (q (w 0xc6618c86ec92d3 0x1bb6442845d0f39 0x1a6a373c70f0dcd 0xddc2a7869b8e16) (w 0x1052387c05707e6 0x12b248ac585122a 0x14442d6496f8632 0x25d62d6887492e7)) (q (w 0x3a4bbc3b508f9 0x15c1bb45ed8bda 0x205c068879892f3 0x25f6041813692f7) (w 0x12a2185c3110615 0x1c2c38f497f8902 0x1c7e49c83728e17 0x12aa344c68b0d11))))) (q (q (q (q (w 0x26061ae89398902 0x11c62d584710abd 0x260e3b1822110f9 0x11da30dc61b0b89) (w 0xb0c0dc498588a6 0xd7420e42c3859e 0x1d44110882a930f 0x188634586209313)) (q (w 0xcaa4c5c43d1309 0x16924c6c589121e 0x263e2e885cd0a62 0xd3c1ca89370d1d) (w 0x17542ec887e926f 0x264e2ec887c9323 0x1e744cac0d11035 0x16ac2b9849c932f))) (q (q (w 0x6e418685cc9333 0x15b42e845a58b4a 0xd1c43345cf8b9e 0x7640ba45d190b6) (w 0xfa444941d9806e 0xe601c83bc9127 0x9320ecc14f03b1 0x13fc29c415382a6)) (q (w 0xd9e19e8366849b 0x103a1dec4ff0a6d 0xcec1ab433f867e 0xd5619d835486af) (w 0x14720a8c1510309 0x53c0ba418589fa 0x5ce0a7817282eb 0x142a207c4ff1245)))) (q (q (q (w 0x13d4287450b89ea 0x143627a850c8a1f 0x9120c1c1490305 0xcd41a742458296) (w 0x147627b852c869f 0x5a20b3c14702cd 0x12d44c04169828e 0x14de19d89248a5b)) (q (w 0x1c3a29cc45911c5 0x115c070470f8442 0x22460a3889081c3 0x3a2f4c5e9001d) (w 0x179c00745e18bc2 0x179e31e81a8801f 0x7320d4c6410351 0x19240e6463d8c8e))) (q (q (w 0x7de32581f6839b 0x912320c64f0489 0x194c12246478ca2 0x1926336829e848b) (w 0xe5214fc66f053d 0x1a8c1ca464b8d42 0x194635383948c9f 0xe52329c6a90729)) (q (w 0x1ab41eb43958d56 0x19b6365843087af 0x15aa218c6cd0861 0x1c5c2b5466f8e2a) (w 0x1a86396859a8ad7 0x166a351c7310b35 0x1cdc324459b8e5e 0xf5e39b83d68c93))))))) (q (q (q (q (q (q (w 0x18f2336c7370cd9 0x1ccc218463d8e66 0x19be399866e8863 0x181230fc68b0c3d) (w 0x1a2c0e646058d16 0x7de34581f6839b 0x183233cc7290cf1 0x1ca42f3460d8e52)) (q (w 0x192e394864a8bcf 0x193a2f0c72b0bc1 0x1c64304464f8e56 0x18ce38c86328c13) (w 0x1902345c7190d1d 0x1c0c31646418e32 0x1a3e38186908c5b 0x6a2007c703001d))) (q (q (w 0x1c0c32841a98e06 0x180636e86008ca3 0x1a4a313c6dd0c4d 0x1b7435846918dba) (w 0x1a9e36e86d48d27 0x17a2354c6dd0db5 0x1b7432945e98dba 0x180e33f86028ca7)) (q (w 0x17ea318c67f0c61 0x19fc30545fb8cfe 0x19de33f86768c17 0x7a314c67f0c51) (w 0xcec00f467f907e 0x1aae3d9801e8677 0x7a199c333003d 0xd0400f433d867a)))) (q (q (q (w 0x1ab63ef801e8683 0x7a358c839003d 0x208400f46cb906a 0x1b56425801e8d9b) (w 0x7a36dc84f003d 0x203400f46dd9086 0x1c563fb801e8e07 0xe7200fc755003d)) (q (w 0x1edc1ce401d803a 0x5600a839c8e2f 0x1c5a00dc01b0739 0x1f1433f439d8f8a) (w 0x5160a286aa8cff 0xd02199c7b50665 0x1e8c356434182aa 0x1ab63df86b08d57))) (q (q (w 0x1b32358c7bb0d95 0x1f4436a46cb8f5e 0x1b563ea86da8d9b 0x1c0a36dc7c90db9) (w 0x1e9c38a46dd8f56 0x7e3a4801e8e07 0x258a387c4d50e1d 0x2444196471582be)) (q (w 0x1c660af84928e2f 0x1ca60af88ed04b1 0x24d2395c2b30f05 0x574396c241047e) (w 0x2022397c26104b6 0x1b94394473181a2 0x74423472991f2 0x1cce43880150036))))) (q (q (q (q (w 0x136c20483530701 0x168411682d88e6f 0x14442d985ab0ac6 0x119400d474989ba) (w 0x77c2d7475588c2 0x239c12d47b3830a 0xca23dbc23d0b0e 0xbbc2c487c5921e)) (q (w 0xacc38b47df8baa 0x203648b858a8fef 0x13a41bf48218176 0xacc3ef48358812) (w 0x20e61ae87f88fbf 0x24cc2e68203062d 0x1484400483f8b3a 0x21a41a3885c9087))) (q (q (w 0xbbc173881c908f 0x176411189129097 0x221e4888886909f 0x16aa471c5d51109) (w 0xffc23947b38f66 0x1c2c2a748e788ca 0x1c2e26883f30b0a 0x105a476c1d90235)) (q (w 0x754478490f9176 0x24d20eac5b30b5e 0x1732478c17b02fe 0x8a40dc49118b3a) (w 0x5f44bf4229845e 0x13d427b8548845f 0x5240a381909227 0x194c37e850e922f)))) (q (q (q (w 0x249605984169247 0x1e32485c43d1215 0x1e7a4b1c81d0612 0xc0e4b18303060a) (w 0x16ba4b1c17d0955 0x743654981877e 0x9b24cdc0150036 0x6c36a499d8ace)) (q (w 0xcc236ac879002a 0x1484253499f8612 0x170a4d1c4811343 0x14842a342f385e6) (w 0x79c0f585c0934b 0x26a619a8412934f 0x26ae0f381eb0b89 0x192c4d6c6f70a19))) (q (q (w 0x13d40e083a5135f 0x26be27a89ae9363 0x26744d349b38382 0x124a4cec1e703ca) (w 0xbc413649b5805a 0x26e60e0850c936f 0x24424dbc243136d 0x13e424749bb8626)) (q (w 0x26fe2b484aa937b 0x27060a481470325 0x25fa4e1c0490955 0x1c8a4e2c1eb03ca) (w 0x162c24789c78dce 0xf5425349c98902 0x11c4e149cb879e 0x273616e826c9387)))))) (q (q (q (q (q (w 0x124a4dac1611369 0x17024e7c3a7075a 0x15dc2d742f985f2 0x191437f49d184c6) (w 0x16fa4e9c4f51372 0x22ca4eac4fb09ee 0x21da4ebc2e30b2e 0x22be4398827115e)) (q (w 0x4324ecc3ad0919 0x14142d549db855a 0x26f627a89bc93bb 0x1c4a19dc03f0675) (w 0xac0c949df8902 0x7400d86ac93c3 0x1a7c39246ad802a 0xb2c3e882be93c7))) (q (q (w 0xcee0a7833a857f 0x266a037c06f0221 0x55c249499b9052 0x279e1d085ee93cb) (w 0x12324f4c2eb0655 0x17024f5c4f509f2 0x14bc49949ed8b2e 0x162c378872293df)) (q (w 0xb4c28b88c693e3 0x27d60bb827093e7 0x27de10482130c85 0x16744f9830b0b99) (w 0x27ee18c819493f3 0x12aa4fec59f0e65 0x120425b822f07a2 0x16842d649ff82fa)))) (q (q (q (w 0xcee00d833a9403 0x18d2501c01b0db9 0xb544e845e58bca 0x21e400e86d4940b) (w 0x281e0ad84908dab 0x12040be89fb0955 0x8ac0dc4a09896e 0x6c36d422b8462)) (q (w 0xde2118c86d003a 0xef21bfc37f006a 0x260446342038406 0x14c418a85ca8db7) (w 0x282e2be85909303 0x27a2506c24904c5 0x60413649e9841e 0xf242534a0f85ca))) (q (q (w 0x1cc36543cd879a 0x20605380a90102 0xcdc19a836f1065 0x29c01880a49423) (w 0x284e38e8588814b 0x184c06a4a159176 0xfec23d4a17801e 0x8040454a1988ce)) (q (w 0x286e23181350266 0x28761fd8403003a 0x1ce250dc39b1435 0x16044ad4a1f8cde) (w 0x288e28885aa9443 0x1072512c2230e15 0x10f423b4a2788a6 0x28ae29085c49453))))) (q (q (q (q (w 0xd3a516c4bf0fc1 0x17ba517c5dd0d1a 0xf941de4a31868e 0xd6c29c83d69467) (w 0x129a1ebc88d0a4a 0xd1c4844539916e 0x28d62048562916f 0x123a51bc907082d)) (q (w 0x11ea51cc4810962 0x10a420a4a3b8812 0x5240a5826c947b 0x1dd40768790947f) (w 0x290e1f684789483 0x11da522c0d10f21 0x108c523c435086e 0x292e21184769493))) (q (q (w 0x29363ba80ed1489 0x173a527c90104b5 0x81409b4a518a62 0xa143ee4a538b9e) (w 0x246405d8a4c94ab 0x10341de4a4d866a 0xc242e782051126 0x16dc3c8884d11d6)) (q (w 0x2234389841d01a2 0x295252bc339066e 0x1a5c1b78a5989ae 0x293423c83ed14ae) (w 0x8f423b84211066 0x21141cd8335066e 0x202c21b84351492 0x293613e87f48737)))) (q (q (q (w 0x1c6c2c5439b8736 0x20dc265848c94af 0xce419a85050a22 0x162c4e3848c94b7) (w 0x20dc19c83350966 0x271e2d585050a22 0x107252ec4350872 0x86c32286df08be)) (q (w 0xb9417482df05ce 0xcdc1548329065a 0xe4441d87b10716 0x20cc2688a108c8b) (w 0x16ba3d8c3ed0816 0x1c6c344888d0c8a 0x10d421c85890e4e 0x212452e88410bb2))) (q (q (w 0x26a408284168c8b 0x3443c880ed0eea 0x162438e88bb066a 0x4f4520483b8bb2) (w 0x103423c4a418276 0x1d4c41d884114bf 0x10d421b86451482 0x20ee20488328c8b)) (q (w 0x292442286451015 0x12421cdc39b103e 0x296c2d54645899a 0x29261f684749483) (w 0x3cc00a80771131 0x11d203bc83d0666 0x7403b4a5b87f6 0x2cc4c288aa80ef)))))))) (q (q (q (q (q (q (q (w 0xcdc210806501b6 0x135c3ee4a61866a 0xcdc027806306e6 0xffc00a4a63866a) (w 0x299e420840514cb 0x11e41f6836f09a2 0xcdc2c487250d3e 0x29844198335107a)) (q (w 0x299c23c4a6188a6 0x114c530883d0bb2 0xe6c40f8337083a 0x19bc354859a94c3) (w 0xba416f826708be 0x26a408581050652 0x1c9c38e86891176 0xcd41c589190b12))) (q (q (w 0x721c5c3910672 0x11e4420840507fe 0x1074229838b0bb2 0x3a43ba883d066e) (w 0x291408e8a610666 0xe2e405839b103e 0x239c234840500ed 0x1de41e847708fa)) (q (w 0x1dc2108a411065 0x213442488410b3a 0x162405985d50bb2 0x22ec372871b082e) (w 0xcd41c586c1111a 0x162a03bc81f0736 0x26a445d871d097e 0x1aa621088330717)))) (q (q (q (w 0x11942e748e7887a 0x3d400e82a50a5e 0x20cc204892101e6 0x2104227844b0716) (w 0x17542ec884d1092 0xcca07ac43d107a 0xffc1c5c01d002a 0x299e41e83b314c3)) (q (w 0x17ba534c44f1091 0x284c21e85ef866a 0x207c03b88e701ea 0xf7409b40778736) (w 0x134c2c543dd88f6 0x20dc2d685111082 0x212414287dd02be 0x22ec32f871d11b2))) (q (q (w 0xcd405d84190d7a 0xa8c1538a4d087a 0x284e534877501ee 0x135c4198a191489) (w 0x743548a550b16 0x96a354c43d107a 0x112c4244a6b8176 0x22ec38e86a914db)) (q (w 0x284c21e83350826 0x298c4f1858a8d53 0x36c032883309ae 0x57c32249e38666) (w 0x5ca322c339066a 0xe6c35441db83b6 0x11e2354c0771016 0x223419b841d08a6))))) (q (q (q (q (w 0xb442d94a138e36 0xdbc1f68a1294c7 0x1a7c19a833709ae 0x10844194a138e4a) (w 0x1dd2509ca551426 0x278c3c880bb01d2 0x278e19a80d1082e 0x258e19c833712c5)) (q (w 0xa143fa89e30fb9 0x202c3548a1304fa 0x249403b871d1176 0x249619a871d1176) (w 0x134c26b883b1081 0x20ee23e82850fba 0x20ca4f1c40514c1 0x162c41d842114b2))) (q (q (w 0x1de3548077124a 0x1b94354c71d0b15 0x167416785ac9077 0x167446d42cf8a36) (w 0x1b6c2368014924b 0x6b40d982a30b4a 0x20f43da80f701e6 0xca20d6c59d0afa)) (q (w 0x2ec15984190cb2 0xcd449f4659866a 0x226c37546db8672 0xce42c9871294ab) (w 0xc601880da94b3 0x2602530c0c50236 0xc5416649818b3a 0x52537c57d0b3a)))) (q (q (q (w 0x292c23e8467076a 0x131c41b4a718846 0x21044cc883306e2 0x25c402780330d2e) (w 0x36c52c84050762 0x119c2d583ed002a 0x108c5258a7108fa 0xb5408987f5047a)) (q (w 0xa8c07c80f7089e 0x44e19a883d066e 0x16bc2d08a7101f1 0x44c41e844f0b66) (w 0xa0438787dc81f3 0x175c09e86590fea 0x299c20088410ea6 0xcd450c847b1066))) (q (q (w 0x10f4211846705d2 0x16b42258505002a 0x6b4153884d0b5e 0x3e43ba80f701e6) (w 0xe6c405883d0226 0x207c1998077108a 0x3e603b8845050e 0x16ba089c40108f5)) (q (w 0x119c08941ad8896 0x4e409e87910ea6 0x96c30e810e8227 0x1fd411e82b30176) (w 0x113c3ba81130506 0x108c2d780dd087a 0xa1c40f81ad003a 0x195412d410f907a)))))) (q (q (q (q (q (w 0xacc05d81138e26 0x1fd20d6c339047a 0x2912140c1ad0506 0xa06140877501d2) (w 0x164c1408287103d 0x10f420c410f821e 0x164c32e85ab0d76 0xcd405d81ad04b6)) (q (w 0xa0c3fa823d0552 0x1dd414182d903be 0x291440f82a301d2 0x202c07c810f050e) (w 0x1de03b88450736 0x129a07cc4c312c5 0x20f44f1410f8a3e 0xa062348a44835b))) (q (q (w 0x126203bc0771091 0x114c52542a78a22 0x1f721cdc337083a 0x1b1437880f90512) (w 0x119c09b439b8736 0x6c04482a50763 0x113c22580f301ee 0x5c41e839b086a)) (q (w 0x80c2e640f39092 0x24aa101c57d0b92 0x14dc1c0439b8cd6 0x25c4523801a8833) (w 0x291441e88491432 0x1dc21180f31066 0x286410140f39016 0x18762888848898f)))) (q (q (q (w 0x10e62d0843901ed 0x210232cc8df106d 0x132c26888371446 0xfb421088331422) (w 0x4da387c47908ee 0x3dc00d82a50112 0x1e4438784350896 0x1ae4229869d01a2)) (q (w 0x20f419b84171156 0x22600b8439066a 0x1dd404480bb1499 0x26a407a8a148113) (w 0x3d621e843511ce 0xca4152c1051351 0x1c9c38e86891176 0xc5442685d50b12))) (q (q (w 0x21c21b813705ba 0xa8c16280f701e2 0x5c41e87b50552 0x16bc3ba80bb0fea) (w 0x207c07a80170872 0x297400d40878112 0x210423c83ff080a 0x22ac48c84530bb2)) (q (w 0x22440f80f5010e 0x1dc19a883d066e 0x1de40580f3108a 0x134452c8a411081) (w 0x2fc4198a11047a 0x11dc30583ed0842 0x110c22986d708f2 0x223434f89a9083a))))) (q (q (q (q (w 0x1c6c39288bb0dca 0xcdc2c489190e3a 0xe1419a800d000e 0x16744e340878722) (w 0x17542ec884d1082 0x1dc22780fb010e 0x21e40580f3108a 0x2234044ca2708ed)) (q (w 0x3c619b871b1426 0x196207ac4b90b15 0x3d43ee8841099a 0xb4407882850b16) (w 0x3cc4228087103e 0x16ca03bc077089e 0x8f412d408792ee 0x1de03b884881e3))) (q (q (w 0x290a079c46908f1 0x107450882a388a6 0x1c6c392888d0d3e 0x239c21083370b16) (w 0x10d62108833097e 0x6b221bc59d1445 0x10141ff81ad8036 0x14442d5847d0b3e)) (q (w 0x10e621a8849107a 0x2844305c3ed08f9 0x27c44b146598d3e 0x22ae266858a8e1f) (w 0x1c92473c43511a9 0x20cc265858b0cb2 0x10d421c883711ce 0x17be2f7871c8873)))) (q (q (q (w 0x212232cc5d51099 0x25cc42448e78b42 0x6c1c548e791ce 0x15841df83e512c7) (w 0x1586219883d0ac6 0x1374387c70f0fb9 0xb1442449c7895e 0x28024f1c83d0f6a)) (q (w 0x278c4734a018a22 0x1ed411682270372 0x158423d48e7907a 0xffc41e81ac8ac3) (w 0x278e2228848835b 0x1582509c3b30359 0x284c4e3843511ce 0x158621c880b13c6))) (q (q (w 0x162a473c43d0bdd 0x15843ee88e70982 0x1d541c545618872 0x2124426897108ca) (w 0x162426585d51066 0x284c23d88e70b16 0x22aa1c5c83d13c6 0x207c13d87dd0bde)) (q (w 0x10d42b088370716 0x258a13dc439087a 0x19439b438b907a 0x12bc271870e8873) (w 0x17be05980da8ac3 0xcd438e88bb082e 0xe0207ac06101ea 0x202a387c3fb0ac2))))))) (q (q (q (q (q (q (w 0x111421d45618ac2 0x15841b3837c8e6f 0x9ec42080f50e1e 0x36a2b0c80b086a) (w 0x15841a983330186 0x10d413d884101ea 0x1e4450e84748187 0x1074068843d08a6)) (q (w 0x1c6c45d888d1352 0xccc269858b0e3a 0x1ac03480650fba 0x20f419b80f50186) (w 0x210421a880b00ee 0xcd440640c384f6 0x21040598837098a 0x1dd207ac0c304f6))) (q (q (w 0x246440f8717054a 0x98c13e82a905aa 0x1d4c19982210492 0x1a403080650fba) (w 0x12440ab80db00d6 0x161c38e88bb0dca 0x21242628339066a 0x176413e881e854b)) (q (w 0x210421a82a50667 0x3d4061883704f6 0x284421e860a8187 0x1c9445d869f1352) (w 0x20cc26885850e3a 0x9ec42084350666 0x22ec35440c38186 0x21044b9883681eb)))) (q (q (q (w 0x20d213dc4d10996 0x19143ee806b0832 0x20f44b98409106e 0x9ee13d8833095e) (w 0x174c0b3862d0d41 0xe4400384c509a6 0x1c13d8840800f 0xaa414981c31092)) (q (w 0x96c2c9858b0b12 0x1c4c373871d11b2 0x1ad435c88bb0cbe 0xcd405984170d7a) (w 0xa963fa823d0672 0x105c35c86e704f5 0x113c08c427b866a 0x9ea199c0bb0eea))) (q (q (w 0x22ec38e858b14b2 0xcd419984170d6a 0xa943fa823d00ee 0x9ee40584350186) (w 0xcd4199ca4f082d 0x207c14086588833 0x1dd422782d108ee 0x9ec15484190176)) (q (w 0x1fd4405823d086a 0x113423e427b8186 0x9ec42444c5880a 0x20dc30e849e84f7) (w 0x1e426584af006e 0x10344198a110072 0x4640ee83ed0812 0x1dd408b84c508fa))))) (q (q (q (q (w 0x26a420b843d0176 0x1c7439288bb0d3e 0x1dc19a827b0b12 0x10d406182a50fea) (w 0xc403c40399016 0x1ec451384748063 0xc9a018c3370062 0x88c426827b85d2)) (q (w 0x1d423a87530502 0x7741548031076e 0x2ec3ba81170232 0x1a7c4d48417087a) (w 0x1c9434488bb111a 0x1624393871d0e36 0x1fd403b83350bb2 0x202c21a80c3054a))) (q (q (w 0x2122018c0391082 0xa9403b811905a2 0x207c40584350186 0x1622018ca690062) (w 0x1c7446c858b000e 0xabc15b865f0e26 0x106435e86b51176 0xce419a80bb082e)) (q (w 0xc43ba4007847a 0x202c01c8841000e 0x173a003c0c30fea 0xe2a018c3d907b6) (w 0x11f201cc46708c6 0xe423d407594da 0x1d440580d10f22 0x1d62318a448073)))) (q (q (q (w 0xdc434b891b01f1 0x20cc3a980c380ae 0x11141c583fb0802 0x12bc1f68335066e) (w 0xe440584770b22 0xa0600388451092 0x148407c88dd0a95 0x20cc3a984d50442)) (q (w 0x6b41fd84011082 0x16ac21d85050716 0x1de1f680771016 0x88407c805713f5) (w 0x2104419875309aa 0xe2c0d683fb0802 0x21340be8077088a 0xa042b685710afa))) (q (q (w 0x1c422880b1092 0x1d41c540778072 0xe4405807707b2 0x1c144884480eb) (w 0x1d603a87dd00ef 0x1dc3ee84d50185 0xfb44058335066e 0x101442084031066)) (q (w 0xe403a84070ea6 0x1e00388450846 0x4d201cc21f0a99 0xb5446f407585ba) (w 0x167416a897280ef 0x3e60ab849e8187 0x125a0d6c06101b5 0x76e2bc849b03b6)))))) (q (q (q (q (q (w 0x2772140c4090701 0x19ba152c48d087a 0x20ec322437184aa 0x106609c87de876f) (w 0x160419b8a271221 0x10f42d84435800e 0x9e41db88448877 0x9cc3fa82770fba)) (q (w 0x11944f743b7800e 0x112c222838b098b 0x14442c0859d0b56 0x17544208849109a) (w 0x211413a881f0bb2 0x3521c5c00704f2 0x1674426841d08ba 0x2c19b85110b56))) (q (q (w 0x1c6c4468265001a 0x1c7445d8413087a 0x9e4422838b0b1a 0xedc41b8007066a) (w 0xce419b89a08017 0x21142c6871b1236 0xc2a006c00704f2 0x2134454843505ae)) (q (w 0x18340058841001a 0x1ed442484430d9e 0x22341c88385107a 0x1dd4209843d0e36) (w 0x1c7445d84170176 0xedc41b838b0b1a 0x1fd419a8279108a 0x1f74260800704e6)))) (q (q (q (w 0x1c13c884504ee 0xdfc1dd83568017 0x2b449a400d86f2 0xce61368a0f05be) (w 0xe041f0804b06cd 0x62c1b9404b86f2 0xe521abc52d06ba 0x5ca1bfc3ad0852)) (q (w 0x125c0eb8381807e 0xb543b943858932 0x2dc05e85ec8717 0xede0af850e8723) (w 0xeee2ba85710599 0x10d61fd84030035 0x6e22b0c30b1441 0x16ac0ef85758542))) (q (q (w 0x5411845798b5e 0x1cb412d423190da 0x9040178a168b1b 0x104412d8261047a) (w 0x190c06985e88c17 0x8141f483bc8c1b 0x166e329859a840b 0x5340a4835d0955)) (q (w 0x51c1a384908c3b 0x1c8c2c5462d829a 0x10242ae46458bbe 0x196626587b88abb) (w 0x29a354c43b0825 0x87c48b470f881a 0x18723a9c4d30e5b 0x740a2477593e2))))) (q (q (q (q (w 0xf0421980150036 0x2a423d847d07ce 0x8743a3840d0e1e 0x245c3e3804f040e) (w 0x1f0432287531382 0x1f2c3d087ad0982 0x2a6141827f04fa 0x108c3e584bf0ee9)) (q (w 0x2a605484210f72 0x12a20a2c2dd147d 0x247431643c18c36 0x13643dc87bd0a5a) (w 0xf9e257814909ca 0x174c1a7868f0d41 0x16ac28887c709a2 0x1f3c0d280050f7a))) (q (q (w 0x5143d440058b26 0xc8c3d682750662 0x245c12c82070552 0x162c393863b0cbe) (w 0x52c44781470982 0x24ea0a2c0a90f4a 0x9dc3d687a9063e 0x2a43d28149050a)) (q (w 0x1c9c32f8259034b 0x1e940a3814b0b16 0x108446a431f8152 0x186e3dc87c709a3) (w 0x1ee403584210501 0x10ac1a180050996 0x105420b843d074e 0x12fc3dc4005895e)))) (q (q (q (w 0x2ec3b4844f09a2 0x1eb42ec87c7000a 0x5143d0831f050a 0x52c389888f0f9e) (w 0x1605487a5029a 0x113c20a80bb0ed1 0x51605487a5087a 0xc7e1e181e10309)) (q (w 0x1c9c32f88e504b1 0x1e940a3814b0b12 0x164c3e781450152 0x140a6814b0e26) (w 0x135c30d40058f96 0xa143d043c389a6 0x19621e1c1450786 0x25cc0a287bd09a2))) (q (q (w 0x17643e987c70b3a 0xf0c3d641458baa 0x9642c582a9028a 0x1432a871b0b12) (w 0x1e943e781470296 0x1ef2002c7cb0152 0x134c26687c712e6 0x5140d287a0828b)) (q (w 0x52c12c858b0552 0x162405487a5028e 0x197c389871d0b26 0x1af435a88bb0cd6) (w 0x5340a587cb000a 0x51614380058f9e 0x28fc48b831d04b1 0x1bd4335863b0cbe))))))))) (q (q (q (q (q (q (q (q (w 0x51c0a584c30c3a 0x251a0d2c0a90f4a 0x167433787d30cc6 0x5340a581490b26) (w 0x1eb20a6c0a90f4a 0x16ba0d2c145034a 0xaa43b483c3889e 0x23e412e82590176)) (q (w 0x15f43e989470cc6 0x6943dc84250b22 0x140a3814b0292 0x1e940a287ad029a) (w 0x1e1a0a3c7cf0152 0x257c16e87d3059a 0x18d44478a3f128e 0xf9c2c787c70e5a))) (q (q (w 0xa243d08147095e 0x1eb40a680050292 0x1f3c05487a5028a 0x2a413c87a88153) (w 0x11a423b4005800a 0x51603580da8153 0xca20a3c3d908f9 0x19ba0a4c5d505de)) (q (w 0x240420a414b8b2a 0x696154890a829b 0x21a01fc03f06a9 0x103423d40878896) (w 0xf9e259893887b3 0x10e211ac235133d 0x13d41bf44398842 0x132e25889a286ff)))) (q (q (q (w 0x26c22c7c4b31391 0x4ec4f4461b8a8a 0x18b627a89228c3b 0xeda322c58113f1) (w 0x11641eb43b78386 0x8be25b822e87af 0xf5a32cc3a313cd 0x57c47443d787de)) (q (w 0x1c3e240893e8d43 0xcea03bc44f00ed 0x1304516433b803a 0x16541b884168e5b) (w 0xdbc1d281c7135e 0x1a7c24684910996 0x1c9445d86e51236 0x12cc240871d0e36))) (q (q (w 0x16cc18f811a86e3 0x2b44e18934863f 0x97412c81e7051a 0x18ec32f893b0322) (w 0x140be823d0cd6 0x6440df82588e8f 0x8f431d865f0e8e 0x17940c8474782fa)) (q (w 0x5f425b89c503ea 0x2b42f445e5845e 0x974248802d1386 0x8f431b88f90dca) (w 0x57c2408265000e 0x9723a9c005096e 0x8f432f87470046 0x26e23a3c265000e))))) (q (q (q (q (w 0x124424783a90a7e 0x64c0c887470dd6 0x190c2f386f70ea6 0x1794240817d096e) (w 0x8bc27b815f047a 0x16642b545e5800a 0x15ac1d489ae8ad7 0x123c29f81c10bca)) (q (w 0x1c3a386eb0922 0x8bc27b89ff04ca 0x5f425b81930322 0x59412e456b8902) (w 0x1d4e0028a2e8e8f 0xaa420a890104c1 0x1da62d585ad087a 0x1dca3bac9810b49))) (q (q (w 0x11244774787889e 0x1adc29644498b3e 0x1b9c1ab84908f23 0x1ad435c891b0d3a) (w 0x11f21abc4810dc2 0x16044dd47a18816 0xa34147826c8f4b 0x79c4a684a88f53)) (q (w 0xd7425341eb83d6 0x1ab23d6c481094f 0xb4c2d946ad90c2 0x112c35642d38a2e) (w 0x15e44c747b1888a 0x1184499853103be 0x22a42d585150d5a 0x1efc43084c50f62)))) (q (q (q (w 0x11c25647b18b3a 0xe542f6835f0a42 0x1ed6002891b07ae 0x219c168844f063d) (w 0xc7e29d85d9104a 0x20143dcc2731035 0x38c096829e8f7b 0x4406440e38b32)) (q (w 0x1b6422f429f802e 0x213443b87c18c9e 0x14842e985488f8f 0x177430380be8f97) (w 0xf2c1ba4607800a 0x5a23e7c35b083a 0x7400f47d3837a 0x7e3ae801b002a))) (q (q (w 0x181a0a3c14708ed 0x16c23efc0cd01a6 0x113423c480b889e 0x7c42a6480d880a) (w 0x119423c481f83ca 0x704316483387f6 0x15d241dc5470a9a 0x45c08c820103ba)) (q (w 0x171208bc1350266 0x11542df41338e6a 0x116445241dd8b2a 0x52100c00508aa) (w 0x16aa203c4070802 0x1cd63d985758a36 0x1cba420c00512cd 0x14478472f800a)))))) (q (q (q (q (q (w 0x177600285dc9093 0x1782007c005001d 0x142f645e1800a 0x178e00285e28bdb) (w 0x190a2f4c0050bd1 0x1431f4643800a 0x179e00285e68c7f 0x22920d4c0050351)) (q (w 0x144fb48a5800a 0x239600289d291ab 0x182a19cc0050671 0x142c6460b800a) (w 0xe4600283908b1b 0x206a002c0050c19 0x1944369460d84ee 0x23a603e813091cf))) (q (q (w 0x1432478c35d0995 0x1204387848f0752 0x17742fb491782be 0x59c2f4862e923b) (w 0x24d622c85c49247 0x19bc20a842b0b35 0x120445b459b9176 0x24e62f68394916f)) (q (w 0xca419682df11a9 0x25362888562927f 0x7860f081df0235 0x96412d802b1245) (w 0x11641ad841c92bf 0x23362f088cc92c7 0x6ce0d581b305b1 0x29aa4b3c0ad0c0d)))) (q (q (q (w 0x176441749818566 0x26861a28938933f 0x25d226bc4d70b15 0x15624bac4fd0a06) (w 0x268e27e84ff0812 0x26a627e85030b59 0xe6424b803f0931 0x1c9a01fc50109fa)) (q (w 0x1e5a44dc8ab1136 0x5f449d49b181a2 0xcbe19789749377 0x20520a9c1530af5) (w 0x173c2c084691362 0x15ee27f85030b96 0x9824e0c17d0329 0x72c2f249c782be))) (q (q (w 0x8f44dd825905e2 0x18d448d888f11f2 0x57c31b86e5091e 0x123a4e4c4b70902) (w 0xd1c1ab49d394aa 0x21d415f89a893bb 0x27240c842bf836a 0x195e32b819693c7)) (q (w 0x279e27e85030b55 0xe0624c8381092d 0x27a628084fd035e 0x13f427f840d0ab1) (w 0x6d40d782370472 0x25d6154897493df 0xe8c21483cb1271 0x104c20e836f015a))))) (q (q (q (q (w 0x20f42798347082e 0x10fc22086a493e3 0x9ea4fbc5e30c0e 0x1afc38d427b8baa) (w 0x227c4ab826c8d7f 0x27e6393871b0cd6 0x21d44fdc80b0ef9 0xc9c15482b31423)) (q (w 0x1afc2c24a138a06 0x283c45246bf86ba 0x16541d281cb079a 0x15344f685670aca) (w 0x12e429088950f96 0x223c103883d09e6 0x20a4174889f1236 0x4f450843cd865e))) (q (q (w 0xf3443682330eba 0xba413d832b0552 0x20a410384fd0a06 0x1c343938689065e) (w 0x9dc40a43cd8e46 0xce21e6c3cd1423 0x58c0b280d304d6 0x13cc193825904b6)) (q (w 0x20a411e8207107a 0x2dc2f14a15865e 0x34c48a8413005a 0x18fc43a85b1087a) (w 0x285415482b10556 0x13f427985030966 0x22ec32f8689107a 0x20a411e8a0f0e3a)))) (q (q (q (w 0x2856393866b065e 0x96415486a910e9 0x126424b81570686 0x1ffc11e8a1510c2) (w 0x21e42c0881504fe 0x1c6c1e6865f1176 0x140c2c487270e3a 0x28421e6c50109fa)) (q (w 0x1aa6197882905d2 0xb7435485cb10f1 0x13f450984ff0a06 0x16243938689040e) (w 0xf361e6832f1052 0x1ffa354c41b07cd 0x123a1e6c3cd04fe 0x2182508c1c30396))) (q (q (w 0x1a7c1b78347007e 0xd742c588550e4a 0x156442a83ed097e 0xf342ec886d1346) (w 0xcbc41484fd09fe 0xf3645f8326807f 0x21c24d1c44f05b1 0x278a01fc03f0512)) (q (w 0x278e25b817d02be 0x19ac0be89bf1255 0x24ae38d891b0e4e 0xfe197803f13dd) (w 0x21824f7c3470e1d 0x5740cb4a1382be 0x233413980550ffe 0x16a50ac815107a))))))) (q (q (q (q (q (q (w 0x66401f491d923a 0x20541738796942f 0x172c2e7858108d2 0xb9e27f850305ba) (w 0x246c4dfc9bf04d9 0x1c9c38d8a1d8cd6 0xb9c40a817d0b16 0x135a510c32f1052)) (q (w 0x114c20e888d0e36 0x140c51085810b92 0x136c42a835d09fe 0x6bc50b87e70472) (w 0xfc257832f036a 0x17be2f7841489af 0x108403484d1087a 0x13bc2c5871d1176))) (q (q (w 0x6d40d782370472 0x13be2c1832f095e 0x140c19382a90b59 0x20a4173820709fa) (w 0x162c3938689065e 0x288643a803f095e 0x11c1b9805313e1 0x1d741ae852d068e)) (q (w 0x21b4274823310aa 0x246c34f8a210bb2 0x1c6c39288bb111a 0x20a4277858b0e3a) (w 0x218401f84af065e 0x14f43d6405389ae 0x9e418b4233929e 0x15f42e585c908d2)))) (q (q (q (w 0x13fc281805310e2 0x14e19781b7036a 0x81c4f182830ffd 0x135c13c881489af) (w 0x21843f3805310f2 0xcbc0d7823909b2 0x1b8226bc03f036a 0x22ec43a89e7087a)) (q (w 0x215425784a70dde 0x1384430848109d6 0x135c273886d0a42 0x135e0298879007e) (w 0x642270c1071229 0x2dc46644e79092 0x104c20a8049005a 0x11f4229843d083a))) (q (q (w 0x2dc50a44eb87b2 0x12b421e817f122a 0x107422985bd08f2 0x13ac210885506ba) (w 0x1c9c31d8207107a 0x246c446871d1176 0x175425785870e36 0x21e441482ef0aae)) (q (w 0x66411b87e700a6 0x6d40d7832f007e 0x25d419384d710e2 0x1c9c3448265040e) (w 0x12bc13987ff0b0e 0x135c43885d5007e 0x14c43c832f1052 0x13ac0cc823889d7))))) (q (q (q (q (w 0xcbc01f81b5035e 0x24ac20d89f88333 0x161c275c17d05d2 0x205450b87e709df) (w 0x175401f84af0332 0xcbc41484d710e2 0x172201fc05310f2 0x55c12c40538b02)) (q (w 0xcbe26183568333 0xc664a1831912fd 0x6dc0d782831345 0x140c27e85ab1352) (w 0x1df226bc875050e 0x55c130453d889e 0x24ae46e84a68aaf 0x16aa033c0670eb9))) (q (q (w 0x113c2d5446f88de 0x25924a7c4fd0a06 0x268e1ae8975925e 0x18e2465c8cb064d) (w 0x18e627f85030b02 0x12aa4f1c35d06e9 0x84c0cb49e79092 0xd3424849f182b6)) (q (w 0xd8c1f34a1582c2 0xb8c4f64a1782fe 0x28b61e4841c9443 0x13f428182d51015) (w 0x28be20584749017 0x28fe3be880b0ffd 0x1764520c21f064d 0x2936290854c948b)))) (q (q (q (w 0x28fe15882b5147d 0x96c21e82a90b65 0xd0c48c4a4f882a 0x13fc281805294ab) (w 0x140427e849c80a7 0x29661d1854e8a03 0x297617682e30c85 0xcac193810309c1)) (q (w 0x1f9a270c4d710e2 0x29a610f8a6784fe 0x202c3be868909c2 0x138615f882910ea) (w 0x135c43887270b15 0x9cc40a82e909c2 0x1f12270c2bf1052 0xaa43ae858b027a))) (q (q (w 0x21b42af89a9081a 0xfc27e84ff09c2 0x202c3be84d710e2 0x21d4139881505d2) (w 0x20a42ea82bf1052 0x138626b8871057e 0x1b943e2c9ef10c1 0x29ae42a87e70e3a)) (q (w 0x108453584f113d1 0x14ec13b87ff09ae 0x245416c843a93d3 0x140c0d780b30182) (w 0x135c43884fd036e 0x5740ac88488183 0x20f42798197032a 0x13c06080da8877)))))) (q (q (q (q (q (w 0x87c3ff80ab0876 0x271c43040c19052 0xf43be85010566 0xf605980c50076) (w 0xd40cb85011425 0xf406d804f0066 0x87c4f480c10cfe 0x197c31d88290ffe)) (q (w 0xd613b87e70e4e 0x21543ae805713c5 0x157c1f68409081a 0xf601f84fd09fe) (w 0x21541aa85010f89 0x1c7437283990842 0x28b447340c18fce 0x11ec07d84530886))) (q (q (w 0x20f427980c9122a 0x13842c3871b111a 0x2cc1f684d710e2 0x135c43888290baa) (w 0x1d741f98854818b 0x31406d805f00c2 0x1f2c0ee854d074a 0x440b980c10a42)) (q (w 0x6bc1718035002e 0x1c8c386871b113e 0x21d401e886d043e 0x17542c387250d3e) (w 0x13843ff84d710e2 0x4613b87e71052 0x5e15482b313f5 0x21b410f8011064e)))) (q (q (q (w 0x140c13b87e7007a 0x1a7c393868909fa 0x20a42ea85870e4a 0x135c43884e10ffe) (w 0x12941b8401190ea 0x258c1a384a70a5a 0x102443088550902 0x156c2af87e709ba)) (q (w 0x20f427e84ff007a 0x1c6c48d888d007e 0x17542c387250d3e 0x135c43884e10ffe) (w 0x18fc1f9881e806b 0xcac51f82ab027e 0x1c3434484f304f6 0x19ac4a382e90e46))) (q (q (w 0x8f44c0842110aa 0x17542c387270cbe 0x135c43884e10ffe 0x18fc2cb88948183) (w 0x188c06082110436 0x20f427985dd0bc6 0x161c174871b113e 0x30626b88710baa)) (q (w 0x30405e83491231 0x34c068842110aa 0x135c43885d5019a 0x36a060c4e10ffe) (w 0x9ec059822300ce 0x161c39386890f6e 0x5c26b88710baa 0x21d427e85030182))))) (q (q (q (q (w 0x13843ff803510da 0x20a400888150516 0x46a008c4d709c2 0x56452e401780f2) (w 0x87402b8327032e 0x19e1e88394806b 0x293a060c44f14c5 0x1c9c38e865f1176)) (q (w 0x135c43884fd0b16 0x1df405d80c5847a 0x9d440a80c98182 0x21d427087ff09fa) (w 0x140c23840118022 0x6be01f84fd09fe 0xaa42ec8a69064d 0xb9c0d789a910da))) (q (q (w 0x162c39386891052 0x26fa0d7c4d710e2 0x20a4173835d02fa 0x1c6c48d87270cd6) (w 0x205426b88710b16 0x21e40d7887486e3 0x21b409e884e835f 0x21c420584090eba)) (q (w 0xdc4533439989ae 0xc5c490839910aa 0xb9c3be857b04e6 0x20a40db81b51016) (w 0x4443c81af10ea 0x11bc02941af857e 0x1df2029c4fd0a06 0x205411e8981129e)))) (q (q (q (w 0x197c43a882900a6 0x4443c858b0e4e 0x135c43881af0ffe 0x15ec18489b080a7) (w 0x21e40298639102a 0x14f42d940538022 0x6d627e82a90566 0x21c401e8a4510d9)) (q (w 0x9dc3f3403d89ae 0x1a2434f81b5007a 0xb9c2c587270e4a 0x20a443a84d710e2) (w 0x2a43cb403d8ffe 0x2ec3be80d1089e 0xf440a8875018a 0x6bc3ff801110f2))) (q (q (w 0x13f4064403d80a6 0xf431c881510ea 0x4443c81af0ffe 0x21b42ae88548023) (w 0x13f427f84b9097e 0x12bc26b8871007e 0x159425440118022 0xfe2908965007b)) (q (w 0x12a2029c05706e9 0x27d2062c1ed03ea 0x18ec12c81910476 0x1b3c22140c98cbe) (w 0x11640dac64b035f 0xf2c2a641b7947a 0xad452e42bf87aa 0x1244b342e78e2e)))))))) (q (q (q (q (q (q (q (w 0x162c38d888d083a 0x142410043178016 0x16f42a685490cb2 0xb8e48982e305da) (w 0xc9a1b8c4690f49 0xe664c681038206 0x104a21dc38d0885 0x10a4209446f8ea6)) (q (w 0x11c634a8395069e 0x18ec0bf80450329 0xc9a26bc58b0e4e 0xa561228295051e) (w 0x13861a589d90825 0x13ec0d386470e25 0x2644492899289e7 0x16043d844fd8efe))) (q (q (w 0x13fe408886710d2 0x25fc1f383d10a39 0x1c144dc858f0312 0x28121f3c9c50dfe) (w 0x62c4bf4501889e 0x13f2281c4f7137a 0xdc43cc453d8bb2 0x17644c88993102e)) (q (w 0x15762348a5e8ab7 0x104a2bdc4f909e5 0x13dc49c45878696 0xe2a31cc22f019a) (w 0xdc4418438b8596 0x224a323c8090f1e 0x173c076840b086a 0x11a4475813508f2)))) (q (q (q (w 0x236c3b8467f8022 0x5a40ce82448ebb 0x1e5e26d894c8efb 0x1ede434807710fd) (w 0x1dc440b80c31039 0x174c4b240c39022 0x1f9e1ae87528f8b 0x17023ffc5d509d5)) (q (w 0xb54454480b85d2 0x207e3ff858a902b 0x5f44e087d30325 0x1e12414c5e90c5e) (w 0x65241ec8850f6e 0x1d4a42ac1930fa6 0x2692430c02706d6 0x21c63f4886d8ba6))) (q (q (w 0x254a43ac2b1122d 0x140c1ca48799092 0x1c6c48d871d0dca 0xb9c4c64503866e) (w 0x275c2ea88d505cf 0x20141b888069127 0x98244ac7f10f16 0x12942e248e78566)) (q (w 0x251e2e98546924b 0x110a4a6c01d0e05 0xd84452494f8726 0x269624084e092c7) (w 0x26a600a801b1299 0x26c6158816304c1 0x22cc2e2842b00cd 0x19e2f485d514ba))))) (q (q (q (q (w 0x15b40ea81f904e1 0x75600885af0662 0x256446680af13bd 0x1b2a0fcc5d51192) (w 0x46c03081d9141a 0x31c1c58a6101b6 0x208c3b9882f1182 0x227c00581f883b3)) (q (w 0x7e6446841d0092 0x10fc0fc81d90fe5 0x10f42c5871b0856 0x7e61a3834d0906) (w 0x16c19389f114b9 0x2354449813d020e 0x2c1ca86530bf6 0x20222fdc5d513ae))) (q (q (w 0x256606686cb84e6 0x22344e3c3610839 0x278e268882a93b3 0x27641ca49e98ba6) (w 0x12400589590bda 0x27661a6888d083a 0x2c32585fb035d 0x1a244ec81af86c2)) (q (w 0xe9c44f87270c76 0x1c6c446841d0092 0x17ee1a3834d0b16 0x7e42fd81af0fe5) (w 0x227c393863b0d12 0x10740248415074e 0xd1c1a6871b111a 0x162c38e88bb082e)))) (q (q (q (w 0x216c0638500835f 0x13440ab80c78eee 0x9140ce850d0b1e 0x1c4c05785e90dfa) (w 0x2c2ec84fd0902 0x107402483a7087a 0x87c1f341f9911a 0x2bc2f485ed052a)) (q (w 0x2c48d84810e26 0x223420e81f90092 0x134406341f9874e 0xaec291832709fa) (w 0x6440ab815b0c86 0x1c4c133824311aa 0x19d4240822f02fa 0x7640fc80cd0bd2))) (q (q (w 0x12421e891b0016 0x31e241888d083a 0x10d40ecc0151299 0x10840a3847d12e2) (w 0x10fc06388d3100a 0x1a2438d84270856 0x10f42c587270c76 0x441a3834d0906)) (q (w 0x17b41b08394818f 0x1e4c1b8885c83f3 0x13442ad4295901e 0x163c0c4897e8577) (w 0x13f610f89b30a3a 0x13f419382bb0529 0x166c0d082ad0532 0x1ef424086470e26)))))) (q (q (q (q (q (w 0x33405780cb0886 0x193c2f686cf0e02 0x1a2400583950c96 0x10f438d891b0e4e) (w 0xd340248415074e 0x1c7445d8417068e 0x9cc40e42bb8b16 0x20c4054878e89fb)) (q (w 0xd8415d459b9182 0x22ec20a8417018e 0x223420e81af0e3a 0xe2063c58b0e36) (w 0xaee40081af8bb2 0x56c29582430c85 0x12042c7822f0e26 0x174c52645fb9236))) (q (q (w 0x19d62c587230e1a 0x201c3aa846103b1 0x102c3a682210cea 0x200423e814707da) (w 0x1084268847712e2 0x120c13e88d3100a 0xc2433f41d98022 0x10f40ec80c68ceb)) (q (w 0x1c7445d8417082a 0x18e427940c78b16 0x13e438980af001e 0x31c27d838f0726) (w 0xe9c48d800b069a 0x1c7445d8415082e 0x1c6c446841d0092 0x128438940c78b16)))) (q (q (q (w 0xe3e44f842b03ba 0x2bc1c78361126d 0x1241d3800b0ea6 0xd742ea888d083a) (w 0x642279c88d083a 0x25643a9467f894a 0x1241d387f306ba 0x223420e800b09e6)) (q (w 0x2022279c58b0e36 0x1c063f9827302fa 0x18fc320838f12c5 0x275c2ea821309d6) (w 0x65c0c981e50e02 0x13cc0018027005e 0x227c393863b0016 0x1c6c446841d074e))) (q (q (w 0x9cc3b8438f8b16 0x10fc27e88a905aa 0xe9c21e8361126e 0x33406587bd112a) (w 0xe9c00580490ea6 0x34436544f386ba 0x206a320c7f30b36 0x20023aac2730186)) (q (w 0x201440387fb086e 0x1d5621f8754929b 0x4e442082e10261 0x180c22180d500fa) (w 0xe5445286cf0c22 0x180e005864b0d4a 0x180a308c4a30325 0x794024875506c2))))) (q (q (q (q (w 0x87c109821d0326 0x87c4a6817d032e 0xbc0cb81930c82 0x13cc0018349004e) (w 0x10f439386210c76 0x1c6c446841d074e 0x64a1c7c38f0b16 0xd740be8753005e)) (q (w 0xd6c49c44f390c2 0x108449346038692 0x10541c784168c83 0x31c2c5871d1176) (w 0xfde11083f6871f 0x174c10b850f0a8d 0x12406684f28eab 0x9d43f84959874e))) (q (q (w 0xd3a4d9c27d12c7 0x27c634889d986ba 0x201c3c584210151 0x26ca4fdc27d0ff2) (w 0x1c9c31d800b12b2 0x162c38d888d083a 0x1e2c33a87f892b3 0x19d613e88070ede)) (q (w 0x105420b8959071d 0x31c2c5871d1176 0x25662ea89d4871f 0x28162ec821f1225) (w 0x2836435843710e5 0x256443b8a13940a 0x10f4391870d113e 0x1c6c38e88bb082a)))) (q (q (q (w 0x9f44134a2d8b16 0x1ff442f8a2d147f 0x19a063c0c7071e 0x5ec45240678bda) (w 0xa4c389438f86c2 0x10dc4778778914b 0x9f436548ef8b3a 0x274428289e4945b)) (q (w 0x110449c49e58b66 0x1402522c0b9087e 0x1dcc010807702ea 0x208c1ad8a45062e) (w 0x20bc41582d313d2 0x2c2ea85d3104e 0x124056843d0166 0x162c38d888d083a))) (q (q (w 0x10f405989e482eb 0x1c7437280c70822 0x281c31f42d38b16 0x24d42df82f10aca) (w 0x29140f185e307a2 0xb4c1c582c50172 0x31c05684110016 0x1074024871d0dca)) (q (w 0x1c6c44f89d5111a 0xb4e00887af0b16 0x8c01587010325 0x1c062c587270c76) (w 0xf241e887550a99 0x17b42208a450dfe 0x2b4005870112ce 0x107402487230e1a))))))) (q (q (q (q (q (w 0x1c6c44f89d5111a 0xd6c52247018b16 0x134403b88230ee6 0xb4c41287011056) (w 0x31c056843d0016 0x227c4ea841d0092 0xb4e2c5871b111a 0x20ba380c02313c1)) (q (w 0x5d4139880905a6 0x52446642d3818e 0xb543b880b9020a 0x526056800b0552) (w 0x10f4059827313ca 0x1b9439386890822 0x223420e80490e3a 0xb4c2c5871b018e))) (q (q (w 0x12440ad80668eab 0x23242b284e1142a 0x2b4208800b0eaa 0x12438e86e51176) (w 0x5d44ea888d083a 0x162c38d889f018e 0x259440b475585a6 0x24d62d788df0b26)) (q (w 0x2756011802b032d 0x9cc0a489351021 0x227c3938689087a 0x1c6c446841d0092) (w 0xb4c06381750b16 0xb4c27787b90eaa 0x29120a4c0c702ea 0xbbc492417586c2)))) (q (q (q (w 0x64c46a85eb01aa 0x2b4011802b13aa 0x29141c542d38092 0x10f42cd88a906b6) (w 0x3444178831104e 0x124056800b0d96 0x162c38d888d083a 0x13be2ce875c8717)) (q (w 0x1d563dc84fd04e6 0x2e4007857b02e9 0x124056800b0eaa 0x162c38d888d083a) (w 0x1edc16a89e48eab 0x15743bf475d8f0a 0x1d7440a87670e8a 0x1d8c2ae887c8e8b))) (q (q (w 0x15743ab475d8f3a 0x13e438947578f26 0x13443ab47b789f6 0x1d763ae88848eaf) (w 0x275410e821f0e8a 0x104421e80b3062e 0x1c7437287270c76 0x1ee62c5875501a2)) (q (w 0xd6c4c884d110b9 0x10f443b8a45127e 0x2e42f4810b020a 0x29144f5885e902b) (w 0x10f421b875706b6 0xc544be47578822 0x1d7c4bd82c508d2 0x87410f87570f92))))) (q (q (q (q (w 0x10f44548049015a 0x1edc0ba47578022 0x42c082832504ce 0x2052492c049015a) (w 0x99438e86e50eae 0x249402480ad01a2 0x1c9c344888d083a 0x1d74005858b0e36)) (q (w 0x1ee4492821d043e 0x5241c5875501a2 0x1a2421e80c70016 0x1c6c446841d0e4e) (w 0x93c13e81498b16 0xf241e885468eaf 0x205609c88928ebb 0x93c2bd88cd0d96))) (q (q (w 0x12400785e9113e 0x224e005888d083a 0x230426889271311 0x24d624186e11292) (w 0x13c1b588c10bdd 0x107438e88bb0826 0x64a1b5c71b111a 0x18ec49a87d302fa)) (q (w 0x1c7445d84130e4e 0x107402485e90c5e 0x162c38d888d06d6 0x259c449836b1382) (w 0xb4005841d0092 0x1d5c38e88bb0826 0x2cc05687270c76 0x1c6c446824f018e)))) (q (q (q (w 0x23541cc49358b16 0x25644eb85d505d2 0xe542ca85fa92fb 0x21540c9834b0916) (w 0x17a431785ed0826 0x26261a283948bf7 0x266c1e3817d0bf5 0x24d4225844506d6)) (q (w 0x18ec449897d104e 0xb44b380ad0bd2 0x1d5c38e88bb0826 0x223420e80490016) (w 0x1c9c344871b113e 0x17ee12780c70b16 0x15ec4668815105d 0x12400785e9113e))) (q (q (w 0x162c38d888d083a 0x25f441748938016 0x1c9c34485fb1126 0xb42f48967113e) (w 0x1d5c38e88bb0826 0x2c12780c7015a 0x1c6c446841d0092 0x82c31f45fb8b16)) (w 0x9b407b80748417 0x98c11d82470492 0x3ac19102ae 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,262463237744594295481530728452),(3,1491011),(5,67),(6,71637415128356456089854150),(7,1805979735667294212),(8,235),(10,1053962173398220933),(11,544755279439118144215819878532),(13,1053962173398220935),(14,1053962173398220947),(15,981897982155816976),(24,140201759989950),(26,36906484864752656242797881522467237937995651031057),(28,911162558709727164256689332265),(30,1612356293946572838),(31,945894393597824541485775437862),(37,8818588621107931717828),(41,99135754491495030974652433),(51,285857938254313010250855316796008561849728771368730628),(55,386605299826214757733571640212996665507844),(58,231996580133131007382659262664608509044050620888457254),(59,1139543212245295261),(64,4219216619733235869011128433573952),(67,139102718107836),(68,188031254069318),(82,936845489248256133),(84,140202498261151),(96,139104060186781),(97,626452672681483754541674840092),(98,1612345847780466735),(99,50779349004306304832184340),(100,71949455215093597053727734357408686116),(112,302085178237061578533451833364),(113,126940568637205895073488911),(119,76773873955536453938405523),(120,1387141674270367764),(121,140202498195615),(122,22885113960),(124,1062977070777794597),(129,792320313167227023218662678549),(135,1612420065218281542),(137,4501446939737518915604),(138,779213455781740692),(139,579423041885843643565534822548),(153,2596462900193605457090606491222064),(162,118760746066068),(163,14765719759),(164,3894670828974691033363693313622057),(165,1878070870179274802),(166,20737392660),(168,95668787273862),(169,619044376919470616649068347538),(179,10773348923201055662084),(180,10773348927599370608644),(185,810742502202318980),(186,262471398473541570393417072646),(193,10846928735012546469894),(194,1080994217999302828),(204,1387199398966370354),(210,139095536541757),(212,1806001728584532012),(214,118760745894023),(215,911160443089542838655633596457),(217,864795044384989340),(218,32039965719552235623956508),(219,6896333734051585950770118976045076),(230,130870204740245898366582796),(234,626464157919780223451028406434),(236,544751952420944222542220394537),(237,70126147096801536703266948),(238,1720445434923434075),(240,1067474069576982676),(245,108210298305239612163219494),(251,130870278536229392593764366),(252,262470491963666838497532100612),(255,1085498367919587409),(256,314468810017930061361778638892),(257,9408965514404019552462),(258,16108085391),(261,119687567112827634096349201),(276,8633945523490613641361),(277,8892384591956164354210),(279,1612349146516611113),(280,1080983771162443888),(281,886464204214995786619224137798),(282,9408924951217557463185),(290,14905230450026009223186),(294,139654017433774),(317,96718751587136349269319728),(320,8892375597402300121224),(330,9334953290496572047390),(335,98966516703367),(337,14764728401),(338,881489781753121847771413585988),(339,9335137996365948010660),(349,61149356030105994762009228171599577129),(351,111225898279992692591681584),(352,8633945525139679756445),(353,9335106449725394895010),(354,9335106447525834768546),(356,115759370103550851404333104),(358,1148555360443285663),(359,1148557008569901229),(361,285873375443438511820672527792215420089473481801113605),(369,4650206290807966624812617752350180830123384880),(371,67128610250040862891164607874255290397),(377,115457138711704185023717407),(380,520004296064489325491672697546132056031262),(384,8633945526239057166495),(385,869299739899117598),(387,1612349146718314566),(389,9408893424920318804130),(395,36573843389476818275966980),(396,33249297417062336535273510),(399,68914564662276679229382756),(407,454914144798801961),(409,306277763567206420),(412,421967748591707827500592728362994609733636),(413,8634058124478226407589),(414,896305396087570564),(415,14631461010),(416,124804368744580),(423,11953940561512800755716),(426,112163609419908),(427,3837377681476385538089),(435,13826056326),(437,13909709774388678098953),(440,140204712583327),(447,15053034108739421585474),(448,71335183677961894102401192),(450,71335183677961894706446504),(453,3894670816280969927410086979305493),(455,2150158270166358740993775751208999),(456,1842008535035191302),(458,15053020595190753755202),(460,792320315233275877970602598421),(461,15975452360722967052326),(462,119860593524899),(472,113812205461646),(475,110016271317446433922424869),(477,140201894068383),(478,131957436039342),(480,316951037510582239310199111718),(481,139104999669917),(486,11400664334043095466032),(491,1860056472676327497),(492,132506051084433),(494,999917878425141407),(497,8633995070234212688029),(499,67797889199666280854604207399996104745),(507,831929861542903520504553283625),(515,1053962173599064197),(519,139654017376430),(524,4686017966014822866973),(536,15385134048311526514714),(538,1053962173599522951),(539,1148557009375502556),(540,132506520723589),(541,1567303802917847068),(548,139102919237789),(567,6896266881057523100728178394578948),(568,67797524066769466065261982709740748804),(595,1612349146718289993),(610,1148557009711145167),(611,631424987086829389200185958559),(613,1612358493171130438),(616,16175038665),(619,544992732738035719),(624,13135613061535890161741),(627,402911936814869315272106374953688254005252),(629,113945981437176001004494889),(631,9408978988365301334044),(633,402911604426765493359100950997161499312134),(638,139650124464182),(639,1085492862978392118),(640,1139510222534189204),(641,67798274510973343066913610578572681225),(645,1639371844329701452),(646,1639371844329504812),(647,1639370194458083372),(654,13503584177088541343790),(662,196819359965222),(667,1053961074020769989),(668,1544795152307732550),(670,8855252377839759532060),(683,1387199398966370324),(685,8855018186257331568670),(686,1148550410895876241),(688,77078356124919273377595554),(693,886454532365473789395949920292),(698,1139548160047939757),(700,76473782516625421978943650),(701,15238812103562534223890),(707,186923755470925),(710,51177427936563469212387987540404125700),(711,66527702065188),(717,8117432152834722758686),(722,631423777607526361175199858847),(739,945894393560854487196217425982),(743,140203706269886),(744,138553767559237),(750,1751936540138848260),(751,3481897),(752,1769950938648330244),(753,1787965337157812228),(754,108202587359051218980012073),(755,1751958533056086060),(756,1823994134176776196),(757,3318039),(758,1842008532686258180),(759,186931473350748),(760,8633927509091902857378),(761,97021019899522999416127536),(762,999903583431549085),(765,475423685177601619977938124841),(768,3318031),(769,2150158270166432550494117516427270),(770,3547409),(771,19949194611137382822494212),(772,3252501),(773,762599174271048242202402865158),(774,16912818230),(776,89464348020145289039216648),(778,4295393320),(781,4021795576570601553969),(782,11806492703663698731025),(783,3547421),(784,3547423),(787,3318049),(788,3350817),(790,32946918338680239438708780),(792,3350821),(793,3252519),(796,59485001557597738060211486389254012932),(797,3547433),(798,126034501461787381667758092),(799,1783483730447679532),(800,13490094225),(801,1819512527466643500),(802,631425893486019173392735183010),(803,9334917261699016212510),(804,124826092160020613624643610),(805,14352044320389790793794),(807,14499618272979467206722),(808,14794766178158820032578),(809,14942340130748496445506),(811,11400556238304780255240),(812,27985059917),(815,3547445),(816,2548009),(818,3137847),(821,3547447),(822,15237560095721850101786),(823,229256362475570),(826,66498041089510195452952604),(827,3350845),(828,3187007),(831,89464606297080319579594788),(836,3547457),(837,3252549),(839,3285317),(840,3318085),(841,3318097),(845,3023177),(846,3481929),(847,3514697),(848,38690090794627773793378324),(849,1837537925454839866),(850,14610298737421724516418),(851,3318109),(852,1612355193830891558),(853,756685010740740136),(854,1026940575633997924),(856,900800198816596040),(859,2941269),(861,3514709),(863,576527279736995913),(865,3449175),(867,3514711),(869,105565263495222),(870,138548264091780),(874,1144034165945630846),(877,13134550210372281212969),(878,819735405523927094),(880,186923755470921),(882,3416421),(883,3481957),(886,139654889455711),(888,3481959),(889,12544812889798481444884),(893,3285357),(896,10920940888539839766533),(897,810728206269186100),(901,38690090848700107722194961),(902,3481969),(903,13134550210372348321833),(905,227057339220018),(906,881506399244266231986032812052),(907,38690090808144070703448096),(908,107598382910851808959569961),(911,3837251568591855321096),(912,124524082295756912652320816),(916,126034354072493372836585513),(917,1134992872366907445),(918,109962438058089),(919,51177427936563469212387987541813526534),(920,105565330604063),(921,1117012568181407864),(922,9335178533160036696237),(923,9335178523264364986522),(930,3969877047651216275610167169165064354425700368),(931,11363649242107861958661),(932,5132046386041928847735396098187420),(937,247610980104290664207699984388),(938,3671428135724695652063087071494165),(942,111225898279994892218916935),(948,9335178530949804883988),(954,5172640920948884651433240422531231),(958,8194816467083355486296141260275716),(963,1139532214645030940),(968,187473511129126),(971,9335137994715271078064),(976,120960776216721),(978,1148557008100057247),(980,1396149423549374502),(982,1612349146718314569),(984,9408979023553701380196),(985,9335178533160573698252),(986,562167573939998187117336524166015591006212),(987,27716837426),(988,246385371446122141955693079240657439260693),(990,16911876148),(992,311992929939422357805041467422),(994,14093884496545103880286),(995,76771438552926975259410462),(997,111225861422538290866487344),(999,12619050184275017670664),(1001,10773348927599706152964),(1007,2435217944298347732996),(1011,247610980067397176060280881156),(1019,316949223900316223354356105245),(1023,113945944516666255821168681),(1029,115457138711704186097508407),(1030,132506050994333),(1034,549959778157200919883385294193798886449181),(1039,4686017987456105111593),(1040,544992734080311325),(1044,402911604426740729721984663024306829180932),(1049,140202498187465),(1050,8892303531561723437192),(1052,109963242954804),(1053,500916914047738640329096488782097111679042),(1054,9371761210253755842588),(1055,631425893670432554441829171358),(1056,2150128559605231334346751075393563),(1057,1080962875139153972),(1059,1144039663100477509),(1060,262463237744544753136515039236),(1061,1144014365272825887),(1063,36574175475913290428973073),(1066,6004316231099598000573751083728900),(1072,247610980067397176060280905734),(1078,111225861422538290866487376),(1080,7464520996142242140348623136358440),(1082,7383678542890939551948776709464105),(1084,3300664114626700120080608254662740416550551556),(1091,316949223900316227203116556317),(1092,1080963974248079414),(1093,107901352276055761768742960),(1094,3383639),(1095,3383607),(1096,28318010464902690997973752619012672195767316824068),(1098,810717205783543838),(1099,140203706269907),(1100,66498963570875804693971084),(1101,36573843420999817516859428),(1102,140204713017564),(1103,3383679),(1104,8053588008),(1105,1067452075250319412),(1106,1860040526267899954),(1107,14563606600),(1108,140204712886460),(1109,206716307021865),(1110,1085489570752692425),(1111,990891432280416320),(1112,8053489704),(1113,115457101795697489711996990),(1114,1148557007965823149),(1115,468429891482976276),(1116,2548021),(1117,3416405),(1118,4295409704),(1119,2629941),(1120,119309897105472),(1121,139652540383304),(1122,119307615404062),(1123,140204713017532),(1124,115457138711704185023766583),(1125,14130782456952109105200),(1126,2435213428603421245444),(1127,85766202261532),(1128,1396146124410445839),(1129,1026930678283411508),(1130,14905446628855839596585),(1131,119307481186332),(1132,1387138925356941332),(1133,139104999612573),(1134,3023207),(1135,1139543212245614780),(1136,77077913407565104177053858),(1137,1144052852475240513),(1138,33853944681723146380099628),(1139,11363487112520337170452),(1140,389327891109150983242244042177918917541894),(1141,140200685854862),(1142,68916889132195395157598356),(1143,77078356138422375543504924),(1144,1612358493171130441),(1145,92369580384296),(1146,3624304680),(1147,85765531172892),(1148,3416373),(1149,7181090856),(1150,11342381110),(1151,1139543210634739869),(1152,2793781),(1153,1535756613347213332),(1154,306275014788022292),(1155,12581165904211053658180),(1156,3837377684774584614932),(1157,139100838273117),(1158,3449209),(1159,27984953364),(1160,1148557009710989502),(1161,13577380161132121882672),(1162,576527279736979476),(1163,901327947130241644524191711273),(1164,70376864907284),(1165,3383655),(1166,21763099804354644795244548),(1167,9150665995397530320961),(1168,140202229760159),(1169,247607956756593339174915981316),(1170,68627885883747758648836575351703576597),(1171,118760745894033),(1172,16710549556),(1173,1661888742619365449),(1174,10921215642752396894246),(1175,25703465030),(1176,3449161),(1177,1148557009711120606),(1179,2150183033198643116711202311913476),(1180,262470492037476332790507159556),(1181,1396149973036736550),(1182,9335106447525364908189),(1183,8194885800189954724829349793832992),(1184,12544848947193273139292),(1185,89464348029142593159110694),(1186,89464680070535919931039782),(1187,911162256773433679878044844112),(1188,1026930679088717888),(1189,1026930678417629238),(1190,8117378109641878962228),(1191,1567311500438765596),(1192,9408830389920510238877),(1193,89464680070542517336350758),(1194,9334921799939567894556),(1195,14093889002891697963059),(1196,14093884495994408386625),(1197,1148557009711120574),(1198,15200626079025269907526),(1199,51177306242105847302383458256748167174),(1200,136905708339401),(1201,106114952118324),(1202,14093889002893577429086),(1203,2435204420304856203268),(1204,132506051084495),(1205,186923755315220),(1206,12544812900801583775764),(1207,1337629569448460326),(1208,139102718107849),(1209,1139548160853319868),(1210,4722938507100114632774),(1211,130306893611213),(1212,99135754491495030840434705),(1213,131953610440816),(1215,1612349146718314534),(1216,1387144422915194909),(1217,1135039057156775977),(1218,14765719647),(1219,22952001609),(1220,123314344715802654561312834),(1221,14496292957),(1222,4722911454162846089248),(1223,77078097884006443725979810),(1224,1144046255405473857),(1225,1135039056150732865),(1226,16912924703),(1227,16912924830),(1228,9335115476717939490980),(1229,981897982156210240),(1230,115463853331053361089617967),(1231,1135012667871666289),(1232,2150158270770895451292580360273924),(1233,4722938507100114632777),(1234,1603468391300767821),(1235,14093889002893576904751),(1236,8634058124478226268212),(1237,14093889002891697856559),(1238,1747458235386396716),(1239,33853944744784538091667500),(1240,11363649248705133256724),(1241,12952453172),(1242,107598382910851807147368453),(1243,1396185707433091110),(1244,1639371844329504817),(1245,1396149973036736553),(1246,1603340298196131876),(1247,108210298305247859372908582),(1248,10920940896237092413448),(1249,196819561496583),(1250,1612345847981678639),(1251,22952001615),(1252,10957937992465178337321),(1253,1612345847780728911),(1254,1396220891536703526),(1255,13134550210374026240036),(1256,9335043396581295685780),(1257,267426484283635801780595769380),(1258,10920940892388331790341),(1259,14093884495993535733819),(1260,11953940561512733646852),(1261,703169589535524665697258078220),(1262,468429892758347817),(1263,227057339244594),(1265,990902431825920064),(1267,487301963811341286000979146616945768546308),(1268,66498336534684291327533120),(1269,1603340298196131908),(1270,14093889002892771704891),(1271,13134550210372683866153),(1272,14942313101453681008644),(1273,1148557009375109293),(1274,1107989974220161063),(1275,2150165698410872832571265144373252),(1276,113945981437170503245029414),(1277,8117436656434350030878),(1278,9335183041156771053688),(1279,1612344197237891113),(1280,1139543212245352635),(1281,579421832443704358700487573558),(1282,111225640025577310529265705),(1284,3726557585103036686344),(1285,140204444549336),(1286,1148543813825724523),(1287,1396151622304153647),(1288,13134550210374361653293),(1289,7464558152782970545277125245018153),(1290,13134550210374361489413),(1291,1612355193830449159),(1292,118761148981407),(1293,986375739904491654),(1294,130881457452301340566282278),(1295,210564664803378),(1296,14093889002892771729467),(1297,1139548160853319900),(1298,38690090848700107722334225),(1299,22953058374),(1300,14899937373),(1301,14093889002892973293630),(1302,12147228726),(1303,999920078052466833),(1304,229254953140297),(1305,131957436178606),(1306,1085497268139270320),(1307,3984965149814424109076),(1308,1603343596999450660),(1309,132506051084489),(1310,186923352809492),(1311,12147580992),(1312,96718788444595699803717673),(1313,14899970129),(1314,262471398731795987425350795270),(1315,14698610843),(1316,122060556402769),(1317,16711925980),(1320,1148550411030347951),(1321,1148539963522277535),(1322,108310486261780),(1323,27649843304),(1324,911162558709718157058307104816),(1325,999920078052516041),(1326,14905541226988472623148),(1327,132506051117201),(1328,990910677895061637),(1330,8892384605701603426437),(1335,1148557009911931039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x216a07bc27d0bf5 0x22344c3424786ba 0x17ee2c5871b0493 0x1d5e0ac82b104c1) (w 0x9840cb831d12ad 0x224e013802f04ba 0xac40c881f10c7d 0xbbc19385c504ae)) (q (w 0x178c2f488cd11aa 0x24d600580bd016e 0x1d5c1d3889300cd 0x2052033c5d5082e) (w 0xb4c4b388cd0bd2 0x275c05680490016 0x1fcc2ea84eb0baa 0x18ec07b80c70ffa))) (q (q (w 0x223420e889f0e4e 0x982169c58b0e36 0xbca275c159037e 0x26ac31f42f38b2e) (w 0x16541ca481589d6 0x224e2e285c307a2 0x65c2b48a1110c1 0x18fc0ac825d04c2)) (q (w 0xbcc40a889305ee 0x21861ae8822902b 0x245c02781c1032d 0xd3c1bd815f0e2a) (w 0x21841b484210812 0x19c40a85d31056 0x1b94393865f0c76 0xe9c1a18359113e)))) (q (q (q (w 0x1c7445d8415082e 0x17b437f86950bc6 0x1c6c446841d0092 0x256441349178b16) (w 0x2c48b88cc92b3 0x2564446841d0092 0x245e2c5871b113e 0xd8429081dd126d)) (q (w 0x20ac4bec5d306ba 0x6d24d5c82511be 0x22cc2e2859507a2 0x27c452e48b38baa) (w 0x26ac459c9811166 0x96c0af81590552 0x2c48b824104ba 0x223420e87270cbe))) (q (q (w 0x10f438d889f12b2 0x22ec20a8417074e 0x13ca48bc58b0e3a 0x18ec06688d902be) (w 0x107402487270cbe 0x105c1d3871b111a 0x162c38e88bb082a 0x245e005891709e7)) (q (w 0xaa446f87c51055 0x97413088250ace 0xc0ae834d00ce 0x105420b843d122e) (w 0x1c9c32f863b0016 0x1074024871d1176 0x1c6c44f8959111a 0x27a443049178b16))))) (q (q (q (q (w 0x149c4154861889e 0xbdc49e85c511be 0x564412863f03c6 0x4422787af02be) (w 0x1ca40e582b89357 0x255a4f0c6e50926 0xae431f825905ee 0x14442af49e58ce6)) (q (w 0x85c3a8882b081a 0x147c33f8207042a 0xaa446f882a8cff 0xeb41d18259128e) (w 0x7742df84430ace 0x278441289e50cfe 0x104443082f31356 0x1c9c32f863b0e3a))) (q (q (w 0x223420e87230e1a 0x162c38d889f12b2 0x2ec3b9844f0ce6 0x85c4f188228b7f) (w 0x26ac4f2819706ba 0x16fc1b5886105e6 0x197c31d8773089e 0x2564446841d0e4e)) (q (w 0x2ec2c5871b113e 0x275c2ea89348b7f 0x18ec34488cd0b7e 0x178c44f89590e4e) (w 0x12405b83910dae 0x162c38d888d083a 0x16fe0058917017a 0x3dc2c182650515)))) (q (q (q (w 0xb4e16985bf0cff 0x9b22dfc4211071 0x2186178824302fa 0x25c450c84451351) (w 0x120c46981d90842 0x444b180d10f16 0x102426d837883b3 0x13c41443798842)) (q (w 0x17ec3fc84210bde 0x2c208802d03b2 0x1c7445d87270c76 0x1c6c446841d0092) (w 0x31c4b180ad0b16 0x259a48bc0f705a6 0x1074024800b02ea 0x1ff42c5871b111a))) (q (q (w 0x643814947815a 0x78408c830101d2 0x81c06082d10662 0x8405c89d50ede) (w 0x245c209843d128e 0x2cc4b180d10f16 0x1c9c31d80f7018e 0xb4c2c5871d1176)) (q (w 0x72c28640198022 0x57c38a8261122f 0x20542e987e7128f 0x1b94393865f0c76) (w 0x105420b83a7113e 0x1bfc2f1871d1176 0x223420e80490bda 0x204a40ac58b0e36)))))) (q (q (q (q (q (w 0x2054466496384ea 0x223420e80490016 0x204240ac58b0e36 0x9d440b49ab84ea) (w 0x27864d588df13af 0x96c0af82a912fa 0x2c40a824104ba 0x223420e87270cbe)) (q (w 0x105420b83a7087a 0x227c4b1871d1176 0x27824bec58b0e36 0x9842b382a90f8a) (w 0x25f40ae834d04ba 0x1c6c44f87270cbe 0x22ec20a843d082e 0x2c279858b0e3a))) (q (q (w 0x9d4210894a8f8b 0x174c0ee497d81b6 0x163c25283951372 0x13c0cb819306c2) (w 0x1c9c31d834b12fa 0x1bfc2c5871b113e 0x69439449b98906 0x26e40d2c4130e32)) (q (w 0x1c7437288bb02be 0xde43bf49b98b16 0x113c4f049e38eee 0x21b44d589e305a2) (w 0xd741a783a10752 0x2f405d83590686 0x1dc24d5c3910d2a 0x27864f082d104ea)))) (q (q (q (w 0x18fc17b85270b89 0x10f44f085d305e6 0x22ec0ac89ab0826 0x2ec391870d0e3a) (w 0x227c4b189b90bc6 0x2cc1c880b7017a 0x1c6c446841d0092 0x1c344d542f78b16)) (q (w 0xe444b189b90e46 0x223420e80490166 0x110a4d5c58b0e36 0x12943e581dd075a) (w 0xbcc4f282170322 0x104c21e89e10ba6 0x23344dc82f71356 0x1c9c32f863b12c6))) (q (q (w 0x1c3444f871d1176 0x2ec059831b0e46 0x2f41c886d70bc6 0x1c6c446841d0092) (w 0x2c3e280b70b16 0x1f2e04e891c85ef 0x6fc0e48963832e 0x57c2b541c98016)) (q (w 0x9624dcc23d1357 0x18fc03f81590392 0xe844dd82f505e2 0x1a541ae834f0706) (w 0x2f42f185ff0722 0x8f43db800b016e 0x8f40ac88908393 0x278e0be81908d2b))))) (q (q (q (q (w 0x9644f2c2b9037e 0x1edc4dc88610d2a 0x178c33982f7047a 0x1f1405d80bd016e) (w 0x197c31d866b0016 0x1074024891b0e4e 0xc6c2c5871b111a 0x1a5200cc01905a6)) (q (w 0x3dc40242d382be 0x175441740f78032 0x1074459882e85ef 0x105420b83a7111a) (w 0x227c4ac871d1176 0x162c393865f0e36 0x57c0ac88150482 0x227c4ac800b02ba))) (q (q (w 0x20ba34ac58b0e36 0x1a5412e824100ce 0x197c31d800b12b2 0x1074024889f0e4e) (w 0x22ec20a871b111a 0x206a033c58b0e3a 0x19e033869584ea 0xe3c3e2c43f0571)) (q (w 0x79427585e70ce2 0xbcc49a882e902b 0x2dc466887305ee 0x1a540058049017a) (w 0x227c446841d00ce 0x1c9c344863b0e36 0x6433f80678b16 0xc6c4f242f781ee)))) (q (q (q (w 0x2184169825905ee 0x2ec05e85e30ce6 0x19c11e80cd09e6 0x12400c80f710e6) (w 0x18ec32f888d083a 0x162c393871b0cd6 0x1b2c3f940198016 0x3de1c7819280cf)) (q (w 0xbde2cb828d0b85 0x9ac15c81bf0321 0x10dc40b44f385d2 0x1f9a2cbc81d1296) (w 0x1b2e1d3867f82be 0x7b408381010261 0x251432182b903de 0x251c50885d90a86))) (q (q (w 0x15a411f87530e2a 0x1b2c12e826106ba 0x178c2f486ff0ce6 0x18ec00588cd0bda) (w 0x1b94393865f0c42 0x22ec20a8417074e 0x223420e80490e3a 0x1e52080c58b0e36)) (q (w 0x1b2e408886906e2 0x1f5440e830303a9 0x156c2bb859d0c8e 0x75636588df0b5e) (w 0x1034202801b0115 0x4423c813707fe 0x173c4c985a30a62 0x11a4189882f0b9a))))))) (q (q (q (q (q (q (w 0x206c3ce86950b02 0x57c15481d5110a 0x904065825d04b6 0x19c43e241d5887a) (w 0x79419185e701ee 0x64c0cb823f09d6 0x574013825d04c2 0x7541d3800b0202)) (q (w 0x105c38d888d083a 0x197c38e88bb082a 0x4062c587270c76 0x28320eac43710d5) (w 0x217c13a88270bb2 0x13d440988770e2a 0x1b94393865f0202 0x1c7445d8415087a))) (q (q (w 0x57433f41018b16 0x124206c3a70016 0xd7448e819689d7 0x17a431f88d50c3a) (w 0x12400588cd0bc6 0x10b447480d48ab7 0x3dc30085eb071a 0x235410e831d0642)) (q (w 0x9c0c9819703ca 0x974130823f0ab6 0xe9c005875709d6 0xe3c0c840f78092) (w 0x18fc15c820d087e 0x1d4c38a8a110a1a 0x178c37f867306ba 0xe9c372863b0bda)))) (q (q (q (w 0x1c7445d8415082e 0x1c6c446841d0092 0x97411f856904c2 0xc762c587270cbe) (w 0x9c0c98815032d 0x974130823f063a 0x1a2400580f7081a 0x1c9c32f86210c76)) (q (w 0x22ec20a8417074e 0x223420e80490e3a 0x3de080858b0e36 0x12842a488a910fd) (w 0x1b2c24e85050a22 0x1c4c23f8343087a 0xedc2a4431d8856 0x1a441bc86fd10fa))) (q (q (w 0xd741a7885b0942 0x10ac389831d10ce 0x55c1ac83a70686 0xc7610482a902be) (w 0x192c347835b069d 0xe9c22186cf0da6 0x18fc34589d88643 0x26041558321063a)) (q (w 0x5640af83a70016 0x16c1fa809c863b 0x207202dc1950a92 0x191c454832184ea) (w 0x103634a882e876f 0xc74154843d076e 0x904065825d04b6 0x1c9c32f80f70006))))) (q (q (q (q (w 0x105420b87230e1a 0x223420e871d1176 0x3de080858b0e36 0x217c13a8a13104d) (w 0x13d440988770e2a 0x1c3420a843d01ee 0x1c8c32f88bb0dca 0x31c2c587270e3a)) (q (w 0x4ec19240f78032 0x18fc0ca82eb123a 0x2c2f485e311aa 0x40417086488203) (w 0x10b4389835d0946 0x56405e80b70856 0x40218ec25704aa 0x218a080c00b1092))) (q (q (w 0x11f21dbc85109a2 0x1d7c42b840b0842 0x17ae51183b689d7 0x17ac300c4d110b5) (w 0x624192813b09d6 0x246c38984a90b26 0x1b5446181468bd7 0x19fe51184370b3e)) (q (w 0xeda275c21d09d5 0x13ac300867f8cfe 0x1594324811f064a 0x684170851d0bd6) (w 0xe0c1cf835d0202 0x95412b831d0886 0x1c6c05d815f02b2 0x162c393863b0d12)))) (q (q (q (w 0x1b5c05b80bd119a 0x2c02483910e0a 0x2072300c5d9087a 0x288c21b856d04e2) (w 0x1a3e2c080c88d17 0x1a562ec8991102e 0x206a345c68b076d 0x1a5434588850d1e)) (q (w 0x5dc09d832505ba 0x23540cb8191123a 0x1a2411d823f04a6 0x176400585e90c76) (w 0xac415584e68d17 0x1a5612c83230d1f 0x2dc05e835d0d16 0x162c393865f0c76))) (q (q (w 0x1ca2345c43d0016 0x1a2c4e78493122e 0x162c38e86e50c02 0x1bfc05b80bd119a) (w 0x104400580490722 0xe244a746018bb2 0x1b5c05d86010d17 0x180600580490722)) (q (w 0x9c218fc31f0ef1 0xb4440442718b02 0x28cc4ad47c58ee2 0x16bc3e285810b9a) (w 0x9d44cd47e78b3a 0x1f1428c85610a6a 0x16bc2d581ab0362 0x6c6008859d0fce)))))) (q (q (q (q (q (w 0x267a3f3c3211061 0x152a40ac81b04ea 0x1eba430c189094a 0x16044ad8561060a) (w 0x1ebc18548b38022 0x244248bc011060a 0x160448b81b108c2 0x16ac3e281df0363)) (q (w 0x1f9c40a859d0b5e 0x2cc2ed853b063e 0x2c1c887430176 0x83431f4935887a) (w 0xeb4287420d842e 0x253e4528258928b 0x209a105c2150415 0x176a10ac81304ea))) (q (q (w 0x141415485b3102a 0x24d40af84930e52 0x1b9421e84110c02 0xe443a1858b0e3a) (w 0x1de2249c00b0092 0x47c1924601889e 0x19fc2b284eb0c92 0x1dda275c2e10bd6)) (q (w 0x136c24f45eb889e 0x113c3bf49358a22 0x18042f5893512b3 0x216a275c15709d6) (w 0x13ac433899306f2 0xe7c08081a10a3a 0x95c1ae87530706 0x1c6c05d815904aa)))) (q (q (q (w 0xd64393863b0d12 0x1c1405e80b7119a 0xd0c00580490722 0x1c7445d84930826) (w 0x402275c5d90b16 0x8fc12988d50c7a 0x1a544cfc00b0bd2 0xd743a983a90756)) (q (w 0x197c31d868909d6 0x2f402488cd0e4e 0x124c209800b016e 0x13ae2c5871d1176) (w 0x21cc435844f086d 0x13ac43b877b10be 0x10c2275c5d90176 0xd8419285030256))) (q (q (w 0x23540cb891d0276 0x1a242b3823f04a6 0x17a446687270c76 0x57c4de800b0092) (w 0x962281c71d0dca 0xd1c1a5850310ea 0x197c2ec84eb02be 0xe4437f86e50e4e)) (q (w 0x2c05e80b70092 0x223420e84930826 0x162c38e88bb0e36 0x18fc291854a89d7) (w 0x22cc3e24503841a 0x1a562ce85af0e6a 0x22cc43ac44f0ee1 0x1a5634a8787059e))))) (q (q (q (q (w 0x16742d781b10f89 0x1e1c13a88748363 0x11fc24e851b0362 0x218434a851f0952) (w 0x176c29d831f102a 0x1f9c1cf83a10752 0x2cc0ab835d0ea6 0x2dc391870d1236)) (q (w 0x1241c88743017a 0x124c20983430016 0x22ec38d888d083a 0x2ec275858b0e3a) (w 0x204413a88248363 0x22ce0a188e890c3 0x247411f8611129d 0x147c2a58221041a))) (q (q (w 0x176c29d88150d2a 0xe7c1d083a910c2 0x6c41ae87530fce 0x1c34393865f0c76) (w 0xe443a185e30e46 0x2c05b80bd0092 0x223420e84930826 0x162c38e88bb0e36)) (q (w 0x6c605d84eb042a 0x1a56138830506d5 0x1a5240ac97d1011 0x65c32f82590476) (w 0x1c9c31d819102ee 0x24740c941778b16 0x178c31f820b03ca 0x1d0c2ed41e58016)))) (q (q (q (w 0x13ac00580490722 0x3dc38d888d083a 0x277a34ac58b0032 0x72c51c494f8526) (w 0x5dc129894f0572 0x2ec0cb804f102a 0x19cc37287270c76 0x223420e80490bc6)) (q (w 0x2c05b80bd0e36 0x104c3f3815f0906 0x2cc2c5871d1176 0x28e24bec01901ee) (w 0x57c34a897d0a86 0x107424984eb0362 0x1c7438d86e5111a 0x6c607b80190b16))) (q (q (w 0x6421e81491299 0xc9409581108293 0x1f4c15a81c50257 0x2122249c13902d2) (w 0x4b419282b5055a 0x65c0c8891d013a 0x442275c1390016 0x13ac19188d501be)) (q (w 0xd743a983a10756 0x4e4317857b0926 0x259c46685e9001e 0x2c0a48413005a) (w 0x2b42ec831b0362 0x187c31d868901ee 0x1c7445d87270c0a 0x1c6c446841d0092)))))))) (q (q (q (q (q (q (q (w 0x2c0ba44938b16 0x223420e8049015a 0x18fa275c58b0e36 0x652170c2e105d6) (w 0x4c403d81ef123a 0xc9415680fd0c7e 0x2c2f182e10272 0x87406f806e85d7)) (q (w 0xd2c175832311aa 0x15ec27584130dc2 0x17a400781390bfa 0x56c4b388cd0bc6) (w 0x2b40d8800b0056 0x188431d868901ee 0x1c7445d87270c3e 0x1c6c446841d0092))) (q (q (w 0x1242037c4930b16 0x1b9407b84110902 0x1bc249858b0e3a 0xad4036812a81bf) (w 0x2c0cb82eb123a 0x17b41f38139015a 0xb41a58967119a 0x26f406f84130dc2)) (q (w 0x1074024849300de 0x22ec372888d1236 0x1a2431d86210c3e 0x1c9c38e871b015a) (w 0x6400585d90b16 0x19a036c1b101ee 0xe2c3f940679366 0x1b40d8806680df)))) (q (q (q (w 0x147401e864880db 0x82446a803d823e 0xc9c19483830312 0x95c18e82e10886) (w 0x178c48d815904aa 0x1c1405680bd0bd2 0x2c1c886d70d16 0x10ea06fc0bb0092)) (q (w 0x94c38b412b8706 0x2474251813b0e26 0x6c600581970322 0xb84155823f0c91) (w 0x10b40d8821311aa 0x2c2f485e30856 0xaac46a84e6863b 0xeb44cf82590562))) (q (q (w 0x17a418e8443075e 0x290218ec00b0d16 0x56412b80df05c2 0x1c74345835d063a) (w 0x197c31d86890e36 0x233405d85850e4e 0x2f41c886d70bc6 0x37e00580ad0092)) (q (w 0xf218ec5650c91 0xca40d08189043e 0x95c1708101064e 0x178c48d815904aa) (w 0x156a01ec00b015a 0x964080c2b10556 0xea41d5803d133e 0xd743a983830712))))) (q (q (q (q (w 0x1c1405680bd119a 0xf6024800b0722 0x159c11f88d50361 0x1b844de810104b2) (w 0x37c209803d02be 0x197c31d86890e36 0x1c7437288bb0e4e 0x2f42f488cd0b0a)) (q (w 0xf600580ad0092 0x37e0f681ef0261 0x6440f481e70261 0x37e310863b01be) (w 0x188406f82fb11d1 0x16c09181f681bf 0x18ec0ca891d00f6 0x2c2f085f90c0a))) (q (q (w 0x79c0a181308203 0x4040d8c20b03d2 0x1c431286210c7e 0x40600585e30bfa) (w 0x79e1fa80990449 0x79e0f383f70a8d 0x1924091805b031e 0x128408081a101c6)) (q (w 0x10ac21687130946 0x18ec221850f00e2 0x178c32685fd0c0a 0x12409585e10bf2) (w 0x48c04e40e38016 0x65448e807b03ee 0x6c4302863b0016 0x18fc07287130942)))) (q (q (q (w 0x185c31086a31092 0x2c02485e30c4a 0x4063e5819480f7 0x19242518129023e) (w 0x6c6024800b0e26 0x4860a181210135 0x48409880a100f9 0x159414e84a90316)) (q (w 0x18942ff891b0362 0x68400580490bc6 0x2474251819480fb 0x4b414c809d0e26) (w 0x153c28e807d0246 0x1f60d0800b0092 0xa6428e82211165 0x246c38984a9053a))) (q (q (w 0x47c32440a18342 0x4a4324411f8246 0x89408f8099025a 0x2842b284a10a8e) (w 0x68403e8189031e 0xeb41d1807b80f6 0x95c0718387075e 0x188431d815904aa)) (q (w 0x1c1437f86b30c0a 0x178c32686250bfe 0x2c02486d70256 0x7940c8407d815a) (w 0x18f2050c00b1092 0x24c071c54d0a16 0x2440714093812e 0x12940498131011a)))))) (q (q (q (q (q (w 0x2c0cb8191123a 0x82c0a180de811b 0x66c17d808d0123 0x18ec11f82530142) (w 0x18942ff867b0c42 0x23600582150bc6 0x23c105828d0261 0x128c48e8191012a)) (q (w 0x23412c87130c22 0x18ec221842b085a 0x8542f1865f0c42 0x732046c00b0256) (w 0x94c07280a10122 0x17fc33d863b047e 0x2c2f186250c2e 0x128c0c84091842a))) (q (q (w 0xae435181bf0e26 0x25404781308127 0x1844251891d0322 0xa4c14682910e26) (w 0x24412c8093011f 0x2341c383af075a 0x188431d812b00fa 0x1bfc36b88cd0cbe)) (q (w 0x12405685e30ce6 0x1c7412482150016 0x1c8c3868727121a 0x12400580bd0722) (w 0x1c6c446841d007a 0x1ea03ec0bb0b0a 0x18ec0ac825504ae 0x17fc38286050c42)))) (q (q (q (w 0x1242f1864d0c4a 0x24a03dc0ad0016 0x23c00585e30ce6 0xeac03d809104b2) (w 0xe0c1c383a10752 0x1f4209835d0ea6 0x1c9c32f86210c76 0x1c8c386871d1176)) (q (w 0x12405e88cd0722 0xf410a800b015a 0x161438d888d083a 0x1044387407b8176) (w 0x13c40a407d8dca 0x72c0e0819702ee 0x57c241858f0142 0x1f420980b30fce))) (q (q (w 0x2f401e821506ba 0x6403d87270c76 0x1c6c446841d0092 0x1c7445d80f7015a) (w 0x96201ec06d0b0a 0x57c01e823f129e 0x197c07b801900f6 0x1b42c2871b0e4e)) (q (w 0x23541568328807b 0x17a42f182eb05c2 0x1c5a03dc1390016 0x15ec03d8213056a) (w 0xc5c466800f0272 0x18ec34480ad0016 0x107402487270c42 0x1ee2c2871b111a))))) (q (q (q (q (w 0x1d543fc86410e99 0xb44ea8413043a 0x2cc00c835d00f6 0x22ec393863b01ee) (w 0x1c6c446841d0e3a 0x1b601e806d0b0a 0x89203dc00b0201 0x1c4a03ec0990a8e)) (q (w 0xf4033408d8b32 0x5e431f403d80da 0xac4155806d8322 0x23e11e82590646) (w 0x105420b83a70ea5 0x24e0be83388123 0x25e1c1812b08dd 0x5641ae80930121))) (q (q (w 0x18ec335808f02be 0x1c7445d87270cbe 0x162c38d823d0f6e 0xa4c351408f8bc6) (w 0x57c04840df8856 0x11a446240e391b2 0x36a072c0db08f2 0xfb407240f79186)) (q (w 0x152a080c50301cb 0xa6438984a101ca 0x270402780f70202 0x26ec0ac823d0f6e) (w 0x235c168885a81cb 0x3de06d83310842 0x11dc23489550f39 0x40607b833101b2)))) (q (q (q (w 0xcc444282d10f09 0x251407282070202 0x176c4dd82dd0b36 0x1c3431d866b087a) (w 0x1bfc2f1871b0e46 0x2cc04785ed0e86 0x22ec1ae80e30176 0x162c393865f0e3a)) (q (w 0x3960ac815f0016 0x1dcc417844f0b35 0x1e7c23186d4823f 0x3640808477028e) (w 0x16a424e410181ee 0x216c49389828243 0xcc406c81010242 0x11fc103811f01ee))) (q (q (w 0xa6403f871300f6 0x14ec18f85030342 0x17b43a187b70bb6 0x178c31281410bfe) (w 0x5f44dd82dd0016 0xe7c1d083a90756 0x104c1a187530706 0x55c0af815901ca)) (q (w 0x181431d866b01a2 0x1c6c11e87230e1a 0x38c05d80b3011e 0x197c38e88bb06ba) (w 0x334069858b0e4e 0x8340c840d98016 0x178c2ed817d0f52 0x8f43db85ed0e86))))))) (q (q (q (q (q (q (w 0x113c3b340e38016 0x38c12c40e58f3a 0x334005808f01b2 0x197c31d866b01a6) (w 0x162c38d823d0e4e 0x2f40ae88d8811f 0x1a841ae809081b3 0x235403640e381b2)) (q (w 0x8f412c82b10556 0x3de4c4841280db 0x25e2f686d7012d 0x1ea02dc07100b5) (w 0x16c080c3af0746 0x17b435988d103ea 0x17842fc85e30bfa 0x128402d411f8016))) (q (q (w 0x1fc14c81010e26 0x1acc3db811f000a 0x178c2ff85fd0bda 0x2c0be85e10bf2) (w 0x1c603881e680b7 0x1c41d783a300f9 0x1fc14c87130942 0x16c0f5818f000a)) (q (w 0x1acc3db891b128a 0x17fc2fe85ed0dfe 0x18940a0817d0c9a 0x1fa02dc00b0bc6) (w 0x12842a3407183e6 0x26414c82250e26 0x1ec0f5818f000a 0x1d4c1d083a90756)))) (q (q (q (w 0x24c0a0805b0826 0x8f43db891b02b2 0x1c40be864d0c4a 0x17fc05d80971376) (w 0x79202dc00b0bc6 0x64412c81bf0f52 0x8f43db817d00b6 0x1c6005896280b7)) (q (w 0x246c45d89ab00b5 0x23c071835d047a 0x344066800b01b2 0x197c31d866b01a6) (w 0x1c7445d87270c0a 0x162c391870d0e36 0x1e7421b879880b7 0x1fe51f87fc80fb))) (q (q (w 0xd1c37089eb1489 0x18bc0b489e2811f 0x25e06980cd0bd2 0x39c48e813d0221) (w 0x104c3a983871052 0x1a24068871b124a 0x22ec393861f0c76 0x178c30b858b0e3a)) (q (w 0x26600580d3019a 0xdac2f7827d0b7d 0x18ec4148a45009e 0x107438e88bb0e4e) (w 0xc5c2c5871b111a 0x38e00580d3019a 0x38c1e483d10a95 0x71c0e280990bb6))))) (q (q (q (q (w 0x34c2f687430386 0x25c0cf819d019a 0x1c34446841d062e 0x1c6c393863b0e46) (w 0x18ec4f1800b0b16 0x176a04bc58b0e4e 0x20a2080c21d0442 0x25c080811f923a)) (q (w 0x16c06387270c76 0x162c38d888d083a 0x3342f687430032 0x17ec01e80d30016) (w 0x19b407e8324812f 0x24c09e856704ce 0x18fc121808c81fb 0xe5407e85db0a46))) (q (q (w 0x138448e815b148a 0x12044e0889b09ee 0x178c48d817d045e 0x23600585ed0e86) (w 0x40642d86410ec5 0x17ec04b89c70119 0x334069866b0dca 0xc5c39386890c76)) (q (w 0x223420e805b018e 0x1c7445d80190e36 0x402046c03d0b16 0x1c4c21e85930b56) (w 0x65c24584870826 0x18ec38d800b123a 0x162c38e88bb0e4e 0x272080c5050166)))) (q (q (q (w 0x201204ec109020a 0x16c1b5827d03b2 0x6438d888d083a 0x162c38e88bb0826) (w 0x14741174123807a 0x271c094c5ed0e0a 0x223448d85d90412 0x23404b858b0e36)) (q (w 0xf4066800b01a6 0xa64389412d8032 0x624244813184da 0x150411741438486) (w 0x246c046812d0bb6 0x1d0c00c858b0e36 0x33400580d30bda 0x4a2046c097007a))) (q (q (w 0x70c04c4097938a 0x6443db863f0756 0x99c17282df0ea6 0x24941cc841304d6) (w 0x1c9c31d86890e36 0x178c2c5871d1176 0x26600580d3019a 0x1d4c1c1838901c5)) (q (w 0x38e069800b019a 0x5d4094c8af0ff9 0x2640718413087a 0x223420e871d1176) (w 0x33418b858b0e36 0x47a04cc0d30016 0x34c066800b043a 0x17ec04c87270c76)))))) (q (q (q (q (q (w 0x107402d80c7011a 0xf42c5871b111a 0xa5c08840e38032 0x82c12187a904da) (w 0x20a40be891d012a 0x178c20887530756 0x5d420940958016 0x264071807f012a)) (q (w 0x34c066800b0bf6 0x1c9c30f863b0cd6 0x31c18b871d1176 0x1c6c446841d00b6) (w 0x23401e80190b16 0x23e1ad808e812b 0x24740ad80fd0245 0x270431c889b09ee))) (q (q (w 0x19ac344817d045e 0x23c48d87270c76 0x1c7445d86e5062e 0x104400580cd01a6) (w 0x223420e805b018e 0x6401e858b0e36 0x10741b080950696 0x2662c5871b111a)) (q (w 0x40431f831d0919 0x5e4135826902b6 0xf4c04e807b00e2 0x3fc0828a450792) (w 0x104c4f5810b0212 0x1c9c302863b0132 0xc5c04a808f0bc6 0x107400c805b018e)))) (q (q (q (w 0x22ec372871b111a 0x334069858b0e3a 0x163a038c00b007a 0x13dc29f863f0286) (w 0x25c11789c5042e 0x19ac1b085e31236 0x107400c80950e4e 0x34c2c5871b111a)) (q (w 0x1c4005803d019a 0x24fc4fd806e80e3 0x27ac21e810b020a 0x1a2406880710826) (w 0x23c04685e90e4e 0x16c0638317012a 0x1c6c446841d0032 0x162c38e88bb0dca))) (q (q (w 0x2c01e80cd01a6 0xc6c10f814880e3 0x104c393863b13aa 0x16c0638071005a) (w 0x6438d888d083a 0xf42c5871d1176 0x201c079878a80f7 0x34403d806f04fa)) (q (w 0x1c40168413087a 0x223420e805b018e 0x1c7445d80190e36 0xddc1f6803d0b16) (w 0x8c01687250d3e 0x107402d80c700e2 0x162c38d8019111a 0x1574400407b807a))))) (q (q (q (q (w 0x1ee43a688070f16 0x23621e821d043e 0x1be046867500dd 0x275405c80d100f6) (w 0x104c21e87270c76 0x16c0638071005a 0x6438d888d083a 0xf42c5871d1176)) (q (w 0xfe410e82bc80f7 0x10b433b86930c92 0x239430d86ff0dfa 0xddc2a281c10a1a) (w 0x1ba046c41306b6 0x273c2b2808d087a 0x9a403d8a15136a 0x64c209817904d6))) (q (q (w 0xb401589d50172 0x16c06380710046 0x1b94446869f083a 0x1c94068863b1176) (w 0x162c393871d0e36 0x6600c800b007a 0xae41189351055 0x1b4c0ae88e70885)) (q (w 0x33c1ca86510bda 0x217c365845b0196 0x16041858910807b 0x16ac3e488170a36) (w 0x16e008859d1446 0xf621e8453007a 0x1d8c42d83ed00a5 0x14e52f84d108f2)))) (q (q (q (w 0x2c20d803d10fa 0x235201ec43d08a6 0x4e4192806f847e 0x110c16e82b31302) (w 0x19442c086d31222 0x217c36588110ca6 0xf2038c43d00b6 0x1c9434f87270cbe)) (q (w 0x105c20a83a7147a 0xf62c5871d1176 0x16c40887a50f29 0x9c4026815080f7) (w 0x17342e785770a62 0x155c4cc404d8b02 0x23628888df0552 0xf4442886910fe))) (q (q (w 0x105420b843d0686 0x1c7445d87270cbe 0x297c3ac403d8b16 0x218c1db837700ae) (w 0x116c03883a300b6 0x10f4208842900f6 0x16ca038c4530016 0x11e42988553127a)) (q (w 0x1de430085811266 0x443df881110c6 0x256227877a811f 0x9642f581571269) (w 0x23541ca823f068a 0x33c19285ed0bd2 0x2dc05e8125025e 0x116c05d80950686))))))))) (q (q (q (q (q (q (q (w 0xd7c301409788ae 0xa844704099868a 0x75c2b7898f1266 0x136c49a8497029e) (w 0x442ce89730a22 0x157c23f810e813b 0x81c0ab83ed093a 0x1140ca819306ea)) (q (w 0x2c20d88cd008e 0x2742f580970a22 0x114c00589730552 0x167405b80bd1236) (w 0x16c4ac80bb0686 0x25e05d8453011e 0x31e3c987a5101d 0x1c603880970825))) (q (q (w 0x25e1ca80cf0721 0x108451d40e3868a 0x116c22b80e281e7 0xc4c026813681c7) (w 0x1d8c1f68978809b 0x104c21e8a5f08f2 0x216c026879d01c6 0x136439845301e6)) (q (w 0x1c407ec81b10fa 0x197c31d86890016 0x1c6c38e88bb0e4e 0xf42c587250d3e) (w 0x167c36a40718032 0x11e42d583ff01ff 0x406288844f101a 0x2214434887f0f0a)))) (q (q (q (w 0x114c01e80bb00e2 0x1a9c095403d8032 0x14344d782b30dfa 0x28f43ab8261139e) (w 0x1c60af84150e2a 0x31a084c44f09a1 0x115c04b40c781e6 0xd2c063809788b6)) (q (w 0x446229800b068e 0x47e37288bb0349 0x25c40b87a50f31 0x2c08f834b0222) (w 0x1b940af89bd08a6 0x64a088c58b0e3a 0x44407e4123808a 0x1c4392869f01fb))) (q (q (w 0x197c38e88bb0dca 0x2c00c858b0e4e 0x47c08488468223 0x11c091411f8906) (w 0x21fc08f87848247 0x1c405d8111110a 0x197c00c800b007a 0x1c7437288bb0e4e)) (q (w 0x1bc193403d8b16 0x1b4c22182b31302 0x1be329865114ba 0x217c435808d10e5) (w 0x10f41a183a700de 0x44620a84170eae 0xdd412b803507f1 0x1abc04c80510246))))) (q (q (q (q (w 0x194c32789370722 0xd605b80bd072a 0xc9c194821d027d 0x47e0ac825714ba) (w 0x167c1ff801502e5 0x2664511847905ae 0x17ac3bb851111be 0x4b600880f310a2)) (q (w 0x50e1a1839f068a 0x1d6c2b6821d0191 0x94c52f8a2305ba 0x204c04a85c104aa) (w 0x13ec27b87b710be 0x50c01a40c9913e 0x52605d824f0016 0xffc511859f003d))) (q (q (w 0x7e52f84790eb2 0x3cc23c8a6506a9 0x4b41db8a230b3e 0x64229801f12f2) (w 0x10f4392869f049e 0x162c38e88bb0826 0x6d41cf83a30022 0x114c06481490826)) (q (w 0x1c9434f871b0c76 0x11642ea81110176 0x22ec01e801908aa 0x1c9c344865f0e3a) (w 0x296a00fc00b0b16 0x8c4064c8570842 0x21ac01a839f068a 0x74c18782388293)))) (q (q (q (w 0x21405380a3026e 0x25e4027875f0802 0xe8c11880c906ee 0x52420981b5073e) (w 0x1e64227811701da 0x21ac3e488170efe 0x1a7c31d8453003e 0x2cc22e831b0e4a)) (q (w 0x11642ea81110176 0x22ec01e801908aa 0x1c9c344865f0e3a 0x7e008800b0b16) (w 0xc3c36680ef0161 0xf8c0ed806104de 0x10841bc843901b6 0xe7c1a2885b09b6))) (q (q (w 0xc6c1278343006a 0x219c43980b30b6a 0x4405d878310fa 0x28e1ae836e806b) (w 0x28c42d84211159 0x104c21e81b50746 0x21cc40d887d006a 0x44405d801f0dda)) (q (w 0x18ec34484530016 0x1c7445d87270cbe 0x16d42c587250d3e 0x175400c845908aa) (w 0x273c2c3401f807a 0x2dc2f68035872a 0x1c44de8123017a 0x115422c801f02be)))))) (q (q (q (q (q (w 0x18ec00c800b007a 0x1b9445d87270cbe 0x218200fc58b0e3a 0x91c029403d811a) (w 0x1c61a1803d01e6 0x21f4431805b10fd 0x105420b843d00e2 0x16043e2407188a6)) (q (w 0xc842888911118e 0x29e32386cb0606 0x1e1c2f5809d0641 0x24dc1cf867f0c02) (w 0x29c22d845701c6 0x85405e84530016 0x206a053c3430176 0x29c442804d809a))) (q (q (w 0x275c41540a78016 0x23e02d808e8163 0x29c209843d009a 0x1f9c229800b0162) (w 0x2c2026c0710176 0x10f41a1840d007a 0x266a01ec415082e 0x10141ff859f13c2)) (q (w 0x1c643084791446 0x55c24e847f1385 0x14441ca83910246 0x2c0388601012a) (w 0x104c0a183430176 0x2ec1278071087a 0x1dfc22789e080e3 0x103405d80711056)))) (q (q (q (w 0x13422a8459007a 0x1be201ec91b08a6 0xd3412089470bc6 0x105420b825d139e) (w 0x3f43f3404d82be 0xf40af8123009a 0x18ec392869f003e 0x22ec37280190e36)) (q (w 0x162c393865f0e3a 0x116401a40718016 0x1341c8807108aa 0xf40af89bd0246) (w 0x18ec00c800b003e 0x1b9445d87270cbe 0x1c9434f871b0e3a 0x49c193401f8b16))) (q (q (w 0x1bc15987f708be 0xe9c32786d9036a 0x105420b8a3d0eae 0x176410f82bf140a) (w 0xe841d4854e806b 0x38c026c937007b 0x1be22b80bd057e 0x1c60da83ad14b1)) (q (w 0xafc22b806f0826 0x15c3b2406f8176 0x5cc2ce8197080e 0x16cc2d5815703ae) (w 0xa542a785051332 0x11dc23c842107da 0x1dc2053c21f0022 0x113c072878506e2))))) (q (q (q (q (w 0x93c2298427014e 0x29e1a186cb0176 0x117c36c803d0c9d 0x87c15f800b014e) (w 0xafc2148070814f 0x14ec10285ce80e3 0x206c3ce8313026e 0x1c420980a7110a)) (q (w 0x87c229800b00de 0xac419340a78176 0x153c2de83a90c5a 0x2c610f82bf0072) (w 0x18a41c8811f0245 0x2c41d083950ca6 0x1c4053841308aa 0xafc01a80bb00de))) (q (q (w 0x2c10f85d9140a 0x197c31d86890032 0x1c3438e88bb0e4e 0xd600f858b0e46) (w 0x1be2c083051221 0x57412080cf0bd9 0x29e1ca826104b6 0xaa420688a90fcd)) (q (w 0x10f4005845b014e 0x212425440a7874e 0x5642b48241047e 0x147c130825b02ba) (w 0xc8445485cf0552 0x114c00586470606 0x10f448d80a7081a 0x2c61288712814f)))) (q (q (q (w 0x105420b8a3d014d 0x113c45440a7842a 0x3be3e287710193 0xc0c19089110b02) (w 0x1e1c39a40fd8c8e 0x16044888305122e 0x11da077c0ef0b3a 0x1e144618111889e)) (q (w 0x38c49b839f01de 0x2c07e845b08ae 0x47e05e80bb08a6 0x6d41cf80ef0fcd) (w 0x47c22d84570826 0x29c05d840d01fa 0x14ec229800b042a 0x3be0278194814f))) (q (q (w 0x197c38d80a70031 0x162c38e88bb0e4e 0xbe2053c035003e 0x69c0d184f70cf2) (w 0x110c0da86cf09f6 0x47e028837481fb 0x11e41f685211075 0x116422a84530016)) (q (w 0x13dc5218546824f 0xadc130414389ea 0xe9c093414982b2 0x22ec20a8417087a) (w 0x162c391870d0e3a 0x7c05385d30032 0x11543da8936824f 0x54605b80bd08b2))))))) (q (q (q (q (q (q (w 0x266c41188c114b5 0x114c0a8839f068a 0x17c19e4169904e 0x21404083eb014a) (w 0x151c3a8851f0802 0xe8c10382211336 0x3f4038839f075a 0x3b407481690826)) (q (w 0x1e3c3b98787022e 0x114c00587af104e 0x116422a845d113e 0x17e00880bb0166) (w 0x11da040c0950285 0x29622780858842 0xd1413a8771101e 0x50e05d845302a2))) (q (q (w 0x3b407480731405 0x11e408c811b0802 0x1e343e287710e9e 0x1c41cf822104ea) (w 0x50c209843d01fa 0x2cc05d805f0102 0x22ec229800b024e 0x1c3438d889f0e3a)) (q (w 0x117401a858b0e46 0x174c00c845908aa 0x1034008801f014e 0x9042f6401f806a) (w 0x1c5412e834d06fe 0xd60af8415082e 0xd34120845b1199 0x2c20b825d006a)))) (q (q (q (w 0x8fc050403582be 0xd2c04b88cc80bf 0xd405b80bd137a 0x197c38e88bb0dca) (w 0x18ec0af81230016 0x110a040c58b0e4e 0x20420989cf0852 0xd405d83910dae)) (q (w 0x2c00f815f0246 0x1c9c32f863b0032 0x162c38e86e51176 0x1b3c06685dc803f) (w 0x12b201ac3a70886 0xd741ca817907aa 0x33404885ed000a 0x1edc06c891b055e))) (q (q (w 0x96c51e80d30e36 0x105420b83a7047a 0x23640ac871d1176 0xd42c587270cbe) (w 0x22ec20a8417147a 0x1c9c32f80d90e3a 0x24a01ac58b01a6 0x18ec335806d02b2)) (q (w 0x178c2f4871b0f6e 0x8f40698035016e 0x1c9c32f80d90016 0x7d428e406d8b16) (w 0xd740be89bb095a 0x246c1c6838708e2 0x206382823d0f6e 0x5f404bc91b0959))))) (q (q (q (q (w 0x1b7c22f83cf07aa 0x173c24d8868814f 0xbf43d4825902ae 0x12b416e851f0a46) (w 0x11fc0be89bb09e2 0x1c4c29d836906ba 0xe1c217808108e2 0x246c22980a7071a)) (q (w 0x2dc007867d0722 0x8f43db80d10686 0x26ec2de84ac8103 0x2040e480fd82fa) (w 0x2ec48d80d10282 0x2c05b85dd0c46 0xe4406880a68103 0x29c20d80fc814f))) (q (q (w 0x1b404084130852 0x181431d866b0b06 0x1c6c48d871d1176 0x197c06c8019006a) (w 0x7c2c580d30e4e 0xac41240358016 0xd448d89b88057 0x1c9c31d871b003e)) (q (w 0x38c466401f8b16 0x1edc05b80bd0016 0x1b60798822806b 0xe54309845b01a9) (w 0x2f40058391001e 0x1441b9400f816e 0xbfc194408186be 0x6a4313867d027e)))) (q (q (q (w 0x5f425640a78c86 0x2be05785ec81b3 0x434033813901a9 0x1b4c327860f0886) (w 0xa6c147800b0ca2 0x2bc0018029048a 0x187c0058653072a 0x105c1d38a3d0e4e)) (q (w 0x162c38e88bb082a 0x2be48d85691396 0x47a093c62f0ef9 0x194c1a783cf0796) (w 0x409181270d22 0x28f41d380af0012 0x22ec34f8415082e 0x1c9c38e87250c76))) (q (q (w 0x7c00c800b0b16 0x2be13988128013 0x47e435864510ed 0x49e00f80af0ff9) (w 0x26093800914ad 0x84c46a884113b5 0xa40c9819702f6 0x32c2f6802f004e)) (q (w 0x6d436c845f0272 0xe9c329864f072a 0x14f410f80708053 0x2c27e88ef00f6) (w 0x13f2093c43d08a6 0x50e2ec814180b6 0x1b2c0a180390281 0xf5422d88950f7a)))))) (q (q (q (q (q (w 0x114c00580290796 0x53c2f84029887a 0x16ac4cc81b30b42 0x443fd88a30b66) (w 0x54613988108287 0x5c420283ff1405 0x288c4cc859f08f2 0x10f413988170a22)) (q (w 0x50c0a880110686 0x3ec18d8343087a 0x87409e82e682a3 0x2ac0a841698baa) (w 0xe9c0da83950bda 0xc06a41518016 0x7c22981508007 0x1174327860f0006))) (q (q (w 0xe9c005801908b2 0x18b40e3819681ab 0x148401c854906da 0x3543de4151843e) (w 0x183c001893702a2 0x117422c85d50c9e 0x18ec00f800b0052 0x1c6c3db87270c3e)) (q (w 0x28f4391870d0012 0x105420b83a70032 0xe2c5871d1176 0x21541a786910c5d) (w 0xf2c022804706ea 0x2152014c001079e 0x24dc3178051008e 0x600080290ca6)))) (q (q (q (w 0xe9c000800300cd 0x22ec20b8a3d082a 0x1edc392869f0e3a 0x1c9c31d871b0012) (w 0x2c00c801f0b16 0x2616e83988007 0x87c2ec891100e2 0x1ff43f8894d0b02)) (q (w 0xa621e8453100e 0x6d405a80cf1489 0x546047883c81ab 0x54422080af01a9) (w 0x10a421e84530016 0x110403840af88b6 0x87c2ec80d502eb 0x10a422d80af140a))) (q (q (w 0x1a24391870d0052 0x2be005858b0e4e 0x1c5a06ac1410d95 0x49c082c10b020a) (w 0x354502821f0bb2 0x114c0058029015e 0x1c8c38687270d12 0x26a2014c43d0b16)) (q (w 0x2004222844b098a 0x2be0088807129a 0x15241d081cb0c59 0x87c2ec8039064e) (w 0x172416e851f015e 0x1fc42ce85810b9a 0x449c410b900e 0x204a093c45708b6))))) (q (q (q (q (w 0x47e00887c3023e 0x16e02d84ff10c5 0x21fc42e88c31159 0x2d4093834500b6) (w 0x47c016800b02a2 0x49a02dc4530f7a 0x30a0a0c02d015a 0x27440b40c384e6)) (q (w 0x2761398811101e 0x1b540a8c3e10ab1 0x144426d840906f2 0x21a443f885d088a) (w 0x5041cf8345013a 0x114c005811f00b6 0x50202dc3430f7a 0x281410f85d9007a))) (q (q (w 0x116c22b810b00b6 0x18ec34484530016 0x1c34392869f0e4e 0x1ef401484130e46) (w 0xf62c5871d1176 0x1e64297839d0c89 0x442c087a51266 0x27600588cc80b7)) (q (w 0x5543ba410b805a 0x48c0ab81210ade 0x1e344f989730216 0x1674225805b102e) (w 0x30c05a86cb0686 0x443de889501aa 0x225406a84fd088a 0x290c2a7405b8f7a)))) (q (q (q (w 0x1674061c5ab0a0a 0x1734004876681ab 0x262ce858106e2 0x1dc405a84d70215) (w 0x1a242ce88db0012 0x176427e858b0e4e 0xf444a805b043e 0x18ec22980290826)) (q (w 0x162c38e88bb0e4e 0x1bc3f940098f7a 0x2451688070fe2 0x42a004c4530f7a) (w 0x2c1a28001015a 0xf64bc874c8053 0x10f423c8a5f07da 0x3cc3fc80290826))) (q (q (w 0x16e3fe84531002 0x275400580290099 0x104c0828070809b 0x16c026c21f009a) (w 0x1c9c31d800b0ffa 0x1c9434f871d1176 0x11742c587230e1a 0x242ea845908aa)) (w 0xb7 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,29964084219869897922299794948073158763280775585799),(1,50779349004309603501285396),(2,262463237744594295481530728452),(3,1491011),(4,2555883222985378622110634606927893),(5,67),(6,71637415128356456089854150),(7,262472003637472702251283947526),(8,235),(10,1053962173398220933),(11,544755279439118144215819878532),(12,756671264831815721),(13,1053962173398220935),(14,1053962173398220947),(15,756671264831479849),(20,245465777929174203779479920213708622170041946189578261),(21,626456904327851912151236673600),(24,140201759989950),(26,8376870396981046209215120262995974),(28,911162558709727164256689332265),(30,6653076051937057425175750910574633),(31,945894393597824541485775437862),(37,8818588621107931717828),(38,83234951619832237746354547015496746725676570063241898334138675727346570608661),(41,812164836990175745570371059753),(45,29910084334244403814480557052996689941),(47,3300654586387531112788223635154066083208544260),(51,4295409716),(54,1085489568872464448),(56,61147084234341886817455780249299451932),(58,231996580133131007382659262664608509044050620888457254),(59,1139543212245295261),(61,631425892784979787718278430750),(62,9408870922863422341150),(63,7181172788),(64,12101532526851450544135),(66,14899970249),(67,139102718107836),(68,188031254069318),(70,762647537650246963435265237012),(71,631425892784979787718278430748),(72,841829452516177347846678298628),(73,421967748591707827500592728364643877175300),(74,139103052849180),(75,1860047126223437862),(76,32039854962522750940889106),(78,243210873760432132),(80,402911936814884170552430212050848497844228),(81,1477237857751474244),(82,139103120728221),(83,29231460165830690841557085234641550628831948406800),(84,140202498261151),(87,76473634699426770075811892),(88,15237560097918792671269),(96,139104060186781),(97,7464553207369748189577032240005168),(98,1612345847780466735),(99,77078356138423467739889694),(100,140204712624285),(106,7464558160036599695809103717531696),(108,13208364209914352427049),(111,1837537925454864445),(112,302085178237061578533451833364),(113,262472003010251885144837447701),(114,121506638315548),(119,10921089541962830520358),(120,1387141674270367764),(121,16175055049),(122,22885113960),(123,1010261834662661672072936759362),(124,1062977070777794597),(126,7261870199318887070955812499660841),(127,9372085538152712339582),(128,76776124683523668804083838),(129,792320313167227023218662678549),(132,139104395796637),(135,1612420065218281542),(136,139103120851101),(137,4501446939737518915604),(138,779213455781740692),(139,579423041885843643565534822548),(143,76472749260214831644762166),(144,76473007717346079250292900),(145,1333122667058069511),(147,245465777929174203779479885550178485670301930342203396),(148,990861194435231796),(149,191321265004572),(150,42041723977119484424598674904806129692),(152,124833028297921364977139750),(153,2596462900193605457090606491222064),(161,5131994382585607706154446569111604),(162,118760746066068),(163,14765719759),(164,11363433064927097757716),(165,1878070870179274802),(166,20737392660),(168,8892393620597372477639),(169,619044376919470616649068347538),(179,10773348923201055662084),(180,8194407953219170559360770983043089),(185,810742502202318980),(186,61147084234341886817455780250037796912),(193,10846928735012546469894),(194,1080994217999302828),(204,1387199398966370354),(214,118760745894023),(215,911160443089542838655633596457),(217,864795044384989340),(218,32039965719552235623956508),(219,6896333734051585950770118976045076),(234,9408979014206442307691),(238,1720445434923434075),(240,1067474069576982676),(252,262470491963666838497532100612),(255,1085498367919587409),(256,314468810017930061361778638892),(257,9408965514404019552462),(258,16108085391),(261,14610298719827592028177),(276,8633945523490613641361),(277,8892384591956164354210),(279,1612349146516611113),(280,1080983771162443888),(281,886464204214995786619224137798),(282,9408924951217557463185),(291,16913072199),(292,27716730953),(294,139654017433774),(317,96718751587136349269319728),(320,8892375597402300121224),(330,9334953290496572047390),(335,98966516703367),(337,14764728401),(338,881489781753121847771413585988),(339,9335137996365948010660),(349,61149356030105994762009228171599577129),(351,111225898279992692591681584),(352,8633945525139679756445),(353,9335106449725394895010),(354,9335106447525834768546),(356,115759370103550851404333104),(358,1148555360443285663),(359,1148557008569901229),(361,3456788386828252150479121295447848218536230916),(368,14610298723676822274079),(369,4650206290807966624812617752350180830123384880),(377,14093889002891697938463),(379,14093889002891697954875),(384,8633945526239057166495),(387,1612349146718314566),(389,9408893424920318804130),(396,33249297417062336535273510),(407,454914144798801961),(409,306277763567206420),(412,421967748591707827500592728362994609733636),(413,8634058124478226407589),(415,14631461010),(416,124804368744580),(423,11953940561512800755716),(427,3837377681476385538089),(435,13826056326),(440,140204712583327),(447,15053034108739421585474),(448,71335183677961894102401192),(450,71335183677961894706446504),(455,2150158270166358740993775751208999),(456,1842008535035191302),(458,15053020595190753755202),(461,15975452360722967052326),(472,113812205461646),(477,140201894068383),(478,131957436039342),(480,316951037510582239310199111718),(481,139104999669917),(486,11400664334043095466032),(491,1860056472676327497),(492,132506051084433),(494,999917878425141407),(519,139654017376430),(524,4686017966014822866973),(536,15385134048311526514714),(538,1053962173599522951),(539,1148557009375502556),(548,139102919237789),(595,1612349146718289993),(610,1148557009711145167),(611,631424987086829389200185958559),(613,1612358493171130438),(616,16175038665),(624,13135613061535890161741),(631,9408978988365301334044),(633,430166095800033789939768870539885099122716),(638,139650124464182),(640,1139510222534189204),(647,1639370194458083372),(654,13503584177088541343790),(662,196819359965222),(667,1053961074020769989),(668,1544795152307732550),(688,77078356124919273377595554),(693,886454532365473789395949920292),(698,1139548160047939757),(700,76473782516625421978943650),(710,51177427936563469212387987540404125700),(715,626464158177998577596317081654),(722,631423777607526361175199858847),(739,945894393560854487196217425982),(743,140203706269886),(744,138553767559237),(750,1751936540138848260),(751,3481897),(752,1769950938648330244),(753,1787965337157812228),(754,108202587359051218980012073),(755,1751958533056086060),(756,1823994134176776196),(757,1139532215181967388),(758,1842008532686258180),(759,186931473350748),(761,97021019899522999416127536),(762,999903583431549085),(765,66527433572425),(768,1139536064882180124),(769,2150158270166432550494117516427270),(770,3547409),(771,19949194611137382822494212),(772,3252501),(773,762599174271048242202402865158),(774,16912818230),(778,4295393320),(782,11806492703663698731025),(783,3547421),(787,3318049),(790,32946918338680239438708780),(792,3350821),(793,3252519),(796,59485001557597738060211486389254012932),(797,3547433),(799,1783483730447679532),(800,13490094225),(801,1819512527466643500),(803,9334917261699016212510),(805,14352044320389790793794),(807,14499618272979467206722),(808,14794766178158820032578),(809,14942340130748496445506),(811,11400556238304780255240),(812,27985059917),(815,3547445),(816,2548009),(818,3137847),(821,3547447),(823,229256362475570),(836,3547457),(839,3300654586387409448044185314602606844367224836),(845,3023177),(846,3481929),(847,3514697),(849,1837537925454839866),(850,14610298737421724516418),(851,3318109),(852,1612355193830891558),(853,756685010740740136),(854,1026940575633997924),(856,900800198816596040),(859,2941269),(861,3514709),(863,576527279736995913),(865,3449175),(867,3514711),(870,138548264091780),(874,1144034165945630846),(877,13134550210372281212969),(878,819735405523927094),(880,186923755470921),(882,3416421),(883,3481957),(888,3481959),(889,12544812889798481444884),(893,3285357),(896,10920940888539839766533),(897,810728206269186100),(901,38690090848700107722194961),(902,3481969),(905,227057339220018),(906,881506399244266231986032812052),(907,38690090808144070703448096),(908,107598382910851808959569961),(911,3837251568591855321096),(912,124524082295756912652320816),(916,126034354072493372836585513),(917,1134992872366907445),(918,109962438058089),(919,51177427936563469212387987541813526534),(920,105565330604063),(921,1117012568181407864),(923,9335178523264364986522),(930,3969877047651216275610167169165064354425700368),(931,11363649242107861958661),(932,5132046386041928847735396098187420),(937,247610980104290664207699984388),(939,11363487112520941248532),(942,111225898279994892218916935),(948,9335178530949804883988),(963,1139532214645030940),(968,187473511129126),(971,9335137994715271078064),(976,120960776216721),(978,1148557008100057247),(982,1612349146718314569),(984,9408979023553701380196),(985,9335178533160573698252),(987,27716837426),(990,16911876148),(992,311992929939422357805041467422),(995,76771438552926975259410462),(999,12619050184275017670664),(1007,2435217944298347732996),(1019,316949223900316223354356105245),(1023,113945944516666255821168681),(1029,115457138711704186097508407),(1030,132506050994333),(1039,4686017987456105111593),(1040,544992734080311325),(1049,140202498187465),(1050,8892303531561723437192),(1052,109963242954804),(1055,631425893670432554441829171358),(1057,1080962875139153972),(1060,262463237744544753136515039236),(1061,1144014365272825887),(1063,36574175475913290428973073),(1066,6004316231099598000573751083728900),(1078,111225861422538290866487376),(1080,7464520996142242140348623136358440),(1082,1139532213973860380),(1084,3300664114626700120080608254662740416550551556),(1091,316949223900316227203116556317),(1092,1080963974248079414),(1093,107901352276055761768742960),(1094,3383639),(1095,3383607),(1096,28318010464902690997973752619012672195767316824068),(1097,67798375982450341819159346552366448702),(1098,810717205783543838),(1099,140203706269907),(1100,66498963570875804693971084),(1102,140204713017564),(1103,3383679),(1104,8053588008),(1105,1067452075250319412),(1106,1860040526267899954),(1107,14563606600),(1108,140204712886460),(1109,206716307021865),(1112,8053489704),(1114,1148557007965823149),(1115,468429891482976276),(1116,2548021),(1117,3416405),(1118,4295409704),(1119,2629941),(1120,119309897105472),(1123,140204713017532),(1124,115457138711704185023766583),(1125,14130782456952109105200),(1126,2435213428603421245444),(1127,85766202261532),(1128,1396146124410445839),(1129,1026930678283411508),(1131,119307481186332),(1132,1387138925356941332),(1133,139104999612573),(1134,3023207),(1135,1139543212245614780),(1137,1144052852475240513),(1141,140200685854862),(1142,68916889132195395157598356),(1144,1612358493171130441),(1145,92369580384296),(1146,3624304680),(1147,85765531172892),(1148,3416373),(1149,7181090856),(1150,11342381110),(1151,1139543210634739869),(1152,2793781),(1153,1535756613347213332),(1154,306275014788022292),(1155,12581165904211053658180),(1156,3837377684774584614932),(1157,139100838273117),(1159,27984953364),(1160,1148557009710989502),(1161,13577380161132121882672),(1162,576527279736979476),(1164,70376864907284),(1165,3383655),(1166,21763099804354644795244548),(1167,9150665995397530320961),(1168,140202229760159),(1169,247607956756593339174915981316),(1171,118760745894033),(1172,16710549556),(1173,1661888742619365449),(1174,10921215642752396894246),(1175,25703465030),(1176,3449161),(1177,1148557009711120606),(1179,2150183033198643116711202311913476),(1180,262470492037476332790507159556),(1181,1396149973036736550),(1182,9335106447525364908189),(1184,12544848947193273139292),(1185,89464348029142593159110694),(1186,1639370194458222636),(1188,1026930679088717888),(1189,1026930678417629238),(1190,8117378109641878962228),(1192,9408830389920510238877),(1193,89464680070542517336350758),(1195,14093889002891697963059),(1197,1148557009711120574),(1198,15200626079025269907526),(1199,51177306242105847302383458256748167174),(1200,136905708339401),(1202,14093889002893577429086),(1204,132506051084495),(1205,186923755315220),(1206,12544812900801583775764),(1207,1337629569448460326),(1208,139102718107849),(1209,1139548160853319868),(1210,4722938507100114632774),(1211,130306893611213),(1212,99135754491495030840434705),(1213,131953610440816),(1215,1612349146718314534),(1216,1387144422915194909),(1217,1135039057156775977),(1218,14765719647),(1219,22952001609),(1221,14496292957),(1222,4722911454162846089248),(1224,1144046255405473857),(1225,1135039056150732865),(1226,16912924703),(1227,16912924830),(1228,9335115476717939490980),(1229,981897982156210240),(1230,115463853331053361089617967),(1232,2150158270770895451292580360273924),(1233,4722938507100114632777),(1234,1603468391300767821),(1235,14093889002893576904751),(1238,1747458235386396716),(1240,11363649248705133256724),(1243,1396185707433091110),(1245,1396149973036736553),(1246,1603340298196131876),(1247,108210298305247859372908582),(1252,10957937992465178337321),(1253,1612345847780728911),(1254,1396220891536703526),(1255,13134550210374026240036),(1256,9335043396581295685780),(1257,267426484283635801780595769380),(1258,10920940892388331790341),(1262,468429892758347817),(1267,487301963811341286000979146616945768546308),(1270,14093889002892771704891),(1271,13134550210372683866153),(1273,1148557009375109293),(1274,1107989974220161063),(1275,2150165698410872832571265144373252),(1276,113945981437170503245029414),(1278,9335183041156771053688),(1279,1612344197237891113),(1280,1139543212245352635),(1282,111225640025577310529265705),(1284,3726557585103036686344),(1285,140204444549336),(1287,1396151622304153647),(1290,13134550210374361489413),(1291,1612355193830449159),(1292,118761148981407),(1293,986375739904491654),(1294,130881457452301340566282278),(1295,210564664803378),(1296,14093889002892771729467),(1297,1139548160853319900),(1298,38690090848700107722334225),(1299,22953058374),(1300,14899937373),(1301,14093889002892973293630),(1303,999920078052466833),(1304,229254953140297),(1306,1085497268139270320),(1307,3984965149814424109076),(1308,1603343596999450660),(1309,132506051084489),(1310,186923352809492),(1311,12147580992),(1313,14899970129),(1314,262471398731795987425350795270),(1315,14698610843),(1316,122060556402769),(1317,16711925980),(1320,1148550411030347951),(1321,1148539963522277535),(1322,108310486261780),(1326,14905541226988472623148),(1327,132506051117201),(1328,990910677895061637),(1335,1148557009911931039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1be3bf80f30eed 0x203a082c573092d 0x204c40b802901e6 0x1c9c31d845304e6) (w 0x11742c587250d3e 0x2d4522402988aa 0x42c040880e8217 0x205c03b877101e6)) (q (w 0x2c13988131022 0x104c392869f08a6 0xa42c5871d1176 0xa602d800908b2) (w 0x17540148a050099 0x22ec393863b0016 0x1c34392869f0e3a 0x115422e858b0e46))) (q (q (w 0x1ef4033800908b2 0xe001801f0032 0x167410f85d90185 0x2632004c807129a) (w 0x87c13d8029820e 0x5a43a68a5f1002 0xba42ea81b50ca6 0x1a24229800908b2)) (q (w 0x1ff421e87230e1a 0x105420b83a7147a 0x162c393871d1176 0x1a7c06581268013) (w 0x20e428f80d8809b 0x17b202dc3090b9e 0x201c22c8395019a 0xd24026878b00b6)))) (q (q (q (w 0x1fcc23b84210ff2 0x2c3fe80010012 0x246c393863b08a6 0x28f4392869f0e36) (w 0x105420b83a7087a 0x262c5871d1176 0xf3c026c3d501b1 0x217c50281d480b7)) (q (w 0x1ffc02d87c70f82 0x1c8c386871b1236 0x4a402d87c08187 0x9c0c941078016) (w 0x49e06685ed005e 0x4094c39502fa 0x41c51f84590016 0x1c9c31d80090186))) (q (q (w 0x1c9434f871b1236 0x105c1d3843d147a 0x162c38e88bb082a 0xe2004c00b01a2) (w 0x9f441740c39326 0x14c43e80c3020f 0x1f041e783cb07aa 0x1c34392869f08a6)) (q (w 0x4a2029c8730e46 0x2014000805308b2 0xe9c068800910e6 0x105420b8a3d087a) (w 0x22ec393863b0016 0x162c392869f0e3a 0x2613e88308003 0x5ca029c0d30bc1))))) (q (q (q (q (w 0xc6c14540c38a36 0xc2c182650253 0x15a44e685ce8283 0x5f406c84ab0a3e) (w 0x64229891b02ef 0x162c38d87270cd6 0x1d404182c482f3 0x1d9416e8213026e)) (q (w 0x15a402b826d0126 0x2cc0be84ab10aa 0x5e43cf80110faa 0x17743a980fb0c56) (w 0x106c05680d30fbe 0x2c1c98387084e 0x19ac00f801908a6 0x1c6c48d87270c76))) (q (q (w 0x14a03ac02d0b16 0x1d422f86d9019a 0x16c01680190016 0x42c5871b1236) (w 0x6400f800301a2 0x5d43e0405b8282 0x10a4502821f0bb2 0x275410e874480eb)) (q (w 0x1d436c80530172 0x1b94393863b08be 0x10f405987230e1a 0x22ec20980ad0852) (w 0x162c00580d10e3a 0x16c20d804d0002 0xc2c5871b1236 0x1360a08019003e)))) (q (q (q (w 0x114c029c41b02ed 0x1c6c48d87270cd6 0x207c02688850b16 0x201a026c0190006) (w 0x440dc40098012 0x1d6008853680b7 0x24f2041c0110601 0x4416040938022)) (q (w 0x5d6008830a8283 0xb120bcc0110585 0x442d241898022 0x5600880148317) (w 0x6a0c7c0110451 0x4400e401b8022 0x66e008822a803b 0x15820cec0110af1))) (q (q (w 0x4421a419f8022 0x45e00881168343 0x22008c0110675 0x1c9c335845300a6) (w 0x1342c5871b1236 0x61c00c801f0006 0x6344db820a8013 0x14e00585e3123a)) (q (w 0x106c13685bd01b1 0xac16582630476 0x14c436819102ae 0xe541d083450752) (w 0x134391870d147e 0x2422c84550166 0x18ac42a81270686 0x1c6c48d80d30bba)))))) (q (q (q (q (q (w 0x5f433580cd0016 0x6400f8001005a 0xc2c587270c76 0x3cc400402b830e) (w 0xd141d487f910da 0xac3fe83950742 0x18ec229800b024e 0x115400f87230e1a)) (q (w 0x1c9c00c800908b2 0xc2c5817d01a6 0x1fc085402b830e 0xac20987010c0e) (w 0x11640be80cd01a6 0x64000804d0012 0x1c9c31d800b003e 0xc2c5871d1176))) (q (q (w 0x90c0984001830e 0x2612188a48007 0xae00580ad1199 0x201203fca5f0e99) (w 0x40c3801f020e 0x41e00a87028003 0x2093c21f0a9d 0x178a000c187009a)) (q (w 0x4c6352804d942e 0x2fe05f84811429 0x2fa0c6c0f3102d 0x1b441540bf8c12) (w 0x22ec056841480db 0x191a056c58b0e3a 0x68e3de889504fa 0x68c22d84570261)))) (q (q (q (w 0x116409841a38016 0xd2c05681a308aa 0x2c00f8019069a 0x1c6c48d8001030e) (w 0x1c7445d84130b16 0x5f435440ad8b16 0x22ac38d891b0263 0x61c00c80ad0002)) (q (w 0x61c00f8066815b 0x68e085841680cf 0x285c2708a150c71 0x22ec005848113fe) (w 0x1c6c48d871d0dca 0x10a403380011156 0x19e0c38019015a 0x2b60c3801f0f79))) (q (q (w 0x16ac20484030309 0x6162ce88b508e6 0x69600a801d0db9 0x248450c81a78342) (w 0x112c13984210f1a 0x108427e8185088a 0x2d402641a9852a 0x105438d891b09de)) (q (w 0xd2c22d86a5069a 0x162c38e88bb0826 0x2c00c84570002 0x6a427e8273030e) (w 0x1b84241801908a6 0x61c2c5871d1176 0xaea026c0ad0002 0x11ec0d4c3ed0812))))) (q (q (q (q (w 0x160421089330a3e 0x1343f888070ff2 0x64229801f015a 0x22ec37087230e1a) (w 0x61c033858b0e3a 0x14840d7404d8002 0x134423a881707da 0x1c342298771089e)) (q (w 0x61c00c858b0e46 0x11ea0d7c80f0842 0x6bc0b4874f0816 0x194c229880f0842) (w 0x1154209834b08b2 0x1b8402687bd0016 0x19c2c5871d1176 0x61c00c801f0002))) (q (q (w 0x2ac05f41af84e6 0x18403281690e06 0x108449380db0e9a 0x1a9432981af0ff2) (w 0xd2c026845508b2 0x105437084130166 0x4005801f0032 0x162c38e86e51176)) (q (w 0x612026c18700ce 0x1204246894b0842 0x20742ce85ab0a0a 0x18621e848308a6) (w 0x2ae1e783d5060d 0x4056827300c1 0x1342c5871d0dca 0x2692030c1870032)))) (q (q (q (w 0x11ca05fc6e51176 0x1bca0d4c4210352 0x1fe446980810216 0x147c05f81b50352) (w 0x22542c0845b1266 0x18440287f1100e 0x120c229800b003e 0x1a7c38e88bb0002)) (q (w 0x162c391870d0e4a 0x134214843d00ce 0xc9a030c1870032 0xa610f82e30052) (w 0x2cc13985010ee1 0x273c1a58157082e 0x6a637288bb036a 0x400580290031))) (q (q (w 0x1c3439386890e3a 0x17540c3858b0e46 0x1d3c52f88168053 0x194c0b4802904e6) (w 0x114c00581a90882 0x10f42c5871d0002 0x6422c804d0852 0x2b40338061030e)) (q (w 0x297c01e87f88353 0xeb409388010212 0x6d43b7834b0cb2 0x5a403f403d887a) (w 0x110401486531002 0x175405681a9007a 0x10f4214806108b2 0x114c005801f009a))))))) (q (q (q (q (q (q (w 0x1a7c38e80010032 0x162c391870d0e4a 0x1b32014c18700ce 0x68400a803d803a) (w 0x21fa026c40307f6 0x62030c85d01e6 0xa438d891b0262 0xa60c3858b0002)) (q (w 0x1c34502822f023d 0x162c38d87231236 0x64229827d104e 0x7c3fe84f70002) (w 0x60148873030e 0x9cc2ea880b1025 0x227c27b84fb147e 0x1ff4000858b0e36))) (q (q (w 0x60c3801f0052 0xf2c1b740198fda 0x34c1c8401f879e 0x1ac27482808053) (w 0x7400d810680cf 0x66142801880ff 0x13740b58513093d 0x60429184ac815b)) (q (w 0xe1c22f410786ba 0x64417411f8706 0x49e38685488033 0x4c600a801d0d55) (w 0xb4406441698342 0x9f43eb80bb0eda 0x162c38e88bb082a 0x5ae00c82850002)))) (q (q (q (w 0x40b582850fdd 0x62418a8a5082d7 0x6be240848e8353 0x16aa0d8c31514a5) (w 0xc44a8899b076a 0x6e62ce83150776 0x24c0dc87310f1d 0x1dcc3c384791152)) (q (w 0x1c7445d84150176 0x20c430a82770b16 0x640b587db0f5e 0x1f0200cc4530002) (w 0x3ec3ef416b81a2 0x413f87ec8373 0x5400d803c837f 0x5162108144807b))) (q (q (w 0x9644af81bd064d 0xac40c0863e8383 0x25c13581c10556 0xf540a285d10906) (w 0x43f6816b079e 0x8f4068811f0bc6 0x1c2c28e40978dbe 0x9ac38b84ad027e)) (q (w 0x257c0e081bd038e 0x190a0e4c23d04b2 0x7240e5c2ab0562 0x174442d8483141e) (w 0x25c1c6841b028a 0x178c2f480d10c4a 0xa4069823d0e0a 0x206c40280bb016e))))) (q (q (q (q (w 0x1a2400380010fda 0x246c393865f0cd6 0x104c01680b30e36 0x162c38e88bb082a) (w 0xb6a04bc019037e 0x3b408c8135061a 0x5ac1e3803d088e 0x3443ce831b08a6)) (q (w 0xc343e8805a839b 0xf429785cf062a 0x174405681cd084e 0x1e7408f880d01e6) (w 0xa43c186df01a2 0x1fb440d88050176 0xd0c04b88e31326 0x22ec20a84130166))) (q (q (w 0x1c0df858b0e3a 0x25e00c84530002 0x2b6210806b1069 0x25c132860d0fd9) (w 0x14c40c440978002 0x1374288849e837f 0x248450c8168839b 0x115c0b541698842)) (q (w 0x5a43c481d588b6 0x10840c284450896 0x43f787d90fc2 0x616005809708a6) (w 0x6120ecc91b0155 0x120c1a3834b04fe 0x19e2108066830b 0x61407ac0f50825)))) (q (q (q (w 0x76e00088f4830b 0x81409b41e5849e 0x4de02d830d0b9e 0x62409b851b0b59) (w 0x23cc0f3c59d0362 0x7a600087e30f46 0x14c43c483150b9d 0x25cc1548189110e)) (q (w 0x167446d876d03d2 0x43d187ef0fc6 0x23ca0f4c27f08a6 0x62429885cf062a) (w 0x1f8c3f4859d12e6 0x176413f87a30fde 0x40c281e503d2 0x9cc04b801908a6))) (q (q (w 0x10c4a881a4830b 0x100428f8035112e 0x29c3a78547047e 0x86c11185050a32) (w 0x3543c685ab0422 0x252c2cb80e30bb2 0x10841f682a9101e 0x113c23b84791152)) (q (w 0x114c3f880bb0ee2 0x1c6c3938689000e 0x105420987230e1a 0x6142c5871d1176) (w 0xd604b859d0032 0x1f82053c0a511a5 0x7c42a440a5814a 0x18fc17282111276)))))) (q (q (q (q (q (w 0x122412c82ab0562 0x1f04217866f090a 0x1f0206ac23d03b2 0x246c389842f0156) (w 0x3562ec80d48157 0xaa40a285eb1151 0x294055848904b2 0x25c22980010dc2)) (q (w 0x3ec059871b0cbe 0x104c01486df023e 0x1c7445d8415000e 0x1c9c01a823d01a2) (w 0x6c404940ab8b16 0x18043ca81d99152 0x29c06880ab0f7e 0x22ec209845301f6))) (q (q (w 0x25c0c2858b0e3a 0x51446940a7806a 0x35403740ab8fae 0x3443bc811f0dc2) (w 0x2ec05b86df0bc6 0x29c055802901a6 0x19ac00384530002 0x1c3438d87270cbe)) (q (w 0x104c01680b30e46 0x162c38e88bb082a 0x1be01a8019030a 0x125a053c0d10f15) (w 0x2004451856f09ba 0x162055c483015e 0x415f87cf0446 0x147c2e741e58bb2)))) (q (q (q (w 0xfb4282819d0a8e 0x22a423c85ab0366 0x6c409b41e98b3a 0x14ec0f6c51b03d7) (w 0x11fc087893283df 0x4dc0eb81210ade 0x7bc46381b30836 0x17640f4853b0686)) (q (w 0x43e229831b0f4e 0xd1408781d50f15 0x6e40a287f90156 0x1c04b80010fae) (w 0x1c8c386871b1236 0x104c01683430166 0x162c38e88bb082a 0x1bc01a8019030a))) (q (q (w 0x48622781d88157 0x43d1876d0f12 0xac431f413788a6 0x106c08381c90556) (w 0x1a2400085d903ca 0x1c6c48d888d0cbe 0x1c8c38687250d3e 0xa42f187050176)) (q (w 0x188c2fb872701a2 0x2dc2c580d30bba 0xc44a88230820f 0x146402d83150776) (w 0x1f416382d70f92 0x22a423c84370b56 0x662018c59d089e 0x1dfc4b981cd0552))))) (q (q (q (q (w 0x1d4c09b81070062 0x2dc36f80d1023e 0xa4069823d0176 0xd403784830156) (w 0x1c04b84530b3a 0xb41a187270cbe 0x1c7445d84150826 0x182018c0190b16)) (q (w 0x178c22986e101aa 0x105405b8413005a 0x40443f40359176 0xd44348753020e) (w 0x1b7c0688785023e 0xa406980bb016e 0xb4018881d100e 0x22ec38684150826))) (q (q (w 0x1c6c391866b0cbe 0x1c2c587270e3a 0x61404b801908a6 0xc604988a8805b) (w 0x1fe420986b70f59 0x28d201ac48311a6 0x145c116803509d2 0x1e9c057880102ea)) (q (w 0x147c2c080010fae 0x31c370807a806b 0x1fa2037c79901ca 0xd8c007407b84ee) (w 0x17ac047834b060e 0x115c071807b01e6 0x105420980bb00de 0x1c7438d88bb1236)))) (q (q (q (w 0x244428f80350b16 0x99400087a51266 0x614016800b0b02 0x76a01ac453012e) (w 0x1e22037c02d04ca 0x1db203dc37104ee 0x38c13b807d814a 0x104c03780bb00f6)) (q (w 0x161448a871d1176 0x400580350bb2 0xb404b801908a6 0xd613b87ee8033) (w 0x66000802d0032 0x1aaa016c1a91151 0x11d406d81a100ca 0x54355406f8842))) (q (q (w 0x6c40c4407b8036 0x25e0008614811f 0x1e2401688b503d5 0x9fc052c7a30fda) (w 0x6421e84530002 0x2ac06881da8157 0x2be14287f28157 0x31e06881b10f15)) (q (w 0x356220842902d5 0xd1c469810f0285 0x116c00f878b0686 0xc6c3fa876f01aa) (w 0x1c34392869f1236 0x2bc2c5871b0e46 0x10843fc80010fae 0x10f4229880508ee)))))))) (q (q (q (q (q (q (q (w 0x31c01880ab0032 0x6421e8453100a 0x672057c0ab0f4e 0x31e2ce85cd0622) (w 0x2bc3f88581100a 0x10f422980ab0f4e 0x8b402d40ab8032 0x3342f140af844e)) (q (w 0xa412e8417005e 0x1c9c32f80d3047a 0x105a06ac71d1176 0x117c1d386df0722) (w 0x1b42071c4290f82 0x38c09586d701aa 0x35638e88bb01a6 0x38e48883110061))) (q (q (w 0x1e0a072c0011179 0x1dc43b58581018e 0x1bec4a28546818f 0x1c436983d50436) (w 0xd1c22181b50bb2 0x10a421e83a70b2e 0x203c051880f1036 0x11dc23c842107da)) (q (w 0x1a7c005843d08a6 0x162c391870d0e4a 0x28ba038c01901ca 0x38c3f640a38842) (w 0x1c413b85810f46 0x6421e84530002 0x6421e8453018e 0x31e4e587c080e3)))) (q (q (q (w 0x1fb43ec83710f11 0x1a9406785e281c7 0x90401780c708b6 0x246c4c082610ad2) (w 0x162c393871b0cbe 0x110407282b31042 0x10a400580710176 0x208a038c0ab0032)) (q (w 0x34406a40c7850a 0x162c13280070032 0x59a080c0ab00e2 0x1a8c31587130912) (w 0xadc06685ed0bba 0x96c20b802f055e 0x22ec08080bb11b2 0x1c9c38e871b0cbe))) (q (q (w 0x162c069823d000e 0x4055807104ca 0xd2038c0190852 0x1c401ac81d0002) (w 0x406068879e8157 0x41e000827f0fdd 0xa14418410f80e2 0x197c06880d51302)) (q (w 0x201c2c5823d0e4e 0x1fbc42680ab021e 0x66000801900e2 0x2272015c0bd0055) (w 0x37c38940718a2e 0x622055c5ed0912 0x11b44cd40d583fa 0x3b408b40df88d6))))) (q (q (q (q (w 0x96c3a380aa821f 0x27d2055c41704ba 0x14c402d897f0496 0x1f8c0ba819f0a3e) (w 0x16043d1843700e2 0x105412486b480e3 0x4de0748116823f 0x79a0a1c35d101d)) (q (w 0x1f8437087e30a22 0x111422588c702d2 0x11a40d880a50312 0x9fc3d187ed0f12) (w 0x3442c5871d1176 0x20e2052c00103b6 0x105420e80b3028a 0x1c7438d88bb111a))) (q (q (w 0x405287d70b16 0xb40f540a58032 0x1fb43c488b508d2 0x180c0d141698f46) (w 0x5ae220843f06b6 0x76c068827f02d1 0x5a6052843d0002 0x1fe40b580310edd)) (q (w 0x11dc0d8841d0842 0x1c6c23488bb111a 0x34c2c5878b0e3a 0x20140ed80d1019a) (w 0x29421e81690f4e 0x242052c0190016 0x9740558169805e 0x190a0c2c417082a)))) (q (q (q (w 0x6a0ccc95f0556 0x74c045811b089a 0x3b4198805b031e 0x173c1f4814101d6) (w 0xc2447581b1026a 0x1f6c3c4876d08d2 0xd74063408b8f46 0x2234045841d028a)) (q (w 0x22f42c5871b01a2 0x6400080b30176 0x2ac491408b814a 0x105420b802f0386) (w 0x197c45d88d904b6 0x1c9c38e871b019a 0x39411e858b01a6 0x2c05280010116))) (q (q (w 0xca410c82e08117 0x1d2a072c13b0e2e 0x4fa075c7e10c82 0xd74075409b8136) (w 0x176428f85490446 0x14140f087e9033e 0x1db4227889d00e2 0x4d63d187d90fda)) (q (w 0x3920a0c35d0eed 0x50a072c61d0396 0x409a814504ee 0x1c8c386871b1236) (w 0x4d605d80b30b16 0x1db4090c4690241 0x50e3d187ed0f12 0xc20c7c145048d)))))) (q (q (q (q (q (w 0x1e4c23481b10f76 0x5140c7835d089e 0x34405980010286 0x1c6c446841d026a) (w 0x2ec00c808b0b16 0x50c0a28141014a 0x2cc05d813501a2 0x1c6c446841d0002)) (q (w 0x29404580190b16 0x190c107809e826b 0x26c402e83c907a6 0x178c04885f90d4a) (w 0x98401785e10bd2 0xacc21f816b047e 0x1db43a580cb1302 0xe9c024800b01c6))) (q (q (w 0x4c204fc417082a 0x10844b881318036 0xd7403e87e108ca 0x17643ae81b5084e) (w 0x1c444e87e90a0a 0x1c8c386891b0016 0x105c20a83a7087a 0x1fb438e88bb026a)) (q (w 0x1c6c446841d0002 0x1c604580190b16 0x1a4205842106f5 0x4e40b5809f0fc2) (w 0x38c065807101f6 0x197c00580010fb2 0x1241ac87270c0a 0x22ec20b8343082a)))) (q (q (q (w 0x223420e81350e3a 0x22c00c858b0e36 0x6c0d24071814a 0x25c4230827700fb) (w 0x27e210883308ee 0x183404f8277101d 0x1c41ae8415087a 0x6438d888d083a)) (q (w 0x162c38e88bb026a 0xbc158892280e3 0x33446c825b0156 0x105420b8071047a) (w 0x223420e8049026a 0x1c7438d865f1176 0x2c045858b0e4e 0x1c600c8001014a))) (q (q (w 0x41a045c34d1271 0x5143f7409f80e2 0x29603880b30002 0x1074052835d10b9) (w 0x642c5871b111a 0x88c3fb40a580e2 0xd603880348157 0xd411e80cd0309)) (q (w 0x22ec393865f109a 0x223420e80490e3a 0x27c403858b0e36 0xd74052801900e2) (w 0x162c38d888d083a 0x17b407b40198032 0xd605c80b50216 0xdca038c4210359))))) (q (q (q (q (w 0x27e1a484170046 0x1fa2052c44f026d 0x1db409e884f01e6 0x1d2c03286ab014a) (w 0x1084320807101b6 0xd244d040658f46 0xd41d181b48173 0x2e420b841306de)) (q (w 0x22ec3f680650fc2 0x1614392869f0e3a 0x115422987dd0baa 0x6422e878908b2) (w 0x28a448a40658002 0x34c03280b301ae 0x23d417480cd0836 0x6404b85d508a6))) (q (q (w 0x12944fc40658002 0x107444f82e90b8a 0x17542c2871b111a 0x19447a80d78032) (w 0xdca032c0970002 0x1c9434f835f008a 0x3ce1f9874e81c7 0x27a032c27f00c9)) (q (w 0x1c9434f871d1176 0x105c01a87de813f 0x1c7445d80b9013e 0x642ea8585019a) (w 0xdda07bc0d3012e 0x16540da41078746 0xdd209ac36112ca 0x1fa0a0c0451486)))) (q (q (q (w 0x110a0a1c46308ce 0x1d34369884f027a 0x102420586511002 0x245420b847b074e) (w 0x1fe421081450166 0x115422c841b01ee 0x76c17480d708a6 0x22ec03287f50fae)) (q (w 0x25c2ea85850e3a 0x105a032c0190002 0x1c7407188bb0056 0x6422e80650b0a) (w 0x12b4023802a812f 0x1a5c45d891b082e 0xd741f6836f0d32 0x19404b85bb08f2))) (q (q (w 0x10f400c845d08a6 0x10844c5409781ea 0x174c0c640f5901e 0x104c45d871d0b0a) (w 0x9dc407845301ea 0x11e204bc019012e 0x28943f440f587fe 0x22f42ea807b01ea)) (q (w 0xe8c2fc837700b2 0x3c2f0837f073e 0x1bc3f080e30722 0x1db409b811701da) (w 0x2dc05d80bd087a 0x1a7c20b84130166 0x162c38e87251176 0x25c3ee87a30f12))))))) (q (q (q (q (q (q (w 0x117422980650002 0x3e00c845908aa 0x16f41ba854907f1 0x4341938045027a) (w 0x39c0e381bd038a 0x8fc0b380b90132 0x1c344c082610482 0x1a2432f861f0d3e)) (q (w 0x161439387250e46 0x19400085d50566 0x193c357841108ba 0xe5431886510c32) (w 0x6422c8455074e 0x1ee1a38349066a 0x80404bc9a7064d 0x2aa071c9b114ba))) (q (q (w 0x28c40b874f027a 0x175403d880f00ce 0x9dc1a1845300ca 0xe9c22c81b5087a) (w 0x64007833508aa 0x1cc07988168147 0x5bc1ba8041039a 0x10c36e804500c6)) (q (w 0xda405c80991296 0xcd41a1845908aa 0x1c9434f80b7001e 0x2ec3b880a50b0a) (w 0x2454059845300ca 0x206c45e85d50146 0x6422e878d0002 0x203a020c2770f56)))) (q (q (q (w 0x2cc0208043828a 0x22f42ea80a3122a 0x10600c800104ee 0xd3a022c5270a91) (w 0x159c11f802f01c6 0x197c44f898104c2 0x1614393871b0d12 0x1942ea807b0566)) (q (w 0x192c34686530822 0x6422a8459074e 0xe9c0da4063866a 0xe9c03181b480e7) (w 0xcd400c845908aa 0x2e404c814080c7 0x45c076806f0fc2 0x2ec3b6844f014a))) (q (q (w 0x18c20a80b3016e 0x22ec34f87ed117a 0x1e242c5871d0e4a 0x3c19a80410f46) (w 0x114c22e845508b2 0x3e03280190002 0x3944498059020d 0x51440788bd05de)) (q (w 0x17a42f185ed0bf2 0x2f402488cd0bc2 0x105c20e80b3016e 0x22ec446889f0d3e) (w 0x1c7438d87250d12 0x6400085850e4e 0x9dc005800f00ca 0x1662ea88bc8083))))) (q (q (q (q (w 0x10600c80010082 0xcd420c82b30c15 0x1374288810480df 0x19c415407b9446) (w 0x3c35f40a39046 0x174c03d8816814b 0x641b4894b014a 0x206c0208343087a)) (q (w 0x18cc35240ab84ee 0x120421f80c50306 0xd8409a8a2b007e 0x1241be84e31022) (w 0x246c44f841d06b2 0x174c2c2871b111a 0x42108067102e 0xcd41a1800f0032))) (q (q (w 0x203c0358041074e 0x392020c2770156 0x10a055c5e30bd2 0x245438d80b30492) (w 0x10413b800f0b0a 0x10600c800100b2 0x2f401580ab01d5 0x1f7420b80b3016e)) (q (w 0x134409a87e88087 0x6402183a700de 0x197c34487dd00ca 0x227c38e88bb0e4e) (w 0x1c6c446841d0092 0x1f8421e800f0b16 0x22f40208001014a 0x9d43ed40438002)))) (q (q (q (w 0x17a412480eb01ca 0x2dc05e802b0bc6 0x19402184150166 0x1c9c34487d90fba) (w 0x1074024871d1176 0x1042c5871b111a 0x402c800f0002 0xe8c1b7400f8032)) (q (w 0x3342f680b9072a 0x1c069835d013e 0x162c392869f04ca 0x6422c8455001e) (w 0x234404d898c8083 0x662021c2e9133a 0x2fc02cc1c10562 0x18942fb805d0086))) (q (q (w 0x17742f483a3075e 0x105c05e81b50bc6 0x18143448265000e 0x1c6c44f871d1176) (w 0x197c4c082e90cd6 0x18c11e858b0e4e 0x33422c845501a2 0x400c80d30082)) (q (w 0x31a031c00f00ca 0x24e2037c0b3028a 0x105c12e83a7005e 0x104066806300de) (w 0x34c11e845508b2 0x22ec32f8265000e 0x642c587270e3a 0x105a031c00f00ca)))))) (q (q (q (q (q (w 0xbd4449409b80de 0x70c2f685e30c7e 0x974052c2f7005e 0x26c20883a70c16) (w 0x107406b80cd0bf6 0x1c069823d00c6 0x1c7445d865f04ca 0x34438d889f111a)) (q (w 0x19400c858b0e4e 0xe9c0524063801e 0x8f420b825d04b6 0x16204dc265000e) (w 0x1c11e82e90086 0xa14051404384ca 0xe841d4804310da 0xe5402e834b0756))) (q (q (w 0x422a84590172 0x227c302865f0d12 0x344391870d0e36 0xd0c00c87270cd6) (w 0x17a401480bb0826 0x17742fb85e30c4a 0x99400380d3017a 0x22ec0318415016e)) (q (w 0x194007858b0e3a 0x35c1ae806e8087 0x18c20a8043083a 0x1c6c446871d1176) (w 0x1f82021c00f0b16 0x114c21e8041010a 0x21c2020c0430002 0xd2c1d083a9025a)))) (q (q (q (w 0x2e41ca87ed073e 0xd0c05b80bb0052 0x11640208413082a 0x93c000845308aa) (w 0x22ec132800701a6 0x162c391870d0e3a 0x10c00780650032 0x1c453086aa8053)) (q (w 0xb4408c80e90842 0x2cc05d876d0fda 0x10f42fd809b0fc2 0x1c7445d865f01a6) (w 0x1c6c446841d113e 0xa406b87db019a 0x162c39380d10f12 0x400780650032))) (q (q (w 0x78400b40418086 0x304227897114c2 0x1fb416884210c82 0xd743b687e1002f) (w 0x10420a80b30176 0xa420e80d70fb6 0x1c7445d80010086 0x1942c5871b111a)) (q (w 0xe8c1ca4029801e 0x2e404f836f0bda 0x1d4a020c7250d3e 0x9741d3802f0912) (w 0x13443f44043882e 0x10c03780598fc2 0x34c000843d0082 0x22ec32f8265000e))))) (q (q (q (q (w 0x116422a85d30baa 0x33438e85b70cde 0x8f401480190836 0x194007858b0e4e) (w 0x1db400b806c8083 0x2cc05d806f0fc2 0x10420984150172 0x114c22a8459019a)) (q (w 0x99400380d30002 0x1942c5871d1176 0xa42e985d5001e 0x1062fd80178032) (w 0x16e431f81811275 0x70c33780090bc6 0x97412d8043005e 0x1c11e806f082e))) (q (q (w 0x10402c88bb04ca 0x1c740698001087a 0x1754393866b0cbe 0x1c6c00c80290ba6) (w 0x3c03280cd0b16 0x1fa408487e08013 0xd74037876d0fda 0x107400484150176)) (q (w 0xa42ea85d3002e 0x1c7438d88bb111a 0x400c80650b16 0x413f87e48013) (w 0x1c6a007c0090ffa 0x23ec11e858b0f6e 0x60008009001e 0x1b1c378873f007d)))) (q (q (q (w 0x1e4437940098d8a 0x119c399400f8ff6 0x661a581b4802f 0x11e2014c46701e9) (w 0x11a43d985ab076a 0x14cc2af40418b3a 0x10e0c485a9044e 0x1e6a02ec46b0e65)) (q (w 0x115401a406381a2 0x144426e849880cb 0x1be28d805a80db 0x2163d989770b55) (w 0x1b8400f802313ed 0x1a7c35d841d06e6 0x34c37186e9111a 0xd7445b8491019a))) (q (q (w 0x7fa00fc3470902 0xd743d6836f0a3e 0x26e50f89ec8047 0x104a04fc9070825) (w 0x61c45840a3854a 0x254439940a58002 0x9e01384168157 0x2fe2348a6f0315)) (q (w 0x1b1c378873f0b8d 0x1164294841d0d8a 0x9e440e40c586c2 0x10e1ff8042818f) (w 0x12040118505013d 0x1a7435a891b068e 0x172011c6e10d72 0xd9400d405d88da))))))))) (q (q (q (q (q (q (q (q (w 0x35e20f8a0a813f 0x1fe222844b00fd 0x19bc20b82550921 0x25a071c8bb0dca) (w 0x26c40b2858d05da 0x1ce435e865f04c2 0x25e20b890f0d06 0x112072c0011101)) (q (w 0x2c435a40458422 0x512058c4171212 0x15bc24d40e78166 0x3ae2b2853881d3) (w 0x1024056807500cd 0x3ce18685f480eb 0x11e407683ff0e65 0x3b640687cd022e))) (q (q (w 0x28ea07ac4610e65 0xb7419240f7883e 0x39614480e4820f 0x1eb2086c469098d) (w 0xd8c0fc41178a42 0x4b61ed82028233 0x1a74448802506e5 0x1ae415882ab0cd6)) (q (w 0x241420b83330d7a 0x16544d14025847a 0x33401280b908aa 0xba41ae80c501a6) (w 0x2440178416826f 0xbe47c88bb04ba 0xe520a0c5f3064d 0x151a0b5c39107e2)))) (q (q (q (w 0xeb41d1836f0d36 0xe4405c83950826 0x2dc1ae852101a6 0x22ec22a8459014a) (w 0x10541a281b482df 0x116445d816f082e 0x5ac012416f88aa 0x34c20d80b906de)) (q (w 0x11540b78699019a 0x28aa012c0a508b2 0x5ae174835d125e 0x96c12e82b102cd) (w 0x105c00c841482cf 0x6647c88bb1302 0x1cca045c34b0115 0x2c404b410f821e))) (q (q (w 0x90404585690ace 0x18fc2838044812f 0x1d1c2f685e3072a 0x1af415882ab0cbe) (w 0x11604584170666 0x1ce20b80730829 0x25c00c87090089 0x11621e819c8033)) (q (w 0x22e484856904bd 0x1aec4538a290829 0x11142258732812f 0x5be0c388a08163) (w 0x246c441811710f5 0x1e6c34b812101da 0x20641f680d106de 0x113c13b834708f2))))) (q (q (q (q (w 0x2ec073878110b2 0x114c00087cd0166 0x240404541178836 0xfb41b7408b882e) (w 0x113c0888479114e 0x1ae4159869d0f02 0x1cca0c0c4170666 0x25c423b8a19088a)) (q (w 0xd1c0c1c859114e 0x8f4068879b0302 0x106c08b82771032 0x407280a502de) (w 0x229c4b8411788a6 0x175c0b5418590b2 0xe540a586c082d7 0x12041ae80c5083a))) (q (q (w 0x3b42318733073e 0xe440b5887b0052 0x34417480d30f36 0x220c13b8819047a) (w 0x113c0598117108a 0x216405d878101ca 0x52e00080a501ce 0x1e6c0c5c0d111f9)) (q (w 0x22820c6c7cd0242 0x2ec3c0818d0296 0x407280a5030e 0x17a450786428297) (w 0x58c0b282ab0cd6 0x105c48283330d7a 0x118c3994163847a 0x61408881659432)))) (q (q (q (w 0x58c1a38859114e 0x19c48f4163908a 0x21642f6841d1126 0xd2c1a6888d113e) (w 0xccc32a8343068e 0x58c3c082b31302 0xba406980cd0f36 0x9dc40c823d01a2)) (q (w 0x211407280a51106 0x19e0a58001022e 0x1f34018c44f0061 0x25a08bc4690362) (w 0x2604199865d068e 0x11a408b87810566 0x206411e80d10f36 0x394052806704ee))) (q (q (w 0x2062033c14b0002 0x19c450409781a2 0x27f2033c001030e 0x45e0148a23080a) (w 0x920a5c00111f9 0x3b4441887b0bae 0x1e0442c844f031a 0x211405980bb01ce)) (q (w 0x52c068879b08a6 0x405280e500ce 0x7ac2ce8574804b 0x10f422c807b1106) (w 0x1aec51e84150172 0x17a431781670cba 0x6041a181830692 0x34c066879b004a)))))) (q (q (q (q (q (w 0x106c0a5823d01a2 0x2114052818708a6 0x39403388650f9a 0x15cc03640258002) (w 0x168405741639446 0x144408b8a230ac6 0x2162057c7cd09ba 0x940a580e702d6)) (q (w 0x6140b240258002 0x39e42c88a70306 0x21ec2eb8025026d 0x1e6c0738845015e) (w 0x19c432814b01a2 0x9600080e5014a 0x1e0405d814d1301 0x7aa0b2c43d089e))) (q (q (w 0x11a445485ab03be 0x2bc01288830b3a 0x8f4068879b02ca 0x21943e680a50296) (w 0x228400080e500ce 0x2aa012c001030e 0x17342e785710a6a 0x16bc28c8093062a)) (q (w 0x19e2ce87cd0b56 0x24c02d851b118d 0x172052c1b101e6 0x167403385ab0a32) (w 0xffc202801080cf 0x58c3a4807b0b3e 0x5a4130407b9446 0x2ae47c88bb121e)))) (q (q (q (w 0x14641a881050b55 0x104c1f881b481cb 0x3ce35a869706de 0x10720a5c42308f5) (w 0x14841ae897501d6 0x38c2c980a281d7 0x8ca051c8bb0dca 0x28dc05186990dde)) (q (w 0x1f2071c3470902 0x24ca0b3c4450896 0x10743d684530a3e 0xd1c05186c10dde) (w 0x5a61ae857d0902 0x28e24083470145 0x5ae0a7806d0f91 0x15aa0b7c58302dd))) (q (q (w 0x97432a81819236 0x60e11e815f1392 0x10720c6c15d05a5 0x223c446891b01fa) (w 0x63e481841481fb 0x9620ccc5050e31 0x26ec178818d09e6 0x8f4335863b0cbe)) (q (w 0x14c35d80268343 0x9740c881930cba 0x18dc4dd82f1031a 0x8f4005802f0cc6) (w 0x334013c18302fa 0xd74201882280a7 0x1b24231841d1336 0x114c06881a10f1e))))) (q (q (q (q (w 0x108c23b814708fa 0x2dc2ee86710f0e 0x2c06980bb017a 0x60e0b782870fb6) (w 0x11dc0a384631335 0x1054154843d010e 0x195435a878f04b6 0x9c1ae80fd01a2)) (q (w 0x34c0c18423019a 0x5bc11e82870fb6 0x21e0af88b6804f 0x9c14382791011) (w 0x1b8c31d8180804f 0x12040af848f0dd6 0x1da42828181847a 0x57c045418382be))) (q (q (w 0x223c001408b868e 0x9640f186550c7e 0x178c46382a90126 0x60406985050a12) (w 0x8f40be848102be 0x139440488251056 0x10942c8827909be 0x1e1a0c9c57d0f5e)) (q (w 0xf9448841a18176 0x2920d1c59d0b96 0x1464068878f01be 0x20242d58169104a) (w 0x208c2ce82790342 0x1f6c05e80b70326 0x1ebc05d877302de 0x20240c18824814b)))) (q (q (q (w 0x10942c8827909be 0x231a06fc57d0b3a 0x1ae415486e70332 0x20944a4896d0116) (w 0x364404408b9046 0x17242e6851f02ea 0x223448d841d08a6 0x146c21e84150d6a)) (q (w 0x16743d788c70b5e 0x246c513817682d3 0x96c32a888f111a 0xaa413c8809047a) (w 0x208c045835d02d2 0x20c42be80a501be 0x5bc01382870fb6 0x234c1ab40278016))) (q (q (w 0x1fca045c3690ff6 0x9e01382870506 0x69a052c5691211 0x11dc23d8a19088a) (w 0x5a6222813081bf 0x11da0b7c3350171 0x25c40a18a1900fe 0x197c373871482ef)) (q (w 0x9820c1c6bd0d72 0x137c4b041938cbe 0x47e21e811e8333 0x6862318a470e6d) (w 0x9e0138287104d 0x22820d2c18d04b9 0x16442c188a70986 0x16420d3c027095e))))))) (q (q (q (q (q (q (w 0x10943f041ad8846 0x160c25b88a0836b 0xd4c0eb81728373 0x14444b984970932) (w 0x12f4261882b1046 0x160c45082890506 0x20942b7856d095e 0x69c14380270372)) (q (w 0x2f40a68746804f 0x69e2198732829b 0x1ccc19881fb0761 0x167c2d0808300b6) (w 0x3042d785190a36 0x16e3e682d1089e 0x2f41a680a50299 0x125c061849a814b))) (q (q (w 0x30e13a80968183 0xd4400883fd0ac5 0x126424b859f0336 0x1e2406887d88023) (w 0x133415387be829b 0x12bc0a781550f46 0x3040108090829f 0xd0c35d80d3019a)) (q (w 0x8f412d83330cba 0x86241824f102e 0x25cc50085730021 0x33401740118a22) (w 0x6e611e80bb0123 0x199c2ef86f10ad5 0x1e6a0dec23d02be 0x20640e1c0d101ce)))) (q (q (q (w 0x17920e3c275038b 0x18d4284891b0006 0xcc4103894313a6 0x57c0de89bb05ba) (w 0x5f413e88030902 0x71a001c2751032 0x227c01f41c7804e 0x443f1403f9236)) (q (w 0xa143f087a30fd2 0x12e42598001095e 0x460e380010982 0x162029c0d300a5) (w 0x1aec20a843d050a 0x233c05d825b0cba 0xb4415488bd047a 0x425c84c10022))) (q (q (w 0x42608615038e 0x15cc4a04011838e 0x144446f8973087a 0x2ec17881a480b3) (w 0x16c33587811376 0x21bc29084ad0dea 0x33406980c30f36 0x219432a823d02fa)) (q (w 0x206407e86e313de 0x16e261835d04ea 0x45422a80dd0861 0x1e0424e83950cc6) (w 0xd0c1a280c51276 0x20c05980bb0722 0xcc420a841305ba 0x66c21e85730b26))))) (q (q (q (q (w 0x144450088df12e6 0x27bc432805b10f6 0x3f406986b50dc6 0x30c40c879b02fa) (w 0x1f34437835d04ea 0x15c504405b8986 0x25cc11a88650ec2 0xefc02e40838b3a)) (q (w 0xb3c46388a903d6 0x20c43d800310ca 0x1e6c1848331040e 0xd7413a881901a2) (w 0x16c44184c30f9a 0x9c008800b1142 0xc13e88028007 0x114c0d84003804e))) (q (q (w 0x223407e841d1106 0x96c06886550f36 0x130c13a8819047a 0x228440180bb06ba) (w 0xb4416581790f02 0x1f3400880030552 0x12fc0004003804e 0x1c52001c0110006)) (q (w 0x22ec37284151216 0x10243cb401191f2 0x61c0a787c880b7 0x6c358408389a6) (w 0x2061c01d002a 0x12e443140dd8966 0x53e2678086822b 0x21920bcc46707b9)))) (q (q (q (w 0x12ec43d419b896a 0x208c4608074834b 0x20b400084c10fb6 0x20aa0d8c003004e) (w 0x20b400081b10972 0x425f8003004e 0xe0018027105a 0x15440cf8181101d)) (q (w 0x217446385050a2e 0x12bc27287bb10a2 0x6c620f885c804f 0x71e2bf88a70b21) (w 0x119c23185150da9 0x15b43cf80610b5a 0x20740d8859101a2 0x108c50540618a76))) (q (q (w 0x9c0e380610393 0x201c27280d6804f 0x26ea013c0270ff2 0x60a030c2e9037a) (w 0x203a06bc415096e 0x1dc20e3c85100c2 0x12dc0c081d38212 0x141421e80d70176)) (q (w 0x26ea06bc5ad0b5e 0xba44c081d59172 0x35c4088601047a 0x13940d6856d0b5e) (w 0x9c0018279038e 0x13942bf8960804f 0x1fc1ef80f681af 0x15b42d685af001a)))))) (q (q (q (q (q (w 0x13940d6841f0812 0x67a006c0270ff2 0x9e04982d70a62 0x1b9c0d7c4b7035d) (w 0x9843b4865b0a0a 0x177c0c841d982be 0x96419c865b0426 0x5f40de80bd01a6)) (q (w 0x21dc40e81d9047a 0xc2c88a0b0ada 0x6c425b815f000e 0x6460d6857d10d2) (w 0x2ec3c981210eed 0x203c2ce81d901a2 0x13943dd885110ba 0x74a0c8c2a90322))) (q (q (w 0xc0ec80bb00c2 0x198c0dc87788363 0xba406989bb0212 0x6b42b681b11022) (w 0x1c0c881c709ca 0x34154800304f2 0x35e06b87f8801b 0x29c2688a1900fd)) (q (w 0x1fe406b87f1083e 0x69c2e6400d801a 0x14540cf81750a5e 0x1f3446385af0a2e) (w 0x1e9206bc5810b3a 0x23fc065879b00ba 0xac415587810142 0x105202ec86f0566)))) (q (q (q (w 0x1b9c35d81af1216 0x174130865b0cba 0x242431b834d0246 0x12dc0af80030022) (w 0x4243c080bb0902 0x76202ec88310b2 0xaa401387810176 0x1f34441859d00ba)) (q (w 0x17600688651006 0x46421f859501c1 0xacc09c841d0196 0x4243cd878108ba) (w 0x1b041a6834b01ce 0x211443780111212 0x12dc0af800310b2 0x4243c040cb8902))) (q (q (w 0x216406580e18176 0x105421e84d08197 0x2164130865d0d76 0x17406582a902be) (w 0x384006880310ca 0x71400688591006 0xe144b9400d801a 0x1364288856d0ade)) (q (w 0x33416f800480bb 0x57433589bb141e 0x10540c786bd02b2 0x1740d64005847a) (w 0x32e006805d89b2 0x10dc2c084c50161 0xe040e7849881c3 0x8dc45383d88247))))) (q (q (q (q (w 0x25cc12681d107ca 0x7f407081230ae6 0x144402d84090ab2 0xc18d885909b6) (w 0x32c0e2800d0196 0x28644b88168801b 0x1f64068878909a2 0x139420f85910afe)) (q (w 0x3600687eb0fc2 0x15a4120823f13cd 0x3864ee87788197 0x4ac02b83a307f1) (w 0xd741ab837306de 0x2041c886b30dae 0x3fe0a380fe8247 0x15b42d7843d0045))) (q (q (w 0x8e26784230b22 0x38621e844f01c1 0x3842d9855508f9 0x21c05d80230846) (w 0x1a640914023899e 0x2ec01182a90e52 0x14ec2678087068e 0x8e0068279000e)) (q (w 0x2612043c57d0f61 0x1b1c4c0841d0c02 0x26ec07e86690caa 0xba421184c306ba) (w 0x204411e808710d2 0x3400182790046 0x17744d6848c8047 0x34c06684410dca)))) (q (q (q (w 0x3c29687df0dde 0x12040be815b02c2 0x9e43f8808b003e 0x1fd43fd88d3099e) (w 0xda429d80230ffa 0x4c2007c05d001a 0x114c0a5401f8b3e 0x1b041b7841d07da)) (q (w 0x12d41ae80a30d32 0x1f8a011c7d7068e 0x34007802300ba 0x1074151836e801f) (w 0x1b8c374888d0d3e 0x1e04227835d13de 0x133c1a3814f0176 0x1cbc29584a68047))) (q (q (w 0x12641a184af0102 0x5241308157093a 0x1ae432f891b0d3a 0xacc20a86bd0d6a) (w 0x220c2b487810176 0x15cc21e8165089e 0x21bc4b988df118e 0x21942888003108a)) (q (w 0x6dc20a405d8046 0x197444686bb083a 0xd0c1a2808d0caa 0x22e3ab872e810f) (w 0x1c7c35e80510cbe 0x21e0018087082e 0x45c01483c50e65 0x5cc00980371132)))))))) (q (q (q (q (w 0x288c2cf85111332 0x3b43cd4013889e 0xd7420e845308ba 0x1b5c09583f88053) (w 0xe4402b83a30d66 0x104c040837306de 0x1b0436288bb0d3a 0x2cc00983430052)) (q (w 0xe04257835d010e 0x288c0f188830ae6 0x113c16b8093086e 0x2114437853b01f6) (w 0x8c43285110f9a 0x200c3f5805d0552 0x279a009c00d001e 0x57448d84c306ba))) (q (q (w 0x8fc3b486b502b2 0x169c20a85690482 0x2114437843d02ca 0x8c43285110006) (w 0x154424402980ba 0x90411f84ab0e3e 0xccc1ae86ef0ad2 0x12641a184af121e)) (q (w 0xb640dd81d71332 0xa451185730b42 0xc422886f0636 0xaa401188650a22) (w 0x200c3c080bb00ba 0x3400787eb0026 0x213443b8878801b 0x14140d7400f90fe)))) (q (q (q (w 0x984155800f118e 0x1ae4373863b02be 0x105435e865f0eae 0x3c25b80a4801f) (w 0x3e0af818f0482 0x205a009c5090671 0xaa40c9402384f2 0x57c20a800f0d7a)) (q (w 0xa63848548801f 0x21fc2648181018d 0x16cc2d785050b3a 0x15e0308022806f) (w 0x5f40c080d30025 0x4e3b8823d037a 0x167445482a903b1 0xda030c87f00bb))) (w 0x81889e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,991336),(1,2072640),(2,262471096057614736695199342612),(3,1491011),(4,103670111970456603439382566),(5,67),(6,1139543208956854392),(7,5132043879027619574321217890754580),(8,1032518464258541976166102016020),(9,16626320736589750312000972996317993913821144719364),(10,119860593524869),(11,9150589483137300160632),(12,95792573233500768411877307777189289287049259524440070),(13,119860593524871),(14,119860593524883),(15,9335183018066892357672),(16,23112671045538816307158219392986663240011006517268),(17,136905304703030),(18,136350784110696),(19,77078356138405333248000157),(20,125733008115371542095659056),(21,243223518949580806),(22,631425893485965129097560735903),(23,8458012414493703604840307800293382),(24,1148557004878659741),(26,6896281735733605406964057800613894),(27,5132066196407103327651742980939817),(28,911162558709727164256689332265),(30,138553096519884),(31,124826313813712613996740646),(32,9408979020254294016159),(33,626470505813427430125217325218),(34,9335178506218914463837),(37,8818588621107931717828),(38,138553096544457),(41,314468810349953434242391547924),(43,616566679799273708060437553193),(44,12544925513334942113980),(45,1139543212245459120),(46,77078356043781353836453908),(47,3300654586387531112788223635154066083208544260),(48,5132043907438298762560472730640404),(49,136350046027831),(50,56494765949350591555292981641659719686),(51,631425893744251071325409615992),(54,9335137994716478775460),(55,9335119980315284979874),(56,13490094215),(57,102762605782353958121209876),(58,132505648308393),(59,1139543212245295261),(61,626470506108633883748926300316),(62,981897982156128310),(63,1139532215585505332),(64,5132066196405922596419437121151017),(65,1139500324043431977),(66,9335178533160573698264),(68,188031254069318),(69,51177427936564980627948449157118853126),(71,77078356052836940193743007),(72,8458012414493703613849158335758342),(73,1139514621251829917),(74,139103052849180),(75,136351656640543),(76,32039854962522750940889106),(77,316951037953331118674845065266),(78,243210873760432132),(79,981896882443313287),(80,402911936814884170552430212050848497844228),(82,3837377681475043098629),(83,98966650150964),(84,140202498261151),(85,8458012414493703636367154459328518),(86,132504641650857),(87,626472622171580614908082118776),(88,1139547059999326328),(92,262470492037462823644113813510),(95,77078356174465465610158239),(96,626467786025566774630070681732),(97,981897982156275784),(98,69825968332862),(99,139654687866934),(100,140204712624285),(101,59485103004305659197921594096168017924),(106,9335128965523971645602),(107,77078356169959118277632120),(108,13208364209914352427049),(110,991333),(111,626464763231303315697796636726),(113,626431815870184203403965931540),(114,9335097462319430082761),(115,1139547055837872200),(116,1112516666678870180),(117,4722938502151708328009),(119,10921089541962830520358),(120,1387141674270367764),(121,560804118181339986443303505563783516405788),(122,9408956492908831801464),(123,136905372713161),(124,1062977070777794597),(126,124826276816618032359448617),(127,76776124728554716873195646),(128,139648580960311),(129,792320313167227023218662678549),(130,1130533264413204676),(131,11806776430441095626784),(132,139104395796637),(133,32039965665502439871258630),(134,77078245493997727771074719),(135,41210571109020287223130862151430996088),(136,139103120851101),(137,4501446939737518915604),(138,1080989263015518308),(140,32039854976033549621280772),(143,121502343700500),(144,1148557004073328797),(147,128453091209504457738747952),(148,1116992775226982465),(150,77078245493997729314750673),(152,981897982156013608),(153,2596462900193605457090606491222064),(154,519972726879272356978646127402216506015772),(155,1427420574925851351199403155952654592936157204),(160,2596428236361126722893403149271088),(161,1004414879170551860),(162,13490266260),(163,14765719759),(165,16711925968),(166,100066833711144),(167,454903698095939604),(168,8892393620597372477639),(169,619044376919470616649068347538),(177,9335137994716076122276),(178,76473708671047347946823730),(179,1139532215585521718),(180,9335047910078071242792),(181,9335083949867857633392),(183,32039854985041848588976134),(186,1148522920622260386),(187,9335025389329544634420),(188,118761148891295),(193,103064911087296948547690516),(194,1139547058924879944),(196,1139514621721690274),(197,11342381087),(198,421971238626495623837783361260723659489286),(199,414360306131959828),(204,136905708314825),(205,1117018059967373385),(206,9335178522162974015650),(207,9408979019151762096290),(208,9335178521614896218271),(209,1148557009710866622),(210,1117024657037140041),(212,631425893485965112055130505375),(215,1603340847750127652),(217,864795044384989340),(218,1121515615501746216),(223,77078356138432821441503394),(224,29233467235619820632305282683280144284232951414790),(225,1139547053220233271),(226,1139547057381376072),(228,17114800360),(229,14905446628856040955950),(230,9335137994714465509540),(234,1391646373409366057),(236,76473781917558701346332692),(238,1720445434923434075),(243,631425893449103167247044853919),(246,631425893449139199895105978527),(256,314468810017930061361778638892),(257,9408965514404019552462),(280,1080983771162443888),(335,98966516703367),(356,115759370103550851404333104),(358,1148555360443285663),(377,14093889002891697938463),(396,33249297417062336535273510),(407,454914144798801961),(409,306277763567206420),(415,14631461010),(416,124804368744580),(435,13826056326),(440,140204712583327),(448,71335183677961894102401192),(455,2150158270166358740993775751208999),(458,15053020595190753755202),(461,15975452360722967052326),(478,131957436039342),(480,316951037510582239310199111718),(481,139104999669917),(486,11400664334043095466032),(491,1860056472676327497),(519,139654017376430),(539,1148557009375502556),(548,139102919237789),(610,1148557009711145167),(613,1612358493171130438),(647,1639370194458083372),(662,196819359965222),(751,3481897),(755,1751958533056086060),(756,1823994134176776196),(757,1139532215181967388),(758,1842008532686258180),(759,186931473350748),(787,3318049),(790,32946918338680239438708780),(797,3547433),(801,1819512527466643500),(809,14942340130748496445506),(811,11400556238304780255240),(815,3547445),(816,2548009),(818,3137847),(821,3547447),(836,3547457),(839,3300654586387409448044185314602606844367224836),(846,3481929),(851,3318109),(854,1026940575633997924),(861,3514709),(865,3449175),(874,1144034165945630846),(877,13134550210372281212969),(880,186923755470921),(882,3416421),(883,3481957),(888,3481959),(902,3481969),(905,227057339220018),(911,3837251568591855321096),(912,124524082295756912652320816),(916,126034354072493372836585513),(917,1134992872366907445),(918,109962438058089),(919,51177427936563469212387987541813526534),(921,1117012568181407864),(939,11363487112520941248532),(948,9335178530949804883988),(968,187473511129126),(976,120960776216721),(985,9335178533160573698252),(987,27716837426),(1049,140202498187465),(1050,8892303531561723437192),(1052,109963242954804),(1055,631425893670432554441829171358),(1057,1080962875139153972),(1060,262463237744544753136515039236),(1061,1144014365272825887),(1082,1139532213973860380),(1092,1080963974248079414),(1093,107901352276055761768742960),(1094,3383639),(1095,3383607),(1102,140204713017564),(1103,3383679),(1107,14563606600),(1108,140204712886460),(1117,3416405),(1119,2629941),(1123,140204713017532),(1124,115457138711704185023766583),(1125,14130782456952109105200),(1131,119307481186332),(1134,3023207),(1142,68916889132195395157598356),(1144,1612358493171130441),(1146,3624304680),(1147,85765531172892),(1148,3416373),(1150,11342381110),(1156,3837377684774584614932),(1159,27984953364),(1160,1148557009710989502),(1161,13577380161132121882672),(1164,70376864907284),(1165,3383655),(1168,140202229760159),(1172,16710549556),(1173,1661888742619365449),(1174,10921215642752396894246),(1176,3449161),(1177,1148557009711120606),(1179,2150183033198643116711202311913476),(1180,262470492037476332790507159556),(1193,89464680070542517336350758),(1195,14093889002891697963059),(1197,1148557009711120574),(1198,15200626079025269907526),(1204,132506051084495),(1205,186923755315220),(1207,1337629569448460326),(1208,139102718107849),(1209,1139548160853319868),(1212,99135754491495030840434705),(1213,131953610440816),(1216,1387144422915194909),(1217,1135039057156775977),(1218,14765719647),(1219,22952001609),(1224,1144046255405473857),(1226,16912924703),(1227,16912924830),(1245,1396149973036736553),(1246,1603340298196131876),(1247,108210298305247859372908582),(1256,9335043396581295685780),(1270,14093889002892771704891),(1271,13134550210372683866153),(1273,1148557009375109293),(1285,140204444549336),(1292,118761148981407),(1293,986375739904491654),(1294,130881457452301340566282278),(1296,14093889002892771729467),(1300,14899937373),(1301,14093889002892973293630),(1304,229254953140297),(1308,1603343596999450660),(1315,14698610843),(1316,122060556402769),(1317,16711925980),(1322,108310486261780),(1326,14905541226988472623148)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x254c0d785091091 0x177c3738241047e 0x195432d85930e26 0x204154826103b2) (w 0x21dc2408909069a 0x184264815f109a 0x113c02e8003089e 0x16744b887b280bb)) (q (w 0x1744288869083e 0x15c001405d889e 0x4428280288103 0x462008c4c90b66) (w 0x90426581dd137a 0x44c48d889f0dce 0x9842c986550cb6 0xd2c00882a903b2))) (q (q (w 0x14844848335069a 0x132410f815f0902 0x204008c0030bae 0x1ab2014c05d089e) (w 0x44450c897108c6 0x21e13c881080bb 0x17602e879501a2 0x340148851083e)) (q (w 0x2361de895a8053 0x7640be859d018d 0x98432d85df12a6 0x10f403080370552) (w 0x3e001815f001e 0x217c0018005010d 0x6740464037906e 0x22a43d981b3072e)))) (q (q (q (w 0x16742be8037087a 0xc6c00787bf10d2 0x1b6c424400f8006 0x1b9c27a850912a6) (w 0x60c120823f0c76 0x63c05286bd0d72 0xde264815f082a 0x20401b843d0021)) (q (w 0x14c04340118006 0x4442f8863097a 0x3e0068029001e 0x2174042897101fd) (w 0x25c42764011889e 0x442ce8a0b0f66 0x4622788a7001a 0x26a014c88b1471))) (q (q (w 0x212452e8593047e 0x13d428285090b56 0xc640bf85e90052 0x13242eb84810a42) (w 0x2c0af8057043e 0xdc02e8850806f 0xc006844f0022 0x3c45380b7017a)) (q (w 0x9e426480128023 0x443bf87790ef6 0x3c05d80bd0016 0x4c2007c003001a) (w 0x4444b8814708c6 0x9e43ec4011889e 0x443c480d10027 0x4343c44037883e))))) (q (q (q (q (w 0x167413c87d901a2 0x119c2394053883e 0x33400c405787f6 0x34c08980c50b2a) (w 0x9e43ec823d05d2 0xacc02987ef0bae 0x120425880370eda 0x1f743f287e10006)) (q (w 0x1eca00cc7e30fd2 0x113c4b88147003e 0x6405d81b50eda 0x3e006800f0fc2) (w 0x17a00cc5e90395 0x18d432a825d0482 0xde3418326803f 0x14641dc80f90ed1))) (q (q (w 0x15f40cc405381ca 0x17e42b887f00bb 0x662030c5a100dd 0x3a2037c81d0afe) (w 0x196c1a185df125a 0x16bc154825b0666 0x140be823d087a 0x15f443b806f097a)) (q (w 0x87c26f85910ada 0x2fc3c940818006 0x10f42d5851b01a2 0x16742be880f000a) (w 0x214c3dd885d04f2 0x17c00588a70102 0x17e0078003001a 0x20628c84510b55)))) (q (q (q (w 0x11dc36a84630201 0x137c22780e5028e 0x1be42e806f0f0a 0x51c23b84610185) (w 0x137c3bb85eb0102 0x1bc2ce857d0b22 0x17c05d800f114e 0x1f8402e87ee80bf)) (q (w 0x198a02ec00f00be 0x15cc1c0405f805e 0x21d42d7406f8b56 0x1cba042c56d0afe) (w 0x21e193875705da 0x26ec06980cd00bd 0xc011823d05d2 0x254002405f8016))) (q (q (w 0xacc2d78085087a 0x2162b680030552 0x1e340bc81a100f9 0xc9c16e884b05d2) (w 0x16d400180ab0d06 0xd8c004841c8137 0x36a004c4bd02fe 0x3a406080330076)) (q (w 0x26c12083330686 0x17c10f85d70012 0x15b402985710ade 0x164404280030afe) (w 0xce241800b09be 0x11ec25e83ed0071 0x1a0c38483270b7a 0x87c229800b0156)))))) (q (q (q (q (q (w 0x37c3c6403b8bae 0x34c066803a80bf 0x114c22e802100be 0x15fc02980850066) (w 0x137c2c8856d0ade 0x8600584830006 0xacc2c983c30eed 0x1ce419388c90552)) (q (w 0x34c066802f0d06 0xce00182e9047a 0x1ddc01782b3006d 0x114c08880cd01a6) (w 0x203c11e82e90066 0x215c10f85d704f2 0xc00588a70042 0x34007805d0906))) (q (q (w 0x28640d081308043 0x14c3ec80d10f12 0x6642b685710afe 0x843f084df083e) (w 0x118c1184021801e 0x2043cc805708ee 0x8c3bf80d1089e 0x8e26f85910ada)) (q (w 0x118c099884b0f19 0x51c23e807d07da 0x1484227808108ee 0x87c2da8771097a) (w 0x1994515402f8bae 0x15b401782e91376 0x175c26f85910afe 0x25c402f402f8006)))) (q (q (q (w 0x25433080a08067 0x16bc25e80d31376 0xaa412b82b10556 0x27b40c68258806f) (w 0x227c3db852111f2 0x34c3408683111e 0x8f41748037064e 0xbc229845d0066)) (q (w 0x15fc011821f0bae 0xc26f85910ada 0x2c05b80bd0176 0x15fc008814c8047) (w 0x137c01185910eda 0x114c09940118176 0x203c23b83ed05d2 0x9e423e84bd0a42))) (q (q (w 0x215c2f5821f0bae 0x2ec45380110fc2 0x3c00680030042 0xe94316400f80ba) (w 0x432008c0390a92 0x167449480a7083e 0x3c3fc800d100e 0x1d042b4839a8043)) (q (w 0xba40be85c50782 0xc2eb82790fe2 0x1e2a011c7d7097a 0x107c011845d02ee) (w 0x20043fc80211086 0x1d5a007c00f001a 0x1842d940218cbe 0x62011c0930b5e))))) (q (q (q (q (w 0x8f4069825b019a 0x105c1a48279103a 0x1b24360865f1176 0x21dc4268003083a) (w 0x1bc4256401986ba 0x64362852302f6 0x661ae84d5083a 0x21dc4268a290009)) (q (w 0x642298423018e 0x3ba002c00310fe 0x107436480db0c76 0x207423b817d08a6) (w 0x1e142118279089e 0xd7400280b30176 0xc43f84d5043e 0x1440bf8194800b))) (q (q (w 0x16bc0f182a90e5e 0x1d5c20a843d0046 0x1b0431d865f1176 0x13b40e440198d92) (w 0x7419f8152805f 0x51c41f849508c2 0x108c13c8a0b0152 0xb1c22785ab0afa)) (q (w 0xbc2ce80810786 0xbe00183690636 0x1d5c4c083490195 0x1b1432f890f0de2) (w 0x232019c6c90d82 0x1eac02240378346 0x19ac45d89bb082a 0xd7420e86c90d82)))) (q (q (q (w 0x167401b82dd04f2 0x47c454403b8afa 0xc18d803b0366 0x80c1ed814a8077) (w 0xbc01d84531266 0x3ca01dc57d0b3a 0x4b449940458172 0x1d9c028c4691242)) (q (w 0x108c13c877101a2 0x15f401d80bb005e 0x1e22002c0050b3a 0x9e43ec80d100a2) (w 0x1fbc2be859d0846 0x1d5c0084005800a 0x1af435c865f0e1a 0x11540398011843e))) (q (q (w 0x16f4193402f88b2 0x87c35e80110d12 0x24ac489403b8bae 0x3aa02bc4f709f2) (w 0x1b2202ec5d709aa 0x261c11e817d0736 0x114c02e805f902e 0x113c211827908ee)) (q (w 0x19544c0405d8006 0x130c1ae823d01fa 0x42030c77f102e 0x227c1eb852103ba) (w 0x1354005814f0d6a 0x3aa03ec0030bae 0x105421e8085930a 0x18426a85d700fa))))))) (q (q (q (q (q (q (w 0xc02e842304f2 0xf5c4ae405d800a 0x112030c35b07de 0x113c4c2404581a6) (w 0x21202fc77f00be 0x175c03ec423089e 0x112042c4d50006 0x3ac07e845908aa)) (q (w 0x15c042877106ba 0x17c26a821f0bae 0x2dc005842304f2 0x14001805d0176) (w 0x38c09b8012808b 0x1f743f2835d0976 0x1402287e90bae 0x12ec03e40138006))) (q (q (w 0x175c00980bb0eda 0xc00280450fd2 0x18b452e8140800b 0x8438840138ca6) (w 0x4e10f854d0026 0xfbc1eb85250e41 0x1161f8836e8043 0x24a406880510f15)) (q (w 0x201c2be859d0846 0x146006800f000a 0x50a011c44f0045 0x108c23e814b0896) (w 0x36446e803880af 0x9e402b87f107da 0x20e4075845d0f16 0x135402885d71086)))) (q (q (q (w 0xda400288010fae 0x160068003001e 0x11dc0c2883301e9 0x3e42c844f114e) (w 0x1e043b0844f0f41 0x216409c813b114e 0x68c344810680a3 0x112c20a87330d7a)) (q (w 0xda02bc43d088a 0x15c2d781b3033a 0xacc06888190b02 0x1e6c028800f0f02) (w 0x200c3e6831b01ce 0xc006887b043e 0x14441859d0fd6 0x14612b868e806f))) (q (q (w 0xdc05d800f0f01 0x3e00288031106 0xe3a01bc3cd04c1 0x227c26581dd1442) (w 0x141c1a6801f1236 0xa4484817f0a12 0x21bc0af84810632 0xc2eb821f108a)) (q (w 0x14843f584bd1006 0x3c006800510f6 0xc2eb802e803f 0x7741b080108053) (w 0x1ad4446889f083a 0xbe29084bd0bae 0x110c28782c903b9 0x29742f386a70dee))))) (q (q (q (q (w 0x65202ec5d705da 0x1bdc02785e702f6 0x15241ac850f06f6 0x18ec361870d083a) (w 0x1d0439d873d07da 0xe9c02e8a2b0266 0xbc20b84150686 0xacc15882ab0052)) (q (w 0x12f400185d7043e 0x4d420e405d8a42 0x21a02fc88d113e 0xe9c02f86810caa) (w 0x240178417082a 0xc2eb821f0052 0x24da02fc521097a 0x1f6062803702ba))) (q (q (w 0x4f41bd80690ec1 0xe4196835907da 0x22343868683083a 0x22c32a865b11f2) (w 0xe9c21f807d05da 0xbc20b84150686 0x87c422886f0012 0x12f400185d710b2)) (q (w 0x2924009402f8a42 0x105c20a83a7087a 0x114c22c84550022 0x229c02e805f005e) (w 0x21bc25e8521003e 0x216440187eb108a 0x1443d800f0bae 0xaa008c003001a)))) (q (q (q (w 0x18d4446841d0092 0x47406d804f032e 0x96200fc2650166 0x1a0c44f88f912ae) (w 0x1e6c17783270d02 0xfec087401f803e 0x117423a879b0806 0x1f3400f802b88a6)) (q (w 0x7e05d87810166 0x1c442298a490071 0x212431a863b007e 0x87c15882ab00a2) (w 0xbe29084bd0bae 0x17a452e88cb1455 0xac2eb821f0012 0xbc094801f02b2))) (q (q (w 0x1e04453844f097a 0x2cc05d80bd016e 0x216400785d70022 0x200c3e6884510de) (w 0xc006887b043e 0x1e02004c0050fd6 0x3e15482b30192 0x1444180031006)) (q (w 0x17340d180f48023 0x16ac0d98519033a 0x7e2ce87cd1152 0x3e441800f0005) (w 0x49419288bf0115 0x261c3cd812f019e 0xc400c806703c6 0x21144378003089e)))))) (q (q (q (q (q (w 0x16740a788650f9a 0x7c09c80568033 0xc6c1b885810f36 0x7b42d5401f8f02) (w 0x8f406881650f36 0x261c229801f1032 0x3c00c87810066 0x21bc441859d06ba)) (q (w 0x135410f87cd108a 0x53c432800d10f6 0x2400188030fd6 0x25e409f400f800a) (w 0x189c1a283f10656 0x72c10086890d3a 0x149c2de86bd0d72 0x117422a802900e6))) (q (q (w 0xac415985d70042 0x87c26a814f0556 0x211443780eb0006 0x1fac00484d51006) (w 0x1443d800f0bae 0x96a00cc003001a 0x7e11e82e9079a 0x564343862d024d)) (q (w 0xa610f8037064e 0x29740ac86570ead 0x194c009836d0052 0x115401d8417068a) (w 0x8400c852101d6 0x21bc0a7800f0bae 0xc10f8803108a 0x21ec3f5800909aa)))) (q (q (q (w 0x25ba007c00d000a 0xd7429080511092 0x21bc15882ab0022 0x1354001821f108a) (w 0x3443d87eb0012 0x200c00780b7017a 0x14644324011800a 0x1b04372889d13de)) (q (w 0x114c23089870e66 0x113c0ba89110346 0x1f342c080c905ae 0x2ec3c0887b09aa) (w 0x344090879a8027 0x3444180131032 0x1e0400487eb0f9a 0x14401800f0176))) (q (q (w 0x9640ac86428027 0x17144ab85e90a4e 0x227c47c80cf05e6 0xbbc19386810d06) (w 0x662eb821f08ba 0x1d2014c15502d5 0xcdc04c402b8842 0xc625d80ea805f)) (q (w 0xcba019c46903cd 0xa0c0024037868e 0xee21e8036800b 0x24e201fc79112d5) (w 0xfa024c3f100aa 0x5bc20b405182fa 0x176144800480af 0x17e2628167086d))))) (q (q (q (q (w 0x9200bc463002d 0x9dc0074067896a 0x9425a80e680d3 0x1ce02e886f001e) (w 0x2bc43d84bb01cd 0x8f40b2807310ca 0x9440180691032 0x1744378003001e)) (q (w 0x1e6c0c5800e80d3 0x16c2007c05d00d2 0x1a621e8343020a 0x2062039c4bb0049) (w 0x174007807584e6 0xda4042c1c300fb 0x287435a408780ba 0x14403e408b8d7a))) (q (q (w 0x14602e808710b2 0x21bc02880670fd5 0x14602e808710b2 0x105c20a843f02dd) (w 0x34c062808b019a 0x1e041ae84c302fa 0x219413f80770fd6 0xba4007886f00a2)) (q (w 0x2164441800300fa 0x14602e887b010e 0x17b434e80450729 0x1c7c20b80550d72) (w 0x334069841b02de 0x21bc018845509aa 0x87c010807d108a 0x14426a80030bae)))) (q (q (q (w 0x174441808710b2 0xdbc0248372808b 0x1cc3f5404989aa 0x21644378051008a) (w 0x67a022c05d010e 0x27cc3e680d7037e 0xb6234802c80a3 0x3c02280510389)) (q (w 0x15602e887b00ba 0x219420a843d086d 0x1b14378852d1176 0x20640be89870d82) (w 0x174007804500a2 0x1e6c0d4897280cf 0x5f401f80d110ca 0x1f3402a806708a6))) (q (q (w 0x21ec02888190b3a 0xfe02e800f008a 0x17401f827f0fd5 0x174042403f801e) (w 0x156139800e80a3 0xcc020803b10c9 0x15440c80d10f36 0x114007805d0f9a)) (q (w 0x1fac028803f0a76 0xfc028807300ba 0x1562007c05d10de 0x5441b3403f81aa) (w 0x138c41a84090a22 0x146062810a808b 0x274202ac1030655 0x19e22782d511da)))))))) (q (q (q (q (q (q (w 0x1540858a310d05 0x1260b7804880e7 0x1f63bb80bb0ff1 0x21ec39486ef11e1) (w 0x4c00684cf068e 0x200c3f580090022 0x260028865000a 0x2400780b300cd)) (q (w 0x1f3401d802c80cf 0x2400288650fd6 0x24139881900c6 0x9cc40c81c3000a) (w 0x102016c0050012 0x1443287eb0076 0x24139881900c6 0x20640e18005005a))) (q (q (w 0xb6002800904e6 0xba40698051006d 0x211443782731032 0x220c00187810012) (w 0x229c3f584cf005a 0x14432800f00ce 0x1e6c1398096806f 0x25a2020c0e70077)) (q (w 0x14622580b1002e 0x11f423b8405002d 0x2401b803b00a2 0x34c0394037800a) (w 0x21bc030807505d2 0x1e040048865108a 0x220c2eb800f00ce 0xc00287eb043e)))) (q (q (q (w 0xb401b887b0082 0x11e2004c0050012 0x23c4634017802e 0x1bc44df402d88d2) (w 0xde36486c50cd6 0x22c01b8065130d 0xba40be80c501a6 0xb444182731032)) (q (w 0x1dc3c084c306ba 0x21bc007800d0a22 0x243f587cd108a 0xb600280e70006) (w 0x246c25680470139 0x50401c82e90e0e 0x11e403783ed0a0a 0x113c01184530356))) (q (q (w 0x1e04018835d0a42 0x2dc05e85d709e2 0x200c00880130176 0x47400487cd001e) (w 0x1354001821f06d2 0x39c3f5802d10f6 0x1f340194031800a 0x1cca019c009000a)) (q (w 0x146403c80170802 0x27442d9811b02e2 0x8c16a84490356 0xd200bc7cd089e) (w 0x106c02440358b2a 0x34c01a85c308aa 0x1a1444f88bb1262 0xba402a86810d06))))) (q (q (q (q (w 0x1e0405a82731032 0x220c2eb8021002e 0x87c26a80310066 0x39c001802d10f6) (w 0x2114437800f0166 0x2600480050fd6 0x4c006801910f5 0x211443780030022)) (q (w 0x3c05e80b70fd6 0x243cd80051006 0x2401d400d800a 0x2162002c00d000a) (w 0x3c00280b3028a 0x2bc0cd400980ba 0x3443cd81a5089e 0x2ec3c0886f004a))) (q (q (w 0x174007800511fa 0x2602e88030012 0x16004827f0009 0x2626084b30fc5) (w 0x12bc48c80690829 0x162438e88bb0002 0x13043f4400d800a 0x24000400f8972)) (q (w 0x13043f74009800a 0x4e04187a28023 0x2ec02984c502d1 0x9c26088f511ee) (w 0x16742c0843712e6 0x1cb40048013095e 0x5e13280050002 0x23dc02580bb14a9)))) (q (q (q (w 0x102421081090ab2 0x442ea84c111ea 0xc2578265002e 0x439680090a22) (w 0x14c42ac4017800a 0x16744b984090312 0xfc02c40198a22 0x1c7445d840900b6)) (q (w 0x6400885d50b12 0x144439680170516 0xc6c25785830012 0x1400080130006) (w 0x260028001001e 0x3e222846308ed 0x2142008c0dd0009 0x2400884bf0056))) (q (q (w 0x732008c0050002 0xaa41a1826102ae 0x1444004800d082e 0x1c7445d87270cbe) (w 0x2b2006c0050b12 0x16c2ac8227081e 0x12fc288885d0812 0x425780090022)) (q (w 0x9dc0044013800a 0x15bc078805e802f 0x55c35e806d0cbe 0x10f42ce8769082a) (w 0x144446382a9086e 0x1ac04f80448033 0x2ec03e88d7015a 0x1114225844f0032)))))) (q (q (q (q (q (w 0x5c25f8013086e 0x1400880090002 0x8f406981c08027 0x1c9c32f868905d2) (w 0x203a00cc5d50b12 0x643b884bf0212 0x22ec02c82a904ee 0x3438e80bb016e)) (q (w 0x4c2ea85890016 0x1400084af0006 0x442418009030e 0x1fc1f080ac8017) (w 0x1564113802300f6 0x12fc3fc840900b6 0x4428880290016 0xc18d8001095e))) (q (q (w 0x2e29d8009000a 0x6c00e80150681 0x112c2b989730086 0xa40b1806d088a) (w 0x14ec005801102da 0x12cc08a400b8012 0x3600580050002 0x1c72008c4b91001)) (q (w 0x162411e80d30122 0x2cc0a288568027 0x4444480130972 0x2c0048001097e) (w 0x5c003800d0906 0x3c1184007800a 0x14c4bd84211432 0x26442ce800d095e)))) (q (q (q (w 0x12fc42b80171002 0xc00385d90002 0x8c2007c00b000a 0x20423b814708c2) (w 0x2ec3bf8421089e 0x200425f8857001e 0x1c4c885d90b3a 0x2c00280030002)) (q (w 0x9fc0044003801a 0x175c00f40038006 0x1e0018804800b 0x216a004c2890fd9) (w 0x12e443e400b897e 0x1fb2006c0010006 0x400184c10056 0x4001800b001a))) (q (q (w 0x2e22384768003 0x361438981105d 0x11dc2d183b30079 0x15f42348921059a) (w 0xb741748179110a 0x26ec004400f8846 0xa0c003400f801e 0x102c5238a1a800f)) (q (w 0xbc0444011809a 0x105420b843d087e 0x1c2009c87310b6 0x3340098011053e) (w 0x195432e888d0d76 0x8f412780bb1302 0x9e44cb40118f06 0x11a4068879c8027))))) (q (q (q (q (w 0xd7401b8986802b 0x2400bc17d0986 0x5444282e908a6 0x1a740b78372802b) (w 0x5c062866708aa 0x13c261835d1376 0x34c43980b301b6 0x15a00cc0cd100a)) (q (w 0x5c062808b08aa 0x640be84c306ba 0x240698873019a 0x5e211828305d2) (w 0x22ec370843d1495 0x1e7200cc0150cc6 0x3e00380d1001e 0x13c2f740198032))) (q (q (w 0x177c23b8195087a 0x87c33186671176 0x13640be887d001e 0x219c2118a0b095e) (w 0x221400a80090032 0x13442d400f802e 0x1c008800f0016 0x1e211892108d2)) (q (w 0x20ba007c2791329 0x9e4143881b000e 0x32003c00f0f3a 0x11f4226878303aa) (w 0x108c004804d007a 0xba41418805047a 0xa1c41782791036 0x12006c007110a)))) (q (q (w 0x102c43e89830176 0x11ec07b87830e56 0x2400684630016 0x9e440d8007110a) (w 0xa0c4028287105e 0x20ba002c4231432 0x9e4143881b002e 0x14003888510b6)) (q (w 0x444040058026 0x3000a 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  intro h11 h28 h42 h43 h44 h51 h58 h59 h62 h76 h80 h92 h112 h122 h128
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
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4046,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1169 85),(R u112 Z2046 112),Z3388⟩,⟨⟨Z331,(R Z4165 u62 62),Z331,Z331⟩,(R u92 Z1435 92),(R u57 (R u51 Z2490 51) 57),Z3614⟩,⟨Z681,Z1582,(R u101 (R u85 Z2745 85) 101),Z3820⟩,⟨(R u51 Z954 51),Z1870,(R u121 Z3038 121),Z3958⟩⟩,⟨⟨⟨Z35,Z4066,Z35,Z35⟩,Z1201,(R u112 (R u76 Z2267 76) 112),Z3467⟩,⟨Z379,(R u85 Z1475 85),(R u51 Z2606 51),Z3661⟩,⟨(R u11 Z729 11),Z1620,(R u51 Z2811 51),Z3861⟩,⟨(R u21 Z1050 21),(R u37 Z1906 37),(R u121 Z3138 121),Z3981⟩⟩,⟨⟨⟨Z87,Z4095,Z87,Z87⟩,(R u57 Z1245 57),(R u42 Z2347 42),Z3522⟩,⟨(R u76 Z486 76),Z1529,(R u51 Z2656 51),Z3718⟩,⟨(R (R Z800 u12 12) u48 48),(R u101 (R u65 Z1704 65) 101),Z2868,Z3886⟩,⟨(R u21 Z1080 21),(R u101 Z1940 101),(R Z3233 u59 59),Z4006⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4143,(R u76 Z176 76),(R u76 Z176 76)⟩,(R (R Z1314 u28 28) u58 58),(R u112 Z2411 112),Z3572⟩,⟨Z622,Z1556,Z2688,Z3763⟩,⟨Z899,(R u51 (R u43 Z1782 43) 51),(R Z2910 u128 128),Z3915⟩,⟨(R u85 Z1112 85),(R u101 Z1996 101),Z3319,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4050,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1187,(R u112 Z2054 112),Z3415⟩,⟨Z344,(R u92 (R u76 Z1440 76) 92),Z2551,Z3619⟩,⟨Z689,Z1589,Z2766,Z3827⟩,⟨Z990,(R u37 Z1876 37),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59),Z3963⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4074,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1216,(R u37 Z2278 37),Z3475⟩,⟨(R Z405 u80 80),Z1500,(R (R u51 Z2616 51) u59 59),Z3668⟩,⟨(R u11 Z735 11),(R Z1629 u28 28),(R u51 Z2823 51),Z3866⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1911 37),Z3204,Z3985⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),(R Z4099 u62 62),(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,(R u121 Z1271 121),Z2365,Z3534⟩,⟨(R Z510 u106 106),Z1537,Z2660,Z3724⟩,⟨(R u21 (R u1 Z842 1) 21),(R u42 Z1727 42),Z2881,Z3899⟩,⟨(R u21 Z1084 21),(R u37 Z1959 37),(R Z3258 u128 128),Z4010⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4147,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u11 Z1355 11),(R u112 Z2418 112),Z3578⟩,⟨Z645,Z1560,Z2692,Z3782⟩,⟨Z908,Z1818,(R u57 Z2927 57),Z3941⟩,⟨(R u21 Z1132 21),(R u101 Z2000 101),Z3325,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4057,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1191,(R u42 Z2135 42),Z3425⟩,⟨Z360,(R u21 Z1455 21),(R Z2565 u58 58),Z3637⟩,⟨Z695,Z1597,Z2790,Z3832⟩,⟨(R Z1011 u28 28),(R u37 Z1882 37),(R (R Z3099 u122 122) u128 128),Z3967⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4078,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1223,(R Z2299 u41 41),Z3496⟩,⟨(R Z455 u75 75),Z1511,(R u51 Z2648 51),Z3694⟩,⟨Z748,(R (R Z1656 u80 80) u128 128),Z2841,Z3872⟩,⟨(R u85 Z1065 85),(R u101 Z1932 101),(R Z3209 u122 122),Z3989⟩⟩,⟨⟨⟨Z151,Z4106,Z151,Z151⟩,Z1293,Z2375,Z3559⟩,⟨(R u43 (R u11 Z531 11) 43),Z1542,Z2664,Z3745⟩,⟨(R u85 (R u65 Z868 65) 85),Z1750,Z2886,Z3903⟩,⟨(R u85 Z1104 85),(R u37 Z1970 37),(R Z3262 u128 128),(R Z4014 u62 62)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4157,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1393 u75 75),(R u112 Z2472 112),Z3598⟩,⟨(R Z665 u69 69),Z1566,(R Z2698 u115 115),Z3787⟩,⟨Z929,Z1841,(R u121 Z2937 121),Z3945⟩,⟨(R u21 Z1142 21),Z2023,Z3331,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4062,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1196,(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3446⟩,⟨Z375,(R u21 Z1462 21),(R Z2589 u122 122),Z3653⟩,⟨(R Z720 u80 80),Z1603,Z2796,Z3854⟩,⟨(R u92 Z1033 92),(R u101 Z1892 101),(R u57 Z3124 57),Z3977⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4088,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1230,(R u101 Z2322 101),Z3512⟩,⟨(R u42 Z477 42),(R Z1524 u62 62),(R u51 Z2652 51),Z3712⟩,⟨Z780,(R u37 (R u1 Z1678 1) 37),(R Z2858 u115 115),Z3882⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1936 101),Z3215,Z3993⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4111,(R Z162 u12 12),(R Z162 u12 12)⟩,(R (R Z1310 u28 28) u58 58),(R u43 Z2399 43),Z3566⟩,⟨(R u92 (R u76 Z611 76) 92),Z1547,Z2684,Z3752⟩,⟨Z894,Z1765,(R Z2906 u128 128),Z3910⟩,⟨(R u85 Z1108 85),(R u101 Z1986 101),Z3282,Z4018⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4161,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u92 (R u76 Z1430 76) 92),(R (R u112 (R Z2485 u80 80) 112) u128 128),Z3606⟩,⟨(R Z670 u69 69),Z1574,(R u37 (R u21 Z2719 21) 37),Z3813⟩,⟨Z941,Z1865,(R u121 Z2942 121),Z3953⟩,⟨(R u85 Z1156 85),(R Z2035 u48 48),Z3352,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4047,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1170 85),(R u112 Z2048 112),Z3390⟩,⟨⟨Z334,Z4166,Z334,Z334⟩,(R u92 (R u76 Z1436 76) 92),Z2541,Z3615⟩,⟨Z683,Z1585,(R u101 (R u85 Z2746 85) 101),Z3823⟩,⟨Z957,(R u37 Z1873 37),Z3052,(R Z3959 u62 62)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4067,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1202,(R u112 (R u76 Z2268 76) 112),Z3469⟩,⟨(R Z401 u80 80),(R u85 Z1481 85),(R u51 Z2610 51),Z3663⟩,⟨(R u11 Z730 11),Z1621,(R u51 Z2813 51),Z3862⟩,⟨(R u21 Z1052 21),(R u37 Z1907 37),(R u121 Z3143 121),Z3982⟩⟩,⟨⟨⟨Z88,Z4096,Z88,Z88⟩,(R u57 Z1248 57),(R (R Z2353 u48 48) u62 62),Z3524⟩,⟨(R u76 Z488 76),Z1530,(R u51 Z2657 51),Z3719⟩,⟨(R (R Z803 u12 12) u48 48),Z1712,Z2874,Z3892⟩,⟨(R u21 Z1081 21),(R u101 Z1941 101),(R Z3234 u59 59),Z4007⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4144,(R u76 Z181 76),(R u76 Z181 76)⟩,(R Z1339 u122 122),(R u112 Z2412 112),Z3574⟩,⟨Z634,Z1557,Z2689,Z3775⟩,⟨Z901,(R u51 (R u43 Z1785 43) 51),(R Z2911 u128 128),(R Z3916 u62 62)⟩,⟨Z1129,(R u101 Z1997 101),Z3321,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4051,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1188,(R u112 Z2055 112),Z3420⟩,⟨(R Z349 u69 69),(R u92 Z1442 92),Z2560,Z3620⟩,⟨Z690,Z1592,(R Z2774 u62 62),Z3828⟩,⟨Z992,(R u37 Z1878 37),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z3964⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4075,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1217,(R u37 Z2284 37),Z3488⟩,⟨Z406,Z1501,(R (R u51 Z2618 51) u59 59),Z3670⟩,⟨(R u11 Z736 11),(R Z1631 u28 28),(R u51 Z2824 51),Z3868⟩,⟨(R u85 Z1060 85),(R u37 Z1912 37),(R (R Z3205 u122 122) u128 128),Z3986⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4100 u62 62),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1274 121),(R u112 Z2369 112),Z3543⟩,⟨(R u43 (R u11 Z525 11) 43),Z1539,Z2661,Z3733⟩,⟨(R u21 (R u1 Z847 1) 21),(R u42 Z1729 42),Z2882,Z3900⟩,⟨(R u21 Z1085 21),(R u37 Z1960 37),(R Z3259 u128 128),Z4011⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4154,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u11 Z1358 11),Z2424,Z3579⟩,⟨Z647,Z1561,Z2693,Z3783⟩,⟨Z922,Z1822,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3942⟩,⟨(R u21 Z1133 21),Z2009,Z3326,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4059,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1193,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3427⟩,⟨Z364,(R u21 Z1456 21),(R Z2567 u58 58),Z3639⟩,⟨Z703,Z1598,Z2792,Z3833⟩,⟨(R Z1013 u28 28),(R u37 Z1885 37),Z3105,Z3969⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4079,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1227,(R u101 Z2304 101),Z3501⟩,⟨Z459,Z1512,(R u51 Z2649 51),Z3696⟩,⟨(R (R Z772 u75 75) u80 80),Z1659,Z2842,Z3875⟩,⟨(R u85 Z1066 85),(R u101 Z1933 101),(R (R Z3210 u122 122) u128 128),Z3990⟩⟩,⟨⟨⟨Z154,Z4108,Z154,Z154⟩,Z1294,Z2382,Z3560⟩,⟨(R u43 (R u11 Z532 11) 43),Z1544,Z2665,Z3746⟩,⟨(R u85 (R u65 Z873 65) 85),Z1754,Z2888,Z3904⟩,⟨(R u85 Z1105 85),(R u37 Z1971 37),Z3269,Z4015⟩⟩,⟨⟨⟨Z284,(R Z4158 u62 62),Z284,Z284⟩,(R u92 (R u76 Z1423 76) 92),(R (R u112 Z2482 112) u128 128),Z3601⟩,⟨(R Z666 u69 69),Z1569,Z2700,Z3789⟩,⟨Z930,(R Z1842 u44 44),(R u121 Z2939 121),Z3946⟩,⟨(R u21 Z1143 21),Z2030,Z3339,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4063 u62 62),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1197,(R u43 (R u11 Z2188 11) 43),Z3451⟩,⟨Z376,(R u21 Z1464 21),(R Z2591 u122 122),Z3654⟩,⟨(R Z723 u80 80),Z1606,Z2797,Z3858⟩,⟨(R u21 Z1044 21),(R u101 Z1895 101),(R Z3129 u62 62),Z3978⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4091,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1235,Z2325,Z3515⟩,⟨(R u42 Z478 42),(R Z1525 u62 62),(R u51 Z2653 51),Z3713⟩,⟨Z785,(R u101 (R u65 Z1692 65) 101),Z2859,Z3883⟩,⟨Z1076,(R u101 Z1937 101),Z3219,Z3994⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4112 u62 62),(R Z163 u12 12),(R Z163 u12 12)⟩,(R (R Z1311 u28 28) u58 58),(R u43 Z2400 43),Z3568⟩,⟨(R (R u76 (R Z613 u75 75) 76) u80 80),Z1548,Z2685,Z3755⟩,⟨Z896,(R u43 Z1770 43),(R Z2907 u128 128),Z3912⟩,⟨(R u85 Z1109 85),(R u101 Z1987 101),(R (R Z3288 u48 48) u62 62),Z4019⟩⟩,⟨⟨⟨Z308,Z4162,Z308,Z308⟩,(R u92 Z1431 92),(R (R u112 (R Z2486 u80 80) 112) u128 128),Z3609⟩,⟨Z671,Z1575,(R u37 (R u21 Z2720 21) 37),Z3814⟩,⟨(R u51 Z943 51),Z1866,(R (R u121 Z2945 121) u122 122),Z3955⟩,⟨(R u85 Z1158 85),(R u112 Z2042 112),Z3359,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4048 u62 62),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1171 85),(R u112 Z2051 112),Z3399⟩,⟨⟨Z335,(R Z4167 u62 62),Z335,Z335⟩,(R u92 (R u76 Z1437 76) 92),Z2547,Z3616⟩,⟨Z684,Z1586,Z2753,Z3825⟩,⟨(R Z985 u115 115),(R u37 Z1874 37),(R (R (R Z3073 u44 44) u58 58) u59 59),Z3960⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4071,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1206,(R u76 Z2269 76),Z3471⟩,⟨(R Z403 u80 80),(R u85 Z1487 85),(R u51 Z2613 51),Z3665⟩,⟨(R u11 Z731 11),(R Z1627 u28 28),Z2814,Z3863⟩,⟨(R u21 Z1053 21),(R u37 Z1908 37),(R u121 Z3144 121),Z3983⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z4097,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,Z1256,(R u112 Z2358 112),Z3525⟩,⟨(R u76 Z496 76),Z1533,Z2658,Z3721⟩,⟨Z830,(R u42 Z1723 42),Z2875,Z3896⟩,⟨(R u21 Z1082 21),Z1957,(R Z3236 u59 59),Z4008⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4145,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1341,(R u112 Z2416 112),Z3575⟩,⟨(R Z643 u5 5),Z1558,Z2690,Z3776⟩,⟨Z903,Z1798,(R u57 Z2923 57),Z3917⟩,⟨(R u21 Z1130 21),(R u101 Z1998 101),Z3322,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4052,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1189,(R u112 Z2057 112),Z3422⟩,⟨Z354,(R u21 Z1449 21),(R Z2562 u58 58),Z3632⟩,⟨Z692,Z1595,(R Z2777 u62 62),Z3829⟩,⟨Z995,(R u37 Z1879 37),(R (R (R Z3077 u28 28) u44 44) u59 59),Z3965⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4076,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1221,(R u37 Z2285 37),Z3493⟩,⟨(R u11 (R u1 Z408 1) 11),Z1503,(R (R u51 Z2619 51) u59 59),Z3680⟩,⟨(R u11 Z741 11),(R Z1632 u28 28),Z2830,Z3870⟩,⟨(R u85 Z1062 85),(R u37 Z1913 37),(R (R Z3206 u122 122) u128 128),Z3987⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4101,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1282,(R u112 Z2370 112),Z3547⟩,⟨(R u43 (R u11 Z528 11) 43),Z1540,Z2662,Z3735⟩,⟨(R u21 (R u1 Z849 1) 21),(R u42 Z1732 42),Z2884,Z3901⟩,⟨Z1102,(R u37 Z1961 37),(R Z3260 u128 128),Z4012⟩⟩,⟨⟨⟨Z261,Z4155,Z261,Z261⟩,(R (R Z1363 u28 28) u59 59),Z2428,Z3589⟩,⟨Z648,Z1562,(R Z2696 u115 115),Z3784⟩,⟨Z924,Z1831,(R u121 Z2935 121),Z3943⟩,⟨(R u21 Z1140 21),Z2011,Z3327,(R Z4032 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4060,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1194,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3428⟩,⟨Z370,(R u21 Z1458 21),Z2568,Z3641⟩,⟨(R Z718 u80 80),Z1599,Z2793,Z3835⟩,⟨(R Z1014 u28 28),(R u37 (R Z1888 u5 5) 37),(R u57 Z3117 57),Z3973⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4080,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1228,(R u101 Z2311 101),Z3508⟩,⟨(R u42 Z466 42),Z1514,(R u51 Z2650 51),Z3707⟩,⟨(R (R Z773 u75 75) u80 80),(R u37 (R u1 Z1666 1) 37),Z2852,Z3880⟩,⟨(R u85 Z1068 85),(R u101 Z1934 101),Z3211,Z3991⟩⟩,⟨⟨⟨Z157,Z4109,Z157,Z157⟩,Z1296,(R u43 Z2394 43),Z3563⟩,⟨(R (R u11 Z533 11) u12 12),Z1545,Z2666,Z3747⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1760 u106 106),Z2897,Z3905⟩,⟨(R u85 Z1106 85),(R u37 Z1972 37),Z3271,Z4016⟩⟩,⟨⟨⟨Z288,(R Z4159 u62 62),Z288,Z288⟩,(R u92 (R u76 Z1426 76) 92),(R u112 (R Z2483 u80 80) 112),Z3603⟩,⟨(R Z668 u69 69),Z1571,(R u37 (R u21 Z2710 21) 37),Z3792⟩,⟨Z932,(R Z1843 u44 44),(R u121 Z2940 121),Z3947⟩,⟨(R u21 Z1144 21),(R Z2032 u48 48),Z3341,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4064,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1199,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3454⟩,⟨Z377,(R u21 Z1467 21),(R Z2592 u122 122),Z3656⟩,⟨Z724,Z1608,Z2802,Z3859⟩,⟨(R u21 Z1046 21),(R u101 (R Z1904 u69 69) 101),(R u121 Z3132 121),(R Z3979 u62 62)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4092,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u57 Z1239 57),Z2329,Z3517⟩,⟨(R u42 Z479 42),(R Z1526 u62 62),(R u51 Z2654 51),Z3715⟩,⟨Z791,(R u101 (R u65 Z1698 65) 101),Z2862,Z3884⟩,⟨(R u21 Z1077 21),(R u101 Z1938 101),Z3231,Z4001⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4113,(R Z165 u12 12),(R Z165 u12 12)⟩,(R (R Z1312 u28 28) u58 58),(R u43 Z2401 43),Z3569⟩,⟨Z618,Z1553,Z2686,Z3756⟩,⟨Z897,(R u51 (R u43 Z1773 43) 51),Z2908,Z3913⟩,⟨(R u85 Z1110 85),(R u101 Z1988 101),Z3317,Z4020⟩⟩,⟨⟨⟨(R Z323 u5 5),(R Z4163 u62 62),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u92 (R u76 Z1432 76) 92),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3610⟩,⟨Z677,Z1577,(R u101 (R u85 Z2736 85) 101),Z3816⟩,⟨(R u51 Z945 51),Z1868,(R u121 Z3026 121),Z3956⟩,⟨(R u85 Z1159 85),Z2043,Z3375,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4049,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1182,(R u112 Z2052 112),Z3412⟩,⟨Z343,(R u92 (R u76 Z1439 76) 92),Z2548,Z3617⟩,⟨Z687,Z1587,Z2765,Z3826⟩,⟨Z989,(R u37 Z1875 37),(R (R (R Z3074 u28 28) u58 58) u59 59),Z3961⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4073,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1215,Z2276,Z3473⟩,⟨(R Z404 u80 80),(R u85 Z1493 85),(R (R u51 Z2615 51) u59 59),Z3666⟩,⟨Z734,(R Z1628 u28 28),Z2815,Z3864⟩,⟨(R u21 Z1057 21),(R u37 Z1910 37),Z3194,Z3984⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z4098,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,(R u121 Z1268 121),(R u112 Z2359 112),Z3528⟩,⟨(R u76 Z497 76),Z1536,Z2659,Z3722⟩,⟨(R u21 (R u1 Z836 1) 21),(R u42 Z1726 42),Z2880,Z3898⟩,⟨(R u21 Z1083 21),Z1958,(R Z3237 u59 59),Z4009⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4146 u62 62),(R u76 Z184 76),(R u76 Z184 76)⟩,(R u11 Z1353 11),(R u112 Z2417 112),Z3577⟩,⟨(R Z644 u5 5),Z1559,Z2691,Z3780⟩,⟨Z906,(R (R Z1817 u107 107) u115 115),(R u57 Z2925 57),Z3940⟩,⟨(R u21 Z1131 21),(R u101 Z1999 101),Z3323,Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4053,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1190,(R (R Z2112 u106 106) u107 107),Z3424⟩,⟨Z359,(R u21 Z1452 21),(R Z2563 u58 58),Z3635⟩,⟨Z694,Z1596,(R Z2778 u62 62),Z3830⟩,⟨Z1001,(R u37 Z1880 37),(R u92 Z3087 92),Z3966⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4077 u62 62),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1222,(R u37 Z2290 37),Z3495⟩,⟨(R u11 (R u1 Z420 1) 11),Z1506,Z2647,Z3690⟩,⟨(R u11 Z743 11),(R u92 Z1643 92),Z2840,Z3871⟩,⟨(R u85 Z1064 85),(R u37 Z1914 37),(R (R Z3207 u122 122) u128 128),Z3988⟩⟩,⟨⟨⟨Z141,Z4102,Z141,Z141⟩,Z1288,(R u112 Z2371 112),Z3557⟩,⟨(R u43 (R u11 Z530 11) 43),Z1541,Z2663,Z3742⟩,⟨(R u85 (R u65 Z862 65) 85),Z1735,Z2885,Z3902⟩,⟨(R u85 Z1103 85),(R u37 Z1969 37),(R Z3261 u128 128),(R Z4013 u62 62)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4156,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u92 Z1368 92),(R u112 Z2462 112),Z3593⟩,⟨Z650,Z1563,(R Z2697 u115 115),Z3786⟩,⟨Z925,(R Z1839 u44 44),(R u121 Z2936 121),Z3944⟩,⟨(R u21 Z1141 21),Z2017,Z3328,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4061,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1195,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3445⟩,⟨Z371,(R u21 Z1461 21),(R Z2588 u122 122),Z3652⟩,⟨(R Z719 u80 80),Z1600,Z2794,Z3841⟩,⟨(R Z1015 u28 28),(R u101 Z1889 101),(R u57 Z3118 57),Z3976⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4087,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1229,(R u101 Z2317 101),Z3509⟩,⟨(R u42 Z469 42),Z1517,(R u51 Z2651 51),Z3708⟩,⟨(R (R Z775 u75 75) u80 80),(R u37 (R u1 Z1672 1) 37),(R Z2855 u115 115),Z3881⟩,⟨(R u85 Z1073 85),(R u101 Z1935 101),Z3214,Z3992⟩⟩,⟨⟨⟨Z160,Z4110,Z160,Z160⟩,Z1305,(R u43 Z2395 43),Z3564⟩,⟨(R u92 (R u76 Z607 76) 92),Z1546,Z2667,Z3749⟩,⟨Z883,(R Z1763 u106 106),Z2904,Z3906⟩,⟨(R u85 Z1107 85),Z1983,Z3273,Z4017⟩⟩,⟨⟨⟨Z291,Z4160,Z291,Z291⟩,(R u92 (R u76 Z1428 76) 92),(R (R u112 (R Z2484 u80 80) 112) u128 128),Z3604⟩,⟨(R Z669 u69 69),Z1573,(R u37 (R u21 Z2716 21) 37),Z3810⟩,⟨Z936,(R Z1844 u44 44),(R u121 Z2941 121),Z3949⟩,⟨Z1154,(R Z2033 u48 48),Z3351,Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4065,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1200,(R u112 Z2266 112),Z3458⟩,⟨Z378,Z1470,(R Z2593 u122 122),Z3658⟩,⟨(R u11 Z725 11),Z1610,Z2806,Z3860⟩,⟨(R u21 Z1048 21),Z1905,(R u121 Z3137 121),Z3980⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4094,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u57 Z1242 57),(R u42 Z2336 42),Z3521⟩,⟨(R Z480 u12 12),Z1527,(R u51 Z2655 51),Z3716⟩,⟨(R (R Z799 u12 12) u48 48),(R u101 (R u65 Z1703 65) 101),Z2863,Z3885⟩,⟨(R u21 Z1078 21),(R u101 Z1939 101),(R Z3232 u59 59),Z4002⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4142,(R u76 Z172 76),(R u76 Z172 76)⟩,(R Z1313 u58 58),(R Z2406 u48 48),Z3570⟩,⟨Z621,Z1554,Z2687,Z3757⟩,⟨Z898,(R u43 Z1774 43),(R Z2909 u128 128),Z3914⟩,⟨(R u85 Z1111 85),(R u101 Z1995 101),Z3318,Z4021⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4164,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u92 (R u76 Z1434 76) 92),Z2488,Z3613⟩,⟨Z678,Z1579,(R u101 (R u85 Z2742 85) 101),Z3817⟩,⟨(R u51 Z946 51),Z1869,(R u121 Z3029 121),Z3957⟩,⟨(R u85 Z1166 85),(R u112 Z2045 112),Z3385,Z4045⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
