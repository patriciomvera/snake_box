import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2613685 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 16845889723) (lf 1024085) (lf 141838207991812)) (node (lf 99516071190675) (lf 5704884293) (lf 3424537) (lf 99516071190675)) (node (lf 10551960982613844508686) (lf 990910679573102740) (lf 85772107743256) (lf 10551960982613844508686)) (node (lf 1044931881915941000) (lf 123710025195735) (lf 2080894) (lf 1044931881915941000))) (node (node (lf 10134560903) (lf 103916399665309) (lf 141304224768237) (lf 10134560903)) (node (lf 30238247673875) (lf 1477237857751449608) (lf 3506487) (lf 30238247673875)) (node (lf 88521223381137) (lf 15101272279) (lf 123155772080156) (lf 88521223381137)) (node (lf 3288719375) (lf 141302345474265) (lf 3288719375) (lf 3288719375))) (node (node (lf 84122371432583) (lf 35738356211759) (lf 141304358756543) (lf 84122371432583)) (node (lf 118209782145159) (lf 15906480269) (lf 3391829) (lf 118209782145159)) (node (lf 11342749829) (lf 68725987057749) (lf 126455917625396) (lf 11342749829)) (node (lf 106114751783057) (lf 1612349146718330950) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 10134659219) (lf 864796144299327662) (lf 3162371) (lf 10134659219)) (node (lf 972861642219094152) (lf 123709085573265) (lf 3506535) (lf 972861642219094152)) (node (lf 127005875364007) (lf 139103053717661) (lf 139650862661696) (lf 127005875364007)) (node (lf 99517749035156) (lf 139104127393965) (lf 99517749035156) (lf 99517749035156)))) (node (node (node (lf 9798992004) (lf 35738222026781) (lf 17181769944) (lf 9798992004)) (node (lf 99516339658901) (lf 116561924366468) (lf 3326235) (lf 99516339658901)) (node (lf 4362346525) (lf 188022327394326) (lf 105563317338136) (lf 4362346525)) (node (lf 1532077) (lf 140202833862863) (lf 1532077) (lf 1532077))) (node (node (lf 13355835527) (lf 139101174472885) (lf 141304224522429) (lf 13355835527)) (node (lf 5838675991) (lf 1695949) (lf 3375425) (lf 5838675991)) (node (lf 123708011454621) (lf 15101272217) (lf 98967321215016) (lf 123708011454621)) (node (lf 16040468655) (lf 9445746397715736690848) (lf 16040468655) (lf 16040468655))) (node (node (lf 92919001325701) (lf 8523358271) (lf 1153061709118423230) (lf 92919001325701)) (node (lf 13745439023113) (lf 7449862223) (lf 3490135) (lf 13745439023113)) (node (lf 12148056197) (lf 68725987057693) (lf 116560447045686) (lf 12148056197)) (node (lf 12282405043) (lf 131407143297191) (lf 12282405043) (lf 12282405043))) (node (node (lf 7748434236364146507923) (lf 1441187619047604256) (lf 3260675) (lf 7748434236364146507923)) (node (lf 120409073885339) (lf 14295916691) (lf 3449251) (lf 120409073885339)) (node (lf 1035923583082487942) (lf 1826911) (lf 138552693194836) (lf 1035923583082487942)) (node (lf 170428463505446) (lf 69826438291503) (lf 170428463505446) (lf 170428463505446)))) (node (node (node (lf 11074084997) (lf 68723839311925) (lf 17181769944) (lf 11074084997)) (node (lf 117110136316053) (lf 5839052807) (lf 3375401) (lf 117110136316053)) (node (lf 4362346513) (lf 119311441649815) (lf 1245208) (lf 4362346513)) (node (lf 11879686309) (lf 1843297) (lf 11879686309) (lf 11879686309))) (node (node (lf 1122313) (lf 103915996946589) (lf 1139548160517701820) (lf 1122313)) (node (lf 47832446984211) (lf 6241787981) (lf 3547567) (lf 47832446984211)) (node (lf 1008894837687255184) (lf 14832853147) (lf 117659019165736) (lf 1008894837687255184)) (node (lf 16040583343) (lf 15906709669) (lf 16040583343) (lf 16040583343))) (node (node (lf 918828892453707908) (lf 8523341871) (lf 141304359002305) (lf 918828892453707908)) (node (lf 1261025489527668744) (lf 16040714439) (lf 3318163) (lf 1261025489527668744)) (node (lf 56628540153895) (lf 139103053766869) (lf 138550679928886) (lf 56628540153895)) (node (lf 12282388627) (lf 1908841) (lf 12282388627) (lf 12282388627))) (node (node (lf 46730922074131) (lf 106115557105825) (lf 3449251) (lf 46730922074131)) (node (lf 1286173) (lf 1744981) (lf 3441023) (lf 1286173)) (node (lf 10920688686960707141640) (lf 53332690001999) (lf 126458870415456) (lf 10920688686960707141640)) (node (lf 104465887019174) (lf 139654017630414) (lf 104465887019174) (lf 104465887019174)))) (node (node (node (lf 13221798021) (lf 95509714816837451367415836) (lf 17114816731) (lf 13221798021)) (node (lf 6641530511650192507012) (lf 127008023044231) (lf 3309867) (lf 6641530511650192507012)) (node (lf 53328528777241) (lf 999917878962077846) (lf 100066027552796) (lf 53328528777241)) (node (lf 15906218149) (lf 1585320401457250336) (lf 15906218149) (lf 15906218149))) (node (node (lf 1677795333) (lf 9298023808194401632412) (lf 210015244632126) (lf 1677795333)) (node (lf 100615582834823) (lf 15906480325) (lf 3244363) (lf 100615582834823)) (node (lf 99517413531813) (lf 53332555817045) (lf 138549740404776) (lf 99517413531813)) (node (lf 35737416622121) (lf 129757943185572) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 7674638247921714299016) (lf 140200686117047) (lf 17249050817) (lf 7674638247921714299016)) (node (lf 119307817394325) (lf 1712209) (lf 3514795) (lf 119307817394325)) (node (lf 100616656707719) (lf 123709890928797) (lf 123158187999296) (lf 100616656707719)) (node (lf 103915996995749) (lf 15638257833) (lf 103915996995749) (lf 103915996995749))) (node (node (lf 29138736029701) (lf 1153027620231151792) (lf 3383707) (lf 29138736029701)) (node (lf 8117414157133615939732) (lf 990910679573217476) (lf 83572547584016) (lf 8117414157133615939732)) (node (lf 792726454291169416) (lf 6510338127) (lf 1884262) (lf 792726454291169416)) (node (lf 855784546461073558) (lf 2056371) (lf 855784546461073558) (lf 855784546461073558))))) (node (node (node (node (lf 1106053) (lf 9224227824150620029082) (lf 1024053) (lf 1106053)) (node (lf 99516339626131) (lf 5704818693) (lf 3473689) (lf 99516339626131)) (node (lf 10551960982613844475918) (lf 1761367) (lf 92369177608216) (lf 10551960982613844475918)) (node (lf 385069) (lf 140202833862875) (lf 139654889193596) (lf 385069))) (node (node (lf 11208302727) (lf 139100906021045) (lf 141304224768189) (lf 11208302727)) (node (lf 47830433718291) (lf 1477237857751433224) (lf 3522871) (lf 47830433718291)) (node (lf 106113677893785) (lf 14564384921) (lf 126454307012636) (lf 106113677893785)) (node (lf 7449485359) (lf 123709890961569) (lf 7449485359) (lf 7449485359))) (node (node (lf 92918464454791) (lf 4362592311) (lf 140204578824383) (lf 92918464454791)) (node (lf 963853893275631750) (lf 5436465223) (lf 3359063) (lf 963853893275631750)) (node (lf 99517413499013) (lf 53332555767837) (lf 1474612) (lf 99517413499013)) (node (lf 97318390276241) (lf 1612345848116068390) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 14161191059) (lf 1144019871287689390) (lf 3187075) (lf 14161191059)) (node (lf 972865490711134344) (lf 123709085556881) (lf 3539303) (lf 972865490711134344)) (node (lf 127005338427527) (lf 139103053652125) (lf 117661971955796) (lf 127005338427527)) (node (lf 846776247694688404) (lf 138554371571884) (lf 846776247694688404) (lf 846776247694688404)))) (node (node (node (lf 1409359877) (lf 68723839311931) (lf 2097384) (lf 1409359877)) (node (lf 117108525703317) (lf 1630279) (lf 3490079) (lf 117108525703317)) (node (lf 6509830173) (lf 1540282755446259734) (lf 116558433779736) (lf 6509830173)) (node (lf 1532079) (lf 140202699612375) (lf 1532079) (lf 1532079))) (node (node (lf 11208417415) (lf 106115557073053) (lf 1153060609606910172) (lf 11208417415)) (node (lf 30238247673863) (lf 1794253) (lf 3440961) (lf 30238247673863)) (node (lf 106113677861009) (lf 1008925627905638552) (lf 100066832859176) (lf 106113677861009)) (node (lf 12819226791) (lf 9445746396616225063072) (lf 12819226791) (lf 12819226791))) (node (node (lf 756688309476966532) (lf 69823216705591) (lf 1153061708313116862) (lf 756688309476966532)) (node (lf 1261025489527685140) (lf 14027448519) (lf 3539287) (lf 1261025489527685140)) (node (lf 810742502202318980) (lf 105181121517887267174711324) (lf 123157516910646) (lf 810742502202318980)) (node (lf 12550840499) (lf 1071984270166999238) (lf 12550840499) (lf 12550840499))) (node (node (lf 1220629) (lf 1441187618913386528) (lf 3293443) (lf 1220629)) (node (lf 119857237680274) (lf 14698602707) (lf 3416479) (lf 119857237680274)) (node (lf 1035927981128999046) (lf 53332690034775) (lf 139652204838996) (lf 1035927981128999046)) (node (lf 170428463505430) (lf 140203773452495) (lf 170428463505430) (lf 170428463505430)))) (node (node (node (lf 13221568645) (lf 35738221912093) (lf 17114833147) (lf 13221568645)) (node (lf 99516339626117) (lf 12027736550504854511622) (lf 3424553) (lf 99516339626117)) (node (lf 6509830161) (lf 999917878962176198) (lf 139648178307096) (lf 6509830161)) (node (lf 12685025453) (lf 53332689952801) (lf 12685025453) (lf 12685025453))) (node (node (lf 22541666164743) (lf 139100905971885) (lf 1153060608667254972) (lf 22541666164743)) (node (lf 5838921751) (lf 6241755205) (lf 3342663) (lf 5838921751)) (node (lf 1008911880453062800) (lf 14967070931) (lf 123156577386536) (lf 1008911880453062800)) (node (lf 16040452239) (lf 15637979301) (lf 16040452239) (lf 16040452239))) (node (node (lf 113809185431687) (lf 106115691405495) (lf 17249067233) (lf 113809185431687)) (node (lf 88520954929301) (lf 13893165199) (lf 3375457) (lf 88520954929301)) (node (lf 100617059377319) (lf 139103053766813) (lf 139650191573046) (lf 100617059377319)) (node (lf 12550824083) (lf 7047274537) (lf 12550824083) (lf 12550824083))) (node (node (lf 15944596496389) (lf 141300197728433) (lf 3482023) (lf 15944596496389)) (node (lf 103914654638229) (lf 1531274456545656852) (lf 3473791) (lf 103914654638229)) (node (lf 10920940888539839889416) (lf 69825498701911) (lf 1835104) (lf 10920940888539839889416)) (node (lf 104465887019158) (lf 131407076245678) (lf 104465887019158) (lf 104465887019158)))) (node (node (node (lf 1105927) (lf 106115557187765) (lf 17114816699) (lf 1105927)) (node (lf 7822122132367603810436) (lf 117661570228358) (lf 3326251) (lf 7822122132367603810436)) (node (lf 53330676293661) (lf 123709622509781) (lf 105563585773596) (lf 53330676293661)) (node (lf 15906349229) (lf 1585320401323032608) (lf 15906349229) (lf 15906349229))) (node (node (lf 1677860873) (lf 1564735) (lf 210015244501054) (lf 1677860873)) (node (lf 118207768879239) (lf 13758931085) (lf 3260747) (lf 118207768879239)) (node (lf 11611218085) (lf 68725987057755) (lf 139649252048936) (lf 11611218085)) (node (lf 35737416605737) (lf 127558517031076) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 7674638256168252850312) (lf 140200686117039) (lf 141304224555201) (lf 7674638256168252850312)) (node (lf 119307280490633) (lf 6510223439) (lf 3539297) (lf 119307280490633)) (node (lf 127005875314855) (lf 123709890863261) (lf 126456722931776) (lf 127005875314855)) (node (lf 99517816152213) (lf 1908905) (lf 99517816152213) (lf 99517816152213))) (node (node (lf 46730922074117) (lf 1153027620231151776) (lf 3277077) (lf 46730922074117)) (node (lf 8117414157133615939724) (lf 990910679573217428) (lf 85771570872336) (lf 8117414157133615939724)) (node (lf 1044931881915957412) (lf 8523620447) (lf 138553901154406) (lf 1044931881915957412)) (node (lf 12819341499) (lf 1859763) (lf 12819341499) (lf 12819341499))))) (node (node (node (node (lf 1204357) (lf 1548349) (lf 696373) (lf 1204357)) (node (lf 117108525670547) (lf 14295867589) (lf 3490073) (lf 117108525670547)) (node (lf 1318945) (lf 188022797295686) (lf 98966247473176) (lf 1318945)) (node (lf 163831125229612) (lf 123710025162959) (lf 163831125229612) (lf 163831125229612))) (node (node (lf 13355786375) (lf 106115557138605) (lf 141304224653533) (lf 13355786375)) (node (lf 1677910023) (lf 647245) (lf 3277117) (lf 1677910023)) (node (lf 106113677893777) (lf 15101272277) (lf 1277980) (lf 106113677893777)) (node (lf 11879702695) (lf 141302345441441) (lf 11879702695) (lf 11879702695))) (node (node (lf 92919001325703) (lf 69823350956087) (lf 1153061709118554334) (lf 92919001325703)) (node (lf 963870385950048390) (lf 7449747535) (lf 3424599) (lf 963870385950048390)) (node (lf 12148121765) (lf 68725987057741) (lf 139650057355316) (lf 12148121765)) (node (lf 106114751766673) (lf 128108608413863) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 10403111059) (lf 1581121) (lf 3227907) (lf 10403111059)) (node (lf 972865490711117960) (lf 14430150867) (lf 3285391) (lf 972865490711117960)) (node (lf 127005875298439) (lf 8265136760400524181660) (lf 123159530176596) (lf 127005875298439)) (node (lf 103366241058964) (lf 1957999) (lf 103366241058964) (lf 103366241058964)))) (node (node (node (lf 2483200005) (lf 35738221977645) (lf 2097368) (lf 2483200005)) (node (lf 99516071190661) (lf 5839118407) (lf 3522847) (lf 99516071190661)) (node (lf 4362346521) (lf 1540282755446259734) (lf 117657945423896) (lf 4362346521)) (node (lf 12483674284) (lf 140202699579599) (lf 12483674284) (lf 12483674284))) (node (node (lf 13355901063) (lf 139101174472877) (lf 1153060609606910140) (lf 13355901063)) (node (lf 47830433718279) (lf 1794255) (lf 3506497) (lf 47830433718279)) (node (lf 123708011454617) (lf 6241869851) (lf 105564391079976) (lf 123708011454617)) (node (lf 11745419407) (lf 1892579) (lf 11745419407) (lf 11745419407))) (node (node (lf 86321394720901) (lf 8523341883) (lf 1148555359906676926) (lf 86321394720901)) (node (lf 1261021641035644936) (lf 14966989007) (lf 3277149) (lf 1261021641035644936)) (node (lf 1368103) (lf 123709890978005) (lf 126456051843126) (lf 1368103)) (node (lf 12148170899) (lf 1071984270166999206) (lf 12148170899) (lf 12148170899))) (node (node (lf 15944596496403) (lf 106115691421873) (lf 3326211) (lf 15944596496403)) (node (lf 119859250954395) (lf 14430134419) (lf 3359103) (lf 119859250954395)) (node (lf 1035927981531652230) (lf 69825498701915) (lf 123159664394326) (lf 1035927981531652230)) (node (lf 170427993604118) (lf 140203773452463) (lf 170427993604118) (lf 170427993604118)))) (node (node (node (lf 11074183301) (lf 68723839311917) (lf 16980599003) (lf 11074183301)) (node (lf 117110136348821) (lf 127008023109831) (lf 3457321) (lf 117110136348821)) (node (lf 6510092321) (lf 999917878962176150) (lf 92369446043676) (lf 6510092321)) (node (lf 15906250925) (lf 1585320401457348640) (lf 15906250925) (lf 15906250925))) (node (node (lf 1677795335) (lf 139100905971869) (lf 2089087) (lf 1677795335)) (node (lf 100615582834835) (lf 14027432133) (lf 3424585) (lf 100615582834835)) (node (lf 1351717) (lf 16846119067) (lf 126455112319016) (lf 1351717)) (node (lf 8781505959783715618958) (lf 15906414757) (lf 8781505959783715618958) (lf 8781505959783715618958))) (node (node (lf 6493974569610265067656) (lf 140200686117051) (lf 17249067201) (lf 6493974569610265067656)) (node (lf 119307280507029) (lf 16040845519) (lf 3440993) (lf 119307280507029)) (node (lf 96218610196615) (lf 123709890928845) (lf 116561118134336) (lf 96218610196615)) (node (lf 837769598330101906) (lf 1908967) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 29139004497941) (lf 141300197728417) (lf 3514795) (lf 29139004497941)) (node (lf 6936696433977169445004) (lf 117112149942421) (lf 3506559) (lf 6936696433977169445004)) (node (lf 10920940892388331929608) (lf 6510338135) (lf 138553498501216) (lf 10920940892388331929608)) (node (lf 100617260679318) (lf 139654017433774) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 1006706695) (lf 106115557187741) (lf 1144052860663316666) (lf 1006706695)) (node (lf 1237015) (lf 126457663250566) (lf 3359031) (lf 1237015)) (node (lf 53330676293657) (lf 14564384981) (lf 116558702215196) (lf 53330676293657)) (node (lf 15906218125) (lf 123710025179345) (lf 15906218125) (lf 15906218125))) (node (node (lf 2751602697) (lf 35738356244535) (lf 1720444884026638398) (lf 2751602697)) (node (lf 118209782161559) (lf 15906611405) (lf 3293515) (lf 118209782161559)) (node (lf 99517145063557) (lf 53332555816989) (lf 100067638165556) (lf 99517145063557)) (node (lf 35737416572945) (lf 129757540286628) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 1812111379) (lf 140200551866551) (lf 17248821441) (lf 1812111379)) (node (lf 720660063086346376) (lf 6510223437) (lf 3408231) (lf 720660063086346376)) (node (lf 127004935774343) (lf 139103322218653) (lf 1572928) (lf 127004935774343)) (node (lf 103366241173668) (lf 16980484301) (lf 103366241173668) (lf 103366241173668))) (node (node (lf 46732801155093) (lf 1153027620231053472) (lf 3375385) (lf 46732801155093)) (node (lf 8117414157133615890572) (lf 972894631594852500) (lf 123154966773776) (lf 8117414157133615890572)) (node (lf 1044928033423917192) (lf 69825364451415) (lf 139653412798566) (lf 1044928033423917192)) (node (lf 12685107355) (lf 1728691) (lf 12685107355) (lf 12685107355))))) (node (node (node (node (lf 1204359) (lf 35738222026805) (lf 17248887001) (lf 1204359)) (node (lf 117110136283283) (lf 14295801989) (lf 3522841) (lf 117110136283283)) (node (lf 2214830105) (lf 188022797295638) (lf 100065759117336) (lf 2214830105)) (node (lf 1433773) (lf 140202833862871) (lf 1433773) (lf 1433773))) (node (node (lf 11208351879) (lf 106115557138589) (lf 141304224653501) (lf 11208351879)) (node (lf 3691192343) (lf 181425459019852) (lf 3350935) (lf 3691192343)) (node (lf 123705863938193) (lf 14564368537) (lf 138548935098396) (lf 123705863938193)) (node (lf 12819243183) (lf 9445746397716005191840) (lf 12819243183) (lf 12819243183))) (node (node (lf 84122371432581) (lf 69823350956079) (lf 1153061709118554302) (lf 84122371432581)) (node (lf 1253401) (lf 6375989319) (lf 3473751) (lf 1253401)) (node (lf 11611185285) (lf 53332555702301) (lf 105565330604086) (lf 11611185285)) (node (lf 864788446912544936) (lf 127008828350631) (lf 864788446912544936) (lf 864788446912544936))) (node (node (lf 14161207443) (lf 1441187619047702560) (lf 3252619) (lf 14161207443)) (node (lf 10404369013426366930962) (lf 14698586323) (lf 3482023) (lf 10404369013426366930962)) (node (lf 819750800968704134) (lf 9298167940976811278492) (lf 1736788) (lf 819750800968704134)) (node (lf 1499191) (lf 69826438291535) (lf 1499191) (lf 1499191)))) (node (node (node (lf 10000343173) (lf 35738221977629) (lf 1900760) (lf 10000343173)) (node (lf 117108257235077) (lf 6912925767) (lf 3178789) (lf 117108257235077)) (node (lf 6509830169) (lf 119311441748167) (lf 123155503644696) (lf 6509830169)) (node (lf 3288703013) (lf 1144037465621479630) (lf 3288703013) (lf 3288703013))) (node (node (lf 13356032135) (lf 139101174472861) (lf 1153060609606779068) (lf 13356032135)) (node (lf 47832447000599) (lf 14631420108) (lf 3522881) (lf 47832447000599)) (node (lf 123708011454609) (lf 14967087323) (lf 116559507521576) (lf 123708011454609)) (node (lf 16040452263) (lf 15906709701) (lf 16040452263) (lf 16040452263))) (node (node (lf 95118293082253) (lf 8523341879) (lf 17249067261) (lf 95118293082253)) (node (lf 1261025489527685128) (lf 14966972615) (lf 3293533) (lf 1261025489527685128)) (node (lf 56628003282983) (lf 123709890977949) (lf 1490998) (lf 56628003282983)) (node (lf 12550856883) (lf 1044962122311188646) (lf 12550856883) (lf 12550856883))) (node (node (lf 29138736029715) (lf 141300197744801) (lf 3350935) (lf 29138736029715)) (node (lf 119859250946194) (lf 981902380739747986) (lf 3383707) (lf 119859250946194)) (node (lf 1384489) (lf 6510338139) (lf 1753174) (lf 1384489)) (node (lf 1396149973036613654) (lf 131407143362735) (lf 1396149973036613654) (lf 1396149973036613654)))) (node (node (node (lf 13221666949) (lf 68723839311901) (lf 16980598971) (lf 13221666949)) (node (lf 117110136283269) (lf 118211393151111) (lf 3260715) (lf 117110136283269)) (node (lf 35736342732825) (lf 972895731106496662) (lf 98966515908636) (lf 35736342732825)) (node (lf 12684992677) (lf 12986944728738600452128) (lf 12684992677) (lf 12684992677))) (node (node (lf 22541666164741) (lf 7084401006900703232156) (lf 210015244632158) (lf 22541666164741)) (node (lf 118207768879251) (lf 14832738501) (lf 3457353) (lf 118207768879251)) (node (lf 1315079681447600132) (lf 1810525) (lf 1376296) (lf 1315079681447600132)) (node (lf 1450033) (lf 129757943185604) (lf 1450033) (lf 1450033))) (node (node (lf 7674566190327676371080) (lf 106115691372719) (lf 17249050849) (lf 7674566190327676371080)) (node (lf 119307280507017) (lf 16040714383) (lf 3490145) (lf 119307280507017)) (node (lf 127005338443943) (lf 139103322218709) (lf 117660629778496) (lf 127005338443943)) (node (lf 1482805) (lf 15638257833) (lf 1482805) (lf 1482805))) (node (node (lf 46731190542357) (lf 141300197630113) (lf 3547567) (lf 46731190542357)) (node (lf 8117288054694580748428) (lf 119311307415701) (lf 3539327) (lf 8117288054694580748428)) (node (lf 128104447402121) (lf 69825498701903) (lf 139653010145376) (lf 128104447402121)) (node (lf 104465886920854) (lf 2056403) (lf 104465886920854) (lf 104465886920854)))) (node (node (node (lf 2617319431) (lf 139101174472891) (lf 2072701) (lf 2617319431)) (node (lf 1677910035) (lf 1477224662940811272) (lf 3424567) (lf 1677910035)) (node (lf 53330676293649) (lf 119311441764505) (lf 117658213859356) (lf 53330676293649)) (node (lf 4228259887) (lf 123710025179297) (lf 4228259887) (lf 4228259887))) (node (node (lf 2751668233) (lf 69823350956091) (lf 141304358887615) (lf 2751668233)) (node (lf 118209782145171) (lf 14832738445) (lf 3342667) (lf 118209782145171)) (node (lf 12148088997) (lf 53332555767885) (lf 123157382692916) (lf 12148088997)) (node (lf 106114751783081) (lf 1892455) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 1812127763) (lf 140200551833775) (lf 1157564759124213952) (lf 1812127763)) (node (lf 972865490711134356) (lf 6510223377) (lf 3457383) (lf 972865490711134356)) (node (lf 100617059360903) (lf 139103053717709) (lf 138551351017536) (lf 100617059360903)) (node (lf 103366241173652) (lf 16980484269) (lf 103366241173652) (lf 103366241173652))) (node (node (lf 83418980840616371454885892) (lf 1153027620096835744) (lf 3408153) (lf 83418980840616371454885892)) (node (lf 10551960982613844508694) (lf 990909030104334484) (lf 1179664) (lf 10551960982613844508694)) (node (lf 1044931881915957384) (lf 8523604055) (lf 2064508) (lf 1044931881915957384)) (node (lf 16845873339) (lf 137454121795762) (lf 16845873339) (lf 16845873339))))))
set_option maxRecDepth 65536 in
private def p2613685 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1616084824304cd 0x13522c3c28f0609 0x162e240858989d2 0x7240f9458d872a) (w 0x24c09e81e48b1f 0x164e127843a8b23 0x95612a825b0319 0x11f423c84c30615)) (q (w 0x165e1ba8595819e 0xc4a2ccc22703bd 0x13bc261459b871a 0x11cc26f83c28b3b) (w 0x5441858473898e 0x12722cfc28f07a6 0x168e23e85a189de 0x164a2d2c0cb03d6))) (q (q (w 0xfec1e645a786f6 0x16ae05780ca8b53 0xabc028805300b1 0x16b61fb844480a7) (w 0x3dc07e81fd01dd 0x7f62ce847c81ef 0x13c421d45af860e 0xbea2d8c4c508e2)) (q (w 0x7aa2d9c42b07ee 0x104c21545b58166 0x20404680088b6f 0x16ee27784ec8b73) (w 0x2cc1bf85b1060d 0x16de22785b68b7b 0x16fe22c84570ab1 0x16fc2ba845d0abd)))) (q (q (q (w 0x104c228842e8b7f 0x170e209842e8b83 0x134a2e2c2290b81 0x172627685c789de) (w 0x13ac26045cb8732 0x13ae2e384c28983 0x56c1e745c7860a 0x135e26c84d68b9b)) (q (w 0x17461cc85cf895a 0x12a22e9c4130859 0x168425445d589de 0x176609c818c8baf) (w 0x176e2a180910acd 0xa9c24c84d10979 0x5640fa45dd830a 0x17860e681de8bbf))) (q (q (w 0x7922f1c0870011 0x8a421745e58272 0x614237849a8bcf 0x17a617282fa8937) (w 0x6322f5c235085d 0xd8417d45ed882e 0x17c60e481de8bdf 0x77a2f9c1910319)) (q (w 0x54c0fb45f5846a 0x97612e818c8bef 0x102a276c5d509d9 0x12640c245d5889e) (w 0x17e61ae85ea8933 0x134c23c84c3060d 0x48c04480e48bf7 0x17d60e485f48bfb))))) (q (q (q (q (w 0x17fe05c80b50011 0x99a0eac18b03a9 0x25c2f146018bae 0x180e14382fc8bc7) (w 0x7a2302c24503d1 0x181e12286018c02 0x182624984e90955 0xc12305c2b907c5)) (q (w 0x7a425084750992 0x1312306c24506e6 0x1846278860f89d2 0x9a2309c3c5081d) (w 0x185e08a86158492 0x135425ac4e90969 0x186e1cc82a10c33 0x127a30ec4130889))) (q (q (w 0x13e224fc4f109d2 0x6641f1461f807a 0x7920ccc3b70776 0xee41dd842705ee) (w 0x8cc0c64621827e 0x18960ef86238446 0x7b2313c5d903c1 0x782314c479093a)) (q (w 0xdcc182462b8392 0x18be195840e8c5b 0xee2318c1cb0319 0x105c1ff463387ba) (w 0x5140ee41d383a6 0x18de2e4843a8c6b 0x18e6124837b0732 0x792236c46f08d9)))) (q (q (q (w 0x654305446f840a 0x4fc1dc81810776 0x18f604180088c77 0x132231fc1cf07fd) (w 0x20c2f0464189b2 0x190e0e7818c8bc3 0x102a282c58f0a09 0x173c1334645878a)) (q (w 0x171c1ca45cf872a 0x191e27583948b8f 0xc22324c31d0811 0x7bc25084750992) (w 0x11d425081ec8c97 0x193618581ed8992 0x193220dc41b0319 0x2a42cb464d815e))) (q (q (w 0x6de0db826a8b2f 0x121a2a3c64d0a8d 0x1dc28b448788ee 0x119c23280008c9b) (w 0x119e2c680d088cb 0x16360b0864303e5 0x124a321c1c903b9 0xffa249c39b0b12)) (q (w 0x6342c681cf0402 0x11dc251458982c2 0x128e0e6800888ef 0x128a327c1df0b22) (w 0x19460f281df0292 0xa22329c1450c85 0x195e00986558572 0x6f416f849302e1)))))) (q (q (q (q (q (w 0x5c608e803f09fe 0x632249c4b9054d 0x8840c644b98436 0x193e32782218462) (w 0x7940ef813d0945 0xfe40ff86268947 0x196601f85368c4f 0x196e2c0844f0afd)) (q (w 0x197e1e2865d8816 0x240c682ed03a5 0x150a09dc1410276 0x12c02c4141880a) (w 0x74e00c82b50576 0x77a15ac01503bd 0x7541ff4661832e 0x5242c4842102ce))) (q (q (w 0x1400c8147076e 0x14941a18170828f 0x6b40d2808303a6 0x59c1db81df055e) (w 0x16242108423082a 0x5040e6814507fe 0x157429b81470012 0x14441e3802f029a)) (q (w 0x191422c8135052a 0xf14207830f0622 0xf1c017813a826b 0x102a09ac13502ae) (w 0x1274302413b88b2 0x14920a3c47d08f2 0x1ac03b84a3046a 0x105c0e583fe82e3)))) (q (q (q (w 0x60427f81c3031a 0x5c406880310076 0x153c187811d028e 0x5340a0840f0aba) (w 0x100432f83c7005e 0x55c0ad81350a22 0x12da01dc3c50276 0x19320b8c48309ce)) (q (w 0x18cc15741d380fa 0x108e1ef83b883ab 0x162225bc0a703dd 0x16261e383c50846) (w 0x16220eac2eb03a9 0xf140ea840f0622 0x3420eac295078e 0x7a603e81e90b46))) (q (q (w 0x344035846f0c0d 0xfc0f48543028e 0x153c29b811d048a 0x53420584590aba) (w 0x47408c851a828f 0xec0ea814683d3 0x1444200865f026a 0x168c067403b878a)) (q (w 0x130423f413583de 0x118c2308000828f 0x118612784b683ab 0xee200803b0afd) (w 0x18f20f6c1ed0611 0x88432181df002a 0xe4431744638392 0xee01d82f1078a))))) (q (q (q (q (w 0xc22237c4e70929 0x11fe05785ab03fa 0x59a231c16108c5 0x2ac06744958c9e) (w 0x16260878596896f 0x12ac240c4e90901 0x16ae12181ee89d3 0x181e1b986470c59)) (q (w 0x151a316c413088d 0x159a2a3c55706e6 0xd44157463d8076 0xb9418a435f86be) (w 0x193618e856e8c8f 0x18fe0c684210c7d 0x165a327c4590ab9 0x193c08e8537007e))) (q (q (w 0x18f4145831d0ade 0x103c0ad85110c8a 0x18342b74597878a 0x151c32fc28b0a9e) (w 0xa2c2cb8613063a 0x191422c8511029a 0x191420f865b0c7a 0x55c31184a28a8f)) (q (w 0x59c0e486248b2f 0xbfc00980088c27 0x7840c083fd039a 0x178c25181390326) (w 0x4f417480088c4b 0x18c42f181e107fe 0xab424a83670c4a 0x189c18e829b0552)))) (q (q (q (w 0x56c0ab84a3081e 0xbc2f183c7078a 0x1134303853a86cf 0xd240c681ff03f6) (w 0x77c28a81970232 0x59c0e484630c56 0x118e1e4802f0516 0xffc17481490011)) (q (w 0x11d425085aa892b 0x14b418480af0992 0x78424a841d08aa 0x14ac05785e30516) (w 0x11c427885a688eb 0x14ec1b9830b098a 0xa2c23a83f9089a 0x2bc14d82cf055a))) (q (q (w 0x6ac0b085310a56 0xa6c16784630316 0x534207831d0a62 0x14441e383c9078a) (w 0x14e4322802f0bc6 0xf262a3839106ce 0x24231c2870775 0x178c0f081cd08e3)) (q (w 0x11d40ec849488eb 0x11d601783c5078e 0x33a251c4c30611 0x11e423e84c3807e) (w 0x15bc08e80af0946 0x11d420e84550aba 0x14441e2828b0816 0xab40c583c90a8e))))))) (q (q (q (q (q (q (w 0x5842a7802f0536 0x11d618e840e8793 0x19421e4c3c50792 0xf2601783c90bc6) (w 0x65c0c681ff0929 0x59c0e4862b03be 0xe442f183670792 0x159c2a383c7005e)) (q (w 0x1e4068403b8076 0xd9e01f8594832f 0xf2618584eb0731 0x15fa0b8c171019d) (w 0x12562a384798806 0xffa251c2870601 0x150a262c2e903a2 0x103a01dc03b092a))) (q (q (w 0x18342a74495864e 0x1574191856f0cb6 0x11642cb861302c2 0xf14207828b029a) (w 0x15fc01d802f0b72 0x13261e2840b0a86 0x103a275c4050ad1 0xec1e2852d8646)) (q (w 0x165e20284c88a8f 0xee421182ef0c7d 0x181e1448019000a 0x73c00282ef07fd) (w 0x10841ef818d0296 0x15a430383b70776 0xa6c15482ad0b2e 0x5840eb802f0a8e)))) (q (q (q (w 0xf141e384c902b6 0xf1424a83c50816 0x13bc24841cf8076 0x53432f43c7893a) (w 0x15520e7c547039e 0x17ba248c459080a 0x1254248449d85d2 0x13be12785bc8923)) (q (w 0xf140e784910815 0x15aa0e7c4c90076 0xec1e28495080a 0x73c205844f0992) (w 0x10142b141cf878a 0xec24a84ea8923 0x73e0e784c9078a 0x73a264c1ad00a9))) (q (q (w 0x89425c41cf8802 0x13ae0a481e08973 0xf1424a81cf0acd 0xae41dc403b8076) (w 0xae6194840e839f 0x15ca1e2c2e505f9 0xec322858108a6 0xdfc124843a8a8f)) (q (w 0x16f6059864a8b2f 0x914303c0a70269 0x10b41d881dc8c27 0x9ec1ef82548c4b) (w 0x189e2098229085a 0x772318c3210819 0x65421683f90322 0x18fe192840c8c7b))))) (q (q (q (q (w 0x19160c3818904c5 0x192e1ea83ad079d 0x194600280030185 0x190a318c45d0c61) (w 0xc4a15ac1c9056a 0x102a32fc2eb0702 0x199622e866387aa 0x87610e822b0319)) (q (w 0x8ae016802f03e9 0x1772333c2d107e9 0xf32334c3e707d2 0x8c071466b875a) (w 0x39400881e08cdb 0xdfc2c9466f811a 0x9fc12b821c8ce3 0x139c26f421d84fa))) (q (q (w 0x69405c816889bf 0xbf2273c1f103e6 0xf5420743b38766 0x19d604481e48ce7) (w 0x77a33bc1a504f9 0x1844183467987f2 0x191e18d86468c23 0x19ee007801103c9)) (q (w 0x17ca33ec28f0add 0x184433845f3834e 0x72c2f9461186fe 0x19c613f81df03ca) (w 0x77233fc09105f9 0xfec0f0468187f6 0x19fe172867e8d07 0x142342c1a9088d)))) (q (q (q (w 0x11b400040518582 0x95c33b81f088db 0x1a1e059854e8cef 0x972131c1fb04c5) (w 0x62c11c425d84be 0x1a2e0d781f08d13 0x1a36209825f088e 0x7242c781ab03e9)) (q (w 0x13b6276843c8d1f 0x98e2c7868f04c5 0x13aa330c66103c1 0x12c42574691811a) (w 0x72413181de895f 0x724346862284c7 0x8c01380548d27 0x1a5601581f080ab))) (q (q (w 0x63234bc35705f5 0x18b210fc22d043e 0x123234cc21f0352 0xebc215448d8962) (w 0x154410b85188963 0x15ec10b85228a33 0x8a4338827a8d37 0x7240e680c48ce3)) (q (w 0x19fe18f867e818b 0x16aa2ccc0890b31 0x8cc31e469d8166 0x184e08686128467) (w 0x2139c2730d31 0x11a4000446b88d6 0x61624b81848003 0xa9a234c4bb054d)))))) (q (q (q (q (q (w 0x12fc1534497897a 0x121626c8484854f 0x2245c4d90915 0x13940c2400189ca) (w 0x11a62728468830b 0x11aa25dc4d1099d 0x134424b446b89a2 0x12262538488892f)) (q (w 0x18e2253c58d03ed 0x9b413944bd822a 0x9ce1ed863a84db 0x14a25fc4510c4d) (w 0x90c2da40538006 0x134623b81ea899f 0xe0e1c18389055d 0x9821c4c25d03e5))) (q (q (w 0x104c30e84490362 0x72409e81e089b3 0x9b412d827c89cb 0x7d210fc27b043e) (w 0x51c179405580aa 0x51e1a1807701a2 0x10cc21781950bd9 0x9b618e840c832b)) (q (w 0x63213ec4130891 0x11920e2c1c50382 0xdb421d458d8142 0xdbe1b783948b6b) (w 0x16d42f6c5c90729 0xe52313c33906da 0x18ee19c863986da 0x32a19cc33906dd)))) (q (q (q (w 0x12921b7c071013e 0x11ea0c2c219030a 0xcf431c40018002 0xcf604a82fa8433) (w 0xaf4217447b86c2 0x18e6228827c894b 0x1632126c24d0875 0x68c21c458d8156)) (q (w 0x2fc004419f833e 0x403f41a38182 0xb1c16483c08003 0xb1e11485f080ff) (w 0x190a164c2db0925 0x64004463d8452 0xce01984b68d33 0x1262006c00d02e5))) (q (q (w 0xa8a25bc1b90376 0x5d2151c3990c32 0x99a304c2690c12 0x13b41344619895e) (w 0x1a7e2d081ea89db 0x29c06785a308c1 0x118424f85a68b47 0x127e2f6843a88c3)) (q (w 0x169e1bb836d092d 0x17b61bb836d0925 0x1a86172831d05f5 0x174a303c2430c0d) (w 0x162c1cc45d3889e 0x12a634f84a88b17 0xf3c1e581af02cd 0x1a8e0d883f28d3f))))) (q (q (q (q (w 0x10da252c4a50ba5 0x1032352c3950b92 0x12cc14946a788be 0x29c12181ea8527) (w 0x12ce145831283d7 0x40a03fc07f0731 0xf02354c0a70486 0x1fe03f82c50586)) (q (w 0x7c2161c3790731 0xe2c18942c582a6 0xf0605385aa86f3 0x10d41e585470799) (w 0x151e191840c886b 0x10322d5c4570819 0xca42d546ab88a6 0x1abe1ab83008d5b))) (q (q (w 0x1aaa10fc259043d 0x115420646b18652 0x7d401180e08d67 0x17ee2fd83948d6b) (w 0xc522e3c28f0b8d 0x114410f46b7817a 0x1ae6228862c843f 0x103235dc04701c9)) (q (w 0xb3c14e46bd88b2 0xbb418b86bf862a 0x10405d80e28d83 0x37c01080e48083) (w 0x39413a81e48d87 0xbfa362c0130032 0xfe41fe8431076a 0xec421642ff83be)))) (q (q (q (w 0xf2c01d83cc876b 0xf541d683b68077 0x1a2e0d8868a8863 0xc5a363c09709d5) (w 0x1a542c746c985ca 0xac0b446958392 0x8bc1b085c08d97 0x18401580088b83)) (q (w 0xea366c1f303e2 0x9b2367c3d5075a 0x71413f46d188b2 0x1a2c20d4125824a) (w 0x71612e844b0892 0x112231ac2250c69 0xc6c2f446d388aa 0x1b5e2ce83088dab))) (q (q (w 0x194a36cc3570865 0x30436446db8462 0x1b7605783088183 0xbea36fc3ad07fd) (w 0x51a370c2f9002e 0x73434c41478232 0x16c234cc1e503be 0x132a2d8c373048a)) (q (w 0x4fc0f244d189a2 0x1b9627a843a8dc7 0x10ca075c12301d5 0x8bc2174433845e) (w 0x104c116842c8dcf 0xf7c2e9422d87be 0x17e622b85f88dd3 0xc5a375c1fd0195)))))))) (q (q (q (q (q (q (q (w 0xc52167c315059e 0x1bac18646ed863a 0xbec15b82fc8dd7 0xbee22a840a856f) (w 0xe5217ec4a904cd 0x84430044a9822a 0xca420642118486 0xf54204460188ba)) (q (w 0xc36057830c8ddf 0x1bc6189802d0629 0x16aa14bc2970631 0xc7437846f38642) (w 0x122c25046f585ca 0x7ac12180ff0def 0xf6c20541eb814e 0x1bee1d784088df3))) (q (q (w 0x1122357c5b30d5e 0x1832351c4450d46 0x122c372460d82a2 0x22c2f740ff81fe) (w 0x17be172831f0917 0x7aa372c3f70de1 0x43413341eb821a 0x73417680688dfb)) (q (w 0xa5a034c0b70102 0xeb41dd42978176 0x1bfe1fb842a85db 0x1bc2380c19b07c5) (w 0x91421c470385d6 0x109c00b81e48e0b 0xeec1dc86330512 0x10f2319c13f08ea)))) (q (q (q (w 0x46c13345cb8b96 0x1c2616884448e0f 0x3e2385c29d0625 0x17a207cc1230112) (w 0xc522f4c091063e 0x2e435a470d85d6 0x1c3e227840c8d6b 0xbe2388c3270819)) (q (w 0x56c0fa471386ae 0x1c5e04881e08e2b 0x78238cc2ab071d 0x7d238dc13f0102) (w 0x4fc315471d8392 0xbde17b83ba8e3f 0x77609f81cb03b9 0x52a390c3250811))) (q (q (w 0xeb42e640198032 0x66c0fd818c8297 0x159a391c42f0856 0x1d403e852506c2) (w 0xde6175837880fb 0x52a338c4590ce1 0xb5c1f9414b87ae 0xdcc18341b38366)) (q (w 0x1284320830685af 0x16616c80588943 0xb6601f828f0b11 0x10ea162c2570589) (w 0x3c0be443b86f6 0x584335400f827a 0xf1e1e38604827b 0x103a2c4c3230ce5))))) (q (q (q (q (w 0x114c205460587b6 0x1c96168829a8cd7 0xf6c17d4727879a 0x1cae1ae842e8e53) (w 0xb5a390c4570e41 0xb341d545b18b62 0x1cb6158834a8757 0x1bb235cc2590d71)) (q (w 0x114411646ed85ca 0x3e611380f8845b 0x1b02354c10d0d51 0x104c25246c1800e) (w 0x1b1600b86c4894b 0x1c6a319c3db0c65 0x113c252471b839a 0x187e01f861e8e5f))) (q (q (w 0x17ae20a83530bd5 0xa3c06681fd0db9 0x32a0fec0af007e 0xa3c18445af8b5e) (w 0x4de0c781368613 0x37a0c7c08d0d75 0x13ea35dc0b70102 0xe9a089c10b0226)) (q (w 0xbc18c43ab8756 0x9418c47318056 0xac41ca47338042 0x92437e43958732) (w 0xc74193850c8dfb 0x158c191850a8a1b 0x144419385668a17 0x10ee124843a8ac7)))) (q (q (q (w 0x1cb4234c4690999 0x142e286850a899b 0x13da286c5a903e9 0x92421d86198c32) (w 0x16ba396c1150877 0x12da39ac077015e 0x8f6133826b047a 0x5ea39bc22d04a9)) (q (w 0x16ba39cc17f0022 0x8da39dc10d0152 0xf3a39ec1870316 0x124a39fc15d0532) (w 0x16123a0c37106d6 0xd0425445858bae 0x1d0e012829a8baf 0x1c2a3a2c4870199))) (q (q (w 0x7ca3a3c6f505ca 0xeda365c1f10d96 0x19b200cc3b90032 0xc8414d402b8056) (w 0xd5c17286e0876f 0x1b5e14786d68cdb 0x1d26103820d0935 0x1d2e10582150bb9)) (q (w 0x16523a6c11d04d1 0xa723a7c10d0152 0xa414e4751805e 0xc361b9830c8ea7) (w 0x10da3aac0a10195 0xe6a21bc37707ce 0x4dc0ba433f867e 0x2242fa413782e6)))))) (q (q (q (q (q (w 0x8a422d827e82e7 0x1d5e0b283ce88b7 0x94e12982570319 0x2c006475983e6) (w 0x18e612c8638801b 0x12623adc3d705d9 0x190a106c207041a 0x4fc3ad475d827e)) (q (w 0x97411085e48eb7 0x24c00445e584be 0x24e28080838106 0x5e22efc1c90bbd) (w 0x72438a475f8042 0x1d8e03080088ec3 0x179e11486790bcd 0x1c6038807b08d9))) (q (q (w 0x1ee2bd86230eb9 0x5760ae83d702f9 0xf3a176c13f05d9 0x19aa1ebc3d90e4e) (w 0x1dc287472787b6 0x1d6413147658a42 0x12e23acc1c90cc2 0x1d7c06142c5858a)) (q (w 0x8840a981f1034e 0x2e404d475f8392 0x18ba3b3c0610006 0x17da317c3db0e4e) (w 0x17de11284b904a6 0x170a162c1c90589 0x115c39545c3889e 0x17340d886668e57)))) (q (q (q (w 0xfec0fb83d90b52 0x1d7c3ae476983ea 0xf64205475f827e 0x102c22b857e8ed7) (w 0x354195476d87b6 0x1dbe1ed871f081e 0xbc420083030eda 0x137c27985968edb)) (q (w 0x1ec0a6828f0786 0x1db43b0868f03ea 0x157a03dc4010392 0xb140a984f38c46) (w 0x3543af809b001e 0x1c7c3ae840f00c2 0x3e18182f107b6 0x1a3c3ae85f709e5))) (q (q (w 0x3e200807b001e 0x1c9c20584570b05 0x18ba03dc76f07b6 0x160c0c9818101b6) (w 0x7ec31182210472 0x1c7c09f875d081e 0x1ec2c7868f07b6 0x1ec162875c80f7)) (q (w 0x100418182f1001e 0x11cc36e400f8a86 0xdd408a85fa80f7 0x8d433a409b8166) (w 0x1a04211818c81ab 0x6040d2862303ba 0x11400441dd82fa 0x66c30542c58092))))) (q (q (q (q (w 0x1b8c34183bb0772 0xee2211c13f07b6 0x13ce1dd84738caa 0x160e044822103c9) (w 0x1d0215cc3db0571 0xa0414180b108ca 0x19041798309060a 0xf0c26e84e10982)) (q (w 0x6c0ae857b051e 0xd0c035808d0012 0x15d42c185270846 0x5f415c814d034a) (w 0x4fc38d82c50302 0x3c200855107b6 0x1a0c21383b88037 0x4fc0ee40b183ca))) (q (q (w 0xf6c38d82c502bb 0x1d14265401b8036 0x17e411a867883bb 0x9cc32b83b88507) (w 0x4fc1ed83ad05da 0xee400b86548573 0x10042bd40178776 0xbb62008550858b)) (q (w 0x5340be80310199 0x131c24384df0786 0xbb405786dd0996 0x4fc28882c5051e) (w 0xae41ed842300d6 0x102c195845705e2 0xc0c17883db081e 0x1762007c01b001e)))) (q (q (q (w 0x8840ef81e50396 0xd3c1ad82ae8037 0x3e00785428063 0x11f2066c2890331) (w 0x1344184417d8dae 0xbb60ad83d6858b 0xbce0a5802d075a 0x16a2007c405001d)) (q (w 0x56c38a81f7087e 0xd3e1158008860b 0x1cea182c3d90609 0x434065435b86ea) (w 0xdd425084ce8787 0x108e1bf873a87af 0x6521e1c0a90785 0x198c2b84427834e))) (q (q (w 0x1286117872a887f 0x1a8a260c3d50a99 0xcbe1b282ad065e 0x104c22382d504f9) (w 0x131e1ea85d486cb 0x7940ef83f90769 0x13462058543076b 0x134426ec2290a85)) (q (w 0x105c0e5862489a3 0x150c119c233031a 0x102c13d827f034e 0x144435e80d909ba) (w 0xcba06cc40509a2 0x1cbc21783b50112 0x1572197c3d50826 0x1c9434f40d981b2))))))) (q (q (q (q (q (q (w 0x36632780d889a3 0xc0c178832b0819 0x36422c8391018e 0x13860ee830689bf) (w 0x536145814d0c95 0x13820eec1dd0611 0x1af2184c0a906fe 0x116433144e18656)) (q (w 0x179c1d1840c8aa3 0x116403585430ce2 0x15040fe853c8af7 0x116c0e0823283fb) (w 0xc22097c229025e 0x7f4205812f0c3e 0xbc427085510af6 0x101422c80c70606))) (q (q (w 0x14d412782c4825f 0x14ac20580af07aa 0x652097c459025e 0x4a410e83f90cee) (w 0x145c117872b06ba 0x11640358077058e 0x4a401f83088253 0x1b340a282528253)) (q (w 0x724163863d056a 0x138409485290452 0xc0c1788405025e 0x4a606c80c7001e) (w 0x2a41bf81070b5d 0x151411481de825f 0x74a0cac3f90826 0xaba0e0c22f0452)))) (q (q (q (w 0x74c12a835306ca 0xec40f241d38a8a 0xaf41ef81d30816 0x65422c842f085a) (w 0x7720cac1c100d6 0xfc2be81c18152 0x74e22c840b07aa 0x706260803f0381)) (q (w 0xf5401f81dd0af9 0x1cd20eec4590816 0x145c13e810706d2 0x116429f84a104aa) (w 0xe8c25f41078826 0x171420684e103fb 0x6540ee822d020e 0x31c18182f1015e))) (q (q (w 0x137c094845901b2 0xe7c10f4107880a 0x6540e981c10c72 0x41c206840b09c2) (w 0x364063830305e2 0x366202812908b2 0x14a42e281fd0819 0x36429d8533080a)) (q (w 0x3c22c812909be 0x6bc1f9400f8aba 0x3c1e8813a81b3 0x94c0f8400f8aba) (w 0x4a608b8520820f 0x18b209dc28f0c19 0xd8c215419587e6 0xc26841c187ba))))) (q (q (q (q (w 0x776093805a83a7 0x8da0cac3650329 0x72434841fd83f6 0x8a618d866c843b) (w 0x1782116c31d0e8d 0xd8417f4233846a 0x8de11a809503ca 0x4ba13ec4570c7d)) (q (w 0xf5432e412f80ee 0x1ba412e42b5883e 0x113c34686cb0d26 0xad40a085810392) (w 0xbfe1ad800e857b 0x54414782430b79 0x90e007854f0af2 0x14cc08b85f90a29))) (q (q (w 0x104c00782ff08fe 0x14541a1809a85ff 0x1754299832f046a 0xa3c17f85030d62) (w 0x113c12185350a56 0xbc415a82bd0b02 0x3a04dc141001e 0xf9435242358846)) (q (w 0xdcc367811b0686 0xcac0b985730a4a 0x3c18182f10ce6 0x46c1a185c68487) (w 0x15cc292857906e6 0x8d4121851102e6 0x1442121c54f001e 0x13bc12182350d5a)))) (q (q (q (w 0x90e1e98578846b 0x26e0a082350135 0x103c06d84570655 0x57409f86f90162) (w 0x26c1ed81410163 0x32a04dc30305e2 0x1dc29240db822e 0x57603585f500ef)) (q (w 0x14041b983430bf5 0x1ac2fa815d0a26 0x46c08e850082bb 0x2743b2815d046b) (w 0x99403585f504c6 0x16c42c0415d801e 0x1444007854f015e 0x26c0a0857302ba))) (q (q (w 0x2e410e800882bb 0x5041328263016a 0x57404d806b001e 0xad6059855282bb) (w 0xad42a983d7001d 0xad4277854e856b 0x15dc277854a856b 0x13620aec15d056a)) (q (w 0x167c2bc42b5889e 0xad41b4854f0d0e 0xed41ea82230d26 0x99404d806b0816) (w 0x5742278141001e 0xfac21a400f8a6e 0x14420aec3ad07aa 0x1de035828300ee)))))) (q (q (q (q (q (w 0x1ee0a8828f00f5 0x50400780770135 0x2c2007c00f0d5a 0x3c0a0830305e2) (w 0x16ba007c00f07b6 0x21424e40778146 0x26e12c8364810b 0x10ca058c27d0acd)) (q (w 0x54180422386c2 0x9fa00ac28708c6 0x1da2141c27b084e 0x1732143c15b060a) (w 0xad61ec82ed005a 0x1dac18182f3050d 0x69e0d3818c857b 0x1262176c4590ed5))) (q (q (w 0x133a104c2090426 0xf0c23e82f38b42 0xc2619286ee85ff 0xc2216bc59d05ad) (w 0xa14157430988ae 0xd41488594865f 0xa1c20540ad815a 0xaf42a7428787b2)) (q (w 0xaf618485728523 0x33a16bc0a905ad 0x157423e811d0cb2 0xaf414880a905ae) (w 0x3c2b342918aa2 0x2bc30842918522 0x8fc25b42918522 0x160215ec26b04ce)))) (q (q (q (w 0x162c06742918522 0xa46263829085af 0xe541cc82190591 0xc2614885108593) (w 0xb9e1a882e705f1 0x18a21a9c73706c9 0x1d42d7435b82a2 0xc9c35e43638152)) (q (w 0x17602e81ea86cb 0x7ae0c3818904c1 0x1b9a130c3dd055d 0x5c4150439586c2) (w 0xa86030809882e3 0x1aba1cfc3f70e25 0xb9a1d1c32506ae 0xe7a173c4150962))) (q (q (w 0xd5c36c842f075e 0x98437f8712873f 0x1c82130c357065e 0x1d3a1cfc325073e) (w 0xf4c03d437f86fe 0x8f6104823c80f7 0xd1e16e83470735 0x9040dcc1b904d1)) (q (w 0x91c0dc423d847a 0x90616f84fe8373 0x65a134c4690695 0x6ec1354037806e) (w 0x94421e41978426 0x1e4037846c8427 0x1e611f85dc80df 0x9461ec83050815))))) (q (q (q (q (w 0x1a4c32183b10ba5 0xc6c18942df8816 0xc8c387430585ca 0xf2c01781668763) (w 0xb2c157402f879a 0xc5c199838e82cf 0x2c06542cb8632 0x91417e400b819e)) (q (w 0x1aa437b869c8667 0x175c000801d003e 0x134c02e800b019e 0xdd417982ff08fa) (w 0x1a0c2314001815e 0xcec153400b8292 0x7e04a86d4803b 0x1cb202ec3fd0625))) (q (q (w 0xf541dd420f841e 0x129c0d8850c85e7 0x30a17fc18702c2 0xdf42c3438f80c2) (w 0x1d40be80da86fb 0x5f6227819481b7 0x7b60a8828f03d9 0x10e21dac3690965)) (q (w 0x117431f424b8496 0xf4620c86a28787 0x192200fc359003d 0x6bc1fa4359889e) (w 0x1aaa0d7c3cf0796 0xe0437843d7864a 0x61c12d823887bb 0x5640bc425b83f6)))) (q (q (q (w 0xf7e05c85de82f3 0xc0618086fb0b65 0xfae1b8828d0b29 0xfde16e83450735) (w 0x59a16bc03f05ad 0xe9c1d4834d06aa 0xf2c16a831282cf 0x18403280f485ab)) (q (w 0xe9e19880ee869b 0xbca1d4c3810e19 0x169c24c42f3875a 0xab41e844158372) (w 0xbfc333850c87a3 0xc04c42ff8622 0x19241d782228133 0xebe08686148447))) (q (q (w 0xde61bc87030539 0x106601c803508c9 0xc4e18e82e50625 0x1c621a9c45106a5) (w 0x2fc0fa44238552 0xda430d442783a2 0xa2e18b83150516 0x1bb218ac2e50c05)) (q (w 0x12a2215c6f50ec6 0x262216c37b0c6e 0x17b41644099800e 0x1c8c0d8861c8867) (w 0x1a8221ac4130892 0xb9418e86e10856 0xb0e16d82c28893 0x64e0fd8193034d))))))))) (q (q (q (q (q (q (q (q (w 0x69e1d6814509e5 0x58409e81b103f1 0x6c60fd85f0827b 0x18c0d880670b1d) (w 0x17c4030858e80c7 0x18c1ff81ff0402 0x69a031c1c9075a 0xee40cd81e3010e)) (q (w 0xeb40b0818d028a 0x1603180050392 0x140e4806103e9 0xee40cd81e280c3) (w 0x1a2c0c64067828a 0x141e6806100ce 0x160e483ad00c6 0x1860a4801709d5))) (q (q (w 0xeb40b2822b079d 0x18400280090392 0x11c2030c1c9075a 0x594031c0090292) (w 0x18400283ad079a 0x19c17a83ba82c3 0x110c12e83ff028a 0xb409e81f90cce)) (q (w 0xeb40318165079e 0x58403080050392 0xb614c8756800b 0x194a030c2e303b9) (w 0x98a031c2530972 0x19e0e486610712 0x15fa002c3d50009 0x5862b3813d8802)))) (q (q (q (w 0x59616082bb0861 0x66e333818b0839 0x26a0d3c355055d 0x11642a3409b88a2) (w 0x77622b83a28363 0x2a0fdc457073d 0xbac1ee400b812e 0x18e12b806283ff)) (q (w 0xb7a100c35105cd 0xa5416a422b889e 0xa5615884cc84af 0xeb43ad813f08e5) (w 0xaee0c386888563 0x34406780ab00e1 0x17b415384190583 0xb7419f42d586ee))) (q (q (w 0x11b4038875485bf 0xd61608039006a 0x1bc2160c08d03c9 0x186438242e7870e) (w 0xb1208bc117048a 0xc06642c5848a 0xeb40d7869f0552 0x6f60de8608835f)) (q (w 0x7240468081069d 0xbd6008800885d7 0x10b219fc03f08cd 0xafc07a43518492) (w 0xd561228706857f 0x94612883110295 0xa3616d828d0c35 0x34406780a500e1))))) (q (q (q (q (w 0xdbc15384930832 0xc4616d839880e3 0xce416f82c300e1 0x6740284071821e) (w 0x5b6011816c80a3 0x77a0cec2d30ea5 0x150a161c1cd0102 0x100c2a142d38972)) (q (w 0x1a0417b81e48673 0xdbe1a1856885ef 0x1c5a1c4c0050a85 0x3c09e439f8392) (w 0x77c069858e8747 0x10340e4826f04ea 0xf761d1856681a7 0x159a1e8c38b07a1))) (q (q (w 0x10142b243ff880a 0x10c63618008885b 0xb021e2c6990789 0xd2428e41438286) (w 0x52400c42c18682 0x6641f182890772 0x61c0b1829b0552 0xeb401783cd0796)) (q (w 0x6e410682bc82c7 0x83600283388333 0x15fa143c2b5050d 0x10042b3420d841a) (w 0xa1c12882fe8513 0xeb40ad86050296 0x140a0414b87aa 0x15ba0a0c54f0ace)))) (q (q (q (w 0x54004415b801e 0x642108425098a 0xb9412b83f5030e 0x52c18e8649005a) (w 0x561d683d5000a 0x6610683090add 0x125400c83590029 0xf541d6803b0282)) (q (w 0x15ca00ac54f041a 0x5433980198642 0xee200852e805b 0xeda0a0c4010aa9) (w 0x8342a7414b85a2 0x15b41928490841b 0x159c007856c84a3 0x94212bc329092a))) (q (q (w 0x19cc10682570612 0x142a183d5005a 0x146a002c54f002a 0x14242aa8557025e) (w 0xb610a849a802b 0x27416b83b502e1 0x185a097c03f0516 0x3d20b8c37b0ba2)) (q (w 0x4c13940f5874e 0x102c158875b0c66 0xc1a009c3d5075a 0xe04197420d86d6) (w 0x9463628542842b 0x95e172831d05f1 0xbcc142870105ed 0x4fc139c3ad0772)))))) (q (q (q (q (q (w 0xa2e17682b8850f 0x150a020c0410011 0x19ec218429b878a 0x17f404482270d76) (w 0x42c24f42b18246 0x19ca127c37b049e 0xaf620082b58ac6 0x150a0e7c1cf05e5)) (q (w 0x162428841df83be 0x5c608a817085af 0xaf40adc15b0afd 0x10d215ac2d7056a) (w 0x85c08b42bd889e 0x78a08bc51f0aae 0x11142d683f90766 0x58c0e980cc83c7))) (q (q (w 0x62c01741d3875a 0xaac36f819b083a 0xeb400480cd039a 0xbe00281e7035e) (w 0xb5415382db0b95 0x105216ac627006a 0x92c21e874d0376 0x11f424285bb095a)) (q (w 0xb52125c11d048a 0x91412584c30142 0x53436e424b823a 0x13c423b860f03de) (w 0x2bc122870509ee 0x73a0a6c005056a 0x520e7c3d5075a 0x76c07b8117029a)))) (q (q (q (w 0x1c0cd82ef0dbe 0xf941558165039e 0x6bc0b181d30296 0xe842c0857f0572) (w 0x198c3358457074a 0x31c00281e70656 0xf543398543056a 0x160200ac6730032)) (q (w 0xc942b9401989de 0x188200ac673002a 0xbec00c40f7875a 0x1400a83d50033) (w 0x150c1438672822f 0xee438081e48297 0xbc0a48017039e 0xbe0d7830f0532))) (q (q (w 0xf54009845908aa 0x15b418e843f075a 0x140f383bf022e 0x19942a180150ce6) (w 0xbc1954013802a 0xad4063800503ce 0xeb400983910ce6 0x198c22c83d505f6)) (q (w 0x5bc32680158a86 0xc7400a402f8ce6 0x5601786730a62 0xbb40a5828b0a85) (w 0x1400c801507b2 0x42ae801587aa 0x4c15a800501e2 0xcac2a182370afe))))) (q (q (q (q (w 0x19cc15a80c70606 0x4c08780130722 0xa4c14f4001856a 0x121c25a80350066) (w 0xb7414084db09aa 0x159c12582a505be 0x14dc01f86cf07ca 0x1415a83bf023a)) (q (w 0x150c11b855d0026 0xc740a04019802a 0x54339855f0aae 0xb7c2e48704805f) (w 0xc741f285670496 0x14339856f0d9e 0xad4009802f023a 0x14e418e803a805f))) (q (q (w 0x19cc00c802f0a62 0x1cbc15740198002 0x159c09e844f0bd6 0xfb4110856f063a) (w 0x19cc2a186cf02ba 0x642c080010026 0x20c39f832a8003 0x8cc0044019812a)) (q (w 0x5fc3a1845f0532 0xfbc1f68739079e 0x6400d81570352 0xad406383ad0d9e) (w 0x5400983910ce6 0x41ec85430816 0xd1c10684968003 0x136c2ae8525047a)))) (q (q (q (w 0x1214243859d095a 0xfc26183eb08fa 0x4c00a800103d2 0x14dc00282b5015e) (w 0x17542c040198ade 0x51c140824b0037 0x40b085670a4a 0xf5401f8673063a)) (q (w 0xad400c86cf07ca 0x542ae8013000a 0x18cc19540018a6e 0x31c22f83ad01ee) (w 0x4c1c88673056a 0xf642a1840b002a 0x9cc15c40058002 0xf642a18673027e))) (q (q (w 0x41ec80050baa 0xad4148856e8003 0xc741ff8000800b 0x100c2bf8673000a) (w 0x1c2435140018002 0x4e1138542800b 0x5619081670625 0x661af832f04ad)) (q (w 0xe342cd82d10c39 0x7e00f8542805f 0x150a019c0950a85 0x163c2a1403b8112) (w 0xab41c583788107 0x2560e685428113 0x150a07bc2310a85 0x16642a141178272))))))) (q (q (q (q (q (q (w 0x5060f085428273 0x150a0a3c21b0a85 0x2442a1414b844a 0x5360f285428123) (w 0x150a0abc5910a85 0x21c2a140818102 0x2360468542810f 0x150a04bc0970a85)) (q (w 0x7642a1415d8392 0x58e0e5854282c3 0x150a09fc13f0a85 0x5242a14145828a) (w 0x59632185428293 0x150a0b3c2210a85 0x19fc2a1417f8c56 0x6be31185428337))) (q (q (w 0x150a0e4c2630a85 0x19bc2a141cb8d1e 0x73e2758542839b 0x150a0e9c6810a85) (w 0x11ec2a141d98d06 0x786272854283b7 0x150a062c0c50a85 0x18f42a141e5858e)) (q (w 0x7be2f8854283cf 0x150a106c5e30a85 0x1b6c2a1421b8d2a 0x89634c85428443) (w 0x150a034c0690a85 0x17a42a140f981f2 0x8c635d8542844f 0x150a0c7c18f0a85)))) (q (q (q (w 0x75c39e421d843a 0x5ce0b985428467 0x150a11ec71d0a85 0x24c2a1424b8eb2) (w 0x98e3ae85428127 0x150a139c5e50a85 0x8dc2a140d581aa 0x7f60eb81fc846f)) (q (w 0x150a005c00b0a85 0x75c150422b8456 0xa1e1ef85428503 0x150a031c0630a85) (w 0x75c04c406780ce 0x75e36385428133 0x150a145c2eb0a85 0x34c2a14291873e))) (q (q (w 0xa4e2dc854281a7 0x150a14cc2f70a85 0xb0c2a141438286 0xa861588542853f) (w 0x150a0f1c1e30a85 0x18d42a142a5867a 0xac0bb81688563 0x16a0bbc0e303ea)) (q (w 0x59c09381a5035a 0x3b619880ec824f 0x6d20d2c1d90775 0x62c11c825b04e2) (w 0xb6105802c8317 0x1da047c08f0945 0x3c2bf406d80da 0x3d607a80fc80ef))))) (q (q (q (q (w 0x1e207ec03b0495 0x46c38381b9032e 0x21e043814080f3 0x11f20a0c1a30105) (w 0xdec126419786b6 0x660178018835b 0xc8432f81ff0539 0x1baa017c001055a)) (q (w 0x2bc16241ff815e 0x654119842e8473 0x11ac0cc41958826 0x9cc0f84037806e) (w 0x98c29b419982ba 0xf601e81bc8467 0x28605080ab03a9 0x2ae160836f0a4d))) (q (q (w 0x6f62a485930ad5 0x10ca0eac6f90a6d 0x32c1a380390b1a 0xe624284d701a2) (w 0x20a09fc13f0a6d 0x1a2125c21b071e 0x24009814701da 0x2440cd8227044a)) (q (w 0x38401286c880d3 0x9618f80910176 0x14da070c4550a8d 0x137409e40ed8302) (w 0x2340a4814c8303 0x896009814c8337 0x77a0a0c0630281 0x18c42b9424d87f6)))) (q (q (q (w 0xec112425b8ade 0x2f40318082844b 0x50e0a5814280c7 0x153c292824f0b01) (w 0x98e012829a849f 0x9fc13d81630be5 0x4e609182250272 0x72a012c02500d1)) (q (w 0x63c0204069817a 0x106191812b0462 0x134c2dd84010379 0x9040558113072e) (w 0x38c39983690227 0x8c400480630176 0x18e01282a10afe 0x632071c1630405))) (q (q (w 0x38c01481b50562 0xc641f880eb07fa 0x1c0c37887310dca 0x40898369052e) (w 0x10415081b10afe 0x9dc19180d3004a 0xa7c00480bb04de 0xc8c031854704ea)) (q (w 0x172012c0410362 0xf8c1548423053a 0x7341fd8161077a 0x50c128819b04ea) (w 0x6c42a380250006 0xe442b780010646 0xe2b780e104b6 0x9e2012c3f903bd)))))) (q (q (q (q (q (w 0x51412a818d0d0a 0x940ef816308aa 0xd942b34029829a 0x106001857f00ee) (w 0x15cc2928349049d 0x18e302853680bb 0x7bc020802900b9 0x3bc15f80f88083)) (q (w 0xc9c20380cd0556 0x58c0cd80090d86 0x48c12681df053e 0x152205dc0410272) (w 0x79411b858109de 0xc02080bb001e 0x3140ef40298052 0xc18186c301be))) (q (q (w 0xa41948029025a 0x1b0c17a80e48053 0x2ee0c080288083 0x115405d87110acd) (w 0x15fc009805c818b 0x314300802909ba 0x17605d85668027 0xc9c13a80b50081)) (q (w 0x94c14887110106 0x4c014814b00ba 0xe00183a30bb6 0xa009c0450a6d) (w 0x1ca429b4029880a 0xe2018002808b 0xc8c00080b70d81 0x159c1b2857e80bb)))) (q (q (q (w 0x14da001c0030052 0x6ec24d402987b6 0x1d24133826b047e 0x54c0b340b78372) (w 0x7d205dc15d03e2 0x574282825f02d2 0x5940c88054818b 0x57412e80f7009e)) (q (w 0x3ec19a844c80ab 0xc41f982af0706 0x13c02b82e105c6 0xaba018c0270046) (w 0x71c030805b05c2 0x106c0c680e301d2 0x9c0af81670062 0x31402a81f90046))) (q (q (w 0x9e280826502ba 0x140410d822104b9 0xd3407a40318212 0x13e0c480f7009e) (w 0x77c0e2839d024d 0x57422986ab03e2 0x440bf405584ba 0x13c28780550096)) (q (w 0x41401380310126 0x42428081150a1e 0x38a008c11109f2 0x940c6800900ca) (w 0x2ec0a9804f02ae 0x24c13981990106 0x45c0bc40258a02 0x10c0f8825d0386))))) (q (q (q (q (w 0x13e4008802502b2 0x4140ae81090222 0x9604681e08023 0x2405a808100cd) (w 0x441438265004a 0x9e3588010804b 0x139c0f884c90d95 0x134027804704ba)) (q (w 0x148427e80090076 0x57405c80b5004e 0x4401281090222 0x1482013c105022a) (w 0xac06e803b0652 0x72c11e81690046 0x440128109004e 0x460868105022a))) (q (q (w 0x96084810d0a01 0x9e11a81290a1d 0x13ea008c3890021 0x4240888009008e) (w 0x37c36180e5016a 0xac0fa4031820a 0xc404882930ece 0xae082815d0652)) (q (w 0x44132803b0391 0x87400440318056 0x22021c0b50172 0x2d406b815d039a) (w 0xc608280310172 0x414018804301b9 0x1482015c02b0076 0x10c084811501fa)))) (q (q (q (w 0x1442008c0110056 0xaba008c011021a 0x8b2015c38b071a 0x40be40318002) (w 0x11e0ae81068087 0x62a025c3710519 0x45c29b404d830e 0x1560df8536809f)) (q (w 0x14da024c0490a6d 0x55429b405782a6 0x1860ac853680b7 0x5aa032c17b0a6d) (w 0x5bc0b4408182de 0x24e0b781c6811b 0x1d440fb84410819 0x405e86b7062e))) (q (q (w 0x1cc404640b5859e 0x7cc014825f0882 0x2f4206852d03ea 0xa423a40b98002) (w 0xba435a80088177 0xb9400c40c587fa 0x33635f86c88033 0x24414880c50765)) (q (w 0x30400440d3881e 0xb9406640c1869e 0x7cc0d5808c819b 0x2360e880bf084e) (w 0x5fa05fc21d01a5 0x64c03240d3827e 0xfa421c40d783e2 0x15c02340dd848e)))))))) (q (q (q (q (q (q (q (w 0x3b2023c14b05a6 0x16c011818d009e 0xe1c173870a809f 0xc6c182844b05a2) (w 0x19202dc38705ca 0x124004404f809e 0x4428340138026 0x12941574049823a)) (q (w 0x1374228835307a2 0x5e0e9801681bf 0x284064848f026d 0x2f4041400d801a) (w 0x24421482628107 0xada050c31f044e 0x246172831f0122 0x40c080805f01cd))) (q (q (w 0xe4c05b82a680bf 0x177205bc36d05ba 0x1c2064c6690426 0x12ac256848109ae) (w 0x104c0e0802a80e3 0x38e15e844f01c3 0x13dc0d0848d00bd 0x60c1f480c909da)) (q (w 0xb6c1f385ca80bf 0x138c03f40c986ee 0x16ec21b407f89b6 0xb6c1bb839909a6) (w 0x160432d80e081cf 0xffa070c449083e 0xe425640e98176 0x7f201cc11b06aa)))) (q (q (q (w 0x113c015819507c2 0x42db82bd0b86 0xa0404c80cc81d7 0x12ec25b81708133) (w 0x336134834b05b6 0x33414a82b30545 0x12bc2438036819b 0x13dc052809f006f)) (q (w 0x33419685b501fe 0x1cb412482070192 0xdec1e9803f023a 0x2960008578813f) (w 0x33607080e30ad5 0x3c42f7809f0a21 0x159c19b857f019a 0x3361078524813f))) (q (q (w 0xcdc13280eb0b02 0x100c074809f0afe 0xff405a409f814a 0x29619180bd0172) (w 0x26204fc405013d 0xb9418e86a10dc2 0x115c2b940998002 0x27c2b380b584da)) (q (w 0x2e61c28214813f 0x27e202809f08f1 0x1e00080070119 0x11e2046c0b904ad) (w 0x116411140b98de6 0xcdc12b80990aba 0x26623c83ff013e 0x7dc1fc80d9088d))))) (q (q (q (q (w 0xc2ae40bd83e6 0xe6a04cc099013e 0x12b42f684d705ba 0xbf413385cf0b1a) (w 0x84204fc245023a 0xc742b340d982a2 0x67c0ba40e1880a 0x13a405b40e3829e)) (q (w 0x2de19f80d105b6 0x1f6035807d0d41 0x4ba00cc44f0031 0x1af42ae811d016e) (w 0x1f42c082e5007e 0x2de044801880fb 0xffc000824300fa 0x264074851108f2))) (q (q (w 0x234215407d81c2 0x15cc34b822906ae 0x69c046409985ca 0x26423c408d870a) (w 0x10b204cc07d01c2 0x38403e80990b56 0x122c066407d88f2 0x159c388845f05ca)) (q (w 0x16041918573080a 0x1f405c80030aba 0x22400c83fe8133 0x36200cc0010646) (w 0x642bf8579022a 0xc2ae80010ae6 0x26435880a50a9e 0x3b200cc0e900fa)))) (q (q (q (w 0xcfa032c06502da 0xb7414a82a700de 0xdf401b84ca80df 0x165430d80a300de) (w 0xa3c03b8373015a 0x47401f83d30096 0x12e1b18510806f 0x1be001820f0ab9)) (q (w 0x642b783730095 0x12c08c85108097 0x12e2b985810a4a 0x15cc292806f0b01) (w 0x1b4c2ae404b8096 0x7fc06d823b06d2 0x153c03a80af0b4a 0x42bc85110cfa))) (q (q (w 0x1be00c84130ade 0xf24098802100b1 0x27432880c300a2 0x6cc0d481d10b6e) (w 0x87c346835f017a 0x26c35c83750086 0x113c2b7800104b2 0x157405480da8043)) (q (w 0x144433e85670042 0x12c000806f0af2 0x42c00c856f001e 0x158c38740218a4a) (w 0x84063800f0096 0x3e2b980190ade 0x11e2010c32700c5 0xc288400f801e)))))) (q (q (q (q (q (w 0x1dc05840038aba 0x642b784030afe 0x2a41e4400f801e 0xa0c09281050482) (w 0x16041b98459045e 0x11641ca85c1082e 0x15fc2b3828f06c2 0x15e42b9855d0006)) (q (w 0x15bc03b800f0002 0x23c06240438032 0x190427a85968097 0x752028c3730616) (w 0x19f405480510cb6 0x10c2b980010af2 0xda028c0190ade 0xde000857901e2))) (q (q (w 0xaf41b4867d06cd 0x42bc80370b02 0x1dc2b3857f06c2 0x47400c856f001e) (w 0x2a402885730086 0x12f201bc0190ade 0x4c07281210482 0x22c02540138116)) (q (w 0x12c09d854e8097 0x122c180865b0026 0x14442b1808b010a 0x15fc2b38361006e) (w 0x402185790ae6 0x642b78077001e 0x3cc1d582608027 0x115c1ae81fb0402)))) (q (q (q (w 0x15fc0ee8721064a 0x15bc03b80130ace 0x1602007c00f0032 0xf0c2ad4013808a) (w 0x100c00740198002 0x6600c8570801f 0xb2201bc3a30add 0xc4424b40438832)) (q (w 0x46c1a382190b4e 0x12e167835e808b 0x23200ec3450039 0x82403c40518752) (w 0x2842a34045808a 0x2fa02cc57f001e 0x153c037c00f064e 0x1c3c2c0407589de))) (q (q (w 0x1642b78075064e 0x1c06040598afe 0x1e604b831480eb 0x144203ec001016d) (w 0xd1c022408580b2 0x136c03f80e30432 0x121c2dd846f095a 0xf4c23e8483090a)) (q (w 0x27402586a0808b 0x11406884c300d6 0x14942c085790aba 0xb940ed81e9007e) (w 0x3c000831d00fa 0x2ec2bf8085016a 0x79c0a481408097 0x1b44025407d801e))))) (q (q (q (q (w 0x184106404b8afe 0x57411980d301ae 0x1860078029027e 0x92c0d781ab01ad) (w 0x4fc0ae823301a6 0x10a03fc00f0052 0x2bc2ce859509a6 0x1b4147854f061a)) (q (w 0x14942bc83730232 0x137414c84108087 0x152c11c85590b7e 0x8dc03f80430ae2) (w 0x402c813f0052 0x9f4025856f010a 0x15e2036c00f0afe 0x15cc044c00105b2))) (q (q (w 0x12c2b7808500da 0x6a036c57f04fa 0x154a00dc07b0052 0xb6401485d500fe) (w 0x21403680590036 0x6e025856f0afe 0x8ac2a5807b03a9 0x9f400d8577089e)) (q (w 0x15bc2bf808500da 0x42bc800f0096 0x12e04a80868037 0x1d2a02cc00f00f1) (w 0x3742da826707ee 0x121c2dd84ad09b6 0x1b6073847d090a 0xf02039c073013d)))) (q (q (q (w 0x3c02540798b0a 0xc6c02886468097 0x3441e3800c80a3 0x5441e9806d026a) (w 0x3c122811d007e 0x43c0cb80ce801b 0xb2036c03f014e 0x74105848900be)) (q (w 0xd4421d83450676 0x1bd200ec37b0492 0x17404880090056 0x107c3538511001e) (w 0xc13280590036 0x2402e85108057 0xac017808d0dea 0xbc4285856f00b2))) (q (q (w 0xa9419b83508057 0x1ca016c00f05ca 0x148c34d80390692 0x3620f800d005a) (w 0x342b881510c25 0x3c400e400d807e 0x7428c843a803b 0x15342a5804901ce)) (q (w 0x31c000841f001a 0x3c00d831d0176 0xccc10b8524801b 0x14404e80250a9e) (w 0x31c00d800d003e 0x474303400d801e 0x153c2b9803f02a2 0x1e200ec0010af2))))))) (q (q (q (q (q (q (w 0x54400f8525042e 0x13420d4025801e 0x5400281eb03c6 0xc74229805b0812) (w 0xb44000819d003e 0x1600780310626 0x142a980250af9 0x23437a842b0102)) (q (w 0x164006801d005e 0x6c20f831d0176 0xac2b782650002 0xa1438083b8801b) (w 0x6c20f81a503b2 0xfc3034015801e 0x154027401d82a2 0xa6400fc14705a6))) (q (q (w 0x155c0058009081e 0x4fc05d80290096 0x5442304025801e 0xb600085790ae6) (w 0xb601686310ab9 0xc62bb86b30ab1 0x1bd421580810009 0x18c4017808d0ac2)) (q (w 0x164000801b083e 0x1acc2be4005863a 0x14018806d0ab6 0x940158001005a) (w 0x15bc2a7831d001a 0x360108510800b 0x8401380330029 0x860078029027e)))) (q (q (q (w 0x121403284ad036d 0x1ac01980cb0576 0x6c20f80af002a 0x3410280050002) (w 0x4fc14c83250042 0x3c014826500c6 0x2cc0f6400d8a9e 0x42bc8005001a)) (q (w 0x6e001800d8a9e 0x402180130ab9 0xcc002801b001a 0xa40318299002a) (w 0x6a009c00f027e 0x15e4009800500f6 0x7c2ac40138002 0xa6400583250012))) (q (q (w 0x4fc01480630096 0x1ec001400b801e 0x34009800b000a 0x3400080130032) (w 0x57403a40058a9e 0x75c030856f001e 0x1934007800502ba 0x1403785108017)) (q (w 0x1400580610112 0x57418e8074801b 0xdfc2c04013801e 0x15cc33e803f07ae) (w 0x1bc00085110af2 0x75c0308013001a 0x3c005800502ba 0x15cc1e1855c800b))))) (q (q (q (q (w 0xf2002c00d000a 0xd4153400b823e 0x5c0a6400d8c76 0x159c296815a8027) (w 0x5600280290a22 0x10200bc0050acd 0x3c06a803b0242 0x14941a183508033)) (q (w 0x91400584ff0032 0x17419181510b02 0x14442bc82430762 0x542bf80010006) (w 0x153c00b80770ade 0x4a001c0050512 0xb7c006400b840a 0x12ac256848109ae))) (q (q (w 0x2c133400d823a 0x196c12280c9001a 0x1409f802903aa 0x47400e800f023a) (w 0x142b380010af2 0x37c2d185808017 0x11640ea8151007e 0x15bc2bf800b0aba)) (q (w 0x15e4002856700ee 0x1004087800f0002 0x142b380030a9e 0xe007815c8003) (w 0x6ba005c00f02cd 0x3c0e7400d801e 0x5600781848027 0x5ca00cc00f0439)))) (q (q (q (w 0x3c115401b801e 0x7e0078066803b 0x8f2010c00f0711 0x3c1454025801e) (w 0xae007813e804f 0x1a2008c00f0021 0x3c119402d801e 0xc60078046805f)) (q (w 0x15ba007c00f0105 0x15fc00085730de6 0x5c200801700ee 0xce19080628003) (w 0xd4201ac00507b9 0x3400585750156 0x102c06b865b00ae 0xc00280330052))) (q (q (w 0x56c000802f0056 0x100400b400b802e 0x1572005c00b001b 0x2c000802f0062) (w 0x4c0d1801e8017 0x14a009c0010006 0xaa41568093059a 0x191418c80230266)) (q (w 0x240bb80250596 0xc8c007802d004e 0x6429685ff0036 0xc00e85110026) (w 0x2c00080070042 0x29422f85468007 0x413280030a22 0x16ec0d680148007)))))) (q (q (w 0xebc23e80450376 0x160406881b90dfa 0x74035803f00e2 0x15e42bf85730026) (w 0x400882650042 0x10040058003002e 0x342bf4003802e 0x159c01b80030de6)) (w 0x4f2001c55d000a 0x142b3856f00fa 0x1a80010006 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2613685 : (runProg 5 (evenMask 217) (s2613685,get4 s2613685 0) p2613685).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h44 h56 h58 h59 h64 h79 h92 h100 h114 h120 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3977 u56 56) u79 79) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2613685 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1488 85),(R u58 (R u57 Z2952 57) 58),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z488,(R u36 Z1723 36),Z3434,Z488⟩,⟨(R u15 Z748 15),(R Z2169 u122 122),Z3918,(R u15 Z748 15)⟩,⟨(R Z1041 u92 92),Z2409,(R (R Z4164 u56 56) u120 120),(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z116 65),Z1532,Z3186,(R u65 Z116 65)⟩,⟨Z515,(R (R u36 Z1843 36) u44 44),Z3578,Z515⟩,⟨Z814,(R u124 Z2255 124),Z3952,Z814⟩,⟨(R u21 Z1132 21),Z2473,(R u21 Z1132 21),(R u21 Z1132 21)⟩⟩,⟨⟨Z172,Z1558,Z3247,Z172⟩,⟨Z558,(R u101 Z1941 101),Z3708,Z558⟩,⟨(R u114 Z925 114),Z2341,Z4043,(R u114 Z925 114)⟩,⟨Z1216,(R (R Z2615 u49 49) u59 59),Z1216,Z1216⟩⟩,⟨⟨(R u65 Z434 65),(R Z1600 u79 79),Z3317,(R u65 Z434 65)⟩,⟨(R Z615 u92 92),Z2046,Z3791,(R Z615 u92 92)⟩,⟨Z980,Z2374,Z4078,Z980⟩,⟨(R (R Z1338 u92 92) u122 122),Z2799,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1503,(R u124 (R (R Z3099 u122 122) u123 123) 124),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z497,(R (R Z1760 u97 97) u100 100),Z3449,Z497⟩,⟨(R u15 Z780 15),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3925,(R u15 Z780 15)⟩,⟨(R u85 Z1062 85),Z2416,(R u85 Z1062 85),(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1539,Z3200,(R u65 Z127 65)⟩,⟨(R u15 Z519 15),(R u101 Z1889 101),Z3614,(R u15 Z519 15)⟩,⟨Z819,(R u124 Z2268 124),Z4017,Z819⟩,⟨(R u85 Z1159 85),Z2486,(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩,⟨⟨Z181,(R u15 Z1563 15),(R Z3260 u123 123),Z181⟩,⟨Z567,(R u37 Z1972 37),Z3722,Z567⟩,⟨(R u114 Z929 114),Z2345,Z4054,(R u114 Z929 114)⟩,⟨(R u121 Z1265 121),Z2639,(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨Z455,(R (R Z1631 u28 28) u64 64),Z3323,Z455⟩,⟨Z654,(R u121 Z2100 121),Z3861,Z654⟩,⟨(R Z985 u81 81),Z2382,Z4122,(R Z985 u81 81)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z2824,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1513,(R u124 (R (R Z3104 u92 92) u122 122) 124),(R u65 Z64 65)⟩,⟨Z501,(R u36 Z1774 36),Z3508,Z501⟩,⟨(R u15 Z785 15),Z2205,(R (R Z3936 u56 56) u120 120),(R u15 Z785 15)⟩,⟨(R u85 Z1103 85),Z2435,(R u85 Z1103 85),(R u85 Z1103 85)⟩⟩,⟨⟨Z141,Z1543,(R Z3209 u122 122),Z141⟩,⟨Z528,(R u37 Z1907 37),Z3620,Z528⟩,⟨(R Z825 u79 79),(R u101 Z2311 101),Z4024,(R Z825 u79 79)⟩,⟨(R u85 Z1170 85),(R u114 Z2580 114),(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u15 Z1573 15),Z3294,(R Z298 u69 69)⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1996 101),Z3756,(R (R Z591 u28 28) u44 44)⟩,⟨Z945,Z2361,Z4063,Z945⟩,⟨(R u121 Z1277 121),Z2647,(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨Z463,Z1646,Z3333,Z463⟩,⟨Z671,Z2117,Z3883,Z671⟩,⟨(R Z1010 u28 28),Z2387,Z4134,(R Z1010 u28 28)⟩,⟨(R (R Z1389 u92 92) u123 123),(R (R Z2853 u117 117) u120 120),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1525,(R u121 Z3143 121),(R u65 Z71 65)⟩,⟨Z506,Z1811,Z3524,Z506⟩,⟨Z790,(R Z2221 u123 123),Z3945,Z790⟩,⟨(R u85 Z1109 85),(R (R Z2460 u44 44) u64 64),(R u85 Z1109 85),(R u85 Z1109 85)⟩⟩,⟨⟨(R u36 Z156 36),Z1550,(R (R (R Z3233 u59 59) u61 61) u64 64),(R u36 Z156 36)⟩,⟨Z546,(R u101 Z1937 101),Z3665,Z546⟩,⟨Z920,Z2330,Z4032,Z920⟩,⟨Z1187,(R (R u114 Z2589 114) u122 122),Z1187,Z1187⟩⟩,⟨⟨Z402,Z1586,(R u124 Z3303 124),Z402⟩,⟨Z604,Z2011,Z3763,Z604⟩,⟨Z970,Z2368,Z4070,Z970⟩,⟨Z1319,(R u124 Z2682 124),Z1319,Z1319⟩⟩,⟨⟨Z473,(R Z1654 u92 92),Z3341,Z473⟩,⟨Z720,(R Z2164 u122 122),Z3895,Z720⟩,⟨(R Z1036 u92 92),(R u15 Z2391 15),(R (R Z4150 u56 56) u120 120),(R Z1036 u92 92)⟩,⟨(R Z1393 u123 123),(R u121 Z2941 121),(R Z1393 u123 123),(R Z1393 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1496,(R u58 (R u57 Z2953 57) 58),(R u65 Z19 65)⟩,⟨Z491,(R u36 Z1727 36),Z3436,Z491⟩,⟨(R u15 Z749 15),Z2170,Z3922,(R u15 Z749 15)⟩,⟨(R u21 Z1044 21),Z2411,Z4167,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1533,Z3188,(R u65 Z117 65)⟩,⟨Z516,(R (R u36 Z1844 36) u44 44),Z3579,Z516⟩,⟨Z815,(R u124 Z2259 124),Z3954,Z815⟩,⟨(R u21 Z1133 21),Z2474,(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩,⟨⟨Z173,(R u15 Z1559 15),Z3252,Z173⟩,⟨(R Z560 u79 79),(R u37 Z1959 37),Z3716,(R Z560 u79 79)⟩,⟨Z926,Z2342,(R (R Z4046 u56 56) u120 120),Z926⟩,⟨Z1220,(R (R Z2618 u49 49) u59 59),Z1220,Z1220⟩⟩,⟨⟨(R u65 Z441 65),(R Z1603 u79 79),Z3318,(R u65 Z441 65)⟩,⟨(R Z616 u92 92),Z2052,Z3792,(R Z616 u92 92)⟩,⟨Z981,Z2375,Z4114,Z981⟩,⟨(R Z1339 u122 122),(R (R Z2803 u117 117) u120 120),(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1504,(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),(R u1 Z37 1)⟩,⟨Z498,Z1765,Z3465,Z498⟩,⟨(R u15 Z781 15),(R (R Z2195 u44 44) u59 59),Z3929,(R u15 Z781 15)⟩,⟨(R u85 Z1066 85),Z2420,(R u85 Z1066 85),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1540,(R Z3205 u122 122),(R u65 Z128 65)⟩,⟨Z520,(R u101 Z1891 101),Z3616,Z520⟩,⟨Z820,(R Z2271 u100 100),Z4018,Z820⟩,⟨(R u85 Z1166 85),Z2487,(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨(R Z191 u100 100),Z1566,(R Z3262 u123 123),(R Z191 u100 100)⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1985 101),Z3724,(R (R Z588 u28 28) u44 44)⟩,⟨(R Z930 u81 81),Z2354,Z4056,(R Z930 u81 81)⟩,⟨(R u121 Z1268 121),(R Z2641 u123 123),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨Z459,(R (R Z1632 u28 28) u64 64),Z3325,Z459⟩,⟨(R (R Z666 u69 69) u79 79),(R u121 Z2102 121),Z3875,(R (R Z666 u69 69) u79 79)⟩,⟨(R Z986 u81 81),Z2383,Z4123,(R Z986 u81 81)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z2849,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1514,(R u121 Z3132 121),(R u65 Z65 65)⟩,⟨Z502,(R Z1791 u33 33),Z3510,Z502⟩,⟨(R u15 Z786 15),(R Z2217 u123 123),Z3939,(R u15 Z786 15)⟩,⟨(R u85 Z1104 85),Z2444,(R u85 Z1104 85),(R u85 Z1104 85)⟩⟩,⟨⟨Z149,Z1544,(R Z3210 u122 122),Z149⟩,⟨(R u15 Z531 15),(R u37 Z1910 37),Z3651,(R u15 Z531 15)⟩,⟨(R Z827 u79 79),(R u101 Z2313 101),Z4025,(R Z827 u79 79)⟩,⟨(R u85 Z1171 85),(R u114 Z2583 114),(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨Z333,Z1580,(R u124 Z3296 124),Z333⟩,⟨Z592,(R u101 Z1997 101),Z3758,Z592⟩,⟨Z967,Z2365,Z4064,Z967⟩,⟨(R u121 Z1280 121),(R u36 Z2657 36),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨Z470,Z1647,Z3335,Z470⟩,⟨Z709,(R (R Z2139 u41 41) u44 44),Z3884,Z709⟩,⟨(R Z1013 u28 28),Z2388,(R (R Z4137 u56 56) u120 120),(R Z1013 u28 28)⟩,⟨(R (R Z1390 u92 92) u123 123),(R (R Z2855 u117 117) u120 120),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨Z88,Z1527,(R u121 Z3144 121),Z88⟩,⟨Z507,(R (R Z1813 u97 97) u100 100),Z3525,Z507⟩,⟨Z793,Z2250,Z3946,Z793⟩,⟨(R u85 Z1111 85),(R (R Z2461 u44 44) u64 64),(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨(R u36 Z159 36),Z1553,(R (R (R Z3234 u59 59) u61 61) u64 64),(R u36 Z159 36)⟩,⟨Z547,(R u101 Z1938 101),Z3666,Z547⟩,⟨(R u114 Z922 114),Z2332,Z4033,(R u114 Z922 114)⟩,⟨Z1193,(R (R u114 Z2591 114) u122 122),Z1193,Z1193⟩⟩,⟨⟨Z404,Z1588,Z3306,Z404⟩,⟨Z606,(R u36 Z2016 36),Z3764,Z606⟩,⟨Z971,Z2370,Z4072,Z971⟩,⟨Z1322,(R u124 (R u114 Z2688 114) 124),Z1322,Z1322⟩⟩,⟨⟨Z474,(R Z1655 u92 92),Z3417,Z474⟩,⟨Z721,(R Z2166 u122 122),Z3896,Z721⟩,⟨(R Z1037 u92 92),(R u15 Z2392 15),Z4152,(R Z1037 u92 92)⟩,⟨(R u85 Z1475 85),(R u121 Z2943 121),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1500,(R u58 (R u57 Z2956 57) 58),(R u65 Z21 65)⟩,⟨Z492,(R u114 Z1755 114),Z3437,Z492⟩,⟨Z777,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3923,Z777⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2413,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z118 65),Z1537,Z3198,(R u65 Z118 65)⟩,⟨(R u15 Z517 15),(R u37 Z1873 37),Z3602,(R u15 Z517 15)⟩,⟨Z817,(R u124 Z2261 124),(R (R Z3957 u56 56) u120 120),Z817⟩,⟨(R u85 Z1156 85),Z2480,(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨Z175,Z1560,(R Z3258 u123 123),Z175⟩,⟨(R Z564 u79 79),(R u37 Z1961 37),Z3719,(R Z564 u79 79)⟩,⟨(R u114 Z927 114),Z2343,Z4049,(R u114 Z927 114)⟩,⟨Z1222,Z2630,Z1222,Z1222⟩⟩,⟨⟨(R u65 Z443 65),Z1606,Z3321,(R u65 Z443 65)⟩,⟨(R Z617 u92 92),(R u121 Z2093 121),Z3823,(R Z617 u92 92)⟩,⟨Z982,Z2377,Z4115,Z982⟩,⟨(R (R Z1340 u92 92) u122 122),Z2806,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1511,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),(R u1 Z43 1)⟩,⟨Z499,(R u36 Z1770 36),Z3467,Z499⟩,⟨(R u15 Z783 15),(R (R Z2196 u41 41) u59 59),Z3930,(R u15 Z783 15)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2425,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z129 65),Z1541,(R Z3206 u122 122),(R u65 Z129 65)⟩,⟨Z521,(R u101 Z1895 101),Z3618,Z521⟩,⟨Z822,(R u37 Z2285 37),Z4019,Z822⟩,⟨(R u85 Z1167 85),(R u121 (R u114 Z2516 114) 121),(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨Z284,(R u15 Z1569 15),(R Z3263 u123 123),Z284⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1986 101),Z3746,(R (R Z589 u28 28) u44 44)⟩,⟨Z936,Z2356,Z4058,Z936⟩,⟨(R u121 Z1271 121),(R Z2642 u123 123),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z460,Z1634,Z3327,Z460⟩,⟨(R (R Z668 u69 69) u79 79),(R u121 Z2106 121),Z3880,(R (R Z668 u69 69) u79 79)⟩,⟨(R Z988 u81 81),Z2385,Z4124,(R Z988 u81 81)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z2850,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1515,(R u121 Z3137 121),(R u65 Z69 65)⟩,⟨Z504,Z1808,Z3512,Z504⟩,⟨(R u15 Z787 15),(R Z2219 u123 123),Z3943,(R u15 Z787 15)⟩,⟨(R u85 Z1106 85),(R (R Z2458 u44 44) u64 64),(R u85 Z1106 85),(R u85 Z1106 85)⟩⟩,⟨⟨(R u36 Z150 36),Z1545,Z3211,(R u36 Z150 36)⟩,⟨Z541,(R u101 Z1932 101),Z3654,Z541⟩,⟨Z883,(R u101 Z2322 101),Z4027,Z883⟩,⟨Z1180,(R u114 Z2586 114),Z1180,Z1180⟩⟩,⟨⟨Z400,Z1583,(R u124 Z3297 124),Z400⟩,⟨Z595,(R u101 Z1998 101),Z3760,Z595⟩,⟨Z968,Z2366,Z4068,Z968⟩,⟨(R Z1282 u81 81),(R u124 (R u114 Z2675 114) 124),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨Z471,Z1648,Z3337,Z471⟩,⟨Z718,Z2152,Z3885,Z718⟩,⟨(R Z1014 u28 28),(R u15 Z2389 15),Z4139,(R Z1014 u28 28)⟩,⟨(R (R Z1391 u92 92) u123 123),(R (R Z2856 u117 117) u120 120),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1529,(R Z3155 u117 117),(R u1 Z89 1)⟩,⟨Z512,(R (R Z1814 u97 97) u100 100),Z3572,Z512⟩,⟨Z796,(R u124 Z2252 124),Z3950,Z796⟩,⟨(R u85 Z1112 85),Z2466,(R u85 Z1112 85),(R u85 Z1112 85)⟩⟩,⟨⟨(R u36 Z160 36),Z1554,(R (R Z3236 u59 59) u64 64),(R u36 Z160 36)⟩,⟨Z548,(R u101 Z1939 101),Z3668,Z548⟩,⟨Z923,Z2333,Z4034,Z923⟩,⟨Z1199,(R (R u114 Z2592 114) u122 122),Z1199,Z1199⟩⟩,⟨⟨(R u1 Z411 1),Z1592,(R u124 Z3309 124),(R u1 Z411 1)⟩,⟨(R Z612 u92 92),(R u36 Z2022 36),Z3786,(R Z612 u92 92)⟩,⟨Z972,Z2371,(R (R Z4075 u56 56) u120 120),Z972⟩,⟨(R (R Z1336 u92 92) u122 122),(R u114 Z2796 114),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨Z475,(R Z1657 u92 92),Z3432,Z475⟩,⟨Z723,(R Z2167 u122 122),Z3909,Z723⟩,⟨(R Z1039 u92 92),Z2394,Z4153,(R Z1039 u92 92)⟩,⟨(R u85 Z1481 85),(R u121 Z2944 121),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1501,(R u124 Z3095 124),(R u65 Z25 65)⟩,⟨Z495,(R u114 Z1758 114),Z3439,Z495⟩,⟨(R u15 Z778 15),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3924,(R u15 Z778 15)⟩,⟨(R u85 Z1060 85),Z2414,(R u85 Z1060 85),(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1538,Z3199,(R u65 Z126 65)⟩,⟨(R u15 Z518 15),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3613,(R u15 Z518 15)⟩,⟨Z818,(R u124 Z2265 124),Z3959,Z818⟩,⟨(R u85 Z1157 85),Z2484,(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨Z178,Z1562,(R Z3259 u123 123),Z178⟩,⟨Z565,(R u37 Z1969 37),Z3721,Z565⟩,⟨(R u114 Z928 114),Z2344,Z4050,(R u114 Z928 114)⟩,⟨(R Z1230 u120 120),Z2636,(R Z1230 u120 120),(R Z1230 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1629 u28 28) u64 64),Z3322,(R u65 Z447 65)⟩,⟨(R Z643 u5 5),(R u121 Z2096 121),Z3830,(R Z643 u5 5)⟩,⟨(R Z983 u81 81),Z2379,(R (R Z4120 u56 56) u120 120),(R Z983 u81 81)⟩,⟨Z1341,Z2823,Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1512,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),(R u65 Z63 65)⟩,⟨Z500,(R u36 Z1773 36),Z3488,Z500⟩,⟨(R u15 Z784 15),Z2198,Z3931,(R u15 Z784 15)⟩,⟨(R u21 Z1077 21),(R Z2432 u79 79),(R u21 Z1077 21),(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1542,(R Z3207 u122 122),(R u65 Z130 65)⟩,⟨Z522,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3619,Z522⟩,⟨Z823,(R u101 Z2304 101),Z4023,Z823⟩,⟨(R u85 Z1168 85),(R u114 Z2579 114),(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨Z287,(R u15 Z1572 15),(R u124 Z3291 124),Z287⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1995 101),Z3747,(R (R Z590 u28 28) u44 44)⟩,⟨Z943,Z2359,(R (R Z4061 u56 56) u120 120),Z943⟩,⟨(R u121 Z1274 121),(R Z2644 u123 123),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨Z462,Z1642,Z3328,Z462⟩,⟨(R (R Z670 u69 69) u79 79),(R Z2112 u97 97),Z3881,(R (R Z670 u69 69) u79 79)⟩,⟨Z989,(R u15 Z2386 15),(R (R Z4129 u56 56) u120 120),Z989⟩,⟨(R (R Z1366 u28 28) u59 59),Z2851,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1516,(R u121 Z3138 121),(R u65 Z70 65)⟩,⟨Z505,Z1809,Z3522,Z505⟩,⟨Z789,(R Z2220 u123 123),Z3944,Z789⟩,⟨(R u85 Z1107 85),(R Z2459 u64 64),(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨Z155,Z1547,(R (R (R Z3232 u59 59) u61 61) u64 64),Z155⟩,⟨Z542,(R u101 Z1936 101),Z3656,Z542⟩,⟨(R (R Z908 u17 17) u50 50),Z2329,(R (R Z4030 u56 56) u120 120),(R (R Z908 u17 17) u50 50)⟩,⟨Z1182,(R (R u114 Z2588 114) u122 122),Z1182,Z1182⟩⟩,⟨⟨Z401,Z1584,(R u124 Z3302 124),Z401⟩,⟨Z600,(R u101 Z2000 101),Z3762,Z600⟩,⟨Z969,Z2367,Z4069,Z969⟩,⟨Z1288,(R u114 Z2677 114),Z1288,Z1288⟩⟩,⟨⟨Z472,Z1652,Z3339,Z472⟩,⟨Z719,Z2158,Z3886,Z719⟩,⟨Z1025,Z2390,Z4140,Z1025⟩,⟨(R (R Z1392 u92 92) u123 123),(R u121 Z2940 121),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1530,Z3158,(R u1 Z91 1)⟩,⟨(R u15 Z513 15),(R (R u36 Z1840 36) u44 44),Z3575,(R u15 Z513 15)⟩,⟨Z797,Z2253,Z3951,Z797⟩,⟨(R u21 Z1131 21),Z2468,(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩,⟨⟨(R u36 Z161 36),Z1557,Z3246,(R u36 Z161 36)⟩,⟨Z554,(R u101 Z1940 101),Z3670,Z554⟩,⟨(R u114 Z924 114),Z2340,Z4041,(R u114 Z924 114)⟩,⟨Z1213,Z2594,Z1213,Z1213⟩⟩,⟨⟨(R u1 Z417 1),Z1597,(R Z3314 u120 120),(R u1 Z417 1)⟩,⟨(R Z614 u92 92),(R u36 Z2029 36),Z3789,(R Z614 u92 92)⟩,⟨Z979,Z2372,Z4077,Z979⟩,⟨(R (R Z1337 u92 92) u122 122),(R u114 Z2797 114),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨Z484,(R Z1658 u92 92),Z3433,Z484⟩,⟨(R u15 Z747 15),(R Z2168 u122 122),(R (R Z3914 u56 56) u120 120),(R u15 Z747 15)⟩,⟨(R Z1040 u92 92),(R u15 Z2401 15),(R (R Z4163 u56 56) u120 120),(R Z1040 u92 92)⟩,⟨(R u85 Z1482 85),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2613685 ok2613685)
