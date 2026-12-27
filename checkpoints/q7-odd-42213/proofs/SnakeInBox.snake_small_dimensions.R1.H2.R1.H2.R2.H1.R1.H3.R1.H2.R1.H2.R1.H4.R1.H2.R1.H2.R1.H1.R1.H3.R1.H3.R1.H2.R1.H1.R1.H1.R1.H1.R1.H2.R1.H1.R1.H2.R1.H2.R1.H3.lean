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
private def s2612834 : Store4 := (node (node (node (node (node (lf 57349) (lf 127007486173319) (lf 1335392) (lf 57349)) (node (lf 117110136283269) (lf 69825498701855) (lf 14227955796) (lf 117110136283269)) (node (lf 88859811120685952352403462) (lf 3375385) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 103366241058964) (lf 9663922192) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 11074117765) (lf 1679437) (lf 11275165736) (lf 11074117765)) (node (lf 100615582834823) (lf 131407143297191) (lf 15436071014) (lf 100615582834823)) (node (lf 10920940892388331913224) (lf 3195179) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12550824091) (lf 10201333784) (lf 12550824091) (lf 12550824091))) (node (node (lf 1677795333) (lf 14295802005) (lf 12214362166) (lf 1677795333)) (node (lf 86441664369572614550798358) (lf 16040911055) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12684992677) (lf 3244363) (lf 12684992677) (lf 12684992677)) (node (lf 35738356211743) (lf 10469769244) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 29138736029715) (lf 53332555816989) (lf 1015872) (lf 29138736029715)) (node (lf 1351843) (lf 210015244501054) (lf 1351843) (lf 1351843)) (node (lf 11879702697) (lf 3424615) (lf 11879702697) (lf 11879702697)) (node (lf 1630403) (lf 1015838) (lf 1630403) (lf 1630403)))) (node (node (node (lf 1597573) (lf 1477237857080344584) (lf 1925283) (lf 1597573)) (node (lf 30238247673875) (lf 1585320401457348640) (lf 14362083414) (lf 30238247673875)) (node (lf 100616656707719) (lf 3490073) (lf 100616656707719) (lf 100616656707719)) (node (lf 170427993604118) (lf 85772107743256) (lf 170427993604118) (lf 170427993604118))) (node (node (lf 1006706695) (lf 16040714439) (lf 100067638165556) (lf 1006706695)) (node (lf 10330320810210796666888) (lf 7047274537) (lf 1925246) (lf 10330320810210796666888)) (node (lf 92919873962120) (lf 3359031) (lf 92919873962120) (lf 92919873962120)) (node (lf 35738222026805) (lf 10201563160) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 92919001325703) (lf 188022797295638) (lf 12214599734) (lf 92919001325703)) (node (lf 35736342749209) (lf 130857723101360) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228259887) (lf 3359063) (lf 4228259887) (lf 4228259887)) (node (lf 69823216705591) (lf 286750) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 29138736029701) (lf 68725987057741) (lf 14362001475) (lf 29138736029701)) (node (lf 1351717) (lf 3227907) (lf 1351717) (lf 1351717)) (node (lf 12550840499) (lf 3342703) (lf 12550840499) (lf 12550840499)) (node (lf 5704884293) (lf 12080930868) (lf 5704884293) (lf 5704884293)))) (node (node (node (lf 1335443) (lf 1695949) (lf 1335422) (lf 1335443)) (node (lf 47830836387863) (lf 15839543492) (lf 14362312790) (lf 47830836387863)) (node (lf 6715398561535624495238) (lf 3522847) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 104465887019158) (lf 92369177608216) (lf 104465887019158) (lf 104465887019158))) (node (node (lf 13355786375) (lf 6510223377) (lf 117659824472116) (lf 13355786375)) (node (lf 10805780631) (lf 1925347) (lf 10805780631) (lf 10805780631)) (node (lf 10994736881380318609442) (lf 3350935) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 68723839311917) (lf 10940022812) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 1812111379) (lf 14430036119) (lf 12214845494) (lf 1812111379)) (node (lf 53328528777241) (lf 137454121795762) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819243183) (lf 3539287) (lf 12819243183) (lf 12819243183)) (node (lf 12819316910) (lf 12214255646) (lf 12819316910) (lf 12819316910))) (node (node (lf 99516339626131) (lf 53332690034775) (lf 15436636262) (lf 99516339626131)) (node (lf 11611218085) (lf 3326211) (lf 11611218085) (lf 11611218085)) (node (lf 1482805) (lf 3219847) (lf 1482805) (lf 1482805)) (node (lf 954875284410613892) (lf 1335360) (lf 954875284410613892) (lf 954875284410613892)))) (node (node (node (lf 1409359877) (lf 1925327) (lf 11274838056) (lf 1409359877)) (node (lf 47830836371475) (lf 61029808136231) (lf 1015904) (lf 47830836371475)) (node (lf 1384489) (lf 3375401) (lf 1384489) (lf 1384489)) (node (lf 12819341499) (lf 10201096216) (lf 12819341499) (lf 12819341499))) (node (node (lf 13356032135) (lf 8043744303020015894674) (lf 15772057652) (lf 13356032135)) (node (lf 10404369013426366930962) (lf 1957999) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1925295) (lf 3522881) (lf 1925295) (lf 1925295)) (node (lf 103916332482716) (lf 10469507100) (lf 103916332482716) (lf 103916332482716))) (node (node (lf 14161207443) (lf 14363033752) (lf 14362001472) (lf 14161207443)) (node (lf 53330676293649) (lf 16846119099) (lf 53330676293649) (lf 53330676293649)) (node (lf 1450033) (lf 3490145) (lf 1450033) (lf 1450033)) (node (lf 1441187618913386528) (lf 14362001438) (lf 1441187618913386528) (lf 1441187618913386528))) (node (node (lf 99516071190661) (lf 69825498701911) (lf 1597566) (lf 99516071190661)) (node (lf 12148056197) (lf 3514795) (lf 12148056197) (lf 12148056197)) (node (lf 103366241173668) (lf 3441023) (lf 103366241173668) (lf 103366241173668)) (node (lf 5839052807) (lf 14228414548) (lf 5839052807) (lf 5839052807))))) (node (node (node (node (lf 9518817198302440767492) (lf 127008023044231) (lf 15435874339) (lf 9518817198302440767492)) (node (lf 7822122132367603810436) (lf 69825364451415) (lf 15772319828) (lf 7822122132367603810436)) (node (lf 100617059377319) (lf 3408153) (lf 100617059377319) (lf 100617059377319)) (node (lf 1499191) (lf 9663963152) (lf 1499191) (lf 1499191))) (node (node (lf 11074183301) (lf 6241787981) (lf 15771959336) (lf 11074183301)) (node (lf 118209782145171) (lf 130857387704518) (lf 1015915) (lf 118209782145171)) (node (lf 97318121824421) (lf 3309867) (lf 97318121824421) (lf 97318121824421)) (node (lf 16845856923) (lf 126454038577176) (lf 16845856923) (lf 16845856923))) (node (node (lf 22541666230281) (lf 990909030104334484) (lf 13087719478) (lf 22541666230281)) (node (lf 86441664369572614550798350) (lf 16040911023) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 15906349229) (lf 3293515) (lf 15906349229) (lf 15906349229)) (node (lf 69823350956087) (lf 10469859356) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 46730922074131) (lf 53332555767885) (lf 1032256) (lf 46730922074131)) (node (lf 1368227) (lf 1720444884026638398) (lf 1368227) (lf 1368227)) (node (lf 11879686313) (lf 3457383) (lf 11879686313) (lf 11879686313)) (node (lf 1728707) (lf 1032222) (lf 1728707) (lf 1728707)))) (node (node (node (lf 1204359) (lf 1477237857751449608) (lf 1015843) (lf 1204359)) (node (lf 47830433718291) (lf 1585320401457250336) (lf 126458199326806) (lf 47830433718291)) (node (lf 127005875314855) (lf 3522841) (lf 127005875314855) (lf 127005875314855)) (node (lf 1396149973036613654) (lf 10200793112) (lf 1396149973036613654) (lf 1396149973036613654))) (node (node (lf 2617319431) (lf 1712209) (lf 12080119860) (lf 2617319431)) (node (lf 1261025489527685140) (lf 909419) (lf 1032316) (lf 1261025489527685140)) (node (lf 96768366002312) (lf 3424567) (lf 96768366002312) (lf 96768366002312)) (node (lf 68723839311931) (lf 10201579544) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 92919001325701) (lf 188022327394326) (lf 126456051843126) (lf 92919001325701)) (node (lf 53328528793625) (lf 2056371) (lf 53328528793625) (lf 53328528793625)) (node (lf 3288719375) (lf 3424599) (lf 3288719375) (lf 3288719375)) (node (lf 69823216672799) (lf 1335326) (lf 69823216672799) (lf 69823216672799))) (node (node (lf 46730922074117) (lf 53332555702301) (lf 14362894422) (lf 46730922074117)) (node (lf 29140078370853) (lf 3252619) (lf 29140078370853) (lf 29140078370853)) (node (lf 12148170899) (lf 3482023) (lf 12148170899) (lf 12148170899)) (node (lf 14295867589) (lf 12214255651) (lf 14295867589) (lf 14295867589)))) (node (node (node (lf 1597587) (lf 1794253) (lf 98967321215016) (lf 1597587)) (node (lf 30238247673863) (lf 15839543460) (lf 14362329174) (lf 30238247673863)) (node (lf 8486322024707362447522) (lf 3211559) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100617260679318) (lf 98966247473176) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 11208351879) (lf 14698586323) (lf 12080382004) (lf 11208351879)) (node (lf 10268893321) (lf 2056427) (lf 10268893321) (lf 10268893321)) (node (lf 1433773) (lf 3375425) (lf 1433773) (lf 1433773)) (node (lf 68723839311901) (lf 92369446043676) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 1812127763) (lf 1761493) (lf 548928) (lf 1812127763)) (node (lf 53330676293661) (lf 1024085) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819226791) (lf 3318163) (lf 12819226791) (lf 12819226791)) (node (lf 12819284142) (lf 524318) (lf 12819284142) (lf 12819284142))) (node (node (lf 117110136283283) (lf 69825498701915) (lf 1015875) (lf 117110136283283)) (node (lf 99517145063557) (lf 3350935) (lf 99517145063557) (lf 99517145063557)) (node (lf 1387141674136010772) (lf 3416479) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 1630279) (lf 1597475) (lf 1630279) (lf 1630279)))) (node (node (node (lf 2483200005) (lf 1794243) (lf 116559507521576) (lf 2483200005)) (node (lf 47830836371463) (lf 1612349146718330950) (lf 1032288) (lf 47830836371463)) (node (lf 10920688686960707141640) (lf 3424553) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 12685107379) (lf 13087473688) (lf 12685107379) (lf 12685107379))) (node (node (lf 22541666164743) (lf 1744981) (lf 12080611380) (lf 22541666164743)) (node (lf 1286173) (lf 69826438291535) (lf 1286173) (lf 1286173)) (node (lf 1532067) (lf 3547567) (lf 1532067) (lf 1532067)) (node (lf 1564735) (lf 13087506460) (lf 1564735) (lf 1564735))) (node (node (lf 7748434236364146507923) (lf 1810525) (lf 786496) (lf 7748434236364146507923)) (node (lf 1335331) (lf 138004414546106) (lf 1335331) (lf 1335331)) (node (lf 35737416622121) (lf 3514795) (lf 35737416622121) (lf 35737416622121)) (node (lf 565315) (lf 786462) (lf 565315) (lf 565315))) (node (node (lf 117110136316053) (lf 53332690001951) (lf 117661971955796) (lf 117110136316053)) (node (lf 1368103) (lf 3547567) (lf 1368103) (lf 1368103)) (node (lf 103366241173652) (lf 3506559) (lf 103366241173652) (lf 103366241173652)) (node (lf 56630687948871) (lf 14362001443) (lf 56630687948871) (lf 56630687948871))))) (node (node (node (node (lf 1204357) (lf 963883583311200390) (lf 15436374118) (lf 1204357)) (node (lf 1237015) (lf 52232909938719) (lf 14228095060) (lf 1237015)) (node (lf 96218610196615) (lf 3424537) (lf 96218610196615) (lf 96218610196615)) (node (lf 170428463505446) (lf 9664692240) (lf 170428463505446) (lf 170428463505446))) (node (node (lf 13221666949) (lf 15906480325) (lf 11275305000) (lf 13221666949)) (node (lf 118209782145159) (lf 130857387704486) (lf 1925244) (lf 118209782145159)) (node (lf 96768366002340) (lf 3326251) (lf 96768366002340) (lf 96768366002340)) (node (lf 9224227824150620029082) (lf 10201423896) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 2751668233) (lf 1761367) (lf 116560447045686) (lf 2751668233)) (node (lf 86441664369572614550765582) (lf 1958125) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1433647) (lf 3342667) (lf 1433647) (lf 1433647)) (node (lf 69823350956079) (lf 10469998620) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 15944596496389) (lf 68725987057749) (lf 14227767363) (lf 15944596496389)) (node (lf 1466531) (lf 3195139) (lf 1466531) (lf 1466531)) (node (lf 11879653521) (lf 3211631) (lf 11879653521) (lf 11879653521)) (node (lf 1859779) (lf 11274616867) (lf 1859779) (lf 1859779)))) (node (node (node (lf 1335431) (lf 1477237857751433224) (lf 1335420) (lf 1335431)) (node (lf 17044108140551) (lf 1585320401323032608) (lf 14362173526) (lf 17044108140551)) (node (lf 127005875364007) (lf 3326235) (lf 127005875364007) (lf 127005875364007)) (node (lf 105015642841255) (lf 10200834072) (lf 105015642841255) (lf 105015642841255))) (node (node (lf 10134560903) (lf 6510223439) (lf 12080144436) (lf 10134560903)) (node (lf 1261025489527685128) (lf 1941739) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 96768365985928) (lf 3506487) (lf 96768365985928) (lf 96768365985928)) (node (lf 35738221977645) (lf 10469228572) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 7674638247921714299016) (lf 1540282755446259734) (lf 15772074038) (lf 7674638247921714299016)) (node (lf 53330676293663) (lf 1859763) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228243495) (lf 3473751) (lf 4228243495) (lf 4228243495)) (node (lf 69823216607263) (lf 11274616862) (lf 69823216607263) (lf 69823216607263))) (node (node (lf 83418980840616371454885892) (lf 68725987057693) (lf 786499) (lf 83418980840616371454885892)) (node (lf 24741763391493) (lf 3260675) (lf 24741763391493) (lf 24741763391493)) (node (lf 12550856883) (lf 3252619) (lf 12550856883) (lf 12550856883)) (node (lf 13758931077) (lf 12215148598) (lf 13758931077) (lf 13758931077)))) (node (node (node (lf 873787397950718084) (lf 1925325) (lf 100066832859176) (lf 873787397950718084)) (node (lf 47830433718279) (lf 15168209060) (lf 15435874400) (lf 47830433718279)) (node (lf 8486285992611741450374) (lf 3309863) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 104465886920854) (lf 100065759117336) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 11208417415) (lf 14295916691) (lf 126455917625396) (lf 11208417415)) (node (lf 10268876937) (lf 1941709) (lf 10268876937) (lf 10268876937)) (node (lf 1417379) (lf 3440961) (lf 1417379) (lf 1417379)) (node (lf 103916399665309) (lf 98966515908636) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 10134659219) (lf 1761433) (lf 1597504) (lf 10134659219)) (node (lf 35736342700049) (lf 1024053) (lf 35736342700049) (lf 35736342700049)) (node (lf 16040452263) (lf 3375457) (lf 16040452263) (lf 16040452263)) (node (lf 1441187619047702560) (lf 1597470) (lf 1441187619047702560) (lf 1441187619047702560))) (node (node (lf 99516339658901) (lf 53332690034719) (lf 1597564) (lf 99516339658901)) (node (lf 12148088997) (lf 3449251) (lf 12148088997) (lf 12148088997)) (node (lf 103915996995749) (lf 3359103) (lf 103915996995749) (lf 103915996995749)) (node (lf 5839118407) (lf 1597603) (lf 5839118407) (lf 5839118407)))) (node (node (node (lf 10000343173) (lf 1925339) (lf 117659019165736) (lf 10000343173)) (node (lf 47832447049751) (lf 1612345848116068390) (lf 15772467302) (lf 47832447049751)) (node (lf 10920940888539839889416) (lf 3457321) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 16845873339) (lf 116558433779736) (lf 16845873339) (lf 16845873339))) (node (node (lf 1677795335) (lf 1531274456545656852) (lf 12080627764) (lf 1677795335)) (node (lf 88521223348365) (lf 69826438291503) (lf 88521223348365) (lf 88521223348365)) (node (lf 1053944579064430754) (lf 3375433) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 35738356244535) (lf 116558702215196) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 1220629) (lf 53332555817045) (lf 15435874368) (lf 1220629)) (node (lf 303139) (lf 210015244632158) (lf 303139) (lf 303139)) (node (lf 35737416605737) (lf 3539297) (lf 35737416605737) (lf 35737416605737)) (node (lf 581699) (lf 15435874334) (lf 581699) (lf 581699))) (node (node (lf 99516339626117) (lf 69825498701903) (lf 14227865684) (lf 99516339626117)) (node (lf 56628540153895) (lf 3383707) (lf 56628540153895) (lf 56628540153895)) (node (lf 99517749035156) (lf 3539327) (lf 99517749035156) (lf 99517749035156)) (node (lf 56630687883271) (lf 14362632278) (lf 56630687883271) (lf 56630687883271))))) (node (node (node (node (lf 1335429) (lf 7047094343) (lf 1925155) (lf 1335429)) (node (lf 17044108140563) (lf 69825364418591) (lf 14228111444) (lf 17044108140563)) (node (lf 127005338443943) (lf 3473689) (lf 127005338443943) (lf 127005338443943)) (node (lf 170428463505430) (lf 9664708624) (lf 170428463505430) (lf 170428463505430))) (node (node (lf 13221798021) (lf 7449747535) (lf 11275321384) (lf 13221798021)) (node (lf 1253401) (lf 127008761233574) (lf 1032299) (lf 1253401)) (node (lf 792726454291169416) (lf 3391797) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1548349) (lf 15771828248) (lf 1548349) (lf 1548349))) (node (node (lf 92918464454791) (lf 188022797295686) (lf 117659958689846) (lf 92918464454791)) (node (lf 35736342749213) (lf 1941681) (lf 35736342749213) (lf 35736342749213)) (node (lf 3288719399) (lf 3391829) (lf 3288719399) (lf 3288719399)) (node (lf 69823350956063) (lf 10470015004) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 46731190542357) (lf 53332555767837) (lf 14228676692) (lf 46731190542357)) (node (lf 1859747) (lf 3219847) (lf 1859747) (lf 1859747)) (node (lf 12282405043) (lf 3285391) (lf 12282405043) (lf 12282405043)) (node (lf 1613893) (lf 12080021539) (lf 1613893) (lf 1613893)))) (node (node (node (lf 1597575) (lf 12175328519692063703106) (lf 1032227) (lf 1597575)) (node (lf 30238650343447) (lf 1892579) (lf 15772336214) (lf 30238650343447)) (node (lf 127005875298439) (lf 3490079) (lf 127005875298439) (lf 127005875298439)) (node (lf 104465887019174) (lf 10939990040) (lf 104465887019174) (lf 104465887019174))) (node (node (lf 11208302727) (lf 6510223437) (lf 116560312827956) (lf 11208302727)) (node (lf 1261025489527668744) (lf 1958123) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 385069) (lf 3522871) (lf 385069) (lf 385069)) (node (lf 68723839311925) (lf 10469269532) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 7674638256168252850312) (lf 14430134471) (lf 12214829110) (lf 7674638256168252850312)) (node (lf 35736342732825) (lf 1728691) (lf 35736342732825) (lf 35736342732825)) (node (lf 7449600047) (lf 3490135) (lf 7449600047) (lf 7449600047)) (node (lf 12819316918) (lf 12080021534) (lf 12819316918) (lf 12819316918))) (node (node (lf 99516071190675) (lf 121510666272924) (lf 1597536) (lf 99516071190675)) (node (lf 99517413531813) (lf 3293443) (lf 99517413531813) (lf 99517413531813)) (node (lf 12282388627) (lf 3449251) (lf 12282388627) (lf 12282388627)) (node (lf 14295801989) (lf 524323) (lf 14295801989) (lf 14295801989)))) (node (node (node (lf 1089541) (lf 1794255) (lf 11274813480) (lf 1089541)) (node (lf 47832447000599) (lf 1892455) (lf 1925216) (lf 47832447000599)) (node (lf 8486322024707295297670) (lf 3326247) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 855784546461073558) (lf 10201071640) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 13355901063) (lf 14698602707) (lf 12080472116) (lf 13355901063)) (node (lf 1269787) (lf 1941677) (lf 1269787) (lf 1269787)) (node (lf 1532079) (lf 3506497) (lf 1532079) (lf 1532079)) (node (lf 103915996946589) (lf 100066027552796) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 14161191059) (lf 1745049) (lf 14227767360) (lf 14161191059)) (node (lf 53330676293657) (lf 696373) (lf 53330676293657) (lf 53330676293657)) (node (lf 16040583343) (lf 3440993) (lf 16040583343) (lf 16040583343)) (node (lf 1441187619047604256) (lf 14227767326) (lf 1441187619047604256) (lf 1441187619047604256))) (node (node (lf 117108525703317) (lf 53332690001999) (lf 1032259) (lf 117108525703317)) (node (lf 12148121765) (lf 3482023) (lf 12148121765) (lf 12148121765)) (node (lf 103915996881045) (lf 3383707) (lf 103915996881045) (lf 103915996881045)) (node (lf 6912925767) (lf 14227767331) (lf 6912925767) (lf 6912925767)))) (node (node (node (lf 13221568645) (lf 1053962173398220994) (lf 11275075624) (lf 13221568645)) (node (lf 100615582834835) (lf 127008828350631) (lf 15436054630) (lf 100615582834835)) (node (lf 10920940892388331929608) (lf 3522857) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 16845889723) (lf 117657945423896) (lf 16845889723) (lf 16845889723))) (node (node (lf 22541666164741) (lf 14295916741) (lf 12214337590) (lf 22541666164741)) (node (lf 8117288054694580748428) (lf 13503516619794991923246) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685025453) (lf 3424585) (lf 12685025453) (lf 12685025453)) (node (lf 69823350956091) (lf 117658213859356) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 15944596496403) (lf 68725987057755) (lf 1925184) (lf 15944596496403)) (node (lf 319523) (lf 210015244632126) (lf 319523) (lf 319523)) (node (lf 35737416572945) (lf 3359079) (lf 35737416572945) (lf 35737416572945)) (node (lf 1614019) (lf 876574) (lf 1614019) (lf 1614019))) (node (node (lf 117110136348821) (lf 53332689936415) (lf 126458065109076) (lf 117110136348821)) (node (lf 88859811084653856798556166) (lf 3277077) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 846776247694688404) (lf 83572547584016) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 127008023109831) (lf 786467) (lf 127008023109831) (lf 127008023109831))))))
set_option maxRecDepth 65536 in
private def p2612834 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd5a256c1f7048d 0x642257c30506de 0x3cc0c044b182ce 0x72c17044b380fa) (w 0xbf41a4824c896b 0x9ec25bc0ad0602 0x12ee13d824c8973 0xcf425ec3770691)) (q (w 0xbdc1b1829c867b 0xddc19442f7869a 0x12d21b1c301069b 0xb3415244b58502) (w 0x92425e8300897f 0xbd41bc82e08983 0x2740c344c38696 0x1bc03c8014898b))) (q (q (w 0x13261bb8374898f 0xa1c265c4c30491 0x24425d44cd813a 0x133e1bb83548977) (w 0x134e14584d186ea 0xd221a3c373068d 0x135612384cf899e 0xd6226bc10b054d)) (q (w 0x136e19b84d986b6 0x70c17044dd8516 0x13861bb833289bf 0x4f2271c34d0665) (w 0x1ec1de44e581de 0x1ec20943b5876a 0xd4c1a144e78836 0x13a6098820f0646)))) (q (q (q (w 0x52275c16b02f5 0xbcc19244ed80e6 0x1dc21743258262 0x5ea03bc3b500ea) (w 0xdcc19343b582ce 0xdce2708374864f 0x4c21afc37706bd 0xd2412443238646)) (q (w 0xdde1aa837585fa 0xf2e1e583d50029 0x13b21eac4e303a9 0x70c0c244e38102) (w 0x70c1ea818489db 0xc6c1b7833487ab 0x13be16c82d08637 0x91a278c0cd0715))) (q (q (w 0x61419682f9069e 0xd2a279c1c304f2 0x13de1bc84f586de 0x33427cc1c703ad) (w 0xd5c1b7833e89f7 0xcaa105c20b067f 0x6141abc37906de 0xdb417444fd85c2)) (q (w 0xb840e3838a86db 0xd0227fc27906f2 0xdb6107800306da 0x13fc17a834b048d) (w 0xb6a1a5c27903e6 0x5bc1688191033e 0xe5c1a5839e89ff 0x13940be434b84a6))))) (q (q (q (q (w 0x14060b3817c89cb 0x91a1a5c34b0755 0xb4c1d4424784f2 0x5a409e4503873a) (w 0x141e07a82928a0b 0xa2c284c4d105c1 0xbc2285c1c70502 0xb1c09642f185e6)) (q (w 0x140a179c0f50526 0x1c400a434b8696 0x14360b682d08a07 0xbd41bc82bf05bd) (w 0x13f40c2827d0656 0xbd61ad834e830b 0x12cc00a807109d5 0x13ae0b6813c8657))) (q (q (w 0x752287c2d30739 0x135414444db89b6 0x1446267828889ab 0x10ba289c0cb0976) (w 0xcb40c4451585aa 0x93417cc34f05f2 0x12e21a7c279012e 0xf3c02284b98122)) (q (w 0xbec18545178826 0xbac17480028617 0x8de11b84ee85d3 0xadc15a813d043e) (w 0x13ac0c842eb855a 0xbaa275c0e3021a 0x38c08684eb031a 0x13fa0c6c2ad056e)))) (q (q (q (w 0x540f88213042a 0x6341488293004e 0x84e0b38178831b 0xcba175c2fb063d) (w 0x5ac00a42fb85f6 0xcbe0bd84b3063f 0xc7a259c1070279 0x13ae0c0817b01f2)) (q (w 0xa5400f822503e1 0xbce07a82f30526 0x83a104c0450411 0x6d409e43418682) (w 0xcbe19781b7836e 0x6040bd80f3063d 0xb2c0ce84e4863f 0x8c41c342cb8566))) (q (q (w 0x1396011817a870f 0x13b2277c14102f5 0x13fe17e83298652 0x146606b80cb07a5) (w 0x35c14584ff06a9 0x146e047818a89ff 0x147606b80d10771 0x1ac049825d06d9)) (q (w 0x2bc056828900c6 0xca417e830106aa 0x35c27f822f045a 0xca61b180ac85fb) (w 0xf821a3c3470605 0x109402282fd0502 0x128c11d80fb05e6 0x78422784730816)))))) (q (q (q (q (q (w 0xbf616b843a85e7 0xbce255829f05e6 0x94412780e30319 0xe40f082f3031b) (w 0x11840ff823b053e 0xd8e0e5851a85e7 0xbce1a582d305e5 0x140a17cc2f90495)) (q (w 0x6dc109817b0046 0x8ec12c402382ce 0xdac18e42f385e6 0xdae13d8512863b) (w 0x8e071810d0045 0xcbe071832f0221 0x12e21b6c0970311 0xdbc18244ff8196))) (q (q (w 0x62a281c335060b 0x1444123418b8382 0x104057451184f2 0x76427083488a27) (w 0x13860f982468693 0x5ac121801f0029 0x4fc0be812d059e 0x7e271831f01de)) (q (w 0xb4407982350029 0x7c28284e302fa 0x85c10c832f04de 0xb2c12982050422) (w 0xa7c0858107063e 0x784071803909c6 0x8d407c8014803f 0x90e0f0821185a2)))) (q (q (q (w 0xa52137c3550511 0x5ac00a82cb83de 0xb3e0f084e302fa 0xa7c16781750485) (w 0x2b2121c0e30072 0xb6c12142cf808a 0x7841028217026e 0x90e12980390272)) (q (w 0x90c07184e309d5 0x2b2121c03903c2 0x84218fc1d90a06 0x81410c813d033a) (w 0x14040bd814104a6 0x7c121811102ce 0xe407181e109c6 0xdac1eb401f853e))) (q (q (w 0x1444243421184da 0xe40f0818c8487 0x11120c6c1ff053e 0x11ec243818d07aa) (w 0x35c07d81f30422 0x7c24281b30696 0x6dc195418d85e6 0x612083c0e3020e)) (q (w 0x4c419082e706ca 0x70c1ea81b10356 0xfdc07d8297090e 0x35c17984850902) (w 0x38c08881450696 0xef40118445020e 0x78401c8483031a 0x7c22b801f05e6))))) (q (q (q (q (w 0x9b4137401f85e6 0x7c28a402381a2 0x113a083c2f3090a 0x94c083413185aa) (w 0x12441a7844e828b 0x6360f08204830b 0x7cc0a282d50309 0xa4a0a2c34b01f6)) (q (w 0xb5425541238246 0x11820a2c145030b 0x133c145421185aa 0x12e41f0426f849a) (w 0x84406b81f3008a 0x51408584250696 0xb5408382530922 0x8d40b782d085cf))) (q (q (w 0xb9c28b8430846b 0x7c1a581f301ae 0x84421542e783fe 0xb9e00f82e705e7) (w 0x10a421584f30879 0xb9c08581450862 0x7fc00f81f301f6 0x7841298204803f)) (q (w 0x7e01c8107003e 0x13cc230410784ae 0x7cc07d844f0956 0xb4404f8238828b) (w 0x4f40cc819d0962 0x434280817b0282 0x131c248814502ce 0x81410c82170876)))) (q (q (q (w 0xe40f080e304aa 0x41e083801f053e 0xf120a2c2d70909 0x95400f421784ce) (w 0xb9e0e584cc853f 0x41c00f82570289 0x68c0d082d0820f 0x68e16a81068343)) (q (w 0xd641ad833703b1 0xb4c0834321851a 0xcbe169842e8657 0x7c12b81a3020e) (w 0xd2e0a081b88347 0x115a1a7c0f902f9 0xcae00f82570656 0x43422284f3090d))) (q (q (w 0x34c121435981f6 0xd640db83bd04da 0x86408381f301c6 0xcac01c81e1040a) (w 0x68c12b829f08f6 0x38c27541f3803e 0x81416981f2840b 0x68c00f80e3098e)) (q (w 0x7e08381e10072 0x41e14a82250525 0xb820d1c2d30955 0x146a0f9c287038e) (w 0xa9a102c08f0652 0x13941094219851e 0xe40c9424382ce 0xaf42744039806e))))))) (q (q (q (q (q (q (w 0x6641a5429f8576 0x922194c17d02f6 0xb340bc432b89ee 0xd66166817c8697) (w 0x742178c2f10005 0x4dc0dc41d18332 0xdae0aa818e86cb 0x59c25881530325)) (q (w 0x10be1b982e287ab 0x74625883d503a1 0xd3a25cc4ef02f9 0xcec19c407980f2) (w 0xa1c19581f28673 0x59c0e8817a898f 0xd601a818e83a3 0xa8a1b0c36f06c1))) (q (q (w 0xcec188436f851e 0xf8404e844e8623 0x133614382e08677 0xb6a089c0e30225) (w 0x78c11c42db8566 0x7c60ef81f08473 0x45a088c0e30221 0x38c08a411781c6)) (q (w 0x40606f8100822b 0xafa07fc0df01fd 0x2740c542bf8556 0xa7e155829e8317) (w 0xa177c2ef0005 0xbb400142e585ca 0xbb61a1820e8007 0xc22107c345041d)))) (q (q (q (w 0xd6c187430986b6 0xb961b882e4861f 0xbba001c3670005 0xd4c17642ef86a6) (w 0xc36198830c85db 0x5218bc331062d 0x77c00a41e383c6 0xcc61f9801483bf)) (q (w 0x520f0c1e10029 0x86c00a41e583ca 0xd0e23380148437 0x521a2c4550029) (w 0x11e400a435388ea 0xd9e235801486b7 0x521b8c4430029 0xe6c00a43f388e2))) (q (q (w 0x110e23780148737 0x87a00ac3bb0029 0xfd410f40138026 0x26004821e8777) (w 0xeea007c00f043d 0x36c198421f8812 0x79607381e48663 0xd121a1c3f90685)) (q (w 0x10341a9434587e2 0xd6e208835a86a7 0xdc21b3c3fd06cd 0x10141f9437187da) (w 0xe6e1c7839a8777 0x521f9c4010885 0x33428540158762 0xfd60e084c48763))))) (q (q (q (q (w 0xfe61be82fb030d 0xa4c0b482b70371 0x3d41ac818102fa 0x10160fb84348803) (w 0x3ce0b380f302f9 0x19c05783470479 0x9cc170406784ce 0xd1e0388342847b)) (q (w 0xa2213ac2750511 0x9cc11e840989a2 0x2240c3423d84ba 0x97612e8274886b) (w 0x21e03180870155 0xb8a001c00305fd 0xbba0e5c1cb0502 0x4c1a2427580be))) (q (q (w 0x2b217fc009001e 0xb8201dc03b011a 0x28c1a943458992 0xc0364443814a) (w 0xfc03580ae8007 0x115615582dc80db 0x9f4145822705b9 0x119e0df81d4844f)) (q (w 0xd4a235c02703bd 0x384235446f8102 0xbfe22f82fe88d7 0xc8a233c1ab08cd) (w 0xa92238c15b02ba 0x83223ac2c3021a 0x752106c28b067e 0x82c146433f8672)))) (q (q (q (w 0xc1419a81d48417 0x131628180ae88f3 0x61a217c42f03ad 0xd5c25a44cf869a) (w 0x1024170435786c6 0xf8414084aa86c7 0x12d626281d68813 0xec043806d05d1)) (q (w 0x9f413982ec8077 0x9f4139834080db 0x8160e0820484e7 0x5e2271c26d0511) (w 0xa2a272c0e501c2 0x52257c0af095e 0x56039807f0102 0x442267c1c3099d))) (q (q (w 0x44615382a302aa 0x70c267833303ad 0xa2426882dc82ab 0x1fc0db817a89a3) (w 0xa040e3842e89d7 0x23c0e0818689df 0x23c0e080c48a07 0x9fe13f828a8a0b)) (q (w 0x74a285c19f05b5 0xa220e7c1cf026e 0x12f425641d386ee 0xadc07b829286ef) (w 0xa8c00f82a48a23 0x145e1478290803f 0xd3a1b5c15706d5 0xd4258451b8102)))))) (q (q (q (q (q (w 0xa3c00f403582ce 0x22c04a82f08a3f 0x74a290c20f0492 0x92a291c25f04e2) (w 0xa3c168424b812e 0x149e16984728a4b 0x130a033c0d100cd 0x147a261c2790386)) (q (w 0xa22294c2e30572 0xc3c196452b819a 0x14b60e080c1061f 0x14be169825308c9) (w 0x140e047852d0a05 0x13ca296c1f10529 0x9e426f44f381fa 0x91c27b847708a6))) (q (q (w 0x140a229c1dd08ee 0x3240ea44df8192 0x140e147829489ef 0xa72297c52f08d1) (w 0x70c16f429d86be 0x134e26982e286bf 0x11b2298c24102f9 0x11cc297844108a6)) (q (w 0x114e29384648883 0xa22236c0d303a9 0x95c229452784f6 0x14be162829288a7) (w 0x14ce07a806f02f9 0x140229ac1670325 0x90414a453781ea 0x13c606b84f08483)))) (q (q (q (w 0x2400780130735 0x25c0c34539874e 0x9e4124453b869a 0x14fe169840a8a7b) (w 0xf9a2a0c2d307ed 0x13240f943e785aa 0xdec0f945438666 0x14dc1f2454585ea)) (q (w 0x151e06483c88a6f 0xf241fd84c7081d 0x21403e8331014a 0x11e405540a580aa) (w 0x6cc2a3805d010a 0x6ec20580a5075e 0x2042a040a5806a 0x102c02a80a50662))) (q (q (w 0x1640ce850c814b 0xa3c0868331027a 0x100c01a818f01f2 0x4740ea82a90376) (w 0xc1c184831d066e 0x36c06f8045015a 0x35c25c80dd080e 0x59c0bd81a707fe)) (q (w 0x14dc04280a50a02 0x7dc27f40a5814a 0x94c2a040dd808a 0x29605283ee88f3) (w 0xca420580730a81 0xf5420384b1036e 0x12e60b380a501b6 0x12e4198801d0259))))) (q (q (q (q (w 0x6dc19481930212 0x4f40a0813f02ce 0xf5406d84b10332 0xcca00ec407014a) (w 0x75415481f7053a 0x100c06f825307f6 0x1cc0408331021e 0x741f2853f07ee)) (q (w 0xfbc1d78329019e 0x101c06d81a7036e 0x6ec0b3819307aa 0xffa00ec0a50962) (w 0x12d206dc22b0762 0x132021c04302be 0xb82026c04f017a 0xffc264804f8502))) (q (q (w 0x1340ac81d70666 0xcc4017803301b6 0x151c021838300e2 0x5e40c980f507ca) (w 0x740bd805d0486 0xf2420781bb02ce 0xa2200ec0a50962 0xffc26c826d0502)) (q (w 0xebc0d981d5066e 0x151c20783c9003a 0x294258840b0376 0x95c2a0401d87de) (w 0x741c680438816 0x29604884c6803b 0x7c205ec27905b9 0x11e420540db844a)))) (q (q (q (w 0x37e06f836c844b 0xcb417a853d081d 0x10c1c6809701be 0xfac11283fb07fe) (w 0x63200ec3e7003a 0x37e15280438452 0x102a112c0cb0a4d 0x130c29e401d803a)) (q (w 0x7c217ac097053b 0x114c1cc4027804e 0xcc60648504865b 0x14ca1b6c0cd09dd) (w 0x19413a438382d6 0x13040554065803a 0xa6e0fb829a84eb 0x124a1c6c08b0491))) (q (q (w 0xf8a1ccc28104f6 0xe661cc83d904f2 0xa1604882850491 0xebe04880c90159) (w 0x88e14582230511 0xb9214fc01d053d 0x7417842e5803a 0xba600e82e885e3)) (q (w 0xc8a177c01d05dd 0x741924323803a 0xf2600e84e8864b 0xea1eac01d08e1) (w 0x74001403b803a 0x7600e85208007 0xe7a1f2c1c709ed 0xe721f3c25304ae)))))))) (q (q (q (q (q (q (q (w 0x13a1f5c47b04aa 0x26c124404f838e 0xfae1f383ea8137 0x13c19fc33f06f9) (w 0xbc4107404f838e 0x7640de83d487df 0x34c27143f783aa 0xffe07184b287f7)) (q (w 0x9d6064809104e9 0xa4a201c2650a55 0xab410a8291004e 0xc40c640278562) (w 0x85612980268063 0x552203c5450499 0x9320aac0d7012e 0xcca205c2790986))) (q (q (w 0xab42834345868a 0xabc00f440f8562 0x1292229c2b1092e 0x10e41268349035e) (w 0x63c0ca8167010a 0xcca0d7c45f02b2 0x6ec0eb824d86ee 0x35c0aa844d035e)) (q (w 0x123c1d3827903ee 0x125c013825304ae 0x114c24e845f02b2 0x1d40dc41558952) (w 0x9a0bcc17902fa 0x85424741af84ae 0xd2606b81d68377 0x11360648091096d)))) (q (q (q (w 0x55415882ad0245 0xb4410a82388247 0x8ec16b843902ce 0x2c158821d0566) (w 0x4e40918113022a 0xc62089c45302aa 0x11413c811f06ee 0x3ec0ac81bb0552)) (q (w 0xe9c24e84a9092e 0x554089848304ae 0x44e091842308a6 0x25c0e183f905c5) (w 0xb54252411f84f2 0xaa410641238872 0x9e4022849d0456 0x123c00f80d70592))) (q (q (w 0xab41578253092e 0xe9c22f81130562 0x79c01384a9035e 0xab420782910846) (w 0x13f2013c1230562 0x47c13c840b0532 0x12b2089c0970386 0x9e405e837909ea)) (q (w 0x48e1b0829a823f 0x4e60ec831b0241 0xb720aac0890155 0xb7a0d7c27d0576) (w 0x25417841bb837e 0x98c146408b8116 0x7140df8322841b 0x16e038805a842b))))) (q (q (q (q (w 0x47409081470201 0x47608782a680e3 0x3ae07581ad02e5 0xd4a090c27b07c1) (w 0x9c09e41478142 0x5ce01381b6827b 0x3a004c0270011 0x9c009400f804e)) (q (w 0x6de01384ea8027 0xa4a013c02707fd 0x5f2078c0f1056e 0xc8a10ec0e501c2) (w 0xeca0d4c1a9035a 0x3d410941ad8366 0x98e07a85028473 0x3fa0a3c147089d))) (q (q (w 0xe0c1a940ff829a 0xbc2024c0490096 0xa9a031c06300d6 0xc4095406b81be) (w 0x55c114813d02c6 0xb340ca84bf09ae 0xa92018c19302da 0x58409640df8586)) (q (w 0x53617b824a8257 0x55e13d80cd03a5 0x36c1494163813a 0x5cc0c04229852a) (w 0x9406d424b80ea 0x113a012c2950526 0x3bc09e40db85a6 0x5cc0bd818102d2)))) (q (q (q (w 0xa6e06581d28533 0x1182156c2d30931 0x9ec14d42af85a6 0x2de05b80c08537) (w 0x9e09e802701bd 0x1aa018c10b0061 0x48c1bc40c18216 0x48e13d827481bf)) (q (w 0x2aa13ac4c503a9 0x7ec1f742b18192 0x24415841fb83fa 0x27419581ca83fb) (w 0x10c08841cb84f2 0x25c13c84ca8087 0xace0fb84f28563 0xade06b8045095d))) (q (q (w 0x1e2164c53b0601 0x87414c407982ce 0x7ee0ee81fa843b 0x12b214cc0910535) (w 0x33c055429b85ee 0xc6617383da85ef 0xf5408d431b8892 0x3f40fb814c8237)) (q (w 0x7760ee82468657 0x306060803709ad 0xf920a8c1510279 0x25c1ba42478a86) (w 0x12f429e436184f2 0x14a21c1c30106eb 0x8621d3c1c304f2 0x3ec1bc84f509c2)))))) (q (q (q (q (q (w 0xe9c1be82fb09da 0x3c00981de874f 0x4e0f781eb043e 0x7ae01e81f9096d) (w 0x6fc1ea4095812a 0xba20dfc1d903aa 0xd341fa409b8136 0x14602884de83df)) (q (w 0x27604e80970715 0x7e61f180dd0755 0x7f20a6c0fd0299 0x11320fec1c10592) (w 0xaa4195421f850e 0x8bc135828c8593 0x7140ad81d684d7 0x33406983ac82b7))) (q (q (w 0x75e27283e8838b 0x26612480990135 0x89a01fc03f0115 0x53c15f409b8992) (w 0x734171422785ba 0x8260fb8208839b 0x144a15fc0c70715 0xc4c18a82e500ca)) (q (w 0xb960e1853a80cb 0x94c25182d30901 0xc56160836e8627 0xa2a189c3130919) (w 0xe40c6432b81b2 0xa9c0c982c104a2 0xb94199436f854a 0xe02172c1c303aa)))) (q (q (q (w 0x2aa06ac0d50192 0x4e200cc0ad0032 0x4e606b815d0362 0xac198830f0315) (w 0x2b420180030052 0xc041aa80510032 0x25c13d81ef03fa 0x3e41ac82ca8007)) (q (w 0xae12f820e8053 0xd0a028c0a707d5 0x264050809f002e 0x97c03b834103a2) (w 0x13d426c828907f6 0xde41bd822d045e 0x121406681f30762 0x5c4240846508ae))) (q (q (w 0x144243847d04f2 0xd140ea401787ae 0x5e00b851480a3 0x121203bc27b080d) (w 0x39c1534017802e 0x4d40bc409981c6 0xfa409d80e101ca 0x5c61c7840d05aa)) (q (w 0x39c071800d00d5 0x39c070829280d7 0x3f40fb82f882f3 0x39c07081068317) (w 0x41e0e482de81cf 0x75c0be807f0371 0x4ec07080e5026a 0x3341e540e587d2))))) (q (q (q (q (w 0x4ee1698342826b 0xb4c1a941b986a6 0x97c13b83c88393 0xb541a941d784d2) (w 0x88c0fa802a83e7 0x7f613d84bb044a 0xa2c0a481bd03ad 0x5260ec81d5051a)) (q (w 0x10f20dec257090d 0x52425541d781ea 0x129c231831f02ba 0xc2419b81a708ee) (w 0x25c056830b06ba 0x118c17683f68293 0x8b411784ab0a46 0x2b418483370292))) (q (q (w 0x126c2498045012e 0x69c23b84a704a6 0x8d41ad4149884e 0x4f4194819d006a) (w 0xa3c28f836b036e 0x10440ba814101f2 0xeac0a4845102ee 0x35c23140358936)) (q (w 0xd61d580350936 0x109c12981f90925 0xd601a84a10936 0x2441bb83010151) (w 0x34424983e30732 0x5ec02e807f078e 0x7dc0a6845102ce 0x94c249849b0552)))) (q (q (q (w 0x5ea054c427008a 0xa32068c13d02d2 0x1c20a0c22f04d2 0x7f41458317040e) (w 0x12f40f7831d06ba 0x7ac18083070616 0x12ac23183af09fe 0x109c0228477094e)) (q (w 0xe64048849b0196 0x126c24980a907c6 0x1c61d580e904a6 0x1c2054c1ff0629) (w 0x10f40de81d7006a 0xad41484035890e 0x9dc116826e80e3 0xd60c2803481d3))) (q (q (w 0x1b60ad806d0645 0x13e20a4c27909a1 0x99414c414d8192 0x5de129832e82eb) (w 0x145a0dbc32f0875 0x75e00981bd856a 0x766020803d05d1 0x64a0f5c22705c1)) (q (w 0x2da0f7c16f0146 0x142429540b78622 0x8b413f41f98502 0x66409f815083fb) (w 0xa3c07b8228827f 0x6660cc83b482a3 0x15c0cc80590961 0xed402a84b080af))))))) (q (q (q (q (q (q (w 0x15c168819d033e 0xef202bc167051e 0x54202cc4570366 0xa4c0a1817f00e6) (w 0xa3c086813d01ee 0x15c008800502ce 0x59c02a8192800b 0x50c0bf4055800a)) (q (w 0x4f20a1c0f70526 0xa9402a814306d6 0xa3c0088057000a 0x941a7400582ce) (w 0x2941f0405581f2 0x3dc012814280af 0xa9a012c167051e 0x59c147810f0072))) (q (q (w 0xa3c02a80050372 0x1c4007403982ce 0x67c16882330026 0xa840c68037032e) (w 0x11d4288813d02ce 0xb0401c806b051e 0xa5416581de806f 0x11ac162829080ab)) (q (w 0xdc153810f00aa 0xe40358005051e 0x78407c8054806f 0xa3c15282a3021e) (w 0xdc01c806b000a 0xa4416282a2806f 0x15407c846b03c2 0xa9201cc28f000a)))) (q (q (q (w 0xe40718179058a 0x80c08e4039851e 0x7b4160800880ab 0x3e40dc40a583be) (w 0x4f411b80a5052a 0xa8c04c810d004a 0xe40028167054e 0x266147803700aa)) (q (w 0x2411b84750279 0x78407c829503da 0xe40028167004a 0x2640ff828f00aa) (w 0x39c2964005806e 0xe4002800701c2 0x16147803700aa 0x1242012c0c90759))) (q (q (w 0x3fc0c4403785aa 0x53c16e4039830e 0x204014405585c2 0x20615482088053) (w 0x100204cc1f501d1 0xa0c0f540a5843a 0xd92071c369041e 0x24c03140e98266)) (q (w 0x764049c0af015a 0x3fe13e8273041e 0x552086c22f0419 0x10401e82f100c6) (w 0xb2424a40418126 0x3c10083148127 0xd7a038c28f00e2 0x43e06781c3067e))))) (q (q (q (q (w 0xb340b680f10279 0x4760e383e081e3 0x26a085c10b06dd 0x4ce180830b06ba) (w 0x10920a1c00505f9 0x50c24f414f8552 0xa720a1c44f029e 0x118424c81830676)) (q (w 0xf820a1c1430956 0x147c15c84ab0396 0xd8a0a7c499093e 0x126403a83c501a6) (w 0x55603a821702a3 0x3f40a181f70535 0x12640908425029e 0xd4406680b68243))) (q (q (w 0x8412483e1017e 0x21404f81470162 0xf1403a81d10a02 0x118424c825b04ce) (w 0xf82010c121089e 0x5440e8808502ae 0x91412c811d0042 0x113c21d84610476)) (q (w 0x126425582790242 0x1241d4402185ae 0x10ec255846105ea 0x12624c82d70042) (w 0x96405980b503a1 0x8ec1228049089e 0x962024c2d70876 0x2c611d8245014e)))) (q (q (q (w 0x744079809f028d 0xea408e81550306 0x12ac13c84610162 0x126416b80210876) (w 0x70c13c81548163 0x2c422782f50752 0x126416b843b0956 0x3d409540b188c2)) (q (w 0x10ec02480b1014a 0x1242010c02105ae 0x95c242802104aa 0x29616980208093) (w 0xfe055803f015d 0x7e202ac27900a9 0xdcc02a40ab838e 0x136404d405582b6))) (q (q (w 0x4e204dc333066e 0x9b419040b181da 0x6da059c0d30366 0x40408d40b584ae) (w 0xfc02a84670036 0x418b82f501ae 0x104c06080308003 0xd0400e81d90002)) (q (w 0xa2c116820f05da 0xbac27a84d9071a 0x97c13483390616 0x13441be837906f6) (w 0x10a400f82b9017a 0x10c421e82f504f2 0x10ec216843707d2 0x10ac219839301ae)))))) (q (q (q (q (q (w 0x5dc21d4001852e 0x605a828f0002 0x1da00dc27109a9 0x101421e83cf0122) (w 0x10ac21980b50726 0x5dc21840018002 0x18a000c43b0002 0x76405780ad011a)) (q (w 0x7f4043820f0682 0x7ea00ec25d021a 0x12ec048838d0032 0x7200cc27b0196) (w 0xbc08b401d8196 0xfe16c81a48063 0x156249839906c5 0x11ba031c2d50001))) (q (q (w 0xa3c288407780e6 0xd2c1208180810f 0x2d61338484811b 0x121205bc0050001) (w 0x11f205ec4910042 0xb9c1eb40bf855a 0x32e16984448183 0xb6017802d0329)) (q (w 0xef2076c0490751 0x2079c26504da 0x36c22241018262 0x113c12980ca81b7) (w 0x35c0a484508197 0x10fc06d8257072a 0xa3c224801f0572 0x342065c0cb088e)))) (q (q (q (w 0x1fc161851102e6 0x9941368445076e 0x7c22783ed0196 0x1fe080828f0892) (w 0x3ac0dd815b0649 0xc9c264833701c6 0xc041848133045e 0x35c05782b70606)) (q (w 0x6fa057c279008a 0x38a065c15b0352 0x26c26484d90446 0xbc40658333066e) (w 0x2bc034806105de 0x94c2488279012a 0x128c23982d7090a 0x12ac15c829701ae))) (q (q (w 0x14000828f003e 0x3c40854061884a 0x103402483a900c2 0x18a030c28f08ea) (w 0x5c1ce4063800a 0x1fc0318060802f 0x18400282f280c3 0x7b4004406180fe)) (q (w 0x18e169841a8013 0x1262034c2d308ad 0x1fc002800105aa 0x6c4192400580c2) (w 0xa0426e84fa80c3 0xef403e834680ff 0x2560c2800080fb 0x149204dc2c10025))))) (q (q (q (q (w 0x21c09e816905b2 0x104400f82c30136 0xa3c0d18487047e 0xd4281849b012a) (w 0x25c17b401f8346 0xf40328038806b 0x23201cc0ad00be 0x3d4297403d81ea)) (q (w 0x2fa032c28f0a3e 0x115a04ac3a104ae 0xe5c12b809b855e 0xe7c1d3801e815f) (w 0x95c0578095000a 0x32c060801e8197 0x2065c00505a6 0x33402a40d182f6))) (q (q (w 0x99400280af0382 0xf6404a80cb07d6 0x2be12a80558196 0x8dc29c81d70a1d) (w 0x1444161813d02d2 0xa3c28f80a90002 0x2540b880af05aa 0x2561d4805580aa)) (q (w 0x25203fc0cd00fd 0x30423d40af84aa 0x2bc12b8005003e 0x15405e4095812a) (w 0x15605780950476 0x109204ac1b3021d 0x4c03840af835a 0x25422c40138582)))) (q (q (q (w 0x2bc20b4071877e 0x11640d983be812b 0x3e40048502815f 0x83c11684d28013) (w 0x60c220804101fe 0x5740364041847a 0xcdc08382e30692 0x110418083090992)) (q (w 0x1b606b81c30306 0x1b416780890081 0xf7c020c0d70386 0x1b61e983cd07ae) (w 0x94c2448319003d 0x14c2044c0bf000a 0x98c07a80270336 0x9e1478087007a))) (q (q (w 0x1401ec361003d 0xf3205ec08900aa 0xb3c20b84250006 0x60c22080bd0602) (w 0x15400280970176 0x15404485190112 0x96403580268183 0x402a80a7048a)) (q (w 0x68401f40278182 0x5cc09e823302d2 0x147c02182c30026 0x94c1fe828f010e) (w 0x22400080050306 0x3ec1ab806c8027 0x80c00782190442 0x8dc15c80a9000a))))))))) (q (q (q (q (q (q (q (w 0x9c009825902d2 0x21c09e8055014e 0x22428f82c30002 0x68402d400f851e) (w 0x444127825103c2 0x5a411b8009001e 0xa3c0028183027a 0x9640548001010e)) (q (w 0x15405380270026 0x26044851f0586 0x38407381f10a05 0x9c0098009000e) (w 0x3e12980628013 0x222004c009003d 0x24009c00100ca 0x140c181ce8013))) (q (q (w 0xf418040098012 0x224004851d059e 0x9e0028055012e 0xd4056805f03b1) (w 0x11041a080bd0602 0x25c044851d0306 0x108420b800500aa 0x74a01ec0090766)) (q (w 0xd201fc27104c2 0xd7417d830b0072 0x26401f803d04d6 0x25c01384170766) (w 0x140c18441052e 0x22402a80090a3a 0x7c0388490804f 0x14013851f0572)))) (q (q (q (w 0x9e004808900aa 0x16411783c30081 0x13640ea828d0366 0xd7c1be837b0672) (w 0xd60e1851d01e6 0x121403381e90081 0x11401a83c50946 0x1540048005003e)) (q (w 0x94c044851f0572 0x5a411b4035804e 0xb0c0de82ff027a 0x79c28180f70582) (w 0xfc41dc845700ce 0x114147851f006a 0x22402a80090002 0x7a013c02704a6))) (q (q (w 0x147c15c8095021e 0xecc20b8055000a 0x4c01380890012 0x514009c2d50013) (w 0x4c24840278012 0x1182009c02704a6 0x25c24c801f053a 0xb5400280550026)) (q (w 0xb5427340058012 0x4e0ce82da8013 0x109200fc2d30849 0x74420a402780c6) (w 0x6e12f801a806b 0x55c0b180850069 0x1d40004035882e 0x109400f80088073))))) (q (q (q (q (w 0x107409184168013 0xe4400783cd00ba 0x9a004c4250012 0x5ac000400f84a6) (w 0x41328034803f 0x9c12b841a804f 0x69c1238426804f 0xc20a816702f6)) (q (w 0x9c1c8829904da 0x105c06684190002 0x3c20e83cd05aa 0x2001c4250012) (w 0x3bc00040098486 0x9e0be8000801f 0x201ac07b0001 0x1bc000403d82fe))) (q (q (w 0x1060398000807f 0x2021c1670001 0x6d4000405582d2 0x16e07a800080b3) (w 0x202fc2130001 0x1404000406382e6 0x19e1ac800080cb 0x200ac0150001)) (q (w 0x14d4000406b80f2 0x1be0e8800080db 0x2038c2390001 0xa400040738496) (w 0x1d628d80008053 0x203cc08d0001 0x1f4000407780ee 0x1ee002847e8003)))) (q (q (q (w 0xf602a80590079 0xd02030c1ab00c1 0xe4037407d8446 0xb4c12b847a810f) (w 0x10401340898922 0x6614280188083 0x107a046c2310655 0x1c603880038006)) (q (w 0x25607980b50789 0xa02dc05b0005 0xb4c0244099825a 0xfc00f80268153) (w 0x2b60948002807f 0xe2205ac0cf057d 0xe82012c0b5004a 0x2d627883db0192))) (q (q (w 0x27c035813507e5 0x2a423e406b8142 0x1bc01c81c4813f 0xf02050c06b07b6) (w 0x28406380cd010e 0x3641d0406b80d6 0x1ae03580b4810f 0x21e06a808706fd)) (q (w 0x4ec0f980e503bd 0x5400040a186a6 0x560ba80208003 0xa007c00f0005) (w 0x58400140a982ca 0x12e0258002816b 0xa023c0470005 0x41400140bd8206)))))) (q (q (q (q (q (w 0x31e08480028183 0xa064c1250005 0x46408a4003824e 0x7cc02d82948197) (w 0xd0a050c0a103ca 0x3361b381c904a6 0x33e1a982d500b5 0x95c1b380a50685)) (q (w 0xb2405040d584aa 0x141dd80d50736 0x17c06580ce8143 0xb6c009818f026e) (w 0x78c10d82d10a16 0x2841b8804301ca 0x140f281c90686 0x32a009c0cd03e6))) (q (q (w 0x28c0f7819102a6 0x214263405f82de 0x116c01a806f07b6 0x126c18d809f0936) (w 0x19201ac49905aa 0x4fc064406580b6 0x3c04c406f831e 0x324060802f027a)) (q (w 0xd601a8488801f 0x3c04c804b0025 0xe4039803d016a 0x4a01cc05b007e) (w 0x1e0088007001a 0xa006c0350741 0x14c05c400380b6 0xf22008c0c50186)))) (q (q (q (w 0x7201ac29f039a 0xcd419b830509b2 0x52c1888010807b 0xaf401a842f06fa) (w 0x13240d74011825e 0x8b413e828b06aa 0xb541298144806b 0x12e00b8444807f)) (q (w 0x2e002800b00bd 0x4fa029c00700c5 0x1c01c405f800e 0x3e003800e8073) (w 0x262003c00700dd 0x232018c0c90062 0x11b2031c0d909b6 0x1fa037c279049a))) (q (q (w 0x1352039c23102be 0xda03fc0d304da 0x2241cf4037807e 0x21606e83e0807f) (w 0x236134822f0415 0x84204cc2c90941 0x61416a803700ae 0x77419e8080806f)) (q (w 0x37c22a405783b6 0x3741e940818556 0xb5401b80ec813f 0x11fc159804a806f) (w 0x29401f404b800a 0xae134802a807f 0x2d406080470005 0x31c03b4003806e))))) (q (q (q (q (w 0x10c0388065000e 0x12aa023c03700b6 0x1264002849f0226 0x1244023844f08c2) (w 0x21402483a904a6 0x1424f82530922 0x11e02483a90932 0x7e01b801f0081)) (q (w 0x324056805f0059 0x44030402d818e 0x97c01581ab061a 0x71c055804f04d2) (w 0xb1c00740118502 0x19c013829300aa 0x9cc0ec827500ba 0xd3426c84350282))) (q (q (w 0x1440ea8333066e 0x11c24684930386 0x7c014801301ae 0x1e40d3803700b6) (w 0x1224223844100b6 0x9e01b83e704a6 0x3f4022820507b1 0x122c24480d7004e)) (q (w 0xf9c0028253088e 0x9c1298458804f 0xe0018052804f 0x1bc031838906fe) (w 0x7c00981c304f2 0x16c03c81a70052 0x3412b80050746 0xe541d58037048a)))) (q (q (q (w 0x21a015c257004e 0x4c12b80250006 0xdc014805b003e 0x16405a800e8007) (w 0x2ca007c03700a6 0xc40ac80a9070e 0x126c00783c701d2 0x4c03c8005008e)) (q (w 0xdc014805b003e 0x69c01382e5004b 0x16c03c80030056 0x3c1db4003806e) (w 0x940fb827900fe 0x4c001844b0892 0x16c00f80790052 0xdc0028027008e))) (q (q (w 0xe8c159800c8007 0xac40494025848a 0x9c0028257004a 0x62a012c1c30006) (w 0x9c12b83a3013a 0x262015c003000a 0xac0128003000a 0x95c1ca4025804e)) (q (w 0x2c410a402b804a 0x83c045806100a2 0x23425b82bd05da 0x9e408f80350036) (w 0xaa40fb804501ae 0x11410f83d08037 0x1144002844b03ee 0xac0128003004e))))))) (q (q (q (q (q (w 0xc12b83968007 0xdd401183b8804b 0x4c03c8279001e 0x16c00f802908c6) (w 0x9404b8003008e 0x1172007c037004e 0xc002800f0592 0xc22d8027004a)) (q (w 0xe2a001c003087e 0x9e401a807f0022 0xe941d183ab03ee 0x11c11d832d07d6) (w 0xc0358257000a 0xb4009400f806e 0x1d402d8071003e 0xf6200fc0370086))) (q (q (w 0x11a403580bb0022 0xf62011c0370626 0xd401180af009e 0xdc03584930916) (w 0x15c040801a8047 0x3741f182a904f2 0x94c00f800f0046 0x6e02380050006)) (q (w 0xf72012c383059d 0x6c25080250122 0x11c035800f0046 0xc00f8253000a) (w 0x27c22e400f806e 0x7c0078459072e 0xc12b800504a6 0x7dc10f83da801f)))) (q (q (q (w 0x116c0068495008a 0x14129849b0912 0xe0078003003e 0x9e401c807f0779) (w 0x115c243804b03ee 0x954044800300f6 0x143c07682d3006e 0x1212002c0ed0006)) (q (w 0xc0400e400d8006 0xf840478509099e 0x12ac0e184a30812 0x11042278461001a) (w 0x441eb400f800a 0x6e001848104da 0x6c00ec0ab07ad 0x1ec06b8487006a))) (q (q (w 0x1a200dc2d30006 0x3c220801b0006 0xb4c2484005800a 0xb4c0108490801f) (w 0x7e01b80d08037 0x14a010c0370085 0xdc0044023806e 0x9601b80b68013)) (q (w 0x2013c03700d9 0xdc02d4001806e 0xae01b806a8053 0x192018c03700e1) (w 0x1405f4037806e 0x2ac1f040058006 0x2f40118499012a 0x8400180070956))))) (q (q (q (q (w 0x1e00280310052 0x11f424380f30039 0xb400080bb0006 0x1401880370052) (w 0x600382d3000e 0x1e000800308ad 0x1c169800108c1 0x2ac13680108003)) (q (w 0x121c23e803507ae 0x119412283130056 0xc006802508fe 0xec03e4007800a) (w 0xcdc15d830509b2 0xa040a6836d066a 0x2aa006c1c7047a 0x9541d583a104ca))) (q (q (w 0xe2a008c0ed000e 0xada008c01104aa 0xcc017804d0456 0x4c041805d004e) (w 0x69c004801f0886 0x1cc0ac83e5070a 0x1264140800d007a 0xc2558473093e)) (q (w 0xc4c01580250042 0x1c002800b048a 0xb4c0008011014e 0xb4c1f04001800e) (w 0xfc000c0070002 0x1e0028003002e 0x9a418584f50031 0x11f41b1837d06f2)))) (q (q (w 0x11ec1438485099a 0x94001848108fe 0x1400380010056 0x16000801b038e) (w 0x126a004c003090d 0x42498007002a 0x11ea002c0050012 0x60008003001e)) (w 0x294001800507ad 0xc04d40018002 0x2 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2612834 : (runProg 5 (evenMask 217) (s2612834,get4 s2612834 0) p2612834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h44 h58 h59 h64 h79 h92 h100 h114 h120 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u124 (R u120 (R u114 Z2684 114) 120) 124)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u128 := (R u124 (R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123) 124)
  have u108 := (R u124 (R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123) 124)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612834 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1810,(R Z4000 u112 112),(R u1 Z3 1)⟩,⟨Z505,Z2392,Z4118,Z505⟩,⟨Z962,Z3432,Z962,Z962⟩,⟨(R (R Z1340 u92 92) u122 122),(R Z3897 u79 79),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z67 65),Z1905,Z4028,(R u65 Z67 65)⟩,⟨Z546,Z2639,(R Z4153 u127 127),Z546⟩,⟨(R Z1015 u28 28),Z3519,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u85 Z1490 85),(R Z3931 u112 112),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨(R u36 Z156 36),(R u108 Z2158 108),Z4051,(R u36 Z156 36)⟩,⟨Z747,(R u120 Z2838 120),Z747,Z747⟩,⟨(R u85 Z1107 85),Z3665,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1559,(R Z3952 u112 112),Z1559,Z1559⟩⟩,⟨⟨Z462,Z2333,(R (R Z4077 u96 96) u126 126),Z462⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u120 Z1215 120),Z3787,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z3979 u79 79) u126 126),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R u36 Z1842 36) u44 44),Z4008,(R u65 Z23 65)⟩,⟨Z515,(R (R Z2458 u44 44) u64 64),(R Z4124 u112 112),Z515⟩,⟨Z970,Z3437,Z970,Z970⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z3918,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R u1 Z89 1),(R u101 Z1996 101),Z4034,(R u1 Z89 1)⟩,⟨(R Z587 u44 44),(R u36 Z2657 36),(R Z4161 u127 127),(R Z587 u44 44)⟩,⟨(R (R Z1039 u92 92) u116 116),Z3572,(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,⟨Z1501,(R Z3938 u126 126),Z1501,Z1501⟩⟩,⟨⟨Z175,(R (R (R Z2193 u41 41) u44 44) u59 59),(R Z4056 u112 112),Z175⟩,⟨Z783,(R u120 (R Z2908 u116 116) 120),Z783,Z783⟩,⟨(R u21 Z1131 21),Z3716,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1566,(R Z3961 u79 79),Z1566,Z1566⟩⟩,⟨⟨Z473,Z2343,Z4083,Z473⟩,⟨Z883,Z3321,Z883,Z883⟩,⟨(R u121 Z1268 121),Z3825,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u36 Z1723 36),Z3984,(R u36 Z1723 36),(R u36 Z1723 36)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u101 Z1889 101),(R Z4016 u127 127),(R u65 Z31 65)⟩,⟨Z519,(R (R (R u114 Z2588 114) u116 116) u122 122),(R Z4131 u126 126),Z519⟩,⟨Z983,Z3467,Z983,Z983⟩,⟨(R (R Z1390 u92 92) u123 123),Z3922,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩⟩,⟨⟨(R u65 Z118 65),(R u36 Z2029 36),Z4040,(R u65 Z118 65)⟩,⟨(R u108 Z598 108),(R u101 (R u85 Z2745 85) 101),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z3613,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1515,Z3942,Z1515,Z1515⟩⟩,⟨⟨(R u1 Z411 1),(R u108 Z2205 108),(R Z4064 u127 127),(R u1 Z411 1)⟩,⟨Z790,(R (R (R u121 Z2945 121) u122 122) u123 123),Z790,Z790⟩,⟨(R u85 Z1157 85),Z3724,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R Z3965 u79 79),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩⟩,⟨⟨Z491,Z2383,Z4090,Z491⟩,⟨(R u114 Z922 114),Z3327,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨Z1288,Z3868,Z1288,Z1288⟩,⟨(R Z1760 u100 100),(R Z3988 u96 96),(R Z1760 u100 100),(R Z1760 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u101 Z1896 101),Z4020,(R u1 Z37 1)⟩,⟨Z525,Z2613,(R (R Z4139 u112 112) u126 126),Z525⟩,⟨Z989,Z3508,Z989,Z989⟩,⟨(R u85 Z1475 85),Z3926,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨(R u65 Z130 65),Z2112,Z4045,(R u65 Z130 65)⟩,⟨(R Z643 u5 5),Z2806,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u85 Z1068 85),Z3619,(R u85 Z1068 85),(R u85 Z1068 85)⟩,⟨(R (R Z1550 u96 96) u126 126),(R Z3946 u96 96),(R (R Z1550 u96 96) u126 126),(R (R Z1550 u96 96) u126 126)⟩⟩,⟨⟨(R u65 Z447 65),(R (R u108 (R Z2271 u100 100) 108) u112 112),(R Z4069 u96 96),(R u65 Z447 65)⟩,⟨Z797,(R u121 Z3150 121),Z797,Z797⟩,⟨Z1182,Z3762,Z1182,Z1182⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z3971 u79 79),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩⟩,⟨⟨Z499,Z2388,(R Z4102 u127 127),Z499⟩,⟨(R u114 Z929 114),Z3337,(R u114 Z929 114),(R u114 Z929 114)⟩,⟨(R (R Z1336 u92 92) u122 122),Z3883,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R u36 Z1774 36),Z3996,(R u36 Z1774 36),(R u36 Z1774 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1811,Z4003,(R (R u1 Z18 1) u5 5)⟩,⟨Z507,Z2394,Z4119,Z507⟩,⟨Z967,Z3433,Z967,Z967⟩,⟨Z1341,Z3898,Z1341,Z1341⟩⟩,⟨⟨(R u65 Z69 65),(R u37 Z1907 37),Z4029,(R u65 Z69 65)⟩,⟨Z554,(R (R Z2641 u116 116) u123 123),(R Z4158 u126 126),Z554⟩,⟨Z1016,Z3524,Z1016,Z1016⟩,⟨(R u85 Z1493 85),Z3933,(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨Z158,(R Z2168 u122 122),Z4052,Z158⟩,⟨Z748,(R u120 Z2839 120),Z748,Z748⟩,⟨(R u85 Z1111 85),Z3668,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1560,Z3955,Z1560,Z1560⟩⟩,⟨⟨Z463,Z2340,(R (R Z4078 u96 96) u127 127),Z463⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z3236 u59 59) u64 64),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u120 Z1221 120),Z3789,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z3980 u79 79) u127 127),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R u36 Z1843 36) u44 44),(R Z4013 u126 126),(R u65 Z25 65)⟩,⟨Z516,(R (R Z2460 u44 44) u64 64),Z4126,Z516⟩,⟨Z971,Z3439,Z971,Z971⟩,⟨(R (R Z1366 u28 28) u59 59),(R Z3919 u79 79),(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨(R u1 Z91 1),Z2011,(R Z4035 u96 96),(R u1 Z91 1)⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 (R u21 Z2716 21) 37),(R (R Z4167 u126 126) u127 127),(R (R Z588 u28 28) u44 44)⟩,⟨(R (R Z1040 u92 92) u116 116),Z3575,(R (R Z1040 u92 92) u116 116),(R (R Z1040 u92 92) u116 116)⟩,⟨Z1504,(R Z3939 u127 127),Z1504,Z1504⟩⟩,⟨⟨Z181,(R (R (R Z2194 u41 41) u44 44) u59 59),Z4058,Z181⟩,⟨Z784,(R u121 Z2941 121),Z784,Z784⟩,⟨(R u21 Z1132 21),Z3719,(R u21 Z1132 21),(R u21 Z1132 21)⟩,⟨Z1572,(R Z3962 u79 79),Z1572,Z1572⟩⟩,⟨⟨Z474,Z2344,Z4084,Z474⟩,⟨Z894,Z3322,Z894,Z894⟩,⟨(R u121 Z1271 121),Z3830,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u114 Z1755 114),Z3985,(R u114 Z1755 114),(R u114 Z1755 114)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u101 Z1891 101),Z4017,(R u65 Z32 65)⟩,⟨Z520,(R (R (R u114 Z2589 114) u116 116) u122 122),(R Z4132 u127 127),Z520⟩,⟨Z984,Z3500,Z984,Z984⟩,⟨(R (R Z1391 u92 92) u123 123),Z3923,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z2096 121),(R Z4041 u112 112),(R u65 Z126 65)⟩,⟨(R u108 Z600 108),(R u101 (R u85 Z2746 85) 101),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u85 Z1060 85),Z3614,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1516,Z3943,Z1516,Z1516⟩⟩,⟨⟨(R u1 Z417 1),(R u124 (R u108 Z2252 108) 124),(R Z4065 u96 96),(R u1 Z417 1)⟩,⟨Z793,(R u58 (R u57 Z2952 57) 58),Z793,Z793⟩,⟨(R u85 Z1166 85),Z3756,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R Z3966 u79 79) u96 96),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩⟩,⟨⟨Z495,Z2385,(R Z4099 u126 126),Z495⟩,⟨Z923,Z3328,Z923,Z923⟩,⟨(R (R Z1309 u25 25) u28 28),Z3875,(R (R Z1309 u25 25) u28 28),(R (R Z1309 u25 25) u28 28)⟩,⟨Z1765,Z3990,Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u101 Z1898 101),Z4023,(R u1 Z43 1)⟩,⟨Z530,(R (R Z2615 u49 49) u59 59),(R (R Z4140 u112 112) u127 127),Z530⟩,⟨(R Z1010 u28 28),Z3510,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨(R u85 Z1478 85),Z3927,(R u85 Z1478 85),(R u85 Z1478 85)⟩⟩,⟨⟨Z149,Z2117,(R Z4048 u126 126),Z149⟩,⟨Z671,Z2823,Z671,Z671⟩,⟨(R u85 Z1069 85),Z3620,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1553,Z3948,Z1553,Z1553⟩⟩,⟨⟨Z455,Z2329,(R (R Z4070 u96 96) u112 112),Z455⟩,⟨Z830,(R (R Z3155 u126 126) u127 127),Z830,Z830⟩,⟨Z1187,Z3763,Z1187,Z1187⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z3972 u79 79) u112 112),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z501,Z2389,Z4114,Z501⟩,⟨Z936,Z3339,Z936,Z936⟩,⟨(R (R Z1337 u92 92) u122 122),Z3885,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z1782,Z3997,Z1782,Z1782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1813 u100 100),Z4004,(R u65 Z21 65)⟩,⟨Z512,Z2395,(R Z4122 u126 126),Z512⟩,⟨Z968,Z3434,Z968,Z968⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z3916 u126 126),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z70 65),(R u101 Z1937 101),(R Z4032 u126 126),(R u65 Z70 65)⟩,⟨Z558,(R (R Z2642 u116 116) u123 123),(R Z4159 u126 126),Z558⟩,⟨(R (R Z1037 u92 92) u116 116),Z3525,(R (R Z1037 u92 92) u116 116),(R (R Z1037 u92 92) u116 116)⟩,⟨Z1496,Z3934,Z1496,Z1496⟩⟩,⟨⟨(R u36 Z161 36),Z2170,Z4054,(R u36 Z161 36)⟩,⟨Z749,(R u128 (R u120 Z2887 120) 128),Z749,Z749⟩,⟨Z1129,Z3670,Z1129,Z1129⟩,⟨Z1562,(R Z3959 u126 126),Z1562,Z1562⟩⟩,⟨⟨Z470,Z2341,Z4081,Z470⟩,⟨(R u85 (R u65 Z873 65) 85),Z3319,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u120 Z1227 120),Z3820,(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3981,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R u36 Z1844 36) u44 44),(R Z4014 u126 126),(R u65 Z26 65)⟩,⟨Z517,(R (R Z2461 u44 44) u64 64),Z4127,Z517⟩,⟨Z980,Z3449,Z980,Z980⟩,⟨Z1378,Z3920,Z1378,Z1378⟩⟩,⟨⟨(R u65 Z116 65),(R u36 Z2016 36),Z4036,(R u65 Z116 65)⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 (R u85 Z2736 85) 101),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R (R Z1041 u92 92) u116 116),Z3578,(R (R Z1041 u92 92) u116 116),(R (R Z1041 u92 92) u116 116)⟩,⟨Z1511,(R Z3940 u79 79),Z1511,Z1511⟩⟩,⟨⟨Z402,(R (R Z2195 u44 44) u59 59),Z4060,Z402⟩,⟨Z787,(R u121 Z2943 121),Z787,Z787⟩,⟨(R u21 Z1140 21),Z3721,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1573,(R Z3963 u79 79),Z1573,Z1573⟩⟩,⟨⟨Z484,Z2345,(R Z4085 u112 112),Z484⟩,⟨Z895,Z3323,Z895,Z895⟩,⟨(R u121 Z1274 121),Z3854,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u114 Z1757 114),Z3986,(R u114 Z1757 114),(R u114 Z1757 114)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u101 Z1892 101),Z4018,(R (R u65 Z34 65) u69 69)⟩,⟨Z521,(R (R (R u114 Z2591 114) u116 116) u122 122),(R Z4134 u112 112),Z521⟩,⟨Z985,Z3505,Z985,Z985⟩,⟨(R (R Z1392 u92 92) u123 123),Z3924,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z2100 121),Z4043,(R u65 Z128 65)⟩,⟨(R u108 Z606 108),(R u120 (R u114 Z2791 114) 120),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u85 Z1061 85),Z3616,(R u85 Z1061 85),(R u85 Z1061 85)⟩,⟨Z1532,Z3944,Z1532,Z1532⟩⟩,⟨⟨(R u65 Z434 65),(R u124 (R u108 Z2259 108) 124),(R Z4066 u96 96),(R u65 Z434 65)⟩,⟨Z794,(R u58 (R u57 Z2953 57) 58),Z794,Z794⟩,⟨(R u85 Z1168 85),Z3758,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z3968 u79 79),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩⟩,⟨⟨Z497,Z2386,(R Z4100 u126 126),Z497⟩,⟨(R u114 Z924 114),Z3333,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨Z1319,Z3880,Z1319,Z1319⟩,⟨(R u36 Z1770 36),Z3992,(R u36 Z1770 36),(R u36 Z1770 36)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u101 Z1901 101),Z4024,(R u65 Z63 65)⟩,⟨Z531,(R (R Z2618 u49 49) u59 59),Z4149,Z531⟩,⟨(R Z1013 u28 28),Z3512,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R u85 Z1482 85),Z3929,(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩,⟨⟨(R u36 Z150 36),(R (R Z2139 u41 41) u44 44),(R Z4049 u127 127),(R u36 Z150 36)⟩,⟨Z708,Z2824,Z708,Z708⟩,⟨(R u85 (R Z1075 u69 69) 85),Z3652,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1554,Z3950,Z1554,Z1554⟩⟩,⟨⟨Z459,Z2330,(R Z4072 u96 96),Z459⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1193,Z3764,Z1193,Z1193⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z3974 u79 79),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z502,Z2390,(R Z4115 u112 112),Z502⟩,⟨Z945,Z3341,Z945,Z945⟩,⟨(R (R Z1338 u92 92) u122 122),Z3886,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z1785,Z3998,Z1785,Z1785⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u36 Z1824 36),Z4006,(R u65 Z22 65)⟩,⟨Z513,Z2401,(R Z4123 u127 127),Z513⟩,⟨Z969,Z3436,Z969,Z969⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z3917 u127 127),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z71 65),(R u37 Z1961 37),(R Z4033 u127 127),(R u65 Z71 65)⟩,⟨Z565,(R (R Z2644 u116 116) u123 123),(R Z4160 u127 127),Z565⟩,⟨(R Z1038 u116 116),Z3564,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1500,Z3935,Z1500,Z1500⟩⟩,⟨⟨Z173,(R (R (R Z2191 u41 41) u44 44) u59 59),Z4055,Z173⟩,⟨Z780,(R u128 (R u120 Z2900 120) 128),Z780,Z780⟩,⟨(R u21 Z1130 21),Z3708,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1563,(R Z3960 u127 127),Z1563,Z1563⟩⟩,⟨⟨Z472,Z2342,Z4082,Z472⟩,⟨(R u85 (R u65 Z875 65) 85),Z3320,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u121 Z1265 121),Z3823,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1712,Z3983,Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u37 (R Z1888 u5 5) 37),(R Z4015 u127 127),(R u65 Z27 65)⟩,⟨Z518,(R u121 (R u114 Z2516 114) 121),Z4128,Z518⟩,⟨Z982,Z3465,Z982,Z982⟩,⟨(R (R Z1389 u92 92) u123 123),Z3921,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩⟩,⟨⟨(R u65 Z117 65),(R u36 Z2022 36),Z4039,(R u65 Z117 65)⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 (R u85 Z2742 85) 101),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u21 Z1044 21),Z3579,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1513,Z3941,Z1513,Z1513⟩⟩,⟨⟨Z404,(R u108 Z2198 108),(R Z4063 u126 126),Z404⟩,⟨Z789,(R u121 Z2944 121),Z789,Z789⟩,⟨(R u21 Z1144 21),Z3722,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R Z3964 u79 79),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩⟩,⟨⟨Z488,(R (R Z2379 u112 112) u126 126),(R Z4086 u112 112),Z488⟩,⟨Z920,Z3325,Z920,Z920⟩,⟨(R u121 Z1277 121),Z3861,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u114 Z1758 114),(R Z3987 u96 96),(R u114 Z1758 114),(R u114 Z1758 114)⟩⟩⟩,⟨⟨⟨Z35,(R u101 Z1895 101),(R Z4019 u96 96),Z35⟩,⟨Z522,Z2594,(R Z4136 u112 112),Z522⟩,⟨Z988,Z3506,Z988,Z988⟩,⟨(R Z1393 u123 123),(R Z3925 u96 96),(R Z1393 u123 123),(R Z1393 u123 123)⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z2102 121),Z4044,(R u65 Z129 65)⟩,⟨Z618,(R u120 (R u114 Z2792 114) 120),Z618,Z618⟩,⟨(R u85 Z1066 85),Z3618,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1543,Z3945,Z1543,Z1543⟩⟩,⟨⟨(R u65 Z441 65),(R u124 (R u108 Z2265 108) 124),(R Z4068 u96 96),(R u65 Z441 65)⟩,⟨Z796,(R u58 (R u57 Z2956 57) 58),Z796,Z796⟩,⟨(R u85 Z1170 85),Z3760,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z3970 u79 79),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩⟩,⟨⟨Z498,Z2387,(R Z4101 u127 127),Z498⟩,⟨(R u114 Z927 114),Z3335,(R u114 Z927 114),(R u114 Z927 114)⟩,⟨Z1331,Z3881,Z1331,Z1331⟩,⟨(R u36 Z1773 36),Z3995,(R u36 Z1773 36),(R u36 Z1773 36)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 (R Z1904 u69 69) 101),(R Z4025 u112 112),(R u65 Z65 65)⟩,⟨Z541,Z2636,(R Z4152 u126 126),Z541⟩,⟨(R Z1014 u28 28),Z3515,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u85 Z1488 85),Z3930,(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩,⟨⟨Z155,(R u108 Z2145 108),(R Z4050 u96 96),Z155⟩,⟨Z719,(R Z2829 u56 56),Z719,Z719⟩,⟨(R u85 Z1104 85),Z3654,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1557,Z3951,Z1557,Z1557⟩⟩,⟨⟨Z460,Z2332,(R Z4074 u96 96),Z460⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1199,Z3784,Z1199,Z1199⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z3975 u79 79),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z504,Z2391,Z4117,Z504⟩,⟨Z959,Z3417,Z959,Z959⟩,⟨(R Z1339 u122 122),Z3895,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z1808,(R Z3999 u112 112),Z1808,Z1808⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2612834 ok2612834)
