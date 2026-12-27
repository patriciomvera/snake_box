import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2601304 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116559507521576) (lf 57349) (lf 57349)) (lf 11879653543) (lf 7449862223) (lf 16846119099)) (node (node (lf 13490266249) (lf 16644595832) (lf 13490266249) (lf 13490266249)) (lf 106114751766673) (lf 122060220809414) (lf 3522833)) (node (lf 47832446984211) (lf 103916399665309) (lf 15906414757) (lf 3539287)) (node (lf 53330676293663) (lf 1630279) (lf 16175177901) (lf 100066027552796))) (node (node (node (lf 2483101701) (lf 117659824472116) (lf 2483101701) (lf 2483101701)) (lf 3288703013) (lf 53331750395977) (lf 1153061709118554334)) (node (node (lf 96216999387271) (lf 123159530176596) (lf 96216999387271) (lf 96216999387271)) (lf 103915996881045) (lf 53332555767837) (lf 3457321)) (node (lf 100615985488007) (lf 35738356244535) (lf 131407143297191) (lf 3178861)) (node (lf 123705863938193) (lf 127008023044231) (lf 140203907735759) (lf 98966650126366))) (node (node (node (lf 2617434119) (lf 126456051843126) (lf 2617434119) (lf 2617434119)) (lf 3288719399) (lf 114912724066449) (lf 141304224751809)) (node (node (lf 7674638256168252850316) (lf 126458870415456) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 2039991) (lf 140202833862871) (lf 3473719)) (node (lf 981886983818403986) (lf 35738356260897) (lf 66527500509225) (lf 3375481)) (node (lf 95119098552453) (lf 936859236700815496) (lf 141303419363565) (lf 12080021539))) (node (node (node (lf 40134925950981) (lf 138551351017536) (lf 40134925950981) (lf 40134925950981)) (lf 8781505959783715618958) (lf 8043744303020015894674) (lf 3318163)) (node (node (lf 10182836931262867980292) (lf 16912449643) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 16845856923) (lf 53332689952801) (lf 3342663)) (node (lf 86441664369572614550798358) (lf 1728707) (lf 15638012073) (lf 98965710602256)) (node (lf 127005338443943) (lf 6241787981) (lf 137454121795762) (lf 15436374118)))) (node (node (node (node (lf 1106053) (lf 11275165736) (lf 1106053) (lf 1106053)) (lf 385059) (lf 14027448463) (lf 141304224653501)) (node (node (lf 112709673787525) (lf 2080963) (lf 112709673787525) (lf 112709673787525)) (lf 132503030800529) (lf 999917328870719638) (lf 3391773)) (node (lf 10256777031044682629126) (lf 139101174472885) (lf 129757540286628) (lf 3375457)) (node (lf 53330676293649) (lf 56630687948871) (lf 16980484269) (lf 116558702215196))) (node (node (node (lf 4630814725) (lf 15772057652) (lf 4630814725) (lf 4630814725)) (lf 7315365933) (lf 62128917192777) (lf 1148555359906676926)) (node (node (lf 96217938911367) (lf 131955623329876) (lf 96217938911367) (lf 96217938911367)) (lf 170428463505446) (lf 68725718556701) (lf 3195179)) (node (lf 1319061) (lf 11732412989545260630046) (lf 1071984270166769830) (lf 3244399)) (node (lf 303139) (lf 8486466154191170060422) (lf 140203773452463) (lf 13087522846))) (node (node (node (lf 11208302727) (lf 138550679928886) (lf 11208302727) (lf 11208302727)) (lf 7449600047) (lf 132506252353737) (lf 141303956250849)) (node (node (lf 1543675923) (lf 138553498501216) (lf 1543675923) (lf 1543675923)) (lf 16711590057) (lf 140202833862815) (lf 3326271)) (node (lf 33537319477269) (lf 1441187619047702576) (lf 15638257833) (lf 3506553)) (node (lf 12148121765) (lf 647245) (lf 141303419314385) (lf 12885426211))) (node (node (node (lf 9731907719) (lf 14227767363) (lf 9731907719) (lf 9731907719)) (lf 62126769446959) (lf 14295908548) (lf 3514795)) (node (node (lf 99516339626131) (lf 136355548954736) (lf 99516339626131) (lf 99516339626131)) (lf 35738222026781) (lf 12986944728738600452128) (lf 3490121)) (node (lf 122606218076311) (lf 46734143692805) (lf 893035) (lf 109960827043856)) (node (lf 127005875298439) (lf 7315628109) (lf 1024085) (lf 16643981347)))) (node (node (node (node (lf 1204359) (lf 138549740404776) (lf 1204359) (lf 1204359)) (lf 1532077) (lf 16040845519) (lf 139105000063164)) (node (node (lf 112711552966797) (lf 126457259802696) (lf 112711552966797) (lf 112711552966797)) (lf 12148170899) (lf 14967070875) (lf 3326241)) (node (lf 10671546503) (lf 139100905971885) (lf 1612349146718330950) (lf 3490145)) (node (lf 123705863954589) (lf 127007486189767) (lf 1957999) (lf 15771861020))) (node (node (node (lf 11074117765) (lf 17047126068) (lf 11074117765) (lf 11074117765)) (lf 12684992677) (lf 123709085573321) (lf 141304359002305)) (node (node (lf 927837191354310790) (lf 123159664394326) (lf 927837191354310790) (lf 927837191354310790)) (lf 1396149973036613654) (lf 53332690001999) (lf 3326251)) (node (lf 10404369013426501148690) (lf 140200551866551) (lf 62129454243913) (lf 3375473)) (node (lf 1466531) (lf 12101532530700077023300) (lf 9372026984762365821102) (lf 123155906297886))) (node (node (node (lf 13355835527) (lf 109964048269376) (lf 13355835527) (lf 13355835527)) (lf 11879702671) (lf 8855378520966094717072) (lf 9482770504547611443392)) (node (node (lf 12013756563) (lf 131956831289446) (lf 12013756563) (lf 12013756563)) (lf 2040001) (lf 140202699579599) (lf 3440961)) (node (lf 85837127663781805736230924) (lf 12953559201) (lf 136904835915977) (lf 3375485)) (node (lf 30239724216359) (lf 1695949) (lf 8892402629997261095088) (lf 13422362659))) (node (node (node (lf 13490004103) (lf 15033172035) (lf 13490004103) (lf 13490004103)) (lf 62126769446953) (lf 14295793812) (lf 3211529)) (node (node (lf 12147990677) (lf 17047683192) (lf 12147990677) (lf 12147990677)) (lf 68723839311925) (lf 140752589668560) (lf 3244363)) (node (lf 8191210140627843104918) (lf 13758963909) (lf 1925347) (lf 131951059927056)) (node (lf 1384489) (lf 15906480325) (lf 25233924200) (lf 2080803)))) (node (node (node (node (lf 1597587) (lf 12080144436) (lf 1597587) (lf 1597587)) (lf 1925295) (lf 1712209) (lf 141304358985919)) (node (node (lf 1171471) (lf 136352864600136) (lf 1171471) (lf 1171471)) (lf 1482805) (lf 68725987057755) (lf 3309863)) (node (lf 14429642887) (lf 9298023808194401697964) (lf 1612349146650951718) (lf 3408231)) (node (lf 123705863954577) (lf 127007083520135) (lf 13503516619794991923246) (lf 17046929436))) (node (node (node (lf 13221798021) (lf 109963377180726) (lf 13221798021) (lf 13221798021)) (lf 15906349229) (lf 123709085573265) (lf 141304358904033)) (node (node (lf 79724190736521) (lf 131955757547606) (lf 79724190736521) (lf 79724190736521)) (lf 855784546461073558) (lf 123710025195735) (lf 3473717)) (node (lf 120407194820755) (lf 140200551768223) (lf 57731273269289) (lf 3482023)) (node (lf 29139809902597) (lf 12101532530700077023240) (lf 13577312605488510992432) (lf 138549069316126))) (node (node (node (lf 7305658333200028598407) (lf 126456722931776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040452263) (lf 14698586323) (lf 3195139)) (node (node (lf 29139004465171) (lf 16107044971) (lf 29139004465171) (lf 29139004465171)) (lf 12819341499) (lf 9371954918371161194702) (lf 3547567)) (node (lf 846764701413228692) (lf 565315) (lf 16175145161) (lf 85771570872336)) (node (lf 56628540137479) (lf 1794255) (lf 2056403) (lf 14362001443))) (node (node (node (lf 11342520453) (lf 1925187) (lf 11342520453) (lf 11342520453)) (lf 106114751783057) (lf 188022797295638) (lf 3293455)) (node (lf 117108525670533) (lf 33538661785629) (lf 140752589553824) (lf 3391829)) (node (lf 1318945) (lf 14295867589) (lf 68727060930605) (lf 86871887822876)) (node (lf 10920940892388331929608) (lf 1695823) (lf 16980599003) (lf 105564391079976))))) (node (node (node (node (node (lf 286725) (lf 117659019165736) (lf 286725) (lf 286725)) (lf 128104984289445) (lf 14027448519) (lf 2072701)) (node (node (lf 9887797121271134789636) (lf 16912449603) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 132504104607917) (lf 122060220809366) (lf 3178773)) (node (lf 47830836371463) (lf 139100906021045) (lf 129757943185604) (lf 3277149)) (node (lf 35736342732817) (lf 47834058006599) (lf 139104396091597) (lf 105563585773596))) (node (node (node (lf 4630585349) (lf 123157382692916) (lf 4630585349) (lf 4630585349)) (lf 7315267629) (lf 62127843418185) (lf 1153061709118554302)) (node (node (lf 113809185431687) (lf 126458065109076) (lf 113809185431687) (lf 113809185431687)) (lf 846776247694688404) (lf 68725987057741) (lf 3506473)) (node (lf 118208171532423) (lf 35738356244511) (lf 1071984270166999238) (lf 3195245)) (node (lf 12953329809) (lf 8486466157489772093634) (lf 140203907735727) (lf 100066161770526))) (node (node (node (lf 4764917767) (lf 15772074038) (lf 4764917767) (lf 4764917767)) (lf 4228243495) (lf 132506252353741) (lf 141304224686305)) (node (node (lf 7674638256168252850312) (lf 15772418144) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12953493673) (lf 123710025162911) (lf 3506487)) (node (lf 981886983952621714) (lf 35738356162593) (lf 16175145191) (lf 3424633)) (node (lf 11611218085) (lf 1044945627757707400) (lf 141303419363537) (lf 12080930868))) (node (node (node (lf 40134926016521) (lf 17047224384) (lf 40134926016521) (lf 40134926016521)) (lf 1450033) (lf 1744981) (lf 3326211)) (node (node (lf 10182981046450943836164) (lf 16913358972) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 9224227824150620029082) (lf 1585320401457348688) (lf 3375433)) (node (lf 88521357615255) (lf 1859779) (lf 136905372803273) (lf 105562780467216)) (node (lf 127005875314855) (lf 7315529805) (lf 1024121) (lf 1925283)))) (node (node (node (node (lf 1204357) (lf 15771959336) (lf 1204357) (lf 1204357)) (lf 10994736881380318609442) (lf 14966972615) (lf 140754468946156)) (node (node (lf 95118293082253) (lf 116561655005256) (lf 95118293082253) (lf 95118293082253)) (lf 7084346957107568115856) (lf 1794139) (lf 3522845)) (node (lf 10671546515) (lf 139101174472877) (lf 129757942939812) (lf 3408225)) (node (lf 10625612834976808796176) (lf 56630687883271) (lf 15906480301) (lf 117658213859356))) (node (node (node (lf 9463472261) (lf 131953475846196) (lf 9463472261) (lf 9463472261)) (lf 11879686309) (lf 53331750363153) (lf 141304359002361)) (node (node (lf 113810124955783) (lf 136353669906516) (lf 113810124955783) (lf 113810124955783)) (lf 170428463505430) (lf 105181121517887267174711324) (lf 3244331)) (node (lf 1319049) (lf 140200686117051) (lf 1071983720075411622) (lf 3285391)) (node (lf 319523) (lf 8486466157489704943750) (lf 131407143362735) (lf 109961766567966))) (node (node (node (lf 13355786375) (lf 17047142454) (lf 13355786375) (lf 13355786375)) (lf 91277957943850287122137102) (lf 123709085524113) (lf 141303956119745)) (node (node (lf 10134659219) (lf 17047486560) (lf 10134659219) (lf 10134659219)) (lf 2039989) (lf 140202699612375) (lf 3350935)) (node (lf 51129237020685) (lf 1441187619047702560) (lf 136905372803303) (lf 3539321)) (node (lf 12148056197) (lf 630851) (lf 141303419314353) (lf 12886237248))) (node (node (node (lf 92918464454791) (lf 14228676692) (lf 92918464454791) (lf 92918464454791)) (lf 35737416605737) (lf 14295908500) (lf 3547567)) (node (node (lf 117108525670547) (lf 138554572243056) (lf 117108525670547) (lf 117108525670547)) (lf 68723839311931) (lf 1585320401457250336) (lf 3539273)) (node (lf 122606218043535) (lf 11953832472922519257092) (lf 909419) (lf 116557896908816)) (node (lf 6715398561535624495238) (lf 14027432133) (lf 1024053) (lf 16644333688)))) (node (node (node (node (lf 1335431) (lf 17047027752) (lf 1335431) (lf 1335431)) (lf 1925293) (lf 14966972559) (lf 140754468831420)) (node (node (lf 774704907479523460) (lf 13422649416) (lf 774704907479523460) (lf 774704907479523460)) (lf 12550856883) (lf 14698569883) (lf 3178789)) (node (lf 12282224791) (lf 139100905971869) (lf 1612349146718330918) (lf 3514795)) (node (lf 10805829777) (lf 113812943986823) (lf 62129856897103) (lf 131951865233436))) (node (node (node (lf 13221601413) (lf 105565330604086) (lf 13221601413) (lf 13221601413)) (lf 11611185293) (lf 132505178595529) (lf 141304358969585)) (node (node (lf 82209907429028706310520840) (lf 126458199326806) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 12282388631) (lf 53332690001951) (lf 3522863)) (node (lf 87421711769747) (lf 140200551866527) (lf 62129454243881) (lf 3408241)) (node (lf 1859747) (lf 12101424440460528091144) (lf 9372022478413690945710) (lf 126454441230366))) (node (node (node (lf 11208417415) (lf 116561118134336) (lf 11208417415) (lf 11208417415)) (lf 16040468655) (lf 8855446076609906933904) (lf 9482761497348356702400)) (node (node (lf 14161240211) (lf 136354877866086) (lf 14161240211) (lf 14161240211)) (lf 2039977) (lf 122609976598687) (lf 3473729)) (node (lf 103914654638235) (lf 17248559281) (lf 136904835915945) (lf 3391869)) (node (lf 30239321546759) (lf 1679555) (lf 9445818464107209818288) (lf 13423108168))) (node (node (node (lf 9731907717) (lf 15033983072) (lf 9731907717) (lf 9731907717)) (lf 62125695639569) (lf 1761367) (lf 3326217)) (node (node (lf 14295474325) (lf 17047715964) (lf 14295474325) (lf 14295474325)) (lf 35738221912093) (lf 123709957996704) (lf 3260747)) (node (lf 8191210140627843104910) (lf 14295834821) (lf 2056427) (lf 136349106503696)) (node (lf 26940786663433) (lf 13758931085) (lf 17249018089) (lf 2080931)))) (node (node (node (node (lf 873787397950718084) (lf 13087703092) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532067) (lf 53331750412361) (lf 141304358887647)) (node (node (lf 9961593097067841052678) (lf 138551887888456) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 4094074917) (lf 53332555816989) (lf 3375401)) (node (lf 14429905047) (lf 9298023808194401697948) (lf 131407277777095) (lf 3457383)) (node (lf 123708011454623) (lf 127008023109831) (lf 140203907735783) (lf 10603487262))) (node (node (node (lf 7231862348606289805445) (lf 116560447045686) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906218125) (lf 132505178595473) (lf 141304358904001)) (node (node (lf 6493974569610265067656) (lf 136353804124246) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1499317) (lf 140202833862875) (lf 3522869)) (node (lf 120409073901723) (lf 7084410014100092207262) (lf 66528037642313) (lf 3506545)) (node (lf 29140078338053) (lf 12101532530700077006856) (lf 13577312605488510795824) (lf 17046945822))) (node (node (node (lf 1122313) (lf 15772155968) (lf 1122313) (lf 1122313)) (lf 12819226767) (lf 14295916691) (lf 3227907)) (node (node (lf 46731190509587) (lf 16108052592) (lf 46731190509587) (lf 46731190509587)) (lf 12685107355) (lf 9371950412022486253726) (lf 3178821)) (node (lf 846764701413228684) (lf 581699) (lf 16175145129) (lf 86871082516496)) (node (lf 88859811084653856798556166) (lf 1794243) (lf 2056371) (lf 14362632278))) (node (node (node (lf 13490004101) (lf 16107044931) (lf 13490004101) (lf 13490004101)) (lf 132504104607919) (lf 188022327394326) (lf 3440913)) (node (lf 117110136348821) (lf 95509714816837451367415836) (lf 1892579) (lf 3359063)) (node (lf 35736342749213) (lf 117111747289221) (lf 13429788191944845393964) (lf 10940022812)) (node (lf 10920940892388331913224) (lf 5436465223) (lf 16980598971) (lf 11274838056))))) (node (node (node (node (node (lf 286727) (lf 123156577386536) (lf 286727) (lf 286727)) (lf 385069) (lf 14966989007) (lf 68726792364093)) (node (node (lf 86321394720901) (lf 16913031292) (lf 86321394720901) (lf 86321394720901)) (lf 132503030833297) (lf 118211594469526) (lf 3293463)) (node (lf 47832447049751) (lf 139100906021021) (lf 129757943185572) (lf 3293535)) (node (lf 53328528777233) (lf 56630687899719) (lf 139104396091565) (lf 13087506460))) (node (node (node (lf 2483134469) (lf 126455917625396) (lf 2483134469) (lf 2483134469)) (lf 4094009381) (lf 62128917192781) (lf 1153061709118423230)) (node (node (lf 96217938927759) (lf 14227955796) (lf 96217938927759) (lf 96217938927759)) (lf 1499191) (lf 53332555702301) (lf 3522857)) (node (lf 1319063) (lf 35738356211759) (lf 1071984270166999206) (lf 3309933)) (node (lf 15100813457) (lf 7896134315035445444742) (lf 132507191861423) (lf 105563719991326))) (node (node (node (lf 9597689991) (lf 131953610063926) (lf 9597689991) (lf 9597689991)) (lf 7449468967) (lf 123709085556881) (lf 141304224686273)) (node (node (lf 7674638256168252833928) (lf 131956428636256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1581237) (lf 140202833862863) (lf 3522871)) (node (lf 1286173) (lf 35738221944865) (lf 16712016103) (lf 3449251)) (node (lf 12148088997) (lf 1044949476249747592) (lf 141303419363505) (lf 12214255651))) (node (node (node (lf 9740061023700435124228) (lf 13422362691) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 35737416622121) (lf 1531274456545656852) (lf 3350935)) (node (node (lf 10537312403) (lf 2080875) (lf 10537312403) (lf 10537312403)) (lf 1548349) (lf 12986944728738600452128) (lf 3424585)) (node (lf 122606352326807) (lf 1613893) (lf 136904835670185) (lf 9664225296)) (node (lf 127005875364007) (lf 6241755205) (lf 991317) (lf 16107044899)))) (node (node (node (node (lf 1335429) (lf 131952670539816) (lf 1335429) (lf 1335429)) (lf 1433773) (lf 16040714439) (lf 1153060609606910140)) (node (node (lf 112710479126669) (lf 117661166649416) (lf 112710479126669) (lf 112710479126669)) (lf 8855301943827497320616) (lf 6376104027) (lf 3522847)) (node (lf 12282159251) (lf 139101174472861) (lf 1892455) (lf 3440993)) (node (lf 10805829789) (lf 98531217785703672605851654) (lf 139104127393965) (lf 123155772080156))) (node (node (node (lf 13221568645) (lf 136351522422836) (lf 13221568645) (lf 13221568645)) (lf 12685025453) (lf 62127843385361) (lf 141304359002353)) (node (node (lf 113811198828687) (lf 138552693194836) (lf 113811198828687) (lf 113811198828687)) (lf 170427993604118) (lf 1826911) (lf 3260715)) (node (lf 87970997764232) (lf 140200686117039) (lf 1908841) (lf 3309935)) (node (lf 1351843) (lf 1646665) (lf 140203773255855) (lf 116558836432926))) (node (node (node (lf 10134610055) (lf 12885450816) (lf 10134610055) (lf 10134610055)) (lf 11879702695) (lf 132506252353681) (lf 9482770506747171700928)) (node (node (lf 10403094675) (lf 15435915366) (lf 10403094675) (lf 10403094675)) (lf 1581225) (lf 122610245099679) (lf 3375425)) (node (lf 51131384569869) (lf 1441187619047604256) (lf 132506789404873) (lf 3187075)) (node (lf 6641602578041397330052) (lf 745551) (lf 141303419117745) (lf 1335363))) (node (node (node (lf 110510650499207) (lf 14362001475) (lf 110510650499207) (lf 110510650499207)) (lf 62126769446957) (lf 117112082825364) (lf 3383707)) (node (node (lf 117110136283283) (lf 17047617648) (lf 117110136283283) (lf 117110136283283)) (lf 35738221977645) (lf 1585320401323032608) (lf 3162443)) (node (lf 7010483411371519295630) (lf 11953868503918561476612) (lf 1941739) (lf 123154966773776)) (node (lf 8486322024707362447522) (lf 15906513101) (lf 696373) (lf 16912449571)))) (node (node (node (node (lf 1597575) (lf 100067638165556) (lf 1597575) (lf 1597575)) (lf 1433763) (lf 16040714383) (lf 141304358985967)) (node (node (lf 918828891648401540) (lf 15772221512) (lf 918828891648401540) (lf 918828891648401540)) (lf 12282388627) (lf 16846119067) (lf 3227941)) (node (lf 14429708439) (lf 139100905906333) (lf 1612345848116068390) (lf 3539297)) (node (lf 12953329823) (lf 127008023060679) (lf 62129856897071) (lf 136349911810076))) (node (node (node (lf 11074183301) (lf 12214362166) (lf 11074183301) (lf 11074183301)) (lf 15906218149) (lf 114912858284177) (lf 141304358969569)) (node (node (lf 82209907429036952849072136) (lf 14362173526) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12282290327) (lf 52232641437727) (lf 3375413)) (node (lf 102815008792731) (lf 140200551833775) (lf 66527500755017) (lf 3441009)) (node (lf 1351717) (lf 99135754491495030974873608) (lf 1974385) (lf 131951999451166))) (node (node (node (lf 13355901063) (lf 117660629778496) (lf 13355901063) (lf 13355901063)) (lf 12819226791) (lf 8855446076609772716176) (lf 3162371)) (node (node (lf 7748434236364146507923) (lf 138553901154406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1116998272919437480) (lf 140202699579551) (lf 3506497)) (node (lf 6936696433977169445004) (lf 17248559265) (lf 128108608430249) (lf 3416479)) (node (lf 56628540153895) (lf 1794253) (lf 9445818463007429755056) (lf 14227767331))) (node (node (node (lf 92918464454789) (lf 15435874371) (lf 92918464454789) (lf 92918464454789)) (lf 62126769446929) (lf 52232641372183) (lf 3178765)) (node (lf 14295408773) (lf 68723839311917) (lf 140752589668512) (lf 3293515)) (node (lf 8191210140627843072142) (lf 117111478853765) (lf 1941613) (lf 138548129792016)) (node (lf 10920940892388331929636) (lf 15906480269) (lf 17181909224) (lf 98967321215016)))) (node (node (node (node (lf 1089541) (lf 109963242962996) (lf 1089541) (lf 1089541)) (lf 1053944579064430754) (lf 62128917192783) (lf 141304358887615)) (node (node (lf 9961593105864873598982) (lf 17047289928) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1387141674136010772) (lf 53332555767885) (lf 3408169)) (node (lf 100615985488019) (lf 9298023808193998979228) (lf 128108608413863) (lf 3506535)) (node (lf 10805813393) (lf 118211393151111) (lf 132507192058063) (lf 10940039198))) (node (node (node (lf 4764803079) (lf 117659958689846) (lf 4764803079) (lf 4764803079)) (lf 8707709976289488437388) (lf 123709085556937) (lf 141304224751857)) (node (node (lf 7674566190327676371080) (lf 138552827412566) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1581239) (lf 123710025195679) (lf 3359031)) (node (lf 837756402579759250) (lf 9371810785588751548590) (lf 66528037642281) (lf 3539313)) (node (lf 10773096719422698307588) (lf 114912455614661) (lf 13577312605488242360368) (lf 11274616867))) (node (node (node (lf 40133315338247) (lf 131954281152576) (lf 40133315338247) (lf 40133315338247)) (lf 16040583343) (lf 14698602707) (lf 3252619)) (node (node (lf 29139004465157) (lf 16643981419) (lf 29139004465157) (lf 29139004465157)) (lf 12819325083) (lf 1843297) (lf 3227973)) (node (lf 846764701413179532) (lf 1614019) (lf 16712016073) (lf 10939924496)) (node (lf 88859811120685952352403462) (lf 1053962173398220994) (lf 1859795) (lf 15033720928))) (node (node (node (lf 11342585993) (lf 16107724912) (lf 11342585993) (lf 11342585993)) (lf 132503030849681) (lf 1540282755446259734) (lf 3457297)) (node (lf 1237015) (lf 106115557187765) (lf 15906709701) (lf 3473751)) (node (lf 53328528793629) (lf 14295801989) (lf 16980517101) (lf 92369446043676)) (node (lf 97318121824421) (lf 6376005711) (lf 17114816731) (lf 13087604776))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126455112319016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 483373) (lf 16040730831) (lf 1711436585126035516)) (node (node (lf 95117487743109) (lf 2080835) (lf 95117487743109) (lf 95117487743109)) (lf 132504104607913) (lf 122060220711062) (lf 3293467)) (node (lf 47832446984199) (lf 106115557138605) (lf 127558517031076) (lf 3318163)) (node (lf 53330676293661) (lf 47833655336967) (lf 16980484301) (lf 109961632350236))) (node (node (node (lf 2483200005) (lf 12080472116) (lf 2483200005) (lf 2483200005)) (lf 7315234853) (lf 53331750395921) (lf 1153061708313116862)) (node (node (lf 113810124972175) (lf 15772319828) (lf 113810124972175) (lf 113810124972175)) (lf 34638307581975) (lf 68725987057693) (lf 3162411)) (node (lf 1237129) (lf 35738356211743) (lf 1044962122311188646) (lf 3211631)) (node (lf 15101075617) (lf 8486430125394151096454) (lf 140203773452495) (lf 10603749406))) (node (node (node (lf 10134560903) (lf 136351656640566) (lf 10134560903) (lf 10134560903)) (lf 4228243471) (lf 132505178579089) (lf 141304224555201)) (node (node (lf 1204243) (lf 136354475212896) (lf 1204243) (lf 1204243)) (lf 1482921) (lf 123710025097375) (lf 3277117)) (node (lf 33537051025429) (lf 11806208975238779502624) (lf 15638257865) (lf 3473785)) (node (lf 11342749829) (lf 1044949476249731208) (lf 132507057856721) (lf 12215148598))) (node (node (node (lf 9740205138888510980100) (lf 13423370312) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 62125695688745) (lf 117112149942421) (lf 3482023)) (node (node (lf 14295408787) (lf 2081003) (lf 14295408787) (lf 14295408787)) (lf 35738222026805) (lf 1585320401457348640) (lf 3457353)) (node (lf 87421577519247) (lf 46734412161093) (lf 9150666052579047833768) (lf 13087408144)) (node (lf 127005338427527) (lf 7315497029) (lf 991285) (lf 16107462768)))) (node (node (node (node (lf 1597573) (lf 136350717116456) (lf 1597573) (lf 1597573)) (lf 1417379) (lf 13893165199) (lf 140754468946108)) (node (node (lf 95118293049477) (lf 123158724870216) (lf 95118293049477) (lf 95118293049477)) (lf 12550840499) (lf 16846151899) (lf 3211553)) (node (lf 14429642899) (lf 103915996946589) (lf 61029808136231) (lf 3473761)) (node (lf 88521357631633) (lf 118211393167559) (lf 9298240007368015970476) (lf 126454307012636))) (node (node (node (lf 10000375941) (lf 138550545711156) (lf 10000375941) (lf 10000375941)) (lf 11879686285) (lf 62128917192721) (lf 141304359002337)) (node (node (lf 927837190414786694) (lf 17047388244) (lf 927837190414786694) (lf 927837190414786694)) (lf 1396149973036613654) (lf 53332690034775) (lf 3309867)) (node (lf 1269787) (lf 140200686117023) (lf 66528037642343) (lf 3342703)) (node (lf 1368227) (lf 40136939708425) (lf 8855513644349823500462) (lf 117658348077086))) (node (node (node (lf 11208351879) (lf 13087801408) (lf 11208351879) (lf 11208351879)) (lf 12819243183) (lf 8855446076609906966728) (lf 9482770506746634698944)) (node (node (lf 10403111059) (lf 15772467302) (lf 10403111059) (lf 10403111059)) (lf 16711688361) (lf 140202699612319) (lf 3408193)) (node (lf 85835946946058649289785356) (lf 1441187618913386528) (lf 132506789404841) (lf 3219847)) (node (lf 1368103) (lf 12175328519692063703106) (lf 9445818464107210014896) (lf 1597603))) (node (node (node (lf 11342520455) (lf 14362894422) (lf 11342520455) (lf 11342520455)) (lf 35737416572945) (lf 117112082825364) (lf 3178761)) (node (node (lf 10537312389) (lf 138555109113976) (lf 10537312389) (lf 10537312389)) (lf 35738221977629) (lf 123710025113761) (lf 3195211)) (node (lf 8191075032088930599054) (lf 117111747322053) (lf 1958123) (lf 126453501706256)) (node (lf 8486285992611741450374) (lf 14027432077) (lf 2039929) (lf 16912769148)))) (node (node (node (node (lf 1335443) (lf 105565196386356) (lf 1335443) (lf 1335443)) (lf 1532079) (lf 8781650092566125265038) (lf 141304358985951)) (node (node (lf 918828892453707908) (lf 131954818023496) (lf 918828892453707908) (lf 918828892453707908)) (lf 6863008549520194945170) (lf 1126021967331868826) (lf 3309861)) (node (lf 12282159239) (lf 7084401006900703232156) (lf 13208364209916567142438) (lf 3359079)) (node (lf 15100813471) (lf 118210990497927) (lf 13503521126143666798638) (lf 138548935098396))) (node (node (node (lf 13221666949) (lf 13087719478) (lf 13221666949) (lf 13221666949)) (lf 12684992653) (lf 132506252353743) (lf 141304358969537)) (node (node (lf 82209907429036952849055752) (lf 15772336214) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 105015642742935) (lf 12913148743045081579550) (lf 3391797)) (node (lf 120407194837147) (lf 140200551833759) (lf 66527500754985) (lf 3457393)) (node (lf 29140078370853) (lf 12101532526851584983048) (lf 13577312605488510992464) (lf 136350046027806))) (node (node (node (lf 13356032135) (lf 123158187999296) (lf 13356032135) (lf 13356032135)) (lf 11745419407) (lf 14430150867) (lf 3187075)) (node (node (lf 1220629) (lf 17047535718) (lf 1220629) (lf 1220629)) (lf 4228358203) (lf 140202699514015) (lf 3522881)) (node (lf 720662262378037388) (lf 1597507) (lf 16712081641) (lf 3383707)) (node (lf 56628540203047) (lf 1695939) (lf 2056419) (lf 14228414548))) (node (node (node (lf 110510650499205) (lf 15436636262) (lf 110510650499205) (lf 110510650499205)) (lf 97318524493969) (lf 188022797295686) (lf 3211535)) (node (lf 14295670933) (lf 68723839311901) (lf 1153045214564843680) (lf 3342667)) (node (lf 8191210140077751713934) (lf 13490495621) (lf 68727060930637) (lf 17046831120)) (node (lf 10920940888539839889416) (lf 1062963875027648652) (lf 17114833147) (lf 100066832859176)))) (node (node (node (node (lf 1409359877) (lf 116560312827956) (lf 1409359877) (lf 1409359877)) (lf 1417261) (lf 53331750412305) (lf 141304358756543)) (node (node (lf 87420906365063) (lf 117661971955796) (lf 87420906365063) (lf 87420906365063)) (lf 12685058213) (lf 68725987057749) (lf 3424553)) (node (lf 118208171532435) (lf 1564735) (lf 127008828350631) (lf 3539303)) (node (lf 15100813469) (lf 127007486173319) (lf 132507192058031) (lf 92369580261406))) (node (node (node (lf 1543626759) (lf 123157516910646) (lf 1543626759) (lf 1543626759)) (lf 1433647) (lf 132505178579145) (lf 141304224751841)) (node (node (lf 7674638247921714299016) (lf 17047404630) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1499305) (lf 123710025162959) (lf 3408183)) (node (lf 981871590655615122) (lf 1581121) (lf 62129453998121) (lf 3252619)) (node (lf 10773132750418740527108) (lf 1044949476249747652) (lf 13577312604388730732592) (lf 11275624488))) (node (node (node (lf 40134925950983) (lf 136352327729216) (lf 40134925950983) (lf 40134925950983)) (lf 16040452239) (lf 14430134419) (lf 3293443)) (node (node (lf 46731190509573) (lf 16644923512) (lf 46731190509573) (lf 46731190509573)) (lf 12550824091) (lf 53332690051153) (lf 3293511)) (node (lf 1302559) (lf 1630403) (lf 16712016041) (lf 92368640737296)) (node (lf 96218610196615) (lf 1679437) (lf 1728691) (lf 15435874339))) (node (node (node (lf 13490069641) (lf 16643981379) (lf 13490069641) (lf 13490069641)) (lf 97318390276241) (lf 122609976533143) (lf 3490065)) (node (lf 47830836371475) (lf 139101174472891) (lf 15637979301) (lf 3490135)) (node (lf 35736342749201) (lf 7822338331541218279556) (lf 16175177933) (lf 98966515908636)) (node (lf 92919941079177) (lf 6375989319) (lf 17114816699) (lf 109962437656616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23d60bd83270695 0x184247bc38508ed 0xcb410e48f985ca 0x15420b432b8656) (w 0x94c0a184c702ea 0x6a127c217049e 0x25247dc07100f6 0x134424048fd87e6)) (q (w 0x24063ab86fa91ff 0x1c6c28a49038dc6 0x75423e86fd0cce 0x1af2333c3850a72) (w 0x1d543a949058eae 0x241e2ec86208ea7 0x17e4484c57d0c15 0x57416d81429217))) (q (q (w 0x9bc407490d82ae 0x243e034806f0ee6 0x182c488c5d908d5 0x245608282aa9227) (w 0x120a48bc5f70c15 0x3a40aa4919822a 0x44400d491b8266 0x41423d491d8216)) (q (w 0xa541498140923f 0x217c16987f89243 0x249631589169247 0x249e416882f1062) (w 0x24a6320863f10ad 0x24a4464864b10c1 0x1a263aa86889253 0x24ae2fb86310c1d)))) (q (q (q (w 0x22aa496c0f708d5 0x248a497c92d0596 0x18ac430493185a2 0x190443149338c6e) (w 0x245a320c93311e6 0x218c42e89338afa 0x24cc408493590c2 0x203a499c80d1026)) (q (w 0x248e4918931059a 0x24aa498c5f70c1d 0x1d5c38449378612 0xb1c165880e9273) (w 0x24f619c821c9277 0x217a49fc62b0be9 0x190447788f10c62 0x1be63aa86f89283))) (q (q (w 0xdcc4a1c57d0a05 0x251e2b08502928b 0x25263fc82bf1065 0x252415e82cd0fed) (w 0x252e49c86fa9293 0xe54293494d88ee 0x25463898710929f 0x255627589538daa)) (q (w 0x120a4abc3950909 0xdbc23449598986 0x1fd4169882c92b7 0x17dc306493b9276) (w 0x257e1cb848692bb 0x18bc498496189aa 0x259648286cc92c7 0x25a61a689678552))))) (q (q (q (q (w 0x1e224b5c18d02d9 0x5ba4b6c77f01ee 0x15d4308496f831a 0x200407b87f492e3) (w 0x1c5c3ab873092e7 0x20b407b88aa92eb 0x25e62be861292ef 0xd32330c6610d09)) (q (w 0x3dc457468592ca 0x22a24bec83112f7 0x1bd24bfc82b01ee 0x82c1e786af0e0e) (w 0x260e1cb801a9303 0x1ac24c2c3090c1d 0x11aa358c20b0cca 0xc4c307498788ae))) (q (q (w 0x262e18f834c9313 0x4b248cc4d51231 0x3cc40f498d831a 0x20524b6c96d01e2) (w 0x1fda4c7c7f5057e 0x263e4c782c70576 0x26461e183eb0789 0x6a35bc7550d6d)) (q (w 0x26223aac7eb1102 0xcc410e48818bee 0x264e2ef846e8663 0x214a4c1c35f1305) (w 0x21524cac8a1034e 0x1ec24cbc8b1034e 0x1d0a4ccc19f031a 0x266e36887438e8a)))) (q (q (q (w 0x1c5a4cec19709e9 0x17e424b499f8eae 0x1abe357820a9343 0x268e0cb84c909ed) (w 0x1c2433686fb08f1 0x6a4d3c4eb134b 0x43c3d4c79d0f52 0x1eba4d4c1150232)) (q (w 0x26a43ed886f123a 0x24764b2834a8f5f 0x11641ee836f08e1 0x26a61b9846c86df) (w 0x6a1b7c35f06de 0xdbc4d5c0f501ce 0x1fc096436f86be 0x26be2ba8504935b))) (q (q (w 0x11b24d8c179069d 0x26ac23549b386fa 0x176431449ab88ae 0x26de26a8919136b) (w 0x20524dcc3ed0a05 0x20ea4ddc2c10596 0x39400d49bd8582 0x1d1436849bf81de)) (q (w 0x124426c49c18d3e 0x6bc1c8836e9387 0xdcc283436f80ae 0x19b437d8476938b) (w 0x27263a286e4938f 0x1c3627583b90e1a 0x163a4e5c5f70c41 0x27362818507046a)))))) (q (q (q (q (q (w 0x1a7a4e7c3110439 0xc0c4e7469f8e8a 0x13ac49c86bc939f 0x60419384b30562) (w 0x24e609b84968563 0x14124e8c5870a05 0xc5410e49d38b0e 0x71428249d5860a)) (q (w 0x5bc16e833c93af 0x1994331433d82ea 0x199614880d48cc7 0xdaa4ecc7130dfd) (w 0x1bb41b5c6570db6 0xd9428349db879e 0x139c4a9834a93bb 0x25364a684e693bf))) (q (q (w 0x19b435e831f0551 0x278621484ec8cdb 0x1b0c33486ff08f5 0x1b0c15649e3855e) (w 0x7aa334c6ff0cd2 0x87237fc24d0402 0x1c4c37449e58bfe 0x7e41dc86a30dd3)) (q (w 0x9c429f842913cf 0x197432d800693d3 0x197609a81708cb7 0x1a924f5c0390399) (w 0x19ac36246a58cd6 0x27b60f0821c8d8b 0x27be214853f0771 0x277235dc66b0d75)))) (q (q (q (w 0x10a41d849dd836a 0x1aae355820a93e3 0xf3a4f9c31f0c51 0xbf410e46f18de2) (w 0xc3c180821c85fb 0x1cde39c87368603 0x13b42df89f58e1e 0x18ac31988ea93ef)) (q (w 0x23cc31e88ec93f3 0x133c49c49fb93f2 0x19ac39e49fd8bfa 0x1b9a335c6d70b7e) (w 0x34414b46e78e72 0x27fe042815c81a3 0x1412500c5890c21 0x19540034a038b12))) (q (q (w 0x17b441746578cae 0x281e334847a940b 0x1952350c7390d41 0x27921b5c00706d6) (w 0x133c31446558ae6 0xc9c15749e58bfa 0x282e2fb86229413 0xaba37fc1af0dfd)) (q (w 0x115c2414a0d863e 0x28461be8506941f 0x18a237dc6fb08f5 0x17ac4244a13866e) (w 0x285e0998158942b 0x13aa50cc5eb10c1 0x11c24a5c47d1296 0x123c26c4a1b86fa))))) (q (q (q (q (w 0x11a226cc40b0c2e 0xa542f0461786e6 0x4cc06a4a1d88b6 0x18a2510c0eb143f) (w 0x18ac4184a238666 0x17d4165882f144b 0x2342274a278a3a 0x28a60ce80bb0186)) (q (w 0xac2515c95309d9 0x30c0c987bb020a 0x27a402d80630eee 0x28b6214894a8563) (w 0x2f2517c5ed1159 0x18c4f44a3180e6 0x274c4f585029467 0xdfc28349d38b0e))) (q (q (w 0x178414b800b039a 0xdfe4e983dd0bf2 0x30c05d83ef089d 0xdfc22e83dc946b) (w 0x1d5c34d437f93a6 0xdfa35ec6bd13a7 0x83410b82191356 0x6bc1cd82d303d6)) (q (w 0x147c28e805706be 0xdfe1608a270532 0x11aa51bc5ed10a5 0x17b44574a3988b6) (w 0x204c12682b09477 0x227421482d303d6 0x19044fd88bf1096 0xe040d781cf0c56)))) (q (q (q (w 0xe9420784030582 0xdfc2fa805706be 0x17b441d42b18a3a 0x28f609b815886ff) (w 0x7ac10c836f1475 0xb4c3158057035e 0xb04158851d0bea 0x9bc3ba42b1944e)) (q (w 0x9d41938968947f 0x6740c687750f72 0x18c514877492d3 0x204412b89e900b6) (w 0x226c16986ff03d6 0x6bc0e783950736 0x27ec26e80570702 0xac432088f30c66))) (q (q (w 0x4cc0b64a418582 0x41409687b911f6 0xe040e78a0701fa 0x6bc1af8057137e) (w 0x16c061877491f7 0xe944f48a330806 0x95c12a88fb1136 0xb4c37f81eb1022)) (q (w 0xd7c1c081af039e 0x212432089fb00ae 0xac452088bd0582 0x23ec0bc896891f7) (w 0x27ec3208849039e 0x26d247dc2c10562 0x4a40f5846b04aa 0x102c2f688ad05a6))))))) (q (q (q (q (q (q (w 0x15c1af81af074a 0x25a41b78a2e92d3 0xac447988e30a42 0x28ba4b4ca270582) (w 0xd7c0d789691356 0x25a651382b100ae 0x28cc02d8a350ee9 0x7ac408825713d2)) (q (w 0xe6c44d82d30dfe 0xe040d781cf072a 0x18cc4fd84dd00ae 0xb04158864111e6) (w 0x34c2f049b592d2 0x136426780d10282 0x4143dc817502da 0x1b343ab86fb01fa))) (q (q (w 0x95c12a8271069e 0x6bc0f58811042e 0x22f442480570702 0x61c4b489b505a6) (w 0x27ec47d879705de 0x137428f88f30c82 0xb041588a270532 0xaa2158c51d0bea)) (q (w 0xd7c4d544d9864e 0x1d5e2f582b08df7 0xc6247dc0851461 0x17fc511431985b6) (w 0x1c4c36a834e92d3 0xd3a388c4ed0e22 0x1bec40f49ab84de 0x15c0d782cb0bd2)))) (q (q (q (w 0x11b237dc7570562 0x4a40ce80970066 0x16c2ec80c3017e 0x28cc4f486290ec2) (w 0x20741e8840b0806 0xe040e7836f074a 0x20a4290805706be 0x17a440f436f902e)) (q (w 0x18cc415836f136b 0x83412b82551062 0xb4449d86ff03d6 0x6bc16082cb05a6) (w 0x1d5c15880570bde 0xc1c17e42b18df6 0xc6c108831c85fb 0x147415885f4860f))) (q (q (w 0xc6e28e85f48563 0x18fc18ec5eb11e5 0xdbe18d82b11196 0x163c4e689eb0a09) (w 0x1bfe16588308df7 0x1ec1e3436f86de 0x141c28181cd07da 0x259c1a4475786e2)) (q (w 0xe944db87b1064e 0xbc437d83d10eae 0xd7c0d781cf1046 0x7c446488c300ae) (w 0x95416588c504e2 0xb0441f81eb041a 0x147c28e8057035e 0x18cc0f8862b0a42))))) (q (q (q (q (w 0x18d4158863710ae 0x232228ec31b06de 0x18d4315851f8bd6 0x1486158831b06de) (w 0x208a31bc45708d9 0x147440285210592 0xc6c1b786350562 0xdbe05280c28637)) (q (w 0x14762a284fb0a4d 0x1202290c5a90439 0xbf237dc45d0972 0x189217ec30911c6) (w 0x10342d847578992 0x26fe119815c936f 0x1cd2481c903076d 0x10f427c47458e8a))) (q (q (w 0x288e2ae889c93d7 0x1c5a38dc7390e35 0x13fc236471793a6 0x274e1c0852a89ff) (w 0xeec2df87450dc9 0xb8a372c063085a 0x4d40ac4745826a 0x28ce2f288ac944f)) (q (w 0x95415b805303d5 0x28d62be860c856f 0x225a520c60d11c5 0x149a521c8b9070a) (w 0x3dc2364a458096 0x292621683ba948f 0x13e2525c457148d 0xfd404b4a4d87da)))) (q (q (q (w 0x198e3318006949f 0xeea528c4c1090d 0xe144f14a5380c6 0x211408287b494ab) (w 0x296604f80c294af 0x1dc2198c3350661 0x1b5a19ac27104de 0x8ac14646d78db2)) (q (w 0x1dd413988ea94b7 0xc2c17f821c94bb 0x298629588d294bf 0x1a32531c4fb0a45) (w 0x168c32a468d8db2 0x225a532c6270c4a 0x2992533c5410a7a 0x414424493d927a))) (q (q (w 0x175c2844a698f72 0xccc3124a6b8c16 0x23f2536c655043a 0x6bc15b48fd8066) (w 0x7b60d781ec856f 0x16ca14bc1b1052d 0xd7c1d545b38ade 0x16be2b785ae8757)) (q (w 0xe9a1d1c35f0745 0xd7c1d243a786be 0x11861b08460874b 0x7ba0f5c1af03d5) (w 0xd7c1d441ef835e 0x16c62b785b08753 0x7322c7c56d0b1d 0xb7c06841cd835a)))))) (q (q (q (q (q (w 0xb7e2b789b681a3 0x7722bdc5690af5 0x6ac0ed41dd8356 0xdb61ac836c83b7) (w 0x165a1c6c35b0719 0x15ac2cc45978ad6 0x6f60d481bc8b33 0x25820dfc1a9037d)) (q (w 0x67447d41238246 0x25860828a0891f7 0x93a372c2730dc9 0x197c003424f84a2) (w 0x1e32c80068cbf 0x82a32cc6a70415 0x1ab410546a78d52 0x92e359824a8417))) (q (q (w 0xf3a354c6ed079d 0x1bcc1e746ad8dde 0x1bb637a83ce8d67 0x19f21e7c6f7079d) (w 0x1c4c33f467d8e72 0x1a2e36c868a8cff 0x92a340c6d90d01 0x1d3432c424b8db2)) (q (w 0x1aa63a686a88cb3 0x1a36cc74f0e45 0x1d3c35340078e9e 0x1ab63a786ac8d4f) (w 0x1b7234ac73f0d29 0x1cac10546dd8e7e 0x1ace39586b28417 0x1a1a33cc7070cf1)))) (q (q (q (w 0x1c1c36f46878e0e 0x1bbe38387048dbf 0x1bb232fc7070cbd 0x1b2c36446ed8e0e) (w 0x19ce36586728d93 0x6a348c6cb0d21 0xd8400d43d787ae 0xd761ae801a86c3)) (q (w 0x6a1abc3570035 0xd8c00d435f86be 0xf4e1e9801a86c7 0x6a1edc3db0035) (w 0x219c00d46cb8ffa 0x1bd6435801a8de7 0x6a37bc84f0035 0x222400d4705910a))) (q (q (w 0x1c4e43e801a8e0f 0x6a391c86f0035 0x21dc00d472b906e 0x1cfe439801a8e73) (w 0x6a3a6c81b0035 0x1e1400d474f8ece 0x6600c83dc8037 0xf723b3c7cf07b9)) (q (w 0x541ee400f801e 0xf763f18766802b 0xd5a068c1b101a1 0x6cc1b141b18f9a) (w 0xd8e3df86ca86af 0x1bd2365c7d30de5 0x1f2c37b46f38fae 0x1bde3f787048deb))))) (q (q (q (q (w 0x1c4a382c7f30e0d 0x1f6c39147078fce 0x1c8e3e3872a8e27 0x1cfa395c7e10e71) (w 0x1f0c3a647398fba 0x1d363ae874e8e7f 0x1b9200dc77b0035 0x4412746e58a7e)) (q (w 0x24544b28346849f 0xbc43cb474f864e 0x643aa475d85de 0x1d9e46f800f002a) (w 0x1e1608b810d06b9 0x523e7c3271229 0x183a3f1c4bb098a 0x3d41b147fd8472))) (q (q (w 0xe14412481b81ce 0x166c2e74837903a 0xc9c425454f8a9e 0xbc417b877e909f) (w 0x131421b84f090cf 0x24b422d835c90d7 0xc9c41c486f88e2 0xbbc3a748738f56)) (q (w 0x45c086873e8e9f 0x21f621483ba90ef 0x872442c5f70c49 0xf3a13cc28104f2) (w 0x16fa140c41d084a 0xa3c3a2488992e2 0x26de138834e8e8b 0x28262b4856b0b71)))) (q (q (q (w 0x29be0d581a903e9 0x17e4266845d1271 0x117c08f80d494e3 0x35607481330522) (w 0x3a637687250af5 0x1d9a08fc4d51109 0x17ec3074a738996 0xbec10586c694eb)) (q (w 0xbee04f81748417 0x1452363c3f3012d 0x6437a4a7783aa 0xab253cc00f002a) (w 0x543824a7b83a6 0x31253ec8e7001e 0x221203bc08500ee 0x1b452c4a7f8c62))) (q (q (w 0x2a0621284ec94b3 0x2a0e2b4856b0b6d 0x1d52542c4d3090d 0x272a03bc07714b2) (w 0xcdc4424a598c5a 0x1040218514950f 0x2a264e782a28083 0x2a2e15185db0c1d)) (q (w 0x2a36316863110b9 0x2a34431864511d9 0x218431d88f2951b 0x148a31dca8d11d6) (w 0xe41ae4a8f872a 0xbac191834a9523 0x255e22b89568647 0xbf2549c6e90e91)))))))) (q (q (q (q (q (q (q (w 0x11ba17ec3090fde 0x2a4207dc45701f6 0x266c2f84a91835a 0x216c53c499b869e) (w 0x29c21d80c094f3 0x2a5e3168930952b 0x2a66132826b0d5d 0x2a6e2cf81e50a49)) (q (w 0x6400780150e25 0x63c03b48b7916e 0x27064e081f880ef 0x18a254ec325069a) (w 0x17ec3084a9f8bae 0x2a8e48282aa9543 0x1d9a38bc71703ed 0x183221fc433087e))) (q (q (w 0x545484aa58bf6 0x2a9e362871e9523 0x29f6473801914f9 0x2aa645784d50f59) (w 0x2aae44e84d50f55 0x1e9a4a9c95309cd 0x2572556c88709aa 0x10343144aaf8c56)) (q (w 0x2ace201844e9563 0x9ee141827b0439 0x1c1a141c3a10909 0x2ad646d8019002a) (w 0x121a551caa30d99 0x9640f54ab7872a 0x11b212cc5270a46 0x9742d74ab981da)))) (q (q (q (w 0x2af622f83609577 0x245a55fc08d02b9 0xce43114ac18b06 0x2b1604f80ba9587) (w 0x16c2563c6330be9 0x75c1544ac9880e 0xec44324acb864a 0x302566c35b06b2)) (q (w 0x1202567c0c30056 0xc6c2924ad18996 0x10341d3431b8a46 0x11fc1d2451b8a36) (w 0x1d2223fc0550816 0xac04b4ad392a2 0x13da015c0c10186 0x2b5e2638ad58862))) (q (q (w 0x2c256cc5af0c45 0x182a026c413009a 0x2562058c57d0c86 0x1245224413822a) (w 0x26964d284e692b3 0x1832522cad309d5 0x18c45054adb8b12 0x2b7e48088f695bb)) (q (w 0xe9a570c07106c1 0x13b2571c4830816 0x2b962de89f593ea 0x312573c10508f1) (w 0x25d428b4ae98116 0x2bb62f387f495d7 0x2032577c59112d1 0x14042374af18a76))))) (q (q (q (q (w 0x148c158852495e7 0x60425984ea8563 0x2bde27d850495eb 0x151457cc4fb0a05) (w 0x2bf622b848495f7 0xac257fc37308e1 0x11a2580c54509f6 0x240423d4b0388ae)) (q (w 0x5940b48156960b 0x126425789a482cb 0x2c1e0d582a882d3 0x21a2584c4fb0bc1) (w 0x2c364418b0b8bd2 0x11aa587c5ed10d1 0x206201bc469006e 0xb2440c4b118596))) (q (q (w 0x2c4e324887a8593 0x17d258ac0cd0361 0x17ac40c4b178aba 0x2c6e4418b198596) (w 0x5d258ec5a30c4d 0x2c5258fc62704be 0x179c43f4b1581ea 0x2c8e2f288689643)) (q (w 0x13c2592c5e31105 0xdd42384b278892 0x179c40c4b2981f2 0xd6c29d89f09657) (w 0x18b44434b2d86b2 0x247a597c57d0c16 0x17dc314491f86b6 0x2cce50d81b09663)))) (q (q (q (w 0x148a597cb2f10f5 0x148e2d383918722 0x11ac22d8a1b06c1 0x2c565918b150f9a) (w 0x2ea59ac4571231 0x1cc0964b3784fa 0x4fa59dc0ef1673 0x11ea59ec19f032e)) (q (w 0x13143134b3f86b6 0x6400781b09683 0x5d25a2c4371687 0x8d40e64b478812) (w 0x2d2e2d3852a9693 0x2d125a6c35b14ed 0x2a4c2f84b458886 0x2d462be895c969f))) (q (q (w 0x189a5a9c4c90c4d 0x18325aac5a109ae 0x2d5e2c485f70616 0x2d660a082db0c1d) (w 0x2cca5adc0f51435 0x1842599c1b101ea 0x17b45884b5d8b0e 0x2d7e2ab887a9623)) (q (w 0x21fc5998b1110d1 0x10e427b4b11962a 0x120c20584849667 0x26b60c989ac96c3) (w 0x5d25b1c563158d 0x157c3fd4b658672 0x2da6315888496cf 0x2c3c06980cd08d5)))))) (q (q (q (q (q (w 0x21fc58882cb1032 0x167c2e840cd962a 0x2c4628e8874961f 0xd2a58ac5391699) (w 0x1f3449e4b6b9546 0x604273493d90f2 0x2dbe137834c96db 0x1fec42681d509b1)) (q (w 0x13625b8c2d305a2 0x247619382f1123a 0x2d125b9c2d30ff5 0xb743124b4590f2) (w 0x152c2fa4b7585c2 0x2de62a285f496ef 0x220a5bdc54510e9 0x1542414b7d8bd6))) (q (q (w 0x57c5564b7f8902 0x124423580f3027e 0x44586845716fe 0xd6c4f8413f819a) (w 0xe7424349f186b2 0x13c420c8acc961b 0x21944f888710c7e 0x14b42ab855d10f6)) (q (w 0xc9c0c0834c93e3 0x27c45b88aac9703 0x1c7c38e86c50dd2 0x157c29687fb169a) (w 0x20d409f854510ea 0x27c622b8b7e827f 0x17d4556c62b110d 0x4fe09f8b191106)))) (q (q (q (w 0x525b8c4050029 0x1214243840508ba 0x12402983c51322 0xf1631a8b788093) (w 0x140c283858b0399 0x124c230801506f2 0xb4c16580d10bc2 0x13ec58085a70c2a)) (q (w 0x334004801110f2 0x15141e28871027e 0x18fc58d40d196f2 0x6460c884f4878b) (w 0x1412068c0d1110d 0x155c2fa4461853e 0x11c427e85f48c2b 0x110c00a49139226))) (q (q (w 0x13d427c8491080a 0x13d426488869323 0xb7456c4b83832e 0x50c26d821705c2) (w 0x13e44c88491080a 0x221a0a1c01109ea 0x84416e845114ca 0xf54248813d09e2)) (q (w 0x2cf40cf81a507b2 0xf145c181430f9a 0x21c40088879075a 0x188455d86248287) (w 0x136e1e28b1685c3 0x334438814310ca 0x140a0a1c0d1027e 0x75450347cd86e6))))) (q (q (q (q (w 0x2dd4117893c9323 0x27c0c980bd0186 0x1e9c443876510f6 0x10ac214805b095a) (w 0xedc47b891f0832 0x1c7437489d90762 0xd641ad8539162a 0x33458b886516e6)) (q (w 0x21d441a813f10da 0x221a068c14301a2 0x18ac58d413f8c66 0x2d3a068c0d1110e) (w 0x2c920a1cb2d0a76 0x21940a1887b0c5a 0x3dc238422f910e 0x21a440c893d86e6))) (q (q (w 0x21fc11785e50bce 0xdcc31b422f81a2 0x2aee2f2887e8c6f 0x12540a04ad981a2) (w 0x3cc23544958bf6 0x4b2596c4571637 0x1764307435586aa 0x442488b58967b)) (q (w 0x124c2354b4f8bee 0x221c5a78b7496b3 0x178c44180110282 0x179c40c80f716b2) (w 0x2c6c2ec8988969f 0x220c40c8b4f16e7 0x2aec43485e30bce 0x8bc068887f019a)))) (q (q (q (w 0x2aee592887e845f 0x50418b84931259 0x183c30582db0472 0x221a5a7c33f092a) (w 0x445a78b758c5e 0x2d3e1178871019a 0x213432389851655 0x21c4068887f169e)) (q (w 0x3340088495045e 0x1256068887f1646 0x13e427a83f116e1 0xc4c4b84b4f8c16) (w 0x17645ba8b4e92e3 0x3cc5ac846b08e2 0x21e40cf8ad910d2 0x8bc4388495019a))) (q (q (w 0x8be2ec8b7e819b 0x13d224aca4d0c25 0x2c92526c647034e 0x336068887f019a) (w 0x3f408c8b3f10d9 0x124624884f481a3 0x175256cc3710781 0x18c4814287850e)) (q (w 0x21b4432891f0a82 0x24b4238845706e6 0x1fec2f2886901ee 0x6943d38765058e) (w 0x20d41ac835b032e 0x13e43218b249207 0x2d1600a8b44964b 0x190c2be860b0bf2))))))) (q (q (q (q (q (q (w 0x110c21b85e31106 0x240e4818879164a 0x1e9a592c45b06c1 0x2d0a5a7c91f032e) (w 0x15f45524b43802a 0x10dc43c8b44954b 0x21e643c8b42968b 0x21a2586c1191619)) (q (w 0x163a5a1c5e5127a 0x116c4d44b718476 0x2e0e27d850696eb 0x26125c2c4b91341) (w 0x16c09649858c8e 0x2d3c59f83b701fa 0x1d043a489010dd2 0x11ac22b886d0be2))) (q (q (w 0x2c8c29d835906b6 0x21ec5a18865106a 0x3dc59149039206 0x17f424b49039206) (w 0x101c3134b238976 0x240c5954b3f880a 0x2cae2ec860a9207 0x2d0e1f583ed08d2)) (q (w 0x17d25bec63f16f9 0x2c5443a4b878abe 0x2e262b1854b10ca 0x2e2e48185f510fd) (w 0x213426c89a30f4d 0x1c7c36282d1106a 0x2e2c29681d5169a 0x2d9c41a890310fe)))) (q (q (q (w 0x240c43f8b8b110e 0x240c2af887e909b 0x21345bd4b4d9716 0x2136481887f1716) (w 0x21325bdc4bb110d 0x2136481887f078a 0x149a5c5c45d16fd 0x27c02884511712)) (q (w 0x1e9c43a816f009e 0x2d3c068891f162a 0x21fc0668901133e 0x34641a88651206) (w 0x14b429f8b130be9 0x3443718acc8f4f 0x21345c5886d0832 0x39c0d840d187b2))) (q (q (w 0x2c2c22c803708d6 0x21fc43287a701a2 0x240c43f84db1206 0x73c295887481a3) (w 0x1a944cf81f9162a 0x18c1da86eb0dc6 0x21943b2853f04e6 0x10e4203840310f6)) (q (w 0x34443c8b450862 0x106441a835906b6 0x73c58840d1909a 0x1a944cf81f9162a) (w 0x18c1da86eb0dc6 0x1d9429f81b184e6 0x10e4201887b10ca 0xd6c43c8b450862))))) (q (q (q (q (w 0x125a26dc41906b2 0x33406885d70bba 0x240c43f884d09b6 0x6c43b240cd906a) (w 0x10e4201887b10ca 0xd6c43c8b450862 0x1142068c41906b2 0x182c2e3855d034a)) (q (w 0x13d406883d90bf2 0x213441a85f50a5a 0x21fc06688830c7e 0x2dec43c40cd9206) (w 0x33642680cd080a 0x3460668b4d0ff5 0x21fc0688b7d0591 0x33606687fb1206))) (q (q (w 0x34638e86e91599 0x267c58a8afb10e9 0xd6c03183b50dc6 0x2e1c3fd853f06b2) (w 0x1064481887f106a 0x10f443283ed07d6 0x11143b2844310f6 0x21fc1e2884d019a)) (q (w 0x34458a40cd9206 0x14b441a854510ea 0x21c42ae88650852 0x3462fa8b67019a) (w 0x14520d8c2710b79 0x12412c42c9933e 0x13ec2a883950a3a 0x220c55680d08093)))) (q (q (q (w 0x158c2fa40d19632 0x3445af43b58c7a 0x34409f887a878b 0x312068c3c50bea) (w 0x2be209fc447011a 0xbbc4cd43c586e6 0xd2a2b1c18709b7 0x34455d45c7830e)) (q (w 0x1d960688b208e3b 0x24f44328143165d 0x33443885e510d2 0x1c742fb80d110fe) (w 0x33644387651032 0x2c0a068c0f7130d 0x1174241414386e6 0x1d962ee85028e3b))) (q (q (w 0x1e9e2838b490a05 0x2c8440c48358bba 0x2dd2426c2bb0582 0x2134066486581ce) (w 0x21b63218978909b 0x15f4438c62d0c15 0x2041e348758bee 0x240e317891690f3)) (q (w 0xae248fc2330399 0x643794aad866e 0x2aee4538015001e 0xc043a2c3330e89) (w 0xa1413e821d0caa 0x120c1d08abc959b 0x3bc37943a1890e 0xe40e64abd81ca)))))) (q (q (q (q (q (w 0x2c2e281823115f3 0x25e430585d70a0a 0x1e0a588c63d0afa 0x27545504b138626) (w 0x14ec2f84aa1843a 0x2c6622e8b84962b 0x5216ec2dd0281 0x282a590c431087a)) (q (w 0xb6410e4b2f8662 0x183c3058239168b 0x236c0078ab49693 0x2b4622e8ad0956b) (w 0x5ba4c6c1111319 0x29ec0de42dd85ba 0x1aac32f8695020e 0x10542d74b4d8d5e))) (q (q (w 0xfec1c64b4f84be 0x1b0c4ec847887f7 0x1f0248ac915020a 0x1fb41658b5f8bd6) (w 0xd225b3c7f10c56 0x18ac3f84b758d9a 0x2df62f587ec96f7 0x2e160d583850a29)) (q (w 0x1f525c3c5e30fd1 0x25143ea4b898bca 0x1f562f185e50fda 0x251629e827114dd) (w 0x1f7c0e2857d15ed 0x144a5c6c52d0a6a 0x26725c7c6c10e36 0x2e343f24b918992)))) (q (q (q (w 0x27145c44b8d8a76 0x2e263ef84fb038a 0x2e365c685410f79 0x280a334c66908f1) (w 0x282c3f84b938392 0x144c5838591063e 0x1f7c27d87d4972b 0x14b45c685370fa2)) (q (w 0x25143f287d58be2 0x1b0448286a10e82 0x1f5429e87e4971b 0x166c50547d58be2) (w 0x1cbc3398066972f 0x7dc537859704de 0x2e1428985150712 0x1f945cb87df0a6e))) (q (q (w 0x1d04352899f128a 0x47c3ec87d50e96 0xc7c19387f10f36 0x1ef43e48b8d160e) (w 0xc0d582c7058a 0x1fa410481a9000a 0xe15d87c50596 0x14bc3e88b890f79)) (q (w 0x266c2ba88f8800b 0x9d421781890b7e 0x6a627d8a8e823f 0x1a944a282c70f79) (w 0x1f243f485f10e96 0xc3f886310c56 0x1f9431687f08413 0x12104c0030412))))) (q (q (q (q (w 0x1f943f4853d0a76 0x14b43f8862d0c56 0x1222001c0030412 0x1992002c6290bb2) (w 0x2e1a104c45b0266 0xe00187ed0596 0x2d7a1c4c42b09d9 0x10341d245978006)) (q (w 0x1f462c885b68f37 0x1f5628183ed078d 0x2a023ecc59b0635 0x18b451a449d893a) (w 0x251631f85f48fe3 0x17d2540c5d908dd 0x2a3e2cb87ed16f6 0x2c1e03e827706dd))) (q (q (w 0x13e259ecb3d08d5 0xf842554b5f880a 0x1fa62f387e896f7 0x1f625c2c0fd08f1) (w 0x18f45be454b8a96 0x1f6630a80030f82 0xf0a2cbc5970fd9 0x2e543e247ed8702)) (q (w 0x151416087df16ce 0x29bc34d8905133e 0x1ef416887c904e2 0x1f643f281ab0abe) (w 0x6ae54785970a5a 0x173c2ea84070b65 0x69422684f68b2f 0x1f040d587e88f7b)))) (q (q (q (w 0x5ac02640038006 0x5ae1fa8b70809b 0x21aa0d5c63116ad 0x5ec3a747c18c72) (w 0x93e1ec824e8e9f 0x21ba3e2c63b1269 0x15a407447c981ee 0x11541e8845281d3)) (q (w 0x1156315893088a7 0x2bca2b4c5571621 0x183c3098a8b0bb2 0x1f7e00c8a908fb3) (w 0x272a1b5c00306d5 0x112c27c47e58c5e 0xb5e16b82a88fd3 0x1d02288c3850a21))) (q (q (w 0xc44309486b938e 0xe1423d486f8b0a 0x5dc0c68140926b 0x404156417782ea) (w 0x9161228598938f 0xc32b868301c1 0x1eec25988be81c3 0x2a2e2d4862894df)) (q (w 0x1486295856f0a41 0x2a3e217842b112d 0x272a548cb5f09e9 0x41c0704af38c56) (w 0x88c07440e18202 0x2d12111c5b70b7a 0x55c0ac825b046e 0x121a12dc17112de))))))))) (q (q (q (q (q (q (q (q (w 0xe32023c0470096 0x10e4007438d8dc2 0x18bc54346e1888a 0x2d162c4860a9623) (w 0x139a5abc5dd08dd 0x17d21f0c4eb07c2 0xc32b4b5f8c7a 0x1e00180068caf)) (q (w 0x196a331c0030cc5 0xc32f465b8006 0x1abe00186ae8cbf 0x1aaa358c0030d61) (w 0xc32c46ab8006 0x1a9e00186a68cb3 0x2a624c0c0031301 0xc1054a998006))) (q (q (w 0xe0018b4c8417 0x2dec359c6b30e05 0x6a62a381a88e07 0x1492081c10308f1) (w 0x78e27d81e30a92 0x2d3644d842b0ee9 0x8cc2e88415017d 0x8ac2e84b678b0a)) (q (w 0x195c33745d1846a 0x2dc621485bc8cdf 0x6400780150e71 0x198c1e747399186) (w 0xd3c1908a9896f7 0x1d0c2f84b7d8696 0x2e264cf8512970f 0x5725c6c1a709f1)))) (q (q (q (w 0x27b211cc23b0472 0x5024f6c529035e 0x4b2069c0d30926 0x11da249c119008e) (w 0x85c18b4b958706 0x12bc3784b97841a 0x259447a4b998962 0x2dea5cdc3270556)) (q (w 0x127c5b6436786ce 0xdd407a8470973b 0x274e0e789d286eb 0x18325cfc5e711bd) (w 0x237a5d0c56d0ae6 0x151c3e64ba38bca 0xe925d2c5710ada 0x150c2924ba78096))) (q (q (w 0x2eae2f188e29753 0x7e25d2cba51129 0x75415446bd8d7a 0x15c42b687cc975b) (w 0x7e25d8c895175f 0x18c45d04bb383aa 0x86610c88e305fa 0xec217ec561175d)) (q (w 0xbf445348e3870a 0x2e862a288ce85fb 0x140a1c6c6630719 0x84c5d7c50515f2) (w 0xea109c5710ada 0x40423c4bb586fa 0x2ee61c08476976f 0x4b407780e506bd))))) (q (q (q (q (w 0x15b44eb4bbb833a 0x115c01b45718ae2 0x14d629a8bb093af 0x19a109c2cb0425) (w 0x41c23d466f8cde 0x1a543554bb18716 0x2efe08a8486977b 0x15cc17282f11481)) (q (w 0xb243a04a418ada 0x2f0e358872e9783 0x2dd25e2c5951301 0x84a5bac90504e2) (w 0x240449a421385a6 0x15c62b8880a978f 0x2f26109855711b5 0xd3a288c9750a21))) (q (q (w 0x2b7c398495392a6 0x24145d68ba092eb 0x9c452083490d9a 0xb2c421880b1052) (w 0xb4442d82c105a6 0x239c311831f1792 0x84c2f9856f0ae6 0x14602883a68427)) (q (w 0x7322b7c213173d 0x4745104843806a 0x2e8a08ec45b052a 0xf942764a218426) (w 0x20a2520c4210776 0x9c41a4456f8ade 0x2e862b68902973f 0xe921f1c3e30af5)))) (q (q (q (w 0x9b41a44ba380aa 0x288417e42f585ea 0x2f2607c8a1a85fb 0x2eaa5e5c0691319) (w 0x237c47388c31742 0x15042b848c38426 0x15c6296821311be 0x61c3c883130c21)) (q (w 0x20a4461856d0ae6 0x1e4447c899a8f23 0x84c46f856d0ae6 0x21c446d479184e2) (w 0x239c2b685730f22 0x84c46f880b1756 0x15b6414885b058e 0x20a42b685e30431))) (q (q (w 0x866473821311be 0x8622b6c1070cb5 0x86610988df0bce 0x2e922b9c18916dd) (w 0x229c29a88cf0a82 0x14b410988df1442 0xbf440542138432 0x15c42b742138426)) (q (w 0x84e10c8213112a 0x86620083fd0b79 0xd2217ec4c91621 0x18e431341498292) (w 0x10061848b1287fb 0x7dc0fd824103b9 0x9061978a7e83bb 0x242418985f70f31)))))) (q (q (q (q (q (w 0xebc1b5453592f2 0x9d42df436b8046 0x15be177829c875f 0x1bda2b8c2bb1071) (w 0xaec41f479180e2 0x205c15d88329017 0x216e1388a089053 0x2112438c2bb1095)) (q (w 0x9c0fd48958576 0xaec424401f803e 0x6dc176829c804f 0x230e04f8058914f) (w 0x233e2a1859b14c5 0x142a46dc3e90af5 0x27246fc57d0ab2 0x51c1a34247848e))) (q (q (w 0x208c49b88c8828f 0x21d441548e79196 0x2182510c831105e 0x84c40b87cb1512) (w 0x18bc31688c494c7 0x5d420a86289513 0x2c4e2fc8a7c9623 0x247a5d0c3e70b7d)) (q (w 0x2e96284891f8062 0xf3e1408ba1079d 0x215a5d0c6471195 0x218a5d5c6310c5e) (w 0x1e925d0cbab1742 0x17dc31888331426 0x20cc54387a4979b 0x6dc17c829c979f)))) (q (q (q (w 0x2f46080847a85f3 0x2ea627d859b1751 0x2f4e1c3805f076d 0x22225eac1d50a2d) (w 0x45c37b4bd785ca 0x2f6e013882e97b3 0x1f925eec5d70a05 0x150c2814bdf8b52)) (q (w 0xa401181f697c3 0x20aa0fbc9c70cc6 0x198e41888251752 0x7325f1c2c510c5) (w 0x9c42df4be58b12 0x2f8e5f1883097cf 0xcaa5f0c4fb17c1 0x84c10e432b8426))) (q (q (w 0x275610989d4843b 0x2732180c2130601 0x84c19849cd8426 0x297e1098a5e8663) (w 0x29b24e7c213139d 0x84c0074a6d8426 0x9e61098278801f 0x6200ac2130029)) (q (w 0x84c3f140198426 0x9ee109827a8fc7 0x2cba5a4c2131691 0x84c0244b2f8426) (w 0x2b361098acc8093 0x2a82590c2131641 0x84c3704aa18426 0x96e109825a8dc3))))) (q (q (q (q (w 0x27b23efc2130fbd 0x90441842138426 0x13b2120c7a1102e 0x89c0df49ed830a) (w 0x166413385be97d3 0x2fa40fa4beb8b6e 0x2fb608586f697d3 0x208a49ac0fd1269)) (q (w 0x3c39f4bef9016 0x2fce15d878097e3 0x1aba5fac2a703e9 0x239c42b4bf7864a) (w 0x2fe600c86f691cf 0x3c00c80150e55 0x2ff61c0847a97f7 0x2fc600c801517e1))) (q (q (w 0x2ffe007801906c5 0x87258ec3391639 0xb740ba4c018672 0x2572055c1110156) (w 0x21401d42dd8b12 0x2e0e2a48b829807 0x2fe6007801517f1 0xb9e17382ed0d5d)) (q (w 0x5d2602c38708f5 0xce458f4c07969e 0x273c56d8a6c963f 0x18bc2fb8197163e) (w 0x302619c862695b7 0x2752545c3391515 0x17dc0d986290672 0x18a44b48c009817)))) (q (q (q (w 0x303e58f8a6c981b 0x1d62602c1071809 0x1d6a608c18d0326 0x1d6e6088779033a) (w 0x2ea0e2c1c51705 0x5740b389d504ee 0x2ea5c1c08502ae 0x4d410e4c11814a)) (q (w 0x5740ac808b1827 0x135c53c4c1593aa 0x2944b54c17899e 0x56412d89d50c3e) (w 0x5400d461f831a 0x96a4b5c00f0032 0x135c39c425b8266 0x2f644244c19899e))) (q (q (w 0x2314544890897b3 0x16542dc4a898bee 0x91419282a89837 0x545ff4c1d8b32) (w 0x307e250879897ff 0x872610c5950b79 0x76a513c9d5144e 0x42c12d41db8486)) (q (w 0x96e1b483668487 0x90a1b3c35913b5 0x15f45ee4243802e 0x16fa1b4c9090ab6) (w 0xb7c29249db844e 0x142c0b5803a85bf 0x42c08887548a4b 0x10e4222876697bb))))))) (q (q (q (q (q (q (w 0x87432a87449847 0xe260c483888e8b 0x1d9a612c4c70ecd 0x9d43b94c27899e) (w 0xff626483fc9853 0x30ae2be855b0a09 0x163a616c5890439 0x141c28283f187e2)) (q (w 0x30c636b873c985f 0x144e2ca81d70a25 0xd32619c5e91191 0xc3440b4c359862) (w 0x9a41a64c378efe 0x30ee2d686289873 0x177c4fe876709ae 0x7c42f2893a987b))) (q (q (w 0x31062d387e4987f 0x310e25d84c50ecd 0x2fb2613c4d7184d 0x2d3c3144bed8222) (w 0x17b461f4c4582ea 0x4440858704987f 0x31264b4821c988f 0x1c225b6c4b316d9)) (q (w 0x312e2598af515be 0x245625983271229 0x1972626c1110e0d 0x110c27c465d8666) (w 0x314625d8766989f 0xb820c8c4c90321 0x9d41a64c53880e 0x9dc10e4c558312)))) (q (q (q (w 0x255462a4c5784fe 0x281a62cc42f0312 0x14aa0ecc1d90716 0x27ac44c438b874a) (w 0x12f43b34c5b918e 0xc845fb4ad795ae 0x16a419c8a0a97ef 0x26764ce88c698bb)) (q (w 0x22644ce8c5b15ad 0xa724cec8c7032e 0x44437a4ad78042 0x27543074c5f8216) (w 0x6b461587e698c3 0x318e08381d89857 0x16ac20884150679 0x29260318a48867b))) (q (q (w 0x2212195c1ab0655 0x188e2fb86230822 0x319616882cb102d 0x1e6c12c4c678bda) (w 0x96e1ac825a8f37 0xce44e782dd14d9 0x8c40e642dd910a 0x31a6054821c94db)) (q (w 0xb14635c5ed1059 0x1e52636cc670bca 0x2f942834c6f8942 0x14c2934be58a06) (w 0x1f7c21985d480a7 0x140c2fc827b06e2 0x2a9413d45d58a0a 0x1f7e53387fe84f7))))) (q (q (q (q (w 0x28d455285d70ba9 0x14f447645d58afa 0x16a456e4a359026 0x234256ec32b14be) (w 0x1eda638c8070a7a 0x10d403b4c73933a 0x4dc099808d0ece 0x175203bc15902ba)) (q (w 0x2e3c15645d58ab2 0x3c00a86ca971f 0x175444e4c758032 0x27461b889d08bab) (w 0x319c63685e510bd 0x29d653a821c98cf 0x31b62cd859d14f9 0xdba63bc5850439))) (q (q (w 0x175c54d436f84fa 0x1d9a550c6111542 0x5640ae81370122 0xe462ce83908123) (w 0x275418a85a3165d 0x2cbe00481cc8b3b 0x31ac63cc63d0c29 0x31f62fc861098f7)) (q (w 0x2bda600c3331801 0x10d405e4af78a86 0x32062d78a0a98ff 0x2a1a616c5fb1859) (w 0x161c3054a879832 0x133c26b8c749907 0x321e2678bfe990b 0x2072644c9651759)))) (q (q (q (w 0x1e82645c5ed162e 0x1d5e18f83270eae 0x28962f68a251915 0x184a645c19f09f1) (w 0x30b64ea860f185a 0xc5a640c6231901 0x314c5794c8d85b2 0x2f9a629c4c91346)) (q (w 0x14444664c8f8aea 0x1422288c56b1412 0x18ac5bc48cd8462 0x1cdc64789269923) (w 0x10a429f84770dfa 0x2f52649c3ad106e 0x6c440a8731133e 0x2da43d08591066e))) (q (q (w 0x324c25684b315e6 0xeb43018825106e 0x324421488310a7e 0x1e82649c83118ce) (w 0x7544f1810518a6 0x209441b89bb0eae 0x20c431585f7075a 0x20ac6498b791046)) (q (w 0x20c431587f518ce 0x1d5e63d8a250bda 0x7a4f1c63f16f1 0x164c5e24a258d4a) (w 0x44c6038a12978b 0x2341fb4c07866e 0x314e2c383710882 0x1dca628cc5109e9)))))) (q (q (q (q (q (w 0x22640bc817f0fd2 0x1d5c63547e9918e 0x25564aa834e98f7 0xb942178c938312) (w 0x161c62986110ee6 0x32562fb84ad184e 0x2f9a4ffc0ef13fd 0x1a43aa4c978e6e)) (q (w 0x2a412f838a9933 0xcc36340a9815a 0xe2e0798abc84bf 0x30aa363c53d10b5) (w 0x15341c8485b8366 0x153629b8bb28723 0xe32337c84d0cdd 0xd6c1b5438d86b6))) (q (q (w 0xdae180874486b7 0x16723a2c53f1491 0xbf4543459d8c5a 0x2ae00880aa9493) (w 0x2f1219ec5a70679 0x95c0544a878ad6 0x2af61428b668153 0x30f256dc4c915b5)) (q (w 0x63c03b4b678bb6 0xd661ac83ce80ef 0xd6a1e7c00d1705 0xf64055403d807a) (w 0x39607282428157 0x2d9a121c43b1579 0x28241ac435b8672 0xf3e0c783ce86b3)))) (q (q (q (w 0x2af64428bdf1691 0x26ea3abc2cb0ead 0x132416e4b678532 0x2e0e31f8b1685bb) (w 0x108e211806116f5 0x2dee29f853911a1 0x31da5d9c2d30ead 0x275430786130bf6)) (q (w 0x2f7e5d98c6a978b 0x3092615c5db0571 0x2c745e24c25897a 0x32546298c28978b) (w 0x10345d14c29984e 0x30f615d8bde9747 0x1452629cbb3108e 0x2a9e0ea82a9154e))) (q (q (w 0x14fc1d88423076d 0x108e5d988f0876f 0x4146394c6b90ea 0x2ecc63588e898e7) (w 0x231c3178c7298d7 0x2b419c817698e7 0x4dc2c4876706d6 0x184432e80e507ea)) (q (w 0x634614815d02b2 0x12843ca80f10626 0xb8a1fac5f70fd6 0xb8e199828f0276) (w 0x1d9c54589cf043a 0x148c5c989d1184e 0x14b429988d309f6 0x7e2199c5f70fd6))))) (q (q (q (q (w 0xd3423282a7007a 0x1c2c36b86a50df2 0x61c4a684e70e2a 0x309c61483df0f2a) (w 0x3f41fa810104e2 0x4143db833318ce 0x2ecc5ef842318d6 0x8741718766807b)) (q (w 0x148c5c989d1139e 0x1fac2a384fb1516 0x8400142e38bee 0x7e40fa832105e6) (w 0x1a941a6834f1596 0x139c38a86d70d8a 0x82a63bc1d5030e 0x2b2c0fa8321044a))) (q (q (w 0x1b14352834d069e 0x75427387150dae 0xa341288b64992b 0x1dcc30880770b12) (w 0xc4c0c68c950312 0x234c63b879501e2 0xfd4199803d05c6 0xcfc43f88dd0c06)) (q (w 0x16d42fb8bdf0532 0x40407e880f04e2 0x314c63981050f6e 0x31ac5d984231132) (w 0xc7c2b9403d98ce 0x11940fb835880ef 0x1b1435286f90e62 0x145438f8719133e)))) (q (q (q (w 0xccc17188d303aa 0x11d425884af07ea 0x1edc639803d095a 0x3f46298105020e) (w 0x22642118bdf10fe 0x319c5d9880f04e2 0xd6c1b5403d98d6 0x184411c82a30b0e)) (q (w 0xc4c0c680f10396 0x12841fa879517ba 0x234a128c5f70fd6 0x19a461481d505c6) (w 0x9444d281870f2a 0x319c635842317be 0x2e043db435b9766 0x11e438086d706b6))) (q (q (w 0x319c63582711766 0xfd629981f486b7 0xd9c03381890939 0x7d41ac80210ce6) (w 0x1cdc4a8846503f2 0x1b0436186f90d42 0x75415681d90d7e 0xccc12882e311a6)) (q (w 0x12cc25884af0f6e 0x2f7c46e835b095a 0x203c13888990846 0xf46358c671766) (w 0x18bc4ce406798a6 0x2ecc2118067118e 0xd1c172896283b3 0xcce15589050d9a)))))))) (q (q (q (q (q (q (q (w 0x7643db83270fd2 0x314c03388c70c5e 0x319c4078271007a 0xf65d98c6b0846) (w 0xf601e82c717bd 0xc941c18bc30b31 0x2dc45f382290642 0xd3c1a688f708ee)) (q (w 0x1c3c36b89010e6e 0x14fc27587150e12 0x25ba033c42904e2 0x4cc04680b9184e) (w 0x1a403987551236 0x1dcc18980f1025a 0x5e40c381890f2a 0x1cec5eb834e8173))) (q (q (w 0xedc37586e90dae 0x11d425884af04b6 0x237421480b900ce 0x9c429f85f710fe) (w 0x41c08080fd18ce 0x231a05cc1050f6e 0x4143db80b915b6 0x1fac07e8c3d108e)) (q (w 0x31ac2118bdf1766 0x25c45f341d9807a 0x1bf40c387370f2a 0x14fc46e847900ce) (w 0x1ac212dc42918ce 0xd641148321064a 0x1cdc1a7834d08ca 0x1c2c38786d70df2)))) (q (q (q (w 0x8a627689f70e2a 0x2a2c3988bc711a5 0x8e42ba836b0b7e 0xc4c078818d0c22) (w 0x31bc1acc5f70fd6 0xd643ca435b8852 0x1edc1ad8229030e 0x12b425984b1095e)) (q (w 0x2f7c46e842904b6 0xf429f84230bee 0x7646358c6704e2 0xf66298bb3101e) (w 0x8a631787eb05b9 0x1edc193817b0665 0x18bc4c487950452 0x764629803d118e))) (q (q (w 0x319c5d9880f04e2 0x31ac21185f717be 0x4dc0b8403d987e 0xb765488c5083b3) (w 0xb72199c4c515a9 0xb76463862f18b6 0x1c544fb86a517d1 0x7544f4435b8d2e)) (q (w 0x5260a4834c86cf 0x30221dbc75711e1 0x108e3f5836b184e 0x6242178a2b18a9) (w 0x135c19c8c3a88cb 0x1b5c5fb81488cd3 0x139c4a9871505e6 0x61c32d865f1732))))) (q (q (q (q (w 0x1a5e61482e28ce7 0x2e412d84ad06b1 0x1a5c44c853f0852 0x21d447482710bee) (w 0x1d5c40782bb108e 0x96e1db8c7b18ce 0x139c0708a250e29 0xb2434d4359934a)) (q (w 0x7540708475003e 0x22c129828c803f 0x1dcc03f80bd0186 0x2d3c5728419085e) (w 0x203c46985330b22 0xc7c34240e191d2 0x7c0708629055a 0x21fc14c833f06b2))) (q (q (w 0x24543db818d028a 0x234c29981d504e2 0x31fa00fc8e9101e 0x246048808b014e) (w 0x2f741bb81cb1805 0xdac19c80a502ea 0x6243b9807f0122 0x1fac2fb8c29003e)) (q (w 0x24543db818d0626 0x35c63d82bb108e 0x7e63388e9007a 0x7541c280b9140d) (w 0x2264128801e8123 0x1edc12d88d30122 0x23a415d8847122a 0xedc63d880f10ea)))) (q (q (q (w 0x309a00fc75718ce 0x13ec171854713a2 0x18a418f81488123 0x12b438a85910dae) (w 0x10a403384ed15ca 0xf404888990a7e 0x24543db88dd0bee 0x1284633818704e2)) (q (w 0x1274212835a80cf 0x37c13886730cbe 0x318c250818701b6 0x19c46981d50a66) (w 0xaec423801f0f2a 0x21fc407887511d2 0x31ec14c875711ba 0x7e1db803d18ce))) (q (q (w 0x13ec2a285a70635 0x7c3ab88c680cf 0x2460ea8a54803f 0x2e5c64082d90675) (w 0x75425a838c8173 0x258423c847b03a6 0xd1c36689051202 0x110c61240e185ca)) (q (w 0x51c0b0414989ea 0x1d5c114801e828f 0x8a63ab8c7b11e2 0x1d5c128c87511e1) (w 0x414070896284b7 0x51a070c7b7064e 0x11e438086d70d1a 0x12b455e414782f6)))))) (q (q (q (q (q (w 0x38404888d3028e 0xc9c06f80db02f6 0x26244238795020a 0x7c01e85f70576) (w 0x31ec11487b70fd6 0x203c12d88e904e2 0x1d5c4788c670eae 0xf431788f0807b)) (q (w 0x2dda00fc757003e 0xb1c00f403d8c7a 0x14dc406401f97be 0x14f446240db8a5e) (w 0x14dc46b40df900a 0x2bc43ef40e19026 0x12f427a414794ce 0x7e2f2801e8453))) (q (q (w 0x96e27d8b0b15ed 0x153a164c39906bd 0x2bdc3168ba903fa 0x273c53a42d98afa) (w 0xd1e040889685c7 0x11da1acc45b143d 0x2bfa1adc6df07f6 0xdde4e28be5006a)) (q (w 0x28e21c6c03508e1 0x1b446143b781d6 0x12b4259824080db 0xfee56e892a8483) (w 0x12761be838d1421 0x12d62fb87fd122d 0x207a25ec5e7102d 0x179c418454f8bce)))) (q (q (q (w 0x7a41cc806c8ce7 0x190c31688ca80db 0x21407c815c8d0b 0x1afe05381748d2f) (w 0x151c4e246df898e 0x101406146eb89f6 0x142237cc0a702ea 0x208a37ec58706f2)) (q (w 0x91c05a47018bce 0x1c662c38916848f 0x28421e7c075079d 0x1aba38fc4fb038e) (w 0x230a357c2e905e6 0xd14444473b80d6 0x3ac50b434585ca 0xa74110834e8eaf))) (q (q (w 0x10a45f3422185da 0x5400c835c8fbf 0x1fa61be837907ba 0x1bca3fec5e71155) (w 0x5640ae80850266 0x2c542148a44922b 0x17e422c89389237 0xe0db80029257)) (q (w 0xa49cc4590fd1 0x3182001c2a5019a 0x9824a9c5f718ba 0x78413b80a50672) (w 0x7860c78c150b52 0x140a130c5911425 0xb6c18b496f96ae 0xcc01680bc92e3))))) (q (q (q (q (w 0xfb4595846e8067 0x1a0c071498987d6 0x196a071c84d0cae 0x63c60a41038206) (w 0x158e13885628caf 0x2552341c4a51301 0x2f9a4aac42904e2 0x182c27c85750832)) (q (w 0x27a622c8b08933b 0x1d7a50bc5e711e1 0x203250fc27104ea 0x69426d8a1f066a) (w 0x285c418433582f2 0x289604f80bc942f 0x1d52050c0a10175 0x101c00a4a458bce))) (q (q (w 0x41c53d4a5587d6 0xd841ae846894cf 0x6453dc3dd14eb 0x110c00a8abd801e) (w 0x190c27c8a911216 0x285c4f188ca95b7 0x285e2ae893e93c7 0x2b1a578c2d110c5)) (q (w 0x1d944d44b0b8aae 0x1d962be83730ab2 0x188a595c45908d1 0x1c646134b658656) (w 0x6f601281bc8e33 0x2ece2be854304b5 0x2f0e3bb843b0ba5 0x5d21fdc7eb07f5)))) (q (q (q (w 0x29437c816d1386 0x270e16287c28df3 0x4143f986670ba9 0x175416188128bab) (w 0x167c10e42c38612 0x9ec55285cf1726 0x235c2be84fb0a86 0x20c418487f30586)) (q (w 0x8742678b1c84f7 0xc2c17f87c317e2 0x2d441978b550612 0x24dc41542c39582) (w 0xb1441842c38586 0x1f3a161c2c30617 0x11642f0432f920a 0x161411685d28b3f))) (q (q (w 0x20cc1778780845b 0x173e27e84708b0b 0x17562fb83391691 0x24241b485f90fd1) (w 0x6cc2a587e086d3 0x199e2ec84688a97 0x210e284884308dd 0x24b2552c8750ce5)) (q (w 0x2d464848b1d8bb2 0x105a196c32d1681 0x179c4734b418752 0x179c41548e78c06) (w 0x12ec3f18abc978f 0x2af64818587149a 0x2c8c4968b1b12e1 0x2824b8c96308b2))))))) (q (q (q (q (q (q (w 0x2a42050c3db00d2 0x16b41964b23834e 0x297c2f387c2865b 0xcb64b18937065a) (w 0x2cfc483892d1919 0x2a44278819f080e 0xe7c2954937898a 0x19ca5ebc5ab03ce)) (q (w 0x24dc55a4bdf8612 0x2f9625a896312e2 0x25e42b485d708c1 0x11862ab857d1212) (w 0x25122b4c26f0e9d 0x9c43a74be98aae 0x183c27e86669813 0xf741b044fd8c26))) (q (q (w 0x13f627e89449853 0x2dec44b85331121 0x30ee2628c4096f7 0x2a62171c86f05c5) (w 0x9ec3dd486f8dda 0x16d423982c314de 0xb0e3578b7c84f7 0x108454cc4a509d9)) (q (w 0xc94132834c987b 0x116c57042658586 0xb0e1ba846b025a 0x11c4088810b06b9) (w 0x3cc61fc3750586 0x31461848aec9883 0x314e3fc82c515d9 0x1f1443a8bdf12f1)))) (q (q (q (w 0xaa62ac5b50c06 0x11ba62dc0c1046e 0x2f0a150ca6b0542 0x15044cd826304de) (w 0xdcc3f4889d0b4a 0xb8c29a81870542 0x180c49988310fe6 0x176443a857d0b6a)) (q (w 0x25e417289090bf2 0x2a22150cc550bce 0x872171c2a10b6a 0xb8c465453584fa) (w 0xce43d242a18542 0xb8e25684b30c4e 0x169603f8bb90781 0x1fe2499c2490b71))) (q (q (w 0xc245e34a6b98a2 0x316a544c2a110ba 0x9e45058b4f0346 0x1d8417f832b15ba) (w 0x5142f388170f86 0x2544275842f0832 0x161c29e85f10e92 0x179c61b41a3922e)) (q (w 0x24f442841a38346 0x68e48d81a30612 0x68c56ecbdf10c5 0x2f5423a8b8e8347) (w 0x9062f38240971f 0x21642c881d5171d 0x1e9410e8c5d05c6 0xc2418187cb179e))))) (q (q (q (q (w 0x1d044cf84b50482 0x12cc256853d0be2 0x100461b424195ba 0x2a2412081a285c7) (w 0x316a0d1c2a114d6 0xdcc5954241889e 0xac59f844f17e2 0xcac52f8279014a)) (q (w 0xc243e187610f42 0x245c2c384b505fe 0x189c21487d08057 0x24f460b85d510a2) (w 0xac3e588170f4a 0xb8c0a2818502fa 0x245c2ba85870bce 0x17c43a3873702f2))) (q (q (w 0x68c1508add0a7a 0xf02015ca6b1512 0xac49841a380fe 0xdcc333860e8057) (w 0xb8e259891b113a 0xac43185e70615 0xc2603f83c68057 0x2144200c3730b49)) (q (w 0x2e144d646678ec6 0xb1441547d190a2 0x2df444a49ad8bce 0xf8424d841b0dda) (w 0x1b5c4a884e709d6 0x225c2f8874b0e92 0x2dcc49e8793028e 0xb9401585e71056)))) (q (q (q (w 0xa8440688d910f6 0x1f9c2ea862490f7 0x12b425987b50bee 0x21ee15088ed10f6) (w 0x61c3c98881178d 0xa8401588ed10f6 0x220615d882a90f7 0x225648d893d0ffd)) (q (w 0x24f40c985870481 0x16b44cd8a1f122e 0x189c06d8b4f04a6 0x1e7c62e8339100e) (w 0x273c44a84ad0966 0xa842f387f516e6 0x1efc43d82e50056 0x14f44cd42419026))) (q (q (w 0xac120889584e2 0x2bb2120c87b05ca 0x207250fc77d16e6 0x254c61f882515be) (w 0x1e844b687c30efe 0x1d0400f85e71062 0x1c124a9c53d0be2 0x1764088884306fa)) (q (w 0x182c05281770bae 0x30b418280e51256 0x1eec3cc8777062a 0x16442ba86270fe6) (w 0x12b427081b10b7e 0x61c0c0817912a6 0xc7c3a387370312 0x17c43a586d70692)))))) (q (q (q (q (q (w 0x254e17282710a7a 0x19bc355842913b5 0x7d44e380210cb6 0x1e3c0ea854d1762) (w 0x2fcc11f8c5d0642 0x1e643bd8779043a 0x254c5b983110606 0x21340c481870302)) (q (w 0x1d0448086a50d8a 0xb943a586d70692 0x17c43a387371412 0x61c50f853d04e2) (w 0x8fe015887b0482 0x2f1a120c93111d9 0x902337c8450576 0x204a120c23f0542))) (q (q (w 0x25f43ec477b9262 0x24c400f85631062 0x15d43ef889c8fb3 0x6340798613187e) (w 0x24c43f987d90f32 0x1cdc49882e30f76 0x2272171c5f10e8e 0x1e6421480f3187e)) (q (w 0x17dc5f387f30f76 0x61c309860f0aea 0x1dec17181790302 0xac2f887470e6e) (w 0x28d2015c241047e 0x8fc150802b1262 0x8fe172899a8057 0x17c41c281d51781)))) (q (q (q (w 0x24f462e888f1182 0x292441f8701139e 0x8fc3ee817b0f62 0x239c40288c504e2) (w 0x245c2c382a101be 0x1c0206fc02b1196 0xac06f878d16e6 0x37c49888ca81bf)) (q (w 0xb14411402b8056 0x30a06fc5e710ae 0x9b45fb423f86a6 0x2222120c34f0696) (w 0x90417286af04d2 0x12c425782a18dda 0x1ffc214891b187a 0xcbc3cf8193187e))) (q (q (w 0x61c40487bf0ff6 0x2a62171c11f0ebe 0x10ec061477b884a 0xd8c0468069002a) (w 0x27fc0ae8757026e 0x40a09bc0f302b2 0x12aa081c47901fe 0x2e1416144ab8d66)) (q (w 0x8fe04f823e8587 0x138a185c6310615 0x2362359c425094a 0x9f458747d98d8e) (w 0xbcc135834e8fbf 0xdcc49e837684d7 0x180c2da863a86ef 0x21723fdc4dd0056))))) (q (q (q (q (w 0x10043bb487b935a 0x10bc3338631113a 0x13ac20c887b1236 0x1d244a887411202) (w 0x1841b644018be2 0x21ee21489ef0762 0x2fac2cc820501d1 0x1b6c393887b070a)) (q (w 0x88c2b586a90d5a 0x179c18542058852 0x214449e84bc8617 0x1cdc31d82050616) (w 0x17c43a486e90e8e 0x21342578603003e 0x2b3a200c4010962 0x1c141d5840f06a6))) (q (q (w 0x219403f823f0782 0x22743bb819506e6 0xc221a9c63114de 0x22743bb854706e6) (w 0xf1a184c63106a6 0x213410243538a8e 0x1d1c39b87490dd2 0x179c40e42058be2)) (q (w 0x1e3a36dc2c50d53 0x31043d2487b81e6 0x239e3e588510f06 0x137401587fb0801) (w 0xaf4425440198a6 0x1c4e38bcd10c6 0x7cc1c28beb0e4e 0x29041d88bd300c2)))) (q (q (q (w 0x12cc25683cb0792 0x16dc2c885bf07ca 0x18ec21284ed07d2 0x31020f9c60307c2) (w 0x1e64537889d0fe6 0xf2e07984708793 0x21443c187fb86e6 0x11cc3ad83c90c62)) (q (w 0x16fc13981f30966 0x10943bd84ed07d2 0x1cdc20083e10c76 0x1d1c36286e912a2) (w 0x180c2f8874b0e92 0x7ce62984dd0056 0x31c41bbc4fb06ed 0x21621e4c52d028e))) (q (q (w 0x19142be8851078a 0x14dc2a083c9078b 0xac62981f30a5a 0x2e5410241f389ba) (w 0x1d0448086b30936 0x1d244a8842909c6 0x13ec2b344018be2 0x15d40da85090a16)) (q (w 0x294c2df81fb06ca 0x10961d6827300c6 0xc2e26e830b0055 0x7dc397851517d5) (w 0x2a3401541f7909a 0x79c1e9450b89ba 0x1c2908c17003a 0x1a3c10682171516)))))))))) (q (q (q (q (q (w 0x2edc3d2818b0cae 0x17dc3e5884d020a 0x20a2347c7830ec6 0x11bc22d868f0bce) (w 0xe04374887d06ca 0x21643a4886b070e 0x1e0c079847911ee 0x2404301801f0802)) (q (w 0x1e92359c5f10e82 0x41434782d50412 0x3f43c185ef054a 0x1a44081818a8413) (w 0x62e426872f0e52 0xc144ea81e50a41 0x2fac2ba8611062a 0x18410488330316))) (q (q (w 0xe1c42c84fb0d66 0x23dc23c83810706 0x10043c180f310d6 0x10a432884250bee) (w 0x7c301850b0b6a 0x7cc26e802b0bde 0x1d04480874b0d4a 0x1d1c39b87490dd2)) (q (w 0xc2c3e58c530be2 0xf9c0ea81f68317 0x27bc1d8883300be 0x218c2868385180e) (w 0x2bbc10e405f8b6a 0x2a2c2ba85890b6e 0x273c30841e58bee 0x2a2c3e585e7102e)))) (q (q (q (w 0x7943d288630bee 0x8142fb805f10b2 0x1ba462984b1095e 0x1a943a0899f0e92) (w 0x7c0bc874b0d8a 0x18ec43184b30f4a 0x138426e802b0c06 0x1f2c0c584ad03e6)) (q (w 0x17c43a387370616 0x62e07982c280bf 0x796220843517fd 0x7de220843514f9) (w 0x11f407a80fd06a9 0xf0411f838106be 0x219403f8b2b03ee 0x1fcc3bb87bb06e6))) (q (q (w 0x2092104c631113a 0x5e4104423f8bce 0x17c43a0890100be 0x5f40c284dd0056) (w 0x2cac0fb420983e6 0xc2444e877706e6 0x7cc23981850412 0x1374015863100be)) (q (w 0x22743fd879883ef 0x11c42f3896c8413 0x7dc36d801f06e6 0x11042d241f780be) (w 0x1b46038c17060b 0x3d437a8c5f05aa 0xdcc2f787d101ee 0x1b62fb885110ca))))) (q (q (q (w 0x27c0ba833705a9 0xdd449e86f518be 0x1e9403684ad10ca 0x5e40c2817d0ec6) (w 0x137401585ef0ca2 0xf2c3c1406d90a2 0x7dc428837300da 0x24040f9850b0b6a)) (q (w 0x17e02f85f10e82 0x1914036c0db0791 0x217206dc4dd0056 0x14f429b8541078a) (w 0x17c29680db0ff2 0x220202fc4dd0056 0x18456f81dd0372 0x1bc434c81030002))) (w 0x211440688d90dda 0x12cc426890110ea 0x1b7 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,421967749017621098016838501415330152333316),(2,77077802650529023699435670),(3,1769950938648330244),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,16979255381),(19,138550612820022),(21,77380587516760990008942679),(25,7674732831760427630725),(27,14295908485),(30,139104932995303),(32,1612345848115683335),(35,122060220211335),(36,9187518998432269648040),(38,122607224676495),(40,1035941177416278159),(41,8560329705973257265287),(47,76472417160271959931150400),(51,140204444541135),(54,9335133482316865675369),(59,11806776448033617158161),(72,31133049917342388060495894),(80,4442283510990026350577335271522436),(84,69823804974946434722029711),(85,8191286701821508419719),(88,139105000104161),(92,348491518001450541242993035496662464970908),(102,1491011),(104,14430150837),(105,116010960257179),(106,968373436358566035),(109,2531904150302092784924290148817132500284106046608891101215),(111,123153423269952),(112,1144040760464580713),(113,3099179116718851145732),(114,999887088878067859),(116,37480722203628425615786028),(125,968391031027835037),(129,119998505593084561080967172),(142,959367336615452819),(143,7464553207366021465375787568341009),(145,1148536115969646727),(155,328067596220701263324939777062726794330152),(159,72845344589573134576918664),(161,14430150857),(163,1080973873006977129),(164,633900262407274876111049449592),(178,8227964015537009361036),(180,4612122917624860639254),(181,138554573168781),(187,549711270910478344306795102350),(197,846815369587415375776894926935),(200,1153061707440185501),(209,936859236700815505),(212,130857387614409),(213,140204712665261),(216,111225344864159681416273961),(222,1315075283132653581),(223,1315079681447600132),(226,127006747828393),(230,810742502202318980),(236,67103463518288104782012566),(237,10847144917140509089798),(238,6004321182859828938078344638955526),(240,5172640916412756172437958048252049),(241,130857387352233),(242,8043721778971679006760),(245,819750800968704134),(246,1035927981531660455),(247,1035923583082487942),(258,1382810917751943420239818947121477196855189545),(260,139652271505436),(261,307041168527758110209454997532),(265,71939646596761015184359593),(268,13577312602189103489072),(270,102266259734690),(272,96725429056282854917668884),(273,61147003104704681136571173945312116802),(276,1153045214363123871),(278,77380587593335930254500013),(279,138003609215111),(284,1067448230181314708),(287,126455917781094),(288,1000352269977598010409483690016),(289,626470506219255790949660500104),(290,1648378493358686247),(291,370272078277624695139476920105880151719942),(293,130870278536229392593764366),(295,557135889458790364289495687303),(296,139104865886328),(300,70126220951332925597876358),(301,72846488539946318512423080),(303,108313439338637),(304,9408965499556786856047),(306,1000352269719158940293994381341),(309,11806208965891655467037),(316,869296994543485073),(317,5192925808548234892227028623745076),(320,123314603042287727034376258),(321,1040449725516660871),(323,77380144848956864553558185),(331,837769598330101906),(336,18481749292610609822986799238991818958502690242443815363543069),(344,9187550532977523703905),(347,105014636109975),(353,846815369587415375776290947159),(356,8523301094991194112132),(363,1396149423549374502),(364,1148557009375518889),(366,77078356169914583492591688),(367,628946084066479763372562038950),(368,77380661420845722727334094),(369,1391958650789205600836678711369659167504576692131602898799091998064669),(371,14905446628856040955950),(378,11806479219254303899693),(380,11363433064927097757716),(381,67102393472023290447011975),(382,1148557008301383839),(384,851279847053607069),(386,103370721647452302326087767),(387,1135012671898681500),(396,9298023808193998979227),(397,1121527164670107874),(398,17047715893),(401,11806479192865621934111),(405,1148557006153965730),(406,77380661434348273728495737),(407,1860034479222349855),(408,1148522920622260386),(409,9445881507353221210272),(410,4868335428674904143269938606809117),(414,591805161882311353947127013526),(418,7464553207365726276925015282130977),(419,1080956828496298056),(425,1040445876622360712),(427,124804368744580),(428,64381867651527906635710611),(429,1002834798742294250698641571846),(430,887298196832829572),(431,896305396087570564),(432,950348591616016516),(433,756685010740740136),(435,2292167330179876211819899431231496),(436,9445872508950462185641),(437,77075699505508196780597405),(438,1459212463857246212),(439,72845455265533977341075592),(442,14295834757),(443,9335097463418471915688),(447,116560446799925),(452,12986944727637813633041),(453,86321663098964),(454,117111143047301),(456,1085494518957596873),(464,8523395679379461947524),(465,1035945575865450695),(466,963883583378350214),(467,1035941177416278150),(468,1035945575462789254),(469,1035945575865442438),(471,111225344855152482161532945),(474,139104932995273),(475,14295474323),(485,14295793821),(487,626448742861052900785783971973),(489,923326993851793540),(491,932334193106534532),(493,986377388634980484),(494,119860593524899),(496,1585320401457225760),(497,1639378441399312428),(504,1135039063399112876),(506,89464680079540369936924708),(509,9408979024652541632632),(510,9408924975959052370079),(521,123709488251039),(529,42540468493656437207782447438632296568),(543,9150670547930928717944),(553,1080987069898621072),(554,140204713124028),(560,1153060609539842216),(562,4169401060404111065105),(575,122608969900183),(584,1153045214363123867),(585,999917325514866823),(586,9445872500153832145056),(590,127558517170309),(597,2515281262251981731506388558430236),(602,140754603188397),(606,105565196853312),(620,1396151622304055327),(621,36573843258872980180303901),(638,9445872513349314060476),(639,1049455825259896980),(648,69517404073944176476626992),(649,13208377720715449131055),(653,1076488417469587590),(654,136904701427878),(655,138553498271797),(656,631419243840446821342454792354),(657,9408884439714182586569),(658,623994323909180582197724250245),(666,8892168410377017901201),(677,1148554810351706214),(678,89464975227449398050234376),(679,116560313131092),(689,299615645498825792032900194333),(692,215421213909605466986906886161),(694,119989097627488584571437060),(695,11363487112520337170452),(696,109963310071862),(697,11806353092076256960529),(701,1639378441399271468),(706,7084369465202650300469),(711,1135039063399170220),(715,633902075796053850299794063534),(716,1648378493358686254),(718,77078356138405333248000157),(719,1126024166355148978),(727,1080995317645164718),(728,1144046262788145326),(729,1144045712428351662),(739,11806353092076257116189),(743,130307766001812),(744,8892402627796626940069),(746,9445881522745309937823),(778,17181909233),(779,14295908553),(783,42706622005485980833861485194713923729),(785,1153061709319626942),(795,118211795820692),(800,141303955292224),(810,1148555905367113890),(811,76470978287233507569860753),(812,1751958533056086060),(813,1787965337157812228),(814,77077212197062438848536726),(815,1823994134176776196),(816,3318039),(817,810739199908823092),(818,7748447747163028619411),(819,6937111509776833450058287080275984),(820,1148555357825917087),(821,11843318661460032880688),(822,227061969379366),(823,131949516423222),(825,17047126137),(828,3318031),(830,3481873),(831,3514641),(832,3547409),(833,17614238568165740544017971682778382365),(834,141304224686176),(835,3318043),(836,3416349),(837,3547421),(838,3547423),(842,3252517),(843,7859159740101682143365),(847,3449129),(848,3481897),(850,3547433),(851,1769972931565568044),(852,109963243364424),(853,1783483730447679532),(854,14499618272979467206722),(855,14905446628856040898589),(856,1842030525603495980),(859,3416373),(861,3547445),(862,11474343214599618478088),(863,67103020796430335752716433),(866,3547447),(867,13577348635934729969705),(868,3350847),(869,900800198816596040),(875,3547457),(876,3219821),(877,109964115779656),(878,3252549),(879,68009715161141307633746065),(880,1013429776952729733),(882,4169450589554852831249),(883,3481929),(884,3514697),(885,127007888842916),(886,14942340130748496445506),(887,3318111),(888,14610298737421724516418),(889,954843394345042004),(890,864771401797632064),(891,1134987379439861884),(892,345764107516461582118808967110381446242440),(893,123709756727494),(894,1139534964834541732),(895,17047691316),(896,123157382897760),(897,20605184100368234344513846969725632540),(898,139647775719556),(899,1080944183911415920),(902,257520848090832965900962103304),(904,29319845686888028388589600),(905,963850593599782998),(907,13245230641827243393032),(908,77380661434360919185678456),(909,3481959),(910,122060489285782),(911,1044962121438535813),(913,819735405523927094),(917,1035908187637710950),(923,3481969),(924,1008926177124515936),(925,59848063818106017361830023),(927,810728206269186100),(929,3449209),(930,12101573059248096878609),(934,657604719426961424),(935,26296534901074886576562205),(937,3416445),(938,1116972980930379896),(939,7859159740101816459411),(941,88512699531280),(942,1134992872366907445),(946,1139543211171717268),(947,1117012568181407864),(957,12987016787980898795549),(962,887309742778802308),(968,9298064316948259307644),(973,4848070369274782622717381442863238),(979,8560307171481238175876),(980,711649014467035166),(983,83021986971678),(990,1153054010859307153),(992,140203907621071),(994,105561438683200),(996,959366237304963204),(998,1062977070576607433),(999,1396163717603188767),(1002,8560307176430450016392),(1004,13577884568688433569833),(1007,72846488539946319787450513),(1009,1148541615004549255),(1010,1148557009174143198),(1012,119861063303365),(1014,1044945627622998087),(1016,1148557009979580604),(1022,136353669611573),(1029,123157449801782),(1037,959359089606967336),(1050,8560239617486827618436),(1051,8486403092793753395252),(1057,584376010710766555386994852008),(1062,67),(1063,1144014365272825887),(1069,139099563647088),(1074,14295834771),(1075,810733703222796349),(1077,207264250781766),(1078,139104395993276),(1079,2150158270771006118245676664365097),(1080,17047134262),(1081,7379517371482253041727),(1082,17114833137),(1083,824257697989820468),(1084,1044949476249731241),(1085,1035945022283628572),(1086,99136086640987943144554504),(1090,1153061709319749822),(1092,911200342696349283335164002352),(1098,4464621008333759127584),(1107,11363487112520941248532),(1115,981902380337037398),(1121,59847953106111429574983815),(1126,1062973770028261549),(1127,140203907670214),(1133,1639378441399410732),(1135,1139543210366369956),(1137,99135754595085519656919108),(1139,64382384164818835114016796),(1146,11806208974138932191261),(1147,1540287703718486089),(1148,139105000063037),(1149,936835043887792261),(1150,108313439240333),(1151,1148536116574019782),(1152,3383639),(1153,140204713017569),(1154,3383607),(1155,1153061708313116883),(1156,140754468946161),(1157,140754468872411),(1158,65892360838755939798630540),(1159,9150202127933975830577),(1160,16846069908),(1161,1153060609539612820),(1162,4300336349791824989207301058510932),(1163,140754603188460),(1164,140202162667679),(1165,4464621025928227135520),(1166,37781330187413863065190431),(1167,98967322140813),(1168,981885336094474395),(1169,8053588008),(1170,140204713124076),(1171,1062948476428419124),(1172,1157562001754161216),(1173,9335052420825128099997),(1174,14295908533),(1175,115460868603988),(1177,111225344855152481020543023),(1178,1540314092601532489),(1179,633902377437109347060507189420),(1180,117112150016197),(1181,8053489704),(1182,14295834805),(1183,140204713124072),(1184,141295566651456),(1185,1139543212446990532),(1186,139104932921569),(1187,1062973770363863209),(1188,4295409704),(1189,29319919505397767626555414),(1190,3579091739247999762464),(1191,8560329705974398525606),(1192,3514721),(1194,279803768797938281253037219872),(1195,1040449725718405270),(1196,1044962122310688903),(1197,117112082899145),(1198,1153061709319864508),(1199,999917328266346631),(1200,11437373174605322436639),(1201,140204712927420),(1202,2629943),(1203,176475777458214),(1204,1148548761762881695),(1205,981897982155915292),(1206,81919253839900),(1207,1062977069704052884),(1208,77078356066364233898000556),(1209,756686656652083240),(1210,1661884893657489481),(1211,1116974629257904180),(1212,140754468872380),(1213,139650124652628),(1214,139647976636468),(1215,1080945831702069300),(1216,262470492037476332793191841836),(1217,7933005284632488460420),(1218,1139548159779283125),(1219,14430150804),(1220,9445872493557030953108),(1221,1441256888481480736),(1222,716158662347915399),(1223,3624304680),(1224,3800421130838347161622),(1225,117111143162004),(1226,954851638131720256),(1227,963858837386477632),(1228,88521222914078),(1229,4464580475937112850464),(1230,61149680729437891025087459930665394217),(1231,3383655),(1232,1139532766213980314),(1233,1153061707440586911),(1234,3579091739247999451158),(1235,3579091736498750619670),(1236,117112082866324),(1237,11806208974137992675345),(1239,127558516768877),(1240,1441240395807162416),(1241,117112082432133),(1242,116560313163828),(1243,11806425149670160670752),(1244,1044959372391325892),(1245,16710549556),(1246,136903425425462),(1247,6936754985170774499476),(1248,11843278096073809510408),(1249,12953346100),(1250,1044959372659728548),(1251,1396163716931960851),(1252,3449161),(1253,1153061709319880926),(1254,9298240004618700030148),(1255,1139514621721690274),(1256,1139538264241840329),(1257,1071983720074371111),(1258,1139514621251829917),(1259,14430150789),(1260,3514711),(1262,127558515990565),(1263,29319919527907518889558048),(1264,12987016787981905764384),(1265,1144053409076641888),(1266,1148548761561579679),(1267,257515709381291302889053274120),(1268,1126026915134218418),(1269,1153045213423935648),(1270,12986944727638283100177),(1272,122060220833927),(1273,1148555359906676799),(1274,1661881594988331040),(1275,279807093712985204193264795680),(1276,1157565308677881968),(1277,141303955292272),(1278,1148538315596882077),(1279,846764701413154949),(1280,139104999669933),(1281,1139538264241578148),(1282,138550545711189),(1283,391851654179504150),(1285,1153061709319880894),(1286,1396220891536605206),(1287,122060220833942),(1288,1044959372659425413),(1289,9408965508355497320607),(1290,138550679355445),(1291,140204713124041),(1292,138551350526005),(1293,14295400581),(1294,1126024165952250003),(1296,98964368916532),(1297,139654688743496),(1298,62870046294216368882516103),(1299,626450254497965287935378170004),(1300,4868332964281059952613237246247048),(1301,1445708812874547232),(1302,279803768798001336046537932822),(1303,138552693194805),(1304,7674566190327676371077),(1305,138552693194873),(1307,116561117970485),(1308,14295400595),(1309,17047388213),(1310,8080520668986331078804),(1311,9297807599670038765609),(1312,871608923411475771952847912968),(1313,8855401035659521876039),(1314,1116972980930379829),(1315,117112082825397),(1317,118211795779765),(1318,139103322226881),(1319,1067447680156934276),(1320,1148541614467629206),(1322,1076480171736342663),(1323,8855256897381701705751),(1324,1148557009375576286),(1325,8855301943827497287845),(1326,9298239956233342033961),(1327,1139516821281816738),(1328,74962182484208473156288614),(1329,475422778704764485921533329460),(1330,77380661380303427791585442),(1331,1396163716931985415),(1332,9297978755151536250903),(1334,851279296895164548),(1335,1144031963700273247),(1336,1139531116677685405),(1337,77078171589914098054824056),(1338,959355790870757508),(1339,13208337187766832390185),(1340,981897982156210240),(1341,65894316409826373513822340),(1342,139652608147660),(1343,1148557008100139198),(1344,138003005079700),(1345,1657386792460812368),(1346,968387732626989206),(1347,279808000370424893023302664236),(1349,9408965504507206557855),(1351,1080973868241920017),(1352,140752589545632),(1353,3088713),(1354,72845418376549429549342860),(1355,140204713058492),(1357,8892375605650314944687),(1358,2109531547609381942350203314241544),(1359,1148548762098712766),(1360,42041724011790269296634747214061912221),(1361,176475777458198),(1362,139104395624569),(1363,3837386676580274069545),(1364,1004420928631373854),(1365,1004420927825969182),(1366,9408663734191356371094),(1367,1148557009912430780),(1368,9408965499558397796542),(1369,8855446076609772716231),(1370,1080983771162443888),(1371,1040453574143320214),(1372,959382182505652371),(1373,981901280825409620),(1374,9408979012006950060225),(1375,7564011834922329342097),(1376,1153061709319905485),(1377,9445881521099196719263),(1378,53198639737299335484866695),(1379,140204444623080),(1380,1144046262788169902),(1381,1396172513696210991),(1382,631422264494694302494345109649),(1383,7674638256168252850309),(1384,140202431144134),(1385,3088737),(1386,9445746397715132653728),(1387,11363464594521126412293),(1388,936861435925414024),(1389,1139543211977121952),(1391,1860043277261791305),(1392,7785431311700773118084),(1393,69521167673658758919274630),(1394,279807698175895011507852148768),(1395,1540282755446136863),(1396,62870636653085369849487496),(1397,13614192579538177277990),(1398,98967321780264),(1400,17047691328),(1401,1148557009912447198),(1402,12986944724889504325663),(1403,132506990731428),(1404,887308094182588581),(1405,136905037242564),(1406,118211795796118),(1407,14295834772),(1408,136905171460193),(1409,14430150852),(1410,227054990180374),(1411,7674633757517434577041),(1412,137454457340082),(1413,17114800369),(1414,122060220784775),(1416,631424986090556572836222460054),(1417,1144053410419032268),(1418,206716307120201),(1419,17181909193),(1420,1139534415481462938),(1421,14295908509),(1422,16846069941),(1423,77380661294709194334920854),(1424,1013429776953188487),(1425,140752589545665),(1426,959382729979379844),(1427,1153054010859307209),(1428,117111478526085),(1429,14698586308),(1430,14430150813),(1431,810742502202318983),(1432,1148557009174118590),(1433,9445746397715132317841),(1434,140202162692255),(1435,72844237712862870622011528),(1436,720658413684662405),(1437,720662262109577349),(1438,1153060607123488916),(1440,4827783005190447967763901656973446),(1441,1153060607123661005),(1442,140754468946093),(1443,67103094659984316997820566),(1444,9445872513896787853474),(1445,9408879933364501004454),(1446,9298059812248247607377),(1448,1153060609002741941),(1449,9445881514501254660255),(1450,9445881516149314142367),(1451,124808865546388),(1452,120410818699412),(1453,1745029),(1454,139104999809212),(1455,139104932995304),(1456,118211594543254),(1457,140204444623049),(1458,9445881522746383933602),(1459,16711589942),(1460,1148557009912316094),(1461,2398355985748178763798),(1462,12986944727638753157151),(1463,11806208975237504303121),(1464,111225344864159682557190192),(1466,11474383756343523115049),(1467,140754200436967),(1468,17181909223),(1469,1080990367828746281),(1471,122060220809351),(1472,11806353092075787255839),(1473,139104932864201),(1475,28253823080),(1476,1860047126223708198),(1477,122060489285767),(1478,140752589553857),(1480,140754602959007),(1481,1139538264241643693),(1482,1540282755446333513),(1483,864795044384989340),(1484,119687567288493311217205314),(1485,2398346975798534316054),(1486,106390084249006641368277023),(1487,11806425149670295044137),(1488,141304223498304),(1489,1076477972109123735),(1490,8707881124070914588813),(1491,963883583378350217),(1492,140203907670182),(1493,1157565308946088000),(1494,1396172513494884393),(1495,8707908162161353261224),(1496,1540287703248461831),(1497,9335137995813507465384),(1498,7859051647112414560389),(1499,1540282755446136851),(1501,60150036978055297937506438),(1502,1319612968828518444),(1503,122060220711071),(1506,633902378470253124222132150429),(1507,131953475919984),(1508,14295474309),(1509,716158662347989127),(1512,1540278906014588947),(1515,1040455772629491847),(1516,9297839136966555172918),(1517,138546787041332),(1518,1116980128896811128),(1520,132506990731460),(1521,17046175796),(1522,5192928284428276713678398606016624),(1523,111225344855152482161532969),(1524,139104932995297),(1526,1134994527406293116),(1527,123151745204276),(1528,981897982156111924),(1530,732891937652792580756763607063),(1531,14905446628856175190060),(1532,1135026966690889852),(1533,1035947774888738918),(1534,188029843726358),(1535,981897982156013608),(1536,1148522919883980959),(1537,59243416400319521383055493),(1538,1540278906215915527),(1539,631424986754742959874925396127),(1540,279800745413397017013308874781),(1541,631425893375307183753488752797),(1542,77078245444448233312239775),(1543,633902377326244210292368334998),(1544,53199193144132843315757192),(1545,6420241645857945133211),(1546,626450254129021398712042291345),(1548,9408848406517640323168),(1549,111225344855152483704897583),(1550,110628149976019908373782583),(1551,1144000073769394261),(1552,111225344837137533896097839),(1553,9150598490336890331256),(1554,9150598493085333971064),(1555,9408956492908697215096),(1556,65894242622850078675615876),(1557,1130507972356915350),(1559,9298240004618699767972),(1560,3023169),(1561,138553498271829),(1562,1661864000788758560),(1564,11806425149670294937632),(1565,1148557008704381135),(1566,12986944719391476154397),(1567,7859218287996551028884),(1568,7859218287996551028893),(1569,9408956494009484279928),(1570,5172633491494854327299237135769750),(1571,139648648274052),(1572,77077802650506481966006431),(1573,31133418915284153847521311),(1574,8855153310744263557232),(1575,1153054010859167904),(1579,837766848812695697),(1580,4169401061503622692881),(1586,16710631476),(1588,6862963503626974257287),(1590,1085498917339742412),(1594,981897982156275784),(1596,16980582641),(1598,139104060399804),(1600,77380661434356521609183406),(1601,140754468946125),(1602,9408843892472384053320),(1603,77077249176143169047486504),(1604,1445712109395959849),(1605,140752589553821),(1606,7084410015749225414812),(1607,111229919670200760267186217),(1608,140204713124071),(1609,29319919473864323226796049),(1611,128452537784660947901095977),(1612,9150242665829321703544)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2601304,get4 s2601304 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2601304 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x235c0ee81b515ed 0x44098adf00c2 0x1bb437886990206 0x36c32888e50afa) (w 0x2bd448d849b0836 0x17bc259832f16da 0x1d2c352833f09ba 0x30f442687411202)) (q (w 0x36e2f8874912a2 0x40e37682650cdd 0x1b5c43a880d11b2 0x246c61e884d0e96) (w 0x106c02f84e70936 0x17c43a4895109d6 0x18442fc8c6c830b 0x2be41bc825b0ba2))) (q (q (w 0x13ec57b85030576 0x2b7c42588d70a86 0x15f4376881304ca 0x106c0c2865111ca) (w 0x139c275849b0832 0xcfc26e802b0bde 0x1d043a586d700be 0x1d244a88c3d109a)) (q (w 0x25cc17141858be2 0x164450987f70bce 0x20343cf84290446 0x1d0402f801f0c06) (w 0x1d244a8874b0dae 0x21342f887470e6e 0x40a0eec8750bee 0x21d40ee82050fb2)))) (q (q (q (w 0x1b5c02f801f0c06 0x21343a387370e96 0x17c43a48951187a 0x61425784b1095a) (w 0x7762f38a208207 0x1bb4132884b0576 0x194440988e50b6a 0x61425884af0206)) (q (w 0x137401585ef0c06 0x1d2c36b805f067e 0x1d244a88c3d109a 0x137401580db0be2) (w 0x126c27340db80be 0x3a44994103895e 0xbcc17486b1030b 0x2254140841d069a))) (q (q (w 0x1cdc3a586d704e2 0x25441f084eb0e8e 0x22720f9c5f10e92 0x180c0f988970c5a) (w 0x17c43a489510206 0x9942b841f39126 0x1dec2b186ed103a 0x12c444e862d112e)) (q (w 0x36c3ff889303e6 0x1d2c36b84dd0056 0x1d244a88103109a 0x1c1a06dc05f0be2) (w 0x1fc038874d085e 0x11dc2ac83810782 0xdd430b893d106a 0x1d0448084eb0832))))) (q (q (q (q (w 0x21941b9874912a2 0x18b449e8bc683e7 0x7de06d84dd0056 0x6d406b856f12f9) (w 0xcfc32888df0eca 0x75c125425b86e6 0x1abc5fb8a8704d2 0x90404d82f305d2)) (q (w 0x301c40387f71762 0x79433b83c70a8e 0x1bb4356807f0326 0x1b5c404879f0ebe) (w 0x614357409b909a 0x2254376834d05e6 0x47c04d87d904e2 0x17dc31681f70ef6))) (q (q (w 0x12b425884b304b6 0x36c1b98b2b03e6 0x17bc00f86030206 0x1b5c02f84dd0056) (w 0x1d04480874b0d76 0x1d1c39b874912a2 0x16204dc84d0be2 0x2ad403480a303d2)) (q (w 0x2434042808d0e0e 0x6740798a57143a 0x79c383405981fa 0x2a4099852111f6) (w 0x195c30f820d042e 0x234407e84fb00b2 0x11dc47b84790702 0x106c38187710916)))) (q (q (q (w 0x13ac1f084190856 0x7c239860309ce 0x1d244a887411202 0x1f9c44b85f7109a) (w 0x18b43c980f311b2 0x23ec626817480b3 0x1dc432b8339014a 0x3943f384190856)) (q (w 0x2a2c46840db831a 0xec43b883850cae 0x12ac52083e500c6 0x12cc3da80db09da) (w 0x16425684b1095e 0x1f9c46c879301e6 0x17dc3168897101a 0x1374015801f0c06))) (q (q (w 0x17c43a489510dd2 0x2a8202cc09b109a 0x6742a1815d0116 0x1ddc46b8bb301e6) (w 0x212c43887990fe6 0x1f7a06dc57d065e 0x235c07986570a86 0x1e643f987bb0eee)) (q (w 0x23dc06d81858afa 0x194404d89010856 0x137401585ef067e 0x13ac20c805f0e82) (w 0x8242f8874912a2 0x1c1206dc0590136 0x29456780c300d2 0x10ac3bb865704fa)))))) (q (q (q (q (q (w 0x75e0c687f30832 0x1ddc1c2843b0309 0xf9453e80630762 0x13b425583df1482) (w 0x24ac07980e503ae 0x22743cc88e5031a 0x12bc259881314de 0x194406d84ad0962)) (q (w 0x7c239860300b2 0xcfc26e802b0bde 0x1d244a886e900be 0x16604d884d0be2) (w 0x197c28781b903e9 0xaec40e82e706b6 0x21340af80ff10e6 0x10e12480431126))) (q (q (w 0x4d464280a702ed 0x31d402187ab0eae 0x15d42c380fd0b72 0x18440ac847908ee) (w 0xd34172848b063e 0x225438180f3033a 0x224c3c3876904e2 0xf8448d841d0ffe)) (q (w 0x7c30184e709d6 0x24043a586a50dae 0x47c04d884d0e82 0xcfc2da86510bee) (w 0x16426e802b0bde 0x1d1c39b874912a2 0x201a021c05f0be2 0xe1407986571516)))) (q (q (q (w 0x1efc3be875f0f3e 0xfa41f28be70762 0x15ac11140db8bee 0x10a427680db0956) (w 0x36e426801f0c06 0x3fe0ba81110d95 0xb9419c80a50d2e 0x225407980e50cae)) (q (w 0x1f4c3c387690f56 0x12cc3ad80db0ffe 0x10c25684b1095e 0x16d432885f7023e) (w 0x137401585ef00b2 0x2544374805f067e 0x17c43a387370e92 0x63462040438136))) (q (q (w 0x1ed43f3879300b3 0x1de460382d481b7 0x11c441a80f30a8e 0xdcc1ba8617127a) (w 0x36c08f81778eb6 0x12cc10485f70c5a 0x10c1d681f3095a 0x137401585ef0136)) (q (w 0x1d1c39b805f067e 0x2a2c51340438be2 0x2ecc47b88068137 0x240413e81370626) (w 0x30fc3ff85f10e82 0x3cc32b80a502f2 0x1e7c0c3877d0f7e 0x10c0c4875f0302))))) (q (q (q (q (w 0x1cc592413780be 0x9343f48a2908de 0x148433484cf03ce 0xe1440384fb1516) (w 0x19442fb886b0702 0x83410b80a5026e 0x3cc61f86570ffe 0x1efc3be879f0ebe)) (q (w 0xcfc26e802b0bde 0x61c0c081790be2 0x4de02f80430312 0x14a20ebcb950955) (w 0x172432b86f904aa 0x1ddc46b85cd0b86 0x3cc31681850fe6 0x1e6423c80fd0f76))) (q (q (w 0xeec1c0838500b6 0x138c0eb83e50762 0x240400f84730c06 0x5e43a489510dd2) (w 0x21340c481870302 0x18b4472805f0086 0x17c43a084dd0056 0x10641c2818483cb)) (q (w 0x60448081e508ee 0x17c0218189030e 0x1d0426e802b0c5a 0x10ec53e41e58be2) (w 0x6160c28777088e 0x24040f2848b11ee 0x61c0c085f10e82 0x18b402f80430312)))) (q (q (q (w 0x18b444e84dd0056 0x520f2c4dd0056 0x1d644ad80710486 0x3cc2ee8357039a) (w 0x2cac28180f701ea 0x21942ac88df0eca 0x61c2be81e506e6 0x79602f80430312)) (q (w 0x28a409980730e0d 0x19a40f3824d0c3e 0x11e427d852101fa 0x21ac1c08a4311a2) (w 0x195c1068217014a 0x1ed43b885f701e6 0x194406d87930fce 0xac2f7847303ca))) (q (q (w 0x1d04480833f09ba 0x6240c381810be2 0xca206dc05f0086 0x236c103822717ea) (w 0x1c9c39786d90d92 0x92423c88f70b32 0xd140eb8349079a 0x2dc42718be707d2)) (q (w 0x60400f86030852 0x75e138884d030e 0x6c26b83050029 0x21941ba81771656) (w 0x1de43c3875906e6 0x1aa20f2c5f70bde 0x15d40f3c6110626 0x1cdc36381d717ce))))))) (q (q (q (q (q (q (w 0x24043a489510e8e 0x1d2c36b86a50e82 0x321407f41f38be2 0x79c30485870eae) (w 0xce40f9841911f6 0x1eac3b48657014a 0x6240c081790fa6 0x16d432885f703ae)) (q (w 0x1b1c2f784dd067e 0x1d244a887470e6e 0x1b5c35287411202 0x2bfc07985f10e96) (w 0x61c0c081e501e6 0x19442fb81d70312 0xac2f7833f0b6a 0x4dc06d86c709ba))) (q (q (w 0x25443a387370086 0x1a943a089010e92 0x17c2f8874b0dae 0x2d5c2e4850281b7) (w 0xec402d83650186 0xe14052827d0772 0x24ac07981850cae 0x8243cc87f30eee)) (q (w 0x11cc316857d14de 0x73c50640ff895a 0x1e3c27d852b0c52 0x1e041c08475070a) (w 0x16441f38a130762 0x1e4c0d88be7040a 0x1d2c362877d0ef2 0x1d1c39b87490dd2)))) (q (q (q (w 0x12bc25884ad0be2 0x5d449a8806826f 0x195c05283391516 0x17dc3df879f0ebe) (w 0x24d446841d781e6 0x29419c8a8b02ea 0x1f9c3da87710cae 0x16444f941e58bee)) (q (w 0x9c40d883450692 0x4dc07981d703ca 0x1d2c36b801f0c06 0x1d1c39b87411202) (w 0x3fc32885f7095a 0x61c0c480db09c2 0x1ba402181790302 0x17c19f85f10e92))) (q (q (w 0x4de26e802b0bde 0xcfc2f781770f0d 0x302c5d741d78bee 0x2a2c30885670626) (w 0x195c2c88575041a 0x1eac3b481b117ce 0x5dc3ff88970fa6 0x17dc09b81d701e6)) (q (w 0xac2f780ff0ca2 0x1d24374833f09ba 0x5e42f887470e6e 0x17c0c481870302) (w 0x10c06d84e1095a 0x13ec3e6889c8087 0x15f440980e10a82 0x10c036852d0c5a))))) (q (q (q (q (w 0x9ea021c4dd0056 0x17e2f3864510ea 0x1b6162891b178d 0x36e0798b071829) (w 0x2522070c2c71061 0x62c3bc40ff83e2 0x20e209bc7ab0f3a 0xafc3e387811882)) (q (w 0x62e163882a82ef 0x1f4c3b480db0f0d 0x79616387a083af 0x1f9c44b897f187d) (w 0x7ce163881c83cf 0x7cc16182c70f85 0x1abc1928c3883ef 0x209c102c6ed0482))) (q (q (w 0x79c20e81f701ee 0x1d820f3c84d003e 0x64c0c5842f058e 0x10c08181e503ce) (w 0x20e20f3c3e109d6 0x17c03641f7857e 0x246c301832f0f8a 0x1b6322828680bf)) (q (w 0x62a103c2c71549 0x10c48d82070bce 0x12f41668042840f 0x61c111c043058e) (w 0x612103c2070487 0x2394381848b15be 0x213400f860310ea 0x1d0402f83e1040e)))) (q (q (q (w 0x139c275842b0836 0x6162f8874912a2 0x1e4c3b880db0f69 0x10ac42d875b030a) (w 0x13ac48d805f0832 0x1d244a887410086 0x2b9a02fc2070be2 0xb1c3bf40db9202)) (q (w 0x20dc0f08830830b 0xb1c3e187a10ec2 0x179c4b6886b030a 0x17c06d82230312) (w 0x1d04021801f040e 0x263a02fc3ad0be2 0x36e02185e703e2 0xdcc43c405f80be))) (q (q (w 0x156c2be806d10a2 0x81e2b083c680db 0x9261a3889706e6 0x1d0448086db0ccd) (w 0x1d244a884eb0832 0x81a125c05f0be2 0x92a103c3730102 0x17c0368249085e)) (q (w 0x25442758419040e 0x1b602185f10e92 0x79a124c8751139 0x1b419782490bce) (w 0x10c2758419040e 0x1d04480874b0dae 0x17c2f8874912a2 0x81c124406d8486)))))) (q (q (q (q (q (w 0x2b9c3d541e78086 0x2a3c3b4819d03ae 0x1064103878703ce 0x8220f3c04309d6) (w 0x82602f806d10ea 0x1104595843512d5 0x1e1c3ac8373040e 0x4440ef873a8487)) (q (w 0x100c04280e507ae 0x9dc51480bb080a 0x1da403e8657014a 0x3cc57f87d303ae) (w 0xb3447381890486 0x5e41048ae7026e 0x10c26e806d03ce 0x1d244a887411202))) (q (q (w 0x7da036c05f0be2 0x10c2758419040e 0x17c2f8874912a2 0x5dc09b41d780da) (w 0x5e407f8181030e 0x240402f806d03ae 0x17e02185f10e82 0x1b616382cd102d)) (q (w 0xa8207fc1010ad9 0x17c209bc429187a 0x21d4418417795a6 0x78441b41d7858e) (w 0x61416387c30ec2 0x25b425583e50762 0x213400f8603026e 0x2a0c27685f7075a)))) (q (q (q (w 0x1cdc374818b023e 0x1d244a881e50e8e 0x17c43a586d703ae 0x12bc25985e700da) (w 0x17dc021805f0962 0x77e214818a826f 0x75c0ef813701c1 0x4de06d80430bce)) (q (w 0x1a0ebc5e7131d 0x8c032867117a2 0xe145d883b10772 0x7844124007909a) (w 0x61416387c30ec2 0x1d2448086e9000e 0x6244b685f10e82 0x179c03681e5030e))) (q (q (w 0x12cc02181f1003e 0x1e02f813709c2 0x1c011c5e701c1 0x10c0f881d70086) (w 0xd2c18f8884800f 0x1963168a9705ca 0x812036c2c7104d 0x31043bf41378ef6)) (q (w 0x1d6c0c2c2c70f86 0x62c08f806d026e 0x10c03281e503e6 0x12bc25884ad109a) (w 0x17dc003805f0966 0x1d244a8874b0dae 0x88c2f887470e6e 0x6140f940658bce))))) (q (q (q (q (w 0x1940bc81e5030e 0x12cc02182230bce 0x10c011800700be 0x18b45e2400781b6) (w 0x17e04f87048047 0xf0a032c5611389 0x20443283730592 0x180c0ee406d8e3e)) (q (w 0x8fa040c0070a5e 0x1b206dc04305b2 0x20720c2c6eb035a 0x1f0c415806d0a76) (w 0x20406d823f0bce 0x19cc003852d0086 0x1c1638042800f 0x10e1978740800f))) (q (q (w 0xaa036c00f06c1 0x2a92040c0070d0a 0x36e040864316a2 0x210a0c5c0070e01) (w 0xe1453b41d7919a 0x1d044cf800717de 0x223c0c582990be2 0x51c00388c1100a)) (q (w 0x12b447b41dd81b6 0x7860d384f503bf 0x7820f2c32d1579 0x1aa42f887411202) (w 0x25c453c41e1828e 0x258c25a8587126e 0x7ce43181e79206 0x77406d823f03c2)))) (q (q (q (w 0x26120f0c0071742 0x7cc0f081dd163a 0x7860038ba103ba 0x161c49b897117fd) (w 0x7ce4818963096a 0x23b4481858717c9 0xb944d841f7867e 0x9c42fb8963133a)) (q (w 0x26745a18b128413 0x1e62111ca9109f2 0x20c4111819f066a 0x1d2c36b81f70412) (w 0x2bb42f887470e6e 0x36c0ee81e1028e 0xcfc0f988128487 0xb944d8822283e7))) (q (q (w 0x1b5c07b8b3d0412 0x9c43a387370e96 0x90c2f881f303ee 0x7840ee80db028e) (w 0x140c2ee846883e7 0x2f9c1d8857506ca 0x12b40d284f283ef 0x106421688f70eee)) (q (w 0x24041c288ed03ee 0x1cdc3a486e90e82 0x20d20fbc5f10e8e 0x7dc409420981ea) (w 0x18bc44e862f028e 0x17bc06d856703e6 0x8fc0f9c1e103ba 0xc4c127815883ef)))))))) (q (q (q (q (q (q (q (w 0x2f40618097051a 0x28c03481a50872 0x1fa43a287c90ede 0xd941bc837d1726) (w 0x24b423885dd08b2 0x17bc2b381f701ee 0x1f8440381e1067e 0x17c43a486e911a2)) (q (w 0x51c0ee81f31122 0x24f438040db81b6 0x1c06f41dd800e 0x7760ee80da81bf) (w 0x79a0f0c45913f9 0x29b430841e583ca 0xe4c00a85870dfa 0x1cfc0388b210782))) (q (q (w 0xdcc5958375127a 0x185c22d85dd0bb2 0x48415c41e78bce 0x36c0f381dc8243) (w 0x25c43f4847081b7 0x16244b1862f126e 0x5453d41dd9206 0x24dc4b880e701ea)) (q (w 0x161c4b1862f03ba 0x208a0eec9030b12 0x1c06d85e7058e 0x2e840f28be283cf) (w 0x7ce2f381e7000e 0x7cc19f81dd01c1 0x36e06d81e70bce 0xa8a070c1e90241)))) (q (q (q (w 0x79e30881218a02 0x34c1b0811102d9 0x1bf423781cb08b6 0x5e426787390fd2) (w 0xce43348a8b0152 0xb9418189cf069e 0x62c3ee84fb08e6 0x37c2f8874b0dae)) (q (w 0x1c44788050a82 0x31220b6c0db0bee 0x16e42c88c191516 0x18442ba85870b12) (w 0x17dc3e787b102da 0x204462865104e2 0xac3ee80db0bde 0x1cdc3a586c5067e))) (q (q (w 0x150406f85f10e8e 0x514003888f100a 0x5b600386848103 0x1f3c3d88c190135) (w 0x16fc216876d033a 0x18442ba85870b12 0x231432882710bee 0x2043c6831302da)) (q (w 0x1b1419f87dd0bde 0x17c43a387370e96 0x202c402854101be 0x36c015888f0316) (w 0xae0c580f7000e 0xae01582c70315 0x1c4f18bab03c9 0x1404308408181b6))))) (q (q (q (q (w 0x29e45eb89cf14c6 0x1f2c1bc837d0dea 0x17642ef845b08b2 0x3dc49682c508e2) (w 0x20414c84fb0c06 0x1422040c0db0056 0x7744f1409b86fa 0x273a003c0db000e)) (q (w 0x79c3f9835d17ae 0x116c22c837d0fd2 0x77423885d90bbe 0xcfc27d80f7125a) (w 0x26e0e5809a81bf 0x20419f80df000d 0xdda003c02b01b6 0x1c06d8547030a))) (q (q (w 0x18f4322885e800f 0xe542aa85268057 0x36e22b84808103 0x11a206fc7e91605) (w 0x16d44fd416d8fd2 0x30243dc41858bd6 0x21843cb89fb117a 0x20c20c5c8491022)) (q (w 0x186c58041e58c6a 0x20840ea8a0f104a 0x1f3c15480fd103e 0x208c41882ab0bd2) (w 0x23d4366890503ca 0x198a0f3c2f7064e 0x2bec1b9881d13c2 0x73c0ea8575104a)))) (q (q (q (w 0x1d4c4a882a90c0e 0x1b3436786d5120a 0x7ce2f4881f0696 0xa9c4128bfd0a39) (w 0x7d20e7c1cf03aa 0xdcc0da881d0a7e 0x7de27d8afb0a0a 0x14cc0fc802103e9)) (q (w 0x271c32f81f7104a 0x15d42bc8bf7039e 0x1d4c34f8a670c0e 0x1b3c36889051202) (w 0x2084138834f0d9a 0x20c43198b351056 0x21342f4881f03e6 0xb4440b88270be6))) (q (q (w 0x1e844dd82d30fea 0xbdc0c384a70596 0xb4c3fa89bb03ce 0x73e16582d1102e) (w 0x20bc0e781e51045 0x23ca0f3c2cb0efe 0x79c2f588c90c6a 0x7de2f5881083e7)) (q (w 0x826238820908d1 0x88e2638b4709e5 0x226c11fc53f16e1 0x235458080490b22) (w 0x1b4c4828737175a 0x9c419388f50d9a 0x1e5c4fd87b90316 0x28543ae85eb1022)))))) (q (q (q (q (q (w 0x7cc16982c103ce 0x134c1d3404985a2 0x4f20c5c483090a 0x58c06782db02a6) (w 0x242c22840cf8c1e 0x4f630b83d507b2 0x17e458c80cf0e39 0x116409e40cf89ea)) (q (w 0x11420f3c8ab027b 0x33c45d42438162 0x13c40f3801f019f 0x90a124c4f50332) (w 0x92e2fc83d507b2 0x92a127cc310b75 0x6642788249162e 0xef40e2424989ea))) (q (q (w 0x164445188010426 0x16ec296852f0a7a 0x1d0c39b83030be2 0x179c36886d3103e) (w 0x183c5a282e5069e 0x182c2ba88a90832 0x90c22488a904ea 0x7c00388530ed6)) (q (w 0x7162fc83d507b2 0x227c58c81630e39 0x66c0cc8249038a 0x58e27884f502f2) (w 0x4f40b185e50491 0x58e27a84f10332 0xf541ec81a50485 0x66e27a84f10bf2)))) (q (q (q (w 0x179400f8b17019d 0xf541ec81a50486 0x33e27884f50bf2 0x716429800710a9) (w 0x183c1a8892f062d 0x325a109c5f9168a 0xd3c40086d30a7a 0xc5c13a8243858e)) (q (w 0x1dac0bc835110a6 0x30c45f3424985ca 0x54c12482128497 0x106427a849705b6) (w 0x33c225813d1152 0x13c40cd8449168a 0x17e430585750c1e 0x20040f188a282a7))) (q (q (w 0x14f4297883b1592 0x323426d874f110a 0x1e24454881f172e 0x67c4ca82750486) (w 0x2c5c44f81e7149a 0xb942ba815308ba 0x17e4307860b168a 0x106427a817909ba)) (q (w 0x22a40b187ad0ed6 0x66c224844b027a 0x153a067c0cf09e2 0x208209ec83b0576) (w 0x1bca0a9c81f003e 0x1d520b1c007003e 0xbc04a419b8bca 0x2b52017c15b02b2))))) (q (q (q (q (w 0x7c55d41e3897e 0x177429541e7916e 0x541d342138902 0x179441642438806) (w 0x207c16887fc8493 0x96c12485ed04b7 0x2c0a134c46305a2 0x5400c83dd06ba)) (q (w 0x9ee22286e11576 0x96c56d8b4308a1 0x13d454884b904f6 0x69c3238269171a) (w 0x9a625f8b3284b7 0x33a12dc2c504b5 0x179455d427b8972 0x1d9c1ae846904fb))) (q (q (w 0x641ee836105a2 0x9ec4f5800f002a 0x191c0d3825b03c6 0x96e2f6873e83c7) (w 0x23ba140c53111c5 0x17dc32842878bd6 0x20b2150c6130c22 0x1fc40e42b998ca)) (q (w 0x15c5d442c38ec2 0xd842404057919e 0x19245bc42c986be 0x1bcc07d801a859b) (w 0x20ea07dc49f094e 0x141a16cc83d003e 0xbc41a442db8a8a 0x14cc575823e85c7)))) (q (q (q (w 0xc0e1c28a2c85cf 0xc1600f80071141 0xc2626884cb17e1 0xc2e410800702a5) (w 0x163a194c5570f4d 0x24fc283850506e2 0x15740d981ad041e 0xcd63f9832d96c6)) (q (w 0x30ba1a2c5eb0fdd 0x6b410786030a8a 0x32443f743478366 0xd463f0854b068e) (w 0x2bcc1aac51b090d 0xd6e49f84d5022a 0xd6c19d85571901 0x86c10a893f0c56))) (q (q (w 0x143400982c1066a 0x2e7c3f3421b86a2 0x136448286cd0aae 0x188219dc2f1064e) (w 0x246426a85d906aa 0x17cc19d879d0f5e 0x1cfc169836308e6 0x3416087230596)) (q (w 0xfc219dc0170026 0xcec2838505158e 0xd440ea821b0fde 0xb4c16083630e46) (w 0x1bd40d981ad041e 0xcd4009800d002e 0x86e1608722841f 0xd12107c20f0fe5))))))) (q (q (q (q (q (q (w 0x6b42ab85050afa 0x1fac165873f0366 0x6b600b800d0026 0xb8c3f781df15e5) (w 0x1b2c1c285170b22 0x1c6c4ec86cd065a 0x2eb436086c3120a 0x1cfc382820f0fb6)) (q (w 0x14cc0ea87eb0596 0x3400b86f504e2 0x77e0d687e70026 0xc7c1a2862b1901) (w 0x14340d6821503be 0x1fac165873f0e0a 0x77e009800d002e 0x1fac0ef82d30f7d))) (q (q (w 0x3400987eb0436 0x24fc16f41df802e 0xd1c3f785450a3a 0x1fac0d681df0fc2) (w 0x6b610a81b3035e 0x1fba0d7c2ab0e45 0x1f920b1c1630bc6 0x4c0b141b38982)) (q (w 0x58e0d6800d002e 0x1bcc2f380d10f85 0x4c00680170e26 0x103c20a800483bf) (w 0x17940ef400582ea 0x29120b1c1ad02c6 0x4c006801705a2 0x100c1d341ad82c6)))) (q (q (q (w 0x58c0d689c283bf 0x83e61a8b70835b 0x8563138b310ca5 0xb8210dc4c1141d) (w 0x6b416442ab8bfa 0xb2626082c885bf 0xb7e16f84c10e09 0x6b41b0835f0909)) (q (w 0xb7c39c81810f5e 0x6b41e983d707b6 0x135424442df88e6 0xb22196c7a90f5e) (w 0x46c0d742c9835a 0x1d2c24486c501fa 0x1d5448d8b15095a 0x6b41b0835f05a6))) (q (q (w 0xb7c1a6827106c6 0xf4c1eb82c90e72 0x24fa19ac1ad07b6 0xcd463a819b0aca) (w 0xb7c1a6827106c6 0x6b41ed83d307ae 0x6c177873e866b 0xcd43798b2d1496)) (q (w 0x6b416f834b06ba 0x3f415981ae866b 0xd7c1ab85e1090a 0x24142fb81ad06c2) (w 0xf0a159c3350d9a 0x1cac4e2808103fe 0x14f42978c7506c6 0xd5c2f88b150a5a))))) (q (q (q (q (w 0xf5c1af835d07b6 0x1212040c1ad07a6 0x6b41b0835f0236 0x1b3448281ae83ff) (w 0x6be07e82f10696 0x3c40ce812f02b1 0xbdc346896b02c2 0x277c3d4871505ca)) (q (w 0x12b426a80fd09ce 0x1ce407d8481090a 0x3ec232874d0dee 0xb7c1b0835f06ba) (w 0xacc37b82c90e72 0x6b41e983db07ae 0x46c0d7848481f7 0xd7c07d873f090a))) (q (q (w 0xacc37b82df06c2 0x45424440fb835a 0xc9c196411b89aa 0xd841af81ff0e46) (w 0x1c1407d81ad08e6 0x3ec1688a7881f7 0x6b41e983db07ae 0x31d40d1874c81f7)) (q (w 0xf6c20c8429085e 0xf4c1eb835f06ba 0x3ec0cd412f835a 0x11c41c5896a82b3) (w 0x1d244a884eb02fa 0x1ea4256835d0102 0x4bc07d875509aa 0xf5c38284c10e72)))) (q (q (q (w 0x1bcc0d683db07a6 0x17a437b408182b2 0xd7c040848081f7 0x291a040c1ad06c2) (w 0x4be0d6835d06c2 0x4bc37981e701f5 0xf6c1e983d70102 0x26fa040c25b035a)) (q (w 0x3ee11c85090462 0x20437981ad14e9 0x131c0cb80aa8103 0x56625c8b7e825f) (w 0x58600f85e911dd 0x22aa0d1c5fd0b3d 0x14fc47441af82c2 0x33e31780ce83ff))) (q (q (w 0x96e1df89b91399 0xd3a159c1891355 0x1bb2164c26f02fe 0x8d42cb42df8962) (w 0x23c2196c20d0456 0xe41c643358dfe 0xcee1b988348073 0x2ea196c5570659)) (q (w 0x27ea1a2c0c50812 0xcec4d443478bd6 0x42219dc89d1446 0x32428a8041070a) (w 0x184c4794041853a 0x13fc2fa40c985e2 0x17ac479860d0bb2 0x3240da829d01ae)))))) (q (q (q (q (q (w 0xa640e682350462 0xfd2064c2d110c6 0xcb4476810984e2 0x75406486b90d42) (w 0x204c0da8b7911ae 0xa640e682d110c6 0x10406b833a8193 0x204c0ea8299053a)) (q (w 0x3cc0c6815c8083 0x198402082ef0f32 0xab426c8bf70f76 0x1adc482899f0552) (w 0x14cc0fa869d0d36 0x218c47288ed04e2 0x17a020c81303aa 0x64c09680bb01ce))) (q (q (w 0x1060c2804080bf 0x2e9c196c4cd0e39 0x256419e82590fd2 0x4ae1b984fb0256) (w 0xb0419e81850b61 0x1cdc11f8346830b 0x1e6417782b30da6 0x1ddc1378185031a)) (q (w 0x218c409812b00be 0x2c042c885f30582 0x83a02fc373113a 0x27ec095c2710a7e) (w 0x6160c0884f0bd6 0x6143dd8c4700bd 0x2bec2c88373113a 0x32402088d71602)))) (q (q (q (w 0x8ac11a82310466 0x6d40e6820d043e 0xb4443188130532 0xaca020c2c11096) (w 0x281a02fc42b1456 0x1020c2c1d5070a 0xe406440418072 0xc7402088cb0c7e)) (q (w 0x106160884a8073 0x102064c27105c5 0x23c416988f10072 0x12c420d894a8073) (w 0x22bc01c8334841f 0xe42f3897c8073 0x8ac4c388ae8457 0xcd62f188f28457))) (q (q (w 0xcee2068411090d 0x2ae2029c05304b1 0x1c19a433d88b6 0xe4457822b117e) (w 0x3960c680e48073 0x55e0ab831902b9 0x8ae17b8183069d 0xc6621b864909e1)) (q (w 0x1fa216dc4fb05b5 0x3cc3cc4335899a 0xbbc58d8798868f 0xd561be8c0286a3) (w 0x3b622d80ed08d5 0xeaa1adc4fb0635 0xd4e004807b06a6 0xb0a1b1c17f16dd))))) (q (q (q (q (w 0xde423843778312 0xbac5de81be8717 0x181c01082251596 0x1a943a981f903ea) (w 0x2f9c39e87330d8a 0x89629981d504e2 0x6fc34985130cb1 0x267c0fc81f50042)) (q (w 0x9c439e87310d4a 0x2fc21c6c53303aa 0xaba1d5c4450872 0x5fc1a0809d007e) (w 0x241433f80b70166 0x20c0fa869b0d46 0xd04123403f837e 0x241433f8bad064e))) (q (q (w 0x7e4000869b0d46 0xeac3b08063007e 0x19d43498b17103a 0x122c35386590cee) (w 0x6c454385930b2a 0x209c40c82eb071a 0x106429981d504e2 0x1e842c88b528003)) (q (w 0xd2416481b1063e 0x1a8435286d30e7a 0xfe138806303f2 0x1d841d584bb09e9) (w 0x20c458b881d007e 0x8942bb85790002 0x7540a288270832 0x322c5bc88250a66)))) (q (q (q (w 0x60cf82c1102a 0x1a4c3028c1b0cb1 0xbac43381bf0002 0x7d41a482f50042) (w 0x1a8439b86cd03f2 0x75441386c1120a 0x2de441282c1102a 0xb4c3fa82710a5a)) (q (w 0xb82000c5571056 0x1764483851b073a 0x3f42608483090e 0x44b082af1042) (w 0xb4c3fa81d5064e 0x2de441282c1102a 0xaaa000c55d0aae 0x2e443d0403f87b2))) (q (q (w 0x17bc15c88310002 0x20e2f782b88003 0x20bc0a981dd1061 0x2ce0008083067e) (w 0x20bc5f88587124d 0x494201848682ff 0x6fe25f8a9109e2 0x6ce19d81b31061)) (q (w 0x1d8415780630d79 0x4943d08269064e 0x5fc0d980fd022a 0x20c13880b304f6) (w 0x20ac40e8001105e 0x17bc29685570aba 0x205416987f503aa 0x17d45bc88250582))))))))) (q (q (q (q (q (q (q (q (w 0x3bc096400183ca 0x464087873e8167 0x14c02a873e81df 0x2e8a02ac5dd08b6) (w 0x13ec02a80531352 0x21dc0778b010a8a 0x15616980011046 0xdd41d2417f9366)) (q (w 0x115c02982b1081a 0x208c160817f0bba 0x15400482d30002 0x175450540558a8a) (w 0xb9c62585910f42 0x20dc0ea82710852 0x208c2ae893b103a 0x1f0c2f78001127e))) (q (q (w 0x20bc3158b79104a 0x188c265816c82ff 0x115c417862b16d2 0xd342ba824a8367) (w 0x2e4214818112ba 0x2cd459688230f42 0x205c13880010582 0x20740d9831f0656)) (q (w 0x157c2ae882b0fea 0x14b43e185570a8a 0x6ce417862b0bea 0x2084510817f0105) (w 0xb0440a40838366 0xb4c3fa40838106 0x2bcc12e8b4882ff 0x1f0c2c3830916d2)))) (q (q (q (w 0x20c0a9862b0bee 0x20e2f78927105e 0x20c2077c9d701dd 0x185441540838106) (w 0x6ce2f1882e82a7 0x20b20eec5e90105 0x2c2c41541e585a2 0x8964da808283eb)) (q (w 0x6ca123c4d30669 0x4d40aa41b38616 0x92e2bf8be082ab 0x9a65688b8b074d) (w 0xe920bbc17709d9 0x23fa155c8cf00ae 0xabe2038403120e 0x2f82158c1150e39))) (q (q (w 0x18c45b242b98b02 0xbae03d8ae08593 0xbd62d084d114b1 0x5b211bc237012d) (w 0x115c24184cb16c2 0x20c2077c83101de 0x32c1af43099616 0x32e06d89f1141e)) (q (w 0x272a06dc62d1581 0x17dc3128b4904ba 0xdc065898684bb 0x68427940cb88ae) (w 0xcd6316825c8617 0x24e47e83cb0125 0x2fc061819d012d 0x2fe1698810812f))))) (q (q (q (q (w 0xd0608b810d0de5 0xfda1afc5410be1 0x1f3c5ed4375974a 0x2ac21c6c6cd120a) (w 0x22f21cec3a50816 0x20438343ab8e9e 0x72418882a28103 0x169c0d18014877b)) (q (w 0xefe2f288008347 0x22f21e2c5e510a5 0x17ac44d43c98bd6 0xf4e2f588ea879b) (w 0x51c40781ff1131 0x22ac00f88ba828f 0xf6e2f688aa83ff 0x7a60f4839f1695))) (q (q (w 0xe7e07380f507ad 0x73215cc3730571 0x15141ad435386a6 0xf5e0e482a286b7) (w 0x5821eec62f04b9 0x18cc5bb41618bca 0x33e25d80ce87d3 0x27fa158c4cd0561)) (q (w 0x66436f43f1833a 0xfd631f89128333 0x5621fbc63f09f9 0x1344157415988ba) (w 0x1626b8004855f 0x303a1aac0f906a9 0x17dc5ae4401835a 0x83e1c1820e8813)))) (q (q (q (w 0x17a205c18f1229 0x2e4183405f8312 0x4de0c381368173 0xc1e408853d11d5) (w 0x247c0ab823102b9 0x5ac11c81568823 0x10de47e8156884b 0x2992125c3710495)) (q (w 0x3c04043318662 0x226c2a088108883 0x117631c89a28897 0x2352232c4c107b9) (w 0x151c4a744778bd6 0x13045bf447989f6 0x122e0c18b6e890b 0x228a24bc4c309e9))) (q (q (w 0xe9a25ec01f000e 0x13c41178481087a 0x141a261c5d907a2 0x275430844cd96ae) (w 0x2044003880089b7 0x313c2488bf889c3 0x65c31c817116aa 0x6340ec44918992)) (q (w 0xb2c04144e3899e 0x13d426488f289cf 0x115c1d544fd832e 0x29741e584690f2e) (w 0xeae221844507d6 0x29a43cb875d1735 0x12e423588bd01e6 0x13d45488bf908b2)))))) (q (q (q (q (q (w 0xb2c41782d110c2 0x13fe3dc82c11092 0x283c3ba85691179 0x4940d284ef0f2e) (w 0x1ee41d584ff033e 0x218405f82c11092 0xeae165882f05a2 0x283c59a812509ee)) (q (w 0x139c51784c10c6a 0x13fe31a8b1689df 0x1e5c0d28a3f0e9d 0x142e2f684e68a03) (w 0x13e2287c2cb1409 0x14021d5c4fd0756 0x1ee443083ab033e 0xb0427e884905a2))) (q (q (w 0x13bc45e84e7017e 0xeac28788ac8757 0x125e0cb84968757 0x21221d5c3ab11e5) (w 0x1ec05944e78582 0x13be2ee85048167 0x3cc23584250822 0xb2c0f985f3033e)) (q (w 0x1924325850b115a 0x2fc0f884dd0756 0x179431b88ac817f 0x9661d282588757) (w 0x58203dc07b0f21 0x133c31244fd8a1e 0x4345ec45018bfa 0x1a437b450b9092)))) (q (q (q (w 0xd44d4450f80e6 0xe645fc86f708b2 0x1ec1e383c30866 0x92c1b986eb10ca) (w 0x14dc46a84fd115a 0x14b4183844b1022 0xa4c30089e88867 0x2a6c1c8821d17f2)) (q (w 0x92c15c84fb0fde 0xe5427d895700a6 0x10cc45e852d1466 0xc1c408853711aa) (w 0x43c37b40538896 0x10c2f8424b8232 0xb2c477804380a6 0x1ee412588bd058e))) (q (q (w 0x1f22125c50b17da 0x1dd40d2812d00d2 0x1fbc193838d0916 0x13f414c8811115a) (w 0xa4e1628861004e 0xae618f849111e5 0x10b444d886500f5 0x13240ba8099016a)) (q (w 0x60c245831f11e6 0x9c45c3867b0da2 0x16c162886111d6 0x14c07b8197025a) (w 0xb1c40882cb11de 0x17c4549874480f7 0xf2c1b28c3f1136 0x20443f7807b0f2e))))) (q (q (q (q (w 0x3dc16388ef00a6 0x1ee16588eb032e 0xd2460082e507ad 0x66427b831f0c9a) (w 0x4e43f48439098e 0x116c148833d0cca 0x1b4403d87750a1e 0x1fbc4758271170e)) (q (w 0x14c40882c510c2 0x23bc0cb812d058e 0x143a03dc0f70596 0x3dc0cb812d01da) (w 0x177c1eb80928133 0xf2c235802d02ba 0xd2424582e50f2e 0x1dd41378b870da2))) (q (q (w 0x218409682b90132 0xb1c0298811058a 0x65c16588ef01ee 0x23cc2cd83fc8127) (w 0x2f243cb848b063e 0x18c137854d11aa 0x20441628861004e 0x1d2c35286d717da)) (q (w 0x14c44d80930be2 0x24e16382cb11de 0x1dd4226845d11e5 0x286c5f640938126) (w 0x3b63f78c3e8133 0x24e07b8093032e 0x3dc049809900f5 0x1f243f1864c80f7)))) (q (q (q (w 0xf4450d84f309f2 0xb2c07b82c50fde 0xae622c892c8127 0xa4a183c0f70715) (w 0x34445e80f70496 0x1ee416382c510c2 0x1f04479424b80f6 0xd8c3ba84390126)) (q (w 0x92c3cb819f071a 0xae41838bf90532 0xb1c40880d1117a 0x9c03d87b9064e) (w 0xdf446482c510c2 0x22f203dc0f708e2 0x9c049c04301a2 0x23bc1628861058e))) (q (q (w 0x3dc04c424b8596 0x12aa04cc24b0f72 0x29041ff848d029a 0x13ac1dc84ed016e) (w 0x2d340c4826f0566 0x16c51c850f0eea 0x1ba44a88099025a 0x1d2c3a486d70d02)) (q (w 0x220c470889b06be 0x218440880f708c6 0x23bc029807b058a 0x3b204cc2c70596) (w 0x22f2076c09901ee 0x3b43dc80430756 0xb2c43088ef0132 0x3dc1638027058a))))))) (q (q (q (q (q (q (w 0x218404988ee8087 0x9c3dc82c50596 0x129416f4093858e 0x25440bb84eb091a) (w 0x260204cc5f10e92 0x264213841f0206 0x25442b98265064a 0xba43a587490dae)) (q (w 0x14c4cd85f105e6 0x220c47082cb11de 0x9bc3cb817900f6 0x21840c682c71022) (w 0x24c0c98775032a 0x22f2013c0270086 0x28cc07b8027130e 0x9c16588ee804f))) (q (q (w 0x10e13a822a804f 0x14e24f83cb103d 0x26d203dc2850a69 0x2eea049c08301de) (w 0x266243839700fe 0x15741b982d30411 0x129c38840ed844a 0x20920a6c18705ee)) (q (w 0x4b407e8055030a 0x5343bf896d033a 0x18c13887611376 0xc24415842902fe) (w 0x3b440e81dd103e 0x79440b808300b6 0x208400088230bde 0x20dc1b340558126)))) (q (q (q (w 0x208c0f28817104a 0x15404988210002 0xeb44dd85ef1276 0x7ec4ee887c82ff) (w 0x1cf439a86a51392 0x13ec5808591047e 0x208c29f817f0a8a 0x205c13880550002)) (q (w 0x5fe2f7893b03ca 0xd4a0eec3730449 0x273412d823507da 0x774112c2db15f6) (w 0x13ec580864f0b4e 0x20c30181e516f2 0xb4c04980011046 0x24e2f7855d0b6a))) (q (q (w 0x13b453b83770fd9 0x1a6c4cf855d00a6 0x7540fc86a312a2 0x14cc02a82711376) (w 0x5fc40e8093104a 0x205c04180011046 0x14e2f7893b03ca 0x106421782c3078d)) (q (w 0x20742ae81dd00a6 0x7d4000882302fe 0x54a029c8310efe 0x73c076881d02fe) (w 0x20c000882300a6 0x106c1c1870c8003 0x156257894c80a7 0x20e00081b31059))))) (q (q (q (q (w 0x13aa000c0010491 0x3bc04140938836 0x159a000c001103e 0x20e2818509038e) (w 0x293a076c3250cb1 0x103c02840ef8476 0x54e2f2889e80a3 0xfbc22784050155)) (q (w 0x27c03480c30176 0x33c19981e68157 0x33c45b417f93d6 0x240c27c8a9107da) (w 0x73e1958a7e8367 0x22da0eec5eb0001 0x226a0f2c4bb098a 0x134453941e786e6))) (q (q (w 0x8ae15d800083eb 0x22b211dc1190505 0x22a2124c8bd09fa 0x3ac040424b8bda) (w 0x17ac05f40eb81f2 0x228400f8c3281f3 0x4b4038808084b7 0x132c38e42838166)) (q (w 0xace16280008527 0x22ba15dc5e70001 0x12e459342c38bca 0xb7e2f188c8858b) (w 0x22c2183c4bd1165 0x28540004305860a 0x14141bc858e8613 0x7342a284fb05b6)))) (q (q (q (w 0x109420885048657 0xc22199c19f01e6 0x24fc425430996ce 0xd3a184c5450612) (w 0x10a4138824f849e 0x151427d849c867b 0xd4e2f488a88693 0x762184c2c10611)) (q (w 0x18fc13d41d9899e 0xd7e05f88c884f7 0x7c3c543678bd6 0x134c24443778f12) (w 0x15d455743838736 0xe464ac8704871b 0x17b41cbc2cb0001 0x22bc01c86ea8757))) (q (q (w 0xeac4bd43d78756 0x170419e88ec87df 0x2de428285910aea 0x61c27d854506b6) (w 0x41a880f30f32 0xeac457803907de 0x218c46583d7113a 0xd461698812867b)) (q (w 0xeac4578467067a 0xb60168390867b 0x4b459d806906c1 0xfbe18e80008723) (w 0x1b9414680970eed 0x29542ba85ab082a 0x280c3f4802d0f36 0xd6c508850506f2)))))) (q (q (q (q (q (w 0xf448989fb0a8a 0x116c22c83ef0c06 0xc24152846b0bba 0xcf44c383650072) (w 0xf5c44e83ab115e 0xb6165835103e2 0x7ca01ec4b90fd1 0x15145bc89450666)) (q (w 0xb3426e81f109f6 0xb2c1d588af005a 0x154c4a2831c812f 0x401680971026) (w 0xcfc578402d8596 0xeac01c82db005a 0xcbc3848af4805b 0x25e13a8c928073))) (q (q (w 0x7ce083838708f9 0xa36082832716d5 0xd9a166c1190101 0xb2c0008545127e) (w 0x77616581dc8667 0xe82199c3330059 0x25045bc42cd859a 0xb2c112433d8bde)) (q (w 0x19c1b984fb0aa2 0xa5e1088296844b 0x964165858b165d 0x19c57d82db139a) (w 0xc2415284fb0a8a 0xcf42f58c6480cf 0xb3408783a084b3 0xb6e08a8a84859b)))) (q (q (q (w 0x31219ec45908d5 0xa5c0d143518b8a 0xa943cd831a8347 0x10a401c42978612) (w 0xc6e59a83528073 0x41668349145d 0x2de4165893f0c36 0xccc1f485451602)) (q (w 0x77412c833f02c6 0xde400881a284b3 0xd2403382970656 0xb2c49f8249044a) (w 0x7741698309054a 0xccc580854509f6 0xb6016825907d2 0x972033c5ed0f59))) (q (q (w 0xce40b941a38c56 0xbdc5cf4173814a 0x10c4590806c83bb 0x25641e1406d887a) (w 0x3c61442258732 0x177c233812084b3 0x6400a84408243 0x82e16b820a852f)) (q (w 0x269212cc01504b1 0x792165c4af0936 0x1f6c492825d0b0e 0x10f414b42d78c7e) (w 0xcae2f488a28613 0x3b2084c1d50211 0xcfc49140ed8642 0x12ec01f43338bde))))) (q (q (q (q (w 0x10344e5403f805a 0x13821a4c4d111fe 0x321a1a9c5e30bca 0xd4c401435b89ae) (w 0xe1e26b8b1086a7 0xb6a1ccc4d70d7d 0x34415d42db871e 0x8261b982088577)) (q (w 0x1520fbc1f7072d 0x12c4049438f8932 0x3c607880008127 0x9a21ebc1931671) (w 0x2134c3d90996 0xcdc28042918522 0x238400388a487d3 0xc3e187800087df))) (q (q (w 0x207bc0f70001 0xb1c00042a38546 0xc5e14c8316858f 0x2147c28f0001) (w 0x72c00041c98392 0xb5614c82d48397 0x20e6c2990399 0xc4c000429f853e)) (q (w 0xc4618880008627 0x2180c3010001 0x273c00043fd948e 0x35606a800087ff) (w 0x2206c7c90001 0x24b4000440f927a 0x34606880008823 0x220ac2991069)))) (q (q (q (w 0xa645cb441b959a 0xdae1b58000883f 0x2213cb930001 0xa6405c44238846) (w 0x10ce14c8c8c8173 0x75a21ec29913c5 0x26c00041d78532 0xca614c83288137)) (q (w 0x29b20abc29902ad 0xa6421b44418532 0xdd614c8374886f 0x10921dec3bd0001) (w 0xae400044258532 0x9e01380008573 0x822000c1210001 0xb445141218532))) (q (q (w 0x274c1dc42099156 0xb0445d41f983f2 0x125454882968533 0x7c45943b98c8e) (w 0xa3c2f0444b8412 0x10c4184428f8bfe 0x10c64cf8a768613 0x29da226c22b108d)) (q (w 0x119e42381d50e2e 0x18a223ec4d5177d 0x169c2aa8213056e 0x17742ec84870a46) (w 0x1422109c3950902 0x11c42ee80f50882 0x4840a342b788d2 0x2fa445541478a5a)))))))) (q (q (q (q (q (q (w 0x12262f382b28883 0x122e2fe84cb0c41 0x2daa248c01f09f9 0x18f41e4449585de) (w 0xb4442a449d8bea 0xf2416b88be8973 0x22ea16bc8bb072e 0x32241a644bd85a6)) (q (w 0x2232267c271064e 0x1cc2269c8bb162e 0x22c4269823f1712 0xb445981d505ae) (w 0x22fc3158299107a 0x200c45c82711176 0xe342df44e1897a 0x134c5cf842905ca))) (q (q (w 0x1b0448287370d9a 0x1644505831f175a 0x22cc45c827109c2 0x200c16b88b1005a) (w 0x18ac14c883d097a 0x24fa14cc8bb117e 0x22ec45f82990aae 0x127445c42998792)) (q (w 0x22cc14c852d0a66 0x12f440188bb005a 0x22ec25c88bb072e 0xd6614883588533) (w 0x2bfa1c6c5e70455 0xbac1e08393073e 0xe4e1b98865035a 0xdd42c385e7050d)))) (q (q (q (w 0x15741c98259081e 0x17741b98207078e 0x21940d682eb08b2 0x4842ae8286840f) (w 0x10fc1f6858e8243 0x19416989470386 0x81c22c85dd06e6 0x100c00740658242)) (q (w 0x70e1338c208243 0x192133c49b0d05 0x100c12c40658bce 0x15844a383c307da) (w 0xbac22c85dd06e6 0xdd61038865035a 0xf0c20a89d10241 0xadc30841218bba))) (q (q (w 0x176412c83ed056f 0x176415b439388b2 0x18a403b8940856f 0x1cf436b88f11396) (w 0x23a43b982730b7e 0x15d42f3880f118e 0x101c21a8405056e 0x14b42ae85590726)) (q (w 0xdcc03286030242 0x1b420c82eb0bb2 0x219422c81ad040e 0x19630b840f06ea) (w 0x962036c42f13d9 0xb7a03bc45b08b2 0x9414e4121860a 0x53e34486b7029e))))) (q (q (q (q (w 0xa8a103c2bb06a5 0x21454a41c98392 0x206c23542598836 0xd2406f427388ae) (w 0x9a426880de856f 0x9cc5bf81431026 0x81c4078457005a 0xc9c08284948287)) (q (w 0x18ac3df825c84e7 0x204c103880f03ee 0xb7e31e84608577 0xc1610382c1101d) (w 0xfdc26480f30171 0x2e6315802d07ea 0x1e7c492858706b5 0xe5c05c88050072))) (q (q (w 0x203c19987f91026 0x1ffc2da82bb040e 0x1fdc0a1880300ca 0xb7c40640b9860a) (w 0x7dc103880f0172 0xefc05cc207101e 0x50c1d5880e8287 0xe9a05cc0b91002)) (q (w 0x90a0a1c6fb02b2 0x176424084f10986 0x7de2f5849082b3 0x50e01683d90285) (w 0x5fe32381a702fd 0x5fc00389970365 0x5fe323833f09ba 0x5fc0d382d105b9)))) (q (q (q (w 0x5fe1d684dd03c6 0x7c0d9c065115d 0x5fe0bf81e3117e 0x7fa103c6471645) (w 0x90e2f381e305a2 0x2fea104c5ed0411 0x110215dc767005a 0x1fa40eb42df803e)) (q (w 0x2c42eb85d90bf2 0xb5c16f857d10da 0xda40ff40b1840e 0x81c0588647059e) (w 0xee2058c5e703c6 0x69c323860f0bf2 0x39c05041d78162 0xa5c03b827908d6))) (q (q (w 0x2d6c5a18451046e 0xc3452f824309f2 0x6b40d381d705fe 0x5fc32382070162) (w 0x161c14b40a18566 0x5fe0cb8ada8163 0x69e05c85e7058d 0x240c2c38c4304b9)) (q (w 0x3bc63e41d78c5e 0x2ec2228c23046e 0x5ec13940ef8186 0x8041d1873a83c7) (w 0x75c16a80ef087a 0x1dcc0978069013e 0x5e40c38183118e 0x1d5419f87eb075a)))))) (q (q (q (q (w 0x1edc5ee82a501ce 0x1e5400f897703c6 0x11cc0ff80f501e6 0x8063f581d681df) (w 0x840a884df0765 0x2e6407f8029004a 0x254447b829d187a 0x240434486b71392)) (q (w 0x1b3436786d10daa 0xe141778b6b0696 0x26040dd80fe8043 0x11ec47b84af1732) (w 0x254414e8c3d0126 0x1b3c36a89010d6e 0xc941c282ef0d9a 0x189a012c0210642))) (q (q (w 0x14c42c888e90c5a 0x11ec15385150a32 0x267c480831f070a 0x21fc46e8021095a) (w 0x15207fc90111ee 0x30f404989810936 0x3fc35a87090442 0x841928321004a)) (q (w 0x8646e887f070a 0x24c09b84af09d5 0x9621486cd0e12 0x1dcc02ac1930155) (w 0x2ae474826304ea 0x307412782270af5 0x126c37687250e5a 0xa7461e809309da)))) (q (q (w 0x1b3c36a86b712a2 0x9448280ab069e 0x234c02b88e90852 0x21fc1d686030042) (w 0x1d5417780d711ba 0x78c3db80f501ce 0x3cc3ca801f12ee 0x80446380ef03fe)) (w 0x10c47311e2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8744716073670656098356),(1,421967749017621098016838501415330152333316),(2,77076954032733892203765910),(3,139102516093015),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,16979255381),(16,626472618776888739862174769207),(17,77078356138423473780547741),(18,560804118181322654375874646560278908764189),(19,16912449588),(21,1157564208629350464),(22,2040039),(23,61662153550824910076723344),(25,7674732831760427630725),(27,14295908485),(28,34155733464316877956636703),(30,8302039254097997709509),(31,9445881520549575532763),(32,17047691318),(33,11806479219254303629329),(35,122060220211335),(36,9482761497892609032257),(38,122607224676495),(40,126457260597391),(41,257520848090864494397089906696),(42,594278926082371301625245606023),(43,140203907670151),(44,959377232421445789),(47,29319845655362830996938769),(50,1745097),(51,116558836178974),(54,12987016787981905403921),(59,117112150016204),(61,1085469776657268881),(64,131951194325124),(65,614090803742624649063888879749),(72,31133049917342388060495894),(73,12986944724889437282336),(75,34155733495845923638968337),(76,67103315993876210384027793),(77,1062973771168653364),(80,16980385985),(84,69823804974946434722029711),(85,41210936202294858218518112029137969201),(88,1139542663026655438),(89,905311496569012357),(92,1376296),(95,138555177050236),(100,96718677764131257546350633),(101,122060220833954),(102,1491011),(103,140204712927451),(104,14430150708),(105,116010960257179),(106,968361341596360756),(109,140204713058509),(111,119861197578446),(112,8523251546600273862791),(113,3099179116718851145732),(114,122056462278803),(116,37480722203628425615786028),(117,1080981019094589574),(118,14352044306644888641580),(120,10537312308),(123,14295408692),(124,138555177050165),(125,8338811121962176454804),(129,12986944727088997072925),(132,89464680079549716725309476),(141,1148536116573946015),(142,959367336615452819),(143,7464553207366021465375787568341009),(144,123159664599136),(145,1148536115969646727),(149,279807697917532493240246542368),(151,1013423726283423879),(158,116556353404982),(159,72845344589573134576918664),(161,1121520016971981000),(163,9150666041579770028085),(164,633900262407274876111049449592),(166,4612122911576070422557),(167,1032460128606800371649442119685),(169,117661972242518),(170,56826413324834500674486412),(171,623979814585573784367605579829),(172,633901168695811224612038697160),(176,16643711061),(177,1573027),(178,8227964015537009361036),(180,4612122917624860639254),(181,138554573168781),(182,119861063336142),(185,77077212143019243320066193),(187,4464580493531446640672),(191,1139543211977121951),(194,3800421132487614603286),(197,69521167673658756234920070),(200,1153061707440185501),(204,8301967182756440096913),(205,1116972980930379861),(209,1148557009912316066),(211,991272),(212,130857387614409),(213,140204712665261),(214,163),(215,136353669906519),(216,111225344864159681416273961),(217,17047298132),(222,1315075283132653581),(223,140752589611215),(225,111225344837137533896089641),(226,9335016377178527531072),(228,846774598091571252),(229,11074052148),(230,774711505958502453),(231,1148557008100139170),(235,9408979024652138725496),(236,77077101530108795473338518),(237,10847144917140509089798),(238,96718677764131257546252317),(239,1035942826683719814),(240,1148538315798208669),(241,3210026233041367851037),(242,9408852910117939150934),(243,1135024217307185224),(244,9408879933364500881543),(245,819750800968704134),(246,1035927981531660455),(247,1035923583082487942),(249,12617996332615961337863),(250,9408956492909435781240),(251,5839167541),(252,446499651663900788226638423720145010892808),(255,1139547059529613432),(258,435580207154399965940830382033066233430045),(260,116556286443573),(261,51510100117918069358780894998945906716),(263,3579060206902842753046),(265,9408879931166014693577),(266,631424382291869182459486142654),(268,13577312602189103489072),(269,1148541614467752086),(270,102266259734690),(273,8301967182756507279510),(274,8560329705973458960519),(276,1153045214363123871),(277,1499188),(278,77380587593335930254500013),(279,138003609215111),(284,1067448230181314708),(285,127008023134343),(287,111225344864155832655675433),(288,1000352269977598010409483690016),(290,1648378493358686247),(291,1004420928699408543),(292,138552828133500),(293,131955623329845),(296,139104865886328),(300,42374030938914817164897109873012023348),(301,123159530176599),(302,1153061709319749794),(303,108313439338637),(304,9408965499556786856047),(306,1000352269719158940293994381341),(307,2150175606465101724096830399414301),(308,1148544363515273416),(309,11806208965891655467037),(313,26296534901074885502820381),(317,1139547610023682263),(318,981901280825409657),(320,99136086636478846428848196),(321,72542965488657643831722130),(323,138555109081141),(326,3210026235790281146399),(327,1148542163887808564),(328,12013690932),(329,140202431144086),(331,131956026753228),(332,14362280022),(335,12684927028),(336,76473708756679523212722364),(337,846774597487591476),(341,9408924972110023606472),(343,1153061706769506511),(344,14698602655),(345,1581108),(347,77380661434344425974833362),(348,14698586164),(349,981897982155620454),(353,17047388281),(354,9445818456959243444425),(355,1384500),(356,1148557007093506210),(357,3579078225696647258134),(358,8855477608954727776388),(362,1116998272919339061),(364,1139528367697477686),(365,118211393167519),(366,77078356169914583492591688),(368,77380661420845722727334094),(369,11806479192865823432752),(371,2292184663154700393794777030926374),(373,950370033166598281),(378,1148557009375387855),(380,11363433064927097757716),(381,67102393472023290447011975),(382,1148557008301383839),(384,851275997957562420),(385,279805582297442755326731616278),(387,1139537163924217958),(388,1080987620258488521),(389,1013431975908974737),(391,103915459944500),(392,139100905906228),(393,139100905775156),(395,7084401006900166230069),(396,1121528813467713743),(397,9408920459710611562608),(398,17047715893),(401,11806479192865621934111),(404,75264524619575473329963061),(405,126458065297510),(406,120410952949910),(407,1860034479222349855),(408,77380661380303427321823394),(410,1148557009375445154),(413,131406069620886),(414,14698586260),(416,954863736451006548),(418,7637744768020833730696),(419,139652272136220),(424,636374026791797746632246788232),(426,7859051652060552429701),(427,124804368744580),(428,64381166666242057993084980),(430,887298196832829572),(431,138555176222816),(432,950348591616016516),(433,11806208975237504294929),(435,138555175993397),(437,77075441242078467832651828),(438,1459212463857246212),(439,72845455265533977341075592),(443,1139528367697264668),(447,116560446799925),(449,8523364151436311257238),(451,77078245304819051872379030),(452,12986944727637813633041),(453,14295867540),(454,1499257),(455,4612122917624860950560),(456,522459663977790119690865098897),(459,2039860),(460,77076658808251026444042385),(462,77078245336349749439611014),(464,8523395679379461947524),(466,963883583378350214),(468,1035945575462789254),(471,111225344855152482161532945),(474,139104932995273),(475,14295474323),(478,1139508573870653492),(482,116561118437440),(484,138552827101237),(485,14295793821),(486,138551887462453),(487,626448742861052900785783971973),(489,138554572144693),(491,716154814057291909),(493,136353669906485),(494,1148557008301703330),(496,1585320401457225760),(497,1639378441399312428),(500,1153061707037728927),(503,558512881428783188),(504,103364630290565),(506,1139547610023633044),(509,9408979024652541632632),(510,117112082825268),(511,1139514621251829812),(512,77380661294707545067479190),(516,140204712763580),(517,524943402037294886083166781524),(518,959355790065434676),(520,14295908404),(521,123709488251039),(525,631422264347052794260856381492),(527,864795044049289269),(529,42540468493656437207741907895025860660),(530,623994324093630006337891106869),(531,1139538264241578036),(536,15237479035874883067945),(537,7084410015748688412725),(539,5111655026530485128788836026023989),(549,9335088446873300566118),(550,136347495350324),(553,1080987069898621072),(554,140204713124028),(558,1148550411231821983),(562,1148557008301645986),(563,5030488228151526118674435705962504),(571,138553900974133),(572,127008023060646),(574,140202162569375),(575,122608969900183),(578,1148541614467727495),(580,1581177),(581,1153061708313092311),(584,8322211925),(585,999917325514866823),(586,19647332212729982784610326),(587,140752589611167),(597,2515281262251981731506388558430236),(602,140754603188397),(614,1044952224692994196),(615,34155954726156673453654047),(620,1396151622304055327),(621,9335178530957926088861),(625,9408825870374541697174),(627,138555176222774),(631,129757943062692),(639,140204444491977),(640,1153061707037786271),(648,69517404073944176476626992),(655,138553498271797),(658,623994323909180582197724250245),(697,11806353092076256960529),(706,7084369465202650300469),(716,1648378493358686254),(718,77078356138405333248000157),(727,1080995317645164718),(729,1144045712428351662),(739,11806353092076257116189),(743,130307766001812),(778,17181909233),(785,1153061709319626942),(800,141303955292224),(810,1148555905367113890),(811,76470978287233507569860753),(813,1787965337157812228),(814,77077212197062438848536726),(815,1823994134176776196),(820,1148555357825917087),(821,11843318661460032880688),(822,227061969379366),(828,3318031),(830,3481873),(835,3318043),(837,3547421),(842,3252517),(847,3449129),(848,3481897),(850,3547433),(853,1783483730447679532),(854,14499618272979467206722),(859,3416373),(861,3547445),(863,67103020796430335752716433),(866,3547447),(875,3547457),(878,3252549),(883,3481929),(886,14942340130748496445506),(887,3318111),(888,14610298737421724516418),(889,954843394345042004),(891,1134987379439861884),(908,77380661434360919185678456),(923,3481969),(935,26296534901074886576562205),(938,1116972980930379896),(947,1117012568181407864),(957,12987016787980898795549),(962,887309742778802308),(990,1153054010859307153),(999,1396163717603188767),(1002,8560307176430450016392),(1009,1148541615004549255),(1012,119861063303365),(1016,1148557009979580604),(1062,67),(1079,2150158270771006118245676664365097),(1082,17114833137),(1085,1035945022283628572),(1092,911200342696349283335164002352),(1098,4464621008333759127584),(1107,11363487112520941248532),(1121,59847953106111429574983815),(1127,140203907670214),(1148,139105000063037),(1152,3383639),(1153,140204713017569),(1154,3383607),(1156,140754468946161),(1158,65892360838755939798630540),(1159,9150202127933975830577),(1160,16846069908),(1161,1153060609539612820),(1163,140754603188460),(1164,140202162667679),(1165,4464621025928227135520),(1166,37781330187413863065190431),(1168,981885336094474395),(1169,8053588008),(1170,140204713124076),(1172,1157562001754161216),(1173,9335052420825128099997),(1180,117112150016197),(1181,8053489704),(1183,140204713124072),(1184,141295566651456),(1185,1139543212446990532),(1190,3579091739247999762464),(1192,3514721),(1194,279803768797938281253037219872),(1199,999917328266346631),(1202,2629943),(1203,176475777458214),(1204,1148548761762881695),(1206,81919253839900),(1207,1062977069704052884),(1210,1661884893657489481),(1211,1116974629257904180),(1212,140754468872380),(1216,262470492037476332793191841836),(1217,7933005284632488460420),(1219,14430150804),(1220,9445872493557030953108),(1221,1441256888481480736),(1222,716158662347915399),(1224,3800421130838347161622),(1225,117111143162004),(1228,88521222914078),(1232,1139532766213980314),(1233,1153061707440586911),(1235,3579091736498750619670),(1239,127558516768877),(1243,11806425149670160670752),(1246,136903425425462),(1248,11843278096073809510408),(1251,1396163716931960851),(1252,3449161),(1258,1139514621251829917),(1263,29319919527907518889558048),(1266,1148548761561579679),(1267,257515709381291302889053274120),(1274,1661881594988331040),(1275,279807093712985204193264795680),(1276,1157565308677881968),(1277,141303955292272),(1280,139104999669933),(1285,1153061709319880894),(1288,1044959372659425413),(1289,9408965508355497320607),(1290,138550679355445),(1291,140204713124041),(1292,138551350526005),(1298,62870046294216368882516103),(1299,626450254497965287935378170004),(1300,4868332964281059952613237246247048),(1301,1445708812874547232),(1303,138552693194805),(1304,7674566190327676371077),(1307,116561117970485),(1309,17047388213),(1310,8080520668986331078804),(1314,1116972980930379829),(1320,1148541614467629206),(1325,8855301943827497287845),(1328,74962182484208473156288614),(1336,1139531116677685405),(1344,138003005079700),(1349,9408965504507206557855),(1352,140752589545632),(1354,72845418376549429549342860),(1355,140204713058492),(1358,2109531547609381942350203314241544),(1359,1148548762098712766),(1361,176475777458198),(1363,3837386676580274069545),(1364,1004420928631373854),(1365,1004420927825969182),(1366,9408663734191356371094),(1369,8855446076609772716231),(1371,1040453574143320214),(1375,7564011834922329342097),(1376,1153061709319905485),(1377,9445881521099196719263),(1378,53198639737299335484866695),(1381,1396172513696210991),(1383,7674638256168252850309),(1384,140202431144134),(1387,11363464594521126412293),(1388,936861435925414024),(1393,69521167673658758919274630),(1394,279807698175895011507852148768),(1396,62870636653085369849487496),(1400,17047691328),(1401,1148557009912447198),(1402,12986944724889504325663),(1406,118211795796118),(1409,14430150852),(1410,227054990180374),(1412,137454457340082),(1413,17114800369),(1414,122060220784775),(1419,17181909193),(1423,77380661294709194334920854),(1428,117111478526085),(1430,14430150813),(1434,140202162692255),(1435,72844237712862870622011528),(1440,4827783005190447967763901656973446),(1441,1153060607123661005),(1451,124808865546388),(1452,120410818699412),(1453,1745029),(1455,139104932995304),(1456,118211594543254),(1460,1148557009912316094),(1461,2398355985748178763798),(1464,111225344864159682557190192),(1466,11474383756343523115049),(1469,1080990367828746281),(1472,11806353092075787255839),(1473,139104932864201),(1484,119687567288493311217205314),(1486,106390084249006641368277023),(1487,11806425149670295044137),(1492,140203907670182),(1494,1396172513494884393),(1498,7859051647112414560389),(1499,1540282755446136851),(1508,14295474309),(1509,716158662347989127),(1518,1116980128896811128),(1523,111225344855152482161532969),(1531,14905446628856175190060),(1536,1148522919883980959),(1538,1540278906215915527),(1539,631424986754742959874925396127),(1542,77078245444448233312239775),(1544,53199193144132843315757192),(1545,6420241645857945133211),(1550,110628149976019908373782583),(1551,1144000073769394261),(1553,9150598490336890331256),(1554,9150598493085333971064),(1555,9408956492908697215096),(1557,1130507972356915350),(1565,1148557008704381135),(1566,12986944719391476154397),(1569,9408956494009484279928),(1570,5172633491494854327299237135769750),(1575,1153054010859167904),(1579,837766848812695697),(1580,4169401061503622692881),(1588,6862963503626974257287),(1596,16980582641),(1600,77380661434356521609183406),(1601,140754468946125),(1604,1445712109395959849),(1607,111229919670200760267186217),(1612,9150242665829321703544)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2601304 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e4138825111d1 0x2dc2077c34f057e 0x284c15f8591028e 0x13ac3db84ad0156) (w 0x21d4474842915ea 0x1cdc4a888f10bee 0x25dc1d686d30daa 0x39c3aa80f3003e)) (q (w 0x7fc07a8021108e 0xbbc07788c708e6 0x7c4bb80f30f2a 0x11cc0ff8021108e) (w 0x3be0eb88f08157 0x23c2055c7eb0156 0x5ec46387b705fa 0x8442380ab030e))) (q (q (w 0x11cc0ff80f30f2a 0x2ae3f580ee8043 0xedc5e58b5b0ea9 0x1edc3b9847303fe) (w 0x61c0c081890f2a 0x3be01080ab118e 0x23c42ec8a8b11a5 0xdf405c846f030a)) (q (w 0x195c04283cf02ca 0x8423981ff0fd6 0x44c4238bdd01fa 0xcc59b844e81ff) (w 0x11bc1ec83d504be 0x85c10680d30282 0x64c0b988f08067 0x94c1268a60826f)))) (q (q (q (w 0x23a45ab80bb0606 0x309c06d837b0112 0x4dc256847f11e2 0x840ff83ad0066) (w 0x11cc08580fd01de 0x2ac4638bdd00e6 0xce05280ff0326 0x22412f807708dd)) (q (w 0x172c4b74137810e 0x17ec484837d0afa 0x1dc4d0407b80f6 0x59c0268447001e) (w 0x51e05d80c5152a 0x4dc053843b159d 0x11c203dc07b028e 0x4de5ee808704be))) (q (q (w 0x296c62b896911e1 0x2ed40a3c33f0fd6 0x1014203847303fe 0x64c0538a310176) (w 0x1344d040bb80e6 0x3c2278a3102ce 0x1360c9846f06f6 0x80c0fe85270b5d)) (q (w 0x51e19f8a5b028e 0x301439b823f03b5 0x2404369826d055a 0x8145fb850d120a) (w 0x12542c885af004a 0xffc118831712d2 0xfb44c486110ca2 0xcfc3f58147018a))))) (q (q (q (q (w 0x7fc1bd803b11d2 0xf7c376869908e6 0x1e5416588dd10fe 0x269a012c8c7041e) (w 0x177403b8025095a 0x2ec1d2804d0bb2 0x1ec4748429026e 0x2ac46380ff0066)) (q (w 0x1fac1d6819300e6 0x3f4077802103fe 0x211c239811117ba 0x107c30740218226) (w 0x2262012c5f71902 0x22ea019c11912be 0x2262010c1150042 0x45401081ff00b2))) (q (q (w 0xf54228404d8fd6 0x7c45f405987b2 0x320c14b407b915e 0x18ac2fb86230a02) (w 0x2ee2f782988157 0x22ea077c42d075d 0x64c35f40ff82a6 0x51e0258afc826f)) (q (w 0x1d520a9c5e9004d 0xb82087c10f0232 0x59658682cd045e 0x139438a86d71701) (w 0x22640c487b70856 0x243c3b9847d095a 0x1a4025804700e2 0x277a025c22b108e)))) (q (q (q (w 0x1fc40a9407185ee 0x15cc3b941678bb2 0x1c543ca86d7033a 0x1c60bc8b9d00e2) (w 0x1c20b9ca97004d 0x246425687b7064e 0x4b40b981670906 0x464159885f0096)) (q (w 0xa6411588471276 0x1fc4c18ad88097 0x10a421788990ee6 0x1b544a884e90832) (w 0x7d43db81811702 0x440b184ad09aa 0x9c411588470012 0x24ec159885f11d2))) (q (q (w 0x30343db40718532 0x159c2678591084e 0x194c0bc81d505ce 0x234c2ee83811306) (w 0x594019822f0926 0x1c41668483090e 0x58c02588e904e2 0x2400882b310be)) (q (w 0x211c49d82c70232 0x4626e82990456 0x1dcc0da806308cd 0x234c0d282a30a72) (w 0xcc24985df0702 0x13042428a510742 0x24ec08c800902c6 0x133c3db40338456)))))) (q (q (q (q (q (w 0x124c469898d02f2 0x46400483a1008e 0x11c2c381f4808f 0x1e542fb861111d2) (w 0x127c250802702e6 0x22ac01988c70022 0x8ac49d8847130e 0xa64159885f02c6)) (q (w 0xce16380b88023 0xdbc20d8ae906d5 0x1d545ee82fa808f 0x1be03780b88097) (w 0xd02038c1d513cd 0x45c00d87850796 0x6043bc401b821a 0x1c16c407f830e))) (q (q (w 0x134414b410d907a 0x156c4a141178996 0x58e0d6835c8233 0x20408c83291489) (w 0xff437b816306ae 0x4660d6836102c6 0xc220b2c49107dd 0x13040f241678892)) (q (w 0xfe31a803e82e7 0x84a0ddc3070895 0xb417041d789a2 0x70e29981c283b7) (w 0x852029c4b100a5 0x3740a741e5805a 0x7f60ce8390829f 0x96204bc42f012d)))) (q (q (q (w 0x6e40014201801a 0x6e616980b88007 0x2e2101c27f0171 0x152405c41c18382) (w 0x83e14480b8840f 0x2e2109c2770171 0x1e405c407d80fa 0x1d603a80b880f3)) (q (w 0x2e2035c06b0171 0x71c05c4215857e 0x71e0f881ec8173 0x7ba0f5c1f103d5) (w 0x7c40e641ed83e2 0x7be0f8828a839b 0xb5210bc1f10acd 0x155c0cd41f183e2))) (q (q (w 0x58c1ab857d0a06 0x1bdc08c86f30102 0x4620cdc5e30233 0x17a408c42218bd6) (w 0x141c11a81cc8233 0x19442941cd8a06 0x9540f5422790a2 0x66c0dc8754845f)) (q (w 0x58c0e683968463 0x8c40cd875506ae 0x2040cd87550aae 0x80c03a80c482c7) (w 0x16a40f2419b810e 0xb4442c42318672 0x10a46474235805a 0xcfc46388e90542))))) (q (q (q (q (w 0x90e0158978846f 0x9c45d689651701 0x27c0f6424f864e 0x31402280c084a7) (w 0x306003888a808b 0x42e088810b02c5 0xc9c26c89650191 0xc9c36680c88223)) (q (w 0x45415687b1120a 0xcec31040c981fa 0x95626a811503b6 0x48c059845f02c5) (w 0x4443d889991232 0x231446481d50192 0xb04585862b107e 0xb44608b17072e))) (q (q (w 0x2ce46382d110ae 0x32649f85cf1249 0xa091c0f306be 0x109427740038642) (w 0xc084425988d6 0x1a8415489c71596 0x75435a86b9120a 0xc7c5ba8bac8007)) (q (w 0x22c43a787b10156 0x230417788c504e2 0xada12fc857005a 0x2b8c57e427788ae) (w 0x13ec05c8a1084f3 0x17740e6427f840e 0x9e622b8278839b 0xb422b81470315)))) (q (q (q (w 0x4d46348162828f 0x4d60b881750266 0x2324091825f0f19 0x2c2c1cb85eb05a2) (w 0x48e12d81b908e6 0x232c09182c1107d 0x231c23981208247 0x1ac56241218246)) (q (w 0xdcc0e684688247 0x2c448b418b8aba 0x2c616481cf0996 0x3c00a801902c5) (w 0x8b40f785d2801f 0x28442940198b66 0x73e0d6825c839b 0x29412941ef8982))) (q (q (w 0x8a4263800e845b 0x1bc03c822084a7 0x1e609088b080df 0xa8426a83130ef1) (w 0x16fc2c885750c52 0x17bc18f834316e2 0x10a42fb87470e6e 0x4fc0074221830e)) (q (w 0x140ec800e84b7 0x2340518296800b 0xa5a022c0450186 0x11602284450872) (w 0x3a051c583001d 0xa4c00741d9814e 0x3a12ec2db022a 0x97e0c984e30732))))))) (q (q (q (q (q (q (w 0x5c00680130231 0x4e0c38102801b 0x1f5a00bcc83001d 0xfb4227400d801a) (w 0x22c0628345047a 0x46631781ee8207 0x3a0f7c443001d 0xbd43168ac10916)) (q (w 0x107425884ea847b 0x61c009877b040a 0x81625d827c8027 0x9f608283271545) (w 0xa2624383810861 0x16e20f6c25703d9 0x164439081b107c6 0xa2e0ce8abe84af))) (q (q (w 0x2e7c0bc831f1889 0x177c1de4297936e 0xdac007839b0236 0xa9e0788a710812) (w 0xc7c07682570c51 0x3b6138834d04d6 0x72212bc3ff054d 0x179409e41c9861e)) (q (w 0x10a455b888a827b 0xb9418f8889188a 0x4545548895069a 0x1cdc08f876b0326) (w 0x2e043d685f70e8e 0x14f42f8874b0dae 0x4f40d388a904e2 0x70c10542a78bca)))) (q (q (q (w 0x95c10f88a303aa 0x88419c8c01173e 0x1024445825f0852 0x61c3c483130132) (w 0x2aa43b58115054e 0x1cdc5c0811f0f5a 0x1d2c3a386d70d8a 0x14f4452800d0be2)) (q (w 0x22a4138833f027a 0x179c45685f7034e 0x72204cc5e51142 0x26209ec6210bb6) (w 0x122442940998bc6 0x7aa04cc5e50132 0x151c27d82250b52 0x6a61b881a908f2))) (q (q (w 0x179400684651159 0x102a04cc5e30132 0x2e043d6876b1796 0x1e24189896d04e2) (w 0x20ec3a586d70026 0x1d1c39b811f071a 0x14f42f8874912a2 0xacc42988ad0bee)) (q (w 0x26444f88a10bce 0x69c45288691152 0x812009c5e30bca 0x341ee8c83098a) (w 0x22b42fb80130c5e 0x13c0f6400d8bca 0x44c0ba8c071856 0x362f1800c8027))))) (q (q (q (q (w 0x13e5d48057045d 0x2a5c11e85a307fd 0x3443a88ac8133 0x97a006c5e30bca) (w 0x1cc12d411f8226 0x1d404041a78402 0x344006406b80d6 0x3cc14540758bce)) (q (w 0x3d607a81628387 0x1e920cec19d027d 0x1fe03f878302fa 0x30a0becc1f115d) (w 0x30e0c7813f03b2 0x30c0ecc43b001d 0x45a061c20f027e 0x68c31585f71906))) (q (q (w 0x22c6008134827f 0x30a09ac1ad010a 0x6b409f40c3831e 0xcd406d81f4827f) (w 0x2cb445541eb835a 0x169c0f241ed8bda 0x8060dc81ec83eb 0x23c2102cb610fd1)) (q (w 0xa4c10241eb83d6 0x115c2348037021e 0x82e45588f1040b 0x115c073823b02c5) (w 0x1e54250820a841f 0x132c05142018402 0x6b417a89250346 0x942c684328147)))) (q (q (q (w 0x68c22a862b022e 0x960d6802d124a 0x92100c1b90401 0x17ac51740258146) (w 0x45e58581168147 0x16fc0d8859301d1 0x1b4c35b873705f2 0x9c421489b70d9e)) (q (w 0x82e29c818705de 0x21fc10581eb11d1 0x2cb43ca80651132 0x129424d88d311de) (w 0xdc3ca80d7041e 0x22ac22b8b2d08d6 0xf6a0f5c5eb0402 0x8da0f5c1eb08c6))) (q (q (w 0x13ac172870f0e6e 0x10a429f84dd12aa 0x280410e420f91d2 0x17dc118865d13aa) (w 0x9446b421f835a 0x886016833f165a 0xb42f588d50412 0x4fc457420983d6)) (q (w 0x22b406b8987044b 0x7ac2f580d7130e 0x8be59688ac81af 0x8944c3813f068d) (w 0x79a112c22f028a 0x2c0c252849b0416 0x220c47588ad0f2e 0xdcc44e41e7844a)))))) (q (q (q (q (q (w 0x129424d8b030416 0x1e640be888711da 0x35c11281e7004a 0x7ac2f58201067e) (w 0x22b206bc5ed0412 0x7ac2f58b2d18f2 0x1242fa417d81ae 0x32c5818557048e)) (q (w 0x5f40d68c79115a 0x17b406b81eb0bd6 0x1924162814281af 0x12fc01e414383de) (w 0xabc0ac81da807b 0xfc26084f102ce 0xd408141598c6a 0x48c099806b02c6))) (q (q (w 0x8340c7865702b6 0x6b40458203062a 0x10e4222800e806b 0x40e01681588117) (w 0x50a088c1d50221 0x130408184f10632 0x45c46541038c6a 0x22840658b0306f2)) (q (w 0x9ec06f4117835a 0x2c0a06fc63f037e 0x40c45780cb007a 0x35c2f681ad022e) (w 0x1140428162807b 0x11603581a1068a 0x114062808d001d 0x11603581a11846)))) (q (q (q (w 0x43a035c03d03d9 0x12a4455821b16b6 0x1e54478811911de 0x35c01e88c700d6) (w 0x1440ef80bc807b 0x2161098c1080d7 0x7e2014c02906d9 0xa1a065c6a10dce)) (q (w 0xf442f80a18142 0x23c44a080b081af 0x6b4477803d10be 0x1fa40878b608163) (w 0x1284455803708d2 0xc342ec85f90f2a 0xac42f82431212 0x231c01e88ef0162))) (q (q (w 0x22ac59687948057 0x231c015849f094e 0x94431402b81ae 0x215c3c184a710c2) (w 0x9601582d1007a 0x941688b2d146d 0x218a012c03d0056 0xac16880250206)) (q (w 0x304c0174025807a 0x1941ed402b835a 0xde0d6821c805f 0x275201ec1ad0ca9) (w 0x6b418040b1835a 0x40e0d683fe81af 0xdaa087c1ad0835 0x6b45134117835a))))) (q (q (q (q (w 0x4ce0d6859c8247 0x30020a1c1ad0cad 0x6b41754159835a 0x59e0d6833482b7) (w 0x136a0bec1ad0661 0x6b40fe418f835a 0x6fe0d6840c8343 0x8a0d1c1ad0345)) (q (w 0x6b40234023835a 0x6e0d6801a808f 0x5b204cc1ad0131 0x45422b8b61065a) (w 0x17b410288aa82db 0x75448e41ad91e2 0x2c40aa803683bf 0x16440654085810a))) (q (q (w 0x6241c48ae50e1e 0x9c429f842900c6 0x1b5c4c58a0a8163 0x13b457287150b22) (w 0x5562f688a28197 0x6b20f3c62b04ed 0x88423b41eb8372 0x5b43dd41ed805a)) (q (w 0x2bc402081ed049e 0x17b44de416d9476 0x5b60b688ca83db 0x5540f7c0df01f1) (w 0x4443dd41f9805a 0x115c06f8413017e 0x7ac57881f91476 0x7bc0f640df835a)))) (q (q (q (w 0x6b40f5816d01be 0x79c51b40df91da 0x2864168802d04d2 0xb423b416d85a2) (w 0x1ec408888c883db 0x93c2f587b883df 0x2cd40f681ef166a 0x7e619588d483df)) (q (w 0x1a6c14b829b0211 0x13542ec82890d9a 0x7f65bd81151232 0x7f43d685e90f71) (w 0x7bc0fc851f049e 0x4fe0b6802d027e 0x1e8c21481810195 0x18ac1608255107e))) (q (q (w 0xb0450a40cb8bee 0x2dec138813f0196 0x13d2065c02d02da 0x18d4260821b024a) (w 0x32c08c80f8824b 0x9a40f3824a8197 0x77a07cc0cb005a 0xc6c3da413f8302)) (q (w 0x3e447588d1027e 0xb4442e802d118a 0x3e606582c1108a 0x32c07c81250495) (w 0x7ac0d6802501be 0x18ac178889a804b 0x17643668255052e 0x2aac08a89190512)))))))) (q (q (q (q (q (q (q (w 0x22445bd824f0f56 0xb444288897005a 0x226a065c2c11072 0x125c3d581190222) (w 0x20e4065888f0c6a 0x225c428889d0582 0xb440f580251122 0x1f52012c1ad005a)) (q (w 0x177422f815b06e2 0x89a065c91904ba 0x37e16883ad0bda 0x19a07cc0651475) (w 0xdfc0658065049e 0xb0407c855d02aa 0xb40dc80df00ca 0x211409f87b480cf))) (q (q (w 0x2cc0aa806713f2 0x13fc31580cb0092 0xb0458b855d01f2 0x37c0dc802d00ca) (w 0x2862012c1ad004a 0x126168855716be 0xfcc20f80bd0031 0x2d0c09484690c26)) (q (w 0xb44016863d0b06 0x5418e846b01e6 0x9e40a38b6100a2 0x6e4016845715fa) (w 0x28a00ac2b1022a 0x5600a855716be 0x23cc425813f0f75 0xb463c82c111ae)))) (q (q (q (w 0x5600a81b90092 0x2c2c00a8c7906cd 0x541da831c802b 0x560d680251616) (w 0x5d200cc0a1118d 0x55a012c2b5045a 0xdf428480fb0062 0xc60758081084a)) (q (w 0x27240fd80290775 0x16f439e87350d4a 0xc40f487668093 0x1dca018c4fb0716) (w 0x23a41318275008a 0x146335834e808b 0x2a5a011cc270045 0xfec47840678266))) (q (q (w 0xaf4423818511a6 0x22ec44c88ef10be 0x7fc0328923002a 0x2a2040c01511de) (w 0x202050ca8b0bae 0x162404a40818bd6 0x1c6420040958b0e 0x3f447886310356)) (q (w 0x211c08287b7032a 0x23bc42f8081057a 0x1fa2040c0151176 0x17ac04040a38272) (w 0x3941f8804a8103 0x2a607380f48097 0x11ba059c215108d 0x1cc64c40a38146))))) (q (q (q (q (w 0x13ec4d785ba8197 0xa044698c1d040e 0x1ab436e87270052 0xa7461e81b51732) (w 0x1adc4e4873712a2 0x1b4436986d5120a 0x9d41a786cd0d9e 0xbbc0c388dd10fe)) (q (w 0x12c42578081108e 0x226421580151176 0x2dc02e865a8053 0x1b461e814b1732) (w 0x1b4c36a867d12a2 0xa41a780d901ba 0x21fc0b388e904ea 0x5445d88f111ba))) (q (q (w 0x118c04082ef030e 0xa1c44c842b095a 0x5d410181588053 0x1560c9809f00aa) (w 0x7dc455827f11a5 0x311202ec0151176 0xdec227406d8326 0x21c0e083450076)) (q (w 0x1b205bc2030336 0x17428680b702b2 0x2a42fb807d0326 0xa43b9802100aa) (w 0x13744788145095a 0x226404081f71156 0x5c202ec0151176 0x116c0c981370146)))) (q (q (q (w 0x37456b83b280db 0x2e64237865b06ca 0x1adc4e48951187a 0x11d436786d10daa) (w 0xc7c5b5834b020e 0x1d54063845b00da 0x10a402a80a900ba 0x23c446e887f11d2)) (q (w 0xbbc0c3814509ba 0xa43b98021095a 0x20442381f71156 0x59c00a88bb1132) (w 0xda010c4ad11e2 0x5c43b380a50276 0xa60c9813702ea 0x542010c021050d))) (q (q (w 0xa740de81310936 0x1aac06e814f0d2a 0xc94190826d0cbe 0xd3c5db81f30d0e) (w 0x1a2c48082410b8e 0x1c2c38486d70d76 0x61c21484eb0e2a 0x309c0b3405585de)) (q (w 0x176474828701b6 0x237443f802100aa 0x204423815f11e2 0x8600a88bb1132) (w 0x1c9c0db81091839 0x8fc61e86ad01d2 0x241434f873712a2 0x1b4c36a814d00a2)))))) (q (q (q (q (q (w 0x9c429f86cd0da2 0xbbc0c38429136e 0x23a40b3828680db 0x12b425784b100da) (w 0x211c47888dd10fe 0x8400a88bb1132 0x255402e40a38102 0x23c401080a300bb)) (q (w 0x20417781871132 0x8fc2fb82608043 0x1b4c0a6873711de 0x61c21489b704e2) (w 0x111c1a88a128147 0x5f4014803d0112 0x44c0c98175014a 0x2792014c073066e))) (q (q (w 0x50406283e90b86 0xa41088285010e 0x64c0b8800b00e6 0x92005c3370226) (w 0x58c14a8aad0556 0xe640ba809f0016 0x129c02f87730326 0x28c474816711de)) (q (w 0x8540898337028a 0x20447882ef0042 0x172005c0151132 0x8410a800b095a) (w 0xbbc0c3889911e2 0x78c059400b8102 0x22ec040800b0f6e 0x129c4a64021802a)))) (q (q (q (w 0x21d44774025830e 0x255447480298bd6 0x2c3db84b30042 0x204478818705de) (w 0x2e00a88bb1132 0x1dcc3b3804d0731 0xd3c376827507be 0x63446e887f0482)) (q (w 0xa040fa88d28043 0x12ac1ef83e50ece 0x1b544e4895109da 0x137446e887f0da2) (w 0x12bc25688e90852 0x16b45a0403d8962 0x48c004827f015a 0x8e404a876708a6))) (q (q (w 0x23e40ae84090096 0xcfc01e802105ca 0x12c4257818d09ba 0x12b4495801f0c06) (w 0x20444c80390f6e 0x23c42fb88bb11d2 0x1e5400a81ff01e6 0x8e40c740098016)) (q (w 0x3cc00481590672 0x63447881ff0bee 0x20444c80390f6e 0x1e5400a88bb11d2) (w 0x2642382870016 0xd407981350109 0x1f40c681ff009a 0xe43db82870043))))) (q (q (q (q (w 0x1e5445d88e91132 0x5426e88f10016 0x240c487730102 0x260408847095a) (w 0x57432f801d0129 0xb9417688f917ee 0x21fc3b9809718b2 0xe43db818d11ba)) (q (w 0x7cc5db88e90102 0x23c42fb88bb1132 0x1e5400a81ff01e6 0x234042401d8016) (w 0x8401a803d984e 0x7fc079801d00fa 0x1edc0c688f109ba 0x20444c88470072))) (q (q (w 0x1e5400a88bb11d2 0x240414380090016 0x23a421484eb0e12 0xf2004c0091132) (w 0x7fc010803501e6 0x1dcc143807d031a 0xe43db80090312 0x226404088f1108e)) (q (w 0x1e5426e80151176 0x2610a88e90016 0x204004833f03e1 0x44c10f8c06803b) (w 0x12b425987b7031a 0x264a010c5f709ba 0x93405e8aad07d6 0x32c08f8a29011a)))) (q (q (q (w 0x47419b8387014a 0x1dcc3db804d0286 0x83c0bc81890302 0x17dc079801d0042) (w 0x2264478833f03fe 0x1e5426e80151176 0xa1c04080090016 0x8c14687b68013)) (q (w 0x22ec06d8a9705ca 0x8603e80c2803b 0x1e54004801d050d 0x211c00a88f10016) (w 0x7840d7401d8102 0x1e5445d88f10042 0x1dcc00a80090016 0x740c087b70312))) (q (q (w 0x20419f81f10102 0x23c40338286803b 0x74004800b0f2a 0x1142004c3db00ca) (w 0x13e45488b431846 0x65c11482870017 0x7dc45581e30f6e 0x2446380151176)) (q (w 0x863178286803b 0x11b40b585dd0105 0x9fc1be80b90076 0x72011c12d17ba) (w 0x211c04087950042 0x7600488c711e2 0x741d682dd050d 0x78c3db819711e2))))))) (q (q (q (q (q (q (w 0x2446388bb0f2a 0x7600a8081108e 0x18bc072806f0045 0x231c0cf81910992) (w 0x310a010c0f30012 0x8e27a84f907d6 0xb8c1db833d0089 0x1b34011862f11de)) (q (w 0x1edc3e78327120a 0xf2c07988f10042 0x5404088471176 0x24463801d033e) (w 0x117200ec02f07b6 0x860cb86390292 0x231c00e817f050d 0x78c3db40358012))) (q (q (w 0x20400a88bb006a 0x18e40114035908e 0x1e540cf83cb11e2 0x7400488c7006a) (w 0x740fb88aa803b 0x7610a80151176 0x1c200cc0090031 0x640f84023870a)) (q (w 0x14e40114019803a 0x38402c89208047 0x2d646114035813e 0x88c01a80a9015e) (w 0x65c0b8817509e6 0x4c0ba80a10226 0x65c08984c9066e 0x231c478801d002a)))) (q (q (q (w 0x4e45580190012 0x3bc2ba8903050d 0x26dc36987370a7e 0x7400488c702f6) (w 0x33c005403585de 0x694143800b8c5e 0x4c3db80350ee6 0x217c47488990f2a)) (q (w 0x2446388f1057a 0x962009c8ab0032 0x85c21b890d0466 0x310c01881a1180e) (w 0xedc235833d0036 0x2c4888bc90716 0x5140cf83cb01e6 0x22ac47882bd0026))) (q (q (w 0x6400e8009118e 0x310c3de40098bda 0x2e0d28639189e 0xbc004802911e1) (w 0x12c403681b88013 0x218c472884d095e 0x255402a401385a2 0x239442682730026)) (q (w 0x104168886305de 0xa64004879911da 0x218c0c3889d002a 0x484004879905a2) (w 0x562009c0150532 0x1ecc00cc0ab096a 0x18ac11a884104e6 0x2401680150176))))) (q (q (q (q (w 0x41400c87a48037 0xb443158923030a 0x7600480150176 0xc7c2c8812b0371) (w 0x6e2014cb6915e6 0xa601484ad12aa 0x24009801d05de 0x20cc2c28028803b)) (q (w 0x6c00482d1003a 0x32241a5401d8026 0x6e43da80ab063e 0x211442e82ef04e6) (w 0xb44009801b003a 0x6e00480150176 0x18ac00d801900fd 0x6e00482d10026))) (q (q (w 0x1e0401c80190ef1 0xb4400d87930f06 0x2ec009862b0582 0x2aa00dc009002a) (w 0x1eac0ea86cd0cda 0x61c13981b9136e 0x225c3c3885105de 0xb0400d88391122)) (q (w 0x2ec009802d05a2 0x5403c8009002a 0x6e00a83c88027 0x2200ec2d11431) (w 0x12c403640298372 0x9c44aa8511095e 0x14c400e82ef0052 0xbe004802d03da)))) (q (q (q (w 0x33401781870039 0xf4c00480130036 0xb040098a150026 0x17ac3cb401b8012) (w 0xf3200dc0130036 0xd9a00dc01b0026 0x4e00d80090026 0x6e00480150175)) (q (w 0x4c00d84910365 0x285c03282488037 0x4c00d80150012 0x6e16080088027) (w 0x4a00ec2d110a5 0x1f8c57840138bd6 0x2a427a84f91686 0x7c0e683f50252))) (q (q (w 0x541af89290176 0x4c2f5800909ba 0x2d0c0458450803f 0xbe11484f91522) (w 0x15d4028817b0f75 0x1f8c007848f0c16 0x2a4420c8b4304a6 0x4a405484f909ea)) (q (w 0x9c431f82ef07ea 0x2bcc20381da8063 0x1ec2fb84c91346 0xc416c81e30f5a) (w 0x124431f81b916f6 0x1374004802d06be 0x4c2f580150532 0x1ed200dc01b003e)))))) (q (q (q (q (q (w 0xfd40f18129005e 0x18fc16088a9108a 0x2426e835f0922 0x5414c801b0bd6) (w 0xd7a00dc013003e 0x4c00484dd1706 0x2200dc5eb0036 0x2d0c3f1401f85a2)) (q (w 0x2a427c84f50f32 0xddc1fa863f0252 0x2400a84dd06be 0x4e2f5801b0026) (w 0x218432080f31225 0x6e0048013003e 0x7200fcb290315 0x2405d84910036))) (q (q (w 0x18ac46b401b802a 0x24016887b1226 0x2200ec013028a 0x1cc42df402f8082) (w 0xbc4928b050aea 0x241c284291322 0x322018c53304e2 0x4c00f889d01e6)) (q (w 0x2a9a00fc0090052 0x38c32f88a717ee 0x8c080800300c2 0x14cc4268271020e) (w 0x16fa001c429070a 0x2494256857512ea 0xc4001802f0346 0x14cc00f84290a22)))) (q (q (q (w 0x4c0a2802d003a 0x9c400480bb0922 0x6c00a80790052 0xe144c884e6803b) (w 0x139a00fc02d11aa 0x12440a2801f0006 0xe470802d11aa 0x7400180651135)) (q (w 0x2ec009802900f2 0xe00d80150012 0x1ec3d6862b0031 0x22844de8029049e) (w 0xb400188ad0376 0x5400480bb0922 0x27ec48940038036 0xc47588a901e6))) (q (q (w 0x2405d84910026 0x3cc1fa4003802a 0x17dc00b4019817e 0x67c548807b007e) (w 0xc05f863f0032 0x17ac0098009002a 0x16d44fd86148007 0x179c2f580090006)) (q (w 0x22c403a88ca8007 0x4e08688488013 0x128c1d883e70c0d 0x59445a40158842) (w 0x66060888c802f 0x11aa00dc00d115d 0x3a00ec4711272 0xca00fca3d157e))))) (q (q (q (q (w 0xc1cb40298006 0xbe00180d0805b 0x9c0038875117d 0x1842018c003005e) (w 0x12da01ac0030626 0x5dc377848d0432 0x1e2c0c382651236 0x15d445f85f7006a)) (q (w 0x1b5c39b8b8117ce 0x10a42f8874b0e8e 0x22e413880190a82 0x6623181c5000e) (w 0xc01a83130001 0x18bc0b981ce8003 0x6403c838b117e 0xcc11580130062))) (q (q (w 0xacc07b8007002e 0xc0178065004e 0x4e001822a800f 0x4d200bc02d04a1) (w 0x2afc0ae804d184e 0xc0c980f70626 0xbcc17482668033 0xc60c3805113ee)) (q (w 0x2a7c0ba809b17b9 0xc440818159014a 0x137410784ad0542 0x64c15980651132) (w 0xc00c8795030e 0x643ca80310aea 0x16442c985950ee6 0x75401182e700c6)))) (q (q (q (w 0x14fc46e884d070a 0xe43db842904e2 0x23a403288990052 0x23c41158847002e) (w 0x19a401540318006 0x102400c87670b12 0x78401a8313031a 0x1da00cc0030bee)) (q (w 0xdc0f2828f0b4e 0xa84500858702b2 0x83c25682310206 0xc27d85f709ba) (w 0x234c00c8795030e 0x211c01c87b70062 0x226447488f10456 0x5c01480650566))) (q (q (w 0xc1cb80030532 0x24461d88d2802f 0x1edc082832711e2 0x22640008847025e) (w 0x24445ad81bf0456 0xfd400e847108d6 0x3dc014801700f2 0x6001829900ca)) (q (w 0x1c000839710bd 0xc1598027005e 0x19a40e481168003 0x178c00040078bbe) (w 0x660018358802f 0x7600181cb06a9 0x1a4023819d03b1 0x69c085801902c6))))))))) (q (q (q (q (q (q (w 0x7840c680f7021e 0x16a4561402b8006 0x7c3f480d71502 0x149200fc00303c2) (w 0xa44584402f86fa 0x5bc0b1861901a6 0x29c07b83d70732 0xc600185a712d2)) (q (w 0xce00180d10531 0xc8c049886f0699 0x5a4366870907c2 0x1e419784b30302) (w 0x41423982a5019a 0x7743ca4035864e 0x2c611830b11d2 0xacc42f83630ee6))) (q (q (w 0xc9c13e80030572 0xd41c588f11886 0x237444c82b310be 0xc07b800100ca) (w 0x18c13780228017 0x259c2e340358856 0x14e4218403783aa 0x544c04039870a)) (q (w 0x1b343a886e304d6 0xdc19283210072 0x61c012838f0962 0x1dcc015879505ee) (w 0x33429c8385006a 0x217c47888dd054a 0xe7200ac0030566 0x233c02b804f1222)))) (q (q (q (w 0xa94000801511a6 0x1edc478889901ee 0x19423980790016 0x2acc46140158006) (w 0x35c0e38a25157e 0x960018b1f026a 0x70c1bc829f0999 0x640b18025184e)) (q (w 0x1dcc02d801d17ba 0x143401a8023042e 0x180c32980f7054a 0x10a40a68795031a) (w 0x11cc03c80651132 0x217c47482710002 0x166200cc0030566 0x1cb40248245153a))) (q (q (w 0x126437886ed0dba 0x62405880530946 0x14fc15280cd00c6 0x108a00ec42904e2) (w 0xf4426b85a7027a 0x13ec00e8773003e 0x1e540c6801911a6 0x23a41388429029a)) (q (w 0x118c03c80150ca6 0x237407b80010c06 0xacc42f80651132 0x2c3db847311e2) (w 0x244400340158006 0x1e00180f70822 0x14fc02180631381 0x72c017401984e2))))) (q (q (q (q (w 0x18740cc8bdd024e 0x308c05389a3082e 0x85c1d480190ee6 0x4301850d03aa) (w 0xacc42f80651132 0x1e5401088e9184a 0xe2c3b38007025e 0x7600182b901ee)) (q (w 0x27412286790e59 0x19f439b80b50362 0x6436981d303a2 0x10c21680630306) (w 0x28c200cc2710a7e 0xc45ee809b02d6 0x1dcc61180a71346 0x7446984fb0032))) (q (q (w 0xfe40038795025e 0x65c612876711d2 0x5415c838b0042 0xcc239800b0f6e) (w 0x5c44c885f11e2 0x3dc15980650052 0x113400180010c06 0xc1cb8003002e)) (q (w 0x1e0a988aa8003 0x2e47880010585 0x2c0068099000d 0x407f80030002) (w 0x63406a82828017 0x56001811501e2 0x36000800d0585 0xaea00bc3130541)))) (q (q (q (w 0x75c0d4839515a2 0x4003401991a6 0x61c07640078006 0xa243ca86cd0e62) (w 0x1edc26a8115002a 0x642fb8533049e 0xa4003860311e2 0x23a445d884711ba)) (q (w 0x2462003c00b001a 0x63420081c90bbe 0x3c445d84d5022a 0x28ac5c040158006) (w 0x1e5400a87b70302 0x9c329849f029a 0x4455833f09ba 0xc47488990852))) (q (q (w 0xe0c065806a802b 0x23c2ef87730236 0xc7c0ac82a30ae6 0x58c00780050396) (w 0x3540c680110812 0x454078831314e2 0x3b2002c0031176 0x1e54250818713ea)) (q (w 0x2e043db84d5000a 0x14fc13888bb11ba 0x226421480011156 0x1e52002c5f70c06) (w 0x13b444484a10626 0x5c3ca400f8006 0x2f9c2ba800f030e 0x1b4c36a873712a2)))))) (q (q (q (w 0x23c400a85f7000a 0x1c44c853f0852 0x22ac42388e904e2 0xcfc014800b001a) (w 0x1600184dd0002 0x1400082b30789 0xacc42f40078006 0x160018005000e)) (q (w 0x14000800d035d 0x9a002c003072e 0x6c45540038006 0x2600488c6800f) (w 0x2e00085e5000d 0x22001c5e90005 0x46400140098242 0x4003800b11e2))) (q (w 0x407f80050012 0xb4000800702c2 0x26 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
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
  intro h12 h28 h44 h58 h59 h63 h64 h76 h92 h108 h110 h114 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2601304 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4023,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u92 Z1020 92),(R u37 Z1972 37),(R u121 Z3150 121)⟩,⟨⟨(R u76 Z187 76),Z4098,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1222,(R (R Z2217 u108 108) u123 123),Z3399⟩,⟨Z528,Z1532,(R u114 Z2586 114),Z3724⟩,⟨Z787,Z1765,(R u114 Z2792 114),Z3945⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4040,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1077 21),Z2022,(R Z3258 u123 123)⟩,⟨⟨Z332,Z4115,Z332,Z332⟩,Z1331,Z2342,Z3512⟩,⟨Z555,Z1554,Z2639,Z3810⟩,⟨Z818,Z1811,Z2840,Z3964⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4058,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1130 21),Z2050,Z3303⟩,⟨⟨Z403,Z4134,Z403,Z403⟩,(R u92 (R u76 Z1430 76) 92),Z2414,Z3577⟩,⟨(R Z669 u69 69),Z1609,Z2667,Z3858⟩,⟨Z921,(R Z1866 u108 108),Z2887,Z3983⟩⟩,⟨⟨⟨Z157,Z4077,Z157,Z157⟩,Z1180,Z2112,Z3326⟩,⟨⟨(R Z480 u12 12),Z4158,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u85 Z1493 85),Z2444,Z3651⟩,⟨Z747,(R u101 (R u65 Z1703 65) 101),(R u114 Z2689 114),Z3901⟩,⟨Z969,(R u37 Z1907 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4028,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1049 21),(R u101 Z1988 101),Z3199⟩,⟨⟨Z286,(R Z4102 u63 63),Z286,Z286⟩,Z1227,(R Z2222 u123 123),Z3452⟩,⟨(R Z534 u12 12),Z1539,(R (R u114 Z2592 114) u122 122),Z3758⟩,⟨Z797,Z1782,(R u114 Z2797 114),Z3950⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4045,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1085 21),Z2028,(R Z3263 u123 123)⟩,⟨⟨Z343,Z4120,Z343,Z343⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2348,Z3519⟩,⟨(R u92 (R u76 Z603 76) 92),(R Z1579 u63 63),(R Z2645 u123 123),Z3821⟩,⟨(R u21 (R u1 Z836 1) 21),Z1815,Z2850,Z3968⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4063,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1144 21),Z2054,Z3307⟩,⟨⟨(R u1 Z408 1),Z4139,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u92 Z1435 92),Z2418,Z3612⟩,⟨Z683,(R (R Z1628 u28 28) u64 64),(R u114 Z2677 114),Z3863⟩,⟨(R u114 Z927 114),(R u37 Z1873 37),Z2902,Z3987⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4081,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1191,(R (R (R Z2164 u108 108) u110 110) u122 122),Z3337⟩,⟨⟨Z491,Z4162,Z491,Z491⟩,Z1503,(R Z2459 u64 64),Z3658⟩,⟨Z763,Z1727,(R u37 (R u21 Z2710 21) 37),Z3906⟩,⟨Z982,(R u37 Z1913 37),(R u58 (R u57 Z2952 57) 58),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4032,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1062 85),(R u101 Z1998 101),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z293,Z4107,Z293,Z293⟩,(R u121 Z1271 121),(R u101 Z2317 101),Z3475⟩,⟨(R u76 Z543 76),Z1544,(R (R Z2615 u49 49) u59 59),Z3762⟩,⟨Z807,Z1797,Z2806,Z3956⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4049 u63 63),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1107 85),Z2042,Z3294⟩,⟨⟨(R Z352 u69 69),Z4124,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R Z1367 u25 25) u59 59),Z2387,Z3525⟩,⟨(R Z644 u5 5),Z1592,Z2653,Z3826⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1839 u44 44),Z2856,Z3972⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4067,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1158 85),Z2060,Z3315⟩,⟨⟨(R u65 Z449 65),Z4150,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 (R u76 Z1439 76) 92),Z2425,Z3616⟩,⟨Z697,(R u92 Z1644 92),Z2681,Z3873⟩,⟨Z941,(R u101 Z1889 101),Z2908,Z3993⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4085,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1200,(R (R (R Z2169 u108 108) u110 110) u122 122),Z3352⟩,⟨⟨(R u76 Z497 76),(R Z4166 u63 63),(R u76 Z497 76),(R u76 Z497 76)⟩,Z1513,(R (R Z2482 u108 108) u110 110),Z3665⟩,⟨Z773,(R u114 Z1750 114),(R u101 (R u85 Z2745 85) 101),Z3914⟩,⟨Z989,(R u101 Z1937 101),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),(R Z4015 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4036,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1068 85),Z2011,Z3241⟩,⟨⟨Z300,Z4111,Z300,Z300⟩,Z1288,Z2332,Z3505⟩,⟨(R u76 Z547 76),Z1548,(R (R Z2620 u49 49) u59 59),Z3786⟩,⟨Z812,Z1801,(R Z2832 u63 63),(R Z3960 u63 63)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4053,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1111 85),Z2046,Z3298⟩,⟨⟨Z380,Z4129,Z380,Z380⟩,(R Z1393 u123 123),Z2409,Z3568⟩,⟨Z657,Z1599,Z2657,Z3830⟩,⟨Z897,(R Z1843 u44 44),(R Z2881 u64 64),Z3979⟩⟩,⟨⟨⟨Z139,Z4072,Z139,Z139⟩,(R u85 Z1168 85),(R u121 Z2096 121),Z3319⟩,⟨⟨Z465,Z4154,Z465,Z465⟩,(R u85 Z1475 85),Z2429,Z3620⟩,⟨(R Z720 u110 110),(R u37 (R u1 Z1666 1) 37),(R u114 Z2685 114),Z3896⟩,⟨Z956,(R u101 Z1895 101),(R u121 Z2940 121),Z3997⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4092,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1216,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3388⟩,⟨Z503,Z1517,(R (R Z2487 u108 108) u110 110),Z3708⟩,⟨Z777,(R u114 Z1755 114),Z2768,Z3940⟩,⟨(R Z1014 u28 28),Z1958,(R u121 Z3137 121),Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4024,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1028,(R u101 Z1985 101),Z3158⟩,⟨⟨(R Z272 u5 5),Z4099,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1223,(R (R Z2219 u108 108) u123 123),Z3412⟩,⟨Z530,Z1533,(R (R u114 Z2588 114) u122 122),Z3746⟩,⟨Z791,Z1770,Z2793,Z3946⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4041,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1080 21),Z2023,(R Z3259 u123 123)⟩,⟨⟨Z333,Z4117,Z333,Z333⟩,(R Z1339 u122 122),Z2343,Z3514⟩,⟨Z556,Z1556,(R Z2641 u123 123),Z3811⟩,⟨(R u76 Z820 76),Z1812,Z2841,Z3965⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4060,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1140 21),Z2051,Z3304⟩,⟨⟨Z404,Z4136,Z404,Z404⟩,(R u92 Z1431 92),Z2415,Z3578⟩,⟨(R Z670 u69 69),Z1614,(R u114 Z2674 114),Z3860⟩,⟨(R u114 Z922 114),(R Z1868 u108 108),Z2893,Z3984⟩⟩,⟨⟨⟨Z160,(R Z4078 u63 63),Z160,Z160⟩,Z1182,Z2117,Z3327⟩,⟨⟨(R Z481 u12 12),Z4159,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1496,(R (R Z2456 u44 44) u64 64),Z3652⟩,⟨Z751,(R u101 (R u65 Z1704 65) 101),Z2690,Z3903⟩,⟨Z971,(R u37 Z1908 37),(R u58 (R u57 Z2947 57) 58),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4029,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1995 101),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z287,Z4103,Z287,Z287⟩,Z1229,Z2276,Z3458⟩,⟨(R u76 Z539 76),Z1541,(R (R u114 Z2593 114) u122 122),Z3759⟩,⟨(R Z798 u12 12),Z1785,(R u114 Z2798 114),Z3951⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4046,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1103 85),Z2029,Z3291⟩,⟨⟨Z344,Z4121,Z344,Z344⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2354,Z3521⟩,⟨(R u92 (R u76 Z608 76) 92),Z1583,(R Z2646 u123 123),Z3823⟩,⟨(R u21 (R u1 Z842 1) 21),Z1817,Z2851,Z3969⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4064 u63 63),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1154,Z2055,Z3309⟩,⟨⟨(R u65 Z434 65),(R Z4140 u63 63),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 (R u76 Z1436 76) 92),Z2420,Z3613⟩,⟨Z689,(R (R Z1629 u28 28) u64 64),Z2678,Z3864⟩,⟨(R u114 Z929 114),(R u37 Z1874 37),Z2903,Z3988⟩⟩,⟨⟨⟨Z173,Z4082,Z173,Z173⟩,Z1193,(R (R (R Z2166 u108 108) u110 110) u122 122),Z3339⟩,⟨⟨Z492,Z4163,Z492,Z492⟩,Z1504,(R (R Z2460 u44 44) u64 64),Z3660⟩,⟨Z768,(R Z1735 u50 50),(R u37 (R u21 Z2716 21) 37),Z3907⟩,⟨Z983,(R u101 Z1932 101),(R u58 (R u57 Z2953 57) 58),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4033 u63 63),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1064 85),(R u101 Z1999 101),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R Z294 u69 69),Z4108,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u121 Z1274 121),(R u101 Z2320 101),Z3488⟩,⟨(R u76 Z544 76),Z1545,(R (R Z2616 u49 49) u59 59),Z3763⟩,⟨(R u76 Z808 76),Z1798,Z2812,Z3957⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4050,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1108 85),Z2043,Z3295⟩,⟨⟨Z376,Z4126,Z376,Z376⟩,(R u92 Z1370 92),Z2389,Z3543⟩,⟨Z645,Z1595,Z2654,Z3827⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1840 u44 44),Z2858,Z3974⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4068,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1159 85),Z2062,Z3316⟩,⟨⟨(R u65 Z450 65),Z4151,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 (R u76 Z1440 76) 92),Z2426,Z3617⟩,⟨Z700,(R u92 Z1650 92),Z2682,Z3874⟩,⟨Z944,(R u101 Z1890 101),Z2909,Z3994⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4086,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1201,Z2170,Z3359⟩,⟨⟨(R u76 Z498 76),(R Z4167 u63 63),(R u76 Z498 76),(R u76 Z498 76)⟩,Z1514,(R (R Z2483 u108 108) u110 110),Z3666⟩,⟨Z774,(R u114 Z1752 114),(R u101 (R u85 Z2746 85) 101),Z3915⟩,⟨Z995,(R u101 Z1938 101),(R u92 Z3096 92),(R Z4016 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4037,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1069 85),Z2016,Z3245⟩,⟨⟨(R Z322 u5 5),Z4112,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u58 Z1306 58),Z2333,Z3508⟩,⟨(R u76 Z548 76),Z1549,Z2626,Z3789⟩,⟨Z813,Z1808,Z2837,Z3961⟩⟩,⟨⟨⟨Z87,Z4054,Z87,Z87⟩,(R u85 Z1112 85),Z2047,Z3299⟩,⟨⟨Z400,Z4130,Z400,Z400⟩,(R u92 (R u76 Z1423 76) 92),Z2411,Z3570⟩,⟨Z660,Z1600,Z2664,Z3831⟩,⟨Z900,(R Z1844 u44 44),(R Z2883 u64 64),(R Z3980 u63 63)⟩⟩,⟨⟨⟨Z141,Z4074,Z141,Z141⟩,(R u85 Z1169 85),(R u121 Z2100 121),Z3321⟩,⟨⟨Z466,Z4155,Z466,Z466⟩,(R u85 Z1481 85),Z2434,Z3632⟩,⟨(R Z721 u110 110),(R u37 (R u1 Z1672 1) 37),(R u114 Z2686 114),Z3897⟩,⟨Z959,(R u101 Z1898 101),(R u121 Z2941 121),Z3998⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4095,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1217,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3394⟩,⟨Z504,Z1525,(R u121 (R u114 Z2516 114) 121),Z3716⟩,⟨Z780,Z1756,(R Z2778 u50 50),Z3942⟩,⟨(R Z1015 u28 28),(R u37 Z1959 37),(R u121 Z3138 121),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4025,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1044 21),(R u101 Z1986 101),Z3178⟩,⟨⟨Z284,Z4100,Z284,Z284⟩,Z1224,(R (R Z2220 u108 108) u123 123),Z3428⟩,⟨Z531,Z1536,(R (R u114 Z2589 114) u122 122),Z3755⟩,⟨Z792,Z1773,Z2794,Z3948⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4043,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1081 21),Z2025,(R Z3260 u123 123)⟩,⟨⟨Z334,Z4118,Z334,Z334⟩,Z1341,Z2344,Z3515⟩,⟨(R u92 (R u76 Z597 76) 92),Z1558,(R Z2642 u123 123),Z3816⟩,⟨(R u76 Z821 76),Z1813,Z2842,Z3966⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4061,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1142 21),Z2052,Z3305⟩,⟨⟨Z405,Z4137,Z405,Z405⟩,(R u92 (R u76 Z1432 76) 92),Z2416,Z3579⟩,⟨Z671,Z1620,(R u114 Z2675 114),Z3861⟩,⟨(R u114 Z924 114),(R Z1869 u108 108),Z2894,Z3985⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4079,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1187,(R (R Z2139 u41 41) u44 44),Z3328⟩,⟨⟨(R u76 Z486 76),(R Z4160 u63 63),(R u76 Z486 76),(R u76 Z486 76)⟩,Z1500,(R Z2457 u44 44),Z3654⟩,⟨Z757,Z1712,Z2693,Z3904⟩,⟨Z980,(R u37 Z1910 37),(R u58 (R u57 Z2949 57) 58),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4030,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1060 85),(R u101 Z1996 101),(R Z3206 u122 122)⟩,⟨⟨Z288,Z4104,Z288,Z288⟩,Z1230,(R u37 Z2278 37),Z3467⟩,⟨(R u76 Z541 76),Z1542,Z2594,Z3760⟩,⟨(R u76 Z804 76),Z1788,Z2799,Z3952⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4047,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1104 85),Z2030,Z3292⟩,⟨⟨Z346,Z4122,Z346,Z346⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2382,Z3522⟩,⟨(R (R u76 Z613 76) u108 108),Z1588,Z2647,Z3824⟩,⟨(R u85 (R u65 Z862 65) 85),Z1818,Z2852,Z3970⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4065,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1156 85),Z2057,Z3312⟩,⟨⟨(R u65 Z437 65),Z4148,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 (R u76 Z1437 76) 92),Z2421,Z3614⟩,⟨Z691,(R (R Z1631 u28 28) u64 64),Z2679,Z3866⟩,⟨Z930,(R u37 Z1879 37),Z2905,Z3991⟩⟩,⟨⟨⟨Z174,Z4083,Z174,Z174⟩,Z1197,(R (R Z2167 u108 108) u122 122),Z3341⟩,⟨⟨Z495,(R Z4164 u63 63),Z495,Z495⟩,Z1511,(R (R Z2461 u44 44) u64 64),Z3661⟩,⟨Z771,(R Z1737 u50 50),(R u101 (R u85 Z2736 85) 101),Z3909⟩,⟨Z984,(R u101 Z1934 101),(R u58 (R u57 Z2956 57) 58),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4034,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1065 85),(R u101 Z2000 101),Z3239⟩,⟨⟨(R Z296 u69 69),Z4109,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1277 121),(R u101 Z2322 101),Z3491⟩,⟨(R u76 Z545 76),Z1546,(R (R Z2618 u49 49) u59 59),Z3764⟩,⟨(R u76 Z809 76),Z1799,Z2813,Z3958⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4051,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1109 85),Z2044,Z3296⟩,⟨⟨Z378,Z4127,Z378,Z378⟩,(R u92 Z1375 92),Z2400,Z3563⟩,⟨Z647,Z1597,Z2655,Z3828⟩,⟨Z883,Z1841,Z2859,Z3977⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4069,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1166 85),Z2063,Z3317⟩,⟨⟨Z455,Z4152,Z455,Z455⟩,(R u92 Z1442 92),Z2427,Z3618⟩,⟨Z718,(R u92 Z1651 92),Z2683,Z3875⟩,⟨Z945,(R u101 Z1891 101),Z2911,Z3995⟩⟩,⟨⟨⟨Z179,Z4089,Z179,Z179⟩,Z1202,Z2188,Z3372⟩,⟨(R u76 Z500 76),Z1515,(R (R Z2484 u108 108) u110 110),Z3668⟩,⟨Z775,Z1753,Z2753,Z3916⟩,⟨(R Z1011 u28 28),(R u101 Z1941 101),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4017⟩⟩⟩,⟨⟨⟨⟨Z35,Z4038,Z35,Z35⟩,(R u85 (R Z1075 u69 69) 85),Z2019,Z3246⟩,⟨⟨(R Z326 u5 5),(R Z4113 u63 63),(R Z326 u5 5),(R Z326 u5 5)⟩,(R (R Z1309 u25 25) u28 28),Z2340,Z3509⟩,⟨Z550,Z1552,Z2630,Z3791⟩,⟨(R u76 Z814 76),Z1809,Z2838,Z3962⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4055,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1128,Z2048,Z3301⟩,⟨⟨Z401,Z4131,Z401,Z401⟩,(R u92 (R u76 Z1426 76) 92),Z2412,Z3572⟩,⟨(R Z665 u69 69),Z1601,Z2665,Z3832⟩,⟨(R Z906 u50 50),Z1845,(R Z2884 u64 64),Z3981⟩⟩,⟨⟨⟨Z148,Z4075,Z148,Z148⟩,(R u85 Z1170 85),(R u121 Z2102 121),Z3322⟩,⟨⟨Z476,Z4156,Z476,Z476⟩,(R u85 Z1487 85),Z2435,Z3635⟩,⟨(R Z723 u110 110),(R u101 (R u65 Z1692 65) 101),(R u114 Z2687 114),Z3899⟩,⟨Z962,(R u101 (R Z1904 u69 69) 101),(R u121 Z2942 121),Z4000⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4096,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1218,(R (R Z2195 u44 44) u59 59),Z3395⟩,⟨Z512,Z1527,(R u114 Z2579 114),Z3721⟩,⟨Z781,(R u114 Z1758 114),(R u114 Z2790 114),Z3943⟩,⟨Z1016,(R u37 Z1960 37),(R u121 Z3143 121),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4027,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1046 21),(R u101 Z1987 101),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z285,(R Z4101 u63 63),Z285,Z285⟩,Z1226,(R (R Z2221 u108 108) u123 123),Z3447⟩,⟨Z532,Z1537,(R (R u114 Z2591 114) u122 122),Z3756⟩,⟨Z793,Z1774,(R u114 Z2796 114),Z3949⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4044,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1083 21),Z2026,(R Z3262 u123 123)⟩,⟨⟨Z335,Z4119,Z335,Z335⟩,Z1358,Z2345,Z3517⟩,⟨(R u92 (R u76 Z599 76) 92),Z1559,(R Z2644 u123 123),Z3820⟩,⟨(R u76 Z822 76),Z1814,Z2849,Z3967⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4062,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1143 21),Z2053,Z3306⟩,⟨⟨Z406,Z4138,Z406,Z406⟩,(R u92 (R u76 Z1434 76) 92),Z2417,Z3602⟩,⟨Z677,(R Z1627 u28 28),(R u114 Z2676 114),Z3862⟩,⟨(R u114 Z925 114),(R Z1870 u108 108),Z2897,Z3986⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4080,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1189,Z2152,Z3335⟩,⟨⟨(R u76 Z489 76),(R Z4161 u63 63),(R u76 Z489 76),(R u76 Z489 76)⟩,Z1501,(R (R Z2458 u44 44) u64 64),Z3656⟩,⟨Z761,Z1723,Z2698,Z3905⟩,⟨Z981,(R u37 Z1911 37),(R u58 (R u57 Z2950 57) 58),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4031,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1061 85),(R u101 Z1997 101),(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z290,Z4105,Z290,Z290⟩,(R u121 Z1268 121),(R u101 Z2316 101),Z3470⟩,⟨(R u76 Z542 76),Z1543,Z2613,Z3761⟩,⟨Z805,Z1796,Z2803,Z3954⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4048,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1105 85),Z2031,Z3293⟩,⟨⟨(R Z349 u69 69),(R Z4123 u63 63),(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1366 u28 28) u59 59),Z2383,Z3524⟩,⟨Z618,Z1589,Z2652,Z3825⟩,⟨(R u85 (R u65 Z868 65) 85),Z1822,Z2855,Z3971⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4066,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1157 85),Z2058,Z3314⟩,⟨⟨(R u65 Z443 65),Z4149,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 Z1438 92),Z2424,Z3615⟩,⟨Z692,(R (R Z1632 u28 28) u64 64),Z2680,Z3868⟩,⟨Z936,(R u37 (R Z1888 u5 5) 37),Z2907,Z3992⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4084,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1199,(R (R Z2168 u110 110) u122 122),Z3351⟩,⟨⟨(R u76 Z496 76),Z4165,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1512,Z2470,Z3663⟩,⟨Z772,Z1749,(R u101 (R u85 Z2742 85) 101),Z3911⟩,⟨Z985,(R u101 Z1935 101),Z3052,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4035,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1066 85),Z2009,Z3240⟩,⟨⟨(R Z298 u69 69),Z4110,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1282,(R Z2325 u110 110),Z3495⟩,⟨(R u76 Z546 76),Z1547,(R Z2619 u59 59),Z3784⟩,⟨(R u76 Z810 76),Z1800,(R Z2830 u63 63),Z3959⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4052,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1110 85),Z2045,Z3297⟩,⟨⟨Z379,Z4128,Z379,Z379⟩,Z1384,(R Z2408 u63 63),Z3564⟩,⟨Z648,Z1598,Z2656,Z3829⟩,⟨Z894,(R Z1842 u44 44),(R Z2880 u64 64),Z3978⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4070,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1167 85),(R u121 Z2093 121),Z3318⟩,⟨⟨Z459,(R Z4153 u63 63),Z459,Z459⟩,(R u21 Z1449 21),Z2428,Z3619⟩,⟨(R Z719 u110 110),Z1659,(R u114 Z2684 114),Z3881⟩,⟨Z954,(R u101 Z1894 101),(R u121 Z2939 121),Z3996⟩⟩,⟨⟨⟨Z180,Z4090,Z180,Z180⟩,Z1214,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3384⟩,⟨(R u76 Z501 76),Z1516,(R Z2486 u108 108),Z3670⟩,⟨Z776,(R u114 Z1754 114),Z2767,(R Z3917 u63 63)⟩,⟨(R Z1013 u28 28),(R Z1957 u110 110),(R u121 Z3132 121),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4039,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1076,Z2020,Z3247⟩,⟨⟨Z331,Z4114,Z331,Z331⟩,(R u92 Z1325 92),Z2341,Z3510⟩,⟨Z551,Z1553,Z2636,Z3792⟩,⟨(R u76 Z816 76),Z1810,Z2839,Z3963⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4056,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1129,Z2049,Z3302⟩,⟨⟨Z402,(R Z4132 u63 63),Z402,Z402⟩,(R u92 (R u76 Z1428 76) 92),Z2413,Z3574⟩,⟨(R Z666 u69 69),Z1606,Z2666,Z3854⟩,⟨(R Z908 u50 50),(R Z1865 u108 108),(R Z2885 u64 64),Z3982⟩⟩,⟨⟨⟨Z151,Z4076,Z151,Z151⟩,(R u85 Z1171 85),(R u121 Z2106 121),Z3325⟩,⟨⟨Z477,Z4157,Z477,Z477⟩,(R u85 Z1490 85),Z2437,Z3649⟩,⟨Z724,(R u101 (R u65 Z1698 65) 101),(R u114 Z2688 114),Z3900⟩,⟨Z968,Z1905,(R u121 Z2944 121),Z4003⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4097,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1220,Z2214,Z3397⟩,⟨Z525,Z1530,(R u114 Z2583 114),Z3722⟩,⟨Z785,Z1760,(R u114 Z2791 114),Z3944⟩,⟨Z1018,(R u37 Z1969 37),(R u121 Z3144 121),Z4022⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
