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
private def s2601304 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 126454441230366) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 57727649128487) (lf 745551) (lf 1080995317913600174)) (node (node (lf 918828892453707908) (lf 13087719478) (lf 918828892453707908) (lf 918828892453707908)) (lf 62125695672361) (lf 132505178579145) (lf 1157563659344150720)) (node (node (lf 10256632915856606773254) (lf 15033262176) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12819341499) (lf 1826911) (lf 3375425)) (node (lf 53328528793629) (lf 17248559295) (lf 62129454243913) (lf 3539313))) (node (node (node (lf 4630814725) (lf 13423108168) (lf 4630814725) (lf 4630814725)) (lf 1532077) (lf 14027432133) (lf 9445818464107209818288)) (node (node (lf 7674566190327676371080) (lf 126456722931776) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132504104607913) (lf 14430134419) (lf 3547567)) (node (node (lf 1237141) (lf 136355548954736) (lf 1237141) (lf 1237141)) (lf 68723570810925) (lf 123710025097375) (lf 3539273)) (node (lf 106113677910161) (lf 117111747322053) (lf 132506789404873) (lf 3506559))) (node (node (node (lf 13355786375) (lf 16912769148) (lf 13355786375) (lf 13355786375)) (lf 11879686285) (lf 14027448519) (lf 2039929)) (node (node (lf 14161240211) (lf 1925187) (lf 14161240211) (lf 14161240211)) (lf 12685058213) (lf 188022327394326) (lf 3227941)) (node (lf 981886983818403986) (lf 139100905971869) (lf 140752589668560) (lf 3539287)) (node (lf 1351717) (lf 98531217785703672605851654) (lf 1941739) (lf 15771762704))) (node (node (node (lf 11342520453) (lf 100067638165556) (lf 11342520453) (lf 11342520453)) (lf 12819243183) (lf 53331750395977) (lf 25636487262)) (node (node (lf 12147990677) (lf 117661971955796) (lf 12147990677) (lf 12147990677)) (lf 16711688375) (lf 14698569883) (lf 3440941)) (node (lf 720662262378037388) (lf 106115691405471) (lf 61029942616135) (lf 3539303)) (node (lf 56627600613383) (lf 40136939708425) (lf 15906480301) (lf 126454307012636)))) (node (node (node (node (lf 1597573) (lf 138549069316126) (lf 1597573) (lf 1597573)) (lf 10920940892388331929636) (lf 1794253) (lf 13577312605488510992464)) (node (node (lf 96217938927759) (lf 123157516910646) (lf 96217938927759) (lf 96217938927759)) (lf 62125695639569) (lf 132505178579089) (lf 3187075)) (node (node (lf 14429642899) (lf 138553498501216) (lf 14429642899) (lf 14429642899)) (lf 9224227824150620029082) (lf 6510338135) (lf 3506497)) (node (lf 53328528777233) (lf 9445602264933595480224) (lf 57731273269289) (lf 3449251))) (node (node (node (lf 11074117765) (lf 14362632278) (lf 11074117765) (lf 11074117765)) (lf 1925295) (lf 13758931085) (lf 2056403)) (node (node (lf 7674638256168252833928) (lf 136352327729216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8855301943827497320616) (lf 6241820741) (lf 3391763)) (node (lf 1220745) (lf 106115557187741) (lf 1008928926708973726) (lf 3260747)) (node (lf 12953329821) (lf 13490495621) (lf 16712081641) (lf 10939924496))) (node (node (node (lf 13356032135) (lf 11274838056) (lf 13356032135) (lf 13356032135)) (lf 15906218149) (lf 14966972615) (lf 16980599003)) (node (node (lf 46731190509587) (lf 16644595832) (lf 46731190509587) (lf 46731190509587)) (lf 1499191) (lf 122060220809414) (lf 3326247)) (node (lf 51129505521691) (lf 1564735) (lf 1153045214564843680) (lf 3318163)) (node (lf 10773132750418740527108) (lf 127008023060679) (lf 1941613) (lf 86871887822876))) (node (node (node (lf 13490266249) (lf 109963242962996) (lf 13490266249) (lf 13490266249)) (lf 11745419407) (lf 62128917192777) (lf 210014103650366)) (node (node (lf 14295670933) (lf 15772319828) (lf 14295670933) (lf 14295670933)) (lf 12953493673) (lf 68725987057755) (lf 3473717)) (node (lf 846764701413179532) (lf 864796144299327662) (lf 1612345848116068390) (lf 3309933)) (node (lf 96218610196615) (lf 12101424440460528091144) (lf 7584211047) (lf 10603487262)))) (node (node (node (node (lf 1335443) (lf 12080930868) (lf 1335443) (lf 1335443)) (lf 11879653543) (lf 1053962173398220994) (lf 13577312604388730732592)) (node (node (lf 113811198828687) (lf 136351656640566) (lf 113811198828687) (lf 113811198828687)) (lf 106114751783057) (lf 132506252353681) (lf 3260675)) (node (node (lf 12282159239) (lf 136354877866086) (lf 12282159239) (lf 12282159239)) (lf 33539064504349) (lf 6376087639) (lf 3162439)) (node (lf 10625756950164884652048) (lf 1614019) (lf 66527500509225) (lf 3187075))) (node (node (node (lf 13221798021) (lf 15436374118) (lf 13221798021) (lf 13221798021)) (lf 7315267629) (lf 5436465223) (lf 1728691)) (node (node (lf 1234000593027235859) (lf 14227767363) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 12148170899) (lf 14295908500) (lf 3277079)) (node (lf 32437673631771) (lf 139100906021021) (lf 53332690051153) (lf 3359055)) (node (lf 15100813457) (lf 14295801989) (lf 16712016041) (lf 105562780467216))) (node (node (node (lf 40134925950981) (lf 117659019165736) (lf 40134925950981) (lf 40134925950981)) (lf 8707709976289488437388) (lf 14966972559) (lf 68726792364093)) (node (node (lf 10182981046450943836164) (lf 117661166649416) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 170427993604118) (lf 999917328870719638) (lf 3506473)) (node (lf 33537050976269) (lf 35738356211743) (lf 15906709669) (lf 3473761)) (node (lf 11342749829) (lf 118211393151111) (lf 16980517101) (lf 98966515908636))) (node (node (node (lf 95118293082253) (lf 126455917625396) (lf 95118293082253) (lf 95118293082253)) (lf 16040452239) (lf 101553310987325458780586000) (lf 141304224686305)) (node (node (lf 1237015) (lf 123159664394326) (lf 1237015) (lf 1237015)) (lf 1581225) (lf 53332555767837) (lf 3424567)) (node (lf 122606218076311) (lf 35738221944865) (lf 131407143297191) (lf 3285391)) (node (lf 127005875364007) (lf 114912455614661) (lf 7449927759) (lf 100066161770526)))) (node (node (node (node (lf 1409359877) (lf 12886237248) (lf 1409359877) (lf 1409359877)) (lf 8560081976655523119240) (lf 7315497029) (lf 141303419314353)) (node (node (lf 82209907429036952849055752) (lf 109964048269376) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132503030833321) (lf 14430150867) (lf 3416479)) (node (node (lf 118208171532435) (lf 16643981419) (lf 118208171532435) (lf 118208171532435)) (lf 68723839311925) (lf 123710025195735) (lf 3408201)) (node (lf 123705863954589) (lf 1613893) (lf 16712016103) (lf 3383707))) (node (node (node (lf 4764917767) (lf 16107462768) (lf 4764917767) (lf 4764917767)) (lf 7315234829) (lf 7449731143) (lf 991285)) (node (node (lf 10403111059) (lf 15033172035) (lf 10403111059) (lf 10403111059)) (lf 6863008549520194945170) (lf 1761367) (lf 3211553)) (node (lf 120407194837147) (lf 139101174472877) (lf 12986944728738600452128) (lf 3408215)) (node (lf 1351843) (lf 56630687899719) (lf 136904835670185) (lf 116557896908816))) (node (node (node (lf 110510650499207) (lf 15771959336) (lf 110510650499207) (lf 110510650499207)) (lf 7449485359) (lf 53331750412361) (lf 1153060609606910140)) (node (node (lf 99516339626131) (lf 15772221512) (lf 99516339626131) (lf 99516339626131)) (lf 12282405033) (lf 1558297154291458074) (lf 3244331)) (node (lf 86322065875085) (lf 4228341815) (lf 127558517031076) (lf 3359079)) (node (lf 1368103) (lf 8486430125394151096454) (lf 139104396091565) (lf 109961632350236))) (node (node (node (lf 112710479093893) (lf 136351522422836) (lf 112710479093893) (lf 112710479093893)) (lf 62125695688745) (lf 132506252353743) (lf 141303956250817)) (node (node (lf 30238650327047) (lf 131955757547606) (lf 30238650327047) (lf 30238650327047)) (lf 1116998272919437480) (lf 68725718556701) (lf 3391803)) (node (lf 8191210140627843104918) (lf 11806208975238779502624) (lf 1071984270166769830) (lf 3441009)) (node (lf 8486322024707362447522) (lf 1044945627757707400) (lf 132507192058031) (lf 109961766567966))))) (node (node (node (node (node (lf 1106053) (lf 15771877406) (lf 1106053) (lf 1106053)) (lf 26940786647049) (lf 12175328519692063703106) (lf 1076488969238724782)) (node (node (lf 87420906365063) (lf 109963377180726) (lf 87420906365063) (lf 87420906365063)) (lf 62126769446957) (lf 114912724066449) (lf 1157563658807279808)) (node (node (lf 10256777031044682629126) (lf 15772418144) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12685107355) (lf 53332690034775) (lf 3408193)) (node (lf 35736342749201) (lf 12953559217) (lf 62129454243881) (lf 3252619))) (node (node (node (lf 9463472261) (lf 14227767331) (lf 9463472261) (lf 9463472261)) (lf 1925293) (lf 15906513101) (lf 9445818464106941382832)) (node (node (lf 7674638247921714299016) (lf 12885778496) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030800529) (lf 14698569875) (lf 3383707)) (node (node (lf 1319063) (lf 138554572243056) (lf 1319063) (lf 1319063)) (lf 95509714830349899919622172) (lf 122610245099679) (lf 3162443)) (node (lf 123705863954577) (lf 13758963909) (lf 136904835915977) (lf 3539327))) (node (node (node (lf 13355835527) (lf 98967321215016) (lf 13355835527) (lf 13355835527)) (lf 15906250925) (lf 14966989007) (lf 25233924200)) (node (node (lf 7748434236364146507923) (lf 16107044931) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148056213) (lf 1540282755446259734) (lf 3309861)) (node (lf 981886983952621714) (lf 139100905906333) (lf 123709957996704) (lf 3391835)) (node (lf 29140078370853) (lf 118211393167559) (lf 1958123) (lf 131951059927056))) (node (node (node (lf 13490004101) (lf 105565196386356) (lf 13490004101) (lf 13490004101)) (lf 11879702671) (lf 62127843418185) (lf 25636487230)) (node (node (lf 14295474325) (lf 123159530176596) (lf 14295474325) (lf 14295474325)) (lf 1499305) (lf 16846119067) (lf 3375413)) (node (lf 846764701413228692) (lf 106115691307167) (lf 61029808136231) (lf 3178857)) (node (lf 56628540137479) (lf 57729796874311) (lf 139104127393965) (lf 131951865233436)))) (node (node (node (node (lf 1204359) (lf 11274616867) (lf 1204359) (lf 1204359)) (lf 10920940888539839889416) (lf 1695939) (lf 13577312605488510992432)) (node (node (lf 113810124972175) (lf 126456051843126) (lf 113810124972175) (lf 113810124972175)) (lf 62126769446929) (lf 132506252353737) (lf 3195139)) (node (node (lf 10671546503) (lf 15435915366) (lf 10671546503) (lf 10671546503)) (lf 1548349) (lf 53332690001951) (lf 3522881)) (node (lf 53330676293661) (lf 1597507) (lf 66528037642313) (lf 3473785))) (node (node (node (lf 13221601413) (lf 15033172003) (lf 13221601413) (lf 13221601413)) (lf 1053944579064430754) (lf 15906480269) (lf 2056371)) (node (node (lf 1204243) (lf 138551351017536) (lf 1204243) (lf 1204243)) (lf 8855301943827497320592) (lf 1531274456545656852) (lf 3490067)) (node (lf 1319049) (lf 139101174472891) (lf 1008928926708908190) (lf 3293515)) (node (lf 15100813469) (lf 14295867589) (lf 16175145161) (lf 92368640737296))) (node (node (node (lf 7305658333200028598407) (lf 13087604776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12684992653) (lf 16040714439) (lf 16980598971)) (node (node (lf 29139004465157) (lf 16912449603) (lf 29139004465157) (lf 29139004465157)) (lf 34638307581975) (lf 122060220809366) (lf 3375401)) (node (lf 33537319477269) (lf 35738356244535) (lf 140752589553824) (lf 3375457)) (node (lf 95119098552453) (lf 118210990497927) (lf 62129722466349) (lf 10469269532))) (node (node (node (lf 7379454313395251101828) (lf 116560312827956) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040452263) (lf 53331750363153) (lf 141304224751857)) (node (node (lf 117108525670533) (lf 131955623329876) (lf 117108525670533) (lf 117108525670533)) (lf 1581237) (lf 53332555816989) (lf 3522869)) (node (lf 1302559) (lf 1581121) (lf 13208364209916567142438) (lf 3342701)) (node (lf 127005338443943) (lf 12101532526851584983048) (lf 62129856897103) (lf 10940039198)))) (node (node (node (node (lf 1597587) (lf 12214255651) (lf 1597587) (lf 1597587)) (lf 97318121824393) (lf 6241787981) (lf 141303419363565)) (node (node (lf 927837190414786694) (lf 138550679928886) (lf 927837190414786694) (lf 927837190414786694)) (lf 132504104607919) (lf 8855446076609906966728) (lf 3293443)) (node (node (lf 14429642887) (lf 138553901154406) (lf 14429642887) (lf 14429642887)) (lf 68723570860085) (lf 6376087583) (lf 3227975)) (node (lf 10805829789) (lf 1630403) (lf 13282196226605860044872) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 1925155) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4094009381) (lf 6376005711) (lf 137454121795762)) (node (node (lf 10134659219) (lf 14228676692) (lf 10134659219) (lf 10134659219)) (lf 12550856883) (lf 117112082825364) (lf 3326231)) (node (lf 10404369013426501156891) (lf 106115557138605) (lf 53332690051105) (lf 3211601)) (node (lf 15101075617) (lf 7822338331541218279556) (lf 15638012073) (lf 9664225296))) (node (node (node (lf 40134926016521) (lf 123156577386536) (lf 40134926016521) (lf 40134926016521)) (lf 1433647) (lf 16040714383) (lf 141304224768189)) (node (node (lf 10537312403) (lf 123158724870216) (lf 10537312403) (lf 10537312403)) (lf 1396149973036613654) (lf 1794139) (lf 3522857)) (node (lf 51131384569869) (lf 4362592311) (lf 15906414757) (lf 3490145)) (node (lf 12148121765) (lf 127007486173319) (lf 16175177933) (lf 100066027552796))) (node (node (node (lf 112710479126669) (lf 12080472116) (lf 112710479126669) (lf 112710479126669)) (lf 8781505959783715618958) (lf 123709085573321) (lf 141304224686273)) (node (node (lf 30238650327059) (lf 126458199326806) (lf 30238650327059) (lf 30238650327059)) (lf 16711688361) (lf 68725987057741) (lf 3473719)) (node (lf 122608365592731) (lf 11806208975238779502624) (lf 1071984270166999238) (lf 3309935)) (node (lf 127005338427527) (lf 110514274869385) (lf 7449927727) (lf 105563719991326)))) (node (node (node (node (lf 4630585349) (lf 1335363) (lf 4630585349) (lf 4630585349)) (lf 385069) (lf 7315628109) (lf 9445818464107210014928)) (node (node (lf 97316511015053) (lf 116561118134336) (lf 97316511015053) (lf 97316511015053)) (lf 106114751766673) (lf 14698586323) (lf 3449251)) (node (node (lf 118208171532423) (lf 16644923512) (lf 118208171532423) (lf 118208171532423)) (lf 35738221912093) (lf 123710025195679) (lf 3424585)) (node (lf 10805829777) (lf 46734412161093) (lf 15638257865) (lf 3408255))) (node (node (node (lf 4765048839) (lf 16643981347) (lf 4765048839) (lf 4765048839)) (lf 90673421238059478307602444) (lf 5302181903) (lf 1024085)) (node (node (lf 12013723795) (lf 15033983072) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 52232641372183) (lf 3244321)) (node (lf 120407194820755) (lf 139101174472861) (lf 1585320401457250336) (lf 3424599)) (node (lf 1368227) (lf 47833655336967) (lf 9150666052579047833768) (lf 117657408552976))) (node (node (node (lf 11342520455) (lf 131952670539816) (lf 11342520455) (lf 11342520455)) (lf 7449468967) (lf 62127843434569) (lf 140754468946108)) (node (node (lf 117108525670547) (lf 131954818023496) (lf 117108525670547) (lf 117108525670547)) (lf 1499317) (lf 14967070931) (lf 3260715)) (node (lf 103914386186389) (lf 4228341791) (lf 129757540286628) (lf 3424615)) (node (lf 30239724216359) (lf 8486466154191170060422) (lf 132507057627309) (lf 116558702215196))) (node (node (node (lf 112711552966797) (lf 138550545711156) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622097) (lf 123709085573265) (lf 141303956119745)) (node (node (lf 47830836371463) (lf 136353804124246) (lf 47830836371463) (lf 47830836371463)) (lf 4228358203) (lf 105181121531399715726983244) (lf 3440955)) (node (lf 8191210140627843072142) (lf 1441187619047604256) (lf 1071983720075411622) (lf 3457393)) (node (lf 8486285992611741450374) (lf 1044949476249747592) (lf 132507191861423) (lf 116558836432926))))) (node (node (node (node (node (lf 1204357) (lf 131951999451166) (lf 1204357) (lf 1204357)) (lf 57727649128457) (lf 1695949) (lf 1974385)) (node (node (lf 96216999387271) (lf 116560447045686) (lf 96216999387271) (lf 96216999387271)) (lf 35737416572945) (lf 132506252353741) (lf 1157561459784024256)) (node (node (lf 10671546515) (lf 131956428636256) (lf 10671546515) (lf 10671546515)) (lf 12819325083) (lf 6510338139) (lf 3440961)) (node (lf 53330676293663) (lf 12953559201) (lf 66527500755017) (lf 3375481))) (node (node (node (lf 11074084997) (lf 14228414548) (lf 11074084997) (lf 11074084997)) (lf 1433763) (lf 14027432077) (lf 9445818463007429755056)) (node (node (lf 7674638256168252850316) (lf 15772155968) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607889) (lf 8043744303020015894674) (lf 3457297)) (node (node (lf 1237129) (lf 138555109113976) (lf 1237129) (lf 1237129)) (lf 95509714816837451367415836) (lf 122609976598687) (lf 3195211)) (node (lf 123708011454623) (lf 14295834821) (lf 136904835915945) (lf 85771570872336))) (node (node (node (lf 11208417415) (lf 100066832859176) (lf 11208417415) (lf 11208417415)) (lf 12684992677) (lf 16040730831) (lf 17249018089)) (node (node (lf 1220629) (lf 16107724912) (lf 1220629) (lf 1220629)) (lf 103915996881045) (lf 1540282755446259734) (lf 3211559)) (node (lf 1286173) (lf 7084401006900703232156) (lf 140752589668512) (lf 3440987)) (node (lf 29139809902597) (lf 127007486189767) (lf 1925347) (lf 136349106503696))) (node (node (node (lf 11342585993) (lf 12080144436) (lf 11342585993) (lf 11342585993)) (lf 16040468655) (lf 62128917192781) (lf 25636356158)) (node (node (lf 12147925125) (lf 126458065109076) (lf 12147925125) (lf 12147925125)) (lf 16711606441) (lf 1126021967331868826) (lf 3391797)) (node (lf 846764701413228684) (lf 105015911309471) (lf 1612349146718330950) (lf 3342697)) (node (lf 88859811084653856798556166) (lf 44535120453641) (lf 9298240007368015970476) (lf 136349911810076)))) (node (node (node (node (lf 1335431) (lf 11275624488) (lf 1335431) (lf 1335431)) (lf 10920940892388331929608) (lf 1794255) (lf 13577312605488510795824)) (node (node (lf 96217938911367) (lf 15772074038) (lf 96217938911367) (lf 96217938911367)) (lf 97318524493969) (lf 123709085524113) (lf 3227907)) (node (node (lf 12282224791) (lf 15772467302) (lf 12282224791) (lf 12282224791)) (lf 35738222026805) (lf 6510338127) (lf 3547567)) (node (lf 53330676293649) (lf 565315) (lf 66528037642281) (lf 3506553))) (node (node (node (lf 11074183301) (lf 15033720928) (lf 11074183301) (lf 11074183301)) (lf 1417261) (lf 1062963875027648652) (lf 1859795)) (node (node (lf 1543675923) (lf 13422362691) (lf 1543675923) (lf 1543675923)) (lf 12282405043) (lf 117112149942421) (lf 3178773)) (node (lf 87970997764232) (lf 103916399665309) (lf 1008928926440472734) (lf 3342667)) (node (lf 106113677893777) (lf 117111747289221) (lf 16175145129) (lf 98965710602256))) (node (node (node (lf 1122313) (lf 109962437656616) (lf 1122313) (lf 1122313)) (lf 15906349229) (lf 13893165199) (lf 16846119099)) (node (node (lf 46731190509573) (lf 16913031292) (lf 46731190509573) (lf 46731190509573)) (lf 170428463505446) (lf 118211594469526) (lf 3424553)) (node (lf 51129505521685) (lf 4362592315) (lf 1892579) (lf 3408225)) (node (lf 11611218085) (lf 127007083520135) (lf 13429788193594314407980) (lf 10940022812))) (node (node (node (lf 1155085) (lf 117659824472116) (lf 1155085) (lf 1155085)) (lf 12819226767) (lf 62127843385361) (lf 141304224751841)) (node (node (lf 117110136348821) (lf 136353669906516) (lf 117110136348821) (lf 117110136348821)) (lf 1482921) (lf 53332555767885) (lf 3359031)) (node (lf 34636831121431) (lf 35738356260897) (lf 128108608413863) (lf 3211631)) (node (lf 127005875314855) (lf 12101532530700077023240) (lf 7584211023) (lf 92369580261406)))) (node (node (node (node (lf 873787397950718084) (lf 12215148598) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879653541) (lf 7315529805) (lf 141303419363537)) (node (node (lf 1187857) (lf 12885450816) (lf 1187857) (lf 1187857)) (lf 132503030849681) (lf 8855378520966094717072) (lf 3326211)) (node (node (lf 14429905047) (lf 16107044971) (lf 14429905047) (lf 14429905047)) (lf 35738221977645) (lf 6376054863) (lf 3293511)) (node (lf 88521357631633) (lf 1728707) (lf 13282196226605860044840) (lf 3416479))) (node (node (node (lf 1105927) (lf 1925283) (lf 1105927) (lf 1105927)) (lf 7315234853) (lf 7449747535) (lf 1024121)) (node (node (lf 10403094675) (lf 14362001475) (lf 10403094675) (lf 10403094675)) (lf 12282388627) (lf 117112082825364) (lf 3277083)) (node (lf 87421711769747) (lf 139101174472885) (lf 1585320401457348688) (lf 3391829)) (node (lf 303139) (lf 1630279) (lf 136905372803273) (lf 13087408144))) (node (node (node (lf 9731907719) (lf 126455112319016) (lf 9731907719) (lf 9731907719)) (lf 3288719399) (lf 8781650092566125265038) (lf 141304224653501)) (node (node (lf 12147925139) (lf 126457259802696) (lf 12147925139) (lf 12147925139)) (lf 12819292339) (lf 6376104027) (lf 3162411)) (node (lf 85837127663780156267462668) (lf 4362592303) (lf 129757943185604) (lf 3514795)) (node (lf 12148056197) (lf 127008023044231) (lf 16175177901) (lf 105563585773596))) (node (node (node (lf 112711552868493) (lf 15772057652) (lf 112711552868493) (lf 112711552868493)) (lf 1450033) (lf 132505178595529) (lf 141304224555201)) (node (node (lf 47830836371475) (lf 14362173526) (lf 47830836371475) (lf 47830836371475)) (lf 2040001) (lf 53332555702301) (lf 3506487)) (node (lf 7010483411371519295630) (lf 1441187619047702576) (lf 1071984270166999206) (lf 3342703)) (node (lf 127005875298439) (lf 1044949476249747652) (lf 110620845065368920025317422) (lf 10603749406)))) (node (node (node (node (lf 2483200005) (lf 1597603) (lf 2483200005) (lf 2483200005)) (lf 10994736881380318609442) (lf 6241755149) (lf 9445818464107210014896)) (node (node (lf 114908697043081) (lf 117660629778496) (lf 114908697043081) (lf 114908697043081)) (lf 132504104607917) (lf 14295916691) (lf 3482023)) (node (node (lf 118209782210711) (lf 16912449643) (lf 118209782210711) (lf 118209782210711)) (lf 68723839311901) (lf 123710025162959) (lf 3457353)) (node (lf 12953329823) (lf 46734143692805) (lf 15638257833) (lf 3441023))) (node (node (node (lf 10134560903) (lf 16644333688) (lf 10134560903) (lf 10134560903)) (lf 11879686309) (lf 7449862223) (lf 1024053)) (node (node (lf 14161207443) (lf 15435874371) (lf 14161207443) (lf 14161207443)) (lf 1387141674136010772) (lf 188022797295686) (lf 3326241)) (node (lf 120409073901723) (lf 103915996946589) (lf 1585320401323032608) (lf 3473751)) (node (lf 1466531) (lf 56630687883271) (lf 893035) (lf 123154966773776))) (node (node (node (lf 13490004103) (lf 136350717116456) (lf 13490004103) (lf 13490004103)) (lf 7449600047) (lf 62128917192783) (lf 139105000063164)) (node (node (lf 117110136283283) (lf 136352864600136) (lf 117110136283283) (lf 117110136283283)) (lf 16711606453) (lf 16846151899) (lf 3309867)) (node (lf 103914654638229) (lf 4228309039) (lf 129757942939812) (lf 3457383)) (node (lf 30239321546759) (lf 8486466157489704943750) (lf 16980484301) (lf 117658213859356))) (node (node (node (lf 774704907479523460) (lf 105565330604086) (lf 774704907479523460) (lf 774704907479523460)) (lf 62126769446959) (lf 132505178595473) (lf 141303419248833)) (node (node (lf 47832447049751) (lf 138552827412566) (lf 47832447049751) (lf 47832447049751)) (lf 4094124059) (lf 105181121531399715726917660) (lf 3277117)) (node (lf 1318945) (lf 1441187618913386528) (lf 1908841) (lf 3482023)) (node (lf 1384489) (lf 1044949476249731208) (lf 131407143362735) (lf 117658348077086))))) (node (node (node (node (node (lf 1335429) (lf 136350046027806) (lf 1335429) (lf 1335429)) (lf 10920688686960707141640) (lf 1679555) (lf 62129856946257)) (node (node (lf 113809185431687) (lf 117659958689846) (lf 113809185431687) (lf 113809185431687)) (lf 62126769446953) (lf 123709085556881) (lf 3162371)) (node (node (lf 12282159251) (lf 136354475212896) (lf 12282159251) (lf 12282159251)) (lf 12550824091) (lf 53332690001999) (lf 3473729)) (node (lf 35736342732817) (lf 17248559281) (lf 66527500754985) (lf 3424633))) (node (node (node (lf 13221568645) (lf 14362001443) (lf 13221568645) (lf 13221568645)) (lf 1532079) (lf 15906480325) (lf 2056419)) (node (node (lf 7674638256168252850312) (lf 131954281152576) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7084346957107568115856) (lf 1744981) (lf 3522833)) (node (lf 1319061) (lf 106115557187765) (lf 1008928926708973774) (lf 3244363)) (node (lf 10805813393) (lf 117111478853765) (lf 128108608430249) (lf 86871082516496))) (node (node (node (lf 13355901063) (lf 105564391079976) (lf 13355901063) (lf 13355901063)) (lf 11611185293) (lf 14027448463) (lf 17181909224)) (node (node (lf 29139004465171) (lf 16643981379) (lf 29139004465171) (lf 29139004465171)) (lf 846776247694688404) (lf 122609976533143) (lf 3309863)) (node (lf 33537319477275) (lf 9298023808194401697964) (lf 1153045214564843680) (lf 3277149)) (node (lf 10773096719422698307588) (lf 113812943986823) (lf 2056427) (lf 138548129792016))) (node (node (node (lf 13490069641) (lf 13087703092) (lf 13490069641) (lf 13490069641)) (lf 12819226791) (lf 53331750395921) (lf 210014103650366)) (node (node (lf 14295408773) (lf 14227955796) (lf 14295408773) (lf 14295408773)) (lf 2039991) (lf 53332555817045) (lf 3424565)) (node (lf 846763051944411276) (lf 105015642808479) (lf 1612349146718330918) (lf 3178861)) (node (lf 88859811120685952352403462) (lf 12101532530700077023300) (lf 1957999) (lf 138548935098396)))) (node (node (node (node (lf 1597575) (lf 12080021539) (lf 1597575) (lf 1597575)) (lf 10920940892388331913224) (lf 1794243) (lf 13577312605488242360368)) (node (node (lf 113810124955783) (lf 131953610063926) (lf 113810124955783) (lf 113810124955783)) (lf 132503030849705) (lf 132505178546321) (lf 3252619)) (node (node (lf 14429708439) (lf 131956831289446) (lf 14429708439) (lf 14429708439)) (lf 35738222026781) (lf 6510338079) (lf 3178821)) (node (lf 10625612834976808796176) (lf 581699) (lf 62129453998121) (lf 3539321))) (node (node (node (lf 13221666949) (lf 15435874339) (lf 13221666949) (lf 13221666949)) (lf 4094042157) (lf 1695823) (lf 1859763)) (node (node (lf 1812127763) (lf 13423370312) (lf 1812127763) (lf 1812127763)) (lf 12550840499) (lf 14295908548) (lf 3211543)) (node (lf 1269787) (lf 139100906021045) (lf 1843297) (lf 3391821)) (node (lf 12953329809) (lf 13758931077) (lf 16712016073) (lf 100065222246416))) (node (node (node (lf 40134925950983) (lf 116559507521576) (lf 40134925950983) (lf 40134925950983)) (lf 15906218125) (lf 16040845519) (lf 2072701)) (node (node (lf 10182836931262867980292) (lf 116561655005256) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 170428463505430) (lf 122060220711062) (lf 3457321)) (node (lf 51131384602653) (lf 35738356211759) (lf 15906709701) (lf 3440993)) (node (lf 12148088997) (lf 127008023109831) (lf 13429788191944845393964) (lf 92369446043676))) (node (node (node (lf 86321394720901) (lf 123157382692916) (lf 86321394720901) (lf 86321394720901)) (lf 16040583343) (lf 62128917192721) (lf 141304224751809)) (node (node (lf 117110136283269) (lf 138552693194836) (lf 117110136283269) (lf 117110136283269)) (lf 2039989) (lf 68725987057749) (lf 3408183)) (node (lf 88521357615255) (lf 35738356162593) (lf 127008828350631) (lf 3244399)) (node (lf 127004935774343) (lf 12101532530700077006856) (lf 7584210991) (lf 98966650126366)))) (node (node (node (node (lf 1089541) (lf 12885426211) (lf 1089541) (lf 1089541)) (lf 15637815465) (lf 6241755205) (lf 141303419314385)) (node (node (lf 44532435656713) (lf 13087801408) (lf 44532435656713) (lf 44532435656713)) (lf 97318390276241) (lf 8855446076609906966672) (lf 3350935)) (node (node (lf 100615985488019) (lf 16108052592) (lf 100615985488019) (lf 100615985488019)) (lf 35738221977629) (lf 6376054815) (lf 3375433)) (node (lf 106113677910173) (lf 1859779) (lf 16175145191) (lf 3359103))) (node (node (node (lf 2617434119) (lf 16107044899) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 6375989319) (lf 991317)) (node (node (lf 12013707411) (lf 14362894422) (lf 12013707411) (lf 12013707411)) (lf 12550824083) (lf 14295793812) (lf 3522845)) (node (lf 102815008792731) (lf 106115557073053) (lf 1585320401457348640) (lf 3359063)) (node (lf 319523) (lf 47834058006599) (lf 136905372803241) (lf 109960827043856))) (node (node (node (lf 92918464454791) (lf 11275165736) (lf 92918464454791) (lf 92918464454791)) (lf 4228259887) (lf 1712209) (lf 140754468946156)) (node (node (lf 14295408787) (lf 13422649416) (lf 14295408787) (lf 14295408787)) (lf 855784546461073558) (lf 6241869851) (lf 3195179)) (node (lf 103914654638235) (lf 4362592287) (lf 129757943185572) (lf 3539297)) (node (lf 6641602578041397330052) (lf 7896134315035445444742) (lf 139104396091597) (lf 13087506460))) (node (node (node (lf 95118293049477) (lf 131953475846196) (lf 95118293049477) (lf 95118293049477)) (lf 35737416622121) (lf 114912858284177) (lf 141303956250849)) (node (node (lf 47832446984211) (lf 15772336214) (lf 47832446984211) (lf 47832446984211)) (lf 2039977) (lf 68725987057693) (lf 3522871)) (node (lf 8191075032088930599054) (lf 1441187619047702560) (lf 1044962122311188646) (lf 3375473)) (node (lf 6715398561535624495238) (lf 936859236700815496) (lf 132507192058063) (lf 13087522846)))) (node (node (node (node (lf 4630683653) (lf 13422362659) (lf 4630683653) (lf 4630683653)) (lf 1433773) (lf 100344827939109294114897932) (lf 8892402629997261095088)) (node (node (lf 6493974569610265067656) (lf 123158187999296) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030833297) (lf 14698602707) (lf 3514795)) (node (node (lf 118209782145159) (lf 16913358972) (lf 118209782145159) (lf 118209782145159)) (lf 33538661785629) (lf 123710025162911) (lf 3490121)) (node (lf 15100813471) (lf 11953868503918561476612) (lf 136905372803303) (lf 3473791))) (node (node (node (lf 11208302727) (lf 16912449571) (lf 11208302727) (lf 11208302727)) (lf 12685025453) (lf 100949364644900102929432590) (lf 696373)) (node (node (lf 12013756563) (lf 15436636262) (lf 12013756563) (lf 12013756563)) (lf 12148170901) (lf 188022797295638) (lf 3178789)) (node (lf 837756402579759250) (lf 139100905971885) (lf 123710025113761) (lf 3490135)) (node (lf 1859747) (lf 98530627489893313900199942) (lf 909419) (lf 126453501706256))) (node (node (node (lf 9731907717) (lf 138549740404776) (lf 9731907717) (lf 9731907717)) (lf 11879702695) (lf 53331750412305) (lf 140754468831420)) (node (node (lf 10537312389) (lf 138551887888456) (lf 10537312389) (lf 10537312389)) (lf 1581239) (lf 14967070875) (lf 3326251)) (node (lf 6936696433977169445004) (lf 4228309023) (lf 1892455) (lf 3506535)) (node (lf 56628540153895) (lf 1646665) (lf 16980484269) (lf 123155772080156))) (node (node (node (lf 918828891648401540) (lf 12214362166) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416605737) (lf 123709085556937) (lf 1157563659344281792)) (node (node (lf 47832446984199) (lf 126458870415456) (lf 47832446984199) (lf 47832446984199)) (lf 1414164371881811994) (lf 105181121517887267174711324) (lf 3350935)) (node (lf 35736342749213) (lf 12953575613) (lf 66528037642343) (lf 3506545)) (node (lf 26940786663433) (lf 647245) (lf 1080995317913796814) (lf 123155906297886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x249e0bf835106ed 0x1972494c3b90979 0x17c00a492b8616 0xd7c332492d80aa) (w 0x914123815e925f 0x5ec02384549263 0x98413281430a42 0x10a403f4933844e)) (q (w 0x24de3cc8736926b 0x1d742b449398e2e 0x77c261873d0d3a 0x1bb234ec3b90b12) (w 0x143c497475d8f32 0xd740ed82cc9277 0x1b640e3821d127b 0x1a34344868f0d7e))) (q (q (w 0x198a35fc0010d0e 0x174432b493f8bd2 0x50a4a1c6491283 0x25160b081690606) (w 0x1cec34d879d0cc9 0x251e31484b08d37 0x3f416749498cae 0x25363cc87969297)) (q (w 0x253e082810b0029 0x12fa4a8c0fd0981 0x3f428b89538d36 0x14741e184ce92ab) (w 0xad4159814092af 0x22a417b884692b3 0x21dc2e8887a92b7 0x23ac2e888ee92bb)))) (q (q (q (w 0x19bc336889e92bf 0x242433d88aa92c3 0xbac423496392c2 0xd8c115496585da) (w 0x3a4258496786c2 0x25a417788ec92d3 0x25b617a895a92d7 0x256c4b682f110b9)) (q (w 0x25be3cc874a92b7 0x25ce29d89718f2e 0x25d617682ef10b9 0x1cd2373c7890dcd) (w 0x17442aa49778f2a 0x16cc2aa4979874a 0x211c171887c92f7 0xb7c178884492fb))) (q (q (w 0x25bc39b497d92fa 0x1d4e3aa875292df 0x260629d897f8e12 0x1d4c29c498386f2) (w 0xf2426649858f42 0x262628f84ca930f 0x21e24c5c3a1095d 0x25d64ba884305ee)) (q (w 0x19924c6c3cb099d 0x1e64380498f86a6 0x1abe35781009323 0xb344c9c75d0e01) (w 0x64c0ba499586f6 0x1f9417b87ce932f 0x1f4407487da9333 0x26760c981769337))))) (q (q (q (q (w 0x152a4cfc6ed0599 0x3a442149a18916 0x1e643bb49a3909e 0x197a4d3c759134b) (w 0x18ac32c49a98ba2 0x218c17888429357 0x3a4475496592ca 0x1d2439549ad90ee)) (q (w 0x26be10e84030dba 0x5221dc43b0979 0xcd432d49b18796 0x87434b86de9367) (w 0x26d624c84b08dbf 0x8aa4dbc3410cb5 0x64c09649b98c96 0x384071886a9377))) (q (q (w 0x64c3f6499b9336 0x14ec4bf837a937b 0x210c1718860937f 0x270e16d88449383) (w 0xfea4e0c9c105da 0x1aca4e2c3f90842 0x1e5437246b38d2e 0x20f446480148dcb)) (q (w 0x271e2eb865e9193 0xdec4c8c9910f2d 0x21bc0d988629393 0x26c61c989b09397) (w 0x273647181b31135 0x227a4e7c6310999 0x1ffa4e8c1ab0352 0x1e1a4e9c1ab0326)))) (q (q (q (w 0x275638287878f12 0x15124ebc5191319 0x6ac09649d9833e 0x277628f84ce93b7) (w 0x186a4efc7990eb1 0x192427249e18ba2 0x1b7636e821c93c7 0x24fa3cbc9a50f2d)) (q (w 0x1cdc25f49a59322 0x14ec3a589e58d46 0x1fac3fb801493cf 0x43c08981090fef) (w 0x22dc4a787fc93d3 0x1fea4f4c9e91052 0x253e4598825129e 0xdda4f3c50913cd))) (q (q (w 0xb42ac49eb9326 0x10441d084b693db 0xe9425949ef8936 0x27be1c989ef13e3) (w 0x27ce07380d70029 0x4b24f7c39313de 0xa1c4ca49f580ce 0x265633588f906a6)) (q (w 0x1ff4053812502f5 0x5f40c681850f76 0x27e61d884b293ef 0x24b24f9c9f30961) (w 0x12644f949fb826a 0x1084211855493e7 0x27fe177886a93fb 0x2182500c1210961)))))) (q (q (q (q (q (w 0x2212501c2e705de 0x1a8c4cf4a0585ce 0x281e1d584ae933f 0x52504c3530599) (w 0xb32505c0df01a6 0x1c124f5c35313d6 0x149a506c6cd0f12 0x5d42248a0f89be)) (q (w 0xf144f74a1182f6 0x15624f7c0490376 0x62c4f54a13874a 0x1cfc25e4a15862e) (w 0x142416686f50d3e 0x1e2439d4a1786a6 0x12f450cc79d0e77 0x6141ab837a9437))) (q (q (w 0x1a8c39b84bc943b 0x28863c4871a943f 0x14ec1f68a238e9e 0x289e3c486f0944b) (w 0x28ae1668a298f3a 0x9242f24a2d8cca 0x8aa517c5550ab2 0x1e243664a31867e)) (q (w 0x28c2519c7790d9b 0x287c38b4a31865e 0x1bb41684a3587ce 0x142425e46a38d46) (w 0x28e609c84e4946f 0x155a51dc5dd0aa9 0x192c3194a3d8bba 0xd0c11542b7856e)))) (q (q (q (w 0x73c2ab43318662 0x29064b88664947f 0x5ec0bb830506d1 0x1a5634b86949487) (w 0x1a5e3d087530a69 0x1992522c7550e7d 0x18fc5014a478692 0x292e1a98a2c9493)) (q (w 0x1562526c6490c65 0xd7c5164a4f8732 0x1bd41664a518a1e 0xdda529c73f0d3e) (w 0x295e29b8a5592fe 0x1bd434f873f0981 0x1bd41684a5985a6 0x7da34fc73f0d3e))) (q (q (w 0x1c7a39fc25f0422 0x296e368871f8eaa 0x2976234820d07da 0x14ea52fc2870b1e) (w 0x1a340004a6188de 0x4dc0bc468d8d1e 0x298e01881d68d1f 0x1b4a532c6df0ee9)) (q (w 0x1a8437b46d38d42 0x8aa533c2cd0def 0x163c1f64a6983d6 0x4dc0b24a6b88d2) (w 0x1a8635086ea94db 0xf9a375c1c1149d 0x1b6410e4a4f88d2 0x1c9e39384028db3))))) (q (q (q (q (w 0x8aa193c3270455 0x1dea19ec33d065a 0x29be3a8877b8efa 0x282215bc4a1056d) (w 0x1c72513c705144e 0x2fc15c471d8efa 0x29c618589ea817f 0x12aa539c06f02d1)) (q (w 0x155a34cc6990e6a 0x1a1c00047358bbe 0x18fc43d46878d12 0x29d634f84c08d13) (w 0x14da367c77d0d9d 0x3c42614a7789e2 0x29ee50b87d294f3 0x299239fc1bb0e7d))) (q (q (w 0x199412e85f5069a 0x12642654a658cc2 0x29fe1d8855894fb 0x58a540c63d1125) (w 0x18f44554a83826a 0x130c4b7853a950b 0x12da543c50912df 0xe942574a898762)) (q (w 0x2a3628488509517 0x36c547c1350185 0x2a4e24e82b51523 0x218c50b89f310d9) (w 0x76450182ef05ea 0x1241c983b50376 0x29c0398492952b 0x14f254bc1a7013e)))) (q (q (q (w 0x62c278837b12fe 0x14c3d68a970fa2 0x21a42348a5f009a 0xd4c43683c9079e) (w 0x9a443b8287142e 0x21ec0fb88630cd6 0xbd44ba89ff0e7e 0xb9c50182ef05ee)) (q (w 0xed432081bb03b2 0x191c54a852f0092 0x18fc4774a958ada 0x28f453185549533) (w 0xecc2ac4a3d8bba 0x18cc15c800503ae 0x298e51e84110c92 0x29c04f84250925))) (q (q (w 0x298c24f84109537 0x1e643654a3d947a 0x28f254ec6ed14c7 0x87c113822913e6) (w 0x6ec1e782f703ee 0x15bc2b680490726 0x15be1738a950576 0x28f64228a1710a1)) (q (w 0x2a7e47c8a17111d 0x1fc418b83571305 0x5f40d3819b14f6 0x13402987af014e) (w 0x285c4418a5f08d2 0x26524c1c2870a12 0x260c443864713ee 0x110422483b5153e))))))) (q (q (q (q (q (q (w 0x19ac3114983889a 0x97c1338983132b 0x76417b81f7147a 0x15c42b683b50376) (w 0xf5c22082e7152a 0x260e02483930ade 0x19bc4fbc63f1135 0x2a1c07e87f2947b)) (q (w 0x12c253dc17d0336 0x4a44968a87893a 0xe4c1da8a7b014e 0x2972496c44d0882) (w 0x24b43d880530512 0x229c234858f147a 0x19bc44e889910fa 0xe4c1eb83b503b2))) (q (q (w 0x6ec0fe81f704be 0xd7c4aa492d8092 0x191a51ec7f312ab 0x7dc12f8995125a) (w 0xf5c22081bb03fa 0x260c4b680490726 0x2a542b8856d0c82 0x22122b7c56f05ce)) (q (w 0x23822b8ca170c7e 0x27bc1e48a950c7e 0xb9c17b81f70452 0x58a496c0490376) (w 0x15c449649838272 0x7dc11489ef076a 0x15bc17b80490376 0x27dc0ec8a9505ce)))) (q (q (q (w 0xbd40fb822913de 0x1240dd856f05ee 0x4b22b7c2e7152a 0x15c6087817513f6) (w 0x6140c688090f8e 0x14ec21a85f4925b 0x15c4404850f0cce 0x87436b87930eda)) (q (w 0xa1413f830d0f8e 0x282c496837b13d6 0x20fc02483930376 0x285c47e8353123a) (w 0x1e643a58701076a 0x1bc43c4879d0dda 0x1f1a2b8c1d91412 0x5f40d3837b050a))) (q (q (w 0x99c50a87e70ae2 0x7dc42f825304d2 0x1bb43cc870105ee 0x1a0c1a98a090c0a) (w 0x6ec0ec82f51156 0x157c449852f0092 0x191c173856f152a 0xe4c4f9456d8ada)) (q (w 0x15c631e856c8adf 0xdf21a3c303068d 0x15bc43546ed850a 0x1240dd82ef0c76) (w 0x21aa2b6c5710ada 0x285c431456f8c76 0x280c17782f510da 0x15b42b883b503b2))))) (q (q (q (q (w 0xc9e19983268adb 0xcce33087970c15 0xfaa2b8c5ef04f2 0x11042a146f194b6) (w 0x8324cac449125b 0x126425949ef9466 0x145c1ab866493e7 0x282e04480a693f7)) (q (w 0x183a50ac5e90cc1 0x1e243ce4a338f2e 0x29ee50c866894bb 0x2a562cc854d0aed) (w 0x132254fc07102d1 0x1cda550c49f0a32 0x247c193473794c6 0xcdc1154327866a))) (q (q (w 0x112c30043298652 0x2a8e1238168866f 0x17ce2f885f3135d 0x1de249cc93907d5) (w 0x1ddc3074aa58f12 0x24be28b892e954f 0x1d6c3c4879d0cd1 0x146c0a046698ace)) (q (w 0x11fc2a54aa982ea 0x297652e875a9557 0x2ab623c851d0a91 0x23aa3acca630eb1) (w 0x15ea531c8cf0b6a 0x145c4044aaf876a 0x2a9438d4ab191fa 0x11b41f786110e37)))) (q (q (q (w 0x2241394aa580a6 0x12fc49b87849567 0xc2609b8308956b 0x58a55bca19097d) (w 0x161c46a4ab9826e 0x18dc4774abb8b22 0x196255fc635157b 0x196448f4ac18ba2)) (q (w 0x2b162e385c11587 0x2b1e47585e911c9 0x15da497cab7125d 0x14040bd4ac98082) (w 0x2b3607484b29597 0x152a567c46d07dd 0x10ac0404ad18846 0x1a5634a800095a7))) (q (q (w 0x296256ac05307dd 0x2240bd4ad78772 0x2b6e2d5862495b3 0xde456ec9910ccd) (w 0x1c6c1f64adf8bd2 0x1c6e23685e90c1e 0x2b7a570c3cd07f5 0x17a43054adf850e)) (q (w 0xa1c14287c295c7 0x1c2e386870a95cb 0x5a21bcc7a306f2 0x2adc4fd4ae78052) (w 0xa244914ab78a2e 0x1e243ad4ae98f8e 0xce4195822a8eb7 0x2bae2a685728f13)))))) (q (q (q (q (q (w 0x236a1bcc37913f5 0x224a576c5910b1a 0x156a577c80901fa 0x2bce32b8af18c4e) (w 0x7e249ac02b1269 0x6f415c41f98376 0x180e2e186028573 0xf722ffc5c30bfd)) (q (w 0xe4c1ec43dd8726 0xf5e1c983d687b3 0xeca252c3950949 0x6ec0fb43b38722) (w 0x7ee0dd81fa83ef 0x18021edc39307b5 0x17042f246018b86 0x75e0dc81d68bcb))) (q (q (w 0xcda05fc307017d 0x16f42e743078b86 0x17362de85cc866f 0x7920f3c1b703cd) (w 0xe341cf41e5836e 0xefe1c783be873f 0x17d21e0c38f0781 0x6d40e345cf8b7e)) (q (w 0x7260da81c8838f 0x10ea2fac64112d9 0xa24552443b8a2a 0x17ce2df85f292db) (w 0x1c6a131c2631265 0x6d435f471b8b02 0x1a4e34980008d7f 0x2345c68b0001)))) (q (q (q (w 0x1aa405840018d22 0x2c635580b08d23 0x872354c6d50439 0x1b6c10e46ab8dae) (w 0x8ee370823a843b 0xbfa36ac6f905fd 0x1c8c20142ff8df6 0x1b6e39284028daf)) (q (w 0x100a370c7290805 0x1cb420146f98e56 0x107e397841e8807 0x136221fc731087d) (w 0x1d1426c46fb8e86 0x10fe3cc843e89b3 0x1b52348c7950d21 0x1e5420f46d58f2a))) (q (q (w 0x1bee3ca86fa883f 0x2c2352c77d0d49 0x1c3435b40b18eaa 0x1a9e38686a68d6f) (w 0x1aa2386c7910e21 0x1e4436b46a98f22 0x1a2e3c9868a8daf 0x1b6a355c7930d55)) (q (w 0x1e0c36046db8f26 0x1c463c187128d83 0x872000c7710001 0x1dc4370421d8ee2) (w 0x1c4e3a487148dc3 0x1be2349c7490d25 0x1bfc36446f98e92 0x1af637f86bc8d93))))) (q (q (q (q (w 0x52205c40b0029 0xe4400a4395872a 0xe2e1c580148723 0x521c9c3930029) (w 0x101c00a4397872e 0x103e2078014880f 0x5237fc84b0029 0x22cc00a4715915e)) (q (w 0x1c9644b80148e47 0x52394c8cd0029 0x22dc00a472b918a 0x1cbe44080148e5b) (w 0x52398c8bf0029 0x219c00a47439176 0x1d263da80148e8b 0x104200ac7d70029))) (q (q (w 0x207420840138026 0x2600484108eab 0x1d52007c00f0821 0x6f405f4411906a) (w 0x6f640d838a817f 0x1bfa1c5c1bf072d 0x208438a4397901a 0x1c5641287228dff)) (q (w 0x1ca2391c8190e49 0x20e439547259082 0x1cae414872c8e53 0x1cc2396c8150e5d) (w 0x20b43a1472f9062 0x1d0e40887448e63 0x523a2c7a90e91 0x163c4b640158f9a)))) (q (q (q (w 0x98e00582628e93 0xd444a5899306e5 0x12741d3839486e7 0x1f9a3aac4b1096e) (w 0x23223b8c3170632 0x246c004800f0026 0x122c1d483fc8efb 0x41c46447838b56)) (q (w 0xd444a547918222 0x1e8c37b82ce8f27 0x1e664ea83768f2b 0x1ea606b80e7072d) (w 0x1ed643483b910e1 0x1f5e43b85e910e1 0xe4240dc4790a81 0x207625b8969093a))) (q (q (w 0x1d0a1b9c31706e5 0x198a414c111020e 0x189c2bd88358bce 0x984136809e9097) (w 0x220623483ee90cf 0x197c32d82431371 0xa6c148822a8487 0x225e28286648537)) (q (w 0x22be22e84650805 0xdf2459c62b0cb9 0x16fc30548b7850e 0x6d410448bb8b7a) (w 0x127c51c48bf836e 0x30a462c6490a46 0x4d415884a10232 0x1da419b48cd81b2)))))))) (q (q (q (q (q (q (q (w 0x25c429b47698df2 0x139c28288971267 0x25b6282853689cf 0x196a4dcc1e70411) (w 0x22c0524a398c96 0xc9410e86fc954b 0x25b6275896c864b 0x199257ac4290101)) (q (w 0x77c2b44af78a02 0xd7c287866695f3 0x1494291877c95f7 0x3c009872295fb) (w 0x17b43304aff8012 0x2c0e0ee82d09603 0x1992582c4650a79 0x46c4c6435b86b6))) (q (q (w 0x2c1e4a68664931b 0x133a584c3490711 0x46c4644b0b8a4a 0x9643334b0d8232) (w 0xd9c559425784ae 0x2ace235889884b3 0x2c3e21b843d0ac9 0x223a588ca31058d)) (q (w 0x2c4e449887d0ce6 0x232c46186731129 0xb1c315865a962b 0x2c662df8660962f) (w 0x15ca58dc34d0cc9 0x10d43304b1d8792 0xe4258fc50d0a76 0x12644c34b218062)))) (q (q (q (w 0xcd442083269647 0x2c860dc8b20864f 0xdf44eac9d50c85 0x2bfe4528afe964b) (w 0x2c9e045847d0149 0x1b72594c0130725 0x15d2595c27704fe 0x1caa596c5f903e2)) (q (w 0x23dc0098009001e 0x14ec51183ee965f 0xdec506820c9447 0x2cc64b8898e941b) (w 0xdea599c70b06ed 0x192c32e4b3595ba 0x2c3457e84ce966f 0x2cee3ae82ce9673))) (q (q (w 0x2cf615281a10711 0x1df259fc5e70cc1 0x19625a0c4750902 0x24cc3324b438c96) (w 0x2d1637b87609267 0x2d1e28685050df1 0x141628685050e4d 0x14da4cfc99f0d95)) (q (w 0xa4c1154b4989ee 0x18b42bb429d853a 0xf5426644d189a2 0xf0c1e58b289697) (w 0x2d3659d87009653 0x2cea02cc05907f5 0x9ac0fb4b3b86a6 0xfd25a7c5770ae6))))) (q (q (q (q (w 0xdea5a8c3fb004e 0x2cee1a98b3b0e02 0x198a5a9c0dd0965 0x26941bd4b55929a) (w 0x2d5e2508394934b 0x25c629b89710cc1 0x2925acc07302d1 0x2cd25adc2950112)) (q (w 0x18025aec50f06ae 0xed41f44b5f888a 0x2c3e587853a96c3 0x15921dfc03b077d) (w 0x2c3e58784350862 0x22b25b1c3b507cd 0x2d961c7838d07ce 0x2d9e05380230149))) (q (q (w 0x1e325b4c4210ef9 0x11ac29d4b6b8ea6 0x29c011808096db 0x62c53b4b6f814a) (w 0x1526239854894ef 0x9b40494b718a42 0x103428d817902ee 0x2dce33886568127)) (q (w 0x140425e4b758ba2 0x1c6e1dc871a96ef 0x26225bcc04107b1 0xfc5644989821e) (w 0x2dee08a84ca9593 0x197a5becb6b0a75 0x24dc4944b7f8bbe 0x2e0e02e83949703)))) (q (q (q (w 0x2e16265844907b1 0x14f25c3c5e90ccd 0x12fa5c4c60f14de 0x161442a4b8b81fa) (w 0x18e44214b8d909a 0x17540e98556971f 0x2e4e2c5885a9723 0x15d25cac5530969)) (q (w 0x29ea2b6c5730ada 0x14ea53dc9290bd2 0x155a285c1850a16 0x15342aa4b978a9a) (w 0x13325cdc5991733 0xe9425b4b9d8932 0x3bc06e8396973f 0x2e8e52e85669743))) (q (q (w 0x2e962cc854d0ad9 0x17b41db843b087d 0x1e5c304443b926e 0x1e5e24c84ae887f) (w 0x198a5d3c9370981 0x47c5ce4a5d94ba 0x2ea62a68632823f 0xbe257802f0961)) (q (w 0x2eae28483530d35 0x21925d6c5af0c8d 0x232c5d7c2ef0c7a 0x2ece2f38ba49763) (w 0x29da5dac66d13b1 0x18e44634a778a12 0x2ee631b88b0976f 0x15025ddc6351195)))))) (q (q (q (q (q (w 0xe9c25b4bbd8916 0x18e44324bbf81d6 0x2f0e4b488649783 0x15ca4a8c38f12a1) (w 0x142434d4bc5878a 0x4b25e3c38f146e 0x24b25e4c0df00be 0x1e44a2492d8a3a)) (q (w 0x2f3623985429797 0x6f25e7c38f0981 0x6f623c80130012 0x75a5e8c44702f5) (w 0xe3c57c4bd38492 0x6f624281bc97ab 0x2f5e2f48a5d0ac9 0x4b25ecc0e71511))) (q (q (w 0x8e06f81690046 0x13325edc70b06f9 0x27d2224c4cb0892 0xbd444a4bdd8336) (w 0x2f862d8884897bf 0x187a5f1c5a30c8d 0x16245ea4be58bf2 0x2fa65a6837697cf)) (q (w 0xdea5f5c1850a6d 0xbdc4244bed850a 0x6f646081bc97df 0x191a5ebc38f17ad) (w 0x16643234bf18b3e 0x2fd62cc88bc97e7 0x2fde26480470995 0xf4608d83d1099d)))) (q (q (q (w 0x77c17a8a091129 0x21245ea87610dee 0x166445e85b10afa 0x12645fb4bd590fe) (w 0x2f5e2c18bd697f3 0x15cc0f9844f0c01 0x127c0074bfb8aee 0x271426684cf0886)) (q (w 0x271601f804507f6 0x2fec5fec6770c8d 0xf542bb8045099e 0x2ffe2e8855697f7) (w 0x75a600c0450999 0x300e2ac85e18bc2 0x2ec2602c5e70af1 0xb042ab4c078cda))) (q (q (w 0x302e2d486469813 0x252425b854f0c8d 0x2f5e1a98bd6981b 0x285a607c3a50aa9) (w 0xd4c5e34c1183be 0x304e284898e978f 0x12da60ac5091429 0x27ca60bc3a501d2)) (q (w 0x138c0a049f3874a 0x38c25844e38c96 0x126431c8bc29833 0x30625e1c6371162) (w 0x16c17c4c1b8932 0x307e314865a983b 0x12c25e1cbc3118d 0x2f1c44a4c2189c2))))) (q (q (q (q (w 0x26da5e3c86505d6 0x190a611cc190c52 0x2b4432f4c258f0a 0x19d40d9854495a3) (w 0x30a623f8542984f 0x30ae23f83a307ed 0x24e2616c2a10c49 0x22b44a8859100a6)) (q (w 0x12dc24c83a5116a 0x18dc45880e912d2 0x1fd43d982ed1092 0xe341c7819f0362) (w 0x19c45dd47b390fe 0x3c0de49398a96 0x19c42e886570c92 0x121423c86351196))) (q (q (w 0x6f63d988c11272 0x35415884a10185 0x275c00740c38212 0x67c3fa47b392ae) (w 0x17445a147f592a2 0x1e0e03187829273 0x44c1e58c2b0f65 0x305c45847b380ba)) (q (w 0x93c2f249518c6e 0x275e24e89f092af 0x278a5a1c54d0ab1 0x19d44d94bbb8a32) (w 0x3c4026812c9367 0x1c7c3fa8bcf07d6 0x190c3c2878d126e 0xe3c2588499116a)))) (q (q (q (w 0x21fc5dc858b071a 0x6f44618951115a 0x6f40748bb8837b 0x1fd61a98374837b) (w 0x195a0dec1bd1781 0x108421184af0c52 0x2ee61438b3a92a3 0x231a5e0c353059d)) (q (w 0x231a5e7c1bd0c8e 0x30ae5e781bd0b62 0x30ac4248bd717bd 0x2f7e43f81bd118e) (w 0x30ae145846d0c1d 0x231c5e78bdf17e9 0x302c4614bcf837a 0x2f3e0de88c7179e))) (q (q (w 0x2f3a5efc24d0bc9 0x6f60de88c7180e 0x1d7e3af871f16c9 0x2f9a5e7c5810aca) (w 0x21fc2cc88bd0ebe 0x16bc45684690afa 0x191c5f081bd1172 0x2f86143860e8ebf)) (q (w 0x30543308bb31179 0xe3c25e8a450f42 0x2f9e0de88b90a12 0x15a25fac58f17dd) (w 0x27145a74c0793be 0x12844c349c5952a 0x168c1e489c4930f 0xbdc60ac54d138b))))))) (q (q (q (q (q (q (w 0x23065f388b51182 0x230445e8bd717dd 0x232c3af866f112a 0x2f3a460c87f175e) (w 0x2f3e456838f0bd2 0x21fc5ebc3530cc5 0x2d9438b894d1766 0x2f3c45e866f112a)) (q (w 0x6f445c88ad08d2 0x1d7c5d788cb1182 0x22f64b986668ebf 0x23044568bf50ebd) (w 0x230607882ce8ebf 0x25ce33585b50c8d 0x1d7c461866b1761 0x2a23afcbd50c8e))) (q (q (w 0x26a2244c48900e6 0x15f43214b658682 0x2e661d28b98975f 0x2c925d8c5fb0c39) (w 0x62c1bb4bcf862e 0x2f9e02e812c97ab 0x2eda5f7c1f70ae9 0x22e443f8bc70ebe)) (q (w 0x3a44da41bd837a 0x2f1e1d2879690ff 0x6f445a875f1785 0x1d7e24f84ca837b) (w 0x155245ac62d0aa9 0x18b45e1c55917a6 0xb9c5db886497a7 0x35c4eb4bb785b6)))) (q (q (q (w 0x2f6e1438bda93af 0x6f25fac5c90c21 0x19c44d44bb7976e 0x30c603483fc985f) (w 0x1c52619c24703ad 0x23a400780090026 0x3540728714986b 0x132c1ea8b56986f)) (q (w 0x9943004b57899e 0x30ee01881d69873 0x155c61ec555048a 0x26a432b8627187f) (w 0x1f52620c66b0ba2 0xcc459b4c438682 0x162c3214c458456 0x2eee24f8bba988f))) (q (q (w 0x3a624c3050281 0x243a625c47308fe 0x8aa626c5850b16 0xafc15c4c4f8602) (w 0x15f450942bf816e 0x314e08589ba98a3 0x71a624cc4902ed 0x1a4c36080ff1606)) (q (w 0xf020e3c6dd0db2 0x142425f46c18862 0x15a43ac88be98ab 0x20bc41b83b9050e) (w 0x6dc2be85990b52 0x315e52284be8eb3 0x203a62cc63b1045 0x126462c4c5b8c7a))))) (q (q (q (q (w 0x140428488270996 0xb9c4098353145a 0x4b262cc817036e 0x81c1bd804d02fa) (w 0x1bcc3ae86cf0e02 0x204c1438a0906a6 0x6dc17b82e71016 0x205c0628c5d836a)) (q (w 0x316441f866b106e 0xbbc62d4c5985ea 0x317441b4c5f907e 0x205c62c882b0cee) (w 0x24fa62cc0c505ea 0x203a62ec6f70f46 0x291462a4c6185de 0x318e0db82d10dea))) (q (q (w 0x318c415866d18bd 0x4340878813104e 0x6145dc4c5f81e2 0x19b4335882b106e) (w 0x202c409863d107e 0x20fa5dcc2f705ce 0x2ee43f44c638c7a 0xbd440b80f118be)) (q (w 0x27ea3f4cc5918c2 0x31663808bb9929a 0x14da62fc50f0cc9 0x18d441d4c618a1e) (w 0x319e0bf837698cb 0x187a634c48f07f9 0xed40254c6b8916 0x1dbe388876e98db)))) (q (q (q (w 0x208a4f0c67113c1 0x18d431b883f12f2 0x12440d880a692f3 0x31c6284866098df) (w 0x31ce2c68287117d 0x20bc0e785d1172d 0x152a63ac57d0b0a 0x31e60d88c778922)) (q (w 0x31d62c58c75106d 0x31d663a85911015 0x1cd234fc69f097d 0x17a42b34c7b83a6) (w 0x20bc2a6897898fb 0x15f463a8587103e 0x1e1463988370c86 0x2824379875d0d9e))) (q (q (w 0xbb4175880b102e 0x204c177883b036e 0x153458e497985b6 0x31ce0c48a60963b) (w 0x31d649f85e91745 0x319263fc5011429 0x25e64bc883f05de 0x112c1eb4c5b98b6)) (q (w 0x13b62768b0498cb 0x191a3acc759103d 0x316c41f8b058cda 0x316e31484b4907f) (w 0x292a5d5cbab18a9 0xb9c4094c81836e 0x20fc41585091902 0x16c4409c2f5102e)))))) (q (q (q (q (q (w 0x204c2d787589057 0x1d6417a88168eb3 0x282a3acc82b1016 0x152a409c065051a) (w 0xd5c1bb482b8886 0x320620984fe907f 0x14ea184c2b30611 0x18e441d4c8388ae)) (q (w 0x25e440787591077 0x321607884be8eb3 0x25e4407866b18c5 0xed41fc4c639816) (w 0x166463e882e990f 0xa1c45f86cb13be 0x16c440582f5102e 0x15f46318837036e))) (q (q (w 0xc5c60c87ca836f 0x25e440781b5057a 0x6d63ac88270932 0x160c40f8c15105d) (w 0x1ba436788bf0b1e 0x1fa44058287036a 0xbd417b82e7102e 0x209c41981b70c8e)) (q (w 0x6d663188370eb2 0x203c0da863f1045 0x4244c341b592f2 0x1b3e02683ee836f) (w 0x25e440781b51075 0x1ba62158956836b 0xdca3acc0e9186d 0x3144576437382fe)))) (q (q (q (w 0x98e20682628f97 0x1da23f4c0e91039 0x6145ae47698b7a 0x10ee28a843a9017) (w 0x14a6294840d0a59 0x29ea296c5a91881 0x116c21d480f8a12 0x2c5c3148b948877)) (q (w 0x2e3240bc65b0cbe 0x19244db481d9576 0x208e213865e903f 0x1e12413c3b90ac9) (w 0xcfc32f482f943e 0xee426048338bb2 0x20ee07b82d0906f 0x6d434386ad019d))) (q (q (w 0x143c28487fc819f 0x3f428b84be917f 0x11bc23588da92af 0x20ae415854492f3) (w 0x261e07b80ff019d 0x182430782310ed1 0xd4c5a683748463 0x9b41258c4e943f)) (q (w 0x5e44ce816102c6 0x2aee5aa877684db 0xb3c16680370205 0xf402084ce806f) (w 0x147c08c8b56807b 0x199a081c011000a 0x14443304a339466 0x2d760d18176969b))))) (q (q (q (q (w 0x2e36243847b0011 0x14da5cac5df0cad 0x191a61bc53b0826 0x6d45324c418cd6) (w 0x17ce0da85f294cb 0x2343c1b50d0d 0x6d43454001836a 0x1a560da86948d17)) (q (w 0x1a4a346c1b50d19 0x6d436e4693836a 0x1b7e0da86de8dbb 0x1aa236cc1b50db1) (w 0x6d435546a9836a 0x8760da821c8d57 0x2caa4d7c1b5135d 0x6d41924b2b836a))) (q (q (w 0x6d60da81c6864b 0x71e477866b11d5 0x1d1a627c35718bd 0x317e6408c518dc2) (w 0x12fa58ec59b1639 0x16742ba40fb81f6 0x1f1a0f6c54d03da 0x28a631c8df08d6)) (q (w 0x1764123861f08a6 0x2cce59987a298fb 0x313e0c28357189e 0x3206124823d0c3d) (w 0x183a519c4691465 0x14243334c8988d2 0x2400787309917 0x100a646c9030026)))) (q (q (q (w 0xd2c5954c8f8d2a 0x2d22648c37706fa 0x1e1c3214b498316 0x325631586569927) (w 0x5a264bc1b30a95 0x29a2126c24f049a 0x32662bc8a698376 0x326e06084e10281)) (q (w 0x133a64ec11514f9 0x12f264fcb5707b2 0x328e28a8ca1876e 0xd12357c68b0d5d) (w 0x15da652c21f044e 0x33a653c1ef07aa 0x108c2a140cf815a 0xb3c4c989269953))) (q (q (w 0xe6c647499386a2 0xe9c07384b69957 0x32b631c891a874f 0x32be2e085c70cb1) (w 0x15ea658c6371235 0x18d45624cb383b2 0x17042cd8c0e958b 0x1041eb4cb58b8a)) (q (w 0x32e631a891e996f 0x32ee2ba80490ae5 0xf0265accb511b1 0x1e3a65ec7270e22) (w 0x32fe3218a6794ce 0x21d2660c63711d1 0x2a741064cc38c72 0x77c1664a9d859a))))))))) (q (q (q (q (q (q (q (q (w 0x17142e08c0e998b 0x3302663c8d9181f 0xcd432c4cc9981e 0x18d431c891f10ea) (w 0x196648d85c10b8e 0x1962664ccc91235 0xb4a32cc2f5070e 0x200c44681df06be)) (q (w 0x332e078810f022a 0x32ba666c1df0419 0xc9e114891f064e 0x85c10ac2150aad) (w 0x303a667c5c50b82 0xee41f34c0f8b66 0x171c24c863299a3 0x23a2669c2ad0b8a))) (q (q (w 0x16644864c0f981e 0xb5c1da8a7899ab 0x197448f4a798af6 0x17042e3865699af) (w 0x155c61d855499b3 0x17142e0822319b7 0x337e07b84be99bb 0x2622670c3b50979)) (q (w 0x124430d49898932 0x170c2b689030cee 0x290a671c5c50b82 0x32e2672c0470086) (w 0x32e6248861b0ce2 0x338c48d85c10b86 0x8a411182a70552 0x61459d4ce38cb2)))) (q (q (q (w 0x170c2b94b3b81fa 0x7642ba4ce78b8a 0x240c2e285c3142e 0x339c1da88a519c6) (w 0x2fba50bc659111a 0x170c50b88f707aa 0x285e67385c50452 0x285e50b82db19b9)) (q (w 0xdec5f7cb070e01 0x37c069839299c7 0x285a673c1a7025a 0x8a411182a90b2e) (w 0x7641664a178cb2 0x170451f4ce98aea 0x18e443a8a3f8b8a 0x33ae50b859d142e))) (q (q (w 0x246c2d282110ae9 0x285c2e285c319d6 0x169624c802e8423 0x1f04151893f122d) (w 0x1f064a68211121a 0x171c185831919ad 0x16146634a178b82 0x17142e08214998f)) (q (w 0xc3418a86de842b 0x335e03383fa8b8b 0x3372675c2ef19b9 0x85467542dd85ba) (w 0x33be0ef8a0899db 0x240a678c78f0dee 0xa9c2e085c31972 0x85411482230552))))) (q (q (q (q (w 0x32e632c8ced1236 0x3372664cced1991 0x33761a482d7055a 0xdd416d8a1710e9) (w 0x9d43858ccb19ba 0x161c321878f0dee 0x33b448d821510b2 0x8444868659114a)) (q (w 0x285c677888c942f 0x161c321878f0dee 0x854108890d10b2 0x19644528ced1236) (w 0x23dc2848928942f 0x190c3c28937142e 0x161c65c8cc911b2 0x8444868ced1236))) (q (q (w 0x236210ac21510b2 0x33144464a178b56 0x247c18c887505b6 0x9d41ba830b195e) (w 0x8444868659114a 0x32e63c78642995f 0x8a411185a90551 0x8542d882150cb2)) (q (w 0x16c45d7891a8b63 0x1bdc6574baf842a 0x18645d7878f0e16 0xd4c10b88590552) (w 0x229410a82290446 0xc645614baf8cb2 0x2b0e2e085c70616 0x2de62668b790259)))) (q (q (q (w 0x18dc43a8cd311d1 0x246c5d7888d0c72 0x20dc50b4baf8b62 0xc2c562483781e2) (w 0x20dc16b834906ea 0x1864108890d04ea 0x8a411182170552 0x1e1449b878f0e16)) (q (w 0x15f45d788f70c86 0x22942d8891b042a 0x1f043c248378cb2 0xaac04a82a90c86) (w 0x8542be82230452 0xd4c2d8891b0cb2 0x19644528837111a 0x2542d68214812b))) (q (q (w 0xaae6788642812b 0x20dc446809510b2 0x84448682150afa 0x196445285b11236) (w 0x22341568cc2812b 0x15f442c864319e2 0x246c108890d042a 0x25432c88a50b62)) (q (w 0x7ea04ac215042e 0x47a109c03f0426 0x8560fd81f90092 0x1e1210bc0491801) (w 0x2540ec8643180e 0x243446c83b90b0a 0x333c10a45b18422 0x84411485b111ee)))))) (q (q (q (q (q (w 0xe941fb4215812a 0xaa4153848f0426 0x8540fd80490446 0x84432c80950452) (w 0xb720fdccc1199e 0xaa40fd891b0c32 0x333c0fc86590446 0x25610880950452)) (q (w 0x2540fd86471235 0x196411182a90b52 0x7ec48d8229199e 0x7e617b8cea812b) (w 0x21620fdc9df104d 0x70415e4211947e 0x11a428485348427 0x88e4d38826842b))) (q (q (w 0x2852114c795131d 0xc2c1ba42dd9436 0x19663ad88268b63 0x335216ec3b905b9) (w 0xdd4380875d198a 0x1f0662e8cc48eb7 0x20de49f899106e9 0x7e24c8c04307b1)) (q (w 0xa1c3ad4a178b52 0xd4c5618a17122e 0x2294446885910ea 0xbd417382f705de) (w 0x32b40fcc1f90c8a 0x285e01681d68eb7 0x127415a81171521 0xad60fc8cb0822f)))) (q (q (q (w 0x11841f784170a79 0x28fe1a686629437 0x150a548c4310979 0x7743464ac3891a) (w 0x181c3304ac58db2 0x1d6e3ad88748c0f 0x1b6243ac28706e9 0x11c1eb4baf8bde)) (q (w 0x303e15a8c0e9803 0x1e1462ec94d1429 0x1aac3624cad8c86 0x32c62098610995f) (w 0x1b72657ccaf03c9 0x3092660c355069a 0x19d41934cc993be 0x24ac1ba4327923e))) (q (q (w 0x171e2e085c71257 0x171c14382ed10b1 0xc9c452891f0e16 0x7e465c891a8b8f) (w 0xb6c44683530b8e 0x3362193c327114a 0x247c19389170ce2 0xc9e0fc891b0c6a)) (q (w 0x330a2e3c0eb1511 0x7e448d8903064e 0x246c2c88210864f 0x31aa48fc57d03f2) (w 0x240c04a85c10b86 0x84204ac3270afa 0x236404a89170b1a 0x15f40fc891b123e))))) (q (q (q (q (w 0x7e448d8cc3064e 0x8464a6898e812b 0xb6c44643278f0a 0x7e448d8643064e) (w 0xc9c17588a4864f 0x330c04a8509064f 0x26ba2e0c1f91236 0x62c29e4435886a)) (q (w 0x1e663cc86428b87 0x601b80010d61 0x330a01bc2370c21 0xc9e0fc891b064e) (w 0x23a2358c18d17d9 0x170447b82b514fa 0x200a446c3270a02 0x43c19380950a1e))) (q (q (w 0x2562e088f7111a 0x331c48685911969 0x7e448d82b511d2 0x21620fcc0950afa) (w 0x1d6a0fcc1f9181e 0x2540fc88d9123e 0x10f4219860e812b 0x52e0a5837483f3)) (q (w 0x1b7215ac0ff0d29 0x10e433043278466 0x1d1c27e443d897a 0xcd462144fd8dc2) (w 0x1d6e3388b648b83 0x5d2401c233041d 0x87437e4859826e 0xb6c44143238646)))) (q (q (q (w 0x223602e87248dfb 0x2222452c5d115b5 0xb6c43e48d985b6 0x7260e4820891d3) (w 0x83a47bc2871175 0x224a481c019003a 0x154025490d85b6 0xc5415e49178106)) (q (w 0x17bc333491b8386 0x2b6e1ac8664923f 0x12a35fc1c30d7d 0xbec3324b658106) (w 0x303e0d589a085f7 0x1b6614082790db1 0x310e2e885ab0ab9 0xee420186c903cd))) (q (q (w 0x2c444554c6b876e 0x2c4604a88631032 0x26a4185821315e5 0x67c3e442138ba2) (w 0x19c4339889e996b 0x13f420d8cb09973 0x30ce0148c3289fb 0x135427e4cb18ab6)) (q (w 0xc7c15e41f983f2 0x13c1f544fd8386 0x77c2b54cc38776 0x332e0888724998f) (w 0x1552667c90d10f5 0x165c2aa4cd38c4e 0x336607b82ce99ab 0x1a54010801b0415))))))) (q (q (q (q (q (q (w 0x177c0eb401b9076 0x337614386109077 0x21dc66ac54d19a9 0x8aa675c87112ba) (w 0x2544b3422b812a 0xcc604a833092cf 0x28ba19ec0950679 0x2541944a2f812a)) (q (w 0x1e2604a87888653 0x22518c0951461 0x2541214009812a 0xa6e04a829a8487) (w 0x4a007c095001d 0x25414e4013812a 0x2ca604a8b28853b 0x27123d9c0950f65))) (q (q (w 0x25460a49c5812a 0x312e04a8c4a982b 0x2e32622c0951889 0x2541364b8d812a) (w 0x326604a8c9884db 0x26e204ac09514d1 0x2b435742338466 0x41439249b9976e)) (q (w 0x33b646c886e94d3 0x1f4a679c0090e85 0xd3c36e4cf585b6 0x24009872c99ef) (w 0xa542fc825899f3 0x4c392425983e2 0x11cc625800919f7 0x3c3974cfd88fe)))) (q (q (q (w 0x33ca397c0090026 0xe5a679c013001e 0x5ea67fc0090026 0x23e085808f1892) (w 0x2d0a019c06f0065 0x3c67d4b438b3a 0xc5436e4c498012 0xc743e74cfb861a)) (q (w 0x340e1dd84c09a03 0x13060788c870981 0x1f7a681c0ff1a05 0x1e924e9c9d3196a) (w 0x1e9a65ac1930336 0x32d665a87c9034e 0x1e624dec9bd0f9d 0x73c5a14d058616))) (q (q (w 0x3426044809e9a0f 0xa3e14782990455 0x58c03881370455 0x8aa685c33102d2) (w 0x210a1b2c36706ca 0x12a686c84505b6 0x1972687c1e9011a 0x3c00a4d11849a)) (q (w 0x2982689c0090026 0x4d41364d15831a 0x332e665889284db 0x33e267fc00f19fd) (w 0x2ae41154cf9801e 0x4141364ab98662 0x32ae1ce8caa84db 0x33ca136c01104d9))))) (q (q (q (q (w 0x151a68bc51b0a42 0x8aa68cc67108f2 0x3442347c3650d1e 0xb5c1b383650662) (w 0x334a688c6270c5e 0x334e4a085ad0ba2 0x15d268dc29d0711 0x29bc3074d1d860e)) (q (w 0x29143d08a1494df 0x3486336865a9a3f 0x2322691c1cd0e69 0x15d2692c1050216) (w 0x99c0bd4d278bf2 0x121c3be4d2984d2 0x19c463b4d2b88f6 0x34b6290877c98ef))) (q (q (w 0x24a697c5211a31 0x16c46440938276 0x13c44db87e48277 0x17442d68556936f) (w 0x34ce2ef822a9a63 0x2ada69ac26102f5 0x4143964ab781fa 0x34e62f385749a6f)) (q (w 0x78c52c4d3b8cc6 0x18ec48443bd877a 0x1f4419d886294b3 0x34fe2bc89109a7b) (w 0x28ba6a0c27d06f5 0x18dc4ba4d438766 0x115c5b14d4583fa 0x174c1d1855c96c7)))) (q (q (q (w 0x35262a68d309a8f 0x2322534c10b14d1 0x19643ce4d4b826a 0x351631f8d448cb3) (w 0x17ca69bc10b1a6d 0xb722f9cc37062a 0x11e43be4d4d8a12 0x35461b382d69a9f)) (q (w 0x201a6a9cba31429 0x12142a54d5592aa 0x356609c81609aaf 0xdea602c3b51809) (w 0x35760c68d5b8516 0x357e14b828d0455 0x11bc0c689811ab9 0x3586222877c9abb))) (q (q (w 0x15ea6b1c45707cd 0x2aac46e4d6587ae 0x146c3be4d67920e 0xd2c67b4b7196e2) (w 0x33de4ec89068697 0x2dc26b4c357170d 0x67c46e8cf71ace 0x42c3914b71920e)) (q (w 0xb9c4454cf7820a 0x1c6e145871a9acf 0x34c60dc8d311071 0x29d235fc1c50d7d) (w 0xf5a6b5c1dd0776 0x114c5214d6d8086 0x2a526b7c5fd089e 0x9ac13782711422)))))) (q (q (q (q (q (w 0x14c5674d718c02 0x35ce2358ad4959f 0x21c44378d4d10ed 0xbd417788629aeb) (w 0x35c26bcc63f1aef 0x31945a74d719ade 0x288c02987b098cb 0xe361c68caa9447)) (q (w 0x15e2655c2f51145 0x18fc4384d7b8bee 0xce419a8c3a9afb 0x75a61dc5550aae) (w 0x77434f4d7f848a 0x18fc43c41dd81fe 0x35e431b82eb0d3f 0x360e27887e49b03))) (q (q (w 0x15626c2c25f0af1 0x201a41dc5551076 0x7542ac4d8781fa 0x1142bb4d898752) (w 0x363649c829c9b17 0x15f40dc81bf17fd 0x3646576884c9b1f 0x364e43b858d1085)) (q (w 0x243a6a4c1cf1a91 0x2d0a6cac8550b1a 0x28525a1c3a903a2 0x2dc46aa4d978f46) (w 0x366e68e85769b33 0x5ec0ba851b12b1 0x229624588a492b3 0x363e2c68d8f1071)))) (q (q (q (w 0x1bfa68dc9671a35 0x36760098009001e 0x187432485f715fd 0x91411e88231582) (w 0x15342ab8cdb0aaa 0x161c45388a10ba2 0x367e2be81fd0b1a 0x28ea6bdc3c51af5)) (q (w 0x11d430d4a3b8746 0x19241158aff0bf2 0x174440c8ac11272 0x18741f88d849583) (w 0x2b0451885f90c36 0x153463d85550746 0x16442c388991142 0x2b062e8857d1032))) (q (q (w 0x36046c2c6371151 0x28e41154d799af2 0x360641e85f91473 0x282a6d0c5d90455) (w 0x17e46224a0b852a 0x17dc5e24da38c26 0x349c12f861c978b 0xc26184822a9a4f)) (q (w 0x155a605c66b1815 0x1a7a6d2ccdb047a 0x192432e4da79816 0x30160ec8c049b53) (w 0x15e26d5c3b91821 0xed450485e703b2 0x24dc4a68a370cce 0x36be086812c9b5b))))) (q (q (q (q (w 0xcca5cbc597172d 0x26ba199c65f0b92 0x34ca6d8c42f04a6 0xd941844d338c96) (w 0x336a184c65d0bbe 0x81a6d9c6570c4e 0x28a45c342078e6e 0x35c45d24737998a)) (q (w 0x9c01285589b6b 0x17a45d2888a804b 0x2eb44344db78bce 0x77c3344db98c7e) (w 0x21c4430858306a6 0x36d26ddc2e70fae 0x1fbc07887ad0336 0xd4c4aa8bab1aba))) (q (q (w 0xdac25c82e71406 0x21bc28488771af2 0x142443b8d791b76 0x210c6dc866d10de) (w 0x152a6dacda70c7e 0x34cc32f4db98356 0x3372699c3310cb6 0x7c46a84dbb8b92)) (q (w 0x36f61d9883a9aa3 0x146de4dbf8006 0x370e122855a9b83 0x116c21d85ed154d) (w 0x371613e8cfa954f 0x179c51983531405 0x14246bc8287174a 0x21dc2c7852f1aea)))) (q (q (q (w 0x371e3368bf29aeb 0x18fc4218d7510de 0x67c336854a9b93 0x331c4d38be09b97) (w 0xb9c6e5886108ae 0x1ed416e85170fde 0x21bc6e487d710e2 0x21dc421858f1aea)) (q (w 0x35e46da83df0c7e 0x1cc21649a79b4e 0x35d62ee83a30906 0xdf26d3c9a70d3d) (w 0x37c5394db59302 0xea44f6812c94e7 0xecc2ad49ed80c6 0x1de03d824700ee))) (q (q (w 0x1ee06084e10949 0x2322060c77b19b9 0x9c46b244a580aa 0x2bd2270c091011a) (w 0x43469b4af58056 0x351e2d58d469a6f 0x303a6b2c5a11af5 0x163447b4c0f8ce2)) (q (w 0x2b0e0d88ac291ef 0x2292698c1bf1a61 0x16845e248a58ce2 0x2b8e2bf8ae28b43) (w 0x1aba5e2c5871999 0x2edc06746af976e 0x33363278cea819f 0x2b3a049c00b0125)))))))) (q (q (q (q (q (q (q (w 0xe3c65e4acf8b1e 0x23e005808e997b 0x13821dec0ff0779 0xa7c63e426984d2) (w 0x2b065608d9e89c3 0x2a42635c3bb18d5 0x2c6453244338866 0x7e645d81f894cb)) (q (w 0x23a260c1250981 0x34c136408f881a 0x138623e84e084db 0xc2245dc38f18d5) (w 0x6fc68843098662 0x269e17789a69523 0x197a635c2bb1405 0x19b45d645518aa2))) (q (q (w 0x19a62f4866898fb 0x1bfe02f80550dfd 0x323e2318051191d 0x33ae2c78589121d) (w 0x269a688c47b19fd 0x192c6d04d7b85ee 0xcc46cfc65b0cbe 0x372628b8d689b43)) (q (w 0x3c40ec8d710ae9 0x15341b58bc11412 0x252c5148dc89ae3 0x35ec34f4a2986a6) (w 0x372631582d68d3f 0x1972696c51b1a59 0x111c3004dcb8c4e 0x12c68783fb0af2)))) (q (q (q (w 0x3002687c3cd03de 0xb6c34f4c018896 0xfea6e6cd7b1122 0x2b643474dcf80ba) (w 0x1dbc2e7468f86ca 0x2f9c6a581628edf 0x67c07083410046 0x89c1308aa895b3)) (q (w 0x28412082a91586 0x3944648083014e 0x19c5ee848d01aa 0x35d43be40e5833e) (w 0x24443588d650f8a 0x1e8c0ec81df0e16 0xd046d4898f145a 0x1a7c176885d06a6))) (q (q (w 0x35ec28485d11b9a 0x2cc453b42419af2 0x35e428482410fca 0x3662120cdcd1af6) (w 0xf7c12089070ce2 0x1df2120cdcd1af6 0x15e440f8d751ade 0x29dc2cd83b50fca)) (q (w 0x1cec3a98911097a 0x1e743d081d903be 0x1f140cd898f145a 0x14245d58d5d01e2) (w 0x201c1a989070d0a 0x2174120892112aa 0xdac164869f05da 0x2aa66bd8dcd1af2))))) (q (q (q (q (w 0x4e403c8bcd0011 0x5a40b18d2502e2 0x67c070834115b2 0xe8c23f842c95b3) (w 0x232404980130bba 0x27b41e283cd00fa 0x15342cd857918f6 0x198c0ec89110bce)) (q (w 0x1d744a682cd127e 0x1f140c3837b0e02 0xa1c1b5835301ca 0x67c176885d1242) (w 0x2442072cad90fca 0x1e8c260893f0b36 0xea437a86f7148a 0x3940788d25059e))) (q (q (w 0x24844aa88071552 0x37341a9869f0482 0x3602072cd7b1af2 0xd042bc8c7b1b46) (w 0x24443f285970a9a 0x12f44948a77076a 0x1e840ec873b0ea6 0x20f44c78a2d0f3a)) (q (w 0x23746e683530d3e 0x241c2848d7901ca 0x154416342419af6 0x18ac07083410aee) (w 0x29dc1da89b70fca 0x1cec3a984bd042a 0x7643ce87a10a9a 0x142434f8a2d131e)))) (q (q (q (w 0x203c488836b0d0a 0xd4c48382411242 0x39446e8d791b9a 0x17e451842419af6) (w 0xecc24288230c36 0x15345cb855503aa 0x13062e886710b2e 0xb342a8cb450ad1)) (q (w 0xee42c4880f83be 0xbb4260885d1222 0x1a7c41e84a71242 0x23746bc8dcd06a6) (w 0x13061208d7b01ca 0x1a4c10782fd064d 0xe741c683e10df6 0x245c46443278952))) (q (q (w 0x58c0b4813500de 0x53c3e287e501c2 0xed419384ab159e 0xdec1ba84bd0616) (w 0x1b4c4bb873b1442 0x1e740ec81db0e16 0x3c407b87a30f36 0x7744c78a2d033e)) (q (w 0x1a7c463891912a6 0x2554403824106a6 0x35e41438aa71b9a 0x39446e84c10b1e) (w 0x53c0fc41dd9af6 0x7e6255837b06ea 0x1d744bb877b0e02 0xfaa193c6ef0de6)))))) (q (q (q (q (q (w 0xe762c783e7191e 0x1c2c4bb877f03f1 0xe7439087190e3e 0x3dc07f84bb071a) (w 0x4ca0fcc2870b1e 0x2c435a814705fa 0xe341bd83750dc2 0x1d7419387010736)) (q (w 0x7e41678d6b0dea 0xa1c55381dd0a22 0x231c48c864f0b1e 0x2554120852f06a6) (w 0x23746e68d790982 0x2172058cd7b01ca 0x2c66bd80b11a8a 0x39604c86a50e0d))) (q (q (w 0x2a520eec1b118ed 0x297a0fcc3cd03e6 0x52c1bd424183be 0x28dc13a82068297) (w 0x35941e0861f03b2 0x1df4386842f1ade 0x15342c98a3b0ec6 0xf7c2e886050abe)) (q (w 0x199a103cb410b56 0x77c60885611456 0x3fc07882071222 0x64c284835312a6) (w 0xdac4488955100e 0x81e2e88da91af2 0x1df46b281d91459 0xd4c284854d1476)))) (q (q (q (w 0x17446d485ab1af2 0x77c4cf820a85fb 0x6410382fd1222 0x5141a080cf003a) (w 0x254c07f82bb0162 0xb6c448850906a6 0x2cac0a5401d9af2 0x1d5c52b870b061e)) (q (w 0x29dc0c584f10d26 0x5a2066c509019a 0x15342aa83b30852 0x23746d589110b2e) (w 0x31425385d1003a 0x201c3f281930682 0x334067801712aa 0xaec48c88c7015a))) (q (q (w 0xd4c4a980b101fe 0x35e416d85091122 0x5d40258d4a803b 0xaa4130825f1422) (w 0x11dc05080a700e2 0x19c6ba877d0116 0x296c48142078326 0x2374234858f07de)) (q (w 0x357440f87c5040e 0x744908685050e 0x33c00b801f0032 0x3fc40380cd0fca) (w 0x254c4aa80f1015a 0xaec16d889106a6 0x14246bc836b1b4e 0x2464463885d120e))))) (q (q (q (q (w 0x7605884b9134e 0xe7200fcc070d95 0x6642a340cd871a 0x81e0ef8ad6819f) (w 0x2cd217ec3530e6d 0x34d452143278bde 0x15142428d2c873b 0x151a1f0c19f0a96)) (q (w 0x28220ccc1991a5a 0x72217c1df0aa2 0x1df21f0c9a707c2 0x177403f819908f6) (w 0x2c5c32f816903aa 0x34cc1a0881f043e 0x12ec0664199907a 0x340c16786650a22))) (q (q (w 0x1d7449b894d1442 0xd4c0a587010e0a 0x324066c2db1122 0x369c55381990fca) (w 0xf8449082870b1e 0x3140cf8b711af2 0x246400e852f0162 0x6664d3885d118e)) (q (w 0x25541f0c2db1121 0x269c0cc84a9900e 0x2c1c36541999b4e 0x163c4a989871206) (w 0x1de2ef80768957 0x3374260c77b0de5 0x156c23685c9059e 0x1bc01589870f8a)))) (q (q (q (w 0xaec463801703aa 0x240a2a8c58f028a 0x12ec1c680190de2 0x1fa1c6c0ad130e) (w 0x4b42a1809d084a 0x153403b85511a4a 0xd040d58169094e 0x23742558501018a)) (q (w 0xd4c4aa880715b2 0xaec0a282db1122 0x19d445482871b4e 0x231c42e86711242) (w 0x269c00e81990162 0xef41c6820680ef 0x12ac28880771222 0x2b6446e858f154e))) (q (q (w 0x22444aa8353100e 0x2464058814505b6 0x19d44548287118e 0x664338892110ba) (w 0x369c15d89a7003a 0x15e404881f680ef 0x11cc6b783c508aa 0x2f9c46480930026)) (q (w 0x28ec6928d2d17ba 0x67c2a6859b1b12 0x24fc488409185b6 0x52c380894d0122) (w 0x31416d889106a6 0x24642e88a9050e 0x23742c78aa70199 0xa1c46389190122))))))) (q (q (q (q (q (q (w 0x248442e86751152 0x369c00e81990ce2 0x269c03b87e50192 0x369c4d384a90162) (w 0x1de3358bf0803b 0x7634f82ed0039 0x23fa048c3530ccd 0x216a049c8530b0e)) (q (w 0x241204ec57f0b0e 0x3642058c8530b1a 0x2032064caed1726 0x301433340cd9b1e) (w 0x24dc2848a3714ce 0xeca0a5c785129a 0x2f720ccc3f10842 0x5a403f8ac302e2))) (q (q (w 0x67c070834102c6 0x81e28d854482e3 0x52a00ec6370039 0x30f45cb438d86a6) (w 0xf341c943bd8a9a 0xb5c1a48666878b 0x15dc2bc862f0bce 0x28dc25f83b501e2)) (q (w 0x12a62848937129a 0x28dc25f80390d5d 0x1e1449b8509071a 0x12ee5188a388957) (w 0x21c22a8c6270cb5 0x18e42b0c8770afe 0x1a7e03488da8b27 0x1a9646d857f11a9)))) (q (q (q (w 0xc9e66083270db9 0x12f2357c49d151d 0x2e7a360c7130d82 0x1bbe509883b005a) (w 0xb425b46f1874a 0x15342cd86f08de7 0x1c3623d85428df7 0x14ea389c6fb11b9)) (q (w 0x36c543472194de 0x20ec0168ae68ec7 0x15342cd83a51426 0xec43798a7e8f37) (w 0xe2414882428de7 0x25de31c88608487 0x21a24c3c63910c5 0x18e4666886b074a))) (q (q (w 0xe261498388933f 0x267a4d3c63910d5 0x190c2c886430b1a 0x27b620b839e936f) (w 0xdea515c38f146d 0x28e666083771b8a 0x291603780eb02d1 0x284a52bc08b02f5)) (q (w 0x29a52dc54d0b36 0x297e045817b0886 0x29be2ee83ab0ab5 0x8aa53bc63910dd) (w 0xa0c660426184c2 0x15340e88a7e951f 0xc3c18d86dc954f 0xddc547837c9553))))) (q (q (q (q (w 0x136628884d8951f 0xc46188831f0db9 0x28e4547821b19f5 0x139210dc5090d82) (w 0x15c5b2431f8a36 0x179c55784bc80af 0x36e06d8a829473 0x862541c47b1869)) (q (w 0x3152557c1c10b3a 0xec2614ac3926e 0x15ea01dc0ff05a2 0x189c69d4ad78bfa) (w 0x18ac59f8a7895b3 0x24dc4a68a470c4e 0x29e631882d6948f 0x241a573c6390fc9))) (q (q (w 0x4c1c84b178c72 0xec41d58411001e 0x2d1631c88ec9663 0x12f25b8c1f11a65) (w 0x1a9c3ab438f871e 0x11a45be4b938132 0x7c45234b7d988e 0x2fc63a58c82979b)) (q (w 0x21a20dac1c30369 0xc9a602cc47173e 0x2a3c143831b061e 0x3046561874a980f) (w 0x6d261ec49b1661 0x24820dac2c9037a 0x18b451d4c778c72 0x1a1c35680d0991f)))) (q (q (q (w 0x172c5d740d1976e 0x1b6423186110c1e 0x3ec34645cb8e4e 0x6600c80d081f7) (w 0x12fa068c1951a15 0x1d746d6460f9372 0x36d2356c3530a12 0x256236cc469050e)) (q (w 0x126c5d449598106 0x34ac27182d5175f 0x20c2a18b5d02f6 0xd9453c44e39192) (w 0x2842148075095e 0x1542718d2d090e 0x61c40387c50106 0x20f4071817d02fe))) (q (q (w 0x35c46481f50f22 0x138c24a407581ce 0x201c0cf808f0a86 0x1e4407185010a2e) (w 0x138e07380d71192 0x29bc2718a390cc1 0x1b942a682bd0382 0x1c043818937129a)) (q (w 0x7d4143807506fa 0xf7c31c88c910ba 0x35c073831705c6 0x38c5738c77018a) (w 0xb8c31c871280eb 0x150a03acb1700ea 0x15ec22b8b31089e 0x4b4026804107de)))))) (q (q (q (q (q (w 0x12dc1cc811103ea 0x9c6d7894489c7 0x1dfc5f047138056 0x15ec38f846d0bce) (w 0x15402084e30f8a 0x217409681f50b1e 0x18b431c87911192 0x2b9c0d5871305c6)) (q (w 0x12dc258849d0936 0xa2c3d5471398ee 0x6c43e24945850e 0x1c145108acf09c6) (w 0x7d416b834906ea 0x12dc1cc87911192 0x248442e82870b1e 0xc5c17186390762))) (q (q (w 0x18b424e849b0e26 0x1c4e25884b70c62 0x196c69983671b91 0x4e422785268f23) (w 0x28444cb817b0af6 0xd0c198836504d2 0x2c5a3c8ca910f22 0x12a389c0750e26)) (q (w 0x15ec007804b88a6 0xe8402e811103ea 0x20f446e8755079a 0x12dc316849b0c72) (w 0x1d638980750962 0x192442583d31661 0x7d416b83491752 0xf4c025857a8223)))) (q (q (q (w 0x18e416f88a88097 0x145c3f9407580ea 0x8321d0c501184e 0x338a389c28900a6) (w 0x1d5628b835702fe 0x2b3c16a89590f59 0x253425783990222 0x311c3c6871f0f0a)) (q (w 0x24aa088c87710f2 0x33cc1a483650bc6 0x18b424d82d70096 0x1fbc08886290c62) (w 0x4a409382870eaa 0x38c40882c91382 0x1d0c0fa801d1336 0x1e3c38580d701ce))) (q (q (w 0x12e43c8877188e 0x12c43482e30df5 0x12741d887428097 0x21a2088c4b70962) (w 0xdec0be8be709c6 0x27041a4858d050e 0x1c7c08881f505ae 0x126c3c7878d0e16)) (q (w 0x12c460286310c5a 0x21dc43c82c90096 0x12c16f88628097 0x2ad2025c07510de) (w 0x39c3f78c050a2e 0x12c0788829021a 0x12e03a887910ee 0xf9c24a83b500ad))))) (q (q (q (q (w 0x23c2a184570842 0x28203ac39907be 0x169c68741118106 0xaf413a8aae85ab) (w 0x138e38586a106ea 0x86424a828d19c9 0x29bc04785430af2 0x14042f3854d0b3a)) (q (w 0xaf40e0898f0cc6 0xd4c27187a306d6 0xc7a2f1c89103de 0x34ac09786490936) (w 0x1aac04180a705fe 0xa2c14186c50f8a 0xdd412a81e504ea 0x1b9c3ae87031412))) (q (q (w 0x157c2f186e30dca 0xd4490891903fa 0x201c16a889106a6 0xc5c271874112ae) (w 0x22444cc81ef06a6 0x4a409386391192 0x31406b80e701c6 0xd61b582f903fa)) (q (w 0x201c4cc828b06e5 0x6c40cf81ab0f8a 0x4b4030813a84ab 0x18e4490889104aa) (w 0x7f401a84b1093a 0xd61b5804b05f2 0x254a09dc085013d 0x201c12ac35f01fa)))) (q (q (q (w 0x152c4a885011a5a 0x22440d98675184e 0xd402586391152 0x19d44158b30806b) (w 0x12dc09680270e46 0xbfe258849b093a 0x153c4a4867505f1 0x4b417f805b1592)) (q (w 0xbfe258862d096e 0x1d41828c9b095d 0x2ddc0418b5d02f6 0x356a03ac057076a) (w 0x1c7c03a87ad030e 0x1e143c6870b126e 0x21a4623858b0f1e 0xbe40f7887705aa))) (q (q (w 0x39c3a180e30252 0x1fbc1a9836b01ae 0x266c43c8861156e 0x2adc3f7819f003a) (w 0x154636407590c2 0x1a6c261808503e6 0xd7c07e8789092a 0x126c3f7865b1516)) (q (w 0x14046798d170c92 0x309c2a5882b12a2 0x1d443189cb0cea 0x204406b80e70e86) (w 0x1d6025803510c2 0x9c1b58c1d0e85 0x1fbc0cf812d05fe 0x12743c2893712ae)))))))))) (q (q (q (q (q (w 0x1d425884b7180a 0xd443c887710c2 0x18e446440358096 0x201c18b899280eb) (w 0x42c31c88910fca 0x35c07380e300ea 0xec4464408581e2 0x12c424e84b70c72)) (q (w 0x315a042c08503df 0x2f0440386f50a2e 0x21408586391122 0x21601a80f10096) (w 0x18e4448892f100d 0x1d416ac10b0742 0xbfe07880d701ce 0x21417f82d503dd))) (q (q (w 0x21601a80f10096 0x4140858bd90e85 0x28020f7cab70fde 0x20ac4a88cf30936) (w 0x218c4e586750a96 0xd4042886103de 0x3fc58140358096 0x21658b886e8097)) (q (w 0xe442574035806a 0x4c20881ef872a 0x250c242800f0012 0xb56338854b1056) (w 0xd5c18b8c5906ed 0x18e445488070fca 0x6ac0cf81b302fa 0x8aa17fc03505aa)))) (q (q (q (w 0x176468d43059aa2 0xc7e32d865f0c96 0x210a17fc2ff162d 0x1d54430828505c6) (w 0x1fbc0d887ad156e 0xb540d587d1033e 0xbfc43782d51396 0x1140964035806a)) (q (w 0xf4c03f8a9500aa 0x19743988c8d049a 0x3084314802b0852 0x5a460c8763096e) (w 0xc5c3ef80e302c6 0xbfe17a889f0616 0x1ffc3ae85991ae1 0x287c1ba80fd0e02))) (q (q (w 0xbfc173888906a6 0xbdc42982870972 0x1dc48282f5113e 0x179c2c78c2a85ff) (w 0x1664378857511a6 0x7640cd87bd0a9a 0x1dec4a58a090ffe 0xdec38087070eba)) (q (w 0x5f4173888906a6 0xbdc429828705fe 0x371c4378905113e 0xd601a807705ea) (w 0x7401a8b4510d5 0x7401a88e31b8e 0x18ac325830485ff 0x43432f865b0bbe))))) (q (q (q (q (w 0x2dc2182c7cd0f92 0xc1432d8a470376 0x22d44f843058a12 0x138e2e883a50b56) (w 0x18822f1c49b095d 0x137c0a046c58886 0xe44046817b02ea 0x12bc01784b101ae)) (q (w 0x5d42288526811b 0x165c1de414182f2 0x326c0ba44518ba2 0x76416880f1011a) (w 0x65c18f408d84e6 0x1efc23588d4832f 0x5d4507817a84e7 0x204218fc08914be))) (q (q (w 0x1d743c946e785d6 0x176411f86208df7 0x334c3248b308eab 0x18a4257484b9282) (w 0x12d40628212916b 0x346422786208427 0x285c25a492b88f2 0x11f43de49538ab6)) (q (w 0x256613a82850c42 0x2504500c62912d1 0x285e3c48d9e941f 0x348c1478bb10455) (w 0x16b42e886270c96 0xa3e69889411096 0x4ea50fc63910ed 0x20aa09dc40f00aa)))) (q (q (q (w 0xf4c2bd4a398366 0x2abe2fe81f3148f 0x1502352cc4d0d49 0x189c6044ab588e6) (w 0x17444a089a90a5a 0xa141b9452d8b52 0x2c0e2d48b0495cf 0x197c32d854f1169)) (q (w 0x2c5e20883948a9f 0x23522a7c54f1609 0x2c1667588db0b06 0x65a5aec8330975) (w 0xa545b741978676 0x2aa46484b71843e 0x118427a853c96ef 0x9de13b837a9763))) (w 0x1d0a5bbcb77069e 0x12745c14be780aa 0x30161d384b1025a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6287759922768338584451925302886404),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,3099179116718851170310),(13,556753465871342752221904209435695251767302),(14,16979255381),(15,1337626270846468134),(17,846764701413195909),(18,127558516547717),(23,14295908485),(25,59243416400319521383055493),(26,9335092949921024442455),(27,111225344837124888237309997),(29,12618969113984703586311),(30,122060220211335),(37,1396163716931985415),(43,59848063818106017361830023),(44,8560226109437932347527),(58,1116972980930379829),(59,139104932995303),(61,117661972979867),(66,136354475704416),(70,28319248301917018738853693076650286204624621912119),(71,8191286701821508419719),(72,1720435537103822903),(73,8486511172590022500448),(74,1040433780048076967),(78,1080956277666685031),(88,8855446054064213532768),(95,100067639189659),(96,128452537784660947901095977),(97,118209647952019),(100,1080973873006977129),(102,1139503075641204841),(103,9445746397715199418525),(104,76470978287233507569860753),(109,7859159740101816459411),(114,97019248719316160239206408),(125,983027757818548724375283187716),(129,1040455223410417811),(136,62870046294216368882516103),(139,959367336615452819),(143,968391031162069127),(157,4442283510990026350577335271522436),(160,554663031953081595893319418006),(165,113949818828313847023517751),(184,5132006764404184245092179556671620),(203,77380587593311188155621533),(204,954878033323925636),(218,421967749017621098016838501415330152333316),(219,127008023060627),(222,1491011),(227,9482747966750479745108),(228,6004316231097827095129925926305796),(235,810742502202318980),(238,139104395993233),(242,10847144907794660253702),(243,10847144912193109417990),(246,130857387352233),(247,959355790870757508),(251,819750800968704134),(252,1121523314298577031),(253,15237506058024617959497),(259,1153045214363123871),(264,227055459901495),(265,762648444787387571524353949749),(266,12987016787981905879113),(267,118211594215559),(269,31243165771005058964560710872212491754680875220998),(270,1806001728584532012),(273,13614192579538177417289),(276,423374103261929494),(277,102266259734690),(280,61147003104704681136571173945312116802),(281,402943173672859393384863905456401867415558),(285,126941195826498353548787724),(288,2292167330179876211819899431231496),(289,633901771793504325789705044113),(294,1067448230181314708),(298,51682885427231),(299,210013029539887),(300,8892371075658985758865),(304,860289795288826018),(305,557135889458790364289495687303),(308,69823804974946434722029711),(310,999887088878067859),(313,8486403073003550941265),(315,11806208975237907030048),(327,9445872508950461882480),(333,869296994543485073),(334,1085473625552068770),(341,4464580496828169379881),(346,123615875086332472095555588),(347,1139534964968611987),(348,837769598330101906),(351,102266796662933),(362,1139543211977121952),(366,508963389050642505),(381,210013029638203),(382,4169428083101386858537),(383,1139537711398125655),(386,68626588205722299047572717695851020316),(387,131957435981998),(388,76473782286916550269329565),(392,14905446626656480772125),(399,37222724788103240020365959704943403144),(401,307041168638452088749129302044),(402,307041168527758110209454997532),(403,8194373286364155847656212084916256),(404,869298643609600157),(408,1139514621251829917),(409,633901771608690064996455661616),(411,1639378441399271468),(414,851279847053607069),(419,9298023808193998979227),(421,14905446628856175190060),(429,210013029621791),(434,860288145685758111),(441,26296534901074886576562205),(444,26296534932603932258861087),(452,77380144655278989490118816),(453,124804368744580),(454,113949818828313847023542327),(455,188022797295683),(456,887298196832829572),(457,896305396087570564),(458,950348591616016516),(459,756685010740740136),(462,549703412597462412191520178318),(463,1459212463857246212),(464,9335065898080986128448),(467,14295834757),(473,954875284611965060),(478,72846488539946318512423080),(479,12027664488512367419431),(480,12027736546106405347334),(482,8523301094991194112132),(488,999917328669073543),(491,963883583378350214),(492,1035941177416278150),(493,1035945575462789254),(494,1035945575865442438),(496,136351589531702),(513,15053020595190753755202),(515,923326993851793540),(517,932334193106534532),(519,986377388634980484),(520,119860593524899),(527,126034501605920164077404172),(535,3837386676580475396137),(537,188022327484495),(538,2251609936497483573855380341899308),(541,1860048774350102601),(542,1720563080452825167),(543,14130714927699797540944),(548,118211594543254),(552,9335137995813507465384),(580,72845344589573134576918664),(594,9150242665829321703544),(596,124830151204892793897754711),(597,7647042894573953309219705143312388),(605,9445872475962495828130),(608,3023159),(616,70126220933327874010955926),(620,1891562427138105370),(624,626470506219255790949660500104),(625,1139543211171717268),(627,436899197338763296),(630,12987016787981436035104),(638,11363433064927097757716),(642,14610298741271156064322),(645,12986944724889504325663),(660,123160269340830),(662,1153060609539842216),(676,9445746397715132653728),(679,9445872513349314060476),(680,140754468757692),(688,8855473082259047522356),(694,9187550532977523703905),(695,116560313163828),(696,4169450606599027941417),(713,1080990366486700137),(720,1085494518957596873),(722,14430150789),(728,1441255788969967664),(736,1139514621720789020),(737,12986944727638283395101),(738,15089914069593136472110),(739,14295474309),(741,539068415982747392192498287055545553076265),(742,1639378441600868396),(743,13503521126143398363182),(752,8744680027829260558468),(753,14698586308),(754,1135039063399170220),(761,3925082257428080641810340881835256196526153760),(762,16710631464),(767,131957436235982),(768,131957436039342),(769,131407076245678),(771,1720437187378135121),(775,846779399837937731516030304260),(812,14130701413602044862537),(820,4169432591650762768422),(835,1751936540138848260),(836,138550545711189),(837,1769950938648330244),(838,1787965337157812228),(839,4503148070054836992469201363058833),(840,1878015339741216787),(841,1823994134176776196),(842,1842008532686258180),(843,1724931989905834064),(844,1878051627853185044),(845,23019110462),(846,31133308234815862091358230),(847,1080956828496298056),(848,3547445),(849,227052842434582),(850,1080990367828877417),(851,3547409),(852,1751958533056086060),(853,1769972931565568044),(854,124830151204845509595897911),(855,64381867651527906635710611),(856,11806353092076256960529),(857,3350807),(859,3547421),(862,3350817),(863,51509734935509093791522631834990166022),(864,1002834798742294250698641571846),(866,77380144857966263838302384),(868,3350823),(870,3449129),(871,12101681162682389569604),(873,3547433),(874,1878035133500973082),(875,14352044320389790793794),(876,279803768797938281253037219872),(877,14499618272979467206722),(878,1819512527466643500),(879,1842030525603495980),(880,14794766178158820032578),(882,3416373),(883,12953346100),(884,138554573168781),(885,127558515990565),(886,11806208974137992675345),(887,626467785914827766142510465192),(888,76473118397806123796562088),(889,127558517170309),(891,3547447),(892,14942340130748496445506),(893,1860034479222349855),(894,109963310071862),(895,900800199554834504),(901,3547457),(902,1013431975841890449),(904,3252551),(905,89464680084057713459642385),(906,954843394345042004),(909,34155954825245762470944776),(910,3481929),(911,3514697),(912,279807698175895012607363776544),(913,864771401797632064),(914,1134987379439861884),(915,14610298737421724516418),(916,1080944183911415920),(917,963850593599782998),(918,819735405523927094),(919,1035947774888738918),(920,1008886589873487968),(922,1139538264241578148),(923,4169428083101185531945),(925,3449175),(927,100067437764742),(929,810728206269186100),(930,657604719426961424),(932,4169450589554852831249),(937,3514721),(938,77380587593335930254500013),(940,99515802632276),(941,1139543211976859805),(942,3383607),(943,122060489285782),(945,14295474323),(948,37480722203628425615786028),(951,12064675088394053337134),(952,1134992872366907445),(957,3481969),(958,1117012568181407864),(961,132506252288133),(963,3449209),(964,1139516821281816738),(968,191585055178917401189141430174305330007294598536413332),(969,1396163717603188767),(970,210560637919254),(971,14430150852),(972,4464580475937247166496),(973,5132021622404738795317990031360157),(980,959359089606967336),(985,123709488177287),(986,8486403092793753395252),(992,508963386902896681),(997,72543888064555955904127017),(1003,1080990366486618164),(1012,959366237304963204),(1018,1441187618913443888),(1019,711649014467035166),(1025,89464347848995859083894792),(1029,495449289687171103),(1031,3837386676580274069545),(1033,7674633757517434577041),(1035,9445872493555621470356),(1037,1153054010859307215),(1038,1035937876733272169),(1039,1153060607526084765),(1041,1153060606586691772),(1043,13208364209916567281737),(1044,824257697989820468),(1045,140752589545632),(1047,207264250781766),(1049,1153060609002479789),(1050,25637543998),(1051,4169428067158266970160),(1053,76473118397796776538341508),(1055,1441187618913255455),(1061,9445872508950462185641),(1068,57430876234641815261855886),(1075,7047444454062500708488),(1082,11806425149670295044137),(1087,14430150837),(1088,99136086640987943144554504),(1094,9298064316948259307644),(1099,210013231210558),(1106,1139543211977023664),(1111,123314603042287727034376258),(1113,139104060145843),(1114,16846069956),(1115,11806425149670160670752),(1117,2150158273491089243907087965470759),(1118,4058720597062372016160),(1119,117658348167263),(1120,170434436251703),(1122,1139531116677685405),(1124,1116972980930379896),(1126,968373436358566035),(1132,123157449801782),(1140,105565263495222),(1147,13577348635934729969705),(1153,10920940892388331790341),(1158,138550612820022),(1163,7305658338148367868039),(1165,11363487112520941248532),(1167,1720437186371239983),(1171,11806208974138932191261),(1172,1540287703718486089),(1173,633901773564598942792666185888),(1174,1013428127551512736),(1175,423386197419876374),(1176,6383316631413488566420),(1177,436900847075967008),(1178,108313439240333),(1179,3383639),(1180,1153060609002537147),(1181,210013230915615),(1182,170427993677865),(1183,210014305050686),(1184,140754468946161),(1185,140754468872411),(1186,756683909819277361),(1187,16846069908),(1188,1153060608667197588),(1189,1396163717401862175),(1190,3383679),(1191,954846142989500446),(1192,1153060607123661005),(1193,584376010710766555386994852008),(1194,5838921759),(1195,188022327271455),(1196,42540184515162581573765914115487178793),(1197,8053588008),(1198,1067452076055724084),(1199,1067469668241768532),(1200,1157564209166024768),(1201,1157562001754161216),(1202,4295393320),(1203,869299742987010207),(1204,14295908533),(1205,115460868603988),(1206,1585320401255530525),(1207,29319919505397767626555414),(1208,495449291633688608),(1209,139104932995273),(1210,8053489704),(1211,100067638714422),(1212,1080973868241920017),(1213,1062973770363863209),(1214,4295409704),(1215,2892097),(1216,1445708813008764960),(1217,8080520668986331078804),(1218,14130642861308592652320),(1219,105565196853312),(1220,123709488275615),(1221,117112082899145),(1222,999917328266420359),(1223,210013029670967),(1224,1035941177416278159),(1225,2398346975798534316054),(1226,123708951290016),(1227,7010478906672380297358),(1228,85769960357916),(1229,81919253839900),(1230,8191070527389791600782),(1231,76471199463488965147525192),(1232,1153054010859135136),(1233,756686656652083240),(1234,4169428067158266871840),(1235,116560313131092),(1236,140754468872380),(1237,1153060608666992819),(1238,1080945831702069300),(1239,262470492037476332793191841836),(1240,7933005284632488460420),(1241,1139548159779283125),(1242,14430150804),(1243,113648361906990899681460265),(1244,1992383480595245744132),(1245,716158662482231432),(1246,756693250768879644),(1247,29319919473864323361013792),(1248,3624304680),(1249,99517077045288),(1250,75264155684704446714396840),(1251,1153060609002676412),(1252,1724914395571945504),(1253,810736450055700532),(1254,954851638131720256),(1255,118210789007510),(1256,88521222914112),(1257,88517128732700),(1258,21542936680),(1259,14295834771),(1260,140752589668511),(1261,1013396237888684168),(1262,1013428126947205270),(1263,3383655),(1264,9335137999664684212432),(1265,1139532766213980314),(1266,227055460081686),(1267,436896997979717654),(1268,83021986971678),(1269,292766964819214368),(1270,1459217412196442116),(1271,13614165527149926465544),(1272,117112082866324),(1273,118211795820692),(1274,905311496099233937),(1275,116561117970485),(1276,117112082432133),(1277,210012559908895),(1278,127558517137613),(1279,136903425425460),(1280,16846069941),(1281,16710549556),(1282,136903425425462),(1283,14295908557),(1284,170428664832038),(1285,72845455265533977341075592),(1286,257511175503540295367743766536),(1287,1153060609002741941),(1288,554661822473859659052858130574),(1289,1044959372659728548),(1290,210014305050718),(1291,9445872508949119746210),(1292,3137879),(1293,871608923411475771952847912968),(1294,1441205211434975263),(1295,131953475919984),(1296,3449161),(1297,261360786008815655985687623694267218993184),(1298,257520848090832965900962103304),(1299,176475978784806),(1300,4169428079253096161311),(1301,188022998622275),(1302,51681207705638),(1303,9298240004618700030148),(1304,1139514621721690274),(1305,279807698175895012606894129200),(1306,31435539689723368883929156),(1307,188022998622278),(1308,140752589545665),(1309,1139538264241840329),(1310,864777995712725047),(1311,210014103412795),(1312,23690199102),(1313,549703412597448901392638066830),(1314,7859159740101682143365),(1315,8781690634858375987335),(1316,16710803510),(1317,51681409032230),(1318,1139534965237235890),(1319,99136086640987943144570948),(1320,53330005245983),(1321,188570405363750),(1322,1589806406750928928),(1323,67103020796430335752716433),(1324,138553498271829),(1325,127007888842916),(1326,24092983358),(1327,512564606734553706001419346056),(1328,12987016787982039646225),(1329,9187528003976283455560),(1330,115456548303288441397321772),(1331,207262103035942),(1332,1134994527406293116),(1333,99136086609449551411879944),(1334,6936818032816711508108),(1335,1139534964834541732),(1336,851216067392225312),(1337,846764701413154949),(1338,391851654179504150),(1339,123157382897760),(1340,950363987262095510),(1341,4169428083102863401022),(1342,122060220833942),(1343,1044959372659425413),(1344,138550679355445),(1345,68010121088617062100770900),(1346,138551350526005),(1347,14295400595),(1348,14295400581),(1349,14295908553),(1350,963862685744357416),(1351,122113314206249757130063904),(1352,5132011709816189466968577182711956),(1353,7859137221553789517971),(1354,136904701427878),(1355,4868332964281059952613237246247048),(1356,138552693194805),(1357,4868332964281059952614886513688712),(1358,31434358953969869062979592),(1359,6936754982421794029713),(1360,123709756727494),(1361,6936754985170774499476),(1362,62871780364728738858016908),(1363,1044962121438535813),(1364,14905446628856040898589),(1365,1153045213423935648),(1366,9445818456958974943392),(1367,1040455772629491847),(1368,1135024764445753439),(1369,7379562373944026071057),(1370,1153045214564835529),(1371,47833118335007),(1372,626450254497965287935378170004),(1373,24764071998),(1374,138552693194873),(1375,16913170553),(1376,633901773564400727227611217961),(1377,227055661408278),(1378,17613609726801645310645872814238875652),(1379,1080990368634101844),(1380,1044962122310688903),(1381,7010483411371250794591),(1382,117112082825397),(1383,12101573059248096878609),(1384,9445872500153832145056),(1385,1067447680156934276),(1386,99135754491495030840434705),(1387,8523413689382341042342),(1388,14094443003379419758654),(1389,210013029621815),(1390,176478999003198),(1391,279805582186631672750512873504),(1392,8560329696077853819015),(1393,13577348635934797389872),(1394,1080943079768596521),(1395,215421213909605466986906886161),(1396,9298239956233342033961),(1397,130857454854342),(1398,1080973869852729385),(1399,9297978755151536250903),(1400,138004548583588),(1401,1153060608667058340),(1402,108313439338637),(1403,25637412926),(1404,13208337187766832390185),(1405,1720435537305067551),(1406,9150589481488032718968),(1407,981897982156210240),(1408,210014304976975),(1409,139104932995297),(1410,1080990367828746281),(1411,27716730942),(1412,9445602263833278414911),(1413,968387732626989206),(1414,9150553421901131186296),(1415,108211847831768195266109472),(1416,475422778704764485921533329460),(1417,9482446177196128600118),(1418,1157493281471881280),(1419,65894242622850078675615876),(1420,25636462686),(1421,210013029670971),(1422,130857387614409),(1423,1720568578212225056),(1424,108312969494662),(1425,1040449725718405270),(1426,4464580475937112850464),(1427,72845418376549429549342860),(1428,65894390187793823386845316),(1429,14905446628855839596585),(1430,8892375605650314944687),(1431,981902380337037398),(1432,119861063303365),(1433,1724914395572043808),(1434,4058707070319363227680),(1435,139104060145851),(1436,74961333834901890245099640),(1437,3579060199205053530143),(1438,77380144655278989489987729),(1439,25637544030),(1440,9150670547930928717944),(1441,127007083274373),(1442,136353669611573),(1443,14942340134597927993410),(1444,12987070831177568362525),(1445,1040449725516660871),(1446,210014103625815),(1447,70126220951332925597876358),(1448,1044949476249747589),(1449,959382182505652371),(1450,27716862014),(1451,8523395679379461947524),(1452,7564011834922329342097),(1453,72845455265533977341075596),(1454,9445872508948314439842),(1455,131957436063918),(1456,12101960372664677203976),(1457,12102005474083973177412),(1458,59847953106111429574983815),(1459,7674638256168252850309),(1460,9150566960191495512184),(1461,3088737),(1462,12986944728737324990481),(1463,515044718053547161499015979150),(1464,596749970605233053198149886094),(1465,1139548160853377249),(1466,139105000104161),(1467,1000352269719158940293994381341),(1468,569517405582639575214889025684),(1469,122060220809399),(1470,4464621025928227135520),(1471,140754468438189),(1472,1860043277261791305),(1473,7785431311700773118084),(1474,69521167673658758919274630),(1475,1720437186975481918),(1476,279807698175895011507852148768),(1477,1540282755446136863),(1478,1013429776952729733),(1479,98967321780264),(1480,1085495068713197741),(1481,106690655276233193636855816),(1482,140754468946093),(1483,132506990731428),(1484,1062977070912151753),(1485,136905037242564),(1486,118211795796118),(1487,14295834772),(1488,7859128219301800099880),(1489,1724939137402593318),(1490,136905171460193),(1491,227054990180374),(1492,137454457340082),(1493,436896996973273110),(1494,17181909193),(1495,1126026915134218418),(1496,12986944719391476154397),(1497,136904700715105),(1498,1139547610023706783),(1499,67),(1500,227054990139423),(1501,1139534415481462938),(1502,1153054010859307209),(1503,117111478526085),(1504,170428664832022),(1505,8560307171481238175876),(1506,89464975227449398050234376),(1507,14430150857),(1508,720662262109577349),(1509,539803820480350808250998997125),(1510,124830852181167595464671319),(1511,36573843258872980180303901),(1512,67103094659984316997820566),(1513,8560239617486827618436),(1514,11806353092076257116189),(1515,210014103412791),(1516,1745029),(1517,15975389310328519335968),(1518,905310946343420049),(1519,1135039063399170237),(1520,111225344864159681416273961),(1521,140754200355017),(1522,72846488539946319787458735),(1523,6641485471804822683700),(1524,2398355985748178763798),(1525,12986944728738600329247),(1526,11806208975237504303121),(1527,21542715454),(1528,1855597951952076832),(1529,17181909223),(1530,13577871053491303743536),(1531,122060220809351),(1532,122060220833927),(1533,75264192600716641195188359),(1534,136905372795105),(1535,1139543212446990500),(1536,1076477972109123735),(1537,586853704657659565798866616452),(1538,7859218287996550955156),(1539,8194885795656483031881627421900829),(1541,16980582641),(1542,1153060609539612820),(1543,1139543211977023645),(1544,194070312574998),(1545,1720428389808480311),(1546,9187518998432269648040),(1547,14295834805),(1548,14295908509),(1549,14430150813),(1551,140754468626620),(1553,1153060607123431581),(1554,27649843304),(1555,139103322226881),(1556,1013431975708008608),(1557,111225344864159680946511889),(1558,77380144848956864553558185),(1559,139104395993276),(1560,1044949476249731241),(1561,98967322140813),(1562,981901280825409620),(1563,1585320401457225760),(1564,131957436039345),(1565,76473265998787457525981352),(1566,117112150016197),(1567,8707908162161957306536),(1568,139104932995304),(1569,1139543210366369956),(1570,9335115446478148223133),(1572,1135026966690889852),(1573,1013429776953188487),(1575,53330676514847),(1576,12876304794493026664514),(1577,716158662347915399),(1578,188022998622230),(1581,138003005079700),(1582,227056735281246),(1583,20605184100368234344513846969725632540),(1584,1585320401322639391),(1585,9298059812248247607377),(1586,4848070369274782622717381442863238),(1587,11806208975238779363357),(1588,8892375589155626950792),(1589,16711589942),(1591,8892344050210917433480),(1592,210014103674967),(1593,12987016787982039621649),(1594,508963939410231334),(1595,136355548889141),(1596,140753663434897),(1597,1139538264241643693),(1598,139104932864201),(1599,210021687107687),(1600,8892402627796626940069),(1601,1585381974309847072),(1602,188026622558295),(1603,1044945627622998087),(1604,111225344864159682557190192),(1605,1720435537305329726),(1606,1008926177124515936),(1607,1139538263235207369),(1609,28253823080),(1610,140754468831411),(1611,140752589553857),(1612,71939646596761015184359593),(1614,122060220833975),(1615,549710364806472495737670254724),(1616,1540282755446333513),(1617,188022327468105),(1618,864795044384989340),(1619,8560329705974398263431),(1620,1067476821644779680),(1621,16710983744),(1622,544997684298965086),(1623,262474118076930293647676858374),(1624,8707881124070914588813),(1625,1071983720075411495),(1626,88512699531280),(1627,963883583378350217),(1628,1157564208629153856),(1629,1071984270166999175),(1630,262474119257666047147497807878),(1631,544992733677674534),(1632,1819512527936544812),(1633,99135754523020228232028167),(1634,1396172513494884393),(1635,108202919607636518030991401),(1636,24093073512),(1637,9297839136966555172918),(1638,9334935305787561263156),(1639,138546787041332),(1640,99135754595085519656919108),(1642,132506990731460),(1643,1044949476249747601),(1644,1396163717401862163),(1645,8707908162161353261224),(1646,111225344855152482161532969),(1647,1540282755446136851),(1648,188029843783767),(1649,423374103261872160),(1650,549705528586604144961552375943),(1651,60150036978055297937506438),(1652,93700532715274969096372279),(1654,123151745204276),(1655,1396172513696210985),(1656,1697913688730034217),(1657,981897982156111924),(1658,99516271738908),(1659,864778549764063296),(1660,981897982156128310),(1662,9298172442926567202940),(1663,981897982156013608),(1664,6198808639032118452264),(1666,6973414252596089569312),(1667,127006747828393),(1668,53199193144132843315757192),(1669,626450254129021398712042291345),(1670,92362601037864),(1672,68010121075103512023670824),(1673,981897982155915292),(1674,12987016787982039916561),(1678,72544109506583723806933158),(1679,188573828309086),(1680,1139548161390158012),(1681,1139538264241578153),(1682,1116980128896811128),(1683,633898146676459638312786477231),(1684,8191142590481790394518),(1685,9150598490336890331256),(1686,9150598493085333971064),(1687,9335137992516180377759),(1688,139099563647088),(1691,87421308928054),(1692,1044962122310926447),(1694,9334903780586948034588),(1695,74962182511230070920511590),(1696,11806425149670294937632),(1697,623994323909315716578583052420),(1699,132504910110884),(1700,1139543212379513001),(1702,508963389251969097),(1703,74962293160180313788874872),(1704,8523220018653901873302),(1705,4169459613798887047206),(1706,1116979577060253751),(1707,1153054010859167904),(1708,8080394567646874599564),(1710,4169401061503622692881),(1711,837766848812695697),(1712,9150661540731674001528),(1713,12102005421855090458692),(1714,1085494517682479270),(1715,136904633532470),(1716,14093821435703147896863),(1718,963883583378350223),(1719,591805161882311353947127013526),(1721,99135754568056224505733137),(1722,1139523419156750481),(1723,16710631476),(1726,126455917625429),(1727,851279296895164548),(1729,9150287688079015387221),(1730,136352327442496),(1731,9150296695277598728215),(1732,1044959371854258309),(1733,8560329705973257265287),(1734,77380587593311189900599458),(1737,8855247895680609230900),(1738,8855473075661977755750),(1739,237502095745118),(1741,8855482117502895767718),(1742,981897982156275784),(1744,9445872508947844579485),(1746,8707908162161353302184),(1748,139104060399804),(1749,31133418915280305019871273),(1752,512560070679870683213390626860),(1753,77380587570814631703576744),(1755,9187298265969394982966),(1756,140752589553821),(1757,111229919670200760267186217),(1758,5132024102214232180264296217116804),(1759,5132024102214232180264296217116807),(1760,5132024102214232180264296217116819),(1761,1062973770028261549),(1763,139104932913377),(1765,139104060465340),(1767,1044949476249747591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2601304,get4 s2601304 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2601304 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12dc08581050721 0x64c082c3a7180a 0x10e43b783c09813 0xb3451b856304b6) (w 0x31541a980ff0cce 0x38c082425b8a12 0x10e6481860e8783 0x1d7449b894d04b5)) (q (w 0x190c1008a2c8ac7 0xd4c67185630f0a 0xd5413b476f8a12 0x240e19a8b8e84ef) (w 0x211c60ec2eb171d 0x21a43da8d629843 0xa742d583990c42 0x11444088db312a6))) (q (q (w 0x26a42e883350672 0x250432586290c4e 0x188423e8b30853b 0x1ec40748295096a) (w 0x2acc3d84c478312 0x188430d82950b56 0x1704623853b08ae 0xa7440c886316ba)) (q (w 0x192433085e70c72 0x17444a089a90c52 0x1c7c3c2894d0a12 0xa76321878d0ea6) (w 0x296052824b16dd 0x25044d486271875 0xa742be8ac10ba2 0x27c444c429d9842)))) (q (q (q (w 0x1e9c69b817a9567 0x1e9e223844308fa 0xb1657982c50969 0x9d43a98c830c41) (w 0x2b063218b250f1a 0x2b042be8d271039 0xe94598818b0bf6 0x308c5ae82c50f9e)) (q (w 0x189c2e8880d1086 0xc2c4a086490c52 0x2dbe31c85091352 0x2b040c58c190fa1) (w 0x1e144a686610bce 0x114443885870c86 0xc2c4a086290ba2 0x2dbc31c85091352))) (q (q (w 0x2b040c58cf496df 0x2534330898f0bce 0x2b0628486430f0a 0x20745ae85f71a4d) (w 0x2cc4560857d019a 0x2dbc61182c5074a 0x189c31486490616 0xa742e889411352)) (q (w 0x19041758084853b 0xa541154085853a 0x1e9c5ad87bc9583 0xdd40be81870692) (w 0x1ffc4ac837d0fea 0x1e14385894d13f6 0x17ec2c886430f1e 0xe941d88b3111a6))))) (q (q (q (q (w 0x28c416287df15ea 0x18e44378c231066 0x17444a086290c92 0x21444f8853105a) (w 0x138a042c30b053a 0x2144d4429d81d2 0xb160d78242810b 0x115c3d88aa50fe5)) (q (w 0x14d40be81890302 0x33841fb48338a6e 0x25b437c495980ce 0x8ca552cc37180e) (w 0x86c36083250d8e 0x240c423421b8072 0x17062e08d3c8467 0x1b061d288b50cb5))) (q (q (w 0x2d9c2ee81d715e5 0x29604481a1014a 0x9540d0c2df10c1 0x1b1c05287ee8d8f) (w 0x298422b87ad0522 0x1e341d287530a76 0x2df43c4864310d2 0x18e443b88111b26)) (q (w 0xcd419c833b0a12 0x1bdc044808c814b 0x25342848b3f0f1e 0xb7c43086430f0a) (w 0x1eb43f7829106c6 0x364c0c481810f12 0xcec31c85c11022 0x2940be83350656)))) (q (q (q (w 0xe944ac408d810a 0x1b1e3d88899014b 0x1d4c29d8a6108ae 0x2df43c2878d126e) (w 0x22d62c685090c86 0x6a3c8c1f10f21 0x153402883ef1966 0xeec2f388a10d1a)) (q (w 0x1c9c20183b50772 0x226421d882f0462 0x14d427a84eb182e 0x1b4c37b88a3112a) (w 0x1e343a9871f0f1e 0x142466f878b0ef6 0x2f7244ac785126e 0x23a2481c899190a))) (q (q (w 0x3a44818469112a 0x6240c087b10fe6 0x24dc31c85c110c6 0x142432786430f0a) (w 0x23445388b50b1a 0x21da046c0850466 0x214119c63905d6 0x208416287b68b83)) (q (w 0xd2432d86291516 0x25343a98a610cca 0x2df432187850f1a 0x142460e85c10b1a) (w 0x9d458442c5811a 0x197c2e486110cca 0x220a2e0c50908d2 0x1b0443448b58d82)))))) (q (q (q (q (q (w 0x25343bd85c105d6 0x163432187850f16 0x8cc0be863912ca 0xb16162808d010a) (w 0x1f5455984691129 0x18e44318c2301d2 0x8ac4508bcd10fa 0x177c314864b142a)) (q (w 0x1424327865f0cb6 0x190c3c2894d1032 0xb1442388a70b1a 0x1be2046c085011a) (w 0x1d4c61b896d163e 0x33043c2878d129a 0x2c943cc864304fe 0xb043e542c58a12))) (q (q (w 0xb1404e8d950a9a 0x18e443b8c230fc6 0x216c48a88c30616 0x1f8c6118a1e858b) (w 0x23404282c50316 0x213422b80a4858b 0x2c92052cb7d0a76 0x210a2e0c2870b1a)) (q (w 0x2df44268639182e 0x23418585c10a12 0x308c5c746c1858a 0x1e443eb47cb8f9e) (w 0x43408288691912 0x1f44430899b0662 0x12e431c87ef1022 0x1fd43c5877b003a)))) (q (q (q (w 0x1634321878f0e16 0x6140c587cb050e 0x21418586c102fa 0x1f823c8c08d058a) (w 0xab40868d5118ba 0x1f343e487d31462 0x14243c287911846 0x190c3c7870b0fea)) (q (w 0x62c3e582870b1a 0xb1418586c1030a 0xb6c50f42ad811a 0x25344c782c5911e) (w 0x21428486430f0a 0x1dbc16246c1811a 0x1f8c611879a8f23 0x36543c8817d0316))) (q (q (w 0x1b0404e80c90b22 0xab4046808510b6 0x1e1449b80a48d83 0x1e343a98d150f56) (w 0x1f2a052c5090c86 0x33fa052c0a50316 0x12ec3248ba1155e 0x1534406865b102e)) (q (w 0x92451d86391086 0xe942a6855514b6 0x15f404e80c91b2a 0x86c25e40a5814a) (w 0x181c5528ae3097e 0x338c29d835308ba 0x193c2e0827716fa 0x1e3c369870b050e))))) (q (q (q (q (w 0x1e2c3bd878d0ea6 0x2c6458d89371456 0x16343218785129a 0xf0446a421b8a12) (w 0xc143f088311002 0x263c234817d116a 0xccc2e485e919ba 0x1dec3c2894d0cbe)) (q (w 0x1e3c3858a1d0f16 0x14242c68643050e 0x1b04052821b0316 0x236042808d055a) (w 0x296046833514ed 0x236210dc08d14ed 0x2c410d89d50fea 0x29444f82870616))) (q (q (w 0x2344298085120a 0x1e2c3bd8ae2814b 0x1cc4557864311fe 0x37407784bb191a) (w 0x17242ef85dd0c92 0x197c32d8551102e 0xbac43740ef905a 0x23410dc639113e)) (q (w 0x18e4077886e855b 0xab414380a50162 0x2344298085120a 0xddc141834a810b) (w 0x11f4053408d86fa 0xe5c0398055001e 0x29cc0b480db0272 0x3ea052c0e302c6)))) (q (q (q (w 0x13fa058c4bf01ea 0x321460240ef98a2 0x53c0a682bc81eb 0xe3c66f82b481f7) (w 0x1bdc01d86948507 0x24dc66f838f0f1e 0x13d429a403b8f0a 0x253458f42ad88ca)) (q (w 0xad63c687530f0a 0x2a4c18f806f17cd 0x4341b3829516b6 0x20443f788611a16) (w 0x21a2182c7d10f5a 0x1fbc3e888111812 0xcd647b89148667 0xe3e3ce873b146d))) (q (q (w 0x142429d8b1f0862 0x24dc4a6843c8863 0x10c628484310e96 0x10f618d827f06f9) (w 0x12ee1d28c170ddd 0x369433085e70c3d 0x13fe2e885970a9a 0x14bc0428673130d)) (q (w 0x17062848b808aa3 0x14410582cb097d 0x1e3c369814b0076 0x14243218785126e) (w 0x1a5616d8b128c0f 0x165c5cb81c10c0e 0x305c44c85c11142 0x30844b684030aa2))))))) (q (q (q (q (q (q (w 0x228c58a85d10f0a 0x193c30282b50ce6 0x1e343a9852f010a 0x138c44c45518c86) (w 0x320414a8c448c0f 0x22842cb8b970c3e 0x181c23589290f62 0x317c0718b4d0bce)) (q (w 0x24dc00e85510faa 0x2c542e88785129a 0xad433988a31032 0x142429d84570a6e) (w 0x14bc042864f0c0a 0xad6321878d0ea6 0x1546330825d0b9d 0x32f2303c233114d))) (q (q (w 0x1b0625e84bf0072 0x2df422e8b19195a 0x14dc29d84eb0c0e 0x1d4c3c2894d126e) (w 0xe7a303c6430f1a 0x11a453583e700a2 0x181e2848606873f 0x1a12377c59b07f9)) (q (w 0x11a4320852f0466 0xad43c687530a76 0x1e46321852f010a 0x236c07181a91809) (w 0x6a607887e31072 0xbac3cdc63910d1 0x1f3607187e08f97 0xe941fa84b70b36)))) (q (q (q (w 0x1e440d48a150f96 0x1a1425e84bf076a 0x24dc320853b08ae 0x1e343a98785129a) (w 0x21415a86070c86 0xf043f941a98a5e 0xad640c88990faa 0x12da0d4c5090351)) (q (w 0x181e1d283f581c6 0x1d4c0d48509186d 0x12ea0d4c6430f1a 0x3246ca87918a9a) (w 0x2e6445048178afa 0x225633985d11132 0x15f42c38591102e 0x14bc0428c210352))) (q (q (w 0x8ce33982328353 0x220400d82cb160d 0x100c37b803b00a2 0x1e3438f843b097e) (w 0x1e1449b878f0da6 0xbac0d0401b8c86 0x6c45ac6390343 0x1b5c387839f0776)) (q (w 0x1c7c00e82ad09d6 0x14d44a68b19176e 0x10ec3c6875308d2 0x83200dc6430f0a) (w 0x1a2c35580510502 0x1ae4389818e873f 0x337c1658359073e 0x16ea0b6c16d176e))))) (q (q (q (q (w 0x7042ad855d0a9a 0x184410783990b92 0xf7c144805315aa 0x1b4c0b68a66873f) (w 0x15763c289370f1e 0x2c61ad80b10b95 0x1aac17d82bd0341 0x2c40c789b90d72)) (q (w 0x80c0ff80510aba 0x184444085ef0502 0x3bc20d84170c12 0xeec5db878f0d42) (w 0x14d421d84bf097a 0x1dec58c875308d2 0x25343c6871f0f16 0x1e1449b864f003a))) (q (q (w 0x5b445a40b18c86 0x2c444b8b4d04ba 0x12f425f83bb073e 0x2c6411984690036) (w 0x1e3c36981a90c82 0x1c7c3c2894d126e 0x190c3c5877b0f1a 0x14bc04286731842)) (q (w 0xec34a401b8a12 0x3ec028840310c6 0x14d41f784eb09ea 0x1d4c38f878f0d42) (w 0x228c5db86430f1a 0x21f4165814a8077 0xf9410581d90952 0x15540e083990076)))) (q (q (q (w 0x22842cb854d172e 0x328c25e8929097e 0x1e1449b878f0da6 0x1aea01dc8a70c86) (w 0x95466f818f0d1a 0x18542b940b1976e 0x229c2cb88e909fe 0x144105416d8a9a)) (q (w 0x5b40a582cb0162 0x15540e083991ae6 0x22842cb854d172e 0x24a425f83b50776) (w 0x229c2e8803b097a 0x6a429780850c9e 0x253449b878f0da6 0x190c3c6871f0f0a))) (q (q (w 0x1a1201dc01b1842 0x190401d80b18c0a 0x142400d852f010a 0x3d431c89ac8037) (w 0x14243218785126e 0x19cc0be801d1072 0x5b607180f48077 0xee339803b11b5)) (q (w 0x8f4123883315fd 0x75c3ea898b01f6 0x3a4071862d10c6 0x178c2aa81c1005a) (w 0x16ac62184e30ba2 0xec44c88a7074a 0x6a429780850a12 0x1e343a9878f0d42)))))) (q (q (q (q (q (w 0x1b0201dc01b0c86 0x253449b84eb1602 0x1e343a982ad0f0a 0x4bc0a040fb8c86) (w 0x134c44b84d90692 0x12e429a845d0d82 0x12fc0788b190a5e 0x5f43fc8c5d01f6)) (q (w 0x2c640c089370f0e 0x1d4c1568785129a 0x21c207dc6430f1a 0x2f4c2cd81418c72) (w 0xe941d38a8b182e 0x6c01d80fb18ba 0x14240d486430f0a 0x12dc31c899a81f7))) (q (q (w 0x3ec3e5801d074a 0x1904342401b8036 0x181400d852f010a 0x142462e401b8076) (w 0x27604e88168077 0x3ee29780850ce6 0x161c2c88895114d 0x15f407d88470b1a)) (q (w 0x6e29780850036 0x14da07dc1c1172d 0x1ca20c7c50309d6 0x19c02e874508de) (w 0x12f42d583b507ee 0xe9c5458c1717a6 0x1e1449b853b08ae 0x275c1d2878d0ea6)))) (q (q (q (w 0x13fa0d4c5090343 0x7fe42a898f1386 0x299413f88031649 0x12f449483e503fe) (w 0x24dc3c786d308b2 0x214320836b0d0a 0x6c3c2894d0a5e 0x1e343a9853b08ae)) (q (w 0xb6c3cd42038c86 0x1e1410185631106 0x2c4284801b0c86 0xdac29780850c82) (w 0x64c1e042038036 0x190c0d482028467 0x114449488548353 0x24dc14a80a50682))) (q (q (w 0x41442686430f0a 0x38c068808902fa 0x1fb40c587cf101a 0x6a40c687ab030a) (w 0x21432086850036 0x80e00d836b0a5e 0x5212ecca101dd 0xec405584a903ea)) (q (w 0xe342aa84ab0fa6 0x1e143f085970a9a 0x7d425440158772 0x155405587f11642) (w 0x15345cb84ab071a 0x2ae3c288010b2e 0xd94140c295063d 0xbe441887bf0612))))) (q (q (q (q (w 0x19741a1834108a2 0xb1c18242ad8ba2 0x8ec3d3891b0382 0xd241b7836d0c1e) (w 0x263c5328b310762 0x192432984b50cca 0x2ac15686290c56 0x5407184bf01e2)) (q (w 0xfbc1dc804d00a2 0x107420b8cc307ce 0x14d412e83ff0836 0x190400e84b90c9e) (w 0x1e3c350878706d6 0x1e343a9871f126e 0x6340c5818502fa 0x80c00d81a9176e))) (q (q (w 0x14bc0428b190ba2 0x563218785129a 0xf943f080fb041d 0x2c6c59584bd0772) (w 0x2c6449b878f0da6 0x2ae3218785129a 0x94c2e780911175 0x20c4139880101a2)) (q (w 0x83410781c1172e 0xee41f28b1b1656 0x2c642e8878f0da6 0x11643218785129a) (w 0x12f4071877308c2 0x116423086f90156 0x62c0c28937002a 0x80c00d81a9176e)))) (q (q (q (w 0x1e144a68b190ba2 0xb6c3da40158c86 0x8240e08b971116 0x246c3ba86c903ce) (w 0xd541b784390b9e 0x1994330898f14ca 0x25343c786a10da6 0x24a420085d1030a)) (q (w 0x24dc25e84bf0072 0x6a400a86430f0a 0xc7a00ac2030036 0x43454983650dfe) (w 0x344441821f052a 0x1fe43db856301c6 0x12e400a87d91042 0x6140be86430f0a))) (q (q (w 0x6c0d4818d0316 0x138400740158a5e 0x75c3d2898b00ba 0x39c071862d0716) (w 0x138c2f1855501d2 0xe944eb85ab1886 0x6340c585d1002a 0x1904342801b0352)) (q (w 0x6c1b5852f010a 0x19041b580b0802b 0x6c00a852f010a 0x2adc4e040158a12) (w 0xef201cc7ed0c72 0x2462e88b970582 0x17dc5b88c810455 0x1924598808b08fa)))))))) (q (q (q (q (q (q (q (w 0x66c048865d0c96 0x15342aa83ab172e 0x1ab44e040918ba2 0x1eaa055c74b0c72) (w 0x2ac29d846b0122 0x15f41ef881d0072 0x1f3c0c58015019a 0x18e44d140398036)) (q (w 0x7401c884d09c6 0x1dbc37e88688073 0x26da048c5910c72 0x161c00e81a1053a) (w 0x181400d8091002a 0x1f62048c0150072 0x2440c587e11732 0x6c01c85870b22))) (q (q (w 0xe62e880150afa 0x24655b86391a19 0xf8c25e8a1903fd 0x292058c53b08ae) (w 0x22414a8cdb0682 0x6343d580d1043e 0x26f43f680ab0162 0x33400d884d0122)) (q (w 0x20742a6855f028a 0x174401c80e3173e 0x2992048c0150afa 0x336c3c2822d129a) (w 0x1dbc44182db136e 0x15f400d801d0862 0x15342af85d10c0a 0x16440718b9f103a)))) (q (q (q (w 0x29601c80150122 0xd0423e8da91b39 0xa542fc8cdb0c3e 0x1fe43db80d1043e) (w 0x16440528185031a 0x15342aa83ab0122 0xe40718b9f103a 0x3342be801b0ba2)) (q (w 0x142400a809d002a 0x14dc27588ae802b 0x204c685401b8a76 0x7f44be403981c6) (w 0x1fac0b687c88123 0xf04441409d8ff2 0x29617188150fa6 0x1f62055c2ed10ed))) (q (q (w 0xe641087b70072 0x412058c2ed0fdd 0x33641c88db135a 0x204207dc2ed10d1) (w 0x3d607d80f505da 0x234554834f1a81 0x3d407488730df2 0x2edc00e80cd08ba)) (q (w 0x11bc17687ac811b 0x2c4046819b0156 0x30dc29d8015031e 0x2c61718882811b) (w 0x52066c6731859 0x5b64c380f585e2 0x62c0d0c01505da 0x1ed42ce838c8353))))) (q (q (q (q (w 0x68431c882f05da 0x79e1ef8643002a 0x5431c81fd1381 0xbc445341e783ce) (w 0x22641d28c3083ff 0x3362d685d1019a 0xe94101c5b307f9 0x1b1a11dc69f11b6)) (q (w 0x115c3c289370f96 0x190c3c687530a76 0x1a4101425d83ce 0x11bc12e4203874a) (w 0x80c0f380cd0476 0x1e343a9853b08ae 0x96a11dc0150c86 0x18e4046425d8c0a))) (q (q (w 0x1c2c11d86fb04ba 0x253449b878f0dee 0x190c3c687530f0a 0x332046c1a903ce) (w 0x1fe2066c01504ba 0x1edc0d380391716 0x80c3ec80cd12f2 0x33600a853b08ae)) (q (w 0x95407a825b0569 0x234066817d0c0a 0x25343c6875303ce 0x1e3c37b8785126e) (w 0x11dc68940f58c86 0xe9410184830bc6 0x15a0d4c7d90f4a 0x9b4205810b03d2)))) (q (q (q (w 0x27c221844100de 0x344044828d152e 0x208401c87b700ca 0x6340d480e3173e) (w 0x2e2c04e82f1056a 0x234066817d01ea 0x1e3c37b80150a5e 0x1d4c3c2894d126e)) (q (w 0xe60f386430f1a 0x14ec22b82030161 0x190c3c68753002a 0x27202bc03903ce) (w 0x2440c2818b014a 0x79c01c805702fa 0x543218785126e 0x223c16c88768073))) (q (q (w 0x21a4175889880af 0x2465b58642811b 0x284a01cc5090071 0xf141fc409d8b66) (w 0x2a9c03489d7074a 0x15f42c58899014b 0x6e405240b19032 0x162c43440cd94b6)) (q (w 0x18e44088877014a 0x2fc410140a58282 0x218443485090ac6 0x15fc0b680150c72) (w 0x28da07ac0390b0a 0x1e7429d873b07c6 0x267c356898f0e96 0x18e443088710a12)))))) (q (q (q (q (q (w 0xe42be801d0c0a 0x3d405280f502da 0x29601c857d002a 0x29605282ed0029) (w 0x1e1207ac2e91141 0xba4453410b8df6 0x2c4453416d8afe 0x3d60b680f48163)) (q (w 0x540d486070f35 0x6340c581410b0a 0xbb40d08039014a 0xe3c4c7416d802a) (w 0x89c2fc8c99076a 0x18e43e88509188a 0x1744698854d1a46 0x181401c857d002a))) (q (q (w 0x2940d089770316 0x540b68d4902da 0x3c647898a82db 0x178c1fc844107ba) (w 0x1a61d280690406 0xe400a80f50b25 0x162c3f140f582da 0xbc405841a18fb2)) (q (w 0x5b401c801501ea 0x15f403486a48163 0x2ac2c5833281eb 0xbb40d080e30c72) (w 0x6140c5857d019a 0x5b405280b101ea 0xe625c80150072 0x21a2052c0090729)))) (q (q (q (w 0xe2058c8710b0a 0x32e200ac01505c6 0x214c04988890556 0xe600a88ff010a) (w 0x5416a86391395 0x2dcc31489690072 0x33ca049c0390ba2 0x151c59884850426)) (q (w 0x263c13a85011256 0x1c2c350894d0fea 0x1e643c7878502fa 0x197c18583530c86) (w 0x2dcc31486490ce2 0x2a2c40e89770ba2 0xe42e88b730c52 0xe43388a0f0126))) (q (q (w 0x24e00a8a768073 0x1a4c554416d85b6 0xe60b680388343 0xb542e881271291) (w 0x254a01cc0390ce2 0xee457c416d9b86 0x1e144ef801519da 0x234c04982bb0c86)) (q (w 0x32400a88ff10a6 0x17a441341a98072 0x1514280892883cf 0x190c3c289370366) (w 0x7ea0f4c0c90f36 0x190c3c281fb8bd2 0x14044ec83a08427 0x8ee453889905ba))))) (q (q (q (q (w 0x6a401c814103d2 0x229c109889883d3 0x7a412ac6751142 0x7a60d480390192) (w 0x7a40d48a011365 0x7a411d88a083d3 0x32412a81a90072 0x216a0f4c1a90072)) (q (w 0x2f4a0f3c9df03ce 0x33c4162423b81ce 0x324321878503ce 0x2bc0aa819084ab) (w 0x40427d837d015a 0x1af43a382370472 0x100c37087690d66 0x2d345f0841503c2))) (q (q (w 0x2b8c6158ba70ad6 0x954143843b0bd2 0xcd45db8bb919e2 0x277c4a6877b03ce) (w 0x1e143c5870b0d6e 0x193c1dc86430f1e 0x2b60648015003a 0x11c41be8097041d)) (q (w 0x1da43998237046a 0x2f8420a84330db6 0x25343bd8b4d15c6 0x1e2c38586d3126e) (w 0xa1c321878f0f0a 0x22b446d88d70bd2 0x5432780ad109a 0x25e0f480390192)))) (q (q (q (w 0x98c0b140ad8282 0x29c04082a90682 0x1540d8847b0142 0x2b3c3f487bf010e) (w 0xeac1d88c7b1662 0x12dc316849b0732 0x16ec05680e912d2 0x21540f4836b0c82)) (q (w 0x1e3438f890f1062 0x6a404b88d50c86 0x29da01cc0390192 0x86a04bc015182e) (w 0x25c01c40ad802a 0x29bc6bf865c812f 0xfdc1e3800f0bba 0x305c3a1805d1896))) (q (q (w 0x18a41d285e3074e 0x18e4545849d0c5a 0x319a01cc039012e 0x1814147405d862e) (w 0x2be2d98068812f 0x4065d382cb0ad5 0x4020a0ccb9012d 0xbc444c410193be)) (q (w 0x7fc2f4810082ab 0x12e405781550772 0x40600a80390282 0x234a04bc671012d) (w 0x3d42c2809700d2 0xbb443740698afa 0x3d600a80390c72 0x5403481011849))))))) (q (q (q (q (q (q (w 0x229a080c0390972 0x198a0a0c87705d6 0x5042f481010cb2 0x1a431c80f5012e) (w 0x25f401c84b9002a 0x2bc31c81fd011a 0x2aa046c4b90072 0x1e144a68353127e)) (q (w 0x84c02b40ab8c86 0x2bc04680fb0156 0x12e400a80690c72 0x15e01c80f5012e) (w 0xe431c82ed10e1 0x2f94518403980ae 0x195461f40578caa 0x2362a982c680d3))) (q (q (w 0x1b3c04f40ab8cba 0x28c402b808908ae 0x15c500865c80af 0x9d414287bd0336) (w 0x68202bc853105a 0x83c1ba81db00a2 0x2bd466180570412 0x1ffc66c81c10732)) (q (w 0xd4c63d85570aaa 0x15342cb85d112ae 0x21448088b90072 0x1b4c37b870b0126) (w 0x1c7c3c289370f1e 0x214c2c886430f1a 0x19043428145002a 0x234c056836b010a)))) (q (q (q (w 0x7cc3984057802a 0x2ae40ea8ad901b6 0x155c32e87ff13a6 0x17444ab835318f6) (w 0x2364416854d0b2e 0x543ef83410072 0xdac32080570d0a 0x190c3c2894d126e)) (q (w 0x23644298591015a 0x5404288d30126 0x24a02bc09301d2 0xd202bc05705da) (w 0x197200ac039002a 0x2abc5188b110aa6 0xeac1d8872315fe 0x18c424e849b1032))) (q (q (w 0x25a417584b70c52 0xaec2a6864f01d2 0x156a01ac039002a 0x2abc51840858762) (w 0x1fd440a40938722 0x203441c828705b6 0x1c2c055830b0126 0x2dd406486430f1e)) (q (w 0x127424d83b11662 0x25a425b86290c62 0x212049c54d01d2 0x24c00a408583aa) (w 0xd602b8039006a 0x5601a82ed0029 0xe42cd80cd0f21 0x19cc4544015802a))))) (q (q (q (q (w 0x1c5c1f540358cd6 0x15e12c80d08073 0x1e92049c35307c1 0x2112055c18b031a) (w 0x2b243f440ad86a6 0x2be4b4862d004e 0x3261e485a70aed 0x2baa066c4990991)) (q (w 0x2cc43cb40f58bee 0x40659884ae81f7 0x101424086031901 0x1dc46274141843e) (w 0x55631e88ab1012 0x21c42f3854d19d1 0x19dc43b893f0cc6 0x24ec43741a186a2))) (q (q (w 0x1c043ae894d0342 0x2e920d0c31d124e 0xb340ef8871106a 0xddc380875d129a) (w 0x210c17a886306a6 0x62c1778a0305ee 0xbbc17a8863063a 0x7dc0788d288353)) (q (w 0x15d40ec804905a6 0x14042f3854d0ae6 0x1d744a6898f0cc6 0x20dc1ba88710e02) (w 0x67c43b8353050e 0x1fbc0d4886f0cee 0x210c501831d0342 0xbd43e8886310f6)))) (q (q (q (w 0xbbc173864505ee 0x7860ed8ac48343 0x199c13782711595 0x2a542ba85e7060e) (w 0x2f0450480f103b2 0x2024489854d033e 0x1814322863d1212 0x1c043ae8cc5129a)) (q (w 0x6843b8828706ea 0x14042f38b3483cf 0x3c40ec8a7d0aea 0x5fc4778bc11412) (w 0x244c47e854d0c7e 0x1d744a586450fce 0x18f43b883750e02 0x1c043ae8cc503ce))) (q (q (w 0x6843b8828706ea 0x242433b892283cf 0x79e0d081e70c7a 0x79c0f4c63d10bd) (w 0x12ba0f3c1a105ee 0x1c320ffc4b70476 0xd4c0f342138a42 0x14845e8854283cf)) (q (w 0xb9c0f38a808437 0x163c64441e78342 0x68417a8154846b 0x63429d415583ce) (w 0x133429283d88473 0x1240fb423b8996 0x4fa12ac5750ae6 0x5bc05c830302ae)))))) (q (q (q (q (q (w 0x250c24a413f8cb6 0x9665458409081a 0x19245dd813f0ebd 0x126c12c413f8a8a) (w 0x125212dc8ed04b3 0x4fc47d425d96ea 0x150412d801d027f 0x972131c5450346)) (q (w 0x2eb43248409081a 0x15140d1854104c6 0x32641f88d0684c7 0x16342f388e5109e) (w 0x190c306857d0afe 0x21ac3c3877b065e 0xdf431c87050e0e 0x115c32d8b950616))) (q (q (w 0xa2c32b85c911d6 0x1ee412e848b11d6 0x103400e80151136 0x1d7a139c6490812) (w 0x9cc4708bbb02de 0x5f40d281a304c6 0x98a0b7c5410a8a 0x68c12c816f0c6e)) (q (w 0x9720b7c5450a82 0x1924204840d0362 0x4fa0d2c5450a82 0x97431b801d175a) (w 0x1924204840d0362 0x227209fc5410a8a 0xd1212ec89b002a 0x2e5432d838512d6)))) (q (q (q (w 0x163406042638c92 0xbb41be884f0e0e 0x226c1a2828b0183 0xc2c3dc817d070a) (w 0x1394181815704c6 0x96447584570a8a 0x122c5ca813f091a 0x172432d8541034a)) (q (w 0x23920abc6490cae 0x22145af884f03da 0x2f3c1b9858d0afe 0x1f6c475886b194a) (w 0x6ac4e6828b0182 0x2eb4470825b184e 0xc2c2e48157093e 0x14bc324865b0cae))) (q (q (w 0x1ee422b854502fa 0x964475816f0ff6 0x15040d2848b091a 0x9bc1b440c1827e) (w 0x176419c865e827f 0x21ac00e886c82af 0x5400e871482df 0x7b61e184c8834b)) (q (w 0x336a12cc51d1569 0x7b212dc557048e 0x2d441ca41ed8a3a 0x9ce28e854884c7) (w 0xa2e597801d1869 0xa3e220800f07b1 0x21e214ac6371121 0x14c54e429d8c6e))))) (q (q (q (q (w 0x21ac17a8b448553 0xab414e863f055b 0x1e5a15ac4a705ea 0x3c00984110722) (w 0xb162438b8d186a 0xab416a89510929 0x15144158519058a 0x6cc33a82b5192e)) (q (w 0x146406042ad85d6 0x12bc31b8c348183 0xe5417a877d0722 0x2400780130822) (w 0xab413980c11556 0x269a139c6750366 0x18fc3a142ad8c6e 0x133426d852a856b))) (q (q (w 0x160466842c5899e 0xb6631e892485a7 0x21e2174c6850cbd 0x19c43442fb9aee) (w 0x3b44da43038f5a 0xe4c1ca84c8860b 0xcce33b8bf28613 0xcd6443801d1109)) (q (w 0xcda19cc46d073d 0xdda19bc6df0ed6 0xc5c627434597de 0xdb62cc855886d3) (w 0xdd21c2c319189d 0xa1c41b438d8632 0xe7e2888928871f 0xe8600e801511c5)))) (q (q (q (w 0xef6436801502dd 0x21021e0c5a91785 0xb9c39643c58c7a 0xf8600680070022) (w 0x16a42ab85d10789 0xbbc3a181bf0372 0x44003800d107a 0xf1617b883c8373)) (q (w 0xd4c1e287c1072d 0x1c006872307c2 0x20f40dc88390022 0x166468e8a94878b) (w 0x6e41e2883107c3 0x8940df81bb107a 0x6ee2e88b968373 0x340d286351081))) (q (q (w 0x6960dc80070022 0x1c5431c887f1021 0x3400380110e56 0x8962ee855a837f) (w 0x6e40d28637037d 0x6260c48b6c834b 0x1c00882f500e9 0x69437381a5001a)) (q (w 0x362f4880a800f 0x462b383bf0ac9 0x152a03ac35f0e6d 0x15120dcc82302ba) (w 0x43c4ee41bf8a32 0xf160038308877f 0x3c408a82290e59 0xe4c1e28501099a))))))))) (q (q (q (q (q (q (q (q (w 0x1332114c007072a 0xf1600383950726 0x325432f8d510661 0x1fdc08e84cc87c7) (w 0xe4c1a983570e5a 0x8a61148007072a 0xe4431b87970e29 0xd7c39643e5800e)) (q (w 0xf1425c811513d2 0x15cc1358600878b 0x1c4400843e78aee 0x1bdc6cb43eb8e4e) (w 0x8a41708afe87e3 0x1c203840f0816 0xb863ca86648453 0xe541c984cd01e2))) (q (q (w 0x1c114872d078a 0x8a428083088453 0xf944644229800e 0x18ec39243c58452) (w 0xffe2d18b4e87cb 0x1c1c883951599 0x1c5414583e48803 0x101c20583c50802)) (q (w 0xad615a8007081e 0x9342ad82451545 0x1c5400381ee87cb 0x67c04741ef856a) (w 0x14745fb42b58a42 0x104628c8bf68803 0x105600e863b1249 0xbc1c5441791da)))) (q (q (q (w 0x18b42658bf70212 0x10760c686ec8717 0x3d2218c5070df1 0x111c04f40f5879e) (w 0x148c3af44338152 0x2d3c5988cb70873 0x15340958ac91ade 0xee453a412b874a)) (q (w 0xa1c1c6444783be 0x141c22c896e871b 0xc401684b288a3 0x113c26444718932) (w 0x113c26744838ae6 0x362c5a744a98896 0x2cc05c815e8957 0x138624e8b52897b))) (q (q (w 0x5a2136c19304d9 0x1d7a1a3c161068e 0x19dc2a044e38a32 0x15341b644e588f2) (w 0x13ee2918b3086db 0x12c2019c3b10065 0xf7206ec49d01ba 0xf7600180630dde)) (q (w 0x131227fc93103ad 0x145c42f81df14a6 0x2fb2281c3b901fa 0x2d1c36e45478306) (w 0x634181454984ee 0x2ca41e180088aa7 0x1d0c15b80948abb 0x2d0c6538d230192))))) (q (q (q (q (w 0x15f46c985610a9a 0x11405e8262812b 0xf9c2548483088a 0xf245d2854d152a) (w 0x15f43028811008b 0x160c4ba40bd90f2 0x19b443780bd10e2 0x5bc04a88790c8e)) (q (w 0x12c204ac57d0c0a 0x129c27b80bd9336 0x98e1d584b68193 0x19a40be85010a89) (w 0x77c1438353134a 0xb9c43082f71086 0x21dc2be8bf310e2 0xade32082fb0b52))) (q (q (w 0x133a17dc64105f5 0x20ac2a081230882 0xadc32345618a3a 0x1bdc6778974856f) (w 0x19041a9893f0f46 0x19ec431867710ee 0x5a22b1ca03056e 0x1e8c039870b0b62)) (q (w 0x1404096898f00d6 0xd4c1e28b5701a6 0xebc1f2834680d7 0x1ac06f807980f2) (w 0x153440884e319e6 0x6ac4318843050e 0xf162048bca80d7 0xac2ab8bdf02d1)))) (q (q (q (w 0x8a41e28a2f1642 0x1ac08781090242 0x2fec4e28b4f079e 0xbdc33b88770cf6) (w 0x280c2cc82e70a9a 0x158c43881a10356 0x952035c2b70cda 0x155c22585e5043e)) (q (w 0x28bc1d48b2107ae 0x142a684ab008e 0x12f203cc54d00f2 0x155c21386e917be) (w 0x1d0c05c84ff06da 0x12ac090804700f2 0x153417b867b0cee 0x6840d5859905ce))) (q (q (w 0xadc336856310e2 0x26541eb407980d6 0x2e65648b4f07e6 0x9541fd844507cd) (w 0xecc3a181f9079a 0x2e409680e301a6 0x153417b8677145e 0x6840d5859905ce)) (q (w 0xadc336856310e2 0xf8205cc07900d6 0xf5c66d8049043e 0x15342cc83a3084e) (w 0x300c5cd43c5880a 0x2e420283e7078a 0x166417b82b70cee 0x1ac2b188710a9a)))))) (q (q (q (q (q (w 0x37c012812c80d7 0x6840d5807900d6 0x158c43885990a9a 0x1d0a012c2b70cda) (w 0x1d0a035c1130212 0x18b424e84ab008e 0x12ac4f88c0080f3 0x2e942cc854d00f2)) (q (w 0x94437882900d6 0x2e64fc807985ee 0x15b422583a707ad 0x2e431684990956) (w 0xbdc012886f05ce 0x14e203cc0790006 0x166403c40b99482 0x6861438b8880f3))) (q (q (w 0x21ba15bc2f71085 0x43c3f743a7804a 0x2cd414382b6878b 0xd5c2d780450fae) (w 0x5bc4b988771022 0x143c43d8869094e 0xf963378bac856f 0x61415b43f390f6)) (q (w 0xade43483f310c6 0x2714316810f0999 0x24fc43843f38792 0xdec380894d07e6) (w 0xa1c0fe82c906a6 0x21ec0b7897310ee 0x138e4a6893e897b 0x4438885051429)))) (q (q (q (w 0x1dec5f0846508ba 0x1c0438389df129a 0x25400e887310ca 0x21a4253897310ee) (w 0x273c16b401190f6 0x159c2b281d9076a 0x8dc2a48a1485af 0x1ddc5f0860b08ca)) (q (w 0x21cc43282d713be 0x2544d2834d0692 0x25cc43b828706fa 0xcda16bc87b02de) (w 0x2f843058465046e 0xdf416b879f0ef6 0x26941a683550022 0x25443988710fae))) (q (q (w 0x218408e8877050e 0x1fbc4348973097a 0x21ec253816f056e 0x442d180448023) (w 0x129c0b789731022 0x2972008c87b10d2 0x2c3c1f5411d86a6 0x2d543a5423789da)) (q (w 0x4741a984e7046e 0x21cc43288710fae 0x25cc43b8095003a 0x4442182e510c2) (w 0x11443d84a710d2 0x204400888430b72 0x21a4253816f12e6 0x1404334401190f6))))) (q (q (q (q (w 0x21c411481df131a 0x210c06980df06a6 0x43c4fa886107e6 0x1f4417387ad05ee) (w 0x440be818b031a 0x5bc4b98877012a 0x1fbc43d8869094e 0xf944314011856e)) (q (w 0x46434887b0022 0x21ec0088c7d10dd 0x43c53e401190d2 0x14243f7886d008b) (w 0x160c334880b0a02 0xd4c43b87d7050e 0x21c40ef802510de 0x44435887b1816))) (q (q (w 0x25650188631086 0x1f440c58bb31669 0x142459d87ef0466 0x280c1a9886b1022) (w 0xa1c434802510de 0x21ec008807710ee 0x2c8c0908078823b 0x218c04a811d10da)) (q (w 0x210c008886b10d2 0x21da008c2f705ea 0x4443d8d4d1816 0x4761438a32812b) (w 0x280c1a988770b1e 0x2fcc6bb85e70cd6 0x210c04a8871174a 0xbdc43d85090022)))) (q (q (q (w 0x143c1e28a7c812b 0x46418441218a02 0x1aa0b7cb570236 0x25443682298b4a) (w 0x21dc3eb811c846f 0x218c3f783571816 0x21c42c4887b05ea 0x13ec00882f71086)) (q (w 0xbc06b874307aa 0x133422489b5095e 0x1264090823714fa 0x2f8208ec09510da) (w 0x162443b87d708d2 0x302c43d412190e2 0x1f5c23481a0846f 0x21c42c4823710ee))) (q (q (w 0x218c0c582f71086 0x21ac278801105ea 0x2e220d0c7d1023a 0x11a414382379766) (w 0x68403b88770b1e 0x62c08e886b09e2 0x21ec3e882f510c6 0x47617b88430022)) (q (w 0xbdc421858f046d 0x686008887708d2 0x16640b780690045 0x14d42808bf30a9a) (w 0x2ecc5f0877f0ea6 0x5f40c287ef021e 0x21b443d88110342 0x11a42c7811d012a))))))) (q (q (q (q (q (q (w 0x210c43b82870022 0x14cc1bd41a185ee 0xb9c43083530cce 0x1e043bb870b129a) (w 0x44234858f17c2 0x2ecc17b8843050e 0x36820d0c8770342 0x19ac5d288110bf2)) (q (w 0xbec43d811d0342 0xed46638a02823b 0x254436810f099e 0x210c08e88710b12) (w 0xbf204ac01105ee 0x1fbc50180950a02 0xa1c3bb880b13be 0x302c43b87d70242))) (q (q (w 0x21ec00882f71086 0xbd4431811d10e2 0x18d443d4011874e 0x47631d8010812b) (w 0x42090c2f510f1 0xb2c33241a18ade 0x149427d42378416 0xb5e5d18662856f)) (q (w 0x15cc2ba80490e7d 0xb961de80948093 0xa4e14987891b19 0x18ca0afc13702bd) (w 0x2cc05b84cb09ba 0x153424c84b1016f 0xc262e98cd485f7 0x3d467983a79662)))) (q (q (q (w 0x329c553874305f6 0x162c2a6884310ee 0x15f443480b10b22 0x333404a40b1978e) (w 0x180411382b8878b 0x13742bd811f0c66 0x126410b8bf707aa 0x47c0178742823f)) (q (w 0x4042a6849905f6 0xbc035411f8932 0x47e24c811f0892 0x157c17d8b310789) (w 0x2a9c3a180f50c0a 0x153408f8597194e 0xbec59884b2842f 0x25721e2c49901ae))) (q (q (w 0x2d2c20743e58c6a 0xec4598806b078a 0x7fa1e2c4991022 0x3d410b83c50b2e) (w 0xf9208fc11f0b2e 0xaac43142178c0a 0x14c3d6809f035e 0x77c0e0801f0416)) (q (w 0x218412d85571b4a 0xe2c01e83b50086 0x204464f84cf193a 0x210c08f88710162) (w 0x21a41d8806b042e 0x20fc431401f874a 0x19744a186730616 0x1d4c29b80c910f6))))) (q (q (q (q (w 0x190c3c7878d0e16 0x129c258899b0302 0x137443787ef0193 0x7c28085190a46) (w 0x2cc40588499042e 0x7c0358448803f 0x341200fc3b10932 0x1f44437865d0316)) (q (w 0x2c460d80970c92 0x25944e08353012a 0xf94598801f03fa 0x126403584490c0a) (w 0x24429e401f8762 0x246087875e80d7 0x199a04ac5d519a9 0x33ca0d7c50f06ae))) (q (q (w 0xa4a105c5230a4a 0x2f1c1de42178ce6 0xab4327801110f2 0x96e327801110f2) (w 0x15342cd826b0aed 0xa4e2ff86010792 0x285a1dec0631705 0x165c07a43c58ce6)) (q (w 0xf962a8866481eb 0x2021f5c0550221 0xd7c45e424b8496 0x21dc4ae80c887e7) (w 0x12bc598864916fa 0x18d443d825b10d2 0x82c43787ef0302 0x1f4405885010a32)))) (q (q (q (w 0x12bc59883ab1836 0x16b400f40c98932 0x15940ef87d71086 0x47c43880b10ad2) (w 0x133c43083b51992 0x126425780c9193a 0x126422480b10452 0x38c4ed401f8452)) (q (w 0x1f444cd89ba8163 0x6a425380bc8193 0x21e4008802510de 0xe4a00fc499003e) (w 0x3345fc8a7d0166 0x143c5208bea8167 0xa6c1948a6c817b 0x2cc4da40cd8522))) (q (q (w 0x1f2059c499005e 0x1ac208fc93507ea 0xd4c63a420b86a6 0x29c0d380808453) (w 0x9bc30040818146 0xac21483b284b7 0xca617b885e8523 0x8fe180823f04c1)) (q (w 0x65414d836110b1 0xc062c8864284c3 0x17321b0ccb10859 0x1f6a207c6a90ece) (w 0x233c47788e3181e 0x181c3f3446591d6 0x18dc232801511be 0x1d743c98cce88cb)))))) (q (q (q (q (q (w 0xdcc47e44bd8e02 0x13b631d88ec86e7 0x293227dc6371241 0xebc11244ff893e) (w 0xb1a112c1d50012 0x2cd219fc1d3067e 0x18dc42745058a2e 0x14d631b889a8a67)) (q (w 0x1526427801d10a1 0x23f22a8cb310aa9 0x105447d45638c7a 0x7447d456791da) (w 0x18fc476456991da 0x15442f0836c8ad7 0x15462cc854d1662 0x10ae21584291735))) (q (q (w 0x102e06b80e70815 0xc7418c80c90fdd 0x2561d280948aef 0x155a240c48107f9) (w 0xb1a2c2c5d10b56 0x18dc20a41d383a6 0x2462918090882b 0x30322c9c1a714e5)) (q (w 0x19b42a745a78cda 0x104624f84108a9f 0xcda0cbc673032d 0x3ac01943378b7a) (w 0x3ae1e784828067 0x1a3a207c5bd081d 0x16040fd4483832a 0xf862a683e083f7)))) (q (q (q (w 0x332228c3b708a1 0x104c62f40cd835a 0x104e2248b78835b 0xce22d8c58f0b95) (w 0x1634491433983fa 0x9140b445b990be 0xd1a122cc33068e 0xc222ddc6e9049a)) (q (w 0x97c12a43098746 0x33a12fc61f0aea 0x11e422a40cf8a36 0x16f600481ee88ab) (w 0x172e46f859110bd 0xfca232c4651249 0x18f448943f38a1e 0x173e1a081688b9b))) (q (q (w 0x17662cd83a90ab1 0x178608481130e61 0x7540e7819904bd 0x33545cb854d0ae6) (w 0x16a45fe41998b2e 0x97e0c38bec839f 0x23922b9c51f0a89 0x24422f1c01d002a)) (q (w 0x14742a145ff8c6e 0x136c60c460788f6 0x19b441585450e5e 0x7447285e31222) (w 0x5742a744db91e6 0x254426d85a702bb 0x23942f189110cda 0x152a26dc8f3003a))))) (q (q (q (q (w 0x244433684db02ba 0x23cc00e88e50bc6 0x178c47289110b4e 0x6e20aec8f3003a) (w 0x26d428e872f12a2 0x30441887970166 0x13220dcc15d0cda 0x147412c8541051e)) (q (w 0xd046be42598e5e 0x9620dcc1b911ca 0x348432f86290bba 0x57433680c10372) (w 0x239418288708373 0x24440ae86370c72 0xd5c282415d8372 0x217c00a884e8373))) (q (q (w 0xa3e177801084b3 0x248c17e8b9b1225 0x312421184850842 0x81c2a2882b0a02) (w 0xca41738893033e 0xdca182c2f51156 0xfd425787e70932 0x1214243842115d2)) (q (w 0x1f9c3b8899286e7 0x12c447e80e315de 0x20ac624849b0a32 0x21ec17a88ab0a8a) (w 0x2024173889305de 0x1f1c57388fc8993 0x6c429f87e714fa 0xdcc26481ab0246)))) (q (q (q (w 0xca417388931012 0xbbc43d82f51156 0x13264aa880886e7 0x152a26dc63f051d) (w 0xeac1fa81e7060a 0x148462484db11de 0x14bc264819f0a36 0x140c4ec8808860b)) (q (w 0x14bc0f38bf31226 0xd4c182832903fa 0x19142dd85568993 0x9142a2862d0cee) (w 0x13240d580e30962 0xdac19481fd05de 0x314a182c8ef060a 0xbbc34444c99592))) (q (q (w 0x152a182c3050a0b 0x14860cf820719fa 0x22aa29fc19f0ae5 0xb9c17a8893060a) (w 0x148429f88fd11be 0x224c577892e860b 0x23f455882e71012 0x49c2a54521860a)) (q (w 0x14841828373136a 0xc16177887b1532 0xdce2c181df0451 0x16ec122862d0aad) (w 0x19140d580e30962 0x136c47782ef03ce 0xc144b186770cf6 0x79e19481fd0a5e)))))))) (q (q (q (q (q (w 0x23ba122c3d707cd 0x1572182c63713e6 0x11c50843299852 0x112c134826f07ae) (w 0xc6a14269860e 0x15341f38b4f080a 0xf5e1eb8b4e84df 0x283226dc0631119)) (q (w 0x141420a4521850a 0x224c0838cca882b 0x17c02a8724820f 0x126c01689f08a0b) (w 0x11d41e68c490e4a 0x275c26d83fd07f2 0x23bc18483a514b6 0x217c2c38913082a))) (q (q (w 0x11d62be85b90b96 0x3124159864d175d 0x210459685a10456 0x12ac18480950a9a) (w 0x2af41e4854d1646 0x244c23a88fd0afa 0x172c2dc885f0b0e 0x44c0848724812b)) (q (w 0x25408586428567 0xbb417789250217 0x29a440482b311fa 0x1543f44107820e) (w 0x97c3e381b1025a 0x23bc4208351097a 0x243420a82bb10be 0x141223ac2eb1156)))) (q (q (q (w 0x3a40cf812d01ba 0x18c40e9811e89b7 0xfd4258802702d2 0xdd412f830b0fce) (w 0x1f1c1428c930e0a 0x2434096835309b6 0x25442f82eb1156 0xbbc49280e905da)) (q (w 0x1bdc5e04027833e 0x9c07886430f1e 0x25448682eb1156 0x9e177892505da) (w 0x97a08fca8914d1 0x210408241d393aa 0xbac33f854a820b 0x126c4b444db85de))) (q (q (w 0x153e07482628a7f 0x23f4074810708e9 0xbb417588ab10fe 0x244a083c0271012) (w 0x186402484650a06 0x150c6378605089e 0x141423d808709b6 0x20ac25e85470f8e)) (q (w 0x1fa408387e70356 0x153c62482bb1082 0x25a431680dd0a7e 0x217c16d887f11fa) (w 0x20241a881e705da 0xbac455890d004e 0x3a425b83b11212 0x42c43f88fc804f))))) (q (q (q (q (w 0x22ac176890d010f 0x376177892505d6 0x37440480e9023d 0x13540a980ee81bb) (w 0x14f404c8a1b086e 0xa1420e853b07da 0x14143e38c63031a 0x374096804d150e)) (q (w 0x1c2c353871f0ea6 0x237c180878f0f1a 0x3a425388cb123a 0x9c17588ab10be) (w 0xbb41778925012a 0x26407481048133 0x42c18288fc81bb 0x249404c80dd1012))) (q (q (w 0x243417582ef1156 0x249204cc0e905da 0xbac17788ab010e 0x21e176890d1012) (w 0x14ec26a84f50861 0x190c3c6875300d6 0x117c0c789ae80d7 0x2ddc1a7806b08ce)) (q (w 0x1e3438587530d62 0x190c18d830f0f1e 0xbbc4928095164a 0x5f401388cb123a) (w 0xbb442f82850fce 0x1f1c0ce88ab0326 0x243404c80870336 0x9c4da88fc804f)))) (q (q (q (w 0x2492013cabd01d2 0x14da013c02705de 0x18ec20a406b917e 0x1661e68058810f) (w 0x25627783f510d5 0x12da04cc1df05ad 0xa7c56040dd875a 0x4400f856e81df)) (q (w 0x2f61ab80bc820b 0x41e1e5806719cd 0x42e3d1870b0415 0x1c2c064857717a9) (w 0xb843d187ef01e2 0x14241a98c1312aa 0x218c00882e710c2 0x21b402686410242))) (q (q (w 0x474012886f020a 0x14f45ed87568193 0x21c43da8240823b 0x94437812110c6) (w 0x25d4064810510da 0x47e1ef8a030c82 0x288410786eb1101 0x8d43c087790da6)) (q (w 0x16642a68ba50bce 0x94437858f023e 0x48443182870192 0x68208fc64112ea) (w 0x153874a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6287759922768338584451925302886404),(3,163),(4,119860593524869),(6,4169428084750654242847),(7,119860593524871),(8,136901278269492),(9,119860593524883),(10,139102516093015),(12,3099179116718851170310),(13,8276094662233603991441753449431069),(14,16979255381),(15,118211795648564),(17,846764701413195909),(18,136904298627124),(19,16912916604),(23,14295908485),(25,7859051652060552429701),(26,1157564208629350464),(27,111225344837124888237309997),(28,15200585531234789654536),(29,1860048775423991895),(30,122060220211335),(34,122060220833951),(36,8781695141208057626801),(37,1396163716931985415),(43,5132046386645026491297529834143889),(44,8560329696077853892743),(46,11806208975238309601309),(52,77682819007700592556933288),(53,12987471685079710531616),(58,4169428083100715655199),(59,139104932995303),(60,75264155626138406749372468),(61,117661972979867),(64,515044718053547153251739172996),(66,1062973771169046661),(67,16912146517),(70,8744644003431160627348),(71,8191286701821508419719),(72,14698602655),(73,1116992221443792959),(74,59244006696117232483409972),(75,1139543211977121961),(76,4058752127206357917737),(78,1017930627264356516),(82,65894242622850079749456006),(85,702640713217089569),(86,819747495520755752),(87,70126220892785580619088009),(88,1013427024684040328),(89,122060220833954),(91,8338914727846705537171),(92,3579091739247529934880),(94,53332488495135),(95,100067639189659),(96,1153060607929049303),(97,118209647952019),(100,136901277679625),(102,58337201673478512206553228),(103,9445746396065931976861),(104,76470978287233507569860753),(109,7859159740101816459411),(110,117111746887813),(114,97019248719316160239206408),(117,8560329705974398599375),(119,1085469776657268881),(122,132506655056079),(125,119861197578446),(128,119861063336142),(129,1040455223410417811),(130,136903627538484),(131,64987179291709346206105745),(133,14130642845363190702097),(136,62870046294216368882516103),(139,959367336615452819),(142,279803768724182830155590606880),(143,1121495270845653044),(144,106114952658996),(149,325348495074058974078252760530733765935241),(157,4442283510990026350577335271522436),(159,1076465876877131958),(160,72846340956972236735357093),(165,113949818828313847023517751),(169,1121506821355765812),(170,9482761497892609032257),(171,1153060609002578093),(174,1139537164662710374),(175,56826413324834500674486412),(182,584376010710766555387598897320),(183,8523395679379462021252),(184,5132006764404184245092179556671620),(196,12986944728737324965905),(203,9335137974920974426269),(204,72846562344937013403631797),(210,1573027),(212,1121465033201975325),(214,2515281262251981731508037960089628),(215,1720435537305149471),(218,421967749017621098016838501415330152333316),(219,127008023060627),(220,4058675545121031979039),(221,139104396042404),(222,1491011),(223,1153045214363574432),(227,9482747966750479745108),(228,6004316231097827095129925926305796),(231,16712081633),(233,36573843258877927512842257),(235,810742502202318980),(238,139104395993233),(240,2150098843603716459575852614696964),(242,10847144907794660253702),(243,138555177050236),(244,138549739823144),(246,1013428127752904905),(247,9798992004),(251,819750800968704134),(252,1121523314298577031),(253,1860048775423909961),(255,1044952224693125288),(257,117111948648617),(259,1153045214363123871),(261,11806353092075787198481),(264,227055459901495),(265,1013423726350557329),(266,12987016787981905879113),(267,1139543209829343394),(269,8301967182756507279510),(270,1806001728584532012),(273,13614192579538177417289),(274,9335070434673412186245),(276,4169432591648816554022),(277,102266259734690),(280,61147003104704681136571173945312116802),(281,959377232421445789),(282,111225344864155832655675433),(283,7748613360533734592657328120717320),(284,12986944728737795022865),(285,69521167673658756234920070),(287,105016045478050),(289,633901771793504325789705044113),(290,594281345077933873674881400966),(293,918838238302544004),(294,1067448230181314708),(298,71939646596776408078729384),(299,210013029539887),(300,6198664521646495924264),(301,131957436039359),(302,9335016377178527531072),(303,11806208975237504278545),(304,477898356109135971996419629198),(305,14295867540),(308,39881687941439359660104674059889148063),(310,122056462278803),(311,5111761501465298817650290303877288),(313,139103322169537),(315,1441187618040913952),(320,40047537162667575893057693577821429896),(321,123625283051928447866822660),(325,9335034403677772824780),(327,16711122996),(328,116561655931021),(329,1080995316638531785),(330,136351656353846),(333,869296994543485073),(334,136351522136116),(340,257513593355211053671976845329),(341,4464580496828169379881),(342,14228553849),(345,1135025313731870844),(346,1013423726283423879),(347,1004420928699408543),(348,837769598330101906),(351,102266796662933),(354,8265109732204750291094),(361,99136086636478846428848196),(362,1139543211977121952),(364,138555109081141),(366,508963389050642505),(368,51681207705622),(370,117659824758836),(372,76473708756679523212722364),(381,1040451924875976851),(382,4169428083101386858537),(383,1139537711398125655),(384,206716306792489),(385,810723254305456144),(387,131957435981998),(388,132506654974153),(392,14905446626656480772125),(399,37222724788103240020365959704943403144),(401,307041168638452088749129302044),(402,307041168527758110209454997532),(403,8194373286364155847656212084916256),(404,557140121105158536195325837472),(408,1139514621251829917),(409,136905372786913),(410,1139528367697477686),(411,4575283464424686731308),(412,61151141169391593414181528538412556305),(414,851279847053607069),(415,1139510223473844372),(418,423374103261970464),(419,623979814880775734392358338700),(421,14905446628856175190060),(429,210013029621791),(432,71334962222445873614717096),(434,860288145685758111),(436,436884901539864605),(438,136904701411492),(441,508963387104223273),(444,26296534932603932258861087),(450,563003284097769503),(452,77380144655278989490118816),(453,124809469681877),(454,96718677764131257546350633),(455,4169428067158266970153),(456,887298196832829572),(457,896305396087570564),(458,950348591616016516),(459,756685010740740136),(462,549703412597462412191520178318),(463,1540287703517159497),(464,1139533859148005463),(467,8892371094902989766861),(473,954875284611965060),(478,950370033166598281),(479,123709488152735),(480,75264524619575474135564420),(482,1139543209829318818),(488,999917328669073543),(491,4706091024657542326584348369027206),(492,1035941177416278150),(493,1035945575462789254),(494,64685206122769361533436037),(496,1121528264114159782),(497,5192923327529852608222573328834710),(498,14094960851357212065870),(499,8855482117502896029894),(501,7674566198024459092103),(504,170981642264670),(505,4058720589364112654367),(506,14295793821),(511,616563963369035775440288284806),(512,1013428127752904839),(513,15053020595190753755202),(515,923326993851793540),(517,959380530956247174),(519,4575296993365510701100),(520,123709756727431),(521,69521167673658756302028948),(522,138546787311701),(523,136353669906519),(526,11806353092076122742801),(527,126034501605920164077404172),(533,136904701485197),(535,3837386676580475396137),(537,7637744768020833730696),(538,2251609936497483573855380341899308),(540,120410952949910),(541,1860048774350102601),(542,11806208965891655467037),(543,14130714927699797540944),(547,3800421132487614603286),(548,118211594543254),(552,3579060206902842753046),(554,72846562295392469364818062),(568,118211795525765),(576,8892375591354986168456),(577,549700692145365843257385468049),(580,72845344589573134576918664),(594,9150242665829321703544),(596,131406069620886),(597,70126220951332925597876375),(605,9335097460669692846248),(608,3023159),(612,70126220951311483443249287),(616,70126220933327874010955926),(620,1891562427138105370),(624,117111143178387),(625,227056735281214),(626,1121528813467713743),(627,436899197338763296),(630,136353669947512),(637,136355548889173),(638,11363433064927097757716),(639,1139534965237276850),(645,12986944724889504325663),(656,257511175503508768520681955336),(660,123160269340830),(662,1153060609539842216),(665,116559507824680),(666,116561118437440),(671,14698586293),(675,11806208975237504294929),(676,1139528367697362984),(680,5050891985501732191076794517225604),(681,54406716727423259914960929),(686,8043748802220925706402),(688,140752589611215),(689,138552827101237),(691,136353804877944),(692,1139547059529613432),(693,136353669906485),(694,9187550532977523703905),(696,4169450606599027941417),(706,1139543212044132516),(713,103364630290565),(722,14430150789),(723,1139547610023633044),(728,65804249997893968256935446047940362281),(734,981897982155833478),(736,1860043277463117897),(737,12986944727638283395101),(738,15089914069593136472110),(739,14295474309),(742,138553900974133),(743,9334867740801054703756),(748,1040455772226748549),(752,1008924524165496928),(753,1139537157682937943),(754,1135039063399170220),(761,3925082257428080641810340881835256196526153760),(762,16710631464),(767,136354877718613),(768,131957436039342),(769,131407076245678),(771,1013428127551193233),(812,14130701413602044862537),(835,1751936540138848260),(838,1787965337157812228),(840,1878015339741216787),(841,1823994134176776196),(843,1724931989905834064),(844,1878051627853185044),(845,23019110462),(846,31133308234815862091358230),(848,3547445),(849,227052842434582),(855,64381867651527906635710611),(863,51509734935509093791522631834990166022),(866,77380144857966263838302384),(868,3350823),(870,3449129),(873,3547433),(874,1878035133500973082),(876,279803768797938281253037219872),(877,14499618272979467206722),(878,1819512527466643500),(879,1842030525603495980),(882,3416373),(888,76473118397806123796562088),(889,127558517170309),(891,3547447),(892,14942340130748496445506),(893,1860034479222349855),(901,3547457),(909,34155954825245762470944776),(910,3481929),(911,3514697),(912,279807698175895012607363776544),(913,864771401797632064),(918,819735405523927094),(922,1139538264241578148),(923,4169428083101185531945),(929,810728206269186100),(932,4169450589554852831249),(937,3514721),(938,77380587593335930254500013),(940,99515802632276),(941,1139543211976859805),(942,3383607),(943,122060489285782),(945,14295474323),(948,37480722203628425615786028),(952,1134992872366907445),(957,3481969),(958,1117012568181407864),(961,132506252288133),(963,3449209),(964,1139516821281816738),(969,1396163717603188767),(970,210560637919254),(971,14430150852),(972,4464580475937247166496),(980,959359089606967336),(985,123709488177287),(998,1035945022283628572),(1012,959366237304963204),(1018,1441187618913443888),(1029,495449289687171103),(1031,3837386676580274069545),(1037,1153054010859307215),(1039,1153060607526084765),(1045,140752589545632),(1053,76473118397796776538341508),(1055,1441187618913255455),(1061,9445872508950462185641),(1075,7047444454062500708488),(1082,11806425149670295044137),(1087,14430150837),(1088,99136086640987943144554504),(1099,210013231210558),(1106,1139543211977023664),(1113,139104060145843),(1115,11806425149670160670752),(1118,4058720597062372016160),(1120,170434436251703),(1122,1139531116677685405),(1124,1116972980930379896),(1126,968373436358566035),(1163,7305658338148367868039),(1165,11363487112520941248532),(1167,1720437186371239983),(1174,1013428127551512736),(1177,436900847075967008),(1178,108313439240333),(1179,3383639),(1180,1153060609002537147),(1182,170427993677865),(1184,140754468946161),(1185,140754468872411),(1186,756683909819277361),(1187,16846069908),(1188,1153060608667197588),(1190,3383679),(1191,954846142989500446),(1192,1153060607123661005),(1194,5838921759),(1197,8053588008),(1199,1067469668241768532),(1200,1157564209166024768),(1201,1157562001754161216),(1203,869299742987010207),(1204,14295908533),(1206,1585320401255530525),(1208,495449291633688608),(1209,139104932995273),(1210,8053489704),(1213,1062973770363863209),(1215,2892097),(1216,1445708813008764960),(1217,8080520668986331078804),(1218,14130642861308592652320),(1220,123709488275615),(1223,210013029670967),(1224,1035941177416278159),(1227,7010478906672380297358),(1228,85769960357916),(1229,81919253839900),(1230,8191070527389791600782),(1232,1153054010859135136),(1236,140754468872380),(1237,1153060608666992819),(1239,262470492037476332793191841836),(1240,7933005284632488460420),(1242,14430150804),(1247,29319919473864323361013792),(1251,1153060609002676412),(1252,1724914395571945504),(1256,88521222914112),(1257,88517128732700),(1259,14295834771),(1263,3383655),(1264,9335137999664684212432),(1265,1139532766213980314),(1266,227055460081686),(1267,436896997979717654),(1268,83021986971678),(1269,292766964819214368),(1270,1459217412196442116),(1271,13614165527149926465544),(1272,117112082866324),(1275,116561117970485),(1277,210012559908895),(1278,127558517137613),(1279,136903425425460),(1281,16710549556),(1282,136903425425462),(1283,14295908557),(1284,170428664832038),(1285,72845455265533977341075592),(1288,554661822473859659052858130574),(1289,1044959372659728548),(1290,210014305050718),(1292,3137879),(1294,1441205211434975263),(1296,3449161),(1297,261360786008815655985687623694267218993184),(1298,257520848090832965900962103304),(1299,176475978784806),(1300,4169428079253096161311),(1302,51681207705638),(1303,9298240004618700030148),(1306,31435539689723368883929156),(1307,188022998622278),(1308,140752589545665),(1309,1139538264241840329),(1310,864777995712725047),(1311,210014103412795),(1313,549703412597448901392638066830),(1314,7859159740101682143365),(1315,8781690634858375987335),(1316,16710803510),(1317,51681409032230),(1319,99136086640987943144570948),(1320,53330005245983),(1321,188570405363750),(1322,1589806406750928928),(1323,67103020796430335752716433),(1324,138553498271829),(1327,512564606734553706001419346056),(1329,9187528003976283455560),(1336,851216067392225312),(1340,950363987262095510),(1341,4169428083102863401022),(1342,122060220833942),(1343,1044959372659425413),(1344,138550679355445),(1345,68010121088617062100770900),(1346,138551350526005),(1349,14295908553),(1350,963862685744357416),(1351,122113314206249757130063904),(1352,5132011709816189466968577182711956),(1354,136904701427878),(1356,138552693194805),(1357,4868332964281059952614886513688712),(1359,6936754982421794029713),(1360,123709756727494),(1364,14905446628856040898589),(1366,9445818456958974943392),(1371,47833118335007),(1372,626450254497965287935378170004),(1373,24764071998),(1375,16913170553),(1377,227055661408278),(1379,1080990368634101844),(1380,1044962122310688903),(1384,9445872500153832145056),(1385,1067447680156934276),(1387,8523413689382341042342),(1389,210013029621815),(1390,176478999003198),(1391,279805582186631672750512873504),(1392,8560329696077853819015),(1394,1080943079768596521),(1398,1080973869852729385),(1400,138004548583588),(1403,25637412926),(1404,13208337187766832390185),(1405,1720435537305067551),(1406,9150589481488032718968),(1407,981897982156210240),(1409,139104932995297),(1410,1080990367828746281),(1413,968387732626989206),(1414,9150553421901131186296),(1419,65894242622850078675615876),(1420,25636462686),(1422,130857387614409),(1424,108312969494662),(1427,72845418376549429549342860),(1432,119861063303365),(1433,1724914395572043808),(1434,4058707070319363227680),(1435,139104060145851),(1436,74961333834901890245099640),(1437,3579060199205053530143),(1438,77380144655278989489987729),(1440,9150670547930928717944),(1443,14942340134597927993410),(1444,12987070831177568362525),(1445,1040449725516660871),(1447,70126220951332925597876358),(1448,1044949476249747589),(1451,8523395679379461947524),(1452,7564011834922329342097),(1453,72845455265533977341075596),(1454,9445872508948314439842),(1455,131957436063918),(1456,12101960372664677203976),(1457,12102005474083973177412),(1458,59847953106111429574983815),(1460,9150566960191495512184),(1465,1139548160853377249),(1466,139105000104161),(1467,1000352269719158940293994381341),(1469,122060220809399),(1471,140754468438189),(1472,1860043277261791305),(1474,69521167673658758919274630),(1475,1720437186975481918),(1480,1085495068713197741),(1481,106690655276233193636855816),(1485,136905037242564),(1486,118211795796118),(1487,14295834772),(1490,136905171460193),(1492,137454457340082),(1493,436896996973273110),(1494,17181909193),(1496,12986944719391476154397),(1498,1139547610023706783),(1499,67),(1500,227054990139423),(1502,1153054010859307209),(1503,117111478526085),(1504,170428664832022),(1506,89464975227449398050234376),(1507,14430150857),(1508,720662262109577349),(1513,8560239617486827618436),(1514,11806353092076257116189),(1515,210014103412791),(1516,1745029),(1518,905310946343420049),(1520,111225344864159681416273961),(1521,140754200355017),(1524,2398355985748178763798),(1527,21542715454),(1529,17181909223),(1530,13577871053491303743536),(1531,122060220809351),(1532,122060220833927),(1535,1139543212446990500),(1541,16980582641),(1544,194070312574998),(1545,1720428389808480311),(1546,9187518998432269648040),(1547,14295834805),(1548,14295908509),(1549,14430150813),(1551,140754468626620),(1553,1153060607123431581),(1555,139103322226881),(1557,111225344864159680946511889),(1559,139104395993276),(1561,98967322140813),(1562,981901280825409620),(1563,1585320401457225760),(1564,131957436039345),(1566,117112150016197),(1568,139104932995304),(1569,1139543210366369956),(1570,9335115446478148223133),(1572,1135026966690889852),(1573,1013429776953188487),(1575,53330676514847),(1577,716158662347915399),(1578,188022998622230),(1581,138003005079700),(1582,227056735281246),(1584,1585320401322639391),(1586,4848070369274782622717381442863238),(1588,8892375589155626950792),(1589,16711589942),(1592,210014103674967),(1593,12987016787982039621649),(1595,136355548889141),(1596,140753663434897),(1597,1139538264241643693),(1598,139104932864201),(1599,210021687107687),(1603,1044945627622998087),(1604,111225344864159682557190192),(1605,1720435537305329726),(1606,1008926177124515936),(1614,122060220833975),(1618,864795044384989340),(1620,1067476821644779680),(1621,16710983744),(1623,262474118076930293647676858374),(1626,88512699531280),(1629,1071984270166999175),(1631,544992733677674534),(1634,1396172513494884393),(1635,108202919607636518030991401),(1642,132506990731460),(1643,1044949476249747601),(1644,1396163717401862163),(1645,8707908162161353261224),(1646,111225344855152482161532969),(1647,1540282755446136851),(1649,423374103261872160),(1650,549705528586604144961552375943),(1656,1697913688730034217),(1659,864778549764063296),(1660,981897982156128310),(1664,6198808639032118452264),(1668,53199193144132843315757192),(1672,68010121075103512023670824),(1679,188573828309086),(1682,1116980128896811128),(1685,9150598490336890331256),(1686,9150598493085333971064),(1687,9335137992516180377759),(1692,1044962122310926447),(1695,74962182511230070920511590),(1699,132504910110884),(1702,508963389251969097),(1703,74962293160180313788874872),(1705,4169459613798887047206),(1706,1116979577060253751),(1707,1153054010859167904),(1708,8080394567646874599564),(1710,4169401061503622692881),(1711,837766848812695697),(1712,9150661540731674001528),(1714,1085494517682479270),(1715,136904633532470),(1716,14093821435703147896863),(1718,963883583378350223),(1719,591805161882311353947127013526),(1722,1139523419156750481),(1723,16710631476),(1727,851279296895164548),(1729,9150287688079015387221),(1730,136352327442496),(1731,9150296695277598728215),(1732,1044959371854258309),(1741,8855482117502895767718),(1744,9445872508947844579485),(1748,139104060399804),(1749,31133418915280305019871273),(1752,512560070679870683213390626860),(1755,9187298265969394982966),(1756,140752589553821),(1757,111229919670200760267186217),(1758,5132024102214232180264296217116804),(1759,5132024102214232180264296217116807),(1760,5132024102214232180264296217116819),(1763,139104932913377),(1765,139104060465340),(1767,1044949476249747591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2601304 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x193c090868317e5 0x190430280250022 0x2be42a98c86831f 0x277c2d780950a7a) (w 0x83436887530d96 0x3241438a0303be 0x21a40c788710b06 0x44012886f023e)) (q (w 0x19044ba812110c6 0x11bc18183fc812b 0x16bc0a9809508ae 0x94437811f10d2) (w 0x1eb41818c68812b 0x1e8c385820b02a6 0x218c012886f1826 0x280c082886d0242))) (q (q (w 0x19044ba88690b5e 0x42e0858c128193 0x1f4404a80c910ed 0x32d403c812c8193) (w 0x42c435899b10e2 0x21bc31d8dab12aa 0x4844318011004a 0x19044ba810510da)) (q (w 0x2e9203cc0c91406 0x1d0c24e84b30256 0x1eb42cf805f00aa 0x42c43588710fde) (w 0x21bc31d8dab12aa 0x4844318011004a 0x25d417b810510da 0x49450182e70c82)))) (q (q (q (w 0x21dc06480790252 0x2f5203cc7d1012a 0x6a403c409586a6 0x46008802510de) (w 0x9603d80bf0c65 0x1e600882e510f1 0x14ea008c0110539 0x7c03c407b88b2)) (q (w 0x2b4a008c01110d6 0x11344c8401f849e 0x2fe31b88e080f3 0x10942498443011d) (w 0x20c02a80a7013e 0x14ec1178434811f 0x95c44b835b186e 0x25343a9883f035e))) (q (q (w 0x1e3c3c2878d0e16 0x3261ab818519c6 0x262082c63d0021 0x165c5c8411f86a6) (w 0xd6436a41218a9a 0x4ae3388540824b 0x7ba0a9c2db0021 0x126425885a501ae)) (q (w 0x6860898b4a831f 0x23ba043c01d010d 0x23aa0d4c8fd082a 0xb41e042418c7e) (w 0x16d41d289f11426 0x95e31f88e2849f 0x296214ec63d03cd 0x23aa16bc8e3003a))))) (q (q (q (q (w 0x31da16dc015003a 0xbac00842e585ea 0x42172c2e50607 0x18dc3ed43058c72) (w 0xd6e28c8bbc869f 0x24221d6c63711c5 0x178c47943c18c6a 0xe861d088f087db)) (q (w 0x1792212ca810021 0x15341b685570756 0x9ba218c1d70b32 0xc1c5af81f71b9e) (w 0x16642a6825507c2 0x1092137cbf30cee 0x12ac5a543e198d6 0x13842a8442587aa))) (q (q (w 0x1cb417d8cf91662 0xbdc24c842501d6 0x29fa21ac54d0b32 0x16642a6843508e2) (w 0x2d3c07184c8886b 0x5f40c582690fa6 0x220c2c784690e42 0x15b450182bb0de2)) (q (w 0xa1c40587f10a9a 0x223c6db82f7108a 0x1424337887d0cd6 0x29244428435110e) (w 0xf845f9866d1112 0xae427f43e18b32 0x180410f8cda886b 0x1260248622886f)))) (q (q (q (w 0x1bca22fc04702f5 0x336a232c5990a9a 0xb9c1f044678bca 0x1014001824487c3) (w 0xdb4517824903ae 0x9162cc854d1736 0x22237c66d0181 0x79c48443af875e)) (q (w 0x336c213846688e3 0x12f631e847088eb 0x132652280db03dd 0x31c226ac571135d) (w 0x743ee44db887e 0x260450e44e18fb6 0x9a41f345038a1e 0xfec30a8b5e84d3))) (q (q (w 0x2a541ff826b007e 0x9ae2a683e10592 0xccc10f84750489 0x15341f082c904de) (w 0x1421a42458b32 0x2d3c2028dbe800b 0xcce2a683070c02 0x18fc1f3c2ef0021)) (q (w 0x18b45648394886b 0x2f2402a839488eb 0x14645984505825a 0x1bec3a5850a8a6f) (w 0x153e4a68bd68a7b 0x282407881d909a1 0x44c0f744d19782 0x954183826a8aa7)))))) (q (q (q (q (q (w 0x16642a683e10592 0x25845f9430797e6 0x87c30082548adb 0x119467b84310436) (w 0xf84164854d0b32 0x35dc33b82bb033e 0xffc20283dc8437 0x11fc1d1836d03ae)) (q (w 0x9bc10f81f908ce 0xb242d182ef0a9a 0xbbc12241f987c2 0x2fcc33b821b03f2) (w 0x32a41d78b9a83f3 0xf541e7872315fe 0x2441df81030a3e 0x1fcc0cf856d03f2))) (q (q (w 0xf841a9835f113e 0x40e17a82f70692 0x4b2082c2ef0209 0x36c60c801708ea) (w 0x78407887ff01c6 0x2f0450487930fbe 0x4418b830d062a 0x7466c88e305de)) (q (w 0xf8448082c9037a 0x306c12b41f98616 0xbbc00883170fbe 0x5f437b81f911e2) (w 0x1e8c385828706f6 0x274a10dc8530b32 0xc5c1f081f90f26 0x12aa0fcc2ef0022)))) (q (q (q (w 0x1fc1ca8505008e 0x5f40b4824d0056 0x7e43ae870106f6 0x18a4316865d084e) (w 0x38c3b18c19096e 0xbbc00883170fbe 0xb2400e88e30b32 0x11e18583e110a6)) (q (w 0x1ffc2a385930f79 0x214c44f810f0bc2 0x8c57b8b5683f3 0x4418b87df03f2) (w 0x23c410d830b05de 0x1c041bd817d008e 0x1dc48282870eba 0x2d5a011c853113e))) (q (q (w 0x14042ee875f0012 0x179c10f866719b6 0x2a542ba8d9b079e 0xbbc50481d90a9a) (w 0x23c401188c10b32 0xa1c1f0821b008e 0x214c44f8077120a 0x32342ee8b9a8047)) (q (w 0xf3c3af8b57075e 0xf8444f84d11182 0x34e433340478b32 0xbbc17f41f983b2) (w 0x14040fc8a088437 0x166410d88f1008e 0x1c044a6875d0a9a 0x1dc482828706ea))))) (q (q (q (q (w 0xf84429889f0046 0x69417b810508e2 0x12f2011c10305ea 0x2d5a011c0231b8e) (w 0x8c1f340478aa6 0x35c0d083908047 0x12644da8797005e 0x36f400280088207)) (q (w 0x89c2fe8cdb0bba 0x305460d8333043e 0x16642a683e10592 0x2b246298a3c800b) (w 0x226c25d80e318ca 0xb24002889d003a 0x2e942a682f707c2 0x166417788ab0046))) (q (q (w 0x5f40cd8a22800b 0x7e46b7826883f3 0x20ec3f9839919ee 0x11a42c7800312aa) (w 0x226c378889918ca 0xb2444e801d0a12 0xbdc423852f07c2 0x2e942cc854d114e)) (q (w 0x177466d41f98046 0x12a43008aff043e 0xfca10dc091021e 0x11a410d87f30302) (w 0x1f540fc8c151132 0x2e9417785e7000a 0xb24455854d0b32 0x229c01182f707c2)))) (q (q (q (w 0x7e631e8d76800b 0x4245ab4005800a 0x7e44554047808e 0x2c2a002c00500ee) (w 0xbd400241f9821e 0x2cc405b8390800b 0x26d4379842501d6 0xf8416484990f2e)) (q (w 0x2de2cc854d05ee 0xfaa075c49b0961 0x184c341421b8336 0xdac29785570c8e) (w 0x2e942cc854d000a 0x2b2457042458046 0x95e234853c84ab 0xd4c2c78abb1911))) (q (q (w 0xf840028023050e 0x5bc46842698bce 0xc0be8b350a12 0x16642558b4f1ade) (w 0x202c13487f90a9a 0xdac0d282c9050e 0x141f0835305ee 0x112c22785e70046)) (q (w 0x2cd40fc8a8c84d3 0x35bc0be819b128a 0x8c002835306d6 0xb242a684ab0bce) (w 0xbdc2cc844b07c2 0x1fb40c283f284df 0x9a4426846904de 0x8c00283e105ee))))))) (q (q (q (q (q (q (w 0x91c39a42698bce 0x9d457280a30102 0x14240fc88f88103 0x20146b7817d166a) (w 0xfc00180811016 0x166454a84ab169e 0x9a4491885b0a9a 0x17dc229844b088a)) (q (w 0xbdc1b582c90bce 0x141f08353020a 0x8c5d284050046 0x2060c28502807f) (w 0x141b581a5016d 0x177403b84368147 0xbbc0518c3511de 0x153401f810505ee))) (q (q (w 0x28e0118ba50b32 0x1c2c10d820b0f71 0x25543d184210ff6 0x15242ee8c8b1736) (w 0xd4c08281a911c2 0x8c5d285e7000a 0xbdc2a6859907ae 0x10ac1f082c9007e)) (q (w 0x2dc1778550816f 0x28c1eb8003001e 0xfc17b83e10592 0xfe21a85990a9a) (w 0x28e62486f10515 0x28c51d83090d05 0x30545f9826b0896 0xf84164854d174a)))) (q (q (q (w 0xdac011852f05ee 0xbbc2d18105000a 0x93c517403f807e 0x10241d2849b0de2) (w 0x2b940558b348147 0x1404294899717ba 0x278c15c80bb057e 0x141a9852f1752)) (q (w 0x9412d85490bce 0x10341f082c90c92 0x1dc1838271044e 0x166417780a30352) (w 0xbdc082803f0a9a 0x1fea055c023174a 0x27c1b4819b0c7e 0x30cc0b3849709c2))) (q (q (w 0x17641d4802d07ba 0x2ac25183bd072a 0xc1c61c802504e2 0x6a403b864900d2) (w 0xbbc1e680110146 0x14bc1648be304d6 0x41417b836b034a 0x1024206800507c2)) (q (w 0x2e942cc854d007e 0xae45d440258046 0x36f4300849b044e 0xf8416480770c92) (w 0x16642a68409081a 0x82c10d87c6805b 0x1e8c4aa870b1012 0x91464586151866))))) (q (q (q (q (w 0xb447e885f0d06 0xdac2978bf305de 0x179c0028353020a 0xc0058023174a) (w 0x15342cc802507ae 0xb2417b803f081a 0x370415c400b87c2 0x13fc30082270206)) (q (w 0x141b581a500ee 0x153401f8409081a 0xb2460a8023174a 0x166417782f707c2) (w 0xbec1d940258016 0x155c5cd80311642 0x109401286830c26 0x2c60a849f17e6))) (q (q (w 0x10242a68599174a 0xbdc1f082c9007e 0x141b580230a5e 0x11cc62580a4800b) (w 0x2458b400b88fe 0x96680885e8047 0xb631884ad0119 0x16f2012c025108d)) (q (w 0x2d72009c013001e 0x3c011403f8bf2 0x1a62a787008047 0x2bea03bc47f0025) (w 0x211405687ed0f2a 0x214c2f48115021e 0x19ac336884710b6 0x1442a885f0cde)))) (q (q (q (w 0x2b6c2f9408d81e2 0x143c6278897035e 0xd4400288551092 0x48c26385448147) (w 0x28a046c64f011a 0x1e8c0468853030a 0xb3c37a86f70ea6 0xa3c42287ed06a2)) (q (w 0x19044ad82e7021e 0x256a046c64f01e2 0xe5a051c64106d6 0x1a5c50a40a5805e) (w 0x18d431b82588157 0xf0c0fc40b790a2 0x40e43f83048177 0x41636d876d07c9))) (q (q (w 0x3442064c50f0191 0xeac2a180eb81d6 0x1eac3e783f501c6 0x214c0be818302fe) (w 0xe940ff4115909e 0xc6407680108247 0x96423864f004a 0x19fc2f4800510a9)) (q (w 0x147427240ed90b6 0x4ae242812a82cf 0x1ea0d2c1e907cd 0x38400841af8a0e) (w 0x7a6158801081c3 0x25d20ffc64112e9 0x8fc0ba421b8c7a 0x39c06e415b82b6)))))) (q (q (q (q (q (w 0x247400a88e681bb 0x5417582ac847f 0x55e3398156848b 0x271c0398b5b0661) (w 0x19c469780cf186a 0x33e0d188250922 0x441a0899b02c5 0x9664cd85ce849f)) (q (w 0x4a12dc4871505 0x146c0d182131aea 0xbfc15d825884d3 0x9a446782dd11ca) (w 0x147c00988e100e6 0x23ac29785010a36 0x68c0a28213019e 0x96c09c824e819f))) (q (q (w 0x33c0d181450a86 0x151433688ed0c72 0x42067c1a3019e 0xb1c00840e981d2) (w 0x36606c80108273 0x4206ac0d50021 0xbb400841a38586 0x93e15780108427)) (q (w 0x4212cc32d0021 0x754008425b865e 0x9a615d82f883ab 0x420ebc2bb03ad) (w 0xd04008426b8582 0x9c619e801084df 0x42147c8cd0021 0x305c00842ad8fd2)))) (q (q (q (w 0xac64b48010855f 0x42061c0c30021 0x1d6400842b990fe 0xb0615d8bd2857f) (w 0x42161c75b0021 0x308c00842c7903e 0xbb615d8ca485d7 0x42177cc7b0021)) (q (w 0x5c400842f99b12 0xbfe15d82fe82e3 0x420b6c2bb02d9 0x24c0084085810a) (w 0x2be05780108127 0x35fa182c2bb068d 0x89400843078576 0xcb615d8360844b))) (q (q (w 0x42197c33f0021 0x66400843338a7e 0xcf62e780108333 0x42013c0270021) (w 0xb400841218242 0x4601f8010805b 0x239201fc2bb0245 0x2e1a091c8ed000a)) (q (w 0x152c2808457087e 0x23ea15dc5e90a8a 0x20ac009433f85ce 0x1ff21a0c67515a2) (w 0x23ca1a3c7fb003a 0x1da1b0c123003a 0x96409c407788e6 0x54c4484259849e))))) (q (q (q (q (w 0xe460ef89ea86db 0x18b407383070ab5 0x229a183c4af096e 0x2c0c47642e585ca) (w 0x77c2c38cbe872f 0xd4c122889a875f 0x48c31c8302848b 0xf0e00e84148767)) (q (w 0x101a1e6c2931639 0x2fa2069c0df01a6 0x19ac2b140df862e 0x77c52843d58c8e) (w 0xf7617a889c87af 0x8a21f0c2f511f5 0x77c58188f90b06 0x158c00288f310a2))) (q (q (w 0x2274173888707ce 0x23ec17b88fb07c2 0xfae17b88fa87c3 0x2f821f9ca270415) (w 0x16a41ea43ff8bd2 0x221c0ef822911f2 0x23ec00288f3067e 0x23e2114c3eb10a2)) (q (w 0x8a42be858307aa 0x214447d800511e6 0x62c3ee422987d6 0x23ec11483e6867f) (w 0x18d4114c8fb07ba 0xf760f486ae87ab 0xfdc1e3840b173d 0xe944eb8007077a)))) (q (q (q (w 0x177431c82d8878f 0xf1c01182af065a 0xe9410183fd0b5e 0x1c1de849b0c5a) (w 0x16bc16c420393ae 0x108c2f2403f807e 0xbdc4bd81cd1682 0x126c31683a5013a)) (q (w 0x2201fc03f0406 0x18e401f40098882 0x108c2208022807f 0xe942d9897b07f2) (w 0x1c1de849b0c5a 0x2204ec20313ae 0x18b41fc82c11476 0x736183865c8013))) (q (q (w 0x126c31480230846 0x73631481cc8583 0xa24308803b0eed 0x241c49089110f8a) (w 0x172431c822910ba 0x166c1608477039a 0x242be85af0b56 0xef424c83a5007e)) (q (w 0x1c101800b08ae 0xabc04e89d70936 0x126c01140099516 0xe841e0400b893a) (w 0x7640ef8d3e8047 0xfe3b486108077 0x25c204ec6df0035 0x2da0e6c5e90316)))))))) (q (q (q (q (q (q (q (w 0x11ac11c40b78206 0x46c08c80a48207 0x402052c499099a 0x46624c85230a4a) (w 0x29408c808d0995 0x23605b885d0932 0x12c2052c9851ad1 0x22f208cc4990f52)) (q (w 0xd5c426818508d2 0x215442d85e9178e 0x4645fb8501000a 0x217405188470932) (w 0x23604687ed016e 0x214c23784010201 0x2dc42e8499011a 0x2dc42e8c0b0232))) (q (q (w 0x23605b885d034a 0x79a08cc0b70435 0x2dc42e8119176a 0xd4407e80de8233) (w 0x37c173884481bf 0x5f40ff81ab0f9e 0x23442880a3108e 0x4643f680b710ba)) (q (w 0x9424380ea8237 0xd5c0dc8377128a 0x21444fd87a30e16 0x28c423885f011a) (w 0x216c08a80b710ba 0x1514336867701da 0x211c253811b0a86 0x2dc42e852f0146)))) (q (q (q (w 0x2cca012c1190fda 0xc9a075c9fb06ae 0xc6c1878aa904fa 0x14ec22e86f9151e) (w 0x31740c587010e96 0x216c0e684f509d6 0x215442488571816 0x28c42381a5000a)) (q (w 0x23454680b710ba 0x14b2076c02510a6 0x8cc3f641158cd6 0x20346a68a29109a) (w 0x2114423800510aa 0x3b43e7811510b6 0x21440128853034a 0x2dc42e80a3011a))) (q (q (w 0x9605b885d05ce 0x3b605b82e710b9 0x28c42380ad14f5 0x2442680250a02) (w 0x1442a808d10a2 0x9607680b710ba 0x2174012811510b5 0x2dc42e81a5016e)) (q (w 0x2172046c533004b 0x94427808d086a 0x2361aa891e804b 0xf62051c2910151) (w 0xf0a056caa10822 0x103405640b78c7a 0x7405f40ad800a 0x17d447640ed894e))))) (q (q (q (q (w 0xecc15d87370afe 0x4560d9867506d6 0x3b600e80ed07c1 0xd1c2e4835f0229) (w 0x1dc32482070cae 0x26842a5850105ca 0x6cc33a836b184e 0x1de139800901da)) (q (w 0x28e2076c4a103d9 0xbc401241158cea 0x9cc17a85688233 0x18fc091411b8c72) (w 0x6e600e8396834b 0x18a43248b3102d9 0x17446178b750c4e 0x5b608a83e10372))) (q (q (w 0x19d4179884b0ad1 0x1df20b6c11502da 0x9cc0b641b98a32 0x19241a0416d8c72) (w 0x7360d986750cb6 0xa6c25880d70275 0x125412580130016 0x46c2a58bd912a2)) (q (w 0x734195833b0f12 0x4540b680070366 0x2e18180770cea 0xfb203bc19f05a9) (w 0x19c424886210022 0xdbc16d895f075e 0x20943278275050e 0x2c00e825d002a)))) (q (q (q (w 0x5412282ce8023 0x74180878f0dee 0xb0c19c88ea822b 0x46e00e818709c2) (w 0x13641f78463135d 0xc3c34980210876 0x2aa40a781470636 0xb2c0dd837511d6)) (q (w 0x8340e083ed03b6 0xb240de820f178a 0x1644327823f002a 0x1b4c38587870f0a) (w 0xc043c6871f0f1e 0x3dc005801d04ba 0x42010c11501fe 0x33c27080210c72))) (q (q (w 0x45407e8347003a 0x18e408d4011802a 0x5432080110f72 0x1c7c3c786d30b22) (w 0xc043c5877b0f1a 0x46005801d04ba 0x165c1f683b9198d 0x124431086250bce)) (q (w 0xb6c4af87b90ce2 0x193c13a8287050a 0x1e144ef8591002a 0x2c00e825d0602) (w 0x7400a82448043 0xc6c0ed81c8819f 0x1aec37d81911552 0x1a4c34682ff0d86)))))) (q (q (q (q (q (w 0xfb40298051009e 0xdec1ba83af0022 0x1b4c01080cf19b2 0x1e3c3c2870b0dee) (w 0xb240de85910602 0x974327823f0a5e 0x84a008c00b003a 0x4600880250c72)) (q (w 0x36a2010c1fb1221 0x121c695824b003e 0x37a00fc0a7013e 0x844380404f82fe) (w 0x23e0cd808e819f 0x50a06fc54d0af5 0x8840b2809f0106 0x2d420481d7047a))) (q (q (w 0x2d6039816902ca 0x48a08ac0530a41 0x360c091411b8c76 0x221209dc55f000a) (w 0xb7448841438c6e 0x743dd414791f6 0xb7c443416d8f72 0x17a403441918016)) (q (w 0x726320822880d3 0x1ff20e6c3570f31 0x23442c881cd00ee 0x5f44d480090616) (w 0x2fc47d41cd8ce2 0x7fe16a81c903db 0x227404b81cd0049 0x2fc0e488fb0322)))) (q (q (q (w 0x25e0e488fb03fe 0x2e720c8c19b14ad 0x18dc48340418082 0x42408988c8839b) (w 0x7fe10980248213 0x220a02dc05b0049 0xd44a142038012 0xd3413f86de841b)) (q (w 0x9dc2e2837706fa 0x16042c589108423 0x86e31b87fa8427 0x8863e286370f71) (w 0x58a11cc635004d 0x278206cc13501b2 0x271a11ec48b0b56 0x5419a42458ce2))) (q (q (w 0x1c44b3424b910e 0x20c130817b013e 0xcec2c9872d00aa 0x9f613681a7102a) (w 0x26740bd815910cd 0x3394021850500aa 0x133c2658bc90726 0x9f4136810f034e)) (q (w 0x219a021c10f102a 0x58419880d300aa 0x1cc0d3817302ca 0x596578865c82b3) (w 0x2054070815b016a 0x108c041809f0006 0x1cc0d381110842 0x4dc6af8c5300aa))))) (q (q (q (q (w 0x154041809f02ea 0x564039810f034e 0x2054462852519f2 0x43c0d38bc8813f) (w 0x2d409a872c816b 0x205404f80d302c2 0x149467c8073034e 0xcd4021c043118a)) (q (w 0x1ce02a8c5301c6 0x1d8c25b83b10e59 0x10c039833501c6 0x1ce1e1823e8087) (w 0xd8204fc52507a1 0x146b340b587da 0x44620283a681a7 0x24a023c007008d))) (q (q (w 0x6542644093800a 0x56e2c3811e82b3 0x6d20b0c1a70a09 0xbdc0124173838a) (w 0x6d62db802482eb 0x9211fc2970049 0x72c012427d8532 0xa4615080248397)) (q (w 0x9214bc5ad0049 0xa8c01242998b3a 0xa3614680248537 0x92032c0650049) (w 0xb8c012406180c2 0x7ae0f580248543 0x920e8c1d10049 0x7f40fb40258432)))) (q (q (q (w 0x75e0fe81d683ef 0x9a210cc1fd054d 0x181419c41fd83fa 0x156412481d684d3) (w 0x2444d42498aaa 0x441d042a39132 0x1448540118972 0xbd445042a79232)) (q (w 0x11a46dd42af800a 0xdac483892105d2 0xb0601a89a88577 0x75a0dcc51d0371) (w 0x156c21682470052 0x233a123c4850ba6 0x2d440f742c3802a 0x1534149844504aa))) (q (q (w 0x9561e48b1d0b36 0x29fa149cb851739 0x74614c854d03a2 0x5ea14cc1b704a9) (w 0x1b12165c4cf00f2 0x85c5fc852b089e 0x5040eb42cf8ba2 0xe8c2d584808283)) (q (w 0xb8e4e4866285bb 0xa4a124c62d0491 0x10411d42938932 0xb5a020c0050932) (w 0xb9c444423b8012 0xee42c4842e85af 0x234c16b800511fe 0xbd444f81750476))))))) (q (q (q (q (q (q (w 0x165c23e80488477 0x12e401140498a9a 0xb32011c23b120e 0x12ba11dc27f0696) (w 0x9262d783a50492 0x188213fc51d1035 0x86630187550432 0x226c00582df1109)) (q (w 0xc601881d685e3 0xbce2e881530331 0xa5c2ea827d0c49 0x1e0c3d981ee84fb) (w 0x1f4123827c85ef 0x12bc21680e90c5a 0x31e459882630ba6 0x355c0d5848501ba))) (q (q (w 0x12142ed862080fb 0x6fc6ab8012848f 0x1840f741bf955a 0x8c478405b80b6) (w 0xde117803680c3 0x1f4c3d780430fe1 0x9f60458012845f 0x10cc12884230925)) (q (w 0x4a054c0710152 0x69c5ac4251890a 0x15342cd8a3a860f 0x8240e08258864f) (w 0x9660ec82670456 0xf62195c38d02a5 0x11a196c07908be 0x7ba19cc499005e)))) (q (q (q (w 0x18e411c40e781ce 0xc5c60d87de8473 0x122413e80a68683 0x11f4009427d832a) (w 0x9f614d848904fa 0xc2c1b88bf50cbd 0x224c02187ae868f 0xd2e23483fe8087)) (q (w 0x8d21a6c00707c5 0x9f213cc5ef04f2 0x17c445e4195832a 0x4a13ec50d08b2) (w 0x187431385fb13fa 0x372c51d43518c4a 0x4443be43558bba 0x18fc60d88ec8223))) (q (q (w 0x2cc21b7c17506c3 0x12bc58684390892 0xda44038499005e 0x1a404a43718fca) (w 0xdc447640699122 0x84c00488dc86e3 0x35c0d081ee871b 0x13c41b843938932)) (q (w 0xdbe0ba836f0fca 0x33e18b80cf0129 0x4421b8c63d1531 0x11a404040f581ea) (w 0x17ac3b44111850e 0x1dec27e861117c2 0x22dc38187070dca 0x62c18b828708d2))))) (q (q (q (q (w 0xe4444843978b12 0xda440382b716f6 0x1f9418b818b0932 0x12bc1c989111836) (w 0x23b424c84b1005e 0x129c2b543a186de 0x1dec15d43a18742 0x1b6429d830b0ea2)) (q (w 0x2484234858f0a5e 0x1dec48d803e8577 0xa1c38187070dca 0x1dec2f58be0807f) (w 0xfe2c18707007e 0x1f341b482b71001 0x140598797136a 0xe840d283a3800e))) (q (q (w 0x2ffc0188554834b 0x16a42e889410c4e 0x87e6d0821f0063 0xe9647583731409) (w 0xe841b780c5136a 0xadc40243a7834a 0xe9660d83a4875f 0x1f2426984f5072d)) (q (w 0x3415b8b310ff2 0x2edc3cb80b3050e 0x44c5ce83cb0892 0xbc4da80d703de) (w 0xeba1cbc0070932 0x1e5c1cb87e306d2 0x26ba1cbc0070166 0x14c40468a3f09fa)))) (q (q (q (w 0xfc4a686e508ba 0x62c1be87010e06 0xa1c27a84eb062e 0x22c44758ac70fb6) (w 0xe9c1d2839711ce 0xe84002863d06de 0x23ba01fc63f034a 0xe8431e8c1b1816)) (q (w 0x554323408d807e 0x1e5c2d482b702ab 0x1c60588ef0166 0xfc1d0863d011a) (w 0xc63358030807f 0xfa046c66b043d 0x1c046403f8c7e 0x5760ae88fe811b))) (q (q (w 0x19ac04681b50c8d 0x141d2815c811b 0x23601f808d02ea 0x2b633b835b0159) (w 0x59c33b8db904a2 0x6d628e8536834b 0x23601f808d0979 0xb5a10fc35309c5)) (q (w 0x18fc046425186e6 0x11ec2438012811b 0x180c077824685af 0xbb410c864b0456) (w 0x175c242824516e6 0x19b400281670026 0x552122c00708de 0x2b7c48285a91882)))))) (q (q (q (q (q (w 0xadc3ff817f06ae 0xd043ef800511fe 0x2cc3cb81750a02 0x1f4a0aac00711c6) (w 0x3ea123c7e306e6 0xd06336856108de 0x281447583730245 0x9161b582450682)) (q (w 0xd4c1ab82e70fe1 0x140428f817d068a 0x4c24285410a96 0x2b60b38677015a) (w 0x59e05981b50f2d 0x22120dac00711d6 0xd5c17387f11312 0x2b40da8373071e))) (q (q (w 0x2b40b388e4815b 0x55400282450ee2 0x23431f8175000e 0x2b61b0808d807e) (w 0x4ac060827f0025 0x1f447640c18ce2 0x6e428c851d0ce2 0x15aa03ec63f0182)) (q (w 0x30628c851d01f6 0x5f413a801f0f89 0x1ddc1bb83751856 0x87c03c85e90e02) (w 0x133c488838d06a6 0x44c01e81a11122 0x63c64e85a511ba 0xc5c4768499178e)))) (q (q (q (w 0x1f9403e80c11242 0x2b401ec63f003f 0xb6401f808d120e 0x17441a8403f811a) (w 0xa34684407d9282 0x17a41a48098811b 0xa5c324807c815b 0xd41e282911282)) (q (w 0xb7c448407d800e 0x3ee16c800b0183 0x55601f812b9152 0x22a20b3c00702cd) (w 0xcb208cc03f0232 0x27c15b8b39015a 0x24841c68911033a 0xeac00482df1122))) (q (q (w 0x1d62878074813f 0xb7c448809f100e 0x35c1c981ef1222 0x1264258802f095e) (w 0x248401f88a911da 0x27e48381190c7e 0x12bc59881090891 0x1f9427888ed005e)) (q (w 0x250419d86290c92 0x2b601a88a90582 0x112426584df0ef9 0x2494056809e8233) (w 0x1f9204fc907007e 0x13bc27b88ed1836 0xb6204fc907013e 0x55404f40ad84e6))))) (q (q (q (q (w 0x229a0aac175013f 0x2cc43f9820d00ea 0x1124173887d056e 0xbc06b81ef0226) (w 0x12640598797136a 0x13c427b889b1156 0xfc44f82af0faa 0x1c0aa809f05ea)) (q (w 0xbd460d89f68167 0x2ce01f809f0166 0x55627c81671135 0x554238834113ed) (w 0xbd43ea82f50a5e 0x24b4194832c82ab 0x1fcc28f83bf0122 0x17a404c834906be))) (q (q (w 0xb9c453887d0b06 0x5d40aa89d1034a 0xbd415780b30a5e 0x1c01f809f000a) (w 0x27e15b8806807f 0x1df203ec36b00f9 0x242b540b3964e 0x98404d80cc82ab)) (q (w 0x10e4009409b800e 0x59e003822a819b 0xcc20c7c00712cd 0x1c13841a5800e) (w 0x6e60038788836b 0x157210fc0070729 0x1c5ab422b800e 0x9860038c44848b)))) (q (q (q (w 0x2ae2138c00706c9 0x1c2414273800e 0x9fe00383c484eb 0x90a068c00701a1) (w 0x1c1194243800e 0x65e00381968467 0x2ba02bc00700ad 0x1c0b740af800e)) (q (w 0x85e003821682df 0x3ba148c0070815 0x1c08340ef800e 0x5860038160820f) (w 0x26c2156c0070559 0x1c16742b7800e 0x1e00382588583 0x17a40ef89ef0469))) (q (q (w 0x10e408042358b1e 0x23b408784990892 0x96617d81ee8203 0x143c1af81810171) (w 0x11a401f8101100e 0x304490890711ba 0x24f426082788173 0x2ae28080aa8203)) (q (w 0x22a43f2863f0171 0xa4c01781088173 0xe4c258402f8932 0xbe24c802f03a2) (w 0x1a205cc1550171 0x241c48883170542 0x47405c87e51242 0x1f9418b818b007e))))))))) (q (q (q (q (q (q (q (q (w 0x248446e84690172 0x6840174069920e 0x1a431f88ed0932 0x14e42808338805f) (w 0x18fc38488ed0ea6 0x1a4017828706fa 0x248401f88dd08d2 0x2e43f283170316)) (q (w 0x22a2017c155120e 0xf44924069815a 0x1a4017803d8c7a 0x2bf4022402f805e) (w 0x1bd43a98c60808b 0x2522034c35f198a 0x11416085d10522 0xd41068a070efa))) (q (q (w 0x23b424c88a9005e 0x962022c63f05b2 0x12640d080f50b4a 0xbc33e81be815b) (w 0x11645480450366 0x14040e0838b17fd 0x1c0c37280cf057a 0x205cc317012a)) (q (w 0x2e2000c0c70196 0x78c3ae8001052e 0xd4c04a89eb0e02 0xbc46384b906d2) (w 0xe443f2818b062e 0x62c18b863d124a 0x6022856b0fca 0x7e16c84a7003d)))) (q (q (q (w 0x4483803d0089 0x7c02240019222 0x12bc1b4809e803f 0x327424c87e5008a) (w 0x15ac48380011122 0x18fc05688ec8003 0x15ac00f8001005e 0x351c03181408003)) (q (w 0x8d200fc5ab05ba 0x2017c0530512 0x2d94464400186c2 0x219c053806f0882) (w 0x5dc521839d026a 0x64c292808b0322 0x143c052403d821e 0x12840b04045830a))) (q (q (w 0x3cc34640638826 0x57c0b3409f81f2 0x2a2052c08d034a 0x2940d2823f0396) (w 0x9a2046c06f011a 0x1d443698a210ef6 0x2392052c7570e9e 0x2b600280a98c7e)) (q (w 0xb2a05cc1750001 0x1ec4087819b0156 0x26401787f30692 0x2c14173887d00ea) (w 0x1445085e908d2 0xdcc1d1402f85ea 0x253463f8a7c80eb 0xd2c3f88777021e))))) (q (q (q (q (w 0x11a4002888b008a 0x14582807505ce 0xdcc0564045805e 0x2812017c045005e) (w 0x11401780758c7e 0x23fc128889e805f 0xbe00282f5005e 0x43c28f819f0595)) (q (w 0x2641a4835f0fe6 0xb9c43e40459142 0x1445085e9008a 0x1160028b0505ea) (w 0x2a404cc3410539 0x2e40228373000a 0x26403a40458002 0x405c802f008a))) (q (q (w 0xc5c04a402f807e 0x1f8c60d8240808b 0x28243ae8701008a 0x229c002890f03be) (w 0xb9c447407585ea 0x1d648280750133 0x414e83410481 0x2e4000802f00ea)) (q (w 0x1d61738882805f 0x226400288d506e6 0x2e401788db05ea 0x18fc151402f8002) (w 0x2b2054c2f507be 0x62c11740ab8012 0x1d8438588b7083a 0x18b426683b50aca)))) (q (q (q (w 0x2ec04880131476 0x36dc00687f1021e 0xa1c2d782e706e6 0xd5400940ad8b06) (w 0x343f880bb0122 0x1a0c056830b06e6 0x2eb417382f50a5e 0x2222006c2870b5e)) (q (w 0x342388c7d06e6 0x18f4004824105ce 0xbc05481750156 0x3104542400d8002) (w 0x2282017c2f50b52 0x862054c00507ae 0x197c21482ed0142 0x175c4a88127095e))) (q (q (w 0x38c17a80050cd6 0x33c3f340a18962 0x284173863d1126 0x1e400784b101c6) (w 0xa4c02084490a02 0x1424c8a7d173a 0x2440878175005e 0x16a46208370801f)) (q (w 0xda43f0400f801e 0x61403440419002 0x224a034c63d1012 0x173403487f1070a) (w 0xbc0028c0b05ce 0x12f2007c00f02ea 0x4a007c00f1816 0x7e05d8091003e)))))) (q (q (q (q (q (w 0x140ba80a90fe6 0xbd443e800f05ea 0xea4159402f85ce 0x123c66b83fd020e) (w 0x1143e387e700ce 0x28243ae87010416 0x1431e891303be 0xbc00785b512e6)) (q (w 0x7c3f8406982ea 0xbc0348893070a 0x25cc002817505ce 0x25cc25e401f801e) (w 0x4006800f003e 0x3ec4834001807e 0x13a427984d4801b 0x4ac483400f8a12))) (q (q (w 0x18944a88d60803f 0x15a2017c9430c3a 0x23ea01fc0010012 0x2374234800113ce) (w 0x135c09940699242 0x1ad434986910292 0x35b203cc21d0dba 0x782048ca11089a)) (q (w 0x25343518cdf15b6 0xd6403c40a1926e 0x85462a87390d36 0x70c0e280a10e96) (w 0x1b8a03cc1010a12 0xeec03c82bd13ca 0x1e415e40a18a12 0x1d0437b86a10096)))) (q (q (q (w 0x12e28480a10986 0x34469281f3122d 0x1f9419d859302b2 0x9a410a87c5029a) (w 0x1b2c38b874b0eee 0xed456180c50b1e 0x12c22389110ad2 0x24940b582df1122)) (q (w 0x231c48c800111f6 0x293c1cc84b680f3 0x1e4261873d0e3a 0x314284858f0ad2) (w 0x5ac16f88910096 0x447d892511ba 0x22a449088c71232 0x302025c95b00d2))) (q (q (w 0x22a4025880712aa 0x15a4004800111f6 0x22a2025c001124a 0x165c017406980fa) (w 0x244403cc2170ba2 0x23ec2b4869d00fb 0x142406088dd0002 0x1a401f800111f6)) (q (w 0x22a4492804b006a 0xdfc54f403f8c7a 0x163c0528c728097 0x447d850911ba) (w 0x7dc30080de80d3 0x244047831f14be 0xe1c121408f833a 0xb7c297808f0706))))) (q (q (q (q (w 0x35344888925033a 0x23e46e892111f6 0xe040c7837f16fd 0x1f9403487c5011e) (w 0x3f4403895b01e2 0x22a401f82df1122 0x248400088fb124a 0x17244f68748811f)) (q (w 0xec434381650e1e 0x1fa014c0170052 0xcda03fc5dd0bbe 0x8b438c841b024a) (w 0xe6449a88810e92 0xa403f865d18b6 0x3dc46387c500a6 0x4042c783c301fe))) (q (q (w 0x4bc0b488dd12b6 0x201c0ce80e302c6 0xcec47d803f01fa 0x249400085691152) (w 0x29618f80d08143 0x1b4c09286bf041d 0x8543ab874d0dee 0x1f1405080530512)) (q (w 0x3fc07b8919118e 0x4bc4ad88dd0b1e 0x201c0ce80e302c6 0xfc16f889101fa) (w 0x15a4454833b11f6 0xc7a050c9250002 0x28404d80d106c6 0x3c4297808f01c6)))) (q (q (q (w 0x224407e8807033a 0x22a447d803f05be 0x248400089250ad2 0x15402f821e811f) (w 0x28403487e48153 0x12c424e80a90f8a 0x24942b4808f0252 0x1a64ad89210002)) (q (w 0x15a43a58b8100f9 0x237400088fb124a 0x2cf418f81b880fb 0x55c0c7408f854a) (w 0xe6401c408f811e 0x12cc2be83b91702 0x1e424e802f1222 0x13409481ef0ba2))) (q (q (w 0xa94047805500be 0x142403e81890f8a 0x14bc47d88dd033a 0x24942b481970fca) (w 0x3c403480350002 0xb7c44880fd100e 0x23ec492803f1152 0x24942b480090002)) (q (w 0x63a017c63d0002 0x162451240398096 0x114437c403f8772 0x53c18884f509d6) (w 0xd6401b83228097 0x12fc39e869b0ef6 0xbc48c88c70096 0x4042c784690a12))))))) (q (q (q (q (q (q (w 0xb7c448892112b6 0x447d88dd1152 0x447d8c11042a 0x3a025c8dd1242) (w 0x18f4025400f8ca2 0x1be421d874a8097 0xc4427a84eb0a76 0x1a62348509029e)) (q (w 0x231c2c980290f89 0x38c0b488dd11da 0xa6017830b11da 0x5a403f89470cb9) (w 0x3fc492802901c6 0x1a43f2804b01ee 0x231c48c89210202 0x256c4aa8807033a))) (q (q (w 0x21c476802f0616 0x237445482df1122 0x29203cc00111f6 0x1e404d803900aa) (w 0x38c06d802903de 0x246446380690fca 0x21c476802f0616 0x14bc4aa8807033a)) (q (w 0x23744ad89210202 0x12c07f80f701e2 0x23ec45482df1122 0x8da014c9250002) (w 0x1b740b9869300a2 0x25343bd8adb006e 0x1d2c3a886f70da6 0x11a428482150eae)))) (q (q (q (w 0x3fc07b81010b1e 0x3c2f684da8073 0xa418983210ca2 0x11a42c7804b0072) (w 0xbc48c88c71242 0x256c00088fb11ba 0x3e45482df1122 0x55c13f818f0711)) (q (w 0x674017830b006a 0xb7c4488955100e 0x3c454800111f6 0x112007c15505b2) (w 0x7ba014c18b1302 0x11042218b6504da 0xa340f580a71536 0x2240cd8065011a))) (q (q (w 0x1f9407181fd01a2 0x201c07887c50052 0x95c5d58d5d1222 0x142446e8d4d08d2) (w 0x24942b483530592 0xdac490800111f6 0x15a4004852f001e 0x33a017c001124a)) (q (w 0x295408140358a12 0x641f44039831a 0x2e043718717057a 0xd4c1a240198772) (w 0x1d942ca8a348097 0xed452581e50d92 0x70400c89110af2 0x12d41cc8297004a))))) (q (q (q (q (w 0x4fc13384570936 0x89c1298a0b032a 0xa6c0688065014a 0xb2428480390f8a) (w 0xbc30283c306a6 0x2eac07f80f701e2 0x64c492856901c6 0x201c46e80350fca)) (q (w 0x447d852f12aa 0x32ba00cc00f06d6 0x2e041bd8a0904f6 0x1d5c3a5870b0dee) (w 0x6543e2818d0206 0xc3406d898300b6 0x142400c830b062a 0x2eac07f802f06a6))) (q (q (w 0x64c492856901c6 0x246446e80350fca 0x447d8955100e 0x75c0dd4019801e) (w 0xdac0fe8018804b 0x15a4004800f0592 0x6631e8001124a 0x62c18b86d90541)) (q (w 0x2b5c293402f8a12 0x9d4548899709be 0x1f1404881f10112 0x9340c6827104e6) (w 0x1a14284834d0576 0x4346a6891106d6 0x248408888070326 0x38c46e852f11f6)))) (q (q (q (w 0x1465f7832a8073 0x18f449280390ad1 0x248401787e50542 0x237400c8891001e) (w 0x39a017c00111f6 0xa84448403981ae 0x11ac01f40558032 0x170446e403f80a6)) (q (w 0x100a032c00111f6 0x8445d8896d035e 0x1a60c587010e96 0x1e6081897f0839) (w 0x2ec44b681af0209 0x1a44a6818b0a12 0xf941db8a3680fb 0x253410887750a12))) (q (q (w 0x1f43ab870b126e 0xbc302806900ca 0x237402a88c71232 0x447d800f0316) (w 0x17e02f84a480cb 0xc1414f84890165 0xa0203ec0e31ab2 0xdac03e407f86ce)) (q (w 0x4dc4cb407d801e 0x232413881670106 0x34403e806f00e2 0x38c08b805f00fe) (w 0x32d4086808711da 0x313c03c88070f8a 0x237400c88910a12 0xbc297800111f6)))))) (q (q (q (q (q (w 0x1943f2800f00aa 0x40c1428b9280df 0x1b4029846b031a 0x64c02b81690f8a) (w 0x11ac142808080af 0x5a4038802480f3 0x1e43e281a70b26 0x22442848057100e)) (q (w 0x15401788dd0032 0x15a407188fb0616 0x3c0378319124a 0x9603287e50002) (w 0xc7a01fc18d007d 0x34402f80ef06ce 0x64c06d8163026e 0x15e2b480e3021a))) (q (q (w 0x6b41cf8a19112d 0x9f43a5806b0a16 0x201c0c283571772 0x244401f87c500ae) (w 0xc6449283c3004a 0x1943f2806f0616 0x231c46e802f00aa 0x1424007852f1232)) (q (w 0x64448800111f6 0x4f40b3400f82aa 0x5ec0bc877d0112 0x7a00cc19b0322) (w 0x34ac24a401f801e 0xb642a5882b12a2 0x13c403819f040e 0x241c00088fb0fca)))) (q (q (q (w 0x10641184025801e 0x150c22b82d30c12 0x144428a87170eee 0x84c2f481fb0a02) (w 0x193c17f8911028e 0x2dc47680250cfe 0x67c49088c711ba 0x23ec3f2804f100e)) (q (w 0x3c483800106d6 0x940048416804b 0x224400f800111f6 0x152c4158b68804b) (w 0x3494058402f840e 0x943b185c700b6 0x23ec6aa800f120e 0x962b580011122))) (q (q (w 0x241c012807705b1 0x13c4034055801e 0x7c00088fb00aa 0x353c2a140559122) (w 0x3740158d2d1ab2 0xae07183f50356 0x3494058876300b5 0xae00789070056)) (q (w 0x1f940158ab7100d 0x224400088fb00aa 0x23b200fc025003e 0x447d801f016e) (w 0x3c17f8020803f 0x7a010c00111f6 0x3c006401f8542 0x9600f81fd001b))))) (q (q (q (q (w 0x2492015c2d505b1 0x3ac40340218042 0x447d817d033e 0x2f8202ac00f120e) (w 0x14042a184570446 0xbfc48881470bd2 0x241c00f858f11f6 0x418b8055001e)) (q (w 0x2374490800d1152 0x7d41a48a7880af 0x51c0288039095e 0x15140178501096e) (w 0x7c02b89250cfe 0x1540078907004a 0x344548001062e 0xe646e892111da))) (q (q (w 0x17402880210e01 0x237400f83570a2e 0x8600088fb004a 0x84403810d0071) (w 0x2484012800d1152 0x1c6c17f8910801b 0xbc02f867f0f8a 0x248446e88fb022e)) (q (w 0xb7c45483f50356 0x40078907004a 0xbfc4924021809a 0xd5c28b814700a2) (w 0x9446e800f003e 0x2c2017c00111f6 0xbc403810d0042 0x343f282df1152)))) (q (q (q (w 0x2484012800f120e 0xde2006c63f11da 0x1f1418b8357050a 0x67c0d888a9100e) (w 0x447d817d0366 0x7e0078907003e 0x8605b802b11d9 0x23ec006800f120e)) (q (w 0x7e3f2801f0002 0x23ea012c17f01d5 0x7c00081ab0042 0x5540078907001a) (w 0x1f846a687d8801b 0x35343db400f8fc6 0x1eec3e187bf0f7a 0x22846a68898803f))) (q (q (w 0xa46b34021914e 0x340028d4d08d2 0xa600082290a12 0x8401480350131) (w 0x8a400682f5000a 0x34002800f0002 0x8a2014c0010452 0xa403a8001006a)) (q (w 0x8a400782f50042 0x8c00680050002 0x32007c0010452 0x40e4402982ea) (w 0x2405a402b801a 0xbe00680050002 0x17a41a98add0089 0x27201cc02f12b6)))))))) (q (q (q (q (q (q (w 0x1d2c1ae835909fa 0x11662e87370dc6 0xb4406582830035 0xfc468f80450e96) (w 0x77c0de8cab18ba 0xbc01c801b86e6 0x6c0ba4039801a 0x142400280391226)) (q (w 0x80c442401b801a 0x6e1e183df0036 0x34002802f1225 0x3c00d802a805f) (w 0x223c18b804a8037 0xac284801b05ca 0x17a40ef8d528037 0xbd443e40398b06))) (q (q (w 0xb94284895b0072 0xac00d818b055e 0xb9c006401b801a 0x226a00dc01b008b) (w 0x18f400d404b85ea 0xf0c00487da8037 0x3c31e80010fba 0x3e00080610036)) (q (w 0x15142808039114d 0x256c17a887d024e 0x72400e82f10b4e 0x14bc000847112c6) (w 0x3c31e800d055e 0xb5c24a401b808a 0x81c2a5882b12a2 0x169c4008127003b)))) (q (q (q (w 0x1406980b5009e 0x3433680010452 0x337462e87768073 0x4c26e86570b92) (w 0x20ac22b89510a02 0x169c093854b0a8a 0xdcc19a404d8cda 0x5d45828039009a)) (q (w 0x14bc006800508e2 0x6c007863d0002 0x744024039808a 0x223c2d3804f024e) (w 0xf0c33682e711d6 0x18f4006852f08e2 0x6c00082290072 0x31f4238401b801e))) (q (q (w 0x6c007800d0a5e 0xbd4006400f8c7a 0x1f8417382468037 0x1f540068999000a) (w 0x227a007c00f0036 0x724002801b0042 0x92200dc001001a 0x6c006801d977e)) (q (w 0xf0c025800f12b6 0x6e000800d0392 0x860028bab1acd 0xb9c4008b3b1115) (w 0x357201cc0050466 0xb9c00f888b06a6 0xe401080f102c2 0x1f3460c87630a12))))) (q (q (q (q (w 0xa1c0a2800d000a 0x7e007800100c2 0x3c1b9801d00e9 0x6c014801f001a) (w 0x3534000800d0392 0xa400681c9003e 0x7600d800100c2 0x2d450283730051)) (q (w 0xf0c002801d11de 0x6c000800d0392 0x36ac00488da803b 0x23ac0ba82e7111e) (w 0x6c00e890f120a 0x340e483c3000a 0x38c2d3401b8002 0xdcc0ba401d83ce))) (q (q (w 0x7417888eb140a 0x6c29781e702ba 0x1400081c90786 0x3e31e800f001a) (w 0x6e33586791155 0xc200ec0870055 0x34335865f0686 0x2c6200fc00f0ba2)) (q (w 0x224a010c5bf0cb2 0x191a015c80912aa 0x3c00685a90036 0x2e04034401b8c7a) (w 0xd400f87e08063 0x6c01482e71116 0x3400280010452 0x7e00680050b9a)))) (q (q (q (w 0x2edc02180310fa5 0x1624010803f1b56 0xb9c00082290a12 0xa400f863d001a) (w 0x36ac502401f8036 0x307a010c00511ca 0x244c18584b10cd6 0x1041c28c4f01c6)) (q (w 0x3c00680051002 0xc2c60f8c188063 0x1fc41b48c4f0fa6 0x34007866b05ce) (w 0x34173802a806b 0xd431e80010452 0x8400f80311b56 0x8a400d8029001a))) (q (q (w 0x1424114401b8002 0xbd4151401f8002 0xbc46a4021801a 0x292a015c00d000a) (w 0x84015802903be 0x80a00fc01b003e 0x3400d801f05ce 0x123c30d401f8c7a)) (q (w 0x199c4af87b90bce 0x1bdc38087a30416 0x18f450481c70eba 0x3c302850906a6) (w 0x28140ef80010452 0x233c006800511ca 0xa400f889b14c6 0x1814006801b05ea)))))) (q (q (q (q (w 0x2c0c238401b801e 0x4030800d001e 0x18e400e801b0c7a 0x361f689128003) (w 0x23f2007c2f111dd 0x1464009401b812e 0x7e1258892803b 0x25b45a3807b0df1)) (q (w 0x238a010c18b1762 0xf0c4674029801e 0x1cc47a402b91a2 0xc616188d0805f) (w 0xd61e680ed04a9 0x33200dc01b00c1 0x2c7201cc10f0176 0x44c12282c5089e))) (q (q (w 0x7e2001c3c90006 0x30f4258403f879e 0x2d640094041896e 0x40ff40439306) (w 0x13600083e6808b 0xaaa027c0010571 0x2bc09640518b22 0x27a4000819b01d2)) (q (w 0x165c2a68cd5010a 0x1ff43dd8051001a 0xbc5db80c90416 0x1c2c2e8801b003e) (w 0x9740a986430f1e 0x129c01885910606 0x9c00a81ff0012 0xcfa017c001009e)))) (q (q (q (w 0xd4c342837b05d6 0x197202ac0010a5e 0x15202bc00104de 0x1904321878f0e16) (w 0x23e414380310b22 0xc6253825d002a 0x402b826f0059 0x340ec8a46805b)) (q (w 0x1d742f385e9059a 0xd4c1bd870105c6 0x1f7415a87fd02fe 0xab43168041005a) (w 0xac45ec8947096e 0x23e4143803100c2 0x7fc0a9801f005e 0x3a4253801504ba))) (q (q (w 0x13c00480270606 0xf9c46e400d8002 0x32ec59040158002 0x9840c980d90bf2) (w 0xd1200fc00104de 0x62c1a985090616 0xc6c1878db0805f 0x1df40b384f509d6)) (q (w 0x19243258933068a 0x1f940c5802f0cba 0x6ec66a83ab003e 0x201c2cb854d0242) (w 0x17442848bb71222 0x36ac153895506a6 0x40228009002a 0x2b))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53),(1,8523404686581333999751),(2,2040039),(3,49185310210178036726575789556455833641),(4,1745097),(5,139103321989175),(6,14295203961),(7,1013426472713093184),(8,9334597489634342150199),(9,14631420108),(10,5132063720828997651117100023423031),(12,5030587288745284311781628219367544),(13,1085485166262747222),(14,1013432526134952140),(16,1002837821204430742962548776989),(17,15033172055),(18,391848905735921693),(19,16912449588),(20,954831297166606400),(21,963886881912619080),(22,9335178518316025684125),(25,7859051652060552429701),(26,1080990919263183049),(27,13577312602188096708653),(28,118211191840927),(29,614090199131996715687700930599),(30,337595835186891887312983091826462546788472),(31,127008023109791),(32,14295875732),(33,62266616406588479379767441),(34,40),(35,127008492937348),(36,77380144857963513985286289),(37,136903425425472),(38,249),(39,1761493),(40,4464575976735867592745),(44,8560329696077853892743),(47,1116972981668618360),(48,15034138720),(49,569517405213497504517667848337),(57,68177841971287),(73,1040397488982843444),(74,11806353092076122857501),(79,14647012062339440762884),(81,524949448179206132652487876744),(90,1139537163924963430),(94,53332488495135),(95,117661972242518),(97,118207835955252),(106,10000425012),(112,10537312308),(114,97019248719316160239206408),(116,14295408692),(119,132503634845841),(132,1117010915222388856),(133,3579060199205053472785),(136,4169401049958750429215),(138,257513593465923039463133675537),(140,74961333861926786275917944),(141,116556622135398),(143,4058752127206559244329),(144,132506654711860),(145,116556286443604),(146,1878034033922203674),(156,846774597487591476),(157,8523350610944776216669),(161,116560447348790),(165,113949818828313847023517751),(169,1499188),(173,4464607518425933602857),(179,12483674284),(182,1139528367697166352),(183,1040453574142976132),(184,5132006764404184204552635950334004),(186,2039848),(204,72846562344937013403631668),(209,11074183220),(212,138552828133500),(218,103915527053364),(219,127008023060627),(221,139104396042404),(222,1491011),(228,16711860310),(230,136354475016277),(231,16712081633),(233,36573843258877927512842257),(234,11074052148),(238,139104395993233),(244,12013690932),(246,136353804877910),(247,9798992004),(261,11806353092075787198481),(266,12987016787981905879113),(269,116558836736030),(272,136353670103056),(274,9335070434673411792948),(276,14362280022),(277,981902929958609095),(284,2064505),(285,1000349247404609903721594560550),(286,1139543212849635529),(295,12550823988),(301,139100906020916),(303,11806208975237504278545),(305,14295867540),(309,12684927028),(311,139100905775156),(315,1441187618040913952),(318,3800466171783631323168),(325,9335034403677772824780),(327,968361341596360756),(330,136351656353846),(332,131956899242185),(340,257513593355211053671976845329),(341,4464580496828169379881),(342,117106982027316),(346,1013423726283423879),(347,968384434159108228),(351,81922609545268),(355,1153060607525888052),(365,1139542655241158743),(366,132504910110856),(368,51681207705622),(372,76473708756679523212722364),(373,1153060607123234868),(375,1139538264241578036),(377,9335137999664616996916),(379,1085491219684466834),(380,1044959371853865012),(382,4169428083101386858537),(384,206716306792489),(385,1581108),(387,923341288241266833),(388,132506654974153),(402,307041168527758110209454997532),(403,139103724740809),(407,1139508573870653492),(409,14698586164),(414,9334773163559008436276),(419,7464560635912656353917636557905953),(421,911158024905830687024360202281),(423,116558702518300),(438,136347495350324),(441,508963387104223273),(456,3800322046148986871840),(470,123159530381408),(481,8322211925),(490,14362320982),(493,1035945575462789254),(494,64381166666242057993084980),(499,2039860),(505,3578961114514753634321),(519,4575296993365510701100),(523,136353669906519),(527,126034501605920164077404172),(540,120410952949910),(542,11806208965891655467037),(554,72846562295392469364818062),(568,138555176222816),(627,436899197338763296),(630,136353669947512),(637,136355548889173),(666,116561118437440),(675,11806208975237504294929),(679,227056533643319),(691,136353804877944),(692,1139547059529613432),(706,1139543212044132516),(713,103364630290565),(723,1139547610023633044),(728,65804249997893968256935446047940362281),(737,12986944727638283395101),(739,14295474309),(753,1139537157682937943),(767,136354877718613),(771,1013428127551193233),(844,1878051627853185044),(870,3449129),(873,3547433),(891,3547447),(892,14942340130748496445506),(893,1860034479222349855),(901,3547457),(937,3514721),(942,3383607),(957,3481969),(1018,1441187618913443888),(1031,3837386676580274069545),(1045,140752589545632),(1082,11806425149670295044137),(1106,1139543211977023664),(1113,139104060145843),(1180,1153060609002537147),(1187,16846069908),(1190,3383679),(1191,954846142989500446),(1194,5838921759),(1223,210013029670967),(1237,1153060608666992819),(1247,29319919473864323361013792),(1279,136903425425460),(1284,170428664832038),(1285,72845455265533977341075592),(1296,3449161),(1299,176475978784806),(1302,51681207705638),(1321,188570405363750),(1336,851216067392225312),(1371,47833118335007),(1375,16913170553),(1379,1080990368634101844),(1389,210013029621815),(1398,1080973869852729385),(1406,9150589481488032718968),(1435,139104060145851),(1444,12987070831177568362525),(1456,12101960372664677203976),(1457,12102005474083973177412),(1467,1000352269719158940293994381341),(1504,170428664832022),(1516,1745029),(1518,905310946343420049),(1520,111225344864159681416273961),(1535,1139543212446990500),(1541,16980582641),(1545,1720428389808480311),(1569,1139543210366369956),(1629,1071984270166999175),(1646,111225344855152482161532969),(1649,423374103261872160),(1656,1697913688730034217),(1686,9150598493085333971064),(1699,132504910110884),(1702,508963389251969097),(1706,1116979577060253751),(1714,1085494517682479270),(1719,591805161882311353947127013526),(1730,136352327442496),(1731,9150296695277598728215),(1748,139104060399804),(1749,31133418915280305019871273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2601304 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xdb200fc00102a5 0x56000804d002a 0x1f94049818b137d 0x11a46a682eb1222) (w 0x23744908685050e 0x14bc02280090606 0xf9c00080150a12 0x355200ac2290002)) (q (w 0x54c0168891056a 0x12c44a38bd9055a 0x1842d38041096e 0x411480e9002a) (w 0x541f388a8802b 0xc0c013804f001a 0x96c49c400d8002 0x18d445440158002))) (q (q (w 0xbe31a800c805b 0xc6006804f07a9 0x122020c00107b9 0x15e2024c0431ade) (w 0x7cc505839916c6 0x9ac0da85590bf2 0x66c00488dd0092 0x3a4020805f0a9a)) (q (w 0xca024c0010b2e 0x2822019c00103aa 0x10c6b783d30076 0x115c5b0403b8592) (w 0x282c10283990af2 0xdd42ac85f903e6 0xec185826b036a 0x1a0416485970092)))) (q (q (q (w 0xd4c006864f0a5e 0x15340cd800911ba 0x10402f803303de 0x3372019c00101d2) (w 0x11a410a88750ca2 0x1f9401989210b1e 0x1d4c6d58b491222 0x1c2c37b8a210ef6)) (q (w 0x237440387c501e2 0x1e8c3ce879f0f42 0x304c31a810b05c2 0x244aa850906a6) (w 0xb6006802d001a 0x14046968d870989 0x1f12019c1ab0a86 0x11541c8808b030e))) (q (q (w 0x201c69682b507b6 0xcc3f2831d004a 0x77c08f8a530bce 0xd4c25c89110772) (w 0xccc009847911ba 0x32ec15640338002 0xee000854d0b8e 0x201c0cf8d2d0a85)) (q (w 0xec3f2831d004a 0xcc2fb85970077 0x11e4004802f001a 0x3a413183330026) (w 0xce000802d0046 0x162448885f70075 0x3423c80330afa 0x3a413183330026))))) (q (q (q (q (w 0xbc46e802d0046 0x20aa004c0010012 0x67c41540338356 0x1f9418e8025100e) (w 0xbc004867f0066 0xccc009800d0c9e 0xb401180e904c6 0xbc45440098002)) (q (w 0xc0c02280310012 0x179c2a740098002 0xbc004836c801b 0x2600083e70002) (w 0xbe401c800303dd 0x16ac2a68309036e 0x14447240038002 0x8e42764023919e))) (q (q (w 0x960008009004e 0x143c267810f0ff5 0x203c1da8a2d0a02 0x23941a9858703be) (w 0xc004802d8c6e 0xbe00481430a5e 0xc04179800d0f09 0x400488cf0046)) (q (w 0x62c0108b76801b 0x9ac59b81668047 0xbcc0dd81210bf2 0xc600085d10012) (w 0xbc0a186370019 0x30c15b400d8012 0xea40848119099a 0x16146a38c430c5a)))) (q (q (q (w 0xfcc3e2402f8002 0xfec6d4822a8067 0x1744033848f05ba 0xbc13580330b56) (w 0x14bc001891103be 0x22cc09c40038002 0x42e880e104de 0x3bc30b80a2805f)) (q (w 0x26ac5ff855b00be 0x2431781e9049e 0x1a62019c0010ba2 0x8c37c874d0736) (w 0x62c27384f116ee 0x314513803986a6 0x401981388077 0x1f140cd803b14e2))) (q (q (w 0x9f405e8807022a 0xbc3f284f10316 0x2447683531232 0xbe46e858903be) (w 0x452019c1a700c5 0x68c019403b831a 0x6f401781d50212 0x77c2c4803b0f8a)) (q (w 0xd4c46e80311222 0x107a019c0011122 0x1d340a8839b08c2 0xe418786f9081e) (w 0x2ddc21e802304ee 0x62c27384f1012a 0x8411d402386a6 0x1d7436687530412)))))) (q (q (q (q (q (w 0x8c38087050e12 0xcc3f2818b04fa 0x77c2c4802f0382 0xc01888dd1222) (w 0x23b448c889106a6 0x24012864f001a 0x7b43028045037a 0xa6401640038012)) (q (w 0x2fc00180450012 0xd1c1bd400d8012 0x23ac143887508d2 0x1e3c3858637119e) (w 0x2bb4321878b0ef6 0x14bc34283530012 0xdac001800d0472 0x9bc174400d808a))) (q (q (w 0x340a140218002 0xdcc488400d8012 0x224402289210532 0x8e001800d11f6) (w 0x6401e86d3000d 0x337457e80130f02 0x17c2e485df0bba 0x3841478021058e)) (q (w 0xdec3e2818b0fca 0xd4c49082870416 0x14bc1b586851122 0x170a003c001021e) (w 0x172401087e50276 0x1d4c1a58cdd1222 0x1c38387090ef6 0x444403863b004e)))) (q (q (q (w 0x23b42c7836b0a5e 0x449084690012 0x3447d802311ba 0x14d2001c0450006) (w 0x4003c0090606 0x40018006801b 0x4e18188a8800f 0xe0008003000e)) (q (w 0x190c678814b0bc5 0xc2c6d4400786a6 0x3594385828b0fea 0x263c0ec82010f46) (w 0x161c2f18309145a 0xd4c28485ab000e 0x12e431a81a90ba2 0x165c00340198012))) (q (q (w 0xac6d585910bc6 0x2431a81a90032 0x11400481430972 0xdc19240198006) (w 0xac3fa8adb08d2 0x62c385894d0ef6 0x1e143c581db0b36 0x28b40038ce30f1e)) (q (w 0x163414385e30c86 0x6a403982db05fa 0x12e4004863506a6 0x1140a180010a12) (w 0x105c00480030032 0x34001c0030012 0xe00080030026 0x1e000800913fd))))) (q (q (q (q (w 0xe00083e70005 0xaaa006c3c30391 0xc0c44d80450b0e 0xbca009c0010012) (w 0x19c400a81670bf2 0x40908009004e 0x23b400988e50c6a 0x2447588e3000e)) (q (w 0x406a40078006 0x6600081e88027 0xbba010c00104dd 0x417c40238002) (w 0xae0008170804b 0xcba016c0010449 0x40cc402f8002 0xce000833c8063))) (q (q (w 0x482013c001004d 0x415f40378002 0xee00080e08073 0x59a000c0010605) (w 0x99400c8013005e 0x229411e82f7002a 0x4e60581cd0ce2 0x7743e282850551)) (q (w 0x73431b88dd0b12 0x302c0ef83530026 0xc00383c30036 0x302c6c28045004e) (w 0x600380270002 0x431b804d1241 0x6003863b000e 0x4e47f80050399)))) (q (q (q (w 0x6600080070006 0xdc01885f902cd 0x540e785ff0012 0x18ec01385d10ce2) (w 0x5600c8001000e 0x164c183801d008d 0x13ea00cc6070076 0x400a890f000a)) (q (w 0x241d64001800e 0x18dc01440078006 0xa5200dc009002b 0x223c0048885039e) (w 0x600180011112 0x241a009c3730025 0x76001800702ea 0x2447180130001))) (q (q (w 0x241a009c003003a 0x4c44f800705ea 0x18dc46740078006 0x2b1c0ad40138012) (w 0x2431b801d91ca 0x5402280010c0a 0x244200ac0030012 0xdcc0004029809a)) (q (w 0x134454402f808a 0x9c0058029005e 0x249200ac015000e 0x10e4016402988e2) (w 0x43c28f803f02de 0xd4009402d8a9a 0x4e0008605000e 0x11b42a3818301c9))))))) (q (q (q (q (w 0x1f6a017c28700a6 0x5fc31b87b90032 0xdec2a3830b02fa 0xc043c7870b10ea) (w 0xa1c1a980070012 0x5400980450002 0x24016821a8027 0x9c0098007002a)) (q (w 0xbc00c87c48027 0xec010803300da 0x49200cc0050356 0x27c5e040218262) (w 0x144c02385b1002e 0x25343ae898f0a02 0xdec383877b0e02 0x5e143835302fe))) (q (q (w 0x163c22d85ed17c1 0x5c1878020805f 0x1c0c383877b005e 0x643f2817f06f6) (w 0x246446e802d100e 0x140de80270026 0x18140038015006a 0x114000828706a6)) (q (w 0x5e001801b0027 0x5c014800b1151 0xc00a80050026 0x4e31a800b800e) (w 0x11400483730236 0x23b200ac0010016 0x2a00bc89b05ea 0x5400980170c76)))) (q (q (q (w 0x342b4400b8012 0xe2006c63b0352 0x4e2468bdd00b2 0xac1a7825f02da) (w 0x1c0455b87fb129e 0x88200ac8e106a6 0xac1a7801303a6 0x5437d87fb129e)) (q (w 0xc9c2cd8023004a 0x3c1a9801d0a9a 0x190400386050352 0x238402280010b1a) (w 0x18d400488cf0016 0xdcc02540138c6e 0x2447680158246 0x5c004800c802f))) (q (q (w 0x400580450026 0x2400580be801b 0x4c0088abe8027 0x159c00680030012) (w 0x2d2001c00b0012 0x6a41e1800f06e6 0x11400181c9000a 0x2400080070016)) (q (w 0x18ec3208014800b 0x2400080450006 0x13414a4001800a 0x7c0008009110a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h44 h58 h59 h63 h64 h76 h92 h108 h110 h114 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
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
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2601304 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3974,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z996,(R u37 Z1879 37),(R Z2856 u127 127)⟩,⟨⟨(R Z298 u69 69),Z4052,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1195,Z2049,(R Z3313 u127 127)⟩,⟨⟨(R Z533 u12 12),Z4135,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u85 Z1475 85),Z2382,Z3614⟩,⟨Z781,(R u92 Z1639 92),Z2653,Z3832⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3994,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1062 85),(R u101 Z1932 101),Z2909⟩,⟨⟨Z401,Z4072,Z401,Z401⟩,Z1226,(R u121 Z2106 121),Z3339⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4162,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,Z1518,Z2417,Z3660⟩,⟨Z811,Z1749,Z2679,Z3885⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4014,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1105 85),(R u101 Z1985 101),Z3052⟩,⟨⟨(R u65 Z450 65),Z4092,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 Z1325 92),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3491⟩,⟨(R Z669 u69 69),Z1545,(R (R Z2482 u108 108) u110 110),Z3724⟩,⟨Z883,Z1788,(R u101 (R u85 Z2736 85) 101),Z3913⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4034,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1157 85),Z2022,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z497 76),Z4114,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u92 Z1427 92),(R u101 Z2320 101),Z3530⟩,⟨(R Z719 u110 110),Z1582,Z2600,Z3792⟩,⟨Z946,Z1822,(R u114 Z2798 114),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3979,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1011 u28 28),(R u101 Z1891 101),(R Z2880 u64 64)⟩,⟨⟨Z334,Z4056,Z334,Z334⟩,Z1201,Z2053,Z3318⟩,⟨⟨(R u76 Z542 76),Z4139,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1496,(R u63 Z2388 63),Z3618⟩,⟨Z792,Z1656,Z2657,Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3998,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1068 85),(R u101 Z1938 101),(R u121 Z2940 121)⟩,⟨⟨Z405,Z4076,Z405,Z405⟩,Z1230,(R u58 Z2134 58),Z3403⟩,⟨(R u92 (R u76 Z605 76) 92),Z1529,(R Z2431 u127 127),Z3666⟩,⟨(R u76 Z815 76),(R u114 Z1754 114),(R u114 Z2684 114),Z3899⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4020,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1109 85),(R u101 Z1995 101),(R u121 Z3137 121)⟩,⟨⟨Z466,Z4098,Z466,Z466⟩,Z1341,(R (R Z2217 u108 108) u123 123),Z3506⟩,⟨Z675,Z1553,(R Z2486 u108 108),Z3756⟩,⟨(R Z908 u50 50),Z1799,Z2753,Z3940⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4038,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u85 Z1167 85),Z2028,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨(R u76 Z501 76),Z4119,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u92 Z1431 92),Z2332,Z3568⟩,⟨(R Z723 u110 110),(R Z1601 u127 127),(R (R Z2618 u49 49) u59 59),Z3816⟩,⟨Z968,(R Z1840 u44 44),(R u63 Z2811 63),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3984,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 Z1020 92),(R u101 (R Z1904 u69 69) 101),(R Z2885 u64 64)⟩,⟨⟨Z346,Z4062,Z346,Z346⟩,Z1216,Z2057,Z3323⟩,⟨⟨(R u76 Z546 76),Z4151,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1506,(R u63 Z2394 63),Z3642⟩,⟨(R Z799 u12 12),(R u101 (R u65 Z1692 65) 101),Z2667,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4004,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1080 21),(R u37 Z1959 37),(R u121 Z2944 121)⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4081,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R u121 Z1271 121),(R (R (R Z2166 u108 108) u110 110) u122 122),Z3427⟩,⟨Z621,Z1536,Z2437,Z3680⟩,⟨(R u76 Z821 76),(R u114 Z1758 114),(R u114 Z2688 114),Z3903⟩⟩,⟨⟨⟨Z157,Z4024,Z157,Z157⟩,Z1128,(R u101 Z1999 101),Z3178⟩,⟨⟨(R Z481 u12 12),Z4104,(R Z481 u12 12),(R Z481 u12 12)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z2222 u123 123),Z3514⟩,⟨Z688,Z1559,(R u114 Z2580 114),Z3761⟩,⟨(R u114 Z925 114),Z1809,(R u114 Z2790 114),Z3944⟩⟩,⟨⟨⟨Z287,Z4043,Z287,Z287⟩,(R u85 Z1171 85),Z2033,Z3304⟩,⟨⟨Z512,Z4124,Z512,Z512⟩,(R u92 (R u76 Z1437 76) 92),Z2342,Z3575⟩,⟨Z763,Z1620,Z2639,Z3823⟩,⟨Z980,Z1845,(R u63 Z2823 63),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3988,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1038,(R u37 Z1911 37),Z2903⟩,⟨⟨Z379,Z4067,Z379,Z379⟩,Z1221,(R u121 Z2093 121),Z3331⟩,⟨⟨Z551,Z4156,Z551,Z551⟩,Z1513,Z2409,Z3653⟩,⟨Z807,Z1712,(R u114 Z2675 114),Z3881⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4010,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1086 21),(R u37 Z1970 37),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u65 Z443 65),Z4085,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1282,Z2170,Z3470⟩,⟨Z648,Z1541,(R Z2459 u64 64),Z3718⟩,⟨(R u85 (R u65 Z862 65) 85),Z1773,Z2693,Z3907⟩⟩,⟨⟨⟨Z174,Z4029,Z174,Z174⟩,(R u21 Z1133 21),Z2016,(R Z3206 u122 122)⟩,⟨⟨Z491,Z4109,Z491,Z491⟩,(R u92 Z1422 92),(R (R Z2299 u41 41) u61 61),Z3521⟩,⟨Z702,(R u63 Z1566 63),(R (R u114 Z2591 114) u122 122),Z3784⟩,⟨Z936,Z1814,Z2794,Z3949⟩⟩,⟨⟨⟨Z291,Z4047,Z291,Z291⟩,Z1189,Z2045,Z3308⟩,⟨⟨Z529,Z4129,Z529,Z529⟩,(R u92 Z1442 92),Z2348,Z3591⟩,⟨Z773,(R Z1630 u64 64),(R Z2645 u123 123),Z3828⟩,⟨Z984,(R Z1868 u108 108),Z2839,Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3976,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1001,(R u37 (R Z1888 u5 5) 37),(R Z2858 u127 127)⟩,⟨⟨Z331,Z4053,Z331,Z331⟩,Z1197,Z2050,(R Z3314 u127 127)⟩,⟨⟨(R Z534 u12 12),Z4136,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u85 Z1481 85),Z2383,Z3615⟩,⟨Z785,(R u92 Z1643 92),Z2654,Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3995,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1064 85),(R u101 Z1934 101),Z2910⟩,⟨⟨Z402,Z4073,Z402,Z402⟩,Z1227,(R u121 Z2109 121),Z3341⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4163,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,Z1524,Z2421,Z3661⟩,⟨Z812,(R u114 Z1750 114),Z2681,Z3886⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4017,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1106 85),(R u101 Z1986 101),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z455,Z4095,Z455,Z455⟩,(R u92 Z1328 92),(R (R Z2195 u44 44) u59 59),Z3495⟩,⟨(R Z670 u69 69),Z1546,(R (R Z2483 u108 108) u110 110),Z3735⟩,⟨Z894,Z1796,(R u101 (R u85 Z2742 85) 101),Z3914⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4035,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1158 85),Z2023,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z498 76),Z4115,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u92 (R u76 Z1428 76) 92),(R u101 Z2322 101),Z3563⟩,⟨(R Z720 u110 110),Z1587,Z2613,Z3793⟩,⟨Z956,Z1824,Z2799,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3981,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1013 u28 28),(R u101 Z1894 101),(R Z2881 u64 64)⟩,⟨⟨Z335,Z4058,Z335,Z335⟩,Z1202,Z2054,Z3319⟩,⟨⟨(R u76 Z543 76),Z4148,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1500,Z2389,Z3619⟩,⟨Z793,Z1659,Z2664,Z3862⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3999,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1941 101),(R u121 Z2941 121)⟩,⟨⟨Z406,Z4077,Z406,Z406⟩,Z1232,(R (R Z2139 u41 41) u44 44),Z3408⟩,⟨(R u92 (R u76 Z608 76) 92),Z1530,(R Z2432 u127 127),Z3668⟩,⟨(R u76 Z816 76),(R u114 Z1755 114),(R u114 Z2685 114),Z3900⟩⟩,⟨⟨⟨Z139,Z4021,Z139,Z139⟩,(R u85 Z1110 85),(R u101 Z1996 101),(R u121 Z3138 121)⟩,⟨⟨Z476,Z4099,Z476,Z476⟩,Z1358,(R (R Z2219 u108 108) u123 123),Z3508⟩,⟨Z683,Z1554,(R (R Z2487 u108 108) u110 110),Z3758⟩,⟨Z921,Z1800,Z2769,Z3941⟩⟩,⟨⟨⟨Z190,Z4039,Z190,Z190⟩,(R u85 Z1168 85),Z2029,Z3301⟩,⟨⟨Z503,Z4120,Z503,Z503⟩,(R u92 (R u76 Z1432 76) 92),Z2333,Z3570⟩,⟨Z724,Z1606,(R Z2619 u59 59),Z3817⟩,⟨Z969,(R Z1842 u44 44),Z2812,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3985,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1021,(R u37 Z1907 37),Z2887⟩,⟨⟨(R Z349 u69 69),Z4063,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1217,Z2058,Z3325⟩,⟨⟨(R u76 Z547 76),Z4152,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1507,(R u63 Z2398 63),Z3645⟩,⟨(R u76 Z804 76),(R u101 (R u65 Z1698 65) 101),(R Z2668 u50 50),Z3868⟩⟩,⟨⟨⟨Z87,Z4006,Z87,Z87⟩,(R u21 Z1081 21),(R u37 Z1960 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u65 Z434 65),Z4082,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1274 121),(R (R Z2167 u108 108) u122 122),Z3430⟩,⟨(R Z642 u5 5),Z1537,Z2439,Z3690⟩,⟨(R u76 Z822 76),Z1760,(R u114 Z2689 114),Z3904⟩⟩,⟨⟨⟨Z160,Z4025,Z160,Z160⟩,Z1129,(R u101 Z2000 101),Z3188⟩,⟨⟨(R u76 Z486 76),Z4105,(R u76 Z486 76),(R u76 Z486 76)⟩,(R (R Z1366 u28 28) u59 59),Z2276,Z3515⟩,⟨Z691,(R u63 Z1560 63),(R u114 Z2586 114),Z3762⟩,⟨(R u114 Z927 114),Z1810,(R u114 Z2791 114),Z3945⟩⟩,⟨⟨⟨Z288,Z4044,Z288,Z288⟩,Z1180,Z2042,Z3305⟩,⟨⟨Z524,Z4126,Z524,Z524⟩,(R u92 Z1438 92),Z2343,Z3577⟩,⟨Z766,(R Z1627 u28 28),(R Z2641 u123 123),Z3824⟩,⟨Z981,Z1848,(R u63 Z2824 63),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3991,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1044 21),(R u37 Z1913 37),Z2906⟩,⟨⟨Z382,Z4068,Z382,Z382⟩,Z1222,(R u121 Z2096 121),Z3333⟩,⟨⟨Z556,Z4157,Z556,Z556⟩,Z1514,Z2412,Z3654⟩,⟨(R u76 Z808 76),Z1723,(R u114 Z2676 114),Z3882⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4011,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1102,(R u37 Z1971 37),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R u65 Z446 65),Z4086,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1288,Z2188,Z3471⟩,⟨Z657,Z1542,(R (R Z2460 u44 44) u64 64),Z3719⟩,⟨(R u85 (R u65 Z868 65) 85),Z1774,Z2698,Z3908⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4030,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1142 21),Z2017,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z492,Z4110,Z492,Z492⟩,(R u92 (R u76 Z1423 76) 92),(R u101 Z2313 101),Z3522⟩,⟨Z703,(R u63 Z1569 63),(R (R u114 Z2592 114) u122 122),Z3787⟩,⟨Z941,Z1815,Z2795,Z3950⟩⟩,⟨⟨⟨Z293,Z4048,Z293,Z293⟩,Z1190,Z2046,Z3309⟩,⟨⟨Z530,Z4130,Z530,Z530⟩,(R u21 Z1449 21),Z2350,Z3593⟩,⟨Z775,(R (R Z1631 u28 28) u64 64),(R Z2646 u123 123),Z3829⟩,⟨Z985,(R Z1869 u108 108),Z2842,Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3977,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1008,(R u101 Z1889 101),Z2859⟩,⟨⟨Z332,Z4054,Z332,Z332⟩,Z1199,Z2051,(R Z3315 u127 127)⟩,⟨⟨(R u76 Z539 76),Z4137,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u85 Z1487 85),(R u63 Z2385 63),Z3616⟩,⟨Z787,(R u92 Z1644 92),Z2655,Z3858⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3996,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1065 85),(R u101 Z1935 101),Z2911⟩,⟨⟨Z403,Z4074,Z403,Z403⟩,Z1228,Z2112,Z3395⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4165,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,Z1525,Z2426,Z3663⟩,⟨Z813,(R u114 Z1752 114),Z2682,Z3896⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4018,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1107 85),(R u101 Z1987 101),(R u92 Z3096 92)⟩,⟨⟨Z459,Z4096,Z459,Z459⟩,Z1331,(R (R Z2196 u41 41) u59 59),Z3500⟩,⟨Z671,Z1547,(R (R Z2484 u108 108) u110 110),Z3737⟩,⟨Z897,Z1797,(R u101 (R u85 Z2745 85) 101),Z3915⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4036,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1159 85),Z2025,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z499 76),Z4117,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u92 Z1429 92),(R Z2325 u110 110),Z3564⟩,⟨(R Z721 u110 110),Z1591,(R (R Z2615 u49 49) u59 59),Z3800⟩,⟨Z959,Z1825,Z2803,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3982,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1014 u28 28),(R u101 Z1895 101),(R Z2883 u64 64)⟩,⟨⟨Z343,Z4060,Z343,Z343⟩,Z1214,Z2055,Z3321⟩,⟨⟨(R u76 Z544 76),Z4149,(R u76 Z544 76),(R u76 Z544 76)⟩,Z1501,(R u63 Z2390 63),Z3620⟩,⟨Z797,(R u37 (R u1 Z1666 1) 37),Z2665,Z3863⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4000,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1076,(R Z1957 u110 110),(R u121 Z2942 121)⟩,⟨⟨(R u1 Z408 1),Z4079,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1265 121),Z2152,Z3412⟩,⟨(R (R u76 Z613 76) u108 108),Z1532,(R Z2433 u127 127),Z3670⟩,⟨Z817,Z1756,(R u114 Z2686 114),Z3901⟩⟩,⟨⟨⟨Z141,Z4022,Z141,Z141⟩,(R u85 Z1111 85),(R u101 Z1997 101),(R u121 Z3150 121)⟩,⟨⟨Z477,Z4100,Z477,Z477⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z2220 u108 108) u123 123),Z3510⟩,⟨Z684,(R u63 Z1557 63),(R u121 (R u114 Z2516 114) 121),Z3759⟩,⟨(R u114 Z922 114),Z1801,(R Z2775 u50 50),Z3942⟩⟩,⟨⟨⟨Z247,Z4040,Z247,Z247⟩,(R u85 Z1169 85),Z2030,Z3302⟩,⟨⟨Z504,Z4121,Z504,Z504⟩,(R u92 (R u76 Z1434 76) 92),Z2340,Z3572⟩,⟨Z730,Z1609,Z2630,Z3820⟩,⟨Z971,(R Z1843 u44 44),(R u63 Z2814 63),Z3963⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3986,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u92 Z1026 92),(R u37 Z1908 37),Z2893⟩,⟨⟨Z353,Z4065,Z353,Z353⟩,Z1218,Z2060,Z3327⟩,⟨⟨(R u76 Z548 76),Z4154,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1511,(R u63 Z2399 63),Z3649⟩,⟨Z805,(R u101 (R u65 Z1703 65) 101),(R Z2669 u50 50),Z3875⟩⟩,⟨⟨⟨Z88,Z4008,Z88,Z88⟩,(R u21 Z1083 21),(R u37 Z1961 37),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u65 Z437 65),Z4083,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1277 121),(R (R Z2168 u110 110) u122 122),Z3446⟩,⟨Z645,Z1539,(R (R Z2456 u44 44) u64 64),Z3708⟩,⟨(R u21 (R u1 Z836 1) 21),Z1765,Z2690,Z3905⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4027,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1130 21),Z2009,Z3199⟩,⟨⟨(R u76 Z488 76),Z4107,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u92 Z1368 92),(R u37 Z2278 37),Z3517⟩,⟨Z696,(R u63 Z1562 63),(R (R u114 Z2588 114) u122 122),Z3763⟩,⟨(R u114 Z929 114),Z1811,(R u114 Z2792 114),Z3946⟩⟩,⟨⟨⟨Z289,Z4045,Z289,Z289⟩,Z1182,Z2043,Z3306⟩,⟨⟨Z525,Z4127,Z525,Z525⟩,(R u92 (R u76 Z1439 76) 92),Z2344,Z3578⟩,⟨Z771,(R (R Z1628 u28 28) u64 64),(R Z2642 u123 123),Z3825⟩,⟨Z982,(R Z1865 u108 108),Z2829,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3992,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1914 37),Z2907⟩,⟨⟨Z392,Z4069,Z392,Z392⟩,Z1223,(R u121 Z2100 121),Z3335⟩,⟨⟨Z557,Z4158,Z557,Z557⟩,Z1516,Z2413,Z3656⟩,⟨(R u76 Z809 76),Z1727,(R u114 Z2677 114),Z3883⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4012,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1103 85),(R u37 Z1972 37),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u65 Z447 65),Z4089,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1309 u25 25) u28 28),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3475⟩,⟨Z660,Z1543,(R (R Z2461 u44 44) u64 64),Z3721⟩,⟨(R u85 (R u65 Z873 65) 85),Z1785,(R u37 (R u21 Z2710 21) 37),Z3909⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4031,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u21 Z1144 21),Z2019,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z495,Z4111,Z495,Z495⟩,(R u92 Z1424 92),(R u101 Z2316 101),Z3524⟩,⟨Z709,(R u63 Z1571 63),(R (R u114 Z2593 114) u122 122),Z3789⟩,⟨Z944,Z1817,(R u114 Z2796 114),Z3951⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4050,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1191,Z2047,Z3310⟩,⟨⟨Z531,Z4131,Z531,Z531⟩,(R u21 Z1455 21),Z2353,Z3602⟩,⟨Z777,(R (R Z1632 u28 28) u64 64),Z2647,Z3830⟩,⟨Z989,(R Z1870 u108 108),Z2851,Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3978,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1010 u28 28),(R u101 Z1890 101),Z2862⟩,⟨⟨Z333,Z4055,Z333,Z333⟩,Z1200,Z2052,Z3317⟩,⟨⟨(R u76 Z541 76),Z4138,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u85 Z1490 85),Z2387,Z3617⟩,⟨Z791,(R u92 Z1650 92),Z2656,Z3860⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3997,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1066 85),(R u101 Z1937 101),(R u121 Z2939 121)⟩,⟨⟨Z404,Z4075,Z404,Z404⟩,Z1229,Z2117,Z3399⟩,⟨(R u92 (R u76 Z603 76) 92),Z1527,(R Z2429 u127 127),Z3665⟩,⟨(R u76 Z814 76),Z1753,Z2683,Z3897⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4019,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1108 85),(R u101 Z1988 101),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z465,Z4097,Z465,Z465⟩,(R Z1339 u122 122),Z2214,Z3505⟩,⟨Z674,Z1548,(R Z2485 u110 110),Z3746⟩,⟨(R Z906 u50 50),Z1798,(R u101 (R u85 Z2746 85) 101),Z3916⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4037,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1166 85),Z2026,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u76 Z500 76),Z4118,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u92 (R u76 Z1430 76) 92),Z2330,Z3566⟩,⟨(R Z722 u110 110),Z1596,(R (R Z2616 u49 49) u59 59),Z3810⟩,⟨Z962,(R Z1839 u44 44),Z2806,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3983,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1015 u28 28),(R u101 Z1898 101),(R Z2884 u64 64)⟩,⟨⟨Z344,Z4061,Z344,Z344⟩,Z1215,Z2056,Z3322⟩,⟨⟨(R u76 Z545 76),Z4150,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1503,(R u63 Z2392 63),Z3632⟩,⟨(R Z798 u12 12),(R u37 (R u1 Z1672 1) 37),Z2666,Z3864⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4003,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1078 21),Z1958,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z417 1),Z4080,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u121 Z1268 121),(R (R (R Z2164 u108 108) u110 110) u122 122),Z3424⟩,⟨Z618,Z1533,Z2435,Z3672⟩,⟨(R u76 Z820 76),(R u114 Z1757 114),(R u114 Z2687 114),Z3902⟩⟩,⟨⟨⟨Z151,Z4023,Z151,Z151⟩,(R u85 Z1112 85),(R u101 Z1998 101),Z3158⟩,⟨⟨(R Z480 u12 12),Z4103,(R Z480 u12 12),(R Z480 u12 12)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z2221 u108 108) u123 123),Z3512⟩,⟨Z687,Z1558,(R u114 Z2579 114),Z3760⟩,⟨(R u114 Z924 114),Z1808,(R Z2778 u50 50),Z3943⟩⟩,⟨⟨⟨Z284,Z4041,Z284,Z284⟩,(R u85 Z1170 85),Z2031,Z3303⟩,⟨⟨Z505,Z4122,Z505,Z505⟩,(R u92 (R u76 Z1436 76) 92),Z2341,Z3574⟩,⟨Z751,Z1614,Z2636,Z3821⟩,⟨Z972,(R Z1844 u44 44),(R u63 Z2815 63),Z3964⟩⟩⟩,⟨⟨⟨⟨Z35,Z3987,Z35,Z35⟩,(R u92 Z1033 92),(R u37 Z1910 37),Z2902⟩,⟨⟨Z371,Z4066,Z371,Z371⟩,Z1220,Z2061,Z3328⟩,⟨⟨Z550,Z4155,Z550,Z550⟩,Z1512,(R u63 Z2401 63),Z3652⟩,⟨Z806,(R u101 (R u65 Z1704 65) 101),(R u114 Z2674 114),Z3880⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4009,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1085 21),(R u37 Z1969 37),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨(R u65 Z440 65),Z4084,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1280 121),(R (R (R Z2169 u108 108) u110 110) u122 122),Z3458⟩,⟨Z647,Z1540,(R (R Z2458 u44 44) u64 64),Z3716⟩,⟨(R u21 (R u1 Z842 1) 21),Z1770,Z2691,Z3906⟩⟩,⟨⟨⟨Z173,Z4028,Z173,Z173⟩,(R u21 Z1131 21),Z2011,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R u76 Z489 76),Z4108,(R u76 Z489 76),(R u76 Z489 76)⟩,(R Z1393 u123 123),(R u37 Z2285 37),Z3519⟩,⟨Z700,(R u63 Z1563 63),(R (R u114 Z2589 114) u122 122),Z3764⟩,⟨Z930,Z1813,Z2793,Z3948⟩⟩,⟨⟨⟨Z290,Z4046,Z290,Z290⟩,Z1187,Z2044,Z3307⟩,⟨⟨Z528,Z4128,Z528,Z528⟩,(R u92 (R u76 Z1440 76) 92),Z2345,Z3579⟩,⟨Z772,(R (R Z1629 u28 28) u64 64),(R Z2644 u123 123),Z3826⟩,⟨Z983,(R Z1866 u108 108),Z2838,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3993,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1060 85),Z1931,Z2908⟩,⟨⟨Z400,Z4070,Z400,Z400⟩,Z1224,(R u121 Z2102 121),Z3337⟩,⟨⟨Z558,Z4159,Z558,Z558⟩,Z1517,Z2415,Z3658⟩,⟨(R u76 Z810 76),(R Z1737 u50 50),Z2678,Z3884⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4013,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1104 85),Z1983,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R u65 Z449 65),Z4090,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 Z1317 92),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3488⟩,⟨(R Z665 u69 69),Z1544,Z2470,Z3722⟩,⟨(R u85 (R u65 Z875 65) 85),Z1787,(R u37 (R u21 Z2716 21) 37),Z3911⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4032,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1156 85),Z2020,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R u76 Z496 76),Z4112,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u92 (R u76 Z1426 76) 92),(R u101 Z2317 101),Z3525⟩,⟨Z718,(R u63 Z1572 63),Z2594,Z3791⟩,⟨Z945,Z1818,(R u114 Z2797 114),Z3952⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4051,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1193,Z2048,(R Z3312 u127 127)⟩,⟨⟨Z532,Z4134,Z532,Z532⟩,(R (R Z1470 u25 25) u61 61),Z2354,Z3613⟩,⟨Z780,(R u92 Z1633 92),Z2652,Z3831⟩,⟨Z995,(R u37 Z1873 37),(R Z2853 u127 127),Z3972⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
