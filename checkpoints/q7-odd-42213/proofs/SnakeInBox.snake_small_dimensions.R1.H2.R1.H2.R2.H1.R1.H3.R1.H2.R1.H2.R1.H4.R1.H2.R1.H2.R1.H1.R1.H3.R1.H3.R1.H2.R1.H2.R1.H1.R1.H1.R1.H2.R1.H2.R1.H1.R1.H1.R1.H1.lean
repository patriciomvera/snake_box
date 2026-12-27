import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2613616 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244349) (lf 57349) (lf 57349)) (node (lf 18144022437905) (lf 126458199326806) (lf 18144022437905) (lf 18144022437905)) (lf 34638576148511) (lf 14967070879)) (node (node (lf 110512261111943) (lf 3408231) (lf 110512261111943) (lf 110512261111943)) (lf 127004935774343) (lf 47833655336967) (lf 1117020816129196200)) (node (node (lf 29138736029715) (lf 10201423896) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 15906480325) (lf 8121147447)) (node (node (lf 88520954929301) (lf 12080144436) (lf 88520954929301) (lf 88520954929301)) (lf 11437512784544503578662) (lf 12618104422856248672326) (lf 3457297))) (node (node (node (lf 4630618117) (lf 3211591) (lf 4630618117) (lf 4630618117)) (node (lf 10805829777) (lf 16913358972) (lf 10805829777) (lf 10805829777)) (lf 12819292335) (lf 15906660517)) (node (node (lf 9887797121271134789636) (lf 3375481) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 128104984289445) (lf 8486466154191170060422) (lf 1135037413930401964)) (node (node (lf 117108257235091) (lf 126454307012636) (lf 117108257235091) (lf 117108257235091)) (lf 35737416572945) (lf 13893165199) (lf 16980599003)) (node (node (lf 102815008792731) (lf 126456051843126) (lf 102815008792731) (lf 102815008792731)) (lf 16845873339) (lf 14564384969) (lf 3293467))) (node (node (node (lf 2617319431) (lf 3490127) (lf 2617319431) (lf 2617319431)) (lf 1351717) (lf 869299194305052832) (lf 108203214782563847118569510)) (node (node (lf 96216999387271) (lf 3383707) (lf 96216999387271) (lf 96216999387271)) (lf 128655344124076) (lf 119311039013061) (lf 7584161841)) (node (node (lf 7822230220957885309074) (lf 10604118046) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 3959857203) (lf 941365585509941392) (lf 139105000063164)) (node (node (lf 85837127663781805736280084) (lf 138551351017536) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33538661785629) (lf 8255152219) (lf 3211559))) (node (node (node (lf 40133852209159) (lf 3244381) (lf 40133852209159) (lf 40133852209159)) (lf 1368103) (lf 11953832472922519257092) (lf 66527500754985)) (node (node (lf 7674638256168252833928) (lf 9664593936) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12684992653) (lf 1695949) (lf 111830139851395718072385586)) (node (node (lf 100615985488007) (lf 98967321215016) (lf 100615985488007) (lf 100615985488007)) (lf 11363716799950764785684) (lf 12544308438262509879364) (lf 3195139)) (node (node (lf 52231030448159) (lf 16913031292) (lf 52231030448159) (lf 52231030448159)) (lf 139101174472877) (lf 12839352759550854397980) (lf 3522863)))) (node (node (node (node (lf 9518817198302440767492) (lf 3350935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 35736342732825) (lf 136353804124246) (lf 35736342732825) (lf 35736342732825)) (lf 106115691405471) (lf 14967054545)) (node (node (lf 92919001325701) (lf 3244397) (lf 92919001325701) (lf 92919001325701)) (lf 819750800968704134) (lf 98531217785703672605851654) (lf 1007723)) (node (node (lf 15944596496389) (lf 138548666662936) (lf 15944596496389) (lf 15944596496389)) (lf 16040583343) (lf 1695823) (lf 2039929)) (node (node (lf 720660063086346376) (lf 117659824472116) (lf 720660063086346376) (lf 720660063086346376)) (lf 104465887019158) (lf 1540295950055694406) (lf 3473683))) (node (node (node (lf 9463472261) (lf 3342663) (lf 9463472261) (lf 9463472261)) (lf 10805813401) (lf 1581121) (lf 15906414757)) (node (node (lf 112710479126669) (lf 3506553) (lf 112710479126669) (lf 112710479126669)) (lf 1044928033423917192) (lf 57729259987013) (lf 13503521126143666798638)) (node (node (lf 86321931657349) (lf 138548935098396) (lf 86321931657349) (lf 86321931657349)) (lf 91882494649641645491191824) (lf 1712209) (lf 2072701)) (node (node (lf 120409073885339) (lf 136351656640566) (lf 120409073885339) (lf 120409073885339)) (lf 16845856923) (lf 119311441666201) (lf 3490077))) (node (node (node (lf 10134560903) (lf 3424597) (lf 10134560903) (lf 10134560903)) (lf 10773132750418740527108) (lf 565315) (lf 128108608413863)) (node (node (lf 96217938911367) (lf 86871082516496) (lf 96217938911367) (lf 96217938911367)) (lf 7315267629) (lf 8560262142083443769540) (lf 958563)) (node (node (lf 87421443301523) (lf 12080021539) (lf 87421443301523) (lf 87421443301523)) (lf 92484965266054652776169490) (lf 5704933395) (lf 16779165918)) (node (node (lf 88521223397525) (lf 14228676692) (lf 88521223397525) (lf 88521223397525)) (lf 95509714830349899919687708) (lf 6376087579) (lf 3326247))) (node (node (node (lf 40134925950981) (lf 3244383) (lf 40134925950981) (lf 40134925950981)) (lf 56628540153895) (lf 14295834821) (lf 62129453998121)) (node (node (lf 10134659219) (lf 86871619387416) (lf 10134659219) (lf 10134659219)) (lf 1433647) (lf 1794255) (lf 1859795)) (node (node (lf 6715326495144419672198) (lf 13087604776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103915996881045) (lf 102762974726246480931749908) (lf 3293443)) (node (node (lf 88521357615255) (lf 13422649416) (lf 88521357615255) (lf 88521357615255)) (lf 139100905971869) (lf 52232641437727) (lf 3375413)))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 1204359) (lf 1204359)) (node (lf 88521357631641) (lf 15435956326) (lf 88521357631641) (lf 88521357631641)) (lf 12953575607) (lf 122060287901856)) (node (node (lf 110512261177481) (lf 3285391) (lf 110512261177481) (lf 110512261177481)) (lf 22542605918217) (lf 127008023060679) (lf 1941613)) (node (node (lf 46730922074117) (lf 98966515908636) (lf 46730922074117) (lf 46730922074117)) (lf 35737416622121) (lf 6375989263) (lf 2040024)) (node (node (lf 972865490711117960) (lf 136351522422836) (lf 972865490711117960) (lf 972865490711117960)) (lf 4228358203) (lf 999917878962176150) (lf 3195157))) (node (node (node (lf 10000375941) (lf 3490121) (lf 10000375941) (lf 10000375941)) (lf 10805780625) (lf 11806208975238779502624) (lf 129757540286628)) (node (node (lf 112711552966797) (lf 3277179) (lf 112711552966797) (lf 112711552966797)) (lf 483373) (lf 12101532530700077023300) (lf 131407143362735)) (node (node (lf 117108257235077) (lf 105563719991326) (lf 117108257235077) (lf 117108257235077)) (lf 106114751766697) (lf 12396716465226540220432) (lf 8389501021)) (node (node (lf 981886983952629915) (lf 109964048269376) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738222026781) (lf 14564368537) (lf 3178785))) (node (node (node (lf 11208351879) (lf 3359063) (lf 11208351879) (lf 11208351879)) (lf 99517145063557) (lf 1614019) (lf 1044962122311188646)) (node (node (lf 26940249612297) (lf 100065222246416) (lf 26940249612297) (lf 26940249612297)) (lf 7315234829) (lf 8560262142083443769480) (lf 974931)) (node (node (lf 100615985504407) (lf 13422362659) (lf 100615985504407) (lf 100615985504407)) (lf 12550856883) (lf 14698586323) (lf 137454927200446)) (node (node (lf 103914654638229) (lf 15436636262) (lf 103914654638229) (lf 103914654638229)) (lf 139101174472891) (lf 14698569883) (lf 3506473))) (node (node (node (lf 40134926082057) (lf 3342687) (lf 40134926082057) (lf 40134926082057)) (lf 88858040197222780681601030) (lf 117111747289221) (lf 15638257833)) (node (node (lf 10403111059) (lf 100065759117336) (lf 10403111059) (lf 10403111059)) (lf 4228243495) (lf 5436448837) (lf 8389599349)) (node (node (lf 1253401) (lf 126455112319016) (lf 1253401) (lf 1253401)) (lf 846776247694688404) (lf 119311307415701) (lf 3514795)) (node (node (lf 8191210140627843104918) (lf 138551887888456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9298023808194401697948) (lf 14967070879) (lf 3506485)))) (node (node (node (node (lf 1089541) (lf 3260741) (lf 1089541) (lf 1089541)) (node (lf 88521357598865) (lf 1925232) (lf 88521357598865) (lf 88521357598865)) (lf 105015911309471) (lf 14497218720)) (node (node (lf 24740957921293) (lf 3359091) (lf 24740957921293) (lf 24740957921293)) (lf 10920940892388331929636) (lf 118211393151111) (lf 16980484301)) (node (node (lf 46732801122309) (lf 13087506460) (lf 46732801122309) (lf 46732801122309)) (lf 26941055115281) (lf 16040730831) (lf 8389615675)) (node (node (lf 50029859676187) (lf 13087719478) (lf 50029859676187) (lf 50029859676187)) (lf 8254906427) (lf 14564384981) (lf 3408153))) (node (node (node (lf 13221666949) (lf 3244363) (lf 13221666949) (lf 13221666949)) (lf 303139) (lf 106115557105825) (lf 56631493189671)) (node (node (lf 17043571204103) (lf 3391869) (lf 17043571204103) (lf 17043571204103)) (lf 10994736881380318609442) (lf 12101532530700077006856) (lf 7584211025)) (node (node (lf 117110136348821) (lf 116558836432926) (lf 117110136348821) (lf 117110136348821)) (lf 864788446912512144) (lf 14027432137) (lf 139105067180221)) (node (node (lf 33537051025429) (lf 12885778496) (lf 33537051025429) (lf 33537051025429)) (lf 35738221977645) (lf 16711884953) (lf 3227941))) (node (node (node (lf 13356032135) (lf 3539287) (lf 13356032135) (lf 13356032135)) (lf 12148121765) (lf 1613893) (lf 66528037642343)) (node (node (lf 6493974569610265067656) (lf 116557896908816) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906250925) (lf 745551) (lf 1007667)) (node (node (lf 118209782161559) (lf 1925155) (lf 118209782161559) (lf 118209782161559)) (lf 1482805) (lf 14698569875) (lf 8121098305)) (node (node (lf 846764701413228684) (lf 1597552) (lf 846764701413228684) (lf 846764701413228684)) (lf 106115557138605) (lf 51133398294557) (lf 3244331))) (node (node (node (lf 92918464454791) (lf 3228003) (lf 92918464454791) (lf 92918464454791)) (lf 96218610196615) (lf 1630279) (lf 16712016073)) (node (node (lf 14161240211) (lf 109961363914776) (lf 14161240211) (lf 14161240211)) (lf 11879702695) (lf 5167947789) (lf 8389566517)) (node (node (lf 153933775577108) (lf 136350717116456) (lf 153933775577108) (lf 153933775577108)) (lf 11437512784544503578662) (lf 117112082825364) (lf 3211529)) (node (node (lf 1318945) (lf 15772319828) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 1827023) (lf 3473719))))) (node (node (node (node (node (lf 155653) (lf 3277117) (lf 155653) (lf 155653)) (node (lf 35736342749209) (lf 14362173526) (lf 35736342749209) (lf 35736342749209)) (lf 34638307647519) (lf 14967038159)) (node (node (lf 84122371432581) (lf 3457383) (lf 84122371432581) (lf 84122371432581)) (lf 100617059360903) (lf 56629748359175) (lf 893035)) (node (node (lf 46730922074131) (lf 15771828248) (lf 46730922074131) (lf 46730922074131)) (lf 11745419407) (lf 13758931085) (lf 7986798679)) (node (node (lf 119307280507029) (lf 13087703092) (lf 119307280507029) (lf 119307280507029)) (lf 105015642841239) (lf 1540282755446358086) (lf 3522833))) (node (node (node (lf 2483200005) (lf 3227975) (lf 2483200005) (lf 2483200005)) (node (lf 12953329823) (lf 16643981424) (lf 12953329823) (lf 12953329823)) (lf 12819292319) (lf 15906709701)) (node (node (lf 86321394720901) (lf 3408249) (lf 86321394720901) (lf 86321394720901)) (lf 792726454291169416) (lf 8486466157489704943750) (lf 1957999)) (node (node (lf 99516339626131) (lf 10469859356) (lf 99516339626131) (lf 99516339626131)) (lf 62126769446953) (lf 16040845519) (lf 16980598971)) (node (node (lf 120407194837147) (lf 12214689846) (lf 120407194837147) (lf 120407194837147)) (lf 12819325083) (lf 16711885015) (lf 3326235))) (node (node (node (lf 4764803079) (lf 3178833) (lf 4764803079) (lf 4764803079)) (lf 29140078370853) (lf 106115624206496) (lf 108203214782563297027211302)) (node (node (lf 113809185431687) (lf 3211649) (lf 113809185431687) (lf 113809185431687)) (lf 1417261) (lf 128107132035269) (lf 7583965233)) (node (node (lf 7822230218758660702340) (lf 136350046027806) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3557187603) (lf 1728595) (lf 16980476092)) (node (node (lf 85837127663781805736280076) (lf 13422362691) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68723570810925) (lf 6241869851) (lf 3227943))) (node (node (node (lf 40134925950983) (lf 3277149) (lf 40134925950983) (lf 40134925950983)) (lf 30239724216359) (lf 11953868503918561476612) (lf 57731273269289)) (node (node (lf 1204243) (lf 136349106503696) (lf 1204243) (lf 1204243)) (lf 15906349229) (lf 1679555) (lf 2056419)) (node (node (lf 118208171532423) (lf 100066832859176) (lf 118208171532423) (lf 118208171532423)) (lf 11363716796102272647188) (lf 12544200348022960848916) (lf 3227907)) (node (node (lf 52231030431771) (lf 116561655005256) (lf 52231030431771) (lf 52231030431771)) (lf 139101174472861) (lf 12839492372788972978204) (lf 3178801)))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 1106053) (lf 1106053)) (node (lf 35736342700049) (lf 138552827412566) (lf 35736342700049) (lf 35736342700049)) (lf 12953575611) (lf 14967054497)) (node (node (lf 110511187370117) (lf 3211631) (lf 110511187370117) (lf 110511187370117)) (lf 1035923583082487942) (lf 118211393167559) (lf 1941739)) (node (node (lf 29139004497941) (lf 86871887822876) (lf 29139004497941) (lf 29139004497941)) (lf 16040452239) (lf 6376005711) (lf 1693419988264583272)) (node (node (lf 972865490711134356) (lf 126455917625396) (lf 972865490711134356) (lf 972865490711134356)) (lf 100617260679318) (lf 12618104422856248672326) (lf 3490067))) (node (node (node (lf 10000343173) (lf 3375433) (lf 10000343173) (lf 10000343173)) (lf 106113677893777) (lf 35738356260897) (lf 129757943185604)) (node (node (lf 112711552868493) (lf 3539321) (lf 112711552868493) (lf 112711552868493)) (lf 1044931881915957384) (lf 40136939708425) (lf 13503516619794991923246)) (node (node (lf 99516339658901) (lf 92369580261406) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783081) (lf 62127843434569) (lf 8389615709)) (node (node (lf 120409073901723) (lf 138550679928886) (lf 120409073901723) (lf 120409073901723)) (lf 9224227824150620029082) (lf 136903762043033) (lf 3522845))) (node (node (node (lf 11208302727) (lf 3473749) (lf 11208302727) (lf 11208302727)) (lf 99517413531813) (lf 581699) (lf 131407143297191)) (node (node (lf 927837190414786694) (lf 9663963152) (lf 927837190414786694) (lf 927837190414786694)) (lf 4094009381) (lf 7969930299079227113608) (lf 958547)) (node (node (lf 100615582834835) (lf 12214255651) (lf 100615582834835) (lf 100615582834835)) (lf 12282405043) (lf 6107619411) (lf 16779165886)) (node (node (lf 103914654638235) (lf 14362001475) (lf 103914654638235) (lf 103914654638235)) (lf 95509714830349899919622172) (lf 104576584825608357357961242) (lf 3375401))) (node (node (node (lf 22541666230281) (lf 3277151) (lf 22541666230281) (lf 22541666230281)) (lf 56627600613383) (lf 117111478853765) (lf 66527500509225)) (node (node (lf 10403094675) (lf 10200834072) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 1794243) (lf 1859763)) (node (node (lf 7895918115861830975622) (lf 109962437656616) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103366241173668) (lf 12544308438262509764628) (lf 3326211)) (node (node (lf 105014166282391) (lf 15772221512) (lf 105014166282391) (lf 105014166282391)) (lf 139100905906333) (lf 1576312102422429726) (lf 3391797)))) (node (node (node (node (lf 1597575) (lf 3522881) (lf 1597575) (lf 1597575)) (node (lf 88521357631633) (lf 136354877866086) (lf 88521357631633) (lf 88521357631633)) (lf 106115691307167) (lf 14899937440)) (node (node (lf 110512261243017) (lf 3342703) (lf 110512261243017) (lf 110512261243017)) (lf 57727112241161) (lf 118210990497927) (lf 68727060930637)) (node (node (lf 46732801155093) (lf 100066027552796) (lf 46732801155093) (lf 46732801155093)) (lf 26941189333009) (lf 100949364644900102929432590) (lf 16712007896)) (node (node (lf 1269787) (lf 138550545711156) (lf 1269787) (lf 1269787)) (lf 4094124083) (lf 972895731106496662) (lf 3227925))) (node (node (node (lf 11074117765) (lf 3539273) (lf 11074117765) (lf 11074117765)) (lf 12953329817) (lf 106115691421873) (lf 129757942939812)) (node (node (lf 774704907479523460) (lf 3309947) (lf 774704907479523460) (lf 774704907479523460)) (lf 876589) (lf 12101424440460528091144) (lf 16040714415)) (node (node (lf 117110136316053) (lf 10603749406) (lf 117110136316053) (lf 117110136316053)) (lf 106114751766673) (lf 14027448521) (lf 8389500989)) (node (node (lf 981886983818403986) (lf 116561118134336) (lf 981886983818403986) (lf 981886983818403986)) (lf 33539064504349) (lf 119311307448473) (lf 3211553))) (node (node (node (lf 13355835527) (lf 3408215) (lf 13355835527) (lf 13355835527)) (lf 12148088997) (lf 1630403) (lf 1071984270166769830)) (node (node (lf 82209907429028706310520840) (lf 105562780467216) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 90673421238059478307602444) (lf 8560262142083443753096) (lf 974899)) (node (node (lf 118208171548823) (lf 14227767331) (lf 118208171548823) (lf 118208171548823)) (lf 12282388627) (lf 14295916691) (lf 8389599345)) (node (node (lf 6936696433977169445004) (lf 876611) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103916399665309) (lf 16846119067) (lf 3522857))) (node (node (node (lf 79790579942186610048679940) (lf 3514795) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 88859811084653856798556166) (lf 13758931077) (lf 136904835915977)) (node (node (lf 12013723795) (lf 105563317338136) (lf 12013723795) (lf 12013723795)) (lf 7449468967) (lf 6241787981) (lf 8121131093)) (node (node (lf 18143619751945) (lf 11275165736) (lf 18143619751945) (lf 18143619751945)) (lf 103366241058964) (lf 118761551708356) (lf 3547567)) (node (node (lf 8191210140627843104910) (lf 117661971955796) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 9298023808194401632412) (lf 14967038159) (lf 3522869)))) (node (node (node (node (lf 1409359877) (lf 3293509) (lf 1409359877) (lf 1409359877)) (node (lf 106113677910169) (lf 16643981419) (lf 106113677910169) (lf 106113677910169)) (lf 12819325111) (lf 1859683)) (node (node (lf 42333143965709) (lf 3391859) (lf 42333143965709) (lf 42333143965709)) (lf 10920940888539839889416) (lf 127008023044231) (lf 16980484269)) (node (node (lf 83417800140907063963435012) (lf 109961632350236) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 62125695672361) (lf 14027448463) (lf 8255135803)) (node (node (lf 50031738740763) (lf 109963377180726) (lf 50031738740763) (lf 50031738740763)) (lf 3959840795) (lf 119311441764553) (lf 3473689))) (node (node (node (lf 13221798021) (lf 3260747) (lf 13221798021) (lf 13221798021)) (lf 319523) (lf 869299194305052832) (lf 108203214782563847118798918)) (node (node (lf 43432789811215) (lf 3416479) (lf 43432789811215) (lf 43432789811215)) (lf 1433773) (lf 119310502125765) (lf 7584210993)) (node (node (lf 117110136283269) (lf 117658348077086) (lf 117110136283269) (lf 117110136283269)) (lf 864788446778294416) (lf 114912724066449) (lf 16980590828)) (node (node (lf 51131384569883) (lf 15772155968) (lf 51131384569883) (lf 51131384569883)) (lf 35738221977629) (lf 9150562459341049888920) (lf 3260709))) (node (node (node (lf 7305658333200028598407) (lf 3359067) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11611185285) (lf 46734412161093) (lf 62129454243913)) (node (node (lf 7674566190327676371080) (lf 117657408552976) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12684992677) (lf 745539) (lf 811091)) (node (node (lf 100615985488019) (lf 917539) (lf 100615985488019) (lf 100615985488019)) (lf 33538661720085) (lf 8043744303020015894674) (lf 211114555015232)) (node (node (lf 846764701413179532) (lf 16643981379) (lf 846764701413179532) (lf 846764701413179532)) (lf 106115557138589) (lf 68725718556749) (lf 3260715))) (node (node (node (lf 110510650499207) (lf 3309923) (lf 110510650499207) (lf 110510650499207)) (lf 127005338443943) (lf 47834058006599) (lf 16712016041)) (node (node (lf 7748434236364146507923) (lf 116558433779736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819243183) (lf 14027432133) (lf 7852433461)) (node (node (lf 153933305774088) (lf 138549740404776) (lf 153933305774088) (lf 153933305774088)) (lf 1396180759832092722) (lf 118761551593620) (lf 3178765)) (node (node (lf 18144022470681) (lf 14227996756) (lf 18144022470681) (lf 18144022470681)) (lf 35738356244535) (lf 14966972575) (lf 3506487))))) (node (node (node (node (node (lf 548869) (lf 3277119) (lf 548869) (lf 548869)) (node (lf 35736342749201) (lf 15772336214) (lf 35736342749201) (lf 35736342749201)) (lf 11732417495893935505438) (lf 14967038111)) (node (node (lf 92918464454789) (lf 3506535) (lf 92918464454789) (lf 92918464454789)) (lf 127005875364007) (lf 56630687948871) (lf 909419)) (node (node (lf 46731190509587) (lf 10201464856) (lf 46731190509587) (lf 46731190509587)) (lf 16040452263) (lf 15906480269) (lf 7986798647)) (node (node (lf 119307280507017) (lf 109963242962996) (lf 119307280507017) (lf 119307280507017)) (lf 105015642742935) (lf 1540295950055694418) (lf 3358995))) (node (node (node (lf 4630683653) (lf 3260743) (lf 4630683653) (lf 4630683653)) (node (lf 88521223381137) (lf 16912449648) (lf 88521223381137) (lf 88521223381137)) (lf 12819226783) (lf 15906709669)) (node (node (lf 112709673787525) (lf 3449251) (lf 112709673787525) (lf 112709673787525)) (lf 1044931881915957412) (lf 1646665) (lf 62129856897103)) (node (node (lf 117108525670547) (lf 10469900316) (lf 117108525670547) (lf 117108525670547)) (lf 62125695639569) (lf 16040714383) (lf 2056411)) (node (node (lf 102814874558611) (lf 15772074038) (lf 102814874558611) (lf 102814874558611)) (lf 16845889723) (lf 14564384921) (lf 3375389))) (node (node (node (lf 4765048839) (lf 3375445) (lf 4765048839) (lf 4765048839)) (lf 29139809902597) (lf 106115489988768) (lf 131407277777095)) (node (node (lf 96217938927759) (lf 83572547584016) (lf 96217938927759) (lf 96217938927759)) (lf 3288703013) (lf 128107132035209) (lf 111225344864161882050265136)) (node (node (lf 7822230220957683957892) (lf 138549069316126) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959873587) (lf 5839167571) (lf 16846282943)) (node (node (lf 85837127663780156267462668) (lf 13423370312) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 68723570810909) (lf 6376087635) (lf 3260711))) (node (node (node (lf 22541666164741) (lf 3342685) (lf 22541666164741) (lf 22541666164741)) (lf 56628003282983) (lf 117111747322053) (lf 66528037642313)) (node (node (lf 3422724115) (lf 138548129792016) (lf 3422724115) (lf 3422724115)) (lf 15906218125) (lf 1794253) (lf 2056403)) (node (node (lf 118209782210711) (lf 105564391079976) (lf 118209782210711) (lf 118209782210711)) (lf 93091568025196665124454420) (lf 12544308438262509879316) (lf 3252619)) (node (node (lf 52231030431759) (lf 117661166649416) (lf 52231030431759) (lf 52231030431759)) (lf 103915996946589) (lf 1826911) (lf 3277107)))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 1204357) (lf 1204357)) (node (lf 10625612834976808796184) (lf 15435915366) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 106115691372719) (lf 14564335777)) (node (node (lf 110512261111941) (lf 3244399) (lf 110512261111941) (lf 110512261111941)) (lf 1035927981531652230) (lf 127007486189767) (lf 1958123)) (node (node (lf 46731190542357) (lf 10469269532) (lf 46731190542357) (lf 46731190542357)) (lf 8781505959783715618958) (lf 6375989319) (lf 16712007896)) (node (node (lf 972861642219094152) (lf 12080472116) (lf 972861642219094152) (lf 972861642219094152)) (lf 104465886920854) (lf 118211661586583) (lf 3522835))) (node (node (node (lf 11074084997) (lf 3408201) (lf 11074084997) (lf 11074084997)) (lf 10805813393) (lf 4362592317) (lf 129757943185572)) (node (node (lf 112710479093893) (lf 3187075) (lf 112710479093893) (lf 112710479093893)) (lf 1044931881915941000) (lf 57729259986953) (lf 16040911055)) (node (node (lf 117108525703317) (lf 98966650126366) (lf 117108525703317) (lf 117108525703317)) (lf 97318524493969) (lf 62127843418185) (lf 8389615677)) (node (node (lf 837756402579759250) (lf 12885450816) (lf 837756402579759250) (lf 837756402579759250)) (lf 1548349) (lf 14564368585) (lf 3490079))) (node (node (node (lf 13355786375) (lf 3490133) (lf 13355786375) (lf 13355786375)) (lf 95119098552453) (lf 680003) (lf 1071984270166999238)) (node (node (lf 927837191354310790) (lf 92368640737296) (lf 927837191354310790) (lf 927837191354310790)) (lf 3020201997) (lf 8560226109437932765320) (lf 958515)) (node (node (lf 118207768879251) (lf 12885426211) (lf 118207768879251) (lf 118207768879251)) (lf 12550840499) (lf 5839151123) (lf 16779034814)) (node (node (lf 103914386186381) (lf 14362894422) (lf 103914386186381) (lf 103914386186381)) (lf 106115557187765) (lf 14967070931) (lf 3408169))) (node (node (node (lf 40133852274697) (lf 3293535) (lf 40133852274697) (lf 40133852274697)) (lf 56628540203047) (lf 13490495621) (lf 16712016103)) (node (node (lf 12013707411) (lf 92369177608216) (lf 12013707411) (lf 12013707411)) (lf 4228259887) (lf 1053962173398220994) (lf 1728691)) (node (node (lf 7896026202252887867526) (lf 116559507521576) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 103366241173652) (lf 119311307530389) (lf 3350935)) (node (node (lf 87421577519247) (lf 13422690376) (lf 87421577519247) (lf 87421577519247)) (lf 7084401006900703232156) (lf 14967070935) (lf 3424565)))) (node (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 106113677910173) (lf 138553901154406) (lf 106113677910173) (lf 106113677910173)) (lf 12953575599) (lf 14899871904)) (node (node (lf 7379382255801213173892) (lf 3457393) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 26940786647049) (lf 127007083520135) (lf 68727060930605)) (node (node (lf 46731190509573) (lf 105563585773596) (lf 46731190509573) (lf 46731190509573)) (lf 62125695688745) (lf 14027448519) (lf 2056315)) (node (node (lf 17044376608787) (lf 105565330604086) (lf 17044376608787) (lf 17044376608787)) (lf 8254890043) (lf 999917878962077846) (lf 3293461))) (node (node (node (lf 13221601413) (lf 3162443) (lf 13221601413) (lf 13221601413)) (lf 12953329809) (lf 106115691421857) (lf 1892455)) (node (node (lf 918828891648401540) (lf 3342715) (lf 918828891648401540) (lf 918828891648401540)) (lf 876591) (lf 12101532526851584983048) (lf 1076488969238724782)) (node (node (lf 99516339626117) (lf 13087522846) (lf 99516339626117) (lf 99516339626117)) (lf 106114751733905) (lf 114912858284177) (lf 8389369917)) (node (node (lf 981886983952621714) (lf 117660629778496) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723570860085) (lf 16711885001) (lf 3178789))) (node (node (node (lf 11208417415) (lf 3473751) (lf 11208417415) (lf 11208417415)) (lf 11342749829) (lf 1728707) (lf 1071983720075411622)) (node (node (lf 82209907429036952849072140) (lf 13087408144) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11879686309) (lf 647245) (lf 1007715)) (node (node (lf 100615582834823) (lf 14362001443) (lf 100615582834823) (lf 100615582834823)) (lf 12550824083) (lf 14698602707) (lf 8389599297)) (node (node (lf 720662262378037388) (lf 1925187) (lf 720662262378037388) (lf 720662262378037388)) (lf 139100906021045) (lf 1126021967331868826) (lf 3162411))) (node (node (node (lf 79791760533807327459983364) (lf 3162467) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 88859811120685952352403462) (lf 14295801989) (lf 136904835915945)) (node (node (lf 14161207443) (lf 10201096216) (lf 14161207443) (lf 14161207443)) (lf 7449600047) (lf 6241755205) (lf 8121131061)) (node (node (lf 1261025489527668744) (lf 15771959336) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1499191) (lf 118761551708308) (lf 3383707)) (node (node (lf 8191210140627843072142) (lf 126458065109076) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 9298010295745849426076) (lf 1827031) (lf 3359031)))) (node (node (node (node (lf 2483101701) (lf 3342661) (lf 2483101701) (lf 2483101701)) (node (lf 10805829785) (lf 16644923512) (lf 10805829785) (lf 10805829785)) (lf 12819325087) (lf 13060772241828601151522)) (node (node (lf 24740957888517) (lf 3506547) (lf 24740957888517) (lf 24740957888517)) (lf 10920940892388331929608) (lf 7896134315035445444742) (lf 15906480301)) (node (node (lf 86321931657363) (lf 116558702215196) (lf 86321931657363) (lf 86321931657363)) (lf 35737416605713) (lf 14966972615) (lf 13946297033705294348346)) (node (node (lf 10404369013426501156891) (lf 116560447045686) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12819341499) (lf 136903762043093) (lf 3490073))) (node (node (node (lf 7231862348606289805445) (lf 3293515) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 417827) (lf 106115624304816) (lf 108203214782563847118798886)) (node (node (lf 9961593105864873598982) (lf 3441021) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1532077) (lf 114912455614601) (lf 7584194665)) (node (node (lf 6641530511650192507012) (lf 126454441230366) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1466419) (lf 14027432081) (lf 139105000063164)) (node (node (lf 51131384602653) (lf 12885819456) (lf 51131384602653) (lf 51131384602653)) (lf 68723839311925) (lf 1794139) (lf 3309861))) (node (node (node (lf 1122313) (lf 3391835) (lf 1122313) (lf 1122313)) (lf 12148056197) (lf 46734143692805) (lf 62129454243881)) (node (node (lf 7674638256168252850316) (lf 126453501706256) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11611185293) (lf 876635) (lf 811059)) (node (node (lf 118208171532435) (lf 16643981347) (lf 118208171532435) (lf 118208171532435)) (lf 11363464594523139899412) (lf 1744981) (lf 3162371)) (node (node (lf 1302559) (lf 16644595832) (lf 1302559) (lf 1302559)) (lf 139101174472885) (lf 51132995575837) (lf 3309867))) (node (node (node (lf 92919001325703) (lf 3342691) (lf 92919001325703) (lf 92919001325703)) (lf 100616656707719) (lf 56630151028807) (lf 15638012073)) (node (node (lf 1220629) (lf 117657945423896) (lf 1220629) (lf 1220629)) (lf 11879702671) (lf 15906513101) (lf 8121147495)) (node (node (lf 153933775577096) (lf 100067638165556) (lf 153933775577096) (lf 153933775577096)) (lf 1396180759362289702) (lf 1761367) (lf 3244301)) (node (node (lf 18144022470673) (lf 136353669906516) (lf 18144022470673) (lf 18144022470673)) (lf 35738356211759) (lf 1826975) (lf 3522871))))) (node (node (node (node (node (lf 155655) (lf 3326271) (lf 155655) (lf 155655)) (node (lf 18143888220177) (lf 14362214486) (lf 18143888220177) (lf 18143888220177)) (lf 106115691405495) (lf 14966972575)) (node (node (lf 110510650499205) (lf 3539303) (lf 110510650499205) (lf 110510650499205)) (lf 127005875298439) (lf 56630687883271) (lf 876643)) (node (node (lf 46732801122323) (lf 136349643374616) (lf 46732801122323) (lf 46732801122323)) (lf 12819226767) (lf 1062963875027648652) (lf 7986667575)) (node (node (lf 88520954912905) (lf 116560312827956) (lf 88520954912905) (lf 88520954912905)) (lf 104465887019174) (lf 1540295949585891398) (lf 3391763))) (node (node (node (lf 4630814725) (lf 3293511) (lf 4630814725) (lf 4630814725)) (node (lf 106113677893785) (lf 138555109113976) (lf 106113677893785) (lf 106113677893785)) (lf 7084410014100092207262) (lf 15637979301)) (node (node (lf 95118293082253) (lf 3473785) (lf 95118293082253) (lf 95118293082253)) (lf 8560081976655523119240) (lf 44535120453701) (lf 62129856897071)) (node (node (lf 117110136283283) (lf 136349911810076) (lf 117110136283283) (lf 117110136283283)) (lf 62126769446929) (lf 8781650092566125265038) (lf 2056379)) (node (node (lf 120407060603027) (lf 12214730806) (lf 120407060603027) (lf 120407060603027)) (lf 12550824091) (lf 136903762043081) (lf 3391773))) (node (node (node (lf 9597689991) (lf 3391829) (lf 9597689991) (lf 9597689991)) (lf 10773096719422698307588) (lf 1597507) (lf 131407277777063)) (node (node (lf 113810124972175) (lf 85771570872336) (lf 113810124972175) (lf 113810124972175)) (lf 4094042157) (lf 128107668906121) (lf 974965)) (node (node (lf 7822230220957885309060) (lf 11274616867) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3691405331) (lf 6107603027) (lf 16040845503)) (node (node (lf 85837127663781805736230924) (lf 14227767363) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570745373) (lf 8255168603) (lf 3309863))) (node (node (node (lf 40133852209157) (lf 3211615) (lf 40133852209157) (lf 40133852209157)) (lf 30239321546759) (lf 13758963909) (lf 66528037642281)) (node (node (lf 10109185075051814354963) (lf 85772107743256) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 8707709976289488437388) (lf 1695939) (lf 2056371)) (node (node (lf 118209782145159) (lf 11274838056) (lf 118209782145159) (lf 118209782145159)) (lf 11363716799950764670996) (lf 12544308434414017740820) (lf 3260675)) (node (node (lf 10551960982613844549658) (lf 126457259802696) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 139100905971885) (lf 52232909938719) (lf 3309875)))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 1597573) (lf 1597573)) (node (lf 10625612834976808796176) (lf 15772467302) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 106115691372703) (lf 14899937488)) (node (node (lf 92919001391241) (lf 3260783) (lf 92919001391241) (lf 92919001391241)) (lf 1384489) (lf 113812943986823) (lf 2056427)) (node (node (lf 29138736029701) (lf 92369446043676) (lf 29138736029701) (lf 29138736029701)) (lf 1450033) (lf 7449862223) (lf 2040040)) (node (node (lf 972865490711134344) (lf 12080513076) (lf 972865490711134344) (lf 972865490711134344)) (lf 855784546461073558) (lf 999917878962176198) (lf 3178773))) (node (node (node (lf 13221568645) (lf 3457353) (lf 13221568645) (lf 13221568645)) (lf 12953329821) (lf 4362477601) (lf 127558517031076)) (node (node (lf 112711552835717) (lf 3219847) (lf 112711552835717) (lf 112711552835717)) (lf 385069) (lf 57729259970569) (lf 16040911023)) (node (node (lf 99516071190661) (lf 100066161770526) (lf 99516071190661) (lf 99516071190661)) (lf 106114751783057) (lf 62127843385361) (lf 68727731888189)) (node (node (lf 981871590655615122) (lf 13087801408) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738222026805) (lf 16711885013) (lf 3522847))) (node (node (node (lf 10134610055) (lf 3539285) (lf 10134610055) (lf 10134610055)) (lf 11611218085) (lf 811075) (lf 1071984270166999206)) (node (node (lf 1187857) (lf 98965710602256) (lf 1187857) (lf 1187857)) (lf 7315234853) (lf 8560262138234951729288) (lf 1007735)) (node (node (lf 87421443301511) (lf 1597475) (lf 87421443301511) (lf 87421443301511)) (lf 12148170899) (lf 14430150867) (lf 15973728446)) (node (node (lf 88521223348365) (lf 15435874371) (lf 88521223348365) (lf 88521223348365)) (lf 106115557187741) (lf 14967070875) (lf 3457321))) (node (node (node (lf 40134926016521) (lf 3318163) (lf 40134926016521) (lf 40134926016521)) (lf 56628540137479) (lf 14295867589) (lf 15638257865)) (node (node (lf 14161191059) (lf 98966247473176) (lf 14161191059) (lf 14161191059)) (lf 7449485359) (lf 1679437) (lf 137454121795762)) (node (node (lf 7896026205551422750854) (lf 117659019165736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 99517749035156) (lf 117112149942421) (lf 3482023)) (node (node (lf 105014031999119) (lf 136352864600136) (lf 105014031999119) (lf 105014031999119)) (lf 9298023808194401697964) (lf 1827035) (lf 3473717)))) (node (node (node (node (lf 106662426886276) (lf 3178821) (lf 106662426886276) (lf 106662426886276)) (node (lf 10805829789) (lf 917611) (lf 10805829789) (lf 10805829789)) (lf 12953575583) (lf 122060287901856)) (node (node (lf 7379454313395251101828) (lf 3482023) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 10920688686960707141640) (lf 127008023109831) (lf 13429734148749316948012)) (node (node (lf 46732801187861) (lf 10469531676) (lf 46732801187861) (lf 46732801187861)) (lf 35737416605737) (lf 14966989007) (lf 8389615707)) (node (node (lf 32437673631771) (lf 12214362166) (lf 32437673631771) (lf 32437673631771)) (lf 4228341787) (lf 999917328870719638) (lf 3375385))) (node (node (node (lf 11074183301) (lf 3195211) (lf 11074183301) (lf 11074183301)) (lf 7084274890716363292816) (lf 106115691323553) (lf 57731273252903)) (node (node (lf 918828892453707908) (lf 3375485) (lf 918828892453707908) (lf 918828892453707908)) (lf 876603) (lf 12101532530700077023240) (lf 7584211053)) (node (node (lf 117108525670533) (lf 109961766567966) (lf 117108525670533) (lf 117108525670533)) (lf 797232803100295312) (lf 14027448465) (lf 114852565098911132447113276)) (node (node (lf 1286173) (lf 126456722931776) (lf 1286173) (lf 1286173)) (lf 68723570860061) (lf 14564270233) (lf 3195173))) (node (node (node (lf 13355901063) (lf 3490135) (lf 13355901063) (lf 13355901063)) (lf 99517413499013) (lf 1859779) (lf 1908841)) (node (node (lf 82209907429036952849055752) (lf 109960827043856) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12685025453) (lf 745549) (lf 1007699)) (node (node (lf 118207768879239) (lf 15435874339) (lf 118207768879239) (lf 118207768879239)) (lf 837769598330101906) (lf 14430134419) (lf 8389533761)) (node (node (lf 846764701413228692) (lf 917571) (lf 846764701413228692) (lf 846764701413228692)) (lf 139100906021021) (lf 68725718605909) (lf 3195179))) (node (node (node (lf 84122371432583) (lf 3195235) (lf 84122371432583) (lf 84122371432583)) (lf 100617059377319) (lf 7822338331541218279556) (lf 128108608430249)) (node (node (lf 12013756563) (lf 13087473688) (lf 12013756563) (lf 12013756563)) (lf 91277957943850287122137102) (lf 7315497029) (lf 8389566549)) (node (node (lf 1261025489527668744) (lf 11275206696) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1396149973036711974) (lf 972894631594852500) (lf 3178761)) (node (node (lf 8191210140077751713934) (lf 14227955796) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 9298023808193998979228) (lf 14967038111) (lf 3408183)))) (node (node (node (node (lf 4630585349) (lf 3162439) (lf 4630585349) (lf 4630585349)) (node (lf 106113677910161) (lf 16912449643) (lf 106113677910161) (lf 106113677910161)) (lf 105015642808479) (lf 1892579)) (node (node (lf 9887797121270329483268) (lf 3252619) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10920940892388331913224) (lf 8486430125394151096454) (lf 139104127393965)) (node (node (lf 99516071190675) (lf 117658213859356) (lf 99516071190675) (lf 99516071190675)) (lf 62126769446957) (lf 16040714439) (lf 2072827)) (node (node (lf 87421711769747) (lf 117659958689846) (lf 87421711769747) (lf 87421711769747)) (lf 12685107355) (lf 119311441764505) (lf 3522841))) (node (node (node (lf 1105927) (lf 3342667) (lf 1105927) (lf 1105927)) (lf 811043) (lf 106115624304800) (lf 108203214755541699262988326)) (node (node (lf 87420906365063) (lf 3539325) (lf 87420906365063) (lf 87420906365063)) (lf 1532079) (lf 128106595147913) (lf 7584194641)) (node (node (lf 7822122132367603810436) (lf 10604077086) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3691421747) (lf 14027399313) (lf 16980590780)) (node (node (lf 85835946946058649289785356) (lf 136352327729216) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35738221912093) (lf 6376104027) (lf 3326245))) (node (node (node (lf 22541666164743) (lf 3178845) (lf 22541666164743) (lf 22541666164743)) (lf 810742502202318980) (lf 46734412128261) (lf 66527500755017)) (node (node (lf 7674638256168252850312) (lf 9664552976) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906218149) (lf 12175328519692063703106) (lf 679987)) (node (node (lf 118209782145171) (lf 16912449571) (lf 118209782145171) (lf 118209782145171)) (lf 11363716799950764785700) (lf 51132995510293) (lf 3187075)) (node (node (lf 34636831121435) (lf 16912449603) (lf 34636831121435) (lf 34636831121435)) (lf 106115557073053) (lf 68725718556701) (lf 3391789))) (node (node (node (lf 110511187370119) (lf 3359079) (lf 110511187370119) (lf 110511187370119)) (lf 127005875314855) (lf 56630687899719) (lf 136904835670185)) (node (node (lf 15944596496403) (lf 126454038577176) (lf 15944596496403) (lf 15944596496403)) (lf 16040468655) (lf 14027432077) (lf 8121147479)) (node (node (lf 1261025489527668744) (lf 105565196386356) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1396180759832092710) (lf 65427317907527) (lf 3211535)) (node (node (lf 35736342749213) (lf 138552693194836) (lf 35736342749213) (lf 35736342749213)) (lf 35738356211743) (lf 14967070935) (lf 3178813))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x269a38ec6890e39 0xe22514c9a10cb2 0x9441b94a2b8696 0x15142c24a2d826a) (w 0x102c20a82c0945f 0x162436885829463 0x1e5c3ba88510b07 0x44c1b0458982fa)) (q (w 0xdb2519c33f0df6 0x180c2c74a3587b6 0x28e64608850946f 0x1b741be4a3b9056) (w 0x1dc444187fb0c7e 0x160c42a88570ede 0x1c1c23f866304d2 0x28f646087f48edf))) (q (q (w 0xcfc0bc837b0f2e 0x22e2520c113147f 0xc2c06548b99176 0x290e37287488197) (w 0x7260e480eb0359 0x7540ed839f0369 0x291e51c8796948b 0x1b40be8a498b0a)) (q (w 0x1b4c36f85849497 0x293e3728574949b 0xcfc1bd4a518e76 0x295638f873a94a7) (w 0x161a52bc5450ac9 0x296e2a28a598e0e 0x29762f9848b0b29 0x297e09d846b0aed)))) (q (q (q (w 0xeec530c10b06c1 0x1f12531c6df0d96 0x29544c947c59122 0x2704111894494cb) (w 0x102420982c094cf 0x29a612982a88813 0x29ae2dc85b713dd 0x29ac48385b511f1)) (q (w 0x1e9e45d87a694db 0x15d2537c71f0e7d 0x23044224a718266 0x88c4df4a7390a2) (w 0xf745374a759286 0x29e6539856694ef 0x29ee2a286f30b02 0x22663ba88990dc1))) (q (q (w 0x88c53ec5fd0c25 0x19fe33f871294ff 0x2a0638f83e70e7d 0x27923f6c8a50fd9) (w 0x16a541c5a50b6e 0x225c42a405b8926 0x28f43f44a859106 0x2a26211838c950f)) (q (w 0x211a545c4230711 0x19e448348479176 0x19f43154a8d91f2 0x2a462488650951f) (w 0x164a549ca8b1329 0x22944244a958922 0x229623285729093 0x1cf254bc5b71361))))) (q (q (q (q (w 0x124c2ca4a998e3e 0x29ee37f8a7a9537 0xb0254ec5f51535 0x11942bd4a9f8662) (w 0x2a8e19f83629543 0xd761b386cd06b9 0xd9e4c8813313f9 0x27ea3b8c7710f51)) (q (w 0x20f23d4c98f0266 0xae426f87dd10de 0x49c1a7836c954b 0x2aa61ee873e954f) (w 0x158e2b186cb0ad5 0x15ae10d84170885 0x228a555c3ad0e7d 0x15d2556c7eb1176))) (q (q (w 0x9f41c64aaf8a9e 0x2ace20b81f49563 0x1cfa55ac3530711 0x1c8c1604ab787d2) (w 0x2aee16a82c09573 0x5a55ec8bb0fd5 0x21cc3f849dd93ba 0x5a560c84d157f)) (q (w 0x9dc1c64ac386a6 0x106e20d82c0958b 0x25fa426c8731099 0x8cc4da4ac78466) (w 0x2b2e42388a29593 0x17b454d4acd8ace 0x21fe460887e959f 0x1752568c6ed0715)))) (q (q (q (w 0x1b7c2b34ad38e42 0x1f763ee82b895ab 0x9fc24a8ac30715 0x15640d385d49587) (w 0x2b663ac890495af 0x2ace11185fd1565 0x22f249ac935002d 0x11a42bb47ed8fda)) (q (w 0x2b7627e862a95b7 0x22ec3e64adf89f6 0x11a43174ae18fd6 0x2b9636f836095c7) (w 0x2312573c71f0e91 0x227c3b148c580de 0x2bae00487d915d3 0x18ac31782df0d41))) (q (q (w 0xb6416f82ac95db 0xf9c1604aef8d42 0x2ba441c4af187aa 0xd7a574c4df0012) (w 0xd2c1b74af3867e 0x2bde34c862a95eb 0xdb257cc6990c59 0xcfc1bc4afb875a)) (q (w 0x2bfe12c836a95fb 0x2c061eb83eb0581 0x3ea3b5c76d0ed5 0xb6c16040fb869e) (w 0x28ac1b7836d0832 0xd44377476d8696 0x2c1643988569607 0x205c2304b078ff6)))))) (q (q (q (q (q (w 0x137c41a8b098ebe 0x2c361a882c09617 0x1bba587c2410c5d 0x11643174b118e42) (w 0x2c56324870e9627 0xb0258bc70714a5 0x2c1c1be4b198e4e 0x2c7643988309637)) (q (w 0x10223cfc7730f3d 0x854222844307be 0x2c860868910963f 0x22424c8491179) (w 0x10f23b1c7650ec6 0xe223b2c30105f2 0xdaa45ec285161a 0x1dcc3e94b238696))) (q (q (w 0x1ff2592c29d0fa7 0x9ec16047fd8ee6 0x2ca60d081d8964f 0x1fca595c1131545) (w 0x2bac15c47738ee6 0x2bae12c8b228fe7 0xde23ecc7d90571 0x1c425a4b2d8dba)) (q (w 0x2cc60fc817e965f 0xb0241cc83909bd 0xf4c1604b33879a 0x26ec48a83d387ca) (w 0x225644b8894966b 0x180459bc1a30ba9 0x1a743164b398e4a 0x1fac45d87989677)))) (q (q (q (w 0x2cf6086891a8fd7 0xdb259fc03706d9 0x44c1b14b4185b6 0x225c4174b438df6) (w 0x2c825a2c79b105f 0x3dc1ab4b218226 0x2d1e19e837086af 0x2d26038806d1199)) (q (w 0x159a5a5c69b0c59 0x1e625a6c62f08b2 0x2d462b38b4f908e 0x1d7e3af875d0011) (w 0x1fa20f8c19f03e1 0x225c3e74b539472 0x1d725aac79b0f9f 0x161a3aec0091612))) (q (q (w 0x15143838179148e 0x2d5e58d85869613 0x5e258cc68f1631 0x15925acc565169e) (w 0xffc1bf4b5b969e 0x1c7c3a54b5d8e0e 0xdfc369837696bf 0xd8a1bfc3f906ef)) (q (w 0xcfc1be4b618fd6 0x2d9623a862e96c7 0x2d9e17183a107e5 0x1dd63ba87f506f9) (w 0xd825b4c05d01bd 0x1b1c55fc79d157e 0x2db65a2817c96d7 0x15ea5b7c4750af1))))) (q (q (q (q (w 0x11a42b94b7188ea 0xd8407e857896e7 0x154c1a986ee96eb 0x2de646087ca96ef) (w 0x1c1c5ab47f58fea 0x2dee2a7859096af 0x2df61d483a70ddd 0x6421f7c39f07dd)) (q (w 0x2c1c2c34b7f8126 0x2cca5c0c7070702 0xb6c1f94b3387b2 0x2e1612e836e9707) (w 0xfc61f882bd07ed 0x15da1fbca8706c1 0xc0c0664b878a9e 0x2e2e5aa817e9713))) (q (q (w 0x1c43348b8d853a 0x19a4038829c971f 0x2e4e33c87129723 0x1b6c31d4b958b6a) (w 0xcbc5994b978b0e 0x244a5ccc443087e 0x177c52b4b9b821a 0xdaa5cfc10d173b)) (q (w 0x28c25d0c73d0c4a 0xf7439e843f0d36 0xccc5184ba38e3e 0x1c425d2c43f088a) (w 0xb541b54ba78b46 0x2ea616c873d0dce 0x2c8a5d5c52f096d 0x159259fc34b167e)))) (q (q (q (w 0x6645524bad8bbe 0x16bc3884baf832e 0x2ece30f86509763 0x2c0b54bb58cda) (w 0x1abc1604bb7801a 0x2eee16b83369773 0x2ef6221843f05fe 0x10fc16b83cf0581)) (q (w 0x2e9c4da4bbf8886 0x15542f6858e9783 0x57c2ab85929787 0x2f1e0af89dc978b) (w 0x2f2622282d506e5 0x2f2e20885f50e99 0x1592428cb7910a1 0x235a5bcca2f14e6))) (q (q (w 0x2e7a5e6c07100d6 0x28845994b9f8dee 0x19b43874bcf87ba 0xf3c1ef82c097a3) (w 0x2f562f2874c97a7 0x18c25ebc5fd0e99 0x2d6c0bb4bd988b2 0x2f6e542858696b7)) (q (w 0x8bc2224bdd8c82 0x12dc5a2817697bf 0x2f8633c899a968b 0x2f8e02b80590715) (w 0x2c8c074803713b9 0x76a5f2c34b06da 0x1b6c31f4be785ba 0x2fae32e8a2297d3))))))) (q (q (q (q (q (q (w 0x193a51dca3b0969 0xc041454bed8c3e 0x2fc6025818e97df 0xe2c1c48be317dd) (w 0x161a2c9c1590b26 0x1c0c23f8a5714e6 0x16e43884a738a8a 0x21cc442863e97df)) (q (w 0x2f4a42bc8570dba 0x2fce2218445081a 0xe1c5fac6e70e95 0x10fc5e982f905fe) (w 0x1adc39b4bf797e6 0x161c42b8b808d6f 0x14e430c48578e06 0x2fe60cc85ca9703))) (q (q (w 0x1e92424c8490e6d 0x2fe40e0885b1182 0x220a0ccc54b0332 0x17dc30b47a5912e) (w 0x220e2f6861290b7 0xe2417c81550515 0x105c4964bf9870e 0x2ff6313857697f7)) (q (w 0x19525ffcbef11fd 0x19b43894c0188f2 0x63c015818a9807 0xdb41ce8b82980b) (w 0x16e46014b8386de 0x302617c8442980f 0x1112186c0c50619 0x10545188b330666)))) (q (q (q (w 0xdb2605c2351732 0x11e43284c0d8dce 0xa141c34c0f84c2 0x304e30584429823) (w 0x22825f4cbe90b0d 0x101c1604c159472 0x6860d083aa982f 0xd2c60cc411070d)) (q (w 0x8d419980de9837 0x2dee2cc8b7a983b 0x159260fc0e91455 0x8cc21f4acb9596) (w 0x1bc437989fe9843 0x309602a82889847 0x27b2613c301070a 0xdca614ca0708fe))) (q (q (w 0xbec55d4c2b84b2 0xdcc1a684451577 0x2eb44934c2d86da 0x30be37b80fd0256) (w 0x2f22618c04d0ca1 0x30ce5188bc987b2 0x110a61ac0c903e9 0x20c425b4c378466)) (q (w 0x186c589483190e6 0x177c4934b138482 0x30ee375836a9873 0x12e261ec4590971) (w 0x1bac1b74c3f8a5e 0x310e17f874a9883 0x22622c4fd0c31 0x2645d7476b8ed6))))) (q (q (q (q (w 0x311e0fe81c1038e 0x18c2624c5f50b29 0xfe421f4c4b85b2 0x30241c34c4d875a) (w 0xa1c1c54c4f881a 0x314e208844298a3 0xdca62ac47f10ad 0x108420d4c5784ba)) (q (w 0x316615f83f28837 0xe1a62dc7571445 0x10843a58c5d860a 0xc041c54c5f8e3e) (w 0xb02630c34b1456 0x318e1f383d518be 0x26f25a0cb4106dd 0x319e4e08c658ea6))) (q (q (w 0x5ba634c5f50b21 0x2e12635c00d0016 0x20544094c6d825e 0x31be17c838c9027) (w 0x2d04638c41b1455 0x10445154c738696 0x31e063852698eb 0x2892293c34b18c5)) (q (w 0x110a631c8e5064a 0x4fa63bc2230812 0xe1a09fc0110016 0x1bc45ce4c7980aa) (w 0x31f617f8b1898f7 0x264c63fc753131d 0xf841e882c09903 0x3216208843e9907)))) (q (q (q (w 0x321e37d81171759 0x322615d82bf07e9 0x322e64182ff16bd 0x110c62782ff17e9) (w 0x2eec2214c8d8822 0x2eee2088c8d087e 0x31be2068c6f0885 0x15da5bcc54516f1)) (q (w 0x20543d74c8d805e 0x19544e884ec8f5f 0x1d2434786e30e4a 0x32461fc874c991f) (w 0x1b6438a8c9386f6 0x325e3ac8a24992b 0x18a41b74c998eaa 0x29c42bd8a510dda))) (q (q (w 0x27b2528c1330b62 0x2a2a64dc66b0cce 0x18c264ec34b02a2 0x328639d8c9f8dc6) (w 0x2c64160841d0e99 0x1b9c345873c9947 0xf7421f836d185a 0x24945d68a24985b)) (q (w 0x32e29280ca994b 0x128a5c4c0511711 0x1a3435a44a388a6 0x127e229849e8d6b) (w 0x156a24ec4530939 0x114423b455b88aa 0x29762d08a5c88ef 0x1a82250c4530941)))))) (q (q (q (q (q (w 0xe9c1ab46a18d16 0x2d9e39c8b6686af 0x1a5a51ac12b1469 0x8ec13846978d06) (w 0x9d611d827484e3 0xd22139c23b04e5 0x11242314349847a 0x1186224846088c7)) (q (w 0x1aa2244c44b0911 0x1a1435546a98d0a 0x1876343861c8d57 0x922123c239048d) (w 0x1bd455142498472 0x2a762d08a9c9547 0x2eb2595c6fb1655 0xf9c5d44bad8dee))) (q (q (w 0x2bbe3458aee9753 0x2f72561c4531585 0x179c0cc4bdd8e06 0x32563678c948333) (w 0x223b6cc610ed9 0x1d8400447698ed2 0x263b380088ec3 0x39a3b3c78501cd)) (q (w 0x1e2c07347858f0e 0x1e263c480e68f0f 0xae2073c78d01cd 0x1f5c15c478b8faa) (w 0xae63ed82b88f1b 0xbda169c7df05a5 0x1f941a442f78fc2 0xd263f383488fab)))) (q (q (q (w 0x137a3ebc83509bd 0x20ec26f47db906e 0x1f8641e84de8fbf 0x144a26fc83f09bd) (w 0x21742e545139082 0x1f9643c861c8b97 0x18723f3c87d0c39 0x21ec30e483590ee)) (q (w 0x187643a861c906f 0x1b8241dc89b0dc1 0x22c438e46e1913a 0x20fe45a871c907b) (w 0x1d9a38ec8b30e39 0x22ec3c247679182 0xb4e45d82d28f0b 0x20ea2e5c8bb0b95))) (q (q (w 0x225c3c0483b9176 0x1e76439879c8f03 0x1e1a3d6c8730f59 0x21cc289478790e6) (w 0x1eae40a87aa8a27 0x39a3c1c8150f05 0x205417b40e7902a 0x2056456881e85ef)) (q (w 0x1f5a3c5c8ad0f15 0x22b430e47d7915a 0x1e4645787908c3b 0x1d823dbc8af0f6d) (w 0x22bc3c64761915e 0x1f6e45787da8f1b 0x1e4a40fc8af1069 0x227c3dc4793913e))))) (q (q (q (q (w 0x1f0e44f87c28f73 0x1f92411c89f1045 0x22443dd47e5913e 0x20d6448888e8f77) (w 0x209240cc8911031 0x224400448259122 0xae644882b88013 0x1e523efc8910fbd)) (q (w 0x21bc3d0479590de 0x206e437881a8f43 0x21b2413c86f104d 0x21bc3b4484190de) (w 0x1f8643787e08ed3 0x1efa403c809100d 0x20243d147bf9012 0x1f2640487c88f47))) (q (q (w 0x5a273c4e7002d 0x114400b445588aa 0x20264a7801688a3 0x5a223c447002d) (w 0x115c00b445388a6 0x138e271801688af 0x5a275c4eb002d 0x271400b485d92d2)) (q (w 0x21be4e4801690db 0x5a439c9af002d 0x276400b487593c2 0x21e64e6801690ef) (w 0x5a43dc999002d 0x23dc00b487d93a2 0x22464c18016911f 0x5a44bc8d5002d)))) (q (q (q (w 0x5427640179232 0x3e00784ec802b 0x1f9a009c01309d9 0x8fc41b44ed847e) (w 0x187611f861c8fcf 0x1f9240fc23f103d 0x22f41c647e5847e 0x226e2198c8a906f)) (q (w 0x22760aa814b10e5 0x9141a183410fe5 0x277244fc35d06c2 0x28740078013002a) (w 0x5540a589dc915b 0x22c61ff837a915f 0xdea459c27f0ca1 0x17e400948b58ffa))) (q (q (w 0x2ab41b048bb8bde 0x94c1a7836e917b 0x235620d83889183 0x23de08b8acd0e15) (w 0x24664c2847f1315 0x2b9c3a68309084d 0x12043b1494f8e3e 0x25a62c285830a9a)) (q (w 0x260e2f485e70fc1 0x28ba4ccc25106dd 0xfdc58b49af8dfe 0x27161ff83f7867e) (w 0x27260aa814b10b9 0x1d3c4e6c2d718f9 0x110c21f874d13a3 0x2786302841713b3)))))))) (q (q (q (q (q (q (q (w 0x226c556c4150885 0xccc60b489b9906 0x2b36222843f065e 0xcbc60bc40d0885) (w 0x15e263ecacd1906 0x226c21f4c8b88b2 0xbec18380d89137 0x32a601b836a994f)) (q (w 0x2ba62a4854715d1 0xd82655cb4f0ac5 0x2b5655e884715aa 0x1d0c39f82d91571) (w 0x16762ce87109573 0x32b6132826b0fe5 0xb02657c71f0e99 0x18f2658c333065e))) (q (q (w 0x4240bf4cb384d2 0x6861a681a08213 0x32d635185e50e91 0xa623f9c3450fe5) (w 0x238a65bc23b0472 0xdea65cca1d1962 0x103c1c44cbb868e 0x32fe1a58cbd82ca)) (q (w 0x24ba660c7cf114d 0x5e2661c411082e 0x1b441bd4cc58206 0x211c51e85650dbe) (w 0x331e0bc87990f2e 0xdc2664c6df06f5 0x105c6574ccb8482 0x9a431f4ccd8c0a)))) (q (q (q (w 0x49c09d8446999f 0x334e09d857499a3 0x3c009801510e5 0x335e133837c99ab) (w 0x3366051808701c1 0x36266dc4170881 0x6d40ec4cdd814e 0x2a6e0b18a9a99bf)) (q (w 0xe4420282b91009 0x9243b487bc99c3 0x5740b189dc99c7 0x2f1e0b38bc699cb) (w 0x4a66dc21519b5 0x1e2c3f144998932 0x1f5c42143298652 0x339e1a5836c8fc7))) (q (q (w 0x32ba186c41f0619 0x9045a34ce98846 0x33ae36e863e968f 0x33b60b3815f10e9) (w 0x33be17682eb06ed 0x33c61ee83db1251 0x22aa679c3dd19cd 0x1c2c0be8cf58f3e)) (q (w 0x33e61fc837899ef 0x2c8a67dc3990809 0x104421e4cfd87ba 0x3406373873e99ff) (w 0x340e50f8a771371 0x26b2682ca771299 0x1932683c9df14ee 0x153c2bc4d098922))))) (q (q (q (q (w 0x34361d881be9a17 0x1142687c071096d 0x17c0be4d118076 0x3456011829a9a27) (w 0xa7a68bc13b10e9 0x2c744544d1996aa 0x33564dd8cd49a37 0x114a68ec6ed0b21)) (q (w 0xc5c3ee4d1f802a 0x4c43c43118622 0x21e65028015001e 0x1642690c40d0879) (w 0x49c56d4d23978e 0x349e2a385609a4b 0x34a63cd882f0971 0x34ae1ed813919cd))) (q (q (w 0xa7a696c2690535 0x1b8c3264d2f8f9e 0x1ff44434d318e92 0x34d63ce81749a67) (w 0x34de14e8b5502f9 0x1d2269cc51f0ea1 0xdba69dc68d0d1e 0x1abc3a74d3d8dce)) (q (w 0x34fe1ec8b331462 0x347a6a0c3db06e5 0x333a68fc48b0926 0x4c43b4d438e0a) (w 0x114a6a2ca19002a 0x153c52f4d47824e 0x193418282889a93 0xbc2644d4b8ca2)))) (q (q (q (w 0x49c2bb4d4d89a2 0x32a6654836c9a9f 0x2b9c6a8c3090d69 0x59c2ca4d53995e) (w 0x155c22a4d558926 0x356605481da9aaf 0x2eb26adc0bf01b1 0x1741534d5d821a)) (q (w 0x357e120836e854f 0xa606f802901b9 0xdda6b0c277070d 0x1bcc5bc4d6387fe) (w 0x193458a864e9acb 0x359e07881b4962b 0x1c426b4c0f50ab5 0x14cc30b4d6b8b56))) (q (q (w 0x128a2fdc5fb1adb 0x4bc0c84d6f8a3a 0x1d4c4bb4d718116 0x226a6bac97b1ae7) (w 0x1b5c39b489b8822 0x10446378bbe9aef 0x30c60258c30977f 0x20e26bcc69b0e85)) (q (w 0x1fc22a4d7b88f6 0x1a9423e863a9afb 0x360636885649aff 0x360e0c580490321) (w 0x1d426c2cc410c5d 0x15442bc4d878196 0x362e2f28cae9b13 0x25da6c3c6e71b0d)))))) (q (q (q (q (q (w 0x28e45174d8d8cca 0x364631485789b1f 0x31726c9c61f0c55 0x4ec5c24c5d8612) (w 0x365e3818a2e9b2b 0x28aa6ccc4690af5 0x1ad263cc34b18f2 0x317c3238d9b8a46)) (q (w 0x30642088b5f195e 0x367623f85828c8f 0xa143578bf51831 0x367e02a828a97eb) (w 0x20e26d0c3e314dd 0x2a1431f4da392d2 0x369e2a785729b4b 0x10fc3a782ff17a5))) (q (q (w 0x36a658f8215082e 0x1d3c3a68c5d1631 0x4d45c24dab8836 0x36be1ec8afe9b5b) (w 0x25ea6d8c03301b1 0x16b45b94db394ee 0x36662d68d9896e7 0x2e5e51c887f172d)) (q (w 0x1e5a6dac2ff0e9d 0x101c55d4d8f9b1e 0x6ec0f34db79646 0x31f611a8c7c9b73) (w 0x2baa6ddc0fd1681 0x9b43f94dbd87ca 0x1fce1bb837b1976 0x17cc6dfc5330c1d)))) (q (q (q (w 0x16fc2e285649b83 0x10fc1d18aba8b8b 0x28f44504dc3888a 0x371e30f86ee9b8b) (w 0x37262b980390ae9 0x184a655ccab02f1 0xd3c6884dcb8466 0x5e26e6c37306da)) (q (w 0x33442ba4dcf8216 0x14a42594dd18b5e 0x112c0388dd38c2a 0x112c6e94dd58892) (w 0x19ec1544dd38892 0x1b345ab826104a6 0x374c02e81730ace 0x11240fc8dd512ce))) (q (q (w 0x21544178853108e 0x1c1c225844d0b0e 0xcf445889ac9ba7 0x944516836f07b6) (w 0x68c0d38933088e 0x259c0bc810d122e 0x17446e889c700e2 0x375632b870e834f)) (q (w 0x375e224844b096a 0x2c226eccaa913bd 0x374c6eb81a701fa 0x173c2e88dd1138e) (w 0x20bc42c879f0ffa 0x112c226858710aa 0x16bc2ba41a78e0e 0x374607e8113138e))))) (q (q (q (q (w 0x16bc4e386fb0acd 0x37440bc81f90c26 0x1e7c42381a71302 0x270c2c3885910a6) (w 0x1744224844d0896 0x69e4e587070b9e 0x16d46e8c1f90c25 0x173c2da86129ba7)) (q (w 0x15cc261870c9baf 0x2adc3ab89de8987 0x24cc1ff8a411302 0x2c2408689170346) (w 0x112c4eb84c3138e 0x16d438385d10ba6 0x16d430785cf1ba6 0x4345844ddb8b9e))) (q (q (w 0x130c48b89c71bbb 0x376c4d6822f0c1e 0x112c2da8dd31bae 0x111a261c5cf0ba2) (w 0x130c0d34dd381d6 0x16e447a41a79396 0x1c444cb8ba7034e 0x11342258586834f)) (q (w 0xd826ebc7070987 0xc2c0fa4ac19582 0x4c46e94ddb8e9e 0x275a6efc5751ba7) (w 0x112c2588de18cca 0x28e452d4de38892 0x271c4e18de31056 0x16942d885b71396)))) (q (q (q (w 0x112c30a86130a52 0x29c26f1c2330b9e 0x378c4ed4a718b62 0x275a6f1c997034e) (w 0x379e4ef8de58ea6 0x331a6f4c5d3156e 0xfe420b893303f6 0x43437985df0e9a)) (q (w 0x174c6f489171bb2 0x34fc1b94dd98b9e 0x197c4b389cf04a6 0x277c378870b0cd6) (w 0x161c51c88a11552 0x16b42cc89c31396 0x37644e38cd10aea 0x174c22689d50896))) (q (q (w 0x34fe38085cf0ba2 0x214c3fe8c951075 0x1134225858710b2 0x1bd419f8701089e) (w 0x88c07881689bb3 0x17442cc861318d2 0x37644e54de98b9e 0x34fc4c085cf1bd2)) (q (w 0x276c4cb8de311ea 0x1cb45194dd9834e 0x213c42287731132 0x37644e381130ace) (w 0x1c042278449089a 0x34fc4c086f5067e 0x276c4cb8de311ea 0x2aac5194dd9834e))))))) (q (q (q (q (q (q (w 0x159c4278de98ee6 0x1bd4224844d0226 0x3ac01c813c9bd7 0x37b62e885750ae6) (w 0x16646f7c5871395 0xd843f48a391bda 0xeb41f189170216 0x277c6f589c70e7e)) (q (w 0x174c226844b1bb2 0x260437a833f0e02 0x265c6f188f51a7e 0x15ea69fc1a713b6) (w 0x275a6ecc13708d6 0x37ae4ed8de38eb2 0x69e69f89ad034e 0x1236356848d0c99))) (q (q (w 0x377a69fc25306e5 0x2b45224ddf8a9e 0x111c0d7800f015b 0x19ac4b34ded93aa) (w 0x112c02e8089096a 0x378c4d64df18892 0x37d62fc874e9be7 0x37de00a800f088d)) (q (w 0x270a6e1cdc306e5 0xd826fcc5b71bc2 0xf6c0d94dfb822e 0x111c62b8dfd873e) (w 0x16c40c54c579ba6 0x28d41cf81b10436 0x315c07880f706da 0x37c44e140f79ba6)))) (q (q (q (w 0x89c10d81ae8363 0x112c33584b498af 0xb7c12f4df18892 0x38061f187429bff) (w 0x28e4226844b1bdd 0x37be38085a51142 0x228451c87010985 0x380c55789ca9c07)) (q (w 0x642557cdef1ba6 0x6c42238c570116 0x62c0c880f1088e 0x113c2258cce8363) (w 0x333e1f1873e98af 0x37bc4548b1d0361 0x37cc4cb81a70466 0x380c07e85669c07))) (q (q (w 0x228c4238aaf138e 0x2abe4cb8449089a 0x17cc2fb80f11bd9 0x3f42d286130316) (w 0x69c224844d0ace 0x377e2cf8dde9bdb 0x4a46028153035d 0x16940d880eb088e)) (q (w 0x271c6f6884b105e 0x8cc6f981a71bbe 0x145c6fb41539be6 0x1864309857b09f6) (w 0x374c4ea82330b62 0x215441781b09ba7 0x112c30985e50b02 0x29ea0d8c233089a))))) (q (q (q (q (w 0x184c0d885e501fa 0x112422582331bf2 0x272c3858dd3138e 0x1c040d38aaf02a6) (w 0x26020a9cdf3132e 0x1bcc37a89c701ee 0x3de0d38df302a6 0x111c07c8d910e85)) (q (w 0x1bcc4e38cd104ba 0x54e37889df07ba 0x1bb41a78b6f088d 0xf74668815306e2) (w 0x1bc437989df138e 0xd3c55b81b282a7 0x69c1b886e7069a 0x125c6a541b187ba))) (q (q (w 0x161c62b89cb139e 0x1c2c4508a3910fe 0x18844eb80150cce 0x275422586990c4a) (w 0x259c4cb8701089a 0x34fc12e84471532 0x69c0a983dd0362 0x17f43a741539bce)) (q (w 0x6cc1d38ca88363 0x3ac2238dfd026a 0x1cf20a9c1a702a6 0xdea0d3c71f07c2) (w 0x1a6c0d343a787f2 0x17d43a68a31088f 0x275c3a989df0e3e 0x368448b462193aa)))) (q (q (q (w 0x1cf619f83610216 0x1c546f289df1556 0x216442987731076 0x112c31089cb0b0e) (w 0x23d4380844f089a 0x1bd44cb833f01ee 0x2ada07bc1531302 0x22d442c41538e3e)) (q (w 0x3de07b8df28c43 0x29ba45ac77306c1 0x10945eb4a7b875a 0x14dc30b4aaf8e3e) (w 0x1c4e33d871296df 0x622668c51f15cd 0x1d3210cc219011e 0x259a1d1c3a90746))) (q (q (w 0x8bc30a43a9965e 0x273c5ed8c569b23 0x195c33d866d12ce 0x113422587070e1e) (w 0x374c5d389ca9ba7 0x3de4cb80f713b6 0x16426efc5550369 0x270a6f2c58f00ae)) (q (w 0x16ac2d388f5165e 0x315c4428b1d0e22 0x195c224844b12ce 0x265c33689cf0cf6) (w 0x16ae3d687fa8b4f 0x165a2d3c5a70e1d 0xe8c6ef47ad82c6 0x31242fa81631bca)))))) (q (q (q (q (q (w 0x1c144e7849b0b46 0x3dc00889970b4e 0x169e10b86128747 0x113437d81130acd) (w 0x94c1b749cf8892 0x29f610e8a7c98af 0x1d326e9cdd31395 0x184a6a8c7491aa2)) (q (w 0xe8c6e94ddf8b9e 0x30d416043a3932e 0x6ca61ac9d50812 0x15d26e9c7230ba6) (w 0x19ac3854ded825a 0x380e1ee8d3e9bf3 0x22d26f5c3a31bd5 0x375c47a88590216))) (q (q (w 0x173c11181f5029e 0x6cc0d684130192 0xe7c641833f0dea 0x2aa439f8981075a) (w 0x265c4ea8deb135a 0x374c48b83a313b6 0x375a064c0f70022 0x1124226810d14f2)) (q (w 0x187c1408650916b 0x36844d64deb892a 0xe8c4ed80c91bc6 0x165c27e84988193) (w 0x6d42fb81630c2a 0x4437287230ba6 0x8bc1f187430e7e 0x17dc0d7449993aa)))) (q (q (q (w 0xe7c39f41af8b9e 0x381e6e981b31c0b 0x6ac61a83e10e7d 0x6b261ac1630446) (w 0x374c7038c351c0a 0x37cc24c8011035e 0xe8c4ed80c91396 0x1b946f240c981ee)) (q (w 0x79c2d5837a81ef 0x126619f883a835f 0xd822d5c5f71535 0x346c6f84a9b867e) (w 0x379a61ac66b0e16 0x3261d189db0192 0xe8e29c84670995 0x346e11783db03ad))) (q (q (w 0x273c07e89811be6 0x214c48b88470ace 0x271c2c386f3116a 0x112c2d085ad1396) (w 0x1c040648449089a 0x17f430a48b5932e 0x260468d89169ba7 0x159c4e780fd021a)) (q (w 0x379e4e38449089a 0x228c6f0cde10e15 0x37826f8c9c3108e 0x272c2c38a391142) (w 0x112c6f88de70b32 0x265c38080c9089a 0x378c4d688b51386 0x277c53b8980916b))))) (q (q (q (q (w 0x26b445a86f10dea 0x1c046f048b59bc6 0x271c37985b71386 0x22d447a85b11bde) (w 0x2d440bc48b5932e 0x3786224844d16a3 0x2b3e52e8acf0025 0x37da6f3c5530ae9)) (q (w 0xc042214def8026 0x27546f74df1854a 0x124c1d18ace9bdf 0x1a821d1c07f02ae) (w 0x1d4c4ef449385ca 0x37ce379870a959f 0x341a6fbc55315b5 0x341e4eb87590ea6))) (q (q (w 0x31a2702c61f0c5d 0x2b4a703c0e901de 0x8cc6164ad38bda 0x211c451870a9c13) (w 0x91c3dd883c9c17 0x1626d80050cce 0xe54165872d13ae 0x228c55183610e16)) (q (w 0x211442387731132 0x113407e8567109e 0xcfc380844f0892 0x136e4e389810dea) (w 0x11242268ac10acd 0x75c1f18ace9c1b 0x265c68384db0192 0x136e6f189ad13ae)))) (q (q (q (w 0x228c55180050e15 0xecc1e087731132 0x213c4228847078a 0x113408b85671c1a) (w 0xcfc380844f0892 0x8bc26d40058dea 0x378c4d68005122e 0x26044cb89c713ae)) (q (w 0x1c942ea40059a0e 0x2af41b044db8bde 0x1cf45a984c2922f 0x8cc2fa88f51396) (w 0x29bc1d686190c1e 0x145c28c874e8987 0x37bc2a884da8e7b 0x28c426184fd0e7a))) (q (q (w 0x277c52a8a6f05c6 0x275c3ac8753135a 0x22d438080c913aa 0x341c4c086f5132e) (w 0x37942294005800a 0x15cc372873a8193 0x22d627d84fd0987 0x271e002871113b5)) (q (w 0xea2567c2e30d41 0x20bc38786570cf6 0x270c383858710aa 0x16e42da89cb11ea) (w 0x144ed89c70b46 0x265c224844d0896 0xea62ab8a94800b 0x75a4cbc49f0b1d))))))))) (q (q (q (q (q (q (q (q (w 0x369a4e3c2270256 0x15542c84d0788d2 0x378e38f8bca9b4f 0x18aa61ac6ff1869) (w 0x37be374862f1bfe 0x226a6ffc27f0551 0x26b44ef8e0d8466 0x144ea87590ea6)) (q (w 0x383e0908df693ab 0x554708c07f031d 0x276c4ea89d69c27 0x385660a858693ab) (w 0x1bfc226844b0e16 0x3866208838c9c2f 0x31a270dc27f0715 0x2fbc4ea4e1d8aae))) (q (q (w 0x94c08f836e93ab 0x3886049818e9c3f 0xb7412f4e238b6e 0x389e1298af49c4b) (w 0x38a64d9875713fd 0x288c4df8757144d 0x38b608981789c57 0x21ba717ca4d06f9)) (q (w 0x27e4009800f002a 0x68620e81a093f3 0x16542c8849b1aad 0x94c1a6836a9c63) (w 0x2a7e1958a9e9c67 0x134c28f804d0945 0x2adc4bf4e358992 0x38de0868113122a)))) (q (q (q (w 0x22ca71cc3e91229 0x14d40634e3b8c3e 0x35fe32d8d7e818f 0x1b1e36686c706f5) (w 0x1daa4f0c22313c1 0x223a71ec1070232 0x240c0078013002a 0x154c09380fa9207)) (q (w 0x2b4e2aa8ad281f7 0x4a71fc6e517ad 0x2842720c5330a72 0x2d7a721c65f0cca) (w 0x1bd43854e458836 0x3926526837a9c8f 0x392e51c8a3d0e0e 0x1cec171839d0581))) (q (q (w 0x3c6a24e4d8e7e 0x7ec6e74d459432 0x5642d285949c9f 0x394e34e86309ca3) (w 0x91a71dc6711c75 0x1f643b487b919ae 0x149435a4e558fba 0x10445fb4e578616)) (q (w 0xdf4022858697ef 0x22ac45087fd1472 0x1fec5828a2e9cb3 0x251a72dc707162e) (w 0x33d43854e5d8cf6 0x2e144044e5f82f2 0xd2c4aa816702be 0x52c63688089cc3))))) (q (q (q (q (w 0x1c3a731c34b02aa 0x2f6c31f4e658cf6 0x19b44ab870308fe 0x25544a989510a8a) (w 0x2e9c5d886570b6a 0x8fc11d870f0e22 0x399e2068d6097b7 0x18fa6ddcdbb0ac9)) (q (w 0x8fc11d870308fe 0x266609d8998847f 0x3522734c7551299 0x17d47284d498b36) (w 0x39ae3a9895a9ca3 0x23aa736cbdb12ba 0x7e407e81811cbe 0x39be1298cfc8303))) (q (q (w 0x39b44af834b0c8d 0x39b63ac895a8c8f 0x191c4a68bdb12ba 0x39c6191895a8c8f) (w 0x202413e807d14d1 0x389c323811f025e 0x47c097880894d3 0xd2c1ce836a9ce7)) (q (w 0x33d667a817e9ceb 0x2ccc734ce6912bd 0x39d4160836b07ce 0x28ac630895904a6) (w 0xf9e5ed895d0696 0x946128802b0551 0x124154824b0835 0x25641c282511012)))) (q (q (q (w 0x256a73ac0e90c8e 0x1bf41048e5f0cb2 0x25345998ca89cef 0x254c48686f31cee) (w 0x20244ab8999026a 0xe1c02a827704fe 0x25641f380e91cea 0x23ac5ed895d0696)) (q (w 0x2b121f3c0fd14d2 0x3c40b54a69881a 0xf9c7134ac584fa 0x39d62f2858487cf) (w 0x39de6308e6311d5 0x2fb2730ce6118c1 0x317c4af4bed850a 0x2f6c4ae834b0de2))) (q (q (w 0x32dc738894c9cf3 0x39e438588ab0fa6 0x2f6c4ae8e610dfe 0x302a65bc3e7128e) (w 0x1ac4658cb712b2 0x8e445587d30536 0xf9c4a38e790e16 0x398437f823b1cee)) (q (w 0xe1a605cbdb12ba 0x2fb44ab4cb78842 0xd2c62e8c0b0cc2 0x251c3238bdb12ba) (w 0x31745f64c0b87ce 0x232a323c6470696 0x397c103818101b2 0x4ec48689530de6)))))) (q (q (q (q (q (w 0x202401881350056 0x3f418182f90506 0x191c4ab86610dfa 0xf9c4a38c0b01d2) (w 0x398c4758bdb12ba 0xc61a58cb718c2 0x6064a3866712b5 0x25645998af11cd1)) (q (w 0x29bc0188bdb12ba 0xf9e735895e8063 0xc65ed895d0062 0x22ec00a800f1011) (w 0x1f403b83368c8f 0x2ea417d8157031e 0x30b4222843f1ce6 0x2572404c3dd0466))) (q (q (w 0x17d465748cb9ad6 0x1fe43d2863c921b 0x2024736894c928f 0x1bb41b748099196) (w 0x22ac3fe837c9197 0x29444a98df3129b 0x2554383823d0476 0x2574018894b1012)) (q (w 0x253438548098e22 0x2022528c23d0476 0x39cc6e64c0b8cae 0x18bc13d828115e2) (w 0x255c049861f0552 0x256c332865912a2 0x1c444ae895904a6 0x20240c088091816)))) (q (q (q (w 0x29420c0c71112ba 0x256a404c6f30e02 0xc44a588090cca 0x16dc4a885b912ba) (w 0x6060c085b112a6 0x2572404ce6d1a09 0x25724a9c8091baa 0x25724adc8090e1e)) (q (w 0x29464ad88090cf2 0x2e9c4aa870706f9 0x1c414d87cb147a 0x8f411d8a5112a2) (w 0x23ac018894b0472 0x254c404895d0302 0x20244ae895b1cba 0x202612c8b4a8303))) (q (q (w 0x23ae2a7859b15b5 0x8ee11e823b06f9 0x255a4a9c61f1a11 0xc44a5870517a2) (w 0x29462f2874e92b7 0x140423b4c0b8d46 0x1d443728596996f 0x342643f863c9a0b)) (q (w 0x256c018823b1295 0x8fc5ca89508063 0x1c3c32b866d12ae 0x255401887f90f4a) (w 0x6041f34031974e 0x3492018c03112ba 0xf3471941818aa6 0xf9e103817e847f))))) (q (q (q (q (w 0x2546327851f0939 0x25560aa807d0311 0x22ca4abc5ad15b5 0x8bc30c495b92a2) (w 0x397612a82ac9a4b 0x12225bfc5b716fd 0x1b942bc4e619042 0x39a628b86189cc7)) (q (w 0x2dca736c2331b96 0x25643234e718aa2 0x32bc29186990bde 0x2954171841b1c8a) (w 0xea2323c95914de 0x17d46e543a9829a 0x8f4555835e92b3 0x2f6c4ae86f50472))) (q (q (w 0x8ec54380311292 0x191c4a587010e3e 0x2cc2018cbdb12ba 0x16a454a423980ba) (w 0x39ac018895e8477 0x23d2018cbdb12ba 0x113c3f3423d93aa 0x1f9622787e48c8f)) (q (w 0x1872276c44f09d9 0x113c40f461d889e 0x124e2828492889f 0x8f22d5c5a10b55) (w 0x166c68347e7939e 0x23d62d98e0e903f 0x37ca1d4c5a90751 0xf6c4e349498dfe)))) (q (q (q (w 0x22c638388b09297 0x37021d1c5a90745 0x1bec56a495d8b42 0x271e37f8d6492bf) (w 0x8f24e7c32b1be1 0x1c0c5cb49d59bc2 0x2aae1138bf6950f 0x2efa56ac7071cb1)) (q (w 0x1c1c7174b31845e 0x23de37988f6972f 0xce619c82bb0675 0x5060a0800d028d) (w 0x2fd20a3c34f1c3d 0x244471433b8842 0x2044ee4bbf92f2 0x231447c4bdb92f2))) (q (q (w 0x257c45148c5979a 0x22f47234bf59c8e 0x2f5451748bd8dea 0xa6a5fbc6e70706) (w 0x1d72683c26b00be 0x28e45cb475d8062 0x49c4604b97947a 0x370629f86189acb)) (q (w 0x1c0c23f854d0b0d 0x363e6c781789bc3 0x37c61c8839306f1 0xbbc1768b2d0c79) (w 0x1bfc3818a1285df 0x383e23f863a965b 0x9c270fc71f0ddd 0x32744a242718082))))))) (q (q (q (q (q (q (w 0x32764c989091356 0x38be03e827d0551 0x3966008800b0289 0x39ae3ed88670bd5) (w 0x39ce381847f0b0d 0x15d26a3c13b1a8d 0x39de6a385790976 0x158273cc5550b2d)) (q (w 0x1dac3ae84df0bae 0xd1c1be4e7b8062 0xbce17986aa9cfb 0xc43af878f0235) (w 0x39fe16282488d57 0x3a0618d83190a61 0x444089810319c5 0xa7414d817b058a))) (q (q (w 0x62a671c03100e2 0x25220a6c14d023e 0x3a0e4d78c15982a 0x3a162d882330321) (w 0x267a743c4930079 0x1d42744c6ff0e02 0x1c1c5044e8b8d5e 0x2ee2746ce891352)) (q (w 0x184a5dcc6550d1a 0x17d42cb4e699cd2 0x3a462cc85729d1f 0x3a4e29985f90c29) (w 0x21e274ac41717ad 0x8cc3098b810bde 0x3062541c9e51506 0x1642ca4e9784fe)))) (q (q (q (w 0x1342ca4e9980aa 0x12445e14e9b8092 0x3a7e2f385849d3b 0x1dac750c8290911) (w 0x5f40bc80430222 0x159a751c031198a 0x1f6c3b0811108be 0x32ec02284891042)) (q (w 0x296475181e106ee 0x1ff43cf88471472 0x22ac45188a10bce 0x1bcc2a289491d06) (w 0x14dc007445f8062 0x1a6c39d4ea38a7a 0x3a9e37485789d4b 0x2eba754c20302f9))) (q (q (w 0xc46234baf8062 0x227e018889e988f 0x1d7a656c0311959 0xc4004475f8062) (w 0x1d8601887608013 0x1daa574c03115d1 0xc43b1476b8062 0x1da601887688ec7)) (q (w 0x1f623eec0310fb9 0xc43c547d98062 0x1e36018878c8f17 0x25a215cc0310571) (w 0xc455249698062 0xc460188310954b 0x3382194c0310651 0xc43f94ce18062))))) (q (q (q (q (w 0x368e0188da28fe7 0x395271ec0311c79 0x4a44ee40318062 0x1f1c1394e55823a) (w 0x19bc4a94eab8ed2 0x9fc338864e92a7 0x1d7c3bb4ead8c3e 0x91c3b487bc8eef)) (q (w 0x3ac63838d8e9d5f 0x1dac26f4eb3821a 0x2f7e5e98bde9d6b 0x21fc1be86dd0c79) (w 0x228475cc7fd1d6f 0x57c2c84ebb9156 0x1c043854ebd8aae 0x3b06373873a9d7f))) (q (q (w 0x3b0e10082071215 0x44c762c10b1239 0x8cc2d286189d8f 0xb9417181da9d93) (w 0x3a6474d805a9d97 0x217c2f0405b82ae 0x8c7574ecd8fae 0x13b2767c35f06c2)) (q (w 0x3b4623f84811c7a 0xfb2769c2031b1d 0x2c3276ac2bb057e 0x2c361c688d504ee) (w 0x3b5e37d83bb1bf5 0x3b663ac87531381 0x132a76dc45b1d69 0x11ae235857b0056)))) (q (q (q (w 0x300276ec13b0af1 0x13424e4c0184c2 0x20e441184889dbf 0x3b863f288389047) (w 0xa723d6c49b0f59 0x642660c70b1982 0x2bf2771c18f01d2 0x8040bf4ee584d2)) (q (w 0x3ba613483769dcf 0x5ea775c20102f9 0x1e7c0bd4eed8226 0x1a5634a8aa49ddf) (w 0xe22778c2690539 0x3a126cfc3871b3e 0x3bd60458ef38262 0x12c277bc79d1c9d))) (q (q (w 0x1ac14e4ef988fe 0x3bf60388c3c9df7 0x2962750c76b1d41 0x2fc277fc37d0dbe) (w 0xeb41b84bf180aa 0x33266648a589e03 0x228451c88ab0ffa 0x3a462a78e909e07)) (q (w 0x1642782c54f1b91 0xd0c6564f0795a2 0x1ddc03a4f098682 0x1dde2438be880eb) (w 0x26925f4c7b90fb1 0x2b442cb49a58ede 0x1c414f4ad182ca 0x3c363538aa49e17)))))) (q (q (q (q (q (w 0x1f1a787ca391ce5 0x17944d24f118ed2 0x1a3c69d874b0822 0x25d45d38a050d1a) (w 0x27ac3368a0f0cf6 0x62a33dc70f0cf2 0x1cec510468d825a 0x1a2c347875712eb)) (q (w 0x19ee50c867b1376 0x97a4d2c053093d 0xd041af49bb806e 0x2816656863e93d7) (w 0x5ea298c7e30a61 0x44c5fa47e38206 0x288603884b8941f 0x1d8a5fac53f0c21))) (q (q (w 0x25d269dc7d904ce 0x28743a9868b0d1e 0x3bfa33dca190cf6 0x16ea020c0430082) (w 0x1a2e30a86130a7e 0x672347c0450ed5 0x1e343e04975872e 0x103c2214a1984e6)) (q (w 0x3bfe09b8b70943b 0x294236ac6d50c79 0xbc23b4a5187f2 0x38862d48e20805f) (w 0x5ea346c2270d19 0x11414e4f1380be 0x3c5e24480431e2b 0x397a674c5fd19d1)))) (q (q (q (w 0x14342c34f198406 0x3c6637f8f189e37 0x161a78ec75d0ac1 0x349a78fc76b090e) (w 0x207426f84610b7e 0x24840a98a149a4f 0xadc3ea88989e43 0x54c64c47d58d12)) (q (w 0x1aa431e4f23924a 0x3c9e2e088989e4b 0x3ca63ef88630bc5 0x178a795c5451c29) (w 0x1d647914f2d89b2 0x269c67489409e5f 0x3c52798c7591932 0x3c563b5858700be))) (q (q (w 0x17aa3eac6870fa9 0xf7471c4f3390d6 0x244c63a89149c73 0x265467489309e6b) (w 0x9d279cca771e6f 0xbae14d829f05d6 0x244a79dc53f0c29 0x1ac14f4f3d82a6)) (q (w 0x217c28687d69e7f 0x13d42e285e31e56 0x211c2a285650ace 0x17a479c4f419146) (w 0x3d0e022829a9e73 0xd227a2c05f0b0e 0x9d27a3c2490562 0x39fc124829d055e))))) (q (q (q (q (w 0xf7422242af85d6 0x27a479d88de9e93 0x19403581f91616 0x5ec72f850d00e2) (w 0x171422484f50b0e 0x1bfc37985650ace 0x211c455879f0a8a 0x25244508a391146)) (q (w 0x3d1246fce830bca 0x1efc78a876b1cfe 0x241248f449e2b 0x28e415987d50f76) (w 0x14342df85ea8493 0x21c474182b38b0e 0x40c3798e171e2a 0x228451c88df0222))) (q (q (w 0xd644a488ab0fa6 0x26e23eac6ff0a8a 0x54c4e04f4b8eaa 0x1c7444c4f4d922a) (w 0x176c7978f4c9e9f 0x3c54086824909be 0x44408186f31c2e 0x22ac3e988a11472)) (q (w 0x1bfc2a283591292 0x3d342ed84de9ea3 0x3ba47504f539372 0x3aa41ff8d1300e2) (w 0x1f547a88f530406 0x4343cf87fd0b7e 0x3c5474185870a1a 0x44408186f31c2e)))) (q (q (q (w 0x1f4c4508a3911be 0x15141ac89491156 0x1ef415747d58dfe 0x3d463b087690f82) (w 0x349c038847f0902 0xf4a7a9c5eb09ae 0xcf432a836d0d5e 0x338c30f889904c2)) (q (w 0x11fc24089b709da 0x17ac26b85c71a4e 0x3f43cf89b9122a 0x161c2868479021a) (w 0x385c78a88711d06 0x28e446f81110206 0xd6445587d31142 0x252445188470dfe))) (q (q (w 0x3d5633d86f30a8a 0x228c42382491ea5 0x3c5443885870a1a 0x44408186f31c2e) (w 0x22ac3e988a11472 0x3d4e37f85451292 0xd141888d5f053d 0x13b43b48899067a)) (q (w 0x349c038847f0902 0x17ac26e84d70b8e 0x143407e8f551ea6 0x3c544388e830b0e) (w 0x237c08881031c2e 0x22ac3e988a11472 0x228c42386ff06b2 0x357e37985451292)))))))) (q (q (q (q (q (q (q (w 0x121c7a28e7f1e2d 0x1ffc401875f0f76 0xa6a3ddcf151052 0x1ef41348ef11cfe) (w 0x234a3ffc7691d42 0x5f40fc82011e76 0x116c4d888ab0f3e 0x252445188470ac2)) (q (w 0x3cea414c6f30a8a 0x20a403588d3045a 0x245426f845b1362 0x1f4c70b8f151372) (w 0x211c2b083591156 0x28e474f86f31146 0x151437f89491142 0x1d640868f229053))) (q (q (w 0x17943ea8d5f1052 0x237c0818111021a 0x228451c85870a1a 0x3a0c2a286ff1292) (w 0x2b545a38f448fab 0x228451c88ab0fa6 0x3c5443882b29053 0x44408186f31c2e)) (q (w 0x22ac3e988a11472 0x1bfc2a283591292 0x118426b85ea8567 0x21c440e85870a1a) (w 0x228451c8e171e2a 0x1bfc1ac88ab0fa6 0x252445188470ac2 0x34a469c6f30a8a)))) (q (q (q (w 0x1f7418c829f059a 0x13742e38899068a 0xabc13180bd0bd6 0x1ecc3e087bd041e) (w 0x1d843b48ce30efe 0x129c240817d09da 0x1584469807108fe 0x211c3c1879f0566)) (q (w 0x161c286810d1146 0x1bcc70b8f1510e2 0x228451c81110206 0xd644a488ab0fa6) (w 0x2f621486ff0a8a 0xf6c4148cb31d41 0x1a1434389230492 0x21fc45587d306b2))) (q (q (w 0x29dc4d5420f9142 0x1aa418d82988493 0x1f741b8863d0482 0x100c200833d0dba) (w 0x1da41348ee906fa 0x339c124882908be 0x83c26f85db19e2 0x224c2c3887f0ffa)) (q (w 0x1f4c3798e171e2a 0x28e474f83591156 0x151437f89491142 0x14a40fc86108567) (w 0x1c451085bb02fa 0x1c242af82b3094a 0x1e7c0b8857d0aba 0x3f44548b1d1156))))) (q (q (q (q (w 0x25240818111021a 0x33c467382488567 0xa6c73f829c859b 0xf6c67389a68c23) (w 0xb361668753124a 0x33c41e48ccb05a5 0x18f435487530636 0x100419e86dd0fba)) (q (w 0x3ba43b4837d0806 0xb3422f848704d2 0x1eec10784f709f2 0x161c43f87fd08c2) (w 0x385c78a8893103a 0x22ac3e988a11472 0x158421486ff06b2 0x15144a488a3108e))) (q (q (w 0x37440be420f8de6 0x83c25280710b76 0x157438480bd0566 0x17943cf81710afa) (w 0x161c286810d01fa 0x228451c81110206 0x1bfc2a289491156 0x2f674188df0faa)) (q (w 0x83e00f84ab0eb9 0x143400f84ab1615 0x1714159c58702f6 0x259c37f8e83059b) (w 0x28e4455879f12e6 0x15942b384f51142 0x228c42385450de6 0x28ba169c0bd1292)))) (q (q (q (w 0x15942b384f5059a 0x1bfc37982cd8a8a 0x117e39e85408793 0x43448781531ae9) (w 0x264a05ec0bd05a6 0xb4e4be892d19d2 0xae61e582b91005 0x112451c898d0565)) (q (w 0x1a1c1a188988567 0x5ec166820f0d12 0x3c4c51c82b30b0e 0x159c27a84490b8a) (w 0x1bfc37985450aca 0x228c42388ab0f3e 0x3a0c05e89491142 0x1dfe3b483488567))) (q (q (w 0x44c3d9c759131d 0xacc05e811312fe 0x14fc00780b48f77 0x1a6439085bb0a66) (w 0x18540ed861305ca 0x8bc70083e30e7e 0x2c8464082e58cf6 0x15742be85e501fa)) (q (w 0x1eec38481711d06 0xace05e82b30226 0x1eee088806502f5 0x22ac3cf86ff0599) (w 0x25cc4b388a11472 0x211c15989610226 0x1bcc05e89491146 0x239c0a98908817b)))))) (q (q (q (q (q (w 0x33a447447d591de 0x33a449b480391e2 0x19ec63848299336 0x2a5c53e893091a7) (w 0x29f629c8d4491bf 0xaba481c5ef1205 0x187427687b50f92 0x26540958c728f93)) (q (w 0x2a5e33d897f1e6a 0x9a43ae80270535 0x3ad25a3c20f08fe 0x370a639c45d08f6) (w 0x8a4095894b07b6 0x32ce33d84291e6a 0x32cc4be8b311221 0x19bc5d94b318cf6))) (q (q (w 0x32ce3ac8a169767 0x2842665c3951131 0x24225d9c9ed1766 0xe22671c8ef14ee) (w 0x31d44d54d5f8822 0x3c5614386509ba3 0xb02791c155002d 0x19ec1c48407081a)) (q (w 0x17642ee8eb49e6b 0x6c68a45d9822a 0x6c011829e9a2b 0x1a2434388989e77) (w 0x3d4e3e082ea9e8b 0x23c27aac45b09bd 0x1f627abccf31c12 0xee41ae43138626)))) (q (q (q (w 0xb2414f4f598486 0x3d460128f508593 0x270206ac0d500e9 0x32cc4dc4f5b9932) (w 0x206423d84609ebb 0x178c42f88630fae 0x11fc7704f5f89ea 0x121430e4ee188f6)) (q (w 0x3b842308b0b102e 0x13d47af872f1132 0x3b843f08f4e9ec3 0x16dc30c4f4f88f6) (w 0x23844f689050a7e 0x244c1f189949ec7 0x3d9e11986189ecb 0x106a722c67b1c89))) (q (q (w 0xc543ec4f698cf6 0x175c41c4f6b8636 0xc641894f6d8bb6 0x248c55589b88627) (w 0xc6633d89011346 0x3d424f5c3b513d5 0x1cda7a8c47f0956 0xdb21dbc719076e)) (q (w 0x3cb27b7c34b0a4e 0x35414e4f2d89aa 0x191c7934f71847a 0x15942b384f518e6) (w 0x1bfc2a2833f1e8a 0x12e2793c47f0de6 0x1f627b9cafd0522 0x1d727bac29904c6))))) (q (q (q (q (w 0x3dde2b2856709ea 0x3c727bcc26906f9 0x20fa78ec4d51e5a 0x3df62e08f7b872a) (w 0x29ba46fc8df11e5 0x3dfe33d89091906 0x3e0608c82451545 0xee41d783111ee9)) (q (w 0x2bf27bac33f06be 0xe647b94f838522 0x17042f1883f09e6 0x170608b88650abe) (w 0x98c57e82ed0539 0x116c26f871b0062 0x90c2e085610956 0x170623d833f0a8a))) (q (q (w 0x158416384ab053d 0xd7c1ca8f7d0796 0x45c19f85450b82 0x1c5c7aa8560872b) (w 0x3b4444c83951eda 0x20042a2833f1e8a 0x219478e439588f6 0x3a5449643cb8ed6)) (q (w 0x6e60dc84308b83 0x70a38dcd031319 0xd146f88379072e 0x9a403a80d10626) (w 0x135427c8ea10ffe 0x8f43b1855f0eba 0x3d3c665836080eb 0x15147708c730686)))) (q (q (q (w 0x1a6c20d8cae81a3 0x19ec38f873b134e 0xe5e51285e50387 0x31ca068c48101a1) (w 0x161c20dc45b0902 0x179c400c1070a8a 0xe5e1cb8e829997 0x3d0a681c21d1215)) (q (w 0x2492770c5870086 0x24144de89a71556 0xb944734f1d8cf6 0x38960198e249e87) (w 0x1d641cb4f558c62 0x3dce2088cae872f 0x91458580d10b0d 0x34651c854506ba))) (q (q (w 0x24244d584111841 0x3441d68a6f1382 0x34627a823d0bd2 0x179479b8cc3195d) (w 0x3a543738d5e9843 0x24244d5894502a2 0x3460688c211382 0x26e450f8e0d1345)) (q (w 0x342610c67b1202 0x15142b285670b8a 0x3a947b440d19842 0x3df638f8caf1c1b) (w 0x3e167be8f6514dd 0x24244d58aab1251 0x3e147c3c67b1382 0x1bcc2f280d1022e))))))) (q (q (q (q (q (q (w 0x228474180bd0dfe 0x228c42388ab0ee6 0x12da068c3971292 0xf041ae439780c6) (w 0xd0c3b54f858486 0x3e2e7af85869f13 0x226428786410c8d 0x20f479384df04c6)) (q (w 0x1da47bb876b0062 0xecc0dd87870012 0x3e0443f87fd1152 0x2b5437f88a11e8a) (w 0x13d419f83610b8a 0x151437985650ace 0x2a8c12188a3108e 0x3e2c4a488ab0ee6))) (q (q (w 0x211c2b285670b8a 0x1dcc7c08a391146 0x1bfc4508f451156 0x15144a4833f0de6) (w 0xfec7c184b68767 0x20fc286850b0796 0x22642e388710bd6 0x22c47ba8f7909da)) (q (w 0x228c42387d30ffa 0x22847a288a9163a 0x38f408b86f30dfe 0xecc08387630ed2) (w 0x8f42a2833f15aa 0x252445587731f02 0x3c9e1348ea0907b 0x17a4665858706fa)))) (q (q (q (w 0x3dd6083833f0a8a 0x3b9432082f50d51 0x2264768864704d2 0x136426b85c71a4e) (w 0x151419f8f4510fe 0xe6441f42f59126 0x2bf432084ed1132 0x2262449c33f10fe)) (q (w 0xa44276835f1ef6 0xf2c25b889304d2 0x17ac286850b0a1e 0xd7a1e5c871067e) (w 0x1a9c2028df1161e 0x9a477286810c82 0x3b4430d86470c6a 0xbd46938899094a))) (q (q (w 0xf2c26c84d70b8e 0x1da471e811710fe 0x11640838009100a 0x151419f8f451eea) (w 0x3c9a1e5c23d1472 0x15142c3837d072a 0x1d8c71e833f1472 0xf2c2b08f2d020e)) (q (w 0x1f4c3fe8709107a 0x22a458e88a3108e 0x45c37986ff1142 0x3a0c1d98e3d10ca) (w 0x2b5445587731f02 0x3442a28949067e 0x1d32068c0bd047a 0x1d4c78e43958822))))) (q (q (q (q (w 0x211c64387550767 0x3442a289491146 0x3c6c26f43cb817a 0x136611e85451c7a) (w 0x201624080630969 0x17141b08f610b0d 0x321c51c85650ace 0x1dcc7c088a3108e)) (q (w 0x1bfc4508f451156 0x15144a4833f0de6 0x224e1348640907b 0x98c57e82ed1ee1) (w 0xcfc12180a10062 0x28611e875f0ef6 0x1c64050872f06bd 0x83444984ed1132))) (q (q (w 0x143c2f484b10eaa 0x3db4286850b0a22 0x1f4c3fe855f0bb6 0x22a458e887f0f06) (w 0x3d144518847190e 0x38f437986ff1142 0x41c3af87b10ec6 0x151419f8ad5107a)) (q (w 0x22ac3b98f81047a 0x1d4c17a40a19292 0x41c3b488470ffa 0x38f445587731f02) (w 0x228419f8ad5107a 0x228c37986ff0a8a 0x21c42f5420d9292 0xc464882f685eb)))) (q (q (q (w 0xd7c12182950522 0x1ff42f2823d0dfe 0x143c288833f0ee6 0x2bf41768298852b) (w 0xd6c1e187dd04c6 0x226438a8719052a 0x118425b889309da 0x1354286850b0a1e)) (q (w 0x15847ba820d05ea 0x38f43b4881d0142 0x2f411e883d020e 0x28e43e987fd1d06) (w 0x3444548b1d10fe 0x1dcc7c088a3108e 0x1bfc4508f451156 0x252419f8ad50de6))) (q (q (w 0xaba050c3cb0a8a 0x3462c38e730956 0x22741c5420d88c2 0x25f214ac99511e6) (w 0xa5614a8c190492 0x218c2f181bf085e 0x98411e829f0fbe 0xd241cd83930536)) (q (w 0xc013801f0042 0x1f1c40b820d0032 0x1bfc3f087d70f7a 0x1f4c51c833d047a) (w 0x13d42e288ab0f56 0x228c42385650ace 0x3c6c2a286f31292 0x6fe2a28a390dfe)))))) (q (q (q (q (q (w 0xe5a106c7bd1e8d 0x1f84230850d0a16 0x4770820d1036 0x171427a81bf000e) (w 0x211c58e85650ace 0x22ac45188a90fa6 0x151437f86f31292 0x3a0c05e8a39047a)) (q (w 0x1d6461041bf8142 0x2522157c0bd142e 0x6fe15781bf1142 0x3432157c1950f0d) (w 0x99418b8311175e 0x84175829b053e 0xabc3b58027003e 0x1f1c43385eb03fe))) (q (q (w 0x1f843ed84df1e52 0x17a4798426589ea 0xa7a132c23d04ca 0x2f413242ed859e) (w 0x22ac3d587d31152 0x1bfc0df88a11e8a 0x15942b38e830b8a 0x1bcc4a488a3108e)) (q (w 0x12042c342658a8a 0x417bcb0b05eb 0x478d82f68623 0x25f47b9897e85ef) (w 0xd2c5548994862f 0x26aa1a4c6e7062e 0xa541a489930696 0x9c00f829b04c2)))) (q (q (q (w 0x17ac157876b0032 0x3ca443385e5047a 0xbdc13287db09be 0x159c2e2856509ea) (w 0x3d1445488a3108e 0x228451c86f3037e 0x2844a488ab0fa6 0x151405e823d1d06)) (q (w 0x3ce464e42958dfe 0x99414a85e905a6 0x159c2e284f505ee 0x211c51c8f450aca) (w 0x1bcc4a488a31142 0x2f411e85450dfe 0x6fe0df80a11d06 0x39fc2c384871e2d))) (q (q (w 0x4542ec8ee1100a 0x3ca43de8821020a 0x157c2a287e10fb6 0x52c0aa887484cb) (w 0xd2c5c28b4118e2 0x19ec4c989091356 0x17a417b8eb4852b 0x1f1c06842d38bce)) (q (w 0xbdc58580d18f7a 0x179c2f480251306 0xe5e33d8f6e8693 0x1d6407e8295134e) (w 0x3d442c3439b8f66 0x26521e5c23d0a8a 0xe6c18b8f571ede 0x19ec07e85e5052a))))) (q (q (q (q (w 0xbdc3f080d08737 0x8f42a2802508b6 0x346012823d1616 0x1dfc57a82411dc1) (w 0x8f415b8f4501ca 0x18aa15bca3901fa 0x4142ec442f8dc6 0x3a0c05e839a8a23)) (q (w 0x208a0dfc1bf0142 0x161c134834718e6 0x15142f48b5d1162 0xb4c1a382ae8737) (w 0x24b438f8e948bb3 0x261422e8f8b0bb2 0x1ecc4bf8dcb0b6e 0x8f437f88ef131a))) (q (q (w 0x22a44508a390bca 0x15942b384f50b8a 0x228c42385450de6 0x32cc1cd45e39292) (w 0x1ff437f8b5d04ce 0x17144508a391156 0x1bcc2b2856709ea 0x252445188470a8a)) (q (w 0x11745a384888737 0x1f6c2ec88210006 0xe6c38d82f71e52 0x1f4c37f85e90b0e) (w 0x22a44508a391156 0x15942b384f50b8a 0x228c42385450de6 0x1abc57340039292)))) (q (q (q (w 0x28442eccaf10737 0x1cbe33d871f0e7e 0x143c449877b8eb2 0x39aa3bfc5e50a1a) (w 0x21fc37f877f1966 0x17644db47b19142 0x176633d8a7714de 0x39ac286850f1126)) (q (w 0x143e2f2823d0e36 0x1dac013801f0535 0x1ec428747db9cfa 0x228443f86ff0bc6) (w 0x15942b384f50b8a 0x228c42385450de6 0x143e11e80031292 0x1bfc2f1cf1b1cd5))) (q (q (w 0x287c4508a390f63 0x171427a80030a1e 0x151437985650ace 0x25244518847047a) (w 0x9420d8ea08007 0x2ecc00d84b88a1f 0x99428884f30d56 0x1d6450b850f0ac2)) (q (w 0x32ec130826704d2 0x8f437983ff16ba 0x211c45587d30ffa 0x11e44548b1d1146) (w 0x25244508a390b0e 0x106a288c5450dfe 0x16dc4888985020a 0x263439f8dcb07c6)))))))))) (q (q (q (q (w 0x17741f189108fbf 0x1f7c2b082650e7e 0x23bc4c6897f0e3e 0x3523efc23d0a8a) (w 0x1ffc03a81e103ca 0x121c27884f906ee 0x1764169841b04d2 0x8f453b8f4d020a)) (q (w 0x1f7c3c187ab0ffa 0x179c2a285870a22 0x28e44548b1d0bd2 0x1f4c45188471142) (w 0x1bfc2f289491156 0x35600180250de6 0x39465d84011e9d 0x179c2f482d31616))) (q (q (w 0x1f860128a390b0e 0x19ec1198c33087d 0x240470489b8900b 0x29dc2ee8f4c907b) (w 0x20f406a856104ca 0x8f437985110fbe 0x211c45587d30bca 0x3f44548b1d1146)) (q (w 0x161c2f385e90006 0x1bfc4a488a11472 0x2e406940d58a8a 0x239463180e30ffe) (w 0x64429f887500ba 0x16dc6b886171b06 0x13c422d84f913e2 0x179437980250fc2)))) (w 0x22ac3c187d30ffa 0x28e42c385e901fa 0x151437f89491142 0x2e64c98233143e)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,168800160675827558414922192547973473435668),(2,1491011),(4,1805979735667294212),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(20,7674638256168252850309),(23,954875284611965065),(24,3456776136663042996694436503304038080326025220),(32,103374595089849082835968007),(45,67103352950436192794558599),(58,70116664155207544617298109233376853163344781099317570376029045533984119898116),(80,50779349004302458756177961),(86,539803820480350808250998997125),(92,12655820299596617135071187381200589662436889576264408196440085),(94,6198651001501764984857),(99,71939277553794800009076881),(100,67103352950441143683924100),(101,131401304367238),(104,140705504551289735670679442730232514241424454532901145240657920021),(106,2821213067774799654962683283682565703980015640),(115,15975249690491451768851),(123,1130525566757953671),(125,959366236768223379),(132,10330320812410021150725),(159,954848893111279751),(160,954862087519273109),(163,99517144965267),(166,7969961813278951940243),(169,16980025501),(192,972894630990749843),(204,2474681780119004701627357191184404),(208,9224218816401206665373),(211,139104060186797),(215,292182261315754679271227121690),(216,15973466271),(220,792301272474824569175759085589),(223,415985334364876313903940157481),(225,139103119999030),(228,837758051981418645),(248,67102393472023290916814995),(262,122103500263652727929847812),(263,22972210321121080456060934),(268,6235715653377287422097),(284,1261096415543894036),(285,8523364151435908554902),(286,548888),(287,106115422920873),(291,1315075283132653572),(292,869294795788353590),(296,8560104494653659848837),(306,140707112580484290235494099264703645753694404048372989579965571093),(312,10846928735012546469897),(313,10847144907794660253702),(314,10847144912193109417990),(330,9297825614067810074648),(339,8560081976655523119113),(343,129660319644894093098778643),(345,50779349004302458756079641),(347,20741358745391370420652205712525019521766308894420976768557060),(348,307041168638452088749129302044),(356,89464532510089730620424200),(358,465562775817031554876993813644601127542804),(361,3813588059840121228646197381277447744338935812),(370,5132063715086637315819705837224084),(373,6004321182859828938078344638955526),(374,89464532510091380156342280),(375,7261870196598804012843447135625254),(377,1648378493358686247),(378,12618104419007622356999),(379,465525886210952299325604125446374928433159),(390,71937838568131166416920721),(392,465525886210939919018332421477518451163143),(393,14610298719827592028177),(395,9335052399374651277364),(396,481920348124839960),(404,277330607695589446404865884176),(412,105564995911824),(413,127006546518191),(420,17175964911046110311362236162843403458108513685511467790753813),(427,100067639189659),(430,1387141674136010772),(435,9150274193224595308596),(443,170428463505446),(447,170437120548902),(458,137453853221047),(459,139100503318676),(461,139103724880047),(465,1053960523794817159),(467,1396220895764602930),(468,1040449724912705683),(473,4612230989170295930904),(475,114852565071885135562367005),(484,56831393532353391051539793896146149396),(485,2096675404180411063731399168869479410761895604092896690182),(489,1053946228801650845),(499,10330307299411780313096),(503,9298023808193998979227),(504,1135012671898681500),(507,35062058781549237465686036),(516,1053948428495978655),(525,2150158273491421285300415744196626),(535,138004548878532),(547,16980123821),(551,26374619235),(552,108311694327940),(553,109411205955716),(554,116008275722372),(555,124804368744580),(559,941364485729796240),(560,1459208065542299652),(561,1459212463857246212),(565,7969952820925856006277),(571,954875284611965060),(580,12027736546106405347334),(582,1044962122311262409),(585,16913375373),(588,1032478869355459468289500438581),(590,963883583378350214),(591,1035941177416278150),(592,1035945575462789254),(593,1035945575865442438),(609,1139540462594072772),(620,3813588059840121236075349106337159057070268422),(621,14698561690),(623,15053020595190753755202),(625,112709740839044),(627,113809252466820),(629,120406322233476),(630,27381252195),(647,1182078345683406502083690742530483288358928390),(649,129661352860747545828704270),(659,1139539361270259893),(664,277330608654923736974124138512),(685,981902380739747986),(689,1531274456545656852),(693,106114684543129),(705,188022797295686),(708,3468379737510031597576),(713,569517707998579924663146971289),(718,16711868629),(723,122060287500445),(725,118210990170247),(736,1126006021794725918),(738,12544308439912179998740),(741,126035018123768025208995866),(748,1139532763662958656),(753,56826890406610388101270034844528164894),(765,972891332455694495),(776,732948758678933967724783665156),(782,26106183779),(784,1544799547535319090),(803,27112816739),(829,235),(831,136903694819497),(837,74961592134362615101194385),(838,7969952812676565639318),(839,15089756444154457636868),(842,20771479616327491572077834781940203566),(843,1639371844329504812),(848,138554371571884),(852,1648379043718479918),(853,163423802254450952530827460612),(858,131407076245678),(859,940872213290279999756806357052),(867,170432154550327),(874,108203399286036679835312166),(880,129359564235807841105625138),(905,16711876777),(909,68176902094900),(910,1819522427433730106),(919,1139532763663040614),(926,14027448510),(942,22972247214609227875139588),(943,1751936540138848260),(944,1769950938648330244),(945,1787965337157812228),(946,106115489980583),(947,15237379927543069704211),(948,1823994134176776196),(949,1842008532686258180),(950,8633900484744352809108),(951,3800452665382795665449),(952,3514653),(953,3547445),(954,1860051520981450790),(955,886468435639809360009598648327),(957,9335052399928232689729),(959,487326389937566333061641458785843428122665),(960,3481873),(961,3547409),(962,15384953880132746117139),(963,15827675737901775355923),(964,15643208297164679839763),(965,1751958533056086060),(966,1769972931565568044),(968,3219733),(969,3252501),(970,3318037),(974,3514649),(975,3547417),(976,3318043),(977,3350811),(978,3481959),(979,3416349),(980,689132664120836148),(981,3547421),(982,8523395679382683246727),(983,3547423),(984,56826951253839199056281306686282022942),(985,98964167204916),(987,3219749),(988,3252517),(989,1261054627659587589),(991,3350821),(993,3252519),(994,3285287),(996,49183545467210357991900559577781944324),(999,3481897),(1001,3547433),(1002,684615316571127832),(1003,14352044320389790793794),(1004,1783483730447679532),(1005,556753465871377419680938933445566419746822),(1006,1819512527466643500),(1009,1261054626585796616),(1010,26643054691),(1011,186922681524277),(1013,2531609),(1014,3121461),(1017,51509978423473141575737715487458508804),(1018,2548009),(1022,3547447),(1024,465525886210939919018443079420114079490069),(1025,1139494272232570904),(1026,869298094323474580),(1027,3350847),(1028,1139538264241643693),(1033,3547457),(1034,3187015),(1036,3285317),(1037,3318085),(1039,14430150857),(1041,2150187984958800258232302042628102),(1042,3285319),(1043,3318087),(1044,1139520661719793694),(1047,3481929),(1048,15827774833589406449672),(1050,3285359),(1051,8634116662475879710870),(1052,14610298737421724516418),(1053,126035018231867610875183154),(1055,1837536825943212090),(1056,3318111),(1059,3416405),(1060,103065538357668497993728060),(1062,3514709),(1064,2810153),(1067,257522661221316976362241056806),(1069,972895730971967647),(1070,756685010740740136),(1078,900800198816596040),(1079,954843394345042004),(1081,864771401797632064),(1082,1134987379439861884),(1083,80273342496880),(1084,981902380337037398),(1085,819735405523927094),(1086,1035908187637710950),(1087,3383655),(1089,120411020517536),(1095,684627416702812184),(1096,810728206269186100),(1097,886400735498763035595321565225),(1098,3481969),(1099,657604719426961424),(1100,124826092412252981700476978),(1101,1139539361538695328),(1102,7084373967159050666048),(1103,419247152002633912475140212974033521770502),(1106,972894631594926281),(1110,1117012568181407864),(1111,9150409303414520447096),(1112,11437373174605322534943),(1113,8560329705973257527465),(1114,1139529467276435661),(1116,3416445),(1117,128657827397767),(1118,36574359943351278141587476),(1120,99517144924307),(1122,900803498021822473),(1125,116010624778388),(1129,100617462055062),(1130,1053942930065424534),(1135,864730715168948248),(1141,118211795820692),(1146,117111478493331),(1147,299617156656046276470695698461),(1153,1004415980292735000),(1158,16980304062),(1163,15385107008019447037972),(1164,8486403092793753395252),(1178,711649014467035166),(1187,93998336402091954316001318),(1188,1693419987324821589),(1189,869294244422172825),(1190,1697921934396112934),(1191,9335052405979909374110),(1192,574474002033391393989526339718),(1193,130857387614409),(1194,6752269527285920596103),(1195,117112082866324),(1196,118761685786777),(1197,4706091024657542299553403883536518),(1198,14430101705),(1199,15384967400829514850324),(1204,983027758704023976658424315908),(1210,10404369016175280226331),(1217,122407650373614628820762655),(1227,569519521424225367597751271558),(1228,959366238378991749),(1234,1035941177416278159),(1239,1540297599323136085),(1245,810742502202318997),(1250,287228385649131817761157406740),(1251,4464535454786058362900),(1252,6752265019837868179496),(1254,138004749852849),(1255,8560158541147924627616),(1256,1130525565012910257),(1258,522464290515714068),(1260,122058744250528),(1262,1116972980930379896),(1264,14429986975),(1269,11363757363134139375652),(1276,981901280825409620),(1282,32702415023542671729326757736682564768141433520132),(1287,299617156656046268773577433113),(1292,262474118076930293647676858374),(1294,869295345208918175),(1296,99135754491495030840434713),(1300,1035927977974374454),(1301,104465887043734),(1302,846776247090651269),(1303,1540295950055694421),(1304,128655814025388),(1305,11363577188362450542617),(1306,869294245831483545),(1307,972895731106570438),(1308,3383639),(1309,12654934849062871531528),(1310,3383607),(1311,35665599322623819349434388),(1312,35666447904377508301373465),(1313,15973728467),(1314,65892360838755939798630540),(1315,2810137),(1316,1265576372786094162),(1317,292182262238213492791027376145),(1318,188022797295667),(1319,138003206545556),(1320,15972687935),(1321,1396180759832092725),(1322,2072812),(1323,12544308438262644121620),(1324,1540278906820018231),(1325,1540278907021344823),(1326,118211393167510),(1327,7969952822025367494789),(1328,93091568025196665124397081),(1329,11363568183911840456729),(1330,129754452688948),(1331,1134995625105424414),(1332,869295345141883030),(1333,119307280253000),(1334,119305065267224),(1335,2072764),(1336,117112082702489),(1337,35062649212482430412857364),(1338,1116981226327506974),(1339,16980123829),(1340,12654988898856275050516),(1341,2072637),(1342,981899631557943408),(1343,14497095839),(1344,16980025517),(1345,7896134311184066854984),(1346,2941271),(1347,15237506058024617959494),(1348,100616455315606),(1349,100617260621974),(1350,1049422284114690072),(1351,1062973770363863209),(1352,8560329705974398525606),(1353,7084351452459381030966),(1354,8523368657784919367830),(1355,58034084720763887610658844),(1356,16980476092),(1357,11363716799950899027988),(1358,118210990096519),(1359,1053948428160475305),(1360,972894631259349140),(1361,11363739315200122454036),(1362,262470492037476332793191841836),(1363,117110606307475),(1364,139104999710901),(1365,1053948427958984857),(1366,106114684674208),(1367,16979976351),(1368,855784545856962695),(1369,106113543618702),(1370,104465886789779),(1371,139104999612573),(1372,1139539361203101870),(1373,1053947328648847525),(1374,3416373),(1375,10367592619970448998420),(1376,12581201908815595192340),(1377,69822882570179408582328452),(1378,529893651406141811864989008023),(1379,810736453880905780),(1380,963858841211682880),(1381,13909367499717016698900),(1382,8633945524590527905937),(1383,138554371571901),(1384,8191322751510859006111),(1385,139102919516314),(1386,13909236889828251287559),(1387,1126021967331434643),(1388,83571004416024),(1389,972894631594893460),(1390,1044959372391325892),(1391,127558517137613),(1392,2531625),(1393,1044959372659728548),(1394,11363716812595618291732),(1395,16980492510),(1396,262468981064678267941168398340),(1397,103366375415981),(1398,9298212983020935807172),(1399,9298226493818341236872),(1400,1139539361270243502),(1401,11363716799950899028004),(1402,100617461989524),(1403,1139538264241840324),(1404,1139538264241840292),(1405,99517748903997),(1407,103366241173677),(1408,1139539361270186141),(1409,1126024165750956215),(1410,3514711),(1411,2810167),(1412,26297272838392927807021076),(1413,262470492037476336092465086468),(1414,8633932011042128601238),(1415,127558517030949),(1416,1139534965237235890),(1417,127549993164837),(1418,1121527164670107874),(1419,1396163717401862197),(1420,16845750444),(1421,1544799547065516070),(1422,3514697),(1423,1053948427489239197),(1424,810733700538114069),(1425,103366375415972),(1426,15975348768584749072392),(1427,8634116660276118233255),(1428,6936818032816711508108),(1429,11363577185613537116185),(1430,136354877857879),(1431,99135754459968184181399577),(1432,7121132345661870997532),(1433,1053948428361834670),(1434,7084401004151520624668),(1435,9224371956382669463709),(1436,120410617405597),(1437,1044959372122628260),(1438,7379400237759766667285),(1439,103366375415941),(1440,99517749108884),(1441,11363577184513824161817),(1442,257515709381291294091886362632),(1443,3300651863962746538902743577775959869596254214),(1444,756683907134595081),(1445,1139538264241578148),(1446,841869352750263210856522858516),(1447,2793753),(1448,35061985084649331677667348),(1449,2810165),(1450,2433305),(1451,3210102802481504731174),(1452,35062243352584859074895892),(1453,287229897544375165541547147272),(1454,11437373174605322436639),(1455,16980492478),(1456,10367592616121956859924),(1457,1396180759362314278),(1458,1044959372659425413),(1459,1130533811484336284),(1460,7674638256168252850185),(1461,10367606130769331109908),(1462,180871810457608),(1463,999917878424895633),(1464,118761551200389),(1465,14295908553),(1466,762635447248204008602091298866),(1467,1126024165952250003),(1468,35667591746645609616678932),(1469,122060220833942),(1470,124258908332187),(1471,905316444572688532),(1472,118761014763680),(1473,76169411045732989051043988),(1474,99517748904069),(1475,972895731307806868),(1476,113260906135695),(1477,1337586683192967176),(1478,257506036793998641153001553928),(1479,279796513545776008663348224020),(1480,89464679944432381115809817),(1481,16711876809),(1482,2040009),(1483,1860038328989442086),(1484,8633945525689905315985),(1485,6715317451105014849557),(1486,102763306875727298473205780),(1487,12544348967910376710169),(1488,9335178529309598326962),(1489,1139539361538678944),(1490,1053948428294553745),(1491,2040023),(1492,139100369068205),(1493,99136086640974748803276808),(1494,12544348966810663755796),(1496,2040021),(1497,891803993201492040),(1498,136904701427878),(1499,963857191877664901),(1500,8523413684433733386406),(1501,869295344672047248),(1502,8818412966426128416912),(1503,9150490359409638965264),(1504,136902083264576),(1505,120411020517574),(1506,972895730301067411),(1507,9150553435095270719608),(1508,869294245495963796),(1509,137453383458999),(1510,900799093062967305),(1511,869298644079460476),(1512,2040039),(1513,1053948428361777309),(1514,16778772575),(1515,16778772639),(1516,129757540024389),(1517,74960817064825511073480744),(1518,33249297426088229769625638),(1519,1053948427489362077),(1520,1121524412534292534),(1521,109413689344135),(1522,74960337616136971368841336),(1523,6936754985170774499476),(1524,1319612968828518444),(1525,1116958685332824105),(1526,1071984270166646959),(1527,2039961),(1528,972869339471618183),(1529,8633945521841279074461),(1530,999917878022242449),(1531,103369909891609126480044117),(1532,69520245214845787398537369),(1533,869299743522979870),(1534,8597155632980245651604),(1535,136904633532440),(1536,1071983720074371111),(1537,16711999704),(1538,972865490711134341),(1539,16711999641),(1540,869299193432563872),(1541,12751593567),(1542,138001327235220),(1543,1044962122310148135),(1544,1040435979809603759),(1545,1004422026868801712),(1546,1544801199621595221),(1547,869295345209041056),(1548,106115154460838),(1549,106115154485414),(1550,7674714824508743729288),(1551,855784546662260883),(1553,138552693170293),(1554,819750800968704151),(1555,105014636109975),(1556,963880278937100359),(1557,103366241132692),(1558,1139516820744831124),(1559,6896633338210592205112012689809490),(1560,1044962122310688903),(1561,8633945526239661129876),(1562,36574286079820937403113480),(1563,106115624206489),(1564,9150287690829337960533),(1565,124807187701924),(1566,12101951378660031799304),(1567,99136086640974748669059080),(1568,124806717800596),(1569,137451705606319),(1570,130306625085600),(1571,3166850113202627131669033295454382120826470417),(1572,118761685827734),(1573,1017921279804940452),(1574,106113610014781),(1575,869295345343258784),(1576,1040432131183132807),(1577,106115154444448),(1578,257522661221316978011508498470),(1579,99517749076116),(1580,9298023808193663434908),(1581,136347831435329),(1582,131403921899695),(1583,139100503294127),(1584,100617462079638),(1585,1134986279256465449),(1586,105561505865792),(1587,138551350992960),(1588,118761685926038),(1589,963870386419851397),(1590,99517748945029),(1591,869295345141809302),(1594,106115154485398),(1595,1053948427489345695),(1596,104465887043719),(1597,102763306898245296610058260),(1598,1139539361538695313),(1599,98964436099124),(1600,138550545686580),(1601,1139539361538744494),(1602,106115490046112),(1603,12544348966810663952413),(1604,1135011022027219100),(1605,117112082432069),(1606,7969952822021810364549),(1607,71939277549292849649205350),(1609,11438107347660474605618),(1610,170439201480759),(1611,138546787590209),(1612,16912425025),(1613,109959283810345),(1614,9297717489193711812632),(1615,138004548583588),(1616,139104060211364),(1617,1053964370273730719),(1618,841875394796600938701922123796),(1619,7047444454062500708488),(1620,103366241173637),(1621,3394583752916427022356),(1622,2150190453584585897409895756611588),(1623,16980361406),(1624,1053948428160475281),(1625,8121049153),(1626,16778125407),(1627,1067469673342738564),(1628,9150454357554480742416),(1629,1396180759832092691),(1630,968380035039117471),(1631,968380035039142047),(1632,299617157098853683939135242248),(1633,106115690315806),(1634,1261054627055607827),(1635,287229897544285106193853259796),(1636,103374595089849083843035191),(1637,3813588059840121228647103964961694275439157269),(1638,139102650900639),(1639,139104999710877),(1640,139103120777415),(1641,972894631594729605),(1642,981897982156210240),(1643,11437512780695877263367),(1644,62871559003799854209179781),(1645,869298093987979421),(1646,53199119357155448965939336),(1647,539798683504857145659517714572),(1648,32038895686789422668677150),(1649,869278299288141848),(1650,9150553421901131186296),(1651,103366375415956),(1652,16980041887),(1653,108203214755541697383784486),(1654,9298127387684947132540),(1655,170427993694255),(1656,869298644079050780),(1657,1139516820879220884),(1658,1697874653382606856),(1659,36574359997418661516353544),(1660,11437841578103627202598),(1661,11732683208822041722910),(1662,1139516820879220900),(1663,106115490046128),(1664,16980082867),(1665,725165312181518364),(1666,8781650096413811916950),(1667,89464348038143194538647559),(1668,124825944802264998271008806),(1669,118211795779732),(1671,99135754491495030974652441),(1672,108312969494662),(1673,1261030437799796743),(1674,10920940888539839766533),(1675,76170185763930494244798588),(1676,10367538570177045364744),(1677,869294244422172820),(1678,999917878961922198),(1679,70730204196258027646017668),(1680,869298094457880751),(1681,614085362838499057492575682680),(1682,118761216024733),(1683,555397317357814417323872554587398131433476),(1684,10367538587771379154952),(1685,959372835784401053),(1686,89464348038150891455676424),(1687,15680200863405396230152),(1688,1071984270166966470),(1689,2941239),(1690,1932061834005872648),(1691,31433842382079912250122248),(1692,1126021966526472382),(1693,17613609726801645310645872814238875652),(1694,138000857333908),(1695,103366241099924),(1696,869294244891959444),(1697,108202698242201285109932073),(1698,119860593524848),(1699,959376134184804486),(1700,968391031363379333),(1701,70126220951332925597876358),(1702,8560262142083443769477),(1703,7969952822025031950483),(1704,137454390329550),(1705,139103657771214),(1706,8191327264457543311495),(1707,118211661054084),(1708,7564011834922329342097),(1709,53198639737299335484866695),(1710,12544348966810663755801),(1711,106115154460822),(1712,855784546461147305),(1713,1396151622304055327),(1714,117110136447123),(1715,981886983952621719),(1716,981902380739747991),(1717,16711868569),(1718,999917878425231520),(1719,1035950524204638342),(1720,7969898762884168753285),(1721,92367366332456),(1722,138549740380200),(1723,114852565071885135562563644),(1724,16980082861),(1725,980480550969046753614878007362),(1726,7785431306752970793092),(1727,108203214796074095909396553),(1728,12544321962256001310740),(1729,972865490711117959),(1730,1044942877837525140),(1731,8191210151072196845702),(1732,120410819035284),(1733,16980099167),(1734,756671264898752552),(1735,35666780058377317022638100),(1736,122059750908061),(1737,129757943226564),(1738,117110136520837),(1739,1540287703718486101),(1740,14295834772),(1741,131407076384942),(1742,1540287703718486089),(1743,8486358058452854882472),(1744,16980123805),(1745,465525886210949823445525536671426889138180),(1746,103669742931986839857840166),(1747,999919528296767638),(1748,1053964371548692637),(1749,1053964370877759660),(1750,99517748977797),(1751,106115020243117),(1752,53198824209243672341971077),(1753,869294245160124456),(1754,122058542817455),(1755,70729281750959153810415793),(1756,708130115659372115452030607389),(1757,841853937175216225655544520786),(1758,100617462063261),(1759,122060287893705),(1760,118760745992337),(1761,70729281737444505093890196),(1762,3088695),(1763,137454457340082),(1764,118761551708293),(1765,122060287778969),(1766,887312492832915590),(1767,1261037034869596185),(1768,9298028307393566179382),(1769,13959954591),(1770,2039913),(1771,188022327369783),(1772,972894630990553221),(1773,8191210148874247463062),(1774,26297272838392927807053849),(1775,120411020066971),(1776,1540287703248609299),(1777,139102650900663),(1778,999917878962176135),(1779,118761551200403),(1780,130875555151731544973287449),(1781,1044962120633229447),(1782,972894631594533017),(1783,8560239617486827618436),(1785,1693419988264484949),(1786,15973605566),(1787,972894630990479507),(1788,13872496543863465910313),(1789,93091568137790504300855325),(1790,8043649714781443809426),(1791,8560329682331811217544),(1792,139104060186781),(1793,1139516820744904852),(1794,127558852575396),(1795,118761685426323),(1797,1535794001306615912),(1798,139104999694519),(1799,886400735498763035597200875593),(1800,7969898751338826875015),(1801,7969898763983680381063),(1802,1697921936543858758),(1803,544999333566275651),(1804,106115154362518),(1805,1040432131183288470),(1806,118761685434515),(1807,139103389237426),(1808,7933005268139679883414),(1809,905316444572688534),(1810,98967322140813),(1811,100617462030484),(1812,1135023667215736916),(1813,138555109671032),(1814,1261054628464951321),(1815,8560113501852780404871),(1816,8523395679932774531204),(1817,103366643851433),(1818,591805464962424588981524570308),(1819,76473782327400012070461461),(1820,1139514621720789020),(1821,127006882062505),(1822,15089819494550180372486),(1823,14161526943),(1824,1053962173599522951),(1825,126451958227017),(1826,139104194322604),(1827,1693419988264484917),(1828,103374595089852933274583095),(1829,1860038328989499447),(1830,1139548160383246510),(1831,1261037034802487321),(1832,118210789040281),(1833,1017926228882333860),(1834,9150292209824074612856),(1835,16040902799),(1836,954862087519248519),(1837,3468379745758382317621),(1838,1044931881915711621),(1839,36574359997418661516353556),(1840,14462706763836066160646),(1841,138003005079700),(1842,2039977),(1843,869295345343258793),(1844,14497210528),(1845,32040039506528530462162974),(1846,118761148915865),(1847,1139516820879220905),(1848,14698586313),(1849,1540287703248683081),(1850,1540353676026765394),(1851,7859258841836291530886),(1852,999919528229519510),(1853,31058303747765227422242107913627348262702691696644),(1854,1396180759362191379),(1855,1315079681783144452),(1856,101552757571491347288137769),(1857,544992735825420373),(1858,959372833770864776),(1859,76171071275208273185276037),(1860,117659958976631),(1861,1126026915335356591),(1862,136353804632183),(1863,118211594469526),(1864,14430150852),(1865,13893181600),(1866,16778797215),(1867,1040437629077045417),(1868,999917878961823879),(1869,999917878961578119),(1870,1040451924943102153),(1871,12618104421206981230623),(1872,252563344724350999821138575364),(1873,1053962173599064197),(1874,16980590765),(1875,124808865546388),(1876,1261043631872221192),(1877,252559716987521837668862312452),(1878,130857387352233),(1879,19948899517284195091136516),(1880,28412966877248818111520788),(1881,28412966877248818111553561),(1882,262470492037476332790507159556),(1883,1022632168554671295363698581542),(1884,1072180899965941583060912234534),(1885,113945612425733335698300966),(1886,999917878961954963),(1887,1693419988130267191),(1888,16980476083),(1889,711654505246302225),(1890,7822122094977765023765),(1891,954848886466486293),(1892,118211460210841),(1893,1067448230181314708),(1894,262471399174598936929398964252),(1895,51177630760659505729110241412768743430),(1897,292182262238226999191795867668),(1898,864795044384989340),(1899,11363577191111095369757),(1900,138551350993009),(1901,17614096571487847391846150224063021060),(1902,959382182505652357),(1903,963883583378350217),(1904,6937316980619277223369842771656711),(1905,972865490711109768),(1907,10330316306611035054088),(1908,1396172513494884393),(1909,1261024939771830280),(1910,1261054628464893960),(1911,238045945298952),(1912,89464348038150891925479432),(1913,959372833770766469),(1914,959377234501771397),(1915,1932073379280691225),(1916,99135754595085519656919108),(1917,89464347790445215167488017),(1918,99139185693982980500168729),(1919,118761551274117),(1920,815249400095998013),(1921,13909376504166485573687),(1922,118761685950597),(1923,8191327264456335212694),(1924,2150190453584401461496005454520324),(1925,89464347903039054343864345),(1926,18777597050402363529304283675741339692),(1927,1860043276791988297),(1928,1328598175166021636),(1929,1261030437329993735),(1930,8560329705973257527431),(1931,6612798422729536300421297610293289),(1932,299616552193145467007030992916),(1933,12618104423406004486223),(1935,8296352314547516503271453585719300),(1936,1035927428419862556),(1937,55314112320654048037470236),(1938,60819442201985711515046592591381774374),(1940,307041169708493860410606764060),(1941,1697921936543883334),(1942,1567320846287626268),(1943,99513923018780),(1944,66524815999006),(1945,1801492083790954526),(1946,869295345343234198),(1947,1139516263136411678),(1949,10920940892388331790341),(1950,1139510773430009884),(1951,89464347790445215033270289),(1952,513166414744321436458849728287672256135188),(1953,42041865953989732891195027469491208216),(1954,15237542093418975084594),(1956,1139516820744962208),(1957,105561505865835),(1961,7951437456570546440298380358909958),(1962,8707881124070914588813),(1964,11363487112520941248532),(1965,138551351017593),(1966,12885893227),(1967,20605184100368234455149270467235512324),(1969,720637517862469648),(1970,9334903781686459678748),(1971,118761216024729),(1972,12819292332),(1973,14610330271413866733609),(1974,119688268305299409180672066),(1976,1814678264449886429628391664237996152915349817181549412356),(1977,139103120662711),(1979,56494542790847540506626119759902588932),(1982,16980361399),(1983,869290395795685400),(1986,11363433064927097757716),(1987,9297717494691404152856),(1988,15089733919010300411908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613616,get4 s2613616 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613616 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9942ee8cf11009 0x325c4e080b90ac2 0x35450f89931212 0x1bfc37985e90bce) (w 0x22ac3e9823d0a8a 0x228451c88a3108e 0x3f44a488a9163a 0x10c30840b98006)) (q (w 0x161a06ac26701a7 0x1edc3b0826701a6 0x38e34d825e81a7 0x1dea132c0a10f65) (w 0x9a424445119ce6 0x205c06a87db102a 0x137469384610f7e 0x28e4288477b89ae))) (q (q (w 0x1dec2a289491142 0x179411e86ff0de6 0x211c45587d30ffa 0x144601289491146) (w 0x1a8c36e8cf90e9d 0x1f7e13488930c7e 0x18c4319861f0d01 0x1bfc28885868fc3)) (q (w 0x28474180bd0a8a 0x14464a488a11472 0x9a4735845b0911 0x39473e85871e8a) (w 0x21ac0698825000e 0x1bcc28885eb10ce 0x2f411e85450dfe 0x1f4c3fe80a11d06)))) (q (q (q (w 0x25244508a391156 0x21fc37f877f004a 0x2e400189491142 0x2f474180a1037e) (w 0xff4792451184ca 0x9a41be83770dba 0x21ac41a87590e5e 0x179437f850d0bd6)) (q (w 0x228443f88ab0ffa 0x15842c385bf1292 0x2e437988a3108e 0x1bfc4a488a11472) (w 0x2840df85110a8a 0x325c13280bd1d06 0x1446397898e84cb 0x14447b582ed0d89))) (q (q (w 0xd1413182f30fb2 0x13b43da88990c22 0x12ac3b587630ebe 0x171c3bd8481094e) (w 0x219c44585eb09ba 0x179411e854501a6 0xfe465742ed9472 0x942f282ed1976)) (q (w 0x243bd8f3285db 0x9a42438e731cfa 0x28e411e854505da 0x28e42a28587004a) (w 0x2651c85451e36 0xb02176c67b1461 0x19ec20442c18cf6 0x102633d883685e7))))) (q (q (q (q (w 0x2c7a253c67b0ed9 0x19ec58044dd8cf6 0xf4e33d83d28a23 0x2cca397c67b15d9) (w 0x19ec5e9476d8cf6 0x1ffe33d8ba28eff 0x2aea40ac67b17e5 0x19ec63b48358cf6)) (q (w 0x20f633d8c82906f 0x328a445c67b15e1 0x19ec2934a318cf6 0x2aee33d8b988a4f) (w 0x3a46ac67b11a9 0x19ec566400f8cf6 0x2bb633d8ba4959b 0x32c255cc67b1571))) (q (q (w 0x19ec0094af18cf6 0x5633d80148027 0x30ca45dc67b1175 0x19ec44d4afd8cf6) (w 0x2c0633d8d1e9137 0xe8a58fc67b1b55 0x19ec6e143a38cf6 0x2e6633d8da89667)) (q (w 0x36da5d1c67b18f9 0x19ec5554ba58cf6 0x2ebe33d8e4c9557 0x390254fc67b153d) (w 0x19ec7514bd38cf6 0x2f7e33d8bde97e7 0x2c32593c67b164d 0xb14194467b8cf6)))) (q (q (q (w 0xd143dc8cef0626 0x2b5477080d51e2e 0x34c410850f0836 0x22ac3e987fd0a8a) (w 0x35601288a11472 0x12e446f8a7717f5 0xfe465d80d30036 0x17ac2798867195e)) (q (w 0x28e42f2823d1cd6 0x242b0871b0b7e 0x229c44a80030172 0x1ff43e988a9163a) (w 0xacc74188a11156 0x252445188470dfe 0x9943798545037e 0xc4e14780a10e52))) (q (q (w 0x12c446f8a770b81 0x1c7c189850d0a16 0xc05c82650012 0x22a458e88a7112a) (w 0x228445587fd0fa6 0x1bfc1598e830142 0x6fc4a488a3108e 0x26379828f0e52)) (q (w 0x2262189c3451131 0x345408d450b99f6 0x142c65d45c19cfa 0x1f6c3b5826301ca) (w 0xbd2285c807004a 0x83444c471b9472 0x118440b881b0c3a 0x3b8400380250e36)))))) (q (q (q (q (q (w 0x171c068420d9472 0x151478d820d0d12 0x3a0c15986ff0de6 0x22ac3e9828f0142) (w 0x8364a488a11472 0x161c44c84ab0f91 0x1bcc2a283cb01ca 0xa3c05082b30dfe)) (q (w 0x228451c88ab0fa6 0x22621e5c0251292 0x118407288170c3a 0x3442e383cb1cf6) (w 0x3a0c37f86f30a8a 0x6fc159823d0142 0x211c45587d3051e 0x25244508a391146))) (q (q (w 0x268a068c20d004a 0x342106c98d056e 0x83451c8e831e36 0x228445587d3004a) (w 0xa3c15980a11292 0x3462a286f30dfe 0x3b8473f8f170b0d 0xadc2448586856f)) (q (w 0x219c43587b7104a 0x135426b845b0bd6 0x3a0c37f854501a2 0x22ac3e9828f0142) (w 0x944a488a11472 0x263c3b6837281a3 0x1e2c7b582e9137a 0xb143ca811b076e)))) (q (q (q (w 0xa743da87bd0f72 0x161c02180450c22 0x3f40038ee10482 0x143c08283b2876f) (w 0xd2427b83b70b0e 0x83406885e90bce 0x1bcc2a2855f004a 0x6fc741823d0dfe)) (q (w 0x228c45c88ab0fa6 0x2844a488a11472 0x1f5a068c28f0566 0x46c106878f1e36) (w 0x28e411e80070002 0xd262868e6a841b 0xece51c823d0bc5 0x268c49f8151094d))) (q (q (w 0x3f41d98901131a 0x2a5c6d6889c8767 0x265447989150696 0x3943958898876f) (w 0xbaa1e5c23d0d56 0x1f941e5801b0046 0x17a418c8f6d0f86 0x16fc2ed820d0766)) (q (w 0x211c06885610bbe 0x22ac45188a10fa6 0x1bcc2a281bf1292 0xacc11e80a10dfe) (w 0x1dea011c28f1d06 0x151417b85870902 0x28474186ff0de6 0x1ff414782b3047a))))) (q (q (q (q (w 0x228c42388ab0fa6 0x3464a488a11472 0xf1c39b82cf0591 0x83c30882630fba) (w 0x171c44c83450b0e 0x1da427684df0f6a 0x1bcc068876b0ebe 0x28e445188b91d06)) (q (w 0x252445587d31142 0xa3c159823d0142 0x41478d86ff0a8a 0x28e474186ff0a8a) (w 0x157c01189491142 0x1d4c34b420d804a 0x101415883910e6e 0x13b43f288071112))) (q (q (w 0x98c73585c71132 0x1aac0728e7d1976 0x8342c3850d01a2 0x3a0c37f86f30a8a) (w 0xa3c159823d0142 0x228c45c88ab0ffa 0x8c4a488a11472 0x2012068c0250abe)) (q (w 0x26344dc8737075a 0x34434186891202 0xa3c05082b30de6 0x252445188b901fa) (w 0x1abc5e740d18abe 0x83620b874f087e 0x270450a894514ce 0x284068820f9326)))) (q (q (q (w 0x241478e830bca 0x209415b850a81a3 0x21ac43887b7089e 0x9451c85eb10ce) (w 0x34426a84d708b6 0x3a0c37f86f30a8a 0xa3c159823d0142 0x22ac3e987fd1142)) (q (w 0x1db2068c0231292 0x8cc402844305fe 0xade1ed843e8563 0x22641fc87150e99) (w 0x191c164c0e51976 0x8f4379898305a6 0x9445587fd0bca 0x34414782b31d06))) (q (q (w 0x8c4a488a11472 0x2bea012c5450dfe 0x26347a28737067a 0x22e445086830d12) (w 0x113c44c42cf9146 0x3942448821192a 0x179411e80d5000e 0x179c2f488ab0ffa)) (q (w 0x2e4167802508b6 0x1bcc07e855f1d06 0x228451c80d10b0e 0x151437f80231292) (w 0x9614782b30142 0x3a0c06887530171 0xa3c15980a10046 0x176c1074025804a))))))) (q (q (q (q (q (q (w 0x16fc2f2823d1cd6 0xa3c0508e830566 0x211c01285610012 0x1bcc2a289491146) (w 0x228451c8e831e36 0x3462a286ff1292 0x12e206ac7190625 0x83e00d8f3b1d02)) (q (w 0x1f7410782c90235 0x99c131882301aa 0x1e4c3f288430b82 0x176c7b689830fae) (w 0x17a405c85870bbe 0x8f405086ff01a2 0x1f4c3fe85e50566 0x2c744508a391156))) (q (q (w 0x942b085bf1152 0x8c4a488a3108e 0xa3c74186f30a8a 0x177c51a89228047) (w 0x287c4dc80d1867a 0x8c480898d1e8a 0x228442380250ac2 0x1bcc2a289491146)) (q (w 0xa3c05082b30dfe 0x22741c440238012 0x23cc1a58c6d1706 0x313c6cf4025932a) (w 0x269c06ac34b0822 0x263c01289050466 0xa3c15980a10ea6 0x8c31a80fd0012)))) (q (q (q (w 0xf6c6734025836e 0x2bf4158874e841f 0x239a189c2330593 0xedc18988f1041e) (w 0x110c3738bf88633 0x25fc5638411072a 0x9418c88ef12fa 0x3a0c2f280a10566)) (q (w 0x8c31a80fd051e 0xece2f287de804b 0x143423f877b0bd5 0x3a0c06988670766) (w 0x345435585df0ac2 0x284159823d0fa6 0x28e443f8777051e 0x8c1348e7d1142))) (q (q (w 0x1bfc01288ab0ffa 0x15144a488a3108e 0x1d47b840d38de6 0x13c427c81e103ca) (w 0xb4c1bb8e730b0e 0x1e0c3d58e830a8a 0x8f43e98d150d56 0x1ddc14780a10566)) (q (w 0x39f44508a3910fe 0x252445587fd04d2 0x177c2b080d30dfe 0x39f43bb8d150d56) (w 0x1bcc2a2802504d2 0xacc11e80a10dfe 0x1f4c3fe8023051e 0x28e445188471156))))) (q (q (q (q (w 0x964a488a110fe 0x3d144dc80d1059d 0x22840128901131a 0x1bfc37985451292) (w 0x3f414780a10566 0x16dc73989f0804b 0x1ed4308805d0322 0x39f468a87770ebe)) (q (w 0x1ff43e98a3910fe 0x9a44a488ab1142 0x6fc48480b914ce 0x151407e8023004a) (w 0x8f40508e830dfe 0x8e004828f0566 0x244a004c00918cd 0x4ac097811f1e46))) (q (q (w 0x36f458f40259662 0x9447888e70696 0x2aac48840258632 0x31ec01288ef12fa) (w 0xacc4a488a3108e 0xa3c74185e50142 0x1ec2012c0230012 0x228451c82b3047a)) (q (w 0x15942ed8e830b8a 0x211c14785450de6 0x1d601189491146 0x1d44918b99127d) (w 0x31ec0048e830bca 0x8c4a488a3108e 0x1e1c0f18cba80eb 0x2d1c41140b9868e)))) (q (q (q (w 0x1bfc2a282f70836 0xa3c159823d1d06 0x228451c88ab0fa6 0x4ac18940d19292) (w 0x161c05c80d11246 0x179437f80750bd2 0x22ac3fe88a90012 0x17142b388a11472)) (q (w 0x15942ed8c7b1d06 0x944a488a3108e 0x2601185450de6 0x2403ac7531209) (w 0x178a004c28f0566 0xacc11e86ff0a8a 0x25244508a391d06 0x34614780a1131a))) (q (q (w 0x117406880b905a5 0x2b1c30985b7130a 0x176c00488ef131a 0x28e42b285670b8a) (w 0x228445487fd108e 0x944a488ab1146 0x28437f86f30a8a 0x3a0c2f282b3047a)) (q (w 0x6fa004c023051e 0x28474180090006 0xe011828f0566 0xa004c3fd0fb9) (w 0xa3c00182650eaa 0x2a942008e6a8007 0x3c00a887a8047 0x2867b4874c804b)))))) (q (q (q (q (q (w 0x34638f80b99502 0x34e477890911e2 0x21d20dfc5dd1cd5 0x2f4c00781e5802a) (w 0x184a132c5390a66 0x4c43e42b38b6e 0x23b2167c00f002a 0x1d2205ec003017a)) (q (w 0x105c15b42d38dc6 0x251449482f7842e 0x2c8a18cc9c10627 0xd2c58f824b07b2) (w 0x6560ca80e68767 0x23cc0898acb1c8d 0x2b521dbc6f312fe 0x2e6449243c7867e))) (q (q (w 0xf2e4c78941022e 0xbb2202c3c71c79 0x110c222844f87b2 0x12ae176843e88c3) (w 0x118419583310eda 0x4341ed892488c3 0x135607e89051a7e 0x242469f810d19e1)) (q (w 0x2f43a984d489af 0x135605e80fd09ae 0x252226bc2770ed9 0x13c62b288471146) (w 0x1356379854509aa 0xbb227bc0751211 0x142e21f84450662 0x143e27b81131901)))) (q (q (q (w 0x391c64045c189aa 0x17042b288471146 0x1bfc379854509aa 0x17060018d7489ab) (w 0x1b9c2e3c2ed0e99 0x94c69f836f07b2 0x158230ec0fd0bca 0x27b44238a391996)) (q (w 0x25245bf88a31142 0x45c49282270796 0x1bfc3798545131e 0x3f40b8823d0bca) (w 0xf2e26a85c10c3a 0x24a2323c7531325 0x17943a989451732 0x28e440085608d2f))) (q (q (w 0x27c445188a1108e 0x1d4c7c38b7f1d7e 0x1bcc2a286970bce 0x45c0b8823d0dfe) (w 0x18741e582330c8e 0xf2e26a85c101fa 0x135612989cf0ed9 0x22ac2e0c7fd162d)) (q (w 0x1bcc2a284f08c3b 0x7d21e5cc670796 0x108c54582191b0e 0x338a10cc95502a2) (w 0x1ca42ae8f43022e 0xb94590464781fa 0x191c70180fd0aba 0x15142be84f101fa))))) (q (q (q (q (w 0xf2c2f286f30e12 0xf4454f42e5817a 0x3c00a885c8c8f 0xbb454f84428d2f) (w 0x142c1f083d10e2b 0x1c6a395cac70e37 0x3684487475f8466 0x3f41588961022e)) (q (w 0xbb4423874f0aca 0x15144a484471146 0x10f23bbc0030de6 0x8fc2238a9f05da) (w 0x1d7c3bb477b87ba 0xb9617283cb0bca 0x2a7a3bbc23f153d 0x1e0e222843f080e))) (q (q (w 0xf4441e8a9f182d 0x434278478f8f06 0x23cc1db8ab7122a 0x1c7c37f86f30a8a) (w 0x253a1dbc3cb05ca 0x32ba278cc57069a 0x222c2788793884a 0x17941cb84f19a7e)) (q (w 0xe5e07e800312ca 0x2ce466a84fd0e75 0x1c7c2128e3f0e7a 0x1e54050894e8f2b) (w 0x29bc1eb83eb0a22 0x45c48a82290c2a 0x1c7c2f2839712fe 0x1e566bc8f68872f)))) (q (q (q (w 0x15141cb8e0b0ac9 0xf2c1db86f30dfe 0x44c47842e585ca 0x7a4562439792fa) (w 0xb041a883ab070e 0x151420243b78cf6 0x1016051803c8797 0x10e3b580430b0d)) (q (w 0x1ec6129867d1b09 0x151408180431d51 0x1a3c2c340438dfe 0x137c1ff8b5d1976) (w 0x19c4702468f9cd6 0x3c00981e48f6f 0x1ee664c82e483cb 0xff431cc63904e5))) (q (q (w 0x1f721fec37b06fa 0x137a3e4c3af0772 0x28b2021ce6b0086 0x56c13b887507a6) (w 0x108c545838702c2 0x1abc5d747d78696 0x1c7c3edcae7195e 0x1141bf8bd68fbf)) (q (w 0x1c7441d47e59d42 0x32ec2c383fd07f6 0x39608d800701ca 0x1a3a08dc3e91a7d) (w 0x2dfa1fec5e90bce 0x1a3e485891b043a 0x269a38ec2790551 0x10946ed48018eb2)))))))) (q (q (q (q (q (q (q (w 0x1d642788976900b 0x228c423856501fa 0xc37985451292 0x1ee417284290bca) (w 0x2c7c4238dba900f 0x1bcc2a289491146 0x201e2f288070696 0x205e4828113131d)) (q (w 0x2c84473811711dd 0x15943ac88169037 0x201c4a488a3108e 0x20862a286f305ca) (w 0xb92412c4251d15 0x8a4159483b9002 0x1a8c3a742b392d6 0xb9440387b29087))) (q (q (w 0x22261148d02900f 0x351244ec75912ed 0x109471f873d1672 0xf5c1f586990582) (w 0x29bc30a873b1282 0x22243ac89250e3e 0x201c19f81171162 0x1ff43dc85e51076)) (q (w 0x228c42385651156 0x151437982e51292 0x144453748079042 0x201c1ba81c29043) (w 0x242a3dcc5e50f72 0x32bc2108ce91042 0xace159890e900f 0xb9617287590f71)))) (q (q (q (w 0x29dc71c8d3f12c9 0x1ee653b89150256 0x1f5e4a287d71251 0xfa441dc2531645) (w 0x24bc17b899487d3 0x151460a8a5885ef 0x22e417b89129173 0x16fc735850d0eaa)) (q (w 0x237e17285db000a 0x4443cf8a390085 0x252478c88ab1142 0x1417285bf0de6) (w 0x8bc23040438bd2 0x23c4021899512ab 0x1043b549cf817a 0x5e40be8cc50222))) (q (q (w 0x4441664a358dfe 0x32ec1bb80450ec6 0x211c51c8a3503c2 0x228c45087fd0f3e) (w 0x1bcc45c89491156 0x273c03a8a358dfe 0x142f484df1072 0x1d617285bf0bb6)) (q (w 0x1d44898a3511cd 0x237c2f4883909be 0x1417285bf0bb6 0xc4e1898f5a80eb) (w 0xc7421882531e01 0x22c4750833d0fe6 0x2394020806d07fe 0x8bc116817d1382))))) (q (q (q (q (w 0x204c45c86ff03f2 0x28e4455879f0ffa 0x346a020c9491142 0x289476c8cf11666) (w 0x44408183130082 0x13d4423856701fa 0x14344a48f291146 0x26ac48489291172)) (q (w 0x16fc379854500ea 0x10605e800505ca 0x397c28681fb1cd5 0x26ac484810d1172) (w 0x1bcc02085df0bba 0x1417285bf0dfe 0x1d67988f368083 0x1f92189c04114ee))) (q (q (w 0x40c3b18f1f05ea 0x211c51c85670222 0x13d443888690ffa 0x17ac45588a31142) (w 0x22e428689491e52 0x1bcc2a287d51216 0x1ca417285bf0dfe 0x143445c47e58e3e)) (q (w 0x54c3f285dd1cd6 0x1417285bf0626 0x177402143138082 0x29dc4788f3d132a) (w 0x38da021c2e50082 0x228c42385671e5e 0x1f5479484f51292 0x1ca42df86f30a8a)))) (q (q (q (w 0x17a41728a770e3e 0x28d456c88f28fab 0x1f542ee883909be 0x29dc18985e90086) (w 0x1417285bf0082 0x32743aa82f68083 0x1040b88f3d1226 0x26ac12480748087)) (q (w 0x10e17280430bbe 0x27c203ac7b90631 0x1a3a17bc97b16fe 0x12e417b82b30236) (w 0x159c07e80e50036 0x1ff44238a39163a 0x22ac45188a11152 0x1e443e280751292))) (q (q (w 0x13d4433886b1082 0x39ac2f585db09e6 0xc37f86f30a8a 0x1417285bf0bca) (w 0x104444804302e2 0x1d616489648087 0x4ac4a583db1665 0x2522159cc6501cb)) (q (w 0x10c28682c99c2a 0x2502021c6ff0a8a 0x36cc4b242f78eb2 0x1bfc2a282c88627) (w 0x10c2ee8e6b0a1a 0x10e00282e50b7e 0x4ac114875500e9 0x177c2f28003121e)))))) (q (q (q (q (q (w 0xb263aa891480eb 0xc662ef82330452 0xaca347c2530f6d 0xb9402083190eaa) (w 0xacc23082c88567 0xb942ef80750632 0xf544a740758082 0x26ac12482b394de)) (q (w 0x1d402181dd0bca 0xc44e83128493 0x24543ac89248627 0xace15989c08633) (w 0xc7447047918466 0x2a941df84310eb2 0x159c20d882304da 0x161c0228345022a))) (q (q (w 0x2d744588cbb07fa 0x204c3fe88471472 0x252445588a31142 0xc642ee879107fe) (w 0x7e411982290462 0x179437f86f30a8a 0x17a40ee82e50b7e 0x46c4e04319800a)) (q (w 0x2452072c12b01ca 0x396072892914ee 0x2dfc25c84f113e1 0x11435580fd0036) (w 0x2d7465d85670b0e 0x1ff44238a39163a 0x22ac45188a11152 0x39421483ff1292)))) (q (q (q (w 0x151479484f309ea 0x5c400286ff0de6 0x39623082b28037 0x10c43ac831d1ec5) (w 0x208c1368aa5077e 0xd1408a85670836 0xff465d8587008a 0x211c51c8b5d1162)) (q (w 0x228c45088130ffa 0xffc0ff89491156 0xc6400d85dd01ca 0x17a403a82490626) (w 0x1040b8804303ba 0x1bfc3798545000a 0x6e17285bf0bca 0x36f44698dad1391))) (q (q (w 0xd2c00180bd121e 0x10e7b48d608083 0x1d61a583e5166a 0x9f41c38dbd1ed1) (w 0x339c072c12310e6 0x9261a58075145a 0x339c1f2804307a5 0x92402040438696)) (q (w 0x8bc00d82e50bbe 0x9f443942498eaa 0x234c7b480f1070e 0x76c0eb837305ba) (w 0x28b40728a2d0696 0xb24124834b00ea 0x177c00d80410766 0x1063aa85e505ca))))) (q (q (q (q (w 0x55403ac27d0715 0xc068897a81cb 0x3c6407e80428493 0xfa43eb83b31382) (w 0x149c5374043836e 0x1bfc72f42b39252 0xb22189c1f90593 0xc4c23089c10412)) (q (w 0x10c159810d01a2 0x9241ba86f301a6 0x5c41ba82948087 0x4bc072887481a7) (w 0x10c06880d3023e 0x6c1a580410492 0x28d4735401b8bca 0x16fc2ed8f6d09be))) (q (q (w 0x10645c850d05ca 0x25fc6d08b210599 0x1044c9898f0eb2 0x22843cf88471472) (w 0x23bc4a488ab1146 0x6c4c086ff0de6 0xf3c1ef87148083 0x1d544bf40438a16)) (q (w 0x8a400189610086 0xb9402085df1222 0xcb406c40d18036 0x7540ed81ed0a22) (w 0x1cac4bf40d38146 0x264c00189610f66 0x10600d804101a2 0x2082068c01b18fd)))) (q (q (q (w 0x39638f874d0842 0x25f40688f7d1325 0x6e2f2801b0082 0x1d8a020c1551561) (w 0xd741a180270622 0x1e1a068c56706c2 0x9c3b18cbb12ea 0xcfc1e583630ace)) (q (w 0x1bfc3798545078e 0x22ac3b987fd1152 0x7b63d188a3108e 0x8664bd82191289) (w 0x1041a9812910e9 0x8442118a8b0432 0x1064bd894502a2 0x159a0a8c7590385))) (q (q (w 0x17ac27a88711c7a 0x2182108c5bf1cd6 0x844796886503da 0x15141e385bf0de6) (w 0x31920f6c8a3108e 0x1bfc79542118086 0x16fc2ed8e6b0a1a 0x6c37f8e4705ca)) (q (w 0x112439a8a0e8433 0xb9437f8219047a 0x3d0472342198036 0x6c37f86f30226) (w 0xa5640189088493 0x228c42387e70491 0x1bfc10c82951c8e 0x8bc02142498036))))))) (q (q (q (q (q (q (w 0xace47388f3052b 0x1e7c4238a390599 0x22ac45188a11c2e 0x1bfc37981131c8e) (w 0x38ec47f42c98036 0x13642c38479090e 0x2f42df86ff0a8a 0x25244508a3911e2)) (q (w 0x3db41de80d10bb6 0x1bfc37985450bb6 0x8f42f482e50b7e 0x228c42388ab0ee6) (w 0xacc4a488a11472 0x6c05e82490592 0x2f40728908817b 0x179416488e711e2))) (q (q (w 0x346111892e817b 0x211c51c87e70bc5 0x151472388a31142 0x177400d85bf0dfe) (w 0x23ca124c2e5017a 0xace47889091ee6 0xb2637f81fb1cbd 0xb2448481510565)) (q (w 0x2f408b85df0492 0x6c17285e50de6 0x244c0218994817b 0x2aac4b2424992c6) (w 0x8a41244311921e 0x8a448a42499226 0x84418843138466 0x84618980030492)))) (q (q (q (w 0x322418cc3311631 0x10443c183950886 0x1ca41088915063b 0xc442f2801b06b2) (w 0x2f418980030492 0x3dcc07289148423 0xc12482111f0e 0x84605e81710bca)) (q (w 0x5463aa81511251 0x842124c5e50452 0x200410843118eaa 0xcb62db8bf48627) (w 0x159c1b0845d1f11 0x1bcc2a282f509b2 0x8f42f484df0dfe 0x10640380408767))) (q (q (w 0x27c21dec0e512f5 0x14642a043e981ca 0x33c64c8ae70c2a 0x12e43b0877900e6) (w 0xef45bf83e905ea 0x159c07e8119020e 0x3ca427784f309ea 0xc4c18880410bd2)) (q (w 0xc37f86f30a8a 0x5c411e85bf0bca 0x228451c88a3108e 0x9244a488a9163a) (w 0xb9400d80bd0422 0x1062f2821102a2 0x17944e08f7d1329 0x8cc17280410bbe))))) (q (q (q (q (w 0x87417b4073817a 0x17a41d98b0a82a3 0x28e41ae802702a2 0x228c4508773108e) (w 0xeec47b89491156 0x16fc37f854500e6 0x45c05e8171047a 0xb9402085dd0036)) (q (w 0x258c674892a80e7 0x1c6c4d5415192f6 0x3dcc4b24211932a 0x2702124c97b12c6) (w 0x9241088f7d063a 0x6dc1ac85e50006 0xb9402085df0036 0x16dc4f6421180e6))) (q (q (w 0x178c1d987590c26 0x22843b988471472 0xeec4a488ab1146 0x1042ee80730422) (w 0x151405e8171047a 0xb942df85e50dfe 0x1cd41b040418036 0x1cd41e5836080e7)) (q (w 0xcfc2df85e909be 0x22ac3b98375000a 0x8642ed86f31d7e 0x2f600d804105ca) (w 0x20fc3e086391131 0x46408383cb0ec2 0x100c20084f50ace 0x2c5c794837d0b0e)))) (q (q (q (w 0x1bfc05e81ed0bd2 0xf1c17285bf0006 0xdd4002833f0a8a 0x228c42388ab0ffa) (w 0x10475f88a11472 0x3aba05ec01b0de6 0x9c0dd83c10f0e 0x45c55183610ace)) (q (w 0x22a43b98847017a 0xcfc00288ab1146 0x1041ba8ebf078e 0xc37985450036) (w 0x1064160401b85ca 0x191c50e4041883e 0x41e67188f2817b 0x10f41958331076d))) (q (q (w 0x147c3a441198822 0x19ea0ddc4a30a3a 0x9c7bb41ed9ed2 0x8665cd88f08423) (w 0x926492810d1209 0x1db408c83190879 0x104460c827708c2 0x6c74142e58696)) (q (w 0xbde27e84cc8037 0x3b020cac3430329 0x228472343118d32 0xc6640288208627) (w 0x110a18ec39b1041 0x226a1d9c4110662 0x17f418c43b78466 0x14dc29e81e4877b)))))) (q (q (q (q (q (w 0x8441ae43c791ca 0xf2e00986968423 0x3aba012c0130049 0xb021dcc0270772) (w 0x43463d43e9880e 0x386c37588b287fb 0xbc413944198cee 0x107e73e8cbb04e7)) (q (w 0x1e0a26cc27f070d 0x303455440bd817a 0x2a7c69044f387ba 0xb022f1c7230582) (w 0x88c05e45eb8756 0x19f454f82ac817b 0xfa231cc253047e 0x16dc70943e9881a))) (q (q (w 0x19ee22e8eda8c8f 0x1a5e08181110ed5 0xa8a355c4491615 0x241238ac88b05f6) (w 0x2b0c20c471b8226 0x1cae16582468833 0x98413f863d1419 0x285a3bcc6870d0a)) (q (w 0x1e4600d87878ea6 0x26e23d1ccb30035 0x1e4450f87a30ef6 0x6c4c6800312e6) (w 0x2054195877e8f23 0x3d1445047b38f06 0xc4a3dcc33f1d7e 0x26e460c877910fe)))) (q (q (q (w 0x1b9c37987b91346 0x17943d189b9072a 0x1ee44d1800312e6 0x151437986ff0f22) (w 0x2122001ce830036 0x6e64385df078a 0xc4e0b0815b13b9 0x241a3bcc9510ca1)) (q (w 0x19fa3c8c927021a 0x3a1c319467f8b6a 0xa8c16b8f688f47 0x22bc46947b9870e) (w 0x1f5678882708f8b 0x1f5e485810d11d1 0x3ca23d9c22f0f65 0xda438a47e589ea))) (q (q (w 0x22bc03a89dc86d3 0x389c1a5812f023e 0x2f6c074838c80eb 0x94415282a905f6) (w 0x94c713828f0cfa 0x19d4387425184ee 0x20ec128888a8ceb 0x93c5a5425193de)) (q (w 0x5240a789dc8e2b 0x14dc29e88ac8293 0xb0458c81a0829f 0x1fce2a28b508343) (w 0x2d62401cda514b1 0x241c49387910412 0x180630088ac900f 0xb3241cc6a10c65))))) (q (q (q (q (w 0x211c3ce883f960a 0x27ba420c7f70ff6 0x212602e806d0c72 0x17e42f783111159) (w 0xc46129836f09e2 0x22ec15183691b69 0x1cec445869904f2 0xda638f825314de)) (q (w 0x38cc61d8b4b0581 0xaa415682f91116 0x94c049867d09e3 0xdcc3c9888a90cb) (w 0x7de18581f68f27 0x11441608bdb0e39 0x18bc5a5834f0072 0x38cc1b98c3b06d6))) (q (q (w 0x1c7633e8253051e 0x18b2433c86513dd 0x1e4c4a74869996e 0x1e4e1b983d507ba) (w 0x3a82278c25309e1 0x3bbc42c486b808a 0x43410487f290e3 0x18b401c8cb69113)) (q (w 0x92c16048998c5e 0x22ce1b68373069a 0x114234ac6930d29 0x29623d8c7b11182) (w 0x34a40be48b99476 0x237e1848bae9183 0x26a4483800300e9 0x38aa03ace650006)))) (q (q (q (w 0x5c42be872905ca 0x3c3c3cb42e58006 0x289c293883a91ef 0x399400189a905ca) (w 0x10a4715407580ea 0x2d6a172c7290006 0x241c3c888e31092 0x7e411982350bbe)) (q (w 0x26fc4aa8461124e 0xc2a286f705ca 0x21263568ae685cb 0x4bc4ee807d06d1) (w 0xc1ba81470622 0x51e0018a270852 0x284c30f86711131 0x250a188c9ef08fe))) (q (q (w 0xfe41ff874f03ee 0xc9c07480eb0862 0x222c5df808d17b6 0x19f438e84f1075a) (w 0x204412987930622 0x2c240bc85e50f3a 0x241c3c882091d66 0xdd4147855d028e)) (q (w 0x288c38f8ab7124e 0x26fa075c003144e 0xb9451380eb14ee 0x22b203ac00300ea) (w 0x1802075c5ef0bf2 0x30ec44c41478c0e 0x399403a41f79a7e 0xb961038b5880eb))))))))) (q (q (q (q (q (q (q (q (w 0x1d40018e651321 0xc464e289a880eb 0x128a1b4c06102f5 0x1c7626784d30a2a) (w 0x238a3c9c841162d 0x395c3a8490b8416 0x11b4319494983ea 0x22b24a5c67d04aa)) (q (w 0x29341b049518a72 0x11b4743894a92ab 0x2134166497584aa 0x1fa43f88a390f3a) (w 0x1c724c0ca33059b 0x55412a846d1bfe 0x2726049867d115e 0x28bc1be850d10d5))) (q (q (w 0x114a435c5450b0e 0xbe414649cf97c6 0x28b6130837c943b 0x28d60ad816110e9) (w 0x37fa51dc3ff1cb5 0x2344ba4a978ce2 0x2aa61788ce092eb 0x366a558c0031c55)) (q (w 0xd441ca874b1d2e 0x10441d983f51632 0xd643d987831912 0x17f41988a308f07) (w 0x2c643a64ac38ad6 0x238a562c3310866 0xa8c02e808f187e 0x110c1fc838104c2)))) (q (q (q (w 0x17942f3841b158a 0x250c52d819516f2 0x20bc1b282411586 0x212c3fe87731472) (w 0x321c2ef884f108a 0x249c64483ad022e 0x3a3419f80430a16 0x15f411987831352)) (q (w 0x276c37d83590a8a 0x289c5588a23120e 0x5ba047c00300ea 0x142c6448e591586) (w 0x2dfc3c18ee30086 0x157453682331c46 0x27bc04983590afa 0xc03a808f120e))) (q (q (w 0x80447140439562 0x177c0fd8b58811f 0x177c0368b5a82df 0x17941ca89a8832b) (w 0x22b43928e9486cb 0x88c74986150a72 0x157453f85bb0bfa 0x10c0b88ab10afa)) (q (w 0x7842e047838006 0x15945bc8b59109e 0x170608986fb0a8a 0x249a561c5ef1159) (w 0x151414a8ac582de 0x250c51381130df6 0x10c55880030f06 0x80c0bc404380ea))))) (q (q (q (q (w 0x2ac62f28a4c8f07 0x2b1e02e84790999 0x2682565c14b0715 0x22c256ac7030e0e) (w 0x260256cca5b160e 0x29024c0c1130df6 0x10a57dc20307fe 0xf0c55440439cca)) (q (w 0x2c2e3bf850a9553 0x1112586c5df11cd 0x2c2a598c2270efe 0xcac2214b0b844e) (w 0x2c2e1138b0b082a 0x2cce24384851d69 0x22b259ac67d1bd5 0x9c7af4b398d32))) (q (q (w 0xd8c2b385650b0e 0x2af44238b051dae 0x15141bd87f70ff6 0x28ba5a3c33f0df6) (w 0xee45a146218c42 0xee608986fb06c2 0x184a5a5c5e501c9 0x1d7c4df4b5194da)) (q (w 0x9bc2438b5696ff 0x27bc5368b809707 0x18062fd86009737 0x17e42f7869f1159) (w 0x2fd60f680e514aa 0x117a004c3fb0011 0x250c0a4842501a6 0x284c34c847f15b2)))) (q (q (q (w 0x1c7c410831d0e76 0x184c2db8615030a 0x26a419f82290bca 0x11fc56c41859696) (w 0xc741de8a131286 0x26a4536833f030a 0x249c1148b4b0c26 0x10c03a80fd022e)) (q (w 0x6162f28003120e 0xe1434d87b91531 0x9546578f690706 0x17944d488af0112) (w 0x1a64212845e8707 0x1cec41080d30b6e 0x1c7c09485a70c2a 0x14340df40d38112))) (q (q (w 0x21342c385c50aca 0x3b5c3f487f11472 0x5240698129924e 0x276c37d854503ba) (w 0xe0c19f87070bca 0x179c1ff8b46837f 0x8740df43bd8e0e 0x1ca41c183bd1286)) (q (w 0xaec5d741bf93b6 0x179438f81ed195e 0xe0e02180031352 0x87440288210251) (w 0x1c1c19f83bd1286 0x15140c281bf0706 0x276c39480750df6 0x17940018043120e)))))) (q (q (q (q (q (w 0x241c10e8b508253 0x6fe38f8ea4830b 0x1cec2fc85ef1671 0x249c38f80e50707) (w 0xc4d480e5822e 0x3da40758cae87f7 0x116465086990d36 0x214c42385450ace)) (q (w 0x2a5c59683fb145e 0x1bec457808904aa 0xfee00189071352 0xfec38f8ea503d9) (w 0x249a1fdc0031352 0x8742fe814901a6 0xffc3b989431dae 0x1c1c517862110b2))) (q (q (w 0xc6449340d3867e 0x250c76b821d0bfa 0x188442c83ff0ee6 0x52619f8707145e) (w 0x29b40c28b9b0c01 0x616483821d13de 0x4a41fd80d30291 0xc021890700ea)) (q (w 0x4a60de8db881a7 0x241c02180d316fd 0x10943a640d38006 0x52638f873f0a22) (w 0x52439d8699028d 0x17a43f241478e3e 0x33a44d443198bce 0x117e001804307f7)))) (q (q (q (w 0xd842b383191499 0x2af44238a39075a 0x2d643cc879714de 0x117c4a1820302f2) (w 0x1ca437d8545036e 0x1d4069811313b6 0x257a22fc0030086 0x84655e88470422)) (q (w 0x1a64233842f0e75 0x84637d8210885f 0x3b5c5d78bd51499 0x29bc55e8a391daa) (w 0x5e43cc87970e3e 0xd6422f89270412 0x1d406984290226 0x1f9222fc0430006))) (q (q (w 0x2c245ac85bd0a1a 0x14cc10588ad0fe6 0x18542dd88e30a72 0x15742f285a70d16) (w 0x276c39485450afa 0x85e10b81b702e2 0x10ac42c87731465 0x44c7588a2f0c42)) (q (w 0x38b2215c33f0e0e 0xcfc1048ed70fd6 0x44c37d82168b4f 0x10ac3838afb1286) (w 0x117c10bc5a7124e 0x1d406980030086 0x18062f28f7288bf 0x26fc38f83831ee5))))) (q (q (q (q (w 0xe0e001804308be 0x28ca3dcc721199d 0x13d41a443c18782 0x81c3f98b0916b2) (w 0x22b42de87b9124e 0x16ec47185390a66 0x1574309868b0c2a 0x276c37d85450afa)) (q (w 0x7742f2811302e2 0x23c3f943498446 0x6dc11783190d16 0x5c44ed857d0aba) (w 0xf043ee47b98bca 0x260c2008403157a 0x393c2ee8a410f32 0x17043dc892703f6))) (q (q (w 0x1ca437d83491286 0xae21a4c11313b6 0xbc40de83910596 0x1dcc1be8a331656) (w 0x2de431088590ffa 0xcfc1a48eb1145e 0x15f41c189a91d1a 0x44c02187290df6)) (q (w 0x117c4df807501a6 0x1c7c08c40438006 0x8243f240d38f1e 0x211c0bc87e70ace) (w 0x29cc42c88530f3e 0x17a437d85451ce6 0x1e1208cc1130bce 0x12047af83b90b86)))) (q (q (q (w 0x3b5c2b3858308ba 0x1e5c55e88471472 0x27545ac86d30f32 0x15141018ed30f06) (w 0x35420dec1130df6 0x206a15ccae70d66 0x37a442c43839042 0xee638385450b0a)) (q (w 0x16121e0c2411699 0xbec55c45c19636 0xeb42e1c445087e 0x23b2310c6fb06c2) (w 0x2f4447f47b9980e 0x145430a47e597de 0x19b44d047e78a3a 0x27560378c3e9307))) (q (q (w 0x1e9431086dd0c75 0x188642c88550ee6 0x1d3454bc44705d9 0xd64667881a95b3) (w 0x2a343874b1b8e3e 0x18842c04b398e12 0x32bc35185e50c16 0x11fc22382ed0e96)) (q (w 0x2ce438887e50e06 0x2fbc2a2871f1636 0x1d2c2918cae8c43 0x2fbc4794b1b8e3e) (w 0x2e82310c6211673 0x2ea41608723069a 0x1ca45f781068e47 0x1bec3c941078c42))))))) (q (q (q (q (q (q (w 0xa440bd46218226 0x170442c8b2b0f3e 0x151419f8a2f059a 0x28ba166c1130df6) (w 0x1a8c362479390e2 0x2d2e5d18bcc968f 0x5ea438c8711ce5 0x112433d4b4d9a32)) (q (w 0x2dfe03888708cf7 0x8d47a4832f0e45 0x7ec6c7472387ba 0x2ea67c2889e9743) (w 0x29bc1f183dd1641 0xfe46c582cc97ab 0xdd438380050c42 0x2dfc4c142cd820e))) (q (q (w 0x182c44d498397c2 0x1c3c4c1c9831ee6 0x151408982cd0e22 0x179475942cd820e) (w 0x24b44888caf03f6 0x1c7c74a8ccf05da 0xb34083844714ee 0x1c3c5ea8982859b)) (q (w 0x41c2a282cd0e22 0xcfc420837c859b 0x317a5eac6fb1307 0x28cc1b08963067a) (w 0x1bec53783ad107a 0x7ec0bc8799157a 0x24ac667890f021a 0x25825f0c71f1d2a)))) (q (q (q (w 0x39941668be114ee 0xf045a142cd820e 0x2af4423866d0c3e 0x21c43698799136e) (w 0x26c4038879302f6 0x1bec4b28545172a 0xb3473281070226 0x32bc46f8ae68783)) (q (w 0xf045a1c5e511bf 0x222c53743c18e3e 0x222c6bc8a3097c3 0x2f82518ccaf084a) (w 0x187c3368b150d5e 0x1c443889b717c3 0x25942a28b951362 0x1c7c55b8915021a))) (q (q (w 0xf044bf8e65020e 0x44c5ea4107859a 0xf063818e0e859b 0x19b44b98b7f1419) (w 0x1c3c2da89e91cca 0x240408985450e22 0x3f4279491597de 0x28345e6887089e7)) (q (w 0x3994336872312e6 0x1c442da89e909e6 0x2fbc48085450e1e 0x13cc48a898c89e7) (w 0x1262083c1071372 0x375408344998df6 0x13ce2da899a820f 0x24aa391c7eb02f5))))) (q (q (q (q (w 0xb6c12f48718446 0x1abc41e8a6e922b 0x2f5622382ed16be 0x41c0018bf99426) (w 0x18ac071862e97f7 0x2fe60838bf881c7 0x18ba606c6691445 0x194260ac46d04ba)) (q (w 0x199c4824c1780aa 0x1abc7bf4c2191da 0x23fc22382ed16be 0x326c4b544478e52) (w 0x243c33389249867 0x313e1a88386987f 0x284262bca9f0555 0x319e4b88c658cce))) (q (q (w 0x2a5c41e86af16bd 0x31ce357864e98e3 0x2f54632875f12e1 0x2fee5fc8bfb088e) (w 0x31de4c7866712c1 0x319a3ffc2330ffd 0x1d7c4824c7b97aa 0x9543db4c7d92ee)) (q (w 0x199c50b47b788da 0x8cc5a84c7f92e6 0xcfc48385c10bca 0x2d46381854504d2) (w 0x320650d804312f2 0x2c6c5af82ff0d69 0x32044d48411087a 0x1ffc4c84c818c6a)))) (q (q (q (w 0x142a3ffc9071902 0x2fac4bc89070466 0x142e0838bfb0ffe 0xc330865918f9) (w 0x142e5fd850b0fff 0x25e45a883b71351 0x241c50d8bfb0086 0x41c28583dd1322)) (q (w 0x2fac3af89788a17 0x41c4838bfb0a16 0x71c04d8c468a17 0x2fec3ff850a8137) (w 0x1ffe11985c28a17 0x10c5a8c65b1445 0x1ffc4834beb92f2 0x2b841b04c47820e))) (q (q (w 0x9a419f806f053a 0x110c4d4830f1972 0x45c3318a971136 0x2fac4c882330df6) (w 0xf441f183dd124e 0x142c5fd8c47075a 0x226e08389071436 0x142c44d865f0005)) (q (w 0x2bc405a450b97f6 0xb3613482cc816b 0x1b34364894706f9 0x286c1a483b89137) (w 0xb3638182cc8693 0x33a42f28ba11285 0x286c16689a91ee6 0x2c845fc870313b6)))))) (q (q (q (q (q (w 0x26441f189270a16 0xb360838a6f07ba 0x251e3c781f91b1d 0xd921dcc3b91352) (w 0x2c8438f83b90692 0xf744c8850b07c6 0x1c0c1668979020e 0xb360838a6f17f2)) (q (w 0xc3308bd518c9 0x3c009886c8693 0x1cac5194365802a 0x1cae3da83b99656) (w 0xf2224cc4991319 0x28e47a2879d109a 0xcfc51987e90fe2 0xf2637986ff0a8a))) (q (q (w 0x1ed64c58659131d 0xdd400283c918e2 0xf741f18b210006 0x19644bb4ae1875a) (w 0x31c45144ba198f6 0x1bfc300894697d7 0xc5708ba117d6 0xf741f18b210692)) (q (w 0xb3628582cd14de 0x7da1a4c2e91751 0x2d4450941f784a6 0xdd400283c88a17) (w 0x199c4de43c98226 0x251e33289bc8c03 0x2b861608b2718e5 0x335457bc46715ed)))) (q (q (q (w 0x2b841aa86ef0ab2 0x1edc4398715091a 0x19644db8b350c3e 0x251c4d8871f137a) (w 0xc32b860112ca 0x41e08382cd137e 0x1b741a183411409 0xd067ac889e859b)) (q (w 0xd5672286af0a21 0xd52288c6af1c89 0x1ad45af435587d6 0x180602084088ab3) (w 0x246a3dbcb9513d9 0x2bec5ca89370292 0x1c1c21585a70bca 0x2ac46574149820e))) (q (q (w 0x3a941d68f6906c2 0x1e5c55e8a390e7e 0x20a438f87830f32 0x1bec0a48b951336) (w 0x2fbc47c4149820e 0x5245368b930857 0x20a634c873a8293 0x39a430985ef06c9)) (q (w 0x2a3448d82291052 0x29b438f870d0cf2 0x5260a481170226 0x261202fc05f0f25) (w 0x245a0a4c149172a 0x2082386c7990da6 0x19b430f8b150d5e 0x227c1d78cac90e7))))) (q (q (q (q (w 0x1c402f8b910fc6 0x3d643e9879f0646 0x159c22e88590ee6 0x1c0c2c08853108e) (w 0x17e2a286fb08fe 0x2fbc2f28ed31209 0xeb44a089c50386 0x208439f8703155e)) (q (w 0x1c7c37d81071422 0x18c135829c875f 0x1cfc17483ad113e 0x1f4c3b98f591042) (w 0x1e0a031c6fb10b2 0x1c3637d8ed30e1a 0x24cc49f805f1279 0x18c2c0405f8e1a))) (q (q (w 0x240447f870308fe 0xba4557805f047a 0xc8c33485451042 0x1c7c39f83ad020e) (w 0x32bc184882080bf 0x17c2f287e395ce 0xb3202fc3af17de 0x1e947ac8ed708ba)) (q (w 0x214c42a877312be 0x1562166c3bb10b2 0x1c7c5d743af9636 0x3b545374559875e) (w 0x156608384290ab2 0x3a9444fc39d07d9 0x156248bc71f14de 0x2c6c481405f80be)))) (q (q (q (w 0x396c1cb4559995e 0x20a42ac83f91ed2 0x44c38f873f07d6 0xe5c2f282b8872f) (w 0x17c5f7871f0706 0xae45f7881a8573 0x258a02fcbd100be 0xeb44958e45138a)) (q (w 0x1cfc15d8aaf0d5e 0x1f6a15cc71f1042 0x5440de83838bca 0x1c7c4b987290b4e) (w 0x41c37d82b9121e 0x4640de42b98f72 0x2abc476892b0233 0x41c394882117de))) (q (q (w 0x4640a841bd92e6 0x25cc08387290b4e 0xe5e5f788ec8233 0x25c40de890f0232) (w 0xe5a08cc05f0572 0x17e02f81190226 0x18c2014cbf30051 0x17240ce411985b6)) (q (w 0x6f65bf898a833b 0x6f415ccbef11dd 0x2ed445d849c837b 0x2ebc1308699195e) (w 0x1abc1048b8f14ca 0x16e458a88ef0d5a 0x300c336861f1222 0x15142be81bd10e6)))))))) (q (q (q (q (q (q (w 0x263c19184a50e52 0x17c38f8961020e 0x392c3cb41bd8292 0x391475483f912fa) (w 0x1abc49685e516be 0x208415d8aaf0736 0x41c477881b00e2 0x23dc75443eb980e)) (q (w 0x1c44108aaf125a 0x41c2a288ef1036 0x6f41f5898b17de 0x17e0a4805f12c2) (w 0xc440a4c6af17d9 0x1c7c39f8821075a 0xc463528f0c837b 0x61467482171351))) (q (q (w 0x2b0a1f5ca1b020e 0x8a43098b9b1d26 0x245a2acc90714da 0x22b42f78caf037a) (w 0x187c337842f091a 0x27bc08386fb0852 0x17c4c883eb1286 0x3b4c18c8b58837b)) (q (w 0x156408387290a8a 0x27bc4ed8a1b036e 0x29b46e088e28633 0x27bc0fc8203040a) (w 0x121c3518bdc840b 0x26a41a08e4504d6 0xeb442789c50ee6 0x1cfc752856705d2)))) (q (q (q (w 0x286c2a283191042 0x197438f86fb13b6 0xfac4a182051446 0x2ebc1d74319820e) (w 0x2cb418c873f1daa 0x264421481bd1426 0x17c38f8979020e 0xc66121835e837b)) (q (w 0x184c7348b9b1585 0x249c53682290683 0x15660898117120e 0x6f602f8991037a) (w 0x17bc72289c50049 0xe6c35789430bf2 0x208441481470576 0x2c6c56140258e3e))) (q (q (w 0x3b5434c8baf0e9a 0x169e38f8a6f0e76 0x1bec2148a7b004a 0x9602f81071322) (w 0x286c08380631ce5 0x18e38f854513b6 0x18c49382cd1ce5 0x945098b2d08fe)) (q (w 0x19a419189db1436 0x41c4c889791446 0x9602f8545037a 0x156a031c5cf0369) (w 0x277207cc0f90ba2 0xd5453742cd80ee 0x250a1aac117124e 0xc742fe85e51476))))) (q (q (q (q (w 0x249c08383551352 0x17c4c88025022e 0xcfc1348b56863b 0x284c23f80e51352) (w 0x6f44bc8545063a 0x39602f8991004a 0x39e20dec5a11d39 0xd2c4cc431d8bfe)) (q (w 0x17261a58c6c86ab 0x39f22e7c5991e09 0x1bd475f45d18e0e 0x16e2d4805a8f73) (w 0xcb2439c7071975 0x1bd454d42318462 0x240e2268ae8865b 0x3a7a219c4331749))) (q (q (w 0x11243ae49178a96 0x1d763308ef08893 0x3a82499c6f51bf1 0x1c1444949998896) (w 0xabe2a682ae940b 0xbd20d0c3d30341 0x19a44ea4a658e0e 0x2a6e3838f0293ab)) (q (w 0x106a411c44b1045 0x1be400d441b8896 0x1a0e34186948037 0x226a34ac44b1665) (w 0x1a14188489b8e0a 0xbbe13682ee8623 0x832164c10b0591 0x1c20f420d8446)))) (q (q (q (w 0x107e38385c0800f 0xc22e0c7031e3d 0x240c73d40318e0e 0x21ae6eb886a9207) (w 0x832177c70505dd 0x1c1c003420d8bfa 0x240e37b8902800f 0x5ea435c70710d5)) (q (w 0x149c3ca4aaf80e2 0x1e561a58c5f1b3e 0x222a558cbd100be 0x29bc5738caf0612) (w 0x246c1048eb30bca 0x41c38f8b95156e 0x1c4438784f3151a 0x1c42279c05f1562))) (q (q (w 0x28c2279c4f314d6 0x15145bf4a318bfa 0x2b0e5f788f0951b 0x1e4a546c9a1151a) (w 0x1c7c56a80711686 0x215e1ff88568f27 0x215c5f78a3111d1 0x2ffc134847f0cc6)) (q (w 0x41c2a28a8d0f26 0x82455b890e8f27 0xe5c38f81071612 0x1e4c4b8896308fe) (w 0x17c5e88ab109e6 0x13ce27a8822872f 0x3ad22fdc21d0bf5 0x28423c9c52d00d2)))))) (q (q (q (q (w 0xe5a42bc6690cc6 0x13946b443979cca 0x1c347b48d8a91d3 0x29bc39d83ad05c6) (w 0xfac10b89431352 0x12940838a1b0e3e 0xfae1cb8991120e 0x85a386c6e7071d)) (q (w 0x85e08383971436 0x284c0a488210b4d 0x1e0c3cb8a391ce6 0x10a42a28ce91286) (w 0x41c012845f0cae 0x26a41f589ef1436 0xe5c4c88907042e 0x10a40a385a6842f))) (q (q (w 0x7b21f5c397020e 0x2fd42d34a8d80ae 0x27264d485b71392 0x1c543568a8d0939) (w 0x284c30f8ead1c76 0x288c4e489ef0cb6 0x28ea4e4c6571352 0x250c4e483bd877a)) (q (w 0x9410b83eb08be 0x286c394857d1322 0x41c214839713b6 0x14e4299800e804b) (w 0x13c457c802e842f 0xbe30f82530d1e 0x12d21f5cd330c7d 0x12c633484b10f26)))) (q (q (q (w 0xfea278c3971445 0x6ac1d543fb872e 0xb04456841d069a 0x12344048af71116) (w 0x1c7c337861f104a 0x2a04288888a8357 0x3b4c59683ab94de 0x940838397120e)) (q (w 0xdac12c88d28a23 0x14442e48527115e 0x1446012834b072e 0x250c28885e50171) (w 0x1c7c01289a907f6 0x6ac50940b9872e 0x5e21fdc2690357 0x4a45bc45118412))) (q (q (w 0x814094c4310d8e 0x14440c2894307fe 0x204c3fe879f0f5e 0xc8c2a2858510b2) (w 0x1c1c278810712f2 0x1c7c55b89270172 0x39aa3c9c397004a 0x1fcc40385c509ea)) (w 0x5c44ed8a1b0a8a 0x211c1048ddd0a1a 0x171649385110f32 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,1491011),(3,93702598165064096694992915),(4,14905446628856175190060),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(13,37783433354946641343717405),(17,17614197995915266153719024705901805612),(18,9334863215206496641044),(20,8043573137642443882629),(23,76473118420323572110500009),(24,3456759799952514301659015063176339587286056964),(32,105015642783903),(33,9150346227178059522133),(45,8191322753158112985223),(47,76473745379914302614069333),(49,1004404982089474194),(57,93091900318813561463128084),(58,761165517469425716),(71,9150233644879191466009),(77,3166850113202627106908418604445470220431294481),(80,137453853139116),(86,539803820480350808250998997125),(90,61662338081325388810788996),(92,9334592981086778081300),(94,1139516820879122591),(99,71939277553794800009076881),(100,67103352950441143683924100),(101,131401304367238),(104,869294794445602846),(105,76472454166386937446080664),(106,8486371569251938271392),(113,76473118397796776538341508),(114,9334863241596990316629),(115,15975249690491451768851),(117,136354408792184),(123,1130525566757953671),(124,117661972979867),(125,959366236768223379),(131,139094060081216),(132,10330320812410021150725),(140,1062973770028261549),(141,1139510222869733524),(148,1961826287973872538827091494158051953879839928302159765524),(159,954848893111279751),(160,954862087519273109),(163,1139547055838175352),(164,127558852468911),(166,7969961813278951940243),(167,1117012568382251128),(168,756672910743371806),(169,16980025501),(183,309520071806429697715292282900),(192,972894630990749843),(194,1116980126815944728),(202,20771540404127926459076675723229036561),(204,2474681780119004701627357191184404),(206,10404391531424638009371),(208,815247201609703581),(211,139104060186797),(213,626472621470478217876404633702),(215,292182261315754679271227121690),(216,15973466271),(220,792301272474824569175759085589),(221,1126026365042745478),(222,127008291610825),(223,2072749),(225,139103119999030),(228,837758051981418645),(242,1135026966690889852),(246,100616858050710),(248,67102393472023290916814995),(251,8560244123286015221929),(258,9150125532102003007519),(262,1040437628942671996),(263,869295345544437908),(264,69287733488148979809892869787776860166),(267,119860794826885),(268,6715317487940734992405),(280,122059280818321),(284,1261096415543894036),(285,8523364151435908554902),(286,548888),(287,106115422920873),(291,1315075283132653572),(292,702645112270397461),(296,76473708499944104191262792),(306,1135026966892191868),(312,10846928735012546469897),(313,10847144917140509089798),(314,10847144912193109417990),(330,12953395357),(339,8560081976655523119113),(343,129660504112334830194294803),(344,8818412966427000774804),(345,8191038984044417564696),(347,869299193835159709),(348,136901277679640),(352,12483674284),(356,299616552193145460409961259033),(358,74959046177398833338679416),(359,1035947774888738918),(361,15973769438),(370,287229897544375163892279705617),(373,6004321182859828938078344638955526),(374,12953575596),(375,108210298305266000844955695),(377,106115691282591),(378,12618104419007622356999),(379,71637415024765417651994760),(390,71937838568131166416920721),(392,279808000370424893023302664236),(393,9150409306713055330424),(395,9335052399374651277364),(396,93091568025196665124528169),(398,120410953269398),(404,277330607695589446404865884176),(406,11363739317949035880468),(412,105564995911824),(413,127006546518191),(416,9150557926048433504280),(420,419256955262025959283009428575090546737158),(426,959367338091946117),(427,100067639189659),(430,1387141674136010772),(434,981897982156275784),(435,9150274193224595308596),(436,1261048029516038151),(443,170428463505446),(447,170437120548902),(449,139105000022111),(458,137453853221047),(459,9335173963580785205268),(461,139103724880047),(465,118210990121095),(467,1396220895764602930),(468,1040449724912705683),(469,139103724560565),(471,139103657509038),(473,869295345007665312),(475,139101174423705),(476,762659318920820336917485920260),(478,20605184085511442051659908490958462996),(480,108202919607636519910301769),(483,1135026966891560976),(484,36573216159650315363590169),(485,981897982156013608),(489,103915996954781),(499,10330307299411780313096),(500,106115691372716),(501,93998336375069806460190758),(503,9298023808193998979227),(504,1135012671898681500),(507,35062058781549237465686036),(509,42041865953985802738430007368923553831),(510,102763306898245296610058265),(514,59243416400319521383055493),(516,1040435979809554582),(524,8523301086195570884740),(525,262470492369558262365773406226),(527,3468379744108645072934),(533,136902620020760),(535,139103791849673),(537,869299743725363377),(547,1139516818798198808),(548,2804229396311381688324),(551,106115691421877),(552,108311694327940),(553,109411205955716),(554,116008275722372),(555,124804368744580),(559,74959636293042663605313601),(560,106115020169376),(561,1459212463857246212),(565,7969952820925856006277),(571,954875284611965060),(580,12027736546106405347334),(582,1044962122311262409),(585,16913375373),(588,8458210500013480715471594657038391),(590,963883583378350214),(591,1035941177416278150),(592,1035945575462789254),(593,1035945575865442438),(595,824258248282652820),(597,106115489956000),(600,3657476037802967013552518815928230494878187526),(609,1139540462594072772),(618,8560158548845311369376),(619,7121294493398921978023),(620,1040435979809603753),(621,14698561690),(622,106114684543133),(623,15053020595190753755202),(625,112709740839044),(627,113809252466820),(629,120406322233476),(630,27381252195),(632,9334592994830807900180),(633,2150187985865937353808242207662086),(635,138548666638360),(645,1117019159479001161),(647,9297969744653545283605),(648,1261043631738003476),(649,129661352860747545828704270),(659,139100905988277),(664,277330608654923736974124138512),(684,9150125539249298513941),(685,981902380739747986),(689,1531274456545656852),(693,106114684543129),(705,188022797295686),(708,3468379737510031597576),(713,569517707998579924663146971289),(718,16711868629),(723,9335169499569818140792),(725,118210990170247),(736,1012738319093439253098075930628),(737,139101174464672),(738,2765504760755528866674296635927845195829420052),(739,137453853221036),(740,100617461899397),(741,126035018123768025208995866),(743,14430150789),(744,1396163716931960851),(748,1139532763662958656),(753,76473819225448391952924841),(757,75564874335436931207626906),(765,972891332455686297),(768,1040432130780553366),(776,732948758678933967724783665156),(782,1697904892435685429),(784,2393586802816498431026433398054937),(796,905329640121639048),(803,905324141154082951),(826,16711999657),(829,262470492295739760873408970758),(831,16711753897),(833,309519165997544756919495245870),(837,74961592134362615101194385),(838,7969952812676565639318),(839,127006747828393),(842,262474421489161483201370275844),(843,15089819494548301324294),(848,138554371571884),(852,1648379043718479918),(853,32039854985043498058162180),(858,131407076245678),(859,940872213290279999756806357052),(867,170432154550327),(874,108203399286036679835312166),(880,129359564235807841105625138),(902,1130507972356915350),(905,16711876777),(906,1139538264241578153),(909,684608721716158485),(910,574473699433001609407595872390),(913,169876224376840),(917,960734560909759639418044620804),(919,1135034664614461636),(926,14027448510),(942,89464975227449398050234376),(943,139101174309017),(944,1769950938648330244),(945,1787965337157812228),(946,106115489980583),(947,15237379927543069704211),(948,1823994134176776196),(949,1842008532686258180),(950,106115557138606),(951,3800452665382795665449),(952,3514653),(953,3547445),(954,1860051520981450790),(955,106115020234921),(956,70126220951341722898841734),(957,139101174407337),(959,106115557081245),(960,3481873),(961,1261043631872221204),(962,15384953880132746117139),(963,8389599339),(964,15643208297164679839763),(965,1751958533056086060),(966,1769972931565568044),(967,1139516820879122592),(968,9150287705672744869909),(969,626448439190468197414020382740),(970,1139537161844334760),(974,3514649),(975,3547417),(976,3318043),(977,76170886807767536089759877),(978,3481959),(979,3416349),(980,689132664120836148),(981,3547421),(982,8523395679382683246727),(983,3547423),(984,7416406362082459566212),(985,106115154387101),(986,1035926878462746676),(987,16711024712),(988,1693419987324559413),(989,1261054627659587589),(991,3350821),(993,3252519),(994,74960153139684087350460536),(996,14905446628856040955950),(999,3481897),(1001,3547433),(1002,1338772745269375909794621639671812),(1003,5829873772402676318229),(1004,1783483730447679532),(1005,139105000022238),(1006,1819512527466643500),(1007,16980435166),(1008,9150648020036314529956),(1009,16980361373),(1010,16710942744),(1011,13893165216),(1013,2531609),(1014,3121461),(1017,35062058885136425397985300),(1018,2548009),(1022,3547447),(1023,139101174464665),(1024,100063678832694),(1025,2393581855892524277896355246432294),(1026,999895335282401430),(1027,5030423864941480190186425791692865),(1028,1139538264241643693),(1033,3547457),(1034,869295345208918173),(1035,810731503327289365),(1036,3285317),(1037,810733705034899477),(1039,14430150857),(1040,16979968157),(1041,262474119257666047147497807878),(1043,3318087),(1044,16980590797),(1047,3481929),(1048,15827774833589406449672),(1050,105015844151461),(1051,106114684649631),(1052,9298203960426504749220),(1053,103366375415977),(1054,139101174472878),(1055,583981039505518140162248177030856465129492),(1056,6308121575647700722020245089493012),(1057,14899724399),(1059,3416405),(1060,139103724880079),(1062,3514709),(1064,2810153),(1067,126450884223017),(1069,972895730971967647),(1070,756685010740740136),(1074,1139521218791415961),(1075,76473708490930306793013320),(1076,70126036420842894237401220),(1077,56830784619348350871534151682574401540),(1078,900800198816596040),(1079,954843394345042004),(1080,869287097864093726),(1081,1396163717401862163),(1082,1134987379439861884),(1083,80273342496880),(1084,981902380337037398),(1085,819735405523927094),(1086,1035908187637710950),(1087,3383655),(1089,120411020517536),(1092,35062058885136427612610585),(1093,139100905971886),(1095,684627416702812184),(1096,810728206269186100),(1097,886400735498763035595321565225),(1098,3481969),(1099,657604719426961424),(1100,8560307180278673342613),(1101,4317033566388563140646),(1102,92367097438248),(1103,7084410015749225414812),(1106,972894631594926281),(1110,1117012568181407864),(1111,9150409303414520447096),(1112,11437373174605322534943),(1113,846776247426293908),(1114,1139529467276435661),(1116,257517825333530544712203034632),(1117,14966947975),(1118,36574359943351278141587476),(1120,31435023117832310411698184),(1122,900803498021822473),(1125,116010624778388),(1130,100617260728470),(1135,16980590814),(1140,963886882651480215),(1141,118211795820692),(1146,117111478493331),(1147,1265568125979082825),(1153,462804790350056340991316879557594156417028),(1157,9150233644881338966041),(1158,16980304062),(1162,851279296895164548),(1163,1540295949854367775),(1164,8486403092793753395252),(1177,13872496543860580065321),(1178,711649014467035166),(1187,864757655955644480),(1188,75566350228091811432489110),(1189,129755862343813),(1190,1697921934396112934),(1191,9335052405979909374110),(1192,9150566960191495544952),(1193,130857387614409),(1194,846844078439378445775824920596),(1195,117112082866324),(1196,118761685786777),(1197,4706091024657542299553403883536518),(1198,14430101705),(1199,15384967400829514850324),(1204,983027758704023976658424315908),(1210,1135017618358567045),(1216,2393586802816498431025333886427161),(1217,160632553142772681280891525772128481910804),(1227,569519521424225367597751271558),(1228,30830486416546749686530052),(1234,1035941177416278159),(1239,1540297599323136085),(1245,810742502202318997),(1250,287228385649131817761157406740),(1251,4464535454786058362900),(1254,138004749852849),(1255,896316943107244164),(1256,1130525565012910257),(1258,12101573059248096878609),(1260,122058744250528),(1262,1116972980930379896),(1264,14429986975),(1269,11363757363134139375652),(1276,981901280825409620),(1282,108202919607636518030991401),(1287,299617156656046268773577433113),(1292,262474118076930293647676858374),(1294,1035927981732978822),(1296,99135754491495030840434713),(1300,1035927977974374454),(1301,104465887043734),(1302,1396207701625069618),(1303,1540295950055694421),(1304,16980025503),(1305,11363577188362450542617),(1306,9297983259302731743356),(1307,972895731106570438),(1308,3383639),(1310,3383607),(1311,35665599322623819349434388),(1312,35666447904377508301373465),(1313,15973728467),(1314,65892360838755939798630540),(1315,2810137),(1316,1265576372786094162),(1317,292182262238213492791027376145),(1318,188022797295667),(1319,138003206545556),(1320,15972687935),(1321,1396180759832092725),(1322,2072812),(1323,12544308438262644121620),(1324,1540278906820018231),(1325,1540278907021344823),(1326,118211393167510),(1327,7969952822025367494789),(1328,93091568025196665124397081),(1329,11363568183911840456729),(1330,12617964804669790674951),(1331,1134995625105424414),(1332,869295345141883030),(1333,119307280253000),(1334,119305065267224),(1335,2072764),(1336,117112082702489),(1337,35062649212482430412857364),(1338,1116981226327506974),(1339,16980123829),(1340,12654988898856275050516),(1341,2072637),(1342,981899631557943408),(1343,14497095839),(1345,7896134311184066854984),(1346,2941271),(1347,15237506058024617959494),(1348,100616455315606),(1349,100617260621974),(1351,1062973770363863209),(1352,8560329705974398525606),(1353,7084351452459381030966),(1354,8523368657784919367830),(1355,16980123839),(1356,16980476092),(1357,1697904892972613687),(1358,118210990096519),(1359,106115355779241),(1360,972894631259349140),(1361,11363739315200122454036),(1362,262470492037476332793191841836),(1363,117110606307475),(1364,309517048717031858147919454238),(1365,106115154288793),(1366,106114684674208),(1367,1261048030589820948),(1369,106113543618702),(1370,104465886789779),(1371,139104999612573),(1372,139100838830254),(1373,869299193835159697),(1374,3416373),(1375,10367592619970448998420),(1376,12581201908815595192340),(1377,136901411913752),(1378,41209232234751843596565138390913327124),(1379,8560226109437797523465),(1380,963858841211682880),(1381,824256599484997779),(1382,869298094457749649),(1383,138554371571901),(1384,8191322751510859006111),(1385,139102919516314),(1386,126456051982423),(1387,1126021967331434643),(1388,139104999948481),(1389,972894631594893460),(1390,1044959372391325892),(1391,127558517137613),(1392,8560329705972452130985),(1393,1044959372659728548),(1394,11363716812595618291732),(1395,16980492510),(1397,103366375415981),(1398,106115489857681),(1399,9298226493818341236872),(1400,106115355779217),(1401,11363716799950899028004),(1402,100617461989524),(1403,1139538264241840329),(1404,1139538264241840292),(1406,869299743590973588),(1407,103366241173677),(1408,8043748802220925706372),(1409,1126024165750956215),(1410,3514711),(1411,2810167),(1412,26297272838392927807021076),(1413,106114214764697),(1414,5756068766866458976280),(1415,127558517030949),(1416,1139534965237235890),(1417,127549993164837),(1418,1121527164670107874),(1419,1396163717401862197),(1420,16845750444),(1421,16980238526),(1422,3514697),(1423,122058073063596),(1424,810733700538114069),(1425,103366375415972),(1426,15975348768584749072392),(1427,1040433780048076967),(1428,6936818032816711508108),(1429,11363577185613537116185),(1430,136354877857879),(1431,99135754459968184181399577),(1432,869291496783978649),(1435,9224371956382669463709),(1436,136902083084312),(1437,1044959372122628260),(1438,7379400237759766667285),(1439,103366375415941),(1440,99517749108884),(1442,257515709381291294091886362632),(1443,111229993457179255739383856),(1444,756683907134595081),(1445,76471937657550115268927497),(1446,31433842382078812268691464),(1447,2793753),(1449,2810165),(1450,2433305),(1451,3210102802481504731174),(1452,35062243352584859074895892),(1453,287229897544375165541547147272),(1454,11437373174605322436639),(1455,16980492478),(1456,10367592616121956859924),(1457,1396180759362314278),(1458,1044959372659425413),(1459,1130533811484336284),(1460,7674638256168252850185),(1461,10367606130769331109908),(1462,180871810457608),(1463,999917878424895633),(1464,118761551200389),(1465,14295908553),(1466,762635447248204008602091298866),(1467,1126024165952250003),(1468,35667591746645609616678932),(1469,122060220833942),(1470,124258908332187),(1472,118761014763680),(1473,3800421137435417001991),(1474,99517748904069),(1475,972895731307806868),(1476,113260906135695),(1477,1337586683192967176),(1478,257506036793998641153001553928),(1480,89464679944432381115809817),(1482,2040009),(1483,1860038328989442086),(1484,122058743996573),(1486,102763306875727298473205780),(1487,12544348967910376710169),(1489,139101174423697),(1491,2040023),(1492,419247152002633912475140212972383449022470),(1493,99136086640974748803276808),(1494,12544348966810663755796),(1495,139104999694510),(1496,2040021),(1497,891803993201492040),(1498,136904701427878),(1499,963857191877664901),(1500,8523413684433733386406),(1501,869295344672047248),(1502,8818412966426128416912),(1503,9150490359409638965264),(1504,136902083264576),(1505,120411020517574),(1506,972895730301067411),(1507,9150553435095270719608),(1508,869294245495963796),(1509,137453383458999),(1510,900799093062967305),(1511,869298644079460476),(1512,2040039),(1513,119860794826887),(1514,16980435137),(1515,16778772639),(1516,129757540024389),(1517,74960817064825511073480744),(1519,106114684666013),(1520,139104932913333),(1521,109413689344135),(1522,74960337616136971368841336),(1523,6936754985170774499476),(1524,1319612968828518444),(1526,1071984270166646959),(1527,2039961),(1528,972869339471618183),(1531,103369909891609126480044117),(1534,8597155632980245651604),(1536,1071983720074371111),(1537,16711999704),(1538,972865490711134341),(1540,869299193432563872),(1541,12751593567),(1542,1116958685332578345),(1543,1044962122310148135),(1544,1040435979809603759),(1545,1004422026868801712),(1546,1044959371854258309),(1547,8560329705973257265287),(1548,106115154460838),(1549,106115154485414),(1550,7674714824508743729288),(1551,855784546662260883),(1552,756688308402987032),(1553,138552693170293),(1554,819750800968704151),(1555,105014636109975),(1556,963880278937100359),(1557,103366241132692),(1558,1139516820744831124),(1559,6896633338210592205112012689809490),(1560,1044962122310688903),(1561,900812292571865160),(1562,36574286079820937403113480),(1563,106115624206489),(1564,9150287690829337960533),(1565,124807187701924),(1566,12101951378660031799304),(1567,756690507426242588),(1568,124806717800596),(1569,137451705606319),(1570,130306625085600),(1572,118761685827734),(1573,1017921279804940452),(1574,106113610014781),(1575,104466155495590),(1576,1040432131183132807),(1577,106115154444448),(1578,257522661221316978011508498470),(1579,8560158547195238596744),(1580,9298023808193663434908),(1581,136347831435329),(1582,131403921899695),(1584,100617462079638),(1585,1134986279256465449),(1587,1035920281392980070),(1588,118761685926038),(1589,963870386419851397),(1591,869295345141809302),(1594,106115154485398),(1595,810740300024455220),(1596,104465887043719),(1599,92367097782377),(1602,106115490046112),(1603,12544348966810663952413),(1604,1135011022027219100),(1605,117112082432069),(1606,7969952822021810364549),(1607,71939277549292849649205350),(1609,11438107347660474605618),(1612,16912425025),(1613,109959283810345),(1615,138004548583588),(1618,841875394796600938701922123796),(1619,7047444454062500708488),(1620,103366241173637),(1621,3394583752916427022356),(1623,16980361406),(1626,16778125407),(1628,9150454357554480742416),(1630,968380035039117471),(1631,968380035039142047),(1632,299617157098853683939135242248),(1633,106115690315806),(1634,1261054627055607827),(1635,287229897544285106193853259796),(1636,103374595089849083843035191),(1638,139102650900639),(1640,139103120777415),(1641,972894631594729605),(1642,981897982156210240),(1643,11437512780695877263367),(1644,62871559003799854209179781),(1645,869298093987979421),(1646,53199119357155448965939336),(1647,539798683504857145659517714572),(1649,869278299288141848),(1650,9150553421901131186296),(1651,103366375415956),(1652,16980041887),(1653,108203214755541697383784486),(1654,9298127387684947132540),(1656,869298644079050780),(1657,1139516820879220884),(1658,1697874653382606856),(1659,36574359997418661516353544),(1662,1139516820879220900),(1663,106115490046128),(1664,16980082867),(1666,8781650096413811916950),(1667,89464348038143194538647559),(1668,124825944802264998271008806),(1669,118211795779732),(1671,99135754491495030974652441),(1672,108312969494662),(1673,1261030437799796743),(1675,76170185763930494244798588),(1677,869294244422172820),(1678,999917878961922198),(1681,614085362838499057492575682680),(1682,118761216024733),(1685,959372835784401053),(1686,89464348038150891455676424),(1687,15680200863405396230152),(1688,1071984270166966470),(1690,1932061834005872648),(1691,31433842382079912250122248),(1692,1126021966526472382),(1693,17613609726801645310645872814238875652),(1694,138000857333908),(1696,869294244891959444),(1697,108202698242201285109932073),(1698,119860593524848),(1699,959376134184804486),(1700,968391031363379333),(1701,70126220951332925597876358),(1702,8560262142083443769477),(1703,7969952822025031950483),(1704,137454390329550),(1705,139103657771214),(1706,8191327264457543311495),(1707,118211661054084),(1708,7564011834922329342097),(1709,53198639737299335484866695),(1710,12544348966810663755801),(1711,106115154460822),(1712,855784546461147305),(1713,1396151622304055327),(1714,117110136447123),(1715,981886983952621719),(1716,981902380739747991),(1717,16711868569),(1718,999917878425231520),(1719,1035950524204638342),(1720,7969898762884168753285),(1721,92367366332456),(1723,114852565071885135562563644),(1724,16980082861),(1725,980480550969046753614878007362),(1726,7785431306752970793092),(1727,108203214796074095909396553),(1728,12544321962256001310740),(1729,972865490711117959),(1732,120410819035284),(1734,756671264898752552),(1736,122059750908061),(1737,129757943226564),(1738,117110136520837),(1739,1540287703718486101),(1740,14295834772),(1742,1540287703718486089),(1743,8486358058452854882472),(1744,16980123805),(1745,465525886210949823445525536671426889138180),(1747,999919528296767638),(1750,99517748977797),(1751,106115020243117),(1752,53198824209243672341971077),(1754,122058542817455),(1758,100617462063261),(1759,122060287893705),(1760,118760745992337),(1762,3088695),(1763,137454457340082),(1764,118761551708293),(1765,122060287778969),(1766,887312492832915590),(1767,1261037034869596185),(1768,9298028307393566179382),(1769,13959954591),(1770,2039913),(1772,972894630990553221),(1774,26297272838392927807053849),(1775,120411020066971),(1776,1540287703248609299),(1777,139102650900663),(1778,999917878962176135),(1779,118761551200403),(1782,972894631594533017),(1783,8560239617486827618436),(1785,1693419988264484949),(1786,15973605566),(1787,972894630990479507),(1789,93091568137790504300855325),(1790,8043649714781443809426),(1792,139104060186781),(1795,118761685426323),(1798,139104999694519),(1800,7969898751338826875015),(1801,7969898763983680381063),(1804,106115154362518),(1806,118761685434515),(1807,139103389237426),(1808,7933005268139679883414),(1810,98967322140813),(1811,100617462030484),(1812,1135023667215736916),(1813,138555109671032),(1815,8560113501852780404871),(1816,8523395679932774531204),(1817,103366643851433),(1818,591805464962424588981524570308),(1821,127006882062505),(1825,126451958227017),(1827,1693419988264484917),(1828,103374595089852933274583095),(1831,1261037034802487321),(1832,118210789040281),(1833,1017926228882333860),(1834,9150292209824074612856),(1835,16040902799),(1837,3468379745758382317621),(1838,1044931881915711621),(1839,36574359997418661516353556),(1840,14462706763836066160646),(1841,138003005079700),(1842,2039977),(1843,869295345343258793),(1844,14497210528),(1845,32040039506528530462162974),(1846,118761148915865),(1847,1139516820879220905),(1848,14698586313),(1849,1540287703248683081),(1850,1540353676026765394),(1851,7859258841836291530886),(1858,959372833770864776),(1860,117659958976631),(1862,136353804632183),(1863,118211594469526),(1864,14430150852),(1865,13893181600),(1866,16778797215),(1867,1040437629077045417),(1868,999917878961823879),(1869,999917878961578119),(1874,16980590765),(1875,124808865546388),(1876,1261043631872221192),(1877,252559716987521837668862312452),(1878,130857387352233),(1880,28412966877248818111520788),(1883,1022632168554671295363698581542),(1884,1072180899965941583060912234534),(1885,113945612425733335698300966),(1886,999917878961954963),(1888,16980476083),(1889,711654505246302225),(1890,7822122094977765023765),(1891,954848886466486293),(1892,118211460210841),(1893,1067448230181314708),(1894,262471399174598936929398964252),(1895,51177630760659505729110241412768743430),(1898,864795044384989340),(1900,138551350993009),(1902,959382182505652357),(1903,963883583378350217),(1905,972865490711109768),(1907,10330316306611035054088),(1908,1396172513494884393),(1909,1261024939771830280),(1910,1261054628464893960),(1913,959372833770766469),(1914,959377234501771397),(1915,1932073379280691225),(1916,99135754595085519656919108),(1917,89464347790445215167488017),(1918,99139185693982980500168729),(1919,118761551274117),(1923,8191327264456335212694),(1924,2150190453584401461496005454520324),(1925,89464347903039054343864345),(1929,1261030437329993735),(1930,8560329705973257527431),(1936,1035927428419862556),(1943,99513923018780),(1946,869295345343234198),(1949,10920940892388331790341),(1951,89464347790445215033270289),(1957,105561505865835),(1961,7951437456570546440298380358909958),(1962,8707881124070914588813),(1966,12885893227),(1970,9334903781686459678748),(1971,118761216024729),(1972,12819292332),(1977,139103120662711),(1983,869290395795685400),(1986,11363433064927097757716)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613616 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x171436683fb06f9 0x6142888797147a 0x25e44f7810703ba 0x2adc49380b90e0e) (w 0x17941cb80250e3e 0x13cc40343fb8f26 0x1b1c77482670fe6 0x37743cb8a3d16ba)) (q (w 0x286c2a289070f06 0x3982279c3ff124e 0x99c13482630f1a 0x2d742c383b1077e) (w 0x204c3fe8a390862 0xffc383884f108a 0x35c3c0880e8763 0x238c010801f0862))) (q (q (w 0x8c435583ad0a52 0x159c2ee8a6f0c1e 0xffc2f289ef0aca 0xec42f384f314d6) (w 0x250c3c985e9040a 0x1c7c55b892707f6 0x13c419180b9004a 0xe5c50d810712f2)) (q (w 0x29ec218401f8a8a 0x1b1c51e880b0463 0x250c1ff8205003e 0x25e419180b907f6) (w 0x7e1cb84f1020e 0x1e5a1d8c865120d 0x14441d843bf8eea 0x15142c288590f3e)))) (q (q (q (w 0x41c1288e8d13de 0x2adc493801f0afa 0xec61cb80250e3e 0x28f41be86370355) (w 0x171458487970d9a 0x7740c282090a22 0x94474689a913de 0x15f450d810708be)) (q (w 0x1c7c55b8927003e 0xec42f28397004a 0xeb43608430830b 0x1e0c3ce8a6f1022) (w 0x9444d483ff120e 0x13c400f8a1b08be 0x6144a18205004a 0x7c4328107072e))) (q (q (w 0x7e012839713de 0x250c1ff81ff0251 0x204c3fe87af1462 0xc8c2a2858510b2) (w 0x1c1c4bc84f1020e 0x1c7c55b89270172 0x159a094c397004a 0x21cc3638a650cf6)) (q (w 0x203451e8a39108e 0x17a411885451016 0x250c1ff81ff0bce 0x2adc49381291462) (w 0x286c4bc83230172 0x1c7c0128107072e 0x284a05cc01f09e2 0xbe32b865b005e))))) (q (q (q (q (w 0x7c25280b908be 0xe5c50d855d09e2 0xba00fc025020e 0x9141b14025894a) (w 0x2e62fc8d6c805f 0x1c1c40186dd16ad 0x6165e887948253 0xd2c2e48b410f89)) (q (w 0x19b43568b148357 0x2cf447c42058c3e 0x23b4086890e8463 0x9a43318c5484a3) (w 0x3c8408688fe872f 0x1f5c1ff839717c2 0x94410c82311462 0x2adc08385450e52))) (q (q (w 0x6145f78b950e3e 0x109a02fc01f00be 0x61676a83af073a 0x99c13485e91331) (w 0x28e45ae85850b0e 0xeb4218880b147a 0xec61cd888a8433 0x26420dcc1b903cd)) (q (w 0x241c3c8811302a6 0x3920a9c05f003e 0x86453741e79462 0x6e210cc94307fe) (w 0x28bc42c88130f5e 0xe5c509838303fe 0x45408281ff0432 0x26a4746892707fe)))) (q (q (q (w 0x15f438f81ab156e 0x54c00f80fd0a8a 0xc8c07281e71286 0x41c02f89791446) (w 0xd02072ce6500bf 0x156400f410594da 0xafc570411581ca 0x284c410861f1d4a)) (q (w 0x45438f8a230cb6 0x286c02f80430cae 0x39400f8117124e 0x46a08ac0e51322) (w 0x45402f801f01fa 0x288c01288668237 0x10c08a811b0f22 0x286c02f801f0aba))) (q (q (w 0x19844bb401f81ca 0x199c49540258cb2 0x3634619405f9282 0x17bc0e140e59936) (w 0x199c4d341159a8a 0x17c4309411b92c6 0x6ae375838882a7 0x1d646a285ef0fb5)) (q (w 0x2bdc083871f091a 0x3940128c670c3e 0x6e600f80030cae 0x79e420842d06f5) (w 0x2c0c08a88e9071d 0x2b8428f8f6906a2 0x38ec756827f0e2a 0x7fe38f83750c3e)))))) (q (q (q (q (q (w 0x10bc08a8e0d1635 0x390c4f6871f06ea 0x157432b81b903fe 0x1d6400f80030afa) (w 0x2f5a0ffc01f020e 0xeec4e28941083a 0xafc4108925022e 0x1bcc30f871515c2)) (q (w 0x1c7c0dc80030cae 0x41c3ac89a7131e 0x260210cc1ff003e 0x35120f3c33f03ce) (w 0x16dc10e85fb02a6 0x54c1de894082a7 0x1ca421781e7120a 0x1432b86f30dfe))) (q (q (w 0x7fc4d3898f142e 0xc10c8e4313da 0x54e00f81070eb2 0x39a40f3c5ef1a89) (w 0x16dc11488290c26 0x54c08b8817124a 0x263c10c8e4313da 0x41c00187590e3e)) (q (w 0x19644f34153803e 0xf54719421993da 0x195c30f871515c2 0x7c0a981b90006) (w 0x16fc5ae8e6a843b 0x2d6431b848509ea 0x22247588b091082 0x43410481ff1452)))) (q (q (q (w 0x28444f68865120a 0x275c50b821d1c86 0x6e40a987591e5e 0x1bfc00186f3020e) (w 0x5e200fc545003e 0x154445641079492 0x6e60928de682a7 0x15ea0ffc4111635)) (q (w 0xd2441e421d806e 0x2a921a0c3ad1eca 0xa1416043498a96 0xbae12282ea8707) (w 0x2b8a1dec5ad1b81 0x18c21fdc61f0cde 0xd0220ec69908de 0xd064d180050852))) (q (q (w 0x256a17dc2fb0581 0x7e40bc442784fe 0xe3a217c78f085b 0x114222fcf6906a2) (w 0x11d42378013002a 0x184240858889e3 0x15663b08f5289e7 0x16fe3908551166d)) (q (w 0x1419f82430061 0x366448d403186ea 0x177656b80148b8b 0x16122f8c39f07d9) (w 0x2fc06d45fb8a9a 0x1b0606080d88d57 0x258c4ca83410b85 0x13ec28c80128683))))) (q (q (q (q (w 0x115422885728b87 0x2c6a3bac00f002a 0x48443b478d952e 0x1e561348b968f27) (w 0x1ebe0bc87eb0659 0x9a43e2c94d1c8d 0xd823ebc33f0cc2 0x28e42c28a4d0d96)) (q (w 0x5e43cc8797157a 0x200e37683868fe7 0x1fea30ec61d0f71 0x3922403cb171dee) (w 0x22ac45087fd1472 0x1c2a406c6ff0e16 0xdaa407c89b1d76 0x1b44f748118496))) (q (q (w 0x1b4c5b5481391c6 0x15e23f9c7f302f2 0x3c0098455027a 0x209634c84f1002a) (w 0xfaa432cb6d096d 0xfae5ab837d0db6 0xfaa433ca2d0ca1 0x15e2094c1290dbe)) (q (w 0x3aa2439c6311376 0x226e4f7888980e2 0xcb2469c4151be9 0xcfc45e48e98216) (w 0x1a9464584b0929b 0xcb450285d101fa 0x1ff419f826919ae 0x228443f88ab0ee6)))) (q (q (q (w 0x1bfc38588a9163a 0x3d9a258c47f0dea 0x42c487495b8b62 0x260637f832d0fae) (w 0x54648782c902a1 0x28424e2cbd51241 0x25dc08a8bd50fae 0x295434c86ff131e)) (q (w 0x22ec3ba49c994ee 0x1a642d88dcb0bde 0x12c4223477594aa 0x23b448082b311f2) (w 0x3dcc00284290e52 0x34478983408567 0x54448982c90216 0x1dcc3cf84290e52))) (q (q (w 0x1bfc37a870b1156 0x260408589c481a3 0x1dcc15980d1065a 0x1bfc37a870b1156) (w 0x3dcc6d08a6f075a 0x546134812881a3 0xc5c5ea898b1232 0x1bfc4e480d112c2)) (q (w 0x3942f785bd0852 0x1dd4412855116e6 0x34653b8da114aa 0x136c5388ded0be1) (w 0xace2d88a6f0aa2 0xd066a2875919a9 0x111e134847f0251 0x27b4160839b1422))))))) (q (q (q (q (q (q (w 0x265208ac977022a 0x26dc23f80a102a2 0x25944d882c10736 0x1c7c37f81150eb2) (w 0xe7c07283410bde 0xd042a884db16e6 0x29bc0df869901a2 0x1dc36040d194aa)) (q (w 0x16c4736407789d6 0x28443eb898e822b 0xe6e37f89770386 0x227a258c6b311a5) (w 0x146439e8a4314e2 0x16c4734860f0452 0x290c5b945f18bf2 0x222c09486b31852))) (q (q (w 0x28441cd802504d2 0x1bfc2be89770386 0x70e53785f91092 0x11fc5218b731361) (w 0x9a440781290d46 0x26dc4b289950cb2 0x1e340e187590142 0x1c7c0df85f91092)) (q (w 0x2282068c0d10dfe 0x1d3c38586a3150e 0x1bd447f866508fe 0x338c3ef88f9082a) (w 0x1bfc3948f7f120a 0x98415384b48387 0x188c314847f153e 0x2f54490837d08b2)))) (q (q (q (w 0x1ff458e85790b8a 0x22ac45480fd0216 0x1bfc19f8e47117a 0x18ec5428a58854f) (w 0x228438586c90d96 0x24643a786a3150e 0xa9c5ea82ed1316 0x29dc6d081bf0dfe)) (q (w 0x21fc36e83c0854f 0x1d3c45088bd0d46 0xbb4723810b1342 0xc5c4cd891317aa) (w 0x6fc21486ff054e 0xa9e7b98a771b42 0x2f5410cce430431 0x17bc5b981c3054e))) (q (q (w 0xf443ba88250aa2 0x29bc6d08a77075a 0x70e3c680d114aa 0x15e42a18e75195d) (w 0x2c5c19683f901fa 0x22ac3b987fd0dfe 0x2652153c8a11472 0x16fc4a743179002)) (q (w 0x154426d839f0bde 0xfe4421439b94de 0x228454d8a87096b 0x1b1c25a83c08b7f) (w 0x216442a87fd0f4a 0x1c2c36486cb14b2 0x284461484b58b7e 0x171637f857d13da))))) (q (q (q (q (w 0x17644d8847f0969 0xec42e244b58dfe 0xe6c1f684b50eb2 0x136c1cf85ef06ea) (w 0xd042a88b7314de 0x70c0df8a550d32 0x28605083168737 0x1c7c1a085ef0736)) (q (w 0x70c52a8699037e 0x391c23482a6862f 0xe6e37f898f0b8a 0x16fc234847f1361) (w 0x25fc4db8e47054e 0xeb437f839b0eb2 0x29bc18b85f91092 0x16b46df42a78386))) (q (q (w 0x17143ac84b48737 0x17e41cd8849054e 0x17e405083170386 0x70c0df871f062e) (w 0x17e42f783408143 0x21241cd8218854f 0x187c1cf8ae0862f 0x154426d8b730432)) (q (w 0x1a6415383170682 0x29bc0df80a10cae 0x28606881c314aa 0x1d841e087a50f11) (w 0xd8403386c90d96 0x9bc3cb87e902f6 0x11fc19f8129150e 0x64c4f789a90d46)))) (q (q (q (w 0x136c5b98f730e9e 0x276c41285510bde 0x6fc17683ad14aa 0x42c5ea8a13165a) (w 0x20f42588775120e 0x249c53b899114de 0x39c441240d19b42 0x1dd4068865b13de)) (q (w 0x1d6c50984b11186 0x2f5441e8da114ee 0x28451187290852 0x1d3a068ca6f14aa) (w 0x3a409e41c38d6a 0xacc2f888ac854f 0x2b82159c1bf14de 0xf04509861f0ce2))) (q (q (w 0x4040308ecf0d92 0xef44f7878302fa 0xc8c4718979045a 0x10c435d8327063e) (w 0x2af43d2879d1016 0x1fdc3fc87fb147a 0x250c1ff82031162 0xcfc2d3814707ae)) (q (w 0x6fc51189db1322 0x241c4df8a6f075a 0x34452a86990566 0xe6c0a941478142) (w 0x28c44a7415396e6 0x29bc1ba814707aa 0x34452a869901d6 0x3da465740d18142)))))) (q (q (q (q (q (w 0x1a6407580d11352 0x3460df8a550142 0x27bc32d87db1425 0x34434c80eb02a6) (w 0x284511871f14aa 0x16b429c860e8143 0x51e5b08aae81a3 0x130a0a8c70302a1)) (q (w 0x11520a9c4f1104a 0x3bfc37288290026 0x13c40a985730372 0x27b432e89e682a7) (w 0x2ec405041bf90ae 0xace73a874c8143 0x111a18bc6df1ce5 0xc9e331831f8e0e))) (q (q (w 0x9a44078c0b0edd 0xd064b6866b0dfe 0x17bc39d869913f1 0x26741d8c1ff1ee6) (w 0x2a5c5ea89f50682 0x7c4fe89e30e3e 0x1d644fd43418142 0xd041ebc9b3077b)) (q (w 0xd0600f80a113fa 0x1d3417f8c130e21 0x2a5c5ea83af16be 0x27d21f6c3410e3e) (w 0x19a418f43ff97a2 0x7c4fd896d13c6 0x1ae4543431f8142 0x80c754879710ca)))) (q (q (q (w 0x33a447d893900e2 0x11fc18f899d17de 0x25b44f186690682 0x7c1f689b313f6) (w 0x17bc4fc431f8142 0x1cec5d78699195e 0x187c1028b150d5e 0x1c7c18f89f50cda)) (q (w 0x81600f80a10682 0x28e418fc5e50b05 0x3b121a0c8a10b7e 0x1e7c4ce842f0f66) (w 0x261c72388ab0682 0x11fc3af88fb0ef6 0x27ec3328bd513ea 0x1bfc102801f13c6))) (q (q (w 0x28400f83d70142 0x27f4732820487af 0x816050801f07ae 0xeb41f18ec51179) (w 0x1f5c53b898687af 0x7c4b68bd513ea 0x27f21f6c7070142 0x8141f6842f972a)) (q (w 0xec21f6c0a1003e 0xfb44ce83b18e3e 0x10ba1f6c0a1003e 0x7c1f689b3077a) (w 0x24721f6c2050142 0x2f43d989390592 0xf5c53740bd933a 0x2f544fa8659067e))))) (q (q (q (q (w 0x1d7c47d877b130e 0xfb44fd83bd1366 0x2f437f801f0142 0x261c4fa86f50cb2) (w 0x1d7c3bd8bd511f6 0xfb44fd83bd1366 0x81421780a1003e 0x1602050c01f0142)) (q (w 0x15ca05ec44b089a 0xe1a102c4690b66 0x19408443bd850e 0xf5e37486308213) (w 0x1e4a1bfc26106fd 0x19f426943ed8262 0x10be23485b30126 0xd02218c47910cd))) (q (q (w 0x4043b5444b88fe 0x209c3e344b5821e 0x160604086388987 0x266a2d3c67d15c5) (w 0x24122dfc9a70cca 0x160a2e2c8ff0cb2 0x176651c8b970c6e 0x17c649086591249)) (q (w 0x18a648d86651249 0x313a359c00f08a9 0x2cba203cc57080e 0x46443946c188fe) (w 0x1d6e43889648233 0x35823afc161071d 0x1dbe376883d086a 0x79a3bac10b1cbd)))) (q (q (q (w 0x7ec0be41e78bf2 0x1e0e1928f3e8ef7 0x193432780590939 0x1d7e143875e8f13) (w 0x1ad23c9c4591b11 0x165c182864b0a3e 0x1d343a786e50e1a 0x17d42d0858e8c97)) (q (w 0x1d4c6f18a1e8fb7 0x2f2c37287da8fbf 0x280c3ef8a169003 0x2f4450d8f5d1346) (w 0x196450b47df941a 0x2f2c7ae480b8e16 0x209e62e86b4904b 0x3d2c424c4110e9e))) (q (q (w 0x2094373871f143e 0x17d42c786350916 0x2b9c3c38a1e90af 0x379442b849f0a3e) (w 0x1e1e2fa86350b1e 0x190c43f88a11015 0x11e42c68f0704c2 0x17d437e86870d0a)) (q (w 0x16362a789f70de6 0x268c3c386e51049 0x44403887d48c87 0x80c6628e5f02fa) (w 0x120c1308ad1127e 0x21fc31d863d08f2 0x1c2c45588a10f3e 0x274c3438685056a)))))))) (q (q (q (q (q (q (q (w 0x197c37986fd1346 0x1dd43b6898c856b 0xecc4918cff03f2 0xaec6cf8295153e) (w 0x2f2c3738727163e 0x197c15a89b90822 0x16844fb89e90de6 0x268c2fa86430b32)) (q (w 0x1f7c50186fd0c6a 0x2c8c3128a98856b 0x286a293c70f0a4e 0xad650182b5174e) (w 0x190e2a785990b1d 0x31a215ac2b51201 0x16947288a1b0b1a 0x1f7c15a8159174e))) (q (q (w 0x1c2a15aca031346 0x7840bc458d99ea 0x1e1e27885728d0b 0x34ea3eacae50ac9) (w 0x202e1be87df84c6 0x209619f8101021e 0x177c1b087ed0e6d 0x1fb61e286f9022e)) (q (w 0x20fe3ce884d107d 0x1bdc08b8ac1190d 0x219e2fe8b9890af 0x6b2180c3011811) (w 0x7a4078839f0396 0x13a42a041ad8e7e 0x21ce5b9887189ca 0x227e56981ad1b4d)))) (q (q (q (w 0x21ca458c6130e42 0x2822439c9fd0aa2 0x183c439801f1162 0x21c2439c6130442) (w 0x8843078873172a 0x1d6450342218c26 0x369c461c9b510e7 0x88c0f482210142)) (q (w 0x2b4c46141e98c26 0x88c11080a103d2 0x2b4c43941e98c26 0x7c390873f0396) (w 0x10a4307853f046e 0x6320e5c1e90c26 0x12f439f839f0392 0x1c8456981ad0b2a))) (q (q (w 0x21cc309860f03d2 0x32ba0d6c01f0396 0x1c8439f41cb886a 0x7c30989b50396) (w 0x72c0de8d528397 0x230a0d6c4e9035a 0x150411a889f003e 0x1c8427284e9035a)) (q (w 0x35420d6c6130c1e 0x13a44588a091806 0x6b60d6801f0e42 0x27ca0e5c0a11369) (w 0x19943ba42218142 0x17541cf81c8846f 0x88439085510aea 0x184c39088b10e7e))))) (q (q (q (q (w 0x8420d6c1ad03d2 0x26220e4c6df0686 0x2afa0f4c987003e 0xa141c38175067a) (w 0xd0e2f783948423 0x1bd416445d58e42 0x1c863338a068593 0x10f419b8765070d)) (q (w 0xd2c1ee825907d2 0x163a19bcba319fa 0x2f5450048738916 0x27ca458c6fd113f) (w 0x17cc0a948d39bc6 0x153c2cc85cf1a46 0x3af406449019412 0x173c0a985f30c86))) (q (q (w 0x462064c54f0b32 0x1cec3a186e30dca 0x7fc27888790d32 0x175419b83b10192) (w 0x8dc4f241198142 0x1ecc48f876f16e6 0x281c458878f03f2 0x8de73789890dea)) (q (w 0x1d0c39f869b0bc5 0x240406488fd046e 0x46405085d51cde 0x32605088d31762) (w 0xa92069cde301a5 0x1b4c12087750cae 0x1e6455e836106ba 0x3994504411982f2)))) (q (q (q (w 0x10e441e82770232 0x262406986fb075a 0x247c0fc810d1cde 0x378c47e87b30f1e) (w 0x33aa069c0c9003e 0x9c78484830da6 0x3e145d4836106ba 0x280455e895f10fe)) (q (w 0x5fc10887990f2e 0x2c8417482070df6 0x20f41f4891f1312 0xeb41f083e307ba) (w 0xe1a08cc01f1396 0x84620687651a02 0x8461088ab90879 0x4641088d7907d1))) (q (q (w 0x1c3c32b8ba311b6 0x25bc5ca89e51696 0xdd415a80d311fa 0x262208cc0c9003e) (w 0x7c07e811319e6 0x8de06983368423 0x1c2a15ac01f1161 0x1e7445482b50e42)) (q (w 0x7c4c486fb12de 0xcde5d188da856b 0x8dc15a817f00d6 0x23f410881191412) (w 0x32400f80d312de 0x247c103833681a7 0x32400f88fd1c02 0x7fc43c40d381a6)))))) (q (q (q (q (q (w 0x7c2ea80d30d32 0x168443940c98192 0x30344f740d38be6 0x231c72788c88233) (w 0x22ac3cf8e5f1d86 0xe0c32a41ff8e16 0x23144b542118c3e 0x17cc6b642379692)) (q (w 0x1ac77542b58b42 0xedc6f180c8866f 0x21e400f89f88193 0x163c37486548707) (w 0xede374858e8763 0x163a1f0c5a512b1 0x2dba21cc45308aa 0x17b40d645d58be6))) (q (q (w 0x17ce00581688bc7 0x193234dc65b1df1 0x23a2390c6ad092e 0x121c094473f878a) (w 0x37a243c70704de 0xf0c18c4743846a 0x1d9637685748633 0x1dbe12e8c4116c9)) (q (w 0x28e45438cb50b05 0x8bc3bf843e8f1f 0x21ce074816a8f67 0x39ca458c2d50879) (w 0x1e5c55e8a3914c6 0x231608585110f32 0xa8a459c76d1165 0x2844c447778eee)))) (q (q (q (w 0x23262fa8ae6918f 0x3412469c6990c61 0x23a60fa85210a4a 0x1c1413784830c81) (w 0x1986330870a8c83 0x20c629788311109 0x160a480c515093d 0x2d4c52c491388f6)) (q (w 0x24fe2fa8b7a9247 0x240442dc22310b5 0x24062c8858f02d2 0x12724a7c75913b9) (w 0x10443a747e78fce 0x17d424f89010a3e 0x24062d1858e893f 0x115422985f5129e))) (q (q (w 0x40c0888768929f 0x257e732885c92b3 0x24024c0c0711dd9 0x240622a84530bea) (w 0x16946668f7302d1 0x163c2cb875310ea 0x335448089dd0bea 0x139c22984eb129e)) (q (w 0x2c7a480c45509c6 0x1b9c221843f05ae 0x5b474a84170446 0x1b9c1c4494f82d6) (w 0x10fa4c6c411072a 0x6524e2c443139a 0x8d400b8897021a 0x65637b81f9045e))))) (q (q (q (q (w 0xa224e2c9c50e9d 0x19d643e8c8f0cea 0x216403a87fd14a5 0x19d41cb8e7310ba) (w 0x27141fc84150e8a 0x1c3c4368657032a 0x138c2738453172a 0x21bc2a2887b0e0e)) (q (w 0x201c00b46759762 0x5e23082951122 0x65400b866d1a95 0x151443d845308ae) (w 0x3a5449a8bb110de 0x19fc3398d4a802f 0x35441fc801706ca 0x114c22b86750e9a))) (q (q (w 0x1d4c456875719aa 0x240443c80a110ea 0x5e27584e309ce 0x21d43a98b951159) (w 0x139c48088790142 0x74a1b2c4eb09c6 0x263400b41d3814e 0x1d5c66a888f129e)) (q (w 0x240443c80a110ea 0x5e27184eb09ce 0x28e42b28a4d00e5 0x1e643cb8abd108e) (w 0x1bdc2a2807102f6 0x21b42f2895f0226 0x22b45d8886f06ca 0x21d444780170ea6)))) (q (q (q (w 0x139c48088790142 0x2aea039c4eb09c6 0xcdc07e889715fa 0x28bc42c879f155e) (w 0x118443d885d0e0e 0x654039889118ea 0x33545d8886f0a8a 0x17943a988ad0eae)) (q (w 0x5c2fe893502d6 0xd9443680a110ea 0x139c4808879111e 0x22b45f784eb09c6) (w 0x21e405088750ea6 0x13ac27184e71202 0x1ce62e8210802f 0x3b2c31882db17cd))) (q (q (w 0x84616a8c4a832b 0x16c42bd42d58882 0x138e2f68de486cb 0x125c37785d30029) (w 0x2d9c31844e78c3e 0x7c37b8a2689d7 0x1e6c1918d2e8ba7 0x27bc44d8a2300e2)) (q (w 0x289a191c6570cde 0x2c1c1bb46738142 0xaec20a83f28ceb 0x9f415143f3873a) (w 0x201e0508e2a8cff 0x1cba42ec53b0999 0x21be264886d95ba 0x13f412f802d0999))))))) (q (q (q (q (q (q (w 0x1336397862b05be 0xd2c63a80551831 0x3514007801690f7 0x14e45e9801510fb) (w 0x39a430c85ef111f 0x225e2da86131123 0x28ca44dc07b0d55 0x215a491c5451246)) (q (w 0x9a45b14857878a 0x51e19f8146926b 0x36201dc03b0439 0x87611580e10a36) (w 0x146e57987eb02f9 0xfaa4a7c32f0efd 0x257e383826908fe 0x18413783bf02f9))) (q (q (w 0x3cd41a882c084df 0x147c2918594931b 0x27260388d2c8a47 0x28da4e5cc171a95) (w 0xf141ae49cd892e 0x154c6a749d38216 0x208e286882293ef 0x76a4fcc66b1e15)) (q (w 0x369a1f7c1d507de 0x28e44aa4a038bda 0x25563cc8797157a 0x2bba096c12d06c9) (w 0x11b44a584d30a72 0x135626a81f686cb 0x6e36c86df0035 0x6c42b86d70fd9)))) (q (q (q (w 0x1fb61ee8ace8037 0x252e580848b001d 0x28e45cb8c0f0b05 0x28b6237857a9453) (w 0x332056c4e50159 0x1d44c3430b8616 0x29265de874a9477 0x231a169c2d30ca9)) (q (w 0x7a22cec9930b3a 0x7a64c9859d174e 0x10e20f5c1eb0c2d 0x58e718816302ba) (w 0x23022cec00b0279 0x2622460c52f0402 0x37542d185af1476 0x2f444c54a3b8e22))) (q (q (w 0xfe4208897d072e 0x26144c3843f0a8a 0x2e545d8822f12c2 0x24621cbc991052a) (w 0x804297886517a2 0x1c457888cf131e 0x25844c28443125a 0x2e54117886711de)) (q (w 0x1c3c32b8bef052a 0x1dfc20a83cf1322 0x22da1cbc989072e 0x2df2387c8bf1d72) (w 0xd143ef48b781f2 0x23be39e8616919f 0x24661138aad1661 0xe5e4c88ba7072d))))) (q (q (q (q (w 0xefa496cba71321 0x1b4436f8d1304ce 0x2abc51d896084cf 0x2c845cf884f0f3e) (w 0xe5c488899103d2 0x26144c3892d1312 0x26442da89910572 0x3bea15cc9910b5e)) (q (w 0x1c444c84397864a 0x68c0f942b98572 0x20544a78acc8347 0x2abc5a78a568b6b) (w 0x244601b8578902b 0x1d8a185c5250615 0x263a292c06700c2 0x169a496c9850cca))) (q (q (w 0x152440545a784aa 0x290c51b480b8dbe 0x258628c8515129f 0x35f24bec5f51aa5) (w 0xb8405b49858116 0xd4c0af838a85c3 0x154c0928956930f 0x28ee0988c8c9317)) (q (w 0x3722cec0110b39 0x1dfc5944a43817e 0x3542197c32f15e2 0x11d46854a638e4a) (w 0x237e38f88de94cb 0x1c52535c3070199 0x11da38ac61f0ce2 0xbea01ac0350a06)))) (q (q (q (w 0x5a217dc39d05ae 0x17d42c78c490aae 0x226e29d889a82d3 0x5ea540cf550a0d) (w 0x42c48f4237846e 0x32624c4c98911fa 0x147469c4a858142 0x2942834a8d893a)) (q (w 0xc50540a588e2 0x2a6e2d685a113fe 0x159c2b284f50891 0x13d624a8f148893) (w 0xa145f68309071d 0xe761ce8ce6955b 0x3bc1ce80f51455 0xe9460f8ce6873b))) (q (q (w 0x187c1ce86ef0742 0xb8c591439d8696 0xa1416082590c5a 0x1bba1d2c39d0c3e) (w 0x3a4077838f0e8a 0x187c1d2864f0696 0x18b4171837081df 0x317416042e384b2)) (q (w 0xe9432780ef05c6 0x3be1a5861f073a 0xdc435083d50581 0x18b444c847305c6) (w 0x114c12e8c150c5e 0x193c3268bed050e 0xe76077834b0c3e 0x3da407c888b0bd5)))))) (q (q (q (q (q (w 0x202470f871f0d5e 0x3e61ce834b0c3e 0x97468884f508ed 0x1394350872f0c5a) (w 0x187c58c86ef0ab6 0x3e607c80ef0696 0xe444c84f508a1 0x187c12c82e30c5e)) (q (w 0x3e41d2c0ef0696 0x114c60a849c81f3 0x1ac4556865100ae 0xd2c30f80f9050a) (w 0x114207cc39d01de 0x9741cec62f16ca 0x193c326828708a6 0x11de07c80ef0c3e))) (q (q (w 0x9742f5c01710ed 0x15bc317439d873a 0x3da4377825905c6 0x194402b838f0e8a) (w 0xd2c30f839d050e 0x3e623b80f901de 0xb8e30f80ef0739 0x1a8223bc49b1e29)) (q (w 0x11cc1b8862d07aa 0x187c22880391a22 0x974480887687ab 0xe9416083d50c5e) (w 0x3bc1a58651050a 0x187c07c847705c6 0x1bbc39c86a0850b 0x11cc1b8800f0aaa)))) (q (q (q (w 0x974317862d1132 0x3bc1a583a508a6 0x124430f847705c6 0x3be07c8285092e) (w 0x126c324898708a5 0x326451140f981de 0x26f2142c0ef0cda 0x19241a582851832)) (q (w 0x1554588428581de 0x3c23988d285c7 0x97414282e3074b 0x125c1a5861f01f2) (w 0xa1612e83a481f3 0xb8c14289871201 0x3bc324834b0c3e 0xa1607c84970936))) (q (q (w 0x25ea171c75313e1 0x3b6471543a58ea6 0x19241a5838687ab 0x19b41ea445181de) (w 0x3e607c828501de 0x96434e80af05cd 0x10cc4c389cf0eda 0x3e41a5840d07d2)) (q (w 0x2be077864908a2 0x32a401c8acf0c61 0x261c4e7825d170a 0x3bc324834b0c3e) (w 0x5aa057c285015e 0xe1c5f1838b081e 0x2b2c4e740f98696 0x3da2142c34b0b92))))) (q (q (q (q (w 0x13aa1eac34b1682 0x97409a8ca90072 0xf5407480f908a6 0x12742748d690dde) (w 0x187c1c38be30716 0x1924142866f0696 0x26d2057c0af01de 0x10ce00183d58eb2)) (q (w 0x25e44df83231285 0x10cc338866d120e 0xf5450443238cae 0x19b45428a2287ab) (w 0x10343b6443381de 0xd2c07c8aa7070e 0x281c21989bc81f3 0x192414280af01f2))) (q (q (w 0x1d64403443381de 0xa1405780f90cda 0xf5421980ef0c92 0xa1405780f90cda) (w 0xf5621980ef0c92 0xf544df81cb1db1 0xa1433680f90866 0x3e605780ef0c92)) (q (w 0x3ec273846f0af1 0x351c532845302be 0x2bc07c849b0a9e 0x1cc3b640af8696) (w 0xd2c6738b41079a 0x1c9c5dc40f9815e 0x72e4038a0881f7 0x2baa142c2591ca5)))) (q (q (q (w 0x31421eac3e90eda 0x32644de443382aa 0x31741ea44519db2 0xa1c32a834b077a) (w 0x28221dec0af0c3e 0x17d446f44e79186 0x1db41ec807289d7 0x3a42f58ca9079a)) (q (w 0xd2c07c83bd18ea 0x11447154073815e 0x3bc33683ab015f 0x4d42f5407380e6) (w 0x7c4b740ef8246 0x1d1c46f40f992da 0x107448a87408757 0xeac32a849b0ab6))) (q (q (w 0x387c1c78f690e2a 0x1c7c14380730c3e 0x1a6452a438f8d32 0xe5405743ab8026) (w 0x76415385790dca 0xaf430686091ace 0x2454712825f0a0e 0x5842dd84f10c62)) (q (w 0x4c039815502ce 0x19443378bb51c76 0x2ba1dec2870c3e 0xa1c20ec38d0822) (w 0xeac1de8287176a 0x1d4c50543bd8bd6 0x3da4627455b940e 0x1abc1de869d0582))))))))) (q (q (q (q (q (q (q (q (w 0x4c143861f0caa 0x13c431543bd8bd6 0x117e22f82c08adf 0x281c306c54510ad) (w 0x19264fd8a25124a 0x19b67b4870d0e95 0x2f4420ec0570839 0x4644bc46b1850e)) (q (w 0xeac358411981ca 0xef62f583bd0757 0x19c40f6824f1c5d 0x2a645e880ae8d63) (w 0x38643588073122a 0x4c34e828700ae 0x2be4057470d8bd6 0x38645e880130e1a))) (q (q (w 0x187c2f5828700ae 0x15c143814908be 0x15c336445f8bd6 0x117c32285eb050e) (w 0x27f400f8a088cdb 0x74419c82e68e1b 0x63c0c68145044a 0x140c2f58057009a)) (q (w 0x1ac4039862708de 0x17ac14380571c32 0xe3c05741d18d3a 0xa1c02b8e1917a2) (w 0x8a40a242258bd6 0x1bb40c7818d0ae6 0x117c33681d1044a 0x1341de801300e6)))) (q (q (q (w 0x281a0e8c5eb00ae 0x28412089f30646 0x1a74057862b0c62 0xe345448c031ed2) (w 0x15c24d82870c3e 0x300c76080ae844b 0x4c112850117c6 0x7460e885eb077a)) (q (w 0x17ac02b82871c31 0x1bb42b941d183a2 0xef40e884f1139e 0x27ec40d8ca483a3) (w 0xc8e2a88572844b 0x9ca19cc3511069 0x17521c7c4890986 0x42c1f343bd846a))) (q (q (w 0x69e34f81a688bf 0x4260848d130ec5 0x1226371872715c1 0x9741b6834f002d) (w 0x9cc1be44c386e6 0x17d40e1427386f6 0x70e73384111d2e 0x319a281c6f30ba5)) (q (w 0x17bc0d645d3804a 0x17561ec8810835b 0x1dba313c7070bf5 0x16b4452466d8276) (w 0xd0e39283428d3f 0x2582271c55509c5 0x10341ea46b18c06 0x1c563838cd687ab))))) (q (q (q (q (w 0x23a2330c6fd0cc1 0x1be418c46078c0e 0x2b600680ac8633 0x253a360c6630d81) (w 0x1b8c07d47398c06 0xe3e022838e81f7 0x27223a0c7050fad 0x1c1438747478cc6)) (q (w 0xcbe115832e8e1f 0x203a05ec0bd12d1 0x1c0c094476f8e0a 0x1dd637a87748253) (w 0x397a2c6c6f30b19 0x198c4af47d78de6 0x8de0b882369013 0xd921f5c70307d5))) (q (q (w 0x1b44604365811a 0x6160c283f0901f 0x10c204dc1fd0135 0x127c25043f18afe) (w 0x1136226880a8863 0x38406d82fd0199 0x27c432f8a1485fb 0xf6459385c4893f)) (q (w 0x2fdc70c44a1847e 0x1366208827f09b2 0xd942ae82950289 0x7c0498ee30322) (w 0x8cc2db80030cae 0x2b3c16c84448aff 0x134c31985390d42 0x195c00f8039006e)))) (q (q (q (w 0x16dc11981910006 0x2fc402b86508073 0x63c77180390bd6 0x187c11985b70cae) (w 0xe6001857f0ba6 0x187c32b814b1a95 0x2892405c0030ba6 0x46a408c97b0cce)) (q (w 0x30fc42b833f1abe 0x20440c5811d01da 0x12f625e861881db 0x1fc2f580ed1016) (w 0x16dc2a280390116 0x7c2bf8c770466 0x446a540398006 0x12f477140ed8cae))) (q (q (w 0x174c2db84950bd6 0x187c07644bd8006 0x3b600185d300e6 0x3b42f58bf10ca1) (w 0x195c2e9861f097a 0x18e2076c5b70006 0x35c407684bd8126 0xe62db82330072)) (q (w 0x1ec2076c5810bd5 0x28522bfc0ed0022 0xff465285818cb2 0x17c40bd8799108e) (w 0x17415284a104f6 0x17541b58a9f0582 0x48c129823f0c72 0x3b41a7857f01fa)))))) (q (q (q (q (q (w 0x15143848503003e 0x3b601c80030cae 0x3b6076808d0c71 0xe42ae82950281) (w 0x12644d144a181da 0x263a24cc6890d0e 0x1d4c39a89a7065a 0xbc41c88be88aff)) (q (w 0xdec013837d048e 0xcfc59588410596 0x15fc4c989ab0792 0x211c24c85670aca) (w 0x140c00f86ff157a 0x91e00285450e12 0x26bc165c50d071d 0xcfc58b837d14b2))) (q (q (w 0x264c51289ab0cb2 0x151400f80030dfe 0xb2a1c7c8530fee 0xdf452c89af0c6e) (w 0x269c4c7833f162e 0x1fdc429838f0ea6 0xe3e2a280030dfe 0x7c2bf82471211)) (q (w 0x15144238565157a 0xe4123c7090a06 0x264a1e4c0ed051e 0xf2224cc9090226) (w 0x3b401c801f0a1e 0x143e14a881a8793 0x17c432c8c871429 0x15743da8295044a)))) (q (q (q (w 0x1c24281801f0006 0x3cc60c457f8a8a 0x106413f84f508a6 0x195c2bf861f1c76) (w 0xe407683c9108e 0x128400f89750006 0xf262f28b1e81e7 0x1bfc0f68bf7135e)) (q (w 0xecc11c82ac83db 0x17140f68331049e 0xc32b850f09b2 0x214c3cc80ed0072) (w 0x3cc1c786ff01e6 0x3b6252828f01da 0x29644d782930595 0xc3cc885302f6))) (q (q (w 0x1cd42b240f38a8a 0x3cc55e88471466 0xcfc420837d06f6 0x1c2428186ff0226) (w 0x35cc40840f38a8a 0xdb20f6c003003e 0xff461f83db067a 0x3cc63b80fd108e)) (q (w 0x7c40880050236 0x8e60018c7f004a 0x1abc16081a51a35 0x2ecc327849508a6) (w 0x8e461041a5894a 0x3b400184a50072 0x266401f8d4a8473 0x29644d784790a1a))))) (q (q (q (q (w 0x195c2a287fb160a 0x46c2e9861f004a 0xa4e08181110006 0xe640d282c30fbd) (w 0x2c1434b84ed0dc2 0xdec435871504c2 0x40c149823906fa 0x140c37f80fd0222)) (q (w 0xff461f85450e12 0x30540f68667108e 0x1408d80f318ee 0x31fc012801f1022) (w 0x308432b85d30c3e 0xc25280ed0072 0x18bc12c84aa834b 0xf6c0d2856708b2))) (q (q (w 0x211c1fe8c3f045e 0x195c2a287090a06 0x3cc63b85d30c3e 0xe461080050236) (w 0x31fc012801f1022 0x69600180ed094a 0x266402f81110d09 0x17441bb803f1566)) (q (w 0x9841448c2500a2 0x1d4c3268bb30d5e 0x29644d784790a1a 0x6943fb879910a6) (w 0x129432b85450236 0x308400f8811004a 0x3b42e9861f0072 0x2b1c2c340258006)))) (q (q (q (w 0x195c2a286ff1dda 0x17e42987990006 0x7242f289551e25 0x8bc39a861506c2) (w 0x2af44238ca50aca 0x3514233853900be 0x12341a1897713ae 0x151438485030ea6)) (q (w 0x7c40884a50cae 0x1cc63b81130c3e 0x3b461085d3004a 0xfba012c0390006) (w 0x2ba01cc4931d96 0x96384801f004a 0x7ca02fc5811449 0x8cc2dd40ed873e))) (q (q (w 0x38ec1d584268237 0x69627284e10c3e 0x192442b866513e1 0x28920e4c55d0c52) (w 0x26f20f6c9f10cca 0x1a7424487550b8e 0x195c0f6861f0c56 0x9438481190432)) (q (w 0x26c211cc003003e 0x3cc47c87551616 0x72411c866513d2 0x1514347892d067e) (w 0x1400f81ed0c6a 0x46410c81a50b7e 0x942be86570e12 0x1d4c4f640f38006))))))) (q (q (q (q (q (q (w 0x185408d860e8393 0x157407984fb015e 0x15f40128709003e 0x1d4c119890481e7) (w 0x24b426a8709015e 0x2bc4e38117021a 0x7c0f6855d0bbe 0x195c01287090232)) (q (w 0x46e07985e50006 0x205c1238853135d 0x2bc3a98b0b08c2 0x250211cc01f0e12) (w 0x8e2123c9370cca 0x46c31480af045e 0x15f40d280f30bca 0x326c38481190cae))) (q (q (w 0x7c01281ed0432 0xdfc32740f38006 0x1db40fb411b8e9e 0xfe40d2cb17125a) (w 0x1abc6a287250e9a 0x1d4c0f3811b0d5a 0x26bc42c87fd015e 0x1c2408c86570aba)) (q (w 0x940f682190c3e 0x46e0798003003e 0x38ec13f841d084d 0x7de30f857d0e12) (w 0x195c0fb811b0b7d 0x9410c87090232 0x241208dc003003e 0x137c31486971616)))) (q (q (q (w 0x15842b385db0bbe 0x9841bb87f7108e 0xbd423c84a90ca2 0x151428186ff14b6) (w 0x86430f81190cae 0x275c4f68709015e 0x7c0f68753142e 0x1ff40d241f78006)) (q (w 0xfe42f481f710b2 0x3a543a682bb048e 0x15742de87250b8e 0x46c2f281190cae) (w 0x7c0128709015e 0x19d452d41a58006 0x193c1fc847904c2 0x3514356874f0c9a))) (q (q (w 0x86430f8657034a 0x1d4c08d85e501e6 0x94001801f03da 0x109c02b8e1881e7) (w 0x3cc2df8e3b04fe 0x195c00f857d015e 0x86430f87090232 0x21a2079c0250006)) (q (w 0x46e30f868f04a6 0x31620d2c40f0ebd 0x85c0b141f78576 0x6f42d0885b0bee) (w 0xcfc37c836082c7 0x91e1f483868473 0x26fc4d980f31369 0x1be41e28a608527))))) (q (q (q (q (w 0x19bc236862e8597 0xe4c1c8837a85eb 0x187c3378a9086ff 0xe46054889a871f) (w 0x37921c9c0a703b1 0x15145ac43998bea 0x23e40db85df0462 0x14341788022836f)) (q (w 0x296458b837d0b0a 0x1c1c19f8a3d1472 0x175c13488228047 0xdf452c85850bb6) (w 0x28f451c85650e2a 0x15143cc8797108e 0x44c19f86f70e0e 0x11e45da89e68463))) (q (q (w 0xdf452c826104d2 0x1c1c2a28a3d1472 0x21042e8439f867e 0x211459584490522) (w 0x5ec032839f0fd2 0x27a408982311e26 0x1bdc38385451386 0xdaa032c01f13e2)) (q (w 0x1b9c07d876d1162 0x1d3c3a686450d5e 0x8de07e82368463 0x27c437b81fb036d) (w 0x18ba0dbc171003e 0x2844bd439f9d4e 0xece69a87f08757 0x39ca1f7c4911429)))) (q (q (q (w 0x25ea1fec54514f2 0x1abc58c44199cca 0x109e5e88a14883b 0x11265c887f506ed) (w 0x10641938ba71415 0x12245ca89f08913 0xc344a24427884e 0xc841308ea911ca)) (q (w 0xa6c4e08c5d061e 0x90467883d3053e 0x43457a836d1252 0x1e5c3e5817b01fa) (w 0x28543318e731472 0x26ac0f4834b00e6 0x10644f88071084e 0x282c2a28bef1212))) (q (q (w 0xc362d789ff0b46 0x15147398a471301 0x282c20c8a150643 0x27fc5f789090b46) (w 0xc344f88bd10b5e 0x3662186cb950e22 0x289c07989ff01fa 0x232a20cca0b061a)) (q (w 0x21d46a38a5f04ba 0x25ea213c46913ee 0x134c02f867d02a2 0x99423485ad0c6a) (w 0x289c07989ff1ce2 0xfe43a7405f861a 0x28f4213899314a6 0x5ec71a8d6f0f2e)))))) (q (q (q (q (q (w 0x17c02e84bf009a 0x11a420c8e7104ca 0x27fc2d687030c6a 0x282c1868a2701e6) (w 0x29441bb405f88f2 0x22ac45087fd172e 0x1dbc35187030e16 0x10661868a2704d2)) (q (w 0x1fe43e786bb0eb9 0x1dbc20c86cd06fa 0x19f44bd8a2504d2 0x132c264805d0cae) (w 0x17c2348e7104ca 0x289c07989ff0b5a 0x17e5058703061a 0x94c11f8a9f0549))) (q (q (w 0x1bd412989928833 0xc340798a26884f 0x1c0c13489828913 0xa4459544a18df6) (w 0x21643cf877302f6 0x15140898a2f083e 0x2172254c33f0e0e 0x2aec47244ab88ce)) (q (w 0x135637d8b58897f 0x22a42c286cb0e15 0x39dc4dd44d99472 0xdc6cc44ed92ae) (w 0xb7c276855310ea 0x27fc1fd84690c56 0x124424a8a0b0912 0x11a426640378c3e)))) (q (q (q (w 0x792276c61f07f6 0x187c26684670e42 0x27fc2448a0b0aaa 0x297227ac03709da) (w 0x119c43a81e500aa 0x155427a862f05ea 0x27fc2448a0b0aae 0xdc30f865109da)) (q (w 0x282c54d8bc485eb 0x2a6c54a44f58912 0x6f41328d4c8a1b 0x352c27a88750b42) (w 0x122450580371022 0x99630f8ae313fe 0x26ac380833f0f89 0xe3c130826508ee))) (q (q (w 0x2b8c4ff84891416 0x9964c9861f1022 0x11de244850d1415 0x34440168a9b099d) (w 0x1544e584f519da 0x122423b8a0b071e 0xbd413284ed13fe 0x99601b861f1022)) (q (w 0x123418e84ab03c9 0xbd630f833711ca 0xbde23382f70c55 0x25ec17a85ab1289) (w 0x79217ac38f0096 0x16c11d85230b9a 0x1e7c17a405b8b52 0x16c4848df31156))))) (q (q (q (q (w 0x352c025805105ee 0x282c4a9838f1396 0xdc30f88110912 0x99403989ab0e02) (w 0x11a42d6886e80a3 0x187c01b805113fe 0x1465e78b22806f 0x28b202dc55114e1)) (q (w 0x2ba11dc5b10266 0x2bf44774265861a 0x4cc2fc82650466 0x16c11d81e50b62) (w 0x28ec01688ca80b7 0x152433d41e58266 0x8ee2b185650a8e 0x9960ab85a91c21))) (q (q (w 0x114217ac34b0715 0x282c2fa85a51b96 0xbde02d89ff0912 0x282c17b8d6b144d) (w 0x16e02d89ff0912 0x29a443a80490cfd 0x109c57189fe85ef 0x123c26844778de6)) (q (w 0x101e13f84068957 0x1d5c3a982b912fd 0x28f451c8cc88573 0x11c42bd44ed8e0e) (w 0xae615c898e88e3 0x13f431941e983d2 0x37bc0168ae289eb 0x19ac687450d8dd2)))) (q (q (q (w 0x231c15c89928a1f 0xb0458c8b028ac3 0x16063ac897e8aff 0x2eea2d5c08d1cb9) (w 0x1a0214ac2950b6a 0x16d6315863104aa 0x2004373848b0385 0x1b7c1be41c39796)) (q (w 0x12e603384b88917 0x33da2dec4fb0af5 0x298a2e2c06d0402 0x17d456c45cd89d2) (w 0x264c38f85610ba3 0x26444c785810572 0x19bc6a641e983d2 0x148629089a48573))) (q (q (w 0x329c06f84ff016d 0x1db41ec82fb060e 0x21e445a855a816f 0x136a08ac619022a) (w 0xe0a2b0c5511bbe 0x2e0405cc1ad0172 0x13f40d688788707 0x29542d686191cd2)) (q (w 0x196453d88bc8b03 0x7a419f8113113e 0x2e42db88fd14ee 0x324744899f140e) (w 0x236a05cc58113e6 0xeb41008441066a 0x1d0445e8e5f12de 0x24ec5ea8a010cb2)))))))) (q (q (q (q (q (q (w 0x7a42fe833f0226 0x29dc30a82ed11fa 0x138429c81a71506 0x16044f986f30172) (w 0x3a244cf8a07094a 0xeb44a640b98192 0x29dc537898903d2 0x324744899f1b42)) (q (w 0xeb408b832c834f 0x7a46d08a6f123e 0x37cc455877314ee 0x19940648e89133e) (w 0x1c2427380b913ca 0xcb650387531416 0x27cc2d881ad0229 0x279433281a7065a))) (q (q (w 0x139c3a98a0b0172 0x372a05cca070e12 0x1db40f441158bde 0x3ba46e28660834f) (w 0x7a44c487ae865b 0x8bc0fc83ad07ba 0x2e42148ac911fa 0x2e653780c9133e)) (q (w 0x1c24273855b8ab6 0xf761ee81e889cf 0x17562f785f910f1 0xd54028812705ed) (w 0x14611f8a9f1c4e 0xdac5e783050e9d 0xddc2f2833d07f2 0x22841308b9706fa)))) (q (q (q (w 0x285217bc8ab0ffa 0x19f433889f10896 0x94c37f82f70832 0xbde05086ff0e16) (w 0xab40258d6510e9 0xbdc32b866d0832 0x284129823f153e 0x22cc5538d16847f)) (q (w 0x19f420c42f78eda 0x12dc35c863a86ab 0x296442a882f0f4a 0x1ddc51289ab00ba) (w 0x1b24365842700a2 0x27c423f849f0dfe 0xd560508a1506aa 0x94c11f80511355))) (q (q (w 0x8fe1aa80518142 0xd5611f86710831 0x9ee140827b05ed 0x9845ab847f142a) (w 0x14436686cb06aa 0x9ec1aa44278142 0x49c22b427b8142 0x19f423b85ab0f62)) (q (w 0x9e4028842713e2 0x9ec11f80a10656 0x109c31c89f080a3 0x28402882f70096) (w 0xbda028c27b047e 0x1444d5827704fa 0x146050827b047e 0x2a9c654887b10e9))))) (q (q (q (q (w 0x8fe4d5834b0eda 0x1aa213ccc1b1355 0x18f444686bb090a 0x1e9408482990c7e) (w 0x216442a879f0fa6 0x7ec58f85e50b0a 0x36546e88a35128a 0x1bfc4ef86c90d96)) (q (w 0x242407f827904c2 0x904695892900b6 0x26ac1a580fd06de 0x28d410f8db081ff) (w 0x87e2d681808213 0x15f46e8810902d6 0x1c44f8805d0606 0x1f4c14d806b11ca))) (q (q (w 0xbe407f870b1156 0x98437f82e90506 0x10346088a1504f2 0x904408823f0576) (w 0x26ac1a580fd06de 0x3fe4bd805b1212 0x1e740bf81f90601 0x9ee130829b0fa2)) (q (w 0x31d214cc1271a2d 0x17417c83030212 0x90413d806b11ca 0xd2c141829906de) (w 0x25ec02d89091022 0x2edc10f88748213 0x1c44f881091ba2 0xa641b7824104f6)))) (q (q (q (w 0x8fc13c828301fe 0x16c484897b1022 0x3fe2be89ab0696 0x3fc084c30d144d) (w 0xd2c6ca8cec81ff 0x26ac07f8c751416 0x22a4363870a81ff 0x1c043cb879d147a)) (q (w 0x14fc60e82f2847f 0x27c44728945017e 0x2abc10381fb00ba 0xfe411f817902f6) (w 0xbcc3b68afe817f 0x8fc0bc42798826 0xfe413c894503f6 0x4e4494805b1212))) (q (q (w 0xcc05b427981fa 0x5f4472805d194e 0xf6c1fc823f066e 0x33c40fd8435179e) (w 0xbcc4a2805b1212 0x25ec1b6836f1682 0x3fc13c881101fe 0x1db461540b79022)) (q (w 0x2f2213cc41305e6 0xcdc17688e5046a 0x16c4848279128a 0x4e405f892884f3) (w 0x242411f827901fa 0x9e205fc3f900b6 0xa641d387fb0f3a 0x25ec05b833d017e)))))) (q (q (q (q (q (w 0x2de07f87011022 0xd3c43a84751db9 0x9e66ca80bf8dda 0xdf201bc66f006d) (w 0x28f4453870b0d9a 0x1d1c13dc7cb0f9e 0x2512141c70104d2 0x16645fe42e9841a)) (q (w 0xbde30f82610c9e 0xbdc13dc27b0535 0xdb45e787010d5e 0x27c4038836f0482) (w 0x9ea14dc05b1212 0x81c25f427b8e02 0x16c48482f783f2 0x11e45dc430399e2))) (q (q (w 0x1b2c3cb8a3914b2 0x9841818cf702fa 0x187c14d8a0b04f6 0x27c40388283142a) (w 0x9e443a8553043e 0x2d04380805b1212 0xdb41b78241079a 0x3fc40880b7017e)) (q (w 0xe6205fc29912f6 0x87e2a780bf0b32 0x242402f80371429 0xde07f821f00b6) (w 0x1c438082f719ed 0x285202fc05b1212 0xfc213cc32705d2 0x161413085e50462)))) (q (q (q (w 0x28f451c837d14b2 0x187c13c877b0f2e 0x285402f86cd0d96 0xdc4f88071064e) (w 0x2dc380881112f6 0x242407f821f1416 0xb7405a403780b6 0x15e40ed843b08de)) (q (w 0xd343768373045e 0x33c4494813906da 0x2dc05f800b006e 0x17e2cc8882806f) (w 0x2d61ec83330881 0xb0205bc7250e99 0x1cc0f440bf8742 0x87e1a388ce81ff))) (q (q (w 0x83e07e820f0491 0x8c6505848913fd 0x9e60f38d6d1a89 0x184c30c85ed14f9) (w 0x17fc2e6427b856a 0x4dc09285ea8507 0x288c3a089768533 0x1c7c2e8429b9422)) (q (w 0xbde0508a0705d3 0x1f6c14180d11295 0x9ea181c54f0bea 0x2a3a199c5a1045e) (w 0x158c6a884590dc6 0x1a442a1884d01a6 0x177c00d88570fe2 0x17d419989250e7e))))) (q (w 0xcfc18189fb0226 0x238200dc2f7144a 0x1794181c6170a7e 0x1ebc2ec81f9040e) (w 0x1cfc1e287e9117a 0xd5619f87010216 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(2,1491011),(3,93702598165064096694992915),(4,14905446628856175190060),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,80273342496881),(13,38219666094591349154189372054296764441),(15,16979255381),(17,68623545440669773249277383509623087148),(18,110509039476821),(20,8043573137642443882629),(23,93091567993669817861308421),(24,421967749017621098016838501415330152333316),(26,116561655931021),(27,76170185817991283435602041),(28,76171071257202671574294676),(29,118761551339653),(32,105015642783903),(33,9150346227178059522133),(40,64382421152935905049124951),(45,138550613057660),(47,120410953392288),(49,1004404982089474194),(50,5050815193622252935072953691086873),(57,15503646901),(58,761165517469425716),(59,4442283510989952532075843041722500),(71,9150233644879191466009),(77,386578382959305066761281567924922548912145),(80,2072663),(82,8707822583874506072197),(86,7563885733033251340421),(87,16913465536),(90,7121298995898500776081),(91,14899962046),(92,1139528366421909590),(94,119998505701174801838186500),(95,138001394286764),(99,71939277553794800009076881),(100,16980123831),(101,131401304367238),(104,122060086550729),(105,118211594543305),(106,8486371569251938271392),(113,76473118397796776538341508),(114,109962438058089),(115,15975249690491451768851),(117,136354408792184),(118,67102393602643073474748558),(119,99516339626118),(121,8120885333),(123,1130525566757953671),(124,1139528367697362984),(125,1130530513351966886),(127,15503646772),(130,1116980676571758616),(131,35666780058375667755196436),(132,16912449656),(138,120411020337305),(140,136352864993385),(141,70126220888283630259216516),(148,3837386685926659776550),(150,117111142981785),(159,954848893111279751),(160,954862087519273109),(163,287224154039796752189741015060),(164,127558852468911),(166,7969961813278951940243),(167,1117012568382251128),(168,3837386685926659776553),(169,76472601843936063990956184),(177,1040449724913033375),(180,65289927250954462923260038),(183,309520071806429697715292282900),(192,972894630990749843),(194,69520319028845879225467036),(202,8338811121962176454804),(204,2474681780119004701627357191184404),(206,10404391531424638009371),(208,815247201609703581),(209,67103463518288104782012558),(210,8523265057399155974279),(211,106115557081140),(213,124807321936022),(214,16980336856),(215,292182261315754679271227121690),(216,15973466271),(219,60449501097045837022994457),(220,118761551274131),(221,1126026365042745478),(222,127008291610825),(223,126457259827241),(225,968384433756758185),(228,109959552376904),(229,136353804714104),(232,69823509791011909131190404),(233,56825896815999337094086801),(242,7969952806079227306117),(243,14966947952),(244,1474612),(245,8191327260608581329047),(246,1135017065582633065),(248,67102393472023290916814995),(251,1135012671898640540),(255,26255417329213563824623263045610840084),(258,117112082866329),(262,1040437628942671996),(263,58337423119971938330124309),(264,124257968726189),(267,119860794826885),(268,126457259958377),(270,62569032400989367489888392),(271,262463237633895815541051154436),(272,139102583947348),(274,6896643251101077745887608832917586),(280,138552828133500),(283,10331077493571800137753),(284,11363757332347545362452),(285,6896306499370610955911931900362758),(286,548888),(287,1265578022724419639),(291,869295345343234214),(292,702645112270397461),(296,6198808653876867432469),(306,968384431541919879),(307,3062407236757427003399),(311,292184981804677181808480296967),(312,10846928735012546469897),(313,767611684758568444479169429510),(314,10847144912193109417990),(316,8043753305820552757360),(317,972895730502205552),(321,15436832983),(322,1017926228882399405),(329,1117010369560707136),(330,106115154313373),(332,117108525670534),(333,9150620980840726192181),(339,6641530511650326749316),(343,129660504112334830194294803),(344,8818412966427000774804),(345,12618698950785700126802),(346,118211393167520),(347,869299193835159709),(348,8523368653936024666245),(352,12483674284),(356,36573843357952170841579545),(357,11363757328498918924313),(358,74959046177398833338679416),(359,1035947774888738918),(361,1071983719806976166),(362,68311540801202636820160672),(368,918838238302544004),(369,1135017065381240904),(370,287229897544375163892279705617),(372,16980304065),(373,49187399129987718660791845226631184389),(374,12953575596),(375,108210298305266000844955695),(377,106115691282591),(378,100617462005910),(379,16980123760),(381,12819341489),(382,515045321926098099812703469702),(384,106114617499808),(385,8191327256758209871888),(389,131402243891334),(390,16913473660),(392,279808000370424893023302664236),(393,9150409306713055330424),(395,1540287703248609331),(396,11363757328498919055401),(398,120410953269398),(399,188031454339142),(400,31133049971391630768676889),(401,120411020501188),(403,463918595274367017),(404,277330607695589446404865884176),(406,4464634540023496499241),(407,7121240437007643189388),(409,968384433756545136),(411,1261030437732687889),(412,860288146155643045),(413,127006546518191),(416,13909313462568936325175),(417,14698422455),(420,2150150844642001512495154605703212),(426,294037364408685744243351604325578044579865),(427,100067639189659),(430,1387141674136010772),(434,9298203967023910035589),(435,9150274193224595308596),(436,1261048029516038151),(443,170428463505446),(447,1396180759765016631),(449,9335025396478518042784),(455,127008023060646),(456,61964864567030738534408327),(457,6936754982421794078865),(458,137453853221047),(459,89464680084040121072164881),(460,118761685926023),(461,122060086567113),(462,8560307180827153940614),(463,1044952224692994196),(465,118210990121095),(466,1134999473195196456),(468,1040449724912705683),(469,92367298945064),(471,139103657509038),(472,71939609662750368669941926),(473,1391629878721413128),(475,1022439175701061830),(476,762659318920820336917485920260),(478,972895730905129105),(479,1265576370168545318),(480,108202919607636519910301769),(483,1135026966891560976),(484,100617260728415),(485,981897982156013608),(489,103915996954781),(490,106115691372725),(491,129756533653668),(494,139101174472756),(496,14429986969),(499,10330307299411780313096),(500,106115691372716),(501,31435871731111196889595942),(502,959350843269759088),(503,9298127397583772942438),(505,1135012122142826652),(507,35062058781549237465686036),(509,127007888842916),(510,35062649189963331959029780),(511,136903425572948),(514,59243416400319521383055493),(515,8560329687830308921480),(516,1040435979809554582),(524,1044941228570124454),(525,262470492369558262365773406226),(526,138004750196908),(527,3468379744108645072934),(533,136902620020760),(534,153942432620564),(535,959381083329470617),(536,4665489062412840605506578630721670),(537,1040432131183157383),(540,8191327264453851922564),(547,35667149065317487514935337),(548,279796514062347898620161081369),(549,13909313462568936349751),(550,51509978423467702036720733763787890692),(551,106115691421877),(552,16913006713),(553,109411205955716),(554,116008275722372),(559,10330415388002196004872),(560,106115020169376),(561,1459212463857246212),(565,7969952820925856006277),(568,972894631258914949),(579,468430991934283783),(580,138546787311701),(581,1396180761241378854),(582,1044962122311262409),(585,16913375373),(588,9297969744653746610197),(590,963883583378350214),(592,17614360247766570382570033666983141396),(593,1035945575865442438),(595,824258248282652820),(596,28412966877248819520938009),(597,70125667467950870095790215),(600,13893116079),(602,15089733919008555704326),(604,99135754491495030840303621),(606,905329640121639065),(609,846776245681176689),(614,5111741692610174654446930568216741),(618,27808430166953310292221972),(619,7121294493398921978023),(620,129370300254370638861156439),(621,14698561690),(622,106114684543133),(623,15053020595190753755202),(625,120411020517511),(627,14362288214),(629,2072791),(630,1860034479557951543),(632,119861063303365),(633,3468379739159299039239),(634,1044950026273980580),(635,138548666638360),(641,136347294294101),(645,1117019159479001161),(646,574468561313742256951499489417),(647,99136381680793537099407385),(648,1261043631738003476),(649,129661352860747545828704270),(653,287220225030883001895875715080),(656,126457260597391),(657,1076479072627450006),(658,14647043593583743614985),(659,139104932520117),(664,277330608654923736974124138512),(684,402911604467305548626650698080924291088388),(685,117660697174102),(688,120411020501152),(689,1531274456545656852),(693,106114684543129),(695,8707908162163903733966),(703,1017928976788996268),(704,9335016388728768954454),(705,188022797295686),(708,3468379737510031597576),(710,299617156656046248980019052552),(713,569517707998579924663146971289),(718,810733705035423879),(723,1017930627264356485),(730,74962108715261972272676997),(734,972894631527817364),(735,900819989153259574),(736,1012738319093439253098075930628),(737,1076480171736342663),(738,299617157098853697682359394321),(739,137453853221036),(740,100617461899397),(741,126035018123768025208995866),(742,15436857563),(743,14430150789),(745,126455112474729),(746,122609909465174),(750,9224371949235441213587),(753,139102919524567),(757,9798992004),(761,6715326495144419672197),(765,1540295950055694355),(768,1040432130780553366),(771,7933032301282316247190),(774,4612077878327770497053),(776,732948758678933967724783665156),(782,4464580488031875031093),(784,2393586802816498431026433398054937),(787,1540282755446136851),(788,900805695502098460),(796,905329640121639048),(800,108202919607636518232317959),(801,122060220833990),(803,905324141154082951),(805,999917327528419478),(816,1693419988130258985),(825,136347764326487),(833,309519165997544756919495245870),(834,10330604557878645956628),(837,74961592134362615101194385),(838,7969952812676565639318),(842,262474421489161483201370275844),(845,99136086636478846428848196),(847,117112082899145),(848,138554371571884),(853,62870046294216368882516103),(856,118761685917903),(857,8043730788922128744582),(858,131407076245678),(859,940872213290279999756806357052),(864,99135717629532080812924953),(867,170432154550327),(874,108203399286036679835312166),(902,1139547059529613432),(903,14056914437307206393894),(905,16711876777),(909,684608721716158485),(910,574473699433001609407595872390),(912,1044962122311327951),(913,169876224376840),(917,960734560909759639418044620804),(919,1135034664614461636),(924,1071975473000079558),(926,14027448510),(927,93091900341310668878880793),(929,7674714826158011170952),(931,89464311009554755215458329),(941,756693252379574302),(943,8523251546600273862791),(944,1769950938648330244),(945,1787965337157812228),(946,118761551454356),(947,15237379927543069704211),(948,1823994134176776196),(949,1842008532686258180),(951,4464607518978239553574),(952,3514653),(953,3547445),(954,36574359943347428441432089),(956,70126220951341722898841734),(957,1261024940040331272),(959,106115557081245),(960,3481873),(961,89464680084040120937947153),(962,15384953880132746117139),(963,981903480318476494),(964,71939646596776410226475208),(965,1751958533056086060),(966,16980238529),(967,15238136561972449828934),(968,9150287705672744869909),(969,120410818641989),(970,15237474527328594223145),(974,3514649),(975,3547417),(976,3318043),(977,76170886807767536089759877),(978,3481959),(979,3416349),(980,689132664120836148),(981,3547421),(982,8523395679382683246727),(983,36572219900358496392257556),(985,106115624190109),(987,16711024712),(988,1693419987324559413),(989,1261054627659587589),(991,3350821),(993,3252519),(996,14905446628856040955950),(999,3481897),(1001,3547433),(1002,841892318282227916377462054932),(1003,36574359943365020627443732),(1004,1783483730447679532),(1005,118211594494150),(1006,1819512527466643500),(1008,9150648020036314529956),(1009,16980361373),(1010,16710942744),(1011,963880284776038534),(1013,2531609),(1014,1067465274826399925),(1017,28412966764657727915630612),(1022,3547447),(1023,139101174464665),(1024,968384434092384439),(1025,116011228913830),(1026,999895335282401430),(1027,136352327729239),(1028,3800421132487614677033),(1030,36574286156393677282852919),(1031,34155991655680764046155793),(1033,9150485859658302169097),(1034,287229897618175675176329617428),(1035,810731503327289365),(1036,3285317),(1037,810733705034899477),(1039,14430150857),(1040,16979968157),(1042,421969743245000365807426344479430380036117),(1043,1076486768604668082),(1044,16980590797),(1047,3481929),(1048,108505261742988124907249672),(1050,105015844151461),(1051,106114684649631),(1052,9298203960426504749220),(1053,103366375415977),(1054,139101174472878),(1055,8701445908878597832046020741242900),(1056,6308121575647700722020245089493012),(1057,14899724399),(1059,3416405),(1060,8486502186286321164466),(1062,3514709),(1064,2810153),(1067,4612068869479248314397),(1074,31435023117833409923325960),(1075,12953313437),(1078,1135034664614502596),(1080,120410550632592),(1081,7895918115861831000198),(1085,106115154485383),(1086,981897982155833478),(1087,3383655),(1089,120411020517536),(1092,10330505479787026571289),(1093,139100905971886),(1095,119860794867913),(1096,122610043658400),(1097,886400735498763035595321565225),(1098,3481969),(1099,16711753888),(1100,8560307180278673342613),(1102,92367097438248),(1110,1117012568181407864),(1111,9150409303414520447096),(1114,1139529467276435661),(1115,1017931177758515355),(1116,257517825333530544712203034632),(1117,14966947975),(1118,36574359943351278141587476),(1122,31133049917344037193621529),(1124,16980492503),(1125,116010624778388),(1130,100617260728470),(1135,2072798),(1141,118211795820692),(1143,999917878425141408),(1146,117111478493331),(1147,1265568125979082825),(1153,462804790350056340991316879557594156417028),(1157,9150233644881338966041),(1158,16980304062),(1160,959382182505521285),(1161,1540282755446333513),(1162,851279296895164548),(1163,1540295949854367775),(1164,106114684526745),(1169,26297272838395678129823769),(1177,13872496543860580065321),(1178,11437512807084491972649),(1183,14430150806),(1187,864757655955644480),(1188,75566350228091811432489110),(1189,981902929958609095),(1192,9150566960191495544952),(1193,130857387614409),(1195,117112082866324),(1196,14942245541958624911366),(1197,117111948583065),(1198,14430101705),(1214,139103657713870),(1216,10330559527381406916633),(1218,950370032562618505),(1219,118209782268051),(1221,117111478526099),(1222,869295345074798742),(1227,569519521424225367597751271558),(1250,1130525565214245024),(1253,70126220951332925597876375),(1254,1040450275608510671),(1256,1130525565012910257),(1257,11363757328497979400217),(1258,12101573059248096878609),(1260,122058744250528),(1262,1116972980930379896),(1264,14429986975),(1269,11363757363134139375652),(1275,972894630655205523),(1276,89464975092337560468619289),(1281,120411020517526),(1282,108202919607636518030991401),(1287,299617156656046268773577433113),(1292,262474118076930293647676858374),(1294,1035927981732978822),(1296,99135754491495030840434713),(1300,124830151204916428565831735),(1301,104465887043734),(1302,118761551667348),(1303,1540295950055694421),(1304,16980025503),(1305,11363577188362450542617),(1307,972895731106570438),(1308,3383639),(1310,3383607),(1311,35665599322623819349434388),(1312,35666447904377508301373465),(1313,62870636594538024132509831),(1314,65892360838755939798630540),(1315,2810137),(1316,9224241336047738552464),(1317,292182262238213492791027376145),(1318,188022797295667),(1319,138003206545556),(1321,1396180759832092725),(1322,2072812),(1323,12544308438262644121620),(1324,1540278906820018231),(1325,1540278907021344823),(1329,126458737156302),(1331,1134995625105424414),(1333,927846537203146886),(1334,119305065267224),(1335,2072764),(1337,35062649212482430412857364),(1338,1116981226327506974),(1339,16980123829),(1343,14497095839),(1344,71334962222445873614717096),(1347,15237506058024617959494),(1349,100617260621974),(1350,9224335917139552092294),(1353,7084351452459381030966),(1355,16980123839),(1356,16980476092),(1358,118210990096519),(1360,972894631259349140),(1361,11363739315200122454036),(1362,262470492037476332793191841836),(1363,117110606307475),(1364,309517048717031858147919454238),(1365,106115154288793),(1367,1261048030589820948),(1369,106113543618702),(1370,104465886789779),(1371,139104999612573),(1373,869299193835159697),(1374,3416373),(1377,136901411913752),(1378,41209232234751843596565138390913327124),(1380,963858841211682880),(1383,138554371571901),(1386,126456051982423),(1387,1126021967331434643),(1389,972894631594893460),(1391,127558517137613),(1393,1044959372659728548),(1398,106115489857681),(1400,106115355779217),(1401,11363716799950899028004),(1402,100617461989524),(1403,1139538264241840329),(1406,869299743590973588),(1410,3514711),(1414,5756068766866458976280),(1415,127558517030949),(1417,127549993164837),(1419,1396163717401862197),(1420,16845750444),(1422,3514697),(1423,122058073063596),(1426,15975348768584749072392),(1430,136354877857879),(1436,136902083084312),(1437,1044959372122628260),(1439,103366375415941),(1440,99517749108884),(1442,257515709381291294091886362632),(1443,111229993457179255739383856),(1446,31433842382078812268691464),(1450,2433305),(1451,3210102802481504731174),(1452,35062243352584859074895892),(1453,287229897544375165541547147272),(1457,1396180759362314278),(1458,1044959372659425413),(1460,7674638256168252850185),(1464,118761551200389),(1465,14295908553),(1466,762635447248204008602091298866),(1467,1126024165952250003),(1468,35667591746645609616678932),(1470,124258908332187),(1472,118761014763680),(1473,3800421137435417001991),(1474,99517748904069),(1475,972895731307806868),(1476,113260906135695),(1477,1337586683192967176),(1478,257506036793998641153001553928),(1482,2040009),(1483,1860038328989442086),(1486,102763306875727298473205780),(1487,12544348967910376710169),(1491,2040023),(1493,99136086640974748803276808),(1494,12544348966810663755796),(1496,2040021),(1499,963857191877664901),(1500,8523413684433733386406),(1503,9150490359409638965264),(1504,136902083264576),(1505,120411020517574),(1507,9150553435095270719608),(1509,137453383458999),(1510,900799093062967305),(1512,2040039),(1513,119860794826887),(1514,16980435137),(1515,16778772639),(1516,129757540024389),(1517,74960817064825511073480744),(1519,106114684666013),(1522,74960337616136971368841336),(1527,2039961),(1528,972869339471618183),(1536,1071983720074371111),(1538,972865490711134341),(1541,12751593567),(1544,1040435979809603759),(1546,1044959371854258309),(1548,106115154460838),(1553,138552693170293),(1555,105014636109975),(1556,963880278937100359),(1558,1139516820744831124),(1559,6896633338210592205112012689809490),(1560,1044962122310688903),(1562,36574286079820937403113480),(1563,106115624206489),(1564,9150287690829337960533),(1565,124807187701924),(1566,12101951378660031799304),(1568,124806717800596),(1569,137451705606319),(1570,130306625085600),(1572,118761685827734),(1574,106113610014781),(1577,106115154444448),(1581,136347831435329),(1584,100617462079638),(1585,1134986279256465449),(1588,118761685926038),(1589,963870386419851397),(1591,869295345141809302),(1594,106115154485398),(1596,104465887043719),(1602,106115490046112),(1603,12544348966810663952413),(1604,1135011022027219100),(1609,11438107347660474605618),(1613,109959283810345),(1615,138004548583588),(1620,103366241173637),(1621,3394583752916427022356),(1628,9150454357554480742416),(1630,968380035039117471),(1631,968380035039142047),(1632,299617157098853683939135242248),(1633,106115690315806),(1635,287229897544285106193853259796),(1638,139102650900639),(1640,139103120777415),(1641,972894631594729605),(1643,11437512780695877263367),(1644,62871559003799854209179781),(1645,869298093987979421),(1646,53199119357155448965939336),(1647,539798683504857145659517714572),(1650,9150553421901131186296),(1651,103366375415956),(1659,36574359997418661516353544),(1667,89464348038143194538647559),(1668,124825944802264998271008806),(1671,99135754491495030974652441),(1678,999917878961922198),(1682,118761216024733),(1685,959372835784401053),(1688,1071984270166966470),(1691,31433842382079912250122248),(1694,138000857333908),(1696,869294244891959444),(1697,108202698242201285109932073),(1698,119860593524848),(1699,959376134184804486),(1700,968391031363379333),(1702,8560262142083443769477),(1704,137454390329550),(1706,8191327264457543311495),(1707,118211661054084),(1708,7564011834922329342097),(1709,53198639737299335484866695),(1710,12544348966810663755801),(1711,106115154460822),(1713,1396151622304055327),(1720,7969898762884168753285),(1723,114852565071885135562563644),(1725,980480550969046753614878007362),(1727,108203214796074095909396553),(1728,12544321962256001310740),(1729,972865490711117959),(1732,120410819035284),(1736,122059750908061),(1737,129757943226564),(1738,117110136520837),(1739,1540287703718486101),(1740,14295834772),(1742,1540287703718486089),(1744,16980123805),(1745,465525886210949823445525536671426889138180),(1750,99517748977797),(1751,106115020243117),(1754,122058542817455),(1758,100617462063261),(1762,3088695),(1763,137454457340082),(1764,118761551708293),(1765,122060287778969),(1766,887312492832915590),(1767,1261037034869596185),(1769,13959954591),(1772,972894630990553221),(1776,1540287703248609299),(1778,999917878962176135),(1783,8560239617486827618436),(1786,15973605566),(1787,972894630990479507),(1789,93091568137790504300855325),(1790,8043649714781443809426),(1795,118761685426323),(1801,7969898763983680381063),(1804,106115154362518),(1806,118761685434515),(1808,7933005268139679883414),(1812,1135023667215736916),(1821,127006882062505),(1827,1693419988264484917),(1831,1261037034802487321),(1834,9150292209824074612856),(1835,16040902799),(1837,3468379745758382317621),(1839,36574359997418661516353556),(1841,138003005079700),(1842,2039977),(1844,14497210528),(1848,14698586313),(1849,1540287703248683081),(1858,959372833770864776),(1862,136353804632183),(1863,118211594469526),(1864,14430150852),(1865,13893181600),(1866,16778797215),(1868,999917878961823879),(1869,999917878961578119),(1875,124808865546388),(1877,252559716987521837668862312452),(1878,130857387352233),(1880,28412966877248818111520788),(1883,1022632168554671295363698581542),(1886,999917878961954963),(1889,711654505246302225),(1891,954848886466486293),(1892,118211460210841),(1894,262471399174598936929398964252),(1903,963883583378350217),(1905,972865490711109768),(1907,10330316306611035054088),(1908,1396172513494884393),(1909,1261024939771830280),(1910,1261054628464893960),(1913,959372833770766469),(1914,959377234501771397),(1918,99139185693982980500168729),(1919,118761551274117),(1924,2150190453584401461496005454520324),(1925,89464347903039054343864345),(1949,10920940892388331790341),(1971,118761216024729),(1972,12819292332)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613616 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1864309853903cd 0xd541d0c925045e 0xd5601289fb0b5a 0x281a1d3c3b50471) (w 0xbdc512801b06aa 0x288c4f68a110536 0x13ac503401b8f6e 0x3a641c7429b8142)) (q (w 0x58c2fa85a102d2 0x58e0b883750922 0xc0a17bc22f0c25 0x1e746e781f9040e) (w 0xbdc492873f0fe2 0xf1449243038b5a 0x3f40fc822f0f5e 0x14e4232857b0c32))) (q (q (w 0x27ec2d6830303ce 0x28940b18a0701e6 0x27b43db8a230536 0x944fd401b8036) (w 0x58e2d085ad140e 0x2e0414dc1e71b95 0xc0e48285b70466 0xc0a13ccb8104f1)) (q (w 0x17aa00dc9ed0036 0xc0e6b8814d04ca 0x1ea40c08d830bd5 0xc0c503802513f6) (w 0x7a411985b71ae2 0x2d642a183988607 0x7ec37882490bbe 0x9e21aac905124a)))) (q (q (q (w 0x3cc4fd82798ac2 0x288c4f6827b140e 0x3f4083427b8f6e 0x1194068857b0bca) (w 0x79c1cd8d44820f 0x153c2a88a07020e 0x2dcc0fc87010a86 0x1062083c303120a)) (q (w 0x12441be85d304c2 0xd545d681690dbe 0x2504492870106ea 0x195c0128a070492) (w 0xd541748a2486ab 0x1e643cb8847147a 0x92450387d702f2 0x88c08389fb004a))) (q (q (w 0x1c0413d81f9045e 0x6c181890503d2 0x58c3db8a2313da 0x6e4f687b71446) (w 0x1f5a012cdcd170d 0x35245c289fb01fa 0x28ac0b3815f0bd6 0x284437e83d50696)) (q (w 0x135c20c407380e6 0xea42ab8592820f 0x388460285eb06a6 0x58e0ac85a904ca) (w 0x16cc70983ed0315 0x16b411a827884cb 0x9ee51180f313f6 0xfea181c20702f9))))) (q (q (q (q (w 0x1bc43308a110076 0xc0a1aac5ad144a 0x1ac1aa88ab0f3e 0x3764492827b11c2) (w 0x3cc4fd85ad0192 0x88c13c427b9446 0x27ec2d68e4f1282 0x7a4455879f01e6)) (q (w 0x3cc4fd85ad0742 0x16402584ca8607 0xd5602b84ca80b3 0x2f4c02c838d0092) (w 0x17ac1ea8e7108d2 0x3cc4fd85ad0302 0x35146f7869e8303 0xd0c30f848d08d2))) (q (q (w 0x19843858a110cae 0x27ec13d81810606 0x289437886ff01e6 0xa3c51189a70192) (w 0x39c434f8d448303 0x2492069c54f01a6 0x1cc6d6894103f6 0xb2a039c34b197e)) (q (w 0xccc49282250dbe 0x1dcc423807303d2 0x174c33088ab1146 0x32451286f11422) (w 0xae2112c28f02e2 0x168429c82250922 0x9ee4a58800844b 0x238429f80a305f9)))) (q (q (q (w 0xcdc0fc805d124a 0x1e7c3eb8eed1c9e 0x250445581e9102e 0x59437e866100e6) (w 0x6f45018a110ba6 0x1bc4112827b09d2 0xa3c0b880c9144a 0x34c00589fb0b42)) (q (w 0x57c2f540739446 0x168470e40a382ce 0x34c54e85ea81a7 0x60450380730146) (w 0x2ad42f54073934e 0x10441c6827d01a7 0x3d40748ada82bf 0x281c07989fb0b5a))) (q (q (w 0x3d64bb815f0386 0x200c0798b7313f5 0x70c503841104fa 0x3d64bb80f50bd6) (w 0x3cc4fd85ad04f1 0x57e1118165140e 0x6ac07985a713f5 0x32f20c0c15f081e)) (q (w 0x281c2d085f71a3a 0xd920afc15f0302 0x60606485a10cfa 0x10444fd81ab0b4d) (w 0x6045038bb701e6 0x1cc4bb80f502be 0x1ce4d38a2302e2 0x99477a814b0bd5)))))) (q (q (q (q (q (w 0x58c50380f313f6 0x241207ac2330c8e 0x6c4d380f500e6 0x6e3db8a2313da) (w 0x1ce37f86fd1401 0x3d648f80f31239 0x57e02580490719 0x7a20c0c5ad1541)) (q (w 0x41c41d41ab9a56 0x8c40288036820f 0x28405c40379416 0x2e65f788fa80a3) (w 0x2da007c473001d 0x6e400b41c38bde 0x125c39c41b99bb2 0x14f430c42258d5a))) (q (q (w 0x9e6117829484cb 0x76a13dc40d1821 0x175c01142b987a6 0x20543cb82430bb6) (w 0xdd40028981028e 0x7c24486f70a8a 0x14bc36240238226 0xd3c09383708607)) (q (w 0x7a409c8d408667 0xe6e4898da286cb 0x2c5c1be8aa906c1 0xcfc38387fb0fe2) (w 0x12042c143a18df2 0x194c2e184d0879b 0x87c1bb43ed899e 0xfc61ba800506f6)))) (q (q (q (w 0xc321fdc6ad1be9 0x1454169440d8eae 0x940f442d38d5a 0x2bb42278aba804b) (w 0x31421281f2881f 0x6841e981d2818b 0x316091819f018a 0xfc20cfc2171a99)) (q (w 0x2f4c35941d38f76 0x133a10bc5390a66 0xfb21e9c4951862 0x232a02ac04900aa) (w 0xee669813b0076 0x5600a801310f9 0x1652132c22d04c9 0x20521dbc3b71396))) (q (q (w 0x25da1f6c10d0bbe 0x1aca1f8c9650eae 0x1a642ea44138026 0x5ea20cca5511be) (w 0x25ba212c7fb0f3a 0x8e2213c96d1246 0x672227c1790fd6 0x2f42a6876703c6)) (q (w 0x1e840a382450062 0x143ec87dd104a 0x98c58b8a3906ea 0xcfc3838a3d06fa) (w 0x42c39182ca828f 0x78e2f78014833b 0x115e13286131cd2 0x51a23ac1fb089d))))) (q (q (q (q (w 0xcfc16586f90632 0xc644128238828f 0x11de19f8375000a 0x148a240c3f907ed) (w 0x25f446486b103d6 0x146430741eb8bea 0x85a24bcd510e92 0x39c45b984d30aa6)) (q (w 0x2f4c255449f88d2 0x2e7424444ab802a 0x17b41e544bf803e 0x168430c86130a72) (w 0xf6c0f443cb856a 0x1fc43c5872a87b7 0xff441f826d08ba 0x44c1da83c316ae))) (q (q (w 0x109c2a284890dee 0x25cc4b3896d01f2 0x25bc23f833f0e0a 0x151408682e487fb) (w 0x109e0dd846a85cb 0xadc207823715f9 0xa544b183fd03d2 0x211c5cf890f045e)) (q (w 0x161c42c88530f3e 0x25bc381847f0a8a 0x1c442dc85a311da 0x25b45e8897112d6) (w 0x3e211bcb951762 0x2ec411b897b174e 0x8de050896e81f3 0xa563b487bd0771)))) (q (q (q (w 0xee636d8d7f0475 0xff63018cd1146d 0x237c2b985ff09e1 0x2844b7854f07fa) (w 0x18140ae81f087fb 0x8da0f8c215082e 0x32a40f44237999a 0x19c087817a88d7)) (q (w 0x133e06483a480cf 0x3e44bc8da10749 0x24ac11b83a489a3 0x25bc3a983aa846f) (w 0x13a63808e5e89af 0x7ec27484cf12c5 0x134448780f912f2 0x23b41288237099f))) (q (q (w 0x184c1e585a501ca 0x3cc379896f0bea 0x8de26880f912f2 0x3e44bc859909ad) (w 0xe921e5c23712da 0x25b41e583a587fa 0x8de07c8979046e 0x16842488801076d)) (q (w 0x133c32b81190ba6 0x1bcc128896f0bea 0x134407c897901e6 0x8cc47684290eb6) (w 0xe944bc4251846e 0xe96128896d01f2 0x1bfc1d586f10b89 0x16b44b7896b01ca))))))) (q (q (q (q (q (q (w 0x9444b683a50b32 0x1d6c11a88ed119a 0x25e421482370466 0x1c042e240e581f2) (w 0x3960728976846f 0x331a128c13903d1 0xfc44bd43a58bbe 0x2e9c07c896f0142)) (q (w 0x3e444e897881f3 0x3e4072896481f3 0x3e609581e881cb 0x7a2095ca2b03d1) (w 0x2cfc0f4434f869e 0x4e609c82b88757 0xae62d8813108e1 0x7a21dbc6b11d91))) (q (q (w 0x95c0f443cb87ca 0x92e12581e884af 0x7a21b5c36b03d1 0xdb40f4436f86de) (w 0xf661ec81e886db 0x7a2099c13303d1 0xdcc0f4437186e2 0x4f61ac813c86e7)) (q (w 0x7a20a1c3590285 0xd640a24135826a 0x48e09181e8828b 0x7a208fc11f03d1) (w 0x4bc0f44127824e 0x4ee09d81e8825f 0xfd21a5c34b03d1 0xd340f443e586b2)))) (q (q (q (w 0x94e12981e8869b 0x7a212cc25903d1 0xd6412f425d84ba 0xfc625381e884bf) (w 0xd5a1facaf503d1 0x31d40f4435786b2 0x11c65a081e887fb 0x7a2253c88b03d1)) (q (w 0x2f940f444cf985e 0x135e63081e889a3 0x7a228acabb03d1 0x31040f445239876) (w 0x15861ac8c888a9b 0x7a22c9cc2d03d1 0x29dc0f445a799ce 0x170e57e81e88b57))) (q (q (w 0x7a22e2cab703d1 0x36f40f445d198f2 0x17666fe81e88ba7 0x7a22f6cdad03d1) (w 0x351c0f4414d829a 0x5061ac81408be3 0x7a22e4c5c903d1 0x3540f442b18562)) (q (w 0x17de31c81e881ab 0x7a231bc3591035 0x6840f4420d841a 0x18e641d81e88343) (w 0x7a2230c46103d1 0xd64071463f9462 0x191660a81e881c7 0x54a0c2c3590309))))) (q (q (q (q (w 0x149c0f4415386b2 0xa9e1ac82a68a4f 0x7a2266c3590999 0xd6448a46498fda) (w 0x194e4fb81e88c9b 0x7a2336caa703d1 0xf540f4467590f6 0x12661ac849887ab)) (q (w 0x7a21cec39d03d1 0x46c0f44285850a 0x19ee1ac8a808237 0x1672077c0ef03d1) (w 0x130c0f4459d86b2 0x19fe6ca81e88987 0x7a201cc3590071 0xbd40f442b7856e))) (q (q (w 0x16e02d81e885eb 0x1432343cd3d03d1 0x232c0f4435986b2 0x7960f281e88a1b) (w 0x7a2083c10703d1 0x83c0f44037806e 0x2d605a81e8841f 0x7a2199c33303d1)) (q (w 0x103c0f444bd897a 0x31606281e8881f 0x7a201dc03b03d1 0x4e40f446899b5e) (w 0x7a62738a088273 0x29aa1ffc3ff13f9 0xcfc6fd41ef83de 0xa7460084b68d1f)))) (q (q (q (w 0x1aa6121835c8d2f 0x76a036c06d08bd 0x10941be445f8ae2 0xbe087802e884b) (w 0x15c62fc841111dd 0x129a358cb95120d 0x188c3c68a99030a 0x5a474d84ab0996)) (q (w 0x13840f585e30bea 0x20844be851f0a66 0x243446483090b42 0x1c9c1a686ee830b) (w 0xc26299888e83d7 0x177c309822f124d 0x186427f80ea8957 0x6f42e645338c26))) (q (q (w 0x17362fa86170612 0x168444189510c31 0x12541ce42b5856a 0x194c30f866f0992) (w 0xe743748ada8c47 0x1324269804d0be2 0x124c1eb46b38ca6 0x97409d803d0aee)) (q (w 0x1b5201ec65313ba 0x379421c43d78d9e 0x153c2e7857501d2 0x3a62cc893f0bea) (w 0x19dc1d88c270ea1 0x1b942ca848d0d5a 0xec6248858f0dd2 0x272a21cc0fd02f5)))))) (q (q (q (q (q (w 0x4c45b8448d8c3e 0x167401584528aef 0x36642a982170992 0x39c45b98469093e) (w 0x6e00d89bc88a7 0xde424fc6dd1a85 0x22ac45087fd10fe 0x1c942ff874886f3)) (q (w 0x122600f84888993 0x163e5e88947137d 0xde6134870506f1 0x21fc1fc88431409) (w 0x249a1bcc8a106f2 0x293442b40f581ea 0x151464388451472 0x173e2448aab124e))) (q (q (w 0x179420889c50729 0x357a2e7c2330b9e 0x173c1a585c9115e 0xeb40c981d88b93) (w 0x106c1b085330f0a 0x2af450d8583149a 0x15142b387971472 0x8bc2448a570bae)) (q (w 0x1e6442384bf124e 0x140c08989791302 0x106c2f284aa8837 0x26043cc884714ae) (w 0x44c281848912f2 0x101c3568ede8837 0x196c5098ead1c76 0x288c20d80430cae)))) (q (q (q (w 0x17242dd89071436 0x101e252855d0afa 0x286c0218657020d 0x1e441ed85a68087) (w 0x21643cf817b01fa 0x1c407f8a131ce6 0x241c203804312f2 0x151407989a90b92)) (q (w 0x41e72a81888087 0x33720c4c3531abd 0xaf615e88e31972 0x314a203cc6f1319) (w 0x5642038c8505ae 0x211c3ea44078466 0x282220dc6fb157a 0x10e02189a9080e))) (q (q (w 0xb4401081970899 0x1dc408b81c70382 0x1b4437d868f0fe2 0x65e0ef837a8043) (w 0xb4404f87630ef9 0x7f40cb81c519ae 0x158c010845d08b6 0x1b4436b85490e6e)) (q (w 0x45c20d87f710ae 0x21343b8833f0bbe 0x1a3c3b988bf0fe2 0x35dc2b240218df6) (w 0x1fc43b9884d117e 0xb04621843c813f 0x2fbc504419785da 0x7166358c048383))))) (q (q (q (q (w 0x702168c6871491 0x123c0dd440789ce 0x11a426584d30cde 0x1b942a788f5130a) (w 0x4cc0c641bb8b66 0x153c0dd84a300ae 0x11a426584d30cde 0x113647a89850b66)) (q (w 0x2ba22dc429015d 0x19ec34c85b31ece 0x19e40dd8413089a 0x16cc234842f09a6) (w 0x23d44c285510dd2 0x10be27e86a08377 0x23d42a882170375 0xbb43a741bb840a))) (q (q (w 0x154c2a88412840b 0x104e176874a842f 0xc242d681f90c31 0x4946fb444d9ce2) (w 0x14ce2d68e688957 0x76c040864d07b5 0x18ac016850513ba 0x3a9c263821715c6)) (q (w 0x262c234857b12ae 0x133457145678a66 0x1862266c46915ee 0x13426684c5098e) (w 0x262c09b89dd0102 0x1cba262c56704a2 0x5419184c701c6 0x2041288469098a)))) (q (q (q (w 0x262c2b3813713ba 0x1ba45b940e38a66 0x166c0e540e381c6 0xc8e23486e90ae6) (w 0xcfc13483bf02e9 0x19bc74689a91426 0x12c5ed83590716 0x1bb407e80490102)) (q (w 0x15cc2bd81b91dfe 0x288c23484ab103e 0x6ec483805d089a 0xa3c4c58bda82eb) (w 0x18ac01682df04be 0xc8c0ba84c715c6 0x23ac0e5417588d2 0x38a0bac17504a2))) (q (q (w 0x2e32071c175045e 0xf541c6417584d2 0x5d44d488070373 0x284c32b88e3064a) (w 0x1acc03d80490096 0x4f45ed85eb0c46 0x288c23480fd0056 0x17422681bb120e)) (q (w 0x39c418485ad01c6 0x1266cc881f1412 0x11a402485530ae5 0x32401e40498b5a) (w 0x16b4738830900b2 0x12e02484690372 0xc2406483550079 0x12423485ad1ce2)))))))) (q (q (q (q (q (q (q (w 0x19bc246403d8096 0x16609385ea8097 0x1ff43d2849f06f9 0x17942c5885910aa) (w 0x1154247801301a2 0x9a45b9803b0a86 0x188c32b84791426 0x282474686b30996)) (q (w 0x39c440f83090ca6 0x25e401e89a90b5a 0x4e02484690bee 0x4e009881f0395) (w 0x167422d8d25137d 0x138433d86990946 0x85c28e860e8077 0x2dcc6cc86e90076))) (q (q (w 0x132c40f80130376 0x16b4269867d0cde 0x11a40248e710612 0xf2c12b83708077) (w 0x12612c8370807b 0x6b4071c3090c1d 0x13a209ec5a10bea 0x11520bac6f30cb2)) (q (w 0x1a7c2ce8553084e 0x12c445688b50302 0x16ac5ea883d035a 0x1c3453785ad1b42) (w 0x6060b88b950e3e 0x6020d6c01f0ab5 0xe0a0c0c13d00a2 0x6e647d85b70466)))) (q (q (q (w 0x28447e8ac90b01 0x6e621481ad0372 0x2e5408241bb8d62 0x4f40dc81bb0466) (w 0x702082c181094a 0x17ca09ec01f035a 0x28420c4181801a 0x27bc6ce8a08835b)) (q (w 0x16642f181528373 0x22b45e882ce82a7 0x3b1c31b88fa8377 0x1443c6815284af) (w 0x2845d88a0880a3 0x1463c6815300a2 0x884174801f0831 0x1ffc028c05105d2))) (q (q (w 0xf8409e822082a7 0x48403b42cf80a2 0x5410b8af10aea 0x15dc45a854105c2) (w 0x20f416785b10c32 0x8cc0a983d107c6 0x146082878d00a2 0x4f42c981330441)) (q (w 0x1de02883e10466 0x224a028c0510b55 0x100458b410588fe 0x21403c89dc827b) (w 0x18e4072415381ca 0x2674079899e859f 0xba624887da85c3 0xc8e0388b8b0e8d))))) (q (q (q (q (w 0x392129c25301c9 0x170c3a642ad855a 0x64401686870bea 0x101c09782330b4a) (w 0x8cc0a685ea86ab 0x53620383550b4a 0x16940c785f51d35 0x101c0a681570466)) (q (w 0x47c1a7836e829b 0xd56373836c82af 0xdb41a68259032d 0x3920cbc37306aa) (w 0x364c50943598e26 0xa5c14f82690cae 0xac4448874e852f 0x69c1ee83db07e6))) (q (q (w 0xdb62db8233032e 0x27ea1c1c233081d 0x16c4fe83bf8ea6 0xf2e5f7819707ba) (w 0x16c40f28d83012d 0x28ba0f2c2331d0a 0xc3c2f2829f10a2 0x110c3a781190482)) (q (w 0xfcc15882d100de 0x3cc4f788e3034e 0x65c1ed83dd0796 0x2fbc74680e50466) (w 0xe0c0f2814d0afa 0x796119846106da 0x352158c2690edd 0x69c13d80d588c2)))) (q (q (q (w 0x65c0f282330696 0x1dc1df805a832f 0x5340cb813301e6 0x7965f7836680ef) (w 0x1a941bb8c4d0135 0x1c3c3fe87ab0d4e 0x264188409b917e 0x71c2b483d709f2)) (q (w 0x1fe43d388470f4a 0x1c64396837d0fee 0x177c37b86d90e2e 0xc2445d8a628133) (w 0x15a422c84cb0a72 0x22120e3c7f7108e 0x179405d84850a26 0x1d3c35f86830c7a))) (q (q (w 0xbfc0cc87370d6e 0x10fc22183ad034e 0xfe420184010dba 0x2640e3837706fa) (w 0x1fc0c780570136 0x250c0fe8a7313de 0x238c53f82690bbe 0x2fbc4d480f51436)) (q (w 0x18d407e857d047a 0x1bdc2a280770e06 0x47c00b86750912 0x39432e840f025e) (w 0x8cc734817108c2 0x5340cb813301f2 0x9a41928b248133 0x26a4471806f109e)))))) (q (q (q (q (q (w 0x2642dc8a6d099e 0x118420780e50cba 0x1dc11981710cea 0x5c0a685450912) (w 0x7940cb812f023e 0x288a00bc19700ee 0x5e03b801717de 0x39203bc0f30299)) (q (w 0x12c0c7407d80fa 0x29b411986470097 0x129403f8495097a 0x47c09789dd02e2) (w 0x5c03b8a13032e 0x195c08d81188133 0x4bc03b8a130132 0x1de00b81970266))) (q (q (w 0x2d1a04cc34b0865 0x187c3f086970d22 0x1bc22c829f0482 0x238c192852f13aa) (w 0x2254119840f1446 0x213c42587d3105e 0x1bdc07e89ef097e 0x249c03a80e50912)) (q (w 0xc509819701f2 0x26e00b814d00ee 0x1d411985b70095 0x26c24a807f0132) (w 0x65c08f812f13ba 0x53403b80031426 0x1d4c02d4003802e 0x5c0a683ff0142)))) (q (q (q (w 0x1ea40cb81330006 0xe5f781970006 0x8200bce6501c9 0xaa40724021878a) (w 0x16e2d283b68097 0x3a3403acbd11401 0x284a03bc3750e0a 0x236204cc65b0cca)) (q (w 0x26e46d88e301e6 0x2ee4a18203120d 0x3e64938209120d 0x4665298dc51c8d) (w 0x1da08dc2231ba5 0x13c0f740778e0e 0x47e2fa85d4809f 0x294a097cb9f0911))) (q (q (w 0x8bc15b414d8e02 0x6661098390832f 0x2e020e3c6f913d5 0x180c1d841e58b5a) (w 0x80e2d085cc83df 0x91a104c70116c5 0x1bec347423d8696 0xaa628b82d284f7)) (q (w 0x115a107c71b041d 0x1c14137422d845a 0xade08984d484df 0xc2168c3ed0911) (w 0x16b42294031848a 0x7fe37a81fe848b 0xd52169c6d10915 0x2fe3738471017e))))) (q (q (q (q (w 0x151424486f70ac9 0xcc619880e48623 0x392126c24d01c9 0xcac072424b8496) (w 0xcd619a80e48657 0x3921aac67101c9 0x19dc07243678cfa 0xa8615080e486db)) (q (w 0x392048c09101c9 0x22407240938126 0x21604280e48113 0x39203cc07901c9) (w 0x9dc07240818102 0xa0614080e484ef 0x39213fc27f01c9 0x954072424f849e))) (q (q (w 0x23604680e484ab 0x39213ec27d01c9 0xa8c07242a5854a 0x39615580e48547) (w 0xa2a144c28f0511 0xa3c12f428b851e 0xaae147868084bf 0xca204bc28f012d)) (q (w 0x8dc6b1837d068a 0xa3e38588ab0ffa 0x97a1c1c2530c5d 0xe46317862b05be) (w 0xab21d8c27f0ca1 0x10c43214187830e 0x166440f854f0bea 0xf2e0fd87f2876f)))) (q (q (q (w 0x179414280fb0e99 0x13c400a826108f2 0x70c1be8a590b0a 0x1b34365861f07f6) (w 0x28e445483f90e16 0x1e5c3ce823f147a 0x285437f8a250cce 0x356449440fb864e)) (q (w 0xcdc3bd81a711ca 0x2f5c3a589450d5e 0x70c27880151cc6 0x1c2c36383f907f6) (w 0x289433387fb1152 0x3f41938a150dfe 0x3ec0be81f902f6 0x17942e3423f80e2))) (q (q (w 0x15e473185430b0a 0x5ec07e86ff050a 0x8fc582807101f6 0x8fe1938a150c3e) (w 0x1d2417686e70091 0x1ab42fc83fb034e 0x285411f80150962 0x5ec07e8d89064e)) (q (w 0x398a024c07101f6 0x8fe07e8173187a 0x1bfc3cb879d09b1 0x11fc0338eaa87a3) (w 0x741b14045808a 0x251200ec10f02f6 0x1f7420083d790ce 0x1bd400e8769143e))))))) (q (q (q (q (q (q (w 0x1bfc72388ab0ee6 0x20e21eec9df1416 0x27c4277846906ce 0x90c75580450d2a) (w 0x282c50f89df0586 0x2702121c2410462 0x287c406800907ba 0x7412189df0ed2)) (q (w 0x22ac3b986f5149a 0x160c2fd85850a96 0x1bfc72388a11472 0x27c2004ca0b07a2) (w 0x9d41eec47f12ae 0x150c2c182310012 0x277c3b087c10b0a 0x28e4526801d0bf6))) (q (q (w 0x22ac3b986f51142 0x282c1e886ff1c8e 0x26085892901fa 0xf7611883dd1415) (w 0x11a41158d590e5d 0x1ac4f888e50cde 0xb1c14f8f0b0c3e 0x3aac13a837f0fb2)) (q (w 0x24a44e083dd142a 0x3f408583ad0f92 0x8c450f836306be 0x150c2c187d30ffa) (w 0x1f043b487630b0a 0x742fd89df0ec2 0x1bd44508a39149a 0x1bfc72388ab0ee6)))) (q (q (q (w 0x9c213aca0b07a2 0x5ec45e837f0522 0x9d412180090fba 0x152c2c187fd143e) (w 0x1d843e087690b0a 0x293400e85fb13be 0x1dcc37a88a11472 0xf4437f8e471156)) (q (w 0x93c15140099416 0x434103858c8487 0x9d613e85ea84e3 0xf637381350079) (w 0x4d62cb84bb0b21 0xa4612a846d0f45 0xdea163c27f1831 0x16fa1afc6c71b02))) (q (q (w 0x160c51484790762 0x326c32b8d910bca 0x27c21bfca390432 0x3a444f280a10392) (w 0x18a20e4c5ad08de 0x46c1bf89411c9e 0xdfe3f487f10f3a 0x16fc19e827f048d)) (q (w 0x16fa123caa306c6 0x2bcc0da8455034a 0xeb41e786ed0aa6 0x3f40ea81db0af2) (w 0x274c492822f048e 0x9543aa858f06fe 0x1bc4249869d0482 0x18ac3178adf0706))))) (q (q (q (q (w 0x2414050861f144a 0x19943358a071422 0x3a4427281c90cbe 0x195c2d685b108de) (w 0x6d6357877e834b 0x249c11781db0f12 0x3a4427080fd0216 0x1a6424985b1120e)) (q (w 0x187c31782530c56 0x288c334865708de 0x16bc2d681a513de 0x75619a80e08393) (w 0x5ec0fc805d1026 0xd8c3f8879d02f2 0x15c2044179867e 0xd8e1d883e9093a))) (q (q (w 0xd8c4d481c902f1 0x16c44838e9109c2 0x90434e849315be 0x19a431782530df2) (w 0x289c2d689ef1446 0x195c30f862b0d32 0x2bc0d285af08de 0x195c30f862b0d32)) (q (w 0x27bc28585af08de 0x6962d785ad034a 0x7261e086a30825 0x249c1d681cf0889) (w 0x1dcc07e89d306ba 0x1cec51381c9110e 0x186c37189071412 0x238c4098baa839f)))) (q (q (q (w 0x221419a8b1d06bb 0x3a9c12781c9039e 0x15bc31986e30c36 0x241c0d284e509c2) (w 0x2824509847f0b62 0x16b44f7846f1d22 0xf062d785051446 0x72447188131061)) (q (w 0x27bc23f8331066a 0x2d121e8c61b0dc6 0x238c40982070a5e 0x2c605880ab124e) (w 0x3a9c07e83d1039e 0x11fc2d88907034a 0x27bc2378e911412 0x16bc2828a230b5a))) (q (q (w 0x14bc1008864839f 0x250c4f788e31026 0xbb422143d1906e 0xa8412783d1046a) (w 0x241c0d281cf0c62 0x2824509847f0b62 0x16b44f7846f1d22 0xf042d785051446)) (q (w 0x27bc0588906839f 0xd744f740b181fa 0xf0608d894286bb 0x8d430a85e50371) (w 0x221458e8b0506ba 0x186c75380b10392 0x73c1208631193e 0x69428284ff1446)))))) (q (q (q (q (q (w 0x284c23f85b1120e 0x27bc2378e911412 0x10ea058c5af0b5a 0x46c0668561060e) (w 0x17ac2a98579024a 0x141c04280790d32 0xcd429e80e101ba 0x72623784e1046a)) (q (w 0x2a1c2f286a30409 0x73e51c847f0b06 0x18246a842059426 0x1a741278507193e) (w 0x13841ae882b040a 0x8164f78a1308fe 0x17ac06080790e85 0xf6c093832b0166))) (q (q (w 0x1534344867f034e 0x94c31886eb0a46 0x2c623785070162 0x2c40a784ff0409) (w 0x16c448381a509ca 0x16b42378e911412 0x20aa058c5af1446 0x11fc059c35d039e)) (q (w 0x15e2060c9ef1426 0x1e42f58553024e 0xcd40e480e1010a 0x124c34e80c1046a) (w 0x288c05884fd0d32 0x3a4450481a50b5a 0x16bc2d8890708de 0x30611a85148163)))) (q (q (q (w 0x290a0e4c11b05f9 0x1e5c0bd4205865e 0xe4475380fd039e 0x27bc0388e911412) (w 0xac1cf42fd920e 0xbf400581c9005a 0x26a41f482350182 0x16b44f785b1064e)) (q (w 0x16bc7488a091426 0x1a7451182ab0166 0x69427084fd0926 0xc9c4d480c908fe) (w 0x27bc2d889070162 0x3a445048a130b5a 0x1e0a016c5af08de 0x20cc31987d30482))) (q (q (w 0x288c471835d0556 0x241c058847f034a 0x284c2d689ef0b62 0x16bc2378e911412) (w 0xaac31940b3805a 0x3020e4c5af0b5a 0x2ac1f481c904be 0x2cc29e80a50a0e)) (q (w 0x2c419389a9005a 0x27bc2378e911412 0xb62d78a130b5a 0x76a052c5e50b11) (w 0xb40e540ab84a2 0xb62d7846f1d22 0x3a44058c4290395 0x372059c5af08de))))) (q (q (q (q (w 0x2ee2023c0e1008e 0x11e4130854303d6 0x17940528b970b0a 0x3060be87971472) (w 0x3763a7841d0e99 0x26a474682ed0182 0x3a4450480ff050a 0x26fc016861f08de)) (q (w 0x16b44f780710166 0x3062d785b1120e 0x51c09e88671285 0x1e643cb8abd147a) (w 0xcfc0ce817d124e 0x241c0388a091436 0xe5420e874e8393 0x1fcc31885e50d3a))) (q (q (w 0x274c08583c50482 0x7ae208861f08de 0x1abc3bf82d50581 0x187c1ca874f0e4e) (w 0xbc6d142d58822 0x1614526847b0a96 0x8bc16a85e5014a 0x2af451c81eb124e)) (q (w 0x13bc0be87990f2e 0x1be403889db1436 0x28451381c91352 0x3040168a09120e) (w 0x3a442d885ad13de 0x16bc05989bf08de 0x84417f857e805f 0xeb414384410caa)))) (q (q (q (w 0x4dc09287f30bd6 0x104430f80fd0ada 0x18c20f5c2d50bca 0x2ddc12f8a450a0a) (w 0x7ac73180ad032a 0xb542fe80a508f2 0x13940ce8927045e 0x7244d480710c3e)) (q (w 0x30448380a1144e 0xb42d885ad13de 0x3a44504802f0da6 0x16bc05989bf08de) (w 0xeb4409851a805f 0x8bc52281db040a 0x15e4493855308aa 0x26a40bc80fd0216))) (q (q (w 0x95451383630df2 0x1a64249869d0482 0x15bc56f83830c5e 0x2cc4df802f06aa) (w 0x11bc74885ad09c2 0x13942d785b1120e 0x22e2017c02d0c3e 0x194440e847908c6)) (q (w 0x115401f82810ed6 0x4042bc85430aa6 0x157407e8173021e 0xfc0bc81ca807f) (w 0x1be44f789db1412 0x26fc06d890a807f 0xd8c24e804d00a6 0x289c01f89a90762))))))))) (q (q (q (q (q (q (q (q (w 0x124c34e824104aa 0x2b7c1c1862f0d32 0x13bc27083550ade 0x7e430f84e508de) (w 0x180409b8312807f 0x2a4283869d0072 0x2ec10588e30a7a 0xbc0fc89bf01f2)) (q (w 0x28242d889070142 0xb42d7846f1d22 0x2df41e781d8809b 0x4942f580471972) (w 0x46c4a181fb124e 0x16bc2d889070ada 0x249a029c0cf03f2 0x1d7c4a18a4503f6))) (q (q (w 0x15e45bb86ed08aa 0xf02059c1f91cc6 0x2cc02988e30402 0x187c283869d07d2) (w 0x16c4483802f09ca 0x13401685af08de 0x18c416e825e80a7 0xfc30f80530a0a)) (q (w 0x16c4483802d005e 0x3a442d685af034a 0x46c056405388de 0x7ec1e040ad826e) (w 0x2cc05689268167 0x241c01781f900a6 0x14e02685af0b62 0x238c10382d5124d)))) (q (q (q (w 0x1340298609029e 0x241c01781f909ca 0x16bc016846f0b62 0x2af40e38146809b) (w 0x90414b87cd0f96 0x13f44718631064a 0x1c450d84e5029e 0xb74019825e80a7)) (q (w 0x2912019c6310a0e 0xe42bc85530236 0xe9c0a340398926 0x2abc3cc8797157a) (w 0x14c019803901fa 0x26a419f819d124e 0x286c0508a27009a 0x1394511861f1412))) (q (q (w 0xbc01f807103f2 0x11bc74881a5005a 0x16c448385ad13de 0x2cc4df40338b5e) (w 0x94401cc0f9124e 0x14342bc403f920e 0x238c3558942809b 0x14e0fc820703f6)) (q (w 0xf6c355890b137d 0x14c49381db148a 0x97431285eb1862 0xfc2bc804d0aa6) (w 0x7e427286990926 0x187c2d88907005e 0x11bc2d7802d0066 0x8041e089be807f))))) (q (q (q (q (w 0xbc05488e30416 0x141c2d785b1120e 0xbc01c846f007e 0xe62d785b1120e) (w 0x26fc49383db0155 0x13fc471820b040e 0x7e40198039029e 0x16c42728907005e)) (q (w 0x124505402f8b5e 0x6b423789f11356 0xe60448ef28067 0x3b8c0c781550bd5) (w 0xfc0af85ea807f 0x403482ea807f 0xa8a000c7c3017a 0x59c1c64049849a))) (q (q (w 0x324478404d84fa 0xe24210828a80a7 0x17ac1d48353130e 0x634045809300fe) (w 0xa2c1c3406982b2 0x9f470c407f83ee 0x9545b2408b82aa 0xa9a055c3550c3e)) (q (w 0x287402540ad9b92 0xce4072404b855a 0xb02059c38d0716 0x3da41a8838d04ee) (w 0x1d5c24440bb91aa 0x30612983f4817b 0x122064c32b0581 0x15fc2f583310112)))) (q (q (q (w 0x9fc37586ed06a6 0x2a32024c2c70116 0x1bac5dc864f06da 0xaec15f86af0dce) (w 0x124163808b04fe 0x52c0c440498822 0x1e603c8d5a81b7 0x8f207ccde10a49)) (q (w 0x4961ec81a704ee 0x13209bc24b05d9 0x4dc1b9404d8822 0x13ac2734137887a) (w 0x1444d9414b8142 0x17d41cc899682ab 0x5e62cc822482e7 0x13a20c4c14b08a1))) (q (q (w 0xeb4220818d83f2 0x1bf424c833f117a 0x28544ff89091356 0x65637a81890296) (w 0xeb43cf842d0881 0xcfc3dc88bd1156 0x269c482871b0dfa 0x6543a989fb1422)) (q (w 0x4fc04a41958312 0xa8c1ed82350056 0x94c21e844306de 0x1ad41958305032a) (w 0x1b9c10c81890e8a 0xb9c21a8614832b 0x93c318803509f6 0x62417683310d3a)))))) (q (q (q (q (q (w 0x52c171801a806b 0xefa0e3c1890852 0x52c273823101e6 0xd40ca874e8393) (w 0xa0c00a818907c2 0x7242fa8d510dc6 0x354437381891092 0x26aa01ac1c90bea)) (q (w 0x6560a58a150562 0x1d4c50882b1134d 0xc8a0cac6a3032a 0x27fc48489ab0932) (w 0x92419141eb942a 0x27ec50889a7120a 0x36440fc81eb0ea6 0x18b412082590c2a))) (q (q (w 0x17d40c48adf0d3a 0x26aa0f5c14b0392 0xbb20fbca15065a 0x6240ca874f03d6) (w 0x209a0cac1c90bea 0x10443a781eb8dce 0xd438482ab032a 0x542fa8d510dc6)) (q (w 0x6240e483e10506 0x7fa01ac1c70432 0x46c30a8d91046a 0x24242fa81890932) (w 0x1b9c64941958296 0x94c0d3836b067a 0x1c2c45587fd032a 0x27fc4d586fd0de6)))) (q (q (q (w 0x17d40c4814b142a 0x8e439a823a832b 0x364449241ff8226 0xdcc07e823b0bbe) (w 0x19040ff8253034e 0x22843b9884710fe 0x1bf438588ab1146 0x27ec50889a7120a)) (q (w 0x6543a986f1142e 0x14242fa86a30a32 0x62425881c900b6 0x46637e8118832b) (w 0x269a102ca151356 0x8143a98a110232 0xfe417686e70d12 0x17d40ca874f0e92))) (q (q (w 0x71c0c481c90296 0x283a08cc0350432 0x27fc48486fd17b2 0x1bf472f4195942a) (w 0x27ec5088905041e 0x7e437a81950ea6 0x110c1d681a7159e 0x28c198824d087a)) (q (w 0xe5432586e31632 0x8642fa81190822 0xd402d84b109c2 0x4660c481c90296) (w 0x9a466086bb0edd 0x26ac37e86f300e2 0x289450a89ff1212 0x6240e4814b00b6))))) (q (q (q (q (w 0xa3c66d8940832b 0x357416281a7124a 0xbbc169874703fe 0x211c43f8483061e) (w 0x33043fe87d30ee6 0x22ac45188a106f2 0x198437e826900e2 0x27ec50889a7120a)) (q (w 0x6543a986f1142e 0x72402d85090bea 0x306202dc1890962 0x192c37381670516) (w 0x46402d8411072a 0x62410c80350962 0xd60e485f5038e 0x1c9c35783310581))) (q (q (w 0x16e3a6874f0882 0x46602d83f914a5 0x126451983ad031a 0x22ac3b987fd0bea) (w 0x24240f687010e16 0xd41f089ff0de6 0x6560c4814b0392 0x23940ffc235081d)) (q (w 0x6541068945046e 0x27fc48489ab0de6 0xd41f081c703da 0x6560c4814b0392) (w 0x22ac1d687fd0231 0x17d4385818d117a 0x27ec08987010de2 0x72401a83e1120a)))) (q (q (q (w 0x1d4c4d3833f0312 0x93c59d4119832a 0x1c9c00a86af0582 0x187c3a680b70e9e) (w 0x1cd42578562816f 0x211c3ce8a331dda 0x294c3fb87fb157a 0x46432b80b707f2)) (q (w 0x27ec2fa81c70226 0x72401a83e1120a 0x1d4c4d387010312 0xcc421e4205832a) (w 0x1c9c35782c1034e 0x2492105c74d0e9e 0x2f7c07e81f9074a 0xcc41ec8137088a))) (q (q (w 0x82c1fc82ed082a 0x83637887530312 0x81432b861f0e41 0x269c482820d0232) (w 0x17d40ca875313f6 0x6240e4803507c2 0xe5437382c68233 0x7242fa81890232)) (q (w 0x52c27b4119806a 0x22ac3cf8980832b 0x27fc4d582058f72 0x4640ca8c9b038e) (w 0x6240a581c907c2 0x27ec10289a6841b 0x326c0e3820d0ea6 0x7241f081950232))))))) (q (q (q (q (q (q (w 0x8d405a42058312 0x90421c8370841b 0x69c1068c6313f2 0x1b9c39386af0582) (w 0x1c40c4874d0e9e 0xb0c0e9420f8296 0x83c0e9c3f905da 0x22ac3fe879f0fa6)) (q (w 0x26ac37987010e16 0x17d40c48a1f13fe 0x17aa107c14b0392 0x25040f8803d0f5a) (w 0x23841388237124a 0x1c9c35782c1041a 0x6243a6874f0dca 0x1e7c0e987010bea))) (q (q (w 0x1c0438588ab0ffa 0x1bc450b89fb134e 0x326c102820f0ea6 0xd41f0819500e2) (w 0x4640e381890392 0x96c2398c9e807b 0x1abc2bf81198d3a 0x1b8c37280150146)) (q (w 0xd0c32583fb0e9e 0xd401e8411072a 0xd60c481c90bea 0xf611985b10c25) (w 0x1ee44508a39063e 0x28544d5847f03a7 0x6240a583e109ce 0x269c61481d283e3)))) (q (q (q (w 0x139c0f887531422 0xd40e3818907c2 0x25412141d38432 0x1d3c21b800d05da) (w 0x12c41de83b7051a 0x5cc1cc851f0c26 0x17d42a785990c86 0x2560e980350312)) (q (w 0x74e50a844b1355 0x1d4c508844b134d 0x139c0398e4703a6 0x8640e3814b012a) (w 0x12c405f8748812b 0x5cc1cc851f0be2 0x17d42a785990c86 0x30a41a0870a817f))) (q (q (w 0x1d4c3788a11134e 0x2fc2738073006e 0xd40a58189012a 0x1d4c50840958432) (w 0xfe467b81f70dfa 0x6543a781f900e2 0xf840b9851f0c26 0x17d42a785990c86)) (q (w 0xd40e3814b0312 0x26aa0e9c0950432 0x22ac3fe8a15126a 0x284449a89a683e3) (w 0x22ac3fe81f10ea6 0x1bd40e980731266 0x74e04a81c70296 0x6240e980bf0069))))) (q (q (q (q (w 0x285419389aa83a7 0x284419389a683e3 0x74c27381f10ea6 0x2560e3814b012a) (w 0x190c3a7851f02e5 0x5ce2fa854f0b32 0x8cc01c80db007d 0x110a01cc4110b62)) (q (w 0x1b453388e5066a 0x10a40a589290592 0xc5c165406d8312 0x1b43a98a11124a) (w 0x22843cf87731472 0x9e42088e471156 0x88c439406d8312 0x35409586750b4e))) (q (q (w 0xe40ca806d024a 0x1cc27381890822 0xfc15c801480db 0x16c411980db0ae2) (w 0x2c3a01fc3430822 0x1b0c31d89f90c36 0x1b0428784590d72 0x52c5128a1508fe)) (q (w 0x228443f88ab0fa6 0xe420e9c8a9163a 0x1b8c372862f1222 0x30a436084590f1e) (w 0x2c740e987531422 0x1cc49988a11152 0x65438482ab09ce 0x10440b9806d007e)))) (q (q (q (w 0xd410c80950312 0x1bc467b41d3838e 0x74c06a803703f2 0x1b401f819500e2) (w 0x254208817300e6 0x71c0a581890432 0x17c1e3406d806a 0x1dd40c682070c2e)) (q (w 0x26ac49487010216 0x17d42cc82f703da 0x52c1f08195006a 0x21b2039c6f50312) (w 0x185c02f861f09e2 0x1ebc45e81f90cae 0x1c0419f83c50216 0x1cc3a989a7124a))) (q (q (w 0x17d42cc82f702f2 0x1b41f08195006a 0x92039c1890296 0x82c2f882ed07b2) (w 0x1664321839900e6 0xd40c485f50a9e 0x3f42de402580da 0x541d6836112b6)) (q (w 0x16c41fd81c3087e 0xfe40a640958466 0x2dd206ac14b1356 0x16c37284fb075a) (w 0x220bcc74d0c2a 0xbc44508a39079a 0x22ac3fe8209162e 0x373c49440098f72)))))) (q (q (q (q (q (w 0x17940bc81f9045e 0x5404a81950012 0x1dcc06a83fb0386 0xcfc45587fd0f3e) (w 0x6240f689ab0f72 0x139c03680350296 0x63637a81c7004a 0x2864256809d01ad)) (q (w 0x160c38581fd1d56 0x100c4928627079a 0x1e04451814d027a 0x4b45cb8a3d1472) (w 0x2af44a0830f11c2 0x13ec2f287e90fde 0x29fc22185290a7a 0x8cc4ad8dcb012a))) (q (q (w 0x1431a81890b62 0x269c19f8a170dea 0x2561fd81c3002a 0x17942fd80450b05) (w 0xbc4492822f02f2 0x28e458b82090e7e 0x22843fe879f0ee6 0x1d4c37a81891156)) (q (w 0xfec0e18015067e 0x3f41bf8246808b 0x28b456f8241049e 0x69430f84f10c5e) (w 0x6540228e470cae 0xfec0e18015012a 0x1403680350312 0x9427387091d1a)))) (q (q (q (w 0x1d4c4d386f5038e 0x8cc2224045831a 0x8bc22f82f6812b 0x2540ca8e4f0c52) (w 0x11bc2498acf03ce 0x187c127862f0c5a 0x18743fd86570f3a 0x105c1988941029a)) (q (w 0x269c02283f905da 0x52c0c4818d0ea6 0x94273806d006a 0x187c2788382808b) (w 0x17f44a082370cae 0x71c1fd81c30416 0xc0ca806d006a 0x2760c481ff11c2))) (q (q (w 0x17ac32b82810549 0x4dc19982370276 0xcc412583d91282 0x238404e82ed082e) (w 0x1d4c37889a703fe 0x1140018037032a 0x71c0a58189004a 0xa7a012c06d006a)) (q (w 0x4f4201806f0062 0x20343138c6311ca 0x29fc2f2853d128a 0x6242d88dcb12b6) (w 0x52c4d58a1f0dea 0x7841eb8928808b 0x2458b8cf70216 0x1140ca8071155e))))) (q (q (q (q (w 0x3541fd81c3002a 0x1bd40a581891356 0x22ac3e9879f0ffa 0x3a3449988a11472) (w 0xd22004c4e70e12 0x161409e840308f6 0x17944a0880d0b06 0x6242d88dcb14fe)) (q (w 0x269c50b86f5000a 0x219c4a0404589de 0x51c39f8401124a 0x285c0c48195162e) (w 0xa6a04ec753134e 0xc6404e85b1008a 0x243a989a7067e 0x22843fe87731472))) (q (q (w 0x139c74689331156 0x71c0c4870900e6 0x9464d806d006a 0xe642f885748013) (w 0x17d42a785990c86 0x1ce294823e808b 0x9401a80450065 0x6240048003032a)) (q (w 0xfec0e180148067 0x24a40538138813b 0x251419b877b11ca 0x2741768417082a) (w 0x3ec0be81f90066 0xc0ca80711356 0x139c01281c70312 0xd40368009008a)))) (q (q (q (w 0x1cc3a640338296 0x3bf2039c1f90c2a 0x152c19b85790a62 0x16144a0847b0a86) (w 0x1cc2f285fd0b06 0x3f450b809d09de 0xcdc1948f3a81ab 0x25041a2821f04c6)) (q (w 0x105c1bd83770586 0x2abc06a83f905da 0x1e7c3e98a39163a 0x22844548cf70ffa) (w 0x285c4d3870b1156 0xcc74687530de2 0x654038804509ce 0x9464d80090006))) (q (q (w 0x6242148709000a 0x260368035038e 0x110c2ce860b0ec9 0x1d345e5833102d6) (w 0xd4c1a882c11d2a 0xcec13c838d0dce 0x104401f827f058e 0x24fc6e480a2804b)) (q (w 0x5ea019c54f0b32 0x1162088cf700e6 0x160a039c6ff0312 0x648b80011af6) (w 0x1cc2f285fd128a 0x13bc1ba814b143e 0x1e7c03886f5186a 0x228451c88ab0fa6)))))))) (q (q (q (q (q (q (w 0x1bfc49988a9163a 0xfc022819480e7 0x62401984e70dfe 0x17f40008940808b) (w 0x1d4c50b80450bca 0x1f4c51c8b1d00e6 0x22ac45088a90f3e 0x326c0388c351266)) (q (w 0xdd431a86f5004a 0x71c01f819509de 0x27401984e70dfe 0xd4004806d0822) (w 0x11ac2f540018312 0xd2c19d81a70cda 0x1b400480010cea 0x23e2000c189006a))) (q (q (w 0xb3a004c8ff020a 0x15c400a4035824a 0x16b430940458686 0x1b42fc81e280db) (w 0x80c0e4806d83ca 0x12440f540738002 0x10444008bcb0e9e 0xfe405b40d58bea)) (q (w 0x290450a865701af 0x26ac380817509d2 0x257476389ff01aa 0x7240ca87530bea) (w 0x1294214814b0036 0x8bc0fc86f50002 0x3ee0c480730466 0x24a416486570489)))) (q (q (q (w 0x6c0ca8753128a 0x8bc25284290296 0x62403982330446 0x416000881f09ce) (w 0x1bf41f740fb81f6 0x1ac4d5858d1002 0x3b1c4ff88e509d2 0x7240ca87530cce)) (q (w 0x1294214814b0036 0x8bc0fc86f50002 0x62403982350466 0x1652039c10501f6) (w 0x6f4248816900aa 0x5d42748a150cae 0x257408680d51356 0x7e411782231252))) (q (q (w 0x17d42d0820313fe 0x6c0e481950ea6 0xc00084a50852 0x52c611818900e6) (w 0xdc3a9801a81ab 0x12940c484290296 0x406a881f00e6 0x1f404485ea8003)) (q (w 0xb6416f82ac8037 0x2cc1268274806f 0x9f40b382f480e7 0x108c0b2864a80fb) (w 0x20a408f40b38c0a 0x5206ac71f0fc6 0x11c06f80a90186 0x14f429b8014808f))))) (q (q (q (q (w 0x1b942908e8e8187 0x37e2fa894903ea 0x322029c0531211 0x1d3422087270662) (w 0x416236840481f7 0x1712086c3670521 0xbec151411f8e3e 0xc140724125870a)) (q (w 0x2a5c1d7874b0656 0xa0c07140e58e3e 0x1cc198818681c7 0x5640b180690176) (w 0x1a604980db0b52 0x1c740c183310175 0x9542368291055a 0xcd404882ac80e7))) (q (q (w 0x39403985ea8123 0x24c06d808b00d2 0xcac3d9406986ce 0xc2a039c22f0886) (w 0x2e2432786510936 0x155c02a84548117 0x12441748c49033e 0xec202ac5a1037a)) (q (w 0x1de205dc2c70dd6 0x10441c680bb00ae 0xd5416386eb04fe 0xb1c3738bca80af) (w 0x1c9456b814281b7 0x36400a81db010a 0x152042c53d014e 0x19241b9405586da)))) (q (q (q (w 0x18b431788990a02 0x36630f835504a6 0x1e3e180070ec5 0x3a542b589d100b5) (w 0x512072c5fd082e 0x4de7718191038a 0xa611a8af10051 0x177418e849b0bd5)) (q (w 0x4e600a8725002a 0x41209dc0ef0985 0x4ea082c25d010e 0x1abc144413b87b6) (w 0xe3c337861f07a6 0x1120a1c46712a6 0xc62022c22f04ca 0xd5c6e34145867e))) (q (q (w 0x4c609885ea8297 0x15d2051c0a301a5 0x34e2a7859f0266 0x23e2099c0a903a9) (w 0x18b20a6c8ff0cb6 0x15f406a415986aa 0x2b6056857481ab 0x58e21488df015d)) (q (w 0x5a65d381658bea 0x153c2cc80ad127d 0x5ae2ef89fd015b 0x118a0bac3c30d51) (w 0x8ac1c94027804e 0x1044051417987be 0x100c552404d809a 0x12d42278a3f076a)))))) (q (q (q (w 0xf0c22740a389be 0x28e26f80a3096a 0x249a0c1c45d0971 0x26fc0288a2702d6) (w 0x13f42da416b82d2 0x1b8c39e8541001e 0x3e1418e95082e 0x9bc5a2847d0145)) (q (w 0x61e382833f0402 0x105c0078ce501bd 0x3e141814f0406 0x250c4718813030d) (w 0xa0c04c800f029e 0x289c4ed8a1b1426 0x27bc2948a2300a2 0x13ec27a400f8406))) (q (q (w 0x93c04580850a82 0xbb420b833107be 0x187c1aa8721016e 0x8bc10185f5001e) (w 0x26a448389fd0226 0x175c2ed808584f2 0x3644309859913fa 0x289c2fa816b045e)) (w 0x22e0b489bf00a2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,121),(1,12953264180),(2,1491011),(3,8052884166304888524987180295176196),(4,487322568792520986180545693438265178529816),(7,22655840257004391802116581608824573902752613343252),(9,1117009819066105908),(10,14631420108),(11,2039848),(13,84122438541352),(14,93097618809454420990042117),(15,16979255381),(16,20771337580029169601127482289782251549),(17,262469585601352522006712885273),(18,8523355134889596198952),(19,1459212463857246245),(20,8043649713129760342149),(22,1035947225602695288),(23,119311307481208),(24,51509734987502575441508606129801043986),(25,14430150839),(26,106115153428520),(27,1067480666646577192),(28,959372835784171560),(29,136353737678968),(30,122060086452377),(31,117110941868185),(32,105015642783903),(33,74960521948436180108910646),(34,972883634666315921),(35,539804727765020336780639010951),(36,8523359638489224388648),(37,70126183859667699789512744),(38,968380035038740520),(39,113262516691087),(40,2072769),(41,869278299288158232),(42,127008023060520),(43,8523359642338186420264),(44,959348643239854132),(45,69823657306412756185120808),(47,120410953392288),(49,1004404982089474194),(50,5050815193622252935072953691086873),(51,1261048031395127301),(52,8486407603546649468968),(54,14295834784),(57,106115624050728),(58,136903559790678),(59,14362271799),(60,53198639737299335484858408),(62,968374534258720808),(63,41875347296860095916378667174713147433),(64,110510113611816),(66,2765585082682130666428752509967620372632608808),(68,84121834528808),(69,74961333600671824238518312),(70,110510113595432),(71,9150233644879191466009),(72,8560194579840212541480),(73,110511187370024),(74,106115489988761),(75,7379346223155702169641),(76,1117019159009239113),(77,1117010369560313872),(78,15503818942),(79,765084727490359031492979949588),(80,2072663),(81,11419297429909071326878263095122123792422919151622),(82,8227639708527095914504),(85,127007888285736),(86,968391028343242805),(87,16913465536),(88,136353804124225),(89,14429905055),(90,7121298991499581726772),(92,136903425425432),(93,8560329690579759194152),(94,62128246136897),(95,8486470664937690112052),(96,100615246479400),(97,14631444625),(98,67101286662874168533590068),(99,71939277553794800009076881),(100,869296994543566888),(101,131401304367238),(104,122060086550729),(105,118211795427380),(106,16980304029),(107,8560329703774770159656),(108,8523350635138930606120),(109,1040449724376080424),(110,127008492732588),(113,1035949974583173321),(114,8523265044753497137192),(115,15975249690491451768851),(116,1761493),(117,136354408792184),(118,67102393602643073474748558),(119,86321663098932),(121,8120885333),(122,1117010369560412188),(123,1130525566757953671),(124,983027758150590121552694681609),(125,8191223667921345839144),(127,15503646772),(130,7416298264146329247796),(131,614066622311299973877240742008),(132,16912449656),(134,9298064318047703834664),(138,120411020337305),(140,138002468020357),(141,13960224927),(143,16979828788),(145,86321663205428),(146,57733181580107307199561768),(147,117107988783156),(148,3837386685926659776550),(149,104465886789684),(150,117111142981785),(151,1531271707766267929),(152,959350843269857414),(153,515045020912137318816900251688),(154,8191322758109136986262),(155,35893496846789498711336975624379105333),(156,571995401465862104301660455044),(157,869281048738799668),(158,11437373171306787676191),(159,954848893111279751),(160,954848893111279669),(161,69823436044571310682456105),(162,11363757329598632009769),(163,562197647966791730944219014152751562432537),(164,127558852468911),(165,9224412483829634392117),(166,8486403077402335715352),(167,1117012568382251128),(168,3837386685926659776553),(169,9150242665829321605160),(170,139102448681024),(171,90170222338100),(172,1062976520820391976),(175,104465886683271),(177,16644816961),(178,16644759617),(180,1761345),(181,74961333618703816746311733),(183,309520071806429697715292282900),(185,1035946126091026622),(186,11363757328498583478292),(188,869289846375661713),(192,819742003801809029),(193,99135754514016877603397637),(194,9335088447422318690456),(203,106115624050740),(204,7564070381167729320071),(206,4611924736697375596552),(208,783720903834050612),(209,67103463518288104782012558),(211,106115557081140),(213,959372835784204340),(214,2072790),(215,292182261315754679271227121690),(216,15973466271),(218,1076487317488115869),(219,60449501097045837022994457),(220,103372308125991633848950878),(221,981897982155620454),(223,126457259827241),(224,117658012811350),(225,1794238),(229,136353804714104),(231,124828712093099231600631881),(232,69823509791011909131190404),(244,16644751446),(247,1040450275608486089),(255,12953198644),(257,14430052512),(264,124257968726189),(267,117112150016204),(270,62569032400989367489888392),(272,139102583947348),(278,14496800913),(284,11363757332347545362452),(285,6896306499370610955911931900362758),(296,117108525670452),(297,11073388584),(299,954848893110493205),(300,11611185204),(302,11074052148),(307,3062407236757427003399),(313,767611684758568444479169429510),(315,100617059360808),(316,12953510045),(317,11363577188362450542621),(318,100616522227752),(321,15436832983),(322,1017926228882333748),(325,1035923583015108649),(329,1117010369560707136),(330,51177002005960281370007534318399832068),(332,117108525670534),(336,128104984256552),(337,792724804889280552),(340,127007620456614),(341,1117020816129196073),(342,1044931881580167208),(343,129660504112334830194294803),(345,12618698950785700126802),(346,1117010918578061432),(347,3394583760614417760281),(350,5030515478852723785504544193970192),(355,1040437629077045288),(357,11363757328498918924313),(358,74959046177398833338679416),(359,103366374359080),(360,35062058885139174781067289),(368,963886880704634934),(370,35062243361593707395751953),(374,12953575596),(377,106115691282591),(379,122060287778973),(381,12819341489),(384,106114617499808),(385,911158025127214137755302232081),(388,14631444681),(389,131402243891334),(390,16913473660),(392,1531274456680013844),(393,9150409306713055330424),(395,1540287703248609331),(400,31133049971391630768676889),(403,463918595274367017),(405,106114751782952),(408,106114751766568),(410,106114751537192),(411,1261030437732687889),(417,14698422455),(421,12282388532),(422,12550823988),(423,12013690932),(426,15638257704),(428,16711876648),(430,6653244428708837631189820144926745),(431,841892921859662470311880048660),(434,959372834509135924),(435,15638011944),(436,1261048029516038151),(437,103366039732276),(438,128108608430120),(439,97867541938228),(440,846774597487591476),(441,103365100077108),(443,170428463505446),(449,1044959371517657128),(456,8560307171478016008233),(458,137453853221047),(459,89464680084040121072164881),(461,56826890406610085869815127888498278404),(462,8560307180824805031988),(464,8681180827412480528035263201656852),(465,118210990121095),(469,103366375022644),(473,1391629878721413128),(476,32704890422595256285538104873204800058610942115846),(484,100617260728415),(485,232759023736076106535358636052),(490,106115691372596),(493,106115556941876),(496,14429986969),(498,9298010295745312423989),(499,10330307299411780313096),(501,31435871731111196889595942),(504,824246153050751028),(506,100616321007668),(507,35062058781549237465686036),(509,15503843518),(510,106115154231348),(515,14362550358),(518,138555176132673),(524,16980295766),(525,15384998935372755279892),(527,3468379744108645072934),(530,35665341045680542471847944),(533,136902620020760),(535,138554371612844),(540,153941627314184),(547,35667149065317487514935337),(548,279796514062347898620161081369),(551,37781145719973125566963732),(570,309503145738019844095079555092),(571,422001312795394800300169552841032769806361),(576,57730487923069800329682964),(579,468430991934283783),(580,8322211925),(587,137454390329560),(592,17614360247766570382570033666983141396),(595,139100905914420),(596,28412966877248819520938009),(612,15973703895),(616,74960337616120477553459252),(619,100617059221556),(621,14698561690),(622,106114684543133),(623,15053020595190753755202),(625,120411020517511),(629,2072791),(630,1860034479557951543),(632,119861063303365),(633,3468379739159299039239),(641,136347294294101),(648,1261043631738003476),(657,124807187562548),(659,139104932519988),(684,402911604467305548626650698080924291088388),(688,1135011021691519029),(693,106114684543129),(695,8707908162163903733966),(705,188022797295686),(736,1012738319093439253098075930628),(741,126035018123768025208995866),(744,104465886666804),(745,100616925061172),(748,8043649714779698905140),(757,9798992004),(758,97867072053300),(760,959376132037197876),(771,7933032301282316247190),(774,4612077878327770497053),(776,732948758678933967724783665156),(784,2393586802816498431026433398054937),(799,16979845172),(802,1044959371853865012),(805,999917327528419478),(822,117110606028852),(825,136347764326487),(826,106115154108468),(831,117109934825524),(834,10330604557878645956628),(835,137999716352052),(836,106114818875444),(837,74961592134362615101194385),(838,7969952812676565639318),(843,446499651663900788226638423720145010892808),(845,99136086636478846428848196),(848,138554371571884),(853,62870046294216368882516103),(858,131407076245678),(864,99135717629532080812924953),(902,1139547059529613432),(926,14027448510),(931,89464311009554755215458329),(943,8523251546600273862791),(948,1823994134176776196),(949,1842008532686258180),(953,3547445),(957,1261024940040331272),(959,106115557081245),(963,981903480318476494),(965,1751958533056086060),(968,9150287705672744869909),(969,120410818641989),(970,15237474527328594223145),(974,3514649),(975,3547417),(978,3481959),(982,8523395679382683246727),(985,106115624190109),(989,1261054627659587589),(991,3350821),(999,3481897),(1001,3547433),(1004,1783483730447679532),(1006,1819512527466643500),(1010,16710942744),(1011,963880284776038534),(1017,28412966764657727915630612),(1022,3547447),(1024,968384434092384439),(1026,999895335282401430),(1027,136352327729239),(1028,3800421132487614677033),(1031,34155991655680764046155793),(1033,9150485859658302169097),(1036,3285317),(1039,14430150857),(1047,3481929),(1050,105015844151461),(1055,8701445908878597832046020741242900),(1056,6308121575647700722020245089493012),(1059,3416405),(1062,3514709),(1064,2810153),(1067,4612068869479248314397),(1075,12953313437),(1080,120410550632592),(1087,3383655),(1092,10330505479787026571289),(1098,3481969),(1099,16711753888),(1100,8560307180278673342613),(1110,1117012568181407864),(1115,1017931177758515355),(1122,31133049917344037193621529),(1147,1265568125979082825),(1153,462804790350056340991316879557594156417028),(1163,1540295949854367775),(1164,106114684526745),(1169,26297272838395678129823769),(1178,11437512807084491972649),(1196,14942245541958624911366),(1197,117111948583065),(1216,10330559527381406916633),(1254,1040450275608510671),(1260,122058744250528),(1262,1116972980930379896),(1264,14429986975),(1296,99135754491495030840434713),(1302,118761551667348),(1303,1540295950055694421),(1308,3383639),(1310,3383607),(1311,35665599322623819349434388),(1312,35666447904377508301373465),(1315,2810137),(1317,292182262238213492791027376145),(1319,138003206545556),(1325,1540278907021344823),(1337,35062649212482430412857364),(1338,1116981226327506974),(1343,14497095839),(1347,15237506058024617959494),(1349,100617260621974),(1353,7084351452459381030966),(1358,118210990096519),(1362,262470492037476332793191841836),(1367,1261048030589820948),(1369,106113543618702),(1374,3416373),(1377,136901411913752),(1378,41209232234751843596565138390913327124),(1383,138554371571901),(1386,126456051982423),(1391,127558517137613),(1398,106115489857681),(1400,106115355779217),(1401,11363716799950899028004),(1410,3514711),(1414,5756068766866458976280),(1417,127549993164837),(1419,1396163717401862197),(1420,16845750444),(1423,122058073063596),(1430,136354877857879),(1436,136902083084312),(1442,257515709381291294091886362632),(1443,111229993457179255739383856),(1446,31433842382078812268691464),(1450,2433305),(1452,35062243352584859074895892),(1453,287229897544375165541547147272),(1460,7674638256168252850185),(1468,35667591746645609616678932),(1473,3800421137435417001991),(1482,2040009),(1491,2040023),(1494,12544348966810663755796),(1496,2040021),(1500,8523413684433733386406),(1503,9150490359409638965264),(1504,136902083264576),(1505,120411020517574),(1507,9150553435095270719608),(1509,137453383458999),(1510,900799093062967305),(1512,2040039),(1519,106114684666013),(1527,2039961),(1528,972869339471618183),(1536,1071983720074371111),(1541,12751593567),(1548,106115154460838),(1556,963880278937100359),(1560,1044962122310688903),(1563,106115624206489),(1564,9150287690829337960533),(1570,130306625085600),(1581,136347831435329),(1588,118761685926038),(1603,12544348966810663952413),(1621,3394583752916427022356),(1628,9150454357554480742416),(1633,106115690315806),(1635,287229897544285106193853259796),(1644,62871559003799854209179781),(1647,539798683504857145659517714572),(1650,9150553421901131186296),(1667,89464348038143194538647559),(1668,124825944802264998271008806),(1671,99135754491495030974652441),(1688,1071984270166966470),(1691,31433842382079912250122248),(1697,108202698242201285109932073),(1706,8191327264457543311495),(1707,118211661054084),(1708,7564011834922329342097),(1727,108203214796074095909396553),(1736,122059750908061),(1739,1540287703718486101),(1740,14295834772),(1754,122058542817455),(1763,137454457340082),(1765,122060287778969),(1795,118761685426323),(1812,1135023667215736916),(1831,1261037034802487321),(1835,16040902799),(1837,3468379745758382317621),(1841,138003005079700),(1844,14497210528),(1849,1540287703248683081),(1862,136353804632183),(1865,13893181600),(1866,16778797215),(1880,28412966877248818111520788),(1883,1022632168554671295363698581542),(1886,999917878961954963),(1889,711654505246302225),(1894,262471399174598936929398964252),(1907,10330316306611035054088),(1908,1396172513494884393),(1909,1261024939771830280),(1924,2150190453584401461496005454520324),(1925,89464347903039054343864345),(1971,118761216024729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613616 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2de3e7882f0d2d 0x1cf43718adf0a81 0x53c4d48411072a 0x17d41558283001e) (w 0x32e45ef400f8406 0x136c26481a90d5e 0x3644471814f0aaa 0x2d1c05b40df8bea)) (q (w 0x5fc398879b112a 0x250c06f83250402 0x176c007861f13c2 0x19a44fe81130bae) (w 0x14a44f7859900e2 0x8bc6c882030c26 0x288c04585f502d6 0x26fc0288a27120e))) (q (q (w 0x2c3447d400f82d2 0xf845d3800e8117 0x3e5d38169137e 0x37e1da83c30fb1) (w 0x166402f814f0c31 0x10440b9405f846a 0xecc11c416b81b6 0x26a20b9c3c50216)) (q (w 0x29fc761817302d6 0x166402f88e31026 0x249c0288a27120e 0x35fc3e3827282d7) (w 0xda40c1823b0ed2 0x220442686bd0d7e 0x15243fb8799105a 0x1fc404f86d10db6)))) (q (q (q (w 0xcfc13d88570836 0x42c37c89db1436 0x34220bfca23078a 0x2d6c3cb86d10db6) (w 0xa4130881302ee 0x7ec3518e571832 0x2643a786e70e4e 0x2f2c02689431426)) (q (w 0x2cc06d84110686 0x249c08586f9001e 0x27bc483816b13fa 0x1445138a230bea) (w 0x1340bf89a8809b 0x3c493816b13fa 0x27bc0288a27120e 0x238c4098ee6809b))) (q (q (w 0x211c51e835e8167 0x4e206dc7990f2e 0x13c06682830016 0xaf410e814f0a7a) (w 0xbda027c05d01c2 0xfe406d40cd8b32 0x106c1d680fb01b7 0x4e6089833f0f32)) (q (w 0x15942a380851b21 0x1fc404f884d0d26 0x289c37c800f0472 0x26a42fa8a2300a2) (w 0x241c4fe811304f2 0x804053804e810b 0x250c66380b302f6 0xbb420a84170662))))) (q (q (q (q (w 0x2141d680fb07f2 0x3344fe81130272 0x8bc2fa82791352 0x1be4483800f009a) (w 0x1364df8051144e 0x3b0c0b980331351 0x17d44f082f7124e 0x289c2cc805f11c6)) (q (w 0x241c4f7807100a2 0x10fc06d89808067 0x241c08989a9067e 0x13c1d6841a809f) (w 0x249c4c0822f0f32 0x276c50d89a90042 0x241c0898051144e 0x1ccc19283028043))) (q (q (w 0xa420d889511c6 0x260418587990f36 0x1c9c0b38bc70d46 0xd0c5e5864b0e9e) (w 0x27844a180210822 0xcc4fe81130bea 0x3c4f7804d0cd2 0x26fc0288a27120e)) (q (w 0x23408640219446 0x17d402a80e28053 0x3b9a019c0210b42 0x3c2414e404d80d6) (w 0x2af43e7836102ea 0x13432e87990f36 0x12442f58a130032 0x26a44008d551d7a)))) (q (q (q (w 0xf14192806b02e6 0x8bc11a892711c6 0x2784101894303f2 0x27f408980330bea) (w 0x288c010881f0b42 0x1be448389db1436 0x664df8051144e 0x1442010c22f0569)) (q (w 0x2b44fe841b0f32 0xeec483810b001e 0x2bc06a8019124e 0x3e1f080190852) (w 0x26fa00cc3350545 0x13ac057400f801e 0x3e0b2800e8067 0x85419882f3087d))) (q (q (w 0x1845a2404f89ba 0x181c35a405f8906 0x181420b88050e9e 0x2362d1800e810b) (w 0x3e0468711001d 0x236471881307cd 0x27e513803b0e19 0xbc45640ad801e)) (q (w 0x19cc50440cd8f0e 0x186206dc00f01ab 0x6d43a740e3805e 0x33202dc22f00b6) (w 0x204c77540fb8dca 0x76c3ce80a711c6 0x250c1ef87fb01fa 0x105c1768b1707ee)))))) (q (q (q (q (q (w 0x741cd410d87f2 0x1fec55e879d160a 0xa6473141398fee 0x46c37384fb0ebe) (w 0x596208809d1d2a 0xfe430a81c30185 0x113c1fb881303f2 0xcfc37c810b033a)) (q (w 0x28220b3c00f1412 0x272086c00f021a 0xbdc086816b805e 0x1be40b38927045e) (w 0x5d6085847482cf 0x1c01380610965 0x20bc0338af3028a 0x216442a879f0ee6))) (q (q (w 0x21842c1878b1032 0x11ec295885f10c6 0x4f41788ecd0bc2 0x1be409c837d162e) (w 0x1ca003c175067e 0x1ff43b9813d08ee 0x1c48b810d10b2 0x13bc0ba8927045e)) (q (w 0x17942fe80eb1286 0x276c4d48e8d02ce 0x27bc5118a091436 0x157450986f9001e) (w 0x179407d8394800f 0x284c20883fb0686 0x1860178a7e804f 0x42c03083cb1285)))) (q (q (q (w 0x112030c00f1412 0x1fcc10088e3005e 0x28b2022c00f1412 0x2d542ac4067805e) (w 0x3ee03884f302fa 0x250c02280fd00cd 0x116030892702ca 0x1c208809d004e)) (q (w 0x1e39a8a13120e 0x80422782791351 0x249c4a1822d11c6 0x16ec08985df14fe) (w 0x26fc39a800713fa 0x1e06d8907001e 0x5e439285510295 0x250c10088e30186))) (q (q (w 0xfe420b82ed147e 0x3c4d48e8d00b6 0x2af40a3405b9b22 0x16c55787990f2e) (w 0x26a40078a091436 0x204c3ce8eea80b7 0x250c05387fb11c6 0xfe420b82ed162e)) (q (w 0x3f40ed84ff013a 0x17941178d9100b6 0x241c4d489ef137e 0xed41d6800f1412) (w 0x18606d83c5124e 0x2942a5847b0145 0x204c1008a4b09e6 0x27bc50d89db11c6))))) (q (q (q (q (w 0x3c50489a91d1a 0x3ac27785fd1286 0x8bc4838aed014b 0x29c04781ae8273) (w 0xfe420b82ed1286 0x76c0c984ff013a 0x16c6c880fd03ae 0xe8202dc22f0272)) (q (w 0x20fc5bc8b5903c2 0x27f408985450c42 0x356404780fa8273 0x3f4087810106b6) (w 0x17940308166811f 0x284c06d89bf120e 0x53c07140619352 0x17bc07580a5046a))) (q (q (w 0x29648389a902ce 0xf141da805b124d 0x26fc03080a5075a 0x3a3450980db13de) (w 0x3c48389a9067e 0x276c4d48e8d0272 0x241c0078a091436 0x16e00380db0df2)) (q (w 0x11648380451425 0xbc2788c450c61 0x1c45a682410c3e 0x250c187808f13de) (w 0x249c11781650882 0x9c02283ad078a 0x27bc4ed80250cd2 0xfec1a18375120e)))) (q (q (q (w 0x28245098411013a 0x15a012ca23001e 0xc44427879f1302 0x16c01289fd0226) (w 0x26fc5048a13000e 0x36c483800f13de 0x1e40e68560800f 0x3c40b6844106ba)) (q (w 0x2acc0f9832b1056 0x1a8c72b86b5150e 0x105c08d81b10e7a 0x36c394894314ea) (w 0x288c32d847f0c6a 0x27bc48389a9064e 0x26fc0078a09000e 0x110419a8540804b))) (q (q (w 0x1e4c0a740278e7a 0x8e41ae869b01fa 0x1a8c54387e91056 0x185408685290e9e) (w 0x1be40ba8927045e 0x27bc511865b08fe 0x12da017c00f1412 0x1fec4158b0501f2)) (q (w 0x9c1fc8b1709da 0x8bc30a84ef0a5a 0xf0c06f8927154a 0xbc1d683c5076a) (w 0x179401285e70bd2 0x36c4df8a1b13b6 0x11fc094826d064e 0x1c4f7865b120e))))))) (q (q (q (q (q (q (w 0x288c0078a091352 0x250c2fe8024804f 0xbc03380ea804b 0xeb411c80fd004a) (w 0x249c19a822b0882 0x2c5c165835d07f2 0x21543fe8773105e 0x26fc01381b910b2)) (q (w 0x11fc193833f01b6 0x196c483800f1412 0x26a400389ef1446 0x248c39a8a72804b) (w 0x26a401289fd0226 0x11fc06d86f9120e 0x27bc003800f1412 0x7cc0ad81b2804b))) (q (q (w 0xd0c4a18a751566 0x26fc208874d0e4e 0x30c5788b68804f 0x1e5c0468177046a) (w 0x42c01381fb150e 0x3c504847f124e 0x1d34393834313de 0x26fc208874f0d46)) (q (w 0x1cf40168540805f 0x8bc17b8615029e 0x241c3a78e57005e 0x27bc511865b0c6a) (w 0x26fc00383430822 0xb430c402f804a 0x20bc1ae82350186 0x179407581b910aa)))) (q (q (q (w 0x18d44838343005e 0x196c0078a0908fe 0x944f78a23000e 0x9e461c402d937e) (w 0x27f40898a73005f 0x1be40038025005a 0x3c50489ef01b6 0x1202003c9bf120e)) (q (w 0x3f4493809d078a 0x36642d682f701a2 0x28451386f9000e 0x964df800f1412) (w 0x105c52082011285 0x14e4471809d07f2 0x8bc0038d910d16 0x2845138857124e))) (q (q (w 0x944fe8545067e 0x26fc483800f1412 0x1ac1b684d2804b 0x249c471817300ba) (w 0x11940fc822f046a 0x4ca016c06d0b5a 0x7e410088e3177e 0x12a442b8eb1124e)) (q (w 0xb44fe81130a8a 0x17bc07589430612 0xcfc01285e50bfa 0x26fc48389a91d1a) (w 0x284c0508a27000e 0x2ea012c00f1412 0xec003402d86da 0x11613c89268077))))) (q (q (q (q (w 0x26fc050802f144d 0x282401d89fd004a 0xa40e84057801e 0xb1c016814106a6) (w 0x10441fd834304f2 0x2c6408c83908053 0x250c7278044805b 0x524233802d1d2a)) (q (w 0x1e7c014861f0cde 0x151402b8565109e 0x27401d89fd0226 0x289c37c80250822) (w 0x3c5048a130142 0x9600389bf120e 0x46c72b81a30611 0xa611785fd0362))) (q (q (w 0xb62f481e10145 0x1e7c3b9801d0529 0x365c0ef885901ce 0xa44a1802d1d62) (w 0x276c31084a107f2 0x1be438186351436 0x249c2a28b830226 0x3c504833f0c1a)) (q (w 0xec4fe85db0bae 0x1c01280ad137e 0x1a1458b401d920e 0x21343fe879f0742) (w 0x15142b28b79109e 0x7401d89fd0226 0x241c50d80ad0df2 0x28240128703000e)))) (q (q (q (w 0xbc4fe401d801e 0x1c4df809f0076 0x1e00e89a9001e 0x17f40d88e57004d) (w 0x9e4df841103ba 0x9c4a181fb056d 0x28242a28635124e 0xec4fe8279001e)) (q (w 0x9400e89a9000e 0x2c2003c907137e 0x1e003801d801e 0xd82012c61f02b1) (w 0x1e5c55e8a39062e 0xfaa013c17b0f32 0x1dfa014c33f04d2 0xb626e804f0656))) (q (q (w 0x395c19880ed07c9 0x1d3c2b5802d087e 0x1a2016c4170436 0x89c083402f8092) (w 0xa7413180308077 0x19a40378325053e 0x11609081308063 0xa8a024c0830599)) (q (w 0x484022801b17e2 0x18c4150856e8037 0xbb2022c5730dd2 0x30dc04a801b05b6) (w 0xb200dc5b10466 0xb611980e50bfa 0x2464039833105d9 0x1ab406b8380809f)))))) (q (q (q (q (q (w 0x11e43288d3104c2 0x28e430f835514b6 0x211450985e50ffa 0x321c5398b79109e) (w 0x27f42a281170bbe 0xcfc74680070b62 0x3c50489a90df2 0x28b40758dca80af)) (q (w 0x289c00380570036 0x11200dc9bf00a2 0x454734842f09e2 0x6c198823312b6) (w 0x144513800700ae 0x184a00dc9ef137e 0x45c2ef8b790bca 0x27bc02b801b13fa))) (q (q (w 0x289c37c82331d1a 0x282400389bf00a2 0x4da00dc927001e 0x6c2db809300da) (w 0x1440168233001e 0x1c0278007137e 0x13ec075401b937e 0x72a016c6130c32)) (q (w 0x7400d4045801e 0x27f401c80448037 0x10a00ec01b000e 0x27bc003801b06ea) (w 0x7600781cb003a 0x7400d802f000d 0x256a00dc045001e 0xb4096401d8a7a)))) (q (q (q (w 0xabc018402d924e 0x1fc44718a3d0f9e 0x12420087e90fde 0x1be41e283f70472) (w 0x250c49380fd0242 0x1a340c7818b144e 0x286c119805114fe 0xcfc00d800f1412)) (q (w 0x72c00385b11446 0xbe00789ef1352 0xfe405b87f9162d 0x1eca01cc3fb0d5a) (w 0xbec66f40499b6a 0x150427f80490816 0x1264338d9110e2 0x21543d982ff016d))) (q (q (w 0x179472d8a2f07f2 0x1bc29780390092 0xe61878669019e 0x238c65c83cf15d9) (w 0x4404b803a8093 0x1240678039001a 0x24644048a130c3e 0x249c1148a231d1a)) (q (w 0xcfc00d89ef0c1a 0xbc4fe84891352 0x72c003800f1412 0x74471400d801e) (w 0xabc01e803101d6 0x1fc42008a3d0f9e 0x8e41fb87e90fde 0x1c0078a091436))))) (q (q (q (q (w 0xf1437c833f0036 0xf200ec051144e 0x7407e806701d6 0x1c2d88a7f1286) (w 0x16c401689ef1446 0x246200ec0070466 0x8cc746811d0072 0x187c3068927000e)) (q (w 0x282419f88091426 0x27bc00e89fd001e 0x288c0288a271352 0xbe45dc402d8036) (w 0x75c1e7877f07be 0xe400880f10fce 0x3a34471802d1232 0x2024509861f0466))) (q (q (w 0xcfc00d860d124e 0x744fe800f1412 0x288c0288a271352 0x36003800d13de) (w 0x3406780491231 0x744fe860d124e 0x28241198051144e 0x26a419f8007001e)) (q (w 0x72a006c00f0396 0x27f40068007007e 0x10c0574011801e 0x341ba89ef000e) (w 0x3c5048011003e 0x462db8dca801b 0x4407585391ecd 0x3400380450b6e)))) (q (q (q (w 0x18b419886a0800f 0x6b4186400d855a 0x5c0034011801e 0x106c3cc89808037) (w 0x27cc2ef8017003b 0x279450583c51762 0x42c003800f0832 0x460088006805b)) (q (w 0x279a017c5af06b1 0x28f43ce8935155e 0xc611c87e90fe2 0x268401cc071004d) (w 0x2b5408580311336 0x1be40038bd1005a 0x1c0088017078a 0xc345d881548063))) (q (q (w 0x177c00e403b8912 0x9c1e2810b13ea 0x1be40858bd100e2 0x276200ecbb1078a) (w 0x24dc66182230bfa 0x2ec400e89e3036e 0x26da00ec03b06ea 0x6c00e89b10072)) (q (w 0xec1e286f917a2 0xc4003810b005a 0x9e0e088fc803b 0x1d22016c02f000d) (w 0x1b6c2c585e5149e 0x246a180fd0d46 0x2af43d28b050472 0x24d43fb87f90ff6)))))))) (q (q (q (q (q (q (q (w 0xf1438185af005a 0x23e423f8bd1029a 0x1f94007802717de 0x95c5394009800e) (w 0x2404588fb005b 0x1f945f788f911e2 0x1be40078027000e 0x2412004c01d0022)) (q (w 0xb405c402f97de 0x2ec447c86f90116 0xdd43f28bef00a6 0x9c01780091672) (w 0x26003800f003a 0x7600487570021 0x284450388c513d9 0x1c5e8800f003a))) (q (q (w 0x2fbc00340098012 0x26004801d120a 0x2400ecb95000d 0xb65ca891a8013) (w 0x239c5e883211241 0x247400b802d17de 0x1c007891f1762 0x106450540098012)) (q (w 0xc629a8014805b 0x1c2d78711000d 0x10541988bde8073 0x2401dc07305da) (w 0xc9c13c899c807b 0x278a01fcbd113ea 0x8bc01e803f112e 0x1c00789f31366)))) (q (q (q (w 0x109201ec0390012 0x280419f807704d2 0x1c007807117a2 0xfc13c899e807f) (w 0x2400789e5136a 0xfe01e81130036 0x26dc01182791341 0x8e5e88a0d13ce)) (q (w 0x10e01e83210035 0x8c02180651335 0x2401e801b007e 0x9e44d84043800e) (w 0xfc01180430642 0x6c01e8009000e 0x2fbc01488f08047 0x2ce2014c7e508fe))) (q (q (w 0x9c215802904f2 0x2f4400781bf0046 0x7400d8009000e 0x27b2004c0110eae) (w 0x27ec00d8b950642 0x1c5e88a110072 0xbc0078009140e 0x6c2003c0070012)) (q (w 0x40034009882e 0x3e29d8030800f 0x33642f5807b008d 0x30c42f54011801e) (w 0x1404567800d0cda 0xd5401280ab0706 0x6e00382530c3e 0x1f4060867f00b1))))) (q (q (q (q (w 0x35200ec0070696 0x6b418680e90002 0x101c47e402381d2 0xc600089068053) (w 0x26fa01cc5230c59 0x30041bb403d8002 0x34c013403f89da 0xc0008807000e)) (q (w 0x1c0ff4043800e 0x10e0218030808b 0x11e1a7812706dd 0x288a024c00706c9) (w 0x1d5c011404f8002 0x6c05f4053809e 0x1ca45048053137e 0x1c00080130046))) (q (q (w 0x11e00380468037 0x400d857d0161 0xd7402e801880af 0x663cb882b02fa) (w 0x2a1c0dc83f91815 0x98400c8a3909da 0x264509847f0252 0x3200cc57d13de)) (q (w 0xe0c1ce85011862 0x1ca430f8355004a 0x1c12980470046 0xcd40a982a2801b) (w 0x81c09488e304c2 0x264509801908fe 0x11c4938a23001a 0x6c02b89bf0092)))) (q (q (q (w 0x94c000801313de 0x26fa006c0070086 0x18d45118757017e 0x450480130046) (w 0x17c45e1401b800e 0x2734066857509c6 0x153c2cc801b1426 0x6e00380011412)) (q (w 0xfe419282610891 0x27447185410552 0x26fc07580451b22 0x9440338a2318b6) (w 0x6c1938a130046 0x4c4f7800d0086 0x5aa012c0070002 0x7ec4a18a7f082e))) (q (q (w 0x1d1410b8dc68093 0xdec01f833d0d5a 0x187c383809d07f2 0x150c159403f947a) (w 0xa1406682ed0dca 0xfc27084e508de 0x1240be87971472 0x249c5118757137e)) (q (w 0xc9c509861f004a 0x27bc038801b0e0e 0x8c00680010026 0x2342006c0070086) (w 0xcac1514023866e 0x94c1ea81a702be 0x72c003827d059e 0x74023867f13ba)))))) (q (q (q (q (q (w 0x344d4834b04a6 0x1e5a00ec0070002 0xc4c4a1877b039e 0x1a24493867f07fa) (w 0x6c02989bf0356 0x27bc00e80710cc6 0x3fc509834b0026 0x10c000800d1352)) (q (w 0x3ada006cbb1000e 0x17442f54013947a 0xd2c2118a8b02b6 0x224025401b800e) (w 0x2f0c0dd401d8bd6 0x284c0f781430922 0xb5c01b8038804b 0x3240038253055a))) (q (q (w 0xdac040834d055a 0xd9c12983db0276 0x4d43174037800e 0xd9c12986eb0dda) (w 0x355c3774039800e 0x27ea01fc0070c8a 0x1c0824043801a 0x126244802c808f)) (q (w 0x12e03d80870bd5 0x123c06382ff0341 0x6643558015014e 0x1c10980c50096) (w 0x3bc02385ea802b 0x84c0628011002a 0x27f2007c00f000e 0x1c1b840118002)))) (q (q (q (w 0x11e0038372802b 0xd2a029c007069d 0x1c12c4057800e 0x16e003825c80b3) (w 0xfc202ec0070255 0x1c1fa4061800e 0x19e00383aa80cb 0x1342034c007094d)) (q (w 0x1c26b406b800e 0x1be003852280db 0x174a039c0070ba1 0x1c2ec4079800e) (w 0x1f600385ec80f7 0x18fa040c0070c21 0x1c2934083800e 0x2260038674810f))) (q (q (w 0xa12045c00707a9 0x1c07f408d800e 0x24e0038196811f 0x2d204ac0070d0d) (w 0x1c0914097800e 0x2860038688813f 0x94a051c00707b5 0x1c00140a5800e)) (q (w 0x2ae00383fc8007 0xd2056c00702ad 0x1c1674035800e 0x2d600380c08163) (w 0x47a05bc00701b1 0xe8c00e4007800e 0x7605280ad06ce 0x2b60008ba71445))))) (q (q (q (q (w 0x27ba037c06f0c61 0xa4a05cca09064e 0x5205dc9b717a2 0xc9c4f640bf9132) (w 0x2f445088017172a 0x2b450380f31446 0x202056c00d13f6 0x40c3df876b04d6)) (q (w 0x21442e040818222 0x40c08885450102 0x24bc47b88888103 0x2b44d340c1933e) (w 0x1bdc1dc8bac815b 0x2fbc4f740c38bbe 0xc543ee40c591f2 0x1eec48140c78636))) (q (q (w 0x3365d38a128193 0x3d404d85df05c9 0x29400680370122 0x282201bc3670dee) (w 0x15400e407580ea 0xa400089ef120e 0x1b94374803e803b 0x168454e8c690072)) (q (w 0x42201cc5f506ce 0x5c405681850eae 0x381c2f5403f80aa 0x125c0c0809501ee) (w 0xe401f89bf14fe 0x27bc2d080550bea 0x740b880a50002 0xc403401d83d2)))) (q (q (q (w 0x201a01fc9070073 0x44f7803f006e 0x2b400e84890afa 0xca00ec00d0022) (w 0x450489070006 0xde3ab80ac8067 0xfe00080070212 0x401f803b137d)) (q (w 0x211c43f80c28077 0x14bc3cc879700be 0x238c059870503f6 0x11404c8a131286) (w 0x14405b810913c2 0x249c3c88163137e 0x17d401981710076 0x2b40008a091436))) (q (q (w 0x74252800d0022 0xec00080388077 0x4401b84888073 0x26a01bc03b001a) (w 0x29fc02289430402 0xdc14980b70032 0x401c89070b76 0x74252803b0afa)) (q (w 0x5c00680a5015a 0x7600081ca8033 0xc01980378afa 0x2d5402640038062) (w 0x8d43c888e3072e 0x2bc0b882030042 0x250c53f80ae8043 0x9a432e81850042))))))) (q (q (q (q (q (q (w 0x27bc2d080250c6a 0xc0b880110002 0x8600680ad0032 0x372012c0a3008d) (w 0x2c4c31e403185da 0x20bc3d28a210e8e 0x1fe435d86c30f9e 0x1c143348ee90892)) (q (w 0x80469b403384d2 0x1c9c1878cb90073 0xcc1fc874d0882 0x12941558a1304d2) (w 0x1112019c0710cd2 0x14a451084590422 0x187c051822f1b22 0x1e6c41785f50062))) (q (q (w 0xc402c80250872 0x2bc11780a30066 0x17d40388669000e 0x23401840079286) (w 0x1164066809d0c3e 0x331c65580c307f2 0x1bdc2ef86d104ce 0x211c43f8109175a)) (q (w 0x26fc3cc879700a2 0x1e440b181fb0ef6 0x444a18007124e 0x64010807102e2) (w 0x42fa8a1b0006 0x2aca003c00d015a 0x25c08c80cb19ca 0x96018809d0f5a)))) (q (q (q (w 0x7cc02d807b017d 0x21472b8ce502ba 0x1b8c20b800d0556 0x9474a87250dce) (w 0x2420b82230dca 0x1c04180af1d2a 0x8425280010bea 0x3a4c35a40078032)) (q (w 0x2e43a7844105fe 0x8611780a31426 0x1e5c42283470191 0x184a012c41f09de) (w 0x19bc3178d910982 0x8bc01880590c3e 0xcc2dd86128067 0xce0068171045e))) (q (q (w 0x5c407a879102dd 0x28242a280490dee 0x27c45b80628077 0x26c05481db03b2) (w 0x28bc42c879f066e 0xce01985e501d6 0x14fc053804b01c1 0x5404d8cb900a6)) (q (w 0x21043e780fd072e 0xbb477480590ff2 0x1dc00283f90816 0x28c02486f71436) (w 0x250c01d8807045e 0x197413480111412 0x3405680010172 0x5600380030032))))) (q (q (q (q (w 0x179407587950049 0x121c24280150042 0x9a432e832702a2 0x286c02480051426) (w 0x644a1803b0a8a 0x282440380110006 0x1c00680ad0002 0x1430f8032800b)) (q (w 0xec40380a3045e 0x282403b80191286 0x4400180070002 0x1c00e4005801a) (w 0x3d40d1800e802b 0x21141cb812f0136 0x1a8c72b80130f96 0x5400484170446))) (q (q (w 0x284c134865d0172 0x282403b80190022 0x400285fd0006 0x2600680ad000e) (w 0x2742dd84670119 0x5453f84170062 0x142fe80090c3e 0x340018171000e)) (q (w 0x1e1928038800b 0x111a004cba70009 0x2e5447f80c5029a 0x64056802717de) (w 0x1dc002870917a2 0x6b4206400f8012 0x2b400280090027 0x2f3400388d6802b)))) (q (q (q (w 0x6fc4d88937008a 0x11446d401d97a2 0xc9c49d89b5000e 0x6fc134801d00e2) (w 0xb64037400797a2 0x102c176883508b2 0x8bc049880f088a 0x11449088dd0146)) (q (w 0x24f402486f705a2 0x1d44f389f5136e 0x6fc384800d000e 0x2762003cbd1172a) (w 0x762fe84170446 0x26d44d883270175 0x2e5400a8007003a 0x640028009001e))) (q (q (w 0x26a2002c0ad001a 0x1e0028001174e 0x1c17080171351 0x26a2004c005001a) (w 0x3400382e11586 0x114011400f800a 0x39cc4ca88590f3e 0x3c5ca899b0182)) (q (w 0x26744cf8545125e 0xb844d48bd11342 0x14004800d000e 0x26a400980ac8013) (w 0x34002800705c2 0x1c00e8994800f 0x288a002c0050012 0x492003c001002e)))))) (q (q (q (q (q (w 0x1b41c38bc70056 0x4513806904ee 0x2d405880a500ae 0x5c0038757000a) (w 0x3e00680108013 0x38a400680090441 0x562148007001a 0x2600a80090091)) (q (w 0x1e0048757000d 0x140008035137d 0x4fa003c017000e 0x1b4020828b00f2) (w 0x3c0798a228013 0x3e01781690052 0x5a40148429006d 0x3e0b4800f0026))) (q (q (w 0x44009c7570091 0x560b4800d009e 0x27b42c38a471111 0x1c3818b951852) (w 0x5a45038545001e 0x23c50880150086 0x21c714400f800a 0x10a40078015000a)) (q (w 0x4c0074017801a 0x182007c169002e 0x3402e838b0012 0x14003808f00ae) (w 0x4e0b48a068013 0x5e033807d00fd 0x250400d84230016 0x15c0098043003e)))) (q (q (q (w 0x10a40038005011e 0x1d5c016400b801e 0x1fa009c00b02d2 0x19c03e80870846) (w 0x240b0815b0bd6 0x15c0068bef1272 0x3c2148007011e 0x5a004c005002a)) (q (w 0x3e00d842302c2 0x2c00980bd0011 0x2842fa8b1e8013 0x1402b81e9007a) (w 0x1e44562400b8012 0x2ac044806b0146 0x140c00089bf1286 0x4400584890a8a))) (q (q (w 0x5c40048005001a 0xdc00540118006 0x177c1e48b788027 0xc4c03e8791124e) (w 0x27f402485031516 0x2cb400980a10002 0x5c4008800b0afa 0x23c02b800d0006)) (q (w 0x245e08001800a 0x66c4ac80c68007 0x1c5c2e58d071e16 0x19426f82410bce) (w 0x204296852b0abe 0x5ec68786c101fa 0x21543cf87d3105e 0x1c4739885910a6))))) (q (q (w 0x2fbc4d888f308fe 0x12244dc89ad172a 0x344d980030a8a 0x26dc00089bd0cba) (w 0x1c002808f0012 0x24c40078a928017 0x26cc001801f0016 0x23c02b8375001a)) (q (w 0xe0028009000e 0x1c4458f860b0601 0x15c1c3828b0142 0x22c0398007011e) (w 0x280010006 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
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
  intro h11 h28 h44 h64 h81 h92 h110 h112 h114 h120 h122 h123 h127
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613616 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3601,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z782,Z4126,Z782,Z782⟩,Z1565,(R u127 Z2424 127)⟩,⟨⟨Z177,Z3786,Z177,Z177⟩,Z972,Z1774,(R Z2698 u120 120)⟩,⟨⟨Z462,Z3934,Z462,Z462⟩,(R u85 Z1166 85),(R u101 Z1937 101),(R u57 Z3003 57)⟩,⟨⟨Z592,Z4036,Z592,Z592⟩,(R Z1367 u11 11),(R Z2191 u44 44),Z3395⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u112 Z812 112),Z4159,(R u112 Z812 112),(R u112 Z812 112)⟩,(R u127 Z1597 127),(R u114 Z2574 114)⟩,⟨⟨(R Z272 u5 5),Z3858,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1028,Z1815,(R Z2803 u120 120)⟩,⟨⟨Z489,Z3954,Z489,Z489⟩,Z1199,(R u101 Z1997 101),(R u121 Z3137 121)⟩,⟨⟨Z647,Z4058,Z647,Z647⟩,(R u85 Z1482 85),(R u112 Z2254 112),Z3447⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3686,(R u1 Z91 1),(R u1 Z91 1)⟩,Z883,(R Z1656 u128 128),Z2619⟩,⟨⟨Z332,Z3881,Z332,Z332⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1855,(R u64 Z2877 64)⟩,⟨⟨Z508,(R Z3977 u120 120),Z508,Z508⟩,(R u57 Z1242 57),(R Z2060 u120 120),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z694,Z4077,Z694,Z694⟩,Z1517,(R u37 Z2284 37),Z3500⟩⟩,⟨⟨⟨Z150,Z3745,Z150,Z150⟩,Z936,(R Z1735 u50 50),Z2656⟩,⟨⟨Z405,(R Z3914 u120 120),Z405,Z405⟩,(R u85 Z1110 85),(R u101 Z1889 101),(R u57 Z2929 57)⟩,⟨⟨Z555,Z4017,Z555,Z555⟩,(R Z1311 u28 28),(R Z2138 u44 44),Z3319⟩,⟨⟨Z734,Z4100,Z734,Z734⟩,Z1541,(R Z2351 u48 48),Z3543⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3613,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z789,Z4130,Z789,Z789⟩,Z1582,(R u112 Z2466 112)⟩,⟨⟨Z181,Z3813,Z181,Z181⟩,(R Z983 u81 81),Z1788,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z470,Z3938,Z470,Z470⟩,(R u85 Z1170 85),Z1958,Z3052⟩,⟨⟨(R Z612 u92 92),Z4040,(R Z612 u92 92),(R Z612 u92 92)⟩,(R (R Z1390 u92 92) u123 123),(R (R Z2195 u11 11) u44 44),Z3407⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u112 Z816 112),Z1606,(R u114 Z2586 114)⟩,⟨⟨Z288,Z3863,Z288,Z288⟩,(R Z1039 u92 92),Z1821,(R Z2830 u63 63)⟩,⟨⟨Z496,Z3959,Z496,Z496⟩,Z1206,Z2011,Z3158⟩,⟨⟨Z654,Z4062,Z654,Z654⟩,(R u85 Z1493 85),Z2258,Z3456⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z908 u50 50),(R u37 (R u1 Z1666 1) 37),Z2630⟩,⟨⟨Z343,Z3897,Z343,Z343⟩,(R u21 Z1080 21),Z1865,(R u57 Z2916 57)⟩,⟨⟨Z539,Z3983,Z539,Z539⟩,Z1256,(R u57 Z2074 57),(R (R u127 (R Z3258 u123 123) 127) u128 128)⟩,⟨⟨Z698,Z4082,Z698,Z698⟩,Z1523,(R u37 Z2291 37),Z3506⟩⟩,⟨⟨⟨Z157,Z3753,Z157,Z157⟩,Z945,(R u114 Z1752 114),Z2666⟩,⟨⟨(R u65 Z434 65),Z3919,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1129,(R u101 Z1895 101),(R u121 Z2942 121)⟩,⟨⟨Z559,Z4021,Z559,Z559⟩,Z1331,Z2142,Z3325⟩,⟨⟨Z751,Z4108,Z751,Z751⟩,Z1545,Z2400,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z804,(R Z4150 u120 120),Z804,Z804⟩,(R u127 Z1586 127),(R u112 (R Z2483 u110 110) 112)⟩,⟨⟨Z186,Z3823,Z186,Z186⟩,Z992,Z1799,Z2753⟩,⟨⟨Z474,Z3944,Z474,Z474⟩,Z1187,(R u37 Z1973 37),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R Z617 u92 92),Z4047,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u21 Z1449 21),(R Z2219 u123 123),Z3413⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3658,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u112 Z821 112),(R Z1627 u28 28),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z293,Z3870,Z293,Z293⟩,(R u21 Z1046 21),(R Z1839 u44 44),Z2851⟩,⟨⟨Z500,Z3966,Z500,Z500⟩,Z1219,(R Z2035 u48 48),(R u64 Z3172 64)⟩,⟨⟨(R Z668 u69 69),Z4067,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1503,(R u112 Z2262 112),Z3469⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R u65 Z126 65),(R u65 Z126 65)⟩,Z923,(R u101 (R u65 Z1692 65) 101),(R Z2644 u123 123)⟩,⟨⟨Z370,Z3902,Z370,Z370⟩,(R u21 Z1086 21),Z1869,(R u57 Z2921 57)⟩,⟨⟨Z544,Z3993,Z544,Z544⟩,(R u121 Z1274 121),(R u121 Z2096 121),(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z709,Z4090,Z709,Z709⟩,Z1530,(R u101 Z2320 101),Z3514⟩⟩,⟨⟨⟨Z161,Z3757,Z161,Z161⟩,Z957,Z1756,(R u114 Z2677 114)⟩,⟨⟨(R u65 Z443 65),Z3924,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1140 21),(R u37 Z1906 37),(R u57 Z2947 57)⟩,⟨⟨Z565,Z4027,Z565,Z565⟩,(R Z1339 u122 122),Z2158,Z3337⟩,⟨⟨Z773,Z4112,Z773,Z773⟩,Z1549,(R u112 Z2412 112),Z3569⟩⟩⟩,⟨⟨⟨⟨Z35,Z3637,Z35,Z35⟩,⟨Z808,(R Z4155 u120 120),Z808,Z808⟩,Z1591,(R (R u112 (R Z2487 u110 110) 112) u128 128)⟩,⟨⟨Z261,Z3833,Z261,Z261⟩,(R Z1011 u28 28),Z1809,(R u114 Z2796 114)⟩,⟨⟨Z479,Z3948,Z479,Z479⟩,Z1194,(R u101 Z1987 101),(R u57 Z3112 57)⟩,⟨⟨Z622,Z4052,Z622,Z622⟩,(R u21 Z1462 21),(R u112 Z2250 112),Z3433⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 (R u1 Z836 1) 21),Z1646,Z2610⟩,⟨⟨Z305,Z3874,Z305,Z305⟩,(R u21 (R Z1059 u5 5) 21),(R Z1844 u44 44),(R u64 Z2867 64)⟩,⟨⟨Z504,Z3970,Z504,Z504⟩,(R Z1233 u120 120),(R u112 Z2048 112),Z3193⟩,⟨⟨Z677,Z4073,Z677,Z677⟩,Z1511,(R u112 Z2268 112),Z3491⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3724,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u114 Z927 114),Z1712,Z2652⟩,⟨⟨Z400,Z3907,Z400,Z400⟩,(R u85 Z1106 85),(R u37 Z1879 37),(R u57 Z2925 57)⟩,⟨⟨Z548,Z4006,Z548,Z548⟩,Z1288,(R u121 Z2109 121),(R u64 Z3282 64)⟩,⟨⟨(R Z721 u110 110),(R Z4096 u120 120),(R Z721 u110 110),(R Z721 u110 110)⟩,Z1537,Z2336,Z3521⟩⟩,⟨⟨⟨Z173,Z3769,Z173,Z173⟩,Z968,Z1765,(R u114 Z2687 114)⟩,⟨⟨(R u65 Z450 65),Z3928,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1156 85),(R u37 Z1912 37),(R u57 Z2953 57)⟩,⟨⟨(R (R (R Z588 u11 11) u28 28) u44 44),Z4031,(R (R (R Z588 u11 11) u28 28) u44 44),(R (R (R Z588 u11 11) u28 28) u44 44)⟩,(R Z1363 u28 28),(R (R Z2168 u110 110) u122 122),Z3352⟩,⟨⟨Z777,Z4119,Z777,Z777⟩,Z1553,(R u127 (R u112 Z2416 112) 127),Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3602,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z783,Z4127,Z783,Z783⟩,Z1570,(R u127 Z2425 127)⟩,⟨⟨Z178,Z3789,Z178,Z178⟩,Z979,Z1775,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z463,Z3935,Z463,Z463⟩,(R u85 Z1167 85),(R u101 Z1938 101),(R u57 Z3013 57)⟩,⟨⟨Z595,Z4037,Z595,Z595⟩,Z1379,(R (R Z2192 u11 11) u44 44),Z3399⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u112 Z813 112),(R Z4162 u120 120),(R u112 Z813 112),(R u112 Z813 112)⟩,(R u127 Z1598 127),(R u114 Z2579 114)⟩,⟨⟨Z284,Z3859,Z284,Z284⟩,(R Z1036 u92 92),Z1817,Z2806⟩,⟨⟨Z491,Z3955,Z491,Z491⟩,Z1200,(R u101 Z1998 101),(R u121 Z3138 121)⟩,⟨⟨Z648,Z4059,Z648,Z648⟩,(R u85 Z1487 85),(R u112 Z2255 112),Z3449⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3689,(R u1 Z92 1),(R u1 Z92 1)⟩,Z894,(R (R Z1657 u92 92) u128 128),Z2620⟩,⟨⟨Z333,Z3888,Z333,Z333⟩,Z1076,Z1856,(R u64 Z2879 64)⟩,⟨⟨Z509,Z3978,Z509,Z509⟩,(R u57 Z1245 57),Z2064,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨Z695,Z4079,Z695,Z695⟩,Z1518,(R u37 Z2285 37),Z3501⟩⟩,⟨⟨⟨Z151,Z3746,Z151,Z151⟩,Z941,(R Z1737 u50 50),Z2657⟩,⟨⟨Z406,Z3915,Z406,Z406⟩,(R u85 Z1111 85),(R u101 Z1890 101),(R u121 Z2939 121)⟩,⟨⟨Z556,Z4018,Z556,Z556⟩,(R Z1312 u28 28),(R Z2139 u44 44),Z3321⟩,⟨⟨Z740,Z4103,Z740,Z740⟩,Z1542,(R Z2353 u48 48),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z794,Z4131,Z794,Z794⟩,(R u127 Z1583 127),(R u112 Z2468 112)⟩,⟨⟨Z182,Z3820,Z182,Z182⟩,(R Z985 u81 81),Z1796,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z471,Z3940,Z471,Z471⟩,(R u85 Z1171 85),(R u37 Z1960 37),(R (R Z3076 u28 28) u44 44)⟩,⟨⟨(R Z614 u92 92),Z4043,(R Z614 u92 92),(R Z614 u92 92)⟩,(R (R Z1391 u92 92) u123 123),(R Z2196 u11 11),Z3408⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3652,(R u65 Z63 65),(R u65 Z63 65)⟩,Z817,Z1609,(R (R u114 Z2588 114) u122 122)⟩,⟨⟨Z289,Z3864,Z289,Z289⟩,(R Z1040 u92 92),Z1822,(R Z2832 u63 63)⟩,⟨⟨Z497,Z3963,Z497,Z497⟩,Z1213,Z2017,(R u64 Z3161 64)⟩,⟨⟨Z660,Z4063,Z660,Z660⟩,Z1496,Z2259,Z3458⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3712,(R u65 Z117 65),(R u65 Z117 65)⟩,Z920,(R u37 (R u1 Z1672 1) 37),Z2639⟩,⟨⟨(R Z349 u69 69),Z3898,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1081 21),Z1866,(R u57 Z2917 57)⟩,⟨⟨Z541,Z3985,Z541,Z541⟩,(R u121 Z1265 121),(R u57 Z2076 57),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨⟨Z700,Z4083,Z700,Z700⟩,Z1524,Z2299,Z3508⟩⟩,⟨⟨⟨Z158,Z3754,Z158,Z158⟩,Z946,Z1753,Z2667⟩,⟨⟨(R u65 Z437 65),Z3920,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1130 21),(R u101 Z1898 101),(R u121 Z2943 121)⟩,⟨⟨Z560,Z4022,Z560,Z560⟩,(R (R Z1336 u92 92) u122 122),(R Z2143 u44 44),Z3327⟩,⟨⟨Z756,Z4109,Z756,Z756⟩,Z1546,(R (R Z2406 u48 48) u63 63),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3619,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z805,Z4151,Z805,Z805⟩,Z1587,(R (R u112 (R Z2484 u110 110) 112) u128 128)⟩,⟨⟨Z187,Z3825,Z187,Z187⟩,Z999,Z1800,Z2767⟩,⟨⟨Z475,Z3945,Z475,Z475⟩,Z1188,Z1983,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z618,Z4048,Z618,Z618⟩,(R u21 Z1452 21),(R Z2220 u123 123),Z3415⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3660,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u112 Z822 112),Z1634,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R Z294 u69 69),Z3871,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u21 Z1048 21),(R Z1840 u44 44),(R u127 Z2852 127)⟩,⟨⟨Z501,Z3967,Z501,Z501⟩,Z1222,(R u112 Z2042 112),(R u64 Z3173 64)⟩,⟨⟨(R Z669 u69 69),Z4068,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1506,Z2264,Z3470⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3718,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u114 Z924 114),(R u101 (R u65 Z1698 65) 101),(R Z2645 u123 123)⟩,⟨⟨Z376,Z3903,Z376,Z376⟩,Z1102,Z1870,(R u57 Z2922 57)⟩,⟨⟨Z545,Z3995,Z545,Z545⟩,(R u121 Z1277 121),(R u121 Z2100 121),(R u64 Z3275 64)⟩,⟨⟨Z718,Z4091,Z718,Z718⟩,Z1532,(R u101 Z2322 101),Z3515⟩⟩,⟨⟨⟨Z162,Z3763,Z162,Z162⟩,Z959,(R u114 Z1757 114),Z2681⟩,⟨⟨(R u65 Z446 65),Z3925,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1142 21),(R u37 Z1907 37),(R u57 Z2949 57)⟩,⟨⟨Z576,Z4028,Z576,Z576⟩,(R (R Z1340 u92 92) u122 122),(R (R Z2164 u110 110) u122 122),Z3339⟩,⟨⟨Z774,Z4114,Z774,Z774⟩,Z1550,(R u112 Z2413 112),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3639,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z809,Z4156,Z809,Z809⟩,(R u127 Z1592 127),Z2488⟩,⟨⟨Z262,Z3835,Z262,Z262⟩,(R Z1013 u28 28),Z1811,(R u114 Z2797 114)⟩,⟨⟨Z480,Z3949,Z480,Z480⟩,Z1195,(R u101 Z1988 101),(R u57 Z3124 57)⟩,⟨⟨Z634,Z4053,Z634,Z634⟩,(R u21 Z1464 21),Z2251,Z3436⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3666,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 (R u1 Z842 1) 21),(R Z1653 u92 92),Z2615⟩,⟨⟨Z309,Z3875,Z309,Z309⟩,(R u85 Z1060 85),Z1846,(R u64 Z2868 64)⟩,⟨⟨Z505,Z3971,Z505,Z505⟩,(R Z1234 u120 120),Z2050,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨Z681,Z4074,Z681,Z681⟩,Z1512,Z2273,Z3493⟩⟩,⟨⟨⟨Z139,Z3733,Z139,Z139⟩,(R u114 Z928 114),Z1723,Z2653⟩,⟨⟨Z401,Z3908,Z401,Z401⟩,(R u85 Z1107 85),(R u37 Z1882 37),(R u57 Z2926 57)⟩,⟨⟨Z550,(R Z4009 u120 120),Z550,Z550⟩,Z1305,Z2112,(R u64 (R (R Z3287 u48 48) u63 63) 64)⟩,⟨⟨(R Z723 u110 110),Z4097,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1538,Z2346,Z3522⟩⟩,⟨⟨⟨Z174,Z3773,Z174,Z174⟩,Z969,Z1770,(R u114 Z2688 114)⟩,⟨⟨Z455,Z3929,Z455,Z455⟩,(R u85 Z1157 85),(R u101 Z1932 101),(R u57 Z2956 57)⟩,⟨⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z4032,(R (R (R Z589 u11 11) u28 28) u44 44),(R (R (R Z589 u11 11) u28 28) u44 44)⟩,(R (R Z1364 u11 11) u28 28),(R (R Z2169 u110 110) u122 122),Z3372⟩,⟨⟨Z778,(R Z4120 u120 120),Z778,Z778⟩,Z1554,(R u112 Z2417 112),Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3610,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z785,Z4128,Z785,Z785⟩,(R Z1577 u63 63),(R u127 Z2427 127)⟩,⟨⟨Z179,Z3791,Z179,Z179⟩,Z980,Z1782,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z466,(R Z3936 u120 120),Z466,Z466⟩,(R u85 Z1168 85),(R u101 Z1941 101),(R u57 Z3014 57)⟩,⟨⟨Z600,Z4038,Z600,Z600⟩,Z1384,(R (R Z2193 u11 11) u44 44),Z3401⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3647,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z814,(R Z4163 u120 120),Z814,Z814⟩,(R u127 Z1599 127),(R u114 Z2580 114)⟩,⟨⟨Z286,Z3861,Z286,Z286⟩,(R Z1037 u92 92),Z1818,Z2812⟩,⟨⟨Z492,(R Z3957 u120 120),Z492,Z492⟩,Z1201,(R u101 Z2000 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z650,Z4060,Z650,Z650⟩,(R u85 Z1488 85),(R u112 Z2256 112),Z3451⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3707,(R u1 Z104 1),(R u1 Z104 1)⟩,Z897,(R (R Z1658 u92 92) u128 128),Z2626⟩,⟨⟨Z334,Z3895,Z334,Z334⟩,(R u21 Z1077 21),Z1863,Z2882⟩,⟨⟨Z510,Z3979,Z510,Z510⟩,(R u57 Z1248 57),(R u57 Z2067 57),(R u127 Z3252 127)⟩,⟨⟨Z696,Z4080,Z696,Z696⟩,Z1519,(R u37 Z2287 37),Z3503⟩⟩,⟨⟨⟨Z155,Z3749,Z155,Z155⟩,Z943,Z1749,Z2664⟩,⟨⟨(R u1 Z414 1),Z3916,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1112 85),(R u101 Z1891 101),(R u121 Z2940 121)⟩,⟨⟨Z557,Z4019,Z557,Z557⟩,Z1313,(R Z2140 u44 44),Z3322⟩,⟨⟨Z744,Z4104,Z744,Z744⟩,Z1543,Z2382,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z800 u48 48),Z4148,(R Z800 u48 48),(R Z800 u48 48)⟩,Z1584,(R u112 Z2479 112)⟩,⟨⟨Z183,Z3821,Z183,Z183⟩,(R Z988 u81 81),Z1797,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z472,Z3941,Z472,Z472⟩,Z1180,(R u37 Z1969 37),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R Z615 u92 92),Z4044,(R Z615 u92 92),(R Z615 u92 92)⟩,(R (R Z1392 u92 92) u123 123),Z2211,Z3410⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3653,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u112 Z818 112),(R u64 Z1610 64),(R (R u114 Z2589 114) u122 122)⟩,⟨⟨Z291,Z3866,Z291,Z291⟩,(R Z1041 u92 92),Z1828,(R u127 Z2849 127)⟩,⟨⟨Z498,Z3964,Z498,Z498⟩,Z1214,Z2023,(R u64 Z3162 64)⟩,⟨⟨(R Z665 u69 69),Z4065,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1500,(R u112 Z2260 112),Z3465⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3713,(R u65 Z118 65),(R u65 Z118 65)⟩,Z921,(R u37 (R u1 Z1677 1) 37),(R Z2641 u123 123)⟩,⟨⟨(R Z352 u69 69),Z3900,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1082 21),Z1867,(R u57 Z2918 57)⟩,⟨⟨Z542,Z3987,Z542,Z542⟩,(R u121 Z1268 121),(R u57 Z2080 57),(R (R u127 (R Z3260 u123 123) 127) u128 128)⟩,⟨⟨Z705,Z4084,Z705,Z705⟩,Z1527,(R u101 Z2313 101),Z3509⟩⟩,⟨⟨⟨Z159,Z3755,Z159,Z159⟩,Z954,(R u114 Z1754 114),(R u114 Z2675 114)⟩,⟨⟨(R u65 Z440 65),Z3922,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1131 21),(R u101 (R Z1904 u69 69) 101),(R u121 Z2944 121)⟩,⟨⟨Z562,Z4023,Z562,Z562⟩,(R (R Z1337 u92 92) u122 122),Z2147,Z3328⟩,⟨⟨Z761,(R Z4110 u120 120),Z761,Z761⟩,Z1547,(R u112 Z2409 112),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3620,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z806,Z4152,Z806,Z806⟩,(R u127 Z1588 127),(R (R u112 (R Z2485 u110 110) 112) u128 128)⟩,⟨⟨Z189,Z3829,Z189,Z189⟩,Z1001,Z1801,Z2768⟩,⟨⟨Z477,Z3946,Z477,Z477⟩,Z1189,(R u101 Z1985 101),Z3105⟩,⟨⟨Z619,Z4050,Z619,Z619⟩,(R u21 Z1456 21),(R Z2221 u123 123),Z3418⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u112 Z823 112),Z1635,Z2594⟩,⟨⟨(R Z296 u69 69),Z3872,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1052 21),(R Z1842 u44 44),(R Z2855 u120 120)⟩,⟨⟨Z502,Z3968,Z502,Z502⟩,Z1225,Z2044,(R u64 Z3174 64)⟩,⟨⟨(R Z670 u69 69),Z4069,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1507,(R u112 Z2266 112),Z3488⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3721,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u114 Z925 114),(R u101 (R u65 Z1703 65) 101),(R Z2646 u123 123)⟩,⟨⟨Z377,Z3905,Z377,Z377⟩,(R u85 Z1103 85),(R u37 Z1873 37),(R u57 Z2923 57)⟩,⟨⟨Z546,Z3997,Z546,Z546⟩,(R u121 Z1280 121),(R u121 Z2102 121),(R u64 Z3277 64)⟩,⟨⟨(R Z719 u110 110),Z4092,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1533,(R Z2325 u110 110),Z3517⟩⟩,⟨⟨⟨Z163,Z3765,Z163,Z163⟩,Z962,(R u114 Z1758 114),Z2682⟩,⟨⟨(R u65 Z447 65),Z3926,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1144 21),(R u37 Z1910 37),(R u57 Z2950 57)⟩,⟨⟨(R (R Z586 u11 11) u28 28),Z4029,(R (R Z586 u11 11) u28 28),(R (R Z586 u11 11) u28 28)⟩,Z1341,(R (R Z2166 u110 110) u122 122),Z3341⟩,⟨⟨Z775,Z4117,Z775,Z775⟩,Z1551,(R u127 (R u112 Z2414 112) 127),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3641,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u112 Z810 112),Z4157,(R u112 Z810 112),(R u112 Z810 112)⟩,(R u127 Z1595 127),(R Z2511 u50 50)⟩,⟨⟨Z264,Z3840,Z264,Z264⟩,(R Z1014 u28 28),Z1813,(R u114 Z2798 114)⟩,⟨⟨Z486,Z3950,Z486,Z486⟩,Z1196,(R u101 Z1995 101),(R Z3129 u63 63)⟩,⟨⟨(R Z642 u5 5),Z4054,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u85 Z1475 85),Z2252,Z3437⟩⟩,⟨⟨⟨Z87,Z3668,Z87,Z87⟩,(R u21 (R u1 Z847 1) 21),(R (R Z1654 u92 92) u128 128),Z2616⟩,⟨⟨(R Z326 u5 5),Z3876,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1062 85),Z1851,(R u64 Z2870 64)⟩,⟨⟨Z506,Z3974,Z506,Z506⟩,Z1235,(R u112 Z2052 112),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z687,(R Z4075 u120 120),Z687,Z687⟩,Z1513,Z2276,Z3495⟩⟩,⟨⟨⟨Z141,Z3735,Z141,Z141⟩,(R u114 Z929 114),Z1727,Z2654⟩,⟨⟨Z403,Z3911,Z403,Z403⟩,(R u85 Z1108 85),(R u37 Z1885 37),(R u57 Z2927 57)⟩,⟨⟨Z551,Z4011,Z551,Z551⟩,(R Z1309 u28 28),Z2117,Z3317⟩,⟨⟨Z724,Z4098,Z724,Z724⟩,Z1539,Z2347,Z3524⟩⟩,⟨⟨⟨Z175,Z3774,Z175,Z175⟩,Z970,Z1771,(R u114 Z2689 114)⟩,⟨⟨Z459,Z3930,Z459,Z459⟩,(R u85 Z1158 85),(R u101 Z1934 101),(R u57 Z3001 57)⟩,⟨⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z4034,(R (R (R Z590 u11 11) u28 28) u44 44),(R (R (R Z590 u11 11) u28 28) u44 44)⟩,(R (R Z1365 u11 11) u28 28),Z2170,Z3375⟩,⟨⟨Z779,Z4121,Z779,Z779⟩,Z1558,(R u127 (R u112 Z2418 112) 127),Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3612,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z788,(R Z4129 u120 120),Z788,Z788⟩,Z1580,(R u127 Z2428 127)⟩,⟨⟨Z180,Z3792,Z180,Z180⟩,Z982,Z1785,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z469,Z3937,Z469,Z469⟩,(R u85 Z1169 85),(R Z1957 u110 110),(R u57 Z3015 57)⟩,⟨⟨Z602,Z4039,Z602,Z602⟩,(R (R Z1389 u92 92) u123 123),(R (R Z2194 u11 11) u44 44),Z3403⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z815,Z4165,Z815,Z815⟩,Z1600,(R u114 Z2583 114)⟩,⟨⟨Z287,Z3862,Z287,Z287⟩,Z1038,Z1819,Z2813⟩,⟨⟨Z495,Z3958,Z495,Z495⟩,Z1202,Z2009,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z651,(R Z4061 u120 120),Z651,Z651⟩,(R u85 Z1490 85),Z2257,Z3452⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z906 u50 50),Z1659,Z2627⟩,⟨⟨Z335,Z3896,Z335,Z335⟩,(R u21 Z1078 21),Z1864,(R u57 Z2914 57)⟩,⟨⟨Z511,Z3981,Z511,Z511⟩,(R u57 Z1251 57),(R u57 Z2070 57),(R u127 Z3257 127)⟩,⟨⟨Z697,Z4081,Z697,Z697⟩,Z1520,(R u37 Z2290 37),Z3505⟩⟩,⟨⟨⟨Z156,Z3752,Z156,Z156⟩,Z944,(R u114 Z1750 114),Z2665⟩,⟨⟨(R Z429 u11 11),Z3918,(R Z429 u11 11),(R Z429 u11 11)⟩,Z1128,(R u101 Z1894 101),(R u121 Z2941 121)⟩,⟨⟨Z558,Z4020,Z558,Z558⟩,(R Z1314 u28 28),(R Z2141 u44 44),Z3323⟩,⟨⟨(R Z747 u11 11),Z4107,(R Z747 u11 11),(R Z747 u11 11)⟩,Z1544,Z2395,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z801 u48 48),Z4149,(R Z801 u48 48),(R Z801 u48 48)⟩,Z1585,(R (R u112 (R Z2482 u110 110) 112) u128 128)⟩,⟨⟨Z184,Z3822,Z184,Z184⟩,Z989,Z1798,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z473,Z3943,Z473,Z473⟩,Z1182,(R u37 Z1972 37),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R Z616 u92 92),(R Z4046 u120 120),(R Z616 u92 92),(R Z616 u92 92)⟩,(R Z1393 u123 123),(R Z2217 u123 123),Z3412⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3656,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u112 Z819 112),(R u64 Z1626 64),(R (R u114 Z2591 114) u122 122)⟩,⟨⟨Z292,Z3868,Z292,Z292⟩,(R u21 Z1044 21),Z1834,(R u127 Z2850 127)⟩,⟨⟨Z499,Z3965,Z499,Z499⟩,Z1216,Z2030,Z3168⟩,⟨⟨(R Z666 u69 69),Z4066,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1501,(R u112 Z2261 112),Z3467⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3715,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u114 Z922 114),(R u37 (R u1 Z1678 1) 37),(R Z2642 u123 123)⟩,⟨⟨Z353,Z3901,Z353,Z353⟩,(R u21 Z1083 21),Z1868,(R u57 Z2919 57)⟩,⟨⟨Z543,Z3990,Z543,Z543⟩,(R u121 Z1271 121),(R u121 Z2093 121),(R (R u127 (R Z3262 u123 123) 127) u128 128)⟩,⟨⟨Z708,Z4089,Z708,Z708⟩,Z1529,(R u101 Z2317 101),Z3512⟩⟩,⟨⟨⟨Z160,Z3756,Z160,Z160⟩,Z956,(R u114 Z1755 114),(R u114 Z2676 114)⟩,⟨⟨(R u65 Z441 65),Z3923,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1133 21),Z1905,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z564,Z4024,Z564,Z564⟩,(R (R Z1338 u92 92) u122 122),Z2152,Z3335⟩,⟨⟨Z767,Z4111,Z767,Z767⟩,Z1548,(R u127 (R u112 Z2411 112) 127),Z3568⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3632,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u112 Z807 112),(R Z4154 u120 120),(R u112 Z807 112),(R u112 Z807 112)⟩,(R u127 Z1589 127),(R (R u112 Z2486 112) u128 128)⟩,⟨⟨Z190,Z3830,Z190,Z190⟩,(R Z1010 u28 28),Z1808,(R Z2776 u50 50)⟩,⟨⟨Z478,Z3947,Z478,Z478⟩,Z1193,(R u101 Z1986 101),(R u57 Z3111 57)⟩,⟨⟨Z621,Z4051,Z621,Z621⟩,(R u21 Z1461 21),(R Z2222 u123 123),Z3432⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3663,(R u65 Z69 65),(R u65 Z69 65)⟩,Z824,Z1640,Z2604⟩,⟨⟨(R Z298 u69 69),Z3873,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1057 21),(R Z1843 u44 44),(R u64 Z2861 64)⟩,⟨⟨Z503,Z3969,Z503,Z503⟩,(R Z1231 u120 120),(R u112 Z2046 112),Z3183⟩,⟨⟨Z671,Z4072,Z671,Z671⟩,Z1510,(R u112 Z2267 112),Z3489⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,(R u65 Z129 65),(R u65 Z129 65)⟩,Z926,(R u101 (R u65 Z1704 65) 101),Z2647⟩,⟨⟨Z379,Z3906,Z379,Z379⟩,(R u85 Z1104 85),(R u37 Z1875 37),(R u57 Z2924 57)⟩,⟨⟨Z547,Z4003,Z547,Z547⟩,(R Z1282 u81 81),(R u121 Z2106 121),(R u64 Z3279 64)⟩,⟨⟨(R Z720 u110 110),(R Z4095 u120 120),(R Z720 u110 110),(R Z720 u110 110)⟩,Z1536,Z2335,Z3519⟩⟩,⟨⟨⟨Z172,Z3767,Z172,Z172⟩,Z967,Z1760,Z2683⟩,⟨⟨(R u65 Z449 65),Z3927,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1154,(R u37 Z1911 37),(R u57 Z2952 57)⟩,⟨⟨(R (R Z587 u11 11) u44 44),(R Z4030 u120 120),(R (R Z587 u11 11) u44 44),(R (R Z587 u11 11) u44 44)⟩,(R (R Z1362 u11 11) u28 28),(R Z2167 u122 122),Z3351⟩,⟨⟨Z776,Z4118,Z776,Z776⟩,Z1552,(R u112 Z2415 112),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3642,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z811,Z4158,Z811,Z811⟩,Z1596,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨(R Z270 u5 5),Z3854,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1015 u28 28),Z1814,Z2799⟩,⟨⟨Z488,Z3951,Z488,Z488⟩,Z1197,(R u101 Z1996 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z645,Z4055,Z645,Z645⟩,(R u85 Z1481 85),Z2253,Z3439⟩⟩,⟨⟨⟨Z88,Z3670,Z88,Z88⟩,(R u21 (R u1 Z849 1) 21),(R (R Z1655 u92 92) u128 128),Z2618⟩,⟨⟨Z331,Z3879,Z331,Z331⟩,(R u85 Z1066 85),Z1854,(R u64 Z2873 64)⟩,⟨⟨Z507,Z3975,Z507,Z507⟩,(R u57 Z1239 57),(R u112 Z2055 112),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨Z692,Z4076,Z692,Z692⟩,Z1514,(R u37 Z2278 37),Z3496⟩⟩,⟨⟨⟨Z149,Z3742,Z149,Z149⟩,(R Z930 u81 81),Z1730,Z2655⟩,⟨⟨Z404,Z3912,Z404,Z404⟩,(R u85 Z1109 85),(R u37 (R Z1888 u5 5) 37),(R u57 Z2928 57)⟩,⟨⟨Z554,Z4013,Z554,Z554⟩,(R Z1310 u28 28),Z2135,Z3318⟩,⟨⟨Z727,Z4099,Z727,Z727⟩,Z1540,Z2348,Z3528⟩⟩,⟨⟨⟨Z176,Z3784,Z176,Z176⟩,Z971,Z1773,Z2693⟩,⟨⟨Z460,Z3933,Z460,Z460⟩,(R u85 Z1159 85),(R u101 Z1935 101),(R u57 Z3002 57)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4035,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R (R Z1366 u11 11) u28 28),Z2187,Z3384⟩,⟨⟨Z780,Z4122,Z780,Z780⟩,Z1559,(R u127 Z2420 127),Z3598⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
