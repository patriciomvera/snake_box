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
private def s2613616 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 57349) (lf 57349)) (lf 12148088997) (lf 14295867589) (lf 16712016041)) (node (node (lf 110512261111941) (lf 138549069316126) (lf 110512261111941) (lf 110512261111941)) (lf 11879686309) (lf 14027432133) (lf 7852433461)) (node (node (lf 46731190509573) (lf 138551351017536) (lf 46731190509573) (lf 46731190509573)) (lf 11363716799950764785684) (lf 1540282755446358086) (lf 3490073)) (node (lf 120409073901723) (lf 103915996946589) (lf 1827035) (lf 3342663))) (node (node (node (lf 4630683653) (lf 138548129792016) (lf 4630683653) (lf 4630683653)) (lf 88859811084653856798556166) (lf 127008023060679) (lf 16980484301)) (node (node (lf 112711552835717) (lf 100066832859176) (lf 112711552835717) (lf 112711552835717)) (lf 91277957943850287122137102) (lf 14966989007) (lf 13946297033705294348346)) (node (node (lf 6641530511650192507012) (lf 16912449603) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11437512784544503578662) (lf 16711885015) (lf 3309863)) (node (lf 52231030448159) (lf 106115691405471) (lf 1712289) (lf 3490133))) (node (node (node (lf 9597689991) (lf 10201464856) (lf 9597689991) (lf 9597689991)) (lf 57727112241161) (lf 12101532526851584983048) (lf 7584210993)) (node (node (lf 82209907429036952849072140) (lf 13087703092) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35737416605737) (lf 14027432137) (lf 15973728446)) (node (node (lf 118209782145171) (lf 138552693194836) (lf 118209782145171) (lf 118209782145171)) (lf 12819325107) (lf 8255168603) (lf 3277107)) (node (lf 35736342749209) (lf 1581121) (lf 108203214782563847118798918) (lf 3228003))) (node (node (node (lf 22541666230281) (lf 15771861020) (lf 22541666230281) (lf 22541666230281)) (lf 876603) (lf 876635) (lf 811091)) (node (node (lf 14161207443) (lf 126456051843126) (lf 14161207443) (lf 14161207443)) (lf 3691421747) (lf 14698569875) (lf 3514795)) (node (node (lf 88520954929301) (lf 16912449643) (lf 88520954929301) (lf 88520954929301)) (lf 68723570810925) (lf 1745101) (lf 3277119)) (node (lf 12953329817) (lf 581699) (lf 62129454243913) (lf 3391859)))) (node (node (node (node (lf 1106053) (lf 9663963152) (lf 1106053) (lf 1106053)) (lf 11611185285) (lf 1630279) (lf 893035)) (node (node (lf 110512261243017) (lf 12885426211) (lf 110512261243017) (lf 110512261243017)) (lf 12684992677) (lf 1679557) (lf 7986798679)) (node (node (lf 86321931657363) (lf 14228676692) (lf 86321931657363) (lf 86321931657363)) (lf 103915996881045) (lf 12618104422856248672326) (lf 3391773)) (node (lf 981886983952621714) (lf 9298023808194401697948) (lf 1827023) (lf 3490121))) (node (node (node (lf 11074084997) (lf 92369177608216) (lf 11074084997) (lf 11074084997)) (lf 127005338443943) (lf 118211393151111) (lf 1957999)) (node (node (lf 43432789811215) (lf 109962437656616) (lf 43432789811215) (lf 43432789811215)) (lf 16040468655) (lf 16040714439) (lf 2056379)) (node (node (lf 7822230220957885309060) (lf 126457259802696) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 104465887019158) (lf 136903762043033) (lf 3457321)) (node (lf 88521357615255) (lf 12953575607) (lf 1892579) (lf 3473751))) (node (node (node (lf 11208351879) (lf 10469269532) (lf 11208351879) (lf 11208351879)) (lf 10920940888539839889416) (lf 110514274869385) (lf 7583965233)) (node (node (lf 7674566190327676371080) (lf 126455917625396) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446953) (lf 941365585509941392) (lf 8389533761)) (node (node (lf 118209782145159) (lf 14362214486) (lf 118209782145159) (lf 118209782145159)) (lf 16845856923) (lf 1794259) (lf 3424565)) (node (lf 88521357631633) (lf 106115691421873) (lf 108203214782563297027211302) (lf 3408231))) (node (node (node (lf 79791760533807327459983364) (lf 92369580261406) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1925293) (lf 1794253) (lf 2056419)) (node (node (lf 15944596496403) (lf 136351656640566) (lf 15944596496403) (lf 15944596496403)) (lf 3691405331) (lf 1531270608053633044) (lf 3244301)) (node (node (lf 972865490711134356) (lf 138555109113976) (lf 972865490711134356) (lf 972865490711134356)) (lf 95509714830349899919687708) (lf 1679517) (lf 3408193)) (node (lf 319523) (lf 1630403) (lf 57731273269289) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 105562780467216) (lf 1597575) (lf 1597575)) (lf 30239724216359) (lf 47833655336967) (lf 1941739)) (node (node (lf 15944059559941) (lf 14227767331) (lf 15944059559941) (lf 15944059559941)) (lf 8707709976289488437388) (lf 15906480269) (lf 1693419988264583272)) (node (node (lf 117110136283283) (lf 15436636262) (lf 117110136283283) (lf 117110136283283)) (lf 846776247694688404) (lf 972895731106496662) (lf 3211553)) (node (lf 10478020867438799962124) (lf 1564735) (lf 14967038159) (lf 3244363))) (node (node (node (lf 11074183301) (lf 10201096216) (lf 11074183301) (lf 11074183301)) (lf 100617059360903) (lf 8486466154191170060422) (lf 13503516619794991923246)) (node (node (lf 96217938927759) (lf 11275165736) (lf 96217938927759) (lf 96217938927759)) (lf 12819226767) (lf 8781650092566125265038) (lf 14020088513050675347516)) (node (node (lf 87421443301511) (lf 136352864600136) (lf 87421443301511) (lf 87421443301511)) (lf 4228358203) (lf 136903762026697) (lf 3195179)) (node (lf 8191210140627843104910) (lf 105015911309471) (lf 15637979301) (lf 3391835))) (node (node (node (lf 13356032135) (lf 105563585773596) (lf 13356032135) (lf 13356032135)) (lf 1044931881915957412) (lf 8560226109437932765320) (lf 958547)) (node (node (lf 1204243) (lf 136351522422836) (lf 1204243) (lf 1204243)) (lf 106114751783081) (lf 5704933395) (lf 3195139)) (node (node (lf 7896026205551422750854) (lf 15772467302) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35738222026781) (lf 14967070875) (lf 3359031)) (node (lf 106113677910161) (lf 869299194305052832) (lf 131407143297191) (lf 3244397))) (node (node (node (lf 92919001325703) (lf 13087522846) (lf 92919001325703) (lf 92919001325703)) (lf 1417261) (lf 1925327) (lf 1859763)) (node (node (lf 46731190509587) (lf 109964048269376) (lf 46731190509587) (lf 46731190509587)) (lf 12148170899) (lf 1531287650685190164) (lf 3358995)) (node (lf 17044376608787) (lf 103916399665309) (lf 16980287645) (lf 3547567)) (node (lf 29140078370853) (lf 46734412161093) (lf 66527500509225) (lf 3187075)))) (node (node (node (node (lf 1409359877) (lf 117657408552976) (lf 1409359877) (lf 1409359877)) (lf 56627600613383) (lf 98531217785703672605851654) (lf 1941613)) (node (node (lf 86321394720901) (lf 917539) (lf 86321394720901) (lf 86321394720901)) (lf 7449485359) (lf 7449862223) (lf 16712007896)) (node (node (lf 117110136316053) (lf 917571) (lf 117110136316053) (lf 117110136316053)) (lf 11437512784544503578662) (lf 119311441764553) (lf 3260709)) (node (lf 10537312397) (lf 34638576148511) (lf 1826977) (lf 3375445))) (node (node (node (lf 1105927) (lf 117657945423896) (lf 1105927) (lf 1105927)) (lf 1035923583082487942) (lf 57729259987013) (lf 16040714415)) (node (node (lf 927837191354310790) (lf 138549740404776) (lf 927837191354310790) (lf 927837191354310790)) (lf 1450033) (lf 62127843385361) (lf 16846282943)) (node (node (lf 118207768879239) (lf 14227955796) (lf 118207768879239) (lf 118207768879239)) (lf 8254906427) (lf 14564270233) (lf 3326251)) (node (lf 18144022470681) (lf 12819292335) (lf 129757540286628) (lf 3342687))) (node (node (node (lf 22541666164743) (lf 116558702215196) (lf 22541666164743) (lf 22541666164743)) (lf 385069) (lf 647245) (lf 974899)) (node (node (lf 10403094675) (lf 13087719478) (lf 10403094675) (lf 10403094675)) (lf 106114751733905) (lf 14698586323) (lf 3293443)) (node (node (lf 153933775577108) (lf 917611) (lf 153933775577108) (lf 153933775577108)) (lf 35738221977645) (lf 2072795) (lf 3522871)) (node (lf 106113677893777) (lf 106115624206496) (lf 1071984270166769830) (lf 3342703))) (node (node (node (lf 92918464454789) (lf 126454441230366) (lf 92918464454789) (lf 92918464454789)) (lf 3020201997) (lf 1679437) (lf 8121131093)) (node (node (lf 46731190542357) (lf 12885778496) (lf 46731190542357) (lf 46731190542357)) (lf 1482805) (lf 972894631594852500) (lf 3375385)) (node (lf 10404369013426501156891) (lf 139101174472885) (lf 52232909938719) (lf 3162439)) (node (lf 99517413531813) (lf 13758963909) (lf 136904835915977) (lf 3342715))))) (node (node (node (node (node (lf 548869) (lf 3539325) (lf 548869) (lf 548869)) (lf 11342749829) (lf 13758931077) (lf 15638012073)) (node (node (lf 92919001391241) (lf 11274616867) (lf 92919001391241) (lf 92919001391241)) (lf 12685025453) (lf 1712333) (lf 8121147495)) (node (node (lf 46732801187861) (lf 13422362691) (lf 46732801187861) (lf 46732801187861)) (lf 11363716796102272647188) (lf 1540295950055694418) (lf 3522841)) (node (lf 981871590655615122) (lf 139100905971885) (lf 14967038159) (lf 3375433))) (node (node (node (lf 4630814725) (lf 85772107743256) (lf 4630814725) (lf 4630814725)) (lf 88859811120685952352403462) (lf 118210990497927) (lf 16980484269)) (node (node (lf 918828892453707908) (lf 105564391079976) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702695) (lf 16040730831) (lf 2072827)) (node (node (lf 7822122132367603810436) (lf 16913031292) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 105015642841239) (lf 14564384921) (lf 3326247)) (node (lf 52231030431771) (lf 12953575611) (lf 122060287901856) (lf 3539285))) (node (node (node (lf 10134560903) (lf 136349643374616) (lf 10134560903) (lf 10134560903)) (lf 26940786647049) (lf 12101532530700077023240) (lf 7584194665)) (node (node (lf 82209907429036952849072136) (lf 109963242962996) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 26941055115281) (lf 114912724066449) (lf 137454927200446)) (node (node (lf 100615985488007) (lf 126458199326806) (lf 100615985488007) (lf 100615985488007)) (lf 12819325083) (lf 6376087579) (lf 3309875)) (node (lf 18143888220177) (lf 35738356260897) (lf 108203214782563847118798886) (lf 3309923))) (node (node (node (lf 40133852274697) (lf 10469900316) (lf 40133852274697) (lf 40133852274697)) (lf 10994736881380318609442) (lf 12175328519692063703106) (lf 811059)) (node (node (lf 14161240211) (lf 12214689846) (lf 14161240211) (lf 14161240211)) (lf 3959857203) (lf 8043744303020015894674) (lf 3547567)) (node (node (lf 119307280507029) (lf 16913358972) (lf 119307280507029) (lf 119307280507029)) (lf 68723570810909) (lf 2072789) (lf 3326271)) (node (lf 12953329809) (lf 680003) (lf 62129454243881) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 92368640737296) (lf 1204357) (lf 1204357)) (lf 12148056197) (lf 47834058006599) (lf 909419)) (node (node (lf 6198790635083801870468) (lf 548899) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906218149) (lf 15906480325) (lf 7986798647)) (node (node (lf 99516071190675) (lf 14362001475) (lf 99516071190675) (lf 99516071190675)) (lf 103366241173668) (lf 118211661586583) (lf 3490077)) (node (lf 1286173) (lf 9298023808194401632412) (lf 14966972575) (lf 3539273))) (node (node (node (lf 13221568645) (lf 98966247473176) (lf 13221568645) (lf 13221568645)) (lf 100616656707719) (lf 127008023044231) (lf 62129856897103)) (node (node (lf 9961593105864873598982) (lf 116559507521576) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12819226791) (lf 13893165199) (lf 2072701)) (node (node (lf 87421443301523) (lf 13422649416) (lf 87421443301523) (lf 87421443301523)) (lf 100617260679318) (lf 14564368585) (lf 3506473)) (node (lf 105014166282391) (lf 106115691307167) (lf 15906660517) (lf 3490135))) (node (node (node (lf 13355835527) (lf 92369446043676) (lf 13355835527) (lf 13355835527)) (lf 10920940892388331929608) (lf 128106595147913) (lf 111225344864161882050265136)) (node (node (lf 7674638256168252850316) (lf 12080472116) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62125695639569) (lf 1728595) (lf 8121098305)) (node (node (lf 6715326495144419672198) (lf 136353804124246) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9224227824150620029082) (lf 2056411) (lf 3473717)) (node (lf 106113677910173) (lf 106115691421857) (lf 131407277777095) (lf 3457383))) (node (node (node (lf 84122371432583) (lf 98966650126366) (lf 84122371432583) (lf 84122371432583)) (lf 1532079) (lf 1925325) (lf 2056403)) (node (node (lf 29138736029715) (lf 138550679928886) (lf 29138736029715) (lf 29138736029715)) (lf 92484965266054652776169490) (lf 1531287650685304852) (lf 3211535)) (node (lf 972861642219094152) (lf 106115557187765) (lf 2072733) (lf 3440961)) (node (lf 417827) (lf 1728707) (lf 66528037642313) (lf 3473785)))) (node (node (node (node (lf 1597587) (lf 13087408144) (lf 1597587) (lf 1597587)) (lf 56628003282983) (lf 56629748359175) (lf 1958123)) (node (node (lf 24740957921293) (lf 14362001443) (lf 24740957921293) (lf 24740957921293)) (lf 1433647) (lf 1695823) (lf 16712007896)) (node (node (lf 99516339658901) (lf 876611) (lf 99516339658901) (lf 99516339658901)) (lf 103366241058964) (lf 999917878962077846) (lf 3178789)) (node (lf 10478020865789331144716) (lf 35738356244535) (lf 14967038111) (lf 3293515))) (node (node (node (lf 13221666949) (lf 13087473688) (lf 13221666949) (lf 13221666949)) (lf 127005875364007) (lf 8486466157489704943750) (lf 16040911055)) (node (node (lf 113810124972175) (lf 15771959336) (lf 113810124972175) (lf 113810124972175)) (lf 16040583343) (lf 1712209) (lf 139105067180221)) (node (node (lf 100615985504407) (lf 138551887888456) (lf 100615985504407) (lf 100615985504407)) (lf 4094124083) (lf 119311307448473) (lf 3244331)) (node (lf 8191210140627843072142) (lf 12819325111) (lf 129757943185604) (lf 3211615))) (node (node (node (lf 7305658333200028598407) (lf 10469531676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1044928033423917192) (lf 8560262138234951729288) (lf 958515)) (node (node (lf 3422724115) (lf 138550545711156) (lf 3422724115) (lf 3422724115)) (lf 106114751783057) (lf 6107619411) (lf 3227907)) (node (node (lf 1253401) (lf 15435956326) (lf 1253401) (lf 1253401)) (lf 33539064504349) (lf 14698569883) (lf 3408183)) (node (lf 12953329823) (lf 106115624304816) (lf 1071984270166999238) (lf 3211631))) (node (node (node (lf 110511187370119) (lf 109961766567966) (lf 110511187370119) (lf 110511187370119)) (lf 3288703013) (lf 1794243) (lf 1728691)) (node (node (lf 46732801122323) (lf 116561118134336) (lf 46732801122323) (lf 46732801122323)) (lf 12550856883) (lf 14295916693) (lf 3522835)) (node (lf 32437673631771) (lf 139100906021045) (lf 16980222109) (lf 3178821)) (node (lf 29139809902597) (lf 46734143692805) (lf 16712016103) (lf 3219847)))) (node (node (node (node (lf 4630585349) (lf 126453501706256) (lf 4630585349) (lf 4630585349)) (lf 56628540203047) (lf 118211393167559) (lf 68727060930637)) (node (node (lf 95117487743109) (lf 16643981347) (lf 95117487743109) (lf 95117487743109)) (lf 4228243495) (lf 6375989263) (lf 2056315)) (node (node (lf 99516339626117) (lf 1597552) (lf 99516339626117) (lf 99516339626117)) (lf 1396180759832092722) (lf 136903762043093) (lf 3309861)) (node (lf 6936696433977169445004) (lf 34638307647519) (lf 14967054497) (lf 3391829))) (node (node (node (lf 2617319431) (lf 126454038577176) (lf 2617319431) (lf 2617319431)) (lf 1035927981531652230) (lf 40136939708425) (lf 1076488969238724782)) (node (node (lf 1187857) (lf 100067638165556) (lf 1187857) (lf 1187857)) (lf 35737416622121) (lf 14027448521) (lf 16779165918)) (node (node (lf 118209782161559) (lf 15772319828) (lf 118209782161559) (lf 118209782161559)) (lf 12819341499) (lf 16711884953) (lf 3391789)) (node (lf 18144022470673) (lf 12819292319) (lf 129757942939812) (lf 3514795))) (node (node (node (lf 40133852209159) (lf 117658213859356) (lf 40133852209159) (lf 40133852209159)) (lf 483373) (lf 745549) (lf 1007715)) (node (node (lf 12013707411) (lf 109963377180726) (lf 12013707411) (lf 12013707411)) (lf 864788446912544936) (lf 14295916691) (lf 3326211)) (node (node (lf 153933305774088) (lf 1925232) (lf 153933305774088) (lf 153933305774088)) (lf 35738221977629) (lf 1794205) (lf 3178813)) (node (lf 12953329821) (lf 106115489988768) (lf 1071983720075411622) (lf 3457393))) (node (node (node (lf 110510650499205) (lf 10604077086) (lf 110510650499205) (lf 110510650499205)) (lf 7315234853) (lf 5436448837) (lf 8121131061)) (node (node (lf 29138736029701) (lf 15772155968) (lf 29138736029701) (lf 29138736029701)) (lf 33538661720085) (lf 1761367) (lf 3408153)) (node (lf 87421711769747) (lf 106115557073053) (lf 52232641437727) (lf 3211591)) (node (lf 95119098552453) (lf 14295834821) (lf 136904835915945) (lf 3375485))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (lf 99517413499013) (lf 14295801989) (lf 136904835670185)) (node (node (lf 110511187435657) (lf 12080021539) (lf 110511187435657) (lf 110511187435657)) (lf 11879686285) (lf 15906513101) (lf 8121147479)) (node (node (lf 46732801122309) (lf 13423370312) (lf 46732801122309) (lf 46732801122309)) (lf 93091568025196665124454420) (lf 1540295949585891398) (lf 3293467)) (node (lf 981886983952629915) (lf 139100905971869) (lf 1827031) (lf 3408201))) (node (node (node (lf 9463472261) (lf 86871619387416) (lf 9463472261) (lf 9463472261)) (lf 100617059377319) (lf 127007083520135) (lf 15906480301)) (node (node (lf 17043571204103) (lf 11274838056) (lf 17043571204103) (lf 17043571204103)) (lf 12819243183) (lf 14027448463) (lf 16980599003)) (node (node (lf 7822230220957885309074) (lf 116561655005256) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 105015642742935) (lf 136903762043081) (lf 3375401)) (node (lf 52231030431759) (lf 106115691372719) (lf 1859683) (lf 3359063))) (node (node (node (lf 11208302727) (lf 138548666662936) (lf 11208302727) (lf 11208302727)) (lf 10920688686960707141640) (lf 12101532530700077006856) (lf 7584194641)) (node (node (lf 82209907429036952849055752) (lf 116560312827956) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62125695672361) (lf 14027432081) (lf 8389599345)) (node (node (lf 118208171532423) (lf 14362173526) (lf 118208171532423) (lf 118208171532423)) (lf 16845889723) (lf 12765696389844703002650) (lf 3375413)) (node (lf 35736342732825) (lf 4362592317) (lf 108203214755541699262988326) (lf 3342691))) (node (node (node (lf 40134926016521) (lf 136349911810076) (lf 40134926016521) (lf 40134926016521)) (lf 1433773) (lf 1695949) (lf 679987)) (node (node (lf 7748434236364146507923) (lf 15772074038) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3557187603) (lf 1744981) (lf 3383707)) (node (node (lf 88520954912905) (lf 16643981424) (lf 88520954912905) (lf 88520954912905)) (lf 68723570745373) (lf 1745053) (lf 3350935)) (node (lf 7084274890716363292816) (lf 811075) (lf 66527500755017) (lf 3375481)))) (node (node (node (node (lf 1597573) (lf 98965710602256) (lf 1597573) (lf 1597573)) (lf 810742502202318980) (lf 56630151028807) (lf 876643)) (node (node (lf 7379382255801213173892) (lf 1597475) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906349229) (lf 1941709) (lf 7986667575)) (node (node (lf 117108257235091) (lf 14362894422) (lf 117108257235091) (lf 117108257235091)) (lf 103366241173652) (lf 999917878962176198) (lf 3522845)) (node (lf 33537051025429) (lf 9298010295745849426076) (lf 1826975) (lf 3162443))) (node (node (node (lf 10000375941) (lf 100065759117336) (lf 10000375941) (lf 10000375941)) (lf 127005875314855) (lf 7896134315035445444742) (lf 62129856897071)) (node (node (lf 87420906365063) (lf 117659019165736) (lf 87420906365063) (lf 87420906365063)) (lf 11745419407) (lf 16040845519) (lf 8389615677)) (node (node (lf 100615582834835) (lf 15772221512) (lf 100615582834835) (lf 100615582834835)) (lf 104465886920854) (lf 16711885013) (lf 3522857)) (node (lf 8191075032088930599054) (lf 12953575599) (lf 15906709701) (lf 3539287))) (node (node (node (lf 11208417415) (lf 98966515908636) (lf 11208417415) (lf 11208417415)) (lf 10920940892388331913224) (lf 8560262142083443769540) (lf 974965)) (node (node (lf 7674638256168252850312) (lf 15772057652) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446929) (lf 5839167571) (lf 3162371)) (node (node (lf 7895918115861830975622) (lf 138552827412566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1548349) (lf 1794203) (lf 3506485)) (node (lf 106113677910169) (lf 106115691323553) (lf 131407277777063) (lf 3506535))) (node (node (node (lf 92918464454791) (lf 100066161770526) (lf 92918464454791) (lf 92918464454791)) (lf 1925295) (lf 1695939) (lf 2056371)) (node (node (lf 46730922074131) (lf 12885450816) (lf 46730922074131) (lf 46730922074131)) (lf 12282405043) (lf 12544308434414017740820) (lf 3457297)) (node (lf 972865490711134344) (lf 106115557187741) (lf 16980287693) (lf 3506497)) (node (lf 811043) (lf 1859779) (lf 66528037642281) (lf 3506553)))) (node (node (node (node (lf 106662426886276) (lf 109960827043856) (lf 106662426886276) (lf 106662426886276)) (lf 30239321546759) (lf 56630687948871) (lf 1925347)) (node (node (lf 42333143965709) (lf 15435874339) (lf 42333143965709) (lf 42333143965709)) (lf 3288719399) (lf 6376005711) (lf 2040040)) (node (node (lf 99516071190661) (lf 1925187) (lf 99516071190661) (lf 99516071190661)) (lf 1499191) (lf 999917328870719638) (lf 3195173)) (node (lf 10478020867438799912972) (lf 35738356211759) (lf 14966972575) (lf 3342667))) (node (node (node (lf 13221798021) (lf 109961363914776) (lf 13221798021) (lf 13221798021)) (lf 127005875298439) (lf 1646665) (lf 16040911023)) (node (node (lf 113810124955783) (lf 11275206696) (lf 113810124955783) (lf 113810124955783)) (lf 16040452239) (lf 62127843434569) (lf 16980484285)) (node (node (lf 118208171548823) (lf 117661971955796) (lf 118208171548823) (lf 118208171548823)) (lf 8254890043) (lf 136903762026649) (lf 3260715)) (node (lf 8191210140077751713934) (lf 12819325087) (lf 129757943185572) (lf 3277151))) (node (node (node (lf 1122313) (lf 13087506460) (lf 1122313) (lf 1122313)) (lf 1044931881915957384) (lf 8560262142083443769480) (lf 1007735)) (node (node (lf 10109185075051814354963) (lf 105565330604086) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 106114751766697) (lf 5839151123) (lf 3252619)) (node (node (lf 1261025489527668744) (lf 136354877866086) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 68723570860085) (lf 16846119067) (lf 3473719)) (node (lf 106113677893785) (lf 106115624304800) (lf 1071984270166999206) (lf 3244399))) (node (node (node (lf 110512261111943) (lf 116558836432926) (lf 110512261111943) (lf 110512261111943)) (lf 7315267629) (lf 1925339) (lf 137454121795762)) (node (node (lf 15944596496389) (lf 117660629778496) (lf 15944596496389) (lf 15944596496389)) (lf 12282388627) (lf 117112149942421) (lf 3178773)) (node (lf 50029859676187) (lf 106115557138605) (lf 1135026967093543068) (lf 3293509)) (node (lf 10773096719422698307588) (lf 46734412128261) (lf 15638257865) (lf 3277179)))) (node (node (node (node (lf 4630618117) (lf 9664593936) (lf 4630618117) (lf 4630618117)) (lf 56628540137479) (lf 127007486189767) (lf 68727060930605)) (node (node (lf 95118293082253) (lf 16912449571) (lf 95118293082253) (lf 95118293082253)) (lf 7449468967) (lf 100949364644900102929432590) (lf 8389615707)) (node (node (lf 117110136348821) (lf 16643981379) (lf 117110136348821) (lf 117110136348821)) (lf 1396180759362289702) (lf 119311441764505) (lf 3326245)) (node (lf 1302559) (lf 11732417495893935505438) (lf 1777873) (lf 3424597))) (node (node (node (lf 4764803079) (lf 10201423896) (lf 4764803079) (lf 4764803079)) (lf 1384489) (lf 57729259986953) (lf 7584211053)) (node (node (lf 26940249612297) (lf 105565196386356) (lf 26940249612297) (lf 26940249612297)) (lf 26941189333009) (lf 114912858284177) (lf 16779165886)) (node (node (lf 100615985488019) (lf 14227996756) (lf 100615985488019) (lf 100615985488019)) (lf 12685107355) (lf 9150562459341049888920) (lf 3522863)) (node (lf 35736342749213) (lf 12819226783) (lf 1892455) (lf 3162467))) (node (node (node (lf 22541666164741) (lf 126454307012636) (lf 22541666164741) (lf 22541666164741)) (lf 876589) (lf 745551) (lf 1007699)) (node (node (lf 14161191059) (lf 116560447045686) (lf 14161191059) (lf 14161191059)) (lf 797232803100295312) (lf 14698602707) (lf 3350935)) (node (node (lf 153933775577096) (lf 16643981419) (lf 153933775577096) (lf 153933775577096)) (lf 35738221912093) (lf 16980336853) (lf 3277117)) (node (lf 106113677861009) (lf 1597507) (lf 1908841) (lf 3482023))) (node (node (node (lf 92919001325701) (lf 10604118046) (lf 92919001325701) (lf 92919001325701)) (lf 7315234829) (lf 7315497029) (lf 8389566549)) (node (node (lf 46730922074117) (lf 12885819456) (lf 46730922074117) (lf 46730922074117)) (lf 11363464594523139899412) (lf 65427317907527) (lf 3424537)) (node (lf 102815008792731) (lf 139101174472877) (lf 1576312102422429726) (lf 3260743)) (node (lf 11611218085) (lf 117111478853765) (lf 128108608430249) (lf 3391869))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 83572547584016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12148121765) (lf 7822338331541218279556) (lf 1117020816129196200)) (node (node (lf 110512261177481) (lf 12214255651) (lf 110512261177481) (lf 110512261177481)) (lf 15906250925) (lf 14027432077) (lf 8121147447)) (node (node (lf 83417800140907063963435012) (lf 14227767363) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11363716799950764670996) (lf 1540295950055694406) (lf 3375389)) (node (lf 981886983818403986) (lf 7084401006900703232156) (lf 14967038111) (lf 3457353))) (node (node (node (lf 10000343173) (lf 10200834072) (lf 10000343173) (lf 10000343173)) (lf 96218610196615) (lf 127008023109831) (lf 1135037413930401964)) (node (node (lf 25840603766799) (lf 13087604776) (lf 25840603766799) (lf 25840603766799)) (lf 11879702671) (lf 14966972615) (lf 2056411)) (node (node (lf 7822230220957683957892) (lf 117661166649416) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 104465887019174) (lf 119311441666201) (lf 3408169)) (node (lf 10551960982613844549658) (lf 106115691372703) (lf 13060772241828601151522) (lf 3408215))) (node (node (node (lf 13355786375) (lf 86871887822876) (lf 13355786375) (lf 13355786375)) (lf 10920940892388331929636) (lf 119310502125765) (lf 7584194609)) (node (node (lf 6493974569610265067656) (lf 117659824472116) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416572945) (lf 14027399313) (lf 8389599297)) (node (node (lf 118209782210711) (lf 15772336214) (lf 118209782210711) (lf 118209782210711)) (lf 12550824091) (lf 1827035) (lf 3391797)) (node (lf 10625612834976808796176) (lf 11806208975238779502624) (lf 108203214782563847118569510) (lf 3359079))) (node (node (node (lf 40134926082057) (lf 138548935098396) (lf 40134926082057) (lf 40134926082057)) (lf 1532077) (lf 1679555) (lf 111830139851395718072385586)) (node (node (lf 1220629) (lf 12214730806) (lf 1220629) (lf 1220629)) (lf 3959873587) (lf 1531287650685304900) (lf 3178761)) (node (node (lf 720660063086346376) (lf 16912449648) (lf 720660063086346376) (lf 720660063086346376)) (lf 95507501207548606221221916) (lf 2072781) (lf 3375425)) (node (lf 303139) (lf 1614019) (lf 66527500754985) (lf 3408249)))) (node (node (node (node (lf 1204359) (lf 100065222246416) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 56630687899719) (lf 1007723)) (node (node (lf 7379454313395251101828) (lf 13422362659) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906218125) (lf 1679501) (lf 2039929)) (node (node (lf 99516339626131) (lf 15435874371) (lf 99516339626131) (lf 99516339626131)) (lf 99517749035156) (lf 999917878962176150) (lf 3522847)) (node (lf 10478020867438799962132) (lf 9298023808193998979228) (lf 14967070935) (lf 3195211))) (node (node (node (lf 11074117765) (lf 105563317338136) (lf 11074117765) (lf 11074117765)) (lf 127004935774343) (lf 8486430125394151096454) (lf 13503521126143666798638)) (node (node (lf 113809185431687) (lf 126455112319016) (lf 113809185431687) (lf 113809185431687)) (lf 16040452263) (lf 16040714383) (lf 8389500989)) (node (node (lf 118207768879251) (lf 13422690376) (lf 118207768879251) (lf 118207768879251)) (lf 855784546461073558) (lf 14564368537) (lf 3162411)) (node (lf 8191210140627843104918) (lf 12953575583) (lf 15906709669) (lf 3359067))) (node (node (node (lf 13355901063) (lf 100066027552796) (lf 13355901063) (lf 13355901063)) (lf 792726454291169416) (lf 7969930299079227113608) (lf 958563)) (node (node (lf 7674638256168252833928) (lf 12080513076) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 91882494649641645491191824) (lf 6107603027) (lf 3187075)) (node (node (lf 7896026202252887867526) (lf 15435915366) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 35738222026805) (lf 14967070931) (lf 3522869)) (node (lf 10805829785) (lf 106115557105825) (lf 128108608413863) (lf 3539303))) (node (node (node (lf 110510650499207) (lf 105563719991326) (lf 110510650499207) (lf 110510650499207)) (lf 128655344124076) (lf 1794255) (lf 1859795)) (node (node (lf 29139004465171) (lf 13087801408) (lf 29139004465171) (lf 29139004465171)) (lf 12550840499) (lf 12544308434414017740820) (lf 3522833)) (node (lf 972865490711117960) (lf 139101174472891) (lf 14295867549) (lf 3522881)) (node (lf 1351717) (lf 1613893) (lf 62129453998121) (lf 3539321)))) (node (node (node (node (lf 1089541) (lf 116557896908816) (lf 1089541) (lf 1089541)) (lf 56628540153895) (lf 56630687883271) (lf 2056427)) (node (node (lf 9887797121270329483268) (lf 1925155) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228259887) (lf 6375989319) (lf 2040024)) (node (node (lf 117108257235077) (lf 1925315) (lf 117108257235077) (lf 117108257235077)) (lf 1396149973036711974) (lf 14564384981) (lf 3227941)) (node (lf 10537361557) (lf 35738356211743) (lf 1827033) (lf 3490127))) (node (node (node (lf 7231862348606289805445) (lf 116558433779736) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 819750800968704134) (lf 44535120453701) (lf 131407143362735)) (node (node (lf 927837190414786694) (lf 136350717116456) (lf 927837190414786694) (lf 927837190414786694)) (lf 8781505959783715618958) (lf 62127843418185) (lf 139105000063164)) (node (node (lf 100615582834823) (lf 126458065109076) (lf 100615582834823) (lf 100615582834823)) (lf 4228341787) (lf 16711885001) (lf 3309867)) (node (lf 1318945) (lf 105015642808479) (lf 127558517031076) (lf 3318163))) (node (node (node (lf 40133315338247) (lf 109961632350236) (lf 40133315338247) (lf 40133315338247)) (lf 1044931881915941000) (lf 8560262142083443753096) (lf 974931)) (node (node (lf 10134659219) (lf 12214362166) (lf 10134659219) (lf 10134659219)) (lf 106114751766673) (lf 14430150867) (lf 3260675)) (node (node (lf 1261025489527668744) (lf 138553901154406) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 68723570860061) (lf 1794261) (lf 3506487)) (node (lf 10805813401) (lf 869299194305052832) (lf 1044962122311188646) (lf 3285391))) (node (node (node (lf 84122371432581) (lf 117658348077086) (lf 84122371432581) (lf 84122371432581)) (lf 4094009381) (lf 1053962173398220994) (lf 8389599349)) (node (node (lf 29139004497941) (lf 126456722931776) (lf 29139004497941) (lf 29139004497941)) (lf 12550824083) (lf 14295802005) (lf 3293461)) (node (lf 50031738740763) (lf 106115557138589) (lf 1826911) (lf 3342661)) (node (lf 10773132750418740527108) (lf 11953832472922519257092) (lf 15638257833) (lf 3309947)))) (node (node (node (node (lf 2483200005) (lf 136349106503696) (lf 2483200005) (lf 2483200005)) (lf 88858040197222780681601030) (lf 113812943986823) (lf 13429734148749316948012)) (node (node (lf 112710479126669) (lf 98967321215016) (lf 112710479126669) (lf 112710479126669)) (lf 7449600047) (lf 14027448519) (lf 8389615675)) (node (node (lf 117110136283269) (lf 16644595832) (lf 117110136283269) (lf 117110136283269)) (lf 1396180759832092710) (lf 14564384969) (lf 3211559)) (node (lf 34636831121435) (lf 106115691405495) (lf 1777825) (lf 3473749))) (node (node (node (lf 4765048839) (lf 15771828248) (lf 4765048839) (lf 4765048839)) (lf 22542605918217) (lf 57729259970569) (lf 7584211025)) (node (node (lf 82209907429028706310520840) (lf 12080144436) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 62125695688745) (lf 14027448465) (lf 16779034814)) (node (node (lf 118208171532435) (lf 136353669906516) (lf 118208171532435) (lf 118208171532435)) (lf 16845873339) (lf 1794139) (lf 3178801)) (node (lf 18144022437905) (lf 7084410014100092207262) (lf 57731273252903) (lf 3195235))) (node (node (node (lf 40133852209157) (lf 10469859356) (lf 40133852209157) (lf 40133852209157)) (lf 876591) (lf 745539) (lf 1007667)) (node (node (lf 10403111059) (lf 117659958689846) (lf 10403111059) (lf 10403111059)) (lf 1466419) (lf 14430134419) (lf 3482023)) (node (node (lf 1261025489527668744) (lf 16644923512) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 33538661785629) (lf 16980336797) (lf 3309885)) (node (lf 10805780625) (lf 565315) (lf 66528037642343) (lf 3359091))) (node (node (node (lf 110511187370117) (lf 136350046027806) (lf 110511187370117) (lf 110511187370117)) (lf 90673421238059478307602444) (lf 5167947789) (lf 8389566517)) (node (node (lf 46732801155093) (lf 136352327729216) (lf 46732801155093) (lf 46732801155093)) (lf 11363716799950764785700) (lf 12618104422856248672326) (lf 3473689)) (node (lf 120407194837147) (lf 139101174472861) (lf 14967070935) (lf 3293511)) (node (lf 99517145063557) (lf 13490495621) (lf 16712016073) (lf 3416479))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x239a350c60f0d41 0xca24b5c8e10bbe 0x1334281496d85da 0xe8c1d6826e92df) (w 0x141c32b850092e3 0x1a0407f83008a03 0xddc186450785c2 0x25d62c8850c92e7)) (q (w 0xc724bbc8050f49 0x1f2c3ab85c50cc6 0x1ea43d586df0dc2 0x103c2f482170a02) (w 0x20143a846df8d1a 0x56418d86f912f3 0x1ff24bdc0ff05c2 0xad405b47fd8ffe))) (q (q (w 0x25f633586ba816f 0x140a4bfc9770df1 0xc6a4c0c6590cca 0x1334275498385c2) (w 0x261e3468504930b 0x106c2894989899a 0xff427c498b8b06 0x3dc180498d823e)) (q (w 0x1994328835b131f 0x264e1bc86b69323 0x265648081d31101 0x9ba4cbc1cf02d9) (w 0x94a1d0c3a10756 0x14e449849998402 0x14dc41a499b8a76 0x1c224cec99b1086)))) (q (q (q (w 0x20143cc47098ffe 0x74c47f499f8f4a 0x1ffc3b449a190fe 0x268e4cf84ec8ed3) (w 0x2696266867909fe 0x1f7e37287df0ccd 0x1d22302c6050d31 0x108c02947498fd2)) (q (w 0x269e3ee87a880a7 0x25e43a249a98f96 0xcb24d6c3191357 0xeec19449af8776) (w 0x1e6e3ff879a9363 0x26ce41a85ff1085 0x175a4dac6030b65 0x1da43a349b78842))) (q (q (w 0x26c446a4769878e 0x26ee21085109373 0x23c23cec7e90f39 0x1a8c35b49bd8a72) (w 0x27062118512937f 0x27024d2c6851349 0x25e43b349c38b0a 0x271e16a826e938b)) (q (w 0xbf24e4c2e10605 0x24fa17ec3070ca6 0x1c2a183c8d10232 0x46449e46e18dc2) (w 0x1edc3c9470b919e 0x272e13184630e6e 0x273608882f10619 0x13a6274865109e1))))) (q (q (q (q (w 0x13c60e683af07b1 0x1ce613186dd0e71 0x1f9a4d6c9ad1391 0x26b24e7c7470ffe) (w 0x6ca4d6c2e10d0e 0xbd419449d1875e 0x2756140826e93a7 0x524ebc7ff0e8d)) (q (w 0x1eec3a6491f923e 0xc0c4edc7a113b3 0x277e112832c93bb 0x1e821d9c3b304dd) (w 0x78445e47a18f76 0x278e3cd87e693c3 0x1f1a4f2c57f1381 0x19cc19547c7900a))) (q (q (w 0x27a633284ec93cf 0x95239bc73704c5 0x21024f5c5fd045e 0x16344e849ed8d96) (w 0x21c400a49d183a6 0x7541bf83da90e3 0x1d263a4880093df 0x16ca4f8c3fb09f1)) (q (w 0x1ffc39349f3890a 0xfec2db49f58e8e 0x27e6332830093ef 0x201a4fdc6a30d75) (w 0x1f8c369480780ca 0x27fe003873313fb 0x16cc2db828b0c4d 0xa1c14582569403)))) (q (q (q (w 0xe0c1374a038c4e 0x27f43c84a0586e6 0xc3a4fec463000e 0x18842d94a0785da) (w 0x282e31085b49413 0xc62506c34d0619 0x81c1854a0f85c2 0x1b6e36e86da9423)) (q (w 0x9ba36ec2f101c9 0xc3c18683b10512 0x19d2509c2ed12da 0x1eec3d54a1585e6) (w 0xfda50cc757142f 0x1e3450dc6cf0ee6 0xbcc137478d88c6 0x287e0f785b6943b))) (q (q (w 0x16da510c6a50ce9 0xe7c1ea4a2387de 0x289e2e78694944b 0x260a514c34d07ad) (w 0x1aa41374a2b8d1a 0x28be50c831c945b 0x1c0a3c4c7bb0f11 0xdec1d047038dc6)) (q (w 0x28c60e583db07b2 0x2002519c0f91099 0x1b4c003479d8f3a 0x7bc2dd46d38daa) (w 0xaac15183d28dab 0xc0c33284ea9003 0x8cc50e8328946b 0x28e6176830a946f)))))) (q (q (q (q (q (w 0x92c396c6e30e59 0x1d6637187589477 0x272251ec22904dd 0x1b8c3a74a3f81fe) (w 0x1d3e4ff82628dc7 0x98a4ffc2071471 0x198c18c47338e66 0x290e03384409483)) (q (w 0x118a522c1b702bd 0xdac13747918f22 0xe041b8826e948f 0x1f6e3ee87da9493) (w 0x1bea525c6250b69 0x215a3a3c7470ffe 0xc41864a4d81f2 0x2946144830c949f))) (q (q (w 0x294e34080ff0605 0x1bfc52ac7dd0f0d 0x28ce07f8a3294af 0x202a52cc2df0621) (w 0x16d2405c06700c6 0xfbc2764a5b8c46 0x1e6c37d4a5d8b6e 0x1b3c366800694bf)) (q (w 0x6be0bd81ae8d9f 0x1ca2530c9770e89 0x298e37f87298fba 0x1b360038a1b0d99) (w 0x1a340ac897f0a09 0x28bc2824a1b899a 0x299e34682e114cb 0x28b2534c3a90d79)))) (q (q (q (w 0x297c0ac4a2d8c2e 0x297c2754a6b89d6 0x79c0f58a5294db 0x1dac3f486fc94df) (w 0x1a341cb831e8dfb 0x1fa635186bc8ed7 0xc5e18f8659062d 0x1d1c181431f8722)) (q (w 0x29ce170831c94e3 0xe2a53ac4050b6d 0xc7253bc28d067e 0x332372c6e50ea2) (w 0x27641804a7980aa 0x295c0ae49d98e02 0x29f6402872494f7 0x1a3453247518ea2))) (q (q (w 0xd241a3867494cb 0x2a06044816e94ff 0x1a341908a190a09 0x291e1ba8a469507) (w 0xc3a542c2890715 0x99c1c74a878416 0x26ac18043898712 0x2a2626b84f8871f)) (q (w 0x2a2e1258a6302bd 0x2a362f780670495 0x14dc547c5ff0d31 0x141433085c09523) (w 0xf541698a469527 0x3e44274a9587b2 0x2a6607c8984952f 0x25c254dc0d70245))))) (q (q (q (q (w 0xde435b83d50c46 0xb5c4b84a9d8d46 0x1a5a54fc3d507b6 0xa041854aa18a42) (w 0x2a8e14386b70cda 0x28e2552c4b90885 0x272a527c2ed149e 0x1a5a553c17302ea)) (q (w 0x16a42eb4aa98a5a 0x532556c5f31557 0x9ba557c00b0012 0xa0c16e4ab18c6a) (w 0xf641ea82a91567 0x2ade55088f4956b 0x2ae626e857f0a19 0x2aee0a084df0a21))) (q (q (w 0xc4a55ec141123d 0x1afa55fc3db0502 0x1e92560c3a90b0a 0x267c27547a594fa) (w 0x18440a4a7d92de 0x19f454c4ac380ce 0xde44b18a469533 0x2b1e2f98694958b)) (q (w 0x2b261b6837b04dd 0x1afa565c5770d7d 0xfbc2dc4acd8b1a 0x2b465368156959f) (w 0xf6a569c9a90a09 0x295c0ab4ad583b6 0x269c2824a578886 0x17fc46d47878f0e)))) (q (q (q (w 0x13c028832a934f 0x35c018891e95af 0x2b66176830d1472 0x259256dc6610b89) (w 0x16a42ea4add8bc6 0x2b86155823895bf 0x2b82571c04502d9 0x1444195832915ae)) (q (w 0x267c2824ae18276 0x1334344840f130a 0x2b9629d8696933f 0x198c3dd87cd0b89) (w 0xe9456447ab8f56 0x1af2573c3d907b6 0xaa41938ae98cda 0x2b9c1ea8ac90546))) (q (q (w 0x18f631e86b095d7 0x1a2428287ab1505 0x2a0e0ba85448f57 0x1c1a3cec79d0d61) (w 0x2a0c0c787af100a 0x1f2a269c4d302ea 0x161c2d147078fba 0xa8c09b82388f5f)) (q (w 0x13e23e5c3270652 0x2b9441d45b18b62 0x2bb620485da9507 0x5a2577c5f30d31) (w 0x2a12578c16d004e 0x2a16187830d0676 0xf62579c1130625 0x2c415b4af58546))))))) (q (q (q (q (q (q (w 0x291c16b83da856f 0x78c54a83ad12e2 0x2be6119832695ef 0x141257dc59b07b1) (w 0x25dc3f24adb95b6 0x2bfe1cf826e95fb 0xc9a580c17d0695 0x2c161768b038752)) (q (w 0x2c1e0f182d70199 0x13aa584c0d712d9 0x19e44a049e393c6 0x13411b4b0b8cee) (w 0x2c3e1558325161b 0x185c30886b712c5 0x28e41ed828104de 0x103c4974b11958a))) (q (q (w 0x81c1894b139292 0x275615289d4962b 0xc3418982ef07b6 0x19f407384ea962f) (w 0x2c6e02385d69633 0x25c455fc375157d 0x2c7e0f083d8963b 0x288e0f785a51445)) (q (w 0xc2a590c11909f1 0x12e42224b238ce2 0x2c9e338830e964b 0x1af2594c4d71641) (w 0x1b6c0034b2b8552 0x6540498aa68db7 0x144a553c1bb031e 0x1942224b2d8b0a)))) (q (q (q (w 0xd341c883d4965f 0xe9457a83269663 0x2cd611a832a9667 0x1eaa59bc3a907b1) (w 0x2940614b39881e 0xece1dc83b29677 0xc9a59ec26b0715 0xee435e8b3f855e)) (q (w 0xaac1954b418d46 0x9ba5a1c2ed12da 0x2d161c183731682 0x23f2528ca51061d) (w 0x143a5a3c9010d8a 0x240a84b498b0a 0x4545434b4b8016 0x1dbe3b8876e969b))) (q (q (w 0x25b25a7c2a30659 0xbb45288b518766 0x2d561d4896c96a7 0x2d12059c0b30961) (w 0xb2c4b344b185da 0x240914b459042 0x1341934123801e 0x2d6633b898496af)) (q (w 0x233a5adc2a91459 0x9ba5aec8d30d8a 0xf525afc37d06de 0x40c2754b618752) (w 0xe325b2c68116c7 0x1fa25b3c26504d6 0x2ba25b4cb5f0552 0xea41ec8b330552))))) (q (q (q (q (w 0xf5455983d895d3 0xf62559c3a915d2 0x29f2574c3a5169e 0xac27c4a7d899a) (w 0x1c3a5b5c16f169f 0x244423b470f8ee2 0x185c33486a70bb6 0xe4435f4b6d8d76)) (q (w 0x1a6c5b8c31b16df 0x1b2c4b34b738cbe 0x24ba5bbc6c716eb 0x16e25bcc5f10bda) (w 0xed435f4b7b8cd2 0x1ada5beca2d04de 0xc3458b866d0c22 0x2da58bc37907aa))) (q (q (w 0xfa421940b7895e 0x18ee309863a8867 0x10b2217c3e9085d 0xfac271442d87d2) (w 0x101e1f3840689c7 0x10c24c5c51f1315 0x1844313443187d2 0x29de3598a768c4f)) (q (w 0x25ca594c51d1651 0x182430f49738226 0x87e0f4821e8c3f 0x882111c1e90445) (w 0x7ac175422183d2 0xfde1ef83f685d7 0x18ba20cc3e10831 0x182c318462f8c16)))) (q (q (q (w 0x169e30685a68c63 0x7da0fac1e703e9 0x19ec4e441f783ce 0x270e28f89c29393) (w 0x28fa4f5c07513d5 0x19ec4d64a3f8d02 0x2dfe33e84ea935b 0x280a551c3831545)) (q (w 0x15e42694a038c22 0x2dce32a8b7289a7 0x1a509cb431425 0x1b4400346d98db2) (w 0x1e36b80068da3 0x35236bc6f101a9 0x1cbc13140d58de6 0x1bce39882628de3))) (q (q (w 0x9fa131c73504c5 0x1cf4150427f8e76 0x1cbe3a082ea8543 0x118a175c74305d5) (w 0x1e4c23147318f1e 0x118e3ca84628e6b 0x151224ec7970939 0x1f042d345458f62)) (q (w 0x1cf63e285a68e77 0x169a3a0c7bf0b4d 0x1ef42d347438f86 0x199e3f086668b4f) (w 0x1a823c7c7f50d41 0x1fdc35047938ff2 0x1b5e40286d68d43 0x151213fc7ff04fd)))))) (q (q (q (q (q (w 0x1ffc33345458ffe 0x1bb63ee86ec8ccf 0x1272380c7bb0e01 0x1dc4386449d8f76) (w 0x1bbe3b886ee8e1b 0xa8206ac77101a9 0x1fc43bc42a18ee2 0x1bc63f886f08ee3)) (q (w 0x1c522d3c7f10b4d 0x1fcc36847158fe6 0x1bce3f986f28da3 0x1d02398c7f30e61) (w 0x1f8c38b47418fe6 0x1cee3f1873a8e2f 0x1df238cc7d70e31 0x1f5c00347798fae))) (q (q (w 0x98e3eb8262800f 0x1c1237bc7b70ded 0x1edc3ba47058f6e 0x1df63db877e8eeb) (w 0x1cd236cc7b70db1 0x1d943b147358f6e 0x1c763b2871c8ec7 0x52391c7650e45)) (q (w 0x11b400a4765922e 0xfae1f5801488db 0x521f3c3e70029 0xf7400a477f911a) (w 0xfa61f4801487bb 0x521f6c3ed0029 0x11cc00a446788ce 0x1e56453801488e7)))) (q (q (q (w 0x523cbc9050029 0x23bc00a47b19212 0x1eee49180148f6f 0x523dec91b0029) (w 0x236400a47bf921a 0x1f0e48880148f83 0x523e2c8330029 0x204c00a47d79182)) (q (w 0x5642a80148fbb 0x11da009c01308ed 0x4423b400d801a 0x11de0f6873c8023) (w 0x169a39ec1ed0e85 0x7b43a045a783da 0x1cee0f6873a8e83 0x2da23a1ca370659))) (q (q (w 0x4b43db47e18792 0x27141e347e3826e 0x1d3a3f8c3971456 0xc040f982e505c6) (w 0x4c48f47f385fa 0x1fd64af800d0022 0x1fde09b812d123d 0x175a3fcc3970635)) (q (w 0x1d6418d47ff845a 0x16042c48010900b 0x20ce4e783009027 0x215610082f1061d) (w 0x2322446c3b30651 0xefa453c8c3081e 0x1a8c4fd86bf0566 0x135420886d29183))))) (q (q (q (q (w 0x1cd246cc5030a02 0xc3a477c57b0af2 0x1a144b7490583fe 0xb940b886d69213) (w 0x1fc61ad87f0921b 0xe3e170838f1455 0xa0c5ad4911872e 0x1afc48dc6c1122f)) (q (w 0xebc491c3d907aa 0xeb41ec49c58b26 0x1f865af87e1139f 0xf5416982d715fd) (w 0xe941ec4a3787b6 0x28dc5af82d315ff 0x1f863f083d496b7 0x2da615282b1018d))) (q (q (w 0x27f25c0c0310615 0x13a24fec4d1099e 0x27a41804b8394be 0x1a5a4f4c9d70f36) (w 0x8643a74b858a36 0x1a8c35f42138426 0xb5c169826e8e9f 0x2e2610b85c2970f)) (q (w 0x2c0207ac0f502bd 0x15dc35d4b0185de 0x79c1234b8b8c52 0x4fc0724b8d83d2) (w 0x2e1c40f4b8f89be 0xba418d4b9192be 0x51c1d383289727 0x1faa5cbc2ed172b)))) (q (q (q (w 0xebc4364b998e52 0x3b40ac4b9b8752 0x2e7e2c787f4973b 0x13ac33286570635) (w 0x1bec37c879b12f2 0x199418d4ba182b2 0x2e960f783109747 0x2e9e2c983af0e9d)) (q (w 0xf725d4c2170b89 0x113a5d5c111023e 0x106c4ba4bad883e 0x4400987b6975f) (w 0x85418e4bb1801a 0x26403d80ce9767 0x2ede1d783d6976b 0x1d824e0c1451381))) (q (q (w 0x98e198839d04c6 0x2ee60fb86d90e35 0x2eee09f8145123d 0x139a55ec1491579) (w 0x2eda5dec3e307be 0x1bc439f4bb78396 0xbb418642cf859e 0xade1db82b68e7f)) (q (w 0x29625dfc3bb0e9d 0x198c2e24a5983de 0x5240a087ba9783 0xa5c14a83169787) (w 0xde41bb8866978b 0x2f261bc873e978f 0x5745e5c7030fdd 0xe4418c4bcd8d22)))))))) (q (q (q (q (q (q (q (w 0x2f4619c839c979f 0x28e25e9c0670491 0xea41e94bd586f2 0x2f6621085d297af) (w 0xf9a5edc0670885 0x1640ae4035806a 0x2f7e00f824897bb 0x2ec25f0c11f0f75)) (q (w 0x19cc2874bb191f6 0x1a4438387ea97c7 0x2f9e00983e897cb 0xaee15d82c10e6d) (w 0x4c00680110f7d 0x4444f842c1928e 0x2fa626784e68f7f 0x2fae37f8a550889))) (q (q (w 0x2fb61bb811d0e7d 0x9325f7c2170491 0x19a42e94bf18e52 0x1d643e74bf38d76) (w 0x2fd638081548f9f 0x2fde1258a6302b9 0x1aea5fcc4a90d85 0xc3a5fdc6130c2e)) (q (w 0xddc1894bfd8cda 0x106c2118be697ff 0x30063458ba897cf 0x256c00980110f79) (w 0x301608883e89807 0x8da603c4d71319 0x30262eb85d3055e 0x302e22a802b0899)))) (q (q (q (w 0xc32606c11109f1 0xacc31d4b819702 0x30463a789fb181f 0x113a609c48d137d) (w 0x5242894c158086 0x137c1f54c178846 0x306e07c8b7e9833 0xc625decbbd120d)) (q (w 0xe5634583950436 0x9606680250195 0xc5a60ec225064d 0x19e453e4c1f872e) (w 0x174c51385d49843 0x308e07084e2944f 0x168a612c5290d2d 0x162e2c58c278976))) (q (q (w 0xb424781990145 0x66606480cd050a 0x5ba142c4a70865 0x22d2614c07f022a) (w 0x30b645c8c2b8d8a 0x1ac23f0c3a90fc1 0x11458d4c2f8cba 0x30c631186b69637)) (q (w 0x1442619c07702dd 0xfaa288c13b13ce 0x10342e04c3580e6 0x195c275440d8c56) (w 0x5a4021816e986f 0x30ee59385b69873 0x1d3a61ec1d507a9 0x17ac45a4c3f8aee))))) (q (q (q (q (w 0x310e4bb896e9883 0x2cfa622c5a90b65 0x47c5434b3f8566 0xbb45ab896c988f) (w 0x3126256863a96af 0x1fa43a78b410b9a 0x14022e6cb030752 0x13411c4c4b881e)) (q (w 0x17cc2d48a26989b 0x314638b8790989f 0x2b224d4c9a90b89 0xebc1ea86c10552) (w 0x28b2629ca310396 0xecc36086bf167e 0x315e08d8a8698ab 0x31a62cc3751421))) (q (q (w 0x1f1c5494c5b805e 0x310c37c4a9392ee 0x28e41cf89d49887 0x2d6e0f18b5a98bb) (w 0x27fa62fc0e714a1 0x30544c54c618702 0x13dc2b080110976 0xc6260ac4230aae)) (q (w 0x2752631c1e903d6 0x31961ed83d50686 0x19d2633c9790fc9 0x2e0c0ac4c698b52) (w 0xc3417880349707 0x3dc0ac4c6b8626 0x31be2ee869498db 0x1412638c0d907b9)))) (q (q (q (w 0x31ce34683e307c2 0x6ca63ac9db0601 0x31c263bc6c1056a 0x25dc2824c71822e) (w 0x246263cc3e307c2 0x1b1448c4c7b8bd6 0x2e8263fc92118fb 0x14144854c818372)) (q (w 0x321636589189907 0x321e319841d0ba5 0x2292644c2010625 0x15403e84410be2) (w 0x23b2220c3df07c2 0x16243604c85990a 0x4c00683dc9917 0x323e1ff844e991b))) (q (q (w 0x2484648c563120d 0xf52649c6770cf2 0x32560c3833d0686 0x65e0f080d9032e) (w 0xc4a64ac1e11929 0x15ac63f4c6598ca 0x5a264acc95192f 0x31ec4814c9983c2)) (q (w 0x1a1c3488c990a72 0x326e06f89070cf2 0x326a64ec1030601 0xf8c273879b0fce) (w 0x3254483867907be 0xddc0c34197832e 0x14bc0b44c95867a 0x37c2978c989937)))))) (q (q (q (q (q (w 0x321429781969933 0x240a64fc8d70a9a 0x5bc52a807f0882 0x54428281cd0f52) (w 0x235c34383e307c2 0x60a220c4fb07ba 0x1102650c1d5039a 0x32646508c9b193e)) (q (w 0x321446b819718e2 0x14745b544418a9a 0x3284220890b09ae 0x65c6388c9907ba) (w 0x65e46b854d190a 0x243c21085a91811 0x17742f885e71206 0xf846414441914a))) (q (q (w 0x148c3f2897707c6 0xf845d44b6b8d0e 0x15ac0c34ba987ca 0x153418882ef05e2) (w 0x109c6044c7186f2 0x14145d4890b121e 0x1a443f289770f8e 0x16ac48c80130bda)) (q (w 0x24541f086210b5e 0x229446b868707c6 0x322410583dd137e 0x1534649837918e2) (w 0x163436045ab98fe 0x61c1a38b8098e3 0x3641ee8c950236 0x1ada1a3c54d0b56)))) (q (q (q (w 0xc6a2d5c6a306fa 0x188c2d54c838722 0x1afc64cc9710b57 0x1b1449086a30b0a) (w 0x214a64dc9151232 0xc0448380f70ae2 0x214a64fc2e10a0e 0x1ce464f835f0ad6)) (q (w 0xa6c63e89210f26 0x1b8c333831b0672 0x14143d687a70eb2 0xf8464d890b14ce) (w 0xf94489888b07c6 0x65c418868708be 0x22fc33d88d705c2 0x20143d64197868e))) (q (q (w 0x65e0cb8c84868f 0x168a39cc623137d 0x180434c4805897e 0x222e25489fa8d33) (w 0x1afa533c48909f1 0x22921a4c3490686 0x2b4c5d44c7d9486 0x18042f988a5121e)) (q (w 0xf8434686950bba 0x2a844854c9b87c6 0x235c0cb891d1936 0x62626e8188832f) (w 0x327e286804f0a1d 0x514214c4290a25 0x15ac2b381830022 0x290c4814ca1801e))))) (q (q (q (q (w 0x1a5c29485251062 0x22945d487cd0f12 0x18042ee83df07c2 0x1a5446b85f3121e) (w 0x14a60a285148a4b 0x51464f83490311 0x10ac2908b2d0b0a 0x235c292868b121e)) (q (w 0xc3a0c4c197001e 0x326c48543498402 0x1aec60786be8a4b 0x235c0c48524981f) (w 0x14962f886908313 0x31ca64dc3791911 0xf7c1f180f91346 0x13b463c87989947))) (q (q (w 0x19e434383df07c6 0x22fc1bc8c64994b 0x78465280e70206 0x19e46518831122a) (w 0x158c4838c8510a6 0x319646b8189123a 0x10942d4822f0bad 0x240c48788a5190b)) (q (w 0x17742f585df0bda 0x15ac6324ca58d22 0x15442c3818298cb 0xd0c05a81b28aa3) (w 0x60c0c38011028a 0x1534650859f0ace 0x3c48a856b0aa2 0x60e0cb8c651216)))) (q (q (q (w 0x27020cbc66b193d 0xb8418045518b0e 0x24740c18c7e9383 0xfe422741838312) (w 0x15945de41898982 0x328c3d388530f36 0x242c48385050cf2 0xf8c1f0851f0a56)) (q (w 0x2482632c8d70d0e 0x31ec3484ca18ad6 0x240c3cd87e718f7 0x25dc3f28c7a994f) (w 0x2ef428b890b0a0a 0x1a1c1f183e1194e 0x324c632890311ae 0x240c3438c7a98cb))) (q (q (w 0x2dac48386790a72 0x235c63288310a5e 0x1f9c3cd8bbc96d7 0x392632c67909ca) (w 0x4bc08582f109be 0x262c4f2801081cb 0x1a1c5f28ba893cb 0x2f960088c8c9753)) (q (w 0x2ea64878ba91149 0x31ee12882ab07b1 0x10a25f2c91517c9 0x6244f244298272) (w 0x62603981390846 0x17742fa86031751 0x329463c87e48847 0x62448586870cf2))))))) (q (q (q (q (q (q (w 0x12ec5d649e5922a 0x155c2b083fb17ca 0x279603989e5120e 0x16e4147c28f0c4d) (w 0x136c1f5820b006e 0x4642b18b210cde 0x2482590c56107f6 0x108c22b4ba98d8a)) (q (w 0x31fa63cc6790976 0x241c63c8be50ab2 0x2dac48c89e51642 0x123c01b4be591ae) (w 0x3941ee81150416 0x113c22b85f50866 0x60c63c8be50982 0x24644f28b21120e))) (q (q (w 0x31ca5f2cb6b11ae 0x1a44639c7e512ee 0xc3c10088a50bda 0x42c17880e51216) (w 0x19e45f283ff07ba 0x1a1c0c18b21120e 0x235c5b5891913ca 0x2f9633c86909643)) (q (w 0x2f9263cc4db13e1 0x242c63c890718e6 0xf742f6810b01ca 0x2c84044807f114a) (w 0x235c343818313ca 0x214a072c91916d6 0x235c65186c51942 0x11020c1c6791232)))) (q (q (q (w 0x1e6c3f3869110aa 0x235c343800f177a 0x60c485867909ca 0x11062d485b68307) (w 0x177c10583ff121e 0xf76652869107ba 0x2464343818318ca 0x19e407288310846)) (q (w 0x3745a440e591ae 0xf74485818381ae 0x1e6c4bb87e70a0a 0x39407384ed0f32) (w 0xf8c1f086790846 0x24645b5868707be 0x324c65240e591ae 0x242c2828a170fda))) (q (q (w 0x24541f08bab182a 0x28021eec68707c6 0x324c2b0866f0846 0xfec1ee89f10ac6) (w 0x235c48a80e5120e 0x1a42072c91916d6 0x17ac343867918ca 0x39448188d71232)) (q (w 0x39648c8ba91922 0x2ea21eec1e1162d 0x1f9c34844238ac6 0x1c643c748a58f36) (w 0x117c00185ed03ea 0xf8c63a84ec8007 0xc348445f87be 0x1b8c3ef87e71392))))) (q (q (q (q (w 0x1e6c1b1835306be 0x13b422f87a30f32 0xf941ef83e30206 0xe33d82e10d0e) (w 0x24640018c9710a5 0x39445f88d7120e 0x3964eb83008007 0xd4e25084a30d81)) (q (w 0xe00184231231 0x108e00186971239 0x327a22fc28d0c4d 0x180463e478f89ba) (w 0x1ea452a86950bba 0x20c4481868d0a0a 0x148429d85371216 0xf84001891d0846))) (q (q (w 0xe46b83df07c6 0x1432211c4df1375 0x13742874853885e 0x235e3518ac0917f) (w 0x1f82481c22d04a5 0x1b14476892103c2 0x241e00189150d96 0x5b2487c10d18f1)) (q (w 0x279609b891580e6 0x241e48e89071231 0xf843488afd0a09 0xcb2590c68507c6) (w 0x137c5a44b6b8752 0x11402385109753 0x241e57289068a23 0x2eae100810b061d)))) (q (q (q (w 0x14e45dec08902d9 0x31962c286ba982b 0x2502639c201140d 0x25a263ec8f30d92) (w 0x259463fc8ff0d92 0x324607f8158991b 0x1ec2649c9810639 0x24ec008800d0026)) (q (w 0x2c061da8b00992f 0x144c287842b1831 0x804177830a9943 0x271e16889c69947) (w 0x115c25480470865 0x16a43ff4ca5889a 0x2ce25e80b2994f 0xc6a206c5e10819))) (q (q (w 0x2712654c6530c9a 0x41436d49c583a6 0x4c3e24cab81e6 0x32b641f800d0022) (w 0x1b7626d81110db9 0x421a1c343030d 0x254a657c4bb0982 0x1a42658c5e50bd6)) (q (w 0x346014cb38cf6 0x6e46364c0392b6 0x6b61a181ac996b 0xd0e09d85230a25) (w 0x329a65bc6250b71 0x2ecc0fa4ca78bee 0x1cdc39986d90e2e 0xad4257863a9973)))))) (q (q (q (q (q (w 0x2bae1d48aea9977 0x25dc18e803f0a09 0x32f63f787e50eb2 0x1a4265fc6011105) (w 0x1dfa660c1591796 0x224c0a48141150e 0x39c53e4cc385da 0x4b45a6877e998b)) (q (w 0x1a52663c2ed026e 0x2b4c2e24cc98c02 0x17cc44a8689081e 0x224c448888f099a) (w 0x2a8455485dd0a6e 0x7b40f486950d2e 0x30761d28c1c95a7 0x171262fcc5f09d5))) (q (q (w 0x7b40f48689081e 0x241608f89049997 0x301a666c6c71111 0x16141a14c078a32) (w 0x333e36288988687 0x334e5698cd19136 0x39c0b08cc1104d 0x8045ea4161836e)) (q (w 0x227417685cc99ab 0x1b2c44c45cd99a6 0x3366569889b19af 0x22622e6c5cd1112) (w 0x4b43bf4cdb8592 0x1c44cc4cdd826e 0x42c08a877f0456 0x1dfa4cccc730b9a)))) (q (q (q (w 0xc2a66fc10b022a 0x57a670c2ed0676 0x333444e4bcb9796 0xc2c1c18a47199b) (w 0x225c1008ce104de 0x226c176896d1686 0x9c129438395a6 0x7e41d941ff83fe)) (q (w 0x7fc3bf804304a6 0x35c2e68897064a 0x33042ef889899c3 0x2e02671c683038a) (w 0x19e46718889148e 0x241408d88911092 0x894116877f112a 0x35c6708327009a))) (q (q (w 0x226c17688970706 0x39c4cc882715a6 0x26661d289de8707 0x37e11580df0299) (w 0x209a1c1c38318e5 0x2d0a4efcb43198e 0x8cc56f4cc39986 0x19dc5a0889c95bf)) (q (w 0x3386569889b05da 0x1cb45c68cdb1111 0x1a1467086910fde 0x220c569889b1986) (w 0x225c57b4b8d8706 0x9240308809171a 0x1a440f387ef0e5a 0x277c1c1888319c2))))) (q (q (q (q (w 0x226c661868503d2 0xee419349df95a6 0x179c56f889495ef 0x226c1768b3f13be) (w 0xe0c44185cd15a6 0xbb459f8ade93bf 0x31c40445cd8b9a 0x19e466081c302c2)) (q (w 0x9c08f88491122 0x8c43bf802d0236 0x1a0c07382ad0546 0x35c2e688950bce) (w 0x226c1c1888313be 0x2d0c663882715a6 0x2262016c2ed15ee 0xe0e44181618bda))) (q (q (w 0x225c5238a051999 0xb60168ad31136 0x1a6c35b828b16a1 0x133427587990fbe) (w 0x46466e88910cf2 0xc341858b8101ce 0x225c0f58ccf113a 0x1a1401682ed03da)) (q (w 0x2d420f6cad31136 0xa2c2b585631536 0xc2c1868897137e 0xb6176802d1702) (w 0xb42e6cccf1139 0x7b6569889b03da 0x337c291851102d9 0xb45e4813b03c2)))) (q (q (q (w 0x7b44498cd3113a 0xb72016ccd91112 0x4e40b6807100d6 0xf5466f8aa3054a) (w 0xde40f08b1707b6 0x7b6612889a80d7 0x170a288c5850e9d 0x2222404c7550e0e)) (q (w 0x7b403589df99ae 0x7b6339830e80d7 0x2a6e3f787590639 0x7a42b1889117ca) (w 0x1ac449868d03d6 0x1a5c44d802d110e 0x7a454d869080d7 0x17740354aa383d6))) (q (q (w 0x281466f8c6a95ef 0x94c2db8229045e 0x223c44a80890b52 0x80444c85eb0bbe) (w 0x2bdc34b889b112e 0x226c035838300d6 0x4c3bf406b8d2e 0x2a8a3bfc00d0022)) (q (w 0x2bde33c8aa38d0e 0x221c57b85eb1131 0x223c29d889b005a 0x1ac29788910a72) (w 0xb4551888680d7 0x2bde2b188909547 0x942551caa30cf2 0x328c13789c70452))))))))) (q (q (q (q (q (q (q (q (w 0x177c44188950402 0x225c31188990bda 0xe0a58bc5dd06f2 0x1adc33485b50402) (w 0x335c4448379162e 0x226a1c1caa30bba 0x226a551c38318de 0x226a58bc3830d2a)) (q (w 0x2e3658b83830bfe 0x2a84449868d0639 0x19c124872512f2 0x7ac0f48b8d111e) (w 0x209c016888703ce 0x2a8c1c1889b00d6 0xe0c44d8b17197e 0xe0e1038a5a80d7))) (q (q (w 0x146626b851913e1 0x2a8e0f581e90639 0x225258bc5a917b1 0xb4443868b158e) (w 0x2f662bb86c0971b 0x122c2034cbf8c52 0x1b0c33585149987 0x33363e385c2998f)) (q (w 0x2e340168aa3110d 0x332c548888e805b 0x1a542ee85f3112a 0x224c01687550e0e) (w 0x1ac2e6402d9542 0x1efa016c02d1136 0xdac651406b89b6 0x1efe0e1815e8b9b)))) (q (q (q (w 0x2e362ea84a90859 0x1ffa669c52b13e1 0x7a45e947ff971a 0x80c12b4bd383ce) (w 0x22445548cd099af 0x17ec5e9888299b3 0x33425e9cccb112a 0x1e842754ccb95ca)) (q (w 0x3fc5378cd18e9a 0x33642668ccb104e 0x332e01688850cfe 0xe441e28c3d1111) (w 0x28944e34c3d869a 0x277c44b89ef03aa 0x277e61e8c63110e 0x1a042b58b631091))) (q (q (w 0x2a024f7c02d110a 0x1dec20c4a258a72 0x332c4f7889c9503 0x277c44149ef899a) (w 0x40c1a6884902c2 0xc0c17f8691104e 0x1a040f381eb14de 0x1b8c3f3802d110a)) (q (w 0x27bc3d1879b0eb2 0x586665889d1136 0x14dc2ee8bd3111d 0x1f1c39486970d2a) (w 0x209c53787450e96 0xb4442816115ca 0x586665889d15ee 0x225434285f31135))))) (q (q (q (q (w 0x226c34a81610d12 0x1dfa0b0c1610d0a 0x4bc21141eb912e 0x159c25181ea8607) (w 0x78435d85a30ab2 0x1b2c44486a30b0a 0x2b4c44d81611126 0x58444985231132)) (q (w 0x29bc2b8889083d7 0x2222211c02d110a 0x58444986cb1582 0x15c644c8ad31136) (w 0x26ac211474b8d46 0x1d2c44386871546 0x2b4c44d81eb104e 0x1d2e02a8a448847))) (q (q (w 0xe444d68571110d 0x3dc0f485850e9e 0x7ac41384231092 0xb44428ad31136) (w 0x1a8c0b0889303ce 0x58629389ba805b 0x226c667802d1139 0x241c418402d95a6)) (q (w 0x7a61f2873c83cf 0x11da0f5c3e50e75 0xf942d3442387ca 0x15c61f2874088ef) (w 0x1542147c491051d 0x14cc48744918a3e 0xc0e29383028aa3 0x24322d3c68517c9)))) (q (q (q (w 0x1a343fc40ef81de 0x1cf60de87f08e77 0x27a20c4c5270311 0x1a1461047418d02) (w 0x1fc61688c7a8eff 0x2baa3fcc6891525 0x1a3465e482783aa 0x21263468c929063)) (q (w 0x496092800b0251 0x207a094c2f11755 0x247a441c8b7010e 0x20d2442c8b700ea) (w 0x1f9a403cac3100e 0x32ca443ccb30e82 0x25ba419c67b1066 0x222633683231596))) (q (q (w 0x223e10c80590491 0xbf2366c02d0d99 0x1adc1a684eb13b6 0x224e2b588509123) (w 0x21264bc89771091 0x261a44ac11110a9 0x19c207815b12fe 0x22666218158912f)) (q (w 0xcce19883330631 0xa5c44dca410b85 0x1a244aa42998532 0x103c2e0489d8d0a) (w 0x24363518674920f 0x49a01dc03b043d 0x15f210fc00f0012 0x1412487c7310f66)))))) (q (q (q (q (q (w 0x30124d5c689081e 0x137428a49ad823e 0x277e36684e693b7 0x18c24f4c2e90639) (w 0x1bd4083429d853a 0x7da318c02d0d9e 0x3b45dc46f584e6 0x56c13980fd01fe)) (q (w 0xb4033824b0492 0x290608a8c3293df 0x2916097810b02d1 0x29be4848afd0b4d) (w 0x2a4e29781e102dd 0x237a551c28f006d 0x1b0a565c6850d0e 0x1a344a54ad38c6a))) (q (q (w 0x2ac2565cacb11d2 0x1452558c5db0c26 0xebc5664aeb8b0a 0x2bf61168b0295ef) (w 0x2d8e02680510a25 0x2eae02180470a25 0x140a5dcc4211571 0x1e0420c4bd38af2)) (q (w 0xf407e86db180b 0xb45ce815d02b2 0x3f41fa84ec9843 0x10643bd87310da2) (w 0x68418b8b93007e 0x1e6c4bb89871842 0x1f942bc87590e06 0x169c53787ef0fce)))) (q (q (q (w 0xfd60168679099a 0x1cc626284bf0019 0x2a9a610c1c102b9 0xb43f94aa7805a) (w 0x84e01682128fe7 0x1a367c02d0d9d 0xb43684007805a 0x27f601689fc8da3)) (q (w 0x1b4a36dc02d0db5 0xb436c46d3805a 0x1cde01687368db3 0x1bc2399c02d0e65) (w 0xb437946f1805a 0x236601688d88de7 0xaea4e5c02d1395 0xb416742bb805a))) (q (q (w 0x98e0168262859f 0x32e2619c02d1955 0x14744a5402d805a 0x14d441c4c3d9086) (w 0x88228dcc3d0a36 0x2c5a29ac6d90e42 0x17dc2ea4b178bea 0x95a61ec5a9045a)) (q (w 0x1b3c3734c438112 0x318e34688988dcf 0x1b6c2314c7b81f2 0x2b565648ad49927) (w 0x32ae24685591959 0x1f1c18e86630b85 0x1f9465ec7591973 0xde41e94ccb8fde))))) (q (q (q (q (w 0x9bc2e682dc999f 0x20fc0f18ccf050e 0x32ac31c837907aa 0x32b2655c379137e) (w 0x32ac36085470b12 0x32641bc89bf091a 0x5042874c99907e 0x1a1c3484cab89be)) (q (w 0x6fc0e18846999f 0x3fc07b885899b3 0x2d8c5d5805299b7 0x26c06340538272) (w 0x108a66ec077170e 0x337e20784111866 0xe1a670c1c11131 0x28721c3c26504d6))) (q (q (w 0x2876196888d044a 0x338e340835b1939 0x339636586c51201 0x2bb2673c3f11925) (w 0xea44724aed841e 0x313e3098c4e91cb 0x1f9c371879b1469 0x185c35b4a358fde)) (q (w 0x1b144ad4ce98c22 0x313c676c95f19d7 0x313e1e48ce912c6 0x10b2677c5eb12b5) (w 0x33bc4964cf1808e 0x33ce2f6895a99df 0x258a67ac3c919d1 0x1e42675ccf519d6)))) (q (q (q (w 0x10ac294479183d6 0x33d6675895e8a53 0x92a67bc6970a76 0x33d25ccc6911732) (w 0x35c0b74cf599ee 0x85c5074cf782da 0x33ee2ef895a99f3 0xc5a67ec1bf02bd)) (q (w 0x33244af4cff842e 0x17fc2da4d0199d6 0x91c54681ef125a 0x33fa30ac6150c22) (w 0x85c30a872512f2 0x256c47285e30722 0x33ac4af8d011166 0x313c4a88cf5195a))) (q (q (w 0x11d4238846b0572 0x258c4c988cc88d7 0x184430b86770cf6 0x18460df815c88eb) (w 0x56a30ac0ff02b5 0x18744e548e58e06 0x24b610b824a8c3b 0x264e1938c4d0651)) (q (w 0x9b44b18ac519d1 0x25b46268326989f 0x45c5494c4d85da 0x32d2675c07f19d3) (w 0x11ac35e4cf58e02 0x92a235c6170c26 0x1b6c6024d0180c2 0x2b8e0268ae2980b))))))) (q (q (q (q (q (q (w 0x1d64681cba3130d 0x34163f289770fde 0x256a683c9e70a1d 0x185c6324d098d96) (w 0x342447d4c658c26 0x257a685c46b1a13 0x1d92686cd0b0d2a 0xb9410947658062)) (q (w 0x1b9c034421385c6 0xb8e20b8ada80d3 0x342c4af860105b5 0x3434235826d04d2) (w 0x51c4f3851484d3 0xb6e033824c84db 0x26aa235c62d1395 0x1b64390460192ee))) (q (q (w 0x1a5c2cb8c0e8dcf 0x1a5423886170be6 0x4d45788ca088e3 0x185c5344135839e) (w 0x3fc44346138c26 0x221e03384448c2f 0x272e39982150da5 0x251c56580ff14f9)) (q (w 0x184c6328475119a 0x158c47d893b189e 0x11c44af89630d96 0x257c362895b107e) (w 0x2fea23ac95b08e2 0x13aa23ac4750aee 0x13344f146138f36 0x11c44af867b0d22)))) (q (q (q (w 0x11c4684895e907f 0x256e2388cec91f7 0x20fa47dc8fb189e 0x158c430893b0206) (w 0x11c44af86850ad6 0x20fc4ad8962907f 0x251a41fc8fb119a 0x257a41fc83f18ca)) (q (w 0x218641f847119e6 0x20fc2388cfb12bd 0x33dc3b28256919b 0x14e40448a2513d6) (w 0x254441f85dd04d2 0x22cc23a81e1119a 0x11c44af8cef10c2 0x11c44af8d09107e))) (q (q (w 0x11c632d85c284d3 0x101a23ac39117b1 0x149c5de402b8056 0x20fe01f824a8ecb) (w 0x2efa430c419007a 0x125c28248b38b1a 0x1b6c20b8504919b 0x118c1fb8be891f7)) (q (w 0x15ac4ab493b8eee 0x1cbc3ef494790ba 0x2dda397c60f04c2 0x1b2c4a8c8630ad6) (w 0x239c459887c92b7 0x20fa4afc6cb16ee 0x20fe36d850500b2 0x15f2397c60d0e5d))))) (q (q (q (q (w 0x2d5442849638f6a 0xa5411149e7909e 0x92214ac249049a 0x16428289eb807e) (w 0x7dc12d82ea80b3 0x92c12c822294d3 0x88e14a86f503ee 0x13aa12cc37907b5)) (q (w 0x1e6c14ac4cd0cf2 0x2ef62d387e715b7 0x20fc36d86f500b1 0x7dc02c483f8e3a) (w 0x9743978719000e 0x1b1c47c41f792ee 0x1a8635087de8e5f 0x1b6438f871b0445))) (q (q (w 0x1bd44304bbf8da2 0x1b3c38c841700b2 0x20fc3c0875b0eba 0x24b437a82488e33) (w 0x1b64602871b042e 0x21442b58b468eb7 0x1b2c07c89508ebb 0x1d765de80f90eba)) (q (w 0x1cb44188a5900b1 0x1663f289770fde 0x125c1fb845b0af9 0x20fc3dc87770a0a) (w 0x1cb43f289771642 0x139c34282f90fde 0x13342d387e70f36 0x9e405f47818cf2)))) (q (q (q (w 0xb9c39b82c3049a 0x15f423085410fbe 0x71c11182110156 0x1bac388871f0e36) (w 0x108c36886d913de 0x103c21b841102ba 0x1c0c273878100ce 0x3e43f3879b0dde)) (q (w 0x20fc3dc8505092e 0x3f407686791642 0x1fbc39687e512ee 0x1a1426682f90b4e) (w 0x2e2460240ab8782 0x217c0fb837700b2 0x1cb417c860b0c1a 0x1663f287c70fde))) (q (q (w 0x1cfc427856b11d5 0x1bd412541c7978e 0x1cfc47341f78492 0x71c362886306ee) (w 0xda45d2827e838f 0x18bc36282c5178e 0xb7c33187370b86 0x1b6418e839b0732)) (q (w 0xfd420b821719fe 0x16423e847f038e 0x1f1c3ac83f70e32 0x20fc3ec87770a0a) (w 0x1cb43f289771642 0xf0434282f90fde 0x169c3f3879b09ce 0x258202cc679099a)))))) (q (q (q (q (q (w 0x1d7c1b386b10ad6 0x183c130825d10be 0x104423186d90c12 0x2f4c273805907e2) (w 0x1f9c3fe879b0156 0x141424b80f901ce 0x3b433c8b21107e 0x1cb43f2897701fa)) (q (w 0x133417c85a70fde 0x2ef43ae83c10d0a 0x10ec366405994de 0x15ac61640ab8036) (w 0x1645de80f91096 0x71e00987d680b3 0x233a12ec6d905d5 0x15ac5ae42798d96))) (q (q (w 0x1645de80ff1466 0x3f402e815a80b3 0x32bc00681c684ff 0x236c4598872838f) (w 0xd9e1348b5085d7 0x108c38987230445 0x44c5a9436988ee 0x9a445e89e711aa)) (q (w 0xfcc2058c9287eb 0x1c462fa8aaa8dd7 0x254a38cc6cb12b1 0x2112388c92f0e22) (w 0xca238fc82b1932 0x2d5447547238752 0x1d7e11a85d68ebb 0xca41cf83a504dd)))) (q (q (q (w 0x645ef478184d2 0x6400f824c907f 0x183c30687de8033 0x2f241ee882c803f) (w 0xaf615e873292a3 0x9324f3c1e104b1 0x845df427584ea 0x306060806893df)) (q (w 0x1e4252cc71911f1 0x1a823c8c40b081e 0x102e20587910e6a 0x1cca1d9c2690765) (w 0xaf2350c2c5057e 0x15ac42b42bd8586 0x2aae2b588628587 0x27be207843b13dd))) (q (q (w 0xd5e34f83570d61 0x2c8617684b10619 0x3060f380c10495 0x2d4e12382110e65) (w 0x277a5c4c2170639 0xcd43c94ba588b2 0x1ad635a85b8866b 0x41608281f31391)) (q (w 0xd641a782bb16a5 0x283a1a7c2e105fe 0x16a435a4359847e 0x6360c683c69393) (w 0xccc18c83370321 0x1a405e82bd05ce 0x11fc602875b042e 0x79c36986cd08b2))))) (q (q (q (q (w 0x157c2b98c0280d3 0x6463cd8984817b 0xcde1f884110dd5 0x1412366c1031555) (w 0x1bae07984cd066e 0x1b344b34b538af2 0xf44f54bbf977a 0x209c43149eb8a0a)) (q (w 0x9a442088fd11ce 0x2f662b5882297a7 0x1d3a5dfc6cb177d 0xea44494bdf8752) (w 0x15ac4274be98e9e 0x209c433484f97d2 0x9a4480884511d6 0x2614081884f17d3))) (q (q (w 0x29bc02c86790aee 0x2efc2d387e70f36 0x7c41af82fc909f 0xe4c1ac8442977f) (w 0x1e4c24b8495174a 0x1f7c2a087b90afa 0x1cec1a78b890846 0x1f9c3cd872d0eb2)) (q (w 0x1f9400f87ed0f12 0x1b6461986790d0a 0x20c45de80f30da6 0x4140f384cd05c2) (w 0xd3e2d387ef0dc6 0x141418e82171809 0xb84266857b16a6 0xa7c317435981e6)))) (q (q (q (w 0x7a410b8cf90b8e 0x150449d87df19be 0x7c3e3845d08b6 0xa7e3ec84cd05c2) (w 0x108c3ef83390f25 0xb843e38a0f0b8e 0xbfc19a87de8673 0xce410b823f0846)) (q (w 0x125424c8ba50886 0x1ee4170857d092e 0xccc50f82fe866b 0x181c2e3862d073a) (w 0x7a42de821719f2 0x1f7c21a8cdf0b4a 0x116c2a0829f1276 0x30cc3e3833508ba))) (q (q (w 0x3cc00387610db2 0xb8400f835907de 0x139c0f38977099a 0x1e6c3ac868f069e) (w 0x1f943f687890fce 0x29bc5de86790d0a 0x20c43f786e3020a 0x213c26685a705c2)) (q (w 0xea435f433380b2 0xce63628bd2866b 0x1f9c3cd8b650d8e 0x16419984cd0b4e) (w 0x117610b85c6869f 0x1e6c3ac86c5053d 0x1b8c08280f30db2 0x20c45de8c330fde)))))))) (q (q (q (q (q (q (q (w 0x1a1426687e505c2 0xa7e2d387e70cf2 0xa8239dc7b90af9 0x90c11f802d16de) (w 0x79c34282ff03e2 0xb8437187590aee 0x91a121c4990936 0x1cdc1088a0f052e)) (q (w 0x1a7c12182fb06c2 0x117421187df0d36 0x125424c83f70886 0xa7c39d8459092e) (w 0x1b643bb84e706b2 0x79c5de80f31866 0x1cb43ac8a6f00b2 0x1fb43c487c712ee))) (q (q (w 0x4143f3879b0666 0x1f9400f87ef0dc6 0xb8441886790d0a 0x3ce1a784cd0b4e) (w 0x14144d5843b0445 0x88e38d8a68820b 0x932121c9e30b4d 0x1044282429784f6)) (q (w 0x4466878d053f 0x22ec5ef88bc8003 0x4b409b87ba8543 0xbb45438a5116a2) (w 0x9a4469884511d6 0x15ec0008c9285f7 0x1c8408243338af2 0x43c681058e36)))) (q (q (q (w 0x15e42bd802111de 0xd661348b20869f 0x1b2c07382fb11ce 0x27bc282449584f2) (w 0x235224cc1e7099a 0x125415089511642 0x9a4073857705f6 0x439a81048543)) (q (w 0x79c266802107e2 0x41601081e70f1a 0x97450381ef13d5 0x79c130801f01a6) (w 0xa8212ec97701ce 0x2ef40798a6f00b2 0xa8631a89fa84c3 0x1b6c011801b0491))) (q (q (w 0xcdc602401b93d2 0x256427382fb8042 0x2e4c10a82170d96 0x79c33c83970ed6) (w 0x1f9c3cd87ef0eb2 0x169c3f289770a0a 0x71a24ac4cd0d0a 0x230c29c85a30976)) (q (w 0x156442680f1066e 0x9a446585670ad6 0x133441589e109ce 0xe6420541c783ce) (w 0xccc3c680d31726 0x25dc28285790af6 0x2c741ea440b8042 0x1c7a24dc26903c2))))) (q (q (q (q (w 0x1cee47e873587ba 0x204447b82cb1259 0x113c0ef85f500aa 0x26f425d85a3089a) (w 0x1cd44178bb111e2 0x159c1f8873b0ab2 0x10243ac81e70816 0x25dc2668505038e)) (q (w 0x1cb43f3879b0fca 0x19e434285a70fde 0x39c2bd8579092a 0x1cd61f78577177a) (w 0x1cee41e83dd11f1 0x71c39d873509cd 0x1e6c2bb8679092a 0x15ec5de80e70fce))) (q (q (w 0x1f944bb85050af2 0x71e26686850b4e 0x3443ad80a5017d 0x1eec02a8821168a) (w 0x168c61c816f098e 0x11fc49985391852 0x84205847b07e2 0x1cb43ac85770cf2)) (q (w 0x15ec07387ef0dde 0x169c3f289770a0a 0x7844b084cd0d0a 0x2dd448084e711a6) (w 0x133433c81c7108a 0x169c3f3879b03ce 0xf40fb40bf977a 0x1412205c215038f)))) (q (q (q (w 0x1c543688215038e 0x1256311820c838f 0x1062368c0f304f1 0x102c00d8771042e) (w 0x24ec1fb871d0ee6 0x254a39ac45b08c2 0x9340f783111392 0xb7c17382bb0d96)) (q (w 0x1b6c36c84230fbe 0xfbc07381e70d0a 0xe4456642bb8042 0xaec0788b93108e) (w 0x1a1433c86a30ad6 0x10443f7872d0eb2 0x169c3f289771356 0x19e439a843b099a))) (q (q (w 0x1cb43ac81e70d0a 0x169c3f3879b0fde 0xaee2a084610042 0x18a43318bcf0d81) (w 0x1cee10b845d0b8a 0x16e42dd85a90c0d 0x1a1415d85048eb7 0x3cc5378059099a)) (q (w 0xaee2d387e512ee 0x85c48783f10831 0x34c4f48505003e 0x1ed40e38779000a) (w 0x19e415d857d0f66 0x1640f384cd0d0a 0x1cb43ac80f314de 0x169c3f289770fde)))))) (q (q (q (q (q (w 0x1b2c60142bb8042 0x124c2b387618ab2 0x98405f8bbd0576 0x1b4402c8a6f01e6) (w 0x1b463cd84e68577 0x13342d386790fce 0x300a15dcb750576 0x23da3b8c9fb0c66)) (q (w 0x159c3b8883b07ba 0xa5c32543dd919e 0xa7439983dd0d42 0x1f7c0fb82e70422) (w 0x1b4c36784230e26 0x104421b843b0db6 0x118429f85410e6a 0x71c3d987d30afa))) (q (q (w 0x25dc2bb81e7099a 0x2e4c1c8874e852f 0x39c0108577052e 0x1c39a8962852f) (w 0x85c20b89ab13d2 0x25dc0f384cd052e 0x25dc26685050042 0x1e4bb84cd119a)) (q (w 0x9ba14bc26912e1 0x9a41d0426f84d2 0xe861348742853b 0x28c21eec2691425) (w 0x9a4524443784d2 0x14fe1348a0088c3 0x2b223a1c269148d 0x9a454e477784d2)))) (q (q (q (w 0x1e4e1348ae68f1b 0x2d7a3e9c26913a9 0x9a450247d984d2 0x24ee1348b7c909f) (w 0x2a52258c2690961 0x9a4446495184d2 0x36134800c911b 0x2a7a4b1c269146d)) (q (w 0x9a45c3497184d2 0x461348010937b 0x204a009c2690025 0x9a458e481384d2) (w 0x1f8613487e09393 0x31524eac26917cd 0x9a40c449e384d2 0x27be1348c528313))) (q (q (w 0x3172500c26916b5 0x9a44134a0584d2 0x271e13489c6904f 0x1cc2509c269195d) (w 0x9a456a473184d2 0x28de1348cdc9463 0x287251ec2691479 0x9cc167426984d2)) (q (w 0xb9c38b8bc5057a 0x20c44f5840b10c2 0x71c3bd82fb066e 0x1fbc3968759099a) (w 0xaf601087e512ee 0x2fc15d800709cd 0x1cb43f587db177a 0x3cc3f287ef0eb2))))) (q (q (q (q (w 0x1e6c342805914de 0x1aac13085a70fce 0x1e33c84cd047a 0x14fa205cbd10fbd) (w 0x102c5c948318bea 0x6c36d821101a6 0xa7a00dc7630042 0x88c3ef429f92ee)) (q (w 0xfdc3b9877508ee 0x27ac0028021053e 0x1504082422392ee 0x133446682230c1e) (w 0x29bc02c86850cf2 0x1fbc396823d01e6 0x88e2d387e512ee 0x14143ef843b06d1))) (q (q (w 0x19e4266849901a6 0x8f407980590d0a 0x1f944bb87ef0e5a 0x1f7a14fc0210b4e) (w 0xfdc069877308ee 0x4142a0829f13be 0x29bc3428679099a 0x8f402c81e701e6)) (q (w 0x1f9c3cd87ef0e5a 0x842d387e512ee 0x97447141058446 0x233408242239196) (w 0x84111897714de 0x169c3f287ef0e5a 0x1a1411e805901e6 0x1412082c4cd0cf2)))) (q (q (q (w 0x9764f586f510c2 0x1de412e84190a09 0x15f43d987b50e2a 0x41422c845b07e2) (w 0x3cc5378685099a 0x25dc3f7872d047a 0x41601085a70fca 0x23f446787430625)) (q (w 0xd5c37886a10526 0x1c5c13986f7020e 0x7dc12587130e36 0x7bc282803d007e) (w 0xf6073800513d6 0x141417d80f10671 0x15e41a7847d007a 0x8411181050af6))) (q (q (w 0x79c3428679099a 0x1fbc396826114de 0x1f944bb87e70ffa 0x8f402c80f30b4e) (w 0xfd462b87e2807b 0x2354417885105da 0x1e6c01e84e6820b 0x19e426685a70fce)) (q (w 0x14142088734807b 0x1a1433c84cd0002 0x1640f380f314de 0x1fbc3968759047a) (w 0x1f944bb87e70f36 0x9ec13a40018b4e 0x84439b83650d62 0xb9c28280ab03ee))))))) (q (q (q (q (q (q (w 0x118c38985410fbe 0x1b6c36786d90846 0x1ff453786790002 0x1cb43f289770fce) (w 0x79c07985a70fde 0x1a14266823d00b2 0x1a1426680f1119a 0x169c3f2897714de)) (q (w 0x187a055c021007a 0x96c19886b10d8a 0x7ac3b187d1073a 0x243c2a087df0846) (w 0x34c4f48b930422 0x141424b80010c62 0x1a1433c84cd0156 0x1640f380f314de))) (q (q (w 0x1ff43f78759047a 0x169c3f289770fce 0x126a000c021007a 0x232c47c86b1069a) (w 0x4304860f107a 0x8f407980590cf2 0x169c3f387fd01ce 0xf5431a8ac48003)) (q (w 0x2654055c3af0d82 0x234c48089571102 0x29bc2bb80f30002 0x6a000c007047a) (w 0x1c542b8877904ba 0x15f43d987b50f72 0x116c1f8802112ee 0x19e4266800108b2)))) (q (q (q (w 0x79c0798a6f0d0a 0x1d643f2823d00b2 0xf42d387ef0e5a 0xf6415487428003) (w 0xf5200dc1e10936 0x1a6c35f410786ee 0x34c5c987df0722 0x19e4477833303d2)) (q (w 0x1fbc3ac857703ce 0x8f402c8a6f0042 0x169c3f289770002 0x862668685007a) (w 0x7c35882df1419 0x1f94304860f1196 0x20c20f4c7e70ffa 0x15c43ef41eb8b52))) (q (q (w 0x34c20c877b16e6 0x15dc0f382bd000a 0x15e42bd87ef0eb2 0x2fc0f4802107e2) (w 0x141433c80e714de 0x169c3f289770002 0x3cc2668685007a 0x2fa002c23d00b2)) (q (w 0xf453780010d8a 0x1411e805901e6 0x169c3f3879b09ce 0xca2000c679099a) (w 0xbb45a68a850fc6 0x264a002c8d5105e 0x8617683a91666 0x1442081e111ce))))) (q (q (q (q (w 0x16407986c5119e 0x16f40738007047a 0x1cfa002c18b0002 0x6c360403d86ee) (w 0x208a069c1e11392 0x414069882d007a 0xf6433687ca81a7 0x22f44f083a9066a)) (q (w 0x14069882b1176 0x29bc2bb80f300b2 0x42de80e7047a 0x34e2bb873a800b) (w 0x125c20787350af9 0x29bc0e387b301a6 0x79c396883f09ce 0x1f1c11e80f300b2))) (q (q (w 0x85c4f487e512ee 0x143f787590002 0x169c3f3879b0d0a 0x302069c679099a) (w 0x11fc0d081a500d2 0xc5c4d5850508f6 0x1c3453784cd0666 0x1cb441f86310dde)) (q (w 0x8f4079805903ce 0x1f944bb87c705c6 0x1fbc3ac821713d2 0x139c06986850b4e) (w 0x433c84cd000a 0x7a42d387e70f36 0x1a1433c84cd0b4e 0x16073823d01e6)))) (q (q (q (w 0x5bc29c89ab1265 0x1b3c38981f700aa 0x1f1c4f4883f05c6 0x1f943ac872d12ee) (w 0x265410b85a70fde 0x141308845017e 0x1a1426680e70002 0x1640f380f314de)) (q (w 0x65de8007047a 0x1f5a002c6c51081 0x1b1c0004007801a 0x611e80010576) (w 0x34034c0130f75 0x2fe26084bb1426 0x3400980110f85 0x15642b387710183))) (q (q (w 0x402c882881a7 0x3ce33486ba80b3 0x218a06ac17101a9 0x233c43e810313de) (w 0x5c61ba8296820b 0xf520d2c3d907b6 0xb543a181c7852e 0x218a0d2c1a505a2)) (q (w 0x210464480f906ee 0x3e45e341e981ce 0x7a2111c8451912 0x39c11180590d8a) (w 0x8943a141e980b2 0x13340f482428447 0x1442241e98cf2 0x4c0088006800b)))))) (q (q (q (q (q (w 0xf6c16a8296800f 0x3fc5ae425b87aa 0x9860f4825d800a 0x1e6c3f38cb316b9) (w 0x13340f4826109d6 0x110a0f4c6850cf2 0x4616405780ae 0x9d614b86be84c3)) (q (w 0x322418783750cda 0x9ee07385770402 0x1e6c4bb8b5309cd 0x28943f387e5125e) (w 0x218c0ea81050b4e 0x19e426688cf0206 0x54c0f385770d0a 0x7a4130827b01ce))) (q (q (w 0xa7e36288d2820b 0x1b1444089ef10cd 0x1bac27342bb8aee 0x1f9c3f2879b12ee) (w 0x2fa45128ccf1266 0x133415d85790d8a 0x54c0f386850cf2 0x4140f0829f0206)) (q (w 0x7a413080e704f6 0x8043f88742820b 0x9863ac8a2a83d3 0x4145de427b8fde) (w 0xeec1344105968e 0x271c1e8429f8266 0x2f64081871e8577 0x15ac51942bd8d56)))) (q (q (q (w 0x90c07382bd1936 0x1640828679099a 0x34009879480b3 0xa5c4e383d88487) (w 0x96c1be836f057b 0x15ac42542e383c2 0x6c44f810305f7 0x1e6c36084eb01ce)) (q (w 0x169c2d587e7052e 0xcc60008679099a 0x16ac4e3829707a5 0xcc2199c3790b9a) (w 0x164082857705c6 0xcc62e689c680b3 0xe7c4e3425984b2 0x2bfa19cc3db07aa))) (q (q (w 0xce41b787d9138e 0xd5e17788c0869f 0xef43a743498692 0x3224427834906cb) (w 0x228c2bb83590693 0x224a1acc0e70002 0xd661ac88bd0206 0x4c405a81ad0365)) (q (w 0x6b639c83b2816b 0x13341ac88a509d5 0x16408286790d0a 0xc9c0d480de80b3) (w 0x9a413782f30696 0x41604c803681bf 0x6a610086031875 0x1a21acc5f70881))))) (q (q (q (q (w 0x162034c00d0022 0x1884656436996ee 0xf461c28c88873b 0x31da1fac22704a5) (w 0xd2445a43f7877a 0x1e6c27580e70d96 0x19e426685a70fce 0x1641e085770002)) (q (w 0x1e6c62f440b86d2 0x13342d387e713c6 0x15dc20582ed0cf2 0x210407f88ce8817) (w 0x208c081882a8823 0xef456944239466 0x110631486c08877 0x9e602c840b04f1))) (q (q (w 0x2aaa205c6cb1169 0xda413c81030d96 0x169c3f3879b09d6 0x166266867900b2) (w 0x24ba13cc1d710c5 0x28e21b4c8b5144a 0x76c0d244598402 0x11de4f6882e88b7)) (q (w 0xcaa23dc20106b1 0x14e40b5447d8456 0xdec15e44998112 0x76c15ec25b06da) (w 0x1a140dc8cc086f7 0x139e16a8a2c8937 0x22e445088b310d1 0xedc1d8826e8a83)))) (q (q (q (w 0x5f60be82ba8763 0x37a15dc71f105d 0xea41e982d105aa 0x129c25486ba81bf) (w 0xecc13443b78866 0x15c654b882c84d3 0x15f643180f91081 0x1d0c06f84e707a5)) (q (w 0xea45818225034a 0x16453744e785da 0x169e242845080b3 0x352307c69d0a89) (w 0x1f9465940d585ca 0x5f63bb817c85cb 0x187e1d482d507b1 0x1a2318c1e10fc1))) (q (q (w 0x1a8641084bf098a 0x9ba121c0110485 0x3e45ac46cf873e 0x88614d82208dd7) (w 0x9ba37ac22d064d 0x271c12b46f78696 0x1c5610085cd0c06 0x1c5e038813102cd)) (q (w 0x2792367c3a50d9d 0xfcc673471b8a72 0x213c152824e8e3f 0x8bc2fb82528e6b) (w 0x1d8e07f88408e77 0x7d23b9c7d907a9 0x170c4a7427784ee 0x1834305820f045a)))))))))) (q (q (q (w 0x1de636289588eeb 0x1c6402c477b80b2 0x1c6419988f88e33 0x4458877b12c2) (w 0x1dda199c0591196 0x1dee19c879305a2 0xb84667801f0fc9 0x1dd43e382e4803f)) (q (w 0x7c47188f91606 0x23e419a866d0cf2 0x445885770e32 0x1a14199801f11c6) (w 0x29bc02c84cd0cf2 0x2d941b1879c8003 0x50c09e891e803f 0xb965c685d680b3))) (q (q (w 0xcce43280f91085 0x16ea302c5370c09 0xa0c1d947199546 0xd9a3bac327049e) (w 0x1b9c01d479d8fee 0x211c07c88248077 0x1dee0ed877a8dcf 0x247a184c3090e69)) (w 0x45408587f708fa 0x23ecc7305da 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,1491011),(2,138548666638360),(3,981897982156111924),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(12,10920940892388331790341),(13,8818412966427000774804),(15,309521886338974375509729124381),(16,8486371569251938271392),(18,7674638256168252850309),(21,954875284611965065),(22,3456776136663042996694436503304038080326025220),(26,108312969494662),(29,1338772745269375909794621639671812),(30,869295345544437908),(41,67103352950436192794558599),(43,99135754491495030974455815),(44,9150409306713055330424),(52,1135026966690889852),(53,972894630990749843),(85,69823657306407806503739516),(89,71939277553794800009076881),(90,4503234736435614099234905578946695),(91,131401304367238),(94,139102046625904),(95,1135026966892191868),(96,1035947774888738918),(105,1139532765340762214),(106,130869245478019521155596307),(111,619034704295329509908898128024),(114,15385107008019447037972),(119,15237379929192672763923),(121,15973769438),(122,10330320812410021150725),(130,59243416400319521383055493),(131,869299193835159709),(145,954848893111279751),(146,954862087519273109),(148,99517144965267),(154,8523395679932774604953),(176,8523364151435908554902),(184,106115691421877),(190,477902285560816614956411887771),(193,118761685426323),(196,118210990121095),(198,792301272474824569175759085589),(200,1878064822127075348),(203,1130525566757953671),(204,7674566192526900969608),(210,106115020169376),(212,905331289389080724),(214,139101040246967),(215,67102393472023290916814995),(227,106115489956000),(243,548888),(244,8560158548845311369376),(245,1135034113382228164),(246,116010624778388),(250,1315075283132653572),(251,732948758678933967724783665156),(255,8560104494653659848837),(265,2150190453584401461496005454520324),(271,954862087519248519),(272,10847144917140509089798),(273,7121294493398921978023),(289,981897982156013608),(300,1139516820744904864),(301,106115489931424),(302,9297969744653545283605),(304,1950106471568433205),(305,32038895686789422668677150),(308,100616858050710),(310,8191322751510859006111),(311,12483674284),(314,137453853221036),(315,1315084628981489668),(316,88520954609692),(317,1697904892435685429),(319,1261054627659587589),(322,1035950524204638342),(327,16913375373),(330,1531290399598616596),(331,12953575596),(332,7261870196598804012843447135625254),(334,106115691282591),(335,824253301151490201),(336,139103724880047),(347,71937838568131166416920721),(349,684615317376630808),(350,106114214789277),(352,981902380337037398),(353,139101643276316),(359,277330607695589446404865884176),(365,89464347903039054343864345),(369,139101174309017),(370,70126220951341722898841734),(373,1139520661719793694),(381,139099495530524),(382,1387141674136010772),(385,1040449724912705683),(387,9150274193224595308596),(388,626455393059973521956687487112),(395,170428463505446),(399,170437120548902),(408,106115020234921),(409,9150287705672744869909),(410,137453853221047),(411,2150158273491421285300415744196626),(412,869298094457823392),(417,118210789040281),(419,1544799547535319090),(420,76472749309785218502434964),(423,1139516820879122592),(425,14027448510),(427,76472749309785218502516894),(428,127006747730084),(434,139103120515231),(435,100617462055062),(436,5903647235701421441064),(445,12953395357),(449,1139538264241643693),(451,864795044384989340),(452,1135012671898681500),(455,35062058781549237465686036),(458,11437445232199360462895),(462,9335119974269313024024),(464,1040435979809554582),(472,105015642783903),(473,12819292332),(475,1126026365042745478),(488,1139510222869733524),(494,824258248282652820),(499,108311694327940),(500,109411205955716),(501,116008275722372),(502,124804368744580),(506,8560077473055761301639),(507,999895335282401430),(515,954875284611965060),(517,92367097438248),(518,108203214796074095909396553),(520,810731503327289365),(524,12027736546106405347334),(529,810733705034899477),(532,8191327264457945718919),(534,963883583378350214),(535,1035941177416278150),(536,1035945575462789254),(537,1035945575865442438),(539,106114684543133),(541,1126026915335233695),(544,14899724399),(556,103366375415977),(557,106115020169373),(558,886400735498763035595321565225),(559,138554371571901),(560,103915996954781),(561,15053020595190753755202),(563,112709740839044),(565,18777597050402363529304283675741339692),(566,113809252466820),(568,108203399286036679835312166),(569,120406322233476),(570,15972687935),(571,105563317805080),(573,127006747828393),(574,9150409318808891367544),(584,118210990170247),(586,9335119953376042066052),(588,905316444102901908),(589,299616552193145448315199102996),(590,129661352860747545828704270),(600,139100905988277),(617,302084875858032722286481743892),(625,981902380739747986),(627,7896075758893232627864),(628,186922681532436),(632,106114684543129),(640,188022797295686),(643,11363577188362450542617),(648,16980304062),(652,118211795820692),(653,977398225181523992),(658,13872496543863465910313),(660,8523395679382683246727),(666,252559716987521837668862312452),(671,1135034664614461636),(672,756672910743371806),(674,15385134048311459332122),(680,117111478493331),(696,6715317487940734992405),(702,702645112270397461),(709,972891332455694495),(723,71637415024765417651994760),(725,16980123821),(728,8597155632980245651604),(742,106115422920873),(768,1860043276791988297),(770,16711753897),(775,15385147559110341443610),(776,1261024939771830280),(777,1878064821992833044),(778,1261054628464893960),(779,299617156656046268773577433113),(782,20771479616327491572077834781940203566),(783,869295345007665312),(787,138554371571884),(791,1648379043718479918),(792,139101174423705),(797,131407076245678),(798,114852565098911132782813244),(819,126035018231867610875183154),(844,16711876777),(848,1135026966891560976),(858,1139534963693559972),(870,1139472284080578581),(871,106115691372716),(872,1878064821992833092),(873,1787965337157812228),(874,129757942939685),(875,15237379927543069704211),(876,1823994134176776196),(877,1842008532686258180),(878,959366236768223379),(879,3800452665382795665449),(880,3514653),(881,3547445),(882,1860051520981450790),(883,5829873772402676318229),(885,102763306898245296610058265),(886,3481873),(887,3547409),(888,1751958533056086060),(889,1769972931565568044),(890,1040435979809603753),(891,75564874335436931207626906),(894,2629913),(896,3514649),(897,3547417),(898,3318043),(899,3481959),(900,3416349),(901,689132664120836148),(902,3547421),(903,3547423),(904,891803993201492040),(906,905329640121639048),(907,6235720160275651002503),(908,76170886807767536089759877),(909,905324141154082951),(910,3350821),(911,2150158272886700121074969509773318),(913,106115154460822),(916,3481897),(918,3547433),(919,105561505865835),(920,119860794368133),(921,1783483730447679532),(923,1819512527466643500),(924,16980082861),(925,1040424433662099591),(926,26296534901074886576562205),(927,103366375415956),(928,15384967400829514850324),(929,106115557138606),(931,2531609),(932,3121461),(933,1261096415543894036),(935,16980361406),(936,2548009),(940,3547447),(941,9150648020036314529956),(942,9298028307393566179382),(943,8560329705973257527431),(944,1139523969113595969),(945,684608721716158485),(946,7933005268139679883414),(948,11400380605617169367072),(949,11437373174605322436639),(951,3547457),(952,9335092954871377789040),(953,1139516821348925600),(954,57128497286855859746668680),(955,106115557081245),(956,8389599339),(957,106115154387101),(958,3318087),(959,544987237797502996),(960,869295345343234198),(963,1481749154430074950),(964,3514697),(966,139101174407328),(967,999919528296767623),(968,262473212563341868572330221634),(969,869295345208918173),(970,756685010740740136),(971,900800198816596040),(973,3416405),(974,74960153139684087350460536),(976,3514709),(978,2810153),(981,257522661221316976362241056806),(983,972895730971967647),(984,954843394345042004),(987,864771401797632064),(989,1134987379439861884),(990,80273342496880),(991,10330307299411780313096),(992,819735405523927094),(993,1035908187637710950),(994,684627416702812184),(995,3383655),(999,2941239),(1001,105015844151461),(1003,810728206269186100),(1004,139101174472878),(1005,3481969),(1006,657604719426961424),(1008,139101174423712),(1012,16980492478),(1017,419247152002633912475140212974033521770502),(1018,1117012568181407864),(1019,9150409303414520447096),(1020,15237506058024617959494),(1022,3416445),(1023,4706091024657542299553403883536518),(1024,106115489980583),(1026,999917878424895633),(1027,900803498021822473),(1028,93998336402091954316001318),(1029,756683907134595081),(1033,14966947975),(1043,106115154288793),(1049,36574359943351278141587476),(1060,1860038328989442086),(1063,139100905971886),(1065,569519521424225367597751271558),(1066,99517144924307),(1080,711649014467035166),(1089,9150490359409638965264),(1090,74960817064825511073480744),(1091,99135754491495030840434713),(1092,103369909891609126480044117),(1093,139103120777415),(1094,100617260728470),(1095,89464348038143194538647559),(1096,5132068671074418692135377921409044),(1097,139101106339868),(1098,117110136447123),(1099,255041945254959775914255392788),(1100,35666780058377317022638100),(1101,7261870196599025378302320429162534),(1102,136354877857879),(1107,8486403092793753395252),(1113,16980041887),(1119,999919528296767638),(1120,9335052405979909374110),(1131,139102650900663),(1132,983027758704023976658424315908),(1138,238045945298952),(1149,8296352314547516503271453585719300),(1153,8560329682331811217544),(1154,959366238378991749),(1155,886400735498763035597200875593),(1156,1540297599323136085),(1158,139103389237426),(1160,287228385649131817761157406740),(1162,7969898751338826875015),(1163,138004749852849),(1165,1130525565012910257),(1167,1116972980930379896),(1169,122058744250528),(1174,89464348038150891925479432),(1181,122057469034655),(1187,126452159528988),(1192,869299193835159697),(1197,8120705052),(1199,66524815999006),(1201,869298094457749649),(1205,1035927977974374454),(1206,104465887043734),(1207,1540295950055694421),(1208,106115489857681),(1209,869294245831483545),(1210,972895731106570438),(1211,3383639),(1212,3383607),(1213,35666447904377508301373465),(1214,15973728467),(1215,2810137),(1216,188022797295667),(1217,1396180759832092725),(1218,1531287650819547156),(1219,1540278906820018231),(1220,1540278907021344823),(1221,118211393167510),(1222,7969952822025367494789),(1223,93091568025196665124397081),(1224,11363568183911840456729),(1225,8486358058452854882472),(1226,1134995625105424414),(1227,972864940955320456),(1228,869295345141883030),(1229,119307280253000),(1230,119305065267224),(1231,4280108543696695795732),(1232,1116981226327506974),(1233,12654988898856275050516),(1234,36573474423088291454156820),(1235,1121524412534292534),(1236,103669742931986839857840166),(1237,1540287703248683081),(1238,959376134184804486),(1239,100616455315606),(1240,100617260621974),(1241,1049422284114690072),(1242,1062973770363863209),(1243,8560329705974398525606),(1244,7084351452459381030966),(1245,8523368657784919367830),(1246,106115355779217),(1247,16980476092),(1248,11363716799950899027988),(1249,118210990096519),(1250,14429986975),(1251,106115355779241),(1252,869299743590973588),(1253,17613609726801645310645872814238875652),(1254,117110606307475),(1255,106114684674208),(1256,106113543618702),(1257,104465886789779),(1258,8043748802220925706372),(1259,3416373),(1260,10367592619970448998420),(1261,999919528229519510),(1262,12581201904967103053844),(1263,56494542790847540654227119236110663684),(1265,122058073063596),(1266,7969898763983680381063),(1267,1139516820744962201),(1268,1396180759362191379),(1271,122058743996573),(1272,972894631594893460),(1273,1044959372391325892),(1274,2531625),(1275,1044959372659728548),(1276,11363716812595618291732),(1277,16980492510),(1278,262468981064678267941168398340),(1279,103366375415981),(1280,139101174423697),(1281,9298226493818341236872),(1282,7121303503347090104497),(1283,100617461989524),(1284,1139538264241840324),(1285,1139538264241840292),(1287,11437512784544503603238),(1288,103366241173677),(1289,119860794826887),(1290,1126024165750956215),(1291,3514711),(1292,2810167),(1293,26297272838392927807021076),(1295,127558517030949),(1296,1139534965237235890),(1297,127549993164837),(1298,905316444572688532),(1299,1121527164670107874),(1300,869299193499615293),(1301,1396163717401862197),(1302,16845750444),(1303,1544799547065516070),(1304,106114684666013),(1305,810733700538114069),(1306,13909367495866578141204),(1307,477901076598062975933941399685),(1308,103366375415972),(1309,15975348768584749072392),(1310,1040433780048076967),(1311,11363577185613537116185),(1312,7969808679346279424133),(1313,99135754459968184181399577),(1314,7969961813278951940243),(1317,1044959372122628260),(1318,7379400237759766667285),(1319,103366375415941),(1320,99517749108884),(1321,11363577184513824161817),(1322,3481929),(1323,257515709381291294091886362632),(1324,12885893227),(1325,1139538264241578148),(1326,841869352750263210856522858516),(1327,2793753),(1328,2810165),(1329,2433305),(1330,3210102802481504731174),(1331,972894631594926228),(1333,4280027476151066894356),(1334,1265575272670445588),(1336,10367592616121956859924),(1337,1396180759362314278),(1338,1044959372659425413),(1339,1130533811484336284),(1340,7674638256168252850185),(1341,180871810457608),(1342,4353954070635114831892),(1343,124258908332187),(1344,14462706763836066160646),(1345,136904633532440),(1347,99517748904069),(1348,972895731307806868),(1349,257506036793998641153001553928),(1350,89464679944432381115809817),(1351,16711876809),(1352,2040009),(1353,959372833770864776),(1356,12544348967910376710169),(1357,1697921934396112934),(1360,2040023),(1362,99136086640974748803276808),(1363,386578382675346380550001040468561434411025),(1364,2040021),(1366,136904701427878),(1367,963857191877664901),(1368,8523413684433733386406),(1369,869295344672047248),(1370,8818412966426128416912),(1371,136902083264576),(1372,120411020517574),(1373,972895730301067411),(1374,9150553435095270719608),(1375,869294245495963796),(1376,137453383458999),(1377,900799093062967305),(1378,869298644079460476),(1379,2040039),(1381,136353804632183),(1382,16778772639),(1383,129757540024389),(1384,35061985084629539998564360),(1387,109413689344135),(1388,74960337616136971368841336),(1389,1878067570906144788),(1390,1116958685332824105),(1391,1071984270166646959),(1392,569517707998579924663146971289),(1393,972869339471618183),(1394,2039961),(1396,869295345141809302),(1397,118211594469526),(1398,1071983720074371111),(1399,16711999704),(1400,972865490711134341),(1401,846776246755106969),(1402,869299193432563872),(1403,16778797215),(1404,1040435979809603759),(1405,1004422026868801712),(1406,1040437629077045417),(1408,9224218816401206665373),(1409,106115154460838),(1410,106115154485414),(1411,7674714824508743729288),(1412,855784546662260883),(1413,138552693170293),(1414,819750800968704151),(1415,105014636109975),(1416,58337533809459526922141820),(1417,963880278937100359),(1418,103366241132692),(1419,130857387614409),(1420,1531305795311542354),(1421,1044962122310688903),(1423,106115624206489),(1425,124807187701924),(1426,99136086640974748669059080),(1427,124806717800596),(1428,968391031027835033),(1429,137451705606319),(1430,118761685827734),(1431,99135754491495030840434705),(1432,106113610014781),(1434,1040432131183132807),(1435,106115154444448),(1436,257522661221316978011508498470),(1437,673463561658670725436381659143),(1438,9298023808193663434908),(1439,131403921899695),(1440,139100503294127),(1441,100617462079638),(1442,1134986279256465449),(1444,118761685926038),(1445,963870386419851397),(1446,99517748945029),(1447,7969952822021810364549),(1450,106115154485398),(1451,104465887043719),(1456,106115490046112),(1457,999917878961823879),(1458,1531270608053510173),(1459,1135011022027219100),(1460,7047444454062500708488),(1461,106115154362518),(1462,71939277549292849649205350),(1464,11438107347660474605618),(1466,138546787590209),(1467,16912425025),(1468,109959283810345),(1469,138004548583588),(1471,1531292598487629844),(1472,103366241173637),(1473,382843353869525012),(1474,16711868629),(1477,16778125407),(1479,7932901679850289528979),(1480,9150454357554480742416),(1482,968380035039117471),(1483,968380035039142047),(1484,299617157098853683939135242248),(1485,106115690315806),(1486,1261054627055607827),(1487,9150589481488167305336),(1488,35061984994570192304676884),(1489,1396180761241436215),(1491,139102650900639),(1492,118761685434515),(1493,999917878961578119),(1494,65289669037080275546341511),(1495,972895731106570441),(1496,981897982156210240),(1497,11437512780695877263367),(1498,62871559003799854209179781),(1499,869298093987979421),(1500,1040451924943102153),(1501,9150553421901131186296),(1503,11363433064927097757716),(1504,108203214755541697383784486),(1505,9298127387684947132540),(1507,869298644079050780),(1508,1139516820879220884),(1509,1697874653382606856),(1510,36574359997418661516353544),(1514,1139516820879220900),(1515,106115490046128),(1517,99135754491495030974652441),(1518,1261030437799796743),(1519,139103120662711),(1520,76170185763930494244798588),(1521,999917878961922198),(1522,1693419988264484949),(1525,10367538587771379154952),(1526,959372835784401053),(1527,89464348038150891455676424),(1528,15680200863405396230152),(1529,1071984270166966470),(1530,1932061834005872648),(1531,31433842382079912250122248),(1532,1126021966526472382),(1534,138000857333908),(1535,869294244891959444),(1536,108202698242201285109932073),(1537,119860593524848),(1538,252563344724350999821138575364),(1539,968391031363379333),(1540,70126220951332925597876358),(1541,8560262142083443769477),(1542,7969952822025031950483),(1543,137454390329550),(1544,139103657771214),(1545,16980222140),(1546,905316444572688534),(1547,8191327264457543311495),(1548,118211661054084),(1549,12544348966810663755801),(1550,869295345343258793),(1551,1396151622304055327),(1552,1261043631872221192),(1553,981902380739747991),(1554,16711868569),(1555,999917878425231520),(1556,7969898762884168753285),(1557,92367366332456),(1559,14020088509751603388476),(1560,139104999669933),(1562,7785431306752970793092),(1563,1531289302033145876),(1564,972865490711117959),(1566,130857387352233),(1567,16980099167),(1568,756671264898752552),(1569,8560194570494699405465),(1570,129757943226564),(1571,117110136520837),(1572,131407076384942),(1573,1540287703718486089),(1574,8486358058453056209064),(1576,10810269458237556883522),(1579,99517748977797),(1580,106115020243117),(1581,53198824209243672341971077),(1584,100617462063261),(1585,28412966877248818111520788),(1587,3088695),(1588,137454457340082),(1589,887312492832915590),(1590,1261037034869596185),(1591,2039913),(1592,15973466271),(1593,100617462030484),(1594,12581201908815595192340),(1596,972894630990479507),(1597,28412966877248818111553561),(1598,1135023667215736916),(1599,1135043458425094257),(1600,287227781075519014810425696276),(1601,1396220895764602930),(1602,1044962120633229447),(1603,1044962122311262409),(1604,103366241099924),(1605,15973605566),(1606,138555109671032),(1607,7969930299079226622085),(1608,1261054628464951321),(1609,262470492037476332790507159556),(1610,8043649714781443809426),(1611,981901280825409620),(1613,1139516820744904852),(1614,93091568137790504300855325),(1615,999917878962176135),(1616,8523395679932774531204),(1617,103366643851433),(1618,591805464962424588981524570308),(1619,127006882062505),(1620,170432154550327),(1621,999917878961954963),(1624,126451958227017),(1625,1693419988264484917),(1626,1261037034802487321),(1627,1017926228882333860),(1628,1022632168554671295363698581542),(1629,16040902799),(1630,1072180899965941583060912234534),(1631,12751593567),(1632,36574359997418661516353556),(1633,1067469673342738564),(1634,5497661222499459457109),(1635,8781650096413811916950),(1636,2039977),(1637,113945612425733335698300966),(1638,124825944802264998271008806),(1639,1693419988130267191),(1640,1391676062236819476),(1641,117112082866324),(1642,1139516820879220905),(1643,1044931881915711621),(1644,711654505246302225),(1645,954848886466486293),(1648,292182262238226999191795867668),(1649,11363577191111095369757),(1650,138551350993009),(1652,959372833770766469),(1653,959377234501771397),(1656,963883583378350217),(1658,1932073379280691225),(1659,972865490711109768),(1660,93696104915640006664953897),(1662,10330316306611035054088),(1663,1396172513494884393),(1664,89464347790445215167488017),(1665,103374595089849083843035191),(1666,13909376504166485573687),(1667,8191327264456335212694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613616,get4 s2613616 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613616 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa9444280d70659 0x180c0ff825104a6 0x8941008c73047a 0x17ee2fd869483ff) (w 0x24c422c81ff109d 0x1cd60fe8a5a83ff 0x4c448f47b38ce2 0x156c3fa412b8256)) (q (w 0x9bc5168b008263 0x1ee64d489868f6b 0x42c08a80b5123d 0x1f2e0e28a6a816b) (w 0x1f4642188650666 0x247a3efc1910ea5 0x59e38b816700fa 0x15403187151261))) (q (q (w 0x1f8e2b387f48e2f 0xd261a485890b02 0x1fc62e689c713cd 0x1fd21c2c38515e5) (w 0x15642b38597016a 0x45448f8071132e 0xe1409481cf02ce 0x296c13740b58402)) (q (w 0x2d609580b482cf 0x213c6518b2302cd 0x4ae12982570546 0x59e10080890c06) (w 0xd961898365109d 0xfd20dac2b50369 0xcc1f3826f110a 0xc2c2db8a5b05e2)))) (q (q (q (w 0x8f465183131646 0x24c21c2c6030402 0x330c2da43f582ce 0xde41b288c08b2f) (w 0x4aa1b2c31306e6 0x23943d6412b8402 0x16d40198cc29063 0x7e4137483f8b6e)) (q (w 0x211e186831305de 0xf9a30ec61b0c39 0x4a0d4c1a910aa 0x32a242ac55b0ad2) (w 0x572430c6f912f2 0x423e48a597d6 0x332400088e91086 0x1aac2738c8c88fb))) (q (q (w 0x139e000815309f6 0x1162300c6010df1 0x23a427389690962 0x11f623e8cc90002) (w 0x1aac00083c11919 0x207c38b8ad089cf 0x7840f188430666 0x23fc22d81a5036e)) (q (w 0x4266867d09ce 0x139e31989fa88b7 0xc2c31483090d81 0x193c1ab8707120e) (w 0x267c40987a9041e 0x159c20789ab0f56 0x1c439d839712aa 0x45405a891f10fe))))) (q (q (q (q (w 0x804094834901ce 0x43468315099a 0x44b483f50782 0x16a42fb883e816b) (w 0x4a6498840f12aa 0xe5c36081b510fd 0x35c06c83c70722 0x220c0408885059a)) (q (w 0xe14095834d109e 0x8041b281290c06 0x5642bb87010eda 0xccc0e28c7b1436) (w 0x8f427280b51086 0x25942b58865062a 0x1fd205ac00112d2 0x1aec2ac85670c66))) (q (q (w 0x15dc4aa80d98d46 0x1be44bb896f1356 0x4a6266806302ae 0x207c09483851261) (w 0x6dc0ed81e30666 0x1fc412c83791086 0x116c4b480b511fe 0x2d6000847d0d1a)) (q (w 0x1fd2094c5690261 0x20fa098c5810b12 0x2d20dacc891646 0x70c53540b59992) (w 0x466488d084b3 0x159c00340b5816a 0x16c0ad43098ab2 0x115c24f84328693)))) (q (q (q (w 0x1f7c515445b88a6 0x104413c836888fb 0xffc2dd427981ce 0x26121b4c6030406) (w 0x1cee3a687178f42 0x240c22d47f18a0e 0x1fdc09b820307fe 0xfa2441c0890c06)) (q (w 0xa8c11d48c195ae 0x2396107831c919b 0x23be09e81430f75 0x3232131c29b04c5) (w 0x2bf4624429b8002 0x28b417983350d7a 0x2d9c1d4861f071a 0xce617c877b0672))) (q (q (w 0x13c42c682d51275 0xf2451686be921f 0x2c9440f499785aa 0x83c12780550106) (w 0x265c1ec83910642 0x29f42bb8579066e 0x243c43f898901aa 0x25dc52a830503de)) (q (w 0x1e643cf87590dc6 0xd340818b650f46 0xaf412d886516ce 0xce44748acb05c2) (w 0xbe426684fb03c2 0x2594421891d0d02 0xc1600080b50536 0x2d9c10f890f02a1)))))) (q (q (q (q (q (w 0xce467b82bd04b6 0x26740f08c15144a 0x22417c84fb09ca 0x2d418288431262) (w 0x29aa0a8c29b0002 0x18c56842bd8372 0x15dc19a88e8860b 0x1fd43538af6866f)) (q (w 0x74c2d1848306a6 0x6c2487c3af0b1a 0x4a431c84af02fa 0xebc2c686c103a6) (w 0x141c19c88e882fb 0x2d941b187a30dc6 0x13340e9817d10ca 0x54414d8969016a))) (q (q (w 0x684130417d8002 0x13ac53e8a6b0f46 0x98607f8681099a 0xdec19cc2bd10c9) (w 0x21fc07f8681099a 0x54414d800102fa 0x7040ac4151816a 0xa6e1c883c682fb)) (q (w 0x265e02a840908a1 0x23824d4c12d0655 0x1fc24f0c6890d1a 0x5423f8c0ff0d02) (w 0xd8413141519992 0x279e3bb825a84c7 0x27ae0ea877707b5 0xf624f3c1d513cd)))) (q (q (q (w 0x7544f383ad05a2 0x105c20a8c9293cf 0x28363018c8493db 0x133418d86130ea5) (w 0x25ba50ec2e10d02 0x15643f14347868e 0x156425187f48fc7 0x291e4ce85670b46)) (q (w 0x1fd2524c2e311fd 0x26742b3858b0ab2 0x15ac4324a5b9262 0x2d4537c10314d3) (w 0x26fa542c00102a2 0xc8c19286230eea 0x1f4101874f0766 0xc8e2bb88e90fee))) (q (q (w 0x21943baccd119c5 0xb8434084cd0ad6 0xe5c50e43238646 0x18cc4aa4a1d8d1a) (w 0x15642b3899f0fea 0x15dc60a893113f6 0x2544f64a958002 0x25540ca85050122)) (q (w 0x1c3406a8977113a 0x1fd43d187990c66 0x27ec2ac856709d6 0x207c43f835b0af2) (w 0x75c0ef81cf10ca 0x1a042668a95036e 0x4421891d016a 0x2a14191857702a2))))) (q (q (q (q (w 0x40a88843016a 0x210c0e78a5a81ab 0x22743198c3c8647 0x15642b38a7d0fea) (w 0x1a042b588650206 0x29a24f6c00111d2 0x25bc3d686e319c6 0x1dd252dc2e10d1a)) (q (w 0x1a042b588650206 0x35452d89ec8eeb 0x29240008151016a 0x356000884302a2) (w 0x5424f6c8b311d1 0x1a0426687d10ad6 0x405a80d502a6 0x1eb437185069493))) (q (q (w 0x318c4b783470786 0xd1e170868d01fe 0x71467187471921 0x13343ba43c385c2) (w 0x15dc5ef4a5b85c2 0xd3c2cc8bde950b 0x452488ff02a2 0xb641c88a28952b)) (q (w 0x1b8c40f8a2b0a0e 0x21943d181c30eb2 0x74c2b58a6b09d6 0x28a607f8681099a) (w 0x986514826110fd 0x2a54514c8e91596 0x2d406a815109f6 0x3560008a4911fe)))) (q (q (q (w 0x37e1a786a301bd 0x21e20a8c681133d 0x7045354a959166 0x3fc34084cd152f) (w 0x2a7e2b58422953b 0x1a3407f868114f9 0x29760f78a5c9547 0x13aa517ca2f0a05)) (q (w 0x2b1c41d4aab8d02 0x27742754ac995ca 0x2b4e2f988e093bb 0x2aaa56ac0651649) (w 0xa5a573c7a70f36 0x2bfe35f8af38b56 0x1a52580c2f9153d 0x13fa4d9c68f1366))) (q (q (w 0xa5c3a7857715ce 0x2b24344840f0b56 0x2b942668b011366 0x1af4256874e9367) (w 0xd0433a4ae78d46 0x9bc2a385490d7e 0x26fc60986231762 0x2b9441743418d46)) (q (w 0xaea4d9c9b30a93 0x26ce4d986ab15ca 0x11f607f868108f9 0x28fc381823f02b5) (w 0x25bc39d8a2f0f5a 0x3fc34084cd05c2 0x1cee418896e847f 0x2b0a580c6290c95))))))) (q (q (q (q (q (q (w 0x20c44d54b1d9402 0xf7e1ef871e9063 0x28ba38fc0671061 0x133410b8a7d0ca6) (w 0x2cce0dc88989643 0x28ca3f9cbbf0fe5 0x1a5a3c37f06f2 0x28cc14b855f15ce)) (q (w 0x1a542d78312800f 0x1adc2468623000e 0x1e5a380e70d46 0x11f41c88c3f047d) (w 0x2b4a11fc9b30d1a 0x1f824d3c9a70e3e 0x269e4d38bdf0b36 0x3fc11f86970d2a))) (q (q (w 0x31ea11fc9b3099a 0x21343a781b90aee 0x2bdc2b5829710d6 0x167c3c64ad38d46) (w 0x16ac5698b478d2e 0x269a569c23f1366 0x2b4c34b8695000e 0x1e11f89b3099a)) (q (w 0x1a0417087df0639 0x1e6c2668aaa847f 0x3e40dc81590df6 0x2bdc434856b1096) (w 0x2d1c44f49a78d46 0x26cc6648007134e 0x168c29b88f0800f 0x20440ad84bf00ce)))) (q (q (q (w 0x1e8c0db81c30e06 0x15642758a6b1762 0x294a4d3c5671126 0x1e6c2f985a914ba) (w 0x196437d88f713ae 0x19c39d815b1062 0x228c2668a9111e2 0x33244d980ff0d02)) (q (w 0x15dc4d34a53800e 0x1a0445184cd14a6 0x1c66489b301fe 0x18cc4278340934f) (w 0x213c39c893a8683 0x56a39cc74f077a 0x294e033893b94da 0x228c2668a9111e2))) (q (q (w 0x29762b5885101f2 0x16a44fd82a10681 0x20c439d88f70aee 0x193454888f100ce) (w 0x15ac42880f914ba 0x332445189b3099a 0x1e00389a7117a 0x241a11fc0ff047d)) (q (w 0x14dc46d42a18d12 0x241e144820c8683 0x26fc24685470fe9 0x1fa457386350fb2) (w 0x269e2d582970e9e 0x1c00089b392aa 0x16cc24a85b694bb 0x26ce00389b2892b))))) (q (q (q (q (w 0x16da536c5ef12c9 0x175a555c3ff0416 0x80441f4ad3809a 0x17bc45b85a91912) (w 0x21025a3c4350bba 0x26fa5a8c8290bda 0x18d43ec8547073a 0xa5c3a787e915ce)) (q (w 0x22a21cec83b0b56 0x17b443145ab96f2 0xbcc1934b539096 0x2d6e4e3825496b3) (w 0x22bc5aec5ed12a5 0x2f657380bc96bf 0x2b9c2af85730485 0x125205ec0bd0bda))) (q (q (w 0x44009800d07ce 0x2bcc3a78ae70a8e 0x17742d489bf091a 0x1f6431a87e8892b) (w 0x125624a854795e6 0x12522afc6350ba9 0x22ba2b9c2f905c6 0xe742b98b5d05c6)) (q (w 0x227a1cec9b314ba 0x1e322b9c8cf0bda 0x2d7c24a878d83c2 0x1aac1ce82bb05c6) (w 0x210215dc9b314ba 0xd621cec8b505c6 0x291a1acc3ff0406 0x28bc2bb86c103c2)))) (q (q (q (w 0xb845798a479086 0x22dc34484cd042e 0x18ea52ec95d01aa 0xf4c57387e90552) (w 0x16f452e88e90752 0x29743c688d094bb 0x78412d478d9086 0x1e3456e88b71086)) (q (w 0xe7212dc0070576 0xe7600085e70bbe 0x291a12dc2bb04b6 0x1a24266821705c2) (w 0x1e3431888e88f1b 0xaec06a88b7052e 0x2344421895d06fa 0x96e003825b06f2))) (q (q (w 0x96c56e82e3116d 0x96e00388430576 0x2560ca8095154d 0x96e15d839d04b5) (w 0x784171caf307a9 0x1e362f08964873b 0x210a523c8b701aa 0xc021cec007073a)) (q (w 0xb84032824b13ea 0x23a415c8b91042e 0x17a457987e107b2 0x23440f086810206) (w 0xdfc1bc8865148e 0xaec1ce834d06de 0x1c421895d04b6 0xdbc2f2800086df)))))) (q (q (q (q (q (w 0x29f212dc2bb04b6 0x2f7c2bb86810d12 0x85c11f42bb81fe 0x234415d88e9047f) (w 0xaee003868904b6 0xc721b7c56b0665 0xe76329864f1012 0x31323f0c15306dd)) (q (w 0x202617683a91682 0x23a434487e11641 0x1f862de823d1012 0x13ac3d18cbd0f31) (w 0x1c040ac49f5873a 0x21fc3ab81b9148f 0x1b041c883af062e 0x15ac43289f50c52))) (q (q (w 0x13343f0857706de 0x85c56e868902a6 0x16f411e880911d2 0xaee12d80070576) (w 0x23a4130838511a1 0x13ec15d88b701be 0x1a24003825b02a6 0xaee4d980071262)) (q (w 0x21fa11fc689047d 0x2f7c45985771666 0x26cc344823f11d2 0xdfc432825b1466) (w 0x1c15d837911a2 0xd3c0db8898847f 0x1f8655188e9070b 0x1a8c3f08261066d)))) (q (q (q (w 0x234412d837f1466 0x8fc45b800706f2 0x1c15d89b30d12 0x218c57980bc847f) (w 0x42f6823d01f2 0x2bcc3a740bd8efe 0x2f605e82618aee 0x1e5a15dc49516bd)) (q (w 0xcde009800d0022 0x233c24accc51935 0x22d406f88e71546 0x19e4342815309f6) (w 0x20261bd8a328fc3 0x9de51f82770a0d 0x177c15d88090efd 0x90a3f0c0010fc2))) (q (q (w 0x26fc2ac8ae7091a 0x19e4342849515e6 0x9da24ac0bd0fc2 0x98424a42778e26) (w 0xa5224ac25b047e 0xa56283874d0f42 0x151c46485df119d 0xdfc5198001052a)) (q (w 0x22d214ac34d06f2 0x25aa15dc2bb0bbe 0x2a141c247138a8e 0xa5415d87130d0a) (w 0xdfc51980bd0002 0x96c11f849506f2 0x10fc21e89a4817b 0x6d211fc0010e76))))) (q (q (q (q (w 0x17844aa41b58402 0x20c44aa4295968e 0x3fc2668067134e 0x13ec51442bb91a2) (w 0x151c3c68954870b 0x22dc06a838501be 0x54c27d88d10576 0xdbc41842bb92ba)) (q (w 0x54c26689a712aa 0xa544b2438580ce 0xde41c288b701aa 0x1c272895d0576) (w 0x8fa14ac0bd04b6 0x233c07f868504c2 0x2f414a80010bd6 0xde40da423f84b6))) (q (q (w 0x17ac2ee88b5047e 0x10d414a80010be2 0x23f205ec4e5017a 0x159c5d8423f8bda) (w 0x17ac47e425b8ab2 0x9bc51e855e84c3 0xaee1fc8a08852b 0xbdc33a84e11762)) (q (w 0x1edc39a8c87052a 0x23dc50685a906b2 0x23c435188fd0bbe 0x177411f88a304c2) (w 0x1c05e88ff0002 0x27a41c9802c800f 0x7cc3ac8cf9072a 0x13ac4ee87a303e2)))) (q (q (q (w 0x85c1708681099a 0x8fe31d87e8817b 0x188424486d51121 0x2a4449742618d02) (w 0xf0c54882c285ef 0x2a5c1754359800e 0x1a0426683591522 0x2b9441a42eb800e)) (q (w 0xbac4ce8a8f06b3 0x1a4c2ff82c285d7 0xbac08180ff133a 0xbae54888a88587) (w 0xb0e1618a911185 0x39637d865901c9 0x5f20c8c1910f4d 0x3963408ce101ca))) (q (q (w 0x1c0c43e817d1081 0x239c3d188b315ca 0x254c34480bd130a 0x1a0400389591232) (w 0x23840728a94817b 0x20ec42e834706b6 0x2b9c11f40e5800e 0x103c0c884fe847f)) (q (w 0x1a0426680e50d12 0x1bf41e340e595ca 0xd6c03381c502be 0x2b940a8885d1076) (w 0x3942bb874f0722 0x1c2b580bd0592 0x3965728a9e817b 0x150205ecac7017a)))))))) (q (q (q (q (q (q (q (w 0x1c35583c3153a 0x646572882882a3 0x2f42b5884b02a2 0x963988024817b) (w 0x5e20a8c2e119c5 0x1c7c46441798a86 0xe16572882a868f 0x18cc1844347868e)) (q (w 0xd1c2f985a9144e 0xb0c05e889f099a 0x18d456f40bd81ca 0xb0e315846a81cb) (w 0x1c4598a5b11d1 0xd1e0de8a688613 0x1e8c573876f0535 0x15642b384eb0fea))) (q (q (w 0xd1c2b5886506b6 0x1a04266830910fe 0x1c4b282c911a2 0xbfa14dc0bd116e) (w 0x29bc14d42ff83e2 0x138a14dc0bd11a2 0x2ee2071c0e30aa6 0x163c4ed43938a3e)) (q (w 0xf0e1768904872b 0x27a221ec2ed1699 0x19ec667446b8d1a 0x14e2938052892b) (w 0x27f2270c67b1381 0xf24502454187c6 0x150e2f3892c8793 0x3012292c67b0a49)))) (q (q (q (w 0x1a2c22e454787c2 0x157e23087b48aa7 0x28d2349c5ef15a9 0x1a3468246d58d02) (w 0x4d62c381348dfb 0xd5a1f2c3e50f21 0x19fc00f435785da 0x1826304861c803f)) (q (w 0xb0a1cec68b0739 0x86c14c42c38c16 0x187607b849a8533 0x28ba055c1d30155) (w 0x1a2447d47138d1a 0xb6346802c8e63 0x28da2a0c54113bd 0x148c09a478d83ba))) (q (q (w 0xf9630683e4826b 0x2aa14cc68b0531 0x19f42a040ab8b1a 0x1e46033815a8a83) (w 0x264c0d6c4b10359 0x2f43dac2ed1682 0x18a44fd47e1958e 0x133459089f50aee)) (q (w 0x2a444944809842e 0x1a542ee89e11012 0x1f8417586970682 0x163439c42eb958e) (w 0x1c7e266871e8683 0x1c7c39ccae51059 0x32a4568471f91c2 0x251c3a781c50722))))) (q (q (q (q (w 0x1cec37c857712f2 0x1aac0338791112e 0x1c38f89e1099a 0x1eae1cb87aa8e77) (w 0x1eac57283411049 0x2a0c10b840f0bd2 0x1c266871f0e76 0x286c0e282fa8e3f)) (q (w 0x22842078191000e 0x1f84175871f115e 0x162a0c8c0bd158e 0x17a44a942eb839e) (w 0x33240c842fb8bde 0x162e2348c228323 0xc2443f834714d5 0x210c0038681099a))) (q (q (w 0xcba184c19111a2 0x1ecc4d8471f8cda 0x1c52485dd053e 0x4cc14d819112ba) (w 0xb843ba41338612 0x2344266813311d2 0x9a2099c191000e 0xedc22a429f809e)) (q (w 0x87c0fe85a11206 0x1264134856b182a 0x177404485391106 0x10b224cc8e90d46) (w 0x329c39a8633053e 0x17844aa85a9187a 0x23a44b284991262 0x292443f8a1d0bba)))) (q (q (q (w 0x234414d83090266 0x6444ae84e509f6 0x12ec0064133800e 0x282c015429f8982) (w 0x16a4100847b0256 0x4ae3e785c48057 0x27b2184c19112c9 0x213c50844998322)) (q (w 0x1cee1768b4306ce 0xed417781810695 0xaec427826f0fea 0x16a421d8c870706) (w 0x1f420c0c6a30bea 0x1c0c8834b899a 0x1934670443b8ad6 0x1c0c888430876))) (q (q (w 0xc2c10383668c9b 0x193421e84b10fee 0xd9e09982ed0322 0xd9c2bb81ad0d7d) (w 0x4cc474849910fe 0x25520d6c1910d46 0xd9e10b81818302 0x29f224cc1c502b1)) (q (w 0x193643f83971952 0x1d6438184990646 0x1c26685030f5a 0x15ac43281ad0d1a) (w 0x54c1a547758322 0x194c1b3831c8697 0x126437c89790696 0x22dc49880070646)))))) (q (q (q (q (q (w 0x15ac43281ad0d1a 0x1dd42bb81910266 0x25e465487d086cf 0x1334421817d0df2) (w 0x1bcc54047b3872e 0xd7410a82170422 0xf1c3b5850506a2 0x1e643b7875912ee)) (q (w 0xd461cb868d0f46 0x1dd42bd834709d6 0x15ac432836710fe 0x22dc18482c9035a) (w 0x13340c8895d000e 0x16bc0b2836486bb 0x12ec226844f0b46 0x159c27487f507de))) (q (q (w 0x10241a689bf0ab2 0x285c3b38505078e 0xd74654875712f2 0xd1c3d9899b06a2) (w 0xd9c43f83970af6 0x15ac43287750aee 0xb240d683150d1a 0x1c4ae84cd116e)) (q (w 0x64449883090266 0xd4637286f8868f 0x25e418e85bf0301 0xd2c50d86f90ca6) (w 0x24c419181c50932 0x29240ff8acb11d2 0xd1c27d895d000e 0x644099856b10ca)))) (q (q (q (w 0x5f20c0c7750aee 0x59c421843b10c2 0x23a40c0887f072e 0x644498834703fe) (w 0x1fda0c0c133000e 0x19320ffc73b087a 0x140c3d687590682 0x6b43468007099a)) (q (w 0x1eaa191c1910266 0x139c4aa840f042e 0x21fc2ac85670fea 0x6b419185770682) (w 0x64426688b70bde 0x6041848133000e 0x17840158954835b 0x6b4524802b8bba))) (q (q (w 0x13941848181086a 0x4cc003819112ba 0xae21a802a8267 0x1f8c0c0c589184d) (w 0x7bc18541919262 0x1dac3aa8729048e 0x139c4aa82170bc6 0x16644b283570fc6)) (q (w 0x77c40f82c710fe 0x7fc47481e111fe 0x1ee43318a64835b 0x2b1c3da41ff8d1a) (w 0x10f4528879c8613 0x18cc513432385da 0x20d21a3c5a90be6 0x3e4425434b949a))))) (q (q (q (q (w 0x17a459c435d9052 0x1db41e34367842e 0x19d400984e28877 0x9bc60982ef0ab2) (w 0x289c1c18635109e 0x1a8c2d485f3068e 0x251c07c883a8c9b 0x1b9c1cb83670c9a)) (q (w 0xd742b8834b0682 0x133427286ab09f6 0x2b94548856b000e 0x2f609980bd0612) (w 0xe1c11f833b077d 0x85c2bd85468613 0x1dac2818505042a 0xf1c3b3897912ee))) (q (q (w 0x6340d34387869a 0x2f41b78132831b 0xdbe1a0829a834f 0x266c0c883870359) (w 0x6320d6c87f072e 0x25bc3d6876f0e1e 0x15dc06c418d837a 0x6b41b38955031a)) (q (w 0xe5c08080f1037a 0x15ac4748acb10ca 0x39c26684fb0646 0xdbc43f81a70266) (w 0x22dc4b282c90536 0x332405ec007017a 0x3c64ce819081b3 0x234406c8a6f0265)))) (q (q (q (w 0x39c1e8410181b2 0x63608080bd0266 0xccc4b2802b07e9 0x139406a8101031a) (w 0x3644ae80bd0266 0x177c2f388b48057 0x21f42f68868817b 0x2de462085aa81b3)) (q (w 0x4ce2ac8c028203 0x63645085ed11cd 0x1d820c8c6710651 0x16a415d8007190e) (w 0x177408080bd16be 0xc6a0d3c02b0002 0x257a0d6c7df078a 0x5f63d1870302fa))) (q (q (w 0x2854099858b065d 0xa5425483b305e6 0x329c61e822d0e6a 0x210214dc6a30b52) (w 0x13ac141817d1886 0xecc31181fd137e 0x1334130813315ce 0x1a8c18a80070cf2)) (q (w 0x69c14d8cb1125e 0x427d84e50bba 0x40c13c417d8056 0x233c14d8cb102fa) (w 0x1c27284fb0d96 0x8f401580010bba 0xed4566417d834e 0x40c1ad891110fa))))))) (q (q (q (q (q (q (w 0x1cd414a856b10c6 0x42ee86790b52 0x239c46786a3034e 0x5f401580070d96) (w 0xb840d687f084f3 0x14e41758132835b 0x4cc50e887c8267 0x133413081ad1082)) (q (w 0x1a8c2ee86790d0a 0x24bc0be88e7119e 0x1b2c00082791962 0x300a099c02b000e) (w 0x1b34099417d8b02 0xac00386cb119e 0x24bc2ef89288267 0xa541b98ca2835b))) (q (q (w 0x42ee85a90e6a 0x9860158133034e 0x59c42080f90f95 0x256c1308cb1125e) (w 0x1c0d381330d96 0x133401580010cf2 0x15742b68242800f 0x4ce1d48ae68057)) (q (w 0x325a0b3c23304dd 0x27da0d3c5590ace 0x9ba130c5a90bea 0x8b43ff4279854a) (w 0xa960db81588537 0xf9a15dcae7034d 0x101420080110026 0xb840f8802c85d7)))) (q (q (q (w 0x15a016c3150006 0x2b406440578972 0x120425180108647 0xe1e36783a086df) (w 0x1ef21cbcaf315cd 0x85c42443a1821a 0x5643a384e0876b 0xf1654d8cb2877f)) (q (w 0xf1e17085e7042e 0x12521e8c673064d 0x33d43ab427b84f6 0x332c34843f59456) (w 0x18c498439d873a 0x29ec2214481903e 0xc74330812a8abb 0x23942eb412b94ca))) (q (q (w 0x7fc332812a8adb 0x15c60338c2083ff 0xeb4645457b9262 0x138607b84e08b17) (w 0x7fa2d5c21703fd 0x162a326c217081e 0x32c40d6458b8c72 0x1fe41c88440835b)) (q (w 0x1b0231cc7e50dfa 0x35c09046cd8c76 0x1b9e2fb82948dcb 0x16aa379ca710f21) (w 0x178c49445ab8d12 0x139a17dc2fb125e 0x19944d544e78b12 0x1c3e27381a68dfb))))) (q (q (q (q (w 0x17a439dc68d0c99 0xe7465f86de8ec3 0x22ac2f88685042e 0x237409981a68dbf) (w 0x1c3c49b86df0267 0x1c49f892515e6 0x1b2c49e46df8ac6 0x1b7c3b5c8f30ecf)) (q (w 0x1b7e0038563127e 0x1afc1548afb0d2d 0x2bcc387823f0fd2 0x1c2b186df0d46) (w 0x1dbe56389368edb 0x22ac49285ef0e75 0x1cee2b18007127a 0x1be42ae863f0ff1))) (q (q (w 0x21d403381c11842 0x237457288b3106e 0x17bc36f840f0e76 0x23cc49e88ab124a) (w 0x1cee2b180070eda 0x1cec49b8347034d 0xd1e00385630dbe 0x25dc36fc5770a01)) (q (w 0xaea31cc7e50c72 0x158c00382bb95e6 0x1cee2b180070ed6 0x1cec49f8cc9068d) (w 0x69a1a3c563000e 0xe7431486c10b12 0x2bcc3878937042e 0x1c49e88ab0bda)))) (q (q (q (w 0x24fa0d3c68d0ac6 0xd1c0d3870f9522 0x1c0998563000e 0x1d9c38741338ac6) (w 0x158c003813311e6 0xaec4794133868e 0xd1c39d870e834f 0x13fa15dc0070ac6)) (q (w 0x2b9a1a3c3e107c6 0x8d419343e18766 0x17602e80f489ff 0xc7a07ac66f0b71) (w 0x45c1d0431f841e 0x15b6204856c8743 0x1c82387c40f0c71 0x2043de473b8efa))) (q (q (w 0x1d438a476780ea 0x1db630189f68ed7 0x1dd647385eb11b5 0x1df641d85df1081) (w 0x25dc42485bf0a01 0x215c2f588628f3b 0x1ece00683ea8f57 0x1ed647e85df11ed)) (q (w 0x1ee65ad839f16b1 0x33023e5c40f1485 0x2e8c4d547cf81ee 0x5f62c4817c8fa3) (w 0x16e23f0c1b902b9 0x18ea3f8c20b080a 0x145415785d10952 0x1afc360866b0e3e)))))) (q (q (q (q (q (w 0x161428f850c8ba3 0x1b1446b89608e3f 0x2b04335871e8fff 0x25143ff89589013) (w 0x2b1c4ae8a5911c6 0x177c4ac47ff929e 0x2b0452c48258d22 0x218659f863a9063)) (q (w 0x1cbc441c3a90d82 0x20c433686a312c2 0x161428685bd0836 0x27ec3bc89608e5f) (w 0x327c397842f0952 0x1cbe2c285bd0a1a 0x17243e387e51049 0x10242858d07041e))) (q (q (w 0x1614341860d0c16 0x142e26b89390cf2 0x238c397866b1061 0x3f4033803a8b93) (w 0x7045ce8cc102ba 0x104c107826d10f6 0x1f1c2e085c30812 0x1a443f787e50e06)) (q (w 0x244c306860b04be 0x179433c868311c6 0x1f3c3a188ca8077 0x187c42f8bd7036e) (w 0x9944c9837b138e 0x2b0433686a913c6 0x179401d88f90752 0x147c49c892b0cf2)))) (q (q (q (w 0x238c2c285c90a2e 0x1ffc4a286830b7a 0x28e42d789be8077 0x25720e0c6950962) (w 0xee4a2803b1542 0x97e26b85170a19 0x2d2201dc03b1079 0x148c1a1895d0a16)) (q (w 0x1ffc01d813b1542 0x1a4201dc94511c6 0x6840ac426d9796 0x16be4fc84ea8a17) (w 0xc742e4c2111395 0xb8407580fb0c17 0xc043a486b081d7 0x3ee1b1867f0206))) (q (q (w 0x19f40818c7516c9 0x1cbe2c689ee8c1b 0x2522155c2ab15e9 0x23d23a4c8f50d96) (w 0xaec49a47798576 0x231400388c68fff 0x55416f89d8904b 0xcd20aac233064e)) (q (w 0x1a9635288318b02 0x252230ec67b0c39 0x2004193483d8bda 0x81c36783d305ba) (w 0x28045ea82ed06f2 0x217e20d850c9003 0xaec2b188d71269 0x37e46b80de90f7))))) (q (q (q (q (w 0x7bc3e785dd04a1 0x275c18082fd0cb2 0x252a448c1590df6 0x1f6411288911992) (w 0x37c340834d079e 0x6dc07c8cd5118e 0x20e43bd834f10b6 0x37e43d800711ae)) (q (w 0x84c20986591781 0x1fcc18082fd0046 0x275c3a087c7177e 0x55437d86f91286) (w 0xa4c0e1868102be 0x1b3c42d88c71466 0xdf41bf83790fb2 0x556003890b069a))) (q (q (w 0xd3e1d2859f07a9 0xdf61a7859f0ee5 0xae41ef84b91675 0x134426784931292) (w 0x13a427582c107b6 0xec35285670b3e 0x1c5008819062a 0x2c4434088c686ff)) (q (w 0x1e6c376859f06fe 0x1aac0af86fb0dfe 0xe9c43b839f069e 0x280440c815506fa) (w 0x249c58e86950bba 0x37c41c88ad1522 0x1c34b83150076 0x2f24463403b90f6)))) (q (q (q (w 0x55600380e701fe 0x30da1a7c0df1001 0x1a421bec79b0d02 0x1c043f6837d107a) (w 0x231c34088ad0df6 0x280440c437d800e 0xdf40af806106ff 0x55401d894b069e)) (q (w 0x1c06f88ad1072 0x70c1bf403b90f6 0x1c41c856b10b6 0x217a01dc03b10f6) (w 0x24c206fc5830a3e 0x59c2ed415594da 0x201c45441678b52 0x160c613434f9016))) (q (q (w 0x184308437d8a3e 0x18c446b803a86ff 0x143433785da8077 0xf3e6338a0e873f) (w 0x167e24f8011085d 0x18461f483eb0a19 0x784318c5850b45 0x160c40246598a46)) (q (w 0xfac4ea871e8d4b 0x159c00680110026 0x52a376c37d0ab2 0x109c2e947418012) (w 0xd8c27047738c66 0x87420b81fe89c3 0xd8417f44178d1a 0x1dee3398a6685ff))))))))) (q (q (q (q (q (q (q (q (w 0x1fce1058b2714e9 0x1402400c6730a19 0x20164bb87f91716 0x201e0ed877707a9) (w 0xf4a405c0d70299 0x26444d542818502 0x1bec37c89d712ee 0x211a41ec0f70932)) (q (w 0xcc412748478e86 0x217e15d88c68663 0x16e243dc58513f5 0x12bc66348918c42) (w 0x171a0d9c1b30956 0x876345821d0826 0x10ba255c5e70d21 0x29844c345c7893e))) (q (q (w 0x22660e987ae912f 0x143c286814b0b8e 0x22ce365891e8b8f 0x171c25483a90d81) (w 0x14322e3c585085e 0x161445988cb8a42 0x1b62459c3eb07d2 0x1e5246bc0ed01fa)) (q (w 0x19c30a48e39992 0xfa42c288ca91cb 0x2f7c0a548cb87d6 0x1b143dd8523174e) (w 0x247c2c2850d0a2a 0x11cc4598bb11196 0xfac233846d07d2 0xf5414189e29167)))) (q (q (q (w 0xebc0e9866d07b2 0x53e0a6814f15ee 0xea419a866d0651 0xf6448b83d49197) (w 0x1f7407c830491f7 0x6dc0ed81e3002a 0x23ec36043058cfa 0x2db42fd823691f7)) (q (w 0x1d644c145fb8f86 0x26ac3ca87ad016a 0xeb435c85fb06ce 0x177418288fb0722) (w 0xfa454886950f2e 0x1f04346846708da 0x17ee55487b1099a 0xdec3eb83f50029))) (q (q (w 0x17cc6044015834a 0xfa41f68305002a 0x2aa43d884cd0f82 0x302200acaf710e2) (w 0x5419b86050bf2 0x17ec35f8c0f0722 0x1b245d883e907da 0xaec3dd86c50fea)) (q (w 0x119c23688b30582 0x2a443fa401588e6 0xb0415d87bb0d8a 0x11cc233846d1166) (w 0x66e04e819a866f 0x1f140a788cb0029 0xaec3dd86c91762 0x11cc23688b30582))))) (q (q (q (q (w 0x1334529401588ce 0x3fc1fac67d029f 0x1ec419b879711c6 0x1f1436287f51552) (w 0x22cc16082bb0f76 0x17e6239846708da 0x39c3ee89c912a1 0x1eb4381879106fe)) (q (w 0x1f043ca868d12de 0x17e43eb8b55034a 0x2aa43d884cd060a 0x1b143fa86c91762) (w 0x1634438814d0aee 0x1e5c15d87bb002a 0x22cc16087c5066e 0x2b94239846708da))) (q (q (w 0xaec3dd86c50fea 0x119c23688b30582 0x17fc29f401588e6 0x59e59f8166860b) (w 0x109c33a85550025 0x29dc2dc43378b52 0x1b7426d8a7e88cf 0x1c33e896888e7)) (q (w 0x1bfc1648bf08bf3 0x24c42bd896500ce 0x25a22bdc5dd0bea 0x286418b45fb8576) (w 0x9941d6838a8bff 0x8ac127438b8676 0x1e5615d8c8c8c0b 0x14fa3cbc4c308a1)))) (q (q (q (w 0x1f0622687b193e6 0x1214106802908a1 0x114629f85b30516 0x2c0a242c11709f1) (w 0x1f0e1768b55009a 0x1f16601800d0029 0x1f5e2608a130026 0x141a3eec06f0645)) (q (w 0x1832438c4cd112e 0x85c539460d86c6 0x1bce17086f2912f 0x76406784a5018d) (w 0x7661698776818f 0x1a3410b840f0255 0x1e04179826e85a7 0x155c2b0859e8f03))) (q (q (w 0x12b4289459f8b46 0x19c5f744ad8952 0x238e5698c089197 0x32481c42712e9) (w 0x9b2482c5610aae 0x136c606490b80ce 0x244e2f882da9223 0x12122bfc57f117d)) (q (w 0x130450143fd87fa 0xda61ff836908ae 0x7a0f4c1e90369 0x3ea00fc65f0cca) (w 0x7e00f860d0cba 0x291a07dc37908bd 0x106c006448581f2 0x35c28c48bf93aa)))))) (q (q (q (q (q (w 0xad615a80b8922f 0x1af248cc0b51189 0x3cc2ed492b956a 0x234c5c2885e925b) (w 0x24e455088249273 0x6ac2d1482591a6 0x51409f86108357 0x2409041459942)) (q (w 0x12e40df88a48c23 0x24e624184c8914b 0x14842968919118d 0x232248cc69718de) (w 0xea445d8367158e 0x23141ea84cd0722 0x2aa40ed889f1186 0xd9e468837b1522))) (q (q (w 0x12e42ae8ac7114d 0x26f440688cf037e 0x230c1ec886b00ce 0x76c397882b113e) (w 0x1774572837b1522 0xeb41b688d10d2a 0xd9e46383670eee 0x15764018cbd0ff5)) (q (w 0x168a34ac2e70b91 0x273c4f547fb86a6 0x2a841b341d583aa 0x2a84468436791a2) (w 0x2f7410a8350901b 0x227a10ac6570cca 0x1e8c38187911232 0x23444128a331532)))) (q (q (q (w 0x20344638367109a 0x23441c288c3118a 0x234429688d10a6e 0xd9e1658d0086a3) (w 0x23421c2c4830ae9 0x6c21a8c3510d2e 0x7644b1417f82fe 0x297c4c241d98f26)) (q (w 0x2ae43c7842e8f27 0xad625782b4885f 0x1e3e46185eb119d 0x182a3b6c2030ed9) (w 0x25d2305c66509a2 0x128c24f880d92fa 0xfec33783049057 0x3042182c53113e2))) (q (q (w 0x1fc61a45318b0a 0xbd40a0832a909b 0x227e08b8b4e90d7 0x303a308c00f0c21) (w 0x17dc39a48a78d4e 0xa0c13c47358b52 0x137c0a542798676 0x22ee2c2850d165a)) (q (w 0x56a3eec4c30fb9 0xaec5bb434f869e 0x10b42538bf89187 0x2504000894c918b) (w 0x1d7a463c52b0a3e 0xacc19748c9884a 0x1cfa48cc23315be 0x3844b6433b8676))))) (q (q (q (q (w 0x1cfa19dc0dd0676 0x19d419f83451612 0xcee17685a90676 0x81c2da828d1471) (w 0xcec2d4823304de 0xcbc35c8674868b 0x175417680d701ba 0xc4206ec5a9068a)) (q (w 0xa3610385b5051a 0x3741468b3f04dd 0x16a419d83450baa 0xdcc13740dd85da) (w 0x100c14683110c4e 0x2aac2db85b5107e 0x2b7c11a83e90416 0xbb42d485d50ba6))) (q (q (w 0x213c37b433b81ba 0x1a8c31a83b301c6 0xbb42d48383121a 0x232420340e38676) (w 0x14fc2da820b006a 0x19d427184690c4e 0x37417685a9145a 0x23241f340e381c6)) (q (w 0xa342db8033107e 0x37417685a9040e 0x10b2071c0e3068b 0x175c02783e91556) (w 0x38c11986371232 0xcec06e82ed0b52 0x16dc53a83e681c7 0x8d41f4820b0677)))) (q (q (q (w 0x3742d485d50ba6 0x543de438381c6 0xcee19d820b080f 0x81c14684f50b6d) (w 0xcbc35c83b30cea 0xcec11a85d7009e 0x38c06e82ed0b52 0x37419d40e38706)) (q (w 0x10ac3af428d8b52 0x16d41b986268707 0xcc01a84030622 0x1ef21b9c5a907ce) (w 0xdcc2db820b1166 0x175c119834504de 0xe0c14680dd05da 0x189a119c5a901c6))) (q (q (w 0x3426e86750d66 0x16d441f84030622 0xd141f4820b0b6e 0xe0c14680dd05da) (w 0x8cc21384210b52 0x18941d940dd81c6 0x173c43583e881c7 0x2592119c0dd0856)) (q (w 0xa3606e85f316ee 0xbb41468b0311f9 0x2882146c0dd0b9e 0x100c448434589ba) (w 0xa341a28373801a 0xbb42d482330416 0x82c1b94233884e 0xa3443588b2851b))))))) (q (q (q (q (q (q (w 0x173c17685a9068a 0x8cc213842b01ba 0xd163628932851b 0x32321b9c6c51171) (w 0xbb419343e799ca 0xf9a271c0dd0b9e 0x8cc14680dd0be6 0x189405082908467)) (q (w 0x21ac4608743040e 0xbb41d286cf0792 0x3742e784e30466 0xcc22f85b88143) (w 0x23041058a871702 0x173c17685a910d6 0x1b2447f423381ba 0xa3405082328523))) (q (q (w 0xcac1d3814c8143 0x8ce176832715ae 0xbb421e89a91181 0xbb452883b2851b) (w 0x2e0401984668793 0x8cc1f4820b0236 0x308c33a83c901ae 0x2b5c195842d08de)) (q (w 0x17d417685a9064e 0x28406e85cf051a 0xf2636588f48143 0x15ec43f43e78002) (w 0x17cc42188b711fe 0xf9e2ee83e70bee 0xfa21e4c3c91295 0xec4197804f027a)))) (q (q (q (w 0x10b6176820b040e 0x3742f988c312c9 0xc9c1d2874288cf 0x8ce1768233139a) (w 0x8cc4a4846711f9 0x3742e7828d0142 0x17cc365879488cf 0x173c14680a10466)) (q (w 0x17cc1e4846701ba 0x173c14680a10466 0x33921e4c46701ba 0x119c1e488ff0ef2) (w 0x173c14685f30466 0x32119c0a101ba 0xa363f8854b091a 0x16e42b7842d0309))) (q (q (w 0xcdc2aa840101c6 0x50436e8473065e 0x135c33a828d07d2 0x284119842b084e) (w 0x37417685a90b9e 0xdac0b387428143 0x284176873f14a2 0x6163548ab081c7)) (q (w 0x32da119c7951295 0x1d0c4ff428d840e 0x4dc59a43378d9e 0x33945bb88fc8793) (w 0x13fc59f8336885b 0x16a411a85db05da 0x1d244a544678142 0x1b2c273825a88e7))))) (q (q (q (q (w 0x34e2c280d284b7 0x96e2de825b09ce 0x96c271c4e70fc5 0x35c1c3425b88e6) (w 0x119c1058207080e 0x4cc12d8bc917aa 0x4ce06e85f70be6 0xdac3a1837502cd)) (q (w 0x2d5406b84071702 0x28417680e308ce 0x38e2168c8c8143 0x28406e85f30266) (w 0x43c08d84068143 0x22ac00388ac81bb 0x122448386b48267 0x96e35181678d6e))) (q (q (w 0xcbc1d987350c42 0xcbe11a80a10b52 0x59a1c3c4890b71 0x2842d483b30e6a) (w 0x1fa20b3c6210d46 0x18842d485b50b96 0x241c14486e688cf 0x16a40b38467137e)) (q (w 0x96a0b3c6210142 0xcbc1798167194e 0x4431080a10b52 0x17d42b1853c82cf) (w 0x4dc0a485d7155a 0x8d42d48167009e 0x5242b0853c82cf 0x17d45568011026e)))) (q (q (q (w 0x96e11a85a90bae 0xcbe19683a901c5 0x96c11a8aad046a 0x253212dc40702ce) (w 0x1832233c9490d8a 0x218c4a484f5899a 0xcba27fc93d12ce 0x8d4563832f809e)) (q (w 0x4040aa88b68a97 0x96c0b3854a8203 0x1c4a54155880e 0x75c0934167927e) (w 0x2840b6816b0ac2 0x13c02381550022 0xf9c4a4425b880e 0x16e415d81ef126a))) (q (q (w 0xecc31280e30b66 0x16a419689af15de 0x1224027842b046a 0x96c20381550022) (w 0x13c11a8b6a87cf 0x184211ac3e7080e 0x8d4460877b0ade 0x101c0aa80110142)) (q (w 0x108c275415584b6 0xbcc3e94235927a 0x106439d822084b7 0x10660f186a487cf) (w 0x1b4a2a5c0f70f7d 0xa5202ec05d17ba 0x5214ac6690d52 0xc4c105830d05e2)))))) (q (q (q (q (q (w 0xc6c110831c8aab 0x2bf42c286cc8443 0x1fd22b7cc1d0752 0x17e22bdc5570ac2) (w 0x2f45af45cf8cf2 0x99e133878c8be7 0x20c22fcc11f0fe5 0x164441546118d4e)) (q (w 0xcde1d283368c43 0x6ca255c6830955 0x19fc17f41b38b2a 0x16562f487ca85ff) (w 0x61231bc5911019 0xfc1f341858cd2 0xf1e34583c687cf 0x1572352c5e91195))) (q (q (w 0xd1c46c455d8d16 0xe76345839c868f 0x1f3a0ffc68903fd 0x19e413646b38cf6) (w 0x1ad633c8cc084db 0xd3a169c5e905a5 0x1a24095434f82a6 0x1ade34587d08257)) (q (w 0x22921b4c08106d1 0xc241c446cd80c6 0x2560dd80948613 0x10c21c4c4fd0ad9) (w 0xf8c30544fd8b8e 0x32415380b887c7 0x17944ab42a7819e 0x28f43be456d9266)))) (q (q (q (w 0x2daa2e3c5cd06ea 0xea411686f51112 0x13941bd81268bcb 0x22467b816f06d2) (w 0x14e400085dd000e 0xa1c1ed460b83c2 0x16ec260862708be 0x1c019803108ae)) (q (w 0x7840b780010bba 0x13c2eb40318a72 0x33dc018840715c6 0x78429c85dd02da) (w 0x430585f30b52 0x17740968c088063 0xce00085f30b52 0x16ee45c85ed12cd))) (q (q (w 0x183417087230319 0x5a408480db16a6 0x21545a940db8b76 0x63420e82e10c1a) (w 0x101c06d812d0066 0x1334018807f00e6 0x15cc2f981e10a72 0x4003860b0b76)) (q (w 0x17740078c088063 0x16cc246853e8067 0x101c67b844901b7 0x14e42ee8007084a) (w 0x42600085f30b52 0x17cc05085a90065 0x2b8c2eb40338002 0x16a40848033080e))))) (q (q (q (q (w 0x14e400085dd0be6 0x42604487148067 0x7840188c290066 0x1dac20340318a72) (w 0xcc00781a88067 0x11262ef8956883b 0x154128893b0b8d 0x173438a830b138e)) (q (w 0xbc420e80e70402 0x133434785cf0066 0xce01880010bba 0xce01980810e29) (w 0x24241f3c49707cd 0xb84515831d130e 0x234c4b388eb0bbe 0x133400380010d0a))) (q (q (w 0xf9a20ec7a70ea6 0xc744c389090b7e 0x239c46782e11456 0x1d4c3d3841d0d8a) (w 0x107626680010d0a 0x16fe42280ff11a5 0xc4003825d15b5 0xdec211425d8066)) (q (w 0x182e2bb89e28b8f 0x1a1413488891212 0x187c3a5825684d3 0x1df413482d503fa) (w 0x42ee85c70bca 0x1e9c37d80330062 0x97420e868504ba 0xce21a823d0066)))) (q (q (q (w 0x261c484824107cd 0x437d87a702b6 0xc7418d8613099a 0x1a1407f82e10fbe) (w 0x906266868f0b9e 0x40038c2b0b75 0xddc16f830c84bb 0x39c3cd86eb16a6)) (q (w 0x16ec0c682410ae6 0x9a600080bd000e 0x1c44212885507d1 0x2d421f3c435190e) (w 0x421a803104d2 0xe460442698066 0x242420484970a8e 0x13343ab8a17130e))) (q (q (w 0x17cc2d480bd0bba 0x3b407e8001031a 0xc7410783e687d3 0x2d4c34283e904d2) (w 0x9742f6879b0dd6 0x63412085731556 0x16a405e80070b76 0xc45a885dd0be6)) (q (w 0x97600084350066 0xfbc2db8207038d 0x76c1bb825d09da 0x173c3cd86eb16a6) (w 0x16a42ee84cd0d1e 0x63412085730be6 0x1c2dd803116a2 0x40198435017a)))))))) (q (q (q (q (q (q (q (w 0x36407e850a838f 0xc5c01c89d10a8e 0x8dc586804908d6 0x174c3888635041e) (w 0x242420484970d8a 0x1d4c37d87a7130e 0x1774266818d038e 0x1c2dd80bd086a)) (q (w 0x17cc2d4803116a2 0x141201cc0010066 0x13343428615132e 0x1e9c37d80010bba) (w 0x300c1fc84c10c26 0x173c3628c870c22 0x16ec2ee84cd0d1e 0x15cc07f85a9000e))) (q (q (w 0x2d442f980390142 0x38c01880010066 0x259a018c68f000e 0xcf40d840338892) (w 0x3c00481548073 0x11942d48ca70536 0x17ac49940bd88d2 0x13943d584ff0c1a)) (q (w 0x24cc2f5896681b3 0x1b1c13a88fc831b 0x16a42d98625052a 0x4040d685dd031a) (w 0x400380310d1e 0x1b1c4f388f0838f 0x71c2f58241106a 0x11ec3c782e101b2)))) (q (q (q (w 0x1c0c685bd099a 0x4040d680bd0eea 0xc427d85dd0d1e 0x210205ec4890002) (w 0x1a3c07186c503c2 0x40c07c878f03d2 0x63427280e30efe 0xc43478101000e)) (q (w 0x2f42bb80010bba 0x694208877e81b3 0x1a3c07186c513ce 0x1eac07181db000e) (w 0x40405e857701b2 0x1c018818d0d1e 0xc7c2ea40bd8002 0x1d0c0da40d98d82))) (q (q (w 0xe440daca2b0f1e 0x18d460186a70d7e 0x1b140be80d90c66 0x24243d6875901c6) (w 0x1a3c08085dd09ca 0xc40c681ad0b52 0x36605e8001000e 0x329c116832f0535)) (q (w 0x71e2d484fb0d1e 0x17740e380d90ee9 0xc40d6868f0202 0x1d4a06cc001000e) (w 0x175c10783170da2 0x173c4c484090872 0x6b42d485dd099a 0x634362892f0d1e))))) (q (q (q (q (w 0x6d20e3c001000e 0xe440e387ad0eb2 0x1a9c13a86bf04ca 0x15dc08085dd09ca) (w 0xc434780e301b2 0x26220dac001000e 0xe44204820f0bfe 0x18cc36085d30baa)) (q (w 0x16a42ee81b51806 0x3642bb80bd035a 0x4003818d0d8a 0x13c5b540bd8062) (w 0x1dd4653822d0536 0x1c27d80e3017a 0x16a434781010bba 0x2f60188001035a))) (q (q (w 0x16a423d82010b2d 0x6d61328b3c81b3 0x22642c3829f0289 0xc020a2c3930a3e) (w 0xc9a0e3c2e10cfe 0x2f447a41e98d9e 0x263a120c8ff11e6 0x16da12ec67f06c6)) (q (w 0x26da134c5f507fe 0x1f7214ac5a90bea 0x161464f429b813e 0xd2c2668a6a863f) (w 0x24a20c5c8350316 0x83c10b8409155a 0x25e44bb831d130e 0xcbe170868d099a)))) (q (q (q (w 0x3fc197879909d5 0x1c499867d099a 0x1d0c140830a865f 0x172c31a866d030a) (w 0xd3a140c6c10d7e 0x6e40c5433d81ce 0x54c00389330cfa 0xd2e24187ae8317)) (q (w 0x1d321a7c2bb1171 0x18842d143e797ea 0x107624185a287d3 0x26aa21cc42112ad) (w 0x22e2224c4cd1346 0x18d4516446b9992 0x125e563895688f7 0x13965468751062d))) (q (q (w 0x11ac3b08aa11299 0x13b4548893289db 0xadc4404497892e 0xb1c1078c211042) (w 0x9244808b3f0572 0x7bc5e38461049a 0x3e4503830d10ce 0x1be4392815b01ce)) (q (w 0x255c2f489ab12ee 0x23ac41282ed0142 0x11ac4998067092e 0x25342668ae5108a) (w 0xade29689410a42 0x13344d5897f11c9 0x25342358957058f 0x250457288450a42)))))) (q (q (q (q (q (w 0xadc4998ac70a5a 0x10c215bca910d2e 0x234a218c00f18f2 0x107c07b87bb188e) (w 0x1594339806910ce 0x158421889f10aae 0x2f44a0852b01ce 0x10c64a682b712d2)) (q (w 0x26b44c6820b03d9 0x11ae1fd89110f76 0xcc30185ab1171 0xfec29585bd08ae) (w 0x2f44a08557017e 0x1b0224bc2b712d2 0x11ac46989830722 0x329414286f912f2))) (q (q (w 0x154225804702b6 0x10c42ab80bf092e 0x14ac34485bd07f6 0xadc4b480bd1282) (w 0xc5a218c409129a 0x1f943ac884908ea 0x18a434486910fde 0xadc4b48217073a)) (q (w 0x1ca432085428897 0x112c329831d0eaa 0x22e44b38217073a 0x113402a85dd0c06) (w 0xfec2ab80bf089e 0x2f44a0852b0862 0x253434482b712d2 0x17344e382508863)))) (q (q (q (w 0x804469444b8402 0x2f44b4446b8cf6 0x42c3dd4475856e 0xfe43cb4497822a) (w 0x13fe4a8882089db 0x36a285c68114d5 0x253423a894107f6 0x114206dc5a90842)) (q (w 0x9862d4826107f6 0x11441fc877300d1 0x11d44a684dd0b52 0x114606d82611282) (w 0x1eec034804d1315 0x11442db826907f2 0x11d44a684df09ba 0x16a42eb82611282))) (q (q (w 0x231c55d426981b6 0x26ea228c475129a 0x2fc60544dd918e 0x11443dd851f0726) (w 0x253406d85bb1812 0x16a44fb894108ea 0x1a1c17083c4817f 0x83c05f838311d6)) (q (w 0x250423a894d052a 0x234c2d485bb13ee 0x11d426e894c817f 0xa446384528707) (w 0x238c2288bc3006a 0xe0c4a68295009a 0x2fc130894108ea 0x36c2d485bb04d2))))) (q (q (q (q (w 0xe542768068817f 0x16a41bf8821190e 0xfe42d385b284c3 0x984248888084d3) (w 0x98614a80451172 0x584256854f00d1 0x9820b0c52700a6 0x21145f287ef0e06)) (q (w 0x114024826902c2 0x2c5c14a88e31812 0x16a42dd8475129a 0x284475868701b6) (w 0x14ac3e04049817e 0x36c024894107f6 0x2b1451c40498b52 0x4e409787ba817f))) (q (q (w 0x58615b80e281b7 0x5840f089c90ff5 0x1a429781190b12 0x7b2034c5570ac2) (w 0x58608c889f0052 0x13ac26784d107bd 0x149c48a41ed89d2 0xbb419542618272)) (q (w 0x98452287ba84d3 0x11d44a685271852 0x2ea21c1c0691282 0x24e21cac523025e) (w 0x196452089c906a6 0x4e406d8497085a 0xe0c23a894d0a46 0xe1206dc0691282)))) (q (q (q (w 0x19cc071865912e6 0x148c06d857f1692 0x250423a894d0d1e 0x30944b440db80d2) (w 0x11d44a680db0707 0x253206dc0691282 0x1a44a084750706 0x36c0f0890116ea)) (q (w 0x1eec021860480d3 0x27dc4a040db9332 0x11521c1c67908d6 0x8b43dc4385883e) (w 0x1b141a888bc878b 0x25dc68143518d92 0x233a1efc68d12f2 0x1146412835186a2))) (q (q (w 0x234a24bc5f117b5 0x285226ec85f06a2 0x22f2276c26f145a 0x20466b45438d96) (w 0xdec0ec8ab28a8f 0x19b420d856e83b3 0xc721bdcac11012 0x17c222454f8cca)) (q (w 0x18c0df8bcc80bf 0x15be23788a6888b 0x13742b9c58515fd 0x150c1a888d30d46) (w 0xd4622888d1119e 0x28a228c5f51815 0xac45b480cd090e 0x28e3a1837504f2))))))) (q (q (q (w 0xb042c587d905c5 0x1a3c23985590ace 0xac64a486c5129a 0x12aa171c74306a1) (w 0x1252243ccff18ce 0x16643a743cf879e 0xac62338af30562 0xb841ad87690601)) (q (w 0x15642b382c088cf 0x1a3c15884728583 0xde61bc83508563 0xf0c05f811101b5) (w 0x2fe2e689c718e6 0xc2c56282af0d81 0xc5c2bb82df0722 0x1f941078849063a))) (w 0x255a06dc7ef0eb2 0x180c2fb89330e1e 0x80434280db0896 0x36e15d86850d22)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,1491011),(2,138548666638360),(3,16979255381),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,80273342496881),(12,10920940892388331790341),(13,8818412966427000774804),(15,563009332753899549),(16,8486371569251938271392),(18,8043573137642443882629),(21,1139527817538895912),(22,421967749017621098016838501415330152333316),(24,110509039476821),(25,1135033558257049705),(26,108312969494662),(28,67102393602643073474748558),(29,16980123831),(30,869295345544437908),(36,76170886965413865354920057),(41,8191322753158112985223),(43,99136086640974748803276807),(44,9150409306713055330424),(46,983009018435119845220649476114),(47,99135754491495030840303621),(52,138550613057660),(53,972894630990749843),(74,47189743978921096183509524786616369169),(80,15503646901),(81,3914978003728202825894454344351876),(85,1040437628942671996),(89,71939277553794800009076881),(90,761165517469425716),(91,131401304367238),(94,8120885333),(95,623986162220993608253552492668),(96,1035947774888738918),(99,62569032400989367489888392),(105,1139528917050064998),(106,9150346227178059522133),(108,70126220888283630259216516),(109,3914953238880684915729029147582519),(110,99516339626118),(111,118211594543305),(113,16913465536),(114,127558852468911),(117,421969743245000365807426344479430380036117),(119,15237379929192672763923),(120,9335169481973604876312),(121,15973769438),(122,129756533653668),(125,1067465274826399925),(128,136352864993385),(130,59243416400319521383055493),(131,869299193835159709),(132,905329640121639065),(145,954848893111279751),(146,954862087519273109),(148,136353267556472),(149,31435871731111196889595942),(152,136354408792184),(153,1139528367697362984),(154,127008022716569),(162,1040449724913033375),(167,35062058885139174781034516),(168,11363577191111229612061),(170,69823509791011909131190404),(176,7969952806079227306117),(179,1139547059529613432),(184,106115691421877),(188,10404391531424638009371),(190,14966947952),(191,67103463518288104782012558),(192,118761148981408),(193,118761685426323),(194,1130530513351966886),(196,118210990121095),(197,60449501097045837022994457),(198,1135017065582633065),(200,124807321936022),(203,1130525566757953671),(204,7674566192526900969608),(205,56825896815999337094086801),(210,106115020169376),(211,139102448681024),(212,7416406362082459566212),(213,8191327260608581329047),(214,126457259958377),(215,67102393472023290916814995),(217,7933032301282316247190),(218,1135012671898640540),(224,139104932520117),(227,11363757332347545362452),(234,106114684526745),(236,106115154313373),(243,548888),(244,869295345343234214),(245,1135034113382228164),(246,841834289473920003658074980358),(250,1315075283132653572),(251,732948758678933967724783665156),(255,3837386685926659776550),(265,2150190453584401461496005454520324),(266,3062407236757427003399),(270,108202919607636518232317959),(271,954862087519248519),(272,767611684758568444479169429510),(273,7121294493398921978023),(281,136353804714104),(282,841863306424028673925641535570),(287,139103657509038),(288,1117010369560707136),(289,981897982156013608),(300,35061985084627890731122705),(301,860288146155643045),(302,11363757328498918924313),(303,122060220833990),(304,968384431541919879),(305,309517048717031858147919454238),(307,7121222419309793493125),(308,100617462005910),(310,299617156656046248980019052552),(311,12483674284),(314,137453853221036),(315,960734560909759639418044620804),(316,12819341489),(317,4464580488031875031093),(319,1261054627659587589),(320,70428452388219436139978918),(322,1035950524204638342),(326,1017926228882399405),(327,16913375373),(328,1116998269093740657),(330,127008023060646),(331,12953575596),(332,108210298305266000844955695),(333,61964864567030738534408327),(334,106115691282591),(335,119860794826885),(336,108202919607636519910301769),(338,153942432620564),(339,515045321926098099812703469702),(341,106114617499808),(344,14362288214),(346,131402243891334),(347,16913473660),(349,2072663),(350,35061985084628990511226900),(352,139102583898198),(353,279808000370424893023302664236),(355,31133049971391630768676889),(359,277330607695589446404865884176),(361,3800421132487614677033),(365,89464347903039054343864345),(369,106115557081140),(370,70126220951341722898841734),(373,119861063303365),(379,16711024712),(381,126457259827241),(382,1387141674136010772),(383,11363757328498919055401),(385,1040449724912705683),(386,9298280526568509481108),(387,9150274193224595308596),(388,69520319028845879225467036),(395,170428463505446),(399,118761685926023),(401,62870046294216368882516103),(407,5050815193622252935072953691086873),(408,7121258456904314945672),(409,9150287705672744869909),(410,137453853221047),(411,106115691372725),(412,5030423855269925919699713086660628),(413,8560307180827153940614),(414,10331077493571800137753),(416,16980025503),(417,118210789040281),(418,1135017065381240904),(419,119998505701174801838186500),(420,1261048029516038151),(421,972895730770641055),(423,92367298945064),(424,1474612),(425,14027448510),(427,9335052405979573805214),(428,136902620020760),(430,6198808653876867432469),(434,9335052400482015543444),(435,89464680084040121072164881),(436,9298203967023910035589),(439,1076480171736342663),(441,1134999473195196456),(444,139101174472756),(445,968384433756758185),(446,118211393167520),(447,1261030437732687889),(449,623991905836202944800165404789),(450,70125667467950870095790215),(451,129757540360356),(452,6288121451134050686827150770102322),(453,1135012122142826652),(455,35062058781549237465686036),(457,127008291610825),(458,14429659283),(459,16980238529),(462,4464607518978239553574),(463,71939609662750368669941926),(464,959350843269759088),(472,105015642783903),(473,12819292332),(474,15237474527328594223145),(475,1126026365042745478),(479,36572219900358496392257556),(482,8560329687830308921480),(483,544992183452082217),(484,1040432131183157383),(487,36574359943352377787457574),(488,116011228913830),(494,824258248282652820),(495,1860034479557951543),(496,139102113947820),(497,51509978423467702036720733763787890692),(498,3652860698394811244615),(499,1391629878721413128),(500,999917878962151584),(501,116008275722372),(502,124804368744580),(506,37782141979272090424123412),(507,999895335282401430),(510,7969952822025367265413),(515,9798992004),(517,92367097438248),(518,108203214796074095909396553),(520,810731503327289365),(523,468430991934283783),(524,972895730905129105),(526,122060287877280),(529,810733705034899477),(532,8191327264457945718919),(534,16913006713),(535,69521425968616984666554568),(536,76170222747476887429636121),(537,1035945575865442438),(539,106114684543133),(540,9298127397583772942438),(541,15790705695160042651680),(542,100617461899397),(544,14899724399),(546,299617157098853697682359394321),(548,35062649189963331959029780),(549,1044941228570124454),(552,8523368653936024666245),(556,103366375415977),(557,574473699433001609407595872390),(558,886400735498763035595321565225),(559,138554371571901),(560,103915996954781),(561,15053020595190753755202),(563,2352920464969080453205648971374612),(565,9297920212204671410293),(566,113809252466820),(568,108203399286036679835312166),(570,138546787311701),(571,105563317805080),(573,138004750196908),(574,3210116308882340356121),(576,9150485859658302169097),(578,1932090971533844505),(579,4464634540023496499241),(584,118210990170247),(586,1693419987324559413),(587,99136381680793537099407385),(588,1261043631738003476),(589,299616552193145448315199102996),(590,129661352860747545828704270),(597,1693419988130258985),(598,1076479072627450006),(600,139100905988277),(617,302084875858032722286481743892),(624,93091900341310668878880793),(625,139104865804408),(626,279796514062347898620161081369),(627,16980435151),(628,186922681532436),(630,1017928976788996268),(632,106114684543129),(634,4612077878327770497053),(638,4665489062412840605506578630721670),(639,76169447934717535634554896),(640,188022797295686),(643,11363577188362450542617),(645,3136315816839273979924),(648,16980304062),(652,118211795820692),(653,977398225181523992),(658,13872496543860580065321),(660,8523395679382683246727),(664,139103657713870),(666,252559716987521837668862312452),(671,1135034664614461636),(672,462804790350056340991316879557594156417028),(674,15385134048311459332122),(675,1044945626281091205),(676,136902083084312),(677,10330415388002196004872),(679,1396180761241378854),(680,117111478493331),(681,108202919607636518030991401),(682,846776245681176689),(686,14056914437307206393894),(687,815247201609703581),(694,9298194951023394496617),(695,15436857563),(696,10330505479787026571289),(697,139104999891137),(701,136353737719928),(702,702645112270397461),(703,120411020517526),(709,13893116079),(714,99135717629532080812924953),(719,69521425955104535510311072),(725,3837386685926659776553),(727,102770058384057174979944468),(728,8597155632980245651604),(733,1134999473396588649),(735,9297969744653746610197),(740,2150098843603716459575852614696964),(742,106115422920873),(743,136347294294101),(744,999917327528419478),(761,126455112474729),(764,127557644492933),(765,136347764326487),(768,1265568125979082825),(772,309519165997544756919495245870),(773,100617260728415),(774,4612068869479248314397),(775,15385147559110341443610),(776,14698422455),(778,1261054628464893960),(779,299617156656046268773577433113),(782,36573843357952170841579545),(784,118761685917903),(787,138554371571884),(791,1648379043718479918),(792,118761685909664),(795,1071975473000079558),(796,13909313462568936325175),(797,131407076245678),(798,114852565098911132782813244),(806,35667149065317487514935337),(812,118211460210841),(819,126035018231867610875183154),(841,12101573059248096878609),(842,2150098842696874520912291057254404),(844,16711876777),(848,1135026966891560976),(850,89464311009554755215458329),(857,36574359943347428441432089),(858,36574359943365020627443732),(859,103374595022295089633804343),(870,34155991655680764046155793),(873,1787965337157812228),(874,1697903792319922196),(875,15237379927543069704211),(876,1823994134176776196),(877,1842008532686258180),(879,188031454339142),(880,3514653),(881,3547445),(882,6641530511650326749316),(886,139102650966176),(887,3547409),(888,1751958533056086060),(889,287224154039796752189741015060),(894,1540287703248609331),(896,3514649),(897,3547417),(898,3318043),(899,3481959),(900,3416349),(901,689132664120836148),(902,3547421),(903,13909313462568936349751),(905,3468379744108645072934),(906,905329640121639048),(907,1932108017655521300),(908,76170886807767536089759877),(909,905324141154082951),(910,3350821),(911,118211594494150),(913,106115154460822),(916,3481897),(918,3547433),(919,12953313437),(920,1012738319093439253098075930628),(921,1783483730447679532),(923,1819512527466643500),(924,136901411913752),(926,26296534901074886576562205),(927,103366375415956),(928,6715326495144419672197),(929,106115557138606),(931,2531609),(935,16980361406),(940,3547447),(941,9150648020036314529956),(942,9298028307393566179382),(944,463918595274367017),(945,684608721716158485),(946,7933005268139679883414),(947,905316443633033328),(950,1017930627264356485),(951,136903425572948),(952,9335092954871377789040),(953,1044962122311327951),(955,106115557081245),(960,869295345074798742),(963,1481749154430074950),(964,3514697),(968,1261048030589820948),(969,1265575272804687892),(970,136352327729239),(973,3416405),(974,15237483539476121313335),(976,3514709),(978,2810153),(981,900805695502098460),(984,1135034664614502596),(985,8043730788922128744582),(986,1035933475532513344),(987,864771401797632064),(989,1134987379439861884),(991,10330307299411780313096),(993,106115154485383),(994,981897982155833478),(995,3383655),(1001,105015844151461),(1003,119860794867913),(1005,3481969),(1007,1400683261625802772),(1008,1261024940040331272),(1016,1062973771169046661),(1018,1117012568181407864),(1019,9150409303414520447096),(1020,15237506058024617959494),(1021,999917878425141408),(1022,3416445),(1023,139102583947348),(1024,999917878962077875),(1026,15238136561972449828934),(1027,106115624190109),(1028,968384434092384439),(1029,7895918115861831000198),(1033,14966947975),(1043,106115154288793),(1049,36574359943351278141587476),(1054,31133049917344037193621529),(1055,8560307180278673342613),(1059,869294245563146388),(1062,950370032562618505),(1063,139100905971886),(1065,569519521424225367597751271558),(1066,13825712275),(1072,1076486768604668082),(1077,118209782268051),(1080,26297272838395678129823769),(1085,16980492503),(1089,8486502186286321164466),(1090,74960817064825511073480744),(1091,99135754491495030840434713),(1093,139103120777415),(1094,100617260728470),(1095,89464348038143194538647559),(1097,139101106339868),(1098,117110136447123),(1099,11437512807084491972649),(1101,7261870196599025378302320429162534),(1102,136354877857879),(1107,126458737156302),(1117,65289927250954462923260038),(1119,981902929958609095),(1122,9224335917139552092294),(1126,1035927981732978822),(1131,14942245541958624911366),(1137,70126220951332925597876375),(1138,10330559527381406916633),(1143,9297983259302731743356),(1149,1130525565214245024),(1153,1040450275608510671),(1154,14295875717),(1157,2454463750953809491419386186244116),(1159,1117011467796996216),(1160,972894630655205523),(1161,89464975092337560468619289),(1163,968391031363133587),(1165,1130525565012910257),(1167,1116972980930379896),(1169,122058744250528),(1173,9224241336047738552464),(1174,1071983719806976166),(1192,869299193835159697),(1199,66524815999006),(1206,104465887043734),(1207,1540295950055694421),(1208,106115489857681),(1210,972895731106570438),(1211,3383639),(1212,3383607),(1213,35666447904377508301373465),(1214,15973728467),(1215,2810137),(1216,188022797295667),(1217,1396180759832092725),(1218,1531287650819547156),(1219,1540278906820018231),(1220,1540278907021344823),(1221,118211393167510),(1222,7969952822025367494789),(1226,1134995625105424414),(1230,119305065267224),(1231,4280108543696695795732),(1232,1116981226327506974),(1237,1540287703248683081),(1238,959376134184804486),(1240,100617260621974),(1242,1062973770363863209),(1244,7084351452459381030966),(1246,106115355779217),(1247,16980476092),(1249,118210990096519),(1250,14429986975),(1251,106115355779241),(1252,869299743590973588),(1254,117110606307475),(1256,106113543618702),(1257,104465886789779),(1259,3416373),(1264,126456051982423),(1265,122058073063596),(1266,7969898763983680381063),(1272,972894631594893460),(1277,16980492510),(1283,100617461989524),(1288,103366241173677),(1289,119860794826887),(1295,127558517030949),(1297,127549993164837),(1298,905316444572688532),(1301,1396163717401862197),(1302,16845750444),(1304,106114684666013),(1308,103366375415972),(1309,15975348768584749072392),(1314,7969961813278951940243),(1317,1044959372122628260),(1319,103366375415941),(1320,99517749108884),(1322,3481929),(1323,257515709381291294091886362632),(1329,2433305),(1330,3210102802481504731174),(1331,972894631594926228),(1333,4280027476151066894356),(1338,1044959372659425413),(1340,7674638256168252850185),(1342,4353954070635114831892),(1347,99517748904069),(1348,972895731307806868),(1349,257506036793998641153001553928),(1352,2040009),(1353,959372833770864776),(1356,12544348967910376710169),(1360,2040023),(1362,99136086640974748803276808),(1364,2040021),(1365,1044959371854258309),(1367,963857191877664901),(1368,8523413684433733386406),(1371,136902083264576),(1372,120411020517574),(1374,9150553435095270719608),(1375,869294245495963796),(1376,137453383458999),(1377,900799093062967305),(1378,869298644079460476),(1379,2040039),(1380,16710942744),(1381,136353804632183),(1383,129757540024389),(1384,35061985084629539998564360),(1388,74960337616136971368841336),(1392,569517707998579924663146971289),(1393,972869339471618183),(1394,2039961),(1395,16980238526),(1396,869295345141809302),(1397,118211594469526),(1398,1071983720074371111),(1400,972865490711134341),(1401,16980123839),(1403,16778797215),(1404,1040435979809603759),(1408,111229993457179255739383856),(1409,106115154460838),(1410,106115154485414),(1411,7674714824508743729288),(1413,138552693170293),(1415,105014636109975),(1417,963880278937100359),(1418,103366241132692),(1419,130857387614409),(1420,1531305795311542354),(1421,1044962122310688903),(1423,106115624206489),(1425,124807187701924),(1426,99136086640974748669059080),(1428,968391031027835033),(1429,137451705606319),(1430,118761685827734),(1431,99135754491495030840434705),(1432,106113610014781),(1435,106115154444448),(1441,100617462079638),(1442,1134986279256465449),(1444,118761685926038),(1445,963870386419851397),(1450,106115154485398),(1451,104465887043719),(1456,106115490046112),(1457,999917878961823879),(1458,1531270608053510173),(1459,1135011022027219100),(1460,7047444454062500708488),(1461,106115154362518),(1464,11438107347660474605618),(1468,109959283810345),(1469,138004548583588),(1471,1531292598487629844),(1472,103366241173637),(1473,382843353869525012),(1474,16711868629),(1479,7932901679850289528979),(1480,9150454357554480742416),(1482,968380035039117471),(1483,968380035039142047),(1484,299617157098853683939135242248),(1485,106115690315806),(1487,9150589481488167305336),(1488,35061984994570192304676884),(1492,118761685434515),(1493,999917878961578119),(1494,65289669037080275546341511),(1495,972895731106570441),(1497,11437512780695877263367),(1498,62871559003799854209179781),(1499,869298093987979421),(1501,9150553421901131186296),(1505,9298127387684947132540),(1507,869298644079050780),(1510,36574359997418661516353544),(1517,99135754491495030974652441),(1519,139103120662711),(1520,76170185763930494244798588),(1521,999917878961922198),(1522,1693419988264484949),(1526,959372835784401053),(1529,1071984270166966470),(1531,31433842382079912250122248),(1534,138000857333908),(1535,869294244891959444),(1536,108202698242201285109932073),(1537,119860593524848),(1539,968391031363379333),(1541,8560262142083443769477),(1543,137454390329550),(1544,139103657771214),(1547,8191327264457543311495),(1548,118211661054084),(1549,12544348966810663755801),(1551,1396151622304055327),(1555,999917878425231520),(1556,7969898762884168753285),(1559,14020088509751603388476),(1560,139104999669933),(1563,1531289302033145876),(1564,972865490711117959),(1566,130857387352233),(1570,129757943226564),(1571,117110136520837),(1573,1540287703718486089),(1576,10810269458237556883522),(1579,99517748977797),(1580,106115020243117),(1581,53198824209243672341971077),(1584,100617462063261),(1587,3088695),(1588,137454457340082),(1589,887312492832915590),(1590,1261037034869596185),(1592,15973466271),(1598,1135023667215736916),(1599,1135043458425094257),(1600,287227781075519014810425696276),(1601,1396220895764602930),(1603,1044962122311262409),(1605,15973605566),(1607,7969930299079226622085),(1610,8043649714781443809426),(1614,93091568137790504300855325),(1616,8523395679932774531204),(1618,591805464962424588981524570308),(1619,127006882062505),(1620,170432154550327),(1621,999917878961954963),(1625,1693419988264484917),(1626,1261037034802487321),(1628,1022632168554671295363698581542),(1629,16040902799),(1631,12751593567),(1632,36574359997418661516353556),(1636,2039977),(1638,124825944802264998271008806),(1641,117112082866324),(1644,711654505246302225),(1645,954848886466486293),(1652,959372833770766469),(1653,959377234501771397),(1656,963883583378350217),(1659,972865490711109768),(1662,10330316306611035054088),(1663,1396172513494884393)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613616 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95c02288950f75 0x36c2ee85f90896 0xaec10085cd138e 0x211c4e68be081b7) (w 0x180c22543c38e86 0x110c31f85c088e7 0x261c3d48a550e0e 0xcc44b388eb00aa)) (q (w 0x193c328846b017e 0x24cc207856d0d0a 0xcc615d895708e6 0x80406d80bf11d5) (w 0x36e19880bf8576 0xcc606d85f70895 0x8a611782290785 0x83c532840f12ae))) (q (q (w 0x2fc32986510662 0x8a4198446b8576 0x4441f642298576 0x180c1c185470352) (w 0x89c05f846b1266 0x8a406d82bb05a2 0x11ac38a8932817f 0xaec05f83c3008a)) (q (w 0xf0a05fc22901b6 0x2fc47582250456 0x2fe15d822901b6 0x27345c087c30f75) (w 0x36e47582ed0e86 0x18ba113cb0511d5 0x170c3ea8641082a 0x1c1c02e82470b8a)))) (q (q (q (w 0x1eb43d487030e5a 0x6e44f185770a06 0x311c3ae88ef1102 0x1a14490864f0ca2) (w 0x21140748227041e 0x7bc5f6886700d2 0x23ac17680e7061e 0x23bc0e88c5a80bb)) (q (w 0x746295806a81d3 0x13ec3ae80e9029a 0x19c4998055055a 0x1cb412480611042) (w 0xa8c02e86910fde 0x83c34282930462 0xe9457c8957044e 0x7bc2dd80db04ca))) (q (q (w 0x23ac17680e7061e 0x17645c8069108a 0x1c040af81b70555 0x53610782490e56) (w 0x2d520afc11117c1 0x15415182ad01d2 0x7bc0a680611042 0xbb4118815f061e)) (q (w 0x22e403488450b76 0x2abc0e887ba81d3 0x19c49980e90eba 0x57c18781ef029a) (w 0x36c113823100ba 0x1a442288b90b76 0x17627d88eb05da 0x17406dc2b712d1))))) (q (q (q (q (w 0xbb46238bc280bb 0x23ac02e8b55129a 0x1fb4654869080bb 0x1a1c37c870112f2) (w 0x131c583829c81d3 0x24cc4108881015a 0x1e440e181b900aa 0xe44074815902b6)) (q (w 0xa743a18a10815b 0x3a40ac414d8756 0xe440a688810372 0x4744338069108a) (w 0xbc051414d81ce 0x574410805516d2 0xddc1c880e906fe 0x2f1c0dc83cb158a))) (q (q (w 0xa744408069108a 0x22e4186830f14a2 0x1740a685bb00ba 0x1d0c58a402f8b76) (w 0x2afa051c3ab053a 0xdfc14b882103c6 0x1a442280a31102 0x47405688668147)) (q (w 0x211407480a301ce 0x28a056c39100d2 0x57c64187570e02 0x22e401782df015a) (w 0xbe02e86870b76 0x1fc4189848d08bd 0x19c417887bb0416 0x2b662380a382be)))) (q (q (q (w 0xc72024c5f50091 0x25e43f586910ca6 0x1a940a6c7250e52 0x2202113c687042e) (w 0x145c2d842298156 0x8c62d4820f0baa 0x8c40a6c14d0491 0xc3456286870c6a)) (q (w 0x24cc033830f03de 0x532118c069108a 0x70c27f414d8d0e 0x1a44228249836e) (w 0x10245584293978e 0x194437c8977130e 0x83c1498bcd02ba 0x16a4118894d029a))) (q (q (w 0x24cc033822712ae 0x2b43dd84db03a2 0x29443438069108a 0xc3418781ef06d6) (w 0x1742dd802f0146 0xc7a051c15f1172 0x28e26b80a30a2e 0x2114218804912ad)) (q (w 0x12602e80a300d2 0x19c34382491799 0x255a056c069108a 0xe220a6c7610452) (w 0x140c10785770502 0x25e44bb831d130e 0x16a40a687e10df2 0x255c05686530ca2)))))) (q (q (q (q (q (w 0x12449980670ec2 0xbc34385bb1172 0x211402e80a3129a 0x1594433402f80d2) (w 0xb5c1eb402f805e 0x1a9c35f404986ea 0x28e19f826e80bb 0xd42056c591173d)) (q (w 0xba434a414d8142 0x39c01e857c82bf 0x253423a8940807b 0x5f46138c0283a3) (w 0x8a62b4855b044f 0x22d2118c58f0add 0x9264a98965078e 0x15641be85671805))) (q (q (w 0xa4e35185728503 0x22fa151c2bb1292 0x135c38f82310ac2 0x147c0ed8228855b) (w 0xfbc33489b48663 0x1e8406f84e9181e 0x18343a686190996 0xcc443184e1003e)) (q (w 0xab449e80ff0b0a 0x7e151896705c2 0xab62d184c71039 0x1e740db81c30aee) (w 0xd8c3a28833077e 0xb8434380f709c2 0xcfe2b288628663 0xc449e852b0662)))) (q (q (q (w 0xa8c4b3801f1292 0x259449789530492 0x34c4a4401f85ee 0x34e2de82bb09ce) (w 0x147c45d8b630529 0xc5421081450b0a 0x70c156424982a6 0x1d343808c6d036e)) (q (w 0x14ac2b2886309c2 0xa8c2b0817c8547 0x9244a480bd127a 0xbdc4b280d312ce) (w 0x24f200fc01f125e 0x147c29589490062 0x13041188c0281a7 0x926210841b0cb2))) (q (q (w 0xa8e2b08557044d 0xab64a48031127a 0x92629c81e10492 0x24f40188ab91291) (w 0xcc642085390aae 0x252432c84c1044d 0xcc429c81e10062 0x89a1b5c8410492)) (q (w 0xdac49e82278ac2 0x78429c82490662 0xbdc4b2801f1082 0x984203401f925e) (w 0x101a124cc29148a 0x24f4385806b1872 0x30a412489490062 0x9261a881e10a72))))) (q (q (q (q (w 0x24f44c684d9044d 0x1ac2034227817a 0xd4405e893d044e 0xbdc4b2892f003e) (w 0xcc61be8c02844f 0x6e435a81a90be5 0x218c2be8b8f10fa 0x21041c9855b0a9a)) (q (w 0x1a1c19882f10016 0x18c20d4c06b127a 0x35c5a443318982 0x6a626f83310352) (w 0xd2c0a282310ae9 0xd4014844e828b 0x300c40084bb0622 0x15a42ad8407117e))) (q (q (w 0x161c0a2837701ba 0x6a42038c070502 0x262c2bf800c806b 0x101c01a814b0662) (w 0xc5411389490352 0x24bc00f824906a2 0xc7a006c2f712ca 0x19dc2be8a6b0996)) (q (w 0xd642088630372 0xd449e84d7063d 0x12444b3887d0452 0x3415682490502) (w 0xbdc4b2892f003e 0x9d42798a50801b 0x19ac339856102fa 0x177420f844c828b)))) (q (q (q (w 0x44427b849b080e 0x2ebc4a489f101ce 0x155c4b38c030cee 0x76c43185630b42) (w 0x15844c681d310fa 0x9244208351028a 0x17cc107844a828b 0x22ec3328421063a)) (q (w 0x1a1c18a803516fe 0xc44a4857d10fa 0xa4c4b340358bba 0x1be43cd8979006a) (w 0x252435a81590df6 0x51449e80310afa 0x340db81db03a6 0x92442083510d0e))) (q (q (w 0xbdc4b2892f003e 0x24bc17b896501a6 0x7e6358a88801b 0x2a1c49e80e70d69) (w 0x5240a08407180e 0x1a0c19b82ed12da 0x112a018c0a112a6 0x137c57040358446)) (q (w 0x2bc420382f50606 0x4ec29382610eca 0x27941d081688143 0x78c15140d38a66) (w 0x259405e893d0a56 0x52e0e1815c828b 0x17742d48c871209 0x19dc255869112a6))))))) (q (q (q (q (q (q (w 0x1c0c0a541a992ce 0x207403081a90fde 0xec2b28863028a 0x259405e893d0d0a) (w 0x21f40e982a2828b 0x2f449e852b196a 0xcfc1a887ef0e06 0x113a0a5c0bd127a)) (q (w 0x113a028c051008a 0x1441968043009e 0xcdc2ab83fb1426 0x24f4295806b080e) (w 0x15846014051817a 0x18442d48c870353 0x12ac34889530bba 0x24f40a280510296))) (q (q (w 0x259c33b8685017a 0x1464b288e70076 0x135c06f85570351 0x21f40dc8862828b) (w 0xbb45cb803118ae 0x8d4332825c8063 0xc41a8856910c6 0x1fbc3f386e30f36)) (q (w 0x19dc4a985f30956 0x8f40a9803b12ce 0x52c21084508297 0x20220a5c51f0982) (w 0x26415341a9917e 0x154431881d098e 0x185465a837f036e 0xd4420887030d6a)))) (q (q (q (w 0x12ac018887d0fde 0x254c2f981470d06 0x6a423783930afe 0xec4b386770296) (w 0x24f428f823d02a6 0xc64b281450012 0x2660a48141080d 0x101a0a0c51f1751)) (q (w 0xc404c81411386 0xc647380511292 0x8ac028c9d3080d 0x27c20a0c3a9065a) (w 0x24f429580e101ae 0x5041bd8949017a 0x334c49e40d7916a 0x159449e40e1817a))) (q (q (w 0x5161bd8949017a 0x3840a287150dc9 0x101c3b3822b07a2 0x25241d4815301ae) (w 0x35e45a814106f6 0x2f449e852b0545 0x3860e981471292 0x64405e876d1279)) (q (w 0x2e520a0c0e1074e 0x252428f858717c6 0xda2070c0e10282 0x50601d851f0c06) (w 0xea449e81910ed9 0x5044a48aaf017a 0xc445a80d701c2 0xc6473896502a6))))) (q (q (q (q (w 0x34c675812d080d 0x2844a480bd127a 0x2102069c1e10e36 0x3447380d30062) (w 0x3617b8965125e 0x106c2c1825f0ae9 0x250a018c46508de 0x1b52069c6850d06)) (q (w 0x2f442c40d781fe 0x10c19640e190b6 0x2fb41a84141808a 0xd601a8458828b) (w 0x25340e880bf005d 0x2fe013846c805f 0x1720a5cae5106d 0x109c31b41918b02))) (q (q (w 0x76c0ec41a98c66 0x89e1d28af88447 0x3fc00383f508e9 0x8d625c864a8453) (w 0x92617881110621 0x4761a8811d17fd 0x28ac18e82630601 0xb8434687570e9a)) (q (w 0xdbc22a42618cfe 0x101a131c4530bb2 0x57c18b42758272 0xa0618a80030636) (w 0xada151c6331915 0x127c49642ad8d92 0x9d465042f78c66 0x7e00f835084eb)))) (q (q (q (w 0x9d613a812f1941 0x5c64b8817112a1 0x2c605883bd0361 0x2c42af84610335) (w 0x302a058c10f02f6 0x9fc140410f853e 0x12ec50987b282f7 0x2c6c229419b8982)) (q (w 0x1341314281884a 0x443e242638086 0x15a442a855b053f 0xa7e009829e8663) (w 0x27ea19fc0f9029d 0x22d21a5c6330b22 0x1eca1b4c8a30d92 0x1c040ad40118022))) (q (q (w 0x21c4456436b8eae 0x1d1c0e3436f9156 0x68c0bc415982b2 0xb41a384d50dae) (w 0x3ac38286f303e6 0xc5400187330e6e 0xc741088a2b12ee 0xb6170868d12f2)) (q (w 0xe3a075c581053d 0x68e07b817986c6 0xb20acc1b902b1 0xb8412e867f05fe) (w 0x14dc0c08330805b 0x18840d584ac8303 0x6ae2c2853110f6 0x15bc60784650ae9)))))) (q (q (q (q (q (w 0x168c0eb857483e7 0xe1217fc46f08ca 0xd421a3c29f1426 0x1bc413b437786ee) (w 0x1c5c10d83f30e9a 0xd541b08a650892 0x133423a867d01fe 0x22c4455813306de)) (q (w 0x86e456840f05c2 0x96626680f904b1 0x41c0b8833d1391 0x764450821b06a2) (w 0x1e6c54c884b03b6 0x14143d687a70e06 0x22b4344840f099a 0x1a5c29d85211052))) (q (q (w 0x22ac56388af1152 0x4ca0ecca911552 0x2aa40ec88b91542 0x198420681ec8267) (w 0x1644445897483b3 0x22b426b802b0437 0x4fc0d7402b8576 0x6be0e583af0b26)) (q (w 0x4cc45b856b06e5 0x22dc288837284ef 0x1b141a7433d8266 0x22dc19e834f915a) (w 0x158c1b9433d8266 0x32021aac133116e 0x22b432c882906ba 0xd5445580bd0cf2)))) (q (q (q (w 0xebc1d488691142 0x4cc45b833d0722 0xdca13bc2771096 0x120c31082430ab2) (w 0x2f445682770b3a 0x3302121c133116e 0x145c1a742778d0e 0x90c4558133116e)) (q (w 0xcf40158372867b 0x4cc45b82431156 0x90e34384448057 0x22e2015c02b1169) (w 0x4cc45682bb06d2 0x102c45b41339542 0xac45141338266 0x44c1a8402b8266))) (q (q (w 0x4ce4b683508227 0xcf6237858f085d 0xd42178c2f106a1 0x188432c434f949e) (w 0xd761c0835086ab 0xd42102c20506a1 0xc2c1a841f983f2 0xc3e18783508617)) (q (w 0xd42186c30d06a1 0x4641a8436986ea 0xc4618883508233 0x482189c31306a1) (w 0x46c1a8412185f2 0x49e17c81268237 0xd42085c10b06a1 0x4541a841118222))))) (q (q (q (q (w 0x47e08f8350822b 0xe32176c2ed06a1 0xbbc1a8436f85f2 0xdc61b8835085df) (w 0xd42100c20106a1 0x82c1a84207840e 0x83617c820c8417 0xd421b9ca3906a1)) (q (w 0x281c1a8437587ba 0xe065aa835086f7 0xd421c1cb2906a1 0x213c1a8438594a2) (w 0xe3625883508713 0xd421d0cad906a1 0x2a1c1a843a59686 0xeae5918350874f))) (q (q (w 0xd421dec2f916cd 0x1ac1a843c38e7e 0xf1e4e4835080d7 0xd421e5cb5706a1) (w 0x32541a843d198c2 0xfb662b835087bb 0xd421faca4506a1 0xbe410f440b935a)) (q (w 0x49617c8124843f 0xd42208cc2906a1 0x6c1a8441b887a 0xd5e1ab83508037) (w 0x108a010c02106a1 0x2ac1a8442385f2 0x109e2af83508157 0xd42217c45906a1)))) (q (q (q (w 0xd941a841a5834a 0xd061a0835086cb 0xc22218caab06a1 0x7041a8430985f2) (w 0x3ee07d83508383 0xd4221ec91106a1 0x1f0c1a84445939a 0xcde19b83508893)) (q (w 0xd4217cc2f90b7d 0xa341a8433b8676 0x36606c8350851b 0xd4206ec0dd06a1) (w 0x311c1a8444b8aaa 0x41e083835088a3 0xd42134c26906a1 0x2ff41a8406980d2))) (q (q (w 0x5860b0835088a7 0xd4201ac03506a1 0xf41a8402f805e 0x1260248350807b) (w 0xd42124c24906a1 0x5c41a841098212 0x2c6058835082e3 0x252a1a8cc5906a1)) (q (w 0x1dbc49f44598562 0xcf6291833c88c3 0x30e2235c2e11939 0x2bb4221421f843e) (w 0x7c417e44438496 0x18e031854a83e3 0xb0217ec36b0639 0x1fea1b5caf315ce)))))))) (q (q (q (q (q (q (q (w 0x210a236c5890752 0xc241c444739522 0x113c2d68397137e 0x161445d8bab068e) (w 0x12ec23281ab0ab2 0x147c2b585310952 0xc26288887b0566 0x2f7c0f2807b191d)) (q (w 0x262c2b583090132 0x6ac25d837d0952 0x147c43d84e30a62 0x158c0b385110b0a) (w 0xe3a0d5ca9112d2 0x19fc0d141e581ee 0xea414b88e9070a 0x11cc35f839101c6))) (q (q (w 0x19cc33585191296 0x27c42b288650262 0x6ac35583050a56 0x12ec3eb41a38ac2) (w 0xbbc1b883108357 0x19f40818178860b 0x6ac1c9856e82f3 0x4a21a3c5850b46)) (q (w 0x109419d437186fa 0x10f42d485f5089a 0xcec33789f086fb 0x113422b80470816) (w 0xa3c07a4047887a 0x82c08f803709f2 0x11c201bc43d123e 0x2c3c36140f58caa)))) (q (q (q (w 0x321c31985fd073e 0x1434337866b0a26 0x39c0ad428f8842 0x10460f08410873f) (w 0x262a21ec5a911c5 0x15842ab8013122e 0x113c5d580be8027 0x2fe26b83fb13e2)) (q (w 0x2fa006c00d11f9 0xa7c0d588bf0b06 0x4c2b085570a3e 0x15642b388be8027) (w 0xc643318c00817f 0x1fbc3f287590f8e 0x11c600384748633 0x11ce2b38559053d))) (q (q (w 0xbfa1f4c58507d1 0x1a2c18c42ff8976 0x11042a94319842e 0x1f9418c87c70722) (w 0x38607088648633 0x1e644bb89810c19 0x209c43284cd16ca 0x23ec19a444188e2)) (q (w 0x78422085770752 0x106c3fb87228883 0x239220dc44105da 0x3fc2e788b70f26) (w 0xf143198cf08883 0x17844aa8c3d194e 0x259422080d50bba 0x13ec20d884312ba))))) (q (q (q (q (w 0x177401a43c5886a 0xf0a01ac95d01aa 0x56c073833306ee 0x25544d587ad0e06) (w 0xd445b8067029a 0x23a420d8843078a 0x1c8a01ac4cd017a 0x2ba43c040d585ea)) (q (w 0x2d841418b36878b 0xf160f0813b078a 0x1a044eb879b0b5d 0x23a41e2894a8837) (w 0x5cc1f14035806a 0x6540c7827d003a 0x11ac3a686e10206 0xc6a00ec6570d02))) (q (q (w 0x1b4c3744173833e 0x64c5d9827d012e 0xfcc1f881bb02e6 0x134435884e9003a) (w 0x1d4c30686570cba 0x1b8417081030836 0x1b8c401874d0f42 0x13aa00ec68108d6)) (q (w 0x1b8c3d08803185e 0x11bc2ba40978e9a 0x120c32c417388ca 0x9bc59583d2831f) (w 0x2b944a54193852e 0x9f65a58af0833f 0x67a1e2c4531255 0x107c1db43e38562)))) (q (q (q (w 0xfec22784570bea 0x19ac26b8551109a 0x13cc0b543b78a66 0x135c219804f0a66) (w 0xfec22784570bea 0x15441db884d0a66 0x66e2a884d90336 0x15845098bad053d)) (q (w 0x101c03983fb0aae 0x14cc0cd83fd0aa2 0xede14b86c08337 0x4626d84d90021) (w 0x7141fec56510c9 0x10ce0cd884311fe 0x21fc219852b121d 0x210c2b288650372))) (q (q (w 0x85c54544338336 0x1e5419b832c8883 0x207c165844111d2 0x10c02289550bba) (w 0x101c1be804700de 0x39c0138121110a 0x66c421896507f6 0x14ac2b280550866)) (q (w 0x4c4a585570356 0x3ca022c19b0346 0x3294226853f050a 0x6ac05d808b0c06) (w 0x3c00580130aae 0x1142b1819b0ac2 0x3e2de852b07f6 0x78c022c1310b45)))))) (q (q (q (q (q (w 0x3c40f86c911fe 0x15842ab81ab12ca 0x3e295856312d2 0x158c00781eb12a9) (w 0x10f2007c3fb0ac2 0x44420340478bea 0x15ec20f80368117 0x155c0d5844f0ac6)) (q (w 0xde295800f07f6 0xe441d4838f11d1 0xd8c36488ff0d82 0x129c25480f70cfe) (w 0x158c2bd886512d2 0x6ac227894b0aca 0xfec29585570026 0x3c0cd884312ca))) (q (q (w 0x814188400f806e 0x81c18840f386ba 0x133c1f88c508243 0x13ac274802303ea) (w 0x1f9c3cd80ff01ae 0x35e07383108047 0x68e33c85df04ed 0xdaa0f5c00b0e81)) (q (w 0x312c4a541f58576 0xfc02b42059262 0x1e6c3c4831d03da 0x1fbc3f387ed0eb2) (w 0xfe34385eb17ca 0x15e3fa8ac70181 0x30666d8423106d 0x1ffc149800706d5)))) (q (q (q (w 0x1172142c5630526 0x1b448f4293881e 0xaa036c02b00f2 0x2f446f4079885e) (w 0x108438f435d91ba 0x194c3328a6a86fb 0x806100802a87e3 0x10ea1fdca91124d)) (q (w 0x2b9c1ad84850722 0x15ac160893510b6 0x23d44a482c90ac6 0x1a3c0cf883906d6) (w 0x216a211c1c10056 0x67c41c81c50ad6 0x108c1b588f50d1e 0xb2427283fa8847))) (q (q (w 0x85c57383911292 0x237c1608ac71286 0x20e41b588f50846 0x3324015868f033e) (w 0xb2620d87e68583 0x1afa12bc2570055 0xa42298585078e 0x4540f0852302de)) (q (w 0xfd4203402987c6 0xf8c014852303c2 0x5b42c28baa8053 0xa409c81e10a46) (w 0xbc4187402987c6 0x4e448f436b8216 0x19b4186412f825e 0xbbc10381928273))))) (q (q (q (q (w 0x64e1898139061a 0x2552186c6990055 0x93410b85dd188a 0x18f42e14245848a) (w 0x85c18e865f0cc6 0x11c22689550bba 0x25dc3e385090812 0x1c9c39287fd12f2)) (q (w 0x6ac1fc848d048a 0x15dc2c0813103de 0xe2c00d86c1078a 0x207c26685cf0596) (w 0x2b2c36288e9127e 0xddc1a6802909f6 0x154015837900d2 0x10d4006816f010a))) (q (q (w 0x101c03582e30782 0x30e4208819302d2 0x1a5c29c81e1144a 0x7840b8406b8a72) (w 0x916362893c82d3 0x64c1bc8069127e 0x30e404743c795ca 0x784549852f02c2)) (q (w 0x9343d2896e811f 0x4040f782b90aee 0xf1403283d90d82 0x207c171838b0036) (w 0xde41e380bd1262 0xac0f0819306ee 0xa427d8ae51596 0x6940358169011e)))) (q (q (q (w 0x85c1ce401b83c2 0x860d2802080d7 0x78417682e3044e 0x1a200dc1930036) (w 0x46405e8285048a 0xc1a047c0290036 0x2cc404a416195ca 0x1c34316862b062e)) (q (w 0x256401855d0eb2 0x3d423f80930585 0x1e6c383819509de 0xc743a987550e12) (w 0x197c34e869f0d5a 0x204c45340f58cfa 0xfbc22784c10356 0x5a63a9879b09de))) (q (q (w 0x2a420a849d0f99 0x191430485c30aee 0x134c358863d0d82 0xf641a682e30552) (w 0xe6c1cc866307aa 0x5a418b831d0722 0x5b4027809501ea 0x6ec4cf893100e6)) (q (w 0x207c487821710fe 0x2b9447480e112ba 0x16f407384fb03ce 0x19f4266808f0d12) (w 0x42c00a844908e2 0xac2f18171022a 0x7840b98153034a 0x1c00d81190226))))))) (q (q (q (q (q (q (w 0xb2c51d40958052 0x207c03287a3042e 0x14ec4ce8b1911d2 0x5c401585e3012a) (w 0x7840a98449034a 0xa42668471011e 0x6c08a810b002a 0x5600d808f02c2)) (q (w 0x23c00a8ae512c9 0x23e05e8028802b 0x5b2038c0710055 0x78438d8047808e) (w 0x1cc2128109133a 0x45448f8153086a 0x23c4aa801b0216 0x3640804095802a))) (q (q (w 0x23c4aa80950bba 0x5400d8119022a 0x25617683c8811f 0x1d6c22186191601) (w 0xfbc12681ef0b52 0xb2c25c869300ca 0x7840b88965103e 0x1e7c3968a550fb6)) (q (w 0x39c49889850f46 0x2d401584710cfa 0x23c00089550036 0x11a054c0150052) (w 0x25405a81e10a72 0x247c054842500e6 0x255400d810b022a 0x54014808f0002)))) (q (q (q (w 0xaec36280688003 0x400a802908c2 0x4385801b0232 0xaa000cae50036) (w 0xd8c00e40159992 0x33c25280b88037 0x77413282d704ce 0x158402b401d80ee)) (q (w 0x11e129802a8053 0x250a034c52306a9 0x1a2c5658077958e 0x17ac4aa408f862a) (w 0x2f440b40958bc2 0x210a054c819103e 0xdca05ac865038a 0xecc1c689bf0516))) (q (q (w 0x319c65940b98a22 0x1a3404740d99306 0x3d615d82c0811f 0x260a080ca9908e1) (w 0x76c08341098d0e 0x42e0e4829a820f 0xd1a089c591051d 0xbb40f441618a3e)) (q (w 0x64e340846a82d3 0x720d2c4a105ed 0x1a1c1e7401d8012 0xf63b1803c838b) (w 0x1720bcc17908e1 0x3fc28541dd852e 0x7a632b854e83cf 0x19b41c280a30271))))) (q (q (q (q (w 0x13345bf84708147 0x89e16a802a8273 0xaa0fdc1fb0055 0xb4401541f983f2) (w 0x94e16c802a849b 0xaa133c5f70055 0x17f4015428f8c06 0x20e041802a8537)) (q (w 0xaa043c0870055 0x1f401540898112 0x1d603a802a80fb 0xaa112c2250055) (w 0x8b4015422f845e 0x7f60fe802a845b 0xaa101c2030055 0x8ac01540818102))) (q (q (w 0x946128802a8457 0xaa127c24f0055 0x8f411b402b84aa 0x8e611e8238846f) (w 0xb72106c23d0419 0x8f43034255847a 0xc7417382ce847b 0x1fbc3ac8243183e)) (q (w 0x8042db42c38d22 0x16cc145820c85a3 0x8b42eb420d8b6e 0x5960b2825685ab) (w 0x135c2c284fd04bd 0x1afa16bc5170026 0x10242bb828d030a 0x140c175829f041e)))) (q (q (q (w 0xa8c0c8831d130e 0x1a4432986510b52 0x25e44bb87ed0722 0x17b437c870101d2) (w 0x1d844ab868512ce 0x6162b0829e81d3 0x48216cc2a30322 0xb8c35d82970cda)) (q (w 0x162c31985890546 0x1d844ab8561053e 0x3a40ad80e70aae 0x7f412740e980ce) (w 0x3e40e1826c8243 0xbde115840685bb 0x3ce336811b01e5 0x46e28a84470a1d))) (q (q (w 0xc1e10183ff0e31 0xc6a1a3c22d1605 0x2a921aacca9186e 0xdce498881f0902) (w 0x1fe42bb8629076d 0xde64bb840f0a02 0x32a1c2c3c10465 0x1afa020c0cf0082)) (q (w 0x2532065c6c108f6 0x7d449988eb01d2 0x7d603e8ce881d3 0x33dc0b68137080d) (w 0x5b40a0840682db 0xe2e0fd824e82db 0xcb21c6c557053d 0x20b21cdc22b0292)))))) (q (q (q (q (q (w 0xee411c43b78076 0xc0c17a886b0652 0x1fc0448073080e 0xc9a039c13b02d6) (w 0xe0a03fc1b50472 0x8ac5b5416b880a 0x80c53a4137826e 0xe9a0dac2670b52)) (q (w 0x23340234303822a 0x96c015404784ae 0x9ba12dc32d0656 0xecc179832d044a) (w 0x1b2423842f3911a 0xe0e100837a8653 0x721d3c24d04dd 0x1f41c5401d8136))) (q (q (w 0xbd42768407044e 0x4dc11686710ce6 0xa6c462409b868e 0x19b43388ab10baa) (w 0x8b4132826b0c6a 0xea404d8347026e 0x35609680d48137 0x5a2096c20f0389)) (q (w 0x5a61b482e3044a 0xa5a0e2c2c91965 0xea41cd426583f2 0xf4c132831284d7) (w 0x7b41ab80d684cb 0x87410083890682 0x330206bc3c102a2 0x6f40a8c4770afa)))) (q (q (q (w 0x35c473895f0686 0x1f94371879b0f8e 0x6b45f287ef0fce 0x19e44ac83c1125e) (w 0x218c28882b30c52 0xa7c25484930ad6 0x1dc44a9868310f6 0xac42c285590ace)) (q (w 0x101a06bc6cb0576 0x115408784df0086 0x147c06f898b051e 0xa7c25484a301ae) (w 0xac443d85670ab2 0x10e365893d0576 0x1fbc3ac82171135 0x242a06bc7e50f8e))) (q (q (w 0xd0c0de84770afa 0x2f9406b88e712be 0x1b2c43186790782 0x101a06bc5e70d06) (w 0x137c029884d191e 0x1c7c0db815100a7 0x35c49786ed0a3e 0x12a425186830bce)) (q (w 0x1dc414f89531976 0xf042b585670ab2 0x14441c886790b0a 0xac4365887b0c52) (w 0x1b2c49e80430576 0x35e14284768087 0x1a1c47b803b11c1 0xb8401f40df8d06))))) (q (q (q (q (w 0x77c40883030206 0x200446a87b70cf2 0x23cc478885107d2 0xd0c21488f911fa) (w 0x16141ca80690a46 0x12a4021856b0926 0xaec158887b0a62 0x1c0c4728022807f)) (q (w 0x32cc0e287ef06be 0x2352011c0f90cf2 0x6e413b862307c2 0xd041c4886f137e) (w 0x23c442880f90046 0xacc1cb88ed11f2 0x14c424981ad10f6 0xac428880d701be))) (q (q (w 0x10c2b586790576 0xd2c2394023807e 0x10c0d38023007f 0x14a011c2bb0562) (w 0x11cc257821b0c42 0x2fc28f858510f6 0x224c35980b880a7 0xc2406b803b0f6a)) (q (w 0x6dc27380df00a6 0x10c011816108e6 0x8e2b182bb0562 0xee2c2831f10a5) (w 0x10b2021c5170351 0x6dc13b40b98046 0x20cc1a683d7017f 0x23ac34182f905c2)))) (q (q (q (w 0x8c4ab8941108a 0xf5a06bc67b0172 0x1fbc1a68703054a 0x1a0c17084951066) (w 0x254c47388410ec6 0x2e406b86c5127a 0x9c091808c81af 0xc3c127837703c6)) (q (w 0x35c10083d307b2 0x1ae431d824d055e 0x35e33681ad0172 0xa5c31281fd070d) (w 0xd1400640df8172 0x54605c83c10046 0x6a6118818f053d 0xac40e880bd0489))) (q (q (w 0x35c36041bd8046 0xa7c05c81a901be 0x161460786690462 0x19b405c8883037a) (w 0x35e0de8585181e 0x8c4ab806b11d5 0x254c03588e681bf 0x1ae31480df0d8a)) (q (w 0x37e31284890b65 0x7164ab848711d5 0x1ac36080df052d 0x1ae0de85850172) (w 0x1b0406fc66d10c1 0x1a3c11e806b0752 0x1614607866901ae 0x2e40de8231053e))))))))) (q (q (q (q (q (q (q (q (w 0xbe40f6406b835a 0x1a443f3879b12c2 0x2dc206bc6790046 0xb8c18582df0cda) (w 0x1f1c10e80d70402 0x1a443f787e50eb2 0x250447586830cf2 0x161405c802312ae)) (q (w 0x86e07f81ec81af 0xb8c18980e703d9 0x1f1c10e821b0402 0x1a443f387e50f36) (w 0x254c47388410d06 0x1b1433b8959127a 0x1a4249862901ae 0x35e05c858b037a))) (q (q (w 0x23ac06cc68301b1 0x364473421d92ae 0xd4410e86c512a6 0x1aec1c882970cda) (w 0x8c2c280d70d82 0x6b40a880b9037a 0x2b3c30b40d780d6 0x255c4a088450d06)) (q (w 0xf43418cc081b3 0x1b1449e89531082 0x117c0db867b01b2 0xf4c1ec834d05c6) (w 0x28b404c822703f6 0xea419a85d10cd2 0x11940d6858501ae 0x8c03580690b16)))) (q (q (q (w 0xe7201ec0b9037a 0x19c10b8b990c82 0x211447586830cf2 0x1a44b389571282) (w 0x35e05c81bd0046 0x218c1618bb710f9 0x86c60d827305c6 0xae414c81e90d4a)) (q (w 0x1cb43cd87c70826 0x1f9418c8b990eb2 0x85c03387ef0fce 0x239c42084ab0d06) (w 0x19dc4ac893d12a6 0x124c2c280d70d8a 0x2e42c581bd00d2 0x52411c8b0281af))) (q (q (w 0xea419a85d10cda 0x1ac2c5803d01ae 0x16140a880b9035a 0x740ee403d837a) (w 0x4d413a829f0992 0x1a42918659031e 0x89c137401d8b0a 0x1b041eb86a90c6a)) (q (w 0xe444c1406b8d7e 0xd3405f80d780d6 0x1d642c282f90a0e 0x1a1c34887ef0dc6) (w 0x250433c8845031a 0x8c0de803d003a 0x78c0b840d98172 0x22041218821026b))))) (q (q (q (q (w 0x23ac33c80d90156 0x5440c68941108a 0x8c0de803d003a 0x1d6406b40ab8172) (w 0x2fc41987ef069a 0x1a1c33b85850d22 0x74420893d01fe 0xb8405c81bd007a)) (q (w 0x35e05586c511ce 0x18d413781fd1495 0x17436086a9053e 0x13a202ec5a90d7e) (w 0x1e6c3808615087e 0xe444c187530eae 0x3fc06b85dd00ba 0x210449e858502a2))) (q (q (w 0x2e40de803d003a 0x2ac36288e70d0e 0xb8c11383d281b3 0x1b04354863504de) (w 0x6dc5d041718d7e 0xda413283db01ce 0x5c41c88297044e 0x1dca0eec6770172)) (q (w 0x35c06c85dd0b52 0x24f4473884103ba 0x742c280ab0d8a 0x2ae05c81bd007a) (w 0x2ac19a866d068d 0xf40de85850172 0x1601180048157 0x12543f7870311c9)))) (q (q (q (w 0x5444a088eb01af 0x74055800516f2 0x2e401181bd007a 0x24f406b88e681b3) (w 0x2de40a880d90d8a 0xf400e80050156 0x12206bc0b9037a 0xe7c18840d983c6)) (q (w 0x3645a2891303de 0x1aa431a826f05c6 0x2e435f86c10cda 0x5ea0eec02300ce) (w 0x5ee1c8829704e2 0x1d64381872d03ba 0x19e434386910fde 0x2e44b0894111d6))) (q (q (w 0x77601181bd0b0a 0x6bc0798529080d 0xb74121886310fa 0x18d413780d9103a) (w 0x1afc360866b0d52 0x5ec34385850172 0x1a443f787590e06 0x256449e88e70d0e)) (q (w 0x35c0ee86c50cee 0x74002806716f2 0x54405c81bd007a 0x100c5bd40ab8156) (w 0x13b406bc6250412 0x19ac14f80990c6a 0x174415186c10cd2 0x2ac1d483350c22)))))) (q (q (q (q (q (w 0x2e40de8585007a 0x2ae03481a8807b 0xa7c1a983910d6d 0x14bc2d1841d0aae) (w 0x1d644bb86df03c2 0x36624a87ef0fca 0xac44ab88eb081e 0x3ce05c80230156)) (q (w 0x254c4738b1301b1 0x2ac15880f30d8a 0x6b401e81510172 0xa5c046812081b3) (w 0x8ec36083cd0016 0x167c2c5841905ae 0x97c01d831f0952 0x2e42c284d70a2e))) (q (q (w 0x23aa005c0d9007a 0x239a046c9570e1e 0x23436289530e1e 0x2c15880d31966) (w 0x2e0d681510046 0x102c2c580a30d75 0x97c01d831f0952 0x2362c284d70a2e)) (q (w 0x239c58986390d21 0xbc362867712a6 0x2c04682b101a6 0x6b401e80230172) (w 0x1a0c36289528017 0x19c1c88bcd038a 0x167c00286c1036e 0x97c055803b0952)))) (q (q (q (w 0x2e42c284d70a2e 0x6b401e81510046 0x225c47540a38016 0x2ae3f7875912ae) (w 0x1b144a9889711cd 0x14943f787590156 0x8c33d80a301a6 0xf2051c00b02a2)) (q (w 0x28e05c80a3011a 0x2ae4ab876111d5 0x1b144a9876111cd 0x2c05182b10156) (w 0xea005c1510046 0x145c12f86c10952 0x5b201dc58509ae 0x14bc0f081f501aa))) (q (q (w 0x94c1ec40a38752 0x187403189951042 0x2e41e0802310ce 0x218c37e825c80c7) (w 0x25dc03186c512a6 0x1fbc3f287030dc6 0x2e411183a91966 0xf0c0e9880a80c7)) (q (w 0x5a401081330892 0xea4051800500c6 0x18e06982b10172 0x14bc0f0846d0309) (w 0x169450f40ab8c22 0x18fc32485c11226 0x103c2ca849707de 0x1cb4011896712ae))))) (q (q (q (q (w 0x1e243f287c70fde 0x158429f40d98fda 0x16541f788050cd2 0x36436289531626) (w 0x14943f287ed0f12 0x1a3c11e82b101a6 0xec03180ab000a 0x2c01180b90752)) (q (w 0x3660a8803d035a 0xbc0db86771799 0x1403380d90042 0xec06980630156) (w 0x2e40d6800b0752 0x2e01e81510046 0x70c2d185570d41 0x1a1c07b86b3017e))) (q (q (w 0x15940c688eb10ce 0x1401e85850a2e 0x2e4011800b003a 0xbac3d840218cf6) (w 0x17742d185570b52 0x3dc1df8833036e 0x218c34382e106c6 0x10c01086c511ce)) (q (w 0xf42c285170aca 0x8c005801d000a 0xda400f40218172 0x840b8840b052e) (w 0x135c28b825f063e 0x2c01e80b90b0a 0x23ac1c88108803f 0x1fbc3ac82d90046)))) (q (q (q (w 0x634475849500c7 0x2fe005803d0046 0x34e00582d90079 0x1eaa06cc1e107b5) (w 0x3640028cb50aca 0x16dc2da840108be 0x177438085a903fa 0x21f4084827b0eae)) (q (w 0xe4414b83af044e 0x2fc36288e701a6 0x2c01e80230172 0xb4205fc01f0562) (w 0x90c2ee85a905d6 0x6440b8858d10fa 0x2c01e81510546 0x4d440e8001000a))) (q (q (w 0x8bc12840d38172 0x90c08f84070bba 0xda443e82650492 0xa5c1d7822703f2) (w 0x239c09a881d01a6 0xbc00286c50cee 0x2e400f80bf0002 0x2c01e81510046)) (q (w 0x2b2c0318524803f 0x1cbc43e40638d1e 0xb4270839910c6 0x256405c80051456) (w 0x4b2016c6c511ce 0xa7c15181a50722 0x15840be85a30aae 0x239c016852f03c2))))))) (q (q (q (q (q (q (w 0x1d6437180630d8a 0x2b2c29287ef0fca 0x2e434780210562 0x2de4005803d02a2) (w 0x299c1c64021803e 0x97c021831f0816 0xb62c284d70a2e 0x7c01e800b01d2)) (q (w 0x2e40108001000a 0xa8c0c8829e8087 0xdfc167801880c7 0x21f4173815f0422) (w 0xebc18d831704e2 0x1e4416c8391052e 0x1fbc3ac87030e5a 0x19dc4ac88e70d22))) (q (q (w 0xb40218acb0d8a 0x2de40108001000a 0xf043478003003e 0x2c01e81510172) (w 0x2c1d482d88033 0x2e05c803d0032 0x63c034833d053d 0x20ec14988348033)) (q (w 0x176c0268aea803f 0xb61b181928043 0x6aa01ec16900f1 0x10e29585a30aae) (w 0x1584021858901d5 0x2c0b081bd0087 0x1b0421080de809b 0x16141d488091582)))) (q (q (q (w 0x1761c8805c80d3 0x9dc4bd89570bba 0x1a447586870346 0x16140188cdb1282) (w 0x340de80050d8a 0x2c21a83c10046 0x7840ed81b70cf6 0x61205fc0b9009a)) (q (w 0xcc2d48557190e 0x2204433861d0bba 0x8c00680050d8a 0x74c0ed84350782) (w 0xac405c804d03c2 0x2fc019c00b0026 0x20243418438817f 0x9dc03088eb04da))) (q (q (w 0x17b466d89411042 0x340de80050d8a 0x2c21a83c10046 0x7840ed81b70cf6) (w 0x2fc05c804d03c6 0x98c28940338066 0x17741c984211176 0x23ac0d1827712ae)) (q (w 0x219c01880f900d2 0x25040db81db03a6 0x1b142c2851f02c2 0xf0400681bd000a) (w 0xcc000800b086a 0x160118b0b0172 0x8c01786c50019 0xcc21a80b90782))))) (q (q (q (q (w 0x1600580050026 0x2e038807d080d 0x36143828b04ad 0x8e12d81fb05ed) (w 0xbe115814904d1 0x164c1dd81470ba1 0x27c057829e8063 0xa7a019c041019a)) (q (w 0x2112020c4c5097e 0x89c1d3404d876e 0x1a635f83d70d52 0xc1a038c3ff0209) (w 0x9e4127409f851e 0xabc01540af864a 0x2bcc11f86bd049a 0xa3c2d9402b8d46))) (q (q (w 0x15d424686690912 0x8c40b081db03e6 0x8c11381648173 0x4ec050807305e6) (w 0x8e04480d50a4e 0x116c0b1822705e5 0x80c1ff830704ae 0x94c043825680e7)) (q (w 0xac0398406810f 0x22406a81370046 0x9344034023851e 0xfaa015c1db07b2) (w 0x2cb408784df04c6 0x147c1c9842106fa 0xd1c33882d480e7 0x28402782e48143)))) (q (q (q (w 0x19c411683a9065a 0x2b02027c267068e 0x1ca05fc3470cda 0x3ec18940738536) (w 0x16d42db883f0916 0x3362d482670402 0x2bdc278891b00d5 0x49a035c58d075e)) (q (w 0x34e67b816f04fa 0x960f189bd0049 0x7206ac3e90a61 0x112a00ec1e102c2) (w 0x1ec03840df81ba 0xddc06f40718416 0x21ec256847281bf 0xa0431a823681d3))) (q (q (w 0x2c5c14a85f50b52 0x45c20340eb87f2 0x14604c805081e7 0x135c28e811914cd) (w 0x20ec2f088348133 0x3ee13385b481f3 0x4160818563127d 0x142084c36103e1)) (q (w 0x17a028c26b0752 0x2954221405f87e6 0x10642bd410f8e52 0xea401d41178a2e) (w 0xf9c0e34119817e 0x23a208fc36301ee 0x243c66c811f0232 0x145c08b881f0902)))))) (q (q (q (q (q (w 0x219414289691086 0x103439082208233 0xd2402f81ed0db2 0x1f243d086430c8a) (w 0x13443a986fb0f0a 0x1d3404b86570cc2 0xb840c9860d0836 0x3dc33f891d12ba)) (q (w 0x333202fc96506c6 0x2b4437c86570cc2 0x94107848102ae 0x6e43148cbb1606) (w 0x254360866d0d52 0x2b04028887f12aa 0xc405f83a90c22 0x24fc43280f70cfe))) (q (q (w 0x161449888430232 0xc6142896912ca 0x24fc018805f11d1 0x25a442188650232) (w 0x33f2018c931050a 0xd52028c81f0902 0x1bec37c879b12f2 0x154063812880bf)) (q (w 0x2fe1c8805e812f 0x1bec20d834d00d2 0x4a2063c0ff05c2 0x1d343d081ed0926) (w 0x25a433f895d038e 0x3fc11188e9050a 0x25a08cc843127e 0x21fc028815b013a)))) (q (q (q (w 0x1a414b83af044e 0x31c1a48119069a 0x23a42b2893f01fe 0xc40ed85850446) (w 0xc649888ff1086 0x23a41d482d90075 0x15944328cd9023e 0x25a408b881f138a)) (q (w 0x210c4988067050a 0xf5405f88e48077 0x210c07f88e905c2 0x1a41a6841a80d3) (w 0x219447281db0df6 0x24744ae88e90036 0x210c07f828512d2 0x1abc16582348037))) (q (q (w 0x9420d87db103e 0x239415a86fb0dfe 0x1aa40a48abd0c52 0x184456085d10d82) (w 0x271443f801b0752 0xec49f80ff0b0a 0x210c49880310bde 0x259447f828512d2)) (q (w 0x96040809e8037 0xa142c280730171 0xc600d801311fe 0x92a01dc06119f9) (w 0x1ca418081090426 0x178c37d86ff13ae 0x101c4aa80170076 0x202460b8cab0842))))) (q (q (q (q (w 0xb2c030811f11d2 0x78c432881f06c6 0x58443f81b703b6 0x3fc0188585138a) (w 0x6c009851f127e 0x210c48e895d12ca 0x23fc14289690cfe 0x5e0ed83708027)) (q (w 0x24fc20d86fb0931 0xd6c42180f70ac6 0xf04071801310ca 0xf04071856b0026) (w 0x6600c80138026 0x6200dc253049d 0xc600988ff003a 0x207c34082cd08cd))) (q (q (w 0xe440db81df127e 0x2b9c08280d50ac6 0x148c2c280e31822 0x219401883c10026) (w 0x3a4071406192ca 0x148c03088e90276 0x18601883c10026 0xfe1e0803f01c5)) (q (w 0x582018c03100c2 0x18600988ff03c2 0xf04009805301c5 0x1722018c03100c2) (w 0xf52029c0930122 0x15ac0714061853a 0xdc200cc0190062 0x4c018801903ae)))) (q (q (q (w 0x23fa018c03f0033 0xc40098019003a 0x72c11380608027 0x16c52b4019886e) (w 0x6cc31d401d8826 0x164c1d783f70d82 0xfe29080128063 0x4e01f86970025)) (q (w 0xfe40f84810f7d 0x4c4b4800f02cd 0x1862fd894a80b7 0x3dc0ac40698026) (w 0x21941c881e48103 0x252c2bd85650546 0xd8c1fe40938026 0x98204fc069012f))) (q (q (w 0x1c5c53e8a6b0342 0x24fc07f84cd08fa 0x210c04f80928173 0x23a44aa80690cfe) (w 0x25744748acb0172 0x19fc42180131296 0xa8c2bd409380d2 0x13a04fc9550752)) (q (w 0x4e43d1870311ca 0x24c04f893f01fe 0x24c447f894b12aa 0x972027c8430026) (w 0x18a443287f90e8a 0x21fc1d78c710aca 0x1784207806911fe 0x23a41708931009e)))))))) (q (q (q (q (q (q (w 0x2594009894b1086 0x25c04083fc813f 0x23a44218069013e 0x25e2b081308103) (w 0x27e49f80ff133d 0x1a433f88430102 0x24c402780131296 0x6c409e81868103)) (q (w 0x184443f89a113a2 0x23fc1d486bf0d52 0x1044de8a78817f 0x1be401f815703c6) (w 0x3dc05f81b90ff2 0x4c4a5840f10ca 0x1afc35486111262 0x23fc1d486c10c52))) (q (q (w 0x210c3608cbb0aca 0x24c44b285e10b7a 0x20447f804f0752 0x19fc027809f012e) (w 0x4c4a5893100d2 0xa6c050403f9086 0x3e007803e809f 0x552034c22310c9)) (q (w 0x13c09282f5004a 0xa8c3088223068e 0x35c10640258752 0x32d4034404f945a) (w 0xfe40278af710fe 0x942d485f501ca 0x133427587a30e06 0x18c007893f01fe)))) (q (q (q (w 0x25a433f80930752 0x4c4a589550576 0x9601f88ff1086 0x16c33f800f0171) (w 0x1a2401f884312ba 0xfe009894b004a 0x16346388cbb017d 0x13e47f83a9033a)) (q (w 0x13c43f81b903cd 0x252c26685bd10ca 0x3c49f82230026 0x23fc012803f11d2) (w 0x4c1c2400f9086 0x3ea007c00f004b 0x1bf4180403f8b52 0x1bec37c89d712ee))) (q (q (w 0x85c095404f82b6 0x9343bb405b85c2 0xdba00cc4370032 0xf5465d82270072) (w 0x73436084f10032 0x26c0114019875e 0xe608680f28047 0xe40058ae3049d)) (q (w 0xa2414b4039821a 0x78458f80d90072 0x163400c40398a5e 0xa5a00cc1e100d6) (w 0x1a60ea802b044e 0x83c319805d0641 0x262420485d717e6 0x1d644bb85a904ce))))) (q (q (q (q (w 0x1e8c3cc89550aee 0x40c5b2899f14fa 0x3c297893f099a 0x23a433f82e11596) (w 0x1e1a02ec0131296 0x190c30d8b2507ca 0x1ae3fe86670d62 0x83c2ee85d90129)) (q (w 0x1d4c3c28321164a 0x15e40ba860e8103 0x1ac34d86ba8127 0x29c29a406b8126) (w 0x30c1508091014a 0x1bbc3e38321018a 0x2c943c587830eb2 0x1ac431e86430c8e))) (q (q (w 0x1ff4035865d0cc2 0xfbc0dd891d0102 0x12cc251849f09f2 0x1fd406884db103e) (w 0x2c0418131008a 0x2a4c2b0855700aa 0x2b2c58f80390722 0x23a433f81e105c2)) (q (w 0x1741b180131296 0x2594007801910fe 0x2e47f828512d2 0x15ec2b083530089) (w 0x7840058227052e 0xa144b4800f00ba 0x168a005c93111fe 0x15dc041841d0992)))) (q (q (q (w 0x40c48f8a7d19ee 0x2c49f821f02e6 0x2b2c498805d04fa 0x25a400c867f03c2) (w 0x252c00788ff050a 0x34a005c8650026 0x2c29c80890086 0xa1400c81e10026)) (q (w 0x3c034800f11fe 0x4c119400b91fe 0x2e012800a8033 0x3c49f80a30031) (w 0xc5401a40398016 0xe4498800f0016 0x3a01cc0130466 0x4c01c800b0046))) (q (q (w 0x128c2bd400b8032 0x78429785a30d82 0x43c3aa8a2a8033 0xcc415186330722) (w 0xdb44b840238972 0x6201cc81f1722 0x252c1c78391012e 0xd8c33f800f0026)) (q (w 0x2cba02ec28512d2 0x28ac1f7875514aa 0x644be839109f2 0x11409884c90946) (w 0x252c40f84b90ac2 0x78400585ef0026 0x3c297805d01ce 0x10200cc93112ca)))))) (q (q (q (q (w 0x7842b080450aae 0x641fe40418a5e 0x8a00cc00f0082 0x17bc40f80650596) (w 0x219416989550b52 0x252c170800b09ea 0x23a400c893f0026 0x24c44b2828512d2)) (q (w 0x2ec01c81d48047 0x24fc27a88650046 0x78414289690032 0xb8400780131296) (w 0x66009823311d2 0x6400780ab0465 0x38a011c013127e 0xc54498800f006a))) (q (q (w 0x252c01180070032 0x66c0b340198026 0x243c0788c7e8047 0x14e421a8153039e) (w 0xd64b2800f0032 0x1b8418e80530329 0x1d341cc897901de 0x40c01681790e8a)) (q (w 0x10c1b1893f099a 0x23fc0f0828512d2 0x23a456582e10e7a 0x4c4a5895d123a) (w 0x6ec00c800b001e 0xef41418254805b 0x7841d483d907aa 0xb4011802511fe)))) (w 0x207c165803510fe 0x64005800f0026 0x5c86512ca 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12953264180),(1,1491011),(2,121),(3,16979255381),(5,1116978479159509045),(6,1067480666646577192),(7,136349643374645),(8,117112150016204),(9,14429388853),(10,2039848),(11,9150553444993694146680),(12,136352864600117),(13,7121190900159715803176),(14,257522660963022006040456757255),(15,487322568792520986180545693438265178529816),(16,71939609680764217088065671),(20,981901830580535398),(21,106115624050728),(23,968374534258720808),(24,8486470653939889201302),(25,539804727765020336780639010951),(26,136350113136693),(27,1117009819066105908),(29,10330361345906179211281),(30,106115153428520),(31,129757875568680),(32,9150544433393708441720),(33,14295834784),(34,9150557952442350436472),(35,70126183859667699789512744),(36,7121298991499581726772),(38,869278299288158232),(39,2353014555968516629012572891414536),(40,693321382779975274755281592340),(43,981897982155620454),(44,9150409306713055330424),(45,31435871731111196889620521),(47,10367453009481646358548),(48,136353804157048),(49,15503818942),(54,9150242665829321605160),(56,7416298264146329247796),(57,127008023060520),(58,110510113611816),(59,136903559790678),(60,103366374359080),(62,84121834528808),(63,41875347296860095916378667174713147433),(67,8560194579840212541480),(69,959348643239854132),(70,8486470664937690112052),(71,14362271799),(74,1117019159009239113),(76,968391031631585332),(84,1117010369560313872),(86,1117015317564457080),(87,57733181580107307199561768),(88,67101286662874168533590068),(89,71939277553794800009076881),(90,9150287705672744706081),(91,131401304367238),(94,8120885333),(96,954848893110493205),(101,127008492732588),(102,8523350635138930606120),(107,138002468020357),(109,16912449656),(110,86321663098932),(111,869281048738799668),(112,1117010369560412188),(113,16913465536),(116,139102718189718),(117,69823436044571310682456105),(120,9335169481973604876312),(122,16980582614),(124,8486403077402335715352),(128,1531271707766267929),(131,106115624050740),(133,7564070381167729320071),(136,117107988783156),(137,1040450275608486089),(138,84122639835188),(141,8191322758109136986262),(142,959372834509135924),(145,954848893111279751),(151,9150553418602596302968),(152,136354408792184),(153,104465886789684),(154,12953198644),(160,104465886683271),(162,959372835784204340),(165,136903425425432),(166,15503646772),(167,35062058885139174781034516),(176,14430052512),(179,1139547059529613432),(181,968391028141760564),(185,138552693874844),(191,67103463518288104782012558),(192,136902687850653),(193,118761685426323),(196,118210990121095),(197,60449501097045837022994457),(203,1130525566757953671),(204,7674566192526900969608),(207,117658012811350),(211,139102448681024),(218,127007888285736),(224,139104932519988),(227,11363757332347545362452),(232,138552828133500),(236,3992296194164459995793225692498356522079911942),(245,819742003801809029),(249,9298285039515193737372),(251,732948758678933967724783665156),(255,3837386685926659776550),(256,11073388584),(258,103372308125991633848950878),(259,11611185204),(261,11074052148),(266,3062407236757427003399),(273,12953510045),(274,100617059360808),(275,106114751766568),(276,3210116314929519992857),(277,100616522227752),(281,136353804714104),(284,1035923583015108649),(286,1117020816129196073),(288,1117010369560707136),(294,106114751782952),(295,792724804889280552),(297,106114751537192),(299,1044931881580167208),(300,4280036484999387750417),(307,15638257704),(319,1261054627659587589),(322,2072769),(326,1017926228882333748),(327,15638011944),(328,1116998269093740657),(331,12953575596),(335,14631420108),(339,515045321926098099812703469702),(341,106114617499808),(342,138555176132673),(347,16913473660),(350,35061985084628990511226900),(352,139104932773974),(355,31133049971391630768676889),(360,1044959371517657128),(364,15503892670),(365,89464347903039054343864345),(369,106115557081140),(374,12282388532),(375,12550823988),(376,12013690932),(381,126457259827241),(382,35665341045680542471847944),(383,76170517962984446685159577),(385,97866803617844),(386,842263300809064500),(388,9335088447422318690456),(389,103366039732276),(390,16711876648),(391,97867541938228),(392,846774597487591476),(393,103365100077108),(395,170428463505446),(401,62870046294216368882516103),(404,62128246136897),(407,5050815193622252935072953691086873),(408,1687709),(409,9150287705672744869909),(411,106115691372596),(412,5030423855269925919699713086660628),(413,8560307180824805031988),(415,35062058885139174781067289),(416,16979845172),(423,103366375022644),(424,106114818875444),(427,9335052405979439415348),(428,136902620020760),(430,963886880704634934),(434,9335052400480874561588),(435,89464680084040121072164881),(437,90170222338100),(441,6653244428708837631189820144926745),(442,824246153050751028),(443,106115556941876),(444,124828712093099231600631881),(445,100616321007668),(447,1261030437732687889),(448,106115154231348),(449,100615246479400),(450,136353804124225),(452,139100905914420),(464,74960337616120477553459252),(466,100617059221556),(467,869296994543566888),(469,124807187562548),(472,105015642783903),(473,12819292332),(474,15237474527328594223145),(485,104465886666804),(488,100616925061172),(494,8043649714779698905140),(495,1860034479557951543),(497,14362550358),(502,97867072053300),(504,382834008020688916),(515,9798992004),(523,468430991934283783),(525,1878047777884643348),(531,783720903834050612),(536,1044959371853865012),(546,117110606028852),(548,106115154108468),(552,117109934825524),(553,137999716352052),(556,16644751446),(559,138554371571901),(561,15053020595190753755202),(568,8322211925),(588,1261043631738003476),(626,279796514062347898620161081369),(648,16980304062),(653,977398225181523992),(660,8523395679382683246727),(672,462804790350056340991316879557594156417028),(674,15385134048311459332122),(676,136902083084312),(696,10330505479787026571289),(701,136353737719928),(725,3837386685926659776553),(743,136347294294101),(768,1265568125979082825),(773,100617260728415),(787,138554371571884),(797,131407076245678),(798,114852565098911132782813244),(806,35667149065317487514935337),(850,89464311009554755215458329),(870,34155991655680764046155793),(877,1842008532686258180),(896,3514649),(897,3547417),(899,3481959),(905,3468379744108645072934),(910,3350821),(916,3481897),(918,3547433),(920,1012738319093439253098075930628),(923,1819512527466643500),(924,136901411913752),(935,16980361406),(944,463918595274367017),(968,1261048030589820948),(970,136352327729239),(973,3416405),(978,2810153),(995,3383655),(1001,105015844151461),(1007,1400683261625802772),(1008,1261024940040331272),(1020,15237506058024617959494),(1022,3416445),(1023,139102583947348),(1054,31133049917344037193621529),(1055,8560307180278673342613),(1091,99135754491495030840434713),(1095,89464348038143194538647559),(1099,11437512807084491972649),(1102,136354877857879),(1131,14942245541958624911366),(1138,10330559527381406916633),(1153,1040450275608510671),(1159,1117011467796996216),(1167,1116972980930379896),(1169,122058744250528),(1211,3383639),(1212,3383607),(1214,15973728467),(1215,2810137),(1231,4280108543696695795732),(1237,1540287703248683081),(1240,100617260621974),(1244,7084351452459381030966),(1249,118210990096519),(1250,14429986975),(1256,106113543618702),(1264,126456051982423),(1265,122058073063596),(1297,127549993164837),(1304,106114684666013),(1322,3481929),(1329,2433305),(1342,4353954070635114831892),(1352,2040009),(1360,2040023),(1364,2040021),(1371,136902083264576),(1372,120411020517574),(1374,9150553435095270719608),(1377,900799093062967305),(1379,2040039),(1380,16710942744),(1394,2039961),(1398,1071983720074371111),(1403,16778797215),(1417,963880278937100359),(1421,1044962122310688903),(1444,118761685926038),(1471,1531292598487629844),(1473,382843353869525012),(1474,16711868629),(1480,9150454357554480742416),(1485,106115690315806),(1488,35061984994570192304676884),(1498,62871559003799854209179781),(1501,9150553421901131186296),(1517,99135754491495030974652441),(1531,31433842382079912250122248),(1536,108202698242201285109932073),(1548,118211661054084),(1560,139104999669933),(1588,137454457340082),(1592,15973466271),(1598,1135023667215736916),(1603,1044962122311262409),(1628,1022632168554671295363698581542),(1629,16040902799),(1631,12751593567),(1663,1396172513494884393)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613616 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xa9c064804b089d 0x1140b9848f0912 0x21426385390082 0x25a401a829103be) (w 0x54c00581df01e2 0x259400c8435001e 0x14e417f83308017 0x4c2011c1d70086)) (q (w 0x3c401180258ad2 0x2c0eb8153086a 0x189a005c019001e 0x3e12b85b5044e) (w 0x6600980f5056d 0x2392011c0150015 0x54016c41b0df6 0x25341b18aa9126a))) (q (q (w 0x2c00982c1124e 0x64005403581ee 0xe6296830c8033 0x1c0444b87911251) (w 0x71c3a2874d12f2 0x10e033804e8083 0x3dc02088db11c2 0x2c563803513c2)) (q (w 0x6400a83630cfe 0x2aa40d340418016 0x24da022c471056e 0x13c1b180f7005a) (w 0x19fc07b8ac700ce 0x248a016caa906c6 0x21cc5cd81d30b1a 0x2aa401689250316)))) (q (q (q (w 0x23da016c045062a 0x8c01688f10086 0x1141b1867f158e 0x10400580f7006a) (w 0xd60cf8838805b 0x18f201cc0390015 0x1c1c00f8c010cb6 0x225c3a987550ffa)) (q (w 0xd8c33f86890072 0x20d42078ac701f2 0x2b24009803515ca 0x3044cf401f8016) (w 0x20b400f88370073 0x2c5648ae5106a 0x6433f8013006a 0x2b94420401f805a))) (q (q (w 0x19fc01c814a8083 0x2b940268aa9106a 0x7c2a483151592 0x4c01680350082) (w 0x1b2400c401f8016 0x20f4497402d803e 0x4c01689531292 0x7e00f800b158e)) (q (w 0xb44208ae50015 0x2a44005401f803e 0x215a00fc01f005b 0xb1c42e40399522) (w 0xe45728823158e 0x216c5548859002a 0x7e00f800b0026 0xa7a01cc2c11299))))) (q (q (q (q (w 0x1a5c0054043897a 0x28c2022c00b0a5a 0xac14b83ad044e 0x2372025c01f0057) (w 0x2b1c49b87610446 0x1340c08924809b 0x24d447981db0096 0x11400f800b0026)) (q (w 0x23c10b82fc8097 0x19c563894305c2 0x237a026c00b0026 0x249c47a804d0446) (w 0x3fc011801f0026 0x8a4494404d8096 0xb1c011404f958e 0xcbc46d40538096))) (q (q (w 0x8c026804f00a6 0x23c2029c00b0096 0x13c02982c70446 0x12c00f800b009a) (w 0x16c416404b8046 0x136564840f15ca 0xd6402682230a91 0x4c17d804b006a)) (q (w 0x8c00f800b158e 0x6600c86c9005a 0x8c54882c7125d 0x2b1c4a98045127a) (w 0x4c00c89490016 0x2e00580190082 0x2a009c3af18e1 0x130c021400b800a)))) (q (q (q (w 0x101c03780328033 0x101a00fc019176a 0x117c00784451636 0xfc0da82d10916) (w 0x2c10085a904ce 0xe0c228808a8047 0xb600582ed005e 0x158c0028b8512d1)) (q (w 0xbc0028060805f 0xcc07a82b70067 0xf8c41c402f805e 0x10e00288428067) (w 0x23fa022c3ab0b69 0x2bb418b404b800a 0x4bc287404d87be 0x135c04c816b015a))) (q (q (w 0x1e5400580350a36 0x13e0058001000a 0x10a029c00b0269 0x444187404f809e) (w 0x2c08e405b85e2 0x186002896480bb 0x19603086c9005d 0x19447f80230119)) (q (w 0xdc01786ab1296 0x16a011c00b000a 0x13ec1c2405b8016 0x6a034c0050046) (w 0x1e0c0ae837300aa 0xe4465f401b8df2 0x25dc1ef87f9040a 0x103c0ff820f0036)))))) (q (q (q (q (q (w 0x13ec498809512aa 0x122c58d800e8037 0x99c01f82d10676 0x16c01786ab0b52) (w 0x93a007c00b0402 0x207c107825300da 0x6c20781c303fe 0x2594007809512aa)) (q (w 0x23fc02e805b10ca 0xdc498802300d2 0x2c0278201000a 0x1b2404688fe801f) (w 0xdc01785bd12ca 0x8e00580051296 0x8c4aa89030af5 0x144a584d70a2e))) (q (q (w 0x21fc1d782d88047 0x44634403f8372 0x13416f86330d72 0x1a3403183910636) (w 0xa2008c9790b52 0x1be4008846508d2 0x1b2447f803f02ba 0x25542b2886512ca)) (q (w 0x24c403380230ec2 0xbc0078005006e 0x203a007c00b009e 0x934127401186fe) (w 0x80419b82e30282 0x8cc005822b00f2 0xb402d8451123e 0x3c47482ed0402)))) (q (q (q (w 0x1be2014c00b000a 0x16443f87e106f2 0xd4443284510702 0x8c03288ff028a) (w 0x24c401480670bd2 0x5344aa82ed006e 0x13c002800f11d2 0x32e2007caa90016)) (q (w 0xf2c203402392f2 0xbb41dd89b1027a 0x1f402340298016 0x2ae402b402d880e) (w 0x255408980eb0842 0xa0c0068044805f 0xe9c005820104ae 0xc2c03a82ef04ae))) (q (q (w 0xa3c100837701be 0x46c2db400d8016 0xa3c10086710ce6 0x306433a40378016) (w 0x24f201fc00b0862 0x2c0384045801e 0x1362388038808f 0x13e037807b080d)) (q (w 0x107c05982a9084d 0x42c191829f013a 0x2c0e480b1009e 0x374023840680af) (w 0x724058801f00ae 0x24fa00cc0190016 0x2c188401f800a 0x15e0058312808f))))) (q (q (q (q (w 0xbc202dc00b0229 0x2c176405d8016 0x1a6005820680cb 0x4ca035c00b0415) (w 0x2c1ba406d8016 0x1c6005837a80df 0xe2203ac00b069d 0x2c1d0407b8016)) (q (w 0x20600583a480fb 0xf2a041c00b0755 0x2c1e840858016 0x22e00583dc8113) (w 0x7da046c00b07d9 0x2c1ab40918016 0x25e00583648127 0x70204cc00b0681))) (q (q (w 0x2c224409b8016 0x2860058336813f 0x532051c00b0519 0x2c08340a58016) (w 0x2ae0058452814f 0xd42024c00b0091 0x2c1bb40ad8016 0x2ce00580dc8163)) (q (w 0x80205cc00b0609 0x2c00040bb8016 0x2fe00583808003 0xf2060c00b06d5) (w 0x2c03c403d8016 0x30e005838280f3 0x332062c00b0605 0x624016400b8016)))) (q (q (q (w 0xb605d80c1051e 0x3060028aa112c9 0x24c2041c0830b71 0x902063c94b0ec2) (w 0x11a064c8f7158e 0x1d8449740cd907e 0x2b1c4a980151522 0x3044a480bd12ca)) (q (w 0x242060c00f127a 0x3b438e86db0432 0x1e94398409181fa 0x3b407e84cd0122) (w 0x21b430085708123 0x30447340d191be 0x19f40ec8b7e8183 0x20d4572893081a7))) (q (q (w 0xb1415f873681ab 0x37613f854081b3 0x59a06fcaa112a9 0x2a2072c1d1009a) (w 0x3404380e104b2 0xa3c33e80bb001e 0x1de03b894a810f 0x24c442180730059)) (q (w 0xfa016c033000a 0x2d2401b866b0cde 0x1614147851f1386 0xc2436480da806f) (w 0xfe03981530182 0x2ac0cb8183080d 0x3448781f303d6 0xc2401b803f11fe))))))) (q (q (q (q (q (q (w 0x24c428f80730b0a 0x3c05d80c1000a 0x3622c802d02a6 0x210c016c0010f29) (w 0xdc0438794806f 0x11c427d80051262 0x3c00f80c1001a 0x25c02d812e801b)) (q (w 0x38c291858501d2 0x252c05d88430002 0x1b240604037800a 0x142b580db007f) (w 0x16c01588fe80b7 0x17c24c402b800a 0x38c3a7839107e2 0xccc43283c1016a))) (q (q (w 0x16e0a9800f003e 0x743cd87c701a5 0x6e425c86fb0df2 0x21fc40f80510d16) (w 0x2714029809512aa 0x23fc142800b01b6 0xac432833300b6 0x25742c2803702a6)) (q (w 0x7c06080051296 0x760068435001e 0xae00e80050059 0x3c00f803f08e1) (w 0x6fc054402d803a 0x6c487805310fe 0x14f401682410016 0x13ec002802b1086)))) (q (q (q (w 0x3040068435003a 0x2e00a800f0176 0x3a404980c5025d 0x38c2c285230132) (w 0x12c22c80050782 0x8ca006c0430002 0x7627d801b800a 0x60218001001a)) (q (w 0x207c1b38a630075 0x58400b81e30666 0x38a006c0e302a6 0xc24006887f121e) (w 0xbc2de82170bc6 0x7c00289310a3e 0x304005800102a6 0x2c402b400d801e))) (q (q (w 0xae14b80ca802f 0x221c3528a230b85 0x19243948a550e0e 0x33fc27287550c82) (w 0xb610b868b0bde 0x2e44017c1bf17ed 0x1afc1eb86a90572 0x255410b802d0722)) (q (w 0x19c2f78435047a 0xde3198330805b 0x10ac01b897d0041 0xac03480170166) (w 0x76c058802d0b52 0x21fc2c2856b01c6 0x16a4051802a8043 0xe441f780df00c6))))) (q (q (q (q (w 0x8545d08b8301a6 0x36c5bf867d0cae 0x1be4142879b0f8e 0x6e43f088ff0df6) (w 0x84432833300b6 0x19c0a9801f10fe 0x2574000800b001a 0x3c06080050b0a)) (q (w 0x2dc5dd89d08043 0x18c294804901ae 0x22c066402d8056 0x2eec09f81b100d6) (w 0x3c11e80311976 0x1a9c3368669075e 0x74c335802d15ee 0x38c57b8013075e))) (q (q (w 0x142c280210132 0x36005800d086a 0x1540f781990171 0x92c12380a91722) (w 0x1be439284bb06fe 0xae415480230c76 0x1b041eb86291976 0x31c10b808f001e)) (q (w 0x860ed80b112aa 0x1be43cc82e901b9 0xcc2016c71308f2 0xc62d485f5190e) (w 0x24c400b80e7029d 0x39433e894b0062 0x5e0158069001e 0x54c07083330579)))) (q (q (q (w 0x252c26680e50cfa 0x5e01280168063 0x131c04e804f019d 0x11c0548b9100ba) (w 0x1f7c39480e706ce 0xa5c67f80690eaa 0x39433e83910746 0xc43ca81db0162)) (q (w 0x85c00f894b10fe 0x30400280c70bc6 0x34000800b001e 0x4c41da802c804b) (w 0x105401280210aee 0x178c3b085ab082e 0x3940018955042e 0x21fc01884cd12ba))) (q (q (w 0x1e5400f80010016 0x3c06080051296 0xc43ca8017001a 0x144a5800b10fe) (w 0x3c00f8001001a 0x5e006801a8007 0x2a4070817f0031 0x1c943cc83670202)) (q (w 0x74c3148cbb0046 0x31c00b8013075e 0x7c4aa82170bc6 0x44a5808f0016) (w 0x3400280030b1a 0x28a009c00f0182 0xac031853d07f2 0x16a400b890f075e)))))) (q (q (q (q (q (w 0x14001858d0026 0x3c0008153001a 0x36165802e8007 0x1932009caa10005) (w 0x2a4441d80d501f2 0x2c060803515ca 0x23c001868f158e 0x3d415640178026)) (q (w 0x30400180130033 0x2b0c00688148037 0xbec478887300a6 0x14c40c4021958e) (w 0x1d8443b88f5001a 0xbec10b802100ce 0xa1c041400d958e 0xe8c14b87d307de))) (q (q (w 0x76c05386cd07b6 0x14c42e881b0162 0x21e4026867d067e 0x1dc494893711ee) (w 0xbec347800f001a 0x248a006cac71522 0x862c683af03a6 0x23d447887610191)) (q (w 0x2a4400d800d0042 0x2c0018013002e 0x23a2001c0c1001e 0x2e00180051542) (w 0x2c1ae801511d1 0x23a2006c003001e 0x3c005835d0e72 0x14c00840138006)))) (q (q (q (w 0x26ac46a87ad0e06 0x4c54888db01a2 0x237446f84cd10da 0xd744748ac711c2) (w 0xc006800f0016 0x23a400c80c0801b 0x3c001800b06ba 0x2c01088d48017)) (q (w 0x2592001c003001a 0x392005c005002a 0x9c057400d800a 0x8940408327157a) (w 0x194002896900f6 0xc06180790176 0x4600a800b0d92 0x1ffa009c00f003d))) (q (q (w 0x3c63e800f0022 0x3200bc3c10016 0x4600b8011001e 0x2e00886c90015) (w 0xc002803d11fd 0x30c2005c0150016 0x14441dc83b300f6 0xc00289690d46)) (q (w 0x48a008c0610d92 0x2041d882390112 0x465508010802b 0xcc00980bd12c9) (w 0x72009c0410022 0x6400880330782 0x32009c0110026 0x3c030801f0d92))))) (q (q (q (q (w 0x25fc2b8400d8022 0x2a44589892f0a0a 0x1334009800b0d12 0x3402280111292) (w 0x4e00180a512a6 0x34001809b18f9 0x5e00783c10026 0x5c00986c90099)) (q (w 0x1ba009c011001a 0x3c036832b002a 0xc00580a500ca 0x5e0088948802b) (w 0x6603a808d00fd 0x21f401483bb0012 0x19400b8045000e 0xf040058003014a))) (q (q (w 0x1b2401c40098026 0x4600680090022 0x23404d83bb00fd 0x50c09e840700ea) (w 0x3c5728875002a 0xf0400580a500ca 0x36001800d0026 0xa41dd81430031)) (q (w 0x44194800c8027 0x16144f140098012 0x19422c804b015a 0xce2006c0090006) (w 0x27c03e80b10666 0x1447f887f017e 0x7c00684cd0b9e 0x54c0048003001e)))) (q (q (q (w 0x7400640118002 0xccc3058a7c802b 0x173c4d88059011a 0x540568005127e) (w 0x54c008800d113a 0x294032800f0002 0x2455b80018006 0x5dc46b80d8800b)) (q (w 0x1a742a2888f05b6 0x1c423181ef0af2 0x39c04884b7096a 0x1cb452a815b17b6) (w 0x1eb43d387a90e06 0x20bc20780671356 0x23b45488ae511e2 0x14266847111f2))) (q (q (w 0x23f42f1800f11e6 0x29400488f70002 0x26e2006c00b0006 0x1c006886f0026) (w 0xc5400788f3000a 0x2400580a500ca 0x166c15540058006 0x8e4056869713c6)) (w 0x2c0528065064e 0x400280a1010a 0x6 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613616 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u114 Z924 114),(R u114 Z1755 114),(R u114 Z2688 114)⟩,⟨⟨Z183,Z3979,Z183,Z183⟩,(R u85 Z1103 85),(R u101 Z1932 101),(R u57 Z2956 57)⟩,⟨⟨Z477,Z4077,Z477,Z477⟩,(R Z1311 u28 28),(R (R Z2192 u11 11) u44 44),Z3437⟩,⟨Z660,Z1543,(R u127 (R u112 Z2411 112) 127),Z3651⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3916,(R u1 Z44 1),(R u1 Z44 1)⟩,Z959,Z1799,(R u114 Z2796 114)⟩,⟨⟨Z292,Z4018,Z292,Z292⟩,Z1154,(R u101 Z1986 101),(R Z3129 u63 63)⟩,⟨⟨Z506,Z4099,Z506,Z506⟩,(R Z1367 u11 11),(R u112 Z2255 112),Z3505⟩,⟨Z734,Z1582,(R u112 (R u110 Z2476 110) 112),Z3713⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3936 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,Z999,(R Z1842 u44 44),(R u64 Z2868 64)⟩,⟨⟨Z377,Z4037,Z377,Z377⟩,Z1193,(R u112 Z2048 112),(R (R u127 (R Z3262 u123 123) 127) u128 128)⟩,⟨⟨Z554,Z4122,Z554,Z554⟩,(R u85 Z1484 85),(R u37 Z2290 37),Z3559⟩,⟨Z783,Z1606,Z2615,Z3769⟩⟩,⟨⟨⟨Z158,Z3956,Z158,Z158⟩,(R u21 Z1057 21),(R u37 Z1885 37),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z447 65),Z4058,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 Z1239 57),(R u121 Z2109 121),Z3337⟩,⟨⟨Z592,Z4158,Z592,Z592⟩,Z1518,(R u112 (R u110 Z2366 110) 112),Z3610⟩,⟨(R u112 Z822 112),(R u37 (R u1 Z1672 1) 37),Z2653,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3898,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u114 Z928 114),Z1765,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z187,Z3987,Z187,Z187⟩,(R u85 Z1107 85),(R u110 (R u101 Z1936 101) 110),(R u57 Z3013 57)⟩,⟨⟨Z486,Z4082,Z486,Z486⟩,Z1331,(R Z2196 u11 11),Z3452⟩,⟨(R Z670 u69 69),Z1549,(R u127 (R u112 Z2416 112) 127),Z3658⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3922,(R u65 Z64 65),(R u65 Z64 65)⟩,Z969,Z1809,Z2806⟩,⟨⟨Z309,Z4022,Z309,Z309⟩,(R u85 Z1159 85),(R u101 Z1996 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z511,Z4107,Z511,Z511⟩,(R (R Z1390 u92 92) u123 123),Z2259,Z3512⟩,⟨Z751,(R u127 Z1586 127),(R u121 (R u114 Z2516 114) 121),Z3721⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3941,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1013 u28 28),Z1848,(R u64 Z2879 64)⟩,⟨⟨Z401,Z4043,Z401,Z401⟩,Z1200,(R Z2060 u120 120),(R u64 Z3279 64)⟩,⟨⟨Z558,(R Z4129 u120 120),Z558,Z558⟩,(R u85 Z1493 85),(R u110 (R u101 Z2307 101) 110),Z3566⟩,⟨Z805,Z1634,Z2620,Z3786⟩⟩,⟨⟨⟨Z163,Z3963,Z163,Z163⟩,(R u85 Z1064 85),(R u101 Z1891 101),(R u121 Z2939 121)⟩,⟨⟨Z460,Z4062,Z460,Z460⟩,(R u57 Z1251 57),(R (R Z2139 u44 44) u46 46),Z3375⟩,⟨⟨(R Z614 u92 92),Z4165,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1523,(R u112 (R u110 Z2370 110) 112),Z3615⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1698 65) 101),Z2657,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3903,(R u65 Z27 65),(R u65 Z27 65)⟩,Z941,Z1774,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z258,Z3995,Z258,Z258⟩,Z1128,(R u101 Z1941 101),(R (R Z3076 u28 28) u44 44)⟩,⟨⟨Z495,Z4090,Z495,Z495⟩,(R Z1339 u122 122),(R Z2220 u123 123),Z3470⟩,⟨(R Z695 u46 46),Z1553,(R u127 Z2425 127),Z3665⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3926,(R u65 Z69 65),(R u65 Z69 65)⟩,Z979,Z1815,(R Z2832 u63 63)⟩,⟨⟨Z334,Z4028,Z334,Z334⟩,(R u85 Z1169 85),Z2009,(R Z3183 u46 46)⟩,⟨⟨Z543,Z4111,Z543,Z543⟩,(R u21 Z1449 21),Z2263,Z3519⟩,⟨Z774,Z1591,(R u114 Z2583 114),Z3735⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3946,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1037 u92 92),Z1867,(R u57 Z2917 57)⟩,⟨⟨Z406,Z4047,Z406,Z406⟩,Z1213,(R u57 Z2074 57),Z3319⟩,⟨⟨Z564,Z4149,Z564,Z564⟩,Z1503,(R u101 Z2317 101),Z3572⟩,⟨Z811,(R Z1653 u92 92),Z2639,Z3813⟩⟩,⟨⟨⟨Z175,Z3968,Z175,Z175⟩,Z1076,(R u101 Z1896 101),(R u121 Z2943 121)⟩,⟨⟨Z466,Z4067,Z466,Z466⟩,(R u121 Z1271 121),(R (R Z2143 u44 44) u46 46),Z3401⟩,⟨Z619,Z1532,(R u110 Z2374 110),Z3620⟩,⟨Z894,Z1723,Z2667,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3908,(R u1 Z37 1),(R u1 Z37 1)⟩,Z946,Z1788,Z2753⟩,⟨⟨Z284,(R Z4009 u120 120),Z284,Z284⟩,(R u21 Z1133 21),(R u37 Z1972 37),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z501,(R Z4095 u120 120),Z501,Z501⟩,(R Z1363 u28 28),Z2251,Z3493⟩,⟨(R u110 Z715 110),Z1565,(R u112 (R u110 Z2465 110) 112),Z3707⟩⟩,⟨⟨⟨Z88,Z3930,Z88,Z88⟩,(R Z985 u81 81),Z1821,(R u127 Z2852 127)⟩,⟨⟨(R Z352 u69 69),Z4032,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1182,Z2030,(R u127 Z3252 127)⟩,⟨⟨Z547,Z4118,Z547,Z547⟩,(R u21 Z1462 21),(R u112 Z2267 112),Z3525⟩,⟨Z778,(R u127 Z1597 127),(R (R u114 Z2592 114) u122 122),Z3757⟩⟩,⟨⟨⟨Z149,Z3950,Z149,Z149⟩,(R u21 Z1044 21),(R u37 Z1873 37),(R u57 Z2922 57)⟩,⟨⟨(R u65 Z437 65),Z4052,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1225,(R u121 Z2096 121),Z3325⟩,⟨⟨(R (R (R Z588 u11 11) u28 28) u44 44),(R Z4154 u120 120),(R (R (R Z588 u11 11) u28 28) u44 44),(R (R (R Z588 u11 11) u28 28) u44 44)⟩,Z1511,(R u112 (R u110 Z2358 110) 112),Z3579⟩,⟨Z817,(R (R Z1657 u92 92) u128 128),(R Z2645 u123 123),Z3825⟩⟩,⟨⟨⟨Z179,Z3974,Z179,Z179⟩,(R u21 Z1082 21),Z1905,(R u57 Z2949 57)⟩,⟨⟨Z472,Z4073,Z472,Z472⟩,Z1288,(R Z2167 u122 122),Z3432⟩,⟨(R Z642 u5 5),Z1539,Z2395,Z3642⟩,⟨Z920,(R u114 Z1750 114),Z2681,Z3872⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3879,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u114 Z925 114),(R u114 Z1757 114),(R u114 Z2689 114)⟩,⟨⟨Z184,Z3981,Z184,Z184⟩,(R u85 Z1104 85),(R u110 (R u101 Z1933 101) 110),(R u57 Z3001 57)⟩,⟨⟨Z478,Z4079,Z478,Z478⟩,(R Z1312 u28 28),(R (R Z2193 u11 11) u44 44),Z3439⟩,⟨(R Z666 u69 69),Z1544,(R u112 Z2413 112),Z3652⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3918,(R u1 Z45 1),(R u1 Z45 1)⟩,Z962,Z1800,(R u114 Z2797 114)⟩,⟨⟨(R Z298 u69 69),Z4019,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1156 85),(R u101 Z1987 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z507,Z4100,Z507,Z507⟩,Z1379,(R u112 Z2256 112),Z3506⟩,⟨Z740,(R u127 Z1583 127),(R (R u112 Z2486 112) u128 128),Z3715⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3937,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1001,(R Z1843 u44 44),(R u64 Z2870 64)⟩,⟨⟨Z378,Z4038,Z378,Z378⟩,Z1194,Z2050,(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z555,Z4126,Z555,Z555⟩,(R u85 Z1487 85),(R u37 Z2291 37),Z3560⟩,⟨Z788,Z1609,Z2616,Z3773⟩⟩,⟨⟨⟨Z159,(R Z3957 u120 120),Z159,Z159⟩,(R u21 (R Z1059 u5 5) 21),(R u37 (R Z1888 u5 5) 37),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z450 65),Z4059,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1242 57),Z2112,Z3339⟩,⟨⟨Z595,Z4159,Z595,Z595⟩,Z1519,(R u112 (R u110 Z2367 110) 112),Z3612⟩,⟨(R u112 Z823 112),(R u37 (R u1 Z1677 1) 37),Z2654,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3900,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u114 Z929 114),Z1770,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z188,Z3989,Z188,Z188⟩,(R u85 Z1109 85),(R u101 Z1937 101),(R u57 Z3014 57)⟩,⟨⟨Z488,Z4083,Z488,Z488⟩,(R (R Z1336 u92 92) u122 122),Z2211,Z3456⟩,⟨Z671,Z1550,(R u112 Z2417 112),Z3660⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3923,(R u65 Z65 65),(R u65 Z65 65)⟩,Z970,Z1811,Z2812⟩,⟨⟨(R Z326 u5 5),Z4023,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1166 85),(R u101 Z1997 101),Z3158⟩,⟨⟨Z539,Z4108,Z539,Z539⟩,(R (R Z1391 u92 92) u123 123),(R u112 Z2260 112),Z3514⟩,⟨Z756,Z1587,(R u114 Z2574 114),Z3722⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3943,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1014 u28 28),Z1854,Z2882⟩,⟨⟨Z403,Z4044,Z403,Z403⟩,Z1201,Z2064,(R u64 Z3282 64)⟩,⟨⟨Z559,Z4130,Z559,Z559⟩,Z1496,(R u110 (R u101 Z2310 101) 110),Z3568⟩,⟨Z806,Z1635,Z2626,Z3789⟩⟩,⟨⟨⟨Z172,Z3964,Z172,Z172⟩,(R u85 Z1066 85),(R u101 Z1892 101),(R u121 Z2940 121)⟩,⟨⟨Z462,Z4063,Z462,Z462⟩,Z1256,(R (R Z2140 u44 44) u46 46),Z3384⟩,⟨(R Z615 u92 92),Z1527,(R u112 (R u110 Z2371 110) 112),Z3616⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1703 65) 101),Z2664,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3905,(R u65 Z32 65),(R u65 Z32 65)⟩,Z943,Z1775,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z261,Z3997,Z261,Z261⟩,Z1129,Z1958,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z497,Z4091,Z497,Z497⟩,(R (R Z1340 u92 92) u122 122),(R Z2221 u123 123),Z3488⟩,⟨(R Z696 u46 46),Z1554,(R u127 Z2427 127),Z3668⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3927,(R u65 Z70 65),(R u65 Z70 65)⟩,Z980,Z1817,(R u127 Z2849 127)⟩,⟨⟨Z335,Z4029,Z335,Z335⟩,(R u85 Z1170 85),Z2011,Z3193⟩,⟨⟨Z544,Z4112,Z544,Z544⟩,(R u21 Z1452 21),Z2264,Z3521⟩,⟨Z775,(R u127 Z1592 127),(R (R u114 Z2588 114) u122 122),Z3752⟩⟩,⟨⟨⟨Z139,Z3947,Z139,Z139⟩,(R Z1039 u92 92),Z1868,(R u57 Z2918 57)⟩,⟨⟨(R u1 Z414 1),Z4048,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1216,(R u57 Z2076 57),Z3321⟩,⟨⟨Z565,(R Z4150 u120 120),Z565,Z565⟩,Z1506,(R u101 Z2320 101),Z3574⟩,⟨(R u112 Z813 112),(R (R Z1654 u92 92) u128 128),(R Z2641 u123 123),Z3820⟩⟩,⟨⟨⟨Z176,Z3969,Z176,Z176⟩,(R u21 Z1077 21),(R u101 Z1898 101),(R u121 Z2944 121)⟩,⟨⟨Z469,Z4068,Z469,Z469⟩,(R u121 Z1274 121),(R u110 Z2150 110),Z3410⟩,⟨Z621,Z1533,(R u110 Z2375 110),Z3632⟩,⟨Z897,Z1727,(R u114 Z2675 114),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3911,(R u1 Z39 1),(R u1 Z39 1)⟩,Z954,Z1796,Z2767⟩,⟨⟨Z285,Z4011,Z285,Z285⟩,(R u21 Z1140 21),(R u37 Z1973 37),Z3105⟩,⟨⟨Z502,(R Z4096 u120 120),Z502,Z502⟩,(R (R Z1364 u11 11) u28 28),Z2252,Z3495⟩,⟨Z718,Z1570,(R u112 Z2468 112),Z3708⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3933,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z988 u81 81),Z1822,(R Z2855 u120 120)⟩,⟨⟨Z353,Z4034,Z353,Z353⟩,Z1187,(R u112 Z2042 112),(R (R u127 (R Z3258 u123 123) 127) u128 128)⟩,⟨⟨Z548,Z4119,Z548,Z548⟩,(R u85 Z1475 85),(R u112 Z2268 112),Z3528⟩,⟨Z779,(R u127 Z1598 127),(R (R u114 Z2593 114) u122 122),Z3763⟩⟩,⟨⟨⟨Z150,Z3951,Z150,Z150⟩,(R u21 Z1046 21),(R u37 Z1875 37),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z440 65),Z4053,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1230 u120 120),(R u121 Z2100 121),Z3327⟩,⟨⟨(R (R (R Z589 u11 11) u28 28) u44 44),(R Z4155 u120 120),(R (R (R Z589 u11 11) u28 28) u44 44),(R (R (R Z589 u11 11) u28 28) u44 44)⟩,Z1512,(R u112 (R u110 Z2359 110) 112),Z3598⟩,⟨(R u112 Z819 112),(R (R Z1658 u92 92) u128 128),(R Z2646 u123 123),Z3829⟩⟩,⟨⟨⟨Z180,Z3975,Z180,Z180⟩,(R u21 Z1083 21),(R u37 Z1906 37),(R u57 Z2950 57)⟩,⟨⟨Z473,Z4074,Z473,Z473⟩,Z1305,Z2170,Z3433⟩,⟨Z645,Z1540,Z2400,Z3644⟩,⟨Z921,(R u114 Z1752 114),Z2682,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3881,(R u1 Z9 1),(R u1 Z9 1)⟩,Z926,(R u114 Z1758 114),Z2693⟩,⟨⟨Z185,Z3983,Z185,Z185⟩,(R u85 Z1105 85),(R u101 Z1934 101),(R u57 Z3002 57)⟩,⟨⟨Z479,Z4080,Z479,Z479⟩,Z1313,(R (R Z2194 u11 11) u44 44),Z3447⟩,⟨(R Z668 u69 69),Z1545,(R u127 (R u112 Z2414 112) 127),Z3653⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3919,(R u65 Z62 65),(R u65 Z62 65)⟩,Z967,Z1801,(R u114 Z2798 114)⟩,⟨⟨Z305,Z4020,Z305,Z305⟩,(R u85 Z1157 85),(R u101 Z1988 101),(R u121 Z3137 121)⟩,⟨⟨Z508,Z4103,Z508,Z508⟩,Z1384,Z2257,Z3508⟩,⟨Z744,Z1584,Z2488,Z3716⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3938,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1010 u28 28),(R Z1844 u44 44),(R u64 Z2873 64)⟩,⟨⟨Z379,Z4039,Z379,Z379⟩,Z1195,(R u112 Z2052 112),(R u64 Z3275 64)⟩,⟨⟨Z556,Z4127,Z556,Z556⟩,(R u85 Z1488 85),(R Z2299 u46 46),Z3563⟩,⟨Z789,(R u64 Z1610 64),Z2618,Z3774⟩⟩,⟨⟨⟨Z160,Z3958,Z160,Z160⟩,(R u85 Z1060 85),(R u101 Z1889 101),(R u57 Z2928 57)⟩,⟨⟨Z455,Z4060,Z455,Z455⟩,(R u57 Z1245 57),Z2117,Z3341⟩,⟨⟨Z602,(R Z4162 u120 120),Z602,Z602⟩,Z1520,(R u112 (R u110 Z2368 110) 112),Z3613⟩,⟨Z824,(R u37 (R u1 Z1678 1) 37),Z2655,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3901,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z930 u81 81),Z1771,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z189,Z3990,Z189,Z189⟩,(R u85 Z1111 85),(R u110 (R u101 Z1939 101) 110),(R u57 Z3015 57)⟩,⟨⟨Z489,Z4084,Z489,Z489⟩,(R (R Z1337 u92 92) u122 122),(R Z2217 u123 123),Z3458⟩,⟨Z677,Z1551,(R u127 (R u112 Z2418 112) 127),Z3661⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3924,(R u65 Z66 65),(R u65 Z66 65)⟩,Z971,Z1813,Z2813⟩,⟨⟨Z331,Z4024,Z331,Z331⟩,(R u85 Z1167 85),(R u101 Z1998 101),(R u64 Z3162 64)⟩,⟨⟨Z541,Z4109,Z541,Z541⟩,(R (R Z1392 u92 92) u123 123),(R u112 Z2261 112),Z3515⟩,⟨Z772,(R u127 Z1588 127),(R u114 Z2579 114),Z3724⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3944,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1015 u28 28),Z1865,(R u57 Z2914 57)⟩,⟨⟨Z404,Z4045,Z404,Z404⟩,Z1202,(R u57 Z2067 57),Z3317⟩,⟨⟨Z560,Z4131,Z560,Z560⟩,Z1500,(R u110 (R u101 Z2311 101) 110),Z3569⟩,⟨Z809,Z1640,Z2627,Z3791⟩⟩,⟨⟨⟨Z173,Z3965,Z173,Z173⟩,(R u85 Z1068 85),(R u101 Z1894 101),(R u121 Z2941 121)⟩,⟨⟨Z463,Z4065,Z463,Z463⟩,(R u121 Z1265 121),(R Z2141 u44 44),Z3395⟩,⟨(R Z616 u92 92),Z1529,(R u110 Z2372 110),Z3618⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1704 65) 101),Z2665,Z3863⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3906,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z944,Z1782,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z262,Z4003,Z262,Z262⟩,(R u21 Z1130 21),(R u37 Z1960 37),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z499,Z4092,Z499,Z499⟩,Z1341,(R Z2222 u123 123),Z3489⟩,⟨(R Z697 u46 46),Z1558,(R u127 Z2428 127),Z3670⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3928,(R u65 Z71 65),(R u65 Z71 65)⟩,Z982,Z1818,(R u127 Z2850 127)⟩,⟨⟨Z344,(R Z4030 u120 120),Z344,Z344⟩,(R u85 Z1171 85),Z2017,(R u110 Z3204 110)⟩,⟨⟨Z545,Z4114,Z545,Z545⟩,(R u21 Z1456 21),Z2265,Z3522⟩,⟨Z776,(R u127 Z1595 127),(R (R u114 Z2589 114) u122 122),Z3754⟩⟩,⟨⟨⟨Z141,Z3948,Z141,Z141⟩,(R Z1040 u92 92),Z1869,(R u57 Z2919 57)⟩,⟨⟨(R Z429 u11 11),Z4050,(R Z429 u11 11),(R Z429 u11 11)⟩,Z1219,(R u57 Z2080 57),Z3322⟩,⟨⟨(R (R Z586 u11 11) u28 28),Z4151,(R (R Z586 u11 11) u28 28),(R (R Z586 u11 11) u28 28)⟩,Z1507,(R u101 Z2322 101),Z3577⟩,⟨Z815,(R (R Z1655 u92 92) u128 128),(R Z2642 u123 123),Z3821⟩⟩,⟨⟨⟨Z177,Z3970,Z177,Z177⟩,(R u21 Z1080 21),(R u101 Z1901 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z470,Z4069,Z470,Z470⟩,(R u121 Z1277 121),Z2152,Z3412⟩,⟨Z622,Z1537,(R u110 Z2380 110),Z3639⟩,⟨(R Z906 u50 50),Z1730,(R u114 Z2676 114),Z3870⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z3914 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,Z956,Z1797,Z2768⟩,⟨⟨Z287,Z4013,Z287,Z287⟩,(R u21 Z1142 21),Z1983,(R u57 Z3111 57)⟩,⟨⟨Z504,Z4097,Z504,Z504⟩,(R (R Z1365 u11 11) u28 28),Z2253,Z3496⟩,⟨Z724,(R Z1577 u63 63),(R u112 (R u110 Z2472 110) 112),Z3710⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3934,(R u1 Z92 1),(R u1 Z92 1)⟩,Z989,Z1828,(R u64 Z2861 64)⟩,⟨⟨Z370,Z4035,Z370,Z370⟩,Z1188,Z2044,(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨⟨Z550,(R Z4120 u120 120),Z550,Z550⟩,(R u85 Z1481 85),Z2273,Z3543⟩,⟨Z780,(R u127 Z1599 127),Z2594,Z3765⟩⟩,⟨⟨⟨Z155,Z3954,Z155,Z155⟩,(R u21 Z1048 21),(R u37 Z1879 37),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z441 65),Z4054,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1231 u120 120),(R u121 Z2102 121),Z3328⟩,⟨⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z4156,(R (R (R Z590 u11 11) u28 28) u44 44),(R (R (R Z590 u11 11) u28 28) u44 44)⟩,Z1514,(R u110 Z2361 110),Z3602⟩,⟨Z820,Z1659,Z2647,Z3830⟩⟩,⟨⟨⟨Z181,(R Z3977 u120 120),Z181,Z181⟩,(R u21 Z1086 21),(R u37 Z1911 37),(R u57 Z2952 57)⟩,⟨⟨Z474,(R Z4075 u120 120),Z474,Z474⟩,(R Z1309 u28 28),Z2187,Z3434⟩,⟨Z647,Z1541,(R (R Z2406 u48 48) u63 63),Z3647⟩,⟨(R u114 Z922 114),Z1753,Z2683,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3895,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u114 Z927 114),Z1760,(R Z2698 u120 120)⟩,⟨⟨Z186,Z3985,Z186,Z186⟩,(R u85 Z1106 85),(R u101 Z1935 101),(R u57 Z3003 57)⟩,⟨⟨Z480,Z4081,Z480,Z480⟩,(R Z1314 u28 28),(R (R Z2195 u11 11) u44 44),Z3451⟩,⟨(R Z669 u69 69),Z1547,(R u112 Z2415 112),Z3656⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3920,(R u65 Z63 65),(R u65 Z63 65)⟩,Z968,Z1808,(R Z2803 u120 120)⟩,⟨⟨Z308,Z4021,Z308,Z308⟩,(R u85 Z1158 85),(R u101 Z1995 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z510,Z4104,Z510,Z510⟩,(R (R Z1389 u92 92) u123 123),Z2258,Z3509⟩,⟨(R Z747 u11 11),Z1585,(R Z2511 u50 50),Z3718⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3940,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1011 u28 28),Z1846,(R u64 Z2874 64)⟩,⟨⟨Z400,Z4040,Z400,Z400⟩,Z1199,(R u112 Z2055 112),(R u64 Z3277 64)⟩,⟨⟨Z557,Z4128,Z557,Z557⟩,(R u85 Z1490 85),(R u110 (R u101 Z2304 101) 110),Z3564⟩,⟨(R Z801 u48 48),(R Z1627 u28 28),Z2619,Z3784⟩⟩,⟨⟨⟨Z161,Z3959,Z161,Z161⟩,(R u85 Z1062 85),(R u101 Z1890 101),(R u57 Z2929 57)⟩,⟨⟨Z459,(R Z4061 u120 120),Z459,Z459⟩,(R u57 Z1248 57),(R (R Z2138 u44 44) u46 46),Z3351⟩,⟨⟨(R Z612 u92 92),(R Z4163 u120 120),(R Z612 u92 92),(R Z612 u92 92)⟩,Z1521,(R u112 (R u110 Z2369 110) 112),Z3614⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1692 65) 101),Z2656,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3902,(R u65 Z25 65),(R u65 Z25 65)⟩,Z936,Z1773,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z190,Z3993,Z190,Z190⟩,(R u85 Z1112 85),(R u110 (R u101 Z1940 101) 110),Z3052⟩,⟨⟨Z491,Z4089,Z491,Z491⟩,(R (R Z1338 u92 92) u122 122),(R Z2219 u123 123),Z3467⟩,⟨(R Z694 u46 46),Z1552,(R u127 Z2420 127),Z3663⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3925,(R u65 Z67 65),(R u65 Z67 65)⟩,Z972,Z1814,(R Z2830 u63 63)⟩,⟨⟨Z333,Z4027,Z333,Z333⟩,(R u85 Z1168 85),(R u101 Z2000 101),(R u64 Z3173 64)⟩,⟨⟨Z542,(R Z4110 u120 120),Z542,Z542⟩,(R Z1393 u123 123),(R u112 Z2262 112),Z3517⟩,⟨Z773,(R u127 Z1589 127),(R u114 Z2580 114),Z3733⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3945,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1036 u92 92),Z1866,(R u57 Z2916 57)⟩,⟨⟨Z405,(R Z4046 u120 120),Z405,Z405⟩,Z1206,(R u57 Z2070 57),Z3318⟩,⟨⟨Z562,Z4148,Z562,Z562⟩,Z1501,(R u101 Z2313 101),Z3570⟩,⟨(R u112 Z810 112),Z1646,Z2630,Z3792⟩⟩,⟨⟨⟨Z174,Z3966,Z174,Z174⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1895 101),(R u121 Z2942 121)⟩,⟨⟨Z465,Z4066,Z465,Z465⟩,(R u121 Z1268 121),(R Z2142 u46 46),Z3399⟩,⟨(R Z617 u92 92),Z1530,(R u110 Z2373 110),Z3619⟩,⟨Z883,Z1712,Z2666,Z3864⟩⟩⟩,⟨⟨⟨⟨Z35,Z3907,Z35,Z35⟩,Z945,Z1785,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z270 u5 5),Z4006,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1131 21),(R u37 Z1969 37),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z500,Z4094,Z500,Z500⟩,(R (R Z1362 u11 11) u28 28),(R u112 Z2250 112),Z3491⟩,⟨(R u110 Z704 110),Z1559,(R u112 (R u110 Z2462 110) 112),Z3686⟩⟩,⟨⟨⟨Z87,Z3929,Z87,Z87⟩,(R Z983 u81 81),Z1819,Z2851⟩,⟨⟨(R Z349 u69 69),Z4031,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1180,Z2023,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z546,Z4117,Z546,Z546⟩,(R u21 Z1461 21),(R u112 Z2266 112),Z3524⟩,⟨Z777,Z1596,(R (R u114 Z2591 114) u122 122),Z3756⟩⟩,⟨⟨⟨Z148,Z3949,Z148,Z148⟩,(R Z1041 u92 92),Z1870,(R u57 Z2921 57)⟩,⟨⟨(R u65 Z434 65),Z4051,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1222,(R u121 Z2093 121),Z3323⟩,⟨⟨(R (R Z587 u11 11) u44 44),Z4152,(R (R Z587 u11 11) u44 44),(R (R Z587 u11 11) u44 44)⟩,Z1510,(R u112 (R u110 Z2356 110) 112),Z3578⟩,⟨(R u112 Z816 112),(R Z1656 u128 128),(R Z2644 u123 123),Z3823⟩⟩,⟨⟨⟨Z178,Z3971,Z178,Z178⟩,(R u21 Z1081 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z2947 57)⟩,⟨⟨Z471,Z4072,Z471,Z471⟩,(R u121 Z1280 121),(R u110 Z2161 110),Z3418⟩,⟨Z634,Z1538,Z2382,Z3641⟩,⟨(R Z908 u50 50),(R Z1735 u50 50),(R u114 Z2677 114),Z3871⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3915,(R u1 Z43 1),(R u1 Z43 1)⟩,Z957,Z1798,(R Z2776 u50 50)⟩,⟨⟨Z288,Z4017,Z288,Z288⟩,(R u21 Z1144 21),(R u101 Z1985 101),(R u57 Z3112 57)⟩,⟨⟨Z505,Z4098,Z505,Z505⟩,(R (R Z1366 u11 11) u28 28),(R u112 Z2254 112),Z3500⟩,⟨Z727,Z1580,(R u112 (R u110 Z2474 110) 112),Z3712⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3935,(R u1 Z104 1),(R u1 Z104 1)⟩,Z992,Z1834,(R u64 Z2867 64)⟩,⟨⟨Z376,Z4036,Z376,Z376⟩,Z1189,(R u112 Z2046 112),(R (R u127 (R Z3260 u123 123) 127) u128 128)⟩,⟨⟨Z551,Z4121,Z551,Z551⟩,(R u85 Z1482 85),Z2276,Z3545⟩,⟨Z782,Z1600,Z2604,Z3767⟩⟩,⟨⟨⟨Z156,Z3955,Z156,Z156⟩,(R u21 Z1052 21),(R u37 Z1882 37),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z443 65),Z4055,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1235,(R u121 Z2106 121),Z3335⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4157,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1517,(R u110 Z2365 110),Z3603⟩,⟨(R u112 Z821 112),(R u37 (R u1 Z1666 1) 37),Z2652,Z3833⟩⟩,⟨⟨⟨Z182,Z3978,Z182,Z182⟩,Z1102,(R u37 Z1912 37),(R u57 Z2953 57)⟩,⟨⟨Z475,Z4076,Z475,Z475⟩,(R Z1310 u28 28),(R Z2191 u44 44),Z3436⟩,⟨Z648,Z1542,(R u112 Z2409 112),Z3649⟩,⟨Z923,(R u114 Z1754 114),(R u114 Z2687 114),Z3875⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
