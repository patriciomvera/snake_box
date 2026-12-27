import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2556423 : Store4 := (node (node (node (node (node (lf 57349) (lf 3691421747) (lf 1007723) (lf 1597566)) (node (lf 82209907429028706310520840) (lf 105015642808479) (lf 3211535) (lf 82209907429028706310520840)) (node (lf 87421711769747) (lf 5436448837) (lf 3408201) (lf 87421711769747)) (node (lf 10920940892388331929636) (lf 122060556427418) (lf 9664692240) (lf 10920940892388331929636))) (node (node (lf 11074117765) (lf 1396146124410372118) (lf 130857723297968) (lf 1925244)) (node (lf 46732801155093) (lf 1613893) (lf 3211553) (lf 46732801155093)) (node (lf 86441664369572064459407374) (lf 7449862223) (lf 3490135) (lf 86441664369572064459407374)) (node (lf 128655344124076) (lf 69825364418591) (lf 105563585773596) (lf 128655344124076))) (node (node (lf 13356032135) (lf 1548349) (lf 114248139091603012690067514) (lf 13356032135)) (node (lf 47830836371475) (lf 118211393167559) (lf 3260715) (lf 47830836371475)) (node (lf 811043) (lf 14027432081) (lf 3408231) (lf 811043)) (node (lf 3288719399) (lf 129757942939812) (lf 100066832859176) (lf 3288719399))) (node (node (lf 110512261243017) (lf 35738356211743) (lf 211114689265728) (lf 110512261243017)) (node (lf 118209782145159) (lf 12101532530700077023240) (lf 3359035) (lf 118209782145159)) (node (lf 88859811084653856798556166) (lf 122060287959238) (lf 3539321) (lf 88859811084653856798556166)) (node (lf 16040452239) (lf 1908841) (lf 12214796342) (lf 16040452239)))) (node (node (node (lf 1204357) (lf 3691405331) (lf 1941677) (lf 983124)) (node (lf 1543675923) (lf 4362575921) (lf 3211543) (lf 1543675923)) (node (lf 120409073901723) (lf 5167947789) (lf 3244363) (lf 120409073901723)) (node (lf 1044931881915957412) (lf 68725718556749) (lf 10200973336) (lf 1044931881915957412))) (node (node (lf 2617434119) (lf 12752183446) (lf 129757943038128) (lf 1032312)) (node (lf 85771907383428) (lf 13758963909) (lf 3227941) (lf 85771907383428)) (node (lf 999903581552459918) (lf 14966972615) (lf 3293533) (lf 999903581552459918)) (node (lf 4094009381) (lf 14967038159) (lf 10469998620) (lf 4094009381))) (node (node (lf 40133852209159) (lf 35738221977645) (lf 8389369917) (lf 40133852209159)) (node (lf 47832447049751) (lf 127007083520135) (lf 3277107) (lf 47832447049751)) (node (lf 10773096719422698307588) (lf 186923151433796) (lf 3244399) (lf 10773096719422698307588)) (node (lf 3154436111) (lf 61029808136231) (lf 11275272232) (lf 3154436111))) (node (node (lf 9887797121271134789636) (lf 69823216672815) (lf 3227907) (lf 9887797121271134789636)) (node (lf 10330320810210796666888) (lf 8560226109437932765320) (lf 3309885) (lf 10330320810210796666888)) (node (lf 127005875314855) (lf 122060220711062) (lf 3309947) (lf 127005875314855)) (node (lf 35737416605737) (lf 66527500509225) (lf 126456722931776) (lf 35737416605737)))) (node (node (node (lf 106662426886276) (lf 1387141674136125476) (lf 69826438291503) (lf 14362312790)) (node (lf 1220629) (lf 106115624304816) (lf 3473689) (lf 1220629)) (node (lf 51131384602653) (lf 13758931085) (lf 3375445) (lf 51131384602653)) (node (lf 483373) (lf 14832853149) (lf 10201235480) (lf 483373))) (node (node (lf 9597689991) (lf 4228358203) (lf 203417839222834) (lf 9597689991)) (node (lf 47830433718291) (lf 1630279) (lf 3227943) (lf 47830433718291)) (node (lf 18143888220177) (lf 16040714383) (lf 3318163) (lf 18143888220177)) (node (lf 12685025453) (lf 1004422578034032798) (lf 10604077086) (lf 12685025453))) (node (node (lf 40133852274697) (lf 68723570810909) (lf 8523604031) (lf 40133852274697)) (node (lf 87421443301523) (lf 8486430125394151096454) (lf 3424565) (lf 87421443301523)) (node (lf 1368103) (lf 1761367) (lf 3359091) (lf 1368103)) (node (lf 7449468943) (lf 13208364209916567142438) (lf 12885426228) (lf 7449468943))) (node (node (lf 43433863536647) (lf 96114251527134608856891438) (lf 3326211) (lf 43433863536647)) (node (lf 1261025489527668744) (lf 745549) (lf 3350935) (lf 1261025489527668744)) (node (lf 819750800968704134) (lf 14564270233) (lf 3441021) (lf 819750800968704134)) (node (lf 106114751783057) (lf 15638257865) (lf 12885934144) (lf 106114751783057)))) (node (node (node (lf 4630814725) (lf 1499191) (lf 16040911055) (lf 15436071014)) (node (lf 29139004497941) (lf 581699) (lf 3277083) (lf 29139004497941)) (node (lf 1302559) (lf 6376005711) (lf 3539285) (lf 1302559)) (node (lf 10994736881380318609442) (lf 69825364451415) (lf 10201579544) (lf 10994736881380318609442))) (node (node (lf 11208351879) (lf 12819341499) (lf 8389615675) (lf 11208351879)) (node (lf 30238247673863) (lf 56630687948871) (lf 3522857) (lf 30238247673863)) (node (lf 10625612834976674545680) (lf 1712335) (lf 3228003) (lf 10625612834976674545680)) (node (lf 12684992653) (lf 14899937488) (lf 983075) (lf 12684992653))) (node (node (lf 92919001325703) (lf 103916332482716) (lf 8523849849) (lf 92919001325703)) (node (lf 118208171548823) (lf 40136939708425) (lf 3359031) (lf 118208171548823)) (node (lf 56628540153895) (lf 188022327394326) (lf 3375481) (lf 56628540153895)) (node (lf 11745419407) (lf 130857454854342) (lf 1015860) (lf 11745419407))) (node (node (lf 113810124972175) (lf 106115691372719) (lf 3383707) (lf 113810124972175)) (node (lf 118757524684936) (lf 1695949) (lf 3342661) (lf 118757524684936)) (node (lf 57727112241189) (lf 8255152219) (lf 3506559) (lf 57727112241189)) (node (lf 106114751766673) (lf 15638012073) (lf 1597560) (lf 106114751766673))))) (node (node (node (node (lf 548869) (lf 3959857203) (lf 1958123) (lf 13422755912)) (node (lf 82209907429036952849072140) (lf 860289795624386718) (lf 3244303) (lf 82209907429036952849072140)) (node (lf 102815008792731) (lf 6241787981) (lf 3490121) (lf 102815008792731)) (node (lf 10920940888539839889416) (lf 1810525) (lf 9664708624) (lf 10920940888539839889416))) (node (node (lf 13221601413) (lf 1396149973036613654) (lf 1071986469257216176) (lf 1032299)) (node (lf 46731190509573) (lf 46734412161093) (lf 3244321) (lf 46731190509573)) (node (lf 855771350710796430) (lf 6375989263) (lf 3539287) (lf 855771350710796430)) (node (lf 1417261) (lf 12913288357382577569822) (lf 109961632350236) (lf 1417261))) (node (node (lf 7305658333200028598407) (lf 35738222026805) (lf 8389615709) (lf 7305658333200028598407)) (node (lf 47832446984211) (lf 127007486189767) (lf 3309867) (lf 47832446984211)) (node (lf 1351717) (lf 1712329) (lf 3457383) (lf 1351717)) (node (lf 4228259887) (lf 1892455) (lf 13087604776) (lf 4228259887))) (node (node (lf 6198790635083801870468) (lf 34638576148511) (lf 3162371) (lf 6198790635083801870468)) (node (lf 7895918115861830975622) (lf 12101532530700077006856) (lf 3178813) (lf 7895918115861830975622)) (node (lf 88859811120685952352403462) (lf 999917878962077846) (lf 3187075) (lf 88859811120685952352403462)) (node (lf 1450033) (lf 66527500755017) (lf 12214829110) (lf 1450033)))) (node (node (node (lf 1597573) (lf 92484965266054652776169490) (lf 15906480301) (lf 1015892)) (node (lf 3422740499) (lf 4362477601) (lf 3277079) (lf 3422740499)) (node (lf 120409073868947) (lf 14027432133) (lf 3260747) (lf 120409073868947)) (node (lf 1044931881915957384) (lf 51132995575837) (lf 100065759117336) (lf 1044931881915957384))) (node (node (lf 4764917767) (lf 12282282134) (lf 1007715) (lf 1032316)) (node (lf 1237015) (lf 112713432342661) (lf 3309861) (lf 1237015)) (node (lf 999903581552427150) (lf 16040714439) (lf 3342685) (lf 999903581552427150)) (node (lf 4094009357) (lf 14967038111) (lf 10470015004) (lf 4094009357))) (node (node (lf 22541666164741) (lf 35738221977629) (lf 14020088513050138345532) (lf 22541666164741)) (node (lf 47832446984199) (lf 127008023109831) (lf 3309875) (lf 47832446984199)) (node (lf 10773132750418740527108) (lf 186923151433748) (lf 3285391) (lf 10773132750418740527108)) (node (lf 7449468967) (lf 13208364209916567371846) (lf 11275305000) (lf 7449468967))) (node (node (lf 86321394720901) (lf 69823216672799) (lf 3252619) (lf 86321394720901)) (node (lf 1261025489527685140) (lf 8560262142083443769480) (lf 3211583) (lf 1261025489527685140)) (node (lf 127004935774343) (lf 14564384969) (lf 3342715) (lf 127004935774343)) (node (lf 26941055115281) (lf 1621353597059530792) (lf 12885778496) (lf 26941055115281)))) (node (node (node (lf 1409359877) (lf 1387141674136125460) (lf 13503584176538450182222) (lf 14362329174)) (node (lf 46730922074131) (lf 12953567408) (lf 3490073) (lf 46730922074131)) (node (lf 990878240020267148) (lf 15906611405) (lf 3391829) (lf 990878240020267148)) (node (lf 483375) (lf 14832738461) (lf 126454038577176) (lf 483375))) (node (node (lf 11208302727) (lf 8254890043) (lf 25233924200) (lf 11208302727)) (node (lf 17044108140551) (lf 47834058006599) (lf 3309863) (lf 17044108140551)) (node (lf 35736342732825) (lf 1712209) (lf 3342687) (lf 35736342732825)) (node (lf 12684992677) (lf 122060556402896) (lf 10604183582) (lf 12684992677))) (node (node (lf 40134926016521) (lf 95509714830349899919622172) (lf 69827243532351) (lf 40134926016521)) (node (lf 100615582834835) (lf 8486466157489704943750) (lf 3473717) (lf 100615582834835)) (node (lf 30239724216359) (lf 52232641372183) (lf 3391859) (lf 30239724216359)) (node (lf 91277957943850287122137102) (lf 131407277777063) (lf 13422362676) (lf 91277957943850287122137102))) (node (node (lf 9961593105863934074886) (lf 96114251527134608856825886) (lf 3350935) (lf 9961593105863934074886)) (node (lf 84122707067016) (lf 745551) (lf 3547567) (lf 84122707067016)) (node (lf 1035923583082487942) (lf 119311374549144) (lf 3539325) (lf 1035923583082487942)) (node (lf 12953460911) (lf 15638257833) (lf 13423370312) (lf 12953460911)))) (node (node (node (lf 10000343173) (lf 30239992635415) (lf 16040911023) (lf 983147)) (node (lf 46731190542357) (lf 811075) (lf 3490079) (lf 46731190542357)) (node (lf 52229017165847) (lf 6375989319) (lf 3359063) (lf 52229017165847)) (node (lf 1433773) (lf 52232909938719) (lf 92369446043676) (lf 1433773))) (node (node (lf 13355835527) (lf 12685107355) (lf 8523833435) (lf 13355835527)) (node (lf 47830433718279) (lf 47834057990151) (lf 3162411) (lf 47830433718279)) (node (lf 303139) (lf 14027432137) (lf 3309923) (lf 303139)) (node (lf 15906349229) (lf 14765719760) (lf 1015843) (lf 15906349229))) (node (node (lf 110511187370119) (lf 1564735) (lf 8523849793) (lf 110511187370119)) (node (lf 100615582834823) (lf 57729259970569) (lf 3408183) (lf 100615582834823)) (node (lf 56627600613383) (lf 1540282755446259734) (lf 3408249) (lf 56627600613383)) (node (lf 16040452263) (lf 130857454854310) (lf 1032244) (lf 16040452263))) (node (node (lf 927828394321764486) (lf 106115691372703) (lf 3457287) (lf 927828394321764486)) (node (lf 118757524668552) (lf 1794255) (lf 3293511) (lf 118757524668552)) (node (lf 57727112241161) (lf 8255168603) (lf 3539327) (lf 57727112241161)) (node (lf 12953460909) (lf 15638012073) (lf 1015875) (lf 12953460909))))) (node (node (node (node (lf 9518817198302440767492) (lf 3557187603) (lf 1941613) (lf 13422788680)) (node (lf 936845489248256140) (lf 1581121) (lf 3522833) (lf 936845489248256140)) (node (lf 120407194837147) (lf 6241755205) (lf 3162443) (lf 120407194837147)) (node (lf 10920940892388331929608) (lf 68725718605909) (lf 85772107743256) (lf 10920940892388331929608))) (node (node (lf 1543577607) (lf 104465886920854) (lf 130857723101360) (lf 1925246)) (node (lf 46732801187861) (lf 46734143692805) (lf 3178789) (lf 46732801187861)) (node (lf 999886538786652302) (lf 14966989007) (lf 3178845) (lf 999886538786652302)) (node (lf 3288703013) (lf 14967070935) (lf 10469670940) (lf 3288703013))) (node (node (lf 1122313) (lf 33539064504349) (lf 8389615677) (lf 1122313)) (node (lf 30238650327047) (lf 127008023060679) (lf 3522861) (lf 30238650327047)) (node (lf 29140078370853) (lf 1712273) (lf 3178857) (lf 29140078370853)) (node (lf 7449485359) (lf 57731273252903) (lf 109962437656616) (lf 7449485359))) (node (node (lf 7379382255801213173892) (lf 69823216705591) (lf 3187075) (lf 7379382255801213173892)) (node (lf 1253401) (lf 8560262142083443769540) (lf 3244349) (lf 1253401)) (node (lf 127005338443943) (lf 122060287959190) (lf 3219847) (lf 127005338443943)) (node (lf 35737416622121) (lf 66527500754985) (lf 12214845494) (lf 35737416622121)))) (node (node (node (lf 1597575) (lf 29140480991253) (lf 1957999) (lf 1032276)) (node (lf 10109040946669330530323) (lf 106115624304816) (lf 3375385) (lf 10109040946669330530323)) (node (lf 1286173) (lf 14832771277) (lf 3293515) (lf 1286173)) (node (lf 1044931881915941000) (lf 68725718556701) (lf 105563317338136) (lf 1044931881915941000))) (node (node (lf 4765048839) (lf 104465886920854) (lf 1007667) (lf 4765048839)) (node (lf 17044108140563) (lf 13490495621) (lf 3162407) (lf 17044108140563)) (node (lf 18144022470681) (lf 13893165199) (lf 3211615) (lf 18144022470681)) (node (lf 90673421238059478307602444) (lf 14966972575) (lf 92369580261406) (lf 90673421238059478307602444))) (node (node (lf 40133852209157) (lf 33538661785629) (lf 8523735135) (lf 40133852209157)) (node (lf 84022336846697872777953286) (lf 127008023044231) (lf 3375413) (lf 84022336846697872777953286)) (node (lf 11611218085) (lf 186922681532436) (lf 3342703) (lf 11611218085)) (node (lf 4228243471) (lf 13208364209916567371814) (lf 11275321384) (lf 4228243471))) (node (node (lf 95118293082253) (lf 69823216607263) (lf 3260675) (lf 95118293082253)) (node (lf 1261021641035644936) (lf 8560262142083443753096) (lf 3244351) (lf 1261021641035644936)) (node (lf 127005875364007) (lf 14564384921) (lf 3391869) (lf 127005875364007)) (node (lf 106114751783081) (lf 1908967) (lf 12885884992) (lf 106114751783081)))) (node (node (node (lf 4630585349) (lf 1387137825643986964) (lf 13503516619794991923246) (lf 15436021862)) (node (lf 46731190509587) (lf 12953551024) (lf 3522841) (lf 46731190509587)) (node (lf 990895282651873428) (lf 8707854109071898083468) (lf 3424597) (lf 990895282651873428)) (node (lf 876591) (lf 121510666272924) (lf 10201530392) (lf 876591))) (node (node (lf 13355786375) (lf 8254906427) (lf 8523849851) (lf 13355786375)) (node (lf 30238650343447) (lf 56630687899719) (lf 3326247) (lf 30238650343447)) (node (lf 10625612834976808796184) (lf 14027448521) (lf 3514795) (lf 10625612834976808796184)) (node (lf 11611185293) (lf 14899970264) (lf 10604216350) (lf 11611185293))) (node (node (lf 40134926082057) (lf 106115557187741) (lf 69826438225983) (lf 40134926082057)) (node (lf 118207768879251) (lf 1646665) (lf 3506485) (lf 118207768879251)) (node (lf 56628003282983) (lf 188022797295686) (lf 3506547) (lf 56628003282983)) (node (lf 11879702695) (lf 128108608413863) (lf 876596) (lf 11879702695))) (node (node (lf 9961593105864873598982) (lf 106115691405495) (lf 3416479) (lf 9961593105864873598982)) (node (lf 972861642219094152) (lf 876635) (lf 3178821) (lf 972861642219094152)) (node (lf 1384489) (lf 1794139) (lf 3359103) (lf 1384489)) (node (lf 106114751766697) (lf 1908937) (lf 15436636262) (lf 106114751766697)))) (node (node (node (lf 11074084997) (lf 1396149973036711974) (lf 1076488969238724782) (lf 1925240)) (node (lf 29138736029701) (lf 1614019) (lf 3522847) (lf 29138736029701)) (node (lf 52231030448159) (lf 7449731143) (lf 3408215) (lf 52231030448159)) (node (lf 1532077) (lf 69825364418639) (lf 10469408796) (lf 1532077))) (node (node (lf 11208417415) (lf 12819325083) (lf 8523833403) (lf 11208417415)) (node (lf 47832447000599) (lf 56630687883271) (lf 3195179) (lf 47832447000599)) (node (lf 319523) (lf 14027432137) (lf 3342691) (lf 319523)) (node (lf 8707709976289488437388) (lf 13060772241828601151522) (lf 1032227) (lf 8707709976289488437388))) (node (node (lf 92919001325701) (lf 35738356244535) (lf 8523817025) (lf 92919001325701)) (node (lf 118209782161559) (lf 12101532530700077023300) (lf 3506487) (lf 118209782161559)) (node (lf 56628540203047) (lf 1540282755446259734) (lf 3449251) (lf 56628540203047)) (node (lf 12819226767) (lf 1071984270166769830) (lf 109963377180726) (lf 12819226767))) (node (node (lf 927837190414786694) (lf 106115691307167) (lf 3178761) (lf 927837190414786694)) (node (lf 10404368998033204142098) (lf 1794243) (lf 3342663) (lf 10404368998033204142098)) (node (lf 26940786647049) (lf 14967087323) (lf 3342721) (lf 26940786647049)) (node (lf 12953460905) (lf 909419) (lf 1597564) (lf 12953460905))))) (node (node (node (node (lf 1106053) (lf 3959873587) (lf 1941709) (lf 13422805064)) (node (lf 936845489248239752) (lf 35738221944865) (lf 3490067) (lf 936845489248239752)) (node (lf 120409073885339) (lf 7315497029) (lf 3195211) (lf 120409073885339)) (node (lf 10920940892388331913224) (lf 51133398294557) (lf 92369177608216) (lf 10920940892388331913224))) (node (node (lf 4764803079) (lf 12752183462) (lf 130857454665904) (lf 1015928)) (node (lf 46732801122309) (lf 11953832472922519257092) (lf 3195173) (lf 46732801122309)) (node (lf 999903581552459926) (lf 14027448463) (lf 3277149) (lf 999903581552459926)) (node (lf 4094042157) (lf 14967070879) (lf 10469965852) (lf 4094042157))) (node (node (lf 22541666164743) (lf 68723570860085) (lf 68727731888189) (lf 22541666164743)) (node (lf 47830836371463) (lf 118210990497927) (lf 3522863) (lf 47830836371463)) (node (lf 29139809902597) (lf 51132995510293) (lf 3211625) (lf 29139809902597)) (node (lf 4228243495) (lf 61029808365639) (lf 11275165736) (lf 4228243495))) (node (node (lf 7379454313395251101828) (lf 34638307647519) (lf 3195139) (lf 7379454313395251101828)) (node (lf 13745439023113) (lf 7969930299079227113608) (lf 3277117) (lf 13745439023113)) (node (lf 100616656707719) (lf 118761685827734) (lf 3277179) (lf 100616656707719)) (node (lf 26941189333009) (lf 57731273269289) (lf 109964048269376) (lf 26941189333009)))) (node (node (node (lf 1597587) (lf 33538661720085) (lf 69826438291535) (lf 14362280022)) (node (lf 10134659219) (lf 12953567420) (lf 3408153) (lf 10134659219)) (node (lf 51131384569883) (lf 14832738501) (lf 3342667) (lf 51131384569883)) (node (lf 385069) (lf 12839492372788972978204) (lf 109961363914776) (lf 385069))) (node (node (lf 79187223900077411688054791) (lf 1531963) (lf 811059) (lf 79187223900077411688054791)) (node (lf 30238247673875) (lf 918844288368394372) (lf 3211559) (lf 30238247673875)) (node (lf 18144022437905) (lf 14966972559) (lf 3277151) (lf 18144022437905)) (node (lf 11879686309) (lf 122610245099679) (lf 109961766567966) (lf 11879686309))) (node (node (lf 22541666230281) (lf 68723570810925) (lf 8523735103) (lf 22541666230281)) (node (lf 84023517438318590189256710) (lf 7896134315035445444742) (lf 3391797) (lf 84023517438318590189256710)) (node (lf 94569275629700) (lf 1531274456545656852) (lf 3482023) (lf 94569275629700)) (node (lf 7449600047) (lf 13208337187768711561254) (lf 12214255668) (lf 7449600047))) (node (node (lf 112711552868493) (lf 96111964126363120197550110) (lf 3293443) (lf 112711552868493)) (node (lf 1261025489527685128) (lf 647245) (lf 3277119) (lf 1261025489527685128)) (node (lf 127005875298439) (lf 119311441666201) (lf 3416479) (lf 127005875298439)) (node (lf 11879702697) (lf 15638257833) (lf 12885917760) (lf 11879702697)))) (node (node (node (lf 2483200005) (lf 1387141674136010772) (lf 13503584176538449985582) (lf 15436054630)) (node (lf 46732801122323) (lf 565315) (lf 3244315) (lf 46732801122323)) (node (lf 990895282651824268) (lf 5436465223) (lf 3490133) (lf 990895282651824268)) (node (lf 876603) (lf 1826911) (lf 10201563160) (lf 876603))) (node (node (lf 10134610055) (lf 94905178124558541550665754) (lf 8389615707) (lf 10134610055)) (node (lf 47830836387863) (lf 47833655336967) (lf 3457321) (lf 47830836387863)) (node (lf 10625612834976808796176) (lf 14027448521) (lf 3162467) (lf 10625612834976808796176)) (node (lf 15906218149) (lf 14899970256) (lf 10604232734) (lf 15906218149))) (node (node (lf 79791760533807327459983364) (lf 106115557073053) (lf 14093884496544365527102) (lf 79791760533807327459983364)) (node (lf 100615985504407) (lf 44535120453701) (lf 3522869) (lf 100615985504407)) (node (lf 30239321546759) (lf 188022797295638) (lf 3252619) (lf 30239321546759)) (node (lf 12819243183) (lf 131407143297191) (lf 983092) (lf 12819243183))) (node (node (lf 87420906365063) (lf 106115691405471) (lf 3547567) (lf 87420906365063)) (node (lf 118757524684948) (lf 12175328519692063703106) (lf 3260741) (lf 118757524684948)) (node (lf 22542605918217) (lf 6376104027) (lf 3383707) (lf 22542605918217)) (node (lf 11879686313) (lf 1908905) (lf 983107) (lf 11879686313)))) (node (node (node (lf 13221568645) (lf 1396149973036711958) (lf 130857723298000) (lf 1015915)) (node (lf 46730922074117) (lf 1630403) (lf 3178785) (lf 46730922074117)) (node (lf 86441664369572614550798350) (lf 5302181903) (lf 3473751) (lf 86441664369572614550798350)) (node (lf 1532079) (lf 52232641437727) (lf 100066027552796) (lf 1532079))) (node (node (lf 13355901063) (lf 104466222637210) (lf 8255135803) (lf 13355901063)) (node (lf 30238650327059) (lf 98531217785703672605851654) (lf 3244331) (lf 30238650327059)) (node (lf 417827) (lf 1712333) (lf 3359079) (lf 417827)) (node (lf 1433647) (lf 1941701) (lf 11274715176) (lf 1433647))) (node (node (lf 110511187370117) (lf 35738356211759) (lf 8389599297) (lf 110511187370117)) (node (lf 118209782210711) (lf 12101532526851584983048) (lf 3522871) (lf 118209782210711)) (node (lf 56628540137479) (lf 122610110881943) (lf 3506553) (lf 56628540137479)) (node (lf 16040583343) (lf 127558852591782) (lf 12214689846) (lf 16040583343))) (node (node (lf 927837191354310790) (lf 105015911309471) (lf 3178765) (lf 927837191354310790)) (node (lf 10404369013426366930962) (lf 1053962173398220994) (lf 3375433) (lf 10404369013426366930962)) (node (lf 57727112224777) (lf 14832853147) (lf 9664659472) (lf 57727112224777)) (node (lf 12953460881) (lf 876643) (lf 1032259) (lf 12953460881))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84a220c4010881 0x18be100862d8142 0x13fc318c5770a35 0x13662bb84d88c67) (w 0x18de10f8635891a 0x18e6050820101d6 0x8722b6c56f0ad9 0x5240cc826902a6)) (q (w 0x119423584a5097e 0x18ee002846308d2 0x123231ec0bd01d5 0x80410f463f8c62) (w 0x15d2321c0c90c83 0x26410945758aee 0x9dc13e81a08c8b 0x146c2bb851084ef))) (q (q (w 0x146e1aa834d04fb 0x11e623c85510861 0x147a268c55d09a1 0x13322a1c5430a9e) (w 0x15bc289455189b2 0x191e16283668a27 0x179a28ac55d0a29 0xdc4303455d86e2)) (q (w 0x122624480cc8bcf 0x872324c1f50341 0xeea0e6c1cd0392 0x80410a464b8686) (w 0x130c298850c8c9b 0x8aa327c19905ee 0x15bc2ad416782ce 0x15bc2674651899e)))) (q (q (q (w 0x17e62fc80108ca7 0x195628b853509a9 0x156a28bc5350a2d 0xd8a32bc34d0a26) (w 0x15dc29f46598756 0x130e26181988a7f 0xca41be830f05fd 0xa4a32dc3b90776)) (q (w 0x11d426d465d83fa 0x193410084cf043e 0x1346268857088eb 0x1425f855708d1) (w 0x1986100821c8cbf 0x1482238c47308e1 0x148626e84738a6a 0x198e23284f5054d))) (q (q (w 0xa3a332c2f70a0a 0x904148466784ea 0x19ae290835a8cd3 0x140a290c5210441) (w 0x11dc24a45038a6a 0xa4c12b8276892b 0x26c2ce466d852a 0x145628a85708b3b)) (q (w 0x11a623584690009 0x137a235c4770971 0x5940d044b988ee 0x15c6050864c89bf) (w 0x66223bc47709ad 0x12fc0cc44d78cbe 0x197e217821c897f 0x123a284c50905ed))))) (q (q (q (q (w 0x852267c4cf0ade 0x9ac31c466f8142 0x2842ce4639816a 0x19c6289848e8b3b) (w 0x119623284630009 0x118a25bc54f096d 0xd62231c0050cc6 0x14841ac46638c7e)) (q (w 0xd2c33880ea8a43 0x19c6338834a8ce7 0x88233ac4cf0429 0x27407846778402) (w 0x1b603680848cf3 0x1f233dc04501e5 0x18407d41d983b2 0x19f602a818481f7))) (q (q (w 0xd6e15a83a106b5 0x26c33fc38d0695 0x2400380e28d03 0x38e1d283608013) (w 0xf4e21283d30851 0xd2a341c3a10c51 0x68213ec35704fa 0x3a212ac25504ae)) (q (w 0x104432742578ce2 0xd0c176440f881e 0x18ce31982de8823 0xa4c14a827904a9) (w 0x68412a86668d0b 0x199e34281fb03e6 0x9da28ac5150895 0x1a1e147829503f6)))) (q (q (q (w 0xee2344c3ab0771 0xed2345c3390752 0x1a3e1d2868d8722 0x184431583a10b69) (w 0x3e400d80f68d23 0xa540fc82768037 0x7ec0d04693851e 0xa3c14a827504f2)) (q (w 0x1a5e22c85988d2b 0x68234cc4590b2d 0x1a642cc469b84ea 0x1a7e22c860a8d3b) (w 0x1a862f184590bc9 0x12351c03507bd 0x1164310447188e2 0x116c2f646218c4a))) (q (q (w 0xd0c1fa84288d4b 0x1aa622c85ee8d4f 0x18a2355c1d50449 0xfc417546ad8d4a) (w 0x9dc14946af8686 0x1ace22c85da8d63 0x19fa35ac4590bb1 0x67c12c467f814a)) (q (w 0x1aac14946b78336 0xad41aa46ab84f2 0x1aee13d82248d73 0x1aba24ec4f30939) (w 0xe40ec46af8592 0x766201841c8073 0xb42169c29f05a5 0xa7c16742d1853e)))))) (q (q (q (q (q (w 0xabe14e82ae859f 0x5820b1c13d02c5 0x4fc105413d827a 0x58614b82a6827f) (w 0x105a105c299057d 0xff420942a787fa 0x100e1fe8414857f 0x5221dec3ff0779)) (q (w 0x4ec0a541498276 0xd6e05b835a8297 0x103a209c29d0cb5 0x4ec31d440f87fa) (w 0x105623780048277 0x1220bc4670009 0x11ec017400588da 0x236243808c805f))) (q (q (w 0x66220ec4bb0331 0x13040cc4467897a 0x6b626281ac8333 0x4fa0e9c4c703a5) (w 0x132c09f446d8992 0x8de2708236827f 0xbda237c50505ed 0x142c17b447b8a0e)) (q (w 0x12ee28682f6890f 0xef217bc50f05ed 0x14f41de44bd8a72 0x131629d83bc8983) (w 0x10c21dec5370779 0x155421844c78aa6 0x13262b384408863 0x1102265c56b0881)))) (q (q (q (w 0x15dc11b44418ad2 0x131e2b784c6846f 0x124a017c54f005d 0x14d424d44938a6a) (w 0x23629a808c8937 0x6b2242c4f30909 0x13cc0e941ad89e6 0x12b62b184ac83a7)) (q (w 0x11ba20ec5630839 0x158c1de446f8ac6 0x129e2b284a6877b 0x119a20bc565082d) (w 0x159423d44678aca 0x12a62ab84a888f7 0x12f2258c5570961 0x152c27b44bd8aae))) (q (q (w 0x162a5800489c3 0x121a0ccc54b0331 0x14c427d44878a96 0x13de298852889e7) (w 0x12ea20ac5310829 0x13c425a44bb8a62 0xa7614e8010896b 0x4214fc29f0021)) (q (w 0x170c00842fd85fa 0x13ee2f9801089e3 0x42282c5fd0021 0x17d400845078c02) (w 0x3e00782fe8023 0xbfa005c00b05fd 0x504260400d801a 0x13060a084c485ff))))) (q (q (q (q (w 0x12f21dec1410779 0x16c35741418282 0x81410184d680b7 0x85c1098147097b) (w 0x3400785f8898b 0xbb2285c61d0016 0x14361fa8343055a 0x143e06d80d30539)) (q (w 0x98613080c9043d 0x87a294c16907bd 0x194410945318972 0x14de32b84328a6b) (w 0x14e61a183fb05d5 0x117c29dc45d0c55 0x7c40fc869a8a7b 0xd322a5c295051e))) (q (q (w 0x56c26b454f8a26 0x7c40d0415b82aa 0x2bc23441f183f2 0x154e104821e83f3) (w 0x641a74555815e 0x179413d85b68aaf 0x24c05680ea8ac7 0x1596289834a815b)) (q (w 0x8822b3c159079d 0x34283415782ae 0xd2a2b4c6250016 0x2e40fc456b8706) (w 0x15be05a821e83f3 0x8c4139819909dd 0x12c04f80f08463 0x13be24a856084e7)))) (q (q (q (w 0xb822bbc43301de 0x15407845c380aa 0x5e00b81828be7 0x54424884b70309) (w 0x17d606f822c8923 0x8822fec1ff0b05 0x3c14f4601816a 0x7940f484c2853f)) (q (w 0x106c0b683da83cb 0x7a60ac818282db 0xa3231dc1ff0521 0x3c2b4428d84b6) (w 0x7cc0d045698c4a 0xb1c14f462583f6 0x7c172429f8582 0x2ac11142c785d6))) (q (q (w 0x57410e436386c6 0x57c110465784be 0x130c25f841503f2 0x1424580cc82bf) (w 0xeb419a83b88cb7 0x1abe06e80f68d37 0x10a2019c0330d45 0x3741b246a3880e)) (q (w 0x76c1eb81728d7b 0x3741b341738082 0xd9419482d083b7 0x3241ab43d786ce) (w 0x2c405d84708d7f 0xf3a360c2f706ae 0x18c41ac45438a86 0x1b161a184288d87))))))) (q (q (q (q (q (q (w 0xd2a363c3430771 0x2f41ac46c986ee 0x1b3626c85588d97 0x84a367c09901d5) (w 0x11642ff46d18caa 0x156421946d38bf6 0xeda36bc6310dab 0xb0c1ec46d9868a)) (q (w 0xee4193812a8db7 0x1b760528212864f 0xd9a298c5310a45 0x15ba194c3650652) (w 0x96c149456f8402 0x1b86135856e8dbf 0x84a01ec03d06cd 0x1640c546e38402))) (q (q (w 0x1b9e1f484328dcb 0x131a02cc05901e5 0x17c28646e98402 0x1bae1d683b28a1b) (w 0x10ca369c6d30bed 0x8aa376c5130ab6 0xd40ed46ef82d2 0x1bc603080f883b7)) (q (w 0x6d40a746f386e2 0x97404484d6836b 0x135e10e86570442 0x62a324c1ed0c91) (w 0x193a0f7c16503de 0x11c232bc26504d2 0x3237ac097014e 0xd5a37bc3350676)))) (q (q (q (w 0x68237cc631017a 0x4b436746fb8472 0xdc06b807a8d9f 0x84a01bc039044a) (w 0x6432d407b897a 0x84c10b8201040a 0xfbc29444bd868e 0x32c0ab81488cb7)) (q (w 0x130c25f84150952 0x88401683588953 0x15842ac84b90c62 0xc5c10546fd8196) (w 0x3860708166862f 0xd2a0b3c4ef01e1 0x76c07c46ff8dda 0x1b5626c86d483b7))) (q (q (w 0x1c0621986cd0441 0x16e62dc84590b79 0xb3a2dec13101e1 0x162381c3db0656) (w 0x1c0c294405981b6 0x1c0e1b8864a8a53 0x3d207dc37101f5 0xc941dd470580c2)) (q (w 0x10ec2634325876a 0x16e62dc85ba8e0f 0x130206ac0d50c8d 0xa6c0a044c18536) (w 0xbfe14d82fe8283 0x35214dc29b0779 0xdc402d40d586de 0xef61b8850c80b7))))) (q (q (q (q (w 0xd9a0f7c3f303dd 0x14d4219408f811e 0x143617f847887e7 0x85a231c5b908c5) (w 0xd0c1b945358caa 0xd5a2ddc3b5076e 0xf3231fc0eb0c7e 0x2f407646478cbe)) (q (w 0x197e05883568cab 0x1c2623d852d0745 0x1c2e17b83850691 0x82606182090441) (w 0xd5a0d2c1a50295 0xe4c1db470d8dae 0x6e437d470f867e 0x494089811503ba))) (q (q (w 0xb140714113824e 0x2dc1cd835681c7 0x1bee27e820a83bb 0x16e41cc839d0c9d) (w 0x18b6101862c8e23 0x1312207c5b9081d 0x16e40ad44c58b72 0x11962dc846482b7)) (q (w 0x105a002c5b90009 0x16e423844178b72 0x11a62dc846888e3 0x130a20ac5b90829) (w 0x16e425f44c38b72 0x10762dc841c897f 0x662233c5b908cd 0x16e432741998b72)))) (q (q (q (w 0x7962dc81e48c9f 0x7e2118c5b90461 0x16e40af41f98b72 0x1b062dc86c082bf) (w 0x195a26bc5b909ad 0x16e425e46578b72 0x1ee2dc807a897b 0x12a237ac5b90de9)) (q (w 0x1cc08f44a98b72 0x47e063835680e7 0x16e60b483ef07b5 0x6be0db81af0845) (w 0xbda0dbc46508f9 0x2642d2442388e2 0xeea23ec3f30142 0x137c1ee45a586da))) (q (q (w 0xe74159835489bf 0xadc37a82fe8e27 0x105c2444715856a 0x1c5e05b863e8913) (w 0x108a125c24b0db9 0x2f410f47198546 0x2dc1ab471b8402 0x15942ad471d8742)) (q (w 0xd601a82ce8e3f 0x1982390c1410a11 0x284076472382b2 0x1876310861c8e4b) (w 0xed2310c4710df5 0x6dc02b46fb872a 0xf6020803c80af 0xb42020c0d906c9)))))) (q (q (q (q (q (w 0x7e425f403b8076 0x2c405d8470836f 0xfe01f82ce83f3 0xa4a167c0270d95) (w 0x514262472784f6 0x14e603085388e53 0xb82212c3450849 0x2ec076472b80a6)) (q (w 0x118c1a4472d808e 0x5841bb83488e5f 0x11e2398c4f905ee 0x65e200819708da) (w 0x11b627c81610e15 0xe3a385c37908f1 0xba2399c4870a4e 0xbcc1c747358686))) (q (q (w 0x65e1ff81968e6f 0x60c0c381c102c5 0x11c402380ec8e73 0x64409f404783f2) (w 0xde439c84790296 0xacc36084af0956 0x105c20a82ff00aa 0x2c405e81f908c6)) (q (w 0x18c41aa82990176 0x2f40028197060a 0xd5414c80bb0162 0x63c0b1413f8c62) (w 0x1ce40d2814b030a 0x4fc15a84628297 0xd5414c80bb0162 0xbda09fc3050c62)))) (q (q (q (w 0x118c0cb85c30632 0x2f414b81f9000a 0xe8a0b1c3530162 0x65e243852f08b2) (w 0x17aa243c45f0be1 0x110423c452f88be 0x1cee1a885ba8883 0x105425784ab0295)) (q (w 0xfd439a473d882e 0xdcc19983b28e6b 0x60c0d281848e7f 0x5416c8462834b) (w 0x5416c86648e83 0x1d0e1ac80ed0636 0xd3418283570d92 0x72c0c247458696))) (q (q (w 0x54411585e28397 0x80c2f781e50cfa 0xe3c17a837908f2 0x434023852b0156) (w 0xad420a84c1092a 0xa6405d80b108c6 0x2f4182863106aa 0x144c1a6834b027e)) (q (w 0x15642b0846b0ab6 0x1b02023c70d0866 0xacc02383850a5e 0x1c3405d80b108c6) (w 0x156431883550532 0x144c1a5834d060a 0x16aa023c4330ab6 0x1b02115c5a108ba))))) (q (q (q (q (w 0xa641c381330bd6 0x3c411583550566 0x1254023874108c6 0x1c3405d80b10ac2) (w 0x156431883550532 0x144c1a5834d060a 0x139a023c4330ab6 0x80c0d382530332)) (q (w 0x17ac2e8866f042e 0x66608882168267 0x11dc14585d10266 0x156c289834b0ac2) (w 0x85a099c1c10866 0xa2e2e8822b8892 0xa1c22c82170bb5 0x60c0c381330516))) (q (q (w 0x11c00a801904e6 0x11ac24a834b069a 0x156c289856108ee 0x11742ed40478866) (w 0x11e02380a10ba2 0x79c0c281c90101 0xde423c82030986 0xe3c034813705ea)) (q (w 0x9bc22b86228103 0x18b4200819507fa 0x2041c381110d82 0xacc2608739028a) (w 0x118c07882b505ae 0x11ac24a813f0e82 0x15d42b0848508ee 0x105414280b7017a)))) (q (q (q (w 0x12bc25081f90a56 0x119423f841709d6 0x18c41aa82990162 0xc1438680bb0ab2) (w 0x156c289834b069a 0x116431140818866 0xe1423182b30d82 0xd2c1a683050102)) (q (w 0x2ec058855b0a26 0x18c41aa82990e1a 0x1762040c4330ab2 0x4de05081338d66) (w 0xbd41c740818102 0x138c274841d09ee 0x80c08881a704a6 0xa142ec866f042e))) (q (q (w 0x44411586b28223 0x640c181870382 0x9cc1a5834d060a 0x11c040809f0096) (w 0x158423b846b092a 0x11e219855b0a26 0x18c42ea81630e85 0x11e2040c2970e5a)) (q (w 0x1d0420083ff040a 0x4461ac80ed0e8a 0x118c16a873f0b85 0x3941a880b106a6) (w 0x44414b872d072e 0x1b2439686310102 0xd3418282970706 0xe742ed40818696)))))))) (q (q (q (q (q (q (q (w 0x158424a80808223 0x140c2ac855b0a26 0x4dc02384330abe 0x176408881968103) (w 0x46c36480030baa 0xd2c182804704e6 0x27c1a6849501da 0x10cc2b0855b0a26)) (q (w 0x1c42088c0810096 0x1ce209bc5f10bd6 0x119c19084af0796 0x60c0c381c10c9e) (w 0x177c35d85b0827f 0xa1c0d38137027e 0x19bc10b842f0406 0x61c0a881c10222))) (q (q (w 0x6405583530306 0x1954076811b060a 0x9cc1a5834d0d92 0xc000809f0096) (w 0x11ac24a80470102 0x156c289856108ee 0xe21985590a7e 0x7e423182b305ed)) (q (w 0x11e14c80bb0162 0x171c02383850b95 0x11242e54047860a 0xd540238019042e) (w 0x18c42b084770e1a 0x2841a5834d0ab2 0x10cc2ad85130b7e 0xe5c2dd40478006)))) (q (q (q (w 0xd2c1c18351008e 0x144c00185bf0142 0xe07284330ab6 0x11e1f8834305c9) (w 0x142425284b10295 0x86c0d2408188de 0x12d40a540b188f2 0x44614d82ff094a)) (q (w 0x20208dc45d0ba1 0x22c088847906f2 0xde405840818e7a 0x60a045c2ff0956) (w 0xad40ac84630032 0xacc21140b18e82 0x1c0c2e94111854a 0xd5415a8383026f))) (q (q (w 0x4fe21985590c62 0x4dc15282b30101 0x10cc2b0846b0ab2 0x20601583050706) (w 0xb642e9837101f1 0x2ac09f8081008a 0x10cc2ac863106aa 0x105404540818e1a)) (q (w 0x1d04152811108e2 0xc1401580c30162 0x15842358081026e 0x156431883550706) (w 0x1624369870d0866 0x144c1a5834d0006 0x2062ea84330ab6 0x22e15c81550c9d))))) (q (q (q (q (w 0xf7a09bc23308f1 0x9e40d0413f82de 0x52e30e822904ea 0x28c1c3838b0845) (w 0x5e00980168147 0x58e20083ff08f1 0xbcc21d840308ad 0x65615182f682df)) (q (w 0x12fa0cbc45d0d51 0x116430f41a583ce 0x5140d382168393 0x86e22e85ea83cf) (w 0x4440c9826502dd 0x153423180b10276 0x30c3268471028a 0x11dc23584b90402))) (q (q (w 0xd5401585750ac2 0xc1438685590c62 0x156c289834b069a 0x10ec23c40b18866) (w 0x25c15181110e2a 0x8ae38a847882df 0xb8c181838f06f2 0x1574022816f0692)) (q (w 0x29404880f701e6 0x80422e86f50a56 0x156c28980ab0da6 0xd54015855f0a06) (w 0x156410d870d0c62 0x100a08dc11b0866 0x87422b8159063a 0x64c1328207087a)))) (q (q (q (w 0xd0c1fa82e48437 0x51c058426f86e2 0x7140e540b18c9a 0x80c25f826d08ae) (w 0xbfc1bc814508f2 0x1d0415a81110e72 0x15d42b0846b08c6 0x144c1a5834d060a)) (q (w 0x12bc23884690ab6 0x18c41aa802b082e 0x122438684330ab2 0x18c41aa802b0da6) (w 0x72e38684330ab2 0x1ce2139c27b051d 0xa2e16c8287856a 0x61c041c08300ad))) (q (q (w 0x6ae36981a70356 0x94c132843d08ad 0x188418e831f0356 0x1b4c23484e5062e) (w 0x5140d5821085af 0x9a413284bf00ea 0xbbc18086210e46 0x1bd427c816f02c2)) (q (w 0x25c05384690906 0xb9610081630da6 0xbd610081450275 0x16d218bc47105fd) (w 0x90422c85e304e6 0x9ce10280c10426 0x116418ec38704a5 0x12c427187390116)))))) (q (q (q (q (q (w 0x7040f384bf083a 0x85c0c181870406 0x11ac0a38015042a 0xd54015856108ee) (w 0xc1438685590c62 0x156c289834b069a 0x9cc0e5431f8866 0x1b4c0cb8285063e)) (q (w 0x7242b084770e1a 0x10ec28441cb8866 0xd2417184790606 0x1814159816f0e2a) (w 0x3dc0798371008a 0x25c23480910b2e 0x83422c86d3014e 0x157c28185130156))) (q (q (w 0xd540e5802b0392 0x10cc2ad85590c62 0xa1c30242738e1a 0x3dc0798371008a) (w 0x12bc13984590b2e 0x2440538097082e 0x11ac05586d30396 0x18c41aa802b0ac2)) (q (w 0x72e21985590e1a 0x10cc2b084770161 0x2c408d85968163 0x1b4c35a81c90396) (w 0x1dc021411b8006 0x45c080806b0a0a 0xd242c08383022a 0x56416b82d900a6)))) (q (q (q (w 0x61c0c0804502a2 0xa1409a8253034e 0x11642da85a90236 0x86c17a82110482) (w 0x13f42a684a309ca 0x29405386f508d2 0x80406180b10122 0x1ad40e481cb0d7e)) (q (w 0x15d41aa82b10056 0x11dc24285130c62 0x156405584b908d6 0x10cc38685610ab6) (w 0x1ce2021c0030da6 0x60c25f808b0962 0x4441c2862a80d7 0xd34369830508c6))) (q (q (w 0xac2ad85130696 0x10cc2ac863106aa 0x112431540778e1a 0xc72045c2050426) (w 0xa2420e806b09c6 0x80c22481e70382 0x85410b8183030e 0x1b4c03b8147002a)) (q (w 0xd54045802b060a 0xd2c1a685590c62 0x11ac23b855b0a26 0x188c38684330ac2) (w 0x1384159816080d7 0xe3c292852708de 0xad43904077860a 0xae414d408b8566))))) (q (q (q (q (w 0x22c0b0866509ea 0xc1403b844708f2 0x22c25d84408163 0x1ac04041158566) (w 0x117c315406b8086 0x11e422184608103 0x45e106857d0e2a 0x11b423c82b90981)) (q (w 0x3da08dc3890886 0x118207bc5990bce 0xe14284411b8236 0xacc23081cb8712) (w 0x29c37a857d08d2 0x7ac0d241e7812e 0x1b4c0f380f6834b 0x2ac04086230122))) (q (q (w 0x10dc23040f78056 0x1c54151850908f2 0x163a0f3c20d0566 0xac439a420d81e6) (w 0xa842ac863106aa 0x1142ad85130692 0x7140c28045041a 0x10ac25f815b079a)) (q (w 0x2ac230844b0872 0x14fc2b6856108d6 0x1884183862308d2 0x144c1a4846305de) (w 0x1b4c386802b0ab6 0x10cc2ac863106aa 0x51410781e7038b 0x29c04b84690122)))) (q (q (q (w 0x1b4c01586f50afa 0x18c41aa80f70692 0x156c289870d0ab2 0x83604086230866) (w 0x188c0e2824702b5 0xd2423182ef0c42 0x1c34015855b0a26 0x156431883550da6)) (q (w 0x6b210dc4610866 0xc1c0c0821b049e 0x12bc14584630612 0xac2b0846b082e) (w 0x1c342ac863106aa 0x156c28983490da6 0x15a0d6c4610866 0x86c1238183034a))) (q (q (w 0xa2c3118469038a 0xd243698417095e 0x1c34015855b0a26 0x11ac2ac863106aa) (w 0x6b423084330ac2 0x9c409c8072838b 0x6440c781eb01fe 0x122424e81ad038a)) (q (w 0x128c24b848309da 0x118c17882ef08d2 0x11ac20b84af0516 0x18c41aa802b0ac2) (w 0x144c1a4870d0ab2 0x83436984330ab6 0xac37a857d0122 0x3dc3698097014e))))))) (q (q (q (q (q (q (w 0x1c342ac863106aa 0xae05280810866 0x6940e080570305 0x15e3698469097e) (w 0x1ac02180030055 0x1ae02185da8057 0x15f4230402b8056 0xbbc39b407388e2)) (q (w 0x20e041818481ef 0x1b4c0ad80570301 0x20e369808280af 0xc1408884c10e15) (w 0x8040b1834b069a 0x5dc1714139856a 0x974181815b8cc2 0x11e41bc84cb071e))) (q (q (w 0xd1c29582010e2a 0x6040a984be8323 0xa241248243034b 0x74a0d6c2010422) (w 0x79412f8153039a 0xa8c088843f0952 0x64438a834908f2 0xacc15a82bf0272)) (q (w 0x140c2ad85130972 0x10542ac81630abe 0x11dc12584710a9a 0x51410084330ac2) (w 0xd3418284628323 0x56426b41c18696 0xbbc07b872e838b 0x7040e28621039b)))) (q (q (q (w 0x92c0d681450322 0x11dc23584b908be 0x58c2ad85130ac2 0x11a421985590402) (w 0x132a0c8c4710a56 0x7ae1bc81ad8466 0x72c08b82110456 0x58c2b084770da6)) (q (w 0xacc21985590402 0x69c11984be822f 0x61c108847902a6 0xb640f384c10306) (w 0xad409c81170692 0x144c2b0847708d6 0x156410081630ab6 0x15f420a84690866))) (q (q (w 0x45e369819108e2 0x156410081630235 0x644238857d082a 0x10cc2ad8513022e) (w 0x1b4c039411b8da6 0xf340e784a883cf 0x79c225842b0872 0xc1c31081590e46)) (q (w 0x46c1a4846305de 0x15b425c8145041e 0x156410081630a7e 0x144c08b81c10322) (w 0x32c21985610ab6 0x130208dc6d30186 0x91c127847900ae 0x8040b18073088a))))) (q (q (q (q (w 0x46c10886d3082a 0xc3698191022e 0x11dc23580cb0186 0x10cc2ac82010ac2) (w 0x29c0a3864c80af 0x90c0f281a480e7 0x45e10082110492 0x56a08dc1770cc1)) (q (w 0xe3c2658303046a 0x294295834706f2 0x19840e1818482b7 0xbdc21f84a902a6) (w 0x56c1a482d90546 0x56e1598201028a 0xd240d382d9030d 0x84411981eb04a6))) (q (q (w 0x56e052820102b6 0x72c21b81950691 0x58c38a847902b6 0x56e15984e50402) (w 0x616238852b0399 0x158423b807300ad 0xd54021806b0866 0x1c3421985590c62)) (q (w 0x4dc109402b8056 0x22c0888205022a 0x16ac33385e48087 0xccc39540578c3a) (w 0x1c0c1db85810c0a 0xadc021406b8db2 0xadc08840438c0a 0x31c37a408b8546)))) (q (q (q (w 0xa8c04582f706b2 0xdc43634111812e 0xe7c1cd8110822b 0x454021806a8223) (w 0xc14369861f0b2e 0xd2c1a686c90706 0x15c2f84043872e 0x10e02180a500d7)) (q (w 0xd1419c80370255 0x16d41db827b01ae 0xe0c2f785970bc6 0x199c2d440378696) (w 0xdc05285ef0bc6 0x18741cb80430742 0x11dc01580030a76 0x15642ad85130ac2))) (q (q (w 0xde219855f0a06 0x85a010c0210369 0x1192021c145049a 0x1dc29283590186) (w 0x23203bc305071e 0xf44260408d8186 0xbdc0a984790642 0xbd425484c90272)) (q (w 0x1420a81c108e2 0x157c122810f011a 0x58c039853f0972 0x84c36486fd0ab2) (w 0xd2c1a683050402 0x19340a2855b0a26 0x1dc219856108ee 0x144c1a5834d0d92)))))) (q (q (q (q (q (w 0x11dc03986310ab6 0x1bf42ac81630ac2 0xb8203bc4330402 0xc640c2825d0236) (w 0x14cc1d184cb0636 0xbfc23c845d06f6 0x98408b8145038a 0x156c289846b0972)) (q (w 0x15640b1855f0a06 0x11a420a86f5014a 0x80437e8077012e 0x158423b80730da6) (w 0x564310408d8866 0x4441ac8221021f 0x25c10080c9073e 0xf440e782a68223))) (q (q (w 0x1c5426081590e46 0xbc41bd873108f2 0x8040b1853f05e6 0x3cc2c641178a9a) (w 0x11e411a84ca8237 0x14fc33083d105fe 0x6b423c41398402 0x5640bb82ff0422)) (q (w 0xc840c282e10272 0x8041d1831b0632 0x29408b81398a66 0x44404b84150dea) (w 0x616318820102c6 0x4ec132843d046d 0x4ee1008145041e 0x564391845507a1)))) (q (q (q (w 0x63c03a81aa830f 0xbfc23c823304a6 0x4ec1088075830e 0x3f417b82a30602) (w 0x6141728399073a 0x14fc3188111026a 0x1bd4052820102c6 0x126423284e3093e)) (q (w 0x25c20b8481000a 0x56c08741858da6 0x4e406483590442 0x1bd405282010c62) (w 0x1432087c09708d2 0x88410f815908a6 0xd4c16e80748273 0x3f409d82110272))) (q (q (w 0xc0c08783a1026a 0xd241bb838f01ee 0x11ac25c808d030a 0x14fc2ad8513090a) (w 0x15640b1855f0a06 0x127c37a852b014a 0x1424c846509c6 0x1dc04b84170902)) (q (w 0x158423b80730056 0xdc21982010dfa 0xf4201bc0030da6 0x3040aa83a3081e) (w 0x193c23881410a5a 0x1d617b850908f6 0x5841e8817705c1 0x156429f84f905fe))))) (q (q (q (q (w 0x1aa03bc55f0a06 0x144c33f845908be 0x1aa046c4330ab6 0xda07bc5130cfe) (w 0x3341ac408d811a 0xbdc245831b073e 0x29c36986f5000a 0x11c403b40cd812e)) (q (w 0x1d406183190642 0x111c058847906b2 0x84c1c48145048e 0xd2c1a6864d0d92) (w 0x144c33f853f0c62 0x158423b80730ab6 0x80437e855902c6 0x5641e840758866))) (q (q (w 0x19840e1808280ef 0x51403484a902a6 0x1b4c232847f0402 0x1a4223821080d3) (w 0x1dc17f84790872 0xe7c16e845f026a 0xc6c18c83230642 0x12e41a383890396)) (q (w 0x140c29f848508d6 0x156c289867f0abe 0x11a437a855902c6 0x1d404b8465093e) (w 0x1cc36982010dfa 0x1a6219856108ee 0x105428984b9022d 0x158423b8073012e)))) (q (q (q (w 0x1bf403a86f508b2 0x10cc2ad85590402 0x2c629983a28107 0x16ac2fe82550521) (w 0x74c0df825b0c3a 0x5140be81770952 0x11dc25c86d30422 0x3f619083230402)) (q (w 0x54c33081c30301 0x3f4107824f0986 0xbfc08d84790872 0x1dc055804500a6) (w 0xc840b0835905c2 0x2c4177831b0632 0xd2422f81110106 0x105427c845900d2))) (q (q (w 0x1d404880970dea 0x12e401580030da6 0x140c29f863108d6 0x144c01b867f0abe) (w 0x158423b80730ab6 0x80437e855902c6 0x1764015c08d0866 0x14e04a80a2806f)) (q (w 0x682034c0c30aa5 0x187420940738c3a 0x20e30e827680eb 0x952046c61d0cd9) (w 0x187434240958c3a 0x28e30e8686812f 0x1a4a058c61d0d29 0x187435840fd8c3a))))))))) (q (q (q (q (q (q (q (q (w 0x2e30e800a821f 0x7c2088c61d0a95 0x187400641178c3a 0x3e30e800e801b) (w 0x199a08dc61d0c49 0x187414f41358c3a 0x4ee30e86488273 0x44a0a0c61d0ded)) (q (w 0x187426f41138c3a 0x4de103813682b7 0x22636980890911 0x11640ba802b0bb5) (w 0x1c22015c175006e 0xde32b864f04c6 0x1412029c0530699 0x340084177801e))) (q (q (w 0x161a008c00b001e 0x1c9a0bec02b0006 0x28437f418183fa 0x61e0f68094830b) (w 0xb720c7c2010df9 0x1bd20c8c31b0632 0xfec2084195831e 0xac2e641a180c2)) (q (w 0x53420483c0834b 0x12e432141a787ee 0x23421985b70ac2 0x176c05285ab00d6) (w 0x6940fe829304b6 0x632035c5f10dfe 0x4ea0d2c2af00ba 0x4ee14a828f04ea)))) (q (q (q (w 0x6ae2e780a10b15 0x5de005800d02ed 0x1aa0d6c3710e09 0xdc429c406b8a7a) (w 0x70e15b8358836b 0x6820e2c0fb0b45 0x2942c441a186e2 0x70a0e6c59d0b0a)) (q (w 0x1b5c36541c38196 0x27c1678470839f 0x32431e80ef015a 0x11a404f8744815b) (w 0x4740348223005a 0x12542898631015a 0x15842ad85590972 0x2b606481cf0866))) (q (q (w 0xe0c077c3970e75 0x50402f84f083a7 0x3d61b883b301ea 0x72c17b80ad0e11) (w 0xc6c03583770712 0x2f43a240ad839e 0x73e05b86ce8283 0xc1429986f50699)) (q (w 0x7961bb87090746 0x7920f3c4a50291 0x64417182dd004e 0x157c281855b0a26) (w 0x64600c8462804f 0x1934232824f03cd 0x9c1a382a5097a 0xc64219856108ee))))) (q (q (q (q (w 0xe241bb86d30e12 0x11240ca8212804f 0x8041bb839f05ee 0x10cc2b084770da6) (w 0x9fc03941e58712 0x196c30c41e78502 0x1ac1c6805683d7 0x1bc43034057890e)) (q (w 0x30c01381ed8bce 0x18c418d83590156 0x63c0f285590e12 0x17341bb85db0866) (w 0x166403583890056 0x9e2ff8057015a 0x18aa02bc2410145 0x29c0444027804e))) (q (q (w 0x22605e870c80d7 0x44a056c0190381 0x22c02941018202 0x131a029c3870566) (w 0xd240458715086e 0x17a20e0c2b30396 0x2b410b41cb8dde 0x7963798604815b)) (q (w 0x8a20f8c27500e5 0x1c3405580b70ac6 0x9c2cc80890bca 0xad40f542078be2) (w 0x7ae01585cd0562 0x7ac1aa80f70a39 0x11a40e040f78bca 0x63c10085ff014e)))) (q (q (q (w 0xd542ad85130186 0x3dc21985590c62 0x176c38680ab03da 0xac2e68207004e) (w 0xd2c1c2808a814f 0x18c41aa80a7069a 0x30c2ad85590a26 0x7b42ff80f70866)) (q (w 0x9c2ed870d0156 0x18ac01585cd040e 0x71c09e40278102 0x22e0b482268103) (w 0x402053c459004d 0x7d404140d181a2 0x7c207bc28f052a 0x1ad4013410184f2))) (q (q (w 0xd3400982de827b 0xa9438c4013854a 0x7ae14b86648383 0xb7a0f6c0d109f5) (w 0x18c415b8359004a 0x962af85030ab2 0x140c2ad85130025 0xbfc38340138abe)) (q (w 0x7d6377861683e3 0x1aa103c0d708b2 0x1b0c1a683d10052 0x140427f85130a7e) (w 0xedc15a833305ba 0x116422685b5040e 0xe841cb813d01ca 0x178a035c383004e)))))) (q (q (q (q (q (w 0x74c035820788b2 0xad40fa406b804e 0x7d6376834883a7 0x1740f6406b80d6) (w 0x7142d780d701e6 0x244052805901f6 0xe841cb813d0a6e 0x166013806b0706)) (q (w 0x7d202ec09101e5 0x7d41c180ef00b2 0x17741cb811480b3 0x3bc0d5853681df) (w 0xb8a02cc06b00b2 0x9406683030cf6 0x44c08280f50b8a 0x2941c1859b01a2))) (q (q (w 0x140c1a683490122 0x15642af85130c62 0x16b421980d70ab6 0x164001817d0b82) (w 0xe841cb813d0056 0x16d2001c0270732 0x79c1144025814e 0xc15080d7034e)) (q (w 0x9601383a1004a 0x178a02cc1fd0119 0x19e2012c025014e 0x7e400a80190332) (w 0xbdc1a3813d0e8a 0x9c1ce8399060a 0x158423b8495052e 0x1564318855b0a26)))) (q (q (q (w 0xc1439985970866 0xa5c013839d0732 0xe05380250006 0x4f400181850b2d) (w 0x172a001c0a7004a 0xe0158003014e 0x1cca00ac63306a9 0xc386401983e2)) (q (w 0x4d42d440258156 0x52066c1cb00d7 0x11406681e5056a 0x244052802501e6) (w 0x11740538003027a 0x2ac0e94015804e 0x18c41ab80ab03ca 0x541a6851b0a22))) (q (q (w 0x29c2f180a70006 0x14dc05085968007 0xe00180a7027a 0x69c149827504b1) (w 0x4ec035810d03fa 0x29c01382a1032e 0x6042da40038006 0x29c00185e2802b)) (q (w 0x960d481488007 0xac00184590b95 0x11c40f84003804e 0x1812053c2a50382) (w 0x2460488597035a 0xb74238830305ed 0x157c28181c10026 0x85418281908027))))) (q (q (q (q (w 0x1c0c2e240cd869a 0x3342dd809101a3 0xac1a883830026 0x144c23b86d3031e) (w 0xe741cc839708b2 0x2ac38d80690ab6 0x9c228821f06a6 0x10cc2b084b90402)) (q (w 0x172a009c13d0006 0xd2c0e080ef8122 0x1c6c05580130692 0xe742288069043e) (w 0x63c100802b0732 0x12e42ad85130da6 0xc09e84330ac2 0x62009c02708b2))) (q (q (w 0x17402282e30606 0x140c1008195068e 0x1c4c05584590abe 0x156c2898053056a) (w 0x63c2ac863106aa 0x1b4c009870d0186 0xc09e80270866 0xad4053834d0b2e)) (q (w 0x1b4c0c782010e26 0x9c22c855b0a26 0x156431883550112 0x4c38680c30866) (w 0x33200cc003027a 0x144c36982010122 0x14c068817c80a7 0x63c01583830032)))) (q (q (q (w 0x11642b084770ab6 0x2ac2198089004e 0x4f4009870d0186 0x5bc07740198006) (w 0x2ac00c83490696 0x4c04483550e1a 0x1564289863108b2 0x10cc0c786d30ab6)) (q (w 0x9c09e80030402 0x61c04b40038056 0x94428a40138276 0x188a00cc67f071a) (w 0x1662001c0030392 0xb9a013c5ab0136 0xf6a015c33b0556 0xe4428540538836))) (q (q (w 0x1a62a186ca80bb 0x1d12044c3ad0a15 0x144c249809188e6 0xa5204bc4db09ba) (w 0x3a053c10f0366 0x142a061c3910726 0xd0c03a40cd820a 0x172068c1a1036a)) (q (w 0xaa41e0405d8726 0x12407640ef880e 0x124c28b87448093 0x18bc26684d50c62) (w 0x116c31340f38142 0x3ee096867281eb 0xcf42144105871a 0x3ce05e80f28227))))))) (q (q (q (q (q (q (w 0x4ee02282b105d1 0x1c6a09ec4090851 0x5be04b8241051a 0x16a2079c0bd01e6) (w 0x14c41ab417d812a 0x3360668126830b 0x153a0c3c1e70459 0x2b63298513015a)) (q (w 0x4820c7c25b0cd1 0x2942d540ff81fe 0x646041828e8243 0x4dc0cac14705e9) (w 0xc5c28c85110972 0x11dc1098215028e 0xbfa09bc2010a32 0x4b431f4199896a))) (q (q (w 0x6120d5c0b70742 0x13120c2c3a104d6 0x10641ee41ad8086 0x70620c8426836b) (w 0x61610080c90309 0x34e08080d30451 0x7161cb83830b75 0x18ba0e5c27b0b65)) (q (w 0x85a012c571004a 0x145c0a041d3899e 0x135431881630926 0x506100862f099a) (w 0x5020b1c3ad064d 0x6d20a0c0a10da6 0xcdc0e041b58586 0x79620c85688383)))) (q (q (q (w 0x8420f3c4190db5 0xdac07141ed828a 0x3be1fa80ee81c7 0x79a0dac3f10369) (w 0xdc406841e787e2 0xdb41d5804081a3 0x6ae04d81aa8083 0x2220f8c0550ca9)) (q (w 0xcac01f4089874e 0xfe2dc865b0dde 0x2f4034842f0a41 0x7d609085da80d3) (w 0x18a20fcc33f0111 0x1862106c5b3030a 0x1baa107c5cd07ca 0xd40ad4211866a))) (q (q (w 0xd60cf841b03de 0x2120adc41b084d 0x1e40954117822e 0x75c0394079875a) (w 0x75e0b48528833f 0x84a0f7c3a70b75 0x47c23442038406 0x9a40a98660842b)) (q (w 0x55e065815682a7 0x3ae07584cf0dc5 0x8041f281590e01 0x2dc04c863e8437) (w 0x32433586428447 0x144301422b84d6 0x67414142338afe 0x74c07842358336))))) (q (q (q (q (w 0x88e096822283a7 0x8aa11bc0990dc5 0xad4034422b8742 0x19d40f8406982b2) (w 0x1a61f380688487 0xd520e0c3f10381 0x35c11442498532 0x30410a40d784f6)) (q (w 0xfe417640c186ae 0x13cc259421580c2 0x18641f186068497 0x94e13a823e849b) (w 0x186a0b3c1670865 0x10641ec41c98392 0x7260e4862284ab 0xbe419e81d9035d))) (q (q (w 0x134422541af8336 0x944052838d0426 0x16cc0c285d684bb 0x145c048425f8bc2) (w 0x1b4433f40918926 0x8140564261814a 0x8160988166815b 0xea41b582c106c1)) (q (w 0xa7409c804684d3 0x34007800b0022 0x1b34330401186d6 0x9c61fa82ea8273) (w 0x7b211bc251046d 0x25414741ed849e 0x9de1f2843284e7 0x1962140c30d0769)))) (q (q (q (w 0x1052142c36d01b2 0x1c92049c093013e 0x944130428780aa 0x956165825484c3) (w 0x90a144c1590ced 0xebc1b242438402 0x7a602a81e88517 0x59a146c7230c31)) (q (w 0x14f42f8429780aa 0xa6e1d283648533 0x62214ec45f0c51 0xb14023429f83fa) (w 0x9842168018808f 0x44e20581128547 0x1ca0f0c1e100fd 0x10a421381bb03be))) (q (q (w 0x1ad42eb41df8472 0x107c0f981d8854b 0xade04a8290854f 0x1da153c2a70851) (w 0x37c1b240778562 0x28c0f980948573 0x19c40f8408d811a 0xfd419e86a28147)) (q (w 0x37e06f836883e3 0x9520f0c33103c1 0x7fc212425587da 0x8c18882ae857f) (w 0x8e40d8819e8047 0x8b401c8122833f 0xe9c0bb40398206 0x4fa108c2110363)))))) (q (q (q (q (q (w 0xfa430342c18592 0x116430642c98b9a 0xb5e22c8506859f 0xc5209fc2cd027d) (w 0x92c04040218042 0x2642de420b8416 0x87c04082208497 0x1bbc16883668103)) (q (w 0xdc434d40e181c2 0x11e1b58046859b 0x76a0cfc19f03bd 0xb410540db81b6) (w 0x76e1f381e8805b 0x30201ac19b0069 0xf8c30b40c18492 0x6940d341df8c0a))) (q (q (w 0xc6c01641a5829a 0x165c05085d8805b 0xd5c0bd802c834f 0x123c28e86550d96) (w 0xd2a016c0bd0006 0x194c289862f0892 0x25c110821f005a 0xb605e80a10402)) (q (w 0xf84392813b06b1 0x4ee28e848f0006 0x1a620bdc1970531 0x3442cc41e981a2) (w 0x17920f4c1e90417 0x176c311862b005a 0x114437c402d8da6 0x2f42b88475099a)))) (q (q (q (w 0x1ad410382498142 0x22e080808a85b3 0x17c216ec2d9032e 0x18ac016829d0116) (w 0xb540a1814d05ba 0x17c2045c1e90786 0x5a4315829d053e 0xb5400183e1005a)) (q (w 0xb7604581e90786 0x187c00080970101 0x8040d484590292 0x81c05080bd0282) (w 0x129c36986b505b2 0xfac2a284ad0a8e 0xf0c16a800302ea 0x65a000c2dd03d2))) (q (q (w 0xb740008169053e 0x600183e10116 0x4542dd81a70ad5 0x1aa045c351072e) (w 0x3ba035c5d9014a 0x22010c4070042 0xef4116823f0212 0x85c0a781010482)) (q (w 0x1b140a181fb0236 0x40411340098782 0x840bb80090812 0xd341a582a10706) (w 0xf841a886530a26 0x2603585d90686 0x1a440c381fb0279 0x14741ac83550156))))) (q (q (q (q (w 0xac40cb84590012 0x41a1835107be 0x260f3800307c2 0x1a440c8823b0251) (w 0x8a40558357072e 0x4a608083510a3a 0xba41e0801d00c5 0x144c1a682a104de)) (q (w 0x7fc08d807d0252 0xf4c035817303f6 0x5b41a18197083e 0x79c00183e10582) (w 0x16d2031c0010012 0x41c129412983de 0x31c0174095812a 0x147c1d380710b6a))) (q (q (w 0x13d41aa8381083a 0x2b40f581610576 0x85c109814702fe 0x17ec30f823f0482) (w 0xe0c329822f06ea 0x144c1a6834b060a 0x6ac1de8596805f 0x42408585b50a0a)) (q (w 0x2542d48043005e 0x65c03581010116 0xb0416a86530a26 0x176400085cb02a2) (w 0x1cc0f3840702ee 0xf840b680630812 0xbf2004c0090006 0x4ea017c3bd01a6)))) (q (q (q (w 0x42409380ab077e 0x165c0e785b5074e 0x40404a85a9005e 0x1cc004848f032e) (w 0x18c203840902ee 0xb040b683430bb2 0x11640f3800307c2 0x10e10883b28013)) (q (w 0xd240d383830e05 0x5e41044063869a 0x55c23b864d026e 0x1ae10085190972) (w 0x69c16681b10229 0xa84154806300d6 0x6142da861f0006 0x30c28240638bb2))) (q (q (w 0x16c2d4869b0776 0x69c0528371077a 0xf0c1a1800300d6 0x187c00085cb0da6) (w 0x242f181850b6a 0x10a035c4590bb2 0x141416180c30042 0xef402d826f0b52)) (q (w 0xd0c0d380a506e2 0x882038c5b50bb2 0x2f4124809702f2 0x10a045c2010006) (w 0x84045859706e2 0x1ac038834b0706 0x17640c285b500c6 0x11642e5861f0bc6)))))))) (q (q (q (q (q (q (q (w 0x1b4c00083c30686 0xe9c1db40098012 0x16ac10082608087 0xd2c128853480c7) (w 0x18ac2ed81f50b56 0x50c1c1839300d7 0x15a415480ef0042 0x24000834303ce)) (q (w 0x1cc08d813c8043 0xd0c14e85f1012a 0xc1f0816d0c56 0x1662038c0090042) (w 0x7ec2fe802f0496 0x101424a817f0d8a 0xa8c2f8851900d6 0x16ac22f867f071a))) (q (q (w 0xf8416085db00e2 0x18ac00085cd0006 0x1662000c0090042 0xb61e182d5005a) (w 0xbe08a837d0e05 0x240008021005a 0x261c880428003 0x504050844904f9)) (q (w 0xe441db85db072e 0x412010c62b0686 0x39401085ab004e 0x82c2f280c90c56) (w 0x11dc11b85da8043 0x16642d586810a32 0x18ac1a180d10012 0x83c2f280210b6e)))) (q (q (q (w 0xf9430b40218006 0x1a6406884590b96 0x82016c0010006 0x1762021c001040e) (w 0x9f2035c459030a 0xe0c04b821f08a2 0xa9409481cd0402 0x3941a183510012)) (q (w 0x1ac2da861f017a 0x84016804308b2 0x1bca004c6d30002 0x172c10a80218a1e) (w 0x165c1f28371077a 0x1a5a016c3430c2e 0x2401682ad0042 0x1a5a010c0030002))) (q (q (w 0x2401680210342 0x83a010c0030002 0x24016802108b2 0x3ea010c0030002) (w 0x9c2db838d016e 0x17c400981810b56 0xc22c820f0a7a 0x8407280090002)) (q (w 0x540d585a8804f 0x5629e85ef0026 0x18ac30b83e50b96 0x240008003004e) (w 0x542cb40098042 0xf942e5862b01a2 0x5600180010c2e 0xedc0f883ad02ed))))) (q (q (q (q (w 0x1ac2da819703fa 0x241a1834b0706 0x430b83e50b96 0x2600a85e30006) (w 0xf942e580d1034d 0xf1411040218006 0x176405e86cb0402 0x12e431880d10b2e)) (q (w 0x8400485190a22 0x430b83e50b96 0x18ac00a85e30006 0x4740ae82308013) (w 0x19cc13e871b0442 0x284224824f012e 0x2f42ed82010282 0x117c2f286190c46))) (q (q (w 0x1b4c00480010b32 0x186200ac00908b2 0x101415140218002 0x4c21485db0b56) (w 0xf8429e85f103fa 0x173400483430006 0xc01083e5002a 0x83a009c00908b2)) (q (w 0x4001845901a2 0x1792000c0130012 0xfa004c351007e 0x26004820706a2) (w 0x1b940d380f30b2d 0x116430f819703fa 0x1b4c00183e102d6 0x5ba009c0010012)))) (q (q (q (w 0x5605e81410142 0xa640fe86e50b32 0x188c369800307c2 0x5ac00080090026) (w 0xfa42e540098266 0x2422c80138c0a 0x2416480030002 0x14c2004c0010006)) (q (w 0x32c0e1820104b6 0x7f42f285db0526 0x181c1f485cd03ae 0xd4429e84590be2) (w 0x24000800307c2 0x2040cc84308043 0x80404b8091088a 0x176c05e80a10282))) (q (q (w 0xfa42e681d70bca 0x116430386230bfe 0x400183e106a2 0x8601080090786) (w 0xcfc01a81a500e5 0xa4c0cf82390672 0xfa42e681fd052a 0x11642f886070b32)) (q (w 0xd4401083e10a7a 0x692010c0010006 0xa4c087819f067e 0x16d400a859701ee) (w 0x65c0fe85d9030a 0x18ac00981d70bc6 0x24010861f0bf6 0x400183e106a2)))))) (q (q (q (q (q (w 0x93422c81de8013 0xc00080090027 0x38c15480108003 0xe1e1804704aa) (w 0xda004c2510c89 0x8841ab831b038e 0x136431886cb0e36 0x3b2008c0bd0402)) (q (w 0x1a2200ac04b013e 0x1842010c3ab0502 0x9e1b6860b0002 0xb61da830d0771) (w 0x104201ac0510b01 0xe441c0403780ea 0x10e0008626807f 0xb4a025c0a10e2d))) (q (q (w 0x6840a7406b87e2 0x3bc15483bd035e 0x4cc2eb407187ea 0x12605c804880eb) (w 0x206028812f0aed 0x10ca01dc32d0075 0x1164308408b8272 0x10c30540978c26)) (q (w 0x133c125409f8c22 0x28413e40ad8012 0x31e1c6859e8187 0x65432680e70305) (w 0x2e425c846b08ee 0x86c2b08265015e 0x2be0ac84330116 0x2e6093832f0245)))) (q (q (q (w 0x32e1f882c5058d 0x44a027c04f0495 0x1ac01540d183f6 0x1c1b8805f0822) (w 0xb3a003c2ab05f2 0xeea015c0970002 0x27a02fc3b906fa 0x1164303406b8056)) (q (w 0x6cc08040978c0a 0xde1a18036813f 0x5141c483850021 0xa1c12180a3091a) (w 0x28405e80430da6 0x1b8431a82868023 0x4b407540a3816a 0x96255802481a7))) (q (q (w 0x136026809d01d9 0x8da040c0b50101 0x173204ec56f0aa2 0x38e2e485cb08b2) (w 0x18a2073c3ed0851 0x3b630780eb84be 0x9c2079c2010db9 0x99c26140f78686)) (q (w 0x105424580cf04c6 0x51410b4005800a 0x85c0df8728819f 0x416028824a81f7) (w 0x8041108153036d 0x10a418583c0820f 0x9940834109880e 0x76c0a381450cc2))))) (q (q (q (q (w 0x133426984d9096e 0x42e2f98602820f 0x18a2087c3910db1 0x10bc2b340f581ea) (w 0x156425c853f043a 0x2ac39241138ac2 0xac41e48362823b 0x44e0ac81128247)) (q (w 0x1314206826d08ad 0x68c0fd85c90842 0x52c377840507da 0x47c21a80ab0032) (w 0x17dc30d862904fa 0x18c428c8477014a 0xe3433f85110aea 0x1ae430a804304a2))) (q (q (w 0x169c33f85110c62 0x1d43418043026a 0x45a08fc0010bc2 0x142c033834100de) (w 0x3e4194807f01c2 0x6740cd836d0536 0x46416a80dd0296 0x1bc1b680da80df)) (q (w 0x3741b6801a80df 0x47c2f0860f00de 0xbec1ca832480df 0x5540d640e185f2) (w 0x47e1b686bc822f 0x1902094c45b0085 0x3ca014c6610052 0x2fc0ca413388ee)))) (q (q (q (w 0x19343208029048a 0x1932014c26b01e6 0x142a09bc4330ca2 0x4cc2c24139874a) (w 0x10cc23e85610b22 0x144c2b541338402 0x4f606c81268277 0xec20a0c18d01c5)) (q (w 0x407640e181c2 0xbc070400186a2 0xcfc2d240e1822a 0x197407140ed8726) (w 0x5260fd81bc828b 0x17940a9c6d50add 0x16602c80e282ab 0x10a0abc3fb01c5))) (q (q (w 0x9fc01c41618d02 0x1636980048073 0x38a0b5c1f701c5 0xfdc071416f83fa) (w 0x5de1f780e282e7 0x38a030c06101c5 0x5a4071416582ca 0x5360a680e282d3)) (q (w 0x38a0bcc18901c5 0x5d40b840e38316 0x53e0ba814e82e3 0x1412033c17500cd) (w 0x5bc071417585ae 0x60611c825882ff 0x17e20c1c1690449 0x26c102417582ea))))))) (q (q (q (q (q (w 0x24e049834a8137 0x10a209cc3a90271 0x18a20c3c16f02e6 0x61a0c4c63106b6) (w 0x2120c5c33f080e 0xf5a018c0870062 0xf606e8225007a 0x38a0b8c1d502e1)) (q (w 0x80a071c16902ee 0x198c396418d848e 0x4da0c8c0bb057a 0x7b40028147002e) (w 0x12e410081590e46 0x10cc2b0847708d6 0x9da002c0bf018a 0xb2c1ec40178e3e))) (q (q (w 0x14a05fc56903ca 0x191a029c17702ca 0x14fc2b084b902b2 0x9ac08981230ab2) (w 0x10a2062c5610972 0x44e0b9840902d6 0xccc1a2803505c1 0x48e1a28580806b)) (q (w 0x165c2f181530b69 0x9dc2778286826f 0x51e30b860b0b2e 0x5ea0a9c29302f5) (w 0x2c0ba4165828a 0x5a005c00f001a 0x164c2c281cd071a 0x9a006c5970b22)))) (q (q (q (w 0x16d2007c36d0056 0x18ac30b85e3018a 0x1794031860c802f 0x5e219801708b2) (w 0xae007813d0026 0xaa031c69f0c19 0xb4005868d06fe 0x1ac007868b076a)) (q (w 0xae0bd815302de 0x18bc2b280c70bc5 0x340e6828f0482 0x156c23b802b04e6) (w 0x5bc0f986e70ac2 0x25c031817b02a6 0x16d41358722801b 0xae31586170bc6))) (q (q (w 0x56414486010009 0x179430c85b70402 0x12e401584590c46 0xeac0b286e70ac2) (w 0x1ac1a88013001a 0x1a3412c4005812e 0x10411c800b046a 0x3c14a868b005a)) (q (w 0x360bd816f00d6 0x4c0bd808d026d 0x57a062c00504b6 0x63412784490aae) (w 0x2842b8862f02ba 0x1664100808b0aaa 0x116431185e50c32 0x15c099408b8da6))))) (q (q (q (q (w 0x22c2f18137018a 0x156c25c84770a26 0x5ec00684330ac2 0x1412d80630026) (w 0x36401d8124818b 0x1a341bf8017050a 0x1a2c1da802d0016 0x3140358013001e)) (q (w 0x178c0578596802f 0x22c315861f0c2e 0x12e423b8513002e 0x31437385610ab6) (w 0x25c03186d30026 0x5ea00bc00504b6 0xea41d2800b0316 0x1792045c06b002e))) (q (q (w 0x12e40158459051a 0xeac04586e70ac2 0x1ac002825b002e 0x2a2002c075012e) (w 0x1abc00d82d1011e 0x3c06e80db0d16 0x140bd813500d6 0x4440dc8086802f)) (q (w 0x1140288581068a 0x16d4052812d02ce 0x4d404b80130b52 0x1592015c00502f6) (w 0x73422c85ab071a 0x1a74219855b0056 0x54c080827b002e 0x4c0bd816f026a)))) (q (q (w 0xf2028c063000a 0xf60358005001e 0x18ec15b824101f5 0x16042d481ff010f) (w 0x22e059812f025a 0x4ac01dc03b01bd 0x22c2da808f8756 0x69c0a382970156)) (w 0x1ac0e4801302f6 0x1b4c2b08477000a 0xf434e80630dce 0x54c051012e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,100066162040917),(1,15503909065),(2,126457260458105),(3,963883033689268357),(4,11363757328498918924313),(5,14631420108),(6,8191214656321695457320),(7,14563876985),(8,262469585601352522006712885273),(9,126457259958377),(10,10330559509787341668357),(11,126457260220537),(12,4612235516961259692061),(13,118757524684933),(16,118761685885087),(17,13423386765),(18,1000348642166891808214816595972),(19,119307280285817),(20,3457034754751937762098305753108577007054331924),(21,38219361796544247379951072081785298969),(22,14899937485),(23,14698487961),(24,936845489248239751),(25,127558852092039),(26,99139628505925936216588313),(27,1044953874296266888),(28,62266579616683123390202000),(29,69521425950593787916181647),(30,1035937878209929337),(31,122060488810650),(32,14429708441),(33,8322211925),(35,127008023060676),(36,10330505474288394600455),(37,28412966877247718599942169),(38,10330505473188882989061),(39,10330415394599534272529),(40,1035937873578598440),(41,15503581224),(43,12953313341),(44,106113543675944),(45,127007083143303),(46,121509860581496),(47,14698610896),(48,110511187370024),(49,991316),(51,7379346223155702169641),(52,3800421132487614603289),(53,1753209),(54,7674638263315883761806),(55,58336316040571102230396959),(56,126457596158105),(57,12483674284),(58,52),(59,108206203155103788065808425),(60,932349587141869713),(61,51177427936563469212387987540404125700),(64,36573843294902875569987601),(65,106115691282591),(67,3434577490133713921029288822222264362414014470),(68,122609238007928),(69,28136058799166743424500831746839096031248094781460),(70,12953313437),(71,69521167628617264013762710),(72,1062184593451192374615928389652),(73,122416283436329225825755142),(74,8080543201829485658269),(75,13422764104),(77,36573843348931777044553736),(78,37781219506949420338094105),(79,869299744128032933),(81,314462462345625762575249825817),(83,106114684592287),(84,8486403098293794971701),(86,37780887443024900887027720),(88,12953551031),(92,932349587141902486),(95,8560329701576352039038),(96,14648255077280829923332),(97,28413151353713248545480726),(101,8523368657784785150085),(102,549707644649546348882117705848),(103,11363464594522804396052),(104,1044947826982265005),(105,148569429399759833485304578068),(106,1040449724912705683),(107,106115154305177),(109,972895729294188679),(111,999917328065290399),(112,7969957320674306654361),(113,1040432131048800296),(115,129757875929264),(117,100066162311255),(118,118211258589337),(119,13758963876),(121,11363577188362450542621),(122,983105),(123,118760746303624),(126,106115489849489),(127,389329884951174371177438964367626783047694),(128,106115691372716),(130,10330505473189151449105),(131,420610109158903482080714641909616730226713),(132,127557107581092),(133,84632186611108023470596116),(135,122060488810641),(136,106115490046097),(137,13960060968),(138,14899814553),(139,419245490406791952519344049422618696253446),(141,12953534641),(142,10330856771553883004936),(143,122060220588185),(144,702630816807034901),(145,14026768400),(148,69824827531329),(154,12953510045),(156,122609976574072),(157,229263006146580),(159,1044962121572868231),(160,1044931881580167208),(162,12953567272),(164,8707732500884695056524),(165,106115154411670),(166,11611185192),(167,94569074032681),(170,450648259927776755169659969561),(171,15638011944),(173,1044962121103048879),(176,1531271707766267929),(177,972891331717488790),(179,4464580457792821952520),(180,127005875298344),(182,127558852468911),(183,12953460776),(184,819752450168766505),(185,1908776),(187,15638257704),(188,1044931881714614312),(189,1572985),(190,869298643609288732),(191,1044941227563221032),(192,105016045437084),(193,1040435979809374248),(194,572004985123282975),(195,129756332302376),(196,124826018557706747854970905),(197,13758898216),(198,1387177408666705940),(199,106114683756605),(200,3800421114893415120903),(207,127557309030589),(211,83571205906453),(218,127007486189734),(224,127007486189744),(226,117657945497693),(228,107),(229,869299743724863518),(233,18135842811238431282331656),(236,131407076245678),(238,1540281106178498585),(240,131402243891334),(252,122609573552248),(262,711634717661126709),(273,3468379728164115685401),(277,4685864846376405737503),(281,900799098364567561),(282,105015575683230),(298,15503909071),(299,27808429941757935089778696),(302,37783433354946639397535773),(304,562996686222671901),(308,14430101705),(322,118210788843673),(323,84627943648308485461057558),(325,986407080079646870),(331,36573843294895179055702036),(333,120411020517526),(337,563009332753899549),(339,8707908164362255843521),(343,112163609419908),(347,869299193499730077),(348,999917878961954975),(351,130857722978449),(505,4464580473187864035348),(513,1648378493358686254),(519,314470321470415540720478142508),(569,3514711),(571,3547445),(584,10367822327740365086728),(585,3514649),(586,3547417),(589,3514655),(604,3547447),(620,3383607),(641,3514697),(645,119860593524856),(649,3416405),(651,3514709),(671,3383655),(689,869299739899117598),(690,229254349103124),(698,3383679),(722,120960709165209),(762,968378385771577503),(764,80273342496888),(766,106114751381520),(791,11363577188362450542617),(792,3383639),(795,1265545583842967574),(796,38386530966984125631946777),(799,3468379716618840883220),(800,1396149973036736534),(801,11437373172956055117855),(805,14765719753),(809,3416373),(815,1540282755445891091),(824,154487558414356),(833,65977073721375),(837,14497276111),(839,120411020517533),(846,10201538584),(848,12214804534),(850,105561640116344),(851,15839338672),(853,106115154436246),(854,12885926008),(859,12685009052),(866,129757942980784),(873,67),(876,14899970193),(879,12953452607),(880,11437553313092724842521),(883,206716306792489),(884,1878068121399910453),(892,1860038328989442073),(893,999918978540863644),(895,544992735691186196),(903,14899847325),(909,11437373172956055117849),(910,1540300897387798553),(913,11437445230550093045801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2556423,get4 s2556423 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2556423 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x160c2fe80870b55 0x21e059812f025a 0x2ac043808f0b6d 0x284143816708b2) (w 0xf434e80550152 0x1ac0e4801302f6 0x158423b8495000a 0x18c02886e70da6)) (q (w 0xcc40ec403d812e 0x1b61a282bf00da 0x9ec080802b00c5 0x1401e82750236) (w 0xae00b869d02f6 0x4b42c1806d0b55 0x11642b18409025e 0x15401580a102ce))) (q (q (w 0x40408d80170d3a 0x14401e827904ea 0x4c04b817b00c6 0x1603a80050432) (w 0x2c1d2811f0019 0xa54149819f067e 0x140bd817702de 0x3cc0be400d80d6)) (q (w 0xa3c149824103e6 0x1b9c2b086a108ee 0x1a2c006809700c6 0x1a740bd802700d6) (w 0x16a405280288027 0x842d285b50726 0x2ac14d800b067e 0x1a84009825b0c82)))) (q (q (q (w 0x11dc25c861f0da6 0x1a2c00686e70ac2 0x18c34e802700d6 0x212009c62b012e) (w 0x19c0fd81b9068a 0x6c0a586ab00fe 0x36c02080b101f2 0x1a2c006801301ba)) (q (w 0x1a74013817b00d6 0x1a3c076800a8027 0xe3437f40178d16 0xfa400b85ab0242) (w 0x18c007868b001a 0x116434e809700d6 0xd4089400d8026 0x20c05583690562))) (q (q (w 0x96c2da86410756 0x12e428182910dc2 0xfcc2b0855f0482 0x1ac31580970866) (w 0x340728063034e 0x3e100817b02de 0xd3c09382db0239 0x160436c838306fe)) (q (w 0x145c37081050b6a 0x133426a84d90926 0xadc12085a90c5e 0x18ac04b817b0522) (w 0x4e00680e5034e 0x4b42c0810f0b51 0x50200dc639025e 0x7e1e082af003e))))) (q (q (q (q (w 0x9e041814d0812 0xe94009801b0b6a 0x62c12a800b00a6 0x18c315800d001e) (w 0x5bc002817700d6 0x27c0bc400f82f6 0x178c0b480b10526 0x5bc0028177001e)) (q (w 0x15c2da400f82f6 0x5ec35080a30c5e 0x1b9c2b0847700c6 0x18ac04b800d001e) (w 0x1f409d86d88027 0x22c2da83ab0256 0x3940d3861f0bf6 0x48c214401b8156))) (q (q (w 0x16d408d8409025e 0x6c13d82750202 0xa1c009816d027e 0x15842ad849508ee) (w 0x1b9c14b83ed04aa 0x18c0d3800f07d2 0x394002817b00d6 0x16aa007c00d012e)) (q (w 0xa4415b824101a6 0xfc2d54013816a 0x96c141809d047a 0x11640bd81190026) (w 0xd142c140138d42 0x124c0c3801b820a 0x18bc15184d5080a 0xa4415b82410b56)))) (q (q (q (w 0x3c22c800d012e 0x16dc013817b02de 0x2fc02983a50026 0x1ac03180a10316) (w 0x5dc0078459001a 0x1a840bd816f000a 0x16dc09681d28027 0x50c05382510132)) (q (w 0x4d40bc80450b56 0x5bc009816902fe 0x34002817b02ee 0x1b7a009c00f08b2) (w 0x16dc04081550bfa 0x11dc00485ab011a 0x1a8437382010ac2 0x3c22c800d02f6))) (q (q (w 0x9e04b801307d2 0x1594214848f0035 0x16ac151838d080a 0x18c05083ed026a) (w 0x1164006800502f6 0x6e0138097001e 0x4bc116849101e1 0xeac1dd85b706be)) (q (w 0x2c19f870f0726 0x26c2d54029812a 0x18c05082550052 0x1541f4800500d6) (w 0x78c00680970026 0x11642fe811b03e6 0x6c0fd8101001e 0x1603a817b004e)))))) (q (q (q (q (q (w 0x17c1dd83130015 0xa9a006c36b04d2 0x2c187804707ea 0x9a4006805f0776) (w 0x141a1806b06d6 0xdc07b400582f6 0x3e0ab806106e2 0x5340a480230781)) (q (w 0x56408340138812 0x8e12780ce8037 0x169c013c38d0c11 0x4bc31c40298c4e) (w 0xac02c85b28057 0x15fc30481350bc2 0x16541c180290db2 0xae31480f50bda))) (q (q (w 0x17b4015818b0271 0xdac325402b81ea 0x4d42f040358706 0x18a404685b30146) (w 0xa430185950c12 0x3d42f680350056 0x9e01386268053 0x169c00bc36d002d)) (q (w 0x17d2013c029004e 0xa1a014c0df07aa 0x2842f080b50ce2 0xeac15c402b8b2a) (w 0x15fc1a28186806b 0x10d42258405020a 0x13542498251004e 0x80400484770ae6)))) (q (q (q (w 0x18a42ca85ed0c4e 0xdc02c85a6806f 0x9201bc5ed0c06 0x194c28980490126) (w 0x9ac26d8637009a 0xdc2d986e1016a 0x8042fb80270c52 0x165430186090142)) (q (w 0x2140f082be804b 0x4040dc81bb0062 0xd14088829304f6 0x10240d9801e8063) (w 0x95c055814b0026 0x18240b7818b02e6 0x4c41198099004e 0x169c0b780310afe))) (q (q (w 0x17b401285e1026a 0x3436240138b2a 0x5bc009834302ae 0x39c30a40138bda) (w 0x6c202834503fe 0x2b4004825d0afe 0x23431485a7086a 0x804304802b0b66)) (q (w 0x17dc30d80270bc2 0x4c02a85ed0c4e 0x6cc08440098b2a 0xec039800b0052) (w 0x4ac35b823b06fe 0x3f41db8079024e 0xd140ff83ab04f6 0x2ac096857f0b66))))) (q (q (q (q (w 0x123c143810b020a 0x17b4013810d0aca 0x180c30480a10012 0x169a009c0130b2a) (w 0x4d4004401b811a 0x17b400985a70c06 0xd0c00682a68013 0xfd42f6800304d2)) (q (w 0x19c408540038012 0x3d400140098c12 0x3603b82848007 0x10414a82350301) (w 0x16ca009c16f0526 0x1c8c135844f001a 0x3cc26684d90a7e 0x180c2f0801307ce))) (q (q (w 0x185430485a704a2 0x17b400186270c52 0xd403785b2801b 0x4e001836d0432) (w 0x364010828b0df5 0xb2010c36d0756 0x10340058457072e 0x54405583db0536)) (q (w 0x16cc135821d043e 0xfb431484350042 0x3cc26684d90aea 0x4c2f0800d0402) (w 0x189c34582510c12 0x169c00185ed06da 0x142a005c0f50c06 0xdbc017868b00e2)))) (q (q (q (w 0x17e2006c00b0006 0x3406a805b0196 0xc005836f0686 0x3a2001c003002e) (w 0x2e2bf82330262 0x169a006c09901a5 0xd142144013826a 0x18bc0b7818e802f)) (q (w 0x137426a80110e36 0x186c2fb85e10122 0x183c2ca80a10bda 0x7141ab40118006) (w 0x123428986310696 0x9ec0a28287091e 0x183c30480a10022 0x165400186030bda))) (q (q (w 0x40c05c80388023 0x8613d81ff0236 0xf3a012c70f0199 0x10bc2a08477022e) (w 0x58413085650a32 0x10c0508251071a 0x940fc83ba804f 0xf9c01385a700ba)) (q (w 0x185415a8163028a 0x2ac301861b0bee 0x2f42f0827b0176 0x17b430785950022) (w 0x9600183730c12 0x4c42bf81ff002d 0xe341518009080a 0x182402185950142))))))) (q (q (q (q (q (w 0xada004c0030c1e 0x5b400485a70042 0x9ec012818307da 0x4405580bd0bc2) (w 0x17b42ca80030c1e 0x1824130801a8013 0x17b42f082010c4e 0x7fc027857e8023)) (q (w 0x146420284950d4e 0x183c31381610546 0x51400985950006 0xada009c60904f6) (w 0x4c008401782b6 0x32004c5ed0012 0x8ac314400d84a2 0x183c15a80090b66))) (q (q (w 0x1232008c6030006 0x169c04c800b0312 0x442f081350062 0x242d980b70c2a) (w 0x180c2ca80030c1e 0x3fa005c5ed02de 0x1524201819303a2 0x197c22b80c1092e)) (q (w 0x11cc2bd804d03ba 0x137425c848d0936 0x9ac37082b30df2 0x10d405b822b001a) (w 0xcc032400d8742 0x38c0188179003a 0x18a400685e102d2 0x5bc00583c302ee)))) (q (q (q (w 0x16cc2ca80030c1e 0x180c2f686270012 0x1a400686288017 0x183c00485b30bc2) (w 0x180c31385950006 0x1a0c31f400b8016 0x16cc05b8099025a 0x1654001860f0012)) (q (w 0x2c09a85ec801b 0x402005c00d0b4e 0xfb400b84290812 0x183c004820c801b) (w 0x6430440118006 0x1b142028627086a 0x169c0b7800b02ae 0x17b400885e1026a))) (q (q (w 0x9b403d40118c52 0x63420784570892 0x11dc2bc80150046 0xe142918473092a) (w 0xe84061871d0712 0x2840c880b7086a 0x185400886090c52 0xc307861b0bee)) (q (w 0x189c00485b30b2a 0x15fc0ff800c8023 0x61402585e1025e 0xe8411185a70c12) (w 0x2c1a180110c52 0xc30780090b66 0x2607a85ed0b2a 0x3c0c58173003d))))) (q (q (q (q (w 0x8e412c81b30376 0x240b782950526 0x164075400b8bda 0xc30785ed0016) (w 0x1bc0e5400b81ea 0x8640048609028a 0x180c31386ad0016 0x2c00780088017)) (q (w 0x4a404685ec8017 0x9842d386290002 0x182402185e10402 0x1a92000c0030c1e) (w 0x864301800900de 0x183c31480430002 0x35c2f6400d8006 0x10c006845b0b66))) (q (q (w 0x24001860f0c12 0x53a000c6290002 0x1c1fa80ef01a2 0x116c2f681150112) (w 0x2431380010016 0x384003c6290006 0xc004800106e2 0x6d40b881c0801b)) (q (w 0x115c1e3861500b6 0x1ba4239857b06ba 0x190c26d84dd0972 0xec42f080c904d6) (w 0x116c2f6802f026a 0x1c2d983a1022a 0x240068627086a 0x183c31480010016)))) (q (w 0x3a80050006 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h41 h44 h58 h59 h64 h80 h81 h92 h112 h114 h120 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2556423 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u57 Z1239 57),(R u37 (R u21 Z2720 21) 37),(R Z4102 u127 127)⟩,⟨Z376,Z1596,Z3384,Z376⟩,⟨Z645,(R u37 Z1906 37),Z3653,Z645⟩,⟨(R Z1011 u28 28),(R (R Z2325 u105 105) u125 125),(R Z3916 u126 126),(R Z1011 u28 28)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1365 u28 28) u59 59),(R (R u120 Z2907 120) u128 128),(R Z4159 u126 126)⟩,⟨Z475,Z1712,Z3470,Z475⟩,⟨Z750,(R u37 Z1972 37),Z3722,Z750⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2401,Z3946,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1500,Z3129,(R u65 Z130 65)⟩,⟨Z525,Z1796,Z3522,Z525⟩,⟨(R u21 (R u1 Z849 1) 21),(R u112 Z2052 112),Z3786,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1130 21),(R u114 (R Z2590 u113 113) 114),Z4018,(R u21 Z1130 21)⟩⟩,⟨⟨Z187,Z1559,(R u64 (R (R Z3288 u48 48) u56 56) 64),Z187⟩,⟨Z558,(R Z1843 u44 44),Z3589,Z558⟩,⟨Z959,(R (R Z2217 u105 105) u123 123),Z3864,Z959⟩,⟨(R u85 Z1171 85),Z2647,(R Z4062 u124 124),(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u57 Z1251 57),(R u120 (R u114 Z2792 114) 120),(R (R Z4121 u106 106) u124 124)⟩,⟨(R u1 Z408 1),(R u64 Z1621 64),Z3424,(R u1 Z408 1)⟩,⟨Z660,(R u37 Z1912 37),Z3665,Z660⟩,⟨(R Z1037 u92 92),Z2346,(R Z3923 u90 90),(R Z1037 u92 92)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R u120 Z2911 120) u128 128),(R (R Z4166 u124 124) u127 127)⟩,⟨(R (R Z510 u90 90) u106 106),(R u114 Z1750 114),Z3491,(R (R Z510 u90 90) u106 106)⟩,⟨(R Z774 u80 80),(R u101 Z1995 101),Z3747,(R Z774 u80 80)⟩,⟨(R u21 Z1081 21),(R u112 Z2413 112),(R Z3959 u126 126),(R u21 Z1081 21)⟩⟩,⟨⟨Z150,Z1511,(R u64 Z3174 64),Z150⟩,⟨Z531,Z1801,Z3559,Z531⟩,⟨(R Z906 u50 50),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3821,(R Z906 u50 50)⟩,⟨(R u21 Z1141 21),Z2613,(R Z4031 u124 124),(R u21 Z1141 21)⟩⟩,⟨⟨(R Z272 u5 5),Z1571,Z3321,(R Z272 u5 5)⟩,⟨(R Z587 u44 44),Z1867,Z3603,(R Z587 u44 44)⟩,⟨Z971,(R (R Z2222 u105 105) u123 123),Z3871,Z971⟩,⟨Z1193,Z2667,Z4072,Z1193⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R (R Z1310 u28 28) u58 58),Z2824,(R Z4131 u126 126)⟩,⟨Z459,(R (R Z1656 u80 80) u128 128),Z3436,Z459⟩,⟨Z687,(R u101 Z1938 101),Z3707,Z687⟩,⟨(R u21 Z1046 21),(R u112 Z2359 112),(R Z3929 u106 106),(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1449 21),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),(R u65 Z115 65)⟩,⟨Z516,Z1765,Z3501,Z516⟩,⟨Z788,(R u101 Z2000 101),Z3756,Z788⟩,⟨(R u85 Z1104 85),(R Z2434 u127 127),Z3975,(R u85 Z1104 85)⟩⟩,⟨⟨Z159,Z1519,(R u64 Z3221 64),Z159⟩,⟨Z539,Z1814,Z3566,Z539⟩,⟨Z936,Z2170,Z3833,Z936⟩,⟨(R u21 Z1145 21),(R Z2619 u59 59),(R Z4035 u90 90),(R u21 Z1145 21)⟩⟩,⟨⟨Z319,Z1575,Z3327,Z319⟩,⟨(R (R Z591 u28 28) u44 44),(R u37 Z1875 37),Z3613,(R (R Z591 u28 28) u44 44)⟩,⟨(R Z983 u81 81),(R u112 Z2267 112),Z3876,(R Z983 u81 81)⟩,⟨Z1216,(R u120 Z2679 120),(R Z4078 u127 127),Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1341,(R u120 Z2838 120),(R Z4153 u127 127)⟩,⟨Z471,(R u37 (R u1 Z1672 1) 37),Z3446,Z471⟩,⟨Z724,(R u37 Z1960 37),Z3715,Z724⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2394,(R Z3939 u127 127),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1475 85),(R u57 Z3112 57),(R u65 Z126 65)⟩,⟨Z520,Z1782,Z3515,Z520⟩,⟨(R Z803 u48 48),(R u120 (R u112 Z2045 112) 120),Z3769,(R Z803 u48 48)⟩,⟨(R u85 Z1110 85),(R (R u112 (R Z2486 u80 80) 112) u128 128),(R Z4011 u124 124),(R u85 Z1110 85)⟩⟩,⟨⟨Z175,(R (R Z1551 u90 90) u126 126),(R u64 Z3265 64),Z175⟩,⟨Z545,Z1822,Z3572,Z545⟩,⟨Z945,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3858,Z945⟩,⟨(R u85 Z1167 85),(R (R Z2641 u113 113) u123 123),(R (R Z4048 u90 90) u126 126),(R u85 Z1167 85)⟩⟩,⟨⟨Z335,Z1584,Z3341,Z335⟩,⟨(R (R Z616 u80 80) u92 92),(R u101 Z1889 101),Z3641,(R (R Z616 u80 80) u92 92)⟩,⟨Z993,(R u37 Z2284 37),Z3885,Z993⟩,⟨Z1222,(R u114 Z2689 114),(R Z4098 u124 124),Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z1242 57),(R u101 (R u85 Z2742 85) 101),(R Z4111 u124 124)⟩,⟨Z377,(R Z1605 u127 127),Z3385,Z377⟩,⟨Z647,(R u37 Z1907 37),Z3658,Z647⟩,⟨(R Z1013 u28 28),Z2329,(R Z3917 u127 127),(R Z1013 u28 28)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1366 u28 28) u59 59),(R u120 Z2908 120),(R Z4160 u127 127)⟩,⟨Z477,Z1723,Z3471,Z477⟩,⟨(R Z771 u80 80),(R u37 Z1973 37),Z3724,(R Z771 u80 80)⟩,⟨Z1076,(R Z2406 u48 48),Z3949,Z1076⟩⟩,⟨⟨Z139,Z1501,(R u64 Z3161 64),Z139⟩,⟨Z528,Z1797,Z3524,Z528⟩,⟨Z883,(R u120 (R u112 Z2054 112) 120),Z3789,Z883⟩,⟨(R u21 Z1131 21),Z2594,Z4021,(R u21 Z1131 21)⟩⟩,⟨⟨Z188,Z1565,Z3317,Z188⟩,⟨Z560,(R Z1844 u44 44),Z3598,Z560⟩,⟨Z962,(R Z2218 u105 105),Z3866,Z962⟩,⟨Z1182,Z2655,(R Z4063 u126 126),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1256,(R u120 Z2795 120),(R (R Z4122 u106 106) u126 126)⟩,⟨(R u1 Z420 1),(R u64 Z1626 64),Z3427,(R u1 Z420 1)⟩,⟨Z663,(R u101 Z1932 101),Z3666,Z663⟩,⟨(R Z1040 u92 92),Z2347,Z3924,(R Z1040 u92 92)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1391 u89 89) u92 92) u123 123),(R u57 Z2923 57),(R (R Z4167 u126 126) u127 127)⟩,⟨Z512,Z1751,Z3495,Z512⟩,⟨(R Z775 u80 80),(R u101 Z1996 101),Z3749,(R Z775 u80 80)⟩,⟨(R u21 Z1084 21),(R u112 Z2415 112),(R Z3960 u127 127),(R u21 Z1084 21)⟩⟩,⟨⟨Z155,Z1512,(R Z3183 u58 58),Z155⟩,⟨Z532,Z1808,Z3560,Z532⟩,⟨(R Z908 u50 50),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3823,(R Z908 u50 50)⟩,⟨(R u21 Z1142 21),(R Z2615 u59 59),(R Z4032 u126 126),(R u21 Z1142 21)⟩⟩,⟨⟨Z284,Z1572,Z3322,Z284⟩,⟨(R (R Z588 u28 28) u44 44),Z1869,Z3608,(R (R Z588 u28 28) u44 44)⟩,⟨Z972,(R u112 Z2254 112),Z3872,Z972⟩,⟨Z1194,(R (R Z2670 u50 50) u56 56),Z4073,Z1194⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1311 u28 28) u58 58),(R Z2827 u56 56),(R Z4132 u127 127)⟩,⟨Z463,(R (R (R Z1657 u80 80) u92 92) u128 128),Z3437,Z463⟩,⟨(R Z719 u80 80),(R u101 Z1939 101),Z3708,(R Z719 u80 80)⟩,⟨(R u21 Z1050 21),(R u112 Z2370 112),Z3933,(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1456 21),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R u65 Z117 65)⟩,⟨Z517,Z1770,Z3505,Z517⟩,⟨Z789,Z2011,Z3757,Z789⟩,⟨(R u85 Z1107 85),(R u112 (R Z2483 u80 80) 112),(R Z3978 u124 124),(R u85 Z1107 85)⟩⟩,⟨⟨Z160,Z1524,Z3227,Z160⟩,⟨Z541,Z1817,Z3568,Z541⟩,⟨Z941,Z2188,Z3835,Z941⟩,⟨Z1154,Z2627,(R Z4038 u90 90),Z1154⟩⟩,⟨⟨(R Z323 u5 5),Z1577,Z3328,(R Z323 u5 5)⟩,⟨(R (R Z612 u80 80) u92 92),(R u37 Z1879 37),Z3620,(R (R Z612 u80 80) u92 92)⟩,⟨(R Z985 u81 81),(R (R Z2273 u106 106) u124 124),Z3879,(R Z985 u81 81)⟩,⟨(R u120 Z1217 120),(R u120 Z2680 120),Z4080,(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1355,(R u120 Z2839 120),(R Z4156 u124 124)⟩,⟨Z472,(R u37 (R u1 Z1678 1) 37),Z3465,Z472⟩,⟨Z731,(R u37 Z1969 37),Z3716,Z731⟩,⟨(R u85 Z1060 85),Z2395,Z3943,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1481 85),(R u57 Z3117 57),(R u65 Z127 65)⟩,⟨Z521,Z1783,Z3517,Z521⟩,⟨(R u21 (R u1 Z836 1) 21),(R u112 Z2048 112),Z3773,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1111 85),(R (R u112 (R Z2487 u80 80) 112) u128 128),(R Z4013 u126 126),(R u85 Z1111 85)⟩⟩,⟨⟨Z176,Z1553,(R u64 Z3268 64),Z176⟩,⟨Z546,Z1834,Z3574,Z546⟩,⟨Z946,(R (R Z2195 u44 44) u59 59),Z3859,Z946⟩,⟨(R u85 Z1168 85),(R (R Z2642 u113 113) u123 123),(R (R Z4049 u90 90) u127 127),(R u85 Z1168 85)⟩⟩,⟨⟨(R Z348 u69 69),Z1585,Z3345,(R Z348 u69 69)⟩,⟨(R (R Z617 u80 80) u92 92),(R u101 Z1895 101),Z3649,(R (R Z617 u80 80) u92 92)⟩,⟨Z999,(R u37 Z2290 37),Z3886,Z999⟩,⟨(R u120 Z1223 120),(R u120 Z2692 120),(R Z4099 u126 126),(R u120 Z1223 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1245 57),Z2753,(R Z4112 u126 126)⟩,⟨(R Z403 u80 80),Z1606,Z3399,(R Z403 u80 80)⟩,⟨Z648,(R u37 Z1910 37),Z3661,Z648⟩,⟨(R Z1014 u28 28),Z2335,Z3918,(R Z1014 u28 28)⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1388 u89 89) u92 92),(R (R u120 Z2909 120) u128 128),(R Z4161 u127 127)⟩,⟨Z478,Z1727,Z3488,Z478⟩,⟨(R Z772 u80 80),(R u101 Z1986 101),Z3742,(R Z772 u80 80)⟩,⟨(R u21 Z1077 21),(R u112 Z2409 112),(R Z3950 u106 106),(R u21 Z1077 21)⟩⟩,⟨⟨Z141,Z1506,(R u64 Z3162 64),Z141⟩,⟨Z529,Z1799,Z3534,Z529⟩,⟨Z894,(R u120 (R u112 Z2057 112) 120),Z3793,Z894⟩,⟨(R u21 Z1133 21),Z2604,Z4022,(R u21 Z1133 21)⟩⟩,⟨⟨Z189,Z1566,Z3318,Z189⟩,⟨Z565,Z1865,Z3601,Z565⟩,⟨Z969,(R (R Z2219 u105 105) u123 123),Z3868,Z969⟩,⟨Z1187,Z2656,(R Z4064 u127 127),Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1296,Z2806,(R (R Z4123 u106 106) u127 127)⟩,⟨(R Z429 u41 41),(R (R Z1654 u92 92) u128 128),Z3432,(R Z429 u41 41)⟩,⟨Z671,(R u101 Z1933 101),Z3668,Z671⟩,⟨(R Z1041 u92 92),Z2348,Z3925,(R Z1041 u92 92)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1393 u89 89) u123 123),(R u57 Z2925 57),(R u1 Z104 1)⟩,⟨Z513,(R u114 Z1754 114),Z3498,Z513⟩,⟨Z778,(R u101 Z1997 101),Z3752,Z778⟩,⟨Z1102,(R u112 Z2417 112),Z3963,Z1102⟩⟩,⟨⟨Z156,Z1517,(R u64 Z3219 64),Z156⟩,⟨Z533,Z1811,Z3563,Z533⟩,⟨(R u114 Z922 114),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3825,(R u114 Z922 114)⟩,⟨(R u21 Z1143 21),(R Z2616 u59 59),(R Z4033 u127 127),(R u21 Z1143 21)⟩⟩,⟨⟨Z287,Z1573,Z3323,Z287⟩,⟨(R (R Z589 u28 28) u44 44),Z1870,Z3609,(R (R Z589 u28 28) u44 44)⟩,⟨Z980,(R u112 Z2256 112),Z3874,Z980⟩,⟨Z1213,(R u120 (R u114 Z2674 114) 120),(R Z4076 u124 124),Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1312 u28 28) u58 58),(R Z2829 u56 56),(R Z4151 u124 124)⟩,⟨Z466,(R (R (R Z1658 u80 80) u92 92) u128 128),Z3439,Z466⟩,⟨(R Z720 u80 80),Z1957,Z3710,(R Z720 u80 80)⟩,⟨(R u21 Z1052 21),(R (R Z2380 u106 106) u126 126),(R Z3937 u124 124),(R u21 Z1052 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1462 21),(R u57 Z3106 57),(R u65 Z118 65)⟩,⟨Z518,Z1773,Z3506,Z518⟩,⟨(R Z800 u48 48),(R u112 Z2042 112),Z3763,(R Z800 u48 48)⟩,⟨(R u85 Z1108 85),(R (R u112 (R Z2484 u80 80) 112) u128 128),(R Z3979 u126 126),(R u85 Z1108 85)⟩⟩,⟨⟨Z161,Z1529,Z3231,Z161⟩,⟨Z542,Z1818,Z3569,Z542⟩,⟨Z943,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3840,Z943⟩,⟨(R u85 Z1156 85),Z2630,(R Z4044 u90 90),(R u85 Z1156 85)⟩⟩,⟨⟨(R Z326 u5 5),Z1580,Z3331,(R Z326 u5 5)⟩,⟨(R Z613 u80 80),(R u37 Z1885 37),Z3632,(R Z613 u80 80)⟩,⟨Z989,Z2276,Z3880,Z989⟩,⟨Z1219,(R u120 (R u114 Z2685 114) 120),Z4090,Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1363 u28 28) u59 59),(R Z2858 u127 127),(R Z4157 u124 124)⟩,⟨Z473,(R u101 (R u65 Z1692 65) 101),Z3467,Z473⟩,⟨Z734,(R u37 Z1970 37),Z3718,Z734⟩,⟨(R u85 Z1062 85),Z2399,(R Z3944 u90 90),(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1487 85),(R u57 Z3118 57),(R u65 Z128 65)⟩,⟨Z522,Z1785,Z3519,Z522⟩,⟨(R u21 (R u1 Z842 1) 21),(R u120 Z2049 120),Z3774,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1128,(R Z2511 u50 50),(R Z4015 u127 127),Z1128⟩⟩,⟨⟨Z181,Z1554,(R u64 Z3271 64),Z181⟩,⟨Z548,(R Z1839 u44 44),Z3578,Z548⟩,⟨Z954,(R (R Z2196 u41 41) u59 59),Z3861,Z954⟩,⟨(R u85 Z1169 85),(R Z2643 u113 113),Z4053,(R u85 Z1169 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1587,Z3351,(R Z349 u69 69)⟩,⟨(R Z640 u5 5),(R u101 Z1898 101),Z3651,(R Z640 u5 5)⟩,⟨Z1001,(R u101 Z2304 101),Z3892,Z1001⟩,⟨(R u120 Z1226 120),(R u37 (R u21 Z2716 21) 37),(R Z4100 u126 126),(R u120 Z1226 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z1248 57),(R u120 (R u114 Z2791 114) 120),(R Z4113 u127 127)⟩,⟨(R Z405 u80 80),Z1620,Z3408,(R Z405 u80 80)⟩,⟨Z654,(R u37 Z1911 37),Z3663,Z654⟩,⟨(R Z1015 u28 28),Z2336,Z3922,(R Z1015 u28 28)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R u120 Z2910 120) u128 128),(R (R Z4165 u124 124) u126 126)⟩,⟨Z479,(R Z1735 u50 50),Z3489,Z479⟩,⟨(R Z773 u80 80),(R u101 Z1988 101),Z3746,(R Z773 u80 80)⟩,⟨(R u21 Z1078 21),(R u112 Z2412 112),(R Z3958 u124 124),(R u21 Z1078 21)⟩⟩,⟨⟨Z149,Z1507,Z3168,Z149⟩,⟨Z530,Z1800,Z3543,Z530⟩,⟨Z897,Z2135,Z3794,Z897⟩,⟨(R u21 Z1140 21),Z2606,Z4028,(R u21 Z1140 21)⟩⟩,⟨⟨Z190,Z1570,Z3319,Z190⟩,⟨Z567,Z1866,Z3602,Z567⟩,⟨Z970,(R (R Z2220 u105 105) u123 123),Z3870,Z970⟩,⟨Z1188,Z2657,Z4067,Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1305,Z2823,(R Z4130 u124 124)⟩,⟨(R u65 Z434 65),(R (R (R Z1655 u80 80) u92 92) u128 128),Z3433,(R u65 Z434 65)⟩,⟨Z681,(R u101 Z1936 101),Z3670,Z681⟩,⟨(R u21 Z1044 21),(R Z2353 u48 48),Z3928,(R u21 Z1044 21)⟩⟩,⟨⟨Z113,Z1447,(R u57 Z2927 57),Z113⟩,⟨Z515,(R Z1760 u106 106),Z3500,Z515⟩,⟨Z782,(R u101 Z1999 101),Z3754,Z782⟩,⟨(R u85 Z1103 85),Z2421,Z3969,(R u85 Z1103 85)⟩⟩,⟨⟨Z158,Z1518,(R u64 Z3220 64),Z158⟩,⟨Z534,Z1813,Z3564,Z534⟩,⟨(R (R Z930 u81 81) u90 90),(R (R Z2143 u44 44) u58 58),Z3830,(R (R Z930 u81 81) u90 90)⟩,⟨(R u21 Z1144 21),(R Z2618 u59 59),(R Z4034 u90 90),(R u21 Z1144 21)⟩⟩,⟨⟨Z289,Z1574,Z3325,Z289⟩,⟨(R (R Z590 u28 28) u44 44),(R u37 Z1873 37),Z3610,(R (R Z590 u28 28) u44 44)⟩,⟨Z982,Z2258,Z3875,Z982⟩,⟨(R u120 Z1215 120),(R u114 Z2677 114),(R Z4077 u126 126),(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1314 u28 28) u58 58),(R Z2830 u56 56),(R Z4152 u126 126)⟩,⟨Z469,(R u37 (R u1 Z1666 1) 37),Z3445,Z469⟩,⟨(R Z723 u80 80),(R u37 Z1959 37),Z3713,(R Z723 u80 80)⟩,⟨(R u21 Z1057 21),Z2382,(R Z3938 u126 126),(R u21 Z1057 21)⟩⟩,⟨⟨(R u65 Z125 65),Z1470,(R u57 Z3111 57),(R u65 Z125 65)⟩,⟨Z519,Z1774,Z3512,Z519⟩,⟨(R Z801 u48 48),(R u120 Z2043 120),Z3765,(R Z801 u48 48)⟩,⟨(R u85 Z1109 85),(R (R u112 (R Z2485 u80 80) 112) u128 128),(R Z3980 u127 127),(R u85 Z1109 85)⟩⟩,⟨⟨Z163,Z1540,(R Z3237 u59 59),Z163⟩,⟨Z544,Z1819,Z3570,Z544⟩,⟨Z944,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3854,Z944⟩,⟨(R u85 Z1157 85),Z2639,(R (R Z4047 u90 90) u124 124),(R u85 Z1157 85)⟩⟩,⟨⟨Z331,Z1582,Z3339,Z331⟩,⟨(R (R Z614 u80 80) u92 92),(R u37 (R Z1888 u5 5) 37),Z3637,(R (R Z614 u80 80) u92 92)⟩,⟨Z992,(R u37 Z2278 37),Z3881,Z992⟩,⟨(R u120 Z1221 120),(R u120 (R u114 Z2686 114) 120),(R Z4097 u124 124),(R u120 Z1221 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1364 u28 28) u59 59),(R (R u120 Z2906 120) u128 128),(R Z4158 u126 126)⟩,⟨Z474,(R u101 (R u65 Z1698 65) 101),Z3469,Z474⟩,⟨Z748,(R u37 Z1971 37),Z3721,Z748⟩,⟨(R u85 Z1066 85),Z2400,Z3945,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1496 u89 89) u125 125),(R u57 Z3124 57),(R u65 Z129 65)⟩,⟨Z524,Z1788,Z3521,Z524⟩,⟨(R u21 (R u1 Z847 1) 21),(R u120 (R u112 Z2051 112) 120),Z3784,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1129,(R u122 (R u114 Z2584 114) 122),(R Z4017 u90 90),Z1129⟩⟩,⟨⟨Z182,Z1558,(R u64 Z3277 64),Z182⟩,⟨Z557,(R Z1842 u44 44),Z3579,Z557⟩,⟨Z956,Z2203,Z3863,Z956⟩,⟨(R u85 Z1170 85),(R (R Z2644 u113 113) u123 123),Z4059,(R u85 Z1170 85)⟩⟩,⟨⟨(R Z352 u69 69),Z1591,Z3372,(R Z352 u69 69)⟩,⟨(R Z643 u5 5),(R u101 (R Z1904 u69 69) 101),Z3652,(R Z643 u5 5)⟩,⟨Z1005,(R u101 Z2311 101),(R Z3915 u124 124),Z1005⟩,⟨(R u120 Z1228 120),(R u37 (R u21 Z2719 21) 37),(R Z4101 u127 127),(R u120 Z1228 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
