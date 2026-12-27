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
private def s2612836 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136354877866086) (lf 57349) (lf 57349)) (lf 1368103) (lf 5436448837) (lf 8523604031)) (node (lf 7379454317793297612932) (lf 12819243183) (lf 1108004270018969750) (lf 3506497)) (node (lf 117108525670533) (lf 12685107355) (lf 15906709701) (lf 105563317338136)) (node (lf 120407194837147) (lf 1614019) (lf 16040911023) (lf 136350717116456))) (node (node (lf 10000343173) (lf 127005875298439) (lf 7449731143) (lf 3514795)) (node (lf 87420906365063) (lf 11879702697) (lf 119311307448473) (lf 3359063)) (node (lf 30238650327059) (lf 106115557187765) (lf 131407277777095) (lf 105563585773596)) (node (lf 990895282651873428) (lf 13758931077) (lf 2007219) (lf 13087719478))) (node (node (lf 10134560903) (lf 1044928033423917192) (lf 1712335) (lf 3326241)) (node (lf 936845489248239752) (lf 12148170899) (lf 14832853149) (lf 3473785)) (node (lf 100615985488019) (lf 7084401006900703232156) (lf 15638257865) (lf 109961766567966)) (node (lf 999886538786652302) (lf 127008023109831) (lf 2007221) (lf 15772155968))) (node (node (lf 40133852274697) (lf 7315234829) (lf 1744981) (lf 3375413)) (node (lf 46732801155093) (lf 1098981675319459988) (lf 14967070879) (lf 100065222246416)) (node (lf 1261025489527668744) (lf 106115691372703) (lf 1958123) (lf 14362001443)) (node (lf 319523) (lf 7969930299079227113608) (lf 16980599003) (lf 136352864600136)))) (node (node (node (node (lf 1204357) (lf 16644923512) (lf 1204357) (lf 1204357)) (lf 56628540203047) (lf 15906513101) (lf 8523817025)) (node (lf 112709673787525) (lf 16040452263) (lf 136903762043093) (lf 3227975)) (node (lf 7822122132367603810436) (lf 12550824091) (lf 1099008067021586628) (lf 117657945423896)) (node (lf 981886983952629915) (lf 46734412161093) (lf 16040960177) (lf 105565196386356))) (node (node (lf 11074117765) (lf 1384489) (lf 16040730831) (lf 3522833)) (node (lf 96217938911367) (lf 106114751766697) (lf 16711884953) (lf 3359079)) (node (lf 47832447049751) (lf 139100906021045) (lf 9076870068535266394278) (lf 117658213859356)) (node (lf 18144022454295) (lf 47834058006599) (lf 2056419) (lf 126456051843126))) (node (node (lf 11208351879) (lf 10994736881380318609442) (lf 1712333) (lf 3211559)) (node (lf 12013723795) (lf 169328817643556) (lf 16980353237) (lf 3219847)) (node (lf 118208171532423) (lf 35738356211743) (lf 15638257833) (lf 10604077086)) (node (lf 18144022470681) (lf 8486466157489704943750) (lf 16712130743) (lf 13423370312))) (node (node (lf 92919001325703) (lf 12684992677) (lf 1098999269854716100) (lf 3506485)) (node (lf 99516071190675) (lf 170427993604118) (lf 122610245099679) (lf 116557896908816)) (node (lf 84122707067016) (lf 864796144299262110) (lf 2072813) (lf 16912449571)) (node (lf 29139809902597) (lf 1486246157188972620) (lf 2072701) (lf 126458065109076)))) (node (node (node (node (lf 1597587) (lf 1925246) (lf 1597587) (lf 1597587)) (lf 100617059377319) (lf 13758931085) (lf 3195139)) (node (lf 112710479093893) (lf 8781505959783715618958) (lf 14564384921) (lf 3539273)) (node (lf 1237015) (lf 33539064504349) (lf 1099008066618687652) (lf 136349643374616)) (node (lf 51129237069837) (lf 117111747322053) (lf 130857723297968) (lf 117659824472116))) (node (node (lf 13221798021) (lf 10920940892388331929608) (lf 16040845519) (lf 3473689)) (node (lf 927837191354310790) (lf 12953460909) (lf 14967070875) (lf 3539303)) (node (lf 100615582834835) (lf 139101174472885) (lf 9076870067985174806694) (lf 136349911810076)) (node (lf 86441664369572614550798358) (lf 56629748359175) (lf 16980582645) (lf 138550679928886))) (node (node (lf 13356032135) (lf 1532079) (lf 14027399313) (lf 3408169)) (node (lf 46730922074131) (lf 1387141674136010772) (lf 16980353181) (lf 3539325)) (node (lf 7896026205551422750854) (lf 69823216705591) (lf 16712016073) (lf 10604232734)) (node (lf 35736342749209) (lf 57729259970569) (lf 2039929) (lf 1597547))) (node (node (lf 92918464454789) (lf 15906349229) (lf 1098999269653250196) (lf 3473719)) (node (lf 117110136283283) (lf 1107989974220161190) (lf 14832836817) (lf 138548129792016)) (node (lf 118757524684936) (lf 11806208975238779502624) (lf 16980484269) (lf 105564391079976)) (node (lf 11611218085) (lf 1925325) (lf 139104127525053) (lf 14228111444)))) (node (node (node (lf 4630618117) (lf 127004935774343) (lf 8707854109071898083468) (lf 3293443)) (node (lf 918828892453732493) (lf 26941055115281) (lf 14564368585) (lf 3342667)) (node (lf 47830836387863) (lf 33538661785629) (lf 1612349146718330950) (lf 10469269532)) (node (lf 86322065875085) (lf 117111478853765) (lf 129757943038128) (lf 136351522422836))) (node (node (lf 2617434119) (lf 128104984289417) (lf 44535523123217) (lf 3391773)) (node (lf 792713258540826760) (lf 11879653521) (lf 51132995575837) (lf 3252619)) (node (lf 118208171548823) (lf 103915996946589) (lf 57731273269289) (lf 98966650126366)) (node (lf 87421577519247) (lf 113812943986823) (lf 2072821) (lf 116561118134336))) (node (node (lf 40134925950983) (lf 1417261) (lf 745557) (lf 3244331)) (node (lf 29139004497941) (lf 1098981675319574692) (lf 9298154428528259072156) (lf 83572547584016)) (node (lf 10330320810210796666888) (lf 96114251527134608856825886) (lf 15638012073) (lf 12885426211)) (node (lf 35736342732817) (lf 12101532530700077006856) (lf 136905708437720) (lf 116561655005256))) (node (node (lf 110512261243017) (lf 7449485359) (lf 122610110881943) (lf 3277119)) (node (lf 99516071190661) (lf 9076653868811560468630) (lf 14899937488) (lf 10200834072)) (node (lf 50029859676187) (lf 12953567420) (lf 15906480301) (lf 117659019165736)) (node (lf 99517413499013) (lf 1794243) (lf 1139548160517701820) (lf 136353804124246))))) (node (node (node (node (node (lf 155655) (lf 138553901154406) (lf 155655) (lf 155655)) (lf 30239724216359) (lf 5167947789) (lf 1720444884026638398)) (node (lf 9887797121270329483268) (lf 16040468655) (lf 1108007568553853078) (lf 3547567)) (node (lf 117110136348821) (lf 16845873339) (lf 15906709669) (lf 13087473688)) (node (lf 102815008776339) (lf 1630403) (lf 16040714415) (lf 138549740404776))) (node (node (lf 11074084997) (lf 819750800968704134) (lf 5302181903) (lf 3547567)) (node (lf 96217938927759) (lf 106114751783057) (lf 136903762026649) (lf 3490135)) (node (lf 47830836371475) (lf 106115557187741) (lf 128108608413863) (lf 13087506460)) (node (lf 990895282651873420) (lf 14295801989) (lf 2056439) (lf 109963377180726))) (node (node (lf 11208302727) (lf 1044931881915957384) (lf 14027448465) (lf 3178789)) (node (lf 188435) (lf 12550856883) (lf 139103053766869) (lf 3506553)) (node (lf 118208171532435) (lf 9298023808194401632412) (lf 15638257833) (lf 116558836432926)) (node (lf 999903581552459926) (lf 127008023044231) (lf 16443416757) (lf 136352327729216))) (node (node (lf 40134926016521) (lf 11879686309) (lf 1531274456545656852) (lf 3391797)) (node (lf 29139004465157) (lf 1499191) (lf 14967038159) (lf 105562780467216)) (node (lf 84122774184073) (lf 106115691307167) (lf 1925347) (lf 15435874339)) (node (lf 1351717) (lf 8560262138234951729288) (lf 16980598971) (lf 138551887888456)))) (node (node (node (node (lf 1597573) (lf 16912449643) (lf 1597573) (lf 1597573)) (lf 56628540137479) (lf 14027432077) (lf 8389599297)) (node (lf 95118293082253) (lf 12819226767) (lf 119311441764505) (lf 3408201)) (node (lf 7822230220957885309074) (lf 16845856923) (lf 1099008067021586596) (lf 126454038577176)) (node (lf 981886983818403986) (lf 46734143692805) (lf 16040730801) (lf 13087703092))) (node (node (lf 13221601413) (lf 57727112224777) (lf 14966972615) (lf 3277079)) (node (lf 113810124955783) (lf 97318390276241) (lf 14967087323) (lf 3408231)) (node (lf 47832446984199) (lf 139100906021021) (lf 8781695141208057757862) (lf 126454307012636)) (node (lf 34636831121435) (lf 56630151028807) (lf 2056371) (lf 12214689846))) (node (node (lf 13355835527) (lf 1433773) (lf 14027432081) (lf 3227943)) (node (lf 801725406134829203) (lf 169328817643540) (lf 14832803997) (lf 3391869)) (node (lf 118209782210711) (lf 69823350956087) (lf 2040041) (lf 15771877406)) (node (lf 18144022470673) (lf 1646665) (lf 16577781975) (lf 14228676692))) (node (node (lf 110511187370119) (lf 11611185293) (lf 990910679573102740) (lf 3522869)) (node (lf 117108257235091) (lf 1396149973036613654) (lf 1004422578034032798) (lf 117657408552976)) (node (lf 972861642219094152) (lf 860289795624386718) (lf 1941709) (lf 1032227)) (node (lf 10773096719422698307588) (lf 1695949) (lf 8389369917) (lf 15772319828)))) (node (node (node (node (lf 106662426886276) (lf 138555109113976) (lf 106662426886276) (lf 106662426886276)) (lf 127005338443943) (lf 15906611405) (lf 3227907)) (node (lf 112711552966797) (lf 1450033) (lf 136903762043081) (lf 3162443)) (node (lf 30238247673875) (lf 68723570860085) (lf 1099008067021340836) (lf 138548666662936)) (node (lf 85837127663781805736280084) (lf 13758963909) (lf 1071986469257216176) (lf 126455917625396))) (node (node (lf 7231862348606289805445) (lf 10920940892388331913224) (lf 14966972559) (lf 3490073)) (node (lf 1187857) (lf 11879686289) (lf 1126021967399051418) (lf 3244399)) (node (lf 118207768879251) (lf 106115557073053) (lf 1908841) (lf 138548935098396)) (node (lf 86441664369572614550798350) (lf 12027736550504854511622) (lf 2040053) (lf 12214845494))) (node (node (lf 1122313) (lf 1925295) (lf 14027399313) (lf 3457321)) (node (lf 29139004465171) (lf 103915996881045) (lf 139103053717709) (lf 3359103)) (node (lf 1253401) (lf 34638307647519) (lf 16712016041) (lf 11274616867)) (node (lf 35736342749201) (lf 99135754491495030974873608) (lf 25233924200) (lf 16644595832))) (node (node (lf 92919001325701) (lf 15906218125) (lf 1761367) (lf 3506487)) (node (lf 86321931657349) (lf 1107989974220161174) (lf 122060556402896) (lf 9664708624)) (node (lf 118757524668552) (lf 106115691421873) (lf 15906480301) (lf 13087604776)) (node (lf 99517145063557) (lf 1695939) (lf 1139548161054703836) (lf 126458199326806)))) (node (node (node (lf 2483200005) (lf 100617059360903) (lf 1695823) (lf 3326211)) (node (lf 918828892453707908) (lf 35737416572945) (lf 16711885013) (lf 3178833)) (node (lf 30238247673863) (lf 68723570810925) (lf 1612349146718330918) (lf 92369446043676)) (node (lf 103914386137229) (lf 13490495621) (lf 2023669) (lf 138550545711156))) (node (node (lf 4764917767) (lf 792726454291169416) (lf 1513254010252525584) (lf 3490077)) (node (lf 936828446616682632) (lf 12953460881) (lf 68725718556701) (lf 3375481)) (node (lf 100615582834823) (lf 139100905971885) (lf 66527500509225) (lf 100066161770526)) (node (lf 122606218076311) (lf 127008023060679) (lf 16980549845) (lf 117660629778496))) (node (node (lf 22541666164741) (lf 3288703013) (lf 696339) (lf 3260715)) (node (lf 46731190542357) (lf 1098981675319574676) (lf 1826911) (lf 85771570872336)) (node (lf 1261025489527685140) (lf 106115691405495) (lf 1925227) (lf 1597475)) (node (lf 35736342700049) (lf 114912455614661) (lf 1121531563521933528) (lf 117661166649416))) (node (node (lf 6198790635083801870468) (lf 4228243495) (lf 1108007568621101254) (lf 3350935)) (node (lf 117108257235077) (lf 1531963) (lf 14765719760) (lf 92369177608216)) (node (lf 10404369013426366930962) (lf 106115624304816) (lf 1957999) (lf 126455112319016)) (node (lf 12148121765) (lf 1925339) (lf 9335178535360133824700) (lf 138552827412566))))) (node (node (node (node (node (lf 1161947396767268868) (lf 15436071014) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 30239321546759) (lf 14027432133) (lf 8523849849)) (node (lf 86321394720901) (lf 12819226791) (lf 14564384981) (lf 3178821)) (node (lf 117110136283269) (lf 12819325083) (lf 15637979301) (lf 109961363914776)) (node (lf 120407194820755) (lf 1859779) (lf 1076488969238724782) (lf 11275321384))) (node (node (lf 13221568645) (lf 1035923583082487942) (lf 14027448519) (lf 3383707)) (node (lf 113810124972175) (lf 12953460911) (lf 16711885001) (lf 3318163)) (node (lf 30238650327047) (lf 139101174472891) (lf 131407143297191) (lf 109961632350236)) (node (lf 990895282651824268) (lf 7822338331541218279556) (lf 2023651) (lf 116560447045686))) (node (node (lf 13355786375) (lf 1044931881915941000) (lf 14027432137) (lf 3227941)) (node (lf 10134659219) (lf 12282388627) (lf 121510733455517) (lf 3539321)) (node (lf 118209782145171) (lf 9298010295745849426076) (lf 16712016103) (lf 117658348077086)) (node (lf 999903581552459918) (lf 7896134315035445444742) (lf 16712130791) (lf 138551351017536))) (node (node (lf 40134926082057) (lf 12685025453) (lf 121510599237781) (lf 3424565)) (node (lf 46731190509573) (lf 170428463505446) (lf 14967038111) (lf 13087408144)) (node (lf 119307280507017) (lf 105015911309471) (lf 2056427) (lf 1925155)) (node (lf 29140078370853) (lf 8560262142083443769480) (lf 16846119099) (lf 13422805064)))) (node (node (node (node (lf 1204359) (lf 16913358972) (lf 1204359) (lf 1204359)) (lf 88859811084653856798556166) (lf 14832738501) (lf 3162371)) (node (lf 112710479126669) (lf 16040583343) (lf 14564384969) (lf 3457353)) (node (lf 7822230220957683957892) (lf 9224227824150620029082) (lf 1062977070576468132) (lf 10201423896)) (node (lf 981886983952621714) (lf 1459208065542299652) (lf 15906513073) (lf 109963242962996))) (node (node (lf 11074183301) (lf 10920940892388331929636) (lf 16040714439) (lf 3375385)) (node (lf 113811198828687) (lf 11879686313) (lf 16846135515) (lf 3457383)) (node (lf 84023517438318590189256710) (lf 106115557138605) (lf 9076843046387410583718) (lf 10469859356)) (node (lf 52231030448159) (lf 56630687899719) (lf 1859763) (lf 15772074038))) (node (node (lf 11208417415) (lf 1532077) (lf 14027432081) (lf 3309863)) (node (lf 1220629) (lf 169328347742228) (lf 16980353229) (lf 3416479)) (node (lf 118209782145159) (lf 69823350956063) (lf 1908937) (lf 136350046027806)) (node (lf 35736342749213) (lf 44535120453701) (lf 16577781943) (lf 14362894422))) (node (node (lf 110512261111943) (lf 15906218149) (lf 1098999269854716052) (lf 3359031)) (node (lf 99516339626131) (lf 1396149973036613654) (lf 14967087321) (lf 15771762704)) (node (lf 118757524684948) (lf 1581121) (lf 1941677) (lf 98967321215016)) (node (lf 10773132750418740527108) (lf 1679555) (lf 1711436585126035516) (lf 136353669906516)))) (node (node (node (node (lf 1409359877) (lf 16644030584) (lf 1409359877) (lf 1409359877)) (lf 100616656707719) (lf 14832738445) (lf 3252619)) (node (lf 774704907479523460) (lf 35737416622121) (lf 119311441666201) (lf 3244363)) (node (lf 47830433718291) (lf 35738221977629) (lf 1892455) (lf 10201579544)) (node (lf 85837127663780156267462668) (lf 112713432342661) (lf 130857723101360) (lf 12080472116))) (node (node (lf 1105927) (lf 97318121808009) (lf 16040714383) (lf 3522841)) (node (lf 44533509529617) (lf 106114751733905) (lf 1810525) (lf 3285391)) (node (lf 87421443301511) (lf 139101174472877) (lf 66527500755017) (lf 10470015004)) (node (lf 86441664369572614550765582) (lf 118211393167559) (lf 16712114389) (lf 13087801408))) (node (node (lf 22541666164743) (lf 1925307) (lf 1712273) (lf 3506473)) (node (lf 46731190509587) (lf 134702859460773) (lf 139103053717661) (lf 3383707)) (node (lf 13745439023113) (lf 69823216672815) (lf 16712016073) (lf 12080021539)) (node (lf 18143888220177) (lf 12101532526851584983048) (lf 1121531563521933528) (lf 16913031292))) (node (node (lf 110511187370117) (lf 8707709976289488437388) (lf 1540282755446259734) (lf 3522871)) (node (lf 99516339658901) (lf 1107986125593821334) (lf 14899970264) (lf 85772107743256)) (node (lf 17044376608787) (lf 106115624304816) (lf 16980484301) (lf 109962437656616)) (node (lf 12148088997) (lf 1794255) (lf 1139548161054703804) (lf 14362173526)))) (node (node (node (lf 4630814725) (lf 127005875364007) (lf 5436465223) (lf 3350935)) (node (lf 17043571204103) (lf 11215908654132681342992) (lf 14564368537) (lf 3391829)) (node (lf 47830433718279) (lf 68723570810909) (lf 1612345848116068390) (lf 98966515908636)) (node (lf 846763051944411276) (lf 14295867589) (lf 2056437) (lf 12080627764))) (node (node (lf 4765048839) (lf 1044931881915957412) (lf 14027448521) (lf 3490079)) (node (lf 936845489248256140) (lf 12282405043) (lf 14832853205) (lf 3408249)) (node (lf 118207768879239) (lf 139100905971869) (lf 1908967) (lf 105563719991326)) (node (lf 122608365592727) (lf 118210990497927) (lf 16980549813) (lf 126456722931776))) (node (node (lf 40133852209157) (lf 4094042157) (lf 745559) (lf 3309867)) (node (lf 29138736029701) (lf 1098977826827436180) (lf 69825364418591) (lf 86871082516496)) (node (lf 1261021641035644936) (lf 106115691405471) (lf 909419) (lf 13422362659)) (node (lf 10625612834976808796176) (lf 119311039013061) (lf 136905708339416) (lf 126457259802696))) (node (node (lf 7379382255801213173892) (lf 7449468943) (lf 999917878962077846) (lf 3375425)) (node (lf 117110136316053) (lf 4228358203) (lf 1892579) (lf 98966247473176)) (node (lf 87421711769747) (lf 12953567408) (lf 13503516619794991923246) (lf 11275165736)) (node (lf 12148056197) (lf 1053962173398220994) (lf 1139544861982818492) (lf 14362329174))))) (node (node (node (node (node (lf 1106053) (lf 16643981419) (lf 1106053) (lf 1106053)) (lf 56628540153895) (lf 14832771277) (lf 8523849793)) (node (lf 95117487743109) (lf 11745419407) (lf 119311441764553) (lf 3227973)) (node (lf 6641530511650192507012) (lf 16845889723) (lf 15906414757) (lf 116558433779736)) (node (lf 120409073901723) (lf 1613893) (lf 16040960209) (lf 100067638165556))) (node (node (lf 10000375941) (lf 1035927981531652230) (lf 14966989007) (lf 3244301)) (node (lf 113811198713999) (lf 11879702673) (lf 14564270233) (lf 3514795)) (node (lf 47830836371463) (lf 103916399665309) (lf 9076870068535266394310) (lf 116558702215196)) (node (lf 1302559) (lf 1630279) (lf 2023603) (lf 117659958689846))) (node (node (lf 10134610055) (lf 483375) (lf 14027432137) (lf 3309861)) (node (lf 10403111059) (lf 1482805) (lf 14832804045) (lf 3187075)) (node (lf 100615985488007) (lf 1564735) (lf 15638257865) (lf 126454441230366)) (node (lf 999903581552427150) (lf 8486430125394151096454) (lf 16712130775) (lf 12885934144))) (node (node (lf 84122371432583) (lf 15906250925) (lf 119311307415701) (lf 3473717)) (node (lf 46732801187861) (lf 170428463505430) (lf 14966972575) (lf 109960827043856)) (node (lf 119307280490633) (lf 105015642808479) (lf 1941613) (lf 16643981347)) (node (lf 24741763391493) (lf 8560262142083443753096) (lf 1135045110511911098) (lf 117661971955796)))) (node (node (node (node (lf 1597575) (lf 1032299) (lf 1597575) (lf 1597575)) (lf 88859811120685952352403462) (lf 15906480325) (lf 3187075)) (node (lf 112711552868493) (lf 16040452239) (lf 16711885015) (lf 3490121)) (node (lf 7822230220957885309060) (lf 1548349) (lf 1099005867595432100) (lf 15771828248)) (node (lf 1286173) (lf 1459212463857246212) (lf 130857723298000) (lf 116560312827956))) (node (node (lf 13221666949) (lf 10920940888539839889416) (lf 13893165199) (lf 3408153)) (node (lf 927837190414786694) (lf 106114751766673) (lf 14832853147) (lf 3506535)) (node (lf 87421443301523) (lf 106115557138589) (lf 9076870068535266164902) (lf 15771861020)) (node (lf 34636696870935) (lf 47833655336967) (lf 1126035163149254834) (lf 136351656640566))) (node (node (lf 13355901063) (lf 1925293) (lf 1712329) (lf 3375401)) (node (lf 29138736029715) (lf 1387141674136010772) (lf 14832738461) (lf 3441021)) (node (lf 6715326495144419672198) (lf 34638576148511) (lf 1908905) (lf 138549069316126)) (node (lf 18144022437905) (lf 57729259986953) (lf 16577650871) (lf 15436636262))) (node (node (lf 84122371432581) (lf 12684992653) (lf 1098997070629994644) (lf 3408183)) (node (lf 117108525670547) (lf 855784546461073558) (lf 14967087313) (lf 136349106503696)) (node (lf 972861642219094152) (lf 4362575921) (lf 16980484301) (lf 100066832859176)) (node (lf 99517413531813) (lf 1794253) (lf 139105067180253) (lf 138552693194836)))) (node (node (node (node (lf 2483101701) (lf 16912466044) (lf 2483101701) (lf 2483101701)) (lf 127005875314855) (lf 15906480269) (lf 3260675)) (node (lf 918828891648401540) (lf 35737416605737) (lf 136903762043033) (lf 3293515)) (node (lf 30238650343447) (lf 68723839311925) (lf 57731273252903) (lf 86871887822876)) (node (lf 85837127663781805736230924) (lf 14295834821) (lf 130857454665904) (lf 15772057652))) (node (node (lf 2617319431) (lf 128104447385737) (lf 1712209) (lf 3244315)) (node (lf 82209907356971112272592904) (lf 12953460905) (lf 51133398294557) (lf 3482023)) (node (lf 100615985504407) (lf 139101174472861) (lf 66527500754985) (lf 10603487262)) (node (lf 86441664369572064459407374) (lf 127007486189767) (lf 16712114357) (lf 109964048269376))) (node (node (lf 40133852209159) (lf 128655344124076) (lf 712789) (lf 3522857)) (node (lf 15944596496389) (lf 846776247694688404) (lf 139103053652125) (lf 3539327)) (node (lf 10330320810210796666888) (lf 69823216672799) (lf 16712016041) (lf 12214255651)) (node (lf 35736342732825) (lf 12101532530700077023240) (lf 136905708437736) (lf 1597566))) (node (node (lf 110512261111941) (lf 1433647) (lf 135804653084887) (lf 3277117)) (node (lf 117108525703317) (lf 1107989974220062870) (lf 14899970256) (lf 86871619387416)) (node (lf 32437673631771) (lf 106115624304816) (lf 16980484269) (lf 116559507521576)) (node (lf 11342749829) (lf 1925327) (lf 1139548161054572732) (lf 15772336214)))) (node (node (node (lf 9463472261) (lf 127005338427527) (lf 7449747535) (lf 3416479)) (node (lf 25840603766799) (lf 106114751783081) (lf 136903762026697) (lf 3490133)) (node (lf 47832447000599) (lf 95509714830349899919622172) (lf 13208364209916567142438) (lf 100066027552796)) (node (lf 990878240020267148) (lf 117111747289221) (lf 2007267) (lf 105565330604086))) (node (node (lf 9597689991) (lf 8560081976655523119240) (lf 14027448521) (lf 3522847)) (node (lf 936845489248256136) (lf 12550840499) (lf 16980353243) (lf 3449251)) (node (lf 118209782161559) (lf 139100905906333) (lf 16712016103) (lf 13087522846)) (node (lf 855771350710796430) (lf 127007083520135) (lf 2007253) (lf 12885778496))) (node (node (lf 22541666230281) (lf 4094009381) (lf 712723) (lf 3244337)) (node (lf 46730922074117) (lf 9002857884217955877012) (lf 14967070935) (lf 9663963152)) (node (lf 1261025489527685128) (lf 106115691372719) (lf 1941739) (lf 14227767331)) (node (lf 303139) (lf 8560262142083443769540) (lf 136905574121688) (lf 15772221512))) (node (node (lf 7379454313395251101828) (lf 11879702695) (lf 1108007568621101206) (lf 3408193)) (node (lf 99516339626117) (lf 12819341499) (lf 15235326117) (lf 100065759117336)) (node (lf 102815008792731) (lf 12953551024) (lf 16040911055) (lf 15771959336)) (node (lf 810742502202318980) (lf 1679437) (lf 8523735103) (lf 15772467302))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbbe17785a705ed 0xb5e16b85a105c1 0x7e607f81f90672 0xb5a17bc2bd05e5) (w 0x11d240cc0ff03e6 0x18b440dc6250d42 0x16742fc481d82be 0x38416545f98bfa)) (q (w 0x1a8636a86a08bfb 0x18b440fc6d50cd9 0x56c411c2e71043 0x1b2a413c0e1104b) (w 0x167c28946cb8d9a 0x80c172450d8a1a 0x7ac124851386aa 0x183c30a86430cb2))) (q (q (w 0x20a6002860d0c26 0x1784415c5690be5 0x4a4173482d8b76 0x1b4e36a86d2905f) (w 0x20c60be80ed0339 0x20ce27183b508f9 0x20d6082839908dd 0xc5441bc0d90595)) (q (w 0xb14161818a9073 0x20f62d185f29077 0x20fe1ae836304ad 0x210625484a70fc1) (w 0x11b231cc6cd0c71 0x1b3433f484381fa 0x21162aa87e48cff 0x166c2ee48478bbe)))) (q (q (q (w 0x1afc33245dd8bbe 0x199640f86608bbf 0x1b3434e46bf85ca 0x212e2b485089093) (w 0x198a426c3bb0a59 0xb3233fc3710cfe 0x1202427c61f0cc6 0x16c42ec48518776)) (q (w 0x2156272847e90a7 0x210a1c8c39108d1 0xef423e48438b86 0x19f640f867c90af) (w 0x95a2aac5550bb9 0xadc1bf48598552 0x217622784fa90b7 0x1e6a42fc5c70ff9))) (q (q (w 0x1fb2430c5b70b62 0x17e2431c79901fa 0x188431d48658ad2 0x16c42dd87ec8c43) (w 0x1e7407e87f08c77 0x1974352869690cf 0x176234bc24907d2 0x85417a48698b8e)) (q (w 0x21b62e485d890d7 0x17da437c2c105b5 0xb32438c5bd0662 0x1b3435e46bf8d7e) (w 0x178c12b48738cc6 0x21de131825690eb 0x4a43cc6cd0cc5 0x15bc2fc47d38fa6))))) (q (q (q (q (w 0xb6a26bc4d710f7 0x844177487d867a 0x1a7e353869e90ff 0x11f2440c4df10ad) (w 0x1b54354488389ca 0x22162b4858e8d53 0x1642443c4cd09e5 0x197412448898ad2)) (q (w 0xbfc142836a8cbb 0x12ac20683fc9117 0x223627c84fb0856 0xdf2447c5a10be5) (w 0x187c3374891856e 0x187e166866305ce 0x4cc39fc73f0025 0xbd2449c139027a))) (q (q (w 0x16f443e48958b9e 0x4c4009487d857a 0x225e3eb87b30276 0x1b3a44cc33706fd) (w 0xe5c23745df8bbe 0x226e1a582e48d9f 0x194244ec5b30bb5 0x143a44fc6630d9a)) (q (w 0x17942d748a1872e 0x16d424f86ce9147 0x229e03186d8914b 0x1432c86b90c25) (w 0xca419d82569153 0x22b62da85d69157 0x1a2e34e86cd0d15 0x95a34ec1fb05b1)))) (q (q (q (w 0x186a457c32b067e 0xb04065461b8c3a 0xd9413482568c3b 0xaf417b82dd05b6) (w 0x1a8e35386a29163 0x1a141c648b38ce6 0x3b4437438d8c1e 0x21be16182568d0b)) (q (w 0x22d629185c50bad 0x22d245bc35b06f1 0x16c42eb48b58b66 0x22ee187837a9173) (w 0x11d245ec5b30bad 0x1a9c34748b39166 0x18d631186348d1f 0xdfc1be8333107d))) (q (q (w 0x230606d871c917f 0x12461c5b70bad 0x1422309c6150c26 0x9fc1bb46158b66) (w 0x5fc0e14377850a 0x87443782f2918b 0x231e15e82d890df 0x19d232bc6230cad)) (q (w 0x38416646758c46 0x188e311866a9193 0x231a335c8a90491 0x196412448a983f6) (w 0x232e03283d48cb3 0x95a34ac69507d1 0xc9c12b48cd8642 0x60425948cf8672)))))) (q (q (q (q (q (w 0x234e2b4850a91a3 0x198e33186cd0c5d 0xb6a366c0db0e49 0x9a416d48d5805a) (w 0x45c1ab882691af 0x1a3635b868c904f 0x38446048d98c62 0x236e2bb850a9183)) (q (w 0x18ba46ec11705d5 0x183400248df9092 0xd5c46e460f8c1e 0x194e35b865291c3) (w 0xe3430648e38c62 0x77c464438d800a 0x239608c873a8c1b 0xba2473c3a30a1d))) (q (q (w 0x2f2312c6250cda 0x23640af48e98116 0xace15980bc91b3 0x11a2475c39707cd) (w 0x5f406548ed872e 0x193a077c0ef02fb 0x682336c66d0daa 0x3340b646d58302)) (q (w 0xbb633a82ec91df 0xc2618583090b5d 0x2332185c287015d 0x9a41a148cd865a) (w 0x23ce0fe82dc91e3 0x177247ac6650595 0x10242c848f7894a 0xa1c05848f98b2e)))) (q (q (q (w 0x23f6032823091f7 0x175a47fc4a50aa9 0x240e2e489018a96 0x24162e4854b1185) (w 0x241e1d684dd08e9 0x2332481c5b31205 0x24261be83790546 0xb62485c0db0e3d)) (q (w 0x168c2d385f50a06 0x140e2db85dd0bb2 0xb62434c48f10d1 0x99c2fa85ab04c6) (w 0x243e152837c921b 0x5e60bb81790d2d 0x24462da849b0bb1 0x244e2e285450bad))) (q (q (w 0x2456125824d06d1 0x21a2345c68b07b1 0x138c23d49178b6e 0xaf446a88c69233) (w 0x246e26f847a91ab 0x1b9a48ec1450fa5 0x233248fc06500be 0x95a490c331101a)) (q (w 0xdfa191c3230666 0x14417a49238562 0xb43e94925809e 0xaf416d88c7018a) (w 0x24a622783e6924f 0x5c2495c4fd0a51 0x8c16e492d8086 0x1772497c0f902e6))))) (q (q (q (q (w 0x24ce25489318a96 0xdf41bf835f0645 0x95c19188b6926b 0x22de49a82b1054a) (w 0x248a49ac2a51199 0x111427d4923865a 0xac441f4937899a 0x1ab249cc37906fe)) (q (w 0x110427c46ad8d6e 0x24ee27284f88d6f 0x24f622084e309f1 0x137c49fc4c109e9) (w 0x27404f866a9283 0x6c40da817702ea 0x1414237409d8396 0x5d6499870a813f))) (q (q (w 0x17720d8c43709f5 0x840b641b58a7e 0xbfc478466b82e2 0xdf2478c2dd05b6) (w 0xabc41f494384fe 0x95a4a2c37906fe 0xdfc1ad835f0562 0x16cc489494786f2)) (q (w 0x113c2a685969293 0x253630287129297 0xc324a7c35b04ad 0x8c16b495182fe) (w 0x5fc0d049538042 0x173406282f692ab 0x25364a6871492af 0x256629d85370fb9)))) (q (q (q (w 0x5c24adc5690be9 0x18143f7495d8922 0x258629e859092bf 0x258e3d886050f65) (w 0xdfc43bc28110ed 0xb8616d82e1057e 0x11ba4b2c0450a59 0x16b416c496781fa)) (q (w 0x16b416e49698b3e 0x170c4b3496b8b3e 0x25b620484fa92cf 0x11f230dc61b0009) (w 0xa342ca496f89be 0x14b24b8c2a506fa 0x25ce27e853d0b96 0xbd24bac06307b1))) (q (q (w 0xd7c46649778086 0x20324bcc37f06fa 0x25f6408897b8c0a 0x71a479c5c111e5) (w 0xbfc1b4497f8146 0x260630387c286d3 0x20521a1c2510685 0xa2417849838c0e)) (q (w 0xbdc14282f4930b 0x173417b4987857a 0xbdc4c383689313 0x262e30287c486d3) (w 0x23ca46bc8d705b9 0x9fc177498d81f2 0x261c4588368931f 0x20521b4c2bd05b6))))))) (q (q (q (q (q (q (w 0x151c1f249919302 0x20fc1be4993889e 0x340038108932b 0x266602682f0932f) (w 0x243a4cdc4c908d9 0xcd4192825706be 0x267e302879c933b 0x268619a832504ad)) (q (w 0x17d24d1c6050f35 0x9441a249a58b72 0x13f429349a78496 0xd7c4c7837c9353) (w 0x26ae15289a0931f 0x5cc4d6c02508dd 0xbba4d7c59b01f6 0x1a0c31f49b186c2))) (q (q (w 0x26ce2d988688c7f 0x1f8a4c9c3bf1325 0x26d62e9860b0a76 0x24d64bc8935128d) (w 0x17cc4bcc5a90a21 0x16ac2af85f4936f 0xcc41bc82db05c2 0xaf4160815085c3)) (q (w 0x23ee02488fa9373 0x179a024c0490615 0x15842c2430b8aca 0xf261c183c88b0b) (w 0xf121e3c383078d 0xe041d243c58706 0x179e2468832874b 0xbda419c5b7118d)))) (q (q (q (w 0x172446149bb8b92 0x26fe2458966937b 0x832107c1e1041d 0x15742be420d83c2) (w 0x7ae0ef81ea8abb 0x22820f6c1df03d9 0x16e446d457d8b7e 0x236e2df88e69143)) (q (w 0x26da473c119120d 0xcec48649078b72 0x22361c0888c921b 0x22c2437c5cd10dd) (w 0x77c41448b1930e 0x186630c80049053 0x12308c6110009 0x196c12440058c2e))) (q (q (w 0x185e34983e88493 0x18ca1f4c69907d1 0x1a9c31e46338d4e 0x18a634186288c7b) (w 0x184230bc6c70c2d 0x1ae432246118d92 0x192e35c864a8c8b 0x1a2232dc6b90d0d)) (q (w 0x1ad400246838d72 0x92635a8248800b 0x190230cc6a50c31 0xfcc00946418cf6) (w 0xe061c0801287e7 0x4a33dc75b0025 0xe0c00946878fa2 0xe161c280128707))))) (q (q (q (q (w 0x4a1f6c3ed0025 0x1dcc00943f987f2 0x1a4e3e480128d13 0x4a34cc7cb0025) (w 0x1f5400946a58f6a 0x1ad63eb80128d4f 0x4a35cc7cd0025 0x1f3c00946c78f42)) (q (w 0x1c0e38180128d93 0x4a3adc78b0025 0x1c8c00946e58dca 0x4600883fc8027) (w 0xff2005c00b07f9 0x16dc46a400f801e 0x1c8e2de890c87fb 0x264a3b9c86f05dd))) (q (q (w 0x1534475478b80d6 0x443e947a1889e 0x1ed6404800b001e 0x1534227839b07cd) (w 0x4ec09883808f93 0x4ec09887d28f97 0x1f3e1a4882e8f9b 0xb9a3e8c5cd0a59)) (q (w 0x21cc16547d58cea 0x7d416082dc8faf 0x117c1d7861290df 0xd243d9487388ea) (w 0x7cc16e4349869a 0x205a46ac2bd03e7 0x13ca475c60b0c12 0x23d4417490d8882)))) (q (q (q (w 0xa8c157894e9327 0x2e24a7c37f06f2 0xb624dbc2810516 0x237c23149c1805a) (w 0x270e43c82ca91bf 0x17e42fb826710e9 0x16d424485d884cf 0xa8c12b48758b8e)) (q (w 0x44c30942af855e 0x271e0768698938b 0x8b24e4c0d702c1 0xb9a4e5c1e103be) (w 0xd8417949cd8226 0x1d342e782bd0296 0x7423149cf8f5e 0x1ecc1b0875093a3))) (q (q (w 0x275640f82e693a7 0x17da4ebc1171049 0x104404d49d98bc6 0x2776103851c93b7) (w 0x2c00780110d49 0x278610282e893bf 0x2044005800f0d69 0x271608d89c493c7)) (q (w 0x215a4f2c11705cd 0x92433c48578292 0x20d21acc2fd06b2 0x5243e946798b86) (w 0x53448e48358286 0x279e41f837a923b 0xb6a30bc6170d35 0x9dc14e469b857a)))))) (q (q (q (q (q (w 0x158414488aa84ef 0x5340a286a6853b 0x7840ef822e93d3 0xee01d851c93d7) (w 0x27b6198832f0e65 0x1b1201dc0390075 0x174c0af89ef8c6a 0x20444f3875093e3)) (q (w 0x27ce032822e93cf 0xcc416f85ab0bed 0x170c3f749f58b7a 0x27e603283d693ef) (w 0x5824fdc0310701 0x6c11749fd80ca 0x27de2de89f68037 0x1a9a4ffc5cf05ed))) (q (q (w 0x52c17c4a01820a 0x277e3e089de9407 0xba2502c2bb0de5 0x441c14a07822e) (w 0x160410e85289413 0x2c00786b89417 0x11fa506c7f70022 0x1b3a507c5cf123a)) (q (w 0xf62508c5c301e2 0x1a6a509c6310d1a 0x28562e1832f0206 0xdea50bc207045d) (w 0x20844704a198576 0x1ed250dc11702be 0x178c2fa4a1d888e 0x22ac2b885f4943f)))) (q (q (q (w 0x3c4fd4a2184ae 0x289633a86b09447 0x289e0af882105d5 0x278e408801113c5) (w 0x95a471c8e302bd 0x2822514c2b1054a 0x2f2504c3b5077a 0x3c41c14a2b854e)) (q (w 0x149c1448222945b 0x941ef42898a5a 0x3c42374a2f87ca 0x27064e082da9463) (w 0x1ac2185c4ad0615 0x28c05e4a338c6a 0x233c16d4a35854e 0x45c3a24a378206))) (q (q (w 0x271410582e89473 0x82e32e86590c32 0x107620f841d0a31 0x107e05f801f0179) (w 0x22d629388b50a51 0x1486290842d078d 0x1762063c0c70319 0x15520c6c5c7092e)) (q (w 0x7c04d4497893e 0x13e224fc0bd017e 0x10ac1e44555887a 0x28f62da846e9477) (w 0x28fe03a80f902e5 0x20aa170c5bd05c1 0x29062f0882b8b72 0x5c4086800d00fd))))) (q (q (q (q (w 0x251a521c66b02da 0x12a42ee499d933a 0x291e09f816c948b 0x12042718045078d) (w 0x4e442a4a4988fe 0x2c03f4a4b8922 0x293622a8449001e 0x16624b2c04312c9)) (q (w 0x86c1774a4f8ad6 0x15162a285da8437 0xf1a528c13f0901 0x120423f8a538856) (w 0x1dd429a877a94ab 0x5b402081728ef7 0x166c2d2850e94af 0x296e2d8890094b3))) (q (q (w 0x142a52ec1fb05ad 0x11c252fc56d03f6 0xb6c2d585fb0a0e 0x13f428545fb85ae) (w 0x2616146898494c3 0x26ea531c10511e5 0x266615e85c91332 0xbba532c04d0449)) (q (w 0x16d42ec4a678402 0x14fc27e88b494d3 0x47430d4a6b8b8a 0x1a541f48873022a) (w 0x15a441e890094db 0x191434a4a6f8b66 0x154424985da94e3 0x29ce07f88f28927)))) (q (q (q (w 0x146253ac48508d9 0x126c4984a778d52 0x29ee26485f894f3 0x240253ec44f0b31) (w 0xce445449018b66 0x6ee0dd819e94ff 0x2a06271843d09e5 0x1234541c44f09f1)) (q (w 0x2a1e0f082e4950b 0x16ba544c81f0d75 0xbc2364a8b89fa 0x237c0ad4a8d88d2) (w 0xb6c16089fa91bf 0x3640ad4a8f85ae 0x2a4e2df846c9523 0x275a54ac49d1085))) (q (q (w 0x1aec2e94a978392 0x2a6e22a84f69533 0xb5a54ec3b70a4d 0x16e42f94a9f83ea) (w 0x256e2dc895a9543 0x21ba551c0e70595 0x12740b6486f8b82 0x2a9e2e58480954b)) (q (w 0x17e2554c26d03fd 0x172c4284aab866e 0xa261e0828890a3 0x13ea556c5bb1335) (w 0x152c2ea4aaf8892 0x69400f816a9563 0x110c27c401f81e6 0x2ad62a985dc9567)))))))) (q (q (q (q (q (q (q (w 0x2ade23f842b0901 0x21ea55cc4a902d9 0x123c42a487b899a 0x103423748558b8e) (w 0x128c5344abb88da 0x2af62d9818c94d3 0xdf255fc68d07a9 0x17142a24ac1868e)) (q (w 0x2b161ab89e49587 0x11fa563c4c708d5 0x22f2564c47b009e 0x1342404acb8b8e) (w 0x2b3e030815e959b 0xb2a367c5bf0d9d 0x14ec2e94ad1863a 0x2b56034816895a7))) (q (q (w 0x17e256bc5a31591 0x139442b496d92da 0x2b66265846c90af 0x2b6e222839307c1) (w 0x219256ec32f0341 0xcc442d4adf8662 0x4cc074861c95c3 0x179c440800e95c7)) (q (w 0x8f4142837c9103 0x15a450f4ae58542 0x1f2603a87c8943f 0x4f41de8adb1101) (w 0x13440d0488180d6 0x2b9e1db83de95b7 0x11a2574c39707bd 0x1752575c5bb080a)))) (q (q (q (w 0x154c44e4aed8aa6 0x124e2e38492913b 0x302577c3170591 0xcf44324af1811a) (w 0x10fc2a68ae895e7 0x160c2c84ae9876a 0x2bde100823095eb 0x11a257cc5bf08d1)) (q (w 0x3ac3674afb898e 0x4ec035817095fb 0x2c0635e85d295ff 0x11a2425c5b91095) (w 0xbd2581c4c90b76 0x170c16e4b05842e 0x1145284b0781fa 0x17245344b098b9e))) (q (q (w 0x2c362d682f49617 0xb72587c5cf08fd 0x7fa588c2bd0b82 0x7d45884b1384d6) (w 0x256c4d58590962b 0x4434c49ab8ad2 0x2c5e3f5800f0016 0x2c6607480f90d31)) (q (w 0xb6258dc5cb08fd 0x216258ec1f5057e 0x17341784859853e 0x14ac2e583c4963f) (w 0xd5434b4b218a52 0xc40ff469786a2 0x2c9619e87209647 0xb4c122827f0481))))) (q (q (q (q (w 0x4438142419156 0x2c9e387800b001e 0x62a30ec0f10c39 0x1114007418b860a) (w 0x47c1734b29887a 0x2a42596c81f1657 0x8411d4a918392 0x16fc4764b2f805a)) (q (w 0x62e0c581c091db 0xe422bcc5790a21 0x27840f54391898e 0x196430c86450256) (w 0x115c3af49e18cba 0x77c5774b318936 0x2cce2a9875295df 0x56c59ac9ef0ba5))) (q (q (w 0x2ce62a985d6966f 0x143259dc5510eb9 0xeb428e4b3d870e 0x14144b34b3f83c2) (w 0x7844f94b41960e 0x4140f949f383be 0x53443541f38b86 0x2d0e302876690d7)) (q (w 0x26725a2c7651269 0x18243b54b478eca 0x24145a5c7671693 0x19ea482cb450eb2) (w 0x5825a2c0e901f2 0xd7c43f4b4d93de 0x24ae10e892a969f 0x1d625a8c455017d)))) (q (q (q (w 0x2d4e3b2860b128e 0x256a5aacb0902e1 0x1c8c1408257060e 0x1d94198837f06f2) (w 0x2d660c6876696af 0x1d8c0fa856914c1 0x2d6e29985bd0a6a 0x2d5c5a4cb490eb1)) (q (w 0x78444d876a96af 0x2a6640f8a9896bb 0x2d5c5ac4b5d96ba 0x2cfc59d4b598b7a) (w 0x226c3ac4b3b8a66 0x1ac433a85030662 0x17143b587631676 0x1d840f088530bba))) (q (q (w 0x140e482875716b2 0xba2429c11102e1 0x78444dc5d31512 0x195c02989ea9677) (w 0x174c59d86c510a6 0x14cc2a78b598ea6 0x140c3b389050eae 0x24145ac875696bf)) (q (w 0x5b25acc5030ece 0x4444298069168a 0x241459d875690a7 0x2d6442985030ece) (w 0xdfc58e885890a7 0x9025acc7590662 0x1d744b5896900f2 0x1d942b48b5b0a16)))))) (q (q (q (q (q (w 0x140c3b381f50b7a 0x2a3a120c85316be 0x2d1428485811156 0x13f43c585690b1e) (w 0x14dc3ae8763089e 0x214c12087530a76 0x1d9c2de876516be 0x4433d42418a06)) (q (w 0x214e0058503801e 0x1b7c5a280a116a1 0x14c031829302d2 0x1cdc32b89eb1396) (w 0x174c08881290d8a 0x24143ab853b1676 0x2d6c5ae8b588dbf 0x1d5c3b286df0ea6))) (q (q (w 0x12a43b385bd120a 0x12443b084a70eba 0x47c3b042418482 0x15a453d46df85d2) (w 0x17745988760968b 0x2d6e46185c716b3 0x2d625aecb570ece 0x168c4ad4b5990d2)) (q (w 0x16f42998b5896bf 0x1d9a5accb570ece 0x15465ae8b570aa2 0x1b7a5b0c11f05d1) (w 0x8bc327881f10d2 0x7842a8875d00ca 0x16f4482875703be 0x2d5c3b382410df2)))) (q (q (q (w 0x1d9c5ae8b3316b2 0x7ec450424196ae 0x1b7e24386ce8aa3 0x632434c11f1675) (w 0x103c1d24b338b6e 0x2d66303876a96af 0xdf2598cb310bb9 0x2a1c4e583470526)) (q (w 0x1d4c35886750cae 0x2d6c2998557167e 0x23fc489875d0ec6 0x1d842db89050eae) (w 0x2d643ac46b1922e 0x1ac612087690d62 0x1da4482c6050ed5 0x90635887670482))) (q (q (w 0x2c82358c9050ecd 0x2c72543c52b084a 0x58258ec5c10642 0x12544404b2183aa) (w 0xb3c18e87189103 0x1d540ef80cd01ee 0x12843674b598482 0x1d7c43c8b590eba)) (q (w 0x2b5609d8ad496b7 0x2d762da84a315b1 0x2cec29d885b0ea5 0x2cec0888aa49677) (w 0x2a963ac8b5d0ece 0x1d5c5a98b0b0ecd 0xc3c18e8719154a 0x2d645ad8aef0592))))) (q (q (q (q (w 0x1d5443c875f03be 0x17244884aa58482 0x2c2e59c875295df 0x2cee3af8aef0d61) (w 0x1d8c2e289f31615 0x16d4452875d167e 0x1ab432988690ece 0x78408f82e90ce2)) (q (w 0x21a624d85dc8d5b 0x13ea358c6b10a66 0x229622784990996 0xb3406686b10d59) (w 0x2a9437c8b3b0eae 0x1d7c120875503be 0x244c3b146ad90f2 0x1aac24b875d167e))) (q (q (w 0x24143b385b50d5a 0x7845b044978ebe 0x1d5c2e488ac8d57 0x1ab4337875f0d56) (w 0x125c29989050ece 0x1be425185dc8d5b 0x1d9c24b85330d5a 0x176a24bc75f120a)) (q (w 0x115c24b45db8b92 0x1ab6253885c892f 0x17da358c5c91671 0x39c187871909a2) (w 0x1d540ef82cd0592 0x152c59849058482 0x194642786509227 0xa4c164889f1395)))) (q (q (q (w 0x77c1bc837d061e 0x214a427c2410eaa 0x13d457584e709c2 0x1d9424e84c909f6) (w 0x78417481290e6e 0x125c3b484570ebe 0x12744cd47378df2 0xb34066889f8b76)) (q (w 0x77c39b866f10f2 0x125c3b484570ebe 0x1cde37c82410eaa 0x109e27a842709f5) (w 0x19ec581840f001e 0x17dc07d80eb0bc2 0x1d94187889f14f6 0x227e264849d0b76))) (q (q (w 0x125c3b48b471691 0x1cdc3ab89130ece 0x244c30487668e6f 0x113c24c84fa9227) (w 0x1aac4ce87569397 0x1da43b28661103e 0x2192355c737092e 0x1aac1648737861e)) (q (w 0x1324120875503be 0x125c3b484570ebe 0x24aa24bc9130eb2 0x125c3b546ab8b9a) (w 0x125c5658760892f 0x7c28149138a96 0x1d843b284d109be 0x1cc0b9401f892e))))))) (q (q (q (q (q (q (w 0x214e3b288528a07 0xf8e1cd807507c5 0x2142495c13310a1 0xf8c495867b027a) (w 0xf8e24b87610776 0x44409f82e90ead 0x214624b876103c2 0x1344271896d003d)) (q (w 0x39c2d1871908fe 0x1d8444f875f120a 0xb2418782cd092e 0x7e120875503be) (w 0x16442cc84290b09 0x14ec1f1875c92db 0x213a1f1c9130ece 0x14c117484f868e))) (q (q (w 0x334338816f0ca6 0x78442786bf05ca 0xf8c120875503be 0x421f1cb470eae) (w 0x19ec58d84810856 0x1cc2368abb0986 0x39c0b7875f00d2 0x1c6456086bf019a)) (q (w 0xf8c3a982b71132 0x77c3b281e10b96 0x125c3b082410eaa 0x5be5a387570b72) (w 0xadc4778ac10d7d 0x9043aa81df03c2 0x1daa1f1cb470eae 0x1984354851b0bfe)))) (q (q (q (w 0x77c0f082cd0d7e 0x146a33dc2410eaa 0x27ac32786a90bfe 0x14dc0f0816b00a6) (w 0x3343b589130ece 0x244c3b385370cf6 0x19bc43c801e82d7 0xf8c3a9816b05ca)) (q (w 0x2d1c3ab816f0ec6 0x2d2a00fc5b903c2 0x7e00f87591226 0x178438c80c715b5) (w 0x1d7c48280e70bc6 0xb24066830f113e 0x21443378879059a 0x77c2dc801f0272))) (q (q (w 0x9043aa84970ec2 0x7e24b87610922 0x214a063c0310749 0x16442cc8583080a) (w 0x142401881ff0542 0x178419f88af0a16 0x15a441588650b52 0x13442dc82410eca)) (q (w 0x15bc224859882d7 0x15c42c1825682df 0x214c22085990b2e 0x18243ac8a2902de) (w 0x178c48987670eca 0xcfe41581e18bc2 0xf8e24b893d0ec1 0x14d43b1857f1355))))) (q (q (q (q (w 0x214c1f1848d0eba 0x1d6419f84cd097e 0x1d940f085d30c12 0x21e435e84970ec2) (w 0x5ac38c80d9059a 0x244c3b3801f0df2 0x1dac0ef82410eaa 0x5ae22a84f8803f)) (q (w 0x24f426684bf10a5 0x125c3b0849109ea 0x16ec242899a83c3 0xb3430680cd0ebe) (w 0x77e24b876103be 0x1be219fc2410eaa 0x9043aa81e103be 0x78643c8b0083bf))) (q (q (w 0x14cc489876703be 0x78419f41df803e 0x7c29989130ece 0x90619b84d6803f) (w 0x214c19fc4cd155d 0x1be424884e309be 0x1d843b481df003e 0x244c5a1401f892e)) (q (w 0x215a00fc76b003e 0x3f458c41df891a 0x125e24388ec87c7 0x24aa306c4a115f9) (w 0x12643d0467b892a 0x1be6253878a8d7f 0x29fa38cc5c51169 0x101c57547538b82)))) (q (q (q (w 0x1d5e2dc8a1e8eab 0x21aa3acc4a70f91 0x121c574475d8b9e 0x1d86261882c8ebf) (w 0x28da3b1c48d1501 0x110452647658b86 0x1da62de8a208ecf 0x42e0858009021d)) (q (w 0x43e29585a50a5d 0x1202295c44f0ecd 0x10440d1452f818a 0x13445794767881a) (w 0xcf426a85fa8ed7 0x4451144d58206 0x1dee4ac877a8bf7 0x1e2e48f88a70e09))) (q (q (w 0xe323d0c7d70ba5 0x1344390438d803e 0x1f262ab88b88e43 0x2d02207c40f0bf1) (w 0x1f5e25185d90b4e 0x31a416c0f110dd 0x1424285884f881a 0x146a428c56914de)) (q (w 0xeb428c427984f2 0x214e08f815c8a37 0x215e2b8833b0bf1 0x21ae09e81330d69) (w 0x21be00680070219 0x7b244fc1051459 0x3a40b648a784b6 0x12740b948af8266)))))) (q (q (q (q (q (w 0x2c00886e4916b 0x13da45cc6ed001e 0x2c0a477c449099e 0x11423e4905890a) (w 0xeec48d49138082 0x110c005491f8b96 0x167c238492b8896 0x27600f809c8b3f)) (q (w 0x183a0bcc01f02f1 0x7c002460f803e 0x184600f8610800b 0x184a30dc01f0c35) (w 0x7c30c4613803e 0x197600f865c8c33 0x92232cc01f0cb1 0x7c4394249803e))) (q (q (w 0xd6600f835890e7 0x82a4cdc01f1389 0x7c536420b803e 0x1a5e00f86969357) (w 0x166200fc01f13c1 0x278614989c5886e 0x8322edc5530bb5 0x14a2326c6190c9a)) (q (w 0xf3428e49eb8a86 0x9b41318592879b 0x17162e2880493e7 0x164250fc61b07d1) (w 0x15a42cc4a218a9e 0x103e206840e9447 0x1c9a447c5ab111d 0x1e84516c0e101b2)))) (q (q (q (w 0x293624884fa946f 0x11f2536c13f161d 0x14b253fcb1b078e 0x8662e582190786) (w 0x2a8a04cc2730131 0xe2450f4a81862a 0x2a962e68b04943f 0x2b6e2d485ad0619)) (q (w 0xb32535c56114d5 0x1dfa574c6c50c46 0x113c2c74aeb856e 0x2692579c55f0ac2) (w 0x142a4d2c55f0aca 0x157c1f88509018e 0x14ec5754afd8ac6 0x2c1654c882e9603))) (q (q (w 0x259a1b9c3731349 0x170c07e8a57151e 0x14a4028852692cf 0x2c2e09f82f4934b) (w 0x157c2b285bd0be9 0x2c6654c82e4961f 0x3140b94b31840e 0x81c1724b3982e2)) (q (w 0x2bae29b8aea9677 0x25f246ec20711b9 0x81c513437386e6 0xf7424d8afc944f) (w 0x152c2c785dd0c2a 0xdcc40483dd8b66 0xdce2b1855f0ac2 0x158c2af856107b9))))) (q (q (q (q (w 0x195434783d887bb 0xa4c3ef80630466 0xfec1fb82bb1172 0x78c284838707e2) (w 0x163c21b85630a16 0x1dfc57985610abe 0x2cfe0e7815e8cab 0x52c09f874b164e)) (q (w 0xf5408883ad141a 0x14443d6838705de 0x8c40f18201040e 0x18d432b868f0466) (w 0xfc42e986c50d86 0x158c2af83fb07ee 0x19542a687df00c6 0x22e43bf83730526))) (q (q (w 0xfc41fd83f70576 0xdce1ee880915d6 0x25f232ac0e102b9 0xf7440483730b72) (w 0x25f6103823086e7 0x29961788a6505e5 0x2a42575c0fb1169 0xdca5a0c6690c66)) (q (w 0x24845874373856e 0x5ca406c253101a 0xe9c0874b0f81f6 0x47c3124b438402) (w 0x2cf60f18b3c968f 0x1f7a5a4c02f0749 0x174c2998b0115e6 0x202429f87189697)))) (q (q (q (w 0x1ffc2b185611696 0x2d0c1eb471986e6 0x1f7c58080630462 0x14f42c78af3086e) (w 0xaec15b88b90efe 0x15841498a6b1012 0x157c1fd83f707e2 0x1b1432b83730ffe)) (q (w 0xdce38c86c30d1e 0xfc62858b230a11 0x5b2079c0f302d1 0x136427a43f781d6) (w 0x136026892c87f7 0x17ca38cc4cb09ed 0x24b62af85650b76 0x29ae36286751655))) (q (q (w 0xdcc3e086091021 0x13242dd8a8c95e7 0x2d0e30488089603 0x2bcc40485b315f9) (w 0x2bcc404849b094a 0x129657988090bba 0x1292579c5a105e1 0x19d417244a58a96)) (q (w 0x46440e4afd8d8a 0x12945a14b4b83a2 0xdce40883730f82 0x1f02252c0650465) (w 0x1445664b538c12 0x157c2b08590959b 0x78c1684b5986e6 0x2d7607089c296b7))))))))) (q (q (q (q (q (q (q (q (w 0xf1a5b0c1391635 0x15844b04b638096 0x28824b0c3730abe 0x28861b9855f0ac2) (w 0x170411781e30a21 0x158c510877f040e 0xe1c36286570ffe 0x174c361868f07b2)) (q (w 0x18421b83dd1012 0x164429984550dda 0x15842ca844f0fbe 0x19625b2c3730abe) (w 0xd440f4899b9336 0x8bc17482790532 0x1dfc103897d1676 0x1aa45b287970a9e))) (q (q (w 0x1b1435d86750cae 0x14cc408855b0ba6 0xf7440487ff0b22 0x1f7c22a86ed00c2) (w 0x157c2b08595089e 0x1814406427986e6 0x156e1ee88091022 0x11bc3bfc02d03fd)) (q (w 0x93c2df84850a22 0xb2a127c5630abe 0xd841bd8b65861e 0x3840b081cf0e96) (w 0x1fdc510824f0fd6 0xf5c1ec83ad070e 0x1b0c31a86230d1e 0x156c3cb85d30d8a)))) (q (q (q (w 0x1bb403082790f5a 0x1ffc22784550fbe 0x1654299843712c2 0xdcc2af85610b22) (w 0xf74404870f0f82 0x9e630b843a849f 0x3be162814101dd 0x93c40883dd1685)) (q (w 0xf6603283d8849f 0x10ee32c82050c25 0x45608a811d0c35 0xba22adc4c91259) (w 0x2d4a01bc11f006e 0x18141ee8809101a 0x11aa2b0c3dd1012 0x2d4c4044617804a))) (q (q (w 0x16e42d746ed87ba 0x19ac0b6810d058a 0x1fdc24885cf027e 0x158c2b2889908ae) (w 0x1fac127856106e6 0x134455545638ab6 0xf743d088088e1f 0x292a3a5c5610f2e)) (q (w 0xdec2fa836b0b36 0x115c3fb874b061e 0x158c387872f01ce 0x94c2b2855b0fd6) (w 0x1e5c1b9855f04aa 0x1bb44bd824f0ac2 0x1652127c3dd1012 0x93c408425388aa))))) (q (q (q (q (w 0x93c2998b58849f 0x3ce03980f2849f 0x2c9212ac2c502f9 0x1540ae43738662) (w 0x156e2a68a2287bb 0x1d3a2afc33106fd 0x1cd22b0c7b11362 0x8ba2b1c865067a)) (q (w 0x1596103897d114e 0x19da376c6090e69 0x1e72124c31f0492 0x267c3cd431f8c12) (w 0x1cbe22783de8cef 0x182438a474b8a8e 0x1eb607a887c8f2f 0x14b23e0c5a31055))) (q (q (w 0xd7c12b47df8442 0x1fae12782f306b6 0x262a00ac0150035 0x1814405401b8c12) (w 0x1ffe2b485948fef 0x113c404c54d07bd 0x794414480d894e 0x24b62bb85109023)) (q (w 0x93c39a88b70f65 0xc3c5ad890692c3 0x2a0a4bdc56910ca 0xa4589498b894e) (w 0x147e103851e933f 0x14224d8c5a90a11 0x95a510c4fd0a7a 0x93c4464257849e)))) (q (q (q (w 0x20fe127883e911b 0x22c23b9c24f0ee5 0x93c45f48b1849e 0x233e12788ce917f) (w 0xc8a466c24f1199 0x93c49c4323849e 0x24d612789349273 0x251a43bc24f10ed)) (q (w 0x93c4a24947849e 0x26561278994928b 0x22aa4d0c24f1341 0x93c1b448ab849e) (w 0x2426127890886d3 0x253a005c24f0015 0x93c133494f849e 0xabe12782ae84cf))) (q (q (w 0x42007c24f001d 0x93c3b44011849e 0x1d9612787648ed3 0x28a2295c24f0a55) (w 0x93c4ce4a23849e 0x22de12788b6933b 0x2202504c24f1411 0x93c42c4881849e)) (q (w 0x28a61278b2890b3 0x17ea495c24f1255 0x4bc353424f849e 0x299e533822e8bf7) (w 0xbba541c00b0eb5 0x443634aab828e 0x443534b138016 0x10f4514800b164b)))))) (q (q (q (q (q (w 0x10f44f14a29888a 0x3c364443d888a 0x24a2594c00b0022 0x2a0a5a1c0790ab2) (w 0x1a22541c011001e 0x2162344c00b0022 0x2d4e1bf837906b6 0x4d4055818b038d)) (q (w 0x2c0078b248157 0x2c962538b428317 0x230437a80e70df9 0x2d660fa88c69687) (w 0x2e25adc60b0d49 0xab412b40b98146 0x4645484b678542 0x2da60e48b369523))) (q (q (w 0x17045ac4b6b8232 0xd9c1b2825696b3 0x2dbe187893896db 0x4a5b8c5a112a1) (w 0x2dce0058011001e 0x1bfa5bac2690bf1 0x3fc381490b9216 0x1a225bbc6f501da)) (q (w 0x3c5894689801e 0x2de61ad82569627 0x2aaa106c27b0419 0xaa441f4aab842a) (w 0x2652154c37906fe 0xaa419a832510b2 0x2de61af8b788553 0x2bfa5bdc54f0485)))) (q (q (q (w 0xe2c50f4aff894e 0x21fe1b3887e943f 0x95a5bec44109ed 0x22fa462cb6d118a) (w 0x22dc3994b7f856e 0x15a42dc89b09703 0x7aa5c1c82b0a9e 0x288c1bd4b8584be)) (q (w 0x8de11b8172970f 0x1f4a5c4c13702d9 0x1c425c5c1470282 0x1c525c6c73101b6) (w 0xf825c7c73501b6 0xda25c8c445072a 0x2e4e15e88d70fd6 0x314003813b0211))) (q (q (w 0xb6c45588f08213 0x2e5e0f888a0972b 0x2e6609781350fa5 0x1ed25cdc5810a51) (w 0x3b40be4b9d8982 0x115427d40ed8582 0x2e7e27387b482fb 0x16525d0c40909ed)) (q (w 0x10c3e94ba38b06 0x2e9e2bb8256974b 0x1ad25d4c40d0749 0x1a43534bab80d2) (w 0xbc5ab4bad80e6 0xb745abc50f0a16 0xdfa5d7c5a50b4e 0x2ece4ca8bb184d2))))) (q (q (q (q (w 0x2ed626084cf0021 0x1c7638e83370f11 0x20025dbc1810f69 0x284c0af4bb9821e) (w 0x2eee0fb83a49427 0x154c0fa8baf1185 0x2e762678b9c9187 0x2ef62b583930a19)) (q (w 0x2a7e54f896916ad 0xf5a461c5b71185 0x13345414bbf80c2 0x15dc41f4bc1897e) (w 0x5725e1c5f506f2 0x4d42fd4bc580ae 0x4d409786b48bf7 0x4d64928382825f))) (q (q (w 0x2f1e0a081470d4d 0xe925e4c6071025 0xeb455f4bcb8892 0x2f362b68594957f) (w 0x67a5e7c4470b31 0xc8c399419f8302 0x2ede5db81c297a3 0x2f4e25f84cd0f69)) (q (w 0x95a298c3c50a61 0x26c42f94bd59736 0x26c62dc85750726 0x92245dc3471175) (w 0x5ec0db424984be 0x6de25484f882f7 0xde212fc0e70e69 0x7a44084bd7907e)))) (q (q (q (w 0xde414082669023 0x20fc0e1426786fe 0xde4391883e97b3 0x198c0ae4bdb8abe) (w 0x21462d8885097bb 0x25461bd89511445 0x2c8c1d28335081d 0x14f4284850b0062)) (q (w 0x2c8e27e85b90ad2 0x143a5efc06b0fa5 0xe925f0c39b03fa 0x16625f1c1fd081e) (w 0x288c1c9824f087e 0x93e28585090bc2 0x234a5f2c7571445 0x16a412748d38b72))) (q (q (w 0x15a42dc895b0eae 0x14241988be2849f 0x13f42b48b230a16 0x2f8e299877b0b72) (w 0x157e3ab8a230abd 0x1d325f3c2af012d 0x15341274be986c2 0x156e227855a849f)) (q (w 0x1a4a5f5c3251446 0x2fb6008800b001e 0x2e164648b850bf9 0x2a7a5f7c66305a1) (w 0x15fc4f14a9f83ea 0x2f7e03a8bde97e3 0x163a54ec57f1539 0x9a42854bf38b06))))))) (q (q (q (q (q (q (w 0x168c2d2895b07e2 0x2fd62a585690b72 0x178c5fbca0b04ad 0x103c0634bf98b52) (w 0x256c2d486150a16 0x2fee2a585690b62 0x5c2530c53d14c1 0x178c5d34bfd826e)) (q (w 0x2ffe02a815e974f 0x2e9e2fb8ba70bf1 0x22821a0c2ff0681 0x1442450c57716ea) (w 0x2cb43164b7584d2 0x300e0f282c89803 0x14c202cc0590461 0x14c605680a9051e))) (q (q (w 0x2624edc02b13b5 0x123448f4099882e 0x7ce15e81f2923f 0x2632602c48b14d9) (w 0x1214580498d857a 0x2ef62a68bbc9603 0x2f8226ac5c109a9 0x17345054be18b82)) (q (w 0x2a762a38a9c9417 0x25f23ebc5b50fad 0x172c241497d8a6e 0x2d862728b60980f) (w 0x2eba055c00d0155 0x152c4284baf8b36 0x2a7e2e08a9e90a3 0x2daa143c2870a61)))) (q (q (q (w 0x16e45e1453181b2 0x11a428085dc96d7 0x168c26485f30936 0x2d82280c5b11222) (w 0xfd40554b618922 0x2f0e03288528157 0x214652d85a510a1 0x58252dc28304ad)) (q (w 0x1c12604c1db00c2 0x199459d4c0b91fe 0x303e47f8850981b 0x1e025cfc4e1173d) (w 0x25fc4624c1193fa 0x160445548c596da 0xe94224840f0b1e 0x13f4530850903fa))) (q (q (w 0x103e2b485bd0a7a 0x56a4bfca250a39 0x18943164a2583ae 0x30560f482cc9827) (w 0x1c6a366c6cd0e09 0x2e7a38dc6fb01b6 0x305e27d84f50892 0x1caa60ccb9f09ed)) (q (w 0x201260dc70b01b6 0x2f2a60ec7850a6e 0x9a41f843db87b6 0x21f25e5c4fd14c2) (w 0x95a43ec6f516ee 0x27662de88ab13b2 0x17ca60fc0110e7d 0x2f2c4324c218bc2))))) (q (q (q (q (w 0x11aa611c53d0ad2 0xabc05e4c25805a 0x6e449580ba984f 0x2940e341b98302) (w 0x133458b4c2989ce 0x15042be4c2b897e 0xe742884c2d89fa 0x95a617c5bb0aea)) (q (w 0x13443934c318502 0x2140dc4c338992 0xc4418c865c8373 0x30de22f864c986b) (w 0x47c596862506aa 0x3c008838086ab 0x2ffa61cc3a3073a 0x79400f411d823a))) (q (q (w 0x99e19b8266803f 0x18941aa803d08e9 0x23921aac6a1023e 0x49c43948e5823e) (w 0x28405d41278c26 0x2ffe2138c388177 0x2c00883811605 0x109c3b08449001e)) (q (w 0x1d8624e84c909f6 0x18623b9cb790ee5 0x34e61a80d301c6 0x1772581c5b914c1) (w 0x198c16547d78fae 0x226a61dc15b186b 0x30f629b889b840e 0x2f2a61fc0cd0595)))) (q (q (q (w 0x30ea5e5c5690a7a 0x2222620c11901b2 0x22cc41745498a92 0x95a444c3570252) (w 0x1f5436248b38b02 0x1843f047d58ba6 0x9341b54c438dde 0x2fbc0b04c458496)) (q (w 0x236646c83d697df 0x20ac5c185e11871 0x25fe4bf82e8988f 0x31023ebc4a30fad) (w 0x3344bd4c418392 0x16524bdc5bb08e2 0x11045be8c498862 0x14443bf84709897))) (q (q (w 0x26845118ba28eff 0x31362208ba3864a 0x16a42f0877f1872 0x132453d85f3066a) (w 0x1f82627c5bb0ad2 0x1d8438a4c119822 0x25ec1c383d500ca 0x1b1436186230d1e)) (q (w 0x20143f283ad0ba6 0x308c3bd879d0f0a 0x314626489cb0b76 0xf5403287610e01) (w 0x188c347897b070e 0xeb42e986c50d86 0x1e243b887bd0f6e 0x308c3bd8c510c12)))))) (q (q (q (q (q (w 0x25ee26489cb0b76 0x1ebc1b8867d1675 0x1bbc178834d03a6 0x9fc15382810e9a) (w 0x11042ca8c190526 0x95c61c839d0b06 0x1f0c3c0830f0efe 0x30bc62587b4854f)) (q (w 0x2004153826904ca 0x178c2f0897b102a 0x308c44785a30b52 0x13242b4882b10ca) (w 0x1f52153c5bb189e 0x25ee094867d86ae 0x160c2c7850505b9 0x308e2388c390882))) (q (q (w 0x18c44028387157d 0xb4c0b08a61120e 0x14ec0328c23019a 0x1c543f289d903ae) (w 0x16ec2b187c70f0a 0x17842b4888f10ae 0x272c54a88650662 0x109a2b1c4c91056)) (q (w 0x30bc48389df08ce 0x18244ec8c2305a6 0x223c42b85bb0ac6 0xcc42f085a90ad2) (w 0x1324153882b10ca 0xe1c2998abe8ac7 0x241c28586311002 0x3341698c1114c2)))) (q (q (q (w 0x27640eb80651846 0x1f0c39887110fc2 0x2a544e585630f02 0x223c2d485e10662) (w 0x215c2b4882b10ca 0x16ec15384d50992 0x158e4d08ba6854f 0x2e5c5b38af504ad)) (q (w 0x153c2b485a90bc6 0xadc57a89a0957f 0x2b3e0ea8ace95eb 0x311a444c4dd1111) (w 0x2d9e264882b157e 0x47c4bf42a7854e 0x41a4bfc207075a 0x23d45954b97818a))) (q (q (w 0x2e9e251886c91eb 0x16ec608cc3908d1 0x14041534c238992 0x30be2248b16854f) (w 0x312e08f882302bd 0x2d2a42bc85713b1 0x14e44bf49d989ba 0x2d2e42887ec92ff)) (q (w 0x2b4c35d86a90a39 0x147610383ad0a76 0x1f622afc3310abd 0xa9c22b87770a3a) (w 0x103e2078b228a3b 0x1474591c99d0f49 0xa9c3f6840f0fd2 0x18243f8440f88ae))))) (q (q (q (q (w 0x103c627c7b90a3b 0x103e22b82a70fda 0x29bc5fd8c4d1855 0x103c15384570ad2) (w 0x1944ec8742989b 0x17542548707038a 0xeb45fa83410602 0x10c43f488ab04ae)) (q (w 0x9942bf8283086a 0x1fc422085990b1e 0x29bc5fd84d11856 0x16e43ec85690a96) (w 0x31343dc840f0eee 0x2c5a0e2c2a708ae 0x16642208c2b1842 0x15a42a782b702de))) (q (q (w 0xa9c0e284570b72 0x2d2c1538457189e 0x26820e2c2a708ae 0x2fac127440f854a) (w 0x1fb24ecc1c50bab 0x27643dc851d11fe 0x7160e282a708ae 0xa9e05e826f093d)) (q (w 0x16a419a833107e1 0xfc62b4882b10ca 0x1c7228ec0a7093d 0x48c093437386e6) (w 0x16c08a412390e6 0x49e02d89c8822b 0x186a38ecbf10b2d 0x11d230dc0dd019e)))) (q (q (q (w 0x145e35086250a2e 0x189640285350fc9 0x1e4e3c985350f19 0x1dfa465c3ad1195) (w 0x1141ef477f96ea 0x219c38a49c987ce 0x2766082870290cf 0x5c45a5c0eb1755)) (q (w 0x7240af4b758cd6 0x1a1a5f5c1191757 0x1a1e007800b0022 0x1fdc304899d0f7d) (w 0x2d365a685d28fef 0x1fde4d987f7100d 0x1a1a4d4c57f1351 0x203a343c4bf099a))) (q (q (w 0x1eae3d587f50fee 0xfac223858513e5 0x80c21d47f78496 0x1fbc35f87e28407) (w 0x176e2d985da8877 0x88a4f9c59d16e1 0x2dc6294852700a2 0x12ec16585df0bd9)) (q (w 0x288a2efc31d01ce 0x248c49c89950642 0xa16142894297f7 0x2cda610c4bf1481) (w 0x7143f34b37822e 0x313e0ea8b4c989b 0x31460ed81d10db9 0x17e2028c05105f1)))))))) (q (q (q (q (q (q (q (w 0x2d322b8c571066a 0x166c5794c538a76 0x1fe422b863a95e7 0xed61da847a8c77) (w 0x165262ac4e316f9 0x12341da4c57885a 0x31662e783b589c6 0x25a62dc4e509ed)) (q (w 0x68e0d181a1004e 0x1b0632986c10ba5 0x1e84322831903d5 0xe2c1c484590d2a) (w 0x1af4574884908c6 0x138c2aa4c5d8ba6 0x17c59f4555891a 0xe04504874a967f))) (q (q (w 0x3c008800b1652 0x173c5284c5f891a 0x283422b8b1694a3 0x43403f817298c3) (w 0x318c49e800a98c7 0x1244521813d0266 0x290e25f84d1099a 0x318e212800f078d)) (q (w 0x81c362835705d9 0x2ca45898ad31126 0x2fb400589e30d12 0x44425f84cd17a6) (w 0x109c6178a4c85db 0x224e24884f509be 0x2dcc2048405120d 0xb2c16480e703c6)))) (q (q (q (w 0x188c432830f066e 0x2f8c21385d30d8a 0x6362d8818c920f 0x63448384490f69) (w 0x13d426f8427149a 0x2a0a483c8930922 0x137c4838be38892 0x290c52684f5084e)) (q (w 0x2a0c2258a438922 0x13d426f8427149a 0x241e23089070922 0x29fc23d85cb05d9) (w 0x24ac00780110706 0x1334248844309de 0xc4441442ed897e 0xb9c16582050242))) (q (q (w 0x188c0f481e505ca 0x174c3628ae90cea 0x1cfc29d80e706ae 0x1a245898b7313c6) (w 0x2fb400780110016 0x24ec2718bd30d0e 0x634248899d09f2 0x20a625f84d1099a)) (q (w 0x6344ce82ed1485 0x2f02176c90708c2 0xbb427c882909c6 0x290a176c491120e) (w 0x132461584e31566 0x224a414c2ed0922 0xbb617688290ec2 0xbb2414c4e31565))))) (q (q (q (q (w 0x25bc00842ed8abe 0x21bc0868163078e 0x12443b08b7b0a92 0xa3444c828515c2) (w 0x58e176829f06fa 0x27aa2a4c59b1079 0xdf414682850b52 0x15245248aa1053e)) (q (w 0x102408681331672 0x58c2668a4d0eaa 0xa7c44c849115c2 0x39c4e1416385da) (w 0x2ab417386990cde 0x4cc36380130eb6 0x58c0b68a570222 0x22645708491133a))) (q (q (w 0xdf41a3837f061e 0x140a0b1c2ed053e 0xa7c1428163165e 0x216a0b1c2ed0922) (w 0x24f417681631342 0xe0440641638922 0x2c008800f1412 0x30840b189370aaa)) (q (w 0x139454241638922 0xbb6272814e853f 0x1202204c54d07c9 0x1524240475b8b46) (w 0x20f6003814e901b 0x216e0a681450701 0x20fa41bc31d106d 0x30e457d4335866a)))) (q (q (q (w 0x224e2df8bed10df 0x236a44cc31b1805 0x29d2483c1fd12d6 0x11ea495c5c30206) (w 0x182435a496f8706 0x290e22b87a493d7 0x115c3dd4a498f4e 0x2a16586896494eb)) (q (w 0x20e2550c32306f1 0x364512862f10f2 0x28960e287909073 0x16cc2878aa90c29) (w 0x15a45814ab38a96 0x2c3626581a49607 0x4fc6028a530901 0x1442529c48b0b9e))) (q (q (w 0x14dc2e945758aea 0x2cbe21283c69627 0x11aa601c9030d8d 0x101c27a446b8996) (w 0x30be25e84f4980b 0x132c4954c6589be 0x124409c88829257 0x319e03286549107)) (q (w 0x31a61bc887706fd 0x11aa635c48508d1 0x139c055446b893a 0x31b62718ac88157) (w 0x204a637c4df1591 0x31ce3038c71838a 0x8ea63ac5c308e1 0x3ec2374c77842a)))))) (q (q (q (q (q (w 0x3a407c86b898f3 0x4c409d86b898f7 0x31fe07a816898fb 0x320603480730d71) (w 0x21161e5884511ed 0x23de221844b13c5 0x320e3ce87d70fe1 0x8ca642c1f50f39)) (q (w 0xf044d448e391c6 0xf9c22986f2990f 0x25b202fc05300be 0x114e125826304da) (w 0x151640285c50a89 0x16d42a2897f108d 0x211e3c287f1102a 0x1eca43ac8750ff9))) (q (q (w 0x1c5443a884710da 0x16d46418c850936 0x1712423c7f1102a 0x22b22e2c85f12fe) (w 0x171424d85b5013e 0x1944117486d8f0a 0x33429f8805040e 0x1714456886d0a66)) (q (w 0x14fe3c2806503c6 0x14fe29f8aef0f65 0x1c5429f88450fc9 0x171610382e88a7f) (w 0x309229fc53f1029 0x152c22946518062 0x7fc1318bb088a7 0xb1c2518a69135e)))) (q (q (q (w 0x128c0da8452908b 0x11fa0dac2c703fe 0x19440da445389d2 0x13a625184c9036b) (w 0x6da0dac4a30369 0x12f44f184e70882 0x1f3c3a881b5098e 0xc5c1648661103e)) (q (w 0x1f1c0f184e9102e 0x2e9c3d941b5908a 0x2cec2a241b78b6a 0x1d443308349103e) (w 0x217c18b8a4b0592 0x13a40da88170ffa 0x21143e381b705c6 0x78c3c2853f0946))) (q (q (w 0x5b20dac8150b6a 0x6de09781711696 0x6dc07d802302e5 0xd2615a8bb2836f) (w 0x1ad2251c49b1569 0x20520a1c1430292 0x1fc442381b50946 0x6d60fb86b48293)) (q (w 0x13a63f582c304ad 0x36416681171681 0x173c020814e8a7f 0xed41f08143018a) (w 0x28244f1843d0bce 0xed62438391097a 0x14ec27e82190f09 0x8663f285330c4a))))) (q (q (q (q (w 0x137c61c8afb13c5 0x1e121f0c5bf09c6 0x1f9429d8219036a 0x278c43585e6836b) (w 0x121c1c883b5097a 0x1b7c1cb8497005a 0xdfa10cc7f10b7e 0xe4632b82330526)) (q (w 0xe461c886c50ba5 0xe443e38b4511d5 0xb4c3c281b500ca 0x78c3f881f501e2) (w 0xb4e0a482190fca 0x2c6c18e86250f41 0x132439a8b97102e 0x1e7406683e10996))) (q (q (w 0xf8427a439188ca 0xb4c0168391090a 0x8640a487f10e2a 0x12f42638c6285a7) (w 0x11f458d84f509f2 0xb4c245886b07c2 0xb4e10c87f1005a 0x11f458d8c6309f1)) (q (w 0x2aec23683e1097a 0x11bc018886b0432 0x1fc42df82d30916 0x12ac2158c388723) (w 0xed62e58b1b0902 0x16bc2568c871871 0x6d42e583b50192 0x32627f85bf0c4a)))) (q (q (q (w 0x6d60fa80650f09 0x14fc0e4879d13e2 0x11b40f184cb0e6a 0x1d4442d87b30b7e) (w 0x32408880310286 0x16fc237846d013e 0x1f9416983910e2a 0xed63f881490432)) (q (w 0x10c6216843108f9 0x20dc1ea81b50f39 0x1b1436186230d1e 0x1cd440b83a70ba6) (w 0xf842658aad08fa 0x27c1c380c9076a 0x1fc42df846f08da 0x1c5410c87e505a6))) (q (q (w 0x285a04fc1490722 0x2cec40240c980ca 0x1fc4242809e836b 0x172c1e08918813f) (w 0xb4e0328b4c8433 0x2aba1c8c5c31461 0x2dd40b643b5898e 0xf8627e87d087ab)) (q (w 0x10f606c831d05a1 0x2b4c36286230591 0x7fc01186bf0fca 0x9a45bc88910f0a) (w 0x11963ce81e3061e 0x13f4011896500f5 0x307450c86bf0b9a 0x174c4e987e50a66))))))) (q (q (q (q (q (q (w 0x18cc35e8a9115a6 0x78c21e866910f2 0xb8c0a981c5102e 0x4644e9407b8f0a) (w 0x98c31a837b02ba 0x19456981ff0d8a 0x6943f280cd005a 0x1ec39a84cb114a)) (q (w 0x1e741718785133e 0x24d43fe846516a6 0x1ee04f81490fe2 0x165c47c8455012d) (w 0x68418282570b02 0xd1c30f80cd034a 0xc7439a84cb06f6 0x2a1c2cb443d861e))) (q (q (w 0xc8c01a858108cb 0x33c06e87350c9a 0x30da23ec20101b2 0x11f40ae803700ba) (w 0xba41a3827b06f6 0x19a440f86331656 0x13f421e82c90cc2 0x205c3f286250a6a)) (q (w 0x10f6299811f038a 0x1cd44ca853f0ea1 0x78c15b843d114a 0x1e740f881f70452) (w 0x27c40d68474887b 0x82c3268037007a 0x37418d831306b2 0xb34164827b019e)))) (q (q (q (w 0x188c3508b2b05d2 0x174c36286bb0cea 0x8a40fa879d087a 0x71440b81e3101e) (w 0x1ff408f836d0fe2 0x52403d87b3013e 0x3741898202806f 0xb341648899019e)) (q (w 0x33e33a862305d2 0x16fc51080231551 0x2b4c3f283970d7e 0x30f440280cf0d8a) (w 0x205c0f1880f0f3a 0x33e3c2811f038a 0x227c0d6c4bd18e9 0x15ac1db83bf13c6))) (q (q (w 0x12641cb85090e96 0x307429d87e509fa 0x170c3c285d30a66 0x278c27084f886b3) (w 0x1d2c5f583b70ea2 0x1264227873500be 0x142402fc56b114a 0x14ec3f284fd072e)) (q (w 0x170c3c28533183a 0x33c1ac86c50c6a 0xe5c24c8390876f 0x11f608f889a887b) (w 0x11f4402805f1441 0x170c3fe854d072e 0xd6436286350f0a 0x17e3fe83b7019e))))) (q (q (q (q (w 0xe1c28389c507b1 0x115438e43d98a7a 0x15ac29e86f3035a 0x2c320d6c5c31442) (w 0x2b3c04b8735065e 0x28842b581ad0166 0x3340fd81fd07b2 0x12945e188050526)) (q (w 0x78c02f87e512fe 0x18d42e18785023e 0x1b0c34786c50cae 0x1ff41db80cf06b2) (w 0x1fc403d87b3006e 0x288201bc149013e 0x307429d87e5072e 0x129202fc2290b7e))) (q (q (w 0x17c3c2407b8a76 0x2ce47587c680bf 0x27c3fe81c5006e 0xb4443340378292) (w 0x33e01b81e3019a 0x23aa0d6c26b13b5 0x52404f87fd038a 0xede016850286b3)) (q (w 0x20ba1eac89707a9 0xb24330881f1582 0x11b42658735063a 0x544416879d0b7e) (w 0x78c45a8a57046a 0x1d443fe81c5102e 0xedc1ea82e3036e 0xadc5bd41b7893a)))) (q (q (q (w 0x12740db816c87ab 0x1a402683d4836f 0xedc0db80eb0d6a 0x1f1c04f87f1093a) (w 0x6de01b871506b2 0x278c47b82a30a39 0x183426384bd00fe 0xcbc01186b51086)) (q (w 0x22d452b8269119a 0x6dc3ce886712ce 0xd643e387f1093a 0xdaa1dbc0370e2a) (w 0xdd4097889705c6 0x934131826902da 0xb1c24e81ff0496 0x4bc01188b4825f))) (q (q (w 0x17c0f080ce825f 0x7fc39a826d063a 0xb1c097802d01ee 0xd643e381b7076e) (w 0x71440b80370e2a 0x1fc40a4809f0ffa 0xde200838e805b 0x16e45818bbb1441)) (q (w 0x27e26f847e80bf 0x1d2a067c2b70479 0xe6463c412f8776 0x6de07b846a8293) (w 0x15403284030719 0x5840cb84630186 0x188434f815b024e 0x29fa02ac0db0c66)))))) (q (q (q (q (q (w 0x15cc5e740c389ca 0x15ac2a78598824f 0xe7456341e18892 0xa3e14780b086b3) (w 0x41a1c6c28d04ad 0x2abc541438f800e 0xe66610893d1782 0x286a1dbc44117c5)) (q (w 0x218455843d58392 0x126c22b878e87b3 0x152c4d987910bba 0x165c138838c8807) (w 0x268a1c6c2ff0b32 0xa942c2446b944a 0x19b4470447d8b1e 0x12b6191837a890f))) (q (q (w 0x147a23ec47d0b31 0x52c23f451d874e 0x24e415283228a3f 0x100c3cc453f917e) (w 0xa944d08be48a8b 0x16fc4378a828ae7 0x179e2e58c868b1f 0x30e4328c56b1441)) (q (w 0x52c2e784828cdb 0xa3e21a828e8dbf 0x15e02e80570c25 0x14ec2b4805f0ed9) (w 0xba238ec78d0f26 0x287a3a5c45b0406 0xe621d8c3b10756 0xa9a3e7ca25091a)))) (q (q (q (w 0x179a422c2a30146 0xedc27945e78a7a 0x216e137809a908f 0xbd2430c3c3154d) (w 0x5162e782c5028a 0x1512129c2bb04a5 0x15163e7879b0c0a 0x185a3e7c0fb1359)) (q (w 0xfac2c7461781f6 0x1314468458f87de 0xe3e006838e90cf 0x21ae26f84e31505) (w 0x18143cd84c9108d 0x211c610879a908f 0x1e642c7886b0c0a 0x13140cf458f8806))) (q (q (w 0x163e242858e833f 0x104601584110749 0x211e09d81310d31 0x99617f82651861) (w 0x5fc17c8049037d 0x36439441bf8586 0x1e463c8886b8e12 0x1062436c4e10315)) (q (w 0x1f7a044c39f0112 0xbe21cfc5cd077e 0x173410e86ab051a 0xc1c4ab869a877f) (w 0x13f42e685af0606 0x95a34dc5c1057a 0x170427e821d14be 0x31417a46ab8d36))))) (q (q (q (q (w 0x21be2e686ab057a 0x7ec285827105bd 0x21bc5ea850b8b82 0x13f42e6869b0d56) (w 0x2d5c479469b857a 0x1aae2e081fd17c2 0x1422437c01b102d 0x15a45fc85f71752)) (q (w 0x1f4402783bf1156 0xaf42e6839f0442 0xefe27e85510b82 0xefc2b483810a11) (w 0x170415e84fd0d56 0x18143f843bf8d36 0x17de30286b48aa3 0xe0243ac6090f89))) (q (q (w 0x143c0178b57073e 0xaf427e81fb0a16 0x1f42017c69b0b82 0x13f42e68221124a) (w 0x18143e9450b857a 0x225e35389bd0fa3 0xefc34d850b0d6a 0xefe15e84fd0d56)) (q (w 0x16ba285c5c114bd 0xf1402782f9060e 0x95c2e082bd0a4a 0x173427e8a0b0a16) (w 0x1f4435345258afe 0x1aae11081fd005a 0x1ad628788db0701 0x11842b489bd0d55)))) (q (q (q (w 0x149429682210d6a 0xefc27e85c10d36 0x1ad44fd85090b9a 0x13f4292852d0442) (w 0x17341df869b0b82 0xe0c0fe86b48a4b 0x13f429485270442 0x17341df869b0b82)) (q (w 0x161c24c83de8d57 0x2f841cb83830a12 0xefc3558525073e 0xe7e34d85c109fa) (w 0x2fe4293889717e1 0x7ec1c183ed07f2 0x16bc34d86b503fa 0x17042e684fd057a))) (q (q (w 0x17341e187de877f 0xe842bf800a8a4b 0x15a444b45878702 0x14240fe83ed17e2) (w 0x95c45185870a1e 0x14b4293821d005e 0x1a6c2e082bd0b9a 0x13f41cf8525077e)) (q (w 0x2c4518bf68a5b 0xe0c0fe850f0742 0x170415e85cd005e 0x13f429283bf0d36) (w 0xbe1cf852d0782 0x7f400583a10ae9 0x14f4017439f8b82 0x7ec19d82de805f)))))))))) (q (q (q (q (q (q (w 0x7ec2bc43bf8b82 0x2334454452d8b82 0x1c5a2bac5c116f2 0x115c384457983a2) (w 0x1de22d7c7070b0f 0x7ec496469b88ae 0x30e428446ab8b82 0x115c3fc46b58b7e)) (q (w 0x27623efc7ed0fa3 0xcc45ed489781e2 0x227e06c8b209137 0x15a4510884f1605) (w 0x22a62df8a8a909f 0x173c55283c70901 0x12a45fe44818eba 0x12f426387b48ebb))) (q (q (w 0x16c62d8863a917f 0x31f231dc4c91855 0x3f444b48d1827e 0x23de2688a9a912f) (w 0x26a2082c105120d 0x123409748f98a7a 0x241e2e78a02825f 0x2f2a2bac35f0ae9)) (q (w 0x134413349198b72 0x232e29c88ca84cf 0x2d521c6c2650719 0x168c5fc49258276) (w 0x17e2b4805e925b 0x1dfa064c5390191 0x14d4401477f8b7e 0x14d43d449578fc6)))) (q (q (q (w 0x3843cd49658f46 0x6c059479b8e26 0x25b61c986508167 0x164c294827f16e1) (w 0x262c25586ac8b27 0x267e29b88028d5b 0x1eda067c1f5019d 0x14ec3c149a18c16)) (q (w 0x18144ab49a98fc6 0xe4c62f49ad8c4a 0x145409785e7123e 0xd0e1258342923f) (w 0x26f61c18a510d8d 0x2716268833d0349 0x2024eccb7905e1 0x1ee2501c009001a))) (q (q (w 0xbf41734a0994ea 0x13f42a0884c85fb 0x25e44ad45418b96 0x285e2dc8569109b) (w 0x7f40fa83db0b25 0x298427e85cb0a4e 0xf6e2e0853d1442 0x16e02d80df02b9)) (q (w 0x164e2728c051275 0x12440b880450185 0x28aa061c1391106 0x7143f94a2b88aa) (w 0x2436271890c9463 0x2b5c23d8445078d 0x11162d183eb09e6 0x292e3f784570ff5))))) (q (q (q (q (w 0x30ba528c49d0922 0x101c27c4a5f89c2 0x128c525440789ea 0x123c57644a38f06) (w 0x16cc3c184a30b8e 0x29a603086f08947 0x13d253ac1d70e65 0x131c0c54a838996)) (q (w 0x23fc3f14a8b897a 0x25fc4d987fa9523 0x2a4425189330e26 0x128c4a488028947) (w 0x128c48187b08947 0x223644689288947 0x604548c4c10965 0x126406686ce8303))) (q (q (w 0x2a963fd84570fde 0x1fba553c4bd1395 0x205a554c4570d7e 0x1a8423a82e70c02) (w 0x14c429862d103e 0x1fec08f8aa51552 0xd5c3a74853874e 0x2a9c5148808954b)) (q (w 0x1fbc24c8853072e 0x33a404c7fb08ae 0x22bc52548538a9e 0x28a65288bad105a) (w 0x2aa607c80e90d4d 0x1bc2558c9a706ed 0xa141914ac79212 0x22d2576c24306fe)))) (q (q (q (w 0x28a622b87ef1452 0xa42577ca5102d9 0x14f410f810f0096 0x87e20a80bc8097) (w 0x2f21e4c5470791 0x12f461c8443014e 0x210c1c882a313b6 0x26e449786a700fe)) (q (w 0x2bbc4fb8473034e 0xcb44908a571452 0x5cc22b87ef12ce 0x1d3c3e785fa882b) (w 0x27dc3f78173082a 0x10565288aef08ae 0x284451f8a570d4d 0x115c3f784150942))) (q (q (w 0x115c3eb87ee882b 0x17ec47588128bf7 0xb2406982cc8bf7 0x1bc03386a681a7) (w 0x210e48f87fa8faf 0x62a497c44f1351 0x24bc553849915ce 0x1fbc2df839712da)) (q (w 0x200c4d4853308ae 0x200c42187830a6e 0x210e3c189a90a6e 0x1a9a497c921118d) (w 0x2a52099c13d0266 0x17ec3e2496d897a 0x1f3c09987fb082a 0x170c07e816d02e6)))))) (q (q (q (w 0x105654a84cb093a 0x2eb22fdc5c30f9d 0x115c3fd8173115e 0x1fec24884150fde) (w 0x26a620a87ef08ae 0x276e22c845b143d 0x3a40998bad12b9 0x115c3fd89a901f2)) (q (w 0x118a099c4150fde 0x10841eb49a993b6 0x26a41ab84390c06 0x2124369868f0e9e) (w 0x1ec426d84e50de2 0x33435e86bb0d86 0x14c58489130fae 0x12440b8816d0ba6))) (w 0x4cc421880b0fc6 0x4f401a800d102e 0x10543f784570ff6 0x843))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(10,10920940888539839766533),(13,138551351042169),(15,421967749017621098016838501415330152333316),(22,11073994836),(23,15503646901),(27,1459212464192790532),(29,1612345848115683335),(36,113260906021007),(37,8781690615065086386311),(38,118758464233607),(40,74356280566225577106915463),(42,1062180362136924143384868921369),(43,1787969185918369801),(44,89464347903039054343880711),(45,10330559509787341668357),(47,9335092949372880093353),(61,89464975092337560468619289),(68,71334740884036637108084869),(76,130302598054029),(78,47522051017480196892684665266186100740),(79,1108005919353659542),(85,932332544510337159),(89,16913006713),(92,6494042131301458346120),(93,7674561686727914750087),(97,968387183005393049),(99,954875284611965093),(100,89464311009554755215458329),(103,1044941228570124454),(105,93091199058786144311549958),(118,815238954265788563),(119,959367336615452819),(121,761194658957279365),(130,127557644492933),(132,7822243731756700311687),(133,954862087519273109),(135,1071984270166769830),(138,15089828488003660734473),(142,10330568516987066195975),(145,119998505593084561550729220),(147,1044947826982125741),(151,127008023060676),(153,1135006623242330236),(154,9076694401208206639236),(161,968361341193584766),(162,118209782268051),(164,9002984002601251709061),(177,139102650900633),(181,14899937425),(183,139103791849648),(186,136904633532440),(188,262466865186095392525568417819),(189,389329884951174371177438964367626783047694),(190,14765719697),(192,1126021967331451037),(197,1135026966690889852),(198,139104932782233),(207,8080633258427125235852),(209,66498447197157976588894352),(214,108312969576589),(216,14765719633),(218,11438017222887610966057),(219,117111142981785),(220,48060594305461619596001413),(221,67405731727066671241920652),(223,4989982851225372839188888946917520),(226,2072663),(239,118210990170247),(240,13758759081),(245,1315075283132653572),(246,1315079681447600132),(249,959367338091946117),(252,99517413433477),(257,262460819782225059435908317188),(261,51509735027116656698609248628595900420),(262,10847144917140509089798),(263,10847144912193109417990),(268,127008090284239),(269,855784546259615879),(271,8154397742013869072526),(283,8597155608787969843348),(288,139101979811997),(292,307041168638452088749129244700),(295,139101711376572),(297,130857722978449),(298,6752224489640178122899),(299,12483674284),(303,702630816807034901),(306,12819341489),(307,139104597057693),(315,11216408561937858002960),(316,3911115112128344326160),(322,12953444519),(323,609136323133382041685091147919),(324,4990047236500344320192460119933062),(327,131402243891334),(334,1139542110049312935),(335,14430052511),(339,62871669742819887648219278),(340,139101174309023),(343,106115355779217),(345,936843839980814476),(361,36573843294895179055702036),(363,103366241058964),(368,139101174407316),(374,67405547363205976796840070),(375,104465886920854),(379,1107989974220185750),(382,1396149423549374486),(388,1108019663919866011),(389,138555311235258),(399,98964167204916),(401,106115557081245),(410,1139516821416157343),(415,16980312269),(416,7084410015749225414812),(417,1135012671898640540),(420,869287647889318033),(426,8376949633909195151582347344945156),(428,118761551667348),(436,74357940782199410422628500),(441,1139514613868953628),(443,106115489980583),(448,108311694327940),(449,109411205955716),(450,124804368744580),(454,127557309030589),(455,810733705035423879),(456,972894630655205523),(460,1139529467410415668),(463,9335070434673412186245),(466,954875284611965060),(472,262474421489152474352848510994),(474,14497259725),(475,119860794654772),(479,1139510223473844372),(482,963883583378350214),(483,1035941177416278150),(484,8597146621932096512134),(486,108202698242191939462537254),(490,38385424085766414564270088),(492,1121531561642000436),(493,71939794170722952454521013),(494,10330361342607443001351),(496,1044962120432017574),(497,815235655193903188),(500,1837526928123871308),(502,112709740839044),(504,9335151507164225872040),(505,113809252466820),(507,972894627769270419),(508,120406322233476),(509,76170517971993845298725020),(510,1121499673590669445),(513,16711581748),(515,14899937485),(516,972891882211819656),(519,139101174472881),(520,116561655931021),(522,1135024216233681020),(526,1612345848116158543),(527,936845489248256133),(528,623982232769222869659096653916),(531,14765719759),(536,1076479072627450006),(541,1134981881210241096),(542,117111478722707),(546,75868581683011965159137485),(553,9076784491345179041942),(562,589329584920792344876689965190),(565,963869284827602996),(574,8707908164362255843521),(576,534855084335047943985632190614),(579,10957937967175269867545),(585,136905573982409),(587,120960709206217),(591,62871669684270893469147278),(593,16913473660),(594,89464347903039054343864345),(598,869299193499730077),(618,139102516584605),(619,139101979771037),(628,9076667379610174193814),(640,16980582613),(641,972870438513442949),(645,127558516908205),(646,129757942939812),(649,1396185707164590121),(651,124825465155388385798840342),(653,13208364209916567281737),(654,108206203155103788065808425),(655,9076798002144061350047),(656,1076488417469587590),(658,8560329705974398378119),(661,119860794556553),(662,1017926228882399405),(663,9076770979995400183955),(664,36573843357952170841579545),(671,12953313437),(672,127008023060646),(674,110512999227444),(676,139104798736604),(680,116556622143572),(682,14430101705),(685,16980189360),(686,1648378493358686254),(687,16980123829),(688,76169447826614099730939934),(689,1139544860908855470),(690,6004316231099708694555039738429444),(696,139102986444973),(697,16980123825),(698,106115691372725),(700,5829873724570430832665),(702,1044959372659728548),(706,131407076245678),(707,117657945415704),(711,968391029953650740),(713,118761685885087),(719,1022438075987951764),(727,117661972496408),(728,139104664338552),(738,1396172513025007638),(746,16980189377),(749,136903694672041),(750,16712007896),(751,563009332753899549),(755,15503909071),(763,657599221734547577),(764,139104060407996),(765,7969952806079227306117),(766,1387155418501259289),(774,117111478493331),(775,213856219611140),(776,216055242866692),(777,218254266122244),(778,1121526065158439108),(779,8117540287059971874949),(780,222652312633348),(781,1842001386330562566),(782,959366236768223379),(783,2287643992258964013076),(784,3514653),(785,3547445),(786,1035937873914699881),(788,3547409),(793,3514649),(794,3547417),(796,3416349),(797,139103053660244),(798,3514655),(799,3547423),(800,3350817),(802,3252517),(805,3252519),(806,30829305680793252013326340),(808,134155922415812),(809,3481897),(810,10330559516384411435016),(811,3547433),(812,1783483730447679532),(813,3252549),(814,1819512527466643500),(817,2531609),(818,2548021),(821,118757524684933),(822,9003051559345247076557),(826,3547447),(827,138550545686580),(828,972894630990749829),(829,1040449724912705683),(830,4686017987455433826326),(831,11400380605617169367072),(833,3252551),(834,1098981675319402643),(835,139103053660267),(836,981897982156013608),(837,12581147876616525348872),(838,3481929),(839,3514697),(841,900800198816596040),(842,1783483732595425356),(843,314468809833471633321831620652),(844,954843394345042004),(845,117659019157544),(846,1098981675319574701),(847,3514709),(848,3383639),(849,3514711),(850,864771401797632064),(851,1134987379439861884),(852,3383655),(853,1139534963693494445),(854,14698487961),(856,136905573720233),(858,8707908162163903733966),(859,14899937487),(860,963850593599782998),(863,14295834760),(864,19932323944),(867,819735405523927094),(868,1035908187637710950),(869,3416445),(870,7379400274594278998037),(871,118761551634580),(873,3383679),(874,8117553784115361456276),(879,999917328065290399),(882,657604719426961424),(886,85770027671580),(892,127007083143303),(897,684627416702812184),(903,139104060186781),(908,122060086575261),(909,6198808653876867432469),(910,626461740474014395408354975796),(912,1139532214645030940),(913,139100369068205),(919,1044953874296258756),(923,16980344893),(927,711649014467035166),(933,6287809446112160068887518296326148),(937,100617462063261),(938,1139529467276435661),(939,16980082875),(940,13490135173),(941,1130522268155822230),(942,1121496923200757896),(943,118211795869897),(944,16980287641),(945,120960709157065),(946,959366238379032733),(947,923346238124040346),(948,1139548157161939118),(949,16980025501),(953,1040437629076996246),(957,1035937876733272169),(959,584376010969034483218414731432),(965,900803498021822473),(968,7896017197252722999317),(969,8486403092796035375156),(971,83571004416024),(973,9297969744653746610197),(976,544992733543440404),(981,7181353014),(982,1139511323186667673),(986,1117012568181407864),(992,16980566236),(996,139104933036201),(997,887309742174822532),(998,9150409303414520447096),(999,9002984002598030352517),(1000,136353804124245),(1001,1116972980930379896),(1002,544992733677674518),(1003,9297848144166682435708),(1007,136353804877944),(1013,9076667379610442629270),(1019,8560325190828959309989),(1023,139104194527408),(1028,9298122893979111841817),(1030,76473265944738765915865238),(1032,51510160965145973619431956719197110278),(1036,846776247090651269),(1037,1860038328989564950),(1038,28412966809682178847457288),(1039,3383607),(1040,2547993),(1041,154485544902678),(1042,2287643980713353723924),(1043,38386530966984125631946777),(1044,118761685901457),(1045,16980590812),(1046,117110136447123),(1047,1396163717401862175),(1048,6936791010669057171596),(1049,1121499673590669476),(1050,9150553421901131186296),(1051,1387177408263856153),(1052,292763114783580182),(1053,981885336094474395),(1054,6715326495144419672197),(1055,106115691282591),(1056,119307280253000),(1057,1134999473396588649),(1058,515044718680813029445344657553),(1059,7822243730107432730708),(1060,3416405),(1061,139103792021700),(1062,9335151509361638473892),(1063,9335151506614537322696),(1064,139104932757704),(1065,106115020169382),(1066,136903627366550),(1067,139102986346670),(1068,106115355779241),(1069,918838238302544004),(1070,14765719753),(1071,136905774579798),(1072,1040450275608019079),(1073,9150274193224595308596),(1074,16980345020),(1075,9224371956382870790301),(1076,16712007893),(1077,7895909108658213396501),(1078,9298163429129906806908),(1079,138551351017593),(1080,1139548159443738805),(1081,119998505593084561550655492),(1082,1135012667737473145),(1083,105015844151461),(1084,3416373),(1085,16980222140),(1086,76471310414191377426645016),(1087,824254950418931862),(1088,118210990121095),(1089,118210788843673),(1090,139104194724048),(1091,1139532766012637389),(1092,572004986129932319),(1093,860291444891771038),(1094,8560262142083443777672),(1095,139104060407987),(1096,12953567401),(1097,8043753310768690954312),(1098,968374537145335958),(1099,959366236432547864),(1100,1387177408263987241),(1101,139101174407327),(1102,136905708208297),(1103,10330415388002196004872),(1104,1139538264241963181),(1105,9076897086833690108082),(1106,14295834781),(1107,1315079681783144452),(1108,1126035162276733106),(1109,139100905971886),(1110,136905708339413),(1111,972895729159970963),(1112,74357940741665912788271252),(1113,131407143190700),(1114,117108257226888),(1115,12953510045),(1116,981897982155816976),(1117,106114683756605),(1118,16712122600),(1119,1117014217918627960),(1120,810733700538114069),(1121,1121512868871053481),(1122,67102135271649454511538321),(1123,1098981675453816996),(1124,1387155418031357977),(1125,99135717629532080812924953),(1126,106115557138606),(1127,103915996954781),(1128,824242854582845526),(1129,139103792021668),(1130,9002835366219214913669),(1131,1098977826827509908),(1132,257515709381291294091886379016),(1133,1044959372659425413),(1134,93695551328666361425813529),(1135,27808430103891370167156756),(1136,11437553313091718209561),(1137,257506036793989633953746829320),(1138,819741999438700567),(1139,103367843513964111937658905),(1140,7674638263315883761806),(1141,16912425025),(1142,120960776315081),(1143,14899847325),(1144,623995531359238162279860240532),(1145,99517748904069),(1146,26296424243129542303227924),(1147,139103120367761),(1148,135255434059974),(1149,113260906135695),(1150,89464347903039054343880729),(1151,2040009),(1152,2040054),(1153,2039991),(1154,139102651064516),(1155,7932955736241568268447),(1156,106115624247441),(1157,6715317487940734992405),(1158,120960776331471),(1159,12953567407),(1160,16712122581),(1161,999917878961578119),(1162,105565935476894),(1163,16711868597),(1164,1139537712002793640),(1165,1108005919353659590),(1166,9150553435095270719608),(1167,15503909065),(1168,869298644079460476),(1169,12953493677),(1170,972895729294188679),(1171,614092010897345138692159750264),(1172,1044953874296242312),(1173,118211795656861),(1174,9335183032362355581100),(1175,73751596263963080833400956),(1176,2040024),(1177,2039961),(1178,12953510069),(1179,139102718107849),(1180,12953551007),(1181,118761685909663),(1182,14497276111),(1183,122060489293981),(1184,120411020517533),(1185,106115624198311),(1186,106115489849489),(1187,12953551031),(1188,2040039),(1189,15973556400),(1190,138548666638360),(1191,106115490046097),(1192,75564985024914070546145437),(1193,103366240837765),(1194,8117414171977157157012),(1195,9298194951023394496617),(1196,1035937873579024425),(1197,16980590780),(1198,118207768871048),(1199,1135023662853726292),(1200,106111328239644),(1201,138550679904310),(1202,8486403093895547002934),(1203,972894630118334617),(1204,124807187701924),(1205,124806717800596),(1206,120410818912409),(1207,74357129233564148096352388),(1208,129756332302511),(1209,127008023036070),(1210,99135754491495030840434705),(1211,9076622340863510519943),(1212,1130537662727880868),(1213,4686017987457581506591),(1214,89464975227449398050234376),(1215,3800421132487614603289),(1216,1116998269227999352),(1217,136347831435329),(1218,1108016912255041711),(1219,1107986125795221654),(1220,1040435979809628310),(1221,14899814553),(1222,100617461899397),(1223,106115154436246),(1224,136352327770232),(1225,26296424243129542303277076),(1226,106114684649631),(1227,954848893111279751),(1228,1121500773102297223),(1229,262460819782234068283491016708),(1230,16980123831),(1231,9298194909241751183401),(1232,900825486979965000),(1233,1135006070667681844),(1234,9076870068535266394247),(1235,1135011022027219100),(1236,841831266642862133021270769670),(1237,56826646987983072070380302455825178628),(1238,1135033563357323369),(1239,1112507869511753861),(1240,1139538263839187145),(1241,2040023),(1242,13873086560494963662889),(1243,860283745827127432),(1244,7896021713497137275014),(1245,1121500773102297238),(1246,65289927048272686871511094),(1247,968391031027835033),(1248,1098981675319574661),(1249,229252201357332),(1250,1139510222064353420),(1251,64079746868077093224218708),(1252,8560262142083443753095),(1253,14765695177),(1254,1396149973036507155),(1255,74961333785352945877303326),(1256,12544200348019940556805),(1257,869299739899117598),(1258,227053312335894),(1259,2287643980713756401684),(1260,9076667379610442629286),(1262,13208337187766832390185),(1263,981897982156210240),(1264,129757941997617),(1265,119860593524862),(1266,1396149973036556313),(1267,7121289985950399578142),(1268,9298127387684947132540),(1269,657599221734514753),(1270,869298644079050780),(1271,3088665),(1272,4464580457792821968904),(1273,9039760383413524357277),(1274,9335043399330074755220),(1276,99135754491495030974652441),(1277,108312969494662),(1278,10330505466592283009044),(1279,968378385771700374),(1280,76170185763930494244798588),(1281,900812294652584073),(1282,106114751381520),(1283,1396146123605008409),(1284,117661972824128),(1285,1044962122311065775),(1286,981902380337037398),(1287,74961592143371465166717048),(1288,972894630990749843),(1289,257515709381282286892631638024),(1290,959372835784401053),(1291,139101375791268),(1292,106115624304785),(1293,38385424085766964454301704),(1294,9150566960191495544952),(1296,134156258173124),(1297,12953534641),(1298,139102583685172),(1299,255034388472318876668064350216),(1301,96216999379084),(1302,954848886466486293),(1303,8560262142083443769477),(1304,139103657705574),(1305,2941209),(1306,936844940431990924),(1307,64078824368719077182971929),(1308,7895918079571503816727),(1309,1035950524204638342),(1310,1121515068766847124),(1311,972888032578576517),(1312,16980345051),(1313,116560447070262),(1314,16712007833),(1315,972895729294188692),(1316,117661972742198),(1317,138552828133500),(1318,120960709165209),(1319,127557309145264),(1320,138553028976764),(1321,69521167687169556727668870),(1322,74357424381469331073187974),(1323,118757524668551),(1324,135805256892580),(1325,131404123218092),(1326,103366241132692),(1327,120411020501151),(1328,134156258173092),(1329,117110136520837),(1330,74357424264358147099312296),(1331,732917933985560745725237952520),(1332,9297807599670575439881),(1333,1697904892435685401),(1334,999917878961954969),(1335,16980582620),(1336,1319612970976264268),(1337,99517748977797),(1338,9297861642865567080473),(1339,1860047126223708230),(1340,2040021),(1341,139104060350652),(1342,129757942980784),(1343,67103352950438944727810182),(1344,1387155418836803613),(1345,122060287942813),(1346,609136625549164755797656281223),(1347,589329584920792349826102902918),(1348,3088695),(1349,1135028616428109948),(1350,1098999269854716037),(1351,9002898420463094104198),(1352,1126021967331434650),(1353,120960776315028),(1354,120960574726297),(1355,2287643980163866370068),(1356,20871848040),(1357,14899970193),(1358,1108012517094449353),(1359,8560244123286015221929),(1360,106115624190109),(1361,1387155418501259293),(1362,9297870651718048931895),(1363,14698586313),(1364,9297974248804807917692),(1365,855784545857036423),(1366,139102718173332),(1367,14765719757),(1368,9298028306845488439452),(1369,9187496469987362930820),(1370,16711876777),(1371,1108004270019043478),(1372,136899466543252),(1373,1098997070630068372),(1374,16711868569),(1375,139105066934441),(1376,12953452607),(1377,136905574113496),(1378,1396185707164459033),(1379,9298028312343448879120),(1380,1108007568621101191),(1381,16712007895),(1382,1108004270018715783),(1383,10330505459994743455761),(1384,1387177408263856148),(1385,206716306792489),(1386,824251650810216583),(1387,1130525566757953671),(1388,1098997070629675156),(1389,1022421581635739802),(1390,8117436686676624883860),(1391,139102986444981),(1392,139101174407337),(1393,968373436022988947),(1394,1044941228167471268),(1396,207261498900500),(1397,117108257128581),(1398,8560158541697680384136),(1399,1134991228804431996),(1400,7674768869354344947848),(1401,134702926586022),(1402,76473265998777012165517481),(1403,10921224649951651635208),(1404,120960776315076),(1406,207262103035942),(1407,110513200767111),(1408,139102651064453),(1409,16980435108),(1410,4464580488031875031071),(1411,959366238378950809),(1413,9076766458802244731033),(1415,972894627769155717),(1416,100617461989524),(1417,206716307038249),(1418,100617462030484),(1419,981901280825409620),(1420,544992733677674534),(1422,106115422920873),(1423,1040435979809603750),(1425,1139527266909978678),(1426,110514073313433),(1427,981897982155882520),(1428,1035947774888738918),(1429,1396163717401862169),(1430,1860034479021023257),(1431,1035942826683719814),(1432,4464580496827968053289),(1433,136903627546777),(1434,18858582120),(1435,36573843213825437893599252),(1436,118757524660360),(1437,1396172513494884393),(1438,129757941899301),(1439,10330361345906179227665),(1441,810733705034899477),(1442,16980287676),(1443,1860034478551121945),(1444,954875284611965077),(1446,4464580457792821952520),(1447,869295345141883030),(1448,96766755192968),(1452,103366375415977),(1453,7084207323526202368121),(1454,1878047777884643353),(1455,16980566204),(1456,127008022716569),(1457,1035941177416278159),(1458,169337474686996),(1459,16980287657),(1460,36573843105737397166587924),(1461,1139548157631758495),(1462,105015642783903),(1463,12953313341),(1465,981897982155915292),(1467,6678405983748827086872),(1468,106115691372716),(1470,14899970255),(1471,106114214781085),(1472,1135013221251383324),(1473,139102986469545),(1474,93098061391700600899706884),(1475,106115624304826),(1476,972878135497531540),(1477,9150409306713055330424),(1478,9150287705672744869909),(1479,702645113209921557),(1480,7969916788280344510597),(1481,9076897063191639670932),(1482,604172774658078561908974387348),(1483,6641530511650326749316),(1484,9150301217023463555192),(1485,9076843046387410395302),(1486,1117014217448464504),(1487,1117015316825890936),(1488,130307027861709),(1489,9335115465172194959549),(1490,9150337241971252297848),(1493,10330316308810393894920),(1495,9113736524087724253348),(1497,106114684592287),(1498,121509860581523),(1499,5030587289350263811487800436637816),(1500,74962182511230070920511590),(1502,13758963876),(1503,99135754491495030974521361),(1504,1139532215585505332),(1505,84628017435285879810891796),(1506,10330505457795518857223),(1507,9297983259302731743356),(1508,1135043454063018049),(1510,130855843791021),(1512,9298028311793223303196),(1513,1139547059999326328),(1515,106115489955999),(1516,8191223658023794983062),(1518,1391626030229389320),(1519,9150490368207477612664),(1523,61662338081325388810788996),(1524,9150454360303662465054),(1525,10330568511489306730504),(1526,981897982156275784),(1527,18135842811238431282331656),(1528,1076487319165960318),(1529,1062977069368598703),(1530,1139547611499757736),(1533,12953493663),(1535,990911779286196421),(1536,1265559328208117785),(1537,1121476580557750326),(1539,1040453574143295638),(1540,10330505479785952739345),(1541,136899398795288),(1542,1391668913867513897),(1543,16980582612),(1544,9003002019749547385038),(1545,154485075001366),(1546,1387137825039876101),(1547,1117013668363755640),(1548,9150575966840859910264),(1549,8486204919017993052181),(1551,65894058146376852752597022),(1552,2072795),(1553,1139530566989422798),(1555,7674714831655569309836),(1556,932349587141869713),(1558,127007888842916),(1561,139103052660764),(1562,154485410668564),(1564,119861063303365),(1565,2213847997219260776468),(1566,544992183451983894),(1567,169334790389813),(1568,3210003713942242959385),(1569,9150485859658302169097),(1570,105015575683230),(1571,1139531666299666601),(1572,1062972121566273712),(1573,3210012722241076404232),(1574,139102583947348),(1575,36573843096727998553006088),(1576,711647910324084761),(1577,36572699452642472715517960),(1578,14765711567),(1579,1062963875161890992),(1580,118211393167543),(1581,120960709165215),(1582,164714279970276771891143207179901294845972),(1584,981902380739707084),(1585,8486484173537817460935),(1586,120411020517589),(1587,84627943648308485461057558),(1588,106115490070693),(1589,1098999269787607236),(1590,1108004270019043463),(1591,1108005919353659527),(1592,136347764326487),(1593,1116962534630023233),(1595,6752301057431852613767),(1597,7896021699202881994838),(1599,815237854485725320),(1600,7895967656007152246870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612836,get4 s2612836 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612836 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fbc22b895d0ff5 0xaf444a4439882a 0xe2c2b283b2912b 0x1914341897507ae) (w 0x6440d943b38d2a 0xf5c1d98423016e 0x12e425b81cb0362 0x3d426d83570e66)) (q (w 0x1a3c0b689130e9e 0x220c32b863f0c52 0x174c36286c30922 0x10c37888950f62) (w 0x10e402987d7008a 0x22043f18421096a 0x210c3c182c71016 0xd400688170266))) (q (q (w 0x1fbc22b87fb027a 0x44433e400d882a 0x6c5fd8aef0e9e 0x2aa440b81331086) (w 0x17045c94035801a 0xd43d8813f0b9e 0x115c3fd800d1552 0x204a006c4150fde)) (q (w 0x115c3fd800d1666 0x31da006c4150fde 0xd65a786a70082 0x58205bc39d0a59) (w 0x298208ac15b022a 0x14ec4fc41918b7e 0x6ce04582b28363 0x1e2420186090f31)))) (q (q (q (w 0x100c18f87988567 0xece2088274863f 0x1d643fb8b2503fd 0xe4e2a68bbd0726) (w 0x100c3cc899d0ced 0xe6218fc31f0f12 0x1e721ccca250922 0x10c11342b38566)) (q (w 0x13945628738844f 0x174c362867509ee 0x1e643ce831f0f0e 0x1e643ce846b0806) (w 0x29044d144158806 0x100c3cc8415076e 0x15143ce43b78f3a 0x1e64235879c882b))) (q (q (w 0x17c4d144218806 0xadc0f084210b1e 0x1e343c9853b0eda 0x1e7420187990566) (w 0x2f12159c415076e 0x10864d483b78236 0x1b1435e86351092 0x106c460871d0ba6)) (q (w 0x1e545e084d1099a 0xacc25a831f0f0e 0x1e643c784150f1a 0x1e643ce89a30806) (w 0x13244d1431f8806 0x1e643ce82b3063e 0xe6433b42b38806 0x100c3cc82b30dfa))))) (q (q (q (q (w 0x1840e789f08567 0xe662178b62863f 0x26a186c5e50619 0xa2c4db80bf0816) (w 0x26e466832d04ca 0x2b42201cc211419 0x2334159440b81ce 0x23745448b12882b)) (q (w 0x78457a84028847 0xc9451185690a9e 0x39c3b087e683c3 0x100e39482c70f22) (w 0x1de448c85d512b1 0x21e435e85d303c2 0xc3c19b84030596 0x2cc43f941e1858e))) (q (q (w 0x1f6c42783470a76 0x17544328a7b06f6 0x1e9c2dc85690ae6 0x100e3bc81e1133a) (w 0x256a217c1e110c9 0x12fc2668c61157e 0x2d9c20181e1085e 0x157c15941e18806)) (q (w 0x18143dd87fb03c2 0xaca0f0c7fd0c12 0x19fc165440395be 0xcc4159442f862a) (w 0x24bc07880348873 0x21642e18b1503e6 0x8045a34035963a 0x4cc38988530d76)))) (q (q (q (w 0x1a9a099c1c50ba6 0x33c1228043105a 0x21640998533020a 0x33e0e281f5163a) (w 0x7d406780350f61 0x15d41bc4035838a 0x2f1c2b040cf919a 0x1ec2099c7b10e9e)) (q (w 0x19421d40cf819e 0x72423089f100a6 0xbbc0888a630266 0x1ec450a8733057a) (w 0xd7c4a1800d0e26 0x33c3c188430f62 0x4ce0788a00819f 0x1ec406789031025))) (q (q (w 0x1f8c59a8bc2819f 0x1c4c24287fb0932 0x1d3a0f9c0cd001a 0x1940e487e303be) (w 0x1a7221dc15d02b6 0x11ae1b1883f119a 0x11ac3a7811716d1 0x40c399800d0e26)) (q (w 0x26a235c5c3019a 0x1bc402989b70052 0xcbc59a8b3f02be 0x27b40e481171242) (w 0x20fc3a7800d0e26 0x170c16d82dd11ae 0x26e42180cf0f06 0x26a21dcb350875)))))) (q (q (q (q (q (w 0x26e42180cf08d6 0x20fc22980b7001d 0x44408b8ab70e9e 0x1c4c06681f30876) (w 0x233452e40b7801a 0x27920f9c363107e 0x7cc3a743639532 0x1c4c05b836303e7)) (q (w 0x1cca05bc347001a 0x1f5205bc0b71256 0x1c4c05b87fb023e 0x7ca05bc347001a) (w 0xd1c006871313ca 0x16b405b81331532 0x210c3c1809b0b4e 0x243c490409b819e))) (q (q (w 0xb0435381fd05ae 0x7ce53180b78266 0x22a2235c6c10191 0xb6c19085cb0616) (w 0x754563430b8b86 0x27b40068713096f 0xc2c3fd811f13e2 0x1f8c032846b1006)) (q (w 0x1c4c0f986a7087a 0xb6c16e81e3001a 0x33c421809b016e 0x7ce2e181330f06) (w 0xc2e47189e11425 0x1bc43a782af0171 0x30e205cc1d50392 0x1d3c0c285cb0512)))) (q (q (q (w 0x47c08b861d0ff6 0x200c05c830b0222 0x141427f81ad08d6 0x1f8c50183870a0e) (w 0x298c353843d08e2 0x27b4006871305c6 0xb740f1832f0642 0x26c05b82db1242)) (q (w 0x4cc3c180cf1086 0x11c205bc1f30b86 0x2dc03287e3072e 0x4cc3c1800d0e26) (w 0x3a05bc1f30b86 0x1afa05ccc6f18da 0x1d3c0e48a1b00a6 0x1ccc006871303be))) (q (q (w 0x200c10388171256 0x71a0d6c7830b96 0x45c3a780a909ca 0x2484066843b0222) (w 0x11ac0f182d905ba 0x172c40181ad0fc6 0x1c4c3c185c30b4e 0x26c42180cf001a)) (q (w 0x6b605b892b0e66 0x1d3c06681170875 0x2b2405c84e51576 0x12144958733035a) (w 0x3438987830b86 0x6b605b8843019e 0x6b400688090e25 0x12dc4f841df819e))))) (q (q (q (q (w 0x343898065023e 0x210c3c181df0fc6 0x33c0d687fb0136 0xe741358be6819f) (w 0x132c23881a506ea 0x40c16d82bf05ae 0x33c4f687330b86 0x26e04d80b7000e)) (q (w 0x2de27e853d0a15 0x3192067c2bb0de1 0x131436a41ad890a 0xbe01782b283bf) (w 0x5962e181650f9d 0x7ce49885d11081 0x245c144c4570fb5 0x23fc498849b0fb2))) (q (q (w 0x16744a8430b8566 0x198c44f43758b42 0x10a45f6443b906e 0x130c26985910b32) (w 0x152c1f885730ad2 0x1f62214c4570fb2 0xa2624d848f0512 0x55c27081cf0e81)) (q (w 0x1b9c3c58893019a 0x13d40be842708da 0x18cc41b87250996 0xba4337867310f2) (w 0x10a43ee87e3040e 0x115c3ec85b51586 0xa2455a8775023e 0xc2c0f98c0b11fe)))) (q (q (q (w 0x7cc4d987da83e7 0x240c3d141f391fe 0x8ba0f9c8ff03e6 0x188c40882cd02aa) (w 0x44c08d86750cae 0x2c6461e86c506a2 0x6020aac2070ba6 0x9ec124418189c2)) (q (w 0x8be17482e705fa 0x2bca124c3b907bd 0x2ac427442898422 0x2de42e789ff05de) (w 0x151c1dd8a2e8617 0x49e15881268773 0x1d449483c91721 0xe541f58007094e))) (q (q (w 0xe5622b855080eb 0x28ec27c43bb83c2 0x12ac27d43c9889e 0x384574442989f2) (w 0x11ae1dd8a4a887b 0x12ae3fe84570fe1 0x1c9a25bc5671679 0x278a25cc72908ae)) (q (w 0xaca261c18b0c0a 0x10417744c5926a 0xaec05f44d38086 0x13fe30287e489d3) (w 0x9a45bc45058fc6 0x142e50a82b28a0f 0x1662296c7690565 0x151629e85690ae6))))))) (q (q (q (q (q (q (w 0xa94511832312a9 0x292c01a809a8a8f 0x3438940358ff6 0x15460e281e08137) (w 0x2a2afc9330e0d 0x181c3a843a18742 0x133c04881ba8ac3 0x2460c0800b11de)) (q (w 0x6ee26784c10015 0x271a2c7c44f1119 0x11d22d0c72701fe 0x1762095c12b075e) (w 0x2ed41c143af8b6e 0x47c51c41bb8376 0xc36184830c8ba3 0x45c562882118cd))) (q (q (w 0x1796187837e8bb3 0x187606c8bdd106d 0x128a314c1c91875 0xcbc159463f8c0e) (w 0x24c4247869a865f 0x2e12331ca790eee 0x4e40b646478c8e 0x19f615d8af08cef)) (q (w 0x57233fc9c10565 0x11c2341c05d01ba 0x45c18f469b8b3a 0xdf42078378863f) (w 0x67c1998096881f 0x20da0efc3ef03be 0x1dea199c9e50cca 0x107c040469d8bce)))) (q (q (q (w 0x24ac159441f817e 0x40e08182b28dab 0xcfe49e833f0d11 0xcfa37ec449110d) (w 0x1e1430287831842 0x5ba19fc6630f02 0xacc51187a10a66 0x17e41878331064a)) (q (w 0x904266856f0e36 0x26a425a8b7c864b 0x1bec3be871b076e 0x134427b43318836) (w 0x1af431a88490662 0x1a7422085d30d8a 0x26743b7877509c6 0xcc461086888663))) (q (q (w 0x12343048771064a 0xcfc24287770922 0xc963c286630f02 0x1de2198c6050f09) (w 0xcc43c181c5064a 0xaca192c6630f02 0x26ec15940f581ea 0xb0616082b28663)) (q (w 0x25e219fc3fd0565 0x16fc33643fd8b3a 0x198e29e85988b3b 0x19b618e89670565) (w 0xaca19cc3390565 0xb6415941ef83de 0xb7616e82b285b3 0xaca0fcc1f90565))))) (q (q (q (q (w 0xb6c15942f785ee 0xc8619082b285b7 0xaca196c32d0565 0xb7c15940fd81fa) (w 0xb5e16b82b285bf 0xaca344c8310565 0xb1c08346fb9032 0x17062e082b2820f)) (q (w 0x43207fc0ff0565 0x3a4159410d858e 0x3c607882b281d3 0xaca07cc0f90565) (w 0x16f415945b78b6e 0x170e2e182b28b7b 0xd1215ec2bd0565 0xafc1594345858e))) (q (q (w 0xc9e19382b2857f 0xaca194c3290565 0x7ec15941f583ea 0x7f60fe82b283f7) (w 0xaca0ffc2c703fd 0xcf415942d585aa 0xcee19d82b2867b 0xaca38dc8c70565)) (q (w 0x22c4159471d9066 0x1ce646782b28e4f 0xaca3b4c9230565 0x26fc159476d92a6) (w 0x1c8e39182b28edf 0xaca3b8c8d70565 0x22ac159477591e2 0x1df649382b28eef)))) (q (q (q (w 0xaca3c0c9870565 0x2424159478391e6 0x1e1e4b482b28f0b 0x269a3c4c96b0565) (w 0x273c159478d858e 0xb8617082b28f1f 0xaca3c8c9b90565 0x19e415947939422)) (q (w 0x1e564f682b28cf3 0xaca3ccc9f50565 0x1d94159429d853a 0x1e764cc82b28ecb) (w 0xaca3e7ca3f0565 0x2b7415947538ea6 0x1f7654782b28faf 0xaca3fbc8710565))) (q (q (w 0x29cc159480995c6 0xf8e1f182b29033 0xaca410cb070565 0x2a5415948319622) (w 0x1dae3b582b29067 0xaca420c8af0565 0x20b415944d589aa 0x42e163810a905b)) (q (w 0xaca421c98d0565 0x2e4c15947ad8f5a 0x21664c482b290a7 0xaca438c2c71685) (w 0x2e54159488796ee 0x3b607682b2911b 0xaca454cb590565 0x2ebc15948ab95c2)))))) (q (q (q (q (q (w 0x1a1634282b2915f 0xaca458c8c30565 0xb1c5fa48c1953e 0x21f643e82b29187) (w 0x1dfa1a0c2c70681 0x215c159477f858e 0x41608282b290af 0x2aca463cbfb0565)) (q (w 0xb1c5cb48cd858e 0x235e63f82b2919f 0xaca46ec9170565 0x15d415943918722) (w 0x226e44d82b28aeb 0xaca3cdc2c70f35 0xe7c159436986d2 0xefe1df82b2873f))) (q (q (w 0xe3a44bc8970565 0x1aac159438f858e 0x238e4b682b28d57 0xaca163c2c70725) (w 0x2714159439387b6 0x225644a82b287b7 0xaca006c00d0565 0x17ec15948d591aa)) (q (w 0x26e04d82b28bf7 0xaca478cc7b0565 0x5941594035806a 0x4ce09982b282cb) (w 0xaca2d0c5a10565 0xebc15940b7816e 0xebe0f087f88567 0x23ce3f689490fd1)))) (q (q (q (w 0xf72204c44f0811 0xd4c32e411b8236 0x1864315812d069e 0x50435c4005800a) (w 0x18444f412d828e 0xba4289899a87bb 0x18ae0f18a168a27 0x15ac2cc84050a19)) (q (w 0x227e06e8c14880b 0x79417283510a25 0x126c3f3451383d2 0x14fc3a285d91213) (w 0x17743fd88370e52 0x24042a587fd1186 0x322461c22903e6 0x199c40f86530a26))) (q (q (w 0x81c46185138cc2 0x25243f987f50ccf 0xb941a388909187 0x207c3ed88c30ef2) (w 0x1baa487c85f0cc2 0x8041ee823d0692 0xadc334890f0c66 0x217c46187790aae)) (q (w 0xaa43fd43498fb6 0x230c3bc8349106e 0xaa639487db10be 0x17441ab81c91049) (w 0x1ca443582a90e8a 0x2bb2154c85f02a6 0x24221a4c15d00a6 0x19cc319834901c2))))) (q (q (q (q (w 0x1d142e885dd158a 0x1de429f8557056e 0x7cc1e588c30552 0xd2648082a990be) (w 0x155e007800b183d 0x1d0c394c4570e89 0xafc19382de8ef3 0x6262578188864f)) (q (w 0x2e744a08a1d09f5 0x3042412c555091a 0x105242fc4850b7e 0x127456c4845908a) (w 0x230e4fe87e090d7 0x2a6a484c0cd02b9 0x2f2440a44c18982 0x124e2da8492921f))) (q (q (w 0x22fa48bc9bd0e05 0x131c249875f0986 0x124e24b84c9097a 0x1fba24bc9330fd9) (w 0xb7a261c1c50c16 0x285c20685ab1692 0x10e4432895b049e 0x30845ff424f8b82)) (q (w 0x16ae24289050992 0xb723afc1110ca9 0x2bf22d3c59b0b4e 0x23c6134919840e) (w 0x12043da807f0896 0x27c0b88ab70162 0x1fac126824b0922 0x4fc2e787d3058a)))) (q (q (q (w 0x2492240c1a70796 0x19aa240c4810922 0x1206240813f0922 0x1fe220fc455083d) (w 0x120622b87af0902 0x80c3a581af05c9 0x64c130801902ee 0x19a431080e7032e)) (q (w 0xb9a00cc45b1546 0xba20bbc1a90356 0x189a0cbc205024a 0x65c13080830c26) (w 0xe240e58177032a 0x17b423180190716 0x39c4e1866f08b6 0x19a434f86210976))) (q (q (w 0x6655186230da2 0x30c44184251275 0xfd426c84268107 0x2f4c27d417787d6) (w 0xcd449c4195927a 0x169c1594197881e 0x6ae49987f88353 0x7143fc41af83c2)) (q (w 0xf7c03583828397 0x5242a6844f07ce 0xe5c2df860d0942 0x15341cb872e80d7) (w 0x8d421685968293 0x9b408381ff0022 0x296428486cf0046 0x1ac1cb85bf0b4a)))))))) (q (q (q (q (q (q (q (w 0x131c553844f0a9a 0x441c142358d7e 0x13f46168a9d0046 0x2a9c26382350792) (w 0x52624981490d7e 0x1ac0a4838f0d9d 0x1ae1cb85bf08d2 0x526007843f0491)) (q (w 0x1ae03584cb11d9 0xe442a683830e5d 0x272211ac39700d6 0xe5c11a8149088e) (w 0x1ae2a6806b0cf2 0x52647285d10f4d 0x30ea035caa700d5 0x13c0284235823e))) (q (q (w 0x14624c806a809f 0x2ee2035c0f105b9 0x1dda078c201040e 0x2e0c1f8424997e6) (w 0xa8c051821e84c3 0x186a10fc415108a 0x19b208ac115023a 0x384604411d861e)) (q (w 0xa8e2488a6c84db 0x318a159c1fd0f31 0xb7623d84f3088a 0x7ac22c838914e1) (w 0x38421e8463003a 0xb9a00ec6bd1092 0x17e201cc2e50072 0x188c55141eb867a)))) (q (q (q (w 0x288448c870a866b 0x14ec2e985b90ad2 0xe1c37f870506ae 0xe5e1ab89d68723) (w 0xe5c3d1806518a5 0xe4619283910392 0x2d3459b80650f45 0x48440843c98392)) (q (w 0xb3417380390622 0xe4201cc3571546 0x1bfa188c99d0baa 0x1621c8c99d05ca) (w 0x65c37b40598a76 0xff45b543df8622 0x2f5c1bf857704c6 0x7ec426426396ca))) (q (q (w 0x15921fac5bd0aee 0x183c3a3864302aa 0x115408d81130a8a 0x267436e873b0e92) (w 0xfd441f411382ba 0xe1c50c811b8872 0x46c1bd43f58872 0xe1c08dc4390ae6)) (q (w 0x195c311811304c6 0x174c0ea86c50c6a 0x19429d838b169a 0xf7c1888387064a) (w 0x65c2ea87408227 0x174a131c1130622 0x19d4117431195d2 0x2cdc3d086c50392))))) (q (q (q (q (w 0x8be08b85d30622 0x30842aa893713c5 0x115c0f0438b891a 0x103e22b81ab07bf) (w 0x1542004c0091079 0x65c3a6442782c6 0x15cc5d1837e887b 0x13a221fc4410ad2)) (q (w 0xad411f845511f6 0x1954029822b064a 0x187c373863303c6 0x2b141ab81cf0ce6) (w 0x45c0708533104e 0x175421f87e50e82 0x30844494197832e 0x8ae0e287db090a))) (q (q (w 0x1f6c0b181970e09 0x175411587d908ae 0x175402f4197887e 0x14ec19282b702de) (w 0x2ca202fc1970a66 0xadc0b7805f1842 0xc9429a8533087e 0x308a02fc1970a76)) (q (w 0x17a115c4851842 0x65c29d832516ce 0x1ed44a48b2880bf 0x5bc1d083a4856b) (w 0x17cc2b982610bc2 0x16e44d9856917a6 0x10fc02f822b0a66 0x311c1f842618baa)))) (q (q (q (w 0xe862d887df17a6 0x14e426684bf0569 0xfc6299832507e2 0xe841f88b6710a1) (w 0x17c13085b10a66 0x17e21f85d5032e 0x23cc24b897f0b5d 0x1dfa0cbc4570fb2)) (q (w 0x20ac2d485e11872 0x18ec0cb856910ca 0x1c220cbc32508ae 0x65c3fc81ab0692) (w 0x1f220cbc43f0baa 0x1fe40d587090552 0x1f7a0cbc1c5032e 0x137c3da42618ec2))) (q (q (w 0x1bbc12088f70553 0x209c0e481cf0e62 0x58c38887ed087e 0xd2640a843d032e) (w 0x5bc2ca85211019 0xe3c46787550ade 0x2ab419b82a50f6a 0x12145a285631842)) (q (w 0x2f4c1a485bb1602 0x65c0b1843f0baa 0x1bd20cbc1971366 0x28dc3628707066a) (w 0x21c438343358ba6 0x17e418782cb145a 0x188c266856f0482 0x65c02f85d30d8a)))))) (q (q (q (q (q (w 0xcde6108b168483 0x1b1431187370bf9 0x65c02f83498ba6 0x1a1c11785568743) (w 0xdb42f483a1097e 0x3840cb805f087e 0x118c1c38a16845f 0x16341bf43a1896a)) (q (w 0x13941d085f909ee 0x232418781e3045e 0x1b1431185fd01c2 0x17c2e986bd1092) (w 0x3084593405f832e 0xcdc1ef843f00be 0x109c0cb843f0482 0x8ac0f0405f832e))) (q (q (w 0x10fc0cb805f038a 0x13345d085f880bf 0xb8407e8c4c832f 0x8ae02f8163081e) (w 0x14ec19285331181 0x334170422f8fb2 0x1f64192806502ba 0x8ac59a88ab0e0e)) (q (w 0x313446e87ed045e 0x8be2ea805f0872 0x93c08d81fd0749 0x45c3a184e5032e) (w 0x17543838c4d045e 0x46e115805f0872 0x46c02f84c90805 0x138c10c82dc8237)))) (q (q (q (w 0xbb43ad41978b46 0x2c008838312de 0x168c0cb856f0172 0x175417187f70bf2) (w 0x308402f822b0872 0x8660e483968173 0x2c9c4f1855701b6 0x8ac08d84e316e6)) (q (w 0x2e426684d11842 0x440a78a7e845f 0x10e416d414f801e 0x11fa120c2c10b7a) (w 0x10e412080c516be 0x256a062c22f00be 0x10e406283f315ae 0x1334117814f00be))) (q (q (w 0x17541158c210172 0x15cc3ff40c585c6 0x110406280090862 0x1754171822f029e) (w 0x2e42668c210456 0x36c29d8c4e8013 0x2c9c5f688b90f16 0x11541928bd316e6)) (q (w 0x2449d88ab127a 0x8ac08d805f11ba 0x13342688c210baa 0x2e3410c40098172) (w 0x1c44398874d102a 0x31602f88aa8173 0x100a0a7c05f0ed5 0x20d405c422f80be))))) (q (q (q (q (w 0x17bc241851103fa 0x256c2d185bd0b52 0x200431580c88173 0x118c1c380b90782) (w 0x8bc25a84ed17a6 0x18bc31888490ca6 0x53c39881d502c2 0x1c4403280090872)) (q (w 0x237437783250fc2 0x17c115811b018a 0xacc04b40b98baa 0x1344387841704e6) (w 0x2e40668b8d07b6 0x17c115811b11ba 0x127c05382568173 0xecc35540a787d6))) (q (q (w 0x178c15780a703f6 0x16f421c85f50b52 0x20fc54b874c829f 0x53c2bb8379068e) (w 0x13dc2688731171a 0x118421c84e30886 0x2e411587110236 0x2e62ea805f11ba)) (q (w 0x10e405c8bd310c9 0xdaa05cc05f11ba 0x15a43ab8595051a 0xb8c2b9837b107e) (w 0x17c21c800909e2 0x81402c41fb84b2 0x26a4102839080b3 0x19d425a822b0842)))) (q (q (q (w 0x1af442486c50c6a 0xc9429d811b0ba6 0x1bd2102c0b9018a 0xc4d480d101aa) (w 0x15dc15780a68007 0x1e2c101814f05f6 0x183a053c233045a 0x29c0f6864300b2)) (q (w 0x24278846103f6 0x212400186c50cae 0xc9429d85d30d7a 0x12d4268841b018a) (w 0x46c2ea805f0172 0xf0460340038456 0x44417282071836 0xdec1a3820505ce))) (q (q (w 0x2427680030526 0x174c36286750872 0x106c06283250a76 0x46c02f80b909a2) (w 0x39437a40038456 0xc00089a901be 0x106c26884b50456 0x46c2e986bd1092)) (q (w 0x2e406283250a76 0x36c08984628003 0x4386880f0e5a 0x14ec2e986bd1092) (w 0x12d405c80c5064a 0x6115811b09a2 0x1b3425a826308c5 0xe26887e50e4a))))))) (q (q (q (q (q (q (w 0x212435e869d0ba5 0x8ac2ea80010006 0x605c80c50236 0x212445c83f508c5) (w 0xf2435e81d50aae 0x14ec2e980db169a 0x2c9c5f68b7300ca 0x134426684bf0002)) (q (w 0x8ac02f82e3096a 0x2e406283250baa 0x17c21c88650236 0xd5c0328a268003) (w 0x1f6c45887fd064a 0x5244a487f30baa 0x99c25c81c905c6 0x1de411585af0b7a))) (q (q (w 0x17c1ef87df1136 0x408d846108ae 0xe1a7882e8003 0x1ce4342867f0fa5) (w 0xaf417b887f0b36 0xa2439c40099556 0x2e2c07f86fb11aa 0x1e5c38040098012)) (q (w 0x29e481871080b3 0x70a05cc8a90649 0x115c3d340c58272 0x356248850281a3) (w 0x37e53784c9181d 0xdf2072c1f50649 0x37c1d74113855e 0xc840c488088237)))) (q (q (q (w 0x170c3ee8381065e 0x122c33b876f1066 0x3f452b414f81fa 0xe8c0a741898916) (w 0x53e0d7876f0312 0x320c4c2450649 0x1b2c2f641ed8c0a 0x14420fdc5d30d7a)) (q (w 0x1e240fd85670b82 0x181439a41fb8a76 0x2cba0fdc1fb0976 0xa3448d85910a7a) (w 0x288c4b8837d0a56 0x19bc36585ed0ace 0x1ebc1ab84bb05ce 0x7ec40a874d0e62))) (q (q (w 0xc3c012832511ba 0x1db420a8321065e 0x1f820fdc0230b4e 0x7ee46e81fb09fe) (w 0x1fc4101c6050fd9 0x19dc08881fb040b 0x291c0b68173001a 0x35417084910f9e)) (q (w 0x53c0d780f911ba 0x342fb87d281ab 0x23740b184911082 0x7ee2e082da829f) (w 0x3560d780d5029d 0x21820a7c5351661 0x25c2116c13d02ce 0x105429584fb0826))))) (q (q (q (q (w 0x906152837e845f 0x916299897308f9 0x193c127c81f05c9 0x78c103823304b3) (w 0x17044b982d91002 0xa4c20982bf048a 0x1da41bf84fb04ae 0x20541ab852b0482)) (q (w 0x13446e87af0e9a 0x8bc192804500a6 0x139426f84e3001e 0x5c449280691226) (w 0x2012119c491027a 0x1814360897d045a 0x8b6034832500a6 0x1eca120c97312b1))) (q (q (w 0xa4c1208605045a 0xc94022804d06fe 0x137c271800f045e 0x5c449280691226) (w 0x22040068a57027a 0x35411981630922 0x4fc3c040d5835e 0x8b644e8324827b)) (q (w 0x8be23983950fbd 0xb5c63482bf03f5 0x1e4c0bb84ea83f7 0x10e406a847302a2) (w 0x1ab44c584a7065e 0x295c0fd816d118e 0x20843f84233894e 0x110c1534241805a)))) (q (q (q (w 0xb542378abb1872 0x902122c8e31042 0x115c21c800d0406 0xabc3c2828b048a) (w 0x3542398791082a 0x24cc0fd8321065e 0xdf2120c16d14ae 0x9040b582bb037a)) (q (w 0x115c06a41bd82da 0x90410184aa8483 0x35423981bd093a 0x24cc0fd8439001a) (w 0x10e4102800c837b 0x1fa101c93303f6 0x22d424e85fb14ae 0x35422b8202840b))) (q (q (w 0x6f611981bd040a 0x291425482370351 0x80e57284148353 0x11cc0a8882d045d) (w 0x20fc21c800d01aa 0x7d4101823906fa 0xcb452b817302da 0x5460fd81bd0352)) (q (w 0x3540a8849d045d 0x6a40fd8439001a 0x157c3f64151837a 0x54626281508353) (w 0x13143d2822b03d9 0x54407e80d508ae 0x54407e84730956 0x24cc40a41bd81aa)))))) (q (q (q (q (q (w 0x24cc22b886283db 0x3560de815101aa 0x62034c0690649 0x11245264019863a) (w 0x24945294151899e 0x7d607b886a837b 0xc920fdc5530649 0xac413a42039122)) (q (w 0x19fc1a18a64840b 0x73436e422b857a 0x6dc423422f83b2 0x4c409d80130f96) (w 0x8de15e88188467 0x8e60eb81cd0ded 0x8e611c85790de9 0x3a400981cd0e7d))) (q (q (w 0x7343bc424181f2 0x91624e84910972 0x1cfc0ec806f0db9 0x1bc36d42638e2e) (w 0x98c0e681d30026 0x5b452b81730262 0x19c11784b882e7 0x4240268171112a)) (q (w 0x9140b980fd0482 0x1bac22b86e8809b 0x3f425c81d90213 0xd9c17a859b111a) (w 0xaf403384d30086 0xdb457f80c3026e 0x218a033c04d0156 0x3f420787e70986)))) (q (q (q (w 0x30c03381690eba 0x13409b80ab15fe 0x2ae22b88f080cf 0x5a40b883e30922) (w 0x245c05540fd826e 0x3e4074816707c6 0x103a055c15305c6 0x2db453340f98922)) (q (w 0x1704418877103c6 0x130c0d44167857a 0x127424880f90fce 0x19c07e80ab1712) (w 0x59a026c153009a 0x1b1432b802f0ef6 0x2e242538325136a 0x4dc46b805301ea))) (q (q (w 0x2b5434c40678f5a 0x19c64080f308ae 0x2e24248849d11ae 0x13409b80f504aa) (w 0xbd42cd877080cf 0xaf4269804316da 0x2db42d382f68157 0x2ac3e981f90046)) (q (w 0x2ae446b825500ce 0x19e02680f5026e 0x124424e83bb1305 0x3407a8ab902da) (w 0x8ca006c04d0f5a 0x210c0d780ab88ae 0x2ac46840f3827e 0x4240e987788157))))) (q (q (q (q (w 0x4fc055806f02ca 0x19c026818f001a 0x63c0798168801b 0x3602680f5001a) (w 0x1362db85c910a5 0x1e5a033c7830e05 0x1d42037c1d1001a 0x86a037c06f0c12)) (q (w 0x169c1b389fb028e 0x40c3b280ef08e2 0x2ae2cd82bd0996 0x1bc05586090955) (w 0x1d4c5b640ab8b9e 0x51c4bb80ba81e7 0xce404586890d32 0x67207ac2bd03f2))) (q (q (w 0x3e6042876d0372 0x5042d087830d31 0x3d45b682f7028e 0x2ea07ac18f057a) (w 0x22c07686b90086 0x4b417b82f516da 0xaf407a8457046e 0x2ac037810908aa)) (q (w 0xdb4006805903b6 0x10c26a88ea8087 0x52c07982f68087 0x10e03780ab0086) (w 0x28aa037c0f30661 0x107a042c0a3010a 0x9fc0428b8b11fe 0x21605181470422)))) (q (q (q (w 0xbc42e488191715 0x21615e8367010a 0x3182045c0ff01f1 0x22c1fc83ed07e6) (w 0x52c15e87650e72 0x2160428141028e 0x1a1439f814d0e51 0x7443a687430b6e)) (q (w 0x1ce415e87650086 0x221c0a685868117 0x1c440d485b705b6 0xaf43b2818f0116) (w 0x3402180850e72 0x1d340e887108157 0x1e7443b8b5081eb 0x1cfc12880470082))) (q (q (w 0xcfc38e86850116 0x21407a81d10b6e 0x128a045c00d0086 0x744045833d0ac2) (w 0x34021808501ea 0x63c43e863e8117 0x115414080be81f3 0x11c020879d0156)) (q (w 0x1c5407a80f9000e 0x3402180850116 0x5044438066808f 0x1b640e986f7028e) (w 0x11c0c7800d057a 0x50440c86e480cf 0x19c0ed8c51028e 0x1bba023c2bd008e))))))))) (q (q (q (q (q (q (q (q (w 0x10c0ed8c5100de 0x3cc37b4067808e 0x1c4436c833103a6 0x11c021800d00ce) (w 0x10c00680a680cf 0x2e7c04680ba80df 0x6cc5b688c509a6 0x1ed2042c4550142)) (q (w 0x8940c08a35011a 0xbbc61480090b46 0x21422a82f710b2 0x7e407687d28013) (w 0x1d34042800916da 0x19c03781d11206 0x1c42004c043008e 0x1bb2021c73103ae))) (q (q (w 0xdb402c800903ae 0x24444cb4047801a 0x11c02185c9009a 0x340048239028e) (w 0x1660a58854809b 0xbd43c086b10449 0x25242e485b7057a 0x1be2db86b080cf)) (q (w 0x225c28087750455 0x17242db8949057a 0x504381806f0b5e 0x8e41b6805900ce) (w 0x240238043009a 0x1e041124059801a 0x12e2033c2bd05ea 0x19a037c63f0a02)))) (q (q (q (w 0x1bc0a5848f0bb6 0x172402c81d70e6a 0x13402380431292 0x2600680090472) (w 0x36227854d1109 0xc92023c3630f65 0x11542cb404d96fe 0x127452f8c4480b3)) (q (w 0x1be2a7884a80cf 0x2164ce80010d8d 0x2332045c1c50d4d 0xe04482406f80de) (w 0x22e04586b90d4e 0x1a92053c5590649 0x216353808513d6 0xe14042806f0f69))) (q (q (w 0xfb435383f90702 0xfac2ce406f87e6 0x2ee226867c8157 0x213a05fc4d103d5) (w 0xaf44ec40ed8b72 0x12e2c0804a81e7 0x211207cc32f043d 0xd940df40fd865e)) (q (w 0x4b62f882488213 0xc9200fc1e9003d 0xab419241378556 0x51e0f783248283) (w 0xc920b2c2b70649 0x150c19241678a9e 0x5ce15c832482d3 0xc920cec2a10649))))) (q (q (q (q (w 0x1cc192407980f2 0x1c6038832480e7 0xc92036c06d0649 0x84c19241b38422) (w 0x6fe10b83248373 0xc920e6c1f10649 0x1dc19241d383ee 0x76610a832480ef)) (q (w 0xc920f5c23d0649 0x90c19241ef8476 0x7de11f832483e3 0x8920fcc2290445) (w 0x8a40ff42118452 0x1fe114807e83ff 0x1f4a040c2290101 0x15a4284854b010a))) (q (q (w 0x1a9c2de83850702 0x2162fb806f80de 0x8562a582138fa6 0x174c3628675140d) (w 0x1704072850e842f 0x21456587d28437 0x5940f84215842a 0x88e4d987d2843f)) (q (w 0x143a112c0d516b5 0xd12114c1670b7e 0xdfc1be822b85fe 0x182c3528165036e) (w 0xe141c08229039a 0x1ae2114c06f0bd2 0x144349422f842a 0xc7461f42338a76)))) (q (q (q (w 0x6dc24e801308de 0x16fc2e986c50c46 0x8a4119806f0702 0x86a009c06f044a) (w 0x115c117406f82ce 0x4e00981b78d32 0x86e00984a90fa5 0x86c00985dd0fa5)) (q (w 0x4e00987d30a96 0x86e1c084cb15f1 0x41c10983811479 0x84a083c0130436) (w 0x41e0db81070936 0x4c381897f1805 0x252436488ff0d26 0x41c1c2838100de))) (q (q (w 0x88c35c406f8fa6 0x21b2037c08500de 0x33c2cb408589ce 0x1ccc220857f159e) (w 0x131c25e84cb0316 0x33e2658a750f8a 0x1ec06b829903b9 0x1b1431a865702ba)) (q (w 0x79c29d89f10ba6 0xd2c1ab8697041a 0x2cb44398057075a 0x117c09582e908ea) (w 0xfa432086950c96 0x15e40f811f08ba 0x207c08f860105cd 0x14f4067405780ae)))))) (q (q (q (q (q (w 0xac34d40cf89ee 0x3340c081df033e 0x184567815d0e66 0x11540c586f1097a) (w 0x1f1406784410892 0x33e4af88030e9e 0x27c206bc0510fc5 0x2cd40674181823e)) (q (w 0x204c22b84db09ba 0x62e3fd811f0946 0x1fec22b8085019d 0x15c1ff80858e9e) (w 0x11d41ab834b0752 0x174c35d86a1165a 0x1fec59a880b12fe 0x1a0c1aa86ba80af))) (q (q (w 0x206a067cb350ba6 0x174c06786bb075a 0x1fec02b801b006a 0xeb4341864c8037) (w 0x5c166403d807a 0x205a00bc0dd02ba 0x1864405865d06a2 0x174c3628623002e)) (q (w 0x79401e80d680af 0x1f5201eca4b0ff6 0x11d422f803d00ae 0x2cd42e986bb0d42) (w 0xeb406b403d8ff6 0x292c01e820f00af 0x117c308864908ea 0x188c35d86a1002e)))) (q (q (q (w 0x1fec59a85d30d8a 0x292c02b87fa807b 0x97425280d680af 0x193410782fd0cb2) (w 0x292c40582c900ae 0x184c23a86570cea 0x5c22f86110c92 0x1b1431186bb0d42)) (q (w 0xf43fd8b350ba6 0xf61f08956802f 0x1b40f8816510dd 0x15e1f088030a6e) (w 0x1b60ec8221133d 0x14402b83bd1495 0x7340fb405780da 0x2de443a40cf8282))) (q (q (w 0x33c12b82c3009e 0x13f402288171736 0x255c01e853b0b9a 0x13e03680570fc6) (w 0x33c12b82c305e9 0x15e2e684fd1736 0x74c0fb816510e9 0x15e40b805713d2)) (q (w 0x94286858903d5 0x7aa036c9e90046 0x33e0b28773039a 0x2ca06bc1450429) (w 0xf1402b806d019e 0x173427e8529085a 0x1f8c4ab803d0a76 0x292c03b80d6807b))))) (q (q (q (q (w 0x87c059405780a2 0x1504401853700ae 0xf601e80511496 0x30202bc0db189d) (w 0x1b6043813700e2 0x1f12043c3610165 0x3645a681d70226 0x1c9a067c4a31026)) (q (w 0x4cc0a385c30b4e 0x3bc3998087019e 0x1b40508bc70116 0x128c409824d017a) (w 0xdf43e2406d9496 0x32c0668b4d03ae 0x1ccc03682570306 0x1a9c16280ef010e))) (q (q (w 0x204c5258071178e 0x2f405080a30946 0x202036c0c100a6 0x170c16f40719396) (w 0x842df84708103 0x1c40608a4b004a 0x30403681531496 0x29454580bd0142)) (q (w 0xf2010ca4b017a 0x116c30c403d809e 0x1b64a48174809f 0x1c60a0819d04ad) (w 0x1432043c4e30551 0x2682045c56b073a 0x15ac4ac859902ca 0x7143f184490156)))) (q (q (q (w 0x16fc63583ef0fb6 0x14cc24c84c7073a 0x28e0b285988143 0x28c44ab860b0f7a) (w 0xfbc22480ab0ad6 0x131c1ce85bf18d6 0x14ec29a85330932 0xfbc05540a18142)) (q (w 0x1bbc0b98598814b 0x19a43198c090197 0x1c443e1831705a2 0x204c05180cd0892) (w 0x1ad42d4859f0be6 0x22c2b581e301ca 0x29440085390892 0xfac29980a10fc2))) (q (q (w 0x131c1ce85bf07de 0x28624d8499093a 0x28e0b281670b31 0x33e35088e71029) (w 0x35e224856b0145 0xa40ff850b0129 0x66456d8b868053 0x167c01380950336)) (q (w 0x16fc5bc80290a22 0xf745198518804f 0x1654398871b0af6 0xac4049826b04de) (w 0x1bbc2248419004e 0x25fc3d783ad0142 0x1f8424e871101ae 0x31ac3fc88010932))))))) (q (q (q (q (q (q (w 0x126c263839d0b7e 0x1e3410840278ad6 0x233c1bd838f05f2 0x16b42cf82bb098a) (w 0x12742df85110b4a 0x7fc3c24029933a 0x2340478b790052 0x9c22580890832)) (q (w 0x35c4bf87af0ad6 0xe742df8c6b0ff2 0x1f8424e8711098e 0x9e24d88010932) (w 0x31ac3fc81c5121d 0x1f0c263839d0b7e 0x2f2013c49b004e 0x9a014c0c1007e))) (q (q (w 0x4045c54027814a 0x22662d874e807f 0x2a4a046c4e517b1 0x23e07b84cb093a) (w 0x1ba039c07315d5 0x24e59c81710276 0x1ba04ac13107ed 0x1ba050c09309a6)) (q (w 0x2952052c09300d2 0x4fc2e782ef159a 0x1fbc0de87b081bb 0x84417840f78e26) (w 0x13f40e988da8227 0x2a34467413382d2 0x1a60348170826f 0x1772049cb0f0125)))) (q (q (q (w 0x7ec2eb413b83f6 0x6fc0b481f0828b 0x5ce18982ca828f 0x5d6178826503d5) (w 0x120a0c1c42518ad 0x5418841999892 0x2cec44c800503d2 0x188c32b8675040e)) (q (w 0x48409285d30d8a 0x10540d980f2800b 0x1443f24015865a 0x2fc41e0852681e7) (w 0x16a4469412193c6 0x60e0c18198824b 0x6660b481b91735 0x2c00780110429))) (q (q (w 0x31a0cdc4cd097e 0x1c428488d302de 0x219441583030b52 0x31e0b385b90ad2) (w 0x1af407686250ba5 0xca4187825f1386 0x11042cc80710eae 0x78406384d10336)) (q (w 0x15a430487f1038a 0x7140f0838b02ce 0xa6c4be416f8c12 0x38405f419d80c6) (w 0x1d4205fc715171e 0xb4c0e884f709ca 0x11245268715017e 0x14ec0e281e113c6))))) (q (q (q (q (w 0x178462a86090fca 0x15a40e281e11056 0x173c15e8b0a836f 0x67411887b30402) (w 0x5ac37980630536 0x5ae29d86090922 0x1c5405f81d705a5 0x1cd42718a8102d6)) (q (w 0x188c0db84d10336 0x201458986c50cae 0x14ec2b481c503c2 0xe4a05fc6090fca) (w 0x24b40ff87770b02 0x228401888651056 0x13f45818a2101da 0x7140f080bf0a7a))) (q (q (w 0x16e42b486090fe2 0x7140f0838b02de 0xec63340bf8c12 0x2124354801d1352) (w 0x1af435d83190c6a 0x762e987a10d8a 0x5ae3dc80011645 0x20ac0cb8aaf13bd)) (q (w 0x7840b184911842 0xd220b7c0bf038a 0x1cf20cbc7b70a6a 0x1b8c0e48a9b09ca) (w 0x19406d8057169a 0x78443280c706e6 0x2fc3db816b038a 0x1ef43808535032e)))) (q (q (q (w 0x5bc05f816b0f6e 0x100c1a486fe832f 0x65c000899d12ca 0x5be05f816b02de) (w 0x394096878711a5 0xd5c48c412d82ce 0x66c248893c832f 0x6760e281e102de)) (q (w 0x7606d85350039 0x1aa40ae803b1351 0x1af435d86351092 0x14d40328b130d8a) (w 0x36c00e812d0077 0x1ef4390819d0e02 0x2fc0b587bf0f6e 0x66c220841b096a))) (q (q (w 0x760e281e102de 0x242c01d8c5d0259 0x1e8c4b287a90e3e 0x58c4ce87ab0dfe) (w 0x106c220801d0002 0x5bc25a84d10336 0x2fc0b581c503c2 0xc601881fe803b)) (q (w 0x13f45818a211142 0x15a42dc80c70a7a 0xbc1c9416b803a 0x5ac42b85810ad2) (w 0x3b40e281e1003a 0x15344d8401d803a 0x1d8c61080bf13be 0x175400e81c503c2)))))) (q (q (q (q (q (w 0x15540cd40bf803a 0x2fc0e281e1003a 0x760e281e10b56 0x59c2b681410b31) (w 0x1d64440806e817f 0x115453483d681db 0x11543784141886e 0x2ce00e80b282d7)) (q (w 0x1d3a0b7c40d09ed 0x200c38987b10846 0x1ec41b1874e833b 0x27bc63341b78e26) (w 0x200c3f787131626 0x200c4bf87b083a3 0x1a84095801683af 0xba4595827b0d76))) (q (q (w 0x174c3628675023e 0x7661be80b2802f 0x1ba0eec2030165 0x2e008800f0016) (w 0x26b2007c49d09f1 0xeec5284011803a 0x1d3a037c01d0922 0x205c40187b1032e)) (q (w 0x1cd400c8750832f 0x181440787b30fe2 0x662e9801d032e 0x174c00e819709fe) (w 0x11aa062c0c50022 0x257c3f84197803a 0x7428241e5803a 0x24fc25780c483cf)))) (q (q (q (w 0x24f427a84070016 0x7640b2819700de 0xc3c4e140c58166 0x2a844388379041b) (w 0xa9456986bd018a 0x79405981d902ca 0xd5c59d40c583ce 0x205c40187b10e9e)) (q (w 0x17145038004841f 0x1ecc4028751040e 0x19d41078605101e 0x13940ee8ad30d8a) (w 0x11cc008801d018a 0xd12002c1e7032e 0xbfc0058c45127e 0xdfc49e84070106))) (q (q (w 0x5940cb801d00de 0x14fc0db40838166 0xd1c00880b3003a 0x274410540c5800a) (w 0x8240b9831b0bd6 0x273407088c90bfa 0x1ecc40287151632 0xcd20b9c605101e)) (q (w 0x5cc0db80c516de 0x1af433a86231092 0x7404185d30d8a 0xd1c0f280110166) (w 0xe640e040c5800a 0x12bc00c88830272 0x13d4203800b127e 0x65c008806f127a))))) (q (q (q (q (w 0x1c4a00cc0c503ce 0x202c40187b102aa 0x212400c8173102e 0x1b1435e86750c46) (w 0x4400e80c515a6 0x141a381e703ca 0x2c06b80b28033 0x65c00c84e309be)) (q (w 0x18140da87b2818b 0x2b4c3628675041e 0xd1c00c84e5018a 0x79c00e8197000a) (w 0xc3c50c86f0800b 0x1ccc06c87a107ba 0x79c059801d0e26 0x442e986c50c6a))) (q (q (w 0x31641b87348033 0x188c00c86050e2a 0x6600885d30d8a 0x200c38983ad0281) (w 0x1bcc1d68bbe82ab 0x55430288050e2a 0x2a6c242843703c2 0x642658a8309ee)) (q (w 0x742e986c30d1e 0x66002801103ce 0x2a0aac01d1299 0x138c26f8173876a) (w 0x12f400541b5890a 0xed427a84410383 0x2a007c49d001e 0x12142c98a5f127a)))) (q (q (q (w 0x181402387508413 0x554008801d036e 0x1ec430289d2836f 0x69c10481e11656) (w 0x174c3628675036e 0x44059801d02aa 0x5b20dbc347000a 0x444311820b987e)) (q (w 0x83e2e987d50d8a 0x62109c01d12c5 0x66002800f036e 0x200c59d85ff0a35) (w 0xeb44ee4215902e 0x1aa410a8605100a 0x174c36286bb0cea 0x85600881e7003a))) (q (q (w 0x77410a81b503c1 0x86e00c80050426 0x5941bf830f041d 0x12740da81e1042a) (w 0x6410d8347036e 0x84c00880b3000a 0x1d3c18f86f0800b 0x115407c8a9a8033)) (q (w 0xdec3ca80570de2 0x25f447082930e9e 0x79440b8803040e 0x174c36286570cea) (w 0x84c0ee8065003a 0x3540aa81e70022 0x27720dac0b3000a 0x1cd425d803b0756)))))))) (q (q (q (q (q (q (w 0xa4c1bd832f171e 0x1814407880512fa 0x7940ee8065036a 0x1aec35486c50cae) (w 0x55400881e70ba6 0x84c059800501aa 0x6d60b3838c8077 0x231c00c845506fe)) (q (w 0x55400881e7003a 0x59401d821301aa 0x1d420dbc0050166 0x1814463820f93ca) (w 0x174c3628675036e 0x1406a81550022 0xec1a382130166 0x8560a78802836f))) (q (q (w 0x854302814f1009 0x7401d8347036e 0x67201dc21303ce 0x85a0a7c817154a) (w 0x18144028751040e 0x554008801d029e 0x84c059800501aa 0x35c0cb803b09ca)) (q (w 0xec27184df0016 0x1d3a01dc0b3032e 0x1b54104873307aa 0x200c0eb820703c2) (w 0xec109801d102e 0x3540aa81e700ca 0x1d420a7c0b3000a 0x81c0f08209042e)))) (q (q (q (w 0x53c302880512fe 0x3540aa81e70022 0xec10980b3000a 0x11b441481c0829f) (w 0x2b3c06686f11576 0x45c0e48b3502b6 0x121436a874f0e66 0x79c00e8035118e)) (q (w 0x2cc2e180d502aa 0x231c33a820e806b 0xd430285d30d8a 0xec0a781dd068e) (w 0x84c00280d502aa 0x432002c0110166 0x291c33583c70a5e 0x1bc09f8925127a))) (q (q (w 0x2cc45b81970b9e 0x9bc0604035800a 0x1843788455129e 0x39c0e48b4d00a6) (w 0x4400e87330e9e 0x1405988b703ce 0x1cd418e89c28077 0x1af401d88710c0a)) (q (w 0xd8401a81550ba6 0x59445b81d916f2 0x79400280110166 0x1403780dc80c3) (w 0x2d9450c40c1832e 0x4360e786f101bb 0x71c0a7c3990dbd 0x1d3c0dbc4e5033b))))) (q (q (q (q (w 0x7441698111021a 0x44059801d0f36 0x1b143118005032e 0x3040aa81e515a6) (w 0x1bca0e0c06103ce 0x1d4206ec1cf01ba 0x181408880dd036e 0x7040708c67169a)) (q (w 0x2cc060815500ca 0x18d400281970022 0x18456986c50c46 0x1612060c1e703ca) (w 0x115412988e9086a 0x2de401d81e481bb 0x3041ad8a2306c2 0xd40aa80b3000a))) (q (q (w 0x1bcc06e87348077 0x274c2b681cf0392 0xec0708b4d0c0a 0x288c01a815500ca) (w 0x3041af835b16f2 0x79c05981e500c2 0xd600282e30022 0x1c4d782c30225)) (q (w 0xdf405081651446 0x1cc0524007812a 0x82a01dc49d012a 0x188c35084750222) (w 0x18656986c50d76 0x78418783ad0076 0x3c07b894709b6 0x79c0598713093a)))) (q (q (q (w 0xd4230800505c6 0xdf2052c01d1006 0x1bc422a894f036a 0x59445b873307ba) (w 0x24f40d681728183 0x7a401b40dd890a 0x45432d80b500f6 0x10741f4869504f2)) (q (w 0x117446581b10802 0x30406e81e1075a 0x18d432b86a90d1e 0x174c36286bb0d86) (w 0x744058803014a 0x1400881e70166 0x18201bc03508c2 0x6f426d81e1075a))) (q (q (w 0x1274007811d0076 0x79c059871512c2 0x201401a800505c6 0x274a030c0370c0a) (w 0x3741be81e10a62 0x2cc0b288b70e6a 0x181401a800505c6 0x2960308011006e)) (q (w 0x2d622e889f1355 0x2d426d87190189 0x6c42008437083a 0x3740f083ad1196) (w 0x1814402880f006a 0x1a843628623006e 0x1b0c34786bb0d52 0x79c03080110ba6)))))) (q (q (q (q (q (w 0x13140024011814a 0x20a002c0b30022 0x112400584df0546 0x5941bf837d071a) (w 0x65c00280b302d2 0xa945518bd08023 0x188c1bc837d061e 0x79c0f28ad30d8a)) (q (w 0x29440cb893d0022 0xd60aa80b3003a 0x133c39980e70071 0x11242c98a4d0e9e) (w 0xb9c088809f0016 0x202c1098035068e 0x188c33a80050b96 0x24f40088ad30d8a))) (q (q (w 0x7940aa8a51032e 0xd600e881703ce 0xac413784550179 0x1dcc4c780b100fe) (w 0x2d844a381710cd6 0x4401a813f124a 0x2cc0028197127a 0xd60aa801d14a2)) (q (w 0x16fc03381f50689 0xbfc1c684410016 0x5941bf803b06fa 0x29441da800502d2) (w 0x2a01bc0b3003a 0x2c7a01cca5f09ce 0x2bac161805315ee 0xdf405082931446)))) (q (q (q (w 0x9a40c84061812a 0x1845bc806784e2 0x1d3c4bd87b1128e 0x2b4c36286570072) (w 0xed40f080370a76 0x294401a800f01ba 0x140f3801d102e 0x2a01ac0b302aa)) (q (w 0xde49e894102a2 0x1cd412f831d0f41 0x24f4008853b006e 0x79c0cb81e500de) (w 0x4601a860502aa 0xec0f5888b06f9 0xe40b4816506fe 0x1be24e800f076a))) (q (q (w 0x7c069808f0e69 0xc095845f06a6 0x19d429d880f160a 0x1aec35086c50c46) (w 0x9c40c8400395a6 0x1ecc030894716f2 0x2b4c36286570006 0xe43a8806f0a76)) (q (w 0xed401684db03c2 0x118424e800f01ba 0x55401a86050022 0xe00281e70166) (w 0x301c1d38141017d 0xb9c272883f0222 0xdec56283470e9e 0x1b0c18786750d1e))))) (q (q (q (w 0x79c2e987a10d8a 0x7943cd8197102e 0x140018153003a 0x1d7a008c0b302ca) (w 0x12bc23181c307a2 0x1d3c3788a9b096a 0x18cc34f8ac507ba 0x17f43308669103e)) (q (w 0xdec256830f0e66 0x1e6c40b81e70166 0x7e0018153003a 0x72437884c10e65) (w 0x62201ac827039e 0x9628683a5004a 0x18641f81cd0ada 0x137c00f80350e9e))) (q (w 0x13f42f3800b0332 0x205c001801101ae 0x65c2e581e5003a 0x2cc0b2800502d2) (w 0xdf428381ea8023 0x443d881bf128e 0x5940028169003a 0x118166)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16980123703),(1,109959283384344),(2,15436677241),(3,569517707924716391023269757081),(4,100609676443681),(5,14631420108),(6,16980492489),(7,14899912857),(8,7822320275356165513256),(9,84122438516868),(10,9076667382909312073768),(11,343040185220511621448535665445588989026329),(12,5111558452698539970651240121425945),(13,2810185197824952590647542487186847437561208854),(14,2072697),(16,343040186924387554483210459249769632825369),(18,584377824062575469784328339496),(19,119311307481208),(20,936845489248239751),(22,11073994836),(23,15503646772),(24,887303695665373225),(27,118761685491865),(28,1004421478455279775),(29,117110270533672),(30,76170886749221838834835561),(31,614082641537667584993763958904),(33,9150287705672744706081),(35,55010773916964935933616153),(36,113260906021007),(37,1040435979339817095),(38,106113543675944),(39,222656808927236),(40,1745097),(42,1062180362136924143384868921369),(43,36573843348931777044553736),(44,130857454403729),(45,10330559509787341668357),(47,139101173375029),(48,4706043976286440906867634513109032),(51,127007888744621),(52,972861642218987560),(53,9002970472558433034292),(54,16710942744),(56,12483698728),(57,117108257103912),(58,963883033689268357),(59,110510113595432),(60,110511187370024),(61,89464975092337560468619289),(64,7859159749997756579892),(66,209543895765003631832835879073541682464062466653626390),(67,1117015317564457080),(68,9298149923279095169054),(69,127557644689572),(70,7932969240991861260438),(71,14295474329),(72,75565464500631354303742085),(73,972894629782560904),(74,972894629782560915),(76,130302598054029),(77,138546787024920),(78,47522051017480196892684665266186100740),(79,1108005919353659542),(81,129756332302376),(83,15638011944),(85,127008224485581),(89,1572985),(91,15503564852),(92,103366374359080),(93,923344037020311688),(97,968387183005393049),(98,11363896980224575184921),(99,1139531666232508456),(100,89464311009554755215458329),(101,74962108724259270552780816),(103,1022613430278222710361074950169),(104,117659958681654),(106,12953264180),(107,13758898216),(110,1761493),(111,2072825),(114,11073388584),(116,84122639949876),(118,118210990121106),(119,959367336615452819),(120,614090199131996715687700930599),(121,14295220296),(122,9150296712871999447073),(124,66800826248541567678816308),(126,62871669760841433184608308),(127,86321663090740),(129,117108525670452),(130,127557644099636),(131,80273342496821),(132,609128765908023778373759320208),(133,954848893111279669),(134,51180389482841665043363126729219710996),(135,1071984270166769830),(141,16980295766),(144,609136625549358439173298159742),(145,119998505593084561550729220),(146,139105067139236),(147,1044947826982265005),(150,9335047911177783246888),(151,127008023060676),(153,127007888285736),(154,9076694401208206639236),(155,4949452702198146425574575519735861),(157,16711876648),(158,9076766458802043297844),(161,968361341193584766),(162,136905708437544),(163,1040432131048800296),(164,963870386418819095),(167,69521425950593787916181647),(170,10201538584),(177,139102650900633),(178,12953460776),(179,1908776),(180,15638257704),(181,138552491868176),(183,122059751006405),(186,609136623999638260204197675048),(187,1135025867581939868),(188,262466865186095392525568417819),(189,389329884951174371177438964367626783047694),(190,14765719697),(192,36573843357953270420283400),(193,74357645737890768139714710),(196,1044931881580167208),(197,2810185197824952548556976725467603873101520921),(198,139104932782233),(200,129757875970212),(202,9335169512766306910328),(203,14363033721),(204,1108012517094187048),(205,139103053734094),(206,569519521387264314459261493398),(207,8080633258427125235852),(209,66498447197157976588894352),(212,116556286296088),(213,117658012811350),(215,14362550358),(217,100617059360808),(220,127005338427432),(221,995408780702490758),(223,127005875298344),(226,2072663),(229,139104865665144),(230,11611185192),(233,11074052136),(235,623991299749632836744430034969),(239,542282119628050410523604418692),(240,14362288214),(242,14228070484),(243,13422764104),(245,1044931881714614312),(246,10268688504),(247,792724804889280552),(248,1044931881714384936),(249,16711688264),(251,8560081975006121230376),(252,819750800901324841),(253,16712015912),(254,11074052148),(255,774709854475821097),(257,12953567272),(258,8707732500884695056524),(262,229260858400788),(264,1035923583015108649),(265,12214804534),(268,4685720709746108080148),(271,1044941227563221032),(275,1035927981531652233),(277,9298019304593834606645),(278,136905708208168),(282,26296350433634148407255060),(295,227053312335910),(297,130857722978449),(299,12483674284),(300,163281637924902),(304,1139547059529130104),(306,12819341489),(310,84627943648315083336130577),(315,11216408561937858002960),(322,12953444519),(323,609136323133382041685091147919),(327,131402243891334),(334,1139542110049198132),(335,14430052511),(346,981897982155620454),(350,12282388532),(351,12550823988),(352,12013690932),(355,1035940627727196213),(361,36573843294895179055702036),(367,9002857882567748780084),(379,1107989974219931700),(388,1108019663919866011),(389,76170259604968678054133910),(390,609140252142318301731360301234),(399,36573843294902875569987601),(401,106115557081245),(403,9002853371271070253108),(404,139100906020916),(407,106115556941876),(409,37781219506949420338094105),(413,139100905906228),(416,7084410015748688412725),(418,9298010295745312423989),(426,8376949633909195151582347344945156),(428,118761551667348),(436,74357940782199408342237236),(442,9039773895311985205405),(443,106115489980583),(454,127557309030589),(455,702645114753835061),(457,71939794170722952454520884),(463,9335070434673411792948),(471,16644751446),(472,262474421489152474352848510994),(474,14497259725),(475,10330505474288394600455),(476,8523368657784785150085),(479,1139508573870653492),(486,108202698242191939462537254),(492,1121531561642000436),(494,10330505473189151449105),(509,76170517971993845298725020),(510,138004548583588),(514,127557107581092),(515,14899937485),(516,118760746303624),(517,1387177410411536413),(520,116561655931021),(522,106115557081140),(532,14698610896),(535,19647332203720034750799892),(541,4611924725152235003912),(553,9076784491345179041942),(562,589329584920792344876689965190),(574,8707908164362255843521),(576,614076595801589187452196012063),(579,10957937967175269867545),(585,14430150857),(591,62871669684270893469147278),(593,16913473660),(594,89464347903039054343864345),(598,869299193499730077),(603,127550664253477),(610,12953509940),(619,139101979771037),(640,16980582613),(646,129757942939812),(649,51344007465686460214881445865014476825),(651,124825465155388385798840342),(654,108206203155103788065808425),(655,9076798002144061350047),(658,8560329705974398378119),(662,1139548157161881652),(664,36573843357952170841579545),(671,12953313437),(675,8117436684477735870612),(676,139104798736604),(682,14430101705),(685,16980189360),(686,1648378493358686254),(687,136903425425432),(696,139102986444973),(698,106115691372596),(702,1044959372659728548),(706,131407076245678),(707,117657945415704),(711,1044953874296266888),(713,118761685885087),(725,16980304085),(727,117661972496408),(736,2007092),(738,1396172513025007638),(748,314462462345625762575249825817),(751,563009332753899549),(754,12953452605),(755,15503909071),(766,1387155418501259289),(778,1121526065158439108),(779,8117540287059971874949),(782,4611924725152235044872),(785,3547445),(788,18135842788718783878053908),(793,3514649),(794,3547417),(796,3416349),(798,3514655),(799,138555176247361),(802,3252517),(803,122112871358262059798306820),(808,134155922415812),(809,3481897),(811,3547433),(817,129757875929264),(818,2548021),(819,2776734090993348431251102111081337902091018265),(826,3547447),(829,1040449724912705683),(833,10330505473188882989061),(837,12581147876616525348872),(838,3481929),(845,1130524467044843668),(849,3514711),(852,3383655),(854,14698487961),(859,14899937487),(869,3416445),(873,3383679),(879,999917328065290399),(892,127007083143303),(894,139103120851149),(913,139100100599860),(939,16980082875),(941,1130522268155822230),(944,16980287641),(947,923346238124040346),(949,16979828788),(953,1040437629076996246),(955,139100905914420),(958,614092010897345122198344368180),(966,1135011021691519029),(967,74961333785319406343454750),(970,869298640253255708),(973,9297843628468399939605),(981,7181353014),(986,1117012568181407864),(992,16980566236),(998,9150409303414520447096),(1000,136353804124245),(1001,1116972980930379896),(1003,8117436673482283974708),(1007,136353804877944),(1036,97867072053300),(1038,28412966809682178847457288),(1039,3383607),(1041,154485544902678),(1042,1117010918578036856),(1043,38386530966984125631946777),(1045,16980590812),(1047,1396163717401862175),(1051,1387177408263856153),(1052,292763114783580182),(1053,981885336094474395),(1055,106115691282591),(1057,100615582687284),(1060,3416405),(1064,139104932757704),(1067,139102986289204),(1069,918838238302544004),(1070,14765719753),(1071,990911779219087566),(1074,16980345020),(1075,9224371956382870790301),(1076,16712007893),(1084,3416373),(1085,16980222140),(1089,118210788843673),(1090,139104194724048),(1092,572004986129932319),(1095,139104060407987),(1100,1387177408263987241),(1105,9076897086833690108082),(1106,14295834781),(1107,1315079681783144452),(1110,136905708339413),(1111,9113736524087724113972),(1113,131407143190700),(1115,12953510045),(1117,106114683756605),(1118,16712122600),(1119,1117014217918627960),(1121,693321382779867144933582512148),(1123,12953313332),(1128,824242854582845526),(1129,139103792021668),(1132,257515709381291294091886379016),(1133,1044959372659425413),(1135,27808430103891370167156756),(1136,11437553313091718209561),(1143,14899847325),(1145,116556286443604),(1146,26296424243129542303227924),(1148,135255434059974),(1150,89464347903039054343880729),(1151,2040009),(1152,2040054),(1153,2039991),(1155,7932955736241568268447),(1156,1261089810957910024),(1158,120960776331471),(1159,138555109081153),(1162,105565935476894),(1166,9150553435095270719608),(1167,15503909065),(1176,2040024),(1177,2039961),(1182,14497276111),(1186,106115489849489),(1187,12953551031),(1188,2040039),(1189,15973556400),(1191,106115490046097),(1197,16980590780),(1209,127008023036070),(1215,3800421132487614603289),(1216,1116998269227999352),(1217,136347831435329),(1218,1108016912255041711),(1221,14899814553),(1224,136352327770232),(1225,26296424243129542303277076),(1226,106114684649631),(1230,16980123831),(1234,9076870068535266394247),(1241,2040023),(1249,229252201357332),(1258,227053312335894),(1267,7121289985950399578142),(1273,9039760383413524357277),(1276,99135754491495030974652441),(1282,106114751381520),(1284,117661972824128),(1285,1044962122311065775),(1287,74961592143371465166717048),(1292,106115624304785),(1293,38385424085766964454301704),(1296,134156258173124),(1297,12953534641),(1302,954848886466486293),(1313,116560447070262),(1316,117661972742198),(1317,138552828133500),(1319,127557309145264),(1325,131404123218092),(1327,120411020501151),(1328,134156258173092),(1333,1697904892435685401),(1339,1860047126223708230),(1340,2040021),(1342,129757942980784),(1343,67103352950438944727810182),(1344,1387155418836803613),(1345,122060287942813),(1346,609136625549164755797656281223),(1347,589329584920792349826102902918),(1352,1126021967331434650),(1353,120960776315028),(1357,14899970193),(1361,1387155418501259293),(1374,16711868569),(1376,12953452607),(1378,1396185707164459033),(1383,10330505459994743455761),(1385,206716306792489),(1429,1396163717401862169),(1430,1860034479021023257),(1437,1396172513494884393),(1443,1860034478551121945),(1444,954875284611965077),(1446,4464580457792821952520),(1454,1878047777884643353),(1462,105015642783903),(1463,12953313341),(1468,106115691372716),(1470,14899970255),(1472,1135013221251383324),(1478,9150287705672744869909),(1479,702645113209921557),(1484,9150301217023463555192),(1485,9076843046387410395302),(1487,1117015316825890936),(1490,9150337241971252297848),(1493,10330316308810393894920),(1497,106114684592287),(1499,5030587289350263811487800436637816),(1502,13758963876),(1508,1135043454063018049),(1510,130855843791021),(1513,1139547059999326328),(1519,9150490368207477612664),(1524,9150454360303662465054),(1525,10330568511489306730504),(1527,18135842811238431282331656),(1536,1265559328208117785),(1542,1391668913867513897),(1545,154485075001366),(1547,1117013668363755640),(1548,9150575966840859910264),(1552,2072795),(1556,932349587141869713),(1561,139103052660764),(1562,154485410668564),(1565,2213847997219260776468),(1568,3210003713942242959385),(1569,9150485859658302169097),(1570,105015575683230),(1572,1062972121566273712),(1573,3210012722241076404232),(1580,118211393167543),(1587,84627943648308485461057558),(1592,136347764326487),(1593,1116962534630023233)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612836 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x17642fe8b6f0e9d 0x188c0f280b30426 0xc0088ad30d8a 0x7e00e881703ce) (w 0x71c057820d1431 0x1e6c086874f09ca 0x166201ac11102a6 0x288c2b681cf02d6)) (q (w 0xd841ad8b790e9e 0x7c5058525006a 0x1af431a862318ce 0x14f427e85e70d8a) (w 0x4429d8ad305a6 0x2cc0cb81e50f36 0xc0f38153000a 0x18045354011803a))) (q (q (w 0x205c0f380170ba6 0x5e00181e1003a 0x12b42c081b9021d 0x31044448733074e) (w 0x5a400e88170006 0x7e0598165000a 0x16040dc804b08c9 0x21201ac4fd02d2)) (q (w 0xb2c61d86690c66 0xd4256873301b2 0xdb41bd830f003e 0x205c0f380050a2a) (w 0xc0f0811f02ca 0x7400880dd01ae 0x164378401f8166 0x57c30181cf0af6)))) (q (q (q (w 0x47c44484dd079e 0x19d436b86730c66 0x15b40c840599656 0x1643a7883f039a) (w 0x78400b801f068e 0x205c00181e701ba 0x140b48011003a 0x2d3200fc0b302ca)) (q (w 0x2ecc06c874f0392 0x7ac01e80530e66 0x1ec40df8147116e 0x2cc0b48165003e) (w 0x7e00e8003000a 0x78405985311701 0xc06e80170f62 0x79c00f853b0022))) (q (q (w 0x404048403d803a 0x16a42d6810705f2 0xa4414380ad0152 0x3bc2568581043a) (w 0x216a02cc3610b9a 0x14f427e808b11b6 0x1bc40f184550042 0x1ccc06c83dd05a2)) (q (w 0x3741bd830f00b2 0xd8436286230c6a 0x162429440218f62 0x80429e84fd0322) (w 0xa4c03d823103c6 0x173401e874f0042 0x1b1400b86570f62 0x14ec0328ad301ba))))) (q (q (q (q (w 0x2cc00e8011003e 0x4600181e7000a 0x12b418786290e69 0x1cd200bc11706f6) (w 0xccc18383051522 0x69c00b834706d6 0x5e10986050166 0x28c1ee84550de5)) (q (w 0x177c33485670c66 0x12b418787350bfa 0x181400181e706f6 0x18405981650022) (w 0x66426f80170ea2 0x38406b84fd0242 0xc0cb81e50b96 0x140b480110c0a))) (q (q (w 0x12b200bc0b302ca 0x804174401f806a 0x1984029881f03ee 0x7a010c8370c3a) (w 0x1140f7401f82ca 0x6e42cb8a87021e 0x59400281690b02 0x119c0be40358166)) (q (w 0xc8c18281a10346 0x132c00f803504ae 0x143c2b680210e6a 0x35c2df84fd0322) (w 0x37401681e1023e 0x1814001801708c2 0x59400281690022 0x2fba00bc2130166)))) (q (q (q (w 0xc7406c87510392 0x14c39a81e31766 0x6fc10f88b703d6 0x2cc0b48165002e) (w 0x443028003000a 0x11c5028ac0802f 0x1cd429f8751063e 0x2b4c3628623106e)) (q (w 0x181400180b30426 0x79c00b853b0022 0x7c45b80b2803f 0x2b4c3628623018a) (w 0x79c00b80110c0a 0x13f40cc40038006 0x460b2837f082a 0x2a1c087804503e1))) (q (q (w 0xe342d285810372 0xdf41bf8011082a 0xc002816502d2 0x62c00d40118166) (w 0xdb40f0811f0302 0x19429d80050a2a 0x3540aa81e70022 0x7440b80b30006)) (q (w 0xdac18287d6802f 0x25cc5cd83c30376 0x238448482010037 0xdec41f874f022e) (w 0x131440b87330f2a 0x2dc27e853d0b96 0x12bc26c401f8bce 0x2342cc80890ad6)))))) (q (q (q (q (q (w 0x72408884550e9e 0x15c5a6815d0de2 0x2dc00f818f01b6 0x79403280050a7a) (w 0x174c36286350cea 0x1314109801701ba 0x554008853b003a 0x79c059800301aa)) (q (w 0x2424088808c803f 0x1ccc1ba832702fe 0x641ae81e300ae 0x288c03d84150de2) (w 0xa4c15282bb0562 0x1b1431a8657003e 0x5c06e81e50ba6 0x19429d84c50426))) (q (q (w 0x3540aa81e70022 0x5e00e80b30006 0x14f427e85e70035 0x45c48482eb0402) (w 0x172c1a38065034e 0x1d4405b883e8033 0x19d410980050032 0x13142e986c50c6a)) (q (w 0x4429d80170c0a 0x2cc00180d502aa 0x29ac0f0401983ce 0xcbc1bd83470032) (w 0x13142e982130e6a 0x4429d80170c0a 0x2cc00180d502aa 0x231c3a8401983ce)))) (q (q (q (w 0x1945c78b4d0392 0x4429d80170c0a 0x2cc00180d502aa 0x279a00dc18f03ce) (w 0x14f405b808b01fa 0x1bcc22a86f30ea2 0x78408f8beb159e 0x6c3f8802d01ba)) (q (w 0x84c03280050032 0x13142e986c50c6a 0x4429d80170c0a 0x2cc00180d502aa) (w 0x50c046400583ce 0xc9c08180ff032e 0x1054511817f13e6 0xa4c03d81e3054a))) (q (q (w 0x20fc2e986c50cae 0x554502831f0ea2 0x79c008853b01aa 0xac400184c50426) (w 0x5c30280b3000a 0xb4c06680808033 0x1cd402b81d50fe2 0x105415f81e30032)) (q (w 0xa945118a0500f6 0x1b1432b80050526 0x44032853b0ba6 0xc06a815503ce) (w 0xe00b86050166 0x10a427d84130015 0x11f2002c48d0aaa 0x2c206812f0a9a))))) (q (q (q (q (w 0x1554002842909f6 0xc2278197091a 0xe00180510166 0x4609880e906d1) (w 0x1e4253858f0811 0xafc4514017814e 0x6e08b8baa8033 0x293a009c0fb0025)) (q (w 0x1044286401d82ce 0x7e2b681cd040a 0x1852010c5b30289 0x20ac2d488d30062) (w 0x3032018c54b0ad2 0x1fb201aca810696 0x1164d9803d81ba 0x24343da84490329))) (q (q (w 0x2df400540479842 0x18ba02bc4e511de 0x15c07a816116ba 0x2194415830f0bc2) (w 0x11c24687e100ca 0x7202bc71101c2 0x135c224832b00e2 0x76610890d0f6a)) (q (w 0x15c00e848d018d 0x11425a805788c2 0x20544d98bc91366 0x11c48740459366) (w 0x26cc25a80450922 0xbcc48a8340808b 0x223c3f688270f5e 0x21ec06e847708f2)))) (q (q (q (w 0x205404380470ade 0x243c02184e50e9a 0x2a02030c36d0e22 0x1fb4461862f10f2) (w 0x3640218485091a 0x26cc02287310e22 0x3084486800a80df 0x1bc038c90f0dfa)) (q (w 0x12d44d9804500c2 0x114030807080df 0x204a038c4b51366 0x12343f684bb018e) (w 0x1cc40378071090a 0x11625a89b3008a 0x11a037c13708d9 0x11425a80478922))) (q (q (w 0x20544d98bc91366 0x15c401840459366 0x1c610385128063 0x1e602980bb1885) (w 0x6000899d0f5d 0x1ee26f84e310bd 0x11b4037838f14fd 0x1cc425d803c80df)) (q (w 0x1143e180011026 0x1fe0e78826807b 0x1ebc03f804d0e99 0x37437787ed116e) (w 0x1c4425a803d1536 0xf640a80450f86 0x1f0c01e80d7010d 0x123442e403d808a))))))) (q (q (q (q (q (q (w 0x16fc037407f896a 0x1214486807b090a 0x12d439884bb0fda 0x1f0c03f80011026) (w 0x22dc3d7406f808a 0x205429f874d0bb2 0x1f8438880dd0fda 0x1f0c03f803d00de)) (q (w 0x13d201ec9b3008a 0x1fb424884b500f6 0xf40b188130976 0xda022c0450f86) (w 0x11439880378922 0xf601e8933007a 0x11622d84590761 0x1be36f8523120d))) (q (q (w 0xde463383471045 0x83438887af022e 0x1ebc08b8c670c5e 0x147a03dc71101c2) (w 0x28a03fc5cf09ca 0x159c1ee86ef08aa 0x18cc18e803d0bda 0x20dc31186d10cd2)) (q (w 0x1c443e180011026 0x20402687308103 0x191a026c7c30fc2 0x1a0c43c83b7009e) (w 0x45c1ab866f1046 0x2054026874d158a 0x1f8406e87ed01c2 0xa3c129404d8e22)))) (q (q (q (w 0x9bc1388029017a 0x253c1be836116f2 0x12dc2f6402988aa 0x212436582cf08c6) (w 0x13e0ac862f10f2 0x7c2b682690049 0x59c02781110616 0x1fb445b816501ae)) (q (w 0xc7406c803d01ba 0x75462180011026 0x1cc40b280290dde 0x1f0c02687af116e) (w 0x1453e401f8e22 0x59400f844f014e 0x198c400401f8f86 0x1c42b384550576))) (q (q (w 0x10ec41b85df0dde 0x1d3429f88150e62 0x1ebc06e87ed00f6 0x1f0c0008813100e) (w 0xf6388801f00ca 0x2c03782690809 0x12bc41d814f04ae 0x70c0e3878d0602)) (q (w 0xd844a284f71852 0x1d3422a82bb09ca 0xf7408881c90dde 0x270c3178c671186) (w 0x4409818f063a 0x1fb4070803d0f86 0x7c38887e101ba 0x13e29f8730809b))))) (q (q (q (q (w 0x1cc43f088b70079 0x171201ec7c3009a 0x13608b840b0cca 0x3164227800508f9) (w 0x247c400804d0f5e 0x124c3f6829f0e9a 0x1f0c0008813003e 0x1cc401e854d0e22)) (q (w 0x32a002c03d104a 0x2f4c317844104da 0x16ac3f680c716ba 0x1f8438880050ad2) (w 0x181c002401f82ce 0x243a026c815007b 0x143988315003e 0x134406e80c6803f))) (q (q (w 0x7e00f8005121e 0x36418a8c351185 0x7c00287310086 0x15c3f6401f8e22) (w 0x7c00284d101ba 0x26200fc005121e 0xcc1f3850d08a2 0x29c03b839b03a6)) (q (w 0x2f4c0308a0e8067 0x7c246800518b2 0x124c085848d0066 0xd2c2174033803e) (w 0x156c01982930f5e 0x1c4424987ed01c2 0x205400280430e62 0x1344094033803e)))) (q (q (q (w 0x134400e40338066 0x2f24019801f091a 0x1eba00ec005102a 0xa0c01a858518b2) (w 0x153448f88851002 0x124c3f680050ab6 0x20542278731003a 0xf4409401d803e)) (q (w 0x15a00ec815003a 0x124c3f6800509a2 0x20545e4801f003a 0x14744414005800a) (w 0xdfc622822a803b 0x58c0b2837d0186 0x1d3200fc491127a 0x2cec1ab85ff003a))) (q (q (w 0x2a8c330881f0d52 0x1f843d7801f0a72 0x3743f68731063a 0x58c40988151002) (w 0x1d3200ec7c3000a 0xb8c03f801f8902 0xfea019c0050922 0x139409c859308a6)) (q (w 0x101a01ac1630922 0x15ec005860309b6 0x8040888529013e 0x1d341ab82e505ce) (w 0x13f429e8815006a 0x2a8c330881f0da6 0xcc3d7801d0b96 0x24f406e831d0fda)))))) (q (q (q (q (q (w 0x1f0c24881631026 0x763f08731000a 0x1244023893d17a5 0x7600e890f000a) (w 0x1ab449e82c70f69 0xce00e8005092a 0x19ec37c83b90fa5 0x7424a844f0066)) (q (w 0x7c3f6401d800a 0x1401b801c803f 0x760a5819c800b 0x27e2019c68b08c5) (w 0xcc318868d008a 0x26cc002403380ca 0x7ac1138188800b 0xde3038802806b))) (q (q (w 0x1bbc62181d502b1 0x11663887f8807b 0x3643144047800a 0x15e0138358809b) (w 0xb2a030c0050395 0x18b443c89d51176 0x3062037c15d0c5e 0x3062038c3eb0882)) (q (w 0x310c30e407781ae 0x1fe15d802880f7 0x1cc203dc71100f6 0x1ee3d7807b116e) (w 0x17fc300851714ed 0xc7441b88f50cc2 0x2e7c54d408181b2 0x1da03ccc4300f2)))) (q (q (q (w 0x1fe43f0871112fe 0xac0ef4077800a 0x67c433869b08aa 0x1dc2248b9f0f6a) (w 0x1c403c806f019a 0x59404087310996 0x1f841d6871112fe 0x205403d80050ff2)) (q (w 0x200403088130f86 0x17430083548057 0x20dc30e88f50cc2 0x1e4037405d863a) (w 0x59402e87310996 0x71440985150fc2 0x1c443d780050ff2 0x19430e804e80bb))) (q (q (w 0x1ed2027c7110fc2 0x1c44778a9b03be 0x1384055406f8996 0x1cc4099806f173e) (w 0x1be38880cd01b2 0x13c037805d1029 0x143fc81c51026 0x204c41b8710809f)) (q (w 0x21e400287f9038a 0xfc084405d8c5e 0xaec511854700e2 0x173400280590996) (w 0x36402e815c807f 0x80c032803f0e62 0x1f0c015804f06c2 0x1fb2015c7110fc2))))) (q (q (q (q (w 0x1fe4015803f88ae 0x19421d402b800a 0x5f40138b9e809f 0x1bbc61488bf1536) (w 0x204c3888731009e 0x2eda027c7e10002 0x9c1da405991de 0x1c402c8b9f004f)) (q (w 0x444101804f0996 0xac08f87af06c2 0x1f0c00287f90e22 0xfa015c0050fbe) (w 0xac00287f900a2 0x13618e804c8057 0xac3a688891029 0x1f8400287f9075a))) (q (q (w 0xf4067862c809f 0x22dc014873101b2 0x464400804f0f5e 0x143fc802b0e9a) (w 0x1f0c0b287e10e22 0x91c13e817a807b 0x48c31b86b30aba 0x1a0c22e845f0c06)) (q (w 0x18b431e86a30dae 0xea459686730cea 0x22240268357158a 0x2a12027c4dd0232) (w 0x7ac011807d0082 0x17340df81470052 0x5a440a804f0f5e 0x1fe40b2803d0a2a)))) (q (q (q (w 0xac3a68711000a 0x1f843e180011026 0x25fc02788148047 0x1fe4015874d0f5e) (w 0x44098711000a 0x8e01187e10f86 0xac3a681190099 0x440980050ff2)) (q (w 0x1f0a014c7110f86 0xa43988023116e 0xa6452803e8047 0x1d3408c804d0e62) (w 0x1c4400287f90056 0x8c3e180011026 0xae21988be8047 0x8c01ec983008d))) (q (q (w 0x2545ef80928047 0x3ac00940418942 0x12745cc806902da 0x59c012401380e6) (w 0x5c622801301ae 0xbfc1a2826904e2 0x5941bf800106fa 0xfa009c7c30046)) (q (w 0x143fc8013011e 0x2fa2009c03d0046 0xec3f682030902 0x264400982e30046) (w 0x4e3f080611026 0x4e00980170045 0x5f45e6802b093d 0x1bbc2bd82bb08aa)))))))) (q (q (q (q (q (q (q (w 0x1b5c44c809d0c06 0x19d407188790c7a 0x20bc4c9866f0ce6 0x2e7c3a6812906ae) (w 0x204c007831d09b6 0x1fe44038001076a 0x8c24e8013000a 0x1d845e440178e62)) (q (w 0x8c00b80258f86 0x205401187af011e 0xae00287f9007e 0x143fc849d007d) (w 0x31cc3e1403b8046 0x1a4431182ca807b 0x16fc234838707a6 0x12043f68a93019a))) (q (q (w 0x305c27d874d086e 0x1fe41d6803b05c6 0x1bbc0318539000a 0x200401580230026) (w 0x1c01f40478fc2 0x8c01580050ff2 0x22fc2778c48800f 0x9c424087ed001e)) (q (w 0xd845bc82650e9a 0x251c3c68047000e 0x204c18e86070f86 0x8c00287f9038a) (w 0x205401d802b05c6 0xf2003c7e10e62 0x143fc800700fe 0x1dca003c8150056)))) (q (q (q (w 0x24c30b87cd00ce 0x1f8460b801f128e 0x7e011802b05c6 0x3c45f842b11f1) (w 0xfc011802b0b9a 0x143fc803b003e 0x1fe40e288131302 0x1e0038815000a)) (q (w 0xac00388b70049 0x143fc803f0046 0x49c0ff4007902a 0x2e7c03a854d177a) (w 0x4c30387c31316 0x8c1308813000e 0x1eba007c815000a 0x13ac0bb8041002e))) (q (q (w 0x204c30387c30d5a 0x129c007898b00c2 0x1440a8023000e 0x143fc80070052) (w 0x1b408f87a8800f 0x37c251400f9292 0x6ac3844013800e 0x7e06f87fa802f)) (q (w 0x8e402897f0fc9 0x9624d8931000d 0xa600280070fce 0x2ecc4ca824b0069) (w 0x198440f8ac50e8a 0x7ec4a482e30bfa 0x1c3dd81650ffa 0x1e9c2f28029000a))))) (q (q (q (q (w 0x240c00287bb02ca 0x1400f8607000e 0xa600287fd000e 0x7cc48186670f4d) (w 0x1fcc3fa87bb0ffa 0xa400280071292 0x1c002801f0c0e 0x1f02014c0050ffa)) (q (w 0x23d2015c8ad0992 0x14fc516403b9582 0x22242f287430076 0x25243f483ad02ca) (w 0x1fc400381f30052 0x4ec24d89030f4a 0x163c1f2403b800e 0xec43487b8807b))) (q (q (w 0xa201dc00703f6 0xee01d803f88ae 0x1522020c1251055 0x30ca023c8ad0992) (w 0x15a402380c71072 0x47c01d800703f6 0x1bca023c3cb0052 0x33411a81db02fa)) (q (w 0x20e439a84cb08da 0x1c2da849b0c0e 0xec18b8029023e 0x16630387f0809b) (w 0xec02384a3009a 0x7ec0154047800e 0xb42be87e48057 0x7ec45685a50c0e)))) (q (q (q (w 0xea016c03b000e 0x11c009802d00b2 0x18fc01580068027 0x1e9400387b30076) (w 0xfc00389030026 0x1ef402f87a88027 0xc2015c0071292 0x25fc3cf8a490992)) (q (w 0xa400380050056 0xe4541402b8026 0x1d1c395849b076a 0x115c027861d0fd2) (w 0x75c03287a9001e 0x1c4a480290056 0x126c27c400f8026 0x23643d284db086e))) (q (q (w 0x14e40328457103a 0x2a015c97f075a 0xed452f80390d6e 0x524521802d8936) (w 0x4c4bf80050056 0x5f2015c0070052 0x73c38f86e10996 0x126c016873b0392)) (q (w 0x3c4bf802b1486 0x3e00380290026 0x3c0f988ff0f6d 0x1404428400f800e) (w 0x252400783cb006e 0x14043d2402b800e 0x25fc30384570946 0x3c01480070056)))))) (q (q (q (q (q (w 0x23fc3ec402b8026 0x181c22b84a30a02 0x1c014800f0056 0xae4a48804801f) (w 0x1eca016c00f000e 0xa4007802d12fe 0x3c07940138026 0x115c3ec400f8026)) (q (w 0x1c009800f11fe 0x3e00389030052 0x1a009c5010945 0x115c00781a9004a) (w 0xc0078005002e 0x1e08d87fa800b 0x72007c0ab0015 0x2db4483401789ca))) (q (q (w 0x31641418584803b 0x660028018804b 0x204c24485c707b1 0xa62d580050006) (w 0x1407281670081 0xa40018044805b 0x1419487568053 0x4e00980288063)) (q (w 0x6bc38440298c0e 0xe60018710806f 0xa401dc0030f85 0x139c270800e8053) (w 0xa406a8038801f 0x7f446d4029800a 0xc40a403f800a 0x1aa014c0290083)))) (q (q (q (w 0x3743fc40458582 0x1402240478006 0x6245d281ea808b 0x1140b38165020a) (w 0x1f0c00285c101ca 0xc4c18012808b 0x1160018045009b 0x165c258857f0015)) (q (w 0x25c15d84551536 0x1f0c19787d7034a 0x2dc29e803f009a 0x11c4bf880109fa) (w 0x1443f080450052 0x40c00180570996 0x288c025400b800a 0x6140c387d304ae))) (q (q (w 0xfc45f87b50966 0x20fc00784fd0a7a 0x3e00285a3016e 0x1bbc22a80fd1431) (w 0xd5c600801a807f 0x2d1c1d380f08037 0x47c6258601103a 0x3c15f830c8097)) (q (w 0x15fc20a82570f6a 0x20fc27e85c10b02 0x18b2007c005016e 0x1940ea8acf0096) (w 0x20fc007803f023e 0x1f0c05b801b0e9a 0x2c398853d0c0e 0x194023897f1002))))) (q (q (q (q (w 0xa402280510fc2 0x9c00280030026 0x2e00188150006 0x1343e180050989) (w 0x29e400580030f5e 0x3e609815a8017 0x157a009c457003d 0xc3f6401b8016)) (q (w 0x6e005801b003f 0xb40cd84410259 0x1416f4027800a 0xb600280e88053) (w 0x170201fc0050581 0x1415e4045800a 0x12e002833a808f 0x1c8a026c0050829))) (q (q (w 0x143bb404f800a 0x15e002877c80a3 0xbda02cc0050f1d 0x14296405d800a) (w 0x186002829c80bf 0x1daa033c0051031 0x144534069800a 0x1b6002884280d7)) (q (w 0x215a037c005115d 0x142ba4071800a 0x1d6002839e80e7 0xba03bc005077d) (w 0x141c9402f800a 0x1ee002809a80f3 0xcba03ec005016d 0x14463407f800a)))) (q (q (q (w 0x20e00280f88103 0x392042c005064d 0x1406a4087800a 0x2600280088113) (w 0x2e2045c0050279 0x14008408d800a 0x1600280148023 0x115c03d8027006d)) (q (w 0x1dc12b40158036 0xc4141803f005a 0xb62ad800d01da 0x12440c684550329) (w 0x18c12c8230806f 0x14e401b86ef0536 0xd2c01680030fc2 0x115c003818d040e))) (q (q (w 0xec00a807b0036 0x1ec0448007031a 0xe200ac01b08ae 0x542d7802d9366) (w 0x63402040158016 0x1ec38a8457000e 0x2642003c0150036 0x5655e80890006)) (q (w 0x7b201bc207049d 0x282400380030c0e 0x1c0058089002a 0x1c2c3802d000f) (w 0x22cc03c40078036 0x200200ac00b00fa 0xc44d980150006 0x1ec22b85690236))))))) (q (q (q (q (q (q (w 0x1c40a801b0c0e 0x24cc3e180031266 0x7e200dc0890006 0xb629489a506ee) (w 0x6c38589490071 0xc4094007800e 0x181c00dc9b3004e 0xad2013c9b30082)) (q (w 0x298412b856b0032 0x1f42f385cb0332 0x21c022880109fa 0x156c0278a5a807f) (w 0x18b2027c031001a 0x10c02788c3006e 0x1fb44098069171a 0x54c4d9800b0006))) (q (q (w 0xc400a40378696 0xc40088130ad2 0x26cc02089b3006e 0x10400380270c0e) (w 0x37c3ef40159366 0x82013c00b1496 0x59c043800b00de 0xc30380268043)) (q (w 0x23fc40a4027802a 0xdc0108814806f 0x252401187fc8087 0x9c0218037102a) (w 0x5600380150006 0x14540f582850069 0xc3e1803f02ca 0x26cc00a808702ce)))) (q (q (q (w 0x28640418a9a8047 0x5bc510402788aa 0x55c029803c806b 0x20943988b8d0392) (w 0x45c47086730c66 0xa7c400874d040e 0x247c2a6844f091a 0x26cc00587ed02a6)) (q (w 0xdac32f8276806f 0x96c50c80850c8a 0x1fc48481e300d6 0x1bbc064823100b6) (w 0x73c32986330e62 0x286c33886730392 0x1140d3811711c2 0x81c032800b0fda))) (q (q (w 0x1f0c01b87e10a72 0x26cc0018007002a 0x2043a640378046 0xc00a87c3006e) (w 0xc243b340379366 0x95c00c82b50ca2 0x11403f802d0b02 0x179c29e807d09fa)) (q (w 0xb64d988010b96 0x16242c580350569 0x13412b837b0032 0x13f40228b9b0a52) (w 0x172c2f3853d00fa 0x3a00cc9b31002 0x1240ea81c70222 0x6410080270dde))))) (q (q (q (q (w 0x8643a684e5107e 0x179c0168731171a 0x54c01b880100fa 0x543e180070046) (w 0x26cc00580030fda 0x3e4d98003102a 0x282200cc8ff0041 0x643ef40218016)) (q (w 0x7cc3ef40238016 0x9e00580030796 0xb63fc897f0fc1 0x20406484870e89) (w 0x7cc037897f03c6 0x9c016854b117a 0x2c0108023040e 0x1c00a800f0006))) (q (q (w 0x2c3e888f2804f 0x252422b87f2805b 0x2c01388f3005a 0x2052013c00f0006) (w 0x1f1c011897f03e6 0x9c3fe80070006 0x2052003c00f002a 0xc01380070056)) (q (w 0x171c247822c800f 0x26cc00187ae801f 0x2c3d280d1000e 0x4c3ef4007800e) (w 0x16940d981748027 0x1fbc0b388d300a2 0x23404380470016 0xc0094015800e)))) (q (q (q (w 0x260c00580150036 0x7aa009c0190006 0x560b2804d0366 0x173c002800f0075) (w 0x160098007011a 0x2c0b380151411 0x4c003808d010e 0x2c00f4005800a)) (q (w 0x4d43ad805e801f 0x234400884910116 0x11cc023804500da 0x4601880070b9e) (w 0x1c00785cf1201 0x565b680168027 0xbc00680250ab5 0x11040c1400d800e))) (q (q (w 0x1c2e788650336 0x247417c40178ad2 0x184146858300ea 0x219403885a90bc2) (w 0x1c2e780471056 0x106c1c481788033 0x12d40cd84630326 0x11542ca836f0032)) (q (w 0xa5414b829b0dde 0xb8c23987ab0526 0x18e43f087310ad2 0x2e34461862f1092) (w 0xdb4008871100d2 0x1c004800d0026 0x2d241fe4019800a 0x21ec4ad80290037)))))) (q (q (q (q (w 0xdc4252830f03c6 0x2c022834d0032 0x1f8429c8569008e 0x18c4329802f1002) (w 0x2e3446186330d02 0xdb4008871100d2 0x1c004800d0026 0x12c00a4019800a)) (q (w 0x52c0178293002e 0x21ec00d4015800e 0x92c025807700be 0x129410081e3003a) (w 0x643a6801511fa 0x230c29c86310ca6 0x2e3401887110fc2 0x1a42b48011001a))) (q (q (w 0x2c00188011026 0x241b6802f008e 0x1040028013000e 0x26cc00188150c0e) (w 0x3622b801e8013 0x240c00483af0016 0x22401c4009800e 0xf32008c0090076)) (q (w 0x15446f80330d5e 0x252c3f088c30a72 0xbc40080050022 0x440984bb000e) (w 0x1cc40e480090f86 0xc3c4c2827f171a 0x80402b821100ce 0xbc4088814d123a)))) (q (q (w 0x1d3403985cf00ba 0x3c00187c30ff2 0x11c17180450f56 0x240028007005e) (w 0x2c006801102a6 0x1f0c02c87f88003 0x69c004800705c6 0x82001c0030002)) (q (w 0xe00184730012 0x240c00180810001 0xe 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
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
  intro h28 h41 h44 h58 h59 h64 h80 h81 h92 h112 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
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
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u41 (R u37 (R u1 Z1677 1) 37) 41)
  have good : Claims4 f s2612836 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4151,(R u1 Z3 1),(R u1 Z3 1)⟩,Z936,(R u37 Z1906 37),(R u64 Z3221 64)⟩,⟨Z191,(R u85 Z1157 85),(R Z2220 u105 105),Z3618⟩,⟨Z503,(R u85 Z1481 85),(R u114 Z2579 114),Z3925⟩,⟨Z648,(R u101 (R u65 Z1692 65) 101),(R u120 Z2839 120),Z4031⟩⟩,⟨⟨(R u65 Z63 65),Z982,(R u37 Z1970 37),Z3337⟩,⟨Z331,(R u120 Z1215 120),Z2264,Z3716⟩,⟨Z524,Z1527,Z2626,Z3946⟩,⟨(R Z720 u80 80),(R u114 Z1757 114),(R u121 Z2934 121),Z4052⟩⟩,⟨⟨(R u65 Z116 65),(R Z1039 u92 92),(R u120 (R u112 Z2045 112) 120),Z3475⟩,⟨(R Z405 u80 80),(R u121 Z1271 121),(R u112 Z2359 112),Z3862⟩,⟨Z550,Z1547,(R u114 Z2676 114),Z3969⟩,⟨(R Z772 u80 80),Z1808,(R u121 (R u114 Z2981 114) 121),Z4074⟩⟩,⟨⟨Z159,(R u21 Z1086 21),Z2117,Z3563⟩,⟨Z475,(R Z1340 u92 92),(R u112 Z2412 112),Z3902⟩,⟨(R (R Z591 u28 28) u44 44),Z1585,(R u101 (R u85 Z2742 85) 101),Z3997⟩,⟨(R u21 (R u1 Z842 1) 21),Z1866,(R u121 Z3137 121),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4157,(R u65 Z21 65),(R u65 Z21 65)⟩,Z954,(R u101 Z1934 101),(R u64 Z3271 64)⟩,⟨Z286,(R u85 Z1168 85),Z2252,Z3645⟩,⟨Z507,(R u85 Z1490 85),(R u114 Z2588 114),Z3930⟩,⟨(R Z668 u69 69),Z1723,(R u120 Z2889 120),Z4035⟩⟩,⟨⟨(R u65 Z67 65),Z989,(R u101 Z1987 101),Z3399⟩,⟨Z343,Z1219,(R u112 Z2268 112),Z3784⟩,⟨Z531,Z1533,Z2642,Z3951⟩,⟨Z725,Z1770,(R u121 Z2939 121),Z4058⟩⟩,⟨⟨(R u65 Z126 65),(R u21 (R Z1059 u5 5) 21),(R u120 (R u112 Z2051 112) 120),Z3500⟩,⟨(R u65 Z446 65),(R (R (R Z1310 u25 25) u28 28) u58 58),(R u112 Z2367 112),Z3868⟩,⟨Z556,Z1559,(R u120 Z2680 120),Z3975⟩,⟨Z778,Z1817,(R u121 Z3029 121),Z4080⟩⟩,⟨⟨Z175,(R u85 Z1107 85),(R Z2164 u105 105),Z3569⟩,⟨Z488,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2421,Z3907⟩,⟨(R (R Z612 u80 80) u92 92),(R Z1603 u127 127),(R u120 (R u114 Z2790 114) 120),Z4013⟩,⟨Z897,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3158,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4161 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,Z967,(R u101 Z1938 101),Z3319⟩,⟨Z291,Z1180,(R u112 Z2256 112),Z3660⟩,⟨Z512,Z1506,(R u114 Z2592 114),Z3937⟩,⟨Z680,Z1749,(R (R u120 Z2907 120) u128 128),Z4040⟩⟩,⟨⟨(R u65 Z71 65),(R Z1014 u28 28),(R u101 Z1998 101),Z3436⟩,⟨(R Z352 u69 69),(R u120 Z1223 120),(R u101 Z2317 101),Z3792⟩,⟨Z541,Z1539,Z2646,Z3958⟩,⟨Z747,Z1775,(R u121 Z2973 121),Z4063⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1066 85),(R u112 Z2055 112),Z3509⟩,⟨Z463,(R (R Z1314 u28 28) u58 58),(R u112 Z2371 112),Z3879⟩,⟨Z564,Z1566,(R u114 Z2687 114),(R Z3980 u127 127)⟩,⟨Z783,Z1834,Z3052,Z4093⟩⟩,⟨⟨Z179,(R u85 Z1111 85),(R Z2168 u105 105),Z3577⟩,⟨Z495,(R Z1389 u92 92),(R u112 Z2472 112),Z3916⟩,⟨(R (R Z616 u80 80) u92 92),(R Z1627 u28 28),(R u120 Z2794 120),Z4019⟩,⟨(R u114 Z922 114),(R u101 Z1892 101),Z3204,(R Z4123 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z972,Z1957,Z3325⟩,⟨(R Z297 u69 69),Z1194,(R u112 Z2260 112),Z3670⟩,⟨Z519,Z1517,(R (R Z2615 u49 49) u59 59),Z3941⟩,⟨Z702,Z1753,(R (R u120 Z2911 120) u128 128),Z4047⟩⟩,⟨⟨(R u1 Z102 1),Z1034,Z2018,Z3452⟩,⟨(R Z400 u80 80),(R u120 Z1227 120),Z2347,Z3854⟩,⟨Z545,Z1543,Z2657,Z3964⟩,⟨Z761,Z1798,(R u121 (R u114 Z2977 114) 121),Z4068⟩⟩,⟨⟨Z151,Z1076,(R u57 (R u41 Z2070 41) 57),Z3521⟩,⟨Z471,(R Z1336 u92 92),Z2380,Z3895⟩,⟨(R Z587 u44 44),Z1577,(R u120 Z2692 120),Z3987⟩,⟨Z791,(R Z1844 u44 44),(R (R Z3101 u92 92) u128 128),Z4103⟩⟩,⟨⟨Z187,(R u21 Z1133 21),Z2203,Z3610⟩,⟨Z499,Z1393,(R (R u112 (R Z2486 u80 80) 112) u128 128),Z3920⟩,⟨Z622,(R (R (R Z1655 u80 80) u92 92) u128 128),(R u114 Z2798 114),Z4024⟩,⟨Z926,(R u101 Z1898 101),(R Z3208 u128 128),Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4152,(R u1 Z9 1),(R u1 Z9 1)⟩,Z941,(R u37 Z1912 37),(R (R Z3237 u59 59) u61 61)⟩,⟨(R Z270 u5 5),(R u85 Z1159 85),(R Z2222 u105 105),Z3620⟩,⟨Z504,(R u85 Z1482 85),(R u114 Z2580 114),Z3927⟩,⟨Z656,(R u101 (R u65 Z1698 65) 101),(R u120 Z2842 120),Z4032⟩⟩,⟨⟨(R u65 Z64 65),(R Z983 u81 81),(R u37 Z1971 37),Z3339⟩,⟨Z334,Z1216,Z2265,Z3722⟩,⟨Z525,Z1529,Z2630,Z3948⟩,⟨(R Z721 u80 80),(R u114 Z1758 114),(R u121 Z2935 121),Z4053⟩⟩,⟨⟨(R u65 Z117 65),(R Z1040 u92 92),(R u112 Z2046 112),Z3488⟩,⟨(R u41 (R u1 Z421 1) 41),(R u121 Z1274 121),Z2361,Z3863⟩,⟨Z551,Z1550,(R u114 Z2677 114),Z3970⟩,⟨(R Z773 u80 80),Z1811,(R u121 Z2982 121),Z4076⟩⟩,⟨⟨Z160,(R u85 Z1103 85),(R (R Z2143 u44 44) u58 58),Z3564⟩,⟨Z476,Z1341,(R u112 Z2413 112),Z3903⟩,⟨Z593,Z1587,(R u101 (R u85 Z2745 85) 101),Z4003⟩,⟨Z883,Z1868,(R u121 Z3138 121),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4158,(R u65 Z23 65),(R u65 Z23 65)⟩,Z956,(R u101 Z1935 101),(R u64 Z3277 64)⟩,⟨Z287,(R u85 Z1169 85),Z2253,Z3653⟩,⟨Z508,(R u85 Z1493 85),(R u114 Z2589 114),Z3933⟩,⟨(R Z669 u69 69),Z1727,(R u120 Z2895 120),Z4037⟩⟩,⟨⟨(R u65 Z68 65),Z1005,(R u101 Z1995 101),Z3427⟩,⟨Z344,Z1220,(R u101 Z2304 101),Z3786⟩,⟨Z532,Z1536,Z2643,Z3954⟩,⟨Z727,Z1771,(R u121 Z2941 121),Z4059⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1060 85),(R u112 Z2052 112),Z3501⟩,⟨(R Z455 u105 105),(R (R (R Z1311 u25 25) u28 28) u58 58),(R u112 Z2368 112),Z3874⟩,⟨Z557,Z1560,(R u120 (R u114 Z2684 114) 120),Z3976⟩,⟨Z779,Z1818,(R u121 Z3039 121),Z4082⟩⟩,⟨⟨Z176,(R u85 Z1108 85),(R Z2165 u105 105),Z3570⟩,⟨Z489,(R (R Z1366 u28 28) u59 59),(R Z2434 u127 127),Z3908⟩,⟨(R Z613 u80 80),(R Z1605 u127 127),(R u120 (R u114 Z2791 114) 120),(R Z4015 u127 127)⟩,⟨(R Z906 u50 50),(R u101 Z1889 101),(R u64 Z3174 64),Z4119⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4165,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z969,(R u101 Z1939 101),Z3321⟩,⟨Z293,Z1182,Z2257,Z3661⟩,⟨Z515,Z1507,(R u114 Z2593 114),Z3938⟩,⟨Z694,(R u114 Z1750 114),(R u120 Z2908 120),Z4043⟩⟩,⟨⟨Z87,(R Z1015 u28 28),(R u101 Z1999 101),Z3437⟩,⟨Z353,(R u120 Z1224 120),(R Z2325 u105 105),Z3821⟩,⟨Z542,Z1540,Z2647,Z3959⟩,⟨Z748,(R Z1791 u33 33),(R u121 (R u114 Z2974 114) 121),(R Z4064 u127 127)⟩⟩,⟨⟨Z141,(R u85 Z1068 85),(R u120 Z2056 120),Z3512⟩,⟨Z465,Z1331,Z2372,Z3880⟩,⟨Z565,Z1570,(R u114 Z2688 114),Z3981⟩,⟨Z785,Z1841,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4098⟩⟩,⟨⟨Z181,(R u85 Z1112 85),Z2170,Z3578⟩,⟨Z496,(R Z1390 u92 92),(R (R u112 Z2482 112) u128 128),(R Z3917 u127 127)⟩,⟨(R (R Z617 u80 80) u92 92),Z1634,(R u120 Z2795 120),Z4021⟩,⟨Z923,(R u101 Z1894 101),(R Z3205 u128 128),Z4126⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z979,Z1958,Z3327⟩,⟨(R Z298 u69 69),Z1199,(R u112 Z2261 112),Z3689⟩,⟨Z520,Z1518,(R (R Z2616 u49 49) u59 59),Z3943⟩,⟨Z714,(R u114 Z1754 114),(R u121 Z2930 121),Z4048⟩⟩,⟨⟨(R u1 Z103 1),(R Z1036 u92 92),(R (R Z2035 u48 48) u56 56),Z3456⟩,⟨(R Z401 u80 80),(R u120 Z1228 120),Z2348,Z3858⟩,⟨Z546,Z1544,Z2667,Z3965⟩,⟨Z763,Z1799,(R u121 Z2978 121),Z4069⟩⟩,⟨⟨Z155,(R u21 Z1077 21),(R u57 (R u41 Z2074 41) 57),Z3522⟩,⟨Z472,(R Z1337 u92 92),Z2382,Z3896⟩,⟨(R (R Z588 u28 28) u44 44),Z1580,Z2700,Z3990⟩,⟨Z794,Z1845,(R Z3102 u92 92),Z4104⟩⟩,⟨⟨Z188,(R u21 Z1140 21),(R Z2217 u105 105),Z3613⟩,⟨Z500,Z1447,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3922⟩,⟨(R Z643 u5 5),(R (R Z1656 u80 80) u128 128),Z2806,Z4027⟩,⟨(R u114 Z927 114),(R u101 Z1901 101),Z3209,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R Z4153 u127 127),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z944,(R u101 Z1932 101),(R u64 Z3265 64)⟩,⟨Z284,(R u85 Z1166 85),(R u112 Z2250 112),Z3632⟩,⟨Z505,(R u85 Z1487 85),(R u114 Z2583 114),Z3928⟩,⟨Z657,(R u101 (R u65 Z1704 65) 101),(R Z2858 u127 127),(R Z4033 u127 127)⟩⟩,⟨⟨(R u65 Z65 65),(R Z985 u81 81),(R u101 Z1985 101),Z3341⟩,⟨Z335,(R u120 Z1217 120),(R u112 Z2266 112),Z3756⟩,⟨Z529,Z1530,Z2639,Z3949⟩,⟨(R Z723 u80 80),Z1760,(R u121 Z2936 121),Z4054⟩⟩,⟨⟨(R u65 Z118 65),(R Z1041 u92 92),(R u112 Z2048 112),Z3491⟩,⟨(R u65 Z434 65),(R u121 Z1277 121),Z2362,Z3864⟩,⟨Z554,Z1551,(R u120 Z2678 120),Z3971⟩,⟨(R Z774 u80 80),Z1813,(R u121 Z3027 121),Z4077⟩⟩,⟨⟨Z161,(R u85 Z1104 85),Z2156,Z3566⟩,⟨Z477,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u112 Z2415 112),Z3905⟩,⟨Z600,Z1591,(R u101 (R u85 Z2746 85) 101),Z4006⟩,⟨Z894,Z1869,(R u121 Z3150 121),(R Z4113 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4159,(R u65 Z25 65),(R u65 Z25 65)⟩,Z959,(R u101 Z1936 101),Z3317⟩,⟨Z288,(R u85 Z1170 85),(R u112 Z2254 112),Z3656⟩,⟨Z510,Z1496,(R u114 Z2590 114),Z3934⟩,⟨(R Z670 u69 69),(R (R Z1735 u33 33) u50 50),(R u120 Z2901 120),Z4038⟩⟩,⟨⟨(R u65 Z69 65),(R Z1011 u28 28),(R u101 Z1996 101),Z3432⟩,⟨Z346,(R u120 Z1221 120),(R u101 Z2310 101),Z3789⟩,⟨Z534,Z1537,Z2644,Z3955⟩,⟨Z734,Z1773,(R u121 Z2943 121),Z4060⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1062 85),(R u120 Z2053 120),Z3505⟩,⟨Z459,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u112 Z2369 112),Z3875⟩,⟨Z558,Z1563,(R u120 (R u114 Z2685 114) 120),Z3978⟩,⟨Z780,Z1819,(R u121 Z3040 121),Z4084⟩⟩,⟨⟨Z177,(R u85 Z1109 85),(R Z2166 u105 105),Z3572⟩,⟨Z491,(R (R Z1367 u25 25) u59 59),(R u112 Z2462 112),Z3913⟩,⟨(R (R Z614 u80 80) u92 92),Z1606,(R u120 (R u114 Z2792 114) 120),Z4017⟩,⟨(R Z908 u50 50),(R u101 Z1890 101),(R (R Z3183 u58 58) u61 61),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4166 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,Z970,(R u101 Z1940 101),Z3322⟩,⟨(R Z294 u69 69),Z1187,Z2258,Z3665⟩,⟨Z516,Z1512,Z2594,(R Z3939 u127 127)⟩,⟨Z696,Z1751,(R (R u120 Z2909 120) u128 128),Z4044⟩⟩,⟨⟨Z88,Z1027,(R u101 Z2000 101),Z3439⟩,⟨Z373,Z1225,Z2329,Z3823⟩,⟨Z543,Z1541,Z2655,(R Z3960 u127 127)⟩,⟨Z749,Z1796,(R u121 Z2975 121),Z4066⟩⟩,⟨⟨Z149,(R u85 Z1073 85),(R u120 (R u112 Z2057 112) 120),Z3514⟩,⟨Z466,Z1332,Z2374,Z3881⟩,⟨Z567,Z1571,(R u120 Z2690 120),Z3983⟩,⟨Z788,(R Z1842 u44 44),(R Z3099 u128 128),Z4100⟩⟩,⟨⟨Z182,Z1128,(R (R Z2195 u44 44) u59 59),Z3579⟩,⟨Z497,(R Z1391 u92 92),(R (R u112 (R Z2484 u80 80) 112) u128 128),Z3918⟩,⟨Z619,(R (R Z1653 u80 80) u92 92),(R u114 Z2796 114),Z4022⟩,⟨(R u114 Z924 114),(R u101 Z1895 101),(R Z3206 u128 128),Z4127⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z980,(R u37 Z1959 37),Z3328⟩,⟨Z305,(R Z1206 u56 56),(R u112 Z2262 112),Z3708⟩,⟨Z521,Z1519,(R (R Z2618 u49 49) u59 59),Z3944⟩,⟨(R Z718 u80 80),(R u114 Z1755 114),(R u121 Z2931 121),(R Z4049 u127 127)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1037 u92 92),(R u112 Z2042 112),Z3465⟩,⟨(R Z403 u80 80),(R u121 Z1265 121),(R u112 Z2356 112),Z3859⟩,⟨Z547,Z1545,(R u120 (R u114 Z2674 114) 120),Z3966⟩,⟨Z769,Z1800,(R u121 Z2979 121),Z4072⟩⟩,⟨⟨Z156,(R u21 Z1078 21),(R u57 (R u41 Z2076 41) 57),Z3524⟩,⟨Z473,(R Z1338 u92 92),Z2401,Z3897⟩,⟨(R (R Z589 u28 28) u44 44),Z1582,(R u37 (R u21 Z2716 21) 37),Z3993⟩,⟨(R Z801 u48 48),Z1855,(R (R Z3103 u92 92) u128 128),Z4107⟩⟩,⟨⟨Z189,(R u21 Z1145 21),(R Z2218 u105 105),Z3614⟩,⟨Z501,(R u21 Z1449 21),(R u121 (R u114 Z2516 114) 121),Z3923⟩,⟨Z645,(R (R (R Z1657 u80 80) u92 92) u128 128),(R Z2829 u56 56),Z4028⟩,⟨(R u114 Z929 114),(R u101 (R Z1904 u69 69) 101),(R Z3210 u128 128),(R Z4132 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4156,(R u65 Z19 65),(R u65 Z19 65)⟩,Z945,(R u101 Z1933 101),(R u64 Z3268 64)⟩,⟨Z285,(R u85 Z1167 85),Z2251,Z3635⟩,⟨Z506,(R u85 Z1488 85),(R u114 Z2586 114),Z3929⟩,⟨Z660,Z1712,(R u120 Z2888 120),Z4034⟩⟩,⟨⟨(R u65 Z66 65),(R Z988 u81 81),(R u101 Z1986 101),Z3375⟩,⟨Z336,(R u120 Z1218 120),(R u112 Z2267 112),Z3763⟩,⟨Z530,Z1532,Z2641,Z3950⟩,⟨Z724,Z1765,(R u121 Z2938 121),Z4055⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1050 21),(R u120 Z2049 120),Z3495⟩,⟨(R u65 Z443 65),Z1288,(R u112 Z2366 112),Z3866⟩,⟨Z555,Z1553,(R u120 Z2679 120),Z3974⟩,⟨(R Z775 u80 80),Z1814,(R u121 Z3028 121),(R Z4078 u127 127)⟩⟩,⟨⟨Z172,(R u85 Z1106 85),Z2158,Z3568⟩,⟨Z478,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u112 Z2417 112),Z3906⟩,⟨Z606,Z1596,Z2753,Z4011⟩,⟨Z895,Z1870,(R Z3155 u127 127),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4160 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,Z962,(R u101 Z1937 101),Z3318⟩,⟨Z289,(R u85 Z1171 85),(R u112 Z2255 112),Z3658⟩,⟨Z511,Z1500,(R u114 Z2591 114),Z3935⟩,⟨Z671,(R (R Z1737 u33 33) u50 50),(R (R u120 Z2906 120) u128 128),Z4039⟩⟩,⟨⟨(R u65 Z70 65),(R Z1013 u28 28),(R u101 Z1997 101),Z3433⟩,⟨(R Z349 u69 69),Z1222,(R u101 Z2311 101),Z3791⟩,⟨Z539,Z1538,Z2645,Z3956⟩,⟨Z736,Z1774,(R u121 (R Z2945 u105 105) 121),Z4062⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1064 85),(R u120 (R u112 Z2054 112) 120),Z3508⟩,⟨Z462,(R (R Z1313 u25 25) u58 58),(R u112 Z2370 112),Z3876⟩,⟨Z559,Z1565,(R u120 (R u114 Z2686 114) 120),Z3979⟩,⟨Z782,Z1828,(R u121 Z3041 121),Z4090⟩⟩,⟨⟨Z178,(R u85 Z1110 85),(R Z2167 u105 105),Z3574⟩,⟨Z492,(R Z1388 u92 92),(R u112 Z2463 112),Z3915⟩,⟨(R Z615 u92 92),(R u64 Z1621 64),(R u120 Z2793 120),Z4018⟩,⟨Z920,(R u101 Z1891 101),Z3192,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4167 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,Z971,(R u101 Z1941 101),Z3323⟩,⟨(R Z296 u69 69),Z1193,Z2259,Z3668⟩,⟨Z518,Z1513,Z2604,Z3940⟩,⟨Z697,(R u114 Z1752 114),(R (R u120 Z2910 120) u128 128),Z4045⟩⟩,⟨⟨(R u1 Z91 1),Z1031,Z2011,Z3445⟩,⟨Z375,(R u120 Z1226 120),Z2336,Z3830⟩,⟨Z544,Z1542,Z2656,Z3961⟩,⟨Z750,Z1797,(R u121 Z2976 121),Z4067⟩⟩,⟨⟨Z150,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u57 (R u41 Z2067 41) 57),Z3515⟩,⟨Z470,(R Z1335 u92 92),Z2375,Z3886⟩,⟨(R Z586 u28 28),Z1572,(R u120 Z2691 120),Z3985⟩,⟨Z789,(R Z1843 u44 44),(R (R Z3100 u92 92) u128 128),(R Z4102 u127 127)⟩⟩,⟨⟨Z183,Z1129,Z2202,Z3602⟩,⟨Z498,(R Z1392 u92 92),(R (R u112 (R Z2485 u80 80) 112) u128 128),Z3919⟩,⟨Z621,(R (R Z1654 u92 92) u128 128),(R u114 Z2797 114),Z4023⟩,⟨(R u114 Z925 114),(R u101 Z1896 101),(R Z3207 u128 128),Z4128⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z981,(R u37 Z1961 37),Z3331⟩,⟨Z308,Z1213,Z2263,Z3713⟩,⟨Z522,Z1524,(R Z2619 u59 59),Z3945⟩,⟨(R Z719 u80 80),Z1756,(R u121 Z2932 121),Z4050⟩⟩,⟨⟨(R u65 Z115 65),Z1038,(R u120 Z2043 120),Z3467⟩,⟨(R Z404 u80 80),(R u121 Z1268 121),(R u112 Z2358 112),Z3861⟩,⟨Z548,Z1546,(R u114 Z2675 114),Z3968⟩,⟨(R Z771 u80 80),Z1801,(R u121 (R u114 Z2980 114) 121),Z4073⟩⟩,⟨⟨Z158,(R u21 Z1081 21),(R u57 (R u41 Z2080 41) 57),Z3547⟩,⟨Z474,Z1339,(R u112 Z2409 112),Z3898⟩,⟨(R (R Z590 u28 28) u44 44),Z1584,(R u101 (R u85 Z2736 85) 101),Z3995⟩,⟨(R u21 (R u1 Z836 1) 21),Z1865,(R (R Z3104 u92 92) u128 128),Z4109⟩⟩,⟨⟨Z190,(R u85 Z1156 85),(R Z2219 u105 105),Z3615⟩,⟨Z502,(R u85 Z1475 85),(R u114 Z2577 114),Z3924⟩,⟨Z647,(R (R (R Z1658 u80 80) u92 92) u128 128),(R u120 Z2838 120),Z4029⟩,⟨(R Z930 u81 81),Z1905,(R u64 Z3220 64),Z4149⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
