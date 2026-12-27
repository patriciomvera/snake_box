import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2612836 : Store4 := (node (node (node (node (node (lf 1161947396767268868) (lf 106114751783081) (lf 14832836817) (lf 116558702215196)) (node (lf 9346855575561) (lf 103916399665309) (lf 1958095) (lf 116561118134336)) (node (lf 6715326495144419672198) (lf 56630687899719) (lf 1139548161054703804) (lf 6715326495144419672198)) (node (lf 56628003282983) (lf 1712333) (lf 3391829) (lf 56628003282983))) (node (node (lf 11074117765) (lf 12148170899) (lf 1612345848116068390) (lf 15771877406)) (node (lf 29138736029701) (lf 1564735) (lf 2056437) (lf 126457259802696)) (node (lf 102815008792731) (lf 12101424440460528091144) (lf 3326211) (lf 102815008792731)) (node (lf 819750800968704134) (lf 1098999269653250196) (lf 3506553) (lf 819750800968704134))) (node (node (lf 13355901063) (lf 1499191) (lf 16712016103) (lf 100066832859176)) (node (lf 6641530511650192507012) (lf 12819325111) (lf 16980549813) (lf 15435915366)) (node (lf 104464276209814) (lf 1925325) (lf 3457321) (lf 104464276209814)) (node (lf 10994736881380318609442) (lf 14564368537) (lf 105562780467216) (lf 10994736881380318609442))) (node (node (lf 110511187370117) (lf 12819325083) (lf 1925347) (lf 117659824472116)) (node (lf 47832446984199) (lf 1859779) (lf 136905708437736) (lf 47832446984199)) (node (lf 29139809902597) (lf 8707854109071898083468) (lf 3522871) (lf 29139809902597)) (node (lf 15906349229) (lf 14832853205) (lf 13087473688) (lf 15906349229)))) (node (node (node (lf 1597575) (lf 12953460911) (lf 1769680) (lf 138548935098396)) (node (lf 936845489248256136) (lf 139101174472885) (lf 16040911023) (lf 15772155968)) (node (lf 1261025489527685140) (lf 127008023060679) (lf 16779231470) (lf 1261025489527685140)) (node (lf 56628540203047) (lf 1712273) (lf 3359079) (lf 56628540203047))) (node (node (lf 13221798021) (lf 169328817643556) (lf 128108608413863) (lf 12080021539)) (node (lf 46732801122309) (lf 34638576148511) (lf 2023651) (lf 138551887888456)) (node (lf 981886983818403986) (lf 119310502125765) (lf 3375385) (lf 981886983818403986)) (node (lf 57727112241161) (lf 135254427492502) (lf 3391869) (lf 57727112241161))) (node (node (lf 22541666164743) (lf 1396149973036613654) (lf 15638257833) (lf 116559507521576)) (node (lf 17044108140563) (lf 12819226783) (lf 2040055) (lf 16643981419)) (node (lf 35736342749213) (lf 1794243) (lf 3244331) (lf 35736342749213)) (node (lf 1532079) (lf 16711885001) (lf 117657408552976) (lf 1532079))) (node (node (lf 110512261243017) (lf 1548349) (lf 2072813) (lf 105565330604086)) (node (lf 100615985504407) (lf 1459212463857246212) (lf 136905574121688) (lf 100615985504407)) (node (lf 95119098552453) (lf 14027448519) (lf 3506497) (lf 95119098552453)) (node (lf 12819243183) (lf 139103053766813) (lf 126454038577176) (lf 12819243183)))) (node (node (node (lf 1409359877) (lf 106114751766673) (lf 1099008067021586596) (lf 100066161770526)) (node (lf 10403111059) (lf 103915996946589) (lf 15906709681) (lf 14228676692)) (node (lf 84122774184073) (lf 7896134315035445444742) (lf 16510730430) (lf 84122774184073)) (node (lf 96218610196615) (lf 712723) (lf 3195245) (lf 96218610196615))) (node (node (lf 9597689991) (lf 1387141674136010772) (lf 9076843046387410583718) (lf 13422362659)) (node (lf 117110136283283) (lf 106115691405471) (lf 1859763) (lf 15772319828)) (node (lf 85837127663781805736230924) (lf 8560262142083443769540) (lf 3522841) (lf 85837127663781805736230924)) (node (lf 10920940892388331913224) (lf 119311441764553) (lf 3211649) (lf 10920940892388331913224))) (node (node (lf 22541666230281) (lf 1107989974220161174) (lf 16712016073) (lf 15771959336)) (node (lf 30238650343447) (lf 106115624304816) (lf 2023655) (lf 138555109113976)) (node (lf 18143888220177) (lf 7315497029) (lf 3391797) (lf 18143888220177)) (node (lf 4094009381) (lf 1794139) (lf 138548129792016) (lf 4094009381))) (node (node (lf 86321394720901) (lf 35738221977629) (lf 16980484269) (lf 117659958689846)) (node (lf 118209782161559) (lf 14295834821) (lf 2056411) (lf 118209782161559)) (node (lf 11342749829) (lf 1712209) (lf 3457353) (lf 11342749829)) (node (lf 16040452263) (lf 16980353229) (lf 138548666662936) (lf 16040452263)))) (node (node (node (lf 4630814725) (lf 11879653521) (lf 1099008067021340836) (lf 116558836432926)) (node (lf 46732801122323) (lf 7084401006900703232156) (lf 130857723101360) (lf 16644595832)) (node (lf 118757524668552) (lf 44535120453701) (lf 3227907) (lf 118757524668552)) (node (lf 127004935774343) (lf 1098999269854716100) (lf 3375481) (lf 127004935774343))) (node (node (lf 10134610055) (lf 1098981675319574676) (lf 66527500754985) (lf 1925155)) (node (lf 117108257235077) (lf 12953575607) (lf 16712114389) (lf 14362173526)) (node (lf 1302559) (lf 8560262142083443753096) (lf 3227941) (lf 1302559)) (node (lf 1044928033423917192) (lf 119311441666201) (lf 9663963152) (lf 1044928033423917192))) (node (node (lf 92918464454791) (lf 4228358203) (lf 893035) (lf 105565196386356)) (node (lf 47832447000599) (lf 12953567408) (lf 16577781943) (lf 47832447000599)) (node (lf 303139) (lf 15906513101) (lf 3359031) (lf 303139)) (node (lf 12684992677) (lf 1810525) (lf 92369177608216) (lf 12684992677))) (node (node (lf 113809185431687) (lf 68723570810909) (lf 1957999) (lf 136351656640566)) (node (lf 100615985488007) (lf 14295801989) (lf 8389500989) (lf 100615985488007)) (node (lf 12148056197) (lf 1712335) (lf 3293515) (lf 12148056197)) (node (lf 35737416622121) (lf 139103053652125) (lf 100066027552796) (lf 35737416622121))))) (node (node (node (node (lf 1106053) (lf 97318524493969) (lf 14765719760) (lf 117658213859356)) (node (lf 792713258540826760) (lf 139100906021045) (lf 1958063) (lf 117660629778496)) (node (lf 1253401) (lf 56629748359175) (lf 1139548161054572732) (lf 1253401)) (node (lf 30239321546759) (lf 14027432081) (lf 3490133) (lf 30239321546759))) (node (node (lf 13221601413) (lf 12550856883) (lf 13208364209916567142438) (lf 136350046027806)) (node (lf 46730922074117) (lf 35738356244535) (lf 2007267) (lf 13422649416)) (node (lf 120407194837147) (lf 12101532526851584983048) (lf 3350935) (lf 120407194837147)) (node (lf 1035923583082487942) (lf 1761367) (lf 3539321) (lf 1035923583082487942))) (node (node (lf 13356032135) (lf 170428463505446) (lf 15638257833) (lf 105564391079976)) (node (lf 7822230218758660702340) (lf 12819325087) (lf 2007253) (lf 15772467302)) (node (lf 104464276209806) (lf 1695939) (lf 3506473) (lf 104464276209806)) (node (lf 1433773) (lf 136903762026697) (lf 13087408144) (lf 1433773))) (node (node (lf 110512261111941) (lf 16845889723) (lf 2056427) (lf 126455917625396)) (node (lf 84023517438318590189256710) (lf 1613893) (lf 136905708437720) (lf 84023517438318590189256710)) (node (lf 10773096719422698307588) (lf 1695823) (lf 3277119) (lf 10773096719422698307588)) (node (lf 8707709976289488437388) (lf 16980353243) (lf 109961363914776) (lf 8707709976289488437388)))) (node (node (node (lf 1597587) (lf 106114751766697) (lf 14765719760) (lf 10603487262)) (node (lf 936845489248239752) (lf 106115557073053) (lf 16040714415) (lf 136352327729216)) (node (lf 1261021641035644936) (lf 118210990497927) (lf 137455464202430) (lf 1261021641035644936)) (node (lf 56628540137479) (lf 712789) (lf 3408231) (lf 56628540137479))) (node (node (lf 2617319431) (lf 169328817643540) (lf 131407143297191) (lf 12214255651)) (node (lf 99516071190675) (lf 34638307647519) (lf 2023603) (lf 117661971955796)) (node (lf 981886983952621714) (lf 110514274869385) (lf 3408153) (lf 981886983952621714)) (node (lf 10920940892388331929636) (lf 1108004270018969750) (lf 3416479) (lf 10920940892388331929636))) (node (node (lf 40133852209159) (lf 105015642742935) (lf 2040041) (lf 117659019165736)) (node (lf 30238247673875) (lf 1581121) (lf 16712130791) (lf 16644923512)) (node (lf 18144022437905) (lf 1925339) (lf 3260715) (lf 18144022437905)) (node (lf 128655344124076) (lf 14564270233) (lf 126453501706256) (lf 128655344124076))) (node (node (lf 6198790635083801870468) (lf 68723839311931) (lf 1941709) (lf 13087719478)) (node (lf 118208171548823) (lf 117111747322053) (lf 2072827) (lf 118208171548823)) (node (lf 11611218085) (lf 16040714439) (lf 3227973) (lf 11611218085)) (node (lf 16040468655) (lf 14832804045) (lf 10201423896) (lf 16040468655)))) (node (node (node (lf 2483101701) (lf 12953460909) (lf 1062977070576468132) (lf 105563719991326)) (node (lf 1220629) (lf 139100905971885) (lf 15906513073) (lf 14362894422)) (node (lf 84122707067016) (lf 8486430125394151096454) (lf 137455464202430) (lf 84122707067016)) (node (lf 127005338443943) (lf 1744981) (lf 3285391) (lf 127005338443943))) (node (node (lf 10134560903) (lf 103915996881045) (lf 9076870068535266164902) (lf 14227767331)) (node (lf 99516339658901) (lf 12953575611) (lf 1126035163149254834) (lf 136353669906516)) (node (lf 846763051944411276) (lf 7969930299079227113608) (lf 3391773) (lf 846763051944411276)) (node (lf 792726454291169416) (lf 14564384969) (lf 83572547584016) (lf 792726454291169416))) (node (node (lf 40133852274697) (lf 1107986125593821334) (lf 16712016041) (lf 136350717116456)) (node (lf 47830836387863) (lf 106115624304816) (lf 2023639) (lf 47830836387863)) (node (lf 35736342732825) (lf 100344827939109294114897932) (lf 3424565) (lf 35736342732825)) (node (lf 11879686309) (lf 16846135515) (lf 85772107743256) (lf 11879686309))) (node (node (lf 95118293082253) (lf 68723839311925) (lf 15906480301) (lf 126456051843126)) (node (lf 100615985488019) (lf 13490495621) (lf 2056379) (lf 100615985488019)) (node (lf 99517413499013) (lf 1513254010252525584) (lf 3490121) (lf 99517413499013)) (node (lf 16040583343) (lf 14832738461) (lf 86871887822876) (lf 16040583343)))) (node (node (node (lf 10000343173) (lf 12953460881) (lf 1892455) (lf 117658348077086)) (node (lf 15944596496389) (lf 9298023808194401697948) (lf 130857454665904) (lf 16913031292)) (node (lf 1269787) (lf 40136939708425) (lf 3252619) (lf 1269787)) (node (lf 100617059360903) (lf 990910679573102740) (lf 3408249) (lf 100617059360903))) (node (node (lf 11208351879) (lf 1098977826827436180) (lf 57731273269289) (lf 16643981347)) (node (lf 117110136316053) (lf 106115691307167) (lf 16712114357) (lf 15772336214)) (node (lf 86440483642843358226989070) (lf 1486246157188972620) (lf 3309861) (lf 86440483642843358226989070)) (node (lf 1044931881915957384) (lf 136903762043033) (lf 92368640737296) (lf 1044931881915957384))) (node (node (lf 92919001325703) (lf 12819341499) (lf 909419) (lf 13087703092)) (node (lf 30238650327059) (lf 12953551024) (lf 16577650871) (lf 30238650327059)) (node (lf 319523) (lf 14832738501) (lf 3408183) (lf 319523)) (node (lf 11611185293) (lf 68725718605909) (lf 98966247473176) (lf 11611185293))) (node (node (lf 96217938927759) (lf 106115557187765) (lf 1958119) (lf 138550679928886)) (node (lf 118208171532423) (lf 7822338331541218279556) (lf 8389369917) (lf 118208171532423)) (node (lf 810742502202318980) (lf 14027448465) (lf 3342667) (lf 810742502202318980)) (node (lf 26941189333009) (lf 9298154428528259072156) (lf 105563585773596) (lf 26941189333009))))) (node (node (node (node (lf 1597573) (lf 11879702697) (lf 1802456) (lf 126454307012636)) (node (lf 936828446616682632) (lf 139100906021021) (lf 16040714415) (lf 126456722931776)) (node (lf 10330320810210796666888) (lf 118211393167559) (lf 1139548160517701820) (lf 10330320810210796666888)) (node (lf 56628540153895) (lf 1712329) (lf 3318163) (lf 56628540153895))) (node (node (lf 11074183301) (lf 12282388627) (lf 1612349146650951718) (lf 138549069316126)) (node (lf 46732801155093) (lf 35738356211759) (lf 2007219) (lf 15772221512)) (node (lf 120409073885339) (lf 12101532530700077023240) (lf 3547567) (lf 120409073885339)) (node (lf 1035927981531652230) (lf 135254427492550) (lf 3187075) (lf 1035927981531652230))) (node (node (lf 1122313) (lf 170428463505430) (lf 16712016103) (lf 13087604776)) (node (lf 7822230220957683957892) (lf 12819292335) (lf 2007221) (lf 136354877866086)) (node (lf 104464276177038) (lf 1794255) (lf 3522857) (lf 104464276177038)) (node (lf 1532077) (lf 119311307448473) (lf 109960827043856) (lf 1532077))) (node (node (lf 92919001391241) (lf 16845856923) (lf 1941613) (lf 136351522422836)) (node (lf 100615582834835) (lf 46734412161093) (lf 1121531563521933528) (lf 100615582834835)) (node (lf 10773132750418740527108) (lf 5436465223) (lf 3375425) (lf 10773132750418740527108)) (node (lf 7449485359) (lf 14832853149) (lf 116558433779736) (lf 7449485359)))) (node (node (node (lf 106662426886276) (lf 97318390276241) (lf 1892579) (lf 92369580261406)) (node (lf 10134659219) (lf 139101174472877) (lf 16040927441) (lf 138551351017536)) (node (lf 1261025489527685128) (lf 127007083520135) (lf 16779231422) (lf 1261025489527685128)) (node (lf 88858040197222780681601030) (lf 745557) (lf 3457383) (lf 88858040197222780681601030))) (node (node (lf 2617434119) (lf 169328347742228) (lf 9076870068535266394310) (lf 12885426211)) (node (lf 117108257235091) (lf 11732417495893935505438) (lf 2056419) (lf 126458065109076)) (node (lf 1286173) (lf 128106595147913) (lf 3473689) (lf 1286173)) (node (lf 10920940888539839889416) (lf 135254360244374) (lf 3539325) (lf 10920940888539839889416))) (node (node (lf 22541666164741) (lf 855784546461073558) (lf 1908937) (lf 126455112319016)) (node (lf 47830433718291) (lf 4362575905) (lf 16712130775) (lf 16912449643)) (node (lf 35736342749209) (lf 1053962173398220994) (lf 3309867) (lf 35736342749209)) (node (lf 1417261) (lf 16711884953) (lf 15771762704) (lf 1417261))) (node (node (lf 7379382255801213173892) (lf 68723570860085) (lf 1941677) (lf 109963377180726)) (node (lf 100615582834823) (lf 13758963909) (lf 16980599003) (lf 100615582834823)) (node (lf 99517145063557) (lf 13893165199) (lf 3342661) (lf 99517145063557)) (node (lf 12819226791) (lf 16980353237) (lf 15771828248) (lf 12819226791)))) (node (node (node (lf 4630585349) (lf 11879686289) (lf 1099005867595432100) (lf 13087522846)) (node (lf 29138736029715) (lf 139100905971869) (lf 130857723298000) (lf 15436636262)) (node (lf 118757524684948) (lf 8486466157489704943750) (lf 8389599297) (lf 118757524684948)) (node (lf 100616656707719) (lf 1531274456545656852) (lf 3482023) (lf 100616656707719))) (node (node (lf 11208302727) (lf 846776247694688404) (lf 1908841) (lf 14362001443)) (node (lf 117108525703317) (lf 106115691372719) (lf 16980582645) (lf 138552693194836)) (node (lf 990895282651873428) (lf 8560226109437932765320) (lf 3490079) (lf 990895282651873428)) (node (lf 1044931881915957412) (lf 16711885015) (lf 85771570872336) (lf 1044931881915957412))) (node (node (lf 40134926016521) (lf 1107989974220062870) (lf 16712016073) (lf 138549740404776)) (node (lf 30238247673863) (lf 12953567420) (lf 2023607) (lf 30238247673863)) (node (lf 35736342732817) (lf 14027432133) (lf 3506485) (lf 35736342732817)) (node (lf 12685025453) (lf 14832853147) (lf 86871619387416) (lf 12685025453))) (node (node (lf 112710479126669) (lf 68723839311901) (lf 16980484269) (lf 12214689846)) (node (lf 118208171532435) (lf 14295867589) (lf 16846119099) (lf 118208171532435)) (node (lf 12148121765) (lf 14027448521) (lf 3162443) (lf 12148121765)) (node (lf 16040452239) (lf 16980353181) (lf 10469269532) (lf 16040452239)))) (node (node (node (lf 11074084997) (lf 12282405043) (lf 1612349146718330950) (lf 126454441230366)) (node (lf 29139004497941) (lf 9298010295745849426076) (lf 129757943038128) (lf 116561655005256)) (node (lf 17044376608787) (lf 57729259986953) (lf 3260675) (lf 17044376608787)) (node (lf 127005875364007) (lf 1098999269854716052) (lf 3449251) (lf 127005875364007))) (node (node (lf 13355835527) (lf 9002857884217955877012) (lf 66527500509225) (lf 16912449571)) (node (lf 99516339626117) (lf 12953575599) (lf 2072821) (lf 136353804124246)) (node (lf 86441664369572614550798358) (lf 1695949) (lf 3309863) (lf 86441664369572614550798358)) (node (lf 1044931881915941000) (lf 14564368585) (lf 98965710602256) (lf 1044931881915941000))) (node (node (lf 110511187370119) (lf 12685107355) (lf 1941739) (lf 109963242962996)) (node (lf 30238650327047) (lf 1614019) (lf 2039929) (lf 30238650327047)) (node (lf 1351717) (lf 15906480325) (lf 3473719) (lf 1351717)) (node (lf 15906218149) (lf 68725718556749) (lf 100065759117336) (lf 15906218149))) (node (node (lf 113810124972175) (lf 106115557187741) (lf 16040911055) (lf 13087801408)) (node (lf 118209782210711) (lf 1630279) (lf 1711436585126035516) (lf 118209782210711)) (node (lf 1368103) (lf 14027432137) (lf 3539277) (lf 1368103)) (node (lf 35737416605737) (lf 52232909938719) (lf 13087506460) (lf 35737416605737))))) (node (node (node (node (lf 1204359) (lf 106114751783057) (lf 1802448) (lf 136349911810076)) (node (lf 936845489248256140) (lf 106115557138605) (lf 16040911055) (lf 12885778496)) (node (lf 10330320810210796666888) (lf 127007486189767) (lf 1139544861982818492) (lf 10330320810210796666888)) (node (lf 56627600613383) (lf 14027399313) (lf 3514795) (lf 56627600613383))) (node (node (lf 13221666949) (lf 1482805) (lf 131407277777095) (lf 11274616867)) (node (lf 46732801187861) (lf 35738356211743) (lf 2056439) (lf 136352864600136)) (node (lf 120409073901723) (lf 12101532530700077006856) (lf 3277079) (lf 120409073901723)) (node (lf 1384489) (lf 118761685827734) (lf 3219847) (lf 1384489))) (node (node (lf 13745036271623) (lf 170427993604118) (lf 15638257865) (lf 109962437656616)) (node (lf 1237015) (lf 12819292319) (lf 16443416757) (lf 138553901154406)) (node (lf 18144022470681) (lf 1925327) (lf 3162411) (lf 18144022470681)) (node (lf 1925293) (lf 136903762026649) (lf 116557896908816) (lf 1925293))) (node (node (lf 110512261177481) (lf 9224227824150620029082) (lf 1639370194860736556) (lf 138550545711156)) (node (lf 118207768879251) (lf 46734143692805) (lf 136905708339416) (lf 118207768879251)) (node (lf 99517413531813) (lf 7449747535) (lf 3440961) (lf 99517413531813)) (node (lf 11879702695) (lf 121510733455517) (lf 117657945423896) (lf 11879702695)))) (node (node (node (lf 872488965) (lf 11879686313) (lf 1099008067021586628) (lf 98966650126366)) (node (lf 10403094675) (lf 139101174472861) (lf 15906709713) (lf 13423370312)) (node (lf 1261025489527668744) (lf 127008023109831) (lf 16779165886) (lf 1261025489527668744)) (node (lf 100617059377319) (lf 696339) (lf 3539303) (lf 100617059377319))) (node (node (lf 4764917767) (lf 1387141674136010772) (lf 9076870068535266394278) (lf 1597475)) (node (lf 99516339626131) (lf 106115691405495) (lf 2056371) (lf 14227955796)) (node (lf 85837127663781805736280084) (lf 119311039013061) (lf 3490073) (lf 85837127663781805736280084)) (node (lf 10920940892388331929608) (lf 14564384981) (lf 3383707) (lf 10920940892388331929608))) (node (node (lf 40133852209157) (lf 1107989974220161190) (lf 1908905) (lf 11275165736)) (node (lf 17044108140551) (lf 11806208975238779502624) (lf 16712130743) (lf 16913358972)) (node (lf 35736342749201) (lf 5436448837) (lf 3375413) (lf 35736342749201)) (node (lf 3288703013) (lf 9150562459341049888920) (lf 136349106503696) (lf 3288703013))) (node (node (lf 7379454313395251101828) (lf 35738221977645) (lf 16980484301) (lf 116560447045686)) (node (lf 118207768879239) (lf 112713432342661) (lf 16980598971) (lf 118207768879239)) (node (lf 12148088997) (lf 16040714383) (lf 3408201) (lf 12148088997)) (node (lf 11745419407) (lf 14832803997) (lf 136349643374616) (lf 11745419407)))) (node (node (node (lf 2483200005) (lf 12953460905) (lf 1099008066618687652) (lf 109961766567966)) (node (lf 46730922074131) (lf 139100905906333) (lf 130857723297968) (lf 1597547)) (node (lf 118757524684936) (lf 1646665) (lf 25770786880) (lf 118757524684936)) (node (lf 127005875314855) (lf 121510330671253) (lf 3252619) (lf 127005875314855))) (node (node (lf 13355786375) (lf 1098981675319574692) (lf 66527500755017) (lf 15435874339)) (node (lf 99516071190661) (lf 106115691372703) (lf 2040053) (lf 126458199326806)) (node (lf 990895282651824268) (lf 8560262142083443769480) (lf 3178789) (lf 990895282651824268)) (node (lf 8560081976655523119240) (lf 14564384921) (lf 86871082516496) (lf 8560081976655523119240))) (node (node (lf 40134926082057) (lf 9076653868811560468630) (lf 15638012073) (lf 100067638165556)) (node (lf 47830433718279) (lf 106115624304816) (lf 16577781975) (lf 47830433718279)) (node (lf 35736342700049) (lf 14832771277) (lf 3522869) (lf 35736342700049)) (node (lf 15906250925) (lf 137453719216282) (lf 10200834072) (lf 15906250925))) (node (node (lf 25840603766799) (lf 68723570810925) (lf 15906480301) (lf 15772074038)) (node (lf 118209782145171) (lf 13758931077) (lf 2072701) (lf 118209782145171)) (node (lf 11611185285) (lf 14027448521) (lf 3244363) (lf 11611185285)) (node (lf 1450033) (lf 121510330736797) (lf 98966515908636) (lf 1450033)))) (node (node (node (lf 13221568645) (lf 12550840499) (lf 1612349146718330918) (lf 10604077086)) (node (lf 46731190542357) (lf 9298023808193998979228) (lf 2023669) (lf 117661166649416)) (node (lf 32437673631771) (lf 12101532530700077023300) (lf 3293443) (lf 32437673631771)) (node (lf 127005875298439) (lf 1098997070629994644) (lf 3473785) (lf 127005875298439))) (node (node (lf 11208417415) (lf 1098981675319459988) (lf 1908967) (lf 98967321215016)) (node (lf 117110136283269) (lf 12953575583) (lf 16980549845) (lf 138552827412566)) (node (lf 855771350710796430) (lf 1679555) (lf 3375401) (lf 855771350710796430)) (node (lf 876591) (lf 16711885013) (lf 100065222246416) (lf 876591))) (node (node (lf 92919001325701) (lf 16845873339) (lf 1958123) (lf 116560312827956)) (node (lf 47832447049751) (lf 1630403) (lf 25233924200) (lf 47832447049751)) (node (lf 29140078370853) (lf 13758931085) (lf 3506487) (lf 29140078370853)) (node (lf 12684992653) (lf 68725718556701) (lf 105563317338136) (lf 12684992653))) (node (node (lf 927837191354310790) (lf 139101174472891) (lf 16040911023) (lf 109964048269376)) (node (lf 118209782145159) (lf 56630151028807) (lf 1139548161054703836) (lf 118209782145159)) (node (lf 30239724216359) (lf 14027432137) (lf 3178833) (lf 30239724216359)) (node (lf 35737416572945) (lf 52232641437727) (lf 109961632350236) (lf 35737416572945))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x93612684ab04a9 0x8d611a84a5047d 0x5ce05e81730522 0x8d211fc21d04a1) (w 0x72a12ac0bd02da 0x1412369c2b3057a 0x8aa282c5070942 0x134c1d24507814a)) (q (w 0x15662d785588dab 0x1b6612286d78a52 0x1b7605286db8212 0x10622d4c5ab0b51) (w 0x422209c4130946 0x11a427f441981b2 0x1b8606f82448dbf 0x1b8e25f84eb09fd))) (q (q (w 0xe9a372c4d30751 0x27411546e7860a 0x4a2375c2710dd3 0x1ad2112c2250446) (w 0xaec0e546ed88d2 0x16ac29942b18562 0x14ce27585028577 0x139e274849f09cd)) (q (w 0x154a274c3c10c91 0x15642a745538b3a 0x942377c2430b3b 0x1602378c4d5058e) (w 0x11a420746f38b56 0x1bde27585008deb 0xeae269830b0755 0xb3c2b385530461)))) (q (q (q (w 0x159e22a84e68aa7 0x138237cc20b0395 0xbac1cd46fb8992 0x1bfe10b82da8dfb) (w 0x15e2380c4690a09 0x70419d854d0b0a 0x1c1626684e28e07 0x8d2383c21705a5)) (q (w 0x120c24b470982ce 0x1bbe377822c8e17 0x1c362a885ab0b35 0x140a387c4d504a1) (w 0x72a14ac2950982 0x16ac2a8471183a6 0x1a6634c800c8e27 0xfe61fc846f0a09))) (q (q (w 0x72a38ac5870aa9 0x161c2c142c18582 0x16262d785888b07 0x100a047c08f027d) (w 0x11a424b413f87e2 0x1c5e26a82528b5f 0x138a2a6c54d0381 0xfd414a47198992)) (q (w 0x1c6e10b82d8852b 0x1c76238820f0939 0x94a30ac6150019 0x85c0dd471f89b6) (w 0xa3c16d472188ae 0x1c96178839e8e47 0x12ca272c4b709c9 0xf0c39244f589ea))))) (q (q (q (q (w 0x13ac28447278972 0x15242cb85188e53 0xa4c0e5472b8002 0x12e427042838506) (w 0x16042d5856e8e5b 0x1d603a80848adf 0x21614282970395 0x72a142c5230a41)) (q (w 0x8fc2ed45218446 0x10a426584e08a47 0x1cbe15782d48b03 0xb5a2c0c4b70b01) (w 0x11cc1a6473184d2 0xb7c24d849706d2 0x126c0eb84948e67 0x1cde25b84e08e6b))) (q (q (w 0x126a39cc4f30395 0x161c2b9473b86d2 0x14c629285308ae7 0xb6c16c828b0561) (w 0x1cfe04f85f68e7b 0x23a0c4bb09c1 0x103a28cc51b0a32 0x79c169451b896e)) (q (w 0x87411b474383da 0x151629285448e8b 0x8b22b0c5250ac1 0x14942ab4747814a) (w 0x155e39581c08a4b 0xc8a2a4c5490381 0x15dc19d472b80ae 0x1d2613d81ca8aef)))) (q (q (q (w 0x1d2e14882810395 0x1d36278812307ad 0x14aa3a7c4690821 0x17fa2a8c5510b56) (w 0x76411c45ab813e 0x15c62ca85708ea3 0x16ea39fc0a50e7d 0x9223a9c05700a6)) (q (w 0x1bcc295475581a2 0x15062ca85408eaf 0xae428547598a5a 0x1ce623187388eb7) (w 0x17223aec1590e8d 0xa9c124475f80a2 0x1d8e275850a8ec3 0xc823b2c5510459))) (q (q (w 0x1d9e1d0832185c6 0x8aa3b4c2f90829 0x21a38ac52f0e2a 0xbc41cc476b842a) (w 0x1dbe02281128edb 0x1d223b8c1ef0105 0x5e411d4749850e 0xa6c0e2829e8ee7)) (q (w 0x126c1ac84968537 0xd660f7807e853f 0x6ba3bac759021d 0xf242b3477780ae) (w 0x1dee22584e08ef3 0x112c3a0477d899e 0x12dc3be4741899e 0x1c161da87048efb)))))) (q (q (q (q (q (w 0x138a3bfc20905b1 0x13823c0c4b9077e 0x10c2222c4cb088a 0x15bc1934783881a) (w 0x1e1625d87048adf 0x14323c3c0f70d31 0x1e2e26d87898572 0x72a3c6c0d30c31)) (q (w 0x4aa13ec27d0516 0x4de099813707ca 0x138a3c7c21305b5 0x10342174791896e) (w 0x1e561ea81288f27 0x139a3cbc035022d 0x1e6e1e687998896 0xb6416d82b504f9))) (q (q (w 0x72c13e872e8f3b 0x1cbe3ce82130412 0x1e3a3cec2090e91 0xdf4205478f850e) (w 0x16542c6437d87e2 0x16561bc84088b1b 0x9440f380ed0345 0x6c08a479f849e)) (q (w 0x79c16c47a1822e 0xad410981ca8f47 0x1e9616a82db055e 0x126a3d3c4b70889) (w 0x72a3d4c385089a 0x48413347ab855e 0x135415c824e8243 0x1364046823e8f5b)))) (q (q (q (w 0x10f421c86a08f5f 0x92c01f81a08f63 0x11a428047b383da 0x1ede1db81168f6b) (w 0x1ee6356838b0d6d 0x1c423ddc43f092d 0xdc218471183d2 0x1efe00f84148f7b)) (q (w 0x1f0625184b1046d 0x1f0e25184b10475 0xb52142c2850001 0xad43a447c58542) (w 0x1dca3e3c2db05b2 0x1ec0a24773898a 0xb0616282c08f93 0x142c3e5c1f1049d))) (q (q (w 0x1f3626a84eb058a 0x87411f81ed04a5 0x1f4623584988f9f 0x12ca3a8c7510475) (w 0x2dc3b947d384be 0x1f5e160823e8fab 0x1f5a3ecc3890115 0x135411f47d789aa)) (q (w 0x1f3414147db8572 0x1ce428547cd843a 0xe1422383368fbb 0xd401d80828fbf) (w 0x1f8615882d88107 0x1ce23f1c3ed0739 0x9fc0e547e583d6 0x72414e47e7851a))))) (q (q (q (q (w 0x103421647e98386 0x1fb600f839e8fd7 0x1f7a3f7c4b70e09 0x120c39c430d861a) (w 0x1bc23efc5110a1a 0x1e92074c21d01d2 0x105a3cec7c70f3a 0xb0c28647c7895a)) (q (w 0x14423f8c7390396 0xd62287c50f094e 0xb7c18a43598076 0xc4e16f8312862b) (w 0xbea188c2df0621 0xecc37342fb85ba 0x1b9e25d87448a23 0x63222cc45908cd))) (q (q (w 0x5640b1418d82b6 0x5960ac816482c7 0x1da2233c0fb0755 0x71c39947698986) (w 0x147e28f8000838f 0x702000c51d0001 0x152c0e0451d8a8e 0x151e2ba833a8383)) (q (w 0xcea2a5c5790675 0x15f41a9433b8af6 0x14be2c3852e86a7 0x147229ac5870a69) (w 0x16942a3451d8b4a 0x15d62d385908a8f 0x15aa29cc5970a71 0x164c000456b8b2e)))) (q (q (q (w 0x7062c981c08003 0x152a28fc5850a3d 0xd0c006454b8b0a 0xb7616e800c8687) (w 0x322bcc62f0019 0xb7c006457b8d2e 0xb86170800c85bf 0x3219fc33f0019)) (q (w 0x191400643498692 0x1616347800c8afb 0x322c3c6910019 0x1a6c00645918cfa) (w 0x165e349800c8b27 0x322d2c66b0019 0x178400645a78d2a 0x18be32d800c8bc3))) (q (q (w 0x322e1c5c30019 0x2c1a6400d8bfa 0x16002834c8017 0xc32004c0090699) (w 0x9cc304405d80ba 0x2c34c430d84e2 0xd3636580050012 0x11341c282f30671)) (q (w 0x3b407282dc8bfb 0x196e15386e08c8b 0x10c60cb84d90861 0x19ae23583810929) (w 0x8ea33ec70d0455 0x1c3a347c16f0442 0xc0433146918582 0x11ec24b46938cba))))))) (q (q (q (q (q (q (w 0xff42a546958892 0x5b411d43fd87fe 0x152e1bc840287ff 0x10bc23681930e71) (w 0x134423d86950a16 0x1f9234bc44f081a 0x1434287869b83aa 0xafc16c870d85aa)) (q (w 0x8443d5470f89a6 0x81e16d82d5040e 0xe52108c08304a5 0x8aa399c10f0eae) (w 0x61c2ab47578e26 0x13ac28641878302 0x1eae06585188aaf 0x48204dc09b021d))) (q (q (w 0x11e428447e5843e 0x56c0ac81aa8fe7 0x32e06582448357 0x18423fac4d30aad) (w 0x422308c2b9057e 0x91204bc0970192 0x34436d47f78ab2 0x2400585908db7)) (q (w 0x60c12347f9800a 0x1ff615f82d68ff7 0x9123d5c0d50f55 0x7042b147ff81a2) (w 0x1a620e0c259055a 0x1e1a07dc0f501f6 0x11c437b425981fe 0x151e2a3857e855b)))) (q (q (q (w 0x155a2b1c21d0471 0x11ec394457f858e 0xb4c14387de8f0f 0x5640d648018572) (w 0xbc210480382b6 0x14c42d1402f805a 0x201e26f810d100b 0x6b2404c47b0935)) (q (w 0x11ec287480b80ae 0x203e02b8324901b 0x43a408c02905b9 0x11ec289481380ae) (w 0x205e26d823e902b 0x95a3c1c4d30f05 0x1a243fc481981fa 0x206e06882468ff3))) (q (q (w 0x167a40ec4810e51 0xab22cfc4df0b1a 0xb7a149c4c10526 0x84c16b42ad8016) (w 0x153240fc2bf0fbe 0x10ba0fcc1f903fa 0x20020fec47f033a 0x1c3626a82b90e1a)) (q (w 0x2c00280090b2d 0xc241d648018d76 0x1ecc25685129043 0x11ec3c18821085a) (w 0x1c92289c30909ae 0xcca3c1c4c70162 0x1b4c3ef42eb85d6 0x82436987dc8f67))))) (q (q (q (q (w 0x6140d647dd8426 0x144e22385129043 0x208e2238309066d 0x1fc2412c4ef0a01) (w 0xa4c3fa872903e6 0xa0c23885008527 0x2440848278396 0x163e2b0858e9053)) (q (w 0x1d2c415c2c90fbd 0x1b5c124482d8522 0xa9c06886d7821a 0x20c62978104905f) (w 0x1d660d787590219 0x20ce10982090395 0x20d622f84630a11 0x143a41bc4af0475))) (q (q (w 0xa1c3a486d30912 0x31c17e83ac8913 0xc1418582ac9073 0xcdc00f8330855b) (w 0xc2c07f83a6866f 0xe5e1cb823c8617 0x91241dc0d10c35 0x91a41ec0d1054e)) (q (w 0x152428f87ab0316 0xd9420e418b8a9a 0x3443b0436586ce 0x10b42c0842e86cf) (w 0xc4a3b0c4c90b03 0x4aa213c42706d6 0xeec271412b8122 0xf0c2b343bb899a)))) (q (q (q (w 0xdd61ba84088787 0x4622b3c4b9073d 0x1d8a030c061016e 0x12f436f476389aa) (w 0x1ba420c4ed107f 0x45408b80c5000e 0x11b436947a18f42 0x134423d87dc9087)) (q (w 0x1ef601a87bc908b 0xe7a423c46b0939 0x11d428248498986 0x7c421581a288eb) (w 0x11a437b442b8086 0xb52425c4c10512 0x1932426c78f0da6 0x462427c647086e))) (q (q (w 0x1052428c1150066 0x1dea429c49f0952 0x5d42084855896a 0x1034208485788da) (w 0x1f2e0f987ca90b3 0x68a3b9c0bf0ee5 0x12e4271485b807e 0x1104206858089c7)) (q (w 0x14e42bb45818996 0x217e171839890bb 0xb5428781eb04f9 0x1ce20f5c73d057e) (w 0xb04287850d0f96 0x21862c4841c8e7b 0x68a3ccc3bf0f31 0xfb4282486383ce)))))) (q (q (q (q (q (w 0x219e1c2849c90cb 0x10223bdc4b70ef5 0x21ae1d98869870a 0x1c42436c15b0485) (w 0x21be16d82d504c2 0xe72438c5590b31 0x109a439c399004e 0x2042213c50908aa)) (q (w 0x115611a82390442 0x137a408c4830a1d 0xecc20148758b32 0xe242034877870a) (w 0x2056268881490f3 0x21ee268847b0a11 0x143a43ec4eb107d 0x12f43da487f8902))) (q (q (w 0x2206053822a8f6b 0x452441c4c50d1d 0x7740bd48858782 0x22261db8404910f) (w 0xa52445c3c10809 0x12fc3f1488d89d6 0xfb425f86de911f 0x22461c0840a8dbf)) (q (w 0x138a449c37b0811 0x98428644e3878e 0x13243bd426184ca 0xe9402083a884cb) (w 0x225626684e08ef7 0x1cda44bc2730a0d 0x14c0864899899a 0x1c9626187249137)))) (q (q (q (w 0x137a44ec2790455 0xfd443e489f887a 0xa4e26982929143 0x1b7a451c3ef0739) (w 0xa2437f46df89d6 0x20962348824914b 0xeaa453c1e90931 0xfd409a43ab81de)) (q (w 0x22ae27883d69153 0xcc2183c3070661 0x114c27248ad85e2 0x22be139822889cb) (w 0x126a458c4eb0f69 0x113445648b386ee 0x126a456c30506ee 0x166c26f48b58902))) (q (q (w 0x22e625e86f4916f 0x22ee1f684bf0731 0x22f605d84c70475 0x8ea271c4cf09c5) (w 0x219a45fc21d098a 0x5ea460c46d041e 0x5f421248c383b6 0x13541638256918b)) (q (w 0x140058586918f 0x1f92464c6b10012 0x2dc2c342c38586 0x135c1d447e58156) (w 0x5bc10f82369197 0x1be610086f8919b 0xce41b580370629 0x134421643398662))))) (q (q (q (q (w 0x10ce2688432919f 0x79c0dc48d188f6 0x8ce1418233037a 0x1782218c40d0861) (w 0x17b400280090016 0x1d8e16087628bdb 0x234e012801b0365 0xe9a3b6c4c30ed9)) (q (w 0x10c246ac0f1076e 0x1fec0b144318886 0x152428f853901c2 0x56445740e18a9a) (w 0x1fee22986268a73 0x16c02f868f0af1 0x42440284de915f 0x236622984e091af))) (q (q (w 0x108246dc4510c61 0x202a46ec15b0602 0xffa405c15902b6 0x18ea1ffc4c7017e) (w 0x1d063a088df8a2a 0x1d0431686390f39 0x18e43e687b48e83 0x1d063a0863d09d6)) (q (w 0x1e7605580b70af1 0x1e4a3e6c805021d 0x11ec3d44793833a 0x23861c48088900b) (w 0x18e428a87a50c59 0x238e23786f68f4b 0x18dc0b7846910b1 0x239621a84c1086e)))) (q (q (q (w 0x239e43682a10fe9 0x107a43ac55910e9 0x236a474c55d0b1a 0x1c6246dc43511ba) (w 0x31c08b48eb8982 0x137c4388246822f 0x200a477c15b11db 0x168c08b8545008a)) (q (w 0x23c631384df11de 0x1d043158435089e 0x18aa479c8eb0c76 0x23ac31d874111e2) (w 0x16c3ce811491e3 0x18aa08bc0c7022e 0x23ac31d874111de 0x8ca08bc8f1022e))) (q (q (w 0x18c43e187c100d2 0x18e423488e50822 0x23ac31d816f0982 0x1152034c11711e6) (w 0x1e74207847f0506 0x103402e8469092a 0x10e43188637070a 0x45c0348627087a)) (q (w 0x18ec260863911e6 0x2c2bc405d91d6 0x18ca034c0050012 0x18d41e081178716) (w 0x18d202ec05d076e 0x239c119c24701b2 0xa4c305445582b6 0x42420c80d10c6a)))))))) (q (q (q (q (q (q (q (w 0xa542fa8153013e 0x157c297863909d6 0x18ac02e85d708aa 0xfb420542958e82) (w 0xa5431983bd070a 0x239421e8626852b 0x137c14a86310833 0x175c22a85590b32)) (q (w 0xa563a0862b00ba 0x168c2b087c510d9 0xa243a0862b09be 0x219a22ac2950c5a) (w 0x10440ba81cb0412 0x11a428084ad09de 0x18b414484c10c72 0x10643188435052a))) (q (q (w 0x10d437d429588aa 0x106614a863b0982 0xa5431d84c10df5 0xa54228863a88ab) (w 0x364123445188aa 0x156438282328f8b 0x18c402b81ad0a7e 0x18ac0ac815b08a2)) (q (w 0x1742eb84c10e82 0x1fec20c82950c76 0x17614a863b08aa 0x23ba0d6c3b10e49) (w 0x10e431b423381b2 0xeee25d83ba852b 0x1c6220cc35d05f5 0x175a228c4bb079a)))) (q (q (q (w 0x18ac0ad84510f8a 0x11463c286350e82 0x1bec22088db0c6d 0x12ec228855d0b1a) (w 0x1b4a228c7850c6a 0x109431b4455850e 0x237a25dc47908f6 0x14fe02e863d08a2)) (q (w 0x91c40180c70edd 0x18ac0ad85610a8a 0x122442647058e82 0x122629f862d0c72) (w 0xeb23b7c79d115d 0x2ec08b4785818e 0x131413d88cc822f 0x22be0a8810e8ff7))) (q (q (w 0x1dbe262805b0edd 0x23e00d808f0af1 0x1a3c3e187bf0af1 0x6d40de8035098a) (w 0x18e43fd86f9089e 0x1a3e0b7853f0c5a 0x23bc068808f0c15 0x15e404687410c56)) (q (w 0x23e228863b0036 0x16a4209846509f9 0x43c399852b05c6 0x18c403385b902a2) (w 0x9a41ef808f086e 0x18cc05782370bea 0x6c2bc82210162 0x7b40f7868f0126))))) (q (q (q (q (w 0xd43b781a50bae 0x113c0de81b5008a 0x18e40b787fb0df2 0x18f4228863b0e82) (w 0x18dc29f862d00ba 0xb42033c4c50912 0x168c2a281ab03ee 0x10e429f862d09be)) (q (w 0x114431d84890c6e 0x1443e485b8811f 0x1d2430585451006 0x23c06380d10b46) (w 0x18b431c88ef09be 0x10e43a0862b0a7e 0x114431d84890c6e 0x44a047c0670c4e))) (q (q (w 0x1c1208bc0c7022e 0x18ec24486370872 0xee41d542d188a2 0xf7c1ca831b0c62) (w 0x1e7405986330bea 0x18d416880930176 0x200c2108045022e 0x16642a286f30b12)) (q (w 0x23bc26f85a30b36 0x18ac02e863d02b6 0x19c31384390e82 0x114431d84890c6e) (w 0x7dc23c87a880bb 0x202c0d5841f0c62 0x21b42ae85410b1a 0x1742eb808f0542)))) (q (q (q (w 0x10e43a0862b02b6 0x122431b80670c4e 0x1dfa02ec4510c76 0x21343c787490da6) (w 0x8bc13c85f480cf 0x18a40ac8093016a 0xf14392408f80ba 0x18cc389808f0c62)) (q (w 0x6ae15c871a822f 0x8be25c83c71145 0x23bc21e86ff0c4d 0xb44063888485a3) (w 0x8be316822f0c76 0x18ac3d284e30c75 0x9a413c85f5045e 0x23c08b85390452))) (q (q (w 0x18a4389863302b2 0x133c3c0408f80ba 0x8be46c8626822f 0xb4602e85390c51) (w 0x1a218dc3bd0e49 0xeae31c83f707ce 0x1c4c11680930635 0x18c402e862902b2)) (q (w 0x1ef4188431b8c66 0x85c21781bb08fa 0x189c20681970862 0x10d421b843d0c6e) (w 0x21bc0dc43b9862e 0xb8c1918045026a 0x130c21883a105fa 0x18ec1dc8639032e)))))) (q (q (q (q (q (w 0x10c41b5842e826b 0x110c09a83ab081a 0x23743138637032e 0x15142c485731016) (w 0x137c2d185990b42 0x18b41d1831b0772 0x8a4134809305a2 0x18ec116809d0bea)) (q (w 0x5643898633022e 0x174314808f0bae 0x202c117411789aa 0x18c446e86370996) (w 0x8cc31d84b90e4e 0x91c2ae858d0a82 0x139a09ac15b01b2 0x1a52117c435077e))) (q (q (w 0x18dc10b86971086 0x18e4117863b086e 0x18dc265872c845f 0x189c21e843b0c76) (w 0x102a117c435045e 0x8ce1c283bd07de 0x17d409a822f0c62 0x18ac1168093013a)) (q (w 0x175c168862d022e 0x1743148159011e 0x22ca047c7130c66 0x5a40de41178902) (w 0x5a60b881bc826b 0x10bc1bc81990621 0x11ec422849b119e 0x103428a862d09a2)))) (q (q (q (w 0x10dc21e86370c4e 0x10d41d186390c62 0x11ec178833882e3 0xa543134199886a) (w 0x66424d8217108a 0xe8c31c85150c5a 0x5c41c284350c66 0x137c3198171077a)) (q (w 0x18da0b8c08f0b36 0xf0c31888dd088a 0x18ec25c808f0b16 0x1f120ccc63302e2) (w 0x133c396422f82b6 0x156c319822f0c56 0x10d40b8863b011e 0xf1c273408f8332))) (q (q (w 0x66421a808f0bae 0x23e31981710c76 0x1cda0b8c3cb10d1 0x114c37d4199899e) (w 0x23e1c5808e852b 0x9a42fa83f50a05 0x5641168229014e 0x1012168c05d0c52)) (q (w 0x18cc18dc3c107da 0x175c047863d0716 0x12fc1e087e286d7 0xd742a580088757) (w 0x2b427685791176 0xeac43285030172 0xf0425f863904d2 0xb042ab40ad87da))))) (q (q (q (q (w 0x135429986e303c2 0xd761f684bf0c72 0xeae1c283bd0815 0x18aa1dcc4d90f25) (w 0x153c2ac822f06ba 0xfb429982690452 0xe2c31984bf02b2 0x174314808f0c7a)) (q (w 0x226431a408f86d6 0x462117c44b011e 0x18e4034435d80be 0x3c4123862a80d3) (w 0x23c31a815b018e 0xb4425383a886d7 0x23c31a80ad0c66 0x17431481590452))) (q (q (w 0x90c2ad87130787 0x162425d43c782b6 0xe9c2a782fd0a12 0x18ac26d84eb0786) (w 0x23c31a815b078e 0x1fd431a43c3897a 0xf0e1e182a1011e 0x13b42fa812b1151)) (q (w 0x18cc16880a709de 0x8a40498269015a 0xdac2ad8713045a 0x56425e83c301d6) (w 0x174314808f0c6a 0x2b60478635076e 0x1a2095c02905f5 0x125c24e848506aa)))) (q (q (q (w 0x103c014817b040a 0x13b414b80850822 0x11a441f8701095a 0xfd425e805d0c72) (w 0x11bc1c0849c8053 0x107c18e863085a3 0x11c431b8867084a 0x43c2a981f708f6)) (q (w 0xb04316827102a6 0x11e4377862b0f16 0x56c2ab85090542 0x14bc2a785890c72) (w 0x17d404e822d0aaa 0x18a405685d70052 0x18d4269815900ba 0x1022014c4eb011e))) (q (q (w 0xebc3f1431d8712 0x1d740498633097e 0x23c31a8159045a 0x17431480ad0bae) (w 0x2b438988b6815b 0xa421a822f0c76 0x2b614783f88053 0x237a014c0290c79)) (q (w 0xc4a014c029045e 0x1dec284822f88f6 0xe0403484f10daa 0x21ac034c4090b2a) (w 0x23c31a84d3076e 0x21ac2698068851f 0x1bba034c08f0c6a 0x1e2c286862b0542))))))) (q (q (q (q (q (q (w 0x174314815902b6 0xdae047863509a6 0x104431b8435083d 0x143c0ec847908f6) (w 0x11b4109815b05ae 0x18d426986390f66 0xf0e014862d011e 0xa8415c86ef0c55)) (q (w 0xdac25084ad0786 0x2943ae854f0b12 0x56c03483af0c66 0x18b4047863502b2) (w 0x18a414785d70052 0x2ec3f2402980ba 0x1a61d8876c80bb 0x2092047c21b0ff9))) (q (q (w 0xec44564159897a 0xa3e260882682b7 0x20a21b5c4d50e79 0x1ec442743b18016) (w 0x127c24385088787 0x19f426f43c78942 0x10c61b8832487ef 0x15fa222c0b11105)) (q (w 0x79420f445189aa 0x119606c810a83cb 0x122627584d50965 0x312015c02b0319) (w 0xeb20c6c0070006 0x14dc0b244a789a6 0x39c055811482cb 0x132e1e081188977)))) (q (q (q (w 0x24002800b0b85 0xfcc20344cf8b9a 0xebc45d44e38702 0x140e15f850c89df) (w 0x914121802d01c5 0x135c18483a481c7 0xe0c1bd80048a6f 0x128e25183a08a73)) (q (w 0x34c29fc14d0219 0x61e01481868aa7 0xa12000c0290001 0xa428c42858052) (w 0x147e014851e8a33 0x15222a6c0290a99 0xa428e45498052 0x157601487028a3b))) (q (q (w 0x7020fcc02903f1 0xa43d541c18052 0x62e014818a8af3 0x14ea014c02901c1) (w 0xcea070c1630a3e 0x9f416d433b850a 0x177437085d48aff 0x162e15082b9057e)) (q (w 0x163626d80f70751 0x6d22d4c4690939 0x18022dcc1bb003a 0x175e05285cd813a) (w 0x232c2fac313074d 0x8ac00b80e08c17 0xda411746278452 0x7840eb82d6845f))))) (q (q (q (q (w 0x18ae0bb84128c53 0x934348818f0a41 0x18b613888808a43 0x91219dc2e50675) (w 0x117c2c0463181b2 0x168c292822c8b03 0x18d610b86508c67 0x117422f83850929)) (q (w 0x103c09584108c6f 0x18e6230845d0682 0x18d231dc4d11069 0x21d4370463d887a) (w 0x1a3e21f842e8cfb 0x90a358c38b0d61 0x1bbe0c286e390ea 0xae433b46f98872))) (q (q (w 0x1b0c31a82a10df2 0x61412146fb8c76 0x1c1617d84128e07 0x1b2a31ac4390c69) (w 0x52c08747258896 0x1cb60c287548e4f 0x1ffa39bc2a10ffd 0x1cf626f85a30ac2)) (q (w 0x146c19783bf0c71 0x12dc225849509ce 0x117c37d86cb065f 0xcba37dc46108ba) (w 0xcbe230845d08be 0x6c42a18573064d 0x133c0fb86a500aa 0xd041a583470436)))) (q (q (q (w 0x10440ae840f05c6 0x117424a837108c2 0x150e328863708be 0x17b43a0c14b0219) (w 0x200407e80f10c42 0x93419180c70602 0x61420b867705c6 0x6c40d7815d02fa)) (q (w 0x168429885450ae6 0xd1c1a084df0b46 0x154230845d0696 0x7dc2a1844d0d4a) (w 0x86c26786510df6 0x18d41a0834b068e 0x42a2a1c32f0d96 0x118c2854635814a))) (q (q (w 0x1bec2a1849f08be 0x1bee0c281ae8a87 0x1d56127885b04a1 0x142a2a1c2170a85) (w 0xbf4219475d89a2 0x9c17d443382fa 0x18f431b86a48edb 0x1d823b7c4df086a)) (q (w 0x117c3b786cb0882 0x11062a186c308c2 0x1540d784330649 0x18dc1b886a50c7a) (w 0x133c328843f092a 0x1604365821b042e 0xd1c1a0845f03ee 0x150c361845d0696)))))) (q (q (q (q (q (w 0x16842b985a30a8a 0xfc3cb41af8882 0xd1e1f784068683 0x117423184bf09fd) (w 0x168c2b086308697 0x118c26985088867 0x127c31c444188be 0xd2c230c45f0e52)) (q (w 0xfb423044958c6e 0x14543678637092a 0x18e20d7c1af0d12 0xf240d786cb096e) (w 0x139c0d786cb077e 0x113c0d7c1af0d96 0x1354163850c8793 0x117c150850e88c3))) (q (q (w 0x168c2b08242892b 0x1b0c3778676899f 0x142224ac4950c76 0x117c231849509aa) (w 0x6bc21a83c90ca2 0xeb20d7c1af0e4a 0x110435d43c981fa 0x117422f84968883)) (q (w 0x147c29e445d835e 0x125e0528756892b 0x1d6a01ec03d0625 0x117e22f846309aa) (w 0x7e2012c02502f5 0x151c1b941f98a3e 0x15240c1851886e7 0x33406b82848307)))) (q (q (q (w 0x35e1f6834a819b 0xa16196832b0825 0x1ac2195c5150d9d 0xcbc365832b01ae) (w 0x1b8431040d78d12 0x1262195c2a1057e 0x21d4195432d8712 0x35c22f867705b2)) (q (w 0x110419786cb035e 0x35c21a845c81af 0x38c000852681af 0x38e17383948003) (w 0x51401d81ef0345 0x143a0d7c8c7058e 0x1fe20f7c47b058e 0x16a2195c3e507e6))) (q (q (w 0x1454343432f889a 0x1106005862e8697 0xa2e40f828b0fbd 0x110600280090881) (w 0x176c2e9888d0be1 0x117e06b87d688bb 0x199a231c3850661 0x115416c452790fa)) (q (w 0x72a22ac0d705b6 0x35c12882af056a 0x4400b81b08a7b 0x5e10e87168023) (w 0xcc20d8c8790b89 0xf2e1e58385089a 0x10fc23d840d119d 0x151e26a82568a87))))) (q (q (q (q (w 0xb022c0c0d70ec5 0xf6c2bb42c181ae 0x58411645a987ba 0x84461422d8152) (w 0xae42ab4621882e 0x11ec347455789aa 0x1e2231bc4d1081a 0x614211463989aa)) (q (w 0xfc440e84408c77 0x110606b852707c6 0x149e206843f081d 0x72a31ec0d70da5) (w 0x35c15841cb81ae 0x21606b80848563 0x1d22328c0d70e95 0x35c13e467781ae))) (q (q (w 0x1a2606b871084fb 0x1f9a347c0d70fc1 0x35c14146a581ae 0x1ac606b87f08507) (w 0x12348c0d70d21 0x35c103400581ae 0x2606b8008840f 0xa4a005c0d70015)) (q (w 0x35c3ee429381ae 0xa3e06b828e8d77 0x20b2361c0d70f65 0x35c41946cb81ae) (w 0x19e06b80668d9f 0x1cba369c0d71089 0x35c15646ef81ae 0xdae06b836a855b)))) (q (q (q (w 0x14e20f5c0d703d5 0x35c1d8453981ae 0x15fe06b857e8763 0x1e7a06bc0d70a41) (w 0x148631c82d9095e 0x164a388c0050c5d 0x242d347258016 0x9f2397c0050016)) (q (w 0xae416c82d50402 0x1d2e26a86b08e93 0x82c33b863d05a9 0x1ea222ac4550402) (w 0x120c13e475b8906 0x18f23b0c50f0ffa 0x24388476388da 0x11b420947118016))) (q (q (w 0x1dfe227816b0edf 0x1e0626a82c10fbd 0x15f6002800b0af9 0x17723c4c2c91021) (w 0x24392478f814a 0x55c2da4725800a 0x174c05385da8b6b 0x11e428747938e7e)) (q (w 0x1e760b787448f2f 0x16423cfc5150bbd 0x194438447a58a2a 0x1c5a384c2c50582) (w 0x18f416c4717832a 0x34c0a388d68f53 0x1e76262879c8f57 0x3206bc2c101ad))))))))) (q (q (q (q (q (q (q (q (w 0x1ece002800b0012 0x174c05780bd0bc1 0x1c5e10e87168f7b 0x1354220c4410ccd) (w 0xe1422b849a8f7f 0xae410582d88f8b 0x15f6004857c8f93 0x38600c826f01c1)) (q (w 0xc8a137c2af0395 0xce43e242af85ce 0x9ba191c21708ae 0x113c0dd426f856a) (w 0xad6173833a8377 0x58a19cc379080d 0x27c2f741d183a2 0x12dc14a433b8c0e))) (q (q (w 0x6cc0ea82c08faf 0xaa3eec4d5049e 0x11fc217402b892a 0x12561f2834c88ff) (w 0xb0e0e587390585 0x12623f0c7350e71 0xd434c4485890a 0x17c02d85928fc7)) (q (w 0x2cc328823480b7 0x104401384188fcb 0x12ac11d8027882a 0x76416d44198952) (w 0xfcc00544ab8d1e 0x48c1a6468f87ca 0x1fc641586b08fcf 0x104a24ac3f30929)))) (q (q (q (w 0x173a3fdc46b05da 0xde41a6480382ae 0x207e23684989017 0xdfc24e48258902) (w 0x53415386dc904f 0x20ae236849c9053 0x1d1a3f3c7e70281 0x386052822b01c2)) (q (w 0x20b61f183f10699 0x14ce1fa80850a65 0x1cc2419c47f0395 0x12d414a48358542) (w 0x12d600182fa852b 0x15f2421c4c910a9 0x1544085484587c6 0xb5c09086ce909b))) (q (q (w 0xbcc0bc84148243 0xec41bb849c909f 0x103c27686cf05da 0x56436743778822) (w 0x1d3e25e874e8763 0x1ed40ac84ad06ed 0x1c2a0acc469097a 0x1ed413f86a50d9e)) (q (w 0xdde275843508d2 0x562385c5570cf1 0xe141974159889a 0x1612197c27f0d9e) (w 0x215600580050012 0x7463a381d10a0d 0x160242dc5510461 0x21604282970906))))) (q (q (q (q (w 0xa6214bc43f10b1 0x76420b429984b6 0x8a60af82288b03 0xffa29bc3b30a6d) (w 0x8743ea43ff843a 0x1fee22687fa8fab 0x7f2427c4c5109d 0x10e437d41fd89b2)) (q (w 0xf2626d83c88df7 0x14ca161c6510585 0x127c20c4533897a 0x20a606888288833) (w 0xa2a0f2c18903c9 0x2743d5428b857e 0x119602b84648f57 0x21660ab8053021d))) (q (q (w 0x108237ac44d0de9 0x54c084458f8b1e 0x21b6091814090cb 0x5122d5c5ab0bc5) (w 0xfc4464486f80fa 0x7a40e5487587c6 0x1c761c2871c9103 0xbd4004800b05b9)) (q (w 0x57c01442f985f2 0x220e0ab889a8053 0xbe21fcc08507f1 0x1c5408448858a96) (w 0x226e0c288ec911b 0x11242d748a38872 0x16be06c88a28893 0x1a9a1cbc397082d)))) (q (q (q (w 0x1262451c5cf00a6 0x1752454c47103aa 0x43a06fc0df01b2 0x216e138809d10b6) (w 0xe822c7c58f048d 0x1212012c417004a 0x9fe13f86a50d9e 0x21fa242c0570aa5)) (q (w 0xaf428748ad857e 0xc0406c858e9167 0xf042a5458f830a 0x122e24588b2916f) (w 0x10cc43082a10f2d 0x23406048b38b32 0x11963b284649177 0xfb425f82f90731))) (q (q (w 0x163e21d858e897f 0x1bdc43a848b0d49 0xe2c23484bd10fa 0xa3c14c448b8dbe) (w 0x1264454825b03d2 0x21d41bc84810a1e 0x13ac43e86f707ea 0x1b7c27b848b0dda)) (q (w 0x5620f4c4bd0716 0x1cd41604159865e 0x1f603e8142851f 0xba2026c04d0135) (w 0x56192831f002a 0x197204dc3011165 0x1caa14cc663086e 0x1604012432f8602)))))) (q (q (q (q (q (w 0xba4066856c804b 0x1360a9804d021a 0x6ca066c6931165 0x5b43f282030ee2) (w 0xe92038c06500e2 0x71c0e542038766 0x13c427981fd085a 0x11ec369875d095a)) (q (w 0x136c21f81fd8572 0xba636086750d72 0x1a1c28a87870d99 0x19d435c84db05d2) (w 0x1b043d386c90d82 0xe943bd842685d3 0x16e410782c0884f 0x6a421a824f0c9e))) (q (q (w 0x434212841d02fa 0x168c2cc85310b12 0x1c7436641a988b6 0x10e428a864f06d6) (w 0x12940d484df086a 0x76414285fc8353 0x1b3416084710a02 0x5340d485150a1a)) (q (w 0xbf4063878b0d0e 0x136c3bd857b074a 0x1b9407e861f0b1a 0x18c22b81348353) (w 0x143c1b5842b0416 0x1b341a582b90f5a 0xe940d484af09d6 0x163426d877b0af6)))) (q (q (q (w 0x10dc2cf841c826b 0xe9417e81350d46 0x4d633a84db08b6 0x43405180570055) (w 0x25c1d680c711ae 0xc0c1e4861f029a 0x162420e841f05fa 0x137c2d185990a62)) (q (w 0x19d426d845b037e 0x1f243aa402b886e 0x1e2c257836b0386 0x1a8c01586870572) (w 0x4d41d783b30d5e 0xba420d867509b6 0x1284213402b8d72 0x136c1da871909ce))) (q (q (w 0xac13286c8812f 0x28e1d783a48057 0x1b92015c02b0bd5 0xac09ac0f1076e) (w 0x137a015c6b90cea 0x11f43f541a98f9a 0x60e0bf8182837f 0x91a142c35108b1)) (q (w 0x25405081830af2 0x10b402181a08143 0x7b43d14183885e 0xd2e1f1884085d3) (w 0xc921a8c77b0625 0x14c42b9810d1072 0x140a20ec5a30b42 0x5342db441f89a6))))) (q (q (q (q (w 0x10c12b442582ae 0x11c41468504884f 0xdd61d98374851b 0x2322215c0510e81) (w 0x46222cc8010716 0x1ca2062c0c500de 0x1654002445b89a6 0x1e8407780e7018a)) (q (w 0xf8c1fa83f1076e 0xda40048312818b 0x11f61c0871088e3 0x3161db80c50809) (w 0x2c245c2df0da9 0xedc1bd85390012 0x1022280c3e307e2 0x14040624539876e))) (q (q (w 0x140629c88890726 0xfb443a88930189 0x212c4448501076e 0x63408885f4818b) (w 0xedc18d81bb0892 0x7cc39182e9114a 0x446062820105b2 0x156c0c6c0a70ead)) (q (w 0x18bc44782450b0e 0x31c07385a5001a 0x155c088811510a2 0x9a439188a5076e) (w 0x80416c82a105b6 0x234c1ae4111818a 0xedc10082e90222 0x1a9437f4111818a)))) (q (q (q (w 0xedc2ca80c50222 0x4462698202818b 0x2415682dd0795 0xdf41ba80050016) (w 0x3161db834b018a 0x233a0ddc3e70e99 0xb720f9c487061e 0x1ba2101c0ff01ee)) (q (w 0x10c31b431b84f2 0x9dc114435d8a86 0x5e43e187688453 0xdf616f83a486eb) (w 0x1baa1e5c7f310c1 0x274432852b0e26 0x11260f4866087cf 0x12dc20a88870a35))) (q (q (w 0x2a400045018896 0x10e426f40018132 0x2a618983ac8133 0x1692189c3690625) (w 0xfbc1cd456d8efa 0x167e1f084048af3 0x16e61db80eb074d 0x122610e84c10911)) (q (w 0x18d22f5c3af1091 0x1a6c16a45f580ae 0xe62317c50f05b2 0x1c6225cc4b907de) (w 0xf042bc4635877e 0x193e0f486d08af3 0x1eb20d9c1950365 0x1a4e10e87db007e))))))) (q (q (q (q (q (q (w 0x165a34dc0ed0e2d 0x6fa357c0e501da 0x54c42d41bf861e 0x1b7e0c282468d9b) (w 0x88e29e82230395 0x10241f083eb08e1 0x15c410453d880a 0x135c18783a48dd3)) (q (w 0x1bae02b81a8861f 0x4ca376c3eb1121 0x15e2099c08d0122 0x11cc41340b5816a) (w 0x11ac227849c8af3 0x1237fc3810def 0x6b2156c2ad060a 0x7d403f41ad811a))) (q (q (w 0x7d600180c080ff 0x183a182c37908f9 0x11f615082bf0e5a 0xb5a02ac0550df5) (w 0x994332471784fa 0x17de13e85f68e33 0x211a0fec4d903f9 0x16f21bfc44d06fe)) (q (w 0x1b4c10d866300aa 0x14e202ac71903ee 0xe2c330871d8702 0x1ca623d87ba8e47) (w 0x13c423887850491 0x143c28484990542 0xbf4253472b89a6 0x23b421182fd818e)))) (q (q (q (w 0x198c0c2872b08f2 0x197421e846d0e52 0x162402a87230d86 0x168c2cc85610a8a) (w 0x5c432e843d09be 0x198426987190cae 0x12bc3c540558716 0x15415c80f104a2)) (q (w 0x1561c5866109a6 0xb5c128c35b0b01 0x1c442398381080e 0x128425684f10902) (w 0xae43c086390a1e 0x195c23e82d886b7 0x2642d1856106b6 0x1c6433180550bb6))) (q (q (w 0xd6c10986c286b7 0xd6e1c5866109a6 0x201c0a385f705b5 0xafc32b860f01a2) (w 0x1b0c28781c30572 0x144c32e843d00ae 0x176c1ad86d308f6 0x1c640d384d300aa)) (q (w 0xec202ac38b0cc2 0x6fa104c2090d4a 0x11ac29341bf89ae 0xd461a886d486b7) (w 0xc4203fc36f00fd 0xa641b7c54306ba 0x108e1f083048763 0xf4e18283d310f5))))) (q (q (q (q (w 0xc0e18182ff0569 0xc4e36a877b0625 0xe141e9840109a6 0xe2c211865e87a7) (w 0x1b521e9c3d30cc2 0xe1c204442386d2 0x1606240845a8a27 0x10120dfc43f037d)) (q (w 0x1b0a2fbc40907a6 0x86c19646a589a6 0x2e605c87ec865b 0x7d2391c3eb0e21) (w 0xf8439141f5800e 0x160443a887c8e47 0x145435a81e90d56 0x8c1af82fa8e53))) (q (q (w 0x3b407285868047 0x96c0ea888086bf 0x130c31083608e57 0x274301462188d6) (w 0x14623aec6610bce 0x158a064c0c9019e 0x12cc12f82630f5e 0x131410e840d09b2)) (q (w 0x67442b81ca819f 0x67606784c5081a 0x67410e808d04a5 0x78411e426389b2) (w 0x20cc26281750822 0x1364067819d04c6 0x72a067c21d081a 0x9c236823d0fa6)))) (q (q (q (w 0x13140bc884f0822 0x10b41dc819f05be 0x87420684d9085e 0x215a013c47b019e) (w 0x1da416e419d898a 0x67c16f8179082a 0x1314206842f085a 0x11ec26c8027019e)) (q (w 0x1d443484027887e 0xe2c2f340cf843a 0x103a0cfc5e502f3 0x1af2131c4c305f2) (w 0x10b635983b98716 0x12ce1f083eb0af9 0xd3226cc09d115d 0x21d22b1c3e107d6))) (q (q (w 0x3c4357469187da 0xdd605f83748d5f 0x12e23a8c4f10c71 0x136c40c44b9877e) (w 0xcbe21d832e8ecb 0xe5a374c43b0dd1 0x130c0124397898a 0x1aa421b86c6804b)) (q (w 0x19b421b86728ed3 0x17c405286668ee3 0x1e1623688668ef7 0xd6a3c3c2131055) (w 0xb7c2a142ed85da 0x2c004800506b7 0x1e8e278887a8f43 0x20223d7c3e5080d)))))) (q (q (q (q (q (w 0x79c21747bb8da6 0x79e26884ad0e72 0x1cd41bc83810f41 0x10be21a847b0f46) (w 0xe0417d801f0379 0x11b43bf816b093a 0x10d421783c3041e 0x17fc21b8604885f)) (q (w 0x1e861c084068eff 0x1f0e354843d0ca9 0x1f2635684390c91 0x136c00380f70151) (w 0x1a041c58682800f 0x11a43e387b48153 0xe0c42a47cd897a 0x7a4304438386f6))) (q (q (w 0x1ad41c586be8fa7 0x1fb61e083b70fd7 0x15523f9c3810e49 0x14c2e848199062) (w 0x209e1f784049043 0x48e09183e507ad 0x1faa1ebc3e10755 0x1fb402d84450976)) (q (w 0x1d0e3f48742888b 0x85c34a87630d2d 0x1a5e278850c8d2b 0xe2c35a84450995) (w 0x1844288592888b 0x1ba030c3c50f06 0x111408c8851063a 0xc7629b86be80df)))) (q (q (q (w 0x1c921e2c3850f85 0xf141eb83bd060e 0x1ad426182f105da 0x1b1c3e184350716) (w 0x1b1c18e86550872 0xbb632a87c30872 0x39e07780e70b25 0x2e4073806f0d7d)) (q (w 0x2ec08a811900c2 0x60a030c3c1098e 0x128441b406f887e 0x46425d805a8173) (w 0x18435a838b0d7e 0x1ad41c586bf076e 0xe3c15a40ef80c2 0x16c3db4119871a))) (q (q (w 0x3bc05b80ab01ce 0x18435a838b0d7e 0x39e08c839480b7 0x1fca077c21d0e3d) (w 0x1b1c20485950f46 0x1a341538249030a 0xe2c35f83b70caa 0x137c2d1856100ce)) (q (w 0x3ac07886250cf6 0x1afc02d82ed018e 0x1b9403086b50716 0x1ad41c586bf076e) (w 0xeec368405b80c2 0x1ad41c586bf00b6 0x1454332405b80c2 0x3ae0a5860e80c3))))) (q (q (q (q (w 0x1d5208cc4dd0e31 0xb8c19741838f96 0xad621e880e8493 0x1efa176c43f03f9) (w 0xbc608c86650a2a 0x52183c02303c5 0x18c0b440158ad6 0x197c43f872280c7)) (q (w 0xae40d5863f00aa 0xc1420382f10cb2 0x5a617886590ea2 0xbc612388390841) (w 0x17da152c2a50a39 0xedc2fb431d8782 0xc7432f838b0cc2 0x18608c8060863b))) (q (q (w 0x199c22484d30881 0x692030c65900c2 0x6d40de83bb806a 0xf16107844f02d6) (w 0x46433282990199 0x33633181690cae 0x3aa027c04f064d 0x13c4029841d083e)) (q (w 0xdc41c483050b7a 0x1a92075c4d300c2 0x17da193c0610f0e 0x10cc26f441f875e) (w 0x126c28784350542 0xf4c39184810d76 0x195c08c866500c2 0x11cc3d4442182d2)))) (q (q (q (w 0x11ec18287110932 0xeac06686d30f46 0x1994210833909be 0x18420f86610232) (w 0x4641d88664860b 0x108419c83050756 0xa62182c41f0cc2 0xa6608c86650756)) (q (w 0xa6426f83ab0199 0x18fa14cc1190cca 0x3342b087c508fa 0x1cd421a84df0b46) (w 0x1204287863d0426 0x198c14c83d30e46 0x107c330830509a2 0x195c08c866500c2))) (q (q (w 0x113c19340cd82d2 0x18fc1c5866107a6 0x334030865f00aa 0x10d4460842e82d3) (w 0xe2c33080610d4a 0xa6608c86650cbe 0x21dc32e80eb080d 0x18fc14c84df02d2)) (q (w 0x197c1c580550cc2 0x4643328061019a 0x15418e85da80ab 0x14c0a5880680ab) (w 0xf61b6803c80c3 0x102c45b83811001 0xfac2ca8800819b 0x1cac24c40cd819a)))))))) (q (q (q (q (q (q (q (w 0x200424083790a1e 0x11a43da83e307e2 0x152075c4eb107e 0x29c44e411980ce) (w 0x21b42718800814f 0x8b428c4169915a 0xaac06d80dd0a92 0x180c0b4861b0552)) (q (w 0x91c0538229018e 0x168c2b085250e06 0x15435c8099030a 0x203435b406780ce) (w 0x1034037406780ce 0x1ada037c4d108f6 0xa8415e806f0df2 0x19e12081a700ce))) (q (q (w 0x1c6c15e83c50c79 0x904033864b0d2a 0x6a40a5861a80cf 0x172427980510a06) (w 0xfda028c21b0d9e 0x29402882d704d2 0x1adc21c85210bce 0x135417680550c96)) (q (w 0x19c438682b90356 0x10e41fb406780ce 0x128c1c0862081b7 0xfbc19c82f91002) (w 0x36a06ec0930eba 0x179c06e80510e62 0x15435b85210872 0x1c3426a82ed0ea2)))) (q (q (q (w 0x7ac30d40518c96 0x19c418d881b0c06 0x1d7c37d40dd8bce 0x3320b4c1f70436) (w 0x19c35583c10b3e 0x3ac35f85150d06 0x6ae33b8054819b 0x14940b480dd05ae)) (q (w 0x168c0c285610a8a 0x192c02880990ce2 0x1adc2f380670d56 0x10dc1fb4051901a) (w 0x9f41eb875d0d3e 0x1bfc16b880104d2 0x14422a821700aa 0x19c35584830902))) (q (q (w 0x146287880d0d6e 0x1adc39688710131 0x19e338864b00de 0xe2421b80610b91) (w 0x230435b849d0d3e 0x3440338695089e 0x19c430d86cf08da 0xae415f82b30c7a)) (q (w 0x179c02882a1057a 0x1afc28a8683019a 0x111c3dd405181d6 0xe141914067870a) (w 0x3761448054819b 0x3ae206843f0339 0x1520b4c3af0b3d 0xa141ca4027804e))))) (q (q (q (q (w 0x12942508120845b 0xc6c2a884d88243 0xed41c5869e850b 0x1de434e84c90f22) (w 0xfac37e42898f32 0x85c22b80628533 0x9343a1822280c7 0x88e13784db102e)) (q (w 0xaae2238309066d 0x1e2c28784af0305 0x18c15ec4db0572 0x18e1c283b30556) (w 0xaae02a873f0b99 0x15e2176c38b0f19 0x19c18a43058426 0x7419e8385066a))) (q (q (w 0x11343fd82ef0006 0x10ac2e3400380c6 0xe2c17686490c32 0xbb61f583aa80c7) (w 0xae43a8887f0009 0xc26052863285df 0x1802001c00305dd 0x1162177c6030716)) (q (w 0xc5615c875110fe 0x1ae081851300d5 0xccc03585210bd9 0x19c16e82df019a) (w 0x1d4443f80090016 0xef41c284d50572 0x336386805480d7 0x93601a80330499)))) (q (q (q (w 0x1ae001806b0629 0x3dc10182df0661 0xecc1d4820381fe 0x1ac1c2844d09b6) (w 0x80c111406b8006 0x155c22b8749060a 0xaf2101c3b3070a 0x88c1098579088e)) (q (w 0x1fea111c5570dde 0xaf6226830502f6 0xcfa101c2030445 0x80e10180ff01ee) (w 0x1ee2111c3bd0531 0x236046822300ce 0x19c3dc83bd05d5 0x23419f80410066))) (q (q (w 0x10ac2e4408d870a 0x18e031861b0c96 0x142044c21b0111 0x168426f87c90716) (w 0x18e20d80630a5e 0xcc0cf80890e42 0x3b407c803f0072 0xdfa019c0c7070a)) (q (w 0x1bda01cc0630436 0x3cc0cf8039042e 0x234019833f01ca 0xce17680c7070a) (w 0xe622b830501ad 0xcc01c87db0579 0xe001806b0406 0x2152019c3eb0f41)))))) (q (q (q (q (q (w 0xae401cc75110fe 0xe201fc0030066 0xe600182b909c6 0x9e43c0842f07ed) (w 0x16ac06685570d52 0xfc34e80390bfe 0xedc1d440398006 0x1a7c26d803901e2)) (q (w 0xc01f869d0716 0xe602d85f08007 0xb4c38386d310c5 0x7a4028403f8f5a) (w 0x1ae3cd85e480c7 0x23611580950c4d 0xf7c04f81530e65 0xfcc1f28004812b))) (q (q (w 0x884058823c81af 0x80e3a6861281f3 0x914121802d0001 0x88e243850e8003) (w 0x1ee03d82c90285 0x14fa0a1c0d91075 0x53436b429981a2 0xb2615386da857b)) (q (w 0x11940b083910051 0x91c0bf85490142 0xc6a014c0d90ab2 0x2232050c09d109a) (w 0x186413c8161828e 0x5fe11382ab0c02 0xea2014c2290051 0x54c2da40f581ea)))) (q (q (q (w 0xa8e15182a48453 0x7420ebc1d70c55 0xf0a0e8c51f0a76 0xe7a0fec43503fa) (w 0x34c03042a58942 0x101c18084308557 0x22b440684b30c9a 0x15cc155860d057e)) (q (w 0xebc32584df0b42 0x1d4c2dd82650ca6 0xaae1c984e90bb2 0x18dc03781ed1019) (w 0x1eea037c3c303fa 0x191c1558389087e 0x7f6132865300de 0xae443f84b3080d))) (q (q (w 0x193418088b30c82 0x137c155838903fa 0x13a432585d900de 0x191c1328653075e) (w 0x12cc202406f8726 0x1820fec40906f2 0x1bc0fe42ab81a2 0x15405281a880df)) (q (w 0x52c15586410e1a 0x1a94217864700a6 0x194c324838b0c96 0x15f20fec06f04ca) (w 0x18a425084ad04a2 0xae43c5887f05ae 0x21e435282130ea2 0x1bc324838b0c96))))) (q (q (q (q (w 0x158439b82d884a3 0x94432084df0b46 0x10bc10981fd0b76 0x19241c5864b0d4a) (w 0x7f603782650ca6 0x192c0fe870f0c19 0x7f603786490716 0xe042be87a30625)) (q (w 0x17641db85390b2a 0xe2c32584d303fa 0x1022037c06f0c92 0x21ac32541fd877a) (w 0xe140fe86490716 0xe0409f406f80de 0x21f41f88844827f 0x1bc32141fd8b02))) (q (q (w 0x7f4325406f8a2a 0x194c037865503d2 0x229c285406f84ca 0x2cc02a41fd8906) (w 0x9461a283508167 0x30a110c22100a9 0x30e1f780d70d1e 0x1a5a175c4a10f8d)) (q (w 0x108c29c42ed858e 0xa4614880548627 0x1520b3c16700a9 0x8ec02a4237846e) (w 0x5ce0b980548477 0x15211fc23f00a9 0x9ec02a42398472 0xa1e143805484f7)))) (q (q (q (w 0x15205dc0bb00a9 0x8d402a423d847a 0x95612a8054846b 0x152060c2270181) (w 0x2f402a4315898a 0x2be0578054817b 0x152055c0ab00a9 0x2dc02a40b18162)) (q (w 0x2fe05f8054816f 0x15218ec4c100a9 0x5b402a4323898e 0x87610e805482db) (w 0x15214ec2270539 0xa0402a421f843e 0x5be0b780548503 0x5ea0bac17500a9))) (q (q (w 0x89c14d417b844e 0xc9e3a280548537 0x152198c6e700a9 0x3a402a43338ca2) (w 0xa0e141805481d3 0x15219ac45f00a9 0x1f0402a43378f9e 0xd1611387e8867b)) (q (w 0x152149c29300a9 0x17402a436d8d96 0xdfe45e805480bb 0x1521c8c8bf00a9) (w 0x1f5402a43ab87fe 0x5e00b80548763 0x1521e1c2270f25 0xb0c02a43c58f7a))))))) (q (q (q (q (q (q (w 0xf4e3ce80548587 0x1521ebc70900a9 0x106402a43ff8fca 0xe5e1cb80548817) (w 0x152012c2270049 0xdd402a407180e2 0x1066113850086eb 0x15220fc2271175)) (q (w 0x1a4c02a44218d36 0x10ce24480548863 0x15221cc2270ef5 0x67402a40cf819e) (w 0x7d611381f4833b 0x152220c77300a9 0x16c02a40ef81de 0x2e605c805480b7))) (q (q (w 0x15201cc03900a9 0x3ac02a40f981f2 0x30e11380c280ab 0x1af2009c0130e8d) (w 0x1e9c35640eb80a2 0xedc12842278d66 0x57e0af8230888b 0x104a224c05309b1)) (q (w 0xd56235849d06aa 0xa0610f82810479 0x21e222ac8130d4d 0x6b4288445f87ca) (w 0x1a41f583e10016 0x1416f8110835b 0xfac0d6815b0012 0xea2034c06907c2)))) (q (q (q (w 0x17f4179801d10a6 0x1e6c359401d8766 0x56e05b82348223 0x6b626984f10a11) (w 0x13bc1f6834b1109 0xf843fc43ed875e 0x614267446587d6 0xa843cb863a88fb)) (q (w 0x11f62cc847d0b12 0x121e15c862f0c71 0x122629285ad09f9 0x1af2251c79b0d79) (w 0xec435744a584ca 0x12ee31e850e8967 0x1af2260c0510949 0x9e433d44c583d2))) (q (q (w 0x80c2fd44c78bf2 0x36444642038ff2 0x10602084268997 0x109e23681750825) (w 0x8ea267c3bd10d1 0x18dc36240b18162 0x8f226cc17d030a 0x29442c44dd82ea)) (q (w 0x6052800089d3 0x217227ec1750f01 0x640b1838d05ca 0x1bcc0528309072a) (w 0xb412240198b36 0xab436a402d8486 0xab631984de82c7 0x1a72031c0c500c5))))) (q (q (q (q (w 0x9fc16d40c58b1e 0x8261bc84690412 0x9fe1d7834b097d 0xb961a687a70e5d) (w 0x89c088858f033d 0x92088c38b0d3a 0x20fc25684ed05f2 0x1a4408884690e02)) (q (w 0x564252806f0716 0xa5435e40258412 0x1fd2012c1e9004a 0x824416828d0c7a) (w 0x9601287ef004a 0x8ac2eb83c30bc9 0x11bc056850504d2 0x137c2d1852507e2))) (q (q (w 0x2322056c02506ee 0xb8c3e641118696 0xb6a0acc3d9072a 0x56428284070926) (w 0x2943a3826902ba 0x1bcc2d185250a0e 0x941bb84df0b36 0x5641a585ec82b3)) (q (w 0x82405681110412 0x142031c02500c6 0x9403181e904fe 0x37445840258412) (w 0xc0431d4025804a 0x2b615486e080c7 0x87426a83d7049d 0x15dc1b9801481bb)))) (q (q (q (w 0x10dc26785e2802b 0x5661e9806e8223 0x19c20cfc2b90f3d 0x1ba2104c66f0716) (w 0x1ba113c0570eea 0x294446416f82de 0x6f60de806e84ff 0xa3605582210475)) (q (w 0x8e2133c21f04cd 0x1ba11cc4a1095e 0x114c037429589ca 0x6e60dc806e85f3) (w 0x1cea1b9c71b00dd 0x150c23d836f0da6 0x3c419a4377887e 0x78e10981e28787))) (q (q (w 0xc4a1e9c63d05ad 0x63c1994313876e 0x17ba229c21d049e 0xc8c31a44938a2a) (w 0x179c1c585e50926 0x8fc228803901fa 0x148a01cc4d5058e 0x68c129445189aa)) (q (w 0x135410e8451058a 0xcc40e9821088a3 0x67c14880730bde 0x67e26a821d0582) (w 0x20e03982150105 0x21fc1c480750011 0x1ce40e58267024a 0xec0cd83330106)))))) (q (q (q (q (q (w 0x11440cf8257006a 0xee2e984d5043a 0x179203ac3ef10f1 0x3fc2f380750716) (w 0x53c2d9803b0ba6 0xe42ea814908ba 0x1cc0998136824b 0xdaa099c1c50522)) (q (w 0x4941e28133043a 0x5242e9845d0076 0xe42ea814f0b66 0x178404882668077) (w 0x4cc12a82390396 0x37411f8453031e 0x174c26a83c507ae 0x8340b381b28123))) (q (q (w 0x65402c824f0582 0x53c2d9803b0122 0x87401c85d50292 0x3c43db403989aa) (w 0x18041c586030077 0xe2c01d861a80b3 0xffc02c81490c32 0x8740e1816706fe)) (q (w 0xec430a403b80ca 0x394210814900b3 0xe4074803b066a 0x1c603882ee8123) (w 0xd0c10c835911c1 0xeac038406580ca 0x93c072809100ca 0xec16083c3066a)))) (q (q (q (w 0x108407484d5043a 0x114c177403b8072 0x44c3ee80f10496 0x5b41d5805f02b6) (w 0x17e26a821d016e 0x1962e1814f0c29 0x33c1eb832305dd 0x4541db84d5047e)) (q (w 0x17c03280e50156 0x16da02fc42101d2 0xec02f81550292 0x186201dc03901d2) (w 0xf0430d805f8716 0x68c021834111aa 0x3a426a8337002e 0x3b4072805880cb))) (q (q (w 0xe4074814900ca 0x2d41af40598076 0x394076800d0c8a 0x1c6259803880cb) (w 0x1c41c583b100c9 0xbba032c03900b2 0x44c05980bb11aa 0x5c0d180350086)) (q (w 0xec02c8065066e 0x8fa00bc4d50072 0x53426a85f3058e 0x143a01cc01702a6) (w 0x94c0d182c503e2 0x1daa01dc21d09aa 0xfcc004837b00f2 0xb0443c807307ca))))) (q (q (q (q (w 0x20c39c850c8087 0xec02182570336 0x135410e81af084a 0x185201dc039002e) (w 0xf5c0ca8173015e 0x8fc3788253066a 0x135410e80390076 0xc9a01cc017029a)) (q (w 0xb0c0b3850d0942 0x874229824f031e 0x143a01dc2c709aa 0xb1c26a821d0306) (w 0x1d402f403b8076 0x21fc06b40438c36 0x2f409982c110f2 0x10c07b80ff0c2a))) (q (q (w 0x53401c803b084a 0x4a403e403b802e 0xbbc1f583e10f66 0x1e5403d4043838a) (w 0x10c3a540598392 0x3cc43c82c700b2 0xec11485f301fa 0x5c0a681530072)) (q (w 0xe1c1c14017804e 0x188c0a685ee8073 0x181c0a985ee8077 0x1663eb806e8087) (w 0x17e1da83bf0411 0x16fa032c3770ee1 0x1eac03085f900ea 0x194338866d01a6)))) (q (q (q (w 0x8241e085dd077a 0x222a02fc05f0cf2 0x113c45c406187c2 0x1d625e86f480e3) (w 0x1e62ab80250b49 0x7a42c9407b8b26 0x20e038841880fb 0x13ba03ac07510a9)) (q (w 0x1f42cb859305ba 0x24622b806e80fb 0xd2416e82e100e9 0x1d61a1833f0b26) (w 0xb8421e807100dd 0x14cc006407185ba 0x178405288d702a6 0xdf40638483076e))) (q (q (w 0xb7c26984a708b6 0xd0c19f834908b2 0x1d4038807d0b0e 0x1c62c980790b22) (w 0xb8403880830699 0xcfc2c9834905ba 0xc8c07c40718686 0x1e626a82ec80eb)) (q (w 0x942041c3890111 0x134c222408989a6 0x2be26987f08157 0x1ba00ec44d0039) (w 0x83c03740b38416 0x2ee0b3806e816f 0x1ba05ec20100dd 0x113c03740cf842e)))))))))) (q (q (q (q (q (w 0x376221806e81af 0x1ba072c21900dd 0x64403740e9840a 0x3c60c9806e81db) (w 0x1ba079c19700dd 0x65403740f782d6 0x3f60da806e81f3 0x682037c1b700dd)) (q (w 0x69c0bd4113834e 0x4961538242822b 0x61409282930c29 0xcfc1a1834908b2) (w 0x164426f85a30ac2 0x149c2d380d700f6 0x10d4225869900fa 0xb8416e8469081e))) (q (q (w 0x1ee0388593063a 0xb8403d84330b49 0x1642038c59300e2 0x17d44038017019a) (w 0x31c35785e100ae 0x161c26f85a30a62 0xb7c25385850d32 0x113406b844b0746)) (q (w 0x404253407b886a 0x122c03d83b705be 0x1f628a807080f7 0x32066c44b0d32) (w 0x161c03880a703d6 0x1ec06685910232 0x10d426f85a30a4a 0xe6203dc44b0d32)))) (q (q (q (w 0x17ac1d780c10186 0xebc24540c38986 0x704371407b80f6 0xc542c388970a0e) (w 0x73c0f284150986 0x61437486fb02ba 0x15c16e82e10af6 0x16242d185250a8a)) (q (w 0x33603884df0b32 0x178406683c90b49 0x16e430a807b05be 0x118a066c61505be) (w 0x3342c281258766 0xb7c16e835b0b4e 0x5bc20a40cd80f6 0xac40904129862a))) (q (q (w 0x164420a841308da 0x9e4139815d001a 0x2941fb82ad04d2 0x16e42f080c30b0e) (w 0xb7417080cd0252 0x1ec1a182df00e2 0x150c2d340c38c2a 0x4942c28437019b)) (q (w 0x30c03d82df05ba 0x30c44c86988187 0xedc08040c380f6 0x134c3c084a7074a) (w 0x48628a86988203 0x1ec18a8071112a 0x49408c8590824b 0x4ce0ee8114824b))))) (q (q (q (w 0x4de25b851b082a 0x52609c82df0201 0x98c0ae83090b0d 0xd0c1a4846d0826) (w 0xb7409b86990132 0x494061814905c2 0xedc245412580f6 0x103a092c1250bc2)) (q (w 0x332099c4150266 0x1dba066c2df024a 0xb7c16e810101ee 0x334061813900f6) (w 0x30e3f7869880f7 0x1792066c1190f49 0x130c20a41018222 0x96c14e411181ae))) (q (q (w 0x33c05a82db05b2 0x44407b85150b22 0x1c427b82e105ba 0x10f426785848223) (w 0x9e4049822a824b 0x2d41e0800d073e 0x130c26f85a30a4a 0x444092807105ba)) (w 0x4460f68112816b 0x2d603880b50199 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,767548819398283230912360726549),(1,106115153993800),(2,119860593524869),(3,8486470661089399333011),(4,119860593524871),(5,119860593524883),(6,702641815212294172),(8,10920940892388331790341),(9,11363577184512146219013),(10,54500498020118269967825781156060119056),(11,100609676443681),(12,62642019464588807367854494987248271385),(14,118210990096517),(17,116561655931021),(18,16980123703),(19,15503646772),(20,562197647966791730944219014152751562432537),(21,7181353014),(22,170428463505415),(23,1612345848115683335),(25,1745101),(28,119860794368072),(29,9150296712871999447073),(30,126457260597391),(31,7121298999747462709382),(32,9076694405056833142919),(33,9150287705672744706081),(38,46524744630104471983420133347678167048),(39,99135754491495030840303621),(40,14362288214),(42,15503564852),(44,2039848),(45,138548733771828),(46,689132665597231156),(47,65592121789851967680847903),(48,14698586265),(49,886398317425758365056938467369),(50,64684910916306936429092918),(51,15503794369),(52,14430150857),(53,136903425425432),(55,8560081975006121230376),(56,80273342496892),(58,959370085729984564),(60,14698340511),(61,118207298977924),(62,657599221734514753),(63,131402243891334),(65,106112604029064),(66,139100905988253),(68,1035948325315731656),(70,93089501958330263789576198),(71,106115489849489),(72,15638011944),(74,37782068115730203068801032),(75,16711868599),(76,206716307038249),(77,113945095885364726577160217),(80,4611924725152235044872),(81,135254360367302),(83,1387177410411536413),(84,117661972824128),(85,1035948325248499865),(86,1396163717200535583),(87,14429814943),(88,9002970472558433034292),(89,106114751766568),(90,7859002106416599171193),(91,11879686184),(92,137999716352052),(93,95118829191208),(94,106114751782952),(95,117107988668468),(96,5756068780064155664437),(97,968354193227153528),(98,524947026748403106550892535833),(100,1787946096174227460),(101,1396149973036507155),(103,12953460776),(107,1908776),(109,4464575969588236591124),(110,15638257704),(111,711652309847171095),(112,6247192628587761709017193913663494),(113,12544200348022356475909),(114,11879456808),(115,841831266642862133021270769670),(116,11879702568),(117,16644751446),(118,96218475716648),(119,968374536339898420),(120,127005338427432),(121,127005875298344),(122,1108004270018650259),(123,11611185192),(124,100616522227752),(125,9150553421901131186296),(126,1044931881714614312),(128,5608355191693888880664),(136,860287595594170409),(138,774709854475821097),(139,127557242003632),(140,1581108),(144,9150242659781672149057),(145,137453651615901),(148,1044959371517657128),(149,954875284611965093),(153,73753035303663857673084969),(154,14429905049),(159,16980312269),(161,963857185367072791),(172,103366374359080),(175,11363464594522804396052),(176,18135842788718783878053908),(177,981903480452645065),(178,1747425245675167748),(180,14698602709),(183,11073388584),(184,1646745),(185,95118292983860),(186,11611185204),(188,117657945415704),(191,524934334982823161543476322326),(195,262474420308376188456381071364),(197,51509735027116656698609248628595900420),(198,1878047777884643357),(204,16712007863),(206,127558516842548),(212,4464580457792821952520),(213,106115557081140),(214,15973703895),(216,120959701418000),(220,1044926384022028328),(221,120410818732189),(222,1044931881580167208),(223,15503909071),(227,8781695134059420057773),(229,12483674284),(232,762596755828996089751233675268),(235,1044942877569163397),(241,8707732500884695056524),(243,9261337509272361509036),(244,2072663),(245,12953313437),(247,15503646879),(249,1044962122311327951),(250,702645114753835061),(252,262462935513112367475948830724),(254,1126035162612236463),(257,66498521056202854339166236),(259,106115490046097),(260,117661972742198),(270,12282388532),(271,12550823988),(272,12013690932),(273,15503843518),(274,981885336094474395),(275,255037713018322819097787834388),(278,110024793861844320016236564),(279,1076475223330054278),(281,14295834781),(282,103365100077108),(283,1098981675118133300),(285,1098976176620339252),(286,9002857882567748780084),(292,99139185689483229163495449),(294,104465886683271),(300,9150553435095270719608),(304,16510312603),(306,249),(311,106115691372716),(317,106115557187636),(318,106115557081245),(319,3136216737647471829014),(320,9002853371271070253108),(321,139100905914420),(322,4611924725152235003912),(323,106115557072948),(324,2039880),(325,135252883529885),(326,1098968479300739124),(327,1071984268623208631),(328,103915459944500),(330,136905708208168),(331,134156258173092),(332,10330469445491778330632),(333,1135012671898484789),(335,130857454641328),(337,14352044306644888641580),(338,1130522268021588116),(341,36573843294902875569987601),(343,99135754514013029111234565),(346,99136381680793537099407385),(349,3416349),(350,160950945486616464427092983816),(353,783720903834050612),(356,2398324445156013711380),(360,139103791849648),(366,108311694327940),(368,124804368744580),(370,981897982155620454),(372,12953444519),(373,138004548583588),(375,117661972529180),(376,886458768956118825955314032678),(380,16712015912),(381,954875284611965060),(382,14428987415),(385,262474421489152474352848510994),(386,1044947826982265005),(387,584371778990724007074964283556),(389,972895730502393991),(390,1134992872366907445),(391,127008090284239),(392,963883583378350214),(393,14430101657),(394,2007092),(397,1387177408263856153),(398,16980549684),(400,12101951365465422479368),(405,995408780232728640),(406,130857722978449),(407,99135717629532080812924953),(409,103915527053364),(412,1802447),(413,9150287705672744869909),(414,124807187562548),(418,1135011021691519029),(419,14295892125),(421,2072795),(422,1117012568181407864),(424,9076834030941080502472),(425,130567973429475023482552332),(426,127557107581092),(430,1892487),(434,1612345848116158543),(435,11437274089914821238809),(438,1107989422853562420),(439,127007955992776),(441,12953567272),(442,127557644099636),(443,127007955943617),(456,100616321007668),(459,584376011005927966967048994868),(472,100615582687284),(476,136353804124245),(477,1035927981531652233),(483,16443564239),(484,118210789040287),(485,15238136640037842640966),(489,106115489988780),(499,292763114783580182),(502,16980304085),(507,544992733543440404),(508,139101979730077),(510,14942340133497879494687),(517,9113736524087724113972),(521,129757942939812),(526,7647077552059608244305118342881288),(527,5756068781163868618805),(529,118761685917903),(531,127556503576628),(533,10330361345906179227665),(534,136353804877944),(535,954873083776147561),(536,106115154108468),(540,9297843628468399939605),(544,117109934825524),(548,10330505473189151449105),(554,693321382779867144933582512148),(556,981902380739707084),(559,14698127505),(560,16778715295),(562,995412629463236672),(563,972895730502197383),(568,8486484173537817460935),(570,139102986404013),(574,13909313462567795351593),(575,9076843046387410395302),(578,84628017435291377369079833),(579,1581239),(580,1391681011582730300),(586,1117014217448464504),(587,1878047777884643353),(593,117658012811350),(595,14430027926),(597,106114684592287),(602,954875284611965063),(604,136903493451933),(605,15973490860),(608,1753174),(610,139104865665144),(611,9297978754047796494389),(613,26296350433634148407255060),(615,1745097),(620,1116958681976872999),(622,9002857882568352759860),(625,1679517),(627,16712007896),(628,84627943648315083336130577),(634,9076897086833690108082),(638,12282273844),(647,1949886),(658,3547445),(663,3514649),(664,3547417),(666,3514655),(667,15503909065),(668,14430109849),(670,1035946675846840519),(672,3481897),(673,1892550),(674,3547433),(675,855784546461073558),(677,14765719759),(678,1819512527466643500),(681,10330568530181138620424),(684,3383607),(686,32039854985043497118449708),(688,3547447),(689,1117014217918627960),(691,1121515068766847124),(694,1121476580557750326),(695,12581147876616525348872),(696,3481929),(697,3514697),(698,3219821),(703,106114684666013),(704,16980304079),(705,3514709),(706,900800198816596040),(707,954843394345042004),(708,3383655),(709,11437850625441566220312),(710,118761685704851),(711,3800421132487614603289),(712,864771401797632064),(714,1769679),(715,963850593599782998),(718,2548021),(719,14698610901),(722,819735405523927094),(723,1035908187637710950),(724,14610384314611744284750),(727,4464575984431777783833),(737,657604719426961424),(752,684627416702812184),(762,84627943648308485461057558),(773,7969961827025531617414),(776,106115690315806),(778,711649014467035166),(790,1387155418836803613),(791,16845906110),(792,1396163717401862169),(795,1892518),(796,16778797239),(798,12953575596),(807,136347764326487),(813,1396163717603188767),(821,15973810381),(830,4464580488031875031071),(836,105015844151461),(843,16510574782),(844,1116972980930379896),(850,14429986988),(856,135251608567967),(865,16510361772),(870,2398315440155648008200),(871,12953534641),(876,154485544902678),(877,2287643980713756401684),(878,25691961310803128658108438),(879,1396172513025007638),(881,544992733677674534),(884,89464311009554755215458329),(885,36573843294895179055702036),(886,14497259725),(887,12953510045),(889,3416405),(896,16980345020),(897,1396172513494884393),(898,71335183601388607151308932),(901,1139547058119573558),(903,14429986975),(905,3416373),(906,154485410668564),(907,869299193499730077),(910,14430085273),(914,1135026966690889852),(915,10330316306611035054088),(916,116556353404993),(917,12819341489),(918,93695551328666361425813529),(921,27808430103891370167140360),(922,130857454665901),(923,1396220891536547865),(926,4464580474287509725209),(928,10330316306611169271816),(935,139103792021668),(936,14698422455),(939,229252201357332),(940,257506036793998641153001570312),(941,13490323631),(944,869299193499607197),(946,7932955736241568268447),(947,6653234531235698222985584287727624),(948,9298194951023394496617),(950,954875284611965077),(952,8486403093895547002934),(955,89464347903039054343880729),(956,2040009),(958,2039991),(959,8486403079601895841820),(960,1499308),(962,127556839145645),(964,1433759),(965,137453383458999),(967,6715299436706505596949),(972,2040021),(973,2039961),(976,1802445),(977,1892571),(979,2040039),(981,36573843357952170841579545),(982,106115154460838),(983,14698545309),(984,1035937873579024425),(988,126458200227942),(1000,130855844028592),(1001,85770229178396),(1004,96766755176584),(1007,16510337196),(1008,1130534363924660398),(1009,9150337241971252297848),(1011,614080526692386123176872165496),(1013,138552828133500),(1015,2040023),(1017,1135026966892232828),(1019,227053312335894),(1020,981897982156210240),(1022,106115489988767),(1023,1396149973036556313),(1025,9150233644881338966041),(1026,15503794352),(1028,127558852673712),(1029,1117012568382734456),(1030,1892542),(1031,99135754491495030974652441),(1032,1556655),(1034,16779108542),(1036,11400231966485950660616),(1038,16980558031),(1039,130855843791021),(1040,9297807599670575439881),(1041,8523368657784785150088),(1042,114363102265517),(1043,14497259677),(1044,3136239256746529644569),(1046,1139547059999326328),(1047,19647073881740212246355976),(1050,106114683756605),(1054,1396151622303997977),(1055,16980590812),(1057,2072825),(1071,1098999269854715973),(1072,1860047126223708230),(1077,1761481),(1079,932349587141869713),(1081,1098999269854716037),(1083,14765711561),(1084,1802385),(1085,2048231),(1086,2072796),(1087,1695934),(1089,10330505479785952755729),(1092,14765711513),(1093,14765695129),(1094,2213847997219260776468),(1101,4464580496827498176534),(1103,206716306792489),(1104,2072733),(1105,9150485859658302169097),(1109,14765744282),(1110,13893116063),(1112,2072764),(1114,127557309161648),(1122,1612380483202375750),(1128,127558852591782),(1137,139104597156028),(1140,1400679964231917606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612836,get4 s2612836 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612836 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x165a066c0d70251 0x44e2c3838b00f6 0xf3434c40b5816a 0x139c34c4125816a) (w 0x1a642258125016a 0xb742b340b5816a 0x102401c85c2824b 0x132c1fb8151086e)) (q (w 0x21ec31c85a70b4a 0x27413c83e10d32 0x341cd82a5024a 0xb7403888270182) (w 0x1ec2cb80b50bc2 0x14542b386988073 0x2d416e80710182 0xb7425c80390b22))) (q (q (w 0x1c401c85910242 0xadc31885a48073 0x165c05a85e10542 0x124420b40c180f6) (w 0x33c1098133022a 0x105c24784068243 0x9a4118815d082a 0x304261812105ae)) (q (w 0xb8416e85610a4a 0xefc34c807d0b22 0x20342d340c18072 0x168c26f8437057e) (w 0x1a6403e85910182 0xe41de8585077e 0x10dc1bb85a68183 0x48603d858509be)))) (q (q (q (w 0x20c03f80d70935 0x15c2e180cf0712 0x424085814b008a 0x34c09085a30a62) (w 0x1f42c880c10c2a 0xef42c2807b0b2e 0x178401c83bf0d32 0x130c1d0407d816a)) (q (w 0x1f603e809305ba 0x4842d185250635 0xfbc00685150b22 0xef41df869900fa) (w 0x1c405a85e10072 0x163c2b6400d8226 0x1de42c280b50bc2 0xb7406687a70b4e))) (q (q (w 0xe634c800d05c2 0xe601c80c30b2d 0x14542c8800d0231 0x1f6201cc03900e2) (w 0x3dc037407181ca 0x4c157407d816e 0x16842b985a30a4a 0x20e148823c8027)) (q (w 0x2d61d683290751 0x30620984110952 0x3ec060849f0169 0x72a05ac41305e6) (w 0x8aa060c0b701d2 0xbd420940c384e6 0x39424e40cd88d6 0x35c24e40e98b9e))))) (q (q (q (q (w 0x11e425d40fb819e 0x3ea084c30110c2 0x21a07dc38108d6 0x452018c08b0062) (w 0x105c1b081db0042 0x17c2010c38108d6 0x156441e408b83d2 0x21cc20f41138a9e)) (q (w 0x48617c84e0822b 0xe42092c0b70379 0x2f40e5412982de 0x4ce136822a817b) (w 0xfa09bc4d30515 0xfe15c821d0862 0x13fc141835703f9 0xc74275846f11c6))) (q (q (w 0x52624181ac8273 0x6f20a6c0bb0c79 0x3b401a81cb0176 0x1204211849a806b) (w 0x53e267876881db 0x536169814d0469 0x3c606e80f108fd 0x14004800b00f5)) (q (w 0x160443e83f107c6 0x54e0f4805100f7 0x103c3a782d10255 0x20fc12f84ad0182) (w 0x35c25e84690e02 0x55623a87808257 0x39a0adc3810ff1 0x1bcc2c4810b005e)))) (q (q (q (w 0x168c2cd85990a62 0xbe21b80570132 0x2ac201854b0fe5 0x2dc24e4099876e) (w 0x10720b3c0d708da 0xe242e8805302ae 0x137c203816b86e2 0x1aa43b480990be2)) (q (w 0x2660a984d30a2a 0x2ac201854b02b5 0xde4101415b876e 0x14c224810f0296) (w 0x101c1c083890b82 0x29426f85a30a62 0x13f4041416d886e 0x12c43b6823a8107))) (q (q (w 0xc540ba819d084e 0x120c24682610396 0xe043fc81ad1156 0x177c0b6840706f2) (w 0x1a0433f868502b6 0x63204cc4d30132 0x1c920adc609061a 0x56c1f9816d8b2a)) (q (w 0x16c05584df0b36 0x54c28a8769076e 0x1bac02580e080b7 0xe541c782cd0352) (w 0x168c292843907ee 0x17c426f859b0de6 0x1ba025c51502a6 0x5f402285d101ca)))))) (q (q (q (q (q (w 0x18941b382990556 0x59c3c080af0cf6 0x14540a980d702de 0x134c0c282f081c3) (w 0x16642c485a30ac2 0xccc304415b89be 0x6a4049809f047a 0x5c10e84fd0386)) (q (w 0x15c0ad867b0f02 0x54c28a831501c2 0x137c2d185310ac2 0x17c426f804b02d6) (w 0x1b1c354876900b6 0x54c26985150e52 0xd42025c09907b2 0x3862ca805b89a6))) (q (q (w 0xbc00c415b876e 0x9dc2fd832b06c6 0x29426f83f704f2 0x6621b868707b2) (w 0x1f7c33487370c25 0x134c0b38781015e 0x1ba40ae80b882d7 0x1e0205cc5df0cd2)) (q (w 0x24c25780b90106 0xd8c240802f0a12 0x1a1c1ec84d30656 0x1a342ef8019062a) (w 0xbfc407401982a6 0x17ec04f802f06ca 0x1a1c1ec816b0032 0x16242d185450ac2)))) (q (q (q (w 0x137c2d085730b32 0xfea00cc5df086e 0xde41c080890656 0x1a140ad80190802) (w 0x26402586810cfe 0x2a200cc86b02a6 0x54c00c87eb0a2a 0xebc03480e08033)) (q (w 0x217c18f402f8032 0x5b2025c40306e2 0xf0402583e107d6 0x16842b986c70602) (w 0xbc28a805109be 0x1da400c84c302a6 0x12e0a985150d52 0xde400c83c10811))) (q (q (w 0x12c00c888b08ca 0xe2441083248097 0x1343e9408386e2 0xad419783ef069e) (w 0x20c0b3840700ae 0x14c42b9867b0f02 0x137c2d185a10136 0x14418080190726)) (q (w 0x54c28a86c7005e 0x20e04d84de809b 0x1aa43b4804d0115 0x14402581530a2a) (w 0x14c2e0404d805e 0x101c1b88389064a 0x177c26f85a10ae6 0xbc02883010096))))) (q (q (q (q (w 0x13433f8685086e 0x10dc04186688113 0x12bc3d583968107 0x184c34481d5095a) (w 0x17ec163881f0a12 0xfbc1bc887f0902 0x64236808908ca 0x1e040e284d5086e)) (q (w 0x19fc34285df0106 0x13401780510096 0x1c9200cc019099e 0xbe21f81bf0cd6) (w 0xc441b481ed0fc1 0xd742a18637005e 0x143c43d87a3087e 0x145400c815308f6))) (q (q (w 0x1cd40f38508805f 0xbc1c28447100a 0xbe00c84d108f6 0x1fe4025c43f0cd5) (w 0x64017847b0f46 0x202439a81e6805f 0xde421f804d88f6 0x6600c887b005e)) (q (w 0x11f200dc01b00d9 0x39a017c89b05fa 0x1b6052822b09f6 0x17c433d873d0c49) (w 0x5dc17b82ea8107 0xb6400c408988ee 0x2ac23883a68117 0x31c1db85390e3a)))) (q (q (q (w 0xa8415f82450106 0x137c2d185610116 0x54c3f587690cf6 0x32041c019019e) (w 0x22e002800b0012 0x22a04cc3730031 0x1f204fc3130156 0x129c117848d006e)) (q (w 0x59a01bc7af035a 0x174c01b808b06f2 0x149412280a7018e 0x137c0be85a30ac2) (w 0x20c2f285dd0dc6 0x26431e842f0542 0x78a01bc019013e 0x166c011875704d2))) (q (q (w 0x3dc23684df0826 0x2a6337878f01ae 0x4cc17f80130315 0x1874000806d0312) (w 0x1ffc065861f0c32 0x158429286f3005a 0x1b8c26f85a30b36 0x20c04f80370152)) (q (w 0x10bc0e682bf0542 0xe8c00c80990c7a 0x1862000c01901f6 0x144104838b0cfa) (w 0xb639e85e28027 0xb401bc71d013d 0x4c000866d0c2e 0xa8431e82bf085e))))))) (q (q (q (q (q (q (w 0x36a000c0190132 0x70c109857f098e 0x19bc3c786730d4a 0x22a009c01902a6) (w 0x134c43f850d09e2 0x17a4068861c805b 0xa8415f8703048a 0x137c2d18561005a)) (q (w 0x1ec400c809f0026 0xc6c302402d8002 0xbc036c6c70bd2 0x137c2d1852509c6) (w 0x54c016871d0026 0x11f2009c0010f62 0xe2c26f869d0602 0x4c02887b90412))) (q (q (w 0x62000c0010f62 0x2092000c0010232 0x14f4051401386f2 0xb600084d3075e) (w 0x1bb403085950115 0x2182017c3c10232 0xc04287806188f2 0x137c2cc866d0ce6)) (q (w 0x2182041c02d00a2 0x17fa04fc5e30602 0x26c354831b0e2e 0x640678153013e) (w 0x20442d185250b32 0x1b204dc50f08f2 0x54c408809b0e2e 0x168c2928019019e)))) (q (q (q (w 0xb402884df0106 0x20e00c8001005e 0x27444681510361 0x9e4080843701b2) (w 0x14c43c85ca8137 0x1a842f480d90142 0x204438b877f0136 0x1dc407d808b07c2)) (q (w 0xe4c43f8083029e 0xbc0168051019e 0x20e0a980190002 0x17c3d588270bf1) (w 0x15842c586310c22 0x14400084df0b46 0x17e00c82a1005a 0x4ec1fe80770a99))) (q (q (w 0x13ec0a58353027a 0x185c2e2826d09f2 0x40421b808d0d46 0x172c029874080ef) (w 0x14e35085e90c3a 0x4ec023808100ed 0x185c2e2814b021a 0x46c0298101086e)) (q (w 0x14bc29a83e11156 0x158404582e30e26 0xe24209855b0abe 0x11b4122837106f2) (w 0x37c07d80f702ce 0x17c21a8065029e 0xa8431e82bf039a 0x401783930106))))) (q (q (q (q (w 0xb402881530032 0x35c01a80fc805f 0x53403a80bf0072 0x18f415982870176) (w 0x64067802f0132 0x167c045402f8002 0x17e201ac3c10dda 0xf443d780150892)) (q (w 0xfac20340158cea 0xdc41b280150116 0xc041978325069e 0x1774336867300ae) (w 0x16242d185310726 0x137c2d085730b32 0x1ec40288001006a 0x178a00ac02d005e))) (q (q (w 0x1872023c5e900c6 0x1b401481bb0552 0x18c436386c10d42 0x143c23c80470b5e) (w 0x168c292856102a6 0xd426f85990b12 0xa2023c7b110fe 0xcc0454029815a)) (q (w 0x443f8015008e 0x56017802d00a2 0x17c10980130069 0x400c80150c7a) (w 0x6408c802f0f62 0x2400280388003 0xa7c1bc80058016 0x1e8c06e80cf1012)))) (q (q (q (w 0x11cc24c400988f6 0x12bc11b400b8702 0x5624c887b03ba 0x207a016c62f1029) (w 0x11ec3d1808b06f2 0x4016863d0426 0xa1c00a402f8032 0x140178379078e)) (q (w 0xb431e82130016 0x6400087a308f6 0x21fc07d80048003 0x6400087510572) (w 0x3fc02084a68017 0x12bc3c08089001a 0x1426a878b000e 0x1e3a882b910fe))) (q (q (w 0x166423580610931 0x1443dc889f0602 0xc00587b1000e 0xae443f80050702) (w 0x1e00c80010ea2 0x400382130f01 0x120c3e840078032 0xfc13d81ab0d9e)) (q (w 0xfac17a8020801b 0x18e400ac4ad0942 0x21fc0028381001a 0x1c00587510572) (w 0x21fc0028381001a 0x6400082b90ea2 0x1c23d804a800f 0xae43a8887f000a)))))) (q (q (q (q (q (w 0x12000c0190002 0xebc2ca81690dda 0x1bc0be8246800f 0x2842a780450ab2) (w 0x5c42f2400b8636 0x443580510716 0x1162006c001099e 0x9f41e983050f5e)) (q (w 0x126c24181170032 0x86000886b070a 0xbbc0bf84ab0015 0xc10480d90042) (w 0x54c35a8091019e 0x341c583170032 0x2e000886b00a2 0xc3dc85af0411))) (q (q (w 0x34267800b00ce 0xc5c00c886b00a2 0x11343c240018002 0x6400081188007) (w 0x3e407f80ee8003 0x35c21380ae8017 0x6609f8004801b 0x12010c38102cd)) (q (w 0x22d2016c87f0d2e 0x5bc1aa800506f2 0x13c4091402f81ae 0x13cc05980bc8067) (w 0x1c1201ac50d05ae 0xfa40aa403f88da 0x16041fc8085000a 0x11e05d81248083)))) (q (q (q (w 0xecc1f983e502c5 0xe04002405190ee 0x21ec256804d03e6 0x6b400240538f46) (w 0x61a02fc5810272 0xc3c0024061871e 0xa4426e406389e2 0x87c27a4065862a)) (q (w 0x4600880e280cf 0x442036c2a302c9 0x62037c63706ba 0x66269881d0696) (w 0xa0a03ac4d30059 0x134c458805f0906 0x138c009800480bf 0x12009c21508be))) (q (q (w 0x12e23d87a30096 0x13cc06080d701d9 0x1a402d84810a12 0x14a03bc4d3075e) (w 0x482029c07701ba 0xc1c2094077896e 0x20605b846d01ee 0x1fbc041c0070d65)) (q (w 0xe04031887a810b 0x16e2a5840300b6 0x18e27183390009 0x125a019c3d90066) (w 0x19e402086d104e6 0x173c274852b1052 0x17bc02888790d4e 0xf6404280330c46))))) (q (q (q (q (w 0xce1ec88890fde 0x115429587130c59 0x10c1d783b30d66 0xcc30385ef013a) (w 0x152c00240418fde 0x16a042c13f0696 0x1b441ef86b300d2 0xcc3038041010a)) (q (w 0x1aca020c3d90fde 0x21436883df00a6 0xf643f780330c0e 0x4ac368405b8082) (w 0xebc1d986b307be 0xcc303804100b6 0xe72019c3d90fde 0x22240194041822a))) (q (q (w 0x9dc0af403387b2 0x96012870a80b7 0x182a027c2e7009d 0x1061ce804103ea) (w 0x1b4430383df0105 0x20e019868b004a 0xa840a580d10db9 0x1c5c2e786790c46)) (q (w 0x1acc43c86ef026e 0x1a9402980830386 0x1a2c06785ef07b2 0xf6443b40838066) (w 0xebc2618040810b 0xf7c35983af0a96 0x9436883d90c0e 0x106019868b010a)))) (q (q (q (w 0x6040fd80c90eb1 0xc9417f85a90aba 0x15c402d8133009e 0x1154295852d0e26) (w 0x173c0f586230296 0xf64203887906e2 0x17bc05280570d92 0x1c35983dd07b6)) (q (w 0x10ec01286d10082 0x1a2c04286a70106 0x12a019c6c50066 0xce3f78033037e) (w 0xcc1db83d90809 0xe3c1c683028067 0x13e16486228083 0x9e404e88190455))) (q (q (w 0x173c451872680b7 0xa8406a86d88107 0xe3c173803503a2 0x1bcc3ab839504d2) (w 0xd6052852b0e26 0x2161e484290ec9 0x1b6201ec03d0791 0x34416a85f50542)) (q (w 0x1d5a045c5ef0cf2 0x17d4295808b04d2 0x17bc052867901a2 0x16e068805a8117) (w 0x1cc085804500e1 0x1c6311808301a2 0x734359822d0911 0x16c436180530aea)))))))) (q (q (q (q (q (q (q (w 0x15542c1851709a6 0xcc04e82790636 0x17bc34580250da2 0xd403886c280e7) (w 0x1acc05284d3026e 0xcc0398607000e 0xce353868b0bde 0xc4043807f0659)) (q (w 0xadc13781df03c2 0xc61c4820705b2 0x19e415c80fb00e9 0xce435868b0066) (w 0x1acc045870f0c45 0xd6019868b000e 0x1404281d906a9 0xf54112803d0396))) (q (q (w 0x5040a2834504ba 0xadc047840710de 0x173c31183890436 0x115422480c7028e) (w 0x9e43ab852b0bea 0x1a2c01286d1025a 0x1c35980a5006a 0x1601985ef0d4e)) (q (w 0xd2019c1eb0c0d 0x1430386a70dde 0x167436f40058d16 0x1201ac0d1014e) (w 0x208c362400590d6 0x51c02d8035008a 0xde427480e8806b 0x4ac24b882d0a56)))) (q (q (q (w 0x1423483ed0d66 0xf606b86a70bde 0x2bc33c88290c45 0x14c35980810f02) (w 0x17bc06b803d0536 0x1430382710596 0xfd4003812a807b 0x14e1d78826808b)) (q (w 0x39424d84810929 0x13a42e7838910f2 0x1acc05287570a56 0x114368827300a6) (w 0x1a9c2f7800501ae 0x1c5422a403d807a 0x10c04e8271008b 0x17bc01e80050c0e))) (q (q (w 0x173a038c8a100b7 0x134c3c486b10026 0x294022803b02ae 0x1b4413980530d66) (w 0x1401e805b00e2 0xecc00c403d8bde 0x44c0614019807a 0x1e0405786790c46)) (q (w 0x641c286d102ce 0x17bc03486b3014a 0x72022c03d000a 0x3d436f8039018e) (w 0x153c311855908ce 0xecc00280c3006a 0x17bc03486b3014a 0x1b441c28607008a))))) (q (q (q (q (w 0x14dc36284d30032 0xbcc0eb4005807a 0xc2c2c680030072 0x113400286790f02) (w 0xf4028803d0766 0x16540258037000b 0x1200cc005076e 0xe52002c01902e2)) (q (w 0x218429440198ade 0x76399810f0632 0x14b42b88041101d 0x43c00e80570032) (w 0x1fbc002401980ae 0x3f41dd81bc800b 0x228c0a88106803b 0x193c35e40358b9e))) (q (q (w 0x2740b04037800a 0x34c139888c807b 0x1312020c0050d7a 0x20d41154045800a) (w 0x14ac29487130fee 0x228c05040538216 0x1a62b1887880b7 0x181a02dc5ef00b6)) (q (w 0x163c067805b0ec2 0x1a9c00286bd0bde 0x1e8202dc2bf115a 0x1e41a688ad0ac6) (w 0x1b44456805b0cf2 0x11634586c5008a 0x1a9c02b80a10065 0x7a436880090bde)))) (q (q (q (w 0x1a2c02280050d7a 0x1161c586b28067 0xce00286bd0066 0x1a202dc0570509) (w 0x181c02d85cf10de 0x1a9c01286d10bde 0xce427187e680b7 0x31c1b9805b07de)) (q (w 0xcc06c8679056e 0x1a2c00286bd0bde 0x112019c005085a 0x16e00286bd099e) (w 0x156401440338066 0xf613c803c8053 0x24c26185710ecd 0x228c08680530a5a))) (q (q (w 0xfbc1a3887906e2 0xf430386a70602 0x188c00286bd01a6 0x17bc01286d10066) (w 0x1435e80450d16 0xf41a3860680a7 0x1b4400286bd01a6 0x173c1c4868b004a)) (q (w 0x188c2f780530296 0xf3c20440718066 0x52c2e7838900e2 0x17bc019862300a6) (w 0x23143d64053800a 0x18e428784af08f2 0xd429485890572 0x1bbc0188607013a)))))) (q (q (q (q (q (w 0x1b1418080530cf2 0x1af4019862301a6 0xc635385ef000a 0x1a2c004868b019e) (w 0xc6018868a8013 0x173c08485290855 0x10ec018821b0426 0x188c069868b0d8a)) (q (w 0x17bc00286bd0066 0xdda004c0090d4e 0x26004868b000a 0xf430382330089) (w 0x1af4019862301a6 0x9436885ef000a 0xb2004c0090d16 0x1e0426a82c70042))) (q (q (w 0x181c04e84cb0cf2 0x17bc00280430d7a 0x86004803704e6 0x84012c0410c45) (w 0x17bc3038043013a 0x18a010c009006e 0x9fc35983ef0376 0x1435e867901b2)) (q (w 0x2401b82730bde 0xb1c271802c8063 0x84018803389aa 0x10241a383ce806b) (w 0x55c2e7803d8712 0x242f78005006a 0xdc419040358042 0x59c23680f70826)))) (q (q (q (w 0x2342020c30101ae 0x3cc23d87a3038e 0x2dc02086c501ba 0x15c432d86790f02) (w 0x154c294852d0ab2 0x1af400485ef0d4e 0xf44514041800a 0x8401a86230082)) (q (w 0xbaa010c5ef000a 0x11b436280358492 0x1e040f784610ae2 0x43c0ae86790a5a) (w 0x10c04e86cd0996 0x9cc00286bd0c0e 0x8402b8009006e 0xc2020c5ef0d4e))) (q (q (w 0x104019803d1006 0xc600485ef000a 0x17bc31180d307cd 0x1435e80090062) (w 0xec01285ee8067 0x9601b80090062 0x143400a84f10699 0x7fc16782a110fe)) (q (w 0x1acc1f788790b9e 0xcc3038025014a 0x15a4014867909aa 0x14ac294852f0e26) (w 0xc4311803b090a 0x1a9c35e86c90042 0xdc13985ef000a 0x202a004c05b0012))))) (q (q (q (q (w 0xf0420486ed0b3e 0x104a004c009002b 0x3dc23681a5096a 0x112010c0d700fa) (w 0x1600286bd0012 0x179a004c355007d 0x99400240258946 0x21fc240828e800b)) (q (w 0x1600080048053 0xde4111802900dd 0x21ea014c36f087e 0xc60258379009a) (w 0x17ba019c00500cd 0x434540378002 0xfe2ac8242807b 0x5601b80010029))) (q (q (w 0x1af2020c2210161 0x102003c001000e 0x1f8c07e4041800a 0x35c0678375037a) (w 0x1418a816f0082 0x6740e5404b8d16 0xd3425488ab024e 0x21fc01687890ac6)) (q (w 0x1415082a70c46 0x126c2408068809b 0x220c2e780e50712 0x36435387f70a52) (w 0x13400a84cf000e 0x406b816f019a 0xc4362404d800a 0x4026804a80a7)))) (q (q (q (w 0x1b141d180288097 0x12c00a80070b1e 0x12e00084cf0d4e 0x3f40dc872b0499) (w 0x1a64026c0d701f2 0x5bc0ac80410882 0x12c33c821d062a 0xd2020c0050002)) (q (w 0x14a429683cb0ae2 0xd6180843b090a 0xb1c17582f50059 0x11b401a862308c2) (w 0x10426a878102ea 0x133c3538007002a 0x12c33c80270d8a 0x1a2a003c0050002))) (q (q (w 0x433c8007090e 0x192003c7990096 0x56002819d0962 0xe2c368805f0d79) (w 0xb600280070d66 0x1aca01ac00700d5 0x1c01a80418002 0x12e0028172806b)) (q (w 0xc5202dc005050d 0x1410e405f800a 0x19e002817480c7 0xdb2034c0050679) (w 0x141d8406b800a 0x1c600282c280df 0x9a039c0050815 0x1402a4027800a))))))) (q (q (q (q (q (q (w 0x176002805c80ab 0x109a03cc0050501 0x140b7407d800a 0x20e002811880ff) (w 0xa3200bc005002d 0x140174085800a 0x21e0028158805f 0x11a045c0050251)) (q (w 0x140064047800a 0x2e002800a801b 0x1b2032c00500c9 0x1fbc01b4005800a) (w 0x106c0b8815a80db 0xfe0c2803e811b 0x96000838b0049 0x1b4046c035011a))) (q (q (w 0xd601a808d02f2 0xd4362843f0061 0xda018c0010f36 0xd401885e90f4e) (w 0x2bc03580808063 0xd626980d7000e 0x3040e58149005d 0x1fc02f801500f2)) (q (w 0x24c36d402f81ae 0x188c01d802f054e 0x1fbc0818051006a 0xd5400f8020805f) (w 0x343c480b70012 0x35c03f8007015e 0xcec021886b009e 0x106c00086b3005e)))) (q (q (q (w 0x1fbc0188103000e 0x11ac01982e48013 0x135c07882970396 0x1b142068055037e) (w 0x4006c07f00be 0xb2004c7ef0012 0x2d200fc7ef0002 0x1134057806708da)) (q (w 0x47402481f88043 0x414167800f023e 0x14bc2b28131025e 0x156c2af85590576) (w 0x188c06882a70e5a 0x10c1ec82750042 0x21dc36286070676 0x1acc081853700a2))) (q (q (w 0x3e3f786c9000e 0x12c17d8069082d 0x1ac271806708da 0x134c003805f015e) (w 0x188c01d882e8043 0x1401f402d8206 0x1629482e7044e 0x115400280550d89)) (q (w 0x181c19d8043012a 0xb40578021039a 0x136400786a700ae 0x7c00086b30d92) (w 0x40c00387ef0012 0x210c21640058062 0x1da004c0070fd6 0x35c03f800700e6))))) (q (q (q (q (w 0x7e06286aa801f 0x72a010c78900e1 0xe140b380c10eb6 0x1c3bc842c805b) (w 0xbc007842c805f 0xa4362400f800e 0xa635e86a70b1e 0xce0a182bd0c35)) (q (w 0x8403e876d0029 0x25200ac00709c6 0x1ac4301807d05c6 0x1c3558789002a) (w 0x186c1538032802b 0x132402b8185002a 0x112c3d3869f0d6e 0x1c1c5801e802b))) (q (q (w 0xa43d380150f72 0x4004800f005e 0x160188007000a 0x106c07e82e90039) (w 0x4345800d019e 0x1fbc002807f01ae 0x11e4474872c8013 0x10ec28685090542)) (q (w 0x8c353862305d6 0x78c36280030ffa 0x154109846d00b6 0x134c26c86a500ce) (w 0x1fbc00480010d16 0xe0028031000e 0x3c2c782890089 0xc26080310002)))) (q (q (q (w 0xa240294005800e 0xa2004c317089a 0x14004800f04ca 0xe01880030002) (w 0x1626683b50529 0xc00082650cf1 0x1794026805c8007 0x22c043807f000e)) (q (w 0x21401c40098006 0xc03f805f00de 0x14001800b006e 0x1aca002c009004a) (w 0x1c06b80010332 0xe2400d40098006 0x7140b38047005a 0x22c00580d70f02))) (q (q (w 0xee400281030006 0x1602c80090002 0xc04b80070081 0x403d86d08013) (w 0x11e41ef80188017 0x4c24c833b0c0e 0x7dc0ff85cf0712 0x9041d1802b002e)) (q (w 0x243c0846d0016 0x1a9c21d81350bde 0xc01380010d8a 0x19419d400d800a) (w 0x3e00180630126 0x13ec135801100c1 0x15042b48777059e 0x14ac296852f0de6)))))) (q (q (q (w 0x1a9c00684550876 0x9041d1802b002e 0x1401386c50016 0x1e0400781cd0bde) (w 0x240008003026a 0x5f412c85468017 0x1d428687770112 0x10ec29682a10a82)) (q (w 0x1a9c00684550016 0x1e042f7800f10d6 0x5c0028063026a 0x9c362800909b6) (w 0x63f780010006 0x1c020838b01d5 0x6001877d0002 0x1df400080830079))) (w 0x6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h41 h44 h58 h59 h64 h80 h81 h92 h111 h112 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u41 (R u37 (R u1 Z1677 1) 37) 41)
  have good : Claims4 f s2612836 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z1213,(R u112 Z2472 112),Z3950⟩,⟨Z354,Z1532,(R u127 (R u120 Z2840 120) 127),Z4068⟩,⟨Z559,Z1773,(R Z3206 u128 128),Z559⟩,⟨Z943,(R u120 (R u112 Z2051 112) 120),Z3708,Z943⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z1271 121),(R (R Z2618 u49 49) u59 59),Z3976⟩,⟨Z473,Z1553,(R u121 Z2931 121),Z4107⟩,⟨Z647,(R Z1840 u44 44),Z3327,Z647⟩,⟨(R Z983 u81 81),(R Z2168 u105 105),Z3863,(R Z983 u81 81)⟩⟩,⟨⟨(R u65 Z129 65),Z1341,(R u114 Z2675 114),Z4018⟩,⟨Z506,(R u127 Z1592 127),(R u121 Z2979 121),Z4148⟩,⟨(R (R Z773 u80 80) u111 111),(R u101 Z1892 101),Z3512,(R (R Z773 u80 80) u111 111)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u112 Z2262 112),Z3903,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z182,(R u85 Z1487 85),(R u101 (R u85 Z2745 85) 101),Z4040⟩,⟨Z532,(R u101 (R u65 Z1704 65) 101),(R (R Z3100 u92 92) u128 128),Z532⟩,⟨Z897,Z1957,Z3579,Z897⟩,⟨(R u85 Z1111 85),(R u112 Z2356 112),Z3927,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u120 Z1217 120),(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3959⟩,⟨(R Z404 u80 80),Z1539,(R u127 Z2850 127),Z4074⟩,⟨(R (R Z588 u28 28) u44 44),Z1799,(R (R u127 (R Z3258 u111 111) 127) u128 128),(R (R Z588 u28 28) u44 44)⟩,⟨Z954,(R u120 (R u112 Z2057 112) 120),Z3784,Z954⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1310 u25 25) u28 28) u58 58),Z2630,Z3983⟩,⟨Z479,Z1565,(R u121 Z2936 121),Z4112⟩,⟨(R Z669 u69 69),Z1846,Z3432,(R Z669 u69 69)⟩,⟨Z999,(R (R Z2219 u105 105) u111 111),Z3874,Z999⟩⟩,⟨⟨Z149,(R (R Z1366 u28 28) u59 59),(R u120 Z2680 120),Z4023⟩,⟨Z513,(R u127 Z1599 127),(R u127 (R u121 Z3026 121) 127),Z4156⟩,⟨Z780,(R u101 Z1898 101),Z3521,Z780⟩,⟨(R u85 Z1066 85),(R u112 Z2266 112),Z3908,(R u85 Z1066 85)⟩⟩,⟨⟨Z187,Z1500,(R u120 (R u114 Z2790 114) 120),Z4050⟩,⟨Z544,(R (R Z1737 u33 33) u50 50),(R (R Z3104 u92 92) u128 128),Z544⟩,⟨Z921,(R u101 Z1985 101),Z3618,Z921⟩,⟨(R u85 Z1157 85),Z2365,Z3933,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1222,(R u114 Z2589 114),Z3965⟩,⟨(R u65 Z443 65),Z1543,(R u120 Z2898 120),Z4082⟩,⟨Z593,Z1813,(R (R u127 (R Z3262 u111 111) 127) u128 128),Z593⟩,⟨Z968,(R u57 (R u41 Z2080 41) 57),Z3811,Z968⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1314 u28 28) u58 58),Z2644,Z3993⟩,⟨Z495,Z1582,(R u121 Z2943 121),Z4119⟩,⟨Z697,Z1865,Z3439,Z697⟩,⟨(R Z1015 u28 28),Z2251,Z3888,(R Z1015 u28 28)⟩⟩,⟨⟨Z158,(R Z1390 u92 92),(R u114 Z2687 114),Z4029⟩,⟨Z518,(R (R Z1653 u80 80) u92 92),(R u127 (R u121 Z3036 121) 127),Z4165⟩,⟨Z788,(R u37 Z1911 37),Z3564,Z788⟩,⟨(R u21 Z1081 21),Z2276,Z3916,(R u21 Z1081 21)⟩⟩,⟨⟨Z284,Z1512,(R u120 Z2794 120),Z4055⟩,⟨Z548,(R u114 Z1752 114),(R u127 (R u121 Z3143 121) 127),Z548⟩,⟨(R u114 Z925 114),Z2011,Z3656,(R u114 Z925 114)⟩,⟨(R u85 Z1168 85),(R u112 Z2369 112),Z3938,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u120 Z1227 120),(R u114 Z2593 114),Z3970⟩,⟨Z469,Z1547,(R (R u120 Z2909 120) u128 128),Z4098⟩,⟨(R (R Z617 u80 80) u92 92),Z1819,Z3321,(R (R Z617 u80 80) u92 92)⟩,⟨Z972,(R Z2164 u105 105),Z3858,Z972⟩⟩,⟨⟨(R u65 Z125 65),(R Z1337 u92 92),Z2656,Z4006⟩,⟨Z500,(R u127 Z1586 127),(R u121 Z2975 121),Z4127⟩,⟨Z724,Z1870,Z3491,Z724⟩,⟨(R Z1039 u92 92),Z2258,Z3898,(R Z1039 u92 92)⟩⟩,⟨⟨Z173,(R u21 Z1449 21),(R u37 (R u21 Z2710 21) 37),Z4035⟩,⟨Z522,(R (R (R Z1657 u80 80) u92 92) u128 128),(R u121 Z3040 121),Z522⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1934 101),Z3572,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1107 85),Z2329,Z3922,(R u85 Z1107 85)⟩⟩,⟨⟨Z333,Z1519,Z2806,Z4062⟩,⟨Z555,(R u114 Z1758 114),(R u64 Z3173 64),Z555⟩,⟨(R u114 Z929 114),(R u120 (R u112 Z2045 112) 120),Z3668,(R u114 Z929 114)⟩,⟨Z1187,Z2375,Z3945,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1214,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3951⟩,⟨(R Z400 u80 80),Z1533,(R u127 (R u120 Z2841 120) 127),Z4069⟩,⟨Z565,Z1775,(R Z3207 u128 128),Z565⟩,⟨Z944,(R u112 Z2052 112),Z3713,Z944⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1274 121),(R Z2619 u59 59),Z3978⟩,⟨Z474,Z1554,(R u121 Z2932 121),Z4108⟩,⟨Z648,(R Z1842 u44 44),Z3328,Z648⟩,⟨(R Z985 u81 81),Z2170,Z3864,(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1363 u25 25) u28 28) u59 59),(R u114 Z2677 114),Z4019⟩,⟨Z509,(R u127 Z1595 127),(R u121 (R u114 Z2980 114) 121),Z4149⟩,⟨(R (R Z774 u80 80) u111 111),(R u101 Z1894 101),Z3514,(R (R Z774 u80 80) u111 111)⟩,⟨(R u85 Z1060 85),Z2263,Z3905,(R u85 Z1060 85)⟩⟩,⟨⟨Z183,(R u85 Z1488 85),(R u101 (R u85 Z2746 85) 101),Z4043⟩,⟨Z534,Z1712,(R (R Z3101 u92 92) u128 128),Z534⟩,⟨(R Z906 u50 50),Z1958,Z3610,(R Z906 u50 50)⟩,⟨Z1128,(R u112 Z2358 112),Z3928,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1219,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3961⟩,⟨(R Z405 u80 80),Z1540,(R u127 Z2852 127),Z4076⟩,⟨(R (R Z589 u28 28) u44 44),Z1800,(R (R u127 Z3259 127) u128 128),(R (R Z589 u28 28) u44 44)⟩,⟨Z956,(R u57 (R u41 Z2067 41) 57),Z3786,Z956⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1311 u25 25) u28 28) u58 58),Z2639,Z3985⟩,⟨Z488,Z1570,(R u121 Z2938 121),Z4114⟩,⟨(R Z670 u69 69),Z1848,Z3433,(R Z670 u69 69)⟩,⟨(R Z1011 u28 28),(R Z2221 u111 111),Z3875,(R Z1011 u28 28)⟩⟩,⟨⟨Z150,Z1384,(R u120 (R u114 Z2684 114) 120),Z4024⟩,⟨Z515,Z1606,(R u121 Z3027 121),Z4157⟩,⟨Z782,(R u101 Z1901 101),Z3522,Z782⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u112 Z2267 112),Z3911,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z188,Z1504,(R u120 (R u114 Z2791 114) 120),Z4052⟩,⟨Z545,Z1749,(R u127 (R u121 Z3132 121) 127),Z545⟩,⟨(R u114 Z922 114),(R u101 Z1996 101),Z3635,(R u114 Z922 114)⟩,⟨(R u85 Z1159 85),(R u112 Z2366 112),Z3934,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u120 Z1223 120),(R u114 Z2590 114),Z3966⟩,⟨Z459,Z1544,(R u120 Z2901 120),Z4084⟩,⟨(R (R Z612 u80 80) u92 92),Z1814,(R u127 (R Z3263 u111 111) 127),(R (R Z612 u80 80) u92 92)⟩,⟨Z969,Z2117,Z3823,Z969⟩⟩,⟨⟨(R u65 Z116 65),Z1331,Z2645,Z3995⟩,⟨Z497,(R u127 Z1583 127),(R u121 (R Z2945 u105 105) 121),Z4121⟩,⟨(R Z718 u80 80),Z1866,Z3452,(R Z718 u80 80)⟩,⟨(R Z1036 u92 92),(R u112 Z2254 112),Z3895,(R Z1036 u92 92)⟩⟩,⟨⟨Z159,(R Z1391 u92 92),(R u114 Z2688 114),Z4031⟩,⟨Z519,(R (R Z1654 u92 92) u128 128),(R u127 (R u121 Z3037 121) 127),Z519⟩,⟨Z789,Z1931,Z3566,Z789⟩,⟨(R u85 Z1103 85),(R u101 Z2310 101),Z3918,(R u85 Z1103 85)⟩⟩,⟨⟨Z287,Z1513,(R u120 Z2795 120),Z4058⟩,⟨Z550,(R u114 Z1754 114),(R u127 (R u121 Z3144 121) 127),Z550⟩,⟨Z926,(R (R Z2035 u48 48) u56 56),Z3658,Z926⟩,⟨(R u85 Z1170 85),(R u112 Z2370 112),Z3940,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u120 Z1228 120),Z2594,Z3971⟩,⟨Z470,Z1549,(R (R u120 Z2910 120) u128 128),Z4100⟩,⟨Z618,Z1822,Z3322,Z618⟩,⟨Z979,(R Z2165 u105 105),Z3859,Z979⟩⟩,⟨⟨(R u65 Z126 65),(R Z1338 u92 92),Z2657,Z4011⟩,⟨Z501,Z1587,(R u121 Z2976 121),Z4128⟩,⟨Z745,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3495,Z745⟩,⟨(R Z1040 u92 92),Z2259,Z3900,(R Z1040 u92 92)⟩⟩,⟨⟨Z175,(R u85 Z1475 85),(R u37 (R u21 Z2716 21) 37),Z4037⟩,⟨Z524,(R (R (R Z1658 u80 80) u92 92) u128 128),(R u121 Z3041 121),Z524⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1936 101),Z3574,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1108 85),Z2335,Z3923,(R u85 Z1108 85)⟩⟩,⟨⟨Z334,Z1527,(R u127 (R u120 Z2837 120) 127),Z4063⟩,⟨Z556,Z1760,(R u64 Z3174 64),Z556⟩,⟨(R Z930 u81 81),(R u112 Z2046 112),Z3670,(R Z930 u81 81)⟩,⟨Z1188,Z2380,Z3946,Z1188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z1215 120),(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3954⟩,⟨(R Z401 u80 80),Z1536,(R u120 Z2842 120),Z4072⟩,⟨(R Z586 u28 28),Z1796,(R Z3208 u128 128),(R Z586 u28 28)⟩,⟨Z945,(R u120 (R u112 Z2054 112) 120),Z3756,Z945⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1277 121),(R (R Z2620 u49 49) u59 59),Z3979⟩,⟨Z475,Z1558,(R u121 Z2934 121),Z4109⟩,⟨Z654,(R Z1843 u44 44),Z3339,Z654⟩,⟨(R Z988 u81 81),(R (R Z2217 u105 105) u111 111),Z3866,(R Z988 u81 81)⟩⟩,⟨⟨Z141,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u120 Z2678 120),Z4021⟩,⟨Z510,(R u127 Z1597 127),(R u121 (R u114 Z2981 114) 121),Z4151⟩,⟨(R (R Z775 u80 80) u111 111),(R u101 Z1895 101),Z3515,(R (R Z775 u80 80) u111 111)⟩,⟨(R u85 Z1062 85),Z2264,Z3906,(R u85 Z1062 85)⟩⟩,⟨⟨Z184,(R u85 Z1493 85),Z2753,Z4047⟩,⟨Z541,Z1723,(R Z3102 u92 92),Z541⟩,⟨(R Z908 u50 50),(R u37 Z1959 37),Z3614,(R Z908 u50 50)⟩,⟨(R u21 Z1133 21),(R u112 Z2359 112),Z3929,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1220,(R u121 (R u114 Z2516 114) 121),Z3963⟩,⟨(R u65 Z434 65),Z1541,(R u120 Z2891 120),Z4077⟩,⟨(R (R Z590 u28 28) u44 44),Z1801,(R (R u127 (R Z3260 u111 111) 127) u128 128),(R (R Z590 u28 28) u44 44)⟩,⟨Z957,(R u57 (R u41 Z2070 41) 57),Z3789,Z957⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1312 u25 25) u28 28) u58 58),Z2641,Z3987⟩,⟨Z489,(R Z1577 u63 63),(R u121 Z2939 121),Z4117⟩,⟨Z671,Z1854,Z3436,Z671⟩,⟨(R Z1013 u28 28),(R (R Z2222 u105 105) u111 111),Z3879,(R Z1013 u28 28)⟩⟩,⟨⟨Z155,(R Z1388 u92 92),(R u120 (R u114 Z2685 114) 120),Z4027⟩,⟨Z516,(R u64 Z1622 64),(R u121 Z3028 121),Z4158⟩,⟨Z783,(R u101 (R Z1904 u69 69) 101),Z3524,Z783⟩,⟨Z1076,(R u112 Z2268 112),Z3913,Z1076⟩⟩,⟨⟨Z189,Z1507,(R u120 (R u114 Z2792 114) 120),Z4053⟩,⟨Z546,(R u114 Z1750 114),(R u121 Z3137 121),Z546⟩,⟨Z923,(R u101 Z1997 101),Z3641,Z923⟩,⟨(R u85 Z1166 85),(R u112 Z2367 112),Z3935,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u120 Z1224 120),(R u114 Z2591 114),Z3968⟩,⟨Z462,Z1545,(R (R u120 Z2906 120) u128 128),Z4090⟩,⟨(R (R Z614 u80 80) u92 92),Z1817,(R u64 Z3277 64),(R (R Z614 u80 80) u92 92)⟩,⟨Z970,(R (R Z2143 u44 44) u58 58),Z3830,Z970⟩⟩,⟨⟨(R u65 Z117 65),(R Z1335 u92 92),Z2647,Z3997⟩,⟨Z498,Z1584,(R u121 Z2973 121),Z4122⟩,⟨(R Z720 u80 80),Z1867,Z3465,(R Z720 u80 80)⟩,⟨(R Z1037 u92 92),(R u112 Z2255 112),Z3896,(R Z1037 u92 92)⟩⟩,⟨⟨Z160,(R Z1392 u92 92),(R u120 Z2690 120),Z4032⟩,⟨Z520,(R (R (R Z1655 u80 80) u92 92) u128 128),(R u127 (R u121 Z3038 121) 127),Z520⟩,⟨Z791,(R u101 Z1932 101),Z3569,Z791⟩,⟨(R u85 Z1104 85),(R u101 Z2311 101),Z3919,(R u85 Z1104 85)⟩⟩,⟨⟨Z288,Z1516,(R u114 Z2797 114),Z4059⟩,⟨Z551,(R u114 Z1755 114),(R u121 Z3150 121),Z551⟩,⟨(R u114 Z927 114),(R u112 Z2042 112),Z3661,(R u114 Z927 114)⟩,⟨(R u85 Z1171 85),(R u112 Z2371 112),Z3941,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1265 121),(R (R Z2615 u49 49) u59 59),Z3974⟩,⟨Z471,Z1551,(R (R u120 Z2911 120) u128 128),Z4103⟩,⟨Z619,Z1828,Z3323,Z619⟩,⟨Z980,(R Z2166 u105 105),Z3861,Z980⟩⟩,⟨⟨(R u65 Z127 65),Z1339,Z2667,Z4013⟩,⟨Z502,(R u127 Z1588 127),(R u121 (R u114 Z2977 114) 121),Z4130⟩,⟨Z747,(R u101 Z1889 101),Z3505,Z747⟩,⟨(R Z1041 u92 92),(R u112 Z2260 112),Z3901,(R Z1041 u92 92)⟩⟩,⟨⟨Z176,(R u85 Z1481 85),(R u101 (R u85 Z2736 85) 101),Z4038⟩,⟨Z529,(R u101 (R u65 Z1692 65) 101),Z3052,Z529⟩,⟨Z883,(R u101 Z1937 101),Z3577,Z883⟩,⟨(R u85 Z1109 85),Z2346,Z3924,(R u85 Z1109 85)⟩⟩,⟨⟨Z335,Z1529,(R u120 Z2838 120),Z4066⟩,⟨Z557,Z1765,(R (R Z3183 u58 58) u61 61),Z557⟩,⟨Z936,(R u112 Z2048 112),Z3679,Z936⟩,⟨Z1193,Z2395,Z3948,Z1193⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1216,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3958⟩,⟨(R Z403 u80 80),Z1537,(R u127 Z2849 127),Z4073⟩,⟨(R Z587 u44 44),Z1797,(R Z3210 u128 128),(R Z587 u44 44)⟩,⟨Z946,(R u112 Z2055 112),Z3763,Z946⟩⟩,⟨⟨(R u65 Z70 65),Z1288,Z2626,Z3981⟩,⟨Z478,Z1559,(R u121 Z2935 121),Z4111⟩,⟨Z660,(R Z1844 u44 44),Z3427,Z660⟩,⟨Z989,(R (R Z2218 u105 105) u111 111),Z3868,Z989⟩⟩,⟨⟨Z146,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u120 Z2679 120),Z4022⟩,⟨Z512,(R u127 Z1598 127),(R u121 Z2982 121),Z4152⟩,⟨Z778,(R u101 Z1896 101),Z3517,Z778⟩,⟨(R u85 Z1064 85),Z2265,Z3907,(R u85 Z1064 85)⟩⟩,⟨⟨Z186,Z1496,(R (R Z2776 u50 50) u56 56),Z4048⟩,⟨Z542,Z1727,(R (R Z3103 u92 92) u128 128),Z542⟩,⟨Z920,(R u37 Z1961 37),Z3616,Z920⟩,⟨(R u85 Z1156 85),Z2362,Z3930,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u120 Z1221 120),(R u114 Z2588 114),Z3964⟩,⟨(R u65 Z437 65),Z1542,(R u120 Z2897 120),Z4080⟩,⟨(R (R Z591 u28 28) u44 44),Z1808,(R (R u127 (R Z3261 u111 111) 127) u128 128),(R (R Z591 u28 28) u44 44)⟩,⟨Z967,(R u57 (R u41 Z2074 41) 57),Z3792,Z967⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1313 u25 25) u58 58),Z2642,Z3990⟩,⟨Z491,Z1580,(R u121 Z2941 121),Z4118⟩,⟨Z694,Z1855,Z3437,Z694⟩,⟨(R Z1014 u28 28),(R u112 Z2250 112),Z3881,(R Z1014 u28 28)⟩⟩,⟨⟨Z156,(R Z1389 u92 92),(R u120 (R u114 Z2686 114) 120),Z4028⟩,⟨Z517,(R Z1627 u28 28),(R u121 Z3029 121),Z4159⟩,⟨Z785,(R u37 Z1906 37),Z3563,Z785⟩,⟨(R u21 Z1077 21),Z2273,Z3915,(R u21 Z1077 21)⟩⟩,⟨⟨Z190,Z1511,(R u120 Z2793 120),Z4054⟩,⟨Z547,Z1751,(R u121 Z3138 121),Z547⟩,⟨(R u114 Z924 114),(R u101 Z2000 101),Z3653,(R u114 Z924 114)⟩,⟨(R u85 Z1167 85),(R u112 Z2368 112),Z3937,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z1226 120),(R u114 Z2592 114),Z3969⟩,⟨Z463,Z1546,(R (R u120 Z2907 120) u128 128),Z4093⟩,⟨(R (R Z616 u80 80) u92 92),Z1818,(R u64 (R (R (R Z3289 u48 48) u56 56) u63 63) 64),(R (R Z616 u80 80) u92 92)⟩,⟨Z971,Z2161,Z3854,Z971⟩⟩,⟨⟨(R u65 Z118 65),(R Z1336 u92 92),Z2655,Z4003⟩,⟨Z499,Z1585,(R u121 (R u114 Z2974 114) 121),Z4126⟩,⟨(R Z723 u80 80),Z1869,Z3488,(R Z723 u80 80)⟩,⟨Z1038,(R u112 Z2256 112),Z3897,Z1038⟩⟩,⟨⟨Z161,Z1393,(R u120 Z2692 120),Z4034⟩,⟨Z521,(R (R Z1656 u80 80) u128 128),(R u121 Z3039 121),Z521⟩,⟨Z794,(R u101 Z1933 101),Z3570,Z794⟩,⟨(R u85 Z1106 85),(R (R Z2325 u105 105) u111 111),Z3920,(R u85 Z1106 85)⟩⟩,⟨⟨Z308,Z1518,(R u114 Z2798 114),Z4060⟩,⟨Z554,(R u114 Z1757 114),Z3158,Z554⟩,⟨(R u114 Z928 114),(R u120 Z2043 120),Z3665,(R u114 Z928 114)⟩,⟨Z1182,Z2373,Z3944,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z1268 121),(R (R Z2616 u49 49) u59 59),Z3975⟩,⟨Z472,Z1552,(R u121 Z2930 121),Z4104⟩,⟨Z621,(R Z1839 u44 44),Z3325,Z621⟩,⟨Z982,(R Z2167 u105 105),Z3862,Z982⟩⟩,⟨⟨(R u65 Z128 65),(R Z1340 u92 92),(R u120 (R u114 Z2674 114) 120),Z4017⟩,⟨Z505,(R u127 Z1589 127),(R u121 Z2978 121),Z4131⟩,⟨(R Z771 u80 80),(R u101 Z1890 101),Z3508,(R Z771 u80 80)⟩,⟨(R u21 Z1052 21),(R u112 Z2261 112),Z3902,(R u21 Z1052 21)⟩⟩,⟨⟨Z181,(R u85 Z1482 85),(R u101 (R u85 Z2742 85) 101),Z4039⟩,⟨Z531,(R u101 (R u65 Z1698 65) 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z531⟩,⟨Z894,(R u101 Z1938 101),Z3578,Z894⟩,⟨(R u85 Z1110 85),Z2348,Z3925,(R u85 Z1110 85)⟩⟩,⟨⟨(R Z352 u69 69),Z1530,(R u120 Z2839 120),Z4067⟩,⟨Z558,Z1771,(R Z3205 u128 128),Z558⟩,⟨Z941,(R u120 Z2049 120),Z3689,Z941⟩,⟨Z1199,Z2400,Z3949,Z1199⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
