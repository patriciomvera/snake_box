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
private def s2612836 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 138553901154406) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 876603) (lf 14832738501) (lf 3162407)) (node (lf 112710479093893) (lf 1466419) (lf 14832738461) (lf 3178845)) (node (lf 47830433718279) (lf 33538661785629) (lf 2072813) (lf 136349643374616)) (node (lf 35736342732817) (lf 1859779) (lf 136905708339416) (lf 116560312827956))) (node (node (lf 10000375941) (lf 11879686309) (lf 1712273) (lf 3522863)) (node (lf 3422740499) (lf 1387137825643986964) (lf 1062977070576468132) (lf 3342703)) (node (lf 1261025489527685140) (lf 139101174472861) (lf 130857723298000) (lf 136349911810076)) (node (lf 12148088997) (lf 1630279) (lf 139104127525053) (lf 136351656640566))) (node (node (lf 11208351879) (lf 7449600047) (lf 9002984002601856041108) (lf 3244351)) (node (lf 29138736029701) (lf 1396149973036711958) (lf 9076870067985174806694) (lf 3391869)) (node (lf 10404369013426501148690) (lf 34638307647519) (lf 2007219) (lf 16912449566)) (node (lf 127005338443943) (lf 12101532526851584983048) (lf 3260675) (lf 704579))) (node (node (lf 110511187370119) (lf 106114751783081) (lf 16711884953) (lf 3162443)) (node (lf 99516071190661) (lf 12685107355) (lf 1908905) (lf 136349106503696)) (node (lf 990878240020267148) (lf 11806208975238779502624) (lf 16980549845) (lf 105564391079976)) (node (lf 97318121824421) (lf 745551) (lf 3277079) (lf 15772221512)))) (node (node (node (node (lf 1204359) (lf 16913358972) (lf 1204359) (lf 1204359)) (lf 1925293) (lf 5436465223) (lf 3375401)) (node (lf 11678113926) (lf 92484965266054652776169490) (lf 139103053652125) (lf 3318163)) (node (lf 47832446984211) (lf 95509714830349899919622172) (lf 16980484269) (lf 92369446043676)) (node (lf 303139) (lf 11953832472922519257092) (lf 8389615675) (lf 15772057652))) (node (node (lf 13221666949) (lf 12684992677) (lf 5839151123) (lf 3391797)) (node (lf 10403111059) (lf 103915996881045) (lf 1892455) (lf 3252619)) (node (lf 84122774184073) (lf 139100905906333) (lf 129757943038128) (lf 12080021534)) (node (lf 12148056197) (lf 56630687948871) (lf 1139548160517701820) (lf 109964048269376))) (node (node (lf 1122313) (lf 16040468655) (lf 188022327492630) (lf 3547567)) (node (lf 46732801187861) (lf 105015642742935) (lf 57731273269289) (lf 3342721)) (node (lf 12483518610) (lf 12953575611) (lf 2056419) (lf 12885426211)) (node (lf 127005875364007) (lf 128107668906183) (lf 3416479) (lf 876611))) (node (node (lf 110511187370117) (lf 11879702673) (lf 1810525) (lf 3342667)) (node (lf 117108525670533) (lf 12550824091) (lf 16712016073) (lf 92369177608216)) (node (lf 17044242358287) (lf 12953567420) (lf 16443416757) (lf 116559507521576)) (node (lf 97318121808009) (lf 1679555) (lf 3490073) (lf 126458065109076)))) (node (node (node (lf 1409359877) (lf 128655344124076) (lf 1712209) (lf 3522857)) (node (lf 114910844559501) (lf 12550856883) (lf 14832836817) (lf 3309923)) (node (lf 84022336846697872777953286) (lf 103916399665309) (lf 1957999) (lf 10469531676)) (node (lf 1351717) (lf 112713432342661) (lf 16980598971) (lf 12214362166))) (node (node (lf 4764803079) (lf 15906349229) (lf 51132995510293) (lf 3408183)) (node (lf 1220629) (lf 1098981675319574676) (lf 13208364209916567371814) (lf 3473785)) (node (lf 84122707067016) (lf 9298010295745849426076) (lf 811091) (lf 1597470)) (node (lf 56628003282983) (lf 109964519030918) (lf 137455464202430) (lf 12885778496))) (node (node (lf 40133852274697) (lf 16040583343) (lf 14564368585) (lf 3293509)) (node (lf 99516071190675) (lf 1107986125593821334) (lf 15638257865) (lf 92368640737296)) (node (lf 51131384602653) (lf 12819325111) (lf 1859763) (lf 14227767331)) (node (lf 1035927981531652230) (lf 7969930299079227113608) (lf 3211529) (lf 16643981379))) (node (node (lf 110512261243017) (lf 106114751766673) (lf 68725718556749) (lf 3424597)) (node (lf 7822122132367603810436) (lf 35738222026781) (lf 909419) (lf 10201096216)) (node (lf 18144022470681) (lf 1597507) (lf 2023655) (lf 15771959336)) (node (lf 8560081976655523119240) (lf 5436448837) (lf 3522845) (lf 15435874390)))) (node (node (node (lf 4630814725) (lf 4094009381) (lf 1712333) (lf 3309867)) (node (lf 936845489248256136) (lf 29140480991253) (lf 1892579) (lf 3457383)) (node (lf 100065692762246) (lf 106115557138589) (lf 16040911023) (lf 10469687324)) (node (lf 10773132750418740527108) (lf 14295867589) (lf 8389615677) (lf 12214517814))) (node (node (lf 10134560903) (lf 7449485359) (lf 1531274456545656852) (lf 3178813)) (node (lf 46732801122323) (lf 1499191) (lf 9076870068535266394310) (lf 3187075)) (node (lf 118757524684936) (lf 35738356211759) (lf 2023669) (lf 15435874334)) (node (lf 56628540203047) (lf 40136939708425) (lf 3187075) (lf 13422362691))) (node (node (lf 79791760605864921497911300) (lf 26941189333009) (lf 119311307448473) (lf 3375433)) (node (lf 117110136283283) (lf 8254890043) (lf 15638257833) (lf 116557896908816)) (node (lf 85837127663781805736230924) (lf 4362592317) (lf 2040053) (lf 16643981347)) (node (lf 10920940892388331929636) (lf 8560262142083443753096) (lf 3244303) (lf 116561655005256))) (node (node (lf 112709673787525) (lf 12953460905) (lf 14832804045) (lf 3408215)) (node (lf 47830433718291) (lf 35738221977629) (lf 1958123) (lf 10201251864)) (node (lf 35736342749209) (lf 811075) (lf 25233924200) (lf 105565196386356)) (node (lf 385069) (lf 5167947789) (lf 3178789) (lf 16912449622))))) (node (node (node (node (node (lf 1106053) (lf 16643981419) (lf 1106053) (lf 1106053)) (lf 10994736881380318609442) (lf 15906480325) (lf 3211559)) (node (lf 112711552966797) (lf 3691421747) (lf 16980353181) (lf 3277149)) (node (lf 47832447000599) (lf 68723570810925) (lf 1941709) (lf 138548666662936)) (node (lf 35736342700049) (lf 1613893) (lf 136905574121688) (lf 12080300084))) (node (node (lf 11074117765) (lf 12685025453) (lf 1728595) (lf 3277107)) (node (lf 10134659219) (lf 11363464594523139899412) (lf 1099005867595432100) (lf 3482023)) (node (lf 1261021641035644936) (lf 103915996946589) (lf 130857723297968) (lf 138548935098396)) (node (lf 11342749829) (lf 47834058006599) (lf 1139548161054703836) (lf 138550679928886))) (node (node (lf 11208417415) (lf 91277957943850287122137102) (lf 9003002017000365523092) (lf 3350935)) (node (lf 46730922074117) (lf 1396146124410372118) (lf 1908841) (lf 3416479)) (node (lf 10470252690) (lf 11732417495893935570990) (lf 2056439) (lf 11274616867)) (node (lf 100616656707719) (lf 12101532530700077023240) (lf 3293443) (lf 1597526))) (node (node (lf 110512261111943) (lf 11879702697) (lf 1117012018828214424) (lf 3244363)) (node (lf 117108257235077) (lf 16845873339) (lf 16712016073) (lf 85772107743256)) (node (lf 990895282651873428) (lf 106115691421873) (lf 16980549813) (lf 11274838056)) (node (lf 92919941079177) (lf 745539) (lf 3375385) (lf 136352864600136)))) (node (node (node (node (lf 1597575) (lf 138555109113976) (lf 1597575) (lf 1597575)) (lf 1532079) (lf 7449747535) (lf 3408169)) (node (lf 1187857) (lf 12282405043) (lf 1810649) (lf 3514795)) (node (lf 30238650327047) (lf 106115557187765) (lf 15906480301) (lf 98966515908636)) (node (lf 319523) (lf 11953868503918561476612) (lf 8255135803) (lf 136351522422836))) (node (node (lf 13221798021) (lf 11611185293) (lf 14295916691) (lf 3506485)) (node (lf 12013723795) (lf 134702859460757) (lf 57731273252903) (lf 3375481)) (node (lf 119307280507029) (lf 7084401006900703232156) (lf 1007715) (lf 12214255646)) (node (lf 810742502202318980) (lf 56630687883271) (lf 1139544861982818492) (lf 116561118134336))) (node (node (lf 22541666164743) (lf 12819226791) (lf 1540278906820018198) (lf 3178821)) (node (lf 46732801122309) (lf 855784546461073558) (lf 66527500509225) (lf 83572547584016)) (node (lf 1286173) (lf 106115691372719) (lf 2056403) (lf 548899)) (node (lf 127005875298439) (lf 119311039013061) (lf 3547567) (lf 1925187))) (node (node (lf 110512261111941) (lf 106114751766697) (lf 68725718605909) (lf 3178833)) (node (lf 117110136348821) (lf 9224227824150620029082) (lf 16712016041) (lf 98966247473176)) (node (lf 34636696870935) (lf 106115624304816) (lf 2040055) (lf 11274993704)) (node (lf 128104984289445) (lf 1925325) (lf 3522841) (lf 15772319828)))) (node (node (node (lf 4630585349) (lf 1417261) (lf 1513254010252525584) (lf 3162411)) (node (lf 792713258540826760) (lf 12282388627) (lf 14765719760) (lf 3342691)) (node (lf 100615582834835) (lf 139100906021045) (lf 1648378493627318350) (lf 13087506460)) (node (lf 29140078370853) (lf 14295834821) (lf 2056379) (lf 13087719478))) (node (node (lf 4764917767) (lf 15906218125) (lf 1531274456545771588) (lf 3473719)) (node (lf 15944596496403) (lf 1098977826827436180) (lf 13208337187768711561254) (lf 3506553)) (node (lf 972861642219094152) (lf 1564735) (lf 811059) (lf 13422362654)) (node (lf 30239321546759) (lf 126457193447558) (lf 8389599297) (lf 15772155968))) (node (node (lf 40134926016521) (lf 16040452239) (lf 16711885013) (lf 3342661)) (node (lf 117108257235091) (lf 1107989974220062870) (lf 15638257833) (lf 9664225296)) (node (lf 51129237020685) (lf 12819292335) (lf 1728691) (lf 704547)) (node (lf 1384489) (lf 8560226109437932765320) (lf 3326217) (lf 16644595832))) (node (node (lf 1155085) (lf 12953460909) (lf 51132995575837) (lf 3490133)) (node (lf 7822230220957683957892) (lf 68723570860085) (lf 876643) (lf 13087473688)) (node (lf 18144022470673) (lf 565315) (lf 2023607) (lf 136350717116456)) (node (lf 1044928033423917192) (lf 6241787981) (lf 3522847) (lf 876630)))) (node (node (node (lf 10000343173) (lf 3020201997) (lf 14027432081) (lf 3326251)) (node (lf 936845489248239752) (lf 33538661720085) (lf 15637979301) (lf 3506535)) (node (lf 1253401) (lf 139101174472885) (lf 1958063) (lf 126454307012636)) (node (lf 99517413531813) (lf 117111747289221) (lf 68727731888189) (lf 126456051843126))) (node (node (lf 11208302727) (lf 4228243495) (lf 9003002018649834406084) (lf 3277117)) (node (lf 15944596496389) (lf 34638307680279) (lf 9076870068535266394278) (lf 3219847)) (node (lf 118757524668552) (lf 35738356211743) (lf 2056437) (lf 876574)) (node (lf 88859811120685952352403462) (lf 57729259970569) (lf 3195139) (lf 13423370312))) (node (node (lf 84122371432583) (lf 35737416605737) (lf 136903762026649) (lf 3457353)) (node (lf 86321931657349) (lf 8254906427) (lf 128108608430249) (lf 9664380944)) (node (lf 86322065875085) (lf 35738221944865) (lf 16712114389) (lf 16912449571)) (node (lf 10920940888539839889416) (lf 647245) (lf 3522833) (lf 13422477384))) (node (node (lf 95118293082253) (lf 11879653521) (lf 16980353237) (lf 3473751)) (node (lf 30238650343447) (lf 68723839311925) (lf 1925347) (lf 126454038577176)) (node (lf 35736342749201) (lf 1614019) (lf 136905775456473) (lf 12080144436)) (node (lf 483373) (lf 14027432133) (lf 3227941) (lf 15435915366))))) (node (node (node (node (node (lf 1204357) (lf 16644923512) (lf 1204357) (lf 1204357)) (lf 1433773) (lf 15906611405) (lf 3227943)) (node (lf 774704907479523460) (lf 3959857203) (lf 121510330736797) (lf 3293533)) (node (lf 30238650327059) (lf 68723570810909) (lf 1941677) (lf 10469228572)) (node (lf 10625612834976808796176) (lf 46734412161093) (lf 2056315) (lf 126455917625396))) (node (node (lf 13221601413) (lf 11879686285) (lf 5839167571) (lf 3309875)) (node (lf 10403094675) (lf 1387141674136010772) (lf 1099008066618687652) (lf 3359091)) (node (lf 1261025489527685128) (lf 139100905971885) (lf 130857723101360) (lf 286750)) (node (lf 99517413499013) (lf 56630687899719) (lf 1139548161054703804) (lf 12885450816))) (node (node (lf 13355901063) (lf 11879702695) (lf 9003002018649834291348) (lf 3375425)) (node (lf 46732801155093) (lf 1396149973036613654) (lf 66527500755017) (lf 3441021)) (node (lf 12483526811) (lf 11732412989545260630046) (lf 2023651) (lf 12080021539)) (node (lf 127005875314855) (lf 12101532530700077006856) (lf 3326211) (lf 15435874371))) (node (node (lf 84122371432581) (lf 106114751783057) (lf 8255152219) (lf 3260747)) (node (lf 117110136316053) (lf 12819325083) (lf 16712016041) (lf 10200793112)) (node (lf 990895282651873420) (lf 106115624304816) (lf 2007253) (lf 13087604776)) (node (lf 128104984289447) (lf 876635) (lf 3408153) (lf 138551887888456)))) (node (node (node (lf 1597587) (lf 1925295) (lf 7449731143) (lf 3457321)) (node (lf 82209907429028706310520840) (lf 12550840499) (lf 1810641) (lf 3162467)) (node (lf 47832447049751) (lf 106115557187741) (lf 16980484301) (lf 100066027552796)) (node (lf 417827) (lf 117111747322053) (lf 13946297033705294348346) (lf 138550545711156))) (node (node (lf 7231862348606289805445) (lf 15906218149) (lf 116562394103954) (lf 3522869)) (node (lf 14161207443) (lf 846776247694688404) (lf 56631493189671) (lf 3408249)) (node (lf 119307280507017) (lf 9298023808194401697964) (lf 1007699) (lf 12885426206)) (node (lf 1368103) (lf 98531217785703672605851654) (lf 2023615) (lf 12885606464))) (node (node (lf 22541666164741) (lf 11745419407) (lf 188022327394326) (lf 3227973)) (node (lf 83417800140907063963435012) (lf 1107989974220161190) (lf 1908967) (lf 9663922192)) (node (lf 51129237069845) (lf 12953575607) (lf 2056371) (lf 1597475)) (node (lf 819750800968704134) (lf 114912455598217) (lf 3383707) (lf 1597547))) (node (node (lf 92919001391241) (lf 97318390276241) (lf 51133398294557) (lf 3375445)) (node (lf 117110136283269) (lf 1548349) (lf 15638012073) (lf 100065759117336)) (node (lf 34636696838159) (lf 12953567408) (lf 16712130791) (lf 126455112319016)) (node (lf 792726454291169416) (lf 15705145538) (lf 3244315) (lf 136353669906516)))) (node (node (node (lf 2483200005) (lf 3288703013) (lf 14027432137) (lf 3244331)) (node (lf 936828446616682632) (lf 1482805) (lf 1859683) (lf 3359079)) (node (lf 100615582834823) (lf 139100906021021) (lf 1648378493627121710) (lf 109961632350236)) (node (lf 29139809902597) (lf 117111478853765) (lf 2072701) (lf 109963377180726))) (node (node (lf 4765048839) (lf 1433647) (lf 1531274456545771540) (lf 3506487)) (node (lf 29138736029715) (lf 9002857884217955877012) (lf 13208364209916567142438) (lf 3539321)) (node (lf 118757524684948) (lf 35738356244535) (lf 679987) (lf 14227767326)) (node (lf 56628540153895) (lf 1646665) (lf 25770819648) (lf 136352327729216))) (node (node (lf 40134926082057) (lf 1450033) (lf 14564368537) (lf 3162439)) (node (lf 99516339626131) (lf 9076653868811560468630) (lf 16712016103) (lf 13087408144)) (node (lf 51131384569877) (lf 864796144299327662) (lf 9224480056518695862450) (lf 15435874339)) (node (lf 22542605918217) (lf 8560262138234951729288) (lf 3178765) (lf 16912449603))) (node (node (lf 9887797121270329483268) (lf 11879686289) (lf 68725718556701) (lf 3539285)) (node (lf 1237015) (lf 68723570860061) (lf 1007723) (lf 109961363914776)) (node (lf 35736342749213) (lf 581699) (lf 16577781943) (lf 138549740404776)) (node (lf 1044931881915957384) (lf 6241755205) (lf 3211553) (lf 1925206)))) (node (node (node (lf 11074084997) (lf 7315234853) (lf 14027432081) (lf 3391789)) (node (lf 1204243) (lf 1387141674136125476) (lf 1099008067021586628) (lf 3539303)) (node (lf 13745439023113) (lf 106115557073053) (lf 16040911023) (lf 10469859356)) (node (lf 11611218085) (lf 14295801989) (lf 8389369917) (lf 12214689846))) (node (node (lf 13355786375) (lf 3154436111) (lf 8117540287063797563540) (lf 3309885)) (node (lf 29139004497941) (lf 30239992635415) (lf 9076843046387410583718) (lf 3309947)) (node (lf 32437673631771) (lf 35738356146207) (lf 2007267) (lf 1925150)) (node (lf 100617059377319) (lf 12101532530700077023300) (lf 3227907) (lf 14227767363))) (node (node (lf 92918464454791) (lf 26941055115281) (lf 16711885001) (lf 3490121)) (node (lf 99516339658901) (lf 8254873627) (lf 2040041) (lf 126453501706256)) (node (lf 103914386137229) (lf 4362575921) (lf 16712114357) (lf 98967321215016)) (node (lf 10920940892388331929608) (lf 745549) (lf 3178773) (lf 126457259802696))) (node (node (lf 112710479126669) (lf 12953460881) (lf 14832803997) (lf 3490135)) (node (lf 47830836387863) (lf 35738221912093) (lf 2056427) (lf 10201423896)) (node (lf 18143888220177) (lf 1630403) (lf 136905708437736) (lf 13087703092)) (node (lf 876589) (lf 14832771277) (lf 3309861) (lf 15772467302))))) (node (node (node (node (node (lf 1597573) (lf 16912449643) (lf 1597573) (lf 1597573)) (lf 1532077) (lf 8707854109071898083468) (lf 3326247)) (node (lf 9961593105863934074886) (lf 3557187603) (lf 139103053717661) (lf 3342685)) (node (lf 47830836371475) (lf 68723570745373) (lf 16980484301) (lf 10469269532)) (node (lf 10625612834976674545680) (lf 46734143692805) (lf 8389615707) (lf 12080472116))) (node (node (lf 11074183301) (lf 15906250925) (lf 6107619411) (lf 3375413)) (node (lf 14161191059) (lf 103915996995733) (lf 1099008067021340836) (lf 3391859)) (node (lf 1261025489527668744) (lf 139100905971869) (lf 130857454665904) (lf 11274616862)) (node (lf 12148121765) (lf 47833655336967) (lf 1139548161054572732) (lf 13087801408))) (node (node (lf 13356032135) (lf 12819243183) (lf 188022327492678) (lf 3522881)) (node (lf 46731190509573) (lf 11437260579116744491030) (lf 66527500754985) (lf 3383707)) (node (lf 102265051635858) (lf 106115691405495) (lf 2023603) (lf 12214255651)) (node (lf 127004935774343) (lf 119311039013063) (lf 3350935) (lf 15436636262))) (node (node (lf 92919001325701) (lf 12953460911) (lf 8255135771) (lf 3293515)) (node (lf 99516339626117) (lf 16845889723) (lf 15638012073) (lf 10200834072)) (node (lf 990895282651824268) (lf 106115624304816) (lf 2007221) (lf 109962437656616)) (node (lf 128104447402121) (lf 12175328519692063703106) (lf 3473689) (lf 14227783764)))) (node (node (node (lf 106662426886276) (lf 1925307) (lf 5302181903) (lf 3506473)) (node (lf 82209907429036952849072140) (lf 12148170899) (lf 1777873) (lf 3228003)) (node (lf 47832446984199) (lf 139101174472891) (lf 16980484269) (lf 105563585773596)) (node (lf 811043) (lf 13758963909) (lf 2072827) (lf 105565330604086))) (node (node (lf 1105927) (lf 12684992653) (lf 1744981) (lf 3359031)) (node (lf 12013756563) (lf 1098981675319574692) (lf 13208364209916567371846) (lf 3449251)) (node (lf 119307280490633) (lf 9298023808194401632412) (lf 1007667) (lf 548894)) (node (lf 30239724216359) (lf 127007083520135) (lf 1958079) (lf 126456722931776))) (node (node (lf 22541666230281) (lf 16040452263) (lf 1540278906820018198) (lf 3260741)) (node (lf 86321931657363) (lf 1107989974220161174) (lf 16712016103) (lf 9663963152)) (node (lf 51129505521685) (lf 12953575599) (lf 1859795) (lf 13422362659)) (node (lf 1035923583082487942) (lf 8560262142083443769540) (lf 3178761) (lf 1925315))) (node (node (lf 110512261177481) (lf 11879686313) (lf 68725718605853) (lf 3391829)) (node (lf 6641530511650192507012) (lf 35738222026805) (lf 136904835670185) (lf 105563317338136)) (node (lf 10551816850933027127310) (lf 12953551024) (lf 16712130743) (lf 11275165736)) (node (lf 1044931881915957412) (lf 1679437) (lf 3391773) (lf 138552693194836)))) (node (node (node (lf 4630683653) (lf 4094042157) (lf 14027432137) (lf 3260715)) (node (lf 936845489248256140) (lf 33538661834773) (lf 13060772241828601151522) (lf 3408231)) (node (lf 83573018345606) (lf 106115557138605) (lf 1958119) (lf 116558702215196)) (node (lf 10773096719422698307588) (lf 13490495621) (lf 8389615709) (lf 116560447045686))) (node (node (lf 9597689991) (lf 3288719399) (lf 1531270608053633044) (lf 3522871)) (node (lf 46731190509587) (lf 1098981675319459988) (lf 128108608413863) (lf 3162491)) (node (lf 972861642219094152) (lf 35738356244511) (lf 1666398938913718322) (lf 704542)) (node (lf 56627600613383) (lf 44535120453701) (lf 3162371) (lf 138551351017536))) (node (node (lf 79791760533807327459983364) (lf 35737416622121) (lf 136903762026697) (lf 3342663)) (node (lf 117108525670547) (lf 4228358203) (lf 15638257865) (lf 109960827043856)) (node (lf 85837127663781805736280076) (lf 1581121) (lf 16980582645) (lf 1925155)) (node (lf 57727112241189) (lf 8560262142083443769480) (lf 3244301) (lf 16913031292))) (node (node (lf 9887797121271134789636) (lf 106114751733905) (lf 12839492372788972978204) (lf 3359063)) (node (lf 30238247673875) (lf 35738221977645) (lf 1941739) (lf 116558433779736)) (node (lf 18144022437905) (lf 680003) (lf 2039929) (lf 100067638165556)) (node (lf 1044931881915941000) (lf 7315497029) (lf 3244321) (lf 16643981398)))) (node (node (node (lf 13221568645) (lf 90673421238059478307602444) (lf 1712329) (lf 3522861)) (node (lf 1543675923) (lf 1387141674136125460) (lf 1099008067021586596) (lf 3285391)) (node (lf 10330320810210796666888) (lf 139101174472877) (lf 15906709713) (lf 15771861020)) (node (lf 99517145063557) (lf 7822338331541218279556) (lf 14020088513050138345532) (lf 15772074038))) (node (node (lf 10134610055) (lf 4228243471) (lf 9003002018649834406036) (lf 3162431)) (node (lf 46731190542357) (lf 1396149973036711974) (lf 9076870068535266164902) (lf 3342715)) (node (lf 10404369013426366930962) (lf 34638576148511) (lf 2007251) (lf 16643981342)) (node (lf 96218610196615) (lf 12101424440460528091144) (lf 3252619) (lf 14228676692))) (node (node (lf 92919001325703) (lf 35737416572945) (lf 14564270233) (lf 3539273)) (node (lf 117108525703317) (lf 12819341499) (lf 1908937) (lf 15771762704)) (node (lf 846763051944411276) (lf 4362477601) (lf 2072821) (lf 100066832859176)) (node (lf 10920940892388331913224) (lf 876621) (lf 3211543) (lf 13422649416))) (node (node (lf 112711552868493) (lf 7084346957107568115856) (lf 16980353229) (lf 3539287)) (node (lf 30238247673863) (lf 68723839311901) (lf 1941613) (lf 15771828248)) (node (lf 35736342732825) (lf 1728707) (lf 136905708437720) (lf 109963242962996)) (node (lf 483375) (lf 15906513101) (lf 3326245) (lf 136354877866086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4a2c6c4f50b19 0xada165c2cb0a8e 0xc8c156c2ad0a82 0xb3a0d2c0e7034a) (w 0x67c15642d38516 0x1094224480d81ce 0xd241a78210901f 0x173433b844c9023)) (q (w 0x205609285e31027 0x16a62d5853b0b51 0xa0c2d5c0c5053d 0x206618c82b0902f) (w 0x196440dc6c70ced 0x2076363862e8cb3 0x484160881f8bc6 0x1b02410c0c50506))) (q (q (w 0x93c16a46c18d86 0xca410883530b62 0x129a411c5a9062a 0x12ea250c4a10a7a) (w 0x482253c5470aa2 0x14042d148258206 0x59c1708148904f 0x206c2f1482982c2)) (q (w 0x20b629a84489057 0x10f6222853f0879 0x111608682830581 0x20be2b0858f0b45) (w 0x112a418c4250869 0x20d62128833821a 0x20de07683950881 0x20e62ae85631015)))) (q (q (q (w 0x7ca41dc5430b45 0x117c3f1483d8342 0x117437a483f88c2 0x17ba420c83f0e02) (w 0x163c2d345ef8d86 0x19dc363866c9087 0x160c29c85808cef 0x160e22a87688b03)) (q (w 0x211618d85631085 0x111c423c677086d 0x1a9429b4849884a 0x13bc2c046a58b9a) (w 0x163c19285a689df 0x1a64351867a9097 0x213e40e8626909b 0x1272428c6c30cdd))) (q (q (w 0xb740a0485389ce 0x1abc33842dd88ce 0x19c622f87a888cf 0x442357c58f0b49) (w 0x13a42c045df8bbe 0x1c2c072871689d3 0x215e135821090ab 0xafa42cc56b0af9)) (q (w 0x10f211fc23f047a 0x9e41b7485b871a 0x217e20f849290bb 0xa82430c45f0e29) (w 0x14042d448638506 0x1864344866690cb 0x15fa333c20307ce 0x9e41b348678ade))))) (q (q (q (q (w 0x21ae0cd82ac90d3 0x21b6280851b0a45 0x21be2b1831b0b4d 0x186e10185c70c35) (w 0x21c631486c30d59 0x169a439c573059d 0x1e0243ac3270ac6 0x215642a80dd01be)) (q (w 0x18a243bc2210421 0x1f4c00748798d86 0x21ee28385a88fa7 0x21f6339868b0c55) (w 0xb2a43fc3270561 0xd441084881837a 0x19ce34586729107 0x148a34ac6c70d29))) (q (q (w 0x15cc16846c78a02 0x186630c8202910b 0x21d2443c56b0afd 0x10041f648758906) (w 0x15042d148898926 0x9e41b648239046 0x142413785289117 0x1cc6398800e911b)) (q (w 0x223e145856310fd 0x2246276827903e9 0x1102449c32106dd 0x1b0c30548958726) (w 0x36c09d460b8c52 0x113c2e5867e912f 0xe4c251444f8c6e 0x156c22b88949133)))) (q (q (q (w 0x227602986ca9137 0x430a86a90b79 0xc4c1928210913f 0x228e14582b29143) (w 0xafa452c55b0af9 0x1f404a48a78506 0xc5419482109153 0x17162e385c4862b)) (q (w 0x18d42e3c68b0cf9 0x16e432583889157 0x22be1f38661115b 0x1baa458c2910421) (w 0x15b42be48b385a6 0xd1c1b444b7896e 0x12de2ac84b6916b 0x111a45bc2ed06d5))) (q (q (w 0x142c1f648b9884a 0x148245dc37d0a46 0x15f2113c527044e 0x164c10848bd8ab2) (w 0x22ae45582c2917f 0x183c32ec68b0cb9 0x17aa460c1dd0786 0x2fc38545eb8b96)) (q (w 0x23162ae857c9187 0x2233c4670d89 0x12722dec5bf0b7a 0xa2c15745bf8ab2) (w 0x18462e586108d8b 0x172c31b48c783ba 0x23260e082108c6f 0x18b2465c0c510c5)))))) (q (q (q (q (q (w 0x227c10145cb8b96 0x227e0d386c48c5b 0xf9a30ac6150405 0xc2c10846638cc6) (w 0xc8c1888210919b 0x23463d9870f119f 0x18a631486c30bc9 0xa82469c2290561)) (q (w 0x1a8c32d48d5818a 0x230e06288c28cb7 0xb1246bc50f093d 0x21442f248d981f6) (w 0x16e42db800091b7 0x172433784348b73 0x237640d86268b93 0x16da306c6a30c19))) (q (q (w 0x112a2dbc001115a 0x109408188251056 0x237e455844a915b 0x16c2470c1030506) (w 0x13f445f48e3869a 0x10d446d8120917f 0x239e46d843491cb 0x10ca474c04f0db5)) (q (w 0xcec16248eb8706 0x23be2c785b091db 0xa82478c0fd0e55 0xa0c16148f38c52) (w 0x23de1ce84a291eb 0x17362e6862f0585 0x110a317c07b012d 0xe7421e48f9873a)))) (q (q (q (w 0x23f61c983d891f7 0x23fe21582930aa9 0x24063c781c50ec1 0xcb2481c0490261) (w 0x1c409d490585c2 0xb1e22782c6920f 0xaca466c3171199 0x2b421649098352)) (q (w 0x2436427829e9217 0x243e29383ff0a45 0x772488c24d0111 0x1174274491380aa) (w 0x245e26e857c922b 0x242c2aa49198ade 0x242e27e84fb0f9e 0x246e2b784dd1189))) (q (q (w 0x233248ec5591231 0x247e1b6836904ca 0x20c2490c0bf0e19 0x249605f892388ea) (w 0xda41b782711021 0x24a6133836c924f 0x15fa495c4750869 0x15f2496c55b08a6)) (q (w 0x45a26ac56d09aa 0x842497c0050006 0xdb41b48223061a 0x203c33b84349263) (w 0x15402786d69267 0x24de07e8734926b 0xc36186831d0421 0x89449cc14902bd))))) (q (q (q (q (w 0x9cc1b7422586de 0x239e473811e9277 0x24f625a884d0895 0xf6249fc0fd0e59) (w 0x15642bf4941883e 0x196632c83c09287 0x112a4a2c03b0271 0x10941d288310cee)) (q (w 0x4ec00e82b29063 0x13742c0494781c2 0x12ca4a5c4611293 0x19f4299868b0d36) (w 0xdbc1a5830c8cfb 0xc3445a494d86da 0x253413982670422 0x253613388cc916b))) (q (q (w 0xb1e225867d058d 0x124a33ec3171275 0x119c2cf493b882a 0x1a66351869888cf) (w 0x1a8e20c84810925 0xb3c1228115039d 0x3d4168494f859a 0x254e267858092a3)) (q (w 0x255609c801b0269 0x8424abc24506d9 0xdbc1a3834b04e6 0x156426a495986d2) (w 0x257640d86aa92b7 0x257e20f84df0a4d 0xb324b0c3470421 0xab24b1c573069a)))) (q (q (q (w 0xb4a4b2c01b003a 0x1f724b3c5750146 0x16924b4c4cb098e 0x1334291496b8a02) (w 0x21de123887692db 0xac415b828d06de 0x3744958720856f 0xf425e496f8162)) (q (w 0x25ce072844092e3 0xaba4bac01f0945 0x13024bbc53d0aa2 0x15c44bcc4990a2e) (w 0x14f42a882b292f7 0x17162e2800092fb 0xb324bfc33306d1 0x219a4abc34b12ae))) (q (q (w 0xd2c46648678aba 0x24224c0c36f06da 0x6a415649098ace 0x107c26f85289307) (w 0x1b0c33c8446930b 0xd4c441466f8cde 0x261e28885b09107 0xd4c2d8824f0599)) (q (w 0xb424c4c5730b1e 0x92e14582d30496 0x262e2a185910422 0x14924c6c57505a5) (w 0x234c159498f8a06 0x2646070890891a7 0xb2a323c6490c8d 0x220c1694993848a))))))) (q (q (q (q (q (q (w 0x168c2488524932b 0x26562b989948923 0x265e1a6857305a5 0x266614589891141) (w 0xf5a4cdc8bf0b61 0x24a4cec41f09ae 0xb324cfc03b0082 0xc3c10849a18086)) (q (w 0x32449549a3863e 0x8141058330934b 0x268c12488ee934f 0xd2c4c9836c8493) (w 0x24ce21289329327 0x111a4d4c01f0881 0x15bc4a149ab874a 0x17ce32485f29287))) (q (q (w 0x1e8a4d6c3af1339 0x25624d7c741021a 0x12924a6c981129a 0x16924c0c5a30a92) (w 0xac415b854d09ee 0x1e6a15bc31b06d2 0x4624d8c739021a 0x24424d9c28b051e)) (q (w 0xdf41d949118082 0xec61be83b08767 0xe7a216c37f0859 0x1574362439f86f6) (w 0x26de2b782d2936b 0x2062451c55d1145 0x62c0dd481981ba 0xa260c682888377)))) (q (q (q (w 0xe221c5c3730715 0xdd41d6438986e6 0x14562788514875b 0x125a289c4f10a25) (w 0x6240cb449789e6 0x6660c48198832f 0x2262425c5631095 0x157c46b48998aca)) (q (w 0x23de2b288f691af 0x23b24b9c56912e5 0x157c4c048ed821a 0x22261bd88889303) (w 0x89245dc2091175 0x163c4114225840e 0x170e2e180009047 0x22ddc5bb0001))) (q (q (w 0x184c10140018b82 0x80e30b82028b83 0x87a309c61d043d 0x1884121421f8c3e) (w 0x185e31182888487 0xf9a144c6250511 0x19941f3461d8cc2 0xf9e33483e68c3f)) (q (w 0x125a310c68f092d 0x1a4424b46238d26 0x125e34684968c4b 0x163229bc6a70a6d) (w 0x1af42c646618d7e 0x163635b858c8ccb 0x14da309c6c30c25 0x1a2c2f445378d86))))) (q (q (q (q (w 0x17c632485f08bd3 0x87a2edc6490bb5 0x1924121421f8c92 0x18fe35c863e8487) (w 0x1952300c6b90c01 0x1ae42e046498d72 0x187635c861c8b83 0x163224bc6b9092d)) (q (w 0x1aec2dd458d8d72 0x17ee35485fa8b77 0x1932302c6a90c09 0x1aa4310464d8d52) (w 0x193e34f864e8c43 0x80a000c69f0001 0x1a7c30f42038d3e 0x194634486508c3f))) (q (q (w 0x170a32ac6890d09 0x190c2ff45c38d12 0x181e32186068bff 0x3a2e9c6430ba5) (w 0xdfc00746438f9e 0xdee1bd800e86ff 0x3a334c74d001d 0xdc400746858f9a)) (q (w 0xdf61be800e86e3 0x3a1c0c381001d 0x1d9400743e987d2 0x1a2e3dd800e8d13) (w 0x3a346c7bf001d 0x1f5c007468f8f4e 0x1a4e3e1800e8d23 0x3a34fc793001d)))) (q (q (q (w 0x1bcc00746a78f8e 0x1ade3be800e8d53 0x3a35cc6d5001d 0x341f6400f8e26) (w 0x1e00383ec801b 0x188a005c00b07d9 0x63c31243ed831e 0x125e0c784968c47)) (q (w 0x922310c18f0c41 0xc74112424986c6 0x18962b98822844b 0x1aee08a81130d1d) (w 0x18b235ec0611359 0x23f235fc287050a 0x1b5620f86c389be 0x1c005800d0fa5))) (q (q (w 0x44c1bd46f3900a 0x44c3e94713822a 0x434160474d822a 0x15d425e47658676) (w 0x9bc195477d838a 0x16a42d185290b22 0xcae270855f0a02 0x127c1468505065d)) (q (w 0x159c4be82ad0566 0x2692197c4e10342 0x19be1d284250cde 0x1e4e28184190a41) (w 0xaca3d3c871053d 0x21ca3ddc1a1051e 0x13b41eb47bf9106 0xe943c247c3883e)))))) (q (q (q (q (q (w 0x145c29147c78efe 0x16f23e7c4d90f9b 0x11242268429074e 0x208e0cf82b28faf) (w 0x21c6399833b0f29 0x7cc166835110ed 0x145c26c84a703ea 0x111247ec1c50ae6)) (q (w 0x243619d8283121a 0x12ec28281c1117d 0x15c428b87cf0b62 0x12ea4d6c4e10932) (w 0xd3c1b649b9838a 0x2582124c9a30492 0xdbc1b4826504e2 0x26ee1a5836c92c3))) (q (q (w 0xb42124c24906d1 0x9c157499f933e 0x49c46d8438937b 0x6c40db862c8873) (w 0x9c41328210937f 0x3de07b85bc84cb 0x9c60c5818903b1 0x99640282650dc1)) (q (w 0x7624e0c60d0d61 0xd3439549c38376 0x271607d81248e57 0xdc24e3c1b50965) (w 0x1a3a4e4c0d901da 0x272e003800b001a 0x3da4e6c1b30585 0x3ec16040f781fe)))) (q (q (q (w 0x5960a4816481ff 0x10ca41bc569106d 0x1aba4e7c37706e6 0x187433545098a12) (w 0x274614582b08cd7 0x93e27c824f1141 0x76a4e9c5330965 0x49a4eac18b0312)) (q (w 0x1ad24ebc04d0186 0x15e409289d98bd6 0x277628b852693b7 0x1b124efc05503b5) (w 0xdea4f0c5630636 0x197435949e38056 0x272e3d989ca93cb 0x1ac24f3c0fb0585))) (q (q (w 0x1422358c5790d32 0xb52192c563064a 0x96c30c4509835a 0x72425d425784ae) (w 0x2c34949e98a32 0x27ae3fa800d000e 0x76a1e8c38d07a1 0x20444cd49ed835a)) (q (w 0x27424cdc27304ce 0x27be2b4831901d6 0x243a4f8c27d06d5 0x266c4f9c4d70a2e) (w 0x16442d249f58a2e 0x27e600589e293ef 0xb124fdc6370d39 0x10da40fc125103e))))) (q (q (q (q (w 0x99c10849fd90a2 0x36422049ff84e6 0x26f64de82b09403 0xac234ec5eb0d39) (w 0x1cda501c0eb119e 0x273c3de4a0581f6 0x3ec19d82c0940f 0xce40dc82be9413)) (q (w 0x102c20484ae8373 0x28360de82cc9417 0x12de25c84b70975 0x17840884a0f8ad6) (w 0x115c27441118002 0x1a4070813a88af 0xade2b182b689d3 0x209a2f0c57311dd))) (q (q (w 0x15cc1244a118abe 0x14b42cf4249869a 0x284e23085808a5b 0x24c61a689931261) (w 0xdb44c9c5051021 0x145c4cd4a158a46 0xec4b84a178ae2 0x2866281852892e3)) (q (w 0x4ea50ac5171429 0x1841bf406580ca 0x19f440883689437 0x287e086880e943b) (w 0x28863b384c50ed9 0x288e09a80390275 0x245a512c97d0945 0x69c24f4a278aae)))) (q (q (q (w 0x126424f4a298a0a 0x28b61c9843c9457 0xa2c2b789a1136d 0x28be1d2844c9343) (w 0x15fa518c043039d 0x121c421457f8ab6 0x126425b44878642 0x171225bc56d099e)) (q (w 0xf9c3eb80f90202 0x20ec48b4a338cc6 0x12ca41dc5590a02 0x39c4844a35909a) (w 0x28e62298948946f 0x14a251dc245039d 0x156448b4a3d883e 0x227e191889e922f))) (q (q (w 0x28fe0c5818d057d 0x1b4a520c1030895 0x104421083bf00a2 0x21da1dfc37306ea) (w 0x290e1b7836905ca 0x1cbc02781771389 0x1aaa369c27d0da6 0x19c44b49c5903a)) (q (w 0xac414789e2912f 0x2f40904a45855a 0x29260528370948f 0x292e1bb83751481) (w 0x2922526c87d053d 0x11443dc4a4981c6 0x1aac2bc4a4f898a 0x1f02529c81b14a3)))))))) (q (q (q (q (q (q (q (w 0xbe43884a559482 0x1dec0748283053e 0x2c405289c906e2 0x295e20f87b89393) (w 0x29661ba88350f81 0x20ce1bb83751065 0x20a252dc1a10559 0x50c0038a5d8102)) (q (w 0x297e00687cb06e2 0x19c1e084cb0ec5 0x29861b983750092 0x1f2c249841914bd) (w 0x298e2af85a294bf 0x1f54532c58f1421 0x12ea533c7a50b66 0x1f3c24f8a6983c2))) (q (q (w 0x157c24c85710a2e 0x132c26287630f8a 0x1ab428085790986 0x50a535c9cf10a2) (w 0x50e241847f001a 0x29b63e585b30faa 0x19de4198677139d 0xdc24e7c72f0f82)) (q (w 0x299a537c00d000e 0x25aa533c7a514da 0x29c63ea896b8abe 0x1cba539ca430559) (w 0xa7a52cc7bd14b2 0x206c52c4a758192 0xdcc1bb84330cda 0x273a52cc7bd08d2)))) (q (q (q (w 0xc640a349cf88d2 0x115409a4a7785c2 0x296253dc0a914f3 0x1ee253ec79108aa) (w 0x196c0348a6194c2 0x3d4225867b0276 0x29f41b8837706ea 0x29645248a7b14f2)) (q (w 0x15e252cc7c10f22 0x132c1e04a7b93ca 0x6aa53ec37306ea 0x111c3e04a7f845a) (w 0x1aac40d837706ea 0xdc4034813a9503 0x4ec054837114c2 0xdd44e34a61826a))) (q (q (w 0xfec53749c786f2 0x1f2c22a8493087a 0x196c5304a499492 0xddc1ba84470cf6) (w 0x524281800c94c3 0x123e172848f0a52 0xdb2541c41914dd 0x132c3b18279091e)) (q (w 0x130c3e5845f0f72 0x29840588848891f 0x1ef41b98375091e 0x2a043e085791492) (w 0x2772247ca5914ce 0x1ee43e2841f142e 0x15e426184cb098e 0x1f04520881b0d56))))) (q (q (q (q (w 0x1f2c1ba81a10ec6 0x1e4424786f106ee 0xa3414781489493 0x292652485670566) (w 0x51c17485671379 0x2941b88a7701ce 0xc7c2d242e99492 0x2926287855f0b1e)) (q (w 0x26b452f8a4f0f89 0x1c443b1847d04f2 0xa7405880bd03ae 0x165c2cc8a07053e) (w 0x2f4243871083af 0xa0c40b829f0f7a 0x169c2418710890f 0x186c24382ed0602))) (q (q (w 0x75c3ea86610abe 0x15e419982db0476 0x14dc35582c10b0a 0x206c31b85cb10a2) (w 0x2904081867f0cf2 0xddc1ba87c111c2 0xf8c1bc87c90e96 0x1e44141848f0de2)) (q (w 0x1e920ebc2e90ef6 0x295a16dc1d70b66 0xb6c3ea42e9877e 0xefe2c7887485b7) (w 0x158c05780a510fd 0x50c1708842814b 0x2942b187cb028a 0x171c52a40a585b6)))) (q (q (q (w 0xdd43978a090c6a 0x2943bd828306ee 0x1e943c8848f0de2 0x272447c40a583ae) (w 0x1f04520867f0b96 0x209a057c37706ea 0x152c0a1c47b0ac2 0xdc42b0847b015e)) (q (w 0x1dec43a8710815f 0x214421b80c5017e 0x163c3e08a410cf2 0x5161b9837706ea) (w 0x1ef21f1c4190925 0x123c37880af028a 0xb6c0eb87a50f22 0x161435240a5814a))) (q (q (w 0x1602057c37906ee 0xdd4225414589ca 0x11fc43d41d786ee 0x3fe14180fe85b7) (w 0x271a243c45b0afd 0x15ac48b448f8992 0x186e3e58a828aff 0xcec086844f0889)) (q (w 0xddc1ba872f0f82 0x2944a587d0889f 0x292c06288468e97 0xddc22987c10f7a) (w 0x1dec4a487c986e6 0x1f443a587910de2 0x157442c4827814a 0x1a6c2e38a4090f7)))))) (q (q (q (q (q (w 0x133c3b187c5138e 0xdd443d84c309ca 0x1bc441387c106ee 0x1e4405287d10e96) (w 0x11843e486f0814b 0x1d2e26a855d0ef6 0xdcc1bb80c5086d 0x1e443a589528f93)) (q (w 0x151c0d082b28e97 0x10dc05884eb0afa 0x1d8c2ae837306ee 0x1dec33d8699091e) (w 0x292c33c88510f92 0x118437884530f7a 0x1f144a4845d0f72 0x13ae0288124891f))) (q (q (w 0x1e443a5848f0f81 0x1d2e141829e891f 0x51a413c5651129 0xc1414f487f8b22) (w 0x23862658578912b 0x51a47cc05f0261 0x21fc2d3814785c2 0x294004856108f6)) (q (w 0x2fc4238a4a922f 0x21224a9c37306ee 0x29ca4e4c37306ea 0x2c4064877b0636) (w 0x272638887cb1392 0x158c2d38009028d 0x2443f80c90ef6 0x1c444e487a514da)))) (q (q (q (w 0x245c3de88490f7a 0x1f44052837306ea 0x120c5324147891e 0x1ef20a3c1471093) (w 0x21d43bd87c90286 0x290433c88510b1e 0x1f0243fc37506ee 0x11f421f4147828e)) (q (w 0x27262d987d4922f 0x282624787d1028e 0x132c2bc89e514f9 0x2796024805f0ec6) (w 0x75e07a81d70f81 0x292e2658a810af1 0x19b440d88330e5d 0x1f041b98377086e))) (q (q (w 0xc32419c4550f7a 0x20441b4836d04c2 0x19dc23a8711044a 0x1ef441980b10e5e) (w 0x243e584550f82 0x2252112ca4b0ec6 0x37c3bd87110506 0x214421b87bd01ca)) (q (w 0x2c433f86790b96 0x89409c813b03ae 0x75e1b9837713ca 0x1ee422f80610da9) (w 0x1054005422583ae 0x117c3e589cf0926 0x8943de81d70f72 0x17ac369876283af))))) (q (q (q (q (w 0x29041b5867f04f2 0xb94170837706ea 0x11a423e8a06844b 0x52411287c085c3) (w 0x1e940eb86f10012 0x2940a387d51412 0x2963c8848f0fa2 0x1f520a3c31902c5)) (q (w 0x51c3d285b310fe 0x10dc3e480b10ef6 0x19e4388885105c2 0x1f043de8a4112a6) (w 0xdcc1bb837508a2 0x50a0a3c791014a 0x16cc3ea81438b1e 0x14042348a6283af))) (q (q (w 0x16cc3ea858f14d6 0x51c3dc81d70f7a 0x1f1413c89dc83af 0x130c26584c50ec6) (w 0x196c35582e90af2 0x1f04520867b1036 0x1e443dc837706ea 0x51e0eb87a5028e)) (q (w 0x1f1413c87cb1429 0x130c26584c50ec6 0x117c3dc8a810af2 0x1aac40d88b883af) (w 0x1f041ba8579044b 0x51c37884550f7a 0x940b0832e85c3 0x100c280839f01c2)))) (q (q (q (w 0x159c0d084a3093e 0x2bc313829c804b 0xbb424f85a30322 0xa0c432855f0a02) (w 0x1264261848b1392 0x1e9417084c50f8a 0x1bc422f87b903ae 0x1dea172c791028e)) (q (w 0x115405282e5004a 0x1d8c26181d70916 0x13143e284990996 0x1bc422f87b905c2) (w 0x2c30d4147828e 0x1f2c249841903af 0xb960728a2c85c3 0x271a174c14705c1))) (q (q (w 0x10ac21f44158d62 0x281c23d89c8887f 0xbaa30dc6ad10a2 0x233414688bf1022) (w 0x1f2c133827313fe 0x2c5374677814a 0x1f2c29484050d63 0x1f1420a87628da7)) (q (w 0x105626184cd09c2 0x105424686770da5 0x2722246c79105d2 0x27da33bc7cb1142) (w 0x16cc3ea872f8a02 0x9bc13182110cee 0x75a33bc5670f96 0x1b4a0ebc3fd0f96))))))) (q (q (q (q (q (q (w 0x1e940eb84150cee 0x19de1748791091a 0x148230dc4690c35 0x1f5428086d38a2e) (w 0x15e426385b30f8a 0x75c33b87630c36 0x1e4420a848d0f4a 0x1f2c35841d785d2)) (q (w 0x12362158826882b 0x1614176859914e1 0x19b42e586a5053e 0xddc05884370cea) (w 0x1dec141837906e6 0x120c0b1461b8f7a 0x25aa33bc0c90e22 0x19dc21b866d015e))) (q (q (w 0xa0c052837306ee 0x75c30d87bd0ef6 0x293421b40a58f22 0x1e92057c37306ee) (w 0x3243888321089e 0xa0c05282ed015e 0x1ef40eb877b0f22 0x1c443518414814b)) (q (w 0x1664352444f8192 0x113c21b80af0cda 0xdcc1bb80a50faa 0x1e44141814706f2) (w 0x2963de81d70ef6 0x29417484790829 0x29424787d0814b 0x2be17d829c814b)))) (q (q (q (w 0x26a0a3c58f12d5 0xba620e81d780fa 0x25aa193c32710c9 0x3740b1437385da) (w 0xb9622c82e4889f 0x10ea247c5650875 0xa4c168461b88f2 0x128c53f849c8cef)) (q (w 0x7ca29fc53f0a9e 0xa444a746a3838a 0xdb450b89ff04f2 0x2943e58573069a) (w 0xb8423f84148d63 0x1ac43d285b30faa 0x1056069848c85c3 0x123608a80610271))) (q (q (w 0x4e2388c9430149 0xb843e847638092 0x1ab42bc42e18e22 0x122c2d1471190a2) (w 0x1f542af858f0a02 0xb8435887a50b66 0x156448c80a485c3 0xb2a170c2e10fa2)) (q (w 0x158421d46b1869a 0x714168477b88f6 0x3942b482b28f23 0x121e2b784868f4b) (w 0x1ee614585670565 0x159c0d080d10565 0x1f1603881388f7b 0x88c0fb47cb88be))))) (q (q (q (q (w 0x14141378a3c8fab 0x21fe11581aa9067 0xb0a44ac1a10f71 0x3434648b9905a) (w 0x250e3f5800b000e 0x254e06880e10d19 0x271e240807d02c1 0xb0c19a809f0c59)) (q (w 0xaba0dcc2bf0372 0x215a316c1a1051a 0x98c291485784c2 0x27262d483150a32) (w 0xeca4e7c5750599 0x27961e783d9007a 0x12fa4fbc5710971 0x281e28b84bf8ae2))) (q (q (w 0x7ca504c02b0355 0x228415481f7048a 0x1df624c877c942b 0x28b605c80cb0b89) (w 0x1c005800d0d51 0x220c2f04a4b8dfe 0x40c41682c08bc3 0x842527c81b103a)) (q (w 0x169c2d1823105be 0x291e0b88a4694ab 0x234a35fc6bf053d 0x640884a5781c2) (w 0xa7c1528283050e 0x134c3be41118862 0x43c4e681968efb 0x186430a85c30bf6)))) (q (q (q (w 0x814105832c8bf7 0xb0c01a844a8417 0x1ad435586371036 0x634057432d821e) (w 0x171c40740af8312 0x111408689cd8c6a 0x297e272874294b3 0x17c03387bb0cd1)) (q (w 0x4844ec857894c3 0x29ae272857c94cf 0x1d3a536c56f0aba 0xe942594a6f89c6) (w 0x25ca538c18f0316 0x277a4b9c7a50936 0x208a4efc1890316 0x2652411c56901da))) (q (q (w 0x16cc3ac4a7791a6 0x253248dc91b14fb 0x246e48d87490eae 0x163c3ab899912d5) (w 0x19a248dc91b0eb6 0x49a53fc0d101c2 0x6c0f949d993b2 0xd2c4404a81833e)) (q (w 0x285c28b895e9103 0x2a1621080989507 0x1d5c2d989590e91 0x2a1e388843492b3) (w 0x2c00680070cd1 0x6842808a2a9513 0x130c2b184c50eaa 0x294640e8a509517)))))) (q (q (q (q (q (w 0x29be2618a7114dd 0x4e2546c563110d 0x27141614a8f81ea 0x6340c58a918af2) (w 0x184402489d49527 0x15e454986b5151e 0x130c2708a958e86 0x2a343ac891b0e8e)) (q (w 0x246c54a8746952f 0x4d254aca8d0eb2 0x3d4547805f14fe 0x246c5498746951f) (w 0x2a545478a8d0eb2 0x25dc0388a14951f 0x2a2c24f874f12fa 0x6842b187570a02))) (q (q (w 0x2a3c54b8a8d0eb2 0x14644508a44942b 0x14042908a7f093a 0x1d5420f84990d7a) (w 0x1d0c26584c70e9e 0x1d5c54b8a8f142a 0x1af654687590ac6 0x2a4c392c10d0e49)) (q (w 0x246c3a384cb142b 0x1d0c5458a14948b 0x1d6448d8747148a 0x1d4c22f874f08c2) (w 0x40c3a946bd8d7a 0x62c522c2c3142b 0x20943a94a8d831a 0x21d4383817f017e)))) (q (q (q (w 0x2a3431a85e90b1e 0x246c3a386bd0dce 0x107c23d84928c6b 0x18d631a875108a2) (w 0x2a2e54584cb0e85 0x1aac2bc86350e9e 0x1af43738a8d103a 0x28fa31ac91b0e8e)) (q (w 0x15e435a863712fe 0x1d2418d891b0e8e 0x99c51e497f8c6a 0x164424f81a70422) (w 0x1d5c28085a50a92 0x18d43a4831b0ac6 0x25fc545874f0986 0x158c26188588c6b))) (q (q (w 0x21624bfc6350eb2 0x28fe31a87590ac6 0x28fc31a84e30eb1 0x2a2e08182c289c7) (w 0x76c304881d1489 0x62c271874f00aa 0x246c3a38189031a 0x297c4bf86bd0dce)) (q (w 0x138e31a8759147e 0x2a4a304c57111dd 0x131c3aa46358206 0x23be201839e8d7b) (w 0x221e2ae8461110d 0x62c4438a8b0dcd 0x1d4c48d8747031a 0x133c5378754910f))))) (q (q (q (q (w 0x221c319869910b2 0x14da443c7530aba 0x25fe0c7818d084a 0x29f251fc3171021) (w 0x2916271875b110e 0xb0c4ea80f51205 0x6340c586370c22 0x2982481c91b0e8e)) (q (w 0x18b41084a5f94fe 0x7042828a61919a 0x12640d081ef093e 0x132c3a182790ace) (w 0x221c3ac87570986 0x2982537ca450e92 0x9e428281ef0382 0x127c52287490eae))) (q (q (w 0x134c24c85670342 0x246c31a874694c3 0x1c1a53ec8870eb2 0x39406e87511246) (w 0x240c4288a7f8162 0x15e437386b50d5a 0x221c3ac8a6f14fa 0x240e3a984e30eb6)) (q (w 0x29be2718a7f0eb5 0x29143a487571505 0x29843a189030e9e 0x159c185862c9207) (w 0x29f60be812694c3 0x297e2b3805f14bd 0x1eec4be89750cd1 0x7bc0fb803b0ace)))) (q (q (q (w 0x1d5c530885709c2 0x1eee0d08a450e92 0x246c3a38a151525 0x14b24bac8870eb2) (w 0x1b04250892b09fe 0x10e42f2838310a2 0x1bc367817d024e 0x11d44ba84c50e9e)) (q (w 0x354157870705da 0x19a414780d90ea2 0x1b9c3dd80b10036 0x7bc024803b14be) (w 0x298442b84e103ee 0x221c3ac87570342 0x29143a484e30eb6 0x6e2b389030eaa))) (q (q (w 0x25d21b2c25506c9 0x1d644818755098e 0x10e600d8743110e 0x1d4c07a8a6f0261) (w 0x184442889d50092 0x2a4c2bc86b50d5a 0x1d0c263891b0e8e 0x1d6448187550036)) (q (w 0x10e4373401b910e 0x2044494401b8036 0x10e650e867d119a 0x37c15183050e0d) (w 0x1d140c4818d0162 0x116441342a38036 0x1d4443c82a30e9e 0x14b61a6888a89c7))))))))) (q (q (q (q (q (q (q (q (w 0x245a334c11511f1 0x1d0a33ec55b08b6 0x1b3e54984cb10ba 0x1d6436780f514f1) (w 0x1d6233ec7490cfa 0x19f43a38959090e 0xa7417683050e0e 0x62415184e3015e)) (q (w 0x14dc21188790ea2 0x6340c7801b0e8a 0x121e2b7892c8547 0x1d12271ca6b0e85) (w 0x209a057c01b015e 0x1b3e211867d88a2 0x12163ab84851511 0x2c40c786cf0a6d))) (q (q (w 0x6240c688790542 0x1d443a7801b0e8a 0x7d44b883b08d9f 0x12640e2877d04f2) (w 0x131426587550e86 0x7ca3ddc3b50986 0xf0402481631486 0x1df422183a10706)) (q (w 0x1eec3ab81c50aca 0x1d5426984850eb2 0x19744ef8a710e86 0x1aac35986110d2a) (w 0x1b3c3dd85790d6a 0x1d240c785370846 0xa7417680b1015e 0x1d6415080bd0e0e)))) (q (q (q (w 0x63443c8751090e 0x1d1415186e70312 0x138a242c5730036 0x29c43aa856d13be) (w 0x1d642ad889b0e9e 0x18cc34c860d0c6a 0x6340c581030586 0x130c2298580890f)) (q (w 0x26b44c987ce89c7 0x1d64262875504f2 0x2292271c75709c6 0x13243ac87550ada) (w 0x130c27187430996 0x114423e849289c7 0x138c3a7856d883e 0x2c405e8707090e))) (q (q (w 0x1d2424287470542 0x108c15186e7015e 0x63c0c4818d0a6e 0x21e43a8801b0e8a) (w 0xa8e2cc829c815f 0x6c3a28189031a 0x7da057c879015e 0x71c1d844858346)) (q (w 0x15c428b89f70976 0x132c3aa87430932 0x121e261874f098a 0x130c28b839313c9) (w 0x285c35e874289c7 0x1d24271852704f2 0x130c3a887570b66 0x121c2288487083e))))) (q (q (q (q (w 0x2bc35685790ea2 0x29c426a8754890f 0x2bc34b84570e9e 0x1d4424387590ab6) (w 0x6340c58a8a88af 0x1d1c2b788a489c7 0x2bc318875109c6 0x115c26184870eb2)) (q (w 0x1b9c22d8580815f 0x1d6422b84c3015e 0xb0a057c751090e 0x62e0c6818b0e4a) (w 0x18c443c82a312fd 0x1d140c4818d0316 0xb320c5c0af0036 0xbb44ac42a38522))) (q (q (w 0x1d140c4818d053a 0x115e0c587470036 0x1c1c2d988b50e91 0x115c3158673134a) (w 0x109400d87450eae 0x2be057818b0e8e 0x22f222bc4e51425 0x62c3a3845b8ade)) (q (w 0x1d6426e80af0eb2 0x213c27140af815e 0x6c3a281891196 0x121e27288588317) (w 0x1d6a271c56f0af9 0x10d423485851422 0x1a9405780c50ab7 0x6c3a2818f031a)))) (q (q (q (w 0x11a4475456f884a 0x140424c85a3093a 0x130c26387550abe 0x1d2444987068c63) (w 0xa8412a835d0192 0x18442e58271053a 0x62431885790d6a 0x1a942c280af0eb6)) (q (w 0x6c3a2818f031a 0xdcc14e4271884a 0x15e435a85cb06e7 0x2bc3ad8189031a) (w 0x217a318c01b0e8a 0x14044e4463588be 0x18d43a784c50eaa 0x156c06487070906))) (q (q (w 0x9c43a186310986 0x1614057875b0eae 0x1d140c7818d0d4a 0x15bc37384250036) (w 0x156e22f890684e3 0x51a138c2710eb1 0x9c4313829d05da 0x2bc3ad8189031a)) (q (w 0xdca138c01b0e8a 0x6c3a28189031a 0x19b42e586a50b0a 0x63c0c682710cea) (w 0x6e21280af0eb6 0x6260c586e71296 0x155c0c489190e8d 0x6e00d80af0eb6)))))) (q (q (q (q (q (w 0x2a22099c0710265 0x11ec417850d0eae 0x6c3a880af0eb6 0x107c22884928037) (w 0x6261768864815f 0xe7a00dc01b0ea5 0x954449418b8056 0x63e17086f0831b)) (q (w 0x1882138c3790c45 0xde41f642e186f2 0xde61bc849686e7 0x254a1f6c7c9031d) (w 0x116420a449781ca 0x15be22886d4882b 0x1cba310c567113d 0xc6422746238abe))) (q (q (w 0x18b62b3862c889f 0x280a318c57113e9 0x13644e446738ad2 0x9627080248d2f) (w 0x18c235ec28f0f79 0x1bc370463187d6 0x18c3e9406f8ee6 0x66c4f046cf8ee6)) (q (w 0x1b9e00689f88dab 0x1bd2378c9691441 0x15e2383c935113a 0x6c2db47258f4e) (w 0x10d443e82a48b6f 0x168c2d2846905da 0x1d0e241870e8e5f 0x22e22d4c4030b51)))) (q (q (q (w 0x62a3a2c81d1036 0x20ec24e849f0802 0x20ac40747478a02 0x38435d47498242) (w 0x1d461d284ae8e9f 0x11223a9c1030245 0xc079475581f2 0xe9422540f38012)) (q (w 0xf9c23584328eaf 0x16e42ee80cc8eb3 0x8540cc40cd8036 0x1960708064842b) (w 0x4ea2eeca53101d 0x14e43c8475b88aa 0x3435c47a78a82 0x1eee36f800b000e))) (q (q (w 0xeb23dec0fd0891 0xa142d547c98cae 0x20ae28785a28b57 0x14f629e854f0885) (w 0x20be07e81790249 0x16e241dc01b137d 0x6c00045b98036 0x16ee00d85ba8003)) (q (w 0x16f22e2c01b0b89 0x6c2e145bd8036 0x186600d86188b87 0x170230ac01b0c29) (w 0x6c10145c18036 0x1f5e00d87d68407 0x95a333c01b0ccd 0x6c07b42578036))))) (q (q (q (q (w 0x213e00d8a3281ef 0x4420dcc01b0371 0x6c35f41118036 0x216600d8a2c8d7f) (w 0x7d200dc01b0bf5 0x1f4c270805f0386 0x33c06d87d28bf7 0x21e043816e90bf)) (q (w 0x84243ec4a705a1 0x15342c882d1037a 0x16e42e745438a86 0x65c2e185fc8b9f) (w 0x221e0818748832f 0x14a2449c5c507cd 0x10042d4489b8a02 0x227605e87168b53))) (q (q (w 0x227e119823102cd 0xe941d3885906e5 0x177e2dd85de914b 0x3323a4c0fd0e91) (w 0x6f445840cd813e 0x29d2458c2cb0f7e 0xe1444948b985f2 0x248c21980c7016e)) (q (w 0x22f61d383a3084a 0xbaa3c8c5750f21 0xb02475c5490aa2 0x240e14188f98206) (w 0x130225bc4f9096d 0x9e43b84907838a 0x13e420f8520922f 0x246e268891989ee)))) (q (q (q (w 0x12e40d683a11181 0x230627d84f90976 0x62e24e818b093d 0x132c02988c10a72) (w 0x9e429087710822 0x13e412a87bb099a 0x10bc27d84f707d6 0x246c3f084b7100a)) (q (w 0x13dc1f5818a9183 0x9f4460418b89f6 0x246e26589169183 0x1fd4494ca510889) (w 0xccc1a6873d0f3e 0x2822496c4b7100a 0x159424f849d04f2 0x23043f5892d0986))) (q (q (w 0xa5427d84f70412 0x127429c84b89183 0x1f8429083cb078e 0x13dc27c84c31236) (w 0x15d44dc43c789f6 0x24d626684ba925b 0x13c3f084590dfd 0x23e43cf495380a6)) (q (w 0x64415786c50502 0x1ad431b861103be 0x11543fa8a4b0af2 0x9e43dd877112a6) (w 0xccc1f5825504fa 0xd8c46087890ad2 0xf1e25b8805078e 0x13ec27c81eb14d1))))))) (q (q (q (q (q (q (w 0x12ec02384b891f3 0x11044f1849b12a7 0xac42a38553051e 0x15a427d84f9055a) (w 0x13ec27c89528937 0x190c2b884cd12a7 0xf1c24d80d901da 0xf1e460878906c6)) (q (w 0x2421685670aa9 0x126e3c484fb09fa 0xac42aa80a70c85 0x159c27d84fd137a) (w 0x23043c483630936 0x198a24dc571078e 0x4342ee42e185c2 0x12dc402873d0fea))) (q (q (w 0xa2c3cf83c70fd6 0x254c26188c10f12 0xb024a9c49b0a8e 0x256608182c1939a) (w 0x12ec26083c90761 0xab409d88f9039a 0x1fd44ac86ff01c2 0x1e7c4a9864312ca)) (q (w 0x151c140828f0516 0x1e241e387eb0936 0x13ec10684f91182 0x260a1e3c3630666) (w 0x158c2d243c981c2 0x201224dc4f709fa 0x12743b8857b11c2 0xfac3f0839f0342)))) (q (q (q (w 0x1ab422f84fb09ee 0x1fd4212843510a2 0x6843b844c18fd6 0x11d4260457b898e) (w 0x1c7c05880e50fd6 0x151c40c82b1055e 0x15ee2bd849e8983 0x13dc261857d100a)) (q (w 0x1c4449148c189f6 0x39406e87eb0e3e 0x287c39e471f8162 0x6d408682c691f3) (w 0x1f843b8873d074a 0xccc212845f04f2 0x230438f89d10f3e 0xf1c3fe83c90982))) (q (q (w 0xd8c24d88090fea 0x130422a87ea8983 0x13062b38461100a 0x4d415880ab0c85) (w 0x130c2bd40ab9446 0x13dc2b380ab0e3e 0x126c40483c909f6 0xf1c3fe83630982)) (q (w 0xf2626089488157 0x126e2bc89c103b9 0xf2440280ab13d5 0x294415f40ab87d6) (w 0xf262638283036a 0xccc1e4834d0f3d 0x1e241e387fd122e 0x28c09d40ab8156))))) (q (q (q (q (w 0x252440243c98272 0x6d445340ab8156 0x15ee1cf84a08983 0x1e7c2bc895d1069) (w 0x1f841d2834d0e7a 0x27ac22a87eb08be 0x2ac1e387fd07d6 0x2ae23080aa8e3f)) (q (w 0x1c7c41ac4c7122d 0xf1c3fe80ab100a 0x1c7e26e88048157 0x299a460c1b511b1) (w 0x1eec15681770162 0x1e243b8827703d6 0xd8c19980ff1182 0x3ec26183c70ffa))) (q (q (w 0x292c39e834d0f3e 0x130c52883eb0156 0x494024883c83d7 0x6b413b87bb02ee) (w 0x230416287890ee2 0x1ad431b85eb01fe 0x1cf43cf80fb0af2 0x2ac5258333069a)) (q (w 0x7ac1e387fd07d6 0x2ae1e387fd106a 0x16fc1e584530315 0x156426e85210b02) (w 0x13e4055880501ff 0x3fa055c4fb09ee 0x3fe27d84f709f2 0x77c307865d0789)))) (q (q (q (w 0x1eec12a87e100a6 0x12741c183eb04fa 0x104427d849f0322 0x246427c84f70a42) (w 0x5dc09241eb8ee2 0xf041d289ea824b 0x77c0c884a50706 0x1ad435986110cba)) (q (w 0x13ec27b83eb0af2 0x7ac26f87e100a6 0x9f43dd877104aa 0x3fc402883507d6) (w 0x9de062812283d7 0x14e427c84fd0b61 0x1e7a055c0ab03d6 0x16c42b987f511f2))) (q (q (w 0x7720f5c4f909fa 0x28c41674363836a 0x38c3ad43c7859a 0x2ae13c80aa8797) (w 0x12fa307c5710b61 0x1d123adc1ad0742 0x17143e448358206 0x246c48c87e08f93)) (q (w 0x283a41ec5790986 0x13e441e8805099e 0x133e05587fd09f6 0x14c0ee875b0785) (w 0x246420887e11236 0x1eec3b884cd0a42 0x12dc402827d04f2 0x13dc1f584f904aa)))))) (q (q (q (q (q (w 0x1ad430880ab0ffa 0x2ae26786b30cba 0xfae24f8a090939 0x4d225bc0db0261) (w 0x10c4a244cf81a6 0x13e421085208eb7 0x834104827f09ee 0x134c3ddc4cd0156)) (q (w 0x13f42b085a2907b 0x13e4496456189ee 0x15c425d48d989f6 0x13ec27c8047107a) (w 0x15d448348f98762 0x12fa483c4fb09f2 0x27da41ec4f9107a 0x13ec27c883d03ca))) (q (q (w 0xd5430741e58f76 0x83c10684f909fa 0x23e426b88d90156 0x1faa0f2c7bb03ca) (w 0x1584112c579044a 0x11ec11247bb8fea 0x13143fa83a50f76 0x16cc40489190fc2)) (q (w 0x7943fe80ab0f66 0x20142ac818a844b 0x2014229845d044a 0x8944028581044a) (w 0xa14143883a8317 0x173e2e78056844b 0x1cf23ddc4e10315 0x2ac3d98055105e)))) (q (q (q (w 0x1cf241ec5eb0fea 0x16c42b9879f0676 0x236627c84fd0666 0x18dc34a89d3057d) (w 0x6d42bc86b50d56 0x23640f287fd0f3e 0x190a15fc0ab0f66 0x23fc4aa813900b6)) (q (w 0x10943f5856508aa 0x13f4226844701ea 0x1aac470405b89f6 0xafc2b9805b1036) (w 0x7943fe87f5074a 0x20f435a88e080b7 0x137c3f0805b0dfe 0x8243dd877104fe))) (q (q (w 0x62c26180ab041a 0x76202dc18b0e3e 0x13e429140ab9076 0x1d5a0c5c05b09ee) (w 0x13e44b641e59036 0x238a104c05b09ee 0xafe27c84fd0ae6 0x1441e183a50fe9)) (q (w 0x29ec3f084110dbe 0x8243fe841f0842 0x13e429185250986 0x3fc402805b09ee) (w 0x190e01381aa8413 0x12ca104c2090dfd 0x19ac20946ff9076 0x18540d985bc8827))))) (q (q (q (q (w 0x3e408085c48367 0x158623d85608cd7 0x1ff238fc0b11129 0x14c26683c3074a) (w 0x107c21087e10dbe 0x13e429185250822 0x23ea208c05b09ee 0x13f424840e981d2)) (q (w 0x124602d84f709f2 0x124236fc5b31011 0x3fc40286df0ac6 0x242c09a44918f66) (w 0x158c104828b0ae6 0x7ac05883550ac2 0x1aac428881b086a 0x1fac21285790d5a))) (q (q (w 0x158c2d1856108d2 0x13dc107820d09fa 0x124436f80ff100a 0x8363d980ff100a) (w 0x83e07f85dd1009 0x1cf408684550fd6 0xd5610482bf0f3e 0xa9c21685ad0aa9)) (q (w 0x13f406880e50556 0x148a153c20909f6 0x16c27b84f912e6 0x2b410787eb0412) (w 0x288c09a81191366 0x1cf40868355054e 0xafc3cf836d06de 0x466104805b041a)))) (q (q (q (w 0x13dc27e848b14c5 0x3fc40287b30dbe 0xccc222873c841b 0x18dc40d81eb041f) (w 0x1e7c2bc86b50d56 0x11543f5820d057e 0x201408c87890412 0x1c43e141eb81fe)) (q (w 0x1ff41d287e1041b 0xe842088771120e 0x1acc40d865d088e 0x1fac21285790d56) (w 0x3fc40282090ac2 0xa9e21085248413 0x20143d982090dbd 0x1d9439e420981fe))) (q (q (w 0x20142bc86b50c6e 0x8243cf828301fe 0x7ac08c87890f66 0xdb4528820e83d7) (w 0x1e240f582bf0f3e 0x3fc402805b0232 0x130c0c5405b8fea 0x14ac258405b80b6)) (q (w 0x46603384b681ff 0xa740ec82810a11 0x16f20c5c5cb0c22 0xd40ee41eb8196) (w 0x332018c3ad0062 0x10942ee84470066 0x63c2bc86ab1036 0x8262db8432806b)))))))) (q (q (q (q (q (q (q (w 0x13d410086170d49 0x194c1c487588403 0xaae23286a4841f 0xafe30f868308ed) (w 0x11da1aac41f07a5 0x1a1c018841187c2 0x13cc10040318cae 0x1c344cb870e8403)) (q (w 0x1cb418d8842885b 0x8dc0dd44918ac6 0x1c3225bc1db03be 0x12c09144f7877e) (w 0xa22025c66b0b8a 0x12dc352819903f6 0x213c30185fd08ca 0x170c1b980550746))) (q (q (w 0x40c33585b70b76 0x111c1ba810101f2 0x226a144c3f51036 0x24fc2ee44f989be) (w 0x13f61df870489f7 0x644eb835f03bd 0xe942db85098026 0x804144456186ea)) (q (w 0x40407c81030002 0xa2640d844706ea 0xa222b0c3f50ac1 0x10dc27d85610a12) (w 0x18442f58295086a 0x111c35688510d6a 0x15e4355881b084a 0x13ee2ee810101f2)))) (q (q (q (w 0x6ea284c46910c9 0x8540cc81dd03f2 0xd141b04561896e 0x6640fd81f90432) (w 0x16cc3a04345842a 0x13ec05f872d09fa 0xdba27dc5dd01fa 0xc6c28444fd8636)) (q (w 0x1ab44288425086a 0xe942db45ad8af2 0xdd408080f90512 0xa261fa881b088e) (w 0x10b4395831906d5 0x9543a0892306ae 0xa24009801903be 0xa5421a84370b5a))) (q (q (w 0x1ab442886b50c22 0x177407e810301ea 0x16b62bc86ab084a 0x77a30bc1910559) (w 0x1cac18c861706ca 0x2c405f811d085a 0x3f427d83570b5a 0x18442ee80f50206)) (q (w 0x1ec208ec5790d6a 0x17f42b043658b66 0x13ee2dd85c30c06 0x6d41b1821503b5) (w 0x16b62e187c90bfa 0x1e8a1aac4df06a9 0x8540ee4617908a 0xee42db461f83b6))))) (q (q (q (q (w 0x3f439346578026 0x15e4355881b101e 0x142208ec11d0dbf 0x16c11a87b7062a) (w 0x1cf628089808a13 0x244c0d688850f46 0xa1430c850904ae 0xf9423286a50502)) (q (w 0xe0c23480f508ee 0x17ac0a5804b0d0e 0x64c0c885c304e2 0x180c2db83a5096e) (w 0x40407c86570b76 0xfd440d844706ea 0x10dc21a82890206 0x1ad430886ad10a2))) (q (q (w 0x10942ee85790d56 0x11ac1b2884e8097 0x3e42db83a30096 0x111c1ba85dd0202) (w 0x10dc1fa86ab1036 0x1ab44288425086a 0x1ec4427404b8af2 0xe8c1ba846d02fe)) (q (w 0x49c3828425088e 0x17ac02586570b6e 0x3f408080f90d6a 0x206c22383750bba) (w 0x10d421b83f50d56 0x15e43568851084a 0xc24101863a8097 0xa9414282170407)))) (q (q (q (w 0xd963d8877911aa 0x1de41b281510549 0x10d435a85cb06be 0x15e43568851084a) (w 0x16741524365846e 0x1ca231dc7790a13 0xd9431d835b054a 0x644eb81db03be)) (q (w 0x10d421b804b0026 0x172c30885eb084a 0x15e435688510d6a 0x1ca2025c5dd01fa) (w 0x3f4025835b818a 0x1ada025c11d0bba 0x8f40464365801a 0xa1430c825903ba))) (q (q (w 0x6141f284650d4a 0x213a03bc47700ee 0x1dc236808d8e76 0xe8c13884b70326) (w 0x16dc09383a5076e 0x18442f582890cae 0x3f408186b50bb6 0x19ac34385c306ae)) (q (w 0x17542dd86030bea 0x111c1ba80f90b72 0x177408086ab1036 0x109421a843707ea) (w 0x1de2bc86ad10a2 0x11ac2db83a30119 0x10d421b83f500ee 0x40407c86ad10a2)))))) (q (q (q (q (q (w 0x111c1ba85dd01fa 0x15e4355881b084a 0x1de2ee80fd06b6 0x1954046c3e508ed) (w 0xc2431c863d0b82 0xa941428151042e 0x4061ab872911aa 0x8dc08085090e51)) (q (w 0xfd400c81db03be 0x1344eb8435086e 0x3f402580770186 0x18442f584250bba) (w 0x1ab442886b50b96 0xd92025c11d0af2 0x1b7a026c0070016 0x1234347404b8096))) (q (q (w 0x274084878f09d2 0x1b8c1df870280ef 0x41c372409d8dd6 0x1e3c42589948187) (w 0x2652080c05b0f6e 0x107c1e7411d80b6 0x21d408e870c830b 0x11a407a858f1096)) (q (w 0xa2631a87a8847b 0x265c3768a1f0dc9 0x15821b2c6eb06b7 0x187433185f90c0a) (w 0x11a45328702876f 0x1714084856087cb 0x12361f385ff0c0e 0x214421a85b307c9)))) (q (q (q (w 0xf9621285790d5a 0x1bac1f2835b0ddd 0x1aac40d85dd01ea 0x19c403b435b8af2) (w 0x223a03bc5b70f52 0xaf430f43e581ba 0xdcc2fe84e98d4a 0x1e3c08485c50b86)) (q (w 0x1194236870f07ca 0xe942468779084a 0x1edc03b83a30772 0x1de01983f50ef2) (w 0xdcc2fc86070ac1 0x1d8c30f43e586f2 0x22bc23286a5095a 0x194c2ff84250752))) (q (q (w 0x1ccc22f83f50712 0xd140ff89c2891b 0x8f412f81810b1a 0x9c41f080570d4a) (w 0x109424683ad0ac2 0x1ca432880a101ea 0x16dc08481070e82 0x180431f818f0066)) (q (w 0x174c2ff864b0c92 0x7fe1fa83890ca6 0xf943528465076d 0x13a2050c4fb0142) (w 0x8f61b985fd08ca 0x4242e285c307ce 0xe8c1dc83a50142 0x63c212807703fe))))) (q (q (q (q (w 0x1e3203bc03307ea 0x18d43f240a194ca 0x1dc1c38a6503ff 0x1ad430886470bba) (w 0x1aac40d844708d2 0x29da03bc4250af2 0x1e3c2b380dd0516 0x16cc02d8779085a)) (q (w 0x640ed434581ea 0x195c1d281b50b6e 0xe1c1d18892875b 0xedc2d98288876f) (w 0x248c23583450212 0xfd4234818f00ee 0x1ab44288435086e 0x1aac40d84470066))) (q (q (w 0xd6c2ee84250af2 0x170c11e40778096 0x10941c383b70b8a 0xcc08483ad0cae) (w 0x265c30b423d87ea 0xa2435887768513 0x1d0424887288513 0x17e42dc8345820e)) (q (w 0x7740ed8019042a 0x195a1d6c033031e 0xa240d683ad068a 0xfd423480f5031e) (w 0x1d02144c3570066 0x9541a2c72909fa 0x195c2db801903be 0xa2450f8109047a)))) (q (q (q (w 0xfd435a8611031e 0x1aac40d84470066 0xa262ee84250af2 0x374227831914e5) (w 0xeb602d8357085a 0xeb43bb89310e15 0x28fc1b643ad80b6 0x1ca41f2c05b06de)) (q (w 0x640ef825507cf 0x287c084823d0b6e 0x184407a818f075a 0xcc1fa84690d6a) (w 0x15e4355881b088e 0x8f602585dd084a 0x8f432b81090759 0xd6c03b82891246))) (q (q (w 0x11a407a804b031e 0x214421a843707ea 0x206c22380330d5a 0x177421285790d56) (w 0x29942d9880680ef 0x214421a8469047b 0xa2621285790d5a 0xabc1b4859110ed)) (q (w 0x201c18d886f09fa 0x1ec440c871d1256 0x1a942b382810512 0x13d427986fd0f0e) (w 0x10d4234804b00ee 0x15e435586ad10a2 0x199a03bc05b084a 0xb3a144c3a90362))))))) (q (q (q (q (q (q (w 0x16c4c5435b869a 0x11b42398892885b 0x540ef444f818e 0x544f644738022) (w 0xa2c01a88850022 0x11a4080878f08ea 0x1ad430885dd01ea 0x287c396448d8af2)) (q (w 0x15e4355881b091a 0x12461458884891b 0x12443d144ad89ee 0x104c1e244e98b66) (w 0x12b427444f78746 0x4400a81db035a 0x18442ee80f5006a 0x15a256c5790d6a))) (q (q (w 0x6ec12b81dd011e 0xea40b7833d066e 0x113c204840f0746 0x42e886030402) (w 0x5342ef85bb0b86 0x12b4063814f02a6 0x17cc308809f031e 0x111c01986b50bb6)) (q (w 0x10942bc86ab1036 0xc9c38240578bba 0x13d427986a482a7 0x13dc31a87328377) (w 0x1d04238846b0376 0x97c15e81530dca 0x4400a847303b6 0x10c4234818f006a)))) (q (q (q (w 0x197435a86110bba 0x287c21284470d66 0x15e4355881b00ae 0x54e2348a648023) (w 0x1a9422783a906e5 0xcd415d86650376 0x5540a7842506c2 0x170c2e2847508da)) (q (w 0x556019809f018e 0x4423a81530e81 0x12c2468057143e 0x15e4355881b00ee) (w 0xaee22f87e480af 0xa9212cc2590c29 0x1a92193c193042e 0x5c27d4373914a))) (q (q (w 0x1c2c0c68472895b 0x12b4219844f006a 0x1243bf83a3074a 0x63c09a813108be) (w 0x214435a861101ea 0x206c22380330d5a 0x1bac21285790d56 0x177404f80b10f0e)) (q (w 0x107c26f83ce831b 0xe9425b44f788be 0xc2227ec3b909f7 0x13ec3f2430988da) (w 0x4d4098845f0092 0x181425b44fb8e06 0xa260ed86150512 0x27da284c3830e79))))) (q (q (q (q (w 0x158626685170932 0x11ac284858d9002 0x6442db83a5076e 0x14261d083f508d2) (w 0x180c28484fd0b6d 0x1ad4308818f0b76 0x214421a843707ea 0x206c22380330d5a)) (q (w 0x177421285790d56 0x167443287408a13 0xa1c083829f05da 0x18e4184459188d2) (w 0x8dc1ae85c10512 0x77c142859d064e 0x4c15082a503b6 0xfd40c78509032a))) (q (q (w 0x206c22385910066 0x214421a84370d56 0x18442e584250d5a 0xa262ee85790d6a) (w 0xa041ad823d0f61 0xa243ce81bb0ae6 0x11a42ee80f50d56 0x15e43568851086a)) (q (w 0xe8c1c4423d884a 0x1a04341861d0c9e 0xb82144c3f508ee 0xde2170c3a3074a) (w 0xe24457864b0752 0xa242cd86a505c2 0x8f403b428987ea 0x5ec1b0423d8096)))) (q (q (q (w 0x18540ee833d0b9e 0x63c2e185bd04ae 0x1614508858c85c3 0x10941d288a50d4a) (w 0xb82184c5b30742 0x1c0a170c18f1076 0xa641848a6503fe 0x11a40c785790d56)) (q (w 0x25ec40041ff8b66 0x7640d68a650613 0xc9e2d9828504ae 0x1a9417784650cc1) (w 0xe944528327053a 0x172c30886ab084a 0x21641d085790d6a 0x11a405c80cb0b86))) (q (q (w 0x15cc0c543278b66 0xd841998a650f46 0x95c0ef85cf02f6 0x18443238285052e) (w 0xd6e2d9818f0b86 0x20ec3e483db0061 0xd7417b82ef03b2 0x324193835b053a)) (q (w 0x172c30880b90196 0x63c42c85790d6a 0x3d40ff85b308d2 0xcc05c80cb0bbe) (w 0xf7c0464031831e 0x1a1c06485b30062 0xc60c7803310b2 0x229435285970b69)))))) (q (q (q (w 0x23614c86c9084a 0x83c35283a904e1 0x7fe21284710b2e 0x220a193c05b0bc1) (w 0x7fc2da435b80b6 0x1aac14c808d03ff 0x170c2bc86ad10a2 0x216436480cb0172)) (q (w 0x11ac3314379831e 0xe8c2da850988e2 0x32c42c86c90b7a 0x19c44ce458d8172) (w 0xd3437787af0f52 0x9620c5c5730316 0x25ec3cd425984ba 0x9640ec818b035a))) (q (q (w 0xea425b80490b9e 0xa5c2da8471041e 0x1ab44288425050a 0x216436485bd0742) (w 0x2e406585bb0c06 0x1ad430883790b1a 0x16340ff818f0af2 0x15e435688510d56)) (w 0x1b2406580b90b86 0xc5c18f10b2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(3,15705145477),(5,15705145479),(6,15705145491),(7,702641815212294172),(8,2018382154414461553249603637717510577262362645),(13,3456759799952514301659015063176339587286056964),(18,4584369328123011085128510085480601),(24,11053765897664774484542619216267816762903229554709),(26,2454429079867296237708086993920004),(37,6198651001501764984857),(38,128656552132660),(43,31905143430960668945310868729244319785),(45,235),(50,972877035583185029),(55,9150490359409638965264),(59,415984427043245742130542747668),(67,47525377293041114583293504812870664198),(70,4605659239773428881406534962952400728708390933),(78,684615316571127832),(80,120958359666740),(82,1491011),(85,3300654586388159899674493626128887334977028100),(87,14765695177),(97,684594973726924819),(102,163423802254450953630540414980),(116,990910679572783237),(121,954862087519248519),(123,14647012062339038109700),(127,13208422760010325221414),(128,66498004443762913324826678),(136,419243330046222858619203263263967698673670),(140,761194658957279365),(142,100617462055062),(146,10330316306611169271816),(153,7969898756286629200020),(161,2072789),(162,16711876777),(163,2072764),(169,2072669),(170,37728579259435194049059153573550720178993429143573),(178,8117414171427267035276),(194,1044953874296258756),(196,16980344893),(197,919587877152577351779649769699606332701723725961562857478),(198,2821306995511471126138536523269342393402589205),(199,548888),(203,19948899517284195091136516),(204,1315079681447600132),(210,99517413433477),(217,17613609726801645310645872814238875652),(220,3456759802610970310560007358970267057571020804),(221,227056332455986),(235,7674768869354344947848),(242,15237474523479968129046),(245,119989023840511190087385094),(255,2531987972263678818789040099985323600267090702279412957188),(256,124836348752399673659392018),(257,307041168638452088749129302044),(260,56494056013017053014136944502079799300),(261,1135012671898681519),(262,972888033719558297),(266,1315079681783144452),(271,130870204740245898366582796),(274,2150190453584401461496005454520324),(275,130857454665901),(286,415984427043245742130676965396),(287,1396146124410445839),(289,130870278536229392593764366),(292,139103925969079),(293,1107986125795221654),(295,1139542110049312935),(299,14905446628855839596585),(300,14610298719827592028177),(306,9150454357554480742416),(312,27112816739),(315,10330559516384411435016),(324,37726193079699449773473483994620402963522458451972),(337,1107989974488637606),(339,130857722839185),(341,15237452008780970213426),(342,103366241058964),(347,139101174407316),(349,1135026413377650760),(351,307041169708493860410606764060),(352,3210116308882340331542),(355,2109625640725028670359478737354774),(357,104465886920854),(361,1107989974220185750),(365,16980222140),(366,1270082716897075218),(368,16071194996638405738279721099205355193457966797054932129202180),(370,990909029500231833),(372,923334691171475592),(388,1135015968889602150),(390,1053948428361777309),(394,1139539361270186141),(402,16980025517),(403,139104194322604),(405,76472675594872015193186460),(406,13909236889828251287559),(407,9298023803795214139540),(418,869291493427675166),(426,110514207752328),(429,12819292332),(433,89464348038150891925479432),(434,846809323150482300074950295576),(440,80273342496835),(441,562166742645106171718603322591614733795349),(445,108311694327940),(446,109411205955716),(447,116008275722372),(448,124804368744580),(452,1459208065542299652),(453,1459212463857246212),(463,954875284611965060),(470,66498041211150266479837212),(472,13423403142),(473,15436669062),(475,144294679154210597108698960016868626284550),(479,16980025501),(483,74357424264358147099312296),(484,118757524660360),(485,117108257128581),(488,65289853509026811628535944),(497,14765719757),(498,12953493680),(499,106114683666462),(500,112709740839044),(501,73753182904654541010337960),(502,186922681524277),(520,12839492372788234780700),(521,32039854998555396720312336),(522,117111478493331),(534,9335183005420965167254),(540,15705055413),(542,990910679573102740),(543,9003002018649833898131),(546,11437373172956055117855),(551,2150165700526935801809428260470790),(555,16711491737),(557,16712007863),(563,12581242475300793319484),(569,10920940892388331790341),(578,1044931881915711621),(579,16712106153),(582,2141117923599273618163753368676296418249605141),(583,990910679573217476),(584,100617462005910),(587,815235655193903188),(589,4464580466589988864008),(592,129757942939812),(595,1071984270166614182),(598,3300651863796227931292824015852478074512801798),(607,1071984270166769830),(608,11437445230550093045801),(615,972894627769270419),(618,16712106215),(625,136905574121655),(628,76169005104756330500464694),(629,10330505461644010897425),(631,136903694819497),(635,110514207752345),(636,139102181204144),(637,221520354043457043428971113717819196483125504146341894),(638,402943173672822258811090086770538495377414),(644,119688268305299409180672066),(649,201218077802574),(650,201218077605934),(662,12953510057),(667,1878068121400131634),(670,1022438075987951764),(671,8560239617486827618436),(673,76473819410093227157823638),(685,110512261243028),(688,1892550),(694,14295834781),(695,14295834760),(701,71335183601388607151308932),(703,249),(704,16712007896),(705,977373488384475176),(724,139101979844796),(725,11363577188362718978073),(726,27038940035552090550680900675133361399526603145220),(731,22972247214609227875139588),(733,1769950938648330244),(734,1787965337157812228),(735,1121526065158439108),(737,1823994134176776196),(738,1842008532686258180),(739,3514711),(740,1878051627853299732),(741,3547445),(742,1860016886029533206),(743,178283313818643190094904737796),(745,3350793),(749,3547409),(750,544992735355641878),(751,163424406791147737239764647940),(756,3514649),(757,3547417),(759,3416349),(760,3547421),(761,3547423),(765,614073574335811092039934705784),(772,139104194715838),(773,2531625),(774,3481897),(775,137454927274174),(776,3547433),(777,126034501461787381667758092),(778,1783483730447679532),(779,8117436687227991064630),(781,9002984002601856114884),(783,732948758678933967724783665156),(784,100617462063261),(785,16980082875),(786,76473266007791357574488214),(788,2531609),(790,103366643851433),(791,7674638263315883761806),(792,127007351972033),(794,14765596825),(795,3547447),(801,810742502202318997),(803,3547457),(806,3252549),(811,22972210321121080456060934),(812,12654934849062871531528),(813,3481929),(814,3514697),(816,1837536825943212090),(817,14610298737421724516418),(819,262470492037476332793191841836),(820,824251650810216583),(823,37782732284096247601995805),(824,977386682523910208),(825,8634035592734449189021),(827,1107986124788383891),(830,117112082866324),(834,80273342496875),(836,756685010740740136),(837,900800198816596040),(838,954843394345042004),(839,864771401797632064),(840,1134987379439861884),(841,80273342496854),(842,3383655),(843,76473266007797407371567261),(844,3481959),(846,2941209),(847,819735405523927094),(849,8560329682331811217544),(850,1860053722890649650),(851,1035908187637710950),(852,684627416702812184),(855,139104597409980),(859,810728206269186100),(860,657604719426961424),(861,7084373967159050666048),(862,99517144965267),(863,51177427936563469212387987540404125700),(864,3416445),(865,972894631460675720),(866,1098981675453816996),(867,139104194724016),(871,74960817064825511073480744),(873,129757943226576),(874,9334921796642577686697),(883,128656552272037),(888,1035937876733272169),(889,16644669560),(895,3991977687542609296293890848450006720660520964),(899,900803498021822473),(904,22885113960),(905,887309742174822532),(911,100617462030357),(914,4464580473187864035348),(917,106115690315806),(919,5132068673496697549942326563209236),(920,80273342496798),(929,1139532214645030940),(930,1860034478551121942),(931,76473745668179870252433608),(932,3210116292388055097364),(933,1387141674270367764),(934,9150409303414520447096),(935,58035191665068833410031680),(936,108202919607636519910301769),(937,10330568524683177787400),(938,1540278906819649555),(939,12618036865013211799574),(941,118758464233607),(957,1139529467276443844),(958,127006882062505),(968,1040432131183288470),(969,15973810381),(978,959366238378950809),(979,1103508914581086358),(988,100617461989524),(990,1540278906819698713),(991,1053942930065424534),(993,972888033719558280),(994,972888031773270166),(995,8486403092793753395252),(996,252563344724350999821138575364),(997,110512261243030),(998,129757943226544),(999,129757875667113),(1001,1116972980930379896),(1002,8560140525649903517832),(1003,119998505561551667107905540),(1030,846776247090651269),(1031,188022327517206),(1032,128655814025388),(1033,227054990180374),(1034,3210048738393241862152),(1035,11363577188362450542617),(1037,3383639),(1038,3383607),(1039,18740379517029239962648584),(1040,25691961310803128658108438),(1041,959366238378991749),(1042,10330568524683647590420),(1043,972894631594893460),(1044,990878239617597580),(1045,1139548161054572717),(1046,188022327238678),(1047,10330568530181138620424),(1048,31133234447846165530722324),(1049,127556839121065),(1050,1860034478551121945),(1051,7969952822025367494789),(1052,134702322122872),(1053,2150190453584585897409895756611588),(1055,119307280253000),(1056,119305065267224),(1057,139104597278908),(1059,1544781406935744532),(1060,2072733),(1061,139102986346669),(1062,2941271),(1064,3416405),(1065,9003074081740625051817),(1066,689132662241525788),(1067,1053948428160475305),(1068,15089819494550180372486),(1069,8117540287063462060180),(1070,12953551017),(1071,9150292209824074612856),(1072,977366891314610204),(1073,1387138925356941332),(1074,16980345020),(1075,136903694672053),(1076,106115624304809),(1077,846776247359185044),(1078,139103791612079),(1080,900819985864597567),(1081,104465887019158),(1083,1053947328648847525),(1084,3416373),(1085,16712007861),(1086,74357719601440899416244374),(1087,810740302977540228),(1088,869295345141883030),(1090,100617260679318),(1091,3210116305032505925652),(1092,128657357668549),(1093,12953567401),(1094,1139538263033618601),(1096,905329639316308104),(1097,262470492037476332790507159556),(1098,100617462030484),(1099,972870438781919365),(1100,1044959372659728548),(1102,7822122094977765023765),(1103,1067474069576982676),(1104,1139539361270243502),(1105,1121496924677243028),(1106,245138425051357206955090681877),(1107,1396149973036736550),(1108,7674768858908179153032),(1109,1544764912113598486),(1110,26297272838392927807021076),(1112,8633932011042128601238),(1113,74355948493290008633311256),(1114,128655813959837),(1115,106115624206397),(1116,11363577191111095369757),(1117,1071984268019105965),(1118,462804790350073675779050220645598882185245),(1119,16845750444),(1120,93695551328666361425813529),(1121,810733700538114069),(1122,136905708339381),(1123,15975348768584749072392),(1124,8634116660276118233255),(1125,11363577185613537116185),(1126,1053948428361834670),(1127,1053946228801650845),(1128,7084401004151520624668),(1129,1098977826827509908),(1131,1139538264241578148),(1133,2793753),(1134,2810165),(1135,26297162157928486757777430),(1136,206716306792489),(1138,27808430166941764950343700),(1139,227806659927586938473215590408),(1140,648565628093014025),(1141,1022421581635739802),(1142,11437373174605322436639),(1143,1067469673342738564),(1144,819702964561322007),(1145,1265540635704983572),(1146,1396146124611698710),(1147,1044959372659425413),(1150,1053969318680010888),(1152,8523260544995784310824),(1153,11437373172956055117849),(1154,9298023808193998979227),(1156,99517748904069),(1158,26296534923593984560586772),(1159,130857454641328),(1160,1368207),(1162,2040009),(1166,2039991),(1167,1053948428428943505),(1168,6715317451105014849557),(1169,12544348967910376710164),(1170,12544348967910376710169),(1171,128655814000785),(1172,36573843357957120254713887),(1173,12544348966810663755796),(1175,10201784453),(1177,414379000178327572),(1178,1108016365720846502),(1179,954810955395702807),(1180,6936813527567078408332),(1181,120960776249545),(1182,272378244514514778272773226518),(1183,864738961506115607),(1184,1044953874296242312),(1185,14228750420),(1187,9002983985007522160773),(1188,2040024),(1189,2039961),(1190,128655813959861),(1191,609136019573621941037767655577),(1192,1107986125593821207),(1195,1107991623487602863),(1197,2040039),(1199,15973556400),(1200,1053948428294742161),(1201,106115154460838),(1203,8523251546600475107475),(1204,1035937873579024425),(1205,16980590780),(1207,6896633338210592205112012689809490),(1211,124807187701924),(1212,135255433986214),(1214,124806717800596),(1218,15839338672),(1219,137455463809135),(1220,139100503294127),(1222,1040435979809628310),(1223,130855844028592),(1224,99517748945029),(1226,1053942930266751126),(1227,106115154485398),(1228,1139539361270259893),(1229,1108016365921902769),(1231,609121814252488070783233523847),(1232,1121500773102297223),(1233,1139539361538744494),(1234,12544348966810663952413),(1235,1135011022027219100),(1236,73752444949314401467441285),(1237,1540287703248683081),(1238,127006345134249),(1239,1135007169977704471),(1240,1035927976699158551),(1242,1121499673590669476),(1243,1121500773102297238),(1245,106115154444463),(1246,1098981675319574661),(1250,3088695),(1251,923324245609709713),(1253,13691781184),(1254,170979897286678),(1255,1040435979809603750),(1256,1098981675453816980),(1260,1697874653382606856),(1261,4464580457792821968904),(1262,127558852673712),(1266,8560325196876743254212),(1267,11437229051169768464409),(1268,9076843046387410460847),(1269,1671254),(1271,959372835784401053),(1272,106115624304785),(1273,127007351972016),(1275,1071984270166999238),(1277,2941239),(1278,1878047779361161236),(1279,128655813984433),(1280,73752444949314404689027219),(1282,47282691186711),(1283,127558852591782),(1284,887308094182588581),(1285,13208337187768711651407),(1286,9076653868811560542377),(1288,16980590812),(1289,16712007833),(1291,128658364178609),(1292,127557309145264),(1293,7785431306752970793092),(1298,9003056050848098713748),(1299,16980582646),(1300,1099005867595309229),(1301,1099008067021627556),(1303,1540287703248609302),(1306,12654934865557425012774),(1307,99517748977797),(1308,2040021),(1309,1035925232349929606),(1310,129757942980784),(1312,12617964804669589348377),(1315,10330415389101976133654),(1316,16980123821),(1317,13691453464),(1318,1535760461839351828),(1319,1860034479021023257),(1321,23019331688),(1322,76473782561669116780339374),(1323,9002826357370961207429),(1324,3210116308882340356127),(1325,103366241099924),(1326,8117490716677409751173),(1328,106115422920873),(1330,2072796),(1331,4464580457792821968916),(1334,136901480063145),(1342,10330307299411780313096),(1344,8560104494653659848837),(1346,96766755192968),(1347,4464580490782197825556),(1352,4464580470438883541014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612836,get4 s2612836 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612836 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e7438e88b50f61 0xc40c5820f80b6 0xc601980f50192 0x1e8c400857312f1) (w 0xc5438d418b8b66 0x14044b584a50932 0x62c1c1805b0abe 0x18540ee8235035a)) (q (w 0x1a942c2858b04ae 0xee445283850cc6 0x32421283a3074a 0x15e435a86110d56) (w 0xa640c981910742 0xde624187148317 0xde428084df0941 0x1f9225bc19114ca))) (q (q (w 0x62c25b870309ee 0x170c2de83a10192 0x63c01980cb0172 0x214401884330706) (w 0x16cc21285790d5a 0x95c30982e08317 0x63c2e18285052e 0xbdc17780aa852f)) (q (w 0x1f2414b829d06ba 0x16dc1ed83f707f2 0x1844323818b09fa 0x180c2ef86b50b96) (w 0x2e406580330b76 0x21440188433031e 0x2ae21285790d5a 0x2ac38e8849100d)))) (q (q (q (w 0x206c22385b30192 0x10942bc85dd0d56 0x1a942c385b48157 0xe8c45283850cc6) (w 0x1bd20c5c299084a 0xe841aa42978262 0xe0c355881b088e 0x109435688510866)) (q (w 0x77402482970092 0x185441d84b10472 0x16d42cf85890a56 0x1b0435a861101ea) (w 0xfdc10785bd0d2a 0x10cc2db83db0f92 0x177401986ad10a2 0x1aac40d8447031e))) (q (q (w 0x62c11cc4250af2 0x16f405881930536 0x216436480cb0172 0xc4219818f0066) (w 0x1774355881b088e 0x10942bc86ad10a2 0xa5e06480ab041e 0x83c11c82f31075)) (q (w 0x10cc2db83db0f92 0x177401986ad10a2 0x1aac40d8447031e 0xa662da84250af2) (w 0x76414c8303043d 0x13f42db83f907ee 0x1ad430885bb0c06 0x1aac40d84470066))))) (q (q (q (q (w 0x2144219818f0bba 0x16d421285790d5a 0x76c12c85ce843f 0x16f411c829905e6) (w 0x16ec30184fd041e 0x1ab44288433031e 0x206c22385dd0066 0x1ad430884250d56)) (q (w 0x83e10f85b50af2 0x4fc1a18187010d 0x83c0fd81f904ba 0x19042ef85f3043e) (w 0x16f42fb85ed0bb2 0x13f42db83dd07b6 0x1ad430885bb0c06 0x1aac40d84470066))) (q (q (w 0x1ab442884330bba 0xa5c0c784250af2 0xcc42c86c90162 0xc40c780b90196) (w 0x1774355881b088e 0x32405584250af2 0x8dc2e781da8063 0x63c2de861504b2)) (q (w 0x8f40258030810f 0x11a402b80a08063 0xd840b5815680af 0x66410a82fd0436) (w 0xbc441d40ab82ea 0x23c0b6836105fa 0x63c0ef81d90b9e 0x4f40ab413f82ea)))) (q (q (q (w 0x1f2409f835d04ae 0x16dc1ed83f107f2 0x17f410080ab09fa 0x170c00081750c06) (w 0x5c06685df0b76 0x12c0c780570866 0x27c2d983570062 0x17c43088647047a)) (q (w 0x1ab442886b50bb6 0x1aac40d84470066 0x2ae2ee84250af2 0x4f619b833d0c29) (w 0x534227840f02dd 0xd6c165413f829e 0x1bb427b8794829b 0x145425881ad029a))) (q (q (w 0x22f42db83db0f92 0x16d42cf852b0b0e 0x171436486a10742 0x10942198383031e) (w 0xe941dc84ac829b 0xd0c09f814c829f 0x7ec0fc8219043a 0x17f410081990426)) (q (w 0x16f42e180010c82 0x63c00a80cd0bbe 0x1ad42f9809f01ea 0x1a5435686c110a2) (w 0x1aac40d84470066 0x562ee84250af2 0xd9209fc48d0ef1 0x1aac40d80f5075a)))))) (q (q (q (q (q (w 0x4fc23485dd0af2 0x13ec15b818c82d7 0x31c23a85bb0c06 0x2c40c7813f02d6) (w 0x1ad4308809f01ea 0x1aac40d84470066 0x542ee84250af2 0x171436485b482d7)) (q (w 0x5ac219801702db 0x63c01986ad10a2 0x15e4355881b088e 0x5be2ee809f084a) (w 0x55c18382f50c29 0x6c40b9808f02d2 0x16f40ef81d90b9e 0xbd42cf408f831e))) (q (q (w 0xc1c0a641698b12 0x63c2de86150426 0x7e4043414d82d2 0x5bc0478169029a) (w 0xfc41fb83f90f92 0x42db820107b6 0x5c0a780cd0bbe 0x63c00a816b0866)) (q (w 0x17c4308809f01ea 0x1b0442886b50bb6 0x111c01986950d5a 0x10942bc86ab1036) (w 0xc411e804b0bba 0xf6c20840018156 0x20ec04381d8802b 0x9c41554031831e)))) (q (q (q (w 0x10d421b83f5076e 0xe9421282830376 0x229c0ea83c4810f 0x198423b833507e6) (w 0x109445286a508ca 0x23e21886870506 0xbbc0ec81af0c29 0xa0c14e835d05ee)) (q (w 0x6bc11f8242813f 0x162c00d82570672 0x10cc3528385076e 0x144c043808f114a) (w 0x214431b83a3074a 0x6ec359865d0d5a 0x1a842e184250d56 0x1ad42e588b90b8a))) (q (q (w 0x23e0c982830af2 0x10d421b83f50b6d 0x3360da81b88157 0x1f241ed80150411) (w 0x64c04780ab019a 0x18dc2d988b9013e 0x214435a85cb0c22 0x1aac14181bb0d5a)) (q (w 0x1a1c2de84250af2 0xb6433040158b8a 0x23414e837308ca 0x172c025818f0a12) (w 0x1aac14181bb0d6a 0x2361d184250af2 0x6bc10b82d90c29 0x76c0ef829d0d4a))))) (q (q (q (q (w 0x10cc1dc818b04e2 0x18441d28087011a 0x1ab442886b50b96 0x15e435582830376) (w 0x1b242e185bd084a 0x12c0c780150b8a 0xa0c0dd81fe810f 0x171436485c30d56)) (q (w 0x1ab44288087002a 0x1094025818f0af2 0x157c2d084a4811b 0x27e0c7816c811f) (w 0x162425882410035 0x130404f859f0a56 0xf6c1fb87c9036a 0xa6c04684330b6e))) (q (q (w 0x1a5436086370326 0x5435582830376 0x1ab442880870156 0x42408785790d6a) (w 0x6e212804b031e 0xc0c352803104e1 0x6ec0b6859905e6 0xa740c785c30506)) (q (w 0x63c00a80870036 0x184408781090096 0x1aac14186b50b96 0x218a00ac4250af2) (w 0x5400dc0cb032a 0x562bc86b50b96 0x1ce2018ca650e81 0xc244b5808f0932)))) (q (q (q (w 0x1a942c280310742 0xee40ee81ad057a 0x7f422784330706 0x10940c88199042a) (w 0x1ad4308810d0d56 0x17f42bc86ad10a2 0x4242e182710746 0x113a018c3a5021e)) (q (w 0xee415e84330376 0x1a92043c1df03b2 0x1d415e815705ba 0x10cc1dc838503b6) (w 0xd7412f835f00ae 0x175c2f8810d06ae 0x170c13885bd0bda 0xe8c0188087074a))) (q (q (w 0x111c00a8077006a 0x184435688511036 0x1aac084810f0d6a 0x63c00085dd0af2) (w 0x1b242da84250096 0x1774084810f0b8a 0x1d6025818f0002 0x21c03a825b0b69)) (q (w 0x214435a86110062 0x5403b80350d5a 0x63c08785c50d92 0xe8c2ee81090096) (w 0x15e4355881b088e 0x22f2018c4250002 0xaf40dd86a50b0e 0x11d421983b90c3e))))))) (q (q (q (q (q (q (w 0x1ad430882710062 0x1dc01a86ad10a2 0x4242e185fd002a 0x1774087804b031e) (w 0x1aac40d8447074a 0xc621280010af2 0x16dc21981550b69 0x7640da87c907b6)) (q (w 0x171436484250332 0x43c08485c30bfa 0x173c0c0815680eb 0xf6c1ee85ad0282) (w 0x10940aa84330b6e 0x1844323810d0d56 0x1ab442886b50be2 0x4242de85ed0af2))) (q (q (w 0x86c2da818f021e 0x43c2e286c90432 0xd403a81fb0212 0x2144212881b088e) (w 0x1ad432386110d5a 0x63c2ee85790d56 0xf8433086a4810f 0x6d415e87c904e2)) (q (w 0x1d40fd808703b2 0x214435a86110c8e 0x1aac40d84470d5a 0x171401a84250af2) (w 0x43c0c781090b86 0x97c2da40758bba 0x541ab8056810f 0x15e4355881b088e)))) (q (q (q (w 0x15e00085dd084a 0x10cc02b8345027d 0x173c2d683db0b6e 0x43403a8255010e) (w 0x1ab442886b50c22 0x206c223801500ee 0x1b2421285790d56 0x12c0c781090b8a)) (q (w 0xc400085dd021e 0x167c28a80fe80af 0x7640cc821903f2 0x5a40da85cf04b2) (w 0xf7c1fb87c90b5a 0x11d421985b707b6 0x214435a861100ae 0xd434a86ad0d82))) (q (q (w 0x206c223801500ee 0x16f421285790d56 0x170c2fe85c50d42 0x43c025818f0212) (w 0xc601880010bba 0x4fa008c0110e51 0x434025801107ce 0x18442398255018e)) (q (w 0xc400b84330d6a 0x206c223801500ee 0x1ab442885dd0d56 0x621280010af2) (w 0xeda008ca650f6d 0x21fa00ac385074e 0xc625280178046 0x1edc3d188b50e45))))) (q (q (q (q (w 0xc04152403580b6 0x145c49a40578326 0x1a4203ac5710932 0x26540898077822a) (w 0x159c145890911a6 0x16c3c687030f46 0x28423f804c810f 0x152424e404d80b6)) (q (w 0x23e05b844e811b 0x10d204fc4cd0939 0x126404f40b782a6 0x31e02d8810813f) (w 0x1892066c05b0421 0x16c44440ff80b6 0x50602d8314827f 0x23320a6c05b119d))) (q (q (w 0x16c186414f80b6 0x55e02d894c82ab 0x268a0b4c05b10ed 0x16c450416b80b6) (w 0x5be02d899882db 0x1efa0b9c05b123d 0x16c47e418780b6 0x1e02d80068317)) (q (w 0x249a0c6c05b12c1 0x16c005419980b6 0x3602d800c8017 0x19ca0d8c05b1335) (w 0x16c4ff41b980b6 0x76e02d843883ab 0x9220fcc05b142d 0x16c45a41fb80b6)))) (q (q (q (w 0x7fe02d8a5483fb 0x1a5a100c05b10ad 0x16c373420980b6 0x84602d88c8841f) (w 0x150a109c05b1161 0x74c000405b80b6 0xd344ab83c68003 0x1ada10ac28b0ae6)) (q (w 0x23c21b4217800e 0x1c006869e811f 0x87600686908437 0x1c006800b0d4d) (w 0x402586e8843f 0x8de26c8a068097 0xdb41b4826102a9 0xa0c1964239869a))) (q (q (w 0x53c0638368847b 0x8fe1f2826104d6 0xdb41b7831d018d 0x2502121c2790483) (w 0x2892124c07109da 0x95e0d084e10ace 0x31a12cc1bd029d 0x2c10b425b8a0a)) (q (w 0x141424f4217801a 0x95a12ec4e1033a 0x17c0e842978706 0x14140fb81ef0f9e) (w 0x9e427080c7033a 0x9e41b6834f069a 0x67428284a08533 0x19c0fb429b89c2)))))) (q (q (q (q (q (w 0x3434442ab873e 0x8041b642b7800e 0x217418f830f018e 0xda41a38200857b) (w 0x8044dd42d986de 0xb7616c830f02d6 0xb862b1816f13a1 0xbbe3bb80c50dd9)) (q (w 0x876003800b0439 0x2002099c45f0265 0xe841d282f18efa 0x83622f820c85e7) (w 0x128217ac0b1150d 0x292a17ec4e10a02 0xa0429b43018a1a 0x92622f8248860f))) (q (q (w 0x1baa184c1bf03e5 0xc3646186e30192 0x1b1218ac8490e11 0x16cc377431d8342) (w 0xcd62d9878e865b 0x283219bc5b30d1d 0xa2c19188d106b6 0x70c34743398ae6)) (q (w 0x4741ad80a9059a 0x59c0b182ad0456 0x58e40685730516 0xd4c1ad814d10d5) (w 0x58e19c81628687 0x210a1a2c1c31109 0xdb20b7c56302de 0x16cc3bc4355818e)))) (q (q (q (w 0xd7e2af81fe86bb 0xd96131826f0199 0x203a0f8c4ed03e2 0x3f452343738206) (w 0x1c8c15e870e870b 0x1b8c12186ee874f 0x3f40b88a66875b 0x1c34121878e8773)) (q (w 0x7f43b043c58ebe 0x1f143d443c78e12 0xaf43d143db8ce2 0x90c3d443dd8f1e) (w 0x159c18e43df8e2a 0xb621f0c319063b 0x265c49f42d98642 0xf9e32b812687cb))) (q (q (w 0x265a1f9c1030bb9 0x1d7c3b085dd01ea 0x1de21fbc0010eba 0xfe63db878f05c2) (w 0x4d609a88970d75 0x84a207c52d07b9 0x7ec3ba421386b6 0x2aa208c75f0ec2)) (q (w 0xa5c21940ab8032 0x146c292443190a2 0xff4189816d06ca 0x163c28385a30b4a) (w 0x66c36244398ac6 0x34005800e889f 0x52c1e24473800e 0x1236121877888ef))))) (q (q (q (q (w 0x248437644ad912a 0xd9c12c8962896f 0x1c3c12cc34d04f2 0x12b423b44fb8516) (w 0x96437744ad8162 0x12dc14584fb017e 0x12c00084ad061a 0x3d41f242599266)) (q (w 0x1e3c11f877687cb 0x265c1f286ee895b 0x3f439443e581ea 0x12b41f286eb096f) (w 0x966025825907cb 0x52c1f083390639 0x1234000804b08ee 0x11d430b43398096))) (q (q (w 0x11a43c7870d0eee 0x11d40b787b687c3 0x5be234823f0e1e 0x1c2c49182bd0f19) (w 0xf840b78779061a 0x203c33c88510672 0x12c12c83e50096 0x1bac11f86ee82df)) (q (w 0x5be025816f07e6 0xfdc256871f1265 0x344070868e84b3 0x22144cb81c3112a) (w 0x12b4145825901ea 0x14b43bc425987ee 0x58a19cc3f7095a 0x4020a5c14b01ba)))) (q (q (q (w 0x1c3c23a83f90e9e 0x11a4256823f0296 0x4061fb833904b2 0x42ee810d0e4d) (w 0x58e28689ca8297 0x24cc33c80b10861 0x1cb212cc425101e 0x96612c810d047e)) (q (w 0x920b1c1630b45 0x296c4be83110292 0x11d438781a10d7a 0x962ad8469085e) (w 0x1edc2c7856302c5 0x9611f8469004a 0xaa40df826303d9 0x163c2b185a702da))) (q (q (w 0x1a3c23a805f0f6e 0x37406880e10e1e 0x96411f8469004a 0x960b781010296) (w 0x52c01282990ef1 0x1bb2012c16f0202 0x3f4381410191e2 0x40417081498e82)) (q (w 0x10942d985dd05ea 0x39c354414b804a 0x5220b1c6e301aa 0x3d408082131096) (w 0x52c23485b30bba 0x17720a4c04b004a 0x5260a486eb096e 0xfcc2ee810d0dc9)))))))) (q (q (q (q (q (q (q (w 0xd120a4c1490297 0x78c4be416f8516 0x136428b89f7140e 0xe8439983a50e72) (w 0x96607a81310266 0x11fc068800b0d11 0x158c42588d314ae 0x1d7c3ba828b023a)) (q (w 0x134c25142998002 0x86a19cc97d05eb 0x1e8c21c821b8016 0xbce17987e487c3) (w 0x206c22383e105c2 0x109414b84330cda 0x1a4214bc0f50266 0x47416881c3064a))) (q (q (w 0x3841f085730516 0x3d414c829701a2 0xbd440042978bba 0x159c0d083a512fa) (w 0x26c214cc3830fca 0x1ccc1d281a10672 0x1c9c09982990ac6 0x10cc22380b10706)) (q (w 0x1aac428881b086a 0xae408685790d5a 0x10942ee80f5052e 0x940a485b30002) (w 0xa5c026878c852f 0xb4a026c0250b66 0x158c07a824b03fe 0x1dd42ee85730b1e)))) (q (q (q (w 0x21a14bc0010ebe 0x1e8a043ca650236 0x147c0fb407780ee 0x210c18982a906ca) (w 0x1dc2c785630b46 0x38409581290926 0x1de14b808701a2 0x1a42043c469010d)) (q (w 0x29943d184e90386 0x1dc04380d101c2 0x16cc0268469052e 0x1c9a03bc149004a) (w 0x4e2043c00104b2 0x11b402f83b70576 0x10dc391869107ea 0x2c406e80d101c2))) (q (q (w 0x46c0c78425010e 0x54c00080f50e4e 0x43c428881b088e 0x1ab4355810d0212) (w 0x109403b85790bba 0x13401281490b66 0xe8c00a808e80ef 0x282043c46d084a)) (q (w 0x16cc026846900ee 0x11ac1444025804a 0x10d421b84470032 0x136431829f134a) (w 0x1de21b80ab0541 0x23e06280c90759 0x3d449f872b10e5 0x6414440a181fa))))) (q (q (q (q (w 0x2ae1ba87250542 0x2ac14080a10789 0x44d2846b075a 0x10d435586b50b96) (w 0x15e43568851086e 0x12c04784250bba 0x90c38240ab804a 0x43e1d680fd0e5a)) (q (w 0x284043828100ed 0x10d4019837501f2 0xaf438140a1884a 0x23c1ee80a10dde) (w 0x172c42880ab021e 0x17742bc86b50d5a 0x111a047c0250096 0x52c212808f14a6))) (q (q (w 0x120c18080fe811f 0x314177830d0e06 0x17742d980f5052a 0x1bea050c025011e) (w 0x14440d681c50962 0x15cc1ad832705aa 0x3fc28785330502 0x11a40c4829e8157)) (q (w 0x281a087c703086a 0xea437d81c509b6 0x1bd400c85bd0cc6 0xbe42368087054a) (w 0x30c08780ab0dc6 0x3d402586ed0e06 0xfb434a86b50b96 0x111c2d980330742)))) (q (q (q (w 0x11a42ee86ab1036 0x28421b843507ea 0x15e43568851084a 0xf9a043c025011e) (w 0x4042ee40ab82fe 0x71425887388187 0xc9c16a8511035a 0x14cc140857306b6)) (q (w 0xfb434a80770a1e 0xe943be87388203 0x1d0438280ff0202 0x1ad42e580f50096) (w 0x111c2d980330742 0x10d423486ab1036 0x15e43568851084a 0x30c2ee80f901fa))) (q (q (w 0x9404780a1010e 0xfd404380f90156 0x17ac0508435086e 0x1ab442883ed0d6a) (w 0x1aac40d84470066 0x23c2ee84250af2 0x1c6a025c14b004a 0xe943be87af03fa)) (q (w 0x22fc4c340878742 0xb24137893d011f 0x7cc0fb81ad037a 0x62c3d784e10346) (w 0x90c09a86bb025a 0xf141e38573084a 0xe0c14d40a18002 0x84c02483c10157)))))) (q (q (q (q (q (w 0x3d405040c38262 0x196c296870f0186 0xf7c04384470cf6 0x10941e283c70ab6) (w 0x9406480b10002 0x161c29b40878096 0x14242198015114a 0x1c9c09983df0746)) (q (w 0x3d4086881b088e 0x177435686ab0b7a 0x21c1418579047a 0x46c0c78001084a) (w 0x32406580b90162 0x21e388804b004a 0x2860898a5d0d75 0x28407f889f0425))) (q (q (w 0x7ec3a1870f1396 0xd620883c5006a 0x1c9c1d382430e59 0x21c01a85dd021a) (w 0x9400080b10192 0x20401640358096 0x68c03380db000e 0x10dc387868f0706)) (q (w 0x203c33c88510a5a 0x109407a8113022a 0xb600083c5078e 0x20621280ab086d) (w 0xe943d78901046d 0x19b440d84470742 0xf7c21282430102 0xdb2040c3c5078e)))) (q (q (q (w 0x202043c34d04d6 0x21c1ed870f076a 0xf141e3802d0426 0x1c444d2402d8002) (w 0x12c0128425005a 0x206c026402d806a 0x1ab435585cb10a2 0xb414185790d6a)) (q (w 0x46c0c78025084a 0x20aa016c0350096 0x13621a84690abe 0xb2c0ff847f1395) (w 0xe943d789010f4e 0x134336881b088e 0x11a42078010809b 0x20600084111266))) (q (q (w 0x1edc1ed858f0099 0x3d41098205010e 0x109420883dd0102 0x8640cb404d8002) (w 0x218c14f84370032 0x1ab408485cb10a2 0x15e411e85dd0d6a 0xd4016804d0506)) (q (w 0x63c0128001084a 0x1dd2016c04b0236 0x7040a04035862a 0x134c24c8843097a) (w 0x1362b884830abe 0x1e541d280818f36 0x3241d087a30e1a 0x120c44f80fe810f))))) (q (q (q (q (w 0xa4c3c8871a8143 0x28438a800f074a 0x84c098806705e6 0xd409980870cd2) (w 0x2c42d980f50002 0x9bc29140358192 0x26ba043c4d90a2e 0x13439c40ab8572)) (q (w 0xe840558733074a 0x42d987270266 0xd408680b101ea 0x15e4355881b088e) (w 0x9401685dd084a 0xd408687050096 0x1aac40d84470192 0xb42ee84250af2))) (q (q (w 0xada01ac0250096 0xd405b404d8016 0x43ba86ad10a2 0xb421285790b66) (w 0x3d43e587328157 0x30e3e587e4816f 0xca411980cf02c9 0xb3c1a880ff0142)) (q (w 0x2dc08380770502 0x84c2b9811b031e 0x11a406187cb0f2a 0x1c5407a8425086a) (w 0x1e8a03bc0f50f96 0x62408840a185e2 0xd7a05bc469031e 0x163c2b982cf1312)))) (q (q (q (w 0x30c040870c8187 0x170c13886a50502 0x119405080b7020e 0xe941d18387057e) (w 0x3d408d818f00ee 0xfd423480330742 0x1de2128437086a 0x1e541d487910fb9)) (q (w 0x642de87cb0cc6 0xa0414382a5002a 0x1dc45c82f908da 0x3d408d818f0156) (w 0x16cc01986b50b96 0x1774355881b088e 0x10dc21a83f50096 0x1ab44288425006a))) (q (q (w 0x56012802d0af2 0xa7c00c82f7032d 0x54141810910c6 0x111c0198035086e) (w 0x1aac2e588511036 0x15e42ee86b50d5a 0x12c08d818f005a 0x560008425004a)) (q (w 0x82200cc3470199 0x13b44f240258a02 0x661a58018805b 0xce0e384d303e5) (w 0xd61d28659088d 0x1384280855f0119 0xe0c234804b9422 0x206176872480ef))))))) (q (q (q (q (q (q (w 0x1fea046c1d506d5 0x13c40d681c50962 0x20b44a880a189e6 0x1aac29b881b0d2a) (w 0x2ae27984f50d5a 0x2de2d98325100d 0x258c16687b106b6 0x1ec2061c28b0ae6)) (q (w 0x3d44cb811d016e 0x28434d85c7101e 0x43b7879d0186 0x156a050c0150f0e) (w 0x43439d40b781ba 0x28600a80a10bba 0xa0c2bc81bb0d55 0x1ab418380aa8187))) (q (q (w 0x13cc27a85790ae6 0x30c3ce80010ede 0x600a84250142 0x269423a830508cd) (w 0x1c8405f8700802b 0x2ae42687568143 0x121a061c45d09dd 0x88c1ad40cb8ab2)) (q (w 0x3e62b982cd03da 0x113a07fc74d0239 0xd143e94101829a 0xa2c07080d10e9a) (w 0x28c1654107912a 0x7bc0f982470d9e 0x22540e984e71502 0xc740b681bd0342)))) (q (q (q (w 0x12ea084c80b0fc6 0x1204379410f8a32 0x4a621084930223 0x290209ac8db1049) (w 0x5fc09a4149946a 0x109405087011256 0x108424941358e42 0x100c13182aa8297)) (q (w 0x25f412b814d093e 0x159c05b80dd055a 0x1f8a05bc4e10342 0xb1c0c183a500de) (w 0x1cfa037c049103e 0x1ffc03781538676 0x7dc0f781ad0422 0x534188832304c6))) (q (q (w 0xec3e9406f83a6 0xd9406a81f703de 0x1bc31682ad101a 0x68427080b70e02) (w 0xe9410687e280df 0xcc22580470ffe 0x19b402f881b03e6 0xcbc070896f0fa6)) (q (w 0x109421784e1016e 0xce35e85950342 0x2de28084e1093d 0x18b44bb88d70199) (w 0x7cc0fb824502da 0x33436783088313 0x235c147802906f6 0xab44bb82af0946))))) (q (q (q (q (w 0x139c0d081d30c5a 0x3740a682ac831f 0x6260d08188832f 0x128c24f802911dd) (w 0x15142a382b30053 0x1c0400081068377 0x1bb2083c0010f42 0x41e083845714da)) (q (w 0xb341a9810106b5 0x70c2b385730203 0x225406a80e70fa6 0xa2c00084750e42) (w 0x84607e873e83ff 0x39c3e981c30201 0x15cc145889501aa 0x28449940e78002))) (q (q (w 0x7fc108856701ce 0x178a073c0010236 0x47c3ff810183ca 0x7b40f7804909b2) (w 0x5b41b281bd0342 0x79600084250626 0x169c07880a30859 0x3c614589d1137a)) (q (w 0x424000821103c9 0x1c84050817f01e2 0x46c217884b077e 0x426000880b1072) (w 0xc6c36a82d901e1 0x3c408487b481e3 0x202c41c811b085e 0x11fc37940f18002)))) (q (q (q (w 0x39c40580f10213 0x2312073c0010f42 0x3c627281a10376 0x39c2ae81e58186) (w 0x1cfa073c42f020e 0xd5c0198107821a 0x1ba019c00101ce 0xcc38081350206)) (q (w 0x40738425085e 0x92420f813e8067 0xcc11f87b480df 0x11fc50840338002) (w 0x2dc00f839f0a92 0x684270818905fa 0x44058839085e 0xc4c1b28a3c81cf))) (q (q (w 0x39c276818f0a02 0xcc000880b1072 0x146c131895e8067 0x140c1c784a081cf) (w 0x157421781e4826b 0x157407840338066 0x4065878a81e3 0x11fc10b40338066)) (q (w 0x1cfc48687a08313 0x4e409d874d0162 0x1f8c41f8071112e 0x63e1d983d48273) (w 0x139c0d183970941 0xe5c351818e83cb 0x139c3a681150346 0x2c4099418f80e2)))))) (q (q (q (q (q (w 0x8ce12281d083ff 0x1f4a11bc38313f9 0x23c25a423d8526 0x6b40de82c904de) (w 0x13840d181f303ee 0xe943ab867b0d32 0x4212818b0ffe 0x1f8a047c0f50ae6)) (q (w 0x19c0478841031e 0x23e00087010e9a 0x46409880cf0bf5 0x62c3ff866f0e42) (w 0x33e000821304de 0xa6c2948419073d 0xa4c16881e70a0a 0x33c033805f0fa6))) (q (q (w 0x84c2b9842f04de 0x202c01983b50002 0x62c1d940cf8002 0x4cc0798071041a) (w 0x23c06787e30272 0x202c17d8295085e 0x43da87010066 0x1cfc19d8a58811f)) (q (w 0x1e843da8033019f 0x1cfa047c08f0002 0x20b414f40f38002 0x178c43c881b0267) (w 0x5e409cc1210bca 0x84406282fb0e7e 0x23c40580010066 0x1ffa047c0010f6a)))) (q (q (q (w 0x32423a80871062 0x1e843908231021a 0x14b412180c70e7e 0x9e4000836f06da) (w 0x1c04420806e810f 0xcc00080870fc6 0x21e04780011016 0xccc3d081711041)) (q (w 0x90c1b6852d0e42 0x5c4472418f84f2 0x3f40c7423f88ea 0x14a20c7c0010e7e) (w 0x63c0474243882e 0x482043c033010e 0xe841e9408f82f2 0xcec410418f8092))) (q (q (w 0x15fc043424582f2 0xeac1d48892810f 0x46411e87908493 0x8f615e87b48233) (w 0x12408c80350ffd 0x210a01ac6690262 0x2da08cc4830282 0x95e2af8a110a92)) (q (w 0x406487210906 0x24cc234825684b3 0x1e843a681a304b2 0x12a12cc0010e02) (w 0x1dc21b42718706 0x9c401a40779266 0x7fc39087e30906 0x1e8421280b10192))))) (q (q (q (q (w 0x19e442880770002 0x1c0412c8425101e 0x67402d40358002 0x157c28085a304ae) (w 0xd407a80010212 0xcc06780010f42 0x21c11e8001010e 0x43c06640358002)) (q (w 0x206c176813280b7 0x17942f1884310f2 0x1cfc07e81790242 0xcc01a80c50906) (w 0x1de00080870abe 0xcac0258419041d 0x20b445c404b84ae 0x17942f188791036))) (q (q (w 0x5fc39f80fd0242 0xd406280770e42 0x21a03bc0010066 0x403b87b505ba) (w 0xb5c10c82028267 0x205c465823b02a2 0x19fc31b85cb0586 0x221c40789330582)) (q (w 0x4cc3d082830206 0xd406280870b2a 0xd600080770066 0x482012c4830049) (w 0x11fc10d40778bc6 0x23e07e808e810f 0x272a099c0cb0069 0x155c24341518912)))) (q (q (q (w 0x80e455844883ff 0x289a10cca49018d 0x155c3a3423b8ad6 0x210c20286f2847b) (w 0x182428e816b0d5e 0x9662af8a49018e 0x28241cf831f0b51 0x133424e849f0056)) (q (w 0xae24c855f0a02 0x412cc2590ffd 0x8ec12c42718476 0xe5c0d484a284b3) (w 0x6a42d4839e8503 0x12741c7820e8513 0x130c3634297893e 0xdbc31181d48533))) (q (q (w 0x75428c82988543 0x9c4150830f02d6 0x25ac2a482968533 0x28f214bc5010abe) (w 0x140414b830f03aa 0x9c414c87dd0986 0x127418d82888533 0x1264280802b093e)) (q (w 0xae26186f10abe 0xa2621783b510ba 0x1404291825106d9 0xa2413c816b04a3) (w 0x10bc14c83b50056 0xae12c82710986 0x1f8c26f82970fc5 0x80e086820284b3))))))))) (q (q (q (q (q (q (q (q (w 0x1d9a12cc23b04b1 0x4261885d052e 0xac12c8001098e 0xa0c101873e84b3) (w 0x1e82101c425036a 0x1dcc101827183f6 0x1e2c401802b006a 0x80e11d82590636)) (q (w 0xa2626181d510d9 0x9640b5830f0406 0x5ac14480008407 0x80e1018259061e) (w 0x14c0ee860b053d 0x95413281b50506 0x8640fd836d0f42 0x8663c580c90992))) (q (q (w 0xd410084c304a1 0x5ac39082190ee6 0xbb418783210636 0x200c101802b028e) (w 0x131400040358476 0xae0158203006a 0x13e201ac4df052d 0xc3c0ea816b883e)) (q (w 0x1c005868a8403 0x206c1b94203801a 0xc9a10cc8170c4e 0x16a44e542518a36) (w 0x127c1f5849d0452 0x1ebc2af85010932 0x96626181d3098e 0xfec20082090655)))) (q (q (q (w 0x2dc24e81a3073e 0x1ebc280855f0932 0x1d8426183b5098a 0x8a43ea41a384b2) (w 0x1d2c3c786bb0426 0x32421a86750b96 0x79417681510e1e 0x44280896b08d2)) (q (w 0x165421286ef00e2 0x9643b087790986 0x40d1858f0f52 0xac217823b0f6a) (w 0x17ac1c2872c8347 0x54421a870f0cea 0x68c062801108d2 0xac3bc8595084a))) (q (q (w 0x12741c789ca8023 0x131c3d487af0932 0x14042b184c30996 0x93c1e681f082a3) (w 0x98c3d485230a52 0x1ebc0b68313098a 0x127c2a4849912d6 0x5443b081a105fa)) (q (w 0x1ed400084c30a02 0x442b1823b0056 0xae2ba887c8023 0x5060a0832904a1) (w 0x127a084c10914c9 0x1bfa0a8c3eb0442 0x68e2998287050a 0x28aa0a0c1410619))))) (q (q (q (q (w 0x8d433341e5899a 0x82611484a483e3 0x208a11ac1930539 0xa2c4c8424f8516) (w 0x4d626f813484a3 0xa0205bc55f016d 0x15d44f442598ace 0xa0621387bc84cb)) (q (w 0x1ba142c4c706c5 0x157c08c406f88be 0x6ee29c81ba8233 0x912124c3750491) (w 0x137411e424581f6 0xa1e05e83b8847b 0x8f2144c0550ea5 0x299211eca270a8a))) (q (q (w 0x1440934087810e 0x245411e42978306 0x114109423d885e 0x8340c5888d0766) (w 0x4220c5c071083e 0x14640b64109847a 0xe7c20c85a90a42 0x12640f2849d0352)) (q (w 0x6a62808563099a 0x178a106c9fb0965 0xecc3e1423d8b9a 0x52429988de8533) (w 0x234c07f41498206 0x1dfa07fc28b04a2 0x148214ec7150192 0x25ac20f816d0a36)))) (q (q (q (w 0x1f320b6c5010b1e 0x42400084c302a2 0x54624c85010abe 0x11fc10f84c70099) (w 0x5b40d442a194ca 0x130c21782a102a2 0x83a0a8c1090002 0x1274012804b08fe)) (q (w 0x4261849903ca 0x544084801106ae 0x87a012c5010abe 0x2da0b6ca6508fe) (w 0x1c005800d0702 0x2994397847f0322 0x157c0a884250b1e 0x62c0a041a98a02))) (q (q (w 0x32453286af06f2 0x130c0b684c50352 0x14042af81090002 0x21a0a0c02502a2) (w 0x10d433a85cb0e96 0x1abc1768a6508d2 0xa62043c5010abe 0xa7443080710016)) (q (w 0x120c04380c9061a 0x5b42628a6508fe 0x54400084250282 0x12a043c109004a) (w 0x5ac13181190312 0x21c3c284c50efe 0x441ab8001004a 0x1cc2008c1510212)))))) (q (q (q (q (q (w 0x1c1c04025801a 0x2dc23f800b001a 0x54400881a104ae 0x23dc013843c8023) (w 0x11fc4a14027873a 0x126426888988097 0x2de12380cc810f 0xdea084c25f03bd)) (q (w 0xe741cc800b001a 0x5060c184ea8233 0x1dea0a8c10311e1 0x1c006837f06f6) (w 0x11ec24984190016 0x18a43a5416b88aa 0x6d454841898242 0x62e0818283098e))) (q (q (w 0x6a637080510fc5 0x77e08681030dc9 0x83203bc74500ed 0x79646f82c30a62) (w 0x110a0a4c1490a6a 0x20ba106c4a50c86 0x4e2107c7e300aa 0x14c43a8424781fa)) (q (w 0xa6628882579356 0x6d41d281030291 0xa7605180ee8293 0xa8652785e3105d) (w 0x522144c8f30511 0x12c53241498992 0x50e0a182ab8022 0xabe08188130d55)))) (q (q (q (w 0x42201ac2010069 0x9a4066410980a6 0xdd41bb84468403 0xef4009838a84d3) (w 0x1c1bf42b78786 0x1e14262877e8577 0x826104820c857b 0xf3a106c0e30a7d)) (q (w 0xaba15fc3d9007a 0x10a43aa42af8f8e 0x2ae05584b28583 0x99425c88bb0199) (w 0x7e430785490b26 0x15e2132c34d0a2e 0x6bc0d942c793b2 0x10f4106843a8367))) (q (q (w 0x282c2988446841b 0x6cc07b82c285af 0x2d614180b50182 0x12ec25c80470399) (w 0x32452689a481ef 0x60c0bc86cc8193 0x73602781248367 0x1d216cc419042d)) (q (w 0x8d216ec561008e 0xa440ea42358606 0xbbe0aa836885c3 0x1e0a178c0a3022d) (w 0x2e40f542f38286 0x7ae26385788173 0x290217ac91d0d3d 0x11f421e42f791ba))))) (q (q (q (q (w 0x50c40542f988aa 0x7b60e181ec85fb 0x258a180c0e30881 0xc0e14589970086) (w 0x1a4a0b7c11502dd 0x205a183c113022a 0x32217bc42505ee 0x6d447a40c9860a)) (q (w 0xa2614182888613 0xc3641383930a7d 0x7960da83a503c9 0x28020a2c4530289) (w 0x11e41f1430f8ad2 0x28c054815e8627 0xc3e215830e82bf 0x5860b0890502cd))) (q (q (w 0xc0218ac3f10715 0x37c17c4301872a 0x14bc29a801481bf 0x90e2858242802b) (w 0xbe628184e10a51 0x120452e431f8832 0x94e12980888643 0xdaa192c00301dd)) (q (w 0x15fc3c5432782aa 0x9962ba82648653 0x1e140fc89f3042d 0x426584c70efe) (w 0x105c50c432b8652 0x64409a432f89be 0x766197825503b2 0x27a195c32b0f05)))) (q (q (q (w 0xce608c809f8a06 0x11543c180010f01 0x158416e83b0868b 0x1e321a5c2bd068f) (w 0x1a450d435f8b66 0xa9e13e82a680d3 0x85a1b1c0e31351 0x24192436988f2)) (q (w 0xf0c18a83c0864b 0x1406d8320862b 0x36e20482d6800b 0xb5e08a81130d19) (w 0x2de16f8223016d 0x140c2b28031080d 0x1be405e87188063 0x1e420343218f06))) (q (q (w 0xb7c15840798736 0x2b44c643738516 0x29e2b380a706e6 0xb8c173896713a1) (w 0x12642ba80a70aaa 0x332053c5670516 0x159c24c81c91452 0x28c16841c9814e)) (q (w 0xb8e2ba81c90516 0x69c24f82310569 0x724171805b0ace 0xa2c24c8575014e) (w 0xc12c83b080b7 0x12ec25c81cb06fa 0x145c02d84990aea 0x29e2b38a2880b7))))))) (q (q (q (q (q (q (w 0x7261be85170971 0x61a02dc4cd00b5 0x1be20e5c28b11a6 0x1272171c6f70022) (w 0xd143c542e78232 0x1e2c0008782868b 0x159417343738f02 0x1fb400887f685cf)) (q (w 0x5e00b840686eb 0x5a21bbc4790099 0x2f453e43798522 0x12e23d804a870f) (w 0x3fa1a2c94b0689 0x9a43eb40ff8ace 0x1de081807684d3 0x792106c5650419))) (q (q (w 0x159410441e58992 0xe2e22f83d68413 0xe563f284c51001 0xe7638180c50f19) (w 0xe8e0818679101d 0x214440b859d0869 0x109406283a310f2 0x9dc0c7844a8747)) (q (w 0x179400084c3084a 0x141451e418f8cf2 0x140c00b813484ef 0x27e1c7809e802f) (w 0x2c003837d0ac1 0x140c36943a7801a 0x107c00084c3074e 0x5600a80c88753)))) (q (q (q (w 0x298438588b70431 0x14a428280cd018e 0x130c38480e704f2 0x24ca064c41f0002) (w 0x131c0648475017e 0x1d8205fc1030002 0xa8a064c7af098e 0xd940f083ab86b6)) (q (w 0xe3c09a832f0536 0x131c3ba8573043a 0x4400083a91002 0x8641ac8902875b) (w 0x68413c878d0f6e 0x273410e8135065e 0x1e8c03787030206 0x20042638775075a))) (q (q (w 0xd661d480010022 0x16cc2e588cb0ef1 0xcb42128a410cfe 0x7a41e983a1066a) (w 0xe3c00084c304f2 0x7a609a81a10322 0x3140c7859d0b91 0xdec53082170432)) (q (w 0x2c4e580cd0206 0x39c10d800d000e 0x14a4282832f084a 0x16cc20f80010986) (w 0x63e1978a4b06b2 0x7a413c85b31395 0x63e0c7841f06b2 0x7a606281db0eb9))))) (q (q (q (q (w 0x1b44393817700ed 0x1d7418c836b04fa 0xb1416183330506 0x40c25581e9139a) (w 0x174c0bb805880ef 0xecc3298727005e 0xe0c00983d30712 0x10d421b804908e2)) (q (w 0x426188ad0ea6 0xd641d4841f076a 0x19e4428867f0bd6 0x7a408184250896) (w 0x1d8400080bf00ee 0xd641d4876d0b66 0x4e0c7875f0dd2 0x1e142d981db0191))) (q (q (w 0x131c37d879b0746 0xea4000801303a6 0x7343b6401386b2 0x1f43d786dd0472) (w 0x2494203871b0b66 0x27942f588510916 0x140c407867f0cf2 0x1ce410f80fd071e)) (q (w 0xd6420f80010986 0x4c1d486fb0752 0x88409a804c80b3 0x1de2828a3d04de) (w 0x33408b829110e5 0xd9205fc00b001a 0x4d419781e10546 0x131c03b8573017e)))) (q (q (q (w 0x1d8205fc0e70986 0x122c00b82150b66 0x2fc026838f13ca 0x107c261807706b6) (w 0x131c00983590752 0x2792009c00100b2 0x1bc0264017871e 0x130c2638059802e)) (q (w 0x117c1d4841f0002 0x5c10f40778026 0xea4009845f00ee 0x4e20f80010986) (w 0xe9a00bc1f913b9 0x130c28b82270832 0xe7c00f81f680ef 0xa6c0ce85290832))) (q (q (w 0x1dc378826f0a0a 0x16cc3d7401f8986 0x87c20c82f904f2 0x1ea203bc6f11002) (w 0xbe413c80bf8b66 0x13143f282030832 0x441a386f100ee 0x1da203bc0010026)) (q (w 0x1eb2064c7e9098e 0x39e3da87ab00ee 0x63e26883970945 0x1f8a06bc0d7087d) (w 0x3320f0c0770afe 0x7a62a8829104ba 0x1d5a10cc4570ee9 0x1e8a10dc425108e)))))) (q (q (q (q (q (w 0x864381810309c6 0x1dd427287f90ab2 0x30e0618774843f 0xe7410d83bb0245) (w 0x19fc2f5870301e2 0x1f943f784250eae 0x30c26a88010266 0x1dd440387ef0432)) (q (w 0x51410f87f90ab2 0x15415040c38eea 0x24543f240f18676 0x1c0c0a487f88267) (w 0x30e09980c31296 0x30e061895b1001 0x30e061891d0f45 0x202a099c13f1281))) (q (q (w 0x26b2061c0c300ee 0x51613c87cf04b6 0x1d2210cc2370bc9 0x154c4a3421b818a) (w 0x133407b421f86c6 0x1fbc06187f881ef 0x7a62a081e8844f 0xd7a11bc313042d)) (q (w 0x15dc194425b85e6 0xa6e1cd843c84bb 0x992100c2750401 0x1e341ae8265899a) (w 0xa8612e878b05e6 0x96e12e825b0f15 0x1de2151c0770f05 0x7a416742f384b6)))) (q (q (q (w 0xade32682b6859f 0xb3a194c07d012d 0x1ac24242cf9102 0x2b433e878080d7) (w 0x10c3c1811700ee 0x1bc16782cd053a 0xd9c4d381e900d6 0x130c15e88330032)) (q (w 0x1de40fd823904f2 0x1e14263875d04b6 0x15cc12e878b0542 0x1be07e844c80d7) (w 0x2b63c187290f8e 0x114410b83691275 0xcac1b48780822f 0x96c3bc852d0eba))) (q (q (w 0x45c40d80ac83d3 0x15e437583730d56 0xb640f48493068a 0x9743c582a100d6) (w 0x2b622a823680d7 0x2b408bc2a30f01 0x742056c25d0f16 0x6740f781f70076)) (q (w 0x1dda0f4c26f09c2 0xd52035c06b055e 0xb6410b85250a16 0x2bc03581f90a2e) (w 0x9743c583690af2 0x1e2a035c2f30f06 0x279211bc25d0696 0x114410b8631071a))))) (q (q (q (q (w 0x1ac2618237083e 0x9743c5811705e6 0x1ac05686ea80d7 0x1440bb89da80d7) (w 0x124c20c89ea815b 0x45c23c89ea822f 0x284423f89ea822f 0x76c03542178b1e)) (q (w 0x185400d85bc846f 0xcfc1a081050216 0x130416182350e6e 0x6d435a86370b96) (w 0xa0c3e087f303d6 0xec200dc1db00d6 0x7e42b082dd12be 0x6c3f881058a2e))) (q (q (w 0x145c24c80f68037 0x7a406340f78ae2 0x1dac0a2888b069e 0x253a00dc2b90036) (w 0x1cda085c36d05c2 0x1b6c02782c702ee 0x10340f841db84fa 0x11ac25884b302aa)) (q (w 0x10d4112871908e2 0x14d40c98195134a 0x1c9415285ab0a66 0x3140ed836b05da) (w 0x214434a810b0df2 0x1ad435686ab0b96 0x1dac3f881eb098e 0x14b42b9826500d6)))) (q (q (q (w 0x6c3cc8157069a 0x129200dc7c10fe6 0x152408c89eb0a06 0x89425885110b62) (w 0x14cc0c88193032a 0x1f043f98725054a 0xc20aac4c70aca 0x4644f5853d0832)) (q (w 0xc6058832108fa 0xc40ed88b702a9 0x1ad435585cb0d2a 0x42c0f584c70df2) (w 0x15cc132806b0fe2 0x1cda018c76b02ae 0x1be43cc828313ce 0x9f4474828482ab))) (q (q (w 0x115408b41db84aa 0x16cc3d6801b0fce 0x1aa08bc2170ff2 0x5541b5814f829e) (w 0x6d431b861103b6 0xc40f587990d6a 0x1be400d87e70ed6 0x27aa00dc1050fe2)) (q (w 0x146c00d8279063e 0x1494133801a8063 0x10643c9850309c2 0x7aa00dc03113d6) (w 0x3dc3f888c1138a 0x1b6a018c7990ed6 0x1f6c21084c5015a 0x138441987f10a52)))))))) (q (q (q (q (q (q (w 0x141407d8031028a 0x31c3cc873703aa 0xccc1a7834d0692 0x1eb408b86f90036) (w 0x6e10b87f90b66 0xc620f84d7002d 0x762016c41f0059 0xc6c03540f78c1a)) (q (w 0x126426680a681f7 0x159419c89ca814f 0x16e02d806a822f 0x87a0a2c4790535) (w 0x2502096c569025a 0x107c09f83b3007a 0x1f640f087da807b 0x216a09fca39122a))) (q (q (w 0x13c1c3415588f2 0x1ac461889c809f 0x76e03b893683b3 0xeca0f0c2730485) (w 0x7420f83d30062 0x137c09a83910006 0x1bdc00986f883d3 0x1cd40e686d883e3)) (q (w 0x76e03b81db0ed2 0x1a057c479015d 0x1dc38b41e983d2 0x1dc4a1421f8e32) (w 0xe14035422593d6 0x1ad410a87310bd6 0x292a10ac6a703d6 0xb402682150216)))) (q (q (q (w 0x34239803106f6 0x15b42b9834d0016 0x55c035402d88a2 0xec01c82ca8217) (w 0x6c0168224842b 0x6ac09a402d83d2 0x55211cc4df03c2 0x1dc3f4415588a2)) (q (w 0x55401882438fe2 0x11441e840a38146 0x11401c80310486 0x11620f80a307d2) (w 0x1cdc3b581cd0db5 0x9f404c40a383b6 0x324009801a8133 0x28c2f486b30af2))) (q (q (w 0x26444880138952 0x10c01f803903e2 0x10e07a841f022a 0x4e009827d065d) (w 0x7c4009827905f1 0x11402183e90226 0x4e05780f5083e 0x10e27681e10425)) (q (w 0x4c02189970471 0x202009c1e9005a 0x1b5c12481990182 0xa0441682c1089a) (w 0x1aac2f5881b039a 0x1d9c37881eb0d6a 0x1ac37a852d01fa 0x1f74189815708aa))))) (q (q (q (q (w 0x1ccc1f787db0fbe 0x4c1018013068e 0x1f6403b87da805b 0x1aa009c013005a) (w 0x7e451d402d93de 0x10e4b1836710d2 0x1bda022c1430035 0x107c09940819296)) (q (w 0xa3c06c82b48147 0x3260818a048183 0xaea06cc179103d 0xbb41b741338016) (w 0xa240ca826882ab 0xae40528615016a 0x207416181af1036 0x622052c2830206))) (q (q (w 0x1cd418280b582e2 0x55e14a81d90e2e 0x29614182350149 0x62600889230185) (w 0x75a0ccc31900d5 0xddc24941af84fa 0x1c9c07e80ac83af 0x1b442bf87730ed6)) (q (w 0x2b621785830dd2 0x5a0ecc1050de1 0x1d9c0568421099a 0x5e2bf877303b2) (w 0x1db41d2806f0e4d 0x15e4355881b002e 0x160c3b586e903b2 0x10bc3b3857f0ee6)))) (q (q (q (w 0x5c189804c802f 0x1da403b876a802f 0x15fc3b98017009b 0x13422881d6802f) (w 0x15fc3b98017083e 0x11641c9820c802f 0x2b6075806a809b 0x5e2d980170ec1)) (q (w 0x5c3ba81430ed5 0x1aa00bc57f0ee6 0x26dc03540dd81ba 0x75e147806a81d7) (w 0x5120ecc5650671 0x1aa0a2c45501c6 0x66c03541db8646 0x786159806a8337))) (q (q (w 0x1aa0d2c1a500d5 0xac403541e985a6 0x7c6185806a83d7 0x1aa0fcc31700d5) (w 0xad403540e581ca 0x836156806a8407 0x3ba109c80d00d5 0x159c03540ef852a)) (q (w 0x35606a806a846b 0x1aa068c0d100d5 0x3b403540e181c2 0x8e62ae806a81db) (w 0x1aa124c56900d5 0xa2c035419f833e 0x97614a833084b7 0x1aa132c28d00d5)))))) (q (q (q (q (q (w 0x68403542678622 0x69e0d3806a8343 0x1aa0d5c2950355 0x1b1403542698552) (w 0xa164da806a8503 0x1aa0a6c14d00d5 0x47403542899146 0x92e125806a823b)) (q (w 0x269a0b9c17300d5 0x20dc035428b852a 0x6e60dc806a851b 0x1aa147c9a100d5) (w 0x1884035429b85ca 0xa8e51b806a8543 0x1aa154c49700d5 0xa5410542ad8f4a))) (q (q (w 0xabe3dc806a8417 0x1aa032c06500d5 0x93c03542b190f6 0x946128806a849f) (w 0x1aa159c49100d5 0xc74035416382c6 0xae61a1806a856b 0x1aa0cbc19700d5)) (q (w 0x3fc03541bb8376 0x96612c806a81ff 0x1aa104c2950411 0xa5414e42bb90ce) (w 0x58614a8160853b 0x1aa0b7c16f00d5 0xc0c03542bd861e 0x72e0e5806a8583)))) (q (q (q (w 0x1aa161c2950649 0x4b403540c18182 0xb1e14a830c825b 0x132035c0a700d5) (w 0x6c3fb404d852a 0x1fb44ad87e8814f 0x63e24c818e852b 0xb3e03e838f080d)) (q (w 0x1282169c051070d 0xb66281852907f6 0x9600580070049 0x99e13282670405) (w 0x83216ec94b0fd9 0x4406142e181c2 0x87e10f87208187 0xe3c28184df0939))) (q (q (w 0xbb64a587f685cb 0xc1a179c57f0fed 0x6c17642f984a2 0xc1e00d82f28607) (w 0x105403484590d85 0x13626f804c80d3 0x1054185c3fd0265 0x4ca026c04d00d2)) (q (w 0xe4c2b2885307fe 0x13403484150a9e 0x134185829a809b 0xdf2026c41500d2) (w 0x107c1ec83cf00c2 0x1164026830109be 0x1361c98565082a 0x18626f83930309))))) (q (q (q (q (w 0x21c00e800d06f9 0x1842b784790766 0xb1c031856e803b 0x13400e80030586) (w 0x9c077400389be 0x10ec21e854f0856 0x1341c985650006 0xb94005400389be)) (q (w 0x3a406b854f06fe 0xc1c985650876 0x612001c00308fa 0xc15e84df06fa) (w 0x105c15f401d8726 0x153c14640278016 0x9c00e404d84b2 0x137c001804d0726))) (q (q (w 0x7621581328007 0x9e28281a70941 0x1ffa001c4510005 0x1360d681b500ea) (w 0x1fda030c1a70405 0x1f62031c7e3145e 0x52417140698292 0x443ec829505ba)) (q (w 0x152c08c820880eb 0x14044328a110a92 0x5c008804b00ea 0x1fda008c03505e6) (w 0x460a1801103fe 0x4201ac16b06e9 0x3ec0a34011808a 0xcfc22240118022)))) (q (q (q (w 0x15cc15c82cc8097 0x104c15b407584b6 0xad400b40878cc6 0x3a61a6832c81af) (w 0x3be3cb80770f31 0x5a07dc53511c9 0x7dc00b41338342 0x3440eb81e0828f)) (q (w 0x61603286e082d7 0x7aa0d0c26505d5 0x1fb20ebc53b0a9a 0x231c33a41eb8006) (w 0x5a0c4c18900a6 0x139400b405f80be 0x7ce0f9801683ff 0x532101c88b002d))) (q (q (w 0x53612d82cd037a 0x22ca104c41b0651 0x73c16842598ae6 0x15cc12d825906a6) (w 0xa14110899e84b3 0x3a40ed807b0e02 0x3a62b9825b06b6 0x1084110c8a90015)) (w 0x3a416a803b0082 0x1b8c2b9825b04b2 0x1d3 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,1745097),(2,112710479192197),(3,1671301),(5,1671303),(6,1671315),(7,702641815212294172),(8,16980123703),(9,106115153993800),(10,4612172453921891459101),(11,1376296),(12,106115691372716),(13,991318),(14,14295916748),(15,954873083776147561),(18,1671198),(19,127556503576628),(20,73753035303672658330419349),(21,8781695141205171814550),(22,959372835784204340),(24,15503794369),(25,761165517469425716),(26,139104865165432),(30,1044961571884310727),(33,7121298999747462709382),(34,2072697),(37,11437373171306787676191),(38,1116958681976872999),(39,10330415394599534272529),(43,11363433064927097757716),(44,70126184012814280738152488),(45,15503646772),(47,84121834545192),(48,9002857882568352759860),(49,12618689949084137873430),(50,972861641883426868),(52,524947026748403106550892535833),(53,15503564852),(55,1540278906014392345),(58,6752269530584723914804),(59,8120885333),(60,71334740884036637108084869),(64,136903425425432),(67,446468079780808867576428799230444495716368),(70,106115624304826),(71,10330568530181138620436),(76,936854835097092232),(78,684615316571127832),(79,134155922415817),(80,9150287705672744869909),(81,127557845983368),(82,562197647966791730944219014152751562432537),(83,2031702),(85,2109625644049759195789689912344598),(86,117108525670452),(87,14295867593),(90,148569429399759833485304578068),(91,12819341489),(92,14647097636781151133702),(95,900825486979965000),(96,9002970478055991173172),(97,8322211925),(99,12953575596),(100,3691192343),(101,2039977),(102,12483674284),(103,74957828426544600312111157),(104,84122639949876),(106,86321663205428),(107,103366374359080),(108,160950945486616464427092983816),(109,108211478896886720404004943),(110,86321931657268),(111,117111142981785),(112,84122639835188),(114,117108257234996),(115,136353670496320),(116,38219016975767597517381476386590654488),(117,1121500773102043188),(118,117107988668468),(119,116560447348790),(120,26296830094017161244958745),(121,1116949888031694878),(123,15680655811084628074534),(124,57128497286855859746668680),(125,27808430027330176501858324),(127,9150409303414319022132),(128,10367534088020646502422),(130,1892545),(131,1116958684124471319),(132,89464347903048400192700433),(133,12953509940),(135,9076843046387410395302),(136,136354274189432),(139,127007888769088),(140,1745093),(142,100616857894964),(146,10330316306611169271816),(148,1117011465380962424),(150,7859002109165579575348),(153,11073388584),(154,13758963876),(156,26296350424615403810635796),(158,14610298723676822274079),(159,2039880),(160,10330505479785952755729),(161,2072663),(162,117111746928773),(163,1044931881580167208),(164,3800421132487614603289),(165,14765719697),(166,74355948520328650103693364),(167,106115557081140),(168,100061396803607),(169,1116958682648141879),(170,12953452605),(171,524933729376030558131255975958),(175,846763051743076492),(176,623988277804234892915739033653),(177,5608481308422950846488),(178,8117414171427267035276),(180,105015844151461),(181,1098968479300739124),(182,16980426854),(183,824251650810110004),(185,106115623952436),(194,74961370498670719922503696),(195,100617260728470),(196,17281728725311295388871088463302262801),(197,36573806464465124410597401),(198,106115490046097),(199,1099005316161634437),(203,783716505653289012),(204,106115556941876),(205,95119098552372),(207,92919806599220),(208,9224227824150619832372),(209,487301963811353665401371977905545115148292),(210,95118292983860),(211,11611185204),(212,9150485859658302169097),(213,774711505958502453),(215,7674768878700193783944),(216,135255903707313),(217,79169199546393),(220,959364588843016244),(221,9113736524087724113972),(228,74357498236005664011894916),(229,1098978924459884596),(230,10330361345906179227665),(234,12953534641),(235,138001326964788),(236,15503892685),(237,103915459944500),(239,83568722632727),(240,1098976176620339252),(242,31133049917338539434254358),(244,1107989974219931700),(245,136352931709012),(246,6752301057431852613767),(248,106115557187636),(249,1044926384022028328),(252,106115557072948),(253,16980123831),(254,12953510045),(255,16712015912),(256,12483698833),(257,12953567272),(260,923334691171475598),(261,1135012671898640437),(262,103365100077108),(263,5679688767732671858479633814249497),(264,1116958684124225559),(265,846769649215381556),(266,104465886683271),(267,2072662),(268,1265619802891370516),(269,3210116303932994347033),(270,16913105020),(271,136353670201372),(272,7674552679528794226823),(274,14228750457),(275,16913170556),(281,1035927981732978822),(282,2007092),(283,1581108),(284,16712114228),(285,2072825),(286,1265541735216627734),(287,309510702520417535216155017236),(288,12953452701),(289,126458065264742),(290,3136239256746529644569),(291,26296350424615404213313556),(292,16443416628),(293,1107986125392363572),(295,959367337286344756),(296,100615582687284),(297,16040190086),(299,108211478923908868997832777),(301,12282388532),(302,9298010295745312423989),(306,12550823988),(307,9002853371271070253108),(308,103914923008052),(312,1139547058119573558),(315,127556839145645),(320,1098981675453677620),(322,1121499673590530100),(323,36573843357952170841579545),(324,1121496923536261172),(325,1135011021691519029),(327,1121500773101920308),(331,10330505479785952739345),(332,108211479504873220928626761),(334,5756068781163868618805),(336,100616925061172),(337,97867072053300),(339,130857722978449),(340,689132665597231156),(341,16980279383),(342,959364588171894836),(343,100616321007668),(344,16712007732),(345,100616455241780),(348,7047480487808127369268),(349,136903694671924),(352,106115154108468),(353,702645114753835061),(357,104465886920854),(359,71334740861516989435453585),(361,10330505473189151449105),(363,7822243730107432730708),(364,127557107581092),(365,16980222140),(368,846766900167876660),(371,129757943185621),(372,923334691171475592),(374,10268639318),(375,106115624190109),(376,83573018370182),(378,1121476580557750326),(379,26297272838395678129823769),(380,824242854582468660),(382,136347764326487),(385,1253462),(387,86),(388,11437445226701668032534),(393,14497259725),(394,812186592599899355134134648836),(403,869299193499730077),(407,13758963888),(411,7084207323526202368121),(419,1892552),(429,12819292332),(440,80273342496835),(442,139104865648760),(444,860288146155643045),(445,108311694327940),(447,116008275722372),(448,124804368744580),(453,8560226109437932413064),(458,9298194951023394496617),(469,1107988324952670374),(484,118757524660360),(485,117108257128581),(557,16712007863),(583,990910679573217476),(589,4464580466589988864008),(592,129757942939812),(595,1071984270166614182),(607,1071984270166769830),(615,972894627769270419),(635,110514207752345),(670,1022438075987951764),(688,1892550),(694,14295834781),(701,71335183601388607151308932),(703,249),(704,16712007896),(735,1121526065158439108),(738,1842008532686258180),(741,3547445),(756,3514649),(757,3547417),(759,3416349),(776,3547433),(781,9002984002601856114884),(791,7674638263315883761806),(794,14765596825),(795,3547447),(803,3547457),(813,3481929),(823,37782732284096247601995805),(827,1107986124788383891),(834,80273342496875),(837,900800198816596040),(838,954843394345042004),(839,864771401797632064),(840,1134987379439861884),(841,80273342496854),(842,3383655),(846,2941209),(847,819735405523927094),(851,1035908187637710950),(852,684627416702812184),(860,657604719426961424),(863,51177427936563469212387987540404125700),(889,16644669560),(899,900803498021822473),(905,887309742174822532),(920,80273342496798),(934,9150409303414520447096),(936,108202919607636519910301769),(939,12618036865013211799574),(941,118758464233607),(969,15973810381),(1001,1116972980930379896),(1033,227054990180374),(1034,3210048738393241862152),(1037,3383639),(1038,3383607),(1044,990878239617597580),(1048,31133234447846165530722324),(1050,1860034478551121945),(1055,119307280253000),(1056,119305065267224),(1066,689132662241525788),(1071,9150292209824074612856),(1080,900819985864597567),(1120,93695551328666361425813529),(1136,206716306792489),(1139,227806659927586938473215590408),(1141,1022421581635739802),(1142,11437373174605322436639),(1146,1396146124611698710),(1159,130857454641328),(1160,1368207),(1162,2040009),(1166,2039991),(1170,12544348967910376710169),(1172,36573843357957120254713887),(1175,10201784453),(1180,6936813527567078408332),(1188,2040024),(1189,2039961),(1197,2040039),(1204,1035937873579024425),(1218,15839338672),(1223,130855844028592),(1237,1540287703248683081),(1251,923324245609709713),(1253,13691781184),(1254,170979897286678),(1255,1040435979809603750),(1272,106115624304785),(1289,16712007833),(1308,2040021),(1309,1035925232349929606),(1317,13691453464),(1321,23019331688),(1346,96766755192968)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612836 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x11f400480911051 0x2465428221015a 0x1c0414782a106b5 0x1be404886f700ee) (w 0x3a4371803f0072 0x5d404e817b0d96 0x57c49c42218dca 0x57e10381db00f6)) (q (w 0x1aa405489c71495 0x3a41108163125e 0x1b2c0ba86e3013a 0x68204ec6e502f6) (w 0x75c06686a90152 0x5340de815f0426 0x58c15c807503d2 0x7b2074c6e30ae6))) (q (q (w 0xb341ad826d0336 0x27407481c300ba 0x1b940ba817b0d96 0x1c6202ec57304b6) (w 0x1cda04ec7170066 0x2740ba87350066 0x7dc15681970986 0x96c102826d0336)) (q (w 0x944398403380da 0x9ec4888a84813b 0xcc1ad82cd00da 0xce02e857304b6) (w 0x3e4164814d043d 0x19c17081310512 0x96c070819f049e 0x5ec398406d8ae6)))) (q (q (q (w 0x92410f40e18d72 0x7a40e582b90472 0x38408980d10ae6 0x1b32036c16f00da) (w 0xcc036818102ea 0x1dc39f403380ba 0x115423087370e6a 0x92c15981cf0eb6)) (q (w 0x3cc39a406d8ae6 0x454089809c81c3 0x1740ba806d80da 0x6143e9409d8066) (w 0x1c4c06f82d681d3 0x3ce0898115001e 0x3cc032812d0db1 0x1a4a07cc8550276))) (q (q (w 0x3e403b86db00ca 0x44c08a82bb01d2 0x3a617c805c80cb 0x3fc03b825101e5) (w 0x194095846101d2 0xcc04e806d02f6 0x118410f406580ba 0x1d6c09880dd01ca)) (q (w 0x92c15981cf0076 0x174019809d00ca 0x5e438240338ae6 0x9202ec03302fe) (w 0x73c51d824d0412 0x1740d9857305a2 0x196019817904b6 0x1ec0b284810015))))) (q (q (q (q (w 0x241ad835103b6 0x1cd400087368013 0x10439f8091098e 0x2416a80eb0076) (w 0x5c0d9873900ca 0xcc0bc857304b6 0x354398400980ba 0x47415c81c3034a)) (q (w 0x17400481e905a2 0xcc0bc857304b6 0x2a44e380248013 0x96497873105e2) (w 0xe4147809101c1 0x17639b8025007e 0x130c26382b10e7d 0x5a4142873e80cb))) (q (q (w 0x1ec39a809300ee 0xd6c1a8809103b6 0x9402e803f0072 0x1ce400b80650e6e) (w 0x6e40de8074804b 0x1cfc03b8735015a 0x96c39b80250196 0x46c0bc80090366)) (q (w 0x5e40bf87050066 0x1b62004c05b0066 0x9636d86e100ee 0xce39f81790e01) (w 0xe6390817f0e01 0x1a4201fc0cb002d 0x5a02ec6930286 0x924060406589da)))) (q (q (q (w 0x1d649280c280db 0x6ba048c4210131 0x19bc0614093883a 0x27613580168133) (w 0x5a054c26f002d 0x98400b40ad8336 0x32e13c80168183 0x5a070c4e1002d)) (q (w 0x9ec00b40e589a6 0x3ae131801681d3 0x5a038c071002d 0x79c00b406780ce) (w 0x3e60de801681e7 0x5a08ac1bf002d 0x71c00b412b8382 0x4ee0e28016825b))) (q (q (w 0x5a0a6c19d002d 0x70c00b415f83c6 0x5960f7801682c7 0x73a00bc1f5002d) (w 0x74c0d5416983a6 0x5e60e9827e82df 0x128a0bfc5b300b9 0x5ba0c0c2350266)) (q (w 0x16fc2518185845a 0x61424e419b8ab2 0x8dc19b41858946 0x3842b284a2833b) (w 0xdb416f825c833f 0x1a3c06580df06de 0xdec0cf814d0b66 0x53602e85950702)))))) (q (q (q (q (q (w 0x67e26580030d15 0xa7c02b81950345 0x110418280b1054a 0x1a5406f8455001e) (w 0x1aac1bf83a50b96 0x13342bc86a70d6a 0xc2b2868b030a 0xe041bd868506e2)) (q (w 0x1a4c0a6819f00ba 0x60202bc05d033a 0x1dc34940df81c2 0x15e02b814d8d1a) (w 0x1f4a0c0c1ff1425 0x1f4a0c2c05708c2 0x13740c280570b02 0x66a02bc0570fa6))) (q (q (w 0xe040e4418589ba 0x74247419b81ca 0x761bd847d0626 0x1cc407e81710271) (w 0x15c35480bd0d26 0x74007805d060a 0x13141a386a6801f 0x149a00ec68b0af2)) (q (w 0x1084048825301c2 0x12402a86b90196 0x17ac090812302ee 0x1cc407e801d0d6a) (w 0x1a2c349817f0d1e 0x3c22987d308a2 0x110a00ec0570d52 0x2c41bd856506fe)))) (q (q (q (w 0x3e007848b003a 0xbda00ec5710335 0xe9448e869f02aa 0x1a3434980cb027e) (w 0x1a9c02b86a9001e 0x914398409192b6 0x15c354800f0d1a 0x246048868f05ea)) (q (w 0x242091c00f0299 0xdec09187d3030a 0x52417a40918702 0x245434580570d52) (w 0xdec06f895b0d4e 0x1a4c3e980910702 0x1a3c048823681bf 0x17606f805d0b66))) (q (q (w 0x37e05480eb0199 0x17c079867700b9 0xe6425040f380ce 0x32c05f41238a06) (w 0x76428189690a52 0x1f6c0a187e50832 0x14a205fc4c308a2 0x16cc3d7814d8196)) (q (w 0x764281816d072a 0x131426184510832 0x14a205fc0bf0996 0x17a414b86e101d2) (w 0x1ed417d82a50c56 0x55605884190e02 0x14f42d1880b029a 0x64409982e70a92))))) (q (q (q (q (w 0x132420c81230a06 0x2fc3f181d90ffe 0x11e41cc85650986 0x2fe229845108aa) (w 0x53606580e10a51 0x5b640d83a500dd 0x53620c85030299 0x8c0b7802d0109)) (q (w 0x56c475808c805b 0x14f4010808502ba 0x159400c802d094a 0xb4c34e84ae8043) (w 0x12941408511092a 0x8ac11785250e42 0x101c01082730106 0xe9405f86e10832))) (q (q (w 0x1c040a681490f42 0x1ffc22887e308aa 0x11e41cc85650fee 0x5a2010c50308a6) (w 0xdac16182d50516 0x14f413e810b053a 0x159425285450aa2 0x5ca016c1fb08aa)) (q (w 0x1fc00c802d02de 0x106c03c840700fa 0x5243d085030042 0x11e41cc87f7029a) (w 0x11443f184550e02 0x21a010c4530ffe 0x5641e1846f01b6 0x206c34a865b05fe)))) (q (q (q (w 0x178c2f3880b0bde 0x9a409382db0bca 0x1f4440183ef0162 0x26aa016c055074a) (w 0x20e09385e31036 0x197c2f5820f0e7d 0x2cc2e28653062a 0xdfc01780830176)) (q (w 0xb422184230856 0x1f4405f842f02de 0x15401087b5074a 0x11443f184550e02) (w 0xe642b287f70ffe 0x21a016c45308f2 0x109c3a883c30816 0x179c04186950cb6))) (q (q (w 0x14f405881270bc6 0x1c8401684a5092a 0x1cc03e807f0072 0x10bc1f78079080e) (w 0xe943e88803017e 0xe642b287f70ffe 0x15401087b508f2 0x115438084510fc6)) (q (w 0x140c20d808b08a6 0xbe1088814805b 0x15401686e10306 0x1ffc1d284550e02) (w 0x1ed422887e30fee 0x202a016c4530042 0x64409985a302aa 0xb9c25085490a7a))))))) (q (q (q (q (q (q (w 0x159422a850301c2 0x11443f184790732 0x86016802108a6 0xb604d8037012d) (w 0x5ba010c1d90041 0x1294203822b0046 0xf2a011c4190a06 0x44c267403780ce)) (q (w 0x1ce0a187028073 0x1e61d7812d097d 0x1fe0a3823303e5 0x5a041c1ff0af9) (w 0x21616582d106f2 0xa4416580f90199 0xaba043c18706b6 0x39400b408b8266))) (q (q (w 0x15cc1d540178276 0x21604281f2811b 0xd3412d82c10085 0x26e05680c68087) (w 0x1e6032851700f1 0xec06680ad028d 0x26c10640b3822a 0x4ac087409b86ce)) (q (w 0x16cc07340bb81ca 0x2fe0228577044e 0x87408c84230c35 0x2fc22a8565088e) (w 0x1aac40d8801074a 0x1142d9801b0af2 0x1142d987e5072a 0x272c22a831281b7)))) (q (q (q (w 0x1ba06dc0bf01b6 0xe943a0806f94a6 0x20043f2839500e6 0x6c06d80450b66) (w 0x1314037872c80e7 0x1ea43d786ef074a 0xc00d80db00e6 0x1ce1a3806f817e)) (q (w 0x16cc0398003044d 0x13343c94073808a 0x1cc08b80e6817f 0x242037c57700de) (w 0x1ce003800d0016 0x1cd206dc20300dd 0x6c07780771252 0x36c19980c7003e))) (q (q (w 0x43439a401f80de 0x1dc14187d903ca 0x7c00d824301de 0x7c11b806e803f) (w 0x3e61898072803f 0x1ce037814d00e5 0x1ce436e80510249 0x592028c7dd0df6)) (q (w 0x17407080b38166 0x2b404d806d01da 0x36c063834903f2 0x7c03780cb00e6) (w 0x1ce22a80f880db 0x1e6c1d281511025 0x15e435586ed0f2a 0x25a400d801f00e6))))) (q (q (q (q (w 0x12c052409b80da 0x1fec3ee86fb0e72 0x26c0ef83091002 0x1ad435586370b96) (w 0x7c02280730af2 0x8dc03689690036 0x1c02e401f80de 0x243c003c00d0016)) (q (w 0x12e28b80e50196 0x7e0378105003d 0x1bc036c14d000d 0x140c14c85248137) (w 0x2384355881b0d2a 0x26c4b4801b0486 0x7c00384190026 0x1a5414c40a580de))) (q (q (w 0x238435581b11036 0x32c4b4801b0486 0x7c2b98013014a 0x146c4c740a580de) (w 0x10c0f8814f03aa 0x11e41cc80228087 0x1ce2011c5490a76 0xc9c37d871b050e)) (q (w 0x1bc288851b04ae 0x2b401185b0815b 0x2384355881b0d2a 0x1cc009809b12d2) (w 0x106402180a50036 0x7c1a68573000e 0x3d4028402380de 0x1a540d6825705aa)))) (q (q (q (w 0x1aac24d85eb1036 0x1c1c14885110d6a 0x7540d8896911c2 0x8c12a80cb04fa) (w 0x10c05280730036 0x1c20c85730026 0x7e037801f069a 0x1c00f8517017d)) (q (w 0xed4009806e803f 0x117c02c4023803e 0x1bdc20f803100ca 0x7c00d807700de) (w 0xf24005800e8087 0x2bc2288071006e 0x10c0578a4b003e 0x3dc319400b803e))) (q (q (w 0x6d4263810d11ea 0xc41218735044a 0x6c03b806f01de 0xc005801f0046) (w 0x16bc193400b803e 0x107c293851b00de 0x3bc0818157003e 0x1fbc03280cb0026)) (q (w 0x1dc1da806f008a 0x3e00f801b0016 0x4c121818b01dd 0x2c001800f0062) (w 0x7c1da806f0036 0x3e26f82768017 0x2c11b401384e6 0x19c048400b80de)))))) (q (q (q (q (q (w 0x7e149801b80be 0x8e08980d10395 0x2cc0a3806700b9 0x3740cb826701d6) (w 0x4cc11a816b01c2 0x4cc16c80068063 0x14142bd403781c2 0x7cc023807e8087)) (q (w 0xdb406082ee808b 0x1c422f80a2808f 0x37c00b405180ca 0x273c08983510036) (w 0x39409d84a70056 0x9940f040178a2e 0x8d405d8029019a 0x39424c806b0266))) (q (q (w 0x63c006801c8053 0x1e40998235013e 0x1afa006c5710052 0x76c030401d8172) (w 0x7409e4029846a 0x1a00ec1b7067a 0x15a003c517017e 0x1564041402b81c6)) (q (w 0x12404981a880af 0x186008827080b3 0xb404b8253054d 0xdb400c822f0462) (w 0x74200cc421031a 0x1960b2814700be 0x1b840d4817d023d 0x1be17e87f680d7)))) (q (q (q (w 0x1b82038c0bd0169 0x17ac4c2827d009e 0x1d400a867509fe 0x1fdc21280611016) (w 0xcbc37940158e02 0x1c61828070809f 0xe943798059005d 0x3f403887210fc6)) (q (w 0x184405873f0fee 0x1bca02cc7010f6a 0x1c8423e814b0042 0x202c3fb80fd00e2) (w 0x5dc37087b500c2 0x8639f870100b2 0x1b8401084630251 0x1c4390805902ee))) (q (q (w 0x202c380873f01fa 0x863fb87b500c2 0x1ac2f1881b00c5 0x7f400c8721017a) (w 0x3f43ff80210f42 0x6638087f70e7e 0x1ed402587b50196 0x6600c87b48043)) (q (w 0x1b840b685e30399 0x1ed43ff801904fa 0x1c043fb873f01fa 0x661a380210fc6) (w 0x7aa010c06d0f69 0x8400c87b5002a 0x1b840bb821a802b 0x15b43f6804f04fa))))) (q (q (q (q (w 0x1c043fb80150e42 0x5600c87b50e7e 0x2f40b883050271 0x15843ff401981fa) (w 0x3f440a83a1074a 0x543fb873f0066 0x1cfa010c7010fc6 0x1bc3fb87210032)) (q (w 0xba437940198e02 0x6a402a80e90032 0x1c043f180210092 0x202c00183748033) (w 0x140c16740218032 0x1cfc019824680b3 0x8417d87010fee 0x3140f54015802a))) (q (q (w 0x5600c8701002a 0x79400cc3470ffd 0xb4400f80848043 0x7e2ba80e50276) (w 0x31a015c0d30055 0xce1208047013a 0x8a402580e100c9 0xb7c030828b04ba)) (q (w 0x54065836f06da 0x11e3da80330f6a 0x12e22a83130de5 0x33c3f64061802a) (w 0x1e8402387f700c2 0x18e0708084808f 0x4dc01581630ae6 0xae00a804708aa)))) (q (q (q (w 0xac3a681450de5 0x6a015c015008e 0x11c22a802b0072 0x58c031402b802a) (w 0x264390813110be 0x11c00f87ff0ae6 0x1f8c01587ed002a 0x14379401f8fee)) (q (w 0x5c3ff80990e42 0x54023801f0e9a 0x1fdc3f1802b0fda 0x5e16c8042800b) (w 0x3cc16880a902be 0x44c1498573010e 0xac002801b00ce 0x52002c015008e))) (q (q (w 0x1f8a002c00500a2 0x1fdc3d082830042 0x1fdc3d08107000a 0x18bc01680888037) (w 0x584105822300f6 0x2643f6401f82ce 0x1f8c39087f700c2 0x72010c0070ffe)) (q (w 0x4240ee8193032a 0x191c30885cb06c2 0x1ffc26489ab0cfe 0x11543f68425068e) (w 0x5ec37984190926 0x200c3e8805304be 0xbec3f180050fee 0x7f43da80351016)))))))) (q (q (q (q (q (q (w 0x54010801b0e7e 0x804488808c800b 0x4bc016809504ea 0x1bcc03e801f10be) (w 0x1437084210296 0x8400a803503fa 0x1601081110036 0x137c003803d09ed)) (q (w 0x18d4379840108be 0x18d2002c015000a 0xbb437c40158222 0x7611d87f88037) (w 0x16005857f0009 0x1be200fc2170ff1 0x2c38040218606 0xb600587b48057))) (q (q (w 0xd6015800b0095 0x38409981230de5 0x1ffa01cc0050016 0x52400c4007800e) (w 0xe401a80a70033 0xf600580030fc6 0x5940f980b70429 0x11e070804382c6)) (q (w 0xd401c8055005d 0xc3f180a7074a 0x1e84004805b0ffe 0xe002800b007a) (w 0xc3da80050215 0x28e401e800b0f42 0x14cc29a80aa8007 0x261d281b503ca)))) (q (q (q (w 0xbe02e806700fd 0xd609080fb0479 0x20200ec0c30039 0x2c3f640398006) (w 0xe60018039007b 0x8d2025c00503c1 0x1412d4051800a 0x186002826480a7)) (q (w 0xa02031c005034d 0x141514065800a 0x1ae002825080cf 0x6ea036c0050565) (w 0x1407f406f800a 0x16e002805a80e3 0xaa2039c00501a9 0x1406e4079800a))) (q (q (w 0x1f6002819880f7 0x4ca013c005004d 0x1411b407f800a 0x20e002811c8103) (w 0xc2042c00502d5 0x1401b4031800a 0x21e00280d6806f 0x8a044c0050115)) (q (w 0x140144023800a 0x16002800c8053 0x3601c80c3003d 0x20c200fc41f0715) (w 0x11d400f87e3020e 0x604010821f00ee 0x37c030804b0162 0xbc02f8147008a))))) (q (q (q (q (w 0xc0288031010a 0x7e070807f0952 0x1c0402b891500dd 0x38400f86f900ee) (w 0x3401c800300fe 0xd8412a804e803f 0x5410f82ff02ea 0xcec476881d0c8a)) (q (w 0xc22f89490e7e 0x13240838008802b 0xc64a487e3005f 0xc4230802f107d) (w 0x2c00d81b5002a 0x39a006c00d003e 0xc040800d1296 0x1dc4a48700801b))) (q (q (w 0x13240ef8008802b 0x1be403b80151082 0x2601c801f001a 0x36005894b000e) (w 0x3437d895b0055 0x1bc02b40098012 0x36070807f0006 0x1bca00ac0690fcd)) (q (w 0x1fc48a801b826a 0x1b840748036803f 0x1d5c33f85eb0282 0x40c21280050ffe) (w 0x343f687f70fc6 0xb12002c003003e 0x40c0268153139a 0x1400187ed0fee)))) (q (q (q (w 0x643f1400d922a 0x36439b40198fee 0x6d439b833b0192 0x256c3ed87f100aa) (w 0x21c44e688c0803f 0xc00a81490e66 0x3c439c40158206 0x256c00f80150fba)) (q (w 0x2c002800d0032 0x5c447340058012 0x109439f804908ea 0x77c0a3821f0142) (w 0x32c01987f70fda 0x46c03f80e1007e 0x360018011044e 0x463d7895b01cd))) (q (q (w 0x39c01f8149027d 0x178a00ac3070006 0x27c401281cd106a 0xd200fc10300fa) (w 0x87c050847502e2 0x1fb4081811b003e 0x1f8c00980c70e7e 0x340da8149027e)) (q (w 0x89c004800b002a 0xc00283070556 0xed409f80068027 0x342bf8018800f) (w 0x2c0098011000e 0x160048003000a 0x14005857f0f41 0x89c00e8374800b)))))) (q (q (q (q (w 0x87c050823e800f 0x1fdc21280070236 0x1bdc0238078800f 0x224043807f0006) (w 0x21402e4009800a 0x1403f805100d6 0x130c021802b001b 0x21c03f85770002)) (q (w 0x32000c021000a 0x21c03f8701008e 0x24000803f000a 0x2c22d87ec8003) (w 0x26002800301c2 0x14c033807300b9 0x6a006c0050112 0x26ac3f1401180fe))) (q (q (w 0x1d4336881b0022 0x384021800d043e 0xc3fb87ff084a 0x14043807f00b6) (w 0xfc00080090016 0x26001803c8003 0x14c05880290141 0x97c0c4400d800a)) (q (w 0x5c01287e30986 0xec1118a85001e 0x17439080650082 0x2c403d81ad00c6) (w 0x1c403680830046 0x1dc380806b0e9a 0x8400180510012 0x262bf8001000a)))) (q (q (w 0x5e2007c00b009d 0x1bcc3c980590a36 0x137c20f81110002 0x83a007c00f0016) (w 0x4607e87e30202 0x340138219011d 0x1c00884df001e 0x3f4212800b0ffe)) (q (w 0x16c001803d014e 0x2408d8357000a 0x6002891d0002 0x2474000800b0e7d) (w 0x2040164001800a 0x2891d0002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  intro h28 h44 h58 h59 h64 h80 h81 h92 h111 h112 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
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
  have u47 := (R u111 Z2382 111)
  have u109 := (R u127 (R u112 (R u111 Z2411 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2414 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2416 111) 112) 127)
  have u79 := (R u127 (R u112 (R u111 Z2418 111) 112) 127)
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612836 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4152,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1057 21),(R u101 Z1936 101),Z3498⟩,⟨Z291,Z1235,(R u112 Z2370 112),Z3742⟩,⟨Z521,Z1517,(R u120 (R u114 Z2790 114) 120),Z3937⟩,⟨Z791,(R u101 (R u65 Z1704 65) 101),(R (R Z3103 u92 92) u128 128),Z4039⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1103 85),(R u120 (R u112 Z2057 112) 120),Z3543⟩,⟨(R u1 Z420 1),(R (R Z1312 u28 28) u58 58),(R u114 Z2590 114),Z3825⟩,⟨(R (R Z588 u28 28) u44 44),Z1542,(R (R u120 Z2906 120) u128 128),Z3958⟩,⟨(R u114 Z924 114),Z1765,Z3204,Z4062⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1144 21),Z2167,Z3609⟩,⟨Z473,(R (R Z1364 u28 28) u59 59),Z2646,Z3874⟩,⟨(R Z644 u5 5),Z1570,(R u121 Z2934 121),(R Z3979 u79 79)⟩,⟨Z969,(R Z1842 u44 44),Z3323,(R Z4083 u107 107)⟩⟩,⟨⟨Z176,Z1213,(R u112 Z2268 112),Z3661⟩,⟨Z499,(R u85 Z1481 85),(R u120 (R u114 Z2686 114) 120),Z3915⟩,⟨(R Z719 u80 80),(R Z1627 u28 28),(R u121 Z2978 121),Z4019⟩,⟨Z1016,(R u37 Z1879 37),Z3427,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4159,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1064 85),(R u37 Z1959 37),Z3508⟩,⟨(R (R (R Z352 u69 69) u79 79) u103 103),Z1256,Z2375,Z3756⟩,⟨Z528,Z1524,(R u120 Z2794 120),Z3943⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1735 u50 50),(R u57 Z3112 57),Z4045⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1107 85),(R u57 Z2080 57),Z3564⟩,⟨(R u65 Z443 65),Z1331,Z2594,Z3854⟩,⟨Z593,Z1546,(R (R u120 Z2911 120) u128 128),(R Z3964 u79 79)⟩,⟨(R u114 Z929 114),Z1782,(R Z3208 u128 128),Z4067⟩⟩,⟨⟨Z141,(R u85 Z1159 85),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3620⟩,⟨Z478,Z1384,Z2657,Z3892⟩,⟨(R (R (R Z670 u69 69) u79 79) u109 109),(R u127 Z1583 127),(R u121 Z2939 121),Z3987⟩,⟨Z980,Z1852,Z3331,Z4091⟩⟩,⟨⟨Z182,(R u120 Z1218 120),Z2329,Z3670⟩,⟨Z503,(R u85 Z1490 85),(R u120 Z2690 120),Z3922⟩,⟨Z735,(R (R (R Z1655 u80 80) u92 92) u128 128),(R u121 Z2982 121),Z4023⟩,⟨Z1027,(R u101 Z1890 101),Z3437,Z4117⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2011,Z3515⟩,⟨Z395,(R u121 Z1274 121),(R u112 Z2472 112),Z3773⟩,⟨Z533,Z1532,Z2806,Z3947⟩,⟨Z883,Z1751,(R u121 Z3138 121),Z4051⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1111 85),Z2135,Z3574⟩,⟨Z459,(R Z1337 u92 92),(R Z2616 u59 59),Z3862⟩,⟨(R (R Z612 u80 80) u92 92),Z1551,(R u57 Z2926 57),(R Z3968 u79 79)⟩,⟨Z943,(R (R Z1813 u103 103) u107 107),(R (R u127 Z3259 127) u128 128),Z4073⟩⟩,⟨⟨Z159,(R u85 Z1170 85),(R u112 Z2260 112),Z3639⟩,⟨Z488,(R Z1391 u92 92),(R u114 Z2676 114),Z3900⟩,⟨Z687,(R u127 Z1592 127),(R u121 Z2943 121),Z3995⟩,⟨(R Z988 u81 81),Z1866,Z3352,Z4097⟩⟩,⟨⟨Z187,Z1222,Z2346,Z3710⟩,⟨Z507,Z1503,(R u37 (R u21 Z2716 21) 37),Z3926⟩,⟨Z778,Z1659,(R u127 (R u121 Z3036 121) 127),Z4029⟩,⟨Z1038,(R u37 Z1906 37),Z3458,(R Z4126 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1081 21),(R u120 (R u112 Z2051 112) 120),Z3524⟩,⟨(R Z404 u80 80),Z1296,(R u121 (R u114 Z2516 114) 121),Z3789⟩,⟨(R (R Z564 u79 79) u107 107),Z1538,(R u120 Z2839 120),(R Z3951 u107 107)⟩,⟨(R Z908 u50 50),(R u114 Z1755 114),(R u64 Z3162 64),(R Z4055 u107 107)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1133 21),(R (R Z2143 u44 44) u58 58),Z3598⟩,⟨Z469,Z1341,Z2641,Z3866⟩,⟨(R (R Z616 u80 80) u92 92),Z1558,(R u121 Z2930 121),(R Z3974 u79 79)⟩,⟨Z954,Z1822,Z3318,Z4079⟩⟩,⟨⟨Z164,Z1188,Z2264,Z3652⟩,⟨Z495,(R u21 Z1456 21),(R u120 Z2680 120),Z3907⟩,⟨Z697,(R u64 Z1610 64),(R u121 (R u114 Z2974 114) 121),Z4011⟩,⟨(R Z1011 u28 28),Z1870,Z3385,Z4103⟩⟩,⟨⟨Z286,(R u120 Z1226 120),(R u112 Z2366 112),Z3718⟩,⟨Z516,Z1512,(R u101 (R u85 Z2742 85) 101),(R Z3930 u107 107)⟩,⟨Z783,(R u37 (R u1 Z1678 1) 37),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4035⟩,⟨(R u21 Z1044 21),(R u37 Z1912 37),Z3488,(R Z4131 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4156,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1937 101),Z3500⟩,⟨Z293,(R u57 Z1239 57),(R u112 Z2371 112),Z3746⟩,⟨Z522,Z1518,(R u120 (R u114 Z2791 114) 120),Z3938⟩,⟨Z794,Z1712,(R (R Z3104 u92 92) u128 128),(R Z4040 u107 107)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1104 85),Z2064,Z3559⟩,⟨(R u65 Z434 65),(R Z1313 u58 58),(R u114 Z2591 114),Z3830⟩,⟨(R (R Z589 u28 28) u44 44),Z1543,(R (R u120 Z2907 120) u128 128),Z3959⟩,⟨(R u114 Z925 114),Z1770,(R Z3205 u128 128),Z4063⟩⟩,⟨⟨(R u65 Z128 65),Z1154,Z2168,Z3613⟩,⟨Z474,(R (R Z1365 u28 28) u59 59),Z2647,Z3875⟩,⟨(R (R (R Z666 u69 69) u79 79) u109 109),(R Z1575 u63 63),(R u121 Z2935 121),Z3981⟩,⟨Z970,(R Z1843 u44 44),Z3325,(R Z4084 u107 107)⟩⟩,⟨⟨Z177,(R u120 Z1215 120),(R Z2273 u107 107),Z3665⟩,⟨Z500,(R u85 Z1482 85),(R u114 Z2687 114),Z3918⟩,⟨(R Z720 u80 80),Z1634,(R u121 Z2979 121),Z4020⟩,⟨Z1018,(R u37 Z1882 37),Z3432,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4165,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1066 85),(R u37 Z1961 37),Z3509⟩,⟨Z353,(R u121 Z1265 121),(R u112 (R u111 Z2462 111) 112),Z3763⟩,⟨Z529,Z1527,(R u120 Z2795 120),Z3944⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1737 u50 50),(R u57 Z3124 57),Z4047⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1108 85),(R u121 Z2100 121),Z3569⟩,⟨(R u65 Z446 65),Z1333,Z2604,Z3858⟩,⟨Z595,Z1547,(R u57 Z2923 57),(R Z3965 u79 79)⟩,⟨(R Z930 u81 81),Z1785,(R Z3210 u128 128),Z4068⟩⟩,⟨⟨Z149,(R u85 Z1166 85),(R (R Z2194 u44 44) u59 59),Z3632⟩,⟨Z479,(R Z1388 u92 92),Z2667,Z3895⟩,⟨Z671,Z1584,(R u121 Z2940 121),Z3989⟩,⟨Z982,Z1855,Z3339,Z4092⟩⟩,⟨⟨Z183,Z1219,Z2335,Z3689⟩,⟨Z504,Z1496,(R u120 Z2691 120),Z3923⟩,⟨Z736,(R (R Z1656 u80 80) u128 128),(R u127 (R u121 Z3026 121) 127),(R Z4024 u107 107)⟩,⟨Z1028,(R u101 Z1892 101),Z3439,Z4119⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1076,(R (R Z2035 u48 48) u56 56),Z3517⟩,⟨(R Z400 u80 80),(R u121 Z1277 121),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3774⟩,⟨Z541,Z1533,(R (R Z2827 u56 56) u63 63),Z3948⟩,⟨Z894,(R u114 Z1752 114),(R u127 (R u121 Z3144 121) 127),Z4052⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1112 85),(R (R Z2138 u44 44) u58 58),Z3577⟩,⟨Z460,(R Z1338 u92 92),(R Z2618 u59 59),Z3863⟩,⟨(R Z613 u80 80),Z1553,(R u57 Z2927 57),(R Z3969 u79 79)⟩,⟨Z944,(R (R Z1817 u103 103) u107 107),(R u64 Z3277 64),Z4074⟩⟩,⟨⟨Z160,(R u85 Z1171 85),(R u112 Z2261 112),Z3641⟩,⟨Z489,(R Z1392 u92 92),(R u114 Z2677 114),Z3904⟩,⟨Z689,(R u127 Z1597 127),(R u121 Z2944 121),(R Z3997 u107 107)⟩,⟨Z989,Z1867,Z3359,Z4098⟩⟩,⟨⟨Z247,(R u120 Z1223 120),Z2347,Z3713⟩,⟨Z510,Z1507,(R u37 (R u21 Z2719 21) 37),Z3927⟩,⟨Z779,(R u37 (R u1 Z1666 1) 37),(R u127 (R u121 Z3038 121) 127),Z4031⟩,⟨(R Z1039 u92 92),(R u37 Z1907 37),Z3467,(R Z4127 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1082 21),(R u112 Z2052 112),Z3525⟩,⟨(R Z405 u80 80),Z1305,(R u114 Z2583 114),Z3791⟩,⟨Z565,Z1539,(R u127 (R u120 Z2841 120) 127),Z3954⟩,⟨Z920,Z1756,Z3168,Z4058⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1140 21),Z2164,Z3602⟩,⟨Z470,Z1353,Z2642,Z3868⟩,⟨(R (R Z617 u80 80) u92 92),Z1559,(R u121 Z2931 121),(R Z3975 u79 79)⟩,⟨Z962,Z1834,Z3319,Z4080⟩⟩,⟨⟨Z172,Z1193,Z2265,Z3656⟩,⟨Z496,(R u21 Z1462 21),Z2683,(R Z3908 u107 107)⟩,⟨Z702,Z1620,(R u121 Z2975 121),Z4013⟩,⟨(R Z1013 u28 28),(R u37 Z1873 37),Z3399,(R Z4104 u107 107)⟩⟩,⟨⟨Z287,(R u120 Z1227 120),(R u112 Z2367 112),Z3721⟩,⟨Z518,Z1513,(R u101 (R u85 Z2745 85) 101),Z3933⟩,⟨Z785,(R u101 (R u65 Z1692 65) 101),Z3086,Z4036⟩,⟨(R u21 Z1046 21),(R u101 Z1932 101),Z3491,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4157,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1060 85),(R u101 Z1939 101),Z3501⟩,⟨(R Z294 u69 69),(R u57 Z1242 57),Z2373,Z3747⟩,⟨Z524,Z1519,(R u120 (R u114 Z2792 114) 120),(R Z3940 u79 79)⟩,⟨(R Z801 u48 48),Z1723,Z3105,Z4043⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1105 85),(R u57 Z2067 57),Z3560⟩,⟨(R u65 Z437 65),(R (R Z1314 u28 28) u58 58),(R u114 Z2592 114),Z3833⟩,⟨(R (R Z590 u28 28) u44 44),Z1544,(R (R u120 Z2909 120) u128 128),(R Z3961 u79 79)⟩,⟨Z926,Z1773,(R Z3206 u128 128),Z4065⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1156 85),Z2169,Z3614⟩,⟨Z475,(R (R Z1366 u28 28) u59 59),Z2655,Z3876⟩,⟨(R (R (R Z668 u69 69) u79 79) u109 109),(R Z1579 u63 63),(R u121 Z2936 121),Z3983⟩,⟨Z971,(R Z1844 u44 44),Z3327,Z4089⟩⟩,⟨⟨Z178,Z1216,(R u37 Z2284 37),Z3666⟩,⟨Z501,(R u85 Z1487 85),(R u114 Z2688 114),(R Z3919 u79 79)⟩,⟨(R Z721 u80 80),(R (R Z1653 u80 80) u92 92),(R u121 (R u114 Z2980 114) 121),Z4021⟩,⟨Z1022,(R u37 Z1885 37),Z3433,Z4112⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1068 85),(R u37 Z1970 37),Z3512⟩,⟨Z376,(R u121 Z1268 121),(R u112 (R u111 Z2463 111) 112),Z3765⟩,⟨Z531,Z1529,(R u114 Z2796 114),Z3945⟩,⟨(R u21 (R u1 Z847 1) 21),Z1749,(R Z3129 u63 63),Z4048⟩⟩,⟨⟨Z87,(R u85 Z1109 85),(R (R Z2112 u107 107) u109 109),Z3570⟩,⟨(R u65 Z447 65),(R Z1335 u92 92),Z2610,Z3859⟩,⟨Z600,Z1548,(R u57 Z2924 57),(R Z3966 u79 79)⟩,⟨Z936,Z1788,(R u127 (R u111 Z3256 111) 127),(R Z4069 u107 107)⟩⟩,⟨⟨Z155,(R u85 Z1167 85),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3635⟩,⟨Z480,(R Z1389 u92 92),(R u120 (R u114 Z2674 114) 120),(R Z3897 u79 79)⟩,⟨Z678,(R u127 Z1586 127),(R u121 Z2941 121),Z3990⟩,⟨(R Z983 u81 81),Z1857,Z3341,Z4093⟩⟩,⟨⟨Z184,Z1220,Z2336,Z3707⟩,⟨Z505,Z1500,(R u120 Z2692 120),Z3924⟩,⟨Z741,(R (R (R Z1657 u80 80) u92 92) u128 128),(R u121 Z3027 121),Z4027⟩,⟨(R Z1036 u92 92),(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u109 109),Z3445,Z4121⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1077 21),(R u112 Z2048 112),Z3521⟩,⟨(R Z401 u80 80),Z1288,Z2488,Z3784⟩,⟨Z546,Z1536,(R (R Z2830 u56 56) u63 63),Z3949⟩,⟨Z897,Z1753,Z3158,Z4053⟩⟩,⟨⟨(R u1 Z104 1),Z1129,(R (R Z2140 u44 44) u58 58),Z3578⟩,⟨Z462,Z1339,(R Z2619 u59 59),Z3864⟩,⟨(R (R Z614 u80 80) u92 92),Z1554,(R u57 Z2928 57),(R Z3970 u79 79)⟩,⟨Z945,Z1818,(R u64 (R (R (R Z3288 u48 48) u56 56) u63 63) 64),Z4076⟩⟩,⟨⟨Z161,Z1182,(R u112 Z2262 112),Z3642⟩,⟨Z491,Z1393,(R u120 Z2678 120),Z3905⟩,⟨Z690,(R Z1600 u79 79),(R u121 Z2945 121),Z4003⟩,⟨Z992,Z1868,Z3372,Z4099⟩⟩,⟨⟨(R Z270 u5 5),(R u120 Z1224 120),Z2348,Z3715⟩,⟨Z512,Z1510,(R u37 (R u21 Z2720 21) 37),Z3928⟩,⟨Z780,(R u37 (R u1 Z1672 1) 37),(R u121 Z3040 121),Z4032⟩,⟨(R Z1040 u92 92),(R u37 Z1910 37),Z3470,(R Z4128 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1083 21),(R u120 Z2053 120),Z3528⟩,⟨Z406,(R (R Z1310 u28 28) u58 58),(R u114 Z2588 114),Z3792⟩,⟨Z567,Z1540,(R u127 Z2850 127),Z3955⟩,⟨(R u114 Z922 114),(R u114 Z1758 114),(R u64 Z3174 64),Z4059⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1141 21),Z2165,Z3603⟩,⟨Z471,Z1355,Z2644,Z3871⟩,⟨Z621,Z1561,(R u121 Z2932 121),(R Z3976 u79 79)⟩,⟨Z967,(R Z1839 u44 44),Z3321,Z4081⟩⟩,⟨⟨Z173,Z1194,(R u112 Z2266 112),Z3658⟩,⟨Z497,(R u21 Z1467 21),(R u120 (R u114 Z2684 114) 120),Z3911⟩,⟨Z714,(R u64 Z1621 64),(R u121 Z2976 121),Z4017⟩,⟨(R Z1014 u28 28),(R u37 Z1875 37),Z3412,Z4107⟩⟩,⟨⟨Z288,(R u120 Z1228 120),(R u112 Z2368 112),Z3722⟩,⟨Z519,Z1514,(R u101 (R u85 Z2746 85) 101),Z3934⟩,⟨Z788,(R u101 (R u65 Z1698 65) 101),(R (R Z3100 u92 92) u128 128),Z4037⟩,⟨(R u21 Z1048 21),(R u101 Z1933 101),Z3495,Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4158,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1062 85),Z1957,Z3506⟩,⟨(R Z323 u5 5),(R u57 Z1245 57),Z2374,Z3749⟩,⟨Z525,Z1520,(R u120 Z2793 120),Z3941⟩,⟨(R Z803 u48 48),Z1727,(R u57 Z3111 57),Z4044⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1106 85),(R u57 Z2076 57),Z3563⟩,⟨(R u65 Z441 65),Z1320,(R u114 Z2593 114),Z3835⟩,⟨(R (R Z591 u28 28) u44 44),Z1545,(R (R u120 Z2910 120) u128 128),(R Z3963 u79 79)⟩,⟨(R u114 Z927 114),Z1774,(R Z3207 u128 128),Z4066⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1157 85),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3619⟩,⟨Z477,(R Z1367 u59 59),Z2656,Z3881⟩,⟨(R (R Z669 u69 69) u109 109),Z1580,(R u121 Z2938 121),Z3985⟩,⟨Z972,Z1849,Z3328,Z4090⟩⟩,⟨⟨Z181,(R u120 Z1217 120),(R u37 Z2296 37),Z3668⟩,⟨Z502,(R u85 Z1488 85),(R u114 Z2689 114),Z3920⟩,⟨(R Z723 u80 80),(R (R Z1654 u92 92) u128 128),(R u121 (R u114 Z2981 114) 121),Z4022⟩,⟨Z1025,(R u37 (R Z1888 u5 5) 37),Z3436,(R Z4114 u107 107)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1073 85),(R u37 Z1971 37),Z3514⟩,⟨Z377,(R u121 Z1271 121),(R u112 (R u111 Z2466 111) 112),Z3769⟩,⟨Z532,Z1530,(R u114 Z2797 114),Z3946⟩,⟨(R u21 (R u1 Z849 1) 21),(R u114 Z1750 114),(R u127 (R u121 Z3132 121) 127),Z4050⟩⟩,⟨⟨Z88,(R u85 Z1110 85),Z2117,Z3572⟩,⟨(R u65 Z449 65),(R Z1336 u92 92),(R Z2615 u59 59),Z3861⟩,⟨Z606,Z1550,(R u57 Z2925 57),(R Z3967 u79 79)⟩,⟨Z941,Z1801,(R u127 (R u111 Z3257 111) 127),Z4072⟩⟩,⟨⟨Z158,(R u85 Z1168 85),(R (R Z2196 u47 47) u59 59),Z3637⟩,⟨Z486,(R Z1390 u92 92),(R u114 Z2675 114),Z3898⟩,⟨Z684,(R u127 Z1588 127),(R u121 Z2942 121),Z3993⟩,⟨(R Z985 u81 81),Z1865,Z3351,Z4094⟩⟩,⟨⟨Z186,(R u120 Z1221 120),Z2339,Z3708⟩,⟨Z506,Z1501,Z2693,Z3925⟩,⟨(R Z748 u47 47),(R (R (R Z1658 u80 80) u92 92) u128 128),(R u121 Z3029 121),Z4028⟩,⟨(R Z1037 u92 92),Z1905,Z3452,Z4122⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1078 21),(R u120 Z2049 120),Z3522⟩,⟨(R Z403 u80 80),Z1294,(R Z2511 u50 50),Z3786⟩,⟨(R (R Z560 u79 79) u107 107),Z1537,(R u127 (R u120 Z2837 120) 127),Z3950⟩,⟨(R Z906 u50 50),(R u114 Z1754 114),(R u64 Z3161 64),Z4054⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1130 21),(R (R Z2141 u44 44) u58 58),Z3579⟩,⟨Z466,(R Z1340 u92 92),Z2630,Z3865⟩,⟨(R Z615 u92 92),Z1556,(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z3971 u79 79) u107 107)⟩,⟨Z946,Z1819,Z3317,Z4077⟩⟩,⟨⟨Z163,Z1187,Z2263,Z3651⟩,⟨Z492,(R u21 Z1449 21),(R u120 Z2679 120),Z3906⟩,⟨Z695,Z1606,(R u121 Z2973 121),Z4006⟩,⟨Z993,Z1869,Z3375,Z4100⟩⟩,⟨⟨(R Z272 u5 5),Z1225,(R Z2353 u48 48),Z3716⟩,⟨Z515,Z1511,(R u101 (R u85 Z2736 85) 101),Z3929⟩,⟨Z782,(R u37 (R u1 Z1677 1) 37),Z3052,Z4034⟩,⟨(R Z1041 u92 92),(R u37 Z1911 37),Z3471,(R Z4130 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1102,(R u120 (R u112 Z2054 112) 120),Z3534⟩,⟨(R u1 Z408 1),(R (R Z1311 u28 28) u58 58),(R u114 Z2589 114),Z3823⟩,⟨(R Z587 u44 44),Z1541,(R u120 Z2897 120),Z3956⟩,⟨Z923,Z1760,(R Z3183 u58 58),Z4060⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1143 21),Z2166,Z3606⟩,⟨Z472,(R (R Z1363 u28 28) u59 59),Z2645,Z3872⟩,⟨(R Z643 u5 5),Z1565,(R u121 Z2933 121),(R Z3978 u79 79)⟩,⟨Z968,(R Z1840 u44 44),Z3322,Z4082⟩⟩,⟨⟨Z175,Z1199,(R u112 Z2267 112),Z3660⟩,⟨Z498,(R u85 Z1475 85),(R u120 (R u114 Z2685 114) 120),Z3913⟩,⟨(R Z718 u80 80),(R u64 Z1626 64),(R u121 (R u114 Z2977 114) 121),Z4018⟩,⟨(R Z1015 u28 28),(R u37 Z1876 37),Z3424,Z4108⟩⟩,⟨⟨Z289,Z1229,(R u112 Z2369 112),Z3724⟩,⟨Z520,Z1516,Z2753,Z3935⟩,⟨Z789,(R u101 (R u65 Z1703 65) 101),(R (R Z3101 u92 92) u128 128),Z4038⟩,⟨(R u21 Z1050 21),(R u101 Z1934 101),Z3496,Z4151⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
