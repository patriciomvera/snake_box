import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2728370 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326251) (lf 57349) (lf 57349)) (lf 53328528777241) (lf 9224227824150620029082) (lf 105785658223678075989245982)) (node (node (lf 11342520453) (lf 3342703) (lf 11342520453) (lf 11342520453)) (lf 56628540137479) (lf 4362567712) (lf 128108608413863)) (node (node (lf 99516071190675) (lf 136351522422836) (lf 99516071190675) (lf 99516071190675)) (lf 3288719375) (lf 14832771277) (lf 16040960209)) (node (lf 10404369013426501148690) (lf 101716973625493) (lf 423386749323493398) (lf 139104127525053))) (node (node (node (lf 9463472261) (lf 3350935) (lf 9463472261) (lf 9463472261)) (lf 123705863954577) (lf 68723570810909) (lf 140202699514015)) (node (node (lf 918828892453732493) (lf 139647641436176) (lf 918828892453732493) (lf 918828892453732493)) (lf 1384489) (lf 1613893) (lf 128108608659625)) (node (node (lf 47830433718279) (lf 139650862661696) (lf 47830433718279) (lf 47830433718279)) (lf 1450033) (lf 5302181903) (lf 67076786634802)) (node (lf 33537050976269) (lf 101717107859607) (lf 6376087635) (lf 140203706269886))) (node (node (node (lf 1543626759) (lf 3293515) (lf 1543626759) (lf 1543626759)) (lf 29140078370853) (lf 139101174472877) (lf 1013431976714698912)) (node (node (lf 6493974569610265067656) (lf 1277980) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 6789194545579406164104) (lf 14430036103) (lf 1941613)) (node (node (lf 100615582834823) (lf 139653010145376) (lf 100615582834823) (lf 100615582834823)) (lf 11879686313) (lf 53331750395921) (lf 16980549813)) (node (lf 52229017165847) (lf 136901614297257) (lf 68725718491165) (lf 3260685))) (node (node (node (lf 22541129293831) (lf 3244383) (lf 22541129293831) (lf 22541129293831)) (lf 125905424130181) (lf 106115691307167) (lf 486445941139210276)) (node (node (lf 10403111059) (lf 126454441230366) (lf 10403111059) (lf 10403111059)) (lf 7315267629) (lf 745549) (lf 1957999)) (node (lf 144128933447761928) (lf 11289668611578937106450) (lf 1712273) (lf 16980599003)) (node (lf 8191210140627843104918) (lf 9150449853405433495704) (lf 53332690034775) (lf 3244315)))) (node (node (node (node (lf 1204357) (lf 3260721) (lf 1204357) (lf 1204357)) (lf 35736342700049) (lf 68723839311931) (lf 123710025162959)) (node (node (lf 11342651529) (lf 83572547584016) (lf 11342651529) (lf 11342651529)) (lf 100617059377319) (lf 106115691421857) (lf 1071984270166999206)) (node (node (lf 99516071190661) (lf 117659958689846) (lf 99516071190661) (lf 99516071190661)) (lf 495422350444249102) (lf 13758931085) (lf 130857723298000)) (node (lf 102814874558611) (lf 9002857885867424759956) (lf 118211594469526) (lf 1139548160517701820))) (node (node (node (lf 10000375941) (lf 3260741) (lf 10000375941) (lf 10000375941)) (lf 123705863938201) (lf 95509714816837451367415836) (lf 9371950412022486253726)) (node (node (lf 9961593105863934074886) (lf 100065759117336) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 26940786647049) (lf 15369543813) (lf 16712016103)) (node (node (lf 30238650327047) (lf 1884262) (lf 30238650327047) (lf 30238650327047)) (lf 35737416605737) (lf 14027448519) (lf 2007219)) (node (lf 103914386186381) (lf 855785096552530070) (lf 14832853147) (lf 3195139))) (node (node (node (lf 9597689991) (lf 3244369) (lf 9597689991) (lf 9597689991)) (lf 55528088969221) (lf 139100905971869) (lf 123709823778976)) (node (node (lf 7674638256168252850312) (lf 126454307012636) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8560118009301034123400) (lf 127008023044231) (lf 1639370194458083372)) (node (node (lf 118208171532435) (lf 138553901154406) (lf 118208171532435) (lf 118208171532435)) (lf 106114751733905) (lf 14027448465) (lf 16712106216)) (node (lf 423355959239426062) (lf 136902151184565) (lf 123709890977949) (lf 3293455))) (node (node (node (lf 22541666164741) (lf 3228003) (lf 22541666164741) (lf 22541666164741)) (lf 810742502202318980) (lf 140200551866551) (lf 9003056068993060733092)) (node (node (lf 7748434236364146507923) (lf 100066832859176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879686309) (lf 1794253) (lf 1648378493358686254)) (node (lf 396334361072533512) (lf 12550856883) (lf 5839151123) (lf 16846119099)) (node (lf 1318945) (lf 4094124059) (lf 69825498701911) (lf 3227941)))) (node (node (node (node (lf 1409359877) (lf 3195187) (lf 1409359877) (lf 1409359877)) (lf 88521357631641) (lf 35738221977645) (lf 123710025097375)) (node (node (lf 9887797121271134814221) (lf 100065222246416) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 127005875314855) (lf 106115557105825) (lf 1908841)) (node (node (lf 1237015) (lf 136351656640566) (lf 1237015) (lf 1237015)) (lf 16040468655) (lf 8707854109071898083468) (lf 130857454665904)) (node (lf 120409073901723) (lf 1499191) (lf 53332287348761) (lf 69827176546398))) (node (node (node (lf 13221666949) (lf 3211591) (lf 13221666949) (lf 13221666949)) (lf 106113677861009) (lf 139101174472891) (lf 53332555735073)) (node (node (lf 113810124972175) (lf 125354526933016) (lf 113810124972175) (lf 113810124972175)) (lf 468400752277372936) (lf 56630687948871) (lf 15638241449)) (node (node (lf 84023517438318590189256710) (lf 123159664394326) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11215841098488869093392) (lf 16040714439) (lf 1859795)) (node (lf 121506572181645) (lf 106115288719541) (lf 9224371956933029675162) (lf 3293443))) (node (node (node (lf 10134610055) (lf 3293523) (lf 10134610055) (lf 10134610055)) (lf 10773132750418941878276) (lf 9298023808194401632412) (lf 15504023779)) (node (node (lf 1812111379) (lf 92369580261406) (lf 1812111379) (lf 1812111379)) (lf 163831125229612) (lf 15637995657) (lf 15906676909)) (node (lf 118209782210711) (lf 7084346957107568115856) (lf 15101206733) (lf 16712007864)) (node (lf 122606352326807) (lf 106115288604825) (lf 139103322218653) (lf 3227925))) (node (node (node (lf 9731907719) (lf 3260781) (lf 9731907719) (lf 9731907719)) (lf 1368103) (lf 140200551833759) (lf 61029942616135)) (node (node (lf 29139004465171) (lf 125355600674856) (lf 29139004465171) (lf 29139004465171)) (lf 12684992677) (lf 5436448837) (lf 16040911023)) (node (lf 828750302635278484) (lf 33538661834773) (lf 14698569875) (lf 68727732019261)) (node (lf 18144022437905) (lf 12685107379) (lf 69825498701855) (lf 3227943)))) (node (node (node (node (lf 2483200005) (lf 3195197) (lf 2483200005) (lf 2483200005)) (lf 88521357598865) (lf 68723839311917) (lf 140202699612319)) (node (node (lf 112710479126669) (lf 123154966773776) (lf 112710479126669) (lf 112710479126669)) (lf 127005875298439) (lf 869299194305118368) (lf 66527500738601)) (node (node (lf 17044108140551) (lf 123158187999296) (lf 17044108140551) (lf 17044108140551)) (lf 12819226767) (lf 7449747535) (lf 1007667)) (node (lf 981886983952621714) (lf 30239925518358) (lf 6376104027) (lf 140203773386943))) (node (node (node (lf 1006706695) (lf 3162443) (lf 1006706695) (lf 1006706695)) (lf 7084274890716363292816) (lf 106115557138605) (lf 436900846807679008)) (node (node (lf 927837190414786694) (lf 86871887822876) (lf 927837190414786694) (lf 927837190414786694)) (lf 101716705222823) (lf 1468229559387742214) (lf 2040041)) (node (node (lf 118207768879251) (lf 139652339056726) (lf 118207768879251) (lf 118207768879251)) (lf 106114751783057) (lf 16040714383) (lf 16980582645)) (node (lf 8117414157133615939724) (lf 106115288719529) (lf 68725718605853) (lf 3178761))) (node (node (node (lf 13356032135) (lf 3277149) (lf 13356032135) (lf 13356032135)) (lf 95119098552453) (lf 140200686117051) (lf 59930162520101)) (node (node (lf 10134659219) (lf 1294366) (lf 10134659219) (lf 10134659219)) (lf 12483674284) (lf 127556637982856) (lf 139104127590605)) (node (lf 1253401) (lf 3557187603) (lf 123709085556881) (lf 8389615675)) (node (lf 105014031999119) (lf 7084382990303170461848) (lf 1135030266232520860) (lf 3211543))) (node (node (node (lf 84122371432581) (lf 3211631) (lf 84122371432581) (lf 84122371432581)) (lf 56628540153895) (lf 9371806279240076607646) (lf 495453140528414790)) (node (node (lf 29139004465157) (lf 105565196386356) (lf 29139004465157) (lf 29139004465157)) (lf 15906218125) (lf 7315497029) (lf 140203773452495)) (node (lf 32437673631771) (lf 29140413874196) (lf 52232641372183) (lf 68727664771132)) (node (lf 53328528793617) (lf 12819325083) (lf 69825364418639) (lf 3195179))))) (node (node (node (node (node (lf 155653) (lf 3178801) (lf 155653) (lf 155653)) (lf 35736342732817) (lf 1548349) (lf 123710025195735)) (node (node (lf 92919001391241) (lf 3252619) (lf 92919001391241) (lf 92919001391241)) (lf 10846928735012546469894) (lf 4362469408) (lf 127008828350631)) (node (node (lf 99516339626131) (lf 139650057355316) (lf 99516339626131) (lf 99516339626131)) (lf 7449485359) (lf 15906513101) (lf 16040960177)) (node (lf 87421711769747) (lf 134702591025317) (lf 122609976533143) (lf 1139548161054703836))) (node (node (node (lf 10000343173) (lf 3178821) (lf 10000343173) (lf 10000343173)) (lf 123708011454623) (lf 68723570745373) (lf 9371954918371161194702)) (node (node (lf 918828892453707908) (lf 85772107743256) (lf 918828892453707908) (lf 918828892453707908)) (lf 26940786663461) (lf 178125984538628) (lf 16712016103)) (node (node (lf 47832447000599) (lf 1753174) (lf 47832447000599) (lf 47832447000599)) (lf 35737416622121) (lf 7449862223) (lf 2056437)) (node (lf 51129237020685) (lf 100617327796375) (lf 6376087579) (lf 1148555359906676926))) (node (node (node (lf 2617434119) (lf 3342667) (lf 2617434119) (lf 2617434119)) (lf 55528357437477) (lf 139101174472861) (lf 123709958095008)) (node (node (lf 7674566190327676371080) (lf 117658213859356) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8560118009301034123428) (lf 15503777927) (lf 68726792429645)) (node (node (lf 118207768879239) (lf 126459138850916) (lf 118207768879239) (lf 118207768879239)) (lf 106114751766673) (lf 1513254010252525584) (lf 16443547829)) (node (lf 144132232251097102) (lf 136901614297241) (lf 12839366271999406604316) (lf 3162383))) (node (node (node (lf 22541666164743) (lf 3293535) (lf 22541666164743) (lf 22541666164743)) (lf 99517413499013) (lf 140200686117039) (lf 9003074085041039229124)) (node (node (lf 12013723795) (lf 138549069316126) (lf 12013723795) (lf 12013723795)) (lf 4094009381) (lf 745551) (lf 69826438291535)) (node (lf 396334361072549908) (lf 12282405043) (lf 15101206673) (lf 16980598971)) (node (lf 8191210140627843104910) (lf 9150449853405299277976) (lf 69825498701915) (lf 3277083)))) (node (node (node (node (lf 1204359) (lf 3309873) (lf 1204359) (lf 1204359)) (lf 53328528744465) (lf 33539064504349) (lf 140202833862871)) (node (node (lf 6198790635083801870468) (lf 85771570872336) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 96218610196615) (lf 106115691389089) (lf 1044962122311188646)) (node (node (lf 99516339626117) (lf 123157516910646) (lf 99516339626117) (lf 99516339626117)) (lf 11879702695) (lf 15906611405) (lf 130857723297968)) (node (lf 120407060603027) (lf 9002839869819446395028) (lf 122060220711062) (lf 9335178535360133824700))) (node (node (node (lf 11074117765) (lf 3293509) (lf 11074117765) (lf 11074117765)) (lf 106113677893777) (lf 95509714830349899516968988) (lf 1843297)) (node (node (lf 9961593105864873598982) (lf 1245208) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 216195324652584968) (lf 125907840311429) (lf 136904835915945)) (node (node (lf 47832447049751) (lf 2031736) (lf 47832447049751) (lf 47832447049751)) (lf 26941055115281) (lf 14966989007) (lf 2056419)) (node (lf 121506572230797) (lf 828762948696850582) (lf 14967070931) (lf 3227907))) (node (node (node (lf 10134560903) (lf 3293521) (lf 10134560903) (lf 10134560903)) (lf 55528894341157) (lf 139100905906333) (lf 1859683)) (node (node (lf 7674638256168252833928) (lf 136349911810076) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8560118009301034107016) (lf 1035945575865442438) (lf 1639378441399271468)) (node (node (lf 118209782145171) (lf 139653412798566) (lf 118209782145171) (lf 118209782145171)) (lf 12953460905) (lf 15101206735) (lf 136905574121656)) (node (lf 88521357615255) (lf 101716973658265) (lf 139103053766813) (lf 3326223))) (node (node (node (lf 22541666230281) (lf 3178861) (lf 22541666230281) (lf 22541666230281)) (lf 1026915284316102788) (lf 140200551866527) (lf 9003074083391570215076)) (node (node (lf 1220629) (lf 1376296) (lf 1220629) (lf 1220629)) (lf 12685025453) (lf 1794255) (lf 1648386740299874350)) (node (lf 88520954912905) (lf 12282388627) (lf 1522266157846519826) (lf 1144052860663316666)) (node (lf 18144022470681) (lf 8254890043) (lf 53332690001951) (lf 3309861)))) (node (node (node (node (lf 2483101701) (lf 3227955) (lf 2483101701) (lf 2483101701)) (lf 88521357631633) (lf 35738221977629) (lf 140202833862815)) (node (node (lf 9887797121271134789636) (lf 105562780467216) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 127004935774343) (lf 106115288670369) (lf 66527500755045)) (node (node (lf 17044108140563) (lf 138550679928886) (lf 17044108140563) (lf 17044108140563)) (lf 12819226791) (lf 1695823) (lf 129757943038128)) (node (lf 981871590655615122) (lf 30239992635415) (lf 66526426882073) (lf 8523825262))) (node (node (node (lf 13221798021) (lf 3227975) (lf 13221798021) (lf 13221798021)) (lf 123705863905425) (lf 103916399665309) (lf 436900847076180048)) (node (node (lf 113811198828687) (lf 126454038577176) (lf 113811198828687) (lf 113811198828687)) (lf 468400752277356552) (lf 56630687883271) (lf 16712016101)) (node (node (lf 84023517546408279781031942) (lf 125358687682646) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11215908654132681342992) (lf 13893165199) (lf 1859763)) (node (lf 6936696433977169445004) (lf 101717107974313) (lf 1810525) (lf 3318163))) (node (node (node (lf 11208351879) (lf 3342675) (lf 11208351879) (lf 11208351879)) (lf 10773348923201055662084) (lf 9298010295745849426076) (lf 15436906723)) (node (node (lf 3422724115) (lf 98966650126366) (lf 3422724115) (lf 3422724115)) (lf 1433773) (lf 127557309087940) (lf 16980484301)) (node (lf 118209782145159) (lf 1466419) (lf 1712333) (lf 2056315)) (node (lf 87421577519247) (lf 136902151184553) (lf 139103053652125) (lf 3277077))) (node (node (node (lf 92919001325703) (lf 3309933) (lf 92919001325703) (lf 92919001325703)) (lf 30239724216359) (lf 140200551768223) (lf 61029942616103)) (node (node (lf 15944596496389) (lf 126455112319016) (lf 15944596496389) (lf 15944596496389)) (lf 11611185293) (lf 6241787981) (lf 17114718415)) (node (lf 828746454143238280) (lf 33538661720085) (lf 119861130453138) (lf 68726792364093)) (node (lf 35736342749209) (lf 12685107355) (lf 69825364451415) (lf 3309863)))) (node (node (node (node (lf 4630683653) (lf 3244349) (lf 4630683653) (lf 4630683653)) (lf 106113677910169) (lf 68723839311901) (lf 140202699579599)) (node (node (lf 112710479093893) (lf 125353990062096) (lf 112710479093893) (lf 112710479093893)) (lf 819750800968704134) (lf 869299194305052832) (lf 15638257893)) (node (node (lf 30238650343447) (lf 125357211287616) (lf 30238650343447) (lf 30238650343447)) (lf 16040583343) (lf 5436465167) (lf 811091)) (node (lf 1286173) (lf 3691298838) (lf 6241869907) (lf 140204511707358))) (node (node (node (lf 1543577607) (lf 3195211) (lf 1543577607) (lf 1543577607)) (lf 8264866511433774596240) (lf 106115557138589) (lf 436899747296051232)) (node (node (lf 927837191354310790) (lf 92369446043676) (lf 927837191354310790) (lf 927837191354310790)) (lf 101716168335497) (lf 14430101703) (lf 16712016041)) (node (node (lf 87421443301511) (lf 125359358771296) (lf 87421443301511) (lf 87421443301511)) (lf 12953460911) (lf 8781650092566125265038) (lf 16712114405)) (node (lf 8117414155484147122316) (lf 106115288719513) (lf 68725987057741) (lf 3293449))) (node (node (node (lf 7305658333200028598407) (lf 3293533) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 125905692598437) (lf 106115691372719) (lf 486445941139456068)) (node (node (lf 10403094675) (lf 117658348077086) (lf 10403094675) (lf 10403094675)) (lf 1417261) (lf 127557309087880) (lf 139104127590573)) (node (lf 18143619768341) (lf 3959873587) (lf 14027432081) (lf 8523833435)) (node (lf 122606218043535) (lf 9150449853405433594024) (lf 1135028616763637916) (lf 3277079))) (node (node (node (lf 9731907717) (lf 3244399) (lf 9731907717) (lf 9731907717)) (lf 56627600613383) (lf 1581121) (lf 495453140528414758)) (node (node (lf 10182728842672787832836) (lf 1474612) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 8707709976289488437388) (lf 7315628109) (lf 140203773452463)) (node (lf 10404368998033204142098) (lf 32988905898004) (lf 423386749323591750) (lf 68726725247036)) (node (lf 53330676293663) (lf 16845889723) (lf 69825364418591) (lf 3244331))))) (node (node (node (node (node (lf 141838207991812) (lf 3211569) (lf 141838207991812) (lf 141838207991812)) (lf 53328528777233) (lf 35738222026805) (lf 140202833862875)) (node (node (lf 10268844169) (lf 3187075) (lf 10268844169) (lf 10268844169)) (lf 10847144907794660253702) (lf 35738154827808) (lf 131407143297191)) (node (node (lf 86321931657349) (lf 105565330604086) (lf 86321931657349) (lf 86321931657349)) (lf 3154436111) (lf 14832738501) (lf 16040927409)) (node (lf 102815008792731) (lf 6936804533563976614036) (lf 122060220809414) (lf 1139548161054703804))) (node (node (node (lf 11074084997) (lf 3195205) (lf 11074084997) (lf 11074084997)) (lf 88521223381137) (lf 95507501207548606221221916) (lf 8265145767599913156766)) (node (node (lf 43432789811215) (lf 86871619387416) (lf 43432789811215) (lf 43432789811215)) (lf 22542605918217) (lf 15369609413) (lf 1908967)) (node (node (lf 30238650327059) (lf 1835104) (lf 30238650327059) (lf 30238650327059)) (lf 26941189333009) (lf 7449731087) (lf 2007267)) (node (lf 3394345040695296950284) (lf 105015642742935) (lf 14967087323) (lf 3162371))) (node (node (node (lf 4764917767) (lf 3178833) (lf 4764917767) (lf 4764917767)) (lf 29139809902597) (lf 103915996946589) (lf 1013431976714698912)) (node (node (lf 7674638247921714299016) (lf 123155772080156) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8560081976655523119240) (lf 127008023109831) (lf 68726792429613)) (node (node (lf 118209782161559) (lf 138553766936676) (lf 118209782161559) (lf 118209782161559)) (lf 12953460909) (lf 15101206735) (lf 1135043461982748852)) (node (lf 423355959239458838) (lf 106115288703145) (lf 12839492372788972978204) (lf 3211535))) (node (node (node (lf 13745036271621) (lf 3318163) (lf 13745036271621) (lf 13745036271621)) (lf 125906229502117) (lf 140200686117023) (lf 9003074085041039229092)) (node (node (lf 14161207443) (lf 139648580960286) (lf 14161207443) (lf 14161207443)) (lf 7315234853) (lf 181425459019852) (lf 69826438291503)) (node (lf 396330512580509704) (lf 12550840499) (lf 1728595) (lf 17114816731)) (node (lf 8191210140627843072142) (lf 1531963) (lf 53332690034719) (lf 3293467)))) (node (node (node (node (lf 9798992004) (lf 3326257) (lf 9798992004) (lf 9798992004)) (lf 53330676293657) (lf 68723570860085) (lf 123710025162911)) (node (node (lf 42333143965709) (lf 86871082516496) (lf 42333143965709) (lf 42333143965709)) (lf 127005338443943) (lf 106115691323553) (lf 1071984270166769830)) (node (node (lf 702645114753925252) (lf 125356540198966) (lf 702645114753925252) (lf 702645114753925252)) (lf 12819243183) (lf 14832738445) (lf 1071986469257216176)) (node (lf 120409073885339) (lf 9002857884217955877012) (lf 999917328870719638) (lf 1139544861982818492))) (node (node (node (lf 13221601413) (lf 3342661) (lf 13221601413) (lf 13221601413)) (lf 123705863938193) (lf 106115557187765) (lf 53332690051153)) (node (node (lf 87420906365063) (lf 117657945423896) (lf 87420906365063) (lf 87420906365063)) (lf 468400752277372964) (lf 125358017388676) (lf 15638257833)) (node (node (lf 47832446984199) (lf 2064508) (lf 47832446984199) (lf 47832446984199)) (lf 35737416605713) (lf 16040730831) (lf 2056403)) (node (lf 121506840682645) (lf 855785096552431766) (lf 14967070875) (lf 3252619))) (node (node (node (lf 11208302727) (lf 3162451) (lf 11208302727) (lf 11208302727)) (lf 55528357404677) (lf 7084401006900703232156) (lf 6913040483)) (node (node (lf 1204243) (lf 138548935098396) (lf 1204243) (lf 1204243)) (lf 483373) (lf 14027382981) (lf 16980484325)) (node (node (lf 100615985488007) (lf 139654620758136) (lf 100615985488007) (lf 100615985488007)) (lf 11879653521) (lf 123709085573265) (lf 16712106168)) (node (lf 122606352326811) (lf 136901614280873) (lf 139103322218701) (lf 3178773))) (node (node (node (lf 9740061023700435124228) (lf 3195245) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1026919682362613892) (lf 105015642808479) (lf 9003074085041038983332)) (node (node (lf 15944596496403) (lf 117659019165736) (lf 15944596496403) (lf 15944596496403)) (lf 11879686285) (lf 14631420108) (lf 17114718439)) (node (lf 6789122479188201341064) (lf 12550824083) (lf 14698602707) (lf 2072701)) (node (lf 35736342749213) (lf 549472143847866394) (lf 69825498701903) (lf 3162407)))) (node (node (node (node (lf 4630585349) (lf 3277107) (lf 4630585349) (lf 4630585349)) (lf 106113677910173) (lf 68723839311925) (lf 140202699612375)) (node (node (lf 86321394720901) (lf 1179664) (lf 86321394720901) (lf 86321394720901)) (lf 100617059360903) (lf 7121298999747529801888) (lf 57731273498665)) (node (node (lf 30238247673875) (lf 139650191573046) (lf 30238247673875) (lf 30238247673875)) (lf 11745419407) (lf 5436465223) (lf 1007715)) (node (lf 981886983952629915) (lf 3691397158) (lf 66526963769369) (lf 8523825246))) (node (node (node (lf 7231862348606289805445) (lf 3293511) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 123708011454617) (lf 139100906021045) (lf 436900847076180000)) (node (node (lf 783713206245908614) (lf 136349643374616) (lf 783713206245908614) (lf 783713206245908614)) (lf 97318121824421) (lf 1468220762757849094) (lf 136904835899561)) (node (node (lf 87421443301523) (lf 136353804124246) (lf 87421443301523) (lf 87421443301523)) (lf 106114751783081) (lf 16040845519) (lf 1728691)) (node (lf 8117288054694580748428) (lf 101717107974297) (lf 68725987057755) (lf 3326211))) (node (node (node (lf 11208417415) (lf 3178845) (lf 11208417415) (lf 11208417415)) (lf 10773348927599370608644) (lf 106115691405495) (lf 1876069)) (node (node (lf 5570207763) (lf 100066161770526) (lf 5570207763) (lf 5570207763)) (lf 1532077) (lf 114362498449544) (lf 16980484269)) (node (lf 6715326495144419672198) (lf 3691421747) (lf 14027432081) (lf 8523849851)) (node (lf 105014032031887) (lf 136902151184537) (lf 1135030266232520908) (lf 3293461))) (node (node (node (lf 10268778631) (lf 3342701) (lf 10268778631) (lf 10268778631)) (lf 56628003282983) (lf 7084410014100092207262) (lf 61029808365639)) (node (node (lf 29139004497941) (lf 139649252048936) (lf 29139004497941) (lf 29139004497941)) (lf 15906218149) (lf 7315529805) (lf 17114718383)) (node (lf 828750302635278472) (lf 32988906012708) (lf 1761367) (lf 68727664902236)) (node (lf 53328528793625) (lf 16845873339) (lf 52232909938719) (lf 3326247)))) (node (node (node (node (lf 4630814725) (lf 3277117) (lf 4630814725) (lf 4630814725)) (lf 123705863954585) (lf 33538661785629) (lf 122609976598687)) (node (node (lf 112711552966797) (lf 126453501706256) (lf 112711552966797) (lf 112711552966797)) (lf 1035923583082487942) (lf 869299194036617376) (lf 136904835916005)) (node (node (lf 47830836387863) (lf 126456722931776) (lf 47830836387863) (lf 47830836387863)) (lf 16040452239) (lf 6375989319) (lf 811059)) (node (lf 51129505521685) (lf 105015777091751) (lf 8255152219) (lf 140204511707326))) (node (node (node (lf 2617319431) (lf 3244363) (lf 2617319431) (lf 2617319431)) (lf 8265006124671624773776) (lf 139101174472885) (lf 123710025212065)) (node (node (lf 1771031555610981269512) (lf 100066027552796) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 101716705222821) (lf 15503843527) (lf 1908905)) (node (node (lf 100615985504407) (lf 126458870415456) (lf 100615985504407) (lf 100615985504407)) (lf 11879702673) (lf 1712209) (lf 16712114357)) (node (lf 8117414157133615890572) (lf 136902151184567) (lf 53332555702301) (lf 3178765))) (node (node (node (lf 1122313) (lf 3162463) (lf 1122313) (lf 1122313)) (lf 99517145063557) (lf 106115691372703) (lf 486445941139456036)) (node (node (lf 12013707411) (lf 123155906297886) (lf 12013707411) (lf 12013707411)) (lf 3288703013) (lf 127557309071496) (lf 139104127393965)) (node (lf 13745439023113) (lf 3691405331) (lf 1843409) (lf 8523833403)) (node (lf 7010483411371519295630) (lf 9150449853405433594008) (lf 1135030266232406172) (lf 3293463))) (node (node (node (lf 92919001325701) (lf 3285391) (lf 92919001325701) (lf 92919001325701)) (lf 30239724199943) (lf 35738221944865) (lf 468430992672604198)) (node (node (lf 10182836931262867980292) (lf 117659824472116) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1433647) (lf 6241755149) (lf 1144045712428351662)) (node (lf 10404369013426501156891) (lf 103916265447589) (lf 423386749323591702) (lf 139105067049149)) (node (lf 18143888220177) (lf 12550824091) (lf 69825364353055) (lf 3260715))))) (node (node (node (node (node (lf 1106053) (lf 3244337) (lf 1106053) (lf 1106053)) (lf 53330676293661) (lf 35738222026781) (lf 123710025195679)) (node (node (lf 11342585993) (lf 3219847) (lf 11342585993) (lf 11342585993)) (lf 10847144912193109417990) (lf 106115691421873) (lf 1071984270166999238)) (node (node (lf 99516339658901) (lf 1490998) (lf 99516339658901) (lf 99516339658901)) (lf 7449468967) (lf 15906480325) (lf 15906513073)) (node (lf 120407194837147) (lf 9002857885867424759972) (lf 122060220809366) (lf 1139548161054572732))) (node (node (node (lf 13221568645) (lf 3227973) (lf 13221568645) (lf 13221568645)) (lf 106113677893785) (lf 95509714830349899919622172) (lf 9371954918371161129118)) (node (node (lf 9961593097067841052678) (lf 92369177608216) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 26940786663433) (lf 13758931077) (lf 15638257833)) (node (node (lf 47832446984211) (lf 1867876) (lf 47832446984211) (lf 47832446984211)) (lf 35737416622097) (lf 4058707078566841466894) (lf 2007251)) (node (lf 121506840682651) (lf 855785096552530086) (lf 16846135515) (lf 3187075))) (node (node (node (lf 4765048839) (lf 3211601) (lf 4765048839) (lf 4765048839)) (lf 55528894308389) (lf 139100905971885) (lf 123709957996704)) (node (node (lf 7674638256168252850316) (lf 125354795368476) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8560118005452542083208) (lf 118211393151111) (lf 59930162339885)) (node (node (lf 100615985488019) (lf 139653278580836) (lf 100615985488019) (lf 100615985488019)) (lf 11879686289) (lf 1712335) (lf 2039929)) (node (lf 423355959239458830) (lf 106115288703129) (lf 139103322218715) (lf 3244303))) (node (node (node (lf 22541129293829) (lf 3195235) (lf 22541129293829) (lf 22541129293829)) (lf 125906229436549) (lf 105015911309471) (lf 8707908163813707907236)) (node (node (lf 14161240211) (lf 98967321215016) (lf 14161240211) (lf 14161240211)) (lf 7315365933) (lf 1695949) (lf 1648386740300070990)) (node (lf 396334361072549896) (lf 12148170899) (lf 6107619411) (lf 17114816699)) (node (lf 8191210140077751713934) (lf 4094124083) (lf 53332690001999) (lf 3178789)))) (node (node (node (node (lf 1089541) (lf 3162419) (lf 1089541) (lf 1089541)) (lf 53330676293649) (lf 68723570860061) (lf 140202833862863)) (node (node (lf 9887797121270329483268) (lf 98965710602256) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 100616656707719) (lf 106115557171361) (lf 1071983720075411622)) (node (node (lf 810733704834072708) (lf 126456051843126) (lf 810733704834072708) (lf 810733704834072708)) (lf 11879702671) (lf 15906480269) (lf 130857723101360)) (node (lf 120407194820755) (lf 9002857885867424645268) (lf 66526963769431) (lf 2089087))) (node (node (node (lf 11074183301) (lf 3162439) (lf 11074183301) (lf 11074183301)) (lf 123708011454621) (lf 106115557187741) (lf 53332690051105)) (node (node (lf 96217938927759) (lf 123155503644696) (lf 96217938927759) (lf 96217938927759)) (lf 468396903785332744) (lf 1630279) (lf 1908965)) (node (node (lf 84022336846697872777953286) (lf 2080894) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35737416572945) (lf 14966972615) (lf 2056371)) (node (lf 121506840682637) (lf 855784546461073558) (lf 14698569883) (lf 3260675))) (node (node (node (lf 13355786375) (lf 3277139) (lf 13355786375) (lf 13355786375)) (lf 55528894275589) (lf 9298023808194401697964) (lf 194620404039779)) (node (node (lf 1543675923) (lf 139648446742556) (lf 1543675923) (lf 1543675923)) (lf 483375) (lf 14027382921) (lf 15906676941)) (node (node (lf 118208171532423) (lf 139654889193596) (lf 118208171532423) (lf 118208171532423)) (lf 12953460881) (lf 14027448465) (lf 136905574121656)) (node (lf 88521357582479) (lf 136901614280857) (lf 123709890863261) (lf 3195157))) (node (node (node (lf 84122371432583) (lf 3244397) (lf 84122371432583) (lf 84122371432583)) (lf 1026919682631049348) (lf 140200551833775) (lf 1892455)) (node (node (lf 29138736029715) (lf 123156577386536) (lf 29138736029715) (lf 29138736029715)) (lf 15906250925) (lf 1679437) (lf 16040911055)) (node (lf 720660063086346376) (lf 1482805) (lf 14430134419) (lf 68727732019293)) (node (lf 53328528793629) (lf 12819341499) (lf 53332689936415) (lf 3211559)))) (node (node (node (node (lf 1409392645) (lf 3178813) (lf 1409392645) (lf 1409392645)) (lf 123705863954589) (lf 35738221912093) (lf 122610245099679)) (node (node (lf 95118293082253) (lf 117657408552976) (lf 95118293082253) (lf 95118293082253)) (lf 127005875364007) (lf 869299194305118384) (lf 66527500754985)) (node (node (lf 47830433718291) (lf 1572928) (lf 47830433718291) (lf 47830433718291)) (lf 16040452263) (lf 6376005711) (lf 1007699)) (node (lf 981886983818403986) (lf 3691397142) (lf 1794139) (lf 8523726942))) (node (node (node (lf 1105927) (lf 3342663) (lf 1105927) (lf 1105927)) (lf 123708011454609) (lf 139100906021021) (lf 436900847076114464)) (node (node (lf 927828394321764486) (lf 139648178307096) (lf 927828394321764486) (lf 927828394321764486)) (lf 101716168335525) (lf 1468229558850871302) (lf 15638241449)) (node (node (lf 100615582834835) (lf 138552827412566) (lf 100615582834835) (lf 100615582834835)) (lf 11879702697) (lf 14966972559) (lf 1126034062429536434)) (node (lf 8117414157133615939732) (lf 136901614297269) (lf 53332555816989) (lf 3350935))) (node (node (node (lf 13355901063) (lf 3244381) (lf 13355901063) (lf 13355901063)) (lf 99517413531813) (lf 106115691405471) (lf 59930162520133)) (node (node (lf 3025491222364862709779) (lf 105563719991326) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1532079) (lf 1044949476048404616) (lf 15906480301)) (node (lf 7895918115861830975622) (lf 3959857203) (lf 15101206733) (lf 8389615707)) (node (lf 122606218076303) (lf 136901614182553) (lf 1008927827197264028) (lf 3162391))) (node (node (node (lf 11342520455) (lf 3162479) (lf 11342520455) (lf 11342520455)) (lf 30239321546759) (lf 9371810785588751483038) (lf 61029808136231)) (node (node (lf 29138736029701) (lf 100067638165556) (lf 29138736029701) (lf 29138736029701)) (lf 15906349229) (lf 6241755205) (lf 16040714415)) (node (lf 828750302635262088) (lf 32988906012692) (lf 47834326425623) (lf 68727664902204)) (node (lf 35736342749201) (lf 12819325107) (lf 69825364451359) (lf 3162411)))) (node (node (node (node (lf 2508919334607006007301) (lf 3326269) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 106113677910161) (lf 68723570810925) (lf 140202699579551)) (node (node (lf 918828891648401540) (lf 138548129792016) (lf 918828891648401540) (lf 918828891648401540)) (lf 1035927981531652230) (lf 869298094524989600) (lf 15638257893)) (node (node (lf 30238247673863) (lf 138551351017536) (lf 30238247673863) (lf 30238247673863)) (lf 8781505959783715618958) (lf 7449731143) (lf 679987)) (node (lf 51131384602653) (lf 105015777091735) (lf 6241869851) (lf 140204511576254))) (node (node (node (lf 4764803079) (lf 3260747) (lf 4764803079) (lf 4764803079)) (lf 1351717) (lf 106115557073053) (lf 123709958095056)) (node (node (lf 2951623176328392572936) (lf 105563585773596) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 101716168319113) (lf 15503909063) (lf 16712016041)) (node (node (lf 118208171548823) (lf 136354475212896) (lf 118208171548823) (lf 118208171548823)) (lf 106114751766697) (lf 53331750412305) (lf 16980549861)) (node (lf 1302559) (lf 101717107875993) (lf 68725987057693) (lf 3195149))) (node (node (node (lf 13745036271623) (lf 3211615) (lf 13745036271623) (lf 13745036271623)) (lf 125906229469349) (lf 140200686117047) (lf 468429893160960036)) (node (node (lf 14161191059) (lf 125354929586206) (lf 14161191059) (lf 14161191059)) (lf 4094042157) (lf 647245) (lf 1135037413527748780)) (node (lf 18143619768329) (lf 3959840787) (lf 15101206673) (lf 17114833147)) (node (lf 8191075032088930599054) (lf 9150418326558640242840) (lf 1826911) (lf 3326231))) (node (node (node (lf 10268778629) (lf 3309935) (lf 10268778629) (lf 10268778629)) (lf 56628540203047) (lf 4362567728) (lf 495453140528185382)) (node (node (lf 86321931657363) (lf 123157382692916) (lf 86321931657363) (lf 86321931657363)) (lf 3288719399) (lf 14027432133) (lf 16040960233)) (node (lf 10404369013426366930962) (lf 103916265447573) (lf 396364601467912214) (lf 139104664527069)) (node (lf 35736342732825) (lf 16845856923) (lf 105784551419033653416149022) (lf 3309867))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24924a8c1ed0901 0x324a9c9230b1e 0x1ca41c7495580f2 0x98c2228385870a) (w 0xd8c1d449578216 0x256e3aa879492b3 0x257617882f30365 0x116622c846305b1)) (q (w 0x324afc7170f29 0x1e224b0c07500fe 0x16023c4c78d0e46 0x16123c6c5eb0b22) (w 0x17c44ad49638c36 0x142428281ba92cb 0x199c392866c92cf 0x19b613983948ccf))) (q (q (w 0x1f9c3fd825305a2 0x1e943d587a70f5a 0xc7405c4969800a 0x25ae3998688863b) (w 0xe5a4b6c72d0f35 0x25c63ca896f8e32 0x18444b9c60709d9 0x25de38f857c92eb)) (q (w 0x4ac4bcc355072d 0x25f63af878292f7 0x6ca4bfc7550ef1 0x324c0c1830206) (w 0x162a4c1c1350276 0xdda4c2c6090976 0x4743c6498781ea 0x25f639c897c8f1b)))) (q (q (q (w 0x262649686cd124d 0xb624c5c21d02e9 0x5d222bc45708c2 0x193433c498d8436) (w 0x26463af8786931f 0x21c24c9c8871075 0x2372438c85910fa 0xf440ba82350436)) (q (w 0x265e2ae863e932b 0x18e24ccc7411321 0x11cc16c499b8b1e 0x23bc4ca8918933b) (w 0x8d410e88d6932b 0x16a4cac175132a 0x11943cf405b8982 0x2686376879c933f))) (q (q (w 0x238c472875f08be 0x1d424d1c8d511c2 0x11c41d446bf8d7e 0x269e3668662934b) (w 0x1d324d4c4bf0b11 0x18342c349ab8e72 0x26be38b8790935b 0x1d7c3c249b18af6)) (q (w 0x26d6260858a9367 0x182c4da49b78c3e 0x26ee11388b89373 0x1d424dec7d9025d) (w 0x1f6409849bf8d72 0x270e22c892e9383 0x127a182c3050729 0x157432449c58696))))) (q (q (q (q (w 0x27261aa8378938f 0x1f724e5c6cd0f11 0x1ce449547b38f66 0x27364c487888fbb) (w 0x21024e7c74111f5 0xb4427287ff10ca 0x274e1b3838893a3 0x149629085251361)) (q (w 0x324d8c34b092d 0x95c1c249d58982 0x1d0421e878693af 0x86c232849c93b3) (w 0x16cc201878693b7 0xb443db880093bb 0x277e39385889003 0x1e1a4f0c71d0cbd))) (q (q (w 0xb624f1c4490e82 0x11a423789e58daa 0x27a6108816e93cf 0x23044f5c10711f5) (w 0x136427f84da93db 0x1f7e3db87de93df 0x1e224f8c2e905b1 0x27d62e989f38da6)) (q (w 0xe224fbc36b0019 0xa241d649f98892 0x27f623482d893f7 0x27fe4928235122d) (w 0x2372500c34b0595 0x1e22501c2290422 0x180c4da4a058d82 0x2826306858a940f)))) (q (q (q (w 0x1c22505c75b0f29 0x1cd41d54a0d8d9a 0x36e06d81dc941f 0xb42508c5cd0c7d) (w 0x184c32347ff8ffe 0xa4c1644a13843a 0x17444f14a158d5a 0x286629886fc942f)) (q (w 0xeaa50dc5070e11 0x27de14884c313ee 0x14bc2d2850509d9 0x1e0a50ec6470c92) (w 0xd2c24e4a1f8e52 0x288e4af857c9443 0x2896113810702ed 0x289e0a181390019))) (q (q (w 0x27e2514c98311b1 0x324fcc3630e82 0x28b60a08a2b826e 0xb22517c58f0b01) (w 0x28ce35e8a318696 0x28d61138443093d 0x16fc51bc4210ef1 0x169e2d387369473)) (q (w 0x5d251dc08502dd 0xf3c47d4a3d810a 0x3fc0064a3f9156 0x5ca521c1051483) (w 0x5da522c11101d6 0x28b44b08a47820a 0xcbc44a4a49826e 0x188e2d686229497)))))) (q (q (q (q (q (w 0x1372526c7690e6d 0x7ec4524a4f8aa6 0x13944c9887894a3 0x1e6a52ac6e914a7) (w 0x220c3d54a578ebe 0x296e00287fb14b3 0x297621a844705b1 0x13940028a591079)) (q (w 0x297e27b863294b3 0x1972530c35506e9 0x17a42bd4a638e2a 0x61c2e585b094cb) (w 0x29a636c866294cf 0xb62535c3550729 0x197a21bc4370896 0x1edc3da4a6d848e))) (q (q (w 0x1ede1b380e88f6b 0x13943de88851071 0xbc416c4a6f8126 0x25641c5838908ce) (w 0xda439b4a7186c6 0x274e08189d294e7 0xb6253ac2470559 0x42c4fc4a7786d2)) (q (w 0x29ee3b0873694f3 0x13b253ec4550931 0x1c4438585290dae 0x1c44177870894ff) (w 0x2a0e1e984749503 0x1e74542c7230e91 0x2a261aa8398950f 0xf3448388fb0236)))) (q (q (q (w 0x2a1c189839d0536 0x2a2e02c82710ea2 0x1cdc39d86df0e15 0xae423a82d507ee) (w 0x1b7a1fbc31307a6 0x1d42546c7091502 0x189427485ab07ee 0xc4c14d879b0a5e)) (q (w 0x2a0c3a543f780b2 0xa6c1fb87230ece 0x29fa1fbc0590626 0x1d9416c874b0572) (w 0x2a0e02c829b0e46 0x1d42547ca7f05b1 0x1e6c30c8a8f0572 0xa6c1fb846b1506))) (q (q (w 0x1db402c862b0626 0xae414d43f78aea 0xfdc54342b98616 0x2a1c1ce875087ef) (w 0x1a0c342868107ee 0x187c54588d887ef 0x1a0e391879b1246 0x1d22541c76705b1)) (q (w 0x1a1434083f70d06 0x105424243f79156 0x2a2e34087488d07 0xf344838a6b11f5) (w 0xdd2548c2710522 0x230410a849b0806 0xd544b28a3911b2 0xa6c48383130616))))) (q (q (q (q (w 0x23ac1238755077a 0xcbc2b088949527 0x1a0a54ac7110d06 0x245c1068a950642) (w 0x249c54888eb1526 0x1cf439d88fb125e 0x1a1434080591516 0x115a1fbc3f71156)) (q (w 0x85424f849d087e 0xfdc34087509523 0x1eb43d5800487ef 0xc4c18584968f57) (w 0x1c4428186de8f5b 0x6140f04a938e16 0x2a5e0358166952b 0x1dd254cc8011101))) (q (q (w 0x29dc1d44a9b89f2 0xe1a54fc297153b 0x296c1684aa186c6 0x2a8e360877494b7) (w 0xb42552c2651541 0x1c741ca47fb8ff6 0x2aa638a865a954f 0xb6241ec83d09c9)) (q (w 0x10cc16c4aab885a 0xbc41c44aad888a 0x2ac638c8794955f 0x1992559c0950379) (w 0x46c1cd4ab58db6 0x83410088be956f 0x1e9c3d280049573 0x1d9430c87a28f4b)))) (q (q (q (w 0x2aee08f81668f4f 0x1e7255ec3690801 0x1ce45454abf8ebe 0x15fc38f83989583) (w 0x2b1638f857e9587 0x5a2563c4710f45 0xfdc4964ac981ee 0x25c06343f79582)) (q (w 0x2b2e38c87789583 0xd1c0634acd86ee 0x2b460c180e8959f 0x24b2569c46b0f45) (w 0xf5c3a84ad58e72 0x2a2e56a8a8a95af 0x2b56432884b0a85 0xff61ff83fd0e6d))) (q (q (w 0x264e272899310bd 0xfcc2274ad98c02 0x2b4e3b38ad2889f 0x121256dc3150171) (w 0x108445f4add865e 0x2b8638b857a95bf 0x2362555c4391555 0x2b5c14d4ae38256)) (q (w 0x2b5e1fb868100b2 0xfdc34083c30ea1 0x1d2439d8a9287ef 0x2b5c169830b0eda) (w 0x1a143408a8b07ee 0xa6c1898a8687ef 0x7a43224a8b80b2 0xb545494ad78b66))))))) (q (q (q (q (q (q (w 0x1d2423a87390e76 0x2a143cd879d0c26 0xae4545828d07a6 0x249402c86850d02) (w 0xe7454342b987ee 0x1d4434286810572 0x1d2a15cc92f0d02 0x1902340c73d076e)) (q (w 0x14a432046858c1a 0x106c0ff84848a53 0x2a162fd87948e97 0x2a1e1bc871d0cb9) (w 0x2a2e38885030e15 0x19e2572c3150175 0x432573c57f0e36 0xba41c34ae981b2))) (q (q (w 0x2bae17787850e5e 0x11da576c0af0191 0x6f2577c2d305aa 0x1cf447d4af1812e) (w 0x2bd637d82d895e7 0x161257bc6090b09 0x162257cc56d0c06 0x2bf60a58afb8ade)) (q (w 0xe1257fc14b0019 0x1e7a580c49f05d2 0x2362581c45f0c16 0x10fc16c4b05823a) (w 0x184c3cf442f885e 0x20964438824960f 0x9ac1c34b09908e 0xeaa585c2d506ca)))) (q (q (q (w 0x2742586c05700b2 0x19f2587c6e30dca 0x19443444b118e36 0x2c56354874e9627) (w 0x256a58bc04d02e9 0xcec24e4b198bf6 0x127c22d842e9637 0x10bc53e4b1d893a)) (q (w 0x2c741a2833b05b2 0x2c7e2a8864894fb 0xd1422b4b218b9a 0x191a591c499093e) (w 0x18343234b258a96 0x152c3048646964f 0x2cae2e786489653 0x2cb630185c90c85))) (q (q (w 0x1a3a523c07f148d 0x2cc63708b2f895e 0x2cce13881110755 0x2cd60ba802302e1) (w 0x1d4259bc73b0e9d 0x41c1c24b398d46 0x127c1a184569677 0x2bc18f4b3d8932)) (q (w 0x116c1a282d8967f 0x2d0624c849f08aa 0x15fa5a1c297074d 0x115416c4b119622) (w 0x2d1e0c28400968b 0xe125a4c45f074d 0xa6a5a5c023004a 0xc4c1d28b4d80aa))))) (q (q (q (q (w 0x2d463668784969f 0x1a2a4f8c30d13e1 0xd944f84b53809e 0xe3e24f8389071e) (w 0x2d56347872b0f39 0x2d5e3928733070d 0x1ccc1c54b598cca 0x140c3244b5b8e4a)) (q (w 0x1abc2ae871096bb 0x1ed63da800496bf 0x1a2a5b0c60b0b15 0x2aaa5b1c6510d36) (w 0x1341d54b658676 0x2da614c83aa96cf 0x127c24e845b1555 0x2db605781e496d7))) (q (q (w 0x11da5b7c0ad0191 0x11bc4fe4b7187de 0x1d0c133838a93fb 0x2dd6370879c96e7) (w 0x1e745bbc317074d 0xeaa5bcc75f08de 0x2dee1b189590626 0x19ea5bec76305b2)) (q (w 0x2dec5b84b7f8c9a 0x2abc1c54b7192b2 0x2e063058586955f 0x25625c1c30b0759) (w 0x193433e4b8593fa 0x2dec5388b70970f 0x2562538c3630712 0x2c429d4b7188be)))) (q (q (q (w 0xd8c5bc8a5c9713 0x2e2e541879c96f3 0x2e362ae86a509b5 0x2e3e02680530181) (w 0x2e4611184570939 0x2e4e36784a50cc5 0x2e56220843105b1 0x2e5e16982d708a5)) (q (w 0x1a1a5ccc72f0f39 0x2e0c24e4b9b8ca2 0x1d543c94b8388b6 0x2e7e2618b8c973b) (w 0x1e843cf86f51505 0xd8c09e89a49743 0x2b4c4ce8ba09747 0x2d945a04ba58dda))) (q (q (w 0xd1424f4b6b96d6 0x1cac3354ba78872 0x11ac3cf4ba98f06 0x12625d5ca8305b2) (w 0x9aa1c7c43d071e 0xc725d6c02b05e6 0x14c572431d8a72 0x14e0298ada95cb)) (q (w 0x2e8a56dc3b116e1 0x53c4db4b71876a 0x28961e38a24936f 0x2ad250ac0771429) (w 0x4ac1cd4ab58e7e 0x2ea639f8ba89747 0x2732575c44715d5 0x87c59e49cd8eda)))))) (q (q (q (q (q (w 0x14962fc8524967b 0x123d8c7b10009 0x1ebc00247a98f52 0x1ebe3fb82d0800b) (w 0xb423fbc7f905a1 0x204c1b042d18ffa 0x1ff640a83608ff3 0xd82408c81106c1)) (q (w 0x20e42724361901e 0x204e41d84e4901f 0x139240ac83f09c9 0x210c27248399082) (w 0x20ee428856a89cb 0x15aa41fc84f0ad5 0x21342b5484190a6 0x210e434864e8ad7))) (q (q (w 0x1f0a327c8670c9d 0x22143eb47c3910a 0x1fb644287ec8faf 0x2172417c885105d) (w 0x221443b484d910a 0x1ebe44287ae909f 0x203a1b0c88506c1 0x22142b5480f910a)) (q (w 0x1efe44387be8ad7 0x20623e7c8870f9d 0x221c4364819910e 0x1ea644387a890a3) (w 0x20423fbc8870fed 0x221c4094811910e 0x193e443864e9027 0x1fa23e8c8830fa1)))) (q (q (q (w 0x220c3f847e99106 0x209e44188268fe3 0x1fe2419c8831065 0x220c42147f99106) (w 0x20a643e88289087 0x20223e0c87d0f81 0x21f4002480990fa 0xb4643e82d0800b)) (q (w 0x1eea40ac87d1029 0x21943e447bb90ca 0x1f5643287d48f93 0x20aa3f2c8650fc9) (w 0x219441a482b90ca 0x212e432884a906b 0x218a429c86510b5 0x21943d8485b90ca))) (q (q (w 0x20e643288388f63 0x1f2a41dc8651075 0x20843fa47cb9042 0x207e410881e8feb) (w 0x2baa406c8211019 0x2a7c1d648218e82 0x218e1238a8690bb 0x219612389e106e9)) (q (w 0x2332433c075173d 0x296a434c413082a 0x914436c35906ae 0x137243bc37b06ee) (w 0x21f6357855d0952 0x1a2a441c12b072d 0x155c38448858522 0x183c27648878d9e))))) (q (q (q (q (w 0xba413749e18c0a 0xa4c3568a15058e 0x28561aa837684df 0x1212543c9fd0751) (w 0x1af426d4a9f8826 0x104c2404aeb8aba 0x2ec627c89d0975f 0x2ece32e865f05c2)) (q (w 0x2ed635386ed0e15 0x295c3cf831b08e9 0x5040064bb78ebe 0x2eee12e838a9773) (w 0x1a225dec54b0c7d 0x12725dfc6ed0522 0xd0c5a24bc188c6 0x2d1624f84990672))) (q (q (w 0xce45e1c45b0939 0x1e4a5a2cb45172a 0xbc1c34bc58dc2 0x2c2e5858365178f) (w 0x1264410830d05b2 0x6f21c7c38f093e 0x1dd25e4c385175a 0x296a5e5c65d0e2a)) (q (w 0x1e7a5e6c27504f6 0x1d041c74bcf8ebe 0xbd4135438f887a 0x1cbc1c38389005e) (w 0xab25e8c7890f0e 0xe225e9c23f04e2 0xb62585c3651616 0x1eaa19cc3430672)))) (q (q (q (w 0x178c5054343822a 0x2f5639685889417 0x2dfa5ebc0f302d1 0x179431a4bd984f2) (w 0x2f761b28b4697b7 0x2f7e24d83390ec6 0x1e6a5f0c11514b1 0x25c25f1c6e10bbe)) (q (w 0x15b45334be58236 0x3a2533c7610c2e 0x60c1b3856f0292 0xce44484be78206) (w 0x1f6e00287da8673 0x8ac45e4be98266 0x47c3da4beb9122 0x2fbe1ae839697db))) (q (q (w 0x11741d44bf1822a 0x2fce1b183b102a2 0x58a5fac5e30c69 0x2f3a599c2ad1666) (w 0x119446a4bf78c3e 0x117c4724bf9922a 0x22825fccbf908ba 0x58a5fdc8cf0456)) (q (w 0x1c7c1cb4bfd8226 0x30063b1878697ff 0x10a4601c2d11039 0x301605681e48853) (w 0x1f4a603c465179d 0x16dc5fa4c09800a 0x302e174826a97eb 0x128a606c5090145)))))))) (q (q (q (q (q (q (q (w 0x303e32d865d0492 0xe2411f80eb1665 0x2cce1b183b11542 0x58a608c0ed0349) (w 0x19f2609c11501da 0x142c3c34c1584f2 0x306625d8962982f 0x1ec260dc61709d9)) (q (w 0x1c641ca4c1d81da 0x30860888586983f 0x32a611c2770731 0x2ae2612c09500f6) (w 0x2dba613c1e90936 0x11946134c2980e2 0x80455c88cf1172 0x119424d4c2783ea))) (q (q (w 0x30604b80c09857 0x22f2616c3b10751 0x2ae61008ab917e6 0x30be031811902cd) (w 0x30c610f8bf31121 0xe641a1c11f0685 0x30d625f88c89867 0x26d261bc11b072d)) (q (w 0x3cc5f649b5829e 0x2fb60b48c1302ce 0x8040fa8ab91171 0x1ebc40b84249573) (w 0xa8c1ca4c3987d6 0x1c6438a865d1877 0x30fe3268286987b 0x30e63bd8c390ee9)))) (q (q (q (w 0x25fc3bc875715b1 0x310e30e858a9883 0x103c622c7590ef1 0x3094614800c881f) (w 0x31260a4800c988f 0x312e0a4814f0019 0x1e4a626c15315fd 0xc0c3cb4c4f8606)) (q (w 0x16c04b8b8e98a3 0x115c03880ad029e 0x15846128bdf001a 0x16e5f384491142) (w 0x311a0a7c7531789 0x115a5c7cbe70ac2 0x15843878bdf8daa 0x1124615805a988f))) (q (q (w 0x314e370870e80b7 0x2f3a62ac11914b1 0x315e4d986d508b2 0xe141c6836307c1) (w 0x59c02182ae98b3 0x1b5422c4c5b80c6 0x238c5c7889e98bb 0x8040fa820b119a)) (q (w 0x854615489f83d2 0x1b2c428880498bf 0xb8427a8c618666 0x203c43586ca98c7) (w 0x319e17084f518cb 0x311a634c069055d 0x126c3c28895029e 0x236402d843d0e82))))) (q (q (q (q (w 0x1e140a7870e80b7 0x309c4458561029f 0x7d410081e900b6 0x16e21e87410416) (w 0x309e36a84570935 0x16c623c43d11b2 0x245a02dc1f503d2 0x227c02d8c6b841a)) (q (w 0x227e1708c6480b7 0x31b617f8c1f189d 0x1934637c6e90f21 0x1ebc4014c718e2a) (w 0x198263ac33318e7 0xc8402d4c778036 0x115c36a814e80b7 0x203c4224c798936))) (q (q (w 0x1c7461d4c7b8a86 0x31e261dc65b0cc2 0x30ea63ec53d0642 0x31b46318c7b09e2) (w 0x11ec3a08c7d1862 0x12fc2c24c7d887a 0x178c63e88d898ff 0x1b2a63ec5170be2)) (q (w 0x30ac4974c8185c2 0x2282641c321087a 0x177c641821f180e 0x31ec2f288d8980f) (w 0x46c46c4c838a2e 0x3ac1c68363120e 0x8fc154816902ce 0x320c27884f50cc2)))) (q (q (q (w 0x1d042ca8c7d180e 0x1ed44164c07887a 0x320e00d8c7d8946 0x320c330824914b1) (w 0x3216067811f18ca 0x321e1b183b10711 0x24ba642c5e31909 0x10f43a086c11366)) (q (w 0x32246418c3a9913 0x321c483811f190a 0x5a40b380eb019e 0x301c035832b0a82) (w 0x18ec31a8517087a 0x2cfa603c7410b2a 0xa5c46c8b3f88da 0x225449482d90de2))) (q (q (w 0x321461d8906990b 0x3ac62c8447086a 0x193411f82a902d2 0x13c427a865b0cc2) (w 0xc84150815918f6 0xcbc48b4c3b8e82 0x17c42f18c3b1913 0x295a61dc5170b2a)) (q (w 0x243c48a8c8b8dda 0x323e2388bce991b 0x322c4704c91925e 0x19346468c9111ca) (w 0x20944288c81181e 0x150c63d88470bca 0x245a645c5170bbe 0xe342018c918902)))))) (q (q (q (q (q (w 0x32340b4836301d6 0x1984326823f0552 0x322c27884f50cb6 0x322e3a085df0b2a) (w 0x324e0b382a70731 0x198464ac01b02d1 0x47c3d4824900d2 0x303c38e8c93022a)) (q (w 0x211c41288511902 0x217c3004c978a86 0x45408f811b0f52 0x198438e82491926) (w 0x138427884f50cb6 0x145c2ca8c8b192e 0x18ec6038c3b1912 0x16e2ca805b0c6a))) (q (q (w 0x1d0446a8c3118f1 0x315c48a44e1887a 0x4cc3ef84e490bf 0xa5c52e4c0798b6) (w 0x2f6448e4c3b9296 0x248452b86e10dda 0x322e374879298f3 0x10e45d04c998eba)) (q (w 0x326e1d8845f092e 0x2b6264ec71d0cf9 0x16c4964c5598aa 0xccc40684e480b7) (w 0x1dd462782df0d86 0x1d544bf85e30bda 0x245461588d4901b 0x2fe421d84950762)))) (q (q (q (w 0x3286056800c993f 0x2f9c0f28561184a 0x2484482815108e2 0x2ae464f88d71126) (w 0x82c0fa820d03d2 0x329617f839a9947 0x56c08f801f0f55 0x24432b865902be)) (q (w 0xf9c3df8721072e 0x31d45f88805100e 0xaba00fc2e10666 0x57c08f80050492) (w 0x10945f8839b103a 0x168400f82cf05fe 0x1b0c56c8c410eae 0x30f43ba409185c2))) (q (q (w 0x7c5f8856a8caf 0x31d440187590ef2 0x7e36182e10666 0x92421287ab1035) (w 0x47c38c82af0ef2 0x2fc41cd839502be 0x7c0afc2cf05fe 0x195c170809109c6)) (q (w 0x7d4105880d1946 0xc841b78201041a 0x314c3c940918bbe 0x1dd436087550642) (w 0x165431d853d0eaa 0x203616f877a8caf 0x1024622481d8d8a 0x1dd43618542987b))))) (q (q (q (q (w 0x31d440587591096 0x18ec28b881d0666 0x20443904c538b2a 0x33c32c8543108e) (w 0xdbc0b48167055e 0x23c60884249023 0x211c3df88190f52 0x23e03480630a86)) (q (w 0x47c3d588490a85 0xabc40881150492 0x168c3ba808f02ce 0x2b6462087570b42) (w 0x30aa047c51706de 0x179463d45a3843e 0x165431d8517011e 0x13c45548774811f))) (q (q (w 0xbfc04747bf8d86 0x1efc40e8c53059e 0x23e2ca80910c76 0x1efc28b8ad50ffd) (w 0x20462ca8c3d0c76 0x2042424cb090a85 0x24440e808f0646 0x196632c8720811f)) (q (w 0x24ba408cc0901f9 0x2c2646c88c118be 0x1d6420787790806 0x316c3fe86589813) (w 0x109407987ab023e 0x1d5c2d08c410eea 0x1fec42d88170c02 0x30243ff87af05a2)))) (q (q (q (w 0x197a3fec0cf06de 0x1fcc12482af187e 0x464641883918aa 0x32243fe85e50236) (w 0xc940b48167019e 0x1efc047806b065e 0x24431d85170cae 0x165402d881d0642)) (q (w 0x235c30f8920811f 0x2ae46518c9f0123 0x195e0fa820d03d2 0x212c2a184e3003d) (w 0x20741998c391016 0x7c40e815e803f 0x1efc105820d0402 0x18d4319895b0cae))) (q (q (w 0x16541b7805b011e 0x3234489401f8642 0x23e022867c80b7 0x57e18182ff16fd) (w 0x19723fecc79123d 0x2aac1c2480b8c9a 0x10f462b481d8762 0x148c33c485b8e82)) (q (w 0x1a464a4ab98a3a 0x59c06787b49813 0x3046154824902d2 0x30ae21e843b1199) (w 0x30e63a0843d190d 0x1e7a047c043011d 0x24143af84710c3e 0x30fe48f88d71242))))))) (q (q (q (q (q (q (w 0x80448b8c2b1611 0x315e30f88e298a7 0x320263cc4f10945 0x31e43308c8989ea) (w 0x1eac3da886f105a 0x315e62b894e991b 0x252c35284bf0d15 0x328e62e89b2992b)) (q (w 0x196a653c6ed0e21 0x5fc0e34ca98c9a 0x31de1248c769957 0x21d43d28c1118d1) (w 0x29741c64c6990d6 0xd8c40e891f0e82 0x1d0421e89b2903b 0x32be4128c78995b))) (q (q (w 0xec43a0843d1541 0x5a4075881c9963 0x32c456d894e9967 0x72428d80a8996b) (w 0x3440e247c78f8e 0x1a43e387ab196f 0x1f1e617816702c6 0x248437a846f157d)) (q (w 0x207640e8cb5123e 0x1694285861b09d9 0x10f44c889b310be 0x244c48289150e82) (w 0x24844f389b29973 0xec41be8383123e 0xe0e1b183af0756 0x1f3c40985bd01f9)))) (q (q (q (w 0xbf40678333100a 0x924659816702d2 0xdbc11f82dd0552 0x13dc27d86609977) (w 0x32fe07685c4997b 0x20f440a87ab10b2 0x21fc6278c8a9983 0x202c32e88390e2a)) (q (w 0x165465d8cbd113e 0x21fe2f685990c5e 0x2fc27e81a314dd 0x33c1248be90082) (w 0x29bc65e8c0694df 0xcac0b38169019e 0x17c42f6887f00d6 0x1654317862d0b32))) (q (q (w 0x21fe3ae87948657 0x29be62882dd18ea 0x1e52603c2e118c1 0x301c630c65d0e2a) (w 0x31441058a6f197a 0x1ba46578878980f 0x1c5460487910a32 0x29bc405865d0cc2)) (q (w 0x165431c8c5118c6 0x2dec1d8891694df 0x1ac0b381111966 0x47c08a87a898c7) (w 0xccc0b38805195f 0x32ce16e82a90492 0x1c746048be11925 0x32f444f865d0cc2))))) (q (q (q (q (w 0x68c0494be198b6 0x1ef405580bf09fa 0x4543d487a50f8a 0x32cc0b38169023e) (w 0x2f8416e82a90492 0x18b42cc85f10bda 0x31c460741a38c5e 0x31a441688811912)) (q (w 0x13f627982a31822 0x13f627e8a0b17c1 0x1ef600f862f180d 0x10f46188c270f11) (w 0xcac489890511aa 0x301e2f885b30642 0x316a0d1cc6d0345 0x31dc1c68be9047e))) (q (q (w 0x3ac06786c10e5e 0x59c0b487890f0e 0x24140358741087a 0x68c1958c071226) (w 0x68e2ca85b30be2 0xcae1c6872f0f0d 0x2414603c741087a 0x5a40758c631226)) (q (w 0x31dc6464c0f80d6 0x30445058c669823 0x16cc607823f18b6 0x59c0b480cf0a7e) (w 0x47c27e4c0f80d6 0x59c0b480cf181e 0x18e4537806b0a7e 0x165400f81a318a2)))) (q (q (q (w 0x13ec44f41a38f7a 0x1ef6201848089fb 0xaa40b480eb18b2 0x11ec1508159047e) (w 0x29be3a0889f841a 0x1c5440988791915 0x303e65e865d1016 0x16642f684fd14de)) (q (w 0x68c1918595003e 0x3046400887494df 0x16dc07e4c279902 0x227e2ca889e98b3) (w 0x31866308a0b09f9 0x318663085190f2d 0x3182631c82b0945 0x1d045378639113e))) (q (q (w 0x68c1068595003e 0x213430041a3925a 0x204407e81190f9a 0x33c2cc84df0b7a) (w 0x13f463b8c54913f 0x1ed227ec0cf0b32 0x2b642728cc117fa 0x32bc1cc4a6f8b32)) (q (w 0x31d4199835b100a 0x12e625c8526900b 0x68c19081f518a5 0x1e1c1bf8b7895b3) (w 0x247c49087410ebe 0xdfe65c881d196a 0x316427285bd1021 0x47c3da80050fa6)))))) (q (q (q (q (q (w 0x16540b38169022a 0xdfc0888166903b 0xcaa48fc5b30b2a 0x1bb43d0432b8e82) (w 0x253c4a48c5716f3 0x24604887fc97fb 0x2ff43d086e117b1 0x253c4718c5708ca)) (q (w 0x46c0758091180e 0xaa448f816702d2 0x2462d98595047e 0x1ff648b8c391259) (w 0x3b441388570b89 0x1ff2076cc830946 0x32e42ca816301d6 0x30fc5fc8c2c90af))) (q (q (w 0x2fec24f491f86c6 0x30ac1c08bfb95b6 0x301e2db87fd122e 0x245c61583b117f5) (w 0x1ed460384e50b7a 0x44c157806900d6 0x1654088891f185e 0x301e2b080c497f7)) (q (w 0x301c4504c3f9126 0x1740358c3f15b6 0x2fec2898ae5055e 0xdfc1c182710642) (w 0x44448f81bf0b66 0x4441bf8bad1972 0x2442d982a110ae 0xd74641865e86ff)))) (q (q (q (w 0x316c64981630e3a 0x207c2154383997a 0x3204613887507da 0x3cc2cf859d05c2) (w 0x32f440e8be118ee 0xabc1c982ff02d2 0x19821c9c5950706 0x1eac4378c811906)) (q (w 0xe0c08a8cbd18b6 0x21c42e2442b82d2 0x10ac63b80f31902 0xdbc0b4839309c6) (w 0x19721c9c595197a 0xa9c6348c81154e 0x32f41c181150726 0x2b64048837f18b6))) (q (q (w 0x24600f81a30b2a 0xdfe0b384fd02d1 0x1a1a1c9c5610e19 0x1bb4352842b897e) (w 0x167e326808e89fb 0x253c5fe847111c5 0x111c21a8c84903b 0x167c02d881d0656)) (q (w 0x177c1bf85ef17d2 0x68c00f85b30642 0x3ac124823f065e 0xaa40b38169019e) (w 0xdfe2ca8091041a 0x211c3e78c591025 0x187c46a47cf8a86 0x215e48a805b103f))))) (q (q (q (q (w 0x215c40e87bd0655 0x1f3a195cbe90b3e 0x33c124832f06de 0x834154816702d2) (w 0xfa40e347cf8b2a 0x30bc3d587fb0902 0x1f3c28d832b10df 0x7c2d9837f0c72)) (q (w 0x8fc19483230346 0x5a406780eb0492 0x24410682a902ce 0x227c31c432b8b2a) (w 0x59c0b4832b09e6 0x7c1b782a90492 0x1654048820d0346 0xdfe65e8a6e8657))) (q (q (w 0x21442518c810cc1 0x1f3e2a18847104a 0x32f462d837f0c72 0x20962ca816700d2) (w 0x21cc6348853197d 0x138c07686611902 0x58c03482a7104a 0x165465e8c5b02ce)) (q (w 0x1f3e65e87ce81db 0x1fbc640880b050d 0x33c3da87a910ea 0x18e2412c2af02d2) (w 0x135a1bfc37f0f9e 0x228435284bf0ac2 0x30ec64a47cf9296 0x1e243c1872b0ebe)))) (q (q (q (w 0x1ef43c348518e82 0x198425087cf0ebe 0x20743a088510d82 0x14745c3805b0f9f) (w 0x20762d985df0bde 0x215a428c86f17d1 0x2e1c42881130f9e 0x207431c85150a36)) (q (w 0x209402e82a706fe 0x32f462d83290b66 0xcbc19180ed0b2a 0x1fb414342a7841a) (w 0x197c640864d10d6 0x1a460482af0cc2 0xcac62d8cbd054e 0xc8c10681a3003e))) (q (q (w 0xe12153c5950122 0xaa40b480eb0f7a 0x31f4330432b847e 0x32f43da88751902) (w 0x166464b863886ff 0x21cc42985c509c6 0x5a433080f31902 0x4541bf80691812)) (q (w 0xcac62d8cbd01da 0x564153839107c2 0x11ec0d1801f0542 0x1654048832f041a) (w 0x3b6317895a8123 0x2fc316853f18dd 0x1f0440480930666 0x167c3e687d3109e))))))))) (q (q (q (q (q (q (q (q (w 0x33c40880fd0082 0x924076816702d2 0x16fc2dd82dd0552 0x68e2ca8755189e) (w 0x1fbc40985ed12b5 0x302432f864d050e 0x59c0b480cf1022 0x316c3aa8c4f055e)) (q (w 0x1b1433042a78b2a 0x200c41183330946 0x18e428c87908657 0xb7c3bb437f8bda) (w 0x9e464544e38d8a 0xccc03582af054e 0x203c409880310f2 0xdbc0d180ed06fe))) (q (q (w 0x313c2df85b50b76 0x3b62ca875509c6 0x33c07e880f0f99 0xaa4124816702d2) (w 0x303c3b984808347 0x3b4106837f0346 0x16fc2da85bb06de 0x3b62ca8755189e)) (q (w 0x1ed441b84b909c9 0x32940af8bf1023e 0x195c40283030602 0xc8410586310c5e) (w 0xb7407685b50b76 0x203a0d1c2490546 0x1962153c0bf0a7e 0x2aa43bb44b98ede)))) (q (q (q (w 0x18b640f891489c7 0x138a318c3631859 0xd8421284a30972 0x24c1538333059e) (w 0x20a43e088091036 0x1f4408f80410ad6 0x3f440887cd0fa6 0x68c0b38169019e)) (q (w 0x16fc2da85bb06de 0x92415482dd0b2a 0x24e20484808083 0x33c07e87cd0f5e) (w 0x834191816702d2 0xb7415482490082 0x1062ca85bf06de 0x18e20d1c0cf1021))) (q (q (w 0x1642c542a78a36 0x138e019800c86c3 0x198228dc10b0019 0x128c32cc4810ee6) (w 0x16ec04987af1046 0x302432c476f841a 0xca42ca820d0ede 0x7c04880410646)) (q (w 0x30c464f88bc8cb3 0x32aa3b7c8d917e6 0x17bc16787c18602 0x1e943f184e50656) (w 0x1dbc08980050f6a 0x201a002c321122e 0xb8414383330fe2 0x197c33082ff0c9a))))) (q (q (q (q (w 0x140348c09055e 0x4cc05280be800b 0x1fcc40987b30a7e 0x197c32682870fde) (w 0x33c40880171812 0x1ac19282af02d2 0x18e2002c36f000a 0xcac40785ef0f8e)) (q (w 0x2960b3806b00d2 0x34405283010385 0x1ac48b88110ede 0x140b3816300d2) (w 0xc841b7865718b6 0x29621d88c0800b 0x46c180c9171612 0xc962df83210706))) (q (q (w 0xc940fa83210601 0x3b40208659000a 0x2442dd85b50b7e 0x164938595003e) (w 0xdfa00fc0631575 0x6415740418ea6 0x3b6170880c8123 0xaca180c6ed0f45)) (q (w 0x120a192c24900d2 0x10c0d1432b800a 0x68e158816702d2 0x3ac11f80a50709) (w 0x4441388163055a 0xec41b18631074e 0x23644b2892e814b 0x2945f9845f0667)))) (q (q (q (w 0x16542df8917120e 0xe0e3a0892c814b 0x195e48b8631120d 0x58a32cc7fd120d) (w 0x195c088865901d6 0x2aac59946578b2a 0xe0c2ca865708b6 0x195a32cc0a5122e)) (q (w 0x1e542f888d508c2 0x1b543a9876305b2 0x32e421e87890f0e 0xe0c32c89051226) (w 0xcac2d98005014a 0x195e376868c814b 0x309426b85090959 0xd3c35284bf037a))) (q (q (w 0x2254494822b0ac2 0x20441ae839904f2 0x7c1b7816301d6 0x144c27646598876) (w 0x22540c38099107a 0x85421d81b7037a 0x15841a78b6e8edf 0x1dbc0858895001a)) (q (w 0x23643d5821517ce 0x7c32c811b022a 0x245c035805d1182 0x16cc1b783250346) (w 0x1f1e5f38ca08edf 0x16ec2da85bf0edd 0x311c3c4476f8b2a 0x85444a892d069e)))))) (q (q (q (q (q (w 0x30ac32c811b11b2 0x17403589171182 0x1966192836f0346 0x26443c38041125d) (w 0xe0c496883d087a 0x16f460989170f56 0xc943b786590b6e 0x142ca80a5003e)) (q (w 0x322020c32b0b66 0x15841a78c250f8e 0x32052c8c1112a 0x2254195c07100f6) (w 0x236405288c117ce 0x7d410081e918d6 0xeba020c0410416 0x177c2c540a582a2))) (q (q (w 0x1ea408a89068cb3 0x44425786588edf 0x2f605580bc8cb3 0x253c4718c57133d) (w 0x1f3e2f687948f8f 0x1f460028483122d 0x1f4e63c84f11091 0x25fc3bc87570c01)) (q (w 0xb3c5f882868c03 0x1b1432684250f52 0xc941568bcb0cbe 0x2fac64f47e39032) (w 0x178c1cd88bd0672 0x236219cc8130ede 0xf9419c47fd97e6 0x1f8c12182a5084a)))) (q (q (q (w 0x18c23d832506de 0x195a19cc81900d6 0x1e4c64a86a5097e 0x9cc3b8864b121e) (w 0x197c1388275060e 0x203a1f2c2ad1796 0x2e1c18486e717ea 0x108c3fb83e5054a)) (q (w 0x18043fe8339081e 0x213442780a7096a 0x21143e187ed105e 0x1ac3e98543108e) (w 0x18d428b832500c6 0x29e2ca863b0f7e 0x2f20d1c36f0345 0x211c099854304e6))) (q (q (w 0x6843d487c50fb2 0x10c06781a31882 0x29c0b381690562 0x1efc31a8517064a) (w 0x31ea053c5950c76 0x44c62a40bd80d6 0x17c42f280bd02ce 0x145c19287bf014e)) (q (w 0x29e2ca863b0c6a 0x58c06983971971 0x1ea4409876f0bc6 0x145c2a188470b2a) (w 0x1c7415283948343 0x68427a865b0cc2 0x145c03587d300c6 0xd3c27041a1864a))))) (q (q (q (q (w 0x684489889110be 0xe0c23d85df0a7a 0x24b20d0c7fd00d6 0x6860d08339887a) (w 0x1f1a1f2c75d0f25 0x1fea207c92f10b6 0x2fb43d588811932 0x103c0b38169019e)) (q (w 0x1cbc483827904e6 0x68c1c187fd071a 0xac40b38043064a 0x90c11f816901d6) (w 0x16540d083390566 0xe620d0c5170bbe 0x32c449641a38236 0x8fc15281a300b6))) (q (q (w 0x196c330871d0c9a 0x1ac3e980bd09ea 0x8fc65a8cb880b7 0x59c15981110236) (w 0x6842f885e500b6 0x145c2ef8325014e 0x11ec2ca863b0c6a 0x1602080050fa2)) (q (w 0x26ca020c6f314ad 0x1d04223805b8daa 0x2f66358004814f 0x686058854f018d) (w 0x2e3a0d1c1f511b1 0x2252121c1e9069e 0x90c46043398416 0x2f410081a30672)))) (q (q (q (w 0x126a002c927000a 0x119410a8ba1068a 0x20e443986c8817b 0x90e44086e88347) (w 0xce604b86d505f5 0x160028699124d 0x103e24d8bdf0e25 0x108e19183290ffd)) (q (w 0x109637882970d11 0x2e82002c0051245 0x138622f8c9b068a 0x1bb42c687310d0d) (w 0x1e8a2f2c6a5097e 0x1a1c5a786018e56 0x12fc37686570bca 0x13040a985888bcb))) (q (q (w 0x16002892a8cc3 0x1d7c05389fd0f3d 0x1dbe43f89d08dcf 0x2e823dfc7630f15) (w 0x11645c547c388b2 0x17923e2c3450676 0x87c24d45e58d4a 0x87c20747c7869e)) (q (w 0x2a2a207c34f0ac2 0x1bb43e286a50dda 0x1f4e41b84b48fa3 0x1f6608884af0b15) (w 0x1a943f1c4bf09b5 0x151c2a984ec8fdb 0x20163b187848ffb 0x2f3c52b831b1755))))))) (q (q (q (q (q (q (w 0x17c44974807814e 0x1b543c2480991b2 0x206616c8a5d101b 0x206e3cd872b0d0d) (w 0x20f240ec4731741 0x1a3240fc5ed0bc6 0x2362412c6ef097a 0x1e5a414c92f0c3e)) (q (w 0x1874276482f8dc2 0x21260a889a4908b 0x18d2426c5410c75 0xcec16c484f8b7e) (w 0x29c22c4851868a 0x216e397838a90af 0x217e2c687310d15 0x6ca437c4bb09d9))) (q (q (w 0x31a438c38d175a 0x129c26e489f867a 0x27bc25684d8923f 0x1a1c18b829a929f) (w 0x158426d499f8d16 0x9c2694a6f80e2 0x12b42694aa989b6 0x2b662b684ec9577)) (q (w 0xe22584c6b90e9d 0x4441cd4b33978e 0x1d225c5c58b16df 0x1439e8b8f8d72) (w 0x13040a9858a800b 0x2f2e2b7800c978f 0x1e425f0c53d0c6d 0x1bcc5464beb8eaa)))) (q (q (q (w 0x2fee04c81bc97db 0x31a5fec6f50f39 0x1e72603c33d015e 0x2d0a604c6f508e6) (w 0xc9c2414c0f88da 0x57e0af84829827 0x18e20bfc0d102fd 0x11c25a4ab99572)) (q (w 0x30b602e82c49857 0xe62617c27f0729 0x1ec41a18c318502 0x19e261dc7ff0ff6) (w 0x2ae461fc5190a2a 0x32401080c69573 0x311e19684849883 0x942629c6150b09))) (q (q (w 0x1a9c5df4c5585ca 0x1a1c15c8688977f 0x10543bb42b98f1e 0x3166070819898af) (w 0x17662ee84e90bb1 0x2c922eec86b0d91 0xc6405c4c5b8c22 0x181c630c1e103be)) (q (w 0x6c40514c6789d6 0x32417680290a1a 0x4240bb40298186 0x10e458040a380fe) (w 0x177c3ca41b188b2 0x1436366878285db 0x10c45ca88511785 0x5140b84b019682))))) (q (q (q (q (w 0x31be37687c498d3 0x2d4a638c13f1359 0x1b3c3894b53809a 0x320638b857c98ef) (w 0x26ca642c1450b0d 0x1bd45ca84970e06 0x1e40bb4c89957e 0x1622646c1051917)) (q (w 0x2cda649c145141e 0x4ec0ba4c958d66 0x2e9c22c8498992f 0x5c402581769933) (w 0x327e04b80ca9937 0x328636882650cc9 0xfde34383f70d11 0x32ae0fd85eb0c71))) (q (q (w 0x2dda657c6510cc9 0x215c6444b778636 0x32ce29e870e9913 0x149a65ac0550539) (w 0xc2c14e45258a4a 0x32e62ae87128a4f 0x2a925a2c2371689 0x178431a4aa5888a)) (q (w 0x3b42424cbb8b6a 0x18245de40ed8832 0x32f62ae8646977b 0x271265fc1230afd) (w 0x80431d4cc1878a 0x331607a81629987 0x1bd43d04cc78402 0x332e2b186449993)))) (q (q (q (w 0x1be4666c4bd0d0d 0x2ce05981e4999f 0x14a2668c6ed0f35 0x2241ed45298c12) (w 0x1e82669c16f02e2 0x5c266ac6f30c1e 0x110c3c44cd78436 0x336e044817299b3)) (q (w 0x337612f83c50709 0x2aa2059c6110165 0x1e8266fc4bf0aba 0x18843d04ce18c26) (w 0x2aa455d4ce38de6 0x32e42ae86d31577 0x339e3af8c0899cb 0x28ea674c54d0c8d))) (q (q (w 0xf3c1c44ceb8432 0x33be1aa8c3699db 0x18d2678c6a90e91 0xcbc2414cf383f6) (w 0x12fc35489ee99eb 0x33b639e8cec99ef 0x1d2267cc3d50ea1 0x8bc322469d8d3a)) (q (w 0x33f6110864699f7 0x33fe2c280570b0d 0x120a263c4c70b15 0x1ce43a44d0183f6) (w 0x162c2958ad89a07 0x15426d89ef0b12 0x1b343324ad9809a 0x2b6656c868a9a0b)))))) (q (q (q (q (q (w 0x190a683c0550b11 0x155c2764d09842e 0x343620983769a17 0x18d2687c4570929) (w 0x1cfc2864d1183ea 0x2d765ae87889a27 0x26d268ac1ff0901 0x129426a4d178c1a)) (q (w 0x182c65e4d198aa2 0x34760f984809a37 0x281e4c28a0709d9 0x201268fc60b0c7d) (w 0xc3438748058d9a 0x131e0a184c69a43 0x1fc43e4d238c12 0x130468c8a069a4b))) (q (q (w 0x5ba68cc0750286 0x1cfc5a84d2780ba 0x14ac29687a096a3 0x2c7e11a8b1e9a53) (w 0x33f2695c4bf0d19 0x1aac3a74cfd8c26 0x34be2b789a89a5b 0x1aa425f8ad9133d)) (q (w 0x34c604c80ca95b3 0x11244e54d338ab6 0x1d7c2248b509a6b 0x34e62a387109a6f) (w 0x34ee389852d0e15 0x120269ec355130d 0x14ac26a4d3f840e 0x35060a1858b00ea)))) (q (q (q (w 0x18d26a1c07502dd 0x34a43874d458bd6 0x351e2b685869a53 0x5d26a4c55d09b9) (w 0x35360a08d4b80ea 0x143639f875f0a19 0xeb26a7c3070dd5 0xa441d54d5188be)) (q (w 0x9c01881729aa7 0x1340278c92804f 0x355e1978a9e9aab 0x213a6acc4e90c4d) (w 0xd4c1bb4d5b83de 0x357e0f68bae9abb 0x35861b187430715 0xa1a020c60f0081))) (q (q (w 0x62c07442878fe2 0x11c41d7418b8ae2 0x359620a84809ac7 0x134c55485070959) (w 0x139c2a58bec9acf 0x35a64bb839897db 0x2a0c556846b17b9 0xd1c19e8bdd85b2)) (q (w 0x404084800c9ad7 0x161c2648bca9adb 0x2640da4bcb8b16 0xcdc3854d6f8b9e) (w 0x35c63c484370de2 0x1374298804f0995 0xc42564d7389a6 0x13ec2cc84e49aeb))))) (q (q (q (q (w 0x35e601982689aef 0x19e433e83070505 0x2e262a48b889af7 0x35f610781fb1119) (w 0x1efa528c20d14a1 0x65a3dfc2d9086e 0x1514685419787f2 0x35fe4fe8abe87f3)) (q (w 0x48c6c0c977072d 0xbdc1f782d89b07 0x18d26c2c7870f06 0x7ac6624d878b1e) (w 0x14409e80b69b13 0x362e02983bb075a 0x314a436c86d06ed 0x4ec4f44c538ada))) (q (q (w 0x27a63aa8a388277 0x162a51cc41f0ef1 0x110c3c24d8d828a 0x94a6c7c7250e56) (w 0x1ec43f4812d1846 0x1dea6c8c7ff0ff6 0x364e20f837505ca 0x4b41cc80470afd)) (q (w 0x365e2f48a229b2b 0x36662fd85931445 0x36326cdc41b12a1 0x8c1634d9d8c16) (w 0x4746cc4d9f84ba 0xa3c07081569b33 0x2c4e14b8b129b43 0x2d8a6d1c6c10cb9)))) (q (q (q (w 0x20cc43d4b63897e 0x26be4d7857c90f7 0x13726d2c65109f9 0x1ac0b44da78abe) (w 0x36ae03582ae9b53 0x12626aacd5502e9 0x1bb455f4dad8436 0x97c35b8b589b5f)) (q (w 0x36c6328842a96b3 0x1d326d9c815107d 0x1e826dac73d079e 0x16326dbc6e10bbe) (w 0x1e426dcc7a30e5a 0x26fa6ddc7550bd2 0x16cc6c343c98792 0x36fe0fe81689b7b))) (q (q (w 0x2e9c55584591635 0x7d46a24c999932 0x34e63798d389b83 0xae26e1c2590595) (w 0xda41d342b98dda 0x371e1e0874e9b8b 0x36b2502c4031409 0x1bd45ca4dad87a2)) (q (w 0x372e29586489b93 0x361a6e6c4f30b89 0x29926e7c5e9041a 0x37461bf85150e2e) (w 0x34ba15cc6a30571 0x14b437e4d2f8272 0x1e226e9c70b0e26 0x155c3894dd58daa)))))))) (q (q (q (q (q (q (q (w 0x17345ae4dd78da6 0x8cc2b1864696bb 0x376e22189f49bb3 0x30926eec3210e15) (w 0x35d26efc22d0abe 0x1a4c5c34d758a0a 0x37863498b7e970f 0x168a2cfc6930b3d)) (q (w 0x1d0c55245a3869e 0x201639f8804954b 0x202a6b7c22d1add 0x7dc6094de38d26) (w 0x2d663a18b589827 0x9ba5b5c3b116d5 0x1d045e8426f800e 0x20663a0881897a3))) (q (q (w 0x2f626b8c6a71ae1 0x1dc1374bd98d2a 0x32263a08c8884df 0x379626c8031129d) (w 0x379e34b86991285 0x272257dc0d915f5 0x14240dc4de9848e 0x95c65845098a0a)) (q (w 0x29b63268a6c9bd7 0x34d2079c0f31839 0x1a4c5364c1d8ba2 0x37b613c8a6a9a6b) (w 0x546f7c4f90945 0x37ce41384a29be3 0x93c1bc4df5907a 0x9ec03182ae9bef)))) (q (q (q (w 0x1d842e589e29bf3 0x37ee283878893c7 0x1d426fec55f0c91 0x45c2bf4dff879e) (w 0x1aec6e34e018ad2 0x380e1f383949b8f 0xc0c553caa70cf5 0x381e3af87369c0b)) (q (w 0x382636a84470f11 0x320a705c60b1bb1 0x38360b48167019e 0x43a707c1170af9) (w 0x1632708c00b000e 0xd741cc4e138ada 0xb7412a4e15824e 0x322e0848c8a84ab))) (q (q (w 0x385e09c810102e1 0x38662f885eb1271 0x386446d85e911c9 0x4ac2fd8a2291cb) (w 0x386e2c7857c9c33 0x81644682051171 0x8140f781f91115 0x387657a868e840b)) (q (w 0x1e2a6e5cdcb0c85 0x182c2c64e1f8ba2 0x155c2e786449c43 0x16862d0883e9c47) (w 0x4c241fc209188d 0x311e1cb83950086 0x162a1b0c05506c1 0x2be2027c04b009e))))) (q (q (q (q (w 0x17cc3c84af9897e 0x17ec4d74e258eb6 0x17d42be4e27823a 0x25bc3c945f5823a) (w 0x38a641b84b692df 0x38ae2f985f913a1 0x15362ac854d09d9 0x38b608e81f302cd)) (q (w 0x38be31c84f30c69 0x1c4a718c5a50c49 0x150a719c3210a7a 0x204c4e88847065a) (w 0x211e40a8858865b 0x7ec24048599b9a 0x38d62d286269b9b 0x32da6d8c69f1b61))) (q (q (w 0x91c4764cb7819e 0x13e43654e379266 0xbd4174870c9c73 0x1b43d287b89c77) (w 0x94c3d887ea8f73 0x1ffc3f087c09c7b 0xa0a3e0c7b10f56 0x371a141c7fb0fe2)) (q (w 0x17a43cb4dc78e72 0x1b4c2a987089c7f 0x213e103884e9c83 0x126a721c58f14c9) (w 0x1c7433d4e458456 0x52c2c34e478732 0x14146fd4e498ade 0x1e243b085d69bf7)))) (q (q (q (w 0x91c1bc4e4b8f0a 0x37266e48abe9c9b 0xb0a727c0810019 0x287a728c2c9004a) (w 0x3d44604a1f8e5e 0x39561da8b7a9ca7 0x1cd40a283bb0751 0x203c42a85c29caf)) (q (w 0xddc00c8e3c90ab 0xf1c0514e5986ea 0x1d541bb89029cb7 0x26f272ec7790e32) (w 0xb5c22649bd8f52 0xecc550444d85a6 0x398618186e89cbf 0xeb4543828914ed))) (q (q (w 0x4241da8b729cc7 0x39964fe87a296e7 0x2cba733c2f90141 0x48c1cb4b2f84e2) (w 0x1a6c3444e6986aa 0x20f441984b69cd7 0x39be0a283aa9cdb 0x39c60ba80d902ed)) (q (w 0x2c3a739c279156d 0x7c40b34e758bee 0x39e613c82b09cef 0xdea73dc0ef1905) (w 0x32d41d44e7d848e 0x12bc3464cb5874e 0x3a060918d689cff 0x1dd2714c7b51c51)))))) (q (q (q (q (q (w 0x35e43314e838eaa 0x15a43904d798cca 0x210e42187209d0b 0x5c2743c1270af9) (w 0x15458b4135826a 0x31a61dd8c68962f 0x5ba744c14502e9 0x120a745c2251486)) (q (w 0x2ac41ca4e8d83e6 0x48c5ff8cbe9d1f 0x262e09e898a97ff 0xe6a65fc363074d) (w 0xb9c32e45798af2 0x10444004e9185c6 0x1ca41d34e93880a 0x3a5e04284da9d2b))) (q (q (w 0x2f361ab83591799 0x327613c8c9d0729 0x27061ae87a91381 0x2c46259812d1621) (w 0x2c1a74cc20d0905 0x5141d64b0788e2 0x32742bc8e8e9d37 0x164683457984f2)) (q (w 0x3a763aa87769a0f 0x2c3a74fc5e90f29 0x8fc1bd4ea18b6a 0x4fc59a8bca9d47) (w 0x91c1ba4ea5843a 0x3dc0778c3a9d4f 0x3aae1a187fa9d53 0x196a756c7b51081)))) (q (q (q (w 0xdd262ac65f18aa 0xd6c1ca4eaf86ae 0x17b437187909d63 0x3ace7068d348bdb) (w 0x3ad613d84b3170d 0x1eaa75bc3071001 0x1e2a75cc7fb04ee 0x4843da4ebb8e7e)) (q (w 0x10343bb4ebd822e 0xecc4ac4ebf8eb2 0x3b0e1068d649d83 0x1fba762c3b90939) (w 0x3b12763c2850fee 0x27c0de4ec588ba 0x3b2e2e88cd89d93 0x161a09dc06f0275))) (q (q (w 0x9c433f4ecd8e4e 0x3b46138839a9d9f 0x2742769c7150cf5 0x25dc4414ed58a32) (w 0x213276bc5eb0256 0x4b43d5484d8b76 0xa061408b109db3 0x11fc53582a306e9)) (q (w 0x1f6e3ed8c469623 0x14fe609853f13a1 0x33d2568c36b15a1 0x1cfc3324c47841e) (w 0x18c09081649db7 0x3b7e3098c8e9dbb 0x7cc770c11d02c5 0x1ed4259857e9dc7))))) (q (q (q (q (w 0x16743904ee59d7a 0x15ec28f8bea8b3b 0x184c6654ee78bf2 0x184c23887a09dd3) (w 0x11c46d74eeb8dda 0x3bbe36287769ddb 0x1724778c5cf09d9 0x32c4017810c9de7)) (q (w 0x11c157402f9872 0x3bde21e8bd09deb 0x3be611785d10c85 0x3bee3c587530f21) (w 0x24823acc7590eed 0x248648288d7191e 0x95615782550561 0xdea77ec6770735))) (q (q (w 0x109a77fc2470826 0x3c0616f8c039806 0x2f605e843f1741 0x3c0e208824b06f5) (w 0x2562777c4191ddd 0x2dc446e4f05876a 0x3c261da8b849e0f 0x3c2e352855d09a5)) (q (w 0x1c4a786c4451791 0x27e2787c6cd0d5e 0x1a324fcc107076a 0x3c1c485482f905e) (w 0x3c461da83aa9e0f 0x35423acc4090eb1 0x10f424f4d518776 0xa1e14387fa9e27)))) (q (q (q (w 0xea278ac3eb0e41 0x1a2a78bc3bb08be 0x116c16c4f198532 0x3c761d48f1b88aa) (w 0xaca048c0110121 0x3c4278fc0110032 0x1a9432b4f2186c6 0x874119888c9e47)) (q (w 0xf1c11a8f129e4b 0x904208837a9e27 0x147c3ad84e49e4f 0x1262794c7970f2a) (w 0x9044b44f2b88ba 0x2e6a796c24706aa 0x271a797c69b0dda 0x110c4824f318452))) (q (q (w 0xeec0b84f33917a 0x1b3435786669e6b 0x3abe2068eae9e6f 0xe1279cc4430935) (w 0x17447984f3b878e 0x3cf610e88b89e63 0xaba77ac03f1de9 0x3bd42bf80430076)) (q (w 0x3cfe22f8bce9deb 0x3d06120841d06f5 0x39aa06bc12701ad 0x1e7a735c6510dda) (w 0x3c1c4574f4388be 0x3d1634d86629e0f 0x12625f7c12717dd 0x6c61e382350362))))))) (q (q (q (q (q (q (w 0x3c527a2c6511e89 0x33c4de4f1586b6 0x8fc19082ac937b 0x23fc78389409e8f) (w 0x3c1e0a683ac9283 0x22f445c8b71119d 0x3d2e2a284ec9e93 0x1c42762c34b1d89)) (q (w 0x3d362ae86bd0dc2 0x35227a7c6a70cad 0x19927a8c0890d7a 0x1cbc3cf4f538da2) (w 0x269609e8471134a 0x26c25d0c9fd1741 0x26ea7aac43d10ae 0x10f466049bb8436))) (q (q (w 0x2e541a58bc29eaf 0x11cc6644bc3938a 0x2eda7adca5d1eb3 0x72c6d04f5d86ca) (w 0xb641b48401074e 0x23c6bd4da19cc6 0x3d8638c83749ebf 0x3d8e20284110ffd)) (q (w 0x2baa7b2cf610ef1 0x193432f4f678112 0x280c79e88c49ed3 0x3cf635e8cb89407) (w 0xb224cccf5b1331 0x3c327adc34d0d7a 0x2ab44eb4aa5954a 0x22224ebc46f13fa)))) (q (q (q (w 0xa3c7884f0d83ee 0x3dae02f81669e23 0x58a6c4c11d1b11 0x397a0f5c11d03d6) (w 0xb6272fc74304be 0x36827b6c46d08ce 0x117c24b8335067e 0x14bc298879a9b43)) (q (w 0x27f4731452f8996 0x1c4c1888a5c9cc7 0x1b4c2a98e410f0a 0xbc43c44f6f8e82) (w 0x146e081851a9ee3 0x120a788c3631e21 0x1af43884f738642 0x92c1ba4f758aba))) (q (q (w 0xd8c6a94f778822 0x354c39988849ef3 0x8fc6d14f7b8d5a 0x3df614883a69b47) (w 0x1ade12f86b71401 0x127c7bfc33f08ad 0xd2c5c84dad9b5a 0x5340064f818882)) (q (w 0x398423f4f83828e 0x152c3224f858f26 0x3db454a82d89f0f 0x3e2e627847e9f13) (w 0x27c24fbc9f71ef5 0x14f431c446788ce 0x3e36428849a9ef7 0x10ba7c7c1111ac5))))) (q (q (q (q (w 0x27164e28b1d066a 0x2c7609e821d02e1 0x27f27c8c1470019 0xb061d382c105d6) (w 0x3e4e2a884a709a9 0xd8c5578f1d14e1 0x1c0a0810c9f2b 0x132c26b4f9781b2)) (q (w 0x3d6e0438f5a9f33 0x58a7cdc6f10d11 0x18447c34f9d8246 0x63e0c78c669f0f) (w 0x2cea633c6f70e1d 0x1b6c16c4b3b8892 0x1ab42618de49f3f 0x41c55683849f43))) (q (q (w 0x1e4c3708688820f 0x3e9638c87929f47 0x2eaa7d3c3070f25 0x8bc4e2481d903a) (w 0x2eae37c8a56938b 0x3ea636784a50ccd 0x175a7d5c5df19a1 0x17342764fad8b4a)) (q (w 0x1b843464faf8b8e 0x3ece0c1800c9f63 0xa7a586cb0d0019 0x1ad459b4fb58616) (w 0x2cde60886c88d6b 0x15747b38a1d1ea1 0x2a562358a949823 0x27127a8c5530e25)))) (q (q (q (w 0x181427649c58772 0x34263098d089ecf 0x3ede113842f093d 0x296625984b114b1) (w 0x25aa7d8c4af1f61 0x25ae1d3836915ea 0xddc1bc841104a5 0x1bec2398abe95eb)) (q (w 0x110422b8a209f73 0xb62510c21b1b5a 0x1ccc1b48dad9f36 0xdea7ddcf6d075e) (w 0xb8c6014fbd8026 0x1b5478d84969f7f 0x36827e0c3b90696 0x36861dc8bc30ebe))) (q (q (w 0x12624eec9dd06ed 0x8545488f7f9efe 0x3e047bf849e9523 0x9147964f7f8446) (w 0x3e06123865c9e5b 0x1c143e24fc38c9a 0x1e7429a8bce9f8b 0x82c54b4bcf8ebe)) (q (w 0x3f1e1058da8952f 0x3f261d387ad1969 0xfda7e5cf4110ed 0x28144314fcd8dc2) (w 0x1acc3a44a0586f6 0x3f4625684d69f9f 0x2d1c16c4fd3809a 0x279e4f38dae9fab)))))) (q (q (q (q (q (w 0x3f5e3c28bdf092d 0x1c42651cca31b5d 0x2d1c4284fd98dde 0x86c7954fdb8936) (w 0x36bc62e870a9e57 0x19a262ecc6f0dda 0x1a2a7eec4a904ce 0x34ec2764fdf80aa)) (q (w 0x198c3b08851094a 0x341639f8d049a77 0x2d44402872b1a75 0x2afa69dc6cd0e7e) (w 0x4dc42e4fe18df6 0x4f45c14fe39e36 0x1d8c55e4b838436 0x11647f04fe5830a))) (q (q (w 0x3f527f0cb950882 0x34ea7f3c3af052e 0x37ac78d4d3b8d5e 0x3c3e2ae8f0e9fd3) (w 0x21427f5c2fd1f95 0x1bbc2764fed900a 0x37ec5a8870b0ec2 0x35e433182f105d2)) (q (w 0x1cfc36686510cca 0x1a6434b891b123a 0x29a248ec6910542 0x151c7ec4a69894a) (w 0x3e8603b8fa09fb3 0xb627f3cf6d1fcd 0xcf45764fef88d6 0x1c8c0c685b095db)))) (q (q (q (w 0x1bbc666418d8e4e 0x3fc6185870a999b 0x10dc22586f51afd 0x202e34a880a9fe7) (w 0x3fc27fac6f70e11 0x7fc4624ff1862e 0x1d842e5878a9fef 0x3ec61388fb09ff3)) (q (w 0xb624cec46b1339 0x3fee3958763084a 0x33aa657c69b195d 0x15240614ffd827a) (w 0x35fc37d84368a93 0x40067b6885c9fff 0x3e7a801c7b11ec5 0x18c0b34f9f8ec6))) (q (q (w 0x190c5908974a00b 0x1922803cc5b1f5e 0x3e7c3c450098452 0x1e227cfc4370f0e) (w 0x1b7621b82d90dba 0x2ad636d8f711569 0x14427b8c5d11f3d 0x12942e985550132)) (q (w 0x3d9c321500b8db2 0x403612083749ecf 0x662559c1051565 0x16bc2b9500f8b5a) (w 0xda4539840101ce 0x15ce0168c0c81cf 0x384a2d7c50f1ccd 0xd8c5b94c0d8c2a))))) (q (q (q (q (w 0x384e1d98f7896e7 0x2092733c6af1f51 0x1cec34e4f798d4a 0x29b634a8a6c8d3b) (w 0x332a774c2211dd1 0xf147aa4fa98466 0x3f3e39d8fce9eab 0x33327eec7431fb9)) (q (w 0x187c4034ccd8d4a 0x309e1708c26900f 0x17d26e0c5911b81 0x1a5c73c45f58ace) (w 0x35e1ae80d69cf3 0x29f235bc3c50d6d 0x2c0c74a7d845e 0x28861e88a20831f))) (q (q (w 0x3e7a5e1c3b91785 0x1cfc7b84f9f8e7e 0x3a963068ea49ee3 0x3d72808c5931dc5) (w 0xecc4eb4f5d86c6 0x33967878ce493af 0x29d2702c27f1c09 0x119405e50138d2a)) (q (w 0x405634a8fc2817b 0x274e3a0844913a5 0x3f8a06bc56901ad 0x164c6c44fe38776) (w 0x406639c8cf0a02f 0x2f4280dc46b1031 0x316a80ec4490ba2 0x1d8c4f2501f843a)))) (q (q (q (w 0x10dc4f2c7870f12 0x151c37b8710a043 0x1b046b98708a047 0x26aa812c80b0942) (w 0x1cbc1d749ab877a 0x269e35789a6a04f 0x2db67b68b6d1f11 0x266243dc87b0dd1)) (q (w 0x406c6d749998c26 0x26ca80dc75f1f72 0x61c0f049b3982e 0x40a61228378982f) (w 0x3de47ec830b0535 0xeec580502b8d4a 0x5dc6ba84d4a05b 0x3d9e6e58f669aeb))) (q (q (w 0x3d9c7d7860f1649 0x81c10688a2964b 0x1c81584ec9ecf 0x1ac1048166a05f) (w 0x40ce3708bd8a063 0x40d63a084351615 0x175c18685a50f41 0x1b343578f6f0e16)) (q (w 0x297437a8d371a26 0x152269bc75f16a2 0x85c32245498162 0x23c434988f28c8b) (w 0x27f46d74de79bce 0x3ec43cb4f6f814e 0x40de2f48a651d1e 0x157452e86f50e11)))))))))) (q (q (q (q (q (q (w 0x1b343af8d3716a2 0x40e630386429a6f 0x35e281dc7330751 0x40f63288caf05e2) (w 0x304281fc1910b61 0x12bc4175041843a 0xb62821c5e914ca 0x30063a08a5d1802)) (q (w 0x411639587250f0d 0x23aa823c5cb09d9 0x91c50250499cfa 0x412e1ac8378940b) (w 0x15f2826c11702c5 0x33c4495504f8242 0x40f44e550518fba 0x2482829c69b0d9a))) (q (q (w 0x1c42490c5df0bd2 0x103c1a78b950de2 0x3ce61a78f38881f 0x3bb646c8eed125d) (w 0x17a443f84230905 0xdea82aceed0f62 0x415282bc4850552 0x5a40b18069022e)) (q (w 0x241c2c78ee31dba 0x18d282ad05111d6 0x163c0b1811d1242 0x4166352840e9243) (w 0x14f479f89a31142 0x18d431d85df0bd2 0x3704337876d1f8e 0x2ad2490c9210b1e)))) (q (q (q (w 0x246c80086510d3e 0x44408e8a0511ae 0x23e41f1891d02c6 0x158482c48f98e8e) (w 0x268c5fc8daf1142 0x2252450c66f0eda 0x2364207c6a5081e 0x22842f486390a7a)) (q (w 0x3b82450c58f1f8e 0x228447c491d8b1e 0x41542c789210b66 0x22864759051123a) (w 0x100c7998feb1729 0x3f1c76e8891167a 0x241447488f707be 0x415448e88a111aa))) (q (q (w 0x2286828858f0e8e 0x117444a8f391181 0x126a47bc8d911d3 0x23e622190210676) (w 0x7d40f488f718d5 0x2cf247bc2010416 0xf7c46a88911e66 0x82c10088f7120a)) (q (w 0x1d1c450820d03ea 0xd4c1d748a1a0a2 0x241628f8e2891ef 0xddc78d829711ed) (w 0x23de2018441172a 0x120a450c8a11155 0x415c7b189218646 0x45c03489170f62))))) (q (q (q (q (w 0x23ac2c981690242 0x88480349a3a0a2 0x234c0b4806b111e 0x4744d188e711fe) (w 0x58c82885931142 0x218a447d0510b26 0x249c36088e78d32 0x17442258f9f0f12)) (q (w 0x7fc80088c105a6 0xf8c492891711b2 0x47445089a38e8e 0x23ec8288111111e) (w 0x2540ed80c2956b 0x51c2e8800d0c86 0x268c46c88c1029a 0x225477181ff0abe))) (q (q (w 0x7a44508925122e 0x594035805d111e 0x76e8288593156a 0x38a2447cc0f086d) (w 0xd644bb857f0a3a 0x76c47d49a38e3e 0x74c2a680c283b7 0x76c47541d3830e)) (q (w 0x2c40f241db920e 0x103a59ec611156b 0x47444a88d90abe 0x23ac0b4816300d6) (w 0x1564324440f8b26 0x190c30384ed0ab3 0x2fe622e8b3d1f5e 0x239c493873f20a5)))) (q (q (q (w 0x23042e88ecb0d82 0x23645fc889503fa 0x23ac47d8111023a 0x262433241fd83d2) (w 0x249c39f86510d3e 0xde411f824717f3 0x7f40b280691346 0x23ac4928edd081e)) (q (w 0x19bc2c9876d11f6 0x103e251865e83fb 0x2c40f2852b0191 0x414445081fc9347) (w 0x76e455890703b6 0xb620fecdc71255 0x7f40ed48a1861a 0x2444355874883fb))) (q (q (w 0x7f63ee81db03fa 0x3c6c3c282f50585 0x354c1d6872f091a 0x24465e182910772) (w 0x31ae1a58fc10e25 0x371e2f4895f2085 0x177c1a989dd1b0d 0x24bc3af8c8f1ac6)) (q (w 0x23640b181111b8e 0x249448b820d123a 0x30b24eec59311f6 0x30b624281690642) (w 0x30b24eec29113b9 0x104c68a4c2d9d46 0x76c4ee81fc9d47 0x23647c7892e93bb)))))) (q (q (q (q (q (w 0x83448e8dc702c6 0x27743948925122e 0x76c14881fd0b26 0x3e1c3b084ec923b) (w 0x174410b89f50f0e 0x174446049dd9182 0xc6c4ee84769e67 0x41143b190270d12)) (q (w 0x100c79982910f0e 0x3a8c0b18111185a 0x13b24eec5930522 0x3ccc4e34c2da072) (w 0x27764ee81e91d46 0x1e0c45c82f71ffd 0x27744c8875f1dbe 0x164c7718ea31e66))) (q (q (w 0x76c0fe891711f6 0x1b4c61649dd923a 0x35c610b8faf1ae2 0x3b8c75188d91182) (w 0x1a2444289170a62 0x24744ee8725139e 0x76c14881fd0b26 0x25410b81d2910b)) (q (w 0x247635681da83a7 0x277620384170ffd 0x1ffa442c91d1109 0x21b248ec40b083a) (w 0x244279cc37b0496 0x4446a988f70e52 0x2f0c0f483b902c6 0x23dc77088d291ef)))) (q (q (q (w 0x7a41dc8f7f0b26 0x3f846d048d39786 0x23fc6e389029223 0x234c148859311ee) (w 0x15d444286ad1222 0x197a0edc1fd03b6 0x76c48341fd802a 0x1a9c6e341db9156)) (q (w 0xd5c1bb48858522 0x1b8473f8bfe91a7 0x3b442c9812312de 0x3ec44d748f78246) (w 0x76c73488fa91ff 0xdec16e848483b7 0x10c442849038822 0x76e0ed88aa9223))) (q (q (w 0x354e2f4895f206d 0x4b41cc8047145d 0x1cac3a98fa29b43 0x39fe3a987949b8f) (w 0x236410b8f871ae1 0x223a6b8c92b1b32 0x30b436989f5143e 0x85c6b883e31f0e)) (q (w 0x23047998d9911b2 0x3d4483892b124a 0x112c800488f83b6 0x39fc51187870222) (w 0x35c61068480985b 0x30b43c3840311ae 0x30b62f485911cfe 0x1b5416c8f6d168d))))) (q (w 0x1ca460784370f12 0x22141f18c2d0e46 0x83446c86350b66 0x24ac48b88c11b32) (w 0x223c2c885e9120e 0x442c1db01ea 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8412530502476195242009),(15,3246874677494522519559),(19,887310291930628229),(20,66800826099900788803485832),(23,76471679358095995268432018),(32,140204712927439),(39,122060220211335),(41,113260906021007),(45,1148557009576493229),(71,468430992672219143),(72,468396903785209861),(73,68723839295520),(81,828761847977156741),(82,7932955736241568268447),(83,140204712566957),(89,68009715161149554038136982),(94,1148539963723473053),(96,53199119357155448965939336),(107,391843405895991315),(109,57429880105953286979477646),(115,619043772456578825932416442551),(118,563000535318634528),(121,1823973793681547270),(131,6789217066326187810969),(154,6789122482486937550995),(157,5866771764703707406471),(167,76473561164697139447988351),(175,3837386693622905561120),(191,10404369013426366930965),(197,8080475631340185878675),(198,9039904516195933970589),(199,68010157747890537482051728),(203,981889732597473426),(208,7637744768021773295756),(209,4021840617514677665836),(216,77077322904563873509220500),(233,557121078272726585324201902213),(237,9335092931777203462164),(245,3247018787184838909972),(254,3837377684772436910085),(258,711654512695975969),(289,1837529677708247086),(298,722988418703555085364703068164),(311,8523422683936004055175),(320,3837386686477556441095),(321,17531416839961858464342022),(323,30829748465705265861550086),(339,3579091737048439324687),(348,140204444541154),(352,5172482445883365844188034225176712),(360,220455974060076),(374,14966317178),(384,1148555359436914878),(386,30239925592079),(398,131401304367238),(402,3837377657284981891077),(405,9799082121),(406,222853690697250030531020988462),(409,139648580952161),(412,76471494859125663271723153),(417,1787959290313760772),(432,122060220457095),(447,4686022487208985485344),(449,16443154556),(450,846777897163456660),(455,76472970675218802156044448),(457,1071986469256954001),(484,16711688373),(498,8523726907),(507,9187550532977523703905),(508,15101280465),(510,1099002567986733211),(519,97926828766469738272686084),(529,1819489987478298665),(530,1044962122311065775),(532,37478951172067865758367772),(533,1071984270166999255),(535,106115557081245),(539,139100905914525),(550,864795044384989340),(551,9298023808193998979227),(555,106115691282591),(556,140200686117036),(563,860288146021327007),(604,37782953708079925550268453),(611,999917328669024391),(624,1148539963723669685),(625,108312969494662),(626,224306412503116),(638,140203236540631),(644,7564052382712339865754),(646,140204712960220),(653,99516339626118),(658,314470018906910242585411444806),(659,1035925232349929606),(660,8302025743298712887456),(663,9408965503956914069638),(671,1967616585244835444633674426081297),(676,7637672709877039988872),(678,123709689569425),(684,1013430876196044945),(693,1751949738842415122),(697,108313439338637),(700,4685941425714160394281),(718,441403896880578610),(719,544992186538844167),(720,1801492083522560018),(721,1148524020469325969),(723,9003029042996780351666),(727,130302598054029),(748,138553499295900),(750,1747456585514975276),(754,1148544913472413864),(758,572024229798355023),(762,409875950441062425),(768,1148548762098712766),(785,9371954918370892693659),(790,8228216230858358964254),(792,869299193969549462),(802,8302034753246813479069),(807,216060880781411),(811,1148545463832068262),(812,118203875909655),(816,118211594346631),(819,1062977070777794724),(822,30239925592105),(832,136904768413877),(833,562985691106377760),(834,8302025743298779676831),(846,16711999717),(858,136904567095465),(859,1031430429688012936),(863,16711614633),(878,9335043405927480148125),(883,1148557008100057269),(933,562985690770677785),(940,68726725025851),(951,38386863166017186210103340),(964,139104060407996),(966,436896997308620825),(978,213856219611140),(979,1148548761561579679),(980,216055242866692),(981,218254266122244),(982,869298094524981415),(983,213858904293420),(984,222652312633348),(985,3318039),(986,224851335888900),(987,7748447747163028619411),(988,1475820599486753849348),(989,3318025),(990,12684107808),(991,76473561164703735578198173),(992,127961124953726531000810619088274842501124),(993,140202632290476),(994,140203706032305),(995,869299194304913553),(996,3318031),(997,3350799),(999,69827176439887),(1000,140203236368577),(1001,1837515932202229766),(1002,3318037),(1003,3186967),(1004,122060219670551),(1005,212942311331914636988925394948),(1006,16980549752),(1007,3350807),(1009,1044962121573073032),(1010,3318043),(1012,3252517),(1014,127008023117960),(1016,3252519),(1018,3350823),(1019,216057927548972),(1020,14646976032994075500562),(1021,217707194990636),(1022,1786065),(1023,222105241501740),(1024,224854020571180),(1026,139103590383803),(1027,1148557007630278815),(1028,139648580722783),(1029,486445391383175204),(1030,1139548161054310573),(1031,213861052039244),(1032,1918587496001439842308),(1033,216060075294796),(1034,220458121805900),(1036,1139548157161939118),(1037,9408911461862038290630),(1038,140202632118431),(1039,1783495277937418316),(1040,1139511872942645421),(1042,127558852665510),(1043,3252549),(1044,122609975935006),(1045,3318085),(1047,8560329690577946796126),(1049,3252551),(1050,3318087),(1052,222657145061452),(1053,1824007332880343058),(1054,217709342736460),(1055,292766964148019217),(1056,1837518131762454546),(1057,14647264289761727758386),(1058,1004422578101125279),(1059,191870819483724),(1060,9408807852679108116639),(1061,3318097),(1062,4612122915974922108945),(1063,4612122919274195460125),(1064,12953534641),(1065,3318109),(1066,3542193746400837730332),(1067,1148557006153965749),(1068,37480131907819716311875612),(1069,9261364504478491115668),(1070,8523251547150365327510),(1071,70126220933327874010955926),(1073,3984965149811403989012),(1074,3837377668281373466665),(1075,127008693756039),(1076,1134992872366907445),(1078,18135842856281024290144260),(1079,119861197504711),(1080,40546078726349731936860903593536077972),(1083,18135842856281025699545094),(1085,1472738107891236910),(1086,125909181988997),(1087,8523595835),(1089,47832447205407),(1090,344406966077571099242886839558900053090329),(1091,1071984270032773325),(1103,7674633752568625479820),(1104,105015844151468),(1129,32989308690452),(1138,1144031963700273247),(1139,4464598510126361813012),(1140,76471679358084450596651024),(1147,70126220505434224914259993),(1148,76473561092631299206938781),(1151,4706090994732200541057700115832854),(1153,292763115857379348),(1154,4095636590559383044100),(1160,139101174472881),(1166,1819487788119474205),(1167,1044949476517675141),(1168,35737282355232),(1184,67704494910301063121977368),(1191,1044960471164190852),(1192,35738154688541),(1193,123159664599129),(1194,689131017068421254),(1195,828761848849604741),(1196,855785096552554646),(1197,8523849822),(1198,6383316631413488566420),(1199,8523595859),(1200,10268852361),(1201,1148536116574019782),(1202,69827377766431),(1203,7564052382712138514580),(1204,2028384578034299038793861311807492),(1205,631419546256333135841051639974),(1206,140203706269907),(1207,69826370789398),(1208,69825297047574),(1209,1013432525530955935),(1210,123710025072799),(1211,423386749323337750),(1212,3691421718),(1213,47832447229983),(1214,1148557009912430812),(1215,69827377725500),(1216,56826191963905616159858828),(1217,87421443301508),(1218,123709488226454),(1219,270245118056046617),(1220,15905816676),(1221,8301863596116719902856),(1222,7121271962204766388360),(1223,495453140528439366),(1224,1148557009576755388),(1225,192970331111500),(1226,455608181404255965171851526174),(1227,15101313244),(1228,9408979012007419617439),(1229,4464548966684452061216),(1230,140200551743647),(1231,70126220951332925597876358),(1232,140204511649982),(1233,512564606734553706001419346056),(1234,9408839377876499554457),(1235,1139544861513105604),(1236,127008023134358),(1237,139104932602039),(1238,1013428127752511638),(1239,4685968442364189663254),(1240,869299194305118377),(1241,9408979025752925774012),(1242,122060220391559),(1243,140202162249863),(1244,1148541614467235975),(1245,869283249036443676),(1246,16321605477540953281576964),(1247,2039992),(1248,212942311368808125136680042500),(1249,106115691282558),(1250,1013416031312748701),(1251,15101296800),(1252,30240126828564),(1253,139103590645948),(1254,139102986403940),(1255,16980549684),(1256,3320765255823988736044),(1257,1139511872942481555),(1258,118210855846020),(1259,77076068480927015890034836),(1260,1139548159443738805),(1261,9408708773486836048025),(1262,1819489987679600669),(1263,134704604430486),(1264,140202833862860),(1265,139102919237789),(1266,1139544860908814510),(1267,1148557009107083447),(1268,572025878662783005),(1269,86321931657268),(1270,84122639171612),(1271,127557107761288),(1272,105015844151461),(1273,139102986543292),(1274,139101979771037),(1275,8523224525001905586308),(1276,1139511323186667673),(1277,7010591510958125162646),(1278,140200551833772),(1279,88520954478656),(1280,8560158546095726952584),(1281,725163659088871452),(1282,76472675126447617643716628),(1283,1013428127349784711),(1284,1013428126947205270),(1285,8523620443),(1286,1139541563179573456),(1287,950360688727212182),(1288,1139534415682732237),(1289,1148541613997547673),(1290,32989040254996),(1291,1139548159779184797),(1292,1144045712428294318),(1293,1071984268623323333),(1294,1013424278723928224),(1295,139104060407987),(1296,1139516819939516569),(1297,572008835628851222),(1298,869294244422164616),(1299,118207768879236),(1300,84122774044702),(1301,824242854582861956),(1302,100615582834820),(1303,4464548966684451979286),(1304,8560158546095726968968),(1305,869295894495019144),(1306,9334921797191997825177),(1307,563017029805056029),(1308,563017029805056045),(1309,720660063086346385),(1310,828750302635278481),(1311,136901613223960),(1312,707149264137011332),(1313,86321931657350),(1314,828746453202690069),(1315,828750302903738501),(1316,6789226065828391362711),(1317,79169199677481),(1318,9003029041896664555698),(1319,127557107744904),(1320,711652310518341665),(1321,201766424133708),(1322,4095636601008770613294),(1323,140204713033950),(1324,31133160660864922755940356),(1325,2140029502323630850052),(1326,139100905971886),(1327,3579091737048506802245),(1328,32989040255012),(1329,554002134774620196),(1330,4685909892270431813702),(1331,1139531116677685405),(1332,9335151507164830122189),(1333,3691421734),(1334,463926291520200745),(1335,127556637565063),(1336,628947291516348159281778049172),(1337,9224471039422762541239),(1338,3837377660034230853670),(1339,100617327853740),(1340,9334881264245931221125),(1341,9335151503865624019122),(1342,1013416031379972253),(1343,8781695134059420057773),(1344,130857454665901),(1345,140204578291884),(1346,69827176357919),(1347,9408668240540568223894),(1348,30240126844950),(1349,130857454641328),(1350,9298230997419579539660),(1351,71939646538214769784389806),(1352,7121289990348245033117),(1353,9298230997419579277484),(1354,77077212197062438848536726),(1355,3579064689608527888401),(1356,201764276387884),(1357,563017029805252677),(1358,7010591510958058078358),(1359,292763116058705949),(1360,9002857885867559002276),(1361,130300517498972),(1362,4462585730052859261148631011664020),(1363,495453140528062502),(1364,127557309087877),(1365,106115557138606),(1366,103915996954781),(1367,9002839869819446468756),(1368,8523595827),(1369,66497856775238581711151237),(1370,67103020796430335752716433),(1371,30239120154649),(1372,31435871780665638412476448),(1373,1044960471835836614),(1374,9224227824150620070042),(1375,140204713033918),(1376,62870636653085369849487502),(1377,3247018808627060588566),(1378,396364600662450198),(1379,9408965508355497320607),(1380,3246865665346995552261),(1381,68725651243059),(1382,563000534983155732),(1383,7674624745369370738828),(1384,63475357754257671850197139),(1385,1148548761762881695),(1386,1824002384541089808),(1387,1013431975908450337),(1388,9187519004480523124904),(1389,1148524020133961878),(1390,292766963879641105),(1391,7084252354570109820981),(1392,553994437119369286),(1393,86867257516055),(1394,113260906135695),(1395,33249297426088779860983830),(1396,702645114888167556),(1397,123708347064456),(1398,7674633752569565028488),(1399,1144019871287582878),(1400,66497856833787026402869393),(1401,16712114228),(1402,722987208486467894123423760388),(1403,1013428127752904902),(1404,127008694296791),(1405,118210788761747),(1406,118210789040275),(1407,968374535333134468),(1408,1139516820946346144),(1409,9408965501208202059959),(1410,86867257270295),(1411,1148555359033942175),(1412,16712106168),(1413,73752887558569537844977832),(1414,7342632904285098229892),(1415,38387490413869084560539692),(1416,2398346975800010883113),(1417,8781695141208258961583),(1418,136905574113464),(1419,828754151395762311),(1420,69827377684511),(1421,869299194036609184),(1422,8301863596116719902868),(1423,1013430876196315289),(1424,139103322087584),(1425,869298094524858527),(1426,1148557008301555872),(1427,1013428127618302111),(1428,123709488226464),(1429,1013424279126278301),(1430,1013430327111319709),(1431,1071983720074371111),(1432,1040455769877504071),(1433,9002857885867424759941),(1434,828750302635278469),(1435,4021840609816753848364),(1436,16711999672),(1437,9334881263145278742681),(1438,68009715161141307633746065),(1439,71937838568131166416920721),(1440,869298094525046944),(1441,8523251547150365376687),(1442,9335065917328413089937),(1444,9408708773487305965734),(1445,846777897163235461),(1446,819750800968704151),(1447,105014636109975),(1448,139105000005820),(1449,1044962122310688903),(1450,9408911461310067622054),(1451,1022420481855627428),(1452,8707894630472018731177),(1453,1022418282630906004),(1454,1139534414541717664),(1455,130857253478576),(1456,1148541614467629206),(1457,127008962699430),(1458,106115557138609),(1459,6789226075723526119559),(1460,8523224525002509566087),(1461,106115154485408),(1462,549700692145356836058130727057),(1463,10133889062),(1464,1148518522441425049),(1465,1031424932129742981),(1466,140204511314031),(1467,1076461478293684399),(1468,140203236507838),(1469,828762948898250902),(1470,76473819184913246393303190),(1471,495453140528439334),(1472,1148541614467727510),(1473,7121271975400382390425),(1474,9408668240540769550486),(1475,544992186539229222),(1476,8781650092015765151889),(1477,999917328064241702),(1478,127008694124680),(1479,2040052),(1480,8301904129064263057567),(1481,1099005867797004493),(1482,139101174472878),(1483,1135011022027219100),(1484,140203706007731),(1485,1071984270167023814),(1486,8523849838),(1487,127008693616775),(1488,140202632208556),(1489,47832447107103),(1490,1148544913472061599),(1491,869295895300382880),(1492,9335115476717939490980),(1493,1148557008704356559),(1494,125355601207437),(1495,35737684934685),(1496,32946549349750620708782124),(1497,2109620692289712716710386317246500),(1498,1148547662855143593),(1499,77078356052838589796892830),(1500,824242854582960260),(1501,73751264213560905203613829),(1502,123709823836367),(1503,1148544913740587177),(1504,9408708773486836179104),(1505,1139516820879122592),(1506,16040059002),(1507,122060220588167),(1508,4624934140076169162931527503552660),(1509,1040453574142902404),(1510,31131795439656287464644612),(1511,140204712779966),(1512,76472970796818191319736488),(1513,752191854459879465),(1514,138003139313814),(1515,3246771088105553330181),(1516,495452590638030889),(1517,3579082731499056005151),(1518,9408654724793481027741),(1519,1139541010806202527),(1520,941305654743367712),(1521,140204510666847),(1522,572008833413799961),(1523,968373436358566035),(1524,25993897505195122300600324),(1525,69827377872990),(1526,9408974512256620175567),(1527,5838921747),(1528,3691192339),(1529,968380035039142047),(1530,4685909893919765954589),(1531,1148557007630352543),(1532,1139537710324613220),(1533,66498484090639526938181777),(1534,140204511314095),(1535,396364600662482969),(1536,1139531664151920812),(1537,37479061866046405432672284),(1538,67102393472023290447011975),(1539,7674633752569565028492),(1540,140204511191199),(1541,1026918033095172228),(1542,1148538315932745878),(1544,123706400833689),(1545,35737282273297),(1546,3837386691973973729321),(1547,67103463518288104782012566),(1548,140202162667727),(1549,1004420928229703839),(1550,1139536614907093149),(1551,8254840870),(1552,122060220809239),(1553,247725470047715335),(1554,7674638256169058181253),(1555,4575283464424686755886),(1556,7674638256169192398983),(1557,1468220762757849127),(1559,56628540227631),(1560,463901001544548359),(1561,14646962519995230396420),(1562,968383331761438748),(1563,30239925461017),(1564,1139516820879220884),(1565,2089231806845254059076751080964100),(1566,68725651284027),(1567,468430992672694351),(1568,7674638256168252850309),(1569,968387732626989206),(1570,68725651243067),(1571,53330676359185),(1572,968361341193601156),(1573,118208171532420),(1574,118209782145156),(1575,69827176046639),(1576,69825296998447),(1577,140202431144134),(1578,722988418740655753939327975428),(1579,563017030878896181),(1580,981886983952621719),(1581,123708950970527),(1582,1148557008771539137),(1583,9408708775685859303581),(1584,549707643026093256057979797638),(1585,222656205463556),(1586,4575283472122610548780),(1587,1062963875161702575),(1588,7932969247039242313876),(1589,76473118316730334515224745),(1590,69822679752751),(1591,140203236270257),(1592,1013428127752511641),(1593,167679415926828),(1594,2361444477154332344336),(1595,1044961021591658672),(1596,178126320082948),(1597,405368501919383568),(1598,342311506039324676),(1599,127008492937426),(1600,553994437119369238),(1601,342311506240749574),(1602,999917328870596761),(1603,9002880406064719110292),(1604,1148557006153908405),(1605,6789217058628868120709),(1606,6789122481387425898629),(1607,1148557008100057247),(1608,12885393440),(1609,7932991765588678590617),(1610,16711983288),(1611,6789122482486937452679),(1612,1148524020201070752),(1613,828750302635262087),(1614,468430990793433129),(1615,62870636653085369849487496),(1616,9003056068993060610221),(1617,9408979022453518377148),(1618,30239858483222),(1619,1148545463832150192),(1620,486445941273698372),(1621,3579064714900986667039),(1622,1148557009039663285),(1623,1099008066954502308),(1624,1139516820879220900),(1625,130857722839121),(1626,69520245219352135872135336),(1627,423355959239417875),(1628,129757943177392),(1629,4612122917624928198688),(1630,15101313184),(1631,855785096552554662),(1632,869298094323605664),(1633,3579082729849251667993),(1634,3246865665347264126998),(1635,3579064696205866115094),(1636,140202632265903),(1637,1013431976714305681),(1638,15503999183),(1639,1148545463832297679),(1640,140204511650014),(1641,614076294640315697284754096276),(1642,140202833731774),(1643,7121271962204766388372),(1644,1139540462862344349),(1645,828755250437603476),(1646,8449478083853298245780),(1647,1044962122244219013),(1648,1148548761964232863),(1649,140201625632927),(1650,1139538264174674096),(1651,140204712517791),(1652,1013431975841890449),(1653,716156463458975889),(1654,9187325324955051303060),(1655,30240126787609),(1656,16712106215),(1657,3579091739248066830367),(1658,35736879628305),(1659,1121523315238346888),(1660,136904768495769),(1661,8302034753246813757597),(1662,1148541613997547665),(1663,122060220809351),(1664,53330676416543),(1665,16980582632),(1666,1139538264443338916),(1667,118211594215559),(1668,1148541614802854045),(1669,123709689569486),(1670,292763116192899092),(1671,58337607600936672474431647),(1672,3579091739248066551833),(1673,139105000005852),(1674,35738154672153),(1675,123709487833223),(1676,1031448024155627655),(1677,140202833797280),(1678,35738154688537),(1679,1148541614803312848),(1680,1071986467646464175),(1681,1013428127551135879),(1682,125909182128261),(1683,720660063086346249),(1684,9408911464059450671280),(1685,1071984270166909094),(1686,1121530463137497257),(1687,127008022667411),(1688,62871706577752443885592712),(1689,7563957791726800871560),(1690,4464575992129231691817),(1691,1148557008771522741),(1692,140203303493808),(1693,139103590424764),(1694,270246217769000985),(1695,53330676514845),(1696,7933032305682778628231),(1697,720660063086346375),(1698,3579082729849721454623),(1699,122060489285782),(1700,127558449922184),(1701,828750302635278471),(1702,828762947488784519),(1703,1648386740299874343),(1704,9408708772936409096342),(1705,70126220505421030842097719),(1706,64986552030352146263359623),(1707,2398315442904628437009),(1708,9371954918370355814558),(1709,4612122919274195181597),(1710,98410317651988),(1711,35737684926493),(1712,8449437548707872800916),(1713,9408663734191356371094),(1714,68723839246368),(1715,1067480670338154694),(1716,3468384250457051414550),(1717,9408654726441876037777),(1718,99516071190662),(1719,8301958157414907936913),(1720,53330676514841),(1721,8818588628804915822788),(1722,564567458740404462171104419976),(1723,1837528577726980174),(1724,604186074354943536044875022504),(1725,727940178971584252433408524294),(1726,711647912471830561),(1727,1148557009173799084),(1728,423386749323370518),(1729,423386749323370521),(1730,9335178535359059845294),(1731,4464548966684787662880),(1732,3247018799279601066009),(1733,62266801009150399167463567),(1734,999917328065290393),(1735,1139540463332106397),(1736,16617114660564635238629881849370001412),(1737,563000534513369133),(1738,3247018815224130453511),(1739,572010484896292886),(1740,572023678968258585),(1741,68723839066141),(1742,9408852905718818726041),(1743,70124486754712069675851909),(1744,36573585135079029607907335),(1745,1067443828376248418),(1746,140203236565207),(1747,1044958821762605192),(1748,3246811622151467204625),(1749,3837107435809445978129),(1750,8560329705972452130982),(1751,140204712976574),(1752,130857387729111),(1753,3320801288470640820242),(1754,16711590041),(1755,140200484135007),(1756,77077802650529023699435670),(1757,572025879535558743),(1758,8154005869467156537376),(1759,3246757575107312492552),(1760,436899747228540953),(1761,70124486732196270763475077),(1762,855786745887121574),(1763,1130531065322324095),(1764,1148557006153957565),(1765,123709823770784),(1766,53330676514847),(1767,38387859321730061237231641),(1768,38386973837479377350811680),(1769,9372008966515296960686),(1770,139102986404013),(1771,1139538264174731440),(1772,123709957546129),(1773,139101979811997),(1774,130857723297841),(1775,1013406683718885509),(1776,544996034964398118),(1777,544994935452770340),(1778,1044960471164297352),(1779,1035953269896061033),(1780,454893802491289620),(1781,9334921796642577686697),(1782,56628540252201),(1783,178128199131140),(1784,178128199131145),(1785,218258158952452),(1786,405366852517666820),(1787,454892702778163205),(1788,3837386660635610390535),(1789,139101979844796),(1790,123709823385745),(1791,136904768397465),(1792,396364600662237203),(1793,33539064520742),(1794,468430989786751023),(1795,9408979022453182972082),(1796,139102986346669),(1797,1148541614467260561),(1798,26599172247387013847777286),(1799,3468384250458863247379),(1800,98966516703367),(1801,1040432131384615062),(1802,47832447107091),(1803,7932928713543084351635),(1804,572005537026596895),(1805,4464548966684452077590),(1806,77077544414117043620905126),(1807,76473782561670216627486877),(1808,9408852905719624155286),(1809,1013431975707672733),(1810,69826371084375),(1811,4685968439065587212313),(1812,3763487110841554223108),(1813,38386900045993434027507756),(1814,3247018805876670799880),(1815,436900846807654432),(1816,8265145769249180598430),(1817,129757941997617),(1818,9371954918371362455710),(1819,8412679160296561352741),(1820,1639378441399214124),(1821,1071984268623061157),(1822,30224768984008543076139012),(1823,69826371133527),(1824,139104194724045),(1825,4686017983609291030598),(1826,7121298999746992775313),(1827,4058752127205888016406),(1828,122060220588179),(1829,76473561164705936614850716),(1830,454892702778335252),(1831,92918531563654),(1832,8560118009301034123397),(1833,85765463941141),(1834,824258249356419222),(1835,7933050317332106633369),(1836,247606143699950350403966746630),(1837,869294244623491205),(1838,9371756706103030153236),(1839,1031427681043259561),(1840,1648378493358686257),(1841,9408668240540165546134),(1842,9408965508355497320620),(1843,15369609380),(1844,47832447229977),(1845,140203236565158),(1846,3763541157889266212870),(1847,7932928714643804045465),(1848,828750302635253896),(1849,463901000940642329),(1850,314470321470438058718078009375),(1851,3246766582306701451272),(1852,4464575966839121977352),(1853,2804215876716876439558),(1854,454896551270359060),(1856,3468384250457051414553),(1857,69827377856604),(1858,549493036447842323),(1859,3468384250458863493139),(1860,7932928714642595979400),(1861,5792966772360890876038),(1862,35737349382169),(1863,69825297047590),(1864,468429893160902701),(1865,1842007985816510510),(1866,1103486374659940518),(1867,1044949476048052369),(1868,53330676416537),(1869,7932955736791659626649),(1870,69827377856572),(1871,69827176439895),(1872,2576175538225075449395465706487852),(1873,35737684910105),(1874,8523409190179820527769),(1875,454896551270432809),(1876,2089231806845364757556692634509333),(1877,17531453733450004876681220),(1878,3320801288466613714948),(1879,68723436593188),(1880,3959873574),(1881,164713781448921217495415998474877667442694),(1882,4464575992130506661895),(1883,1842033274382549031),(1884,143617668984422448746939432964),(1885,9335178530961617551548),(1886,1842020078028251140),(1887,68726724976693),(1888,855784546662424726),(1889,563003284097769497),(1890,869295344739156127),(1891,30829748429675369062522886),(1892,4462635249165255850931743397904516),(1893,1139540463197888669),(1894,134705074331798),(1895,752161617890566214),(1897,554003234286264358),(1898,33551012273072582468943916),(1899,436897548205482015),(1900,14647106637931078631428),(1901,9335115478367811158180),(1902,3247018792682128572423),(1903,1148557008301383839),(1905,3247018805876670799892),(1906,1012666085222314956790849224708),(1907,4686035993059998187599),(1908,1148541614802854033),(1909,1148544913673478303),(1910,1139537711599697950),(1911,563017030409134125),(1912,1013431426824650909),(1913,123709890871453),(1914,31435318328795581733175303),(1915,76472970796820940098805928),(1916,1139534415682609309),(1917,626471413061253009550160543838),(1918,499956188252135446),(1919,3726535066004918345748),(1920,37479061866046405634015260),(1921,454899300049461268),(1922,855784546662293654),(1923,7010591510957521100935),(1924,9408663735841026416790),(1925,127008694124740),(1926,5608458752490387791896),(1927,139103590686896),(1928,6752323575429251383431),(1929,9335065917328211706009),(1930,441397847553171511),(1931,9408708772937214402710),(1932,8560329705973257527431),(1933,106115691372716),(1934,7121271975400583823510),(1935,468400752277233669),(1936,824258248752439446),(1937,140203236311206),(1938,1013398437112299536),(1939,292763115857453076),(1940,1837538473264382023),(1941,7121289990349184557209),(1942,17531453764973553806098438),(1943,140203236565190),(1944,139103321694361),(1945,139103322218524),(1946,7121267459154894831764),(1947,139103590449316),(1948,30527590793274302167826436),(1949,7121289988698641997972),(1950,129757473013929),(1952,238715522013962260),(1953,1148555358832697527),(1954,1099008066954502340),(1955,797227850733527078),(1956,54709649410832983379918876),(1957,123709689569484),(1958,123706870669423),(1959,1148544911861424294),(1960,129757943013552),(1961,9003056068993060544676),(1962,1148557006153883817),(1963,1139516820744904864),(1964,140202632143007),(1965,101166412513425),(1966,77078356052838589461323934),(1967,727940178971584252433408524311),(1968,67623992074276),(1969,1819489987679658030),(1970,563000534983155748),(1971,702645111263600673),(1972,468430992873914404),(1973,3246771085906328821767),(1974,105015642783903),(1975,1148557008704037045),(1976,1139536614907035805),(1977,11878801440),(1978,130856984641705),(1979,454899300049502253),(1980,15503843494),(1981,941305654743334944),(1982,8523251547150365376681),(1984,3984965149814423986217),(1985,100615985488004),(1986,110621398517228526578966588),(1987,1013430876330262687),(1988,549700692219197856098387468438),(1989,572024227247915055),(1990,869299194305134752),(1992,824246153117745284),(1993,1013422629388877957),(1994,76775792385399871753076884),(1995,824244503850426503),(1996,574473699359187614263772512390),(1997,1044962122311000230),(1998,3247018800379179769876),(2000,1040456869590769799),(2002,8523726899),(2003,69827176030247),(2004,1013431976714248337),(2005,140204511649887),(2006,1008928926910218396),(2007,139103322218702),(2009,716158662817661060),(2010,1035927981732978822),(2011,7121271971552024567961),(2012,1148557008703971487),(2013,70126220757663846895968406),(2014,270245116042616837),(2015,37479061866046405432614940),(2016,9335119960524209971369),(2017,3984965150914136940585),(2018,140203370487985),(2019,3579064689608527872017),(2020,569510755752680858218204119208),(2021,18135842856279375626797062),(2022,9187523510829667180641),(2023,2040037),(2024,70126110189806989656260740),(2025,574473094674898859266168381572),(2026,619027450555899340452879655069),(2027,626473226745008739487162171551),(2028,127558852665520),(2029,619028357324096065914090545309),(2030,1044961022799421573),(2031,8560329705973257265287),(2032,1148557008704118973),(2033,8523265057398753271955),(2034,76471568700152851494854813),(2035,5071174386037333283627667467509910),(2036,9334921801040758481065),(2038,1139536612759666865),(2039,1148522920018280607),(2040,129757942767783),(2041,1148557005885464733),(2042,1062977069368598703),(2043,8264843959344669401113),(2044,9335151509363181977757),(2045,9335183032362355581100),(2046,824246153252077713),(2048,8523224525002106986646),(2049,19647295310230786880356356),(2050,3246811622151467220999),(2052,1013430876397346969),(2053,1139536613564719249),(2054,270245118056177705),(2055,1004404982089474194),(2056,4464503914741501206548),(2057,3800484171886811750438),(2058,486445391383273513),(2059,4464503908144431472665),(2060,16980582631),(2061,1148557008704020639),(2062,76472970819333990231900317),(2063,123708950962329),(2064,1139544860908699805),(2065,127557241798831),(2066,4706088545150464472125831502962724),(2067,1130507972356915350),(2068,238718270792957957),(2069,1040445325591249030),(2070,1139516820879048857),(2071,8523377658934980837509),(2072,3246919713490326437905),(2073,1076416942568824873),(2074,9335079424828760301736),(2077,1022421581367271574),(2078,604186074354952544894001250472),(2079,75566055071195379099197599),(2080,123706400825497),(2082,139103456428220),(2083,1139532215585702045),(2084,756660266762412052),(2085,29139474219027),(2086,3247018787734326247443),(2087,3468384250458863247367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728370,get4 s2728370 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728370 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x143c447cdcb09d9 0x3be40db81bd0b5a 0x110c799822f1d96 0x2a445824b479182) (w 0x2412548c3b91446 0x1c6c3c88e431dea 0x91c34c865d0e2a 0x17a43b686c11312)) (q (w 0x7a410588e8920b 0x16cc6e0863511b2 0x2a44475890519b2 0x110c5a389250bd2) (w 0x19bc2c989071182 0x3bc07b80f501d6 0x2216495888503b6 0x23ea474c1212009))) (q (q (w 0x1a9447b4885910a 0x22147348901120b 0x91c1208d90910b 0x221680c88849203) (w 0x27d2480c3551201 0x13b44838a919fe6 0x1042ef86051b06 0x2304492875f19a2)) (q (w 0x76c07a8885125e 0xfa401c87c0968f 0x245c240848302ce 0x7140e485f505b6) (w 0x27f422f811d03ea 0x177c6c189071dda 0x24bc3af8daf19a2 0x3dc07a8885168e)))) (q (q (q (w 0x24aa01cc1db01de 0xe680c80390b26 0x18920e2c62114ad 0x23ea0edc4e709d2) (w 0x159c2be40398072 0x3ea442c5f307d3 0x3a1a3e6c7a50f9a 0x15a42be4b478ad2)) (q (w 0x29aa4dec7cd137a 0x16f44e84c0f84e6 0xe601c88aa985b 0x257c3cb8b310af5) (w 0x360e05680c29663 0x13fe27f852d09d9 0x90a611c12d1845 0xcbc78f42439002))) (q (q (w 0x3c407c87b09b23 0x1cfc657491d923a 0x37a411f8bf89b83 0x223a5fcc76d1392) (w 0x100c2098b5d1e66 0x2d761aa8ea6911f 0x125c38986d51e35 0x39fe07c8df69bd3)) (q (w 0x3a1e1bd83591905 0x1c3a651cfe11945 0x9e41cc4ed18a56 0x34a43124ee186aa) (w 0x3bb61238de29a53 0x3be61e880891465 0x3cfe1a583d1092d 0x40f27bfc21b2059))))) (q (q (q (q (w 0x3e7e3668f8f8d36 0x792770c1231dc1 0x2bc4d181dd0c46 0xd2c1e284968c47) (w 0x3e8e0918a969347 0x1cbc1e28257070d 0xf144d18fd708ae 0x37227d8c43d0696)) (q (w 0x1c3a6e4c44108b2 0x11d27ebc6d505d6 0x71223ac2d305aa 0x1cac5a841c58de6) (w 0x3fae29a870e9fc3 0x10c45ca885118cd 0x319e3028cd08863 0x7aa7ffc6211eb1))) (q (q (w 0x15cc06250058b26 0x27965ca89e48ae7 0xd2c35e85471bd1 0x401e2328ce29bd3) (w 0x1d3281bc54709b5 0x1bf43875039877a 0x410e4bd88d8a07b 0x2eaa828c2352059)) (q (w 0x38246004bab8c1e 0x1bbc3788faf1803 0x414e2a584309c13 0x27f282ac6d309d9) (w 0x8d460850579502 0x338c7ff8fee9823 0x1f347808f1e9fdf 0x24844ee84809e03)))) (q (q (q (w 0x3ffe0fd8d449e3f 0x416640582a31bc1 0x12da82dc6a50849 0x19dc183851f10f6) (w 0x1e5c55883951c86 0x17a46cb812d12be 0x20fe20b883e825b 0x3cb243dc6a51fb1)) (q (w 0x2d1c1ba8c2310fe 0x10f46bc4d9786aa 0x344c4e5872b0882 0xc840644fd98d9a) (w 0x417e190870ea0bb 0x2e0a830c33d05b1 0x2d1c3e64b838776 0x419614c83a6a0c7))) (q (q (w 0x1712723c2791c8d 0x3a1c43245c5908e 0x3af2423c2471d4e 0x1a45eb4e8780d2) (w 0x3af60348ac897af 0x419e20b83290909 0x15ec2be80451cd9 0x17842db8d86808b)) (q (w 0xcf619e86229cdb 0x67e0cf819d1429 0x1212311c1271db1 0x1cac3474e339c66) (w 0x3dc07787b49db3 0x2b2412781fca0d3 0x41ae56487b083fb 0x3fa621e8fe91345)))))) (q (q (q (q (q (w 0x163c454812d116d 0xd640908e3c825b 0xddc0b1890306f6 0x5a271ec41301ea) (w 0x104c07a8e3d1f7a 0x3ef682687b09c7b 0x2772015c02b04d1 0x5341d7506d81e6)) (q (w 0x3e762c98f9ca0df 0x17ee2fd812b12e1 0x1602826c0ef2099 0x383a838c1210966) (w 0x8b46654e0f8ad2 0x164c0ff8e3c9997 0x41ce2c98bfe9c7b 0x2af283ac32108fd))) (q (q (w 0xa648374abd88aa 0xa441d98cbe8533 0x33e06787cc997f 0x1f36726891d1d4d) (w 0x3a7a639cc730661 0x17a42c881231902 0x81c107888a9903 0x41be0a289a89d3f)) (q (w 0x1a1a83bc60b0b09 0x1d943b38425151e 0x1bb4637879d0e56 0x1ab43454a8f88be) (w 0xe7c3cf5079897e 0x41f6305875120f7 0x16125cdc6ef1735 0x2aa4006507f8e4e)))) (q (q (q (w 0x420e3548686a103 0x139c2a986fd1c75 0x9cc75c4e3b85a6 0x42163608c569d73) (w 0x15ea0bcc17907d9 0x30fe61f85170e36 0x3bc07b8eb91865 0x16414d4c3386aa)) (q (w 0x2e42843c6890d0e 0x2d965d38b2316ca 0x27ea5c8c5c7132d 0x80c6ab4ba78772) (w 0x8240f9888ca113 0x235c0f88892a117 0x1641d74893a116 0x42363018b9091af))) (q (q (w 0x423e36a84410f11 0x2302848d08d1245 0x23ec45588d9202e 0x2764848892b202f) (w 0x8d411187610b8e 0x18147a150919356 0x42442e389c69e87 0x12641778f1aa123)) (q (w 0xbbe22183bb146a 0x379c47580eb10c5 0x16b401c8bc3036e 0xbbc5c88923124e) (w 0x1b0447d873f0fba 0x110c765822f0f0e 0x171c4ec908d2122 0x3b2c46042ef8ec2))))) (q (q (q (q (w 0x28146f180f50d82 0xe447d8929048e 0x4246455869913b2 0xc841928bcd14e9) (w 0x24a422e84030936 0x405c1bd83791e82 0xdbc12380f50072 0x424e45588eb0d32)) (q (w 0xe3e5e183b1071d 0x3cca84ac9ab1255 0x425484885d12126 0xe3c47d88eb124e) (w 0x1b3482950919786 0x42447d7905396a2 0x3c3a848d0911a26 0x4246848876310a2))) (q (q (w 0x1b0476590931181 0x24a484a82471bc6 0xe45e188eb124e 0x4246848838f11f6) (w 0x3ac80290391255 0x22ac3b683831872 0x8bc460822311b2 0x164c6625005a122)) (q (w 0x401447d89ab1256 0x47411788c103d2 0x22ac848822311b2 0x3c6c7f684969357) (w 0xec4658843d04ca 0x248c724802ea00b 0xe3c80e8ef70c7a 0xe3e4d583b1200a)))) (q (q (q (w 0x3ebc77bc4bb0b09 0x3c6c36a87890c7a 0x9c45808e950912 0x1a640358247055e) (w 0x22ac44a88eb124e 0x1c9c3ee89cf1246 0x58274acb451356 0x29f4802c8c101ea)) (q (w 0x7c45a2889500d6 0x2254088815111b2 0x203478d41f1968a 0xeac1d6872f0912) (w 0x7c415782711602 0x1ac123892b0d32 0x23ac49388fb0e9a 0x26ac49188ab112a))) (q (q (w 0x7c674a8b45071e 0x13b4590848f13e5 0x1ac0b0448f977a 0x4440f48237112a) (w 0x18242a289850c8e 0x123c7998faf01ea 0x248c45588eb11f6 0xbbc4d5838f03e2)) (q (w 0x2ea4220802a83e3 0x129436c85110f12 0x2ef4276402b8aa2 0x414a015c02b091f) (w 0x182425d85850e5a 0x248c177802b1f5e 0xae0f889ab071e 0xbbc6fd8de909d9))))))) (q (q (q (q (q (q (w 0x2f1c72741f18772 0x39242a284bb09aa 0x3f043c442ef8c12 0x7c60f882ef1f5e) (w 0x2e541448d5d074d 0x3d40f884030912 0x2f0c4e288c111f6 0x52c78e41f18772)) (q (w 0x7c41b18deb005e 0xee449188ab138a 0x2e52015c9ab0056 0xbe1dc848913f6) (w 0x3bda0f8ced30f25 0x392484042ef8c12 0x18242a284bb178e 0x1b660358e76871f))) (q (q (w 0x1a3a015d0510055 0x1612406c5850e62 0x182467449ab8e62 0x423459084ec93f7) (w 0x13b25a2c2351652 0x1abc2564ba9a11a 0x13c26a8ce989b6 0x341fc84ed0c12)) (q (w 0x2362027d08d10de 0x23ec4838d5d99de 0x13546fd843d1156 0x15445a2802b0096) (w 0x37a62608b210446 0x277e5ea89df0f05 0x17342608de90da6 0x552027c04f001a)))) (q (q (q (w 0x37ae0278de9800e 0x162c2c485ab0c4d 0x1be426286868b57 0x59c00881629c9f) (w 0x3a56126865c9cef 0x3b60768c3d0ff5 0x30f62b083470195 0x32277bc5951255)) (q (w 0x110422b4fc1846e 0x3cbc02c8e6aa03b 0x41461dd8a7ca073 0x161a806c41f2019) (w 0x414e396875305da 0x13924ded0631379 0xfc33e50638b6a 0x167e2cf8167007a))) (q (q (w 0x120a193c32718f5 0xf452d467d994a 0xe6c73b816706b6 0x19f65f8867d072e) (w 0x3c12652c6071721 0x27b41c44f05827a 0x42461b784030836 0x245c849c4131b99)) (q (w 0x425e1e189bea12b 0x127484cc36910a1 0x89444a509b996a 0x2b9c5f18580a13b) (w 0x2f8e1048adc95cf 0xdd2762c2231d89 0x341c840509f882a 0x3702840c4bf1a5e))))) (q (q (q (q (w 0x13ec42a4dc18d9a 0x264e4c985fea143 0x1202851c60b14ad 0x1d7c5a850a58836) (w 0x264e3718992a14f 0x79429985391b71 0x318429981de8a73 0x13442c44c618b16)) (q (w 0xf561ea89be89a3 0x30ae33d8c2b0cf1 0x2c9a1e9c3d30d7d 0x8246d446bf8446) (w 0x159c2f9904e9b53 0x3d407785c30f62 0xeba2e1c85301ee 0x1a12429c15108ba))) (q (q (w 0x5445b6504f8abe 0x282609f8a08a153 0x42ae1b187411c0d 0x42b624c89f1093d) (w 0x33fa857c0970365 0x180c67f50b18c12 0xb4c231845099ff 0x1545a4445187de)) (q (w 0x42ce1b183b115b6 0x2dfa788c1411e21 0x1f9c12882a50dd6 0x20043d787551102) (w 0x1bae1f580030852 0x10a437587710cb9 0x12041f58e9102be 0x58c07780d30e42)))) (q (q (q (w 0x360a069c64d02ce 0x12f455d46eb80e2 0x2b2c75347718d52 0x2b761078adca16b) (w 0x42de19781f70909 0x42e632686951571 0x374a85dc4c51735 0x42f616982e905ea)) (q (w 0x3c7285fc6171a8d 0x3f7c4cf4a7794ee 0x2bde2628af69fbf 0x430617382e10909) (w 0x28ca861c6510d15 0x3840d94a338772 0x10841bd50c581b2 0x16a40cc50c781ea))) (q (q (w 0x3d946bb87768333 0x3dc2bf8ee50a3a 0x1c6438f835912ee 0x35de2c9837506f6) (w 0x1e92772c355213d 0x128c41187af06be 0x6d422781bc86bf 0x106c1018484836b)) (q (w 0x208e1dd8d54889f 0xb0a6aac6031a8d 0x12fc78550c98696 0x432e35c8d029e17) (w 0x33d206ec0dd0019 0x41f45c050cd83ee 0x41f63a487230e4e 0x1c4a867c6d71ea1)))))) (q (q (q (q (q (w 0x5ba868c6cf0d62 0x8cc6fe50d3820a 0x312e6258bcaa1ab 0xae667887250571) (w 0x435e384833b0df9 0x125a59fc297167d 0x2f047db5099a132 0x435c3894bc1844e)) (q (w 0xfdc392874e9f6f 0x435e2f4895a87ef 0x3fb263bc55318ed 0x3a27f6c33b172a) (w 0x1b3c7a250d986da 0x43760a8858ca1b7 0x437e0a8821503c1 0x5a24b1c96d12c5))) (q (q (w 0x5e03280bf002e 0x34ea05fc08f1861 0x17c43cb4c31972a 0x17c40f78634a1c3) (w 0x17c40fa8638a1c7 0x1cd41d1858ca1cb 0x33f62af8cfc8747 0x2f92873c4e309b1)) (q (w 0x139c6ac50e98be2 0x129c04d85109ab3 0x39161a78e448137 0x1c8c39484571fa9) (w 0x10dc66c89e50daa 0x1bcc30d8a5699b3 0x42ee34d90ba9fab 0x42a2875c06f1b05)))) (q (q (q (w 0x27b40b650a98426 0xdac0a583aaa1db 0x43c62f88d10a1df 0x19f46b882df0905) (w 0x295a87ac20d21e7 0x1d7c3cf8d850636 0xc6618c80ba9b0b 0x439a6a1c1431a85)) (q (w 0x2632873cd2f097e 0x145461f498d827e 0x17a46e88638987f 0xfbc17588a09ba3) (w 0x3dc00989c89143 0x15543754ac99592 0xebc02981dc8dd7 0x230a87bc369030a))) (q (q (w 0x23f647e88ad01ea 0x1cd42578ecf0149 0x3b3e0a885870b16 0x3d7a00ac0150945) (w 0x1c6e2c0857b0e36 0x44e08981190f55 0x169a7afc4c31e31 0x15c452645a78ae2)) (q (w 0xe241d087b6949b 0xc6c1d747b786c6 0x13b2589c2971626 0x1a2c298c5311726) (w 0x2e4e2b887430ca2 0xd8c1f7839d0711 0x141c66684ec873b 0xdf487cc6690cca))))) (q (q (q (q (w 0x1d0c32880e712b2 0x15c4072856f0e5a 0xe745c9868881cb 0x1d0c32880df01ca) (w 0x1a2c298868881bf 0xd8c06f87370ed2 0x43e2072c7430ca2 0x1edc06c89590702)) (q (w 0xfd43b483fb01ca 0x194406f873707fa 0x230206fc74306c6 0xb62072c9170836) (w 0x1d0c32882971942 0xe047a940e781be 0x36458983ab05b2 0x39c06f874306c6))) (q (q (w 0xbdc1c6437d8ca2 0x36b43a182650cca 0x194406f80e706fa 0x19447af40df86c6) (w 0x19447ee80df001a 0x39e3a18ca081bf 0x29ea1bec4c91e31 0x12ac33543818ada)) (q (w 0x37a1cec74304ce 0x1d9c70e40df8d3e 0xff60f988b887f7 0x2da2255c14116d1) (w 0x2a1c53844c982a6 0x2372298c363155e 0x29522b8c89903ee 0x1e4c18185230b32)))) (q (q (q (w 0x315c27d847f0f2a 0x19ae20a897f0eaa 0x113a3dbc36913e1 0xf4561444f865e) (w 0x105c33e4a71807e 0x13b253dc1ff0902 0x112410b8f8713ea 0x29ec65288c11e66)) (q (w 0x48c2c98d9911b2 0x3602561c1590072 0x48c2c986430bbe 0x3de425e8fd28c87) (w 0x40ac3528d3b205e 0x17347d785c70a96 0x10f41c88f570c86 0x2362321c1590072))) (q (q (w 0x24bc32182231c32 0xe41c185931946 0x1e0a321c76d02b2 0x1e6c7d7860520aa) (w 0x2b0c497875f1756 0x38241c18643122e 0x190e3b681590072 0x36fa4fdc23713f5)) (q (w 0x13ec5294ac381ea 0x1d544bf87771f0a 0x148c3aa87790b32 0x3b6a529cb9d12b6) (w 0x263a589c6cd0d5e 0x12025b4cb871a9e 0x35542a64b9382b6 0x39846368a989757)))))))) (q (q (q (q (q (q (q (w 0x11fc17087769533 0x116c5d34ca18832 0x353e1dd8f2a974f 0x29a2559c2251565) (w 0x88459e4a698e7e 0x36b63b28f42967b 0x33fa5cdc69b1735 0x8848274cff8ada)) (q (w 0x31de3578c769b7f 0x3e7a36ec5d30db9 0x188429c4e098e7e 0x208e0a088228a73) (w 0x258a70ec45d21bd 0x1cac1fd49638c36 0x3b6e2c88fa287f7 0x34da5b6c21316d9))) (q (q (w 0x139c3b84d378d5e 0x3c66077904a8ee3 0xcb242cc4f310b1 0x1a4c2cf4327864e) (w 0x30c18780ba865b 0x157465340bb8196 0x3c6c1dc8f7c8187 0x167e11a8cbc861f)) (q (w 0x1902795c4a521b5 0x421a7a1c62b1406 0x3d4e38686890616 0x62a633c76518cd) (w 0x16944e3418b86d6 0x19127bec2350b3e 0x19f2322c5c90c0e 0x27f46e24f858832)))) (q (q (q (w 0x286e50d8a8c9b8b 0x1a227cfcc6f194d 0x1a263958a830616 0x29827d1c54b0a75) (w 0x3f4e20f8e9d05ca 0x13b2815c5bf12fd 0x3c2c85d8af9094a 0x24a434b88eaa05f)) (q (w 0x1d5c2cc8778a097 0x2be41fc86be8b33 0x421e36b8510a09f 0x10844c350db813a) (w 0x1a7c2548668930f 0x437e1f383968cd3 0x1c32375c0990dd5 0x13347a94bc5978a))) (q (q (w 0x32bc328868704be 0x13363a1869b1e8a 0x227a657c20319e9 0x8b46fe489f8ac6) (w 0x146428b8bea9bfb 0x14660a983ae8a2f 0x3d1630c8211182d 0x2aea7a9c07f21a5)) (q (w 0x3522269c4d30a0a 0xecc5dd50d3943a 0x2fc43d24bbb86c6 0x3da400c8c550fce) (w 0x388c43750f98c9a 0x61c2e485b0a1f7 0xf1412f90c8a1fb 0x2046e150c98d62))))) (q (q (q (q (w 0x30f604b8c3c9b87 0x1eb2130c2610595 0x18643cf50ff972e 0x1a9426551018eca) (w 0x29c601d8a70a207 0x4416530891d1391 0x185c2c690dd1fbd 0x12fc74b4fdf8ada)) (q (w 0x441e3fe84d49d2f 0xd8c08481011619 0x216e391885aa213 0xeaa6a5c1431a95) (w 0x4540b1510b86c6 0x2f5c78f87b101e6 0x1941984f1f83fe 0x3cc401910d82d2))) (q (q (w 0x31b44ee87af0f62 0x105c08f81150906 0x8346b890f5080e 0x2b2480144178b2a) (w 0x47c78f8416a21f 0x398220bc59521ea 0x1fd614287f51102 0xfac70183e50f9e)) (q (w 0x1f3c54c4e618852 0xb7c3aa8b9d0812 0x47c88782df1cc2 0x2fc42418c6d21ea) (w 0x105c2ca820d1ae2 0x39863498ca89533 0x3dfc0f488e50c69 0x1abc6ba4f1f9602)))) (q (q (q (w 0x3dfe1488a309aeb 0x3a1e0b18e8702d1 0x1b7a887c55d1425 0x220217cc2f90a1e) (w 0x8c451e450f9d6e 0x3a1c4168014947b 0x20b64748c831c1a 0x32d2562cac5072d)) (q (w 0xd1c8304b7796ee 0x2cae10b8b2a9c1b 0x247a75bc7230f35 0x214745491f8102) (w 0x1752745c58b0982 0x2042830c4e709d6 0x25c56751119c02 0x444e3048d8c959f))) (q (q (w 0x330a88ac6a5151d 0x2a0c5394cc38b7e 0x1ca43c54a7385b2 0x445e73b8a589507) (w 0x16ec31984f50ee9 0x47470791168eeb 0x44662f581f50f1a 0x30a288dce571909)) (q (w 0x982614c34f0ac2 0x4742c042618102 0x447e367870ca23b 0x44861a586a7194d) (w 0x1a5c64e87d90735 0x26ac21547d984f2 0x46c0f98f84a247 0x48c1cd4f859a3a)))))) (q (q (q (q (q (w 0x3fb45858850a24b 0x10f47898f571617 0x3c4e11a83c70e82 0xd2c21e87411615) (w 0x2f464e58bd09617 0x38bc31c82df1da9 0x43846288a0b10fe 0x31460fd84830902)) (q (w 0x3262218c4310f09 0x1c146b94ed5878e 0x117c1dd849d0f8a 0x3d5e7f68f0e8e0b) (w 0x23ea590cb211649 0x3d1c63b4b259daa 0x2aac47d4ed59cce 0x1dfc7688e309e8f))) (q (q (w 0x1bb46378cd108ca 0x1dfe3af8daf1946 0x3e7a651c51d0cf1 0x1ec2768c55d0d4a) (w 0xd6c1cb80bf024a 0x9443f387eb0f5e 0x197432d82dd003a 0x10f447d42518c9a)) (q (w 0x2a6e27b8a9a8cb7 0x3e7e13c8c1f0f25 0x30ea870cc3f18f5 0x13e44164c3b822a) (w 0x13b2416c65f0cba 0x204267fccff2162 0x6c6fa50b18122 0x194434d80e6a24f)))) (q (q (q (w 0x23042df892ca253 0x78c0d48c06a257 0x448a0d4c0af0426 0xed42985123897e) (w 0x2fbc07d512d8e4e 0x6412987eb0faa 0x94e6d089bc81f7 0x12121fac3f505b1)) (q (w 0x1d464b47eb841a 0x2fbe41a84b4937b 0x325e21e8b0b093d 0x23621e4c3c911f5) (w 0x3a9c59b4da18bd6 0x39a4483512fa01a 0xf244df83bd1246 0x1ca43918fdaa263))) (q (q (w 0x44ce6f689069fb7 0x2b6449489bf077a 0xef435c87490e4a 0x44c447583d3137e) (w 0x249a1e4c3c907a6 0xf2445543d39f9e 0xdcc15543c987aa 0x44c615c892e8557)) (q (w 0x43f289ac72515b1 0x381418450fd8c0e 0x381618286e504fe 0xc2289bcac90685) (w 0xc14372827f18da 0xc1630a8d4684ff 0xc26080813919b5 0x261c21085bf1595))))) (q (q (q (q (w 0xfc88c8e289597 0x1e3431c8e2f0a2a 0x39dc0b385eb1976 0x437201fc1f50b2a) (w 0x14dc0ee461d8c3a 0x13ec2ee41dd83c2 0x3d0474e82470f4a 0x10848638edd1cba)) (q (w 0x14de2c988fb01ea 0x3a122eec3b111f5 0x13426a4cdb86b2 0x1ab47bf4d4780b2) (w 0x370c36f4e298772 0x1af465c8261123e 0x157401583b90696 0x247e3058ba084c3))) (q (q (w 0x18c41d690ff14ed 0xfc465a4dc39e36 0x3f221f8cb9708a6 0x3a744974453a132) (w 0x18f428886c1125a 0x114c20183f116d6 0x129c7c986a50042 0x180c2c184ed1552)) (q (w 0x3c6c130855d0c12 0xac53e8dc3123e 0x144628586de8043 0x1a945bb836307e1) (w 0xac2488cb90e1e 0x12fc55445838aba 0x176c5de4b978d4a 0x1bf465ac4e709d6)))) (q (q (q (w 0x12ec304853a9cbb 0x24b4741892e8a77 0x13b4301863f0b66 0x1c3c36086d70a76) (w 0x117c22d80b51cba 0x114c11b848d1e36 0x29f435f80071682 0x9842ae8b970056)) (q (w 0xbdc72e870e891b 0xac78d845b090e 0x124484d44878aba 0xb4c72e44918676) (w 0x1574015870f0b06 0x844cb453b893a 0x8601582f70a22 0x29f424384910a75))) (q (q (w 0x1e843978b768923 0x144622f860b1606 0x99c43e80231ac1 0x124417b802107e2) (w 0x144453e802b08a6 0x86130855d172e 0x144401084870919 0x15745cb826114fa)) (q (w 0xfc63a287368043 0x1922243c4211d39 0x8bc5968b291de2 0x24b4210897e891b) (w 0x12462d9892f1182 0x157424688fb0056 0x22ec43188c68a77 0x160e6f3892f090e))))))) (q (q (q (q (q (q (w 0x24ba31fce531155 0x1b0438786e117d6 0x177c496863f0b06 0x15745cb8c77132e) (w 0x251c07a88628b07 0x218e45b88cf11ea 0x265c301858309d9 0x23ec1dd82610a76)) (q (w 0xec4015855d091a 0x1244324453b8042 0xec447d853b0926 0x15742468cb50042) (w 0x394c47d44918056 0x160e03588948a77 0x23ec8028b4191d6 0x8dc5c081111156))) (q (q (w 0x2c0c65e872d03d2 0xeec24684910c16 0x157413080210762 0x12361a290ce8043) (w 0x124625380251a91 0x23ac49384211cf9 0x2c0e1b7853b1182 0x2c0c35784911ccd)) (q (w 0x173c11789c68923 0x24b41dc8491196b 0x38a47cc4e5d8056 0x139c00386bd0102) (w 0x29f42484e29894e 0x24b42ae8e291cba 0x3e4a248c02b0042 0x1c03f8d492206)))) (q (q (q (w 0x225272ec4a709ce 0x2c1447588d90db2 0x3a162c989229cfb 0x3a14778ce7d1245) (w 0x2dac11182371f27 0x38a4455849111f6 0x12460108e5d0aba 0x88c3238c5b12e5)) (q (w 0x191c2d286489c53 0x397411b8ef09cbb 0x15747be88ab1d0a 0x8dc7c988aa9de3) (w 0xd3c6124f93846a 0x22ac74289231cfa 0x3e4c32485db20a2 0x15741308e291de2))) (q (q (w 0x1b8471342618056 0x39f446c834b1eea 0xd6429b4e279246 0x98229bc8fb130e) (w 0x3e22010c0210922 0x126c19d83451f06 0x33ec2d987790806 0x88c22e84ed0c22)) (q (w 0x24b449787550c8a 0x14da130c55d0056 0x23ac46090c7048a 0xac49682611246) (w 0x2dac47d8ec5125e 0x176c4e342618446 0x98445590511efa 0x2362130c02b0446))))) (q (q (q (q (w 0x7ae29d892303d6 0x7ac5b582371c4d 0x7ae4978e851182 0x2362248c6af1971) (w 0x98449185379632 0x986015892d125e 0x117c6d68cd509d9 0x2dac47d426184c2)) (q (w 0x13402583ac8c23 0x9860108260930f 0x313467dcd5509d9 0x35544374dad871e) (w 0x281a713c14b15fa 0x389c0064e2982a6 0x180c4cb4e299c52 0x8471482609d8b))) (q (q (w 0x1924249870e84c3 0x351c37e85050a0e 0x15741d783a9052a 0x1cd40a989b909ce) (w 0x1b5c81e44938cc2 0x115478d845b10a2 0x54c4dc84931a8f 0x351a249c4e70aba)) (q (w 0x194c1f849b989ce 0x149c16b8c770ed6 0xebc274802b053a 0x15bc5c089b90c62) (w 0x341b5814b0aba 0xea41dc866f0926 0x52c2b78b811372 0x19bc249800d06d6)))) (q (q (q (w 0x31346e143f18aba 0xee435e89c5091a 0x144437e49c58056 0x433c36b86a50e1e) (w 0x29f46e182d3068a 0x1446273855d0056 0xc547e08dab1139 0xebc138829d0a4e)) (q (w 0x15bc5c084d11372 0x22cc123800d06d6 0x1a944a1849311e6 0xeec2ae86910d5e) (w 0x271428883b111f6 0x19241178c3489a3 0x1b042858afd090e 0x25244a58fb7001a))) (q (q (w 0x139c2ae802b0926 0x1344246891f11f6 0x8be4e285110762 0x1cd4006804d075d) (w 0x12fc4d487ed15fa 0x13442468f1b045e 0x8be1f88c4d0aba 0x7ae7c98e2303d5)) (q (w 0x3b442468629061e 0x51c45589290d4a 0x13a4273836b026e 0x12c5cf8928861f) (w 0x23ea187c30f001a 0x1b6444b43f189c2 0x3a1473e88db11da 0x13461a78fc08927)))))) (q (q (q (q (q (w 0x22ac2688a330925 0x53402a80510096 0x1346088855d0282 0x2dac63b8b0311f5) (w 0x124c11b834f1ade 0x3cf2288c02b125a 0xd2c35e90d11ace 0x38406c88ab0a22)) (q (w 0x342658137028e 0x1574187866f09a2 0x1bf2187c11109ce 0x2e9c7ba848d1cc6) (w 0xee41a586bd13ee 0x32d458144d189ce 0xac4968adb11f6 0x18a40f5451198ee))) (q (q (w 0x404a0f5c4e909ce 0xebc476893304e2 0x9a41b48b051cce 0xd3c1a288510926) (w 0x117c49485110642 0x13440f58adb11f6 0x13440f587d1061e 0x1f4438241eb861e)) (q (w 0x167c4e386290a0a 0x15740f588ab046a 0xa720f5c4e909ce 0xeb400683451fc6) (w 0xeec6a68b83093a 0x124e111845d09a2 0x177c38786e117d5 0x100c74e86470d82)))) (q (q (q (w 0x1574288849b125e 0x2c0a288c02b125a 0x21441348e6721ee 0x22ac288834f068a) (w 0x88c5b588fb0926 0x24b426881eb08ba 0x8bc18784e70056 0x861e4802104c2)) (q (w 0x1c4a0f5c81911f5 0x8be34d86cd1fda 0xec47f4843d17a1 0xc3e1dc89b084c3) (w 0x3a74172c2e506f5 0x16548784493883e 0x1446587879289a3 0x248a36cc5bf1181))) (q (q (w 0x23ec5f9895b0bd2 0x58c06a8e1a8e0b 0x4740fa8595007e 0x3564b288d8807f) (w 0xa72382c92d0e0a 0x254c31a47ed9a5e 0x254c36c86349033 0x1fb63f6800c913b)) (q (w 0x1c1601087051249 0x125c4d18c6f0a4d 0x76c03d8afe8a4f 0x1abc17c86df018a) (w 0x3162b087110e1e 0x7a449681451139 0xbe4062823a85f3 0x138456d85df03a2))))) (q (q (q (q (w 0x10e421d83b11932 0xc5414a842d10a2 0x24944978aab062e 0xec45a4892e818b) (w 0x2d22062c0c506c6 0x24bc22f90b30a4e 0xec40108705018a 0x26e2062c8fb06c6)) (q (w 0x117c2a990cf0d4a 0x9ac36a8e4b05f3 0x2ccc69d8497035a 0x30e464b8b0b04c2) (w 0x1d047f4843d1962 0x23ec1d88363018a 0x151c7f540c58042 0x21bc2c641ad8c4e))) (q (q (w 0x23644728d1084c3 0x9844558953124a 0x98622e83bb073e 0x1c3c43d8a1909a9) (w 0x9401987fd09da 0x2c040d782fb04da 0x1d8472581ad04c2 0x30c422e87850e5a)) (q (w 0x115442882f908b6 0x3c6c36a87890b66 0x32144a98f1e8067 0x16cc1dd8a351f5a) (w 0x98687888d8835f 0x22aa136c92f1156 0x6bc13682fb8b2a 0xbe422e8021124a)))) (q (q (q (w 0x16cc22a88511e36 0xdbc01080330e4e 0x3c6c36a8789018a 0x1a2c6c7823a8067) (w 0x3dfc1488089099e 0x2f0c6358dd30ac2 0x1b5401983b90d7a 0x11540108f1b10a2)) (q (w 0x116c5ca845b08ba 0x229c80a88b08067 0x378c12388ea835f 0x1e2436089cd04db) (w 0x165413042f98b66 0x126c1a7888884c3 0x18d20fcc1e903f2 0x22942f881f905f6))) (q (q (w 0xc3c06282f904c2 0x8449289290066 0x38bc2e241f9925e 0xbe627c8e7a84c3) (w 0x37e440585951f8e 0x38dc456889714da 0x20b21d8c8ed1266 0x1934123820b1e32)) (q (w 0x249c47588ab112a 0x24a449283b10b1e 0x4cc0b243b19bce 0x128c00a800301ee) (w 0x21ac43987d71056 0x13e44238e910d96 0x91c5368df91016 0x23ac49380158c9a))))))))) (q (q (q (q (q (q (q (q (w 0x6fc6f3876d0b2a 0x8547f28f8c88ab 0x22ac22a8928899f 0x1f1c1d88575124a) (w 0x314010839103f2 0x7e669d8033061e 0xc3c0fc83bb08a5 0x28bc49141f98066)) (q (w 0x23943838abb095e 0x13a42d489250f12 0x2af40c98111028a 0xd144288fe310ba) (w 0x353c8168227092e 0x64e3528d3b0776 0x1e2482287030d0d 0x8ec0ab81a7097e))) (q (q (w 0x2af407090650396 0xd14428885d06d2 0x1a945808497069e 0x1c0c21589228397) (w 0x11561b780390d4a 0x16342d681cd0c4d 0x248c25f868b0742 0x1c9c66684550936)) (q (w 0x1a944f28789208a 0x64c0e5836f0072 0x249c34c8f80839b 0x126c22a864b11d6) (w 0xc3c69d85d7034e 0x1b4c36085a90326 0x225456188c0834f 0xe844d444559156)))) (q (q (q (w 0x1e1439287270d16 0x72c35284bf034e 0x2af40e689230326 0x69e1b781930072) (w 0x16a40f381511245 0x411c2eb8fad0476 0x1c942b08f5f0172 0x12343c487850e26)) (q (w 0x3e3416c887b0daa 0x64c01c81a710a2 0x13b205cc6a506de 0x1d847fd8ccd091a) (w 0x7e435280b90e56 0x2e601980c50042 0x73c0288561016d 0x1ccc18f8711075e))) (q (q (w 0x1094378829710f6 0x23f447340b78d4a 0x64e1b788ed1266 0x234446f801511c1) (w 0x24f200acde721e2 0x54477893b1f86 0x24920d3cde710c6 0xe440d381cb8b2a)) (q (w 0xdbc80b85b30eda 0x6be0d788b2839b 0x3141dd8021039a 0x228c17d90e2839b) (w 0x16cc45788b7114a 0xde427c835e839f 0x3d41968bd71e82 0x233c32682471a6a))))) (q (q (q (q (w 0x5447a89471296 0x7340e789250b2a 0xe4410f8e45202e 0x3143b6836f0042) (w 0x125c1dd81e905fa 0xcc187833b016e 0x5449741cd8b66 0x79e3b689250b2a)) (q (w 0x229c4588eed1165 0x1bdc38786c103ce 0x8ec6ed90470a8e 0xec42ba85b30676) (w 0x7e65a0816883cf 0x22ac29d89250b2a 0xe440e681e7099e 0x7a4062836f0042))) (q (q (w 0x3e3405b84970776 0xc3c05c833b05ae 0x7e20e6cd3b0066 0x17a40d387c70a76) (w 0xdbc01083910c6a 0x165443181e90eda 0x379c0e687890d82 0x34ec16b8f8d016e)) (q (w 0x2e419d84970776 0x69e0628033061e 0x16dc00e8ab91be9 0x378c3268ca90b7a) (w 0x379c47988f11176 0x378c07a88c883cf 0x79c4e68247140a 0x7a40628595034e)))) (q (q (q (w 0xb5c7c680b71bce 0xcc18780b90676 0x7343c486c11a76 0x1fea0d3c021124a) (w 0x17c427b887f1be6 0x92c47a88d1002a 0x378c65481fd048e 0x24a46f385950c9a)) (q (w 0xe4449285750eda 0x391426783b1139a 0x1e2436081af034e 0x7a41dd80b7039a) (w 0xbf419d8f8d092e 0xc3c69d80b905ae 0x5601980c50042 0x33140b4803b1f95))) (q (q (w 0x231c2ca820101ea 0x320a05cc93b11e2 0x197446484f91bf2 0xdec38e835901ea) (w 0x69e1238ea710ca 0x3d419681fd1e71 0x23cc45d864d0402 0x2e44928595034e)) (q (w 0xbf422184031bce 0x12fc0c940b9972a 0xe4385868d0d82 0x2e435286f1052e) (w 0xcec221836f02b2 0xe40c940b9972a 0x1a3481686c1097e 0x1bc414b80b70e16)))))) (q (q (q (q (q (w 0x2de19d836f0d4a 0x64e494826d124d 0x6b41d485a5143d 0x2e5405b8192834f) (w 0x5140d341938886 0xcec1dd8b832236 0x309c13d82ac834f 0x3a9c27c8357108e)) (q (w 0x22c4459824710ca 0x18e20d6cde7114e 0x2494387853d12a6 0x1e4438c8ea6835f) (w 0x24ba0e6c93911da 0x4440e6858f135e 0x1b8418b83ad124e 0x7a449288e5035e))) (q (q (w 0xeec5c1902d034e 0x2dc0c986c1035a 0xcc3b680210172 0xcec17e84430806) (w 0x2de0628015172a 0x115447585831155 0x2b0a05cc9250b1e 0x225c461859500d6)) (q (w 0x249405c88ad11da 0xdbc29d837a8173 0x3cdc11f81cf0327 0x14640a5800d0952) (w 0xebc1dd80b9014a 0x1c2c399856116ee 0x3f646bc8ff10e26 0x1abc39f86cd1c12)))) (q (q (q (w 0x3141b78021016e 0x110c22084030066 0xce00a8b950676 0x394403b8f910475) (w 0xa245188ef91eb6 0xee435e8bc3005e 0x110c5ca833b0066 0x3da2017c021002a)) (q (w 0x3a82019cde31be2 0x3d8c24040b78b76 0x13b20d3c9210173 0x425c45541ad949a) (w 0x73630c8c16835f 0x24ba0e7c71918ad 0x1e220f3c9230a6e 0x44d458a41f98ba2))) (q (q (w 0x9b620c880083fb 0x19020e7c1cf06ed 0x9ee30681511756 0x23ea16bc46f1685) (w 0x6640d94005800a 0xc3e07a8efe85fb 0x43f418fcb2b09d9 0x1c8c393815706bf)) (q (w 0x15746788f79172e 0xe841e180070012 0xc3c46043b19672 0xec40d78917124e) (w 0x1a0447d8b39077a 0x434a187c6a30d3a 0xc3c48343b18aba 0xf0e1e088ea861f))))) (q (q (q (q (w 0xc3e48389bf061e 0x343c7814703cd 0x24b402b8aff00ae 0xc3c39287390d16) (w 0x33c41d086a32262 0xc3e4928907137e 0x412429d835f03cd 0x245c2ae88fb082a)) (q (w 0x24b434e855d0ee2 0x1c9c39182b92032 0x1a0434e892719e2 0xf041de86a3124a) (w 0x347446c41e7937e 0x24b44d68917082a 0x79c3a48d030e4e 0x249434088fb061e))) (q (q (w 0x6bc4df83bd0d46 0x3b0c0d741e7920e 0x23ec59c83bd122e 0x1a8c0f389070d02) (w 0x13b20f3c739125a 0x33c2187c5cb0ba6 0x131434641e783ce 0x146c460435f8dde)) (q (w 0xf062f083e8877b 0x136a1f4c4151429 0x109626c868d09fe 0x1aac3a883d71155) (w 0x444138885e88ab 0x22aa267c97914d6 0x2c42270c6a319f2 0x13fe20a84f786aa)))) (q (q (q (w 0x79c80c8519925a 0x2c5222ac45511d6 0x115447d873d079e 0xf3e27089171156) (w 0xd543368c230f99 0x138609f8c4288ab 0x43aa28dc3c9122d 0x33b447d45278432)) (q (w 0x14ee123909e8a6f 0x90a2e2ca6318ad 0x78a2e9c0931242 0x42ba239c0af08e6) (w 0x60c2398bdd155a 0x25c5ee45e18206 0x44c2351c4730366 0xfe455446aba1ae))) (q (q (w 0x23ec39e8cf087f3 0x130c5a984d88def 0x12c02a84248e07 0x15661168558884b) (w 0x3b1a382c4131a79 0x3ebc3244707880a 0x8de11b89fb0a9a 0x248a0d6c36d0359)) (q (w 0xdb615c892f1c7e 0x24922a6c9251f9a 0x12b4381470b86da 0xaec3a84703800e) (w 0x1c0c4cf873d8d16 0x1aa40f383910d3a 0x161430b81548e83 0x24276870b1352))))))) (q (q (q (q (q (q (w 0x1b842968741129e 0x79c1c890831576 0x1c0c39383cf02b2 0x14b6354869d19e2) (w 0xdb22a6c6a90a99 0x12fc2a6436d8dc2 0x1aac492452d8a5a 0x1aae4919019125a)) (q (w 0x79c27686171ab9 0x2aec29586f7079e 0x1aa435584bf0b0a 0x14b629687310d3a) (w 0x20415c8c490c4d 0x26a425f8cf720fe 0x9bc39287270a9a 0x1a7437b836f1a5a))) (q (q (w 0x9be29684e909ce 0x153483c82bb19ed 0x33c4137852d0e4a 0x7f41b683f684df) (w 0x9bc49283c907b2 0x1bdc1b781590722 0x7f635483cf03ce 0x79c37b8e69079d)) (q (w 0x1cf456c426f9246 0xfe44a78cf10e4a 0x9bc25f869d15f2 0x7f435481e70722) (w 0x7f6138865683cf 0x23ea137c0ef02c5 0x6741bb42b9879a 0x106c1aa90a512fe)))) (q (q (q (w 0xb4c36f8cb88577 0x2aec5468a190622 0x5242c3436d8aba 0x173c2ac43cd8ade) (w 0xfde7068c40879f 0x13a62b68617207d 0x1d2221dc43b11f5 0x1b0c41e452d9d9a)) (q (w 0x3e46ca87ab1cb2 0x1dec38b875701e2 0x10846c98779142a 0x7bc6a2454d86aa) (w 0x2b822acc58f0b7e 0x10842a687790a2a 0x185e09f8cd68a2b 0x1e6c38787531545))) (q (q (w 0x8ac1a78d308c4f 0x1a7659988fa8457 0x1382354c6211569 0x1a9469544e18976) (w 0x127448884988d57 0x1bde25d8d408933 0xfa381c5f118a1 0x1a94061403f8bd6)) (q (w 0x17ae2ab8a108187 0x1c2e37a8d210f39 0x23ea39ec61f1039 0x16d431a436786ce) (w 0x1d5e23891008e83 0x115c5118ae3120d 0x257c02247719e36 0x1dee2f4866f008b))))) (q (q (q (q (w 0x32a432e801d18f1 0x209c36089890c9a 0x1e46494876d107a 0x1e4438786e11c7d) (w 0x2fd429e877b0f23 0x7a46e886391c5e 0x2e5419d85e9093a 0x12762c784431182)) (q (w 0x38bc5fa853d0f21 0x2e5419d8dd10c72 0x163c2f484431182 0x241c6cb88ea8ef7) (w 0x23644558b831442 0x100c2f481ef0402 0x23ec22188c1172a 0x23aa0f7c58f087a))) (q (q (w 0xf44493890708aa 0xe4117849d0776 0x7bc31c877b0a7a 0x10f446088fb0ee2) (w 0x17a42c784430882 0x38bc5fa804483df 0x1162f4858f1ba2 0x165c19d902309d9)) (q (w 0x23642d9885919b2 0x38646e886350c72 0x241c35288c113ea 0x163c3b68015008a) (w 0x19bc0f785e90f1e 0x1163528d52802b 0x40b401c422f8b1e 0x8bc483444196d6)))) (q (q (q (w 0x5600a81e90882 0x41ca117cded11f5 0x24ba220c96f1dfa 0x8bc49480150efe) (w 0x3e3a117c62b0aea 0x249c4c48d3b0e7e 0x23ac3b6904b0d32 0x11547ab8926893b)) (q (w 0x127411789251e66 0xe6a117c8eb11f6 0x1276494845584f2 0x22ac09188eb0c86) (w 0x1dc61178c97078e 0x24bc38f85e90af9 0xd3c24d8857072e 0x1dc44928edb112a))) (q (q (w 0xf1c45585930246 0x23ac117843d192e 0x23ec21e8d3a845f 0x1dc613c9124887b) (w 0x11023bdc6772249 0x110648289290246 0x24944ff822f138d 0xf1c47d422f88f6)) (q (w 0x86c5918ded078f 0x5470c892911b2 0x22ac117858f03de 0x24a200ac8eb0882) (w 0x1162c78579008a 0x7be86a8caf1129 0x407c3bfc5fb11b1 0x3cc446081ef1f5e)))))) (q (q (q (q (q (w 0x5448b8045124a 0x5622088ab11d6 0x110445590410efd 0x19dc7214045802a) (w 0x3a3c4948e3f12be 0x24944a985e91aa6 0x5435e8575008a 0x1160888976802b)) (q (w 0x121462b82dd1ec1 0x3ba20f7c4112182 0x301c21b47918b66 0x191427689f50132) (w 0x3ccc11085631f0e 0x111447d47c78336 0x98e13188fa888b 0x23ea12bc25711f5))) (q (q (w 0xe2c47d4387870e 0x1f364ab88fa8717 0x23ea3ebc95911f5 0xedc47d43898712) (w 0x10b621688fa876f 0x23ea21cc43911f5 0xe1447d438d871a 0x209e4c088fa870b)) (q (w 0x43a085c10b11f5 0x40c47d410f86de 0x40608088fa8207 0x1d12084c10911f5) (w 0x1d0c47d474586de 0xf161e288fa8e87 0x23ea1e5c3cb11f5 0xecc47d425d84ba)))) (q (q (q (w 0xed61da88fa8767 0x23ea1b1c36311f5 0x10cc47d436586ca 0x10d621a88fa8867) (w 0x23ea12fc25f11f5 0x99c47d426584ca 0xf8e1b783e284cf 0xf621efc36f07bd)) (q (w 0xdbc1ee43d986de 0xf6e1b783da87bb 0x23ea134c36f04d1 0x111c47d44498892) (w 0x20b651288fa888f 0x23ea42ecaa111f5 0x2ab447d486394f2 0x1a0634088fa9113))) (q (q (w 0x23ea44bcadb11f5 0x2dc447d489d9696 0x208641088fa914f 0x23ea456caaf11f5) (w 0x2e1447d48b194ba 0x22de5bd88fa9167 0x23ea45dcb5711f5 0x2f9c47d48d196b6)) (q (w 0xe0e1c188fa91cf 0x23ea318c63111f5 0x1b9c47d48ed9872 0x29e05388fa8dcf) (w 0x23ea403c80711f5 0x285c47d48ef990e 0x23ce64488fa91e3 0x23ea47acbc911f5))))) (q (q (q (q (w 0x28c47d487190e2 0x23f664c88fa8147 0x23ea42bc85711f5 0x330447d491199ba) (w 0x24ee4ec88fa9273 0x23ea4a1cdb511f5 0x367c47d49479ada 0x25665ac88fa92af)) (q (w 0x23ea4c0cd6111f5 0x307447d49a39ad6 0x26be4f188fa935b 0x23ea4d8ce1711f5) (w 0xdbc70849b99916 0x271672d88fa937f 0x23ea4ecce5511f5 0xdbc22649e396e6))) (q (q (w 0x279676088fa889b 0x23ea4fbcb7d11f5 0x3c2447d49f993f2 0x6c60d888fa93f7) (w 0x23ea50bcf2111f5 0x3d7447d4a199f2a 0x1ade35b88fa943f 0x23ea510ce1311f5)) (q (w 0x397c47d4a2597ba 0x28ce55288fa9463 0x23ea4ebc9d711f5 0x3d5447d4a359e92) (w 0x41e08388fa949b 0x23ea52ecb3b11f5 0x274c47d49999332 0x298e6ff88fa93a7)))) (q (q (q (w 0x23ea53cd03511f5 0x3f7447d4a7da036 0x2a867b788fa951b 0x23ea551cd3711f5) (w 0x3ec447d4aa5997e 0x2ab660088fa9557 0x23ea557d09111f5 0x3c1447d4ab596ca)) (q (w 0xe61b78038957b 0x334a561cf3b11f5 0xdbc0da4ad986de 0xdbe78888fa836b) (w 0x23ea56dd0ab11f5 0xe7447d45318a62 0x39e07388fa873b 0x23ea06fc0df11f5))) (q (q (w 0x442c47d44cd899a 0x216e42d88fa95c3 0x23ea571cbbb11f5 0x325c47d4afda212) (w 0x2c0678988fa95ff 0x23ea581d12d11f5 0x2c2c47d43bd877a 0x2c4665688fa9617)) (q (w 0x23ea58acbd111f5 0x44a447d43098612 0x2ce686488fa9667 0x23ea2f0c5e111f5) (w 0x79c49446a38d46 0x167a59dc92b11f7 0x841ef4b418c16 0x2d0649582a11682)))))))) (q (q (q (q (q (q (q (w 0x1b842c284af0cfd 0x122c3cf87a10e5a 0x17744838279197a 0x24a434b860b1682) (w 0x39424045dd9256 0x1e7c24589171683 0x2e040f4872d1de6 0x182c4cb8cbd130a)) (q (w 0x263c25790769687 0x13b436b839d124e 0x1cac39687650dc2 0x3466a879f0f42) (w 0x52c0a9891f073e 0x2d0c2ee83e307c2 0x56430582a10d2e 0xc622eec9291256))) (q (q (w 0x35d426d41d983b2 0xc6611a855d138e 0x592334c6510cd1 0x3dc81441658686) (w 0x2d2654584ec9687 0x15362df858f0a99 0x15342f385150c65 0x289228ac58f0b7e)) (q (w 0x2a922a6c88915e2 0x10cc1c6463393ae 0xf144ac443386ca 0x2a962c8911892b3) (w 0x1e8a136c40904d9 0x1be4356880d169e 0x1cc4396858b199e 0x2222356c4bf0b0a)))) (q (q (q (w 0x2712239c6a308e6 0xed43eb46a3846a 0x1dbe717876e9697 0x5546aa886f0b11) (w 0x399c67d415599fe 0x21ba5a7c87d004a 0x34522e3c5c70b9a 0x2d4e23d88c101ca)) (q (w 0x342e490fb1551 0x85c68b88e70d0a 0x248c3bd8bfe9553 0x256c2ef8b531552) (w 0x2e7446c855d0d7a 0x85c593477b9f0a 0x113c44a4aa98aba 0x88467a889496af))) (q (q (w 0x157430681ff0c8e 0x8864758aa91182 0x22ac323c21d1979 0x1afa110c60d0442) (w 0x36fc44a4b598aba 0x2d6e4bf844f0b66 0x8865ac8221122d 0x2e744ad85b91325)) (q (w 0x16cc4bf499392fe 0x264c2e0897e96cb 0x2aa446049938836 0x15d40df862b1326) (w 0x2dc610b8e2296d7 0x23fe6b488ff0b01 0x248c48287711251 0x241622089228ee3))))) (q (q (q (q (w 0x1f7649587dd171d 0x190c4558c11045d 0x248c4948b3b0c56 0x26142b78dea8c87) (w 0x2e5a57bcb4515ee 0x22c26a4b738aa2 0x196c1c48dfb078a 0x26a40718cef139e)) (q (w 0x13c005856f15f6 0x2bdc276855116e6 0x12fc57c88d9046e 0x22ac4948391209e) (w 0xe12045c643168a 0x249a071c1090796 0x2bcc5c742379ed2 0x58c83680d28c87))) (q (q (w 0x57c2c984b10ad2 0x345c6244af78d26 0x72449788d916c2 0x137c28e85211e52) (w 0x164c77b8c2b124a 0x1d1c0078e771d0a 0x1a4c4c784af0c9a 0xa8c26f840e8393)) (q (w 0x2fc457b82831856 0x20ac41a81c90f62 0x378402387ff1002 0x1934748815f131e) (w 0x381a0e4c6930906 0x24b41c183630aca 0x10244838721125e 0x437c1f583e707ca)))) (q (q (q (w 0x194c32681c9080a 0x16320e4c66f0caa 0x248c483811b1052 0x24b42b2857715b6) (w 0xf942048721125e 0x12bc20283eb07ce 0x20a42c543e78222 0x1e5c28e84b487d7)) (q (w 0x48c08d892307d6 0x4442578de1008e 0x7241f387ff106a 0x19bc32a8653131e) (w 0x19343498e9102be 0x142ee892487d7 0xeac46c811d1246 0x105449783631ac6))) (q (q (w 0x197c27c86cb173a 0x241c14182a320b2 0xf9c400887507d6 0x3a4424181c90222) (w 0x1954329864d0e8e 0x378402382710cde 0x726349815f131e 0x3be42f882711d1d)) (q (w 0x2492151c47b13fe 0x46c874896f1e9a 0x236449782a31156 0xd2c5558a4d1272) (w 0x2362151c65b139e 0x24945ac808b1ce6 0x1a6400a8771000a 0x5632d8d3b124e)))))) (q (q (q (q (q (w 0x24a45ec86e1157d 0x5449788571b5e 0x5632d8d3b124e 0x23cc2d988090c69) (w 0x2c5449281e90436 0x22ac1e38b0115fe 0x196c15188eb002a 0x34260894e802b)) (q (w 0x1af4165808b84ba 0xf1c04483090696 0x1c3c36b84588547 0x186c7e2879d09da) (w 0x1b84497853d181a 0x1b645ec895b0c6e 0x253c0f489ff0bbe 0x352c416858b17aa))) (q (q (w 0x1c0a180750982 0x23ac49383c708f6 0x24ac06289070546 0x12bc5c343e787aa) (w 0x249c09c856f0b12 0x1fc5b7817287d7 0xf9c4a383eb001a 0xf1c15188eb04f2)) (q (w 0xf5449580c5120e 0x16bc1ce80a08547 0x234411382310872 0x1fc2548ac3006a) (w 0xd61e38267138a 0xa8a050c2311649 0x412c13c8ed51bda 0xe7615087d11252)))) (q (q (q (w 0x1b4c4948ded1621 0x8aa1f3c92d1b5e 0x1ac36c88950aa6 0x7d40b3863500ba) (w 0xe7445582fb0236 0x186c49284ed07ce 0x177c30588290c2a 0x8ae49787c31386)) (q (w 0xe763b286150f35 0x236449788290179 0xab41708e9c87cf 0x3a62120c241083e) (w 0x1e4c49286e11bba 0x1ac44ac89170ef6 0x2dc49243eb8eaa 0x1dec3c987590832))) (q (q (w 0x103e74187550eee 0x13401180dd070d 0x2ce435b83c51222 0xfac360840f122e) (w 0x2d9206ec25f0e86 0x3841c685b10806 0x13b43018d5501b2 0x1ccc39882ef02aa)) (q (w 0x97c3328e670e56 0xfae35e83910e86 0x1b0c4ad8e751739 0x1b041f589270d8a) (w 0x9421f5cb6b11b2 0x1a4c0e484830dca 0xd9c0aa41c983e6 0x1dc57541558e6a))))) (q (q (q (q (w 0x5541c683bd0982 0x249c3a1825f1cce 0x1204201841b0392 0x24945b588d903e6) (w 0xa843a3840f1dee 0xfac482839102b2 0x7cc049890502b2 0x320aad0e9124a)) (q (w 0x40bc25f8fa115f6 0x24140aa8929172e 0x72687489250aba 0x100c07280e112cd) (w 0x342b784811352 0x1f8c7858abb00ee 0x24a45cb902f097e 0x241435e81550392))) (q (q (w 0x24942ae81f308f6 0x174a0aac8d921d2 0x2e741cd85fd04f2 0x7263aa8eef12b6) (w 0x724493902f0939 0x43a4492815511d6 0x241446c81f30236 0x9b408f87d282ab)) (q (w 0x1b9417d8d7121ea 0x256c5ce851d124a 0x56434b8c9d16d6 0x13b20e4c9050aea) (w 0x1d0c25f8f2b1fbe 0x24a434d86512176 0x14110892484a3 0x23ac0e484ff04a2)))) (q (q (q (w 0x2492110c9050aea 0x2a645a989051552 0x552128c2210542 0x55646c81f31aca) (w 0x100c06e425184a2 0xbec1068ec30902 0x2dac0e4892511d6 0x376128890502b2)) (q (w 0x105458786c3081d 0x120404985e30832 0xbec1068b9d12b6 0x3741108925124e) (w 0x564128815516d6 0x38bc41e40dd920a 0x55607b815b0f56 0x2c0a0e4c0df0009))) (q (q (w 0x2e2a110cc85028a 0x13b2128c4af0cee 0x6f21f5c86f206e 0x4a41cc42fd85fa) (w 0x176c6e5412984ee 0x198a13bc4e709d6 0x103e25286cf0d5e 0x5a24ec5fd0485)) (q (w 0x5e19880ab0a82 0x2742055c4fb0d91 0xcec24b433186fe 0x126480e8b228677) (w 0x230c0fc89368933 0x7e62018413082a 0xd1c33385050369 0x6d669986cf0132))))))) (q (q (q (q (q (q (w 0x137e22489eb0711 0xe22282c30714d5 0x91c055452186ce 0x2ae1668eaf1d7e) (w 0x114e1dd8f3f08a5 0x3aaa2a0c76509d9 0x3da22b2c40b083a 0x1a4c32e89c905f2)) (q (w 0x88c55a42f98c9a 0x15de38c87768447 0x235a2c4c5b71859 0x99433345af80ae) (w 0x19dc53245b18da2 0x174e4fe879c8b6f 0x12122fecff51161 0x23a48344327864e))) (q (q (w 0x17d455246039d0e 0x2f341bc46378b22 0x98c1c6465f854a 0x9941c64263888a) (w 0x268c04a81a08d93 0xb8404983308eb3 0x3e2c24285bb0b6a 0x10544bf8c57041a)) (q (w 0x178c3a043318eaa 0x1dee2f8887e8ee3 0x234a141c0470505 0x42c0de4809880a) (w 0xb745304857812a 0x1c544188c2a85bb 0x235e1f287930fee 0x244662782ff1da5)))) (q (q (q (w 0x25662b7814b0b19 0x25e213ec27d14d5 0x364a4b3ca6b0086 0x154c84049c38e32) (w 0x186c39889c589da 0x17946298f2309fa 0x10da2f2c6a5097e 0x154c36989f50e16)) (q (w 0x21bc3798962949b 0x2a96224878892c7 0x13b24f9c5cd13e5 0x24bc3058fd51422) (w 0x24aa508d08d0aba 0x394c50a4aa98792 0x48c4bc80149557 0x284455489230b26))) (q (q (w 0x22ac11a8b209423 0x1f72508ca11125e 0x248c3158c11045e 0x18f42c2422f9156) (w 0x16163c287890e5a 0x8be1178b451155 0xbba004c0091bd1 0x1afc004804f0ade)) (q (w 0x1b4c5d48545130a 0x2611781590722 0x41fc2c2877d0861 0x15143048b29177a) (w 0x196a027c0090976 0x17343c484031556 0x24765804f1752 0x24145084009845e))))) (q (q (q (q (w 0x265548009045e 0x29aa027c3d111d5 0x1ec40d3422f9f4e 0x17e429244319d7a) (w 0xeba292c5170dc6 0x15160a9829508da 0x23aa2c2c6a52245 0x16cc31345cd9462)) (q (w 0x45408f87a48c4f 0xf461e88a008c7b 0x28da35fc4bf20ed 0x1a40b4477d8b66) (w 0x28066fc84308f4b 0x13ae27384eb0bad 0x1b6099800300d9 0x12041368c4f0905))) (q (q (w 0x83c426877109ca 0xb2c47545d78eaa 0x1dc635189248597 0xf1c11a89b10019) (w 0x1dc63b88923124a 0x24ea426cce90ded 0x162c5ea8d591f5a 0x141c28184d49277)) (q (w 0x1c9439983889423 0x97e12f88ea9463 0x352a467c95b119d 0x1dc449283c7046a) (w 0x12245fe47719246 0x8fc561885b1e8e 0x17944948279055e 0x5ac59288eb078e)))) (q (q (q (w 0x185a0b5c05d164a 0x1d40b58333128e 0x5ae3b88923078e 0xe2a199cd2f0019) (w 0x1d0c244c10106ce 0x1d41998de7001a 0x412a30bc3c700fe 0x185c01280750666)) (q (w 0x1fb20b5c92302d6 0x514570863108b6 0x5ac03f8075120e 0x24a20b5c923078e) (w 0x248c08480350546 0x248c0a18139001a 0x267c87388d0806b 0x3408486a5097e))) (q (q (w 0xf1c09c8143006a 0xd6491816b018a 0x1cc42f28ccd0b55 0x116e31584bf1352) (w 0x1abc2ef8be109b5 0x24a426082a30b16 0x263451e8205128e 0x20b41e381730db2)) (q (w 0xf1c4c6803508b6 0xd60b587711246 0x23bc57e81451275 0x5ae1e389cf0cb6) (w 0xc6c13c86ab1251 0x29e423c8e8f0f5a 0x17c45858d3b092e 0x86c0b588d9120e)))))) (q (w 0x24bc475862b078e 0xf1c57f416b8cb6 0xa8c113816b0547 0xd449687711246) (w 0xf1c01a892d11e6 0xf4435b808a806b 0xf1c18480890d7a 0x1ac0351246))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8412152194057900466201),(4,139103321989175),(10,9334921762551475134516),(11,1863716624540600491071390044178322314247068182133382103045),(15,3246874677494522519559),(16,123708011634809),(19,887310291930628229),(20,66800826099900788803485832),(21,139103321989303),(23,1144053406526529657),(25,97927455969281793736343561),(26,869278848842907700),(28,1139537709519003701),(31,4612231007314452406297),(32,140204712927439),(34,680095226685743155),(39,106115288473640),(41,113260906021007),(45,1148557009576493229),(54,46196027622603199355924068726632161286),(71,468430992672219143),(72,468396903785209861),(73,68723839295520),(77,8707854109071897763973),(80,1148524018120400948),(81,828750302635139124),(82,7932955736241568268447),(83,140204712501300),(85,13429792686745225437225),(89,68009715161149554038136982),(91,314474553005990655443782287404),(92,1819489987142729760),(93,515045321926098099812703469702),(94,1148539963723473053),(95,3837386691972967055367),(96,53199119357155448965939336),(97,140203236532400),(98,106115153993780),(103,1033125767164584837124),(105,1159778963442052331882231397429558698488021011),(106,86869942444129),(107,391843405895991315),(109,57429880105953286979477646),(110,4686036011200463429657),(111,127008962437172),(113,6936736970222039244852),(114,105563586273341),(115,1044961022799355956),(118,14610384306913283522592),(121,1823973793681547270),(125,2028456378556356211906523108147221),(128,84122639949876),(129,86321663205428),(131,6789185535630768283700),(132,84122639835188),(133,86321663090740),(135,702643465285042229),(137,1787946096174227460),(148,247725470047789063),(150,76773504844985453194698776),(154,6789122482486937550995),(157,5866771764703707406471),(167,76473561164697139447988351),(170,132045178619909361936869482459837818355718),(175,3837386693622905561120),(178,119989134471420643213639684),(188,4501275802401721540637),(191,10404369013426366930965),(197,8080498149338322731155),(198,9039904516195933970589),(199,68010157747890537482051728),(201,702594530775695385),(203,981889732597473426),(204,995397782834733202),(207,418865005472260125),(208,7637744768021773295756),(209,4021840617514677665836),(211,1819489987142688800),(212,549708248595942827329437540497),(214,9003029034749436321939),(215,16711606296),(216,77077322904563871630131252),(218,2810209715104670895458106916153251977264955445),(226,140204712779935),(228,69822218027972258880102425),(229,123153423212569),(230,77077101530108795473338518),(231,4612172442925298786324),(233,557121078272726585324201902213),(236,927846536733384838),(237,1008928926440464542),(238,7637807818416556556438),(243,2040039),(245,1139548157161881652),(247,562985691106353184),(248,572017632795746342),(252,71334925355913894225748021),(254,1148545463832068135),(258,711654512695975969),(272,67103315953355358341333044),(273,1013416031379775540),(277,64986884022187183288279081),(279,572024226576769071),(283,1026877896557887524),(288,38388006927186405009727526),(289,4095636594410358423596),(296,8191322703676733710391),(297,1349327129689682042122809008945349451734753284),(298,722988418703555085364703068164),(299,95119098552372),(302,92919806599220),(303,125905154768936),(304,2515258979633616757056635381481500),(305,73751042816591677388529716),(306,125905692565556),(307,125905155432500),(308,774711505958502453),(310,1842040971433844782),(311,3246865665346995666963),(315,1135030815048335516),(317,68010194889089859217252497),(318,30240126918663),(319,572013781216280623),(320,3837386686477556441095),(321,21460573363691889757585447),(323,30829748465705265861550086),(332,8523251546600273862791),(339,3579091737048439324687),(341,18438074320190232779202568),(348,136901614182452),(349,4686035980413466746909),(352,5172482445883365844188034225176712),(357,8560118009300698333224),(360,220455974060076),(363,9408879910273146044591),(366,270246217769164845),(370,490925348289355796),(374,14966317178),(375,123709488251087),(380,299612623073407133235145809926),(381,83571004678233),(382,465521675725584822268471689356),(384,1148555359436914878),(386,140202431144086),(391,139103053660317),(396,8301926652010738950280),(398,131401304367238),(399,8302016732251100012701),(402,3837377657284981891077),(403,222853690697250030531155279904),(405,9799082121),(406,299612623073600807260307791879),(408,38388006895680450413895705),(409,1040449721691324548),(412,76471494859125663271723153),(413,869299194305118383),(414,42207532655818064186526380050776989832),(417,1787959290313760772),(431,1044962121573064870),(432,122060220457095),(433,12282388532),(434,12550823988),(435,12013690932),(438,76776087749503674897670348),(439,824251650810110004),(446,8560329705974398378119),(447,4686022487208985485344),(448,9335151503865624060082),(449,16442687540),(450,846777896022474804),(451,9002857885867223318580),(452,9002857885867223187508),(453,9002839868169239298100),(454,9002857882567748780084),(455,1044958823038181559),(457,1071986469256954001),(462,140203706245335),(465,8191322751510859112615),(472,1044958821964054664),(473,101717107875892),(474,101717107744820),(475,136901614297140),(478,81922609283100),(480,436899197540294678),(481,136901614297128),(482,106115288604724),(483,106115288473652),(484,2040001),(485,101716168220724),(486,122060220391571),(487,123708816728209),(489,2039908),(490,16711688345),(492,7084382990302365024309),(493,9150449853405433495605),(494,9150449853405433364533),(495,9150418326557834805301),(497,9150449853404493840437),(498,8523726907),(499,968380033293860894),(500,562985691240636436),(501,1044954974747459720),(504,1148539963723669556),(506,138001394286764),(507,7674683292164526555269),(508,1044958823239434373),(509,9408970008105223291046),(510,5829873724570430832665),(519,134155788370125),(523,38387859321715215682478105),(529,1819489987478298665),(530,8560329701575210754183),(532,37478951172067865758367772),(533,1071984270166999255),(534,106115557187636),(535,106115557081245),(536,217897093914335203098133413894),(537,9002853371271070253108),(538,139100906020916),(539,139100905914525),(540,106115557072948),(541,106115556941876),(542,139103590424628),(544,572023678968455193),(546,103915459944500),(547,139100905906228),(548,139100905775156),(550,864795044049289269),(551,562985690300915729),(552,9408974489714014150812),(553,8486371573100698853529),(554,56628540153878),(555,106115691282591),(556,140200686117036),(563,860288146021327007),(569,5172564142671518223299024740556852),(570,864796144030818462),(579,572025879400980509),(580,9002839860471919697972),(582,127557107720365),(583,1013430877068910796),(584,129757741850800),(585,572025875709927444),(588,1139516820946157727),(590,314470321433544560674248949791),(597,8523224525002509590663),(604,37782953708079925550268453),(611,999917328669024391),(612,8523364137141049639047),(614,8781713155606768435252),(615,70126220933327874010046517),(616,4686017983609626157081),(617,1044960472708284614),(623,76473560930493464069742644),(624,118211392823449),(625,108312969494662),(626,224306412503116),(628,9224362949183750496415),(629,123160135065756),(635,292766964819337257),(638,140203236540631),(639,562985691240636457),(642,61026586763311),(644,7564052382712339865754),(646,140204712960220),(647,1652882090032988199),(648,38387896242238706170675244),(650,309521583406448604964677025821),(651,69827377635407),(652,1134942843916689449),(653,2039872),(656,9002857885865209913396),(658,38388006922702049654726726),(659,7674561691126296838279),(660,8302025743298712887456),(662,1121523865464004758),(663,9408965503956914069638),(664,73751559374979630942552116),(667,9187325323304106098740),(668,77076954032733892203765910),(669,4612140917727437406249),(671,1967616585244835444633674426081297),(672,140204578554060),(674,7932924208295196221575),(676,7637672709877039988872),(678,5172559195142638352926123196817460),(684,4612231007314452406301),(690,151045309478398148029513392132),(693,1751949738842415122),(696,8264852992934283845665),(697,515042602433362833698198765704),(699,68726724984883),(700,4685941425714160394281),(705,79167588868105),(706,130857387671767),(708,29319882571365127322697757),(716,68725852823612),(718,441403896880578610),(719,123709957873817),(720,1801492083522560018),(721,1148524020469325969),(723,9003029042996780089491),(725,76775054655261157344133270),(727,896320791733747847),(728,1044961020786090036),(731,314470321470447072516348985383),(737,67294743390343628143016938562010685461),(738,37782916828106973918961700),(739,1139534415615680711),(742,1031427681042202664),(745,1148555359906357420),(747,38388006895680451286409233),(748,138553499295900),(750,5172628536712198137772878986551321),(752,631416521322206814367086944308),(757,139103322226893),(758,572024229798355023),(762,409875950441062425),(765,69824827285535),(766,76473265998777562860855348),(768,1148548762098712766),(769,123615912074395113385885721),(776,106115154313268),(782,7933045821429597528223),(785,1787976884513071108),(787,77077802650532322905292925),(790,8228216230858358964254),(793,77077544220446314779017268),(795,3800466176181878906905),(798,1751930493294796804),(799,85772107948053),(801,2039860),(802,1013430326641549469),(803,123709957595289),(807,216060880781411),(811,1148545463832068262),(812,118203875909655),(813,139101174472756),(815,255031667983396377978766172164),(816,118211594346631),(819,1062977070777794724),(820,1099005318040682629),(821,572025878998425653),(822,30239925592105),(830,26598766355973594994122774),(832,136904768413748),(833,562985691106377760),(834,8302025743298779676831),(836,77078282337941882249027756),(846,9002857885867223064628),(849,1013416029299187764),(852,77076658808251026444042385),(853,130857387614374),(854,1148544913472413903),(858,136904567095465),(863,1148544913673740498),(868,73752924452052736723288116),(876,85770296369245),(878,1139523418150256797),(883,1148557008100057140),(885,7563885733583007129735),(891,968387732492722311),(897,572010484896112671),(898,292764215905853465),(899,2068966730215651793863039443591174),(901,1148555359772344495),(909,5963285946135070703064830202789928),(926,140202162356383),(928,4612122919274396975136),(929,16443547700),(930,1135043461982748725),(933,562985690770677785),(939,140202430881951),(940,631411987850383259507547480116),(951,2576106208444461078851335917764640),(954,4612235510914550005837),(957,69825498406943),(958,995364245313331229),(959,86869942132791),(964,139104060407996),(966,436896997308620825),(968,1148541610709098589),(978,3246811622151467204613),(979,1148548761561579679),(980,216055242866692),(981,218254266122244),(983,213858904293420),(984,222652312633348),(985,3318039),(986,224851335888900),(987,860288146155643045),(988,1475820599486753849348),(989,3318025),(990,12684107808),(991,76473561164703735578198173),(992,127961124953726531000810619088274842501124),(993,140202632290476),(994,140203706032305),(995,1139534411454455953),(996,3318031),(997,3350799),(998,828757449729155124),(999,69827176439887),(1000,140203236368577),(1001,1837515932202229766),(1002,3318037),(1003,855785096552300596),(1004,8191322709174291718185),(1005,212942311331914636988925394948),(1006,2072696),(1007,3350807),(1009,1044962121573073032),(1010,3318043),(1012,3252517),(1013,436884902009765913),(1016,3252519),(1018,274853519207667371243443904518),(1019,216057927548972),(1020,14646976032994075500562),(1021,217707194990636),(1022,1786065),(1023,222105241501740),(1024,224854020571180),(1026,139103590383803),(1027,1148557007630098484),(1028,35738087759892),(1029,486445391383175204),(1030,8781690632659889864870),(1031,213861052039244),(1032,1918587496001439842308),(1033,216060075294796),(1034,220458121805900),(1036,67707741649871669006401568),(1037,9408911461862038290630),(1038,140202632118431),(1039,1783495277937418316),(1040,1139511872674177076),(1041,7932969247039242313863),(1042,127558852665510),(1043,56825417196149820548546612),(1044,122609975935006),(1045,3318085),(1047,8560329690577946796126),(1049,3252551),(1050,3318087),(1052,222657145061452),(1053,1824007332880343058),(1054,217709342736460),(1055,292758716737069073),(1056,1837518131762454546),(1057,14647264289761727758386),(1058,1004422578101125279),(1059,31435797894589808457883654),(1060,9408807852679108116639),(1061,3318097),(1062,4361233110410890187778998337069188),(1063,4612122919274195460125),(1064,12953534641),(1065,7932969247040450379935),(1066,3542193746400837730332),(1067,66497856775238581174181940),(1068,4575211414528773963804),(1070,9002857885867558862900),(1071,70126220933327874010955926),(1073,9334881264244320411700),(1074,3837377668281373466665),(1075,127008693756039),(1076,1134992872366907445),(1078,18135842856281024290144260),(1079,119861197504711),(1080,40546078726348824873525280700976234548),(1083,18135842856281025699545094),(1085,15503843504),(1086,125909181988997),(1087,8523595835),(1089,47832447205407),(1090,572007186361409558),(1091,1071984270032773325),(1092,103915527053364),(1095,76472860107331148657958965),(1097,864777999537676313),(1099,1148524020133707828),(1102,846777894210412596),(1103,8301823051074750234764),(1104,12819341489),(1107,1148518520964980788),(1110,9002839868169843277876),(1112,139100905914420),(1113,9408668240540165390388),(1115,828762948495392820),(1117,1022420481855488052),(1127,1144000075648450588),(1128,1022418281489924148),(1129,32989308690452),(1131,314470019275912677504122732588),(1138,1144031963700273247),(1139,968361341596360756),(1140,3247018792682598375431),(1142,1139516820878950452),(1144,1139548159778988084),(1145,1148557006153908276),(1146,4624934140076169104380334099824692),(1147,70126220505434224914259993),(1148,76473561092631299206938781),(1149,2039910),(1150,1148524020200898612),(1151,574473998380395573859582402582),(1152,1764713253186938012756388855562244),(1153,292763115857379348),(1154,963840147366273049),(1160,4685968447862754123823),(1166,2250741493063529701382),(1167,1148541614467506348),(1168,35737282355232),(1180,869298093518225460),(1184,67704494910301063121977368),(1185,16711360564),(1187,84122639843380),(1191,1044960471164190852),(1192,35738154688541),(1193,123159664599129),(1194,689131017068421254),(1195,70124486700667223738982452),(1196,999917328065290387),(1197,8523849822),(1198,6383316631413488566420),(1199,8523595859),(1200,10268852361),(1201,1148537766177005772),(1202,69827377766431),(1203,3691421703),(1204,2028384578034299038793861311807492),(1205,631419546256333135841051639974),(1206,140203706269907),(1207,69826370789398),(1208,69825297047574),(1209,1013432525530955935),(1210,123710025072799),(1211,423386749323337750),(1212,3691421718),(1213,47832447229983),(1214,1148557009912430812),(1215,69827377725500),(1216,8449437548706731819060),(1217,87421443301508),(1218,123709488226454),(1219,855785096552194183),(1220,15905816676),(1221,8301863596116719902856),(1223,495453140528439366),(1224,1148557009576755388),(1225,314474552710811219017844637725),(1226,455608181404255965171851526174),(1227,15101313244),(1228,9408979012007419437108),(1229,4464548966684452061216),(1230,140200551743647),(1232,140204511649982),(1233,9408636702147627589684),(1234,9408839377876499554457),(1235,1139544861513105604),(1236,127008023134358),(1237,124809469681862),(1238,1139536614906896436),(1239,139102919041076),(1240,7932928701997742448692),(1241,9408979025752925774012),(1242,122060220391559),(1243,140202162249863),(1244,6789122479187865673780),(1245,869283249036443676),(1246,828750303037956231),(1247,85771907293237),(1248,212942311368808125136680042500),(1249,563017579560869933),(1250,574474001738247997907828793497),(1251,15101296800),(1252,30240126828564),(1253,139103590645948),(1254,139102986403940),(1255,16980549684),(1256,3320765255823988736044),(1257,1139511871331786804),(1258,118210855846020),(1259,77076068480920418014887988),(1260,824254949345116212),(1261,9408708773486836048025),(1262,1819489987679600669),(1263,9335115471769801638038),(1264,140202833862860),(1265,1031424930250530868),(1266,855784545856962612),(1267,1148557009107083447),(1268,572025878662783005),(1269,86321931657268),(1270,84122639171612),(1271,127557107761288),(1272,105015844151461),(1273,139103322087612),(1274,139101979771037),(1275,76473819184913245789143092),(1276,1139511321576022068),(1277,9408663730891948998708),(1278,140200551833772),(1279,88520954478656),(1280,17282053251290176384138363648153427986),(1281,725163659088871452),(1282,76472675126447617643716628),(1283,1013428127349784711),(1284,1013428126947205273),(1285,8523620443),(1286,1139541563179573456),(1287,950360688727212182),(1288,130305886830728),(1289,1148541613997547673),(1290,32989040254996),(1291,824250001542791220),(1292,76775792385399869672685620),(1293,9298230997419579539653),(1294,1013424278723928224),(1295,77078356052838589326934068),(1296,1040432130579152948),(1297,572008835628851222),(1298,9408623198495705374772),(1299,118207768879236),(1300,84122774044702),(1301,824242854582861956),(1302,100615582834820),(1303,4464548966684451979286),(1304,1022420481855356980),(1305,4462585730052564090721055274074164),(1306,47153752236140336288874524),(1308,563017029805056045),(1309,720660063086346385),(1310,869295893421146257),(1311,136901613223960),(1312,707149264137011332),(1313,86321931657350),(1314,828746453202690069),(1315,828750302903738501),(1316,6789226065828391362711),(1317,79169199677481),(1318,1148557009979285661),(1319,127557107744904),(1320,711652310518341665),(1321,572025878998425660),(1322,4095636601008770613294),(1323,140204713033950),(1324,31133160660864922755940356),(1325,2140029502323630850052),(1326,9334881253798960111668),(1327,3579091737048506802245),(1328,32989040255012),(1329,136904768167988),(1330,4685909892270431813702),(1331,1139531116677685405),(1332,1139538264443338957),(1333,3691421734),(1334,463926291520200745),(1335,127556637565063),(1336,396364599655473159),(1337,77078024029469556937703596),(1338,3837377660034230853670),(1339,7121271975400315388054),(1341,3246919721187176292374),(1342,1148557008703840308),(1343,8781695134059420057773),(1344,130857454665901),(1345,9335178530961013309619),(1346,69827176357919),(1347,9408668240540568223894),(1348,30240126844950),(1349,130857454641328),(1350,1044961022799028276),(1351,1148545463832027319),(1352,1148557006959206557),(1353,9298230997419579277484),(1354,77077212197062438848536726),(1355,3579064689608527888401),(1356,314473343748102608295335100441),(1357,68727664648261),(1358,7010591510958058078358),(1359,292763116058705949),(1360,1148557008704036916),(1361,140204712960052),(1362,1139540462862049332),(1363,495453140528062502),(1364,1581176),(1366,139102986289204),(1367,604170356326697856800236478516),(1368,8523595827),(1369,8117414155484079988869),(1371,30239120154649),(1372,31435871780665638412476448),(1373,1044960471835836614),(1374,855784545185898548),(1375,140204713033918),(1376,62870636653085369849487502),(1377,7121289979352054923316),(1378,396364600662482966),(1379,9408965508355497320607),(1380,3246874684091592286213),(1381,563003283292266521),(1382,563000534983155732),(1383,7674624745370176069774),(1384,63475357754257671850197139),(1385,1148548761762881695),(1386,1824002384541089808),(1387,1013431975908450337),(1388,614076294640225621443714646069),(1390,436884902009708561),(1391,7084252354570109820981),(1392,828762947891413044),(1393,9002835359620735737908),(1394,113260906135695),(1395,631424981736656540999529054230),(1396,702645114888167556),(1398,7674633752569565028488),(1399,1144019871287582878),(1400,66497856833787026402869393),(1401,16712114228),(1402,722987208486467894123423760388),(1404,127008694296791),(1406,7342632904283420532788),(1409,63777921358638847949439028),(1410,86867257270295),(1411,1148555359033942175),(1412,16712106168),(1414,7342632904285098229892),(1415,38387490413869084560539692),(1417,139103590695076),(1419,828754151395762311),(1420,69827377684511),(1421,869299194036609184),(1422,8301863596116719902868),(1423,1013430876196315289),(1426,1148524018590228532),(1427,1013428127618302111),(1428,123709488226464),(1429,1013424279126270109),(1430,1013430327111319709),(1431,1071983720074371111),(1432,69823804758733514997432407),(1433,127008962355252),(1434,828750302635278469),(1435,4021840609816753848364),(1437,983142),(1438,8301967182756440096913),(1439,71939609487087990285262993),(1440,864776898751242272),(1441,238718270792998917),(1442,1139534415212847257),(1443,423386749323370515),(1444,1071984269294420144),(1445,855784544783220788),(1446,819750800968704151),(1447,8449622213886458642565),(1448,139105000005820),(1450,9408911461310067622054),(1451,648587070180499485),(1452,123709488111775),(1453,4564074523098005924568261659533341),(1454,454896551404675113),(1455,130857253478576),(1456,1148541614467629206),(1457,127008962699430),(1459,6789226075723526119559),(1460,906210194384796718875747663942),(1462,67102135271649454511538321),(1464,1013431975707664541),(1466,140204511314031),(1468,140203236507838),(1471,495453140528439334),(1472,1148541614467727510),(1475,544992186539229222),(1476,8781650092015765151889),(1478,127008694124680),(1479,2040052),(1480,139103322226907),(1481,292766962805825557),(1483,127008023117957),(1484,140203706007731),(1485,127008962633926),(1486,8523849838),(1488,140202632208556),(1489,47832447107103),(1490,1148544913472061599),(1494,125355601207437),(1495,35737684934685),(1496,32946549349750620708782124),(1497,2109620692289712716710386317246500),(1498,1148547662855143593),(1499,77078356052838589796892830),(1500,824242854582960260),(1502,123709823836367),(1503,1148544913740587177),(1504,9408708773486836031641),(1506,8707908152265479807098),(1507,122060220588167),(1509,1040453574142902404),(1511,140204712779966),(1513,752191854459879465),(1514,138003139313814),(1515,3246811622151735681029),(1517,3579082731499056005151),(1519,1139541010806202527),(1521,292766963879583761),(1522,572008833413799961),(1524,25993897505195122300600324),(1525,69827377872990),(1526,9408974512256620175567),(1527,1824005133320118278),(1528,3691192339),(1530,4685909893919765954589),(1531,1148557007630352543),(1532,9335092863051082571796),(1533,66498484090639526938181777),(1534,140204511314095),(1535,396364600662482969),(1537,37479061866046405432672284),(1538,67102393472023290447011975),(1539,7674633752569565028492),(1540,140204511191199),(1541,1026918033095172228),(1542,1148538315932745878),(1543,30240126918697),(1545,35737282273297),(1546,3837386691973973729321),(1548,140202162667727),(1549,1004420928229703839),(1551,8254840870),(1552,122060220809239),(1553,391843407506776071),(1554,7674638256169058181253),(1555,4575283464424686755886),(1556,869282699684225159),(1557,98531513050719486512644174),(1559,56628540227631),(1561,982941922646356913473246666773),(1563,30239925461017),(1565,2089231806845254059076751081005060),(1566,779210707002597512),(1567,3837386686477556654159),(1570,68725651243067),(1571,53330676359185),(1573,1040453574142976132),(1574,118209782145156),(1575,69827176046639),(1577,140202431144134),(1578,722988418740655753939327975428),(1579,563017030878896181),(1580,981886983952621719),(1581,123708950970527),(1582,1148557008771539137),(1583,9408708775685859303581),(1584,549710363109187388973622886534),(1585,222656205463556),(1586,4575283472122610548780),(1587,140203236532443),(1588,7932969247039242313876),(1590,69822679752751),(1591,140203236270257),(1592,1013428127752511641),(1593,2140043014223769698320),(1594,2361444477154332344336),(1595,15369609392),(1597,405368501919383568),(1598,342311506039324676),(1599,127008492937426),(1600,572010484828921881),(1602,999917328870596761),(1606,6789122481387425898629),(1607,1148557008100057247),(1608,12885393440),(1609,7932991765588678590617),(1610,16711983288),(1613,828750302635262087),(1614,468430990793433129),(1615,62870636653085369849487496),(1616,68727664549933),(1617,4058752127208774164559),(1618,139103322202271),(1619,1148545463832150192),(1620,486445941273698372),(1621,3579064714900986667039),(1625,130857722839121),(1627,423355959239417875),(1628,129757943177392),(1629,4612122917624928198688),(1630,15101313184),(1633,4612122915975123410969),(1634,3246865665347264126998),(1635,3579064696205866115094),(1636,140202632265903),(1637,1013431976714281105),(1638,15503999183),(1639,1148545463832297679),(1640,140204511650014),(1642,140202833731774),(1645,549493036447866899),(1647,1044962122244219013),(1648,1148548761964232863),(1649,140201625632927),(1650,1139538264174674096),(1651,140204712517791),(1653,716156463458975889),(1655,30240126787609),(1657,3579091739248066830367),(1658,35736879628305),(1661,1013428127484444822),(1662,140202833338513),(1664,53330676416543),(1665,16980582632),(1666,1139538264443338916),(1667,118211594215559),(1668,1148541614802854045),(1669,123709689569486),(1670,292763116192899092),(1671,58337607600936672474431647),(1673,139105000005852),(1674,35738154672153),(1676,1031448024155627655),(1677,140202833797280),(1678,35738154688537),(1679,1148541614803312848),(1681,1013428127551135879),(1682,125909182128261),(1683,720660063086346249),(1684,42373970163505269163197417732135321758),(1687,127008022667411),(1689,7563957791726800871560),(1690,4464575992129231691817),(1692,140203303493808),(1693,139103590424764),(1695,53330676514845),(1697,968361891083747463),(1698,3579082729849721454623),(1700,127558449922184),(1701,968375085693083783),(1702,828762947488784519),(1704,9408708772936409096342),(1705,70126220505421030842097719),(1706,123709756727446),(1707,2398315442904628437009),(1708,1144037465621373086),(1709,4612122919274195181597),(1711,35737684926493),(1713,9408663734191356371094),(1714,68723839246368),(1715,1067480670338154694),(1716,3468384250457051414550),(1719,8301958157414907936913),(1720,53330676514841),(1721,8818588628804915822788),(1723,2535600813079015723810575825969174),(1725,727940178971584252433408524294),(1726,711647912471830561),(1727,1148557009173799084),(1728,423386749323370518),(1729,62870046294216368882516103),(1730,1148557009576771804),(1731,4464548966684787662880),(1732,3247018799279601066009),(1733,62266801009150399167463567),(1734,999917328065290393),(1736,3837215523848763613189),(1737,563000534513369133),(1740,572023678968258585),(1741,68723839066141),(1742,9408852905718818726041),(1744,86867928932439),(1745,1067443828376248418),(1746,140203236565207),(1747,1044958821762605192),(1748,3246919713490326421521),(1750,8560302678328582004868),(1751,140204712976574),(1752,130857387729111),(1753,3320801288470640820242),(1755,140200484135007),(1756,77077802650529023699435670),(1757,572025879535558743),(1758,8154005869467156537376),(1760,139103724937380),(1762,9408681751889541693606),(1763,1130531065322324095),(1764,140204712665277),(1766,53330676514847),(1767,38387859321730061237231641),(1768,4685909892270431789088),(1769,9372008966515296960686),(1770,139102986404013),(1771,1139538264174731440),(1772,123709957546129),(1773,139101979811997),(1775,1013406683718885509),(1776,544996034964398118),(1777,544994935452770340),(1778,1044960471164297352),(1782,56628540252201),(1783,178128199131140),(1786,405366852517666820),(1787,454892702778163205),(1788,3837386660635610390535),(1790,123709823361169),(1792,396364600662237203),(1793,33539064520742),(1794,4685941425712012869679),(1797,1148541614467260561),(1798,12483698833),(1799,423386749323124755),(1802,47832447107091),(1804,572005537026596895),(1806,67103315957858958371430554),(1807,76473782561670216627486877),(1808,9408852905719624155286),(1809,1013431975707672733),(1810,69826371084375),(1811,1013428127350055059),(1813,38386900045993434027507756),(1814,3247018805876670799880),(1815,436900846807654432),(1816,8265145769249180598430),(1817,8707908082439041810464),(1818,9371954918371362455710),(1820,1639378441399214124),(1821,9371990951015598104741),(1822,299611715862578624195939508249),(1824,139104194724045),(1825,4686017983609291030598),(1826,869299194304897169),(1827,4058752127205888040982),(1828,122060220588179),(1830,454892702778335252),(1831,9408884439714182652111),(1833,85765463941141),(1835,7933050317332106633369),(1838,123709756670112),(1840,544994935452770372),(1842,9408965508355497320620),(1843,15369609380),(1844,47832447229977),(1845,140203236565158),(1846,4464548965035184226333),(1847,7932928714643804045465),(1848,828750302635253896),(1851,396334361072549893),(1852,4464575966839121977352),(1855,454892702778236933),(1856,3468384250457051414553),(1857,69827377856604),(1858,117655865073689),(1859,123615912074388515712081940),(1860,7932928714642595979400),(1861,8191322728968857239697),(1862,35737349382169),(1863,69825297047590),(1865,1842007985816510510),(1866,3984965149814423920645),(1867,8560329699926614417553),(1868,53330676416537),(1869,7932955736791659626649),(1870,69827377856572),(1871,702640713217089569),(1873,35737684910105),(1874,8523409190179820527769),(1875,454896551270432809),(1876,2089231806845364757556692634509333),(1878,3320801288466613714948),(1879,68723436593188),(1880,3959873574),(1881,164713781448921217495415998474877667442694),(1882,4464575992130506661895),(1883,140204176163038),(1884,17531453724441157293981700),(1885,9335178530961617551548),(1886,3246865670295267778565),(1887,68726724976693),(1889,563003284097769497),(1890,123709823869143),(1891,30829748429675369062522886),(1892,4462635249165255850931743397904516),(1895,549710364216100122533347262567),(1896,140203236532417),(1897,554003234286264358),(1899,436897548205482015),(1900,1130534363857469606),(1902,3247018792682128572423),(1903,1148557008301383839),(1904,3800421122591875735577),(1905,3247018805876670799892),(1906,562985691240636452),(1907,4686035993059998187599),(1908,1148541614802854033),(1909,1148544913673478303),(1911,563017030409134125),(1913,123709890871453),(1914,31435318328795581733175303),(1915,136345952133145),(1917,626471413061253009550160543838),(1919,3726535066004918345748),(1920,1382787770408599082056113748656015446624059398),(1921,454899300049461268),(1923,7010591510957521100935),(1926,5608458752490387791896),(1927,139103590686896),(1930,441397847553171511),(1931,9408708772937214402710),(1932,29139474259987),(1934,7121271975400583823510),(1938,1013398437112299536),(1939,292763115857453076),(1941,134155922612429),(1942,17531453764973553806098438),(1943,140203236565190),(1944,139103321694361),(1945,139103322218524),(1946,7121267459154894831764),(1947,139103590449316),(1952,238715522013962260),(1953,68010268698597895616839708),(1954,77077101530108245583274134),(1955,106115557081140),(1957,123709689569484),(1959,1148544911861424294),(1960,129757943013552),(1961,720662262310944901),(1964,140202632143007),(1967,1044962122311065735),(1969,1819489987679658030),(1970,563000534983155748),(1971,702645111263600673),(1972,468430992873914404),(1973,3246771085906328821767),(1974,105015642783903),(1976,1139536614907035805),(1977,11878801440),(1979,454899300049502253),(1980,15503843494),(1981,941305654743334944),(1982,123709756547225),(1985,100615985488004),(1986,4612082370932415651865),(1987,1013430876330262687),(1989,572024227247915055),(1995,824244503850426503),(1997,1044962122311000230),(1998,4464503909244010176532),(1999,572017632728244265),(2001,8781663611061588770958),(2002,8523726899),(2004,1013431976714248337),(2005,140204511649887),(2007,139103322218702),(2009,716158662817661060),(2010,1035927981732978822),(2011,76775497453693314849685697),(2012,1148557008703971487),(2013,70126220757663846895968406),(2014,1002758031399067142268909568004),(2015,37479061866046405432614940),(2019,3579064689608527872017),(2021,18135842856279375626797062),(2023,2040037),(2024,70126110189806989656260740),(2025,572025875844210733),(2026,140204712845519),(2027,1139541561568633005),(2029,74053827750395782869803165),(2032,139103590703292),(2034,76471568700152851494854813),(2035,5071174386037333283627667467509910),(2039,140201625485471),(2041,1148557005885464733),(2043,8264843959344669401113),(2044,9335151509363181977757),(2046,824246153252077713),(2047,3579082729849721724959),(2048,8523224525002106986646),(2049,19647295310230786880356356),(2051,140201625657503),(2052,1013430876397346969),(2053,1139536613564719249),(2054,562979093835259945),(2055,1004404982089474194),(2056,4464503914741501206548),(2063,123708950962329),(2064,1139544860908699805),(2066,4706088545150464472125831502962724),(2067,1130507972356915350),(2069,572025878662840349),(2071,127008962781399),(2072,3246919713490326437905),(2073,1076416942568824873),(2076,140203236565127),(2077,1022421581367271574),(2081,86867257516085),(2086,3247018799279668142099),(2089,138003138920575),(2090,139104127500494),(2091,9408911461860494532791),(2093,127008761110703),(2094,7674566190327676338225),(2095,130857723101233),(2096,138553499295951),(2097,15053106167432971141196),(2099,292758717542432797),(2100,1842001386330562566),(2101,1002758030144688545256525856774),(2102,19647295278696244109811718),(2103,1040449725516931225),(2104,3800452665933490757639),(2106,11878801468),(2109,9408965499556921270423),(2110,9408961001457536655543),(2112,70126220901799928511389849),(2114,1067421839351357493),(2115,8117504253867792375948),(2116,292763115588919313),(2117,711647910324084761),(2118,139103322202327),(2119,139102986444973),(2121,436884901539864605),(2122,864744458326106141),(2123,16711606425),(2126,88521223381008),(2127,562985691106394148),(2128,4021822604766240948252),(2129,1148557009174143191),(2130,68723839074333),(2131,140204712960188),(2132,67103315912816914783772817),(2134,7121289991448763343008),(2136,257507245719818253582884552710),(2138,4612140932571314167849),(2139,292766963879632913),(2140,31133566534277138246606880),(2141,127008962699471),(2142,1144041864137384101),(2143,120410952949910),(2144,59927746158624),(2145,1044962122512515238),(2146,6936696433976968110220),(2147,562979092895604761),(2149,2072825),(2150,35736879620113),(2151,127557107581101),(2154,123709823328401),(2155,69827377766487),(2156,7748474768760792842387),(2157,8117504253867792375965),(2159,33539064520726),(2160,257522661332024471749386666000),(2162,4685909892269961633817),(2164,572010482681241625),(2166,55616491349509744580001820),(2167,968375087236694163),(2169,29319698045375944864243734),(2172,17282053283477524173759479856704430086),(2176,140202430939295),(2178,2029380564179484909574),(2179,119860056588424),(2182,50512448813203952637728450889788850181),(2183,140202833338521),(2184,1785067467846303084229401782566916),(2185,8302003220901925413017),(2186,140203236270263),(2187,17115636080498864369003090091779997714),(2190,3468384250458057990169),(2191,8781695140107338227888),(2192,1148544912532709545),(2194,47832447107097),(2195,405366852517666837),(2197,138548934877277),(2199,2535571094356827459098052686889001),(2201,100062470774825),(2203,119989134471436037181874199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728370 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2762045c1010a41 0xd4495416b828a 0x327c51240359286 0x32151caed1346) (w 0x4d41e3821b1936 0x5da09ac3c70436 0xf1c10d8135113a 0x1c8c3978388826b)) (q (w 0xc6e1138b248613 0x7a410d8d4511b1 0x24948958035164a 0xc6c01a857512a6) (w 0x1ca41e3874c8637 0x116e29b892a87a3 0xf4622d83d11255 0x6c41e388f30635))) (q (q (w 0x81431a41b187a2 0x1db449289532256 0xc6e6d08924840b 0x24aa1e8c6b511d5) (w 0x3864483445b840a 0x24bc01a813511b2 0x31449541358362 0x4d61ea81350363)) (q (w 0xf5401a858f1255 0x11e44a9893e88f3 0xf5401a8575026a 0x1d0c3518c0a826b) (w 0x127c49c83650712 0x2b0c09a8235215a 0x9dc3144135878e 0xd42ba8b2504ef)))) (q (q (q (w 0x167c11a843b0cb6 0x4d41e382231efa 0x1d9436f8d288713 0x332437a8bfd03b6) (w 0x177c22d41db992a 0x11640508cc903b6 0x10ec01a85751e8e 0x4d432d892d0872)) (q (w 0x21441e389db0712 0x5da050c135085a 0x76e11883c7010a 0x86c7a384571635) (w 0x8c609a8439078e 0x76c49288e50409 0x2841c4843b0462 0x196c49680350aea))) (q (q (w 0x40ac4a641db826a 0x100c0ed893f1196 0x4d432d892d0876 0x2861e480a10712) (w 0x184209ac1af1255 0x3df413b41db846a 0xf1c3c782230b3e 0x2411a89eb0aea)) (q (w 0x28401a81db120e 0x76c592892e83b7 0xf540d841db846a 0x81686b892e8363) (w 0x156446c821b164a 0x241c4a98015125a 0x6c449589ed124a 0x28401a857507aa))))) (q (q (q (q (w 0x1cc475403583b6 0x2861b184aa80e7 0x23aa0d8c5cf163d 0x1cac66841db858e) (w 0x88e276861b1c9e 0x2ed489086a70a06 0x8c6376839d18de 0x1cac2c68b4d0d1d)) (q (w 0x33444b6846308be 0x1bb430d84c516f2 0xb1e3e884ec84ef 0x1bb4118839d04ee) (w 0x9de0958d688463 0x2ffc1cd84af03f9 0x12fc4d541fd8246 0x3dcc545438989fa))) (q (q (w 0x10b612385c4878f 0x27ea22dc3bb1d35 0x187c3cd4479828a 0x3a4c240449f8ebe) (w 0x2b47d945039242 0x90a290c1e503c2 0x15663c985378a46 0x33a2e2c7191562)) (q (w 0x17964b380cf8032 0xa24444461792f2 0x18a61d98363074e 0x111404b90c505f9) (w 0x7b446c42fd85aa 0xb4c12b81071182 0x26e40064631876a 0x4dc1b781e90d47)))) (q (q (q (w 0xed445386311166 0x18a446046319156 0x38c0b682c1074a 0xd8c084825d00fa) (w 0x2302071c3b503d2 0x4dc08089e513ae 0x38e1b780e3001a 0xb0610181ed1119)) (q (w 0x22ac453863101c6 0x285c58b829c81c7 0x1a8a1b7c3b513b2 0x22341b78141026e) (w 0x229c0f4820303da 0xe9607188ab076a 0x229c45c8a4906dd 0x26e444a436f876a))) (q (q (w 0x18a60fb83b5145a 0x7a407183a506de 0x134876436f9156 0xdbc4ec8a17053a) (w 0x22ac1da80e3074a 0x7cc46c40e383d2 0xe9688084ec86df 0x11c43098cd516e2)) (q (w 0x2364071820d124a 0x7fc46080e303e6 0x18c677580e381c6 0xc2462c82d50ba5) (w 0x41c4448bad0366 0xd8c1da89eb05ae 0x155c84345d381be 0x278428485cf013a)))))) (q (q (q (q (q (w 0x11a43cd844518b2 0x1a3c5aa872b13fa 0x174c0ab805500ae 0x38c0f486ed18ce) (w 0x255c57140578c62 0x3d3c3538725161a 0xa441d98363177e 0xe1202bc0e300ae)) (q (w 0x11bc4fe888912ba 0x2eb41c24157873e 0xd8c16b8889218a 0x142606c863301be) (w 0x3bcc37c860f0f45 0x174e43881b70e46 0xfec25e8e2309d9 0x22921fdc7a30eca))) (q (q (w 0x13b46b788931e1a 0x1bec1fd86050c1e 0xe842e984451112 0x38431981570a12) (w 0xd8c02b80d9026e 0x38c06f81e908f6 0x7b445240578c62 0xff445140d983fe)) (q (w 0x7a431440d981b2 0x386318805701b2 0x3410189b91119 0x55e06c81e9146a) (w 0xed4255813701c2 0xd8c1c8805701b2 0x15e31880e30f1e 0x66437c87670f45)))) (q (q (q (w 0x25442b81b31de6 0x222437d87a081c3 0x7cc45540e181c2 0x3821d0c057028a) (w 0x422c08582fd13fa 0x3641d088a5001a 0x514305814b02a6 0x38c0f4863100ae)) (q (w 0x23740f988ae80af 0x3660a2815114a2 0x15c070c20d1249 0x11a40cc414b9156) (w 0x2eb471881b30602 0x41c18488f520c2 0x27ac16b86331112 0x229c1da813713f2))) (q (q (w 0x37c0f483630296 0x36602b80d901c6 0x52e10381fb1171 0x52c4a081ed1189) (w 0xe440ac88a70297 0x66606c80570f1e 0x6647b38ff7115d 0xdba02bc05701b2)) (q (w 0x36645580e31dd6 0x364070c0e11155 0x22640fb894081b3 0x17542808ac11afa) (w 0x257483085a915ca 0x27ac0838a3313e2 0x7a41c8814b13f2 0x229c0ac8a210f1e))))) (q (q (q (q (w 0xed43eb8a1713b2 0x15c06c89fb05aa 0x27ac0b8414b81c6 0x7b40ab4199876a) (w 0xe4458180e91182 0xd8c25588a70f1e 0x15c06c8199076a 0x3a623d81e901c6)) (q (w 0x251c0748c670329 0x27ec16a814b0332 0x36445383b50956 0x7a41b180e300ae) (w 0x80c03c888c80af 0x222a06cc8b9001a 0x7b40fb800d00f2 0x326c0bb813701b2))) (q (q (w 0x230206cc1e902e2 0x3e5c0ba806f0582 0xed40f480d9128e 0xed40f48d4c81b3) (w 0x3a44a38b1c81d3 0x2c7206cc3b501b2 0x3a606c89eb076a 0x52e44a81f711b1)) (q (w 0xed40abc1e902e1 0x52a0cac0d913d6 0x3a40ca8a2d00f2 0x3644f581e902ee) (w 0x35f42b840d9876a 0x4dc00689b901d3 0xed40f4813d0282 0x364492414b81b2)))) (q (q (q (w 0x55c10389ec81b3 0x3661da814b01b2 0x23640f9814b9156 0x5345b38d8282af) (w 0x111404b8827001a 0x6ca0bbc3630f9a 0x65604a889d03a6 0x2540ca8c071111)) (q (w 0x5340a383bd001a 0x66c0bb8f6d0fae 0x5de0268d82812b 0x7a444a85630129) (w 0x364455820902ae 0x25406c80e0812b 0x3860ff88c0812b 0x25606c88ab012a))) (q (q (w 0x36606c80e11155 0x4152070c7c71129 0x23c45528f870ec2 0x65606c85d103d2) (w 0x215a0ccd0bf09d9 0x74e2908b6d088a 0x222442b81770019 0x74c4ba8099180e)) (q (w 0xd8c1d78b3d1de6 0x3bcc0dc41778ac6 0xd1c56781a103aa 0x11b47b68889012e) (w 0x3e0c0bb40978ac6 0x25d204bc09710ae 0x6a4057889f0132 0x60c08181b6815f))))))) (q (q (q (q (q (q (w 0x2cf42764097812e 0x3db40574103829a 0x2be2b184451112 0x5360f1839f03bd) (w 0x61408183f70019 0x2b3c0a68f6d0306 0x256c2ef84ed0162 0x17242e7892d125e)) (q (w 0x6542b180af012e 0x15c0f4809501b2 0x24940a58209112a 0x15e0ab814b041a) (w 0x2562ae86af1419 0x25e0888271075d 0x2be4968f85120d 0x269a06cc75f1365))) (q (q (w 0x16643a041038e7e 0x53635e88ea8297 0x13a2028c05103b1 0xed405041578ed2) (w 0x5de10f8c288143 0x2b420c2c2130dd5 0x186c3564147828e 0x68639c8d84832b)) (q (w 0xcea0d4c9cf09bd 0x118c5fe41b988c6 0x766225833883a7 0x8820efc3b515f9) (w 0x105455741e3806a 0x8862ca8cc683ef 0x73a160c3031221 0x1a4c5b441cf882a)))) (q (q (q (w 0xce63aa8f8a85fb 0x11ca19dc2151fb5 0x84c2a6436f8426 0xe863c085fc873f) (w 0x24021fbc4b10a49 0xb840d14245848a 0xcb6326832c85c3 0x1c8c45683f50611)) (q (w 0xf5c47543098e5e 0xfd635d88ea87af 0x23aa19fc33f11d5 0x96447543418682) (w 0x95e12b88ea84b3 0x23aa19ac33511d5 0xd2c47543498692 0xfee35888ea8697))) (q (q (w 0x23aa1fec6a111d5 0xee447544638d4e 0xf161e288ea8773 0x23aa1a6c34d11d5) (w 0xcdc47542b5856a 0x20e04188ea866f 0x23aa043c08711d5 0x1f447540898112)) (q (w 0x1de03b88ea80fb 0x23aa12ec25d11d5 0xecc47543bf877e 0xa2614488ea8767) (w 0x23aa145c28b11d5 0xa4c475428d851a 0xa4614888ea8527 0x23aa12dc25b11d5))))) (q (q (q (q (w 0xaf447540818102 0xade15b88ea857b 0x23aa15fc2bf11d5 0xf2c475428f851e) (w 0xae615c88ea8797 0x23aa161c2c311d5 0xb1447542c98592 0xa6e150829a858b)) (q (w 0x9aa14ec2a10539 0xa84134426b8542 0xd46150835084d3 0xf8a1f0c2a107c1) (w 0xa841ef43e38542 0xf6615083d887bf 0x9ba150c2a107b5 0xb7c33e426f822a))) (q (q (w 0x2f6a1edc4830902 0x115c19d44738b6a 0x12ae1a582c88677 0x136226fc2910d15) (w 0x1b943c944e98112 0x2240a684d88a13 0x114e22f84528a43 0x2f02292cb99074d)) (q (w 0xc4c14d454d809e 0xf5c1fa87508627 0xa441dc83ac8ae3 0x1dcc32e459988ba) (w 0x16a61bc837b0e3a 0xeb424a8289085d 0x12561dc815108ba 0x3bd22e9c2090901)))) (q (q (q (w 0x17f61ba88470e3e 0x1eac21180ab01d9 0x21d443b80ef0f62 0x105430188e91d7a) (w 0x180e6278c7281db 0xe6c1ad83070b89 0x1d543c98eef072e 0x249467e88948b8b)) (q (w 0x9da314c92f11b2 0x43bc006427784e2 0x12aa012c025057e 0x2240ed44ab8772) (w 0x15743f14631877e 0x1a861df8e6e8c67 0x118a351c28f0019 0x1cac343868f0536))) (q (q (w 0x98a353ccd10dda 0x42e39787230216 0xb62131c3c5092d 0x324a356c341066e) (w 0x1ac652184c1051e 0xefc044814502e6 0x2240a684da8d6b 0x58604781608d6f)) (q (w 0x1aee491860d11b1 0x1260658049018d 0x5d235ec905125d 0x3236fce711772) (w 0x24a2375c6df130e 0x1ccc59846f98072 0xa4451181110756 0x1c66039800c8df7)))))) (q (q (q (q (q (w 0x31a459a88231481 0x1d060a283bb044e 0x31f23a6c11112f1 0xa723b3c699064a) (w 0xdac87783a908de 0x22403a800d1a5e 0x11be0a2817300fe 0xa720c4c18921b1)) (q (w 0x2dd46f0436186c2 0x354478b82710e5e 0xa4c346476988be 0x341c14f44c38986) (w 0x1c3c819814c8d1b 0x3e9461b47718e26 0x1e0671d82688ee7 0x283a074c34d01d1))) (q (q (w 0xefc0a2906f0522 0xb241b486ac8f37 0x293a350c3bf0d42 0x3a3a3d6c4a50d5e) (w 0x1f1e13c87d90bbe 0x1f4613883210591 0xe123ebc0590539 0x76a3f1c10904ba)) (q (w 0xb223f6c2cb1f6a 0x1ede1d683ab0f6e 0xda41d6828905b1 0xb2a411ca8713fa) (w 0x97c4c048278682 0x17f612385fc905b 0x215e14884630591 0x3c5a42dc69914e9)))) (q (q (q (w 0x6c4e4487186d6 0x1034122401d803a 0x234a446c9c9142a 0x14742be489d881a) (w 0x4dc438457f8afe 0x227e69382b090e3 0x2cda451ceb10845 0xff486148a589f6)) (q (w 0x1edc0ed43fd8522 0xe9c45082c2915b 0x232e3728b9c915f 0x41c2288c7550a21) (w 0x40a469c5910bd2 0x18463a48dd8ca2 0x3c475c8a75055e 0x19b420e840b220a))) (q (q (w 0x39fc5ae82471c9a 0x15414e441d86aa 0x21441a28dc514ee 0x117c24b81b90696) (w 0x22c4280870a892f 0x1d7c36980d90f06 0x6346c24851939e 0x18542e58a67176e)) (q (w 0x429c6e4891691cb 0x125e1dc849691d7 0x1162477c2590589 0x1b447e8445984ae) (w 0x185460687c30096 0x2c00389d509da 0x12aa005c7010dfe 0x12e03b814d051e))))) (q (q (q (q (w 0x130e0a686ed0985 0x13416c82570595 0x11475346ff8516 0x1bb414e40458ed2) (w 0x3c5c39781d30f3a 0x1c0622f845b028a 0x14923b4c2570585 0x3e6a292c6f50512)) (q (w 0x3d42479c463051a 0x9e455348f5829a 0x78e0ef81e29203 0x282440683150169) (w 0x13147d18dd9098e 0xcdc37e40b58c12 0x53447a8709062b 0x3f5c1a8870e898f))) (q (q (w 0xac483480d8dfa 0x2e82004c9170012 0x944480402b9baa 0x3f846824251993a) (w 0xe861fd825f0742 0xfec36883410e25 0xfec12f866691eb 0x263c28782fc8ccf)) (q (w 0x1a6c44342fd970e 0x1a2654086888a1f 0x1e7a488c6ed194e 0x15063058cd50a82) (w 0x1b84088896d1c41 0x3274480839b095e 0xb0a49cc60b04f2 0x2a2c7a546ff8dfe)))) (q (q (q (w 0x319c231834b194e 0x154710493b8dda 0x1bb44b686a70d1e 0x1563058cd10e56) (w 0x1a3e2ab86d70e1d 0x15602a84c509da 0x13164a48ded1225 0x13b2353cb2909d9)) (q (w 0x8d45948b2d0362 0x192428584ec8363 0xb0a285cb291cba 0x2c2a0829f0916) (w 0x182c3e1848d05ea 0x1bd469c8cb91da2 0x5342ae834b0e22 0xbd601089068017))) (q (q (w 0x1992245c4bf1acd 0x150639f86db04b6 0x1cc36dc07d0019 0x1edc12c86a28f87) (w 0x1a8e09e88d884b3 0x21723dbc36b0f85 0x404298493f84ae 0x54c5704531826e)) (q (w 0x24fa0a9c3b3051e 0x24fe4e783b3088e 0x41a4a0c61f1349 0x46c1ed494d84ae) (w 0xd3404182ca92af 0x25d669984ec92bb 0x16cc2018e330c75 0xfec28686cd214e)))))))) (q (q (q (q (q (q (q (w 0x14e40e684ec9303 0x14e642884ec839b 0x22a610680571151 0x16c61fd85b10e79) (w 0xb2a2cdc59b0b39 0x10cc19b86ff0db6 0x12241fd89eb020e 0x167612f83cb0e86)) (q (w 0x3a2236dc56f028d 0x7cc4ab498d877e 0x267e2f584ec931f 0x269e6c280411f5d) (w 0x13b24d5ccd50749 0xef41c249b38162 0x269e30589a69373 0x25361e5894d1449))) (q (q (w 0x1d7c76f8b0515cd 0x208c12c82ca93af 0x239452684ec84b3 0x11ba472c75f1faa) (w 0x433a358c3bf0d62 0x172c01549e18682 0x2a447f984ed0c2a 0x44dc0b1402b9faa)) (q (w 0x1a162ae86848b97 0x34fa4f2cfd51f5d 0x1ac446089f18826 0x283e0f4848093f7) (w 0x1d1c50a80eb15b2 0x285e48b89070e9a 0x104c49688e51181 0x2302510c917082a)))) (q (q (q (w 0x288450b4a239a7e 0x24b24fdc91713f6 0x241c0158a179d86 0x28961068baf1182) (w 0x2394519cd651259 0x2ebc4608a250722 0x245c4fd88ab041a 0x227459b81ce91cb)) (q (w 0x23964728924839f 0x346c0f489e51465 0x245c472855d1a3e 0xefc52386de91cb) (w 0x208a36fc2290112 0x1aa427649e5945a 0x10da354c2191e8a 0x230446c856115da))) (q (q (w 0x83c10381fb112a 0x249c5a8898103d2 0x27ee496875f0112 0x5b41d6828f1485) (w 0xefc09e84710422 0x285430b8a60944b 0x35c1e0817c946b 0xd546fb87b10c46)) (q (w 0x6c25140d78fca 0x1b540888a8682fb 0x26443c483c10e52 0x3ffc55c85b310b2) (w 0x289446c81fb1956 0xefc49688c11fe6 0x378a311c64d13e2 0x35c1b982371c72))))) (q (q (q (q (w 0x3d8c74987fb10ea 0x25ec32a8a35080a 0xd547bb8281185e 0x27ec311890713e2) (w 0x2240ac89251252 0x23041038b4081af 0x236242cc9170c47 0x27ee20a89251b9a)) (q (w 0x7be0f7862f1b25 0x18be772861707d1 0x66c4fd8a25120e 0x56404480d710b2) (w 0x23944a989171246 0x13cc31b40d7924a 0xe92279ccab1ffe 0x241c2388a9119c6))) (q (q (w 0x23641068baf1182 0x248c734892909e6 0x249406b88ab142e 0x35e472891712a6) (w 0x1b7c1d2cd5f1181 0x284c46c897b120e 0x236251ac9230aba 0x28d448b4a37a21e)) (q (w 0x2e2520c0d711ca 0x3bc3dc87b11826 0x4747718e2d1cee 0x275c46c84b303e6) (w 0x3ccc68449d79dbe 0x263c38288d91182 0x3472382c9d7120e 0x27845d049d7882a)))) (q (q (q (w 0x184c238814d1356 0x24b448389d711b2 0x39a449489230e0a 0x245c4918a411156) (w 0x22aa382c0d711ca 0x35c3828e85146a 0x288a06bc91711ca 0x3ffc46c8ce7086e)) (q (w 0x429c28684030b66 0x2245124705924a 0x27864838ec31156 0xd5407d81ef04a5) (w 0x3b0c1f48ee50032 0x66c4fd81bf13c2 0x2494382892d10b2 0x249c48b892312a6))) (q (q (w 0x28343798fae81f7 0xad46e241ef8a1a 0x31dc73386ad057a 0x2e8466a860509da) (w 0x94e2ae88f513fa 0x22ac27686451ca5 0xfa446c910f1fde 0x3b9411f8e6712f6)) (q (w 0x24b412989070aba 0x3ec2ae88f503de 0x35c3488693124e 0x239448b89291246) (w 0xcb425a8d7a81af 0x287c1c040fb8c9a 0x214432984ed0c2a 0x201c4e78fd51546)))))) (q (q (q (q (q (w 0x94e12b882683df 0x58c02e81111166 0x367215ac3b302d2 0x13b20f1c60b03c6) (w 0x265c2e785c912c6 0xa2444442bd8c16 0xfec12f85cd115e 0x23c21c0c3b306c6)) (q (w 0x17416547058ebe 0x3ac24281690642 0x97c2e6882d0806 0xa2c3f648078766) (w 0x2241e5810703b6 0x209e19b82ca8517 0xa2c0b9825d144d 0x2241e586b113d6))) (q (q (w 0x12a44db800c8d63 0x1f4c17e45b18b62 0x35c420c840904da 0x19340af832d1572) (w 0x239c2d8826d924e 0x15d43c7895711b2 0xe0413642fd841a 0x22ac10682fd120e)) (q (w 0x245c3c786b105f6 0x24b40a685751252 0x24b442c80d703de 0x16c2136c0d703de) (w 0x241c7c288d911ce 0x1ac41c082fb1156 0x7bc496814d122e 0x9b4349892701ae)))) (q (q (q (w 0x245c49286231252 0x9b606b81ef125a 0xaf468d80e5141d 0x35c0f7892d04da) (w 0x15a4069426d922e 0x3e74069ce771022 0x404217ec32d0246 0x164c196811d01a6)) (q (w 0xe061038e6c81a7 0xf2c12b825d13c9 0x974514816c8b63 0x2244f5828b0422) (w 0x24b2145c8d90796 0x13e4632462390b2 0x8de6f182372182 0xf2c0ed8059129d))) (q (q (w 0x8fc3f680070112 0x249c3268ab9046e 0xe04311876d1302 0x3b5c14588c1040e) (w 0xf2c04489231252 0x245c48380d7029a 0xa2e1368953124a 0x249c551859d0c45)) (q (w 0x35c492828b0d26 0x1643f6428b9252 0x1a4c7b446b183b6 0x1ac411f825f124e) (w 0x15746a486b70942 0x2240a689290516 0x2062145c0d70796 0x248c492831b2256))))) (q (q (q (q (w 0x157429786b68fa7 0x41c18484350fa6 0xcdc35689470fc6 0x208c1658141145a) (w 0xa2c02b88a70b62 0x35c04483cb04a6 0x5060a6826d122e 0x1ab470a82710589)) (q (w 0x440cd84331022 0x188c075805d14e2 0x97c3a1816302ce 0x48c2c9814d1546) (w 0x18ea008c917041a 0x449c17e85bd09e2 0x29c487c83c11572 0x58c0b386930c9a))) (q (q (w 0x245c1068011124e 0x2072008c1230b26 0x23d405788d90c26 0x248c2c989171546) (w 0x13b2057c9250aba 0x19143828b7117da 0x29ec46042538c26 0x2bc4c788d904a6)) (q (w 0x48c00889250aba 0x164c0a68917120e 0x53440340119246 0xc245ba40af80ae) (w 0xe9c138828916fe 0x249427988d908e2 0xad407583b306c6 0x53402b89270d26)))) (q (q (q (w 0x22ac4918593015e 0x39dc25891108517 0x94c46c811d01a6 0x164c19686930336) (w 0x1202129c9271246 0x157412988c120da 0xad4196815f0516 0x15c05789270d26)) (q (w 0x50445585930022 0x24a41368923029a 0x198a008c0d7122e 0x38bc31b40af87f6) (w 0x249446c831b03ea 0x2724522839881af 0xb2c164823f04e2 0xa7a0a0c3550112))) (q (q (w 0x94e16582c300ee 0x6e61a5814d0372 0x1cf488090cf09d9 0x962136cd3908ca) (w 0xee40448871028a 0xb2c271852084b3 0x12c0a6808910e2 0x346a145c3b90696)) (q (w 0x13c0a0400b8016 0x440a0c34b029a 0xad467788aa856b 0x5341a5826d11b2) (w 0x9da136c9070022 0x276c16488d90636 0x22aa13bc089009e 0x254c13b82b59cd2))))))) (q (q (q (q (q (q (w 0xd2c0a6826d1246 0xc62136c9070022 0x22402782350762 0x248c15a8277829a) (w 0x44483826d0016 0x964265828a8017 0x24b44608acb1156 0x37242928925085e)) (q (w 0xee40258021092e 0xd2c69c800b08be 0x6e2005c011029a 0xf141a5826308b2) (w 0x186411d404b818a 0x1c445af84ed0ac2 0x1bd46648a931516 0x34e447e8f4708a2))) (q (q (w 0x10e421d865b006a 0x5341a583c50096 0x1c1a005c0110016 0xbfc240896705be) (w 0x4653581fb1a02 0x118c27484a90665 0x12e5b18293097e 0xb2417489fd12d5)) (q (w 0x118c04483bf0c62 0x109400641b98522 0x1afc5b083f90ade 0xf1a11dcaf9097e) (w 0x127c2768a8b01d2 0x1ff2074cfd5073a 0x1aac231908118a6 0x13f439884bf0dda)))) (q (q (q (w 0x1bb41ce822284b3 0x21441ce84ec8447 0x20400642639faa 0x2224518407780ee) (w 0x1bb432b8687051a 0xa34164426d88c6 0x32145c463066e 0x23cc66782d9035a)) (q (w 0x97c3a18f2b0cd2 0x130c23186511666 0x118c5458222835b 0x14e2111c34b0dda) (w 0xa4435542938082 0x185a15ac00b0dda 0x24b41f48ee502b2 0x1bb407486230336))) (q (q (w 0x249415a890708c6 0xad60058223122e 0x24b415a8ec31155 0x2494111891701d2) (w 0x3a600584630dda 0x245c4558039142d 0x118c4928a8f0372 0xad607489230016)) (q (w 0x188430c83411691 0x1bb46d78a57133a 0x145431742fd88c6 0x220c46c82fd125a) (w 0x3a449189250016 0xbf615a890706aa 0x153449685151181 0xbf448b834b18ba))))) (q (q (q (q (w 0x2c231892502b2 0xad448380e91246 0xbfe0fe88aa85fb 0x248c15a890705fa) (w 0x3a6005846301d2 0x3a44a9825905f5 0x427a074c00b124a 0x29fa12cc23f0e3e)) (q (w 0x2b4c5d2881b0d5a 0x319c23186ed0c26 0x7cc1e384ec856b 0x39ac45586f917da) (w 0x25ec48382910372 0x248c63386ed0cde 0x24ec48b84630476 0x2c07482b511b2))) (q (q (w 0x222415b838c81d3 0xa34392873304da 0x1aac25f84fd077a 0x249442c819b0986) (w 0x88c131892d0476 0x2c07484630dda 0x27f435687688373 0xecc14883a708d2)) (q (w 0x2532111c46306c6 0xbfc1e580890516 0x3b5c46c8a7d0c46 0x6e44918463124a) (w 0x3a4111890708f6 0x3eac4bb423b8016 0x4ac2ab83971222 0xa4c5f688d909da)))) (q (q (q (w 0x8ec63381ad056a 0x241c0dc892308c6 0x8ee00580e90446 0x8ec48b803505fd) (w 0x241c0dc892308c6 0x88e00580e90446 0x2241498a1b09b9 0x319c0d688ab0aba)) (q (w 0x6e411189531d0a 0x2c07486ed08c6 0x6b60f68a9e81d3 0x1e8c1d783170539) (w 0x8945fd41b98b5e 0x22f464688908447 0x1a7c534423b8542 0x15c241426d8ca2))) (q (q (w 0x2ee6a180ba8517 0x39245e381090019 0x18b2084c3b508de 0x403a146c05703f6) (w 0x1b2215ac36506ce 0x24e217ec743088a 0x19b488242ff8d2e 0x1f9c12a431986aa)) (q (w 0x576048863d02ba 0x1c5c2b4877514b1 0xf042be8581001e 0x1baa12ac111145a) (w 0x18642764367966a 0x18640c3836e8733 0x23047999008874f 0x28a4602800c875f)))))) (q (q (q (q (q (w 0xeec4a043c791b2 0x13f4398906e884b 0x11160a28b4a8867 0x11462428ad70ef1) (w 0x1a2222cc2e904d1 0x1bb44d080c30d4a 0x9941c3446f8aba 0x127e03c8d32892f)) (q (w 0x1b8425781111b71 0x9e44808c9d0736 0x27f44ce88d48963 0x7542808ace8987) (w 0xdbc169839f0baa 0x130c46a89eb074e 0x7ec454828d1122 0x15c45e890b188e))) (q (q (w 0x11fc0f484150836 0x1db4074878f0906 0x39ac81c8312851b 0x1045c8899e8627) (w 0xa9c0e344c38c16 0x103462241c78bde 0x98c37a88b0854f 0x3dec38744f3a14e)) (q (w 0x13b427b86d308fa 0x98c52b839d0bbe 0xe7637683211faa 0x2bc223ecc531389) (w 0x11e44f582251112 0x1854180450182d6 0x133436784ed0eca 0xc0637690bb0626)))) (q (q (q (w 0x3a5a0b2c1650ff5 0x3ac17e44cd8ac2 0x1bb463380548a2b 0x1b44248405585a6) (w 0x14861d288d88923 0x1496647802b0dce 0x1054297cadd1129 0x24b40a281091d16)) (q (w 0x249448385250c46 0x285a29cc47b01d2 0x12122a6c8ab0a4a 0x399a2bec3290832) (w 0x42a410981cd04ca 0x44a0e6c8d902a2 0x16060b4816300d2 0x3440e185ef0151))) (q (q (w 0x2a607e8113196e 0x2a404880971ced 0x3ac1c6823f1bf2 0x15d400287430b02) (w 0x1f243ea81cd06c6 0x108c44a84030ff6 0x311c6b880930646 0x15d42a680050906)) (q (w 0x15f423d86230336 0x149449688ab041a 0x160204bc0e9120e 0x141b187fb0a2a) (w 0x3b0c04988d90646 0x25c4fe8471051a 0x14e4455820d0afa 0x11ec292892d0c46))))) (q (q (q (q (w 0x241c2ba8929124a 0xe94428409781d2 0x1402054c92d0056 0x311c2408895082a) (w 0x3a40fd847b10b2 0x71c0bf858081a3 0x108c4e887fb0fca 0x34445584830646)) (q (w 0x213c23980930afa 0x18d471785b30152 0x186c30a81fb09da 0x1e3c04b85df1052) (w 0x25e483892501d2 0x57c2028415184d 0x7ec40584830902 0x13bc49388d9048e))) (q (q (w 0x6e4437840f08e2 0x1cb439387350e62 0x3a42c3858b0212 0x2a60a283051252) (w 0xac4288baf1181 0x5f41bd40d1925a 0x1eb4493824710ca 0x225421180851056)) (q (w 0x13bc20a8add090a 0x1e6436b905e81fb 0x3f422284790516 0x13b42a980d10126) (w 0x2a4414861b03f6 0x25c17d8145060a 0x2494074878f120e 0x295c3708900812f)))) (q (q (q (w 0x22540888e8a8153 0x188c13c8c470736 0x34623d80e90152 0x100c1a98743092d) (w 0x35c41ca8005133a 0x2adc46c8ec30962 0x24b406888ab07c2 0x15d423d87470152)) (q (w 0x2a607482790722 0x38bc425851f0a85 0x228c4808c9d0c72 0x20a468081fb065e) (w 0x9e43c780a90bbe 0x94449440a981d2 0x288424040d181d2 0x26405d40fd88f6))) (q (q (w 0x3944f68085044a 0x311c2408d9b112a 0x154c07e81ef125a 0x186c30a81fb09da) (w 0xbec06888290c3e 0x1e3c04b83910152 0x24a449280e908f6 0x69c61f8ad4812f)) (q (w 0x7ec6558c471c5e 0x323c37388d90636 0x254c4918929124a 0x32a054c0e9012e) (w 0x3834056818312aa 0x2db40f0809d0ab6 0x4f43548a9503ca 0xc8c076409d8426))))))))) (q (q (q (q (q (q (q (q (w 0x22ac10687eb0afa 0x2b7444a809d015b 0x24b4491841513f6 0x254c49280a90c46) (w 0x2ee23d80e9012e 0xa8c61280710019 0x1c610985610bc2 0x24b44fd84710175)) (q (w 0x9540b840bb8152 0x229c4f582250636 0x254c4918925076a 0x22ac03880d68197) (w 0x38c24183210196 0x188c62388950176 0x249423d80a9125a 0x25c4a989231252))) (q (q (w 0x166a038c90701d2 0x2814423823706e2 0x249c75a864d048e 0x38bc2d98c3f0a1a) (w 0x24b40748d871336 0x2ee09e86a88153 0x230446c8a910731 0x2f3c054820703f6)) (q (w 0x32ca054c92d0bbe 0x236444a8cab1c1a 0x27f42388c470daa 0x2ab2068c4690f32) (w 0x2a437a80e31b7a 0x24a449680d1157e 0x4382054c5df01d2 0x3b620a899b0296)))) (q (q (q (w 0xda40068e0d093d 0x149c14e8d6306d6 0x3b410688ab04aa 0x13bc2ad8099180e) (w 0x188444a84ed0426 0x10544fd8add0c32 0x2a442c85df1252 0x2494491890700e2)) (q (w 0x25c4a9847b01d2 0x1ed46c88c7a81db 0x13944748e0f1d0e 0x311c44a40fd987e) (w 0x3f445580cb0227 0x361c4cd8e2f0b6a 0x2a442c80ed01c6 0x11ec48380710bbe))) (q (q (w 0x254c4918929124a 0x3a2038c0e9012e 0x64427640a99bda 0x3fbc1b2840101b2) (w 0x273c0f588b1133a 0x1d7c7ac80a9014e 0x1c476b88d91252 0x25c4a98923124a)) (q (w 0x3b6770862e8197 0x225419780671cf1 0x28a40f08183078e 0x2447ce88ab0422) (w 0x3f646c8279001e 0x327a0a5c8a30905 0x225419080850ac2 0x22ac62384830422))))) (q (q (q (q (w 0x24407e8f9d133a 0x9e470a814b0f62 0x3a476b88d90502 0x1d6403c89748123) (w 0x75403780c080f3 0x1e41e3800d133a 0x17844f5836f074e 0x83444a88ab1346)) (q (w 0x3b404881e9041e 0x32c49686230336 0x3b5c46c892908f6 0x248c074892500e2) (w 0x14ba037c09712a6 0x1dc420184351c1a 0x2a8c4e7892701b2 0x249407486d30152))) (q (q (w 0x30fc41c40918aa6 0x361c4cd814b0b6a 0x21415140c184f2 0x3b4060820f112a) (w 0x24b4311884f0422 0x22ac27785530122 0x18643108e8109da 0x3b5c46c806f0bbe)) (q (w 0x248c4a9807104f2 0x3a423d8929012e 0xac460406f924a 0x34446c89231abe) (w 0x2a846d78a5708e2 0x1bc51980718dda 0x272048c0e9124a 0x83446c88ab08e2)))) (q (q (q (w 0x2b7444a809103f6 0x1c4311892d082a 0x11ec074892500de 0x72408488aa8123) (w 0x249403789230122 0x42740de409781d2 0xc2473282f3188e 0x27ac16b81071112)) (q (w 0x16cc01f88ab076a 0x24b437688d91ffe 0xd8c074892500e2 0x42c82d8a728183) (w 0x1cb41de8147001a 0x2b1c14c86010e46 0x2441b180c108e2 0x188c0cd86ed012e))) (q (q (w 0x3a4492806f00e2 0x1b04216409188f6 0x369435289270e1a 0x13b4242855b0642) (w 0x20a430d861503f6 0x225403786ed0f1e 0x3a4492841515ba 0x39ac5e98e66812f)) (q (w 0x13bc49185fd124e 0xc840428d328183 0x22ac23880bb0182 0x7a40fd820d11b2) (w 0x2b7444a80971aca 0x1c4311892d082a 0x11ec074892500de 0x292a04bc9070122)))))) (q (q (q (q (q (w 0x724455828b0a02 0x5c205dc0e91246 0x22541128ab31456 0x27ac16b88890a7e) (w 0xfc45583b50142 0x2ec02b83630126 0xc94408403f924a 0x2cfa060c32f1b52)) (q (w 0x30444a839f1346 0x22ac1de88e91c1e 0x23642388abd0532 0x16d405d857d007e) (w 0x18d431c8e2f0b66 0x37c1b18057124e 0x66c04885df012e 0x11ec038892d0c46))) (q (q (w 0x1bc376892501d2 0x10cc4a9403f920e 0x2494483803f05f6 0x3404414403f80de) (w 0x1bb43c78a57073a 0xfc03789250a32 0x1b74460409181d2 0x188427b84ed0826)) (q (w 0x295c7dc846b0c32 0x236428c86ed1b5e 0x249404889231dae 0x246074803f00de) (w 0x25e03783891245 0x120444a84030445 0x7ec86684ed0b66 0x20a430d861519e6)))) (q (q (q (w 0x22ac4f580970bbe 0x98c3118301000a 0x249423d878f1246 0xfc1c8806f0dda) (w 0x3204bc09101d2 0x268c2f080790276 0x236410889eb074e 0x22ac35281fc80f3)) (q (w 0x6ca03cced700f2 0x31c44483bd03ae 0x156c04c8c070092 0x1e430c862109da) (w 0x311c44a82131346 0x236453e86230336 0x11ec04880971dae 0xfc037892501d2))) (q (q (w 0x12fc398847c807f 0x65435286ab09fa 0x1bb401f82fb12a6 0x309a01fc92500de) (w 0x23041ab81ad0646 0x1e242018ff31d4e 0x91c40586c109f2 0x3ebc28689271a6a)) (q (w 0x24b476f804111b2 0x22aa024c0e9007e 0x42dc44a8e0b1a3a 0x1be20a80e9007e) (w 0x1cb481387d70b19 0x2364583847102a2 0x182c48f82d300de 0x24a4024803f01d2))))) (q (q (q (q (w 0x1e66ec803e80df 0x24607490b7112a 0x7cc6bb82a90d05 0x25e20a811d1c5a) (w 0xc842fe8c77124d 0x26627784150d06 0x2640f683cf1181 0x244307860509da)) (q (w 0x42dc44a80971156 0x12420a80e9007e 0x3ba452540919246 0x1de42ab85b308a2) (w 0x2c1c23887531356 0x1bc04888d90c26 0x3a401f8049082a 0x181437340499252))) (q (q (w 0x366c460406f8526 0x236404bc2bd0123 0x78c45585dd1092 0x1bc49683630e8e) (w 0x26601f80e90092 0x34a05dd0cd01d1 0x1eac07985690afe 0x249c0af87fb0ffe)) (q (w 0x3b8c4748e770922 0xd1c03c88ab023a 0xfc04980bb112a 0x248c07489290afa) (w 0x1de43c8889480f3 0x2dc446080e5089e 0x2c1c23887531356 0x2e8404c807911b2)))) (q (q (q (w 0x24b407180e908f6 0x1e601f804900de 0x222204cd0cd11b1 0x88c1f98c5913b2) (w 0x2442e789eb1ade 0x445c88e409191b2 0x22ac08e85f51c1e 0x13bc04c88950122)) (q (w 0x181449188d909da 0x177c307860b0c26 0x38c037892d00f2 0x3a401f89290092) (w 0x1a3c45087888093 0x279c6bf8faf09da 0x319c37680411b5e 0x1d4c842870e80f3))) (q (q (w 0x1bb45d08cd1068e 0x143c2fe89268177 0x182c276892309de 0x22542b180bb0c1e) (w 0x1bb40748415216e 0x24b477588d918ce 0xfc483804900f2 0x158c3138cca8177)) (q (w 0x120c44a80e50642 0x3a423d90cd0902 0x24b477588d90dda 0x15c01f804900f2) (w 0x2042060c9070176 0x23a47078e77214a 0x244455811d1dc6 0x13b44918099112a))))))) (q (q (q (q (q (q (w 0x3042ef860f0c16 0x1e449680bb00ae 0x1246338eeb11b2 0x126074803f120e) (w 0x23644cc8fef1f5d 0x29c4d389231746 0x3a413c80a90706 0x410c4914079925a)) (q (w 0x334485182930c26 0x1e449486ed18ce 0x12401f892d0ebe 0x2e8c49c892280f3) (w 0xbfc01f409984f2 0x22aa053c0e90092 0x29c491910f224a 0xfc13c809911b2))) (q (q (w 0x3342053c04901d2 0x2b142ef84af1db2 0x220c095827112ee 0x225470589231746) (w 0xfc4c790cd1156 0x24a4376804901d2 0xba41c340a9814e 0x31c402a83e105d6)) (q (w 0x1cbc3768eb712da 0x18a202ac61319a2 0x28dc45581232062 0x2e9427f80551246) (w 0x24a405488d90c26 0x1241c88079014e 0x3a423d878f0e8e 0x6b2024c03f0c56)))) (q (q (q (w 0x43541d78895065e 0x3a147d788ab0aba 0x1bc261804111b2 0x12401f80e91dbe) (w 0x22ac7298acc8083 0x347c70582bd0b66 0x399c49340558ac6 0x3d9485a84ed047e)) (q (w 0x37642d985a50c1e 0x15474288ab21aa 0xfc20a90b7112a 0x3a4020892d0092) (w 0x24b404b803e80ab 0x113c460406f8082 0x376465e88950452 0x25e866889480f3))) (q (q (w 0x183c30284ed0122 0x1bc74288ab00f2 0x12401f81bf00aa 0x1060748041125a) (w 0x3b3c5098e851155 0x33844d586e10aae 0x10446c861308e2 0x106024803f1252)) (q (w 0x11ba02ac60b0711 0x1bb42ae86a520ae 0x3a2020c03f0082 0x26446c406f9272) (w 0x1bc74288ab221e 0x12401f806f81d2 0xfa03cc041120e 0x15603c892900aa))))) (q (q (q (q (w 0xd4404282330761 0x1c2454083131ace 0x30c352846f061a 0x15474288ab0aba) (w 0x10403c89290dda 0x11ec074803f0092 0x2b9482e8682807f 0x15ea020c1bf03f6)) (q (w 0x1aa42ef81b504b2 0x2364238813d013a 0x290c04282250082 0x12bc81c8e6b0d22) (w 0x11ec3118f2f097a 0x105456e88950ac2 0x248c06f8071125a 0x24a434c89271b4a))) (q (q (w 0x2b4074803f0d2e 0x37c038892d082a 0x1a644938da51246 0x3a401f86971252) (w 0x13b42a9911e8083 0xc2c76b88d90f4e 0x10448383130536 0x40e473586ed0d22)) (q (w 0x36944918f2f097a 0x1a5c4948699124e 0x13b2020c0e9007e 0x1263768c670a1e) (w 0x12449289530081 0x249c7978da5097a 0xfc34b86991252 0x356c460403f81d2)))) (q (q (q (w 0xe8c217892d0bbe 0x3c5c14a8dc900b2 0x1c04229845b11b2 0x117c0748425028a) (w 0x197a020c03f122e 0x7d45eb81691e82 0x23644608e531bc2 0x2fdc01589270dc2)) (q (w 0x3a449288eb157e 0xae01f891708be 0x1ac49381191d65 0x22542778c77152e) (w 0x1bcc3b28e4509da 0x1e843cf8345087e 0x245c22f80e91742 0x9a2024c1f5007e))) (q (q (w 0x1b3c24680558136 0x37d202cc6af1cce 0x1644938d352172 0x18e427685b30a7a) (w 0x186c30a8e2f0c6a 0x11cc75e80490bbe 0x2b2c46083e703ea 0x24943c7802b125a)) (q (w 0x314074803f122e 0x24a449280411156 0x1992015c03f122e 0xb6411f82f70d5e) (w 0x1ca41b4837503a6 0x40ec49383530e5e 0x3a412a80451e2e 0x100c01a83bb08be)))))) (q (q (q (q (q (w 0xfc48b8dc9125a 0x177c4d2831a8083 0x245c1dd84530082 0x248c4948925007e) (w 0x3f1c44a40418056 0x37246ed85a31ca6 0x1abc6b987c4808b 0x1262a98c77094a)) (q (w 0x1d9c201832118bd 0x1244938d350bfa 0x2f42ef8e0f20e2 0x1144968acb1182) (w 0xfc48b89290d2e 0x116277892301d2 0xfc430881d1112d 0x401c3ab84ed008a))) (q (q (w 0x248c02088ab01ae 0x245c49489250056 0x37b401a402b807e 0x10601f891701d2) (w 0x23647e385a31129 0x195422a811b02ba 0x22ac6f680050872 0x1e3c2ba822b0082)) (q (w 0x9e401f89170d2e 0x11946db404581d2 0x48c06b8e811c8e 0x11449180411156) (w 0x1a5c015890704f2 0x3a401f89171252 0x245c118802b924a 0x11948214045807e)))) (q (q (q (w 0x16680382c68093 0x1d9402c8ccd0c49 0x1245bc879d0e56 0x1bb401f8917006a) (w 0x12602289230056 0x245c232831b1b01 0x1244558123007e 0x16648380451246)) (q (w 0x1cac7408b2f145d 0x1645bc879d0bbe 0x241c02488ab0246 0x248c01586ed124a) (w 0x245c0159115008a 0xbfc494402b807e 0x4494491404581d2 0x9e402088ab008a))) (q (q (w 0xac0748929120e 0xfc01589170042 0xfc48b802b1da2 0x1c0472b86608057) (w 0x104483404588be 0x254c49282fb008a 0x3a401f89170056 0x10411889288083)) (q (w 0xac01f891712a6 0x1a5c037802a8083 0x24a417a80e90082 0x3b44020803f122e) (w 0xae01f89170082 0x429201fc2e10eed 0xd0c5444041840e 0xb340d18ebe808b))))) (q (q (q (q (w 0x3bc08c81548093 0x1660fa816902ce 0x1372037c41515bd 0x3efc50a4071829a) (w 0x175c30140799392 0x26cc06440918126 0x391204cc2131a66 0x86c24c409b8886)) (q (w 0x153c276409d809e 0xd346998099014f 0x2a628287968133 0x26415f81d908ad) (w 0xd2453384990136 0x2b658787968137 0x303c27b89672005 0xd4c13888528177))) (q (q (w 0x5d205ed00d0482 0xf5c0418211027e 0x26610980988107 0x90a060c72f1505) (w 0x20c46c40c38606 0x8340fd88951156 0x185482a4083841e 0x31e7ea897d0342)) (q (w 0x3592064c3c30ea1 0x24ac3ee912b0106 0x32e7b68a9c8107 0x20e3ee80831259) (w 0x3463a8907b0a59 0x256a02ad0db00a9 0x4d489940d38bbe 0x20e0418ec31676)))) (q (q (q (w 0x3cac06bcff909d9 0x15473340d98d9a 0x89451d4055894a 0x3a6865892c81c7) (w 0x342a041c0831256 0x24945de90091d8a 0xf3c4498d6481db 0x3b1427685571656)) (q (w 0x3b449288ab177a 0x16cc865892d08f6 0x7fc85240ed8106 0x3a446088ab01e7) (w 0x150414480ca81d3 0x1a3a07ed03b075a 0x1d8c16c86fd1c1a 0x27cc3c1844d101a))) (q (q (w 0x2ef427686d30aae 0x4234063873903ce 0x3a607680e8818f 0x1922063c47b018d) (w 0x3b142768557141e 0x24940638869177a 0x16cc07680e90ae2 0x123a041c92b0106)) (q (w 0x146a063c5eb211a 0x115c47c40838106 0x126a074d08f042a 0x3a2076c21508c2) (w 0x3a684784430676 0x1252041c0831255 0xf5448b4107842a 0xcfc19a80ca8213)))))))) (q (q (q (q (q (q (w 0x41e1dc810702a2 0x1fea085c08111dd 0x25fa08cc40d083e 0x261467d411d882a) (w 0xb2c2718d488257 0x4ee0a6800d0102 0x42346eb886f19c9 0x52e2e384d2828f)) (q (w 0xd5407880f90fb5 0x2d637780b481e3 0x1bf436b83410e19 0xefc35082890196) (w 0x138409f814d0112 0x399c03f878081f3 0x33320aac6af0f5a 0x51483785ab0e62))) (q (q (w 0x12ec35b415d897e 0x151c55d417d8a8e 0x5fe35284e71736 0x3f60a88f6d01f9) (w 0x241a0c8c3c307a1 0x21c6d34195a12e 0x6b628d892a8343 0x432c496811d125d)) (q (w 0x4764958083035a 0xf6400683410215 0x302406883cd0d1a 0x79c39e861f136e) (w 0x1c8c35c87510792 0x6b2068cb8f0e4e 0x42e49590cb142e 0x21c1a685730341)))) (q (q (q (w 0x8e41ec805108ea 0x346c83e8b810f3e 0xf2415e855d0c16 0x306439186b90ea2) (w 0x1460688b8f0e4e 0x474028810b1249 0x14ea028c8ab1256 0x432c28c40d186aa)) (q (w 0x243208ec5710212 0x425c08e8fcf216a 0x24b408484150ae2 0x20c49580512196) (w 0x20e1058f6a80a3 0x1dda059c46d0165 0x4263aa897f2142 0x1ec208ec2911f75))) (q (q (w 0x9141ba41a180ca 0x49e1aa812710fe 0xa441d587b71159 0xcf20d9c3bf08c6) (w 0x4dc3e141b588da 0x362c06d8366826f 0x4f41dd845d1e6a 0xdd448e837881b7)) (q (w 0x70e13086348373 0x248a0cac1951155 0x2449641c780a2 0xb14576829e8013) (w 0x7361d884da8393 0x34120e8ce69038d 0x40820e9cd130e56 0x1ce40e28ce7061e))))) (q (q (q (q (w 0x75e2c8892483ab 0x3240e8c1d1120d 0x241a064c92b07ea 0xce443b41d99902) (w 0x23a4826843083c3 0x2cac46041e3841a 0x91c58c90c711b2 0x340c1b68927125a)) (q (w 0x1ae4492855d1f9e 0x24ac06481c703ce 0x135a085c10b0f1e 0xd1c265826900f6) (w 0x31dc0c28e67094a 0x11c4671875709da 0x74406481e700a2 0x6162b0892b0d72))) (q (q (w 0x1e320f7c10b125d 0x12120fec5bb14b2 0x1b4c20987130642 0x71427688c10aa6) (w 0x8340e8875703aa 0x24ac35c81ef035a 0xc3c3798d7e838b 0x23047f9899100b6)) (q (w 0x1ce40e288d91b12 0x24ac0f781c703a2 0x1cac385835080b7 0x399c20786cf05d2) (w 0x32439d818518ee 0x13b42a981ad08f6 0x24ac3ab847119c6 0x23a4423418583a2)))) (q (q (q (w 0x13bc0c289270d2a 0x11c43ab8ce309da 0x24ac0f781d111f6 0x2b2c460820d082a) (w 0x3240d6805b125a 0x7f431a4185838e 0x61446c831b209a 0x16c4968cbb1d7a)) (q (w 0x6b4064862b041a 0x16e0e3892b11f6 0x136c44a822d1439 0x38b402e806b1a92) (w 0x2c1c20a88d90326 0x340c1238723125a 0x24942ae83d30e92 0x71c02d892f0d72))) (q (q (w 0x42c49581d10192 0x4094432405b835a 0x1a54123855d03ce 0x105406488fb07a6) (w 0x340c02881d7125a 0x24ac0e3805b0d72 0x15c44554051835a 0x24b202dc0511256)) (q (w 0x3f3c681892701a2 0x16c48b86b9032a 0x146028892b0792 0x1fbc16782851c05) (w 0x45440b87a9084e 0x16e17183970c7a 0x1163fd8ec70089 0xdda064c9671d8d)))))) (q (q (q (q (q (w 0xd0c3f040d19726 0xfb42f1897902f6 0x64874875d10fe 0xddc07780f514c2) (w 0x5442cc401986aa 0x230407088d88217 0x25e408a80ba81c3 0x22f408588b88177)) (q (w 0x22740b2410b9192 0x19e4141867a82cb 0x6162bb837682f7 0x64e4ad85371739) (w 0x2ac27d85c310e5 0xac49740ab9d7e 0x24520d6c051032b 0x1ccc26441c58056))) (q (q (w 0x12ac161802506fa 0xa44231834b0772 0x71e2d0895e804b 0x3a720e8cdb30971) (w 0x3c520eac41f0d8a 0x79e5f88a0b1d5a 0x3aa20f7c40d0031 0x74402441fd86aa)) (q (w 0x3abc75f82a70b6a 0xb0474c404986ae 0x259c80180d083a3 0x3dc1aa8e05072e) (w 0x3e1c276421381de 0xd546178c3a8447 0x107c17281848457 0x285417189c8830b)))) (q (q (q (w 0x104416e847e845b 0xfa42f28a608463 0x8de20a89790576 0x2e72120c6e1110d) (w 0x144627885b060e 0x20ec78a42518eaa 0xa143f787f30c9e 0x178c5f88a6b12ce)) (q (w 0x285212ac87f0032 0x3d41108e7f0aca 0x16a110c35500a2 0x272450a8df712ce) (w 0x102c1bb425986aa 0xec0b4426186ae 0xa0607a8cc504c7 0x2492131c26302c5))) (q (q (w 0x2b243dc42838012 0x98c036428582d2 0x241a036c16302d2 0x324535428b8522) (w 0x1442ca82828193 0x12fc0a8858a851b 0x3a1435d890711b2 0x25a2149c595124a)) (q (w 0x9841408ac904de 0x27241aa82010442 0x96412a80788443 0x2340d242218442) (w 0x1f8440f81810b7a 0x33bc10085cb050a 0x231c04d889a811b 0x82c48d88df1266))))) (q (w 0x16c564824f03d2 0x9f43ad8bf1011a 0x884167822f0152 0x272450a823f1b82) (w 0x2dccef06aa 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,8412152194057900466201),(4,15100510272),(5,140203168571432),(8,30831187361287559513964575),(10,9334921762551475134516),(11,1863716624540600491071390044178322314247068182133382103045),(12,38386973711363192876605465),(14,37936842579973),(15,3246874677494522519559),(16,123708011634809),(18,1040449724376080424),(19,887310291930628229),(20,66800826099900788803485832),(21,2089081),(23,1144053406526529657),(25,97927455969281793736343561),(26,12953264180),(28,1139537709519003701),(31,309521885748597496509037510705),(32,68725986828317),(34,16948833462204113462208488191410880516),(36,309514329445662026716647170066),(37,1040457422433624104),(39,106115288473640),(40,983093),(41,113260906021007),(42,584376917663376681137812709417),(43,100609676443681),(44,1967626491485675602210603795685384),(45,1551058353679981956576264167821946839228241009590992576532),(54,378437858325009460725156920266829315866640),(55,864776898751209525),(56,114362363740200),(57,84121834545192),(59,9799016488),(60,307028474695958181911736844308),(62,84121834528808),(64,9195003944),(65,3579064680812233498631),(67,9731907624),(68,10268778536),(69,9002857885865545457716),(71,468430992672219143),(72,172884214057965037362279594413807519465504),(73,68723839295520),(74,139104194699489),(75,79169199611935),(76,8043496574799511093288),(78,1139516819268378664),(80,1040432129505288244),(81,828750302635139124),(82,7932955736241568268447),(83,119860794851473),(84,572008833413980207),(85,172884213530612484147353894722907622547477),(86,38387195225431508561379372),(87,9003074083391570214952),(89,68009715129624356646543510),(90,1040455223410811033),(91,314474553005990655443782287404),(92,1819489987142729760),(93,2398324456701556891652),(94,35726917344907232722496500541115703337),(95,3837386691972967055367),(96,1139540462862303411),(97,4095636594410358448172),(98,106115153993780),(99,1139534415682830551),(100,30829748470212713913876520),(101,6789226073525979439254),(103,1365185175439756402694),(104,2398346974700297723927),(105,14966317181),(106,86869942444129),(107,76473561164696041010200733),(108,76473561142190687391285405),(109,62266800977612557794877584),(110,4686036011200463429657),(111,127008962437172),(112,1139534402796355600),(113,707149264204234897),(114,105563586273341),(115,1044961022799355956),(116,1139531664957104285),(118,7121289985950601175197),(120,212942311442595104180364550150),(121,68723839049753),(124,5152301556733033135768576334176296),(125,29781374234875278603019584103400328618467288940569),(126,5132024103121037135358371422265384),(128,84122639949876),(129,139103590695108),(131,7932969247039175237672),(132,38388006891177951170625564),(133,532372553319353471913173434396),(135,702643465285042229),(137,79171347292201),(140,1783494176009527342),(142,70126220757663846426132520),(147,2576098778687498228967131295588375),(148,247725470047789063),(149,123709488201878),(150,76773504844985453194698776),(154,12281905176),(155,824242854582886440),(157,8301863592267556634664),(160,869278844413452328),(163,1139538264174813360),(165,76473118406819921463533776),(166,1908776),(167,76473561164697139447988351),(169,968374534258720808),(170,76775276079239883865366569),(171,990912328974688415),(174,76775312950215532719882393),(175,3837386693622905561120),(176,257522661626920141260652085255),(178,20770972422373856146919643660582715396),(181,968374536943902772),(187,106113543577735),(188,4501275802401721540637),(189,2231322579063310783884993268908072),(190,118211392774184),(191,15503843526),(194,68723033874452),(196,7748474770410060284051),(197,8080498149338322731155),(198,9039904516195933970589),(199,68010157747890537482051728),(200,136904567087144),(201,4686036000754633130028),(202,1032313),(203,981889732597473426),(204,968387183273828502),(207,418865005472260125),(208,14941975299592166645766),(209,4021840617514677665836),(211,1819489987142688800),(212,9334881261495541506100),(214,1032245),(215,16711606296),(216,1013428126611644569),(217,1040432129505411112),(218,42207532655815948566342054449721254024),(220,1955580077085764591622),(225,307038449662293221140074856476),(226,100064014835766),(227,1801509675708604434),(228,2587199537370739272564672614514501340655304744),(229,123153423212569),(230,1044958822568034440),(231,309515235771033296773925142548),(232,38387232159455900179226649),(233,1139538264443289764),(234,572025878931218477),(235,123151275712537),(236,819724957680066585),(237,8560118003803140194344),(238,7637807818416556556438),(239,896316941429547060),(240,2576175524320841905651567187623942),(241,29319698144460635633950745),(243,21103482349413059123303491379090472964),(245,1139548157161881652),(247,38388006895664506824204313),(248,572017632795746342),(251,73751264200036359472685117),(252,71334925355913894225748021),(254,255033179546553312932274577429),(258,139646366130263),(265,314468205850118613582993367061),(273,8302025744947778683039),(277,255033179546553311831487864836),(278,30240126902292),(279,572024226576769071),(280,35737819324461),(283,4686035980413466746904),(285,337592013149264528660112318194820608917520),(288,1044961022732509295),(289,4095636594410358423596),(290,215419098289421144135301373970),(296,4686036000204541780009),(297,574473698252265859756737200168),(299,95118829191208),(301,125905692565544),(302,90718635196456),(303,125905154768936),(304,32439150026772),(305,396334361072533511),(306,125905692565556),(307,125905155432500),(308,774709854475821097),(309,1026915284114505769),(310,139103724937421),(315,123708011388968),(317,68010194889089859217252497),(319,572013781216280623),(321,8322285632),(323,30829748465705265861550086),(324,100617059360808),(325,127004800630824),(326,558495286356779033),(327,100616522227752),(328,127005875298344),(329,69819930595678322010865689),(333,819750800901324841),(336,9150449853405432553513),(339,68725651234869),(341,18438074320190232779202568),(346,1004401133798776884),(347,101716034101288),(348,136901613223976),(352,572014334193311791),(353,8560118009300832780328),(354,8560081975006121230376),(356,8560118009300832550952),(357,8560118009300698333224),(360,220455974060076),(374,14966317178),(375,123709488251087),(378,123708011126838),(380,299612623073407133235145809926),(381,83571004678233),(382,8449410521610939695156),(391,139103053660317),(394,9372022476213056839720),(396,2029380561430705840134),(398,131401304367238),(399,8302016732251100012701),(402,3837377657284981891077),(403,222853690697250030531155279904),(405,9799082121),(406,36573806527533659726225415),(408,38388006895680450413895705),(409,1040449721691324548),(411,11879702568),(412,572025876515356719),(416,11879686184),(417,1787959290313760772),(421,12953460776),(422,11879456808),(431,1044962121573064870),(432,8486502191232848289833),(433,12282388532),(447,4686022487208985485344),(448,4464548965035184496669),(449,16442687540),(450,846777896022474804),(453,9002839868169239298100),(454,9002857882567748780084),(455,1044958823038181559),(457,1071986469256954001),(464,76473007694820935024934952),(466,85766269476895),(471,1139534414742757404),(472,1044958821964054664),(473,101717106917416),(474,101717107744820),(475,136901614297140),(478,81922609283100),(479,101717107744808),(480,436899197540294678),(482,106115287646248),(484,2040001),(485,101715093651496),(489,2039908),(493,3246919721187377618966),(494,9150449853405433364533),(495,9150418326556760252457),(496,9150449853405433364521),(497,9150449853403419287593),(498,8523726907),(501,1044954974747459720),(506,16712015912),(507,4686036001306402545743),(508,1044958823239434373),(509,15638241320),(510,1040457421293019176),(519,134155788370125),(523,38387859321715215682478105),(526,31435797840543864150368285),(529,1819489987478298665),(532,37478951172067865758367772),(533,1071984270166999255),(535,106115557081245),(536,217897093914335203098133413894),(538,139100906020916),(539,139100905914525),(541,106115556941876),(542,139103590424628),(544,572023678968455193),(546,968378385771470900),(547,139100905906228),(548,139100905775156),(556,797227852612673577),(561,15638257704),(563,860288146021327007),(569,4612122917624927748127),(579,572025879400980509),(580,9002839860471919697972),(581,8744801653060773011664),(585,572025875709927444),(588,1139516820946157727),(590,314470321433544560674248949791),(597,8560158545545769582632),(610,9298194941127789289513),(611,76775497444674020832813096),(614,1044962121572622481),(615,70126220933327874010046517),(616,4686017983609626157081),(617,1044960472708284614),(623,8560329705973257527336),(624,118211392823449),(625,108312969494662),(626,224306412503116),(628,1044943978355695656),(629,123160135065756),(633,1148557008570081332),(635,292766964819337257),(639,562985691240636457),(641,1842007985279541280),(644,69827176489007),(645,1067476821175042208),(648,38388006922703148427984940),(651,69827377635407),(656,86871888109621),(660,8302025743298712887456),(664,73751559374979631143870516),(667,4095636603756207259692),(674,7932924208295196221575),(676,7637672709877039988872),(684,38387896237737854114316332),(693,1751949738842415122),(700,4685941425714160394281),(702,562985690569449504),(703,396364601467985942),(705,79167588868105),(706,130857387671767),(708,29319882571365127322697757),(718,1031410636598706216),(719,123709957873817),(720,1801492083522560018),(723,9003029042996780089491),(724,37782769240639186508480532),(725,76775054655261157344133270),(731,314470321470447072516348985383),(737,67294743390343628143016938562010685461),(738,38388006918205595376345110),(741,119989134471436037181874196),(742,1031427681042202664),(745,35738154639377),(747,38388006895680451286409233),(748,138553499295900),(757,139103322226893),(758,572024229798355023),(765,69824827285535),(766,257522056795323178491610308649),(782,7933045821429597528223),(792,8560113500203512963112),(793,1044962122244219016),(799,85772107948053),(801,2039860),(802,1013430326641549469),(803,123709957595289),(812,118203875909655),(813,139101174472756),(816,118211594346631),(819,1062975419294580776),(821,572025878998425653),(830,26598766355973594994122774),(832,136904768413748),(834,1013430876867133599),(846,9002857885867223064628),(848,70125630461850188782829608),(849,100615582834718),(851,1013429777355866272),(854,12483698728),(856,574473698805677192465142054952),(858,968374535735943208),(859,114362498097192),(861,123710024106014),(862,1144031961216901145),(876,85770296369245),(877,7932924197848627708051),(879,1013410532009648168),(891,968387732492722311),(892,1139494275454263349),(893,571983915489628299758756618280),(895,574460400068223070638363279400),(897,572010484896112671),(908,689131016531509288),(909,5963285946135070703064830202789928),(928,968380035038945433),(929,16443547700),(930,1135043461982748725),(933,562985690770677785),(934,10133889077),(951,2576106208444461078851335917764640),(953,572017629506822169),(954,4612235510914550005837),(957,69825498406943),(958,995364245313331229),(959,86869942132791),(973,1040449723704746024),(978,3246811622151467204613),(980,216055242866692),(981,218254266122244),(982,15369609352),(983,213858904293420),(984,222652312633348),(985,3318039),(986,224851335888900),(989,3318025),(990,12684107808),(991,76473561164703735578198173),(992,127961124953726531000810619088274842501124),(995,7932671975375149391913),(997,3350799),(998,828757449729155124),(999,69827176439887),(1000,8560117987302747471911),(1004,8191322709174291718185),(1007,3350807),(1009,6936804518167793008680),(1012,3252517),(1014,574473698252265853157117050920),(1016,3252519),(1018,274853519207667371243443904518),(1019,216057927548972),(1020,14646976032994075500562),(1021,217707194990636),(1022,1786065),(1023,222105241501740),(1024,224854020571180),(1026,139103590383803),(1028,35738087759892),(1029,486445391383175204),(1031,213861052039244),(1033,216060075294796),(1034,220458121805900),(1040,1139511872674177076),(1042,127558852665510),(1043,8560118008750942519336),(1045,3318085),(1046,8449437548705657290792),(1047,8560329690577946796126),(1049,3252551),(1050,3318087),(1054,217709342736460),(1055,292758716737069073),(1056,1837518131762454546),(1057,14647264289761727758386),(1058,1004422578101125279),(1062,4361233110410890187778998337069188),(1066,3542193746400837730332),(1067,8523224525002375233576),(1070,9002857885867558862900),(1071,70126220933327874010955926),(1073,9334881264244320411700),(1074,3837377668281373466665),(1075,127008693756039),(1076,1134992872366907445),(1078,18135842856281024290144260),(1079,119861197504711),(1083,18135842856281025699545094),(1085,15503843504),(1086,125909181988997),(1087,8523595835),(1090,572007186361409558),(1094,309511305987302251089151295506),(1095,76472860107331148657958965),(1102,68723436593172),(1103,396187059518611759569194786854),(1104,12819341489),(1106,4021840619162602684460),(1110,70124486763717618589302824),(1111,574461306762619314506298589224),(1112,139100905914420),(1115,828762948495392820),(1117,1022420481855488052),(1125,69827377815599),(1127,1144000075648450588),(1128,1022418281489924148),(1129,4685936918815997894663),(1131,314470019275912677504122732588),(1134,139103724937412),(1139,968361341596360756),(1140,3247018792682598375431),(1142,1139516820878950452),(1147,70126220505434224914259993),(1151,574473998380395573859582402582),(1153,292763115857379348),(1154,963840147366273049),(1168,35737282355232),(1183,1139511322648936488),(1185,16711360564),(1187,84122639843380),(1191,1044960471164190852),(1192,35738154688541),(1193,123159664599129),(1196,999917328065290387),(1197,8523849822),(1198,8560118002702890442792),(1199,8523595859),(1200,10268852361),(1202,69827377766431),(1203,3691421703),(1207,69826370789398),(1208,69825297047574),(1209,1013432525530955935),(1212,3691421718),(1213,47832447229983),(1215,69827377725500),(1217,87421443301508),(1219,855785096552194183),(1220,15905816676),(1221,8301863596116719902856),(1222,7932924198398114988072),(1225,314474552710811219017844637725),(1226,455608181404255965171851526174),(1227,15101313244),(1229,4464548966684452061216),(1236,127008023134358),(1238,1139536614906896436),(1239,139102919041076),(1240,7932928701997742448692),(1242,122060220391559),(1244,6936804524215174070300),(1245,869283249036443676),(1246,828750303037956231),(1247,85771907293237),(1248,212942311368808125136680042500),(1249,563017579560869933),(1251,15101296800),(1252,30240126828564),(1253,139103590645948),(1254,139102986403940),(1255,16980549684),(1256,3320765255823988736044),(1257,1139511871331786804),(1258,118210855846020),(1259,562985691106238489),(1262,1819489987679600669),(1263,9335115471769801638038),(1265,1031424930250530868),(1268,572025878662783005),(1269,86321931657268),(1270,84122639171612),(1271,127557107761288),(1272,53330676457501),(1273,139103322087612),(1274,139101979771037),(1275,76473819184913245789143092),(1276,1139511321576022068),(1279,88520954478656),(1280,17282053251290176384138363648153427986),(1281,725163659088871452),(1283,1013428127349784711),(1284,1013428126947205273),(1285,8523620443),(1286,1139541563179573456),(1288,130305886830728),(1290,32989040254996),(1292,76775792385399869672685620),(1297,85768417058876),(1300,84122774044702),(1302,100615582834820),(1308,563017029805056045),(1310,869295893421146257),(1311,136901613223960),(1313,86321931657350),(1315,828750302903738501),(1321,572025878998425660),(1322,4095636601008770613294),(1325,2140029502323630850052),(1326,9334881253798960111668),(1327,3579091737048506802245),(1328,32989040255012),(1329,136904768167988),(1330,4685909892270431813702),(1331,1139531116677685405),(1333,3691421734),(1334,463926291520200745),(1335,127556637565063),(1338,3837377660034230853670),(1339,7121271975400315388054),(1346,69827176357919),(1348,30240126844950),(1350,1044961022799028276),(1355,3579064689608527888401),(1356,314473343748102608295335100441),(1357,68727664648261),(1362,1139540462862049332),(1364,1581176),(1366,139102986289204),(1368,8523595827),(1372,31435871780665638412476448),(1373,1044960471835836614),(1380,3246874684091592286213),(1381,563003283292266521),(1382,563000534983155732),(1388,614076294640225621443714646069),(1396,702645114888167556),(1399,1144019871287582878),(1401,16712114228),(1402,722987208486467894123423760388),(1404,127008694296791),(1412,16712106168),(1414,7342632904285098229892),(1415,38387490413869084560539692),(1417,139103590695076),(1419,828754151395762311),(1420,69827377684511),(1427,1013428127618302111),(1433,127008962355252),(1434,828750302635278469),(1435,4021840609816753848364),(1441,238718270792998917),(1442,1139534415212847257),(1443,423386749323370515),(1447,8449622213886458642565),(1451,648587070180499485),(1452,123709488111775),(1453,4564074523098005924568261659533341),(1462,67102135271649454511538321),(1476,8781650092015765151889),(1478,127008694124680),(1483,127008023117957),(1486,8523849838),(1495,35737684934685),(1496,32946549349750620708782124),(1497,2109620692289712716710386317246500),(1502,123709823836367),(1506,8707908152265479807098),(1507,122060220588167),(1509,1040453574142902404),(1514,138003139313814),(1515,3246811622151735681029),(1519,1139541010806202527),(1521,292766963879583761),(1522,572008833413799961),(1524,25993897505195122300600324),(1525,69827377872990),(1527,1824005133320118278),(1528,3691192339),(1530,4685909893919765954589),(1532,9335092863051082571796),(1535,396364600662482969),(1537,37479061866046405432672284),(1543,30240126918697),(1546,3837386691973973729321),(1549,1004420928229703839),(1551,8254840870),(1552,122060220809239),(1553,391843407506776071),(1554,7674638256169058181253),(1557,98531513050719486512644174),(1561,982941922646356913473246666773),(1566,779210707002597512),(1567,3837386686477556654159),(1571,53330676359185),(1573,1040453574142976132),(1574,118209782145156),(1575,69827176046639),(1578,722988418740655753939327975428),(1579,563017030878896181),(1581,123708950970527),(1584,549710363109187388973622886534),(1585,222656205463556),(1590,69822679752751),(1597,405368501919383568),(1599,127008492937426),(1602,999917328870596761),(1608,12885393440),(1610,16711983288),(1613,828750302635262087),(1614,468430990793433129),(1616,68727664549933),(1617,4058752127208774164559),(1618,139103322202271),(1620,486445941273698372),(1628,129757943177392),(1630,15101313184),(1633,4612122915975123410969),(1635,3579064696205866115094),(1638,15503999183),(1645,549493036447866899),(1647,1044962122244219013),(1653,716156463458975889),(1655,30240126787609),(1658,35736879628305),(1664,53330676416543),(1666,1139538264443338916),(1669,123709689569486),(1670,292763116192899092),(1671,58337607600936672474431647),(1673,139105000005852),(1674,35738154672153),(1676,1031448024155627655),(1678,35738154688537),(1681,1013428127551135879),(1682,125909182128261),(1687,127008022667411),(1690,4464575992129231691817),(1693,139103590424764),(1697,968361891083747463),(1701,968375085693083783),(1705,70126220505421030842097719),(1706,123709756727446),(1707,2398315442904628437009),(1708,1144037465621373086),(1711,35737684926493),(1715,1067480670338154694),(1725,727940178971584252433408524294),(1728,423386749323370518),(1731,4464548966684787662880),(1734,999917328065290393),(1740,572023678968258585),(1741,68723839066141),(1745,1067443828376248418),(1748,3246919713490326421521),(1750,8560302678328582004868),(1752,130857387729111),(1757,572025879535558743),(1760,139103724937380),(1763,1130531065322324095),(1766,53330676514847),(1767,38387859321730061237231641),(1768,4685909892270431789088),(1769,9372008966515296960686),(1771,1139538264174731440),(1775,1013406683718885509),(1778,1044960471164297352),(1782,56628540252201),(1783,178128199131140),(1787,454892702778163205),(1788,3837386660635610390535),(1790,123709823361169),(1792,396364600662237203),(1793,33539064520742),(1794,4685941425712012869679),(1798,12483698833),(1799,423386749323124755),(1804,572005537026596895),(1806,67103315957858958371430554),(1807,76473782561670216627486877),(1809,1013431975707672733),(1810,69826371084375),(1811,1013428127350055059),(1813,38386900045993434027507756),(1815,436900846807654432),(1818,9371954918371362455710),(1822,299611715862578624195939508249),(1824,139104194724045),(1825,4686017983609291030598),(1828,122060220588179),(1830,454892702778335252),(1840,544994935452770372),(1843,15369609380),(1844,47832447229977),(1857,69827377856604),(1858,117655865073689),(1862,35737349382169),(1863,69825297047590),(1866,3984965149814423920645),(1868,53330676416537),(1870,69827377856572),(1871,702640713217089569),(1873,35737684910105),(1874,8523409190179820527769),(1879,68723436593188),(1885,9335178530961617551548),(1889,563003284097769497),(1892,4462635249165255850931743397904516),(1897,554003234286264358),(1902,3247018792682128572423),(1907,4686035993059998187599),(1911,563017030409134125),(1913,123709890871453),(1915,136345952133145),(1917,626471413061253009550160543838),(1919,3726535066004918345748),(1920,1382787770408599082056113748656015446624059398),(1921,454899300049461268),(1923,7010591510957521100935),(1927,139103590686896),(1930,441397847553171511),(1932,29139474259987),(1934,7121271975400583823510),(1938,1013398437112299536),(1939,292763115857453076),(1941,134155922612429),(1942,17531453764973553806098438),(1944,139103321694361),(1945,139103322218524),(1947,139103590449316),(1953,68010268698597895616839708),(1955,106115557081140),(1961,720662262310944901),(1967,1044962122311065735),(1969,1819489987679658030),(1972,468430992873914404),(1973,3246771085906328821767),(1974,105015642783903),(1976,1139536614907035805),(1979,454899300049502253),(1980,15503843494),(1982,123709756547225),(1985,100615985488004),(1987,1013430876330262687),(1999,572017632728244265),(2004,1013431976714248337),(2007,139103322218702),(2011,76775497453693314849685697),(2014,1002758031399067142268909568004),(2019,3579064689608527872017),(2021,18135842856279375626797062),(2023,2040037),(2025,572025875844210733),(2034,76471568700152851494854813),(2035,5071174386037333283627667467509910),(2044,9335151509363181977757),(2046,824246153252077713),(2048,8523224525002106986646),(2053,1139536613564719249),(2054,562979093835259945),(2063,123708950962329),(2071,127008962781399),(2089,138003138920575),(2097,15053106167432971141196),(2099,292758717542432797),(2100,1842001386330562566),(2101,1002758030144688545256525856774),(2102,19647295278696244109811718),(2103,1040449725516931225),(2104,3800452665933490757639),(2106,11878801468),(2116,292763115588919313),(2118,139103322202327),(2121,436884901539864605),(2122,864744458326106141),(2136,257507245719818253582884552710),(2141,127008962699471),(2142,1144041864137384101),(2150,35736879620113),(2151,127557107581101),(2154,123709823328401),(2155,69827377766487),(2159,33539064520726),(2162,4685909892269961633817),(2164,572010482681241625),(2169,29319698045375944864243734),(2179,119860056588424),(2182,50512448813203952637728450889788850181),(2185,8302003220901925413017),(2197,138548934877277),(2199,2535571094356827459098052686889001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728370 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x236431f830f01d1 0x241c43d8cef00b6 0x248c48b834b004a 0x262012c92d1252) (w 0x94141405b810e 0x1e1a012c051032a 0x1c94225808d861e 0x54408e835f0e56)) (q (w 0x230446c829109be 0x26625f8463120e 0x217c1a090cf1835 0xa440a8811d06be) (w 0x12fc04c891311c6 0x1c0c494892308c6 0x26e0288ea31532 0xb0c1a68cbd1131))) (q (q (w 0x8240ad89c9047e 0x31b42ef848303d2 0x9c420280c90152 0x29ac4bc83dd01a2) (w 0x1443a3839106aa 0x1c9404640a988f6 0xa4426f835f1b8e 0x100c0a3890b118a)) (q (w 0x2647468d1d0642 0x3a8c49684bf08c6 0x39043788436811b 0x177c0c6409993e6) (w 0x1b8437882d90f2e 0x7e438887870daa 0x3a3468e83210806 0x13b43b0864511b6)))) (q (q (q (w 0xa442ae88250132 0x230c48489310ba2 0x118c054808d126e 0x94751809b1252) (w 0x52411c4025835a 0x1dc324809913be 0x134c55d8d67010e 0x12fc2ae8633205e)) (q (w 0x1442ca892508c6 0x24b40288e8508f6 0x96012828d1252 0x241a046c3fd120d) (w 0x249a04cc917005e 0x177c417408d811a 0x26e53584cf04e2 0x9601286f91259))) (q (q (w 0x144015809b125d 0x38204dc4bf08c6 0x26c49440a98412 0x32608588be8137) (w 0x262068cf6d0149 0x342074c0510056 0xa2c46c8f7706a6 0x104468e808d120e)) (q (w 0x24a425f82db01d2 0x96496809b004a 0xe649480391245 0x2ea012c92d004a) (w 0x1262046c3551686 0x18fc48b88d9042a 0x1d1c1c883df17f2 0x94494805119de))))) (q (q (q (q (w 0xaaa046c025011a 0x1554053409b8086 0x3c641548e98814f 0x58c0b4803b0862) (w 0x42ec06c40bb841a 0x1a6415740d98e7e 0x10c06c8927048e 0x4004031844b02ce)) (q (w 0x18fc46c843102a2 0x1c0c48380bb01de 0x1d1c23d83e3041a 0x234494802501d2) (w 0x3ccc6fe404380a2 0x2ee4608925112a 0x10c206ccea31b52 0xcbc5f181670136))) (q (q (w 0x3bc05d806b0412 0x3a4751804301b2 0x2ea021c08d004a 0xa4c04dd0cd1abe) (w 0x10c2ca828d1252 0x2342ba802500a2 0x24b4028802b125e 0x164c0f140258072)) (q (w 0x94496403980a2 0x4545648a5a804b 0x804130822d023e 0x1442ca80f5198e) (w 0x28540f380788087 0xdcc00c40798086 0x92c127807903fa 0x1a4c32680bf05f2)))) (q (q (q (w 0x66028835504fe 0xd5413f80431181 0x2f7c6e94043804a 0x237c10a80ed0936) (w 0x5341a584431a76 0x19bc02189170032 0x1440128cef0056 0x66028802b125e)) (q (w 0x10e483810711b1 0x26200cc01901d1 0xac49780798882 0x3a200cc0510032) (w 0x6601280191bda 0x8c424084050455 0x8342ca8ac912f2 0x2ae407d408d80a2))) (q (q (w 0x1941ac8af50c9a 0x1fa43f8806d0266 0x1fec3dd87b3106a 0x58c0b482630ffe) (w 0x1442ca88091206 0x15bc30e4065841a 0x3414276886f09c6 0x23c32580af081e)) (q (w 0x2e43d880370106 0x1442ca81d1041a 0x249c4c4873f029a 0x225405c87b1065a) (w 0x241c46c8a6700b6 0x19407b80ef0c7e 0x1c0c2ba820d03a2 0x64028808d0b2a)))))) (q (q (q (q (q (w 0x21bc30e4065804a 0x3414733873109da 0x103c422858680db 0xadc06887330e6a) (w 0x299c036825b01fa 0x230446c873f02a2 0x1a443498927120e 0x1654751870300ca)) (q (w 0x1440128019011a 0x196028802b125e 0x136c02e906b0171 0x159c53284af029a) (w 0x383c31c81c30a7a 0x248c2f488d31ba2 0x1654751820d03a2 0x19c4532408380a2))) (q (q (w 0x37440e185671c4a 0x3a8c04189230bd2 0x9400c820d0b2a 0x1440ca805100ca) (w 0x1a5c78c8a0080cb 0x299c036408380a2 0x230449388d90d5e 0x20c11f8247120e)) (q (w 0x37b41068ea30e06 0x19400c80250b2a 0xe4491408380a2 0x6b403280190106) (w 0x1b9413a81f08033 0x1c5465140398d2e 0x1963c988d70f2e 0x37dc4928f331399)))) (q (q (q (w 0x259c2018f630f62 0x84c50a8e0517e2 0x12d2041c28306aa 0x20d40bd8d7b0dc6) (w 0x2363fb87ef0ffe 0x1a12054c1f30151 0x100c4e540af842e 0x249c05788d91a3a)) (q (w 0x3a8c4928f331182 0x1b2c73040bb8506 0x2ef427684ef0946 0x44928f33211a) (w 0x2004046882b10ea 0x15d44048f030ffe 0x632680510506 0x20ac7b48def0cb9))) (q (q (w 0x2363268f6306e6 0x3ccc31f80af11b1 0x3dc0468d1d124a 0x3a8c04180bb0002) (w 0x601280190506 0x30ac2ff883310c1 0x1c543ad86790a3a 0xb043c987971d1a)) (q (w 0xa0c2ba80010dca 0x682000c0250032 0x58c0b48263022e 0x4847b540838b26) (w 0x20c07b80ef0f62 0x3a8c07080a90172 0xa0c49185931b32 0x2a2046c051124a))))) (q (q (q (q (w 0xb0423f84830826 0x44928283011a 0x2832000c0250032 0x15740a3838f062a) (w 0x28544928927120e 0x64141866f0826 0x434986910f1e 0x23607a802500a2)) (q (w 0x51c054c3371ee1 0x249404688c1124e 0x434986910032 0x3c3a046c02500a2) (w 0x248c71e88c10152 0x1a4c0468925124e 0x6414180510002 0x18c0b04001804a))) (q (q (w 0x7fc6868fcb0e3a 0x14434b80f50826 0x236405788c080c7 0x18c4928f330136) (w 0x23614180510072 0x24944918d9901c1 0x26c1048cf48137 0xa0c046803900c6)) (q (w 0x9400c800100a2 0x30940064001835a 0x6000892c8033 0x87c1a781770031) (w 0xd0c01e8a888033 0x46444e804502ca 0x71c4214025942a 0xb4401280031bee)))) (q (q (q (w 0xd54249889d0232 0x16543aa822f142a 0x230a001c00100a2 0x10c49140258192) (w 0x960128039922e 0xe0008acb0006 0x1a2c32581c70e41 0x12fc08f8a8904e2)) (q (w 0x248c02282d108c6 0x3f4c0f7822f1252 0x3dc000875506aa 0x2b2c012800301de) (w 0x435c00089650002 0x165400083310002 0x62001c1ad00a2 0x15840e440198ac2))) (q (q (w 0x22541a5808702ee 0x82c0a6891711b2 0x27242e5823f03d2 0xe4433781fd0ff6) (w 0x3f4c1aa827f12ca 0x654028859503de 0x17c834402580a2 0x1642728c7b0926)) (q (w 0x1dec23985bb015a 0x7d426885f121ca 0xa9c2dd8048807b 0xe456588c08087) (w 0xf40018001004a 0x1442ca87550bda 0x1440ca80010006 0x652001c0011d86))))))) (q (q (q (q (q (q (w 0x418a012c05121ae 0x30fc31c40398b76 0x270c51c403d8bce 0x40128002808b) (w 0x961fc8c4a8007 0x245c024cb5911b1 0x1aec01288d880bf 0x2492012caf9097e)) (q (w 0x18e001892300be 0x32a2043c2f5122d 0x2492046ca9b0d86 0x18c7348051010e) (w 0xd2c38840638006 0x249467780868137 0x18e031800300a2 0x4031866b0359))) (q (q (w 0x174c02d88948153 0x230446c81090b2e 0x164c20a83f71632 0x21b202dc0f500a2) (w 0x1442c985f320e2 0xdec59b824f13a2 0xfdc4658809030a 0x10544bf8e9d09f6)) (q (w 0x6b402d80510b26 0x403180030152 0x544711812a80b7 0x1aec46c8907042e) (w 0x2a606e88c11246 0x16c4eb80f500a2 0x1440ca800100c6 0x2a2056c003124a)))) (q (q (q (w 0x129c03840af93ae 0x1dc006812b0aa2 0x236472489b502a2 0x285448389230d76) (w 0x2b402d89d7082a 0xc492800100c6 0x14475180ae8007 0x245c024892280b7)) (q (w 0xa94535404980b6 0x124000406382ca 0x14402d80868093 0x126000804919de) (w 0x3f4c60780631391 0x16202dc3551686 0x2ec202ccc7b00d6 0x17b4536880b1416))) (q (q (w 0x9440ea8eaf0326 0x3872031c755048e 0x225400c818301a6 0x230448388d91f8e) (w 0x1ae19889171596 0x1ec44bf83731bf1 0x3bc07b87ff016e 0x17b402180510d2e)) (q (w 0x2e743708db11252 0x18c49389230eaa 0xffc0db404381de 0xa5c21782d91fce) (w 0x16cc34b80a51252 0x403402280bd06a6 0x8540a8805105b6 0x6418e404588ba))))) (q (q (q (q (w 0x2fac2ef81e512b2 0x19446d88f5f0dc2 0x117410a8151097e 0x142449440718d5e) (w 0x3ac022804300e2 0x230448b892700d6 0x18c49188d9120e 0x24941988acb0eaa)) (q (w 0x1240e580010006 0x30cc02d404380a2 0x3f4c49281ef0ff6 0x11602881cb181e) (w 0x16ec2da851700b1 0x249426885f121ca 0x72c00180450086 0x10e02880010092))) (q (q (w 0x73a022c41503c1 0x6140224049830a 0x16602885931dba 0x1c7c4428ee70211) (w 0x2ac0d3912f02b6 0x3a8c27d80590b86 0x10544bf8c570672 0x164c3158755010e)) (q (w 0x42ba8051120a 0x2492001c0430006 0x10c0018059a1ae 0x645581ad0002) (w 0x192001c1510255 0x22431940438462 0x3c4686405b88c6 0xd5400081591abe)))) (q (q (q (w 0x100c83a406392ce 0x12aa032c9f31bae 0x118c14881b3026e 0x357c10e88d880d7) (w 0x15745c683af0762 0x2494335892d0112 0x245a038c4630002 0x4492807104ee)) (q (w 0x1482038c051032a 0x1de0008229043a 0x44038c0711251 0xdd406783768023) (w 0x245a055c00102b2 0x248a056c1ad0cd6 0x254c231892f1aa6 0xac33780710c56))) (q (q (w 0x6ec46040af80a2 0x245c6e690930806 0x4fc71a85ad11b2 0x1ff42b689a918fe) (w 0x3794015862b02fa 0x253c01689ef1576 0x12fc274804b0112 0x1c405784630002)) (q (w 0x29aa016c0510cde 0x13c1a582c904e2 0x404484630002 0x1c0c351402d805a) (w 0x245c1df8291115a 0x22423181ad120e 0x18ac4a9802d0002 0x13e028866f00e2)))))) (q (q (q (q (q (w 0x13c016806b120d 0x13840cc404f8002 0x1e6c483406b827e 0xb6000802d009e) (w 0x2152027c2771249 0x13ec2fc85f3033e 0x3a744bf895b0902 0x2c4974071882a)) (q (w 0x435c057c051005a 0x241c0388916816f 0x16da05cc0af016e 0x2ee747879712be) (w 0x2f6028858f0bd2 0x343405fcf311181 0x25e40888ad901d6 0x1dc00083550e8e))) (q (q (w 0x245c02880bd124a 0x2e44968929120e 0x13a03bc0af005a 0x13e03b8001016e) (w 0x163c70c809d11b1 0x13c49689070506 0x4057807708f6 0x119c164404f80a2)) (q (w 0x5b203bc3ad03b6 0xc9a04ec2111486 0x104c6e8899b1c5e 0x274460820717ea) (w 0x2240a68077051e 0x1c0c46c813d10fe 0x13c1df858f0bd2 0x14448b80af0002)))) (q (q (q (w 0x1b7c4c5852080ef 0x245c03b89250112 0x1de000804f077e 0x249403b8021009d) (w 0x24b204ec051016e 0x13c03b809d005e 0x248c028802d0016 0x249c4c48eba8017)) (q (w 0xb14187823f1ed2 0x100c0a6817d003a 0x24b446083210f82 0x7ec6e6877b024a) (w 0x2240088d010be2 0x259c118857500c6 0x414c53582711416 0x2c00089790222))) (q (q (w 0x13b42778b0e8023 0x2364533840509c2 0x10c00088c10156 0x15d4031835504fe) (w 0x282c4b389790462 0x4449689290016 0xac4978907005a 0x8dc483401180a2)) (q (w 0x24bc00ec00102b2 0x245c028802b0022 0x2ac846888e8023 0x13e05f89248087) (w 0x230449282290085 0x18c49683550002 0x259c2ba801112f2 0x3cc445e40438016))))) (q (q (q (q (w 0x32f203bc0011abe 0x27646a821d0c1a 0x4005890b00ee 0x4600880431226) (w 0x13741f58507098d 0x2242ae814d02fa 0x4600889168087 0x24bc008801d122d)) (q (w 0x35a008c0510056 0x262439f87ad02fa 0x22449688c1124e 0x144349800b0002) (w 0xb46e684031252 0x13843d684ec803b 0x24b4460892714ce 0x4349808911b2))) (q (q (w 0x2c4f8801d00a2 0x3fc4ea89ee80ef 0x13847a98ad909da 0x4fc1088a670112) (w 0x1dc4a488e11192 0x1d1c00089f1003a 0x1a44028800b005a 0x13c496401d8022)) (q (w 0x1de6af8001003a 0x15d446c86bb0c8d 0x1dc0058001124a 0x2e7200ec917003a) (w 0xb453589290ce6 0x24bc483801d0022 0x2008c0510056 0x4648380110282)))) (q (q (q (w 0x3e200ed0951181 0xac46c806b0aa6 0x440008051005a 0x27ca00ec01d0016) (w 0x233409584810806 0x7a40a288c5117e 0x1ad400e8089131a 0x1de000800b0022)) (q (w 0x24646aa80431231 0xac01680771abe 0x1ad400e814500a2 0x10e00580010022) (w 0x7a4021806f1921 0x4435a8089131a 0x2652021c00b0002 0x740218a03175e))) (q (q (w 0x2244c681e90d6a 0x40088145077e 0x42f453b401d8016 0x53435082cb0512) (w 0x5141df80890696 0x4028802d0056 0x2e00e800b0022 0x4632987450e6d)) (q (w 0x2c45e8ded1191 0xb60898916803b 0x40ba8043844a 0x2c02887470542) (w 0x1de4f8891680df 0x712055c06f003a 0xb2057c94b1bda 0x43c01384d5014e)))))))) (q (q (q (q (q (q (q (w 0x1d1c150817300de 0x12fc697800b00a2 0x2ac00089a90ada 0x40218a46804f) (w 0x2c02887470542 0x10c03b88c08087 0x9c09c8143001a 0xb400540278002)) (q (w 0x24940008027010a 0x10e295884c804f 0x1be46c80970015 0x51403780e30a41) (w 0x10a037c0270002 0x162c2d580751ab2 0x3fc08289d5001a 0x1484028802b0002))) (q (q (w 0x9c000814500de 0x350c36d800c8087 0x1be0a282111ea6 0x2c44a8d571181) (w 0x514675806f1d3e 0xc3c3c5406f8002 0x1cd42a2892d086e 0x2f5450880450e4e)) (q (w 0x275401b80750cc2 0x51407f81051486 0x3c9c000806b09c2 0x249a03bc00b01d6) (w 0x44608eff02aa 0x29e028802b0016 0x3bfc4968103124d 0xc400588c113d2)))) (q (q (q (w 0x3ac03b80a68157 0x4021806b00de 0xac0ae4043804e 0x43a053c00100a2) (w 0x1bc07580770156 0x34bc8378731014e 0x245c00080270086 0xc8c23f4027924a)) (q (w 0x9c0d640438016 0x1d8c14a8476804f 0x3043c583ab0752 0x3c9c021887680df) (w 0x433446a40778016 0x1d1c00089790476 0x4fc00680510016 0x5c464d81110272))) (q (q (w 0x14400587470542 0x401382290336 0x1dac0aa8010814f 0x2c02887470002) (w 0xdac2b781891e62 0x1d47a9800d1a5e 0x5bc6aa802b0256 0x40a280510452)) (q (w 0x1902008c027014e 0x450485291a16 0x2ac472640a78c1a 0x177c3938e1f128a) (w 0x36345ea8a110cc2 0x275468c8a070542 0x2c3a380751a96 0x340a1822900a2))))) (q (q (q (q (w 0x11403b84030002 0xdc075800b1e4e 0x3fc082800d004e 0xac49780010022) (w 0xde1d2801180a2 0x2362022d0890015 0x18c4834037806e 0x1d1c1508ea5003a)) (q (w 0x9c01b80110aea 0x76028800b0002 0x29c2d9897f1259 0x4fc00888691aaa) (w 0x40138037043a 0x8744b0816e80c7 0x4306813f1c92 0x294299805280ef))) (q (q (w 0x3924630819703ca 0xa40588fae80a7 0x8c029827b0abe 0x1cd403b89bf021e) (w 0x747248c851aaa 0x4fc504801100c6 0xdc3068001043a 0x144015892f004e)) (q (w 0x102c0bc4011922e 0xc640928f2d0eba 0x2c1aa8129072e 0x136c29585aa803b) (w 0x136425489268047 0xa603f8332804f 0x24a201bccdf0665 0x1abc01140538d2e)))) (q (q (q (w 0x162c028802b00ea 0x8e00084c10286 0x2c49e8ded1215 0x12b437b85aa80c7) (w 0x50c2c58d59000e 0x14401580010982 0x37b400540238046 0xaca03bc90700eb)) (q (w 0x300c0b782df00ba 0x3cb40068a6101fe 0x44409282271ea6 0x303c4b888c912ce) (w 0x17c43bd8965003a 0x1dc470894b121e 0x4423d80630046 0x144005802b0002))) (q (q (w 0x1bdc6d884ac803b 0x2f2c2d58d590a6a 0x1e25f80070286 0x12fc0bf874d0b55) (w 0x7448380510056 0x271c3be88ce803b 0xac0d8859f0bbe 0x4400e823500a2)) (q (w 0x2c26287550002 0x44000801d168a 0x144005802b015e 0x219c5cb800c8047) (w 0x8c2ae80011a5e 0x27a4460401d803a 0x1d04017892d124a 0xac00e80010022)))))) (q (q (q (q (q (w 0x84028402380a2 0x8c497402f8022 0x7401780510056 0x1440058053003b) (w 0x3401480268047 0x8c69784bf000e 0x1a6434880010056 0x8e028800b003a)) (q (w 0x3edc013c867006d 0x167c2ae86090a16 0x743488023046a 0x44028802b0002) (w 0x8e03a8928803b 0xd540058e4d124d 0x8e01189068053 0x86c0b780eb0051))) (q (q (w 0x25844f7869f0022 0x1ac25f8d2f027e 0x8c4838001003a 0xeec51e80da8047) (w 0x4fc10d84e10046 0x460088001003a 0x29844e481b91e01 0x17a443f8b47048a)) (q (w 0x40ac8c230b1e 0x2c607835500a2 0x8e0088922803b 0x257c121851f14c9) (w 0x8c46f6887f0f2e 0x303c011801d0bd2 0x241c015800b125e 0x1440088953124a)))) (q (q (q (w 0x741028022803b 0x76028802b124a 0xa0c27b8413017d 0x241c0058001125a) (w 0x2faa014c01d0c56 0x1abc2ef84ed0482 0x47be859f18b6 0xbe028802b125e)) (q (w 0x27fc4bd88d9124e 0x8c03889170002 0xa4015892f120e 0xde028801d0c56) (w 0x3df42ae8c5b063d 0xdc20e88c10002 0x1c446c89ff122e 0x24bc014802312f6))) (q (q (w 0x2c000801d0c56 0x7602889070056 0x1efc0ee81ab0a91 0x3fe461e84ed1eda) (w 0x402c04281b5086e 0x1cfc028802b0022 0x4108813d0d9a 0xb647b68fe48053)) (q (w 0x4404281b5187a 0x2cda01bc001027a 0x1240ce90670126 0x121c4bf83390b82) (w 0x4ba024c4210016 0x1ba4259867519b6 0x38941e0875b1c86 0x70c3d988810ace))))) (q (q (q (q (w 0x24846e881a70a06 0x23040148895041e 0x23642f4801d0722 0x249400589530e06) (w 0x40ac802b125e 0x144011892d0022 0x37442c48d868053 0x104c103804320ce)) (q (w 0x24942f4887f12a6 0xac497800b0022 0xa4021c0510046 0x20ac2518d348053) (w 0x38bc0338061050e 0xacc53a8921034e 0xdc44a832f041e 0x741c884030822))) (q (q (w 0x230410885e910fe 0x254c38188d90086 0x4015892f124a 0x8c008800b048e) (w 0x13c452f403780a2 0x2c01b88650bfa 0x4449285e912a6 0x8c028802b125e)) (q (w 0xa64968029124e 0x225479280850399 0x1abc2ae80451abe 0x24b43158001009e) (w 0x3ac7fe40378052 0x357c77f889511b2 0x74000804f008a 0x18ac01b89270016)))) (q (q (q (w 0x24ba014c92d0052 0x144011802b00b2 0x1544b940378052 0x1b042ae8f871e86) (w 0x1d543bc85b318ae 0x2c6446c821d082a 0x2c015892f0052 0x14446080010046)) (q (w 0xa432a8049006e 0xde028802b125e 0x3abc3ff801b18c5 0x91c0ea88650b52) (w 0x10543bc84fb0672 0xac497875518ae 0x6e01480510016 0x6e00d8037124d))) (q (q (w 0x24b400e83910131 0xa6028802b0036 0xac497802100b1 0xa400e801b122e) (w 0x8a00dc0510046 0x1a4431589531aa6 0x2c00d86971252 0x760288011032a)) (q (w 0x34946e084591e1d 0x24a4483801d124a 0x6c34b8001125a 0x6a00ec00b00a2) (w 0xa6028800b00a6 0x13b4367855300a9 0x16cc0db8187006f 0x100c74188d91182))))))) (q (q (q (q (q (q (w 0x49c59b851301d6 0x23fc3ba8243111a 0x2b44dd8b4710fe 0x303c4f485e91b76) (w 0x241c3aa8b191fa6 0x1a5c34c86910002 0x2c31589530036 0x8c014801100a2)) (q (w 0x144015892f003a 0x8d401788d88053 0x13fc49189171632 0xa44928907125e) (w 0x2c0088001003a 0x1a6449380510056 0x46028800b0036 0xdac3b085a70f15))) (q (q (w 0x9a427184ed05e2 0x23746e08ccd0952 0x9b439f86991312 0x443288f5f125a) (w 0x14400586971252 0x81400ec01b0d22 0xa601180510056 0x290c779818b006d)) (q (w 0x34940068a2d199a 0x24a400886511ebe 0x1a5c0008029124a 0x6c348800b00a2) (w 0xbc5ab88c0805f 0x2c0088021122e 0xa44928051003a 0x3ea42d98acc805f)))) (q (q (q (w 0x1eb407584ed0c0e 0x2364017808519d6 0x34946668a2d1632 0x245c32884150046) (w 0x249449789290042 0x1a5c000801d0052 0x144015800b0036 0x6c34c89270022)) (q (w 0x1f62000c0510016 0x48c879400b8bbe 0x74a008c20d0b2a 0x6e000825f07f6) (w 0x7600084351009 0x100c36088bb0cc9 0x1f3c0488e988043 0x8e3aa820d1942))) (q (q (w 0x2484049855912b5 0x13d40d140298eaa 0xde00090b0805f 0x4021c035122d) (w 0x76c4508986808b 0x414783b30586 0x25fc4528e9c8093 0x41e588aa809f)) (q (w 0x3408088aa80a3 0x10d401883370dfe 0x199c45d88d11162 0xfec12f86cd1a0a) (w 0x55c11e40538002 0x13b453786ad162e 0x1ac416581db0fda 0x5f402580891cce))))) (q (q (q (q (w 0x42ce83fb04be 0x3403e87ec8097 0x16742ec804a80ab 0x22ac000862b08f6) (w 0x12e491805100a6 0x256a029c02b1255 0x1c006400b8016 0x3cac6978a8d00d6)) (q (w 0x435787430ca2 0x162c09f88d8800f 0x12bc74785df0be2 0x24a434b8279193a) (w 0x18ac0038059925e 0x1f7c41b4007920e 0xd7404784b50262 0xe541cd86e30cea))) (q (q (w 0x18613c8f9f193a 0x14c02580071255 0x22aa003c8ab1246 0x1c021404b808a) (w 0x22c2003c8ab0002 0x15445d8073104e 0x12241fd8dc11a0a 0x10e000825f0e86)) (q (w 0x14402182051259 0x24a2029c0070056 0x163c2bc80639aa6 0x19c34b806280cf) (w 0x24bc483858f0d5e 0x4b4003802b00a6 0xbf2003c0070056 0x14e00080e70e66)))) (q (q (q (w 0x1ef2003c0071255 0x30840b14063841a 0x3ac2d986350bbe 0x1cc4031838d0f16) (w 0x2624682872b0e66 0x248c49780dd125a 0x83401587430caa 0x3bdc00083fb04be)) (q (w 0x241a031c007120e 0x455240118022 0x1d620b88c080e3 0x3744c4892d00e2) (w 0x1c6015892f0caa 0x1b842578b890059 0x24a434b8f9f193a 0x177c87488d92176))) (q (q (w 0x248c03885b30c6a 0x834008806308f6 0x1c015892f1dee 0x4418780748023) (w 0x24bc06e892d00e2 0x4648380070056 0x1b642df843b1371 0x8474140638002)) (q (w 0x24b4026806312fe 0xd2c21e82c30596 0x1d0c12f83fb078a 0x86000802b125e) (w 0x3ac00780531d91 0x225454b8fc70686 0x10ec3578e670032 0x3052007c001042a)))))) (q (q (q (q (q (w 0x103c494864b0d2e 0x3ac0de809f1e56 0x225413282671f8e 0x20c425a8019001e) (w 0xdfc00f8813107a 0x10ec3aa80210e86 0x236449188e7042a 0x4015892f21d2)) (q (w 0x82c00c8894801f 0x16ec2da88e7001e 0x43a446c892d2256 0x248c48b802b125e) (w 0x272a007c0010b66 0x245c2d9800f0cb6 0x178c017400f8002 0x7e1bf86350c76))) (q (q (w 0x225446088e70031 0xb9c00f820b0402 0x19543aa897f1d06 0xac49790e911b2) (w 0x400a40198002 0x435c0078018802b 0x245c00a892d120a 0x1c77b802b125e)) (q (w 0x1e49589070022 0x3e0008a631155 0x3f3c00340118d66 0x15e40058922800f) (w 0x26b42ce892d0d2e 0x6600088ab032a 0x1cc07290750595 0x10c2448055125a)))) (q (q (q (w 0x1d0c12f83fb0796 0x22ac01a89170cde 0x400389250032 0x366c2bc89928043) (w 0x254496402f8d2e 0x3e7c370802f009b 0x65400c88c10042 0xd448b8007124a)) (q (w 0x225200cc0011156 0x394240820312ba 0x10c2ce892d1182 0xd448b825f0796) (w 0x252010c0011156 0x24b400e82d90de2 0x1902017c0011666 0x6543aa855d05da))) (q (q (w 0x10e00389250452 0x3de414d830b0e21 0x13b4377854b10ce 0x249402185cf0b92) (w 0x10e494869b000e 0x63c27685db1f0d 0x2364514821d19d6 0x248c4a3800d1632)) (q (w 0x40bc69288671e56 0x84017876d0086 0x65400c89290d36 0x22ac49280111256) (w 0x6600080070e86 0x1f32010c0010715 0x41c6402f8002 0x14e00083848087))))) (q (q (q (q (w 0x2bca02ac0010201 0x44e740638002 0x1ce000874280e3 0x99203ac00106c5) (w 0x432d40778002 0x1fe000844880fb 0x27b2047c001088d 0x442e40918002)) (q (w 0x27e0008a3e8133 0x3d1a052c00110c5 0x434040a78002 0x2b600088208157) (w 0x22da057c0011161 0x447340b18002 0x2e600087f8816f 0x23b205ec0010705))) (q (q (w 0x40f540bf8002 0x32600084288183 0x28a002c0010009 0x434e40a38002) (w 0x35e00089ac819f 0x26c206cc001135d 0x44f140db8002 0x38e00089f681c3)) (q (w 0x2862073c00113f1 0x452e40e98002 0x3be00089d281db 0x3152078c0011559) (w 0x406f40f58002 0x3de00081de81bf 0xef2062c0010189 0x44a340f98002)))) (q (q (q (w 0x3f600083b481f7 0x27aa07fc001076d 0x421d41018002 0x41600081a88207) (w 0x250a083c0010c85 0x415c41098002 0x43e000825e8217 0xf2a01ac0010069)) (q (w 0x41e241138002 0x22e000808a822b 0x972050c0010141 0x402b41198002) (w 0x47600083b280af 0x5aa090c00104ad 0x42e641258002 0x4a6000882c824f))) (q (q (w 0x14c2095c0010fc5 0x449f412d8002 0x4c600086fe825f 0x54a099c0010741) (w 0x427941378002 0x50e00084448283 0x5c2000c0010569 0x28c4c1800d00aa)) (q (w 0x106429b4055937a 0x294c4ad8b9d0812 0x52600389248147 0x6c7d7854b0265) (w 0x24aa00dc149125a 0x6c7e7801901ba 0x4ce0ca892a8037 0x13200dcfcf0036))))))))) (q (q (q (q (q (q (q (w 0xb620a9cf9f0dc2 0x25478780ad0622 0x40bc4a480ad803a 0x11ec7e783e102a6) (w 0x3747e7813302b2 0x24ac00c81490036 0x3f3c49581951f9e 0x54e01586bc8037)) (q (w 0x24aa00dc01b0032 0x6e00d865507a6 0x26c12983170585 0x157448b81150696) (w 0x6c1fd810f205e 0x196464e41558292 0x9e460f87950736 0x1e003828282af))) (q (q (w 0x24bc817800b1251 0x55400d8149000e 0x1e7e7892b0056 0x1c48b81531551) (w 0x1e48380190036 0x15200cc40312a1 0xfec024401b843a 0x49c08788ab01f6)) (q (w 0xae003811d0252 0xfec0578289115d 0x4740878075125a 0x25fa0a4c007024e) (w 0x54e0ca89250db2 0x399c6d6808110f9 0x54c1fd810f000e 0x12407c819b0806)))) (q (q (q (w 0x4a4087812707f6 0x24aa040c007023a 0x1c04081538322 0x16e41fb803e8103) (w 0x1d544bf84850b82 0x15c32a81951d0a 0x1c06f89291246 0x12407c808102a6)) (q (w 0x474094810f07f6 0x52400381270806 0xa24161402b8056 0x245c1fd834b014e) (w 0x1c093811d021e 0x13ac2d5402b8056 0x26403b80cb00de 0x4940068b0d015e))) (q (q (w 0x3f40738a2d025a 0x11ec03a807301c2 0x334086403f800e 0x1b45f480311ff2) (w 0x98c03486af1e6e 0x10c075816902c6 0x15d403a839100e6 0x236445580070056)) (q (w 0x17b45f784228063 0x1b8476983e50cfe 0x22542b086af0e1a 0x9c41568321065e) (w 0x8fc03b8df901a2 0xac34b857500ea 0x10e00380df1252 0xc5c44a86af0725))))) (q (q (q (q (w 0x2bc5f180d10616 0x10c0188403011e 0x22ac17d870311b2 0x15c03a8925007e) (w 0x1c0158141125e 0x3ebc39682ee8063 0xc403989cb0f0a 0x1341888f0e807f)) (q (w 0x2624018803f015e 0x3252018c92d0caa 0xc4495803f81fe 0x7dc2404031800e) (w 0x1d403980fd0087 0x126003803100ae 0x200401c801f1d05 0x24940e585ed0afa))) (q (q (w 0x24c49087550caa 0x1c02b80df1252 0x25c46c401f8056 0x2d3c43e815100f6) (w 0xe3c5e38e49001a 0x22ac00f80d30d5e 0x24ac003802b0092 0x1c01f80310266)) (q (w 0x4cc4a987028063 0x6bc01889251256 0x3f40564039800e 0xe4003892d1156) (w 0x248c58c81328073 0x4600880390062 0x24aa00fc01f1255 0xc401cc9231b32)))) (q (q (q (w 0x1c01f81330022 0x12601889228023 0x1dba026c0ad12a5 0x1a62f48dd10702) (w 0x344c06080b31f5d 0x262036c01d000e 0x1b40718077011e 0x419c0348925043a)) (q (w 0x39c460804d1242 0x124018805700e6 0x236409e80fd0056 0x24b2026c0070022) (w 0x4cc07e804d0086 0x1d403981351156 0xaca021c00700ae 0x8fc1908e0d0b06))) (q (q (w 0x1d8c3708b130e1a 0x1cc3c58efb0e56 0x288a026c6af0056 0x14f4026840300fe) (w 0x17a46e7899b0b66 0x37c494869700ae 0x20a026c02b000e 0x121444a87ff20da)) (q (w 0xc84706906707ca 0x3c3c460801d0dc2 0x13449280d7012a 0x248432a892d1312) (w 0x24ac74288e90266 0x1c02b80490062 0x2db200ec02b0086 0x1b8438686d11f06)))))) (q (q (q (q (q (w 0x256c5ce8ddf0bbe 0x2364190832f112a 0x1abc003802b0022 0x120c23d80e50aba) (w 0x7c049857d009e 0x19540998921003a 0xac021800700ae 0x22aa008c007007e)) (q (w 0x31448b401d806a 0xfc4958011000e 0x3544924007800e 0x225435284cc8023) (w 0x3a3a00fd0cd00b2 0x2240a684830fa2 0x7ec2f8801f0226 0x249448388d91156))) (q (q (w 0x1e3c48b89231256 0x241c87488d8803f 0x27ba00fc925003e 0x1ac25f86a5010a) (w 0x1a640308929005a 0x241c4558927037e 0x130407d402b800e 0x2240a681731bca)) (q (w 0xc60038113005b 0x84408c871902d9 0x4fc07680b70202 0xac018403f8226) (w 0x248c49588ab027e 0x200c836910c8057 0x1fec3d7811f0686 0x31b416f84070cfa)))) (q (q (q (w 0x2052021c4830902 0x200c3e587b5002e 0x142b588410b42 0x10aa00bc007041a) (w 0x192c326892908c6 0xdfc37080171e2a 0x3243ae83e510fe 0x31b4505811f05be)) (q (w 0x10c1ed848117e2 0x241c77b80dd1d32 0x140df89271256 0x1c00f802b041a) (w 0x3c5432687f48093 0xf9443f837f002e 0xb7c064875d1c06 0x2fc46368a0b023e))) (q (q (w 0x3a6402183db0902 0x24d449981cb0046 0x1410680491212 0x1c00f802b037e) (w 0x9aa00bc925122e 0xc405e8099019e 0x51407e80750022 0x50c09282d907de)) (q (w 0x1e3c0a18aef000e 0x4417d87028023 0x86402a401191b2 0x3f40188c47112a) (w 0x10407c401f82a2 0x4bc2018053125a 0x2c406584810242 0x22ac002811d026e))))) (q (q (q (q (w 0x15c0088151003e 0x248c00b892b000e 0xb2008c917124a 0x3ec0b94017800e) (w 0x4dc08e81450112 0x3bc052800c803f 0x40c10a8d0e8047 0x3c740118ae88057)) (q (w 0x4dc05f812f019e 0x1f408a803500ea 0xb400a8906805b 0x740e580bd125a) (w 0x46400640158022 0x43a40628906805b 0x340a681308063 0xac16a8121005e))) (q (q (w 0xae1a58115016e 0x14f4360814d1789 0x230436c8cc31d06 0xc446c834b0056) (w 0x740e580150eaa 0x22aa00ac9250022 0x540088035000a 0x24ac4918925000e)) (q (w 0x5600389268023 0x18c1fa810b0e9d 0x27a015c011003b 0x1c008802b000a) (w 0x1600880631612 0x2492008c14501d1 0x254c05d4005800a 0x142f485751256)))) (q (q (q (w 0x24a42318d528057 0x142ba892b12a6 0x934365402f8056 0x128407a8f691952) (w 0x21ac38d84af09ae 0x203c29e87e90fe2 0x266c0a68089107a 0x193401e83811c5e)) (q (w 0x15c2c785e90d26 0x241c07388c1124e 0x4645164031800e 0xa4407d83ab0042) (w 0x1d401889290142 0x22ac48389170226 0x14495892d00e2 0x4643184021805e))) (q (q (w 0x82018c3ab145a 0x31ea010c00521ae 0x1061c08069107e 0x10e08e828f1e0d) (w 0x10c01180411181 0xf40af8e2f1336 0xe410688d91eda 0x249c48b812f0d26)) (q (w 0x4742f48575125a 0x1bec4944023800e 0x17a4483811d0046 0x840eb802f1256) (w 0x16d463d4023800a 0xdfc6e7899b0bae 0x75c2f4820d0eea 0x8448b8755000a))))))) (q (q (q (q (q (q (w 0x7600e892b0046 0xac03386a51251 0x249c34c80e7120e 0x14495801d125a) (w 0x24840344021800e 0x8e2c7820720ce 0x245c01180211181 0x86002801d1256)) (q (w 0x8346e88a0b0385 0x163c01180211156 0x742f4892b122e 0x435c002401d800a) (w 0x2ac0ec401d803a 0x1400e86b9001e 0x22ac03c892a801f 0xd423d878f125a))) (q (q (w 0x1486b8005001e 0x2eca002c00f0792 0x92419287210ace 0x12da007c7b10172) (w 0x45c2b48e010afe 0x14492401d91d2 0x5340a58996800b 0x3eba010c0070aba)) (q (w 0x4407880f72226 0x1c43c780fd024a 0x31344ef4011800a 0x1a9466f8d6709a6) (w 0x8e003855d097e 0x130435881390059 0x1adc0a68089002e 0x9a00bc1130aba)))) (q (q (q (w 0x1a5c2bc40278d4a 0xb6349808c8057 0x8a40638001036d 0xfc03f81050202) (w 0x32000c1130ba2 0x4ac04584ed1a46 0x4234089807113e6 0x141c88016801b)) (q (w 0x5d459a8718805f 0x44c10e813f01b6 0xe603284ec806b 0xbc84680b508c6) (w 0x4234353402f800a 0x24b401788aa807b 0x8a44fa803c805f 0x64445403f80fe))) (q (q (w 0x3ebc27690d513e6 0x42348668929016a 0x8745934041807e 0x1042ae802711c2) (w 0xbc45580050f8e 0x2352013c923125a 0x4400688bd0032 0x22ac00280350002)) (q (w 0x8cc4f9803c8003 0x7b424088910806 0xfc00888bd219a 0x14008809d000a) (w 0x46038814e801b 0x9c000800d1155 0x5a000c92d1246 0x36002801f00b6))))) (q (q (q (q (w 0x17dc051802d13a1 0x2e744ad8c4f0a46 0x1d5477780930906 0x344914017802a) (w 0x4c01d89c0801b 0x70415882ad072a 0xa42e2832304e6 0x3bbc005895b0146)) (q (w 0x5434c80010eaa 0x177c33783608017 0x4941d5895b0146 0x15c0a280fd1242) (w 0x4005890700ea 0x64558923001a 0x22d2005c1091255 0x114000800b020e))) (q (q (w 0x15740a6809a8003 0x600088aa8017 0x177c006c0211259 0x32009c00517ca) (w 0x4c002800d8d76 0x437c24e40138002 0x34745f289210652 0x7cc08d8e8d0ee6)) (q (w 0x24a435280248033 0x4c00087c70032 0x3740004013800a 0xc8474640138026) (w 0x24b40a6800d028e 0x1284883400d800a 0x389c4378e610656 0x100c00889f30d82)))) (q (q (q (w 0x433468e8321112a 0x8c494855d1d1a 0xa008c005211a 0x4446c86bb0bd6) (w 0x14483892d001a 0xe00980150002 0x4ea006c1f3002d 0x4dc724874b0642)) (q (w 0x241c06980a9023a 0x4c001800d000a 0x106c5ad40118002 0x4400280a911b2) (w 0xe0018001001a 0x24a2004c0050012 0x177c005858502ae 0x245c3b9895b0dc2))) (q (q (w 0x4004800500be 0x122c49440018006 0x14003855d1972 0x1a6448b834b0d22) (w 0xc00a80010d26 0xc04380048003 0x36411140018002 0x449140038ba2)) (q (w 0x17419088568003 0x44402b81670906 0x1d408e82910756 0x41c000892a800f) (w 0x262004c77f0003 0x1c5420187851b46 0x120449680bd0ea6 0x15c46c8b19150a)))))) (q (q (q (q (q (w 0x400a8009120e 0x2400d80048013 0x2e02588ab00a2 0x241c14880750061) (w 0x6c348877f1252 0x2c34988ab000a 0x24ac000801500a2 0x24a423188f68017)) (q (w 0x25bc1cd8bff0cee 0x362c989070246 0x46005811d0002 0x20ac0b4823f0065) (w 0x100c4ee906d0132 0xcb4240869300ae 0x164c349805702be 0xa009c0150002))) (q (q (w 0x24b4001c07f13ea 0x24a400988c1042e 0x2f4006800711b2 0x46cc8593000a) (w 0x383c05c8720801b 0x144471587fb0ace 0x24a4326802d1196 0x241c02b80070126)) (q (w 0x343aa80dd1dde 0x1e00a80010b26 0x1c006c905010d 0x42ba80050022) (w 0xe2003c92b0016 0x2364352901f194a 0x22ac01585fb1252 0x22005c005125a)))) (q (q (q (w 0x2c48380fd0036 0x1400a86991156 0x85c00140098002 0x27748368fbc8007) (w 0xc4608bd71a2a 0x23644748921125a 0x36642c9800500ae 0x1ea2001c0010012)) (q (w 0x90c43c86c71d2a 0x1c741ad8a550dd2 0xe6c28e8047060e 0x25bc6c08397110a) (w 0x48c0158bf117fe 0x242c98003120e 0xe00080150d32 0x4441398091113d))) (q (q (w 0x17e420d84090186 0x294c3c985c50146 0x1d54777802b12b6 0x2600a80010d32) (w 0x2448380fd00a9 0x1445588d9043a 0x400380031632 0x38ac707800e8013)) (q (w 0x1a64326802d07ee 0x42c98755002a 0x1e92005c7ff0ff6 0x20dc00e87ab006e) (w 0x23a440087fb050e 0x2484049800b0b26 0x3cc483805711d2 0x3bbc004859301ba))))) (q (w 0x1c34c80030eaa 0x12c001c001002a 0x15d40028003001a 0x6083892b0002) (w 0x81070265 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h31 h36 h42 h56 h58 h59 h64 h100 h106 h108 h120 h123 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2728370 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3525,(R u1 Z3 1),(R u1 Z3 1)⟩,Z790,Z1496,Z2408⟩,⟨⟨(R u100 Z183 100),Z3825,(R u100 Z183 100),(R u100 Z183 100)⟩,Z956,(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),Z2630⟩,⟨⟨Z488,Z4047,Z488,Z488⟩,(R u21 Z1132 21),(R u101 Z1933 101),(R u120 Z2888 120)⟩,⟨(R Z644 u5 5),Z1328,(R (R Z2195 u59 59) u171 171),Z3204⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R u65 Z62 65),(R u65 Z62 65)⟩,Z812,Z1519,Z2428⟩,⟨⟨(R Z297 u69 69),Z3917,(R Z297 u69 69),(R Z297 u69 69)⟩,Z989,Z1712,Z2677⟩,⟨⟨Z521,Z4078,Z521,Z521⟩,Z1182,(R u37 Z1971 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z688,Z1375,(R u37 Z2287 37),(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3668,(R u1 Z99 1),(R u1 Z99 1)⟩,Z894,Z1541,(R Z2483 u108 108)⟩,⟨⟨Z400,(R (R Z3950 u42 42) u106 106),Z400,Z400⟩,Z1036,(R u100 Z1800 100),Z2753⟩,⟨⟨Z546,Z4140,Z546,Z546⟩,(R u120 Z1221 120),Z2026,(R u121 Z2979 121)⟩,⟨Z731,Z1429,Z2349,Z3376⟩⟩,⟨⟨⟨Z147,Z3753,Z147,Z147⟩,Z925,Z1587,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u65 Z443 65),Z3974,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1080 21),(R u37 Z1875 37),Z2806⟩,⟨(R (R Z586 u28 28) u140 140),(R Z1256 u17 17),(R u120 (R u100 Z2056 100) 120),(R u121 Z3137 121)⟩,⟨Z773,Z1445,Z2383,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3548,(R u65 Z21 65),(R u65 Z21 65)⟩,Z794,Z1504,Z2413⟩,⟨⟨(R u100 Z187 100),Z3895,(R u100 Z187 100),(R u100 Z187 100)⟩,Z967,Z1635,(R Z2642 u123 123)⟩,⟨⟨Z499,Z4055,Z499,Z499⟩,(R (R Z1154 u31 31) u151 151),(R u101 Z1938 101),(R (R u120 Z2906 120) u128 128)⟩,⟨Z650,Z1337,(R (R Z2220 u108 108) u123 123),(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,(R u65 Z66 65),(R u65 Z66 65)⟩,Z816,Z1525,Z2434⟩,⟨⟨(R Z323 u5 5),Z3924,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1001,(R u100 Z1754 100),(R u100 Z2681 100)⟩,⟨⟨Z529,(R (R Z4117 u42 42) u106 106),Z529,Z529⟩,Z1193,(R u101 Z1985 101),(R u121 Z2934 121)⟩,⟨Z705,(R Z1390 u123 123),(R u101 Z2311 101),Z3319⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3691,(R u65 Z115 65),(R u65 Z115 65)⟩,Z899,Z1545,(R (R Z2487 u108 108) u128 128)⟩,⟨⟨Z404,Z3954,Z404,Z404⟩,Z1040,Z1811,(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z551,Z4152,Z551,Z551⟩,Z1225,(R u100 Z2044 100),(R (R (R Z3099 u108 108) u123 123) u128 128)⟩,⟨(R (R Z749 u31 31) u143 143),Z1433,Z2359,Z3388⟩⟩,⟨⟨⟨Z155,Z3769,Z155,Z155⟩,(R Z930 u81 81),Z1592,Z2591⟩,⟨⟨Z455,Z4018,Z455,Z455⟩,(R u85 Z1103 85),(R u101 Z1891 101),(R (R Z2829 u53 53) u56 56)⟩,⟨(R (R Z591 u28 28) u140 140),(R u121 Z1274 121),(R u57 Z2080 57),(R u121 Z3150 121)⟩,⟨Z777,(R u21 Z1455 21),Z2388,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3555,(R u1 Z37 1),(R u1 Z37 1)⟩,Z804,Z1511,Z2417⟩,⟨⟨(R Z271 u5 5),Z3902,(R Z271 u5 5),(R Z271 u5 5)⟩,Z971,Z1646,Z2647⟩,⟨⟨Z512,Z4062,Z512,Z512⟩,(R u85 Z1159 85),Z1957,(R (R u120 Z2910 120) u128 128)⟩,⟨Z660,Z1341,Z2230,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R u65 Z70 65),(R u65 Z70 65)⟩,Z820,Z1530,Z2450⟩,⟨⟨Z335,Z3932,Z335,Z335⟩,(R (R Z1014 u28 28) u148 148),Z1782,(R u120 Z2686 120)⟩,⟨⟨Z534,Z4124,Z534,Z534⟩,(R Z1205 u56 56),(R u101 Z1996 101),(R u121 Z2942 121)⟩,⟨Z715,Z1421,Z2325,Z3325⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3704,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z904 u17 17),Z1550,(R u121 Z2516 121)⟩,⟨⟨(R u1 Z411 1),Z3963,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u100 Z1854 100),(R u120 Z2792 120)⟩,⟨Z557,Z1229,(R u100 Z2048 100),(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨Z757,Z1437,Z2371,Z3415⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3814,(R u100 Z174 100),(R u100 Z174 100)⟩,Z936,Z1598,Z2600⟩,⟨⟨Z465,Z4026,Z465,Z465⟩,(R u85 Z1107 85),(R u37 Z1906 37),(R u120 Z2839 120)⟩,⟨(R Z614 u108 108),Z1294,(R u121 Z2109 121),Z3167⟩,⟨Z782,(R u85 Z1478 85),Z2392,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3599,(R u1 Z43 1),(R u1 Z43 1)⟩,Z808,Z1515,Z2424⟩,⟨⟨Z288,Z3909,Z288,Z288⟩,Z982,(R Z1655 u128 128),Z2662⟩,⟨⟨Z517,Z4070,Z517,Z517⟩,(R u85 Z1169 85),(R u37 Z1961 37),(R u57 Z2925 57)⟩,⟨(R Z670 u69 69),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2278 37),Z3257⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3661,(R u1 Z89 1),(R u1 Z89 1)⟩,Z824,Z1537,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R Z349 u69 69),Z3940,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1020,(R (R Z1789 u33 33) u36 36),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z542,Z4132,Z542,Z542⟩,Z1216,(R u101 Z2000 101),(R u121 Z2973 121)⟩,⟨Z721,Z1425,Z2339,Z3351⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3746,(R u65 Z130 65),(R u65 Z130 65)⟩,Z921,Z1583,Z2548⟩,⟨⟨(R u65 Z434 65),(R (R Z3970 u42 42) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u100 Z1868 100) u108 108),Z2796⟩,⟨Z565,(R u57 Z1245 57),Z2052,(R u57 Z3112 57)⟩,⟨Z767,Z1441,(R Z2378 u106 106),Z3424⟩⟩,⟨⟨⟨Z178,Z3820,Z178,Z178⟩,Z945,Z1605,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z476,Z4035,Z476,Z476⟩,(R u85 Z1112 85),(R u37 Z1911 37),Z2849⟩,⟨Z621,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2188,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z786,(R u85 Z1487 85),Z2399,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,(R u1 Z5 1),(R u1 Z5 1)⟩,Z791,Z1500,Z2409⟩,⟨⟨Z184,Z3854,Z184,Z184⟩,(R Z957 u17 17),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2636⟩,⟨⟨Z491,Z4049,Z491,Z491⟩,(R u21 Z1133 21),(R u101 Z1934 101),(R u120 Z2889 120)⟩,⟨Z645,Z1329,Z2214,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,(R u65 Z63 65),(R u65 Z63 65)⟩,Z813,Z1520,Z2429⟩,⟨⟨(R Z298 u69 69),Z3918,(R Z298 u69 69),(R Z298 u69 69)⟩,Z990,(R (R (R Z1734 u33 33) u36 36) u42 42),(R u120 Z2678 120)⟩,⟨⟨Z522,(R (R Z4114 u42 42) u106 106),Z522,Z522⟩,Z1187,(R u37 Z1972 37),(R u121 Z2931 121)⟩,⟨Z689,Z1381,(R u37 Z2291 37),(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3670,(R u1 Z102 1),(R u1 Z102 1)⟩,Z896,Z1542,(R (R Z2484 u108 108) u128 128)⟩,⟨⟨Z401,Z3951,Z401,Z401⟩,Z1037,(R u100 Z1801 100),Z2770⟩,⟨⟨Z547,Z4141,Z547,Z547⟩,Z1222,(R (R Z2034 u36 36) u56 56),(R u121 Z2981 121)⟩,⟨(R (R Z745 u31 31) u143 143),Z1430,(R Z2351 u42 42),Z3382⟩⟩,⟨⟨⟨Z149,Z3755,Z149,Z149⟩,Z926,Z1588,Z2588⟩,⟨⟨(R u65 Z446 65),Z3979,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1081 21),(R u37 Z1879 37),Z2823⟩,⟨(R (R Z588 u28 28) u140 140),(R u121 Z1265 121),(R u120 Z2057 120),(R u121 Z3138 121)⟩,⟨Z774,Z1446,Z2385,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3550,(R u65 Z25 65),(R u65 Z25 65)⟩,Z795,Z1506,Z2414⟩,⟨⟨Z188,Z3896,Z188,Z188⟩,Z968,Z1638,(R Z2644 u123 123)⟩,⟨⟨Z502,Z4056,Z502,Z502⟩,(R u85 Z1156 85),(R u101 Z1939 101),(R (R u120 Z2907 120) u128 128)⟩,⟨Z651,Z1338,(R (R Z2221 u108 108) u123 123),Z3209⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R u65 Z67 65),(R u65 Z67 65)⟩,Z817,Z1526,Z2435⟩,⟨⟨(R Z326 u5 5),(R (R Z3929 u42 42) u106 106),(R Z326 u5 5),(R Z326 u5 5)⟩,(R (R Z1010 u28 28) u148 148),Z1757,Z2682⟩,⟨⟨Z531,(R (R Z4121 u42 42) u106 106),Z531,Z531⟩,Z1194,(R u101 Z1986 101),(R u121 Z2939 121)⟩,⟨Z706,(R Z1391 u123 123),(R u101 Z2313 101),Z3321⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3694,(R u65 Z116 65),(R u65 Z116 65)⟩,Z901,Z1546,Z2488⟩,⟨⟨Z405,Z3958,Z405,Z405⟩,Z1041,(R Z1817 u97 97),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z554,Z4153,Z554,Z554⟩,(R u120 Z1226 120),(R u120 Z2045 120),(R (R Z3100 u123 123) u128 128)⟩,⟨Z751,Z1434,Z2365,Z3390⟩⟩,⟨⟨⟨Z158,Z3810,Z158,Z158⟩,(R Z932 u81 81),Z1595,Z2592⟩,⟨⟨Z459,(R (R Z4023 u42 42) u106 106),Z459,Z459⟩,(R u85 Z1104 85),(R u101 Z1895 101),(R (R Z2830 u53 53) u56 56)⟩,⟨Z602,(R u121 Z1277 121),(R (R Z2086 u33 33) u42 42),(R Z3155 u117 117)⟩,⟨Z778,(R u21 Z1456 21),Z2389,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3557,(R u1 Z38 1),(R u1 Z38 1)⟩,Z805,Z1512,Z2418⟩,⟨⟨(R Z272 u5 5),Z3903,(R Z272 u5 5),(R Z272 u5 5)⟩,Z972,Z1649,Z2649⟩,⟨⟨Z513,Z4063,Z513,Z513⟩,(R u85 Z1166 85),Z1958,(R (R u120 Z2911 120) u128 128)⟩,⟨(R Z666 u69 69),Z1355,Z2233,(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,(R u65 Z71 65),(R u65 Z71 65)⟩,Z821,Z1532,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z346,Z3933,Z346,Z346⟩,(R (R Z1015 u28 28) u148 148),Z1785,(R u100 Z2687 100)⟩,⟨⟨Z538,Z4125,Z538,Z538⟩,(R Z1206 u56 56),(R u101 Z1997 101),(R u121 Z2943 121)⟩,⟨Z718,Z1422,Z2329,Z3326⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3706,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z906 u17 17),Z1551,(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨(R u1 Z414 1),Z3964,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1060 85),(R (R u100 Z1865 100) u108 108),(R u120 Z2793 120)⟩,⟨Z558,Z1235,(R u120 (R u100 Z2049 100) 120),Z3105⟩,⟨Z761,Z1438,Z2375,Z3417⟩⟩,⟨⟨⟨Z175,Z3816,Z175,Z175⟩,Z941,Z1599,Z2601⟩,⟨⟨Z470,Z4027,Z470,Z470⟩,(R u85 Z1108 85),(R u37 Z1907 37),(R u120 Z2840 120)⟩,⟨(R Z615 u108 108),Z1305,(R (R Z2112 u97 97) u106 106),Z3178⟩,⟨Z783,(R u85 Z1481 85),Z2394,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3601,(R u1 Z44 1),(R u1 Z44 1)⟩,Z809,Z1516,Z2425⟩,⟨⟨Z291,Z3910,Z291,Z291⟩,(R Z983 u81 81),(R Z1656 u128 128),(R u120 Z2674 120)⟩,⟨⟨Z518,Z4071,Z518,Z518⟩,(R u85 Z1170 85),(R u37 Z1962 37),(R u57 Z2926 57)⟩,⟨Z671,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),(R u37 Z2281 37),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3663,(R u1 Z90 1),(R u1 Z90 1)⟩,Z825,Z1538,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R Z352 u69 69),Z3943,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1023,(R u100 Z1796 100),(R u120 Z2691 120)⟩,⟨⟨Z543,Z4133,Z543,Z543⟩,(R u120 Z1217 120),Z2009,(R u121 Z2974 121)⟩,⟨Z722,Z1426,Z2343,Z3357⟩⟩,⟨⟨⟨Z139,Z3747,Z139,Z139⟩,Z922,Z1584,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u65 Z437 65),Z3971,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1076,(R (R u100 Z1869 100) u108 108),Z2797⟩,⟨Z566,(R u57 Z1248 57),(R u120 Z2053 120),(R u57 Z3117 57)⟩,⟨Z768,Z1442,(R Z2380 u106 106),Z3427⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3821,(R u100 Z180 100),(R u100 Z180 100)⟩,Z946,Z1606,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R Z481 u42 42),(R (R Z4039 u42 42) u106 106),(R Z481 u42 42),(R Z481 u42 42)⟩,Z1128,(R u37 Z1913 37),Z2850⟩,⟨(R Z640 u5 5),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2191 u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z787,(R u85 Z1488 85),Z2401,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3546,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z792,Z1501,Z2411⟩,⟨⟨(R u100 Z185 100),Z3866,(R u100 Z185 100),(R u100 Z185 100)⟩,(R Z959 u17 17),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2639⟩,⟨⟨Z496,Z4050,Z496,Z496⟩,(R u21 Z1141 21),(R u101 Z1936 101),(R u120 Z2892 120)⟩,⟨Z647,Z1335,(R (R Z2217 u108 108) u123 123),(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,(R u65 Z64 65),(R u65 Z64 65)⟩,Z814,Z1521,Z2430⟩,⟨⟨Z309,Z3919,Z309,Z309⟩,Z992,(R u100 Z1750 100),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z524,(R (R Z4115 u42 42) u106 106),Z524,Z524⟩,Z1188,(R u37 Z1974 37),(R u121 Z2932 121)⟩,⟨(R Z693 u142 142),Z1384,(R u101 Z2304 101),Z3317⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3689,(R u1 Z103 1),(R u1 Z103 1)⟩,Z897,Z1543,(R Z2485 u128 128)⟩,⟨⟨Z402,Z3952,Z402,Z402⟩,Z1038,Z1808,Z2771⟩,⟨⟨Z548,Z4146,Z548,Z548⟩,(R u120 Z1223 120),(R u100 Z2042 100),(R Z2998 u106 106)⟩,⟨(R (R Z747 u31 31) u143 143),Z1431,(R Z2354 u42 42),Z3384⟩⟩,⟨⟨⟨Z152,Z3756,Z152,Z152⟩,Z927,Z1589,Z2589⟩,⟨⟨(R u65 Z447 65),Z3980,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1083 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2824⟩,⟨(R (R Z589 u28 28) u140 140),(R u121 Z1268 121),Z2064,(R u121 Z3143 121)⟩,⟨Z775,Z1447,Z2386,Z3447⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3551,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z796,Z1507,Z2415⟩,⟨⟨Z262,Z3897,Z262,Z262⟩,Z969,Z1640,(R Z2645 u123 123)⟩,⟨⟨(R Z507 u106 106),Z4057,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u85 Z1157 85),(R u101 Z1940 101),(R u120 Z2908 120)⟩,⟨Z654,Z1339,(R Z2222 u123 123),(R Z3210 u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R u65 Z68 65),(R u65 Z68 65)⟩,Z818,Z1527,Z2437⟩,⟨⟨Z331,Z3930,Z331,Z331⟩,(R (R Z1011 u28 28) u148 148),(R (R Z1763 u97 97) u106 106),(R u100 Z2683 100)⟩,⟨⟨Z532,(R (R Z4122 u42 42) u106 106),Z532,Z532⟩,Z1196,(R u101 Z1987 101),(R u121 Z2940 121)⟩,⟨Z710,(R Z1392 u123 123),(R u101 Z2317 101),Z3322⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3697,(R u65 Z117 65),(R u65 Z117 65)⟩,Z902,Z1547,(R u57 Z2490 57)⟩,⟨⟨Z406,Z3959,Z406,Z406⟩,(R u21 Z1046 21),(R u100 Z1845 100),(R u120 Z2790 120)⟩,⟨⟨Z555,Z4166,Z555,Z555⟩,(R u120 Z1227 120),Z2046,(R (R (R Z3101 u108 108) u123 123) u128 128)⟩,⟨Z754,Z1435,Z2369,Z3412⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3811,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z933 u81 81),Z1596,Z2593⟩,⟨⟨Z460,Z4024,Z460,Z460⟩,(R u85 Z1105 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2837 120)⟩,⟨Z612,(R u121 Z1280 121),(R u121 Z2102 121),Z3158⟩,⟨Z780,(R (R Z1470 u31 31) u157 157),Z2390,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3559,(R u1 Z39 1),(R u1 Z39 1)⟩,Z806,Z1513,Z2420⟩,⟨⟨Z284,(R (R Z3907 u42 42) u106 106),Z284,Z284⟩,Z979,Z1653,Z2651⟩,⟨⟨Z515,Z4064,Z515,Z515⟩,(R u85 Z1167 85),(R u37 Z1959 37),(R u57 Z2923 57)⟩,⟨(R Z668 u69 69),(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),Z2242,(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z87,Z3649,Z87,Z87⟩,Z822,Z1533,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R Z347 u69 69),Z3937,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1016,(R (R Z1787 u33 33) u36 36),Z2688⟩,⟨⟨Z539,Z4130,Z539,Z539⟩,Z1213,(R u101 Z1998 101),(R u121 Z2944 121)⟩,⟨Z719,Z1423,Z2332,Z3327⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3742,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z908 u17 17),Z1580,Z2541⟩,⟨⟨(R u1 Z415 1),Z3965,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1062 85),(R (R u100 Z1866 100) u108 108),(R u120 Z2794 120)⟩,⟨Z559,(R u57 Z1239 57),(R u100 Z2050 100),(R u57 Z3106 57)⟩,⟨Z764,Z1439,(R Z2376 u106 106),Z3418⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3817,(R u100 Z176 100),(R u100 Z176 100)⟩,Z943,Z1600,Z2606⟩,⟨⟨Z471,Z4033,Z471,Z471⟩,(R u85 Z1109 85),(R u37 Z1908 37),(R u120 Z2841 120)⟩,⟨(R Z616 u108 108),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2170,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z784,(R u85 Z1482 85),Z2395,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3602,(R u1 Z45 1),(R u1 Z45 1)⟩,Z810,Z1517,Z2426⟩,⟨⟨Z293,Z3911,Z293,Z293⟩,(R Z985 u81 81),(R Z1657 u128 128),Z2675⟩,⟨⟨Z519,Z4072,Z519,Z519⟩,(R u85 Z1171 85),(R u37 Z1969 37),(R u57 Z2927 57)⟩,⟨Z684,Z1372,(R u37 Z2284 37),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,(R u1 Z91 1),(R u1 Z91 1)⟩,Z827,Z1539,Z2465⟩,⟨⟨(R Z374 u136 136),Z3945,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1026,(R u100 Z1797 100),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z544,Z4134,Z544,Z544⟩,(R u120 Z1218 120),Z2011,(R u121 Z2976 121)⟩,⟨Z723,Z1427,Z2344,Z3372⟩⟩,⟨⟨⟨Z141,Z3750,Z141,Z141⟩,Z923,Z1585,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u65 Z440 65),Z3972,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1077 21),(R (R u100 Z1870 100) u108 108),Z2799⟩,⟨Z567,(R u57 Z1251 57),(R u120 (R u100 Z2054 100) 120),(R u57 Z3118 57)⟩,⟨Z771,Z1443,(R Z2381 u106 106),Z3428⟩⟩,⟨⟨⟨Z181,Z3823,Z181,Z181⟩,Z953,Z1620,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R Z484 u42 42),Z4040,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1129,(R u37 Z1914 37),(R Z2858 u117 117)⟩,⟨(R Z642 u5 5),Z1325,(R (R Z2193 u59 59) u171 171),Z3194⟩,⟨Z788,(R u85 Z1490 85),Z2402,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3547,(R u65 Z19 65),(R u65 Z19 65)⟩,Z793,Z1503,Z2412⟩,⟨⟨(R u100 Z186 100),Z3868,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z962 u17 17),Z1634,(R Z2641 u123 123)⟩,⟨⟨Z497,(R (R Z4054 u42 42) u106 106),Z497,Z497⟩,(R u21 Z1142 21),(R u101 Z1937 101),(R u120 Z2901 120)⟩,⟨Z648,Z1336,(R (R Z2219 u108 108) u123 123),(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,(R u65 Z65 65),(R u65 Z65 65)⟩,Z815,Z1524,Z2432⟩,⟨⟨(R Z322 u5 5),Z3922,(R Z322 u5 5),(R Z322 u5 5)⟩,Z995,(R u100 Z1751 100),(R u120 Z2680 120)⟩,⟨⟨Z528,(R (R Z4116 u42 42) u106 106),Z528,Z528⟩,Z1190,(R Z1983 u167 167),(R u121 Z2933 121)⟩,⟨Z701,(R Z1389 u123 123),(R u101 Z2310 101),Z3318⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3690,(R u1 Z104 1),(R u1 Z104 1)⟩,Z898,Z1544,(R (R Z2486 u108 108) u128 128)⟩,⟨⟨Z403,Z3953,Z403,Z403⟩,Z1039,Z1809,Z2772⟩,⟨⟨Z550,Z4147,Z550,Z550⟩,(R u120 Z1224 120),(R u120 (R u100 Z2043 100) 120),Z3052⟩,⟨(R (R Z748 u31 31) u143 143),Z1432,Z2358,Z3385⟩⟩,⟨⟨⟨Z153,Z3767,Z153,Z153⟩,Z929,Z1591,Z2590⟩,⟨⟨(R u65 Z450 65),Z4017,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1085 21),(R u101 Z1889 101),(R (R Z2827 u53 53) u56 56)⟩,⟨(R (R Z590 u28 28) u140 140),(R u121 Z1271 121),(R u57 Z2076 57),(R u121 Z3144 121)⟩,⟨Z776,(R u21 Z1452 21),Z2387,Z3488⟩⟩⟩,⟨⟨⟨⟨Z35,Z3553,Z35,Z35⟩,Z797,Z1510,Z2416⟩,⟨⟨(R Z270 u5 5),Z3901,(R Z270 u5 5),(R Z270 u5 5)⟩,Z970,Z1644,(R Z2646 u123 123)⟩,⟨⟨(R Z510 u106 106),Z4058,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u85 Z1158 85),(R u101 Z1941 101),(R (R u120 Z2909 120) u128 128)⟩,⟨Z657,Z1340,Z2229,Z3211⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,(R u65 Z69 65),(R u65 Z69 65)⟩,Z819,Z1529,Z2439⟩,⟨⟨Z334,Z3931,Z334,Z334⟩,(R (R Z1013 u28 28) u148 148),Z1765,(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z533,(R (R Z4123 u42 42) u106 106),Z533,Z533⟩,Z1199,(R u101 Z1995 101),(R u121 Z2941 121)⟩,⟨Z712,(R Z1393 u123 123),(R u101 Z2320 101),Z3323⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3703,(R u65 Z118 65),(R u65 Z118 65)⟩,Z903,Z1548,(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨(R u1 Z408 1),Z3960,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1050 21),(R u100 Z1851 100),(R u120 Z2791 120)⟩,⟨⟨Z556,Z4167,Z556,Z556⟩,(R u120 Z1228 120),(R u120 Z2047 120),(R (R Z3102 u108 108) u123 123)⟩,⟨Z755,Z1436,Z2370,Z3413⟩⟩,⟨⟨⟨Z172,Z3813,Z172,Z172⟩,(R Z934 u81 81),Z1597,Z2594⟩,⟨⟨Z462,Z4025,Z462,Z462⟩,(R u85 Z1106 85),Z1905,(R u120 Z2838 120)⟩,⟨(R Z613 u108 108),Z1288,(R u121 Z2106 121),Z3166⟩,⟨Z781,(R u85 Z1475 85),Z2391,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3598,(R u1 Z40 1),(R u1 Z40 1)⟩,Z807,Z1514,Z2421⟩,⟨⟨Z287,Z3908,Z287,Z287⟩,Z980,(R Z1654 u128 128),Z2656⟩,⟨⟨Z516,(R (R Z4068 u42 42) u106 106),Z516,Z516⟩,(R u85 Z1168 85),(R u37 Z1960 37),(R u57 Z2924 57)⟩,⟨(R Z669 u69 69),(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),Z2276,(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨Z88,Z3651,Z88,Z88⟩,Z823,Z1536,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R Z348 u69 69),Z3939,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1017,(R (R Z1788 u33 33) u36 36),(R u100 Z2689 100)⟩,⟨⟨Z541,Z4131,Z541,Z541⟩,(R u120 Z1215 120),(R u101 Z1999 101),(R (R u121 Z2945 121) u123 123)⟩,⟨Z720,Z1424,Z2333,Z3328⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3745,(R u65 Z129 65),(R u65 Z129 65)⟩,Z920,Z1582,Z2547⟩,⟨⟨(R Z429 u137 137),Z3966,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u85 Z1066 85),(R u100 Z1867 100),(R u120 Z2795 120)⟩,⟨Z560,(R u57 Z1242 57),(R u120 Z2051 120),(R u57 Z3111 57)⟩,⟨Z765,Z1440,(R Z2377 u106 106),Z3422⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3818,(R u100 Z177 100),(R u100 Z177 100)⟩,Z944,Z1603,Z2613⟩,⟨⟨Z473,Z4034,Z473,Z473⟩,(R u85 Z1111 85),(R u37 Z1910 37),(R u120 Z2842 120)⟩,⟨(R Z617 u108 108),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2185,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z785,(R u85 Z1484 85),Z2398,Z3517⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z3604,(R Z61 u130 130),(R Z61 u130 130)⟩,Z811,Z1518,Z2427⟩,⟨⟨(R Z296 u69 69),Z3916,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z988 u81 81),(R Z1658 u128 128),(R u100 Z2676 100)⟩,⟨⟨Z520,Z4077,Z520,Z520⟩,Z1180,(R u37 Z1970 37),(R u57 Z2928 57)⟩,⟨Z687,Z1373,(R u37 Z2285 37),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3666,(R u1 Z92 1),(R u1 Z92 1)⟩,Z883,Z1540,(R (R Z2482 u108 108) u128 128)⟩,⟨⟨(R Z375 u136 136),Z3946,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1029,(R u100 Z1799 100),(R u100 Z2693 100)⟩,⟨⟨Z545,Z4138,Z545,Z545⟩,Z1219,Z2020,(R u121 Z2977 121)⟩,⟨Z724,Z1428,Z2345,Z3373⟩⟩,⟨⟨⟨Z146,Z3752,Z146,Z146⟩,Z924,Z1586,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u65 Z441 65),Z3973,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1078 21),(R u37 Z1873 37),(R Z2804 u117 117)⟩,⟨Z570,(R u57 Z1254 57),(R u100 Z2055 100),(R u121 Z3132 121)⟩,⟨Z772,Z1444,Z2382,Z3430⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3824,(R u100 Z182 100),(R u100 Z182 100)⟩,Z954,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z486,Z4041,Z486,Z486⟩,(R u21 Z1130 21),(R u101 Z1932 101),(R u120 Z2886 120)⟩,⟨(R Z643 u5 5),Z1326,(R (R Z2194 u59 59) u171 171),Z3201⟩,⟨Z789,(R u85 Z1493 85),Z2404,Z3524⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
