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
private def s2728370 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162463) (lf 155653) (lf 155653)) (lf 106113677910169) (lf 139100905971885) (lf 9003056068993060733092)) (node (node (lf 92919001391241) (lf 138549069316126) (lf 92919001391241) (lf 92919001391241)) (lf 1384489) (lf 127556637982856) (lf 17114718439)) (node (lf 99516339626117) (lf 11215841098488869093392) (lf 123709085556881) (lf 68727732019293)) (node (lf 120407060603027) (lf 136902151184567) (lf 69825498701915) (lf 3227943))) (node (node (node (lf 10000343173) (lf 3342703) (lf 10000343173) (lf 10000343173)) (lf 8264866511433774596240) (lf 8523309087) (lf 1071984270166999206)) (node (node (lf 9961593105864873598982) (lf 139650057355316) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 8560118005452542083208) (lf 6241755205) (lf 130857454665904)) (node (lf 47832447049751) (lf 7084346957107568115856) (lf 423386749323591702) (lf 8523833439)) (node (lf 121506572230797) (lf 9150418326558640242840) (lf 123710025195679) (lf 3162419))) (node (node (node (lf 4764917767) (lf 138548129792016) (lf 4764917767) (lf 4764917767)) (lf 125905692598437) (lf 106115557105825) (lf 16712016103)) (node (node (lf 7674638256168252833928) (lf 1835104) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7315234853) (lf 6376005711) (lf 1859795)) (node (lf 118209782145171) (lf 33538661834773) (lf 8255152219) (lf 3318163)) (node (lf 720663361889681550) (lf 35738222026805) (lf 9371954918371161129118) (lf 3178821))) (node (node (node (lf 13745036271621) (lf 117658213859356) (lf 13745036271621) (lf 13745036271621)) (lf 56628540137479) (lf 56630687948871) (lf 1639378441399271468)) (node (node (lf 1220629) (lf 139654620758136) (lf 1220629) (lf 1220629)) (lf 909359) (lf 14966972559) (lf 16712007864)) (node (lf 396334361072533512) (lf 3691405335) (lf 53332555702301) (lf 3277077)) (node (lf 18143888220177) (lf 95507501207548606221221916) (lf 123709823778976) (lf 3178833)))) (node (node (node (node (lf 1204357) (lf 3228003) (lf 1204357) (lf 1204357)) (lf 123708011454623) (lf 9298010295745849426076) (lf 57731273252903)) (node (node (lf 9887797121270329483268) (lf 1376296) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26940786647049) (lf 745549) (lf 17114718383)) (node (lf 17044108140563) (lf 106114751783057) (lf 1712273) (lf 68727664902236)) (node (lf 1286173) (lf 106115288703145) (lf 53332690001951) (lf 3162411))) (node (node (node (lf 11074117765) (lf 3342715) (lf 11074117765) (lf 11074117765)) (lf 55528357437477) (lf 8523210783) (lf 1908841)) (node (node (lf 927828394321764486) (lf 125356540198966) (lf 927828394321764486) (lf 927828394321764486)) (lf 483373) (lf 14027432133) (lf 1007667)) (node (lf 84023517546408279781031942) (lf 3557187603) (lf 122060220809414) (lf 17114808558)) (node (lf 8117414157133615939732) (lf 499771) (lf 140202833862863) (lf 3178813))) (node (node (node (lf 11208302727) (lf 92369177608216) (lf 11208302727) (lf 11208302727)) (lf 99517413499013) (lf 106115490054304) (lf 15638241449)) (node (node (lf 3422724115) (lf 2064508) (lf 3422724115) (lf 3422724115)) (lf 15906250925) (lf 7449731143) (lf 16980582645)) (node (lf 118209782145159) (lf 29140413874196) (lf 14967087323) (lf 3227913)) (node (lf 999886538786652302) (lf 68723570860085) (lf 53332690051105) (lf 3293509))) (node (node (node (lf 9740061023700435124228) (lf 136349911810076) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 100617059377319) (lf 14430101703) (lf 16980484301)) (node (lf 15944596496389) (lf 16040452263) (lf 53331750395921) (lf 8389615675)) (node (lf 6789122479188201341064) (lf 100617327796375) (lf 12839492372788972978204) (lf 3277079)) (node (lf 53328528777233) (lf 106115557187741) (lf 15504023779) (lf 3293521)))) (node (node (node (node (lf 1409359877) (lf 3244397) (lf 1409359877) (lf 1409359877)) (lf 106113677893777) (lf 4362526767) (lf 495453140528414790)) (node (node (lf 112710479126669) (lf 126455112319016) (lf 112710479126669) (lf 112710479126669)) (lf 468400752277372936) (lf 1794253) (lf 1144045712428351662)) (node (lf 30238650343447) (lf 11879686313) (lf 1522266157846519826) (lf 139105067049149)) (node (lf 51129237020685) (lf 136901614280873) (lf 69825364451415) (lf 3309867))) (node (node (node (lf 7231862348606289805445) (lf 98965710602256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528894341157) (lf 11732696719620588290078) (lf 66527500738601)) (node (node (lf 1771031555610981269512) (lf 139650191573046) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 1532077) (lf 15906480325) (lf 67076786634802)) (node (lf 87421443301511) (lf 11289668611578937106450) (lf 999917328870719638) (lf 3162371)) (node (lf 6375596055) (lf 1007675) (lf 122610245099679) (lf 3309885))) (node (node (node (lf 11208417415) (lf 125354526933016) (lf 11208417415) (lf 11208417415)) (lf 1026915284316102788) (lf 1613893) (lf 2040041)) (node (node (lf 5570224147) (lf 139652339056726) (lf 5570224147) (lf 5570224147)) (lf 15906349229) (lf 4058707078566841466894) (lf 16980549813)) (node (lf 18143619768341) (lf 101716973625493) (lf 14967070875) (lf 3260685)) (node (lf 35736342749213) (lf 68723839311925) (lf 436900846807679008) (lf 3293511))) (node (node (node (lf 10268778631) (lf 98966650126366) (lf 10268778631) (lf 10268778631)) (lf 127005875314855) (lf 15503777927) (lf 139104127590573)) (node (lf 10182728842672787832836) (lf 35737416622121) (lf 14027448465) (lf 17114833147)) (node (lf 828750302635278472) (lf 101167352037526) (lf 139103322218701) (lf 3293467)) (node (lf 53330676293657) (lf 139100906021021) (lf 486445941139456068) (lf 3277139)))) (node (node (node (node (lf 2483200005) (lf 3211631) (lf 2483200005) (lf 2483200005)) (lf 123705863905425) (lf 8523358255) (lf 131407277777063)) (node (node (lf 918828892453732493) (lf 1474612) (lf 918828892453732493) (lf 918828892453732493)) (lf 101716705222821) (lf 5436448837) (lf 130857723298000)) (node (lf 47832447000599) (lf 106114751733905) (lf 119861130453138) (lf 1139548160517701820)) (node (lf 3394345040695296950284) (lf 136902151184537) (lf 105785658228184424664121374) (lf 3244337))) (node (node (node (lf 4764803079) (lf 117657408552976) (lf 4764803079) (lf 4764803079)) (lf 10773348923201055662084) (lf 4362575921) (lf 128108608659625)) (node (node (lf 7674566190327676371080) (lf 126456722931776) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288703013) (lf 15906480269) (lf 2007219)) (node (lf 118207768879239) (lf 12550856883) (lf 66526963769369) (lf 3252619)) (node (lf 88521357582479) (lf 12550824091) (lf 140202699579551) (lf 3277119))) (node (node (node (lf 1122313) (lf 92369446043676) (lf 1122313) (lf 1122313)) (lf 30239321546759) (lf 15369543813) (lf 1941613)) (node (node (lf 10403111059) (lf 126459138850916) (lf 10403111059) (lf 10403111059)) (lf 401455) (lf 14966972615) (lf 16712106216)) (node (lf 144128933447761928) (lf 9002839869819446395028) (lf 68725987057755) (lf 3260687)) (node (lf 53328528793625) (lf 33538661785629) (lf 1013431976714698912) (lf 3244363))) (node (node (node (lf 9731907717) (lf 117658348077086) (lf 9731907717) (lf 9731907717)) (lf 127005875298439) (lf 15637995657) (lf 69826438291503)) (node (lf 99516339626131) (lf 26941055115281) (lf 15101206733) (lf 17114816699)) (node (lf 87421711769747) (lf 101717107974297) (lf 1008927827197264028) (lf 3227941)) (node (lf 88521357631633) (lf 106115557073053) (lf 130307497435301) (lf 3244381))))) (node (node (node (node (node (lf 155655) (lf 3211615) (lf 155655) (lf 155655)) (lf 123705863954585) (lf 139100905971869) (lf 9003074083391570215076)) (node (node (lf 10268844169) (lf 139648580960286) (lf 10268844169) (lf 10268844169)) (lf 26940786663461) (lf 127557309087880) (lf 16040911055)) (node (lf 702645114753925252) (lf 11215908654132681342992) (lf 14027432081) (lf 68727732019261)) (node (lf 120409073901723) (lf 101717107875993) (lf 53332690034719) (lf 3260711))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (lf 8265006124671624773776) (lf 3691372575) (lf 1044962122311188646)) (node (node (lf 87420906365063) (lf 105565330604086) (lf 87420906365063) (lf 87420906365063)) (lf 8560118009301034123400) (lf 7315497029) (lf 129757943038128)) (node (lf 47832446984199) (lf 1466419) (lf 396364601467912214) (lf 8523735135)) (node (lf 121506572181645) (lf 9150449853405433495704) (lf 123710025162959) (lf 3195187))) (node (node (node (lf 4765048839) (lf 139647641436176) (lf 4765048839) (lf 4765048839)) (lf 99517145063557) (lf 106115288670369) (lf 136904835915945)) (node (node (lf 1204243) (lf 1867876) (lf 1204243) (lf 1204243)) (lf 7315365933) (lf 7449747535) (lf 1859763)) (node (lf 100615985488007) (lf 33538661720085) (lf 6376087635) (lf 3326211)) (node (lf 999887088878043286) (lf 35738222026781) (lf 9371950412022486253726) (lf 3195205))) (node (node (node (lf 22541129293829) (lf 123155772080156) (lf 22541129293829) (lf 22541129293829)) (lf 10846928735012546469894) (lf 56630687883271) (lf 16980484325)) (node (node (lf 15944596496403) (lf 139654889193596) (lf 15944596496403) (lf 15944596496403)) (lf 11879702695) (lf 16040714383) (lf 2056315)) (node (lf 88520954929301) (lf 3691307031) (lf 68725987057693) (lf 3162391)) (node (lf 35736342732825) (lf 95509714830349899919622172) (lf 1859683) (lf 3211601)))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 1204359) (lf 1204359)) (lf 88521223381137) (lf 4362559543) (lf 61029808365639)) (node (node (lf 9887797121271134789636) (lf 117659019165736) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 216195324652584968) (lf 745551) (lf 16040714415)) (node (lf 30238247673875) (lf 12953460911) (lf 15101206673) (lf 68727664902204)) (node (lf 51131384569883) (lf 106115288703129) (lf 69825498701903) (lf 3195179))) (node (node (node (lf 11074183301) (lf 83572547584016) (lf 11074183301) (lf 11074183301)) (lf 29139809902597) (lf 11732417493144888000542) (lf 66527500755045)) (node (node (lf 927837190414786694) (lf 126456051843126) (lf 927837190414786694) (lf 927837190414786694)) (lf 483375) (lf 14832771277) (lf 811091)) (node (lf 87421443301523) (lf 3959873587) (lf 122060220809366) (lf 17114808542)) (node (lf 8117414157133615890572) (lf 8254890043) (lf 123710025097375) (lf 3195197))) (node (node (node (lf 13355786375) (lf 1245208) (lf 13355786375) (lf 13355786375)) (lf 125906229502117) (lf 106115489988768) (lf 16712016101)) (node (node (lf 5570207763) (lf 2080894) (lf 5570207763) (lf 5570207763)) (lf 12684992677) (lf 5302181903) (lf 16712114405)) (node (lf 6715326495144419672198) (lf 32988905898004) (lf 16846135515) (lf 3293449)) (node (lf 1318945) (lf 68723570860061) (lf 436900847076180048) (lf 3342661))) (node (node (node (lf 84122371432583) (lf 138548935098396) (lf 84122371432583) (lf 84122371432583)) (lf 96218610196615) (lf 15503843527) (lf 16980484269)) (node (lf 29139004497941) (lf 16040452239) (lf 1513254010252525584) (lf 8523833435)) (node (lf 720660063086346376) (lf 101167352135846) (lf 139103322218715) (lf 3293463)) (node (lf 53330676293661) (lf 139101174472891) (lf 15436906723) (lf 3342673)))) (node (node (node (node (lf 2483101701) (lf 3309933) (lf 2483101701) (lf 2483101701)) (lf 123705863938193) (lf 4362526751) (lf 495453140528414758)) (node (node (lf 112710479093893) (lf 139649252048936) (lf 112710479093893) (lf 112710479093893)) (lf 468400752277356552) (lf 1794255) (lf 16040960177)) (node (lf 47830836387863) (lf 106114751766673) (lf 14698602707) (lf 1139548161054703836)) (node (lf 51131384569877) (lf 136901614280857) (lf 52232909938719) (lf 3326251))) (node (node (node (lf 1105927) (lf 100065222246416) (lf 1105927) (lf 1105927)) (lf 55528357404677) (lf 11732696719620319854622) (lf 15638257893)) (node (node (lf 2951623176328392572936) (lf 1572928) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 1532079) (lf 13758931085) (lf 2056437)) (node (lf 100615985504407) (lf 12282405043) (lf 66526963769431) (lf 3187075)) (node (lf 3468132018089646800910) (lf 12685107379) (lf 140202699612319) (lf 3162431))) (node (node (node (lf 13355901063) (lf 126454038577176) (lf 13355901063) (lf 13355901063)) (lf 1368103) (lf 178125984538628) (lf 16712016041)) (node (node (lf 3025491222364862709779) (lf 125359358771296) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 15906218125) (lf 14027448519) (lf 16443547829)) (node (lf 13745439023113) (lf 6936804533563976614036) (lf 14698569883) (lf 3326221)) (node (lf 53328528793629) (lf 35738221912093) (lf 436899747296051232) (lf 3342663))) (node (node (node (lf 11342520455) (lf 100066161770526) (lf 11342520455) (lf 11342520455)) (lf 127004935774343) (lf 127008023109831) (lf 1135037413527748780)) (node (lf 10182836931262867980292) (lf 26941189333009) (lf 15101206735) (lf 16980599003)) (node (lf 828750302635262088) (lf 100617260679318) (lf 123709890863261) (lf 3326241)) (node (lf 53330676293649) (lf 106115557138605) (lf 486445941139456036) (lf 3342675)))) (node (node (node (node (lf 4630683653) (lf 3244399) (lf 4630683653) (lf 4630683653)) (lf 123708011454617) (lf 8523358239) (lf 128108608413863)) (node (node (lf 918828892453707908) (lf 117659824472116) (lf 918828892453707908) (lf 918828892453707908)) (lf 101716168319113) (lf 6241787981) (lf 130857723297968)) (node (lf 30238650327059) (lf 12953460905) (lf 1761367) (lf 9335178535360133824700)) (node (lf 3394471143134332141580) (lf 136901614182553) (lf 105785658223678075989245982) (lf 3260721))) (node (node (node (lf 1543626759) (lf 123154966773776) (lf 1543626759) (lf 1543626759)) (lf 10773348927599370608644) (lf 4362575905) (lf 16712016103)) (node (node (lf 7674638247921714299016) (lf 138551351017536) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094042157) (lf 8707854109071898083468) (lf 2056419)) (node (lf 118209782161559) (lf 12282388627) (lf 1794139) (lf 3260675)) (node (lf 122606352326807) (lf 16845856923) (lf 140202699514015) (lf 3309887))) (node (node (node (lf 13745036271623) (lf 100066027552796) (lf 13745036271623) (lf 13745036271623)) (lf 56628540153895) (lf 125907840311429) (lf 68726792429645)) (node (node (lf 14161207443) (lf 139653278580836) (lf 14161207443) (lf 14161207443)) (lf 7449485359) (lf 16040714439) (lf 136905574121656)) (node (lf 396334361072549908) (lf 9002857884217955877012) (lf 53332555816989) (lf 3178773)) (node (lf 35736342749201) (lf 68723570810925) (lf 123709958095008) (lf 3260747))) (node (node (node (lf 92919001325701) (lf 123155906297886) (lf 92919001325701) (lf 92919001325701)) (lf 819750800968704134) (lf 127557309087940) (lf 69826438094895)) (node (lf 86321931657349) (lf 35737416605713) (lf 1712333) (lf 16846119099)) (node (lf 102815008792731) (lf 136901614297269) (lf 1135028616763637916) (lf 3309861)) (node (lf 106113677910173) (lf 139101174472877) (lf 9003074085041039229124) (lf 3277149))))) (node (node (node (node (node (lf 141838207991812) (lf 3293535) (lf 141838207991812) (lf 141838207991812)) (lf 106113677910161) (lf 139100905906333) (lf 9003074085041038983332)) (node (node (lf 11342585993) (lf 98967321215016) (lf 11342585993) (lf 11342585993)) (lf 22542605918217) (lf 127557309071496) (lf 16040911023)) (node (lf 810733704834072708) (lf 106114751783081) (lf 1843409) (lf 68727731888189)) (node (lf 981871590655615122) (lf 136901614297257) (lf 53332690001999) (lf 3309863))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (lf 1351717) (lf 8523276335) (lf 1071984270166769830)) (node (node (lf 96217938927759) (lf 1490998) (lf 96217938927759) (lf 96217938927759)) (lf 8560118009301034107016) (lf 7315628109) (lf 1007715)) (node (lf 84022336846697872777953286) (lf 3691421747) (lf 423386749323493398) (lf 69827176546398)) (node (lf 6936696433977169445004) (lf 9150449853405299277976) (lf 140202833862871) (lf 3227955))) (node (node (node (lf 9597689991) (lf 85772107743256) (lf 9597689991) (lf 9597689991)) (lf 125906229469349) (lf 869298094524989600) (lf 15638257833)) (node (node (lf 1543675923) (lf 1884262) (lf 1543675923) (lf 1543675923)) (lf 11879686309) (lf 5436465167) (lf 1728691)) (node (lf 118208171532423) (lf 32988906012708) (lf 8255168603) (lf 3350935)) (node (lf 999887088878043278) (lf 68723839311931) (lf 1843297) (lf 3227973))) (node (node (node (lf 22541666164741) (lf 125354795368476) (lf 22541666164741) (lf 22541666164741)) (lf 10847144907794660253702) (lf 1468220762757849094) (lf 15906676941)) (node (lf 29138736029715) (lf 16040468655) (lf 1712209) (lf 8523849851)) (node (lf 101715631349911) (lf 30239925518358) (lf 68725718491165) (lf 3211543)) (node (lf 53328528777241) (lf 95509714816837451367415836) (lf 6913040483) (lf 3244369)))) (node (node (node (node (lf 9798992004) (lf 3178861) (lf 9798992004) (lf 9798992004)) (lf 106113677893785) (lf 4362559519) (lf 56631493189671)) (node (node (lf 86321394720901) (lf 123156577386536) (lf 86321394720901) (lf 86321394720901)) (lf 468400752277372964) (lf 181425459019852) (lf 140203773452495)) (node (lf 47830433718291) (lf 11879702673) (lf 6107619411) (lf 68727664771132)) (node (lf 51129505521685) (lf 136902151184565) (lf 53332689936415) (lf 3244331))) (node (node (node (lf 13221666949) (lf 85771570872336) (lf 13221666949) (lf 13221666949)) (lf 55528894308389) (lf 11732696719620588355630) (lf 57731273498665)) (node (node (lf 927837191354310790) (lf 136351656640566) (lf 927837191354310790) (lf 927837191354310790)) (lf 163831125229612) (lf 15906513101) (lf 811059)) (node (lf 100615582834835) (lf 3691405331) (lf 118211594469526) (lf 17114710238)) (node (lf 1302559) (lf 483379) (lf 140202833862815) (lf 3244349))) (node (node (node (lf 10134610055) (lf 117657945423896) (lf 10134610055) (lf 10134610055)) (lf 125906229436549) (lf 106115221553312) (lf 136904835899561)) (node (node (lf 1812127763) (lf 125358687682646) (lf 1812127763) (lf 1812127763)) (lf 11611185293) (lf 7449862223) (lf 16712114357)) (node (lf 7895918115861830975622) (lf 103916265447589) (lf 14832853147) (lf 3178765)) (node (lf 18144022470681) (lf 35738221977645) (lf 436900847076180000) (lf 3211591))) (node (node (node (lf 9731907719) (lf 139648446742556) (lf 9731907719) (lf 9731907719)) (lf 127005338443943) (lf 15503909063) (lf 15906480301)) (node (lf 29138736029701) (lf 1071953480082833550) (lf 15101206735) (lf 8523833403)) (node (lf 828750302635278484) (lf 101167352135830) (lf 123709890977949) (lf 3326231)) (node (lf 35736342700049) (lf 103916399665309) (lf 1876069) (lf 3162451)))) (node (node (node (node (lf 4630585349) (lf 3342701) (lf 4630585349) (lf 4630585349)) (lf 123708011454621) (lf 8523358263) (lf 468430992672604198)) (node (node (lf 112711552966797) (lf 100067638165556) (lf 112711552966797) (lf 112711552966797)) (lf 97318121824421) (lf 14631420108) (lf 16040927409)) (node (lf 30238247673863) (lf 12953460909) (lf 14430134419) (lf 1139548161054703804)) (node (lf 51131384569869) (lf 106115288604825) (lf 69825364418639) (lf 3178801))) (node (node (node (lf 1543577607) (lf 105562780467216) (lf 1543577607) (lf 1543577607)) (lf 55528894275589) (lf 11732696716321784971294) (lf 136904835916005)) (node (node (lf 2951695233922430500872) (lf 123158187999296) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 12483674284) (lf 15906611405) (lf 2007267)) (node (lf 118208171548823) (lf 12550840499) (lf 53332287348761) (lf 3195139)) (node (lf 88521357615255) (lf 12685107355) (lf 140202699579599) (lf 3211583))) (node (node (node (lf 13356032135) (lf 139648178307096) (lf 13356032135) (lf 13356032135)) (lf 30239724216359) (lf 15369609413) (lf 1908905)) (node (node (lf 10134659219) (lf 126458870415456) (lf 10134659219) (lf 10134659219)) (lf 1433647) (lf 14966989007) (lf 1135043461982748852)) (node (lf 18143619768329) (lf 9002857885867424759972) (lf 9224371956933029675162) (lf 3162383)) (node (lf 18144022437905) (lf 68723839311917) (lf 123710025212065) (lf 3162443))) (node (node (node (lf 84122371432581) (lf 105563719991326) (lf 84122371432581) (lf 84122371432581)) (lf 100617059360903) (lf 127008023044231) (lf 1957999)) (node (lf 86321931657363) (lf 35737416622097) (lf 123709085573265) (lf 16980598971)) (node (lf 10404369013426501156891) (lf 106115288719541) (lf 139103322218653) (lf 3178789)) (node (lf 87046201075363972919820304) (lf 106115557138589) (lf 468429893160960036) (lf 3178845)))) (node (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (lf 123708011454609) (lf 3959873567) (lf 131407143297191)) (node (node (lf 43432789811215) (lf 123157382692916) (lf 43432789811215) (lf 43432789811215)) (lf 8560118009301034123428) (lf 7315529805) (lf 1071986469257216176)) (node (lf 47832446984211) (lf 11879653521) (lf 52232641372183) (lf 1139544861982818492)) (node (lf 121506840682651) (lf 9150449853405433594024) (lf 123710025195735) (lf 3309873))) (node (node (node (lf 2617368583) (lf 125353990062096) (lf 2617368583) (lf 2617368583)) (lf 99517413531813) (lf 35738154827808) (lf 1908967)) (node (node (lf 7674638256168252850316) (lf 139650862661696) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7315267629) (lf 1695823) (lf 2056403)) (node (lf 100615985488019) (lf 12550824083) (lf 6376104027) (lf 3285391)) (node (lf 122606218076303) (lf 1126003273486450842) (lf 9371954918371161194702) (lf 3326271))) (node (node (node (lf 22541129293831) (lf 105563585773596) (lf 22541129293831) (lf 22541129293831)) (lf 56627600613383) (lf 125358017388676) (lf 68726792429613)) (node (node (lf 14161240211) (lf 138553901154406) (lf 14161240211) (lf 14161240211)) (lf 385063) (lf 13893165199) (lf 16712106168)) (node (lf 396330512580509704) (lf 9002857885867424645268) (lf 68725718605853) (lf 3195157)) (node (lf 53328528793617) (lf 68723570810909) (lf 1013431976714698912) (lf 3293515))) (node (node (node (lf 10268778629) (lf 125354929586206) (lf 10268778629) (lf 10268778629)) (lf 1035923583082487942) (lf 114362498449544) (lf 1648378493358686254)) (node (lf 99516339658901) (lf 35737416572945) (lf 14027432081) (lf 1144052860663316666)) (node (lf 120407194837147) (lf 106115288719529) (lf 1826911) (lf 3162407)) (node (lf 123705863954589) (lf 139101174472861) (lf 9003074085041039229092) (lf 3293533))))) (node (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (lf 123705863954577) (lf 9298023808194401697964) (lf 1892455)) (node (node (lf 11342651529) (lf 100066832859176) (lf 11342651529) (lf 11342651529)) (lf 26940786663433) (lf 647245) (lf 17114718415)) (node (lf 1237015) (lf 11879702697) (lf 15101206673) (lf 68726792364093)) (node (lf 981886983952621714) (lf 136901614297241) (lf 69825498701911) (lf 3326247))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (lf 29140078370853) (lf 8523276319) (lf 1071983720075411622)) (node (node (lf 113810124972175) (lf 123157516910646) (lf 113810124972175) (lf 113810124972175)) (lf 385069) (lf 6241755149) (lf 1007699)) (node (lf 84023517438318590189256710) (lf 3959857203) (lf 122609976533143) (lf 140204511707358)) (node (lf 8117288054694580748428) (lf 1531963) (lf 123710025162911) (lf 3277107))) (node (node (node (lf 10134560903) (lf 86871619387416) (lf 10134560903) (lf 10134560903)) (lf 125905424130181) (lf 106115490054320) (lf 1908965)) (node (node (lf 1812111379) (lf 2031736) (lf 1812111379) (lf 1812111379)) (lf 11879686285) (lf 6375989319) (lf 1126034062429536434)) (node (lf 118209782210711) (lf 32988906012692) (lf 6376087579) (lf 3178761)) (node (lf 999887088878010510) (lf 33539064504349) (lf 53332690051153) (lf 3260741))) (node (node (node (lf 22541666230281) (lf 126454307012636) (lf 22541666230281) (lf 22541666230281)) (lf 10847144912193109417990) (lf 1468229558850871302) (lf 15906676909)) (node (lf 29139004465171) (lf 11745419407) (lf 53331750412305) (lf 8389615707)) (node (lf 88520954912905) (lf 101717107859607) (lf 12839366271999406604316) (lf 3227927)) (node (lf 35736342732817) (lf 106115557187765) (lf 194620404039779) (lf 3260753)))) (node (node (node (node (lf 1089541) (lf 3195245) (lf 1089541) (lf 1089541)) (lf 123705863938201) (lf 8523358267) (lf 61029808136231)) (node (node (lf 95118293082253) (lf 125355600674856) (lf 95118293082253) (lf 95118293082253)) (lf 468396903785332744) (lf 1695949) (lf 140203773452463)) (node (lf 17044108140551) (lf 106114751766697) (lf 5839151123) (lf 68726725247036)) (node (lf 33537050976269) (lf 101716973658265) (lf 69825498701855) (lf 3260715))) (node (node (node (lf 13221798021) (lf 86871082516496) (lf 13221798021) (lf 13221798021)) (lf 55528088969221) (lf 11732696719620588355614) (lf 66527500754985)) (node (node (lf 44533509398541) (lf 138550679928886) (lf 44533509398541) (lf 44533509398541)) (lf 1433773) (lf 14832738501) (lf 679987)) (node (lf 118207768879251) (lf 3959840787) (lf 122060220711062) (lf 140204511707358)) (node (lf 2214846487) (lf 483355) (lf 140202699612375) (lf 3277117))) (node (node (node (lf 11208351879) (lf 123155503644696) (lf 11208351879) (lf 11208351879)) (lf 810742502202318980) (lf 869298094524989600) (lf 15638241449)) (node (node (lf 3422740499) (lf 126458199326806) (lf 3422740499) (lf 3422740499)) (lf 15906218149) (lf 7449731087) (lf 16980549861)) (node (lf 1253401) (lf 103916265447573) (lf 14967070931) (lf 3195149)) (node (lf 18144022470673) (lf 35738221977629) (lf 436900847076114464) (lf 3227975))) (node (node (node (lf 92919001325703) (lf 92369580261406) (lf 92919001325703) (lf 92919001325703)) (lf 100616656707719) (lf 14430036103) (lf 139104127590605)) (node (lf 29139004465157) (lf 1450033) (lf 1712335) (lf 13946306041455445753914)) (node (lf 828746454143238280) (lf 828762948696850582) (lf 139103053766813) (lf 3277083)) (node (lf 53328528744465) (lf 139100906021045) (lf 59930162520101) (lf 3227987)))) (node (node (node (node (lf 1409392645) (lf 3162479) (lf 1409392645) (lf 1409392645)) (lf 106113677861009) (lf 4362461215) (lf 495453140528185382)) (node (node (lf 918828891648401540) (lf 105565196386356) (lf 918828891648401540) (lf 918828891648401540)) (lf 101716168335525) (lf 1679437) (lf 15906513073)) (node (lf 47830433718279) (lf 11879686289) (lf 14698569875) (lf 1139548161054572732)) (node (lf 2213753419977885646860) (lf 136902151184553) (lf 69825364418591) (lf 3211569))) (node (node (node (lf 2617319431) (lf 1179664) (lf 2617319431) (lf 2617319431)) (lf 10773132750418941878276) (lf 1581121) (lf 15638257893)) (node (node (lf 6493974569610265067656) (lf 125357211287616) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1417261) (lf 14832738445) (lf 2007251)) (node (lf 100615582834823) (lf 12148170899) (lf 66526426882073) (lf 3227907)) (node (lf 122606352326811) (lf 16845873339) (lf 122609976598687) (lf 3244351))) (node (node (node (lf 7305658333200028598407) (lf 86871887822876) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 56628003282983) (lf 13758931077) (lf 16712016041)) (node (node (lf 10403094675) (lf 136354475212896) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 16040730831) (lf 2039929)) (node (lf 18143619751945) (lf 9002857885867424759956) (lf 1810525) (lf 3211535)) (node (lf 35736342749209) (lf 68723839311901) (lf 123709958095056) (lf 3195211))) (node (node (node (lf 92918464454789) (lf 1294366) (lf 92918464454789) (lf 92918464454789)) (lf 127005875364007) (lf 1035945575865442438) (lf 69826438291535)) (node (lf 99516071190675) (lf 35737416605737) (lf 14027448465) (lf 17114816731)) (node (lf 10404369013426501148690) (lf 101717107974313) (lf 139103053652125) (lf 3195173)) (node (lf 88521357631641) (lf 139101174472885) (lf 486445941139210276) (lf 3195229)))) (node (node (node (node (lf 9463472261) (lf 3309935) (lf 9463472261) (lf 9463472261)) (lf 7084274890716363292816) (lf 8523309111) (lf 1071984270166999238)) (node (node (lf 9961593105863934074886) (lf 126455917625396) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8560081976655523119240) (lf 5436448781) (lf 130857723101360)) (node (lf 30238650327047) (lf 12953460881) (lf 423386749323591750) (lf 2089087)) (node (lf 103914386186381) (lf 9150449853405433594008) (lf 140202833862875) (lf 3326257))) (node (node (node (lf 2617434119) (lf 126453501706256) (lf 2617434119) (lf 2617434119)) (lf 95119098552453) (lf 106115557171361) (lf 15638257833)) (node (node (lf 7674638256168252850312) (lf 1753174) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094009381) (lf 5436465223) (lf 2056371)) (node (lf 118208171532435) (lf 1482805) (lf 6241869907) (lf 3293443)) (node (lf 122606218043535) (lf 1548349) (lf 8265145767599913156766) (lf 3350935))) (node (node (node (lf 22541666164743) (lf 1277980) (lf 22541666164743) (lf 22541666164743)) (lf 56628540203047) (lf 1630279) (lf 1639370194458083372)) (node (node (lf 7748434236364146507923) (lf 139653412798566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449468967) (lf 16040845519) (lf 136905574121656)) (node (lf 396334361072549896) (lf 1499191) (lf 68725987057741) (lf 3227925)) (node (lf 53330676293663) (lf 68723570745373) (lf 123709957996704) (lf 3342667))) (node (node (node (lf 11342520453) (lf 126454441230366) (lf 11342520453) (lf 11342520453)) (lf 1035927981531652230) (lf 1044949476048404616) (lf 1648386740299874350)) (node (lf 99516071190661) (lf 11215908654132681343016) (lf 15101206733) (lf 2072701)) (node (lf 102814874558611) (lf 106115288719513) (lf 53332690034775) (lf 3211559)) (node (lf 88521357598865) (lf 103915996946589) (lf 8707908163813707907236) (lf 3342685))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x239645f85331181 0xd72473c0750019 0xdb21a9c3530d72 0x90c1a9435d8666) (w 0x1f400648e98202 0x1acc38c48eb80e2 0x14d429247198e3a 0x16d4294471d8b12)) (q (w 0x1854356836491db 0x17c032800491df 0x17fc35a860491e3 0x1e3421282ac8bff) (w 0x181600287370e72 0x1882479c2eb0155 0xed40c348f58d86 0x125247bc1a70356))) (q (q (w 0x23ee2d588f98b42 0x14aa47ec6af0a41 0x1b9438648ff826a 0x4ac098800c9203) (w 0x168c234852e9207 0x241e0758346920b 0x1e0a38ec1130e39 0x198c4614783903a)) (q (w 0x80c0b849099192 0x243610081709217 0x1c5a487c5e50c21 0x209c3eb49118de2) (w 0x245628285d69227 0x245e1fb86d11221 0x1ca248cc5330ba1 0x2476378891b8d02)))) (q (q (q (w 0x247e43f88811106 0x17ea32bc6570dc1 0x11b429649218cc6 0x249636486dc9247) (w 0x147c493c6a70e49 0x24ae37887149253 0x16e4496c46f0a5d 0x1cf639e8758925f)) (q (w 0x215a3acc5a51259 0x1d940924931841a 0x24d60fb81c09267 0x113a49bc6510dc1) (w 0x14142f049398636 0x24f619283489277 0x1daa49fc6630e31 0x1b2446347418e82))) (q (q (w 0x250648487188ed7 0x1f724a1c6d11131 0xab42468791100e 0x251e137836e928b) (w 0x24a24a4c33706ad 0x111a265c4cb099e 0x11bc00644cf8636 0x1b441fb87169253)) (q (w 0x2536100844c9297 0x253e2ab83bf0e2d 0x1e4a0cbc199032e 0x14b23c9c2ad0e8a) (w 0x1ab42fa49518d6e 0x100c368871692a7 0x255e33582b492ab 0x23fa4acc6f50569))))) (q (q (q (q (w 0x7dc0b548ff8b72 0x1d9e411876692b7 0x217c4aec0fd1131 0x1204254848292bf) (w 0x1db63a2876c92c3 0x19a438c4963824a 0xd5a4b3c57712cb 0x9a41b849698806)) (q (w 0x230410d88b292d7 0x25be18d82a492db 0x25c610781f710f5 0x24b24b9c6590e31) (w 0x169c29749758b3a 0x25e6331869892ef 0x7024bdc6c506dd 0x15c42eb40d781ae))) (q (q (w 0x1e463c882ac92fb 0x25fe10185ad0bbd 0x1a424c0c57512a9 0x12c434c498389b6) (w 0x15242578494930b 0x261e2ef85e109b2 0x11324c4c6b90e25 0x3f40b9498b8636)) (q (w 0x4bc006498d841a 0x240c43b498f8272 0xccc36889689323 0x264e096800c92d3) (w 0x14cc2924995826e 0x266618d82a2932f 0xf74386499b8caa 0x152c363499d8ac6)))) (q (q (q (w 0x267e041816a8a97 0x22624d0c08302e1 0x324d1c84b0726 0x269e07d89a581ea) (w 0x26a608380e102dd 0x23ac4d5c0fb02e5 0x20da4d6c12d132a 0x15442de49af85fa)) (q (w 0x26c637d86c68b7b 0x20624d9c4fb0909 0x26d633e848d1226 0x1cda4dbc6f10e4d) (w 0x143c689b99046 0xfbc20082b49377 0x144dc87d8937b 0x12842e549b9891a))) (q (q (w 0x27061928344937f 0x147a4e1c6a50be5 0x1dc15249c58b0e 0x5f42b7855480ef) (w 0x272633785fa938f 0xfc61f884050569 0x1d0a4e5c22d0be9 0xcdc06f47438e8a)) (q (w 0x1d3441287d48e8b 0x1b1a4e6c08b091a 0x3e44a449cf8672 0x2746116828c9293) (w 0x25a24e9c3390569 0x19b424a49d58202 0x275e350869b09a6 0x276635082c90d31)))))) (q (q (q (q (q (w 0x276e39486b30db1 0x19ca4eec32506c9 0xad24efc69913b2 0x186c4ed49e193ae) (w 0x1be415a49db8c3a 0x27961e8843c93c7 0x1b624f3c1190a49 0x105445949e98c36)) (q (w 0xe5c4f6c8a513d7 0xefc1a249ef84e2 0x21dc42f81fb0896 0xb8c1928427133a) (w 0x1b941c0827b114a 0x20da4f8c889045a 0x1a844f282fd0a12 0x27cc17789e493e7))) (q (q (w 0x22244f888b303e2 0x226446588c313de 0x1544f486cd0d96 0x276c425861d0c36) (w 0x27c60fd844c93df 0x27be4f7861b0dc1 0x27ce39c87370009 0x19ca4fac2e3088d)) (q (w 0x27de34d86a1095a 0x57a4fcc17b0385 0x1e4c41049fb80ce 0x27fe251870893fb) (w 0x9dc500c9d306d9 0x281619983549407 0xab24ddc9bb0559 0x1a942f8478d8f1a)))) (q (q (q (w 0x1f663ec848c940f 0xad2504c3e70569 0xd5a505c3ff07da 0x2340d54a0d8596) (w 0x1ce439b88f0941f 0x1ce633885fc8e6f 0x23c60f881e510b9 0x1cc639987310009)) (q (w 0x1cba399c1070a49 0x57a508c6f70b66 0xce41de4a13822a 0x285e3788728942b) (w 0xb8433e840f13f9 0x1b244f44a198e4a 0x148c35783649437 0x287e0768160943b))) (q (q (w 0x27be50d89ef1191 0xd1c50dc6a90e19 0x288e191836c9443 0x289644585871125) (w 0x2322513c17901bd 0x130c33e4a298d92 0x28b61cd86e09457 0x13aa4f4ca2913d1)) (q (w 0x1b1a514c8070fd2 0x200a1dcc3bb0772 0x244e2cd848d1226 0x1cba203c3b5080d) (w 0xb9c0554a2f8df2 0x28ce17e843c9463 0x282251ac6a70a3d 0x28b413d4a0987e6))))) (q (q (q (q (w 0x28b64f7861b00aa 0x27bc30d83870dc1 0x1b6436589f693df 0x28b415782e30dfe) (w 0x187430d89e913de 0x155c0e585dc8c37 0x276e4ed88ca93d3 0x1b6e366837b0db5)) (q (w 0x17624f7c5a70bb1 0x78c21e44d389a6 0x1ab42f94a2d87ae 0x12b434d4a378692) (w 0xb9c0564a398d42 0x148c3558610815b 0x28f606a81029477 0x6aa51fc0a5017d))) (q (q (w 0x1b3444c4a41811e 0x291634782b49487 0x291e289859d0a51 0x29260a085150a59) (w 0x1a8a525c1410019 0x1caa30cc69f0c32 0x44c43b4a4d8b4a 0xfa41fc82b4949f)) (q (w 0x29462d6872a87d3 0x1f8c3e1c8270f85 0xcd4128835494a7 0x1541b742b18562) (w 0x19e44a24a5580a6 0x1aac30a4a578cee 0x5cc011835894b3 0xc2c2264a5b81fe)))) (q (q (q (w 0xc2c1f4844894bb 0x1782530c44d14bf 0x177a531c57109f2 0x169c2ef4a6589e6) (w 0x13cc2d185de94cf 0x29ae2b985e094d3 0x29b62ce856d0bb5 0x189a4d5c07d1355)) (q (w 0x5b2537c67508be 0x1b7a538c1710042 0x18ec3704a738d96 0x29de05282ec94eb) (w 0x148a53cc27706d5 0x5ec1de4a5994b2 0x84011835294f7 0x29fe331871494fb))) (q (q (w 0xd52540c6bb0e51 0xd62541c6b50d86 0x1a82542c6b50d86 0x12543c6470a0a) (w 0x169429747438e86 0x2a2e1858a089513 0x71a546c27906dd 0x28c05f4a8f814a)) (q (w 0x2a4e33a87289523 0x1ca454ac2e906d5 0x17943094a978de2 0x283650683589533) (w 0xdc254dc5a50a55 0xb8c1b84a9d84a6 0x2a8628580c0953f 0x26f2551c5e50c29))))))) (q (q (q (q (q (q (w 0x1ca254bc333152e 0x18f42414aa593c6 0x13c05b4aa78a0a 0x82422640b78092) (w 0x199422a85fa9553 0xfec1f582b49557 0xabc1598408955b 0x2ac635f8728955f)) (q (w 0x1132559c5e90c3d 0x11c45534a9f953e 0x1cac34489e2954f 0x4cc1b64ab58e5a) (w 0x2a2c2244ab78666 0xc542274a8b889a 0x1c4c35d86029573 0x2af61fb84489577))) (q (q (w 0xb3601482cd04a1 0x2b2479c4e311e5 0x13c51840ad809e 0x28c61ba835c809f) (w 0x24ba55bc379156d 0xe2c4c6492f828a 0x1ce63678738931b 0x250255dc6cf1575)) (q (w 0x81422449418dfe 0x132e2ca84ca957f 0x1239fc73f0009 0x1cec00247358e6a) (w 0x1cee3c482ac800b 0xab23c4c78b0559 0x1e9419842ad8f1e 0x1e3e3d383308f17)))) (q (q (q (w 0xcc23d1c7a30661 0x1f5424643318f42 0x1e963eb848c8f43 0x12323d3c7db0919) (w 0x1f7c24647d58fba 0x1f5e3f78510891b 0x14423edc7f10a21 0x1fb428847dd8fe6)) (q (w 0x1f7e40485e68a23 0x1bba2f3c80b0bcd 0x20943d946ef9052 0x1d5641287548f67) (w 0x1df23b1c8250ec5 0x2094400477d904a 0x1fbe41288168fdb 0xcc239dc8250e75))) (q (q (w 0x20943d04331904a 0x144641285108f43 0x1d723a7c8270e9d 0x209c3bb475d904e) (w 0x1eae41387aa8eef 0x203a3f8c8270fed 0x209c39a47f3904e 0x1e2641387888e6b)) (q (w 0x1e923d1c8270f45 0x208c3a447a5904e 0x1d7e411875e8e93 0x1e023bcc8230ef1) (w 0x208c3e247819046 0x1f3e41187ce8f8b 0x1f5a3c5c8230f15 0x208c3ef47d79046))))) (q (q (q (q (w 0x1f1e40e87c68fbf 0x1e6a3a8c81d0ea1 0x20743f3479b903a 0x1640e80048fcf) (w 0x1e9a156c81d0559 0x201c3a547a7903a 0x1dc640387708e97 0x1f423e4c8070f91)) (q (w 0x201c3f447d1900e 0x1fde40387fc8fd3 0x1cfa3fec8071009 0x201c3ea473f900e) (w 0x1ef63df87bc8fab 0x1d4a3c3c7bf0f0d 0x1efc3b947538f7e 0x1e7e3df879e8ee7))) (q (q (w 0x28da3dfca0306e1 0x254c1a24801845a 0x1c45534805845a 0xf3c1e8886a900f) (w 0xca419389ba9013 0xd2c1a3822b1017 0x141422c8484901f 0x9c431148178c8e)) (q (w 0x199427f8698903b 0x209619283469047 0x2512413c3cf0879 0x17cc2fa82bd0946) (w 0x254e378872a9053 0x175a501c1370019 0xc242264a3789e6 0xd52560c449155a)))) (q (q (q (w 0xac419a8ac38056 0x17cc35287088563 0x1c5c1648958958b 0x9744dd42c98e32) (w 0xb3c128495984ae 0x1afc1aa83570056 0xa32128c7190e2e 0xd5a1aac22504a6)) (q (w 0xad2158c3350562 0x27ca184c3130612 0x109c43b43138216 0xa341148790958f) (w 0x2b262128363083e 0x582565c6bd0a59 0x96c54c4acd81d2 0x2b462c185cc959f))) (q (q (w 0x1bd4569c33514f5 0x57c1b1829095ab 0x2b6608589b895af 0x2b6e33a857d0e4d) (w 0x1bcc2d88513138d 0x145409f80de938f 0x2b7607c8179066e 0x2b22184c3091065)) (q (w 0x19402f810b0e7e 0x1da2564cad702b6 0xdb256fc129000a 0xccc1ba8ae1828e) (w 0x2b9612a878c95c7 0xc2442d8ad510e5 0x7bc224844b06ea 0xc260e581e503b2)))))) (q (q (q (q (q (w 0x254a56ac5810b99 0xaac2194ae78b72 0x4240ad442f885e 0x2ba637a87168867) (w 0xf94575c2ad0f5d 0x2bbe05181c695db 0x2b52578c0050ec1 0x8bc2294ad58ab6)) (q (w 0x1a94579c5f10be6 0x2bde071819895eb 0x2be608580e302b5 0x104456b87370f19) (w 0x2be421e83d30816 0x2bee1618aec8e6f 0x1c5a57ec25b0c29 0x11a44764aff896a))) (q (q (w 0x2c062d8849491db 0xd92581c0e30e7d 0x6f405e4b0584b2 0x23403c80c0960f) (w 0x72c22588f09613 0x2c360368a909617 0x216a587c3750889 0x23c60f288f115c6)) (q (w 0x2c4602f810f02bd 0x2c4e1028ae31065 0xd94189c1150625 0xcb4079815c962b) (w 0xa3c1178b1506c2 0x11b443343618ebe 0x5160a2892c962f 0x7940ec88f110ad)))) (q (q (q (w 0x1cec3d483e091e3 0x1e3258cc3ab125b 0x17cc144828306c2 0x1ee258dc6a50dd2) (w 0xea458ec431055a 0x2c862f28266963f 0x2c663878b190e11 0x240438686e71225)) (q (w 0x1f541d487909647 0x17dc0328452964b 0x16dc2974b278526 0x2cae374870c9653) (w 0x2c340064b2d8796 0x5245254b2f9612 0x2b742848b2e9663 0x2cce201844a965f))) (q (q (w 0xe8a59ac10f1371 0x2cde1a9835b0666 0x17c0af803f051d 0x220459788409673) (w 0x7940ec81ef10d6 0x7ec22548418396 0x19843f987969677 0xaf424e8b3d8606)) (q (w 0x1e844068660967f 0x2d0e032828e9683 0x2c2a5a2c3f70895 0x2c2e1fb81cb1666) (w 0x2c2c599c1f11165 0xaf45a048419082 0x2d1e33e87249617 0x1e525a4c6a50bca))))) (q (q (q (q (w 0x2d361818b4b8e76 0x21025a7c01b0bed 0x1e843f0484185de 0xbbc2254b5189d6) (w 0x2d5620f8b4c96a7 0x2d4424c85f70572 0x2d4c58982d9167e 0x160443b83f7086e)) (q (w 0x19825a9c4c10b1e 0xbbc5a24b57857a 0x8144a9884296b3 0x21da5acc57d16b2) (w 0x2d6e2608b510b06 0xccc452811110ed 0x5840af80e106b6 0x12742fb82250512))) (q (q (w 0x2d4c5ac8b5b0932 0x2d4e1fb86d10a72 0x2d6622987430f95 0x8bc4dc4b5b8036) (w 0x4545a08b5b0bee 0xdd41ab4b5d818a 0x16045ae4b5f8666 0x196449588ca96bb)) (q (w 0x3ca5b0c3f70da2 0x1cc42a3875b0336 0x17dc1178b1f1226 0x4445ae8b6116b6) (w 0x3145af88a5022a 0x13a40b0815f01c2 0x19c05782f905e6 0xcfc21b83f716a6)))) (q (q (q (w 0x14e42e985cd0982 0x29dc43b40af8da2 0x231415a868504ee 0x10545aa419b906e) (w 0x10041f7819b114a 0xb640b080e1166e 0x179411282b90512 0x126424e85f10bee)) (q (w 0xbbc140814f16a2 0xbf44594b538da2 0x163c2c08b5316bb 0x26da5a9c4c10a72) (w 0x22ac4588b618d02 0x15f44a988ca96c7 0x57c143836496cb 0x2da600d816096cf))) (q (q (w 0x1cd411780650bee 0x1ab45b3810b022a 0x1f0c3f98b5715e6 0x166a5b5c4eb0fc6) (w 0x2d925b6c7351006 0x17342e980af16a6 0x112a057c5391082 0x21061fb88731626)) (q (w 0x12325a9c9531161 0x1db659c81290eda 0x1e325b2c2771379 0x237a5b7c3ad0f16) (w 0xba44de4b6596ca 0x1a0456788b896e3 0x2dce45e89b70cea 0xdd422383f31569)))))))) (q (q (q (q (q (q (q (w 0x2dde356861496eb 0x232259acb351225 0x1e7c24640af815e 0xb6415d865b0606) (w 0x24042c0858b0e12 0xfd42254b798dca 0x2df6051800c96f7 0x2b740e385091612)) (q (w 0x21d441a88a3028e 0x7c40e588f116f6 0x2c7a5bfc1ef03b2 0xb6458d4b81857a) (w 0x2c6e38787090576 0x2d343748b810e19 0x2c6c16c8b81857a 0x7640f78b7916fe))) (q (q (w 0xbbc19f81e503e2 0x1ac258dc57d0a72 0x2e0e33e8b798bca 0xb6415d865b1649) (w 0x1b9448085810e12 0x2c9629c85d30982 0x19745c2c2bb0e1d 0x2e261e28b2a970f)) (q (w 0x1fa4384865b09d5 0xc0c5a6879d0dd2 0x14e42e984c1170e 0x1f8c3d186b08f3b) (w 0xa3c06285ef09d6 0x1e8e19f816102be 0x1cd40448af707c1 0x13ac3f1874f0f56)))) (q (q (q (w 0x13aa3a7c06500be 0x8bc08a89f30fca 0x57c14787a30216 0x150c2a387090e9e) (w 0xcfc4898b230dce 0x814225474f8982 0x2bde2c18b508f47 0x14e42e984c10e9e)) (q (w 0x126450387088e9f 0xb5c3a74b8b8cb6 0x2e2c5c3879d0556 0x1d3e29c8b1b0ba6) (w 0x2e2c2608a290f21 0x1e7629c8b890ba6 0x1e72514ca5309d5 0x2c6c5c3874f05e2))) (q (q (w 0x1e762f786b08e9f 0x217a529caf101e5 0xefc578c8771676 0x2e363748b2d0e1a) (w 0x45459c878f0f39 0x1c241f080e913e6 0x166c37385431646 0xab43c687fd0f52)) (q (w 0xcfc5c687910e76 0x2c842fa478f818a 0x2cd43c2822f051e 0x4440878b5b0faa) (w 0x3145ae878f0b06 0xbf4179816102be 0x2c945c5874f00ce 0xbbc58d85d30982))))) (q (q (q (q (w 0x1d3e29c80af170e 0x240416c83a91699 0x21d42dc88bc8f1f 0x23c45bf8b7b0ffb) (w 0x2c6e0ec81f10396 0x2c62590c225166d 0x79416c8b871702 0x1e3c0f781d903e2)) (q (w 0x1d3c2e681f103de 0x14e419f80af170e 0x1d3e5b188ae815f 0x2a623c7c0410c29) (w 0x2d9a16dc2db05ae 0x1e5c1958735022a 0x22ea58cc303169a 0x17942f94b2596e6))) (q (q (w 0xdd4504835296bb 0x131c266861096c7 0x2da60328b68899b 0x5840af80c50e85) (w 0x21aa5b9c289045e 0x2d7a435c3f707ea 0x1e3a5bfc6d107ee 0x16e4395478f807e)) (q (w 0x22cc4358af09703 0x2cfc2f9486b83ca 0x2d9c16c82890d5a 0x16e44404b8782be) (w 0x2e3e24c8452971b 0x17dc5c8c49d16ad 0x1d0c40887cb171e 0x2e344714b9393e6)))) (q (q (q (w 0x18f42368622971b 0x1a043504b9591be 0x2e662f285f0972f 0x2d0a5a7c22f169d) (w 0x203440a873116e6 0x1b444de835a9687 0x2d8e1998b631176 0x2e6e36883f71255)) (q (w 0x28125cec7c3171d 0x2e7e1ba86d107ee 0x2e860b080e116c5 0x10b618182a90859) (w 0x10b23dbc7b70f32 0x1d5439e87950f72 0x31c0d984c5013e 0x56c03287b713e6))) (q (q (w 0x13aa04fcb1102be 0x285a216c48b0912 0x22ec45e873d8d12 0x12523aacb631462) (w 0x2d4c2a484b50b6a 0x1b441fb89111256 0x1ede45788a31162 0x1d743d2856101e5)) (q (w 0xb5406283030f2e 0x8bc5d0815f02c2 0xcfc11282b90512 0x128425285f68ebb) (w 0x2d8e071856896a7 0x1f643d389f30ff6 0xc0c154842a9743 0x12343dc879f05b2)))))) (q (q (q (q (q (w 0x14e43ae8b530f4e 0x1d762c5853d0b92 0x2cc25381911399 0x3141178adf0076) (w 0x1e7c5a9876c8f3f 0xbe40af8161018a 0x163c2c5875d00ce 0x14e42e485c70a7a)) (q (w 0x14fc06585108ebb 0x121c24585688edb 0x1db435885e50cfa 0xad23cfc7ef02ba) (w 0x3413a80b7011e 0x100c56e8b370202 0x22ec43a88350da2 0x41c1ae837306ea))) (q (q (w 0x1fc439283ad0f3e 0x1e5c3ca83a70dda 0xae41448303169a 0xbbc140814f044a) (w 0x2cf205bc2d90666 0xdd443a479f857a 0xccc1b9836b028e 0xebc06987348fe3)) (q (w 0xebe1818b4d0f2e 0x1ed441ac7c308a5 0x5541d782a90856 0xa3c032805f02ae) (w 0x1ab435587f104a6 0x2d4c3cf85f30bee 0x7640f788f1016e 0x2de16c81cb03ca)))) (q (q (q (w 0x1c945b784c31705 0x1bb406287ef0eda 0x2d340af81610f2a 0xcfc15c82890606) (w 0x2e7440c415785b2 0x2da439284c30cfa 0x2d742f985f70d4a 0x174416c8b3f02ae)) (q (w 0xdd445941578a72 0x57c1d7c10706ba 0x42c39a46ed80ce 0x57c3cb87f1822a) (w 0xae4144822f0606 0x2da456c8b6690eb 0x2c2c2f985f70d5a 0x22a4e6cb3916a6))) (q (q (w 0x28405984a70322 0x1cd439887570e9a 0x57c0b081150216 0xae4144822f10ea) (w 0x14f42c7858b139a 0xd820c8c5c90b8e 0xc0c3cc82830512 0x20d440c43618572)) (q (w 0x1f1c22944a78cfa 0x129c24585690ff6 0xd94143815d169e 0x1d361b1828e894f) (w 0x1a9439284a702aa 0x2d742f985f70d5a 0x7bc1b08b530f3e 0x55629c82d903ca))))) (q (q (q (q (w 0x27cc392881b1455 0x2ce408586a516d2 0x2e1c5ae85f30bee 0xd8616c8b3f10ea) (w 0x20845c88b4915e5 0xa0c5b98b430f96 0xc22253c74d0936 0x2dc45788a307ee)) (q (w 0x172429c833f02aa 0x210445140b7815e 0x163c177875d115e 0x64616c819082ab) (w 0xd6c56f82251671 0x31432c86bf169e 0x58438c871701c2 0x19c36883f702be))) (q (q (w 0x1d740aa88af1146 0x14e42ab858f0322 0x17441b0815682ab 0x1afc38b41578a72) (w 0x1b441fb819186b6 0x1bb445788a30613 0xd86033816101c2 0x4a2376cb4f1725)) (q (w 0x1d8c39d875d8842 0x2ce43768b91101a 0xbe42ab8361044a 0x19c0af8161018a) (w 0xbe408a84a685f3 0x139c0af8161018a 0xb642e8815700ce 0x2dc29c80af02aa)))) (q (q (q (w 0x15843b080f2816f 0x3142078945055a 0xa24117815f02c2 0xbdc17881f1067e) (w 0x25120aac58b0a7a 0xbe65a98157881e 0x2bc29e858b02aa 0x2dc17b82f10a72)) (q (w 0xd863c9881482ab 0x156c07944a796ae 0x2bcc35287248ddb 0x1f2c37689450986) (w 0x129c15687930ec2 0x57c0b080c5081e 0xbc419f8289045e 0x7c42e8849b05ee))) (q (q (w 0x103c25346ed8a72 0x2d743528a188f3f 0x17ca3cfc79f0be6 0x1c9420786a5094e) (w 0x1e7e24d879f0986 0x1e7a41ac7c908a5 0x2bc0aa85d10dda 0xbdc17881f10a72)) (q (w 0x10cc3a140b7816e 0x14f4489848d1742 0x1e5c3f8836482ab 0x1bb65a683030656) (w 0x1e7e17781d910d5 0x1bc438b834f152d 0x28c445d88bd0da2 0x57a1a7c7b70eaa))))))) (q (q (q (q (q (q (w 0x155c29c834f020e 0x6463688190869f 0x2e343aac6810e59 0x2c923f8c8e311ba) (w 0x19d456747fd8ffa 0x238c5c687f10e5a 0x44407087fd0612 0xa241a7815f02c2)) (q (w 0xc262ab8539044a 0xd3e4598b7f1191 0x38c3e287f90ad1 0xd3a3fccb5b08a6) (w 0x1edc29c815b01c2 0x1ff41d787b68ffb 0xcb45ad85f4875f 0x2ce45b3815b0d5a))) (q (q (w 0x14e43a687fd96a6 0x10c41548b1890d7 0x19c00287b905b2 0x42c088886b00ca) (w 0xc241d78b390ffa 0x2bc05b85390f3e 0xebe284869c8613 0x18f43cfc46d0c3d)) (q (w 0x17943c7486b8d02 0x22ee2dc887290eb 0x285a489c8b10e9e 0x6441b98b6516e2) (w 0x21d448987f10666 0x1e320c8c10715be 0x273658889f3081a 0x2dc05785570322)))) (q (q (q (w 0x8bc11282f705e2 0x57c0b080c501c2 0x14e418481f10512 0x5565a981548323) (w 0x1fcc2298b570bed 0x1fce27587e30f86 0x2d4c59c81550ba2 0x286629c815f00ca)) (q (w 0x204c5a187f716c5 0x122c3fc85f716ae 0x56c03282871432 0x14e45a98b3902be) (w 0x1fce5a987f29433 0x2d5c515cb5d04cd 0x1d0c39a88150efe 0x2a5e1478161018a))) (q (q (w 0x5560aa87f30ba1 0x18f4236850908fd 0x2e523f9c8df1086 0x1c4c35d86f116ca) (w 0x1fca56cc6d10e32 0x19642fb845112a6 0x2a8c3a787f115b2 0x155c2be858d098e)) (q (w 0x2c2e4e68ade95e7 0x1c5c50b8b7106e5 0x17dc22887f30de2 0x1fc43688ad90cb2) (w 0x2c2c08489130666 0x2bcc2e884bf1546 0x2a5c02c828702aa 0x2d4c59c82f70aae))))) (q (q (q (q (w 0xbc450c81070a72 0x99a0aac1f105fa 0x2d5c2f2880d0efa 0x2da414785f70bea) (w 0x2ce45a9815500ca 0x7c405b80af0322 0x55629c830905e2 0x27cc0c8c40b0f19)) (q (w 0x57c0858115050f 0xbdc1788289045e 0x2d5c5ac85f68efb 0x1fce5a98743102a) (w 0x122c29e8b6b0ba1 0x2d5c40987f70ad2 0x2da40b085f701d2 0x286408587f300ca))) (q (q (w 0x5543be8b3916a6 0xbf40f880b7015e 0x57205bc5390612 0x1ac4288876d01a2) (w 0xeb41d4870b0bde 0x7bc1818795169a 0x14e437282d90ab2 0x139c5a341558572)) (q (w 0x22c18180b30b8e 0x1d843f787510f36 0x3cc01d88750eb6 0x57c0b080c514a6) (w 0xae4144822f02aa 0x1b9416c85630abe 0xdd445241558a72 0x23c445983f5088a)))) (q (q (q (w 0x1d72184c2ef0396 0x1dfc3c287890e82 0x17d415e85e504ce 0x3145298b69169e) (w 0xb64147815f02c2 0x17da2e3c5391672 0x1f0418184530cba 0x130c39245ef8f2a)) (q (w 0x1c2a3aec58b0ba2 0xc223b6c65d0576 0xc2616c81ef16aa 0xa3c0af83630b8d) (w 0x1e843ca830300ce 0xcfc0aa83090eba 0xb642b185590abe 0x55629c86e50eda))) (q (q (w 0x31407987a10eb5 0xa24117815f02c2 0x5540f8875d05f2 0x158c2ac855f067e) (w 0x14e4372876d05b2 0x2c6c16c86ec82ab 0xae40aa82ef03de 0x1e8217cc22f0506)) (q (w 0x1e72184c0b309ce 0x281c38545c78e02 0x1c0645d88b08ddb 0xf8422985c70dd9) (w 0xc2418182ab0662 0x1d443cd87ad0116 0x45401d85110f8e 0x294c3ad87610ebe)))))) (q (q (q (q (q (w 0x57c0b080c501e6 0x15642af833f05f2 0xa2415c85390ac6 0xffc0cd403b845e) (w 0x14c430e88c48337 0x2cdc35986b70e5e 0xccc1b9885f0336 0x171a155c8cb114a)) (q (w 0x1cec1e286ed075a 0x14443e3855f08a6 0x314079875b0ec2 0x7c4178815f02c2) (w 0xae4144822f0076 0x14e42b18559067e 0xbe60628a528077 0x20da184c1f11615))) (q (q (w 0xb340d5887703f2 0x217c452819b0556 0xaae02a852e8337 0x32166c02f0019) (w 0xaac0cd83318202 0x217c21b83a706e6 0x10d20cdc8a50666 0xdca1d6c7890f6a)) (q (w 0xccc46f84e50c32 0x15f438085b90ba2 0x2de40cdc8770336 0xf14374870b0cb2) (w 0x3440678109075a 0xa040a783090186 0x7c459c85570ac6 0x4a2067c1070a72)))) (q (q (q (w 0x1e143c48741081a 0x17d42f282670efe 0x40328b69051e 0x14e40f88b39019e) (w 0x1c2c32c819a819f 0x21dc1e286e9028e 0x66e2ab8563075a 0x16342e884c50365)) (q (w 0x2de20d9c40d128a 0x6cc1d6819b0dd2 0x32c06480c7114a 0x56c0328a530186) (w 0xcfc0a780cf02be 0x158c2ac855f0502 0x33e29c81f11672 0x42c17b82f1050d))) (q (q (w 0x66c032874c8337 0xbdc59c80cf0ffa 0xbbc0f882fd05e2 0x2dc01d853902aa) (w 0x2dec42d40cf815e 0x66e43b8ae31626 0x42439882d90bdd 0xa1e17788b30336)) (q (w 0x99c18187810f31 0x17dc16b85e5057a 0x1945b4828f0bea 0x2740594287850e) (w 0x1e943a084e70252 0x1794133877f0f0a 0x294c00b8b690bea 0xbcc1478161018a))))) (q (q (q (q (w 0x5e19f828700ce 0x1e842c6809f0ba1 0x57c03380650bde 0x19c459819b05b2) (w 0x2c6c59c801702be 0xfd442f401785de 0x27e4598af1013b 0x158c17787fd0222)) (q (w 0x764177809e8167 0xec06780170166 0x157c2ac856302aa 0x230c29c80af016e) (w 0xee02f8a12802f 0xa3a04fc6e30eb9 0xaf45c240af8032 0x10d408489cc8167))) (q (q (w 0x1ed4593822f0eba 0x251439d87890f82 0x2de29c843d0752 0x1cba067c6bd0a55) (w 0x9f406781558d02 0x229419983730556 0x66e46580cf8b72 0xb5420c841710ee)) (q (w 0x2de1408107016e 0x6cc3da875d0869 0x66a0d9c9450f12 0x106420b8877028e) (w 0x229406381b305aa 0x56c032805f14a6 0xa0419f80b702be 0x14e421e83d50752)))) (q (q (q (w 0x15642b187070e0a 0x28aa05bc43d0abe 0x8a4161828d1672 0x1ed43dc87890f06) (w 0x198457a875c818f 0xf942ad85610faa 0x1e443d487c1101a 0xea406384350e76)) (q (w 0x1f2a063c539087a 0x2d7459382670f0e 0xa345a98b390337 0x10f406382290586) (w 0x19414940c78a72 0x38c21941b3845e 0x1e443d4873f07ca 0x2d4c0cd42878e76))) (q (q (w 0xa1c11482c3051a 0x10f41d480c71622 0x1742063c5390366 0x17420cdc53d085a) (w 0x15a4243849b0b36 0x1fb43f387f70336 0xf943d487af0f62 0x232c3788196850f)) (q (w 0x64c0c588c90da2 0xa440338287032a 0xa9c20c841705ba 0x14e421e83a9067e) (w 0x2de19f80b7018e 0x42c063c28506c9 0x1f0439f8b27065a 0xf540d9873b0f22))))))))) (q (q (q (q (q (q (q (q (w 0x1fe20c5c55f0e0e 0x1f0c0ad87e30336 0x17dc5a98b2706c6 0x6cc11482c3051a) (w 0x1cdc14341938076 0x104c033818b0326 0xec56b8411082a 0x10f41d4833f016e)) (q (w 0xbe205bc0170a72 0xa440af8161007e 0x89404e83528317 0x94c0ad828d01c2) (w 0xccc518836b020e 0x158c45988a506ea 0x1b44464409d8a72 0x22cc51888a48327))) (q (q (w 0x65e1a788a4832b 0x65c0cdc0e102b5 0x27429c8195020e 0x189204ec0b7002e) (w 0x12cc22e41958d02 0x11b40d58b0908fe 0x844284831f0c7a 0xd9412d8837118a)) (q (w 0x56c0708a53065a 0x65e1fa803b067e 0x2443ec84bd0929 0x6a40d5883702fa) (w 0x2a42143c1fb07ea 0x20dc0068509063e 0x7ec56e82870202 0x444085887713e6)))) (q (q (q (w 0x16442f803b032e 0x6cc0c588b300ce 0x2df2143c557067e 0x158c14342a795ba) (w 0xa1e29c855f0ab2 0x20dc464831f1689 0x65c088887703f6 0x16403388b310be)) (q (w 0x65e0d9833f0316 0x244438b809f1195 0x64c46487d907ee 0x158457c88b313e6) (w 0x6cc14381970ab6 0x5c29c809d0076 0x2c8204ec0b70aae 0x27e0b0829301c2))) (q (q (w 0xc7c58482a7017d 0x2de42f88370a12 0x20dc03680790019 0x21dc05b885f15ba) (w 0x7640f281cb1666 0xdca04ec09d03de 0x51c43b40b7828e 0xa040a7809e832f)) (q (w 0x1cd408588a4813f 0xa441ef8ae4850f 0x13ac2c180671646 0x2be44f987e50fb2) (w 0x174c2e684c10076 0x2c2153c539165a 0x33c43b40a18142 0xd4c0cb83a28163))))) (q (q (q (q (w 0x2c4083815b01c2 0xb7414682251196 0x1e2416a84190822 0x10f45c483bf07aa) (w 0x22cc29c8281029e 0x2e2c27587e3002e 0x2742e985cd0982 0x19c57b80670a72)) (q (w 0x174c5c585cd0982 0x4a2058c09d0a72 0x2b5c16e878d0ece 0x314148803f1712) (w 0x33e459815f02c2 0x33c2c785831669 0x58414980c50452 0x173426081b302be))) (q (q (w 0x2c429c85d31716 0x28a2058c09d002e 0x2bea067cb8f0932 0xea414685f705ba) (w 0x166c20c8aec832f 0x1ebc3f687e7085a 0x65c11483e50f52 0x99a155c3a90982)) (q (w 0x1e342f287810e6e 0xb5e14685f505ba 0x22427587530fd5 0x143b74089893e) (w 0x664066854702ee 0x2cdc070815b0112 0xaac1e982d7044a 0x27c02f8067019e)))) (q (q (q (w 0x53c21e83bf0752 0x13040d98281067e 0x64c29c85d30b9a 0xb0c16b40899166) (w 0x2cdc11285f7032e 0x56c03380e1019e 0x10341df81b1013e 0xa0419f814f087a)) (q (w 0x2c440c984c10366 0x5c04488b30a72 0x27429c85cd0ba6 0x1b9c2cd40898162) (w 0xf8204fc9010e1a 0x2b1432e80b18752 0x2b8c43b40cd8f56 0x33411480b082ef))) (q (q (w 0x2c63d58437067e 0xa9c2178ad50f49 0x14e42e685d30982 0x1ecc3f6809f0162) (w 0x19c27587e30fc2 0x10dc2e684c10366 0x27e29c85d31716 0x282058c33f0315)) (q (w 0x1f8c09484eb04aa 0x63c39a87570eca 0xfc06280b11646 0x27c0af81610522) (w 0x2e2c2e684c10366 0x2d4204fc5390ba6 0x42459a40a180ce 0x163c2c180a102be)))))) (q (q (q (q (q (w 0x13040d98b8b013e 0x27e29c85d30b9a 0x94c5ca89530fe1 0x1ac41b285e30bca) (w 0x15140ad80c90f6e 0x1e9414385810a86 0x1f8c2be85390e6a 0x2db2058c4c109d6)) (q (w 0xd940a9810b1592 0x17c42fb86ad050a 0x14e40588489093a 0x130403380cf00be) (w 0xc7c42040b18366 0x10dc05888af1066 0x2292058c17700ce 0x14e4058817715ae))) (q (q (w 0x33608883648163 0x3343a78b9f1191 0x1ab42f28225050a 0x28424e85f10bee) (w 0x1eda050c067019e 0x57c08381111462 0x2c42c785830142 0x13042be81b3013e)) (q (w 0x10dc29c85d30b9a 0x5e04e80170112 0x26da044c5e30be9 0x2ccc00b409d8d0e) (w 0x29c27b80bc813f 0x2c60ec88768143 0x33e0e5831f165d 0x217a0bbc1ef106d)))) (q (q (q (w 0x7940588177019e 0x5e4618017013e 0x7ec55a83150895 0x1f54409865e813f) (w 0x33e410867c8163 0x5e00b86311185 0x5de17882f70f21 0x62e34282770c41)) (q (w 0x2ad200bc017117d 0x1cba0c7cb75062a 0x66630f81978d76 0x14b20d8c46d0d02) (w 0x231a143c46f0292 0x1bd438d4017802e 0xc541858aa4854f 0x6c631e81b08557))) (q (q (w 0x1e8a16bc65b0e11 0x132430a42f3863e 0x96c2f2862d159e 0x18f43408a3885f3) (w 0x1192181c6810556 0x11b424143098fa6 0x12521f0c63d069f 0x10b627783e589f6)) (q (w 0x1c52217c3b70561 0x163c46544338dea 0x19ac38a443590ee 0x1f62244c2b5137a) (w 0x189224fc58b0b02 0x21da259c68308d6 0x1252262c8cb0b72 0x13a42e945118b6e))))) (q (q (q (q (w 0x151e2b185cc89d3 0x160e18a830b0569 0x188a2c6c6bf06b1 0x12522cdc5310d82) (w 0xc3405e45ef88d2 0x186622b84848bef 0x11b4297461d89fa 0x258422e84808ddb)) (q (w 0x187c174827a8e03 0x1e430e47058c46 0x120c012847a8c3b 0x1cde22e847a804b) (w 0x1b7a3a6c5130929 0x2b0c1ab474f8ca2 0x1d5e32886d88ea7 0x14ba00bc0170d9a))) (q (q (w 0x323afc46f0292 0x13942e747618a2a 0x1d9637287248b9f 0x277a3b3c33315c1) (w 0x2440d5476d8d0e 0x1df634487288edf 0x1e0e18680a50179 0x1192266c4cd0ba1)) (q (w 0x16414f47878086 0x1e7613083648f33 0x1e443c6873f0626 0x130c25f86108f47) (w 0x2f2266c4cd0f53 0x10f23d5c0bf003e 0x16bc29447ad85f6 0x1ec616082368f5f)))) (q (q (q (w 0x1a9439786750c25 0x1c323d9c70d0dc6 0x276c31047b78d4e 0x1c2a3dcc71f0c3e) (w 0x3640c347c387a2 0x1f1e406865e830f 0x26a3f0c5ab14c9 0xb1c01384b70346)) (q (w 0x11da013c0b9017e 0x3fc0b9409b89b2 0x198c38941a380fa 0xfac2c1844c858f) (w 0x4ec0b644b78892 0x1f9e34082aa8fcb 0x14aa3f5c6650d45 0x1a4c49547ed8276))) (q (q (w 0x285c3448aad088e 0x1fc603a81728fdf 0x1fce09d897b0a59 0x5c23fcc64b14e5) (w 0x11c0b947fd8262 0x23c060484182da 0x199c12585fc9177 0x187c30d862091e3)) (q (w 0x77c2c485d09227 0x27362f485fc92f7 0x13424edc05104f9 0x2b8c43744cb8996) (w 0x13464498a250b1e 0x1a8a503c2e304f9 0x8745604a138a0a 0x15642bf85cc9433))))))) (q (q (q (q (q (q (w 0xf54059843c944b 0x28a62d18a368167 0x148a515c5050bbd 0xe2449c4a918232) (w 0x2a960f285d2952f 0x794560c0eb02b5 0x2b160f8815a9587 0x71a564c6890e59)) (q (w 0x1772175c72d05d6 0x11ac30f4ad78a16 0x134a572c68d15b3 0x24c47b44d38b46) (w 0x5b4043839c91ef 0x16a43964af182d6 0x8040b64af38d0e 0x2bde1fe871895eb))) (q (q (w 0x9257cc08702dd 0x1cb257dc46d0a0a 0x16ec3964b0b8b5a 0x9439b4b118d0e) (w 0x284c28286690e6f 0x267e0ff899e9627 0x1b6258cc39306ad 0x1b3458c4b1b8c82)) (q (w 0x2c8633a86109633 0x177231ac6350db1 0x1b2436c4b23842a 0x14bc26a874c964b) (w 0x14424189610a5a 0x198c2fe474d8092 0x1d363a68622964f 0x1252597c0510a59)))) (q (q (q (w 0xf3c1a34b3589fe 0x2ce62378960966f 0xb1a59ec1d90b99 0x169c0a24b3f8d9e) (w 0x24144ba84949687 0x2d162d285d692eb 0x205a219c6630865 0x1b3c53f4b4780fa)) (q (w 0x135426b872c94ff 0x2d3e23686249693 0x1c125aac5151245 0x1d36320846d0e9a) (w 0x140c5abc0910181 0x2d96201893e96c7 0x2d9e378840314fd 0x1a6a5b4c4ef0d41))) (q (q (w 0x241a5b5c6a309ae 0x15f42e84b6d864a 0x1c426a847c96e3 0x5aa5b9c1390a5e) (w 0x16242e64b7580e2 0x2d265a4869e96f3 0x12125bdc5130a55 0x1c40b84b7d8a0a)) (q (w 0xb1a5c2c1371707 0x19fa163c6cf0de2 0x12c3f94b8785be 0xbf44134b8b8092) (w 0x2e4624885c0971b 0xd1a5c9c1d30a8d 0x1b4c1ac4b958646 0x16a404e4b9d8666))))) (q (q (q (q (w 0x99e3c08266813b 0x60628b818101bd 0x11ec01284b108b9 0x123c279876c9743) (w 0x2e8e47e83648edb 0xad44f18a0b15a5 0x2e9618b830d15a7 0x2e9e07b80ff0019)) (q (w 0x14bc29584750ec1 0x15cc04881a68ec3 0x1a14183869a9753 0x11da5d5c71907e2) (w 0x11ec24284db0096 0x129429e848c975b 0x107c2128944975f 0xbe017824e9763))) (q (q (w 0x184430a82df04c5 0x7cc0ef882e9767 0xad41f882a6976b 0x2ede2768b34854f) (w 0x2b025dcc5330b99 0x1d0c5d74bbb839a 0x1c341a3870b0032 0x4cc0544bbd868a)) (q (w 0x13c1bf8371009a 0x202e4058346977f 0x256a3d7c5130f5d 0x1b944ce495b8262) (w 0x2f061ed870c933b 0x1de40918b050471 0x2f0e3c8878d0e7e 0x1c3a377c5450ddd)))) (q (q (q (w 0x2f161ed83450582 0x48c1b280430a45 0x251e0a48946978f 0x21aa493c9270a41) (w 0x19c0b04bc98bd2 0x2f36033828e9797 0x11225c5cb8b02e1 0x17a43cf4bcf8402)) (q (w 0x2f4e3d387da97a3 0x1b3636683930db9 0x2f5633a857d0e59 0x1cbc5ebc6bd0a61) (w 0x1b942c3872497b3 0xe361c6893697b7 0x2ee25eec65f0e15 0x7840b04bdf8aae))) (q (q (w 0x2f8e0ec8b7897c3 0xa925b4c68716d1 0x1a043dc4be5847e 0x2f9e19c836a8f73) (w 0x25ca5f4c3850dbd 0xe545e74973877e 0x2fb63448aac97d7 0x15a25f7c4d50bc1)) (q (w 0x7c45dc4bf18936 0x1a9c4e24bf38b0e 0x249a5fac75d097e 0x41c361899714de) (w 0x161c299837106d6 0x1ee631d87b894df 0x1a425aac12f16a9 0x2fde34d86a309ae)))))) (q (q (q (q (q (w 0x2fe633484ff0d45 0x2fee10c850b0bbd 0x2a8a5fec3fd12cd 0x18ac54c4aa38c56) (w 0x21d6315887497ff 0x2ea2219c6cf0865 0x18ac5ae4ba98426 0x300e1ba8a8a9803)) (q (w 0x94216bc49b05ad 0x1b4424442518da2 0x2eae31f8baa8913 0x1fba567c62d159d) (w 0xb438047ef8da2 0x18c446c4c058902 0x8b449e4c078c5e 0x272e2f289ca9813))) (q (q (w 0x2d92581c0e91605 0x18ac4e54b658aea 0x3143c789ba9817 0xd241a282d90752) (w 0x96c1928365051a 0xa3415d8344981b 0x303612d8325181a 0xc9460680110691)) (q (w 0x542518452981b 0x18b4606828e981f 0x303611685e504b6 0x1f64608c7c508a5) (w 0x30562f386b09827 0xa3a60bc2350691 0x1a8a60cc25d00be 0x255260dc66b062e)))) (q (q (q (w 0x204a4aac6f30ade 0x12c438c4c1d8fd2 0x308628385e0983f 0x148a1c9c3930dc1) (w 0x2fa2611c50f021a 0x4640ae4be98ca6 0x19ac2008718984b 0x309e2d28bfa8803)) (q (w 0x2d6a131c03704c5 0x30a60b0815f018a 0x412615c10d0a41 0xd92005c00b000e) (w 0x8ea616c11d065a 0x1dd411d4c2f8572 0x1fc607f87f09863 0x30ce09780f702d9))) (q (q (w 0x30d62c7858911a1 0x30d443c85871105 0x30de2998520986b 0x30e641781e910ad) (w 0x30e40e981dd1059 0x2fbe5f785da9873 0x177261dc5750e35 0x1f6a61ec4ff0ae6)) (q (w 0x7b43d645438a86 0x11c025852e8f5b 0x291e2368a468fb7 0x30fe37585910e49) (w 0x165e0898597124d 0x164e08985930a41 0x2512620c7d308cd 0x1252621c5910b2a))))) (q (q (q (q (w 0x57a27ac50109ea 0x1732622c11303ae 0x1a8a623c5d10936 0x13aa624c2ef09ca) (w 0x1e944a287e305f6 0x1cfc3c2826485f7 0x1e9e3d387fa8f0b 0x18dc5e847e397e2)) (q (w 0x2334116888a97a3 0x313625186609897 0x313e16782c50d39 0x1d1e03487310e8d) (w 0x1dee11c873f0ef5 0x1a625f4c6c917d1 0x151a628c66909f6 0x14cc4e2454783d6))) (q (q (w 0x3156108844a98a7 0x315e1b286ad0c25 0x316628a81410a55 0xd2260fc4af183d) (w 0x2fb450b4c5b845a 0xa8c011829c97db 0x262635f898898bb 0xd7262fc0eb10bd)) (q (w 0xdfc1b64c6186f2 0x3196362813b18c7 0x1fd63d087f50acd 0xd141a380190ef5) (w 0x31a61c581a298cf 0x1aa437283471141 0x1cd44994c6b8e1a 0x31b61bb8a049267)))) (q (q (q (w 0x31be2c2857f0fb1 0xdc41b6826913a5 0x31c6169809893a7 0x119a639c6330c41) (w 0xdba63ac7d90f9e 0x3540b94c778276 0x7540af4c7982e2 0x31f612d829098f7)) (q (w 0xd2a63fc0e516b5 0x276c1b64c81845a 0x276c1b54c8386d6 0x2e8a4edc3331462) (w 0x1d0c6204c858232 0x321e37287089883 0x1cce1b9845f0e65 0x32261b286af1521))) (q (q (w 0xbe2fe802f0bf5 0x1ac2645c50f0d61 0x3ec0b447df8fbe 0x323e08e8520991b) (w 0x1f92648c12b02d9 0x269c0b547e586fe 0x4cc4854c938416 0x3256199836a9217)) (q (w 0x325e15f82c30be5 0x32661e083cd0f25 0x274264dc6b906d5 0x256264ec62d04b6) (w 0xdca4acc3270652 0x48c52c4c9f820e 0x1de43c64a5988c6 0x4ec1b84ca1846e)))))))) (q (q (q (q (q (q (q (w 0x329609a852e9947 0x19fa597c055165d 0x1b9438549fd93fa 0x32a62ac8a56994f) (w 0xd12655c2250695 0x3943d14cad845a 0xc4c3c64caf81da 0x32ce2c389e69963)) (q (w 0x276a65ac25317fd 0x1d0c3ee49db86ea 0x17d43d885f08fbb 0x1ec619383448be3) (w 0x32de2c586770e49 0xa4a65cc8750e7d 0x302a65dc22905ee 0x118c5514cbd9852))) (q (q (w 0xb7c3c94cbf84ba 0x1e3412c89f285bf 0x43408b87429983 0x1ba41e4870a9987) (w 0x331e1be844c998b 0x46401c80371911 0x9943c4877e9993 0x106420787909997)) (q (w 0x333e04b81aa999b 0x256a668c57515ed 0x94c30b495b80d6 0x3356285869e99a7) (w 0x13a266bc6a50c25 0x48c4f944e98abe 0x29661308a5899b3 0x336e16e82e10c25)))) (q (q (q (w 0x337620b84e71289 0x17f2513c33b144d 0x45c0ae4cdf8d9e 0x16b44a94ce180be) (w 0x3396089815a99c7 0x118c2914ce783ae 0x1ac2674ccc30e86 0x13243b245418a82)) (q (w 0x33b62ca851f19d7 0x2c2a677c5ad15ad 0x19743854cf18d02 0x33d62b9849499e7) (w 0xac0814cf78ada 0xa3a015cb7f173e 0xfdc1284b9f8086 0x8542ba85da99f3))) (q (q (w 0x1c6c371872499f7 0x33fe374870a99fb 0x21ea680c9531179 0xa42681c1fb042a) (w 0xd2a617c28f185e 0xf8a682c22d079e 0x2bae15d83e395d6 0x27e04f83f91569)) (q (w 0x341e1e682310695 0x11ea679c3d519e5 0x1a8a684c63d0a0a 0x25a2685c6630c8e) (w 0x33fa4b4c0fd06f2 0xdfc1b84cff878a 0x343e1fb844e9a1b 0x188a133c2670f19))))) (q (q (q (q (w 0x440574d1184f2 0x4400c8292815f 0x345631e81949a27 0x345e1018219105d) (w 0x343e1c5821b1a1d 0x346611383cd0695 0x181268dc6eb0919 0x28c02b4d1d844e)) (q (w 0xaee15d828c80af 0x347e31986811565 0x228a690c20f1275 0x5b2691c85b07fa) (w 0x191c2ff4d2586fe 0xf243d84d278cc6 0x103420b878c8f63 0x34ae1fe844a9a53))) (q (q (w 0x3482696c38b06a5 0x80c42b4d218aea 0x2e7e01c8b9e9a5f 0x148c01f8035051d) (w 0xf641a54b9f973e 0x4740694d31844e 0x96c3908c1481a7 0x1a046394c1586ca)) (q (w 0x96c30b4c738bd2 0x34d631985fa9a67 0x34de1c5821b0891 0x227a69ac5e91a69) (w 0x24ca44fc8a116c2 0xbbc1464933818a 0x50c1b84b61844a 0x34ee20887909a73)))) (q (q (q (w 0x331a69ec4ed0929 0xc6c5544cc78636 0x218c10488569553 0x9a45044d039a06) (w 0x350633385fc9a7f 0x4cc1b686bf0e55 0x35161fb84ce9a87 0x24c26a3c21b1315)) (q (w 0xfdc54b49318402 0x35263c78bb2952f 0xd126a5c3d10e1d 0xf343c84d4d8d52) (w 0x35343864d4f8782 0x354e2f285f49aa3 0x218a6aac6750e59 0x284a4b8c9711a5e))) (q (q (w 0xf344a24d2f8caa 0xc7432a82a29aaf 0x356e02d815e9ab3 0x2eea6aec40d1289) (w 0x8244394bbb8226 0x44c0e6815a9abf 0x1b4c1228c6c9ac3 0x358e35c8a7a98db)) (q (w 0x11dc26c84db0e4d 0x1a8c17289bc89b3 0x19a427d8c510e2a 0xb2c38c4d658da2) (w 0x35a60bc81c29acf 0x1a82198c0f90661 0xd126b5c5050caa 0x9926b6c3cd0462)))))) (q (q (q (q (q (w 0x9c41b5426585ba 0x357e6af88a69adf 0x193e122864f12dd 0x32095c12b1ad1) (w 0xd126b4c13d0286 0x13cc2ee4d718582 0x35d64fc82b49ae7 0xfa26bbc5830895)) (q (w 0x24e649c844d060a 0x35e6099820302d9 0x11f26bdc13d0019 0x24b26bec4f908ae) (w 0x40a496c2e10586 0x35fe06a8007026e 0x11fa6c0c2b71289 0x2146ac4d8388ee))) (q (q (w 0x361634286209ab3 0x35ca6c3c11902b5 0x1a2c34f4d738b56 0x362e33882b49b13) (w 0x363607e8a0b06a5 0x26da49cc2151271 0x11542ff4d8f8d1a 0x15242bc4d918cca)) (q (w 0x15ac2b884949b27 0x365e33a86249b2b 0x13aa6ccc1790019 0x29540064d9b83e6) (w 0x3676171827e94ab 0x2c7a326c64d14e5 0x197a539c36505ba 0x27cc694436186c2)))) (q (q (q (w 0x368627d86a29b3f 0x125249cc37d1271 0xfa42274da38b3e 0x118c23089b8889f) (w 0x369613089ba9373 0x23d26cbc45f1b2d 0x29161b58339148a 0xd1c1a483cd0471)) (q (w 0x102c20889ba9b4f 0x34ee2058d3a9b53 0x262a347c68f142d 0x361415a498b8402) (w 0xdcc36183391b57 0x36be009834a9b5b 0xea46d8c2bf07c5 0x133e1be84ce9b67))) (q (q (w 0x11224a7c94f068d 0x8ac68e4db583f6 0x36de11685f29a3b 0xff44884db98bca) (w 0x1ca426f89529b77 0x7bc4fd4dbd8de2 0x36fe0f78bca93f7 0x37061b589f51905)) (q (w 0x20026e1cd31101d 0x1b624b9c34b12e6 0x117423f4dc58c96 0x29ec15a4dc78092) (w 0x372e34186a09b93 0x37362258a7b0b05 0x5a2646c07d1919 0x9343004dcf80e2))))) (q (q (q (q (w 0x2dac24a4dd188b2 0x17ec379858308aa 0x2c9e3678b2696d7 0x29fc21986bb16d5) (w 0x1efa5b5c6630d9e 0x4cc54f4dd3825a 0x1bd450a4a9f8402 0x1a3c5564dd582f6)) (q (w 0xdcc13b8dc88d1f 0x2dae3238b6a9baf 0x370a685c5051a15 0x10cc2c14dd985aa) (w 0x1bcc34184949bb7 0xb1460f8a7f0d36 0x17f401785fb0596 0x22e436786630bd2))) (q (q (w 0xa04318862f116e 0x11544e44c1f8c52 0x372e2778dca9393 0x377627d86690d45) (w 0x2b6251fc30d147d 0xb8c34d4ad98d06 0x378639e83f09bbf 0x377a5aec62d16b9)) (q (w 0x15bc38d4ddf85d2 0x94c6cb4de38de6 0x1c942078a569b2f 0x1bd40c582b49bcb) (w 0x18cc4e64de78d76 0x37a6099899e939b 0x1742278c4f10171 0x1bd46c54deb89ce)))) (q (q (q (w 0x37b668e83449b17 0x23ea6f7c05f02bd 0x1f846ca85db14c6 0x37ce10785e09be3) (w 0xfc438b8d8b0e31 0x19c46b387389b17 0x359e2ba8d8a8e73 0x15dc27e80910975)) (q (w 0x176a6fac66f08aa 0x89c1a24da39b46 0x283e07d8a0e9bef 0xef406e85530a31) (w 0x31c206ec339139e 0x191c6c845198972 0x12ce31e84b28aa7 0x272a31ac6cb0c69))) (q (q (w 0x81c67749cb8c5a 0x2b5e10c8ad698e3 0x3712677c3891a89 0x1b4c6e84d458d96) (w 0x2b6631e8ad89b23 0x2f8a253c2bd094d 0x14342c94be38a6a 0x309629b8c248b27)) (q (w 0x32ca63ec62f18f9 0xcb40694cb38a6a 0x193e1c4864e81a7 0x262a530c21514c1) (w 0x1b3c6c5498b872a 0x359e3678d669b17 0x2c4a6e2c53719cd 0x18b44e84b139a16))))))) (q (q (q (q (q (q (w 0x37e63168db89ba3 0x252636884031291 0x374a069c50f01a5 0xe545544dd386fe) (w 0x37ee29b8bba9553 0x9426fec6c91635 0x255a6ffc4030aea 0x255e38b87190dea)) (q (w 0x1a2c3504e0187e2 0x2eb434c4e0389de 0x38165ae84510cb2 0xdca492c3811249) (w 0x191c4904e078d7e 0x2a3e5478d749243 0xef2495caff1255 0x78c0ad4aff8306))) (q (q (w 0x382e0be81c29c13 0x9ea706c22b0691 0x18f42598dcb05c6 0x38461bf84b69c1f) (w 0x29926d1cbef1b45 0x29966d18d950b52 0x368e0038e0f0929 0x1cb2709c675159d)) (q (w 0x191c6b285790a92 0x26f43448b67167e 0x13c25b3c6f114fe 0x19d469944f1814e) (w 0x38560fe85dc9acb 0x301c447862b1121 0x26f434486989c2f 0x1bc45b38a7f0a0a)))) (q (q (q (w 0x16842ed4b678cc6 0x386e361836c9c33 0x17a44e682cb005d 0x188c36183729c3b) (w 0x2714290845f020e 0x2ba415a4e1f8b0e 0x1c5a574c6d1137a 0x1252710c6bb0d6a)) (q (w 0x32044444e238ade 0x25ce11689729c4b 0x56a713c3290691 0x8d44054e29821a) (w 0x1482683cd070696 0x2c6c4634e2b822e 0x387449f4e2d8ed6 0x15a717c6330cc6))) (q (q (w 0x9e4238814300da 0x15f42c3889e80af 0x15f42c38d00913f 0x2ab434286a09a03) (w 0x34aa718c2f3063e 0x24744654d2b863e 0x38d639f8ccc9c67 0xa241a54e379c66)) (q (w 0x43471b4e39887a 0x5840ad8d1900ca 0x1efa71bc53319c2 0x20c408385091836) (w 0x14cc31e8dbf02b6 0xe9444488a51c6e 0x306e71686d7086e 0x34062998d010b99))))) (q (q (q (q (w 0x210c71bc63d1c61 0x161c2728953123e 0x36fc2e685d30afa 0x14cc5f186070dfe) (w 0x18dc39c4be39a02 0x25cc45b87bf0bd2 0xe9460f815b020e 0x38da39cc6d7112e)) (q (w 0x247c48e88430a12 0x20da45bc6070dfe 0x21dc48fc63d1c62 0x22dc2c385d109ca) (w 0x339245bc5331b7e 0x22dc39c4c1f8a66 0x306c2998be30aae 0x1ce64448e2d183e))) (q (q (w 0xefc6918dd91559 0x36fc6708833157e 0x228c44388950742 0x306c60f873910e6) (w 0x1ce671685330dae 0x20ce41b8d2b10bd 0x3804443c30b0895 0x20cc599489587fa)) (q (w 0x1ce40f281ef0396 0x228e51183468e73 0x212a45bc4c91881 0x106446547398e72) (w 0x1cfc71c8ce31a9e 0x19446088b310ee 0x58408b810d0226 0x38b439c88890a6e)))) (q (q (q (w 0x20c41038df0957f 0x2274438816100ce 0x1ce40898abf110a 0x14dc0ad8e2d0a6e) (w 0x18c440048319c5a 0x1c644618659110b 0xabc2ba84051b16 0x22cc0f187bf10be)) (q (w 0x2afe36b83a51182 0x38b408388310e72 0x6fc05c4b339132 0x15d400685db011a) (w 0x21dc42f8143027a 0x339c0f18507157e 0x1ce446088b3106e 0x19c02c88310396))) (q (q (w 0x38b429b8b3302ba 0x20c653c83f0837f 0x23f429184c71881 0x226255fc6af0652) (w 0x6fe4528889037e 0x16ac599c0a7038d 0x21dc283891e97c7 0x56c0338113106e)) (q (w 0x247e29b888902c2 0x1254280c5010bc1 0x2f8c6ca85db0b42 0x230c3678e2e9837) (w 0x15d46688659110a 0x306c41b81e110be 0x2264083811310ee 0x17f260dc1cb1112)))))) (q (q (q (q (q (w 0x1b3c2f486371212 0x8941168c1f9186 0x5740328abf0692 0x2304670891f1836) (w 0x14dc37f88991112 0x135405f491f8c0e 0x247a55fc0a7038e 0x212c0df8e2d0e72)) (q (w 0x6fc5f488c6837f 0x247e33a89268e73 0x1ce445686430db1 0xdc2321c76b037e) (w 0x355a39cc27106fa 0x14341a3875d0832 0x103c62386af0d4e 0x2ee2456c5871c3e))) (q (q (w 0xdcc2be8323129e 0x22b446586f112a6 0x22cc0f8815b020e 0x22b629b88991182) (w 0x1e624a7cc9f1c11 0x1e6621e816105de 0x1e62456c2711159 0x2e544a747999956)) (q (w 0x23d4399494f879e 0x1a9c39286750c4a 0x190a399c5871c3e 0x56a456c1bf115a) (w 0x230445981f1193e 0x190c29b88ad0d72 0x217a456c1bf04e2 0x381c38b48f58aea)))) (q (q (q (w 0x1e641df88f504e2 0x9c44a7815b020e 0x386424a47998a6e 0x306e47a893a97d3) (w 0x1e640e58271129e 0x190c45988990a6e 0x2fa23ccc8ad037e 0x7f46ca8bab0cd2)) (q (w 0x253c43b885f1757 0x207445984db19ce 0x1e6435a89430c42 0x9c43218537115a) (w 0x19140df4799837e 0xf0c1e98790903b 0x1e6640e87988787 0x20761e383d90f21))) (q (q (w 0x22b61a582311015 0x72c0ad81070e71 0x6fc3cc8537198e 0x542fa41bf8c86) (w 0x212c0df88a48c87 0x9c431f8732837f 0x1ce619383468e67 0x19d431386c306d5)) (q (w 0x189e292892708be 0x339c44e8ce310e1 0x1e6629b8119158a 0x332a4a7c50f0f09) (w 0xb7466482bf0752 0x24f41b28c25104a 0x327e29b8119064a 0x2e8c655cd97124d))))) (q (q (q (q (w 0x227444f8cc99966 0x109c0e588711be2 0x14dc08c860702b6 0xa0464f889890e3) (w 0x327a44ec1bf0c0e 0x464192893d018e 0x1e6420a88a0818f 0x31c31e88708f33)) (q (w 0x1122438c607184a 0x225c43888a10d1e 0x56c0e580c70f32 0x14dc44e83a1184a) (w 0x4641af86070dae 0x10944a740c7837e 0x6fe08c8ba30a42 0xf341a582b90879))) (q (q (w 0x161c08c8cc88f33 0x2c6c06388c690e3 0x31e42580c70ed6 0x48c1b28043132d) (w 0x227613b8e00912f 0x21dc0fe8d731755 0x2624418489f8836 0x35cc5f4866912ce)) (q (w 0x21dc0fe889f074a 0x22cc42f88f50836 0x31c07588a51182 0x227644e8a6e9063) (w 0xfc438c866b1b91 0x227435986b914f2 0x17342ab8733074a 0x217c20d81f110ee)))) (q (q (q (w 0x161c45288c71166 0x31c07588310a6a 0x12e45f784948e67 0x33ec0d481ab0aa2) (w 0xff447a821519a2 0x36d4527483190be 0x2276138837d0c4e 0x1c946298b9f116d)) (q (w 0x18c42f986a50d56 0x1bfc32c8909045a 0x7bc419489f8b0e 0x2bdc2ab85cd0396) (w 0x161c44e8889113e 0x217c1fe88311182 0x3843038537114a 0x31c07280ed01d6))) (q (q (w 0x2a72399c8c70e66 0x45c6f74831820e 0x1cce39988989067 0x23d42ed489d93d6) (w 0x14940e5857d1182 0xdc021815f1966 0xd9429b82810f0a 0x227e21283250232)) (q (w 0x228611682271785 0xefc1fe834510b2 0x18f443848b7864a 0x107c45b84491a06) (w 0x227c1d08427084a 0x1ccc1af86070a6e 0x31c07280ed01d6 0x1492063c8c7113a)))))))))) (q (q (q (q (q (w 0x4645d181bf0086 0x37f40638898837f 0x10f42078176818f 0x227619288a08e67) (w 0x38ca44fcde112cd 0xb743c240c7818e 0x22de2dd89b69143 0x253e24784910b7d)) (q (w 0x1644537c50d0a41 0x1cc43ad80f09757 0x2fa62878c8e9787 0x2f0c499850f0a41) (w 0x2fbe2b089449267 0x1cfa063c0c71095 0x28c05c4c8f81ce 0x12a426b84948173))) (q (q (w 0x305416e87928953 0x143c08e8c2d17d2 0xafc1928c091a3a 0x2c1226bc93d104a) (w 0xc9426b81238246 0x33e3c980ce89af 0x1cfa582c2fd1a25 0x207640e80e701de)) (q (w 0x307a4e6c6cf1399 0x1bfc49e8c09044a 0x307e1928cac982b 0x2d6a664c0ef182d) (w 0x2c7a672c34b0652 0x8c43d14b1f87b2 0x340612d836499f7 0x2d242df4d03864a)))) (q (q (q (w 0x348e1168c009693 0x34ae1ca80871335 0x355e18d8395088d 0x38726c5c1191585) (w 0x36d63318d978c66 0x71a6ecc1191a05 0x29455f81c10b7a 0xc6c1c484468b7b)) (q (w 0x37be08c89fa957f 0x24da45bc687116d 0x137c34f4df18702 0x2ab42c18d889c33) (w 0x167c0aa43eb87d6 0x387629b8d609b13 0x32224abcaad12ad 0xe0436e4e1f8232))) (q (q (w 0x38be10d8e109c5b 0x2ba26c7c5a91b1d 0x1a146ca84018802 0x13cc1f54ae98d06) (w 0x351e1ca8d469c63 0x125271bc57d0a49 0x2bac6894e398cd2 0xbe433f4aeb9786)) (q (w 0x2de271dc819159e 0xa0c5ff4e3d83be 0x18f40c5428396ba 0x39061e987ac9c7f) (w 0x372a65dc0651975 0x107c6f64dcb8c7a 0x37b6192812317d2 0x1aec1fd83f7005d))))) (q (q (q (q (w 0x390e3318b3f127e 0xad2722c2ef017d 0xdfc54f4e47861a 0x39265f48bc2953f) (w 0xdaa725c13306e1 0x96c62b4e4d84f2 0x3946083836c9c9f 0x1e9c2b44e538646)) (q (w 0x32b467288048ad3 0x19466147a7845a 0x2b360328acc9987 0x172a672c065143d) (w 0x10f26cdcbb91b36 0x19f21e9c3d305ee 0x1a9c72ac72505c2 0x14840208c749caf))) (q (q (w 0x156c5dc4c758a3e 0xc342de4e598afe 0x16f608e8cd8861b 0x1e22624cc490879) (w 0x4645604cd98816 0x3b407287429cb7 0x287c11a86429cbb 0x397e50f873e8c87)) (q (w 0x18265d186090a49 0xd2c19481170ef5 0x3ac1a3815b0f32 0x36bc0b0477b879e) (w 0xf3c075877b1b5f 0x3986714873e8ef7 0x10f420781771606 0x93a731c53703c6)))) (q (q (q (w 0x2c0c1e140298052 0x399e0a183729ccb 0x38a26c3c5371b0d 0x118c2924e6981ca) (w 0x143c6154e6b822e 0x14dc0f1877a9857 0x28ec39185248ef7 0x399a736c5370232)) (q (w 0xddc64a427984f2 0x3145e14c9584e2 0x316c40e8cac9ccf 0x39c65a583009cdf) (w 0x39ce0f581f31059 0x14a273ac13b1245 0x278430f4e778b4a 0x1aec37b86f90316))) (w 0x1be634087e70e52 0x4f0c6831565 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(5,98966516703367),(11,8412530502476195242009),(18,127557309087877),(19,66800826099900788803485832),(20,810742502202318989),(21,76471679358095995268432018),(23,604186074354943536044875022504),(29,3246874677494522519559),(39,113260906021007),(43,1040432129908023431),(59,70124486732194071404748933),(68,1022374296796299300),(77,1035950524204638342),(78,140204712927439),(79,1148539963723473053),(80,7637744768021773295756),(86,113260906135695),(87,468396903785209861),(88,4021840617514677665836),(89,563000535318634528),(91,968374537145335967),(92,62870046294216368882516103),(99,1139537711398584407),(102,247725469846462489),(103,4095636594410358423596),(105,391843405895991315),(107,5903674258401180934286),(110,75566866754953469828227255),(145,391843407506776071),(149,8191075032089131950227),(162,122060220391559),(170,140204511650014),(171,38386715538020300755419180),(187,1819489987478298665),(192,8080475631340185878675),(195,981886983952621719),(197,1044962122311065775),(199,1148539963723669685),(200,1783461190257983532),(201,16443154556),(202,1148545463832068262),(203,140203706310878),(204,9408911461862038290630),(205,671084725137514518),(209,828761847977156741),(216,140203236507863),(217,3837377657284981891077),(223,2576118587844780141161545656901636),(296,76472970796818191319736488),(305,10846928735012546469897),(306,1324114368224616454),(307,30829748465705265861550086),(316,1040432131183206535),(321,36574064813484140019458089),(323,118211594346631),(339,76473561164703735578198173),(341,140203706032305),(342,220455974060076),(344,73752887558569537844977832),(349,3837197511650619736100),(355,140204712960220),(356,9335151500565008490670),(358,108312969494662),(363,563017030409265229),(365,468430992873758767),(367,1842033274382549031),(373,9408839372927153725590),(377,106115489849489),(380,463926292258414633),(381,222853690697250030531020988462),(385,140203236368577),(388,1837515932202229766),(390,5152286701149112568517577445351560),(393,1787959290313760772),(408,99516339626118),(423,1044962121573073032),(425,846777897163456660),(426,752191854459879465),(430,101167352160406),(432,4021840609816753848364),(454,16711688373),(457,136904768397465),(470,4648840745043095814174),(471,1071986469256954001),(476,1099002567986733211),(481,1819489987679600669),(489,292758717542432797),(496,127008023117960),(497,37479061866046405432672284),(498,14631444686),(500,106115557081245),(501,9335115465172194959549),(504,139100905914525),(512,139102986346670),(515,9298023808193998979227),(534,1786065),(535,75869098218849482701185192),(537,139103590383803),(538,139648580722783),(551,7121271971552024592541),(580,1139548157161939118),(582,224306412503116),(591,1783495277937418316),(595,4575283464424686755886),(596,131406270963909),(601,15503843494),(603,139101174431904),(610,122609975935006),(613,314470018906910242585411444806),(614,31435871780665638412476448),(615,106115490046121),(616,628931877380093160382171701288),(617,8302025743298712887456),(619,314463369556512819510197428244),(620,9408965503956914069638),(628,4612122915974922108945),(632,7637672709877039988872),(634,123709689569425),(640,1013430876196044945),(648,1004422578101125279),(652,130302598054029),(672,441403896880578610),(673,1801492083522560018),(675,4612122919274195460125),(677,9003029042996780351666),(681,15369609380),(692,4575211414528572620828),(705,12953534641),(710,9261364504478491115668),(713,409875950441062425),(715,4685968439065587212313),(717,70126220933327874010955926),(734,1787976884513071108),(739,37782953708079925550268453),(743,941305654743367712),(755,224307217989731),(759,119861197504711),(760,722988418740655753939327975428),(763,7674633752568625479820),(767,1062977070777794724),(770,38385534842799196574105604),(772,31738103217549949327040534),(780,1044949476517675141),(781,1121523314164293729),(782,127557107327109),(787,4685692235692474026283569867579414),(794,16711999717),(801,257522057164262550919165714437),(806,136904567095465),(807,1031430429688012936),(811,16711614633),(839,1148557008704118973),(870,16711590041),(877,136904768413877),(886,127008492937366),(887,15053110685878018891834),(892,1148545463832027319),(896,1044960471164190852),(898,70126220951332925597876358),(908,139104060407996),(910,436896997308620825),(920,213856219611140),(921,14905541204448148529184),(922,216055242866692),(923,1044960471835836614),(924,32989308690452),(925,213858904293420),(926,17114833071),(927,222652312633348),(928,3318039),(929,224851335888900),(930,7748447747163028619411),(931,1475820599486753849348),(932,3252489),(933,3318025),(934,9187519004480523124904),(935,16712106168),(936,3285261),(937,9002857885867424759941),(938,17114652894),(939,2040052),(940,1148541614467235975),(942,4686022487208985485344),(943,122060220588167),(944,1040453574142902404),(945,3186967),(946,69827377872990),(947,968375087236817055),(949,16980549752),(950,9408974512256620175567),(951,66498484090639526938181777),(952,3318043),(953,3350817),(955,3219749),(956,3252517),(957,299611715862578624195939508249),(958,17114808495),(960,3252519),(961,7674633752569565028492),(962,30829305680793252013326340),(963,1468220762757849127),(964,216057927548972),(965,14646976032994075500562),(966,217707194990636),(967,468430992672219143),(968,222105241501740),(969,224854020571180),(972,292763115857379348),(973,3285297),(974,463901001544548359),(975,1071984270166999255),(976,213861052039244),(977,2089231806845254059076751080964100),(978,216060075294796),(979,31435797894589808457883654),(980,468430992672694351),(981,7674638256168252850309),(982,292766964148019217),(983,140202431144134),(984,68723436593188),(985,631416520030687001537407320102),(987,68725651431484),(988,140204444541154),(990,3350847),(991,1040432681274671254),(993,563017030878896181),(994,3252549),(995,1747456585514975276),(996,3318085),(999,3252551),(1000,3318087),(1002,222657145061452),(1003,1787978535861379090),(1004,217709342736460),(1005,122060220211335),(1006,3320801288466613714948),(1007,14647264289761727758386),(1008,123708950970527),(1009,37480131907819716311875612),(1010,7932969247039242313876),(1011,140203236270257),(1012,3318097),(1013,1044961021591658672),(1014,999917328870596761),(1015,1148557006153908405),(1016,6789217058628868120709),(1017,7932991765588678590617),(1018,3542193746400837730332),(1019,3318109),(1020,16711983288),(1022,6789122482486937452679),(1024,3984965149811403989012),(1026,3837377668281373466665),(1027,127008693756039),(1028,1134992872366907445),(1029,18135842856281024290144260),(1031,18135842856281025699545094),(1035,125909181988997),(1038,2250741493063529701382),(1041,1071984270032773325),(1042,32989040254996),(1043,292763116058705949),(1044,2109620692289712716710386317246500),(1048,101167350997015),(1049,3247018792682598375431),(1050,222656205463556),(1056,828750302635262087),(1077,140203236540631),(1080,574473998380409084658464514073),(1082,544992186538844167),(1090,4464598510126361813012),(1091,106115489980576),(1098,9335151500565343895709),(1099,36573585135079029607907335),(1102,1764713253186938012756388855562244),(1103,140204712763549),(1104,3763315956463528099844),(1105,6789226060324322844692),(1110,30527590793274302167826436),(1115,140204712779935),(1117,62870636653085369849487496),(1138,123159664599129),(1139,689131017068421254),(1140,6936804533563372576901),(1141,10268852361),(1142,140202162667727),(1143,3837386676579804168214),(1144,9003056068993060610221),(1145,131401304367238),(1146,139103322218524),(1147,4462669916623847844076646281920645),(1148,1013432525530955935),(1149,123710025072799),(1150,423386749323337750),(1151,1148536116573626521),(1152,69827377725500),(1153,87421443301508),(1154,123709488226454),(1155,270245118056046617),(1156,15905816676),(1157,8301863596116719902856),(1158,7121271962204766388360),(1159,495453140528439366),(1160,1148557009576755388),(1161,9187550532977523703905),(1162,15101313244),(1163,1148557007965921461),(1164,4464548966684452061216),(1165,17114808551),(1166,17114833127),(1167,8818115676068794523670),(1168,1139544861513105604),(1169,127008023134358),(1170,139104932602039),(1171,4685968442364189663254),(1172,118210855846020),(1173,9408979025752925774012),(1174,33551713172777943429447708),(1175,140202162249863),(1176,869283249036443676),(1177,15620214017935771294768764050401705988),(1178,5866771765253798805646),(1179,2039992),(1180,1013416031312748701),(1181,15101296800),(1182,30240126828564),(1183,139103590645948),(1184,139102986403940),(1185,16980549684),(1186,3320765255823988736044),(1187,7932928714643804070023),(1188,1139511872942481555),(1189,1139548159443738805),(1190,869295894964723865),(1191,1008928926440464542),(1192,134704604430486),(1193,17114833118),(1194,139102919237789),(1195,1139544860908855470),(1196,31131795439656287464644612),(1197,5866771764703707406471),(1198,86321931657268),(1199,84122639171612),(1200,127557107761288),(1201,123614657439076978249580550),(1202,139102986543292),(1203,139101979771037),(1204,1139511323186667673),(1205,828762948495548566),(1206,88520954478656),(1207,8560158546095726952584),(1208,725163659088871452),(1209,76472675126447617643716628),(1210,1013428127349784711),(1211,1013428126947205270),(1212,1139541563179573456),(1213,3579064714900986667039),(1214,1139534415682732237),(1215,1148541613997547673),(1216,1139548159779184797),(1217,1144045712428294318),(1218,1071984268623323333),(1219,1013424278723928224),(1220,139104060407987),(1221,106114214781081),(1222,869294244422164616),(1223,118207768879236),(1224,84122774044702),(1225,824242854582861956),(1226,100615582834820),(1227,4464548966684451979286),(1228,8560158546095726968968),(1229,869295894495019144),(1230,572025878662783005),(1231,716156463458975889),(1232,828750302635278481),(1233,136901613223960),(1234,707149264137011332),(1235,86321931657350),(1236,828746453202690069),(1237,828750302903738501),(1238,6789226065828391362711),(1239,79169199677481),(1240,9003029041896664555698),(1241,127557107744904),(1242,4095636601008770613294),(1243,140204713033950),(1244,31133160660864922755940356),(1245,2140029502323630850052),(1246,139100905971886),(1247,3579091737048506802245),(1248,32989040255012),(1249,554002134774620196),(1250,4685909892270431813702),(1251,1139531116677685405),(1252,9335151507164830122189),(1253,463926291520200745),(1254,1139540463600836772),(1255,9224471039422762541239),(1256,3837377660034230853670),(1257,828762948294221974),(1258,9334881264245931221125),(1259,8781695134059420057773),(1260,130857454665901),(1261,8486371569251938320552),(1262,30240126844950),(1263,9298230997419579539660),(1264,1044962122512588998),(1265,140204578291884),(1266,562985691106377760),(1267,3468384250458058186777),(1268,1013431975908450337),(1269,12885942327),(1270,12886392959),(1271,8302025743298779676831),(1272,869295894964723869),(1273,218254266122244),(1274,869298094524981415),(1275,9298230997419579277484),(1276,8191196629828961018006),(1277,3579064689608527888401),(1278,4649079449018291306540),(1279,563017029805252677),(1280,828762948428464278),(1281,824242854582960260),(1282,9002857885867559002276),(1283,1035925232349929606),(1284,106115557138606),(1285,103915996954781),(1286,9002839869819446468756),(1287,66497856775238581711151237),(1288,140203706245279),(1289,129757943177392),(1290,1126003273486491802),(1291,17114833134),(1292,1139534413736378513),(1293,68725651243059),(1294,3247018808627060588566),(1295,3246865665346995552261),(1296,563000534983155732),(1297,101167351906355),(1298,4612122917624928198688),(1299,63475357754257671850197139),(1300,123709823836367),(1301,15101313184),(1302,562985690770677785),(1303,140203706269883),(1304,106115154485398),(1305,292766963879641105),(1306,553994437119369286),(1307,123709958095055),(1308,130857454641328),(1309,33249297426088779860983830),(1310,702645114888167556),(1311,7674633752569565028488),(1312,66497856833787026402869393),(1313,16712114228),(1314,77077581330115492394139814),(1315,127008694296791),(1316,118210789040275),(1317,968374535333134468),(1318,140204511600855),(1319,86867257270295),(1320,140204511600799),(1321,1918587496001439842308),(1322,7342632904285098229892),(1323,38387490413869084560539692),(1324,3837386686477556441095),(1325,73751264213560904599675013),(1326,106115221545120),(1327,869295895031840925),(1328,123708011643037),(1329,139103322087584),(1330,1148557008301555872),(1331,1013428127618302111),(1332,123709488226464),(1333,1013424279126278301),(1334,1013430327111319709),(1335,423388398658183190),(1336,828750302635278469),(1337,311980234963780165804189007894),(1338,16711999672),(1339,8781442908838572581009),(1340,1040432681274720431),(1341,9224218816401005338781),(1342,846777897163235461),(1343,139105000005820),(1344,17114710243),(1345,1022420481855627428),(1346,1022418282630906004),(1347,130857253478576),(1348,1148541614467629206),(1349,106115221594272),(1350,8523224525002509566087),(1351,67101729389236637372956817),(1352,3247018815225137127449),(1353,17114808431),(1354,1076461478293684399),(1355,1139516820744904864),(1356,495453140528439334),(1357,1148541614467727510),(1358,101167351906343),(1359,869295345141801113),(1360,8301827554674377588872),(1361,544992186539229222),(1362,3579082729849251667993),(1363,127008693616775),(1364,1013416030373142681),(1365,1099005867797004493),(1366,139101174472878),(1367,1135011022027219100),(1368,17114710195),(1370,17114579116),(1371,100617461948569),(1372,869298094524965024),(1373,9335115476717939490980),(1374,1139516820946329760),(1375,106115490029737),(1376,3246865665347264126998),(1377,3579064696205866115094),(1378,3579064702802667421716),(1379,10604240951),(1380,17114579119),(1381,138003139313814),(1382,3246811622151735681029),(1383,495452590638030889),(1384,3579082731499056005151),(1385,9408654724793481027741),(1386,4685909893919765954589),(1387,1013431976714248337),(1388,15503999183),(1389,140204510666847),(1390,968373436358566035),(1391,25993897505195122300600324),(1392,968375087236792479),(1393,968380035039142047),(1394,1148545463832297679),(1395,140204712845471),(1396,1139542112868245685),(1397,1382787770408599082056113748656015446624059398),(1398,37478951172067865758367772),(1399,8191075032088662122631),(1400,614076294640315697284754096276),(1401,17114603727),(1402,7121271962204766388372),(1403,1139540462862344349),(1404,828755250437603476),(1405,1044962122244219013),(1406,3837386691973973729321),(1407,9224358428539813773471),(1408,1004420928229703839),(1409,1823973793681547270),(1410,3837215523848763613189),(1411,552184128157874140629813043340),(1412,7674638256169058181253),(1413,140203706294431),(1414,7674638256169192398983),(1415,7121289989799294664864),(1416,17114456223),(1417,1139538264174674096),(1418,14646962519995230396420),(1419,968383331761438748),(1420,9187325324955051303060),(1421,16712106215),(1422,4648867768839883292702),(1423,38083524775850971240841245),(1424,1076417492459208774),(1425,8302034753246813757597),(1426,16980582632),(1427,1139538264443338916),(1428,968387732626989206),(1429,68725651243067),(1430,68725651234845),(1431,118211594215559),(1432,118209782145156),(1433,8191286701821508370577),(1434,123709689569486),(1435,292763116192899092),(1436,1044953324808372359),(1437,869298093987979421),(1438,3579091739248066551833),(1439,139105000005852),(1440,4575283472122610548780),(1441,123709487833223),(1442,1148541614803312848),(1443,125909182128261),(1444,5172603779724764302148122281640094),(1445,167679415926828),(1446,2361444477154332344336),(1447,1071984270166909094),(1448,405368501919383568),(1449,468429892825489444),(1450,127008022667411),(1451,62871706577752443885592712),(1452,342311506039324676),(1453,342311506240749574),(1454,486445391383175204),(1455,9002880406064719110292),(1456,797227850733527078),(1457,7563957791726800871560),(1458,1139536614907093149),(1459,1148557008771522741),(1460,140203303493808),(1461,139103590424764),(1462,270246217769000985),(1463,1992482575181888716818),(1464,1004356049123803168),(1465,7933032305682778628231),(1466,720660063086346375),(1467,468430990793400358),(1468,3579082729849721454623),(1469,122060489285782),(1470,127558449922184),(1471,1139516820879220884),(1472,140204511518879),(1473,828750302635278471),(1474,828762947488784519),(1475,1648386740299874343),(1476,68725651284027),(1477,64986552030352146263359623),(1478,2398315442904628437009),(1479,178126320082948),(1480,9371954918370355814558),(1481,4612122919274195181597),(1482,98410317651988),(1483,1148545463832150192),(1484,486445941273698372),(1485,1148557009039663285),(1486,8449437548707872800916),(1487,31435318328795581733175303),(1488,1067480670338154694),(1489,3468384250457051414550),(1490,9408654726441876037777),(1491,99516071190662),(1492,8301958157414907936913),(1493,572007186361409558),(1494,8818588628804915822788),(1495,1837528577726980174),(1496,4685878361574743662636),(1497,727940178971584252433408524294),(1498,711647912471830561),(1499,15101280465),(1500,4464548966684787662880),(1501,3247018799279601066009),(1502,2535603286540910613948541442342918),(1503,7600927853712000549007),(1504,563017029805056045),(1505,1033125766064871882756),(1506,563000534513369133),(1507,3247018815224130453511),(1508,140203236565207),(1509,3246811622151467204625),(1510,3837107435809445978129),(1511,869298094524850329),(1512,130857387729111),(1513,3320801288470640820242),(1514,17113669727),(1515,1130525566690705558),(1516,9408911456363406213270),(1517,572025879535558743),(1518,110016861820443817507520556),(1519,8154005869467156537376),(1520,3246757575107312492552),(1521,8301967166263765680273),(1522,70124486732196270763475077),(1523,102816686727334),(1524,423386749323370515),(1525,869298093518217369),(1526,140204712665277),(1527,240188478467435059386320781341),(1528,12839492372788973019164),(1529,38387859321730061237231641),(1530,38386973837479377350811680),(1531,9372008966515296960686),(1532,1139538264174731440),(1533,123709957546129),(1534,139101979811997),(1535,544996034964398118),(1536,544994935452770340),(1537,106115154485408),(1538,1044960471164297352),(1539,1035953266741813289),(1540,454893802491289620),(1541,4464575992129231691817),(1542,463926290647785513),(1543,178128199131145),(1544,218258158952452),(1545,405366852517666820),(1546,9335092863051082571796),(1547,454892702778163205),(1548,3837386660635610390535),(1549,139103321718812),(1550,2990417),(1551,454896551404675113),(1552,123709823385745),(1553,396364600662237203),(1554,4464503909243540373512),(1555,1148541614467260561),(1556,26599172247387013847777286),(1557,423386749323124755),(1558,47832447107091),(1559,722988418703555085364703068164),(1560,14315123789751604518916),(1561,7932928713543084351635),(1562,1144031963700273247),(1563,4464548966684452077590),(1564,711654512695975969),(1565,76473782561670216627486877),(1566,1013431975707672733),(1567,69826371084375),(1568,3763487110841554223108),(1569,38386900045993434027507756),(1570,3247018805876670799880),(1571,436900846807654432),(1572,8707908082439041810464),(1573,8412679160296561352741),(1574,1639378441399214124),(1575,1071984268623061157),(1576,139104194724045),(1577,4686017983609291030598),(1578,869298093987963025),(1579,4058752127205888016406),(1580,122060220588179),(1581,454892702778335252),(1582,8560118009301034123397),(1583,85765463941141),(1584,100617461899414),(1585,869295345343078550),(1586,968389931314897049),(1587,247606143699950350403966746630),(1588,869294244623491205),(1589,9371756706103030153236),(1590,1031427681043259561),(1591,1783478785128718412),(1592,1148541614802854033),(1593,140203236565158),(1594,252568181091788817734214205516),(1595,7932928714643804045465),(1596,828750302635253896),(1597,3246766582306701451272),(1598,4464575966839121977352),(1599,2804215876716876439558),(1600,454896551270359060),(1601,8486331036855090659496),(1602,3468384250457051414553),(1603,69827377856604),(1604,26599578080272880341557270),(1605,549493036447842323),(1606,6789122481387425939589),(1607,14942101406429315383300),(1608,6789122482486937550995),(1609,5792966772360890876038),(1610,127005875413161),(1611,468429893160902701),(1612,1842007985816510510),(1613,134702523932838),(1614,3800484172986658979881),(1615,299612320325443395514253123604),(1616,17531343052985563626119172),(1617,968375087236694169),(1618,999917328065093785),(1619,69827377856572),(1620,2576175538225075449395465706487852),(1621,4706090994732200541057700115832854),(1622,454896551270432809),(1623,2089231806845364757556692634509333),(1624,17531453733450004876681220),(1625,4685909891719534927897),(1626,752167665607172197),(1627,572024229798355023),(1628,122408203811973330150506500),(1629,31435797845041965414162437),(1630,164713781448921217495415998474877667442694),(1631,4464575992130506661895),(1632,143617668984422448746939432964),(1633,15089828488003660734473),(1634,68726724976693),(1635,106115154387104),(1636,454892702778236933),(1637,30829748429675369062522886),(1638,222109872169004),(1639,4462635249165255850931743397904516),(1640,1139540463197888669),(1641,752161617890566214),(1642,1071986468787191953),(1643,554003234286264358),(1644,1769950391375872044),(1645,57181517660207),(1646,1967616585244835444633674426081297),(1647,9335115478367811158180),(1648,3247018792682128572423),(1649,140204712927391),(1650,3246865670295267778565),(1651,3247018805876670799892),(1652,1012666085222314956790849224708),(1653,572025878461669447),(1654,4686035993059998187599),(1655,139101174407337),(1656,140203236532383),(1657,563017030409134125),(1658,1013431426824650909),(1659,123709890871453),(1660,76472970796820940098805928),(1661,140213117851389377946036016732337042767876),(1662,626471413061253009550160543838),(1663,68726725025851),(1664,463901001544704022),(1665,463901001746030614),(1666,3726535066004918345748),(1667,30527775292244086690578438),(1668,127008694124740),(1669,139103590686896),(1670,869295344537772182),(1671,9335065917328211706009),(1672,8560329705973257527431),(1673,468400752277233669),(1674,140203236311206),(1675,1013398437112299536),(1676,292763115857453076),(1677,1837538475210555468),(1678,314454301432251563378183651334),(1679,140203236565190),(1680,139103321694361),(1681,4464598511229094764585),(1682,7121267459154894831764),(1683,139103590449316),(1684,217707664736287),(1685,106114214838425),(1686,7121289988698641997972),(1687,129757473013929),(1688,238715522013962260),(1689,4058752127206894788649),(1690,1099008066954502340),(1691,1013416031648391321),(1692,828762947891486855),(1693,222105711337516),(1694,123709689569484),(1695,7121294493398921978023),(1696,9003056068993060544676),(1697,9408839377876499554457),(1698,2040037),(1699,123708011520153),(1700,727940178971584252433408524311),(1701,563009333223759925),(1702,67623992074276),(1703,1819489987679658030),(1704,563000534983155748),(1705,468430992873914404),(1706,17114579055),(1707,106115489931417),(1708,101166412513425),(1709,3246771085906328821767),(1710,27203708975713964016369695),(1711,7121262956101197283358),(1712,3247018787184838909972),(1713,9224475522130125250717),(1714,8818012098223959105577),(1715,1139536614907035805),(1716,100615985488004),(1717,130856984641705),(1718,454899300049502253),(1719,1040432681274720425),(1720,490925348289396781),(1721,1013430876330262687),(1722,67101803230256677629698198),(1723,106115490070688),(1724,8301863596116719902868),(1725,824246153117745284),(1726,1013422629388877957),(1727,824244503850426503),(1728,6382978816356022435886),(1729,574473699359187614263772512390),(1730,1044962122311000230),(1731,4464503909244010176532),(1732,1148555359436939483),(1733,29319698144455138075713561),(1734,6789217066326187810969),(1735,1148557008704381135),(1736,1044961022799421573),(1737,1008928926910218396),(1738,139103322218702),(1739,73753182900152591254454440),(1740,716158662817661060),(1741,55830030234717289286803185428972798017),(1742,1035927981732978822),(1743,2398274905009484251140),(1744,129757943013552),(1745,8523377658934980837509),(1746,255033179546521786635035754500),(1747,722987208486467894123423760388),(1748,2398324451752210907140),(1749,8560329705972452130982),(1750,8560329682332012560534),(1751,26598581879519061104295941),(1752,37479061866046405432614940),(1753,4575080794194312470556),(1754,76473561142190686250369192),(1755,3984965149814423986217),(1756,3984965150914136940585),(1757,9408979022452780179613),(1758,17114833103),(1759,3579064689608527872017),(1760,69520355917831526730317992),(1761,18135842856279375626797062),(1762,4464503914741501206548),(1763,574473094674898859266168381572),(1764,75564800503422440938135709),(1765,15503843504),(1766,75564985015901372525306013),(1767,6789122479188201341063),(1768,3800484171886811750438),(1769,8523265057398753271955),(1770,9334899280843598192797),(1771,5071174386037333283627667467509910),(1772,3800421122591875735577),(1773,1139536612759666865),(1774,139103791849648),(1775,129757942767783),(1776,140204712632477),(1777,9335151509363181977757),(1778,314473646016437503046470606892),(1779,9335183032362355581100),(1780,824246153252077713),(1781,3579091737048439324689),(1782,314465182982266336739485720617),(1783,29319698144455137270374417),(1784,16711688375),(1785,1013430876397346969),(1786,1139536613564719249),(1787,270245118056177705),(1788,486445391383273513),(1789,4464503908144431472665),(1790,16980582631),(1791,76472970819333990231900317),(1792,1139544860908699805),(1793,127557241798831),(1794,4706088545150464472125831502962724),(1795,138000991568022),(1796,3246919706893256671252),(1797,8191340745017036873878),(1798,238718270792957957),(1799,1040445325591249030),(1800,1139516820879048857),(1801,1076416942568824873),(1802,8302034753246813479069),(1803,1035953269896061033),(1804,1062972121566273712),(1805,124806919282838),(1806,4464503896049669316628),(1807,3247018808627060588569),(1808,139103456428220),(1809,1139532215585702045),(1810,756660266762412052),(1811,29139474219027),(1812,3247018787734326247443),(1813,3468384250458863247367),(1814,136905573802167),(1815,1139534413736370329),(1816,9335115474518043795645),(1817,16980435070),(1818,4685765752888469012484),(1819,1004351101254287382),(1820,139104127500494),(1821,118479379365666524575940649),(1822,3579082729849721724959),(1823,127008761110703),(1824,292758716737069073),(1825,76473561146694287958220968),(1826,7674566190327676338225),(1827,102266461061265),(1828,1906764406486337091359701582528516),(1829,828762947891486873),(1830,1040432681274720391),(1831,4058752127205888040982),(1832,101167352135703),(1833,101167351095319),(1834,13503588686185123004494),(1835,13503588675189469765710),(1836,4464548965035184226333),(1837,26599578012717786016751641),(1838,1842001386330562566),(1839,1002758030144688545256525856774),(1840,1002758031399067142268909568004),(1841,21103948820068795428488092630357426180),(1842,19647295278696244109811718),(1843,1033125767164584837124),(1844,3247018799279668142099),(1845,3800452665933490757639),(1846,314473343821916618283572191257),(1847,30527332525346472761466886),(1848,2140043014223769698320),(1849,702640713217089569),(1850,1040449725516931225),(1851,1148541614467727558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728370,get4 s2728370 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728370 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32559c6b70a51 0xe043704e79804a 0x13ec3488c4e9cf7 0xa32627c2af091e) (w 0x9546604e7d8026 0x39fe32c87c29983 0x3a06192889d0689 0x1ea426086ab0a3d)) (q (w 0x3b46608b148f53 0x358a58ac32501ca 0x15413d4d638d66 0x56a741c6210c3e) (w 0x15ac48a4e858222 0x3a260f38b8c9d0f 0x3a1a745c05506e5 0x3a3e45f8e8d8b3a))) (q (q (w 0x212c43b8dfb10bd 0x3a3c4638dfb9132 0x824379856b1296 0x1caa747c9250436) (w 0x15ac49d4e918b3e 0xdfc2244e8f9d1e 0x3844004e9387fa 0x331c0d48e171112)) (q (w 0x22fc4618551018e 0x1b3c3b58e931d0e 0x85438b86591132 0x3a3474783fd19a2) (w 0x3a3e379856b1296 0x3ac32c8cd110bd 0x231411689731802 0x18c44a580c71132)))) (q (q (q (w 0x25644e84e939096 0xefc22582ef0366 0xd2c1a48d31118a 0xcfc11680eb018e) (w 0x3a5642588890c62 0x231a74bc3751579 0x3a5447a4e99924a 0x22244618e991d26)) (q (w 0x3a4e6638e971132 0x38c653f86631c61 0x3a4c59f8e931b2a 0x1bd42c18d0a967f) (w 0x3a5442f4b3f967e 0x8b4600865919a2 0x222446188c51d32 0x3a5c44c80c7198e))) (q (q (w 0x38b44634b3f967e 0x64c5bf80e11c3a 0x82443b884b0dfe 0x387659f821510be) (w 0x249446385371581 0x217c0e58e1d1132 0x82443b8113042a 0x111a492c84b167e)) (q (w 0x2cfe1ba83f71bb6 0x175445f8c590055 0x2cfc74b8dff19f2 0x14a259fc92506ea) (w 0x94c64d4cf988d2 0x18c4033822d051e 0x212c41b88891186 0x326e50c876b1286))))) (q (q (q (q (w 0x37fe42f80eb02b1 0x286441b806714c2 0x41c0a3887703aa 0xa3a0eaca19106e) (w 0x231c31881d5153a 0x226436e8067045a 0x212c41b88891186 0x286459f8925117e)) (q (w 0x10fc4b241d59936 0x10fe514849514c6 0x87441b806702b1 0x24142ef81070396) (w 0x365407585a309da 0x222444c843f11ea 0x2cfc0ea88bf1096 0xa20eace8f124a))) (q (q (w 0x12ec38c8abb07f6 0xa627c84550cde 0xa60148a290929 0x11a429486bd1c61) (w 0x3a3c0148d950b46 0x7544928b3f117e 0x9a45ca836a8053 0x3ac26783bf155a)) (q (w 0xdf449c885f1132 0xac0a0836c83ab 0x212c49c81d50666 0x2494014837d117e) (w 0xdf44b58aac8053 0x7562d18cf88057 0x11a43af8c591cf1 0x31ea21fc5a309da)))) (q (q (q (w 0x38bc014466f80ce 0x3a3453184948053 0x1252492c21b14d2 0x191c22e496b9d1a) (w 0x168c3ed847d0906 0x17bc0068bb7092a 0x2b1c45247db9d1a 0x82401488cb1433)) (q (w 0x25443894a9d94c6 0x2a743ed49519596 0x52e003814a8fb7 0x14bc296854f0b81) (w 0x1a34239861e8a9f 0x2a761ee8b6c8d1b 0x2aee0af801102b5 0x98613084631c3d))) (q (q (w 0x2cfe0598b890f19 0x2e5628483170181 0x2fa63dc539118d 0x1546394c9b843a) (w 0xdfc5304cf99a3e 0x37de1ed8df69c3b 0x1232499ce491265 0xe430a4e1f8ab2)) (q (w 0x185643a815f006e 0x22ca17ac2f516a1 0xe1c49b48758836 0x38b619c8582870f) (w 0x1492717cc83089a 0x28ca51dca3b15b6 0x8246634adb83da 0x3a3e16c89449c63)))))) (q (q (q (q (q (w 0x39e2749c3d10689 0x2cbe2368b55165e 0x8a45ae82bd0519 0x273633189cc8453) (w 0x29fa3fac4a50fe9 0x131c4a24e798de2 0x13742718bd89d2b 0x11e429644e3838e)) (q (w 0xe661cc893688f3 0x184630987870c21 0x299a1cbc3970cad 0x196464346578412) (w 0x299e0f68bca8f0f 0x1cfc28685911c55 0x3b407580e50ace 0x141c4f74bcb8fee))) (q (q (w 0x38ae0a38a8e97b3 0x14c24bbc13512ed 0x1f3c3084e978b72 0x3a6604781a48c23) (w 0xdaa74dc11113f5 0xccc1ba8a3100a2 0x3a7e07287349d3b 0x3282750c5e519b5)) (q (w 0xec441482890572 0x17940008ea1087a 0xa1433f8a989943 0x1b944108775046e) (w 0x457687930e76 0x1c0c2f942378756 0x325c7508aed046e 0x1ac42a28ca10756)))) (q (q (q (w 0x57c0ad80e50192 0x1b405c40c98bca 0x19042358736846f 0x151650d8cac8757) (w 0x10f2320c1f31465 0x1332381c2fd03b6 0x2782519c5e50c5a 0xb3c5fb4aed88e6)) (q (w 0x2dea5fbc2af058a 0xaf421e45b18b62 0x17a43114ca18586 0x266e1be899a9d47) (w 0x3a9607583dd0695 0x131c6a88baf0e15 0x23f4076852319d2 0xd2c35486af0652))) (q (q (w 0x2d2a5d7c537068a 0x3a4a5a5c3010816 0xcbc3984ce9864a 0xcbe22987c10e76) (w 0x6aa095c1f70255 0x10f2203c1a7080e 0x2e2a3e0c3d703ce 0x16745bd4b8b86fe)) (q (w 0x3aa618d829c9d4f 0x2c92684c46d1a11 0x19b46d04eab8ca2 0x199432486a29b43) (w 0x3abe097852c9d5b 0x23de248857311ed 0x3082758c0fb02d5 0x1ad43dc4eb38432))))) (q (q (q (q (w 0xc2c3484eb59636 0xc6403b4eb78d32 0xc6613b8a7680ef 0x112a53bca811225) (w 0x38b42234eb987d2 0x3aee106844c9c5b 0x297a75bceb70d45 0x1faa52fc9f103f6)) (q (w 0x2ab46ed47eb89f6 0xcf406f4ddb8616 0x34d63328d3481bf 0x70a75ec1470a61) (w 0x1c3275fc14703f6 0x1e3c3ce4ec1877e 0x163c0e985cc8f3b 0x163c0ec85d09d87))) (q (q (w 0x1b141b485309d8b 0x3b1e166848086d3 0x12ea5c8c48f1721 0x3152049c4570126) (w 0x1ae46e44c55863e 0x2bdc4ab866b0d66 0x16d44db4af787e2 0x18cc5764dc98d0e)) (q (w 0x3b2603580b895db 0x1d92715c1f91c55 0x24041d48709125a 0x5041b7492d8dca) (w 0xea45ee4ecb8676 0x33525eec6e50552 0x7944964cd5863e 0x2cf62c78b3c925b)))) (q (q (q (w 0x14e42e681f11259 0x2407d88f6925b 0x4e45ba48f7841e 0xb6c30a89ba96eb) (w 0x3b474f4ecd8bca 0x2d542368ec69d3f 0x243609a890c9d8f 0x17423d4c4bf0f51)) (q (w 0x24f25fac58717ea 0x287e50f80ed0026 0x70211bc4fd046d 0xce40bd8373009e) (w 0x2134075886082f7 0x334c05b44fd9136 0x14ac29786c508be 0x54229489b828e))) (q (q (w 0x147c3558d48802b 0x43c6cf4cd38a4a 0x43c4f94d498212 0x103439d41098212) (w 0x11c46884d9f882e 0x152e28b854a9d9f 0x1d124d8c5171361 0x1d16199835706ce)) (q (w 0x1252768c27706e5 0x125226dc4db1556 0x18042fe84b115b2 0x3741ae834d1557) (w 0x145435e86d30bd2 0x188206dc51701b6 0x1b1c37d862309b6 0x1b4c2f4833301b6))))))) (q (q (q (q (q (q (w 0xd741a88aaa81bb 0x1bec06e874501aa 0x36c36383b9076e 0x36e36983330bd2) (w 0x37645983d710bd 0x17a413b88f10569 0x35021a6c0db0da6 0x3b441b782b506a2)) (q (w 0x36c369833301aa 0xd6a1a8c5e9069a 0x1b4c12585fd05a2 0x36c1a683511b56) (w 0x3b3a06dc3330bd2 0x364406d800d0bd2 0x1b4c47840db8bd2 0xd4623a8d10869b))) (q (q (w 0x1b4c126845b0c05 0x36e31b80da8773 0x2a3222dc1371519 0x76c43d44758292) (w 0xbf43e044db9076 0xb6424e89448a2f 0x2cc5c4843d0e1e 0xe401b8a1c8167)) (q (w 0xfdc44384008c07 0x12cc2358dc68e8b 0x383c31e8b6b1b46 0x15c46ca856b09e6) (w 0xfdc1af8a970e8a 0x2b1a259c14f018e 0x232c25984f38412 0x38e438944b3923a)))) (q (q (q (w 0x363c3938d950b3e 0x22cc20a88cb0de2 0x31c57481930966 0x2f82259c6ff029e) (w 0x20cc4f9456b81d6 0x191c66f4713959a 0x2e1c48747458cc6 0x9941b247c19546)) (q (w 0x1a94590872e84cb 0x3a9c27a483b8dc6 0x221e170876489eb 0x2f3a478c59f1d0d) (w 0x82c5074a1d86fe 0x272636789c8941f 0x3a42546c20717c5 0x18cc4f04aab8dee))) (q (q (w 0x2ba61038bd893c3 0x3aba3f5c6470fd5 0x1acc2174b218a2a 0x2e1e3678db4885f) (w 0x2e2a271c5bb09c5 0x14d46f74b8b826e 0x2a3e0fc8a8e979f 0x2c7a5b3c64716cd)) (q (w 0x18b41144b1f879e 0xeae24783aa8453 0x1f8a5ecc0e51c4d 0x14d443847e38936) (w 0xbd617a82fa90e3 0x3b3217dc62b0c29 0x14145cb46158c56 0x2f8e1be8d6e97c3))))) (q (q (q (q (w 0x34d266fc21b1455 0x25c42ec4d1188aa 0x1bdc6c449718b8a 0x60619d81809a6b) (w 0x86c66f85491275 0x15b42d08e149a83 0x36261ea87ac9adf 0x2e5a4c2c98513bd)) (q (w 0xb8c3104d918fce 0x39526d1c6bb13c6 0x346c410848d0b22 0x329c16089c09a37) (w 0x158c4804dab87b6 0x291c22a84949b6b 0x2222684cd0915da 0x1c326e3c8c50c5e))) (q (q (w 0x254a29ec6e70a7a 0x19b425d4def8b4a 0xae42f94e0f812a 0x389e16c828c9c2b) (w 0x1802483c3dd120d 0x8da300c63708b2 0x142c2fb42378122 0x30861098c208bef)) (q (w 0x1d92675c4c719d5 0xdca261c4c30982 0x7dc7054e878292 0x1f47584e918b66) (w 0x11ec25787369d5f 0x3b364c38b7c9d63 0x23be317825b11dd 0xcac06583b10d61)))) (q (q (q (w 0x17c43ba873b0e62 0x354c5cc80190582 0x15b42aa432b8bca 0x914754455582fa) (w 0x183c493456d8712 0x46473685871d53 0xec43774e6d8a6a 0x2f9603f8be48ddf)) (q (w 0x30b25cac08f1729 0x91c1524ed184a6 0x27d655789f4848f 0x1caa53bc68114ed) (w 0x11da769c6f70b66 0xd43014ed58c7a 0x270440e893c8c07 0x3fc07b8a549daf))) (q (q (w 0x1acc2c64a558666 0x2e0e09c8b828b1b 0x2a6a76cc33306dd 0x266276dc12f0a2a) (w 0x330c0b04edd84e2 0x14144bf4cc382b6 0xb4c25c86729dbf 0x197464b8ca685a7)) (q (w 0x3b862c388868973 0x268216fc2df1041 0x1f2c00a49a1842e 0x20cc5ad8c291986) (w 0x30a654a8c828f97 0x29aa723c3171c8d 0x1fc30c4a6b83fa 0x11bc0418c928c33)))))) (q (q (q (q (q (w 0x32846534c938a5e 0x2a962b18aa49dc7 0x273e15a89e3139d 0x174a3c3c5570f0d) (w 0x2aec4dc40b38166 0x172c24e870893c7 0x30ac4f14ee58abe 0x16240ec871d0226)) (q (w 0x3ba663287ec9dcf 0x2c3618f85091619 0x1492123c07f048d 0x104439d4eeb8226) (w 0x3bb6332869c8e77 0x3212777c3630c25 0xac42c147238e46 0x343c54b82b19bb6))) (q (q (w 0x86c1c586d107ee 0xfdc36882b0952f 0x24fc12842b18636 0x95612a8e2684a3) (w 0x2a2a1f5c3eb0e29 0x1a545d646d18716 0x1a561bf844d0556 0x2992687cddb1a15)) (q (w 0x1b4444c4a6594c6 0x154c5b087ea9c4f 0x3bc6504889896c3 0x3646282863d1b21) (w 0x27fa779c3f71131 0x1ea45a849ff8942 0x17cc25187ca9deb 0x2bc52945f58bea)))) (q (q (q (w 0x3bde00d8c128f97 0x3be62f486330699 0x3bee42f85631191 0xec439087930ddd) (w 0x7140cf87828763 0x6420cfc0a503f2 0x64611c87790822 0x225c49946ef8032)) (q (w 0xede1db82b49dfb 0x1ff277fc1f10879 0x1f4423247fd80e2 0x3c0e3078cb29e03) (w 0x2d321c6c38d1131 0x162443b4f0580ce 0x3c2664e88a49e0f 0x2e8c438825b1189))) (q (q (w 0xd82785c5870232 0x22fa786cdf7195a 0x34044624f0b9e16 0x2224328811914ee) (w 0x3c2c4658325072e 0x194445f8889114a 0xe3449b8381072e 0x10941d48f049a03)) (q (w 0x327460f828f057a 0x96c116862d1bf2 0x1ae43598dcc9e0b 0x10dc78288c29b9b) (w 0xbbc7844f0f914a 0x20f474d887c9e13 0x20f618f8f091152 0x16e441e83e50d45))))) (q (q (q (q (w 0x1acc6a2872b0b5e 0x194436c86b711da 0x230a41ec38107cb 0x232c41e86591bf2) (w 0x24dc1c08d451e1e 0x1b6435a874d118a 0xe5c49b83810ca2 0xe341cb8d011112)) (q (w 0x96c0668876907b 0x222446288bf1702 0xc943ab8eb50d66 0x23143a688be9153) (w 0x232a3a6c6d90d6a 0x1d3421b88a91e0a 0x14d432888891cf6 0x34066a288c29153))) (q (q (w 0x39ec68088a91149 0xe3441e8651072e 0xa2a41ec3991096 0x12c5be428b8686) (w 0x12e28289870136 0x232a04dc6cb0db1 0x3ac4515804b1d6a 0x194428285e10136)) (q (w 0x12c2d288ca8097 0x12e41e88c11456 0x2b1a6f8cdf11149 0x17842a484950fc2) (w 0x217a74dca2b0a0a 0x298c2b988c9120e 0x14142f083251d36 0x20f44258df11182)))) (q (q (q (w 0x12e0258399071a 0x230445284f31195 0x229478588ca89e7 0x20f6328804b09e6) (w 0x232c6c88a771181 0x20f2531c651118a 0x298c38f84f31152 0x464461836504b6)) (q (w 0x12c6a288bf064a 0xf9446544f3914a 0x22a46fc8f050cb2 0x146c3a688c3086e) (w 0x2e0443d43e58ca2 0x196446580cd1426 0x1acc21b8df91e0a 0x96c19286510db2))) (q (q (w 0x8544838864907b 0xf943a6883d11a6 0x194449b84430a36 0x13cc45288c9064a) (w 0x22246a2804b1d56 0x212c1cb86511cf6 0xa3a025c38d0732 0x45468e893d02a6)) (q (w 0x96c681841f0216 0xe5e2d08554871b 0x1b946d58ee51761 0x161c7368c8487cb) (w 0x155650f831289e7 0x3b421883c91049 0x1f544dc8ee70f76 0x1a9c28684611dca)))))))) (q (q (q (q (q (q (q (w 0x97c2908c2b132e 0x97e192811906ca 0xd941d482dd1b61 0xd9416e8da48753) (w 0x16bc5bd4431864a 0x3dc0978af88e9b 0x15b669f856c907b 0x90c47480770441)) (q (w 0xf742b18a1a80ef 0x3b9c62048a9920e 0x174462384bf0072 0x57c2c48a250e3a) (w 0x286e0ec85391576 0x298e2468c6f1bd5 0x70253bc5b71d79 0x1f1a0e0c1c309c2))) (q (q (w 0x329c1168731094a 0x3a946708c6b1a62 0x14dc44c80eb07ba 0x1f1e1ba889889c3) (w 0x11f257cc3291915 0x3b725c0c0550092 0x19ca322c37d0c8a 0x284c123861917ca)) (q (w 0xa41be831b0caa 0x169455a42478a0a 0xdc44fa8a008c33 0xecc64149f59462) (w 0x37021d9caaf0812 0x329c46544099c5a 0x175425d86591192 0x10241df83b31806)))) (q (q (q (w 0x115c6be863d003e 0x16742938495004a 0x186412385050b46 0x7e0148a6113ea) (w 0xeca25dc4b50ce5 0x1a7c31e8c290666 0x141401484411426 0x18f42368024955f)) (q (w 0x124c2bd8a2897cb 0x31063488493891e 0x110618584411c5d 0x1a7c55782af1881) (w 0x2abe22685050052 0xb4425d801f1229 0x1104557401f8052 0x1afc614444194c2))) (q (q (w 0x12ee2d28a4d0e5a 0x93440b80211739 0x1104168801f0766 0x12ec53080290812) (w 0x7e123850517ca 0x329a1d9c6d50d8d 0x33d42f0444187ba 0x29b610a8a6d14d2)) (q (w 0x217c46483dd1201 0xa4557c5571196 0x31062828a6d1132 0x110442c880110c9) (w 0x212a635ce171196 0x1d944654c6f98be 0x31ac32c869f0cea 0x24542be88c918de))))) (q (q (q (q (w 0x31ae2828be50fd6 0x224c46d80eb1001 0x1252400c85510da 0x310448a859d18d6) (w 0x29b444c837f048e 0x7c1ba80290a0a 0x110c55785e09883 0x7c1ba88991882)) (q (w 0xa42828a6d0926 0x2abe62f88988927 0x2224620c067106d 0x212c44c8dff18d7) (w 0x72c10e8a9b020e 0x16945268a2b0d7a 0xdd41bf8a6d0926 0x7e2828247003e))) (q (q (w 0x2df2249c3151b41 0x3202526c4570046 0x217c44488c307ba 0x154a536c33f155e) (w 0x29365368647149a 0x32062b982151275 0xa4464837d149a 0x1fc3228d829907)) (q (w 0x115c24780070caa 0x320c5308a4c8c8b 0x7c46485050c8a 0x3b546be4a4d8052) (w 0x123c003807d16fa 0x19bc41b4c8388ae 0x322e527888910ee 0x22fa67ac537117d)))) (q (q (q (w 0x35f667a8d3f9916 0x22646018209043a 0x1414322884b149a 0x23e2322c01f1906) (w 0x293610485df0fc2 0x360e2ef85490bc1 0x33d46c1821d1a7d 0x34fe2828d411096)) (q (w 0x86c10e8d7d1095 0x322c18f8b089afb 0x38744258cf5117e 0x34fc6be85e10af6) (w 0xa42828247149a 0x35ac33a8596848f 0x22fc64588770636 0x241c19484e0949b))) (q (q (w 0x191412344e19132 0x35a46ba401f803e 0xefc225830b062a 0x16ac59185570e1a) (w 0x1b946b78209092a 0x141401488c91196 0x3a9411584e0848f 0x91c45f888910be)) (q (w 0x38c446580291192 0x91e1048c031132 0x38746a0857b1275 0x824123884b09c3) (w 0x86c27042478052 0x358443b44e18052 0x29322d5caaf117e 0x217c2d58c03043a)))))) (q (q (q (q (q (w 0x284a2d5c8cb19ea 0xfe433946458c8e 0x19d42258cd5150e 0x322c43b831f0b2e) (w 0x16ac10a8939117e 0x33d401488cb048e 0x1252123c4e11096 0x91e1238aab15e6)) (q (w 0xdc2270cc031131 0x91a2cbc049008e 0x3a9c24a4247803e 0x2aae21f8b31149b) (w 0x5045248ea70bdd 0x33560a489749647 0x2c8e66a8b230019 0x91a2cec59d1229))) (q (q (w 0x1a7a123c01f1646 0x12bc25885e10886 0xdb413a8b810d22 0x1d64247850506e6) (w 0x110e14386c50292 0x1fac37e85eb0765 0xa413e8a070566 0x2a6c51883730922)) (q (w 0x3419d81410a2a 0xdb41be86070886 0x110c006833b0282 0x2cc44fa43b38c0e) (w 0xdf432a89390926 0x12ec34847598052 0x3684336863d0d3e 0x29844fa82af062a)))) (q (q (q (w 0x12ee24785050052 0xb9c64d8bcd107d 0xdcc129827d140e 0x3419d851508f2) (w 0x110c4488853045a 0x18a4323863d11b2 0xdd444c837f0a0a 0x2c5a23cc7590976)) (q (w 0x292422085e1042a 0x3adc0068659096a 0xa422188dd11be 0x186444c848f0a0a) (w 0x12ec1ba84790926 0x1241b944438eb2 0xf8452486c5001a 0x1414221846d1246))) (q (q (w 0x16aa1d9c3b31662 0x2f8c1f0cd7d187a 0x212c4628d910b86 0x123c19d812d027a) (w 0x2a9c46244438922 0x110e221800d008e 0x20e223cc18f1131 0x322c43c888b0cde)) (q (w 0xc7c64d44bb99ea 0x16ac4cd84ba8b57 0x14402680471096 0x41c28281370286) (w 0x1fac53688988b57 0x87418f8ba91806 0x87601488c90976 0x19547568ba11a5d))))) (q (q (q (q (w 0x354425821d0636 0x11dc096813d01b2 0x110c30385ab001a 0x356083848f0a0a) (w 0xdf432a849313a5 0x22646408a6c843b 0x1fac01488c91462 0x123c2e183e08887)) (q (w 0x94c6e843e18922 0x154c1b9888b119a 0x12ec1278339149e 0xbbc18f83150b06) (w 0x28c444c88c50886 0xf8418180d5043a 0x1a521f0c0d5043a 0x24ec2e184af0606))) (q (q (w 0xf84425821b19be 0xf86248848f0a0a 0x3418a8dd304f9 0x2e1454f844d06e2) (w 0x12ee104821d06fe 0x93c2a9817b14d9 0x110c18f83150b06 0x300c44c84bb1096)) (q (w 0x232410e83e10412 0xecc06a848f0052 0x7e025801f048e 0x1efa06ac6e51d81) (w 0x5ee1bf81331572 0x1a8a10ec4891131 0x91e31986631bb6 0xece2c5867b0ec9)))) (q (q (q (w 0x329c160c2c10695 0x14e459e43e187b6 0x79429c85cc8887 0x12ee2b68c6c8913) (w 0xf2c52b8611093d 0x174c48082d707be 0x233c46685e50c56 0x162c2c085870dca)) (q (w 0x3403b844485af 0x251c5718a310282 0xb5c06a83750666 0xc6c32a8c950976) (w 0x1de0f28539029e 0x12742758c1d0cbd 0x321c2e98dbf01ab 0xefc1ef8b5f01c2))) (q (q (w 0x5c38685ed0da6 0x161c2c5807709a2 0x226400f81e50912 0x1de37285390e3e) (w 0x111416bc30b13b5 0xb0c06a85d30396 0x2d7c0708c871b7e 0x17b406d86d3077e)) (q (w 0xdd426880170e1a 0x161c37285390e3e 0xfd443040d58b16 0x321e5cae3161e) (w 0x251c1fa88e918b2 0xccc1ba8c3510ae 0x7ec43043df8afa 0xc6c1ef8ae30796))))))) (q (q (q (q (q (q (w 0x1c7c2c7858701aa 0xfd40fd8b0e81ab 0x29ea16bc2d70797 0xdd41e58583085e) (w 0x35449643df8666 0x217a03bc89900ee 0x10be03b80d58ac6 0x226421783f507bd)) (q (w 0xc6c1e5885e87bf 0x204c5ee842a8797 0x3b8465b87d50f76 0x36c16b886110ce) (w 0xd7c21b83df0bda 0x6b42ac855f0dca 0x1dc2b183cb15c6 0x66c5af42d79132))) (q (q (w 0x32c61b419b8da6 0x76429c8a1b02b6 0xf7e2c783cb8226 0x251c00681411461) (w 0xdd400b888911d2 0x10be45f83f50666 0x10bc0cd81071461 0xfd443b81d907be)) (q (w 0x158c16b885f0a72 0x1de464889900ee 0x72c61c80fd1a49 0x66e09d8a3081fb) (w 0x66c16bc8e50b99 0x217a1efc8991096 0x158c4af8d25041a 0xdd44d080fd07be)))) (q (q (q (w 0x2264425819b186a 0x2e145d340fd8e3e 0x3f410083751a4a 0x3f600f88991096) (w 0xf7e47280d50b99 0x72c106871f186a 0x320cdc1330336 0x66c096813718d2)) (q (w 0x1dc464884b01fa 0x7c4608899003e 0x2afc3f38a0680ef 0x1e452540fd888e) (w 0xb4c33980bb129e 0x1424350869f0c8e 0x232409d83de8177 0x2ec110419b8396))) (q (q (w 0x28c42be81bb0336 0xfd41ba8a8b031e 0x9d41f3858307e6 0x232c50482e905ce) (w 0xdd41b540bb9182 0xdaa05dc0bb0666 0x2ec4658e9d01fa 0xccc1ba801f00ee)) (q (w 0xac422340779132 0x22641ba807707ee 0x17042778e1880ef 0x3f659e88768177) (w 0x21420c7c5391095 0x22220cdc8491bf2 0x2504158cc01045a 0xb4e2ab87190cb2))))) (q (q (q (q (w 0x20aa07ec53901f9 0x72c0ee844b063e 0xb9c0c785cc85cf 0xb4c07e88470b1e) (w 0x230446284cf00ee 0x15a207ec8cb003e 0x128c63f42d3988e 0x2d7429c8dbf05cf)) (q (w 0x213441c89cb1832 0xdd644588cd1896 0x8b40f78bd90be9 0x222442588370bca) (w 0x23041ba85331186 0x5721bace17118a 0x5400080ed0252 0x204c3b187c908a6))) (q (q (w 0x1e9c64b8661101a 0x272c60c8b5d0946 0x230c00ac5e5045a 0x385c37f85391112) (w 0x37546bb43df835a 0xf7c462442f83f6 0xdd428d88c11096 0x7c1af80fd05e6)) (q (w 0x3f65b584cf00ee 0x133c07e837f0811 0x117c4cb88be81fb 0x1c6461a86970e6e) (w 0x4ec248854d1182 0x1efc50a8185020e 0x111c18a85831ba6 0xdfc50e8e11041a)))) (q (q (q (w 0x187a0c2c63d16d6 0x11b438c8e210d26 0x6d4110814d033a 0xce450a80d91c9a) (w 0xc7c18a85830f7e 0x36631e84b7088e 0x18f4349879f117d 0x17020a6c33f018e)) (q (w 0xd9c2988551036e 0x112c45f846d0c46 0x388435b8ad9029a 0x31c31e89570e32) (w 0x6d60c280d9067e 0x222446186311b6d 0x674225814d0bc6 0x6142678b6b0af2))) (q (q (w 0x53633486590a9a 0x212c41b856b10bd 0x188c1b38922833b 0x53438a86b50d6e) (w 0x61406c863d08da 0x31c50a81b5117e 0x22fa06cc33f030a 0x8842a681c9028e)) (q (w 0x2ac71185791b26 0x1a8c35a85091d9e 0x19ac24987190e2a 0x160c6bb82b51b96) (w 0xcfc0c280c701b2 0x124c24a40ab8c7a 0x1aec3798de715b2 0x7c07e863d0156)))))) (q (q (q (q (q (w 0x142405440ab80ee 0x1a841b981b9009a 0x9dc6e586c305da 0x13631e818b0d0a) (w 0x222c46684fd1109 0x5443f40a9867e 0x385c59e886f10fa 0x234c6dc88d4802b)) (q (w 0x385c4008015111a 0x3f629c88c081b3 0x155c37f835f01b2 0x214a0a6c33f1bf6) (w 0x7c0a681858336 0x3b0a0a6c07706fe 0x21544238845031e 0xcba0cdc557109e))) (q (q (w 0x2b3469883490946 0x8b460580eb05f6 0x236c46f886d0bca 0x230429c80151126) (w 0x31546fd814d0336 0xcfc00f835f040a 0x72c16a80770dfe 0xc2c026844706fe)) (q (w 0x232a0a6c557099e 0x1bfc4608539002a 0x21446918852836b 0x1a7c32c81b51092) (w 0x2ff471184ef0d16 0x146c2ab830b0442 0x31ac0b041b586ea 0x2abc4608539036f)))) (q (q (q (w 0x5340da842f1096 0x1dc19f801f06be 0x134223837f0396 0x2ac18582b31aee) (w 0x6da0a6cb6b099e 0x161c06c82f3155e 0xcfc00f835f0b9a 0x14e440081cb0dfe)) (q (w 0x385c0a687190cb2 0x2dac1598d77009a 0x2ac185844706fe 0x304a06cc077099e) (w 0x15842ad801d099a 0x216460085e51732 0x6d670b8891111e 0x25cc60080eb10cd))) (q (q (w 0x3640da8941045a 0x385c0e580770a72 0xc2c1598d77009a 0x19645b584cf0156) (w 0x7c460814d0e32 0x1084608878c81b3 0x224c43780150942 0x2e64321822d0462)) (q (w 0x385c29c85e51802 0x230428d86ff118a 0x10bc1ba894106be 0x19640c280d918aa) (w 0xdfc026814d0e32 0xc2c6bb84470396 0x2dac05582b305aa 0x5603b801f099e))))) (q (q (q (q (w 0x2b040b080351b85 0x219429c81e501d6 0x2d6a055c8d3111e 0x17cc43384a31832) (w 0xd2c356832901d6 0x3661168cad100a 0x3ac17d86431159 0x224442c85e503ca)) (q (w 0x2ac460853901b2 0xb541fe83bf1c2e 0x11b405440ab955a 0x31c34d86250cb2) (w 0x2ac31e868504ee 0xc2c1fe833f029e 0x31c05440ab955a 0x1894708865908da))) (q (q (w 0x1a1413b804d0d36 0x136185833f0c7a 0x2a646282b11185 0x2ec1b685491311) (w 0x2ab402680a88177 0x4ec05d40a987fa 0xc2c1bf8a9f1dd2 0x129c12e828c8177)) (q (w 0x32b425183270f4e 0x2144429822d100a 0x174206cce171092 0x230434f84e511ca) (w 0x1c943548cac829b 0x232a0c2c8d11116 0x41c0c28533124e 0x19d417483711186)))) (q (q (q (w 0x72c4608c35029a 0xdfc54f8e110176 0x134054865901b2 0xefc37f801f0156) (w 0x2ab418582d507fa 0x212a026c077002a 0x14cc0ce88891882 0x19c2b540a99182)) (q (w 0x222c41c88610a72 0x2a646080a9109a 0x2ae19f8aaf0695 0x116469382250336) (w 0x2dc7438141001a 0x30a41b9837f0152 0x1a8c34d86c30a12 0x2e1c721802f1bbe))) (q (q (w 0x13432386cf0cc6 0xefc03b833f003e 0x2ab418583fd07f6 0x35ec110402f802a) (w 0x34ac6ac8c5d00e6 0x331c01582691332 0xc2c017837d0caa 0x7c00a83fd155a)) (q (w 0x30046078d528057 0x1362af8ca8805f 0x2a63c487b50855 0x2ee20c8d4f0e65) (w 0x212a06cc9b10929 0xd9c296414d870e 0x66e2d98e0a830b 0x21da0cec6a90f85))))))))) (q (q (q (q (q (q (q (q (w 0x6de46581b58836 0xd1a0dcc3d50f25 0x13d42ec41c9833a 0x2262158c5a7028e) (w 0x29ac24a4017802e 0x3b32176c3970567 0xe14444432f8a0a 0x2abc17681b686cf)) (q (w 0x141444c83d11c4a 0x18d428283ab1166 0x1acc75a8dfd1192 0x18d44618b1b0d6e) (w 0xe0431d88c10db6 0x22940a68937070a 0x232c5ed88be85db 0x19d43dc86c91192))) (q (q (w 0x18ec17686b51226 0xbb430d818486eb 0x51c0db4185914a 0xe040c288b306e6) (w 0x1ae435b88a514ea 0x6161ba86b50f72 0x6de2b785770929 0x18920c2c1851635)) (q (w 0x217a176c68308e6 0x15fc53743318662 0xe061e8882486eb 0x120431284a90905) (w 0x6144f588ca870b 0x48c73741859d6a 0xe5e116832504aa 0x22ca1d5c1351651)))) (q (q (q (w 0x7fc76443df8096 0x10be58c889887f7 0x122619281231b51 0x1f0a248c22d1d25) (w 0x2940e244a19386 0x2b4c5058e98838b 0x12a607c8179038a 0x7140d2808f15a5)) (q (w 0x965db8024811f 0x11e02380510709 0x2db21c2c2130a01 0xcf406c44bb879e) (w 0xf7c21b818481b3 0xcf656388ca830b 0x1c2a267c0e502b5 0x1e32268c3db1ae2))) (q (q (w 0xc946fb8825162a 0x104c528887689d7 0x226227ac6d90d66 0x19cc50943918722) (w 0x277c4c182e5055e 0x14aa27ec5050e6e 0x1cea280c515027e 0x15cc1c2454d8816)) (q (w 0xfd61fa8898870b 0x27cc633865b0fb1 0x1b9c07380ef178e 0x1c34412870f0d4e) (w 0x154619283dd178a 0x14cc2b181d316f1 0x1c3425f8a348ad3 0x2bd22b5c3dd0aa2))))) (q (q (q (q (w 0xc7c5ab456d826a 0x1d4c44c42118422 0x15de2c18b3a8adf 0xeaa2bcc5bb1665) (w 0x18f45a743ab88d2 0x16ae2348b728aff 0xf2a2e0cee31999 0x18f45f043cb8b12)) (q (w 0x170e27f897c8b13 0x22622fac5b91569 0x15642e64337866e 0x186e35784d08c23) (w 0x161c3038e5718e9 0x17cc00e8b8e8c6b 0x196448485e51732 0x231437f87d90f8a))) (q (q (w 0x22943528eee803b 0x19d454a89270e4a 0x231400e89890d3e 0x13943ea881f0c6a) (w 0x2fd42e88c4715aa 0xc2c2c3844d0396 0x14cc1fe885f155a 0x184c1b188a4889b)) (q (w 0x1c9408386a506e6 0x1a7c33a82e9124e 0x155c272801d1312 0x17342e88c4715aa) (w 0x217c556830b17ea 0x2314299858707fa 0x22946f68888803b 0x21dc4258a9f1316)))) (q (q (q (w 0xefc2c381d303ca 0x22641fe885f155a 0x2222309c53307ee 0xe5446188a5072e) (w 0x31c123844d06fe 0x174400e855709ca 0x217c44c86130b9a 0x161c29983fd07ee)) (q (w 0x1f5440f8e56803b 0x2fd46238ad518ea 0x1252123c5870a66 0x2bdc29d830b1c06) (w 0x174443b85570fc6 0x259c2138bf50b9a 0x91c452863d10be 0x1c7c29986ff002a))) (q (q (w 0x56303801d0b0e 0x1c5436186931d05 0x355c18586f514f6 0x212c2258d771ac6) (w 0x18f4213887710e2 0x540e5801d06be 0x300c70880c6848f 0x184e1798836889b)) (q (w 0x18d60e981e910ee 0x1134452824710be 0x5600e80150396 0x96c26b80af1265) (w 0x2fac1c588891132 0x13cc52c841f1096 0x161c299887714be 0x7431a885f084e)))))) (q (q (q (q (q (w 0x77462a8836848f 0x6dc164444d87fa 0x15dc588830b1ac6 0xff422688771676) (w 0x230a164c2471196 0x16cc1cb849516c2 0x2264556825b1592 0x262c36882f31112)) (q (w 0x21dc42588371622 0x217c0e981e503d2 0x74e12388cb0592 0x41c46585ad05d5) (w 0x96c7408365083e 0xc9416a8aa91112 0x91e6a3888883d3 0x21dc090836504b6))) (q (q (w 0x39c077884b03d2 0x22641928825155e 0x6241df8aad07ee 0x20dc18f844a83d3) (w 0x112a0e7c1cf0593 0x22241cb88c31bb6 0xbae54b8aa91132 0xbac42581e10c25)) (q (w 0x22220e7c1cf10ee 0x232c6b5841f1d02 0x1a3c34280e701de 0xc2c44c88c5104a) (w 0x2ab41fb81e905aa 0x1a7a077c1cf077e 0x139428e8ddb1aca 0x174c1b288c31212)))) (q (q (q (w 0x74c12d8c0d0b9a 0x226429983250dfe 0x231400a8e32839f 0x365a0e7c557039e) (w 0x230c4848b6b0d9e 0x222437f8dc70c62 0xe5c68788c283a7 0x74c0e788c111ea)) (q (w 0x206a0e7c8891132 0xb84391867f0e26 0x96c0778c57185a 0x12cc25e88c51b8e) (w 0x14dc4448d9511ea 0x2af41c5884b0232 0x2f3c16441d3839e 0xe2c42581d31182))) (q (q (w 0x22240e783f7157a 0x22641fb8b6a839f 0x96c3918ace83a7 0x396c44c8cef1112) (w 0x343c60d88c301de 0x21dc27988c10412 0x27ac4628537084e 0x23042c3860881df)) (q (w 0x230c20a88b31a1e 0x14dc46280ef0c56 0x12cc46040ef8232 0x3bc314887103c3) (w 0x22cc00a81e083d3 0x3be07781e9082a 0x23044b681cf1275 0xe2c44c41cf886e))))) (q (q (q (q (w 0x8042248c0d03c3 0x2dac46288771186 0x73c00e8015084e 0x27ac44480ef1096) (w 0x22cc4c58ac6802b 0x3bc4258015082a 0x7608388fc802b 0x7a60f180eb0f31)) (q (w 0x10f43e182b91a99 0x31c2164c3cd1942 0x1e0c1f842eb8aae 0x35bc24a89670122) (w 0x23d4103850b1ae6 0xffc44c42078312 0x92612488988717 0x226211ec23d1131))) (q (q (w 0xd7444c435986b2 0xd5e1ab889886bb 0x22621bdc37b1131 0xfcc44c439787ce) (w 0xd6e1ad889887cf 0x22621a9c3531131 0xcfc08241018202 0x3e607c8898820b)) (q (w 0x226207bc0f71131 0xcfc36a40ff81fe 0xfde369889887e7 0x22621c4c3891131) (w 0x90c44c438f871e 0xdde1bb88988487 0x22621bcc3791131 0xcd444c43338666)))) (q (q (q (w 0xfb61f68898866b 0x22621f7c3ef1131 0x92c44c4245848a 0x93612688988497) (w 0xe821d2c33f0749 0xcfc1cf43a1867e 0xe7619f839c873f 0x2262127c33f049d)) (q (w 0x263444c43ff8806 0x113650288988807 0x2262259c9d51131 0x1b6c44c44d79416) (w 0x1476518889889e7 0x22622bbca7d1131 0x283444c4609956e 0x18ee4de88988c6b))) (q (q (w 0x2262321ca5b1131 0x2a1444c466b9506 0x1a2e56e88988cf7 0x22620c9c1931131) (w 0x2d7c44c468f96fe 0x1a5657188988d27 0x226234bc9171131 0x1fbc44c469b9302)) (q (w 0x68e0d188988da3 0x2262369ca8b1131 0x252c44c46d58ece 0x1b3636688988db7) (w 0x2262387cba71131 0x2e9444c4713973a 0x1cee5b288988e67 0x22623a9c9551131))))))) (q (q (q (q (q (q (w 0x1fc444c47599866 0x2e19f800a8ec7 0x22623b3cc691131 0x25a444c479f98c2) (w 0x1ee669b88988f6b 0x2262327c64f1131 0x31b444c47bb95a6 0x1f9e67788988f8b)) (q (w 0x22623f7cd8d1131 0xe4c44c47f19292 0x20065b388988727 0x31a200c4011131) (w 0x34b444c40c7867e 0x20ae19f8af0903f 0x226219fc33f080d 0xd3444c43b98772))) (q (q (w 0x36e06d8898869b 0x2262203ced91131 0x295444c458d8b1a 0x20fe55e88989073) (w 0x2262422ca971131 0x2e6c44c43318662 0x9461288898908f 0x226241ec83d1131)) (q (w 0x12a444c48499df2 0x23e04788988953 0x231c426c1851189 0x21562d28cde909f) (w 0xa0442a801f0741 0x117c30b4855918e 0x1cb435e86750a52 0x229442cc25b0e56)))) (q (q (q (w 0x18bc2d288550f8e 0x1caa3e3c8c7118a 0x21562d28a9b0d7a 0x230c487845f1ced) (w 0x19d424a866d0772 0x1cb435d86bd0dee 0x18640068af30e56 0xe941d181410292)) (q (w 0xa0431788550f8e 0x2314463814f0b4a 0x18062f486008747 0x1e423e3c31302b9) (w 0x1da4093841d0846 0x32c2002c0050e7e 0x49e1928365084a 0x38323b4c41f1a39))) (q (q (w 0x107c093485581da 0x1542093c22b044e 0x172a2a8c5630a66 0x158c2a885850ad6) (w 0x29043dd45518a66 0xfb41ad456b89ae 0x14d477343ed866a 0x6e61e281b88b97)) (q (w 0x135a432c5b91949 0x1d9a047c08f038a 0x2c0c71441c58436 0x33343c6883313e6) (w 0xf4c20c8acd081e 0x55a437c53503d6 0xf745104879988e 0xc6c697488581d6))))) (q (q (q (q (w 0x8c2a98a4c9117 0x145c41b488d902e 0x22462828656911f 0x145c2ab8ae9106d) (w 0x7f461e48939202 0x249c30788c49133 0x19545d188710a4a 0x161c67a81191112)) (q (w 0x18f443848ad917e 0x4645d1825b118a 0x22b445f858719ea 0x22b607788c890e3) (w 0x23365d18cab0a49 0x125437d833515fd 0x1a0c2c183a1092e 0x1a6435184491762))) (q (q (w 0x1c3432c83bf0586 0x16442ee8557190e 0x824466857d0b2a 0x53c31e84151166) (w 0x21dc36b811906be 0x23243728505084e 0x1c8c62b444981de 0x4644628dc704b6)) (q (w 0x22fc14084490502 0x112643888c119ea 0x176a2eecdcb0929 0x247a2edc88b0f0e) (w 0xc6c2ed8d6b0afa 0x230420a88b30412 0x109c43b811910e2 0x33d445f80ef1192)))) (q (q (q (w 0x1d5a104c4491112 0x24422edc8c70ed6 0x232c6c78d951286 0x212c06380ef1de6) (w 0x230a341c84f118a 0x290c3ab46999aa6 0x1c8e15e8e148df7 0x5c4608891158d)) (q (w 0x230c31880150892 0x285a00acef316d6 0x24744628acf0cea 0x2dac46180151196) (w 0x10d42e640159de6 0x72c10086d10aae 0x211441f82511182 0x222400a884b03c2))) (q (q (w 0x1c0200acef30fce 0x946121800d08de 0x20f418d8655054a 0x232a21ac1e1010e) (w 0x2b3c21386750e52 0x11bc4868acb10ee 0x230c0f0813900e2 0x1dc45284351112)) (q (w 0x2a8a224c399118e 0x4bc28a852d08be 0x336c4fe452d9186 0x8a459682f9159e) (w 0x83406a885f084e 0x14b4006876712da 0x1124387856d10ee 0x1794315888904b6)))))) (q (q (q (q (q (w 0x78421b88c3086a 0xe644638077114a 0x14641dc809885f3 0x19ec106821707ce) (w 0x1f422c881f0062 0xc60f0824d0ece 0xbe204cc2171c4d 0x96c5b088c3181a)) (q (w 0xa0418188c51b8e 0xb641d384a68773 0x230c64e82b51bf2 0x29fc4628689108e) (w 0x24745f68a170cd2 0xe9e24b88c90de2 0x35441b84fb0421 0x57c2e6805900ce))) (q (q (w 0x212c0c7811103b2 0x230424a83a70772 0x169426285af0b6a 0x8464658ab50afa) (w 0xe9e37b85af0e4d 0x21dc46584c5013d 0xa3415e8ca68773 0x1f6221ac22707b6)) (q (w 0x3b40a889f3188e 0x229401488b28893 0x106421288c91182 0x14b606d80168a33) (w 0x34ca393c13b0f3d 0x47c1b247679aaa 0x191c2fd411f84b2 0x197a12cc4550cca)))) (q (q (q (w 0x1c343e1865f894a 0x1d744a2476b87a2 0xc2e18584468f0f 0xc5c2ff84af067d) (w 0xcfe5b186650122 0x1ec4662822d0cbd 0x355c20444af8552 0x1bdc24a440986fe)) (q (w 0x24f41738d528cbf 0xb9e2f2862b0be6 0x2fba3f3c6a90e15 0x14c74548458ab6) (w 0x199c12585fe80a7 0x32cc75481be908f 0x3b42c38119190a 0xbd617a843c837f))) (q (q (w 0x21c666188331cb9 0x172e29a85930b95 0xd22445c587124d 0x10aa467c28512b2) (w 0x14343de85210232 0xd6a215c9b51a36 0xd6a124c38b0492 0x1e8c66547bd8496)) (q (w 0xc944ee82c901ca 0x282468c4110816 0xc02050c733011a 0xb643ca894509ce) (w 0x311c308840d1b3e 0x77c4bd82c913ca 0xaf4207878689cf 0x106421e855f0ab2))))) (q (q (q (q (w 0xf4448087c303e2 0x160430847878dca 0x234e1e087388f2b 0x236604681010355) (w 0x50628a81410a61 0x2cba354c6a91789 0x1b0446ec49509f6 0x1ebc68a886b0b6a)) (q (w 0x23a631e846d0362 0x244e4b3877d07e1 0x259248bc3ff0e31 0x7341d4491f8ae2) (w 0x44449e8e85068e 0x25f424a43a9864a 0x141446585a51b92 0x12c46349279d1a))) (q (q (w 0x24de62f8824925b 0x244434b8dbb077e 0x209416e8b1e9273 0x317c0ad81cd13ba) (w 0x4642ba88f5002a 0x249c49688bf0a6e 0x3b467d82e6839b 0x98420e842301ca)) (q (w 0x294446188770752 0x1a5c49c83250d9e 0x22fc29b8683039a 0x249c46586f1125a) (w 0x73621b86ff029e 0x232c425821b14c9 0x73c2ed41cd839a 0x212c45f85c51a8e)))) (q (q (q (w 0x1af42ea8528839f 0x212a1d4c7150e32 0x52a0e7c1cf124a 0x14540ea40098012) (w 0x241432b80090fb6 0xd7c334896b09da 0x73c0a781cd0e3e 0xea438883ea8013)) (q (w 0x168c5348a291566 0x52e004846909da 0x1c641df89371de5 0x33440a5896b0ae2) (w 0x22fa004c1cf0012 0x240e781cd01de 0xe544444009925a 0x1dfc2088cd881df))) (q (q (w 0xc9400180c504ca 0x339439f80ba8297 0x19dc2ca84ca839b 0x9d41b941cf8986) (w 0x1f1444442658292 0x42c08a87308753 0xe561ca896e87d7 0x24d2211c46d1ced)) (q (w 0x11a60fb81c1009e 0x732265c06502c1 0x403444ed9832 0x10640dc45298252) (w 0x1e543ea848d0b82 0x22222b8c1f309d2 0x71446042a5854a 0x86c3ac800c838b)))))))) (q (q (q (q (q (q (q (w 0x71445f88c103c2 0x2e446c986da838b 0x11f22cac52f1596 0xd5a23ec4b1095a) (w 0x2222256c6b50d86 0x86c5c14245848a 0x22fc0e288c103c2 0x16343be8ef0838b)) (q (w 0x96c1478225103e 0x22240f088e9118a 0x59e02c8e2702ce 0x59c19e870f0ad9) (w 0x59e45f81e100e2 0xd6219ecb550019 0xfdc19bc0f7066e 0x1c419e8e17001a))) (q (q (w 0x371a2b6c1e100fa 0x15b40118071067a 0x14720b3c8bf02ce 0x22fc0b388a50276) (w 0xc417c88c482cf 0x4bc00688bf01fe 0x19ea018c8bf0272 0x18f423687051d8e)) (q (w 0x4e4018800d01fe 0x59c03b81e1025e 0x2b642a74031917e 0x11b449186c111d2) (w 0x173c241412f8b8a 0xbe429786470afa 0x30e438788c508de 0x5bc06a890d1342)))) (q (q (q (w 0xc4097840303c2 0x71445f81e1121a 0x4ec2ca403182ce 0x250c77986931072) (w 0x17141008a1903c2 0x78441f412f9196 0x59c106812f02cf 0xc446481c5117e)) (q (w 0x78401888c90da2 0xe5432782508063 0x78441e80870caa 0x1b344638031117e) (w 0x3fc03e816e8063 0x1ccc45d87ba825f 0x4c46e74167947e 0x804420800c8263))) (q (q (w 0x7841008c9103c2 0x7142bb8172838b 0xd5a0e2c1e10402 0x389a128c6b30d7e) (w 0x2de443b42f9841a 0xc471381cb0402 0x146c47288c11df6 0x1b7217cc2f90062)) (q (w 0x231a1abc6b903c2 0xd5c4634395885e 0x1b4417c4357872a 0xbe61ab87b903c2) (w 0x239477d8c390b99 0x23021abc6ff1182 0x193444443959e0e 0x10be1ab88c68807))))) (q (q (q (q (w 0xbe446581c51431 0xbe603b88c6838b 0x389a0e2c399038a 0x19cc5a4456d8436) (w 0x1a243be894f0dee 0x10ba2bbc7f91592 0x26456485770afa 0xfd4018851b1de2)) (q (w 0x71477988c907ce 0x160c0f0894d0ada 0x5ca04cc1c5072e 0x85e10b81e10106) (w 0x7841008a5d1de1 0x30d41ab41e1838a 0xfd40f082171182 0xc428d80990ada))) (q (q (w 0x7860e28ef31192 0x235c4348db511c1 0x23241fa83bf03c2 0x2642b681c51de6) (w 0x53446340998096 0x7161cc82f8829b 0x15a443b82011c4d 0x229447280151192)) (q (w 0x714463895f1182 0x264018851b0732 0x1bc44440318ada 0x266199845a80df) (w 0x5520e2c2a11111 0x12542da868d0d76 0x85e2da875483c3 0x85c150c3030929)))) (q (q (q (w 0x2e8a17cc681074e 0x94c64443038242 0x46430f862108be 0x12821abc681032e) (w 0xdfc6514397845a 0x103c17b87928733 0x10be20c8c99087a 0x71c0e180a31b31)) (q (w 0x7a416c880a88b7 0x5840ad843d006a 0x399a250c0eb079e 0x1d8c00645698032) (w 0x79c0e8882e8adb 0x4dc096856c8aef 0x79c0e8882f0f3e 0x212c1bc86090396))) (q (q (w 0x215c4d6879e8adb 0x20da2c6c3790c12 0x76c1bc89950ec6 0x212c0e5856d0b1a) (w 0x12522b6c84b0f3e 0x2bcc44c858d9da6 0x15b40f888c10b5a 0x217c2b681d710ee)) (q (w 0x20ba2cac56d03c6 0x215c00681e700ea 0x3403a882c83cf 0x4b40f381d103b6) (w 0x72c0b6884102e6 0x1ac2bb885e83cf 0x79c3878d7f02e2 0x2e12035c3790396)))))) (q (q (q (q (q (w 0x35e20f3c3790396 0xde403581e70e1e 0x25741bc8d7880d7 0x76c43b41e780d6) (w 0x72c0b641db906e 0x1ac4ae83790aef 0x265403a81da8b83 0x72c0b981e70b82)) (q (w 0x1ae1bc806b12ba 0x343b18bb509b5 0x72c0998137025a 0x23020b9c06b06f2) (w 0x7ac4af406b80d6 0xde40b9806b0aee 0x21dc0eb856c80d7 0x2e602480b882e7))) (q (q (w 0x1ac42581e310bd 0x76e103883680d7 0x245c6b986f31c71 0x1ac2ba81cb0d36) (w 0x81e2d8849483cf 0x116c547838b11b1 0x236405c800c88b7 0x23ec048878309ae)) (q (w 0xdcc5468cf708b6 0x23646b4850b0666 0x17dc04888fa8173 0x6a2052c19f014a) (w 0x2e605c817901f2 0x29628580a509ad 0x232c372843b0e19 0x29405c85571192)))) (q (q (q (w 0x16540e5806b03ce 0x23042b681ed106e 0x1ae0b9856d03e2 0x296282864712f1) (w 0x24aa05cc4131149 0x1b3c49040f98de2 0x67e29e861082e7 0x3a5a0f3c6551111)) (q (w 0xde404c443b826a 0x116e1028b0c8133 0x289a11bc1f9046d 0xde441c44db827a) (w 0x5ee100817a8adb 0x1f020e4c3d10391 0x7ec6e645778c56 0x23e0fc808e8b83))) (q (q (w 0x73a2b5c1f90ad5 0x8ac44e41cf88c2 0xaf615e80b088c3 0x94217dc5e505f5) (w 0x1afc3598635076e 0xe6e1cd888884a3 0x22221dbc6531111 0xc44444430f861e)) (q (w 0x8fe11f88888623 0x222211ec23d1111 0xc6c4444305860a 0x173e32488888637) (w 0x22222eac6391111 0xdf444445db8c7e 0xe261c4888886fb 0x222218ec31d1111))))) (q (q (q (q (w 0xc1c4444295852a 0x2060408888860f 0x2222042c0851111 0x1ec4444087810e) (w 0x1ce039888880f7 0x2222121c2431111 0xddc44443838706 0x9a6134888886ef)) (q (w 0x2222135c26b1111 0x9cc444426d84da 0x9c6138888884e7 0x2222120c2411111) (w 0xa64444407f80fe 0xa5e14b88888533 0x222214dc29b1111 0xe3c444426f84de))) (q (q (w 0xe461c88888871f 0x222214ec29d1111 0xa7c44442a38546 0x9ee140827a853f) (w 0x93a13ec28104f9 0xa04190424f8502 0xe9614083a48643 0xe721d0c2810741)) (q (w 0x42c26742818502 0x133e2ac8ad0873b 0x188a2fbc31b0545 0x79c240463584e2) (w 0x6747494639810e 0x18fe558836a833b 0x2f0a324c0ef1d75 0x32e06587b70ac6)))) (q (q (q (w 0xe6e1cd83b70dc1 0x1936138837d06e1 0xd2c35687070be5 0x9a41f4464f8692) (w 0x51c1b884450ca7 0x1964653465586fa 0x36246664657877e 0x1e9c3578b9e8cf7)) (q (w 0x20cc0e64683868a 0x5dc2578b3e8d27 0x203c072873f13e6 0x21c44198ce5102a) (w 0x157c531469787a2 0x1d0c3cb8b3f0602 0x3b40728e9f13e6 0x7c41e8819f1a0e))) (q (q (w 0x39c2366c2d90a6a 0x14f405946d185b2 0x10aa29ec5d30982 0x32cc772841f0992) (w 0x161c20a8ee117b6 0x2a8236dc4270dca 0x236046831d0426 0xd22181c2530605)) (q (w 0x576076815d0026 0x8c14d8ecb0019 0xa6e1be85f68047 0x17de1c180870389) (w 0x31da1a7c505069d 0x36bc25046dd8706 0x32250c0eb079e 0x78c250470584de))))))) (q (q (q (q (q (q (w 0x1acc08082488e0f 0xe2422341018d7e 0xc4418382b48493 0x11bc13787f28e23) (w 0x21c09d816f134e 0x79c24147318706 0x1e3c0ac4759810e 0x22fc2d388768ec7)) (q (w 0x30402280bc8eff 0x2a4430689dc808b 0x232a306c6ab0232 0x280c0b846ab8412) (w 0x165c006479598f2 0x31c46247b78f2a 0x189c08383708f73 0x1bc006462784e2))) (q (q (w 0x6411c47c18f2a 0xf2419387b1068e 0x26923bbc7770f12 0x8343f28a711716) (w 0x2d623e2c13b06fe 0xdb23edc6310366 0x1f4038800d0676 0x37a3f2c13b02de)) (q (w 0x2a4c5ff40df82fe 0x343463182530d7e 0x1fce33a872e82ff 0x9cc312481f9a66) (w 0x79c6ee427388e2 0x1a7c70981e688e3 0x313c12746258d46 0xa8c19c8710905b)))) (q (q (q (w 0x26ca36ec3830dba 0x9f2417c4550c8e 0x90c1a9483980aa 0xedc36f483d81fe) (w 0x210628a8928907f 0x71241fc367107d 0xad2434c2a51b3a 0xdb419c837104d2)) (q (w 0x222618882a490e3 0x1c4a41dc83b0e19 0x8b43414713848a 0x227631889d08d07) (w 0x118245dc33b18c5 0x235e49e88250792 0x148239cc3c90e71 0xd12263c523098e))) (q (q (w 0x4b445d452396ee 0x236625283609177 0x175613885d51d45 0xdc2352c6a50e15) (w 0x39440548e184de 0x336c74a40038006 0x179452b890f0eca 0x197411885f291d3)) (q (w 0x14d42c38e6a8be7 0x245e2f4817291f7 0x2744147805d1699 0xf1c76b80e71982) (w 0x8b462d825507b2 0x9561928cc9183e 0x72c55d803b0e69 0xaac33f844b1032))))) (q (q (q (q (w 0x19d426482e1065a 0x96c4778e4f06ca 0x2804028827c865b 0xc6c2c1831517ce) (w 0x18ea028c4470616 0x250c37880f90efa 0xf662d789528617 0x112e73c8bed1165)) (q (w 0x1a8a028c37d00a1 0x2292264c31b03ce 0x12522c1c8c51c9e 0x317c742467f87b2) (w 0x21fc4298bfd03b2 0x132239ac18f1172 0x19a45f687190956 0x21f406688508957))) (q (q (w 0x22cc2558c0d04b6 0x1254192844b0e6a 0x254c6e485af0b72 0x16bc28987ec8957) (w 0x79c137829a8993 0x1a04139451380e6 0x8f4152427383ce 0x1cd61358049056a)) (q (w 0x760bf801d1959 0x1df4394868104f9 0xe6409d8c630d7e 0x1a24134863e82ff) (w 0x176c1368d848c7f 0x214e17e8c7c90a3 0x229245cc3070d21 0x2645980090052)))) (q (q (q (w 0x173c33383110d45 0x2dec0b288688053 0xb3422b857b0992 0x21c237892916fa) (w 0x14142d281e70eb2 0x15da0b2c20f1db6 0xb7e551890f05be 0x368a264c6331045)) (q (w 0x197c395457793b2 0x197e2d2857b95e6 0xa7210ac2151d71 0x28e469e47358e6a) (w 0x34d42ed831b172e 0x94c4ee490f8d02 0x178425a84949243 0x229225aca691b06))) (q (q (w 0x9042fe4923803e 0x32338c6cf0ce2 0x1be037807b80f6 0x8fe1b8823f0e09) (w 0xd72382c13310ed 0x190c3e04925825a 0xd72321c333071e 0x52420347c1871e)) (q (w 0x350a0a4c37704de 0x8f43f744078b72 0x8e43bc8810924f 0x24940b186429023) (w 0xe0c1fb87130f82 0x190e5b1849482c7 0x155c1df8c490ba5 0x173c16386631cf2)))))) (w 0x138c0cd84948f83 0x138e18584948337 0x17d236ac3770da9 0x423c5cf108e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,18135842856281024625795076),(2,212942311110526685956890738692),(4,16980385856),(5,85771907293237),(10,9334921762551475134516),(11,8412152194057900466201),(14,23294834615985039989977335208278808296824618000425),(15,123708011634809),(17,64986515060305552884154408),(18,1044958823239434373),(19,66800826099900788803485832),(20,125908041441320),(21,1144053406526529657),(23,97927455969281793736343561),(24,12953264180),(29,3246874677494522519559),(34,7674638256168252833927),(35,8560329701575210754183),(37,2040001),(38,314474553005990655443782287404),(39,113260906021007),(40,1035934029785260072),(41,109413689344135),(43,1040432129908023431),(53,100609676443681),(55,84122438541352),(57,9195020328),(59,106115153993780),(61,689131016531525672),(63,9195003944),(64,84122371432488),(66,9731907624),(67,10268778536),(68,1022374296796299300),(70,8301741978034516303912),(71,631416521285304317371212767284),(73,8707854109071897763973),(76,1040432129505288244),(77,16712007909),(78,140204712927439),(79,1148539963723473053),(80,631411987850383259507547480116),(82,139104194699489),(84,2361444479903111413790),(85,702594530775695385),(86,113260906135695),(87,468396903785209861),(88,4021840617514677665836),(89,2535541388632694828196128103039008),(91,968374537145335967),(92,12214345759),(93,14905541204447678767136),(99,1139537709519003701),(100,9500909268518455898979916481582458147531940610067),(101,309514329334900468891244347396),(102,247725469846462489),(103,4095636594410358423596),(105,391843405895991315),(106,85770296369245),(107,5903674258401180934286),(108,9003029034749436321939),(109,127008962437172),(110,105563586273341),(111,7748474770410060284051),(119,106115288473640),(123,84122639949876),(124,1148557009576632508),(126,123153423212569),(127,84122639835188),(128,1130498624762978356),(130,702643465285042229),(132,1787946096174227460),(143,247725470047789063),(145,391843407506776071),(147,38385424153325907137044505),(149,999886538988003475),(151,828746454143115316),(152,6789122482486937550983),(160,999917328065290387),(162,122060220391559),(164,968374534258720808),(165,252559415088166876883751968787),(166,12281905176),(170,140204511650014),(171,38386715538020300755419180),(174,3246865675242600316933),(177,1031424930249867304),(178,5172638440232512447853171035021352),(179,631412290081838163164841181236),(185,139103590695108),(187,1819489987478298665),(189,8523265060148270588057),(191,77076953969679648659914793),(192,8080498149338322731155),(194,2040039),(195,981886983952621719),(197,1044962122311065775),(199,83571004678233),(200,30225543814817483055210500),(201,16442687540),(202,1148545463832068262),(203,140203706310878),(204,9408911461862038290630),(205,77076954019206600580112534),(206,563009331411722276),(207,4612122917624927977504),(209,828750302635139124),(216,140203236507863),(217,3837377657284981891077),(218,10604240961),(219,139103053660317),(220,1842040971433844782),(223,2576106206630961520332417897013269),(224,932333094467485846),(226,8560118003803140194344),(228,563009331411722260),(230,2576083916757676479044399046737926),(231,4686036001306402545743),(233,139103590424628),(234,123709488251087),(237,1139534411454455824),(240,9408884439713645781196),(243,1908776),(244,292763115857354777),(259,968387183273828502),(260,963840147366273049),(264,64986884022187183288279081),(266,1013416030843027613),(267,140203236450511),(270,1139548157161881652),(276,463926289976598566),(283,923325345322639495),(286,95118829191208),(287,55617339989817375044288552),(288,125905692565544),(289,90718635196456),(290,125905154768936),(291,123708011388968),(292,869298093987102760),(293,125905692565556),(294,125905155432500),(295,774709854475821097),(296,1130504673217904692),(298,31435797840543864150368285),(300,134155788370125),(303,1405117108797552491773291263347833457166688281),(304,3800425643783823237127),(305,10846928735012546469897),(306,968374537145409671),(307,30829748465705265861550086),(308,100617059360808),(309,96218475716648),(310,127005338427432),(311,100616522227752),(312,127005875298344),(313,140203235794984),(316,1040432131183206535),(317,819750800901324841),(318,1035923583015108649),(320,9150449853405432553513),(321,36574064813484140019458089),(323,118211594346631),(325,18438074320190232779202568),(330,97317987590184),(331,101716034101288),(332,101716705189928),(333,8560158545545769582632),(334,8560118009300832780328),(335,8560081975006121230376),(336,1148544913203904705),(337,8560118009300832550952),(338,8560118009300698333224),(339,76473561164703735578198173),(341,140203706032305),(342,220455974060076),(344,68010194889089859217252497),(345,8302016732251100012701),(349,3837197511650619736100),(350,4021840617514677665841),(352,490925348289355796),(355,140204712960220),(356,562985691106353184),(358,108312969494662),(361,2515258979633616757056635381481500),(363,67707741649871669006401568),(365,468430992873758767),(367,2555883222985489329609869976092716),(371,299612623073407133235145809926),(373,1148541610709098589),(374,1044962121573064870),(377,106115489849489),(378,222853690697250030531155279904),(380,140203236450497),(381,36573806527533659726225415),(385,6161635907368313610271),(386,106114751782952),(387,11879702568),(388,1837515932202229766),(389,140204712763444),(390,5152286701149112568517577445351560),(391,106114751766568),(392,11879686184),(393,1787959290313760772),(396,71939609487087990285262993),(397,12953460776),(398,11879456808),(400,7084346957107567919145),(405,17282053283477524173759483156245946374),(406,2843607742039331199208106307470119762149974038),(407,1044958821964054664),(408,81922609283100),(409,12282388532),(410,12550823988),(411,9002839860471919697972),(414,1040449721691324548),(415,2810209715104670895458106916153251977264955445),(422,1044961022799355956),(423,1044962122244219016),(424,8560329705974398378119),(425,846777896022474804),(426,752191854459879465),(427,631419546256477198246125953049),(428,9002839868169239298100),(429,9002857882567748780084),(430,101167351906356),(432,4021840609816753848364),(435,136901614297128),(436,8191322751510859112615),(442,436899197540294678),(443,101717106917416),(444,101717107744820),(445,136901614297140),(446,106115288719400),(448,562985691240636436),(449,101717107744808),(450,123708816728209),(451,16711606425),(452,106115287646248),(453,103915459944500),(454,38387232159432809629687833),(455,101715093651496),(456,136901613223976),(457,136904768167988),(458,123155906289751),(459,37782916828106973918961705),(460,968380035039019161),(461,16711360552),(462,3246874684091592286227),(463,9150449853405433364533),(464,9150418326556760252457),(465,631424381922875749239852703769),(466,9150449853403419287593),(467,140203706245335),(468,1031427681042202664),(469,118211392823449),(470,4648840745043095814174),(471,1071986469256954001),(472,558513980134768684),(473,572025878662996015),(475,16712015912),(476,968380033293860894),(481,1819489987679600669),(485,4612231007314452406297),(489,292758717542432797),(492,140204712878295),(495,2039872),(496,572025875709927444),(497,37479061866046405432672284),(498,2576175533993503007822990786617397),(499,106115557072948),(500,106115557081245),(501,1751930493294796804),(502,9002853371271070253108),(503,139100906020916),(504,139100905914525),(505,1135043461982748725),(506,106115556941876),(507,16443547700),(509,7674561691126296838279),(511,139100905775156),(512,139102986289204),(513,136904567095336),(515,9408807852679107960985),(516,1035934029785260185),(529,1148544913673740498),(533,11601907076523386280586939711653417339630666367001),(534,1786065),(535,15090008645184774283296),(536,255033179546553311831286497284),(537,139103590383803),(538,38388006927186405009727526),(541,9408807866973765755033),(543,1044958823038181559),(544,572025879400980509),(545,4686017983609626157081),(548,132045178619909361936869482459837818355718),(549,140204712960064),(550,9002857885867558862900),(551,7121271971552024592541),(557,106113543577735),(560,215419098289421144135301373970),(564,50478519740676021842788496),(568,139101979672616),(570,8523364137141049639047),(572,1148539963723669556),(574,130305886830728),(580,215421213909605468636845326340),(582,224306412503116),(584,4612140917727437406249),(585,127557107720365),(591,1783495277937418316),(592,3246919720087866023961),(595,4575283464424686755886),(596,631416521322206814367086944308),(597,42374274384791320763860508765973831733),(598,1022420481855356980),(599,13429792686745225437225),(601,9334881264244320411700),(602,1067476821175042208),(603,139101174431904),(604,4686036001857030864941),(605,292764215905853465),(609,69827377635407),(610,122609975935006),(611,396364601467985942),(612,1071983720276959437),(613,3246811622151467204613),(614,31435871780665638412476448),(615,4612122917624927748127),(616,563017027187785773),(617,8302025743298712887456),(619,103915527053364),(620,9408965503956914069638),(621,7748456757111532191891),(624,106115154313268),(625,1148557007831810100),(627,2535541389237083946516400593764383),(628,4612122915974922108945),(629,309503145848709327832360493081),(630,172880724449088029615778438938986404847634),(632,7637672709877039988872),(633,136904768413748),(634,9408961001457535426615),(638,76776087749503674897670348),(640,122060220391571),(648,1004422578101125279),(649,106115154108456),(651,562985690300915729),(652,69827310649391),(654,106115154231348),(657,31435871654544505531842596),(660,46196027622603199355924068726632161286),(662,69822218027972258880102425),(670,309514329777766477035674763296),(672,441403896880578610),(673,1801492083522560018),(674,4612140932571314167849),(675,4612122919274195460125),(677,9003029042996780089491),(678,213859374129196),(679,76775054655261157344133270),(680,309521583406448604964677025821),(681,15369609380),(682,119989134471436037181874199),(692,1365185175439756402694),(693,631415917375805841116434145332),(694,896316941429547060),(695,9002857885867223064628),(696,38388006895680451286409233),(699,77078282337941882249281713),(700,9408771810686338777233),(701,140202833854668),(703,130857387614374),(705,8486321989518694359062),(708,140203236532400),(710,140201558638751),(713,409875950441062425),(714,1148518514655920161),(715,101167351799943),(717,70126220933327874010955926),(718,123709823869143),(725,968387732492722311),(728,120410952949910),(734,1787976884513071108),(736,1103488024195621021),(737,139103322226893),(739,37782953708079925550268453),(741,3800466176181878906905),(743,15638241320),(746,1040457421293019176),(749,15638257704),(750,127008224411824),(755,224307217989731),(759,119861197504711),(760,722988418740655753939327975428),(761,4612154448320548741165),(762,140202162356383),(763,8560113500203512963112),(767,1062977070777794724),(768,1099005318040682629),(769,396364599655473159),(770,38385534842799196574105604),(772,100615985504308),(774,31133492706767895395737625),(776,4612122919274396975136),(777,106115489849360),(778,164713781448921212055102249767255587045380),(780,140202833797292),(781,563017029201076269),(782,127557107327109),(786,8707800048277337710647),(787,571983915489628299758756618280),(794,8560329705973257527336),(796,108864805740584),(797,139100905914420),(799,1148519072331587624),(800,436884902009708561),(801,65894058020277164241461384),(802,129757741850800),(804,869291495643095080),(806,1040437629076815912),(807,37782769240639186508480532),(809,7121294493397982355496),(810,532372554315810976548017905704),(811,130304812507261),(815,140202833797324),(821,1022420481855488052),(823,3246811621601711407121),(824,9335097462319832473640),(829,14905541237433832775697),(831,1148557007630483660),(833,257522056795323178491610308649),(837,968361341596360756),(838,9408884439714182652111),(839,1139516820878950452),(841,2576083923407211262830772337451026),(842,968380035038961716),(843,170155806733153449549166769915529905045529),(844,1026877896557887524),(845,1139548159778988084),(850,68726725304380),(852,563017579560869933),(853,1144031961216901145),(870,170157966931525169062630545880846950408198),(872,261235719375486992),(873,106115221422132),(874,968374535869333544),(877,314474552673922235571041132569),(878,70125630461850188782829608),(886,127008492937366),(887,30225543814817483055210517),(892,1148545463832027319),(893,2039860),(896,1044960471164190852),(897,292766963879632913),(898,100615582834718),(899,396352504893513753),(903,84122639843380),(904,12483698728),(905,8449437548705657290792),(908,139104060407996),(910,436896997308620825),(913,468429893160804397),(915,118209782161460),(920,968374535735943208),(921,9408636702147627589684),(922,574460400068223070638363279400),(923,1044960471835836614),(924,68723436593172),(925,1139536614906896436),(926,17114833071),(927,222652312633348),(928,3318039),(929,224851335888900),(930,139103590695076),(931,1475820599486753849348),(932,3252489),(933,3318025),(934,140202431144086),(935,16712106168),(936,3285261),(937,139102919041076),(938,17114652894),(939,2040052),(940,114362498097192),(942,4686022487208985485344),(943,122060220588167),(944,1040453574142902404),(945,257522661626920141260652085255),(946,69827377872990),(947,77077211823232327721869353),(948,38385424153325907069779974),(949,110016861820443816769265708),(950,9408974512256620175567),(951,66498484090639526938181777),(952,3318043),(953,3350817),(955,118781573913544846685339688),(956,3252517),(957,299611715862578624195939508249),(958,17114808495),(959,123710024106014),(960,3252519),(961,7674633752569565028492),(962,30829305680793252013326340),(963,38388006895680450413895705),(964,216057927548972),(965,14646976032994075500562),(966,217707194990636),(967,468430992672219143),(968,222105241501740),(969,224854020571180),(970,6789226065828122787972),(972,292763115857379348),(973,3285297),(974,3837386691972967055367),(975,100615582826548),(976,213861052039244),(977,2089231806845254059076751080964100),(978,216060075294796),(979,31435797894589808457883654),(980,3837386686477556654159),(981,7674638256168252850309),(982,292766964148019217),(983,140202431144134),(984,68723436593188),(985,631416520030687001537407320102),(986,1139511321576022068),(987,6789226065828122869892),(988,1139494275454263349),(989,9408623198495705374772),(990,73752924452052736723288116),(991,1040432681274671254),(992,631425893042680248799557124128),(993,563017030878896181),(994,968380035038945433),(995,119989134471420643213639684),(996,3318085),(997,257507245719818253582884552710),(999,3252551),(1000,3318087),(1002,222657145061452),(1003,1787978535861379090),(1004,217709342736460),(1005,2454421648901924207668597046263814),(1006,3320801288466613714948),(1007,14647264289761727758386),(1008,123708950970527),(1009,4575211414528773963804),(1010,968375087236587668),(1011,68726724984883),(1012,3318097),(1013,15369609392),(1014,999917328870596761),(1015,6789185535630768283700),(1016,1139511871331786804),(1017,140204511576175),(1018,4021822604766240948252),(1019,3318109),(1020,16711983288),(1022,828750303037956231),(1024,140204712960052),(1026,3837377668281373466665),(1027,127008693756039),(1028,1134992872366907445),(1029,18135842856281024290144260),(1031,18135842856281025699545094),(1032,13466573557962650198020),(1035,125909181988997),(1038,2250741493063529701382),(1039,631424986090092654239806840873),(1041,1071984270032773325),(1042,32989040254996),(1043,292763116058705949),(1044,2109620692289712716710386317246500),(1045,614076294640225621443714646069),(1046,628943666140936430689460854825),(1047,15369609352),(1048,101167350997015),(1049,3247018792682598375431),(1050,222656205463556),(1052,1035937327380488233),(1053,631416520030687001537407402044),(1054,6936804518167793008680),(1055,136905573720104),(1056,118211661586564),(1058,29319882571365127322697757),(1059,77077470577600051557072936),(1060,127008962355252),(1062,2039910),(1063,983142),(1064,127008761045032),(1065,36573806365385931802943496),(1066,238718270792998917),(1068,77077212323132438330400809),(1074,1148536115768320153),(1076,574473698252265853157117050920),(1077,140203236540631),(1079,38386973832963680410771481),(1080,828762948294066216),(1082,12885942303),(1084,21103462059577025157950154283822710816),(1090,563000534513197081),(1091,69827377741871),(1092,8560118007651430891560),(1093,4685968444013457104918),(1094,8449622213886458642565),(1095,648587070180499485),(1096,123709488111775),(1097,4564074523098005924568261659533341),(1098,9335151500565343895709),(1099,36573585135079029607907335),(1100,1013431975707664541),(1101,67103315912809764669423719),(1102,4464566958540355608614),(1103,140204712763549),(1104,3763315956463528099844),(1105,6789226060324322844692),(1108,563003283292266521),(1110,4686031507602312454169),(1115,140204712779935),(1116,9372022476213056839720),(1117,106115154256019),(1126,574473998380395573859582402582),(1127,255031667983396377978766172164),(1128,170151984553598746108599671143582891294724),(1129,35738087759892),(1131,309511305987302251089151295506),(1132,4021840619162602684460),(1134,574474001738247997907828793497),(1136,828762946817548328),(1138,123159664599129),(1139,689131017068421254),(1140,2576175536109455283082613892792364),(1141,10268852361),(1142,140202162667727),(1143,4464575975085928947734),(1144,140204712927451),(1145,131401304367238),(1146,139103322218524),(1147,8301958157964865118341),(1148,1013432525530955935),(1149,4685936918815997894663),(1150,423386749323337750),(1151,1148536116573626521),(1152,69827377725500),(1153,87421443301508),(1154,123709488226454),(1155,562979093835128857),(1156,15905816676),(1157,8301863596116719902856),(1158,7932969247588931018888),(1159,1148544913673560104),(1160,1148557009576755388),(1161,1148557009979285661),(1162,15101313244),(1163,139103724937412),(1164,4464548966684452061216),(1165,17114808551),(1166,17114833127),(1167,139103322087612),(1168,91812912341014),(1169,123708011126838),(1171,55617007948419650426404904),(1172,118210855846020),(1174,1581176),(1175,140202162249863),(1176,869283249036443676),(1177,1906764406485414754156016104947716),(1182,30240126828564),(1183,139103590645948),(1185,16980549684),(1186,3320765255823988736044),(1190,869295894964723865),(1192,9335115471769801638038),(1193,17114833118),(1197,5866771764703707406471),(1198,86321931657268),(1200,127557107761288),(1201,123614657439076978249580550),(1203,139101979771037),(1206,88520954478656),(1208,68010268698597895616839708),(1209,76472675126447617643716628),(1210,1013428127349784711),(1211,1013428126947205273),(1212,1139541563179573456),(1213,3579064714900986667039),(1215,1148541613997547673),(1218,9298230997419579539653),(1219,1013424278723928224),(1223,118207768879236),(1224,84122774044702),(1225,824242854582861956),(1226,100615582834820),(1227,4464548966684451979286),(1230,572025878662783005),(1231,716156463458975889),(1232,869295893421146257),(1233,136901613223960),(1235,86321931657350),(1236,828746453202690069),(1237,828750302903738501),(1239,79169199677481),(1242,4095636601008770613294),(1243,140204713033950),(1244,31133160660864922755940356),(1245,2140029502323630850052),(1247,3579091737048506802245),(1248,32989040255012),(1250,4685909892270431813702),(1251,1139531116677685405),(1252,1139538264443338957),(1254,139103724937380),(1255,77078024029469556937703596),(1256,3837377660034230853670),(1259,8781695134059420057773),(1262,30240126844950),(1264,127008962633926),(1265,17115636080498864369003090091779997714),(1266,562985691106377760),(1267,3468384250458058186777),(1268,1013431975908450337),(1269,12885942327),(1270,12886392959),(1271,8302025743298779676831),(1272,869295894964723869),(1273,218254266122244),(1275,9298230997419579277484),(1276,8191196629828961018006),(1277,3579064689608527888401),(1279,68727664648261),(1280,828762948428464278),(1287,8117414155484079988869),(1288,140203706245279),(1291,17114833134),(1292,12215107711),(1295,3246874684091592286213),(1296,563000534983155732),(1297,101167351906355),(1298,4612122917624928198688),(1300,123709823836367),(1301,15101313184),(1302,562985690770677785),(1303,140203706269883),(1305,31133566534277138246606880),(1306,553994437119369286),(1307,123709958095055),(1308,130857454641328),(1309,631424981736656540999529054230),(1310,702645114888167556),(1311,7674633752569565028488),(1313,16712114228),(1314,77077581330115492394139814),(1315,127008694296791),(1318,1013428127484444822),(1319,86867257270295),(1320,140204511600799),(1321,1918587496001439842308),(1324,3837386686477556441095),(1328,123708011643037),(1331,3246919713490326421521),(1333,1013424279126270109),(1336,828750302635278469),(1337,311980234963780165804189007894),(1339,7933045821429597528223),(1340,1040432681274720431),(1343,139105000005820),(1344,17114710243),(1347,130857253478576),(1348,1148541614467629206),(1351,8191129075284660371601),(1353,17114808431),(1356,495453140528439334),(1358,562980193548083225),(1362,4612122915975123410969),(1365,8560302678328582004868),(1370,17114579116),(1373,396334361072549893),(1376,3246865665347264126998),(1377,3579064696205866115094),(1378,3579064702802667421716),(1379,10604240951),(1380,17114579119),(1381,138003139313814),(1382,3246811622151735681029),(1386,4685909893919765954589),(1387,1013431976714248337),(1388,15503999183),(1389,292766963879583761),(1391,25993897505195122300600324),(1392,968375087236792479),(1394,1148545463832297679),(1395,140204712845471),(1397,1382787770408599082056113748656015446624059398),(1398,127008962699471),(1399,8191075032088662122631),(1401,17114603727),(1404,549493036447866899),(1405,1044962122244219013),(1406,3837386691973973729321),(1408,1004420928229703839),(1409,1823973793681547270),(1410,3837215523848763613189),(1411,552184128157874140629813043340),(1412,7674638256169058181253),(1413,140203706294431),(1416,17114456223),(1417,1139538264174674096),(1418,982941922646356913473246666773),(1422,4648867768839883292702),(1424,118210788794515),(1426,16980582632),(1427,1139538264443338916),(1429,68725651243067),(1431,70126220901799928511389849),(1434,123709689569486),(1435,292763116192899092),(1436,1044953324808372359),(1437,869298093987979421),(1438,4685909894469521760281),(1440,4575283472122610548780),(1441,123709487833223),(1442,1148541614803312848),(1443,125909182128261),(1445,19647073931287505601363984),(1448,405368501919383568),(1449,468429892825489444),(1450,127008022667411),(1454,486445391383175204),(1456,1031437021589348390),(1457,7563957791726800871560),(1460,140203303493808),(1461,139103590424764),(1463,1992482575181888716818),(1464,1004356049123803168),(1466,968361891083747463),(1470,127558449922184),(1473,968375085693083783),(1476,68725651284027),(1478,2398315442904628437009),(1480,1144037465621373086),(1481,4612122919274195181597),(1482,779210707002597512),(1483,1148545463832150192),(1484,486445941273698372),(1488,1067480670338154694),(1489,3468384250457051414550),(1492,8301958157414907936913),(1493,572007186361409558),(1494,8818588628804915822788),(1495,2535600813079015723810575825969174),(1496,4685878361574743662636),(1497,727940178971584252433408524294),(1500,4464548966684787662880),(1501,3247018799279601066009),(1502,2535603286540910613948541442342918),(1503,7600927853712000549007),(1504,563017029805056045),(1505,1033125766064871882756),(1506,563000534513369133),(1507,3247018815224130453511),(1508,140203236565207),(1509,67294743390343628143016938562010685461),(1512,130857387729111),(1513,3320801288470640820242),(1514,17113669727),(1515,1130525566690705558),(1516,29139474259987),(1517,572025879535558743),(1519,8154005869467156537376),(1522,127008023117957),(1523,102816686727334),(1524,423386749323370515),(1526,140204712665277),(1528,12839492372788973019164),(1529,38387859321730061237231641),(1530,4685909892270431789088),(1531,1144041864137384101),(1532,1139538264174731440),(1533,123709957546129),(1534,139101979811997),(1535,544996034964398118),(1536,544994935452770340),(1538,1044960471164297352),(1539,1035953266741813289),(1540,454893802491289620),(1541,4464575992129231691817),(1542,463926290647785513),(1545,405366852517666820),(1546,9335092863051082571796),(1547,454892702778163205),(1548,3837386660635610390535),(1552,123709823361169),(1553,396364600662237203),(1554,4464503909243540373512),(1555,1148541614467260561),(1557,423386749323124755),(1558,47832447107091),(1559,722988418703555085364703068164),(1560,14315123789751604518916),(1565,76473782561670216627486877),(1566,1013431975707672733),(1567,69826371084375),(1568,79167588868105),(1569,38386900045993434027507756),(1570,3247018805876670799880),(1571,436900846807654432),(1574,1639378441399214124),(1576,139104194724045),(1577,4686017983609291030598),(1578,106115489833105),(1580,122060220588179),(1581,454892702778335252),(1583,85765463941141),(1585,869295345343078550),(1586,968389931314897049),(1591,85772107948053),(1592,1148541614802854033),(1593,140203236565158),(1597,136345952133145),(1598,4464575966839121977352),(1601,1013427577661104261),(1602,3468384250457051414553),(1603,69827377856604),(1606,6789122481387425939589),(1607,14942101406429315383300),(1609,8191322728968857239697),(1612,1842007985816510510),(1615,299612320325443395514253123604),(1616,59927746158624),(1619,69827377856572),(1622,454896551270432809),(1623,2089231806845364757556692634509333),(1625,4685909891719534927897),(1626,752167665607172197),(1627,572024229798355023),(1628,122408203811973330150506500),(1629,31435797845041965414162437),(1630,164713781448921217495415998474877667442694),(1631,4464575992130506661895),(1633,123615912074388515712081940),(1634,68726724976693),(1636,454892702778236933),(1637,30829748429675369062522886),(1638,222109872169004),(1639,4462635249165255850931743397904516),(1641,5963285946135070703064830202789928),(1643,554003234286264358),(1645,57181517660207),(1646,1967616585244835444633674426081297),(1647,123709957873817),(1648,3247018792682128572423),(1649,140204712927391),(1650,3246865670295267778565),(1651,3247018805876670799892),(1652,562985691240636452),(1653,69827377619015),(1654,4686035993059998187599),(1656,140203236532383),(1657,563017030409134125),(1658,117655865073689),(1659,123709890871453),(1660,140203236565127),(1662,626471413061253009550160543838),(1663,68726725025851),(1664,2039908),(1665,463901001746030614),(1666,3726535066004918345748),(1668,127008962781399),(1669,139103590686896),(1672,134155922612429),(1673,468400752277233669),(1675,1013398437112299536),(1676,292763115857453076),(1679,140203236565190),(1680,139103321694361),(1682,7121267459154894831764),(1683,139103590449316),(1684,217707664736287),(1688,238715522013962260),(1690,140203236532443),(1692,828762947891486855),(1693,222105711337516),(1696,123709756547225),(1697,9408839377876499554457),(1698,2040037),(1700,2398274905009954152452),(1701,563009333223759925),(1703,1819489987679658030),(1704,563000534983155748),(1705,468430992873914404),(1709,3246771085906328821767),(1710,27203708975713964016369695),(1711,7121262956101197283358),(1715,1139536614907035805),(1718,454899300049502253),(1719,1013430326641549469),(1721,1013430876330262687),(1725,824246153117745284),(1728,6382978816356022435886),(1731,4464503909244010176532),(1732,562985690569318417),(1733,29319698144455138075713561),(1736,140203236532417),(1738,139103322218702),(1741,55830030234717289286803185428972798017),(1743,213859374039071),(1744,127557107581101),(1747,722987208486467894123423760388),(1749,572025875844210733),(1750,8560329682332012560534),(1752,37479061866046405432614940),(1753,4575080794194312470556),(1758,17114833103),(1759,3579064689608527872017),(1761,18135842856279375626797062),(1762,4464503914741501206548),(1764,140204712845519),(1765,15503843504),(1770,9334899280843598192797),(1771,5071174386037333283627667467509910),(1772,3800421122591875735577),(1776,140204712632477),(1777,9335151509363181977757),(1778,314473646016437503046470606892),(1780,824246153252077713),(1781,3579091737048439324689),(1783,140204712927447),(1785,1013430876397346969),(1786,1139536613564719249),(1787,562979093835259945),(1792,1139544860908699805),(1794,4706088545150464472125831502962724),(1795,138000991568022),(1796,3246919706893256671252),(1799,8117504253867792375965),(1805,124806919282838),(1807,15053106167432971141196),(1813,67103315912816914783772817),(1818,4685765752888469012484),(1819,1004351101254287382),(1821,118479379365666524575940649),(1822,3579082729849721724959),(1823,127008761110703),(1824,292758716737069073),(1826,7674566190327676338225),(1827,12483698833),(1828,1906764406486337091359701582528516),(1829,828762947891486873),(1831,4058752127205888040982),(1832,101167352135703),(1833,101167351095319),(1834,13503588686185123004494),(1835,13503588675189469765710),(1836,4464548965035184226333),(1838,1842001386330562566),(1839,1002758030144688545256525856774),(1840,1002758031399067142268909568004),(1841,21103948820068795428488092630357426180),(1842,19647295278696244109811718),(1844,3247018799279668142099),(1845,3800452665933490757639),(1849,702640713217089569),(1850,1040449725516931225),(1851,1148541614467727558),(1852,140204712960188),(1854,3837138962656239099909),(1855,1067421839351357493),(1859,968374537145335943),(1860,292763115588919313),(1862,139103322202327),(1863,3320765255823988760620),(1864,9408825853331977216150),(1865,562985691106394148),(1871,1769943792292634630),(1872,57181517684783),(1874,562979092895604761),(1875,123709756727446),(1877,2072825),(1879,720662262310944901),(1880,1044960472708284614),(1881,123709823328401),(1883,76775497453693314849685697),(1887,67103315957858958371430554),(1890,4685909892269961633817),(1895,1044962122311065735),(1896,91815059841043),(1897,17114554527),(1903,140202833338521),(1904,572025878663061551),(1906,4612235510914550005837),(1909,3468384250458057990169),(1910,8781695140107338227888),(1912,106115557081140),(1913,139101174472756),(1914,257522661332024471749386666000),(1915,405366852517666837),(1917,138548934877277),(1918,1349327129689682042122809008945349451734753284),(1919,436884902009765913),(1920,1824005133320118278),(1921,314470321470447071964445335577),(1926,2535571094356827459098052686889001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728370 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa922a0c53f0a81 0xfb4183873500f6 0xcdc2e7895d0fde 0x1ee122838f07ee) (w 0x35406e853d0b99 0x14f628a84da866f 0x34ec0c88cb90861 0x33a416484318816)) (q (w 0x249620988768e6b 0x20443b5492b826a 0x24d6579858c9023 0xd4a49bc0a70929) (w 0x249c3dd43538662 0x293c51d4927871e 0xa9249cc6f119c6 0x125211fc871047e))) (q (q (w 0x1bc46e483d91226 0x17bc590800c87b3 0x9042ff845508b2 0x17fe1888da08483) (w 0xeac09a874d0929 0x15562aa815a9227 0x365249dc50513dd 0x5942ef49419b92)) (q (w 0x169448a89410a0a 0x3845118b3682cb 0x4ec39887e510be 0x7dc49245df8706) (w 0x1b5c41280e11056 0x20ae45988a51256 0x56c009810f00d1 0x148a034c1610696)))) (q (q (q (w 0x57c11c82630072 0x3b439f81090c2a 0x1de43c0806901ca 0x103469487910e92) (w 0xf6442f403985b2 0x22cc1e883cf1192 0x39c15c843080d3 0x6442f81eb104e)) (q (w 0x1a441289c11056 0x39e45985df114a 0x1e341d680130211 0x58439c834b02b6) (w 0x35246ad89f28027 0x1f7201ccd290072 0x1ec440885c705f6 0x1ba41938cff1712))) (q (q (w 0x3940768039075a 0xb240cf82d90026 0xf6446483d113ca 0x128442f851b0e3e) (w 0x39439a401383e2 0xf641a388c90213 0x4c1928a1f00d2 0x212c0f884a110be)) (q (w 0x4e45980e7031e 0x21c447086670481 0x79c1c1813b0e9a 0x1ce41b081c881cf) (w 0x1de411c819c8393 0xb242068d2906c2 0x1ba440887b0833b 0x724076819d075a))))) (q (q (q (q (w 0x1ddc3cb830109d2 0x7c41648eff05b2 0xf64464819d87a2 0x212c0f884a110be) (w 0x1c7c45280e7031e 0x2492073c8c31182 0x64211cc8b31226 0x8e44258eff0572)) (q (w 0xd1c11280190aa6 0xc9446188b3068a 0x4c31580e700d2 0x4e46288b31182) (w 0x217c034c5730cbd 0x25044648557110a 0x14140b28b451096 0x26ac3ca40138026))) (q (q (w 0x39e10780870706 0x12520b2c99510e1 0x6460ff8e910af2 0x21dc2848a3f07e1) (w 0x7ac0ef883710be 0x29fc3e081cb03e6 0x232437880871186 0xdc413789a683ff)) (q (w 0xe0c09981f702d2 0x2f0c1d88af88473 0x20944e080191266 0xdd40ba42418826) (w 0x305c39f85bd01a6 0x114a069c771064a 0x1ae472841758036 0x155c3f1891106ea)))) (q (q (q (w 0x77c4bd8e3d099a 0x217c6f0823910ee 0x32d2131c3831192 0xbbc50b82a30cea) (w 0xe0c13181eb104e 0x3002131c8c90bca 0x34c1a18699189a 0x353c64c878d102a)) (q (w 0x17942f682410782 0x35b452c84110826 0x323c69d40d3864a 0x35b40698b371992) (w 0x98c452832514b2 0x230446281ff03ce 0xcda069c087029e 0x7fe459885f03d6))) (q (q (w 0x184420687a91d1d 0x25ec62382c913ca 0x230443b839503be 0xb242e48bc48483) (w 0x157c32d8d4a84c7 0x131c13189450dde 0x32c499840b06ea 0x104452c80190ad2)) (q (w 0x22941928ce90702 0x62412081ad0472 0x21c06983d103fe 0x22cc45f88c5029e) (w 0x32e460801311ca 0x25ec71e849b0b95 0xae6588858c81a7 0x7c4250885f113e)))))) (q (q (q (q (q (w 0x22fc46280d310ee 0x67417d86cc8763 0xf060f889e50592 0xe0452c8a1f11a1) (w 0xec446483c10232 0x2304065884b03e2 0x22fc462871f11ca 0x1252065c0131166)) (q (w 0x10f41778dbd08e2 0x39c42f83cf03a2 0x25fc43b8413114a 0x19ca1d8c8f10a0a) (w 0xa9416784b10bf2 0x74441382ef0d46 0x79c4bf8b7d10ee 0xe0c073885f0a0a))) (q (q (w 0x21da073c3b1010e 0x2294167c4131dbe 0x32c45980e781ce 0x353c3d68d288763) (w 0x1d1c4f9873f082e 0x339c6228abb01ca 0x21dc23181d70226 0xe21e0cce31272)) (q (w 0xb244f28abb01ca 0xf440eb811319ce 0x24d42ff8ab48073 0xe443b85ad03ce) (w 0x231445f83c11192 0x148426385988073 0x200c26886a70dce 0x102c0728e9f0f46)))) (q (q (q (w 0xe042088a5902ba 0xe408c83250826 0xec442583c11192 0x22cc45f88c50e3e) (w 0xe606585c50026 0xe467a80e71095 0xe645980130196 0x217c2be81eb1771)) (q (w 0xb1c2ab8de112a6 0x139a065c8c11cf2 0x39e4608877072a 0x67442580870471) (w 0x3bf20cec71f114a 0x6419286ef04c6 0x42211cc38119d2 0xe0400c823903e2))) (q (q (w 0x39c0d6819d19d2 0x32c46481ff0312 0x22cc45f88e51182 0x1a1c6ca40e79186) (w 0x2f9a084c2c712f2 0x154c3888299052a 0x2bcc2cf84950fd6 0x6762828029156a)) (q (w 0x212c24a8d6f18bd 0xe0443b8edf1622 0x33a411285530826 0x23240ce88a50a0a) (w 0x230c07385050212 0x231401c86290c56 0x2eca009c0131166 0xe62f282fb08ca))))) (q (q (q (q (w 0x39e6e4830b0cfd 0x58c3f2856d1809 0x2222084c377010e 0x41c1ae4163847a) (w 0x21020cec37702b6 0x4d443288ff025e 0x34ec78082de825f 0x2d2a131c7ad0816)) (q (w 0x2452131c2630e46 0x135a034c5a500d2 0xccc1d4836b04d2 0x1bc434d429586ee) (w 0xbbc02c82a48533 0xefc070843d02c2 0xddc12283a90e26 0x14140148ab48763))) (q (q (w 0x9ac43443c18b4a 0x21c1c787ef038a 0xcde0c7833684d7 0x10c6459885f03d6) (w 0x9ac0b78243131d 0x21c1c7873112ba 0x1164497800c88e3 0x98c77f449b908e)) (q (w 0x179426682fb1d42 0xc2416f426383e2 0xf541e281b98372 0x3a8417d84cd04c6) (w 0x1a2c24d88c30bca 0x146c38f841310ee 0x157c059426383e2 0x67c39189450167)))) (q (q (q (w 0x6e216fc1f11dfe 0xbec26682df07aa 0x230c20685e51d42 0x229436a829510ee) (w 0x63c42581f104c6 0x2314459871f08e2 0x39c46481e70a36 0x2e443b41b98026)) (q (w 0x10c41c7812f0212 0x23240f388b30372 0x126a0dcc01301ce 0x229420988770d16) (w 0x230c00988b3052a 0x98e46281b90c56 0x21a418e82231705 0xe3c0978109054a))) (q (q (w 0x7ac19b81e7010e 0x230c122826310be 0x22cc46081b90c56 0x4c07388c9118a) (w 0x18ac22f883a8213 0x155c1e088c31d62 0x14140348b4501ba 0x39c46481090b4a)) (q (w 0x39e462801303ce 0x294c28780c917d1 0xbec08c8d871576 0x143c0648c2a8213) (w 0x44c6e28abb14a6 0x3962064c53705f6 0x90c0b2412f83d6 0x5a20b2c38f047a))))))) (q (q (q (q (q (q (w 0x9ac0fb82431322 0x21dc1c7808712ba 0x88e0ff88c88373 0x1a6465084a31681) (w 0x154380423d9802 0x1c043838f038a 0x133411e822510d2 0x1bfc3e088c30bca)) (q (w 0x217c0f5812f0446 0x22fc46284130372 0x4c0f3838f010e 0x239446088b3114a) (w 0x1ec11141b981ce 0x6e431588c31002 0x231400988c111ca 0x154434407b81ce))) (q (q (w 0x18ac6a941b9838a 0x6e411282451186 0x14145be875908a2 0x21c0f388c500f6) (w 0xb5a03dc013071e 0x22fc46083951df6 0x141426c87588373 0x1fbc12883ef0372)) (q (w 0xc1c388870f107a 0x21c41528137132a 0x1ec035860902ca 0x4c043838f02c6) (w 0x1ee0f380e71166 0x1c446168253053d 0x440c483ed14a6 0x88c07080590c06)))) (q (q (q (w 0x9141fb815b02be 0x46429b81e71002 0x174a09bc8b303e2 0x3bdc08485610932) (w 0x180c1958375099a 0x56c0af862b0bca 0x7c409b88c30822 0x42608c85371166)) (q (w 0x2e443b85ad1569 0x230428288b30052 0x22643b684948053 0x2e62d68d6f0532) (w 0x1d1c69d83c30f59 0x3a4581841102be 0x217c0f18e0901c6 0x98420988770172))) (q (q (w 0x42446085050052 0x79c45988a50232 0xec2014c8bf0a6e 0x2a4a05cc06b03ce) (w 0x94c1348a9904a2 0x3841bb833306d6 0x1ac461862b033a 0x212c45f85370172)) (q (w 0x39c03d884b0052 0x4e00988b3118a 0x56a014c5cf0bf5 0x172a03dc3471ca6) (w 0x21dc1ca81d9188e 0x26a41b240b99182 0xa8c1128253127a 0x39e1928087054a))))) (q (q (q (q (w 0x12542d786f70e55 0x79c18d8b690fd6 0x42621b84aa81d3 0x17d47698da10929) (w 0x4ec11f413796d2 0x58e1be80871176 0x22ec15282cd0c71 0xc6c28981e7010e)) (q (w 0x3bc073416586fa 0x39e009831b03ce 0x18ac2f285f30f45 0x230c16e841d1192) (w 0x39407483650212 0x7640af815b0022 0x39c425818f0222 0x79c18d813710ee))) (q (q (w 0x229419288c50026 0xe5418140119182 0x3bc4a682a310ee 0x15f412f40e7810e) (w 0xff41f488c91592 0x3a621b871f1676 0x2e40748d8b10bd 0x22fc47280e71096)) (q (w 0xc6c0f388c10022 0x4645288c50026 0x212c54e821510bd 0x1a844648689048e) (w 0x229400885050012 0x4c18d81e7086e 0x58c23b81648023 0x232442f88a91096)))) (q (q (q (w 0x2fb431f88c107d2 0xdf4289801f00a2 0x79c18d8b690022 0xc6c12440118026) (w 0x14242d9822080a3 0x28e43508a87092a 0x3bc43448ac913ee 0x3bcc0188b690da6)) (q (w 0xe2402883e707ea 0x4c00881e70636 0x11cc360843a8023 0xb1452240138d1a) (w 0x21c1c185f70546 0x32028c2710bb6 0x2a240128515008e 0x96523846d0846))) (q (q (w 0x10b2023c13d06e5 0x15fc2ed8b2f0f5e 0x21ac360846d0d02 0x1a041d381e081cf) (w 0xc2c1d3849481d3 0x1fc00641099b92 0x135c256407380e6 0x1a040ca861f04da)) (q (w 0x9b415141378bb6 0x3209ec5db060e 0x214457282b501b2 0x9141fb8d110c02) (w 0x9cc2ed85e91092 0x176c51c80e881b3 0x138a074c31b0d02 0x15343ad4163813a)))))) (q (q (q (q (q (w 0x52c078c01901e2 0x15fa0a5c2390462 0x596008868104e2 0x1884027808116c5) (w 0x65c0cd81c70e22 0x13140fb8013145e 0x1c7c495841310ee 0x176c3408a170446)) (q (w 0x22cc4608165114a 0x2482009c01101d2 0xbbc3c6829d0626 0x3bfc16484110816) (w 0x4c425839f03e2 0x33a41c082250032 0x229450b88c907a2 0x1b5c07488b302ca))) (q (q (w 0x442ed86811182 0x65c08b8e368027 0x23244f282c90d9a 0x31c461845f03e2) (w 0x31cc0ca86211096 0x1be413880511166 0x442ed86811182 0xe02028c013117e)) (q (w 0x23242a88ce90296 0x443038413123a 0x229400988bf1182 0x154442f408180a2) (w 0xc6c48e86491192 0x23040a780811166 0x229400988bf0022 0x225c450408180a2)))) (q (q (q (w 0x15f407680e513ba 0x212c1ab8c9f0232 0x14445283250102 0x23043038013117e) (w 0x63a009c0110bb6 0x4c472805181ce 0x3a4a009c0111182 0x275a040c2250d5e)) (q (w 0x28bc55a81990e22 0x34d42ed86810b5a 0x9c4540862081cf 0x176c3408413114a) (w 0x39c43b890f1166 0xd6a009c0110026 0x1b0c09b84d7052e 0x21ac198826d0d6a))) (q (q (w 0x624139857f08da 0x232401288c103fe 0x176c34080e90212 0x230402880110026) (w 0x9600885db004a 0xddc028c27106d5 0x4f449340e98666 0x294a09bc38f010e)) (q (w 0xd5c301857d1856 0x4646c3815f1576 0x62409b884b03e2 0x104c43b891d0446) (w 0x9445f85db1182 0x4c07488a5086e 0x39c49241378022 0x4c07488a5026e))))) (q (q (q (q (w 0x2dc41ab40e78022 0x243c0e584e51182 0xc6c42586d3172e 0x39c45980310712) (w 0x229401288bf0bb6 0x39e008801301d2 0x21c0b189850909 0x34d406c884b0a0a)) (q (w 0x9407388e519ea 0x4400986810bb6 0x117c5eb872a8027 0x966818767020e) (w 0x14bc35e845f103d 0x74441340d98a56 0xdcc174827c81cf 0x1dba029c0530e5e))) (q (q (w 0xa1449e40e98416 0x17a431b89c8826f 0x52e3f98e4e827b 0x31643af80ff0019) (w 0x39da07fc3790fca 0x23bc0a5845f0d7a 0x169406c81070b4a 0xfdc1c587bc8297)) (q (w 0x52e317814a82cb 0x24f20cac05f13e5 0x46c002822b015e 0xc9408f8d0304b6) (w 0x54c3ba8c2e800b 0x26e208dc0af07d6 0x3c353850f1dca 0x26541ba85210a4a)))) (q (q (q (w 0x29c43db411f820e 0x6662d9849482a7 0x23e2d9817d011d 0x67642f88f51be5) (w 0xd8c2de8e7d0521 0x2644577800c8373 0x7ac21e41e190ee 0x101a10ac3cf1182)) (q (w 0x1b0473a422186fe 0x1534618423990d6 0x104420587891c76 0x10f44f4870c847f) (w 0x97e162824e8493 0x246c2c4863d0aed 0x2d8a130c5050d02 0xc946fb426380ea))) (q (q (w 0x1c34161870884d7 0x9ce1e48b2a84db 0x39e408486890c75 0xa563d788dc8213) (w 0x191214cc7c70f19 0x190441b42a38cce 0x3fc64983d105af 0x254c11188c90276)) (q (w 0x10dc00988c1114a 0x34a40ca815e81ff 0x2c2449441959a92 0xdc40fc833b06d2) (w 0x65443b814715c2 0xbbc41b80e50a12 0xb244f2864100f6 0x1b5c1e88ce5074a)))))))) (q (q (q (q (q (q (q (w 0x4c4a988c9086e 0x2b7a03dc84b03e2 0x344c0628d4904ba 0x299c03389fb0522) (w 0x3522062c2fd1b12 0x9760b0815b00ca 0xa3400682531d0d 0x3cc11d824d0186)) (q (w 0x10f41df8d1306b6 0x3842f6833307ee 0xd8435284cc81e7 0x121c05942df928a) (w 0x974079843905be 0x17b46cf875b0eea 0x133c206851b002e 0x10f2059c41703e2))) (q (q (w 0x154a079c2f707aa 0x38ac0fc819b0496 0x2cc41b8877028e 0x10dc1118189018a) (w 0x254c46481f101e6 0x4c28d8017114a 0x212c21b822300f6 0x230407f88a512a6)) (q (w 0x28cc6ae407b918a 0x8541e9855b05b6 0xc2c163885f1186 0x77c00988c907b2) (w 0xb7a062c5571182 0x1c9c4a283d11466 0x10340ef84cf082e 0x3fe00981df01e6)))) (q (q (q (w 0x97467280e50329 0x212c0ef80f30166 0x311c062854701fe 0x16bc0ef84950b9a) (w 0x1ec2be84c50b6a 0x231446080130e3e 0x1b14029407b914a 0x4c295852f0d7a)) (q (w 0x129c14140538276 0x1a7c20688c30cea 0x39c17782f10fd6 0xf64185866910be) (w 0x13ec24b80131192 0x20140ba834a8167 0x1f2441788c3045a 0x10f441b81770106))) (q (q (w 0x1c9c24b83d10c82 0x77c24a80b3081a 0x1d3402984c50b6a 0x229403d818f0276) (w 0x231446080130e3e 0x21dc09a80d880a7 0x2ce009807b8826 0x104420583d109d5)) (q (w 0xa34032823e818b 0x1eca06cc25b18fa 0x10e40cf82df0abe 0x31400b85ed01b2) (w 0x96c38f840b0822 0x212c00981f101e6 0x146c4a988c90166 0x31620984c48167))))) (q (q (q (q (w 0x2312059c71f0166 0x63c062801300f6 0x230438f80530166 0x239c0604053918a) (w 0x140c72380a302f2 0x71c54781c3012a 0x7e4099819113f2 0x3cc178869680f7)) (q (w 0x25642581f11dfe 0x904320883700f6 0x232445f88c507a2 0x239446089530446) (w 0x28e21b801300a6 0x18241ae8395023d 0xd32059c8c106f2 0x1eec2f188c30c8e))) (q (q (w 0x30616a8cdb1d42 0x59c584806d0019 0xbbc0fc85090952 0xf14320843d106e) (w 0x34c05c80c1075a 0x165407980b31096 0x22fc462871f0146 0x22944a982231192)) (q (w 0x4c02988e51182 0xd042a0406d886e 0x8b44b987a7047a 0xb1c4618cbf0bca) (w 0x246462385570f52 0x28e46480131772 0x662060c1330321 0x77c42f8877113e)))) (q (q (q (w 0x15f46de80a303d6 0x2f7c20040a39192 0x285c05186890b2a 0x28e2be88c51192) (w 0xf4448c819f1de9 0x34723826281a7 0x9f41b9833b0672 0x7c4425811f07f6)) (q (w 0x140c048878301a6 0x20dc24a81f9092e 0x90432085b30b76 0x7fc2be88c507a2) (w 0x22fc452806d0146 0x239421b80131182 0x2c145a840d380a6 0x20cc6158cc30e86))) (q (q (w 0x212a06cc7a9091a 0x311c2ac80d90166 0x34c2ca8bb91232 0x2294036857d0146) (w 0x239445f88c51182 0x230a036c01300a6 0x28e0098c0d0196 0xef407c81830929)) (q (w 0x87431d8b11066a 0x1bc456480a31286 0x1b42098877118a 0xe02059c053117e) (w 0x3764674826b01e2 0xbf40318c7c8197 0x70c0bc81e1106e 0x361c42581f71322)))))) (q (q (q (q (q (w 0x21dc12d800f015e 0x30b40798d3b0e7e 0x4c2098a5904b6 0x28403a864281a7) (w 0x257404781e100eb 0x20dc42587330952 0x34c0e581f303e2 0x232411181890196)) (q (w 0x96c61684370166 0x1b42098877118a 0x239445f80131182 0x391c16b40a180a6) (w 0x3e431283bf07de 0x28c40089431186 0x13ec46080130cd2 0x15643d487d48147))) (q (q (w 0x3cc5dc89191a76 0x20dc04181668167 0x7dc06580b303e6 0x28c46482230a8e) (w 0x1254425849709f6 0x15f42d985bb190a 0x104c61688770142 0x22fc472806d04b6)) (q (w 0x4c21b88c500a6 0x1b60d880539182 0x7c443b807b1095 0x1b445f40a183be) (w 0x311c341836080db 0x21dc1ca87c3081a 0x212c0aa807b0dc6 0xb244f282f10d2e)))) (q (q (q (w 0x20dc03684370446 0x247446483d10c82 0x28400988c100a6 0x23241e88641106e) (w 0x2304029891d0446 0x552050c4370026 0xde44ae8a7904a2 0x232443b83cb1096)) (q (w 0x28e19988c1123a 0x340808e3f139d 0x1acc35e833109b6 0x28c3978279032e) (w 0x1a0403680a10666 0x14c48e82230312 0xe5a050c4371182 0x18f4461869d0cb2))) (q (q (w 0x10f428182ef1792 0x16d42d781df092a 0x14c340871f098a 0x23041e88641106e) (w 0x28d43b540a38026 0x2514341880d097e 0x311c2e8840d1b3e 0x69a059c3d1033e)) (q (w 0x1ce404880e1160e 0x2cc43b83ad0182 0xbc434b884b0416 0x10f42ab84e505de) (w 0x1c7c16485cd0ba2 0x190441b857d114a 0x154a059c01307a2 0x1a0c4618c7306aa))))) (q (q (q (q (w 0x2d8a065c497117e 0x30406582ef0106 0x77c0f888771096 0x28c45f80b30396) (w 0x23241e88641106e 0x2304029891d0446 0x229405084370026 0x14b4393884a8167)) (q (w 0x5b2060c013117e 0x20dc1058a0f1326 0x257453c84d719ba 0xf2c42583790132) (w 0x23040608333081a 0x299c0d98a528197 0x1ccc18c40d385fa 0x30ac06988370ad6))) (q (q (w 0x9e442583311066 0x3cc06588770c12 0x311c2ab85590182 0x1ac46185cd0ba2) (w 0x15f405980db0666 0x232411181890142 0x23040098437123a 0x28645280530d02)) (q (w 0x2840c7823911c9 0x28602988c1114a 0x1a0438f80c5136d 0x2034371876a8167) (w 0x9ac116854d02aa 0x2cc46480a319d2 0x28e00980a100a6 0x230c2448ed118e5)))) (q (q (q (w 0x33a4135822d0456 0x28c45f891d1192 0x28e00980a100a6 0x1c7c45f80c500d9) (w 0x16146f5406d8142 0x1e340dc83750faa 0x13a41e284111a76 0x2ce07982fd0c82)) (q (w 0x12a403a895b0019 0x7dc4ae808f0e66 0x7cc059407590ee 0x212c31e8356811f) (w 0x69203ac41300ea 0x2f426b8331037a 0x140c0488783008a 0x1d42d985bb092a))) (q (q (w 0x23c41b81f90e66 0x247446482230312 0x28c036841310ee 0x14c4608013086e) (w 0x1b0414a40458142 0x18f42bf886b08da 0x1140c788e5042e 0x11646080530d02)) (q (w 0xc9c07382f1094d 0xefc6f08cad10be 0x2d7432c84a30e32 0xb1c4618c0b045a) (w 0x338c04e88771b2a 0x14e00980451192 0x339417880030329 0x309c42581d713ca))))))) (q (q (q (q (q (q (w 0x4c0228703106e 0x20e4298400387a2 0x29440a386bd1c0e 0xabc15b800310ee) (w 0x11400985a50c32 0x112001c8c500a6 0x1c0c41b806d97f6 0xa244f240758026)) (q (w 0x44c62281d7175e 0x1fac461408f87a2 0xf444f282ef0d06 0xe1442f4091892e) (w 0x167c24a809103a2 0x23c42580750b52 0x4c0228703106e 0x1d645f805307a2))) (q (q (w 0x155c1248c71135d 0x1b8c49a870d09fe 0x1d443b85ad14a2 0x11402983d10006) (w 0x58a001c8c50026 0x344c6a4405391e2 0x1d617e8a670cde 0x2b340ca80e304b9)) (q (w 0x2b8443b806910be 0x1b5c393884b0746 0x165446480f30666 0x114009800300a6) (w 0x83c61e857a811f 0x1c0c03a80dd1096 0x2460098045086e 0x2c0c28784c70191)))) (q (q (q (w 0x3a843c6879113e6 0x20cc55d82a31186 0x1b4425811319ce 0x10340488837062e) (w 0x4c46280f3008a 0xbac41b406d917e 0x217c06e85170e1a 0x294437189351132)) (q (w 0x2ad4047806d10ee 0x23242ca8013086e 0x1b6022800300a6 0xde4047c99506b9) (w 0x1d406e884b11ee 0x1d643b84370e06 0x3a41da81870f3d 0x2462b9895d1752))) (q (q (w 0xdac4ca80ad0f55 0x37421e82ef06ba 0x10dc1bc82190122 0x278c77540918666) (w 0x212c08985931856 0x13fc03a88370122 0x22fc43b8495092e 0x16a42d285ad0b3e)) (q (w 0x2324079806d0afa 0x2314001859500a6 0x1a7a001c013008a 0x55418b86e31cfe) (w 0x230a036c681156a 0x22fc24b84c90d06 0x1b42d485a5092a 0xf4438188370a16))))) (q (q (q (q (w 0x21dc69a86810026 0xc48e88c919e2 0xa036c045114a 0x652050c8a50eaa) (w 0x212c0898c2b1576 0x3cc03a88370122 0x169424a88bf09fe 0x1ac050857d0b52)) (q (w 0x21dc48e88c900da 0x22940018d3519e2 0x112001c013008a 0x1b600980030296) (w 0x46472786751615 0x1b445f8edf1096 0x4c022841310ee 0x104c001406d8006))) (q (q (w 0xc58588768007 0x11403688c50d02 0x20dc17e80e68007 0x212c2828eb3033a) (w 0x27443b8cf51b2a 0x4c67180531bde 0x2882029c003008a 0x1a42ab884b18be)) (q (w 0x1a62858b45184e 0x125411285531185 0x15242d48d510a8a 0x212c7598bfb0aae) (w 0x1c0c41b806919ea 0x2324001804507a2 0xdaa034c01300a6 0x212c1d1875f04fa)))) (q (q (q (w 0x169430c8727055e 0xccc02280130dae 0x145c42f406d80d2 0x2fec5158837041e) (w 0x1254641808e80eb 0xde403a85a90b3e 0x1a40368cf51096 0x14c4648003008a)) (q (w 0x33d442540538026 0x19d427f889b12fe 0x21dc2d68b0b126a 0xc02288c500a6) (w 0x2162029c04504c2 0x212a034c0130b4a 0x1140348cf5059e 0xe02988a50006))) (q (q (w 0x11400182611189 0x2b472289e48007 0x147a022c1ad03be 0x6442be833f0102) (w 0x11443b813300f6 0x18a44d380830416 0x11ac22f8cf918e6 0x142421b82231a3e)) (q (w 0x23241e88641106e 0x2f2445f80db123a 0x18bc46286311186 0xf4404a80130006) (w 0x22fc06d891d1192 0x231431888c31792 0x11600980030c5e 0x284424a84fb1dd9)))))) (q (q (q (q (q (w 0x9ec171841310ee 0x1a043148045114a 0x347c2358cf918e6 0x18bc46286311186) (w 0x1252022c0130006 0x14e3408d350992 0x14c46088e50089 0x230c68f8bc908d6)) (q (w 0xc3178631118a 0x2e4c42f40038026 0xda41f488c90afa 0x318c13a8bed00aa) (w 0x5fc204839910ee 0x22cc00982210276 0x34c446740458006 0x2ffc0ec8acd02c2))) (q (q (w 0x19d443b885f18be 0x285c57383d91186 0xc00988c10896 0x230c0878cbc80a7) (w 0x125c3f589fb00ce 0x1bdc62a8495106e 0x1cac18a83f90d0e 0x22cc0098ab50e5a)) (q (w 0x93a02ac1d90006 0x1994249806d8126 0x304a03ac6470aa6 0x1d44618c0b1466) (w 0x174424a855709ca 0x16d42d78c470b9a 0x133c67280550afa 0x22a442f83b903b2)))) (q (q (q (w 0x230438f80531192 0x1dc00980031166 0x231446080451096 0x17f2022c0031166) (w 0xad411282d10c8e 0x1ae419c83450efa 0x386c46183230d7e 0x4c08f801d18c6)) (q (w 0x23241df803106fe 0x7600188b317da 0x742be8d430729 0xc459837f0812) (w 0x11445f88c51182 0x317c6df8836803b 0x14e5f68bfd05e6 0x11543238bad0555))) (q (q (w 0x2cea02ac4fb0fd6 0x1a0c3ed83bf05de 0x39ac02a88c31816 0x217c04f857d1856) (w 0x18bc02988c91152 0x4c00188b3118a 0x1472029c497117e 0x14c23c84e10376)) (q (w 0x2e45888ed3092a 0x11445f801d1096 0xc45988c51182 0x142628024803b) (w 0x146c317814f0062 0x4c38f8211056e 0x1312022c0031166 0x1c7c1928025019a))))) (q (q (q (q (w 0x36fc309402584b6 0xcb4088811b10ee 0x9400b83e70bda 0x146c10880451096) (w 0xc459862f0e3e 0x21da012c01304b6 0x230c0908b610572 0x22cc0188c0d1a06)) (q (w 0x4c12d862f0006 0x32145ea8e4e80a7 0x22fc029884b0232 0x74452825b004a) (w 0x230400988c50c5e 0xc45982f9003b 0x15658882a0804b 0x1bdc02a8ad90b7d))) (q (q (w 0x22cc3aa87290d76 0x9400e86810006 0x11402988be803b 0x4c0a588c4804b) (w 0x32145ea858280ab 0x212c02a88bf0232 0x18bc452825b004a 0x7c00e8013118a)) (q (w 0x3644001801d1166 0x7600188b3003a 0x960bf8c65050d 0x63c01280451149) (w 0x22cc00e88e51182 0x2312012c0130006 0x22cc472802505f2 0x212a012c01d0006)))) (q (q (q (w 0x1a445f8cf500a6 0x4c012862f003a 0xc45988c51246 0x22cc0128d91004a) (w 0xaf438540038006 0x7618989dc8027 0x9615480b11989 0x57c072810f0891)) (q (w 0x1212022c1d902c2 0x36c4412405383ce 0x24dc05f4055927a 0x12da034c1f916c6) (w 0x125203ac0ef0402 0xc745b1806909ee 0x834077844480d3 0x206214894480f7))) (q (q (w 0x23e1a38db30691 0x10d41918253016d 0x1e3c09440919bee 0x1a60fc80688127) (w 0x1caa04ac3670dc1 0xd9c4528413098a 0x232c3ab86b30dc2 0xdb204ec8c7076e)) (q (w 0xd9c41f81470d72 0x106c43b8415114a 0x201204ec8c7013a 0x1a2413e409f88a2) (w 0x11ec394852706e6 0x16bc24a84fb013e 0x1ae447682870e56 0x19443ab86b30d6e))))))))) (q (q (q (q (q (q (q (q (w 0x34040c283d10c5a 0x106c20988cb114a 0x1d5c359872a813f 0x28e43b80a18b72) (w 0x2b63728cf31bc9 0x1994036ce0f00d9 0x2b446184550aa6 0x15f42db849509f6)) (q (w 0x20dc17e89e4815b 0x14bc00685ef0c3a 0x194405681450a02 0x105445281470b62) (w 0x27c43b80a31196 0x1bfc0f88efb109e 0x2742af8559118e 0x3abc494409d8aae))) (q (q (w 0x7dc09a88650256 0x232c2098877098a 0x212c0a688a5082a 0x27637f809d1df6) (w 0x198c6888de30929 0x11540368552813f 0x231c75588c880db 0x167459a409d813a)) (q (w 0x2b620a88ca8147 0x2802059c41b0efd 0x386c1b8867104d2 0x175c51b80a28173) (w 0x2cc2eb40a38b4a 0x28a42ce849509fe 0x28c46588c10a36 0xf7c04e85571182)))) (q (q (q (w 0x17040fd8894813b 0x27446340a387fa 0x2f60fd8654813b 0x280205fc37d14c1) (w 0x2f40a3830f060a 0xf6c3c640bd86fa 0xf4448040c18792 0x3264828a4c818b)) (q (w 0x1fc15282cd16f9 0x2c4a065c1e7001a 0x3367468bf90bde 0x1a4433683110d39) (w 0xe0c36e82691402 0xeac09a81e7010e 0x154c03e882c81a7 0x2b6206cc647105e))) (q (q (w 0x4ec73a854f0d82 0x62c1f440dd88da 0x38e2f4863302f6 0x123c4f084ef0e6d) (w 0x51c05c40e78c7a 0x95c16c82908173 0x3c61b3840281d3 0x231a07cc3871149)) (q (w 0x31446540ff87be 0x27407f8eab1192 0x151446140c5918e 0x22941b388c907a2) (w 0x3aac04e80ff124a 0x28432886e10136 0x124204dc8c7018a 0x221c054409d864a))))) (q (q (q (q (w 0x4641928a728143 0x40657c87a2818b 0x356a087c1fb089d 0xc7c222411183de) (w 0x24043fa870a8227 0x9c46d6411b8dca 0x4ae030873e8243 0x33320a5c0611c69)) (q (w 0x16c0a5414d8f5a 0x107c23083448297 0xdc208ec325023a 0x1ba0aac38304e2) (w 0x35c0a9412d825a 0x4cc1bf8d25177e 0xd1440e834881af 0x58e191890682a7))) (q (q (w 0x9ca0b3c2d30b99 0xdd44dc41758ab2 0xc9408c8cb302ba 0x5ee2c385351856) (w 0x212a0bfc1510a49 0x26c45f40f981f2 0x222c7818ba28307 0x23220c3c5870a6a)) (q (w 0x28fc13f40098012 0xcbc241418b853e 0x65620a80fe8323 0x65e0c181191589) (w 0x22dc39e81b71c01 0x317c49281998d92 0x232446088cb032e 0x65e463819501fe)))) (q (q (q (w 0x15f42c28d811569 0x125424b89b913ce 0x3942088b111da6 0x2b142058a2501da) (w 0x2304465892503e2 0x46407f8197118a 0x231c0c28183032a 0x65e29a88c0832b)) (q (w 0x60c0cb81951149 0x105427a88ca832b 0x65407f88c7076e 0x231c1db8095114a) (w 0x65620a88a4812b 0x7320cdc419101d 0x6760f888331cd2 0x60c04a853501fe))) (q (q (w 0x21dc535885e833f 0x2324116841b1d4a 0x351459284fd1186 0x61432888c10a0a) (w 0x67c38f88c7012a 0x1e423f419f81fe 0x115418b8477049e 0x12543f582370aa6)) (q (w 0x61404d8b111da6 0x14244638651012a 0x6960cf88ca80f3 0x69e2af89b90e39) (w 0xf3c35182ef0879 0x125442f84fb0cd2 0x7c47698199116e 0x231c32881a501fe)))))) (q (q (q (q (q (w 0x24446de81b68333 0x21dc5dd885f1bc2 0x6940c186c90332 0x1df41904199918e) (w 0x154c12c82c50d76 0x25436580790fd6 0x2c4424a80ff086e 0x1e9a03cc8c71da6)) (q (w 0x1e4461862d1066 0x3b4c5888495092e 0xf4446381a5109a 0x2324454885f03e2) (w 0x60c04a80ff0332 0x39a40d385cc80f3 0x339403c8877072a 0x7c40cc88c9144a))) (q (q (w 0x213407f80950b8a 0x261a03cc183118e 0x2df424188370426 0x2ac622805900ce) (w 0x232452883d110ee 0x1b64592822d0d66 0x194446085051a02 0x2540c180791196)) (q (w 0x1e607f819f118e 0x14140c28e051009 0x2134680862d045a 0x65c46483d1012a) (w 0x1e43288b250136 0x1e607f88c70306 0x1e4463839b1095 0x230c04e88c8812b)))) (q (q (q (w 0x194407c8d45164a 0x231c02580951166 0x6fc64f407980f2 0x332c00e409580f2) (w 0x51c326401d8f1a 0x9cc5e28b1c8137 0x76c43b409d864a 0x26c42b40ab90be)) (q (w 0xa6204dc86710b6 0x1f9c1a340f98e72 0x12945e5881281ff 0x232a0c1ccc5095e) (w 0x66603c81858006 0x11d20cfc0031161 0xa7401183510d86 0x176c18d837d0536))) (q (q (w 0xc471402384e2 0x150c2458e56834b 0xb844da41a78fae 0x3b943b285590986) (w 0x1b942c78b3d1d8a 0x6c65e985c6835b 0x6e61ed865d194d 0x6ee40d849f1ca9)) (q (w 0x6f61f087390151 0x218c138816306d5 0xb54770810f11aa 0x1fd4139410f86fa) (w 0x1e1c4604163998a 0x70e0018882837f 0x32ba0e8c0031179 0x6c401241db864a))))) (q (q (q (q (w 0x1ec466282730ab2 0x2fc42f4025864e 0x35cc24a40bf914a 0xf6c16080fe8363) (w 0x209415f893c81ff 0x78633a882283bf 0x1e4372861b18a5 0xb6416e889c83f3)) (q (w 0xc9404741ff80f2 0xc9c1e38346811f 0x84601a81608417 0x56a109c0eb1582) (w 0x2446042118422 0x58410885288013 0x9c4452421582b6 0x86600188da842f))) (q (q (w 0x87603c85390011 0x21dc23681470a5d 0x230467a877f114a 0xe7430242218a72) (w 0x7941058213143e 0x84c20f80548427 0x6dc0514055884a 0x109c02a887718de)) (q (w 0xc6c01188a51b96 0x232446288bf1166 0x15604280688047 0x1e40c280230011) (w 0x10140db87168047 0x48417686bb0d6a 0x21dc1388635028e 0x11b42ed88a510be)))) (q (q (q (w 0xc446d08b0080d3 0x51c09082ed0b36 0x1a4457888104e2 0x231445f85db08da) (w 0x1a638384150836 0x247c628868507e1 0x66403480228147 0x254409f821e8047)) (q (w 0x21403985e10146 0x342475887371742 0x176c2368505069e 0x10dc03c85391182) (w 0x2314464807919ea 0x2292011c023043a 0x271c2ee40698baa 0x21dc42f831b17fa))) (q (q (w 0xac45240a39166 0x1a4461413f9166 0x8c3dc88c880d3 0x105421380a28047) (w 0xc0ef80eb1196 0x7b405540a380f2 0x8c05188c48427 0x26e04d885c8147)) (q (w 0x87e03c8003027d 0x21dc6b68323016d 0x106c03488a5042e 0x8c462846d043e) (w 0x1e400188cb0146 0x31c45f40239192 0x23240118069918a 0x21dc0fd84b68047))))))) (q (q (q (q (q (q (w 0xe8460a8c6f1166 0x1e421386d706be 0x66420a8023118a 0x31e01f828a8147) (w 0x1c842e88bf10b99 0x316c2f386b10dd6 0xd40e6832901a2 0x10bc383815b02c2)) (q (w 0xd60f880bb0fee 0x27e3678aed013d 0x230c1168631051d 0x10140af803f013e) (w 0x7340a387bf00be 0xd40728c6f10ee 0xe940f8841b114a 0x8c10f86d7086e))) (q (q (w 0xd603c80a3118a 0x230441b88f51841 0x1c1c533803f90be 0x57c06381cc813f) (w 0x19c0f682fd15b6 0xd404f80e5007e 0x28c011821f0e0e 0x231420d82208047)) (q (w 0x146c03c8023043a 0x1e400188cb0146 0x3092011c0691192 0x1e408c89dd026e) (w 0x1e429b819c806b 0x8e01188c8807f 0x4540858a1f1375 0x2b0c0f2820b03be)))) (q (q (q (w 0x1a603c853901d6 0x107c0ed408f811e 0x1e741738231011e 0xc94212862b0bca) (w 0x1a442f408f80f2 0x2cec43e4069884a 0x23c18d83fd16d6 0x8c21380691166)) (q (w 0x1a603c80031196 0x23e45280bd10ed 0x232a034c069043d 0x1e4001862f071a) (w 0x1a60118069043e 0x1e404fc0030159 0x179426680388147 0x4a403083291b4e))) (q (q (w 0x1f443bc8781042a 0x1e443c6874b0e82 0x1e640ad81610422 0x7c403c853911a6) (w 0x1866a7814c8073 0x17bc166851514ed 0xa412c8b27092a 0xcc088878f0bc6)) (q (w 0x14e420c80610e7e 0x242436781e700f2 0x18439f82fb1186 0x21dc4e38055106e) (w 0x3b40728c6f114a 0x146c0f884190072 0x1e405185390836 0x29da014c02300d2))))) (q (q (q (q (w 0x154c36084950bde 0x14442954039964e 0x2dc36186c504b2 0x271c01c80b9052e) (w 0x217c43b86cf028e 0x18a431588c3114a 0x14e4383841b0052 0x1e401180690146)) (q (w 0xa603c80031196 0x20dc02c8e5f00c1 0x117c0f380550906 0x139429d850d138a) (w 0x2fd461585d102ce 0x106445f858711f6 0x21dc383885f03e2 0x1a403c85390836))) (q (q (w 0x1e40c280290046 0x18bc5ec84ec8053 0x271c01c40a380f2 0x217c46188770c8e) (w 0x28c112822d114a 0x10540f887070836 0xa403480230a72 0xfc45f40a380f2)) (q (w 0x66401480690146 0x52c04981588053 0xca466686d10e82 0x106c10588270d5a) (w 0x78c25d81e9166e 0x1054004403f81d6 0x24e0eb821280d3 0x217c0da81fd1275)))) (q (q (q (w 0xfc051c8c111ea 0x8c01480090a36 0x844086812a807f 0x2b629b815b02c2) (w 0x39439f81171ab5 0x24c03080ad01da 0x14dc20d87070156 0x1e44608009117e)) (q (w 0xa401f80090832 0x10fc45c8978807f 0x230c4528505019a 0x181c1e788251182) (w 0x18a438f80290012 0x8c03c803f0c56 0xc1c6b3406181d6 0x217c46180cd0173))) (q (q (w 0x18a401488c100c2 0x8c03c803f0c56 0x217c05c8d0a80c3 0x230446188bf0ef6) (w 0x1e401f862b00c2 0xfe01180290012 0x370c356805f0ec5 0x3ac1e781e3166e)) (q (w 0x28c030c0790c5e 0x2aa051c0090a32 0xa42055c8c10836 0x7b417e81591062) (w 0x146403080ab00ce 0x243178415114a 0x24c34940ab80f2 0x2ac0728cf5117e)))))) (q (q (q (q (q (w 0x2304004851900c2 0xfc1d280790146 0xa400484370dae 0x260cc80790046) (w 0x2322011cb090019 0x335c39240098012 0x8a014c67904ae 0x8e102831f08b6)) (q (w 0x3e4189803713b9 0x20940608739003a 0x305c0d387de807f 0xab440c803f0002) (w 0xf8439c80c10f12 0x1b942128825064a 0x600480790a72 0x22fa01fc09b10c1))) (q (q (w 0xfc047c8b3011e 0x244548001007f 0x178c0d386b08003 0x20644ee82530c46) (w 0x1e342ed846d022a 0x22fc00e8789055a 0x36ac20f8425118a 0x3b400486e5064a)) (q (w 0x22a401f800101ca 0x14e400481ad0012 0x5fc5fa400180f2 0x762c3853919d6) (w 0x744da81750855 0x3b845ed8ee5037a 0x41e580950b0e 0x1e429c80090dca)))) (q (q (q (w 0x1e429c80090f0e 0xfe001886c8003 0x8a000c0010331 0x14240c540238a12) (w 0x20dc18d808508b6 0x7bc0f388b310ee 0x24f42aa82250396 0xd7c30381db0f1a)) (q (w 0x107c6d58425084e 0x1e40c280790a72 0xf8402d8e5c8127 0x204022848d16a2) (w 0x3b1421084cf0abe 0x16e0ec84430b1e 0x96139855f0049 0x24c04788a910bd))) (q (q (w 0x32dc02d80010012 0x403c85390dca 0x16e03c81850012 0x66403c85390f0d) (w 0x240202dc00900b6 0x27cc24680c10ab2 0x5ec0de80ed1cba 0x1e1c1e58c2b1dca)) (q (w 0x23ec65b8ee10b0e 0x20603c85390dca 0x387a047c079030a 0x1ea42e840938abe) (w 0x1aa45e040958b0a 0x4047805a8137 0x224443b40018012 0x2304047c8b300b7))))) (q (q (q (q (w 0x43a051c001117e 0x22d443d88a70636 0x7c6af8a2a8157 0x221c2be80ab1166) (w 0x61403c8c9f037a 0x146c10440ab80f2 0x2fc45940b980f2 0x2d40fa40bd9182)) (q (w 0x1e6c3b9808b05fe 0x159c3fd87ff0ea2 0x1c2c0b184a50982 0x149426880c5163a) (w 0x10c0af853f0d4e 0xdc01e809d178e 0x2e44ee82dd0f0a 0x39405e83250232))) (q (q (w 0x2405580ed01d6 0x1e405185370002 0x107c0ae8100806f 0x46430684251b56) (w 0x1b9403c8537064a 0x10e49188b2807b 0x22e4ff865b1731 0xf403c80431181)) (q (w 0x2405180370332 0x109c02140378002 0xdc00080791182 0x119a01bc079030a) (w 0x14345d5851f022e 0x48201ec48b0b22 0x21402b808d1af6 0x19ec6668837056e)))) (q (q (q (w 0x21dc4528bcb0bb6 0x105420d885f118a 0xf444808ca7094a 0x159a02bc0790a6e) (w 0x1e4c3e987ff007a 0x106402b88d301fe 0xf444808ca7094a 0x6fa02bc0790a6e)) (q (w 0x15a042c0790a6e 0x1e429b80850e0e 0x2400080370332 0x19ec02a883680af) (w 0x21dc08d8bcb0a76 0x12940e7841b10be 0x14dc1e88901194e 0x202a02ac0eb00f2))) (q (q (w 0x1e429b85911cd6 0xd2c1b08235128a 0x73c20c88d301fe 0xf444808ca7094a) (w 0x66402a80790a6e 0x2401b800100ae 0x51c61e80c880ab 0x1dfc43b88a503fa)) (q (w 0x15e20a885f117e 0xdc02a841b01d6 0x44608079030a 0x23620d8056810b) (w 0x32427c845700a5 0x5140a38073001a 0x22fc3bf887718b2 0x106c1e88825114a)))))))) (q (q (q (q (w 0x2401b808500aa 0x60cc80011182 0x884462841900c1 0x209420d80790e0e) (w 0xde04683d101d6 0xdc459805b117d 0x3e4142812680a7 0x24029800080ab)) (q (w 0x1e401b804280a7 0x240008053084e 0x109402a893c806f 0x14e19288551b56) (w 0x1165a880670089 0x7fc0dc87b10151 0x15f40504055845a 0x20dc01181791d7e))) (q (q (w 0x21dc07f87391b7e 0x22cc454885f114a 0x162c012405b8f0e 0x3062030c7650152) (w 0x13439f89010686 0x18bc07280ed0f22 0x231465b802500f2 0x1b94030867517a2)) (q (w 0x1e1c02a88c3117e 0xeec0d4402581ca 0x9dc1f482b51bae 0x155c31780b7118a) (w 0x37dc04d80910646 0x7ec0a38079056e 0x50401188f280c3 0x19d43b2857d038e)))) (q (q (q (w 0x11b42f48bd11d9e 0x19e32381fb028e 0x1ab402f83431779 0x95c66d80e9051a) (w 0x19c462862f0052 0x18401283b305b2 0x230c02d80e101ca 0x21dc452885f1166)) (q (w 0x22a43728055117e 0x446080790f0e 0x1e401b80fd0012 0x1e3458a8052804b) (w 0x3f42128dab083e 0x130c022402980f2 0x163c762855f0ab2 0x9446080458886))) (q (q (w 0xdc07e80010052 0x1e2012c0790012 0xf440cd4029808a 0x11607f81c8806f) (w 0x14dc67080ff006d 0x33b408d405380f2 0x3c340a886af1756 0x14c5e581830176)) (q (w 0x1f0c20c8707094a 0x1b9402183d11202 0x1e410485370b8a 0x9400080090a36) (w 0xb7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,83566440808473),(1,2089081),(2,2109625640421801014704750918361112),(4,83571205644313),(5,85771907293237),(8,140203168571432),(9,309521885748597496509037510705),(10,9334921762551475134516),(11,8412152194057900466201),(14,314474553374898509821711163413),(15,123708011634809),(17,869282149794201745),(18,684616968120475673),(19,66800826099900788803485832),(20,314474552489414243192758591513),(21,1144053406526529657),(23,97927455969281793736343561),(24,12953264180),(26,3209981195944777162772),(27,314474551308664991540586905606),(28,626467786025530756278613475487),(29,3246874677494522519559),(30,98532140231004195641810969),(31,85770363674652),(33,123703178821686),(34,37782621554081212985098260),(35,824256599485046931),(37,2040001),(38,314474553005990655443782287404),(39,113260906021007),(40,1040432681274720296),(41,314474552120375778927137988628),(42,314474552636880109941939314718),(43,8301606837605336596508),(45,1013393487565332505),(52,69827310649399),(53,100609676443681),(54,584376917663376681137812709417),(55,84122438541352),(58,1139516819268378664),(59,106115153993780),(60,983093),(61,7121289985949393166376),(63,9195003944),(64,38388006922706997456838681),(67,10268778536),(68,1022374296796299300),(69,4612235514763444789325),(71,123709487054878),(73,1837537373954220110),(74,31435871776157090915672096),(76,1040432129505288244),(79,8120705079),(82,139104194699489),(86,122408203739877803095654417),(87,468396903785209861),(88,4021840617514677665836),(89,1013432520228388929),(91,968374537145335967),(93,14905541204447678767136),(100,123709488201878),(101,8301863592267556634664),(103,4095636594410358423596),(105,5152301556733033135768576334176296),(106,85770296369245),(107,62266800977612557794877584),(108,76775276079239883865366569),(109,127008962437172),(110,76775312950215532719882393),(111,7748474770410060284051),(113,69823915560825937881964697),(115,15503843526),(119,106115288473640),(120,136904567087144),(121,562985690569449504),(123,84122639949876),(126,123153423212569),(130,702643465285042229),(132,1148557008570081332),(137,869298094524858513),(142,314463066328920223973724463127),(143,3712059812761838854341239092478039),(145,391843407506776071),(150,824242854582886440),(151,4464548965035184496669),(152,6789122482486937550983),(158,139103724937421),(159,1144053401693716534),(164,968374534258720808),(169,1955580077085764591622),(170,1040432129505411112),(171,38386715538020300755419180),(178,8449410521610939695156),(179,307038449662293221140074856476),(185,139103590695108),(187,1819489987478298665),(192,8080498149338322731155),(194,1032313),(195,38387195238940656766492694),(199,83571004678233),(200,1044958822568034440),(201,16442687540),(202,12214853697),(203,123151275712537),(204,1032245),(205,314456417236903331365870796806),(207,100064014835766),(209,828750302635139124),(210,138546921832569),(216,8302025744947778683039),(217,3837377657284981891077),(218,10604240961),(219,139103053660317),(220,572025878931218477),(221,119688342164338246664437836),(222,314474551271776011940933124116),(224,932333094467485846),(225,86869875302430),(226,8560118003803140194344),(231,4686036001306402545743),(232,105561572974656),(233,139103590424628),(234,123709488251087),(239,30240126902292),(240,1044961022732509295),(243,1908776),(252,38388006895679900993626157),(259,968387183273828502),(260,963840147366273049),(264,396334361072533511),(268,125352782274660),(276,463926289976598566),(289,90718635196456),(290,125905154768936),(291,123708011388968),(293,125905692565556),(294,125905155432500),(295,774709854475821097),(298,31435797840543864150368285),(300,134155788370125),(303,797227852612673577),(306,968374537145409671),(307,30829748465705265861550086),(308,100617059360808),(309,562980193548214313),(310,68727664771117),(311,100616522227752),(312,127005875298344),(320,9150449853405432553513),(323,118211594346631),(333,8560158545545769582632),(334,8560118009300832780328),(338,8560118009300698333224),(339,76473561164703735578198173),(344,68010194889089859217252497),(345,8302016732251100012701),(349,3837197511650619736100),(358,108312969494662),(378,222853690697250030531155279904),(381,36573806527533659726225415),(390,5152286701149112568517577445351560),(393,1787959290313760772),(397,12953460776),(408,81922609283100),(409,12282388532),(414,1040449721691324548),(422,1044961022799355956),(425,6936804524215174070300),(428,9002839868169239298100),(429,9002857882567748780084),(430,101167351906356),(432,4021840609816753848364),(442,436899197540294678),(443,101717106917416),(444,101717107744820),(445,136901614297140),(448,562985691240636436),(449,101717107744808),(452,106115287646248),(455,101715093651496),(456,136901613223976),(457,136904768167988),(468,1031427681042202664),(469,118211392823449),(471,1071986469256954001),(475,16712015912),(481,1819489987679600669),(489,292758717542432797),(497,37479061866046405432672284),(498,2576175533993503007822990786617397),(503,139100906020916),(504,139100905914525),(505,1135043461982748725),(506,106115556941876),(507,16443547700),(511,139100905775156),(535,15090008645184774283296),(537,139103590383803),(538,38388006927186405009727526),(543,1044958823038181559),(544,572025879400980509),(550,9002857885867558862900),(560,215419098289421144135301373970),(564,50478519740676021842788496),(574,130305886830728),(601,9334881264244320411700),(602,1067476821175042208),(604,4686036001857030864941),(611,396364601467985942),(613,3246811622151467204613),(615,4612122917624927748127),(617,8302025743298712887456),(632,7637672709877039988872),(633,136904768413748),(670,7932924197848627708051),(672,53882311630898),(674,4612140932571314167849),(677,9003029042996780089491),(679,76775054655261157344133270),(680,309521583406448604964677025821),(681,15369609380),(695,9002857885867223064628),(696,38388006895680451286409233),(715,101167351799943),(725,968387732492722311),(737,139103322226893),(743,15638241320),(749,15638257704),(760,722988418740655753939327975428),(763,8560113500203512963112),(787,571983915489628299758756618280),(797,139100905914420),(807,37782769240639186508480532),(809,7121294493397982355496),(811,130304812507261),(821,1022420481855488052),(833,257522056795323178491610308649),(837,968361341596360756),(839,1139516820878950452),(842,968380035038961716),(853,1144031961216901145),(877,314474552673922235571041132569),(878,70125630461850188782829608),(886,127008492937366),(893,2039860),(898,100615582834718),(903,84122639843380),(905,8449437548705657290792),(913,468429893160804397),(915,118209782161460),(920,968374535735943208),(925,1139536614906896436),(927,222652312633348),(928,3318039),(930,139103590695076),(935,16712106168),(937,139102919041076),(942,4686022487208985485344),(943,122060220588167),(944,1040453574142902404),(946,69827377872990),(948,38385424153325907069779974),(956,3252517),(959,123710024106014),(960,3252519),(964,216057927548972),(965,14646976032994075500562),(966,217707194990636),(968,222105241501740),(969,224854020571180),(976,213861052039244),(978,216060075294796),(984,68723436593188),(986,1139511321576022068),(993,563017030878896181),(994,968380035038945433),(996,3318085),(997,257507245719818253582884552710),(999,3252551),(1004,217709342736460),(1008,123708950970527),(1012,3318097),(1014,999917328870596761),(1016,1139511871331786804),(1020,16711983288),(1022,828750303037956231),(1026,3837377668281373466665),(1027,127008693756039),(1028,1134992872366907445),(1035,125909181988997),(1044,2109620692289712716710386317246500),(1047,15369609352),(1049,3247018792682598375431),(1050,222656205463556),(1058,29319882571365127322697757),(1065,36573806365385931802943496),(1079,38386973832963680410771481),(1082,12885942303),(1084,21103462059577025157950154283822710816),(1094,8449622213886458642565),(1095,648587070180499485),(1097,4564074523098005924568261659533341),(1099,36573585135079029607907335),(1105,6789226060324322844692),(1110,4686031507602312454169),(1126,574473998380395573859582402582),(1131,309511305987302251089151295506),(1132,4021840619162602684460),(1138,123159664599129),(1140,2576175536109455283082613892792364),(1141,10268852361),(1148,1013432525530955935),(1150,423386749323337750),(1152,69827377725500),(1153,87421443301508),(1156,15905816676),(1157,8301863596116719902856),(1158,7932969247588931018888),(1163,139103724937412),(1164,4464548966684452061216),(1172,118210855846020),(1174,1581176),(1176,869283249036443676),(1182,30240126828564),(1183,139103590645948),(1185,16980549684),(1186,3320765255823988736044),(1200,127557107761288),(1201,123614657439076978249580550),(1203,139101979771037),(1206,88520954478656),(1208,68010268698597895616839708),(1210,1013428127349784711),(1211,1013428126947205273),(1226,100615582834820),(1227,4464548966684451979286),(1230,572025878662783005),(1231,716156463458975889),(1232,869295893421146257),(1233,136901613223960),(1235,86321931657350),(1242,4095636601008770613294),(1247,3579091737048506802245),(1248,32989040255012),(1250,4685909892270431813702),(1254,139103724937380),(1256,3837377660034230853670),(1262,30240126844950),(1269,12885942327),(1270,12886392959),(1272,869295894964723869),(1273,218254266122244),(1277,3579064689608527888401),(1280,828762948428464278),(1292,12215107711),(1296,563000534983155732),(1301,15101313184),(1302,562985690770677785),(1310,702645114888167556),(1313,16712114228),(1362,4612122915975123410969),(1365,8560302678328582004868),(1379,10604240951),(1381,138003139313814),(1382,3246811622151735681029),(1386,4685909893919765954589),(1387,1013431976714248337),(1388,15503999183),(1389,292766963879583761),(1391,25993897505195122300600324),(1397,1382787770408599082056113748656015446624059398),(1404,549493036447866899),(1405,1044962122244219013),(1406,3837386691973973729321),(1409,1823973793681547270),(1434,123709689569486),(1435,292763116192899092),(1436,1044953324808372359),(1441,123709487833223),(1443,125909182128261),(1448,405368501919383568),(1449,468429892825489444),(1450,127008022667411),(1463,1992482575181888716818),(1466,968361891083747463),(1473,968375085693083783),(1478,2398315442904628437009),(1480,1144037465621373086),(1482,779210707002597512),(1484,486445941273698372),(1496,4685878361574743662636),(1500,4464548966684787662880),(1512,130857387729111),(1517,572025879535558743),(1522,127008023117957),(1524,423386749323370515),(1529,38387859321730061237231641),(1530,4685909892270431789088),(1531,1144041864137384101),(1539,1035953266741813289),(1540,454893802491289620),(1541,4464575992129231691817),(1542,463926290647785513),(1548,3837386660635610390535),(1553,396364600662237203),(1557,423386749323124755),(1565,76473782561670216627486877),(1567,69826371084375),(1568,79167588868105),(1569,38386900045993434027507756),(1571,436900846807654432),(1577,4686017983609291030598),(1580,122060220588179),(1581,454892702778335252),(1597,136345952133145),(1603,69827377856604),(1606,6789122481387425939589),(1619,69827377856572),(1627,572024229798355023),(1629,31435797845041965414162437),(1638,222109872169004),(1639,4462635249165255850931743397904516),(1641,5963285946135070703064830202789928),(1643,554003234286264358),(1647,123709957873817),(1653,69827377619015),(1654,4686035993059998187599),(1657,563017030409134125),(1658,117655865073689),(1659,123709890871453),(1662,626471413061253009550160543838),(1666,3726535066004918345748),(1669,139103590686896),(1672,134155922612429),(1675,1013398437112299536),(1676,292763115857453076),(1680,139103321694361),(1683,139103590449316),(1692,828762947891486855),(1696,123709756547225),(1698,2040037),(1705,468430992873914404),(1721,1013430876330262687),(1738,139103322218702),(1741,55830030234717289286803185428972798017),(1749,572025875844210733),(1759,3579064689608527872017),(1770,9334899280843598192797),(1777,9335151509363181977757),(1780,824246153252077713),(1786,1139536613564719249),(1824,292758716737069073),(1827,12483698833),(1828,1906764406486337091359701582528516),(1829,828762947891486873),(1840,1002758031399067142268909568004),(1841,21103948820068795428488092630357426180),(1842,19647295278696244109811718),(1849,702640713217089569),(1850,1040449725516931225),(1860,292763115588919313),(1872,57181517684783),(1875,123709756727446),(1879,720662262310944901),(1883,76775497453693314849685697),(1895,1044962122311065735),(1904,572025878663061551),(1906,4612235510914550005837),(1912,106115557081140),(1913,139101174472756),(1917,138548934877277),(1920,1824005133320118278),(1926,2535571094356827459098052686889001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728370 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x14c4608ee10379 0x1f3c01e4035806a 0x7477281bb136a 0x3b845ed85870102) (w 0x230403c85370dca 0xa4460401d806a 0x16c03c8537003a 0x60008009004a)) (q (w 0x8b42a28b530d05 0x662004c0790c62 0x322000c84b0002 0xcec023401d828e) (w 0x554096829a804b 0x3922014c5db04e2 0x64000814f112e 0x14cc1928347068a))) (q (q (w 0xc6c222401980f2 0x154400c8931077e 0x3bc03c84270b0e 0x27ac0cc40198002) (w 0x27041df8446806b 0x3bc18d82a5044a 0x404385db0002 0x106c382403d806a)) (q (w 0x22cc1c1827106e2 0xf40008199114a 0xf401488a4808f 0x81a014c001008e) (w 0x230201ec1350756 0x194c1b84047848e 0x232a029c38300f6 0x16e03c80290022)))) (q (q (q (w 0x348442f405f93da 0x17c00c88a480c3 0x17c000804700b6 0x109c03a88768033) (w 0x17c00c88c9114a 0x5a200cc00100b6 0xbd2023c1f7134e 0xf3c5fa8919188e)) (q (w 0x11c42f81eb15aa 0x103c043837104de 0x161c20d88770266 0x400c83830a66) (w 0x11e03c88b300b6 0x2304043890b0369 0x641c188b3008e 0x2312023c05b0002))) (q (q (w 0x14c42f405f8052 0x161c18d899d023e 0x1e400080190a66 0x14e023805f00b6) (w 0x2304023801f0031 0x2322029c07900a6 0x6402380530056 0x22fc03c80290022)) (q (w 0x660ca88ca8023 0x22cc03c80478006 0x16e03088c080a7 0x21cc10185a71455) (w 0x2434563405f8836 0x4400080ef010e 0x14e452819900a6 0x21dc01e84fb01a5))))) (q (q (q (q (w 0x403c80290006 0x18643a801100a6 0xe0c0b780e11145 0x4400080530276) (w 0x44398800080cf 0x1bc033407380a6 0xf3c02980010676 0x744039803f06da)) (q (w 0x4ec1c1807900c2 0x186008800100a6 0xa941348bf71401 0x21c18d81e70dba) (w 0xa4001813b0706 0x44029800100f2 0xfcc363401180c2 0x7dc01f40298bd6))) (q (q (w 0x77c0028b370386 0x237c0cf81d1064a 0xc28d814f13da 0xa040b780e102e2) (w 0x400880790dae 0x8944e681a4807f 0x302449e83810432 0xfc4f6819f03a2)) (q (w 0xa04000816f01c2 0xfe03c80110dae 0x744029c4130385 0xfc09a89ed033e) (w 0x210a01fc0790002 0x237c0cf81d110a6 0x1c40068b5513da 0xfc02c808300fa)))) (q (q (q (w 0x1e400880030002 0x2dd429e800c807f 0x16609d81f71d5e 0x4441b8b8d10bd) (w 0x4ec4cf80591ce6 0x6dc38d40598002 0x1b1413288c907e2 0x2b2c23e80370d6e)) (q (w 0x24a40198071050e 0x4ec07a80fb134e 0x3464000803d0756 0x230a030c01101c2) (w 0x442f8d0501b2 0x19e03c80030022 0x341446481731185 0xb4008885f133a))) (q (q (w 0x384030806680df 0x40da803d00b2 0xc06e4067807e 0x412039c00100f2) (w 0x164070806100de 0x2d5473a86c100e6 0x22cc000803f00ce 0x66a01fc1991182)) (q (w 0x21ca02cc0111a32 0x67a030c4150836 0x5b409a806100a6 0x1e400886d70502) (w 0x14e000803f041e 0x437e80d90051 0x348400880790dae 0x2d5419d851501be)))))) (q (q (q (q (q (w 0x3240388eaf001a 0x83c0b58ea70006 0x14c000813b00f2 0x2cd42ec4029807e) (w 0x169c000897709a6 0x30ec20d888080a7 0x2b2c23e82870d6e 0x2e0c49489750502)) (q (w 0x1e400886d700e2 0x40068139041e 0x346401b8059077e 0xfc01980e10022) (w 0xa407a80fb001a 0x1e400188cb0002 0x3d407d800d1686 0xa6000803f0052))) (q (q (w 0x662019ce890021 0x24044644037836a 0x202475380530aae 0xdc10181350052) (w 0x5aa029c001007e 0x4d462c820311d6 0x13a02cc0010b4e 0x13e0e380b709ba)) (q (w 0x141c01380a71b29 0x414010804f0562 0x31643f686c500b2 0x25dc0148053032a) (w 0x169c0008203026a 0xc465803f006e 0x2010c8b300f2 0x13542a7402780e2)))) (q (q (q (w 0x11bc29780298906 0x4e403c86290006 0x7dc01bc0270002 0x5c40b7800b041e) (w 0x2e0008139004e 0xfe24084591185 0x18c431488c508da 0x8400880790c5e)) (q (w 0x345aa88c4809f 0x1e4317800100fa 0x1f419e40538022 0x2314027833c80b3) (w 0xa04005862f00a6 0x8400880790dae 0x2bec19e400b8002 0x18631788c4809f))) (q (q (w 0x1bb2033c01100f2 0x14c033846d0052 0x18a403c8003006e 0x18a40138b388053) (w 0xde06c8c06804f 0xc0648027009e 0x4ec00880790c52 0xdc00040538002)) (q (w 0x258201bc01100f2 0x9c01b805908da 0xc0298029007a 0x409d862900f2) (w 0x2702005c00b0042 0x1412d82270576 0x53c50c81c3033e 0x1e4008851b0002))))) (q (q (q (q (w 0x237c21388aa800b 0x1e4001800510fe 0x16ac5e8845c800b 0x1d842a78b9109be) (w 0x1e23680070272 0x21f4311822d0111 0x41c4ee842704a6 0x12042a7845108b2)) (q (w 0x11b4008863d01ce 0x1c02c8b55001a 0x229400080790006 0x1e400188cb000a) (w 0x201c5f2800c8043 0x14282800116aa 0x267442f40058042 0x1f1401588c91182))) (q (q (w 0xc00280010016 0x7c03c402180f2 0x8446540278016 0x1401380790006) (w 0x1e40088061000b 0x3402c803e8043 0x845aa846d000e 0x18c431480010006)) (q (w 0x1e03c8011000a 0x12d475b8807009d 0x86c66f85050b46 0x40028629000e) (w 0x1600580790006 0xc00880d90079 0x1e000800500f2 0x23140088c0d1185)))) (q (q (q (w 0x316c4614007800e 0x2292010c3250022 0x3840104007800e 0x18dc005820102d6) (w 0x2d5409a88eb12c2 0x4002803d08da 0x35a003c007114a 0xeac003837f1342)) (q (w 0x400281350402 0x54c57540058016 0x2fa423089c1127a 0x48c2998587083e) (w 0xc9403c8001029e 0x24a003c011084a 0x2714676804112c6 0x3c34357832911fa))) (q (q (w 0x24046538ee5081e 0x106c77086e50b0e 0xf440088001029e 0x265c67583e48017) (w 0x27cc057836306ea 0x107c5f4878d11ae 0x14cc13584250b0e 0x1e400883250246)) (q (w 0x9e00288be8043 0x232c0138415000d 0x1e446088a50006 0x9c01088ca800f) (w 0x229400188c1000e 0x1a4452400780f2 0xc00388cb0b8a 0x7843b2402180f2))))))) (q (q (q (q (q (q (w 0x1f84323857d092a 0x232c0008d4119be 0x230c014c0790006 0x44b6842710ee) (w 0x232c45284151166 0x1c2e280210006 0x1f84159402180f2 0x217c0008d410a0a)) (q (w 0x25b4459802104aa 0x232c213841510ee 0x4400080070b8a 0x1e03c88a50006) (w 0xa9c0e081a109e1 0xfc46f18b95092a 0x146fa8083061a 0x198c36780790006))) (q (q (w 0x8600081f70266 0xc345ca8dd50569 0x409980050106 0x7e430784348057) (w 0x133c5fa8945136a 0x2f6c77081dd0842 0x1b9400885871dca 0xde03c80270a66)) (q (w 0x6341e9840f06c1 0x240420c8565008a 0xf61ee80110882 0x118c3058af90249) (w 0xdd43758c530cfa 0x1d04410850d187e 0x2fd405d842f02ce 0x8441b81f30832)))) (q (q (q (w 0x161c003835f10be 0x44472841b10ee 0x53c00188cb1182 0x9c46480050002) (w 0x21145dc402180f2 0x7ac20c83d317ea 0x23042c3840f11ca 0xc4658011000a)) (q (w 0x8401fc079004e 0x1f242298c0a8043 0x311c031805d04ce 0xa4c4e884190176) (w 0xac41b82fd03e6 0x1c1af83bf079a 0x217c0fb8587081e 0x239420d8877007e))) (q (q (w 0x400188cb1182 0x9c0028011045a 0x12644df402b80f2 0x4401588050d06) (w 0x14460858711ca 0x9c03c80031196 0x8646480211186 0x20dc68b80830321)) (q (w 0x191c28280330836 0xc465800100b6 0x8446480790b8a 0x21dc0708de88057) (w 0xcc20d8d05106e 0x44003800100b6 0x230c03c80031196 0x232401085c50056))))) (q (q (q (q (w 0x2304472800a8043 0x232c003835f000a 0x8403c80270006 0x25c403688f88017) (w 0x1f0c32c85051ae6 0xf44372870d0aae 0x8420d88770406 0x400880031196)) (q (w 0xf4005807910be 0xc46580210bda 0x6c41a400b80f2 0x201432787b10f22) (w 0x129420c822d0372 0x1b943e183d10e1a 0x1e400880031196 0x2c461401b8042))) (q (q (w 0xd7c09f400b8036 0xc00588c9000e 0x195c34e401b80f2 0x232c18f8509088a) (w 0x2c459837f0006 0x6c000800700f2 0x5e4098800c8043 0x392c23480e1191a)) (q (w 0xdc43b81bd0266 0x19d41068021106e 0x3b844ce8bdb10be 0xd7c00f86471182) (w 0x22cc1bf80031196 0x6c00080070016 0x20da010c079004e 0xdc1df820d0226)))) (q (q (q (w 0x267402a800910be 0x8446088e51186 0x232c008835f003e 0x22cc1bf80270006) (w 0x1c03c80050016 0xf8a003c01b0002 0x93c08e8153056e 0x233420a876908b2)) (q (w 0x245c4e68be9083e 0x109401385870246 0x231431485c511ca 0x61400880070c5e) (w 0xc9403c80051192 0x273412f8d0a8013 0x229400488c1168e 0x18bc00088c9118a))) (q (q (w 0x260088079000e 0x1e40088061000d 0x199427d806c8017 0x6a40be801b892a) (w 0x321c43b885f0aae 0xd8425e80e1077e 0x3b9406788d7023a 0x24c45f4841f119a)) (q (w 0x26742c38bdb006a 0x1b942138dab084a 0x18c43148001114a 0x171447280070c5e) (w 0x2c00280790022 0xc4658009004e 0xa443b400b80f2 0x105445984270436)))))) (q (q (q (q (q (w 0x2c46088a51196 0x1e400180010012 0x4400386311186 0x152c38d400980f2) (w 0x1254165833b0de6 0x2b6422c824f059a 0x18c44848917139a 0x3b3c464813d0d9e)) (q (w 0x18bc46280090bd2 0x1c31480790022 0x1f0c2078f0c8017 0x21dc07188b307a2) (w 0x14344da8bf5035e 0x117c62989970d5e 0x217c77286750c3e 0x161c7708bdb0bd2))) (q (q (w 0x232c46286e5133a 0x1c31786290002 0x1714472800b0012 0x1403c80030022) (w 0x60400d4005804e 0x265456c89a719ee 0x17a47678b47001a 0x1446088c50012)) (q (w 0x4403c862f0002 0x217a00dc0070c52 0x7c459801b111e 0x1e400580110012) (w 0x288200dc0051182 0x12542d08ad70aae 0x20c4cf882f01c2 0x265420d88770036)))) (q (q (q (w 0x17a41e88b4715b2 0x232c462801f1166 0x400580051182 0xc00880070c5e) (w 0x18c4461800900f2 0x603c8011000e 0x1600083ef0865 0xefc32c866b0bf9)) (q (w 0x4640c386da800f 0x2e24e80b08013 0x1f2a008c5370011 0xc4459401b8002) (w 0x712010c001003f 0x413783770b2e 0x240446c8ca6804f 0x41c7884a8053))) (q (q (w 0x6400188c68057 0xce010884a8033 0x212c0008019003d 0xd3436181648033) (w 0xfd41a9401f8002 0xd600080d50ac6 0xd44808007190d 0xa7415288c90092)) (q (w 0x173c1c4831b03a6 0xc46583f7048a 0x7c66740078002 0x36fc18980e1001e) (w 0x154c011883713f6 0x40fd83f50c8e 0x178c3178afc801f 0x25c6888259118a))))) (q (q (q (q (w 0x9346df80e10356 0x8c00788370496 0x1e943ec87cd08ca 0x1c1fb875d0076) (w 0x1a2c0fd83f50dca 0x232c2138877117e 0x20da003c0010006 0x1a2c00381ef0046)) (q (w 0x232477d855f0ab2 0xc465842710ee 0x42ab88bf1166 0x1c779893e800f) (w 0x1e00088b30aae 0x17342e985810015 0x1a2c011400b8eba 0x7bc0f2883710be))) (q (q (w 0x240464382c30016 0x109c43b85ed0dca 0x3e00080031196 0x3a00ac0010029) (w 0x23241048009000e 0xc46588b3002a 0x2294023801918f6 0xe4c4254007918e)) (q (w 0x1a004c64b0002 0x29446440079a8a 0x6604f88c6801f 0x212c01888b30012) (w 0x41ac40098002 0x8e000835a803f 0x290a01ac00101ed 0x44a140378002)))) (q (q (q (w 0xf600083f68077 0x8ea01fc0010665 0x412640418002 0x11e0008ef2808b) (w 0x1132024c00107fd 0x44d1404f8002 0x15600084b280a7 0x13ca02cc0011de1)) (q (w 0x431d405b8002 0x186000835c80bb 0x64a031c0010f15 0x434740678002) (w 0x1b60008b6e80d3 0x68a00bc001002d 0x42b7406f8002 0x1ce000873a80e3))) (q (q (w 0x1ed203ac0010ea5 0x43f840798002 0x1f600085f080f7 0x1da040c00101b5) (w 0x419840778002 0x216000870e8107 0xde2044c0010d29 0x41bd408d8002)) (q (w 0x25e00086fa8123 0x91204dc0010721 0x4018409d8002 0x27e000838e8063) (w 0x262050c0010711 0x412140998002 0x1ae000806a8147 0x1c9a052c00106ed)))))))) (q (q (q (q (q (q (q (w 0x41d440a78002 0x2ae00087128153 0x422057c0010291 0xd40b640018002) (w 0x1ff40378903001a 0x1e00388c0806b 0x62037c185118d 0xc35540199a8a)) (q (w 0x23e213808e8163 0xc00c80071196 0x24b2001cd45118e 0x6400188b30162) (w 0x32001c8a50012 0xd2003c023008a 0x173c01340098406 0x2ac04e884b010a))) (q (q (w 0xdaa00cc003014a 0xfc464805d04d2 0xd600180a9014a 0x61446080d51201) (w 0x2aac03f8816808b 0x173c04e80030aa6 0x20c0c483bf008a 0x27405485cf004e)) (q (w 0x11600180a50156 0x11403fc0f1118d 0x73c00940458006 0x240421e85650aba) (w 0x17b40c28cf50dca 0x20446288bf00d6 0x20c022807f0006 0x2ac04e85cf004e)))) (q (q (q (w 0xc05483bf014a 0xa72009c019006a 0x173c18d805904d2 0x2a4052809d1166) (w 0xa009c0130006 0x30c0814019814e 0xe456f802d1bc6 0x84403286471a4e)) (q (w 0x8c070816102b6 0x146c01f835f007a 0x21dc42580030026 0x32dc78081768047) (w 0x19d466b840f0c2e 0x20dc28486470d3a 0x94c14682ef05fa 0xfc1128c19016e))) (q (q (w 0x2314009862f0a36 0xeba013c0030102 0xb8c17488370c8e 0xefc02e8adb016e) (w 0x106c43b80270046 0x230400c884b031e 0x4465806b007e 0x752000c0030026)) (q (w 0x24fc38a8d950d7a 0x342a011c001007a 0x8c02e800f05ca 0x23242f689090002) (w 0x3e04887f88003 0x60018001118e 0x1e4c049800b190d 0x230407e8cb701e6))))) (q (q (q (q (w 0x103c20c86e50bda 0xc0358081118a 0x51c0da400b8026 0x1d7c62c800d111a) (w 0x2c0598647087e 0x231c00180191096 0x3c28d800100de 0x106c03740018006)) (q (w 0x22fa005c003001e 0x4bc43c40198002 0x182011c58717ea 0x2c43b8133011a) (w 0xa4a013c84b0006 0x8941778e471882 0x1bd433a87450d3a 0xf438d8cfd0d76))) (q (q (w 0x217a016c6470026 0x1394016804910de 0x161c5f989190aae 0x204462862f00d6) (w 0x2b2016c0130006 0x10f441b87911cca 0xbbc72383d3081e 0x1cc685885f000a)) (q (w 0x2324484802d1182 0x20cc03784190bda 0x6400088c719ea 0x4c013800300d6) (w 0xa3403280408003 0x1600985ed0522 0xdcc0a18083000d 0xc01f803d004a)))) (q (q (q (w 0x1de421c800504a6 0xa43c683bf07ae 0x1064000840f01e6 0x231c03788770c5e) (w 0x2c03585ed118a 0x4c01380030102 0x212a000c003001e 0x1dc45940058062)) (q (w 0x3c46380010006 0x2941b640018006 0x51c053884b002e 0x27b4000803f036a) (w 0xe45988c1117e 0x1e03d80550019 0x1a4038836d147a 0x284018803f015e))) (q (q (w 0x54452400b808e 0x3f403388c90016 0x2292005c003000a 0x3e213800d80ee) (w 0x4e18d80a113e1 0x1d7456a849d1761 0x7945528c8704da 0x2294009885f01aa)) (q (w 0x1b9400788770112 0xc00280fd0016 0x5c425400b9182 0x400580030062) (w 0xe46388bf1182 0x1b7a005c0011185 0x3e01b83b70136 0x5c02940138006)))))) (q (q (q (q (q (w 0x1d3c00080030026 0xe4608003006e 0x354c5cc82330cc1 0x117c23f845100fa) (w 0x1de43c0880d19a6 0x21c3ec87a109ca 0x4bc623891903ce 0x161c31585e5012a)) (q (w 0x217c461806b0a66 0x4e00088a500f2 0xdbc00f80a31329 0x231404c8271010a) (w 0x22cc04f803f0026 0x232401d884b114a 0x4e4f58003118e 0x333402687e91b35))) (q (q (w 0x103c33b84b91dca 0x161c31585e50eca 0x446185330dca 0x265405185f6802b) (w 0x231413885db06de 0x212c452809f007e 0x4c46388b3002a 0x2d42009c9eb0006)) (q (w 0x5609780231c82 0x5e052826f1a71 0x5c003801510bd 0x2547508c471232) (w 0x18ac20d81f110ee 0x161c46488c31166 0x2312003c001014a 0x229405280070c4e)))) (q (q (q (w 0x65c4f588c70b0e 0x2d42003c0030026 0x2fcc48c85710ab2 0x161c0f88ee50eba) (w 0x22cc3728003032e 0x3c46380070026 0x183c114806c800f 0x143461f85410a3e)) (q (w 0x27ca007c5e50b0e 0x3c0dd80cf1976 0x652007c6eb187e 0x4e45988c900f2) (w 0x7ac1e984190045 0x4c42f40158a66 0x1c46388b3002a 0x3c0b340138006))) (q (q (w 0x2fcc20c8bf5188e 0x27ac0f888331856 0x103c00a80131096 0x231c45985330c62) (w 0xc00385871186 0x15640ab40018002 0x3b84079875d1772 0xc2c386e51dca)) (q (w 0x3c03588a4801f 0x231c0018533082a 0x600380011166 0x4328805b0329) (w 0x22b409f40019166 0x1c7c464884b118e 0xc0008031086e 0x3e00888c6800f))))) (q (q (q (q (w 0x14007800d118d 0x12c0008003000e 0x143441440018002 0x18c11781b30d62) (w 0x131c23340038e7e 0x20cc086850f1846 0x600088c0800b 0x17a003c62b0115)) (q (w 0x10544258001014e 0x364258021117e 0x21dc3bf85c30039 0x445288c90836) (w 0xbbc065400f882a 0x2940578c59145a 0x445280b300ae 0x3420a800f0836))) (q (q (w 0x21dc1eb8892801b 0x106c006800100ae 0x23c000400d801e 0x10c000400f801a) (w 0x6c2006c00f001a 0x22fa007c57500ea 0x294028400d801a 0x344634011807e)) (q (w 0x24000400d812e 0xcc425802b036a 0x22cc05281948027 0x89401740158142) (w 0x399402787c902c2 0x18ac03583bf0786 0x2c0c0568300802f 0x1c8c3c487910f2e)))) (q (q (q (w 0x2c006843d081e 0x3a8417d85e5002e 0x3429b862b00d6 0x259c00740178016) (w 0x7f4464800f8092 0x21dc462801710be 0x403381950022 0x18c35840178836)) (q (w 0x310c3c6850d1856 0x18ac003841911d2 0x4420788c50bca 0x1b9420a8cf3114a) (w 0x2c0068537002e 0x5e10480428023 0x146c00080150022 0x464638013001a))) (q (q (w 0x229404680090369 0x26000884b082a 0x3982007c1fd001d 0x2b3473183c31cca) (w 0x1064464800f10be 0x403588771066 0x34004841b0a6e 0x30ac001400f832a)) (q (w 0x179400381cf1886 0x14dc372800b0c62 0xe3c8878d001a 0x20cc1eb8acd1cc5) (w 0x6c26540078a6e 0x99c3e9800513e6 0x14dc41987930f1a 0x1e0f18006800b))))))) (q (q (w 0x106420780030009 0x1c452806b1066 0x33cc0048537082a 0x44318800f0dca) (w 0xcc001c00d0016 0x146c0008003002e 0x604b88c7001a 0x809700dd)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h31 h36 h42 h56 h58 h59 h64 h100 h106 h108 h120 h123 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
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
  have u95 := (R u31 Z1553 31)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2728370 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3750,(R u1 Z5 1),(R u1 Z5 1)⟩,Z809,Z1544,Z2591⟩,⟨⟨Z184,Z3979,Z184,Z184⟩,Z989,(R (R u100 Z1868 100) u108 108),(R u120 Z2837 120)⟩,⟨Z502,(R Z1205 u56 56),Z2052,Z3166⟩,⟨Z651,Z1427,Z2385,Z3501⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R u65 Z63 65),(R u65 Z63 65)⟩,Z825,(R u31 Z1569 31),(R Z2642 u123 123)⟩,⟨⟨(R Z326 u5 5),Z4049,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1039,(R u37 Z1910 37),(R (R u120 Z2910 120) u128 128)⟩,⟨Z531,Z1229,(R (R Z2193 u59 59) u171 171),(R u31 Z3227 31)⟩,⟨Z706,Z1444,Z2412,Z3553⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3916,(R u1 Z103 1),(R u1 Z103 1)⟩,Z922,Z1646,(R u100 Z2681 100)⟩,⟨⟨Z405,(R (R Z4115 u42 42) u106 106),Z405,Z405⟩,(R u21 Z1083 21),(R u37 Z1960 37),(R u121 Z2942 121)⟩,⟨Z554,Z1294,(R u37 Z2284 37),Z3326⟩,⟨(R Z771 u95 95),Z1501,Z2432,Z3632⟩⟩,⟨⟨⟨Z152,Z3951,Z152,Z152⟩,Z956,Z1782,(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z459,Z4166,Z459,Z459⟩,(R u31 (R u21 Z1144 21) 31),(R u101 Z1999 101),(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨(R (R Z591 u28 28) u140 140),(R u31 Z1353 31),Z2344,Z3417⟩,⟨Z788,Z1521,(R (R Z2487 u108 108) u128 128),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3769,(R u65 Z21 65),(R u65 Z21 65)⟩,Z813,Z1551,Z2604⟩,⟨⟨(R Z270 u5 5),(R (R Z4023 u42 42) u106 106),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1001,(R u37 Z1875 37),(R u120 Z2841 120)⟩,⟨Z513,Z1216,(R u120 (R u100 Z2056 100) 120),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z671,Z1431,Z2389,Z3517⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3872,(R u65 Z67 65),(R u65 Z67 65)⟩,Z896,(R u31 Z1573 31),Z2647⟩,⟨⟨(R Z348 u69 69),Z4057,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1046 21),(R u101 Z1932 101),(R u57 Z2925 57)⟩,⟨Z538,(R u57 Z1245 57),(R (R Z2217 u108 108) u123 123),(R (R (R Z3259 u95 95) u123 123) u128 128)⟩,⟨Z720,(R u31 (R u21 Z1449 21) 31),Z2416,Z3598⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3922,(R u65 Z117 65),(R u65 Z117 65)⟩,Z926,(R (R Z1655 u95 95) u128 128),(R u120 Z2686 120)⟩,⟨⟨(R u1 Z414 1),(R (R Z4122 u42 42) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1106 85),(R u37 Z1970 37),(R u121 Z2973 121)⟩,⟨Z558,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3353⟩,⟨(R Z776 u95 95),Z1507,Z2439,Z3639⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3958,(R Z164 u36 36),(R Z164 u36 36)⟩,Z967,(R u100 Z1796 100),(R u120 Z2793 120)⟩,⟨Z470,(R u85 Z1168 85),Z2026,(R u57 Z3112 57)⟩,⟨Z612,Z1381,(R Z2354 u42 42),Z3427⟩,⟨Z792,Z1529,(R u121 Z2516 121),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3813,(R u1 Z37 1),(R u1 Z37 1)⟩,Z817,(R u31 Z1558 31),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z288,Z4027,Z288,Z288⟩,(R (R Z1014 u28 28) u148 148),(R u101 Z1891 101),(R Z2858 u117 117)⟩,⟨Z518,(R u120 Z1221 120),(R (R Z2086 u33 33) u42 42),Z3194⟩,⟨Z689,Z1435,Z2394,Z3524⟩⟩,⟨⟨⟨Z87,Z3901,Z87,Z87⟩,Z901,(R u31 Z1577 31),Z2662⟩,⟨⟨(R Z374 u136 136),Z4064,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u85 Z1062 85),(R u101 Z1937 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z543,(R Z1256 u17 17),(R Z2222 u123 123),Z3317⟩,⟨(R u31 Z743 31),(R u31 (R u21 Z1462 21) 31),Z2421,Z3603⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3932,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z932 u81 81),Z1712,(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R u1 Z421 1),Z4132,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1111 85),(R Z1983 u167 167),(R u121 Z2979 121)⟩,⟨Z566,Z1328,(R u101 Z2317 101),Z3376⟩,⟨Z780,Z1513,(R (R Z2460 u64 64) u176 176),Z3649⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3964,(R u100 Z176 100),(R u100 Z176 100)⟩,Z971,(R u100 Z1801 100),Z2797⟩,⟨(R Z481 u42 42),Z1187,(R u100 Z2044 100),(R u121 Z3132 121)⟩,⟨(R Z616 u108 108),(R (R Z1392 u95 95) u123 123),Z2369,Z3447⟩,⟨Z796,Z1536,(R (R Z2562 u58 58) u178 178),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3820,(R u1 Z43 1),(R u1 Z43 1)⟩,Z821,(R u31 Z1562 31),Z2627⟩,⟨⟨(R Z297 u69 69),(R (R Z4039 u42 42) u106 106),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1026,(R u37 Z1906 37),(R (R u120 Z2906 120) u128 128)⟩,⟨Z522,Z1225,(R (R Z2112 u97 97) u106 106),(R Z3208 u128 128)⟩,⟨(R Z693 u142 142),Z1439,Z2406,Z3547⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3908,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z906 u17 17),(R u31 Z1608 31),Z2677⟩,⟨⟨Z401,Z4072,Z401,Z401⟩,(R u21 Z1077 21),(R u101 Z1941 101),(R u121 Z2934 121)⟩,⟨Z547,(R u121 Z1274 121),Z2242,Z3322⟩,⟨Z755,(R u85 Z1490 85),Z2427,Z3610⟩⟩,⟨⟨⟨Z141,Z3943,Z141,Z141⟩,Z944,(R u100 Z1754 100),Z2753⟩,⟨⟨(R u65 Z443 65),Z4141,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u31 (R u21 Z1131 21) 31),(R u101 Z1995 101),(R (R (R Z3099 u108 108) u123 123) u128 128)⟩,⟨(R (R Z586 u28 28) u140 140),Z1338,Z2332,Z3386⟩,⟨Z784,Z1517,(R Z2483 u108 108),Z3665⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3971,(R u100 Z180 100),(R u100 Z180 100)⟩,Z982,(R u100 Z1854 100),Z2824⟩,⟨Z491,Z1194,(R u100 Z2048 100),(R u121 Z3144 121)⟩,⟨Z645,Z1423,(R Z2377 u106 106),Z3491⟩,⟨Z805,Z1540,Z2586,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3752,(R u1 Z9 1),(R u1 Z9 1)⟩,Z810,Z1545,Z2592⟩,⟨⟨(R u100 Z185 100),Z3980,(R u100 Z185 100),(R u100 Z185 100)⟩,Z990,(R (R u100 Z1869 100) u108 108),(R u120 Z2838 120)⟩,⟨(R Z507 u106 106),(R Z1206 u56 56),(R u120 Z2053 120),Z3167⟩,⟨Z660,Z1428,Z2386,Z3503⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,Z827,(R u31 Z1570 31),(R Z2644 u123 123)⟩,⟨⟨Z331,Z4050,Z331,Z331⟩,Z1040,(R u37 Z1911 37),(R (R u120 Z2911 120) u128 128)⟩,⟨Z532,Z1235,(R (R Z2194 u59 59) u171 171),(R u31 Z3231 31)⟩,⟨Z715,Z1445,Z2413,Z3555⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3917,(R u1 Z104 1),(R u1 Z104 1)⟩,Z923,Z1649,Z2682⟩,⟨⟨Z406,(R (R Z4116 u42 42) u106 106),Z406,Z406⟩,(R u21 Z1085 21),(R u37 Z1961 37),(R u121 Z2943 121)⟩,⟨Z555,Z1305,(R u37 Z2287 37),Z3327⟩,⟨(R Z773 u95 95),Z1503,Z2434,Z3633⟩⟩,⟨⟨⟨Z153,Z3952,Z153,Z153⟩,(R Z957 u17 17),Z1785,(R u120 Z2790 120)⟩,⟨⟨Z460,Z4167,Z460,Z460⟩,(R u85 Z1156 85),(R u101 Z2000 101),Z3105⟩,⟨Z592,(R u31 Z1358 31),Z2345,Z3422⟩,⟨Z789,Z1524,Z2488,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,(R u65 Z25 65),(R u65 Z25 65)⟩,Z814,(R u31 Z1554 31),Z2606⟩,⟨⟨(R Z272 u5 5),Z4024,(R Z272 u5 5),(R Z272 u5 5)⟩,(R (R Z1010 u28 28) u148 148),(R u37 Z1879 37),(R u120 Z2842 120)⟩,⟨Z515,(R u120 Z1217 120),(R u120 Z2057 120),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z681,Z1432,Z2390,Z3519⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3895,(R u65 Z69 65),(R u65 Z69 65)⟩,Z897,(R u31 Z1574 31),Z2649⟩,⟨⟨(R Z349 u69 69),Z4058,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1050 21),(R u101 Z1933 101),(R u57 Z2926 57)⟩,⟨Z539,(R u57 Z1248 57),(R (R Z2219 u108 108) u123 123),(R (R (R Z3260 u95 95) u123 123) u128 128)⟩,⟨Z723,(R u21 Z1456 21),Z2417,Z3599⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3929 u42 42) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,Z927,(R (R Z1656 u95 95) u128 128),(R u100 Z2687 100)⟩,⟨⟨(R u1 Z415 1),(R (R Z4123 u42 42) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1107 85),(R u37 Z1971 37),(R u121 Z2974 121)⟩,⟨Z559,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2310 101),Z3357⟩,⟨Z777,Z1510,(R (R Z2456 u64 64) u176 176),Z3641⟩⟩,⟨⟨⟨Z172,Z3959,Z172,Z172⟩,Z968,(R u100 Z1797 100),(R u120 Z2794 120)⟩,⟨Z471,(R u85 Z1171 85),(R (R Z2034 u36 36) u56 56),(R u57 Z3117 57)⟩,⟨(R Z613 u108 108),(R (R Z1389 u95 95) u123 123),Z2358,Z3428⟩,⟨Z793,Z1530,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3816,(R u1 Z38 1),(R u1 Z38 1)⟩,Z818,(R u31 Z1559 31),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z291,Z4033,Z291,Z291⟩,(R (R Z1015 u28 28) u148 148),(R u101 Z1895 101),(R u120 Z2889 120)⟩,⟨Z519,Z1222,(R u121 Z2102 121),(R Z3205 u128 128)⟩,⟨Z690,Z1436,Z2395,Z3525⟩⟩,⟨⟨⟨Z88,Z3902,Z88,Z88⟩,Z902,(R u31 Z1578 31),(R u120 Z2674 120)⟩,⟨⟨(R Z375 u136 136),(R (R Z4068 u42 42) u106 106),(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1066 85),(R u101 Z1938 101),(R u121 Z2931 121)⟩,⟨Z544,(R u121 Z1265 121),Z2229,Z3318⟩,⟨(R Z746 u143 143),(R u85 Z1478 85),Z2424,Z3606⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3933,(R u65 Z129 65),(R u65 Z129 65)⟩,Z936,(R (R (R Z1734 u33 33) u36 36) u42 42),(R u120 Z2691 120)⟩,⟨⟨(R Z429 u137 137),Z4133,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u85 Z1112 85),(R u101 Z1985 101),(R u121 Z2981 121)⟩,⟨Z567,Z1335,(R u101 Z2320 101),Z3380⟩,⟨Z781,Z1514,(R (R Z2461 u64 64) u176 176),Z3651⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3965,(R u100 Z177 100),(R u100 Z177 100)⟩,Z972,Z1808,(R Z2804 u117 117)⟩,⟨(R Z484 u42 42),Z1188,(R u120 Z2045 120),(R u121 Z3137 121)⟩,⟨(R Z617 u108 108),(R (R Z1393 u95 95) u123 123),Z2370,Z3475⟩,⟨Z797,Z1537,(R (R Z2563 u58 58) u178 178),Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3821,(R u1 Z44 1),(R u1 Z44 1)⟩,Z822,(R u31 Z1563 31),Z2630⟩,⟨⟨(R Z298 u69 69),Z4040,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1029,(R u37 Z1907 37),(R (R u120 Z2907 120) u128 128)⟩,⟨Z524,(R u120 Z1226 120),Z2170,Z3209⟩,⟨(R Z695 u142 142),Z1440,Z2408,Z3548⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3909,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z908 u17 17),(R u31 Z1609 31),(R u120 Z2678 120)⟩,⟨⟨Z402,Z4077,Z402,Z402⟩,(R u21 Z1078 21),Z1957,(R u121 Z2939 121)⟩,⟨Z548,(R u121 Z1277 121),Z2276,Z3323⟩,⟨Z757,(R u85 Z1493 85),Z2428,Z3611⟩⟩,⟨⟨⟨Z146,Z3945,Z146,Z146⟩,Z945,Z1757,Z2770⟩,⟨⟨(R u65 Z447 65),Z4147,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1133 21),(R u101 Z1996 101),(R (R Z3100 u123 123) u128 128)⟩,⟨(R (R Z588 u28 28) u140 140),Z1339,Z2333,Z3412⟩,⟨Z785,Z1518,(R (R Z2484 u108 108) u128 128),Z3666⟩⟩,⟨⟨⟨Z181,Z3972,Z181,Z181⟩,(R Z983 u81 81),(R (R u100 Z1865 100) u108 108),Z2826⟩,⟨Z496,Z1196,(R u120 (R u100 Z2049 100) 120),(R u121 Z3150 121)⟩,⟨Z647,Z1424,(R Z2380 u106 106),Z3495⟩,⟨Z806,Z1541,Z2588,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3755,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z811,Z1546,Z2593⟩,⟨⟨(R u100 Z186 100),Z4017,(R u100 Z186 100),(R u100 Z186 100)⟩,Z992,(R (R u100 Z1870 100) u108 108),(R u120 Z2839 120)⟩,⟨(R Z510 u106 106),Z1213,(R u120 (R u100 Z2054 100) 120),Z3168⟩,⟨(R Z666 u69 69),Z1429,Z2387,Z3505⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,Z883,(R u31 Z1571 31),(R Z2645 u123 123)⟩,⟨⟨Z334,(R (R Z4054 u42 42) u106 106),Z334,Z334⟩,Z1041,(R u37 Z1913 37),(R u57 Z2923 57)⟩,⟨Z533,(R u57 Z1239 57),(R (R Z2195 u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z718,Z1446,Z2414,Z3557⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3918,(R u65 Z115 65),(R u65 Z115 65)⟩,Z924,(R Z1653 u95 95),(R u100 Z2683 100)⟩,⟨⟨(R u1 Z408 1),(R (R Z4117 u42 42) u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1103 85),(R u37 Z1962 37),(R u121 Z2944 121)⟩,⟨Z556,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2290 37),Z3328⟩,⟨(R Z774 u95 95),Z1504,Z2435,Z3635⟩⟩,⟨⟨⟨Z155,Z3953,Z155,Z155⟩,(R Z959 u17 17),(R (R Z1787 u33 33) u36 36),(R u120 Z2791 120)⟩,⟨Z462,(R u85 Z1159 85),Z2011,(R u57 Z3106 57)⟩,⟨Z597,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2349,Z3424⟩,⟨Z790,Z1525,(R u57 Z2490 57),Z3691⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3810,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z815,(R u31 Z1556 31),Z2610⟩,⟨⟨Z284,Z4025,Z284,Z284⟩,(R (R Z1011 u28 28) u148 148),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2849⟩,⟨Z516,(R u120 Z1218 120),(R u57 Z2076 57),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z684,Z1433,Z2391,Z3521⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3896,(R u65 Z70 65),(R u65 Z70 65)⟩,Z898,(R u31 Z1575 31),Z2651⟩,⟨⟨(R Z352 u69 69),Z4062,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1934 101),(R u57 Z2927 57)⟩,⟨Z541,(R u57 Z1251 57),(R (R Z2220 u108 108) u123 123),(R (R (R Z3262 u95 95) u123 123) u128 128)⟩,⟨Z724,(R u31 (R u21 Z1458 21) 31),Z2418,Z3601⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3930,(R u65 Z125 65),(R u65 Z125 65)⟩,Z929,(R (R Z1657 u95 95) u128 128),Z2688⟩,⟨⟨(R u1 Z417 1),Z4125,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1108 85),(R u37 Z1972 37),(R u121 Z2976 121)⟩,⟨Z560,Z1325,(R u101 Z2311 101),Z3372⟩,⟨Z778,Z1511,(R (R Z2458 u64 64) u176 176),Z3644⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3960,(R u100 Z174 100),(R u100 Z174 100)⟩,Z969,(R u100 Z1799 100),(R u120 Z2795 120)⟩,⟨Z473,(R Z1180 u95 95),(R u100 Z2042 100),(R u57 Z3118 57)⟩,⟨(R Z614 u108 108),(R (R Z1390 u95 95) u123 123),Z2359,Z3430⟩,⟨Z794,Z1532,Z2541,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3817,(R u1 Z39 1),(R u1 Z39 1)⟩,Z819,(R u31 Z1560 31),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z293,Z4034,Z293,Z293⟩,Z1016,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2892 120)⟩,⟨Z520,(R u120 Z1223 120),(R u121 Z2106 121),(R Z3206 u128 128)⟩,⟨Z691,Z1437,Z2399,Z3545⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3903,(R u1 Z90 1),(R u1 Z90 1)⟩,Z903,(R u31 Z1579 31),Z2675⟩,⟨⟨(R Z376 u136 136),Z4070,(R Z376 u136 136),(R Z376 u136 136)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1939 101),(R u121 Z2932 121)⟩,⟨Z545,(R u121 Z1268 121),Z2230,Z3319⟩,⟨Z751,(R u85 Z1481 85),Z2425,Z3608⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3939,(R u65 Z130 65),(R u65 Z130 65)⟩,Z941,(R u100 Z1750 100),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u65 Z434 65),Z4134,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1129,(R u101 Z1986 101),(R Z2998 u106 106)⟩,⟨Z570,Z1336,Z2325,Z3382⟩,⟨Z782,Z1515,Z2465,Z3661⟩⟩,⟨⟨⟨Z178,Z3966,Z178,Z178⟩,Z979,Z1811,Z2806⟩,⟨Z486,Z1190,Z2046,(R u121 Z3138 121)⟩,⟨(R Z642 u5 5),Z1421,Z2371,Z3488⟩,⟨Z801,Z1538,(R (R Z2565 u58 58) u178 178),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,Z823,(R u31 Z1565 31),Z2639⟩,⟨⟨Z309,Z4041,Z309,Z309⟩,Z1037,(R u37 Z1908 37),(R u120 Z2908 120)⟩,⟨Z528,(R u120 Z1227 120),Z2188,(R Z3210 u128 128)⟩,⟨Z701,Z1442,Z2409,Z3550⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3910,(R u1 Z100 1),(R u1 Z100 1)⟩,Z920,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z403,Z4078,Z403,Z403⟩,(R u21 Z1080 21),Z1958,(R u121 Z2940 121)⟩,⟨Z550,(R u121 Z1280 121),(R u37 Z2278 37),Z3324⟩,⟨Z765,(R Z1496 u95 95),Z2429,Z3612⟩⟩,⟨⟨⟨Z147,Z3946,Z147,Z147⟩,Z946,(R (R Z1763 u97 97) u106 106),Z2771⟩,⟨⟨(R u65 Z450 65),Z4152,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u31 (R u21 Z1140 21) 31),(R u101 Z1997 101),(R (R (R Z3101 u108 108) u123 123) u128 128)⟩,⟨(R (R Z589 u28 28) u140 140),Z1340,Z2339,Z3413⟩,⟨Z786,Z1519,(R Z2485 u128 128),Z3668⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3973,(R u100 Z182 100),(R u100 Z182 100)⟩,(R Z985 u81 81),(R (R u100 Z1866 100) u108 108),(R (R Z2829 u53 53) u56 56)⟩,⟨Z497,Z1199,(R u100 Z2050 100),(R Z3155 u117 117)⟩,⟨Z648,Z1425,Z2382,Z3498⟩,⟨Z807,Z1542,Z2589,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,Z812,Z1548,Z2594⟩,⟨⟨(R u100 Z187 100),Z4018,(R u100 Z187 100),(R u100 Z187 100)⟩,Z995,(R u37 Z1873 37),(R u120 Z2840 120)⟩,⟨Z512,(R u120 Z1215 120),(R u100 Z2055 100),Z3178⟩,⟨(R Z670 u69 69),Z1430,Z2388,Z3506⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,Z894,(R u31 Z1572 31),(R Z2646 u123 123)⟩,⟨⟨Z335,Z4056,Z335,Z335⟩,(R u21 Z1044 21),(R u37 Z1914 37),(R u57 Z2924 57)⟩,⟨Z534,(R u57 Z1242 57),Z2214,(R (R Z3258 u123 123) u128 128)⟩,⟨Z719,Z1447,Z2415,Z3559⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3919,(R u65 Z116 65),(R u65 Z116 65)⟩,Z925,(R (R Z1654 u95 95) u128 128),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u1 Z411 1),(R (R Z4121 u42 42) u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1105 85),(R u37 Z1969 37),(R (R u121 Z2945 121) u123 123)⟩,⟨Z557,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2291 37),Z3351⟩,⟨(R Z775 u95 95),Z1506,Z2437,Z3637⟩⟩,⟨⟨⟨Z158,Z3954,Z158,Z158⟩,(R Z962 u17 17),(R (R Z1788 u33 33) u36 36),(R u120 Z2792 120)⟩,⟨Z465,(R u85 Z1167 85),Z2020,(R u57 Z3111 57)⟩,⟨Z602,Z1375,(R Z2351 u42 42),Z3425⟩,⟨Z791,Z1527,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3692⟩⟩⟩,⟨⟨⟨⟨Z35,Z3811,Z35,Z35⟩,Z816,(R u31 Z1557 31),Z2613⟩,⟨⟨Z287,Z4026,Z287,Z287⟩,(R (R Z1013 u28 28) u148 148),(R u101 Z1889 101),Z2850⟩,⟨Z517,Z1219,(R u57 Z2080 57),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z688,Z1434,Z2392,Z3522⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3897,(R u65 Z71 65),(R u65 Z71 65)⟩,Z899,(R u31 Z1576 31),Z2656⟩,⟨⟨Z369,Z4063,Z369,Z369⟩,(R u85 Z1060 85),(R u101 Z1936 101),(R u57 Z2928 57)⟩,⟨Z542,(R u57 Z1254 57),(R (R Z2221 u108 108) u123 123),(R (R Z3263 u95 95) u123 123)⟩,⟨(R u31 Z730 31),(R u31 (R u21 Z1461 21) 31),Z2420,Z3602⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3931,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z930 u81 81),(R Z1658 u128 128),(R u100 Z2689 100)⟩,⟨⟨(R u1 Z420 1),Z4126,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u85 Z1109 85),(R u37 Z1974 37),(R u121 Z2977 121)⟩,⟨Z565,Z1326,(R u101 Z2313 101),Z3373⟩,⟨Z779,Z1512,(R (R Z2459 u64 64) u176 176),Z3645⟩⟩,⟨⟨⟨Z175,Z3963,Z175,Z175⟩,Z970,(R u100 Z1800 100),Z2796⟩,⟨Z476,Z1182,(R u120 (R u100 Z2043 100) 120),(R Z3129 u53 53)⟩,⟨(R Z615 u108 108),(R Z1391 u123 123),Z2365,Z3446⟩,⟨Z795,Z1533,Z2548,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3818,(R u1 Z40 1),(R u1 Z40 1)⟩,Z820,(R u31 Z1561 31),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R Z296 u69 69),Z4035,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1017,Z1905,(R u120 Z2901 120)⟩,⟨Z521,(R u120 Z1224 120),(R u121 Z2109 121),(R Z3207 u128 128)⟩,⟨(R Z692 u142 142),Z1438,Z2401,Z3546⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3907 u42 42) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z904 u17 17),Z1606,(R u100 Z2676 100)⟩,⟨⟨Z400,Z4071,Z400,Z400⟩,Z1076,(R u101 Z1940 101),(R u121 Z2933 121)⟩,⟨Z546,(R u121 Z1271 121),Z2233,Z3321⟩,⟨Z754,(R u85 Z1482 85),Z2426,Z3609⟩⟩,⟨⟨⟨Z139,Z3940,Z139,Z139⟩,Z943,(R u100 Z1751 100),(R u100 Z2693 100)⟩,⟨⟨(R u65 Z437 65),Z4138,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1130 21),(R u101 Z1987 101),Z3052⟩,⟨Z576,Z1337,Z2329,Z3384⟩,⟨Z783,Z1516,(R (R Z2482 u108 108) u128 128),Z3663⟩⟩,⟨⟨⟨Z179,(R (R Z3970 u42 42) u106 106),Z179,Z179⟩,Z980,(R Z1817 u97 97),Z2823⟩,⟨Z488,Z1193,(R u120 Z2047 120),(R u121 Z3143 121)⟩,⟨(R Z644 u5 5),Z1422,Z2375,Z3489⟩,⟨Z804,Z1539,(R (R Z2567 u58 58) u178 178),Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3824,(R u65 Z62 65),(R u65 Z62 65)⟩,Z824,(R u31 Z1566 31),(R Z2641 u123 123)⟩,⟨⟨(R Z323 u5 5),Z4043,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1038,(R u37 Z1909 37),(R (R u120 Z2909 120) u128 128)⟩,⟨Z529,(R u120 Z1228 120),(R (R Z2191 u59 59) u171 171),Z3211⟩,⟨Z705,Z1443,Z2411,Z3551⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3911,(R u1 Z102 1),(R u1 Z102 1)⟩,Z921,Z1644,(R u120 Z2680 120)⟩,⟨⟨Z404,(R (R Z4114 u42 42) u106 106),Z404,Z404⟩,(R u21 Z1081 21),(R u37 Z1959 37),(R u121 Z2941 121)⟩,⟨Z551,Z1288,(R u37 Z2281 37),Z3325⟩,⟨Z768,Z1500,Z2430,Z3613⟩⟩,⟨⟨⟨Z149,(R (R Z3950 u42 42) u106 106),Z149,Z149⟩,Z954,Z1765,(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z455,Z4153,Z455,Z455⟩,(R u21 Z1142 21),(R u101 Z1998 101),(R (R Z3102 u108 108) u123 123)⟩,⟨(R (R Z590 u28 28) u140 140),Z1341,Z2343,Z3415⟩,⟨Z787,Z1520,(R (R Z2486 u108 108) u128 128),Z3670⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3974,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z988 u81 81),(R u100 Z1867 100),(R (R Z2830 u53 53) u56 56)⟩,⟨Z499,(R Z1204 u56 56),(R u120 Z2051 120),Z3158⟩,⟨Z650,Z1426,Z2383,Z3500⟩,⟨Z808,Z1543,Z2590,Z3749⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
