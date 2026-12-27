import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s801346 : Store4 := (node (node (node (node (node (lf 155653) (lf 16040714439) (lf 3473751) (lf 155653)) (node (lf 7969714099905612644488) (lf 62129454243881) (lf 1245208) (lf 7969714099905612644488)) (node (lf 3288719375) (lf 2056315) (lf 3288719375) (lf 3288719375)) (node (lf 69823216705567) (lf 3309863) (lf 69823216705567) (lf 69823216705567))) (node (node (lf 22541666164743) (lf 2801734) (lf 3457381) (lf 22541666164743)) (node (lf 2214846493) (lf 1639371844329504812) (lf 126454307012636) (lf 2214846493)) (node (lf 62126769446957) (lf 210015244632126) (lf 62126769446957) (lf 62126769446957)) (node (lf 1441187619047604256) (lf 3506485) (lf 1441187619047604256) (lf 1441187619047604256))) (node (node (lf 1220629) (lf 761885) (lf 3359091) (lf 1220629)) (node (lf 29139809902597) (lf 62129856913489) (lf 1867876) (lf 29139809902597)) (node (lf 1387137825643986964) (lf 3318163) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1630279) (lf 3547567) (lf 1630279) (lf 1630279))) (node (node (lf 2080579607) (lf 1933541) (lf 3359103) (lf 2080579607)) (node (lf 10920940888539839889416) (lf 16779231442) (lf 131953475846196) (lf 10920940888539839889416)) (node (lf 8254873627) (lf 3408153) (lf 8254873627) (lf 8254873627)) (node (lf 7969930299079227113608) (lf 3244363) (lf 7969930299079227113608) (lf 7969930299079227113608)))) (node (node (node (lf 4630585349) (lf 7583965263) (lf 3318163) (lf 4630585349)) (node (lf 972865490711117960) (lf 66528037642341) (lf 109961363914776) (lf 972865490711117960)) (node (lf 7449468967) (lf 2089211) (lf 7449468967) (lf 7449468967)) (node (lf 12953575583) (lf 3457321) (lf 12953575583) (lf 12953575583))) (node (node (lf 40134926082057) (lf 136903761928345) (lf 3309933) (lf 40134926082057)) (node (lf 2214846481) (lf 1957999) (lf 92369580261406) (lf 2214846481)) (node (lf 91882494649641645491191824) (lf 17249067201) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1153027620231151776) (lf 3277117) (lf 1153027620231151776) (lf 1153027620231151776))) (node (node (lf 1946361877) (lf 23623073824) (lf 3408249) (lf 1946361877)) (node (lf 55528894275589) (lf 13577312605488510992464) (lf 2080894) (lf 55528894275589)) (node (lf 1482900) (lf 3383707) (lf 1482900) (lf 1482900)) (node (lf 6912860231) (lf 3293509) (lf 6912860231) (lf 6912860231))) (node (node (lf 10256524826167014998022) (lf 61029808136231) (lf 3506559) (lf 10256524826167014998022)) (node (lf 1384584) (lf 17114783975) (lf 131954281152576) (lf 1384584)) (node (lf 35738221977629) (lf 3244315) (lf 35738221977629) (lf 35738221977629)) (node (lf 181425459019852) (lf 3178833) (lf 181425459019852) (lf 181425459019852)))) (node (node (node (lf 1543577607) (lf 7583965201) (lf 3473761) (lf 1543577607)) (node (lf 1302559) (lf 66527500738601) (lf 139648178307096) (lf 1302559)) (node (lf 35737416622121) (lf 140754267373756) (lf 35737416622121) (lf 35737416622121)) (node (lf 1581121) (lf 3260715) (lf 1581121) (lf 1581121))) (node (node (lf 110511187435657) (lf 8255152219) (lf 3342703) (lf 110511187435657)) (node (lf 4362346513) (lf 69826572574767) (lf 125354929586206) (lf 4362346513)) (node (lf 3557187603) (lf 1157564758855909568) (lf 3557187603) (lf 3557187603)) (node (lf 5167980613) (lf 3244351) (lf 5167980613) (lf 5167980613))) (node (node (lf 1946329093) (lf 1876069) (lf 3506553) (lf 1946329093)) (node (lf 56627600613383) (lf 13577312605488242360368) (lf 125355600674856) (lf 56627600613383)) (node (lf 2015422) (lf 3293455) (lf 2015422) (lf 2015422)) (node (lf 1646665) (lf 3293511) (lf 1646665) (lf 1646665))) (node (node (lf 13745439023113) (lf 16510730471) (lf 86871082516496) (lf 13745439023113)) (node (lf 163831125229612) (lf 25233924200) (lf 131954818023496) (lf 163831125229612)) (node (lf 12953559221) (lf 3522847) (lf 12953559221) (lf 12953559221)) (node (lf 7315497029) (lf 3375445) (lf 7315497029) (lf 7315497029)))) (node (node (node (lf 2617434119) (lf 6241689621) (lf 3162467) (lf 2617434119)) (node (lf 10551816850933027127310) (lf 62129453998121) (lf 98966515908636) (lf 10551816850933027127310)) (node (lf 35737416605737) (lf 69827243663423) (lf 35737416605737) (lf 35737416605737)) (node (lf 35738221944865) (lf 3309875) (lf 35738221944865) (lf 35738221944865))) (node (node (lf 1187857) (lf 1810525) (lf 3457393) (lf 1187857)) (node (lf 88521223381137) (lf 13503584177088541343790) (lf 1376296) (lf 88521223381137)) (node (lf 29140480991253) (lf 3227907) (lf 29140480991253) (lf 29140480991253)) (node (lf 5167947781) (lf 3408193) (lf 5167947781) (lf 5167947781))) (node (node (lf 99516339658901) (lf 13134568226422340206628) (lf 3277179) (lf 99516339658901)) (node (lf 26940786663461) (lf 1007667) (lf 105565196386356) (lf 26940786663461)) (node (lf 4094124083) (lf 3277079) (lf 4094124083) (lf 4094124083)) (node (lf 12101532526851584983048) (lf 3457353) (lf 12101532526851584983048) (lf 12101532526851584983048))) (node (node (lf 1261025489527685128) (lf 57731273498697) (lf 109960827043856) (lf 1261025489527685128)) (node (lf 4094009381) (lf 25233924200) (lf 131956831289446) (lf 4094009381)) (node (lf 69823350956091) (lf 3162407) (lf 69823350956091) (lf 69823350956091)) (node (lf 5436465167) (lf 3539285) (lf 5436465167) (lf 5436465167))))) (node (node (node (node (lf 141838207991812) (lf 1712209) (lf 3490135) (lf 141838207991812)) (node (lf 972865490711134356) (lf 66527500755017) (lf 92369177608216) (lf 972865490711134356)) (node (lf 7449485359) (lf 8523833435) (lf 7449485359) (lf 7449485359)) (node (lf 69823216607263) (lf 3326247) (lf 69823216607263) (lf 69823216607263))) (node (node (lf 40134925950983) (lf 22951804950) (lf 3359079) (lf 40134925950983)) (node (lf 35736342749209) (lf 1639370194458083372) (lf 131951865233436) (lf 35736342749209)) (node (lf 35737416572945) (lf 9445881521099734106302) (lf 35737416572945) (lf 35737416572945)) (node (lf 1441187618913386528) (lf 3522869) (lf 1441187618913386528) (lf 1441187618913386528))) (node (node (lf 1677893651) (lf 6241787937) (lf 3391859) (lf 1677893651)) (node (lf 55528894308389) (lf 62129856913457) (lf 1884262) (lf 55528894308389)) (node (lf 1387141674136010772) (lf 3326211) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 5302198343) (lf 3178821) (lf 5302198343) (lf 5302198343))) (node (node (lf 1677910023) (lf 1876164) (lf 3383707) (lf 1677910023)) (node (lf 10920940892388331929608) (lf 17114800375) (lf 139650057355316) (lf 10920940892388331929608)) (node (lf 1548349) (lf 3424537) (lf 1548349) (lf 1548349)) (node (lf 936859236700815496) (lf 3293515) (lf 936859236700815496) (lf 936859236700815496)))) (node (node (node (lf 2483200005) (lf 7583965261) (lf 3375457) (lf 2483200005)) (node (lf 10404369013426366930962) (lf 62129454227529) (lf 125354526933016) (lf 10404369013426366930962)) (node (lf 7449600047) (lf 17248919741) (lf 7449600047) (lf 7449600047)) (node (lf 17114341567) (lf 3522857) (lf 17114341567) (lf 17114341567))) (node (node (lf 79791760533807327459983364) (lf 16644776136) (lf 3342701) (lf 79791760533807327459983364)) (node (lf 4362346527) (lf 69826572574823) (lf 98966650126366) (lf 4362346527)) (node (lf 132504104607913) (lf 17249018097) (lf 132504104607913) (lf 132504104607913)) (node (lf 9445602264933595480224) (lf 3309885) (lf 9445602264933595480224) (lf 9445602264933595480224))) (node (node (lf 1677893637) (lf 23622975520) (lf 3424633) (lf 1677893637)) (node (lf 10773348923201055662084) (lf 13577312605488510992432) (lf 98967321215016) (lf 10773348923201055662084)) (node (lf 12617949332) (lf 3178761) (lf 12617949332) (lf 12617949332)) (node (lf 6912794631) (lf 3342661) (lf 6912794631) (lf 6912794631))) (node (node (lf 10671562903) (lf 13208364209916567371846) (lf 3539327) (lf 10671562903)) (node (lf 385069) (lf 2089207) (lf 139650862661696) (lf 385069)) (node (lf 11658630518499585654812) (lf 3277083) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 5436448837) (lf 3211601) (lf 5436448837) (lf 5436448837)))) (node (node (node (lf 2617319431) (lf 101553901283135817486237712) (lf 3490145) (lf 2617319431)) (node (lf 34636831121431) (lf 57731139051561) (lf 86871887822876) (lf 34636831121431)) (node (lf 26941189333009) (lf 137454792966332) (lf 26941189333009) (lf 26941189333009)) (node (lf 35738356260913) (lf 3309867) (lf 35738356260913) (lf 35738356260913))) (node (node (lf 110512261177481) (lf 6241869851) (lf 3375473) (lf 110512261177481)) (node (lf 88521357631641) (lf 69826438291535) (lf 126454441230366) (lf 88521357631641)) (node (lf 1378133375302656018) (lf 3162371) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 6778593349) (lf 3326271) (lf 6778593349) (lf 6778593349))) (node (node (lf 3557007381) (lf 55531981545509) (lf 3539321) (lf 3557007381)) (node (lf 1324083581899038726) (lf 13577312604388730732592) (lf 126455112319016) (lf 1324083581899038726)) (node (lf 16510337174) (lf 3178773) (lf 16510337174) (lf 16510337174)) (node (lf 44535120453701) (lf 3342663) (lf 44535120453701) (lf 44535120453701))) (node (node (lf 18143619768329) (lf 16510673094) (lf 1179664) (lf 18143619768329)) (node (lf 3288703013) (lf 25233924200) (lf 126459138850916) (lf 3288703013)) (node (lf 12953559197) (lf 3178789) (lf 12953559197) (lf 12953559197)) (node (lf 7315628109) (lf 3391829) (lf 7315628109) (lf 7315628109)))) (node (node (node (lf 4764917767) (lf 22817767492) (lf 3309923) (lf 4764917767)) (node (lf 10551816850933027094542) (lf 66527500509225) (lf 105563585773596) (lf 10551816850933027094542)) (node (lf 26941055115281) (lf 210015244730478) (lf 26941055115281) (lf 26941055115281)) (node (lf 1441187619047702576) (lf 3375413) (lf 1441187619047702576) (lf 1441187619047702576))) (node (node (lf 44533509398543) (lf 761947) (lf 3482023) (lf 44533509398543)) (node (lf 106113677893785) (lf 140203907735783) (lf 1474612) (lf 106113677893785)) (node (lf 33538661720085) (lf 3252619) (lf 33538661720085) (lf 33538661720085)) (node (lf 6778560517) (lf 3440961) (lf 6778560517) (lf 6778560517))) (node (node (lf 10470228117) (lf 13134550210374361710628) (lf 3309947) (lf 10470228117)) (node (lf 26940786647049) (lf 811059) (lf 109963242962996) (lf 26940786647049)) (node (lf 8254890043) (lf 3293463) (lf 8254890043) (lf 8254890043)) (node (lf 12101532530700077006856) (lf 3539273) (lf 12101532530700077006856) (lf 12101532530700077006856))) (node (node (lf 1261025489527668744) (lf 57731273498665) (lf 125353990062096) (lf 1261025489527668744)) (node (lf 7315365933) (lf 17181909238) (lf 139653412798566) (lf 7315365933)) (node (lf 35738356146207) (lf 3211559) (lf 35738356146207) (lf 35738356146207)) (node (lf 7449731143) (lf 3359063) (lf 7449731143) (lf 7449731143))))) (node (node (node (node (lf 1409359877) (lf 5436465225) (lf 3539287) (lf 1409359877)) (node (lf 972861642219094152) (lf 66527500754985) (lf 98966247473176) (lf 972861642219094152)) (node (lf 4228243495) (lf 8523833403) (lf 4228243495) (lf 4228243495)) (node (lf 11732417495893935505438) (lf 3375401) (lf 11732417495893935505438) (lf 11732417495893935505438))) (node (node (lf 22541666164741) (lf 2801686) (lf 3457383) (lf 22541666164741)) (node (lf 2214846489) (lf 16175177957) (lf 139648446742556) (lf 2214846489)) (node (lf 62126769446953) (lf 17249067257) (lf 62126769446953) (lf 62126769446953)) (node (lf 141300197744829) (lf 3178813) (lf 141300197744829) (lf 141300197744829))) (node (node (lf 29139004465171) (lf 23623073872) (lf 3252619) (lf 29139004465171)) (node (lf 55528088969221) (lf 62129856716849) (lf 1966192) (lf 55528088969221)) (node (lf 1540277) (lf 3350935) (lf 1540277) (lf 1540277)) (node (lf 6912811079) (lf 3227973) (lf 6912811079) (lf 6912811079))) (node (node (lf 2080563219) (lf 15839568068) (lf 3408255) (lf 2080563219)) (node (lf 10920940892388331913224) (lf 16712130791) (lf 109964048269376) (lf 10920940892388331913224)) (node (lf 35738222026805) (lf 3473689) (lf 35738222026805) (lf 35738222026805)) (node (lf 972888033719779464) (lf 3342667) (lf 972888033719779464) (lf 972888033719779464)))) (node (node (node (lf 4630683653) (lf 7583965257) (lf 3408225) (lf 4630683653)) (node (lf 1286173) (lf 62129454227497) (lf 126454038577176) (lf 1286173)) (node (lf 7449468943) (lf 140754267504860) (lf 7449468943) (lf 7449468943)) (node (lf 17114325151) (lf 3162411) (lf 17114325151) (lf 17114325151))) (node (node (lf 79791760605864921497911300) (lf 14564262040) (lf 3285391) (lf 79791760605864921497911300)) (node (lf 4362346525) (lf 62129856897103) (lf 105563719991326) (lf 4362346525)) (node (lf 131953274978448) (lf 17249018049) (lf 131953274978448) (lf 131953274978448)) (node (lf 1153027620096835744) (lf 3326269) (lf 1153027620096835744) (lf 1153027620096835744))) (node (node (lf 3556974613) (lf 6913040483) (lf 3449251) (lf 3556974613)) (node (lf 10773348927599370608644) (lf 111225344864161882050265136) (lf 105564391079976) (lf 10773348927599370608644)) (node (lf 12617949332) (lf 3293449) (lf 12617949332) (lf 12617949332)) (node (lf 12027736546106405347334) (lf 3211591) (lf 12027736546106405347334) (lf 12027736546106405347334))) (node (node (lf 1253401) (lf 13208364209916567371814) (lf 83572547584016) (lf 1253401)) (node (lf 483373) (lf 2023655) (lf 125357748158536) (lf 483373)) (node (lf 11658617006051033448476) (lf 3326235) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 6241787981) (lf 3293521) (lf 6241787981) (lf 6241787981)))) (node (node (node (lf 4764803079) (lf 132505178546321) (lf 3514795) (lf 4764803079)) (node (lf 34636696870935) (lf 66528037642313) (lf 1277980) (lf 34636696870935)) (node (lf 35737416622097) (lf 140753327849660) (lf 35737416622097) (lf 35737416622097)) (node (lf 35738356260897) (lf 3326251) (lf 35738356260897) (lf 35738356260897))) (node (node (lf 110512261243017) (lf 1558312547454246938) (lf 3408241) (lf 110512261243017)) (node (lf 106113677910173) (lf 69826438291503) (lf 131951999451166) (lf 106113677910173)) (node (lf 1482805) (lf 3187075) (lf 1482805) (lf 1482805)) (node (lf 4899512325) (lf 3350935) (lf 4899512325) (lf 4899512325))) (node (node (lf 3556941829) (lf 59930162274341) (lf 3187075) (lf 3556941829)) (node (lf 1324114368627269638) (lf 141303419347153) (lf 131952670539816) (lf 1324114368627269638)) (node (lf 2015382) (lf 3211543) (lf 2015382) (lf 2015382)) (node (lf 40136939708425) (lf 3375433) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 1261025489527685140) (lf 62129454243941) (lf 98965710602256) (lf 1261025489527685140)) (node (lf 4094042157) (lf 3080313) (lf 131956697071716) (lf 4094042157)) (node (lf 12685058205) (lf 3309861) (lf 12685058205) (lf 12685058205)) (node (lf 5436465223) (lf 3473749) (lf 5436465223) (lf 5436465223)))) (node (node (node (lf 4765048839) (lf 22817767444) (lf 3342691) (lf 4765048839)) (node (lf 1318945) (lf 1941613) (lf 109961632350236) (lf 1318945)) (node (lf 62125695672361) (lf 1720444884832075838) (lf 62125695672361) (lf 62125695672361)) (node (lf 1441187619047702560) (lf 3391797) (lf 1441187619047702560) (lf 1441187619047702560))) (node (node (lf 1543675923) (lf 6241869853) (lf 3506545) (lf 1543675923)) (node (lf 29140078370853) (lf 139654084813006) (lf 1572928) (lf 29140078370853)) (node (lf 1387141674136125476) (lf 3260675) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 11953940561512800755716) (lf 3506497) (lf 11953940561512800755716) (lf 11953940561512800755716))) (node (node (lf 1237015) (lf 13134568226422339960868) (lf 3342715) (lf 1237015)) (node (lf 10920688686960707141640) (lf 203417839222834) (lf 125356405981236) (lf 10920688686960707141640)) (node (lf 4228341811) (lf 3326231) (lf 4228341811) (lf 4228341811)) (node (lf 119310502109321) (lf 3162443) (lf 119310502109321) (lf 119310502109321))) (node (node (lf 119307280507029) (lf 66528037642343) (lf 85772107743256) (lf 119307280507029)) (node (lf 3288719399) (lf 140754200477912) (lf 139654083887216) (lf 3288719399)) (node (lf 69823350956079) (lf 3227943) (lf 69823350956079) (lf 69823350956079)) (node (lf 5302181903) (lf 3408215) (lf 5302181903) (lf 5302181903))))) (node (node (node (node (lf 2483101701) (lf 62127843434569) (lf 3359067) (lf 2483101701)) (node (lf 972865490711134344) (lf 57731273269289) (lf 105563317338136) (lf 972865490711134344)) (node (lf 3154436111) (lf 1702429936633724986) (lf 3154436111) (lf 3154436111)) (node (lf 11732696719070832476190) (lf 3408169) (lf 11732696719070832476190) (lf 11732696719070832476190))) (node (node (lf 22541666230281) (lf 22951804950) (lf 3178861) (lf 22541666230281)) (node (lf 35736342749201) (lf 15906676941) (lf 1294366) (lf 35736342749201)) (node (lf 62126769446929) (lf 17249067249) (lf 62126769446929) (lf 62126769446929)) (node (lf 869299194305052832) (lf 3195197) (lf 869299194305052832) (lf 869299194305052832))) (node (node (lf 3556941843) (lf 193520221159456) (lf 3375481) (lf 3556941843)) (node (lf 55528894341157) (lf 62129454063665) (lf 2031736) (lf 55528894341157)) (node (lf 12617949332) (lf 3547567) (lf 12617949332) (lf 12617949332)) (node (lf 4899528711) (lf 3260741) (lf 4899528711) (lf 4899528711))) (node (node (lf 2080563207) (lf 61029942616135) (lf 3441023) (lf 2080563207)) (node (lf 1441961) (lf 2040055) (lf 126456722931776) (lf 1441961)) (node (lf 35738221977645) (lf 3522841) (lf 35738221977645) (lf 35738221977645)) (node (lf 745551) (lf 3359055) (lf 745551) (lf 745551)))) (node (node (node (lf 4630814725) (lf 5436416017) (lf 3440993) (lf 4630814725)) (node (lf 51129237069845) (lf 66527500738633) (lf 131951596797976) (lf 51129237069845)) (node (lf 1450033) (lf 140754267504828) (lf 1450033) (lf 1450033)) (node (lf 139650863194270) (lf 3244331) (lf 139650863194270) (lf 139650863194270))) (node (node (lf 92919001391241) (lf 16644776088) (lf 3309935) (lf 92919001391241)) (node (lf 4362346521) (lf 69826572574799) (lf 109961766567966) (lf 4362346521)) (node (lf 3959857203) (lf 17248952513) (lf 3959857203) (lf 3959857203)) (node (lf 1613893) (lf 3211583) (lf 1613893) (lf 1613893))) (node (node (lf 29139004465157) (lf 194620404039779) (lf 3473785) (lf 29139004465157)) (node (lf 56628003282983) (lf 13577312605488510795824) (lf 109962437656616) (lf 56628003282983)) (node (lf 1556630) (lf 3326217) (lf 1556630) (lf 1556630)) (node (lf 13826064583) (lf 3227975) (lf 13826064583) (lf 13826064583))) (node (node (lf 18143619768341) (lf 13208337187768711561254) (lf 85771570872336) (lf 18143619768341)) (node (lf 483375) (lf 2039929) (lf 126457259802696) (lf 483375)) (node (lf 106115557138589) (lf 3359007) (lf 106115557138589) (lf 106115557138589)) (node (lf 6241755205) (lf 3342673) (lf 6241755205) (lf 6241755205)))) (node (node (node (lf 1543626759) (lf 1786067) (lf 3539297) (lf 1543626759)) (node (lf 10551816850933027127318) (lf 66528037642281) (lf 92369446043676) (lf 10551816850933027127318)) (node (lf 62126769446959) (lf 2089087) (lf 62126769446959) (lf 62126769446959)) (node (lf 35738356162593) (lf 3244337) (lf 35738356162593) (lf 35738356162593))) (node (node (lf 9961593105863934074886) (lf 14832853203) (lf 3441009) (lf 9961593105863934074886)) (node (lf 88521357598865) (lf 13503521126143398363182) (lf 139648580960286) (lf 88521357598865)) (node (lf 33538661834789) (lf 3195139) (lf 33538661834789) (lf 33538661834789)) (node (lf 6778626117) (lf 3375425) (lf 6778626117) (lf 6778626117))) (node (node (lf 83417800140907063963435012) (lf 13134568226422340206660) (lf 3219847) (lf 83417800140907063963435012)) (node (lf 1384489) (lf 1007715) (lf 139649252048936) (lf 1384489)) (node (lf 4228358203) (lf 3227927) (lf 4228358203) (lf 4228358203)) (node (lf 12101532530700077023300) (lf 3424585) (lf 12101532530700077023300) (lf 12101532530700077023300))) (node (node (lf 1261021641035644936) (lf 66527500755045) (lf 105562780467216) (lf 1261021641035644936)) (node (lf 7315267629) (lf 25233924200) (lf 139653278580836) (lf 7315267629)) (node (lf 1564735) (lf 3326245) (lf 1564735) (lf 1564735)) (node (lf 7449747535) (lf 3490133) (lf 7449747535) (lf 7449747535)))) (node (node (node (lf 1122313) (lf 22817570836) (lf 3391845) (lf 1122313)) (node (lf 18144022470681) (lf 62129722662957) (lf 125354795368476) (lf 18144022470681)) (node (lf 35737416605713) (lf 210015244730430) (lf 35737416605713) (lf 35737416605713)) (node (lf 11806208975238779502624) (lf 3473717) (lf 11806208975238779502624) (lf 11806208975238779502624))) (node (node (lf 3422740499) (lf 761933) (lf 3539313) (lf 3422740499)) (node (lf 55528357437477) (lf 1974385) (lf 1638472) (lf 55528357437477)) (node (lf 1387141674136125460) (lf 3293443) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 13691846853) (lf 3522881) (lf 13691846853) (lf 13691846853))) (node (node (lf 1677910035) (lf 15839568068) (lf 3416479) (lf 1677910035)) (node (lf 10920940892388331929636) (lf 2056439) (lf 126455917625396) (lf 10920940892388331929636)) (node (lf 8254906427) (lf 3375385) (lf 8254906427) (lf 8254906427)) (node (lf 972891882211819716) (lf 3195211) (lf 972891882211819716) (lf 972891882211819716))) (node (node (lf 720660063086346376) (lf 62129454243913) (lf 86871619387416) (lf 720660063086346376)) (node (lf 4228259887) (lf 16712122584) (lf 4228259887) (lf 4228259887)) (node (lf 69823350956063) (lf 3260711) (lf 69823350956063) (lf 69823350956063)) (node (lf 12322920481182758518798) (lf 3424599) (lf 12322920481182758518798) (lf 12322920481182758518798))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x88227fc1c50441 0x117c20f45018392 0x51a281c435083f 0x118c1fd450582de) (w 0xc72284c3d50a0f 0x141c1af450b8556 0x118c230450d844a 0xdfe216837e8a1f)) (q (w 0x144627082a509b9 0x144e18483290621 0x14561fd846307e1 0x117c1dc45178442) (w 0x146e18483108a33 0x102a28ec1710a25 0x1486230851f88c6 0x110416e45238496))) (q (q (w 0x10ec20044418692 0x6340a94525884a 0x117c1f9452785d6 0xfea294c40d07e7) (w 0x14ae110851f8a3e 0xef4209c4150825 0x146628c839c8a5b 0xc3a297c52709d5)) (q (w 0x118c1db45318612 0x14d623184328a67 0xd6a29bc2e705fd 0x10241f143418682) (w 0xd6e07881e90726 0xe5229cc1fd0441 0x11221cac0f1068a 0x54a29dc39d08be)))) (q (q (q (w 0xb6c12d453d85d6 0x15060ba83108a7f 0xd5a2a1c1770341 0xd141ae4357888a) (w 0xe7622f839c86bb 0x5041fb84150741 0xfd22a3c21f0a8b 0x96c10f84210876)) (q (w 0x152e0ba81468a93 0xfda299c53308c1 0x113422543f7882a 0x1122225c2f30776) (w 0xbd410f854d87e6 0x154623184228a9f 0x5522a9c303063d 0xe4c078455585d6))) (q (q (w 0x118629a84608727 0x102c1a483fb0449 0x6b229ac24b0693 0x2020d6c0bb02e6) (w 0x11341ff40818062 0x155e110846707ff 0x1566055817f0341 0x103c1ebc44d07ad)) (q (w 0x156e2228338881f 0xf822aec003071e 0x156e0f480030ab6 0xbfa2afc44507c1) (w 0x15860e882e5045a 0xd0a153c2a704c1 0x104c1224343868a 0x100e20a8402868b))))) (q (q (q (q (w 0xa3420ac0c301bd 0x904029821c8ac7 0x159e29582488acb 0x6722b4c5290491) (w 0xd9a28cc13f0a32 0x8441254367868e 0x15b60d9821a8ad7 0xa2b7c0490931)) (q (w 0x87219cc33b0672 0x6cc26e433b8a2e 0xd1c1c544db89b6 0xd1e1a383a28717) (w 0x3c21d1c55d01e1 0xf840f4438f871e 0x10e621d843887c3 0xcac27e45178822))) (q (q (w 0x4942b1455d864a 0x15ce02681408ae3 0x15ba1ecc43b07b1 0xb6418f456f809a) (w 0x15de11f821a8aeb 0xcce19a83330005 0xcea19ac189034d 0x10ec1c4433b8482)) (q (w 0x9221b2c3650713 0x15a410e45798482 0x15ee02680af0ad3 0x1d41dd844d06c5) (w 0xc8e184832286c7 0x92a1ddc5650949 0x14c19d444d8a3e 0xbfe11482fe8677)))) (q (q (q (w 0x9121c2c4630709 0xd4044451f8a3e 0xd8c0d140898452 0x15f60bf831e86c7) (w 0x9622bfc06b02a5 0xc6a2c0c14105b6 0x118416845838556 0x16160d9821e88c3)) (q (w 0x8721fdc38507f5 0x12b228ac2250a2a 0x14be02e80610a5e 0xd6a15ec2010579) (w 0xb2a159c2b3056a 0x10ec21245038a06 0xe161c28422884b 0x111a210c43b0841))) (q (q (w 0xbc411284238a0e 0xbac0c581508877 0x15362a6821c8b0f 0xa94187458985e2) (w 0xd0e1a18002861f 0x162e14b829109e9 0x9b2299c5330641 0xbb40a9458d849a)) (q (w 0xc840bb814e8b1f 0xefe1e083be8b23 0xc4a2c9c24d04dd 0x14f22cac29d0602) (w 0x6240a745978316 0xdc61e083708b33 0xf121e0c06b0105 0xf160de81e90abe)))))) (q (q (q (q (q (w 0x157e14d829709e1 0xbea2cdc06b0a4d 0x16428242fb85ce 0x15fe173857e8a0b) (w 0xa19fc33f0005 0xcf40014337866e 0xcf61c680f08007 0x4ca078c39101e1)) (q (w 0xf740f441338732 0xe461ef81e8871b 0x7a21ccc3e303d1 0xf9c0ff41e987ca) (w 0x8d6203823483ff 0x93a1eec41d049d 0x106412743df8836 0xb7622182dc849f))) (q (q (w 0xc1a1f1c459060d 0x116c18343e588ba 0xdbe231836e860f 0x8d20ffc46303fd) (w 0x117c16e423588c6 0xde622a837885bb 0xe3219ec4550679 0x1154127438d88aa)) (q (w 0xe9e22b83a6849f 0xe4219bc457066d 0x11141be439188ae 0xf3e22283ce86fb) (w 0xa1e3c42d078d 0x10b40784003885a 0xd36204834c81e3 0xf221a8c40906a1)))) (q (q (q (w 0x10241e843c98812 0xf9e20483ec87a3 0xe6219fc409067d 0xed41d943998812) (w 0xdde1da83768767 0xe0a1b6c3b506d9 0xed41a74383876a 0xeb61da83ac869f)) (q (w 0x68a1dac0c30b01 0x14fc09e43ed8896 0x4bc1d1413d8186 0x107c09e44078262) (w 0xbb4139413d873a 0x106615585908813 0xbce179853b027d 0x96c07b81f106b5))) (q (q (w 0xaec138441b84b2 0x10b61f9821e883b 0xe8e06780d10745 0x110e104820b03d1) (w 0x10a61cc84290545 0x8ec2a985210491 0x112e020821e888b 0x92222ac23b0435)) (q (w 0x62c25b44578476 0x3c41d444598312 0xb242ca831a81e3 0x117614e82c888b7) (w 0x117e1d983050309 0xc720c0c181063d 0xc8218ec0ff0206 0xa82231c0ff0206))))) (q (q (q (q (w 0x3dc290c38d084e 0x976006825c8a77 0x14fe109838d07d1 0x9ba2c0c0f70541) (w 0x3f42c6426f8036 0x12c03d41038206 0x10842274595804a 0x167612682f704b2)) (q (w 0x9ba2cfc171028d 0xd9c229426f8032 0x976062825c8b43 0x14ea2d1c1710289) (w 0xc1418f45a583e6 0xca427445a782f2 0xcbc27e45a9864e 0x95a27ec5a909d6))) (q (q (w 0x8540f1425783e6 0x92c0fb831a842b 0x1ec1b280e48b53 0x16ae0bb831e86cb) (w 0x146a2d6c17b0341 0x4641c9451b864e 0x103c0ed45af8222 0x169c1ad440f8496)) (q (w 0x14ce29981a08b63 0x14ca298c3250a61 0x4542d645b382fe 0xfcc22482f4822b) (w 0xc1ac80688b5b 0x16de05685788b6b 0xc822dcc2a50619 0x10e416845bb88d2)))) (q (q (q (w 0x5be0b784968b7b 0x159a1a4c3490491 0xa2426a45bf838a 0x2b42b445c189a2) (w 0x17411245c38482 0x171e15583208b8b 0x80c0f145c982fe 0xccc1e181bc83c7)) (q (w 0xac4182835a8b97 0x884190831f03f6 0x16ea2e6c5070a1e 0x2ac12545cf8806) (w 0x174e17282708ba3 0x175602f80630685 0x7fa2ebc1e9044a 0x141c15781c30a72))) (q (q (w 0x1496292826a83ff 0x9d412c42238446 0x108c17a4539849a 0xc560b983148847) (w 0xca418481730621 0x176e09581ac8bb3 0x202162c2c50641 0xe6c09f4081816e)) (q (w 0xa9413045dd8882 0x16e618485b88bbf 0xb3a2f0c12505a1 0x5d418742cf8872) (w 0x2c41f6430f8612 0xa94193830c8bc7 0xc9417e430d8612 0x179e11485368bcb))))))) (q (q (q (q (q (q (w 0x9cc1388201039d 0x8060af819a839f 0xbfa2f4c37d01a9 0x5d424d45eb85ca) (w 0x17be039824a8bdb 0x17c602380550685 0x17ce141829509f1 0x892203c407027d)) (q (w 0x3c2da44238846 0x86409f81430262 0x17de0fa81cc8beb 0x17e611d8399060d) (w 0x168603a85a105ed 0x92a211c0610845 0xf9c21741e383c6 0xc6c2d482b70426))) (q (q (w 0x2bc125824903da 0xaec1748322856f 0xc8e1a7802a8577 0x8aa1f3c1d30489) (w 0x16a6041807f006a 0x5ac0de83c70751 0x17ee10181de8753 0x8822fec0af0491)) (q (w 0x17140a745ff83ea 0xaee19382ba8c03 0x164a171c2e30bc9 0xba420e459384ee) (w 0xc3e193830e883b 0x4522cec2770b39 0x2ac2d940a7814e 0x7fe10381fe822b)))) (q (q (q (w 0x81e11d823f03d1 0xbea2d9c0c90281 0x17c410345e58656 0x1d2301c56d043e) (w 0x71413540758a1a 0xc56194831484d7 0x17c286c1c90ab5 0x15a302c2250442)) (q (w 0x88202bc33306a6 0x3cc06643538386 0x3f408482d081e7 0xb4407b84288c0f) (w 0x118419040f78592 0x7c414f835a88c3 0xc6a0f8c25b04b2 0xf4c0e646098606))) (q (q (w 0x92c0f682488c17 0x15d405585188c1b 0x5c1a1460f82fe 0x23c02280970132) (w 0x5c04c4045809e 0x11c2f8808b012e 0x7dc0f4836d008a 0xdbc124824b0c1a)) (q (w 0x2ac1de8413076e 0xc7c18285530642 0x5fc055819d02fe 0x47c1ad40178c1e) (w 0x116125860d0a7e 0x7a201bc0370131 0xefc0ce404f8be2 0x2ac0bf801708d6))))) (q (q (q (q (w 0x25e199834a811f 0x5042d980c3005a 0x32c19f8374805b 0x15cc01680db000e) (w 0xbc0434007809a 0x834168402d8172 0xb742fc821c8197 0x8ec2b440db87e6)) (q (w 0x110419083e2823f 0x70c0eb419d8a1e 0x8e418941f7840a 0x71c2f883dc840b) (w 0xf402b434b838a 0xef60d8855a80af 0x7321f1c2ed02a9 0x16221e7c3e1079e))) (q (q (w 0x141c3004553809a 0x1de1b380768bf3 0x182a1a2c3450879 0x1ac0a746018686) (w 0x153611d854c8c17 0x962307c1950495 0x63a07cc0f901f6 0x304072418f80d6)) (q (w 0x25e04b802a8c23 0x922309c0af0341 0xe142c64615840e 0x147c1104385882a) (w 0x834122451f838a 0x155e2ab85828c2f 0x4640724619838a 0x9a4071461b817e)))) (q (q (q (w 0x3140dd825a8c3b 0x3440e585928c3f 0x188e08280e28c43 0x189621d806f0b11) (w 0xe4a313c4430495 0x7a2314c17d02f2 0x1642d4462b83f6 0x160c16b826c8c5b)) (q (w 0x42c13645838556 0x7ec168426d820a 0xcdc1e685f7039a 0x894110805f00c6) (w 0x18c600d80568c5f 0x111c283843b0442 0x314072463385ee 0x1842d040c5800a))) (q (q (w 0x3c07240a38146 0xd0c0e582268c6b 0x18a419046378baa 0x66a31cc1bd0792) (w 0x566099815d02b2 0x5760db82570435 0x16342c981fb0571 0x10c42c0859d01b2)) (q (w 0xe4a081c1030856 0x18dc19f81030b4e 0x95e31081110232 0x163406f80bf0565) (w 0x95c02f82248863 0x111c28785510a0e 0x87c0dd821d03de 0x95e17b844907e6)))))) (q (q (q (q (q (w 0xada2c9c5070c09 0x3e40c382d7049a 0xfb40ab816d01d6 0x8820c3c0af0c26) (w 0xfb612582b78bee 0x107c1df818704ae 0x104c223850f0a0e 0x9040d980a308a2)) (q (w 0xd9c03d8027043a 0xebc2ea83d308a6 0x17c19f83ab066e 0x6ec05785a100c6) (w 0xbdc22483f3043e 0x18bc2808206804f 0x16842ea8027024a 0x10e42238507015e))) (q (q (w 0x6ec0d9821d089e 0xbdc22483f3043e 0x7a428083ec804f 0x168403185d507a6) (w 0x6cc0dd80af0476 0xfcc10e821f03de 0x104c22385070892 0xaea051c2f708a2)) (q (w 0x8ec1f04187831a 0x884306824903ea 0x95e19c818d8496 0xfb6057850700c6) (w 0x104c2238507044a 0x10c02582f708a2 0x153417b40a38146 0x16860b885ec8a9b)))) (q (q (q (w 0x126a0a5c0410295 0x52a2f6c4a50b2e 0x164c2a680490b42 0x28c126861f02ba) (w 0x112420f83f3088e 0x52e21d806305ee 0x146c189845d09d1 0x13ea189c4eb0612)) (q (w 0xc4c22c85130b1e 0x118c31143138b42 0x92c182818500e6 0xc4c22cc31b0642) (w 0x904189c23900ba 0x114c1c580a308bb 0x10e422884130a1e 0xebc10e8061089e))) (q (q (w 0x18040fd81f5066e 0xfcc10f81b30376 0x10ec02f80630892 0x111c28382210296) (w 0x3f406a454d85ee 0xc4a2c7c0e101ca 0xe2c10381f503f6 0x1144209850f08a6)) (q (w 0x141c110844f0872 0x10ec03082f7088e 0x15b42fb82468627 0x11241f980a30626) (w 0x141c11084510826 0x17541e9806f0092 0x12c19b8447075e 0x18c0a5854d00be))))) (q (q (q (q (w 0x81a0a5c2f70876 0x7407043138baa 0x87c0dd83128a9b 0x5bc0a34593843a) (w 0x7242c980410092 0x6240a982ed09a6 0x88402e80610952 0xfcc05184cd0876)) (q (w 0xbdc22385070892 0x117c19040a38296 0x13ac0a5c2070636 0x38406782690a4e) (w 0x7242e58009001e 0x143c229838b038a 0x884031805f00ba 0x87c0f784470a0e))) (q (q (w 0xbdc22483f3043a 0x5be21d8061095a 0x110406680ed0265 0xdec1ba82310b1e) (w 0xf7401481c30bae 0x17542e58337067e 0x141c110806300be 0x1024273402983de)) (q (w 0x5bc28382210382 0xc6a099c2f7088e 0x2bc2ca416f8602 0x12b60e285cb08bf) (w 0x4d4256845f0051 0x18c02f85070442 0x87410f813303de 0xfcc229838b06ce)))) (q (q (q (w 0x10ec17b84470892 0x91e0f582468267 0x35222fc21b0b96 0x3cc06680e301d6) (w 0x1bc12b40cd8b1e 0x104c05181330096 0x10ec031805f08a2 0x3ce17b84470a0e)) (q (w 0x12da099c1910295 0x8e428e8133066a 0x33c134810f02e2 0x165407080e5013a) (w 0x7242e58009001e 0x114c1c58367038a 0x184031805f0a1e 0x111c28382210876))) (q (q (w 0xfcc10e821f03de 0x1172099c2f70892 0xec40e685f703f6 0x163c1c0837d07a2) (w 0xa40da8009001e 0x114c1c581350266 0x10e422884130a1e 0x10ec0308063089e)) (q (w 0x64422385070442 0x11241f9821d043e 0x7142e5413385ee 0x884031805f0052) (w 0x1852014c1ef0a0e 0x3340e484510826 0xcdc1bd833f06ea 0x88409a84530716)))))))) (q (q (q (q (q (q (q (w 0x175417b84470a0e 0x4cc025806f00e2 0x10ec02f806301e6 0xc1c22040a38146) (w 0xdec1ba80cc81e7 0x172a099c337067e 0x1ea0a5c00903aa 0x2403d4257815e)) (q (w 0x28e05184b8866b 0x55417682eb09f5 0x3c6078816a85d7 0x11621d8c2690b1d) (w 0x43c16643d180c2 0xaec0d5829d09c2 0xf442718329062a 0x136405a818902e6))) (q (q (w 0x6cc26f85f703f6 0xf4c10383af004e 0x175419b80290c0a 0x104c28784530716) (w 0x17c227843908a2 0x111c283822100c6 0x87c21d80610956 0x126411f823b0472)) (q (w 0x11241f9821d0482 0xe0c1d8402785ee 0xa607081e901ee 0x138401481fb08b5) (w 0x144c0d584e3065e 0x1364087818902e6 0x274057824301ca 0x942ca81bb001e)))) (q (q (q (w 0x8fc1208499004e 0x87410f82390476 0xfcc229838b06ce 0x113c21c850f0892) (w 0xbdc22385070442 0x10ec03084ab00c6 0x9e0fa824a804b 0x12c03785d503d2)) (q (w 0x11442098221004a 0x10ec17b84470a0e 0xa40db85768053 0x1bc22483f308ae) (w 0x1144209843b004a 0x81c22f402985ee 0xa406681c50392 0xcdc19f837b06ea))) (q (q (w 0x12c03780710baa 0xfcc229838b004a 0x17c22884130892 0x141c110843b00c6) (w 0x163a012c2f7088e 0xdec30281f50bde 0x30c2ea8337040e 0x104c229838b0376)) (q (w 0x10ec031805f08a2 0x87c22385070442 0x13410e823f0476 0xa617b844907e6) (w 0x17542e581c303d1 0x3c2038c06300be 0x39409780f501fa 0x3c2b9814301c2))))) (q (q (q (q (w 0x52c03d80af00e2 0x87c11d823f0052 0x942b2804d043a 0x10ec110805f00c6) (w 0x114c1a3838b06ce 0x111c283844907e6 0x50a012c0a305ee 0x18aa014c167018e)) (q (w 0x18a418f83210462 0x15d2063c33f016b 0x2bc0c640f1832a 0xbcc075816a81ef) (w 0xc8416c8305030a 0xb2426a41ab8636 0x135c18a82bb053a 0x3dc26681890356))) (q (q (w 0xeac26985f703f6 0x18141e98207075e 0x175419b833f0672 0x104c28781bb0366) (w 0x8e4227843908a2 0x125c11d821f03de 0x111c28382210aca 0xbdc22483f3043a)) (q (w 0x184254806300be 0x28c265804d0876 0xecc0c240f7804a 0x15d40fd810b03d2) (w 0x58c28984d70636 0x50c26682d9025e 0x1ec00780af0ae6 0x18407b814b00e2)))) (q (q (q (w 0x10ec110805f00c6 0x87c11c81ef0476 0x94265804d043a 0xd1c1f985070a1e) (w 0x114c224844706ce 0x37a012c0a305ee 0x2d42d780d5017e 0x40a038c5a70702)) (q (w 0xcfc1a18159024a 0x15441268441007e 0x4140b6819a8147 0x37c06a80ef01d6) (w 0x94c2c7802b0246 0x11041d38383069e 0x73401f83cd07a6 0x28e00d80a30c02))) (q (q (w 0xae42ce80d90b19 0x33205ac1250a76 0xe341f0837306fa 0x3ae02c854a81b3) (w 0xf741b983830199 0x8c406c40f7849e 0x4cc01f80f70882 0x6d40e1855a81b3)) (q (w 0xde41bb80cc81ef 0x3360de83c30796 0x31a081c11d0b99 0xb540ef40c78686) (w 0x8e410285410662 0x42e120847d02ea 0xf3c2d782690861 0xc0418d81fb0732)))))) (q (q (q (q (q (w 0xbbc18b85a70216 0x121c244823b0382 0x4942fd82d282b3 0x146c102848f053a) (w 0x5d40ac84910612 0x8bc23e84870912 0xe2c01282ef090a 0x10e4287855108a6)) (q (w 0x6c0e08239089e 0xbdc22385070442 0x126a0acc2410876 0x65c190416d81d6) (w 0xd6c0fa81fb0496 0xd6a0cbc5a70222 0xe3a0d5c1c9019e 0x7ec190817d0bd2))) (q (q (w 0x65c07181ab079e 0xe2c0b685a70c36 0x1144209850f08a6 0x111c28382210036) (w 0x90411d843b05ee 0x46608c8196839b 0xd3c07c85e30055 0x72421882070356)) (q (w 0x107c229838b049a 0xbdc22385510892 0xd3403841978476 0x2c40be802b069e) (w 0x7d40fd824b0642 0x169c08c8197079e 0x143c229838b02da 0x88400d84510826)))) (q (q (q (w 0x10ec17b84470a0e 0x1c60e682410476 0x38c0d5840909bd 0x8840e081ef0c36) (w 0x73628785a70a0e 0x2c4270821508e9 0x7d40fd824b0bc2 0x73400f8197079e)) (q (w 0x136426d85a70232 0x143c229838b00e2 0x113c21c84510826 0x6c0e081ef035e) (w 0xbdc22385070442 0x6ec128823b0876 0x10bc05a40718366 0x2d60888399079e))) (q (q (w 0xbaa088c0eb0949 0x2d605a81978a02 0x28c183815b0401 0x2d40cb80a38732) (w 0x1544283805d02da 0x56c22040b58036 0xe2c1df80b4832f 0x141c11081ef08a6)) (q (w 0x8ec21d82f7088e 0x1c40d981bb0482 0x13840188214816b 0x704091812508ea) (w 0x12ac0c384e0839b 0x7ec26f85d10bc2 0x141c051850103ea 0x136426d81cd09c6))))) (q (q (q (q (w 0x6cc0ac8071016a 0xefc01282510376 0x114420984530716 0x7bc0d7844f0872) (w 0xbdc22385070442 0x1c6120823b0876 0xf141ae800100d1 0xc6c0fd80a3840e)) (q (w 0x6bc244810b0602 0x8ec00d81c103de 0x75406c40b5862e 0x141c27f81b50386) (w 0x2d206cc01b03de 0x8ec0f781190ab2 0x56624382ef045e 0x7841e7801f0c39))) (q (q (w 0xb4c165820303ea 0x814247829d024a 0x5642488309061e 0x11f424381750912) (w 0xbbc242848b045e 0x1144209850f077e 0x7bc0d7844f0872 0x90411d801b0382)) (q (w 0xe2c283822101b2 0x10ec17b844708a6 0x8ec0f780a2803f 0x33419183ca8147) (w 0x2431a40cd837a 0x7d412580b1019a 0x4642ac80a30a02 0x6c2288413077e)))) (q (q (q (w 0x8840f7823b01b2 0xe2c223850f0a0e 0x46621d82f708a6 0x90408c816d09b1) (w 0x4941094119803e 0x3c2e880e50246 0xf1405183e90012 0x56611d81ef071a)) (q (w 0x4442cd80eb0925 0x6c0ac81f50ba2 0x144412f41878482 0x13740fa81fb0bc2) (w 0x46425e818702b2 0x9403880d9003e 0x114420984530716 0x6c0d7844f0872))) (q (q (w 0xbdc22385070442 0x7ec1e7401f8876 0x10c405f841a80e3 0x93413482b50566) (w 0xc840678184817f 0x110418280bf0b1a 0xd0c126803f00ca 0x154410383cf0766)) (q (w 0x2fe11d801b0a1e 0x17405f81fb0b21 0x64428382210a1e 0x112420f84530716) (w 0x2fe21d82f7088e 0x466282851d0949 0x138c0c3c5d90931 0x2fc2408119039b))))))) (q (q (q (q (q (q (w 0x8e401281bb0366 0x2fe00f824103de 0x6a40d3832f0259 0xc8401c809d02ee) (w 0x7d40fd80cd0496 0x88400d83c50a02 0x7ec13483ce8073 0x3840a781770642)) (q (w 0x5c401c8009001e 0xe6110801b00ba 0x194066c5990955 0x88400d805d0b96) (w 0x5dc08184e080cb 0x43c0d681a7065e 0x194004800f01ca 0xe424c80bb02e6))) (q (q (w 0xe6283850f0902 0x1740c885050bd9 0x12040e682410876 0x7c05f80d90072) (w 0x114c1c5843b004a 0x141c11084510826 0x7bc11c82f7088e 0x87410f82410476)) (q (w 0x7e17b844907e6 0x120201cc16d090d 0x2fe01c80658232 0xb7c18085ab02a5) (w 0x1400580e481b3 0x155408884908207 0x44c1c7410f80ba 0x2f40b381428223)))) (q (q (q (w 0x3940c985748227 0x2400781410286 0x87c08981ef018e 0x2f407a8142818f) (w 0x466182818081eb 0x4b607a8463071d 0xc7c0fd830303d1 0x3e40a5414f8642)) (q (w 0x5040a180e505b6 0x53c0c1838f017a 0x1102096c119025a 0x6c407b834b0606) (w 0x4ca0a9c0470366 0xa82099c00d0366 0x30c1da814301f6 0xd1c1c5812c82db))) (q (q (w 0x7bc287841f08a6 0x11241f9821d043e 0x88400d83430672 0x10ec17b84470a0e) (w 0x141c110801b0b6a 0x4b621d82f7088e 0x6060ea81c50b1d 0x6ec0a081310259)) (q (w 0x87c22983470186 0x60e17b844907e6 0x163c0d5823d02d5 0xe3c19e837d074a) (w 0x39409780fd01ea 0x240a0814301c2 0x114c1a3838b0182 0x111c28382210036))))) (q (q (q (q (w 0x87410f81ef0876 0x69e17b844907e6 0x15e402880a10b69 0xe426c4051807a) (w 0xdfc280858e8073 0x6a61aa83590722 0xe3c0d5837d0b1d 0x24c12541ab81c2)) (q (w 0x9a429f8321035b 0x6b20e6c50109fe 0xe440d6c14f03ea 0x7342c7837b0706) (w 0x4640d5811d0236 0x118c11f81a900d2 0x40c070821b08aa 0x18cc002800d0016))) (q (q (w 0xfcc229838b00a2 0x143c22884130892 0x111c28382210036 0x7c21d803d05e2) (w 0x13fc1e24103804a 0x55c18f411d8a02 0x4241904157860a 0x118c0b580e30c52)) (q (w 0xe641ad83ad03aa 0x8fc11d8207079e 0x18e41d4410982ae 0x55c08481fb0386) (w 0x4b4098813f023a 0xd1c1c580c1017a 0x141c110801b08a6 0x8ec10f85650876)))) (q (q (q (w 0xfcc10e8183047e 0xbc4223850f0892 0x31c0d3812c8213 0x87408481410262) (w 0xfcc22983470716 0x88400d850f0892 0x10ec17884470a0e 0x8fc0d68206818f)) (q (w 0x24c0f5814e8213 0x42410d8249048a 0x15402385f10b6a 0x104c22483f3018e) (w 0x88400d850f08a2 0x10ec17884470a0e 0x66a063c0250206 0x4dc1c785af02f6))) (q (q (w 0xf7c1188441025e 0xcfc2e581c501ee 0x30406185b50672 0x392081c01b03de) (w 0x16bc0538181012e 0xcdc19f838f06f6 0x29e00d85b50672 0x79c119803700d1)) (q (w 0x6640d583510682 0x3f42d781230326 0x29c00480e101ca 0x40c0a08143025e) (w 0xde00d81ef0226 0x70c0e2839907bd 0x29c1cc80f2814f 0x62c25e40f38386)))))) (q (q (q (q (q (w 0x48e0f982a28207 0x442081c1030a79 0xa9413241118236 0x3f404b80e08237) (w 0x4b619c838f0222 0x4ca0abc0970b1d 0x262099c1c503aa 0x262083c105020e)) (q (w 0x41c06f810101fe 0x37a07fc3710716 0x4a2080c3a3025a 0x7bc2e541078592) (w 0x86a094c21d043e 0x65c09f417b87ce 0x29c07b813101e6 0x8fc10385f1043e))) (q (q (w 0x5ec053c1c30476 0x11442098453068e 0x88400d844907e6 0xbdc22385070876) (w 0x654127819c81e7 0x92c1e183c702ca 0x7d40fd81bd027e 0x56400081310a02)) (q (w 0xdc41c583bf006e 0x11442098453068e 0x111c28382210036 0x8fc11d843b05ee) (w 0x184201bc0f30432 0xf7a07bc5cb0296 0x5ac0ad8441023a 0xf2c1e480bd075a)))) (q (q (q (w 0x4c40de813f0282 0x6aa000c5070002 0x504070812f01fa 0x52c07b80c101ea) (w 0x86401b80010b96 0x159422983470716 0x88400d844907e6 0x10ec17b84470a0e)) (q (w 0x611f823b01e6 0x63401bc0ab0b69 0xce4228841301eb 0x6c01e805501ef) (w 0xbdc22385070442 0xce407a411d8876 0x88400d803d00aa 0x408e821e81eb))) (q (q (w 0x47617b844907e6 0x22c06f80ff01a9 0x37e1c5812f0272 0xf940b0815f0131) (w 0x37e1b880df0882 0x35409c80ef0339 0x2a404b80e301ca 0xe2c2da80df0126)) (q (w 0xdec19c83690006 0x7f41ef803d066e 0xf419f850103f6 0x24e28382210036) (w 0x4bc09c811102ad 0x37e19b837b0672 0x26409180a9020d 0x5840af80ed01de))))) (q (q (q (q (w 0x16d406f844107ca 0xf7c19c83970856 0x7f4049803d067e 0x81c28081f503f6) (w 0x87c02a85f1023a 0xdc41c5823b0002 0x1594227843908a6 0x88400d844907e6)) (q (w 0x10ec17b84470a0e 0x7ac122400181e6 0x86c01e80550b96 0x11442098001043a) (w 0x88400d844907e6 0x10ec17b84470a0e 0x601280c701e6 0x138c26e830d09c1))) (q (q (w 0xe2c0728125021e 0x18cc22980050016 0x31c01282f50876 0x400f82410472) (w 0x19408184e28127 0x9421d805d0072 0x90411c80930002 0x2841234065818e)) (q (w 0xf409985b50b96 0x34319801b001a 0x141c209821b0442 0x111c228838b07e6) (w 0xbdc21d84530892 0x194000801f004a 0x88400686308003 0x111c1f985070436)))) (q (q (q (w 0x196178843b0892 0x104c110801b00a1 0x10ec22384510a0e 0x181c0b6405185e2) (w 0xf4c21584150bee 0xcfc0808393025a 0x3ec098812f0686 0x50c11f81bb0366)) (q (w 0x87410f83b50282 0x6c07b40938186 0xbdc22385070442 0x40c26440a18876) (w 0x11c05080c700ba 0x10ec00d809300aa 0x10e422385070442 0x114c1c58347089e))) (q (q (w 0x11241f98025083e 0x352049c00105ee 0x6c2c0842706f2 0xc5427140a181fa) (w 0x4942f68039017e 0x384126829d0142 0x2c062861f04ba 0x8fc1208633000a)) (q (w 0x406380250472 0x10ec02e8093003e 0x112420f84530716 0xbdc22385070442) (w 0x6ec02886328017 0x4012800b0436 0x11241f98093003e 0x542a6400185ee))))))))) (q (q (q (q (q (q (q (q (w 0x6400880e08017 0x1102005c00b044e 0x8c0ec401f826e 0xf42da4023838e) (w 0x131420e84c28073 0x35c00040518992 0x401284828003 0x24e1268258804b)) (q (w 0x1e41a18015044d 0x10e05780430baa 0x1e60b281670725 0x286247804d09c1) (w 0x2fe26e804d0915 0x2de05980b708dd 0x2dc24980b908e1 0x10e0258042816f))) (q (q (w 0x36a062c1750289 0xce4098813f02ca 0xfcc10f81bb049a 0x3562d08144818f) (w 0x36e02e85970a5d 0x12ec06a80490a2a 0x189401b40498902 0x884124800d0036)) (q (w 0xfcc28384130436 0x11242238451007a 0x124178843b0b12 0x1474062849a806f) (w 0x1362024c2410472 0x90411c8049030e 0x31423e4049806e 0x175419a821e81bf)))) (q (q (q (w 0x37c24240438086 0x92c0fa820681bf 0x37c05780e18086 0xfcc28384130442) (w 0x1124223845106ce 0x124178843b08a6 0x10ea01bc0370482 0xe2024c48101b6)) (q (w 0x2ac01c40db80aa 0x104c2c4824900aa 0x141c110801b08a2 0x37e21d82f9088e) (w 0x6bc0e981df0911 0x7d410385f10a9e 0xbbc117824b0406 0x792071c2210382))) (q (q (w 0x6cc05340338066 0x3b4019848881db 0x11b406d854f035e 0x37c07180ab0162) (w 0xd1c177822f004a 0xfcc228841308a6 0x88400d81c10892 0x10ec17c84470a0e)) (q (w 0x154a019c0370092 0x88401980af01c2 0xd9c1f985070826 0x114c224844708a2) (w 0xdc02482f90876 0x92405680648067 0x2742d44037843a 0x10420982490093))))) (q (q (q (q (w 0xbbc178858908a2 0x92c108847680cb 0x12f2070c09d0172 0x17403240e38b0e) (w 0x3b430140658876 0xda053c0a70386 0x104c22483f301be 0x132a01bc2f108a2)) (q (w 0x12ea06fc49701d6 0xdc1208495018a 0x3b6019806d01c6 0x12e2077c0b10ad5) (w 0x7040f140f38002 0xfcc10f81af0442 0x3ee01a80e881ef 0x6340fa80c7079d))) (q (q (w 0x11e427680b10496 0x13c401683270b72 0xbbc07a80fb0456 0x88400d805d00da) (w 0x8ec11c84510826 0x11241f980a7047e 0x10ec00d8453068e 0xbc422385070442)) (q (w 0x1b4071803701da 0x28a07ec0f30066 0x7ec1e783e1018e 0x90c2fa819905a2) (w 0x8fc11d801b0156 0x3da063c3f3043e 0xb423c40f7806a 0x3d406380f70456)))) (q (q (q (w 0x113c21c805d05de 0xd1c22483f3014e 0x88421d801b08a6 0xdc07684470a0e) (w 0x3bc079803300da 0xbc4228841301fa 0xdc120849501c6 0xb6019806d01c6)) (q (w 0x4a2019c02f08e5 0x6ec2ad40a7801e 0xb601684c8818f 0x2bc1248043040d) (w 0x42cf84ca8087 0x141424b40e38082 0xfcc10e80250482 0x38c00082f70892))) (q (q (w 0x426680010996 0x17540fa81e881c7 0x12c12584570c1a 0x168c25e404b80de) (w 0x121403080cc80df 0x10ec02e806f09b2 0x194120849480df 0x33603780e30176)) (q (w 0x90402e862d0929 0x33417780650876 0x192066c0e300de 0x51c2d080658482) (w 0x164032849a81db 0x33403780e301da 0x6d41de40658976 0x104c2db80de80df)))))) (q (q (q (q (q (w 0xbc4012800108a2 0x98c245402580ca 0x341a181e9036e 0x102424640cd835e) (w 0x9ac16b850a81c7 0x131430582ab02ee 0xf8c26184c10236 0xca076c4a700d6)) (q (w 0x274002840f041e 0x16a402b8219010a 0xbbc2db80370456 0x6c02e84510826) (w 0x94036843b0442 0xbc4223850703a2 0x124125400580ca 0xbbc002821f03a6))) (q (q (w 0x1144209844907e6 0xbc422385070442 0x16012843b00ba 0x6cc0e985d101d9) (w 0x14020821f035e 0x143c2a8844907e6 0x141c11084510826 0xb403282f1088e)) (q (w 0x67c0b1814c800b 0x84c04c803b0067 0xfac2e4817f0116 0xe441e7806906da) (w 0x6340fa8357040e 0x8ec2d4809d0496 0xf42db8037047e 0x114c1b883bf05de)))) (q (q (q (w 0x143c2d384510826 0x141c110801b00ba 0x19421d82f1088e 0x14012806d005a) (w 0x11407c819e806f 0x93419082b50566 0xc64069858c8077 0x171c01d404982fa)) (q (w 0xfc12682dd0092 0x7bc20f80690146 0x114019403b8476 0x17240bf8321056a) (w 0xd5c1be83cf0076 0x274125818d03ea 0x87c0f7823b0b52 0x417780370b12))) (q (q (w 0x11241f98453077e 0x169c22884130aa2 0x88400d805d0a1e 0x10ec17884470a0e) (w 0x94036802d00ca 0x16dc24a4005800a 0x1144209800500b2 0x1232002c06505e2)) (q (w 0x714021802587c6 0xfcc228841300ba 0x10ec22983670892 0x111c28383530442) (w 0xce002806505e2 0x107c1f9824d02b9 0x12c2a5847c806f 0xfcc10f80410b6e))))) (q (q (q (q (w 0x10ec22884130892 0xbc422385070442 0x33201dc00500ca 0x15f401283030392) (w 0xbc4223850f0846 0x17f401c4025805a 0xf40068219004a 0x6c02e84510826)) (q (w 0xbc422385070442 0xec00280650876 0x961f685b4801b 0x240dd82570169) (w 0x42a01ec19105de 0x64418b848901b2 0x70421d805d0a1e 0xbc422385070442))) (q (q (w 0x9201fc2ef045e 0xfc211805f007a 0x6bc0068589045e 0xbbc00280330076) (w 0x104c287845306ce 0x141c110801b08a2 0x19421d82f1088e 0xaf41384005805a)) (q (w 0x12ea006c2ed0812 0x2bc0134005800a 0x66a012c2210086 0xf8c2614033863a) (w 0x16d41a181088077 0x13402380550036 0x143c209821f0442 0x111c22883f30a0e)))) (q (q (q (w 0xb4178843b0892 0x46c262403d800a 0x71420484c2807f 0x111c28382210382) (w 0xacc190404385e2 0x5c2fa40458c52 0x7bc1cc804502ce 0x4fa00bc01b0392)) (q (w 0xc6c19082d90c1e 0x5c1e781f503f6 0x7bc10c85a70476 0x176a022c01b00da) (w 0x1394278849d065e 0xea024c56501f6 0x114024804b8832 0x143c20982210086))) (q (q (w 0x1741a383f30a0e 0x114c224844708a2 0x1401682f10876 0x175c0714043807a) (w 0xd4c0e081c50476 0x1160f781b50442 0x92c19081950be9 0xf3c0fa81fb0ba2)) (q (w 0x169c11d8025002e 0x894110801b03de 0x15d41368184802f 0x3c2b982db025e) (w 0xecc24080610c0a 0x17401d81c9040e 0x894110823b0036 0xfcc28780170aa2))))))) (q (q (q (q (q (q (w 0x104c02283470892 0xd9c223850708a2 0x10c01682f708a6 0x5e002803d03de) (w 0x8d2012c10501a5 0x1bc0a782d9012a 0x86c0d8835302a6 0x6c2f8850f008e)) (q (w 0xf610e85070442 0x7ac2fb84190425 0x92412280a903ea 0x36c1e983ef007a) (w 0x86c110801b0be2 0xfcc283850f0826 0x1124223845100ba 0xb4178843b0b12))) (q (q (w 0x12e400280170aa6 0x52425d40018002 0x5e28b82d0800b 0x131a016c0410009) (w 0x63c02d403d8002 0xb9c0c8814902a2 0x10e18b80c5007a 0x552022c06f043d)) (q (w 0x10e01e82e70086 0x132402d807d05c5 0x10c062803d000a 0x10e01e82e702aa) (w 0x126021808d01a9 0x16c0d2807d05f9 0x12f40a48151028a 0xb9c0aa803d05ce)))) (q (q (q (w 0x12ec0218049007a 0x109423485828087 0xd22024c4010806 0x14a430b40578156) (w 0x185a032c56d00b3 0x1a625084f90482 0x982037c52b0c2d 0xa9c0df40858616)) (q (w 0x1de03b8404812b 0x324203817d0065 0xfe41a381430052 0x87c21683b908ca) (w 0x152400f83f08067 0x724111401f843e 0x28e17381ce813b 0x170a054c10d06b5))) (q (q (w 0x142411240b580a6 0x3262f8820703ee 0x12ca066c50903ad 0xb9c17f806b0146) (w 0x356157835a81a7 0x149206cc20d0a3d 0x18640e284ff05ae 0x11a420c40e38556)) (q (w 0xadc12240ed8806 0x3d60e5850c81e7 0x3de0e280ed0441 0xc840fc810d0b61) (w 0x100c1b884690136 0x15c11281ed080a 0x5fc05584450a6a 0x4a4007821e80af))))) (q (q (q (q (w 0x3e1ce83f30282 0x189a063c1b7018d 0x59c0ca8395023e 0xb6400f803281f3) (w 0x7e09880c705b6 0xb4a019c33f0c51 0xc4c12440c7822e 0xfcc1a3840d0b66)) (q (w 0x2bc026859307f2 0x954063839281fb 0x15cc10f833f02ca 0x10e401485b3027e) (w 0x1034208834707e6 0x3f4104824b082e 0x18c02f80af009a 0x884221844c818f))) (q (q (w 0x17c004814b0baa 0x59c02b40fd80c6 0x540eb4057811e 0x26200ac0c903b6) (w 0x22e04583b706de 0xabc10485230635 0x47c06382d9003e 0x134057807500c6)) (q (w 0x10b40538142803f 0xee404cc39d07e6 0x1ac02540a78346 0x1204025c40308d2) (w 0xcac26240c7844a 0xb142ac40c9807a 0x3fe055817f0a6a 0x2e407180d300fd)))) (q (q (q (w 0x124c23884af005e 0x10417380c705fe 0x102c077804300a6 0x11a406480ff0a0e) (w 0x89420283bf0806 0x31c23f402f807a 0xefc06480ff005e 0x8942018469080a)) (q (w 0x185c10c8014805f 0x38404484e5041a 0xbc24384e90936 0x100428383d90816) (w 0xf4195832d044a 0x5602180530082 0x36c00d804b0441 0x45c08a402f8122))) (q (q (w 0x59419f83930562 0x12e047806702ce 0x12c240802f094d 0x11c01e832b098a) (w 0x12f400a804300aa 0x34a00ac03d065a 0xbe03584af01c6 0x26c19082090151)) (q (w 0x5fc29a811902ce 0xea025c0ab011e 0xb9c17f802f01da 0xf4064804b0902) (w 0xdc428a823b047e 0x8942018469080a 0xcb425e80150086 0x3dc25f4015807a)))))) (q (q (q (q (q (w 0xf417382ff0076 0x49c00b80ee805f 0xbc24040178422 0x17401e832b098a) (w 0xf419284c9002a 0xbe1168536802b 0x11201dc06d03a2 0x103420583f303fe)) (q (w 0x11608f820d0496 0xf3c2c180250b8d 0x183422182090706 0x143c20682210496) (w 0xfc41f985070aa2 0x12e0be80f8804b 0x143c20b81650aea 0xd7c1b38099001e))) (q (q (w 0x4a4004807b06c2 0x35c00f8025043e 0x18c0648045023e 0x134057807500be) (w 0xc942648043002a 0xcb425e4009807a 0x2601e8009002b 0x2600482fb0079)) (q (w 0x151a012c5df0989 0x872022c0c30366 0x17ac25040898a8a 0xb7418180f48123) (w 0x89411183fd006e 0x3d42ab4037849a 0x87204dc2d90262 0xb6c022405980b2)))) (q (q (q (w 0x5417d40458a92 0x1840528074802b 0x2a60b78310814b 0x2e61ce841f02d9) (w 0x11203bc0770449 0x1d2022c0c30366 0xed2030c061013e 0xfe41fa83470842)) (q (w 0x31e15485d2813f 0xf2039c07301f9 0x54263403d802a 0xb0430483ce802b) (w 0x1034122820b0bfe 0xfcc00d85070a1e 0x159419d851507e2 0x77403f40c980a6))) (q (q (w 0x904064407f8106 0x3cc2f883d28107 0x7ec05440c9843a 0x8e411f823b079e) (w 0x884112801b0192 0xfcc283850f0826 0xbd4224844708a2 0x16b42b240a9802a)) (q (w 0xa442ef84c08193 0x5401e80d38972 0x3b62c585c081c3 0x128a077c55f099d) (w 0x98a079c497052e 0x3de2a780f5835e 0x2a40b980f300a6 0x5401e80e101da))))) (q (q (q (q (w 0x39e09580e681e7 0xd427880830939 0x39c054817301d2 0xd6240803d01e6) (w 0x14625c829700a1 0x144041c0fb097d 0x5401e8481006a 0x120c14b848e806b)) (q (w 0x138414b84ca80a3 0xf407080a9828a 0x12ea070c035002a 0xd601a80e102e2) (w 0xd4070c0830901 0x13542ef84d0806b 0x39e07384c481e7 0xa6c14a828f01e6))) (q (q (w 0xd600a803d006a 0x98c0d7844b00fd 0x128c03fc05d0176 0xfcc19780c9044a) (w 0xbd422385070892 0x89403f84968177 0x141c05d82970192 0xbd4224844707e6)) (q (w 0x2a419780ed01de 0x3b40288085065e 0xd41978015007a 0xa54262405181c2) (w 0x5401a832f00a2 0x38425c4035807a 0xd400a8001050a 0x14614380e2807b)))) (q (q (q (w 0x203fc27f01c5 0xd401e80150506 0x8ec038831a806b 0x87416c82210372) (w 0x3c283850f0252 0x153c224844707e6 0x34c262403d85ea 0x4038c29701ae)) (q (w 0x2a607384b8810b 0xd9c19a40bb810a 0xbd42a784530b96 0x130a064c06300be) (w 0xafc006c27d001a 0x2ee00083170176 0xc441708237042d 0x1324261830905d2))) (q (q (w 0x405d80a904fa 0x6240a84085810a 0x52054c4c305da 0x9dc0544085810a) (w 0x177c00640a98002 0x129c05484c1004a 0x418b849500c2 0x360b881730ade)) (q (w 0x21400685870991 0x17e2006c015006a 0xbd425a84470312 0x1b414480a1014a) (w 0x99c01e40258002 0x17c00782d90636 0x4112822100c6 0x111c28785070892)))))))) (q (q (q (q (q (q (w 0x9425d804d05ea 0x341978015006a 0xf8a012c145001f 0xbd422385070b8a) (w 0x13f413e84fb006b 0x3419480150002 0x3c0b88024801b 0xa4c022400d801a)) (q (w 0x130404a803e801f 0x414a828f004b 0x36006801503a2 0x12f200ac1d10049) (w 0x9c2c9400d801a 0x141c1fb84130442 0x50c03a839b0742 0x9e05780c3009a))) (q (q (w 0x4542ac810d0115 0xc2d7839306d6 0x5942228067067e 0x23c055805702ce) (w 0x11c02a80b502fe 0xf613d80928007 0xf201fc5e5098d 0xe7c11d84210a42)) (q (w 0x40409881410112 0x6dc0dd816702ca 0x9ec12680c30a92 0xcfc2d78384808b) (w 0x18c02f82b30746 0x1d408f816702ca 0x6dc0dd80af004e 0x9ec12680c30a92)))) (q (q (q (w 0x87411d8520804f 0xe741f9841f076a 0x140400d8045070e 0x30c2a481b70442) (w 0x340b3827b049a 0x9bc0988332808b 0x2e42128141084e 0x10141fe8401068e)) (q (w 0x15e126827b0186 0x186c0d180b10055 0x81c29085a5069e 0x1774044803d0606) (w 0x4c41c484210772 0x50c2da839f073a 0x1404022801b011e 0x6dc0dd80570442))) (q (q (w 0x9ec12680c30a92 0x1482013c00d004e 0xed40b282b3013a 0xd1c20f81430226) (w 0x145420283fd0476 0x15240db8027044a 0x93413d80c3001a 0x143c0788568804f)) (q (w 0x50c044821d07e2 0x39400980968057 0x1014058838b0ae2 0x49406182210ace) (w 0xfec1124013851a 0x180400e801b0ac6 0xaa00ec1250026 0xae10e83f9068e))))) (q (q (q (q (w 0x2a01ec06b0101 0x1162f8838b0a0e 0x824157834505a1 0x761468125003a) (w 0x27a02bc0db0449 0x12941468531053a 0x50c0b181690946 0x1861fc83470186)) (q (w 0x4940b480ad0345 0xefc03084f5093e 0x140c29c406187f2 0x20619284c880cf) (w 0x130400fc28d003d 0x13e2042c00d098a 0x123c2f584f5004e 0x17341db402789e2))) (q (q (w 0x23c2ac817f02ce 0x12fc2f584808113 0x5e40f8408b810a 0x141c2e684210a02) (w 0x26c0a0839b073e 0x19c0dd80cf053e 0x9341558549070a 0x8ec11f828d024a)) (q (w 0x130c015c0c30056 0x3404280270116 0x24e2f584ec8117 0x2dc018806b010d) (w 0x45400b84b108f6 0x24c27982810556 0x22c276848b0452 0x340428027024a)))) (q (q (q (w 0xd1c0144027811a 0x9e01380808053 0x11f2018c0610775 0x127c00f802b0122) (w 0x3405a84a3093a 0x3401f80270062 0xf0200fc2fb064a 0xc11484b50166)) (q (w 0x3427880a10946 0x1002001c0530082 0x110c11282af0b7a 0x1342f880db040e) (w 0xff400540278476 0xffc005402b870e 0x2e23584670716 0x2c18d82b101a9))) (q (q (w 0x96c0b3816505ae 0x9c015841f027a 0x86411f823b0112 0x2e14680c3024a) (w 0xa7c01b812f0725 0x19c19f80db019e 0xaac0e58115070a 0x154005801d0026)) (q (w 0x494061804d008e 0xe0068003051a 0x5c258803d08f5 0x13cc14082ab022a) (w 0x2fc11481250bd6 0x20400184ed09ea 0x3401f801f0082 0xa4314400385f6)))))) (q (q (q (q (q (w 0xabc1258533082e 0x175419f82070886 0x17c031811f0af6 0x12a009c0af00ea) (w 0x103430981a302f2 0x87c1fc83f3077e 0x4e05780130376 0x29a001c0030971)) (q (w 0x5e1b1806300be 0x120a00ec08105f5 0x1654019401f8bce 0xd9c1df81250342) (w 0x18c0108076804f 0x72c02482208043 0x173a014c28101a2 0x36c19f82250c52))) (q (q (w 0xae026804700aa 0x4411083fb01b9 0xaa008c01b0032 0x179c2404019822a) (w 0x133a018c04d0057 0xa041e74033803e 0x1cc060820906ca 0x87c09482210496)) (q (w 0x9c1fc8405082e 0x5c11f805f02ce 0x15ec010811f00ea 0xb3a010c125015e) (w 0x109c22184110246 0xe5407c811f0ad2 0x59c0be8195067a 0xaa013c00d02ca)))) (q (q (q (w 0x3412884c50042 0x1ec039821e8043 0x1d408f835f07e2 0x15d40b38518806f) (w 0x9a01ec50f0b9a 0x5e40b3819301aa 0x189a013c00d02fa 0x264090840d072a)) (q (w 0x5e40be8027002e 0x18c02f8037007a 0x15ec08f8075047e 0x7c00bc00d015e) (w 0x12fc128802109aa 0x13c42f380a0803f 0x1e415880188043 0x59c0238055067e))) (q (q (w 0x100c15485ba8033 0x4427782250ba6 0x49409d80190052 0x89400d80388023) (w 0x66c1db85070442 0x1540268011011e 0x15fc2574011824a 0x1224008817702fe)) (q (w 0xcc026800d0062 0x7400f804d0042 0xe25d803f0006 0x101421483470225) (w 0x13fc156823f0476 0x46006800f01b2 0x71427f82190199 0xd6a00cc20d01b2))))) (q (q (q (w 0x6e1a381ff0226 0x15a005c00b00c9 0x71c1df85070ab2 0x185c03784170816) (w 0x3d410f401f809a 0xaa42f0843507e6 0x862ae800d0ba6 0x10e4065801105a5)) (q (w 0x49414c84ff0802 0x8427d820d001a 0x83414c800f09ee 0x13a007c3250aba) (w 0x8fc11d802303ee 0x104c12280118432 0xa6421b843d07ae 0x6427d4021841a))) (q (q (w 0x8406582a90ba6 0x157414c8125001e 0x6a007c325001a 0x10fc219817902fa) (w 0x49414c80cb08c2 0x8fc11d80c7041a 0x38c261800d00b2 0x11200cc00f0532)) (q (w 0x7a41ed83d5017a 0x8ec00882af0852 0x7c2f082d3047e 0x83409282990042) (w 0x131400c800d0016 0x12ec25c82fb001e 0x1c03f0006 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,991336),(1,136901278630008),(2,1212468),(3,419239840173649769038165437473756383617030),(4,1384552),(6,64),(9,314470925859425769103951077396),(10,7517012041),(11,38387564187324683368210452),(14,2039934),(18,13422690404),(21,16711753752),(22,426005),(23,16711745688),(26,1892473),(29,16710705177),(33,852020),(40,572019281995833385),(52,12987588818256400269385),(56,8121032745),(58,17593863946260),(63,69826572509257),(65,11342651464),(80,1080962876816883733),(81,16711999688),(98,1482909),(100,299611715456781768225842192404),(111,756688853527756828),(113,572019282063188041),(117,12147990681),(123,15368921108),(350,139654084812999),(369,17114800344),(381,2097401),(383,136905708085401),(410,10330487447245501399045),(419,3547445),(435,3547417),(479,3547457),(482,30226466255621554296102916),(497,1892502),(505,3416405),(513,3514711),(639,22952075337),(640,22952075343),(643,3383639),(647,3383679),(662,2892097),(667,2040024),(673,1441256888481480736),(679,8120729620),(682,2089110),(684,1441221704109391903),(688,136904701050953),(692,6174277652),(703,136901949644953),(706,186923755315220),(735,56631023444000),(737,4362313748),(744,193519415730207),(745,16712057063),(751,1974501),(754,2040049),(761,1080990362527146057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s801346,get4 s801346 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s801346 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x2e2ac852d0ba1 0x142aa807d00b5 0x31409a84c905c6 0x3e1df8542800b) (w 0xa008c5c30939 0x1740aa4005800a 0x3417380af00ea 0x3ac17f80108033)) (q (w 0x34008c2e70902 0x128200cc0030032 0x170c06f401b8b86 0x174c15e8272803f) (w 0x123a010c2e7062e 0x16fa011c48d00a2 0x128c27c80ad0482 0x2b40078416804f))) (q (q (w 0x12cc25080690afe 0x9c10680e30016 0x3ac0138299024a 0xec2f280210046) (w 0x7c2b0400b801a 0x3e0058135001a 0xfcc2ef858509a1 0x13fc03f83fd09aa)) (q (w 0x64005800f09a6 0x1a002c003000a 0x143c03d831b05b2 0x105c2058367068e) (w 0x48416382c30496 0x17c00b8013024e 0x34057807500c6 0x12ec2f28009098a)))) (q (q (q (w 0x1c01584be800f 0x1312003c01d000a 0xb04021400b8bca 0x102c234824b0642) (w 0x5dc11285070806 0x4d41f1815100ba 0x90424f400f85ca 0x4e00d82750ad2)) (q (w 0x3a418581dd04c9 0x4c0214017828a 0xbec29b80c5002e 0x3c00680af026a) (w 0xbc00680af0016 0x34008806d003a 0x2a003c005000e 0x28c261400b8516))) (q (q (w 0x2c00a827f03a2 0x131c00280070012 0x1e09a802d000b 0xc005c0410291) (w 0x12ea001c4c7000a 0x16002802b009a 0x14051400f897e 0x9e401240118986)) (q (w 0x3c002801104fe 0x131c00380030012 0x403884b88007 0xd400140058006) (w 0x130413b84c2800f 0x2600380030002 0x2bc064400f8bbe 0x111c283848d044a))))) (q (q (q (w 0x11241f9821d03de 0xcd2008c54f05ea 0x140424783c5015e 0x8ec2f9801104fa) (w 0x9440078001000e 0x141c22983670012 0xfcc10e81ef088e 0x342a782f50892)) (q (w 0x134246400d8006 0x28413e800709be 0x3c0018001001a 0x142f98082801b) (w 0x3c000800d000e 0x3dc00440018006 0x800b0006 0x0))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h27 h28 h42 h43 h47 h48 h58 h59 h62 h64 h81 h91 h92 h112 h116 h122
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u44 := (R u48 (R u43 (R u42 Z2224 42) 43) 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u126 := (R u81 (R Z4014 u62 62) 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s801346 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u101 Z1996 101),Z3721,(R u1 Z5 1)⟩,⟨Z613,Z2654,(R u81 Z3921 81),Z613⟩,⟨(R u21 Z1132 21),Z3105,(R u21 Z1132 21),(R u21 Z1132 21)⟩,⟨Z1569,Z3505,Z1569,Z1569⟩⟩,⟨⟨Z149,(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u47 47) u59 59),Z3780,Z149⟩,⟨(R u48 Z781 48),(R (R Z2777 u53 53) u62 62),Z3954,(R u48 Z781 48)⟩,⟨Z1197,(R (R (R Z3236 u47 47) u59 59) u64 64),Z1197,Z1197⟩,⟨(R (R Z1631 u28 28) u64 64),Z3569,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩⟩,⟨⟨Z459,(R u48 (R u42 Z2342 42) 48),Z3833,Z459⟩,⟨Z897,Z2865,(R u81 Z4002 81),Z897⟩,⟨(R (R Z1312 u28 28) u58 58),Z3326,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z1765,Z3620,Z1765,Z1765⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3880,(R u43 Z519 43)⟩,⟨(R Z1013 u28 28),(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122),Z4046,(R Z1013 u28 28)⟩,⟨(R u21 Z1467 21),Z3433,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z1866,Z3665,Z1866,Z1866⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u48 Z2019 48),Z3756,(R u1 Z39 1)⟩,⟨(R Z617 u92 92),Z2658,Z3928,(R Z617 u92 92)⟩,⟨(R u21 Z1142 21),(R u126 (R u121 Z3132 121) 126),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u91 Z1585 91),Z3512,(R u91 Z1585 91),(R u91 Z1585 91)⟩⟩,⟨⟨Z161,Z2269,Z3816,Z161⟩,⟨(R u48 Z786 48),Z2806,Z3963,(R u48 Z786 48)⟩,⟨Z1206,(R u126 Z3294 126),Z1206,Z1206⟩,⟨(R Z1655 u92 92),Z3602,(R Z1655 u92 92),(R Z1655 u92 92)⟩⟩,⟨⟨(R u42 Z472 42),(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3859,(R u42 Z472 42)⟩,⟨Z903,(R Z2880 u64 64),(R u81 Z4016 81),Z903⟩,⟨(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),Z3341,(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122)⟩,⟨(R u43 Z1782 43),Z3639,(R u43 Z1782 43),(R u43 Z1782 43)⟩⟩,⟨⟨(R Z533 u27 27),Z2613,Z3885,(R Z533 u27 27)⟩,⟨(R (R (R (R Z1039 u82 82) u83 83) u92 92) u116 116),(R u121 Z3036 121),Z4075,(R (R (R (R Z1039 u82 82) u83 83) u92 92) u116 116)⟩,⟨Z1512,Z3445,Z1512,Z1512⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3689,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u48 Z2031 48),Z3761,(R u1 Z90 1)⟩,⟨Z724,Z2662,Z3939,Z724⟩,⟨Z1187,(R u126 (R Z3207 u122 122) 126),Z1187,Z1187⟩,⟨Z1606,Z3522,Z1606,Z1606⟩⟩,⟨⟨Z185,(R u37 Z2284 37),Z3825,Z185⟩,⟨(R u48 Z797 48),Z2815,Z3973,(R u48 Z797 48)⟩,⟨(R u57 Z1245 57),(R Z3315 u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u42 Z1723 42),Z3609,(R u42 Z1723 42),(R u42 Z1723 42)⟩⟩,⟨⟨(R u42 Z477 42),Z2541,Z3863,(R u42 Z477 42)⟩,⟨Z946,(R Z2884 u64 64),Z4026,Z946⟩,⟨(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u92 92),Z3388,(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u92 92),(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u92 92)⟩,⟨Z1818,Z3649,Z1818,Z1818⟩⟩,⟨⟨Z567,(R (R (R Z2642 u83 83) u113 113) u116 116),Z3897,Z567⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4110,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u126 Z1539 126),Z3467,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u37 Z1911 37),Z3707,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u42 Z2135 42),Z3765,(R u1 Z102 1)⟩,⟨(R Z748 u47 47),Z2666,Z3944,(R Z748 u47 47)⟩,⟨Z1193,Z3226,Z1193,Z1193⟩,⟨Z1620,Z3560,Z1620,Z1620⟩⟩,⟨⟨Z353,Z2329,Z3829,Z353⟩,⟨Z814,(R Z2830 u53 53),(R u81 Z3982 81),Z814⟩,⟨Z1296,Z3321,Z1296,Z1296⟩,⟨(R u42 Z1730 42),Z3615,(R u42 Z1730 42),(R u42 Z1730 42)⟩⟩,⟨⟨Z497,(R Z2563 u58 58),Z3870,Z497⟩,⟨Z990,(R u57 Z2925 57),Z4035,Z990⟩,⟨(R u21 Z1452 21),Z3427,(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨(R Z1842 u44 44),Z3656,(R Z1842 u44 44),(R Z1842 u44 44)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z2650,Z3906,(R (R Z590 u28 28) u44 44)⟩,⟨(R u21 Z1081 21),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4150,(R u21 Z1081 21)⟩,⟨Z1557,Z3498,Z1557,Z1557⟩,⟨(R u37 Z1962 37),Z3715,(R u37 Z1962 37),(R u37 Z1962 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z2011,Z3722,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R Z614 u92 92),Z2655,Z3922,(R Z614 u92 92)⟩,⟨(R u21 Z1133 21),(R u57 Z3117 57),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1573,Z3506,Z1573,Z1573⟩⟩,⟨⟨Z151,(R (R (R u43 (R Z2192 u41 41) 43) u44 44) u47 47),Z3784,Z151⟩,⟨Z783,(R (R Z2778 u53 53) u62 62),Z3957,Z783⟩,⟨Z1199,Z3259,Z1199,Z1199⟩,⟨(R (R Z1632 u28 28) u64 64),Z3570,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩⟩,⟨⟨(R u42 Z463 42),(R u48 Z2450 48),Z3835,(R u42 Z463 42)⟩,⟨Z898,Z2866,(R u81 Z4004 81),Z898⟩,⟨(R (R Z1314 u28 28) u58 58),Z3327,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨(R u43 Z1770 43),Z3632,(R u43 Z1770 43),(R u43 Z1770 43)⟩⟩,⟨⟨(R u43 Z521 43),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3881,(R u43 Z521 43)⟩,⟨(R Z1014 u28 28),(R u121 Z3026 121),Z4049,(R Z1014 u28 28)⟩,⟨Z1500,Z3434,Z1500,Z1500⟩,⟨(R Z1867 u116 116),Z3668,(R Z1867 u116 116),(R Z1867 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u48 Z2025 48),Z3758,(R u1 Z43 1)⟩,⟨(R Z643 u5 5),Z2659,Z3932,(R Z643 u5 5)⟩,⟨(R u21 Z1144 21),(R u126 Z3199 126),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u91 Z1586 91),Z3515,(R u91 Z1586 91),(R u91 Z1586 91)⟩⟩,⟨⟨Z163,(R (R (R Z2270 u106 106) u107 107) u112 112),Z3817,Z163⟩,⟨(R u48 Z787 48),Z2811,Z3964,(R u48 Z787 48)⟩,⟨Z1226,(R u126 Z3301 126),Z1226,Z1226⟩,⟨Z1656,Z3603,Z1656,Z1656⟩⟩,⟨⟨(R u42 Z474 42),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3860,(R u42 Z474 42)⟩,⟨(R Z906 u17 17),(R Z2881 u64 64),Z4017,(R Z906 u17 17)⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),Z3351,(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R Z1339 u82 82) u89 89) u122 122)⟩,⟨(R u43 Z1785 43),Z3641,(R u43 Z1785 43),(R u43 Z1785 43)⟩⟩,⟨⟨(R u91 Z544 91),(R Z2615 u59 59),Z3886,(R u91 Z544 91)⟩,⟨(R u21 Z1044 21),(R u121 (R u91 Z3038 91) 121),Z4078,(R u21 Z1044 21)⟩,⟨(R Z1524 u62 62),Z3446,(R Z1524 u62 62),(R Z1524 u62 62)⟩,⟨(R u37 Z1906 37),Z3690,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2034,Z3762,(R u1 Z91 1)⟩,⟨Z730,Z2663,Z3940,Z730⟩,⟨Z1188,(R u126 (R Z3209 u122 122) 126),Z1188,Z1188⟩,⟨Z1608,Z3524,Z1608,Z1608⟩⟩,⟨⟨Z186,(R u37 Z2285 37),Z3826,Z186⟩,⟨Z804,Z2823,Z3974,Z804⟩,⟨(R (R Z1256 u17 17) u27 27),Z3317,(R (R Z1256 u17 17) u27 27),(R (R Z1256 u17 17) u27 27)⟩,⟨(R u42 Z1726 42),Z3612,(R u42 Z1726 42),(R u42 Z1726 42)⟩⟩,⟨⟨(R u42 Z478 42),Z2551,Z3864,(R u42 Z478 42)⟩,⟨(R (R Z957 u17 17) u27 27),(R Z2885 u64 64),Z4027,(R (R Z957 u17 17) u27 27)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u92 92),Z3412,(R (R u91 (R Z1390 u89 89) 91) u92 92),(R (R u91 (R Z1390 u89 89) 91) u92 92)⟩,⟨Z1819,Z3651,Z1819,Z1819⟩⟩,⟨⟨Z570,(R (R (R Z2644 u83 83) u113 113) u116 116),(R u81 Z3899 81),Z570⟩,⟨(R u21 Z1077 21),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z4141,(R u21 Z1077 21)⟩,⟨(R u126 Z1542 126),Z3488,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u37 Z1913 37),Z3708,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3773,(R u1 Z103 1)⟩,⟨(R Z749 u47 47),Z2667,Z3946,(R Z749 u47 47)⟩,⟨Z1194,(R (R (R Z3232 u47 47) u59 59) u64 64),Z1194,Z1194⟩,⟨(R (R Z1628 u28 28) u64 64),Z3563,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩⟩,⟨⟨Z363,(R u48 (R u42 Z2330 42) 48),Z3830,Z363⟩,⟨Z815,Z2837,(R u81 Z3984 81),Z815⟩,⟨Z1305,Z3322,Z1305,Z1305⟩,⟨(R u42 Z1732 42),Z3616,(R u42 Z1732 42),(R u42 Z1732 42)⟩⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u106 106),(R Z2565 u58 58),Z3871,(R (R (R Z507 u66 66) u73 73) u106 106)⟩,⟨Z1001,(R u57 Z2927 57),Z4038,Z1001⟩,⟨(R u21 Z1456 21),Z3428,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R Z1844 u44 44),Z3660,(R Z1844 u44 44),(R Z1844 u44 44)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z2651,Z3910,(R (R Z591 u28 28) u44 44)⟩,⟨(R u21 Z1085 21),(R (R (R Z3100 u92 92) u116 116) u122 122),Z4153,(R u21 Z1085 21)⟩,⟨Z1561,Z3500,Z1561,Z1561⟩,⟨(R u37 Z1970 37),Z3716,(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u48 Z2016 48),Z3724,(R u1 Z37 1)⟩,⟨(R Z615 u92 92),Z2656,Z3923,(R Z615 u92 92)⟩,⟨(R u21 Z1140 21),(R u57 Z3118 57),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R Z1574 u27 27),Z3508,(R Z1574 u27 27),(R Z1574 u27 27)⟩⟩,⟨⟨Z155,(R (R (R (R u43 (R Z2193 u41 41) 43) u44 44) u47 47) u59 59),Z3789,Z155⟩,⟨(R u48 Z784 48),(R u126 Z2790 126),Z3960,(R u48 Z784 48)⟩,⟨Z1200,(R u126 Z3291 126),Z1200,Z1200⟩,⟨Z1636,Z3598,Z1636,Z1636⟩⟩,⟨⟨Z465,(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3854,Z465⟩,⟨Z899,Z2869,(R u81 Z4010 81),Z899⟩,⟨(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),Z3328,(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122)⟩,⟨(R u43 Z1773 43),Z3635,(R u43 Z1773 43),(R u43 Z1773 43)⟩⟩,⟨⟨(R u43 Z525 43),(R (R (R Z2593 u82 82) u116 116) u122 122),Z3882,(R u43 Z525 43)⟩,⟨(R Z1015 u28 28),(R u121 Z3027 121),Z4067,(R Z1015 u28 28)⟩,⟨Z1501,Z3436,Z1501,Z1501⟩,⟨(R Z1868 u116 116),Z3670,(R Z1868 u116 116),(R Z1868 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u48 Z2028 48),Z3759,(R u1 Z44 1)⟩,⟨Z671,Z2660,Z3933,Z671⟩,⟨(R u21 Z1145 21),(R u126 (R Z3205 u122 122) 126),(R u21 Z1145 21),(R u21 Z1145 21)⟩,⟨(R u91 Z1598 91),Z3517,(R u91 Z1598 91),(R u91 Z1598 91)⟩⟩,⟨⟨Z164,(R (R (R Z2271 u106 106) u107 107) u112 112),Z3823,Z164⟩,⟨(R u48 Z793 48),Z2812,Z3966,(R u48 Z793 48)⟩,⟨(R (R Z1231 u86 86) u87 87),(R u126 Z3303 126),(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨(R Z1658 u92 92),Z3604,(R Z1658 u92 92),(R Z1658 u92 92)⟩⟩,⟨⟨(R u42 Z475 42),(R u57 Z2490 57),Z3861,(R u42 Z475 42)⟩,⟨(R Z908 u17 17),Z2882,Z4019,(R Z908 u17 17)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u122 122),Z3357,(R (R (R Z1340 u82 82) u92 92) u122 122),(R (R (R Z1340 u82 82) u92 92) u122 122)⟩,⟨(R Z1788 u33 33),Z3644,(R Z1788 u33 33),(R Z1788 u33 33)⟩⟩,⟨⟨Z565,(R Z2616 u59 59),Z3895,Z565⟩,⟨(R u21 Z1046 21),(R u121 (R u91 Z3040 91) 121),Z4106,(R u21 Z1046 21)⟩,⟨(R Z1525 u62 62),Z3449,(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨(R u37 Z1907 37),Z3694,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2056,Z3763,(R u1 Z92 1)⟩,⟨Z736,Z2664,(R u81 Z3942 81),Z736⟩,⟨Z1190,(R u126 (R Z3210 u122 122) 126),Z1190,Z1190⟩,⟨Z1609,Z3525,Z1609,Z1609⟩⟩,⟨⟨Z187,(R (R Z2299 u41 41) u47 47),Z3827,Z187⟩,⟨Z806,Z2824,Z3977,Z806⟩,⟨Z1288,Z3318,Z1288,Z1288⟩,⟨(R u42 Z1727 42),Z3613,(R u42 Z1727 42),(R u42 Z1727 42)⟩⟩,⟨⟨(R u42 Z479 42),Z2560,Z3866,(R u42 Z479 42)⟩,⟨(R (R Z962 u17 17) u27 27),Z2899,Z4030,(R (R Z962 u17 17) u27 27)⟩,⟨(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u92 92),Z3424,(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u92 92),(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u92 92)⟩,⟨Z1822,Z3652,Z1822,Z1822⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z2648,Z3901,(R (R Z588 u28 28) u44 44)⟩,⟨(R u21 Z1078 21),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4144,(R u21 Z1078 21)⟩,⟨(R u126 Z1545 126),Z3495,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u37 Z1959 37),Z3712,(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3774,(R u1 Z104 1)⟩,⟨Z777,Z2753,Z3949,Z777⟩,⟨Z1195,(R (R Z3233 u59 59) u64 64),Z1195,Z1195⟩,⟨(R (R Z1629 u28 28) u64 64),Z3564,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R u42 Z2336 42),Z3831,(R u1 Z408 1)⟩,⟨Z894,(R (R Z2856 u87 87) u117 117),(R u81 Z3988 81),Z894⟩,⟨(R (R Z1310 u28 28) u58 58),Z3323,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨(R Z1735 u33 33),Z3618,(R Z1735 u33 33),(R Z1735 u33 33)⟩⟩,⟨⟨Z512,(R Z2567 u58 58),Z3872,Z512⟩,⟨(R Z1010 u28 28),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z4042,(R Z1010 u28 28)⟩,⟨(R u21 Z1458 21),Z3430,(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨Z1859,Z3661,Z1859,Z1859⟩⟩,⟨⟨Z595,Z2652,Z3918,Z595⟩,⟨(R u21 Z1130 21),(R (R Z3101 u92 92) u122 122),Z4164,(R u21 Z1130 21)⟩,⟨Z1562,Z3501,Z1562,Z1562⟩,⟨(R u37 Z1971 37),Z3718,(R u37 Z1971 37),(R u37 Z1971 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2017,Z3733,(R u1 Z38 1)⟩,⟨(R Z616 u92 92),Z2657,Z3925,(R Z616 u92 92)⟩,⟨(R u21 Z1141 21),(R (R Z3129 u53 53) u62 62),(R u21 Z1141 21),(R u21 Z1141 21)⟩,⟨(R Z1579 u27 27),Z3509,(R Z1579 u27 27),(R Z1579 u27 27)⟩⟩,⟨⟨Z158,(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3810,Z158⟩,⟨Z785,(R u126 Z2796 126),(R u81 Z3962 81),Z785⟩,⟨Z1202,(R u126 Z3292 126),Z1202,Z1202⟩,⟨(R Z1653 u92 92),Z3599,(R Z1653 u92 92),(R Z1653 u92 92)⟩⟩,⟨⟨(R u42 Z469 42),(R u48 (R (R Z2457 u44 44) u47 47) 48),Z3858,(R u42 Z469 42)⟩,⟨Z901,Z2878,(R u81 Z4012 81),Z901⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z3339,(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,⟨(R u43 Z1774 43),Z3637,(R u43 Z1774 43),(R u43 Z1774 43)⟩⟩,⟨⟨(R u43 Z530 43),Z2600,Z3883,(R u43 Z530 43)⟩,⟨(R (R (R (R Z1037 u82 82) u83 83) u92 92) u116 116),(R u121 (R u91 Z3029 91) 121),Z4072,(R (R (R (R Z1037 u82 82) u83 83) u92 92) u116 116)⟩,⟨Z1511,Z3439,Z1511,Z1511⟩,⟨(R u37 Z1879 37),Z3680,(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u48 Z2029 48),Z3760,(R u1 Z45 1)⟩,⟨Z678,Z2661,Z3936,Z678⟩,⟨Z1182,(R u126 (R Z3206 u122 122) 126),Z1182,Z1182⟩,⟨(R (R Z1603 u87 87) u93 93),Z3521,(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩⟩,⟨⟨Z184,(R (R (R Z2272 u106 106) u107 107) u112 112),Z3824,Z184⟩,⟨(R u48 Z796 48),Z2814,Z3969,(R u48 Z796 48)⟩,⟨(R u57 Z1242 57),(R u126 Z3305 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1712,Z3608,Z1712,Z1712⟩⟩,⟨⟨Z476,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3862,Z476⟩,⟨Z943,(R Z2883 u64 64),Z4022,Z943⟩,⟨(R (R u91 (R (R Z1388 u83 83) u89 89) 91) u92 92),Z3359,(R (R u91 (R (R Z1388 u83 83) u89 89) 91) u92 92),(R (R u91 (R (R Z1388 u83 83) u89 89) 91) u92 92)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u107 107),Z3645,(R (R (R Z1813 u67 67) u97 97) u107 107),(R (R (R Z1813 u67 67) u97 97) u107 107)⟩⟩,⟨⟨Z566,(R Z2618 u59 59),Z3896,Z566⟩,⟨(R u21 Z1050 21),Z3052,Z4107,(R u21 Z1050 21)⟩,⟨Z1538,Z3460,Z1538,Z1538⟩,⟨(R u37 Z1910 37),Z3696,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R (R Z2112 u73 73) u97 97) u106 106) u107 107),Z3764,(R u1 Z99 1)⟩,⟨(R Z747 u47 47),Z2665,Z3943,(R Z747 u47 47)⟩,⟨Z1191,Z3211,Z1191,Z1191⟩,⟨Z1614,Z3547,Z1614,Z1614⟩⟩,⟨⟨(R Z323 u5 5),(R u101 Z2307 101),Z3828,(R Z323 u5 5)⟩,⟨Z808,(R Z2829 u53 53),Z3980,Z808⟩,⟨Z1293,Z3319,Z1293,Z1293⟩,⟨(R u42 Z1729 42),Z3614,(R u42 Z1729 42),(R u42 Z1729 42)⟩⟩,⟨⟨Z480,(R Z2562 u58 58),Z3868,Z480⟩,⟨Z989,(R u57 Z2923 57),Z4033,Z989⟩,⟨(R u21 Z1449 21),Z3425,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R Z1839 u44 44),Z3654,(R Z1839 u44 44),(R Z1839 u44 44)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z2649,Z3903,(R (R Z589 u28 28) u44 44)⟩,⟨(R u21 Z1080 21),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4147,(R u21 Z1080 21)⟩,⟨Z1553,Z3496,Z1553,Z1553⟩,⟨(R u37 Z1961 37),Z3713,(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩⟩,⟨⟨⟨Z141,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3776,Z141⟩,⟨Z778,Z2766,Z3953,Z778⟩,⟨Z1196,(R (R (R Z3234 u47 47) u59 59) u64 64),Z1196,Z1196⟩,⟨(R Z1630 u64 64),Z3568,(R Z1630 u64 64),(R Z1630 u64 64)⟩⟩,⟨⟨(R u1 Z420 1),(R u48 (R u42 Z2340 42) 48),Z3832,(R u1 Z420 1)⟩,⟨Z896,Z2859,(R u81 Z3994 81),Z896⟩,⟨(R (R Z1311 u28 28) u58 58),Z3325,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨(R (R (R Z1760 u66 66) u97 97) u106 106),Z3619,(R (R (R Z1760 u66 66) u97 97) u106 106),(R (R (R Z1760 u66 66) u97 97) u106 106)⟩⟩,⟨⟨(R u43 Z516 43),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3875,(R u43 Z516 43)⟩,⟨(R Z1011 u28 28),(R u121 Z2935 121),Z4043,(R Z1011 u28 28)⟩,⟨(R u21 Z1462 21),Z3432,(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨(R Z1865 u116 116),Z3663,(R Z1865 u116 116),(R Z1865 u116 116)⟩⟩,⟨⟨(R Z612 u92 92),Z2653,Z3919,(R Z612 u92 92)⟩,⟨(R u21 Z1131 21),(R (R (R Z3102 u92 92) u116 116) u122 122),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1563,Z3503,Z1563,Z1563⟩,⟨(R Z1983 u47 47),Z3719,(R Z1983 u47 47),(R Z1983 u47 47)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
