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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 83572547584016) (lf 57349) (lf 57349)) (lf 11879653543) (lf 972888033719779464) (lf 2056419)) (node (node (lf 112711552966797) (lf 11274616867) (lf 112711552966797) (lf 112711552966797)) (lf 35737416572945) (lf 132505178579145) (lf 141304358904001)) (node (node (lf 18143619768329) (lf 15301640259) (lf 18143619768329) (lf 18143619768329)) (lf 4228358203) (lf 13134568226422340206628) (lf 3244331)) (node (lf 35736342700049) (lf 1441187619047604256) (lf 139104396091597) (lf 3490135))) (node (node (node (lf 2483200005) (lf 86871619387416) (lf 2483200005) (lf 2483200005)) (lf 1053944579064430754) (lf 1053962173398220994) (lf 25233924200)) (node (node (lf 7674566190327676371080) (lf 1925155) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7084346957107568115856) (lf 22951804950) (lf 3416479)) (node (node (lf 120407194837147) (lf 15772221512) (lf 120407194837147) (lf 120407194837147)) (lf 35738221977645) (lf 13208337187768711561254) (lf 3309885)) (node (lf 811043) (lf 1613893) (lf 62129856700463) (lf 3457381))) (node (node (node (lf 1543626759) (lf 139648178307096) (lf 1543626759) (lf 1543626759)) (lf 15906218125) (lf 14832738445) (lf 139105067180253)) (node (node (lf 1677893651) (lf 125355600674856) (lf 1677893651) (lf 1677893651)) (lf 33538661834789) (lf 9224371956933029675162) (lf 3326231)) (node (node (lf 8117288054694580748428) (lf 16913317990) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100905906333) (lf 66527500755017) (lf 3293509)) (node (lf 125905692598437) (lf 6912811079) (lf 8855513644349823500462) (lf 3342703))) (node (node (node (lf 40134926082057) (lf 139648446742556) (lf 40134926082057) (lf 40134926082057)) (lf 16040452263) (lf 16040845519) (lf 210015244632126)) (node (node (lf 810731505810817156) (lf 131953475846196) (lf 810731505810817156) (lf 810731505810817156)) (lf 1107989973884518550) (lf 6241787937) (lf 3178789)) (node (lf 7010483411371519295630) (lf 140200686117039) (lf 893035) (lf 3342667)) (node (lf 15503532199) (lf 44535120437257) (lf 141303419363565) (lf 3473785)))) (node (node (node (node (lf 1106053) (lf 92368640737296) (lf 1106053) (lf 1106053)) (lf 792726454291169416) (lf 745549) (lf 1728691)) (node (node (lf 96217938927759) (lf 12885426211) (lf 96217938927759) (lf 96217938927759)) (lf 91882494649641645491191824) (lf 1080978823360118928) (lf 1157564759124410560)) (node (node (lf 1261025489527685128) (lf 1925315) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 4228341811) (lf 129757741859012) (lf 3244337)) (node (lf 88521357631641) (lf 17248559295) (lf 139104127590573) (lf 3375457))) (node (node (node (lf 10000343173) (lf 98966247473176) (lf 10000343173) (lf 10000343173)) (lf 7315267629) (lf 7315529805) (lf 2056315)) (node (node (lf 1204243) (lf 16107462768) (lf 1204243) (lf 1204243)) (lf 8855301943827363070096) (lf 14564262040) (lf 3547567)) (node (node (lf 1286173) (lf 139651399532616) (lf 1286173) (lf 1286173)) (lf 11658630518499585654812) (lf 1108016365720846534) (lf 3326271)) (node (lf 1859747) (lf 6778626117) (lf 110620845065368920025317422) (lf 3408231))) (node (node (node (lf 11208302727) (lf 92369446043676) (lf 11208302727) (lf 11208302727)) (lf 3288719375) (lf 5436465223) (lf 141304224653501)) (node (node (lf 1946361877) (lf 131952670539816) (lf 1946361877) (lf 1946361877)) (lf 1387141674136125476) (lf 761933) (lf 3473689)) (node (node (lf 8117414157133615890572) (lf 16643981419) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 69823350956091) (lf 62129454227529) (lf 3342663)) (node (lf 125906229502117) (lf 98531217785703672605851654) (lf 62129856946257) (lf 3457393))) (node (node (node (lf 110510650499207) (lf 98966650126366) (lf 110510650499207) (lf 110510650499207)) (lf 8781505959783715618958) (lf 5436465225) (lf 140203773386943)) (node (node (lf 17044108140551) (lf 12885450816) (lf 17044108140551) (lf 17044108140551)) (lf 2039989) (lf 23622975520) (lf 3211559)) (node (lf 8191210140077751713934) (lf 140200551866527) (lf 1941739) (lf 3293521)) (node (lf 8486285992611741450374) (lf 12101532530700077023240) (lf 1153054011731837104) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 125353990062096) (lf 1597575) (lf 1597575)) (lf 483363) (lf 1695949) (lf 2040055)) (node (node (lf 783713206245908614) (lf 1597603) (lf 783713206245908614) (lf 783713206245908614)) (lf 132503030849681) (lf 22817767492) (lf 3195139)) (node (node (lf 10805780617) (lf 16644595832) (lf 10805780617) (lf 10805780617)) (lf 16845873339) (lf 129757741613220) (lf 3391797)) (node (lf 106113677910161) (lf 9445602264933595480224) (lf 9298240007368015970476) (lf 3490145))) (node (node (node (lf 13221601413) (lf 109961363914776) (lf 13221601413) (lf 13221601413)) (lf 12685025453) (lf 7315628109) (lf 17114833147)) (node (node (lf 10134659219) (lf 2064547) (lf 10134659219) (lf 10134659219)) (lf 11289668610479358230546) (lf 6241869851) (lf 3326217)) (node (node (lf 86322065875085) (lf 131956697071716) (lf 86322065875085) (lf 86322065875085)) (lf 139100906021045) (lf 9076870067985174806694) (lf 3440961)) (node (lf 29139809902597) (lf 125907840344261) (lf 132507192058031) (lf 3539303))) (node (node (node (lf 13356032135) (lf 109961632350236) (lf 13356032135) (lf 13356032135)) (lf 7449468967) (lf 5302181903) (lf 1153060609606910140)) (node (node (lf 29139004465157) (lf 105565196386356) (lf 29139004465157) (lf 29139004465157)) (lf 12685058213) (lf 139103053652125) (lf 3195163)) (node (node (lf 10551816850933027127310) (lf 17046683755) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 69823216705567) (lf 57731139051561) (lf 3457353)) (node (lf 1368103) (lf 1035941177349128326) (lf 62129722499121) (lf 3359091))) (node (node (node (lf 110511187370117) (lf 125354929586206) (lf 110511187370117) (lf 110511187370117)) (lf 62125695688745) (lf 5436448841) (lf 9445881521099197104318)) (node (node (lf 2080563207) (lf 126456722931776) (lf 2080563207) (lf 2080563207)) (lf 1384601) (lf 106993846205060452603936802) (lf 3326247)) (node (lf 35736342749209) (lf 140200551768223) (lf 1941613) (lf 3424597)) (node (lf 26940786647049) (lf 119311039013063) (lf 1153054011597390000) (lf 3416479)))) (node (node (node (node (lf 1089541) (lf 136349106503696) (lf 1089541) (lf 1089541)) (lf 1532077) (lf 1695939) (lf 2039929)) (node (node (lf 44533509398537) (lf 15302156388) (lf 44533509398537) (lf 44533509398537)) (lf 132503030833297) (lf 186923151294484) (lf 3293443)) (node (node (lf 10404369013426501156891) (lf 17047249022) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 16845856923) (lf 56631493189671) (lf 3178813)) (node (lf 1335331) (lf 1614019) (lf 62129856897103) (lf 3309923))) (node (node (node (lf 1105927) (lf 15771828248) (lf 1105927) (lf 1105927)) (lf 11611185293) (lf 14832738501) (lf 17114816699)) (node (node (lf 14161240211) (lf 105564391079976) (lf 14161240211) (lf 14161240211)) (lf 1532083) (lf 14967070931) (lf 3178773)) (node (node (lf 121508719763613) (lf 15435915366) (lf 121508719763613) (lf 121508719763613)) (lf 139101174472861) (lf 57731273498665) (lf 3547567)) (node (lf 55528357404677) (lf 918844288368394372) (lf 140203773452495) (lf 3342701))) (node (node (node (lf 40134925950983) (lf 15771861020) (lf 40134925950983) (lf 40134925950983)) (lf 12819243183) (lf 16040730831) (lf 2089087)) (node (node (lf 83417800140907063963435012) (lf 125356405981236) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1564851) (lf 139652943790286) (lf 3440925)) (node (node (lf 122608365609119) (lf 139654083887216) (lf 122608365609119) (lf 122608365609119)) (lf 140200686117051) (lf 66527500509225) (lf 3195211)) (node (lf 10847144907794593103878) (lf 40136939708425) (lf 111225344864161882050265136) (lf 3375481))) (node (node (node (lf 9887797121270329483268) (lf 131951999451166) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26941055115281) (lf 101553901283135817486237712) (lf 141304359002353)) (node (node (lf 10671546503) (lf 136352327729216) (lf 10671546503) (lf 10671546503)) (lf 12953493657) (lf 55531981545509) (lf 3457321)) (node (lf 4362346527) (lf 35738356162593) (lf 13429720636300764741676) (lf 3359063)) (node (lf 10920940888539839889416) (lf 119311039013001) (lf 203417839222834) (lf 3441023))))) (node (node (node (node (node (lf 155653) (lf 85771570872336) (lf 155653) (lf 155653)) (lf 97318121824393) (lf 972891882211819656) (lf 2056403)) (node (node (lf 918828892453707908) (lf 11275624488) (lf 918828892453707908) (lf 918828892453707908)) (lf 62126769446953) (lf 114912724066449) (lf 141304224751857)) (node (node (lf 18143619751945) (lf 15302418532) (lf 18143619751945) (lf 18143619751945)) (lf 4094124083) (lf 13134550210374361710628) (lf 3260715)) (node (lf 2214797329) (lf 1441187618913386528) (lf 139104396091565) (lf 3539287))) (node (node (node (lf 4630683653) (lf 10200834072) (lf 4630683653) (lf 4630683653)) (lf 1417261) (lf 1679437) (lf 25233924200)) (node (node (lf 7674638256168252850316) (lf 1335403) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8855301943827497320616) (lf 22951804950) (lf 3449251)) (node (node (lf 102814874558611) (lf 131954818023496) (lf 102814874558611) (lf 102814874558611)) (lf 35738221977629) (lf 13208364209916567142438) (lf 3326269)) (node (lf 1351843) (lf 5167980613) (lf 69826438291535) (lf 3506533))) (node (node (node (lf 2617434119) (lf 86871887822876) (lf 2617434119) (lf 2617434119)) (lf 1433647) (lf 15906480269) (lf 139105067180221)) (node (node (lf 29139004465171) (lf 126455112319016) (lf 29139004465171) (lf 29139004465171)) (lf 33538661834773) (lf 1810525) (lf 3375385)) (node (node (lf 8117414157133615939732) (lf 139653412798566) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 7084401006900703232156) (lf 66527500754985) (lf 3342661)) (node (lf 125906229469349) (lf 4899528711) (lf 9372026984762365821102) (lf 3375473))) (node (node (node (lf 79791760533807327459983364) (lf 10603487262) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819226767) (lf 16040714383) (lf 141304358887647)) (node (node (lf 1237015) (lf 136351522422836) (lf 1237015) (lf 1237015)) (lf 1581237) (lf 23623073872) (lf 3309861)) (node (lf 8191075032088930599054) (lf 140200686117023) (lf 909419) (lf 3359055)) (node (lf 127004935774343) (lf 57729259970569) (lf 141303419347153) (lf 3506553)))) (node (node (node (node (lf 1204357) (lf 98965710602256) (lf 1204357) (lf 1204357)) (lf 385069) (lf 745551) (lf 1126035161941164210)) (node (node (lf 113810124972175) (lf 12886237248) (lf 113810124972175) (lf 113810124972175)) (lf 132503030849705) (lf 14698569875) (lf 1157564758855909568)) (node (node (lf 1261025489527668744) (lf 16107044931) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 8254906427) (lf 129757741858980) (lf 3277107)) (node (lf 88521357631633) (lf 12953559217) (lf 130307497500845) (lf 3408225))) (node (node (node (lf 11074084997) (lf 105563317338136) (lf 11074084997) (lf 11074084997)) (lf 4094009381) (lf 5436448781) (lf 8523833435)) (node (node (lf 1543675923) (lf 16643981347) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 16644776088) (lf 3383707)) (node (node (lf 51129237069845) (lf 126459138850916) (lf 51129237069845) (lf 51129237069845)) (lf 11658617006051033448476) (lf 1108016365720846502) (lf 3350935)) (node (lf 1351717) (lf 5167947781) (lf 110621361578709332567638062) (lf 3424615))) (node (node (node (lf 13355786375) (lf 98966515908636) (lf 13355786375) (lf 13355786375)) (lf 7449485359) (lf 7449747535) (lf 141304224522429)) (node (node (lf 29138736029701) (lf 136350717116456) (lf 29138736029701) (lf 29138736029701)) (lf 1387141674136125460) (lf 761885) (lf 3490073)) (node (node (lf 1302559) (lf 16644923512) (lf 1302559) (lf 1302559)) (lf 35738356146207) (lf 62129454227497) (lf 3375433)) (node (lf 125906229436549) (lf 127007486189767) (lf 62129856946225) (lf 3482023))) (node (node (node (lf 110511187370119) (lf 105563719991326) (lf 110511187370119) (lf 110511187370119)) (lf 1450033) (lf 62127843434569) (lf 9445881521099734106334)) (node (node (lf 2080579607) (lf 13087801408) (lf 2080579607) (lf 2080579607)) (lf 1581225) (lf 193520221159456) (lf 3227943)) (node (lf 1318945) (lf 12819226783) (lf 1958123) (lf 3342673)) (node (lf 1384489) (lf 12101532530700077006856) (lf 1085498367919390896) (lf 3277179)))) (node (node (node (node (lf 1335443) (lf 9664552976) (lf 1335443) (lf 1335443)) (lf 876603) (lf 1679555) (lf 17114783975)) (node (node (lf 927837190414786694) (lf 13422362659) (lf 927837190414786694) (lf 927837190414786694)) (lf 132503030833321) (lf 186923151294484) (lf 3227907)) (node (node (lf 14563942553) (lf 2064451) (lf 14563942553) (lf 14563942553)) (lf 12819325107) (lf 1892455) (lf 3473717)) (node (lf 88521223381137) (lf 565315) (lf 9298226494919463764140) (lf 3514795))) (node (node (node (lf 11074183301) (lf 125354526933016) (lf 11074183301) (lf 11074183301)) (lf 11879686285) (lf 14027432133) (lf 16980599003)) (node (node (lf 10403094675) (lf 17046683683) (lf 10403094675) (lf 10403094675)) (lf 1482931) (lf 1558312547454246938) (lf 3244301)) (node (node (lf 103914386186389) (lf 136354743648356) (lf 103914386186389) (lf 103914386186389)) (lf 139100906021021) (lf 62129454243941) (lf 3473729)) (node (lf 55528894308389) (lf 112713432342661) (lf 140203907735759) (lf 3342697))) (node (node (node (lf 7305658333200028598407) (lf 125354795368476) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449600047) (lf 12322920481182758518798) (lf 1153060609606779068)) (node (node (lf 1946329093) (lf 12080144436) (lf 1946329093) (lf 1946329093)) (lf 12685058197) (lf 121510666272924) (lf 3244315)) (node (node (lf 10551816850933027094542) (lf 17047576702) (lf 10551816850933027094542) (lf 10551816850933027094542)) (lf 69823216607263) (lf 66528037642313) (lf 3490121)) (node (lf 56628003282983) (lf 1646665) (lf 62129454063665) (lf 3391859))) (node (node (node (lf 110511187435657) (lf 126454441230366) (lf 110511187435657) (lf 110511187435657)) (lf 35737416622097) (lf 7583965261) (lf 9445881518900173848766)) (node (node (lf 10256524826167014998022) (lf 12885778496) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 2039977) (lf 15504023779) (lf 3375401)) (node (lf 2214846489) (lf 1581121) (lf 62129722662989) (lf 3473749)) (node (lf 57727112224777) (lf 119311039013061) (lf 1007715) (lf 3359103)))) (node (node (node (node (lf 1409359877) (lf 16912613392) (lf 1409359877) (lf 1409359877)) (lf 1925293) (lf 1794255) (lf 25233924200)) (node (node (lf 114910844559501) (lf 15435874339) (lf 114910844559501) (lf 114910844559501)) (lf 132504104607913) (lf 2801734) (lf 3318163)) (node (node (lf 10404369013426366930962) (lf 125357748158536) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 9224227824150620029082) (lf 61029808136231) (lf 3195197)) (node (lf 303139) (lf 1630403) (lf 62129856897071) (lf 3342691))) (node (node (node (lf 1543577607) (lf 131951596797976) (lf 1543577607) (lf 1543577607)) (lf 15906218149) (lf 15906480325) (lf 16846119099)) (node (node (lf 7748434236364146507923) (lf 11274838056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466515) (lf 16846151899) (lf 3211543)) (node (node (lf 121506572181645) (lf 15772467302) (lf 121506572181645) (lf 121506572181645)) (lf 103915996946589) (lf 66528037642343) (lf 3178821)) (node (lf 55528894275589) (lf 1026932878448541828) (lf 140203773452463) (lf 3244399))) (node (node (node (lf 22541666164741) (lf 131951865233436) (lf 22541666164741) (lf 22541666164741)) (lf 11879702671) (lf 14966972615) (lf 210015244730478)) (node (node (lf 86321931657363) (lf 126455917625396) (lf 86321931657363) (lf 86321931657363)) (lf 1466535) (lf 122610177917086) (lf 3522845)) (node (node (lf 87421577519247) (lf 16913465464) (lf 87421577519247) (lf 87421577519247)) (lf 12953575599) (lf 108807751488355205487820872) (lf 3244363)) (node (lf 11745435815) (lf 57729796874311) (lf 13577312605488510795824) (lf 3408249))) (node (node (node (lf 86321394720901) (lf 136350046027806) (lf 86321394720901) (lf 86321394720901)) (lf 62125695672361) (lf 132505178595529) (lf 141304359002305)) (node (node (lf 1253401) (lf 16913006656) (lf 1253401) (lf 1253401)) (lf 12148088985) (lf 57731139018789) (lf 3506473)) (node (lf 18143888220177) (lf 35738221944865) (lf 139104396091621) (lf 3408215)) (node (lf 10920940892388331929608) (lf 972891882211819716) (lf 2056439) (lf 3473791))))) (node (node (node (node (node (lf 286739) (lf 9663963152) (lf 286739) (lf 286739)) (lf 11342766217) (lf 972891882211803272) (lf 2056371)) (node (node (lf 9961593105863934074886) (lf 12080021539) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 62125695639569) (lf 132505178546321) (lf 141304224751809)) (node (node (lf 1261025489527685140) (lf 15436636262) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 4094124059) (lf 13134568224772871192612) (lf 3309867)) (node (lf 4362346521) (lf 12953575613) (lf 132507057627309) (lf 3391835))) (node (node (node (lf 4630814725) (lf 10939990040) (lf 4630814725) (lf 4630814725)) (lf 3288703013) (lf 5436448837) (lf 17249018073)) (node (node (lf 7674638256168252850312) (lf 1925283) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8855301943827497320592) (lf 136903761928345) (lf 3482023)) (node (node (lf 120407060603027) (lf 136352864600136) (lf 120407060603027) (lf 120407060603027)) (lf 35738221912093) (lf 127008828350631) (lf 3211583)) (node (lf 1368227) (lf 6778593349) (lf 69826438291503) (lf 3539301))) (node (node (node (lf 4764917767) (lf 10469269532) (lf 4764917767) (lf 4764917767)) (lf 3288719399) (lf 8707854109071898083468) (lf 139105067049149)) (node (node (lf 3556941843) (lf 11275165736) (lf 3556941843) (lf 3556941843)) (lf 29140480991253) (lf 761947) (lf 3408153)) (node (node (lf 8117414157133615939724) (lf 16107044971) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1564735) (lf 57731273269289) (lf 3211591)) (node (lf 125905424130181) (lf 6912860231) (lf 9372022478413690945710) (lf 3408241))) (node (node (node (lf 79791760605864921497911300) (lf 10940039198) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040583343) (lf 8781650092566125265038) (lf 141304358756543)) (node (node (lf 17044108140563) (lf 16912908340) (lf 17044108140563) (lf 17044108140563)) (lf 1482921) (lf 193520221159456) (lf 3326245)) (node (lf 8191210140627843104918) (lf 12819325087) (lf 876643) (lf 3178833)) (node (lf 15503581351) (lf 12101532530700077023300) (lf 141303419117745) (lf 3539321)))) (node (node (node (node (lf 1597573) (lf 105562780467216) (lf 1597573) (lf 1597573)) (lf 483373) (lf 876623) (lf 17114800375)) (node (node (lf 113810124955783) (lf 548899) (lf 113810124955783) (lf 113810124955783)) (lf 106114751783057) (lf 119860928987282) (lf 3162371)) (node (node (lf 10268876937) (lf 16107724912) (lf 10268876937) (lf 10268876937)) (lf 8254873627) (lf 125909249589412) (lf 3309875)) (node (lf 106113677910173) (lf 17248559281) (lf 139104127393965) (lf 3440993))) (node (node (node (lf 10000375941) (lf 10201096216) (lf 10000375941) (lf 10000375941)) (lf 7315365933) (lf 6241755205) (lf 8523833403)) (node (node (lf 3422740499) (lf 16644333688) (lf 3422740499) (lf 3422740499)) (lf 3959857203) (lf 1794139) (lf 3178761)) (node (node (lf 85837127663781805736230924) (lf 15301697636) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 139101174472891) (lf 1108012517094375590) (lf 3375425)) (node (lf 29140078370853) (lf 6778560517) (lf 140203907735783) (lf 3457383))) (node (node (node (lf 13355835527) (lf 105563585773596) (lf 13355835527) (lf 13355835527)) (lf 4228243495) (lf 5436465167) (lf 139104127525053)) (node (node (lf 1677893637) (lf 16912810024) (lf 1677893637) (lf 1677893637)) (lf 1387137825643986964) (lf 6241755165) (lf 3522841)) (node (node (lf 34636831121431) (lf 2064491) (lf 34636831121431) (lf 34636831121431)) (lf 69823350956079) (lf 66527500738633) (lf 3408201)) (node (lf 6641602578041397330052) (lf 127007083520135) (lf 62129856913457) (lf 3506545))) (node (node (node (lf 84122371432581) (lf 10603749406) (lf 84122371432581) (lf 84122371432581)) (lf 35737416622121) (lf 7583965263) (lf 9445881521099734106302)) (node (node (lf 1677910023) (lf 109964048269376) (lf 1677910023) (lf 1677910023)) (lf 1581209) (lf 1859683) (lf 3260711)) (node (lf 18144022470681) (lf 17114325167) (lf 1925347) (lf 3375445)) (node (lf 26940786663461) (lf 114912455614661) (lf 9445818464107209818288) (lf 3309947)))) (node (node (node (node (lf 1597587) (lf 15771762704) (lf 1597587) (lf 1597587)) (lf 10994736881380318609442) (lf 1794253) (lf 2089207)) (node (node (lf 1187857) (lf 13423108168) (lf 1187857) (lf 1187857)) (lf 106114751766673) (lf 22817767444) (lf 3252619)) (node (node (lf 7969714099905612644488) (lf 2064579) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819325083) (lf 61029942616135) (lf 3506485)) (node (lf 106113677893785) (lf 581699) (lf 1957999) (lf 3539297))) (node (node (node (lf 13221666949) (lf 126454038577176) (lf 13221666949) (lf 13221666949)) (lf 15906250925) (lf 14832771277) (lf 16980598971)) (node (node (lf 14161191059) (lf 17046986878) (lf 14161191059) (lf 14161191059)) (lf 12550840499) (lf 14967087323) (lf 3293455)) (node (node (lf 103914386186381) (lf 16913301604) (lf 103914386186381) (lf 103914386186381)) (lf 139101174472885) (lf 66527500755045) (lf 3506497)) (node (lf 55528088969221) (lf 125907571875973) (lf 140203907735727) (lf 3178861))) (node (node (node (lf 1122313) (lf 126454307012636) (lf 1122313) (lf 1122313)) (lf 7449468943) (lf 14027448519) (lf 1139548160517701820)) (node (node (lf 3557007381) (lf 13087703092) (lf 3557007381) (lf 3557007381)) (lf 12148056213) (lf 140202699612319) (lf 3277083)) (node (node (lf 88521357615255) (lf 136355548954736) (lf 88521357615255) (lf 88521357615255)) (lf 11732417495893935505438) (lf 66528037642281) (lf 3539273)) (node (lf 56627600613383) (lf 44535120453701) (lf 13577312605488510992464) (lf 3539315))) (node (node (node (lf 110512261177481) (lf 10604077086) (lf 110512261177481) (lf 110512261177481)) (lf 62126769446959) (lf 7583965257) (lf 9408965512754617893054)) (node (node (lf 10671562903) (lf 15772155968) (lf 10671562903) (lf 10671562903)) (lf 2039961) (lf 8634112179769926238370) (lf 3408169)) (node (lf 35736342749201) (lf 35738356260913) (lf 62129722662957) (lf 3490133)) (node (lf 10920688686960707141640) (lf 114912455598217) (lf 1007667) (lf 3383707)))) (node (node (node (node (lf 2483101701) (lf 139647641436176) (lf 2483101701) (lf 2483101701)) (lf 1532079) (lf 1925327) (lf 25233924200)) (node (node (lf 114910844690577) (lf 15436374118) (lf 114910844690577) (lf 114910844690577)) (lf 132503030800529) (lf 22951804950) (lf 3326211)) (node (node (lf 87421711769747) (lf 126457259802696) (lf 87421711769747) (lf 87421711769747)) (lf 1548349) (lf 13208364209916567371846) (lf 3244349)) (node (lf 319523) (lf 1728707) (lf 69826572574799) (lf 3375461))) (node (node (node (lf 2617319431) (lf 136349643374616) (lf 2617319431) (lf 2617319431)) (lf 12684992653) (lf 13758931085) (lf 141304224768237)) (node (node (lf 1220629) (lf 13087604776) (lf 1220629) (lf 1220629)) (lf 12550824083) (lf 14967070875) (lf 3277079)) (node (node (lf 121508719730829) (lf 131956831289446) (lf 121508719730829) (lf 121508719730829)) (lf 139100905971885) (lf 62129454243913) (lf 3227973)) (node (lf 88255274378863047984037892) (lf 1630279) (lf 131407143362735) (lf 3285391))) (node (node (node (lf 22541666230281) (lf 136349911810076) (lf 22541666230281) (lf 22541666230281)) (lf 16040468655) (lf 16040714439) (lf 1720444884832075838)) (node (node (lf 86321931657349) (lf 12080472116) (lf 86321931657349) (lf 86321931657349)) (lf 1564839) (lf 139652943790238) (lf 3359007)) (node (node (lf 122606218076311) (lf 139654620758136) (lf 122606218076311) (lf 122606218076311)) (lf 12953575583) (lf 108807751488355205487591464) (lf 3260747)) (node (lf 127005338443943) (lf 44535120453641) (lf 13577312605488242360368) (lf 3424633))) (node (node (node (lf 95118293082253) (lf 16912728094) (lf 95118293082253) (lf 95118293082253)) (lf 35737416605713) (lf 114912858284177) (lf 141304358969585)) (node (node (lf 18143619768341) (lf 139650862661696) (lf 18143619768341) (lf 18143619768341)) (lf 12953395353) (lf 59930162274341) (lf 3522857)) (node (lf 2214830105) (lf 1441187619047702576) (lf 132507057823949) (lf 3424599)) (node (lf 10920940892388331913224) (lf 7969930299079227113608) (lf 2023651) (lf 3506559))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10939924496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879653541) (lf 647245) (lf 1859763)) (node (node (lf 87420906365063) (lf 12080930868) (lf 87420906365063) (lf 87420906365063)) (lf 62126769446929) (lf 1080978823360118984) (lf 141304224686273)) (node (node (lf 1261021641035644936) (lf 1925187) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 8254890043) (lf 13134568226422339960868) (lf 3326251)) (node (lf 4362346513) (lf 12953575601) (lf 139104127590605) (lf 3318163))) (node (node (node (lf 9463472261) (lf 92369177608216) (lf 9463472261) (lf 9463472261)) (lf 4094042157) (lf 6241787981) (lf 140754200477912)) (node (node (lf 7674638256168252833928) (lf 16107044899) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8855301943827497287824) (lf 16644776136) (lf 3514795)) (node (node (lf 120409073885339) (lf 16913072200) (lf 120409073885339) (lf 120409073885339)) (lf 33538661785629) (lf 131407143297191) (lf 3309887)) (node (lf 1466531) (lf 4899512325) (lf 69826438094895) (lf 3359079))) (node (node (node (lf 4765048839) (lf 10940022812) (lf 4765048839) (lf 4765048839)) (lf 4228259887) (lf 1695823) (lf 141304224653533)) (node (node (lf 29139004497941) (lf 15771959336) (lf 29139004497941) (lf 29139004497941)) (lf 33538661720085) (lf 6241869853) (lf 3424537)) (node (node (lf 8117414155484147122316) (lf 16108052592) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35738356244511) (lf 66528037642341) (lf 3227975)) (node (lf 99517413499013) (lf 6912794631) (lf 1974385) (lf 3441009))) (node (node (node (lf 84122371432583) (lf 92369580261406) (lf 84122371432583) (lf 84122371432583)) (lf 16040452239) (lf 1712209) (lf 140204578824383)) (node (node (lf 1677910035) (lf 139650057355316) (lf 1677910035) (lf 1677910035)) (lf 1482905) (lf 23623073824) (lf 3162407)) (node (lf 8191210140627843072142) (lf 17114325179) (lf 1007723) (lf 3211601)) (node (lf 15503515783) (lf 12101532526851584983048) (lf 1153054011731837136) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 13087408144) (lf 1204359) (lf 1204359)) (lf 483375) (lf 12175328519692063703106) (lf 16712130791)) (node (node (lf 113811198828687) (lf 1335363) (lf 113811198828687) (lf 113811198828687)) (lf 132504104607919) (lf 6241689621) (lf 3187075)) (node (node (lf 14563877013) (lf 16643981379) (lf 14563877013) (lf 14563877013)) (lf 12819341499) (lf 1062975421309026468) (lf 3375413)) (node (lf 88521357598865) (lf 17248559265) (lf 8855504637150434525356) (lf 3473761))) (node (node (node (lf 11074117765) (lf 13087473688) (lf 11074117765) (lf 11074117765)) (lf 11879686309) (lf 7315497029) (lf 13946306040904549089338)) (node (node (lf 10109040946669330530323) (lf 2064419) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 3557187603) (lf 8255152219) (lf 3211529)) (node (node (lf 121506840682651) (lf 15772450916) (lf 121506840682651) (lf 121506840682651)) (lf 103916399665309) (lf 1108016365720617126) (lf 3408193)) (node (lf 55528357437477) (lf 97926681079912863791333380) (lf 132507192058063) (lf 3506535))) (node (node (node (lf 13355901063) (lf 10469531676) (lf 13355901063) (lf 13355901063)) (lf 3154436111) (lf 7449731143) (lf 1153060609606910172)) (node (node (lf 3556974613) (lf 139649252048936) (lf 3556974613) (lf 3556974613)) (lf 1387141674136010772) (lf 139103053766813) (lf 3162395)) (node (node (lf 10551816850933027127318) (lf 2064619) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 69823350956063) (lf 66527500738601) (lf 3424585)) (node (lf 8412490009117514285188) (lf 927851487757353094) (lf 62129856716849) (lf 3539313))) (node (node (node (lf 110510650499205) (lf 109961766567966) (lf 110510650499205) (lf 110510650499205)) (lf 26941189333009) (lf 5436465169) (lf 9445881521099733975230)) (node (node (lf 2080563219) (lf 125357211287616) (lf 2080563219) (lf 2080563219)) (lf 2040001) (lf 6913040483) (lf 3309863)) (node (lf 2214846493) (lf 17114325151) (lf 2056427) (lf 3391829)) (node (lf 22542605918217) (lf 119310502125765) (lf 1153054011731607728) (lf 3342715)))) (node (node (node (node (lf 873787397950718084) (lf 131951059927056) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433773) (lf 1925325) (lf 2023655)) (node (node (lf 44533509398543) (lf 15301640227) (lf 44533509398543) (lf 44533509398543)) (lf 132504104607917) (lf 22817570836) (lf 3260675)) (node (node (lf 10404224882845128286226) (lf 17046683715) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12550824091) (lf 57731273252903) (lf 3522869)) (node (lf 864779649745617040) (lf 811075) (lf 69826572574823) (lf 3162467))) (node (node (node (lf 13221798021) (lf 10201423896) (lf 13221798021) (lf 13221798021)) (lf 12684992677) (lf 15906513101) (lf 17114816731)) (node (node (lf 14161207443) (lf 98967321215016) (lf 14161207443) (lf 14161207443)) (lf 12148170899) (lf 14832853203) (lf 3522835)) (node (node (lf 121506572230797) (lf 139653278580836) (lf 121506572230797) (lf 121506572230797)) (lf 139101174472877) (lf 57731273498697) (lf 3522881)) (node (lf 55528894341157) (lf 125907840311429) (lf 132507191861423) (lf 3309933))) (node (node (node (lf 22541666164743) (lf 10469859356) (lf 22541666164743) (lf 22541666164743)) (lf 11879702695) (lf 14966989007) (lf 1153060608667254972)) (node (node (lf 3556941829) (lf 109963242962996) (lf 3556941829) (lf 3556941829)) (lf 846776247694688404) (lf 140202699514015) (lf 3326235)) (node (node (lf 105014166282395) (lf 16913399920) (lf 105014166282395) (lf 105014166282395)) (lf 11732696719070832476190) (lf 62129453998121) (lf 3162443)) (node (lf 10846892702916925472774) (lf 57729259987013) (lf 13577312605488510992432) (lf 3252619))) (node (node (node (lf 6198790635083801870468) (lf 15771877406) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 35737416605737) (lf 7583965201) (lf 141304359002361)) (node (node (lf 10671546515) (lf 131954281152576) (lf 10671546515) (lf 10671546515)) (lf 12953493673) (lf 1876069) (lf 3424553)) (node (lf 2214846481) (lf 35738356260897) (lf 13429734148749316948012) (lf 3539285)) (node (lf 10920940892388331929636) (lf 119310502109321) (lf 811059) (lf 3408255)))) (node (node (node (node (lf 4630585349) (lf 85772107743256) (lf 4630585349) (lf 4630585349)) (lf 1925295) (lf 1925339) (lf 3080313)) (node (node (lf 6493974569610265067656) (lf 876579) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132504104607889) (lf 2801686) (lf 3350935)) (node (node (lf 102815008792731) (lf 13422649416) (lf 102815008792731) (lf 102815008792731)) (lf 35738222026805) (lf 13208364209916567371814) (lf 3277117)) (node (lf 417827) (lf 1859779) (lf 69826572574767) (lf 3391845))) (node (node (node (lf 4764803079) (lf 16912678936) (lf 4764803079) (lf 4764803079)) (lf 15906349229) (lf 15906611405) (lf 141304224768221)) (node (node (lf 29138736029715) (lf 109962437656616) (lf 29138736029715) (lf 29138736029715)) (lf 1482805) (lf 14698569883) (lf 3293463)) (node (node (lf 6936696433977169445004) (lf 136354877866086) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100905971869) (lf 62129454243881) (lf 3260741)) (node (lf 88255274414894044026257412) (lf 5302198343) (lf 140203773255855) (lf 3309935))) (node (node (node (lf 40134926016521) (lf 16912711708) (lf 40134926016521) (lf 40134926016521)) (lf 11745419407) (lf 13893165199) (lf 210015244730430)) (node (node (lf 99516339658901) (lf 15772057652) (lf 99516339658901) (lf 99516339658901)) (lf 1368215) (lf 139652943691934) (lf 3522847)) (node (node (lf 122608365592731) (lf 17047715966) (lf 122608365592731) (lf 122608365592731)) (lf 17114341567) (lf 1925227) (lf 3293515)) (node (lf 11342766215) (lf 57729796874309) (lf 13577312604388730732592) (lf 3449251))) (node (node (node (lf 112710479126669) (lf 139648580960286) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446957) (lf 132505178595473) (lf 141304358969537)) (node (node (lf 13745439023113) (lf 13423370312) (lf 13745439023113) (lf 13745439023113)) (lf 1116998272785121432) (lf 13134568226422340206660) (lf 3162411)) (node (lf 4362346525) (lf 1441187619047702560) (lf 132507057823917) (lf 3473751)) (node (lf 97318121824421) (lf 936859236700815496) (lf 2023603) (lf 3539327))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x126a317c5670c5d 0xf1424d49618782 0x25963ef878c92c7 0x37c0e649678d8e) (w 0x8e409f40df81ba 0xd841104969846e 0x1fc43cf435986b2 0x12723cfc7c506c3)) (q (w 0x42436186ab0ef2 0x25b63fa877892d7 0x16c003496f8e96 0x181c295497180ae) (w 0x25b436145ff8bfe 0x193a4bac49f12e7 0x1fd43f949778c62 0x25ee075849c92f3))) (q (q (w 0x25da376c7bd0dd9 0x238c47288e70cee 0x23942bd88d892fb 0xbe445c497f91c2) (w 0x13bc28e42fb85f6 0x18c433d86529303 0x26163fa876c9307 0x126c24989878ef2)) (q (w 0x262e4c3849a9313 0x23ea4c6c7f10e5d 0x23f24c7c67f0cee 0x263e4c7895f0d0a) (w 0x260a4c8c6310ca5 0x1fd43c44993866a 0x13a44cbc7f3132b 0x266e4c384969333)))) (q (q (q (w 0x1f442fc499d8936 0x14ec2ee47d18d56 0x257433d88f8933f 0x1dfa4d0c98f12b6) (w 0x1dba4d1c7ad0f96 0x269e3c589a58fe2 0x22e24d4c4e50926 0x20aa4d5c2ed05e2)) (q (w 0x26b64d5882705d6 0x126c4cac9950ef1 0x1e463c98790935f 0x26ce27489b18e6a) (w 0x1dc24dac98d0e21 0x4b424c86d90fbe 0x1b6635387fc8933 0x20aa3b8c9a709c9))) (q (q (w 0x26de17d882705ee 0x1cb24dcc6310ca1 0x1fa436849bb8fea 0x26f635d80f28da3) (w 0x238a4dfc18902c1 0x58a4e0c8d7094a 0x1a0c47d41638312 0x270e330859711ee)) (q (w 0x17d4156865b06ad 0x271e3fa87c2938b 0x15ec32b49c98f4e 0x1a6e34d86be9397) (w 0xbec46882fd116d 0x1c143c3875e85f7 0x126a35fc215081e 0x16d42f449cd88a2))))) (q (q (q (q (w 0x85434f8706939f 0x1c443f887da8e0f 0x140a4e9c61f13a3 0xcfc32949d58bee) (w 0x276631a822093af 0x276e17382f1116d 0x100a4eec2f11091 0x1b024efc4010866)) (q (w 0x1fc438846c18d3e 0x22b4488801693c3 0x278e17888c49223 0x279626885810cad) (w 0x279e3ba87930e29 0x27ae24b89e9859a 0x27b63d087cb0ee5 0x20ca4f7c503092e))) (q (q (w 0x5a4f8c83b0a8e 0x185c29749f38576 0xd9e1b3822093eb 0xe0a4ddc9bb0fe5) (w 0x1e4c3ba49f7936a 0x27e62b886568eeb 0x1cc43eec7df0fb9 0x1f6a4fec61d13f7)) (q (w 0x187c24b89ff934a 0x280e3fa87a69403 0x17a2502c62b0cbd 0x133c2104a078af6) (w 0x1c1638282149413 0x17124e3c9c70fe5 0x49426045c588ba 0x1e9c28e4a0b8916)))) (q (q (q (w 0x1de424f4a0d8d56 0x28463c48a0f8d56 0x27dc1674a1389d2 0xe0a50ac1b30506) (w 0xba44144a1782d6 0x142c4194a1985ea 0x28763f886f49437 0x58422d84bd09b1)) (q (w 0x5e44104a1f82ce 0x1a9c3c0849a9443 0x5ac05288008d4f 0x28963ef877c9447) (w 0xe0a513c49b0ff2 0x62c0b5881f0646 0xd3c1c04a2982ce 0x28a44108a2b82f2))) (q (q (w 0x6cc2b88a1a9453 0x1f240fb85df0356 0x1ccc35186a50dee 0x1f7c3a746a58e62) (w 0x13a41f4878d0e9f 0x28b6318866a9437 0x13a402a805f1445 0x17e3a5878907d2)) (q (w 0x1c04511c7d70d25 0x8ec2c84a2f800e 0x882518c5090a1a 0x1de424d4a33867a) (w 0x7dc3798a358d56 0xcc45194a378366 0x1c511875a9467 0x1f5c3ad4a23881e)))))) (q (q (q (q (q (w 0x1dbc3f8874c9473 0x17c51482a68e9b 0x1aac2ab82830d4a 0x79416e8779104e) (w 0x286424d82df05e6 0x20ac420883b08ea 0x20fc34286770d06 0xe6c1e7845f08aa)) (q (w 0x149402881d1077a 0x161c284405f87a6 0x1a962c3850a88bf 0x28a619983410441) (w 0x1112504c4d11411 0x88400b858d006a 0x48408f80b30842 0x28245148149028a))) (q (q (w 0x5c3198a0a9477 0x28ec03f807b0842 0x28fe0c58a3d9412 0x1a72520c1b30a05) (w 0xadc05d469d8d3e 0xade15c860a8177 0x142234fc79109c5 0x1a1441f4a438742)) (q (w 0x291e3c98780948b 0x207c41081e51479 0x5ac0bf81791002 0x138c273846708ee) (w 0x20e402881a50736 0x182c05c8142947b 0x197c1c0862902d6 0x5a40c580929493)))) (q (q (q (w 0xd3c410811d0286 0x152c51b40939492 0x18f42848a379066 0x2d424b860b0742) (w 0xb7c16e8093017a 0x1cb40e882bb1432 0x1fe43bc86ab0eda 0x210424d877d0d46)) (q (w 0x69441c8a290cee 0x143451b40938506 0x7da51bc0350066 0x292e2a58a498366) (w 0x10840a384bf0c15 0x14242c3802f0c7a 0x292c41983b50a1a 0xe6c50c82db146e))) (q (q (w 0x5c41c81d1077a 0x209c51482830126 0x132c40f81e103ca 0x1bcc3c48a3d0986) (w 0x20fc24d87790d56 0xe6c41d8a451056 0x20e42928051034a 0x183c02f88310796)) (q (w 0x1a0c41f405f877a 0xb6c305405f80be 0x19dc26c84b90c66 0x183c02f845b107e) (w 0x18cc305405f8a4a 0x1252049c4d90972 0x88225cc4cb01aa 0x18cc31a84210b1a))))) (q (q (q (q (w 0x282451486570ca6 0x20e40d281e51413 0x189c25483cb107e 0x207c02f860f0736) (w 0x1de4355876d0972 0x17e50c83bd0936 0x28de0d985510a05 0x28f627389b106fd)) (q (w 0x139a522c9af09cd 0x26d41bf4a4d934e 0x8d42f349b58596 0xa0c1c04a4f8bde) (w 0x294e31c822094a3 0x1d4a4b5c0eb12d5 0x295637d87538f26 0x155c23a81fb07d2))) (q (q (w 0x1aa43664a578506 0x13a252cc10b0d9b 0xe942484a5b88ee 0x297e064884a94bb) (w 0x1a530c46709d5 0x1252531c6950d26 0x28743b74a659316 0x299e3b78494943b)) (q (w 0x422534c11f02c9 0xe9446c4a6b80ba 0x1c1c3e04a6d91ae 0x1bde4b286f694df) (w 0x88237ec6a90df9 0x155c1f441dd83ba 0x47c0a2496588ea 0x1c5e354871694e3)))) (q (q (q (w 0x852517ca2f0429 0x1d6c20747018e02 0xcec197822094e7 0xcee3e587c8865f) (w 0x13ac2ef87c98f1e 0x24d433b893694eb 0x19dc33e895694ef 0x257c341895894f3)) (q (w 0x4842604a7994f2 0x295a260c63709aa 0x1fc43624a7b80c2 0xa0c52547118e22) (w 0x29fe3b7849694fb 0x1f3a540c18b014d 0x1aa639b85df0d52 0x1d42541c0cf0599))) (q (q (w 0x2a1636487518f96 0x42a52fc0cf14bd 0x1d3424b4a85950a 0x2a1e15582d68e9b) (w 0x25960308a8512c9 0x125a542c5890a15 0x2a2e2868a898742 0x2a360c2817d1099)) (q (w 0x1b12547c5f50cbd 0x2a4e24b8a91934a 0x1a54ac4c90921 0x299a54bc68f0d1a) (w 0x132c5324a998d42 0x2a764b6870e9537 0x1b2437cc7cb0df1 0x2a861de849a953f))))))) (q (q (q (q (q (q (w 0x8842c9844314e1 0x10143128a4f0bce 0x13dc53e8957090a 0x1a34347873b075e) (w 0x249c40d887d0316 0x3ac18e885f000e 0x18402b805d01ce 0x13241d0801f00aa)) (q (w 0x41416784b90986 0x1db45338a7f0216 0x1a8436186f30e1e 0x2a843bc877b0d56) (w 0xbbc46688fb030a 0x7440d281e103ca 0x244c457894f0a4e 0x12ec0b24593819e))) (q (q (w 0x122c092818b0c16 0xc8c210801710be 0x206c1c183cb076a 0x18402e81f1124e) (w 0x1cbc4bd810b10fa 0x1aac35087790d8a 0x10ec24b876d0ede 0x24d4286850b0742)) (q (w 0xb7416d88cd0366 0xe6c0c281e105be 0x1440d2860f077a 0x6ac067894f0a4a) (w 0x17c17488e50b26 0x12ee17788fa824b 0x1b6432d4125824a 0x17d424d844b0f02)))) (q (q (q (w 0x29f45418a7909d2 0x1d6c1d7840f0366 0x1a4c34786950e76 0x16c07380070d1a) (w 0x42c082849700ae 0x1bcc387876d0f12 0x13240c280cf0d86 0x132c2734593898a)) (q (w 0x1a861af866c8c4b 0x294a36cc7171505 0x2a4408247818ade 0x67c541485f892a) (w 0xe84248497b8336 0x6cc28688ee94a7 0x5cc4b54a678356 0x1c94349835512e2))) (q (q (w 0x1d643ad87e90d2a 0x197c2ce859f081e 0x17d415782ad0cb6 0x125c1d08a671506) (w 0x131417488d1019e 0x23a444485250992 0x1aac3b6870f11e6 0x1df435187f90ef2)) (q (w 0x78445c83bd0936 0x23440678a6492d7 0x263c47b896b05d2 0x1a0c342805f077a) (w 0x293424a496b824a 0x29c6067818514cf 0x1bcc2c98a7d1289 0x1a34347873b075e))))) (q (q (q (q (w 0x3b4387897b000e 0x13241c9810501ce 0x614361810b003e 0x164e067876d092e) (w 0x11dc2378945081d 0x1ab43ad859300ca 0x1a34349868f0d2a 0x7c1c983e1000e)) (q (w 0x125c27480e701da 0x1e24082810b12f6 0x1aac361870f0eda 0x7441de849b0ef2) (w 0x132406781850d06 0x10821f0ca71098a 0x28ec0a284830242 0x1b1a2c9ca290316))) (q (q (w 0x28ee39886c78fbe 0xae418d4a7f820a 0x1ec4f980929523 0x212c4058593147e) (w 0x119c23b83cb10d2 0x235c1a784c30996 0xa0c1c084e709d2 0x22dc396878914f6)) (q (w 0x1de40f081e50d56 0x239c46f88e10936 0x7440d283bd0736 0xba40c2852500a2) (w 0x19dc341896b07c2 0x24e307805f024a 0x2a821f0c6310cd9 0x26343b745258ef2)))) (q (q (q (w 0x21823b7c3830b27 0x239c504896b8972 0xba416e83e112a6 0x26360d2860f03ca) (w 0x15bc32784c31489 0x17d432d49f38ad2 0x6cc2258a83147f 0x1cec3ad83af081e)) (q (w 0x1a8c34786950ff2 0x1324262868d0d26 0x25c424b877d09d2 0x126c52280e700b6) (w 0x211442788571092 0x42c3128a5f1096 0x27cc5048a5f020a 0x26340f081e505d2))) (q (q (w 0x149c0d283bd0736 0x189c25483cb07a6 0x61430781250126 0x1db438786c300be) (w 0x17e29286ab0f12 0x282446884b91099 0x69447a81e505d2 0x1de4355876d05de)) (q (w 0x17c1de839b0936 0x24c31384a90796 0x29ba02fc60f024a 0x197c12985a90692) (w 0xdbc33a40938cb6 0x32e065810a824b 0x13a2292c7e70d9d 0x1a3e24e868d932a)))))) (q (q (q (q (q (w 0x22e2349c78b09d1 0x17d4165469583c2 0x1aae06a8a9a8d47 0x17a367c06d0141) (w 0x1fd4379405f85ea 0x1df634185ee8eb7 0x1dc626587710971 0xc5e18c83170c15)) (q (w 0x1b3a18cc99509c5 0xa041c146cf80f6 0x196c4e385d692e3 0x26563078626931b) (w 0xe0a4f9c6fd03ed 0x1fd43ce4a0994fe 0x29ee1a7865e94df 0x29fe16685f70a01))) (q (q (w 0x155c0fd8a9f0215 0xf2c2544a9b80c2 0x2a9604480a49547 0x1fca553c5970cb5) (w 0x271c2ee4a6f94de 0x2aae3ef87f89553 0x2ab630784f30a59 0x125a557c5bb0441)) (q (w 0x1d6c3bc4ab1874a 0x127c4c384948ef3 0x2ad61d0850e9567 0x1afa55bc45d0b85) (w 0x147255cc5a30b4a 0x13cc29549c99392 0x175c3ef87c69577 0x1f0c2ee4abd8f56)))) (q (q (q (w 0x2af655e851e957f 0x13fa3cfc79f0bad 0x2aac3d549ed93da 0x1fce4c287f29557) (w 0x125a3d6c7cb0f59 0x1e9a4c2c3d314da 0x1f2c3d0475b8eb6 0x1e9e4b687d88f43)) (q (w 0xc6a3e5c61b093e 0x16542944ac1823e 0x27fe4ff84949587 0x150c48e4ac58c36) (w 0x15ec3284ac78ab2 0x2b2e328894e9593 0x14b2566c6010cd9 0x1a740034acf8c26))) (q (q (w 0x15542a789308d3b 0x2b4e04380a495a3 0x19821b3c36d06cd 0x13bc28f49bb9376) (w 0x2b5e3a683e695ab 0x1cda188c3110c15 0xbc0a447378e72 0x2b6e277852095b3)) (q (w 0x18a432a4add8782 0xa8a570c57115bf 0x22c2324ae3845e 0x2b9e05a860a95cb) (w 0x1eaa555caab0cc1 0xec428447ab8fbe 0xcb411047df8afa 0xef45614ae9866e))))) (q (q (q (q (w 0x1b7a575c65b1587 0x27ec1c046df8e72 0x1e02576c34f0c3e 0x2bbe339866f0b6a) (w 0xebc2078a390e79 0x15642aa89228e7b 0x193c300850e9473 0x8841b4866e95e3)) (q (w 0x17ec3394af38f02 0x8e40e746718ce2 0xf42339c1a3005e 0x15ac2e043d18736) (w 0xe7e1cf84f48b83 0x12321e7c39b079d 0xe641dd439d873a 0xee61cc83b88777))) (q (q (w 0x170a0f4c1a503d1 0x15a42c7448d8ad6 0x163e2b4859089eb 0x7320e7c1a3039d) (w 0x15ac2e241cd8346 0x170e2b58ab68b23 0x15da2bcc5610af1 0x6740eb45778ac2)) (q (w 0x7660ce81d883af 0x37a158c19f0561 0xe4c1d740df8346 0xf261ca83c8875f) (w 0x16a22d5c5630b55 0x159427845a98ac6 0x6f60cd81bc89e3 0x1b3a0dfc19b037d)))) (q (q (q (w 0x14dc56e45c58326 0x1b3e2b18ab88a6f 0x1a34cc699000d 0x1a5c00346918d22) (w 0x2be35b80ae800f 0x85234bc6ff0429 0x1c2c15842158e06 0xac638682b08d6f)) (q (w 0x103a37fc757081d 0x1d7420747038eb2 0x1c363af840e8e17 0x114a207c761081d) (w 0x1e1425944538ec6 0x1d5e3cd84f08967 0x13c23acc79909e1 0x1f4c2fc44f18f2e))) (q (q (w 0x17e63ea85f88ebb 0x18ba3afc7eb0c5d 0x1fb431747618fde 0x1b763fa86dc8c5f) (w 0x12ca229c7f508a5 0x1fc43ae44b38fe2 0x1b2e3c986ca8ebb 0x2ba36dc7390db5)) (q (w 0x1f9c37340af8e72 0x1a5e3f386968dcf 0x13c237fc7e70dfd 0x1fa438d44f18fce) (w 0x1a463f486908e37 0x1baa381c7e90e05 0x1f5c3a346eb8fae 0x1cfe3de873e8e73)))))))) (q (q (q (q (q (q (q (w 0x852003c7bd000d 0x1ef438542158f7a 0x1ad63c386b48e17 0x1da23a0c7870e81) (w 0x1e1c34c47478f0e 0x1c363c3870c8d33 0x1b92394c72b0e51 0x1cac36b46e58e56)) (q (w 0x1bc639586f08daf 0x1c8a358c72b0d61 0x242400b47238e56 0x106620c80168e57) (w 0x5a1ccc399002d 0x104c00b439b8736 0x1d8e45e80168827 0x5a3b4c903002d))) (q (q (w 0x23ac00b478591fe 0x1e4e48a80168f0f 0x5a3cbc919002d 0x241400b4799921a) (w 0x1ef641780168f37 0x5a3e9c8d5002d 0x542104017901e 0x1f564488420802b)) (q (w 0x1082006c00d0841 0x22943ea40118022 0x1cae452872a8843 0x1d5a1cfc1a9073d) (w 0x6843ac47578342 0x13c60d084f08eb3 0x1da23b1c8830ec5 0x22543c247699132)))) (q (q (q (w 0x1e1e44587868f0b 0x1e5a3c9c8b10f25 0x22a43cc4797916a 0x1e6e44e879a8f33) (w 0x1f4a3dec8250f79 0x201c00b47d3910e 0x1f560d98a7e802f 0x141a3ebc9fd0705)) (q (w 0x275416447e78366 0x153c48d47e98366 0xab451747eb8ab2 0xb2c0d887ed855e) (w 0xd843f447ef859e 0x5448847e993c2 0x1fc64a5800d0022 0x7843fac6170a59))) (q (q (w 0x18d41498342900f 0x15ec32b864f0be2 0x13d411f86528687 0x18744e882ca901f) (w 0x20be19187d68c3b 0x224646b83c111b5 0x236a44ac5ad0bd1 0x2362452c8e10b2e)) (q (w 0x256245ec8e10a8e 0x24da46ac9370a8e 0x246a475c9290a9a 0x24f247fc5470aa6) (w 0x193a481c5350a8e 0x27ec30f480f901e 0x24260f0852a920b 0x243630a84f30b5a))))) (q (q (q (q (w 0x7f248ac47507d5 0x11cc53a49198dfa 0x27ee4d2849693ab 0x195c329823513b1) (w 0x74c0ea8a2e93b3 0x28be318866e93fb 0x88253fc5950bad 0x103a55bc295051a)) (q (w 0x2b0255cc46d08e6 0xa0c1c14add856a 0x15842b185d695eb 0x6740cd81f695ef) (w 0x2bee262840e95f3 0x22b44a58ab71031 0x1c343db857895fb 0x28144cb84e68f6f))) (q (q (w 0x152c4994aff898a 0x13142484b018aaa 0x2c1626284e69607 0x412583c4c313f1) (w 0x13d2072c0c101ca 0x194a584c651087e 0x85438f4b0b8c6a 0x62c4264b0d8656)) (q (w 0x10fc3294b0f901a 0x4400a87869623 0x2b8432d4b13801a 0x1ec0534ae18baa) (w 0x18b426486be962b 0x198432f84e30b3a 0x443cb4b17940a 0x29a3cbc953001a)))) (q (q (q (w 0x28ba58cc07b00de 0x1a45694b1b8cf6 0x2c762b885d495a7 0xd5258fc3630721) (w 0x29a590c7290c5a 0x1ec037800d08fa 0x2c9623984ea9647 0x4221a8c3510cbd)) (q (w 0x225a074c05701d2 0x2c9e0cd81a10a02 0x2b4e58c8ad31221 0x1976123824b0cb9) (w 0x1982594c3930921 0x26e2595c2470496 0xacc16b4b2d8cf6 0x1bfc3da8576965f))) (q (q (w 0x2cce1148b318ac2 0x141a58fc681163d 0x1bfc3b24b358046 0x8a42bb4b3788f2) (w 0x2cee1b78a2e9673 0x1402543c1ab150d 0x9845194b3d8aca 0x2c7a59fc1a50ad6)) (q (w 0x6ac5974b1f8322 0x2d0e02285209683 0x92e125824515a9 0x2d1602d80cd0215) (w 0x188428087a10fc1 0x10c5a14b4789de 0x2d2636687e49687 0x542214c4291671)))))) (q (q (q (q (q (w 0x1840fc4b4b8236 0x2cd60da8b34969b 0x1026205840908f1 0x1e6096842b00f1) (w 0x2d3e53980c114c5 0x196a599c4311665 0x197a5a8c5670ac6 0x23da5a9c3490c5a)) (q (w 0x25625aac6790cf6 0x2d565aa88fd0d0e 0x255c47d868112bd 0x10c427f468196aa) (w 0x2d5e24283fe96ab 0x2d66274844b0cb5 0xe6259ec5611679 0x9245a54b5b806e))) (q (q (w 0x2d760f282e09697 0x3400a80110ed1 0x6d402d81fc96bf 0x1be43f0862296c3) (w 0x42c54f81fc96c7 0x2d6e0d18b5a96cb 0xe02589c8f51625 0x160c4dc4b678696)) (q (w 0x19e44c8433d867a 0x2da60e882e09323 0x2dae13682770e09 0x2db62d881e50a55) (w 0x2b4a19ec6790679 0x7440fc4ad38316 0x2dc65a986be96df 0xe0251dca3b0215)))) (q (q (q (w 0x133c3f849bb9376 0x1b345a24b7389a2 0x2dde31a865496eb 0x8825bcc5950cb5) (w 0x18d4296852904c2 0x195c32985830c02 0x11ec24087f096f7 0x2dfe31a865096fb)) (q (w 0x298a51dca3b0701 0x39607480e5168a 0x1e5a074c01116b5 0x26e23cbc953002a) (w 0x2a7c0844b818cee 0x56c0504a9f83f6 0xa5c147822082b7 0x15bc3358952851f))) (q (q (w 0x259c2744b838ad6 0x19cc09f4b858216 0x443cc4b8785ae 0x10123ccc947002a) (w 0xb5a1d9c4830766 0xeec20042b5856a 0x1bc1d949df93be 0xe7e2b6839e8767)) (q (w 0x17025c4c23b0ca9 0x2c445c04b8b84ca 0x139c4cb865a9623 0xa4404480a2932f) (w 0x16d41b8866c971b 0x2e461a789ba971f 0x2e4e306867d0c4d 0x2d9a22cc4590919))))) (q (q (q (q (w 0x112428e4b6784e6 0x2e5e2748b958896 0x29c043807b0f0d 0x4d40514b99814a) (w 0x29401380a29737 0x26943ed861e973b 0x14a402f852a973f 0xf3a5d1c60d1743)) (q (w 0x1f8a5d2c04f08b6 0x1af40794ba78f22 0x5fc3124ba9800e 0x110409d80829757) (w 0x2840528233005a 0x20e30a83e0805b 0x2b1209dc39d0c15 0x193a220c6550986))) (q (q (w 0x1ff43304bad8af6 0x2ec619d85dc975f 0x286a5d9c57d0be1 0x28442734a1b8782) (w 0x2ed65d384e89423 0x151c4644bb78c36 0x149c0f44bb99182 0xf82293c05104c2)) (q (w 0x269425c4bbb8cf6 0x154c23a8bb6977b 0x2efe507876c976f 0x299a5e0c96d12c1) (w 0x29d25e1c4cb02fe 0x127a53ac28708ee 0x165c3304bc581c6 0x22fc2a088c2978f)))) (q (q (q (w 0x2a5c39d83ae9793 0x167c31686be9797 0x126c330865f089e 0x23225e6c96d12f2) (w 0x130c5334bcf8aa6 0x1dc60bf877097a3 0x13a25d7ca47175d 0x13cc2854bd382f2)) (q (w 0x2f5e279850897ab 0x2e825ecc1e71559 0x1a725edc60f09e6 0x103c24f80e701da) (w 0xefc4e6845297bb 0x1472229c96d0b3a 0x127624e89a39346 0x165c55389c70ba9))) (q (q (w 0x2f7e3068a2e939b 0xfa233fc67f0cdd 0x27b424b43e98e96 0x13bc299850097c3) (w 0x1e9e3d3861e97c7 0x2f961c980cf1401 0x2f9e5f282e311a5 0x412063c0c70209)) (q (w 0x33c24b4be9830a 0x2fb64f382ca97d7 0x1cb25f7c7d90c3d 0xf2c2944bf1946a) (w 0x2fd630985b917e7 0x187c51aca350fb1 0x19aa5fcc39517ef 0x7325fdc6130b5a))))))) (q (q (q (q (q (q (w 0xce432b4bfd8476 0x18c419c865297ff 0x135c3384c018cf6 0xcdc3284c038b66) (w 0x1e92602c5890c62 0x9c08a49f393e6 0x1982013c0dd0292 0x1ff41c084e90b9e)) (q (w 0x25b452387370f12 0x2e3a603c49b0f06 0x25cc0824c098c62 0x1f4438782ca9817) (w 0x128e60584a2981b 0xe025efc67717bd 0x5e41c04c0b8502 0x304614e8208981f))) (q (q (w 0x142a609c9e50771 0xe4c5f54c158af6 0x19ac5c5866e97d7 0x2fe4487466b8c1a) (w 0x2fe62ac86209717 0x2b3a60bc46709c5 0x78e1e684f303c6 0xe0a567c6311759)) (q (w 0x15ec5bf4905920a 0x3066279850c96ff 0x17725f6cbed092d 0xcec2ed4c1b8506) (w 0x18c419f8ac8983b 0x302633c8c08983f 0x17a2610c1ab0a21 0x2e7c2484c238b6e)))) (q (q (q (w 0x2ff42844c258986 0xbd45c54bfd8a1a 0x309e3d384a09717 0x1f5a614c34506f9) (w 0x28d43104c2b830e 0x13cc0e2850c946b 0x15ec33c864e985b 0x130c32a4c2f8c62)) (q (w 0x30ce185837c9863 0x73261ac6eb03b1 0x7342854c378472 0x2e2c5f2882c9873) (w 0x49630a812497cb 0x30ee30a836f05c1 0x17a21b4c36915b9 0x195c51485b10516))) (q (q (w 0x117402583d095bb 0x14a261ec3fb080a 0x7bc1f34c3f8c26 0xada0f7c5370782) (w 0x184c29742b78c2e 0xdc0e6452f8b5a 0x142c28482370a6f 0x272c32786011883)) (q (w 0x2132621c6830af6 0x9440eb4c45867e 0x201a623c51d0a42 0x11f45724c4989e6) (w 0x312e08084e895cb 0x2dda510c1851441 0x1a725bbc2211452 0x1ef2626c0c501ae))))) (q (q (q (q (w 0x20e40068011002a 0x15042a9893c989f 0x20e1b3808298a3 0x1e62629c30f0441) (w 0x31a3ccc947001a 0x1fb416540c782da 0x1e9e3d3849e8fdb 0xb3c15780251751)) (q (w 0x17025d4c48f0596 0xf2262ac26708c6 0x25c0a84c578892 0x2014576834f0236) (w 0x1c2c0c9862f0daa 0x112421388450e1a 0x2f4c2738625160a 0x1d744b687910936))) (q (q (w 0x1f6c3ec87e30dbe 0x140cf861f0fca 0x227c44682110342 0x150c1728880800b) (w 0x4145a48620812f 0x1c2e2618ab28423 0x223602e82811475 0x227e0cd819d1699)) (q (w 0x22ba51dc4c315bd 0x3ac3d34adf8af6 0x2aee0f28aba8f4f 0x17ac44b85710a01) (w 0x20142d884851576 0xa0c1408893114e 0xd8457c889f04d6 0x66c3f287db0dfa)))) (q (q (q (w 0x2d2631086170342 0x229c44b85b11575 0x185c5a485550a9e 0x2d8c44f4b499136) (w 0x2d1c56f8896969b 0x201424285eb0ae2 0xa0c1408595114e 0x280c57c851f04d6)) (q (w 0x6743f287d90dfa 0x2d8e45581a10336 0x25c5a686231126 0xb9c41182e51102) (w 0xba445582e31112 0xb9c44488231692 0x220417488ab05c6 0x30c4248409785ca))) (q (q (w 0x7241d082210c6a 0x28cc2bd850b0a12 0x187c3ed89a5115e 0x13cc04b88a10332) (w 0x150c44d854f112e 0xb944408555114e 0x139a5a4c2e91156 0x614519865b1476)) (q (w 0x25c45081990d12 0x1f8c3c887d912f2 0x16b445985950be2 0x17440284850bd6) (w 0x9ac0cd819d03f2 0x1bf457c8283114e 0x22245b1889b0fca 0x208c5a688930c46)))))) (q (q (q (q (q (w 0x220417388ab1692 0x25e17182e905ca 0x1efa459cadf164d 0x2d642d484790e8e) (w 0x13a427384270cb6 0x22cc4534747830a 0x15c417188890506 0x2be43ed8361012e)) (q (w 0x22ac31187e50dfa 0xb944408b4905d2 0x1efe02e810a812f 0x22ce2aa828315f1) (w 0x2a12353c6a70f5d 0x184c1f04a3b8392 0x61c4024adf8b5a 0x2c9e233848509d2))) (q (q (w 0x138a5a4c31d0ca9 0x147a5a6c6550986 0x10ec1dc4aab9556 0x30c60bd810a96c7) (w 0x25ea62cc3d509c5 0x274e04b888513a6 0xb32529c4c314a5 0x13d24e8c61f13a2)) (q (w 0x195262dc4430482 0xc421e83bb0af6 0xe8424884c30292 0x2c9c1de83fe8063) (w 0x208c08a84a70936 0x22cc45387e30f22 0x10f645587e50dfa 0xa0444980731009)))) (q (q (q (w 0x1540fc81f50ab2 0x229c5e28031087a 0x67417688891166 0x6843e88629115e) (w 0x1c5c164831d0dfa 0x21140cd861f0fca 0x208c04b88850972 0x67c4b688ab13a6)) (q (w 0x1324592443d9102 0x208c178843c9167 0x218a21ec8ab13a6 0x6540c48889000a) (w 0x67c4e8400582d6 0x2f404b88850336 0x12e44228005087a 0x25c44289d31046))) (q (q (w 0x1cfc38f40059156 0x2fba0cac329075e 0x22ac5cf88ab000a 0x1c543ba84b8800b) (w 0x22ae1778004887b 0x2a924e8c46707f5 0x201445384850316 0x174135828310c6)) (q (w 0xe0c51480eb00aa 0x61442281050216 0x33c45081990972 0x1cbc38a87750d96) (w 0x25c442897b13c2 0x15ec4534199863a 0x227c1d28557112e 0x194c32781991126))))) (q (q (q (q (w 0x18a424a84970986 0x1c543e886f90eea 0x33c4bd870f0e26 0x6840cf82f51046) (w 0x1445782f31102 0x25c44288ab1112 0x25ec17a88228333 0xffa0cfc097110a)) (q (w 0x208c22c80cf1512 0x2f6c55682f503ca 0x225c02a889b1126 0x7d41de853f0aae) (w 0x1dd424d8af91496 0x1c4c38a896d0df2 0x674141819f0e1e 0x229c04b88850336))) (q (q (w 0x25c1798880812f 0x19dc34186851112 0x160028199115e 0x139a04bc34f06fd) (w 0x112424d4199830a 0x67630b8aba8337 0x2f5a0cfc2b91581 0x6141c141a18742)) (q (w 0x208e4f38494900b 0x20b2422c0370771 0xe5c3ac482d9716 0x1d5e1cb87568eb3) (w 0x10a2278c39709e1 0x2fac41644298ba2 0x220633d8c0490c7 0x2b6a442c67915bd)))) (q (q (q (w 0xa7c58f48898a6a 0x225e3078ba09127 0x307a33fc60d0cfd 0x14d45a3489b8cf2) (w 0x22863188b10913f 0x20b2453c17516cd 0x15843db48ab97ce 0x22be0bc8b908f6f)) (q (w 0x2e62446c1811119 0x85c154497b8316 0x106c26f42a7854e 0x19dc45042a989ba) (w 0x114e235845289bb 0x137e200803513bd 0x22862a1854f1255 0x274e46580751031))) (q (q (w 0x1646268afb0921 0xf941f3847108d2 0x13242074aa5800a 0x13bc5204abb898a) (w 0x3a600a80e89483 0x522563cac71791 0x2b7e32b8adb98b6 0x7e257cc1bb0599)) (q (w 0x2f2a57dc1d500ae 0xa642f84b11800a 0x279c1674b1f8b06 0x1944261831d092a) (w 0x16bc44b49e78c9e 0x18cc26789d6964b 0x1e840f78502964f 0x1db43b98a030ea2))))))))) (q (q (q (q (q (q (q (q (w 0x195a0f7c4ef14ba 0x313455d4b478876 0x2d9e0028a5d092e 0x41259dc6151675) (w 0x167c382497592ea 0xabc156865b0d32 0x15d427e82cd0bea 0x24bc5af4b8b800a)) (q (w 0x2e4633d8bfe96bf 0xb325ccc2e7107d 0x153c4674ba18bee 0x186c5d384ea978b) (w 0x39c1e28a2289d7 0x288e002849f0936 0x3625d3c3c10941 0x3660028a970d72))) (q (q (w 0x6fa35cc3bf0935 0x15344914225844a 0x27d247fc8ff1262 0x16ec33a4bc98b76) (w 0x14c42b58aae9797 0x5400b4aaf8c26 0x5e40a8011001a 0x1772516c6771459)) (q (w 0x1f525f3c24504a2 0x1f6c5f5c71706c2 0x2ffe06786210fca 0x17542ee82290f6d) (w 0x98c11e8c528453 0x5940b181410286 0x98e5548660847b 0x140421785750d7d)))) (q (q (q (w 0x196a554c0050a06 0x1d241e44c058c56 0x203c2c4864e983f 0x13a421384e698a7) (w 0x24e002809298b7 0x2c5a367c0050d9d 0x143f74b17800a 0x27f600289fc8fdf)) (q (w 0x1a54bc005152d 0x143484007800a 0x1a76002869c8d23 0x1a62531c00514c5) (w 0x143824699800a 0x1c1e00287068e0b 0x1a5a380c0050e01 0x1410a4697800a))) (q (q (w 0x2dc60028b70842b 0x2daa35fc0050d7d 0x145864b6b800a 0x39600280e4961b) (w 0x2f325a7c005169d 0x145ee4bcd800a 0x2ea60028ba897bb 0x31323f6c0050fd9)) (q (w 0x11a435f4005800a 0x317655d8a66989b 0x317e2ce85a31279 0x318606d80dd1221) (w 0xd3c54781791369 0x3196178883e98c7 0x53c0a880410d39 0x30e068812b0186))))) (q (q (q (q (w 0x46c0a7804102a1 0x1b5c06180c5000a 0x13a462d844b081e 0x1cb436e856309ce) (w 0x5e441687350f22 0x197c3168a050cc2 0x5e41bf80cf069e 0x1eea020cc63069e)) (q (w 0x113c1e185a914c6 0x1afa061c9610936 0x13a462d8b3704fa 0x216042815081a3) (w 0x2422095c0f1093d 0x14207414f89e6 0x1ffc39b837e84fb 0x16a60bc834f0082))) (q (q (w 0x2904280842f0aed 0x17aa3ddc1b309de 0x2aaa631c23b045e 0x2aae27785970a66) (w 0x194633ca970d59 0xb3457c81b318d3 0x6f434c86e298d7 0x2a0c63581f1003a)) (q (w 0x1b4c5a5401d819e 0x7c634c8a630e0a 0x17725a5c47504c5 0x13145334c6b88ea) (w 0x1f44330875e98db 0x183c4a1475f92f2 0x12042f34c6f8c1a 0x1a742074c718b02)))) (q (q (q (w 0x2ac022844918e7 0x127c27180230752 0x1e4424a84910936 0x1fe43fe89a5144a) (w 0x133c6274c758fee 0xefc1f24c7789a2 0x11846274c7988d2 0x19ec5dd8a2f096a)) (q (w 0xcd45968993087e 0x2cb62fb851e9327 0x264e1af86151325 0x31ee2618655107d) (w 0x134a5a3c439168d 0x31f632886570c66 0x52263fc1b30599 0x772640c241047e))) (q (q (w 0x1a444de41dd834a 0x320e0758974937b 0x2ac06c4c8582e2 0x321e1d18c7281b3) (w 0x2b2e2b4856f1595 0x253a644c1e10a61 0x142a645c4c30cae 0x15a420b8509108a)) (q (w 0x185c0a748458ada 0x322e2b48c8a991b 0x24ba025c04b079d 0x7dc0d581b30a22) (w 0x14ac29481d107de 0xfbe2b685690ad6 0x14a2484c6171211 0x15b42b5852b00a2)))))) (q (q (q (q (q (w 0x29cc39c83c8991f 0x324e0678ac49923 0x7f41f581ab1569 0x1f943f186fd0ea6) (w 0xfae2b6856917f2 0x2b2a5fcc687129d 0x1a144a7438b8716 0x325636681068d0b)) (q (w 0xb3a34fc69f0f99 0xe341c54c978366 0xe364f985008717 0xb2a0f7c3a503dd) (w 0x9416749f3947e 0x15ac44b4a3f8e7a 0xef45fb4c998ada 0x307e34e8c1e9937))) (q (q (w 0x32761de80e3184d 0x11062b4856f0881 0x327e2b4856f0c9d 0x24ba650c4c3129e) (w 0x7f40d581b30a16 0x1422651c56d0ad2 0x86c652c50b0a6e 0x24bc653c56d0ad2)) (q (w 0x32ae3098bba9953 0x326664c8c9b1295 0x32b61c0817910ed 0x14a2657c679129d) (w 0x15b42b58cb18c2e 0xc745654c999932 0x15b42b589089597 0x15ac30b8c889213)))) (q (q (q (w 0x294c32a4c898ada 0x15a4103850a9967 0x177c4a342078ada 0x32d613584670bca) (w 0x2aa44ffc4c513fd 0x5242cc859b017a 0x27404d899f09fa 0x1d42028467196a)) (q (w 0x87c10d8947054a 0xd8413589070abe 0x187c3f0833b0fb6 0x24ec27785350716) (w 0xe9449083a11932 0xef4367851c8137 0x254c1fd8187160a 0xa7433c85e5102a))) (q (q (w 0x241c2b486570136 0x1f8c3c887d91406 0x14d41c588f50c3e 0xe8464c893b09de) (w 0x26e1d289210752 0x2760c282f11071 0x1f9439b826b0702 0xa761c588f50c3e)) (q (w 0x3b4002809b092d 0x130c55d88390956 0x2e5c27382f1093e 0xc7c1bb8859129e) (w 0x157c18e83230642 0x1f6c4d28619120e 0x1e443ec8a0312da 0xe2c47a861f0fc6))))) (q (q (q (q (w 0x326449d84ef0a6a 0x26e103892f053a 0x1cdc04d809d0705 0x23d4135861f0fca) (w 0xddc274409b8716 0x26c17288de813b 0x8ac11685008137 0x26c179894a840f)) (q (w 0xa76341894e8137 0xa9615682af13f9 0xe2c10d829d0545 0x26c3088627043e) (w 0x179c2618c168a3b 0x253c3c48683193e 0x1294490896112da 0x326449d85690ad6))) (q (q (w 0x23d40c28a1a8bcb 0x326449d85450716 0x179441c892100c2 0xa7614e85e68bcb) (w 0x15a42b585e508ce 0x26c151851d118e 0x14761c5821f0436 0x15ac28e84850539)) (q (w 0x86c15182a10ad2 0xa7604d821f0716 0x58228ec69d0e91 0xcfc46f45e5826a) (w 0x2aec0c580050062 0x12441e38859017a 0x126c4b18bab1402 0x241c2af856f0742)))) (q (q (q (w 0xa8424285e70d12 0x15a410f821b0546 0x1f6c4d286590ad6 0x1f8c3c887d912da) (w 0x1f9439b8a2b10ee 0x24ec46385430c46 0xa744a5809b1932 0x1a26135838b11ea)) (q (w 0xffc1fd80730955 0x86c15182a1090a 0xe2c14e809b043e 0x1f644b68aa10d12) (w 0x26c46385430c46 0xa744a58c991276 0x267e1d28a408d13 0x7f250dc1b3125d))) (q (q (w 0x2f043ec4c178362 0x150c34489210c46 0x326449d829d1296 0xb8214ec09b118e) (w 0x2f061a2868981c6 0xb9c46f8ca71435 0xdbc6564a1b918e 0xe2c47a826b068a)) (q (w 0x107407a84da993f 0x32bc3364cad883e 0x188c3f28737193e 0x86c151856b0ade) (w 0x231c2a1838b043e 0x185464c893b0136 0x18a64fc29d12a6 0x7bc4974c6798ce))))))) (q (q (q (q (q (q (w 0x151433e8ca1108a 0x121464c893b1242 0x327c4a5867d0bce 0xa84151829d12a6) (w 0x15ac10d809b118e 0x26e1c58569043e 0xe020f7c36f09b5 0xaac164421f830a)) (q (w 0xe2e4fe81f6853b 0x80e024820303d1 0x2b52422c59b0d7d 0x28523adca490eb6) (w 0x251c5658185019e 0x15a42b5809b0bd2 0x2e0c0f7866c9597 0xbbc56588f483df))) (q (q (w 0xbd441c82e911be 0xbcc65482f3118e 0xc6424d4acb85d2 0x1a1456543198782) (w 0x2e0e1d68a228d0b 0xeb44fe4c99892e 0x39c18f832113de 0x28543ad84ef0366)) (q (w 0xa0c29f892f12ea 0x237c4638ca7019e 0x241c2af82e905e6 0x15ac44b893b0b2e) (w 0x254c34189470ada 0x1a1447a81850cee 0x1a1656582f51072 0x265c3ca85f50db1)))) (q (q (q (w 0x1a643774acb89ce 0x1a16342894e993f 0x138a650c1ab059d 0x15cc35f4ca988ea) (w 0x289c5534cb58aea 0x1a8265bc3c1144f 0x1a862b5856f0c2a 0x15a44a3856b0bd1)) (q (w 0x21c3954cb98136 0x168c32d40a98152 0x23d45fc8cb89977 0x9dc0fe4bf9928e) (w 0x2a434e4cb9835e 0x15402d8057014a 0x7ea054c09b120e 0x3040834cbd8a36))) (q (q (w 0xeb42814cbf81ce 0xf1c4444cc1836a 0x2ed430f4cc383aa 0x15a42b585eb08ce) (w 0x251c5fc81850136 0x2ed641c86851296 0x309a5fcc4c30c9d 0x2a407681fb008e)) (q (w 0x157c539840f14c6 0x3316342894b120e 0x103c66280a9197d 0x1bf436689070abe) (w 0x1a144a586230fca 0x40e08181fc8153 0x2ae265fc59d0bb9 0xd241a684eb0e0e))))) (q (q (q (q (w 0x2c1418e822d1916 0x6143eb868b0702 0x171c483855f06e6 0x1e443f287370cb2) (w 0x155441c86230fc6 0x13ae342894b176a 0x15a42b785c91699 0x13f40814c8b976a)) (q (w 0x17742708491092a 0x26943f286fd1916 0xcec3f187910fb6 0x2ed42aa86230fc2) (w 0x216419c86851296 0x13ac47a883902fa 0x1254066873c8207 0x172432d862b0922))) (q (q (w 0x138c23a847308da 0x20e45da89070abe 0xce408186550986 0x15a42b7817d10b2) (w 0x1f644bc87db134a 0x20e431187e30f22 0x1a144a58bb50aaa 0x7ea081c4eb11ea)) (q (w 0xce432a45c9849a 0x1894645c4c310b2 0x40c2b4856f09ce 0x155431187e30f22) (w 0x1a144a5894f176a 0x2d32081c4eb11ea 0x1f8c3c885690ade 0x2ed446385550c46)))) (q (q (q (w 0x216419c86851296 0x13a447a883902fa 0x155431187e30f22 0x1a144a58bb5118e) (w 0x231c08182830ba2 0x127a081c94f176a 0x1a144a5844101fa 0x23d40be88590672)) (q (w 0x1f644b6894f030a 0x1106342894b0c46 0x21dc0c58b190151 0x1894539885901ca) (w 0x157c2208b05168a 0x1f94366809b120e 0x175c2ce87e30f22 0x11d4490847308ce))) (q (q (w 0xcec2ef8477102a 0x155441c86230fc2 0x2a65da86851296 0x196c315862d0d7d) (w 0x157c239846d0b9e 0x5f464540e5920e 0x15bc07284e909c6 0x1e443ec89790ad2)) (q (w 0x155441c86230fc6 0x9c44a786851296 0x2a414188f504f6 0x2a64638103176a) (w 0x139c1c184c31691 0x1cdc2b4856f030a 0x188c3f187910fca 0x252c46385551072)))))) (q (q (q (q (q (w 0x1a82072cbb50d0a 0x39447a81038cf6 0x2b12072c0a912a6 0x253a220c7cb01fa) (w 0x40c4a740e581ca 0x2a6054895309d7 0x173e07380ed0d39 0x39414180a911e9)) (q (w 0x3222054cbb5118e 0x2a9c24d893b077a 0x25b40548bb50c56 0x242449d40e592f2) (w 0x2ed4342894b0a76 0xc7432b46a18152 0x2a25a6c4c31693 0x2ae42744c899212))) (q (q (w 0x23d437881851917 0x3b412682eb03ae 0x165c2f9849f0a3e 0x394644893b154e) (w 0x2a40f589070abe 0x1f644bc8a0312da 0x1a8431187e30f22 0x1a144a58bb51072)) (q (w 0xff41d08a0081cb 0x3b453183bd019a 0x12ac539849b01ce 0x241c2af84c5093e) (w 0x25b441c86851296 0x119c2738c5b0fb2 0x11dc40a807508da 0x13a423a89210152)))) (q (q (q (w 0x188c3f18791030a 0x1a144a58bb51072 0x18545dd88f50153 0xd142b580e512a6) (w 0x254a072c94f0d42 0x2a447a8bc70206 0x3944a78c891276 0x252c31187d912f2)) (q (w 0x2a63508bb50d0a 0x10742b5856f03dd 0x3964a98615083e 0x40e2b685690a1d) (w 0x75e1a683490e09 0x7ec02a8ae70229 0x15b42b782e103a2 0x7be15d82830152))) (q (q (w 0x40c1918c97125d 0x374019803510b2 0x14c2019c0a9017a 0x6b43f746a18c2e) (w 0x113c2074839859e 0x2ed661f893a95cf 0x20525ddc2e70151 0x119c24284e9030e)) (q (w 0x15a42b585eb1913 0x188c3f187910136 0x325e4a386851296 0x25841de8cb11275) (w 0x25b42b6856b0936 0x9b462d8c4c9963 0x5e45e98a0504ee 0x241c2af834f1456))))) (q (q (q (q (w 0x32c44904c4d96a6 0x252c31187d9192e 0x2fe42714c978d0a 0x21c3958b1908ce) (w 0x61c42c8815023a 0x26c2b4856f02fe 0x139c5a687d697f3 0x188c3f187910ad2)) (q (w 0x5925a6c6851296 0x2c5a5fcc16717f2 0x167c1908bcd08e6 0x157c3308a0506fa) (w 0x2c5258bc979120e 0x474243872b00da 0x216440a8bf9010e 0x105c5a6817f030e))) (q (q (w 0x1e44054809b083a 0x1a144a586230fc6 0xd144a7816502ce 0x171c141868b162e) (w 0x1cdc20f841d09b2 0x237c3f187910fca 0x188c3ec83731776 0x231c4a986851296)) (q (w 0x596253811480db 0x2a407a806d192d 0x9b422580d080db 0x31343308a050506) (w 0xd3c515817917a6 0x3465a989070abe 0x216440a8281105d 0x252c0b58189031e)))) (q (q (q (w 0x1b40c7c0a90d0a 0x1cdc46380d110ee 0x1e443ec89790fca 0x252c4a986230fc6) (w 0x1b65dd88df0d0a 0x165c55385f30a3d 0x105e17880a881a3 0xbb4054406d80da)) (q (w 0x1b6036844b91ea 0x1cac02a80330229 0xfbc6478ca303de 0x15bc30a8675195a) (w 0x2a417388df0ad6 0x2a2408140338506 0x2a410d80bd01be 0x35c06289fc81bf))) (q (q (w 0xb241668321063e 0x30ec50d82ab03ee 0x19d465689070abe 0x237c2b5856f0c2a) (w 0x74446380a905ce 0x40e653892f14fa 0x63c019893b0506 0x1f9437e8717118e)) (q (w 0x2a417388df0c46 0x19d426d86851296 0x107c2b5856f0c2a 0x7be0368345083a) (w 0x1a144a5817f105d 0xfac02a81648437 0x1a144a580a901be 0x28d206fc921118e)))))))) (q (q (q (q (q (q (q (w 0x6cc3f481fd07b2 0x2edc1bb80df125e 0x21640f7892108ea 0x1bf465682830436) (w 0x188c3ed89a50fca 0x237c47a88c7031e 0xd1433a84db05ce 0x107c2b5856f0c2a)) (q (w 0x252c03680a9083a 0x32bc4a340df8d0a 0x196407280df02cb 0x2a605482f100da) (w 0x5e41c0828302c9 0x40c49d40df90ee 0x1f9438b86fd0066 0xa0c0c7836f0c46))) (q (q (w 0x237c4638679128e 0x252c036865901ca 0x25845da40338d0a 0x126c1de80331242) (w 0x25b45dd856d0ad6 0x1b447a86230fb2 0x37c4a786851296 0x231c31187e50e6e)) (q (w 0x196407286851296 0x105c05488f500da 0x2aea019c06d09d6 0xaac5b4406d88da) (w 0x1c5c37e82c903ee 0x37e23383fc8153 0x3222072c1871815 0x17ac30f87e30f22)))) (q (q (q (w 0x1564081c9471242 0x15a42b588c70aaa 0x1a144a580330136 0x14ec2a0810282cb) (w 0x15a42b589091276 0x1a144a580330136 0x1772019c44b02ca 0x1d1462b83c9089e)) (q (w 0x126c07380ed0d22 0x3b4083409b893e 0xe5404d410380ae 0x11406c409b8936) (w 0x25b43e5849b01b3 0x41e41686210fb2 0x59600d81b503f9 0x63e0b880eb0421))) (q (q (w 0x12820f7c51d18ad 0x86e2e7869d078e 0xebc3a081d70cc1 0xc24181837c87d7) (w 0x2d5424843038562 0x1adc3e843ef8752 0x16aa109c5670426 0x7b456a8889089e)) (q (w 0x1ee43e08b39113e 0x2d4c382424b8496 0x227c0f68ad50ac6 0x1a643dc824b1672) (w 0x330c13682770436 0x7dc0d786ce83db 0x39c24f41af95aa 0x25e4501896d03da))))) (q (q (q (q (w 0x125421683930fb2 0x1f6c4d28497075a 0x84c51141ed8c42 0x100220bc96d000e) (w 0x13bc3a3441d8956 0x82c10383570be6 0x87c3eb83010656 0x315c24d441f830a)) (q (w 0x7b4243c4e90897 0x25b41b08737083e 0x1f8c3c887d912f2 0x125426583a5031e) (w 0x1f94366810b00ba 0x1a4439285cf0e92 0xe4c07386990e42 0xeb40c2821101da))) (q (q (w 0x18843ed89a5092e 0x26c4b18aba83db 0x173c0f6828315ee 0x1f644b681850422) (w 0xe4c24a87e10676 0x269424b83ad074a 0xafc04dc6210fb6 0x103c4b1848683db)) (q (w 0x84407685cf0e92 0x7b44628185098a 0xe4c21683a5075a 0x1f6c4d28495092e) (w 0x1f8c3c887d912da 0xdbc44241ed8c42 0x84e2b282128423 0x29ca20fc33f1681)))) (q (q (q (w 0x316c2738449098a 0x84c243c4e90936 0x3b4275ca63000e 0x25b424f818512da) (w 0x18843f187910fb2 0x140c20f89128a3b 0x14741c98397109e 0x18843ed8361057e)) (q (w 0x30406680c9017a 0xb8c47d41ed83da 0x14764ff8620883f 0x1f422afc3351889) (w 0x123c2578503150e 0x2f43ed83610fb2 0x15ae171884c8ad3 0x1e442af856909cd))) (q (q (w 0x3f420f86210fc6 0xfbc20b851d0192 0x7b415f84ef1982 0x1f6c1b089a50fb2) (w 0x1f2c07680e70c42 0x195458e88f68a3b 0xb8c47e86311322 0x2cac2e445698abe)) (q (w 0x13a431683550202 0x15a42b6c65b0cc2 0x7b426585698986 0x1e444bc87e50dfa) (w 0x3ac3f0833b0fc6 0x11243488725092a 0xe941d68c1f089e 0x3b43ed89a5092e)))))) (q (q (q (q (q (w 0x126c28e87cb01ce 0x107c31087d912da 0x9140ec456f83da 0x15a22d5c1f903fa) (w 0x1bf455d8449089e 0x1f8c3c889790fca 0x25b424d87e10676 0x1f2c07586210fb2)) (q (w 0x297462b84e48ad3 0x1f6c4d281ed0ad2 0x25b424d87e30f22 0x173c3a480fd0192) (w 0x1f6400382130e4a 0x39c0668691057e 0x1f2c076851d0ade 0x107e0f6841f0c42))) (q (q (w 0x7e228ec5cf1575 0xb8c4744569808e 0x147220fc1ed083e 0x15be24a8497075a) (w 0x7b42e4c2e31171 0x1a44bd41ed883e 0x2c8433040698f0e 0x30ec47e8abb0cb6)) (q (w 0x7e40e881d30a36 0xf14588801f004a 0x25e43f286fd0782 0xe5407680e701c6) (w 0x10b43ec896d0936 0x1f6c4d28495092e 0x3ac43588f30c42 0x834158441f8f96)))) (q (q (q (w 0x12bc2d587d1037e 0xefc5ee86e90dc6 0x1a4434c875700c2 0x3b407385cf1622) (w 0x10b44b6849b072a 0x7e40e8852c8563 0x13cc158801f004a 0x126c1de88f10c2e)) (q (w 0x1a1647988ef12da 0x125c34282b3083d 0x1f2c3ed89a5092a 0x18843ec87e50dfa) (w 0x18a432d441f857e 0x2d12395c6550d0b 0xf045888747830a 0x84c15847c1872a))) (q (q (w 0xe5407680e7000e 0x1d1c109c96d0936 0x25b424d82bf0f82 0x107c21680ed01ce) (w 0x1bf43668495092e 0x1f643ed89a50fca 0x1392158c7cb0c42 0x1244588841f884a)) (q (w 0x7ec10581d88e8f 0x6fe2d58225037e 0xac406680fd09d5 0x1f8c3c881ed057e) (w 0xe543e580ed01ce 0x18843ec896d0936 0x84c1e08b10844b 0x126c1ca80ed01ce))))) (q (q (q (q (w 0x892109c42d12da 0x18bc3e8422585c6 0x1ba437181be8563 0x2512275c6910d32) (w 0xf6458847c19126 0x6140854815803e 0x126c07380ed102a 0x1b3445d81ed0f96)) (q (w 0x10b43ec896d0fca 0x1f6c4d28495092e 0x42a0f6c2250c42 0x7b42e4482f803e) (w 0x298c24341ed844a 0x231445d80ed01fa 0x1f8c3c887d912da 0x7b406080cd0c42))) (q (q (w 0x1f644b6849f044a 0x27f453e41ed8c42 0xca410a871e844b 0x172628d85aa842b) (w 0x17622b6c0eb0ad9 0xe442b888e104d6 0x239c33d8b91110a 0x6341ae83390ada)) (q (w 0x236c62b844f11a2 0x2aec392809b074a 0x1a441098a230e92 0x25e43f286fd0b9e) (w 0x1f8419d87e30f22 0x126c1ca80ed01ce 0x21a446e87d912da 0x130c24b87cb01d6)))) (q (q (q (w 0x212c47284c9098a 0x1f6c4d284950996 0x1bc42e4409b8c42 0x7e41ca840f0452) (w 0x84c2278ae08427 0xe44473868711c2 0x9ac1ae83391306 0x61427081fd11a2)) (q (w 0x2d141d6802502d6 0x2394425809b00b6 0x130c26284c90996 0x1bf43668495092e) (w 0x25e43ed89a50fca 0x25b424d87e10676 0x237407686210fb2 0x26e3e580eb10d2))) (q (q (w 0x103c109c44909d1 0x33446e80fd0b9e 0x1e4424d83950136 0x18843ec896d0fc6) (w 0xea454a456d8f96 0x1f6c4d28b050ada 0x1e443e5809b01fa 0x1d1a2b6c6210fc6)) (q (w 0x6fc1e083c51576 0x1a6437486e30ada 0x3f407f85cf0d22 0x1bf446e809b019a) (w 0x1e443ed89a50fca 0x1f2c07680e70fc6 0x1f644b6849b072a 0x312c2d5409b8c42))))))) (q (q (q (q (q (q (w 0x2aec3748a230892 0x6cc2e786910ac2 0x1f9437e83ad17fe 0x3b407387e30f22) (w 0x25b424d83950f96 0x132426284970fb2 0x1f6c4d280cf092a 0x1f044a8456d8c42)) (q (w 0x2d4440985d50672 0x23cc4a6885710ea 0x1f644bc85610ac6 0x103a2b0c7e10676) (w 0x39c2e78b11077e 0x8522e4c39501da 0x7f41568227048a 0x9454182cf03f2))) (q (q (w 0x13840c185610b92 0x15b440a810b030a 0x125424b84c50992 0xe5404d84b9019e) (w 0x126c07380ed01d6 0x1c5c37e86cd0f96 0x25b43ed89a50fca 0x26e0f686210fb2)) (q (w 0x85619081b7059d 0x197c33084af15cd 0x2a3a2b0c69903ae 0x614243456d86ee) (w 0x187410583288bb3 0x19842fa862d06aa 0x1754464461d8cb6 0x233c5c888850ae2)))) (q (q (q (w 0x176445c835d0c3a 0x1c844618c57089e 0x288c3a48abb0e4a 0x173c348869914c6) (w 0x1e444bc83ad074a 0x130c3f0833b0fc6 0x21242628497085a 0x1f644b6849b0972)) (q (w 0x1f6c4d28495119a 0x219c07680e70c42 0x22dc06787cb01d6 0x26c0f688bb118a) (w 0x187639483548bb3 0x2a3c2278253081e 0xc744c188cf0cb6 0xb3c45c85f5055a))) (q (q (w 0x42c01281851506 0x3ac2ec88150b92 0x126c46680e701da 0x130c21684c50f96) (w 0x23140678495092e 0x25e404d88b71176 0x1b3438b89a512da 0x18843f287db0fb2)) (q (w 0x32e40eb409b83da 0xc0c141824a83db 0x1f4405686990d3a 0xdf2129ca0309de) (w 0x83c105824d0656 0x18c14081f703b2 0x1bc435884f90b56 0x1d143a487d10e36))))) (q (q (q (q (w 0x94c60f83c9015a 0x6fa129c045105a 0x1bfc53986e10dd6 0x1b8437881be8607) (w 0xc0a0dfc4f10eae 0x2b40df87d1095e 0xb9c46840ad89d6 0xe9c1df8c72837f)) (q (w 0xf261418af68607 0xfea2b0c69d0ac1 0x31ec4eb868b0bc6 0x132c40f833f0986) (w 0x146c0d745c9907e 0x113c3868c9116d6 0x2d4c2e486290cb6 0xef441686190cb2))) (q (q (w 0x17664158831098a 0x15c414189d10bbd 0x18c44c88c7b1076 0x20c419f85d91082) (w 0x12ac41f881f1056 0x1bf404d86191052 0xcec4bc8a030fca 0x1141de84c30fc2)) (q (w 0x18843ec896d0936 0x19822ecc4cb0f96 0x112422784e906f2 0xde65a9826d0d7e) (w 0x1b861e281d30d7d 0x18a1bcc27706f1 0x1b8435882071856 0x13bc1e281af1576)))) (q (q (q (w 0xd843f286fd105a 0x18843ec8a030fb6 0x181c17041af898a 0x198429683450dc7) (w 0x324446d844f0c2e 0x32e40fd81d10dc2 0x1141de842d01c6 0x25e45a9896d0936)) (q (w 0x23845ab880a8e37 0x113c2748c1b030e 0x1540d78c910892 0x29b45a983790e36) (w 0x1bf441682e711a2 0x1f8c3c889790fca 0x10b41d087e10676 0x25b424d8045077a))) (q (q (w 0x13143e586210fb2 0x6be1d283ad09ee 0x94c31783071865 0x1f42129c82d0e1a) (w 0x1cc5ab462f860e 0xa04141880b11c2 0x844470471b877a 0x236c5e98c1b10d2)) (q (w 0x94c4b18449089e 0x1c6c47388e512da 0x6bc17388d114da 0x13dc1d683a50bb2) (w 0x1f9437e87370136 0x1f8419d87e30f22 0x25b424d842d0742 0x13143e586210fb2)))))) (q (q (q (w 0xc07941af8996 0x94e55d873d0d82 0x1724314865b089e 0x10b41d0882d1062) (w 0x19642628045077a 0xefc1ec80ac8b93 0x10b44b68961074e 0x28ac2e440ad808a)) (q (w 0x1314216882d06f2 0xde641586190956 0xff464880551979 0x177c2eb84670892) (w 0x31ec41d85710506 0xde442086311136 0x207c415833f1062 0x20a441984ab107e))) (q (w 0x1e444bc87370c32 0xe843f0833b0fc6 0x131402283bd085a 0x25b424d80ad0996) (w 0x18843ec87e50dfa 0x1bcc82d0f96 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1842008535035191302),(3,1805979735667294212),(6,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,981897982155816976),(14,3434412772862595250817342449118050543902728198),(19,544758906216522944908151144581),(22,66800826099900788803485832),(24,6896645738468202290431507240820884),(25,235),(32,14093884465204928356383),(37,113263121064073),(47,136904701436071),(52,34564005130160320369675027064963498048),(54,15053052129185245044802),(60,386605299826227137133964494015745254096900),(65,77380661434355422365843618),(66,47525377293041114583293504812870664198),(73,7748194942241286634894015966224428),(75,11806488200064943783967),(77,92367097757721),(78,1585311053662117949),(84,71949455215083623415715913666717360164),(86,37728311668190319675251913723602069981192232706071),(87,15975105562108967944211),(93,7748447747163028619411),(97,846784840889655301071182118916),(99,10330415389101976133654),(101,10330415389651463372805),(104,115465624213973144286584870),(108,175807434773135138068101242884),(111,7969898772232433369169),(114,1441187619047546897),(116,8634058124478226407589),(129,1261030437329993735),(131,36573843200312439518437380),(146,1148555359906676895),(149,22951485447),(157,9224480046622554079378),(167,1108016365720871081),(173,515031419242265535929763594376),(177,67101249760377172994998414),(178,89464348029139843910115333),(199,4464580475935166504980),(202,16616891588725547927190913084222046212),(204,193520221036569),(205,22951895119),(206,130857387729071),(207,9224227824150619873437),(208,129757876101189),(215,31904879643264924308982088809534881833),(222,10773348923201055662084),(223,105563384447028),(230,810742502202318980),(231,1026915284316102788),(235,14905541226988472623148),(236,1324114368627269638),(238,8634116660276118233255),(241,9408879935013365555335),(244,1035923583082487942),(246,67132017694849742826171789060352581640),(247,252564251418715710793019604996),(248,214020291209609472131673714381322180278170208276889604),(257,1035925232752582793),(259,13134550210374361653293),(264,1148557009375518879),(265,193519348670496),(266,11363649248705133256724),(269,123625283092449297627758596),(271,1441187619047604249),(274,27039040427022260400586103174857123343236390338564),(276,61146779990769587196180854342714753090),(286,318541185977412686956187226029941211709588),(293,555400308323666172760917676041713052164137),(297,9683563511177154256014315248616901086578802352134),(305,38387564232378273640202288),(318,262470492037476332792856092678),(327,8892384591956164354210),(334,1387207095547764772),(338,2150190453584401461496005454520324),(339,1080969475564830864),(340,17047478430),(344,124836496411929454764834866),(346,846779546430898324),(347,1126026915603955899),(381,84116934918184),(385,2150158270166432550494117516427270),(392,9076816013242291151026),(395,1108009767241474203),(396,56631023501385),(407,8633927506343123763357),(413,3481969),(414,1148557009375109293),(417,42540427911503349861769561325069213852),(424,1720444884831658015),(428,9408893426020367302818),(432,3416421),(435,1148546560659128482),(436,77078245219249011094184093),(444,261362115581634690107398570425441772183576),(453,3300654586388159899674493626128887334977028100),(454,267426484283635801780595769380),(460,887298196832829572),(461,896305396087570564),(462,14631461010),(463,15436906723),(471,11953940561512800755716),(473,972890232943943813),(476,112163609419908),(477,125358017388676),(484,13577312603838974795817),(487,113263121064070),(488,126457663250566),(496,9445881522749001547966),(500,15200585535083281694728),(501,519972560380954587627480715107343937142788),(503,13135613061535890161741),(516,12396716470724299653136),(519,15053020595190753755202),(521,923326993851793540),(523,562163585951735065770319335086104370003972),(524,932334193106534532),(526,9150490392949844803720),(527,1585317651537240096),(528,119860593524899),(532,200118431785009),(542,20737073181),(544,544992735690760217),(549,12619041175976385511430),(553,1860056472676327497),(556,1144046262788169902),(559,1139536614974398660),(579,14611406761470401724448),(582,1144046262788145326),(588,27807802878564067291856908),(590,4058752127208773959702),(593,315269567779880980),(601,1878068120997552154),(604,22817447965),(605,16913473600),(608,9408830389920510238877),(622,1148557009912176828),(623,8412688185645274931336),(629,402911604467389732176505413671124702642180),(632,213861857525859),(634,1080994217999302828),(654,32039965665502439602839556),(658,3186971),(659,131404995559591),(663,1148550411634393254),(667,887308094182588581),(687,1139514621720789020),(688,4259615213975902253204383345640220377399476228),(692,89464347894028006462652423),(693,99516271820828),(694,14093884465204995448865),(695,841831266974871994550360137748),(699,1639371844329504812),(700,1639370194458083372),(711,1135039063399170220),(712,1144045712428294318),(713,2793793),(724,571992890830921759),(725,732949363142068955020605325318),(736,1080995317645164718),(737,1144046262788087982),(738,7674552683927042113669),(743,1842008533156159492),(754,470474342577095557939710771341),(764,237502699683890),(767,130857387319462),(782,15089724917309073899550),(786,23622582301),(791,1860040526267899954),(814,1720444884831576111),(821,633902378359608698477062373582),(824,1153061708313116862),(825,125355601207437),(831,9408965514402811355326),(832,141295700803648),(834,210023566270574),(836,1107989973884518423),(838,23018995744),(839,43985162993686),(840,1769950938648330244),(841,27917942816),(842,1040437078246555688),(843,1751958533056086060),(844,1823994134176776196),(845,3318039),(846,1842008532686258180),(847,24763924560),(848,1071983720075411622),(849,1387176309222187028),(850,1139536614974398628),(851,2940998),(852,11843318661460032880688),(853,4698054685),(856,3350793),(858,3318031),(859,1801471740275482642),(860,22951878729),(863,262470492037476332793191841836),(867,3449113),(869,3514649),(870,3547417),(871,314470321470415540720478142508),(872,3219739),(875,3350811),(876,1950087779065298969),(877,3547421),(878,3383583),(879,3547423),(880,17614360255191490719705165482711916583),(881,1108010315654938774),(882,3350821),(883,3186983),(885,3252519),(886,3285287),(888,3350823),(891,2892073),(892,3481897),(894,3547433),(895,14352044320389790793794),(896,1783483730447679532),(897,14499618272979467206722),(898,1819512527466643500),(899,1842030525603495980),(901,14831239188),(902,14942340130748496445506),(904,2531609),(907,3547445),(913,3350845),(916,3350847),(917,115461750888668854173556846),(923,3547457),(924,3252551),(926,2150183033198643116711202311913476),(927,3285317),(928,3318085),(934,22079373332),(935,3449161),(936,3481929),(937,3514697),(939,224307217989731),(940,222108194734179),(941,272378244514577812723161440294),(942,229256362475570),(943,1022659369090410668445915365426),(944,1837537925454839866),(945,756685010740740136),(948,1026900988382969956),(951,1535763211088166944),(952,43984827621405),(954,3514709),(956,2810153),(958,9335174030111373131952),(960,1148555905367113890),(962,900800198816596040),(963,864771401797632064),(968,3514721),(969,138548264091780),(971,1144034165945630846),(972,1080983771162443888),(973,1035908187637710950),(975,13171484235866900856880),(976,3481957),(979,8120426521),(981,3449191),(982,3481959),(987,32946918338680239438708780),(989,7383678542890939560975766636560425),(990,684627416702812184),(991,10330361346455935025169),(996,3023201),(997,8121024534),(1000,227057339220018),(1001,810728206269186100),(1002,881506399244266231986032812052),(1003,4464580475937112850464),(1006,3449209),(1007,1085493419445952713),(1011,107598382910851808959569961),(1012,126034354072493372836585513),(1013,1026930674324283433),(1014,51177427936563469212387987540404125700),(1015,51177427936563469212387987541813526534),(1016,1117012568181407864),(1017,3137877),(1018,127008761233574),(1026,1441187618913386521),(1027,127008761233577),(1031,77380587633869427754893516),(1034,247610980067397176060280905734),(1041,20737392660),(1046,548888),(1047,10330487447245501399045),(1052,6247244621162532862840330308976646),(1058,18777597050402363529304283675741339692),(1071,414348759582031892),(1073,22817562677),(1088,1148557008569901229),(1090,1148557009375518910),(1094,2398355975300804935697),(1096,1035937877538168884),(1097,9408924951217557463185),(1098,9445881516151260635312),(1099,136905171460322),(1101,9408979020804116619421),(1103,544994935452770340),(1104,1035953266741813289),(1106,8855473082259450224692),(1107,1441187618040832017),(1109,12953002051),(1111,572017630178050079),(1113,193521630421024),(1118,8855464075059792781364),(1130,9372026978707803414633),(1141,9371972920119112179817),(1151,1080989268317249641),(1153,1080990362527146085),(1154,544971293066657824),(1158,1148550411634647209),(1160,1116972980930379896),(1162,12101573076290862874632),(1164,15975348768584749056008),(1200,22952075337),(1201,22952075343),(1202,34154847944022551831978004),(1203,2892057),(1204,6383316631413488566420),(1205,1531363521752711221),(1206,3383639),(1207,2810185),(1208,11806208974137992675345),(1209,2810137),(1210,17593863946260),(1211,1153061709319864540),(1212,3383679),(1214,8707854093673433071668),(1215,1067452075250319412),(1216,13208364209916567396422),(1217,1148557007965921468),(1218,12544812889798481444884),(1219,2810197),(1220,50582233055252),(1221,2793542),(1222,38387896287285699708518448),(1223,141303955308608),(1224,1148557009375428796),(1225,9408978994412616089624),(1226,140754200355032),(1227,572024230268076064),(1228,25703350304),(1229,23018897428),(1230,4698177556),(1231,107598235332395619991330857),(1232,141295700869184),(1233,12654961887705280823366),(1234,3416405),(1235,2892117),(1236,414375150746861588),(1237,10268180520),(1238,4295295000),(1239,2891846),(1240,2892097),(1241,21542600736),(1242,19647332235247982129446932),(1243,99510097608728),(1244,1153061709319864508),(1245,4685968426419525910560),(1246,19948382936384840604368900),(1247,57429843203460139597349006),(1248,8006697660043565269044),(1249,945863872685284079609118720062),(1250,945882303675257345175426809886),(1251,3137905),(1252,13614192579538177507398),(1253,9445872508951536042172),(1254,38387896287284599928447056),(1255,9445881516151260184751),(1257,9150490359409638965264),(1258,34156139369258139397783584),(1259,9445872513898734067869),(1260,633901773306272447823716139170),(1261,10268082216),(1262,85772174950428),(1263,8412688185645274824836),(1264,3416373),(1265,10268532776),(1266,9445872508949925167261),(1267,77380587633867216986079252),(1268,1535756613347213332),(1269,306273915075067924),(1270,12581165904211053658180),(1271,3837377684774584614932),(1272,8855464059666629992472),(1273,115463779539564121110781972),(1274,130857387475110),(1275,1391648023012311072),(1276,1153060607593250925),(1277,27984953364),(1278,2150190453584585897409895756611588),(1280,8120729620),(1281,3383655),(1282,210015244476478),(1283,9445872508952140095664),(1284,19647258394216945212899348),(1285,9224371956933029240979),(1286,15237506058024618049606),(1287,3383318),(1288,6174277654),(1289,5368971286),(1290,279804976653788186213557207060),(1291,1441240395807162416),(1292,16710533144),(1294,2793769),(1295,76774132205442189797539982),(1296,86871619674145),(1297,6936846558870360396928064763772932),(1298,3449175),(1299,572024230469492806),(1300,9335106447525364908189),(1301,1441221704109391903),(1302,9408979025203304448222),(1303,9445881522749001416894),(1304,76171182126845240645615812),(1305,9335106447525834768546),(1307,107598124629397786098835497),(1308,1080973869852729385),(1309,1139536614974202029),(1310,414366904007229472),(1311,3434459056914465999022404522191074362720165908),(1312,107598235332395619655786537),(1313,129757741858885),(1314,6174588960),(1315,3514711),(1316,89464348029142593159110694),(1317,89464680070535919931039782),(1318,22884876320),(1319,1153054011731607725),(1320,11806425149670294888480),(1321,22818824389),(1322,2695465),(1323,34154847944035746575597576),(1324,1950076232515354632),(1325,193521630052369),(1326,186923755470921),(1327,98966515687445),(1328,193528072994848),(1329,1787965337157812228),(1330,6174588948),(1331,6174277652),(1332,67102393593621030745907350),(1333,10330361346455935041553),(1335,3137893),(1336,50581897388057),(1337,14610298737421724516418),(1338,34156139369258138592346129),(1339,1157562008733728868),(1340,141303955308656),(1341,1720444884831707167),(1342,89464680070542517336350758),(1343,13577880060690827116592),(1344,62870636590033324993511560),(1345,1387137825643986969),(1346,1139536614974136484),(1348,22818627604),(1349,1531349782555295764),(1350,105563585519641),(1351,210015244238899),(1352,1126004373065261210),(1353,18858147860),(1354,22817644612),(1355,1751936540138848260),(1356,27985149972),(1357,279796513545776008663348224020),(1358,2810165),(1359,257506036793998641153001570312),(1360,2801863),(1361,1040450824827363480),(1362,462838519510496423441706004650627793494037),(1363,1720444884832100455),(1364,3969686470582679748221268326546125840978395172),(1365,4685981958111746310182),(1366,1121523316177813670),(1367,631419243840446821342454792354),(1368,186923755315220),(1369,6174195732),(1370,1062975421308764229),(1371,8633945523490613641361),(1372,15053052129185043718210),(1373,1837526928325197890),(1374,279807698323500495343442067494),(1375,15200626083974682902576),(1376,75564874335441879278280861),(1377,1108012517093662791),(1378,66527433555988),(1379,1035937876733272169),(1380,9445872513900143747260),(1381,38387453470820997590679577),(1382,9445881518900173889726),(1383,9445881522748665929948),(1384,1080989263015518249),(1385,5030552625516973389041000359534712),(1386,13208364209916567396390),(1387,3837251568591855321096),(1388,66497856797758229383905413),(1389,594282856124500891624589729940),(1390,42540427911505465998566319173846450333),(1391,5192923328738667914020240177209492),(1393,8855301943827497287845),(1394,71939277553794800009076881),(1396,9335106449725394895010),(1397,115461492611737118544183367),(1398,4686017966014487330847),(1399,633902378211998707192077582498),(1400,77380587570812985120686244),(1401,5192928282312435154891671529078943),(1402,11806425149670160670752),(1403,1657386792460812336),(1404,11363649242107861958661),(1405,89464348038143194538647559),(1406,9150454357554480742416),(1407,69825095778336),(1408,1117018059497611305),(1409,22817759300),(1410,23623065632),(1411,1153060605445120093),(1412,633901773896658352168154661036),(1413,1153060607593251003),(1414,32038784983802034472189980),(1415,7084274891259944075280),(1416,247610980104290664207699984388),(1417,981897982156210240),(1420,62871559003799854209179781),(1421,9408979023552426025150),(1423,9445872508950126370961),(1425,4746623650774252489188737853563013),(1426,1121528813870399695),(1427,1153060607526084765),(1428,22817767491),(1429,210015244132399),(1430,13208364209916566986790),(1431,103366241058964),(1432,33853944744784538091667500),(1433,33853944758301934177763377),(1434,107598382910851807147368453),(1435,2271892346101135253292025345753104),(1436,1639371844329504817),(1437,1153061709319749791),(1438,1603340298196131876),(1439,1139542110049312935),(1441,13208337187768711176199),(1442,1261030437799796741),(1443,1153060606586691772),(1444,1153060608667254845),(1445,38387564232378273170440240),(1447,2150158270771006118223683948429316),(1448,25636626539),(1449,210015244263483),(1452,14094897809210108141600),(1453,108312969494662),(1454,9076838520244573429910),(1455,1026940575633997924),(1456,89464348029139843910148101),(1457,130305551278212),(1458,257506036793989633953746812936),(1459,6896281739058151410905390025973766),(1460,1107989973884387367),(1461,14905446628855839596585),(1462,1108018014988288175),(1463,10921224649951181832200),(1464,63473212927219888730776961222961381420),(1465,9335169515514481582200),(1466,1950081180787482629),(1467,626468995135826796303411855517),(1468,210022760964218),(1469,42540427923886377548694640211252445346),(1470,9150670547930928717944),(1471,9445872508951535780027),(1472,1148557009912430780),(1473,56826647010269317434192541028481966086),(1474,360305564053569544),(1475,4624854909797813294788254985568404),(1476,9335178522162772680869),(1477,34896786078918100840399093872097781838823412514820),(1478,72845455265533977341075596),(1479,77380661420849022000029855),(1480,9408979018054733668509),(1481,140204444623064),(1482,13208337187768711651407),(1483,108211847831768195333218336),(1484,16912916504),(1485,515040184581669561794747834510),(1486,7674638256168252850309),(1487,2793593),(1488,1387163114612752404),(1489,1148554810150936802),(1490,122608969900183),(1491,188023401160726),(1492,51177164272668075623400114352306708486),(1493,23622852637),(1494,9445872513900143747292),(1495,188574767890494),(1496,15680241429891131244592),(1497,9445818459157528420528),(1500,8855464068462723014696),(1502,27984830493),(1503,2793494),(1504,1107983376008601623),(1505,4362313748),(1506,9371702663459204046949),(1507,1720444884228038718),(1508,1148544911861473446),(1509,77078245480481981489201327),(1510,8376949637234183890902692103962668),(1511,8855193826645483528232),(1512,14831321108),(1513,193519415730207),(1514,129757876101284),(1515,129757876101316),(1516,1121523316177813639),(1517,136905171460325),(1518,846783026726185151528656117764),(1519,1148557009912316094),(1520,3984965149814424109076),(1521,13134590746619634556964),(1522,8120721461),(1523,13577312602188096593959),(1524,1261043631469543444),(1525,1072182108522799292965508685844),(1526,306277763567206420),(1527,3375225),(1528,2629702),(1529,9076870067985174880457),(1530,1148544913740783817),(1531,991302),(1533,9445881521099398504670),(1534,8449626707038980866180),(1536,1148557007965921437),(1537,9445881516149314142367),(1538,210015244632155),(1539,4685981939967388532768),(1540,9408979023553700946079),(1542,4501446939737518915604),(1543,1441187619047604255),(1544,8892091843135501639816),(1545,633901773564436797811642835076),(1546,1139543212245663908),(1547,89464347812967061796225029),(1548,127008962543780),(1549,111225344864159681416273961),(1550,15680241429891399680048),(1551,252563344724350999821138575364),(1552,129757741613093),(1553,9445818463005751771311),(1554,14832050244),(1555,8120746006),(1556,1441256888481579056),(1558,1040457421158686853),(1559,1148557009375502556),(1560,10330307299411780313096),(1562,1787985130246430726),(1563,810740302977540228),(1564,71335072983961363658637444),(1565,1148515772655722646),(1566,8818579613908676976836),(1567,1148548762367180998),(1568,8707894651363075195048),(1569,76473745654667421699965096),(1571,886453928013460644046087454726),(1572,127008962560169),(1575,981897982155882520),(1576,1080990362527146057),(1577,77380587633869427217891501),(1578,131957436235919),(1579,12027736547755672788998),(1580,1585317651268821061),(1581,23622950944),(1582,15053020588592878321684),(1583,1080990362929848399),(1584,9150292209824074612856),(1585,1085498366040055973),(1586,16912818200),(1587,178283313818643190094904737796),(1588,178283314408939000453610389508),(1589,13577312605488242303024),(1590,6107168788),(1591,136905774579814),(1592,9445872508952139899081),(1593,262470492037476332790507159556),(1594,14130683397553529765954),(1595,9335047910074916995096),(1596,1477237857684365380),(1597,9224434989731129565208),(1598,9445872506201078988956),(1599,11363649242107862130708),(1600,8744747577974843482260),(1601,17594266624020),(1602,35736208482324),(1603,2150158270770895451292580360273924),(1605,123323420617485105393844256),(1606,130857387729065),(1608,2150187984958800258232302042628102),(1609,544992735690924057),(1610,1950072384023330824),(1612,465562772287855141106362429554270306205702),(1613,1630329),(1614,13355901049),(1615,1328598175166021636),(1616,1387199398966370324),(1618,8707894651362471149736),(1620,193521630543945),(1621,9408979019154983493822),(1625,12544925518283012612284),(1626,2292182188181463838263381710028846),(1627,572024230469492809),(1628,89464348029149190027550728),(1629,1720444884832018511),(1631,111225861386504544165945392),(1632,13134550210374361489413)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1314216882d04a5 0xa04141847884a7 0x7c0128bd303fa 0x1bfc39e82530eca) (w 0x1726262842d105a 0x306c279897f0a11 0x258c224844f11b6 0x6fc17385c911b2)) (q (w 0x20b40d780ad06f2 0x1e443f286fd0136 0xe843f0833b0fc6 0x1f644b6849b008a) (w 0x3242056c7cb0c42 0xb8c41441af889e 0xde604d81bf85da 0x20a441f89931081))) (q (q (w 0x2b61bc80ac8bb3 0x2b441b82e711b9 0x1f6c4d28495092e 0x20aa056c09b0c42) (w 0x1a7455d437985ce 0xde417c85d88d83 0x1bfe0f3852c8bb3 0x1c6e00d802103f9)) (q (w 0x1c862b385650fa1 0x275a392c2e71081 0x18c440f883b0cf2 0x2e64141872505ce) (w 0x112422785d48e4b 0x9be13787008e8b 0x1d1e0d68321059d 0xb3c0fe8375151d)))) (q (q (q (w 0x158400f8025059a 0x158624b8747085a 0x89e0d68227059d 0x1c021a8c62d06a1) (w 0x103a3b2c2271656 0x198432f844f0c56 0x17dc10388148f83 0x6b416682cf03fa)) (q (w 0x1d943e083530e02 0x10a40fe435386a2 0x8c1d284ea8853 0xb3c116857689d7) (w 0xd4a3b2c1b30faa 0xd843f287170dfa 0x125424b842d12f2 0x1a7453187db134a))) (q (q (w 0x1f644b6849b008a 0x20b44de87cb0c42 0x1f644b6849b008a 0x16aa1a9c7cb0c42) (w 0xd4a409c3d90782 0x6cc1d682cd055e 0x269424b87e50e2e 0xca2427c6210fb6)) (q (w 0x1c642d586e1098e 0x89c38086970dd6 0x7e40fe82ad048a 0x6c400f82cd059e) (w 0x1143f287170dfa 0x1f2c3ec896d0936 0x269424a8497085a 0x26f238cc6210fb6))))) (q (q (q (q (w 0x20b431280d302de 0xde446846258156 0x1bb44b185aa90b3 0x1aee35d86bd0e06) (w 0x1c0437086eb0b55 0x53427446bd83f2 0x146c59b86610ddb 0x1bb243bc96312c2)) (q (w 0x1c0c376c7c10892 0x21dc2d586e90de2 0xd4435e827b04f2 0x2cac26486bb01e6) (w 0x1c6c0fc84911606 0x41c00d80230042 0x1f9437e882d0c4a 0x1f8c3c887db134a))) (q (q (w 0x126c022897916a2 0x2ac30d87d912da 0x1aee04d80ad0f96 0x21de4b189610e79) (w 0x222631683010cbd 0x7ec0eb82510cc1 0x1c8c1ec8b2b0652 0x2aec648870d0d7e)) (q (w 0x222426484c516a2 0xefc1f5819484a3 0x21dc4448251089e 0x6b41a982af0596) (w 0x1c5c37e882d0362 0x25b424d80450fca 0x131424b84b90f96 0x269424a884f0992)))) (q (q (q (w 0x1f644bc8b510fb6 0x1c641a941958c36 0x65416682af0ac2 0x1c5c37e882d092a) (w 0x2d443ed89a50fca 0x25b424d804512f2 0x6563e5861b0fb2 0x2d4426486ed1575)) (q (w 0x53421287c084a3 0x124427384e306a7 0x31400289bd04a2 0x2694416819501ae) (w 0x2d443f187910fb6 0x25b424d804512f2 0x1aec3e5861b0fb2 0xb8c47241958136))) (q (q (w 0x16b42798c3e87d7 0x2dac1a5837c8ac3 0x1f4415682c10e02 0xf041818759095e) (w 0x26f453186991622 0x10b441681b10366 0x319c0fe46bb808a 0x1ba45b588a71026)) (q (w 0x298c34886990e02 0x1bb6022882d137a 0x102c258808501e5 0xdec35e86b50d36) (w 0x9145b5828106ea 0x1bb400f81f903fa 0x1aec16682cf055a 0x114216882d0e8e)))))) (q (q (q (q (q (w 0xf043868758810b 0x1c3415840f3877e 0xb82158c3bf01e6 0xd7c44544b18c2a) (w 0xcc30a83e10106 0xd7c44583668d37 0x9c438046b58066 0x10c42bc427184f6)) (q (w 0x10c635a84b084f7 0x1442137c27904dd 0xc7c1c542798af6 0x319c0fc438b8642) (w 0x298c380826f048a 0x319c2d54579905a 0xd1c1a587008d77 0xf041ec84ea868f))) (q (q (w 0x1f4416187d689d7 0x7dc633851902ea 0x5420bac82d03fa 0x542126c24d049e) (w 0x9340fb8249048e 0x7da123c6df0dfa 0x92641689fd0af2 0x762127c5d50511)) (q (w 0xefc1e0840f0de2 0x125c2168b108513 0xc1c3b042c3892a 0x1c841584519895e) (w 0x13145d482c1063e 0xe8c0fe8bd309c6 0x11441683d907aa 0x2512376c96d0936)))) (q (q (q (w 0x25341e48719985e 0x2aec1e4c951125a 0x124424b84c3000a 0x1c5c37e882d0dda) (w 0x1e443ed89a50fca 0x1143f0833b0fc6 0x25b424d83bf0f96 0xac2376c6210fb2)) (q (w 0xc0c14482af041e 0xbb447942898746 0x20b414487d7906e 0x2b3c47b4289808a) (w 0x138a409c8fb11de 0xf540fd8289098a 0x1e443f286fd07b2 0x25b43e5849b0fc6))) (q (q (w 0xa2637686210fb2 0x215c4798c011299 0x1455d83d992a2 0xa2424884970986) (w 0x269425c882d0dda 0xefc3e580450fb6 0x18843ec896d0936 0x13a41bd8ba88513)) (q (w 0x11441683d517a6 0x24b438c894c86f7 0x1455d86ed92a2 0x20b4261837b092e) (w 0x12421bdc3bf008a 0xa0c1bd871998b2 0xac431782ca86f7 0x125c0798303055e))))) (q (q (q (q (w 0x13142648abb000a 0x1f5c38c80f3877e 0x1c5c416828906f6 0x26943f187910fca) (w 0x1f2c24d80450fb6 0xa2631087d912da 0xc7c1bb84f10ebd 0xb2c274873b0e7e)) (q (w 0x258c224844f075e 0x2142e48003055e 0x1c5c36f86fd0e6e 0x1143f187910fca) (w 0x18843ec896d0936 0x123c26484c50f96 0x18843f0833b0792 0x305a042c4c30512))) (q (q (w 0x1d62158cb11102a 0xc1c39087d110ee 0x1d040d687230652 0xebc16582cd0e86) (w 0xc1e4b68003055e 0x2544479835f0961 0xab40e882450d7a 0x89c16681f90556)) (q (w 0x2c4440a82b10362 0x20b42478085060e 0x1f9438b86fd01c6 0x1143ed89a50972) (w 0x18843ec896d0936 0x132426282890f96 0x89e0bc89bc810b 0x1f8c3c882b1890e)))) (q (q (q (w 0x2ac06b830794c6 0x25b424d8045105a 0xdee3e586210fb2 0x307c16281751379) (w 0xdec2b3840d0e42 0x1143f286fd105a 0x18843ec896d0936 0x5d606b87cb0156)) (q (w 0x2ac06b8a630561 0x1bb424d8045105a 0x25b43e581750506 0xa243f187910fb2) (w 0x269404284970986 0x7620bac6210fb6 0xb1408d81f7048e 0x542123c6fd055a))) (q (q (w 0x1f443b0830d0616 0x1d7a123c6df048e 0x7f40ec82c5041e 0x5340bb8c6703f6) (w 0x1c37e89bd048e 0x1a443748a630da6 0x11443ac882d0156 0x2ac34c8963089e)) (q (w 0x20b44b6849b008a 0xb1413786ba829b 0x1a443748a63055a 0x5dc12741fb905a) (w 0x834107815104f6 0x1f443b0830d0616 0x1c243dc89bd03f6 0x2ac34c875914c6))))))) (q (q (q (q (q (q (w 0x113c228814d105a 0xf6455d89630892 0x125c06b800502ea 0x20b426184c5010a) (w 0xcec3f286df0dfa 0x1f6c4d284b90fc2 0x1f644b6849b008a 0x21614487cb0c42)) (q (w 0x35c588842509c5 0x21424a84910156 0x26943f18791105a 0x25b424d80450fb6) (w 0xa243e586210fb2 0x2382042c09b032a 0x239c46c88e5185e 0x7f41418725029b))) (q (q (w 0x1f9400d80210dfa 0x65404d861f020e 0x21405684cb0986 0x26c0df885882eb) (w 0x5d60ba8085037f 0x26f4588816f083d 0x8c055882d09d6 0x126c0118107008a)) (q (w 0x26944b687910922 0x1f6c3ec87e30dfa 0x26c31087cb0fca 0x2160ba8085015a) (w 0x3620b7c56b1095 0x25b4248849b0046 0x1f2c3ed87d9134a 0x189206cc82d0c36)))) (q (q (q (w 0x25b43c8849b008a 0x186c3e587d90fc6 0x315c5f3876482eb 0x15e43a487b91492) (w 0x1a7434c82490e0a 0xe9411682af055a 0xb3416784c9075a 0x20b424a84970faa)) (q (w 0xc1a0fdc1b3167a 0x1f644b6849b008a 0x83641687cb0c42 0x15dc2ee82850d75) (w 0x112422783bf045a 0x2aec3f38a410fd2 0x143dc84c9091e 0x31441686910dd2))) (q (q (w 0x1f2c02281fb01ae 0xcec3ec896d0936 0x1bf438b89a50fc2 0x1f6c1b08b3d0fca) (w 0x16aa107c1b30c42 0x2a2123c1fd0496 0x2a647e86150d6a 0xaac21882ed1081)) (q (w 0x8b40e882c90152 0x227c3dd8a490446 0x5dc2728c570132 0x38c4de824718ce) (w 0x1d240d987170dfa 0x11434886e90f72 0x1e445018195105a 0x83441680050fc6))))) (q (q (q (q (w 0x1140fd80d7018a 0x1f644b6849b0f96 0x1bf438b87e10676 0x6cc1b08b3d0fca) (w 0x83c24883a914ba 0x18843ed89a50136 0x10a444f4099810a 0x138c23b8c5718ce)) (q (w 0x6cc1078a5d0132 0x31406b87e30f22 0x7ec00287b90e92 0x26941b087e10676) (w 0x1f9437e87170fb6 0x11404d882d010a 0x18843ec896d0936 0x1b9c0ec40998f96))) (q (q (w 0x9140228b390f6a 0xfac5c888e68153 0xa0c0b788590bb2 0x7e427785710152) (w 0x840b28cc1166a 0x132426581070036 0x2140ca809b0986 0x1bf43e58099015a)) (q (w 0x126c3ed83610fca 0x6e31087d912da 0x12441d68175020d 0x2b4042809b0036) (w 0x18843ed89a50132 0xc746508af08037 0xc0a010c57b1396 0x15a2042c3a30786)))) (q (q (q (w 0xec0fc4099807e 0x26604c84a10086 0x30a2054c42f0bbd 0x2a420740ad863a) (w 0xd7c58d40a99572 0xb043e841078c2a 0x5be59d886a82cb 0x5d60d68327059d)) (q (w 0x14aa0bbc2ad0491 0x65630984f30b5a 0x7e61e1805907cd 0x7320fdc6010a11) (w 0xcc1ac420d8b12 0x8860198220841f 0xcba123c0331451 0xcc518424b8066))) (q (q (w 0xa160198366849f 0x28ca144c03315d1 0xcc57942b18066 0x36019800c860f) (w 0x2ada185c03313b1 0xcc008430d8066 0x5601980148023 0x2c8a193c03316f5)) (q (w 0xcc147432f8066 0x20e0198082851f 0x2dda1acc03315b9 0xcc11e43678066) (w 0x3a601980e8847b 0x26f2019c03303b9 0x22720eec82d0156 0x226445a88a9032a)))))) (q (q (q (q (q (w 0x343e9437b834a 0xf6614185de8793 0x19542218c8109e9 0xcfc0a4899107cf) (w 0x543c943eb8c62 0xf9e1f38148881b 0x3400a80110f35 0x6e0f5801a883f)) (q (w 0x109600d809b104d 0x2c3c0c8818d1005 0x114606788e48853 0x13ae4688c931055) (w 0xf22228c451107d 0x14421e4c0150022 0x1d8a278c1c10afe 0x14022b4c00d002a))) (q (q (w 0xfc250456b89de 0x3042e781090d3a 0xb9421244a1830a 0x44206457985ce) (w 0xc84382440d801a 0x7842e045c9863e 0x18962da82b08bb3 0x59a317c4ef0a05)) (q (w 0x33c47046b598aa 0x35441446bb9076 0x20ca35eca5f103e 0x13d2369c8d9019e) (w 0x52432a807d00fe 0x184c1b88bca8dcf 0x1bb625c88528dd3 0x1282384c6070a59)))) (q (q (q (w 0x70c60c44a1819a 0xa2c14982208e33 0x31a104c2090e43 0xd9411040c781d6) (w 0xbac275436586d6 0x89a275c4250af2 0x139c01180450882 0x1e442488b290936)) (q (w 0x1f8c05589a512da 0x1f2c56287db0fb2 0x2342113c4eb0c36 0x1094220c57905d6) (w 0x173c417849689d7 0x15e441444a18942 0x13a42248aba8e4b 0x1c940c2873f8942))) (q (q (w 0x25b43c8849b072a 0x1f643f186cd134a 0x186c3e587e50fb6 0x26b2113c22709d6) (w 0x37a275c01b1926 0x37e08584e900aa 0x1d408581831019 0xbac476840100aa)) (q (w 0x126c1d08085077a 0x26944b68863092e 0x1f6c3ec80e70d9a 0x18843e580cf0fca) (w 0x6c27584c5135a 0x89c30c84ab084a 0x1c9606b81dc89d7 0x139c06b817903b9))))) (q (q (q (q (w 0x1143f18791158a 0x188c3ec896d0936 0xfec41847418f96 0x1450083a107aa) (w 0x13a423384491576 0xef45f286190956 0x1d420043d58936 0x1d661d280f28e87)) (q (w 0x20c23afc2ab1875 0x28041d087590e86 0x5e40c388010e4a 0x12ac212874107aa) (w 0x1f9438b8be50c32 0x1f6c4d287e30f22 0x25b424d8045077a 0x13ac3e586230fb2))) (q (q (w 0x1cfc64943d5844e 0x1e4424d83d5030a 0x1f8c36689a512da 0x2f943f287db0fb2) (w 0x89c27586230f96 0x139c0bf80d8844f 0x16fc57240d9892a 0x118426d43d589ae)) (q (w 0x2c4a275ca2f07c2 0x160c4bb4623899e 0x3ec00d89ac8e7f 0x14643e84743844e) (w 0x2d9a27cc69d09f2 0x3ce07983bf0eb2 0x19442f8825d0561 0x14662c0848118e2)))) (q (q (q (w 0x1d6626a84d71625 0x13e23b0c96d12c5 0x125c16682cb15f2 0x26943a080d889f3) (w 0x186c3f187910fb6 0x1cfe33c873e81b3 0x91c3328089137d 0x8f60c48143047a)) (q (w 0x276a332cc810ca9 0x1e6e11387938036 0x1eee46680fb18c9 0x2da23e9c2270036) (w 0x230c1108ad50572 0x20c44285950b6a 0x2b3c39f88c1050a 0x1f5e30a88830cf2))) (q (q (w 0x423f0c18714b5 0x1ec3b1822107aa 0x474090807d00fe 0x220c0a18149023e) (w 0x284241801087ab 0x59c26a813109ae 0x36c3b18087137e 0x2ea418e83d501ba)) (q (w 0xdbc0c48725092e 0x38c07d882d0296 0x147a098c0730986 0x1afc08d824d0b36) (w 0x2e8416782ad0642 0x1424b8025059a 0x2ae45318c910dae 0x2f4c07784870892)))))))) (q (q (q (q (q (q (q (w 0x2024098886702f2 0x20b43eb88c90fc2 0x1f9438b86df01c6 0x1e4450187db134a) (w 0x126c02283bd0fc6 0x1f2c30d87d912da 0x212426484c50986 0x22fc07d80d90996)) (q (w 0x1f6c4d280f30036 0x1f2c02287e50e2e 0x186c3ec896d0936 0x20b43a180d90f36) (w 0x3663e9822701f6 0x364079c2f1044d 0x4c611b865681b3 0x13e4113c0250585))) (q (q (w 0x93624b8495059a 0xf562c483410ca9 0x6de19081b70591 0xa4e2d682930bd1) (w 0x31ca243c0110ad1 0x128455d44f9875a 0x282250c18509ce 0x3cc46745698112)) (q (w 0x103a06cc0d90036 0x2c1462d85cf0892 0xe5407e80cd09d2 0x3f622081be81e7) (w 0x6fe470897f0bd1 0x1ef2220c3a7190d 0x312441946d781ee 0x13bc1f74743906a)))) (q (q (q (w 0x53a1f7c361134a 0x53e30b8c490b86 0x126c25081850425 0x1f2c3c988290943) (w 0x1f6c4d287e50d9a 0x1f8c3c887d912da 0x15e446980fd0c36 0xd94534822081fb)) (q (w 0x197632e837c8f27 0xdac1b282470cc9 0x1996300860705c2 0x1144de869d04a1) (w 0x126c06780c501ae 0x25b44bc8791092e 0x1f6c3ec87e3134a 0x36430d8be50f96))) (q (q (w 0x15ec0fd425181fa 0x1b3c330479b975a 0x1045d447d383ae 0xe4c38687d30642) (w 0x10602283c5085a 0x19842fa809d0595 0x3244224844f0cb6 0xe4c5a984c50082)) (q (w 0x1d0a04ec42d091e 0xef41e084c517ba 0xe9c1d2849b0d72 0x2ea23a1c42d0726) (w 0x2f4c274866106ee 0x1046488449089e 0xe4c5a984c50942 0x127c24d8045085a))))) (q (q (q (q (w 0x128617588ec8083 0x10740c180751019 0xe8430c882b01be 0x1284175849b077a) (w 0x10430c84ab091e 0x1f6c4d287e30f22 0x1d0c3f286cd0e2e 0x1f644bc896d04a2)) (q (w 0x36417880fd0c42 0x1d6022809c8083 0x324c00d87411359 0x6f2020c0fd0082) (w 0x1b9416682cb0456 0xe940428abb055e 0x123c26286b9074e 0x27403a89aa813b))) (q (q (w 0x22ec04d80d904a2 0x25e43f28717084a 0x25b424d87e30f22 0x3f431087cb0fb2) (w 0x1c9203ac01b0082 0x139c271800506a6 0x36403a8491092a 0x269445d809b01fa)) (q (w 0x1f8c3c889790fb6 0x1f644b6849b008a 0x6c02087cb0c42 0x1d64bc865a8083) (w 0x7440f0851f1271 0x237204dc5650ac6 0x254204ec0410af2 0x1f2c32d80e31876)))) (q (q (q (w 0x23cc067818f10ea 0x26c4f182eb106e 0x1d7450189790556 0x159c30d87db0fb2) (w 0x10446285650ac6 0x22b200dc09d0036 0x2442020c88705d2 0x14aa04dc0f901ee)) (q (w 0x32441e409d8b86 0xe841ff40d990ba 0x63e3e485dc81fb 0x6f643080c91081) (w 0x1e4424f80f30935 0x110424b40f3948e 0x1eb43fe80d084a3 0x2a121a9c77f148e))) (q (q (w 0xb9447141c18382 0x14aa20ec01b05e6 0x1e041b444258b62 0x5e450843698442) (w 0x147e26a87f08943 0x130c26589d710b9 0x159e14388188acb 0xfa622983bf07d1)) (q (w 0x137a2bcc5890441 0xeec20244df879a 0x186e4ef841108aa 0x2974310c9a71951) (w 0x1b965bc88968d73 0x1e0a3a0c9af1951 0xd45b14743992a 0x1a3a3e4c50d0a16)))))) (q (q (q (q (q (w 0x2842347c46d078a 0xef462347cb82e6 0x119c55d83ff0de2 0x125c2748b970742) (w 0x25b44d287ad0f12 0x2f32378c77b0efe 0x1db40dc8b3103ae 0xeb424b89ef17c2)) (q (w 0x1bc44b18a230e1a 0x13bc0c28c6d0992 0x1bc64f684908373 0x30421b1c3630cfd) (w 0x19fe0f5881913a6 0x1f4e2be83b10a21 0x217a28fc4d70a3d 0x1f5e4258a5f0996))) (q (q (w 0x91c39085b5037d 0x6fe2e388870666 0x1d7424b82c50a05 0x1972162c9a506c2) (w 0x8540dd87ed069a 0x1fdc3bb8717059e 0x197624b89fb0e5e 0x1002401c01b12b5)) (q (w 0x11541e8484f9542 0xf461d08401080a 0x125c4f781650ed9 0x10061e2849c82cb) (w 0x1c3a22ac5cf081d 0x1c5c2fc4857941e 0x21660c38a748bf3 0x41243bc9b10705)))) (q (q (q (w 0x3545e147118e22 0xe944cd8960913f 0x26944b68c98914f 0x15408586c50d86) (w 0x31b40f584c90372 0x1074067897501da 0x237e53388c7830a 0xf92401c2f31005)) (q (w 0x167435f48f592de 0xc6623a8318920f 0xf044b085f31345 0x2932484c597196e) (w 0x248625c84cb02fa 0xb82225c44b09c5 0x12042f8492f86d6 0x251e0b881049277))) (q (q (w 0x2a624a5ca590eed 0x33c46f494f8986 0x31ca46fc185083a 0x24524a9c3c7078a) (w 0x9545b8474d8e9a 0x1ff40a98661089a 0x109c3c18a470dbe 0x2bfc50984a1093e)) (q (w 0x3f20a9c34f02f2 0x130c267849116fa 0xb0c0128496884f 0x11364f089a5059a) (w 0x25ee0c382870701 0xc4bfc4c90e79 0x26942268497092a 0x1aa6354837c8007))))) (q (q (q (q (w 0x13e24c8c4c50109 0x44bf44f98752 0x61c4d9897a8003 0x61c1c1497b88ee) (w 0x1c1c6368c8a92ff 0x20f24c9c32106ee 0x19724cdc01b05e2 0x269e2fb85f502ca)) (q (w 0x75a27cc2af09f2 0x9d42ef49ab8d32 0x2be428e84e684eb 0x1ddc4d287170f16) (w 0x26be0c280cf0ade 0x19fc2d382731375 0x75c18f81ab0e0a 0x33c10a82cb1506))) (q (q (w 0x37e1de80de84e7 0x25b436587910936 0x784139870f0e2a 0x249434c88c7127e) (w 0x12541d083a5075a 0x257407d84ab092e 0x25d44d780ed01ce 0x33c0c288030cf2)) (q (w 0x107400d890f1336 0x19fe109849a84e7 0x1db44d2896d0f16 0x6c48789af04e6) (w 0x266c067818512ea 0xb041bf4273883a 0x15dc39b83610a02 0x2a3c11187ff0fee)))) (q (q (q (w 0x784170834506ca 0x1ee446f893f0c2e 0xea41d689250b9e 0xaac2fb89a7074a) (w 0x21ec07180ed04e6 0x19e44ae8c8512ea 0x22b4487880312aa 0x10744cd80cf030a)) (q (w 0x9d438242738036 0x125c34c831f09fa 0x85457c82cb1506 0x1e3c38b89a50676) (w 0x11b427487950f16 0x39c0c280cf135e 0x15cc511427581da 0x27bc5f0877b0376))) (q (q (w 0x24941e880cf058a 0x77c0f0893f114e 0x17d42fb84b1040a 0x21ec1b782750556) (w 0x25d407180ed01d6 0x31b413985c70d16 0x6c4878373030a 0x3ec255841d019e)) (q (w 0xbac47c41df9336 0x77e00d81df040b 0x33c139c18512e9 0x24921e8c205058b) (w 0xef423383dd0806 0x42c24d84e900aa 0x2694366896d0f16 0x3ec25587770eda))))))) (q (q (q (q (q (q (w 0x181c0ed82e087bb 0x14241b283670bfa 0x12541d084c309e2 0x22b42bd83dd092e) (w 0x2494550840289e3 0x13a402a846708ea 0x1b344b6878b0216 0x12ac3bb876d134a)) (q (w 0x1a32453c0cf01f6 0x20542e7849b1572 0x1a3607680e7003e 0x21423383fb1249) (w 0x1e5424d84e9077a 0x42c36186cd12da 0x3ec255890f0d1a 0x125421683a101ce))) (q (q (w 0x229e4aa88a7092e 0x33c0c28c6d09e2 0x38c499892110ba 0xf461e880eb10f6) (w 0x10744cd81df040a 0x1fc20efc01b1006 0xc840a942058b1a 0x62443d81538b52)) (q (w 0x257444f885d121e 0x1cb436e815089e3 0x31c428f411b8236 0x5463188bfb0b5a) (w 0x254c2cc89a312c5 0x1b7626484c51576 0x184c2dd837107c1 0x37426f8910918f)))) (q (q (q (w 0x13aa06dc10f01b6 0x308a26fc4cf050a 0x268e19982470e42 0x281427184731799) (w 0x26bc3a88c789363 0xe9424b89a70ee6 0x33c0c2897501da 0x11b44cc865a934f)) (q (w 0x9d42fa84f90b3a 0x6144ba80ed18da 0x109411044f9819e 0xd9417086070572) (w 0x160c1ac44258c2e 0x24fc0f084250986 0x25541ee88df092a 0x38c4d3892509f2))) (q (q (w 0x22b4487880312ea 0x61420e80cf03be 0x176246fc99b0036 0x9d41558c3b03b6) (w 0x38c4bb858112aa 0x135c28f84d104e6 0x185459d836f0cda 0x200c46f895d0c62)) (q (w 0x266c06781df121e 0x21720edc01b083a 0x10740ed85d99242 0x21ea0edc99b0036) (w 0x266c06781db190a 0xb3a0edc01b083a 0x27844d289fb044e 0x237e1c1872f044f))))) (q (q (q (q (w 0x161c1d881fb0c9d 0x1e6c1ee8a8892ef 0x6140678c6d114e 0x33c5e88933058a) (w 0x200c00d81db030a 0x76e20e899b03be 0x5f6265817d10bd 0x11dc143818f0fc1)) (q (w 0x114c431825083bf 0x13a43c58789134a 0x264a128cc6d08ea 0x262c43142c5869a) (w 0x1a743ab441d872a 0x2fb460683a7074a 0x39c0768250874f 0x1f02128c18512ea))) (q (q (w 0x3ac4a3475798ea 0x22cc58289529007 0x1dec3c588a78936 0x26063d48980928f) (w 0x1e5a4ccc0d510c1 0x135c183499b89a2 0x194463b8583060f 0x18c45c782470ca6)) (q (w 0x162418349a7904a 0x91c329865118ee 0x25da183c8250c62 0x135426b8c4f18ee) (w 0x1834183837117be 0x188e2688622860f 0x27460d18c151151 0x274e0d983a513d5)))) (q (q (q (w 0x126c24a8991092d 0x1c3c38a896d0eea 0x275e4f484949323 0x123c32b85710fcd) (w 0x129431347e78986 0x2ab24efc60f13b3 0x254a4f1c267143e 0x1dec1f7875d0c56)) (q (w 0x1276277849f093a 0x17d41578953144d 0x1886310849493d3 0x20aa4f6c62d0dc1) (w 0x83a415c2ef05ea 0x15c43ea49ff9102 0x27bc2fb89d2941f 0x19b42308a2e93a7))) (q (q (w 0xc4c3054a138c62 0x88425a84b70cde 0x137432985891626 0x1834318888b1372) (w 0xab4375826e8627 0x1be454185ab03fa 0x3b436286c913c2 0x60c02e89750216)) (q (w 0x60c535426f819e 0x3ac0b989749437 0x1a1634286529453 0x2acc52384c30ffa) (w 0x17442714a31893e 0x1e843c581fd0faa 0x1dcc4d286fd0e2e 0x2b2c24a81010eee)))))) (q (q (q (q (q (w 0x1fda2e8c1b3019e 0x15c432d87ff17d6 0x130c32986570c52 0x28ce0678a310ba2) (w 0xa5431a8b090615 0xa361c8830d051a 0xc2e4f083610ec9 0x259c186c1830f7d)) (q (w 0x28d60c18a5b0f7f 0x132416189871445 0x33c6368a67168a 0x18b430e8ab8930f) (w 0x2f1c60284e303a6 0x25e43c580d1154e 0x12543b689a51406 0x17dc4f7461d8b2e))) (q (q (w 0x29663a1849e949b 0x274e0d983a513a5 0x7f454182ad04e1 0x2e9a138c6fd0e2e) (w 0x3ac52c47438e86 0x29a61c9844094b7 0x5b6075816d12e9 0x29ae07680e70881)) (q (w 0x1dcc38b87a10fa9 0x5d43f74a6d8eee 0x3b43bb871702eb 0x5f60be84b90486) (w 0xf22385c70b1305 0xd8450743c9896a 0x1e0c3bd86570e2e 0x283e559849f0986)))) (q (q (q (w 0x1c143b2859f1465 0xea42e786990f72 0xab410381651982 0x1e8454182cf0bee) (w 0x6cc3bb87730e2e 0x33c50780e701da 0x23dc2ce8a3282cb 0x130c58986570b02)) (q (w 0x5942b78495088e 0x283c47486290c66 0x29b424a4165819e 0x279c32985710986) (w 0x5960d980cf02ca 0x7941b586e30a59 0x38c42688f1048e 0x12e42b783bd078a))) (q (q (w 0x25b43ba849b093e 0xc74167870f0e2a 0x23a445c81b302ca 0xbcc514886b1116) (w 0x596177882b019e 0x18a447b8aa711e1 0x194c62187fd17b6 0x28c42618a470b2a)) (q (w 0x33c15f8ab3093e 0xb408e8968840f 0x14dc5ad818b0116 0x2c4c25483f307ee) (w 0x10e4313850b18fa 0x18cc3008bd717b2 0x8bc540402d8c82 0x10e429b8c7d0472))))) (q (q (q (q (w 0x142428583f307ee 0x23c41e088ed0c4e 0x1b34186880d005a 0x299424a83bd0eee) (w 0x22e407d84c30c82 0x33c514886b057e 0x2e74034402d8c02 0xf0422b811d11da)) (q (w 0x23c40b38161144e 0x79412b884d0852 0xb840478921101a 0xd941108b13146a) (w 0x310c2c4858711ee 0x18cc31a802d0cae 0x222c45c86050c52 0x33c514886b057e))) (q (q (w 0x9c2016c20701c6 0x1a660f87390362 0x1e2c08087450896 0x299c30e896d0676) (w 0x1ddc3b68773134a 0x23dc53284950c42 0x194456484c30ae2 0x3b4073802d0ca6)) (q (w 0x28a447488b9040e 0x23bc41580cf05e6 0x20e2103c2ef02ca 0x33c52c885700ae) (w 0x136422b8b9a87ef 0xb840b3816104ae 0xdac04483f701c6 0x213421482470486)))) (q (q (q (w 0x23dc51a8921101a 0x181431986451886 0xafc44588e91172 0x33c514886b0cb2) (w 0x139239cc31d11de 0x91c546884d00f2 0xc343f786b30486 0x1c5c36d878b14c6)) (q (w 0x39c0d681b10d9a 0x279c3bb89a501da 0x130c32684951566 0xc74067888b11d2) (w 0x175c11387c480f3 0x23c413585971212 0x118422b8bdb0146 0x58409a81211626))) (q (q (w 0x38c07680e702ce 0x91c121808907ee 0x2484406884d0852 0x16242c38a3506ca) (w 0x310c32788f70ae2 0x81c18e873900f2 0x23a445c816511de 0x28a443582bf1116)) (q (w 0xbbc41580cf05e6 0x125c5c587d482cb 0x1c5c4d283610ffa 0x1dec523805b00ae) (w 0x33c24f8a590f06 0xca4531871c840f 0x1f5411682ad075a 0xd841678a83092e))))))))) (q (q (q (q (q (q (q (q (w 0x1ffc3fb8717134a 0x225a194c1b3019e 0x196c47883f78b2a 0x1ace3008629154e) (w 0x40437e85cb03f9 0x299c2e8877714da 0x172e0d980cf092a 0x17542fa86d90f9d)) (q (w 0x15bc2ce846d0cb6 0x81c0d980cf14da 0x15bc22384d88ba3 0x59c0b087750242) (w 0xb3c1b580890e2a 0x15c432a831d048e 0x1acc2e584c30ba2 0x38c07680e70652))) (q (q (w 0x222c47481b3040e 0x10a4406884d0cb2 0x22e434188f7146a 0xbcc514886b1242) (w 0x1b66177882b019e 0xb2c18285250231 0xebc15780af0e76 0x15c4d284970586)) (q (w 0x1e0c3bd806100b6 0x296442b84c9098a 0x33c5148ab3093e 0x26945218496815f) (w 0x180431e86b30fee 0x2dba08cc68311ee 0x307c37e8aad0362 0xef43bb810111e2)))) (q (q (q (w 0x1884533861d088e 0x130c3118a65092a 0xbcc51488e91172 0xbbc490884d019e) (w 0xc1641580e701da 0x16aa1d7c1010d19 0x1bac27085f5139a 0x1c5c138810b1506)) (q (w 0x9c606786cd0dfa 0x175c316824506a9 0x165c55380d11386 0x21455d8c910e52) (w 0x1f3c3ff849b0e8a 0x132447487830f62 0xfa455d4085898a 0x6c427085cf1622))) (q (q (w 0x21436682710216 0x125c26484c5075e 0x3b40678a29092a 0x23a449080af01ce) (w 0x112c0808068810b 0x28a43108a670c3a 0x126c07380ed019e 0x16c0d8827080d3)) (q (w 0x1d140348abb0b9e 0x25b419d878b0936 0x1ddc3b68773134a 0x248405780ed010a) (w 0x1bc61c406991d2 0x95c484866511da 0x2f6c05080a311e2 0x4cc26c846108ae))))) (q (q (q (q (w 0x59c0b081350242 0x91c1a0836b0112 0xc1403485710caa 0x23bc05780e30232) (w 0x28d440684290db2 0x1a0c49088f7109a 0x1964514886b02ca 0xafc44588e91172)) (q (w 0xbbc179882b019e 0x23c45f188f680d3 0x1c4c2dd85b50f42 0x91c1a082cf0d36) (w 0x21342618653063a 0x15c453684b9092a 0x18c444581b313ce 0x91c1b68a1280df))) (q (q (w 0x23dc4098ac90c46 0x21647786311116 0x130c3ac85870c9d 0x28a4559886b02de) (w 0x91c18941018c62 0x13cc5ed85b90b76 0x10e461041339116 0x161c327816593ce)) (q (w 0x3ac435816f0eb2 0x18c403788ef0202 0x22e4034898f11fa 0xbcc41580cf05de) (w 0x1be38b82ce80d3 0x283c24f831d0f06 0xba446841018366 0x1a61778069048b)))) (q (q (q (w 0x2c1402b846d169d 0x33408484e91166 0x25b43c487830d9a 0x6842484305893e) (w 0x1a20d0c4c30c8e 0xbbc47940698c22 0x27d2034c06906ab 0x10f416744578b5e)) (q (w 0x13662c1820e887b 0x130c44b86010ca5 0x33c5188ab30b2a 0x2c4c31986528a4b) (w 0x2b0411045ab8c46 0xb7412b86410c5b 0x179c3be8a4f05b6 0x11ec2d7832713ea))) (q (q (w 0x222c4f285ab1546 0x7bc27245ab8c4e 0x2694366878b168a 0x132c25c86ab0eee) (w 0x39c2d58a8d109a 0x23c4474852501da 0x21ac31384a907a6 0x3ec45c80cf1452)) (q (w 0x16ae0f284248a4b 0x121458f868d848e 0x12e4071880d109a 0x1b2c3ba849f061a) (w 0xb3c387871512da 0x152c47b8525063a 0x12a4478888b0366 0x33c514886b0c4e)))))) (q (q (q (q (q (w 0x1ace07d80691172 0x149403cc64500f1 0x23bc45c82bf1886 0x1496177882b0d66) (w 0x16f4322c4610f25 0x194c32886230b12 0x28a4435888b005a 0x278a36ccbdb019e)) (q (w 0x91c1b586eb83ca 0x213405780e30db2 0x23dc51a89210852 0x1acc4778bdb0a4a) (w 0x196444588e91172 0x33c514886b11e2 0xdae17982ef1056 0x14dc57182390145))) (q (q (w 0x142c2de846308fa 0x1a0c323862317ae 0x191424640a389e6 0x14961b286eb0473) (w 0x38c08c80a307aa 0x21ac406842917b6 0x28d447688ef015e 0x22e42ab854b1452)) (q (w 0x196444588e900d2 0x1a0c47b80cf057e 0x125a051c921109a 0xbcc051411989f6) (w 0x20ac17788f106d6 0xdae17988b88147 0xb456443d58a72 0x14fc47b8c4300f2)))) (q (q (q (w 0xf5447782bf1172 0xbbc034882b0146 0x14fc1b5402d85e6 0x28c016868311ee) (w 0xbbc12282ef00d2 0x22142c18284805b 0x152c0d988f713ce 0x1a406782f31172)) (q (w 0x1e612286311116 0x22e408581f3059d 0x1ddc17986cd0e2e 0xc7415888d10972) (w 0x16e42dd80c90626 0x13cc5ed8a8d109a 0x222c03c88ef0266 0x7cc4a5407980d2))) (q (q (w 0x2144f38495151a 0x15ec26188d1019e 0x23dc40988ef05d2 0xbcc45c853f0a72) (w 0x23f4318807911e2 0xbbc415802d131e 0x129445f402d80d2 0x18440164069904e)) (q (w 0x13644dc402d86aa 0x16bc2f74079910a 0x2df42d785e6810b 0x43406d40a38fe2) (w 0x35c4118af881b7 0x9161d68c1e8267 0x10fc189c4b50fe1 0x16ec14489b91306))))) (q (q (q (q (w 0x83c5178cab1426 0x522107c8ad1102 0x1434284802f0c8e 0xd561338a1e805f) (w 0x14dc1dc8337168d 0x15ec284850b006e 0x1d14648436b89e6 0x10a6176883c87ab)) (q (w 0x83a26cc02d0036 0x167c35f420f8c26 0xeb452681328c8b 0x102c3ab413381ae) (w 0x35c0028c1f080e 0xed406e802e880f 0x25e43c589b0805f 0x102e248876d134a))) (q (q (w 0x1432359c25713e9 0x10a2106c509041a 0xe1403c4429805a 0x1ac4884079910a) (w 0xed40e5850c870b 0x1bae5a383b88db3 0x16bc074471d8396 0xa5c56485e90c66)) (q (w 0x14241d88537066e 0x20ec279857b0a16 0x209c2a785551066 0xcde0f589ac852f) (w 0x20d441882bf052e 0x1d2214bc4d90852 0x112e24a844b000a 0x1314648844f0d09)))) (q (q (q (w 0x11422584c30992 0x25e43c8849b093e 0x1f643f189a512da 0x17c229bc61f0fb6) (w 0xa3c1d880e908f6 0x1a1628585090c66 0x1ce645f836b0fd5 0x1cee214882d0a6d)) (q (w 0xa2442985b1140d 0xce442488470a9e 0x1d265cf84b88e8b 0x220c2a78c151131) (w 0x1d120d1c1a30352 0x1cec196828f0e92 0x1d5e21484d90346 0x22fa3b2cad11771))) (q (q (w 0x155442d47b19472 0x3284286480d9092 0x28043f283a10e2e 0xce440680d50c3e) (w 0x1d94279873b063a 0xbf421484d90eae 0x1804342473b852e 0x1a162bd8ac916fe)) (q (w 0x1a1419c874910a9 0x230c4508555127a 0x1cec48e82fd113a 0x1cee14b842909b2) (w 0x1e43abcbc5126d 0x208e39c81a30d0a 0x20ae467855512b1 0xdee441855506f5))))))) (q (q (q (q (q (q (w 0x5400683990419 0x28bc50984b50022 0x26e421f837b13fe 0x13cc41586131306) (w 0x10fe411876509ee 0x153c2f4857b126d 0x1e414488cf0b62 0x208e19681a3051e)) (q (w 0x27fc14485bb1955 0x1d9441584f706f6 0x14aa21fc43f1046 0xbf421f48238b76) (w 0xa3c4e74839857e 0x15ec564832d0512 0x22744508555127a 0xbf446148578c62))) (q (q (w 0x1cec41c894310ae 0xa5e21484d9052e 0x1a1439dc54f1065 0x20e60d18831104e) (w 0xbe417d854f11b1 0x23642a788b685f7 0x142438e88d69103 0x13cc2bd86850a16)) (q (w 0x13640d1883905f6 0x20ea17dc2970852 0x22da41cc8270aaa 0xbe44a5c8e10aaa) (w 0x10a426c82fb1072 0x16c42f442fb852e 0xa242bd8983851e 0xcd444388811296)))) (q (q (q (w 0x10a426c82fb065a 0xbf441442fb852e 0xbec0f58297136e 0x263e17e882485f7) (w 0x22842aa86851279 0xbe446d49b1913a 0xa5e14b82fb106a 0x233c342854f126d)) (q (w 0x230a03cc0791252 0x1c7217cc94310ae 0xdac2858509066a 0x232446084f30af6) (w 0x1bac28442fb958e 0x13cc60a857b038a 0x1c7617e88328dd7 0xbf441d48578dd6))) (q (q (w 0x20d242bc8571387 0xbec42b89cd85fa 0xf4c2ac85530a9a 0x17a42bd871c90af) (w 0xa6c4c782890b62 0x215c4e6829b9386 0x15642a9854d05f6 0x10a426c829707a6)) (q (w 0x34c02281ee852f 0x126c24f84e30156 0x26944b68791092a 0x132c3ed87d90fc6) (w 0x155449e40ab8c3e 0xbb441c40d39186 0xa5c343842909b2 0xed461641ef866e))))) (q (q (q (q (w 0xcde3a48860852f 0x26941ed878b09c5 0x136625c86ab0996 0x155449686851289) (w 0x2312355c8a30a9e 0x20dc355871d85fa 0x247c01689490036 0x155438e485783de)) (q (w 0x20dc42b8687128a 0x7bc01689490036 0x15ec34389828e3b 0x153c2aa892d128a) (w 0xcb414482fd118a 0x24e441b88a30e3a 0xb40f789490036 0x1a1c14d86ea85fb))) (q (q (w 0x15344628945125a 0xbf41e985590aa6 0x7bc4a489390036 0x1a1449941ef805a) (w 0x22b429f853912aa 0x280c4bc80d08537 0x232434288c081a3 0x17c217ec8bf1106)) (q (w 0x15ec4e58c7d086a 0x6c2a189ac886b 0x24220f7c1ef0852 0x30c442e44298a7a) (w 0x21ec37d811f0d96 0xc6c02e8a5b03fa 0xa7c31a82b91032 0x22b41358387051e)))) (q (q (q (w 0x215e514887a8e3b 0x63442b491f86ba 0x6441378818831b 0x63442e816d10f6) (w 0x6cc38e891f0722 0x22b44a486851266 0x9be01681ef019e 0x2bf408f86351521)) (q (w 0x215e5148a3510f6 0x1f524c1c955019e 0x26941b08495160e 0x260c2ec498f93c2) (w 0x3ac5074983870e 0x6342ec49c3819e 0x21ec1ae8391139b 0x7bc06789831386))) (q (q (w 0x260e016892504de 0xe1c2ecc8570bb1 0x33c4e64857819e 0xb7404e852c9387) (w 0x270c04ec39106b6 0x260c49984f310ae 0x185c492826f12aa 0x1964016893f03de)) (q (w 0x42c5de86c484df 0x21ec08f885d02f6 0x206418d805d14b6 0xa3c14f86350572) (w 0x5ee45680cf070e 0x20643bb86cd0619 0x5b443d81910972 0x5b6067818d10ba)))))) (q (q (q (q (q (w 0x33c0bd891f0721 0x13cc42b809c82f7 0x5b40bd89551602 0x7bc30b865904de) (w 0x13aa04ec02d127e 0xc6c21884bd02ba 0x206457e82950572 0x29240fe81d100ba)) (q (w 0xd7c083863104d6 0x64443d415d8366 0x41402e80eb1032 0x5741c8816b0216) (w 0x2c044c786c50dea 0xd7c499888512aa 0x185c04e895d041e 0x7bc01680cf127e))) (q (q (w 0x57617588ca813b 0x238a04ec02d013a 0x276016809d05c6 0x238a0bdc08b0141) (w 0xcd419c885d1242 0x7bc016809d031b 0x15bc648898a813b 0x15c4395859d04df)) (q (w 0x130c26484c50ba2 0x3b407385cb0652 0x25244998b01040e 0x2484067802d121e) (w 0xb840f2862c852b 0xd54296429f8c2e 0xae416d85ff0442 0x329431e829f0653)))) (q (q (q (w 0x2baa1aac4f30c2e 0x25e4541849b0bea 0x1ddc3b6871712da 0x14240d583a1092e) (w 0x38c1aa8589150a 0xa5427b84f3015e 0x7ac30b88ad121e 0x21ec490885d127e)) (q (w 0x268447180cf1452 0xe241c782e3005a 0x1a1c4aa867b03de 0x57204ec09d005a) (w 0x63404e4295805a 0x27601681ef052a 0x1c745bf81b31265 0x238c06788ad051e))) (q (q (w 0xa542ec8954852b 0x28a443d835d0722 0x5b414ac8e3019e 0xd5601681ef11c6) (w 0xd521adc98f1301 0xa3214dc02d0536 0xc3440c81911126 0x22b4499898f0d8a)) (q (w 0x26e20c8c35f019e 0x21ec28f81910b0e 0x33c083870b01d6 0x574171829a820f) (w 0x81c0574191805a 0x1a7436e42079242 0x13bc0d989ef075a 0x1eac596428d8a7e))))) (q (q (q (q (w 0x7443fb87f9089a 0x181431482e10cb6 0x13842ea429b8bf6 0x14fc36287c5130e) (w 0x1ffa1afc0cf051a 0x17d41d7865b04e2 0x89c22684970582 0x19542b8835f134a)) (q (w 0x3b4073828d0536 0x1324262820701c6 0x14fc30e83890986 0x25542cb890f1292) (w 0x33c51489a10d0e 0x2740c881ef11c6 0xb40ae802d124a 0x1334381409d85c6))) (q (q (w 0x126c24a83c5098e 0x1c3c38a896d0eea 0x64634881b1059e 0x272103c1b313cd) (w 0x2760f7802d031a 0x2a0c43182af0585 0x15c0f98717134a 0x29643c1877b00b6)) (q (w 0x33c00d854f093e 0x13140d7865a831b 0x12542fa849b0756 0x11344b689790586) (w 0x28043ed87d9134a 0x28e20f9cbe50c3e 0x150c0f5891d0e72 0xe541c9899c84e3)))) (q (q (q (w 0x7ac0d188a88537 0x7cc21f435f8aaa 0x39c13889b10d56 0xafc067818d01da) (w 0x6c2a1854f03d6 0x2384342888084e3 0xd7c2aa81eb11ae 0x9c600d827105c6)) (q (w 0x216c42a828f0e89 0x2aa147c339065a 0xcb614d801b0a86 0xa3a1c3c43f05f1) (w 0xce419a8a5f065a 0x15542a1835f04e2 0x187a138c01b03d6 0xbf2147c0f30fc6))) (q (q (w 0x6c29b853505d6 0xbac464432d9156 0x25e45a8832c8713 0x22da196c61f0fb2) (w 0xcb6138832d05d6 0xef42618617064d 0x25b4079849b092a 0x1f643f188c3134a)) (q (w 0xbf430f85350fb6 0xe3e17b801b118a 0xcb41c782f71191 0xbac44142f784e2) (w 0x2c4217bc27105ee 0x10b407680e70032 0xe8424a849f041a 0x1f6450089a512da)))))))) (q (q (q (q (q (w 0x187c06784f30fb6 0x22ec45b88c101a6 0x1b34417432d8036 0x187c50087e51622) (w 0x3b41c8c0e7071f 0x171c175832c8757 0xb8c00d85470a76 0xbe217bc27105ee)) (q (w 0x220c17e80790a6a 0x1e61c4801b05d6 0x1e429d82eb070d 0x9c417b82e30036) (w 0x212203cc1ef013a 0x328217bc8b70e92 0x253c3cd42f98e2e 0x280430f83a10fb6))) (q (q (w 0x1f9417c8c1885fb 0xbac17b42f98742 0x1e413883350672 0x7ca03cc1ef013a) (w 0x1b340c6810301ce 0x187c4a286bb0fca 0x153c2aa85431296 0x40e00d80fb03d6)) (q (w 0x232427b853b0659 0x40e081801b0eca 0x17d432d851503e5 0x2d4407680e7089a) (w 0x2f9400d849f0936 0x1f644bc896d0fb6 0xbac081418d8c3e 0x636067818c8207)))) (q (q (q (w 0x1a1c04e810303dd 0x14ec495410380f2 0xb8c08141f39262 0x6c175882a8207) (w 0x1e433d8687013a 0x15444e940798206 0x29942618020813b 0x90c0ba41039322)) (q (w 0xe8408142718e2e 0x1d0c073854515ae 0x7ac1b5893f0782 0x2524487809d1266) (w 0xf4c47180cf00c2 0x40e01681ef00f2 0x12541d184af0605 0x1dd45f683a70936))) (q (q (w 0x1c3c38a82ab12da 0x90c0f2817505c2 0xc7419c828910ba 0x185c456890f1292) (w 0x3b40738295127e 0xd740b68a5901c6 0x33c0308a5b10f6 0x25542ab81ef11c6)) (q (w 0x5b603c802d0206 0xa243c1827110b9 0xd5424d831d0672 0x29640b680ed0782) (w 0x18408189550aae 0x22b4487894900f2 0x7bc01688e3019e 0xbea081c02d02ba))))) (q (q (q (q (w 0x15342ac816d85d6 0x40c1e9801b0aa6 0xfa4535410380f2 0x1842ab8a590e9a) (w 0x57431084c508ea 0x243c4718955019e 0x1e40f7802d1292 0xe220bac1030d0e)) (q (w 0x5d400d85590aa6 0xb8c03c81030d0e 0xa240be885c8207 0x1514083831d0672) (w 0x274499820f127e 0x33c456890f1292 0x2574171815d11c6 0x1e40f7802d1342))) (q (q (w 0x15340b641078206 0x154c2ac81030d02 0x41c00d807907a6 0x18cc2d78b1280f3) (w 0x8bc5a38ac90bd2 0x142c6528509046e 0x23dc478857b09e6 0x153c2aa854311de)) (q (w 0x6c4d6810383d6 0x41e03c802d11f2 0x127c1558bc1151d 0x1c5c4b689791506) (w 0x28043f287d909f6 0x576067801b0c3e 0x5720b6c3cb08ad 0x23c40aec6950c2e)))) (q (q (q (w 0x6c08188d10a6a 0x41c03c802d11f2 0x5d417e88ee82eb 0x41c067802d11f2) (w 0x1a220bec07911a2 0xe6c132849f0576 0xa5c30b896d079a 0x1f646248c8d029e)) (q (w 0x23bc30f88f10d2a 0x5f447b85470a76 0x40c45c888b11da 0x1e401688f90036) (w 0x1bac478414f8cb2 0x15342a088f711de 0x22e40a783d30aa6 0xb447c801b0206))) (w 0x14f80f2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2150183034105780212287142476922887),(1,567608602323533320341173342382543964635142),(2,1842008535035191302),(3,1805979735667294212),(6,119860593524869),(8,119860593524871),(10,119860593524883),(11,981897982155816976),(13,991336),(14,3434412772862595250817342449118050543902728198),(16,6247616059698279057990599152410644),(19,544758906216522944908151144581),(22,16980582464),(23,42706581381264996007602335250904195205),(24,6896645738468202290431507240820884),(25,1040433780048076967),(32,10939727924),(37,113263121064073),(47,136904701436071),(52,9187455922190305001496),(54,15053052129185245044802),(55,1950091627557322772),(58,227057674961006),(60,16980123712),(65,9445881522748464136354),(66,9445818460257040064688),(73,7748194942241286634894015966224428),(75,11806488200064943783967),(76,12618906069084391374855),(77,1116980128896811128),(78,454903698095939604),(81,5192910949640801712582419361112184),(84,67798091991571342582854036646737231920),(85,544991634837225501),(86,1441256896803119152),(87,30225580699296781146726422),(93,7748447747163028619411),(97,846784840889655301071182118916),(99,1261037034802487321),(101,10330415389651463372805),(104,15237582624166152822822),(105,8855473075661977755750),(108,1116978479696379925),(109,614088083364251968643393560696),(111,7140101492196798535235544411217940),(114,1441187619047546897),(116,981897982156251301),(121,235852357902357),(126,936859236700323909),(128,633901768509582986077412704276),(129,633901771756565764808546713641),(131,1153060604907880472),(140,1531281604444725268),(141,53340993193225926732863732435355058190),(146,1148555359906676895),(149,22951485447),(152,9445872506202152607909),(153,3837377681475043098629),(157,9224480046622554079378),(166,8117378109641878962228),(167,9445872479811188809792),(168,5192928284428571933651067399823480),(169,38387305779781415813242902),(173,515031419242265535929763594376),(174,4685712025806480793686440612790297),(177,67101249760377172994998414),(178,5192923331761277651512534074040340),(182,1085494517682479270),(183,77380661434346623453364254),(186,9445872475409585315904),(187,221503179748899274914328829243059228672316329710108676),(189,62871780292670594124710024),(198,4686017985257551601689),(199,13023910283276955811888),(200,534941495159911030096891415943921726013446),(202,1148550411634647206),(204,193520221036569),(205,22951895119),(206,130857387729071),(207,9224227824150619873437),(208,12544943534330454253789),(209,9335137961177145876585),(215,2251609940124593074095894045409286),(219,11363649248705133297709),(220,150418480681156810905304675706683153690208136453062662),(222,1144000077460652053),(223,42540468506036743741594133699188523060),(224,1139536614974136489),(230,810742502202318980),(231,1026915284316102788),(235,14905541226988472623148),(236,1324114368627269638),(237,1116985623434821697),(238,1106912743459423043588),(239,508967238012248081),(241,9408879935013365555335),(244,1035923583082487942),(246,67132017694849742826171789060352581640),(248,214020291209609472131673714381322180278170208276889604),(249,8855473108647326589028),(252,12101532526851450544135),(253,138004548853956),(257,1035925232752582793),(258,76473708743158827517845624),(259,633901773896640267939381321748),(260,72844643581776435227148424),(262,76473007717332334281031812),(264,1148557009375518879),(265,193519348670496),(266,11363649248705133256724),(269,123625283092449297627758596),(271,1441187619047604249),(272,102266259734690),(274,27039040427022260400586103174857123343236390338564),(275,8458012414493703636367154459328518),(276,61146779990769587196180854342714753090),(284,42207857236263888763572261742412275862),(286,2865992888066742328871473610975229720875139217),(290,2069055867037116163483543460265990),(291,1139514621251829917),(292,27038962371691806019827908198121344988148683292676),(293,851279847053607069),(294,562202968590505341143807631681695164547078),(295,9298240002969432588484),(296,314470926043929245235470868500),(297,17614299415390924500222966156736258054),(305,38387564232378273640202288),(311,1182078347511155826184996046759313483506024454),(313,35735805804564),(314,18777495633401979765398560546629034007),(316,1139543212245418148),(317,1639370194458222636),(318,262470492037476332792856092678),(322,140200551743650),(326,153825244208546616794779513455984005758982),(327,66527567224853),(329,77380661380311127124451497),(331,1040457421494231173),(333,548884),(334,1387207095547764772),(335,41543060575371105573893892929307779222),(338,2150190453584401461496005454520324),(339,1080969475564830864),(340,17047478430),(344,1139514621721690274),(346,846779546430898324),(347,1126026915603955899),(353,841829452516177347846678298628),(354,479138676411289190546555437856608747954196),(380,113949781925803105374871572),(382,9445872508951535230996),(386,279806487847870612708578738197),(387,42540468506039163069067458948919132184),(389,8458666058925106650508426190594068),(390,1261030437329993745),(392,9076816013242291151026),(393,9150589484786702188664),(395,1108009767241474203),(396,62129319936073),(403,5192923330552536308345291025121442),(404,345767763238340089813754393815330480971926),(407,539803519761609985081052635269),(411,1144000075715780661),(413,3481969),(414,1148557009375109293),(417,42540427911503349861769561325069213852),(419,14610298723676822274079),(424,210015244214303),(425,12655038453846815596582),(428,5192923329041194566386265514852509),(429,348491184375773068282004798432564602019860),(431,1139500324043431977),(432,3416421),(433,9408965514402811355295),(434,105014904504479),(435,76473265944715673285705885),(436,631406246227570903356657623197),(444,105565263495192),(445,50780898629902535200915556),(450,74960817096355656603041912),(453,27038962371691805898150786875138827040799370395652),(454,267426484283635801780595769380),(455,20106601865395866815957688284654747654),(456,20106601865395866815957688284856090630),(460,887298196832829572),(461,896305396087570564),(462,14631461010),(463,15436906723),(469,2454419173021956398432334995709972),(471,18777495623495135274064481135053955081),(473,972890232943943813),(476,112163609419908),(477,125358017388676),(484,8228243265655498244148),(487,113263121064070),(488,5132063699064901740607317909872665),(490,4103490942106211058264768069271708048309108742),(492,111225344855152482161532969),(494,12581796416950347440148),(496,9445881522749001547966),(499,5132068672287477190466749028606100),(501,631425893006340754539971584148),(503,1878058226131181645),(507,136904701657199),(512,4058752127208774033430),(515,11601851324661553109617895771185518620421719736326),(516,12396716470724299653136),(517,314470926044014815278531067948),(518,138553096519884),(519,15053020595190753755202),(521,923326993851793540),(523,562163585951735065770319335086104370003972),(524,932334193106534532),(526,548917),(527,1035947774888738918),(528,119860593524899),(530,72846303802253867834663062),(531,56497321884579753891575669441143308408),(532,69826572509257),(538,77380587593330981109891228),(542,270245117116522516),(544,262470492037462823644113813510),(549,7140255034234717406742732618506246),(550,8458012414493703604840307800293382),(552,138550545940501),(553,1860056472676327497),(554,262470492037476332790977060868),(556,1144046262788169902),(559,1139536614974398660),(579,981897982156013608),(582,1144046262788145326),(588,27807802878564067291856908),(590,172881721430971722681461546602660012113924),(592,50581897207830),(593,315269567779880980),(600,1148522370530853014),(601,1878068120997552154),(604,22817447965),(605,16913473600),(608,9408830389920510238877),(620,57729259839517),(622,1148557009912176828),(623,5192928284428498056570341803933853),(629,77380661434359819338760350),(632,5152346106251919319964564960223254),(634,1080994217999302828),(636,2576145826153012237238283442495513),(652,633901773896662843122056077474),(654,32039965665502439602839556),(655,9408956492908697215096),(658,2832533601332530335124910177509136144834732182),(659,131404995559591),(663,1148550411634393254),(687,1139514621720789020),(688,1148550411634647238),(690,77380587633873822646468701),(691,9150233644884560453681),(692,62870599701049876713406600),(693,13134568226422474448932),(694,14093884465204995448865),(695,841831266974871994550360137748),(699,1639371844329504812),(700,9335119980315284979874),(711,1135039063399170220),(712,1144045712428294318),(713,2793793),(724,571992890830921759),(725,72846303815767965251657878),(736,1080995317645164718),(737,1144046262788087982),(738,7674552683927042113669),(740,14905446628856040955950),(743,1842008533156159492),(754,470474342577095557939710771341),(764,169882734575666),(767,130857387319462),(781,8412688188944011034756),(784,62128581582868),(785,9335047910077265846336),(786,77078356138432821441503394),(791,13134550211474074664996),(802,21103786620225480697445307646606786604),(814,172883715272957961835642991820336101752838),(818,344406633689511835010640628095389443211412),(821,633902378359608698477062373582),(824,1153061708313116862),(825,125355601207437),(831,193536998367264),(832,141295700803648),(838,5132046386645247897264060024201366),(839,508963388043558934),(840,1769950938648330244),(841,27917942816),(843,1751958533056086060),(844,1823994134176776196),(845,9445881522748464136256),(846,1842008532686258180),(847,24763924560),(848,1071983720075411622),(849,1387176309222187028),(850,1139536614974398628),(851,2940998),(852,279807093712908628154984661040),(856,3350793),(857,1071983718196191407),(858,594283460661206683532781674646),(859,1801471740275482642),(860,62129185718345),(861,1080962876816883733),(862,98966516727829),(863,262470492037476332793191841836),(864,32039965665502439132938244),(867,3449113),(869,3514649),(870,3547417),(871,314470321470415540720478142508),(872,3219739),(873,1026919681288339477),(875,5866749245605119295512),(876,1031448572972146821),(877,3547421),(879,3547423),(880,17614360255191490719705165482711916583),(881,1108010315654938774),(882,14094433995630073340026),(883,42041906563379013144303608042341171345),(884,9408965504507206557855),(886,1531349228101337141),(888,3984965149814424305732),(891,2892073),(892,3481897),(894,3547433),(895,1108012517094375559),(896,1783483730447679532),(898,1819512527466643500),(899,1842030525603495980),(900,1108012515215171750),(902,14942340130748496445506),(904,1391629878721429524),(907,3547445),(908,1040457421158785193),(909,10920940892388331790341),(912,1085469776657326242),(913,3350845),(914,1955489992997716795398),(916,3350847),(917,115461750888668854173556846),(923,3547457),(925,8412399911282416099352),(926,2150183033198643116711202311913476),(927,1148557009375428781),(928,62128581582918),(931,11363487112520941248532),(932,8120606749),(935,3449161),(936,3481929),(937,3514697),(939,9371972902526926135401),(940,9408843892471847182400),(941,272378244514577812723161440294),(942,229256362475570),(943,1148509175116120115),(944,27716804687),(945,756685010740740136),(946,1080989266169765993),(948,1026900988382969956),(951,1535763211088166944),(952,43984827621405),(954,3514709),(956,2810153),(958,9335174030111373131952),(960,1148555905367113890),(962,900800198816596040),(963,864771401797632064),(968,3514721),(969,549697972062271710891632468118),(971,1144034165945630846),(972,1080983771162443888),(975,13171484235866900856880),(976,3481957),(979,8120426521),(982,3481959),(984,8855337967673156640840),(987,32946918338680239438708780),(989,16912687144),(990,684627416702812184),(991,1589793210128039953),(992,1010274529158593919472804315198),(996,1031448572904898709),(997,50579615457302),(1000,227057339220018),(1001,1085493418036633764),(1002,881506399244266231986032812052),(1003,6641530456666758389782),(1006,3449209),(1007,1085493419445952713),(1008,193521630322705),(1011,59155838735741774401149933373771554837),(1012,126034354072493372836585513),(1013,1026930674324283433),(1014,51177427936563469212387987540404125700),(1015,51177427936563469212387987541813526534),(1016,1117012568181407864),(1017,3137877),(1018,127008761233574),(1025,1261043631872221204),(1026,1441187618913386521),(1027,127008761233577),(1030,8855193845888011018268),(1031,77380587633869427754893516),(1033,77380661285711337707307072),(1034,247610980067397176060280905734),(1041,9408947490108965511334),(1045,9372026945722454581353),(1046,548888),(1047,10330487447245501399045),(1052,8855193843688987762712),(1058,18777597050402363529304283675741339692),(1063,1540349833306996872),(1068,4169450606598893871121),(1071,414348759582031892),(1073,22817562677),(1083,1589806406616612896),(1088,8412526037911579992116),(1090,1148557009375518910),(1092,210015244230715),(1094,2398355975300804935697),(1096,1035937877538168884),(1098,9445881516151260635312),(1099,136905171460322),(1101,9408979020804116619421),(1103,4362510365),(1104,1035953266741813289),(1106,8855473082259450224692),(1107,7140254965628324767101411714547716),(1111,572017630178050079),(1113,193521630421024),(1118,8855464075059792781364),(1123,9445881522747994398879),(1130,9372026978707803414633),(1135,136124911159137433810166189934131753926662),(1141,9371972920119112179817),(1146,12654934852911363571780),(1151,1080989268317249641),(1153,1080990362527146085),(1154,544971293066657824),(1155,21103786620225480697436294949256937516),(1156,572019282063188041),(1158,1148550411634647209),(1160,1116972980930379896),(1162,12101573076290862874632),(1164,15975348768584749056008),(1168,3557007385),(1175,9076599821217180147862),(1181,9445818463005617758384),(1187,1030000268751014152664332255236),(1189,8855247895680609230900),(1193,262474421489111940856354586628),(1200,22952075337),(1201,22952075343),(1202,34154847944022551831978004),(1203,2892057),(1204,6383316631413488566420),(1205,1531363521752711221),(1206,3383639),(1207,2810185),(1208,11806208974137992675345),(1209,2810137),(1210,17593863946260),(1211,9445872502353862172873),(1212,3383679),(1213,62126769553425),(1214,8707854093673433071668),(1215,1441187618913386513),(1218,12544812889798481444884),(1219,3122248624633700582697980948341170265452068870),(1220,50582233055252),(1221,2793542),(1222,38387896287285699708518448),(1223,8458398706494355216313652370284564),(1225,479136350120220664212768081915829578743828),(1226,140754200355032),(1227,572024230268076064),(1228,1144000075715223573),(1229,76776124593445627868979326),(1231,107598235332395619991330857),(1233,5192923329041194458282832027730077),(1234,3416405),(1235,5192928284428498146635187190169624),(1236,414375150746861588),(1237,2576128482901765028581510140182532),(1238,4295295000),(1239,2150185505451501457220053019861015),(1241,21542600736),(1242,19647332235247982129446932),(1243,99510097608728),(1244,1153061709319864508),(1245,4685968426419525910560),(1246,19948382936384840604368900),(1247,57429843203460139597349006),(1248,8006697660043565269044),(1250,945882303675257345175426809886),(1251,3137905),(1252,13614192579538177507398),(1253,9445872508951536042172),(1256,1139536614974054512),(1258,34156139369258139397783584),(1259,414360306131959828),(1260,1153058410314932377),(1261,10268082216),(1262,85772174950428),(1263,1153058409308299417),(1264,3416373),(1266,9445872508949925167261),(1267,77380587633867216986079252),(1268,21103786607845173610217781228049162244),(1269,306273915075067924),(1270,172883881426462393359745216104148580507687),(1271,3837377684774584614932),(1272,8855464059666629992472),(1273,115463779539564121110781972),(1274,130857387475110),(1275,1391648023012311072),(1276,1153060607593250925),(1277,27984953364),(1278,2150190453584585897409895756611588),(1280,8120729620),(1281,3383655),(1282,210015244476478),(1284,19647258394216945212899348),(1285,9224371956933029240979),(1286,15237506058024618049606),(1288,6174277654),(1289,9445881522749001294014),(1290,279804976653788186213557207060),(1291,1441240395807162416),(1292,16710533144),(1293,1261030437330010129),(1294,2793769),(1296,86871619674145),(1297,6936846558870360396928064763772932),(1298,3449175),(1299,572024230469492806),(1300,2080579604),(1301,1441221704109391903),(1302,9408979025203304448222),(1305,348491184375815160963681863439700061397017),(1306,508929299559120913),(1307,107598124629397786098835497),(1308,1080973869852729385),(1309,1139536614974202029),(1310,414366904007229472),(1311,3434459056914465999022404522191074362720165908),(1312,107598235332395619655786537),(1314,6174588960),(1315,3514711),(1316,89464348029142593159110694),(1317,89464680070535919931039782),(1318,3837377668280769347604),(1319,1153054011731607725),(1320,11806425149670294888480),(1321,22818824389),(1322,2695465),(1323,34154847944035746575597576),(1324,13745371906056),(1326,186923755470921),(1327,98966515687445),(1328,193528072994848),(1329,1787965337157812228),(1330,6174588948),(1331,6174277652),(1332,32039854985041848588976134),(1334,103064911087296948547690516),(1335,3137893),(1336,50581897388057),(1337,14610298737421724516418),(1339,1157562008733728868),(1340,141303955308656),(1341,1720444884831707167),(1342,89464680070542517336350758),(1343,13577880060690827116592),(1345,1387137825643986969),(1346,1139536614974136484),(1349,1531349782555295764),(1351,210015244238899),(1353,18858147860),(1354,22817644612),(1355,1751936540138848260),(1356,27985149972),(1357,279796513545776008663348224020),(1358,2810165),(1359,257506036793998641153001570312),(1360,2801863),(1362,462838519510496423441706004650627793494037),(1363,1720444884832100455),(1364,3969686470582679748221268326546125840978395172),(1365,4685981958111746310182),(1366,1121523316177813670),(1367,631419243840446821342454792354),(1368,186923755315220),(1369,6174195732),(1370,1062975421308764229),(1372,15053052129185043718210),(1373,1837526928325197890),(1374,279807698323500495343442067494),(1375,15200626083974682902576),(1376,75564874335441879278280861),(1377,1108012517093662791),(1379,1035937876733272169),(1380,9445872513900143747260),(1382,9445881518900173889726),(1383,9445881522748665929948),(1385,5030552625516973389041000359534712),(1386,13208364209916567396390),(1388,66497856797758229383905413),(1389,594282856124500891624589729940),(1391,5192923328738667914020240177209492),(1398,4686017966014487330847),(1399,633902378211998707192077582498),(1400,77380587570812985120686244),(1402,11806425149670160670752),(1403,1657386792460812336),(1405,89464348038143194538647559),(1407,69825095778336),(1408,1117018059497611305),(1409,22817759300),(1410,23623065632),(1413,1153060607593251003),(1414,32038784983802034472189980),(1416,247610980104290664207699984388),(1417,981897982156210240),(1420,62871559003799854209179781),(1423,9445872508950126370961),(1426,1121528813870399695),(1427,1153060607526084765),(1431,103366241058964),(1432,33853944744784538091667500),(1433,33853944758301934177763377),(1435,2271892346101135253292025345753104),(1437,1153061709319749791),(1438,1603340298196131876),(1439,1139542110049312935),(1441,13208337187768711176199),(1442,1261030437799796741),(1444,1153060608667254845),(1445,38387564232378273170440240),(1447,2150158270771006118223683948429316),(1448,25636626539),(1452,14094897809210108141600),(1453,108312969494662),(1454,9076838520244573429910),(1455,1026940575633997924),(1456,89464348029139843910148101),(1458,257506036793989633953746812936),(1459,6896281739058151410905390025973766),(1461,14905446628855839596585),(1462,1108018014988288175),(1464,63473212927219888730776961222961381420),(1465,9335169515514481582200),(1466,1950081180787482629),(1470,9150670547930928717944),(1471,9445872508951535780027),(1472,1148557009912430780),(1473,56826647010269317434192541028481966086),(1474,360305564053569544),(1475,4624854909797813294788254985568404),(1476,9335178522162772680869),(1478,72845455265533977341075596),(1479,77380661420849022000029855),(1481,140204444623064),(1482,13208337187768711651407),(1483,108211847831768195333218336),(1484,16912916504),(1487,2793593),(1489,1148554810150936802),(1490,122608969900183),(1493,23622852637),(1494,9445872513900143747292),(1495,188574767890494),(1496,15680241429891131244592),(1497,9445818459157528420528),(1503,2793494),(1504,1107983376008601623),(1505,4362313748),(1507,1720444884228038718),(1508,1148544911861473446),(1510,8376949637234183890902692103962668),(1511,8855193826645483528232),(1512,14831321108),(1513,193519415730207),(1514,129757876101284),(1515,129757876101316),(1517,136905171460325),(1519,1148557009912316094),(1521,13134590746619634556964),(1522,8120721461),(1523,13577312602188096593959),(1524,1261043631469543444),(1526,306277763567206420),(1527,3375225),(1528,2629702),(1529,9076870067985174880457),(1530,1148544913740783817),(1531,991302),(1534,8449626707038980866180),(1537,9445881516149314142367),(1538,210015244632155),(1539,4685981939967388532768),(1540,9408979023553700946079),(1542,4501446939737518915604),(1543,1441187619047604255),(1545,633901773564436797811642835076),(1546,1139543212245663908),(1549,111225344864159681416273961),(1550,15680241429891399680048),(1551,252563344724350999821138575364),(1554,14832050244),(1555,8120746006),(1559,1148557009375502556),(1562,1787985130246430726),(1563,810740302977540228),(1565,1148515772655722646),(1566,8818579613908676976836),(1568,8707894651363075195048),(1569,76473745654667421699965096),(1572,127008962560169),(1575,981897982155882520),(1576,1080990362527146057),(1577,77380587633869427217891501),(1581,23622950944),(1582,15053020588592878321684),(1583,1080990362929848399),(1584,9150292209824074612856),(1585,1085498366040055973),(1586,16912818200),(1587,178283313818643190094904737796),(1588,178283314408939000453610389508),(1589,13577312605488242303024),(1590,6107168788),(1591,136905774579814),(1595,9335047910074916995096),(1596,1477237857684365380),(1597,9224434989731129565208),(1599,11363649242107862130708),(1600,8744747577974843482260),(1601,17594266624020),(1602,35736208482324),(1605,123323420617485105393844256),(1608,2150187984958800258232302042628102),(1613,1630329),(1614,13355901049),(1615,1328598175166021636),(1618,8707894651362471149736),(1620,193521630543945),(1625,12544925518283012612284),(1626,2292182188181463838263381710028846),(1628,89464348029149190027550728),(1629,1720444884832018511),(1631,111225861386504544165945392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c5c4fd84fb059d 0x23e20bec7830ef6 0x7be016807905fa 0x187c50082f911e1) (w 0x33c0f788f70a76 0x23440ba88ef020e 0x1e401688f90036 0xd0a0a7c14f063a)) (q (w 0xee4219843906b2 0x13cc60a8509038a 0x23dc47788f10af6 0xf4c2a9854d0a82) (w 0x5d608188b91116 0x7be44589a30c45 0x1a6c107c5830525 0x22e429a88f10b5a))) (q (q (w 0x6c0a788fd0206 0x9c603c802d11f2 0x31c435875902dd 0x21343bb87d30d9a) (w 0x279c0f784950356 0x204c2bd8ac90986 0x41c067827111de 0x40c45c88d10b8e)) (q (w 0x53c47e863111da 0xb447c801b02ea 0xcc41140c780f2 0x117a083c6130442) (w 0x122c589816f8762 0x41c0f7c2bd0c16 0xa5c3c381c117ea 0x23c40f1861309e6)))) (q (q (q (w 0x23dc2a3853b11de 0x53c47e8631018e 0x40c45c817511da 0x1e447c801b1116) (w 0x8042f740c7805a 0x2c4c23d85af02da 0x3244268b2713ca 0x21623d80848207)) (q (w 0x2c4c24085810be1 0x18cc31a8721010a 0x2e7c24a40859116 0x40c32984c3029f) (w 0x14d44788085136e 0x23b4063854f1172 0xb447c801b0a9a 0x2ac2af408580f2))) (q (q (w 0x153406388e9010a 0xb447c801b0a6a 0x11ec2f3408580f2 0x18cc1108b130b62) (w 0x15ec4458ac916fe 0x17a41f686b28207 0x40c15885b10bce 0x13cc51d85090762)) (q (w 0x15642a188ed11e2 0x822081c57b1116 0x17a42f88b3f07ea 0xcc42a0828b11da) (w 0x13cc56488f10562 0x70c13c850b0c02 0x23bc2bd81031172 0x23e400d888b010a))))) (q (q (q (q (w 0x216063802d00f2 0x88401985bd0a55 0x17ec31986351626 0x309432940339116) (w 0x2a1401987190742 0xce27981c30d4a 0xcc2af80c91401 0x23c438c83a1136e)) (q (w 0x151c29d88b911de 0x31c04288f70aaa 0xb403c88f90036 0x6c2a789ac8067) (w 0x153c0ae408591f2 0x21400d853511e2 0x23e400d85470d02 0x1e44688033005a))) (q (q (w 0x1140d7872a810b 0x126c24f84c30992 0xe841a084911606 0x32944d2896d12f2) (w 0x1f6c3ec884d0a12 0x23c430f80ab09e6 0x23a40f585590a86 0xb447c801b11e6)) (q (w 0x1e404288ef0af6 0x2ae01985c70d02 0xb447c818d1359 0x171c340808511a2) (w 0x31e03c80ab0066 0xd9c2d8828b0bd5 0x7141dc84390866 0x13cc0e08c150a12)))) (q (q (q (w 0x150426c88f1109a 0x2ac45c80c707a6 0x23e400d888b0af6 0x21447788d1005a) (w 0x196434540ab80f2 0x41c0f78786818f 0x18c430981e317ea 0xa5c0e080c711fa)) (q (w 0x22e447688f109e6 0x23dc2aa85530a76 0x222c04288ef0156 0xb403c88f90036) (w 0x3cc3f140338066 0xde430f8a01010b 0x15ec27985090742 0x150c47788f711e2))) (q (q (w 0x6c479854f0aaa 0xcc016807911f2 0xcc17288b8805b 0x2c2a016c079005a) (w 0x16c42d7822118ee 0x18045924033904a 0x1e632b865118ee 0x19043f883cb064d)) (q (w 0x28a055c8ad0c66 0x20a051c657099e 0x2e042d680c78b06 0x277c41288410207) (w 0x314078840682bb 0x299c5088a45069e 0xb7414f8a211042 0x130c63b816d05be)))))) (q (q (q (q (q (w 0x225c30086070ca6 0x20dc41685130066 0xb444f881f104a 0x160c03c403393be) (w 0x20a444f881f0066 0x194a019c02d13be 0x8843f88635099e 0x279445685b10b5e)) (q (w 0x2ae2fd80aa80f3 0x1714515808b10f5 0xffc3bb83bb0e6e 0x95c1508073084e) (w 0x17bc0b683cb04d6 0x194c2678b7d0fe2 0xdcc2c180790156 0x21744f280a313ca))) (q (q (w 0x238c41e802d113e 0x31c4dc40338066 0x574456895d0b5a 0x108411040338066) (w 0x18d444b85b10b5e 0x16042c186010c66 0xd9416d829e80f3 0x3ac0208869084a)) (q (w 0x28440678a5f01c6 0x1e432984c314ce 0x10601681850b06 0x18a444b8595132d) (w 0x195c32884c30c02 0x10601681850082 0x279432b80ab0ca5 0x2484533885d0986)))) (q (q (q (w 0x238c067802d030a 0x16bc3cb40a38082 0xd9414f40ab8b5a 0x6a4041887f018f) (w 0x57626780ab112e 0x21840bac5ad0105 0xaac191815d108e 0x3ac38b8a83059e)) (q (w 0x125442f877701c6 0xb40c281b3019e 0x5d4473415d8986 0x194c0ae818d910e) (w 0x1e62c1858100f2 0x1b3458f830d1039 0x2ac3bb82210902 0x33c44b84950b62))) (q (q (w 0x130c30086330c6a 0x195c32888b511ce 0x217a03cc0791702 0x21ec26180eb02e2) (w 0x33c31881510ca6 0x28c03c88e312ba 0x882019c02d0066 0x3ec25440798b06)) (q (w 0x57617a88308147 0x28e49289950146 0x40c49b40338066 0x22644ef88330082) (w 0xffa019c0331266 0x21fc242842500be 0x2192020c175103a 0x69c0d288b51876))))) (q (q (q (q (w 0x15407183a10082 0x200c0858105092e 0x1c543658775061a 0x6140d980cf059e) (w 0x81a020c18d005a 0x16b405588e70c66 0x297c2f885e90902 0x1042c183410462)) (q (w 0x84c2b74041863a 0x1e4424d8b5110c6 0x1c544b689790eea 0x33c16789750e1e) (w 0x38c346405f8366 0x2f0c4ba88691096 0x221c0168185190a 0x9ac1f885ee8157))) (q (q (w 0x16c40f2838313ea 0x297c07982470e6a 0x40e0168185063a 0x2f0c05583411095) (w 0x17c44388dd0206 0x10418e802d030a 0xfc42974041932a 0x2002055ca4f05ba)) (q (w 0x9ac148873712fe 0xfc424d877d0f06 0x16c40f289f5077a 0x20a444f881f048e) (w 0x277c4ca8041104a 0x17a020c31d005a 0x5444ae805f830a 0x1c54365880310f6)))) (q (q (q (w 0x6cc01680cf059e 0x160c11885e88207 0x22b42d6808302a3 0xd0407a85aa82e3) (w 0x16a442e887b048e 0x22b418e802d113e 0x20f40b8895d02eb 0xc7402088e30206)) (q (w 0x91c1a085aa8083 0x25d4429887101c6 0x20cc0c28bc3190a 0x24cc44c89df0da6) (w 0xce01680330082 0x28a020c2f50951 0x169c4dd40338066 0x1a645b581d70e0a))) (q (q (w 0x39c2b78497075a 0xc8418f83dd01da 0x33c02f818512ea 0xa7a051c90f1292) (w 0x79416d82210c6a 0x40e07a8365084a 0x6362f085b106cd 0x119420c807b0121)) (q (w 0xb843f881e70796 0xae418a8123024e 0x1ee30b88ad0442 0xf3400c8a0b1221) (w 0x5b44fa86990fe2 0x1ec12181e50e0a 0x252431e85e30b02 0x2db203dc683121e))))))) (q (q (q (q (q (q (w 0x185c32a83670c02 0x50c03d81488123 0xef45f880e480f7 0x44c0c984031032) (w 0x2442f1807b0222 0x3c407784c3031a 0xc8418f8a6701c6 0xd3c2d4817902a6)) (q (w 0x36c081887b0552 0x2174456890f1292 0x2574051883d113e 0x1a0c01689330cf2) (w 0x28ac12a811a80f7 0x2dac38286d5115e 0x2bfc0788699000e 0x5e40a98321063e))) (q (q (w 0x35c44f834f0b52 0x40c43d4111818a 0x243c4a4807b0222 0x20f444f885d115a) (w 0x24cc33c895d0146 0x1fc203dc683005a 0x50c0a481210102 0x61c5e8408196e6)) (q (w 0xa6411988190292 0x20423d85af0bd6 0x7c2081c5830312 0x26945158497075a) (w 0x1ffc3fb87370dbe 0x130c32a862914f6 0x299c18f80f101de 0x16a40bc815315fe)))) (q (q (q (w 0x2524081887b069e 0xb444f885d121e 0x307a077c5830446 0x291450880f1808a) (w 0x20640a481870986 0x16bc2f582990466 0x624040844708f6 0x35c062811110f6)) (q (w 0x243c4a4851301de 0x20f444f885d124a 0x36c2c1802d0146 0x227c42e892500f6) (w 0x19e44ae80a3107a 0x1ee341802d1266 0x1c608e80710709 0xcc341807b11c5))) (q (q (w 0x2574051883d02ea 0x1a0c33c88e31266 0x2fca019c02d0066 0x95c2f4407b8b5e) (w 0x36e54782cc8147 0x2aec077c47909c9 0x4144b185cf0ed6 0x1e2c1d683a9061a)) (q (w 0x263c4f786c50ef6 0x6140d9853909de 0x210449b8943019e 0x40e0168951122e) (w 0x1084089c19f0441 0x2cec1b78c0909ae 0xe7208dc9e50c62 0xb64142860b0026))))) (q (q (q (q (w 0x1844267811b09d6 0x160c34186310ca6 0xb6430541239702 0x134c25a84b717be) (w 0x18c4329812309ba 0x171c30882f50206 0x40e0198683073e 0xa1426984b517bd)) (q (w 0x137432985830246 0x221c47386311702 0x1a0c019839f0206 0x125408881dc8207) (w 0x25b43ba8099093e 0x1e943ce87a30dfa 0x2002091ca71105a 0x265c11081870532))) (q (q (w 0x18a431a85950b6e 0x15c432885e70be2 0x11ec09981230a02 0x31dc29c84ef0366) (w 0x20cc41b8825103e 0x1a0c2618a71106a 0x5a0a1c02d113e 0x11ec24284e90f7e)) (q (w 0x95c2f7401788ce 0x8841b282e104c2 0x111c536856e82a7 0x228c44e84210a72) (w 0xd6a0bac0cf111e 0x1afc29c86cf078a 0x90c439886d10ea 0x5c0ba822102a6)))) (q (q (q (w 0x25d463684c901c6 0x32145388321063e 0xb4067805f030a 0x126c28d865a82eb) (w 0x9ac4b68979071a 0x16dc28085ef0f3a 0x14e4277822108f6 0x5d441a8825189e)) (q (w 0x54c43841758366 0x2d7c64280e308f6 0x24043698833015e 0x18cc31a81751132) (w 0x160c2c086050c52 0x50c32b86530ae2 0x189c016889f0952 0xcc341861105ea))) (q (q (w 0x7b43e041438206 0x3fc34c86fd12f2 0x1e2406080ed0b9e 0x29141d683a90f2a) (w 0x1bc42738a671422 0x194432985710986 0x1ada0bac02d030a 0x25e400387c10612)) (q (w 0x3b42e783ef0eba 0x1e2c3c480c1019a 0x139c5338a11148a 0x38c0a9418d89de) (w 0x32144ba801710d2 0x13fa00bc185110e 0x5c079848f0f46 0x195c2b885830b02)))))) (q (q (q (q (q (w 0x18cc31a818d0986 0x6140ba86050c52 0x1a0c01686111432 0x13bc29c88d311ba) (w 0x50c46d88d711b2 0x137a00bc0330206 0x21044d388250682 0x19344f380cf0d7a)) (q (w 0x1dd425c88548207 0xb3c2da8715048e 0x250c44e80cf0106 0x20a0a1c31d106a) (w 0x209412381758b6a 0xb3c06786bd1082 0x13bc28087a50e2e 0x15c42c181430a72))) (q (q (w 0x193a0a1c1b3063a 0x15bc08241038206 0x25b4365877512c6 0x614167870f0e2a) (w 0x245c4a18841019e 0x50c081863112a2 0x40e016831d0366 0x1d9c04a896301dd)) (q (w 0x8c4150877b0f16 0x132c2f882270322 0x12042c080ed01ce 0x2d7c4ba88530846) (w 0x302426a84d7048e 0x61464288711676 0x240449b88330da6 0x40c495892d1132)))) (q (q (q (w 0xdcc31382f50952 0xb418e86830b8e 0xd040ba40ef8c22 0x14e42b54103848e) (w 0x1c4c2b887a10287 0x5d60d982cf13ce 0x3be00b803301dd 0x13140c6c9530935)) (q (w 0x1e74091896d0992 0x179a091c0c501ae 0x193c63b847b0b6e 0x5d409181430ae2) (w 0x207c41b882d0366 0x14e4016889f00be 0x1be404c89bc8323 0x1c4c1d682af12da))) (q (q (w 0x4044f78c0d0e1e 0x20b40d985a9059e 0x28a0cfc02d00be 0xa4458c40a384c2) (w 0x5ac0c38801090a 0x3e407b8a110f7a 0x123c05182e101c6 0x190c0cf81231482)) (q (w 0xd940c886050c52 0x14e427782470682 0x20dc412881f1042 0x1a0c17a8831106a) (w 0x6cc2d4889f0c22 0xb418e805f105a 0x89c36289868323 0x2bc0c280ed01ce))))) (q (q (q (q (w 0x240417a88330da6 0x227c0c8892b125a 0xcc077802d063a 0x102459b40ef802e) (w 0x86c272842b0ed6 0xc345a2812d12c6 0x1b3436d896d0f16 0x12543bb876d134a)) (q (w 0x1f5c35e84cb01ce 0xc742e381031096 0x61446988dd110e 0x1eb45cb412d805a) (w 0x288c53987890efe 0x27ba0c8ca63082e 0x13240c881b5075a 0x31b453380ed01ce))) (q (q (w 0x646277853912ea 0x27f434c83c70a41 0xe0c1a4827716d6 0x3cc39a87af06fe) (w 0x239c0c880c1019a 0xbd450c8185025a 0x237418e8683005a 0x236c277853911a6)) (q (w 0xcc00b80ef11b2 0x16cc189866e802f 0x160c2c08083050a 0x18c445689b90ca6) (w 0x2cea077c6150cf2 0x5c077412d8a3e 0x217406a843c835f 0x22b40d7831d0206)))) (q (q (q (w 0x5c47189330366 0x6be00b895d0cf2 0x3b4264877b1705 0x29c44c789ef18da) (w 0xb4067818512ea 0x6d627785390366 0x13143d08b310285 0xabc16689d70e26)) (q (w 0xeb4190831f0492 0x13bc0d989ef0752 0x27e40a141c58a72 0x1c4c4eb87a10986) (w 0x7140cf82cf0bea 0x1dec3d48b4312c6 0x6cc4c781010dea 0xb40da84ef0a72))) (q (q (w 0x1143538b428203 0x2dac3ad419f83ba 0x39c36789fd0d32 0x31b4190831f01da) (w 0xeb40c2805f12ea 0x13bc0d989ef0752 0x131459841b58a72 0x26941b087d5092a)) (q (w 0x1140e286f513c2 0x27bc1d4849b12c6 0xc8429c84ef0366 0xabc54b41c5805a) (w 0x1eb416687b51686 0x1dec3bf87170616 0x13bc29c81b30f06 0x18e0c3806283c7)))))))) (q (q (q (q (q (q (q (w 0x2ccc3588cb90706 0x50c3158abb1662 0x1e843978c0d13ae 0x1c4c4f082af0df2) (w 0x1142d482cf137a 0x78c24d8963038a 0x6cc4f783a9075a 0xb40da853909de)) (q (w 0x1b3c2008b30836b 0xb3c3a387d5063e 0x1dec262871706c2 0x6d424f8ab30f06) (w 0x6cc01689ef0752 0x45a0dac4ef0a72 0x28143b383490da2 0x2cdc23c862b0966))) (q (q (w 0x1e243fe84e3172a 0x25b452381870f5a 0x127c508877b0efe 0x29040cf83a9091e) (w 0x35c06281230222 0xb444f81b5019e 0x6cc48789490b8e 0x238c0d784ef0a72)) (q (w 0xcc00b893f1266 0xce11785f0802f 0x45e652850b07e6 0x17ec2fe8c411591) (w 0x1e4a091c6830af6 0x20042db84610532 0x288463b85e70be2 0x119c412816b030e)))) (q (q (q (w 0x29c4273881f01c6 0xb444f849f09c6 0x25b417a86830af6 0x12544d2878b0eda) (w 0x14220d7cc430986 0x6bc00b4117822e 0x2b242db8246835f 0x45c23d86010bce)) (q (w 0x1af4418882518ee 0x15ec17a81af019e 0x1a0c09186271886 0x2e3c12341af802e) (w 0x7162bd86311372 0x78e016818517a1 0x28c5088bc11479 0xc740f18a5f048e))) (q (q (w 0x180430381851592 0x221c46b8829022e 0x48c31381af1382 0xb43418c430986) (w 0x254a0d7c0170af6 0x26a425682af0856 0x134c5f684991312 0x5fc28887d30742)) (q (w 0x21740d581b1127e 0x279c261831d02e2 0x18c456789b90206 0x22b448789490af6) (w 0xcc28541e3805a 0x133c3008b7d194a 0xce2bd86570ca2 0xd9417080f505fd))))) (q (q (q (q (w 0x28c43d85fd0c0e 0xd0412385a9194a 0x227c42e8033063a 0xb41b981e312ba) (w 0x78e47188ad0af6 0x7b6652822f0a15 0x21ec1b280f505c1 0x25742fe86070b52)) (q (w 0x91c0818ca50146 0x2174019831d0682 0x78c06780d5107a 0x238c456857b005a) (w 0xce00b81af124a 0x28e31984cf0ca9 0x181c11083650635 0x7b41488299026e))) (q (q (w 0x22c03980a50142 0x5e441e881910f6 0x29c43f8816b030e 0x130c31f84d114ce) (w 0x28c5be88e3115a 0x1d43b641378af6 0xe8463184970b2a 0x18a465285090a16)) (q (w 0x2df409b86550c02 0x19e44ae857b0146 0xdcc07d82fe80eb 0x17ac0908b7c826f) (w 0x95c12f8261137e 0x20f407a82e103c7 0x17f43038365026e 0x91c2d48ca510f6)))) (q (q (q (w 0x15ec03a831d0682 0x257444f885d115a 0x1d6471802d0cf2 0xe6416e806b00a5) (w 0x118c230811d02ce 0x204631896908ba 0x3294284850b005e 0x2df40c480f5115a)) (q (w 0x17aa040c57b0146 0x8842db81ef84ae 0x7c61b282e11582 0x1440ee8bbf084d) (w 0x20f40f4803900d6 0x19843f9842680a3 0x1ae4ae85950b22 0x2064018859301c9))) (q (q (w 0x17ac63182990a22 0x1c40b140318af6 0xc4231846100d6 0x85c02882e1068a) (w 0x195426887f103e2 0x17f4300860709e6 0x15ec0518b7d0102 0x3d406b80bd115a)) (q (w 0x2174067883d0312 0x1d4088887b113e 0x243c471867912ba 0x1992018c02d1292) (w 0x32941b285fd03c6 0xc43258341048e 0x20f443d80f50312 0x1d405e80cf0222)))))) (q (q (q (q (q (w 0x22b448789490af6 0x19e44ae889f10ba 0x249401988e3005a 0x42a00bc017035e) (w 0x25435686cd00ca 0x12e41508a970eee 0x279c42482310376 0x12042c082470be2)) (q (w 0x121c07680e709ba 0x302426a84d712ea 0x18c451488671676 0x33c45d888306e6) (w 0x18443138069030a 0xc601688bf0d06 0x18d4243847b02a5 0x160c44186050c66))) (q (q (w 0x2a744b140338b02 0x14606789af0596 0xeb40dc817d1445 0x17d40a9865d07f2) (w 0x38c63680510556 0x33c0c2897501da 0x1960168a710992 0xccc03285ab1185)) (q (w 0xcc329831d048e 0x22ec44188c50b06 0x3214433889f1092 0x33c0c2897501c6) (w 0xce0168a710986 0xd045b680651185 0x180431a831d048e 0x130c019864f0cae)))) (q (q (q (w 0x3214538884910ce 0x33c01888cf113e 0xb4308862700d2 0x1a0c45d8883118a) (w 0xc646088b7117e 0x130c3138a7100d1 0x1a0c0188c430246 0xb400b88cb116e)) (q (w 0x18440208626802f 0x5c019c3d30063 0x2db411040418d06 0x2d9a032c6010c6a) (w 0x1d4c3ba8c7903f2 0x1a82035c3a50aa2 0x11c40e883e5077a 0x1ee45b585771492))) (q (q (w 0x16bc04c80050d32 0x1dcc3f8896d0ea2 0x195c52e84cf0eda 0x35c2e389e50fce) (w 0x27406a885d018a 0x267c49f84ed0df6 0x6dc2a885070ae2 0x17dc164831f063a)) (q (w 0x1c541d287a3146e 0x6cc4a4890f00d6 0x25bc63c4071805a 0x196c04985a70186) (w 0x6dc038867912ba 0x28dc4cf85f70be6 0x1ac3fe87150f46 0x154448789490b8e))))) (q (q (q (q (w 0x27406280d7074a 0x304c21a4071805a 0x142c0f68237006e 0x15ec2798ca50a12) (w 0xb84148820280eb 0x11fc2ca83450bda 0x1fc432d865f022a 0x27943fe80f51032)) (q (w 0x20f40b5818710f6 0x2914088885d148e 0x227c24d80bd019e 0x18cc261895d14ca) (w 0x26e42fd86050c52 0x25240168ac91396 0x1c4499857b121e 0x24fc1e083d3094e))) (q (q (w 0x119c5c688188103 0x4f452284e3030e 0x45204ac4c30272 0x33c015883d01ea) (w 0x2bc401081cd017a 0x27ea015c57b11c6 0x1d443bd89a5154a 0x62441e40c38efe)) (q (w 0xe84010802b019e 0x16a443d80950186 0xd04123810312ba 0x26943c484b910ba) (w 0x1e0c3bd896d0e2e 0x22b4487894912c2 0xf042a284a7005a 0x1d4040831d127e)))) (q (q (q (w 0x232c1e980711266 0x8600b804111c6 0x3141e183bf0d81 0x125c248849b01ae) (w 0x1fdc3fc89a5144a 0x13442f585950e56 0xe8401b83b90866 0x142428581ed0682)) (q (w 0x15ec1e984f3194a 0x58403e83648057 0x19c20c811d027e 0x3d404581150b8a) (w 0x20f4233887b1032 0x2f4088816b030e 0x291453884e30fe2 0x252426184d114ca))) (q (q (w 0x227c42e88ad121e 0x13145b84037805a 0x19e53287470992 0x6240a48027186d) (w 0x20f41d080f50a1e 0x19c05e80cf154a 0x168c2d28a7b10f6 0x195439586010c52)) (q (w 0x129c2bd80a3006e 0x1c5c1e0854507a6 0x1d443bd89a50f06 0x1ff44b687890efe) (w 0xac49f8961148e 0x24cc016889f10ba 0x243c47188cb00e2 0x8433c895d1292))))))) (q (q (q (q (q (q (w 0x32ea013c0170082 0xde03382cb0bea 0x206404485e51719 0x3d40c4818708ce) (w 0x123c41e8a4509c6 0x21ec1b28037019e 0x91c2d480c30486 0x1ff4013831d0682)) (q (w 0x25b452387170f12 0x15141e089610f06 0x227c42e802b127e 0x2524010867912ba) (w 0x24cc01688ad121e 0x5c47188cb00e2 0x1d1c3f740178082 0x29b2013c7170043))) (q (q (w 0xae4ac89370a96 0x24a44ef8a711081 0x14142238244806f 0x152c2fb82af0f32) (w 0x1e840d98a6d13ae 0x1061ca84950ee6 0x246c4ef8a711065 0x2e042b8804100cf)) (q (w 0xb45598045006e 0xde24a898b0a26 0x1db44bc856d14cd 0x10616789d7092a) (w 0x12543bb87170366 0xdc033802d00e3 0x277c4204037805a 0x277c3c240759252)))) (q (q (q (w 0x3400a8011189e 0x1aec5108a50801b 0x21bc1418c0e8023 0x4600889df1246) (w 0x25b424d80f1093d 0x28b426b80110e5a 0x1d450985b9068a 0x20b43078513005a)) (q (w 0x277c3694011888e 0xf463340819236 0x61c37e8a7d03fa 0x20b424d8a450f06) (w 0x2562a582830366 0x1145258779093d 0xa0c04a8c1f008e 0x277c41d4047905a))) (q (q (w 0x20402380c39246 0x35c062800d088e 0x36289802d019e 0x277c14188051065) (w 0xb3c0d9891b1262 0x1ddc18e87370e2e 0xb40068495006e 0x245c4a88224801b)) (q (w 0x24f201bc9591286 0x15c428081430a96 0xc7c2fb80371702 0x1bf40d982cf13ae) (w 0x1c5c3a387730f42 0x2cea01bc4950eee 0x2d7c49b887109ae 0x4145a280e7006e))))) (q (q (q (q (w 0x1b3401681851452 0x24f2072c4950eee 0xdc099854b0a72 0xde0d989d7055e) (w 0x24dc419860d13b1 0xb407280371236 0x1ddc38b804081cb 0x30144f64041892a)) (q (w 0x165c2398aa701a2 0x6cc498892b0a7e 0xe545a884e30082 0x1db44bc80e514ca) (w 0x1c5c3a389a50f16 0x39601684950eee 0x148412183c70fdd 0x24ac4fe82470a7e))) (q (q (w 0x24b444c89011262 0x6cc2fb82af055a 0xc7416782cb0362 0x1c5c501874701ca) (w 0xb424a87770eda 0x31bc4ec883481cb 0xbd441d40f1923a 0x48e17a88408223)) (q (w 0x319c48c413f819e 0xe3442c87a503aa 0x4fc5c085710286 0x14e427781110506) (w 0x31406b802d01e2 0x3c60d980cf105a 0x7f20b1c2f51069 0x67c633849f0ef2)))) (q (q (q (w 0x25445781df078e 0x13bc08882830b2e 0x31406b81630a72 0x67e0d980cf105a) (w 0x1b4a078c02d01e2 0x3c607881af85ea 0x284a0dbc0cf02c5 0x313c41281b9850a)) (q (w 0x4fc30682f5019e 0x3407280f10682 0x5c26184cf09a2 0x1cc23e80a083c7) (w 0x77c4388811011e 0x91c29f85970b52 0x24c45af86d31256 0x78c0cf891b1132))) (q (q (w 0x3c418e8139027a 0x133c268800d01ca 0x23e01680170986 0x195c26e85710055) (w 0x20c2dd82468057 0x6cc44c893701cb 0x3c618e8341059e 0x194c01586330019)) (q (w 0x12543bb871701e2 0x340388066801b 0x1f1453f400d805a 0x152c4c788970057) (w 0x180431889590506 0x4e632b86530ae2 0x256403a81851429 0x28a44638878827b)))))) (q (q (q (q (q (w 0x78e45480c3048e 0x152c50a84e107b1 0x193c2b881e303db 0x4e418e813d0c62) (w 0x3c4389833b005a 0x21c2078c02d0272 0x194c5148247118e 0x24dc4ef86311066)) (q (w 0x3c6078891b1132 0x242c3cc844704dd 0x4f60768513128a 0x158c2ce88630add) (w 0x78e2a58a3314da 0x8840f8c36516b9 0x22a443c813d0b1a 0x28a44ba80e303c6))) (q (q (w 0x15c4307802d030a 0x126c57b83d4827b 0x1bd43bd87c50132 0x30c141854b131e) (w 0x1324262813d105a 0x15c40d9802d0a26 0x194c30286330c6a 0x138465f413d8cae)) (q (w 0xa0c2a58a151922 0x127c5a880c3008a 0x144c262805f0936 0x1dd443184970752) (w 0x1c544b689790676 0xc74167870f0e26 0x4f601681b3027a 0x1b344d28b450585)))) (q (q (q (w 0x1b920f1c7ff0fee 0x237a100c6010c52 0x78c1008653063a 0x61405780ed01ce) (w 0x24c44ef82831066 0x3c409e891b1202 0x4a40168017001a 0xc74037400d811e)) (q (w 0x6cc24a80370eee 0x1f44157828c806f 0x50c1c6879d03aa 0x2544141853f09de) (w 0x18c44ac8943122e 0x195c32985710c52 0x2102037c1b3005a 0x256450a82f5030a))) (q (q (w 0x15c40f6893c81e3 0x3c4318864f02ea 0xb3c389833b006e 0xdc037831d0366) (w 0x11424f4037805a 0x1d1c3f7806f8936 0x1f3c3e1871712da 0xdc41f085950bae)) (q (w 0x1054121866b09b6 0xc7412385710822 0x1834329864f101e 0x24dc141853f0c62) (w 0x226448089311256 0x3c60168037125a 0x251448581011279 0x2bdc55383d48203))))) (q (q (q (q (w 0x1fdc43180990936 0x29b437a877b0f8a 0x404141854b131e 0x6cc01684c9098a) (w 0x5d63e285d68203 0x15c4314810100e1 0x1c601686570ca6 0xf642ee8c5f1969)) (q (w 0xdf42708349069a 0x444141854b142a 0x25e4262805f16a2 0x1cbc389833b0e1e) (w 0x1dd424a886313c2 0xc740d982cf0e2a 0x2632038c02d00e2 0x195c32985710c52))) (q (q (w 0x11438b87ee8203 0x29945598777035a 0x1cf20f6c4950082 0x25b40fe802512c6) (w 0x1f0c02a86fd13f6 0x175c05087cf0f8a 0x203c2b88443086e 0xa0c480892d0c9e)) (q (w 0x14fc2cb81df1022 0x9a012c931005a 0x196c51387ff078e 0x132426280250c52) (w 0x91c121808903da 0x20440c58101063a 0x165c45781df10e2 0x24c449582830a7e)))) (q (q (q (w 0x1c449688991202 0xb400b800d01e2 0x5640a0400d811e 0xf8451684db02be) (w 0x69c0d4813a804b 0x942dd82470026 0x193c40784150886 0x4403a86310ca6)) (q (w 0x262008c60f017a 0x9e00286fd12da 0x1f9c55d87a50f3a 0x4042b1859d008e) (w 0x33c41680c501ae 0xb42a582830366 0x167434f85dc80eb 0x152c141804708da))) (q (q (w 0x3c6392849e808f 0x1fa437a877b0132 0xc742d48047091e 0x6cc2a5801100ea) (w 0xb428980810186 0x4606280d7019e 0x50c01283610055 0x15c420884150886)) (q (w 0x18c4306864f101e 0x6cc05e81b7027e 0x33c088854b0506 0x23c0068011005a) (w 0xae00681af002e 0xa0c03a85970201 0x319a03ac54b005a 0x1e2c04c81fd0fc2))))))))) (q (q (q (q (q (q (q (w 0xc743f486f50ef6 0x20b406280d700ea 0xb414181b3019e 0x67c24781110a96) (w 0xac0d7802d019e 0x5c047800d0022 0x194c1a080e4801b 0x2e042b88a6c8023)) (q (w 0xc8c42d88610a96 0x1c5c0d982cf063a 0x5fc1c1402b8eee 0x24c442982830646) (w 0xae3bb87370056 0x207a03ac4b910b5 0x2854428818513be 0x130c09c831d0972))) (q (q (w 0xb40158075092a 0x1d6016802b0dda 0x6cc02084c30279 0x132c0334081805a) (w 0x5c03a808110a6 0xda033c00d005a 0xac24a86ed0986 0x130c0384037805a)) (q (w 0xb401b81b30082 0xdc44f8852806f 0x3400b802d00ce 0xdc17a86bc806f) (w 0x15c40ba400d801a 0xde2a58657131e 0x2f8a033c0e7044d 0x2f4400840718f3e)))) (q (q (q (w 0x1c22008c8830c62 0x79424d82e1077a 0xd04123817d06ca 0x11b42744075863a) (w 0x1ff44d287910ade 0x1d432982010fee 0x25d443384c301c6 0x233c64284f914ce)) (q (w 0x277c41381850022 0x22ec44188c50c1e 0x9843af4011805a 0x25d42e080e304ea) (w 0x2cec1b784d707c2 0x23140c28a2910ce 0x230c299802d1176 0x206467860d1192))) (q (q (w 0x204047c2f5104d 0x22fc46488c10022 0x20427c808e8103 0x22fc00888c30a66) (w 0xb446088bb118a 0x2f0c42440119192 0x23a008c02d0022 0x340088081819e)) (q (w 0x22c3cb400d802e 0x8d40a2809f0242 0x460c584f500fa 0x29c050825b0545) (w 0x44241807f0b1a 0x1f40bd40118316 0x62c22c8221091a 0x294241879680fb))))) (q (q (q (q (w 0x1f4133825d0b7a 0x19543008635112e 0x22d40c580110146 0x27e641887e80fb) (w 0xa3415785f91505 0x19544a1862909de 0x130c04f801100fa 0x15c02e881d14e2)) (q (w 0x28545b2831d00aa 0x245c4948373030a 0x152c016828312a2 0x29e453b81230366) (w 0x111c28e40118cee 0x48407087990032 0x320412081450166 0x251426180fb09ea))) (q (q (w 0x15ba03ec58d1216 0x1fdc24689a5088e 0x19543008201112e 0x24c4261821700fa) (w 0xca203ec90b128a 0xd9a052c3650c0e 0x31c170863d03ca 0x1f41b280a7814a)) (q (w 0x183c07184c30cee 0x11bc274407d9152 0x1b341a687950d7e 0x62c40b830d111a) (w 0xc74190831f00fa 0x2514485887900be 0x31b44ba8c851262 0xb453884c9030a)))) (q (q (q (w 0x2d445378b3c80bf 0xe4c1cb89ee80fb 0x6cc2a5807d09f2 0x48419780e08187) (w 0x8d412081450166 0x31a059c18b0b1a 0x1b9c32a80b3014a 0x21c418e80e18316)) (q (w 0x78c408820111be 0x28d406188991202 0x19dc307805f0506 0x29c42618c8501f6) (w 0x25d407380ed01c6 0x24f202fc02d030a 0x24c44a2890b036a 0x1b142fa844c81cb))) (q (q (w 0x24ac0f18987154e 0x394061892d1202 0x6144ba80e701da 0x30c48d40e5805a) (w 0xb4072805f1246 0x77c1a6890680bf 0x56c0a240e592f6 0x104c22184370052)) (q (w 0x2cc07c80f709ea 0x130c63d86e701c2 0xb144dd4029904a 0x225c3fe85950f22) (w 0x2ce18f86010402 0x2004059818b0051 0xc74190831f01ca 0x1f4141882d142a)))))) (q (q (q (q (q (w 0x10426284c90a96 0x2ce307802d0366 0xa4131860107ed 0x5ac307831d06ee) (w 0xa60c3880109c2 0x2642ee859d1921 0x25b437c833b0936 0xb3c072c70f0e26)) (q (w 0x20b405984e10052 0x4442a5807d0506 0x6cc02084c50992 0x1cb2014c513005a) (w 0x28ac1a78321179a 0xa441040b38b52 0x132426280b305ea 0x6cc2a5807d0082))) (q (q (w 0xb441681110506 0xb3c27080e48053 0x152c0d98283142a 0x19dc014815c81cb) (w 0xd24554402980be 0x25b45e687a112c6 0x27a4166870f0e26 0x1c41d681d30aea)) (q (w 0x13bc2cb89ef0eb6 0x13242a5807d0506 0x3de0d98041098a 0x444416802902c6) (w 0x20ca014c02d00be 0xa602f802905ea 0x17602e818116c9 0xeb45b08a1d092d)))) (q (q (q (w 0x3e638b821480bf 0x1c3c16682af02ed 0xa400841398de6 0xa6015896a8023) (w 0x214c06182f5103d 0xa4016889f10b6 0x19dc01680170022 0x19dc0914011801a)) (q (w 0x1aea015c0cf0053 0x2ec43bf40c385ea 0x2aec55c849f0b3a 0x33c41680050e4a) (w 0x1dec04c413b898a 0x289404c413d8dea 0x2663ff87f90dfa 0x196c09fc59f120d))) (q (q (w 0xc8418f85f30132 0x4f41b087e90a06 0x132426280b30276 0x6cc03e8283091e) (w 0x266067882d0a96 0x15d424e82ad0e09 0x1c434c872503a6 0x165c1e388af0eb6)) (q (w 0x1f404c8047012a 0x33c41680c501ae 0x11e2a582830366 0xac0d7802d0186) (w 0x4600680170022 0x26ec3ca80f903ad 0x2aec55c859d09d2 0x31b453885cf0d32))))) (q (q (q (q (w 0x6144ba80e701da 0xe0c1a482c48057 0x269439b878b043e 0xac1d684970eee) (w 0x25e4100402b830a 0x13a4404878901c2 0x1d401585d3050e 0x14cc26180e31186)) (q (w 0x13e4538897510ce 0x231407d8185190a 0x230446488bb1106 0x233c016889f1092) (w 0x20445f808f0c22 0x5c00686770022 0x25dc2c38164801b 0x135426b87988023))) (q (q (w 0x28a443c40719676 0x129441d801100e2 0x2564318860d0c4e 0x90c35f40719246) (w 0x16243cb8221088e 0x194c32b86330c6a 0x237c18e8321063e 0x13dc45a891712a2)) (q (w 0xe4c4fd872e80eb 0xc7403ec8df0706 0x39c03a86310ca6 0x1d627b802d01da) (w 0x282204ac97712ea 0x193c18e858700ea 0x25449486310ca6 0x31b453884c30992)))) (q (q (q (w 0x15e203ac02d030a 0xa0c03a40958c6a 0xc1c40f4075805a 0x189c252817f1442) (w 0x4ac01040b38c1a 0x1cb4397896d13c2 0xc1c1c182431042 0x194c40f831d048e)) (q (w 0x2cc53384c30996 0x189c2528837104a 0xa0c09186310c1a 0x1c403a882d005a) (w 0x1c600680170062 0x207422686c50619 0x149414f818b0556 0xd9448b84f717b6))) (q (q (w 0x39c07680e3116a 0xb041d781fc80eb 0x269422686f9092e 0x14fc4c386c50d92) (w 0x3b407380751286 0x254448b84f712ea 0x1d6490886118da 0x1f607680e700f9)) (q (w 0x19542c4897500ea 0x130c0c2828309ee 0x1d60168a710992 0x41203ec07d1411) (w 0x2aec3668b450b9e 0x3a424b84470eee 0x142428583a10762 0x1d430086330c7a))))))) (q (q (q (q (q (q (w 0x254448b8a71013e 0x61403e831d1252 0x13dc53c82830cee 0xd940894075805a) (w 0x125a04fc6550b12 0x269400184950002 0x19dc03a81228003 0xe006801700e2)) (q (w 0x1c649189d90d75 0x194463b85890371 0x1d641286310ca6 0x12b441a88b30319) (w 0x13ac2dd896d0f22 0xdb4041872d0e6a 0xc7412383410706 0x20dc412830700ea))) (q (q (w 0x2cc31384a50d7a 0xc4016860d105a 0x35c067860d00e2 0x18340388283018a) (w 0x5c067802d0246 0x33c0148003001a 0x135424340038006 0x32145ef8a1310ce)) (q (w 0x220c2618c53050a 0xb430686770c62 0x33c0088a71019e 0x19dc306862700d2) (w 0xc45f88cf0c62 0xe006802d002e 0x197c62f870d03ad 0x78c5a882010cb6)))) (q (q (q (w 0x20d2014c629030a 0xc62ca859717b6 0xe04034cb451355 0x1c636687370506) (w 0x1d6076805714b1 0x7541e383530935 0x75c5d740b38a7e 0x35c3928699093e)) (q (w 0x386067882d018a 0xec24d877903e9 0x382021c0450086 0x271416440f9915e) (w 0x1cdc38b87fd06fa 0x82c0d68783148e 0x1a64070849f0e4e 0x20b406280d70e4a))) (q (q (w 0x1492089c5a9019e 0x1e0c5428737142e 0x114021849b0356 0x2f6c279865901c6) (w 0xed436b85248247 0xb240d5850d150a 0xe0c32d816b0bea 0x291c39b87170ffa)) (q (w 0x2f6c091849f0f06 0xe4059883509e6 0x209401888210226 0x196417a86bd106e) (w 0xb42d48283019e 0x1e542fa8b588073 0x2d1436286cd089a 0x90c5b885c90d32))))) (q (q (q (q (w 0xc741908029013e 0x132426189451152 0x13dc0c281e314e2 0x1b14034837e8053) (w 0x1f411382770e5e 0x31b443c80e70052 0x6146428075015e 0x107427b82f51076)) (q (w 0xb444f885b128a 0x2d9429f8c908053 0x13a41d781b108da 0x1e5424b82c30936) (w 0x2d4403887770f06 0x1324073832103c6 0x1d4636897500fa 0xa0c20e818514e2))) (q (q (w 0x15c45eb883480d3 0xe8412985db12c6 0x125c24f813b89c2 0x2694512833b092a) (w 0x19843fb87f90ff6 0x22bc41b84f71376 0x9ec60e41418062 0x299c3da8ab90f1e)) (q (w 0x1a5c383899318da 0xc8420e834d06ee 0x1ba0a2c02d063e 0x19840a087f9144a) (w 0x4ec1c1406f8062 0x1dd4397849f092e 0x1c544f0896d0676 0x22bc010870f0e26)))) (q (q (q (w 0x1bc1a681ed0062 0x13dc03488370506 0x1ff44f9413b883a 0x127c3c18a470e2e) (w 0x4ec05988350246 0x22bc410806f028a 0x20dc412881f0062 0x1a4141889f05ea)) (q (w 0xa601684f70052 0x26ec3fb84e11531 0x14fc2cb8bc704c6 0x167462e406f8506) (w 0x48e0a283770e0e 0x1db408583af092d 0x4ee4ba8c6d0d86 0x2f3454783211369))) (q (q (w 0x241c0a2414192f2 0xd2420e832106ea 0x322a0a2c02d069a 0x9fc3c581598e0e) (w 0xd340a2807d044e 0x39c09d81410692 0x31b44ba84c901da 0x1074016818514e2)) (q (w 0x2314464808f0277 0x48a014c4f70052 0xd341a4841d0642 0xddc0ac4123805a) (w 0x1ff43308c05069a 0x127c4b68a470f12 0xc7c45780e10086 0x20dc01882c70642)))))) (q (q (q (q (q (w 0x33c41682f50072 0x3e201cc02d0506 0x35c34c85c90b3e 0xc84067882d018a) (w 0x127c02281dc81c3 0x33c01c815c81f3 0xa406780c3011e 0xe00b800d0006)) (q (w 0x139c27485cf00d9 0x1b1c3c88105168a 0x194a006c7310e6a 0x2f7c50984dd0792) (w 0x87c1c18345063a 0xa60c2860d0c62 0x27044148185001a 0xa0c46988dd0c4e))) (q (q (w 0x239c306801711c2 0xe60168003116e 0x173c036c0570211 0x13142368ab9169e) (w 0x1e4445984e709d2 0x33439887350d8e 0x270441481850052 0xa0c46988dd0c4e)) (q (w 0x5c470802d0c1a 0xe400188e7116e 0x4042ce8aba8053 0x299c02f84c30b9e) (w 0xe0c18e89750a96 0xb41418185001a 0x16240c585248073 0x130c26586571096)))) (q (q (q (w 0x19644438bdb14ce 0x14fc26181008283 0x50445288db14ce 0xe0c18e803911b2) (w 0x34434880b01c6 0x6146428a3512ea 0x238414188d311ba 0xbd44144101805a)) (q (w 0x762080c1010283 0x8ac0fa81fd0a7e 0x1a641a686ef03ae 0x3b407f83810706) (w 0x33418287350df6 0xa0c0c280f30182 0x4040a08145805a 0xa447088d311ba))) (q (q (w 0xa600188b7002e 0x2c340c58223014d 0x221c26184cb1096 0x19dc533831d11ba) (w 0x25b451140a78c22 0x175c5b287c300b6 0x1314586822d0456 0x299c29f84cb0992)) (q (w 0xd3405388a511b6 0xe041c183450692 0x34434880b01c6 0x321451a807512ea) (w 0xa0c46988dd030a 0x19dc47388e1005a 0x51450c40a78282 0x234c46e80a70203))))) (q (q (q (w 0xa433b88e711c2 0xe00b8003116e 0xa60c280611709 0x1e0c3db87170e8d) (w 0x25842cc84c9098a 0xa4416809d0632 0x762053c02d08ea 0x7f45f38059193e)) (q (w 0x1ac37d87cd14fa 0x35c49b89510366 0x155c067882d018a 0x1ae016828308ea) (w 0x50656f88c7048d 0x16545c080ad07c1 0x123c47a40ad8ae2 0x11d418c83c112c2))) (q (w 0x130c34f85de82b7 0x18c45c086530ae2 0x57e0c2896482bb 0x91c32980950cad) (w 0x12b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,69288159463321938518209636521306636308),(1,9335173996571570143304),(2,1842008535035191302),(3,1805979735667294212),(6,794791661286625253503390654484),(8,633901773896608799926526582804),(10,119860593524883),(11,1139543208956854392),(13,991336),(14,3434412772862595250817342449118050543902728198),(16,51177427936564980627948449157118853126),(18,2854842515468065415177016859740487920745873548),(19,8783306020470125293306106400243733),(20,2951807850303205875732),(21,21103786607844568261814711632340918292),(22,2072640),(23,42706581381264996007602335250904195205),(24,75264081564413395032989720),(25,17181909065),(27,348491185025003296965328119862362298982420),(28,42540427629217957849594431157534138388),(32,4685887361625629163540),(33,216195324518260743),(35,314470925859457300898748112917),(37,113263121064073),(40,17614360282423149048046541726900494359),(46,257511174986999933356833144849),(47,31435797768478571651825669),(49,653654103805659210036570800132),(50,76473819464168312482922658),(51,69288037699532420189119732079933947910),(52,2576145824338442754058887247372308),(53,42208120880339546084187966947562168341),(54,10330361346455935041543),(55,38387564200831634563735572),(56,4828284217701771286189578035897236415192383494),(58,22541666254855),(60,9335137999111840972962),(61,9076883578784056991945),(62,2028419243378082553898050515050516),(64,1121488669749084181),(65,9445881522748464136354),(66,207265055580181),(71,136900472274968),(72,5132046388157954914471614732320925),(73,7748194942241286634894015966224428),(74,77380587539282836839481501),(75,11806488200064943783967),(76,314470925859551876490922893333),(77,1116980128896811128),(78,454903698095939604),(79,5132068668962635894498454922322077),(81,1139540462795194525),(82,5152341175648923486609282142822550),(83,5131729437724464461625707408465940),(84,67798091991571342582854036646737231920),(85,5192928280801425494882012829835437),(86,53174312759681063525001873647297110064),(87,30225580699296781146726422),(89,572019281995571207),(93,7748447747163028619411),(97,1121528260691099669),(99,5071174386037148789159835049631894),(101,10330415389651463372805),(104,15237582624166152822822),(105,8855473075661977755750),(108,1116978479696379925),(109,115463779539537732361814036),(111,7140101492196798535235544411217940),(112,2576145826151573211049401035956230),(114,778592301082186779577163114176860900873564923926724026388),(116,981897982156251301),(119,9408979024653212680312),(120,12617811653691869143046),(121,235852357902357),(123,2576145825246207034436331784970260),(124,12617892718485161811972),(126,936859236700323909),(128,5132066162251000950978536869797909),(129,77380661434357068613304477),(131,77077544414110445611589794),(136,136905304703000),(137,21103725760604876753011933298722775046),(139,5192893616968836165804704277102760),(140,1531281604444725268),(141,42540468506038256817501182883657932957),(145,42039411512524117345075044439707484180),(146,1148555359906676895),(149,22951485447),(150,77380661434360917910610040),(152,9445872506202152607909),(153,3837377681475043098629),(155,1116991674909204505),(156,37634849242340852176792243834921543077905337204740),(157,5131764100649916668104928275931156),(158,1873554622342529031),(159,2576145827664243249198766473297964),(160,2854842515467882836349360501344000707807912084),(161,13134568225872583925796),(162,626436047442616762080749101077),(166,8117378109641878962228),(167,8120926228),(168,9445872508952139767981),(169,42540285934629776185009900893748060310),(172,7139687986974121416161964834783264),(173,508963939410321429),(174,5192928284428608588383556872044592),(175,34154847944035746575491092),(182,1085494517682479270),(183,1139536614974398665),(184,633902378470284659869514965112),(190,12654939368054990479380),(199,13023910283276955811888),(200,2150190464162982002971876937375764),(202,1148550411634647206),(204,193520221036569),(205,22951895119),(206,130857387729071),(208,12544943534330454253789),(209,9335137961177145876585),(222,1144000077460652053),(223,42540468506036743741594133699188523060),(224,1139536614974136489),(226,5192928284428498146673670432743581),(230,810742502202318980),(231,1026915284316102788),(235,14905541226988472623148),(237,1116985623434821697),(244,1035923583082487942),(246,21103644596304443462293462153437716500),(247,8892402629995650212007),(248,609136321362318954829471539350),(249,8855473108647326589028),(252,12101532526851450544135),(253,138004548853956),(258,76473708743158827517845624),(262,76473007717332334281031812),(263,77380661434357071431966889),(264,1148557009375518879),(266,11363649248705133256724),(271,1441187619047604249),(272,102266259734690),(275,8458012414493703636367154459328518),(276,61146779990769587196180854342714753090),(284,42207857236263888763572261742412275862),(286,2865992888066742328871473610975229720875139217),(291,1139514621251829917),(293,851279847053607069),(294,562202968590505341143807631681695164547078),(295,9298240002969432588484),(296,314470926043929245235470868500),(297,17614299415390924500222966156736258054),(305,38387564232378273640202288),(313,35735805804564),(318,262470492037476332792856092678),(322,140200551743650),(327,66527567224853),(333,548884),(334,1387207095547764772),(338,2150190453584401461496005454520324),(339,1080969475564830864),(344,1139514621721690274),(346,846779546430898324),(347,1126026915603955899),(390,1261030437329993745),(392,9076816013242291151026),(395,1108009767241474203),(396,62129319936073),(411,1144000075715780661),(413,3481969),(414,1148557009375109293),(419,14610298723676822274079),(424,210015244214303),(431,1139500324043431977),(432,3416421),(433,9408965514402811355295),(434,105014904504479),(436,631406246227570903356657623197),(445,50780898629902535200915556),(453,27038962371691805898150786875138827040799370395652),(455,20106601865395866815957688284654747654),(456,20106601865395866815957688284856090630),(460,887298196832829572),(461,896305396087570564),(462,14631461010),(463,15436906723),(469,2454419173021956398432334995709972),(473,972890232943943813),(476,112163609419908),(487,113263121064070),(488,5132063699064901740607317909872665),(492,111225344855152482161532969),(494,12581796416950347440148),(496,9445881522749001547966),(499,5132068672287477190466749028606100),(501,631425893006340754539971584148),(517,314470926044014815278531067948),(518,138553096519884),(519,15053020595190753755202),(526,548917),(527,1035947774888738918),(530,72846303802253867834663062),(532,69826572509257),(544,262470492037462823644113813510),(549,7140255034234717406742732618506246),(550,8458012414493703604840307800293382),(552,138550545940501),(553,1860056472676327497),(554,262470492037476332790977060868),(582,1144046262788145326),(592,50581897207830),(593,315269567779880980),(600,1148522370530853014),(604,22817447965),(605,16913473600),(608,9408830389920510238877),(632,5152346106251919319964564960223254),(634,1080994217999302828),(652,633901773896662843122056077474),(654,32039965665502439602839556),(655,9408956492908697215096),(659,131404995559591),(688,1148550411634647238),(690,77380587633873822646468701),(691,9150233644884560453681),(692,62870599701049876713406600),(695,841831266974871994550360137748),(711,1135039063399170220),(724,571992890830921759),(737,1144046262788087982),(740,14905446628856040955950),(743,1842008533156159492),(767,130857387319462),(781,8412688188944011034756),(784,62128581582868),(786,77078356138432821441503394),(791,13134550211474074664996),(802,21103786620225480697445307646606786604),(814,172883715272957961835642991820336101752838),(824,1153061708313116862),(825,125355601207437),(831,193536998367264),(839,508963388043558934),(840,1769950938648330244),(841,27917942816),(844,1823994134176776196),(846,1842008532686258180),(849,1387176309222187028),(852,279807093712908628154984661040),(856,3350793),(858,594283460661206683532781674646),(860,62129185718345),(861,1080962876816883733),(863,262470492037476332793191841836),(867,3449113),(869,3514649),(870,3547417),(876,1031448572972146821),(880,17614360255191490719705165482711916583),(881,1108010315654938774),(884,9408965504507206557855),(886,1531349228101337141),(891,2892073),(892,3481897),(894,3547433),(895,1108012517094375559),(896,1783483730447679532),(898,1819512527466643500),(902,14942340130748496445506),(904,1391629878721429524),(907,3547445),(909,10920940892388331790341),(913,3350845),(914,1955489992997716795398),(916,3350847),(917,115461750888668854173556846),(923,3547457),(925,8412399911282416099352),(926,2150183033198643116711202311913476),(927,1148557009375428781),(928,62128581582918),(931,11363487112520941248532),(932,8120606749),(935,3449161),(936,3481929),(939,9371972902526926135401),(941,272378244514577812723161440294),(944,27716804687),(945,756685010740740136),(946,1080989266169765993),(948,1026900988382969956),(951,1535763211088166944),(952,43984827621405),(954,3514709),(960,1148555905367113890),(968,3514721),(971,1144034165945630846),(979,8120426521),(982,3481959),(984,8855337967673156640840),(987,32946918338680239438708780),(989,16912687144),(996,1031448572904898709),(997,50579615457302),(1001,1085493418036633764),(1006,3449209),(1007,1085493419445952713),(1008,193521630322705),(1012,126034354072493372836585513),(1013,1026930674324283433),(1014,51177427936563469212387987540404125700),(1015,51177427936563469212387987541813526534),(1016,1117012568181407864),(1018,127008761233574),(1027,127008761233577),(1030,8855193845888011018268),(1031,77380587633869427754893516),(1034,247610980067397176060280905734),(1045,9372026945722454581353),(1046,548888),(1047,10330487447245501399045),(1052,8855193843688987762712),(1058,18777597050402363529304283675741339692),(1063,1540349833306996872),(1073,22817562677),(1083,1589806406616612896),(1088,8412526037911579992116),(1090,1148557009375518910),(1092,210015244230715),(1096,1035937877538168884),(1098,9445881516151260635312),(1099,136905171460322),(1101,9408979020804116619421),(1103,4362510365),(1104,1035953266741813289),(1107,7140254965628324767101411714547716),(1113,193521630421024),(1118,8855464075059792781364),(1130,9372026978707803414633),(1141,9371972920119112179817),(1151,1080989268317249641),(1153,1080990362527146085),(1154,544971293066657824),(1156,572019282063188041),(1158,1148550411634647209),(1162,12101573076290862874632),(1168,3557007385),(1175,9076599821217180147862),(1181,9445818463005617758384),(1187,1030000268751014152664332255236),(1189,8855247895680609230900),(1193,262474421489111940856354586628),(1200,22952075337),(1201,22952075343),(1203,2892057),(1206,3383639),(1208,11806208974137992675345),(1209,2810137),(1210,17593863946260),(1212,3383679),(1213,62126769553425),(1214,8707854093673433071668),(1218,12544812889798481444884),(1225,479136350120220664212768081915829578743828),(1226,140754200355032),(1228,1144000075715223573),(1229,76776124593445627868979326),(1234,3416405),(1241,21542600736),(1244,1153061709319864508),(1245,4685968426419525910560),(1246,19948382936384840604368900),(1251,3137905),(1252,13614192579538177507398),(1256,1139536614974054512),(1258,34156139369258139397783584),(1259,414360306131959828),(1261,10268082216),(1262,85772174950428),(1263,1153058409308299417),(1264,3416373),(1269,306273915075067924),(1271,3837377684774584614932),(1272,8855464059666629992472),(1274,130857387475110),(1275,1391648023012311072),(1277,27984953364),(1278,2150190453584585897409895756611588),(1280,8120729620),(1281,3383655),(1284,19647258394216945212899348),(1286,15237506058024618049606),(1288,6174277654),(1289,9445881522749001294014),(1290,279804976653788186213557207060),(1292,16710533144),(1293,1261030437330010129),(1296,86871619674145),(1297,6936846558870360396928064763772932),(1300,2080579604),(1301,1441221704109391903),(1306,508929299559120913),(1308,1080973869852729385),(1309,1139536614974202029),(1311,3434459056914465999022404522191074362720165908),(1312,107598235332395619655786537),(1314,6174588960),(1315,3514711),(1317,89464680070535919931039782),(1318,3837377668280769347604),(1319,1153054011731607725),(1321,22818824389),(1322,2695465),(1323,34154847944035746575597576),(1326,186923755470921),(1328,193528072994848),(1329,1787965337157812228),(1331,6174277652),(1332,32039854985041848588976134),(1334,103064911087296948547690516),(1336,50581897388057),(1340,141303955308656),(1342,89464680070542517336350758),(1346,1139536614974136484),(1349,1531349782555295764),(1351,210015244238899),(1353,18858147860),(1354,22817644612),(1357,279796513545776008663348224020),(1359,257506036793998641153001570312),(1360,2801863),(1365,4685981958111746310182),(1366,1121523316177813670),(1367,631419243840446821342454792354),(1368,186923755315220),(1369,6174195732),(1370,1062975421308764229),(1372,15053052129185043718210),(1373,1837526928325197890),(1374,279807698323500495343442067494),(1375,15200626083974682902576),(1377,1108012517093662791),(1379,1035937876733272169),(1380,9445872513900143747260),(1382,9445881518900173889726),(1385,5030552625516973389041000359534712),(1386,13208364209916567396390),(1388,66497856797758229383905413),(1389,594282856124500891624589729940),(1398,4686017966014487330847),(1399,633902378211998707192077582498),(1402,11806425149670160670752),(1403,1657386792460812336),(1405,89464348038143194538647559),(1408,1117018059497611305),(1410,23623065632),(1414,32038784983802034472189980),(1416,247610980104290664207699984388),(1427,1153060607526084765),(1431,103366241058964),(1435,2271892346101135253292025345753104),(1437,1153061709319749791),(1442,1261030437799796741),(1444,1153060608667254845),(1445,38387564232378273170440240),(1447,2150158270771006118223683948429316),(1448,25636626539),(1452,14094897809210108141600),(1453,108312969494662),(1458,257506036793989633953746812936),(1461,14905446628855839596585),(1462,1108018014988288175),(1465,9335169515514481582200),(1466,1950081180787482629),(1470,9150670547930928717944),(1475,4624854909797813294788254985568404),(1476,9335178522162772680869),(1481,140204444623064),(1484,16912916504),(1487,2793593),(1489,1148554810150936802),(1490,122608969900183),(1493,23622852637),(1494,9445872513900143747292),(1497,9445818459157528420528),(1505,4362313748),(1508,1148544911861473446),(1511,8855193826645483528232),(1513,193519415730207),(1514,129757876101284),(1515,129757876101316),(1517,136905171460325),(1522,8120721461),(1524,1261043631469543444),(1526,306277763567206420),(1527,3375225),(1530,1148544913740783817),(1531,991302),(1534,8449626707038980866180),(1537,9445881516149314142367),(1538,210015244632155),(1539,4685981939967388532768),(1549,111225344864159681416273961),(1554,14832050244),(1555,8120746006),(1559,1148557009375502556),(1562,1787985130246430726),(1565,1148515772655722646),(1566,8818579613908676976836),(1572,127008962560169),(1576,1080990362527146057),(1581,23622950944),(1584,9150292209824074612856),(1586,16912818200),(1587,178283313818643190094904737796),(1588,178283314408939000453610389508),(1589,13577312605488242303024),(1590,6107168788),(1596,1477237857684365380),(1599,11363649242107862130708),(1601,17594266624020),(1602,35736208482324),(1608,2150187984958800258232302042628102),(1613,1630329),(1614,13355901049),(1618,8707894651362471149736),(1620,193521630543945),(1625,12544925518283012612284),(1628,89464348029149190027550728)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf620b1c4750051 0x1d1c35f41658ae2 0xd240bac71708a6 0xf6435487cf0f86) (w 0x193c3298571063a 0x24ba0bbc2830aae 0x4c4542417b83ca 0x26435c41318b12)) (q (w 0x25b451580f08133 0x1e543c483c30e6e 0x3c60678ca90e82 0xf040e88aad1285) (w 0x6140af8a9b077a 0x37456c41818506 0x83428681890c92 0x2f4c1d0887f17ae))) (q (q (w 0x26943c884970342 0x165460d87c50f9a 0x29e401684f317b6 0x29c2ef40dd8cee) (w 0x25843bf833b18d6 0x11d401682830aae 0x210406e8943014f 0x155c04e89370302)) (q (w 0x29e423a877110c2 0x9f206ec677005a 0x132426281f918f2 0x1e442718181891e) (w 0x155c3e387cd0e9e 0x2f6c035418d88ea 0x56c4a1406b8a26 0x634635859500d6)))) (q (q (q (w 0x25442ab828301ba 0x19dc0168a79122e 0x39c2208a9280d7 0x1d4636810b08d2) (w 0x1840c28029015e 0x444057c09d113e 0x30c01689451216 0xd241a681748187)) (q (w 0x31ac13187cf0f86 0x155c41b88330062 0xbd423a80290506 0x107431084c9098a) (w 0x1afa018c02d013a 0x114c3a383a3180a 0xd3438b89fb12f2 0x1f3c3e287c30692))) (q (q (w 0xa0c2ab85dd04c6 0xc6018806a81bb 0x1d543a581ad004d 0x6042ce87b7081e) (w 0x306c2ef84c9098a 0xa0c2ab818d01e2 0x26423a80cf105a 0x271c57b4027805a)) (q (w 0xa0c2ab802716a2 0x167455f4027805a 0xc204cc46b08a6 0xcc03580c3004e) (w 0x233c128808e8063 0xcc46288c90cee 0xc40408031005a 0x306c05683d88063))))) (q (q (q (q (w 0x1ddc3b987370676 0xce30686770506 0x13a4123817f1095 0x1e4433b888702ba) (w 0x16542dd8c1b0f9a 0x25f2035c28317b6 0x1dfc261833b02ca 0x11d42ab849b0632)) (q (w 0x20646d83d31122 0x155c019806b1309 0xb4040802d08ea 0xc445b88e111ce) (w 0x92047c0170006 0x105422182470b76 0x194c407884b0822 0x297426184cb12fa))) (q (q (w 0x221c019806b11b2 0x183433b86310aae 0x2384040847511ce 0x22dc04780bd005a) (w 0x9600180170062 0x11d401680291431 0x295448a403391c2 0x2374080803280d7)) (q (w 0x22dc01288e111a6 0xe00b80030062 0xc6a012c5bb0339 0xa143f882b9024e) (w 0x19542c485870442 0x9453884c30063 0x1f418e832310ba 0x18c414188ad030a)))) (q (q (q (w 0x13cc5fa854b005a 0x14fc49f89251602 0x18c4008812c8067 0x1344074850a8023) (w 0x27c1068647099e 0x18c40128247005e 0xbe0c484f317ea 0x134428580e90a11)) (q (w 0x4203ec647099e 0x24fc019883d005e 0x25544658b010a7e 0x238c4568925002e) (w 0x5fc3b7402f8006 0xc2019c4b90646 0x18c44568025048e 0x5e453384c30063))) (q (q (w 0x13cc5fa802f10f6 0x249429f8b01127e 0x2554141803310ba 0xb447188cb002e) (w 0x16e4092402f8006 0x133c26887f10a3e 0x26f455940818c62 0x275c4d282af027a)) (q (w 0x23e0d984950266 0x10dc043808d0911 0xf340f383fd00a6 0x2b6c630810d021e) (w 0x15c453684970742 0x195407a81891266 0x120c03f856880a7 0x147c043c81900e6)))))) (q (q (q (q (q (w 0x91c50a86e9030e 0x62431888ad063a 0x18c40408052811b 0x24cc09b883d011a) (w 0xa0c019885d124a 0x238c465801712aa 0x14e0178003005a 0x445fa807d0061)) (q (w 0x2174492805309e6 0x5c4aa82830066 0xc01688e31196 0xe041a589928023) (w 0x1be43c8873300a7 0x1f618f81790df6 0x2361a58c35068d 0x125c15783ad18cd))) (q (q (w 0x1cbc4f089a5059a 0xf4046897b0702 0x320c03e8a7d03fa 0xa0c0d98a150642) (w 0x2fd4018407d82f2 0x130c03e893309e6 0x4443d817914ce 0x249448789490a26)) (q (w 0x2554141803310ba 0xb447188cb002e 0x2112008c02f0006 0x283409c407d8b32) (w 0x1f43ad81d50dc2 0x31b450a8321063e 0x27bc1d483ad0506 0x2722056c1b309de)))) (q (q (q (w 0x1f43ad8c1b0dc2 0x13bc1418321063e 0x29f428d8c1a8187 0x25b437c833b0936) (w 0x30c167870f0e26 0xea404784c509c2 0x23e0d984ef13de 0x2b2061c6b50249)) (q (w 0x25540a58137011e 0x232c49f890f1292 0x28a4056408f91c6 0x2524047887b02f2) (w 0x238c4aa88cb121e 0x1d843e1408f927e 0x15c412185d70d7e 0xc7c32a809f00fa))) (q (q (w 0x28fa056c31d0642 0x25b44f089fb12c6 0x31b41c1872d0e5e 0x130c26480ad01e3) (w 0x22b4487894914ce 0x31b4499803310ba 0x3d406140ad805a 0xa0c05640c386de)) (q (w 0x24fc47188cb12aa 0x18c40178011011e 0x2b601680170006 0x1344241807f0889) (w 0x30a03fc5870762 0x20f440c807f0a3e 0x2b40b58185030e 0xa0c019885d124a))))) (q (q (q (q (w 0x24cc47188cb12aa 0x18c40178011011e 0x2b6001802d002e 0x1f3439b879100a5) (w 0x1f42b885d70f9e 0xc74190831f0caa 0x31b426184c901e2 0x2b443d817914ce)) (q (w 0xbc008893f011e 0xa0c471890f1292 0x232c016801712aa 0xc4ae86310006) (w 0xbe31883e68023 0x278414e40538102 0xe0c0f2872f1876 0x3d4029831d048e))) (q (q (w 0x232047c8ad0312 0x7f4190803d807a 0x1bf41c1838114fa 0x152c0d982830e6e) (w 0x2ae40958004811b 0x1e0c3ca8bd3160a 0x2524047887b011a 0x20f405e8283121e)) (q (w 0xb406a885d019e 0x25540d984f70a26 0x147c24180a0800b 0x8f43748089026a) (w 0x2040298141048e 0x206443d807301ea 0x140b5818702f2 0x257431888ad09ee)))) (q (q (q (w 0x2174067883d017a 0xc2044c02d01aa 0x24cc2798bf516e6 0x257446580170112) (w 0xc47180d510ba 0xbe5b9802e8063 0x1fa43c8848f09cd 0x2261c1872f0e6a)) (q (w 0x91c0448187010d 0x135c28f802f063a 0xa0c45681890186 0x33c41e80bd0c62) (w 0x24fc29f80d510ba 0x139a017c4f712aa 0x27f42478a7d0dee 0xd84190831f1482))) (q (q (w 0x21ec0bc89470112 0xa0c4878949005e 0xb406280d712ba 0xbe4aa893f0a7e) (w 0x11dc0c389b30705 0x1fc32a8819063a 0x135c28f8b730b0e 0x62406180878c62)) (q (w 0x229a044c63112aa 0x1bec046c96d0f22 0xb1c1c5408f8de6 0x1cb404687348143) (w 0x5e404780a10706 0xbc499808910f6 0x2524018893f0a7e 0x5c4aa8283121e))))))) (q (q (q (q (q (q (w 0x257449288cb005a 0x33c41e80c501ae 0x238c00880d510ba 0x4fc01b40118006) (w 0x39418e8321063e 0x10426184c9098a 0xbe01682830366 0xc66038ac31375)) (q (w 0x102c1e5847d01f9 0x243c4a484c316e6 0x25405281f0806f 0x22630b84f30262) (w 0x14a454285bd0471 0x2dcc02083cb0356 0x62407a80890986 0xdcc32c868b115a))) (q (q (w 0x13cc016889f10ba 0xd3c01840418c2e 0x185c020887b02f2 0x24cc03484f3107a) (w 0x243c4a48513005e 0x1a2c4aa89250506 0xbe01683730cb2 0xcec27089630451)) (q (w 0x1c3c38980f112da 0x7b401084c9098a 0x2cc037834d0246 0x24fc29f859701ee) (w 0xa0c4878949005e 0x238c465802d12aa 0x8600b80030022 0x130c01b837709cd)))) (q (q (q (w 0x206407a80730112 0x1e2451587e110f6 0x127c3c1896d0e6e 0x2524070804309e2) (w 0x20f432c8283115a 0xb1c06a885d019e 0x59a017c02d0642 0x14a4230846305ba)) (q (w 0x2245b983cb0a5a 0x13cc456861701ea 0xbc2d4887b0312 0x2174067883d124a) (w 0xdcc32c868b01aa 0x232c01080471266 0x238c00b89550022 0x44a017c003005a))) (q (q (w 0x24fc2cb80b301c2 0x232c1418949005e 0xb400b89550022 0x4600188e30042) (w 0x204533817910f5 0x147c37440218986 0x1e445e9887b013e 0x15c42c383d90f9a)) (q (w 0xbe31888ad0caa 0x11d4010c02d0042 0x24cc00b89550aae 0x257400888cb013a) (w 0xb4191885d063a 0x2ad2018c00311c6 0xaac0048bed039a 0x2e9422d82e1079e))))) (q (q (q (q (w 0x19d41f085310c92 0x91c14285bb03ca 0xf4c45680210682 0x13cc30986310aae) (w 0x4423a809d1266 0x2554141803310ba 0xb447188cb002e 0xc4001895d0006)) (q (w 0x24fc05389548043 0x238c46580170042 0x2d2a010c0030022 0x48c26484c50c8a) (w 0xc7c19080990c42 0x185c0bd4031805a 0x155c01880208067 0x243c00b89550506))) (q (q (w 0x238c465809d1292 0xc60018011005a 0xde05c84bf0739 0x5dc07a86050065) (w 0x20f443d80950b3e 0x217426184c9098a 0x2bc2d4868b01ba 0xdcc44f84750c42)) (q (w 0x24cc456890f1292 0xb44aa8659013a 0x278454782ca8083 0xdf4396872f12f2) (w 0xadc01b831a8087 0xc402040478572 0x238c46580110042 0x24fa018c003002e)))) (q (q (q (w 0x155c01080311212 0xc4aa88cb0022 0x6240294021802e 0xb40bc80048063) (w 0x2f427b803110f6 0x35442e80cf107a 0x20423a802e800b 0xf40fe402f8aae)) (q (w 0x1cdc37e838103ee 0x11d40bc8bd30f2a 0xbc43d85570506 0x25544a480051266) (w 0xb1c18e80d510ba 0x232c289802d0642 0x84471895d0022 0x295a018c0170006))) (q (q (w 0x166c2e4869900b2 0x27f43798a030a46 0xc449f83c10142 0x155c141890f1292) (w 0x5c4aa88cb0022 0xc8401080c501ae 0xc471802d063e 0x9e01389548063)) (q (w 0x5c00880311196 0xc600188e30042 0x19d42ff8ba50961 0xa142dd81e51792) (w 0x24cc0028341048e 0x35442e88cb115a 0x2f4a002c6130c62 0x21ec23a817910ee)))))) (q (q (q (q (q (w 0xa9a017c283005e 0x13408a82690326 0x2e941e7804b094e 0x79433a8aaf08b6) (w 0xccc12382850b76 0xbc30986310682 0x22b41b9800509e6 0xf4c01689551196)) (q (w 0x2174067883d017a 0x84018895d01aa 0xc00b88e30022 0x25542ab815a800b) (w 0x232c00b8005127e 0x1600180210022 0x2db2017c1a913a1 0xe4c58840318c2e))) (q (q (w 0x1064168c66807b 0x2052025c82d1379 0x92c1b4404d872a 0x166067872480a7) (w 0x1cf2034c6790205 0xe54648406f8726 0x2261ca895280e7 0x1f2046c6790389)) (q (w 0x14e43ad407d8ac6 0x26633c81be812b 0x2a2049cb510125 0x1c6c050409d8726) (w 0xfe01f804c8143 0x1f2a026c33f0131 0x91c04f409981d6 0x27657b809c813f)))) (q (q (q (w 0x87a001c2e90005 0xfea052c735068a 0xa053c3a1077a 0x17d400e40a985e6) (w 0x1c5c4bc810b0cb6 0x13a43ca87890d9a 0xa1c13f85d30b9a 0x3b4073813b0056)) (q (w 0x76016818512ea 0x194c32b863500f1 0xeb432e402b848e 0x5f40288a230bea) (w 0x3b453884c918da 0xb32028c18512ea 0x1c5c4d2844d0232 0x193a03cc7830ef6))) (q (q (w 0x12042c08c3d0872 0x21ec1b7812d07c2 0x19e40778171190a 0x2a401686150c62) (w 0x75c3fe8a8e815b 0x258c1908a4700f2 0x1a643d9855d00a2 0xf442b783ad0b9e)) (q (w 0xf7407380ed092e 0x171c056895d12ea 0x25240ed81eb121e 0xb40c283d30152) (w 0x1304102810680a3 0x181c30482b917ea 0x1fc203cc081115a 0x195404f85870b7e))))) (q (q (q (q (w 0x59c0b4812f0242 0x18c4092836f115a 0x24fc29983d0815b 0x195403c8c3a815f) (w 0x25d4261885d01c6 0x18c40c28a711242 0xb40f08c8510f6 0x181c08340798152)) (q (w 0x38c19983411876 0x24844ba807910ba 0x744ae8185115a 0x21ec1e9890f03b6) (w 0xb44a481e1190a 0x1444aa80af0152 0x2a4016894903b6 0x84054883d0956))) (q (q (w 0xb8200ec0a911c6 0xf42028c5fb0c0a 0x238c0c283dd1562 0x252441e802d0042) (w 0x76054801d124a 0x7600e82f10041 0x147c043807f0acd 0x2df42f180a28043)) (q (w 0x42c4b9849a80f3 0x10141fd8055077a 0xf7424b83a100f2 0x130c019833f0056) (w 0x2f0c533893f10ba 0x22b448789490322 0x61400e82b3057e 0x2a40168c8510f6)))) (q (q (q (w 0xd9402382208057 0xcc51d82b100ca 0x1e615984f30c2e 0x130c1d081fb0ca9) (w 0x124c0538a44810f 0x14413081ee814f 0x18d451d83650442 0x29c26186550c02)) (q (w 0x22b419f80a316fa 0x2be2bd801d0152 0x1214366830d1031 0x132c5d580a70f2a) (w 0x24cc1ee80af10ba 0x321443d81850056 0x24fa015c0a9005a 0x2584499807980f2))) (q (q (w 0x1b0c4d2896d1562 0x2494030810b0d8a 0x61400e88ad0056 0x2a40168c8510f6) (w 0xc9403887948057 0x299a038c1851756 0x88412b80510aca 0x58408e811f15a6)) (q (w 0x1fc3f8847d0116 0x146593818b115a 0x88c02881631249 0xd34038885d161a) (w 0x206449983450602 0x3401c83810706 0x25543458283146a 0x21ec07180e70056)))))))) (q (q (q (q (q (q (q (w 0x614642807512ea 0x243c4a4883d0956 0x257400e82bf06e6 0x72015c02d0152) (w 0xb94465403985ce 0x2a400e80390056 0x258407180788057 0x11a01cc8ad093e)) (q (w 0xac41b282210c6a 0xacc27980331476 0x3bc312808280a3 0x1c619e8679115a) (w 0x2554054801d0056 0x88c19540758152 0xcc42e871f00a6 0x17c49f84cb000e))) (q (q (w 0x25242a5819114ce 0xacc15f88ad121e 0x492003c2e7107a 0x217404f802104c2) (w 0x18c445684c30996 0xc04003893314ce 0x2524006821f0706 0xacc61d8283121e)) (q (w 0x74173883d030a 0xb403a80a90056 0xb9c41e80e701da 0x2a400e80e31196) (w 0x36173883c800f 0x2a4003887b01d6 0x1e0548925003a 0x1c8c1ab820b0655)))) (q (q (q (w 0x132c2628ab90e52 0x87c18084e709d2 0x1b3450487350f2a 0x20f40c281050d96) (w 0x243c4a4814b05ce 0xac32c801d057e 0x2a403a802d0506 0x2a4642883c80bf)) (q (w 0x21ec00e82e7005a 0x2a4465800700be 0x1c172801c800f 0xb40b1800c800f) (w 0x2a40038075003a 0xad2006c0a91196 0x2a143e481070662 0x24cc49f81c309e6))) (q (q (w 0x340ed85490a7a 0x252403a800707a6 0x7401680a9115a 0x278406d40078056) (w 0x36396872f12f2 0xffa00ecac30cc1 0x2224586402b8092 0x87c1bf826d04ee)) (q (w 0x2dac0fa4049830a 0x3b4170869903a2 0x206202fc0e301fe 0x1b340a48a1b0316) (w 0x127c50887830986 0x24fc29c8cb880eb 0x17c53186170e02 0x19cc03a80ff01da))))) (q (q (q (q (w 0x243c4a480bd1266 0x1d60d588cb030a 0x7d426185171489 0x1a642fd8b6b0caa) (w 0x61407f80ed00be 0x13a42d18b3680bf 0x1b343c4872b1436 0x25b426184c50992)) (q (w 0x61424f8a110f06 0x2dac0fe4079805a 0x3fc076805f0d32 0xf4c028893f00f2) (w 0x1bec06080cd115a 0xd3c43d8349068a 0x1cd43fe80490566 0x33c47180c901e6))) (q (q (w 0xb40a289550af6 0x1464a4890f000e 0x139c2e784691575 0x1b343c4810909d2) (w 0x18401c878312da 0x72c04d8051124a 0xd3443d82b300ea 0x1241a2834f0692)) (q (w 0xcfc4aa8b2f0356 0x51439a86fb0ffa 0x32406080f311c6 0x36406680cf030a) (w 0x252400380bd107a 0xe601688cb121e 0x238c0088017004d 0xe417388cb000e)))) (q (q (q (w 0x12008c00312ba 0x31a00bc65900e2 0x3ac43d80811712 0x9e456863101c6) (w 0x19540aa823b018d 0x18c404083eb028e 0xe6159833f115a 0x8ec0e783b309e9)) (q (w 0x130c1f58655032e 0x9c01c887b0942 0x19cc255883d0c62 0xdcc06c833f165e) (w 0x5c0168007017a 0x196400282b30006 0x1dc30d40278022 0x21ec005800f0316))) (q (q (w 0x133c5b98099073a 0xdc5c381470986 0x18c4013839f0c16 0x2cbc33984ab107a) (w 0x1c05e80d9067e 0x1415986150006 0x7f2013c0110cb2 0xde03083a500d6)) (q (w 0x2c0401b80271249 0x24cc00b89550506 0x2cbc0d588cb107a 0x1401680d9067e) (w 0x1c05e80110cb2 0x9411040178006 0x9e14284f3008e 0x26c33a82670159)))))) (q (q (q (q (q (w 0xcfc318802100a6 0xa1430a889b12aa 0x2bec5a74021915a 0x23c34784c50992) (w 0x30406680eb0132 0xf0452b40378a7e 0x30ec49281d100c2 0xdc43d809b0042)) (q (w 0x1c1598027127e 0x22b448789490c62 0x226c4aa833f030a 0x5c0e481cb005a) (w 0x36419f8b2f0356 0x1400380bd107a 0xc46580110cb2 0x196417380048007))) (q (q (w 0x19c2001c0030022 0x17a42698259096a 0x226c5d6857b0a32 0x18c456482b10b6a) (w 0x16e45d140058cf2 0x2664473401189e6 0x236c06a8854802f 0xde2cf89ba8043)) (q (w 0x33c41e82f10005 0x1e054800711c6 0xe00382e50005 0x3a424b80a30379) (w 0x1ec0b782d10742 0x13cc4d28bd50a12 0x24dc3ed86170af6 0x150c2a7861f1286)))) (q (q (q (w 0xbfc00d88cf1252 0xc30c802d06e6 0x1d8c2a78768800f 0xcc0f38221038e) (w 0x47408f815505c2 0xacc0a3814902ae 0x3e2019c6730c2e 0x124424d81990046)) (q (w 0x52c01984c3092a 0x25b43ed89a50036 0x187c3f187910fb2 0x8e19f8003005a) (w 0x139a019c7eb117d 0x1f8c3c884c31442 0xe6001802d0c3e 0x126433854f10e1))) (q (q (w 0x20dc13682771619 0x2bb404b8351104e 0x5240b580490f4e 0x6c33980230072) (w 0x25e43f28737057e 0x2cbc094861f0fb2 0x8e001802d067e 0x7242848a530121)) (q (w 0x68c011857b09e6 0x187c3ed89a50036 0x8e001833f165e 0x228446085351185) (w 0x280404384948073 0xc30f87db134a 0x209c2a188348093 0x15ec0248b5101e6))))) (q (q (q (q (w 0x6c19f80230072 0x187c3ec89790fc6 0x61406f40238006 0x153c42940518936) (w 0x1e4400d8bab1092 0x32ca029c61f0fc6 0x28ec28482d100ca 0x15ec30b84f317aa)) (q (w 0x21242a1885480bf 0x8c029805f1756 0x1f6c3f189a50f22 0xb41b982ff0c3e) (w 0xc00d81a30c32 0x2b1c00280388047 0x68c19e8285110a 0x14439d8826800b))) (q (q (w 0x15ec02440338066 0x25b43c883a10066 0x1f643f18a010d9a 0x187c05e82d30fca) (w 0x6c00280070046 0x12ac016837305fe 0x2322002c0030c32 0x9a003c53b0a86)) (q (w 0x18c41bd80250562 0x13cc51d84f71056 0x8e3b2800701a6 0xe42019cb5101e5) (w 0xa6c4ba80450992 0x126c0cc81850066 0x1f8c4b689790f22 0x13dc011861f0fb2)))) (q (q (q (w 0x6c00287651072 0x1864016837305fe 0x2e7c02f40058006 0x2b1c44188c11192) (w 0xf4c2a9854d0ab2 0xdcc17f801b000a 0x160018619005a 0x8e46785431285)) (q (w 0x14651c8bcf0f61 0x1942029c35f1105 0x16b4142858302a2 0x17e3188679110a) (w 0x198402c83770d45 0x113c5e984e90cb6 0x25e43f287170892 0x126c02287e30f22))) (q (q (w 0x187c3ec896d093e 0x1324262807280d7 0x1c624f80450896 0x1d62a685591181) (w 0x269424d806b00e1 0x1e443ec896d0fb6 0x24b403bc61f0fc6 0xe428980fb105a)) (q (w 0xb400d888100ea 0x231403b40798006 0x17c3ab80790a9e 0x14c01682e71102) (w 0x144c00280fb105a 0xc00d80750072 0x28c00b8a008073 0x24a403d816f0f2e))))))) (q (q (q (q (q (q (w 0x14241d088cf0ab2 0xc00d8ca5046e 0x5e2bd8bd509e6 0x126c395844f0125) (w 0x130c32a8629005a 0x26944b689790922 0x5c30f87db0fb2 0x17c6528223046e)) (q (w 0x1402982e70c2e 0xe845ea85130b8e 0xe42bd84f30a12 0x195200bc0030036) (w 0x53a02fc57b184a 0x30bc26180030042 0x277406a814e8043 0x1a4010854313b6))) (q (q (w 0x19e46178ac90986 0x5c01c80530c62 0x1417380030036 0x1d649c80768043) (w 0xf4c07d882d11b6 0xc016801b158e 0x17d402c800080f3 0x3014330865b069e)) (q (w 0x1ac24f80450a2a 0x25b43ed801b0936 0x630f87d912f2 0x1e42a188c513b6) (w 0xb417380210046 0x13dc00280fb105a 0x5c56383d30072 0x3a200bc0030036)))) (q (q (q (w 0x162454285090146 0x18c42798247004e 0x1d244064021804a 0x5bc0298bf50042) (w 0x34c3b2805109e6 0xc00d894b000e 0x25e45a880768043 0x20ac011c61f0fb2)) (q (w 0xb4173894b0042 0xf4c00280fb105a 0x6c00b800700a2 0x1c446d40058006) (w 0xe5400d844f0a2a 0x5e5f28022800f 0x761a7801d0935 0x1f644b68aa1100d))) (q (q (w 0x8600280030c3e 0x210407180cf17d1 0x8e0f082f1084a 0xd04051899b0ca9) (w 0xcdc47380230b06 0x239c0028003005a 0x844475816d0422 0x140f080030036)) (q (w 0x126c22480708047 0x239c43f854d17a6 0x6c49b8951122e 0x1f644b687db134a) (w 0xa12012c7e30f22 0x9433c8885041e 0x8430081a90046 0x1b342898005005a))))) (q (q (q (q (w 0x86001861f0fca 0x7842128c9d100d 0x24dc29a89428047 0xb3c2c08b48804b) (w 0x9e29a84fb083e 0x1cfc08d889900d1 0x125426180270dda 0x1c5c00d80591402)) (q (w 0x52c3ed89a50fca 0x135430a836f1426 0x2cec24f849b008a 0x187c3ec896d0cf2) (w 0x14d446d40278006 0x9c012403991b2 0xc00d80210072 0x316c2248072804b))) (q (q (w 0x2f4c582849b0256 0x14d449c887302f2 0x20ca013c01b0a9a 0x21c424f80eb05e2) (w 0x25b43c88025004e 0x1430f87d90fc6 0x86001802d0042 0x198200bc513002d)) (q (w 0x181c2ca82e1068a 0xef4071852d13ea 0x25b44bc849b093e 0x960f08bef0c2e) (w 0x9e00180050042 0x2f942a6853500e9 0x8400d80270072 0x2028c003005a)))) (q (q (q (w 0x6c495892d0a82 0x9c01c805117ca 0xc01680210036 0x127c022804a8003) (w 0x863ec896d0936 0x7042e3802f0045 0xc000800509e6 0x1d2412388608047)) (q (w 0x2434018806500be 0x7042e3802f0c2e 0x13cc28483a1000a 0x2252013c0030af6) (w 0x2f5433c819503fe 0x9c47340318af6 0x9e00280010062 0x8424d83db17a5))) (q (q (w 0x1f8c3c887d912da 0x31406b80cf002e 0x5e00d861f1402 0x1e9c010c2f11051) (w 0x8c013801710d2 0x14241d08005005a 0xc000857b09e6 0x8e1788840802f)) (q (w 0x124406784c3185e 0x15ec28483a11402 0x187c3ed89a5000a 0xf8c03340278006) (w 0x42c082831d0076 0x33c0c28a010092 0x1f6c5f284f70036 0xb430f87e50d9a)))))) (q (q (q (q (q (w 0x23440f40318006 0x17f401882f11082 0xbc2bd8749004e 0x400180050b8e) (w 0x8e0118004804f 0x210c01cc17909cd 0x30bc4dc80690986 0x1f8c3c880230cf2)) (q (w 0x15ec3a4861f0062 0xb42e38001005e 0x17c2011c0270006 0x1f8c135879114c2) (w 0x212c0bf861f120a 0x26e402684c3063a 0x8c473814d0cf2 0x15ec27b8003005a))) (q (q (w 0x8e00285c70002 0x125424b83d704a5 0x1a013c04500b2 0xd3c5e9866107b6) (w 0x1ac5a8849f004e 0x13dc00d80310936 0x25e44b687db134a 0x187c3f187910fb2)) (q (w 0x42bd8003005a 0xe3a003c023002e 0x61401980e718b6 0x1143f1879112f2) (w 0x1f644b6849f0936 0x150446980210c3e 0xb401184f70036 0x1c001801711b6)))) (q (q (q (w 0x12000c0050002 0x6000800785ca 0x13a401f84490add 0x1e44085849b16a2) (w 0x1b344d2896d12f2 0x1f643f180e70992 0x25d453387e50fb6 0xa6c0c2861f1402)) (q (w 0x151c61d8878802f 0x7c126803d0556 0x42c07180ed01ce 0x10b4431801b020a) (w 0xb9445e8497092a 0x5c64288d503c2 0x61400d88ff07a6 0x1f9438b86cd0fb2))) (q (q (w 0x8630f87db134a 0x8406782e51179 0x6c4f88005005a 0x7ca010c0030002) (w 0x6c00080211206 0xbc400240218006 0xa010c0210047 0x1462483bd17ee)) (q (w 0x6141d540058042 0x1f644b68835093e 0x269424a842d0726 0x9e500861f0fb6) (w 0x20ec0378185105d 0x9c29d8963128a 0x6c00284c518a2 0x1b3401084f70002))))) (q (q (q (q (w 0x10b43ec896d0fca 0x187c3ed89a5092a 0x86001802d1402 0x1446d80cf1069) (w 0x6c01086bb0a76 0x1c01180010006 0xe006821e8003 0xabc07387110599)) (q (w 0x17244fb8746800b 0xc34c834d03ae 0x16c02b8185000a 0x75c01b87048007) (w 0x860738974801b 0x75c006831f0085 0x16c00181ad0d32 0x614010828300ae))) (q (q (w 0xb3c0dd87ec8007 0x30140ac400d842a 0x27844bc87950e8e 0xd3436286c30d9a) (w 0xc4dd810b0692 0x13a2001c283030a 0x259c0824023831e 0x32013c0eb09d2)) (q (w 0x3b4036400d8b92 0xd341368380805b 0xc6602870c805f 0x1ca019cb5112a1) (w 0xde24d849f008a 0x24541ec84fd03f9 0x1d4437c84750506 0x33c082403b8676)))) (q (q (q (w 0x7dc15282c88087 0x12e334848c8093 0x2d92026c0011161 0x25c2028c1850506) (w 0x6cc0024053830e 0x13cc3fa4005817e 0x1962c2893a80bf 0x8e14181850045)) (q (w 0x7a2033c00111c9 0x11b401840698012 0x15d42ee87fb03ae 0x2af43e187ad0ae6) (w 0x165c0688aab15aa 0x2b3444b403189de 0x12045d9406b8c1a 0x1c61d18a9480db))) (q (q (w 0x66a039c2650919 0xf203ac4e912da 0x1de24b8495085a 0x1e630b83cd0dfd) (w 0xba405e8a0112b5 0x142c1d0823f05ae 0xacc27981c90a1a 0xa14039852a80ff)) (q (w 0x20630b804705ba 0xb82041c2df0175 0x185c0f2819d04ca 0xf3c3ef8080810f) (w 0xb8422e830f002a 0xacc27986170fea 0x180c10c8013001e 0x52040c48b016e))))))))) (q (q (q (q (q (q (q (w 0xee403dc58f00f6 0xb44286850b0876 0x13cc30b80470662 0x122c30182190016) (w 0xb74040852a8017 0x2e27986170016 0x170c00a87df079d 0x3c3fa852b08ba)) (q (w 0x2c30587810c76 0x4c30b84f30566 0x1ea040c219043a 0x1f24286850b0876) (w 0x18ec040808305aa 0x2c30583170c6a 0xacc27986170432 0x88451d807e8017))) (q (q (w 0x2c00984f303ca 0x142c2bf807280f7 0x182c11082d50cce 0x2c405a808705c2) (w 0x117400580130566 0x13cc03d852b0fea 0x8fc16b40738c2e 0x5203fc1c90a16)) (q (w 0x256a00ac16f0c66 0xf3c3058015184e 0x21c17480e3016e 0x1174039807f0442) (w 0x1ec3fa852b077a 0x185c00780130016 0xc42005c2b309e6 0x106c16b8221073a)))) (q (q (q (w 0x142c1e787c90afe 0x2600481cb0db2 0x2e6430f8085002d 0x256c4af88fb129a) (w 0x882007c2e3000e 0x1fc16b858f0662 0x143428587c9076e 0xe6c0e586d90012)) (q (w 0x14a40ce81a503ce 0xacc27986170a56 0x1e41dc40098016 0x93c28581cb16b6) (w 0x182c1ce84150b1e 0xacc27986170f02 0x242d680070016 0x1f2403c8398800f))) (q (q (w 0x72403f850d006a 0x4e00582b309e6 0x4c00382e9001d 0xe6c36c83ce800f) (w 0x16f404387f5009e 0xacc279800703ca 0x1e02680090016 0x2652004c2650095)) (q (w 0xa0402e400b8cfa 0x4e0b98026801f 0x255a00ac5510075 0xda00bc8cd0aaa) (w 0xa1457740278066 0x153c46640338c2a 0x6140314035926a 0x6ac4d28a8a8077))))) (q (q (q (q (w 0x12e0858b650d8a 0x32a026ca4d13d5 0x13e02d83ad1526 0x1b0c366879500e9) (w 0x1e0c3ca867e80bb 0xba463f88e480c7 0x7c4ad807718d2 0x2d642fa84970c3e)) (q (w 0x1f6424d8a470ffa 0x112423784690eda 0x1c5c48984e900ea 0x31fc466401f80c6) (w 0x256c17482f311ca 0x17d424b861f007e 0x1f7424d844f0cb6 0x1e344d2896d12f2))) (q (q (w 0x1c5c00f878b0f12 0x2534147401f80c6 0x213c493403f92b6 0xe84085805507c6) (w 0x1b3407d84ab1402 0x187c3ec896d0fca 0x2d3a02ac95b0036 0x139c0228449098a)) (q (w 0x126c62d84e9093e 0x1540668913129a 0x1f643f1896d0f22 0x5a02ac95b0c3e) (w 0x12141fd406385d6 0x126c1de83d7124e 0x28043ec83a112da 0x3ec255801b0c3e)))) (q (q (q (w 0x256c02a81831036 0x61447d8063007e 0xfe4ad801b00aa 0x1fba012c02512b5) (w 0x9c1a6807506ee 0x165426284c90cc2 0x16429484950e8e 0x127c00e83bd008a)) (q (w 0x25b44bc87910936 0x1f643f18717134a 0x187c47287e50fb6 0xd42ac84f3000e) (w 0x144c30b8025119a 0x257c00d8913129a 0x150c3dd401d92b6 0xfc41f895b0036))) (q (q (w 0x23ea00ec01d1282 0xfc41f801d05da 0x9601f8c64803b 0x150c4a08c9b0ac1) (w 0x944668017006a 0x5e4ad801b003a 0xb45a280e70079 0x269436384970086)) (q (w 0x1a4a00dc72f0e62 0x173c03b8ab9134a 0x10c0168b4501ce 0x162c127401d98da) (w 0x269424b83a117ae 0x11c110801d0d8a 0x132400d8af5063a 0x61427984f714ce)))))) (q (q (q (q (q (w 0x2394228883f003b 0x23ec003836f05ea 0x22c4489894d06c6 0x16b44ab85bb119a) (w 0x2f5a012c01717b6 0x18dc206858b0762 0x9e00888b10f02 0x253447284510039)) (q (w 0x255c46688b11226 0x16b400482e9107e 0x9c012866313be 0x445ed85bb124e) (w 0x2600b84bb002e 0x292008c4bb002d 0x1144021801d0d96 0x44141800711ca))) (q (q (w 0x253441f80eb02e6 0x16b44ab88b11226 0x2f6c2dd8927004e 0x2443e82f5002e) (w 0x2f6c2d689570aae 0xa1200ec017119a 0x16b403585ad0156 0x255c53c89270016)) (q (w 0x7449a854b0aa2 0x196446680171162 0x7617480168017 0xcc300857f022d) (w 0x12c2012c60d0cde 0x97430381cd00d2 0x1b408b85e7045e 0x10342be87d30902)))) (q (q (q (w 0xdbc601802509aa 0x25d407180eb10fa 0x114417788fb030a 0x2e4c252883f003a) (w 0x255c53c8935124e 0x250429f85390a8a 0x5c45886590016 0x22424d400b919a)) (q (w 0x76362877b168a 0xc7c35f805d1689 0x2694113874700ee 0x6c017801d13c2) (w 0x25d401084c901da 0x6e0c28a6718da 0x244c4a688e508a2 0x23ec174801d907e))) (q (q (w 0x14e42a282f505de 0x5c005895f119a 0x173c5ba8776804b 0x11440c28975092e) (w 0x156c17a87b3107e 0x1c00b86191226 0x2a4a013c941126a 0x184014810b07be)) (q (w 0x645fe402d830a 0xb401383a1007a 0x25d401084c901da 0x11440c2800314ce) (w 0x165447282f5107e 0x24d45ed84f3000e 0x233400b8913129a 0x2c4af80251282))))) (q (q (q (q (w 0x17400f810a8007 0x1e4ba80ed0042 0xdc2e78b750f05 0x25d42648007081e) (w 0x25340c28a6718da 0xbd441f40199226 0x8600b8019003f 0x1142013c2f5002d)) (q (w 0x84013802d85d2 0x5c005895f119a 0x23340018551004a 0x19a001c0170976) (w 0x1aa005c01705d2 0x54a012c67d0b5a 0x18e42068481149e 0x19c433684d50c0a))) (q (q (w 0xbe1b78c031162 0xce31b84d50cdd 0xae293802b03d1 0xae4110829900c9) (w 0xe8440d802b05c2 0x22c40d9804d001e 0x1b8a007c481119a 0x15f41d885090056)) (q (w 0x1034240800f126a 0x9401785b50066 0x184433e836f1806 0x13c003851c801f) (w 0x84533801b0992 0x3ac43e800f12be 0x11440c2897501c6 0xc489894d107e)))) (q (q (q (w 0x2334008800b057e 0x5c17a801707a6 0x20fc2288272801f 0x6e008800b057e) (w 0x257c00384c514d1 0x2e4c0388497092a 0x39c07686c5134a 0x6c0c280610216)) (q (w 0x9c41f84a908a2 0x2c15f8017129a 0x3c49388cd0022 0x2840298040800f) (w 0x1bf409e81fd001f 0x3143d283610e6e 0x13431780cf01ae 0x314007401b8366))) (q (q (w 0xec636400f819e 0x1a74348809d0d5e 0x172401d8a148043 0x131455d870d0d62) (w 0xb3438a8775092a 0x74c0078021055e 0x1f1452581fd12c6 0x6cc39786f50ef6)) (q (w 0xa0c00d83ad0752 0x131403e8094801f 0x31fc24a82ad054a 0x50c2ba89a513c2) (w 0x122010c1b306c2 0xe402c40258142 0x1bec4b68791093e 0x31424780250de6))))))) (q (q (q (q (q (w 0xd840a185750042 0xea40d9800f13c2 0x3e141801b075a 0x233427b82f50039) (w 0x10a400b801105d2 0xc200dc00712ae 0x6c49a800f03aa 0xc489894d0852)) (q (w 0x239446689570506 0x5c003801105d2 0x20fc22880188037 0x2334008801705d2) (w 0x6600b82f50036 0xbd441f84510051 0x5c174801908ea 0x44466800712ae))) (q (q (w 0x250402f89348033 0xef41e081d1002a 0x42c0af8a9b0d92 0x61400389570506) (w 0xb446680610022 0x560138017107e 0x6cc007805716c9 0x2a7a007c1850506)) (q (w 0x6e0ea80ed00ae 0x125c4b188b300dd 0x1b344d2896d0f2a 0x42c0d886c50d86) (w 0x760c28c6d00a2 0x258c010c8b308a9 0x1b344b6878b0086 0x963bb876d134a)))) (q (q (q (w 0x1324073868f00dd 0x9424b849500ee 0x3c00d801d00b6 0x20fc228818518da) (w 0x244c4a68941004e 0x1c4ab82830006 0x4400582bf002a 0x1a64006400f919a)) (q (w 0x128c38b893501ce 0x113c2d087950012 0x4c01184e910fa 0xc489894d08da) (w 0x644af800712ae 0x440c2800f002a 0x16c02b800b019e 0x1434e4009919a))) (q (q (w 0x2752002c06f081e 0x31b400284c9085e 0x840214005819e 0x1ddc4d286cd0f16) (w 0x16c0048005092e 0xc489894d00ae 0x233400a89570506 0x61400380cf18da)) (q (w 0x12a002c00b0022 0x1440d9893509e6 0xc0c280cf000a 0x2c00389570506) (w 0x7c00788cd0022 0x400b82f3002e 0x0 0x0))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h42 h43 h47 h48 h58 h59 h62 h64 h91 h92 h112 h116 h122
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
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u44 := (R u48 (R u43 (R u42 Z2224 42) 43) 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3895,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u92 Z1020 92),(R Z1868 u116 116),(R u121 Z2939 121)⟩,⟨⟨Z293,Z3981,Z293,Z293⟩,Z1199,Z2049,Z3299⟩,⟨⟨Z570,Z4087,Z570,Z570⟩,(R u21 Z1449 21),(R Z2563 u58 58),Z3521⟩,⟨Z794,(R (R Z1631 u28 28) u64 64),Z2793,Z3722⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3919,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 (R Z1904 u69 69) 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z401,Z4006,Z401,Z401⟩,Z1229,(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3331⟩,⟨⟨Z648,Z4109,Z648,Z648⟩,Z1511,(R Z2618 u59 59),Z3603⟩,⟨(R u21 (R u1 Z849 1) 21),Z1712,Z2816,Z3780⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3939,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1112 85),(R u101 Z1940 101),Z3192⟩,⟨⟨(R u42 Z463 42),Z4026,(R u42 Z463 42),(R u42 Z463 42)⟩,Z1293,Z2325,Z3430⟩,⟨⟨Z719,(R Z4152 u62 62),Z719,Z719⟩,Z1546,Z2655,Z3639⟩,⟨Z922,(R u43 Z1773 43),Z2855,Z3825⟩⟩,⟨⟨⟨Z161,Z3960,Z161,Z161⟩,(R u85 Z1168 85),(R u101 Z1998 101),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨(R Z509 u106 106),Z4046,(R Z509 u106 106),(R Z509 u106 106)⟩,(R u91 Z1393 91),(R u48 Z2450 48),Z3488⟩,⟨Z771,Z1588,(R u37 (R u21 Z2710 21) 37),Z3670⟩,⟨(R u91 Z971 91),Z1831,Z2887,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3900,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1038 u116 116),(R u37 Z1875 37),(R u121 Z2944 121)⟩,⟨⟨Z334,Z3987,Z334,Z334⟩,Z1206,(R Z2061 u112 112),(R Z3313 u112 112)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4094,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u21 Z1458 21),(R (R Z2588 u116 116) u122 122),Z3547⟩,⟨Z804,(R u92 Z1639 92),Z2797,Z3758⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3923,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1080 21),(R u37 Z1908 37),Z3105⟩,⟨⟨Z406,Z4010,Z406,Z406⟩,Z1234,(R (R (R Z2271 u106 106) u107 107) u112 112),Z3339⟩,⟨⟨Z671,Z4113,Z671,Z671⟩,(R Z1524 u62 62),(R Z2641 u116 116),Z3612⟩,⟨(R u85 (R u65 Z875 65) 85),(R u42 Z1729 42),Z2829,Z3786⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3943,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1132 21),(R u37 Z1959 37),Z3199⟩,⟨⟨(R u42 Z472 42),Z4030,(R u42 Z472 42),(R u42 Z472 42)⟩,(R (R Z1310 u28 28) u58 58),(R u48 (R u42 Z2340 42) 48),Z3436⟩,⟨⟨Z723,Z4156,Z723,Z723⟩,Z1557,Z2659,Z3651⟩,⟨Z927,Z1788,Z2862,Z3829⟩⟩,⟨⟨⟨Z174,Z3964,Z174,Z174⟩,Z1180,(R u48 Z2016 48),Z3257⟩,⟨⟨Z517,Z4065,Z517,Z517⟩,(R u92 (R u91 Z1424 91) 92),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3500⟩,⟨Z776,Z1595,(R u101 (R u85 Z2736 85) 101),Z3694⟩,⟨Z985,(R Z1843 u44 44),(R Z2907 u116 116),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3910,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1053 21),(R u101 Z1889 101),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z347 u69 69),Z3992,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1218,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3319⟩,⟨⟨(R u92 Z608 92),Z4098,(R u92 Z608 92),(R u92 Z608 92)⟩,(R u85 Z1482 85),(R (R Z2593 u116 116) u122 122),Z3564⟩,⟨Z811,Z1656,Z2803,Z3762⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3928,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1104 85),(R u37 Z1913 37),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z434 65),(R Z4014 u62 62),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1256 u27 27),(R u37 Z2285 37),Z3359⟩,⟨⟨Z702,Z4144,Z702,Z702⟩,Z1533,Z2646,Z3616⟩,⟨Z897,Z1750,Z2839,Z3792⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3949,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1142 21),(R u37 Z1971 37),(R Z3206 u122 122)⟩,⟨⟨Z476,Z4035,Z476,Z476⟩,(R u92 Z1325 92),Z2375,Z3443⟩,⟨⟨(R Z748 u47 47),Z4160,(R Z748 u47 47),(R Z748 u47 47)⟩,Z1569,Z2663,Z3656⟩,⟨Z936,(R Z1817 u107 107),Z2875,Z3833⟩⟩,⟨⟨⟨Z182,Z3973,Z182,Z182⟩,Z1189,(R u48 Z2022 48),Z3261⟩,⟨⟨(R u43 Z530 43),Z4072,(R u43 Z530 43),(R u43 Z530 43)⟩,(R u92 (R u91 Z1428 91) 92),Z2511,Z3506⟩,⟨Z783,Z1599,Z2753,Z3710⟩,⟨Z1001,Z1849,(R Z2911 u116 116),Z3875⟩⟩⟩,⟨⟨⟨⟨Z35,Z3915,Z35,Z35⟩,(R u85 Z1062 85),(R u101 Z1894 101),Z3052⟩,⟨⟨Z372,Z4002,Z372,Z372⟩,Z1224,(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3325⟩,⟨⟨(R Z642 u5 5),Z4102,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u85 Z1493 85),Z2610,Z3598⟩,⟨Z830,(R u101 (R u65 Z1692 65) 101),Z2812,Z3773⟩⟩,⟨⟨⟨Z88,Z3935,Z88,Z88⟩,(R u85 Z1108 85),(R u101 Z1936 101),(R u121 Z3144 121)⟩,⟨⟨(R u65 Z450 65),Z4019,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 (R u91 Z1274 91) 121),(R u101 Z2313 101),Z3412⟩,⟨⟨Z713,Z4148,Z713,Z713⟩,Z1542,Z2651,Z3620⟩,⟨Z902,(R Z1760 u106 106),Z2849,Z3817⟩⟩,⟨⟨⟨Z151,Z3956,Z151,Z151⟩,(R u85 Z1157 85),(R u101 Z1987 101),Z3211⟩,⟨⟨Z480,Z4042,Z480,Z480⟩,(R u92 (R u91 Z1368 91) 92),(R (R Z2429 u107 107) u112 112),Z3454⟩,⟨⟨Z760,Z4164,Z760,Z760⟩,Z1583,Z2667,Z3663⟩,⟨(R Z962 u27 27),Z1822,Z2882,Z3858⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3977,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1194,Z2034,Z3292⟩,⟨⟨(R u91 Z555 91),Z4076,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u92 Z1432 92),Z2551,Z3512⟩,⟨(R u48 Z787 48),Z1614,(R Z2778 u62 62),Z3716⟩,⟨(R Z1013 u28 28),Z1862,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3896,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1021,(R Z1869 u116 116),(R u121 Z2940 121)⟩,⟨⟨(R Z298 u69 69),Z3982,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1200,Z2050,Z3301⟩,⟨⟨Z576,Z4088,Z576,Z576⟩,(R u21 Z1452 21),(R Z2565 u58 58),Z3522⟩,⟨(R u48 Z795 48),(R (R Z1632 u28 28) u64 64),Z2794,Z3724⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3920,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1076,Z1905,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z403,Z4007,Z403,Z403⟩,Z1230,(R (R (R u43 (R Z2196 u41 41) 43) u47 47) u59 59),Z3333⟩,⟨⟨Z650,Z4110,Z650,Z650⟩,Z1512,(R Z2619 u59 59),Z3604⟩,⟨(R u85 (R u65 Z862 65) 85),(R u42 Z1723 42),Z2823,Z3782⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3940,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1129,(R u101 Z1941 101),Z3193⟩,⟨⟨Z465,Z4027,Z465,Z465⟩,Z1294,Z2329,Z3432⟩,⟨⟨Z720,Z4153,Z720,Z720⟩,Z1547,Z2656,Z3641⟩,⟨Z924,(R u43 Z1774 43),Z2856,Z3826⟩⟩,⟨⟨⟨Z163,Z3961,Z163,Z163⟩,(R u85 Z1169 85),(R u101 Z2000 101),Z3245⟩,⟨⟨Z512,Z4047,Z512,Z512⟩,(R u92 (R u91 Z1421 91) 92),(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3495⟩,⟨Z772,Z1589,(R u37 (R u21 Z2716 21) 37),Z3680⟩,⟨Z972,Z1834,Z2899,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3901,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1044 21),(R u37 Z1879 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z335,Z3988,Z335,Z335⟩,Z1215,(R u121 Z2109 121),(R Z3315 u112 112)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4095,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u21 Z1462 21),(R (R Z2589 u116 116) u122 122),Z3559⟩,⟨Z805,(R u92 Z1643 92),Z2798,Z3759⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3925,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1081 21),(R u37 Z1909 37),(R u57 Z3117 57)⟩,⟨⟨(R u1 Z408 1),Z4011,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1235,(R (R (R Z2272 u106 106) u107 107) u112 112),Z3341⟩,⟨⟨Z678,Z4141,Z678,Z678⟩,(R Z1525 u62 62),(R Z2642 u116 116),Z3613⟩,⟨Z883,(R u42 Z1730 42),Z2830,Z3787⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3944,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1133 21),(R u37 Z1961 37),Z3200⟩,⟨⟨Z473,Z4031,Z473,Z473⟩,(R (R Z1311 u28 28) u58 58),(R u48 (R u42 Z2342 42) 48),Z3437⟩,⟨⟨Z724,Z4157,Z724,Z724⟩,Z1561,Z2660,Z3652⟩,⟨Z929,Z1797,Z2863,Z3830⟩⟩,⟨⟨⟨Z176,Z3966,Z176,Z176⟩,Z1182,Z2017,Z3258⟩,⟨⟨(R u43 Z519 43),Z4066,(R u43 Z519 43),(R u43 Z519 43)⟩,(R u92 (R u91 Z1425 91) 92),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3501⟩,⟨Z777,(R u91 Z1596 91),(R u101 (R u85 Z2742 85) 101),Z3696⟩,⟨Z989,(R Z1844 u44 44),(R Z2908 u116 116),Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3912,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1057 21),(R u101 Z1890 101),(R u121 Z3036 121)⟩,⟨⟨(R Z349 u69 69),Z3993,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1221,(R (R u42 (R Z2139 u41 41) 42) u44 44),Z3321⟩,⟨⟨(R u92 Z610 92),(R Z4099 u62 62),(R u92 Z610 92),(R u92 Z610 92)⟩,(R u85 Z1484 85),Z2594,Z3568⟩,⟨Z814,(R u37 (R u1 Z1666 1) 37),Z2804,Z3763⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3932,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1105 85),(R u101 Z1932 101),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z437 65),Z4015,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 (R u91 Z1265 91) 121),(R (R Z2299 u41 41) u47 47),Z3375⟩,⟨⟨Z703,Z4145,Z703,Z703⟩,Z1536,Z2648,Z3617⟩,⟨Z898,Z1751,Z2840,Z3800⟩⟩,⟨⟨⟨Z139,Z3953,Z139,Z139⟩,(R u21 Z1144 21),(R Z1983 u47 47),(R Z3207 u122 122)⟩,⟨⟨(R u42 Z477 42),Z4036,(R u42 Z477 42),(R u42 Z477 42)⟩,(R u92 Z1326 92),(R (R Z2377 u106 106) u112 112),Z3445⟩,⟨⟨(R Z749 u47 47),Z4161,(R Z749 u47 47),(R Z749 u47 47)⟩,Z1573,Z2664,Z3658⟩,⟨Z943,Z1818,Z2878,Z3835⟩⟩,⟨⟨⟨Z185,Z3974,Z185,Z185⟩,Z1190,(R u48 Z2025 48),Z3262⟩,⟨⟨(R Z533 u27 27),Z4073,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u92 (R u91 Z1429 91) 92),(R u121 Z2516 121),Z3508⟩,⟨(R u48 Z784 48),Z1606,Z2765,Z3712⟩,⟨Z1005,Z1855,(R u57 Z2923 57),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3916 u62 62),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1064 85),(R u101 Z1895 101),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z395,Z4003,Z395,Z395⟩,Z1226,(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u47 47) u59 59),Z3326⟩,⟨⟨(R Z643 u5 5),Z4106,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1496,Z2613,Z3599⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1698 65) 101),Z2813,Z3774⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3936,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1109 85),(R u101 Z1937 101),(R u121 Z3150 121)⟩,⟨⟨Z455,Z4020,Z455,Z455⟩,(R u121 (R u91 Z1277 91) 121),(R u101 Z2316 101),Z3424⟩,⟨⟨Z715,Z4149,Z715,Z715⟩,Z1543,Z2652,Z3632⟩,⟨Z903,(R Z1763 u106 106),Z2850,Z3821⟩⟩,⟨⟨⟨Z155,Z3957,Z155,Z155⟩,(R u85 Z1158 85),(R u101 Z1995 101),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨Z486,Z4043,Z486,Z486⟩,(R u92 (R u91 Z1369 91) 92),(R (R Z2430 u107 107) u112 112),Z3458⟩,⟨⟨Z761,(R Z4165 u62 62),Z761,Z761⟩,(R u91 Z1584 91),Z2668,Z3665⟩,⟨(R u91 Z967 91),Z1824,(R Z2883 u64 64),Z3859⟩⟩,⟨⟨⟨Z284,Z3978,Z284,Z284⟩,Z1195,Z2043,Z3294⟩,⟨⟨Z565,(R Z4077 u62 62),Z565,Z565⟩,(R u92 Z1434 92),Z2557,Z3514⟩,⟨Z788,Z1620,Z2790,Z3718⟩,⟨(R Z1014 u28 28),(R Z1865 u116 116),(R u121 Z2935 121),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3898,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u92 Z1023 92),(R Z1870 u116 116),(R u121 Z2941 121)⟩,⟨⟨(R Z323 u5 5),Z3983,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1201,Z2056,Z3303⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4090,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u21 Z1455 21),(R Z2566 u58 58),Z3524⟩,⟨(R u48 Z796 48),(R u92 Z1633 92),Z2795,Z3735⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3921,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1077 21),(R u37 Z1906 37),(R u92 Z3097 92)⟩,⟨⟨Z404,Z4008,Z404,Z404⟩,Z1232,Z2269,Z3335⟩,⟨⟨Z651,Z4111,Z651,Z651⟩,Z1514,Z2636,Z3608⟩,⟨(R u85 (R u65 Z868 65) 85),(R u42 Z1726 42),Z2824,Z3783⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3941,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1130 21),Z1957,Z3194⟩,⟨⟨(R u42 Z469 42),Z4028,(R u42 Z469 42),(R u42 Z469 42)⟩,Z1296,(R u48 (R u42 Z2330 42) 48),Z3433⟩,⟨⟨Z721,Z4154,Z721,Z721⟩,Z1553,Z2657,Z3644⟩,⟨Z925,(R u43 Z1782 43),Z2858,Z3827⟩⟩,⟨⟨⟨Z164,Z3962,Z164,Z164⟩,(R u85 Z1170 85),Z2009,Z3247⟩,⟨⟨Z513,(R Z4048 u62 62),Z513,Z513⟩,(R u92 (R u91 Z1422 91) 92),(R u48 (R (R Z2457 u44 44) u47 47) 48),Z3496⟩,⟨Z773,(R u91 Z1591 91),(R u37 (R u21 Z2719 21) 37),Z3689⟩,⟨(R u91 Z980 91),(R Z1839 u44 44),Z2905,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3903,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1046 21),(R u37 Z1880 37),(R u121 Z3026 121)⟩,⟨⟨Z344,Z3989,Z344,Z344⟩,Z1216,(R (R Z2112 u106 106) u107 107),Z3317⟩,⟨⟨(R u92 Z605 92),Z4096,(R u92 Z605 92),(R u92 Z605 92)⟩,(R u21 Z1467 21),(R (R Z2591 u116 116) u122 122),Z3560⟩,⟨Z806,(R u92 Z1650 92),Z2799,Z3760⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3926,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1085 21),(R u37 Z1910 37),(R u57 Z3118 57)⟩,⟨⟨(R u1 Z420 1),Z4012,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 Z1242 57),Z2276,Z3351⟩,⟨⟨Z697,Z4142,Z697,Z697⟩,Z1530,(R Z2644 u116 116),Z3614⟩,⟨Z894,(R u42 Z1732 42),Z2837,Z3789⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3946,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1140 21),(R u37 Z1962 37),Z3204⟩,⟨⟨(R u42 Z474 42),(R Z4032 u62 62),(R u42 Z474 42),(R u42 Z474 42)⟩,(R (R Z1312 u28 28) u58 58),(R u42 Z2347 42),Z3439⟩,⟨⟨Z730,(R Z4158 u62 62),Z730,Z730⟩,Z1562,Z2661,Z3653⟩,⟨Z930,Z1801,Z2866,Z3831⟩⟩,⟨⟨⟨Z178,Z3967,Z178,Z178⟩,Z1187,(R u48 Z2019 48),Z3259⟩,⟨⟨(R u43 Z521 43),Z4067,(R u43 Z521 43),(R u43 Z521 43)⟩,(R u92 (R u91 Z1426 91) 92),Z2488,Z3503⟩,⟨Z778,(R u91 Z1597 91),(R u101 (R u85 Z2745 85) 101),Z3707⟩,⟨Z990,Z1845,Z2909,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3913,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1891 101),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z353,Z3994,Z353,Z353⟩,Z1222,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3322⟩,⟨⟨Z613,(R Z4100 u62 62),Z613,Z613⟩,(R u85 Z1487 85),Z2600,Z3569⟩,⟨Z815,(R u37 (R u1 Z1672 1) 37),Z2806,Z3764⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3933,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1106 85),(R u101 Z1933 101),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z441 65),Z4016,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1268 121),(R u101 Z2304 101),Z3388⟩,⟨⟨Z705,(R Z4146 u62 62),Z705,Z705⟩,Z1539,Z2649,Z3618⟩,⟨Z899,Z1754,Z2841,Z3810⟩⟩,⟨⟨⟨Z141,Z3954,Z141,Z141⟩,(R u21 Z1145 21),(R u101 Z1985 101),(R Z3209 u122 122)⟩,⟨⟨(R u42 Z478 42),Z4037,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u92 Z1328 92),Z2424,Z3446⟩,⟨⟨Z751,Z4162,Z751,Z751⟩,(R Z1574 u27 27),Z2665,Z3660⟩,⟨Z946,Z1819,(R Z2880 u64 64),Z3841⟩⟩,⟨⟨⟨Z186,Z3975,Z186,Z186⟩,Z1191,(R u48 Z2028 48),Z3263⟩,⟨⟨(R u91 Z544 91),Z4074,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u92 (R u91 Z1430 91) 92),Z2537,Z3509⟩,⟨Z785,Z1608,Z2766,Z3713⟩,⟨(R Z1010 u28 28),Z1857,(R u57 Z2925 57),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3917,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1066 85),(R u101 Z1896 101),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z399,Z4004,Z399,Z399⟩,Z1227,(R (R (R u43 (R Z2192 u41 41) 43) u44 44) u47 47),Z3327⟩,⟨⟨Z645,Z4107,Z645,Z645⟩,Z1500,(R Z2615 u59 59),Z3601⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1703 65) 101),Z2814,Z3775⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3937,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1110 85),(R u101 Z1938 101),Z3186⟩,⟨⟨Z459,Z4021,Z459,Z459⟩,(R u121 Z1280 121),(R u101 Z2317 101),Z3427⟩,⟨⟨Z717,Z4150,Z717,Z717⟩,Z1544,Z2653,Z3635⟩,⟨Z906,Z1765,Z2851,Z3823⟩⟩,⟨⟨⟨Z158,Z3958,Z158,Z158⟩,(R u85 Z1159 85),(R u101 Z1996 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z496,Z4044,Z496,Z496⟩,(R u92 (R u91 Z1372 91) 92),(R (R Z2431 u107 107) u112 112),Z3460⟩,⟨⟨Z763,Z4166,Z763,Z763⟩,(R u91 Z1585 91),Z2672,Z3666⟩,⟨Z969,Z1825,(R Z2884 u64 64),Z3860⟩⟩,⟨⟨⟨Z287,(R Z3979 u62 62),Z287,Z287⟩,Z1196,Z2044,Z3295⟩,⟨⟨Z566,Z4078,Z566,Z566⟩,(R u92 Z1437 92),Z2560,Z3515⟩,⟨(R u48 Z790 48),(R (R Z1628 u28 28) u64 64),Z2791,Z3719⟩,⟨(R Z1015 u28 28),Z1866,(R u121 Z2936 121),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3899,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u92 Z1026 92),(R u37 Z1873 37),(R u121 Z2943 121)⟩,⟨⟨Z331,Z3984,Z331,Z331⟩,Z1202,(R Z2058 u112 112),Z3305⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4092,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u21 Z1456 21),(R Z2567 u58 58),Z3525⟩,⟨(R u48 Z797 48),(R u92 Z1637 92),Z2796,Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3922,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1078 21),(R u37 Z1907 37),(R (R Z3099 u116 116) u122 122)⟩,⟨⟨Z405,Z4009,Z405,Z405⟩,Z1233,(R (R (R Z2270 u106 106) u107 107) u112 112),Z3337⟩,⟨⟨Z654,(R Z4112 u62 62),Z654,Z654⟩,Z1517,Z2639,Z3611⟩,⟨(R u85 (R u65 Z873 65) 85),(R u42 Z1727 42),Z2826,Z3784⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3942,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1131 21),Z1958,Z3198⟩,⟨⟨Z471,Z4029,Z471,Z471⟩,Z1305,(R u42 Z2336 42),Z3434⟩,⟨⟨Z722,Z4155,Z722,Z722⟩,Z1556,Z2658,Z3645⟩,⟨Z926,(R u43 Z1785 43),Z2859,Z3828⟩⟩,⟨⟨⟨Z172,Z3963,Z172,Z172⟩,(R u85 Z1171 85),Z2011,Z3252⟩,⟨⟨(R u43 Z516 43),Z4049,(R u43 Z516 43),(R u43 Z516 43)⟩,(R u92 (R u91 Z1423 91) 92),(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3498⟩,⟨Z775,(R u91 Z1592 91),(R u37 (R u21 Z2720 21) 37),Z3690⟩,⟨(R u91 Z982 91),(R Z1842 u44 44),(R Z2906 u116 116),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3905,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1050 21),(R u37 (R Z1888 u5 5) 37),(R u121 Z3027 121)⟩,⟨⟨Z346,Z3991,Z346,Z346⟩,Z1217,(R u42 Z2135 42),Z3318⟩,⟨⟨(R u92 Z607 92),Z4097,(R u92 Z607 92),(R u92 Z607 92)⟩,(R u85 Z1475 85),(R Z2592 u122 122),Z3563⟩,⟨Z808,(R u92 Z1651 92),Z2802,Z3761⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3927,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1103 85),(R u37 Z1911 37),(R Z3129 u62 62)⟩,⟨⟨(R Z429 u41 41),(R Z4013 u62 62),(R Z429 u41 41),(R Z429 u41 41)⟩,(R u57 Z1245 57),(R u37 Z2284 37),Z3352⟩,⟨⟨Z701,Z4143,Z701,Z701⟩,Z1532,(R Z2645 u116 116),Z3615⟩,⟨Z896,Z1735,Z2838,Z3791⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3947,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1141 21),(R u37 Z1970 37),(R Z3205 u122 122)⟩,⟨⟨(R u42 Z475 42),Z4033,(R u42 Z475 42),(R u42 Z475 42)⟩,(R (R Z1314 u28 28) u58 58),Z2365,Z3441⟩,⟨⟨(R Z747 u47 47),(R Z4159 u62 62),(R Z747 u47 47),(R Z747 u47 47)⟩,Z1563,Z2662,Z3654⟩,⟨Z932,(R Z1813 u107 107),Z2869,Z3832⟩⟩,⟨⟨⟨Z180,Z3969,Z180,Z180⟩,Z1188,(R u48 Z2020 48),Z3260⟩,⟨⟨(R u43 Z525 43),Z4071,(R u43 Z525 43),(R u43 Z525 43)⟩,(R u92 (R u91 Z1427 91) 92),(R u57 Z2490 57),Z3505⟩,⟨(R u48 Z781 48),(R u91 Z1598 91),(R u101 (R u85 Z2746 85) 101),Z3708⟩,⟨Z992,Z1846,(R Z2910 u116 116),Z3872⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3914,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1060 85),(R u101 Z1892 101),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z363,Z4001,Z363,Z363⟩,Z1223,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3323⟩,⟨⟨(R Z639 u5 5),Z4101,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u85 Z1490 85),Z2604,Z3570⟩,⟨(R Z828 u112 112),(R u37 (R u1 Z1678 1) 37),Z2811,Z3765⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3934,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1107 85),(R u101 Z1934 101),(R u121 Z3143 121)⟩,⟨⟨(R u65 Z447 65),Z4017,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1271 121),(R u101 Z2307 101),Z3410⟩,⟨⟨Z706,Z4147,Z706,Z706⟩,Z1541,Z2650,Z3619⟩,⟨Z901,Z1757,Z2842,Z3816⟩⟩,⟨⟨⟨Z149,Z3955,Z149,Z149⟩,(R u85 Z1156 85),(R u101 Z1986 101),(R Z3210 u122 122)⟩,⟨⟨(R u42 Z479 42),Z4038,(R u42 Z479 42),(R u42 Z479 42)⟩,(R Z1339 u122 122),Z2428,Z3449⟩,⟨⟨Z753,(R Z4163 u62 62),Z753,Z753⟩,(R Z1579 u27 27),Z2666,Z3661⟩,⟨(R Z957 u27 27),Z1821,(R Z2881 u64 64),Z3854⟩⟩,⟨⟨⟨Z188,Z3976,Z188,Z188⟩,Z1193,(R u48 Z2031 48),Z3291⟩,⟨⟨(R u91 Z550 91),Z4075,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u92 Z1431 92),Z2541,Z3510⟩,⟨(R u48 Z786 48),Z1609,(R Z2777 u62 62),Z3715⟩,⟨(R Z1011 u28 28),Z1859,(R u57 Z2927 57),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3918,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1068 85),(R u101 Z1901 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z400,Z4005,Z400,Z400⟩,Z1228,(R (R (R (R u43 (R Z2193 u41 41) 43) u44 44) u47 47) u59 59),Z3328⟩,⟨⟨Z647,Z4108,Z647,Z647⟩,Z1501,(R Z2616 u59 59),Z3602⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1704 65) 101),Z2815,Z3776⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3938 u62 62),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1111 85),(R u101 Z1939 101),Z3187⟩,⟨⟨Z462,Z4022,Z462,Z462⟩,Z1288,(R u101 Z2320 101),Z3428⟩,⟨⟨Z718,Z4151,Z718,Z718⟩,Z1545,Z2654,Z3637⟩,⟨Z908,(R u43 Z1770 43),Z2852,Z3824⟩⟩,⟨⟨⟨Z160,(R Z3959 u62 62),Z160,Z160⟩,(R u85 Z1167 85),(R u101 Z1997 101),(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨Z497,Z4045,Z497,Z497⟩,(R u92 (R u91 Z1375 91) 92),(R (R Z2433 u107 107) u112 112),Z3467⟩,⟨⟨Z766,(R Z4167 u62 62),Z766,Z766⟩,(R u91 Z1586 91),Z2700,Z3668⟩,⟨(R u91 Z970 91),Z1830,(R Z2885 u64 64),Z3861⟩⟩,⟨⟨⟨Z288,Z3980,Z288,Z288⟩,Z1197,Z2047,Z3297⟩,⟨⟨Z567,Z4080,Z567,Z567⟩,(R u92 Z1446 92),(R Z2562 u58 58),Z3517⟩,⟨(R u48 Z793 48),(R (R Z1629 u28 28) u64 64),Z2792,Z3721⟩,⟨Z1016,(R Z1867 u116 116),(R u121 Z2938 121),Z3886⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
