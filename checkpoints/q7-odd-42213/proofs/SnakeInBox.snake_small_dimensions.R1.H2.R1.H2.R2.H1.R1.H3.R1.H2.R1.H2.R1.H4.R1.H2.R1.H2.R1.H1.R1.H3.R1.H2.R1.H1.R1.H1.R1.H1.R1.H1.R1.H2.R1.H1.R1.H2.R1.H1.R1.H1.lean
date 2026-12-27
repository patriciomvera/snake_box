import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15436677192) (lf 286725) (lf 286725)) (lf 4094009381) (lf 132505178595529) (lf 1148555360443547838)) (node (lf 86321394720901) (lf 1482805) (lf 14967087321) (lf 3408193)) (node (lf 1261021641035644936) (lf 12953575599) (lf 132506789388489) (lf 3219847)) (node (lf 10805813393) (lf 44535120453641) (lf 1085498367919587504) (lf 11274616867))) (node (node (node (lf 11074084997) (lf 16108011632) (lf 11074084997) (lf 11074084997)) (lf 7449468967) (lf 186923151294484) (lf 3416479)) (node (lf 927837190414786694) (lf 16510337202) (lf 1053968771944571074) (lf 3195211)) (node (lf 120407194837147) (lf 35738356162593) (lf 1941739) (lf 15436218384)) (node (lf 55528894275589) (lf 745549) (lf 1859763) (lf 109962437656616))) (node (node (node (lf 13356032135) (lf 17047715966) (lf 13356032135) (lf 13356032135)) (lf 62126769446959) (lf 8255152219) (lf 3522841)) (node (lf 3556941843) (lf 35738221977645) (lf 131407277777095) (lf 3424599)) (node (lf 8117414157133615939724) (lf 581699) (lf 8855504637150434525356) (lf 131951596797976)) (node (lf 1324083581831888902) (lf 14027432133) (lf 136905708339416) (lf 15772057652))) (node (node (lf 79791760605864921497911300) (lf 132504104607917) (lf 16980353181) (lf 3506473)) (node (lf 702645114753925252) (lf 103915996946589) (lf 57731139051561) (lf 3309933)) (node (lf 35736342749201) (lf 125907840311429) (lf 8855513644349823500462) (lf 131951865233436)) (node (lf 792726454291169416) (lf 14966989007) (lf 1139548160517701820) (lf 13422362691)))) (node (node (node (node (lf 1597573) (lf 136352864600136) (lf 1597573) (lf 1597573)) (lf 12685025453) (lf 14027432137) (lf 70927023808577)) (node (lf 918828891648401540) (lf 1387141674136125476) (lf 14832836817) (lf 3547567)) (node (lf 972865490711117960) (lf 140200686117039) (lf 128108474212521) (lf 3383707)) (node (lf 12953329809) (lf 12101532530700077006856) (lf 1007715) (lf 13422362659))) (node (node (node (lf 13221666949) (lf 16107044971) (lf 13221666949) (lf 13221666949)) (lf 16040468655) (lf 6375923735) (lf 3326217)) (node (lf 7674566190327676371080) (lf 1531963) (lf 59930162274341) (lf 3359055)) (node (lf 981886983818403986) (lf 11806492703664705601568) (lf 1941613) (lf 86871619387416)) (node (lf 125905692598437) (lf 1794253) (lf 16712130791) (lf 15771959336))) (node (node (lf 40133315338247) (lf 35737416572945) (lf 14967070875) (lf 3440925)) (node (lf 1677893637) (lf 106115557187765) (lf 9076870068535266394310) (lf 3178845)) (node (lf 86440483642843358226989070) (lf 1728707) (lf 69826572574799) (lf 86871887822876)) (node (lf 15503532199) (lf 15906480325) (lf 8523833403) (lf 139650057355316))) (node (node (lf 110512261111943) (lf 7084346957107568115856) (lf 6376087583) (lf 3326251)) (node (lf 810733705035423876) (lf 7084401006900703232156) (lf 66527500509225) (lf 3408241)) (node (lf 35736342700049) (lf 5302198343) (lf 62129856946225) (lf 10603487262)) (node (lf 1044931881915957384) (lf 16040714439) (lf 70927023726687) (lf 1884227)))) (node (node (node (node (lf 106662426886276) (lf 15301697636) (lf 106662426886276) (lf 106662426886276)) (lf 15906218149) (lf 16174948553) (lf 3187075)) (node (lf 25840603766799) (lf 1387141674136010772) (lf 999920078052524192) (lf 3342663)) (node (lf 1269787) (lf 12819226783) (lf 136904835670185) (lf 3506559)) (node (lf 811043) (lf 128107668906183) (lf 2056439) (lf 16107044899))) (node (node (node (lf 1543577607) (lf 2064619) (lf 1543577607) (lf 1543577607)) (lf 12819226767) (lf 22951804950) (lf 3522835)) (node (lf 1543675923) (lf 16845873339) (lf 13134568226422339960868) (lf 3375445)) (node (lf 51131384569869) (lf 106115691421873) (lf 139104396091621) (lf 105563317338136)) (node (lf 125906229502117) (lf 1925327) (lf 2023655) (lf 139649252048936))) (node (node (lf 13745036271621) (lf 106114751783081) (lf 6241869853) (lf 3293473)) (node (lf 3556941829) (lf 139100906021045) (lf 9076870068535266164902) (lf 3514795)) (node (lf 999887088878043278) (lf 6778593349) (lf 132507192058063) (lf 105563585773596)) (node (lf 15503515783) (lf 5436465223) (lf 16980598971) (lf 125357211287616))) (node (node (lf 110512261111941) (lf 3959857203) (lf 17114587355) (lf 3375413)) (node (lf 2080563219) (lf 69823350956091) (lf 128108608659625) (lf 3506545)) (node (lf 10805829789) (lf 127007083520135) (lf 111225898279995991730552880) (lf 10603749406)) (node (lf 10994736881380318609442) (lf 8781650092566125265038) (lf 14093889002893577404510) (lf 16107724912)))) (node (node (node (node (lf 4630585349) (lf 16913301604) (lf 4630585349) (lf 4630585349)) (lf 1433647) (lf 14698569875) (lf 3293443)) (node (lf 96217938927759) (lf 846776247694688404) (lf 120960776274080) (lf 3457353)) (node (lf 10404369013426501156891) (lf 9371810785588751483038) (lf 893035) (lf 92368640737296)) (node (lf 29139809902597) (lf 8560262138234951729288) (lf 2056419) (lf 98967321215016))) (node (node (node (lf 4764917767) (lf 16913399920) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 136903761928345) (lf 3408153)) (node (lf 14161240211) (lf 16845856923) (lf 1062977070778040484) (lf 3490133)) (node (lf 86322065875085) (lf 106115624206496) (lf 139104396091565) (lf 125354526933016)) (node (lf 1026915284316102788) (lf 6241787981) (lf 991336) (lf 109963242962996))) (node (node (lf 22541666230281) (lf 106114751766697) (lf 14832853149) (lf 3309863)) (node (lf 86321931657349) (lf 139101174472885) (lf 62129454227529) (lf 3375461)) (node (lf 1318945) (lf 97926681079912863791333380) (lf 132507191861423) (lf 125354795368476)) (node (lf 10920940892388331929636) (lf 5302181903) (lf 139104127525053) (lf 131954281152576))) (node (node (lf 110512261243017) (lf 12148170899) (lf 17114587295) (lf 3506485)) (node (lf 18143619768341) (lf 69823216705567) (lf 136904835915977) (lf 3424627)) (node (lf 10805829777) (lf 1035941177349128326) (lf 132507192074417) (lf 131951999451166)) (node (lf 1532079) (lf 62127843385361) (lf 14093884496544365527102) (lf 2064579))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13422649416) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3020201997) (lf 114912858284177) (lf 1148555359906676926)) (node (lf 95118293082253) (lf 33538661834789) (lf 14967087265) (lf 3440961)) (node (lf 1261025489527685128) (lf 12953575583) (lf 132506789388457) (lf 3277179)) (node (lf 12953329821) (lf 12101532530700077023300) (lf 1085498367919390896) (lf 12080021539))) (node (node (node (lf 13221568645) (lf 16644882552) (lf 13221568645) (lf 13221568645)) (lf 91277957943850287122137102) (lf 22817767444) (lf 3547567)) (node (lf 927837191354310790) (lf 16510238886) (lf 1876069) (lf 3244363)) (node (lf 120409073885339) (lf 35738221944865) (lf 1958123) (lf 136349106503696)) (node (lf 88255274378863047984037892) (lf 745551) (lf 1728691) (lf 125355600674856))) (node (node (lf 891803995215036551) (lf 35737416605737) (lf 6376087579) (lf 3195163)) (node (lf 29139004497941) (lf 35738221977629) (lf 131407277777063) (lf 3473751)) (node (lf 8117414157133615890572) (lf 811075) (lf 9298240007368015970476) (lf 136349643374616)) (node (lf 11745435815) (lf 14832771277) (lf 16712007896) (lf 131953475846196))) (node (node (lf 110510650499207) (lf 132503030833297) (lf 139103053652125) (lf 3522857)) (node (lf 810733705035423890) (lf 139100905971885) (lf 66528037642313) (lf 3285391)) (node (lf 18143888220177) (lf 918844288368394372) (lf 9372026984762365821102) (lf 136349911810076)) (node (lf 1044931881915957412) (lf 16040730831) (lf 139104060407996) (lf 13423370312)))) (node (node (node (node (lf 1204359) (lf 16913072200) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 132505178579145) (lf 70927023743041)) (node (lf 918828892453707908) (lf 1387141674136125460) (lf 14832836769) (lf 3178821)) (node (lf 118757524668552) (lf 140200686117023) (lf 136905372803273) (lf 3408255)) (node (lf 303139) (lf 114912455614661) (lf 1007667) (lf 15301640227))) (node (node (node (lf 13221798021) (lf 16108052592) (lf 13221798021) (lf 13221798021)) (lf 12819226791) (lf 22952001606) (lf 3457297)) (node (lf 7674638256168252850316) (lf 12819341499) (lf 13134568226422340206660) (lf 3211601)) (node (lf 981886983952621714) (lf 96718788228421268288176160) (lf 62129722662989) (lf 10200834072)) (node (lf 99517145063557) (lf 1925325) (lf 2040055) (lf 131952670539816))) (node (node (lf 22541666164743) (lf 62126769446953) (lf 14698569883) (lf 3522845)) (node (lf 3556974613) (lf 106115557187741) (lf 9076870068535266394278) (lf 3293533)) (node (lf 86441664369572614550798358) (lf 1859779) (lf 69826572574767) (lf 10469269532)) (node (lf 127004935774343) (lf 15906611405) (lf 13946306040904549089338) (lf 12885450816))) (node (node (lf 110510650499205) (lf 8855301943827497320616) (lf 8523604047) (lf 3359023)) (node (lf 1677910035) (lf 9298023808194401632412) (lf 132506789404901) (lf 3441009)) (node (lf 10625473221738958618640) (lf 4899528711) (lf 70926084186161) (lf 92369580261406)) (node (lf 1044931881915941000) (lf 13893165199) (lf 70927023595583) (lf 1884355)))) (node (node (node (node (lf 1089541) (lf 15772450916) (lf 1089541) (lf 1089541)) (lf 12684992653) (lf 14027399313) (lf 3195139)) (node (lf 43432789811215) (lf 103366241173668) (lf 122060556402848) (lf 3375433)) (node (lf 17044376608787) (lf 17114325167) (lf 9150666052579048063176) (lf 3539327)) (node (lf 1351717) (lf 8560262142083443769540) (lf 2023651) (lf 16643981347))) (node (node (node (lf 2617319431) (lf 17046683755) (lf 2617319431) (lf 2617319431)) (lf 16040583343) (lf 16711885001) (lf 3211543)) (node (lf 10109040946669330530323) (lf 12819325083) (lf 130307766132901) (lf 3391829)) (node (lf 85837127537679366701088780) (lf 106115624304816) (lf 132507057823949) (lf 10201096216)) (node (lf 125905692565637) (lf 1925339) (lf 2039929) (lf 105565196386356))) (node (node (lf 40133315338245) (lf 132503030849705) (lf 6241755165) (lf 3309861)) (node (lf 86321931657363) (lf 139100906021021) (lf 9076870067985174806694) (lf 3228003)) (node (lf 999903581619609754) (lf 4899512325) (lf 132507192058031) (lf 10469531676)) (node (lf 1035923583082487942) (lf 6376005711) (lf 17114816731) (lf 15436611648))) (node (node (lf 92919001391241) (lf 3557187603) (lf 14967070879) (lf 3391797)) (node (lf 2080563207) (lf 35738356146207) (lf 136905372803303) (lf 3539313)) (node (lf 106113677910169) (lf 127007486173319) (lf 111225898279994892218925104) (lf 109961766567966)) (node (lf 1433773) (lf 1712209) (lf 14093889002893577404478) (lf 16643981379)))) (node (node (node (node (lf 4630814725) (lf 139653278580836) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 119860928987282) (lf 3318163)) (node (lf 113810124972175) (lf 103366241058964) (lf 1859683) (lf 3490121)) (node (lf 10404369013426501148690) (lf 1581121) (lf 909419) (lf 98965710602256)) (node (lf 55528894308389) (lf 8560262142083443769480) (lf 2056403) (lf 105564391079976))) (node (node (node (lf 4765048839) (lf 139654083887216) (lf 4765048839) (lf 4765048839)) (lf 35737416622121) (lf 136354006106264) (lf 3424537)) (node (lf 1220629) (lf 9224227824150620029082) (lf 1044961022799544484) (lf 3539285)) (node (lf 121506840682645) (lf 106115489988768) (lf 139104127590605) (lf 15436283928)) (node (lf 1026919682631049348) (lf 7315529805) (lf 136905708339416) (lf 125356405981236))) (node (node (lf 40133852274697) (lf 97318390276241) (lf 139103053766813) (lf 3375401)) (node (lf 99516339658901) (lf 106115557073053) (lf 62129454227497) (lf 3391845)) (node (lf 18144022470681) (lf 125907840344261) (lf 140203773452495) (lf 15436316700)) (node (lf 10920940888539839889416) (lf 7449862223) (lf 139105000063196) (lf 136352327729216))) (node (node (lf 15944059559941) (lf 1532083) (lf 140202699612319) (lf 3522869)) (node (lf 18143619768329) (lf 12953575611) (lf 136904835915945) (lf 3252619)) (node (lf 12953329823) (lf 1646665) (lf 132507057856721) (lf 136350046027806)) (node (lf 1925295) (lf 12396716465226540220488) (lf 140203773386943) (lf 17046683715))))) (node (node (node (node (node (lf 1106053) (lf 15772221512) (lf 1106053) (lf 1106053)) (lf 4094009357) (lf 16174948559) (lf 1148553160883421374)) (node (lf 112710479126669) (lf 33538661834773) (lf 14967054497) (lf 3506497)) (node (lf 1261025489527668744) (lf 17114341567) (lf 136904835899593) (lf 3416479)) (node (lf 10805780625) (lf 12101532526851584983048) (lf 1085498367650955440) (lf 12885426211))) (node (node (node (lf 11074117765) (lf 2064614) (lf 11074117765) (lf 11074117765)) (lf 11879702695) (lf 22817570836) (lf 3383707)) (node (lf 26939175837705) (lf 16510337190) (lf 55531981545509) (lf 3293515)) (node (lf 102815008776339) (lf 11806208975238779502624) (lf 1925347) (lf 139647641436176)) (node (lf 99517413531813) (lf 12175328519692063703106) (lf 1126035161941164210) (lf 15436415016))) (node (node (lf 1122313) (lf 62125695672361) (lf 14967087323) (lf 3244315)) (node (lf 1946361877) (lf 35738221912093) (lf 128108608413863) (lf 3490135)) (node (lf 1302559) (lf 1614019) (lf 9298226494919463764140) (lf 16912678936)) (node (lf 127005338443943) (lf 15906513101) (lf 2056315) (lf 136351522422836))) (node (node (lf 92919001325703) (lf 132504104607913) (lf 1826911) (lf 3244331)) (node (lf 810731505810817156) (lf 139100905971869) (lf 66528037642281) (lf 3342703)) (node (lf 35736342732825) (lf 1026932878448541828) (lf 9372022478413690945710) (lf 16912711708)) (node (lf 8560081976655523119240) (lf 14027448463) (lf 2089087) (lf 15301640259)))) (node (node (node (node (lf 1597575) (lf 139651399532616) (lf 1597575) (lf 1597575)) (lf 12684992677) (lf 16174948557) (lf 70926621089857)) (node (lf 1171471) (lf 1387137825643986964) (lf 14832771233) (lf 3227973)) (node (lf 118757994471560) (lf 12819325087) (lf 136905372803241) (lf 3441023)) (node (lf 319523) (lf 110514274869385) (lf 811059) (lf 1884195))) (node (node (node (lf 7231862348606289805445) (lf 16643981419) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11745419407) (lf 188022797156374) (lf 3358995)) (node (lf 7674638256168252850312) (lf 12685107379) (lf 13134568226422340206628) (lf 3293521)) (node (lf 1286173) (lf 11806492703664705503264) (lf 62129722662957) (lf 92369177608216)) (node (lf 125906229469349) (lf 1695939) (lf 17114783975) (lf 136350717116456))) (node (node (lf 40133852209159) (lf 62125695639569) (lf 9224371956933029675162) (lf 3440927)) (node (lf 1946329093) (lf 139101174472891) (lf 8781695141208057757862) (lf 3342685)) (node (lf 86441664369572614550765582) (lf 1613893) (lf 13503521126143666798638) (lf 92369446043676)) (node (lf 11745419399) (lf 15906480269) (lf 17114833147) (lf 13087801408))) (node (node (lf 92919001325701) (lf 8855301943827497320592) (lf 6375989279) (lf 3457327)) (node (lf 2080579607) (lf 1564735) (lf 136904835916005) (lf 3457393)) (node (lf 88521357631641) (lf 12027628456416746422278) (lf 111225898279995991999184944) (lf 98966650126366)) (node (lf 385069) (lf 16040845519) (lf 69827243532351) (lf 1925187)))) (node (node (node (node (lf 872488965) (lf 131956697071716) (lf 872488965) (lf 872488965)) (lf 15906349229) (lf 132505178546321) (lf 3227907)) (node (lf 87420906365063) (lf 103366241173652) (lf 122060556337312) (lf 3408201)) (node (lf 32437673631771) (lf 17114325151) (lf 8855486620552901755048) (lf 83572547584016)) (node (lf 29140078370853) (lf 7969930299079227113608) (lf 2023635) (lf 2064419))) (node (node (node (lf 4764803079) (lf 17047576702) (lf 4764803079) (lf 4764803079)) (lf 16040452239) (lf 14564270233) (lf 3293463)) (node (lf 10403094675) (lf 16845889723) (lf 130307497435301) (lf 3424597)) (node (lf 85837127663781805736280084) (lf 106115624304800) (lf 132507057823917) (lf 13087473688)) (node (lf 125906229436549) (lf 1053962173398220994) (lf 8590925928) (lf 12080144436))) (node (node (lf 22541666164741) (lf 106114751783057) (lf 1567303803656044572) (lf 3211559)) (node (lf 99516071190675) (lf 106115557138605) (lf 1908841) (lf 3309923)) (node (lf 999903581619609742) (lf 6778626117) (lf 140203907735759) (lf 13087506460)) (node (lf 1384489) (lf 6375989319) (lf 17114816699) (lf 12885778496))) (node (node (lf 110511187435657) (lf 1482931) (lf 17114587343) (lf 3424565)) (node (lf 10256524826167014998022) (lf 69823350956079) (lf 132506789404873) (lf 3359091)) (node (lf 10805829785) (lf 927851487757353094) (lf 132507192107241) (lf 125354929586206)) (node (lf 1532077) (lf 62127843434569) (lf 14093889002893577273406) (lf 16644595832)))) (node (node (node (node (lf 9463472261) (lf 1884267) (lf 9463472261) (lf 9463472261)) (lf 4228259887) (lf 6241689621) (lf 3326211)) (node (lf 96217938911367) (lf 12752142502) (lf 13060772240729089523746) (lf 3539273)) (node (lf 87421711769747) (lf 35738356260913) (lf 876643) (lf 109960827043856)) (node (lf 55528088969221) (lf 8560262142083443753096) (lf 2056371) (lf 11274838056))) (node (node (node (lf 13355786375) (lf 16913465464) (lf 13355786375) (lf 13355786375)) (lf 62125695688745) (lf 1794139) (lf 3473689)) (node (lf 1677893651) (lf 1548349) (lf 1062975421309026468) (lf 3359063)) (node (lf 8117288054694580748428) (lf 1597507) (lf 139104127590573) (lf 10201423896)) (node (lf 1368103) (lf 6241755205) (lf 16712122600) (lf 15436513332))) (node (node (lf 40134926016521) (lf 132503030833321) (lf 16980353229) (lf 3408169)) (node (lf 99516071190661) (lf 139101174472877) (lf 66527500738633) (lf 3457381)) (node (lf 35736342749213) (lf 112713432342661) (lf 140203773452463) (lf 10469859356)) (node (lf 10920940892388331929608) (lf 100949364644900102929432590) (lf 139105000063164) (lf 16913006656))) (node (node (lf 24740957921293) (lf 1466515) (lf 140202699514015) (lf 3350935)) (node (lf 10330320810210796666888) (lf 106115691405471) (lf 128108608430249) (lf 3449251)) (node (lf 106113677893785) (lf 44535120453701) (lf 132507057856689) (lf 16912728094)) (node (lf 128655344124076) (lf 12396576851988690042896) (lf 1148555360443678942) (lf 17047249022))))) (node (node (node (node (node (lf 1204357) (lf 131954818023496) (lf 1204357) (lf 1204357)) (lf 11879686309) (lf 14027448465) (lf 70927023808625)) (node (lf 95118293049477) (lf 33538661720085) (lf 14966988961) (lf 3522881)) (node (lf 87971199090824) (lf 106115691307167) (lf 136904835899561) (lf 3359103)) (node (lf 12953329817) (lf 12101532530700077023240) (lf 1085497268139327664) (lf 1597475))) (node (node (node (lf 11074183301) (lf 17047535742) (lf 11074183301) (lf 11074183301)) (lf 12819243183) (lf 186923151294484) (lf 3211529)) (node (lf 82209907429036952849055752) (lf 135252682358950) (lf 57731139018789) (lf 3342667)) (node (lf 120409073901723) (lf 11806492703664705601584) (lf 2056427) (lf 85772107743256)) (node (lf 95119098552453) (lf 1695949) (lf 17114800375) (lf 11275165736))) (node (node (lf 13745036271623) (lf 62126769446957) (lf 14967070931) (lf 3293467)) (node (lf 29138736029701) (lf 33538661785629) (lf 135805726941383) (lf 3539287)) (node (lf 52229017165847) (lf 1630403) (lf 1957999) (lf 139648178307096)) (node (lf 11342766215) (lf 14832738501) (lf 8523833435) (lf 16912908340))) (node (node (lf 110511187370119) (lf 132504104607889) (lf 8523604059) (lf 3309867)) (node (lf 810733704834072708) (lf 139100905906333) (lf 62129453998121) (lf 3375473)) (node (lf 35736342732817) (lf 1630279) (lf 1974385) (lf 139648446742556)) (node (lf 1044928033423917192) (lf 14966972615) (lf 70927023824991) (lf 15302418532)))) (node (node (node (node (lf 1597587) (lf 15436906596) (lf 1597587) (lf 1597587)) (lf 11611185293) (lf 14027432081) (lf 3162371)) (node (lf 17043571204103) (lf 11363464594523139899412) (lf 122060556402896) (lf 3260741)) (node (lf 972865490711117960) (lf 17114325179) (lf 132506789159081) (lf 3473791)) (node (lf 417827) (lf 119311039013063) (lf 203417839222834) (lf 1925155))) (node (node (node (lf 1105927) (lf 16644923512) (lf 1105927) (lf 1105927)) (lf 16040452263) (lf 22952001558) (lf 3490067)) (node (lf 7674638256168252833928) (lf 12685107355) (lf 13134550210374361710628) (lf 3342673)) (node (lf 51129237069845) (lf 11806492703664571285536) (lf 13429720636300764741676) (lf 98966247473176)) (node (lf 125905424130181) (lf 1794255) (lf 2089207) (lf 16912810024))) (node (node (lf 40134925950983) (lf 62126769446929) (lf 1810525) (lf 3522847)) (node (lf 3557007381) (lf 103916399665309) (lf 9076843046387410583718) (lf 3318163)) (node (lf 855771900802187406) (lf 5167980613) (lf 140203907735783) (lf 98966515908636)) (node (lf 15503581351) (lf 1695823) (lf 16980599003) (lf 109964048269376))) (node (node (lf 110511187370117) (lf 1466419) (lf 8523603999) (lf 3522863)) (node (lf 1677910023) (lf 35738356244511) (lf 128108608659657) (lf 3482023)) (node (lf 88521357631633) (lf 127007486189767) (lf 111225344864161882050265136) (lf 105563719991326)) (node (lf 483363) (lf 16040714383) (lf 69826438225983) (lf 16107044931)))) (node (node (node (node (lf 2483101701) (lf 136354743648356) (lf 2483101701) (lf 2483101701)) (lf 15906218125) (lf 16174948497) (lf 3252619)) (node (lf 113809185431687) (lf 99517749035156) (lf 122060287901856) (lf 3424585)) (node (lf 50029859676187) (lf 140200551768223) (lf 9150666052578913616040) (lf 85771570872336)) (node (lf 55528357437477) (lf 8560226109437932765320) (lf 2023603) (lf 17046683683))) (node (node (node (lf 2617434119) (lf 136355548954736) (lf 2617434119) (lf 2617434119)) (lf 8781505959783715618958) (lf 16711884953) (lf 3375385)) (node (lf 14161191059) (lf 12550824091) (lf 1062977070778040516) (lf 3473749)) (node (lf 85837127663781805736230924) (lf 869299194305052832) (lf 139104396091597) (lf 109961363914776)) (node (lf 810742502202318980) (lf 5436448837) (lf 1048697) (lf 13087703092))) (node (node (lf 40133852209157) (lf 132504104607919) (lf 16980353243) (lf 3227943)) (node (lf 99516339626131) (lf 106115557138589) (lf 66528037642341) (lf 3342691)) (node (lf 999903581552459918) (lf 6778560517) (lf 140203907735727) (lf 109961632350236)) (node (lf 57727112224777) (lf 7449731143) (lf 139105067049149) (lf 15772155968))) (node (node (lf 110512261177481) (lf 12550840499) (lf 14966972575) (lf 3473717)) (node (lf 1253401) (lf 69823350956063) (lf 132506789404841) (lf 3391859)) (node (lf 106113677910161) (lf 1035937878814244998) (lf 132507192107185) (lf 15436333086)) (node (lf 1925293) (lf 62127843418185) (lf 14093889002892771967038) (lf 2064451)))) (node (node (node (node (lf 10000343173) (lf 1925350) (lf 10000343173) (lf 10000343173)) (lf 7449485359) (lf 22817767492) (lf 3350935)) (node (lf 113811198828687) (lf 135252682358950) (lf 15504023779) (lf 3162443)) (node (lf 102815008792731) (lf 35738356260897) (lf 1007723) (lf 125353990062096)) (node (lf 55528894341157) (lf 647245) (lf 1859795) (lf 13087604776))) (node (node (node (lf 11208351879) (lf 139654620758136) (lf 11208351879) (lf 11208351879)) (lf 35737416622097) (lf 6376104027) (lf 3490073)) (node (lf 29139004465171) (lf 35738222026805) (lf 1062977070777794724) (lf 3408215)) (node (lf 8117414157133615939732) (lf 565315) (lf 139104127393965) (lf 15771828248)) (node (lf 1324080283297005574) (lf 7315628109) (lf 16712122584) (lf 12080472116))) (node (node (lf 40134926082057) (lf 106114751766673) (lf 14832738461) (lf 3457321)) (node (lf 99516339626117) (lf 139101174472861) (lf 66527500738601) (lf 3539301)) (node (lf 35736342749209) (lf 125907571875973) (lf 131407143362735) (lf 15771861020)) (node (lf 10920940892388331913224) (lf 14027448519) (lf 139104999932092) (lf 139650862661696))) (node (node (lf 42333143965709) (lf 12550824083) (lf 1144036915530023070) (lf 3375425)) (node (lf 1261025489527685140) (lf 140200686117051) (lf 136905372803301) (lf 3187075)) (node (lf 10805813401) (lf 40136939708425) (lf 1085498367919587536) (lf 139648580960286)) (node (lf 1417261) (lf 14027448521) (lf 1148555360443678910) (lf 125357748158536))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa922e5c51f0b95 0xa8214ec29d0b2e 0x6ac14d42a584ea 0xc240fe484381be) (w 0x1c1436d42ff85fe 0x10b2422c6e90db7 0x40c31b86250d7a 0x211e065828a885b)) (q (w 0x282424c7090d79 0x1684265484b846a 0x166c2fe484d8b2e 0x212431b459b8b2a) (w 0x11cc1da484f885e 0x17342ed485188ee 0x2156384870690a7 0x4a613e827b0251))) (q (q (w 0x215e3e388530f91 0x1f0c3e385310f75 0x216e2c885da90b3 0x21763ee817b0ef9) (w 0x7f242fc1750219 0x202217ec2fd060e 0x1cda430c437086a 0x218643087430866)) (q (w 0x1ac2431c5cd0bbd 0x1f6a432c6bd0e12 0x1a02433c77b02f6 0xb6443148698e0a) (w 0x10ac432842490d7 0x189437a858e90db 0x21be0ba877a8deb 0xa8233ac6fd0ce9)))) (q (q (q (w 0x1aca438c5af062a 0x14143a148738e0a 0x19ca43ac7370e72 0x1bf435a486990d2) (w 0x109e09b84270c92 0x19fa324c5cd0bb9 0x1c0432146b58e12 0x18ce31980f48c87)) (q (w 0xc9434186750521 0x21de12c81fc8ceb 0x54243cc2650675 0x104424c416d82da) (w 0x21f638486e690f7 0x178a43fc5ab0b81 0x186c31a48818a62 0x199c36786a48c37))) (q (q (w 0x16fa31ac1f1074a 0xf6421548838b56 0x221e1328332910b 0x177a444c5570b01) (w 0x187c334488b85b2 0x16bc150466983e2 0x223e2c684ae911b 0x7f2448c2e50bbd)) (q (w 0xbb419648938ba2 0x225e10381fc912b 0x42339c7050ce5 0x14dc2f147f58fea) (w 0x1b4433c489988c6 0x2276146889b8d72 0x1bbc35b489f884a 0x12bc21288a18dba))))) (q (q (q (q (w 0x1d0426b87389147 0x229e13e8010914b 0xa72454c2e50529 0xc3c0fe48ab8386) (w 0x1ad635a8706861f 0x1ae2456c869065d 0x169c2de46b98da2 0x22c60c387b2915f)) (q (w 0xa8a459c5290bc5 0x16022d1c5950b46 0x182c41b48b58a62 0x199e33381f0916f) (w 0x1c1a45cc5a70b7d 0x72c0f4470790fa 0x1184448487d89fa 0x22ee1e4857e9123))) (q (q (w 0xa8a136c20704d9 0x7242d88371114e 0x11141e383b4914f 0x22f624b849907ce) (w 0x7a40f3831304d9 0x9b627e81c9053a 0x22fe29c825d0b0d 0x189631286bd085d)) (q (w 0xcea454c2751151 0xa42460c17d05be 0x22b60cd824b115a 0x1b02461c7050cb9) (w 0x17342fe48c58dfa 0x232602e8714918f 0xc33286fb0c29 0xb4417181fc9197)))) (q (q (q (w 0x1a8e37d86a2919b 0x1a52467c275052d 0x12da468c6b30e0a 0x14ec25c48d38a76) (w 0xb4c17381fc91ab 0x187630f861c85a7 0x187e31086b3083d 0xa54186820d03f9)) (q (w 0x188613a82a5052e 0x1b1246bc27b0b49 0x35c45446c58da2 0x236e0cd81d891b3) (w 0x9ec0fe48dd89b6 0x238606f88a891bf 0x1f3a471c2fb0669 0xca2472c7d106a2))) (q (q (w 0x15fa473c28b10d2 0x1514474c5850416 0x17540fe45458afe 0x1a6e368869a91d7) (w 0x188c32046618cc2 0x107a476c1050c83 0x3143a748ef86a2 0x185c30a800291e3)) (q (w 0x185e31c81048c2b 0xcda359c8c30d65 0xe12461c22b044a 0x1eea479c05f09c2) (w 0xa8247ac7b906a2 0xa4a47bc1cf11be 0xad42d248f984ea 0x23f613a87c091f7)))))) (q (q (q (q (q (w 0x7f2331c6230cc5 0x188c33d48ff838a 0x19ee46581f08c47 0x64c465c34d0975) (w 0x7c633281f09203 0x7f2332c4e11029 0xb3c0fe49038592 0x1bbc37642cf85c2)) (q (w 0x241636d86948ddb 0x1d8246ec24b11b9 0x9c14a4907818a 0x242e10682949213) (w 0x1a62486c0cb0519 0x32c47846998dde 0x243e468842491e3 0x17d2488c53d0971))) (q (q (w 0x21cc31c49138b16 0x18443078002922b 0x184642486708c1f 0x18f432fc6ef0cbd) (w 0x246618285fe922f 0x3fa475c52711d5 0x243248dc423122a 0x107a48ec18b031e)) (q (w 0x4841da491f869a 0x1a0c37e863a9243 0x17fa341c0ff0c77 0x31c08249238b9a) (w 0x24960e4879a818f 0x1692493c0b502a1 0x28215bc2b9056e 0x1e408740a1845a)))) (q (q (q (w 0xae616a8902821f 0x16ea175c20d05d5 0x16a42de49038866 0x16ea262c4c51253) (w 0xfac490492b8b52 0xd1c428815502a6 0x1a0e341832e87d7 0x214623782f70be9)) (q (w 0x2486146858d0959 0x139c0ee89170209 0x17c0ee492d80be 0xa4a498c4e7125f) (w 0x16442cb85dd0966 0xbfa499c5c30b7e 0xb642ee83350a7a 0x81c14949358b9a))) (q (q (w 0x24de10585dd0b3a 0x24e608a81170c69 0x3f2383c7070ae1 0x13cc2de493b922a) (w 0x7d418c493d8b52 0x127c267493f83e6 0xe224a0c5a909da 0x24ec21248d191a2)) (q (w 0x23e249dc15b018a 0x250e13a89099212 0x161a4a2c3510849 0x20fa261c5830986) (w 0x2194211494788de 0x16438e4865885e 0x20c415c494980be 0xb6c0fe494b85b2))))) (q (q (q (q (w 0x11e4300494d8596 0x23964728424929f 0xa4a4a8c8cd0fb9 0x7d60fa82770372) (w 0x158a4a9c0410545 0x127c265495587d2 0x10cc27c85c092af 0xd1c219837692b3)) (q (w 0x1bae37e86ea86ef 0x15b24adc6e70ae1 0xc044a6495d908a 0x238a4afc3390676) (w 0x98412b81fd129a 0x102424c496192be 0x2284255496388ba 0xdec47a842492cb))) (q (q (w 0x246048893892cf 0x25a6420846f0ef9 0x170236ec6ef0db9 0xbaa2e0c5a909da) (w 0xbae14b82950556 0xa5234bc6eb0d2d 0x9840fe46eb8b3a 0xcd419d82fb0602)) (q (w 0x25b60e7829e92d7 0xaea4b7c2fb03f9 0x13a4400411f823e 0x25ce29885dc92e3) (w 0x2ba4bac5dd1061 0x89c44b4977841e 0xa5414d8277112f 0x1afc21549798676)))) (q (q (q (w 0x1684149497b88ca 0x25fe2d684ce92fb 0xce24c0c3f90711 0xf1424c49838452) (w 0x261e2088584930b 0x187400149898a02 0x262e02e83888c3b 0x20524c6c2570571)) (q (w 0xa8a4c7c4e509be 0xc0415c499183a2 0xc6215cc33b0672 0xc4c18749938556) (w 0x26560da8296861f 0x109420f812f0295 0x1c2437e86b10c9a 0xd4421786bd0d82))) (q (q (w 0x1af6117829e825f 0x16bc2e683130bfe 0xa9411582a28d83 0x1ad42fb499784ea) (w 0x266e4cb81fc9333 0xe1a4cec5910ba2 0x16c415243878d2e 0xa944cb89928d2f)) (q (w 0x242e48582969327 0x1692487c90f0709 0x1a2434342b18562 0xa7411681548d0f) (w 0x89414e499f8622 0x268e18782a49343 0x264a4d2c20704d5 0x9d414a89970c42))))))) (q (q (q (q (q (q (w 0x268e2d789a2934f 0x26a638a824d0e81 0x26ae18285af0549 0x23324d6c09b07e1) (w 0x17fa4d7c2750d82 0x13d41cd49b191d6 0x2dc2d249b38822 0x25463eb8950936b)) (q (w 0x26de40a824d0e3d 0x16d24dcc3f90e29 0xb340fe49bb8c0e 0x8a449149bd85ba) (w 0x268419c49bf937a 0x151c26949c18602 0x193e344864e9387 0x23aa4d9c3711365))) (q (q (w 0x271630286010aae 0xd641d286a30d19 0x1824306883a8d1b 0x271e30688388d47) (w 0x272627484e5100d 0xae615c898d12d5 0x25e42ce85210bb9 0x25e616c8335052a)) (q (w 0x18124c6c6071081 0x2062301c6030b22 0x6e2302c80b06a2 0x212a4e5c025041e) (w 0xfc050484b87de 0x2862918564807f 0x15821bcc34706f1 0xd2c25045618a46)))) (q (q (q (w 0xdd61a383748943 0xd9220dc3490835 0xd141b14365868a 0x158e291856286c7) (w 0x150a2a0c5210a81 0x16ac15245438a42 0x27362d585bc8acb 0x14ba4aac52312a9)) (q (w 0x6340df452f8a32 0x7060c681c0837f 0xdb21acc33f06b1 0x146c2a6436d8682) (w 0x127628e849c8a9b 0x21f20d1c18b0345 0x16a44ac487d80d2 0x24de1718936939f))) (q (q (w 0x23da45ec3451179 0x5c41f548f78b62 0x229e1a388a687d7 0x1882442c46b1109) (w 0x18640014621932e 0xe30980028c33 0x2ca309c62d0165 0x18c4059462d8c5e)) (q (w 0x18be33582228167 0x88a318c66d0445 0x1a7c1d242238cde 0x19b635083a48cd7) (w 0xe92337c6a50749 0x1aa41ee43a58d4e 0x1a7e369849c87bb 0x1272350c6d70939))))) (q (q (q (q (w 0x1bdc2c7449d8daa 0x163e37c858e8d4b 0x184a2e5c7030b95 0x1c2431746138e12) (w 0xf7638483dc8c5f 0x18aa352c7050d49 0x1bbc318462b8dde 0x163e37e858e8c63)) (q (w 0x18b231fc6d10c7d 0x1a24325462d8da2 0x2ce34480b28c97 0x19aa111c6890445) (w 0x1c04001466b8dfe 0x19b6380866c8007 0x1a7a32bc6fb0cad 0x1b8c34746898df6))) (q (q (w 0x191e36786468d1f 0x1ab2328c6cf0ca1 0x1b3c365469f8d9e 0x186636786188d4f) (w 0x18a2337c6cf0cdd 0xeb400846298cfa 0xd261a48010875b 0x421a2c3450021)) (q (w 0xcf4008467d8f0e 0xd1e1a38010867b 0x421a5c34b0021 0x1f9c00846a98f3e) (w 0x1b2e3f180108d5b 0x42367c7cd0021 0x1ff400846d18ff2 0x1b563f880108da7)))) (q (q (q (w 0x4236bc7eb0021 0x1edc00846e38e6a 0x463aa80108ddf 0xed2007c00f0769) (w 0x341da40098012 0xed60c886a0801b 0x1a2224ec1910939 0x23dc14e46898322)) (q (w 0x1bde19889be8d43 0x12c237cc19b1241 0x223c14446fb8336 0x19c4d946fd8336) (w 0x13a426f87fe8dff 0x9cc138867a8e03 0xa4414581990cf7 0x242c01081b88333))) (q (q (w 0x1b6c37e4297852e 0x3c3fa46fd8ce6 0x1c0e4178009001a 0x724382c5b1099d) (w 0x174412e82e88e13 0x14c42f185db0b0e 0x11d400647358a06 0x8542ef475588e2)) (q (w 0xc3c44647878a82 0x1044287839a8f3f 0x1f362a785808f6f 0x1f8e40d83511019) (w 0x1f9e3e184d70f75 0x1fae40d84d71075 0x1fc640684dd1035 0x1fe626b84e30ffd)))))) (q (q (q (q (q (w 0x20e23fec6091081 0x2082447c81909ae 0x71c1a448f789ae 0x1e1c2ed43498b46) (w 0x1ee426e87ba8b47 0xd5c03d84268f0f 0x9cc089861280f7 0x52c048814c8c27)) (q (w 0x132a048c14d0126 0x140c24f854f0392 0x1b7425640938b5e 0xc2419c414b8cee) (w 0x25ba0a6c9bd0dee 0xcec19a825504be 0x1bde18083388613 0x248618489bd04aa))) (q (q (w 0xa4a0a6c14d0669 0x7d60fa8277004e 0xcd449b822703fa 0x50a4b7c9790676) (w 0x26fe14d89b39396 0x10824e8c0c50841 0x1502210c105122a 0x177c14983cb0422)) (q (w 0x274e2c885970bba 0x224a4eac8730849 0x224e2f185df0416 0x25ba4ebc5cd0c01) (w 0x8440dc496f85b2 0x16741498295004e 0xa524ecc5e30bbe 0x7f20fac27703ea)))) (q (q (q (w 0x2ba12ac25f04aa 0x15b212fc1df008a 0x7624edc5190a36 0x1bca4eec18d0316) (w 0x95439149df8c82 0x1b842974255905e 0x136c40b452f8cde 0x7040ec46e189ca)) (q (w 0x22ce22788b283b3 0x278618183050efd 0x278e2ee83cb0a81 0x15b24f2c04503bd) (w 0x17442ef49e78a5a 0x27ae1e585de93d3 0x24006800f0d9d 0x12a6254857293db))) (q (q (w 0x27be02f83510711 0x20d4004800d0da5 0x2420180ae93e3 0x17d2035c08100d6) (w 0x12b43c5408185f2 0x23e217cc18b0322 0x87c2f949f38326 0x9d414a421d843a)) (q (w 0x27de18a89d693eb 0x20d441381cf1199 0x154064810493f3 0xb6416b87648193) (w 0x27f616c89f493f7 0x76a4ffc54f0b09 0xb6447c4a0180be 0xef41df84b09407))))) (q (q (q (q (w 0x281e29c82fc940b 0xa64504c59d0bbd 0x146c2f84a0b85b2 0xac1a2451b8a3e) (w 0x283602f81048a3f 0x1ab2507c5390371 0x2846004800f001a 0x6760ce805503bd)) (q (w 0x245e082891703bd 0x27b2509c2ed0be9 0xedc30f49ed8fae 0x187e2aa88c6876f) (w 0x285617185390c91 0x161a50bc1f503f9 0x199a503c337140e 0x132a11dc23b0486))) (q (q (w 0xcca50cc553039e 0xc0c1994a1b8602 0x28541878600943b 0x233450b4a1f8b9a) (w 0x288631d8104942f 0x17824ccc9990659 0xbfc4d84a238ba2 0x1c0a512c26104ae)) (q (w 0x5dc5034a278b9e 0x7f20bbc267082a 0x174426784c9045e 0x178c2ef85390b32) (w 0x10562a8870284cf 0x1772503c8990e05 0x250c0dc4a298ba2 0x154c2684a2b91f2)))) (q (q (q (w 0x28be510832c945b 0x7f446685390bb9 0x264c49f8a2a9463 0x3428f493f8aca) (w 0x20d400789f08a3f 0x27c62a385f69327 0x139c3324a3390aa 0x98412b81fc8ccb)) (q (w 0x149c2fe883484af 0x285417f4a358a46 0x4ee09d80e0946f 0x20ac007800d0da9) (w 0x128629284a08dab 0x28e61cd80230725 0x192251dc2330ac1 0xd941ca49eb93d6))) (q (q (w 0x28fe4d78a2a947b 0x23e2520c31112d9 0x26bc51f85dd0422 0x169c2dd4a3f8b9a) (w 0x29161b3839a9487 0x17744848a0f0525 0x158a507c5910b2e 0x26c3814a4787c6)) (q (w 0x2b400e80aa9493 0x29360e1829e9497 0x169c26484c50995 0x2b400e808a898b) (w 0x125a00ec0990156 0x248a045c47707fe 0x14c42ed4a4f8b5e 0x265c18c82a094a3)))))))) (q (q (q (q (q (q (q (w 0x294e13a85910ba2 0x53252ac4371105 0x1bda0a6c3050b5e 0x25ac16689bd04ae) (w 0x16b42a78a2494af 0x22e621b88b8944b 0x29663d184d70f55 0x26f419985770c91)) (q (w 0x1ac22bbc9230aae 0x283c4e946258c4a 0x183c345835893a7 0x1a2e23286008c1f) (w 0x12e2507c4e30f55 0x13fc2de4a5b893e 0x13b424f84b694bb 0x1af611986bc94bf))) (q (q (w 0x2742530c1d11281 0x13b42de49d186a2 0xf72532c5a914c7 0x21242a48369110a) (w 0x14c442d8a5c87bb 0x22162d389d690b7 0x180c30086bd11d5 0xd444514603861e)) (q (w 0x299e088813491d7 0x16442e882111335 0x266e47c85df0bc6 0x29a647c82fb112d) (w 0x1092535c4110b0d 0x624490496592ca 0x248621f84228313 0x3fa536c49f0b49)))) (q (q (q (w 0x32c2124a6f8186 0x29ce44d828a94e3 0x125253ac23502a9 0xdbc2644a77882e) (w 0x29ee2d6855b14f3 0xa6a53ec4df095d 0x153c2fe4a7f835a 0x2419e4a818b5a)) (q (w 0x2a162028a83801e 0x2a1e24b83e502a9 0x29f2544c0cf0515 0x29f61a1833f0336) (w 0x2a12545c2df0bc5 0x26f44314a85881a 0x173416e85dc951b 0x17344484a8f8a7a))) (q (q (w 0x173418b894e9523 0x188c36f43178b4e 0x1bd4338828a8dbf 0x2a5627c892a9527) (w 0x170a542c7ed1509 0x5c42494a97886e 0x29c619f8a709533 0x180254dc465091d)) (q (w 0x28ee2d385fd1476 0xdc424f81cb12fd 0x2a764c285e292ff 0x294254fc4e90b71) (w 0x345424aa18b9a 0x173c2068405150b 0x1fb429885db0932 0x2a0e0068a829547))))) (q (q (q (q (w 0x2a12514c5311451 0x2a161e184050fda 0x2a0a552c54f0afd 0x13bc3f44a838fda) (w 0x2aa610b8542954f 0x1242555c49f0975 0x29cc2124aad88ee 0x12640c387ca94e7)) (q (w 0x5d423f4aaf8c12 0x2ace10389109563 0xa5a55ac24b0ae1 0x2454080429780f2) (w 0x2ae60c984be956f 0xcf255dc5550afd 0x225a19ec06500da 0x7a4151829d04f6))) (q (q (w 0x1fa43ce81c903ce 0xa8a55ec7ed09d2 0x1e740e4833d04fa 0xe7219ec4e90fd2) (w 0x16c43f44abf8822 0x2b0e0e481e69583 0x1fec3fb81870299 0x1fb430686070f96)) (q (w 0x1fb452b87f6958b 0x2a1455d8a82958f 0x14c4551845d08ae 0x1f2c30487fb0fee) (w 0x2a0e56287ef158e 0x8342d084830c05 0x25cc25f84b70bb6 0x1fdc2d785cd0a62)))) (q (q (q (w 0x61c3e586090ff6 0x1fb456287ef1506 0x21fc3f944838b6e 0x180e55384838906) (w 0x1354541cac50b69 0x2a7c3ce4a858fe6 0x2a143f78503153f 0x1fcc30187e10906)) (q (w 0x2254153448394aa 0x1fb418786a08c07 0x225626a85b88fdb 0x24c542cac50fdd) (w 0x10d43f085b7153e 0x84425d40938906 0x1fcc2768a5f0fda 0x120a049c49f0126))) (q (q (w 0xcf455e4a5f886e 0x14c454187ee867b 0x10d43f0833d0fee 0x297c3f985b10906) (w 0x1fba241c49f096e 0x120c26a84eb1376 0x24c3fd8a5f0fe6 0x61c5638a848127)) (q (w 0x24e04987e88907 0x1e7420880790739 0x137426f87ef0fc2 0x1fcc04987e509ae) (w 0x1fca4ddc4d514aa 0x26ee4dd8a550b72 0x297e3f084dd0b71 0x29543f989bb086a)))))) (q (q (q (q (q (w 0xa8a049c0930fca 0xa408549bb8392 0x2b0419e40238046 0x11bc215433d89aa) (w 0x29542db87f29507 0x1fcc19e85b4950b 0x8343f6433d94aa 0x18243fb87fb0c92)) (q (w 0x12d454284830f96 0x12d60498a550fe6 0x1fdc3fd89110fd9 0x1fcc24187cb0c12) (w 0x1fcc2db849f14aa 0x432241c4b514aa 0x1fa225ac43500f2 0xcf43f044838906))) (q (q (w 0x13ac3f78ac509de 0x29543f984830fd2 0xa5e14b810a867b 0xcfc1a08a9b10d9) (w 0xf041e382970176 0xcf421a802306ca 0x16e2241c2750126 0x42c03c879d09be)) (q (w 0xcf43f28a550fe6 0x17ec44647cb886a 0x143c2bf87fb04fa 0x123c3f78aaf01ce) (w 0x2a140868ac502fe 0x1b7453e879d00f2 0x1f2c05d84250d6e 0xf241e084830f6a)))) (q (q (q (w 0x10d40118365078e 0x29543f98093067e 0x1fca011c33d0fca 0x8c3f28a5514be) (w 0x11d430f4023867a 0xcf632b81c08127 0x233a241c2750545 0xf241b245fb835a)) (q (w 0x26c230fc3931472 0x1f2e2d7825d061e 0xa4a3f6c2290ac5 0x21da3fbc1ad04ee) (w 0x94c2c0487784a2 0x22362f182d30aa6 0xd924d8c5b1053d 0x16b42644a398052))) (q (q (w 0x235e2d888d694bf 0x29f62a785ad09a1 0x834542c02b036d 0x1d4254dc4b9096e) (w 0x127c3844a9f85ca 0x100e20189ac9547 0x26b60fe82d31445 0x288e06080d10c39)) (q (w 0x24006800f0dc5 0x138c4104aa78e7e 0x293e1878a4e955f 0x85455dc2ab03f9) (w 0x1b5255ec5df0bb6 0x29ba36ac82b0012 0x7c0f04a6f82b6 0x19ec1454ac1804e))))) (q (q (q (q (w 0x2a8e2788aa28cf7 0x1e32562c3d106d9 0x113c4324ac789da 0x163c38685f49593) (w 0x2b2e17187948b1f 0x16ac2de84fb0f19 0x2b3e06e8994959b 0x28fa568c5ab132d)) (q (w 0x2334149830f034a 0x2b4e13a878f15a2 0x12844dac2b51369 0x71c0e481fd0cfa) (w 0x16ac13a878f034a 0xcec245899a95ab 0x81c0a28a530b7e 0x2b4c1518ad5142e))) (q (q (w 0xa544a182930b56 0x9d43c78ad1119a 0x1e44125892c94a7 0x16fc219893d0f12) (w 0x2b4e2d5818d02ca 0xc0c2ee8a530ed1 0x1d2c3958ad30f0a 0x74c33e80d701aa)) (q (w 0x285c10887810176 0xa542d582a315aa 0x2b4446682931286 0x38250bc2750f1e) (w 0x295413a82951286 0x2b444668a170016 0x11844cd4a178f1e 0x1e3c56888cd142e)))) (q (q (q (w 0x7f415a88909337 0x2b4446682930362 0x285e4cd82750f1e 0x1e3453680b701c1) (w 0x7f415a8a1714aa 0xa54149899b0362 0x1e3c56888cd1286 0x16fa4cdc5ab04ea)) (q (w 0x294e2d58a178866 0x29324cdc99b0ac9 0x9245174a6d8602 0x266c3ca4a2f80b2) (w 0x62c1a884ae9337 0x63450044af8322 0x16e43c9418d8316 0x1e22500c4d51336))) (q (q (w 0x1e32257c78b095e 0xbec4d34ad18b62 0x233c0d289a303fa 0x2b4415289970f1e) (w 0x7f425088fa919f 0x2b4e3c781a5035a 0x2b5613a82ab0525 0x2b540fe8acb0525)) (q (w 0x265c3c780b715a6 0x9d415181c9054a 0x7f410489089597 0x6ac00f81eb15aa) (w 0xa940e38acb0cfa 0x9d43c782a3132e 0x18242db401f9402 0x19f611381e28357))))))) (q (q (q (q (q (q (w 0x1e2200fcad1003d 0xc4414e4acb89ba 0x7c4674ad38386 0x233e0e78956803f) (w 0x7f24abcad1132d 0x14c451484b90362 0x255c500878f119a 0x1e2c24f84e50f22)) (q (w 0x266c3c9878d09be 0x7e3ca801f0f02 0x255e20b81850159 0x266c3c9801f0b71) (w 0x11740da8362803f 0x220429884b9096e 0x6c4488499b893e 0x2b4621b85be9403))) (q (q (w 0x248a0b9c1730669 0x2b5e2a78ad58b5a 0x213256cc0b50575 0xf241b14adb8452) (w 0x2b7e2d6860095bb 0x1fda516c1c51459 0x1940834ae18592 0x13ec0c6878095c7)) (q (w 0x153c262418d8f1a 0x2b9e279878c95cb 0x153c18987cb0b09 0x1da23e5c78f15ae) (w 0x1e140768a5702f6 0x1e5c2f38609085e 0x1e343c884110f96 0x1e3c26e84d70f12)))) (q (q (q (w 0x63c37a88490f2a 0x16e426a85b70322 0xd6434785ca8bcf 0x14c43c884e30c0e) (w 0x7bc000878b0bb6 0x1e02000c5c50f2a 0x16e400085e709be 0x113c1de84410b6e)) (q (w 0x1bd40658423084a 0x7c3c18191031e 0x12dc227891e83df 0x1e34298849f0bb6) (w 0x137c272878b0f22 0x17143ca85b909aa 0xd660c8818f0dea 0x23040be88e310ed))) (q (q (w 0x179e16f85cb8f1e 0x1e44347c43510f5 0x137426b87698f12 0x113c1de84410002) (w 0x1d2c0678423084a 0x7c3c181870bce 0x10d455f45e78f2a 0x426e878900f2)) (q (w 0x113c1de8441069a 0x626a8423084a 0x1e343c585311119 0x1184347878909ba) (w 0x4067874b02fe 0x179c3c2860d0f22 0xd643c085b909aa 0x63c37a87950f1e))))) (q (q (q (q (w 0x1cac00f87830322 0x33c3a5400183de 0x1e0c22784610846 0x85c2a041ef803e) (w 0x10d40874359879a 0x1e4c00085b6821f 0x139427487688003 0xcd415988768a83)) (q (w 0x4fc2a087811182 0x5f63c7817d03de 0x5fc3c5868f1595 0x1e442e6897303de) (w 0x7be304860d0f2e 0x7bc05d817d0f09 0x1cac06782bd0e96 0x247414682890b72))) (q (q (w 0x63c00086710b6e 0x7c3c187950316 0x25cc3c540018f26 0x5f627284df0f22) (w 0x5fc0878acb0f15 0x1e14306879112e6 0x1d2c0be87810b96 0x1cac05d80cf057a)) (q (w 0x247414682890b72 0x7c3c1818b031e 0x188c37a85c50b6e 0x1e4c00086bb0d62) (w 0x63ca8191031e 0x10cc395818d0f11 0xa3c33b865f14aa 0xaf416f874b019e)))) (q (q (q (w 0x7c3c1818b031e 0x5f626a85ab0b7e 0x1e3427c84ed095d 0x63c2e286f50db2) (w 0x20c6c4d50322 0x22844774191958e 0x13540c8878b05f2 0xbe436f891c8323)) (q (w 0x1e2421c85050e56 0x16fc00f87830322 0x14a426a80010b56 0x6342ef85dd089e) (w 0x42d585bd02fa 0x11842ef417d8f2a 0x7be4e680008323 0x17742948ac705f1))) (q (q (w 0x19cc36d8289057a 0x92c0c689dd0cba 0x7bc26a8ae70f22 0x5f43c28acd0f02) (w 0x7c3c1818b031e 0x1262000c7950002 0x171c352401f87c2 0x62e2d888ce82fb)) (q (w 0x108a0c6c27b023d 0x13cc572418f9136 0xbe6015836283df 0xf8629b840d0b0d) (w 0x1cca257c45d1539 0xd0c24e40238046 0x15061a18688893b 0x2aa21a1c3430769)))))) (q (q (q (q (q (w 0xf1c51c43b5879a 0x172e5388022879b 0x29022f3c4350dfd 0x13dc51646898b62) (w 0x2fe05f86128db3 0x27ba309c5cd13d5 0x146429746df89c2 0x1bfe2d78a1e8a5f)) (q (w 0x1ea395c169145d 0x11ac1ee407b819a 0xf7627b888c819b 0x38e071800701d1) (w 0x3a6266859309a1 0x3321dbc3b9076d 0x16ac49f40cd87ea 0x134626f880e899b))) (q (q (w 0x1de3d680770e45 0x1cce3d680690fe9 0x4ea3a5c1a51405 0x147a09dc0050016) (w 0x25c43d2451f801e 0x252446487368ed3 0xd661ac81428f03 0x1a2c21747838bc6)) (q (w 0x1e160d0828c8d17 0xd443c4c8d1083d 0x183e000860e8f17 0x98e29c82630b0d) (w 0x108c3c6c89b0521 0x176c2ee844f057a 0xf261e485e28f1f 0x12623c8c5a90fa5)))) (q (q (q (w 0xf1c17c47938826 0x14c442d84b70972 0x1254208843a85f3 0x16bc4fb47958926) (w 0x1f2e42780fe8f2f 0x284242dc98d1071 0x16bc2d2487b9026 0xb8c2f1488d8b9a)) (q (w 0x117443d48a18a72 0x2af44e248c988ae 0x11c44638557042a 0x218c2ed853710f6) (w 0x173440980931192 0xb7c2308782919f 0x238e26f87b091a3 0x2476005800501cd))) (q (q (w 0x1fe440a84dd100d 0x7e00f84928ff3 0x125248fc4610bc1 0x15c249fc40d08be) (w 0x12524b8c21b0442 0x253a4c6c3ff08ea 0x84c55d430b8616 0x5b409e813f0462)) (q (w 0x1c1c2fb413d82a6 0x140318a3c82db 0x171c23385f08427 0x1c1e0bc81508463) (w 0x18d24e2c69106d9 0x2776000846708d6 0x22423c271108d 0x176a4f5c40f080e))))) (q (q (q (q (w 0x40a4f7c5a30a7a 0x24e2081c0ed02be 0x40cc49398002 0xe00080028333) (w 0x185230ec0010c39 0x430c46158002 0x199e00086668c33 0x19a2048c0010121)) (q (w 0x40f846698002 0x18d6000863483e3 0x19ea11dc0010475 0x4511467b8002) (w 0x1940e381e88003 0x13ec283880e80cb 0x34c06c87f493ef 0x2846079842e81a7))) (q (q (w 0x287e28684fb1041 0x127c0e484f10995 0x28b603c81ea9447 0x174415181c303f9) (w 0x194a517c5910b3a 0x17da0d1c1a30c32 0x16a4413465388d6 0x102c2bf4a398b4e)) (q (w 0x18741d24a3d8a6e 0x2a76298858694e3 0xf1c1e44aa98822 0x7a403886e28793) (w 0x78a371c4fd10fa 0x176a010c1e90042 0x26e439b4abb8b3a 0x13f426549b98e82)))) (q (q (q (w 0x50a2cbc5a10b2e 0x18ca563c217042a 0x3b43e546338006 0xba2566c15f1597) (w 0x237a0fcc1f303f2 0x237e14e879f0386 0x1f72544c2c31511 0xd3c5384ae58c1a)) (q (w 0x26ee2d889ba95cf 0xcc4290852712e9 0x20ac13287a88663 0x148c208857e92eb) (w 0x149c2ee4ae98a42 0x19840ef4aeb8a42 0x138c4ba46618712 0x16c4511497589d2))) (q (q (w 0x2bbe01e837495db 0x148c26580410991 0x190408040418a4a 0x20c44a58aea95e3) (w 0x2a5440f4af383f6 0x2bd62d485be952b 0x23f44d84af7903e 0x7740ef81bd0336)) (q (w 0x1d7c061829091fb 0x1f0415e82df0336 0x19cc4188af315d6 0xcc411c88fd0cba) (w 0xecc276887b09aa 0x1ea402f83b10756 0x30e402881f09f6 0x30c264804106e9))))))))) (q (q (q (q (q (q (q (q (w 0x16a429283b10a46 0x10cc54a4041903e 0x17fa020c0410187 0x181c2db48fd8b5a) (w 0x20d4574882b152b 0x148c293833111fa 0x2a9c020882f103e 0x2bce1d583b10766)) (q (w 0x2bcc40289750b71 0xecc5538041105e 0x20ba579c3ab0762 0x18744e24af98b72) (w 0x2bee232842e938b 0x2bca57ec1bd1261 0x2a9c020882f112a 0x1061d583b10766))) (q (q (w 0x20143038ae91055 0x23f426a8975106a 0x148c29385b70b72 0x2b42198c81f0662) (w 0xcc441783ab8b52 0x12da020c041103e 0x132a198c4b9150a 0x72429185250b62)) (q (w 0x25d606c81068767 0x15fa574c3670855 0x9ac2908523082e 0x1040fd81f704d2) (w 0x13cc44a882e95e7 0x1040fb826b15e6 0x10cc1ba41f783f6 0x20ac30685b483f7)))) (q (q (q (w 0x135427d84f7105e 0x7dc02087d70766 0x1e421a885e8083 0x106020881e83ef) (w 0x1a42135c869064d 0xbdc19343b38c3a 0x13240fd85ba8b6b 0x14941d8881f03a2)) (q (w 0x207a0fdc5230b56 0x148c29281fb0996 0x274439f41fb8b56 0x113c1d8c6b9086e) (w 0xec433c45258ebe 0x20140cd80cf0522 0x13e42df87a91026 0x7ec2d484fb09da))) (q (q (w 0xaf440f875f089e 0x149c29085db05be 0x20c457582d90f82 0x7ec27d881e8763) (w 0x217e06589d48f83 0x12ae25589050705 0x207a3d4c7c10f51 0x1f0641581fb09e6)) (q (w 0x7ec0618af50a29 0x1ea40ea87c10ace 0xcbc292868490d3 0x2bac2ed82bd08c2) (w 0x1f0412585210a4e 0x20c43d483b10fae 0x204c061880510d2 0x16fc24085da8a4b))))) (q (q (q (q (w 0x14943058831146a 0x149c06185150b52 0xec43eb81fb0a42 0x1f042b387a903aa) (w 0x30c276881e8187 0x288419740c383f6 0x149c23085da83f7 0x5943af88310a42)) (q (w 0x30e1d887d70186 0x30c39f843715ed 0x149c2d789188187 0x30c57c43b18a46) (w 0x20ac291858109aa 0x12f2020c0410a42 0x1140f445218326 0x32c1a889d48a47))) (q (q (w 0x65c12181de8a4b 0x3ac05e8100832f 0x14ac1db8572817b 0xf461e8842a876f) (w 0x12421c4c05f0711 0x3bc30e45278826 0x16dc417473f81d6 0xec43eb475f8186)) (q (w 0x1d7c303860d106a 0x10602080c3105e 0x125424984130875 0xec61dc85728187) (w 0x1d7e17a82f10ccd 0x2a2a3d4c3030671 0x1b44ba47c188c2 0x19ac36484548faf)))) (q (q (q (w 0xf6c1e985708cd7 0xf6e23c879687a7 0x194a1d9c3b31589 0x2a4441346c98ebe) (w 0xe5a3cbc75b104a 0xf6c3bc48058822 0x204e30686a3138e 0x11541b6c3a306d9)) (q (w 0x1cfc0b286910d9a 0x114080810501de 0x182402c367100a 0x26fa314c3a50c52) (w 0x2a7a40fc2e508c2 0xb644ec482b85b2 0x16c418182a4905f 0xa9641287dd0efa))) (q (q (w 0x76c0ef821b0381 0xee01d81da8437 0x20c6077804b0862 0x60c23087950f05) (w 0x21a62808a9c906b 0x1bfa482c2d90675 0x4e405446ff8082 0x1a3248cc09502a2)) (q (w 0x4041ea801906fe 0xef421789210862 0x271200cc423084a 0xf6c3e443d58682) (w 0x20d2346c76d0f8e 0x24044483585be 0x173c21d83ff0826 0x50c24982170a76)))))) (q (q (q (q (q (w 0x1f0416f85df092a 0x226020818308c2 0x2486160819f0521 0x164444988c3054d) (w 0x230e02085df066e 0x25d63b983db1019 0x22a24d1c0411345 0xda453840db81b6)) (q (w 0x1044ce49bf86a6 0x27460e884ce933b 0x16442e28a130541 0xbec18081fc9427) (w 0x2412510c0410542 0xb041484a35830e 0x17240404a8b832a 0xf5c2e383a48103))) (q (q (w 0x19a41ebc5f70bea 0x230e50488c29523 0x15ba504c6090fb9 0x88611e81dd0442) (w 0x13ac2a7849f14bd 0x206c1ed877494bf 0x2a7e0bf868e953b 0xc3a527c041149d)) (q (w 0x8f40f84ac58082 0x11843ac423d848a 0x2bae2308756848b 0xbbe17782f303e1) (w 0x1043dd82b91029 0x10941de860e95e7 0x2a343a24af78846 0x27142154a8d8082)))) (q (q (q (w 0xc3c4eb4af99092 0x17342ed853d0b5e 0x11843ae430f8082 0xd3c1b589be95ff) (w 0x2a7e2308a9e9603 0x76a01dc0350075 0xec21880370062 0xde0b887948063)) (q (w 0x10fc33583bf0761 0xc144eb403b87a6 0xa0c37a43b18b5e 0xf4e2308862877f) (w 0xb1e0ca82c70521 0x10fe2ef84610eb5 0x1bd61b5804f0709 0x18b608980f10c59))) (q (q (w 0x231a581c599096d 0x6da582c5ad0aba 0x156c36a4b078a7a 0x2c262d688c70a9e) (w 0x7f217fc04105fd 0x10445e41fd8082 0xbf602082fc917b 0x1882350c0410d41)) (q (w 0x10416946218082 0xb3e02082ce85a7 0x24d24a6c0411299 0x1041f549358082) (w 0x1516020854487d7 0xae24afc04112bd 0x10444b42b98082 0x25ae020896a912f))))) (q (q (q (q (w 0x23324dec0411379 0x1044d348cd8082 0x26be02089ae934f 0x223cfc0410f3d) (w 0x1044b740098082 0xc26020830892df 0x32449c0411125 0x104007400d8082)) (q (w 0x1d560208754801f 0x99a0bbc04102ed 0x10451842678082 0x1ae020806a9463) (w 0x95a2bbc0410aed 0x10451f42578082 0x28de0208a36947f 0x295a512c0411449))) (q (q (w 0x1040a64a578082 0x25860208960829b 0x29a20c4c0410311 0x10455e4a698082) (w 0x21de0208876957b 0x26b21eec04107b9 0x1044f549ad8082 0x4f6020813c93d7)) (q (w 0x23fa28fc0410a3d 0x10446f48ff8082 0x1060208a2e91bf 0x18ca0ecc20103b1) (w 0x1bba058c0230162 0x92c2b942018012 0x27044de83348c67 0x28be12588388ddf)))) (q (q (q (w 0x1b5a40fc171103d 0x2c2e004800f001a 0x2c2622b845d1612 0x1ea2586c18712dd) (w 0x44c0594b0f84ca 0x1e42878abe8227 0x10d403c810a9623 0x2afc1e6848e8217)) (q (w 0x8021e6c50f0822 0xbfa100c00f001a 0x2c4e19a833b04b2 0xc54438859d0c01) (w 0x20d447843158b5e 0xb3443b48718176 0x28de51b8886962b 0x2c5e004800f0d51))) (q (q (w 0x2c6617f88770671 0x2c6e58982dd059a 0x2c6a51bc2d9146d 0x17444f14b1d830e) (w 0x24dc43b889315c2 0xb64482887904a2 0xcd417d887690f3 0x21dc37b49058676)) (q (w 0x1bde48282cd137a 0x278e39480cb0ed9 0x2aaa01ac0350861 0xb043334b1f89e2) (w 0x1e43db4b21857e 0x117455347b7886a 0x275c2ae855b157a 0x2c8e2e685ad118e))))))) (q (q (q (q (q (q (w 0x10c2592c53b154d 0x10d45884b2786d6 0xf3621a83cc9623 0x2ca63a080cb0f85) (w 0x23c439380cf0e5d 0x1eec06587389657 0x11841698862965b 0x1eac0878806965f)) (q (w 0xb3c5628a4c9663 0x2c62170c9f505c2 0xb2e58982cb05b6 0xb6e30083131579) (w 0x7f2589c5af0b9a 0xb2a58cc25304ba 0x10d429342cb8306 0x2c9e0798b268a4f))) (q (q (w 0xf3603c83cd0215 0x2cce3d783db0ed5 0x7f259ac1ad11f1 0x222a186c311061a) (w 0x241259bc74b0082 0x1ea259cc18305be 0x2c560bd87a9962a 0x237a59dc1870ded)) (q (w 0x2cf6182833304b2 0x17f2058c0d10161 0x17f61bc83e707d2 0x233246fcac511bd) (w 0x28f42ee85870452 0x160a205c5370816 0xb444668b190aae 0x14dc2ed85dd0786)))) (q (q (q (w 0x48409e43c38b9a 0x2d060d288f8967f 0x42563cac70bc1 0x46004800f001a) (w 0x4f25a1c20d0bc5 0x143c2c2413d823a 0x11445804b458822 0x2d2600d8af6968f)) (q (w 0x231a089c2730225 0x13f41ff84870ac2 0x16021ccc399072a 0x121e27b854f04ba) (w 0x7f258bc00d162d 0xccc50d82fb85f6 0x29c61ab8a709437 0x26ea4e0c9c11379))) (q (q (w 0x16843844b4b84ea 0x2d3e27e8b4d9376 0x23325a8c1c91361 0x2244384ad395a6) (w 0x2412438c0bb1656 0x222a3d4c17b0f52 0x7f25a9c2d90dd6 0x94c2914b558576)) (q (w 0x7aa291c0fd0386 0x6b4570850910ee 0x96612c82fc96af 0x5ce58a81730676) (w 0x22aa17dc30105f5 0x265a58ac94b0602 0xd4c5734b598b62 0x2064454875895cf))))) (q (q (q (q (w 0x2d76186829c96b7 0x288a0bec34302f9 0x288e2d88aa312aa 0x2d7e23984770401) (w 0x20925b0c18714ad 0x12525b1c7d30f52 0x8741934b65880a 0x2d9e2a5856c843b)) (q (w 0xc4418682d3158d 0x2b1e2cc85a1054e 0x132c4aa831114e9 0xef43354a758e12) (w 0x2d3627b8b4c96d3 0x2c0a352c3430d49 0x2dae52885030a62 0xb4c1f082291479))) (q (q (w 0x1df442e8b0e96db 0x3b439d477d9072 0x840dd81e290bb 0x2dbe4538b4e961f) (w 0x1f4a5b8c21103f9 0x5f25b9c7d9169a 0xd4c1a88ae70c3a 0x226044883482fb)) (q (w 0xef400d84a50c1d 0x1a92252c425051a 0x95c19b46a58c3a 0x2dd62308b12906b) (w 0x24144af82511299 0x257e1868a4c929b 0x29363b180c50e85 0x2dde4e684fb0f79)))) (q (q (q (w 0xb825bcca551655 0xb8613a883f0b5e 0x208a016c3b50059 0x2dee2dc83b59696) (w 0x165c14e823312a9 0x165e0e48b4f1376 0x70c14f83131081 0xb842d58295059e)) (q (w 0xb8613a85b91152 0x1f724aac9fd1079 0x9d414a88a905ae 0x242c51089a6969f) (w 0x2dfe2d58b7d84ea 0x252a4a6c1831299 0xb3c5a0494b94da 0x109a536c311061a))) (q (q (w 0x109e229835500fe 0x27325c0c1a50525 0xd2c47d4b8389f6 0x35c06f83190692) (w 0xa8c0e38b7d14da 0x9d42f28565132e 0xc665bd85ab0636 0x1b4c47c81a51345)) (q (w 0x265c15181c7059e 0xc6417080d701be 0xb865bd85ab04ea 0x169218cc8cd1049) (w 0x69425080b7133a 0x250c47c8b3501c2 0x2df452a8825119a 0x9d42f28b4b132e)))))) (q (q (q (q (q (w 0xd261708b7b0b56 0xbae14a88cd05d5 0x16ac4cb8b4b0631 0x7f44da86d28633) (w 0x2cd40d284a111be 0xbac18c894311f2 0x15944cb82a3038e 0x16ac17083491696)) (q (w 0xb8613a831b16f6 0x69417d89b11045 0x35c3fa81c70526 0xb5c421827512aa) (w 0x69417d42d78b72 0x16e416b87da8633 0x23e418c86ce85af 0x265c15182cf038e))) (q (q (w 0x2d3c06b80df0aca 0xb8413a82d70b56 0xb5e17d88aa859f 0x71c15d80b50fe9) (w 0x1644455829d03fa 0x23e40d28a2105f6 0x1f6c4aa8b151212 0x252a18cc2750b72)) (q (w 0x23ec0fe434984ea 0x1b3c0d284a1016e 0x25444a188f9166a 0x265c2b28b4b05d6) (w 0xc642d582a3038e 0x2d0451041c784ea 0xc642d581c70692 0x71e13a82e1059e)))) (q (q (q (w 0x2732167caef03d1 0x71c3de42e18a0e 0x16e40e387c51706 0xbae0d48910838f) (w 0xa540c980bb1145 0x154c26543198526 0x116622c87028693 0x125c249893f080a)) (q (w 0x23ee55b84249087 0x24fe2e78477140d 0x1e524a5c4770e05 0x20f41728891127e) (w 0xd54335493f82e2 0x255623b8b6492a3 0x176412985590b05 0x59448d49b5919a))) (q (q (w 0x281e3a18763149a 0x1fd223dc47b0e05 0x1b6571810700da 0x41e29885030971) (w 0x7f2526c53d03f9 0xf1c1b14a6d9222 0x79c27e8822962b 0x2d960c38878969f)) (q (w 0xf9c23fc3a908fd 0x1edc208848f06ca 0x11741b24b7b9622 0x29b21b2cb1116f6) (w 0x89446687f712fa 0x170a3fbc1e703d6 0x2e0c412450d8a1a 0x12ec56e84b88b87))))) (q (q (q (q (w 0x1264558848e94db 0x176c1d383a9078a 0x6b43fb43a98b46 0x16c34c8980878b) (w 0x2bc436347f78d6e 0x2bc608c80b29563 0x12ec25c802915b9 0x9dc0d281fc8053)) (q (w 0x2d120d2c2950536 0x2c640fe87030ab2 0x178c2e885cf0a6e 0x143c20888bf0bbe) (w 0x24fe230893e8537 0x1d3a56ec1210e05 0x2a625bdc16508c2 0x10dc2864b7d88c2))) (q (q (w 0x2e1652a873a8a1b 0x2b4c3bd4b879706 0x10144da4b8981da 0x61c20888bc936b) (w 0xa6a5c5cb110f6e 0x2e3641e82e508c2 0x1162278c4f10051 0x11d4381445988be)) (q (w 0x11ee23e847a88bf 0x11f653f897d0051 0x24ea4bec1631235 0x11741004a7f80b6) (w 0x843fa420188ae 0x26ec12e827d00ca 0xb3a032c1c916ba 0x9ec42683e91632)))) (q (q (q (w 0xb3e0e489bb169a 0x68433d82f50439 0x1aec31182911242 0x10944ea86810e16) (w 0x21362dc883c843b 0x4025c7c24116cd 0x87431c80ef009a 0x1ac2026c3510a4a)) (q (w 0xefe21288a3077e 0x1d82292c73f0749 0x2ec5948b3102fe 0x4f609e806c9663) (w 0x14240d7835f097d 0x2e4e2358ae69723 0x6bc1af802d1721 0x18fc35c8018805b))) (q (q (w 0x6633886791092 0x208a5cac5930975 0x14444004b978392 0x254c1a344fb89f6) (w 0x6600c828a9733 0x27125cdc27d0fe9 0x11e418a49c58a92 0x1edc45e8b10862b)) (q (w 0x93c0fd48bd8822 0x1c8c5cec16900b6 0x1c0c206840f106e 0x1264249801f08e6) (w 0x2e7e07b837b0876 0x20243a188611715 0x116420684989717 0x210c23984770e06)))))))) (q (q (q (q (q (q (q (w 0x210e238870288b3 0x1aea5d0c15f01fd 0x11e454c48ed91da 0x29cc2c5804c9533) (w 0x170c426404d8196 0x2e8e29a8586909b 0x2e965c1894d0eb5 0x1f5e3eb8b9b1375)) (q (w 0x288c5cdc2330539 0x2e9e41181c915da 0x17945d4c5971045 0xd344364bab8b72) (w 0x6c2124bad86ce 0x19cc439828d15ee 0x1426284897e8037 0x2a2421289510845))) (q (q (w 0x29c24a8c67310e6 0x2cfc381497f86aa 0x190c578800294e3 0x188c3c280610c4e) (w 0x109453986bb057e 0xd541ab862880c3 0x4040b2816900c2 0x32c4a8863901fe)) (q (w 0x162c1df821c80c3 0x9cc4bf821d8b1a 0x7c42958b8e877f 0x1e1430e8615074a) (w 0x1aec16082bf0c46 0x189e4bf842514e6 0x254403086e901d6 0x71c06581d5077e)))) (q (q (q (w 0x1afc01a810080c3 0x208a01ac0ef0c72 0x190e1b386299546 0x2da4211497f8862) (w 0x18643af4af1884a 0xfdc02b8524967f 0x1adc34c8383070a 0x15e0758ae7084a)) (q (w 0x11542a486a70d91 0xff4254452596d2 0xc7c190869f0522 0xe8c2e385f50ebe) (w 0x10941a883550a4a 0x21cc37687111242 0x1b140b281690c46 0x1f2c36386bf0d86))) (q (q (w 0x71c065842f10ca 0x254437486268643 0x91c19744a9877e 0x239c339875f0d02) (w 0x115416181651512 0xd5c39f86190d9a 0x3ac06584250846 0xc742b8445581de)) (q (w 0x1bb414583d10ca6 0x1adc311884910aa 0xe7c22a86bb0d62 0x3ac07784a90a92) (w 0xc760e380cb0642 0xf640df82410445 0x248421586670ebe 0x186431188c50caa))))) (q (q (q (q (w 0xd5c389870d0006 0x162c138821d0be2 0x7542548549063a 0x3bc07581c70196) (w 0x1d7c2c740038642 0xd442118921094a 0x6fe21283570c32 0x19c4424836d0855)) (q (w 0xd5c39f8691037e 0x3ac065842506a2 0x17d20dfc5c701de 0x21544908785167e) (w 0x6fc35d86b10c46 0x171c07780eb0196 0x5b40b483fc837f 0x1d7c120854b1332))) (q (q (w 0x14b40a5416d8cce 0x1abc0b68921033e 0xd441ab873f0c32 0x6fc2c68271043a) (w 0x3bc00183a30742 0x71c065832101d6 0x2124321842a8007 0x1dea0a5c8170ce2)) (q (w 0x2c4c41f846f027a 0x1d8c0bf846108ca 0x71c09ec0bb019e 0x5b62dc8743109a) (w 0x208c0cfc4f7059d 0x119425183cd037f 0x96c42581508447 0x2b04269891d0252)))) (q (q (q (w 0xd9c230845701ce 0x9f42188abd00da 0x2d7414e859d0b42 0x16c40e489bb1092) (w 0x267c21288230d62 0x2eac3bd880906a2 0x88c232828108de 0x1b62dc81c7109a)) (q (w 0x1dec0ae8b750ec5 0x564036883f062a 0x39e23285b9109a 0x16e4237886f00d9) (w 0x4a62278abc80db 0x275c18985cd0846 0x163414743158b5e 0x12d4289428f9146))) (q (q (w 0x7ae0f581e10392 0x2bc2f184890219 0x7ac106820f0422 0x93c391818500e6) (w 0x1aec343832b0472 0x2dd43b182c3062a 0x16bc4eb82ed158a 0x20dc073806d107e)) (q (w 0x1d0c42681c70446 0x5b42dc84650946 0x115c1f1870280db 0x21844b18493092e) (w 0x15ac4b240739012 0xd4414583250b1a 0x1dec0ae88c700e6 0x16bc4eb82ed07b6)))))) (q (q (q (q (q (w 0x20fc5ba87630586 0x1872057c5b90c16 0xd444c0804900a6 0x18bc0de8b4e8093) (w 0x187404781491272 0x14e3f981930342 0xd3421883670731 0x218403c8053051e)) (q (w 0x109c1d280491012 0x2bc0c28723049e 0x188c424869903fe 0x2b1416186870c9e) (w 0x2fc2a382ed0626 0x1adc0ae846908da 0x275c3b186bb0d62 0x2dd418a877b118e))) (q (q (w 0x182c41f83db0b5e 0x21340e38223106e 0x16e423287430fe6 0x1dea024c16d00da) (w 0x61c0b98b1b128e 0x4f2029c7430fb6 0x96c5ae406d8b72 0x51c0b3877b0e46)) (q (w 0x64c0f082390656 0x11843b182c3051e 0xfcc02282ed092a 0x2e5c1c18385053a) (w 0x1adc34386230d32 0x20241a884250d76 0x10a423285b9096a 0x226c147408f80da)))) (q (q (q (w 0x18741ab81a1084a 0x11b407980f1074a 0x1dec161842708d2 0x6140ba87630e46) (w 0x16e43f9815902fe 0x10415585dc81cf 0x79c12e8b190afa 0xb0c147819303c2)) (q (w 0x20dc24a84610ec6 0x2bc14e83f3008a 0x1a645cb8383070a 0x1aec35b86870c46) (w 0x23c4048351084a 0x1b42148465096a 0x23e2dc874300a6 0x22c09ec4570e05))) (q (q (w 0x202443089630926 0x1b4073808e828f 0x21340e380530092 0x208a024c5b90e86) (w 0x5fc05d8ae30fae 0x134a029c0cf0ec6 0x14c0e3406d86ea 0x14e2dc87430b72)) (q (w 0x2024047cb111755 0x21cc212834d06a2 0x16e441f842f0d7e 0x231c097807281cf) (w 0x2dd43b1815d05da 0x16bc4eb83db0ef6 0x12402980e7109a 0x10ba039c5b90e86))))) (q (q (q (q (w 0x109c048864d118a 0x7fc03981850e46 0xbb456282c302ba 0x71c5ba89d70ec6) (w 0xf6c3bd85af0fe6 0x12402980e7109a 0x258a039c5b90e86 0x1092048c80910c2)) (q (w 0x5261a8812f8c4a 0xde20b6c4fd1585 0xe5408584fd123a 0x5fc097834d073a) (w 0x218404880790812 0x11c438181491012 0x71c140807308ea 0x12402980e7109a))) (q (q (w 0x1e0a039c5b90e86 0x230423082df04ca 0x61c05d80cf0ec6 0x1c0c2e783a881cf) (w 0x2e2c4308091003e 0x2194212844f06a2 0x10bc35f887301ce 0x1cc3ed81871636)) (q (w 0x128c3a1884d038e 0x27c2039c5b90092 0x168441b84d30c16 0xbb42d889bb169a) (w 0x2e5c1b3829d1046 0x1ac442488550856 0x39e41f8351084a 0x18743db88b707ad)))) (q (q (q (w 0xa3c21581a106ce 0x1ac4311884910aa 0x1fcc0e384250d76 0x23a097c5b9107e) (w 0xb0c213812f069a 0x3cc07887630e46 0x5640bf818505ee 0x20240fb84b50ef6)) (q (w 0x16e441f81c701ce 0x22c2398702811f 0x1240478742825f 0x12602980730b72) (w 0x11d4238853f0e05 0x237c2308b1310a6 0x2bc120856c811f 0x231c41b852b0a8e))) (q (q (w 0x11d40498667074a 0x1c0c08b8115079e 0x113c22b845d026a 0xa7430c861d157a) (w 0x1bb41478b970342 0x1adc34386230c96 0x20241a884250d76 0x173402987f3096a)) (q (w 0x237c0ff81f30b5e 0x71c16180f101e6 0x1cc047876302ba 0x21341ed877b0e86) (w 0xe92057c5b90092 0x4d43818117079e 0x1fcc227845708ba 0x2e5c55e829c822b))))))) (q (q (q (q (q (q (w 0xa3c0d0861d022a 0x109435d86230c96 0x16e43f9884d038e 0x247413685fc822b) (w 0x1e40858b110732 0xd341a8880910c2 0x6143918427022a 0x1d8c161815d015e)) (q (w 0x7cc07980f1011e 0xf6c2d788df0ef6 0x16e43a181c70502 0x173418d805300e6) (w 0x1f6a024c84d0092 0x1d0c42680491676 0x28f423d40498b72 0x14e2e68a810a9e))) (q (q (w 0x552039c55b1045 0x5d40a340af87de 0x166408340f38e86 0x6a4020411594a2) (w 0x10629885db022a 0x208a08bc5e5174d 0x1c0c202857f0aa2 0x14c4020845708ba)) (q (w 0x1062dc81170a06 0x1c0c23a8073118d 0x14f42ed845708ba 0x20fc2e685af11be) (w 0x50a020c5b90082 0x2440974073857a 0x5d4404886101e6 0x63c54440f38e86)))) (q (q (q (w 0x113c2308763019e 0x1240208816822f 0x1922020c5b9109a 0x277c01d40498a7a) (w 0x93c07780ff1236 0x182c391806102d2 0x10ec41b841306f6 0x119c5be8795092a)) (q (w 0x3dc3f9846508d6 0x4b40e380410196 0x5c40a2884d08c2 0x2db444c40618b72) (w 0x10ec239850f0e06 0x11844aa84590f2a 0x182c001412f82e2 0x18409788370007))) (q (q (w 0x1fcc42683db107e 0x1862dc804101ee 0x2da2097c46f1599 0x1094566846908da) (w 0x3fc48d863910e6 0x51e3bd80ed02be 0x32c3f9812d00c2 0x1862dc81c70082)) (q (w 0x1d7c334823f0649 0x19cc3428921108e 0xb0c06586390c7e 0x14439f414982ca) (w 0x19bc0a480ff020a 0xb0c0658427074a 0x5ce233846b02ca 0x26c3258a670e0d))))) (q (q (q (q (w 0x117421187030d76 0x5e4061844f08ae 0x1fcc23281730e46 0x59416180cb01ee) (w 0xc345a8418f8ec6 0x143c51e88bf0142 0x178c55d843b03f2 0x1c0c20685370932)) (q (w 0xf6c3ca895508e6 0x54c45f830c83c3 0x4d421d81110a1e 0x11dc202864b092e) (w 0x117421187030d76 0x1d8c0f0844f08ae 0x217c02d861683c3 0x79e0b280cb06a2))) (q (q (w 0x1cfc0a48051018d 0xb0c21383a50cde 0xa9a063c0cb02ca 0x11340ab8595007e) (w 0x177c174827b055e 0x28201fc30d0b9e 0xf8455d825316a2 0x5262878537147a)) (q (w 0x5243818473007d 0x143c45f830d07b6 0x1d7c19241498822 0x248409b80a503d7) (w 0x1904311864b020a 0x1ec35d86190d0e 0x59416180cb0846 0x5241e780c680f7)))) (q (q (q (w 0x202403d844f08a2 0x7840bc872303ce 0xc07580ef106e 0xf6c41f818f0f96) (w 0x3dc3f9884d0502 0x71c161831b0196 0x16e4030876302ca 0x119416d407b8082)) (q (w 0x17342d78849085e 0x281c41f8637089e 0x1dec076812f14de 0x2134030876300f6) (w 0x10406580f70b72 0xd240fe4061838e 0xc3415385a104f6 0xe3c314407b8b62))) (q (q (w 0x11845be84950876 0x257a052c0f702e2 0x176c17382d30b22 0x1c0c29d85e31576) (w 0x104052847708e6 0x21342308061102e 0x1fcc09681470b72 0x16e40e380410196)) (q (w 0x18dc424897e814b 0x59440b80cb01fe 0x103428f40c78ec6 0x1cd45b585cf080a) (w 0xfa0a3ca51022a 0x102438185cf13de 0xfe061849507fe 0x21cc4ea8b490521)))))) (q (q (q (q (q (w 0xcbc34081498ce6 0x5e4391824f03c3 0x182c02b8809007e 0x1fcc1408147106e) (w 0x205c18d80cb01ee 0x11943b181650586 0x31c21480ef01d6 0xf6c41f846b08ce)) (q (w 0x10403080a5109a 0x191201fc5b9038e 0x4d400a811b0c2a 0x19043258105026e) (w 0x45c21182710d76 0x3ac077803f089e 0x32c3f98467018e 0x5940e382c300c2))) (q (q (w 0x51402080a50ec6 0x16e442683db107e 0x2e740bc8722802b 0x2c0c2ed403f973e) (w 0xa42063c53b06b6 0x91c0a5867b002e 0xca4197810505ea 0xfc0a486810c72)) (q (w 0xa040a388370c16 0xb0c40b831b0fe6 0x1f2c07780eb107e 0x32c3b1816507b6) (w 0x5c10181a2807f 0x192c0828291026e 0x108c35d86410c46 0x3ac077803f089e)))) (q (q (q (w 0x21340ea80150f96 0xb0c03080cb0fe6 0x2943b18165038e 0x1a2a00ac0410b72) (w 0x218c42481f9157a 0x113c31b85cd0b5e 0x4bc50380ff107e 0x59400a877b01da)) (q (w 0x3dc14080a50ec6 0x71c020831b0196 0x20fa00ac84d0b72 0x5e232846f0762) (w 0x11c028805b0c1d 0x44c43980fd084a 0x114c36386bf0c82 0x3b40658865085e))) (q (q (w 0x3b400b87ca807f 0x1ea437b877b02b2 0x71c02080cb109a 0x1062dc80150fb6) (w 0x11e13285391435 0x246c31c8b6913a9 0xfdc335405181fe 0x1ac43498383083e)) (q (w 0x29652a804080c3 0x1040528b830e75 0x1cea052c1c70196 0x287c4e640fd8b52) (w 0xd0a08dc0410227 0x2a4c1a983510c3a 0xc8c2b9413794e6 0x3ac29483f301fe))))) (q (q (q (q (w 0x5c425485e3092a 0x1904376803508c2 0x1aec35b88730eb6 0x13421282bd0586) (w 0x203c3f4877706a2 0x10442682e11706 0x71c08d860b014a 0x2e1c233846b08ca)) (q (w 0xa052c04108de 0xb845c1880f0fd2 0x2945c3811b0082 0x218444140038082) (w 0x46e27d89cc814b 0x142001c0030082 0x3b40af846914de 0x209c3f483db0eee))) (q (q (w 0x1aec32080cb1706 0x173451d8425079e 0x2e0c407882706a2 0x32c089856705c2) (w 0x1040018b8708ca 0x2e82089c1c7109a 0xf6c3bb414b81da 0x80e5c188270347)) (q (w 0x80c111c0cb1599 0x1040e38b870226 0x292089c003109a 0x29608980410b72) (w 0x246c232844f05b5 0x3b40af8203959a 0x144440689750b9a 0x29406585ab139a)))) (q (q (q (w 0x213402081c70226 0x2cbc59540038006 0x2c1422b8abc814b 0x44e2e689d71646) (w 0xcd211fc0cf0ecd 0x96419a424185fa 0x29fa123c17b0676 0x27dc39080ed06a2)) (q (w 0x2e944e681890eee 0x2e0c3e9811b16c6 0xeac396424f970e 0xd4444f42538f4a) (w 0xb7c0c842598336 0x1d6c532875884bb 0xa3e44e842284db 0xb6e39b89cf0e75))) (q (q (w 0x10742f185290df5 0x157c5534315889e 0x13e421c85ba863b 0x26e433043218b52) (w 0xd440c487811352 0x13cc27c87390336 0x16f439d82db09da 0x1e2216dc72d0b56)) (q (w 0x2602191c4bd069a 0x13fc407432980ba 0x295416d432b89e6 0x295439842db849e) (w 0xbfa16dc2db0687 0x14a437c4349951e 0x228c2c6825886db 0x17fc1f689d684b3)))))))))) (q (q (q (w 0xb643de43838b9a 0xe6643085be870b 0x27621cfc9d30f79 0xe8616c896f0916) (w 0x16f41d084ed0e75 0x3f639780fd0b7e 0xe7c3de84371265 0x16a41c28ad10b52)) (q (w 0xb6c12780fd15a2 0x74c15140fd8686 0x276409d81f303a7 0x9d44fe896f1456) (w 0x2ac4217413b85b2 0xd9c0de894085b7 0x212432f842b03b6 0x8f21a1c6710cee))) (q (q (w 0xe1610d81df0cae 0x14a411e85470add 0xdf42f186150992 0x10ac227835306ce) (w 0x21243798423084a 0x197432d866310e6 0xa4413882bd070a 0x3bc24f8343121a)) (w 0x32c02f82db01d6 0x47b 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1842008535035191302),(1,92915846938689),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,981897982155915292),(10,1116985623434821697),(11,9335169500115546923039),(12,2150183025944424012641884709240852),(13,8458012414493703604840307800293382),(14,4219246330294769081509776649846929),(15,120960776265888),(16,1044931881915957381),(17,548888),(20,8560320698774136848533),(22,623994323798522638502382862469),(24,12618906069084391374855),(26,228700096462855),(27,74962293146670611062562968),(29,61147084234341886817455780249299451932),(31,2028473713041784216531833211527185),(32,136350784110696),(35,9335137999112310849705),(36,1148557008569860269),(38,174245675508139082773148121130406032875545),(40,2150158270770637030221471962808340),(41,5172640921553347552238305503600760),(43,1260136400722344240614223158894542037954232326),(48,560804118181339986443303505563783516405788),(50,614091105826510072392300306552),(53,539803519761609985081052635269),(54,609138438938087854518983508102),(57,8117288054694178029629),(59,9150490359409638965264),(61,8892375605646690926751),(64,14093889002891697938463),(68,76473708675591085923434644),(69,972891332455694495),(71,9408979024648380588152),(72,76473708599011747832594456),(73,1148557009711145167),(80,1144045712428351662),(82,9408978987265320747029),(87,8818543580162647392415),(88,1955489992997716795398),(89,15975105562108967944211),(94,153933305765896),(95,15237249312708716838931),(97,9150584980634231570577),(99,9335097462319430082761),(100,1261030437799796741),(102,1860056472676327497),(105,9150292209824074612856),(109,139100368904345),(113,98966516727957),(115,5152346108668553388509969026392084),(116,1071984270166769830),(121,9335169481423849062424),(126,1139547601902239768),(129,1261043631872221192),(131,9335137994716478775460),(133,110512261243028),(135,905316444572688532),(137,77078356160946423746199576),(138,9335137994716076122276),(139,76473708671047347946823730),(141,16711491656),(143,75564874335441879278280861),(148,1139548157497426013),(151,571992888884535316),(155,2474634730840729328890195841531910),(157,626472017302837919529655664792),(158,9335169515514481967224),(163,626470506108633883748926300316),(164,8458012414493703636367154459328518),(165,1261043631872221204),(166,140204712665248),(182,1040442026183917704),(185,21103644618596128918538519307553546257),(187,626470506219228780348556173457),(190,69288585408775268712773307288669798406),(196,16980123793),(197,1071984270167023791),(198,9224227824150619873437),(199,2821381854143680184956438327889579258417684505),(200,139104999669917),(203,89464348029149190027550728),(204,51177427936563469212387987541813526534),(206,89464348029139843910148101),(207,132506654933161),(209,140204712968222),(210,846776247426293908),(213,8523817025),(223,1117025212162187384),(224,161631296610310),(227,11342250036),(233,9076834010047607799942),(236,6004321182858316278045452074819590),(240,1427383817617119018492096135639429268136673286),(243,30528070462667263039447057),(245,8194885799887723269925692030418976),(247,1148554810352263394),(248,1783483730447679532),(250,1026924081684324520),(251,110512261292185),(252,864795044384989340),(253,316932297315451567319388684296),(254,12483674284),(256,1139532215585505332),(257,42374274434318288300243407659243585556),(265,564565947583156974830799167623),(269,89471357805394803795492870),(270,1427420573762736282631082563292849608996323334),(272,7464659628803211030386869069488136),(273,423374102657753113),(280,1720445434923434075),(285,14905446628855839596585),(286,12706380462081592866197533007998009894266031783698757549588505),(287,1144000075715223573),(288,869298093719552159),(290,1139536064882180124),(291,106115489931423),(295,139104932405312),(297,136900472274968),(298,9150454357554480742416),(299,132504104681649),(300,257522056241835275241744793620),(302,139104999710877),(303,49185655021042703056313826691548258340),(305,9335137996364538290321),(307,626472017708684324443113701564),(309,11400664334043095466032),(310,136899667460124),(327,414360306131959828),(331,68916741616796748334964884),(333,626472622171540072067350470776),(334,1556646),(338,138550612328478),(344,9076816013242291151026),(347,1108009767241474203),(348,132504104640672),(355,11363433064927097757716),(357,140200685936797),(359,1085495069048897705),(361,139100905914525),(363,106114617540777),(365,423352110344732680),(368,16711983273),(373,9335097462319832473769),(375,14610298723676822274079),(380,76473745654669071571763400),(381,12953575596),(382,106115691282591),(383,140200686117036),(388,106115489857681),(389,1148555360443310239),(390,12819202207),(391,1148557008570138844),(394,7221164273383223972913916424822805),(395,1148557009911931039),(396,56826192044940169124266052),(398,72241841099633027699638296),(400,136904701452441),(401,4787215711310146732925124356939784),(404,99136086640974748669255697),(405,136905372803172),(408,71335183677961894102401192),(414,218256145440774),(418,108311694327940),(419,109411205955716),(420,1148557008569901247),(421,124804368744580),(428,594282856124500891624589729940),(433,112163609419908),(434,42208120912556818514483215469777199236),(438,881506404003526203003097128980),(442,113263121064070),(443,1121522765616701574),(444,126457663250566),(449,1148557009710866622),(450,6003873049170144345216839091027974),(451,13614165544744260255752),(452,99135754491495030840434713),(460,1121531555199123480),(464,9335079441322038698152),(466,15053020595190753755202),(468,628950013739516831068491284633),(470,113809252466820),(472,140204712902849),(473,24483404498134713598263300),(474,136351589933176),(475,1032553218662287141958863921200),(479,11693429340264335627368301347037987105325506002950),(481,9408979020802506006697),(482,9335097462316812542088),(484,139101979844796),(489,140204712624285),(490,2878016373705731522564),(491,67798375982450341819159346552366448702),(493,17114833055),(494,76473450484245343721824413),(496,1139543212446818480),(501,918843738142531741),(513,71939277553794800009076881),(517,76473782548157217380049077),(522,74962293223237856001622136),(525,14631461010),(528,3394507171931082620936),(534,3468303155425175584776),(543,1139548160114786332),(559,9408956492909637107832),(574,70126147047257542822797476),(575,1144036914724708510),(577,16510263462),(579,9408924974859943256233),(590,27112800355),(592,15436906723),(597,267426484283635819374929559620),(599,1139529466739392672),(602,110512261300377),(609,8892393620047616409767),(610,9408961004756541432034),(614,76775977051003940255367326),(616,1035953266741813289),(632,69823915709454072105173141),(644,9408879935013365555335),(646,136905372278937),(653,1720445434923409502),(655,981897982156251301),(656,1062975421309026341),(657,5679671446245557931197953103544340),(658,34894779011850233023436937081189076322049174372380),(659,8191345271156719689873),(663,32946918338680239438708780),(672,26643038307),(673,1135039063399170220),(674,76171219038349435975893196),(678,1648379043718479918),(688,1080995317645164718),(689,1144046262788145326),(690,16711663797),(699,9408979023553701093566),(715,1144046262251233449),(717,140203706269907),(721,9335178533160573698252),(730,96718788507646094452588575),(736,136904701681880),(737,16913473705),(741,22817562677),(755,1085494517279432839),(765,125906229469332),(766,9408965512754080833670),(769,792355980648338233781534457888),(770,138553767559237),(776,2810165),(777,140204712763580),(778,1787965337157812228),(780,1823994134176776196),(781,3318039),(783,71637415128356456089854150),(784,135252078223508),(785,3547445),(789,3481873),(790,15827531612268540362771),(791,124825649438156246720233486),(792,128452426897000134244352014),(793,911162558709718157057434591273),(794,262470492037476332793191841836),(797,2629913),(799,3514649),(800,3547417),(803,3318043),(804,140204713017532),(805,3547421),(808,3318049),(815,3481897),(817,3547433),(818,1080989261941514281),(819,1819512527466643500),(821,32039965719552235623956508),(822,14499618272979467206722),(823,14942340130748496445506),(825,3416373),(826,160950945671151468505186172948),(829,51177427936563469212387987540404125700),(830,8560149533948669903012),(833,316932297315451567319388700692),(835,3547457),(836,127005539819679),(838,98964502642718),(839,1085488469965537433),(843,15503704245),(844,3481929),(845,3514697),(847,3318097),(848,15503704236),(849,1144046255405473857),(850,1032478868691151475262013620228),(852,756685010740740136),(854,1026900988382969956),(857,2793769),(858,3137857),(860,3514709),(862,135255970693295),(864,140204712542383),(866,3514711),(869,900800198816596040),(871,864771401797632064),(872,138548264091780),(873,1143994578694602878),(874,1080983771162443888),(875,126453636186244),(876,9076883578782177681577),(877,3416421),(878,3481957),(879,12101519019901194674201),(880,1117018059497611305),(881,571989053166296435671879008280),(885,138001327235220),(886,3481969),(887,139101174481056),(890,12101532526851450544135),(891,139101174309024),(892,881506399244266231986032812052),(893,107598382910851808959569961),(894,126034354072493372836585513),(895,1148557009375445173),(896,1026930674324283433),(897,1117012568181407864),(898,1044962122311188646),(900,1044962122311188649),(917,38688024583643434395533329),(921,74960817064825511073480744),(922,5132046386041928847735396098187420),(927,1842008533156159492),(933,1139516820744937641),(938,140202699489415),(943,14905541226988472623148),(948,1035937876733272169),(958,9298028300793945784350),(961,626470203840285489743847989396),(962,11363649242107861958661),(963,8412616116501197168692),(965,3837377681476855341064),(966,1535760461839237140),(967,9335178530949804883988),(968,136905775120448),(969,990910678767501457),(970,9150670550130689835160),(971,126455984930844),(975,17114218668),(980,139101174309023),(987,1085478024403820697),(992,139104060186781),(997,423355958836772884),(998,9408924974860010840240),(1009,1144039663100477509),(1011,8855464075059792781364),(1013,9372026978707803414633),(1014,1144046262788145329),(1016,9371972920119112179817),(1018,1116972980930379896),(1019,103065095554722293486919697),(1020,1080989268317249641),(1022,1144052852475240513),(1026,209542891183330601699414768575994742880940092198912004),(1033,1080934837189615646),(1039,76472970621166809058091156),(1045,1139514621720789020),(1047,9335079442971306139816),(1048,103374078517939334142959623),(1050,8892199942722309013664),(1057,9408956492908831801464),(1058,3023205),(1060,3383639),(1063,18858360854),(1064,14093889002893577035807),(1066,3383679),(1067,1062970470419120180),(1068,1067452075250319412),(1069,1144052859924390009),(1070,126454037995543),(1071,229252738228249),(1072,119305065267224),(1073,140204712886460),(1074,51683220701204),(1075,1116981226327506974),(1076,9335137994715271078064),(1077,1148557007965921461),(1078,51681744683028),(1080,626472621470442188529159315477),(1081,3416405),(1082,8596867351469420511256),(1083,106115355779241),(1084,1139516820744904864),(1085,1026940575633997924),(1086,1040442026653720711),(1087,16712007896),(1088,1139543212245614780),(1089,2040024),(1090,1148557009912316094),(1091,1085473625820594345),(1092,9408924974860010389679),(1093,1139548159443738805),(1094,1148557008368713906),(1095,1135039062794510441),(1096,139104999612573),(1097,1139531664621707438),(1098,1908857),(1099,105015844151461),(1100,1139543210634739869),(1103,306273915075067924),(1104,1139543211641315501),(1106,8855464059666629992472),(1107,1040442028197224580),(1108,139100368904340),(1109,12752117929),(1110,2596428234244067602451461721817108),(1111,17114800360),(1112,810736453880905780),(1113,139100838273117),(1114,9335137999664684245168),(1116,17114800281),(1117,8892402627796627202245),(1118,8892303531559777206425),(1119,9335137996364538290345),(1120,1139516820409262233),(1121,9335043399330678931616),(1122,3449175),(1123,1148557009711120606),(1124,1139536064883048548),(1125,1044961022799282245),(1126,139100905971886),(1127,9408979023553701380196),(1128,76473413554707504536199316),(1129,9335097462319832735940),(1130,9335097462319832735908),(1131,1126026915603955899),(1132,139100368904339),(1133,89464348029142593159110694),(1134,89464680070542517336350758),(1135,17114169513),(1136,139100368904325),(1137,9371702663459204046949),(1138,12544812900801583775764),(1139,316932297389292598356305248276),(1140,1085498367650955437),(1141,3837377684774920159252),(1142,1535745066797269000),(1143,186923755470921),(1144,98966515687445),(1145,99135643779503741924089881),(1146,1026930678283411508),(1147,1080990362527146085),(1148,12617949348),(1149,306258520033099784),(1150,1148555359906750654),(1151,1040433780048076967),(1152,1044961022798503973),(1153,136905708339401),(1154,106115489931424),(1155,1080949679992283157),(1156,103366241173637),(1157,99517749108884),(1158,1387137825643986969),(1159,3837251568591855321096),(1160,9335097462319832473764),(1161,14093889002891697963059),(1162,2793753),(1163,257506036793989633953746812936),(1164,4503209963429913108658319292170375),(1165,414348759582031892),(1166,98966516703367),(1167,1139548160517439645),(1168,11363649248705133256724),(1169,1148557009711120574),(1170,1040437078246555688),(1171,8191075032088595030158),(1172,16712007911),(1173,136904768807128),(1174,279796513545776008663348224020),(1175,89464347903039054343880729),(1176,89464679944432381115809817),(1178,9408979014204630933664),(1179,139100369068205),(1181,2508896821557544009736),(1182,16712081639),(1183,626472622171364408590058324088),(1184,1121523316177813670),(1185,12617949317),(1186,186923755315220),(1188,900799093062967305),(1189,9150589483137300160632),(1190,12953395357),(1191,1148555360443285663),(1193,135253286338695),(1194,1085488470368190623),(1195,8892123361184792559752),(1196,136905708331209),(1197,124524082295756912652320816),(1198,107901352276055761768742960),(1200,132504104468637),(1201,1139529466739499168),(1202,3984965149814424109076),(1203,12544812889798481444884),(1204,139654889455711),(1205,132504104698016),(1206,1108012514678292655),(1207,9335079428127093751968),(1208,111225898279992691584786471),(1209,1139548160853319868),(1210,1139520665343819806),(1211,62870636653088118829883528),(1212,1139516820744831124),(1213,27919114310),(1214,3394331527697123147793),(1217,1076466426565746848),(1218,1067474072463057056),(1219,1085498367650898096),(1220,1085498367449571504),(1221,99135754491495030840434705),(1222,1148538865151713440),(1223,1080989263015518249),(1224,135255433822343),(1225,1144034165945630846),(1226,1031423832416747653),(1227,16510263471),(1228,316951037510537185169835950112),(1229,626470506219363908129392132277),(1230,139105066721452),(1232,12752134319),(1233,17114243244),(1234,8855301943827497287845),(1235,1144049558168707220),(1237,17114341557),(1238,9335115471767049961629),(1239,140204712632501),(1240,127006345150630),(1241,564567155770944677131247132820),(1242,76473450416678153091457193),(1243,8855464055267173736489),(1246,139101174472878),(1247,2150158270166432550494117516427270),(1248,139101174472864),(1249,9076838540037124833391),(1250,2576145827662988785027860523958276),(1251,1135039056150732865),(1252,1080973869852729385),(1253,125355601207437),(1254,2040040),(1255,16711999689),(1256,9076843046387410583687),(1258,27984953364),(1259,1148557009710989502),(1260,9335079442970970595496),(1261,13577380161132121882672),(1262,314468810017930061361778638892),(1264,106115690905630),(1265,810734804546076693),(1266,10921089541962830520356),(1267,911162558709727164258098479149),(1268,139102986404027),(1269,119860794368133),(1270,981897982156210240),(1271,9335178533160036696237),(1273,12617949221),(1274,12617949332),(1276,9372085504066173853822),(1277,106115557138460),(1278,139101174407316),(1279,9408924972660920287408),(1280,9335097462319832539309),(1281,139101174407332),(1282,13134550210374026240036),(1284,1135012667871715449),(1285,9335043399330074755220),(1286,10330505466592283009044),(1287,8855193826645483528232),(1288,188022796836871),(1289,14094442973685693276254),(1290,1148557009375109293),(1291,16712122569),(1292,9076883579334148505775),(1294,106115489988767),(1296,135252883685548),(1297,9372026980363983503529),(1298,1148550411634352305),(1299,9335183041156771053688),(1300,1139543212245352635),(1301,1026924081281597608),(1302,8560194570494699405465),(1303,1135039051855175721),(1304,9335178533707510620334),(1305,15238087035572298956862),(1306,1139516820744962201),(1307,9408979020801700700329),(1308,16712130686),(1309,77078245493997728710770894),(1310,9335137999664684048585),(1311,1148557008502694056),(1312,1108012513872961695),(1313,140204444549336),(1314,8560262142083443261511),(1315,1144046262788169902),(1316,74961444515344891086233720),(1317,7674638256168252850309),(1318,1139541013222080686),(1319,140204713033900),(1320,1139548160853319900),(1321,2040009),(1322,2039961),(1323,139104395731104),(1324,8855464068462723014696),(1325,1062977070912282788),(1326,136905708413157),(1327,1148550411634647238),(1328,1121523316177813639),(1329,136905708331237),(1330,16711999717),(1331,85839452097665674579779604),(1332,869299744060907697),(1333,1085497268139270320),(1334,8560320698774136848516),(1336,337596998525094192931814235768228217520248),(1337,306277763567206420),(1338,345767763420896643920314722370862332510367),(1339,1085489570752233617),(1340,74357719601440902302261449),(1341,9408884439714182586569),(1342,9408924972660920205478),(1344,1148555360108077278),(1345,188025011748895),(1346,887308094182588581),(1347,8191327260058758414495),(1348,1387144422915194909),(1349,11363487112520941248532),(1350,9408830375624443101208),(1351,1148557008569901229),(1352,4259616578594857141785841593246817369824018476),(1353,4501446939737518915604),(1354,8523817073),(1355,16712007833),(1356,1148538865755349149),(1357,71335183677961894706446504),(1358,1139536058506838046),(1359,1139543210366050457),(1360,1148557009375502556),(1361,127008962560169),(1362,9408924974860010840272),(1363,981897982155882520),(1364,9335137996365947805872),(1365,1044962122512498852),(1366,8117540284314816872607),(1367,1080990362527146057),(1369,9335097462319832506541),(1370,911162558709727164256689332265),(1371,1535741218305245192),(1372,1062977070777794597),(1374,1139548159443722414),(1375,8892375597402300121224),(1377,1044962118485704840),(1378,17114325164),(1379,5132058764837858602562052557086868),(1380,121502343282708),(1381,423355959239450644),(1382,423374101181308948),(1383,1031423832416788613),(1384,16712122521),(1385,1139514621721649311),(1386,1148557009174192318),(1387,1148557009375518910),(1388,75564874335441879278198931),(1389,8560329680133324923046),(1390,74961001793487122862399608),(1391,1148555359436914878),(1392,1031430430090764457),(1393,761196308224704647),(1394,1135012667871666289),(1395,262470492037462823644113813510),(1396,22952861790),(1397,1139532215181967388),(1398,130857387729065),(1399,113263121064073),(1400,102762605782353958121209876),(1401,8412584580308085276724),(1402,16711999704),(1403,841829452516177347846678298628),(1404,1022566885084501421809234657284),(1405,22953058326),(1406,89466672372950071207338009),(1407,139103052849180),(1408,32039854962522750940889106),(1410,1148557008704356527),(1411,76473302878739515617616004),(1412,9408979010358219489392),(1413,126458468614348),(1414,9335079428127093751961),(1415,70126110063690805182537894),(1416,1085478024269602969),(1418,121509458256004),(1419,981897982156013608),(1420,132503634845865),(1422,1148557006153785497),(1423,1040457421158686884),(1424,14905446628856040955950),(1426,76473302878760408888573976),(1427,188021387550727),(1428,1080962876816883733),(1429,98966516727829),(1430,1026919681288339477),(1431,140204712509597),(1432,72542190509187029289631765),(1433,140199007158302),(1434,125906699329705),(1435,1139531664957284521),(1436,139101174309021),(1437,139101174309017),(1438,140200686092457),(1439,2576128482901765028581510140182532),(1440,103366241132713),(1441,1139540462862180517),(1442,1085498365570318505),(1443,262471398547351086679644676114),(1445,15503630505),(1448,127006345150633),(1449,1139531664957284500),(1450,75564874335436931207626906),(1451,8449514115399096279176),(1452,15503630511),(1453,1026920230775717916),(1455,1004414879170551860),(1456,139104395731097),(1458,1139516820744904857),(1459,911162559226249511320072618031),(1460,32039965719552235154194460),(1463,127007083274372),(1464,130304611565733),(1465,891818290677940288),(1467,136901278638132),(1468,136901278531605),(1469,76472712362189545466503193),(1470,1139532766012235933),(1471,139654688317588),(1472,846776247694762153),(1473,16711999657),(1474,16711991320),(1476,626472620252903030419339026455),(1478,74962293052073579082129528),(1479,911162559226249511320072757295),(1480,1062975419631083653),(1481,2576128491667399603041000524759046),(1482,1112516666678870180),(1484,1107994921686679684),(1485,16040452262),(1486,316946804904978865372761587729),(1489,8892375604549595300013),(1491,9372063014108804751480),(1492,9372063014106925703288),(1494,109414628179988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x252202bc42900ad 0xb7435043438312 0xd4e181817b066a 0x9660cd835104b1) (w 0x3b41a987730eea 0x20c410d439f8196 0x7040b1892c8747 0xdf4110871f136e)) (q (w 0x1ffc297818906d6 0x19541d1819b102a 0xef45b4866d058e 0x172c21284230862) (w 0x21cc424865f0dda 0x18f423584670ce6 0x40416d86390c6e 0x8860658343073e))) (q (q (w 0xd4438c87f70849 0x1eac3d087a30312 0x13e427684f30442 0xb6a110c0cb0b7a) (w 0x1bba1cfc0ed08de 0x1ddc1d1c30302f6 0xe8e1d187728757 0x285c1a1839f0755)) (q (w 0x8843d282210196 0x25e446888f08443 0x20bc47843438176 0x24f41a1848b0306) (w 0x16fa1a1ca630b7e 0x1a6419443bd8742 0x624212871b0d6e 0xe843dc88f50f86)))) (q (q (q (w 0x16f41a1893d09da 0x28821a1c5bf0866 0x280c09d83cd8362 0x3dc1a187bd04ea) (w 0x280c1e683a08277 0x4ec2df879904ea 0x4ee07e824f0442 0x3b4237815b0f95)) (q (w 0x4ee2d5813a8443 0x1be21e6c2210ed5 0x1aec35b86230dba 0xb1e163819887a3) (w 0x206c12c8a171019 0xec4242814c87b3 0xf641d8c5bf029b 0x13b441343d98196))) (q (q (w 0xf641d883ef8b7a 0x1f221d8c13b01fa 0x15dc28a43bd877a 0x16f41de83050686) (w 0xfba1a1c5bf0866 0x93c2df8343029a 0x28e41d8813b01fa 0x9bc360414d8276)) (q (w 0x218c15e89bd0516 0x21cc3398423089e 0x3140ad80ff0c72 0x1dac076825d0e9a) (w 0x56e2e685a70616 0x16fc24589350741 0x169c0ad879910d6 0x93c09d814d0f62))))) (q (q (q (q (w 0x1b6c1b6413b81fa 0x1b1c35f85e30c46 0x536432842f089e 0xa420adc53b0bb5) (w 0xaf4363825d8c46 0x5360cd814d085e 0x1f4a185c5cf13d9 0x9643e7834392b2)) (q (w 0x93c07e80cb0f36 0x10cc3e7436d8276 0xec628289028743 0xdb43e88a630fa5) (w 0x1bac448436d8276 0x3143a8882b0176 0x4ec1b687b301fa 0x239402f8ab6877b))) (q (q (w 0x1f4a1a1c3430f9e 0x3f41de834314ca 0xd0e09d824f0f36 0x198c0ed805f0741) (w 0x178c22784230d76 0x233447c81930422 0x265c18680bb037a 0x159431085bf0546)) (q (w 0xd0c076876f04ea 0x1ecc127879b01fa 0x4ec3c8813b06da 0x4ee1a8896481fb) (w 0x13b440e41db9022 0x200c09dc13b1022 0x14642df85bd0866 0x2b4439e80cb0a3a)))) (q (q (q (w 0x31457f8b52849f 0x10cc401813b0176 0x147428c85bd0b7e 0x1efa09dcad10e7a) (w 0x3f43ea813b049e 0x9060bd82408277 0x3f409d85a91039 0x4ee2a880e881fb)) (q (w 0x7f2127c53905fd 0x129c212411f823e 0xdb626a89cc8687 0x15442c240fd81fa) (w 0xef62a8857e8743 0x218c1e584450e05 0xe0c2ae89bd0c92 0x2a3c17f89d715aa))) (q (q (w 0xd8c16e83c887b3 0x12dc25c802b150a 0xfbe24f853109d6 0x43220ec1d10fe9) (w 0x108c35d866313ca 0x178c3b1844f019e 0xcec17d820b0f82 0x1c8c126819b066a)) (q (w 0x61c52b88370312 0x61c43089c10b72 0x95a086c5b90e86 0xcd43c1813f0566) (w 0x1d8c16f88c108c2 0x43412c80bb019e 0x128c0c3896f0f8a 0x16e402087ad0e86)))))) (q (q (q (q (q (w 0x16b41ec410d81fa 0xcec55982fa849b 0x260c0c542b3866a 0xacc16e89bd05f6) (w 0x202427783d9893e 0xc8a20fc743030e 0x224c29e8207089e 0xcd419d822705f6)) (q (w 0x1c8c02e83f91382 0xa041f788370312 0x1043d68817093e 0xc8e1bd81870b72) (w 0xb6451a8a690669 0x61c20f83230f8a 0x208c3a1810d102e 0x3a2086c0fd0b72))) (q (q (w 0x2c1c25d4323844a 0x2d843a14427896e 0x1eb420f86e08873 0x61c21c88370dee) (w 0x3f44118743021a 0x2b5c1278580883f 0x10e2127ca250a9e 0x1bdc3d6443981fa)) (q (w 0x61c21c883709ce 0x43420f80fd0e86 0xd7c0da84ba883f 0x11561e483628873) (w 0x266c41b4459836a 0x135427084e7102e 0x154428f447b86f6 0x9844b985810b9e)))) (q (q (q (w 0x12dc1ad8a8505ba 0x1d0424f85310972 0x1cb426f84e50e72 0x26f4023448589aa) (w 0x9945358b450aa6 0xbec1288332894b 0x13de2f284a99446 0x13ee17d827d1361)) (q (w 0xb3443b88ff0dc6 0x1ce424f82eb09ee 0x1354252874109ae 0xa0439d8737090a) (w 0x1922242c10d083e 0x2a344de8445164a 0x275c56a83830aba 0x135c39c8a8f05fe))) (q (q (w 0x1d1c2d6824f0e82 0x43426a873b090a 0x11843a64485883e 0x161a252c24509be) (w 0x95c1ad851f0802 0x13de25c84b70b9e 0x140e3d083ef0e01 0x26f43ac85531169)) (q (w 0xb7c26a874d09be 0x144e26a89868a23 0x12122b2c1870675 0x154c289456b96c2) (w 0x263c52c451384ae 0x15de4e487a08ae7 0x13541ecc18707b1 0x15ac2b984850b1f))))) (q (q (q (q (w 0x1d822b5c10d083e 0x15922cac74d09ca 0x14c40dd45dd84ca 0x154c0f180210b02) (w 0xb7416689bd11fe 0x17c614082650bba 0x15ac2ffc1871209 0x21dc0f4460f890a)) (q (w 0x1e41ec87f88c2f 0xb7416688ff0c2e 0x13542b585f10c1e 0xf66242841f021a) (w 0x25cc514859909ed 0x95c53544f78a62 0x208429884f7059a 0x13543d284d109ca))) (q (q (w 0xf644008b3b0ad7 0xf66242841f021a 0x93c242c8e31035 0x17c626a850309ee) (w 0x183e3d884e51075 0x3c0048345084d 0x275c1c18445001a 0x218c32483cb0692)) (q (w 0x15cc24f860f0b5a 0x206a1e5c4d50be2 0x154c26f85810a62 0x95c12789bd0f62) (w 0x2b522f8c2cd09aa 0xd244de861d8aba 0xf2c2f885730c1e 0x17c658e883a8797)))) (q (q (q (w 0x2222310c55d0995 0x25cc16689bd04ae 0x134427288210a62 0x1ce2312c5cd09aa) (w 0x1cdc39684f709be 0x137c3cc462789aa 0x190e58686298f76 0x12e425b84590f71)) (q (w 0x190c24f853109ee 0x107c08684d50c4e 0x13943a0462787b2 0x13943cc46438e5a) (w 0x163c2b946458f86 0x107c08686270c86 0x95c2a985808b1f 0x19144de86278a62))) (q (q (w 0x163c16682d90c52 0xf6420f810d09aa 0x1cbc458833a8b1f 0x115c445433b84ca) (w 0x154c0fe8aa70ba2 0xf845a288bf0aa2 0x28d413287370822 0xf6408684d50676)) (q (w 0x241219dc58f04ca 0x78a321c72f1162 0x6b4175887711fe 0x2292322c49f15c2) (w 0x1354321864516ca 0x163c1ec841f0676 0x1e430b433b821a 0xb6447f872f0f72))))))) (q (q (q (q (q (q (w 0x163c19d82dd059a 0xcee1ec810d09aa 0x134427284f71041 0x2d943d2458f89aa) (w 0x20043de82d90b1e 0x107c086833b0e76 0x137c40d433b87b2 0x93c40687b109ee)) (q (w 0x18943d243d989aa 0xb6422c4625904e 0x14c41f784b9096e 0x1da43d587a3093e) (w 0x115425b43ef89aa 0x127c0838531035e 0x11542b2873888ab 0x12a222cc4d504ca))) (q (q (w 0x11643fc849f05d6 0x1fc222cc5e509aa 0x12a626a824f08aa 0x116425485f10e81) (w 0x2abc2ee873a88b3 0x138c26e83ef08b2 0x1a8222cc37b09d2 0x177616e856585f6)) (q (w 0x14c42c0822f1735 0x2abc4078265137a 0x13741f784590bba 0xcec1bd84e909c6) (w 0x43620f810d09aa 0xcee3d284e51041 0x107e1af81af163d 0x20a222cc8ff0c2d)))) (q (q (q (w 0x137c272881109ee 0x17fc3d345f189aa 0x20b42dc873d0be2 0x17c6086880301fa) (w 0x20a412b85531311 0x1e9c26f84e51022 0x116603c84588bff 0x139440886271051)) (q (w 0x26f422c87a709be 0x200c2f882dd059a 0x16e426a881d0e7a 0x116607e810d105a) (w 0x20a440885dd08a9 0x13a427184dd0f4e 0x16e426a845906f6 0x3f4086882d103a))) (q (q (w 0x1eac27b87a2821b 0x13dc3ba44598f42 0x2aa43d145dd8ee6 0x88443345f18f42) (w 0x245a313c1830ec6 0x1be2321c05902c6 0x21cc36d84231166 0x8a40c5464d8ce6)) (q (w 0x189e06586268c9f 0x1c8c3bd8059073d 0x189c19a83090606 0x13d412743098196) (w 0x236c0de829c8ca7 0x197418283330472 0x20dc37080cb0c9a 0x20fc12688170ca6))))) (q (q (q (q (w 0x208c404810d0612 0x11c2cb429d81fa 0x3b42378ac90bc6 0x3f42f286f710ce) (w 0x20fa182c10d0196 0xa743d68305167a 0xa7607e88231012 0x2b2182c46f10cd)) (q (w 0x104c22b845d1492 0x11402c87230186 0x2ec4fe40c381ee 0x1a5c181877a8613) (w 0x564227891b01da 0x43407e896f13b2 0x127c50085648ca7 0x194e32984ef0cab))) (q (q (w 0x219450e80ed0ef5 0x27640dc844f126e 0xc2432941b99406 0xa743e288231012) (w 0x26c2329c1d501fa 0x9d40e4874b05f6 0x1f1432987ad0caf 0xa7607e8823053a)) (q (w 0x19cc145826f0d11 0x1640b181050c72 0x1dec17e833904aa 0xaf441186270442) (w 0x23c44de82cd05ba 0xb643e282df0ec6 0x95608680fd053a 0x26f416e82ff0c39)))) (q (q (q (w 0x8427d873285ff 0x13f447f88770c2e 0xbfc41f82550f5a 0x202414e82dd059a) (w 0x47a010c0fd1046 0x47e2d882a7039e 0xbea12ac50109ed 0x1044434429d8e96)) (q (w 0x172c1398af68673 0x75c3118873121a 0x1b1c35f80550096 0x16e426f842f05b6) (w 0x245457b40558196 0x1ab40b18013020a 0x1ec08f81d10eb2 0x174413d82bb024a))) (q (q (w 0x1c7c12b826100b2 0x5ec1818177066e 0x13220ebc2550bba 0x1b541b78477015e) (w 0xc0c461845d08ae 0x20543bc849f02f6 0x13542c785b103ae 0x2722057c4e509be)) (q (w 0x75e0ea88010a06 0x13de1a0833f10d9 0x3ac07681d7015e 0xa04065805501de) (w 0x95431444fb8b72 0x13940ea87b90f86 0x282c0c189b289fb 0x75425287590a07)))))) (q (q (q (q (q (w 0xc2427e45cb89be 0x2bca30ec5b909f6 0x56444585990566 0x135443287cb089e) (w 0x13ec27e84e509be 0x2bc1d144fb8b72 0x13ec07780eb01da 0xe8e30e85b909ee)) (q (w 0x172c3ab82550b29 0x32c27e81d50112 0x16e407b80bb018a 0x25f4252408988ca) (w 0x5dc3ca871f089e 0x3dc12a85dd02f6 0x22423284fb89aa 0x75c2c783cb08de))) (q (q (w 0x16e426f83a303aa 0x127c0bd82b28b2b 0x2ba159c8150ef2 0x16543f280ef01d6) (w 0xf2c23782b304aa 0x135414081d70b1e 0x16e427284df03aa 0x13ea159c3a30112)) (q (w 0x11bc044846503aa 0x13ee2dc84df0746 0x127c26a8a010481 0x137c272858f102a) (w 0xacc27e84fb0ef2 0x16e427283a308de 0x5ec17e88348483 0x1dcc24f8a011452)))) (q (q (q (w 0x135440087011392 0x2bc1a9877089f7 0x163c12080ef01d6 0xe8c044846f09f6) (w 0x2262dc82b309fa 0x20542d6834913ad 0x22431283d91076 0x137c0ea83a308ca)) (q (w 0x1442044c5b909ca 0xb343b0875b04ae 0x2aac40a40af85be 0xd3400981b70a26) (w 0x19e435c842515ee 0x17fc07780eb058e 0x75426a80550ad6 0x8640eb84e509be))) (q (q (w 0x1f0a02ac5b909ee 0x139402a87bd0a26 0x189202ac5b903ae 0xe3c26741b78796) (w 0x16c40e784950926 0x127c0bd83310bb2 0x15ac28988150ef2 0x26f416682dd09aa)) (q (w 0xb7c16c88f10442 0x15423285b9015e 0x75c47880af036e 0xb3416f82d9137a) (w 0x139404482bd05ba 0x1562dc81d509be 0x2c5c2e884490575 0xcdc1b7826f04ae))))) (q (q (q (q (w 0x129c17d8397121a 0x109429c8537069a 0x188c43985e30f2a 0x1afc2278159008a) (w 0x21943e582db0d8e 0x32c26a80f7085e 0x2262dc87a50822 0x2c5c35883cf15f1)) (q (w 0x2be227845d0846 0x178c4aa8537162d 0x7443548013015e 0xaec092812700f6) (w 0x95c13085d104f6 0x1dac0bd8303066e 0x22407780eb01da 0x13543d084590f4a))) (q (q (w 0x32c27b80550b72 0x2be0238a6a8113 0x4962dc826509aa 0x135409282cf1001) (w 0x3436541258b72 0x222093c00f0012 0x8843bc4089824a 0x49659c87a90ec2)) (q (w 0x15406580890f56 0x1f0c13280ae8113 0x135404487990f72 0x140a044c0550b72) (w 0x2ec062874d094a 0x5ec1e684a4815f 0x95405782b9105e 0x15404485b90f42)))) (q (q (q (w 0x90614e833283af 0x2240eb82b384ca 0x21942278b3683af 0x1de43b080ed018a) (w 0x1eac43c82470306 0x22602a808903ae 0x13543d186550675 0x91e32b880e83af)) (q (w 0x1892044ca950111 0x93c3e442b987b2 0x2b2c4f0424f8f7a 0x32c37b833302b2) (w 0x9942dc84d5049e 0x206c12a880c849f 0x994120824e84ab 0x20ea120c5b90572))) (q (q (w 0x9043d5824f967a 0x20342cb88268483 0x9042b381b7167a 0x191441343538b72) (w 0xe3e59e84d50fd6 0x135c2b3835303ae 0x15404485b90482 0x75e07b88708113)) (q (w 0x17ac2f4863113b9 0x23409a820500fe 0x44409985b7037a 0xaec32580e907e2) (w 0x1aec35b836f0aa2 0x2c5c15485d104f6 0x8e412b842302c6 0x113c22e84a508ae)))))))) (q (q (q (q (q (q (q (w 0xc0c24a8719066e 0x1dac208817b02ee 0x1e9c3d0879d0f4a 0x11bc23285b909aa) (w 0x178c246858680ff 0x1fc132804712d6 0x1542dc84d50946 0x446044846503ae)) (q (w 0x1604050845510f5 0x22fc29c84050822 0xcdc22b82fd060e 0x9941f0817b0f2a) (w 0x1fa050c4590bba 0x44415985b9015e 0x135407b80a10946 0x179423280550b72))) (q (q (w 0x1de203fc08908de 0x15403f87ab0f52 0x1dd203fc08908de 0x2a5403f40a18f52) (w 0x1fc0db85b880ff 0x2be07e810d0042 0x2cf40238a6b1019 0x135426b824f04ca)) (q (w 0x434010807f0b72 0x288a023c0af01fa 0x1fac413833304a2 0x20ea088c887167a) (w 0x206a099cb3d04aa 0x2cf418088271446 0x11c09985670222 0x434010807f0b72)))) (q (q (q (w 0x15ca023c0af01fa 0x442057c4a30572 0x2be2dc80af053a 0x159c1a48adf0675) (w 0x1ec422c87a30b9a 0x28dc12a411189aa 0x16e40578111071e 0x22403f804708ca)) (q (w 0x3f4086802100aa 0x15cc28987a4808f 0x2c3a03fc4a30f42 0x128c03f88770386) (w 0x17c203fc5b909aa 0x2a543d5408984ae 0xb5c2dc84d50112 0xb3416e89bd00fe))) (q (q (w 0x203202ac05505b2 0xb5c0db407f8672 0xb6416e85b9137a 0x434010804700aa) (w 0x138412c402181fa 0x15623b8a86808f 0x226257813d1185 0x108c1a78441137d)) (q (w 0x1ae453981370856 0x19c433c826f1092 0x8640e782c7054e 0xaf416f89bd0ec6) (w 0x208c2d887f3105a 0x2bc02a8088815f 0x10ec16d80ef01d6 0x1dec181862706f6))))) (q (q (q (q (w 0x1f14065805f073e 0x8407e810d01ee 0x117402a87028113 0x10ec232849308ae) (w 0xe7c3bd80f706f6 0xe7c3bd83030112 0x32c010805f0c4e 0x15608680fd0f8a)) (q (w 0x136441b82cf1045 0x20b402084d506f6 0x1c8c00b803e8113 0x6240ac88670ec6) (w 0x1eb404486f7129a 0x3f43f987c500aa 0x26f200bc021021a 0x99422a85810aa6))) (q (q (w 0x1e1c3e187bd10b2 0xb3c1d5403f89aa 0x1bdc0ac87cb01da 0xb5a02ac5b909aa) (w 0x1fe424f8a2305d6 0xfbc2f28055155e 0x138c26e84d509d2 0x220202ac37b0b72)) (q (w 0x2262988587091a 0x26f42a9817b0eed 0x1bdc29885810112 0x11bc09282650142) (w 0xfbc01f80cb00aa 0x13a427184dd09aa 0xdec08680170b72 0x11ec41140178042)))) (q (q (q (w 0x8e40ac8916807f 0x6c417d8333066a 0x280c0c9805f05b2 0x25bc18281b880ab) (w 0x9d4184890900aa 0x8408681d5007e 0xfe07e801705b2 0x208a02ac1ad08f9)) (q (w 0x5c01f87ad0cae 0x154123403f81fa 0x13a416c837b07de 0x16e426a84dd09c6) (w 0x5e0108017007e 0x11c40b824d1045 0x208a01fc7c50196 0xfc3d68b3d05fe))) (q (q (w 0x43407e883f1356 0x209a01fc0170042 0xfbc12784a9167a 0x138c274801709ba) (w 0xfc2dc802106f6 0xb7416b89bc802f 0x13a426e83ef002e 0x16e4010837b09c6)) (q (w 0x15444f64017807e 0xf244b985810b9e 0xcc425b820d040e 0x1f4c298849f0972) (w 0x137c27287d10fb2 0xc2a010c4d503aa 0x4ea01fc5df0a6e 0x11744f6405586de)))))) (q (q (q (q (q (w 0xfc2f1408988ae 0x1f4c49280550112 0x1f6c2dc802109aa 0xfe00b87cf01fa) (w 0xd1c119827d054d 0x288c20f85b106e2 0x1f4c4928aa315da 0xfc3ec84d70fa2)) (q (w 0x16e4010879b0f9e 0x179400b80fd0fb6 0x1f4422a87d2807f 0xdec27184dd0fb2) (w 0x843cd84d5007e 0x5c07e87db0b72 0xab415589b0807f 0x1e449281e91632))) (q (q (w 0x843cd84d50e62 0x135c3ec87cf007e 0x3f43ed85b90fa6 0x129c14840a1802e) (w 0x1afc31189d5015f 0x1ec3b7410d8d8e 0x11344f6411181da 0x7f42ed82af0a6e)) (q (w 0x1c2436c85990b3e 0x10c4217836708ca 0x22445f810d0222 0x24942d880550822) (w 0x1f643e980a10196 0x1e6c3d984d509ae 0x3f43ed85b90042 0x5c3e7803f057a)))) (q (q (q (w 0x1f4c4538b72807f 0x1f442b385311722 0x16e4010879b007e 0x5c3e780fd0fb6) (w 0xfc2cb87d2807f 0x1f6c2dc80210f36 0x5c3e785e501fa 0xf1c1ee8734807f)) (q (w 0x12dc0d783630782 0x1f4c298849f020e 0x138c26e87d90fa2 0x843cd84d506f6) (w 0x293c29c848680ab 0x1e6c3e980a18a9e 0x15401f87df0042 0x5c07e87db0b72))) (q (q (w 0x7f447f86208223 0xd6c46941258b5a 0x169420c89ed0267 0xbac53d812504fe) (w 0x16b424f841f0d9e 0x135c3e887d30a12 0x1f7c2e681110fb2 0x1e6c02a87cf007e)) (q (w 0x1f6c2dc84d50042 0xe82010c0fd002e 0x16c4151403f8802 0x137c3e9892504ea) (w 0x3f43ed85b90042 0x10042bf4055802e 0x173c0fe89ed0aa6 0x44629889731452))))) (q (q (q (q (w 0x15fc2c0838b0645 0xd6c08888cd0aa6 0x1f4c24f8a01096e 0x14c426a84e90f9e) (w 0x12e424f87d28223 0x14c4088879b035a 0x16e426a80550fa2 0x8407e80170fb6)) (q (w 0x23fc2af84ca80ab 0x173c2e889ed03fa 0x29ec04441118b22 0x177c2db86070fbe) (w 0x6b446a89110222 0x2a543ef4089893e 0x244404482d1024a 0x1f3c3e981ad093e))) (q (q (w 0x135c271879b0fa2 0x8402a87d909ca 0x5c3ed85b909aa 0xd9c30f401781fa) (w 0x8e435f85870856 0x33c16186750c9a 0x1d8c237815d05ee 0x66c54f84110ef6)) (q (w 0x24ac3e2874301e6 0x293a010c01710c2 0x1d1c324854f0a72 0x28f422f40558642) (w 0x2a042a785df088a 0x15602a883f0b9a 0x187c2c340218042 0x19d4215823906ce)))) (q (q (q (w 0xbdc06782c3021a 0x1dec3b1846f02ba 0x21840798411153e 0x273c3e287430336) (w 0x8602a8021002e 0x14e402ac30d0d41 0x117422b84148113 0x104404485e30afe)) (q (w 0x1f14065812f0ef6 0x264a044c017139e 0x47a07ec54f0aa2 0x153c5274111861a) (w 0x3b40af891a823f 0x14c2ef877b089e 0x1f1441f80cb0b9a 0x5c0108089139e))) (q (q (w 0x108c161878c8043 0x7f2044c44f15d6 0x174450c85e30a72 0x4ee2ef81358b32) (w 0x1ee400b80cb0112 0x16a4495819b10c2 0x8601088090f72 0x4f627984f51011)) (q (w 0x840b1c9cf102d 0xdc0c74021827a 0x20fc402842b08ca 0xd5c1aa844f00a6) (w 0x1094211877b069a 0x212431f86b90296 0x32c14886710cf2 0x1fcc416813d01ee))))))) (q (q (q (q (q (q (w 0x160201bc19b002e 0x293c029c5390412 0x1d44ab41778a9e 0x92401f87230146) (w 0x33c0ae86750472 0x1dec3b181f905ee 0xc6c0798a9f0bce 0x1d0c3e282bd027a)) (q (w 0x66c01b8177107e 0x4f400b89cf0f8a 0x860108163057a 0xde16981cf00f5) (w 0x4f401089291011 0x28e2a88a788043 0x200209ec18d03f9 0x10cc40641638a16))) (q (q (w 0x5ee219880082ef 0x840b185ab0b76 0xb9c2ab8a4e82c7 0xbb433a418985a6) (w 0x63e35a8912831b 0x32c0a5864d0c71 0x58c41141b7802e 0x2a6c4b940218042)) (q (w 0x13fc29885910b26 0x6e6010816394ba 0x75e19882070971 0x82417482ab0541) (w 0x1684528897308c2 0xce40eb85930b32 0xc6c40485010a62 0x8601081b9002e)))) (q (q (q (w 0x6e62e7845b0bc1 0x1e84285843310fd 0x12aa010c0210f5a 0x29f41f9852906ce) (w 0x89c11585850b02 0x126c02982ab03fa 0x13cc0f7854f15ae 0x1d1c1e98b2a80a7)) (q (w 0x206a0f7c0cb14aa 0x16ac0f78047119e 0x7f450c873a83df 0x178c2cc85d10a72) (w 0x295459584610322 0x13cc5c242058b56 0x9640658205044f 0x28640fe420589c2))) (q (q (w 0x23b2115c5990ba2 0x914211823982ca 0x203a120c017089e 0x7341bb42458456) (w 0x15f4247823709e6 0x156404f83f1048a 0x7f4186840508ee 0x174429c853710f6)) (q (w 0x9042ef85e30b9e 0x2cb4097805f0eea 0x7bc1028a550e72 0x2caa0f7c5ab002e) (w 0x81652a87470312 0xdc1b38a830e51 0xb4c0e7855301d2 0x29545958b8505ce))))) (q (q (q (q (w 0x32c35f8227040a 0x138412c83510dfa 0x8641694205857a 0x2a2c0b281990eb2) (w 0x19043118035020a 0x204415e86bb10e6 0xb9c01b42278fca 0x10ac0778b92806f)) (q (w 0x9cc11bcb010862 0x18dc33988490516 0x59422881050c72 0x1d6401b880e8483) (w 0x108c21282410656 0x4bc02f8775044e 0x295440d8739165a 0x81440887e5119e))) (q (q (w 0x5c2d581ef057a 0x290c495882683df 0x7be0f78020840b 0x8043de805310c5) (w 0x1d3a029c7c90126 0x2dec082422782ca 0x1aec1b3864104ce 0x23d400b8967121e)) (q (w 0x642122c4f306f6 0x9144788461026a 0x295439785ab09e6 0x17c3dd84e10f7a) (w 0x41209aca550e5e 0x1db43208037044e 0x5c4b3839f0d76 0x57c1b3842c844f)))) (q (q (q (w 0x1db4074846f01da 0xb4c01b81cf0aa6 0x5c279822711e2 0x4d43de8a550e5e) (w 0x2954397805f00a6 0x13841bd88f50b56 0x58c01081ef0f76 0xc3404d815480a7)) (q (w 0x15440f388e90e32 0x122c2408b170e9a 0x117422b84610912 0xc9410f85f8826b) (w 0x5e453b875f08ca 0x68438c86190cf6 0x79c0b2858b04e6 0xaf43a68a730522))) (q (q (w 0x1e9c09a813b006e 0x1ac442a86870f3a 0xd43b586231242 0x19040a58b330f62) (w 0x109443980170d76 0x13cc49583510196 0x16ac52a872d0f4a 0x58c3d141358f32)) (q (w 0x14e0108053026a 0x1afc074846f15d1 0x73c2a9883f0ef6 0xb4c0c480370dfa) (w 0x16c4230813b057a 0xf9c0e784d2806f 0x174424a870303fa 0x15ec2ba85990b9e)))))) (q (q (q (q (q (w 0x22642f185df0a72 0x153209ac5b108c2 0x11942fc842b06d2 0x8ec53b875f0b92) (w 0x17446d87230486 0x1b9432c821b0382 0x1c2c37a80010c32 0x20fc32e86950d7e)) (q (w 0xb4c0c486fd0432 0x1fcc4168567057a 0x3441a8819b09c2 0x1d8c0bf84610182) (w 0x11c0658743019e 0x138401b8135002e 0x33c3b1817f06a2 0x208c02380cb0e86))) (q (q (w 0x1762758822806f 0x188c14881930972 0x33c16184230d76 0x166422784610ec6) (w 0x14c400b89731102 0x66209ac037102e 0x17419841639516 0x11841738a510b32)) (q (w 0x4d401b88170a62 0x8402987c50f5a 0x6262758a5a80bb 0x1e3c0c981a19046) (w 0xdc40b85310bae 0x8340d041e7826a 0x79c52885d105d2 0x205c29880170636)))) (q (q (q (w 0x1d8c0678135006e 0x14c3d6805d0f8a 0xc843a340218042 0xc843654037901a) (w 0x24007800d154e 0x12b426d882080a7 0x163441386490a52 0x1adc36e819b051e)) (q (w 0x1574169405d8846 0xa440cd881b149e 0x97209ac2bd05ce 0x108c02e86bb057a) (w 0x1574527405d8336 0x192429483d08343 0xb0c3b0876709b6 0x188c0cd8291057a))) (q (q (w 0xb9c0d041e78d76 0x25644068863165e 0x209c0f7c4610b52 0x1ddc0bf885c8437) (w 0x11e44248963085e 0x19c4400817b08ca 0xaf41d382911476 0x86c2e688630b46)) (q (w 0x86e0cd81ef08c2 0x5fc2328acd0e71 0x1dd41d389631476 0x10cc2e68a990b46) (w 0x7bc10d87ff1036 0xff20f7c461002e 0x1642a486590d3e 0x15b40e084230772))))) (q (q (q (q (w 0x2d9c31988dd03be 0x1974374803507a2 0x92c2f1864d0a52 0x66c00b860b09b6) (w 0x3ec01d814c8437 0x1bb435c81df0846 0xa4433b86790cbe 0x92c10d82bd115a)) (q (w 0x66c00b860b09b6 0x53652a873681f7 0x1f8440387ff01f6 0x4b42d489591006) (w 0x3ea10dc1ef08c2 0x2c2a07dc81d0fd2 0xea44b1801f0b9e 0x3ec10fc73b02fe))) (q (q (w 0x4b4410880102f6 0x3ee0f785e508c2 0x22c4b1847310f5 0x1ce2045c17116fa) (w 0x1dd4097822794aa 0x3ec3ff84330116 0x5c01081ef0436 0x15bc31683b28117)) (q (w 0x1dcc019858d0856 0x77c25684650a8e 0x2214491894f11ba 0x212432f86dd0dda) (w 0x19c433b8679157a 0xa441ab81f90a52 0x22421285df0bb6 0x66c0f385cd0586)))) (q (q (q (w 0x20343ab824b09b6 0x25643f088070ffe 0x3ee00b831b0b52 0xbb41d385611245) (w 0x218c33a85a303f2 0x209c16181650b9a 0x66c18d8a390eb6 0x17422788210496)) (q (w 0x1d1a02ec0fb002e 0x1745c241e794aa 0x17607d880f01f6 0x1264207847300a5) (w 0x1dcc38e801f0926 0x5940ae816710c2 0xb0c456808902b2 0x1ffc3ab860b0336))) (q (q (w 0x14e2d48959100e 0x188c14882c30eb5 0x2260cd84230d76 0x59c24c84130e41) (w 0x5ec16188ad02b2 0x224227875b1002 0x203c00b88210c16 0x84045805d00a6)) (q (w 0x26142d14053802e 0x17340bf805d8bb6 0x16a44ac80370e6e 0x258c2d1408988c2) (w 0x209c39d85cd02fe 0x8404484611002 0x22602980cb10c2 0x32c2d489590299))))))))) (q (q (q (q (q (q (q (q (w 0x118410f88008117 0x8404485e50116 0x22602980cb10c2 0x2cac3ab83210eb5) (w 0x14e02980cf0112 0x2261ff8477091d 0x22e3d089cf0f49 0x1ac072405380a6)) (q (w 0x85c0a080b50242 0x1ae0b7853f0416 0x1c4c0de866311b9 0x2d62ce8a130546) (w 0x3ee02c8169122d 0xd5c0ce86b30849 0x21cc01a83be8243 0x119c2358423051e))) (q (q (w 0x1ba436d8a0482cf 0x119c0b3803b0cd6 0xc20b3c01708d6 0xc20b7c65d0d7e) (w 0x1c4c3868663118a 0x5ee34083268063 0x14ec1e38ab90f1d 0x275434040c7818e)) (q (w 0x6760f0832f067e 0xec20f0c5d11499 0x2bec44241ef8b56 0x113c2ed853d158a) (w 0x57c31b891b1092 0x25d42e6814b01da 0x86e00b81ef101a 0x2002102c5050409)))) (q (q (q (w 0x2034521821f89da 0x14c10d8861040a 0x3bc075819c840b 0xc3409e419d8d06) (w 0x176a09ec5e10a7a 0x209a10dc53b08c6 0x11c40934037806e 0x5fc10d801f0926)) (q (w 0x141443a875715d6 0xdc2e685a70b76 0x32c02984a310c2 0xcc201bc205019e) (w 0x2cfa102c5db0b32 0x182c125832d0192 0xb6a064c6410d0e 0x62025c0ef0096))) (q (q (w 0x66200cc27301d6 0xd41938a8b05ea 0x1aec43986870c46 0x6660ce816515e2) (w 0xc3423b809f02a9 0x14ec29e812703fa 0x6442f185cf0ba2 0xb0c3ab8aeb02e2)) (q (w 0x200211dc017057a 0xd340098427093e 0x19e435c842515ee 0x1a0419382f502c6) (w 0x1f8440184a30292 0x87c00b860b0496 0x1dcc025823b0032 0x128c40187e1025e))))) (q (q (q (q (w 0x13244004013802e 0x18cc1f183df09aa 0x14a429d86ed024e 0x1adc2cc85cf07e6) (w 0x5c40c884950bc6 0xb0c3ab8aeb15e2 0x182c3f08803057a 0x119423584670332)) (q (w 0x92c30585ab0026 0x200c3f088070ee6 0x128c00b812f03de 0x534282887e8027) (w 0xdc009814990c2 0x1e82009c02100a6 0x4e029801303de 0x14c00980cb0291))) (q (q (w 0x15b41dd852e8027 0x21cc5784037956a 0x1ee44e787bc80a7 0x2b343bc40138026) (w 0x170421b874107b6 0x52600b8047102a 0x11840bf85c100b9 0x33c5948761086e)) (q (w 0x156c5848abc80bb 0x11944638885160a 0x20ec2e6805d0292 0x157c0c5405d8b52) (w 0x14ec29e899303fa 0x177c2f185cf0ba2 0x15ba0a4c46105a6 0x151c2948367070e)))) (q (q (q (w 0x73c0c583311282 0x53624f84ed03e6 0x18e40c988cb10bd 0x139c0b28105122e) (w 0x2b20ccc05f0496 0x2bbc39280ad8302 0x157c11a83f307f2 0x62c327814d1282)) (q (w 0x6643b38149039e 0x127c21b874700be 0x11c40d85c109da 0x5c12584e706f6) (w 0x1a5419487248293 0xaf44c986fd081e 0x1e0c40d87e30b9e 0x7c2e083a90932))) (q (q (w 0x1d9c21b846102fe 0x2ec06580cf0e8e 0x174273837b0292 0x2cbc0f981a08293) (w 0x10b405f8b468303 0x3b431b891b1276 0x1ce40ae805f0296 0x1f9400b8a55153a)) (q (w 0x6043ac80471022 0x157459740bf808e 0x7be276849f098a 0x57c47d8901122d) (w 0x1d24393805f01da 0x2a9a10fc24b09ce 0x44c238848102b6 0x10dc1ed821f0332)))))) (q (q (q (q (q (w 0x127c262855b03de 0x16a405f85c109da 0x29205fc5cd002e 0x6441738a550342) (w 0x6865bc80a58b9a 0x2fa11dc4371655 0x2fe0a4805d0342 0x42121c8c91579)) (q (w 0x29455e845708ba 0x17341218047019e 0xf6c0cc821e8023 0x16a400b84370226) (w 0x13b40f7849f0b82 0x442e081ef0476 0x231c442855b0aba 0x1740a480bf08ca))) (q (q (w 0x7842f140118b52 0x209a02ec2d30bbe 0x2b343bb40a58022 0x5c59783170e76) (w 0x22141198b2e817f 0x295405f8465118e 0x2b340d140bf8b4e 0x44e52a80170e76)) (q (w 0x594082863b0649 0x1d6c39d82c300be 0x27bc15582e88293 0x5220d1c5cd10c6) (w 0x119444282ed14aa 0x2fc410824b0226 0x32c39d40bf802e 0x29405f811394aa)))) (q (q (q (w 0x2c1409440118022 0x3b4232891b110a 0x17340b28b330446 0x94c00b81810e9a) (w 0x29600887b10f4a 0x29405fc0cb04a5 0x2a2c01b40118022 0x1aec35b86230dda)) (q (w 0xfac4a040378496 0xc340e7853b014b 0x4bc0f98779040a 0x20543a0805d09da) (w 0x152094c461002e 0x11842ed85df042a 0x554176872a8293 0x125420383e50e3e))) (q (q (w 0x14fc2f141e188ee 0x21ec52082d303fa 0x16742e785d103c2 0x5c423085a90292) (w 0x11c39c812f0eea 0x2920a4c0170c16 0x27bc169830d039e 0x296230821b0bbe)) (q (w 0x109a0f0c5a91481 0xdd4002821f86c6 0x8144a0855f0a76 0x1740f981cf0316) (w 0x524111c4ed093e 0x11c008837b0252 0x7ea094ca5508c2 0x89c0a4c05f02ca))))) (q (q (q (q (w 0x2054161824b0c16 0x90421141fb8eb2 0x41431c887313aa 0x1d04161805f02ca) (w 0x89e41487ef0ec2 0xfa43f6801d0ac5 0x250426587171222 0x1d240de81690326)) (q (w 0x664498810503be 0x16a42f2805f025e 0x92c273849f09da 0xd3437a401d802e) (w 0xbd40c981630976 0x1c9c16183270522 0x1bb44ed801d0046 0x190433186230d32))) (q (q (w 0x108c35d86b70d0e 0x113c22e848b0912 0x11c0fd849f09da 0x89c305824b09ce) (w 0x250200ec017086e 0x1aec1b3866315fa 0x17c2738425121e 0x119c029865c8477)) (q (w 0x64c11e81df08d6 0x1d7411d834d0976 0x16a402f81990ea6 0x92c273849f09da) (w 0x7441ba4053802e 0x6662b184cb0992 0xebc20d8007043d 0x7e417488d70332)))) (q (q (q (w 0x176c2ef853d0a76 0x2d0c488421f893e 0xc740c5423b8a7a 0x8ec10281fd0a76) (w 0x14c10f85cf0ba2 0x127c21b8227003a 0x4a40fd85c109da 0x17941bd831b0b52)) (q (w 0x7600b80470022 0x11ac233803715e1 0x4a6023880e80a7 0x10ac319837d0849) (w 0x19e442486ed0d72 0x14a40b186710cee 0x5c21f85db057a 0x58e40e87e909ce))) (q (q (w 0x1c8436b89eb1495 0x24b40a78169023a 0x6f41168225039a 0x58c2ce85cf054e) (w 0x12c3bb8171061a 0x4bc1258461025a 0x8640f980170c16 0x17bc193414f8b56)) (q (w 0x92c35d80370d0e 0x15c08040378c16 0x1aec4398641006a 0xcfc487405795e2) (w 0x11ac23380570682 0x4b402f805d029e 0x1cec273881d08c2 0x15e52a81291042))))))) (q (q (q (q (q (q (w 0x1d6c39d82c30291 0x53e10684bc8253 0x89c125860b0251 0x7402b8a55002e) (w 0xbbc1eb401d8022 0x1854058852d0a56 0x10ac21786fb0002 0x212442a86dd02de)) (q (w 0x139c35886b710e6 0x8c06883510336 0xc52000c0c10196 0x15e36d86fd057a) (w 0xe0432c89710381 0x23740ef842b0c32 0x197435f86e902de 0x34400088ef00ae))) (q (q (w 0x139c06580230182 0x66c00b860b0496 0x17bc2b8402386a2 0x1bf434086e9064e) (w 0x12543c183f3057a 0x119423789e302e2 0x2ec59683510046 0x92c27380cb0e7a)) (q (w 0x118400b8b290c16 0x2cac23082231656 0x295400e801106f6 0x46200ec01d0226) (w 0x3ac059842f0886 0x2e3c59086470c32 0x178c10e85290f0a 0x188c42486ed006a)))) (q (q (q (w 0x1adc43982bd057e 0x109402686bb0d62 0x4bc30584d906a2 0x16740524023802e) (w 0x8c3d1805d03c2 0x1e743d3812d08c2 0x1eac396812f0ed6 0x8e00b8011003a)) (q (w 0x54201ac3510099 0x1aec04d864b14ce 0x11742408423162e 0x1360bc844f08ae) (w 0x16742e881e103f9 0x13b42d4821f0476 0x17040268057893e 0x2e7438c80350f46))) (q (q (w 0x8c3a682c302ca 0xc6c396812f0ed6 0x1e743d385e506f6 0x4400e87ab0c16) (w 0x743d28a55002e 0x2bc2008c01d017e 0x21cc42a80cd0462 0x281200ec6e90dce)) (q (w 0x2ad2011c52b12ba 0x1bb40ef842b0702 0x1c343878663118a 0x8c33582310e26) (w 0x18ca011c24b09ce 0x14ac1fb8a05108a 0x15244ad403589ce 0x259a026c3f5019a))))) (q (q (q (q (w 0x52c34640b38946 0x22e439740bf802e 0x2cc35d8641017e 0x1d541ba40bf8f92) (w 0x6f429d88851282 0x8044968857157a 0x1cbc2ad855d02ca 0x127c3a78437098a)) (q (w 0x1eec0f785c109da 0x92c1bd87bd017e 0x17343cc80170f86 0x8400980110f92) (w 0x2fc0d087bc817f 0x4c01080110f92 0xfdc3af83d6817f 0x2f430c84290e7e))) (q (q (w 0x23ec36f88f3032e 0x182c125805f0242 0x2f61a884e70dea 0x2f4066ca550e5d) (w 0x190433188550d32 0x2cc35d86b10d6e 0x2ce00b87b50f7e 0x1082089c46100b9)) (q (w 0x59422789171202 0x92c18d874f00ae 0x127c27687990f86 0x44c2ce81e080af) (w 0x4bc3b68057014a 0x170421b872f00be 0xdec00b80b30f76 0x1e642f287c309ce)))) (q (q (q (w 0x3e421740578022 0x2124378832f0076 0x1a74349869b0d0e 0x92c27386df0f16) (w 0x134a01dc0c500be 0x2bbc3f68225158e 0x26404280a90156 0x125438d8b5f08ee)) (q (w 0xb4c01d83f307f2 0xdec0b88783057a 0x182c2f287b50f7e 0x128c05d80170f86) (w 0x40a01dc8f108c2 0x1db423780ed109e 0x33400b805f0076 0x2bbc056403b8b52))) (q (q (w 0x25042af82350e36 0x62c32783f307f2 0x17c089814d039e 0x170421b872f1656) (w 0x15c01d87bb09da 0x1f0c12584e706f6 0x1ef40088799002e 0x840098011017e)) (q (w 0x4e2ae818a8023 0xcf4177403b80ba 0x19cc09a405785e6 0x5c0a581b70c72) (w 0x2634421405d8946 0x21840bf84930122 0x2024230805d0e86 0x17641f83db0ef6)))))) (q (q (q (q (q (w 0x10241ce84c10729 0xe0c49184710e06 0x63204cc5ad13ae 0x21841a6809902ba) (w 0x77c0a58425008a 0x19e432f863f0d72 0x1d8c16182910cee 0x92c0cd84db00ba)) (q (w 0xf6c3bd8809002e 0xec0d1405d907e 0x1c0c238845713ae 0x127c27780c714f6) (w 0xc6c2d6805d102e 0x5c01088370f5a 0x1f1441f85cd1012 0x11843c9403b8022))) (q (q (w 0x58443087630e46 0x20240ac815f02ba 0x4401d882280bb 0xb0401980568077) (w 0xcbc19688dd03be 0x66c12586870cc6 0x244421403389b6 0x5fc2308493003e)) (q (w 0x33c3a1876310c2 0x1f1441f803b0196 0x1ac48f403b8022 0x2d417380830286) (w 0x4b4230816700aa 0x66c00b860b0496 0x15e0bc85b109b6 0x1d8c16181651159)))) (q (q (q (w 0x1d0c07d872300ae 0x92c26d819b1012 0x182c3d6882d0fe6 0x1f1401088370076) (w 0x26b202bc011002e 0x1ae2d8830d12da 0x15c052c0f701e5 0xedc54840578022)) (q (w 0x1c4c340854b0856 0xcb44cc86c70de6 0x136c305824b0066 0xafc16082f708de) (w 0x84c04b847e8067 0x34c1b881d10086 0x104c29380750212 0x20b401981610e46))) (q (q (w 0x1dec25185e50fe6 0x9ac148403382fe 0x1d8c23080328087 0x1d0c43080430586) (w 0x15c3bd812f05ee 0x182c404824b0336 0x1eb400b803b106e 0xce00880210f8a)) (q (w 0x177c0c5859d0d79 0x15e2d884610226 0x50403ac11d01c9 0x24440d9820f0286) (w 0x205c2778056812f 0x1d8c15e88090066 0x443e280170586 0x291c556856280af))))) (q (q (q (q (w 0x16c426484cf039e 0xe3406981088157 0xb9c04b40ad86e2 0x5943b1846100aa) (w 0x92c3a1819d02b2 0x5c01d88370c16 0x127c01087c50f5a 0x2024019881709de)) (q (w 0x12ea02bc0570022 0x1bc1af8109004e 0x3c239849080df 0x109c3fa835b0716) (w 0x2ac1b8836f00de 0x1be0ba84ef093e 0x15e00880a500ad 0x2442ef801f144d))) (q (q (w 0x1d0c0bf846110c2 0x132451986b0803f 0x109c1a680ad084a 0x2462d884ef093e) (w 0x64c01280730085 0x2441af80d90976 0x127c3e2846102fe 0x63c473402589de)) (q (w 0x1d8c161815d064e 0xbdc3a18861004a 0x15c3bd846f025e 0x20241258033102e) (w 0x5c01d88370c16 0x4401087c50f5a 0x5c3058052804b 0x4401288228067)))) (q (q (q (w 0x32c15e801e804b 0x1f1401280cf0ec6 0xe4058401f8022 0x196c424842f0856) (w 0x514084804503be 0xa2201cc0cb0176 0x1a0442a86731226 0x1dec17b83270cfe)) (q (w 0xe606587430072 0x1dec20483ff14e1 0xe4232846f0922 0x32c3a1817f0176) (w 0x66c26d80cf0ec6 0x17da01cc60b0496 0x2154508842b138a 0xbdc193867f1092))) (q (q (w 0x205c037877b08de 0x92c3f9801f0072 0x182c2f288090f5a 0x5c01088370076) (w 0x118443080c101a2 0x33c3b180cb0e86 0x208c00887c5004a 0xf4c3b1401f8022)) (q (w 0x5c3e282bd0586 0x210a012c011107e 0x14ec55e86010706 0x173443185db03f2) (w 0x11d42ad859a8073 0x117413787030b4a 0x60401c811708ae 0x205c18d85ad093e)))))))) (q (q (q (q (w 0x5c3e287ad008e 0x4441f85cd003e 0x15b201dc0111046 0xfac2698547003a) (w 0x14a429d8311039e 0x5c305891f027a 0x762d8849f08c2 0x14e2d8899101a5)) (q (w 0x167402bc6890225 0xec15e801d00df 0x8441b824b09ce 0xb0c3b1882d0fe6) (w 0x1f143d68047102e 0x1ce008801f002e 0x24605c81230835 0x235c0488053027d))) (q (q (w 0x1d8c0bf846104f6 0x2e4225841a80a7 0xfdc37686328123 0x139c57886350d6e) (w 0x134c4628ae8812f 0x1c0c428855f0e1a 0x73c04b843d0b8e 0x1343f9882d0432)) (q (w 0x5c305824b09ce 0x14c0fe40978b62 0x14a429e853b012e 0x14e3b1849f123e) (w 0xdfc0be82830709 0x10bc2158a1101e2 0x198c43988c5084a 0x2144389870b0e1a)))) (q (w 0x4bc3a180530b8a 0x13440b80730ef6 0xb0416182bd0c16 0x139c023803b057e) (w 0x1eb400b824b003e 0x1fcc3e28021106e 0x29c011105a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3802451302025121373969702508153965856594141205),(1,92915846938689),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,1139547607003365496),(9,1148545463832322223),(10,1116985623434821697),(11,2072640),(12,262473513909231446854021054483),(13,8458012414493703604840307800293382),(14,12706386580839149243933338965318325181810504987806305595129876),(15,1139509673046507592),(16,1139543208956854392),(17,784732759928882899042754983091305679840958114839937712156),(18,9334863241597393240125),(20,8560320698774136848533),(22,623994323798522638502382862469),(24,1724935834639302663),(25,23111410891440917972064421756033381367540202307604),(26,2596428234245100696691779848970276),(27,255178095794256994135827301036108696807343821643128852),(28,42374274429366534194480707987414679672),(29,9334863241597393240084),(31,8892375605649040023728),(32,136350784110696),(33,316932297389292598356171063316),(35,454903698095939604),(36,1148557008569860269),(37,423360906639081479),(38,38690312209626793616416816),(40,2150158270770637030221471962808340),(41,626467481986069701183639363604),(42,15503556767),(43,9335092958716983763101),(46,76473708216157397303173151),(48,560804118181339986443303505563783516405788),(50,614091105826510072392300306552),(53,626468995025146334060177776797),(54,609138438938087854518983508102),(55,9335183031812465352861),(58,54407528654424116349280388),(59,9150490359409638965264),(61,8892375605646690926751),(63,76776124683523665716822088),(64,14093889002891697938463),(68,990910679170490527),(69,136900472537128),(71,9408979024648380588152),(72,1728667),(73,1148557009711145167),(76,42374274429362000242956241018335330424),(80,1148557009375518889),(81,74357830281905344559571145),(87,93091162381483425000759316),(94,285876300320184026601042953731985985904208800886497300),(97,344406965895051694522098415012202298941449),(99,626473226302449020651706949652),(100,4828284217701771286189578035897236415192383494),(109,139100368904345),(113,98966516727957),(115,5152346108668553388509969026392084),(116,1071984270166769830),(121,9335169481423849062424),(126,8892407130847169839230),(131,9335137994716478775460),(133,110512261243028),(134,12654939368054990479380),(135,905316444572688532),(136,75566386968450975256535197),(138,9335137994716076122276),(139,76473708671047347946823730),(141,16711491656),(143,1148557009375518892),(144,31435797768478571651825669),(146,77077581330138582339649705),(147,981897982156275784),(151,571992888884535316),(153,9335097462319832735945),(155,2474634730840729328890195841531910),(157,76473634974204629448622268),(158,626473226191728014465143398557),(163,626470506108633883748926300316),(164,2596329188160407874007276720431124),(165,1261043631872221204),(167,8707894651363545030829),(173,1139548160047939789),(182,1040442026183917704),(185,21103644618596128918538519307553546257),(187,1144051209113419848),(189,15348267565816939511856),(192,140204712976541),(196,1085497268072390820),(197,1071984270167023791),(200,139104999669917),(204,5152341178370962201361576472674478),(207,132506654933161),(209,5172640919134721023635720638988444),(210,846776247426293908),(213,8523817025),(220,1139540462795194525),(223,1117025212162187384),(227,11342250036),(233,9076834010047607799942),(235,71335183677961894102442152),(236,6004321182858316278045452074819590),(237,68912756696696125531955220),(243,139654687866904),(245,8194885799887723269925692030418976),(248,1783483730447679532),(250,1026924081684324520),(251,110512261292185),(254,12483674284),(257,42374274434318288300243407659243585556),(269,1139548160047816861),(272,571974197052645396),(277,76473819464168312550514860),(280,1720445434923434075),(283,6936898553258704734101435544969234),(284,12580972208190289772552),(287,1144000075715223573),(297,136900472274968),(303,49185655021042703056313826691548258340),(305,9335137996364538290321),(310,136899667460124),(331,68916741616796748334964884),(333,626472622171540072067350470776),(338,138550612328478),(344,9076816013242291151026),(347,1108009767241474203),(357,140200685936797),(361,139100905914525),(368,16711983273),(373,9335097462319832473769),(380,76473745654669071571763400),(381,12953575596),(390,12819202207),(391,1148557008570138844),(396,56826192044940169124266052),(404,99136086640974748669255697),(412,1139543212245459120),(413,1080990365681393769),(417,1531281604444725268),(418,108311694327940),(419,109411205955716),(421,124804368744580),(428,594282856124500891624589729940),(433,112163609419908),(434,42208120912556818514483215469777199236),(438,2039913),(442,113263121064070),(444,126457663250566),(449,1148557009710866622),(452,99135754491495030840434713),(460,1121531555199123480),(466,15053020595190753755202),(468,628950013739516831068491284633),(470,113809252466820),(474,136351589933176),(478,8892393620598915989711),(481,9408979020802506006697),(482,9335097462316812542088),(484,139101979844796),(490,2878016373705731522564),(491,67798375982450341819159346552366448702),(493,17114833055),(494,76473450484245343721824413),(513,71939277553794800009076881),(517,76473782548157217380049077),(525,14631461010),(526,9150625483892880081016),(527,1040457421494231173),(540,8560320698774204096645),(577,16510263462),(578,9371972902526926135401),(590,27112800355),(592,15436906723),(602,110512261300377),(609,8892393620047616409767),(610,9408961004756541432034),(614,76775977051003940255367326),(616,1035953266741813289),(632,69823915709454072105173141),(646,136905372278937),(653,1720445434923409502),(655,981897982156251301),(656,1062975421309026341),(657,5679671446245557931197953103544340),(658,34894779011850233023436937081189076322049174372380),(672,26643038307),(673,1135039063399170220),(674,76171219038349435975893196),(689,1144046262788145326),(690,15503728812),(697,1080989266169765993),(699,8855337967673156640840),(730,96718788507646094452588575),(736,136904701681880),(737,16913473705),(765,125906229469332),(766,9408965512754080833670),(769,792355980648338233781534457888),(770,138553767559237),(775,9372026945722454581353),(776,2810165),(777,140204712763580),(779,8560158547195238596744),(780,1823994134176776196),(781,3318039),(785,3547445),(789,3481873),(791,124825649438156246720233486),(793,911162558709718157057434591273),(794,262470492037476332793191841836),(799,3514649),(800,3547417),(801,257506036793989632304479371281),(804,140204713017532),(808,3318049),(817,3547433),(818,1080989261941514281),(819,1819512527466643500),(821,32039965719552235623956508),(822,14499618272979467206722),(823,14942340130748496445506),(825,3416373),(830,8560149533948669903012),(833,316932297315451567319388700692),(835,3547457),(836,127005539819679),(839,1085488469965537433),(843,15503704245),(844,3481929),(848,15503704236),(849,1144046255405473857),(850,1032478868691151475262013620228),(860,3514709),(864,140204712542383),(866,3514711),(872,138548264091780),(873,1143994578694602878),(874,1080983771162443888),(878,3481957),(886,3481969),(894,126034354072493372836585513),(895,1148557009375445173),(896,1026930674324283433),(897,1117012568181407864),(898,1044962122311188646),(900,1044962122311188649),(927,1842008533156159492),(943,14905541226988472623148),(948,1035937876733272169),(958,9298028300793945784350),(970,9150670550130689835160),(971,126455984930844),(975,17114218668),(987,1085478024403820697),(997,423355958836772884),(998,9408924974860010840240),(1009,1144039663100477509),(1011,8855464075059792781364),(1013,9372026978707803414633),(1016,9371972920119112179817),(1018,1116972980930379896),(1020,1080989268317249641),(1022,1144052852475240513),(1033,1080934837189615646),(1039,76472970621166809058091156),(1060,3383639),(1064,14093889002893577035807),(1066,3383679),(1069,1144052859924390009),(1073,140204712886460),(1074,51683220701204),(1081,3416405),(1083,106115355779241),(1085,1026940575633997924),(1086,1040442026653720711),(1089,2040024),(1094,1148557008368713906),(1095,1135039062794510441),(1096,139104999612573),(1098,1908857),(1099,105015844151461),(1103,306273915075067924),(1104,1139543211641315501),(1106,8855464059666629992472),(1108,139100368904340),(1109,12752117929),(1111,17114800360),(1116,17114800281),(1117,8892402627796627202245),(1118,8892303531559777206425),(1119,9335137996364538290345),(1126,139100905971886),(1131,1126026915603955899),(1132,139100368904339),(1135,17114169513),(1136,139100368904325),(1140,1085498367650955437),(1141,3837377684774920159252),(1143,186923755470921),(1147,1080990362527146085),(1148,12617949348),(1149,306258520033099784),(1150,1148555359906750654),(1155,1080949679992283157),(1156,103366241173637),(1157,99517749108884),(1159,3837251568591855321096),(1160,9335097462319832473764),(1161,14093889002891697963059),(1163,257506036793989633953746812936),(1164,4503209963429913108658319292170375),(1165,414348759582031892),(1166,98966516703367),(1167,1139548160517439645),(1171,8191075032088595030158),(1172,16712007911),(1174,279796513545776008663348224020),(1175,89464347903039054343880729),(1182,16712081639),(1183,626472622171364408590058324088),(1185,12617949317),(1186,186923755315220),(1189,9150589483137300160632),(1190,12953395357),(1193,135253286338695),(1200,132504104468637),(1204,139654889455711),(1206,1108012514678292655),(1209,1139548160853319868),(1211,62870636653088118829883528),(1213,27919114310),(1221,99135754491495030840434705),(1224,135255433822343),(1225,1144034165945630846),(1226,1031423832416747653),(1227,16510263471),(1230,139105066721452),(1232,12752134319),(1233,17114243244),(1234,8855301943827497287845),(1235,1144049558168707220),(1239,140204712632501),(1240,127006345150630),(1242,76473450416678153091457193),(1249,9076838540037124833391),(1251,1135039056150732865),(1252,1080973869852729385),(1253,125355601207437),(1254,2040040),(1255,16711999689),(1256,9076843046387410583687),(1258,27984953364),(1259,1148557009710989502),(1260,9335079442970970595496),(1262,314468810017930061361778638892),(1267,911162558709727164258098479149),(1268,139102986404027),(1273,12617949221),(1274,12617949332),(1276,9372085504066173853822),(1277,106115557138460),(1279,9408924972660920287408),(1280,9335097462319832539309),(1284,1135012667871715449),(1286,10330505466592283009044),(1287,8855193826645483528232),(1288,188022796836871),(1290,1148557009375109293),(1291,16712122569),(1292,9076883579334148505775),(1297,9372026980363983503529),(1300,1139543212245352635),(1301,1026924081281597608),(1302,8560194570494699405465),(1303,1135039051855175721),(1304,9335178533707510620334),(1310,9335137999664684048585),(1311,1148557008502694056),(1314,8560262142083443261511),(1319,140204713033900),(1320,1139548160853319900),(1321,2040009),(1322,2039961),(1326,136905708413157),(1327,1148550411634647238),(1328,1121523316177813639),(1330,16711999717),(1334,8560320698774136848516),(1337,306277763567206420),(1338,345767763420896643920314722370862332510367),(1341,9408884439714182586569),(1344,1148555360108077278),(1348,1387144422915194909),(1353,4501446939737518915604),(1355,16712007833),(1359,1139543210366050457),(1360,1148557009375502556),(1361,127008962560169),(1362,9408924974860010840272),(1367,1080990362527146057),(1374,1139548159443722414),(1375,8892375597402300121224),(1377,1044962118485704840),(1378,17114325164),(1379,5132058764837858602562052557086868),(1382,423374101181308948),(1383,1031423832416788613),(1385,1139514621721649311),(1388,75564874335441879278198931),(1389,8560329680133324923046),(1390,74961001793487122862399608),(1392,1031430430090764457),(1393,761196308224704647),(1394,1135012667871666289),(1395,262470492037462823644113813510),(1397,1139532215181967388),(1398,130857387729065),(1400,102762605782353958121209876),(1402,16711999704),(1407,139103052849180),(1413,126458468614348),(1416,1085478024269602969),(1418,121509458256004),(1419,981897982156013608),(1424,14905446628856040955950),(1427,188021387550727),(1431,140204712509597),(1432,72542190509187029289631765),(1434,125906699329705),(1440,103366241132713),(1445,15503630505),(1448,127006345150633),(1450,75564874335436931207626906),(1451,8449514115399096279176),(1452,15503630511),(1453,1026920230775717916),(1463,127007083274372),(1464,130304611565733),(1467,136901278638132),(1471,139654688317588),(1472,846776247694762153),(1473,16711999657),(1474,16711991320),(1476,626472620252903030419339026455),(1478,74962293052073579082129528),(1482,1112516666678870180),(1484,1107994921686679684),(1489,8892375604549595300013),(1491,9372063014108804751480),(1492,9372063014106925703288),(1494,109414628179988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xcb44c5838902d5 0x1a64328834f07ee 0x1adc59089dd0d0e 0x2bc42a585ef0d76) (w 0x13423784670066 0xafc16082c30c16 0x5c12584e7008e 0x20dc00f803b00a6)) (q (w 0x1fcc3e287ad0042 0x444118011105a 0xd9c4e182308067 0x215435c842b15e2) (w 0xa2c33886791092 0xb4c0e7868904de 0x5c305804d003a 0xa2a00ec5b1093e))) (q (q (w 0x1a0442a86731226 0x72029c3270cfe 0x14c17b877b00de 0x139c12587f3105a) (w 0x11c40b88370c16 0x7c01d80330ec6 0x843e287ad002e 0xdc578401d8022)) (q (w 0x1fcc416801d08ce 0x92c273804d008e 0xec01988370c16 0x1f143d68017003e) (w 0x54a00ec0210022 0x1c0c2d284770122 0x45c22b845d04de 0x24415d4073802e)))) (q (q (q (w 0x18ca04bc27b11ae 0x2124376842b06fa 0x2a2453986710cee 0x25c0fe868904de) (w 0x5c2f085290a7a 0x1c0a052c49f09ce 0x54c23b847302b6 0x16c424f85a50122)) (q (w 0x14f40a740ab82ea 0x9ec53982e9069a 0x1cc05280ab04de 0x11c40b849f0636) (w 0x5d4176812d0b62 0x1d0c02982f70ef6 0x182c125801d0292 0x7c01d8033106e))) (q (q (w 0x843e287ad002e 0x13c0ee40738022 0x219435d80f50cc6 0x114c33740a58846) (w 0x2a4c13980a508a2 0x1d7c0f8861b0a82 0xa9c0fe81bd03fe 0x16742e285d10d12)) (q (w 0xbdc17a877b00e6 0x20b402982ed05e2 0x139c02680470fe6 0x92c00e81490b62) (w 0x20dc01d860b0066 0x7c3e287ad0042 0x1482029c011002e 0xbb418680430a7a))))) (q (q (q (q (w 0x19cc2f6817a8087 0x18ba039ca891526 0x1d7c4ee865b0a96 0x6f402781ff03ba) (w 0x1a241538ae703fa 0xadc137827304e2 0x54c046809100e6 0x19bc24e804302aa)) (q (w 0x5d4212834d069e 0x11bc233877b006e 0x5243a1805308ca 0x1fcc41685b1003a) (w 0x182c12584e7009a 0x11c40b849f106e 0x5c00f803b0066 0x4401087c50f5a))) (q (q (w 0x133a00ec0111046 0x21c3fa81d106e6 0x1674344806b0332 0x16c4230891f0b32) (w 0xc430c4033823a 0x152c2e38b2110a2 0x23bc01a80230cd6 0xcc3bd846f0002)) (q (w 0x20b428b881706b2 0x304068837b0fe6 0x139c02685e5050e 0x5fc09f81430496) (w 0x118415e80cb0e86 0x5c3d688370c16 0x606787630176 0x182011c06f0321)))) (q (q (q (w 0xd3c1b58b271092 0x10f459086350c32 0x9f40fe812b0432 0xaf42f085a50a7a) (w 0xadc00b82bf0582 0xc435240358122 0xd42e288510e16 0x128c24f80230ef6)) (q (w 0x1fcc41685b10002 0xa1c14280c101a2 0x4fc12584e7009a 0xaf4065874302fe) (w 0x1eb441b860b08c2 0x33c3b180bb002e 0x8400f80251046 0x600887c5003a))) (q (q (w 0x7406781810ec5 0x208c008883f0f8a 0x1a042da40258022 0xd4401986fd0ef6) (w 0x92c28b881706b2 0x17943d684e706f6 0x4fc0a188370c16 0x199a018c17f08c2)) (q (w 0x18642a58289032a 0x284404085f71226 0x1a0442488550ce6 0x11bc17b83270cfe) (w 0xc2019c60b0496 0x25ec0aa40238046 0xd441b382350dfa 0x145c40b84cf0996)))))) (q (q (q (q (q (w 0x20dc3d684e706f6 0x11dc10d87028063 0x1674067876308e6 0x304019877b0d12) (w 0x5c41687f301a2 0x27411a806c806b 0xd40aa4037813e 0x73c5638031006e)) (q (w 0x8c17382d3061a 0x118405d837b0b62 0x1d0c067876302fe 0x304019877b0196) (w 0x1fcc3d6883701a2 0x840008017105a 0x1f1400e8025003e 0x9d456740018022))) (q (q (w 0x862d88a18803f 0x2582011c4f50145 0x1c401640258306 0xc62738328805b) (w 0x1df2019c4351179 0x13fc17c40358636 0xee1a083d6806f 0xd92021c593158d)) (q (w 0x3141104047886a 0xee28d803a809b 0x1b4a027c2d30279 0x9d42d48a3f1322) (w 0x2982029c8d911c2 0x13b445786d312a6 0x16a447088d900a6 0x273c406405384ea)))) (q (q (q (w 0x22bc0bb4061947e 0x18603084ed0b82 0x1ae0b2805f122d 0x20ec3b3824b03ce) (w 0x199447c8193147e 0x1be51f883a80db 0x1dfc343815d0649 0x109434482ed0d76)) (q (w 0x27e43f188cd053e 0x28fc15e82750ece 0x16a4036806f0496 0x29941bd8053127a) (w 0x22bc2768a3e80a7 0x5c03080530f62 0xc3415040538022 0x9d42d588f90362))) (q (q (w 0x26bc0248ac480c3 0x9d42d582a1147e 0x1260298011104e 0x14e1a683670725) (w 0xde52e8593006d 0x49c38e809b124d 0x2bac245864301c2 0x1204230845708ba)) (q (w 0x250c14a89d90326 0x92c34488cd11f2 0x135427c88070ee6 0x9d42d589cd0b7e) (w 0x4bc53280f7127a 0x440248399002e 0x285c400406d8b56 0xb9423089d880df))))) (q (q (q (q (w 0x7cc00581d280e7 0x250c14a8a2b01c2 0x1ba005c2750b56 0x12cc2f1406f8b56) (w 0x206172846111f2 0x123a036c06d00dd 0x22a037c47308ae 0x265c466406d80da)) (q (w 0xdc039800b0b56 0x2e07b837b127a 0x20543b082391289 0x1a6428d80bc806f) (w 0x10a4320866310aa 0x1aec35886b70682 0xd444a288fb121e 0x23344f9408780be))) (q (q (w 0x1dd43ac868900d6 0x182c043406b84ea 0x1cc01b824b00d6 0x5c097805f09da) (w 0xde00589cd09aa 0x9b403082bd0291 0x92c30584a30eee 0xdc28a80811042)) (q (w 0x5c097837b139a 0x24f45c2400b8016 0x2694244825e806f 0x23e44ec81931396) (w 0x9d43448179119a 0x1a640188715099a 0x251435d86b70cc6 0xc6c276873906a2)))) (q (q (q (w 0x1d0412588830bca 0x2c4e684d5006e 0x2c5c2801714aa 0x17cc2b4832c8017) (w 0xa842c484b105da 0x1a1c42a86dd0326 0x1adc0b288f90632 0x1d3446686bb0d62)) (q (w 0x1cc3448351128a 0x1354276876b0f46 0x182c1298929025e 0x16ac00b893d0f56) (w 0x2c3d2800b04ea 0x2e008804900da 0x16642e882eb03f9 0x46c0054031809e))) (q (q (w 0x6c1a1828c806f 0x1b1c35f862310e6 0x146428e81da8037 0x273417084d50006) (w 0x2e0058037002e 0xde0b4805b0209 0x1dea024c4571325 0x22fc41f812f00f6)) (q (w 0x72400a84d50822 0x2c3a1882d002e 0x135420888bf023e 0x2c4168017002a) (w 0x13c0058822809f 0x16c453a404f803a 0x1c403a405b8392 0x84410b81e50282))))))) (q (q (q (q (q (q (w 0x10c48f81110416 0x72402d85990b42 0x1492021c17108c2 0x10942fa83550b8e) (w 0x1afc36288730e22 0x1f2c2178865063e 0x9bc00d40618c16 0xd9c2b1842b0d12)) (q (w 0x16c426a87090996 0x14fc088401b8392 0x6c2cc85a1123e 0x10c23984770e06) (w 0x1fcc03080eb01de 0xdec416801509aa 0x1dec0278837003a 0xb0415e883f025e))) (q (q (w 0x1d0c00b82c30ec6 0x10a00dc00b0f8a 0xb0c3b1801b08ca 0x20b400a84d5057a) (w 0x4bc3bd804f003a 0x1d0c3e28017107e 0xd5c4ea401b8016 0xf3c2fb83d50e16)) (q (w 0x1a24153856305da 0x1c2407485a10a8e 0x10ac07580ef06ce 0x1860e485b1085e) (w 0x16c16985a10d11 0x792021c1710086 0xa9c186825b12ee 0x104c0bc805b0b42)))) (q (q (q (w 0x1d8c0b980770e46 0x7543e287f30086 0x1d0c00b801509aa 0x7242d8883f105a) (w 0x6c086806108ca 0xdec416801509aa 0x13c41b860b003a 0x5c41f812f0ef6)) (q (w 0x6e00587430f8a 0xdc4344827d068d 0x205c551841f1446 0x20fc097877b0036) (w 0x2c3a18017003a 0x3b4101401b809e 0x16b41ed877b00ba 0xdec00b801b0b9a))) (q (q (w 0xa9a00dc00b0e86 0x252a021c5910b3a 0x27c56e404f88e6 0x14ec027815502a6) (w 0x70c1888043123e 0x1d8c23081710062 0x208a018c2bd0586 0x1ea00dc00b0036)) (q (w 0xdc391841704c6 0x208c41b86410392 0x13544a284d90d76 0x20b43a18017002a) (w 0x184411b40378016 0x4dc539828b0b8e 0xc4153801904de 0xbac1ba830d005e))))) (q (q (q (q (w 0x2a8c576849f07d2 0x13543f985b10392 0x20244168017002a 0x2c40b83db107e) (w 0x743e280371046 0x2c00d88090e86 0x4c59780388033 0x113c4a288171046)) (q (w 0x18e448d85af10e6 0x3b40a5815f107e 0xc6c00c877b025e 0x5c00e801509aa) (w 0x1d0c00d8809105a 0x19441b40198016 0x6e26a84d91046 0x208c24f82eb00a9))) (q (q (w 0x7dc404801b102e 0x7400a84d50032 0x6e005882d002e 0xbe3db8bad1621) (w 0x6407388091752 0x1dec41f846f003a 0xc600b800b0036 0x64237802f037d)) (q (w 0x6c3bd883f003a 0xc440b8ba70016 0x237a00dc00b003a 0x6fc018c411117e) (w 0xac04c403789aa 0x7a41038ac50376 0x128c41181c91586 0x17f41cd402b89aa)))) (q (q (q (w 0x6a401c848d1586 0x237c04784b5123a 0x10d401588170216 0x16bc2e684d500f2) (w 0x127c17588de8057 0x136441188170073 0xdc41b802b1012 0x5400d802b89aa)) (q (w 0x2c416801d0032 0x7f200ac0170636 0x2334115830d012e 0x127c2d886891402) (w 0x100c134401984ea 0x15441b7803f11d2 0x117422b84810e06 0x16c434488cd0276))) (q (q (w 0x100a00dc41104ea 0x120438180c30af2 0x5e41c8845d08ae 0x291200ec0590e46) (w 0x2124082842b008a 0xde35d86b10c82 0x102c1bc84c70455 0xe4c381803d147a)) (q (w 0xd344508089157e 0xdc2118425089e 0x104403780150016 0xc6c00d8822806f) (w 0x5c097877b0037 0x2c00a8743107e 0xfe27a8822807b 0xda01ec00b007a)))))) (q (q (q (q (q (w 0x4bc3bd803d007e 0x2c3a1883f002e 0x28c456c80e0806f 0x267445589f51212) (w 0x1d0c13a8b89007b 0x190429188cc8087 0x10bc22786c70536 0x143c00a800b10ca)) (q (w 0x10c186877a808b 0x2e3445f804501da 0x104400a80370a1e 0x1d8a01bc00b0e86) (w 0x57c0b2877b127e 0x6c00b40438e86 0x7aa00dc00b002a 0x1a14053813100fa))) (q (q (w 0x41431e863f0c56 0x1c8c1fd80590492 0x19b433781790d56 0x20b42278453092a) (w 0x6a022c7ad0fe6 0x5e43ca8497003a 0x190408280590e46 0x1eb402284230d76)) (q (w 0x1d0c208837b0ace 0x1d8c233846b08ca 0xdc237877b127e 0x5441f80170086) (w 0x2b4c01e401b8016 0x6c28788bf061a 0xdc237877b127e 0x9d441f80170086)))) (q (q (q (w 0x6e20880150016 0x1fd41b380670735 0x212406a80dd0856 0x7621186b1052e) (w 0x21cc21580530849 0xc9433f86811092 0x61415e87230492 0x74227868f13b2)) (q (w 0x10d42088015002e 0xfc017800b0f5a 0x1dec23782f702ba 0x3dc06d80f30ec6) (w 0x20fc00b84a30036 0xdec00a800b04ea 0x7f42cc8a008037 0x8a44668a2912e6))) (q (q (w 0xce429885010afe 0x2c208801b102e 0x28343d6401b802a 0x5400583b4803b) (w 0x1d0c021801c806f 0x242406a841c807b 0x16c446689a70546 0xfe13a882316b2)) (q (w 0x1aec3208037007a 0x5400b831b128a 0xde005801b1012 0x1dec41184eb0031) (w 0x20fc00a8017025e 0x2c3a18037102e 0xa4c0d8899c8033 0x268201ec27512e6))))) (q (q (q (q (w 0x10142ac8583112e 0x115c1b18703097a 0x26742c98a5108ba 0x233416882e3132e) (w 0x14c400c801f007a 0x5400d8037102e 0x7b40ec40198016 0x1a1c33180c9065e)) (q (w 0x6e26d824b0c16 0x1d7c4f3854907a9 0x109421583550076 0x1aec36386f30e26) (w 0x1cfc30c86590036 0x48430587cb01d6 0x7e02584db0496 0x4e4186804f02ad))) (q (q (w 0x2540548083010a 0x104c06f87f500c6 0x1d8c391881f01ae 0x7c0ac816502d2) (w 0x20dc00a87f3105a 0x1eb41bd84a30032 0x20fc00b812f0ef6 0x109200fc00b0e86)) (q (w 0x19641aa801b0d76 0x3bc39f8619074a 0x136c125812101d6 0x19bc3af832c8037) (w 0x18fc22982c50d0a 0x14407f891b0d06 0x6e125860b0036 0x37c3fa80631231)))) (q (q (q (w 0x1c8c40f80d70826 0x5640b281690ec6 0x119423584670036 0x1eb4097877b003e) (w 0x5400b87f3105a 0x1d0c00c8837107e 0x541da84a30016 0x21c3d6401b8016)) (q (w 0x6c40484d9038e 0x20dc30580150502 0x1d0c41f80170032 0x174404b401b8016) (w 0x2804466830d03fa 0x13bc13a849f0d12 0x5c097877b1046 0x205c3a1883f002a))) (q (q (w 0x180a00fc00b0036 0x18fc4968685037a 0x763d6801d0496 0x740d684f10bf5) (w 0x9d4411849f0b62 0x5c404883f0c16 0x1d0c00c8837002a 0x2c00f801b102e)) (q (w 0x9d402b88228033 0x5943b1815f0ef6 0x6c40b80170032 0x660058743002a) (w 0x6400b831b007d 0x233200cc00b002a 0x10341e4857f0aa6 0x62425b81b506c6)))))))) (q (q (q (q (q (q (q (w 0x6e29884eb093e 0xa4c32481f516e1 0x9d425186c1135e 0x268a00ec019002a) (w 0x205c4d782930362 0x5413a800b003a 0x23345a0401d8032 0x72414f8313158a)) (q (w 0x7413a85af1046 0x2e00580150032 0x127c04b896d03f9 0x131200acac50b5e) (w 0x6624f84ed0ab6 0x4400580bb16fd 0x1cec062875a803b 0x1694007841a803f))) (q (q (w 0x218c309827708ae 0x28042ae88cd03fa 0x127c2768019098a 0x1cea00cc5a70b9a) (w 0x179400c8797018a 0x4400e88b9147e 0x8fc3e440118016 0x4400088228033)) (q (w 0x23345ac88228003 0x2c05d8275052a 0x60008011003b 0x2c00080cb16ed) (w 0x1cf41b680028023 0x4600080170022 0x33c0018aff0751 0x2ddc26a85070b22)))) (q (q (q (w 0x10dc54b85bf1172 0x4400580170a1a 0x22a448340118002 0x7a01bc0bb0e82) (w 0x2a5c2de85911122 0x40088b830016 0x135440e80028023 0x400b8b830022)) (q (w 0x4613d80148007 0x1d8c0bf810f037d 0x1d0c05d8001019e 0x7e001800b0196) (w 0x2bb4511855f06e9 0x205c0158ae31546 0x202441b882309b2 0x1d8c0bf810f003e))) (q (q (w 0xc6c0658743019e 0x2ec000882d0082 0xc3e280170016 0x1e82000c003003a) (w 0x13443d240038e02 0x4c46680148017 0x280413a860f0b9a 0x13542b9833b093e)) (q (w 0x27245078576802b 0x137427487a2803b 0x1ec4274807e803f 0x42dc84d503ae) (w 0x264a015c531093e 0xee2c885cf0046 0x104446685570afd 0xf629885cd12e6))))) (q (q (q (q (w 0x147a008c01103f9 0x14f448884b70372 0x173424f82d30022 0x115c18740118026) (w 0x275a009c6d508e2 0x2c5c23884570346 0x29ec008801309ca 0x127c09980170636)) (q (w 0x16c42b984d5003a 0x4600085b90676 0x11c443d84df162d 0x2a042d68a3d0126) (w 0x2c26a85cd0a9e 0x42dc801f0006 0x2e0d580168007 0x42dc8003090a))) (q (q (w 0x75c3e6802a8007 0x14c400085b909aa 0x2c2a00ec003093e 0x15fc22b845d0aaa) (w 0x1da441384111542 0x3f200fc53109aa 0xec2bf85db08ae 0x6c1ad8411007a)) (q (w 0x7c24f801d096e 0x14c400085b909aa 0x400b81ab0006 0x1a82008c0110007) (w 0x16e426a818b0466 0x4435185b68037 0x460008003002e 0x42dc80030029)))) (q (q (q (w 0x400b81ab0022 0x32c54f87468007 0x1ea008c7c90032 0xc20888bf0392) (w 0x5600085b909aa 0x660178acd0e8d 0x21cc16180af0849 0x57c31c80510ce6)) (q (w 0x12200ec0ed0296 0x11c247836f06ba 0x1d1c21a87b71622 0x11942368469003a) (w 0x4400a877f0032 0x1fec3f887c90822 0xc2dc881b1066 0xc0508001002e))) (q (q (w 0x137401888008023 0xc00085b909aa 0x460088827101e 0x2e008800b0001) (w 0x46298846107b9 0xd8c28f84110779 0x440a3845708ba 0x127c0c484b7035e)) (q (w 0x5c18d85b909aa 0x2c29880030002 0x562db80008023 0x115c22e80931615) (w 0x2c4138aa10b5e 0x182400a400b8022 0x2e00080170016 0x293c1f684471615)))))) (q (q (q (q (q (w 0x223450a86ff0786 0x2d2c13a84a1104e 0x7f2008c00b0006 0x4200cc8cd13d2) (w 0x4600080170356 0x3400780090695 0x11742cc8973136a 0x6b408a810708ae)) (q (w 0x2e001800b0022 0x19040a588130b6d 0x135c5ad40118d76 0x23dc407401f806e) (w 0x11b4234801c8057 0x135c4148779159a 0x18342db401d8b72 0x1fac1ed801d102a))) (q (q (w 0x22940088425067e 0x400b800b0b72 0x7600080170356 0xc00e8b4b0fcd) (w 0x42dc800b0056 0x31405d801e803b 0x7445280cb0fce 0x7600085b90016)) (q (w 0x81c0dd80270215 0x1e426a8ac303d2 0x2c01581c90ff2 0xc00085b9003a) (w 0x2c01580031696 0x49200ec0010b72 0x2b144d885a104f6 0x135400d8a230392)))) (q (q (q (w 0x135424f82eb0b72 0x7400580010b72 0x28b43a0401b8006 0x192421182090022) (w 0x2af429e81a9089e 0x4c1c18ac50626 0x16bc2e68017018e 0x7401c8aaf100e)) (q (w 0x42dc84d50006 0x33c59840138016 0x1f0c01c8aaf0026 0x5c00a86a30c1a) (w 0x75400085b909aa 0x4e00e800b0006 0x640e1867d053d 0x6b425f8b950bb2))) (q (q (w 0x5659a82e304ea 0x4440080790e75 0xf1400a834d084a 0x7400184d5002e) (w 0x2c2dc8aaf0026 0x2ec2fd40018002 0x2c00d80008017 0x6001801d0026)) (q (w 0xca001c4711501 0x1384475400b830e 0x8bc2b140118336 0x1b42009c4cf0992) (w 0x2b6c0d240158002 0x127c3824017852a 0x185c13d8b508033 0x43e3401b8392))))) (q (q (q (q (w 0x16c41b889d0803b 0x12e410a88f8803f 0x29b4277849f0362 0xa9a013c49f0362) (w 0x16c40e7818b0466 0x1a5c15589f4805f 0xad434b4031816e 0x127c2d880310b4a)) (q (w 0x9c0fe403184ea 0x120c0188007039e 0x85414c40078b62 0x2652013c1b10972) (w 0xc60da84390052 0x133c00981d10759 0x127c2d880311732 0xac2009c00704ea))) (q (q (w 0xebc14c81fd0836 0x12e41ba80290a6a 0x1600281b50872 0x8ac2ef8b15096d) (w 0xbc2b188cd0a62 0x74438284cb06e6 0x280413a85b1003e 0xd1425b401f893e)) (q (w 0xc4009801f0a62 0x4e0038275093e 0xa642a182d103f9 0x12e40148361004e) (w 0x6d421c80050976 0x13240c581d1068e 0x9d424f85b10996 0x23345aa4005800e)))) (q (q (q (w 0x17342ae8ac50122 0x127c5008013111a 0x1c12002c00504ea 0x127c2d881d112a6) (w 0x1400386d104ea 0x1613a849f0062 0x20f457289c70fb1 0x4e44a8004800f)) (q (w 0x9d4485879f134d 0x13b4009883c803f 0x492002c001000a 0x2e02009c5990baa) (w 0x401a402785aa 0xbe0c384b48053 0xc63d784e51071 0xbe2dc8001005e))) (q (q (w 0x384165885b0b6d 0xb2400b802f0002 0xac0e5887d0c2e 0x135400a806916ae) (w 0x444740158b72 0x71441240178b72 0x9c43b81fd03c6 0x9e400b81ad15c2)) (q (w 0x16e426a8001002a 0x1c45ab8016802b 0x25340714015802a 0x209200ac02f002a) (w 0x9e5b780178002 0x5b400d81a705f5 0x9c038802d0056 0x542dc84d50002))))))) (q (q (q (q (q (w 0x562dc80010062 0x400a80070b6d 0x1441240078b66 0x33c0128764802b) (w 0x9ec14f401b8f8e 0x12dc29a81fd05f6 0x13544398425069a 0x2e8a00dc0010036)) (q (w 0x10ac4b4807b04c2 0x16dc504801b0d7e 0x1044000801906ce 0x135401080050bca) (w 0x1c24f85b10b72 0x130c1308564800b 0x1400384111412 0x2822002c5b70002))) (q (q (w 0x1429a85b70aca 0x297a002c0070002 0x3c0068009068e 0x2a9442040099326) (w 0x16c401180090a66 0x10442dc84d50002 0x26002849f000e 0x2442085d30005)) (q (w 0x5c0008005000e 0xa402687648007 0x42b387dd129a 0x206426f87ae800b) (w 0x3645d85448013 0x153c007c7fd0fbd 0x240058b11001a 0x22006c41109aa)))) (q (q (q (w 0x1d140068a090016 0x1c2dc80010b6e 0x2102005c0170006 0x1354000826513fe) (w 0x5c00384110b72 0x4c56288fc801b 0x34007854f11d2 0x16e426a80010012)) (q (w 0x5c00180070822 0x18240028008801b 0x1c2dc8001001a 0xe2db800b0006) (w 0x440584e31071 0x16001819f0b72 0x1440584e90f5d 0x20942dc80010006))) (q (q (w 0x170c3d740038002 0x442c6889e800b 0x10dc57a8824800f 0xa544fd801e8013) (w 0x16ac3a280bb018a 0x24ba005c01d04ea 0xa9449e81bd145e 0x40407688250546)) (q (w 0x251435d86410cc6 0x16ac40c84e10016 0x1d14002880b00be 0x5400e82750012) (w 0x2994412400b803a 0x18140cd8006801b 0x2c065800d1032 0x202c0048745000a))))) (w 0xc41e400594a6 0x1000a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h42 h43 h44 h51 h58 h59 h62 h75 h81 h91 h92 h112 h122 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4107 u51 51),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1081 21),Z2043,(R Z3260 u128 128)⟩,⟨Z284,Z1288,(R u112 Z2462 112),Z3615⟩,⟨(R (R Z589 u28 28) u44 44),(R u91 Z1584 91),Z2685,Z3868⟩,⟨(R u112 Z818 112),Z1825,(R Z2907 u128 128),Z3981⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4150 u51 51),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1142 21),(R (R u42 (R Z2139 u41 41) 42) u44 44),Z3331⟩,⟨(R Z349 u69 69),(R (R u91 (R Z1390 u75 75) 91) u92 92),(R Z2537 u81 81),Z3663⟩,⟨Z648,Z1614,(R u101 (R u85 Z2736 85) 101),(R Z3911 u51 51)⟩,⟨Z903,(R u37 Z1875 37),(R u121 Z2943 121),Z4022⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4167 u62 62),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1191,(R u37 Z2284 37),Z3439⟩,⟨(R u42 Z469 42),Z1511,Z2626,Z3719⟩,⟨Z721,(R u37 (R u1 Z1672 1) 37),Z2802,Z3936⟩,⟨(R (R Z962 u27 27) u51 51),(R u101 Z1932 101),(R (R Z3102 u92 92) u122 122),Z4045⟩⟩,⟨⟨Z164,Z1223,(R u112 Z2371 112),Z3514⟩,⟨(R Z507 u106 106),Z1543,Z2663,Z3816⟩,⟨Z785,Z1757,Z2855,Z3957⟩,⟨(R Z1036 u92 92),(R u101 Z1986 101),(R Z3209 u122 122),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4111,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1104 85),(R u112 Z2048 112),Z3271⟩,⟨(R Z296 u69 69),(R (R Z1310 u28 28) u58 58),(R u112 Z2472 112),Z3620⟩,⟨(R Z613 u75 75),Z1588,Z2689,Z3881⟩,⟨(R u112 Z823 112),(R Z1844 u44 44),(R u57 Z2923 57),Z3993⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4154,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1159 85),(R u43 Z2188 43),Z3359⟩,⟨Z401,Z1447,Z2560,Z3680⟩,⟨(R Z669 u69 69),(R Z1629 u28 28),Z2753,Z3919⟩,⟨Z922,(R u101 Z1891 101),(R u121 Z3027 121),Z4029⟩⟩,⟨⟨Z148,Z1199,(R u101 Z2317 101),Z3454⟩,⟨(R u42 Z474 42),Z1527,Z2641,Z3742⟩,⟨Z745,(R u101 (R u65 Z1703 65) 101),Z2814,Z3940⟩,⟨(R u91 Z971 91),(R u101 Z1937 101),(R u57 Z3118 57),Z4049⟩⟩,⟨⟨Z177,Z1229,(R u43 Z2395 43),Z3525⟩,⟨(R Z511 u106 106),Z1547,Z2667,Z3827⟩,⟨Z794,(R u43 Z1770 43),Z2863,Z3961⟩,⟨(R Z1040 u92 92),(R u101 Z1996 101),Z3219,(R Z4089 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4142,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1109 85),(R u112 Z2054 112),Z3318⟩,⟨Z308,(R (R Z1314 u28 28) u58 58),(R u112 Z2483 112),Z3651⟩,⟨Z618,(R u91 Z1596 91),Z2693,Z3885⟩,⟨(R u21 (R u1 Z849 1) 21),Z1852,(R u121 Z2935 121),Z4009⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4159 u62 62),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1169 85),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3410⟩,⟨(R u1 Z408 1),(R u85 Z1482 85),(R Z2567 u58 58),Z3707⟩,⟨Z691,Z1634,Z2790,Z3925⟩,⟨Z927,(R u101 Z1896 101),(R u121 (R u91 Z3040 91) 121),Z4033⟩⟩,⟨⟨Z152,Z1213,(R u42 Z2336 42),Z3473⟩,⟨(R u42 Z479 42),Z1533,Z2645,Z3763⟩,⟨(R Z772 u75 75),(R u42 Z1726 42),Z2838,Z3946⟩,⟨(R u91 Z982 91),(R u37 Z1959 37),(R u121 Z3138 121),Z4071⟩⟩,⟨⟨Z183,(R u57 Z1242 57),(R u112 Z2411 112),Z3563⟩,⟨(R u43 Z525 43),Z1557,Z2677,Z3831⟩,⟨(R u112 Z807 112),Z1801,Z2884,Z3967⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2009,(R Z3232 u59 59),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4146 u62 62),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1129,(R u121 Z2109 121),Z3325⟩,⟨Z334,(R Z1339 u122 122),(R (R u112 Z2487 112) u128 128),Z3656⟩,⟨(R Z642 u5 5),Z1603,(R u37 (R u21 Z2710 21) 37),Z3900⟩,⟨Z897,Z1868,(R u121 Z2939 121),Z4017⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4163 u62 62),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1182,Z2269,Z3433⟩,⟨(R u65 Z450 65),(R u85 Z1493 85),(R Z2589 u122 122),Z3713⟩,⟨Z702,(R (R Z1657 u92 92) u128 128),Z2794,Z3932⟩,⟨(R Z932 u81 81),(R u37 Z1907 37),(R (R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59) u188 188),Z4038⟩⟩,⟨⟨Z158,Z1219,(R u112 Z2359 112),Z3505⟩,⟨Z496,Z1539,Z2659,Z3775⟩,⟨Z777,Z1735,Z2842,Z3953⟩,⟨(R Z1011 u28 28),(R u37 Z1971 37),Z3204,Z4075⟩⟩,⟨⟨Z187,(R u121 Z1271 121),(R u112 Z2418 112),Z3569⟩,⟨Z566,Z1569,Z2681,Z3837⟩,⟨(R u112 Z812 112),(R Z1817 u107 107),Z2892,Z3977⟩,⟨(R u85 Z1066 85),Z2030,(R Z3237 u59 59),(R Z4100 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4108,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1082 21),Z2044,(R Z3261 u128 128)⟩,⟨Z287,Z1293,(R u112 Z2465 112),Z3616⟩,⟨(R (R Z590 u28 28) u44 44),(R u91 Z1585 91),Z2686,Z3870⟩,⟨(R u112 Z819 112),(R Z1839 u44 44),(R Z2909 u128 128),Z3983⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4151 u51 51),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1154,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3339⟩,⟨(R Z352 u69 69),(R (R u91 (R Z1391 u75 75) 91) u92 92),Z2541,Z3665⟩,⟨Z654,Z1620,(R u101 (R u85 Z2742 85) 101),Z3915⟩,⟨Z906,(R u37 Z1879 37),(R u121 Z2944 121),Z4026⟩⟩,⟨⟨(R Z139 u75 75),Z1193,(R u37 Z2291 37),Z3443⟩,⟨Z471,Z1512,Z2627,Z3721⟩,⟨Z723,(R u37 (R u1 Z1678 1) 37),Z2803,Z3937⟩,⟨(R u91 Z967 91),(R u101 Z1933 101),(R (R (R Z3104 u92 92) u122 122) u128 128),Z4046⟩⟩,⟨⟨Z174,Z1224,Z2375,Z3515⟩,⟨(R Z508 u106 106),Z1544,Z2664,Z3823⟩,⟨Z788,(R Z1760 u106 106),Z2856,Z3958⟩,⟨(R Z1037 u92 92),(R u101 Z1987 101),(R (R Z3210 u122 122) u128 128),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4112 u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1106 85),Z2049,Z3273⟩,⟨(R Z298 u69 69),(R (R Z1311 u28 28) u58 58),(R u112 Z2474 112),Z3632⟩,⟨(R (R Z615 u75 75) u92 92),Z1589,Z2690,Z3882⟩,⟨(R u21 (R u1 Z836 1) 21),Z1845,(R u57 Z2925 57),Z4001⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4155,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1166 85),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3395⟩,⟨Z403,(R u85 Z1475 85),(R Z2562 u58 58),Z3690⟩,⟨(R Z670 u69 69),Z1630,Z2765,Z3920⟩,⟨Z923,(R u101 Z1892 101),(R u121 (R u91 Z3029 91) 121),Z4030⟩⟩,⟨⟨Z149,Z1200,(R u101 Z2320 101),Z3458⟩,⟨(R u42 Z475 42),Z1529,Z2642,Z3747⟩,⟨Z747,(R u101 (R u65 Z1704 65) 101),Z2815,Z3941⟩,⟨Z972,(R u101 Z1939 101),(R Z3129 u62 62),Z4065⟩⟩,⟨⟨Z180,Z1230,(R u43 Z2399 43),Z3536⟩,⟨(R u43 Z516 43),Z1550,Z2674,Z3828⟩,⟨(R Z799 u48 48),(R u43 Z1774 43),Z2874,Z3963⟩,⟨(R Z1041 u92 92),(R u101 Z1997 101),Z3221,(R Z4090 u51 51)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4143,Z35,Z35⟩,(R u85 Z1110 85),(R u112 Z2055 112),Z3319⟩,⟨Z309,(R (R Z1336 u92 92) u122 122),(R (R u112 Z2484 112) u128 128),Z3652⟩,⟨Z619,(R u91 Z1597 91),Z2694,Z3886⟩,⟨Z883,Z1865,(R u121 Z2936 121),Z4011⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4160,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1170 85),(R u112 Z2266 112),Z3424⟩,⟨(R Z429 u41 41),(R u85 Z1487 85),Z2580,Z3708⟩,⟨Z693,(R (R Z1654 u92 92) u128 128),Z2791,Z3926⟩,⟨Z928,(R u101 Z1901 101),Z3052,Z4035⟩⟩,⟨⟨Z154,Z1215,(R u42 Z2347 42),Z3495⟩,⟨Z486,Z1536,Z2646,Z3769⟩,⟨(R Z773 u75 75),(R u42 Z1727 42),Z2839,Z3947⟩,⟨(R Z985 u81 81),(R u37 Z1960 37),(R u121 Z3143 121),(R Z4072 u51 51)⟩⟩,⟨⟨Z184,(R u57 Z1245 57),(R u112 Z2412 112),Z3564⟩,⟨(R u43 Z530 43),Z1561,Z2678,Z3832⟩,⟨Z809,Z1810,Z2885,Z3969⟩,⟨(R u85 Z1060 85),Z2011,(R Z3233 u59 59),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4147,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1130 21),(R (R Z2112 u106 106) u107 107),Z3326⟩,⟨Z335,(R (R Z1340 u92 92) u122 122),Z2488,Z3658⟩,⟨(R Z644 u5 5),Z1606,(R u37 (R u21 Z2716 21) 37),Z3901⟩,⟨Z898,Z1869,(R u121 Z2940 121),Z4019⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4164,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1187,(R (R Z2273 u106 106) u107 107),Z3434⟩,⟨Z459,Z1496,(R Z2591 u122 122),Z3715⟩,⟨Z710,(R (R Z1658 u92 92) u128 128),Z2796,(R Z3933 u51 51)⟩,⟨(R Z934 u81 81),(R u37 Z1908 37),(R (R Z3099 u122 122) u128 128),Z4042⟩⟩,⟨⟨Z159,Z1220,Z2365,Z3508⟩,⟨Z497,Z1540,Z2660,Z3776⟩,⟨Z778,Z1750,Z2849,(R Z3954 u51 51)⟩,⟨(R Z1013 u28 28),(R u37 Z1972 37),(R (R Z3205 u122 122) u128 128),Z4076⟩⟩,⟨⟨Z258,(R u121 (R u91 Z1274 91) 121),Z2424,Z3570⟩,⟨Z570,(R u91 Z1580 91),Z2682,Z3854⟩,⟨(R u112 Z813 112),Z1818,Z2897,Z3978⟩,⟨(R u85 Z1068 85),(R Z2032 u48 48),Z3257,Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4109,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1084 21),(R u112 Z2045 112),(R Z3262 u128 128)⟩,⟨Z288,Z1294,(R u112 Z2468 112),Z3618⟩,⟨(R (R Z591 u28 28) u44 44),(R u91 Z1586 91),Z2687,Z3875⟩,⟨(R u112 Z821 112),(R Z1842 u44 44),(R Z2910 u128 128),Z3987⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4152 u51 51) u62 62),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1156 85),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3341⟩,⟨Z365,(R (R u91 (R Z1392 u75 75) 91) u92 92),Z2551,Z3668⟩,⟨Z656,(R Z1627 u28 28),(R u101 (R u85 Z2745 85) 101),Z3917⟩,⟨Z920,(R u37 (R Z1888 u5 5) 37),(R (R u121 Z2945 121) u122 122),(R Z4027 u51 51)⟩⟩,⟨⟨Z141,Z1195,(R u101 Z2304 101),Z3445⟩,⟨(R u42 Z472 42),Z1514,Z2630,Z3722⟩,⟨Z724,(R u101 (R u65 Z1692 65) 101),Z2804,(R Z3938 u62 62)⟩,⟨Z969,(R u101 Z1934 101),Z3105,Z4047⟩⟩,⟨⟨Z175,Z1226,Z2382,Z3521⟩,⟨(R Z509 u106 106),Z1545,Z2665,Z3825⟩,⟨Z789,(R Z1763 u106 106),Z2858,(R Z3959 u62 62)⟩,⟨Z1038,(R u101 Z1988 101),Z3211,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4113,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1107 85),(R u112 Z2051 112),Z3282⟩,⟨Z300,(R (R Z1312 u28 28) u58 58),(R u112 Z2476 112),Z3635⟩,⟨(R (R Z616 u75 75) u92 92),(R u91 Z1591 91),Z2691,Z3883⟩,⟨(R u21 (R u1 Z842 1) 21),Z1848,(R u57 Z2927 57),(R Z4003 u51 51)⟩⟩,⟨⟨⟨Z87,Z4156,Z87,Z87⟩,(R u85 Z1167 85),(R (R u43 (R Z2192 u41 41) 43) u44 44),Z3401⟩,⟨Z404,(R u85 Z1478 85),(R Z2563 u58 58),Z3694⟩,⟨Z671,(R Z1631 u28 28),Z2766,Z3922⟩,⟨Z924,(R u101 Z1894 101),(R u121 Z3036 121),Z4031⟩⟩,⟨⟨Z150,Z1201,Z2325,Z3463⟩,⟨(R u42 Z477 42),Z1530,Z2643,Z3749⟩,⟨Z749,Z1712,(R Z2829 u51 51),Z3943⟩,⟨(R u91 Z979 91),(R u101 Z1941 101),(R u121 Z3132 121),Z4066⟩⟩,⟨⟨Z181,Z1232,(R u43 Z2400 43),Z3540⟩,⟨(R u43 Z519 43),Z1553,Z2675,Z3829⟩,⟨Z804,(R Z1788 u51 51),Z2881,Z3964⟩,⟨(R u21 Z1044 21),(R u101 Z1998 101),Z3227,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4144,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1111 85),Z2056,Z3321⟩,⟨Z331,(R (R Z1337 u92 92) u122 122),(R (R u112 Z2485 112) u128 128),Z3653⟩,⟨Z621,(R u91 Z1598 91),Z2696,Z3895⟩,⟨Z894,Z1866,(R u121 Z2937 121),(R Z4013 u62 62)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4161,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1171 85),(R u112 Z2267 112),Z3428⟩,⟨(R u65 Z437 65),(R u85 Z1488 85),Z2586,Z3710⟩,⟨Z694,(R (R Z1655 u92 92) u128 128),Z2792,Z3927⟩,⟨Z929,(R u101 (R Z1904 u69 69) 101),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u188 188),Z4036⟩⟩,⟨⟨Z155,Z1216,(R (R Z2353 u48 48) u62 62),Z3500⟩,⟨Z488,Z1537,Z2647,Z3773⟩,⟨(R Z775 u75 75),(R u42 Z1729 42),Z2840,Z3948⟩,⟨Z989,(R u37 Z1969 37),(R u121 Z3144 121),Z4073⟩⟩,⟨⟨Z185,(R u121 (R u91 Z1265 91) 121),(R u112 Z2416 112),Z3566⟩,⟨(R Z533 u27 27),Z1562,Z2679,Z3833⟩,⟨(R u112 Z810 112),(R Z1813 u107 107),Z2886,Z3973⟩,⟨(R u85 Z1062 85),Z2017,(R Z3234 u59 59),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z4148 u51 51),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1131 21),(R u42 Z2135 42),Z3327⟩,⟨Z343,(R (R u91 (R Z1388 u75 75) 91) u92 92),(R Z2511 u51 51),Z3660⟩,⟨Z645,Z1608,(R u37 (R u21 Z2719 21) 37),Z3906⟩,⟨Z899,Z1870,(R u121 Z2941 121),Z4020⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4165 u62 62),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1189,Z2276,Z3436⟩,⟨(R u42 Z463 42),Z1500,(R Z2592 u122 122),Z3716⟩,⟨Z719,Z1659,Z2797,Z3934⟩,⟨Z936,(R u37 Z1910 37),(R (R (R Z3100 u92 92) u122 122) u128 128),(R Z4043 u51 51)⟩⟩,⟨⟨Z160,Z1221,(R u112 Z2369 112),Z3509⟩,⟨Z499,Z1541,Z2661,Z3780⟩,⟨Z780,Z1751,Z2850,Z3955⟩,⟨(R Z1014 u28 28),Z1983,(R (R Z3206 u122 122) u128 128),(R Z4077 u62 62)⟩⟩,⟨⟨Z261,(R u121 (R u91 Z1277 91) 121),Z2428,Z3613⟩,⟨(R Z587 u44 44),Z1582,Z2683,Z3861⟩,⟨Z815,Z1819,Z2898,(R Z3979 u62 62)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z2033 u48 48),(R Z3258 u128 128),Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4110,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1103 85),(R u112 Z2046 112),Z3269⟩,⟨Z290,Z1305,(R u112 Z2470 112),Z3619⟩,⟨(R (R Z612 u75 75) u92 92),Z1587,Z2688,Z3880⟩,⟨(R u112 Z822 112),(R Z1843 u44 44),(R Z2911 u128 128),Z3990⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4153 u51 51),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1157 85),(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3352⟩,⟨Z379,(R u91 (R Z1393 u75 75) 91),Z2557,Z3670⟩,⟨Z660,(R Z1628 u28 28),(R u101 (R u85 Z2746 85) 101),Z3918⟩,⟨Z921,(R u101 Z1889 101),(R u121 Z3026 121),Z4028⟩⟩,⟨⟨Z146,Z1197,(R u101 Z2313 101),Z3447⟩,⟨Z473,Z1517,Z2637,Z3724⟩,⟨Z731,(R u101 (R u65 Z1698 65) 101),Z2806,Z3939⟩,⟨(R u91 Z970 91),(R u101 Z1936 101),(R u57 Z3117 57),(R Z4048 u62 62)⟩⟩,⟨⟨Z176,Z1228,(R u43 Z2394 43),Z3524⟩,⟨(R Z510 u106 106),Z1546,Z2666,Z3826⟩,⟨Z791,Z1765,Z2859,Z3960⟩,⟨(R Z1039 u92 92),(R u101 Z1995 101),Z3214,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4141 u51 51),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1108 85),(R u112 Z2052 112),Z3317⟩,⟨Z305,(R Z1313 u58 58),(R (R u112 Z2482 112) u128 128),Z3637⟩,⟨(R Z617 u92 92),(R u91 Z1592 91),Z2692,Z3884⟩,⟨(R u21 (R u1 Z847 1) 21),Z1849,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z4006⟩⟩,⟨⟨⟨Z88,Z4157,Z88,Z88⟩,(R u85 Z1168 85),(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3408⟩,⟨Z405,(R u85 Z1481 85),(R Z2565 u58 58),Z3696⟩,⟨Z678,(R Z1632 u28 28),(R Z2778 u62 62),Z3923⟩,⟨Z925,(R u101 Z1895 101),(R u121 (R u91 Z3038 91) 121),(R Z4032 u62 62)⟩⟩,⟨⟨Z151,Z1202,Z2329,Z3467⟩,⟨(R u42 Z478 42),Z1532,Z2644,Z3756⟩,⟨(R Z771 u75 75),(R u42 Z1723 42),Z2837,Z3944⟩,⟨(R u91 Z980 91),Z1958,(R u121 Z3137 121),Z4067⟩⟩,⟨⟨Z182,Z1235,(R u43 Z2401 43),Z3543⟩,⟨(R u43 Z521 43),Z1556,Z2676,Z3830⟩,⟨Z805,Z1797,Z2882,Z3966⟩,⟨(R u21 Z1053 21),(R u101 Z2000 101),Z3231,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4145,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1112 85),(R u112 Z2057 112),Z3322⟩,⟨Z333,(R (R Z1338 u92 92) u122 122),(R (R u112 Z2486 112) u128 128),Z3654⟩,⟨Z622,Z1599,Z2699,Z3896⟩,⟨Z896,Z1867,(R u121 Z2938 121),Z4015⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4162,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1180,(R u112 Z2268 112),Z3432⟩,⟨(R u65 Z441 65),(R u85 Z1490 85),(R Z2588 u122 122),Z3712⟩,⟨Z697,(R Z1656 u128 128),Z2793,Z3928⟩,⟨(R Z930 u81 81),(R u37 Z1906 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u188 188),Z4037⟩⟩,⟨⟨Z156,Z1217,(R u112 Z2358 112),Z3501⟩,⟨Z491,Z1538,Z2658,Z3774⟩,⟨(R Z776 u75 75),(R u42 Z1732 42),Z2841,Z3949⟩,⟨Z1005,(R u37 Z1970 37),Z3194,Z4074⟩⟩,⟨⟨Z186,(R u121 Z1268 121),(R u112 Z2417 112),Z3568⟩,⟨Z565,Z1563,Z2680,Z3835⟩,⟨Z811,(R Z1815 u107 107),Z2889,(R Z3974 u51 51)⟩,⟨(R u85 Z1064 85),Z2023,(R Z3236 u59 59),(R Z4099 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z4149 u51 51),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1133 21),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3328⟩,⟨Z346,(R (R u91 Z1389 91) u92 92),(R u121 Z2516 121),Z3661⟩,⟨Z647,Z1609,(R u37 (R u21 Z2720 21) 37),Z3910⟩,⟨Z901,(R u37 Z1873 37),(R u121 Z2942 121),Z4021⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4166,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1190,(R u37 Z2278 37),Z3437⟩,⟨Z465,Z1501,(R Z2593 u122 122),Z3718⟩,⟨Z720,(R u37 (R u1 Z1666 1) 37),Z2799,Z3935⟩,⟨(R (R Z960 u27 27) u51 51),(R u37 Z1913 37),(R (R (R Z3101 u92 92) u122 122) u128 128),Z4044⟩⟩,⟨⟨Z161,Z1222,(R u112 Z2370 112),Z3512⟩,⟨Z502,Z1542,Z2662,Z3783⟩,⟨Z783,Z1754,Z2851,Z3956⟩,⟨(R Z1015 u28 28),(R u101 Z1985 101),(R (R Z3207 u122 122) u128 128),Z4078⟩⟩,⟨⟨Z262,(R u121 Z1280 121),(R Z2434 u107 107),Z3614⟩,⟨(R (R Z588 u28 28) u44 44),Z1583,Z2684,Z3866⟩,⟨(R u112 Z816 112),Z1822,(R Z2906 u128 128),Z3980⟩,⟨Z1076,(R u112 Z2042 112),(R Z3259 u128 128),Z4106⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
