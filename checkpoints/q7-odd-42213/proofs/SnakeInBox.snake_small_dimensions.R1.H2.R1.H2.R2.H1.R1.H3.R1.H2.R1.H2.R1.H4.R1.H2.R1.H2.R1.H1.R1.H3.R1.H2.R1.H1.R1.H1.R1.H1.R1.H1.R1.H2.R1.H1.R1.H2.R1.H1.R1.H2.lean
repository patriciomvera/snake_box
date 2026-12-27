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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087408144) (lf 57349) (lf 57349)) (lf 55528894341157) (lf 106115489988768) (lf 8855486620552901755048)) (node (node (lf 92919001325701) (lf 109962437656616) (lf 92919001325701) (lf 92919001325701)) (lf 3020201997) (lf 1695949) (lf 1007715)) (node (node (lf 1946329093) (lf 1884267) (lf 1946329093) (lf 1946329093)) (lf 8855301943827497320616) (lf 119860928987282) (lf 3162371)) (node (lf 3394471143134332092428) (lf 139101174472891) (lf 15504023779) (lf 3309885))) (node (node (node (lf 2483200005) (lf 13087473688) (lf 2483200005) (lf 2483200005)) (lf 1368103) (lf 125907840344261) (lf 13429720636300764741676)) (node (node (lf 918828891648401540) (lf 15772057652) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288719375) (lf 14832771277) (lf 16712130791)) (node (node (lf 17044108140563) (lf 139654083887216) (lf 17044108140563) (lf 17044108140563)) (lf 29140480991253) (lf 8255152219) (lf 3211535)) (node (lf 122608365592719) (lf 9298010295745849426076) (lf 1062975421309026468) (lf 3162443))) (node (node (node (lf 4764803079) (lf 13087506460) (lf 4764803079) (lf 4764803079)) (lf 468400752277372964) (lf 1035941177349128326) (lf 13503584176538449985582)) (node (node (lf 26939175854089) (lf 13422362691) (lf 26939175854089) (lf 26939175854089)) (lf 8781505959783715618958) (lf 4058707078566841466894) (lf 17114833147)) (node (lf 87971199090824) (lf 135252682358950) (lf 139103053766813) (lf 3178785)) (node (lf 10625612834976808796184) (lf 12953575583) (lf 1908841) (lf 3211615))) (node (node (node (lf 40134925950981) (lf 125354929586206) (lf 40134925950981) (lf 40134925950981)) (lf 483375) (lf 119311039013061) (lf 4722875450107926216784)) (node (node (lf 3422740499) (lf 17047249022) (lf 3422740499) (lf 3422740499)) (lf 91882494649641645491191824) (lf 12396716465226540220432) (lf 576530579479969886)) (node (lf 120409073901723) (lf 16845889723) (lf 17114587295) (lf 3162411)) (node (lf 12953329821) (lf 70922862567473) (lf 132506789404873) (lf 3309935)))) (node (node (node (node (lf 9518817198302440767492) (lf 9664552976) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517413531813) (lf 811075) (lf 893035)) (node (node (lf 110511187435657) (lf 15771959336) (lf 110511187435657) (lf 110511187435657)) (lf 12685025453) (lf 1794255) (lf 2056439)) (node (node (lf 86321931657363) (lf 2064614) (lf 86321931657363) (lf 86321931657363)) (lf 3959857203) (lf 557076) (lf 3252619)) (node (lf 8117288054694580748428) (lf 106115557138605) (lf 59930162520101) (lf 3244351))) (node (node (node (lf 10000343173) (lf 10201423896) (lf 10000343173) (lf 10000343173)) (lf 127005338443943) (lf 918844288368394372) (lf 139104396091597)) (node (node (lf 9961593105863934074886) (lf 139650057355316) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7449468967) (lf 15906611405) (lf 2023655)) (node (lf 2080563219) (lf 29140413874196) (lf 549490837760466970) (lf 3178773)) (node (lf 999903581619609742) (lf 35738356146207) (lf 131407277777095) (lf 3293515))) (node (node (node (lf 4765048839) (lf 10469859356) (lf 4765048839) (lf 4765048839)) (lf 97318121824421) (lf 44535120453641) (lf 140203907735759)) (node (node (lf 2951695233922430500872) (lf 1884227) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 62125695688745) (lf 14027448463) (lf 17114816699)) (node (lf 118757994471560) (lf 8254890043) (lf 139103053652125) (lf 3326241)) (node (lf 88521357631633) (lf 140200686117023) (lf 66527500738633) (lf 3228003))) (node (node (node (lf 40134926082057) (lf 131951999451166) (lf 40134926082057) (lf 40134926082057)) (lf 1433773) (lf 7969930299079227113608) (lf 4722875449008145956912)) (node (node (lf 14161191059) (lf 15772221512) (lf 14161191059) (lf 14161191059)) (lf 132504104607919) (lf 16174948559) (lf 572024230268092478)) (node (lf 33537051025429) (lf 1548349) (lf 14967054497) (lf 3309867)) (node (lf 12953329809) (lf 576496490592567344) (lf 128108608430249) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 16912613392) (lf 1204359) (lf 1204359)) (lf 125906229469349) (lf 1859779) (lf 1941739)) (node (node (lf 24740957921293) (lf 139649252048936) (lf 24740957921293) (lf 24740957921293)) (lf 11611185293) (lf 1679437) (lf 2056419)) (node (node (lf 99516339658901) (lf 16643981419) (lf 99516339658901) (lf 99516339658901)) (lf 12550840499) (lf 573462) (lf 3326211)) (node (lf 1302559) (lf 139101174472877) (lf 486445941139456068) (lf 3260741))) (node (node (node (lf 11074117765) (lf 16912678936) (lf 11074117765) (lf 11074117765)) (lf 11745419399) (lf 5302198343) (lf 139104127590573)) (node (node (lf 113809185431687) (lf 125357211287616) (lf 113809185431687) (lf 113809185431687)) (lf 12819243183) (lf 5436465223) (lf 16712122584)) (node (lf 18143619768341) (lf 99517749035156) (lf 14698569883) (lf 3211543)) (node (lf 35736342749213) (lf 69823216607263) (lf 135805726941383) (lf 3293521))) (node (node (node (lf 13356032135) (lf 16912711708) (lf 13356032135) (lf 13356032135)) (lf 1044931881915957412) (lf 468418346611163144) (lf 140203773452463)) (node (node (lf 114910844559497) (lf 1925315) (lf 114910844559497) (lf 114910844559497)) (lf 26941055115281) (lf 16040845519) (lf 139105000063196)) (node (lf 50029859676187) (lf 3959840795) (lf 8523604047) (lf 3309861)) (node (lf 106113677910169) (lf 17114325167) (lf 66528037642281) (lf 3195245))) (node (node (node (lf 79791760605869319544422404) (lf 12080021539) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 1925295) (lf 8560262142083443753096) (lf 132507057856721)) (node (node (lf 1677893651) (lf 139651399532616) (lf 1677893651) (lf 1677893651)) (lf 132503030833321) (lf 16174948557) (lf 1148555359906676926)) (node (lf 51129505521685) (lf 35738221977645) (lf 122060556402896) (lf 3227955)) (node (lf 417827) (lf 576496490458251296) (lf 136904835899593) (lf 3342721)))) (node (node (node (node (lf 1089541) (lf 92369177608216) (lf 1089541) (lf 1089541)) (lf 125906229436549) (lf 4899512325) (lf 1941613)) (node (node (lf 86321394720901) (lf 109963242962996) (lf 86321394720901) (lf 86321394720901)) (lf 15906218125) (lf 6241755205) (lf 1859763)) (node (node (lf 810733705035423890) (lf 17046683755) (lf 810733705035423890) (lf 810733705035423890)) (lf 12550824083) (lf 136903761928345) (lf 3326217)) (node (lf 34636696870935) (lf 139100905971869) (lf 130307766132901) (lf 3211591))) (node (node (node (lf 7231862348606289805445) (lf 92369446043676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1384489) (lf 127007083520135) (lf 1957999)) (node (node (lf 113811198828687) (lf 131954281152576) (lf 113811198828687) (lf 113811198828687)) (lf 16040452263) (lf 7449731143) (lf 8523833435)) (node (lf 17593863946260) (lf 135252682358950) (lf 6241755165) (lf 3326231)) (node (lf 35736342732825) (lf 12953575611) (lf 8781695141208057757862) (lf 3244381))) (node (node (node (lf 22541666164743) (lf 105563719991326) (lf 22541666164743) (lf 22541666164743)) (lf 1044931881915941000) (lf 110514274869385) (lf 9372022478413690945710)) (node (node (lf 7674638256168252833928) (lf 16644595832) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416572945) (lf 1712209) (lf 139104060407996)) (node (lf 87421711769747) (lf 12685107379) (lf 17114587355) (lf 3227943)) (node (lf 12953329823) (lf 35738356260913) (lf 136904835916005) (lf 3211631))) (node (node (node (lf 110511187370119) (lf 98967321215016) (lf 110511187370119) (lf 110511187370119)) (lf 3288703013) (lf 745551) (lf 8892402629997261095088)) (node (node (lf 1946361877) (lf 131956697071716) (lf 1946361877) (lf 1946361877)) (lf 106114751733905) (lf 132505178546321) (lf 70927023808577)) (node (lf 51131384569869) (lf 11658630518499585654812) (lf 122060287901856) (lf 3178813)) (node (lf 55528357437477) (lf 106115624304816) (lf 136905372803241) (lf 92368640737296))))) (node (node (node (node (node (lf 155653) (lf 109960827043856) (lf 155653) (lf 155653)) (lf 55528894275589) (lf 1597507) (lf 9150666052579047833768)) (node (node (lf 110511187370117) (lf 125355600674856) (lf 110511187370117) (lf 110511187370117)) (lf 7315234853) (lf 1794253) (lf 1007667)) (node (node (lf 3557007381) (lf 1925350) (lf 3557007381) (lf 3557007381)) (lf 8855234388183685070992) (lf 6241689621) (lf 3187075)) (node (lf 86322065875085) (lf 103916399665309) (lf 1053968771944571074) (lf 3326269))) (node (node (node (lf 4630683653) (lf 109961363914776) (lf 4630683653) (lf 4630683653)) (lf 1324080283297005574) (lf 112713432342661) (lf 139104396091621)) (node (node (lf 918828892453707908) (lf 131953475846196) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449485359) (lf 15906513101) (lf 2040055)) (node (node (lf 1677910035) (lf 16913465464) (lf 1677910035) (lf 1677910035)) (lf 33538661720085) (lf 6241869851) (lf 3244303)) (node (lf 855771900802187406) (lf 1564735) (lf 1062977070777794724) (lf 3195211))) (node (node (node (lf 4764852231) (lf 109961632350236) (lf 4764852231) (lf 4764852231)) (lf 468396903785332744) (lf 1646665) (lf 140203907735783)) (node (node (lf 26939175837705) (lf 13423370312) (lf 26939175837705) (lf 26939175837705)) (lf 1450033) (lf 14027448519) (lf 16980599003)) (node (lf 972865490711117960) (lf 1531963) (lf 16980353229) (lf 3211553)) (node (lf 10625612834976808796176) (lf 17114341567) (lf 66528037642341) (lf 3318163))) (node (node (node (lf 22541666230281) (lf 15436333086) (lf 22541666230281) (lf 22541666230281)) (lf 876591) (lf 128107668971721) (lf 4722875450107926216752)) (node (node (lf 225194276496244755) (lf 125357748158536) (lf 225194276496244755) (lf 225194276496244755)) (lf 106114751783081) (lf 14027448521) (lf 576530579479969854)) (node (lf 120409073868947) (lf 12550824091) (lf 1144036915530023070) (lf 3195179)) (node (lf 106113677861009) (lf 70922862567457) (lf 132506789404841) (lf 3342703)))) (node (node (node (node (lf 1106053) (lf 15771762704) (lf 1106053) (lf 1106053)) (lf 95119098552453) (lf 1614019) (lf 909419)) (node (node (lf 110512261177481) (lf 131952670539816) (lf 110512261177481) (lf 110512261177481)) (lf 11879686285) (lf 1925327) (lf 2023651)) (node (node (lf 99516071190675) (lf 17047535742) (lf 99516071190675) (lf 99516071190675)) (lf 3557187603) (lf 6375923735) (lf 3260675)) (node (lf 8117414157133615939732) (lf 106115557138589) (lf 55531981545509) (lf 3350935))) (node (node (node (lf 11074084997) (lf 15771828248) (lf 11074084997) (lf 11074084997)) (lf 11342766215) (lf 1026930679425286276) (lf 139104396091565)) (node (node (lf 9961593105864873598982) (lf 12885450816) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 7449600047) (lf 14832738445) (lf 2039929)) (node (lf 2080563207) (lf 32988905898004) (lf 14967087323) (lf 3227925)) (node (lf 999903581552459918) (lf 69823350956079) (lf 131407277777063) (lf 3342667))) (node (node (node (lf 11208302727) (lf 15771861020) (lf 11208302727) (lf 11208302727)) (lf 92919941079177) (lf 44535120437257) (lf 140203907735727)) (node (node (lf 2951695242168969052172) (lf 1884355) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 35737416622097) (lf 14966972615) (lf 16846119099)) (node (lf 972865490711117960) (lf 4228341811) (lf 1826911) (lf 3178789)) (node (lf 106113677910173) (lf 12819325087) (lf 66527500738601) (lf 3309923))) (node (node (node (lf 79790579942186610048679940) (lf 136350046027806) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1532077) (lf 8560226109437932765320) (lf 132507192107241)) (node (node (lf 14161240211) (lf 131954818023496) (lf 14161240211) (lf 14161240211)) (lf 132503030849681) (lf 14027448465) (lf 1148555360443678942)) (node (lf 51129237069845) (lf 35738222026805) (lf 14966988961) (lf 3326251)) (node (lf 7084274890716363292816) (lf 576496490592567328) (lf 136905372803301) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 139647641436176) (lf 1597575) (lf 1597575)) (lf 125905424130181) (lf 1613893) (lf 1958123)) (node (node (lf 42333143965709) (lf 105565196386356) (lf 42333143965709) (lf 42333143965709)) (lf 15906218149) (lf 5436448837) (lf 2056403)) (node (node (lf 99516071190661) (lf 16644923512) (lf 99516071190661) (lf 99516071190661)) (lf 12148170899) (lf 16711885001) (lf 3350935)) (node (lf 18144022421519) (lf 139101174472861) (lf 486445941139456036) (lf 3293509))) (node (node (node (lf 11074183301) (lf 139648178307096) (lf 11074183301) (lf 11074183301)) (lf 15503581351) (lf 4899528711) (lf 139104127393965)) (node (node (lf 96217938927759) (lf 15436611648) (lf 96217938927759) (lf 96217938927759)) (lf 16040468655) (lf 6376005711) (lf 136905708339416)) (node (lf 13745439023113) (lf 846776247694688404) (lf 9224371956933029675162) (lf 3227927)) (node (lf 35736342749209) (lf 11732417495893935505438) (lf 131407143297191) (lf 3342673))) (node (node (node (lf 891803995215036551) (lf 139648446742556) (lf 891803995215036551) (lf 891803995215036551)) (lf 8560081976655523119240) (lf 468418346611146760) (lf 131407143362735)) (node (node (lf 7674566190327676371080) (lf 16107044931) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695672361) (lf 14966972559) (lf 139105000063164)) (node (lf 10404368998033204142098) (lf 8254873627) (lf 6375989279) (lf 3326245)) (node (lf 10805829785) (lf 17114325151) (lf 62129453998121) (lf 3244397))) (node (node (node (lf 84122371432583) (lf 1884195) (lf 84122371432583) (lf 84122371432583)) (lf 1925307) (lf 647245) (lf 132507057856689)) (node (node (lf 1946329107) (lf 15436906596) (lf 1946329107) (lf 1946329107)) (lf 106114751766673) (lf 14027432081) (lf 1148553160883421374)) (node (lf 51131384602653) (lf 35738221977629) (lf 999920078052524192) (lf 3277107)) (node (lf 811043) (lf 106115691421873) (lf 136904835899561) (lf 83572547584016)))) (node (node (node (node (lf 1409359877) (lf 98966247473176) (lf 1409359877) (lf 1409359877)) (lf 810742502202318980) (lf 6778626117) (lf 62129722662989)) (node (node (lf 95118293082253) (lf 125356405981236) (lf 95118293082253) (lf 95118293082253)) (lf 1433647) (lf 7315497029) (lf 1728691)) (node (node (lf 810731505810817156) (lf 17047576702) (lf 810731505810817156) (lf 810731505810817156)) (lf 1482805) (lf 136354006106264) (lf 3178765)) (node (lf 52231030431767) (lf 139100905906333) (lf 1062977070778040516) (lf 3227975))) (node (node (node (lf 1105927) (lf 98966515908636) (lf 1105927) (lf 1105927)) (lf 26940786663461) (lf 127007486173319) (lf 69826572574799)) (node (node (lf 927837190414786694) (lf 136352327729216) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226767) (lf 5302181903) (lf 8523833403)) (node (lf 13745371906056) (lf 16510337202) (lf 1567303803656044572) (lf 3244315)) (node (lf 35736342732817) (lf 106115691405471) (lf 9076843046387410583718) (lf 3277149))) (node (node (node (lf 40134925950983) (lf 10603749406) (lf 40134925950983) (lf 40134925950983)) (lf 385069) (lf 119311039013063) (lf 1974385)) (node (node (lf 1204243) (lf 2064451) (lf 1204243) (lf 1204243)) (lf 62126769446953) (lf 62127843434569) (lf 2089087)) (node (lf 102815008792731) (lf 12685107355) (lf 14967070879) (lf 3260711)) (node (lf 106113677893785) (lf 35738356260897) (lf 128108608659657) (lf 3244399))) (node (node (node (lf 110512261111943) (lf 105564391079976) (lf 110512261111943) (lf 110512261111943)) (lf 4094042157) (lf 876623) (lf 1085498367919390896)) (node (node (lf 29138736029701) (lf 136354743648356) (lf 29138736029701) (lf 29138736029701)) (lf 132504104607913) (lf 16174948497) (lf 70927023743041)) (node (lf 2213753419977885646860) (lf 11658617006051033448476) (lf 120960776274080) (lf 3195197)) (node (lf 29139809902597) (lf 106115624304800) (lf 132506789159081) (lf 98965710602256))))) (node (node (node (node (node (lf 548869) (lf 125353990062096) (lf 548869) (lf 548869)) (lf 88255274378863047984037892) (lf 565315) (lf 9150666052578913616040)) (node (node (lf 110512261111941) (lf 15436415016) (lf 110512261111941) (lf 110512261111941)) (lf 7315365933) (lf 1925325) (lf 811059)) (node (node (lf 3556941829) (lf 16108011632) (lf 3556941829) (lf 3556941829)) (lf 8855301943827497320592) (lf 753732) (lf 3195139)) (node (lf 121506840682645) (lf 139100906021045) (lf 1876069) (lf 3162431))) (node (node (node (lf 4630814725) (lf 125354526933016) (lf 4630814725) (lf 4630814725)) (lf 1324083581831888902) (lf 125907571875973) (lf 132507057823949)) (node (node (lf 25840603766799) (lf 136351522422836) (lf 25840603766799) (lf 25840603766799)) (lf 4228243495) (lf 14832738501) (lf 17114783975)) (node (node (lf 2080579607) (lf 139654620758136) (lf 2080579607) (lf 2080579607)) (lf 32988906012708) (lf 8255168603) (lf 3293455)) (node (lf 999887088878043278) (lf 35738356244511) (lf 131407277777123) (lf 3244363))) (node (node (node (lf 2617434119) (lf 125354795368476) (lf 2617434119) (lf 2617434119)) (lf 468400752277372936) (lf 44535120453701) (lf 132507192058063)) (node (node (lf 26940249612297) (lf 15301640259) (lf 26940249612297) (lf 26940249612297)) (lf 35737416622121) (lf 14966989007) (lf 16980598971)) (node (lf 118757994471572) (lf 4228358203) (lf 14832738461) (lf 3244321)) (node (lf 10625612834976674545680) (lf 106115691307167) (lf 62129454227529) (lf 3342687))) (node (node (node (lf 40133852274697) (lf 10604077086) (lf 40133852274697) (lf 40133852274697)) (lf 876603) (lf 128107668906121) (lf 4169459615997977296944)) (node (node (lf 10403094675) (lf 15436677192) (lf 10403094675) (lf 10403094675)) (lf 132503030849705) (lf 132505178595529) (lf 576530579479838782)) (node (lf 981886983952621714) (lf 16845856923) (lf 14967087321) (lf 3244331)) (node (lf 10805780625) (lf 70922862469153) (lf 136904835915977) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 131951059927056) (lf 1204357) (lf 1204357)) (lf 125905692598437) (lf 1630403) (lf 876643)) (node (node (lf 110512261243017) (lf 136350717116456) (lf 110512261243017) (lf 110512261243017)) (lf 15906250925) (lf 1925339) (lf 2023635)) (node (node (lf 99516339626131) (lf 16107044971) (lf 99516339626131) (lf 99516339626131)) (lf 11289668610479358230546) (lf 770118) (lf 3293443)) (node (lf 8117414157133615939724) (lf 139101174472885) (lf 57731139018789) (lf 3178821))) (node (node (node (lf 13221568645) (lf 131951596797976) (lf 13221568645) (lf 13221568645)) (lf 15503532199) (lf 1026932878448541828) (lf 132507057627309)) (node (node (lf 87420906365063) (lf 13087801408) (lf 87420906365063) (lf 87420906365063)) (lf 4058562945784431820814) (lf 15906480269) (lf 136905708339416)) (node (lf 10256524826167014998022) (lf 103366241173668) (lf 14832853203) (lf 3326229)) (node (lf 1318945) (lf 69823350956063) (lf 135805324288167) (lf 3178833))) (node (node (node (lf 13355786375) (lf 131951865233436) (lf 13355786375) (lf 13355786375)) (lf 128104984289447) (lf 468418346611163204) (lf 132507191861423)) (node (node (lf 2951695242168969052168) (lf 876611) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 62126769446959) (lf 16040714439) (lf 139105067049149)) (node (lf 17044376608787) (lf 4228341787) (lf 8523604059) (lf 3227941)) (node (lf 10805829789) (lf 17114325179) (lf 57731139051561) (lf 3342691))) (node (node (node (lf 79791760533807327459983364) (lf 16912728094) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1925293) (lf 8560262138234951729288) (lf 132507192107217)) (node (node (lf 945853788618653843) (lf 136352864600136) (lf 945853788618653843) (lf 945853788618653843)) (lf 106114751766697) (lf 14027432137) (lf 1148555360443678910)) (node (lf 51131384569883) (lf 35738222026781) (lf 14832836769) (lf 3244337)) (node (lf 303139) (lf 4722659250934311682080) (lf 132506789388489) (lf 3309947)))) (node (node (node (node (lf 1597587) (lf 85772107743256) (lf 1597587) (lf 1597587)) (lf 125906229502117) (lf 5167980613) (lf 1925347)) (node (node (lf 9887797121270329483268) (lf 12080144436) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12684992653) (lf 6241787981) (lf 2056371)) (node (node (lf 99516339626117) (lf 2064491) (lf 99516339626117) (lf 99516339626117)) (lf 1532083) (lf 14564270233) (lf 3178761)) (node (lf 52229017165847) (lf 103915996946589) (lf 468429893160960036) (lf 3342661))) (node (node (node (lf 13221666949) (lf 86871887822876) (lf 13221666949) (lf 13221666949)) (lf 15503515783) (lf 12027628456416746422278) (lf 8855504637150434525356)) (node (node (lf 113810124972175) (lf 12885778496) (lf 113810124972175) (lf 113810124972175)) (lf 12819226791) (lf 7449747535) (lf 16712007896)) (node (lf 18143619751945) (lf 103366241058964) (lf 1810525) (lf 3277079)) (node (lf 35736342749201) (lf 11732696719620923932718) (lf 9076870068535266394310) (lf 3178845))) (node (node (node (lf 1122313) (lf 92369580261406) (lf 1122313) (lf 1122313)) (lf 1044928033423917192) (lf 114912455614661) (lf 8855513644349823500462)) (node (node (lf 7674638256168252850316) (lf 16107724912) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416605713) (lf 16040714383) (lf 139104999932092)) (node (lf 10404369013426366930962) (lf 4501284810151336230938) (lf 8523603999) (lf 3162407)) (node (lf 106113677910161) (lf 9371810785588751483038) (lf 66527500509225) (lf 3309933))) (node (node (node (lf 110510650499207) (lf 1925155) (lf 110510650499207) (lf 110510650499207)) (lf 128655344124076) (lf 745549) (lf 1085498367919587536)) (node (node (lf 3556941843) (lf 15301697636) (lf 3556941843) (lf 3556941843)) (lf 132504104607917) (lf 16174948553) (lf 9408965512754617893054)) (node (lf 51129237020685) (lf 35738221912093) (lf 122060556402848) (lf 3309875)) (node (lf 1351717) (lf 106115557105825) (lf 128108474212521) (lf 85771570872336)))) (node (node (node (node (lf 4630585349) (lf 105563317338136) (lf 4630585349) (lf 4630585349)) (lf 1026915284316102788) (lf 6778560517) (lf 62129722662957)) (node (node (lf 112710479126669) (lf 15436513332) (lf 112710479126669) (lf 112710479126669)) (lf 3288719399) (lf 7315628109) (lf 1126035161941164210)) (node (node (lf 810733704834072708) (lf 136355548954736) (lf 810733704834072708) (lf 810733704834072708)) (lf 33538661834789) (lf 1794139) (lf 3244301)) (node (lf 2287540397372235497486) (lf 7084401006900703232156) (lf 1062977070778040484) (lf 3293511))) (node (node (node (lf 1543577607) (lf 105563585773596) (lf 1543577607) (lf 1543577607)) (lf 26940786647049) (lf 927851487757353094) (lf 69826572574767)) (node (node (lf 927837191354310790) (lf 16913006656) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040583343) (lf 7449862223) (lf 8255135803)) (node (lf 17593863946248) (lf 16510238886) (lf 16980353243) (lf 3277083)) (node (lf 35736342700049) (lf 140200686117051) (lf 9076870068535266164902) (lf 3293533))) (node (node (node (lf 13745036271621) (lf 13087522846) (lf 13745036271621) (lf 13745036271621)) (lf 483373) (lf 128107132035271) (lf 62129856946257)) (node (node (lf 1543675923) (lf 2064579) (lf 1543675923) (lf 1543675923)) (lf 62125695639569) (lf 62127843385361) (lf 69827243663455)) (node (lf 120407194837147) (lf 16845873339) (lf 17114587343) (lf 3309863)) (node (lf 10805813401) (lf 35738356162593) (lf 128108608659625) (lf 3260783))) (node (node (node (lf 84122371432581) (lf 11274838056) (lf 84122371432581) (lf 84122371432581)) (lf 7315267629) (lf 876635) (lf 1085498367650955440)) (node (node (lf 1677893637) (lf 16913301604) (lf 1677893637) (lf 1677893637)) (lf 132504104607889) (lf 8855378520966094717072) (lf 70926621089857)) (node (lf 3394345040695296950284) (lf 106115557187765) (lf 1859683) (lf 3244349)) (node (lf 55528894308389) (lf 869299194305052832) (lf 136904835670185) (lf 105562780467216))))) (node (node (node (node (node (lf 155655) (lf 15436218384) (lf 155655) (lf 155655)) (lf 88255274414894044026257412) (lf 581699) (lf 1925227)) (node (node (lf 92919001391241) (lf 11275165736) (lf 92919001391241) (lf 92919001391241)) (lf 11879686309) (lf 1695939) (lf 8188084274)) (node (node (lf 83417800140907063963435012) (lf 16644882552) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1466419) (lf 753684) (lf 3227907)) (node (lf 6936696433977169445004) (lf 139100906021021) (lf 59930162520133) (lf 3211583))) (node (node (node (lf 9463472261) (lf 15436283928) (lf 9463472261) (lf 9463472261)) (lf 11745435815) (lf 125907840311429) (lf 132507057823917)) (node (node (lf 25840603750407) (lf 16912908340) (lf 25840603750407) (lf 25840603750407)) (lf 3154436111) (lf 15906480325) (lf 2089207)) (node (node (lf 1677910023) (lf 17047715966) (lf 1677910023) (lf 1677910023)) (lf 32988906012692) (lf 8255135771) (lf 3326223)) (node (lf 999903581619609754) (lf 69823350956091) (lf 135805726957799) (lf 3260747))) (node (node (node (lf 4764917767) (lf 15436316700) (lf 4764917767) (lf 4764917767)) (lf 468400752277356552) (lf 40136939708425) (lf 132507192058031)) (node (node (lf 2951623176328392572936) (lf 15302418532) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 26941189333009) (lf 16040730831) (lf 17114816731)) (node (lf 118757524668552) (lf 4094124059) (lf 16980353181) (lf 3293473)) (node (lf 88521357631641) (lf 140200686117039) (lf 62129454227497) (lf 3162467))) (node (node (node (lf 40134926016521) (lf 15771877406) (lf 40134926016521) (lf 40134926016521)) (lf 10994736881380318609442) (lf 8560262142083443769540) (lf 4722875450107657584688)) (node (node (lf 12013707411) (lf 13422649416) (lf 12013707411) (lf 12013707411)) (lf 106114751783057) (lf 114912858284177) (lf 576530578674532414)) (node (lf 1286173) (lf 9224227824150620029082) (lf 14967087265) (lf 3260715)) (node (lf 12953329817) (lf 292768064666468384) (lf 136904835915945) (lf 3162491)))) (node (node (node (node (lf 1597573) (lf 136349106503696) (lf 1597573) (lf 1597573)) (lf 99517145063557) (lf 1728707) (lf 1007723)) (node (node (lf 1155085) (lf 16912810024) (lf 1155085) (lf 1155085)) (lf 12684992677) (lf 1053962173398220994) (lf 2023603)) (node (node (lf 86321931657349) (lf 16108052592) (lf 86321931657349) (lf 86321931657349)) (lf 1482931) (lf 770070) (lf 3318163)) (node (lf 8117414157133615890572) (lf 106115557073053) (lf 59930162274341) (lf 3227973))) (node (node (node (lf 10000375941) (lf 136349643374616) (lf 10000375941) (lf 10000375941)) (lf 127004935774343) (lf 1630279) (lf 139104127590605)) (node (node (lf 96216999387271) (lf 109964048269376) (lf 96216999387271) (lf 96216999387271)) (lf 11879702695) (lf 1695823) (lf 16712122600)) (node (lf 1253401) (lf 103366241173652) (lf 14967070931) (lf 3162391)) (node (lf 18144022470681) (lf 69823216705567) (lf 128108608413863) (lf 3211601))) (node (node (node (lf 11208351879) (lf 136349911810076) (lf 11208351879) (lf 11208351879)) (lf 792726454291169416) (lf 468414498119122952) (lf 140203773452495)) (node (node (lf 2951695242168969035784) (lf 1925187) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 35737416605737) (lf 13893165199) (lf 139104127525053)) (node (lf 32437673631771) (lf 8254906427) (lf 6376087583) (lf 3260709)) (node (lf 88521357598865) (lf 12819226783) (lf 66528037642313) (lf 3178861))) (node (node (node (lf 79791760605864921497911300) (lf 139648580960286) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1532079) (lf 8560262142083443769480) (lf 132507192107185)) (node (node (lf 1220629) (lf 16913072200) (lf 1220629) (lf 1220629)) (lf 97318390276241) (lf 132505178579145) (lf 1148555360443547838)) (node (lf 33537319477269) (lf 33539064504349) (lf 14832771233) (lf 3195187)) (node (lf 319523) (lf 576496490592469024) (lf 132506789388457) (lf 3342715)))) (node (node (node (node (lf 106662426886276) (lf 86871619387416) (lf 106662426886276) (lf 106662426886276)) (lf 125905692565637) (lf 6778593349) (lf 2056427)) (node (node (lf 9887797121271134789636) (lf 13087703092) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 15906349229) (lf 7315529805) (lf 1859795)) (node (node (lf 702645114753925252) (lf 2064619) (lf 702645114753925252) (lf 702645114753925252)) (lf 1466515) (lf 16711884953) (lf 3211529)) (node (lf 52231030448159) (lf 139100905971885) (lf 486445941139210276) (lf 3162439))) (node (node (node (lf 13221798021) (lf 10469269532) (lf 13221798021) (lf 13221798021)) (lf 1035923583082487942) (lf 127007486189767) (lf 9298240007368015970476)) (node (node (lf 96217938911367) (lf 15772155968) (lf 96217938911367) (lf 96217938911367)) (lf 11745419407) (lf 6375989319) (lf 2056315)) (node (lf 144128933447761928) (lf 12752142502) (lf 6241869853) (lf 3293463)) (node (lf 18143888220177) (lf 11732696719070832476190) (lf 9076870068535266394278) (lf 3195229))) (node (node (node (lf 13745036271623) (lf 98966650126366) (lf 13745036271623) (lf 13745036271623)) (lf 1044931881915957384) (lf 119310502125765) (lf 9372026984762365821102)) (node (node (lf 7674638256168252850312) (lf 16643981379) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446957) (lf 8781650092566125265038) (lf 1139548160517701820)) (node (lf 10404369013426501148690) (lf 12819341499) (lf 12913288357382577569822) (lf 3211559)) (node (lf 10805829777) (lf 1581121) (lf 132506789404901) (lf 3342701))) (node (node (node (lf 92919001325703) (lf 2064419) (lf 92919001325703) (lf 92919001325703)) (lf 1417261) (lf 876621) (lf 1085498367919587504)) (node (node (lf 29139004497941) (lf 15772450916) (lf 29139004497941) (lf 29139004497941)) (lf 132503030833297) (lf 14027399313) (lf 70927023808625)) (node (lf 51131384569877) (lf 33538661785629) (lf 122060556337312) (lf 3326259)) (node (lf 29140078370853) (lf 869299194305052832) (lf 136905372803273) (lf 86871082516496)))) (node (node (node (node (lf 4630618117) (lf 10201096216) (lf 4630618117) (lf 4630618117)) (lf 1026919682631049348) (lf 97926681079912863791333380) (lf 13429734148749316948012)) (node (node (lf 95118293049477) (lf 12080472116) (lf 95118293049477) (lf 95118293049477)) (lf 4228259887) (lf 14027432133) (lf 17114800375)) (node (node (lf 810733705035423876) (lf 16913399920) (lf 810733705035423876) (lf 810733705035423876)) (lf 33538661834773) (lf 6376104027) (lf 3293453)) (node (lf 3468267126628559306766) (lf 9298023808194401632412) (lf 1044961022799544484) (lf 3342663))) (node (node (node (lf 2617319431) (lf 10469531676) (lf 2617319431) (lf 2617319431)) (lf 216195324652584968) (lf 1035937878814244998) (lf 13503521126143666798638)) (node (node (lf 1187857) (lf 139650862661696) (lf 1187857) (lf 1187857)) (lf 16040452239) (lf 6375989263) (lf 13946306040904549089338)) (node (lf 17593863929864) (lf 16510337190) (lf 14832853149) (lf 3326235)) (node (lf 10625473221738958618640) (lf 12953575599) (lf 9076870067985174806694) (lf 3342685))) (node (node (node (lf 22541666164741) (lf 109961766567966) (lf 22541666164741) (lf 22541666164741)) (lf 876589) (lf 128107668906183) (lf 70926084186161)) (node (node (lf 3422724115) (lf 17046683715) (lf 3422724115) (lf 3422724115)) (lf 62126769446929) (lf 12396576851988690042896) (lf 69826438225983)) (node (lf 120409073885339) (lf 12819325083) (lf 14966972575) (lf 3326247)) (node (lf 10805813393) (lf 35738221944865) (lf 136905372803303) (lf 3285391))) (node (node (node (lf 110510650499205) (lf 13087604776) (lf 110510650499205) (lf 110510650499205)) (lf 4094009381) (lf 12175328519692063703106) (lf 1085497268139327664)) (node (node (lf 3556974613) (lf 139653278580836) (lf 3556974613) (lf 3556974613)) (lf 7084346957107568115856) (lf 14698569875) (lf 1729453183866896448)) (node (lf 3394471143134332141580) (lf 106115557187741) (lf 13060772240729089523746) (lf 3277117)) (node (lf 55528088969221) (lf 106115624206496) (lf 9150666052579048063144) (lf 9664225296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcfa35fc60f0d7d 0xcea19bc3370d1e 0x83c19a433f861e 0xf1c13a4929822a) (w 0x3fc19343bd877a 0x24b61c5832e9257 0x16da497c2bf0175 0x1baa498c68f0d32)) (q (w 0x1a4c37549338d4e 0x156c24746938d1a 0x1b0436849358abe 0x1d6e3ef875a926f) (w 0x24e645389371151 0x228c45386231135 0x24f634486d09277 0x24fe45e81d910d9))) (q (q (w 0x9d24a0c1d30291 0x5221ddc3bb078a 0x1454476494383a2 0x144c41149458a2e) (w 0x1b524a2c945105e 0x76445d49478d82 0x1fac3d1494990d6 0x4055847f0e42)) (q (w 0x13d42b84721800a 0x25361c689469297 0x1b524a7c6f90dc9 0xcda4a8c6c1072e) (w 0xf4c19d495387a6 0x17c441749558d4e 0x22fa4abc823104a 0x1454457495992aa)))) (q (q (q (w 0x257628a88f092b7 0x1b4a4afc51510bd 0x1cc409649618d82 0x2596347832e92c7) (w 0x10024b3c2ed04e9 0x71c0d2496985f6 0x25b627a857a92d7 0x1aca4b7c5151085)) (q (w 0x188c36c49718d46 0x1c3e387873692e7 0x1ea239bc29304e9 0x99c23f87690f86) (w 0x25de325827492eb 0x14324bcc6a30d61 0xbec1fc497b8976 0x25fe325867692fb))) (q (q (w 0x1b524c0c38d0da9 0x5ec29a898386d2 0x1c4c3b5417d82fa 0x1a9c19d476b84ce) (w 0x261e1158336930b 0xf240d449898782 0x263618b833a9317 0x1b524c7c6850b29)) (q (w 0x1b1413a49918732 0x1cce3f287329327 0x9d239cc7130e71 0x236400b4995850e) (w 0x152431486d891b3 0x20b42e18824932f 0x266e18b80169333 0xcda4cec399065d))))) (q (q (q (q (w 0xf3413a499f844e 0x268e34f86ae9343 0x1b624d2c1e71125 0x1a6c19e49a78c32) (w 0x188c33b469b8d1a 0x26ae353833c9353 0x1ac23b4c76904cd 0x8bc12b49ad8d3e)) (q (w 0x151c4c849af8bd2 0xc1614383049363 0x1aa421c899b0679 0xf44182499b845a) (w 0xc1619b825704aa 0x19fa4d9c5e9045a 0x262a4dac62b05e2 0x5a4c5c1d90ac2))) (q (q (w 0xc3c4ce485d90ba 0x76c1c98400933b 0x26e60fe832a936f 0x52a4ddc0890285) (w 0x1b0437549bd821e 0x270603387f2937f 0x243b287e50e0d 0x167c14986369387)) (q (w 0xe5c13a49c58b36 0x1f943d249c7870a 0x272e18783309393 0x16724e6c62f0b35) (w 0x27406949cf8c5e 0xe1c1cd827493a3 0x1c463898710870f 0x9d2076c31301d9)))) (q (q (q (w 0xcbc1e58713851e 0x274e187833f0662 0x166a4eac3150d39 0x276628289d78826) (w 0x9024edc10d1339 0x277e2e389dd83fa 0x26724f0c31504e9 0x8cc1c349e3822a)) (q (w 0x279e1dc83fa93cb 0x27a64588417115d 0x19dc261862d091d 0x19d2261c40d0cfa) (w 0x9d2316c67d051a 0xe3c1dd49eb8d92 0x27b60e5840107fe 0x20ea4f7c4170a09))) (q (q (w 0x1c1c00449f181f2 0x105c42147078e12 0xabc1fe4709908a 0x173422749f3856a) (w 0x27de0ad81a693eb 0x226a4fac06913e9 0xcea4fcc899082e 0x10aa4fdc23313c2)) (q (w 0xc3c19649fd806e 0x28061b0869c93ff 0x9d2501c30f1141 0x270c1334a058452) (w 0x281e10a89fe9387 0x11fa3b2c76504cd 0xdf413a47a58f4a 0xe541c182749413)))))) (q (q (q (q (q (w 0x282e16d89de8707 0xcba506c0f91099 0xa3c1974a0f8066 0x284e07f83289423) (w 0x16724f8c0ff13e1 0x1a0c3724a158c62 0x1c0c3808008942f 0x1c0e30b89ea8e03)) (q (w 0x123a4f5c4130a09 0xc541b34a1982ba 0x287636086ec9437 0x21ea07dc0fb027d) (w 0x3940d24a1f845a 0xd941b1869c9443 0xd9602a814086c7 0x52a511c2b70175))) (q (q (w 0xa2c13a4a25811a 0x28261c48a08944f 0x1b821cfc28f073d 0x144c3564a298c7a) (w 0x28b635086ae9457 0x1a8435645af8b5e 0x69c2678a18945f 0x133e20689350352)) (q (w 0x24d62aa83ad0dc9 0x286619486850b25 0x912518c2b70179 0x912519c0690ba6) (w 0xa1c1964a3580d2 0x28de14686d30d2a 0x5460a7815112e9 0x28e635085df0d5d)))) (q (q (q (w 0x28ee134826b07a9 0x1a842ec85810b75 0x28fe3288274947b 0x9d2520c0f90a11) (w 0xffc1fd828906fe 0x283e50789fe9487 0x105c2844a45861e 0x10041438334948f)) (q (w 0x19ec2d5867e9493 0x1a403188029497 0xe3448b8a08949b 0xdfc1c78274949f) (w 0x294e32188a294a3 0x168252ac5610ddd 0x27a42844a578826 0x25664ac885894b3))) (q (q (w 0x256252dc9c71179 0x8741964959824a 0xcf2135c26b0622 0x133432b4a5d80a2) (w 0x29862c085b694bf 0x298e28985e50d65 0x10fe2068513087d 0x2942532c04b0291)) (q (w 0x299e1ff8401077e 0xba413a8a5113cd 0x15ea4f3ca6705ea 0x1422534c54309da) (w 0x29b62218a6b93f2 0x21b24dec0831379 0x512537c9270aaa 0x1aca538c1490052))))) (q (q (q (q (w 0xe7a359c6a10bb2 0xe7e198832f06ae 0xcba539c0b30581 0x3bc36a8a758d2a) (w 0x29de28285090a6a 0xee41df82f504e9 0xce253cc3fb0802 0xee413a4a7b8466)) (q (w 0x29fe0ad836694fb 0x2a0635383c30671 0x2392541c6390b69 0x188c3694a858baa) (w 0x2a263698916950f 0x9d4545c29101b1 0x26561588994951b 0x100419783350622))) (q (q (w 0x2a4634c832c951f 0xcc2549c6a50b75 0xacc1ff4a958d32 0x2a66251857a952f) (w 0x17b454dc4f50cf9 0x1c463888008953b 0x114a54fc28d0b41 0xba45044aa180ce)) (q (w 0x17442e588f89547 0x2a9e11a833c954b 0x10041ff83bf1411 0x2aa605981a89413) (w 0x2682555c35707a9 0x86419849a187a2 0x2abe15c8338955b 0x1a9c36083d10dda)))) (q (q (q (w 0xcfc15a833c9563 0x2ace13a82b5861e 0xcfa55ac6890d8a 0xad45554ab78d52) (w 0x28441984aab867e 0xb6c16c880c9423 0xd761ae869c9573 0xf3c19b82b70351)) (q (w 0x2af615783369577 0x36255fc9a1067d 0x274c5554ac189f6 0x2aae187832f056a) (w 0x20b255fc6a7157d 0xcfa561c7f305ba 0x135a562c3c30d4e 0x2ac44e34ac7816a))) (q (q (w 0x1c0c3764ac9861e 0x204416e891e9597 0x13d42f0846e959b 0x2b46074869c959f) (w 0xffa52dc8b714b5 0x1fca569c1d90776 0x145444c4ad589ba 0xe441c0827495af)) (q (w 0x2a0e2178a8295b3 0xe86134826f0741 0x2b6e56c82b31439 0xffa56ec6950dd9) (w 0xcda56fc3bf157a 0x10e45674ae18782 0x1bbc3258702959f 0x232c2474ae38de6))))))) (q (q (q (q (q (q (w 0x11fc4e4878e95cb 0x1bf449049c9883e 0x1bf448f4ae78df2 0x17542e888ea95d3) (w 0x2bb6187895495d7 0x28265048aa314f1 0x2a8e1c482f50801 0x2bbe36886910b41)) (q (w 0x2a3c34a86110da5 0x2a3e1c683fb065e 0x1bca578c6f7124d 0x23f2378c6f10d12) (w 0x872379c8ef082e 0x24ba579c0310522 0x13c518492f89aa 0x288e0278a229463))) (q (q (w 0x110232cc6130cb1 0x184c32a4441881a 0x160e20885828cab 0x140221ec40d0879) (w 0x102c2164501881e 0x10a62058428885b 0x195a215c40b0855 0x184431a46578c26)) (q (w 0x18de30886368c6b 0x27f257ac6a3067d 0x1a8c35749fd8816 0x297e3098a5e95ef) (w 0x1882496c1111259 0x182430f46218c12 0x88e0f782228c3f 0xc320f7c1ef0449)))) (q (q (q (w 0x101420f422583e2 0x107e2038434861b 0x18fa21ac60b0c81 0x18342bf463f8c16) (w 0x8160f682048aff 0x26ba103c1ed040d 0x1a84531464180f6 0x28de1cb8a36935f)) (q (w 0x130a4fdc6a913f5 0x73426744c384da 0x266e206899a899f 0x274a4bdc55112f5) (w 0x1c3400449d3856a 0x1c1638280088e1b 0x99a004c70b0011 0x1d8c133470b8ec2))) (q (q (w 0x99e3b382668ec3 0x8923b1c7710449 0x1dbc11247678ee6 0x1dc63ba82248edf) (w 0x11fa112c7770449 0x1e8c23f47738f42 0x1dde3d3847e8eeb 0x11fa3d0c7a908fd)) (q (w 0x1f242bf447f8f56 0x1e9e3e6857e8f47 0x15fa3d4c7cb0afd 0x1fbc35f457f8f8e) (w 0x1f1e3f686be8f57 0x1e1235fc7e70d7d 0x1fa439747858fd2 0x1d563f487548e5f))))) (q (q (q (q (w 0x1c2a3cbc7e90f2d 0x1fa43b9470b8fd2 0x15fe3f4857e8ee7 0x1dea35fc7e90d7d) (w 0x1fac3db477b8fd6 0x1f263f587d08f6f 0x1d82382c7eb0e09 0x1fac3b747618fd6)) (q (w 0x1dd63f587748edf 0x1d32395c7e50e55 0x1f943ac474d8fca 0x1e3e3f2878e8eb3) (w 0x1d8a3cdc7e50f35 0x1f943d147638fca 0x1d3e3ef874e8f47 0x1e423e5c7df0fb9))) (q (q (w 0x1f7c00447918fbe 0x99e3ef82668013 0x1c7a3bbc7df0eed 0x1f0c392471f8f86) (w 0x1d1e3e187468e4b 0x1e723c9c7c30f25 0x1f0c3d8479d8f86 0x1ef63e187bc8f63)) (q (w 0x1e82386c7c30e19 0x1e2c39347a18f86 0x1d4e3c587528e4f 0x1d7a39fc78b0e7d) (w 0x1e2c38c475f8f16 0x1cb63c5872c8e33 0x1d223c1c78b0f05 0x1e2c11247498f16)))) (q (q (q (w 0x1e2e4688016844b 0x5a243c487002d 0x102c00b440f881e 0x100e20180168817) (w 0x5a206c40d002d 0x21fc00b44118822 0x1f3646380168f87 0x5a3e8c8c3002d)) (q (w 0x237400b47dd915a 0x1f9647080168fbf 0x5a3f3c8d5002d 0x208400b47e99196) (w 0x1fb644b80168fd7 0x5a3f7c801002d 0x5424740179082 0x3e007848e802b))) (q (q (w 0x1e9a009c013091d 0x7cc3d4448f83e6 0x15fe0f9857e8f4f 0xcda3d1c1f30f45) (w 0xfcc56d47a993f6 0x20860fe8a189003 0xc92420c1fd0b2d 0xfba43fc1fd131e)) (q (w 0x2b3a44bc6f9075a 0xdcc42848ad80f2 0x17542e588e29187 0xc2c18489c2918f) (w 0xcac19381fb1197 0x2844015821c91a3 0x5446c48d58662 0x2376489800f0026)))))) (q (q (q (q (q (w 0x17b427a842508e1 0x263e35485ba91c3 0xbc41ce49c3845a 0x1b64368867f0d8a) (w 0x4a4fdc5ef0c46 0x1b5250cc5590aba 0x2612567c635052e 0xeb41f54adb9342)) (q (w 0xdcc1f84af98df2 0x2bf6081850895f7 0x2bfe27a85fb08dd 0x19da580c37315f1) (w 0x2c162f18b038c86 0x2c1e2a9854f0f41 0x2c2647f841711e1 0x2c2e37e82df07dd))) (q (q (w 0x2c36187820f0661 0x2c3e45185c31135 0x2c4647f85c31241 0x2c4e47885c911fd) (w 0x2c5643085c910bd 0x2c5e2e185cf11c5 0x247a58cc6f9124d 0x241258dc8fd0b86)) (q (w 0x8ac2074b1d8b86 0x2b3c368440f8d36 0x22642e4889a8d37 0xce41e68994959f) (w 0x178c498825704aa 0x2c7e11686a70c86 0x2b6440083c707fd 0xb9c1798a7c878f)))) (q (q (q (w 0xffa400c40107f6 0x2b641738a7d877e 0xf1c1fd48019002 0x16fc31c86e2878f) (w 0xcb2590c6910d6e 0x9ae13583110066 0xfec51b82b104ea 0x63a591ca8f0802)) (q (w 0x2c9e19a8b2595e6 0x1b6436a828d1325 0x2ca636086ee9327 0x872591c38d1645) (w 0xcb419780330526 0x2cae36c86d50d2a 0x9ae188826b065d 0xb9e17982e704e9))) (q (q (w 0xbce304860b0cc5 0xb9e48982e7101d 0x2cb63d087d50c41 0x23ea597c0ef0a11) (w 0x902598c5d10b8e 0x2cd62c58b3383de 0x21ba4d3c535134d 0x4e259bc3c10786)) (q (w 0x18d2090c0f10242 0x1b5259cc6d30952 0x99c3bf4b3b8d8a 0x12a436a4b3d86f6) (w 0x4c00a87dc967f 0x105c2294b41801e 0x4c3f24b4380d2 0x3625a2c91b001e))))) (q (q (q (q (w 0x141a5a3c09900fe 0x18643304b498a6a 0x2d3635d83b29697 0x1fc00784e701b1) (w 0xf041fb4b4f8132 0xebe1d786e496a3 0x1b8a0b2c1650319 0x14125a9c29f0546)) (q (w 0xa8c3734b55880a 0x182c3714b57853e 0xc3c1994b598c1e 0x1dcc3e7861e96b7) (w 0xc3c19747cf8c12 0x29ce1e78a7296bb 0x164a5afc3d31651 0xae44e34b618c1a))) (q (q (w 0x7d45ad4b638c26 0x17c07e813e96cb 0xe341c5885096cf 0x2dae1c68b5c96d3) (w 0xcca5b6c6430cf9 0xe344ff4b6f938e 0x126424e859696e3 0x1e94078870696e7)) (q (w 0x2dde1d986e296eb 0xeea5bcc09b04e9 0x1a5436a4b7b8c56 0x2dfe1c6833316fb) (w 0x2e06307860b0dc1 0x2e0e1d386bb129d 0x16425c2cb690669 0x1a42284b87893a)))) (q (q (q (w 0x2d863048b609713 0x4fa5c5c0370815 0x4c3e64b8d80d2 0x91a5c7c00f002a) (w 0x1b925c8c1ff00be 0x2540bf4b938746 0x2d0645b8b40972b 0xfba5cbc4930a09)) (q (w 0x18342c84b998752 0x1aec37145918c12 0x2e7632489be9737 0x2e7e1cb862b12c1) (w 0x18fa5d0c2210681 0x2dec33f4ba38fc6 0xb3c3b44b7b87fa 0xe645ad4ba5858a))) (q (q (w 0x191c11985b6974f 0x2eae1df83f89753 0x1bba5d6c3c107f1 0x2ebe3608b9f1342) (w 0x1b5a5d8c3cb04e9 0xef45654bb38d8a 0x2372565c2f505d2 0x7545bd4bb58d86)) (q (w 0x9d20eac2fd09f2 0x1b142dd85b50572 0x1b6436a862b0d22 0x2dee32288dc89f3) (w 0x1b4a5dbc99711b9 0x291410e4bb98d8a 0x191c2de4bbb93fe 0x271c31586d2977b)))))))) (q (q (q (q (q (q (q (w 0x4c5c54bbf84ea 0x246c00a8b449717 0xbd41748274968b 0x185c375891a85d3) (w 0x2e7c1de4bc18c26 0x6160c281169787 0x243c00a80130fcd 0x160e30a8582978b)) (q (w 0x2f1e237802d08cd 0x11a259fcb3f12c1 0x2b245dd4bc9885a 0x2f361e78a7a9797) (w 0x2f2c369829313fd 0x1ab25e5c6c11592 0xc4c1994bcf8d3e 0x131e263865697a3))) (q (q (w 0x1f725ccc2cb1731 0x35c06c80ad0132 0x2f4e0fa83308133 0x101c202844d1181) (w 0x35c01380d497ab 0x2f6616a83f097af 0x16da5edc2270671 0x16be34f85b50b5e)) (q (w 0x2f7600487350259 0x35406b80270145 0x157c27185788147 0x42c03c87c297bf) (w 0x52a5f0c1450292 0x29225f1c0830226 0x223a524c3bd0712 0x1a9c50e4be5951e)))) (q (q (q (w 0x2fa631186d097cf 0x25e25f5c54b0a19 0xa3418149798a2e 0x2b7c56c83fa97db) (w 0x1a9c1e34bef8782 0x2fb436c43c78786 0xba453e4bed8802 0x2fc653c838115b2)) (q (w 0x290e1e18adf1485 0x2b2e35286431595 0x26b25f9c417089d 0x3c3e149ad8a2e) (w 0xcf4025814697eb 0x220c2e1888a97ef 0xfe4337896097f3 0x19be50e864b15b2))) (q (q (w 0x2fee03981cf0291 0x2ff600a801317e9 0x2ffe380878d0619 0x223a37ac92f0de9) (w 0x1aa411b492f96d6 0x18c436b4c01856e 0x18f435d89749807 0x143437386e50972)) (q (w 0x301e05d81a8980b 0xd9237ac6950de9 0x3026284845301de 0x1aba605c5810b39) (w 0x16042cd4c0d8bd6 0xaf45574c0f8bb2 0x304608687c2955f 0x1b52609c2351479))))) (q (q (q (q (w 0x2a0260ac6c11592 0x2a06119865115ba 0x1a8456ec5d90d5d 0x48c0938710982f) (w 0x130260cc47f0a1e 0x130631d843112f6 0x24f6311893d1819 0xfec37882b314a1)) (q (w 0x25ee4f681cb0792 0x1c0a4f6c69f1651 0x268437886ef155e 0x1b141498ab29837) (w 0x27fc36a86d90d12 0x27fc1dc89949567 0x307e27a867e983b 0x2002610c9930801))) (q (q (w 0x3bc508480183d2 0x281e1ca8a069847 0x199a612c9c70da5 0x4546084c2785be) (w 0x30a627a85789823 0x1442615c51f0a0d 0x101420385090266 0x101407f8508985b)) (q (w 0xfec1af8994985f 0x79c2ba4c318802 0x30d607b81389867 0x6a261bc4d90aed) (w 0x13ec2bb4c39857e 0x30f610c83329877 0x193c61fc4370b69 0x172c2ca4c418d4a)))) (q (q (q (w 0x311610883349887 0x311e35286430dd5 0x3a624c4e30ae5 0x3c2014c4b89d2) (w 0x313e2748c4d802a 0x31462bc84c90351 0x113a629c103064d 0x315620284070baa)) (q (w 0x102420281fd1885 0x315e1c986d89887 0x26da62cc5151181 0x13c46274c5b85f6) (w 0x317656c8946989f 0x1b4a618cc310669 0x317e31886c10722 0x50a630c6c11361))) (q (q (w 0x9e087818f004e 0x512631c1e707f5 0x73c4dd4c6583ce 0x73c043814098cf) (w 0x31ae2f28a2e98d3 0x1ad2627c8cf189d 0xe8c1ff4c6d8a2e 0x7342ba4c6f8586)) (q (w 0x31ce29a8b5498e3 0xfda63ac54b0ae1 0x6ec1f74c778776 0x16041178a9298f3) (w 0x2a6436c4a938872 0x31f627a857698f7 0x19d263fc1d30aed 0x18c09f4c818566)))))) (q (q (q (q (q (w 0x20fc3ff80f91907 0x32160d681cd03ae 0x313a643c6c117d1 0x13c42748c4f8026) (w 0x188c368857b0d86 0xd0c13a4c89919e 0x31360098c4c9917 0x313a5dcc6231771)) (q (w 0x313e25084e9119e 0x3132646c6430ce9 0x20c4704c4d919e 0x323e2ed88c891c3) (w 0x18da648c0ef0285 0x16042cf4c938532 0x325e2af8572992b 0x113a64cc1e7151d))) (q (q (w 0x158a64dc405080e 0xa1c50a4c9d83a6 0x328616d8666993f 0x2352651c1110289) (w 0xe644b94ca5811a 0x32a63248674994f 0x32ae03b80810805 0x32b60ed81110315)) (q (w 0x2652657c22f04a9 0x95c19e8337062a 0x232443e822d04aa 0x100a658c8cf0baa) (w 0xc5c025859f0056 0x12e19d83370d32 0x8b465583170679 0x32ce2ea88c910fa)))) (q (q (q (w 0x11c265ac4f50ae5 0x2cbc0a34cb789ea 0x251a65dc4051973 0xfac1b488db18e6) (w 0xe8c1e9885b032a 0x512025c6a70096 0x216c0e98cbd965e 0x101402588df0aaa)) (q (w 0x32ec203850d0a22 0x32ee2028b2e8097 0x12c45581e71979 0x1aa4464404b880a) (w 0x32fe1168254997b 0x236c660c1e7078d 0x1bf437b88ab11be 0x2fc446d4cc3919e))) (q (q (w 0x32a46264cc5919e 0x32242a1853d189e 0x1be446f88db0c46 0x330c4698cc51156) (w 0x1a642b38c1a989b 0x168c2cd86d1051e 0x1a9c3608623150e 0x22ac37c88df11b6)) (q (w 0x330c4698c4d03ce 0x1e40a44c4d919e 0x12e626804a989f 0x12e025897111ad) (w 0x101464d80551971 0x3226647804a989b 0x12c46085c11899 0xe8c1f4404b9912))))) (q (q (q (q (w 0x32262038510989b 0x323e46789a10f51 0x152c26c81e50aed 0x14345ea87ff0a6a) (w 0x230462a806716aa 0x17042ee85db10fa 0x189c2cd4c55880e 0x233c32186f11342)) (q (w 0x7940a04ca98b02 0x2f5402a84dd0ffe 0x32a446985cf1936 0x1424077850d0a96) (w 0x230462a8405080e 0x234a62ac04b0a2a 0xa4c2cf4ca99986 0x235c2ec8c0f191e))) (q (q (w 0x12a607c58118aa 0x3bc0a04c558a2e 0x32c66598cb09987 0x50442d81cf0ffd) (w 0x2f54077855509ba 0x326c02a85090a1a 0x32c446d862311a6 0x101420385151182)) (q (w 0x303c46f86a90096 0x16042cd8c5511ae 0x14240f28cc28097 0x326c0e7c0670ffe) (w 0x15464d4c0f880a 0x176c43e88c1181e 0x12e02585c10bba 0x303e0f38cc51951)))) (q (q (q (w 0x232262acb93066d 0xf0c19b404b8096 0x13d404684709953 0x172c46988c110fa) (w 0x12c46285c30b92 0x21f2659c97911ae 0x25e446b808d1886 0x32ca621c04b118a)) (q (w 0x113c4604cb38b82 0x101420380551886 0x20fa621c1491966 0x101462181dd15fa) (w 0x20fc0ee85769887 0x14d4081854b09b2 0x2d54284850d17aa 0x23042e48405080e))) (q (q (w 0x25e446b8c430a2a 0x16525aac04b118a 0x10242028cbb17a6 0x2254187804b118a) (w 0x8b419e4b5596aa 0x172462c8cb297ab 0x25e446b804b118a 0xd40a3404b96aa)) (q (w 0xc1c1934b55805a 0x170465e8cb09887 0x2c060d88b0098b3 0xcdc18a82bd04e9) (w 0x233c116820d067a 0x32ce29a86d69963 0x101422b84591971 0x1540e744598096))))))) (q (q (q (q (q (q (w 0x235c2028c591936 0xb6445541cf92f2 0x2240f3823f0ffe 0x3bc0a3814500aa) (w 0x14542dd82210a12 0x10140e788c108b2 0x8fe2c081f50d52 0x236c46f8a15191d)) (q (w 0x235c60788ab0df2 0xfaa3ffc58112f2 0x141441f88ab02ee 0x5140d681dd03ce) (w 0xcec1d1850901de 0x16ec11a8403062e 0x73c46084590a2a 0x160435484050ffe))) (q (q (w 0x32ac12a423f847e 0x16dc19e8cb1062e 0x1aa411f887d045a 0x73c460423f8b02) (w 0x32fc43e8425039f 0x12c11f802d006e 0x116616c83e6847f 0x1ffe108810b0661)) (q (w 0x1454607c08d0291 0x8fe11f88c898b3 0x323e11f85dd1191 0x21f446485db039d) (w 0x51a0e7c23f191e 0x31d4286423f994a 0x10b424f84a5080e 0x12c0e7851516aa)))) (q (q (q (w 0xd44fe89ca98eb 0x12c0e78c750856 0x20fc0ee814093fb 0x10144fe889515fa) (w 0x31d42158035005a 0x2e72016c04b039e 0x1d640f7404b8aba 0x13843d8875c839f)) (q (w 0xb4617881e8857 0x1a9c1e983408f63 0x2e76187833c93fb 0x232435487b1112a) (w 0x100c04f8274985f 0x62c0c7815902b6 0x3e441f8c730706 0x233c2848c8501de))) (q (q (w 0x21f4016881f080a 0x30bc1168233046a 0x100e46487b1112a 0x100c42d81250a21) (w 0x100e016881f080e 0x20fa42dc2111395 0x129c216483f8716 0x195a5e3c467178e)) (q (w 0xc441964c2f8566 0xb8c4b34c738422 0x191c172867692cf 0xce263ac6d9070e) (w 0xd42164c858d52 0x329635285b4991f 0x32ae24e851f08fd 0x16f24eac6a913a9))))) (q (q (q (q (w 0x86a658c6430d4a 0x166c1478cb9806e 0x20f265ec59d1977 0x16044e14cc38732) (w 0x139e2738ac6998b 0x2b1e13a83871765 0x2ece07a81050e21 0x3c00980150fd5)) (q (w 0x300c13a4cc79056 0x33261e783cb138e 0x332e27184ed0025 0x2f9a666c5cf1209) (w 0xd5c13a4be79342 0x1b543688297199f 0x243c0078bc499a3 0x30d60d78c34978b))) (q (q (w 0x2b9a669ca23066d 0xc9a66ac90f17ce 0x49428748cb9196 0xc2c0128bdc99af) (w 0x2f7628183270656 0x1b4a662c5dd1989 0x195266cc6910726 0x107a66dc2bf09aa)) (q (w 0x15542874cdd8962 0x33860898aac99bf 0x1ac2568c36115a1 0x33963518ce38a26) (w 0xfba673c3bf17b5 0x308c2834ce985b2 0x2c360898b0c9847 0x19e2439c6a910e5)))) (q (q (q (w 0x271c43b467989ea 0xac41284ceb90ea 0x337e0928cde99db 0x33be11383cf066d) (w 0xad2530c23314c1 0x79406b487390e6 0x159c0a24cf189f6 0x21ce4398cea8acf)) (q (w 0xcbc0778b491565 0x21cc187887510ee 0x21d610a8a1490e7 0xfea559c5170d61) (w 0x1a9450e4ceb83a2 0xd9a67ac64319e7 0xacc4984cf781ca 0x33ee253842899f3))) (q (q (w 0x2ef267ec6a50ddd 0x74463b4bbd8452 0x31de1be8c7283a3 0x331267fc0770281) (w 0x14544b64d01885e 0x141c081883692db 0x21cc43885350a8e 0x340e1c983fa906f)) (q (w 0x18d625682990c69 0x7b40f889830649 0x28920f6c87310e2 0x20dc0f648718a2a) (w 0x7c434386b710ee 0x151c36a41ed83e6 0x7ce262857a83e3 0x6a2262c6b90d0d)))))) (q (q (q (q (q (w 0x2be0578837879e 0x29fa439c6a914c1 0xda44d34877862a 0x289601b84289307) (w 0x2986315864317cd 0x341631484f10cfd 0x31ea683c2c3136d 0x1542294c7b8a86)) (q (w 0x342e27b8b469a13 0x1e9a016c02d103d 0x10243d147a78812 0x123e204848e8f47) (w 0x324a2bfc4090afd 0x129464744ad895a 0x22b628a88ac903f 0xb2647c6a91799))) (q (q (w 0x14544704c2d985a 0x324e1c58cac91c3 0x2ef2655c6091955 0x1b0459f4bbd8bc6) (w 0x2e660da8b98967f 0x2cb25a1c5cd1685 0x1a9c5d74b2d8c12 0x2a063548a80975f)) (q (w 0x33a2656c1db1485 0x1a245904ce9837a 0x290e0f08a429643 0x130204cc1c90131) (w 0x1a9c60d44c18aa2 0x31d62f18c749837 0x46608c800d023d 0x47e2dc868b0b79)))) (q (q (q (w 0x2e5a2dcc3130ffd 0xf4454045bd892a 0x130626d84c08fff 0x203a26dc5cb11e5) (w 0x1fe2540c88d0116 0x23625cbcc1100ea 0x2dc2686c88d00f6 0x440c24d0f8412)) (q (w 0x151c65341858016 0x2e2e00a8b8a994f 0x208a542ca851109 0x21024e0ca4d1382) (w 0x172443f89ef1306 0x18d631a818e9a23 0x80c1944d138db2 0x2ffe0f68bfe8407))) (q (q (w 0xbde31582f70cfd 0x20f268acb490da1 0x15044c84d178a8e 0x129c36c45418d86) (w 0x264626c8450894f 0x289268cc6a11165 0x24f42cd859d094a 0x13d428d493d8c46)) (q (w 0x2d7a512c5750aee 0x18f43b44b5f8d4e 0xc2c18486e10e1a 0x18742c783290d06) (w 0x2bc448f4d1b83da 0x2e3e47b8b8e95e3 0x347636086a70d39 0x347e31583970db1))))) (q (q (q (q (w 0x348629e8543171d 0x192c14b8cd115c5 0x18a45c78559137e 0x12c69089470da2) (w 0x1e9a690c6c111ee 0x34962608d238f42 0x349e1c985471a25 0x229c4938aed10d9)) (q (w 0x1dc115825495db 0x34ae2e588909a53 0x34b6008800b0239 0x34be3ba87c10aad) (w 0x10d2698c8df1232 0x1ca40834d338552 0x81a394c1ed0e02 0x17244754d3584f2))) (q (q (w 0x28fa58bcb1711f2 0x543f74d378c26 0x1fbe4058013001e 0x1b5a0f9c1f30ae9) (w 0x15142bb4d398a8e 0xaa43334d3b89e2 0x15742bb4d3d853a 0xf2452a4d3f89c6)) (q (w 0x295607f88208793 0x1984333827d1659 0x2f660de8bd89a83 0x62c15d8295199d) (w 0x6260d3896b0312 0xa5600580751791 0x25ae35c854d0dc1 0x2f26092854f0a1d)))) (q (q (q (w 0x1c44667c79f083d 0x4f409c804101fa 0x4940d985110242 0x15444ba412183da) (w 0x24aa6a1c1ed0a9a 0x13ac007492b8612 0x18c43684d4589e6 0x4f26a4c69b1a8f)) (q (w 0x5426a5c1250366 0x7b4468415183da 0x1c060f6870091a3 0x1c12004c1ed0011) (w 0x7b4388470583da 0x1c1e0f687068e23 0x1da2386c1ed0e19 0x7b43b5476983da))) (q (q (w 0x1d960f687648ed7 0x1d82385c1ed0e15 0x7b4133476183da 0x25d60f6897484cf) (w 0x2cf25d2c1ed1749 0x7b45ba4b3d83da 0x30160f68c0496eb 0x2f7260cc1ed1831)) (q (w 0x7b44654bdd83da 0x7b60f68bb29197 0x95a5d9c0130f85 0x23ca6a6c0770456) (w 0x201a6a7c5e70be6 0x23626a8c827010e 0x67a6a9c109021e 0x17742db4d558152))))))))) (q (q (q (q (q (q (q (q (w 0x9d26abc581045a 0x1a54362833d044e 0x1c0438a4d598d12 0x1b9a6adc06f0e2b) (w 0x1a844854d5d8aa2 0x13bc33a4d5f8d3e 0x1c4423f4d618c52 0x359607785069ac7)) (q (w 0x129a6b3c6230cfd 0x2143f544a7894a 0x35a62f4864104ae 0xae12b802b04a1) (w 0x208a6b5c6950da1 0x16da56ac82d15aa 0x35b634c868f0bd2 0x35be14c8297031d))) (q (q (w 0x35c62a884310a19 0x35ce21981ed091d 0x4e24b1c70512c5 0x35de0d98d75824a) (w 0x9be134826f0739 0x18fa394c0dd0e51 0x89c4f04d798546 0x314a4f0c33715b6)) (q (w 0x1bf445e4c5386e6 0x35f620a8d629af7 0x2a225eac6a917a9 0xfce1f986110c2e) (w 0x2222544c22d0b7d 0x172c6bfc90f05f6 0x1b6448b4d818b86 0x13d433a4d838a6a)))) (q (q (q (w 0x1b4a6c2c6110c26 0x35fa6c3c6110c2e 0x355a6bfc5d50b9e 0x18446c14d898d52) (w 0x362e026843c9b07 0x166c1248457023d 0x185430886130b3a 0x19d4230859a9b1b)) (q (w 0x363444485d1121e 0x360447b8d7f11d2 0x185430886130b82 0x7f42d188f688c3) (w 0x88422b824103ea 0x184430985b70b6a 0x7f412344578c2a 0x16dc02885b49b1f))) (q (q (w 0x16fa028c6150c26 0x1854309823514ba 0x1a74074878a9b23 0x185430b8a0f065e) (w 0x1e943cd841e9b27 0x365e07f85069b2b 0x1bb252bc1f514ad 0x366630986170d4e)) (q (w 0x9c448b8a4f1b0d 0x36765b889169b37 0x240a6cfcd9b1141 0x1a843584c6b98d6) (w 0x32126d1c9031b43 0x91c11081fd1406 0xfcc1618a03848a 0x12342ec8b8f0b82))))) (q (q (q (q (w 0x2224034848b090a 0x369647489030bce 0x36942da80510879 0x1a8430a848b0c26) (w 0x144c6354da59206 0x1bb26d2cda518d7 0x2fac2bc4da78d4a 0xc0c27b81e91b53)) (q (w 0x16dc2da822d085e 0x9c41368d850d52 0x361648186130c2a 0x222403282f91015) (w 0x244c6bf8b8908a2 0x1aa42da4dab9b4a 0x8b451a88889b5b 0x35fc35485b70442))) (q (q (w 0x18541618d8511d2 0x369448986131206 0x1214245848d198e 0x168c20b8b8e9b0b) (w 0x91c22781f50826 0x202c17c888900d2 0x136433a890f09ba 0x121416188e91b56)) (q (w 0x184c308848d0916 0xcfc4504daf885e 0x16dc116888908ae 0x18541618daf0d52) (w 0x240c230861307e6 0x36146d68da51226 0x331c30989030c2a 0x115e242848b091a)))) (q (q (q (w 0x113a230c711199d 0x1814034824714ae 0x7d46ce88a094af 0x243c5c7824113be) (w 0x1a447485e10bb6 0x8841268889048a 0x123424584850586 0x36a26c2c5c11206)) (q (w 0x1176217845f08ba 0x117422fca5711d1 0x9b4161830303d2 0x16fc217861104e2) (w 0x240c35486151b0a 0x22246d285c10c26 0x2e3c4e08a0283d3 0x7a417e85d70bc2))) (q (q (w 0x240c1f982c31112 0x1214245848d198e 0x36aa0f4c4570b82 0x1fbc48788e909ba) (w 0x7a417c82fb0bd2 0x115c6c285bf085e 0x1214245848d198e 0x240c35486150c26)) (q (w 0x1854308845e83d3 0x166a22bc8890b82 0x360a22ec6150c22 0x1414077814b07ea) (w 0x363422e84130a12 0x52e48181e9011a 0x363a1fac6a11565 0x175c4748b8f00ce)))))) (q (q (q (q (q (w 0x122c24285c10bc2 0x167447b445d891a 0x280e0fa81fd08bf 0x295e2ce8cb90b35) (w 0x2ace30a861104da 0x18546c1c6a90b6d 0x36364818d858c26 0x36341108a030481)) (q (w 0xbec44486110586 0x2acc47b4a038c2a 0xc6c17d8a031b02 0x280e0f48c6d1226) (w 0x23a447b814b1111 0x244c6bf8d810ba2 0x36120a5c1e918da 0x36064818d7f845a))) (q (q (w 0x9044ef81f508bd 0x185444486110442 0x243c0a58d811b06 0x185430982c31406) (w 0x11743f7414b9206 0x122c24282c305fa 0xcda22fc903091a 0x43c0a0448d87e6)) (q (w 0x26364c6878a9407 0x23dc2d080350281 0x7d40fe805503c6 0x117c12082450606) (w 0x1854308827104da 0xb0c11088890b82 0x12342d68235131a 0xfcc0f4814b1206)))) (q (q (q (w 0x78c126833683c7 0x52e6cf83f30296 0x9b42f085e90601 0xcca0f1c14b04e2) (w 0x19d20f4c3e906d2 0xc04308861309f6 0x52c138826d05fe 0xfce5f988f68607)) (q (w 0x125428f84b31ac5 0x1434288844d01ba 0x181c20b85090a0a 0xec1f98061119e) (w 0x2224245842f087a 0xcc2030c8f711d2 0xc3c20b850901de 0x9040fa81fd1142))) (q (q (w 0x1aa403085bf0442 0x222416186150c26 0x23dc0f188e90b82 0x9b418083030bae) (w 0x212a030c2710296 0xda41b989171a72 0x144c21e427187d2 0xe8c13888a08607)) (q (w 0x10f46c88337061e 0x178c489890f0dfa 0x35fc2df81e30bce 0x184c30b86a9045a) (w 0xb0c30a86110916 0x186030814b116e 0x185430986a91511 0x23428a89408297))))) (q (q (q (q (w 0x186030890283c7 0x9c613f82850b25 0xd021f9c7110f3d 0xe8c1a0445f87aa) (w 0x16b638a806c891b 0x168a38acc910a0d 0x1ab2124c24d0492 0x240c11a85b50606)) (q (w 0x184c35186150916 0x9342db8902849b 0x93635186130c2a 0x23dc0fe81030655) (w 0x9342f385d91112 0x7d419543039096 0xda41818902931b 0x361c1c688a10726))) (q (q (w 0x179c4814303922e 0x240a544c889049a 0x2fce487824d0bbe 0xb6c6c3836907e1) (w 0x2a2418188b717e6 0x15943684c91922e 0x245c5e086b11aff 0x18043508c910df6)) (q (w 0x934308861718d6 0x2a2411c8303116e 0x240a544cbf30cb6 0x9361268a890bb2) (w 0x184430b85470da1 0x9340dc884b122e 0xfa2126c303116e 0x145c6d1430386d2)))) (q (q (q (w 0x2222126c24d1056 0x178c47b88e91686 0x19dc41585d70bc2 0x243c309867b09b2) (w 0x1682544c0610c22 0x2a244814bf383ea 0x36c056878a9513 0x324607f8a4698d7)) (q (w 0x91a6c2c70d1749 0x1c426c6c1f9059e 0x17c02c80d718d6 0x31ae03088cf00aa) (w 0x363e09180f10275 0x16526cec55108fd 0x1242884d9f8042 0x1c1c6358127048a))) (q (q (w 0x233c30387a508fe 0x186c2de86689b47 0x1e2c06d8da31b4b 0x35c2a8854d015a) (w 0x1842a5857308ca 0x1bdc2e88b9109ee 0x934489882b1512 0x1c3b1868688cb)) (q (w 0x91c0f781fd0b12 0x9023b1c759048a 0x4d40f785090b1e 0x1ae43ac876300b2) (w 0x18f431d876512ea 0x19a4333861d0c36 0x2e0c16d88cf0c0e 0x2a2437b85d11056))))))) (q (q (q (q (q (q (w 0x1daa30dc24d1226 0x363412286e10552 0x1ecc3ba8c6b0d72 0x233c30384df0f5e) (w 0x1845a381b310ce 0x13dc0d681b91096 0x2e0c0de880b11d2 0x14323b1c24d1226)) (q (w 0x16f43b14da98962 0x119430dc61b1b52 0x1bdc2e885db11ee 0x2a2416d824d1226) (w 0x13dc4818061168e 0x151c47481bd1016 0x6cc43381b91096 0x186a232c1ad1056))) (q (q (w 0x93448986f70ba2 0x186e4158a8905b6 0x2acc3b1c3991a71 0x363a559c6110c2e) (w 0x181c23f8da318d6 0x15442a68da5119e 0x2acc47b8b910c36 0x23a427b8b4708ca)) (q (w 0x244c37b85d100c2 0x2a2444482db049a 0x219c0de880b035a 0x20ac0dc884b0366) (w 0x184430b876288cb 0x1d8e35485be8c37 0x2acc22b8603085e 0x186c45081fd11ee)))) (q (q (q (w 0x28cc0348221048e 0x6e442584650886 0x20ac32d86150c26 0xb6c12689130ba2) (w 0x141a22bca891112 0x1b5c425853501f2 0xda430886171a72 0x1bdc415845707e2)) (q (w 0x222416d824d1226 0x345222bc9171512 0x361c1c9884b01ee 0x184430b8d9b1142) (w 0x180e034845288cb 0x245a559c4f70ae5 0x20ac22b88b708ca 0x212c30d88a088af))) (q (q (w 0x1bf416d83e898d7 0x11946cc88b70746 0x22245448d8706d2 0x246c12689131056) (w 0x1c4222bc91708ae 0x52a232c123024e 0x363e2868903085e 0x368e1b8837518d5)) (q (w 0x142222bcd8f08ad 0x3e46354d8f8826 0xffc45b4c6b81fe 0x20ac03081ad0372) (w 0x49c00e87109b57 0x36b609c813f0246 0x11fc3dd853b1b56 0x181c2a8854d0eee))))) (q (q (q (q (w 0x12644158457119e 0x36ac6cc891a9b57 0x3666415891718d6 0x368c1b682cd1a85) (w 0x22dc0dc83eb07de 0x219c3dd83c10a76 0x181c2a885550eee 0x115c544882b119e)) (q (w 0x24ca6d1c3a3122e 0x36626d5c6130c2e 0x142428384991b46 0x246c2a6882b18d6) (w 0x115c2a589171b56 0x2f04353891a9057 0x934489882b0dee 0x115e22b854b1512))) (q (q (w 0x20ae30a86110b41 0x15dc2ba84f70a35 0x2f0624a86689513 0x19825eccbd900dd) (w 0xe9c3b44c6b892a 0xf041ff4d998756 0x36be35489029b47 0xc0a6d8c3a3067e)) (q (w 0x36444448d9305b6 0xcf4481830f045a 0xc0e6d88daf061e 0xda440581bb07d5) (w 0x243c33d8d8709f6 0x18430886130606 0x22dc6d8861b1096 0x22dc37c8d9b122e)))) (q (q (q (w 0xc0e12689131b36 0x424283839d1965 0x9cc30b826d01de 0x23da139c4570c22) (w 0x212c41583731372 0x3bc0878033006a 0x1174481461b88ae 0x19ec27d880b05b2)) (q (w 0x18430886130cee 0x8846c1890288bb 0x20ac47b860513be 0x121430985150852) (w 0x222422b824d0c2a 0x8e416d821b121e 0x121632d88a104da 0x1214122861b06c9))) (q (q (w 0x52c110888905b6 0x10f448186a90b7e 0x185424586130a2a 0x52e18188a108ae) (w 0x29c40a282730f15 0xc0c45b84570296 0x22242f189028297 0x1844309845d0cee)) (q (w 0x9ce18188a100c2 0x177403b821f049d 0x2224354823500a2 0x18413684851206) (w 0x146005830308ae 0x299402687631205 0x184c0a580510292 0x245c45b84570c2a)))))) (q (q (q (q (q (w 0x14645b8273121e 0x219c40582df112d 0x115c0d681d303ca 0x243c028824d1226) (w 0x3662028c8b704e6 0x19c1f4824703ee 0x12e423f414b85b2 0x14dc374871104db)) (q (w 0x143434180250932 0x4a4193832b0a0e 0x155428785090256 0x219c08188cf0c0e) (w 0xe8c1e0884b06d2 0x1841ff89b70802 0x115c0f383031142 0xc0e2a38c5684e7))) (q (q (w 0x1460288273122d 0x184c30b8d7f137d 0x1a9448142738c22 0x9ce48d891704e6) (w 0x1b4422b85671b55 0x141c07786170c22 0x184430b86d10a6a 0x14448d8273122e)) (q (w 0x243c33c88e880a3 0x184430985d10baa 0x1704126891300c2 0x3604444406180a2) (w 0x14602885c100c2 0x21fa030c8d50281 0x19c228424d882e 0xd960408a0284e7)))) (q (q (q (w 0xc9412083071741 0x117625c866688af 0x1c143cc8cdd083e 0x143c2868123024e) (w 0x122e3da853a890b 0x181e2a885678ee6 0x184602c81270275 0x104309c0490489)) (q (w 0x14dc3ba4615883e 0x121430a88150f32 0x31e230bc2f30a1a 0x119441988150dbe) (w 0x1e6426f86150a22 0x1dcc3ba847f0f5a 0x19a425a86171856 0x101416d82f30cc6))) (q (q (w 0x12d628385090932 0x163c1d18ba10481 0x107416d84b507de 0x185428844b58a12) (w 0x11fc3cc84650c37 0x12c422e46798eea 0x185e28686170ec7 0x1e2e25e84b30ccd)) (q (w 0x185c405cc2b0cf2 0x126420282db05e6 0x159a415c5070a12 0x2c2a425cc2b0f16) (w 0x26844484867837a 0x36442a809b19be 0x1fe427b81df015a 0x1441d1881910ce))))) (q (q (q (q (w 0xfc41ba8d989113 0x14342038484912f 0x14443cf86149143 0x22de02c81330e22) (w 0x7d41a083a303d1 0x1aa412282470442 0x30b445b41e9861e 0x3c4450878b03d2)) (q (w 0x1ca2467c2db1722 0xb4287850d008e 0x16f430e8d4291ab 0xeac36f86670cc6) (w 0x14421d3c2f3074e 0x1e6c083861501ba 0xb423f87a50e5a 0xbcc46a878b0a9a))) (q (q (w 0x6c0ff82468c3b 0x20cc4df883083ff 0x235430e854b0e5b 0xb6c4678da503fe) (w 0x3b2474c6a90636 0x27400a815909fe 0x35c06c80b50f86 0x1fe401d84f7168e)) (q (w 0x11fc43381cd0e22 0x4842a683a710aa 0x3694443887d1122 0x14422188a10f16) (w 0xec4df888e8077 0xee22188a10a96 0x56436583cb06cd 0xe0c13a801501db)))) (q (q (q (w 0x2b405980b50f86 0x356a090c051061e 0x4946a585110082 0x26c04e812110aa) (w 0x77c06c8b4701ae 0xec16f87f909ee 0x21f440c80fd01e2 0x59c354844311d2)) (q (w 0x22843c588b691ef 0xb6c07e80f103d2 0x23dc4628883104a 0x202c45048c58886) (w 0x141c2848499080a 0x18f459a480b85e6 0x38435c896b0d0e 0x1e7c38287750ebe))) (q (q (w 0x11c20286150f32 0x23dc6d4845c91ef 0x2d7a481c50d05e6 0x205c418890f8ac2) (w 0x18543cc87050252 0x240c4198763008e 0x1264202850f0a1a 0x142420e880b0a0e)) (q (w 0x101416d82f31096 0x1d8e28485070932 0x1e2c425cd950a21 0x228400381231856) (w 0x126420284430076 0x221c284841d0a0e 0x4846bb88548077 0x2d1c06b809b013a)))))))) (q (q (q (q (q (q (q (w 0x1fe427b81df01b2 0x1d8c40c803b05be 0x91a01dc1670886 0xb6c405805f004a) (w 0x142401d8883104a 0xee3548443118a 0x1e7c30a8cdd08b9 0x143c28680470e22)) (q (w 0xfbc0b783e888bb 0x23141d3872c918b 0x3cc016845d0a96 0x1aa447488cf03fe) (w 0xe9c1f4472d85b6 0x26fc25a883302e6 0x185c415854b1062 0x14243b18405083a))) (q (q (w 0xb6c6d2872d0a0e 0x228225ac30f0d52 0x1c5c03782df0f16 0x14e4388870508fe) (w 0x48c093801d0a6e 0x4e409f85070a12 0x206441c81b901f2 0x20aa396c87d110e)) (q (w 0x21140dc80f916ce 0xec39684b5104a 0x12dc288403b8886 0x7a409988b70a1e) (w 0x1d920f4c0f101fa 0x21a438380b31916 0x234c2878cd7024e 0x2f1225ac051121a)))) (q (q (q (w 0x1f9c1c1827501da 0xc3c05680b3016a 0x154c66740ed80a2 0x352c28880590e22) (w 0x12d40768869024a 0x2d1c06b809b013a 0x2ae427b81df01b2 0x21340f482cf058a)) (q (w 0x110c07c80fd01e2 0x342c3f340ed91a6 0x6a411a81591446 0x7a61e989fd034e) (w 0x185425ac4790a75 0x22863cf87bf1057 0x110c287850d08ca 0x141c284849911a6))) (q (q (w 0x7340f448b782ce 0x154c2a888691242 0x152c6158679095e 0x24344698443116e) (w 0x7a628385090932 0x22de4a38d991241 0x49c1b483750e1a 0x4e41f783f10246)) (q (w 0x7a448f884d0372 0x14d448688d3061e 0x2dbc48f41e98a0e 0x36406b8af30166) (w 0x13dc6bb886903ae 0x142420e81e91572 0x222c47c882d01da 0xee028830f0076))))) (q (q (q (q (w 0x1574076c5431789 0x20920f4c9510a56 0x5cc00e87631016 0xb6c1f783e9048a) (w 0x1cb2467c5090a0e 0x88411a88cf1822 0xcfc18783a3067a 0x110c01d80ef0d52)) (q (w 0xf2c54689fe919f 0x21a44e384f703ae 0x33a46bb891f101a 0xec15a83a301de) (w 0x222c41686a9067e 0x2f9a01dc051119e 0x2ba435389bf03d2 0x14401d86fd15ce))) (q (q (w 0x251c59088fe8077 0x18643b188fd0dae 0xfbc1f4866302e6 0x7a6283853505b6) (w 0x144402483f319b9 0x3c409882451912 0x20ca09ac13501fa 0x20c430e8547128e)) (q (w 0x4d440a882503fe 0xda41f7831b118a 0x7a424b82db07d2 0xfa4333866306d2) (w 0x48405e413585b6 0x26c04e888909aa 0x77c06c80d7168e 0x1cb443387f909ee)))) (q (q (q (w 0xe8c15e81351032 0x18e4221830f0682 0x13dc5bc80d8826b 0x6f4434880d0796) (w 0x7a602881ad0366 0x26c26a89a10cad 0x13dc0ef80d901ae 0xe8c0f483ef1572)) (q (w 0x36120f4c051057a 0xfac091812706da 0x6e45b3813907de 0xe8c0f4884d01f2) (w 0x222c416830f0682 0x4d609a88d3121a 0x1a7436a852d01d9 0x1b0432789c7061e))) (q (q (w 0x1bf45738ae90ca2 0x169c2d485a5026a 0x17842ed803b0b56 0x9fc3b440ed80a2) (w 0x91c38682a5068a 0x49c1f783f1048a 0x141209ac1310266 0x1e5423f830d0a3e)) (q (w 0x13c15b823683d3 0x7344fe83d30352 0xfce6cc8d5c83ff 0x242a24bc3451679) (w 0x14b6423890918c2 0x14121a8c3510a51 0x20d22d2c41b170e 0x1a1a2d3c85313fa)))))) (q (q (q (q (q (w 0x187630782650ece 0x21345738c6115d1 0x23fc3538d208e5b 0x158458c476391fa) (w 0x157c5a2476790da 0xe644a3899710de 0x1be427a85770ece 0x219e29086868ecf)) (q (w 0x28944cb855f15c9 0x1440e683990a82 0x7fe2b081fe9113 0x14d435588891211) (w 0x1a240ab817c9113 0x8dc48583411706 0x6842a58561011e 0x30ec06c80b3015a))) (q (q (w 0x201c39e81d701ae 0x48c09380630012 0x14dc09c813f1212 0x13d444488470372) (w 0x14d46bb8863061e 0x142420e8507080a 0x265c2af8bfc811f 0x7341cc8541144a)) (q (w 0x6f4037417d80a2 0x23e04788848343 0xda448586f907e1 0x75c61d86d90ac2) (w 0x18c04788070ce6 0x6e409f890900aa 0x1aac2ff8889108e 0x141c29a8585025e)))) (q (q (q (w 0x30ea047cd7710c6 0x201c21781d717d6 0x4fc02a806308d6 0x13d444488470372) (w 0x14242098535025e 0x15066bb88630a0e 0x150448286fd1015 0x142420e8417011e)) (q (w 0x49c5c18d84811f 0x1584287890b0246 0x75c61d89010a96 0xb64482880710c6) (w 0x14d46bb808f05b6 0x142420e8507080a 0x15063df853a811f 0x144428684651856))) (q (q (w 0x141c2848499080a 0x222627a846a8bff 0x233e32186a5137d 0x21ba474c8131022) (w 0x23a40eb886d119e 0x244e35586f9144a 0x23a64048d9911d1 0x21b46cc8cf510dd)) (q (w 0x289447481d710ca 0xfbc1f883a306ea 0x4fc03186ab1226 0x49c2a581b90e1a) (w 0x144428685ff0246 0x35dc0978889085e 0x101420985070a6a 0x17fa474c5e10a12))))) (q (q (q (q (w 0x6e43cf87bf1056 0x15409d813f08ca 0x142424c840511d2 0x142420e84170a0e) (w 0x23a637e872c9057 0x143c61584b70cf1 0x202c48688a108ca 0x126420285ff11d2)) (q (w 0x21a233cc5070a12 0x1bf45738ae9121e 0xda41ba88b6922f 0x1c341f783f1123e) (w 0x6e409c8123024e 0x101428385350cf2 0x245c405890d0a12 0x107420b8d771056))) (q (q (w 0x152c48946798a12 0x154444842f0a1a 0x178409783e5027e 0x22de23c841e9057) (w 0x1e7c3df89138a76 0x4fc09384650372 0x10bc44480550276 0xfac1a6817a9237)) (q (w 0x2545b0876906da 0x1c0409f871b047a 0x48c09381b90e1a 0x20ac48d85110bfe) (w 0x101420985351aee 0x107420b85070932 0xb1416782d90a12 0x244c2ff434d8bc2)))) (q (q (q (w 0x11940dc879f0f7e 0x101409d813f024e 0x20ae28385090932 0xafc2d989fd14bd) (w 0x3b401d846b01ae 0x154415403b861e 0x13dc0eb803b8076 0xb6c1a68ab910d2)) (q (w 0x4bc04786790586 0x105c2098d770b0a 0x15ea047c509083a 0x20ac52684fb03ae) (w 0x146c20e85070a6a 0x35dc42f812f0d56 0x202a076c509082e 0x3b448b88eb05b6))) (q (q (w 0x107420b8d77011e 0x2d7c447408f8a12 0xd3644880ed8ac2 0x11fc5d785511121) (w 0x1434232854b1856 0x104c447891b0a22 0x141c2848499080a 0x221444085e1110e)) (q (w 0x10420f45b380a2 0x11943cd85110276 0x30ac3c5847f0f4a 0x16cc4458917090a) (w 0x141c24c84051aee 0x221c284841d082e 0x105c2d94485811e 0x16ce0478509083a))))))) (q (q (q (q (q (q (w 0x13dc0eb803b1109 0x16cc44582df0ff2 0x161409784850586 0x35dc42a841d0826) (w 0x23c28484171102 0x144402c86128077 0xf9a047c4650e22 0x7bc13082a506f6)) (q (w 0x4c40998d8d048a 0x144425b841e890b 0x1d5c242850f0b67 0x3e438387050efa) (w 0x3f4078808f0f3e 0x144425b86148c27 0x49c30946798a1e 0x3f4047879f0cf2))) (q (q (w 0x1214287461381e2 0x11fc3be87570a3e 0x10cc21887070e0a 0x27bc2de859113ea) (w 0x23c3098b43082e 0x3f407c831b0806 0x2e9c484467981e2 0xf4c378480b908e)) (q (w 0x21b449386430ac2 0x214c1e98cf49227 0x202c4898ba7106a 0x7d43b28b831017) (w 0x49420f824308f6 0x3bc287850d0266 0x35e45cd4a0381f2 0x1be46cc855114cb)))) (q (q (q (w 0x1872572c765151b 0x7d4405461d8c1a 0x3bc09981250486 0x280c30e8ae50b66) (w 0x1e7c3f1875703de 0x1c1c382870d0012 0x3f407c831b0e22 0xb14167865b01e2)) (q (w 0x1f6c53287648b67 0x169434086e29407 0x29963f1847f1af2 0x1f6434285a50ee9) (w 0x2e6c35d863f06aa 0x299439f876b02a6 0x7d4405854d16b2 0xf941ee83df0486))) (q (q (w 0x352c09e84b70092 0x49c02c850f0a22 0x3c407c80ef0b66 0x19e416282cf0cb6) (w 0x1c443d984e082a7 0x16f44fa84330862 0x3f40a98b43082e 0x19e416c865b01e2)) (q (w 0x2d7c48f41538806 0x2e0c43489210ac2 0x187409a8ba505b6 0x49c203870d0012) (w 0x3f4287850d19ae 0x2d7c49045b381e2 0xb6c5468869123e 0x1d5c30e8485174a))))) (q (q (q (q (w 0x1c3400487e30efa 0x11946c687070e0a 0x152c0998127024a 0x164428f8b74890b) (w 0x105c4f784330b7a 0x19e625b80fd1686 0x247c121839916c9 0xb6c02c8049109a)) (q (w 0x12dc33c861308c2 0x3f407784850a22 0x3e447485b301e2 0x121618d803b02a6) (w 0xfbc1f882a5092d 0x4c416d8d8d048a 0x233464488d3185a 0xc6c0a988e9090a))) (q (q (w 0x2c9a098c03b01f2 0x21520a9c3990a8e 0x251c0e6889119be 0x223c1cc854702a6) (w 0x3e441c80ef0b0a 0x141201dc1310076 0x19e423041318836 0x121607880fd096e)) (q (w 0x28944cb855f1681 0xe3466144979172 0x1a0c1a887708b67 0x214c562883c86a3) (w 0x251c55b890a8e7f 0x243c45f480b966e 0xe3440548cd90b2 0xd2c3b8480b919a)))) (q (q (q (w 0x16d45b184f88697 0xc3c35485e10682 0x1444f488b31172 0x27d61c68b2a91a7) (w 0xd2c343857d11a6 0x1b8437486f70746 0x234e286842f0636 0x17841198647023d)) (q (w 0x1bdc36a88b9138e 0x271c36a4a6580a2 0x299437383b30536 0x143421789e91166) (w 0xf0419f4b2180a2 0x26045904b358d52 0x202c46986b70d76 0x14d4092803b0b0a))) (q (q (w 0x1c143c3870d0a0e 0x105c20e84610972 0x143c09181270a12 0x2cd44364b218a1a) (w 0x2c8459ac909117a 0x2c8628781250076 0x90c123829d03dd 0x2d8e2d98b5a967b)) (q (w 0x7d407c80ef0076 0x3f43828757167a 0x49c59081330246 0x143c0928b350a1e) (w 0xcc08b4b218076 0x15da5b2cb6b16e2 0x12dc3b94b6f89ee 0x30ac29d85ff0f6a)))))) (q (q (q (q (q (w 0x17fe28385090932 0x119438880590275 0x15442a988cc96eb 0x1444003841e96f3) (w 0x1dd42328b750f32 0x22d45bc8b8788fe 0x141c28484991856 0x2d840fa8b709737)) (q (w 0x15442a9880a9743 0x2e6c5d08b87174f 0x141c24c85351856 0x2e6e284841d082e) (w 0x24545c385531669 0x126420b841d1736 0x2e1e28385091856 0x1444024c0490485))) (q (q (w 0x2cf25cdc12700b2 0x1c1428887570266 0x3c407e8b9b090a 0x3bc5b188bc9743) (w 0x2e1c5d081f501f2 0x7d45c28b210076 0x2e1c07780f91742 0xcd2590c03b1642)) (q (w 0x3bc07c81f5107e 0x102445585090b2a 0x102601d8b21080a 0x223a41fc981111d) (w 0x1614283853513ea 0x22ae01d840910f6 0x21ec45580ef125d 0x344a01dc4090076)))) (q (q (q (w 0x10260f08547144a 0x14744b586f7092d 0x22d429a85670d56 0x9743b848ab907a) (w 0x2cf4343892f840e 0x30643ab87510a42 0x1c3424780690862 0x48c2328bff0e0a)) (q (w 0x12642868407024e 0x176c11085ba9643 0x7401288af0486 0x1aa42c08b210832) (w 0x22c4286842f1166 0x1bdc6a04b85916a 0x2e862f68d66970f 0x1424283831b1709))) (q (q (w 0x329c4904b858a1e 0x169c4a38beb91fe 0xb3c3b24bfd861e 0x2cf4123829d0eb2) (w 0x2c8400e80250486 0x49c37c8b811706 0x2430e8b20985b 0x143420381270246)) (q (w 0x315e0dc853a9643 0x1edc3ce841f08f2 0x2d9c59e87570eba 0x2c8420c801d004a) (w 0x249c18789fc98f3 0x31e45c24c8b90da 0xc6c28385090932 0x2e1628781270a1a))))) (q (q (q (w 0x22e445586f718d5 0x1b6430c8623039a 0x20f428684070a6a 0x31ae12d81ee9157) (w 0x2cf469a8207048a 0x2e0c5d2813498f3 0x48c093870d0df2 0x9fc1db83e6994f)) (q (w 0x34d4103825d04b6 0xe642a38bfc876f 0x31e22d3c30f0b4e 0x1c1438687570ea2) (w 0x2e1407e813317fb 0x49c091803b0636 0x2e1628684070a1e 0xb0c659c38d0801))) (q (q (w 0x945b38247035a 0x143c18d8b21003a 0x21b2661c5070a12 0x1d7c59e4ccf95c2) (w 0x90c1108cce9a17 0x330c590801d004a 0x49418d85070a12 0x101c5fe4cc38a1e)) (q (w 0x3f4099850d0636 0x48c0938b851986 0x11fa5c2c03b0a1e 0x2ffc30e8b890966) (w 0x48c20284650012 0xcc38a16 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1805979735667294212),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(19,66498889919009148548358277),(21,1044931881915957381),(22,548888),(29,6678478025947689558041),(36,3837242545447534395399),(37,1148557009711145167),(40,235),(48,68915450241121649203290260),(71,1012666386641937458279466811396),(76,4219216619733235869011128433573952),(81,515044718053547161499015979150),(87,8191142586633432473735),(118,140199008133160),(125,238708374114467845),(140,98966516727957),(143,1071984270166769830),(144,33898985434555769976760203785593192488),(152,6778749005),(154,1427391989710837104151255527960946475977031684),(165,549917575168297609997635298364366264803345),(168,2150128559605231334346751075393563),(169,76472970621166809125200020),(178,4462669911486872350414054800638092),(190,42041866001033266628958181147639218216),(194,995384038536683655),(196,4746633559128757341112566428147860),(208,5354734418376218543577812869103620),(231,218256145440774),(232,70729281737441757120159897),(234,5132046387553528812586804496818321),(241,110512261292185),(244,8275485591804860756651048530624516),(246,1842008535035191302),(247,161631296610310),(248,139104999669917),(249,120960776265888),(255,9408875403373977002141),(257,454892702778163205),(258,10773348923201055662084),(259,10773348927599370608644),(273,161630893957126),(274,1842004136921817106),(287,68916741616796748334964884),(292,8707894634869595381927),(294,3837377671030152536105),(307,1806001728584532012),(309,1026924081684324520),(310,123314529255307582965866562),(311,864795044384989340),(312,468429893160902701),(313,3837283095438648746001),(330,564565947583156974830799167623),(346,16510263471),(371,9150454357554480742416),(372,1085496166010273969),(377,576522881891893296),(379,9335137996364538290321),(385,139104060186781),(386,631421964144874852198596608136),(390,11953940561512800755716),(411,1556646),(415,16510337205),(421,1819488887564034066),(422,92369648074792),(424,122104976183344601028255762),(430,9076816013242291151026),(433,1108009767241474203),(434,761196308493181061),(449,1053946228801650845),(451,1139539361270186141),(463,76169411045732989051043988),(464,1135011022027219100),(467,21270224078384202405080857893319204912),(471,4722938507098839277599),(475,52842735608045787679407255353443991556),(477,1053948428495978655),(478,1148546560793501868),(483,1148557008905445536),(484,1148555360443310239),(505,1000294242054783379212738240556),(506,16711999641),(513,67),(516,5132063716900321107575687253000340),(517,108311694327940),(518,109411205955716),(519,116009819324548),(520,124804368744580),(527,1468216364308684806),(532,112163609419908),(533,10884083451182356987920),(534,125358017388676),(538,1648386740299874350),(542,113263121064070),(543,1121522765616701574),(544,126457663250566),(555,609123927142031802585676324900),(556,2398355985747239239697),(558,21269940102363807189967270549116829700),(559,628947895979266971046371442846),(560,23576710133423741717233668),(562,1842008533156159492),(575,15053020595190753755202),(578,2109620691382317321672070485155846),(579,113809252466820),(581,1747447788750864412),(582,135251876954175),(583,27381235811),(587,2821381864280301323164607100889880085209677888),(595,139101979844796),(598,138554573168781),(602,1567303802917847068),(608,69826572312649),(609,72846562326915467196104877),(610,69825565777970),(611,1144046262788169902),(615,8633995070234212688029),(621,1035953266741813289),(627,71939277553794800009076881),(636,5132058769069615777323930699219132),(640,14631461010),(662,126455984930844),(672,1837519781298274332),(691,32039965719552235623956508),(703,26106167395),(705,15436906723),(712,58830852235332),(722,57181383442509),(723,626452369896626528673094418460),(726,178283313818643190094904737796),(727,9408961004756541432034),(729,1139514621720789020),(732,1031423831812808851),(734,663629),(767,32040039398414648191647748),(769,3837283095438514528281),(771,314468810018006635750791594012),(776,22541666254855),(777,17282012646857190497891654576776618005),(778,98531291572679967443910697),(779,14251335994854741098408998681013957013899189755908),(781,98531291572679965900349462),(782,219909506629650),(783,1639371844329504812),(784,1639370194458083372),(790,1085498367650955437),(794,594282856124500891624589729940),(795,1135039063399170220),(799,1648379043718479918),(800,1040442026653720711),(810,1080995317645164718),(811,1144046262788145326),(812,1144045712428351662),(823,77078356160951922109980862),(828,2109620691382391131180108429336597),(841,140203706269907),(845,9335178533160573698252),(857,136904701681880),(863,1751969532534800442),(888,140203706269886),(889,138553767559237),(890,631423777164660390964994629766),(896,1751936540138848260),(897,140204578291884),(898,1769950938648330244),(899,1787965337157812228),(900,1026930676672798748),(901,1751958533056086060),(902,1823994134176776196),(903,3318039),(904,1842008532686258180),(905,1053946229137195173),(906,972865490711019612),(908,3350793),(911,3318029),(912,262470492037476321796196261893),(914,3318031),(915,3350799),(916,163423802254450953630540414980),(917,3252501),(918,72542227479263313241055260),(919,3186967),(921,3252503),(923,1067481767030931621),(924,3350807),(927,815237302917267484),(931,3318049),(932,3350817),(934,3252517),(935,3285285),(937,3350821),(938,3186983),(940,3252519),(941,3285287),(943,3350823),(944,1769972931565568044),(945,132506453000292),(946,1783483730447679532),(947,328068759903731764166851854351017823445022),(948,1819512527466643500),(949,1842030525603495980),(951,1769946542883889170),(952,1819486138784964626),(953,14352044320389790793794),(954,14499618272979467206722),(955,14794766178158820032578),(957,3219773),(961,3350845),(962,3187007),(965,4722875446808518713392),(967,3252549),(968,3285317),(969,3318085),(971,3187015),(973,3252551),(974,3318087),(976,14942340130748496445506),(977,26643038307),(978,14610298737421724516418),(979,27112800355),(980,128658364154028),(981,1837537925454839866),(984,548917),(987,3219805),(990,3318109),(993,756685010740740136),(995,1819523526945357882),(996,3219821),(997,3285359),(998,1026900988382969956),(999,33853944744784538091667500),(1000,900800198816596040),(1006,864771401797632064),(1007,138548264091780),(1010,1143994578694602878),(1011,1080944183911415920),(1012,126453636186244),(1013,684627416702812184),(1014,810728206269186100),(1015,981897982155816976),(1023,140203236270255),(1024,139103925969041),(1029,9335043392729313181726),(1039,125359158239381),(1040,3984965149811403989012),(1045,2656623894335192104964),(1051,999895335282401422),(1055,9224362934887817478184),(1056,3984965149812410720297),(1061,262470492037476336092263399430),(1069,125906229469332),(1070,711649014467035166),(1075,53882311630898),(1080,905316444572688532),(1081,1071984270167023791),(1082,9335097462319832539309),(1083,9224227824150619873437),(1087,3837377668281373466665),(1092,8892375589155761586312),(1099,8194410430912637683901780034060317),(1104,8275480637928382427505198761320476),(1109,1551056863040369432828340903937312129544691879989157036060),(1110,1085494517279432839),(1115,1468223511134265350),(1121,1134992872366907445),(1122,4722659250933506220053),(1123,1026930674324283433),(1125,2150098844208105591415719610859524),(1126,1139516267297243166),(1127,1148557009375518942),(1128,2150098844208105591415721020260358),(1129,302331803215847332919562523947816474683699181455409170),(1130,3468222088432792543236),(1132,1116972980930379896),(1134,1117012568181407864),(1136,1085493417767805061),(1140,8855252377839759532060),(1147,784732759928838294830098661916869467472483349374622162948),(1153,11693429349792241901164481240085228288833195532292),(1159,17114833055),(1161,1135039612751691806),(1163,1080934837189615646),(1165,22016455572359345734510957788409183065602837872644),(1172,846776247090651269),(1173,32989308690457),(1174,869294245831483545),(1175,1000343807017002160010809196548),(1176,1071984270166614182),(1177,140204511707358),(1178,576530579479601183),(1179,140204713017564),(1180,1062970470419120180),(1181,1067452075250319412),(1182,76473745654669071571763400),(1183,138549270151198),(1184,118757927362696),(1185,972883633055670408),(1186,119305065267224),(1187,140204712886460),(1188,1116981226327506974),(1189,1085489570752692425),(1190,1148557007965921461),(1191,4686022500403527557182),(1192,1148557007965823149),(1193,17114120351),(1194,17114218655),(1195,8596867351469420511256),(1196,7084351434311667490839),(1197,977386682523910208),(1198,1144033612632408136),(1199,977367990826237982),(1200,140204713017532),(1201,19948382936384840604368900),(1202,135802303979668),(1203,1053948428160475305),(1204,1085473625686220960),(1205,70377267904603),(1206,1085488469965537433),(1207,977366891314610204),(1208,16712007896),(1209,1139543212245614780),(1210,262470492037476332793191841836),(1211,9408924976509412130988),(1212,2039961),(1213,9408893441963420016797),(1214,1085473625820594345),(1215,9408924974860010389679),(1216,1139548159443738805),(1217,139095536541757),(1218,17114316978),(1219,12752068743),(1220,106114214781063),(1221,140200685854862),(1222,90713736257556),(1223,1044962122311188646),(1224,941309501624598536),(1225,9335106464568734785710),(1226,1053947328648847525),(1227,1139543210634739869),(1228,8855464059666629992472),(1229,1040442028197224580),(1230,139100368904340),(1231,12752117929),(1232,140203437580460),(1233,17114800360),(1234,810736453880905780),(1235,139100838273117),(1236,9335137999664684245168),(1237,17114218662),(1238,17114800281),(1239,16711999689),(1240,139104999612573),(1241,631421964108021909092408885384),(1242,9335137996364538290345),(1243,1139516820409262233),(1244,454896551270359060),(1245,7969898751338826858641),(1246,7969898751339095335045),(1247,1148557009711120606),(1248,900803498021822473),(1249,1044962122311188649),(1250,623994323983129723818510745796),(1251,1139539361270243502),(1252,2150183033198643116711202311913476),(1253,12148048020),(1254,9335097462319832735940),(1255,9335097462319832735908),(1256,62871706505693199774892168),(1257,1108014163341598868),(1258,1126026915603955899),(1259,1062977070778040389),(1260,1062977070778040412),(1261,139100368904339),(1262,3837377660034230853670),(1263,4169419053361002782758),(1264,1148546560592019625),(1265,139100368904325),(1266,9335106470616115765405),(1267,1085496166010060957),(1268,1026930679088717888),(1269,1613916),(1270,1148557009912316094),(1271,6778749001),(1272,98966515687445),(1273,869298093920936096),(1274,9335079442971306139816),(1275,8191210155471317229725),(1276,1026930678283411508),(1277,5132046386041928847735396098187420),(1278,140199679279263),(1279,12617949348),(1280,9076816013242425368754),(1281,65799382254253226935049572658820005932),(1282,8634116660276118233255),(1283,125906229502109),(1284,1085496166010232992),(1285,4169419059958408093734),(1286,1080949679992283157),(1287,103366241173637),(1288,99517749108884),(1289,29140413874201),(1290,9335097462319832473764),(1291,576530577600528435),(1292,1148546562806874247),(1293,1126004373065261210),(1294,1148557009711120574),(1295,1040437078246555688),(1296,8191075032088595030158),(1297,113260906021007),(1298,9150670550130689835160),(1299,1053944579265773709),(1300,4722938507100114632751),(1301,136905708339401),(1302,16712007911),(1303,136904768807128),(1304,113260906135695),(1305,4169292949822187552793),(1306,3837251556495415623705),(1307,139100369068205),(1308,16712081639),(1309,1144019871287582878),(1310,1121523316177813670),(1311,9408915966561176993964),(1312,4563640345),(1313,140203437596829),(1314,12617949317),(1315,6778593300),(1316,77077654945958849548648596),(1317,8892393620047616409767),(1318,900799093062967305),(1319,106115557138606),(1320,1053948428361777309),(1321,9408915964908486393908),(1322,3984965149811403989017),(1323,71335183677961894102401192),(1324,1026930679088676884),(1325,864795044452089920),(1326,135253286338695),(1327,1144046262788087982),(1328,9408979020804653924583),(1329,136905708331209),(1330,2821384588366965771981725638846888177237434432),(1331,1053948427489247389),(1332,1139529466739499168),(1333,1026930678283272212),(1334,1026919675986346004),(1335,139654889455711),(1336,118757994471557),(1337,8781442908838572581009),(1338,138001327235220),(1339,139100838862916),(1340,1085496166010290336),(1341,1108012514678292655),(1342,106114684674208),(1343,75564874335441879278280861),(1344,9150490359409638965264),(1345,9076843046387409870919),(1346,1035937876733272169),(1347,1139548160853319868),(1348,9150584980634231570577),(1349,62870636653088118829883528),(1350,549957119701209351865102007481517761503276),(1351,1139516820744831124),(1352,124807187701924),(1353,77077581330140232613699719),(1354,124806717800596),(1355,1076466426565746848),(1356,1067474072463057056),(1357,1085498367650898096),(1358,1085498367449571504),(1359,8449626707038779580580),(1360,3837283095438514528273),(1361,1085473625216491680),(1362,1080989263015518249),(1363,135255433822343),(1364,8191210148874247463057),(1365,9372054003608532197524),(1366,1031423832416747653),(1367,135255970693295),(1368,140204712542383),(1369,8191345279405808418961),(1370,1139548710138978476),(1371,15503704245),(1372,1080943079768596521),(1373,122057536045215),(1374,12752134319),(1375,140203437498540),(1376,8892123365033083240584),(1377,8855121781692070961176),(1378,17114341557),(1379,76473266007791356970631325),(1380,1148557008905412789),(1381,9408924973760431792305),(1382,1135039057156775977),(1383,8412616116501197168692),(1384,74357276694911356073320595),(1385,1053948427489345695),(1386,8855337958878606925848),(1387,977380085454143540),(1388,1139539361538744494),(1389,140203437473964),(1390,136905708331237),(1391,12953444512),(1392,12953370783),(1393,9408947495606255337644),(1394,4505289598187145613911249365095012724715667500),(1395,1144046255405473857),(1396,1135039056150732865),(1397,1080973869852729385),(1398,138546921242654),(1399,9335115476717939490980),(1400,1144052859924390009),(1401,125355601207437),(1402,16711663797),(1403,2040040),(1404,4686017966015292637215),(1405,4722659245985703919645),(1406,4563836957),(1407,8892303531561723437192),(1408,4686017966014822866973),(1409,9408924974860010840240),(1410,9408924974859943280809),(1411,14942340133497141215263),(1412,1144039663100477509),(1413,4464621008333893271569),(1414,99517144965253),(1415,8855464075059792781364),(1416,9372026978707803414633),(1417,9371972920119112179817),(1418,8412616104406569263134),(1419,1080989268317249641),(1420,1144052852475240513),(1421,1135039062794510441),(1422,1080990362527146085),(1423,9408924973760431595656),(1424,17281992418925108971634310212328022020),(1425,76473192193778621430956192),(1426,564567155770944677131247132820),(1427,564567155771003225575670390932),(1428,1148557009710989502),(1429,9335079442970970595496),(1430,32946918338680239438708780),(1431,1220676),(1432,1117018059497611305),(1433,88859884880640649560621062),(1434,138550612328478),(1435,106115690905630),(1436,76473782543651419803058348),(1437,139102986404027),(1438,10847153912244867235846),(1439,140204712763580),(1440,981897982156210240),(1441,454907547728814105),(1442,1144034165945630846),(1443,62871559003799854209179781),(1444,1810452),(1445,8744333213820420685904),(1446,96114288686335684382146590),(1447,4746623650774252489188737853563013),(1448,869298093987987615),(1449,576530579479470127),(1450,118760477499525),(1451,576530577600421935),(1452,70377267879998),(1453,103366241058964),(1454,12617949332),(1455,140204712902815),(1456,58830852235300),(1457,9334867742999473291292),(1458,9334921795541388165266),(1459,22542136057861),(1460,106115557138460),(1461,139101174407316),(1462,9408924972660920287408),(1463,999920077045498001),(1464,139101174407332),(1465,468429892825489444),(1466,123615100210474892734382084),(1467,6450123204999184525915208787804190),(1468,1139516265216991296),(1469,74962293223237856001622136),(1470,139102986404019),(1471,9335043399330074755220),(1472,70377267880030),(1473,572023679438299195),(1474,54710091988563472389840921),(1475,172883549261457649749014576386694810533954),(1476,3837283095438648746009),(1477,8634058124478226407589),(1478,328785314934104084),(1479,1026940575633997924),(1480,3837377657284981891077),(1481,860257906095767646),(1482,44531004028663239178086170507977293828),(1483,497706605884873588310320414736),(1484,576496489585696785),(1485,468396903651024903),(1486,16510263462),(1487,1148557009375109293),(1488,9335137994715271078064),(1489,1837530228068040750),(1490,14905446628855839596585),(1491,9335043392727232929856),(1492,9076883579334148505775),(1493,106115489988783),(1494,106115489988767),(1495,9408979020804452499637),(1496,1053947327843500191),(1497,579421832443704351003906179112),(1498,9335183041156771053688),(1499,626472622171531067616874700920),(1500,1139543212245352635),(1501,1026924081281597608),(1502,9076883578782177681577),(1503,76473782548158315616444590),(1504,38689795678274732551675952),(1505,77078356138430072930951349),(1506,1080983771162443888),(1507,71637415128356456089854150),(1508,6107160601),(1509,9408979016955758813352),(1510,1108012513872961695),(1511,140204444549336),(1512,846776246755033235),(1513,99517748903973),(1514,15503605929),(1515,7674638256168252850309),(1516,359359448576938017874865097664651769987076),(1517,1107989973884592297),(1518,1886434948814516603542531513442310),(1519,972891332455694495),(1520,534850852172197961263905538088),(1521,7969898762884168753285),(1522,7121258456354156347432),(1523,1148557009174216876),(1524,1139548160853319900),(1525,76776124413268102300434532),(1526,5132043907440770968580061383622800),(1527,1139539361538506911),(1528,1139543212580937888),(1529,1062975421309026341),(1530,579421832443704351003906195496),(1531,9076770959651415163015),(1532,8855464068462723014696),(1533,972864940955279495),(1534,2109618206736825469828021998370820),(1535,247610980104290664207699984388),(1536,1112481478145597574),(1537,9335178527112722612397),(1538,21270224078384806609713735675461222444),(1539,549707644132965457774102315142),(1540,5903647211510018154564),(1541,1062977070912282788),(1542,136905708413157),(1543,972888031773327513),(1544,6678478045741919027240),(1545,1121523316177813639),(1546,1148557008905666741),(1547,16711999717),(1548,262471701406026817888745365508),(1549,1148546562739552428),(1550,8633945526240131063985),(1551,1085497268139270320),(1552,76473192157749824881803424),(1553,99517749108828),(1554,9335178530961952776366),(1555,38689795687281930933903377),(1556,1085489570484134048),(1557,6376087572),(1558,1416262034054276722628943355316030987315650583),(1559,1144046262788145329),(1560,70729281737444505093890196),(1561,999920078052401305),(1562,238707824627228694),(1563,122060555944017),(1564,8818543570815791923359),(1565,1085489570752233617),(1566,8449455562006669197445),(1567,74357719601440902302261449),(1568,9408884439714182586569),(1569,98410317651988),(1570,1031427680908943508),(1571,1148555360108077278),(1572,8191345279406211408032),(1573,8892384605701603426437),(1574,860257901934510128),(1575,972888031169290375),(1576,8191327260058758414495),(1577,35737685082141),(1578,747667915411505246),(1579,105179977806236200443584537),(1580,110512261300377),(1581,9335137974921444171929),(1582,9408979016955222040750),(1583,1148557008569901229),(1584,140204712566941),(1585,106115624304793),(1586,118760209064084),(1587,7969898750789071044753),(1588,761195758468890769),(1589,161631229501446),(1590,16712007833),(1591,106113610014769),(1592,999920078052122781),(1593,1031427681311695017),(1594,626470506366951372618804306077),(1595,1031430430090764457),(1596,5963751411892294659725854567874564),(1597,1139529466739392672),(1598,1085489570752569504),(1599,999920077515251865),(1600,8892393620597372231855),(1601,184665178586120209),(1602,127006345150630),(1603,1148557009375502556),(1604,548886),(1605,1135006623040782366),(1606,9408924974860010840272),(1607,127005539819679),(1608,55530236583961),(1609,8117436686676624883865),(1610,1044962122512498852),(1611,8117540284314816872607),(1612,1139516820744773780),(1613,57179504140296),(1614,9371950412021949014169),(1615,9335097462319832506541),(1616,38689795687281930933903401),(1617,972877036053045401),(1618,9408911461862038323398),(1619,1416262034386664851205426533259225969113341956),(1620,17114341542),(1621,15053034108739421585474),(1622,1148546560793223321),(1623,8560329674634894049415),(1624,9408924972660920205478),(1625,1139516820744962208),(1626,8892330563606056345760),(1627,8892375597402300121224),(1628,887308094182588581),(1629,584377824689863841435209760933),(1630,71335183677961894706446504),(1631,1044962118485704840),(1632,1148557008905445529),(1633,1159774879056768833743189201503750732925419524),(1634,127008962560169),(1635,981897982155882520),(1636,626473226376236005192212324511),(1637,1053962173599522951),(1638,1080990362527146057),(1639,138551418470430),(1640,9335178529861501706414),(1641,113262449524879),(1642,626470204209004165997714604097),(1643,6308487193),(1644,1139540463332106397),(1645,131957436235919),(1646,1468218013576126470),(1647,8523079705),(1648,1031423832416788613),(1649,16712122569),(1650,2040009),(1651,1107991623152033961),(1652,4722659250933036425233),(1653,869299194304913561),(1654,8560149533948669903012),(1655,11745435807),(1656,8892123361184792559752),(1657,1148557009174192318),(1658,1148557009375518910),(1659,75564874335441879278198931),(1660,8560329680133324923046),(1661,130305551278212),(1662,1148555359436914878),(1663,761196308224704647),(1664,127008962322503),(1665,1139516821348810909),(1666,1139543212446818480),(1667,1139516819134160945),(1668,617050328923709508),(1669,15089905049198064107526),(1670,74960817064825511073480744),(1671,1139516820744937641),(1672,76469022657594832114327593),(1673,626470203840285489743847989396),(1674,139105000062996),(1675,1139532214645030940),(1676,136905775120448),(1677,11693429349793072770091231431369634905168231317508),(1678,1148557008368713906),(1679,1139543211641315501),(1681,32040224014508261408079938),(1682,2576145826152864654291689389236290),(1683,76473413554707504536199316),(1684,1044928033289609351),(1685,9371702663459204046949),(1686,98966516703367),(1687,311992929939422357805041467422),(1688,76771438552926975259410462),(1689,1648386740299874343),(1690,10773348927599706152964),(1691,1148549312122667180),(1692,1139548160517439645),(1693,1085489569745600669),(1694,4722875446807511818279),(1695,1148538865151713440),(1696,21269940117222111009066642534304415810),(1697,314468810017930061361778638892),(1698,1053962173599064197),(1699,1139548160047939757),(1700,9335178533160036696237),(1701,35736208482312),(1702,1044931881915850887),(1703,136904835407972),(1704,1035920832221872144),(1705,9150292209824074612856),(1706,44863351597381040143491275976083636230),(1707,1108016365720871081),(1708,1139548710138904745),(1710,576530578674409534),(1711,16712130686),(1712,9335137999664684048585),(1713,262470492037476332790507159556),(1714,1220700),(1716,571989053166296435671879008280),(1717,139104060407987),(1718,8781690621112601616550),(1719,8744747577974843482260),(1720,8523472969),(1721,30226798274494133749325845),(1722,17594266624020),(1723,35736208482324),(1725,1135012667871666289),(1726,2150158270770895451292580360273924),(1732,130857387729065),(1733,113263121064073),(1734,3837377666631099293704),(1735,1613844),(1738,262470492037476336092599304198),(1739,6174449689),(1740,14905541226988472623148),(1742,123315119551120691390152770),(1743,3837377684774584492037),(1744,16711999704),(1745,106114684551327),(1746,4722875446808921350192),(1747,1148555359906750654),(1750,15089747436954733191188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2de645a8b790ee5 0x169c2a88b590ee5 0x2de416d83dd07ca 0x322a1f2c53b0f6a) (w 0xf9448a85670aa2 0x2dbc3fe43e58442 0xf940dc81b7115e 0x49420285350a96)) (q (w 0x9412382430832 0x330c5b381ad003a 0x142461586110932 0x2e14283831b0076) (w 0x6b46598cce87cb 0x91c16182430442 0x740128b6707ca 0xec18d81251986))) (q (q (w 0x12643088b851856 0x20221f2c5070a12 0x6b44e488e716de 0x12dc034805f00c6) (w 0xf94288813b0272 0x30ac29a84050932 0x152c01d85070a12 0x2bc05043e5970a)) (q (w 0x5640ad87dd04ea 0x2d8c0c580310522 0x22f40e68399031e 0x2be0288859107a) (w 0x3f409980f117f9 0xc6c01d812707ca 0x2d662a388bc8b4f 0x169a057c83d015e)))) (q (q (q (w 0x34d45cd44038806 0x169e3a9808f0e22 0x2be23f8491015d 0x81c5cd4b63916a) (w 0x97c30e874f0012 0x1d3e25b846084bf 0xf7416d874d1405 0x185413c82c51a6a)) (q (w 0x12dc09e874f1736 0x97c2d3879f0a22 0x2de602c84608e9b 0x2d8c37c8b9b8e9a) (w 0x3e4077854b0aae 0x11fc24a86030f8a 0x3c464485a704be 0x12dc18d803b01fa))) (q (q (w 0x2e1428f84030a22 0x251a5b1c3e50a06 0x20f445e88bf0732 0x1f1e3e386869917) (w 0x180c6458b791a95 0x3e412f847f092a 0x3c464485a70a22 0x140c29a831b01fa)) (q (w 0x12dc28f8b630aaa 0xf942018b850a22 0x15340574b638076 0x2ff2057c8b50a96) (w 0x11d40f480690866 0x3bc0578d218aae 0x2e1428884b701f2 0x100c64485a70f8a))))) (q (q (q (q (w 0xc6c1f280fd01e2 0x2e6a057c8b50076 0x153437c847f082a 0x97c2d38511096e) (w 0x348407e80f11912 0x1f1428884b704be 0x3f40788c890b4e 0x100c5c280af04bf)) (q (w 0x141418d803b07ca 0x2d6464540af96c6 0x2fac4294b59907a 0x1445d74b63924e) (w 0x2fae2f688889737 0x2d646a5806916f1 0x3f407c80af0aaa 0x12dc64483e501e2))) (q (q (w 0x2be5c284030a22 0x100e422840911f9 0x2d660778b6916b9 0x6b42b94b7981f2) (w 0x34d41224b8589b2 0x2de40574c8b8486 0x123c43340af87ca 0x1c343df87710a76)) (q (w 0x49c091849908ca 0x2b44e8801287cb 0x1443fc8c11172e 0x56404e8bb290cf) (w 0x157c433818b031e 0x1fe427b81cd0ab6 0x60c069486780a2 0x2e5c0d2c0ad034a)))) (q (q (q (w 0x20da4e8c7f91822 0x56c04e82750242 0xccc0c5818f042a 0x13dc43389d10243) (w 0x220409f81bd0ff2 0xf9400c8419003a 0x21f418d888f0732 0x73418785351106)) (q (w 0xec5c180511072 0x35dc42a85070a12 0x1f0a1f2c0af0a1e 0x5646088383187a) (w 0x7fc0d382350466 0x22441e989fd0ac2 0x220c41c81cd07ca 0xc3c6bb88550076))) (q (q (w 0x2ffa1f2c051015e 0xf9241bc01d088e 0x49c41b813f0372 0xec287850d0246) (w 0x141c284849910fa 0x5645fa43e5815e 0x69c11a84f302ba 0xf4c4fe81ff0ff2)) (q (w 0x1144448857900ca 0x12bc25985510a36 0x11945ff847f0886 0x21f401d812f0d56) (w 0x141c2848499110e 0x21540e68c2b0a96 0x142c09381231aee 0x144057830f07ca)))))) (q (q (q (q (q (w 0x144187812080cb 0xe0c1e78aa88243 0x1fe427b89d10242 0x74440813f037a) (w 0x220c03280190832 0x141c29a85090076 0x21540e683e50a96 0x19602880af1aee)) (q (w 0x12dc00e84471391 0x4fa0ffc5110276 0x36744484867803a 0x223c00e890f08ca) (w 0x19441c81b9027e 0x21541f28c2b03fe 0x221c43e803b1aee 0x2bc28385090932))) (q (q (w 0x9d40ad81a280cb 0x281c60882af009e 0x2d741e08b51066e 0x1441c5812510aa) (w 0x143c61581fe8347 0xf9628385090932 0x49442a81cb0345 0xcfc344883e8347)) (q (w 0xf9409288550782 0x141c29a806510f6 0x2bc01d888710fa 0x72e239846080cb) (w 0x274643e883f861a 0xd4434386b90699 0x1054218848f08fe 0x221c18d850313a2)))) (q (q (q (w 0x14343ca887d0e1a 0x274623c846086a3 0x143443e8a078a76 0x2aa6286887d0396) (w 0x22444a7834b0d0d 0x15cc23f85610a42 0x146c24784d9092a 0x2aa4221843108a6)) (q (w 0x14341a885050a6a 0x1c34443831b0d56 0x20e40e687bf10fa 0x85409080a086a3) (w 0xe64199818f0432 0x124444785470243 0x152c42a81cd061e 0x15cc2a3888e9553))) (q (q (w 0x110c228851b09b2 0x220c3558aa917fe 0x21540e6887d01de 0x15025bcc54b1072) (w 0x48444745418a3e 0x141429a85410922 0xd442a5850b16f2 0x20e40778883039a)) (q (w 0x119443d830f10aa 0x49c09281330346 0xec441887d025e 0x3e441c80f101fa) (w 0x1cda090c0af00ca 0x166c2cf83430466 0x16042ed82250b76 0x15fc44286870d52))))) (q (q (q (q (w 0x7a44e4878d0a4a 0x221c43e8881061a 0x104c25b842f1106 0x15341a641a380a2) (w 0x68c219871108fe 0xc6c25b888710fa 0x143c44188551552 0xb7c33441a38a22)) (q (w 0x2fac037888b11d2 0x220438b84930936 0x1042238705106e 0x104c0d18d4b00aa) (w 0x3bc01d888310fa 0x3e441c80f101fa 0x484288842f00ca 0x159a0d1c0af10f6))) (q (q (w 0x144425b888710fa 0x13ac26b41e98a3e 0x9d431c80b70026 0x56c05086610f86) (w 0x63c445815d02b2 0x21540e6817d0316 0x8544488cdf0df2 0xe645ad89470432)) (q (w 0x124424a849d111e 0x68c282853503d2 0xec441812f0d56 0x19407c883901de) (w 0x1444217850f0a96 0x144057887b0242 0x20e41c58b5c8077 0xec03280ef01f2)))) (q (q (q (w 0x101c503403b815e 0x1264093841700cb 0x2dd43df85070a12 0x143c091850d080e) (w 0xaa412240af82ce 0xe1c16388ab0243 0x216445e81c312b2 0x143c092812f1162)) (q (w 0x5f6028829b02ce 0xcf435486a71215 0x884152894f0347 0x1da40be8ba5146a) (w 0x148434383070612 0x2dd43df853b08fa 0x10c409f81670e86 0x2cf40fb870d0f4e))) (q (q (w 0x20dc382875717fe 0x143420381270246 0x14242838b210932 0x1ba2057c0af0a1e) (w 0xc1c341833b0746 0x12e44598a130d52 0x22f423f81fd119a 0x143420388b51126)) (q (w 0x7a6203846082fb 0x2e94112c89707dd 0x22a21a8cb830df2 0x150642b88a7121e) (w 0x7f439bc3730655 0x11ec1a88541112f 0x14dc0be81b903d2 0x141c24c812500ca))))))) (q (q (q (q (q (q (w 0x2dd43df81270e1a 0x143c091850d080e 0x253a0bec509082e 0x243c29088531b32) (w 0x20f441a88510a76 0x22d460c48ab9092 0x10c420385370372 0x2cf40fb88ab0a1a)) (q (w 0x2c8441b8bff027e 0x1efc3ab80af02fa 0x48c5ba87050e1a 0x101c2878125024e) (w 0x141c28484990a1a 0xde4133877e815f 0x284c195830904f6 0x15020bec8b51126))) (q (q (w 0x4941ef832b185a 0x1dfe0b9832a84cf 0x143c133889302fa 0x91c14e85090a0e) (w 0x740128b670486 0x2be28480af083a 0x227c4498ca70a81 0x49405780ff01fa)) (q (w 0xec28684070a1e 0x5f637b8660815f 0x1d4133c0150fd9 0x17842358d0500fe) (w 0x156c0be88a305fa 0x163c3fd84f70aee 0x104c09f8b3d036e 0x1fe028889d03b2)))) (q (q (q (w 0x1b9c3708b571699 0x178445186f70cce 0x18c3fd84f708d6 0x12bc25c807f00aa) (w 0x14dc23f8cdd113a 0x229c2a089f900ca 0x10bc092889f10ae 0x11943df879f07ae)) (q (w 0x49c38287870eae 0x1434203850f0246 0x141c24c84130a6a 0x19628484170b0a) (w 0x1b6443689fd124d 0x185c11086f700ff 0x1da40b382c913ba 0xc241b4861f06f2))) (q (q (w 0x182430c8285060e 0x29540fe8a130656 0x494097841700ca 0x1e0423287d707ae) (w 0x143420381230e1a 0x126429a850f024e 0x322032c5070a12 0x1da41638245054e)) (q (w 0x11f429086870612 0xbf629d80970386 0xecc48786e91231 0x98c3058865122a) (w 0x5cc60c892b0c1e 0x2cf40fb82fd0a6e 0x4fc22284310f4e 0x194590883717fe))))) (q (q (q (q (w 0x1efc38683d7024a 0x1e1c3ab874308ca 0x48c380871b0e0a 0x143c093850d080e) (w 0x19628385090932 0x31e42c282e91a25 0xe4c1fe818b02b6 0xf040f088a70a8e)) (q (w 0x27c4099805110ae 0x1d4403280ef01fe 0x48c382870d0eae 0x101c2878125024e) (w 0x156c13340658a1a 0x28c2bb84d3015a 0x2bbc3fd862f09ee 0xe4441d821b036e))) (q (q (w 0x229c1e083fd0726 0x6b442b88991136 0x11f429d42fd80a2 0x1e0438587bd08fb) (w 0x5cc13d83790ef2 0xbf4509832b0612 0xa74161853507ae 0x10740128243048e)) (q (w 0x142420984990832 0x3f402f8b670a0e 0x49405780650032 0x7fa032c03b0a1e) (w 0x1014308889f1986 0x18341858686815f 0x4ec1f288370c1e 0x2e1409f44d38a22)))) (q (q (q (w 0x110c0348b890a36 0x4bc091850b17fe 0x134c20286110a96 0x14d46158611015e) (w 0x141c2848499080a 0x11946ce8540815f 0x1fea269c89f024a 0x4e403181ad16de)) (q (w 0x152c4fc84d30276 0x126420285351856 0x2bc2c285070a12 0x88403f46178d56) (w 0x187c2a882c913be 0x4e43eb847f024a 0x5cc5ba870d0ed2 0xc2c184836904e2))) (q (q (w 0x284c19585ff060e 0x7f430486190b0e 0x30ac308861714aa 0x142424c84050a6a) (w 0xec35580af0a0e 0xb6c501407f80ca 0x15446cc8135058a 0x1c1c2a08d8d0df2)) (q (w 0x49c09281330e1a 0x3fc44f889501e2 0x2f242a68540815f 0x352c54685408c2f) (w 0x16416782db174a 0x1e84388808f0fb2 0x227c44a847f0eea 0x6b461d408f8c2e)))))) (q (q (q (q (q (w 0xb6c09e87fb1146 0x1214309805905b2 0x151c05785110cf2 0x22544f8854b114e) (w 0x1c343b840af81fe 0x10261c98408890b 0x16140578893114e 0x3bc2a5812f0d56)) (q (w 0x228a057c0ff13e2 0xb6416d87fb1876 0x15040e686f9026a 0x227c44a812510ae) (w 0x107a09ac8a70a8e 0x180c3a6805980b2 0x150428286f9092a 0x2bc2d3879f04be))) (q (q (w 0x144425b808f112a 0x3c42a589f1026a 0x1a402c408f81fe 0x144425b808f1a96) (w 0x169c3cf854b026a 0x2bc4f880f1112a 0x3fc032889301fe 0x28202cc07f0076)) (q (w 0x146c27184f7001e 0x15d414c862f0d86 0xe4c36a8577031e 0x1440f085470606) (w 0x3c0098266811f 0x16404788a6826b 0x3fc4f880af1136 0x4bc01d807f01de)))) (q (q (q (w 0x166032854b0d56 0x254c0dc86071151 0x215c17e889f1126 0x65461580050032) (w 0x104c29a806516ce 0x107420c85070932 0x91c16182210276 0x3f428480250486)) (q (w 0x1fe02c805f0076 0x2be4ac88b51a85 0x97e3b087571679 0x90c12382fd853a) (w 0xf0464289008b4f 0x9ec05785a710ca 0xcac183830907be 0x88414e807f1426))) (q (q (w 0x12640128243048e 0x141c284813b032a 0x407e805f16ce 0x160328059000a) (w 0x101c02ccd0b08fd 0x2ffc218847e80bf 0x101c093812308ca 0xdc4100832a80cb)) (q (w 0x1b9c290826c80ff 0x2be37c8d99129e 0x1fc232826d8e1a 0x48c24c80ff083a) (w 0xe8c3d44603824e 0x2bc4a78277110a 0x1194032870d0a42 0x48c24c888710fa))))) (q (q (q (q (w 0x285a057c051024e 0x94509832b07b6 0x180c41b813f015e 0x21ec07688910df2) (w 0x142424c888710fa 0x143443c80ff0a0e 0x49442a81270246 0x2be002803b0a1e)) (q (w 0x48c286887d13a1 0x105c20e850f024e 0x1443c80ff0a12 0x17840ea46078076) (w 0x5f414d888b15b2 0x24ac100858f0ed2 0x6dc0b987f90656 0x105c44080ff110e))) (q (q (w 0x1784444420180a2 0x5f437b8d1a8c27 0x4fc02a86131116 0x12e4447853b0402) (w 0x181c23f888519ba 0x141c24c8413110e 0x49442a850d085e 0x49c091870d015e)) (q (w 0x1efc3cf84171102 0x3fc284841d08ca 0x21f401d850f10f2 0x49442a834d000a) (w 0x13f2100c0050a1e 0x15ec0f98c7b0c46 0x146c1818393017e 0x110c41c81c3111e)))) (q (q (q (w 0x1c145ff85370e86 0x221c43e812f00ca 0x49c09184990a6a 0x49442a81d907ae) (w 0x27cc1a044fd9106 0x1b541fe86891326 0xda4447860780a2 0x94509832b060e)) (q (w 0x80441b813f09fa 0x215405781d90782 0x14340918127024a 0x126429a887d0a1e) (w 0x21e407f85070a12 0x2be00286ab0076 0x4ec09c80410341 0x68638c84650a22))) (q (q (w 0x68423f85510699 0x221c43e841d082e 0x30ac28385090932 0x21ec6bb8855015e) (w 0x1401d887901fe 0x7462b80fa8403 0x11fc3b984650f6a 0xf9407688910aa2)) (q (w 0x21ec6bb88550402 0x142424c888710fa 0x3fc0578c2b0a0e 0x3b601d800510f2) (w 0x10403781b70bfd 0x1194288813b0272 0x12642a8847f0e32 0x105c20e8c2b0a0e)))))))) (q (q (q (q (q (q (q (w 0x223a037c0ff0a12 0x224435383c31652 0x21e4443887d00de 0x2bc2a580050076) (w 0x13c1a0420181da 0x22140ac86a90f86 0xcac18381731072 0x7401280fb1426)) (q (w 0x3fc43e84650032 0x27121a6c12510aa 0x1a4428d84ed08c6 0x1bbc2ba8577144a) (w 0x154444886a7121e 0x69c0d4834d08fe 0x49442a81d90782 0x3b410083e51106))) (q (q (w 0x21f4057854b1856 0x12642098535110e 0x21e407f85070a12 0x1aac097803b000a) (w 0x8d4642403b80a2 0x54c08a87eb104e 0x258c18781cd01b6 0x253c49a83a3102e)) (q (w 0x207440a88310df2 0x1434023802d1036 0x2f443ee40af8b0a 0x50c0c7807915e6) (w 0x77408885b3004e 0x22bc41e88bd12b6 0x2e94481863e804f 0xeac20f879d0fc2)))) (q (q (q (w 0x2e0c37c894f12d6 0x3b623c850d008e 0x2bc07680271125 0x143c01d85210a6e) (w 0x10742c284990a6a 0x1adc4d840af882e 0x1ed43b984b90dc2 0x126401688150a76)) (q (w 0x3662076c8310a1a 0x5cc03683e91b1a 0x1c645d283510376 0x2e0c016847f0f42) (w 0x14d436a42018df2 0x1be437086b70a0e 0x8cc1878c84869b 0x209c1d1834d138e))) (q (q (w 0x3b410084b91aba 0x11c28384991062 0x105c20e850f0a1a 0x207402886f90a12) (w 0x313c3ee40ed9036 0x4a442c81d317c6 0xe8c6ae434d81b6 0x1aa435b833f14ca)) (q (w 0x22bc2c2842f11a6 0x143445984b9082e 0x1bdc4b688b888c7 0x1c44231847e89fb) (w 0x22f44ad834d0e1a 0x11c01d802d115e 0x118e20b841d0a1a 0xb43b982010915))))) (q (q (q (q (w 0x29c462787e88403 0x218c47281d30a2a 0x122e187833b0d52 0x122a30bc2db1205) (w 0xeb44b180db082e 0x80425c8d5d0746 0xec01684630df2 0x143402384990a6a)) (q (w 0x118e20b841d0a1e 0x228c245c1d312d9 0x35741d6861710ae 0x224c37c82010972) (w 0x2bc076846313f2 0x141c24c85350076 0x1614287850d008e 0x2be2848417083a))) (q (q (w 0x20cc40a8c611061 0x251c47840ed9036 0x22ac0ee83990ece 0xb6412081ef04b6) (w 0x1c642c58b3d00da 0x244c34387b70ebe 0x4a43cc879f0f3a 0x118420f852d01c2)) (q (w 0x14d401686fd0e5a 0x3b428680470932 0xa941bd83e88403 0x9040f7826104b6) (w 0x162c59e806d05b2 0x1a1c3bd875f0e32 0x107c07087990f3e 0x804023802d08c2)))) (q (q (q (w 0x161429a80270a1a 0x3c133402781da 0x15ec5348ccb0403 0x20ec28a81dd03e6) (w 0x3b401389f9114e 0x11e428e85210a6e 0x161429a850f0076 0x9e0288417083a)) (q (w 0x4a4133c90f102d 0x209c3288be686f7 0x1444a88947138e 0x206c41984639062) (w 0x141c05785350076 0x217c48788f08c2f 0x12640168d948cf3 0x142420b80470a0e))) (q (q (w 0x22f460a88be8e37 0x271c595472d80a2 0x14448586a9056a 0x1d360288abe8e87) (w 0x1d9e2f084f508cd 0x25443a6477b8a2a 0x328a3a1c7430f03 0x1e04437885303a6)) (q (w 0x1c0409486790a2a 0x1f8629a853b0f6a 0x53c0b68ba507cd 0x1ed429d81b1033e) (w 0xcfc38687010746 0x249c57686a50252 0xb439687431212 0x11c24c85350076)))))) (q (q (q (q (q (w 0x10742c2850f0a1a 0x9c38d84bb004e 0x143c05785070a12 0x328238dc50d0076) (w 0x234e45188ab8dfa 0x12c425c889d0ece 0x4a42a048e9885e 0x1454474847f0e22)) (q (w 0xb438d89f91126 0x11c24c84130076 0x10742c2850f0a1a 0x141c28480af004e) (w 0x27d441840278c2e 0x1f7a057c5851036 0x5140a4810b00f2 0x27d4379851517c6))) (q (q (w 0x1c6e2c2861783ce 0x1bdc33384b911ed 0x105c20e850d0a1e 0x28642ac820091d3) (w 0x1fec16e88e91152 0x15ec0f984d909ee 0x25b46198a691146 0x27e445389a50a2a)) (q (w 0x161401d80af0e36 0x20ca057c05107ae 0x2c9a100c81b158a 0x9a38dc1110716) (w 0x141c24c8535015e 0x38423040278a12 0x183c23d860d0d0e 0xb420e8417004e)))) (q (q (q (w 0x143402385090076 0x6ec03640278a1e 0x22dc29d835118f2 0x1e5c3a987190f72) (w 0x1e543c9878f0eaa 0x11c24c830d0f1a 0x1d4c24740af8a1a 0x38411086871916)) (q (w 0x24d431c89630b7e 0x11ee016852112d6 0x1e943a5875918f1 0x1aa423d878f8ee6) (w 0x10c422388270b02 0x10bc24c802d015e 0x1be4412850d008e 0x13dc5d0447b8a1e))) (q (q (w 0xb6416d87f3105a 0x9441182470586 0x20c423d8419003a 0x14d4231447b904a) (w 0x118e23d88331036 0x1e3a23dc75f18f1 0x14223dcc431088e 0xcfa231c50708c6)) (q (w 0x20b437b86e50746 0x260434486b712e6 0x206c29a8831071a 0x253441848e9904a) (w 0x118c40e88e91066 0x118e28385351036 0x2ffc457895b0699 0x23a6088899c869b))))) (q (q (q (q (w 0x224c29b88f7907a 0xd3421884470f1e 0x11c24c8893117a 0x123c3a5847a869b) (w 0x111c343847b8afe 0x24d44b180af01c2 0x1be42868047005a 0x14843dc80ae9207)) (q (w 0x11c24c802d1206 0x143c016834d0a1a 0x1aa445940af8a1a 0x884187833d0f73) (w 0x1d5c0f749039126 0x240c5c182cf0ec2 0x941238243053a 0x143402380af003a))) (q (q (w 0x98459940af8a1e 0xb640dd86bf076e 0x11e403686870fc2 0x38420f8c790f4e) (w 0x4a457685410f26 0x1e14016804717fe 0x1d4c3c687970eaa 0x126418687950e32)) (q (w 0x1a1c290878e876f 0x11ee5fe80e108f6 0xd341db8431088e 0xd360238499005a) (w 0x2d8a1dbc72d1125 0x321c45147199356 0x1e3e45388a91136 0x14dc34383070e31)))) (q (q (q (w 0xe940cf47198a42 0x4b405481b102a2 0x1ed439987270a76 0x1dcc3d2847f12ea) (w 0x342c24740a9805a 0xe940a7819e82a3 0x1c3c29d812d0362 0x1d5c3ae87b70ec2)) (q (w 0x1c6405484bb167a 0x88414e804702a2 0xb6c16782d90486 0x1e743d340a9848e) (w 0x11e4290841f0d0e 0xb6c054878e8e33 0x740128247076e 0x14d4287834d0006))) (q (q (w 0x2a6057850d0932 0x2be20c84311ac5 0x118c28380a90a11 0x228a054c03b004e) (w 0xd3644c89a512da 0x79c2008adf149d 0x1d4c63c434d869a 0xc343c687950eaa)) (q (w 0xb4c3108660876f 0x337425c834d0dee 0x1d743e4879d083e 0x91c59e82c30eae) (w 0xd361eb83b7004a 0xd3420c843108f5 0xd3602384990a6a 0xede1eb89811669))))))) (q (q (q (q (q (q (w 0x226442b85151285 0x15fc34386b7076e 0xc3407081290f1a 0x15400e8447106e) (w 0x11c24c8535069a 0x26021a6c50f0a1a 0x2b1419e89270d12 0x32a445443b7861e)) (q (w 0x202c2a043b7876e 0x1c0423dc12915da 0x90c0128d350e96 0x1c9e023802d048a) (w 0x884393847b106d 0x126429a802d076e 0xb41a683d7008e 0x30c21a6c50f0a1a))) (q (q (w 0x7740888c930716 0x11ee02883d70e7e 0x11ec4548a431075 0xd34054447b80a2) (w 0x141c284803b08c6 0x1be45c040a9804e 0x1bf416d82f2869b 0x2434643891485e7)) (q (w 0x2464393c2f308c7 0x1cce2838535069a 0xcb41fd86c51329 0x24541c689811966) (w 0xc1c39988b503ce 0x20a444f88f50d0e 0x9c054860f0c1a 0x14428385350076)))) (q (q (q (w 0x2a6388826c804f 0x214a136c8f71179 0xd24343473391d2 0x1c6e0ed871a8e7f) (w 0x214a3a5c3c30675 0x1c6e38d8851129a 0x802136c26d1039 0x2ad238dc26d0e36)) (q (w 0x8d42dd47b780a2 0x1adc5c9833a8f93 0xefc13a47e18d12 0x202e028833b0772) (w 0x40429b85391ac5 0x6c010824691ef 0x1ee63dc8aaa9207 0x1b6c013805101de))) (q (q (w 0xb14167825e9287 0x11c00d80211206 0x5c40bb8af8929b 0x2e0c4a6872912c6) (w 0xec0168943069a 0x1434023802701ba 0x14d439649438a1e 0x254e18789aa8e5b)) (q (w 0x249a4e2c0ed0e66 0x8844e289f392a6 0x235400d80210486 0x914065806c938b) (w 0xea41d281ef174a 0x12c425d8431033e 0x1c5c3ab861d11ee 0x258c382870d0012))))) (q (q (q (q (w 0x4040b8817502d6 0x11c06e802d138a 0x1a1a036c50f0a1a 0x1fda4e2c60f0c1a) (w 0x1cb23fbc1d303ca 0x9c01d894300da 0x1cce39988329287 0x9a501c38d14ed)) (q (w 0xc6c4a1831b16b2 0x12c425c8660940f 0x280e2818a02946b 0x10c4521c51511dd) (w 0x24540f388f7028a 0x11c5038a031062 0x143c4a180dd0a1a 0x9c077803b005a))) (q (q (w 0x1b6c3dc4a038636 0x6c41a847b980a2 0x18744b187b906a3 0x11c004870d0636) (w 0x1c523dcc02d0a1a 0x141402a844712b6 0x105423f47158a1a 0x37407787b8940f)) (q (w 0x280c28280230e52 0x143c2868047005a 0x1ee601d831b004e 0x1ee2163c2c70ec9) (w 0xc6c01380ef16d6 0x29960f38cb294ab 0x1bca11dc23b1679 0x15411d8c8b0b0a)))) (q (q (q (w 0x79c0a281410a2a 0x143c28680470a0a 0x91c0fa89ca8477 0x79c546c14100aa) (w 0x1c143ab831b0476 0x11c418870d0ea2 0x2954016850f0a1a 0x37428280230f72)) (q (w 0x9c077803b0a1e 0xcaa11dca030636 0x20b23dcc1f706e2 0xb6416d87f31582) (w 0x1adc6014a038586 0xe8c1e7894f04ea 0x22dc6024a5580a2 0x1e4c41687971b32))) (q (q (w 0x208c1868beb0f1a 0xcdc1108245088e 0x20940ad8a0314aa 0x7f41b481cd031a) (w 0xc9c40b8029005e 0xc2c094811b0652 0x10bc01680a901b6 0x20a4287850d008e)) (q (w 0x126420985350df2 0x46440d87b90a12 0x91c1ec8a168053 0x7401283290656) (w 0x8d404f87ea8f2f 0x295419b88270f52 0x20940c5818f02b6 0x20540fe8369039a)))))) (q (q (q (q (q (w 0x314c1948327102e 0xa406d830b0252 0x12643dc87970152 0x1434023802d0a12) (w 0x1be440d88290a1e 0x1d92014c0510a6a 0xc8c1b882410552 0x2e941d683e90dce)) (q (w 0x3d4383870d12c6 0x141a501c02d020a 0x14340238a030052 0x2e0c40d88290a1e) (w 0x1e5c05440298df2 0x1be428487b90932 0xec014881c8f2f 0x1c341a840298476))) (q (q (w 0xb44a6872912c6 0x224c5c180dd008e 0x8ec01d8027113e 0xcaa1a8c50f0a1a) (w 0xeba4a6c1f704f6 0x2d5c3b243af8d76 0x1ae423f4a55929a 0x2aa637386e50972)) (q (w 0x91c3428271106d 0x1d940fb83290656 0xebc52a8aa90762 0x2cf40fa8aee94ab) (w 0x22bc52c84470c46 0x1d9c4594ab58826 0x1bdc45c8ab50a2a 0x14d4217879714aa)))) (q (q (q (w 0x141c28484990826 0x1c143ab87110e0e 0x2ad6287850d008e 0x258a1a6c34d1169) (w 0x1434023802d156a 0x2ec255ac34d0a1e 0x168431887a9079e 0x216445888b30b02)) (q (w 0x2aa2560c0510826 0xf6616283d90ed6 0x1b9c35c84b90acd 0x912579c6f9129e) (w 0x1d64186844703de 0xeac6cc87650f26 0xf6662983d915e6 0x7dc5608b830df2))) (q (q (w 0xca419381f503fa 0xb455a830b0252 0xd34287850d008e 0x2ad628385090932) (w 0x90c184827b05f9 0x74194832b048e 0x142455a82fd83f6 0xd34287850d008e)) (q (w 0x25cc4f285ba956b 0x22c435485810bae 0x22e44578d111166 0x151c21786f709fa) (w 0x18f445c49e580a2 0xec41c386e712e6 0x7dc45887650536 0x2b06028854703fa))))) (q (q (q (q (w 0x165c43f828506f1 0xc941d88a1695f3 0x2c863be83790eca 0x22e427d86230cf5) (w 0xb0c16882d30ffa 0x2c9e12d86391666 0x5f41b489731171 0x1a0c24e8495064a)) (q (w 0x2c9c4b586e10a76 0x2b0457c88b11642 0x11c28189e5075e 0x1df41a6850f0a1a) (w 0x40c41e854703ba 0x8cc32385be93cb 0xe1c34486911166 0x22e44f4897317d2))) (q (q (w 0x151c21786f709fa 0x2b0459e44fd80a2 0x141438a84fd075e 0x11c41e81dd13ca) (w 0x40c1a6850f0a1a 0x2e0c37c8a0289fb 0x1c1c1a6896309fa 0x1c143ab81ed0f7e)) (q (w 0x143c286804701ea 0x13f60168ab5020a 0x10540578d730989 0xd4238ac0f5082e) (w 0xa601d802909fa 0xd46011841717f9 0x235441d8d071205 0x10c41a8850511ee)))) (q (q (q (w 0x50428a80551132 0x1434023802d028a 0x374077889f1036 0x206c27ec9a50a1e) (w 0xec01383d713cb 0x16842c0889c956b 0x13d42f684669583 0x27940134b278a2a)) (q (w 0xa41eb823b0076 0x2d36142861e93cb 0x2d660fe88210656 0x2bc1c985371029) (w 0x2d64412830d12e6 0x1f5c52a86f7105a 0x1c4438389630f2a 0x143c2868047005a))) (q (q (w 0x142424c85351052 0x2df43034b6f8a0e 0xda41e081d916eb 0xc2c0948327102e) (w 0x2de417e8b6e96f3 0x20a4287850d008e 0x2dbe28385350a12 0x209c59e80550c25)) (q (w 0x7f44f78d131046 0x2e4c30346138b0a 0x20b434a86b70dee 0x184a5bcc9730daa) (w 0x7f42cb84130a06 0x7840778b79104a 0x1c143ab85470726 0x186401680f5020a))))))))) (q (q (q (q (q (q (q (w 0x2dbc08188150606 0x1434023842f0076 0xa8c09046138a1e 0xc243b283b10dd2) (w 0x123c29081f70d0e 0x2ffc41b80af167a 0x126452a86f716b2 0x1f5c38385070a12)) (q (w 0x11c38287570e22 0x2432090c50f0a1a 0x1445c086f717e2 0xb409089628dd3) (w 0x486287850d008e 0x29560288a7911f1 0x1b5434486951015 0x1b640f38a550c62))) (q (q (w 0x1e8c1a2876494ab 0x1adc3438a290dca 0xda452a86f70daa 0xca419381fd03ee) (w 0x141c29a81210616 0x1ba417e81e70dd2 0x79c287850d008e 0x79c0a04a298a12)) (q (w 0x2dbc02a8b3c96df 0x21044c1887e96f3 0x7f45bc49838a0a 0x1445f888f896fb) (w 0x41438a883e9703 0x2e160f6879501ea 0x2fa46b586891015 0xe4c1c8884d0c46)))) (q (q (q (w 0x29560f38b8114aa 0x1d941d8863d0dcd 0x14d452a86f7075e 0x7dc1908b850a0a) (w 0x1ba45be87070206 0x414382875703ce 0x143402380ef01ea 0x111c59e43b18a1e)) (q (w 0x2df43ca883f170b 0x3d408287050eae 0x143402380ef03da 0xb4c59947958a1e) (w 0x1bdc1d78b2104b6 0x1e54282853514aa 0x1ba44b18b7d0762 0x40c07781e707ae))) (q (q (w 0x41438287570e0e 0x3d4287850d008e 0x16b21d8c02d1452 0xec430946e98196) (w 0xa64f280290076 0x8ee014823b114d 0xf621d8c6f91179 0x143402388bd1706)) (q (w 0x141c28484990a1e 0xc2c19383b1069a 0x7ec0fe81f70242 0x22f21ecc34d005a) (w 0xf64194830b0f2e 0x1434023802d069a 0x5221a6c5070a1e 0x91402a84471486))))) (q (q (q (q (w 0xfdc19b82c30442 0x20c4436893f0782 0xc9c1b483d987ae 0x1434287830b0252) (w 0x97a1a6c34d0a12 0xbf212fc29d129a 0x1424287850d008e 0xa741a68120853b)) (q (w 0x280c45e4121922a 0x258c48a83b1075e 0xb4023810501ea 0x125435c87a4853b) (w 0x35cc28284530d0e 0x15447784310e2a 0x79c0a281410a2a 0x3d438380ef1062))) (q (q (w 0x7f4190802d020a 0x48414e8047122a 0x20c21a6c50f0a1a 0xa741a683af96f2) (w 0x41407a87050eae 0x11c016812101de 0xa411d850f0a1a 0x9b444940298076)) (q (w 0x23e453089368243 0x8ee02888ff11e6 0x9b64268387128d 0x8ec57786231242) (w 0x199214ec0510826 0xaa616482450552 0x175c32185811949 0x249c47e8909069b)))) (q (q (q (w 0x1bfc14e861395d2 0xc243b4829b0552 0x148429b86870c42 0x2ffc05784450f4e) (w 0x7d40fe81f7106e 0x1c3421784990a6a 0x1e5638887f10fae 0xa940b9816d033d)) (q (w 0x277c3b48379054e 0x2d6413886fd0cbe 0x1a141848bff1042 0x1e54194832b170a) (w 0x1c343eb877d0eae 0x258c38887070e0a 0x141c2848499005a 0x5b6287850d008e))) (q (q (w 0x197e47f890f10c1 0x20cc59b81e70c0d 0x245c34a86c1119a 0x181e32f89730daa) (w 0x13ec27880130175 0x1442bb81a909d2 0x2ba4363864b03a6 0xf4c45e86ef0de2)) (q (w 0x21b41ec86a70ac2 0xda430389271062 0x4a4194832703fa 0x5b205dc5350616) (w 0x143405d804705fa 0x2ee28785070a12 0x1d2c45a86fd08c5 0x2084353830711ea)))))) (q (q (q (q (q (w 0x2ec3048919138a 0xfa205dc5070a6a 0xc743b28ba50752 0x1e9c29086870612) (w 0x1c1c3868bff015e 0xb40fd81fd12c6 0x91a0b6c0470932 0x2e945cc8b850b5a)) (q (w 0x1c1438687650eae 0x11c01689630e0e 0xbf400e85a685fb 0x1ee40b683290612) (w 0x1a9c3a5416d808e 0xaa414e8927117a 0xc1c18487650536 0x148429b86870c42))) (q (q (w 0x1f5c05784450f4e 0x1c1c386883717fe 0x7ec0fe81f70e22 0x126429a802d03ea) (w 0x1d94164845c87b3 0x2ffc41082710c3e 0x1c143eb8757170a 0x142424c87110e0e)) (q (w 0x143c28680470a0e 0xca418486850656 0x90c12f824684e3 0xca41848271003a) (w 0x1424016816d07b2 0x143c28680470a0e 0x19a414e416d8176 0x168430c8719088a)))) (q (q (q (w 0x15f420985350cbe 0x247a12fc5210d0e 0x24241228d3d1226 0x97c38c8447088a) (w 0xb1414d81fd03ea 0x1e44218830c84bf 0x14ec3da87bb0ee6 0x1e8c3b242718932)) (q (w 0x148412f83d98d0e 0xb4629836b04e2 0x1de212fc1f703fa 0x148434383790afe) (w 0x118e2188d2288bb 0x31c33082e10489 0x704310843503de 0x1f6c3af80970156))) (q (q (w 0x1c943a3876d0fa6 0x1e9c3d1848f0e3e 0x98438c8447088a 0x11e4290845d0d0e) (w 0x2ae24c802d04e2 0x10c423187a10f8d 0x11763d386868383 0xc343c687930d7e)) (q (w 0x2ac29b836f0382 0xc9c0fe81f704be 0xc18581290652 0x142424c802d02da) (w 0x143c28680470a0e 0x1c9c45a40ab8176 0x1a9c18388f50e96 0x182448c89c51042))))) (q (q (q (q (w 0x9c28385350156 0x1172013c0290076 0xb407a870d0a42 0x2ae19081fd020a) (w 0x2b9c66a8a3f1209 0x1bf411d8be91a92 0x1eac1a1861300a2 0x10bc6b986870d6e)) (q (w 0x238c4b688f88177 0x14542bd416d904a 0x2034475882d09ee 0x21140ee816c84bf) (w 0x7740f9416d904a 0x20cc4298b4512ba 0x5b45f48c870d86 0x15fe0ee896c88f3))) (q (q (w 0x11cc24880bb08c1 0x7f419080ab0a76 0x1efc07a81050206 0x14d4016804703da) (w 0x1a24362845e8177 0x2b9a22fcbe9190e 0xf5c11d845f04da 0x32c211dc0510dfa)) (q (w 0x23f457489090bae 0xa6c11d826d924e 0x2e94120822103de 0x1eaa11dc3070612) (w 0xc94343836b0a42 0x40c6b9823b08bf 0x1d5c38681ed085e 0x14d407a81050e0a)))) (q (q (q (w 0x2fa434483408477 0x181e35384568b4f 0x169c0b6461395ce 0x169c30389268b4f) (w 0x6d41f383a30c26 0x91c12085ad0442 0xc1c184831f174a 0x169e37e802d0e1a)) (q (w 0xf8423084731141 0x40c11d85a7064a 0xb40f680f5020a 0x21fa11dc5350322) (w 0x8ec5b98597169a 0x3d408289630176 0xb402381ed0fae 0x11f205dc6fd0a06))) (q (q (w 0x40c05d823b88ee 0xb402381ed0f7e 0x10d411e86648177 0x127424a826108a6) (w 0x148437f853b0f56 0x40c2188d730d0e 0x140c3f887e30f7e 0x1a9c1a044778642)) (q (w 0x22fc4ae8c6488fb 0x14540a245a79066 0x35ec47781e70c0f 0x1445f346139062) (w 0x1c7e02889a08d7f 0x11dc38c81cb0a75 0x41407a81030642 0x11de01681ed0f7e))))))) (q (q (q (q (q (q (w 0xb4e16982c90ec9 0x96c332849d0c41 0xb4c12081ef1a66 0x1cfc19247198dfe) (w 0x112438c83090e4b 0x1c1c2188d73167a 0x7b43f887e30fae 0x3d408287050eae)) (q (w 0xa5c38f847c8e33 0x90436a86d10442 0x1bfc30982d30d82 0xb4416347278b4e) (w 0xc1c1848726858f 0x4140f687f10e0e 0x11dc38c853501ea 0x184a168c0ef005a))) (q (q (w 0xc941b486ff128e 0x11dc38c85a705a2 0xb40f687f101de 0x32b445a42d18a6a) (w 0x14441489191092 0x1bfc1d78d7a88ef 0x21fc30c83690db2 0x11dc16881fd0b2e)) (q (w 0x3bc29a85030176 0x1d5c0f687f10206 0x3d408280470e0a 0x151c42240bb805a) (w 0x16041c3884685a3 0x1443118a870b42 0x21341c381f08e33 0x104c14e82d10e32)))) (q (q (q (w 0x88413680510dfa 0x2e943b282450536 0x1e9434386b70d7a 0x10c42238d73082a) (w 0x7dc0fa842f0206 0x151c421426d8642 0x188c2f685a2853b 0x1d1e2a3884c8e4f)) (q (w 0x9b40e5c1cb17fd 0x41407a870d0e0e 0x2ec282802d008e 0x1d7e5c281ca84db) (w 0x11c382875704da 0x141401680f5020a 0x151c643426d8176 0x212447a8915121a))) (q (q (w 0x1bf4081826d1232 0x187c635824084db 0x1a141848593174a 0x1c143ab87d70e1a) (w 0x7f45b0802d008e 0x337415380ca8ef3 0x90404b87650b5a 0xf8c1b8836b048e)) (q (w 0x2d843bc832507c2 0x9b40fe84170836 0x7b43cf81030dfa 0x3d402387070e3a) (w 0x2ec282802d020a 0x1d92065c50f0a1a 0x1af437f86210552 0x35cc20a87a50d0e))))) (q (q (q (q (w 0x7dc2188447088a 0x352435f426d8642 0x317c35f42a98d82 0x72a154c2a91a2e) (w 0x41407a870704da 0x11c0f687f10fae 0x143405d8505005a 0x40c06584770a1e)) (q (w 0x211465688b084db 0x3552310c051104a 0x5443924779838a 0xb7416985ad0612) (w 0x184c15486390cca 0x126c31086ff0cb6 0x2ffc2d384910926 0x1c1c077826d170a))) (q (q (w 0x1c143ab81ed0fe2 0xb407a8105008e 0x143c28680bb0a0a 0x54608180cb08ee) (w 0x26aa136c1dd1079 0x9041108325060e 0x7b43f886fe8553 0x1434065802d008e)) (q (w 0xec01480270a1e 0x188613081ee85a7 0x1884392cc6b06f1 0x1df408182410552) (w 0x11c38287570e0e 0xb407a81050a1a 0x141420b85a703fa 0xa401380ef0a1e)))) (q (q (q (w 0x16b459e47958076 0x1e543edc2dd0f2f 0x5440fe841705a6 0x1d5c05d85050196) (w 0x143c28680470e0a 0xec016810501ea 0x1e3a05dc0270052 0x32e01485351286)) (q (w 0x5461f3819902fd 0x81c69a83750502 0x1d5c3a8875f0362 0x1ca44b187050e1a) (w 0xb406585050046 0x1bf41eb80bb0076 0x1434023802701ba 0xe8c67a40cb8a1e))) (q (q (w 0x228c25d819f113a 0x5ac47b88a9114e 0xa401d802d1286 0x143c286804701ba) (w 0xe941d4876482ff 0xa9c2d6824485a7 0x5a43b2819f014a 0xb4c0d883e706da)) (q (w 0x2e52052c02d0e0e 0xf845d282d9029e 0x14144f7841b014a 0x6c438e861d02fe) (w 0x258c383870d0012 0xb401081f90e52 0x1bf41eb80bb0076 0x1434023802701ba)))))) (q (q (q (q (q (w 0x1fea0a7c0cb0a1e 0x15416182d919e2 0x88451882430482 0x12c44e86430b7e) (w 0x1654353890f0afa 0x22a440d88a71146 0xa401d89430a06 0x1bf41eb80bb004e)) (q (w 0x53c065850d085e 0xdd4048815082ff 0xb412380a50b5a 0x1e5a048c1b101ba) (w 0x1c143ab809105b2 0x27bc011872912c6 0x53c5b0817f0a0a 0x37428680470196))) (q (q (w 0x9c01d802d0a1e 0x12ec0cf40918176 0x32e0b8816b11ee 0x72c0a7c44706a1) (w 0x96c1da80cb0a0a 0x1d4430e820704ba 0x1c1c38680090f12 0xb4010872912c6)) (q (w 0x143c286804701ba 0x5fe1db812082a3 0x8020fcc72d1125 0x81e0fc853508f6) (w 0xebc1a8cb6b09f9 0x40438282010eae 0x3bc01681f9040e 0x143c286804701ba)))) (q (q (q (w 0x254c449415182a2 0x53c01181ca840f 0xb402381510a0a 0x54628780dd0a1a) (w 0x80421883510c25 0x1c4447b87f10dfe 0x374077802d0e52 0x7e4287850d008e)) (q (w 0xd460a885030b22 0x84121822102fd 0x14d41a881010036 0x3bc5b58ab486a3) (w 0x2b2419743af804e 0xebc44983e1861e 0x5441a889ef0b4e 0x9c07780910176))) (q (q (w 0xebe028803b0052 0x1d9a23dc6130dfd 0x22e445788b312b6 0x1dec44e44fd903a) (w 0x2b1420988a313f2 0x184c562881a8c27 0x11ea27ec41309fa 0x8c38887f1075e)) (q (w 0x5441a8850513de 0x143c06e850d008e 0x3bc014803b005a 0x24604880bb004e) (w 0xfa424a823d08a5 0xc8c05582d30a76 0x7b43df810303ee 0x7ba055c503005a))))) (q (q (q (q (w 0x2e9412083e90752 0x117c05dc309063e 0x35cc01681ed0156 0xb40f687bf0476) (w 0x11cc25a40ab8206 0xb40f7c46102a3 0x258c08180ab0477 0x7b43df870d0e0e)) (q (w 0x11c08287050eae 0x282a055c02d01ba 0x187c3b284491a7a 0x2cf41b8836b0476) (w 0x1644420887f16e6 0x40c28180ab03fa 0x7b43eb87bf0e0e 0x11c08287050eae))) (q (q (w 0xfa2055c02d01ba 0x2bc16986bd174a 0xc8419189c50d0e 0x35cc20a8b8503ee) (w 0x1c143ab870d0e0e 0xdac17e423b820a 0x8ec0e542fd86e2 0xb406e810512c6)) (q (w 0x2ec192423b808e 0x8ec0fe8b6105fa 0x1c344b180ab0a0a 0x11c08287050eae) (w 0x1de2055c02d01ba 0xd3c24a845300ce 0x1eac1a9853b04c2 0x67a05dc7bf0a42)))) (q (q (q (w 0x67a11dc2a5054e 0x8ec12082a1053e 0xa941da8d54854b 0xa942918154854b) (w 0xc8459e8067038a 0x35cc05d86870612 0x1e240f6850d0862 0x1c1c3a2873b0e46)) (q (w 0xb408287050eae 0x67a05dc5030206 0xb1c150829f038a 0xa86374824482ab) (w 0x64e0e281930191 0x30606280c1033d 0x11c06e87bf03dd 0x64c11d40c5805a))) (q (q (w 0x7b405d80c48327 0xb406e810512c6 0x143c28680ab008e 0x64c12240bb8206) (w 0x149c35e876502aa 0x7dc19080970d0e 0x35cc20a8b85015e 0x258c0818447088a)) (q (w 0x1d5c38387450e3a 0x37402381050e0a 0x2ec28281cb005a 0xb406e8047020a) (w 0x143c28680ab08ee 0x978206 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,756671264831381529),(4,1805979735667294212),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(19,6198651001502234386452),(20,6198678032446518968361),(21,1044931881915957381),(22,548888),(29,92367097757721),(36,3837242545447534395399),(37,1148557009711145167),(40,235),(44,17614380537601699018752828135260094470),(47,17614380537601699018775346133396946950),(48,68915450241121649203290260),(50,2150183033198569307215257116270596),(54,30076339245763723094429253332937932821),(55,314468810239376558638877704217),(63,454899300049461268),(71,626472621728827217097448947860),(72,6198687039645773709353),(75,2596460421593074812257127979221013),(76,4219216619733235869011128433573952),(81,515044718053547161499015979150),(82,649855939953446506490121056147700258413395986825311469572),(84,11602018585693896905822474027063733342860883312644),(85,21270203773681703079907030069107941397),(87,2150158270166432550494117516427270),(96,28412044377902351506350089),(101,144295343889868281844724886244212204519430),(118,684616416082755608),(125,238708374114467845),(140,98966516727957),(143,1071984270166769830),(144,864726316317114392),(152,6778749005),(154,8634058124478226268212),(165,549917575168297609997635298364366264803345),(167,17281444736913314903807218773609562118),(168,191321265004572),(169,76472970621166809125200020),(178,4462669911486872350414054800638092),(182,68916888789884433839915032),(190,38387859393797552289415248),(191,66497044965325817090637848),(194,995384038536683655),(196,4746633559128757341112566428147860),(208,1012656715235457101889978662916),(209,11946737790),(210,4503209963429913108658319292170375),(224,20937491116645623567551184758049816626),(229,247609771141577561431106174980),(231,218256145440774),(232,70729281737441757120159897),(234,5132046387553528812586804496818321),(241,110512261292185),(244,2878016373705731522564),(246,1842008535035191302),(248,139104999669917),(249,120960776265888),(252,864760403929333812),(255,17614299420346311582397303524809687060),(256,869278299422359576),(257,454892702778163205),(258,10773348923201055662084),(259,1148523469236338740),(273,161630893957126),(274,1000294242054765342272159744029),(287,68916741616796748334964884),(292,8707894634869595381927),(294,3837377671030152536105),(303,72543666464907700547551248),(307,1148557003401183256),(309,1026924081684324520),(310,864779649409351708),(311,864795044384989340),(312,2150183034105780180760295616249860),(313,3837283095438648746001),(330,564565947583156974830799167623),(334,1139532215181967388),(336,77829347495699242771270036842640642038270530188001284),(340,77072858193445059396182052),(346,16510263471),(355,14610298719827592028177),(360,1139536064882180124),(361,14610298723676822274079),(371,9150454357554480742416),(372,1085496166010273969),(377,4464621031426456297513),(379,9335137996364538290321),(385,139104060186781),(386,631421964144874852198596608136),(390,11953940561512800755716),(411,1556646),(415,16510337205),(421,1819488887564034066),(422,1148550411634647238),(430,9076816013242291151026),(433,1108009767241474203),(434,761196308493181061),(445,9408978971862090571795),(449,1053946228801650845),(451,1139539361270186141),(463,76169411045732989051043988),(464,1135011022027219100),(467,21270224078384202405080857893319204912),(472,1135012667871715449),(475,990898032034693172),(477,1053948428495978655),(478,1148546560793501868),(483,1148557008905445536),(484,1148555360443310239),(492,36876148658381668183556140),(496,1148557008905347220),(498,3911160139874723610644),(505,1000294242054783379212738240556),(506,16711999641),(513,5030602149466032677128946164989980),(516,626472621691933728950029844628),(517,108311694327940),(518,109411205955716),(519,116009819324548),(520,124804368744580),(527,1468216364308684806),(532,112163609419908),(533,10884083451182356987920),(534,125358017388676),(538,1648386740299874350),(542,113263121064070),(543,1121522765616701574),(544,126457663250566),(555,609123927142031802585676324900),(556,2398355985747239239697),(558,222109536911410),(560,23576710133423741717233668),(561,262473515126851676355277938754),(562,1842008533156159492),(571,567512381215965208),(572,42041723972167721684606701325936459800),(574,140200484683942),(575,15053020595190753755202),(578,19949416080169151068422148),(579,113809252466820),(581,1085488469965529241),(582,135251876954175),(583,27381235811),(587,2821381864280301323164607100889880085209677888),(595,139101979844796),(598,138554573168781),(608,69826572312649),(609,72846562326915467196104877),(610,69825565777970),(611,1144046262788169902),(615,8633995070234212688029),(617,3651068964468400042257260734504964),(621,1035953266741813289),(627,71939277553794800009076881),(636,5132058769069615777323930699219132),(638,5172579009435050557405668783325208),(640,14631461010),(662,126455984930844),(672,98964502642718),(691,32039965719552235623956508),(703,1085488469965512857),(705,15436906723),(712,58830852235332),(722,57181383442509),(723,9371612591463367966744),(726,178283313818643190094904737796),(727,9408961004756541432034),(729,1139514621720789020),(732,1031423831812808851),(734,663629),(767,32040039398414648191647748),(769,11602018585695060000643285393550582506921555861527),(771,110511657263252),(776,22541666254855),(778,98531291572679967443910697),(779,68916889154720540321325125),(781,98531291572679965900349462),(782,219909506629650),(783,1639371844329504812),(784,161632169025542),(790,1085498367650955437),(794,594282856124500891624589729940),(795,1135039063399170220),(799,1648379043718479918),(800,1040442026653720711),(810,1080995317645164718),(811,1144046262788145326),(812,1144045712428351662),(815,1139536058506838046),(823,77078356160951922109980862),(828,1139520665343819806),(841,140203706269907),(845,9335178533160573698252),(857,136904701681880),(863,140204713033900),(888,140203706269886),(889,138553767559237),(890,631423777164660390964994629766),(896,1751936540138848260),(897,140204578291884),(898,1769950938648330244),(899,1787965337157812228),(900,1026930676672798748),(901,1751958533056086060),(902,1823994134176776196),(903,3318039),(904,1842008532686258180),(905,1053946229137195173),(906,21103644549264233274324504181448286214),(908,626473226634490409028865523740),(909,4624934137959958435040406383329304),(911,17114325164),(912,262470492037476321796196261893),(914,782466963237560001881134301190),(915,9335137994714801275044),(916,163423802254450953630540414980),(917,3252501),(919,3186967),(921,9372085499664435216408),(923,292763115253374996),(924,3350807),(927,53880163885106),(929,9335079442970500726910),(931,1139542661952045084),(932,3350817),(933,140204242903218),(934,17114243244),(935,28714644866785915709734916),(937,3350821),(938,3186983),(940,3252519),(941,3285287),(944,1769972931565568044),(945,132506453000292),(947,8892371093802672767172),(948,1819512527466643500),(949,1842030525603495980),(951,1769946542883889170),(952,1819486138784964626),(953,14352044320389790793794),(954,14499618272979467206722),(955,14794766178158820032578),(956,26310040200517185395249932605218610498394577305606),(959,3431333108283651366932),(960,140204712886453),(961,3350845),(962,3187007),(965,4722875446808518713392),(967,8117378109641878962228),(968,3285317),(969,3318085),(973,3252551),(974,3318087),(976,14942340130748496445506),(977,26643038307),(978,14610298737421724516418),(979,27112800355),(980,128658364154028),(981,1837537925454839866),(984,548917),(987,139105066721452),(988,292763115857453076),(990,3318109),(993,756685010740740136),(995,14905536718992476422194),(996,9076843046387410583687),(997,3285359),(998,1026900988382969956),(999,33853944744784538091667500),(1000,900800198816596040),(1005,3278363369095274308109501339177516606538432516),(1006,864771401797632064),(1007,138548264091780),(1008,1130501371595841630),(1010,1143994578694602878),(1011,1080944183911415920),(1012,126453636186244),(1013,684627416702812184),(1014,810728206269186100),(1015,981897982155816976),(1019,88520953937936),(1023,140203236270255),(1024,139103925969041),(1029,135252883685548),(1039,125359158239381),(1040,3984965149811403989012),(1045,2656623894335192104964),(1051,247610980067397176060280905734),(1056,3984965149812410720297),(1061,262470492037476336092263399430),(1069,125906229469332),(1070,711649014467035166),(1075,310765968152494085),(1080,905316444572688532),(1081,1071984270167023791),(1082,9335097462319832539309),(1083,9224227824150619873437),(1087,3837377668281373466665),(1092,8892375589155761586312),(1099,3726535066004918345748),(1109,36574175502956329878167593),(1110,1085494517279432839),(1115,1468223511134265350),(1121,1134992872366907445),(1122,4722659250933506220053),(1123,1026930674324283433),(1125,2150098844208105591415719610859524),(1126,1139516267297243166),(1127,1148557009375518942),(1128,2150098844208105591415721020260358),(1129,4868223999864608434103398703726633),(1130,3468222088432792543236),(1132,1116972980930379896),(1134,1117012568181407864),(1136,1085493417767805061),(1140,139100368904345),(1147,262471398731795987425350795270),(1153,468400752277233669),(1159,17114833055),(1163,1080934837189615646),(1165,22016455572359345734510957788409183065602837872644),(1172,846776247090651269),(1173,32989308690457),(1174,869294245831483545),(1175,1000343807017002160010809196548),(1176,1071984270166614182),(1177,140204511707358),(1178,576530579479601183),(1179,140204713017564),(1180,1062970470419120180),(1181,1067452075250319412),(1182,76473745654669071571763400),(1183,138549270151198),(1184,118757927362696),(1186,119305065267224),(1187,140204712886460),(1188,1116981226327506974),(1189,1085489570752692425),(1191,4686022500403527557182),(1192,1148557007965823149),(1193,17114243238),(1194,17114218655),(1195,8596867351469420511256),(1196,7084351434311667490839),(1197,977386682523910208),(1198,1144033612632408136),(1199,977367990826237982),(1200,140204713017532),(1201,19948382936384840604368900),(1202,135802303979668),(1203,1053948428160475305),(1204,1085473625686220960),(1205,70377267904603),(1206,1085488469965537433),(1207,977366891314610204),(1208,16712007896),(1209,1139543212245614780),(1210,262470492037476332793191841836),(1211,9408924976509412130988),(1212,2039961),(1213,9408893441963420016797),(1214,1085473625820594345),(1215,9408924974860010389679),(1216,1139548159443738805),(1217,9334520931188180688937),(1218,17114316978),(1219,12752068743),(1220,106114214781063),(1221,140200685854862),(1222,90713736257556),(1223,1044962122311188646),(1224,941309501624598536),(1225,9335106464568734785710),(1226,1053947328648847525),(1227,1139543210634739869),(1228,8855464059666629992472),(1229,1040442028197224580),(1230,139100368904340),(1231,12752117929),(1232,140203437580460),(1233,17114800360),(1234,810736453880905780),(1235,139100838273117),(1236,9335137999664684245168),(1237,17114218662),(1238,17114800281),(1239,16711999689),(1240,139104999612573),(1241,631421964108021909092408885384),(1242,9335137996364538290345),(1243,1139516820409262233),(1244,454896551270359060),(1245,7969898751338826858641),(1246,7969898751339095335045),(1247,1148557009711120606),(1248,900803498021822473),(1249,1044962122311188649),(1250,876594),(1251,1139539361270243502),(1252,2150183033198643116711202311913476),(1253,12148048020),(1254,9335097462319832735940),(1255,9335097462319832735908),(1256,27505719047171286535028740),(1257,1108014163341598868),(1258,1126026915603955899),(1259,1062977070778040389),(1260,1062977070778040412),(1261,139100368904339),(1262,3837377660034230853670),(1264,1148546560592019625),(1265,139100368904325),(1267,1085496166010060957),(1268,1026930679088717888),(1269,1613916),(1270,1148557009912316094),(1271,6778749001),(1272,98966515687445),(1273,138550613164158),(1274,9335079442971306139816),(1275,8191210155471317229725),(1276,1026930678283411508),(1277,5132046386041928847735396098187420),(1278,140199679279263),(1279,12617949348),(1280,9076816013242425368754),(1282,8634116660276118233255),(1283,123314344715802654561312834),(1284,1085496166010232992),(1285,4169419059958408093734),(1286,1080949679992283157),(1287,103366241173637),(1288,99517749108884),(1289,29140413874201),(1290,9335097462319832473764),(1291,576530577600528435),(1292,1148546562806874247),(1293,1126004373065261210),(1294,1148557009711120574),(1295,1040437078246555688),(1296,8191075032088595030158),(1297,113260906021007),(1298,9150670550130689835160),(1299,1053944579265773709),(1301,136905708339401),(1302,16712007911),(1303,136904768807128),(1305,4169292949822187552793),(1306,4722875449008145948743),(1307,139100369068205),(1308,16712081639),(1309,1144019871287582878),(1310,1121523316177813670),(1312,4563640345),(1314,12617949317),(1315,6778593300),(1316,77077654945958849548648596),(1317,8892393620047616409767),(1318,900799093062967305),(1319,106115557138606),(1320,1053948428361777309),(1321,9408915964908486393908),(1322,76472675527296575741919260),(1323,71335183677961894102401192),(1324,1026930679088676884),(1325,864795044452089920),(1326,135253286338695),(1327,1144046262788087982),(1329,136905708331209),(1330,1139516820744962201),(1331,1053948427489247389),(1332,1139529466739499168),(1333,1026930678283272212),(1334,1026919675986346004),(1335,139654889455711),(1336,118757994471557),(1337,8781442908838572581009),(1338,138001327235220),(1339,139100838862916),(1340,1085496166010290336),(1341,1108012514678292655),(1342,106114684674208),(1343,75564874335441879278280861),(1344,9150490359409638965264),(1345,9076843046387409870919),(1346,1035937876733272169),(1347,1139548160853319868),(1348,9150584980634231570577),(1349,62870636653088118829883528),(1350,54709796984797671039828009),(1351,1139516820744831124),(1352,124807187701924),(1353,77077581330140232613699719),(1354,124806717800596),(1355,1076466426565746848),(1356,1067474072463057056),(1357,1085498367650898096),(1358,1085498367449571504),(1359,8449626707038779580580),(1360,3837283095438514528273),(1361,1085473625216491680),(1362,1080989263015518249),(1363,135255433822343),(1364,8275540069327244496209106602311742),(1365,9372054003608532197524),(1366,1031423832416747653),(1367,135255970693295),(1368,140204712542383),(1369,8191345279405808418961),(1371,15503704245),(1372,1080943079768596521),(1373,122057536045215),(1374,12752134319),(1375,140203437498540),(1376,8707894634869796667444),(1377,8855121781692070961176),(1378,17114341557),(1379,76473266007791356970631325),(1380,1148557008905412789),(1381,9408924973760431792305),(1382,1135039057156775977),(1383,8412616116501197168692),(1384,74357276694911356073320595),(1385,1053948427489345695),(1386,8855337958878606925848),(1387,977380085454143540),(1388,1139539361538744494),(1389,140203437473964),(1390,136905708331237),(1391,12953444512),(1392,12953370783),(1393,9408947495606255337644),(1394,4505289598187145613911249365095012724715667500),(1395,1144046255405473857),(1396,1135039056150732865),(1397,1080973869852729385),(1398,138546921242654),(1399,9335115476717939490980),(1400,1144052859924390009),(1401,172883549119441165116764218018408616673308),(1402,16711663797),(1403,2040040),(1404,52506615454187398789449212973820444700),(1405,4722659245985703919645),(1406,4563836957),(1407,8892303531561723437192),(1408,4686017966014822866973),(1409,9408924974860010840240),(1410,9408924974859943280809),(1411,14942340133497141215263),(1412,1144039663100477509),(1413,4464621008333893271569),(1414,99517144965253),(1415,8855464075059792781364),(1416,9372026978707803414633),(1417,9371972920119112179817),(1418,8412616104406569263134),(1419,1080989268317249641),(1420,1144052852475240513),(1421,1135039062794510441),(1422,1080990362527146085),(1423,9408924973760431595656),(1425,76473192193778621430956192),(1426,564567155770944677131247132820),(1427,8892362078356879474841),(1428,1148557009710989502),(1429,9335079442970970595496),(1430,32946918338680239438708780),(1431,1220676),(1432,1117018059497611305),(1433,88859884880640649560621062),(1434,138550612328478),(1435,106115690905630),(1436,76473782543651419803058348),(1437,139102986404027),(1438,10847153912244867235846),(1439,140204712763580),(1440,981897982156210240),(1441,454907547728814105),(1442,1144034165945630846),(1443,62871559003799854209179781),(1444,1810452),(1445,8744333213820420685904),(1447,4746623650774252489188737853563013),(1448,869298093987987615),(1449,576530579479470127),(1450,118760477499525),(1451,576530577600421935),(1452,901254202360083722422404325396),(1453,103366241058964),(1454,12617949332),(1455,140204712902815),(1456,58830852235300),(1457,9371761210253755842588),(1458,9334921795541388165266),(1459,22542136057861),(1460,106115557138460),(1461,139101174407316),(1462,9408924972660920287408),(1463,106113140949128),(1464,139101174407332),(1465,468429892825489444),(1466,9335043399330678931616),(1467,6450123204999184525915208787804190),(1469,74962293223237856001622136),(1471,9335043399330074755220),(1472,9335079428125684007012),(1473,572023679438299195),(1474,727940177864658010270268162054),(1475,172883549261457649749014576386694810533954),(1477,8634058124478226407589),(1478,328785314934104084),(1479,1026940575633997924),(1480,3837377657284981891077),(1484,576496489585696785),(1485,1148557009375445173),(1486,16510263462),(1487,1148557009375109293),(1488,9335137994715271078064),(1489,1837530228068040750),(1490,14905446628855839596585),(1491,9335043392727232929856),(1492,9076883579334148505775),(1493,106115489988783),(1494,106115489988767),(1495,9408979020804452499637),(1498,9335183041156771053688),(1499,626472622171531067616874700920),(1500,1139543212245352635),(1501,1026924081281597608),(1502,9076883578782177681577),(1503,76473782548158315616444590),(1504,38689795678274732551675952),(1505,77078356138430072930951349),(1506,1080983771162443888),(1507,71637415128356456089854150),(1509,9408979016955758813352),(1510,1108012513872961695),(1511,140204444549336),(1513,99517748903973),(1514,15503605929),(1515,7674638256168252850309),(1516,359359448576938017874865097664651769987076),(1517,1107989973884592297),(1518,1886434948814516603542531513442310),(1519,972891332455694495),(1520,534850852172197961263905538088),(1521,7969898762884168753285),(1522,7121258456354156347432),(1524,1139548160853319900),(1526,5132043907440770968580061383622800),(1527,1139539361538506911),(1528,1139543212580937888),(1529,1062975421309026341),(1531,9076770959651415163015),(1532,8855464068462723014696),(1533,972864940955279495),(1535,247610980104290664207699984388),(1536,1112481478145597574),(1539,549707644132965457774102315142),(1540,5903647211510018154564),(1541,1062977070912282788),(1542,136905708413157),(1543,972888031773327513),(1545,1121523316177813639),(1547,16711999717),(1548,262471701406026817888745365508),(1549,1148546562739552428),(1550,8633945526240131063985),(1551,1085497268139270320),(1552,76473192157749824881803424),(1553,99517749108828),(1554,9335178530961952776366),(1555,38689795687281930933903377),(1556,1085489570484134048),(1557,6376087572),(1559,1144046262788145329),(1561,999920078052401305),(1562,238707824627228694),(1563,122060555944017),(1564,8818543570815791923359),(1565,1085489570752233617),(1567,74357719601440902302261449),(1568,9408884439714182586569),(1569,98410317651988),(1570,1031427680908943508),(1571,1148555360108077278),(1572,8191345279406211408032),(1573,8892384605701603426437),(1574,860257901934510128),(1575,972888031169290375),(1576,8191327260058758414495),(1577,35737685082141),(1578,747667915411505246),(1580,110512261300377),(1581,9335137974921444171929),(1582,9408979016955222040750),(1583,1148557008569901229),(1585,106115624304793),(1587,7969898750789071044753),(1588,761195758468890769),(1590,16712007833),(1591,106113610014769),(1592,999920078052122781),(1593,1031427681311695017),(1594,626470506366951372618804306077),(1595,1031430430090764457),(1596,5963751411892294659725854567874564),(1597,1139529466739392672),(1598,1085489570752569504),(1599,999920077515251865),(1600,8892393620597372231855),(1601,184665178586120209),(1602,127006345150630),(1603,1148557009375502556),(1604,548886),(1605,722988418703555085364703068164),(1606,9408924974860010840272),(1607,127005539819679),(1608,55530236583961),(1610,1044962122512498852),(1611,8117540284314816872607),(1612,1139516820744773780),(1613,57179504140296),(1614,9371950412021949014169),(1615,9335097462319832506541),(1616,38689795687281930933903401),(1618,9408911461862038323398),(1621,15053034108739421585474),(1622,1148546560793223321),(1623,8560329674634894049415),(1624,9408924972660920205478),(1625,1139516820744962208),(1626,8892330563606056345760),(1627,8892375597402300121224),(1628,887308094182588581),(1629,584377824689863841435209760933),(1630,71335183677961894706446504),(1631,1044962118485704840),(1632,1148557008905445529),(1634,127008962560169),(1635,981897982155882520),(1636,626473226376236005192212324511),(1637,1053962173599522951),(1638,1080990362527146057),(1639,138551418470430),(1640,9335178529861501706414),(1641,113262449524879),(1643,6308487193),(1644,1139540463332106397),(1645,131957436235919),(1647,8523079705),(1648,1031423832416788613),(1649,16712122569),(1650,2040009),(1651,1107991623152033961),(1652,4722659250933036425233),(1653,869299194304913561),(1654,8560149533948669903012),(1655,11745435807),(1656,8892123361184792559752),(1657,1148557009174192318),(1658,1148557009375518910),(1659,75564874335441879278198931),(1660,8560329680133324923046),(1661,130305551278212),(1662,1148555359436914878),(1663,761196308224704647),(1664,127008962322503),(1665,1139516821348810909),(1666,1139543212446818480),(1668,617050328923709508),(1670,74960817064825511073480744),(1671,1139516820744937641),(1673,626470203840285489743847989396),(1674,139105000062996),(1675,1139532214645030940),(1676,136905775120448),(1677,11693429349793072770091231431369634905168231317508),(1678,1148557008368713906),(1679,1139543211641315501),(1682,2576145826152864654291689389236290),(1683,76473413554707504536199316),(1684,1044928033289609351),(1685,9371702663459204046949),(1686,98966516703367),(1687,311992929939422357805041467422),(1688,76771438552926975259410462),(1690,10773348927599706152964),(1691,1148549312122667180),(1692,1139548160517439645),(1693,1085489569745600669),(1695,1148538865151713440),(1696,21269940117222111009066642534304415810),(1697,314468810017930061361778638892),(1698,1053962173599064197),(1699,1139548160047939757),(1700,9335178533160036696237),(1701,35736208482312),(1702,1044931881915850887),(1703,136904835407972),(1704,1035920832221872144),(1705,9150292209824074612856),(1707,1108016365720871081),(1708,1139548710138904745),(1711,16712130686),(1712,9335137999664684048585),(1713,262470492037476332790507159556),(1714,1220700),(1716,571989053166296435671879008280),(1717,139104060407987),(1718,8781690621112601616550),(1719,8744747577974843482260),(1720,8523472969),(1721,30226798274494133749325845),(1722,17594266624020),(1723,35736208482324),(1726,2150158270770895451292580360273924),(1732,130857387729065),(1733,113263121064073),(1735,1613844),(1738,262470492037476336092599304198),(1739,6174449689),(1740,14905541226988472623148),(1742,123315119551120691390152770),(1743,3837377684774584492037),(1744,16711999704),(1745,106114684551327),(1746,4722875446808921350192),(1747,1148555359906750654),(1750,15089747436954733191188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x148c13083450ef1 0x2dcc29d8af900ce 0x105c4f7824d167a 0x1df43a287230862) (w 0x1c9415440bb83fa 0x2cf42d682c70482 0x3bc2d381fd0efa 0x1d5c05584770176)) (q (w 0x1c1c0f687bf0e0a 0x25c081810512c6 0x37428680470052 0xec01680270a1e) (w 0x3042d640c58122 0xd141a389dd0486 0x31418483250c42 0x2ac04b81fd0176))) (q (q (w 0x1c1c38287bf0eae 0x40c08281ed12c6 0x374014803b005a 0x143c2868047004e) (w 0x125421540978122 0x114c59e82d905b6 0x235400d80211206 0x1414036889f11ee)) (q (w 0x2ae0168431029e 0xb4c5d2836d07d5 0xb43868707014a 0xdd41f840a58362) (w 0x6c430e80a5059e 0xb446a89630012 0x143c286804701ba 0x14540f289ba814b)))) (q (q (q (w 0x1b440d88990ff6 0x8c481850505b2 0xa401d80ab014a 0x11c01380dd01de) (w 0x25c048850f0a1a 0x53c47b850480db 0xb415040a58862 0x31c33082e08157)) (q (w 0x187a05dc23d0b12 0x2cf42cb85ad05ba 0xd3c34387a70176 0x2ac14f83b504ba) (w 0x12ec1a583b70442 0x23dc06584b10972 0x7e40ba853902e2 0x1c344b185350a06))) (q (q (w 0x1db43c487110fae 0x29438287570e0e 0x11c46a80090c3a 0xb428780dd0a1a) (w 0x2ee01681ca8157 0xb44e840c1808e 0x12c433484fc818b 0x31423f40c7885e)) (q (w 0x161420d858f018e 0x2430e87110182 0x206a060c02d008e 0x8841038ac516de) (w 0x304123824100aa 0x198427e40c18b4e 0x163c23084b10972 0x1d442178d350b0a))))) (q (q (q (q (w 0x13f2062c02d0e1a 0xb438287570fb6 0x30406280bb0b0a 0x2942d380ab0a0a) (w 0xb446a80090c3a 0x11c21780dd01de 0x5fa052c50f0a1a 0x90c28282210a6a)) (q (w 0x40400d80230042 0x9c014803b014a 0x9e03680970122 0x141c284849917fd) (w 0x14841a487aa8053 0x14462e883080db 0x21b42a388348123 0x2965038504812f))) (q (q (w 0xc2c0e0873f064d 0x22c2055c463015e 0x2dac45440bb9702 0x24840ed89e68183) (w 0x316028883310a6 0x249a063ca4f0669 0x1cdc29d40c18182 0x1ddc38887bb03f6)) (q (w 0x154c094812b08fe 0x2ca2065c8f50cbe 0x1b4431886a71342 0x32c0aac0510d82) (w 0x9ca065c5350a96 0x15dc40888ef09b2 0x11620bacc3b12da 0x21b446188110336)))) (q (q (q (w 0x6b40ee81e503a6 0x32c418891f02ea 0x14d42a5802d0a16 0x5fe1848ba48197) (w 0xdcc62981b107ce 0x1eec594853b0746 0x197c3d087770d4e 0x64e29a815511ea)) (q (w 0x23bc055c4330155 0x23f448f8b27033f 0x12dc0c989151062 0xb40658511085e) (w 0x141c24c8c2b0a96 0x2182065c5090826 0x8da0e0c15516be 0x192c321847d009e))) (q (q (w 0x1a9c37786f10d2a 0xda44c68aee838b 0x2fca0e5c62312e6 0xc2c36b83290d22) (w 0xb45ee812d06d2 0xc320f7c4130a6a 0x7bc000803d08a2 0x24820f7c4990a16)) (q (w 0x32c49388ff0396 0x141c28485350826 0x19c61d88048197 0x5b4422845303ba) (w 0x12540aa882511f2 0x147c0e085530326 0x152c01685350a06 0xe1c36c41938206)))))) (q (q (q (q (q (w 0x26fc2bb864b0cda 0x211416886a703ba 0x7e6028882511f2 0x1c9a103c5471091) (w 0x1054192829d03ea 0x1c345d2847f0612 0x66c09583e70e22 0x104c07a8105032a)) (q (w 0x153c2a98103040e 0x105421980ae832b 0x26fc1ab89768337 0x166c147868b15c6) (w 0x2a1c31185ed0e4e 0x144211dc0510d82 0x3d42a781950336 0x1c620cac103040e))) (q (q (w 0x7d426c867b0c96 0x91412184510586 0x142c4b18045007a 0x97631186c1005a) (w 0x1a1c3ab83211709 0x35cc21985250e0a 0x65412e85110336 0x2a1c1b4823b053a)) (q (w 0x3d4082854b005a 0x40c10384130d82 0x152c0fc81550e8e 0x2d7c42f41958206) (w 0x64c0ca850484bb 0x144409581ec8327 0x3d420a819b08fe 0x98628a8c28832b)))) (q (q (q (w 0x9ce2a9854f0329 0x7161e981c50351 0x15dc40884d91541 0x9cc28285351876) (w 0x98447781c510da 0x214448a854b03ba 0x20c448f81c58206 0x32c01681930543)) (q (w 0x2d120c9c03b004e 0x15dc36884e90d86 0x188c2a381dd1a76 0x249c47f892110a6) (w 0x32c08181931066 0x32e013854b0076 0xdcc3ea87bd02a1 0xcac5b9861f0f9e))) (q (q (w 0x141c4108c2b0f72 0x151c2bf419383fa 0xa9e0e98834854b 0x97612e8261054a) (w 0x1444024c0410091 0x153c23f81ed0256 0x2d7c40b42a98aa6 0x105c20d82a904ba)) (q (w 0x40c0fe854b005a 0xaa45af8868858f 0xb44c1841b058e 0xb1e0fe8b610a96) (w 0x90a170c8cf10c5 0xb1c15042fd807a 0xb401381930543 0xa9458442c78076))))) (q (q (q (q (w 0xbf2192c5851306 0x1260248511008a 0x249c490832510a5 0x64c08182c71066) (w 0x9c01d802d0196 0x314c0bf83e88197 0x36643dd853b06e6 0x24520bfc7a10eee)) (q (w 0x5fc47a890d0396 0x1ee429a84130932 0x1382163c5070a12 0x12422883230296) (w 0x7b43d7819b00b6 0x11fc3d087751392 0x6fa0a5c0f5020a 0x36641f483eb05b2))) (q (q (w 0x86a0dfc1f70646 0xe6c36184e9001e 0x25cc5778be90aee 0x238c14e88430c46) (w 0xa9a17ec05104c2 0xbf617e82a783ba 0x208c2a381cd18f9 0xbf617e8815102e)) (q (w 0xc962098491082a 0x202434482d908ad 0x74c61d8be90746 0x81c3718321063e) (w 0x20a44e288f510ca 0x52a18fc60f0c16 0x40c18d802d064a 0x2fa436187ee868b)))) (q (q (q (w 0x30ec2bb880509d2 0x312c21443478fee 0xfc40d682610aee 0x25cc5f483690d86) (w 0xb6455082fd02da 0x9c2a5803b068e 0x14428285350636 0x205c0e68a2482db)) (q (w 0x124424a816d102a 0xd1428285350ace 0x15542a586ab063e 0x154437c82c70206) (w 0xb406580270a9a 0x1454624416d8076 0x10545e282fd91d6 0x774486814b0922))) (q (q (w 0xc0218fc103109a 0x34c0d4828b079e 0x203427580b501ae 0xbf42298aa100aa) (w 0x159c2488495178a 0x6240ae831f0a0a 0x2134434854703ba 0x152c0b6890d105a)) (q (w 0x40c077855507ae 0x15342a886f9058e 0xec01680cb004e 0x181c477416d80a2) (w 0x2454077814b082a 0xb3c572414b83a6 0x6fc1108241058a 0x160435485d70b76))))))) (q (q (q (q (q (q (w 0x1c3448487410fc6 0x10bc38087110e0e 0xb4229844d00b6 0x247c48a86f90aaa) (w 0x23bc28a8cb48483 0x14d42b384950482 0x247c0e9814b0a0a 0x29bc48a883111fa)) (q (w 0x40c08280f502da 0x152c01d802d058e 0x9c2a8854d0db6 0x4c20a5c0cb0df2) (w 0x1c44098c47f16e6 0x2d84024810501ea 0x15440a581fd0326 0xec01680cb0a9a))) (q (q (w 0x79c45840cb804e 0x52e0e588250176 0x79c130819f02e9 0x52c48a88bd1062) (w 0x24820b6c413005a 0x5d648f88f902aa 0x30ac29a849902da 0x5b62a585070a12)) (q (w 0x3140c9c6a71651 0x3120cfc8cd166e 0xb4468b829d0476 0x9cc4e4849108f2) (w 0xb40cf85530a9e 0x40c23b81050a96 0x714418419f8826 0xb40cf8927038b)))) (q (q (q (w 0x22e4656884c833f 0x8ee028882d1242 0x22fa0fcc15503f1 0x7e40e240c5818a) (w 0x8ec0cf85050a6a 0x40c062854b005a 0x79c5f7416d82da 0x52c41688b910d2)) (q (w 0x334c0d4414b80a2 0xf0427d84e9033f 0x247c49f886d0aee 0x14d4209814b117a) (w 0x25ca0a5c5070a12 0x216443088350726 0x1b0c52a8b40838b 0x15dc5f484f109d2))) (q (q (w 0x209211dc1d30176 0x2074120c815011e 0x211a0e2c1c50476 0x7d42d0858119b2) (w 0x188c23f81ed0092 0x7141688d17040e 0x104c08180ef005a 0x71429a8505064a)) (q (w 0x71608180ef0636 0x22e4426854714a9 0x71608181c5105a 0x247c49f89e710a1) (w 0x52c08181c5117a 0x5b42aa854d0aa2 0x1f4a0a5c0510a96 0x10741858b590e0e))))) (q (q (q (q (w 0x141c284832916e6 0xa84062416d83fa 0x7f4024816d0206 0x1aac01380cb0296) (w 0x4c2062c03b005a 0x7b4062854d0aa2 0x7f45b0804902da 0xb435580cb0296)) (q (w 0xfa2062c0270076 0xdcc57d8557032e 0x1dd43e0856702fe 0x142461587b90932) (w 0xb6c3c582f30a0e 0x126c33440cb8dfa 0x52e4e481318926 0x153c082878b04e6))) (q (q (w 0x159c24e8bc082db 0x153c0b6850502ff 0x31320b6c1030f16 0x251c35386ef06d2) (w 0x204a0cbc86f0d82 0x1b041238d4500ce 0x1b440fa828f0436 0x19a430c8aef0db2)) (q (w 0x15dc28a84d90cf2 0x71602881d30aea 0x65c0e2890f1065 0x243c429419785b6) (w 0x14740cb8547012e 0x197c081831b0a96 0x4c43ba41978826 0xb40cb85570f82)))) (q (q (q (w 0x5fa0cbc2db0f16 0x166a0bfc78b0a3e 0x198c23e86190b56 0x18e466d86910d2a) (w 0x1a9c32d86f10dde 0x21b41e981dd0352 0x249c41888fd10a2 0x5fc2828413032e)) (q (w 0xb6c2a5802d02da 0xdc41f441978206 0x19a436f849b165a 0x71616d878b1942) (w 0x1d240f681bf0091 0x714249847f0f42 0x5fc0cb85050a9a 0x1e2c065810302da))) (q (q (w 0xb416d86fd05e6 0x32e06280270076 0x1a9c0b6c3c31651 0x6fe0958510832f) (w 0xc2c4e487110156 0x11fc195832703f6 0x22fc0f38c208157 0x71602889471066)) (q (w 0x22f441883c318c5 0x25d414d81c5124e 0x2ac1b4836f06ee 0x14d401685530ace) (w 0x20040cf40ab8932 0x21bc69881e7095e 0x233459b81931066 0x1d2a0cfc0510a96)))))) (q (q (q (q (q (w 0x21b435383c90d2a 0x2ac0cf8927117a 0x330448a40ab8932 0x1444148919116a) (w 0x142461580aa833f 0x251a055c19f0a0e 0x79c68141c58a8e 0x2cdc0c9883310a6)) (q (w 0x345c6a44193919a 0x1a9c59483c30e3e 0x151c2ba41fb8d82 0x214c4ae81e70477) (w 0x12440fd8833117e 0x154c2a782731392 0x40c2a5802d0326 0x32b4428428b820a))) (q (q (w 0x14449388bd1062 0x200455088128543 0x20cc45f8c3312ba 0x159c248849503f6) (w 0x154c2a785050a6a 0x40c15081930516 0x152c016819f0156 0x9c01d80510cb6)) (q (w 0x2dda055c0cb018a 0x994131860b0f0a 0x14ec2b387b50c1e 0x7ee02d84508327) (w 0x1a1c18587110336 0x10646a086dd0f46 0x15dc4ad826389b2 0x11fc3d281d30aea)))) (q (q (q (w 0xb440e88b510b2 0x15442a685550a96 0x15dc131895e8517 0x1e9423f854b1866) (w 0x15540f385510a9a 0x98e02881e717de 0x7400f87210191 0x27243f98ac30c7a)) (q (w 0x136422184f71a82 0x7642ba85770a36 0x152c0168263102e 0x15442a685550cb6) (w 0x19840f38c3684c7 0xb16304860b1052 0x98e2a5828b04c6 0xa2e0fb83770655))) (q (q (w 0x142429a849904c5 0x32c01d86ab0a0e 0x31405586f7004e 0xb2435d8d4284c7) (w 0x7dc19082450d0e 0x1444024805b008a 0x349423f819b03da 0x4142a8854d1392)) (q (w 0x256c62441f781ea 0x124420a8b41115e 0x74c45a854b03ee 0x1032163c55510b2) (w 0x26426b8bd700e6 0x1ff431c84eb016a 0xb0c16e8b410cc2 0x5fc248849d092a))))) (q (q (q (q (w 0x56416385050326 0x345c0e9818902ba 0x207445a8859107a 0x15342aa854b005a) (w 0x14408180ef0aa2 0x64e10382c48133 0x26dc1ff83c11069 0x145461942c783ce)) (q (w 0xb1e16182c68593 0x7dc249849b0cd2 0x5fa0fbc1030aaa 0x9040fb8505058e) (w 0x3bc08180990326 0xec01686ab04c6 0x9c2aa80cb0a96 0x26606280ab0dee))) (q (q (w 0xda42d0828d07ed 0x64e28483270826 0x15403e8acd0489 0x85c0c980ef0282) (w 0xcec18383170fbe 0x8dc2c086a90f52 0x6a4110804f056e 0x29bc49f83c1066e)) (q (w 0x26445e883111fa 0x32c05586db0aaa 0x196c013854b0076 0x1c4203ec051018a) (w 0x107465580998616 0x141c28488210652 0x258c28840ab83fa 0x107418584b70aa6)))) (q (q (q (w 0xb428483290156 0x1d3c28840ab83fa 0x105c20d82a912c6 0x2ac07a810516c2) (w 0x3160fe8049005a 0x14145b9851f0a75 0x40c0f687bf018a 0x1f40fe80490156)) (q (w 0x1f6013803b005a 0x2ae36a8547108d 0x1bba062c54d1b39 0x1442065c6a70786) (w 0x1cd425b8553025a 0xb40f6800908fe 0x113a004c0f5020a 0x31e20c9c43300b6))) (q (q (w 0x3840fbc511088e 0x22fa122c30d0e22 0x20b2131c3b71356 0xb402c42a9944a) (w 0x1e341228025003a 0x1dcc23f87510eba 0x1264615802d0f42 0x2cf202cc5070a12)) (q (w 0x1cd4012801d0eb6 0x1444070812d12c6 0xb402c84b70aa6 0x1d4449740598a12) (w 0x12dc25981fa848b 0x9143c987a1061a 0x16400380010092 0x141c2848c2b0932)))))))) (q (q (q (q (q (q (q (w 0x1f4013803b005a 0xe5c3db86d080b3 0xb120fdc9730c46 0xbcc45a819f0dee) (w 0x141c29a81fb121a 0x2462122c9150a96 0x23d215bc90d175e 0x9c01d889f048a)) (q (w 0x38a02cc05900fa 0x2cf2071c14d0252 0x1c440a6c025003a 0x1d743e0855701c6) (w 0x1e843ba847f0ace 0x70439942458932 0x245a162c5350a96 0x7ec0ba42c783f6))) (q (q (w 0x197c1638ca102eb 0x12f42a9854115da 0x152c01682450966 0x1b1438942458a6a) (w 0x1b643688aef04de 0xb1e028889b1276 0x201416c81bb07e1 0x74c5958c3b06d2)) (q (w 0xb3e41288f910c2 0x2f140d486c31991 0x14427980ad09d6 0x33c0bc83f085bb) (w 0x2ae440681bb00ce 0x1f9c2bb84d905ba 0x20b44348ce103a6 0xb3c29a830f03f6)))) (q (q (q (w 0xf5c2098535058e 0x6ec112406782ce 0x19a067c6f905b2 0x11fc4e4871101b6) (w 0x19e01684990ace 0x19a0a6c75d0299 0x1e840a6807d0a96 0x9c2a885550df2)) (q (w 0x19e24c803b005a 0x91a0bcc6dd08b9 0x198c2258b2d0506 0x1e8416d81791942) (w 0xf3c5134225938a 0x34c0d480d70796 0x33843ef8073015a 0x21b43fb830f09f6))) (q (q (w 0x20c447e8811123e 0x36c1128067114e 0x33c0a689c90e22 0x1be43d0847f0ace) (w 0xb412285550aa2 0x271403e854b0076 0x12640138c2b00b2 0x19e02885070a12)) (q (w 0x1f0421981bf0aad 0x1ce00087751392 0x322c18687930ea1 0x144401e804508a2) (w 0x53600084b70966 0x16c64580450a21 0x1e844e487510866 0x224a022c001029a))))) (q (q (q (q (w 0x1a3c18788a902da 0x16c18788a680b7 0x74121822104c6 0x155c0718711004a) (w 0xcea02dc54b005a 0x1b441e08d6b0d12 0x53649d88571126 0x5b645881fb1171)) (q (w 0x79c1fd8c1d0801 0x1440b6838d16ca 0x112c63c414d829a 0x36c0a68179170e) (w 0x1d743a887111392 0x16c2aa81670f42 0x11fc2b387750f82 0xb44e28499008a))) (q (q (w 0x142461585070a6a 0x4b402f8510829b 0x5340018025003a 0x1f0402d85550e62) (w 0x11423f85670eea 0x14d401689c50932 0xe2848c2b0a0e 0xcfc027c04f1801)) (q (w 0x24fc1e081a9199e 0xc453886d117a 0x159c3e0805b0aaa 0x14d42a5877508fe) (w 0x141c24c804500ce 0x1644e285091856 0xec016802700fa 0x15045d38aec8007)))) (q (q (q (w 0x19c00185510aa6 0x30ac29a8499008a 0xb44e285070a12 0x16403e80270076) (w 0x1661d188c48007 0xb6c37e8b2902fe 0x22a444f878f0d4e 0x186a02dc5350a96)) (q (w 0x1240c9812b1a6a 0x1e64079810111ee 0x1e843ba85670ea2 0x7e45b1405f8a06) (w 0x23d40fd890c80cf 0x19c29c805f029b 0x147c29a854b005a 0x14e40bf416d8aa6))) (q (q (w 0xbcc16d86fd00be 0x16c28f855302da 0x5d432f405f805a 0x5dc0b883f082db) (w 0xb6c37e82c502eb 0xb402d805f02da 0x2afa02dc5350a96 0x229c493830f1422)) (q (w 0x12c09a405f80a2 0x1e3c451853d0a86 0x2cb209ac0511152 0xfa43318493050a) (w 0x4d416d86fd1942 0x1bbc37583a30c72 0x4d645486c10d4e 0x153c2a980451ac5)))))) (q (q (q (q (q (w 0x5de02882b682db 0x6fe0aa876311f1 0x7e6478895d1295 0x10540df88331242) (w 0xb403380f302da 0x3bc02f81770046 0x1d740fb40678a96 0x27240dfc0dd0ea2)) (q (w 0x8c0b68b07008a 0x21320b6c54f0aa6 0x3b45b188e91736 0x7de02883e081db) (w 0x2c9c5a284cd0ce9 0x14f431185ed09ea 0x20cc47f892111e2 0x5b4248841503ee))) (q (q (w 0x152c016817700ce 0x19e20980ef00be 0xb6c37e813102d9 0x153c09a806705e6) (w 0x14142a5802d0aa6 0x19e077805f00b6 0x1445af8baf10d1 0x258c0a785108263)) (q (w 0x150209ac023005a 0x4c6077805f0262 0x7d447880490269 0x24840e989cb04c2) (w 0x4c4077883310de 0x17c2a080ed01e6 0x16441a40ed81de 0x1b04353890f0dde)))) (q (q (q (w 0x2a3202cc6c11362 0x164419886f03a6 0x150407682db0dfa 0x152c02d850500ce) (w 0x224a02cc0ef00be 0x22fa02dc8a9032e 0x16402d8b6b07c2 0x144077854b00be)) (q (w 0x1e840df813480b3 0xb40118415008a 0x17e55087fa808b 0x14d42bb8c3b09b2) (w 0x98444c80450a0a 0x74c44f854b1146 0x52a033c8571036 0x3b6481802d008a))) (q (q (w 0x3b4282817502fd 0x227c03380ed85b6 0x15442a68555005a 0x2722033c0590df2) (w 0x4c6011802d008a 0x272c09ac1f50091 0x271406f84850297 0x37e077802d04ca)) (q (w 0x213442181d304c1 0x1fdc12f414f906a 0x3cc38680cf068e 0xcc40fa8049029e) (w 0xc3c077802d11d2 0x5d6348859a82db 0x208c3118be90bda 0x104c0b68825105a))))) (q (q (q (q (w 0x107c288416d8046 0x12438289630f32 0x53c19880f303ea 0x1554077854b005a) (w 0x30920bbc30f0aa2 0x19d42cd864d0d22 0x331c31185ed09ea 0x5dc412882d1046)) (q (w 0x152c0b685470a7a 0x4c424880450826 0x15342a8802301be 0x181a06fc0510aaa) (w 0x3cc47b413183a6 0xd1c550814e82db 0x159c4268491092a 0xcc40fa804902da))) (q (q (w 0xc3c29a80ef11d2 0xfc416c87f2829f 0x25cc0d681d706d2 0x205c412882d144a) (w 0x14d401686ab029e 0x14d42a5814d0a0a 0x15342aa80df0a0a 0x19c02c86f90aa2)) (q (w 0x19c17980ec80cf 0x15342aa802d0df2 0x512033c0590aa2 0x227c4d2804515ae) (w 0x51206fc0ef1036 0x216402281d312b6 0x37c5b5881d116a 0x1324511404581de)))) (q (q (q (w 0xcdc0d483ff01a2 0x26941e081410aee 0x34640d88571126 0x5b206fcbd30091) (w 0x2dac09088b50296 0x114282853501a2 0x3bc2a5802d00ce 0x1642a8854d0aaa)) (q (w 0x274c3548908808b 0x155402288a710da 0xec02880ef00b2 0xe001807d004e) (w 0x26fa022c17307dd 0x114a02cc6a50ca2 0x326445f40678036 0x29241fd40d19066))) (q (q (w 0x86a076c05103ce 0x344454414b8c62 0x53602883bc81a3 0xeea0a7c05104e9) (w 0x1443d4417380a2 0x6fe02889d282ef 0xe0a0fdc051070d 0x144528421b80a2)) (q (w 0x90e02884ce844b 0x2822122c05114cd 0x1444ca425f80a2 0x9960288a7884c7) (w 0x2b6213ac05115a5 0x1444e3428580a2 0xb160288aaa856f 0x2b6a163c0511591))))))) (q (q (q (q (q (q (w 0x14458f42cf80a2 0x3e028800e85bb 0x264a17ec0511645 0x144009430180a2) (w 0x5602880148027 0x75218fc0511431 0x14427c41d580a2 0xd160288bbe864b)) (q (w 0x29221a3c051169d 0x144337434980a2 0xba602882e88697 0x2f0a1a7c0511795) (w 0x144565435180a2 0xdbe0288bf086a7 0x279a1bbc051078d 0x14460d438380a2))) (q (q (w 0xebe028897a870f 0x33221dac0511001 0x14466843b780a2 0xef602889668777) (w 0x332a1e3c05118e9 0x14456343c980a2 0x626028818887c3 0x2e2a0e8c05103a1)) (q (w 0x144502442b80a2 0x112e02889e08893 0xa028c0511ab1 0x125403340038472) (w 0xa8e151843480cf 0xbcc48088cf1219 0x9fc59944359232 0xb406e896284ff)))) (q (q (q (w 0x5a40b7819c88af 0x5be35481be82d3 0x293a0dfcc3b0ff5 0x79c07683ff0566) (w 0x79c0ec881681db 0xd2407686f088bb 0xd2600787ec81db 0xcdc19d804f0351)) (q (w 0x19a2027c30f0782 0xa7c30a445f85b6 0x29c09581690a22 0x34bc4ba879b0e0e) (w 0x8459e40a78f4a 0x1d6408380010036 0x2dac02d41078e56 0x3652090c1210542))) (q (q (w 0x144425b81210a9a 0x141c07780f301ba 0x14016807d000e 0x105c11c80270a96) (w 0x2332003c0030836 0x486576854116d6 0x2dac06387ff1211 0x16e02d88a6818f)) (q (w 0x224a060c0c1018e 0x1240fa80c11396 0x154c2a787a50e0e 0x3062a5802d0242) (w 0x27e2063cb6b1669 0x1174063881b0c0e 0x21640b788b2818f 0x3042aa80c71126))))) (q (q (q (q (w 0x9c20e841b000e 0x161411c800500fa 0x141428380ef0006 0x31e30b8200800f) (w 0x22f445f82c71655 0x3cc08080c08243 0x31c29c850901de 0x152c02d81210e36)) (q (w 0xc2c280070a6a 0x8e4002802700fa 0x27d430b883080b7 0x206c16489f88183) (w 0x42c3ee40c18182 0x74c6278be3028a 0x20744f4885912b6 0x161420b80c11126))) (q (q (w 0x31e4fa8b348183 0x2b7c090c28507f5 0x229c42b83c102d3 0x182063c45d018e) (w 0xc3c0e9850901de 0x31c449881d10b2 0x1402d85550182 0x8e4013854b00fa)) (q (w 0x1c29a80030b0a 0x16e0b68508800f 0x36c0ee89bd0fbd 0x20c428a810710a2) (w 0x1d9c16d891e8183 0x2424288842f0c2a 0x3cc38880c78256 0x11fc5fb879b0182)))) (q (q (q (w 0xc3c35385150f4a 0x249c47785530a9e 0x9c453883115da 0x27bc002802d00fa) (w 0x1074209850701de 0x8e400385050836 0x99c41940c18006 0x1454187823e82df)) (q (w 0xe1a133c67902de 0x9c2a5830f1422 0xa7e11c850701de 0x3cc19881350e0d) (w 0x1e9414f8733061e 0xb413385530a9e 0x27bc2c28027000a 0x106c20e850701de))) (q (q (w 0x30400182390a0a 0x136427a88d2826b 0xdd41b680a684cf 0x20ec16c80f307ce) (w 0x6b40f281dd0ff6 0x18e41d182670af2 0x153c28a89bf1652 0x150444c86a70aa6)) (q (w 0x30409a881b1152 0x152c002802d00fa 0x10744f78507004e 0x8e400385050836) (w 0x4c447740a78006 0x54a060c83114de 0x191c5394131839a 0xadc416823305d6)))))) (q (q (q (q (q (w 0x163c4138b5b08be 0x137c3f9804903ea 0x205407980cf0e0e 0x161440d88170262) (w 0x1e843d28555083a 0x106c2a887730f5a 0x304016854d0a0a 0x3bc05386db0df2)) (q (w 0xc00389ef0a0e 0x8e4002802700fa 0x210c4b7823e826b 0x7d4024870701e6) (w 0x161418788e90662 0x106c2a887a5083a 0x304016854d0a0a 0x141c07780a70db6))) (q (q (w 0x14013800313de 0x41a024c1350472 0x20c06787ed01b6 0x319c0a187fb00f2) (w 0x215c44c81d30a2a 0x1e943d081350092 0x29c2aa854d0aa2 0x27bc28280ef0836)) (q (w 0xb403e80270a0e 0x8e40038003000a 0x1a9c38f86ee8093 0x29e360895100f3) (w 0x41e40d88331062 0x4d628a81dd0289 0x18540ce83a51749 0x4ac3cd85110086)))) (q (q (q (w 0x5ac0b88b070f4a 0x4d4428853902da 0x1c002802d11de 0x8e401385530a3e) (w 0x2ba46d2404381de 0x8f44088c3b123e 0x16f40ee84531542 0x5b42b3885116e6)) (q (w 0xb428180430326 0x1c001854b000a 0x9c2a9851f0a6a 0x4a442540438472) (w 0x1e6c06387a50e0e 0x106c37987a50a2a 0x1424209841d082e 0xb457685530086))) (q (q (w 0x147c00380030b0a 0x152c0248535020e 0x8e4002807d004e 0x161411c87428087) (w 0x3bc06f816c818f 0x37e11c8005005a 0x14d400180c70085 0x294c44e40438092)) (q (w 0x18e42de88ab018f 0x14541338570826b 0x64c0b68a6c82a7 0x159c0a9889913f2) (w 0x154c4df8639026a 0x229c45485410d4e 0xb403e81070086 0xc2c2854b000a))))) (q (q (q (q (w 0x12428f8535000e 0x502021c239004e 0x44406081079a12 0x159c428841b0b7a) (w 0x74c453851f005a 0x250209ac83114de 0x16a0a9c5150112 0x54c47786f30326)) (q (w 0x14e43d080cf1022 0x1f44188a6f026a 0xc2c28005005a 0x154436d80490a3e) (w 0x1c0218239004e 0x106c5978130826b 0x16140168567102a 0xe9c02283e882a7))) (q (q (w 0x30ec416804585b6 0x1e8406787f303ae 0xb440b81530a72 0x14d4001854b000a) (w 0x15442aa80490a3e 0x10c37c8239004e 0x272a0a9c135000e 0x106c0fa850901de)) (q (w 0x9a0b5c56716e6 0xc002802d008a 0x182022c6f90472 0x14545fd4061861e) (w 0x21a43f3880d11d6 0x30ec4b6880282e3 0x184085811302e2 0xc3c06f8509082e)))) (q (q (q (w 0x1e8406787f7008a 0xb40a9816b0a72 0xc2c2854b000a 0x1554024851f0a6a) (w 0x10c11c80270aa2 0x17c44c40df800e 0x117c45182a51876 0x20ec20d85bd093a)) (q (w 0x6fa02fc5350ace 0x1143d088a3019e 0x215c0e9805f0a72 0x1be409a80df1036) (w 0x147c02185550aa2 0xb403e80490a6a 0xc013854b000a 0x1f7a003c239000e))) (q (q (w 0x145411d4043802a 0x5400987e8808b 0x79c17e4049801e 0x17c21a88b480bf) (w 0xc2c280270a96 0x1f444f80051052 0x33e00389150472 0x161428380ef00c1)) (q (w 0x186414886503a6 0x30cc48682f31169 0x105c473851512da 0x74c03085910a6a) (w 0x227c067855510ca 0x152c00180071052 0x8e4002802700fa 0xc01d88188007))))))))) (q (q (q (q (q (q (q (q (w 0x1e17d8da2800b 0xe1c104838913fd 0x32c2013c005061e 0x22f2030c22d0bc6) (w 0x9e493854b004e 0x141c03ec0ff114d 0x20ca013c0271062 0x223a067c8a91b2e)) (q (w 0x21c447740df8006 0x11320a9c9ef026b 0x9d20b5c4b70966 0x54a0b8c2fb1546) (w 0x37c0f3850701de 0x17ec65b4027804e 0x2340a34153811a 0x207c2b841478a2a))) (q (q (w 0x64e2fd84f5196e 0x2da2013c0271179 0x23f44188c4501f2 0x76441a419d81de) (w 0x9c0ce41bf83c2 0x20c2013c507000a 0x4c1a4407d80fa 0xbb40a6419d802a)) (q (w 0x1f211dc3fb0802 0x3b2013c507004e 0x3b62a580ef03ce 0x152c43683af10a1) (w 0x23bc0ca8504847b 0x8f42a9854f10e2 0x229c081812f005a 0x37c07780ed03ce)))) (q (q (q (w 0x189c2d14027804e 0x249a06fc5ef041a 0x6a2013c507004e 0xf4c4aa8c690dea) (w 0x22f2076c6a719fe 0x10244f84027804e 0x152c0cb419581de 0xef41fb423d804e)) (q (w 0x1024429423f82e6 0x99e41980ef01f2 0x21bc59b81d907f5 0x8f4133850684eb) (w 0x9c2a586ab0b0a 0x904081820084cf 0x23c4f8420181de 0x90607f80ef1136))) (q (q (w 0x9041c68c450805 0x141c077820101f2 0x14013854b0d56 0xe041de420184ce) (w 0x99e1a8897c8483 0xa7e00780150f85 0xb260a683bd07fd 0xbae11d83910702)) (q (w 0xbaa133c38d04cd 0xd7c1de42eb83ce 0x151c4db83fb0316 0x34408188530726) (w 0x3460f3812f01de 0xc0463b86c51671 0x25a41718a37077a 0xef2179c38d1966))))) (q (q (q (q (w 0xcc620083fb0772 0xe0414283bd14f9 0x34428343498662 0xc100823d1122) (w 0x3bc0fb40d1804e 0x251c1cd80788403 0x224c081883d1a2e 0x141c360854b0402)) (q (w 0x9e0688027117e 0x1e640b80ff10ad 0x1442068c0ed10d9 0x4946a587110082) (w 0x21c401420181e2 0x167c2ee8908847b 0xd463798211152a 0x32521afc08b08d5))) (q (q (w 0x4c02143a58bba 0xdc43b44043801e 0x340444e436b86d6 0x1c1c06e8511074f) (w 0x226c01187a500e6 0x10bc030890880e7 0xc3c5ea8908875f 0x14540468afe8807)) (q (w 0xc201888e886b 0x21b413988ee8807 0x21440ee80ed10e2 0x3bc07f81031062) (w 0x100c45385070a0a 0xc44788db124e 0x150c66344038a96 0x2ca4328864f0776)))) (q (q (q (w 0x117e36086a5137e 0x118e2f786230b45 0x1a1a23bc62f198d 0x10cc2884479860e) (w 0x11f60e9887088f7 0x54a25ac8351086 0x14540c941538a2a 0x224461183868327)) (q (w 0x7da1c3c30f0006 0x2f5448544cf9aca 0x133c27ec30f09f3 0xe1e201854b070e) (w 0x133e41680ff1145 0x27c440a81031035 0x226c07f88248a4b 0x22040ee80448a4f))) (q (q (w 0xb861708868808b 0x151c2bfc1fb128d 0x77c58587f28b13 0xf442c4458f835a) (w 0x1a9c28385251652 0x20e40a388428b23 0xb4153827303ba 0x169e08180ef025e)) (q (w 0x25c12e89ef0381 0x21c447541c190d2 0x984472425d9116 0x704139825d0c86) (w 0x141407781030b4e 0x2d7c4df80c70a0e 0x4bc01686a70006 0x152c20183870b22)))))) (q (q (q (q (q (w 0x2c1c3b887c6818f 0x124c596858706da 0xb7c333866307da 0x79441d87fb01e6) (w 0x4bc01681ad03ba 0x1bf428285070b22 0x15042a78553018e 0x9dc1d189bf0c72)) (q (w 0x1a9c0138b290e3e 0x7061c3854b0806 0x22642c2841500e5 0x153c0e0887113f2) (w 0xc43c85410aa6 0xe1c2c8812f005a 0x141c077854b0806 0x25c2bf40738a0a))) (q (q (w 0x2ca41e8890f106a 0x2c2c3fa41c18d4e 0x9860d681dd03ca 0x210a022c0451071) (w 0x114438829d0afe 0xf440e0827304c2 0x1cc0818b290746 0x31c28380ef0a0a)) (q (w 0x1a9c2c8812f005a 0x100c013854b0006 0x5643f24027870e 0x21bc0a081890102) (w 0x33fc43888f104e6 0x40c42981dd0a8e 0x22a4283850501de 0x9c44888df019e)))) (q (q (q (w 0x152c0018403070e 0x1ce20e8508804f 0x1f0a063c135111d 0x15cc0a183c90106) (w 0x8441d240cf8a2a 0x2f6a09ac41313d2 0x2d741ca821b0e3e 0xc053888e84e7)) (q (w 0xe1e116890886db 0x14d4053836d12a6 0xb22053c54b004e 0x8ee11d837f071e) (w 0x336a164c51515fd 0x3f4100436d845a 0x147c23f8d2f1aee 0x331444e4201804e))) (q (q (w 0x83454f824e86ff 0x1c7c34c851513f2 0x1dc19b833d0292 0x14243f684130456) (w 0x1a9c0778109021e 0xf441dd438f83ba 0x1a9c1cac6c10dde 0x1134219816c8793)) (q (w 0xe5445343ed8a12 0x14d42a580a70d4e 0xbc40a740a7804e 0x344447440385ca) (w 0x22f44c487de81a3 0x1f7a2a7c88f10da 0x3444c38317021e 0x21b40e383d312aa))))) (q (q (q (q (w 0xb7c0bf40d1911e 0x9e41d48974838f 0xcac1f883eb0612 0x6c41b9810318a6) (w 0x1f140f685088b0f 0x147c69785570932 0x7340f088588aaf 0x32413d83788b4f)) (q (w 0x1e0c3a481c30612 0x1efc09f83290656 0x54400e8025003e 0x155c28484b3097e) (w 0x9c07f85ff0002 0x5bc418401f814e 0x1c2c11182ac8193 0xf7c1ed83710eaa))) (q (q (w 0x12fc25e87b50612 0x14ec09f83290656 0x7401280010ace 0x142400f85ff0932) (w 0xc06480ff0f62 0x605380270a3e 0x207400fc1e10475 0x1cc2ff416f902a)) (q (w 0x3fc0928c8907ca 0xf442bf41c3814e 0x1a9c41882239652 0x152c00081c3102a) (w 0x2332000c0270a6a 0x24fc0e1c6c10196 0x262c1b686f084f7 0x21b445e83d315c2)))) (q (q (q (w 0x70e13d8a250386 0x7ac321890f1211 0x245c1d18a250de2 0xb2c05f8afb07ce) (w 0x5ec14088cb012a 0x1c1c38e873b02ae 0x6e4495832b004a 0x48c0e183d706e6)) (q (w 0x34bc25b8511024e 0x1aac06487b10a12 0x1428f85350a96 0x14e4053810302ce) (w 0x207205fc0270002 0x4e20f5c831032e 0x209a0d7c125035e 0x161c37e882d188e))) (q (q (w 0xb441881eb0d82 0x14e405f8553035e 0x147c2a580010206 0x9b2000c0a7004e) (w 0x331445940bf83ce 0x256c60788ae83d7 0xe84176870284db 0xf0c19880cb07fe)) (q (w 0x152c1e482a08197 0x409780270a6a 0x1a9c1ca885084f7 0x14d42a581dd055b) (w 0x1134020855686db 0x2aca0b5c16b08a6 0x4ac23d43798a2a 0xc9c20c80988743))))))) (q (q (q (q (q (q (w 0x11fc1d080090a12 0x34204cc02d0aa6 0x88c44741c18382 0xf2447742238d4e) (w 0x2ba40e3891e87a7 0x1c5c03583c9075e 0xe8422684530e0a 0x3d4111887107a6)) (q (w 0x126428480ef020a 0x7042a98567092a 0x147c29a854b0006 0x9ec1b6812f005a) (w 0x70601380a70002 0x3b44aa80ef1885 0x152c0e082ac81db 0x22f20e0c0270a6a))) (q (q (w 0x9c29a854b0792 0x252a0e3c00103ce 0x1bf4440888b0a2a 0x21542a985870132) (w 0x4bc016854b0006 0x2c2c170422386e6 0x1fdc3538b290746 0x74c0d6854b10da)) (q (w 0x2340c9814684f7 0xf9c1658803101a 0x161403f89750752 0x161c04c86fd1392) (w 0x94111827b0aa6 0x2bf4629832b0612 0x74c0f281c706e6 0x147c29a854b035a)))) (q (q (q (w 0x40c000812f005a 0x9c0e08539014e 0x223c48788548327 0x223c0cb887a838f) (w 0xe5406588bc84f7 0x152c001827b0d4e 0x29c0b3831b0a6a 0x32e0c980270382)) (q (w 0xc447890f0445 0x9ee5ea88628447 0x23ac4df864311c9 0x1bf42ba851511de) (w 0x9ec2a985870132 0xc1c11186a701da 0x64c065837318a6 0x4bc01681c10a72))) (q (q (w 0x147c29a854b0002 0x27fa000c0a7004e 0xf2c0a740a78422 0x303c47840cb879e) (w 0x331448540ed92ba 0x343c02889808327 0x22fc49385351152 0x7841c983308383)) (q (w 0x9061208da28447 0x21bc13a827b83b2 0x3fc1118853035e 0x224401388bf0382) (w 0x441989270006 0xab627e88908383 0x2482170c0010006 0x72c1ef83e302fe))))) (q (q (q (q (w 0x9447f813f0656 0x14d42ff841d003a 0x401388df124e 0xdb607f85090826) (w 0xf9c14080c30129 0xd040ab83a302f6 0x1aa4116871d0e76 0xcac00e890b0e0e)) (q (w 0xdcc1838309027e 0x48c1b68c530372 0x80425b8511024e 0x3fc6bb85090932) (w 0x20cc0e082e11152 0xc44880270a3e 0xd2204ac00111be 0x70645f80c383ce))) (q (q (w 0x161c04c81f915cd 0x214c2a9853906e6 0x152c0e981dd10de 0x4bc46f851f0a6a) (w 0x2540e082e11152 0x40018891124e 0x25742ba41f9804e 0x26629c83730132)) (q (w 0x125424c816b01d9 0x80646f851f1a62 0x3b424a84991811 0x80404c88df0ace) (w 0x4bc28f85350a96 0x2540e082e11152 0x40018891124e 0x2d2a04cc1f9004e)))) (q (q (q (w 0x72c0f7892115ce 0x2c242098503082e 0x110c0b5872f0f22 0x54407687b50f76) (w 0x7e409788df0a6a 0x14442a984bd0966 0xb844548099096e 0x224449380950382)) (q (w 0x9e01380010006 0x9c629830709f1 0x2540e082e11152 0x449380031122) (w 0xfe4176844a8003 0x17a445940278786 0x41422b4095915e 0x132c26686ea8133))) (q (q (w 0x1c7c225416b8882 0x20e40ed83768383 0x24da0f7c87b111e 0x1b434341f98c56) (w 0xada036c7110b16 0x3584369867f0566 0x19ea100c62909de 0xe1415b84030c96)) (q (w 0x18a436886d30942 0x80c03642e18d82 0x1b62848329064e 0x1b5a101c20913fd) (w 0x33d4442436d9ade 0x1b621cac1f90e3e 0x4942a043d3851e 0xcfc508871e87bf)))))) (q (q (q (q (q (w 0x22ca19fc30f0d4e 0x5640c44135826a 0x21b4092883087c7 0xc3c4aa81f70897) (w 0x1136000850f1aca 0x7044aa89510895 0x113429a850f061e 0x143a225c0050002)) (q (w 0x4225881b07be 0xd7e27b835e87bf 0x2045ea83170fd9 0x112e67f8141113a) (w 0xe3e0ee8879071e 0x20403b81590fd9 0xcfa226c1410312 0x104c1a8433f9aca))) (q (q (w 0x8343188ac086a3 0x21e4282841313f2 0x21e40e088a70006 0x35940a3447b8006) (w 0xcfc001887908f6 0x1e04447433f87be 0x17ec33e447b8006 0x8ac3ef44a189ea)) (q (w 0x7dc1c389f28967 0x7de19f853508f6 0x44c3c084b313e5 0x14d423d81f70216) (w 0x16a0fbc3df067e 0x14e429b8431015e 0x138c32a893280b7 0x11b423485e90ad6)))) (q (q (q (w 0x3bc0a485090826 0x226404681470a2a 0x10bc1c7883b00b6 0x9a4097802d0a1a) (w 0x2be00188790382 0x18ac1788b051139 0x7040958129015e 0x1b0400188790a82)) (q (w 0xcfc0fb850f114e 0xa2057c00107be 0x94194412b804a 0xb4c4c28707060e) (w 0x1b409541f78746 0x1b628485070652 0x5ba19fc4dd184d 0x26121c3c0ff0206))) (q (q (w 0xe3e0928959166e 0x216441a81bf0475 0x5bc09281c30ac2 0x16c183806c82df) (w 0x11c2038123071e 0xe4401341c38a0e 0x7040e1881d1062 0x141c29a816f070e)) (q (w 0xe1c000850f0d56 0x428680af000a 0x198416f84de82df 0x1bf433189ef146a) (w 0x1afc41685270c72 0x124431986290c5e 0x16442ae8559198e 0x163c41641c38c32))))) (q (q (q (q (w 0x9dc0fc8d6f05a6 0x1da211dc547126e 0xc8c19082d306aa 0x198c2cb82d7059a) (w 0x149c29085230dfa 0x18a4317853b105a 0x15742ac8cc70922 0x1c7c35f8b290c72)) (q (w 0x18640e185030476 0x1efc3538547126e 0x20c438687070f66 0x4140f685250132) (w 0x3bc07f80dd0206 0x143402387b10636 0x2bc0b780010a1e 0x8ee11688268387))) (q (q (w 0xc1c353871f0682 0xb4c16683e88643 0x1c34383831d0ed2 0x209437e841d0b26) (w 0x9dc0fc8631105a 0x186434283090642 0xda44a341f9926e 0x141c29a8327063b)) (q (w 0x3241bd81f91062 0x11c3d880051062 0x14d4000850f0a1a 0x5bc0e185090a0e) (w 0xc1c4aa40c9815e 0x24220fcc7b100da 0x110c190c6f3198a 0x1424217886d03f2)))) (q (q (q (w 0xd04116886283f3 0xd5618386a70e3e 0x197c51a841d08c1 0x18ac318891710d2) (w 0x14243d8806d06aa 0x331432f43558c32 0x24dc1aa841710c6 0x10bc00281f9121e)) (q (w 0x14d4284850d008e 0x143c09181250a0e 0x2bc0b781c30192 0xc5c5ea40c98002) (w 0x70e3ee88b302df 0x20f449b8d6f0381 0x7bc15083771a2e 0x3bc08180bf025e))) (q (q (w 0x7e606480af0006 0xd561e182ed07fd 0x2d0449b86330381 0x345c1e4855d0ab2) (w 0x2fc0f782a106ee 0x79c1bb41ef825e 0x26fa150c87b111e 0x17a4271856b0caa)) (q (w 0x22ca1bdc46d08d2 0xd408e80e717aa 0x9a435382c906f6 0x51c04681e70382) (w 0x17a418240e78a2a 0x39c0b58a1f05ba 0xc04681471a5a 0x1b040f386a703ca)))))))) (q (q (q (q (q (w 0x296429a8d4681cf 0x704073811d8a0e 0xa840f388bd0d82 0x110c08e40e78006) (w 0xd5445e826d0d82 0x59c15080e70382 0xc6c0fc800303de 0xb4a073c0c9015e)) (q (w 0x6d41f883eb05aa 0x77428a89ba823b 0x7be41c88810ff2 0x7e60ee81e50fe9) (w 0x1da41a18d371109 0x18e433182cd05ae 0x35bc44586bf0dfa 0x77449b83950c32))) (q (q (w 0xa8644788390a8e 0x98442380611099 0x7740e0827705a6 0xdac08e4061885e) (w 0x2ef41dd411d9732 0x151c6b789368593 0xebc574811c859b 0x2f5442342d59022)) (q (w 0xb541668017062e 0x7040a08081010e 0x115c150806119fe 0x1c3408180ef0006) (w 0x3d402381050e0e 0x19da00bc12f005a 0x1862f1864305e2 0x428780170a19)))) (q (q (q (w 0x5e05780c901ce 0x12ec3b482cb0199 0x1e9403f80710962 0x1c3438380290e2e) (w 0xc2419580250e0a 0x314c1b9853700b6 0x71c41c87f90252 0x141c24c8047005a)) (q (w 0x54c38440718a12 0x7dc130884d0396 0x214409481c104ee 0x14d4097802d054e) (w 0x77428484130a0e 0x20340a98802810f 0xfac1f386fd0596 0xa403f876905a6))) (q (q (w 0x66c012870d0e0e 0xc2c184832b17ba 0x21c62983730a6e 0x6b40ee81e500e2) (w 0x11c097802d0006 0x21e28484130a0e 0x29a4066c013053d 0x114440855d0a2a)) (q (w 0x19a43ec82a2808b 0x106422287050cc2 0x28d42b3851d008a 0x24dc44586190dfa) (w 0x11c097802d072a 0x142428384990a6a 0x1434001888f002e 0x32407380010a1e))))) (q (q (q (w 0x13dc28a8468808b 0x16c03888810112 0x4a402281670362 0x4bc0168003038e) (w 0x104c2838047085e 0x143400b80870a12 0x32407380010a1e 0x15844364045815e)) (q (w 0x316433c407181a2 0x3164477407180e2 0x1564084816481a3 0xf24166839b0532) (w 0xc1c19d83cd126e 0x1c40c8812900da 0x704353812f005a 0x210c283853501a2))) (q (q (w 0xc745ee407198b2 0xeea0b2c535005a 0x1b04353833b1562 0x1c343d38687060e) (w 0x148419081650252 0x10c420b84190ace 0x4bc01680710886 0x126429a8047085e)) (w 0x38c5090a0e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,567520080616554591),(1,8121024553),(2,92369178271848),(3,1085473624411078815),(4,262472003637472701699581976582),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,9408406997672487878677),(15,140200685936797),(19,140200686092457),(20,30225802118760915273826308),(21,1044931881915957381),(22,548888),(29,92367097757721),(33,138553096519884),(34,9408596151606623158376),(36,126458468614348),(37,1148557009711145167),(39,8191223662972201336991),(40,139105066647721),(44,1148557008704356527),(45,262471398547351085027894116358),(47,9335079428127093751961),(48,9408924974859943256233),(50,2150183033198569307215257116270596),(51,31435502751195376564477957),(54,311982652999877828598768484358),(55,314468810239376558638877704217),(56,2843575070280356441307710538460283289204875284),(57,6778159109),(60,810734804546076693),(62,138550545940501),(63,454899300049461268),(67,347114768076280687053168387934262697058324),(71,626472621728827217097448947860),(72,9408830375624443101208),(74,1049444277635579968),(75,121506638315548),(76,1955489992997716795398),(81,515044718053547161499015979150),(82,123314344724816451221397570),(83,125906699329705),(84,11602018585693896905822474027063733342860883312644),(85,1139548160114786332),(87,9408406997672487878708),(93,9335079409980520824896),(95,88520954216476),(96,9372080977920785973272),(97,139101174309017),(98,15053115179580162408514),(99,9297879673212565520424),(100,9408524094012585230440),(101,12819202207),(102,981897982156013608),(103,36890539552946830690262018119471087656),(104,1135000025568583752),(111,1085493417432424617),(113,225197025745076243),(115,9408406997672487878720),(118,9371707185752676745288),(125,238708374114467845),(131,48362678154861646935826500),(140,98966516727957),(142,1000375240121573010574619697169),(143,1071984270166769830),(144,1139516821348925600),(149,247609771067777058394601570310),(152,76472970621166809058091156),(154,7379562420129420058688),(163,110512261243028),(165,76473302878739515617616004),(166,140200686117036),(167,12483674284),(168,191321265004572),(169,1085478024269602969),(170,1148557008570138844),(180,139101174481056),(181,9408965512754080833670),(182,32039965665502439871258630),(183,15503532179),(184,8892199937773231407263),(185,106115691282591),(186,1130533264413204676),(187,15503704236),(188,14905541229739600764978),(190,38387859393797552289415248),(191,2596428235756663880655476403601436),(194,995384038536683655),(196,549711874266461908909627220116),(201,1144040212722425982),(202,5132063716900321107571288869904405),(203,140204712902849),(205,32039854962522750940889106),(206,981897982156111924),(207,69276413722648),(208,1012656715235457101889978662916),(209,11946737790),(210,4503209963429913108658319292170375),(215,17044376592404),(223,106113676853276),(224,17114169513),(225,864784046181351488),(226,140204712624285),(227,140199007158302),(231,218256145440774),(232,7121289985950399848601),(234,626470506219228780348556173457),(241,110512261292185),(244,2878016373705731522564),(245,1031433179205279808),(246,1842008535035191302),(247,50780529794073310414471184),(248,139104999669917),(249,120960776265888),(252,88520953921552),(253,139100905914525),(255,17614299420346311582397303524809687060),(256,76473782548157217380049077),(257,103366241132713),(258,10773348923201055662084),(259,139103052849180),(269,103915996954781),(273,139101174309021),(274,106115557081245),(285,92919940972568),(286,7379458821942680289296),(287,58337607609941672504590495),(288,9334921799940307157151),(289,918843738142531741),(290,106114684551325),(292,8707894634869595381927),(294,3837377671030152536105),(302,72541452824113451903811624),(303,132504104640672),(305,105015844151461),(306,132504104698016),(307,9408979020801700700329),(309,1026924081684324520),(310,7084310920612691902528),(311,864795044384989340),(312,2150183034105780180760295616249860),(313,77078097613766275418529940),(314,1144020420841685022),(317,1139516821281775775),(319,727940177421832557065694158854),(322,139101174472878),(325,238715522013962260),(330,564565947583156974830799167623),(334,1139532215181967388),(338,1139543210366050457),(339,88520953937948),(340,74961592161355625025896472),(342,139650124464168),(346,16510263471),(347,139100905971886),(354,1144049558168707220),(355,140204712632501),(356,5132068674101345584791799876542633),(358,9408978983416090566804),(359,17114218668),(360,1139536064882180124),(361,14610298723676822274079),(368,9408979020802506006697),(371,9150454357554480742416),(372,132504104681649),(373,1148557006153785497),(377,1139516820744904864),(379,9335137996364538290321),(382,9335079428127093751968),(384,1139531664621707438),(385,139104060186781),(390,11953940561512800755716),(399,140202699489415),(400,1135017070549082181),(402,626472017708684324443113701564),(408,106115489931424),(411,1556646),(415,38689795687281930464141329),(418,9335178533707510620334),(419,539803519761609985081052635269),(420,139101174309024),(421,9408979023553701093566),(422,1148550411634647238),(423,1148557008502694056),(424,9298059832592233037893),(425,1148550411634352305),(430,9076816013242291151026),(431,8560194582591139291281),(433,1108009767241474203),(434,761196308493181061),(437,14905446628856040955950),(438,626473225859542497703018864788),(439,139104395731104),(443,140204712665248),(444,8191345271156719689873),(445,2843689419446607623812721307072569742623776904),(447,1031433178399973428),(449,132504104468637),(463,76169411045732989051043988),(464,4899201031),(466,1040457421158686884),(467,1031423282056323124),(472,1135012667871715449),(474,16980123793),(475,76473782494107423842148511),(477,1139548159443722414),(478,106115355779241),(483,76473450484245343721824413),(484,140204712902876),(489,1139540462862180517),(492,36876148658381668183556140),(496,9335115471767049961629),(497,549711874266461908909560070291),(498,3911160139874723610644),(502,2150192937625725560448417167589405),(505,1000294242054783379212738240556),(506,16711999641),(513,132503634845865),(516,626472621691933728950029844628),(517,108311694327940),(518,109411205955716),(519,116009819324548),(520,124804368744580),(527,1468216364308684806),(532,112163609419908),(533,981897982156251301),(534,125358017388676),(538,1085478024403820697),(542,113263121064070),(543,1121522765616701574),(544,126457663250566),(548,1040433780048076967),(549,6641589062843663286324),(550,36890539458853716002863793614118617140),(555,1106912743459423043588),(556,2398355985747239239697),(558,106113676853272),(559,77078356093387481264881688),(560,23576710133423741717233668),(561,9335137994714465509540),(562,1842008533156159492),(571,76473302878760408888573976),(572,12013486178),(574,905316444505579668),(575,15053020595190753755202),(578,19949416080169151068422148),(579,113809252466820),(581,1085488469965529241),(582,135251876954175),(583,27381235811),(587,2821381864280301323164607100889880085209677888),(592,1085498365570318505),(595,139101979844796),(598,138554573168781),(602,51082871952001191691665436),(608,69826572312649),(609,72846562326915467196104877),(610,69825565777970),(611,1144046262788169902),(615,1080962876816883733),(617,3651068964468400042257260734504964),(621,1035953266741813289),(627,71939277553794800009076881),(638,139650124816510),(640,14631461010),(658,98966516727829),(659,1026919681288339477),(662,126455984930844),(679,9297816611267272835102),(691,32039965719552235623956508),(705,15436906723),(708,140204712509597),(722,57181383442509),(723,88521222651934),(727,9408961004756541432034),(729,1139514621720789020),(732,1031423831812808851),(769,11602018585695060000643285393550582506921555861527),(771,110511657263252),(776,22541666254855),(790,1085498367650955437),(794,594282856124500891624589729940),(795,1135039063399170220),(799,1648379043718479918),(800,1040442026653720711),(811,1144046262788145326),(812,1144045712428351662),(815,1139536058506838046),(828,1139520665343819806),(841,140203706269907),(845,9335178533160573698252),(857,136904701681880),(863,140204713033900),(889,138553767559237),(896,1751936540138848260),(897,140204578291884),(898,1769950938648330244),(899,1787965337157812228),(902,1823994134176776196),(903,3318039),(904,1842008532686258180),(906,21103644549264233274324504181448286214),(911,17114325164),(916,163423802254450953630540414980),(923,292763115253374996),(924,3350807),(934,17114243244),(937,3350821),(944,1769972931565568044),(949,1842030525603495980),(951,1769946542883889170),(953,14352044320389790793794),(954,14499618272979467206722),(955,14794766178158820032578),(959,3431333108283651366932),(974,3318087),(976,14942340130748496445506),(978,14610298737421724516418),(979,27112800355),(984,548917),(987,139105066721452),(988,292763115857453076),(990,3318109),(993,756685010740740136),(996,9076843046387410583687),(997,3285359),(998,1026900988382969956),(1000,900800198816596040),(1006,864771401797632064),(1007,138548264091780),(1008,1130501371595841630),(1010,1143994578694602878),(1011,1080944183911415920),(1013,684627416702812184),(1014,810728206269186100),(1029,135252883685548),(1040,3984965149811403989012),(1045,2656623894335192104964),(1051,247610980067397176060280905734),(1056,3984965149812410720297),(1069,125906229469332),(1070,711649014467035166),(1075,310765968152494085),(1080,905316444572688532),(1081,1071984270167023791),(1082,9335097462319832539309),(1083,9224227824150619873437),(1087,3837377668281373466665),(1092,8892375589155761586312),(1099,3726535066004918345748),(1110,1085494517279432839),(1115,1468223511134265350),(1121,1134992872366907445),(1123,1026930674324283433),(1128,2150098844208105591415721020260358),(1132,1116972980930379896),(1134,1117012568181407864),(1136,1085493417767805061),(1140,139100368904345),(1147,262471398731795987425350795270),(1159,17114833055),(1165,22016455572359345734510957788409183065602837872644),(1172,846776247090651269),(1174,869294245831483545),(1176,1071984270166614182),(1178,576530579479601183),(1179,140204713017564),(1180,1062970470419120180),(1181,1067452075250319412),(1182,76473745654669071571763400),(1183,138549270151198),(1186,119305065267224),(1187,140204712886460),(1188,1116981226327506974),(1191,4686022500403527557182),(1195,8596867351469420511256),(1199,977367990826237982),(1200,140204713017532),(1201,19948382936384840604368900),(1202,135802303979668),(1205,70377267904603),(1206,1085488469965537433),(1207,977366891314610204),(1208,16712007896),(1209,1139543212245614780),(1212,2039961),(1214,1085473625820594345),(1215,9408924974860010389679),(1216,1139548159443738805),(1219,12752068743),(1222,90713736257556),(1223,1044962122311188646),(1224,941309501624598536),(1227,1139543210634739869),(1228,8855464059666629992472),(1229,1040442028197224580),(1230,139100368904340),(1231,12752117929),(1233,17114800360),(1234,810736453880905780),(1235,139100838273117),(1236,9335137999664684245168),(1238,17114800281),(1239,16711999689),(1240,139104999612573),(1241,631421964108021909092408885384),(1242,9335137996364538290345),(1244,454896551270359060),(1247,1148557009711120606),(1248,900803498021822473),(1249,1044962122311188649),(1252,2150183033198643116711202311913476),(1254,9335097462319832735940),(1255,9335097462319832735908),(1258,1126026915603955899),(1259,1062977070778040389),(1260,1062977070778040412),(1261,139100368904339),(1265,139100368904325),(1268,1026930679088717888),(1269,1613916),(1270,1148557009912316094),(1271,6778749001),(1272,98966515687445),(1274,9335079442971306139816),(1275,8191210155471317229725),(1276,1026930678283411508),(1277,5132046386041928847735396098187420),(1278,140199679279263),(1279,12617949348),(1280,9076816013242425368754),(1285,4169419059958408093734),(1286,1080949679992283157),(1287,103366241173637),(1288,99517749108884),(1289,29140413874201),(1290,9335097462319832473764),(1291,576530577600528435),(1293,1126004373065261210),(1294,1148557009711120574),(1295,1040437078246555688),(1296,8191075032088595030158),(1297,113260906021007),(1298,9150670550130689835160),(1301,136905708339401),(1302,16712007911),(1303,136904768807128),(1305,4169292949822187552793),(1306,4722875449008145948743),(1307,139100369068205),(1308,16712081639),(1309,1144019871287582878),(1310,1121523316177813670),(1312,4563640345),(1314,12617949317),(1315,6778593300),(1317,8892393620047616409767),(1318,900799093062967305),(1319,106115557138606),(1323,71335183677961894102401192),(1324,1026930679088676884),(1325,864795044452089920),(1326,135253286338695),(1327,1144046262788087982),(1329,136905708331209),(1330,1139516820744962201),(1332,1139529466739499168),(1333,1026930678283272212),(1334,1026919675986346004),(1335,139654889455711),(1336,118757994471557),(1338,138001327235220),(1339,139100838862916),(1341,1108012514678292655),(1343,75564874335441879278280861),(1344,9150490359409638965264),(1345,9076843046387409870919),(1346,1035937876733272169),(1347,1139548160853319868),(1348,9150584980634231570577),(1349,62870636653088118829883528),(1351,1139516820744831124),(1352,124807187701924),(1353,77077581330140232613699719),(1355,1076466426565746848),(1356,1067474072463057056),(1357,1085498367650898096),(1358,1085498367449571504),(1362,1080989263015518249),(1363,135255433822343),(1364,8275540069327244496209106602311742),(1366,1031423832416747653),(1367,135255970693295),(1368,140204712542383),(1371,15503704245),(1373,122057536045215),(1374,12752134319),(1378,17114341557),(1383,8412616116501197168692),(1384,74357276694911356073320595),(1386,8855337958878606925848),(1390,136905708331237),(1391,12953444512),(1392,12953370783),(1395,1144046255405473857),(1397,1080973869852729385),(1400,1144052859924390009),(1401,172883549119441165116764218018408616673308),(1402,16711663797),(1403,2040040),(1405,4722659245985703919645),(1406,4563836957),(1408,4686017966014822866973),(1409,9408924974860010840240),(1412,1144039663100477509),(1414,99517144965253),(1415,8855464075059792781364),(1416,9372026978707803414633),(1417,9371972920119112179817),(1418,8412616104406569263134),(1419,1080989268317249641),(1420,1144052852475240513),(1421,1135039062794510441),(1422,1080990362527146085),(1426,564567155770944677131247132820),(1427,8892362078356879474841),(1428,1148557009710989502),(1429,9335079442970970595496),(1432,1117018059497611305),(1434,138550612328478),(1435,106115690905630),(1437,139102986404027),(1439,140204712763580),(1440,981897982156210240),(1441,454907547728814105),(1442,1144034165945630846),(1443,62871559003799854209179781),(1444,1810452),(1448,869298093987987615),(1449,576530579479470127),(1450,118760477499525),(1451,576530577600421935),(1454,12617949332),(1458,9334921795541388165266),(1459,22542136057861),(1460,106115557138460),(1461,139101174407316),(1462,9408924972660920287408),(1464,139101174407332),(1465,468429892825489444),(1466,9335043399330678931616),(1469,74962293223237856001622136),(1471,9335043399330074755220),(1473,572023679438299195),(1475,172883549261457649749014576386694810533954),(1478,328785314934104084),(1479,1026940575633997924),(1480,3837377657284981891077),(1485,1148557009375445173),(1486,16510263462),(1487,1148557009375109293),(1488,9335137994715271078064),(1489,1837530228068040750),(1492,9076883579334148505775),(1493,106115489988783),(1494,106115489988767),(1498,9335183041156771053688),(1499,626472622171531067616874700920),(1500,1139543212245352635),(1501,1026924081281597608),(1502,9076883578782177681577),(1506,1080983771162443888),(1507,71637415128356456089854150),(1510,1108012513872961695),(1511,140204444549336),(1514,15503605929),(1516,359359448576938017874865097664651769987076),(1517,1107989973884592297),(1518,1886434948814516603542531513442310),(1519,972891332455694495),(1520,534850852172197961263905538088),(1521,7969898762884168753285),(1522,7121258456354156347432),(1524,1139548160853319900),(1526,5132043907440770968580061383622800),(1532,8855464068462723014696),(1535,247610980104290664207699984388),(1539,549707644132965457774102315142),(1541,1062977070912282788),(1542,136905708413157),(1543,972888031773327513),(1545,1121523316177813639),(1547,16711999717),(1548,262471701406026817888745365508),(1551,1085497268139270320),(1559,1144046262788145329),(1561,999920078052401305),(1562,238707824627228694),(1563,122060555944017),(1564,8818543570815791923359),(1567,74357719601440902302261449),(1568,9408884439714182586569),(1569,98410317651988),(1570,1031427680908943508),(1571,1148555360108077278),(1575,972888031169290375),(1576,8191327260058758414495),(1577,35737685082141),(1578,747667915411505246),(1580,110512261300377),(1581,9335137974921444171929),(1583,1148557008569901229),(1588,761195758468890769),(1590,16712007833),(1591,106113610014769),(1592,999920078052122781),(1593,1031427681311695017),(1595,1031430430090764457),(1597,1139529466739392672),(1599,999920077515251865),(1600,8892393620597372231855),(1601,184665178586120209),(1602,127006345150630),(1603,1148557009375502556),(1606,9408924974860010840272),(1607,127005539819679),(1608,55530236583961),(1610,1044962122512498852),(1611,8117540284314816872607),(1613,57179504140296),(1614,9371950412021949014169),(1615,9335097462319832506541),(1618,9408911461862038323398),(1623,8560329674634894049415),(1627,8892375597402300121224),(1628,887308094182588581),(1629,584377824689863841435209760933),(1630,71335183677961894706446504),(1631,1044962118485704840),(1634,127008962560169),(1635,981897982155882520),(1638,1080990362527146057),(1639,138551418470430),(1643,6308487193),(1647,8523079705),(1648,1031423832416788613),(1649,16712122569),(1650,2040009),(1651,1107991623152033961),(1652,4722659250933036425233),(1653,869299194304913561),(1654,8560149533948669903012),(1655,11745435807),(1656,8892123361184792559752),(1657,1148557009174192318),(1658,1148557009375518910),(1659,75564874335441879278198931),(1660,8560329680133324923046),(1661,130305551278212),(1662,1148555359436914878),(1663,761196308224704647),(1666,1139543212446818480),(1670,74960817064825511073480744),(1671,1139516820744937641),(1673,626470203840285489743847989396),(1674,139105000062996),(1675,1139532214645030940),(1676,136905775120448),(1677,11693429349793072770091231431369634905168231317508),(1678,1148557008368713906),(1679,1139543211641315501),(1683,76473413554707504536199316),(1684,1044928033289609351),(1685,9371702663459204046949),(1686,98966516703367),(1692,1139548160517439645),(1693,1085489569745600669),(1695,1148538865151713440),(1697,314468810017930061361778638892),(1700,9335178533160036696237),(1701,35736208482312),(1702,1044931881915850887),(1703,136904835407972),(1704,1035920832221872144),(1705,9150292209824074612856),(1707,1108016365720871081),(1711,16712130686),(1712,9335137999664684048585),(1713,262470492037476332790507159556),(1716,571989053166296435671879008280),(1717,139104060407987),(1718,8781690621112601616550),(1720,8523472969),(1722,17594266624020),(1723,35736208482324),(1726,2150158270770895451292580360273924),(1732,130857387729065),(1733,113263121064073),(1735,1613844),(1738,262470492037476336092599304198),(1739,6174449689),(1740,14905541226988472623148),(1743,3837377684774584492037),(1744,16711999704),(1746,4722875446808921350192),(1747,1148555359906750654),(1750,15089747436954733191188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31640b2cbd511c9 0x14dc183830b0336 0x21c022807118a6 0x1434097802d0006) (w 0x141c06480010a1e 0x2bc07380170a12 0x1161dc814e802f 0xbec038c3f91756)) (q (w 0x9d2043cd0f071a 0x2b841138927050a 0x20cc287812510de 0x22fc00188910002) (w 0x10746b140af802e 0x39e56f82848193 0x2bc0f38349124d 0x5c0018891117e))) (q (q (w 0x224427e88a8815f 0x2c220e5c0170006 0x64e21784430326 0x118448d84af0cad) (w 0x23fc08f83cf083a 0x331411685e90682 0x1b4183890b0d52 0x1264209819311e2)) (q (w 0x72c07f8d970a12 0x48c437850d085e 0x20cc2878125024e 0x237c00188910002) (w 0x2f52036c0af002e 0x5c15641cb861e 0x5bc3f241f78006 0x33fc0a080811216)))) (q (q (q (w 0x3bc081885303ba 0x22a403680031122 0x270a130c01703ee 0x17a413acbd50d32) (w 0x204c16f8afa853f 0x7944908ae710a6 0x3b421a81ad03ba 0x10bc03680031122)) (q (w 0x2bc0fb88a90a1a 0x64c00b88f10002 0x224428682610a12 0x60018001002e) (w 0x79c28a8be317c1 0x5e0018879000a 0x1407781e717c9 0x79c027406d8006))) (q (q (w 0x13e2a5855510aa 0x285c42a80e300b5 0xe8c1e088390dee 0x97c55b892d1116) (w 0x2214283887d061e 0x143c286804703ce 0x5c440806d009e 0xc002887b10f2)) (q (w 0x267441e40178002 0x1b61168c84809f 0x62c057c15b047d 0x12ac17c80a081c7) (w 0x5cc071818707ee 0x102453740a1815e 0x2142057c54b0142 0x82410780af151e))))) (q (q (q (q (w 0x2da40df8c45066a 0x20c422e8a8e815f 0x2be07780af01f2 0x207445e80f9009d) (w 0x20c2027c0ef015e 0xc3c40540af85e6 0x38e19a89650412 0x56e5278227199d)) (q (w 0x53a0c3c0e3071a 0x5cc5708367044e 0x3940e5805110c6 0x7841878d0f16ca) (w 0x36520c9c93f071a 0x119409b851100ae 0x105c20e847f036e 0x20442848da502fe))) (q (q (w 0x2d4428382c305f2 0x21b447e891f15e2 0x1b6c179825f11b6 0x42a8854d0aaa) (w 0xbcc0ad80a7015e 0x1b6c02781870326 0x5c00085550d56 0x15e67782b6809f)) (q (w 0x72c45940af96ba 0x13e00b804f026f 0x3bc292808f0329 0x764120833082b7) (w 0x224c4538857032b 0x42aa8017009e 0x64c1798b34809f 0x209a0c9c017030e)))) (q (q (q (w 0x64c66b81f78396 0x53a0c9c04f002e 0x89c072823f86ce 0x1444c383370fba) (w 0x27fc50782090196 0x267a120c0af061e 0x902130c2b70196 0x335c42c424180ae)) (q (w 0x64c40e88bd0482 0x215a0c9c04f002e 0x206c453819519ae 0x5c02781931126) (w 0x13741f68504809f 0x247c17c88511022 0x1bcc0b881d10142 0x21c417988ef14de))) (q (q (w 0xcd46228209041e 0x1544097802d0db6 0x292050c00103ce 0x61a052c16d0e22) (w 0x5c6000855501de 0xe3443883510a11 0x2860b881e70142 0x9620b8c2f30a9d)) (q (w 0x84463b85f5077a 0x42c0898170830f 0x13c00b81e70142 0x28600085550006) (w 0x29608080f30149 0x2162079c1350a11 0x22f40008555015e 0x9b422180f2815f)))))) (q (q (q (q (q (w 0x21640e980af01de 0x155402780170142 0xbb40b940a18002 0x9ec6758401015f) (w 0x26944498857114e 0x5c00085550142 0xefc02240a1809e 0x3ce0f3804e808b)) (q (w 0x4d652783bf133d 0xc82071c01701c6 0x1f7c03b81490a2a 0xbcc284850d085e) (w 0x38c077810b0226 0x284027801701e6 0x229a050c017026e 0x13c4d288930692))) (q (q (w 0xad200bc0a1002e 0xadc442804f8d52 0xc447830f065e 0x38e28a8c4e8143) (w 0x221410a80cb156d 0x38c44084171106 0xadc4ff40f383a6 0x74c2a58abb01e6)) (q (w 0x1f0c447855510aa 0x3bc08581130a12 0xc00080050142 0x74c2a383e28143) (w 0x4de20c8d7c81e7 0x1b6c16286a91109 0xedc55b414987ae 0x220420b88851106)))) (q (q (q (w 0x36520b8c1d301c6 0x1b9c0cd81938972 0x5c442a83ad0252 0x14d429b8499111e) (w 0x141c28488390f86 0x44408581130fc2 0x11c0a4830f01de 0x14050850f0a1a)) (q (w 0x5c37c800310fa 0x10740d040a18002 0x1c42088c0030a06 0x7fa078c0f101fa) (w 0x105c1f241118222 0x5c61cc8a768293 0x20c45ae8a1104c1 0x267442341d1861e))) (q (q (w 0x83e0e581ff9212 0x2674422424181f2 0x9040e8426191fa 0x3e44ce883484f7) (w 0x9ee13d881710da 0x11fa150c0010aaa 0x142428384990222 0x144420385510a9a)) (q (w 0x74440b41118002 0xa8615080a083a3 0xa8428481490221 0x5c288840703a2) (w 0x52600085550142 0x684150c1b910cd 0x4dc24c847f0ace 0x7fe07c81fe8343))))) (q (q (q (q (w 0x141c28484050341 0x744091812703fe 0x5c00181490396 0x15442a685550142) (w 0x6e46d641498002 0x126423f856703ee 0x10142a8854d0a0e 0x52400080ef0a12)) (q (w 0x1f420a4c0a1002e 0x23a425a41a187c6 0x159c24a8107018e 0x4bc0168003054e) (w 0x144401e844e83a3 0x51c42f41ff8866 0x2d7415b899f079e 0x7fc060c0c10547))) (q (q (w 0x1b6c28181d102da 0x42a8854d0aaa 0x524097802d0142 0x2aec15b8b5c82db) (w 0x216c379886103a6 0x152c156c443082e 0x14140a480a10aaa 0x1b6c060800102da)) (q (w 0x52409780010aaa 0x32c19b416d8142 0x142415680c08597 0x15542a586db02da) (w 0x2840a4812f0002 0x242415b80a68183 0x824065416d91e6 0xab615b898713fe)))) (q (q (q (w 0xb5667781cb02d9 0x8ac15b82b1049d 0x8440538077130e 0xb54436886110ba) (w 0x95203bc1130216 0x1da127c22f0bba 0x1de0778509082e 0x1f4216ac1d301a1)) (q (w 0xf3c15642d783c6 0xab616a82d7130e 0xab615681cb10c5 0x304085811300ee) (w 0x52405080010aaa 0x5260a388e28183 0xa9c421896f181d 0x18fc32e859685af))) (q (q (w 0x1a1c55482ab0f4e 0x1f2c23a852112d6 0x14140e884530ede 0x1cc439a87390e1e) (w 0x1064080801b0042 0x2e0c0508963025a 0x3742868047080e 0x437c8d710a1e)) (q (w 0x6e00b80c1025e 0x2bca096c49508a5 0x294282872900ce 0x24d41d686b9026e) (w 0x143402384070036 0x1be46b8850f01ba 0x5c060812f0002 0x20442d87cc8037))))))) (q (q (q (q (q (q (w 0x19e0e9814119fe 0x36c033885b10c1 0x2bca033c12f12c6 0x7461d6812900b6) (w 0x105c023840700ce 0x141c28484990832 0x304287850d0036 0x6e0508001002e)) (q (w 0x11c20381d100ed 0x142424c850f0a1a 0x6c00080ef0a0e 0x6e05080170182) (w 0xb5c1538171018d 0xc4b180230202 0x4bc2868047080e 0x522033c50f01ba))) (q (q (w 0x8c6cf407790b6 0x1dc2d2847f0e22 0x1a0435c86e70972 0x2840338935075a) (w 0x6c2868047080e 0x1be4060850f01ba 0x21b2033c001002e 0x2aa2063c2a305aa)) (q (w 0x31c1d681290e22 0x101c37c8077083a 0x142424c850d008e 0x30428780670a0e) (w 0x6c0508001002e 0x1ae40c986e680cf 0x101c1568935075a 0x1be4287850d008e)))) (q (q (q (w 0x141c28484990002 0x19c077810b0226 0x5c06080a10036 0x1424077820e8037) (w 0x142428280dd11ee 0x1434203850f008e 0x1312033c0011ae2 0x66c2328485091e)) (q (w 0x19c0918419082e 0x101c5c180a103ee 0x304287850d008e 0x19e00d8001002e) (w 0x1de28480ef04f5 0x72c03b8cdf104d 0x1de000801b0142 0x3bc023824108ad))) (q (q (w 0x40666f81f6818f 0x8c06341138002 0x284287850d0226 0x31e06080770036) (w 0x267a089c2111929 0x2424431816d076e 0x14d420e81cb11e6 0x52637c830f0fc2)) (q (w 0x14ec1ba8bd91055 0x1e7c3df8717116e 0x1c4438280a912c6 0x143402384070df2) (w 0x5b40a480a082db 0x19c06385070932 0x400b80c10a1e 0x28408080770006))))) (q (q (q (q (w 0x7da033c0010036 0x143c05080670246 0x21e200dc0c10036 0x146c2ba4067889a) (w 0x29441d81cd00ce 0x2254355844303fe 0x15442a6854b0006 0x3bc00d855510ae)) (q (w 0x428285350a12 0x1de51288a280cf 0x2d1c06c8291043d 0x22c27b8d5704a6) (w 0x1fec354822d0bd2 0xb0c16f8639113a 0x125403b817f0cc2 0x3e40e68567093a))) (q (q (w 0x226423e881b0a4a 0x1414077853500ce 0x5c37c86ab0a12 0x152c0018879112a) (w 0x155442b85510a9a 0x112a033c01b0002 0x155442b81d301de 0x6c00188790002)) (q (w 0x29661b84508143 0x2043f680db0336 0x22540a08cff00aa 0x3060e98c591132) (w 0x1aa46628a5f1aad 0x40601e80a4818f 0x144400d8895026e 0xb2c30c82488293)))) (q (q (q (w 0x36416182ef0cc6 0x2e1c19f84d90ff6 0xcc23188a302f2 0x3843f68081005e) (w 0xe9c288814901b6 0x159c0b380c11a5a 0x2842838535114e 0x27e420a84170f42)) (q (w 0x1be40e98c591132 0xc43c8895002e 0x215c2a8854d0a96 0x104c00d80010aaa) (w 0x1194288402f80ce 0x10544fc847f074e 0x28644a84430832 0x4f40de835f0ff5))) (q (q (w 0x22746ca85e90082 0x206c20988950836 0x226a060c42f1132 0x10bc28580c106fe) (w 0x15342a8881b0142 0x5c00d800310f2 0x362444e40c18002 0x126c44d817d0c72)) (q (w 0x1444269841b0926 0x151c0e680770182 0x225435580230a4a 0x15342a5800310f2) (w 0x19c000855510ae 0x6c453802f1036 0x159c15084d28047 0x8c28381110932)))))) (q (q (q (q (q (w 0x19c017881b0142 0x400b854d0aa2 0x6c0018879112a 0xe8c340894e8047) (w 0x226c01083370b2a 0x22741d38729045a 0x6c43c889500b6 0x374282850d008e)) (q (w 0x5c011850f0a12 0x86001812f0002 0x21e401081471131 0x6c28480ef0006) (w 0x18e42be85be8043 0x306435c896b0d0e 0x227424a86a9045a 0x1434217889508a6))) (q (q (w 0x156c2af819c805f 0x544017846080cf 0x4cc07884850f7e 0x8440d80fd01f2) (w 0x2254284850501ba 0x2e0c00d800310f2 0x8c287850d008e 0x5e00080170df2)) (q (w 0x2272010c3a713f1 0x1434010842f053e 0x5c00d800310f2 0x125408340178046) (w 0x40c00482a70037 0x5c0ff850901de 0x4bc000854d0aaa 0x8e0f3836e8043)))) (q (q (q (w 0xbe436885910d2 0x242203bc0bb11f9 0x1e2050c8b3032a 0xc6c284852518e2) (w 0x42aa854b002e 0x110c355851b0a6a 0x1e40e682a88177 0x1e618d80ff0a4a)) (q (w 0x2ea060c6f70a12 0x178c4e140218042 0x2f5457086991172 0x2ee21780a1045a) (w 0x682010c0210a09 0x12d442f81410102 0x40c1538cff10e2 0x65413640d981de))) (q (q (w 0x5c06c850881b7 0x8429a85550a96 0xa9c0a040dd8002 0x1412070c0ef0206) (w 0x15f42d240dd81ba 0x17a46c485b70a4e 0x18e441386a9045a 0x127424a80790cc2)) (q (w 0x3fc08188230ace 0xc6c35587b10a12 0x15342aa854b002e 0x3f629a80010aa2) (w 0x41e41881951039 0x5c35580c101f9 0x8400085550a96 0x86282853501ba))))) (q (q (q (q (w 0x22060c4e90aed 0x33c44081ff0036 0x20e41f1818902ba 0x141407781030a6a) (w 0x1442a81d30a12 0x5c00180210076 0x42a685550a96 0x32c4fb814e8037)) (q (w 0x114433184e08043 0xfa401e81bb0dbe 0x9e4140851102f6 0x4dc0cd81570506) (w 0xcac1858309040a 0xc37c837318a6 0x1ebc2818555002e 0x1d4c3bb873d0eea))) (q (q (w 0x15442a6849908fe 0x105c20c84050002 0x34b40658c0681bb 0x13ec22880550282) (w 0x37c2bb84d909d2 0x22e207ec1d31576 0x1dc07e891f032a 0x28207ec1d30176)) (q (w 0x282088c42f198a 0x28632d86db018e 0x4ce4f481950de5 0x4cc050854b01f9) (w 0x105c2b3816701ba 0x14d420980170636 0x42a8854d0932 0x2aec62c801b080a)))) (q (q (q (w 0x592050c54b03a6 0x36c00b8c53060e 0x316405082d50ace 0x10142a8849903a6) (w 0x286000854d0036 0x159c06e80c310b1 0x10142a684990aa2 0x36e000855510da)) (q (w 0x36646a18b5307d1 0x944e480fd80fe 0x314c19586830612 0x21a442c86f706e6) (w 0x217c4af81531866 0x1e84050856701b6 0x5c29a85030932 0x15442a685550a96))) (q (q (w 0x6c20284130002 0x56406581a68143 0x151c37987df01be 0x33fc62c841318fe) (w 0x3cc3f340db83a6 0x74c67f80db123e 0x118c12582ca81b7 0x2144422884d01be)) (q (w 0x36e040841301b6 0x137440280c71aa1 0x114426c80db0cb6 0x384634819b00aa) (w 0x141c07780f50206 0x101400b80010db6 0x105c0e98abb025e 0x6c05085550a96)))))))) (q (q (q (q (q (q (q (w 0x36206dc0010a9a 0xb542838103053a 0x5c0e98c5901b6 0x28400085550a96) (w 0x25c02a80a481b3 0x3d408180e10336 0x217c20280170a0e 0x3bc08182a710e2)) (q (w 0x5c05080d90a0e 0x42a685550a96 0x3f418640978036 0xcac3418309004a) (w 0x1be406e837318a6 0x1e343d08503002e 0x15342a884990ee6 0x3ea050c4050002))) (q (q (w 0x119400e80250efe 0x5c001806f07ca 0x153424c847f0a06 0x7620280010aa2) (w 0x28400e8107102d 0x15342aa84990ace 0x6c20280010aa2 0xf44c8401d812e)) (q (w 0x66c28d85110ae6 0xf620286ab0886 0x2f5414f8a5f1ad9 0x208c413822d1576) (w 0x153436d8009007a 0x196c0e680f50036 0xc6c292854700f2 0x365c40b85071062)))) (q (q (q (w 0x42aa8097003a 0x2635580170a96 0x198431c8d89104d 0x106c249849b0a4e) (w 0x14942a380790012 0x1aac08386f90a0e 0x205c00d854b0636 0x365c41880010aaa)) (q (w 0x2604b8017003a 0xf3c06581fb06d9 0x7634886990682 0x16dc52f83cf1871) (w 0x12642b3403d9386 0x2aec1e0812080df 0x159a03cc1d310f6 0x15442a684990142))) (q (q (w 0x144204bc4050002 0x220409b819b0202 0x3cc0c4815d019e 0x3d408188390a8e) (w 0x1e404b850701de 0x1442a81d3111e 0x154400d84050012 0xc2a585550a9a)) (q (w 0x8f2004c0170002 0x7e424a814108a6 0xeb408e8aa900d6 0x6e0a3812f005a) (w 0x211c45982231211 0xe8c19b8079845a 0x1254229841e812f 0x15404b8aa90143))))) (q (q (q (q (w 0x54400d80bf0282 0x1c4438b87990f6a 0x1c14380870d0e0e 0x40c082804708ae) (w 0x142428680ef01ea 0x5c00080030a1e 0x6e097802d0012 0x25e578838310a1)) (q (w 0x2040e180a58692 0x40c05f8cff0282 0x1be400b86db01de 0xb2200dc0010036) (w 0x22cc51d80510d52 0x1be436d83b11172 0xcdc05280cf8dee 0x1be436d80bf00f2))) (q (q (w 0x33c4c381c2814b 0x178c13a40cf8df2 0x30c578890901b3 0x1e943838019019e) (w 0x4a405285390a6e 0x1b6c05d8431005e 0x1be4097802d0a6a 0xbe023842f0dee)) (q (w 0x296068834904d9 0x79c45784351171 0x1422017c02f014a 0x1ac096401b8036) (w 0x1ac05040bb9552 0x5441d6811d1552 0x1c5c3cc87b5103a 0x1c3438387110446)))) (q (q (q (w 0x20c44b187050e02 0x40c0828525008e 0x142428680ff01ea 0x400187b10a1e) (w 0x6c00480170636 0x20c4111881c80d7 0x28618d80ff0a4a 0x403586f90a12)) (q (w 0xf6200dc01b002e 0x2f744b183710616 0x9c41d683ab0d72 0x11c24c840515e6) (w 0x1ae20b84191706 0x1014580837317b9 0x8b462c88e4819f 0xe8c1d68337054e))) (q (q (w 0x10140678af300d6 0x1434023812f0932 0x1e435c8c5481a3 0x216206dc40504e2) (w 0x30c2218a590222 0xc8406d805b0252 0x10142218419082e 0x376023842f0a06)) (q (w 0x79c457829f1165 0x10bc06880dd014a 0x5c000850f0a1a 0x2132068c01b0012) (w 0x143a06ec36f0446 0x1bdc37c842f005e 0x17bc3118174805f 0x22e452c80e197d2)))))) (q (q (q (q (q (w 0x3ce37b86f90762 0x143204bc0dd012d 0x2400080d1005e 0x11945d1896a805f) (w 0x2bcc03582710756 0x105c20c8499080a 0x14dc03280ce81a3 0x105c20c80470932)) (q (w 0xcac141866881fb 0x4fc05483db07ba 0x2bcc03580d10246 0x11146b8844701fa) (w 0x140c20280010832 0x143c28680470932 0xcaa035c0170012 0xa409f802507b6))) (q (q (w 0x10143018123106e 0x2a602384990a06 0x11c62980cf142e 0x1ef40a8841e81a3) (w 0x2f741b88d990f3a 0x2bcc1d680a901fb 0x5c000806b01a2 0x14340238499080a)) (q (w 0x2962054c0090a1e 0x4a422e40d183d6 0x14dc02d83491832 0x35c419080d101b6) (w 0x10142218419082e 0x11c21784990a06 0xacc6b0405b8a1a 0x2d04068c1fb1a0a)))) (q (q (q (w 0x28942ad855f092e 0x4942d385fb10b2 0x207445c883d115e 0x169c1c140db917a) (w 0x20c4428891f024a 0x6fc09288148203 0x36c08080dd0446 0x28d423040dd8d56)) (q (w 0x3314458841d1a36 0x440e81231166 0x11c2178405002e 0x1daa083c50f0a1a) (w 0x53c31e86bb04ee 0xefc37386e51552 0x41c19b83a30772 0x14d400080dd00f2))) (q (q (w 0x143c24c8503080a 0x6dc3fe40798a1a 0x222402a808b027e 0x207445c88af012a) (w 0x256286842f0826 0x10bc41680d9104d 0x21b449f800681bb 0x1544444007923e)) (q (w 0x21a40d685fb027e 0x1c0ca834910be 0x104c04a80dd024a 0x209a04ac50d085e) (w 0x1e1c11683b3024a 0x1aec1d18761066e 0x1b843738b5704fa 0x12c425c8a350cce))))) (q (q (q (q (w 0x1e429b80951b2a 0x143402380a900b6 0x101400480010a1e 0xbc00d84990a06) (w 0x20c4111881480b7 0x4040df834880f3 0x1e603c850f024a 0x20c441680e11049)) (q (w 0x143c032850c8153 0x3cc03c85370152 0x14d42218419082e 0x1be424c85030826) (w 0x942032c0010dee 0x36a03cc02b043e 0x140c29a86ab012a 0x36e4cd829e8153))) (q (q (w 0x17ec11d88270056 0x2a4416882305f6 0x1be437b80650a1e 0x6c017800100b6) (w 0x25441a40dd8012 0x4940038223032a 0x19428780a901ba 0xbc02d86f90dee)) (q (w 0x6c28180090002 0x23ac62d88428037 0x53a017c8af11de 0x31bc373405b8526) (w 0x19625884b90cce 0x25645c80d91165 0x2aa434181990a51 0x10546b88715026e)))) (q (q (q (w 0x11c0f680f50a0a 0x8f2054c5070a1a 0x7740528141023a 0x1c1c38680a91086) (w 0x51c28680470132 0xb400480010a1e 0x40c07a80ef1b2e 0x5c00d8507020a)) (q (w 0x345c07088b8814b 0x105c03b80970762 0x1bdc05f8871005e 0x3bc08180a50df2) (w 0x1b6c28285070826 0xbe00b801b0002 0x1de383870d0239 0x22c29385f508d5))) (q (q (w 0x2aa43f9841b09ee 0xc6c05083ad023a 0x208c2178413005a 0x264383870d0152) (w 0x1414286804703da 0x143c28380f5020a 0x365c01680090002 0xb601780170036)) (q (w 0xb437c80a10a0d 0x5c00d8001005e 0x47438b80ba8037 0x1c1c3868705075a) (w 0x3d408281ed0132 0x5c000806b0a12 0x1434023887d0076 0x24001801b0a1e))))))) (q (q (q (q (q (q (w 0x2b7c1428bec805b 0x79c44783b506de 0x6c002802d10f6 0x7ba016c5350006) (w 0x3d4082809900ee 0x21f42848afd01de 0x2bcc1d680fc805f 0x40178499019e)) (q (w 0x1443e803b002e 0x24287850d008e 0xbe00d8003005a 0x25b444580651b29) (w 0x142441c84990a6e 0x29c43e180ef0212 0x21ec0f380e3028a 0xb44408515005e))) (q (q (w 0x1443e80010a6a 0x6c287850d008e 0x2202016c0090006 0x20e405481dd0c0e) (w 0x141c07781030132 0xec00b8001005a 0x1434023800510fa 0x24001801b0a1e)) (q (w 0x223c011888a8013 0x2437c86f710f6 0x4001801b000a 0x1604784088003) (w 0x1b2004c2e907f9 0x183c37189010746 0x21c48640178c16 0x1be437b88b5122a)))) (q (q (q (w 0x4443830f002e 0x6e000889f0006 0xcf4016c22d1201 0x1a9c0018887005f) (w 0x227c187801b1232 0x5c0d1401b8002 0x183c343802d060e 0x400188870c1a)) (q (w 0xb60d78864802f 0xcc412282e30449 0x19645a81db0077 0x24540ee82cd0381) (w 0xc44386f91232 0x3fc41480ef002e 0x400d81031092 0x40c414884900ca))) (q (q (w 0x6c001888701fe 0x11e4017401b8002 0x183c37c89190d4e 0x5c00188870c1a) (w 0x6bc414402f8002 0x6540f3884910ca 0x2454486836f0446 0x243c01640658dee)) (q (w 0x7c4248915033e 0xbc45a80651232 0xc44380170036 0x32c5ed40018002) (w 0x2bdc2f3889c8007 0x6e4bc8524802f 0xc3c49286a704e5 0xbe209846a805b))))) (q (q (q (q (w 0x241a01cc4ad0071 0x1ae00080658396 0x35b419b82bd14bd 0x1de116829f17aa) (w 0x89c19c83d1124d 0xb4351832f0436 0xb61878001133a 0x22f2043cb6b1245)) (q (w 0xc3c197899d0716 0x284440582c48117 0x25e351808f861e 0x293a01dc1e10075) (w 0x86c10140a199ce 0x602052c3cf0196 0xcb2049c5390126 0x179c57b40a98412))) (q (q (w 0x103c2088a008177 0x294086811507aa 0xad419e822b011e 0xf5c18786db15ea) (w 0x1d32052c06b0d46 0x86c3f289ff0412 0x45415a833d0456 0xc3c052802d021a)) (q (w 0x2422016c06b0d46 0x1edc34e40a5856e 0x45c104858301d2 0xadc52289ff014e) (w 0xad404789791212 0x1a8c18786db0396 0xe7a047c02d00d6 0x29205fc32f056e)))) (q (q (q (w 0x29635182b50396 0x7040a78ad10fc9 0x27fc05382090b06 0x8ac05f80a5148a) (w 0x72c57a82b5067a 0x1ac351802d011e 0x241a016c30f07ae 0xcb41048045190a)) (q (w 0x21c08688d90456 0x41c58929061e 0x23e104804480d7 0x1ae000806b1175) (w 0x8ac4ff808f0fb9 0x2bd415a833d0436 0x1a8c045810d022a 0x1ae016830f00d6))) (q (q (w 0x2362045c045133d 0x53c115836701ca 0x114344899f066e 0x283c4ff82091016) (w 0x445d8087026a 0xc3c0504087861e 0x3a4500814e811f 0x29c3ee82090b06)) (q (w 0x2fc52d8a4513fe 0x8ac15a8af50396 0xc3c04386a3067a 0x23c101880a8143) (w 0x1ac04386a30142 0x95a016c30f005a 0x17cc57b406b9b16 0x2ec016889c810f)))))) (q (q (q (q (q (w 0xb6000802d114a 0x16da047c20d1429 0x14fc46e40a18c8e 0x15d469d84e9014b) (w 0x157c5db40bf8af2 0x157c46e40cf8d86 0x26c40678a2481bb 0x33e0e689230732)) (q (w 0x302071c41b0acd 0x193433d40c18abe 0x3ce15b86cf05ca 0x3f631185ef0b39) (w 0x53a080c631029d 0x12942144107942a 0x4762f48cae8223 0x158a090c1e705e5))) (q (q (w 0x10b426581298906 0x54c21a84f50ae2 0x4b42a1842c825b 0x2a44083412d82a6) (w 0x96415782b718e6 0x84404685f504aa 0x4ce2fc86b4820f 0x167209ac0bb1211)) (q (w 0x15c209bc59f19f6 0x120c251857b193a 0x4f634d86d10902 0x167c2ce803519f5) (w 0x47603d811c806b 0xcd41888209029d 0x151400a4141865e 0x193425041458a7e)))) (q (q (q (w 0x18a4201814f11ba 0x1b5436c86c50d86 0x5262fd84f5136a 0x2372067c547019d) (w 0x151c638415182ba 0x4ce28b813282af 0x2ec0b2c979104d 0x49402b886a82db)) (q (w 0x3ce27480f282e3 0x248c1cc85470291 0x5e62ee80348293 0x2372052c5450149) (w 0x2a4401a417b8aba 0x150c0ce417d988a 0xac46c41818a7a 0x2f5417883171a9a))) (q (q (w 0x1aa0c4c22d0596 0xc5449884cd0806 0x1ae1168bd501b2 0x3b206cc0011245) (w 0x77442640ed83ba 0x64e07784cf04ba 0x17d410984250b45 0x84c21280390333)) (q (w 0x66e345859e8073 0x6762f385fd11c9 0x23620cfca5d0819 0xb7c1f841a1862e) (w 0x247440781a3837a 0x156c46e84f109e6 0x146c2bd857503e6 0xd020ddc12f0886))))) (q (q (q (q (w 0x70e11680c7079e 0x237405284f10af5 0x29605f855b0abe 0x36205fc55911b9) (w 0xec42340d9826a 0x6845ea41358176 0xaf419b41a186ca 0x8b46c480c703a3)) (q (w 0x1dc48341db920e 0x7b600086db03d7 0x14220f7c42f0a19 0x961948029004a) (w 0x141a014c5f51525 0x38e629850901c6 0xc2c284841b0191 0xb407f80c981c6))) (q (q (w 0x7de662890681c7 0x7e6284806f0a0d 0x70a0ffc70d1b31 0x1ef41f941c38d52) (w 0x1be037853b0c76 0x11943df8c530a75 0x3fc2848507083a 0x143c09380c908e6)) (q (w 0x1b82102c02d01fe 0x32431d82050d06 0x143c093802d01fe 0x1fc6cc86e48193) (w 0x3fc284841d0e1a 0x32435c81270246 0x1aa03fc02d0a1e 0x81648380c98bc6)))) (q (q (q (w 0xeea104ca4711d9 0x822107c5070a6a 0x14f446e421b98b2 0x29a42ba8bdf0457) (w 0x241a11dc8ed128a 0x7740778cff0342 0x16fa0d0c103109e 0x684016423d887a)) (q (w 0x686000882f0002 0x29a20f6c15303d9 0x32fa120c8ed128a 0x104c0f642458bd2) (w 0x249452388ed0a12 0x156c46e41ed8002 0x7b4417424997be 0x23720f6c1a10002))) (q (q (w 0x24dc2ae85590c66 0x92e0e085470792 0x441781a10435 0x34b44d9816a8437) (w 0x2340a3815306f6 0x104c20b88ed128a 0x92c10d81e50a12 0xc6c35381c104d2)) (q (w 0x684000882f005a 0x3640f686c107ae 0x68406188ba8343 0x686000882f01b2) (w 0x6a20f6c64f120d 0x74c11d421b89aa 0x1a4407e423b905e 0x834028425997d2))))))))) (q (q (q (q (q (q (q (q (w 0x97631186d104b2 0x241a136c6db03b5 0x237427486750c8a 0x188c12e853d0a86) (w 0x9b6000826d0bde 0x23742ae81ed137d 0x18c4368853d0a86 0x249436086a70382)) (q (w 0x63a0f6c00104da 0x904124426d86d2 0x74c47689450476 0x314c427423b905e) (w 0x7b447d42498a8e 0x68600080d90342 0x4e20f6c63112c1 0x203c07181bd024e))) (q (q (w 0x55c2bb851b09ee 0x235c2a585510a9a 0xb40d080ff025e 0x40e680d90a8e) (w 0x2374068899681c7 0x289428d855b0bf6 0x7342a380c1014a 0x1fe37d807e814b)) (q (w 0x249407180a5123a 0x4bc46b80d9121e 0x21aa052c0010342 0x3fc05280d19aee) (w 0x296000802d0342 0x4e409f805d08c9 0xdcc07f809308fe 0x38e2a685510372)))) (q (q (q (w 0x203c0eb8b491511 0x4bc46b854b01c6 0x1b2138c84f01fe 0x35844da86590196) (w 0x35ac28d826f0bf6 0x13c4314857b0db2 0x2894060855b11ba 0x3ea139cb49121e)) (q (w 0x24c23f846500ba 0x17607f81b906e6 0x6ac3468a230681 0xe7418a835b0a66) (w 0x24e06586c30daa 0x35ac172806d0cb1 0x17ec3148d611a0a 0x23742ad809281f7))) (q (q (w 0x26d4065890f01f6 0x172049c4f50bf6 0x14d429b8093095e 0x203c64888ed1b2e) (w 0x1fc48e827303ae 0x243c49282710272 0x4bc46b80d90636 0x6e401683d701fe)) (q (w 0x68400080a5109e 0x21ac0928c3480bb 0x4052884f00ba 0x53a02ec02d0342) (w 0xd0434c83150142 0x7da03fc6a90196 0x55c2bb851b08b6 0x24e09781cd0a8e))))) (q (q (q (q (w 0xe6c0fd86890005 0x18bc36c8d6b0da2 0x24c2af855b11ba 0x151c02e88fb0342) (w 0x3fc068800101b2 0xe000802d0342 0x1b0c27484f10855 0x2fa412c89fb01c2)) (q (w 0x1424095832a8127 0x68c0eb880e814b 0x247437d80a50376 0xf5c46b831b0126) (w 0x48c492837311f6 0x6e44878139024e 0x3645a480ff109e 0xc016805d01fe))) (q (q (w 0x21aa02ec1a10002 0x213c0dc805d1aea 0xb40d080ff0006 0x65c49240038002) (w 0x35d202ec54b0aaa 0x6541a4886b035a 0xb40d080ff01b2 0x36600080031176)) (q (w 0x1c617d862b00e1 0x3865de81fb0649 0x23ca07dc0bb104d 0x36404380bb1922) (w 0xb606c816d005a 0x364095c19d15ed 0x291c479402d805a 0x21e04380bb033b)))) (q (q (q (w 0x35da0d0c90f10c5 0x35dc33c41a381fe 0x7de2c485248377 0x117c02c853d0775) (w 0x214a02cc6c11652 0x5cc1fd42718206 0x100405783fa84e7 0x105c52040af83b2)) (q (w 0x4ac09a8af71a9e 0x4d60b680bb1166 0x5b644283f51031 0x9d64238c171089) (w 0x9e641189af104d 0x140c36c86191081 0x194c663427b8a6a 0x179428c86ac84fb))) (q (q (w 0x2b5422942818d42 0x209420b83b51382 0x9e42ec85df0bca 0x206435186af104e) (w 0xa0e4f585a084f3 0xa7e2ef85eb11e5 0x9e609a897904f1 0x9e613c89791039)) (q (w 0x2ca2150cc5f0299 0xa8e36086ed09a2 0x2caa153c9450d61 0xaa61c682fd0ada) (w 0x9a411bc2370679 0xbf45dd8b2b030a 0x6161c6830f16d6 0x5da155c3b51499)))))) (q (q (q (q (q (w 0xf040ec83fb0722 0x217c5238860855b 0x4ec07f8125055a 0x220a155c0ff0556) (w 0xaac44082ad948e 0x3fc35785e50bb2 0xf040ec81688557 0x217a164c86302d3)) (q (w 0x337c164416982d2 0x349c4f842ab8556 0x27c2165c0ef151e 0xb2c2b681e113ea) (w 0xb2e56e86b11472 0x29aa166c2a90d61 0x1abc16585d90552 0x202a154c6b10a26))) (q (q (w 0xc3c5b88185042a 0xaac09782a9113a 0x6163518279026a 0x2342155c1af10a9) (w 0x338c478428b8516 0xdda165c8ff148e 0x1ac40cbc1970ad2 0xb2e07f82cb05ab)) (q (w 0xb5e35785d91215 0x61413c82cb05aa 0xb3616688a88597 0xf0c154834b0c01) (w 0x1ac428986af059a 0xaa40cb82d68553 0x61413c81350d62 0x4d60c28d5f0596)))) (q (q (q (w 0x2d020c2c62f0da1 0x298c45941978d86 0x3fc52388af0553 0x28aa165c13504f2) (w 0x2b7445942cd8be2 0xb2e09a82cb1162 0x16cc0778a751361 0x224c13c80f9107a)) (q (w 0x296213cc1350596 0x305c45942a98552 0x346409a82790552 0x7641394135826a) (w 0x9e6322811e84e7 0x53a154c62b0299 0x170457b42cb94fe 0x191433e4135826a))) (q (q (w 0xb5e322867485ab 0x251c254852b11b9 0xa8c328828512c2 0x317c0a68b2919e6) (w 0x10a41c884a685bb 0x166c2ce80371972 0xb7e2c086230bae 0x141a176c23511b1)) (q (w 0x213c29a82f18206 0x11414683030db2 0x40f383fb0802 0x441781e701ce) (w 0x16140f382fd114a 0x4d400080d9105e 0xb7635282dc85e7 0xfec2008c9f0089))))) (q (q (q (q (w 0x11454b887285f3 0x160417c8391050a 0x79c47685db0607 0x14d41414305905e) (w 0x1141808631050e 0x39c1fd84010562 0x79c00088fb0b02 0x4483882f05e6)) (q (w 0xabc08f40e7826a 0x166c0a5859e8507 0xbce011882e8297 0xd2444683051661) (w 0x39c0f382f3123a 0xc1609a8907105e 0x190c67a82a90ced 0x4d417942a986a6))) (q (q (w 0x174c1a4888c85e7 0x20bc0f382f3123a 0xbce0738305026a 0xc1621282190b3d) (w 0x864184c4a70851 0x1b0c322842a861b 0xe4417a8a870cee 0x16742cd84211972)) (q (w 0x209441685810c46 0x170440c85cb0ba2 0x191c1428070863b 0xc8617d8c1f0942) (w 0x114192c2e307f1 0xcfe36d8335818e 0xd0e02283171909 0xe041de84491ad2)))) (q (q (q (w 0x20942c0808f067e 0x1704190882d0b86 0xc6c4138823063a 0x258218ec0e705e6) (w 0x244142852b08ee 0x2ca467982a30ca2 0x170c4128c5f029a 0x20cc35282a9105a)) (q (w 0x39c2e08827063a 0x151c41c409185e6 0x19fa0a6c2d10b96 0xba4210842b09ca) (w 0xb462ce859b0d86 0xc7644082df118d 0xa1442286471351 0xe4c2e088390b96))) (q (q (w 0xcfe2e08a9a8643 0x2421a5c1e70801 0x191c19f40238046 0x2a945fc433f85d2) (w 0xc0e0f3830286a3 0xd4404883538b82 0x8e07382f30046 0xd5641c85d11099)) (q (w 0x104c1afc98d0b3d 0xdb617d834a86cb 0xac33b8623043d 0xa14224864704a2) (w 0xbec1b683910702 0x79c198436f8636 0xdde048802306eb 0x2c5a1bdc3bd04ad))))))) (q (q (q (q (q (q (w 0x11241bd808d0606 0xdbc1bb83910702 0xbcc07385c10046 0x1a4416840238122) (w 0xb463118a871772 0xb441c082e9183d 0x136c2e889050c46 0x30c181c5c1110a)) (q (w 0xbcc073802311ca 0x34ac47f40238122 0xc7416882a90123 0x174449040c38b82) (w 0x102c0a5436f9122 0x14ac0098015001e 0x12a41508b290546 0xdbc352894712c2))) (q (q (w 0x170406183510b02 0x19dc31188fe8187 0xa1444886470b96 0xe042e082e90552) (w 0xa143288cf286ef 0xddc1a8836f0542 0xbac49040c38186 0xdde32885b685d7)) (q (w 0xe0414282e912fd 0x17444828623150e 0xdfe36085c109b6 0x206416885cb1049) (w 0x21e21c3c5c11046 0x17c1c5c89b0b96 0x166c186889880bf 0x160431182d10b3a)))) (q (q (q (w 0x39c2e0838700be 0x20b202fc02305e6 0x21e21c3c8190ba2 0xd421c7c8a30ba2) (w 0x39c02f838706a6 0x191c33b405f85e6 0xa141a9c62305d2 0xe041c6838b071e)) (q (w 0xbcc07385c100be 0x2694200405f8046 0x26021c3c2fb1036 0x53c66386c50a7a) (w 0x12844da86450c8e 0xbec41184f51a0a 0x39c2e0838714ca 0xe1e02f82fb0046))) (q (q (w 0xcc640d89a50661 0x23c1de844904a1 0xe562c08c770422 0xcc41ca81211331) (w 0x8c17983870b82 0xdea198c0e700be 0x112440d8899011a 0xcc41c88381071a)) (q (w 0x8c07385c100be 0x1744168890480bf 0x2212198c5c109b6 0x22741c683310242) (w 0x39c02f882711ca 0x23fa011c02305e6 0x23c444882d10b96 0x221202fc5c10552))))) (q (q (q (q (w 0xc32090c90b06fe 0xb7c2ce859b071a 0x222c44185810c46 0x166a16fc5c1150a) (w 0x3f431182130612 0xd2c41243098b02 0xc362e082fb0612 0x2c5c2c0808f0669)) (q (w 0xc3636d85c1061a 0x170415483091625 0xcd4175882c866b 0xdb441342eb861a) (w 0x172416f82eb199a 0xbae22185d50b9e 0xe44186c04502ed 0x19dc15c81d08697))) (q (q (w 0x23cc17d82850c46 0xb7c175834b199a 0x110c2ea85cf0b92 0xbcc07385c10046) (w 0x22142e889048047 0x109410983a481cf 0xbae224837a83a3 0x174447a82d11219)) (q (w 0x221a179c5c10b96 0x441482f306ea 0x8c47381351222 0xba43238a9c85e7) (w 0x172c2e888f5121a 0x234175436d910e 0x23d41a9890c85d7 0xbac44385cb0ba2)))) (q (q (q (w 0xbcc1c88381050a 0x1704480882911ce 0x4d401189110002 0x23d41a5830885d7) (w 0x173c2e48887121a 0x170417584430baa 0x8c48889010002 0xb444414023826a)) (q (w 0x2182175c8811116 0x2762179c85f05a2 0x25cc54385350d22 0x6bc4a4434b8c46) (w 0x4fa1a9c1e1109e 0xdd603181b7836e 0xdfe28389a71041 0xd4a1c3c2b310e5))) (q (q (w 0x337c435435381fe 0xe7e1a983fb0782 0xdfa1d2c5e10551 0xe9448e8b3101fe) (w 0xe7c49282dd11f6 0x4d448388ed0046 0xd2466f8948873f 0x24921d2c023026a)) (q (w 0xe7c44683a5004e 0x15544a4439f826a 0xe9e0778b6a874b 0xc321d5cb491655) (w 0x176c1d7c58110ea 0x49443543ab8756 0x87451b850f175a 0xe9c1d5421d96e2)))))) (q (q (q (q (q (w 0xe7c452890711da 0x32121d5c239026a 0xc3c1168d0f008a 0x22941d5888d0767) (w 0xe7e09a8907073e 0x5cc1ff837505cd 0xe441a981af10d6 0xe4c42789f10702)) (q (w 0x4d41cf838d114a 0xd0c68642e78046 0x11241de837b0056 0xe04173888d0bd2) (w 0x241c476839f0722 0x8cc165402b826a 0xb42165c6a90682 0x343c02242d18bda))) (q (q (w 0xd0e27a8ba085cf 0xc5416581b71089 0xba417a80630d8a 0xf040ea83fd100a) (w 0x6de16882f303b2 0x10dc2af821b0b69 0x2dd42a1853d178a 0x21a42c081d90782)) (q (w 0xcc435481b711f2 0x6de2e885cb0b82 0x8e4472831d15d5 0x86e203850c83ab) (w 0x143c09281b703a9 0xc76000831b01fe 0x226445182d10715 0x2c921cfc5d10472)))) (q (q (q (w 0x21141d5cb7f03c2 0xed62e58239029a 0x418e83a7073d 0x4940db8168863b) (w 0x5a618e80010a1e 0xed442182d106a9 0x3fc1cf8239000a 0x409780ef01f2)) (q (w 0x2d2451240058a96 0x170409782f303b2 0x162aa80050a96 0x8e40ea83310186) (w 0x6de00085cb02d2 0x21a42c081d905f1 0x30c2aa81b711f2 0x170418d81d50662))) (q (q (w 0x42e885cb0472 0x140b441b782d2 0x9ca002c0010b96 0x23e42c085c110ea) (w 0x21a42e585d10662 0x15540db839f000a 0x1600085d102d2 0x2ee40ec81730011)) (q (w 0x2bac42f858110ea 0x142e088e5118e 0x6dc1cf81690aaa 0xa8459440058002) (w 0x17c49088f90d4a 0x5a42a580050242 0x42e885cb0472 0x211c1748320800b))))) (q (q (q (q (w 0x261c98381109a 0xc0c1b681270515 0xa6c0ea82390a1e 0x228a0b4c0010436) (w 0x17440b4889d067e 0x4820b4c00103aa 0x116c2dd40c38186 0x1aa411985770aea)) (q (w 0x16040ec8a570d9e 0xc0c19f88f910d2 0xa141c083910b82 0xe4c1c689f1035e) (w 0x5a42a580010012 0xa140ea89f10012 0xda41c08393071a 0x8e42e585d1000a))) (q (q (w 0x18a406640058002 0x5845a486d90182 0xba4362831506ce 0x21540ec83c107fa) (w 0x3fc002850f024a 0x3060388c1e8013 0x5a600082fb0b82 0x17040b4806b11c9)) (q (w 0x4c3e841698002 0x220dbc015001e 0x6bc434400982d2 0x222c1118195109a) (w 0x2600280ff0012 0x226445182fb0181 0x42e0800910f2 0x5341d54009800a)))) (q (q (q (w 0x30607780f91072 0x27d40ec82ab0299 0x220416880c104be 0x5a600280090002) (w 0xbec0eac2e707f1 0x2600481690447 0x222c0578cd710d1 0x2ffa004c0050012)) (q (w 0x126409381230032 0x104c283850f0296 0x39c07f85810a12 0x170443e88791106) (w 0xefc19240198002 0x3fc293889d018e 0x219c5ff40af825e 0x14e428341698a12))) (q (q (w 0x4940df825f82d2 0x6b409c81270246 0x64057821b0692 0x42e1865b0db6) (w 0x220c1d780e68033 0xecc47940af8b82 0x6405780a70437 0x2400085c30cb6)) (q (w 0x17c0904009800a 0x227415488a88033 0x6b46ba8b3680bf 0x17c07f834907f2) (w 0x17e17d80010b82 0x48647f82d111e1 0x6417d81d500bd 0x9c490405f8002)))))))) (q (q (q (q (q (w 0x17e02f888b03ab 0x9c47880771215 0x402f865b0186 0x2c441ca890a84e7) (w 0x2bc154c0270b82 0x17c2e1865b04e6 0x2600280090002 0x15da02fc12f02b5)) (q (w 0x215427a81d91692 0x56e2aa854b1102 0x99436c856f0cfd 0x17040ad82fb00e2) (w 0x152c02f80050002 0xc245c742658012 0x13a427a86770cb2 0x5cc1e289b50c56))) (q (q (w 0x76451283fd0a7a 0xbac17982fb1a0a 0x4060815a82e7 0x5cc2c282650446) (w 0x1400085c1025e 0x242aa86db0a96 0x222c0ca88688183 0x242aa80050182)) (q (w 0xe1c5a483008183 0x21540ec83c107fa 0x56e2e0888301ce 0x97a0b9c19510c1) (w 0x101409c81270246 0xd240d681bf0a12 0x152c002805f02b6 0x170c32d80090aaa)))) (q (q (q (w 0x5ca02fc0c10002 0x170c02f80af014e 0x1400080c10cb6 0x202fc0090aaa) (w 0x8c015805f0186 0x307c47840af826a 0x75417d802700e2 0x17c00085c10b86)) (q (w 0x2bc09a80230056 0xfe417180c680e3 0x25f40138b111216 0x9c09089208183) (w 0x242c06388fe8187 0x196c0608027077e 0x17c00080710186 0x2bc09a80230056))) (q (q (w 0x161400c835080e3 0x6417380c08033 0x33f407340198002 0x220c360865b0542) (w 0x2be2e0889105d6 0x2bc15482670241 0x1c42a580010032 0xac002800900be)) (q (w 0x2212004c1350046 0x16144408351067e 0xef411380788033 0x42e085850032) (w 0x14242c083648033 0x170443c8883110a 0xa1400c808b0002 0x27c41c0839106d2))))) (q (q (q (q (w 0x16002838d0726 0x2200cc34311e1 0x4d4011802b000a 0x262af8c50800b) (w 0xae63d822b16e9 0xa14427829b0515 0x235c48883690726 0x17c004802a80bf)) (q (w 0x110c28d850f024e 0x337c43583c106a6 0x8c09788a501fe 0x2372015c005026a) (w 0x15d429e85430012 0x4bc221851b0a96 0xf040158cdf10d6 0x141a98cdf10d6))) (q (q (w 0x260118135114a 0xd244a4805d19ad 0x8c09a8009111a 0x19dc32382848013) (w 0x227449d82fb0612 0xae2e08acf1146 0x4e4092806b0591 0x42e08349035a)) (q (w 0x31c047808a80bb 0x1746668b170b02 0x17042ea82df0db6 0x110c00085cf0b92) (w 0x172416f802b01fe 0x2400085d50b9e 0x2600284430046 0x1141fd81ad027d)))) (q (q (q (w 0x2dc4034838d042a 0xbf41d2821c8057 0xc3c1d38a0f0056 0xe3400280230472) (w 0x5f2015c1350012 0xecc483405d8422 0x4d4004802b111a 0xb7c02e821a8057)) (q (w 0x173c2ea838d0886 0xac00085c10b92 0x241a004c0050012 0x3fc52388fb05ba) (w 0x4d44928ac5114a 0x8e00480050046 0x75419a80271215 0x175400485c905be))) (w 0x400284430b9e 0x98046 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,991336),(1,1116985623434821697),(2,139101173514304),(3,9298028300793945784350),(4,139101174464576),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,136901278638132),(12,76776124683523665716822088),(13,136901278531605),(14,5132058764837858602562052557086868),(15,140200685936797),(16,8191138089630942093469),(17,139101173907520),(18,247609770957038054304014024710),(20,9408879935013365555335),(22,11342266472),(23,8560226109437932273733),(26,8560320698774136848533),(28,623994323798522638502382862469),(29,12953395357),(30,345767763420896643920314722370862332510367),(33,138553096519884),(34,12953575596),(36,126458468614348),(37,1148557009711145167),(39,15503630511),(40,139105066647721),(43,1139514621721649311),(44,77078356160946423746199576),(45,130304611565733),(48,9408924974859943256233),(50,136351589933176),(51,1004414879170551860),(54,127006345150633),(55,1427420574925851323961700087819227763784908828),(57,6778159109),(59,1144046262251233449),(62,138550545940501),(63,8892375605646690926751),(67,136900539654164),(69,106114617540777),(71,9335097462319832473769),(72,9371972902526926135401),(73,626470506108633883748926300316),(74,891818290677940288),(75,139654688317588),(76,1955489992997716795398),(80,74357830281905344559308966),(81,515044718053547161499015979150),(82,247609770957069581150673059846),(83,125906699329705),(84,846776247694762153),(85,1139548160114786332),(93,16711999657),(95,9408956492908831801464),(98,15053115179580162408514),(99,9372026980363983503529),(100,132506654933161),(101,12819202207),(102,981897982156013608),(103,626472622171364408590058324088),(104,9150296695276122087444),(108,136350784110696),(109,127007083274372),(110,9150589483137300160632),(111,1085493417432424617),(112,5132058769069541985837987443056797),(113,2576128491666514123287866871324689),(115,1080990365681393769),(118,9371707184103409303624),(120,1842008533156143110),(121,76473450416678153091457193),(125,136900540301336),(126,9335137994716478775460),(128,1139541013222080686),(131,9335083936124767641753),(136,121509458256004),(137,8560329707622390735017),(140,98966516727957),(142,1040442026183917703),(143,1071984270166769830),(148,1144036914724708510),(149,16711491656),(150,42208120912556818514483215469777199236),(152,76472970621166809058091156),(153,136905372278937),(154,16980582464),(155,8560320698774136848516),(158,628950013739516831068491284633),(160,846776247426293908),(162,121509860581523),(163,110512261243028),(164,74962293052073579082129528),(165,626467786025566774630070681732),(166,76472970801310791602348060),(167,12483674284),(168,74961001793487122862399608),(169,1085478024269602969),(170,1148557008570138844),(171,1139532766012235933),(178,16711991320),(180,2028429149014238287606497914535942),(181,9408965512754080833670),(182,136900472274968),(183,15503532179),(184,626472620252903030419339026455),(186,1130533264413204676),(187,15503704236),(188,69823915709454072105173141),(189,9408956492909637107832),(191,2596428235756663880655476403601436),(192,1139532215585505332),(194,1139548160047939789),(195,8449514115399096279176),(196,614091105826510072392300306552),(201,72542190509187029289631765),(203,9335183018066892554304),(204,1062975419631083653),(205,1112516666678870180),(206,126459138613268),(207,1107994921686679684),(208,140204712968222),(209,35737684926489),(210,4503209963429913108658319292170375),(215,17044376592404),(219,981897982156275784),(221,76471937355747918950375444),(224,17114169513),(225,76775645023141753129345183),(226,140204712624285),(227,140199007158302),(229,15503630505),(231,218256145440774),(232,1040457421494231173),(237,9372063014108804751480),(241,110512261292185),(244,2878016373705731522564),(245,9372063014106925703288),(246,1148557008569860269),(247,1630302),(248,139104999669917),(249,120960776265888),(251,9408978987265320747029),(252,3911115110478271184916),(253,139100905914525),(255,2576128482901765028581510140182532),(256,76473782548157217380049077),(257,103366241132713),(258,1117025212162187384),(259,139103052849180),(260,1117002666804551700),(263,1139548157497425940),(274,106115557081245),(283,9076834010047607799942),(285,9335169481423849062424),(286,609138438938087854518983508102),(287,75564874335436931207626906),(288,76473708599011747832594456),(289,918843738142531741),(290,1040442026183917704),(292,76473708671047347946823730),(293,9408979024648380588152),(294,3837377671030152536105),(295,8523427179288220205191),(300,9335137994716076122276),(302,1139543212245614761),(304,1026920230775717916),(305,105015844151461),(309,1026924081684324520),(310,8117288054694178029629),(311,864795044384989340),(312,1144000075715223573),(314,136899667460124),(316,8892375605649039999142),(317,626454483229301988694967001109),(318,72241841099633027699638296),(319,727940177421832557065694158854),(320,136904701452441),(321,8781695141206178537647),(322,139101174472878),(330,564565947583156974830799167623),(334,1139532215181967388),(335,136905372803172),(337,1148557009710866622),(338,1139543210366050457),(339,1121531555199123480),(342,1026913078916481044),(346,16510263471),(347,139100905971886),(354,1144049558168707220),(355,140204712632501),(357,619039842119382404892055560349),(358,136905708314825),(359,17114218668),(361,14610298723676822274079),(362,8892375605649107181744),(363,8892393620598915989711),(367,5131944864076456216780372924203048),(368,9408979020802506006697),(374,9150625483892880081016),(376,6174449693),(379,9335137996364538290321),(386,8560320698774204096645),(388,626470506219363908129392132265),(390,15503728812),(399,140202699489415),(411,1556646),(417,1139543212245459120),(418,9335178533707510620334),(419,539803519761609985081052635269),(421,1139543212447015100),(422,1148550411634647238),(423,1148557008502694056),(424,1080989266169765993),(426,8855193845888011018268),(430,9076816013242291151026),(431,70126147164355523059818516),(433,1108009767241474203),(434,70126147164285704071454740),(437,14905446628856040955950),(439,9372026945722454581353),(442,184663529318678545),(443,77078097843478997297914022),(444,8191345271156719689873),(445,8560158547195238596744),(447,76471494534826900232413204),(449,132504104468637),(451,1044962122512343215),(453,8412526037911579992116),(455,8855247895680609230900),(464,4899201031),(472,1135012667871715449),(477,1139548159443722414),(478,106115355779241),(483,76473450484245343721824413),(489,1139540462862180517),(496,9335115471767049961629),(498,3911160139874723610644),(513,132503634845865),(517,108311694327940),(518,109411205955716),(520,124804368744580),(532,112163609419908),(533,981897982156251301),(538,1085478024403820697),(542,113263121064070),(543,1121522765616701574),(544,126457663250566),(548,1040433780048076967),(556,2398355985747239239697),(561,9335137994714465509540),(562,1842008533156159492),(579,113809252466820),(581,1085488469965529241),(582,135251876954175),(595,139101979844796),(608,69826572312649),(609,72846562326915467196104877),(611,1144046262788169902),(615,1080962876816883733),(621,1035953266741813289),(627,71939277553794800009076881),(640,14631461010),(658,98966516727829),(659,1026919681288339477),(662,126455984930844),(691,32039965719552235623956508),(705,15436906723),(708,140204712509597),(727,9408961004756541432034),(729,1139514621720789020),(732,1031423831812808851),(776,22541666254855),(790,1085498367650955437),(794,594282856124500891624589729940),(795,1135039063399170220),(800,1040442026653720711),(811,1144046262788145326),(815,1139536058506838046),(841,140203706269907),(845,9335178533160573698252),(857,136904701681880),(863,140204713033900),(889,138553767559237),(897,140204578291884),(902,1823994134176776196),(911,17114325164),(923,292763115253374996),(934,17114243244),(976,14942340130748496445506),(984,548917),(987,139105066721452),(988,292763115857453076),(996,9076843046387410583687),(1006,864771401797632064),(1007,138548264091780),(1008,1130501371595841630),(1010,1143994578694602878),(1013,684627416702812184),(1069,125906229469332),(1080,905316444572688532),(1081,1071984270167023791),(1082,9335097462319832539309),(1083,9224227824150619873437),(1087,3837377668281373466665),(1099,3726535066004918345748),(1110,1085494517279432839),(1121,1134992872366907445),(1123,1026930674324283433),(1128,2150098844208105591415721020260358),(1132,1116972980930379896),(1134,1117012568181407864),(1136,1085493417767805061),(1140,139100368904345),(1159,17114833055),(1165,22016455572359345734510957788409183065602837872644),(1178,576530579479601183),(1180,1062970470419120180),(1182,76473745654669071571763400),(1186,119305065267224),(1187,140204712886460),(1195,8596867351469420511256),(1200,140204713017532),(1205,70377267904603),(1206,1085488469965537433),(1208,16712007896),(1209,1139543212245614780),(1212,2039961),(1223,1044962122311188646),(1227,1139543210634739869),(1228,8855464059666629992472),(1229,1040442028197224580),(1230,139100368904340),(1231,12752117929),(1233,17114800360),(1238,17114800281),(1239,16711999689),(1240,139104999612573),(1242,9335137996364538290345),(1244,454896551270359060),(1249,1044962122311188649),(1254,9335097462319832735940),(1255,9335097462319832735908),(1258,1126026915603955899),(1259,1062977070778040389),(1261,139100368904339),(1265,139100368904325),(1270,1148557009912316094),(1271,6778749001),(1272,98966515687445),(1277,5132046386041928847735396098187420),(1278,140199679279263),(1279,12617949348),(1285,4169419059958408093734),(1286,1080949679992283157),(1287,103366241173637),(1288,99517749108884),(1289,29140413874201),(1290,9335097462319832473764),(1291,576530577600528435),(1293,1126004373065261210),(1294,1148557009711120574),(1295,1040437078246555688),(1296,8191075032088595030158),(1302,16712007911),(1303,136904768807128),(1305,4169292949822187552793),(1307,139100369068205),(1308,16712081639),(1310,1121523316177813670),(1312,4563640345),(1314,12617949317),(1315,6778593300),(1317,8892393620047616409767),(1323,71335183677961894102401192),(1326,135253286338695),(1329,136905708331209),(1332,1139529466739499168),(1334,1026919675986346004),(1335,139654889455711),(1341,1108012514678292655),(1344,9150490359409638965264),(1345,9076843046387409870919),(1346,1035937876733272169),(1347,1139548160853319868),(1349,62870636653088118829883528),(1356,1067474072463057056),(1363,135255433822343),(1366,1031423832416747653),(1367,135255970693295),(1368,140204712542383),(1371,15503704245),(1374,12752134319),(1383,8412616116501197168692),(1395,1144046255405473857),(1403,2040040),(1408,4686017966014822866973),(1409,9408924974860010840240),(1412,1144039663100477509),(1414,99517144965253),(1415,8855464075059792781364),(1416,9372026978707803414633),(1417,9371972920119112179817),(1418,8412616104406569263134),(1419,1080989268317249641),(1420,1144052852475240513),(1421,1135039062794510441),(1422,1080990362527146085),(1427,8892362078356879474841),(1428,1148557009710989502),(1429,9335079442970970595496),(1437,139102986404027),(1439,140204712763580),(1440,981897982156210240),(1441,454907547728814105),(1442,1144034165945630846),(1444,1810452),(1450,118760477499525),(1454,12617949332),(1459,22542136057861),(1460,106115557138460),(1462,9408924972660920287408),(1465,468429892825489444),(1469,74962293223237856001622136),(1478,328785314934104084),(1479,1026940575633997924),(1480,3837377657284981891077),(1485,1148557009375445173),(1486,16510263462),(1487,1148557009375109293),(1492,9076883579334148505775),(1498,9335183041156771053688),(1500,1139543212245352635),(1501,1026924081281597608),(1502,9076883578782177681577),(1506,1080983771162443888),(1507,71637415128356456089854150),(1510,1108012513872961695),(1511,140204444549336),(1519,972891332455694495),(1524,1139548160853319900),(1541,1062977070912282788),(1542,136905708413157),(1545,1121523316177813639),(1547,16711999717),(1551,1085497268139270320),(1559,1144046262788145329),(1567,74357719601440902302261449),(1568,9408884439714182586569),(1569,98410317651988),(1571,1148555360108077278),(1577,35737685082141),(1580,110512261300377),(1590,16712007833),(1595,1031430430090764457),(1600,8892393620597372231855),(1601,184665178586120209),(1602,127006345150630),(1603,1148557009375502556),(1606,9408924974860010840272),(1607,127005539819679),(1608,55530236583961),(1611,8117540284314816872607),(1613,57179504140296),(1618,9408911461862038323398),(1627,8892375597402300121224),(1629,584377824689863841435209760933),(1630,71335183677961894706446504),(1631,1044962118485704840),(1634,127008962560169),(1635,981897982155882520),(1638,1080990362527146057),(1647,8523079705),(1648,1031423832416788613),(1649,16712122569),(1650,2040009),(1652,4722659250933036425233),(1654,8560149533948669903012),(1656,8892123361184792559752),(1659,75564874335441879278198931),(1660,8560329680133324923046),(1663,761196308224704647),(1666,1139543212446818480),(1673,626470203840285489743847989396),(1674,139105000062996),(1678,1148557008368713906),(1679,1139543211641315501),(1684,1044928033289609351),(1686,98966516703367),(1692,1139548160517439645),(1695,1148538865151713440),(1700,9335178533160036696237),(1701,35736208482312),(1705,9150292209824074612856),(1712,9335137999664684048585),(1723,35736208482324),(1732,130857387729065),(1733,113263121064073),(1735,1613844),(1740,14905541226988472623148),(1744,16711999704),(1747,1148555359906750654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1652298 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x241c8808b0509 0x173c2ea85c905be 0x8c00080050886 0x1b0c3228b40800b) (w 0xa1c2538a870cee 0x167452b859b051e 0x22e445986230b02 0x8e42e585d11162)) (q (w 0x18a40cb40098b82 0x10dc13c40238daa 0x14f42a18b40804f 0xac01186d88057) (w 0x17044598a1f004e 0x4d445d80010012 0xd02011c005115e 0x10e420682bd062e))) (q (q (w 0x362406381d10d52 0x22c44598a1f198a 0x22bc01188b90b86 0x22ec000800910f6) (w 0x8e36d8005026a 0x22e445883091165 0x8c22185cf0b92 0x4004887b0b82)) (q (w 0x8e00281351176 0x100c1ac83571909 0x20740468a1f04ae 0x8c004887b0b82) (w 0x22cc2e188b9115e 0x1409a88bb0002 0x17e2c6832a80bb 0x1ae092807f10b1)))) (q (q (q (w 0xd6c31485331681 0x1a4434b814f0da2 0x10bc2a589c3177a 0x26d403585110a1e) (w 0x1aa401384f50056 0x22e4459805d143e 0x2443d85c10b86 0x8c09a88bb0002)) (q (w 0x252011c005115e 0x188c0cc88b31336 0x21ec01188b10cb6 0x4d445d80010012) (w 0x22ca011c005115e 0x2443d802300ee 0x1b6c09a88bb0002 0x27ea011c005115e))) (q (q (w 0x10a424f84a5078e 0x160407e859b0426 0x22e445888b30c46 0x170422185cf0b92) (w 0x182013c00910f6 0xae32186bf0c56 0x22fc004887b1166 0x22ec00080270046)) (q (w 0xdda02ec005026a 0x186352814f0892 0x13fc5a084211399 0x310403083190d3a) (w 0x16040e887dd011e 0x22c445980290d4a 0x1b0402e88b90b86 0x9c4578023117e))))) (q (q (q (q (w 0x42e0800910f6 0x2609a80051176 0xcf2011c4e505a9 0x22cc50f830f0d52) (w 0x22ec00080090b96 0x19d2013c005026a 0x53c5a0864709ca 0x188c5438bb90d86)) (q (w 0x19dc22a82828053 0xa415b86470cea 0x160443a859b0842 0x17042ea88af1166) (w 0x160445940298c46 0xa443d82110b3a 0x170401388b10c46 0x4d400288bb0002))) (q (q (w 0x194c2db40278012 0x1b145a0814f0892 0x2072014c6890d86 0x141202ec87b020e) (w 0x44c20986d50a6a 0x8444e78a150052 0x29042d940298b02 0x44c209805d0052)) (q (w 0x21ec45888af1166 0x22e42e885c30b9e 0x42e08009004e 0x1609a80051176) (w 0x2584321862b0d7d 0x5ea004c2811066 0x190c36a852b1ac2 0x2449286c1188e)))) (q (q (q (w 0x10bc5e3867e8013 0xdcc1f3850d0586 0x213c2aa81b1075a 0x8ec27a82a510d6) (w 0x26bc452882f128a 0x5da004c009000a 0xa631580278196 0x19d42a1853d16f5)) (q (w 0x21ac27a80290db2 0x26bc45280ff1aee 0x19145a24029800a 0x32c165405d8c86) (w 0x26014800880d7 0x2ea436c862b029d 0x1b54014c6910d8a 0x226407f8b4900e3))) (q (q (w 0x23b43508a2f128a 0x178447640098012 0x26bc47d40778bbe 0x2603b800880f3) (w 0x22e0fe80ff0655 0x1afc31582890ced 0x22467840958c86 0xb64011880f017a)) (q (w 0xeb40d883e70586 0x22b4435884f04de 0x1dc1eb823b054a 0x254492882f06d2) (w 0x144d788a50116 0x2403c836900ee 0x7ec119807e8013 0x2451688ec80f3)))))) (q (q (q (q (q (w 0x191461f400980ee 0x22e157867680ef 0x239204ac877029d 0x144c47840af8bee) (w 0x1ab428988e4817b 0x2be00480af0d46 0x241a045c2b90115 0x2a1a004c009015e)) (q (w 0x188c344868b197a 0x24057cc0d0bd6 0x295c143859c8183 0xe741ab833a8187) (w 0x2fa454385470512 0x30c34586910d32 0x23b42f686230686 0x24060800507ae))) (q (q (w 0x17dc28989708013 0x26004888d1102 0x18ac0a78ba9104d 0x7c436c86910d8a) (w 0x1a8c4bc85250a8e 0x3042ef81648183 0x53a060ca4701fe 0x41e34886c51752)) (q (w 0x8c421f411391e6 0x19cc2b882c10bbe 0x193405c84d70226 0x53c06584e90abe) (w 0x1b143158629171e 0x2d2436a86d90d86 0x20942938d7710c2 0x1a8c00280c112f2)))) (q (q (q (w 0xda42e6824c8183 0x1e61cd80788227 0x23ca090c1b9027d 0x48414f884500f2) (w 0x149c6bb806910c2 0x3040898979104a 0x28bc48540c1800a 0x3040044135979e)) (q (w 0x151c01481f08183 0x1a8c2ef8a6d13e2 0xa644e89791036 0x1e40adcd4b10ad) (w 0x142ef8a6d13e2 0xa444e89791036 0x3044bc881b00d2 0x2062014c0af0012))) (q (q (w 0x1e643c89791922 0xa403c80af1105 0xda443f40298012 0x1aa42a3807100f3) (w 0x132c11985be815f 0x1b142bb88dd029e 0x19c433586910d86 0x265c36c86d50c56)) (q (w 0x2bc08986a90a8e 0x213c0ee84170b9a 0x291c07f882f0206 0x175c48340af920e) (w 0x151c178884e8183 0x2bc47d89730a6a 0x5ce3dc88d08227 0x2fa434880c114ad))))) (q (q (q (q (w 0x23ec31185470736 0x22944468113015e 0x302a060c0090052 0x5f6483817b8bae) (w 0x23ec31186cd1a29 0x5f20cac113015e 0x2fa4362839d051e 0x188c00283d7032a)) (q (w 0x40c08980af11f6 0x223406088a5109e 0x20ca004c0090052 0x1afa014c8f10502) (w 0x35dc41240af8ca2 0x44e2e3837e8183 0x44e08983691371 0x238a0bec9791045))) (q (q (w 0x1a8453188eb0226 0x7cc3618048832b 0x209c0ee813d14d2 0x44e0898904832f) (w 0x2f7c534855b171d 0x20920abc1cd02ae 0x21846bb819992f2 0x44c471851302ae)) (q (w 0x44e0028009032a 0x298c47188971085 0x25e441941578d42 0x1444b8846832b) (w 0x14089815711e6 0x1b4454c869a8227 0x208c36081dd02af 0x151c3508a630052)))) (q (q (q (w 0x774534869a837f 0x239448588270d82 0x251400481bf0a8e 0x5f20dfc11301fe) (w 0x75607f86a114c6 0x7542a3819711c9 0x251400481bf0db6 0x211a0cbc11301fe)) (q (w 0x65c29288430502 0x15c2089c1130206 0x22120cbc4e30abe 0x44c0dfc881135e) (w 0x5741a3811a8227 0xa3414c818d01ca 0x1f82072c1c90c66 0x6f409f415d8d2a))) (q (q (w 0x5fc283406380c6 0x7263178d1482ff 0xb32080c6c50201 0x140dd81d58d46) (w 0x4d62f881348377 0x23c45e785d911c9 0x44c0dd8945026a 0x18c40658094826b)) (q (w 0x152436840958dae 0xa448541bb8c5e 0x15d42ac81b68053 0xa740ee81bb03e6) (w 0x1ab42f889571086 0x251401486c10d3e 0x40c07f81130b0a 0x1a4452b4029826a))))))) (q (q (q (q (q (q (w 0x2d9c0ff41358da2 0x76637d82db07de 0xc9a0ffc1270a1d 0x6e40fc421b8616) (w 0x2e40d4421d87e2 0x6dc0a780cb0abe 0x1b0c362862f0c62 0xa740e681f10db2)) (q (w 0x141b483731086 0x23042c280a48447 0x217c0ff82230436 0x7e210dc0051aee) (w 0x87446088e706e6 0x1bec10d85510a9a 0x239c46088eb05b6 0x25c210dc00503aa))) (q (q (w 0x5f64a2817d0be2 0x2408980290436 0xa40ea88808053 0x3fc0be40298226) (w 0x2272014c1130052 0xa60148899135e 0x243c089cd7710d1 0x23e43598517105a)) (q (w 0x55a0bec005148e 0x145c2a381dd0d66 0x5f408184cf109a 0x21ca0abc9210d82) (w 0x18c45a2814f0ca6 0x1b6436186c50c5e 0x5f62a381fb0daa 0x295c31c86190cc9)))) (q (q (q (w 0x16042ec826910e6 0x86e034812083ab 0x204c06bc1df01ad 0xafc26c84dd1b16) (w 0xe1c0ea8a3d0ca6 0x214c0be823310e6 0x176428b88330436 0x110c52388ff0d66)) (q (w 0x5f600282db0ba6 0x344c47f8b0900f1 0x145c2a381dd0d66 0x3fc081883310a6) (w 0x174c221817d01de 0x9a4057407982ae 0x30432f41578b12 0x306523800512f2))) (q (q (w 0x16042d786510b11 0x6cc09f417d8bb2 0x77e41a881500d2 0x15642b28185198d) (w 0x243c0ef821b00b2 0x16bc327817d0a2e 0x30435985d90b02 0x16636080050d42)) (q (w 0xe6c4bc80af03ed 0x6e00d86c103e2 0x1b6202cc07900b2 0x1e60fd86d50202) (w 0x682057c0591215 0x25e400288271aee 0x35241ab839c8183 0x209a080c6c1128e))))) (q (q (q (q (w 0x3040bec97901fe 0x71a02cc059015e 0x22440b680050346 0x3fc0b6405980b2) (w 0x3061218a3c815f 0x4d406582330c5e 0x17646bb826910d2 0x1447c882d00f2)) (q (w 0xa5c013416d8a8e 0x6862a386d10daa 0x20140d483a319d1 0x157c2bb84eb0992) (w 0x53c31986d88347 0x68c5c78bcd03f6 0x68434a86c30d8a 0x21840e685470d42))) (q (q (w 0x1bec52388251aee 0x8cc06041a1800a 0x1b546a481fb0196 0x2f32060c5470376) (w 0x10a40a541a38d42 0x18bc21e800b038f 0x21cc09a8a3d0ca6 0x160403c82690466)) (q (w 0x5b40d081df8bb2 0x151c52380590886 0x6e41f8416d92f2 0xb6c37d81990343) (w 0x66642288f906e6 0x7de426821b1059 0x104c2cf81f5048d 0x16042ec80690a12)))) (q (q (q (w 0x87600282db0ba6 0x16dc2da82350879 0x340e342238cae 0x275411184890a02) (w 0x18c4317826f073a 0x71e2c086d10daa 0x8ae31883d31429 0x53c317827d10e5)) (q (w 0x1b0c362822b026a 0x7dc5a4821d038e 0x1acc2ec85810a2e 0xf5c350816d0332) (w 0x291c02c86db0886 0x15340fc4135800a 0xda40b9416d8aa2 0x240446480050156))) (q (q (w 0xd041108a328157 0x218c06580ab0d2a 0x35dc16d816703fe 0x1a8c14d8269000a) (w 0x153464d81f88157 0x1a403c80ab0aa2 0x174c480854702ce 0x25e40ce8905104e)) (q (w 0x209c1b981a08157 0xa3c2d04173908e 0xb6c37d81728333 0x2ac4bc800503ee) (w 0x9ea055c059026a 0x174c4f7887f06d2 0x77c2678527082e 0x2ac22185250a8e)))))) (q (q (q (q (q (w 0x2ae055817d12f2 0x1e40d186950181 0x21542a38a471106 0x1405588191aee) (w 0x1b140d1814e826b 0x1a840e3822b0d2a 0x220c5a485810bb2 0x35dc42a81351922)) (q (w 0x1b6c22183d71032 0x25e400280590156 0x2ac05780ab110a 0x2ae2e98b7280b3) (w 0x10f2057c58514d9 0x18bc4f68a3d063e 0x28cc49c83bb0442 0x206c32786510302))) (q (q (w 0x17642c085170b5e 0x2274057889b0d66 0x1445182db0886 0x16445486c110f2) (w 0x227209ac0090052 0x16445481350036 0x206a00dc0290012 0x151c03c413592f2)) (q (w 0x486090883a82e7 0x3040b986950345 0x1a46bb88570242 0x226c35985171036) (w 0x16443c8005015e 0xabc00e85be815f 0x34c06a8d8b185e 0x19c2af80b3013a)))) (q (q (q (w 0x136426e85770ff6 0x73468981fb1686 0x3bc45186db0886 0x56c4f885470b0a) (w 0x1a8409a800500d2 0x1fec6c580d680cf 0x137451e8653057e 0x8cc439838709b2)) (q (w 0x145c292817303aa 0x19c44d85d90d66 0xb6c2e98443015e 0x16443c80051146) (w 0xa402c801b113a 0x1944439401b8012 0xb4a02cc0790053 0x12033c3a9039e))) (q (q (w 0x34fc05f40699aee 0x25140ee85750482 0x23b42a38069105e 0x1a6492890f10d6) (w 0x13b423885a908d1 0xa8c50e855911ba 0x213a03cc6a51652 0x140fe80690e6e)) (q (w 0x2ca402c810080d3 0x310446e85590a7a 0x23ec2c085db0392 0x22341eb86a500d2) (w 0x1b0447680050012 0x241c00d88a5124a 0xfc03340598036 0xfbc505824706e2))))) (q (q (q (q (w 0x171c0fe82db07e2 0x7cc12080be807f 0x25140ee85470aea 0x3fc081882f109e) (w 0x6c452892500b2 0x63c0728d3880b3 0x9c0ae839b0136 0xb6c0b3854702fe)) (q (w 0x75c2e380050df6 0x19c44b884e80cf 0x23b44178063101e 0x164446891111ae) (w 0x144528009123a 0x29ec1f040638036 0x8ea033c6a90196 0x6c0318069825e))) (q (q (w 0xfe37d803e80c7 0x14c14a80b10251 0x50c6a98439046a 0x203c27b83790112) (w 0x1b6c488803f036a 0x151c0ee886b0b0a 0x25141958373109e 0x18c4358d77105e)) (q (w 0x16448e88ed03fa 0x24452888d000a 0x1a54557403f8036 0x151c0b986d510e6) (w 0x56408d40538d52 0xa440c7818d00c7 0x14a044ca15042e 0x23b401f88fb0bb6)))) (q (q (q (w 0x141b9884f06d2 0x195a029c01b114a 0x16ec11984c7192e 0x222057c6a90b6a) (w 0x213c2a380270736 0x20bc1f881ad0372 0x16448e86fb05b6 0x1604004888d000a)) (q (w 0x23b401f88fb0bb6 0x167a029c0530036 0x20c21281430066 0x542ad85728107) (w 0x52c46c842108aa 0x2bc21c84370106 0x20e0e985db0b02 0x14e00d806900a5))) (q (q (w 0x90436a81f31769 0x20bc0ee8547128a 0x16046c7814a80d3 0x9b419540898bb6) (w 0x43c2cf81f50062 0x151c0ee8089084a 0xc62ed8581114a 0xc4427837307d1)) (q (w 0x21ac6bb83ad105e 0xb6c01f88fb00a6 0x16448e86fb11da 0x24452888d000a) (w 0xc600d89070036 0x213c07f836900d1 0x6c45280310206 0x50c02a8246807f)))))))) (q (q (q (q (q (q (q (w 0xeb41f4405381de 0x20ba044c86b00d3 0x20bc0ee80ff00a6 0x171c081884f01fe) (w 0x222029c2db03fa 0xfc02988fb0106 0x1b6c476888d05b6 0x2448e80590df6)) (q (w 0x20bc2a38945000a 0xc4081884f01fe 0x6c483801b114a 0xdcc0e2884e8063) (w 0x249400288a506d2 0xa8c05f403f8036 0x9bc31783bb0dde 0x14e36089470da2))) (q (q (w 0x1a742ae864f0d25 0x14f42a1830711ba 0x16040ab80530492 0x291c47d83d70d4a) (w 0x1b040188005114a 0x6c483801b124a 0x16fc31c866280b3 0x18bc1e782330486)) (q (w 0x1bec69c80950c32 0x1aa42c08547000a 0x22664781728107 0xda404180af8d2a) (w 0x247416d85d300b2 0x23ec1b9884f0012 0x14452888d148e 0x1402058c01b0062)))) (q (q (q (w 0x24d2059c0eb0a62 0x24440fc80bf8d72 0x1437d84c111ae 0x35635b89348183) (w 0xdcc05880c110d5 0x2474002803100b2 0x241c00d88a50012 0x310c64740b18036)) (q (w 0x21ac057808303f6 0x174c16d83e9075a 0x291c47d891d0df6 0xc402c80b1109e) (w 0x24452888d000a 0x2cc0d340838036 0xc1c46e869d0abe 0x14124853d0a86))) (q (q (w 0x275405983668183 0xc1c62940d7862a 0x18c406b814f191e 0x3962c080050dae) (w 0x157c2ad818511b9 0x160434e80b3034e 0x662075c1d30d52 0x14241ce84130c62)) (q (w 0x30407280eb062a 0x291c47d858107ae 0x74c1d181670d52 0x20bc1f483ad10d6) (w 0x1bec16d80830342 0xc402c80b1123a 0x24452888d000a 0x14e43d040c18036))))) (q (q (q (q (w 0x9dc6cc85070a6e 0x1a543628c8f029e 0xfa41d6886b0182 0x20c26088d71222) (w 0x16437d80b105b6 0xc44468009123a 0x6c483801b000a 0x8d421d85ba80b3)) (q (w 0x19c111809f11b2 0x34e43488695191e 0x19e0ac86a90a8e 0x27bc05580bf0acd) (w 0x23ec31a806710d6 0x110c46b89110c0a 0x63c26086db0646 0x3fc41781dd0316))) (q (q (w 0x247437d854706d2 0x213c0778005111a 0x2bc0f840678206 0xdac1d0870c8107) (w 0x1b5c318814f0536 0x2cc1b1800506d2 0x1604041886b01aa 0x235c48886a900ce)) (q (w 0x7740c580f5020a 0x151c1b480ff105e 0x3bc002891d0df6 0xfc4838103109e) (w 0x229402c80090062 0x55c427403f8036 0x249445280590206 0x19e00d89070036)))) (q (q (q (w 0x22342e9824d11f5 0xb6c034409f923a 0x20c04f40698df6 0x157c0dd88dc8107) (w 0x1a54081884f0ab6 0x14034886b191e 0x2dc15f823c8157 0x2ac0d440af8172)) (q (w 0x8cc00e809f015e 0x20c1cd81fb0196 0x151c07784430d52 0x20bc081884f03ba) (w 0x2474034886b01fe 0x2401f8005111a 0x229402c80670062 0xc3c67040098036))) (q (q (w 0xfe3548ba88063 0xe0a033c5e100ed 0x3fc04c406983c2 0xe6042803880ef) (w 0x24f2003c3d7000d 0x1a2c00e40838bd6 0x2662f180e0803b 0x6ba04fc5150259)) (q (w 0x7ec04a40ab81f2 0xd3c55387e4812b 0x276c4f1830f0d42 0x1f9452e8c12815f) (w 0x276c05785d91346 0x2be18786a113c6 0x2c61a789af11e1 0x176435989a30179)))))) (q (q (q (q (q (w 0x86c0ca40b18162 0x305c057834f10a6 0x268c2ec834e815f 0x1405880af1122) (w 0x32c19d40af8036 0xc3c35189ff042a 0xb1c0f6871e8163 0xc3c351833b069e)) (q (w 0x2be057801b1216 0x20e606868b0105 0x6dc40180b51441 0xa742b68375022e) (w 0x15942a3853d0a86 0xadc522832f1656 0x1ac42f2885f191e 0x4bc18786a315ee))) (q (q (w 0xa9c0028d77182e 0x239205ac6a30036 0x151c59540b799c6 0x4411b40bd8732) (w 0xcbc5dd811704d2 0x4618786a3148a 0x1b6205bc6a3016d 0xe642a389ff0b32)) (q (w 0x2d605a80b6817f 0x2de2ad853d0ae1 0xada05ac0b5037d 0x2f400886a3056a) (w 0x4bc2218a390106 0x291c10d88448023 0x2bdc00285d9017a 0x2c41b481a08107)))) (q (q (q (w 0x1bec2c2886304ea 0x180405f890505b6 0x35dc2218af70106 0x2092008c011000a) (w 0x4457b85d9148e 0x46008816512f2 0x4451685d90559 0x2bc05a8011110a)) (q (w 0x23c0a740118036 0x20e04a86910d8a 0x44043812b0021 0x21e29e8b448023) (w 0x26d46bb807f10d5 0x8b400185c109ea 0x444178911000a 0x2540088906812b))) (q (q (w 0x1aa401e409580b2 0x214031403d845a 0xa4c14c8253031a 0x7469c806b051a) (w 0x8b401e86910d32 0x1b9a00ec1cd0a8e 0x1a6431c83410746 0x143421789c3023e)) (q (w 0x323a031c22d0d52 0x7401e81fb0d32 0x2a2c129401d839a 0x1a641a080cb05de) (w 0x203c27b81d7007a 0x7442780e31502 0x170411c88a511ae 0x244441780050006))))) (q (q (q (q (w 0x152c11686a9124a 0x244400185c100c6 0x25448e86fb00b2 0x144928d7710d6) (w 0x34200ec011105e 0x20bc002801d121e 0x1a541a0401d8022 0x156c06e403d8d12)) (q (w 0x69c05c815080c7 0x34e431780630352 0x20c11383cf007a 0xdcc4278547039a) (w 0x74483403d86d2 0x310c1a0401d8022 0x160404780cb007a 0xc2e086a9045a))) (q (q (w 0x4447d8911000a 0x1644528a47120e 0x344008801d11da 0x76008882f000a) (w 0x171448381891239 0x23c013403d8b82 0xf447d89070b02 0x170400e81e311da)) (q (w 0x244400280590006 0x7bc21a403d8022 0x291c47681eb00d7 0x24942aa8059003a) (w 0x20e008803d10d6 0x742aa806b0409 0xf4435892500b2 0x20c47d81db0022)))) (q (q (q (w 0x70201ec01100b2 0x814041c4f5136a 0xdc03c40958b82 0x95c143871f043e) (w 0x1614483822d197e 0x5ac23740378b82 0x834029856f197e 0x7041258c591a5a)) (q (w 0x145401b88fb028e 0x1a9c36085c1011a 0x160404781c0806f 0x171448388fb00a7) (w 0x25448e803711da 0xc01e80378b82 0x444888059003a 0x53a001c00507ae))) (q (q (w 0xadc08380cb01ae 0x16043548c8f10ea 0x5d436b401d861e 0xbfa01ec5350826) (w 0x10dc011862d09ce 0x14f42b288dd0c8a 0x323c15b80710a86 0x8e27a830f0d52)) (q (w 0x80422085b1020d 0x119c46e804d1ac2 0x104c68f8197196e 0x4428385090a6a) (w 0x13627a80b70006 0x21ac1eb8023120d 0xc41780051aee 0x178448340238022))))))) (q (q (q (q (q (q (w 0x8e008802300b3 0x21ac01180590099 0x4441780051aee 0xd1467b81168047) (w 0x1edc4cf8b5d141e 0x20bc1878171009b 0x164065886a80b3 0x5244da850f024a)) (q (w 0x13d400180230bf6 0x213a011c011105e 0x6cc0dc886b019e 0x320c4074059905e) (w 0x223429a857703ae 0x152c41784f50a0e 0x164011855510d6 0x440018925000a))) (q (q (w 0x32c02b804c80b3 0x33c02c85fb136a 0x2494011855510d6 0x13d40018011061e) (w 0xda422c880e8047 0x14d44b68b2b03ca 0x223400180050a0e 0xeb40d8806b0022)) (q (w 0x8ec427886b0aaa 0x1614011812f11d2 0xc0088925000a 0x1a4443a40238886) (w 0xadc5dc8a87029e 0x188c2f686750566 0x13d401188fb0686 0x2232011c0030022)))) (q (q (q (w 0x42c176404d971a 0xadc162833d141e 0xc3c483804f0d52 0x44011820880af) (w 0x241c2eb801c80b3 0xc0028d7710d6 0x44417805911f6 0xcb410a87b6803b)) (q (w 0x2af2038c30f150e 0x13a4326867b04c6 0x14f421488dd0b42 0x1edc3458be90a86) (w 0xadc1c28397056a 0x188c00e803100e2 0xc011805911f6 0x96c13f401d8022))) (q (q (w 0xb6c37d81d907e2 0x8e386875d0b8e 0xb6c5c881390246 0x6aa018c1ff0b8e) (w 0x2740c180cb00c6 0x1d405680d30136 0x43427b811511b2 0x6f4427880f0262)) (q (w 0x244401881ad0372 0x7448e800311ae 0x35dc435888d0b0a 0x444178925000a) (w 0x48c09380228063 0x4e42e382db1722 0x236403a81a48047 0x4c408684f7022a))))) (q (q (q (q (w 0x6e40de884f101e 0xc42a58023035a 0x24444468d7710d6 0x2494001800511ae) (w 0x44417801d123a 0x4400180650b0a 0x35a00ec0110412 0xadc065814f0d8a)) (q (w 0xc3c2c08c8f10ea 0x35dc43589070bb6 0x23ec4178003000a 0x216a011c011003a) (w 0x1604026821102f2 0x20bc00188ed120e 0x44011801d11f6 0xc3c04489068047))) (q (q (w 0x6e442781b310d6 0x7447d80050046 0x76008882f0006 0x7400283d700ad) (w 0xada00ec0110006 0x13c425386750c8e 0x5ec2cd82190852 0x8e31185d70b02)) (q (w 0xcb44b0826b00b5 0xc3c2c28ab1058e 0x1d32018c01d0006 0x23ec163832d042a) (w 0xc18780110062 0xadc1014031803a 0x8b419c83d10e3e 0xc418786a7120e)))) (q (q (q (w 0xe0088003003a 0x27a008ca830dcd 0x11aa00ec15316aa 0xe14135403180aa) (w 0x35c53d814e809b 0x15e38f86a70b02 0x16042ec864f0b5d 0xc077809680b3)) (q (w 0x3e441c405b8036 0x3e442340639032 0x542804065904e 0x2cfc188853d0d3a) (w 0x194415b814f128e 0x176402c85af10ea 0x16634f86c10b02 0x16429680f9104d))) (q (q (w 0x16c4d6834f0db6 0x22a200dc0030036 0x40c423405984e2 0x40c422405b913a) (w 0x2448340719136 0x13c48340098036 0x3bc187832f056e 0x2400d804f8006)) (q (w 0x2407f80168013 0x6e00480fb0006 0x40c01682070279 0x5c2e085f30d12) (w 0x145c63686b1135a 0x2400d80030266 0x20b44ce8a0c802f 0x26c4032401b81de)))))) (q (q (q (q (q (w 0xc63686af0d12 0x5e00480170176 0x5c2e089010059 0x81200bc0090176) (w 0x40c42781dd10e2 0x3fc41780ef0012 0x10f2016c0170006 0x33146c480c70ca6)) (q (w 0x171447d803719fe 0xb4476891d120e 0x40c42781dd10e2 0x3641eb80ff105e) (w 0xc07780091222 0x13c00b88a5000a 0x231c4404003802e 0x21542e588608013))) (q (q (w 0xb626d8884802f 0x1704284803d0a0d 0x15a01bc0030002 0xdbc3608029056e) (w 0x39c2c08875061e 0xd02014c5c106a2 0x8cc323867d0562 0xf635480010b82)) (q (w 0x20942a385cb00c5 0x14d40a6850701f2 0x21a42e88854809f 0x17242ea888280af) (w 0x14d4245886080c7 0x1c442285071602 0xe2c0318009054a 0x1c600180050002)))) (q (q (q (w 0x40c1b9805f0a11 0x22442ea801880bf 0xc00085c10186 0x2d1200cc6230b02) (w 0x1d634486c300ce 0x13d415b864b0ce9 0x1e631186c1150e 0x2f142ac853d02a9)) (q (w 0xdcc1b285088113 0x25600085c10206 0x15645c785cb0199 0x311c3528d610096) (w 0xb42e086c10c86 0xc00080630012 0x6f417b88048097 0x12644308169004e))) (q (q (w 0x14242838cdf0246 0x23d4412861107ca 0xb42e085cb0a4e 0x1ec4031800909ea) (w 0x402580910716 0x8204bc003000a 0xf42a5862b039a 0xc1c28686d91072)) (q (w 0xca448d836906e6 0x10742c6841b0656 0x142428380170826 0x206444180ff19be) (w 0xb42e0804f012e 0x1ec4031800909ea 0x402580910716 0x20e200bc003000a))))) (q (q (q (q (w 0xa9403885cb00be 0x18c004838b002e 0x40258091000a 0x28dc33f40178006) (w 0xc3c01e814f0c56 0xb42e08017009a 0x4031800909ea 0x2c0c00c40098006)) (q (w 0xc00085c10186 0x5e00485810c46 0x22c5f486890141 0xd2c28282b70a6a) (w 0x188c2c0859b0826 0x150c32480488033 0x13d464386750a7a 0x188c2e08a851216))) (q (q (w 0x1b4429e805c8043 0x13d403c80750cea 0x5c2cd80230842 0x42e080210b02) (w 0x5e00486230006 0x862c08cbb02f5 0x1a2c34c83a30675 0xd0c16180c307d2)) (q (w 0x188c2e08021150a 0xd0a010c3690df2 0xadc54284f51902 0x5c1a580210032) (w 0x142e080090c46 0x5da004c0030002 0x42e08873057a 0x17040b9822b002f)))) (q (q (q (w 0x160404a83550a8e 0x141a8838f01ce 0x6600180090002 0xeb42aa80110a19) (w 0x400480288023 0x35a010c0190006 0x53c02b86c50796 0x1aa400b8011056e)) (q (w 0x39c2c0801910ea 0x42e0800906a2 0xc00280210df2 0x100c26180608013) (w 0x3fc15288328033 0x1fa010c8a900b2 0x2427a89b5045a 0x8e00180010b82))) (q (q (w 0xa60358d771065 0x21a00ec5150039 0x27c2b884370846 0x20cc28a843502a6) (w 0x21bc014854b1aee 0x2c4c27a80210046 0xc00280090002 0x2392010c0090056)) (q (w 0x42e085c90106 0x242c47980090006 0x119406240218042 0x107448d85110a1a) (w 0x142428384130932 0x42e485c101fe 0x8c06440298f62 0x219401440238012))))))))) (q (q (q (q (q (q (q (w 0x10bc04c402b99be 0x20542868547005b 0x2440b8b010aaa 0xac00e8003000a) (w 0x1b6c0048003000a 0xb4286402b8d52 0x2c042aa829d1086 0x14004802b162a)) (q (w 0x1aa400180010b92 0x7466f881a8057 0x40158acf10ae 0x8436d80090006) (w 0x74064402b8046 0xac4308cdf104a 0x8436d80090046 0xa40f188268047))) (q (q (w 0x242e4890111ca 0x8c44e80050042 0x8c47980030002 0xa400e88268057) (w 0x42e4890111ca 0xc00286db0012 0x8c44e802b11e6 0x151c1e3401d8042)) (q (w 0x13d416b40218c46 0x14f42a184290856 0x166c10980210126 0x42e0858102f6) (w 0x24001800507ae 0x118a010c01d0c46 0xda4209832b03ea 0x188c00480370a12)))) (q (q (q (w 0x16c2a3825c8047 0x8400e80090046 0x12200ec021113a 0xb8435f84d10a5e) (w 0x242c68e8b9f1736 0x240e5830f0b06 0x72c00e4021803a 0x2cec0a740238012)) (q (w 0x26c40514029856e 0xcdc02884fb0576 0x4fc0d681bd100e 0xb94682825700aa) (w 0x347c2e08029044e 0x192015c5070a6a 0x209c01580ef133a 0x2400e80010046))) (q (q (w 0x2392011c003000a 0x27a015c8f30b92 0x2c340e5802b03c6 0x401086db0046) (w 0x8600e80090006 0x4c00a800f0821 0x150c3488a8701e6 0x84412c80fd0a7a)) (q (w 0x76004801d0042 0x6e00d85c304c1 0x44a010cb1d11e5 0x197a011c0010b86) (w 0x2c4448780231aee 0x1400e80011332 0x153450b40238006 0xf6c016c06f0057))))) (q (q (q (q (w 0x5a4012837106e6 0xf940938123014a 0x2c5c22188f511f2 0x141c24c84050002) (w 0x14ea01bc6f90a12 0xd043df83a30056 0x7a2015c30708ca 0x143c28880410aa2)) (q (w 0xc2c1b9802b0276 0x163420e8a130656 0x110c01186f9006e 0x8411686a9162e) (w 0x141c24c84050012 0x7400089990a12 0x2c3a011c003000a 0x8400480230396))) (q (q (w 0x8e0018001003a 0x2c3c07c80ef0035 0x74011899901fe 0x51a00dc0030002) (w 0x95c143821f0066 0x2c5c04685c1197e 0x6c00e8021045a 0x72c00480030002)) (q (w 0x400e80210012 0xc54030401b8006 0x8b438f8c850d32 0x42e08017018e) (w 0x42e08581011e 0x2400d801d0006 0xf6c0b68a16802f 0x5a405289210372)))) (q (q (q (w 0x49c091890f004a 0x16146bb83e510d2 0x141c24c87b10036 0x7448680050a12) (w 0x34b42aa80ec8047 0x1104044850d028e 0x21a427184ed085e 0x2340f1847108da)) (q (w 0x23ac011882d0a2a 0x333400d80090b82 0x5c44e85090826 0x8e0018001003a) (w 0x6e41ed83710059 0x940b480a51216 0x218c0938123121e 0x6c2c28d7707ca))) (q (q (w 0x12643d8801d199a 0x240400285090a0e 0x34b2015c0030002 0x11040a38c5903ba) (w 0x234238846d09c6 0x239401588270a2a 0x170428484130046 0x5c44e8ccd0012)) (q (w 0x8e0018001003a 0x16c41381dd10e1 0x8c07780ff11ca 0x400b8ccd113a) (w 0x5e00e80090006 0x22415183d1041d 0x6c35386c10392 0x40c0c94023803a)))))) (q (q (q (q (q (w 0x228c0298ccd0046 0x1400b8ae70dfa 0x8e400180010b82 0x1600d801d0012) (w 0xa41138ced0671 0x8442d1819b0d9e 0x363c0538397061e 0x1400d80090b82)) (q (w 0x216a001c0030002 0x6c002800301de 0x12341f540038012 0x161b98c430372) (w 0x26208840d1385 0x1200bc559188d 0xee450d400581ee 0x34a404080088037))) (q (q (w 0x260b7822d04aa 0x195a00ec5c10001 0x8e2dd85b50572 0x3292014c0030fbd) (w 0x1a4436386c90032 0x6662386430bc6 0xae1978cf90281 0x263a016c003124d)) (q (w 0xc5403640338b02 0x29ba01bc22d06f6 0x214201ec6db0322 0x19c3ef814505e2) (w 0x160447086a9115a 0x42e588fd1212 0x21b40e985730a6a 0x1454447854b007a)))) (q (q (q (w 0x1dc6c7403d89ea 0x143c2178047164e 0x42e588fd0a1a 0x1aa42c080108083) (w 0xf402089090bda 0x172c0004011911e 0x46447801111fa 0x1f2201ec003114d)) (q (w 0x27fa020c6a90872 0x160410a859d052e 0x160410a81370bb6 0x21cc15e8340808f) (w 0x2d72024c6a90466 0x12e0748ab706ae 0x12c34e8361156d 0x12e18785810d52))) (q (q (w 0x341198047029d 0x363548b9d0096 0x8542ce82970665 0xc1401a8aac808f) (w 0x8d4243404b8432 0x12c0cf85bb0046 0x3418785810d52 0x53c280835c8047)) (q (w 0xd431384890666 0x864182859d087a 0x4442cd400b8016 0xadc31181070daa) (w 0x16dc21d80490cae 0x1aa40208235131e 0x1262c08875061e 0x124311840b0b35))))) (q (q (q (q (w 0xc3c2c0804b0046 0xe140a74023801a 0x109c02383330c6e 0x2c2cf859d006a) (w 0x8d42068219060a 0x1aa42db85b510e6 0x2e006830f0b02 0x1c7c05982b7047d)) (q (w 0x8c68e86c10ca2 0x2c187858110ea 0x8d452e898e8017 0x1f7c18785810d52) (w 0x1604025800b001a 0x3600e800b861e 0xc3c50882cf0589 0x17640068922803b))) (q (q (w 0x182005c0030016 0x2a2006c6910d92 0xc00340238712 0x4740e88028800f) (w 0x11e0f38c58806b 0x12644785d1123d 0x11e0008003008e 0x12e00080030091)) (q (w 0x7c263802f0a11 0x42e080ef022e 0xac014807b008e 0xdec08f82e306fa) (w 0x8421c822f0c82 0x1704014807b030e 0xc58d401f8002 0x8a4484402b8002)))) (q (q (q (w 0x8c1de814f04a2 0xc4c015821118ee 0x42e08003003e 0x2140c3802a803f) (w 0xec08c401f803e 0x242200fc047003e 0xae06d80238006 0x91401b820b0089)) (q (w 0xac04280390042 0x7c00085c10006 0x7e00080030092 0x2422010c8710095) (w 0xa4209846d0872 0x3bc084810f0a12 0xc00085c10042 0x86025808d0a2a))) (q (q (w 0x16e4182824f0051 0x170400188a70422 0x1604025808d0002 0x7d4004402b8046) (w 0x214446181030656 0x1704015802f917a 0x12c001801f0002 0x458d80230042)) (q (w 0x16e401a40218006 0x242401788a70422 0x170401081dd1636 0x12c001801f0002) (w 0xae00589088043 0xbe00080031636 0x9418389fd0385 0x10bc28881270246))))))) (q (q (q (q (q (w 0x35dc4368cc5045a 0x161401788a700fa 0x22f446d8b1b1212 0xc22180011062) (w 0x7e00f804b0042 0x170400180091061 0x22b401440098002 0x8402087ea8043)) (q (w 0x5bc00085c1003e 0x262c080090426 0x49406f807f10d9 0x170428485110826) (w 0x3314217822d0002 0x24097807d0006 0x2600f80030016 0x20c403e800503f1))) (q (q (w 0x236c45388bd0022 0x189c60f4021922a 0x29bc010807f05ea 0xc286896b0aa2) (w 0x2c36d8009003e 0x16dc31c8033085e 0x1aa400085c10b02 0x40c03488508043)) (q (w 0xc5419c4025914e 0x166c313814f008a 0x942e085090826 0xc01083b10006) (w 0x42e0803f0016 0x8600f85810d52 0xa652582f50619 0x8400f84f50762)))) (q (q (q (w 0x13d4014402f8006 0x275c2844029803e 0xa445e801100fa 0x160400085c1005e) (w 0x229c0048021003e 0x21b2010c0030016 0x444188cdf004e 0x229c00f83b1117a)) (q (w 0x57c00d40118006 0xd7a00dc6cb044a 0x1b2c2e0836706d2 0x20c2013c5090826) (w 0x21b43ef80ab11c2 0x2144013816102c6 0x4401280450036 0x2c45380090082))) (q (q (w 0x19c00186250086 0x189c0a783150d52 0x160400f803f0042 0xd32004c0010b82) (w 0x54009800f081a 0x3234493400b968a 0x1aa4033800b0c4a 0x13d400085c10006)) (q (w 0x2e0048581003e 0x2c49386c7002d 0x8c0018009003e 0x1c05588508013) (w 0xc32d88bd0076 0x4ec2098030800f 0x10bc00085c10a12 0x74c537400b8a22))))) (q (q (q (q (w 0x152c07781430032 0x10bc209850d0a12 0x1454046843502a6 0x20c4011801f0006) (w 0x172c447400f8006 0xc007801191fa 0x22fa007c0090002 0x2db449340139632)) (q (w 0x42e0800305f6 0x56011801f09ea 0x3400bc71f1b4d 0x5400986430c5a) (w 0x42e080030022 0x8c004801f09ea 0x1be40038010801b 0x7c0008003001a))) (q (q (w 0x7a006c00f0012 0x441eb800f000e 0x1e00480030002 0x2400080030021) (w 0x119407880728023 0x72c4534013824e 0x8b43548003000a 0x366428f8a16800b)) (q (w 0x229c13b853b1426 0x72c03f870d0f7e 0x106c09181270026 0x2c283841d0b1a) (w 0x21b446d89150a12 0x1704002822d19be 0x1f2002c0030002 0xc45e80050396)))) (q (q (q (w 0x4bc011801f09ea 0x44003800d001e 0x16004800311fa 0x1a4438182af0b6d) (w 0x190c5b680170d4a 0x7c27a80010b82 0x1400189270046 0x16002802c800f)) (q (w 0x1c00286430c59 0x170400f84f50046 0x173c48f40058002 0x324000800311de) (w 0x17544474007800a 0xc002800711de 0x600189090002 0x1628b8da11211))) (q (q (w 0x3e41978b690039 0xc3c351883101de 0x23bc47e8a47007a 0x1e01e802b000a) (w 0x1422004cc171211 0x1c07f80090de6 0x1667280051062 0xc00280011245)) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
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
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3905,(R u1 Z3 1),(R u1 Z3 1)⟩,Z901,(R (R Z1658 u92 92) u128 128),Z2696⟩,⟨⟨Z181,Z4022,Z181,Z181⟩,(R u21 Z1082 21),(R u101 Z1889 101),(R u57 Z2923 57)⟩,⟨⟨(R u42 Z477 42),(R Z4148 u51 51),(R u42 Z477 42),(R u42 Z477 42)⟩,Z1230,(R (R Z2112 u106 106) u107 107),Z3317⟩,⟨(R Z697 u142 142),Z1530,(R u121 Z2516 121),Z3603⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3927,(R u1 Z43 1),(R u1 Z43 1)⟩,Z936,Z1750,(R Z2778 u62 62)⟩,⟨⟨(R Z296 u69 69),Z4045,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1132 21),(R u101 Z1933 101),(R u121 Z3027 121)⟩,⟨⟨Z513,Z4164,Z513,Z513⟩,Z1296,(R u37 Z2284 37),Z3384⟩,⟨Z770,Z1551,(R Z2592 u122 122),Z3661⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3948,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1011 u28 28) u148 148),(R Z1817 u107 107),(R Z2832 u51 51)⟩,⟨⟨Z359,Z4079,Z359,Z359⟩,Z1180,(R Z1983 u167 167),(R u121 Z3132 121)⟩,⟨(R (R Z612 u75 75) u92 92),(R u91 (R Z1393 u75 75) 91),Z2365,Z3469⟩,⟨(R Z800 u48 48),(R u91 Z1585 91),Z2647,Z3752⟩⟩,⟨⟨⟨Z157,Z3973,Z157,Z157⟩,(R u21 Z1050 21),Z1855,(R Z2880 u184 184)⟩,⟨⟨(R u1 Z420 1),Z4102,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1206,(R Z2035 u48 48),(R (R Z3232 u59 59) u191 191)⟩,⟨Z660,(R u85 Z1488 85),(R u112 Z2418 112),Z3517⟩,⟨(R u112 Z819 112),Z1621,Z2679,Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3912,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z920,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z185,Z4029,Z185,Z185⟩,(R u85 Z1104 85),(R u101 Z1895 101),(R u121 Z2935 121)⟩,⟨⟨Z486,(R (R Z4152 u51 51) u62 62),Z486,Z486⟩,(R u57 Z1242 57),(R (R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58) u170 170),Z3322⟩,⟨Z719,Z1537,Z2548,Z3609⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3934,(R u65 Z63 65),(R u65 Z63 65)⟩,Z969,(R Z1760 u106 106),Z2793⟩,⟨⟨(R Z323 u5 5),Z4049,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1142 21),(R u101 Z1939 101),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u43 Z525 43),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2299 u41 41) u173 173),Z3412⟩,⟨(R Z775 u75 75),Z1561,Z2626,Z3668⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3955,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1016,Z1825,Z2840⟩,⟨⟨(R Z376 u136 136),(R Z4089 u51 51),(R Z376 u136 136),(R Z376 u136 136)⟩,Z1189,(R u101 Z1988 101),(R u121 Z3144 121)⟩,⟨(R (R Z616 u75 75) u92 92),(R u21 Z1456 21),Z2375,Z3475⟩,⟨Z805,Z1589,Z2661,Z3769⟩⟩,⟨⟨⟨Z161,Z3977,Z161,Z161⟩,(R u85 Z1060 85),Z1866,(R Z2885 u184 184)⟩,⟨⟨(R u65 Z441 65),Z4109,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1217,(R u112 Z2045 112),(R (R Z3237 u59 59) u191 191)⟩,⟨Z677,Z1500,(R u112 Z2468 112),Z3524⟩,⟨(R u112 Z823 112),(R (R Z1628 u28 28) u160 160),Z2683,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3916 u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,Z924,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z261,Z4033,Z261,Z261⟩,(R u85 Z1108 85),Z1905,(R u121 Z2939 121)⟩,⟨⟨Z497,Z4156,Z497,Z497⟩,(R u121 Z1268 121),(R (R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59) u171 171),Z3327⟩,⟨Z724,Z1541,(R (R Z2562 u58 58) u178 178),Z3637⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3938 u62 62),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u91 Z979 91),(R u43 Z1770 43),Z2797⟩,⟨⟨Z333,Z4071,Z333,Z333⟩,(R u85 Z1157 85),(R u37 Z1959 37),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨Z566,(R (R Z1338 u92 92) u122 122),(R u101 Z2320 101),Z3424⟩,⟨Z780,Z1573,Z2637,Z3694⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3959 u62 62),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1037 u92 92),(R (R Z1843 u44 44) u164 164),Z2850⟩,⟨⟨Z398,Z4094,Z398,Z398⟩,Z1194,(R u101 Z1998 101),(R (R Z3205 u122 122) u128 128)⟩,⟨Z622,(R u21 Z1464 21),(R u43 Z2399 43),Z3495⟩,⟨Z809,(R u91 Z1597 91),Z2665,Z3811⟩⟩,⟨⟨⟨Z165,Z3983,Z165,Z165⟩,(R u85 Z1068 85),Z1870,Z2897⟩,⟨⟨(R u42 Z463 42),Z4113,(R u42 Z463 42),(R u42 Z463 42)⟩,Z1221,(R u112 Z2051 112),(R Z3261 u128 128)⟩,⟨Z684,Z1511,(R (R u112 Z2482 112) u128 128),Z3557⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1632 u28 28) u160 160),Z2687,Z3892⟩⟩⟩,⟨⟨⟨⟨Z35,Z3922,Z35,Z35⟩,Z929,(R u42 Z1727 42),Z2753⟩,⟨⟨Z284,Z4038,Z284,Z284⟩,(R u85 Z1112 85),(R u37 Z1910 37),(R u121 Z2943 121)⟩,⟨⟨(R Z508 u106 106),Z4160,(R Z508 u106 106),(R Z508 u106 106)⟩,(R u121 Z1280 121),Z2269,Z3359⟩,⟨Z736,Z1545,Z2580,Z3644⟩⟩,⟨⟨⟨Z87,Z3943,Z87,Z87⟩,Z989,Z1801,Z2806⟩,⟨⟨Z346,Z4075,Z346,Z346⟩,(R u85 Z1168 85),(R u37 Z1970 37),(R u57 Z3117 57)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R u91 Z1389 91) u92 92),(R u42 Z2347 42),Z3430⟩,⟨Z789,(R u91 Z1580 91),Z2643,Z3745⟩⟩,⟨⟨⟨Z149,Z3966,Z149,Z149⟩,(R Z1041 u92 92),Z1848,Z2858⟩,⟨⟨Z405,Z4098,Z405,Z405⟩,Z1199,Z2011,(R (R Z3210 u122 122) u128 128)⟩,⟨Z645,(R u85 Z1478 85),(R u112 Z2411 112),Z3501⟩,⟨(R u112 Z813 112),Z1608,Z2675,Z3820⟩⟩,⟨⟨⟨Z176,Z4017,Z176,Z176⟩,(R u21 Z1077 21),(R u37 Z1879 37),Z2908⟩,⟨⟨(R u42 Z472 42),Z4144,(R u42 Z472 42),(R u42 Z472 42)⟩,Z1225,Z2056,Z3271⟩,⟨Z691,(R Z1524 u62 62),(R (R u112 Z2486 112) u128 128),Z3598⟩,⟨Z896,(R (R Z1654 u92 92) u128 128),Z2691,Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3906,(R u1 Z5 1),(R u1 Z5 1)⟩,Z903,Z1659,Z2698⟩,⟨⟨Z182,Z4026,Z182,Z182⟩,(R u21 Z1083 21),(R u101 Z1891 101),(R u57 Z2925 57)⟩,⟨⟨(R u42 Z478 42),(R Z4149 u51 51),(R u42 Z478 42),(R u42 Z478 42)⟩,Z1231,(R u42 Z2135 42),Z3318⟩,⟨Z702,Z1532,(R Z2537 u81 81),Z3604⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3928,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z960 u27 27) u51 51),Z1751,Z2790⟩,⟨⟨(R Z298 u69 69),Z4046,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1133 21),(R u101 Z1934 101),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u43 Z516 43),(R Z4165 u62 62),(R u43 Z516 43),(R u43 Z516 43)⟩,Z1305,(R u37 Z2285 37),Z3385⟩,⟨(R Z771 u75 75),Z1553,(R Z2593 u122 122),Z3663⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3949,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1013 u28 28) u148 148),Z1818,Z2837⟩,⟨⟨Z365,Z4080,Z365,Z365⟩,Z1182,(R u101 Z1985 101),(R u121 Z3137 121)⟩,⟨(R Z613 u75 75),Z1447,(R u112 Z2369 112),Z3470⟩,⟨(R Z801 u48 48),(R u91 Z1586 91),Z2658,Z3756⟩⟩,⟨⟨⟨Z158,(R Z3974 u51 51),Z158,Z158⟩,(R u21 Z1052 21),Z1861,(R Z2881 u184 184)⟩,⟨⟨(R (R Z429 u41 41) u137 137),Z4106,(R (R Z429 u41 41) u137 137),(R (R Z429 u41 41) u137 137)⟩,Z1213,(R u112 Z2042 112),(R (R Z3233 u59 59) u191 191)⟩,⟨Z663,(R u85 Z1490 85),(R Z2434 u107 107),Z3519⟩,⟨Z820,Z1622,Z2680,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3913,(R u65 Z19 65),(R u65 Z19 65)⟩,Z921,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z186,Z4030,Z186,Z186⟩,(R u85 Z1105 85),(R u101 Z1896 101),(R u121 Z2936 121)⟩,⟨⟨Z488,(R Z4153 u51 51),Z488,Z488⟩,(R u57 Z1245 57),(R u43 Z2188 43),Z3323⟩,⟨Z720,Z1538,Z2551,Z3613⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3935,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u91 Z970 91),(R Z1762 u106 106),Z2794⟩,⟨⟨(R Z326 u5 5),Z4065,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1144 21),(R u101 Z1940 101),Z3052⟩,⟨(R u43 Z530 43),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3415⟩,⟨(R Z776 u75 75),Z1562,Z2627,Z3670⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3956,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1018,Z1831,Z2841⟩,⟨⟨(R Z377 u136 136),(R Z4090 u51 51),(R Z377 u136 136),(R Z377 u136 136)⟩,Z1190,(R u101 Z1995 101),(R u121 Z3150 121)⟩,⟨(R Z617 u92 92),(R u21 Z1458 21),Z2382,Z3488⟩,⟨Z806,(R u91 Z1591 91),Z2662,Z3773⟩⟩,⟨⟨⟨Z162,Z3978,Z162,Z162⟩,(R u85 Z1062 85),Z1867,Z2886⟩,⟨⟨(R u65 Z450 65),Z4110,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1218,(R u112 Z2046 112),(R Z3258 u128 128)⟩,⟨Z678,Z1501,(R u112 Z2470 112),Z3525⟩,⟨Z824,(R (R Z1629 u28 28) u160 160),Z2684,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3917,(R u65 Z27 65),(R u65 Z27 65)⟩,Z925,Z1712,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z262,Z4035,Z262,Z262⟩,(R u85 Z1109 85),(R u37 Z1906 37),(R u121 Z2940 121)⟩,⟨⟨Z499,Z4157,Z499,Z499⟩,(R u121 Z1271 121),(R u112 Z2266 112),Z3328⟩,⟨Z729,Z1542,(R (R Z2563 u58 58) u178 178),Z3639⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3939,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u91 Z980 91),(R u43 Z1774 43),Z2799⟩,⟨⟨Z334,(R Z4072 u51 51),Z334,Z334⟩,(R u85 Z1159 85),(R u37 Z1960 37),(R (R Z3102 u92 92) u122 122)⟩,⟨Z567,(R Z1339 u122 122),Z2325,Z3425⟩,⟨Z783,(R Z1574 u27 27),Z2639,Z3696⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3960,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1038,(R (R Z1844 u44 44) u164 164),Z2851⟩,⟨⟨Z401,Z4095,Z401,Z401⟩,Z1195,(R u101 Z1999 101),(R (R Z3206 u122 122) u128 128)⟩,⟨(R Z640 u5 5),(R u21 Z1467 21),(R u43 Z2400 43),Z3496⟩,⟨(R u112 Z810 112),(R u91 Z1598 91),Z2666,Z3813⟩⟩,⟨⟨⟨Z172,(R Z4003 u51 51),Z172,Z172⟩,(R u85 Z1073 85),(R u37 Z1873 37),Z2898⟩,⟨⟨(R u42 Z466 42),(R Z4141 u51 51),(R u42 Z466 42),(R u42 Z466 42)⟩,Z1222,(R u112 Z2052 112),(R Z3262 u128 128)⟩,⟨Z687,Z1512,(R u112 Z2483 112),Z3559⟩,⟨(R u21 (R u1 Z849 1) 21),Z1634,Z2688,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3923,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z930 u81 81),(R u42 Z1729 42),Z2765⟩,⟨⟨Z287,Z4042,Z287,Z287⟩,Z1129,(R u37 Z1911 37),(R u121 Z2944 121)⟩,⟨⟨(R Z509 u106 106),Z4161,(R Z509 u106 106),(R Z509 u106 106)⟩,Z1288,(R (R Z2273 u106 106) u107 107),Z3372⟩,⟨Z743,Z1546,(R Z2588 u122 122),Z3645⟩⟩,⟨⟨⟨Z88,Z3944,Z88,Z88⟩,Z990,Z1810,Z2814⟩,⟨⟨(R Z349 u69 69),Z4076,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1169 85),(R u37 Z1971 37),(R u57 Z3118 57)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R u91 (R Z1390 u75 75) 91) u92 92),(R (R Z2353 u48 48) u62 62),Z3445⟩,⟨Z791,Z1582,Z2644,Z3746⟩⟩,⟨⟨⟨Z151,Z3967,Z151,Z151⟩,(R u21 Z1044 21),Z1849,Z2859⟩,⟨⟨Z406,(R Z4099 u62 62),Z406,Z406⟩,Z1200,Z2017,Z3211⟩,⟨Z647,(R u85 Z1481 85),(R u112 Z2412 112),Z3503⟩,⟨Z815,Z1609,Z2676,Z3821⟩⟩,⟨⟨⟨Z177,Z4019,Z177,Z177⟩,(R u21 Z1078 21),(R u37 Z1880 37),(R Z2909 u128 128)⟩,⟨⟨Z473,Z4145,Z473,Z473⟩,Z1226,(R u112 Z2057 112),Z3273⟩,⟨(R Z692 u142 142),(R Z1525 u62 62),(R (R u112 Z2487 112) u128 128),Z3599⟩,⟨Z897,(R (R Z1655 u92 92) u128 128),Z2692,Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3910,(R u1 Z7 1),(R u1 Z7 1)⟩,Z906,(R u37 (R u1 Z1666 1) 37),Z2699⟩,⟨⟨Z183,(R Z4027 u51 51),Z183,Z183⟩,(R u21 Z1085 21),(R u101 Z1892 101),(R u57 Z2927 57)⟩,⟨⟨(R u42 Z479 42),(R Z4150 u51 51),(R u42 Z479 42),(R u42 Z479 42)⟩,Z1232,(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58) u170 170),Z3319⟩,⟨Z710,Z1533,Z2541,Z3606⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3932,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z962 u27 27) u51 51),Z1754,Z2791⟩,⟨⟨Z308,Z4047,Z308,Z308⟩,(R u21 Z1140 21),(R u101 Z1936 101),(R u121 Z3036 121)⟩,⟨⟨(R u43 Z519 43),Z4166,(R u43 Z519 43),(R u43 Z519 43)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2290 37),Z3388⟩,⟨(R Z772 u75 75),Z1556,Z2621,Z3665⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3953,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1014 u28 28) u148 148),Z1819,Z2838⟩,⟨⟨Z370,Z4087,Z370,Z370⟩,Z1187,(R u101 Z1986 101),(R u121 Z3138 121)⟩,⟨(R (R Z614 u75 75) u92 92),(R u21 Z1449 21),(R u112 Z2370 112),Z3471⟩,⟨(R Z803 u48 48),Z1587,Z2659,Z3757⟩⟩,⟨⟨⟨Z159,Z3975,Z159,Z159⟩,(R u21 Z1057 21),Z1864,(R Z2882 u184 184)⟩,⟨⟨(R u65 Z437 65),(R Z4107 u51 51),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1215,Z2043,(R (R Z3234 u59 59) u191 191)⟩,⟨(R Z670 u69 69),(R u85 Z1493 85),(R u112 Z2462 112),Z3521⟩,⟨(R u112 Z821 112),Z1626,Z2681,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3914,(R u65 Z21 65),(R u65 Z21 65)⟩,Z922,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z187,Z4031,Z187,Z187⟩,(R u85 Z1106 85),(R u101 Z1901 101),(R u121 Z2937 121)⟩,⟨⟨Z491,Z4154,Z491,Z491⟩,(R Z1256 u27 27),(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59) u171 171),Z3325⟩,⟨Z721,Z1539,Z2557,Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3936,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u91 Z971 91),(R Z1763 u106 106),Z2795⟩,⟨⟨Z331,Z4066,Z331,Z331⟩,(R Z1154 u151 151),(R u101 Z1941 101),(R (R Z3099 u122 122) u128 128)⟩,⟨(R Z533 u27 27),(R (R Z1336 u92 92) u122 122),(R u101 Z2307 101),Z3420⟩,⟨Z777,Z1563,Z2629,Z3689⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3957,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1022,(R (R Z1839 u44 44) u164 164),Z2842⟩,⟨⟨(R Z378 u136 136),Z4091,(R Z378 u136 136),(R Z378 u136 136)⟩,Z1191,(R u101 Z1996 101),Z3194⟩,⟨Z619,(R u21 Z1461 21),(R u43 Z2394 43),Z3491⟩,⟨(R u112 Z807 112),(R u91 Z1592 91),Z2663,Z3774⟩⟩,⟨⟨⟨Z163,(R Z3979 u62 62),Z163,Z163⟩,(R u85 Z1064 85),Z1868,Z2888⟩,⟨⟨(R Z455 u75 75),Z4111,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1219,(R u112 Z2048 112),(R Z3259 u128 128)⟩,⟨Z681,Z1503,(R u112 Z2474 112),Z3547⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1630 u160 160),Z2685,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3918,(R u65 Z32 65),(R u65 Z32 65)⟩,Z927,(R u42 Z1723 42),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z270 u5 5),Z4036,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1110 85),(R u37 Z1907 37),(R u121 Z2941 121)⟩,⟨⟨Z502,(R Z4158 u62 62),Z502,Z502⟩,(R u121 (R u91 Z1274 91) 121),(R u112 Z2267 112),Z3351⟩,⟨Z731,Z1543,(R (R Z2565 u58 58) u178 178),Z3641⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3940,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u91 Z982 91),(R Z1788 u51 51),Z2802⟩,⟨⟨Z335,Z4073,Z335,Z335⟩,(R u85 Z1166 85),(R u37 Z1961 37),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨Z576,(R (R Z1340 u92 92) u122 122),Z2329,Z3427⟩,⟨Z785,(R Z1575 u27 27),Z2641,Z3742⟩⟩,⟨⟨⟨Z141,Z3963,Z141,Z141⟩,(R Z1039 u92 92),Z1845,Z2855⟩,⟨⟨Z403,Z4096,Z403,Z403⟩,Z1196,(R u101 Z2000 101),(R (R Z3207 u122 122) u128 128)⟩,⟨(R Z643 u5 5),(R Z1470 u157 157),(R u43 Z2401 43),Z3498⟩,⟨Z811,Z1603,Z2667,Z3816⟩⟩,⟨⟨⟨Z174,Z4006,Z174,Z174⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1875 37),(R Z2906 u128 128)⟩,⟨⟨(R u42 Z469 42),Z4142,(R u42 Z469 42),(R u42 Z469 42)⟩,Z1223,(R u112 Z2054 112),Z3263⟩,⟨Z689,Z1514,(R (R u112 Z2484 112) u128 128),Z3560⟩,⟨Z883,Z1646,Z2689,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3925,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z932 u81 81),(R u42 Z1732 42),Z2766⟩,⟨⟨Z288,(R Z4043 u51 51),Z288,Z288⟩,(R u21 Z1130 21),(R u37 Z1913 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z510 u106 106),Z4162,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1293,Z2276,Z3375⟩,⟨(R Z745 u143 143),Z1547,(R Z2589 u122 122),Z3649⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3946,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1001,(R Z1813 u107 107),Z2815⟩,⟨⟨(R Z352 u69 69),(R Z4077 u62 62),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1170 85),(R u37 Z1972 37),(R u57 Z3124 57)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R u91 (R Z1391 u75 75) 91) u92 92),(R u112 Z2358 112),Z3446⟩,⟨Z794,Z1583,Z2645,Z3747⟩⟩,⟨⟨⟨Z152,Z3968,Z152,Z152⟩,(R u21 Z1046 21),Z1850,Z2862⟩,⟨⟨(R u1 Z408 1),(R Z4100 u62 62),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1201,Z2030,Z3225⟩,⟨Z648,(R u85 Z1482 85),(R u112 Z2416 112),Z3505⟩,⟨(R u112 Z816 112),Z1614,Z2677,Z3822⟩⟩,⟨⟨⟨Z178,Z4020,Z178,Z178⟩,(R u21 Z1080 21),(R u37 Z1885 37),(R Z2910 u128 128)⟩,⟨⟨(R u42 Z474 42),(R Z4146 u62 62),(R u42 Z474 42),(R u42 Z474 42)⟩,Z1228,Z2060,Z3282⟩,⟨(R Z693 u142 142),Z1527,Z2488,Z3601⟩,⟨Z898,(R Z1656 u128 128),Z2693,Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3911 u51 51),(R u1 Z9 1),(R u1 Z9 1)⟩,Z908,(R u37 (R u1 Z1672 1) 37),Z2700⟩,⟨⟨Z184,Z4028,Z184,Z184⟩,(R u85 Z1103 85),(R u101 Z1894 101),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z480,(R Z4151 u51 51),Z480,Z480⟩,Z1235,(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58) u170 170),Z3321⟩,⟨Z718,Z1536,Z2547,Z3608⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3933 u51 51),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u91 Z967 91),Z1757,Z2792⟩,⟨⟨Z317,(R Z4048 u62 62),Z317,Z317⟩,(R u21 Z1141 21),(R u101 Z1937 101),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u43 Z521 43),(R Z4167 u62 62),(R u43 Z521 43),(R u43 Z521 43)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2296 37),Z3390⟩,⟨(R Z773 u75 75),Z1557,Z2625,Z3666⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3954 u51 51),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1015 u28 28) u148 148),Z1822,Z2839⟩,⟨⟨(R Z375 u136 136),Z4088,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1188,(R u101 Z1987 101),(R u121 Z3143 121)⟩,⟨(R (R Z615 u75 75) u92 92),(R u21 Z1455 21),(R u112 Z2371 112),Z3473⟩,⟨Z804,Z1588,Z2660,Z3765⟩⟩,⟨⟨⟨Z160,Z3976,Z160,Z160⟩,(R u21 (R Z1059 u5 5) 21),Z1865,(R Z2884 u184 184)⟩,⟨⟨(R u65 Z440 65),Z4108,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1216,Z2044,(R (R Z3236 u59 59) u191 191)⟩,⟨Z671,Z1496,(R u112 Z2465 112),Z3522⟩,⟨(R u112 Z822 112),(R (R Z1627 u28 28) u160 160),Z2682,Z3865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3915,(R u65 Z23 65),(R u65 Z23 65)⟩,Z923,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z247,(R Z4032 u62 62),Z247,Z247⟩,(R u85 Z1107 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2938 121)⟩,⟨⟨Z496,Z4155,Z496,Z496⟩,(R u121 (R u91 Z1265 91) 121),(R (R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59) u171 171),Z3326⟩,⟨Z723,Z1540,Z2560,Z3635⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3937,(R u65 Z66 65),(R u65 Z66 65)⟩,Z972,Z1765,Z2796⟩,⟨⟨Z332,Z4067,Z332,Z332⟩,(R u85 Z1156 85),Z1958,(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨Z565,(R (R Z1337 u92 92) u122 122),(R u101 Z2313 101),Z3422⟩,⟨Z778,Z1569,Z2630,Z3690⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3958,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1036 u92 92),(R (R Z1842 u44 44) u164 164),Z2849⟩,⟨⟨(R Z379 u136 136),Z4092,(R Z379 u136 136),(R Z379 u136 136)⟩,Z1193,(R u101 Z1997 101),Z3204⟩,⟨Z621,(R u21 Z1462 21),(R u43 Z2395 43),Z3493⟩,⟨Z808,(R u91 Z1596 91),Z2664,Z3810⟩⟩,⟨⟨⟨Z164,Z3980,Z164,Z164⟩,(R u85 Z1066 85),Z1869,Z2889⟩,⟨⟨Z459,(R Z4112 u62 62),Z459,Z459⟩,Z1220,Z2049,(R Z3260 u128 128)⟩,⟨Z683,Z1506,(R u112 Z2476 112),Z3555⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1631 u28 28) u160 160),Z2686,Z3872⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3919,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z928,(R u42 Z1726 42),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z272 u5 5),Z4037,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1111 85),(R u37 Z1908 37),(R u121 Z2942 121)⟩,⟨⟨(R Z507 u106 106),(R Z4159 u62 62),(R Z507 u106 106),(R Z507 u106 106)⟩,(R u121 (R u91 Z1277 91) 121),(R u112 Z2268 112),Z3352⟩,⟨Z734,Z1544,(R (R Z2567 u58 58) u178 178),Z3642⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3941,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z985 u81 81),Z1797,Z2803⟩,⟨⟨Z343,Z4074,Z343,Z343⟩,(R u85 Z1167 85),(R u37 Z1969 37),Z3105⟩,⟨(R (R Z587 u44 44) u140 140),(R (R u91 (R Z1388 u75 75) 91) u92 92),(R u42 Z2336 42),Z3428⟩,⟨Z788,(R Z1579 u27 27),Z2642,Z3743⟩⟩,⟨⟨⟨Z146,Z3964,Z146,Z146⟩,(R Z1040 u92 92),Z1846,Z2856⟩,⟨⟨Z404,Z4097,Z404,Z404⟩,Z1197,Z2009,(R Z3209 u122 122)⟩,⟨(R Z644 u5 5),(R u85 Z1475 85),(R Z2406 u48 48),Z3500⟩,⟨(R u112 Z812 112),Z1606,Z2674,Z3817⟩⟩,⟨⟨⟨Z175,(R Z4013 u62 62),Z175,Z175⟩,Z1076,(R u37 Z1876 37),(R Z2907 u128 128)⟩,⟨⟨Z471,Z4143,Z471,Z471⟩,Z1224,(R u112 Z2055 112),Z3269⟩,⟨Z690,Z1517,(R (R u112 Z2485 112) u128 128),Z3561⟩,⟨Z894,(R Z1653 u92 92),Z2690,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3926,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z934 u81 81),Z1735,(R Z2777 u62 62)⟩,⟨⟨Z290,Z4044,Z290,Z290⟩,(R u21 Z1131 21),(R u101 Z1932 101),(R u121 Z3026 121)⟩,⟨⟨(R Z511 u106 106),(R Z4163 u62 62),(R Z511 u106 106),(R Z511 u106 106)⟩,Z1294,(R u37 Z2278 37),Z3378⟩,⟨(R Z748 u143 143),Z1550,(R Z2591 u122 122),Z3651⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3947,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1010 u28 28) u148 148),(R Z1815 u107 107),(R Z2829 u51 51)⟩,⟨⟨Z353,Z4078,Z353,Z353⟩,(R u85 Z1171 85),(R u37 Z1973 37),(R Z3129 u62 62)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R u91 (R Z1392 u75 75) 91) u92 92),(R u112 Z2359 112),Z3449⟩,⟨(R Z799 u48 48),(R u91 Z1584 91),Z2646,Z3749⟩⟩,⟨⟨⟨Z155,Z3969,Z155,Z155⟩,(R u21 Z1048 21),Z1852,Z2874⟩,⟨⟨(R u1 Z414 1),Z4101,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1202,(R Z2033 u48 48),Z3231⟩,⟨Z654,(R u85 Z1487 85),(R u112 Z2417 112),Z3506⟩,⟨(R u112 Z818 112),Z1620,Z2678,Z3823⟩⟩,⟨⟨⟨Z180,Z4021,Z180,Z180⟩,(R u21 Z1081 21),(R u37 (R Z1888 u5 5) 37),(R Z2911 u128 128)⟩,⟨⟨(R u42 Z475 42),Z4147,(R u42 Z475 42),(R u42 Z475 42)⟩,Z1229,(R u121 Z2109 121),(R (R Z3288 u48 48) u62 62)⟩,⟨(R Z695 u142 142),Z1529,(R Z2511 u51 51),Z3602⟩,⟨Z899,(R (R Z1657 u92 92) u128 128),Z2695,Z3904⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
