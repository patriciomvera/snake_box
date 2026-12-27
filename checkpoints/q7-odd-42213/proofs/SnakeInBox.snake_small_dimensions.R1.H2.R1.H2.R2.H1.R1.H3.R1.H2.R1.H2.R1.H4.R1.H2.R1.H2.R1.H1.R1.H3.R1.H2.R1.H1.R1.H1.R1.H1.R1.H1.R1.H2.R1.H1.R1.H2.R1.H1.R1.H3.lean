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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125354526933016) (lf 57349) (lf 57349)) (lf 57727112224777) (lf 12175328519692063703106) (lf 203417839222834)) (node (node (lf 92919001391241) (lf 12080144436) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446959) (lf 186923151294484) (lf 70927023808577)) (node (node (lf 1253523) (lf 2064619) (lf 1253523) (lf 1253523)) (lf 9224227824150620029082) (lf 120960776274080) (lf 3424565)) (node (lf 18144022470681) (lf 106115691421873) (lf 9150666052578913616040) (lf 3539301))) (node (node (node (lf 4630585349) (lf 125354795368476) (lf 4630585349) (lf 4630585349)) (lf 385069) (lf 7315628109) (lf 2023655)) (node (node (lf 43432789811215) (lf 12885778496) (lf 43432789811215) (lf 43432789811215)) (lf 132504104607913) (lf 8255152219) (lf 3211529)) (node (lf 10805780617) (lf 106115557138589) (lf 1062977070778040484) (lf 3342661)) (node (lf 106113677893785) (lf 1613893) (lf 132507057823949) (lf 3359091))) (node (node (node (lf 2617319431) (lf 10604077086) (lf 2617319431) (lf 2617319431)) (lf 7315267629) (lf 7449731087) (lf 17114833147)) (node (node (lf 3422724115) (lf 16643981379) (lf 3422724115) (lf 3422724115)) (lf 12550824083) (lf 139103053766813) (lf 3293467)) (node (lf 981871590655615122) (lf 69823350956079) (lf 66528037642341) (lf 3342667)) (node (lf 55528894308389) (lf 12027628456416746422278) (lf 140203907735759) (lf 3383707))) (node (node (node (lf 40133315338245) (lf 2064419) (lf 40133315338245) (lf 40133315338245)) (lf 4228259887) (lf 14027448521) (lf 70927023726687)) (node (node (lf 3556974613) (lf 15772450916) (lf 3556974613) (lf 3556974613)) (lf 103366241058964) (lf 17114587295) (lf 3326247)) (node (lf 6936696433977169445004) (lf 17114325151) (lf 132506789404841) (lf 3490135)) (node (lf 1026915284316102788) (lf 119310502125765) (lf 111225898279994892218925104) (lf 15436218384)))) (node (node (node (node (lf 155655) (lf 131951596797976) (lf 155655) (lf 155655)) (lf 10920940892388331913224) (lf 1695939) (lf 2023603)) (node (node (lf 6198790635083801870468) (lf 15436513332) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 62125695639569) (lf 22952001606) (lf 3187075)) (node (node (lf 1302675) (lf 16913399920) (lf 1302675) (lf 1302675)) (lf 33539064504349) (lf 1053968771944571074) (lf 3391803)) (node (lf 18143888220177) (lf 106115624304800) (lf 876643) (lf 3309933))) (node (node (node (lf 4630814725) (lf 131951865233436) (lf 4630814725) (lf 4630814725)) (lf 483363) (lf 14832738501) (lf 25233981561)) (node (node (lf 96217938927759) (lf 16913006656) (lf 96217938927759) (lf 96217938927759)) (lf 8855301943827497320616) (lf 14967087323) (lf 3522833)) (node (lf 17044376608787) (lf 139101174472861) (lf 131407277777095) (lf 3260743)) (node (lf 10805780625) (lf 6778626117) (lf 139104127590605) (lf 3408249))) (node (node (node (lf 1122439) (lf 16912728094) (lf 1122439) (lf 1122439)) (lf 7315365933) (lf 16040730831) (lf 17114816699)) (node (node (lf 1269907) (lf 17046683715) (lf 1269907) (lf 1269907)) (lf 29140480991253) (lf 139103053652125) (lf 3440927)) (node (lf 33537051025429) (lf 106115691405471) (lf 66527500738601) (lf 3293521)) (node (lf 88253503491431971867082756) (lf 1035937878814244998) (lf 140203773452463) (lf 3506559))) (node (node (node (lf 40134926016521) (lf 11274838056) (lf 40134926016521) (lf 40134926016521)) (lf 11879702695) (lf 14027432137) (lf 14093889002893577404510)) (node (node (lf 86321931657363) (lf 139653278580836) (lf 86321931657363) (lf 86321931657363)) (lf 135252682358950) (lf 14967087321) (lf 3506473)) (node (lf 8117414155484147122316) (lf 35738356260897) (lf 136905372803301) (lf 3293533)) (node (lf 11745435815) (lf 119311039013061) (lf 132507057856721) (lf 136349106503696)))) (node (node (node (node (lf 1204357) (lf 86871887822876) (lf 1204357) (lf 1204357)) (lf 128104984289445) (lf 1925339) (lf 1859795)) (node (node (lf 86321394720901) (lf 136351522422836) (lf 86321394720901) (lf 86321394720901)) (lf 106114751783057) (lf 22952001606) (lf 3260675)) (node (node (lf 18143619751945) (lf 17047715966) (lf 18143619751945) (lf 18143619751945)) (lf 33538661785629) (lf 57731139018789) (lf 3440961)) (node (lf 10625473221738958618640) (lf 1597507) (lf 1925347) (lf 3342703))) (node (node (node (lf 13221568645) (lf 10603487262) (lf 13221568645) (lf 13221568645)) (lf 1532077) (lf 15906480269) (lf 16712122600)) (node (node (lf 927837191354310790) (lf 15301640259) (lf 927837191354310790) (lf 927837191354310790)) (lf 3959857203) (lf 14698569883) (lf 3375385)) (node (lf 10404369013426501156891) (lf 139100905906333) (lf 131407143297191) (lf 3424585)) (node (lf 303139) (lf 112713432342661) (lf 9298226494919463764140) (lf 3506553))) (node (node (node (lf 13356032135) (lf 12885426211) (lf 13356032135) (lf 13356032135)) (lf 12684992677) (lf 8781650092566125265038) (lf 139104127525053)) (node (node (lf 1220629) (lf 13422649416) (lf 1220629) (lf 1220629)) (lf 1387137825643986964) (lf 8523604047) (lf 3178789)) (node (lf 51129505521685) (lf 17114341567) (lf 62129453998121) (lf 3424597)) (node (lf 125905692598437) (lf 40136939708425) (lf 9372022478413690945710) (lf 86871082516496))) (node (node (node (lf 79791760605864921497911300) (lf 15436415016) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040452263) (lf 16174948553) (lf 14093884496544365527102)) (node (node (lf 99516339658901) (lf 16644882552) (lf 99516339658901) (lf 99516339658901)) (lf 12819341499) (lf 14832836817) (lf 3326251)) (node (lf 10551816850933027127310) (lf 70922862567457) (lf 136904835899561) (lf 3342687)) (node (lf 15503532199) (lf 8560226109437932765320) (lf 1085498367919587504) (lf 86871619387416)))) (node (node (node (node (lf 1597587) (lf 105563585773596) (lf 1597587) (lf 1597587)) (lf 8560081976655523119240) (lf 6241787981) (lf 16712130791)) (node (node (lf 918828892453707908) (lf 13087801408) (lf 918828892453707908) (lf 918828892453707908)) (lf 132503030833321) (lf 136903761928345) (lf 3416479)) (node (lf 153933775577096) (lf 103916399665309) (lf 13134550210374361710628) (lf 3178821)) (node (lf 10805829785) (lf 1614019) (lf 62129722662957) (lf 3457393))) (node (node (node (lf 13221798021) (lf 13087522846) (lf 13221798021) (lf 13221798021)) (lf 1925307) (lf 6375989319) (lf 2056315)) (node (node (lf 7674638256168252850316) (lf 1925187) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550840499) (lf 6241755165) (lf 3490073)) (node (lf 120407194837147) (lf 1564735) (lf 9076843046387410583718) (lf 3195211)) (node (lf 1351717) (lf 1026932878448541828) (lf 13503521126143666798638) (lf 3277179))) (node (node (node (lf 22541666164743) (lf 1884195) (lf 22541666164743) (lf 22541666164743)) (lf 15906349229) (lf 62127843385361) (lf 1139548160517701820)) (node (node (lf 3556941843) (lf 16913072200) (lf 3556941843) (lf 3556941843)) (lf 103366241173668) (lf 17114587355) (lf 3326245)) (node (lf 85837127537679366701088780) (lf 12819325087) (lf 128108608659657) (lf 3359063)) (node (lf 125906229502117) (lf 12101532526851584983048) (lf 111225898279995991999184976) (lf 105562780467216))) (node (node (node (lf 110510650499205) (lf 136350717116456) (lf 110510650499205) (lf 110510650499205)) (lf 1450033) (lf 14698569875) (lf 1148555359906676926)) (node (node (lf 810733705035423890) (lf 16108052592) (lf 810733705035423890) (lf 810733705035423890)) (lf 12819325083) (lf 999920078052524192) (lf 3277107)) (node (lf 14966595743) (lf 11806492703664705601568) (lf 132506789159081) (lf 3342691)) (node (lf 15503515783) (lf 647245) (lf 1085497268139327664) (lf 105563317338136))))) (node (node (node (node (node (lf 155653) (lf 15436283928) (lf 155653) (lf 155653)) (lf 10920940892388331929636) (lf 1695949) (lf 2056439)) (node (node (lf 110511187435657) (lf 13087703092) (lf 110511187435657) (lf 110511187435657)) (lf 35737416605737) (lf 22817767444) (lf 70927023743041)) (node (node (lf 10671562887) (lf 17046683755) (lf 10671562887) (lf 10671562887)) (lf 1548349) (lf 1859683) (lf 3473717)) (node (lf 35736342749213) (lf 106115557105825) (lf 1925227) (lf 3178861))) (node (node (node (lf 4630618117) (lf 15436316700) (lf 4630618117) (lf 4630618117)) (lf 368675) (lf 14027432133) (lf 2039929)) (node (node (lf 25840603750407) (lf 15772155968) (lf 25840603750407) (lf 25840603750407)) (lf 132503030800529) (lf 6241869851) (lf 3326217)) (node (lf 14563877001) (lf 139101174472885) (lf 1044961022799544484) (lf 3162439)) (node (lf 10805813401) (lf 5167980613) (lf 132507057823917) (lf 3391859))) (node (node (node (lf 4764803079) (lf 15771877406) (lf 4764803079) (lf 4764803079)) (lf 4094009381) (lf 100949364644900102929432590) (lf 16980599003)) (node (node (lf 1234013787435204627) (lf 16644595832) (lf 1234013787435204627) (lf 1234013787435204627)) (lf 1482805) (lf 16980353229) (lf 3326235)) (node (lf 981886983952629915) (lf 69823350956063) (lf 62129454227529) (lf 3359055)) (node (lf 55528088969221) (lf 127007486189767) (lf 140203907735727) (lf 3408255))) (node (node (node (lf 22541666164741) (lf 17046683683) (lf 22541666164741) (lf 22541666164741)) (lf 7449485359) (lf 132505178595529) (lf 70927023595583)) (node (node (lf 1946329093) (lf 131956697071716) (lf 1946329093) (lf 1946329093)) (lf 1466535) (lf 140202699612319) (lf 3408169)) (node (lf 8117288054694580748428) (lf 140200551768223) (lf 136904835915977) (lf 3539287)) (node (lf 1026919682631049348) (lf 119311039013063) (lf 132507192107241) (lf 9664552976)))) (node (node (node (node (lf 286727) (lf 136349643374616) (lf 286727) (lf 286727)) (lf 97318121824421) (lf 1794255) (lf 2056419)) (node (node (lf 7379382255801213173892) (lf 12080472116) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 62126769446929) (lf 22952001606) (lf 3195139)) (node (node (lf 1302663) (lf 139654083887216) (lf 1302663) (lf 1302663)) (lf 35738221977645) (lf 1876069) (lf 3350935)) (node (lf 35736342732825) (lf 869299194305052832) (lf 1007723) (lf 3211631))) (node (node (node (lf 9463472261) (lf 136349911810076) (lf 9463472261) (lf 9463472261)) (lf 876603) (lf 15906480325) (lf 25233924200)) (node (node (lf 96217938911367) (lf 139650862661696) (lf 96217938911367) (lf 96217938911367)) (lf 8855234388183685070992) (lf 14832853203) (lf 3358995)) (node (lf 32437673631771) (lf 103915996946589) (lf 131407277777063) (lf 3342663)) (node (lf 12953329817) (lf 6778560517) (lf 139104127590573) (lf 3424633))) (node (node (node (lf 13355786375) (lf 139648580960286) (lf 13355786375) (lf 13355786375)) (lf 11879686309) (lf 14966972615) (lf 16846119099)) (node (node (lf 1466515) (lf 17047249022) (lf 1466515) (lf 1466515)) (lf 33538661720085) (lf 1826911) (lf 3522847)) (node (lf 51129237069845) (lf 140200686117051) (lf 57731139051561) (lf 3342673)) (node (lf 88255274414894044026257412) (lf 1035941177349128326) (lf 131407143362735) (lf 3539327))) (node (node (node (lf 40134926082057) (lf 13087604776) (lf 40134926082057) (lf 40134926082057)) (lf 12819243183) (lf 132505178579145) (lf 14093889002893577404478)) (node (node (lf 99516071190675) (lf 1884267) (lf 99516071190675) (lf 99516071190675)) (lf 1531963) (lf 14967087265) (lf 3522857)) (node (lf 8117414157133615890572) (lf 35738356162593) (lf 132506789388489) (lf 3342685)) (node (lf 96218610196615) (lf 128107668906121) (lf 132507057856689) (lf 16912613392)))) (node (node (node (node (lf 1597573) (lf 10469269532) (lf 1597573) (lf 1597573)) (lf 128104447385737) (lf 1053962173398220994) (lf 1859763)) (node (node (lf 112710479126669) (lf 16912908340) (lf 112710479126669) (lf 112710479126669)) (lf 132504104607919) (lf 16711885001) (lf 3293443)) (node (lf 1261025489527668744) (lf 106115557187765) (lf 59930162274341) (lf 3506497)) (node (lf 106113677910173) (lf 565315) (lf 2056427) (lf 3375473))) (node (node (node (lf 11074117765) (lf 92369580261406) (lf 11074117765) (lf 11074117765)) (lf 1925293) (lf 1695823) (lf 16712122584)) (node (node (lf 26939175854089) (lf 15302418532) (lf 26939175854089) (lf 26939175854089)) (lf 3557187603) (lf 9224371956933029675162) (lf 3408153)) (node (lf 10404369013426366930962) (lf 7084401006900703232156) (lf 9076870068535266394310) (lf 3457353)) (node (lf 319523) (lf 125907571875973) (lf 1957999) (lf 3539321))) (node (node (node (lf 1122313) (lf 1597475) (lf 1122313) (lf 1122313)) (lf 11611185293) (lf 1712209) (lf 139105000063196)) (node (node (lf 1677893651) (lf 15772221512) (lf 1677893651) (lf 1677893651)) (lf 11363464594523139899412) (lf 6375989279) (lf 3227941)) (node (lf 51131384602653) (lf 106115691307167) (lf 66527500509225) (lf 3473749)) (node (lf 99517145063557) (lf 44535120453641) (lf 1974385) (lf 9663963152))) (node (node (node (lf 92919001325703) (lf 11275165736) (lf 92919001325703) (lf 92919001325703)) (lf 16040583343) (lf 14027399313) (lf 1148555360443678942)) (node (node (lf 99516071190661) (lf 2064614) (lf 99516071190661) (lf 99516071190661)) (lf 12685107379) (lf 14832836769) (lf 3359023)) (node (lf 10551960982613844549658) (lf 70922862469153) (lf 128108474212521) (lf 3514795)) (node (lf 127004935774343) (lf 8560262138234951729288) (lf 8892402629997261095088) (lf 10200834072)))) (node (node (node (node (lf 106662426886276) (lf 10469531676) (lf 106662426886276) (lf 106662426886276)) (lf 1044928033423917192) (lf 7315529805) (lf 2040055)) (node (node (lf 1171471) (lf 109964048269376) (lf 1171471) (lf 1171471)) (lf 106114751766673) (lf 136354006106264) (lf 3547567)) (node (lf 1261025489527668744) (lf 139100906021045) (lf 13134568226422339960868) (lf 3227973)) (node (lf 106113677910161) (lf 1630403) (lf 13429734148749316948012) (lf 3482023))) (node (node (node (lf 7231862348606289805445) (lf 109961766567966) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128655344124076) (lf 7449731143) (lf 8523833435)) (node (node (lf 7674638256168252850312) (lf 1925315) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12148170899) (lf 1567303803656044572) (lf 3522841)) (node (lf 120409073885339) (lf 35738356244511) (lf 9076870068535266164902) (lf 3244363)) (node (lf 29140078370853) (lf 1630279) (lf 140203907735783) (lf 3309947))) (node (node (node (lf 40133852209159) (lf 1925155) (lf 40133852209159) (lf 40133852209159)) (lf 15906218125) (lf 12396716465226540220488) (lf 139104060407996)) (node (node (lf 29139004497941) (lf 139651399532616) (lf 29139004497941) (lf 29139004497941)) (lf 103366241173652) (lf 14967070879) (lf 3211559)) (node (lf 85837127663781805736280084) (lf 17114325179) (lf 128108608659625) (lf 3408215)) (node (lf 125905692565637) (lf 12101532530700077023240) (lf 111225898279995991999184944) (lf 13087408144))) (node (node (node (lf 92919001325701) (lf 16912810024) (lf 92919001325701) (lf 92919001325701)) (lf 35737416622121) (lf 119860928987282) (lf 1148553160883421374)) (node (node (lf 810731505810817156) (lf 16643981419) (lf 810731505810817156) (lf 810731505810817156)) (lf 16845889723) (lf 122060556402848) (lf 3309875)) (node (lf 14966579355) (lf 96718788228421268288176160) (lf 136904835670185) (lf 3375461)) (node (lf 1035923583082487942) (lf 745549) (lf 1007715) (lf 10201096216))))) (node (node (node (node (node (lf 286725) (lf 10201423896) (lf 286725) (lf 286725)) (lf 10920940888539839889416) (lf 1794253) (lf 2023651)) (node (node (lf 110512261177481) (lf 109963242962996) (lf 110512261177481) (lf 110512261177481)) (lf 35737416572945) (lf 22817570836) (lf 70926621089857)) (node (node (lf 1302681) (lf 17047576702) (lf 1302681) (lf 1302681)) (lf 35738222026805) (lf 13060772240729089523746) (lf 3506485)) (node (lf 35736342749209) (lf 869299194305052832) (lf 893035) (lf 3195245))) (node (node (node (lf 2483200005) (lf 10469859356) (lf 2483200005) (lf 2483200005)) (lf 483373) (lf 14832771277) (lf 206716776947816)) (node (node (lf 9961593105864873598982) (lf 131954281152576) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 132504104607889) (lf 8255168603) (lf 3211535)) (node (lf 972865490711117960) (lf 106115557073053) (lf 1062975421309026468) (lf 3211591)) (node (lf 10805813393) (lf 6778593349) (lf 139104396091597) (lf 3252619))) (node (node (node (lf 4764852231) (lf 131951999451166) (lf 4764852231) (lf 4764852231)) (lf 7315234853) (lf 14027448519) (lf 16980598971)) (node (node (lf 1220755) (lf 2064451) (lf 1220755) (lf 1220755)) (lf 33538661834789) (lf 14832738461) (lf 3440925)) (node (lf 981886983952621714) (lf 69823216705567) (lf 62129454227497) (lf 3178833)) (node (lf 55528894341157) (lf 127007083520135) (lf 132507191861423) (lf 3441023))) (node (node (node (lf 22541666230281) (lf 98967321215016) (lf 22541666230281) (lf 22541666230281)) (lf 7449468967) (lf 16174948559) (lf 69827243663455)) (node (node (lf 3557007381) (lf 136354743648356) (lf 3557007381) (lf 3557007381)) (lf 1564839) (lf 140202699514015) (lf 3424553)) (node (lf 8117414157133615939732) (lf 9371810785588751483038) (lf 136904835915945) (lf 3178845)) (node (lf 1368103) (lf 128107132035271) (lf 132507192107217) (lf 15771762704)))) (node (node (node (node (lf 9518817198302440767492) (lf 16912678936) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104447402149) (lf 1925327) (lf 2056403)) (node (node (lf 24740957921293) (lf 15772057652) (lf 24740957921293) (lf 24740957921293)) (lf 106114751783081) (lf 2801758) (lf 3227907)) (node (node (lf 86871620337798) (lf 16913465464) (lf 86871620337798) (lf 86871620337798)) (lf 35738221977629) (lf 59930162520133) (lf 3375425)) (node (lf 35736342732817) (lf 106115624206496) (lf 1941739) (lf 3244399))) (node (node (node (lf 10000343173) (lf 16912711708) (lf 10000343173) (lf 10000343173)) (lf 10994736881380318609442) (lf 15906611405) (lf 206716776947816)) (node (node (lf 113811198828687) (lf 13422362691) (lf 113811198828687) (lf 113811198828687)) (lf 8855301943827497320592) (lf 14967070931) (lf 3490067)) (node (lf 50029859676187) (lf 139100905971885) (lf 135805324288167) (lf 3375433)) (node (lf 12953329809) (lf 97926681079912863791333380) (lf 8855504637150434525356) (lf 3449251))) (node (node (node (lf 1368199) (lf 11274616867) (lf 1368199) (lf 1368199)) (lf 12685025453) (lf 16040714439) (lf 139105067180253)) (node (node (lf 1728659) (lf 125357748158536) (lf 1728659) (lf 1728659)) (lf 1387141674136125476) (lf 8523604059) (lf 3293473)) (node (lf 51131384569883) (lf 12953575599) (lf 66528037642313) (lf 3375445)) (node (lf 99517413531813) (lf 1646665) (lf 8855513644349823500462) (lf 83572547584016))) (node (node (node (lf 79790579942186610048679940) (lf 109962437656616) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040468655) (lf 16174948557) (lf 14093889002893577273406)) (node (node (lf 99516339626131) (lf 1925350) (lf 99516339626131) (lf 99516339626131)) (lf 8254890043) (lf 14967054497) (lf 3244331)) (node (lf 1302559) (lf 35738221944865) (lf 132506789388457) (lf 3211615)) (node (lf 127005338443943) (lf 8560262142083443769540) (lf 132507057660081) (lf 139647641436176)))) (node (node (node (node (lf 1204359) (lf 92369446043676) (lf 1204359) (lf 1204359)) (lf 792726454291169416) (lf 1679437) (lf 1126035161941164210)) (node (node (lf 112710479093893) (lf 139650057355316) (lf 112710479093893) (lf 112710479093893)) (lf 132503030849681) (lf 14564270233) (lf 3326211)) (node (lf 153933775577108) (lf 106115557187741) (lf 13134568226422340206660) (lf 3522881)) (node (lf 10805829789) (lf 581699) (lf 1941613) (lf 3408241))) (node (node (node (lf 11074183301) (lf 98966650126366) (lf 11074183301) (lf 11074183301)) (lf 1532079) (lf 5436465223) (lf 136905708339416)) (node (node (lf 82209907429028706310520840) (lf 1884227) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 11289668610479358230546) (lf 1810525) (lf 3424537)) (node (lf 87421711769747) (lf 9298023808194401632412) (lf 9076870068535266394278) (lf 3490121)) (node (lf 417827) (lf 125907840311429) (lf 69826572574799) (lf 3187075))) (node (node (node (lf 13745036271623) (lf 13422362659) (lf 13745036271623) (lf 13745036271623)) (lf 15906218149) (lf 62127843434569) (lf 139105000063164)) (node (node (lf 29139004465171) (lf 131954818023496) (lf 29139004465171) (lf 29139004465171)) (lf 1387141674136010772) (lf 8523603999) (lf 3260709)) (node (lf 51131384569877) (lf 140200686117039) (lf 132506789404901) (lf 3490133)) (node (lf 125906229469349) (lf 44535120437257) (lf 62129856946225) (lf 92368640737296))) (node (node (node (lf 110511187370119) (lf 15771959336) (lf 110511187370119) (lf 110511187370119)) (lf 16040452239) (lf 132505178546321) (lf 1148555360443678910)) (node (node (lf 99516339626117) (lf 17047535742) (lf 99516339626117) (lf 99516339626117)) (lf 12685107355) (lf 14832771233) (lf 3457327)) (node (lf 10551960982613844549646) (lf 11806208975238779502624) (lf 136905372803273) (lf 3228003)) (node (lf 11745419399) (lf 8560262142083443769480) (lf 1085498367919390896) (lf 92369177608216)))) (node (node (node (node (lf 1089541) (lf 13087506460) (lf 1089541) (lf 1089541)) (lf 1044931881915957384) (lf 6241755205) (lf 17114783975)) (node (node (lf 17043571204103) (lf 125357211287616) (lf 17043571204103) (lf 17043571204103)) (lf 132504104607917) (lf 1794139) (lf 3383707)) (node (lf 10268876937) (lf 139100906021021) (lf 130307766132901) (lf 3260741)) (node (lf 10805829777) (lf 1728707) (lf 13429720636300764741676) (lf 3506545))) (node (node (node (lf 1105927) (lf 125354929586206) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 5302181903) (lf 8523833403)) (node (node (lf 7674638256168252833928) (lf 16107044931) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1532083) (lf 16980353243) (lf 3195163)) (node (lf 120409073901723) (lf 69823350956091) (lf 9076870067985174806694) (lf 3260747)) (node (lf 55528357437477) (lf 5302198343) (lf 132507192058063) (lf 3416479))) (node (node (node (lf 40134925950983) (lf 16107044899) (lf 40134925950983) (lf 40134925950983)) (lf 1433647) (lf 12396576851988690042896) (lf 2089087)) (node (node (lf 1946361877) (lf 15436906596) (lf 1946361877) (lf 1946361877)) (lf 99517749035156) (lf 17114587343) (lf 3227943)) (node (lf 85837127663781805736230924) (lf 12819226783) (lf 136905372803303) (lf 3424599)) (node (lf 125906229436549) (lf 12101532530700077006856) (lf 111225344864161882050265136) (lf 109960827043856))) (node (node (node (lf 110511187370117) (lf 139649252048936) (lf 110511187370117) (lf 110511187370117)) (lf 62125695688745) (lf 6241689621) (lf 9408965512754617893054)) (node (node (lf 810733704834072708) (lf 16644923512) (lf 810733704834072708) (lf 810733704834072708)) (lf 12550824091) (lf 122060556337312) (lf 3375413)) (node (lf 8191210140627843104910) (lf 11806492703664705503264) (lf 8855486620552901755048) (lf 3391845)) (node (lf 1384489) (lf 745551) (lf 1007667) (lf 13087473688))))) (node (node (node (node (node (lf 548869) (lf 15771828248) (lf 548869) (lf 548869)) (lf 10920940892388331929608) (lf 1925325) (lf 2023635)) (node (node (lf 110512261243017) (lf 125356405981236) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446953) (lf 186923151294484) (lf 3162371)) (node (node (lf 1253511) (lf 136355548954736) (lf 1253511) (lf 1253511)) (lf 35738222026781) (lf 15504023779) (lf 3522869)) (node (lf 35736342749201) (lf 106115624304816) (lf 909419) (lf 3244397))) (node (node (node (lf 4630683653) (lf 15771861020) (lf 4630683653) (lf 4630683653)) (lf 876589) (lf 15906513101) (lf 206716776947816)) (node (node (lf 87420906365063) (lf 136352327729216) (lf 87420906365063) (lf 87420906365063)) (lf 7084346957107568115856) (lf 6376087579) (lf 3457297)) (node (lf 1269787) (lf 139101174472877) (lf 1062977070777794724) (lf 3227975)) (node (lf 12953329821) (lf 4899512325) (lf 139104396091565) (lf 3375481))) (node (node (node (lf 4765048839) (lf 136350046027806) (lf 4765048839) (lf 4765048839)) (lf 4094009357) (lf 14966989007) (lf 17114816731)) (node (node (lf 14161191059) (lf 2064579) (lf 14161191059) (lf 14161191059)) (lf 33538661834773) (lf 16980353181) (lf 3522845)) (node (lf 1286173) (lf 12953575611) (lf 66527500738633) (lf 3211601)) (node (lf 55528894275589) (lf 927851487757353094) (lf 140203773452495) (lf 3473791))) (node (node (node (lf 40133852274697) (lf 105564391079976) (lf 40133852274697) (lf 40133852274697)) (lf 91277957943850287122137102) (lf 14027448465) (lf 69826438225983)) (node (node (lf 3556941829) (lf 16913301604) (lf 3556941829) (lf 3556941829)) (lf 2023591) (lf 1144036915530023070) (lf 3457321)) (node (lf 8117414157133615939724) (lf 1581121) (lf 128108608430249) (lf 3277149)) (node (lf 1324083581831888902) (lf 128107668906183) (lf 132507192107185) (lf 131951059927056)))) (node (node (node (node (lf 1106053) (lf 139648178307096) (lf 1106053) (lf 1106053)) (lf 128104984289447) (lf 1794243) (lf 2056371)) (node (node (lf 42333143965709) (lf 131953475846196) (lf 42333143965709) (lf 42333143965709)) (lf 132503030849705) (lf 2801734) (lf 3252619)) (node (node (lf 1253401) (lf 139654620758136) (lf 1253401) (lf 1253401)) (lf 35738221912093) (lf 59930162520101) (lf 3408193)) (node (lf 35736342700049) (lf 106115489988768) (lf 1958123) (lf 3285391))) (node (node (node (lf 11074084997) (lf 139648446742556) (lf 11074084997) (lf 11074084997)) (lf 1433773) (lf 14832738445) (lf 136905708339416)) (node (node (lf 927837190414786694) (lf 13423370312) (lf 927837190414786694) (lf 927837190414786694)) (lf 1466419) (lf 14967070875) (lf 3522835)) (node (lf 10404368998033204142098) (lf 139100905971869) (lf 128108608413863) (lf 3408201)) (node (lf 7084274890716363292816) (lf 125907840344261) (lf 9298240007368015970476) (lf 3473785))) (node (node (node (lf 1630343) (lf 12080021539) (lf 1630343) (lf 1630343)) (lf 15906250925) (lf 16040845519) (lf 139105067049149)) (node (node (lf 14161240211) (lf 15436677192) (lf 14161240211) (lf 14161240211)) (lf 1387141674136125460) (lf 6376087583) (lf 3326241)) (node (lf 33537319477269) (lf 12953575583) (lf 66528037642281) (lf 3391829)) (node (lf 95119098552453) (lf 44535120453701) (lf 9372026984762365821102) (lf 85771570872336))) (node (node (node (lf 79791760533807327459983364) (lf 125355600674856) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819226791) (lf 14027432081) (lf 14093889002892771967038)) (node (node (lf 86321931657349) (lf 16108011632) (lf 86321931657349) (lf 86321931657349)) (lf 94905178124558541550665754) (lf 14966988961) (lf 3309867)) (node (lf 52231030448159) (lf 70922862567473) (lf 136904835899593) (lf 3318163)) (node (lf 11342766215) (lf 7969930299079227113608) (lf 1085498367919587536) (lf 85772107743256)))) (node (node (node (node (lf 1597575) (lf 98966515908636) (lf 1597575) (lf 1597575)) (lf 1044931881915957412) (lf 5436448837) (lf 17114800375)) (node (node (lf 918828891648401540) (lf 12885450816) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751766697) (lf 16711884953) (lf 3350935)) (node (lf 153933305774088) (lf 139101174472891) (lf 13134568226422340206628) (lf 3547567)) (node (lf 106113677910169) (lf 811075) (lf 62129722662989) (lf 3441009))) (node (node (node (lf 13221666949) (lf 105563719991326) (lf 13221666949) (lf 13221666949)) (lf 1925295) (lf 6376005711) (lf 16712007896)) (node (node (lf 82209907429036952849055752) (lf 1884355) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1482931) (lf 6241869853) (lf 3473689)) (node (lf 102815008792731) (lf 9298010295745849426076) (lf 8781695141208057757862) (lf 3162443)) (node (lf 811043) (lf 918844288368394372) (lf 69826572574767) (lf 3219847))) (node (node (node (lf 40133315338247) (lf 15301640227) (lf 40133315338247) (lf 40133315338247)) (lf 12684992653) (lf 62127843418185) (lf 139104999932092)) (node (node (lf 1946329107) (lf 136352864600136) (lf 1946329107) (lf 1946329107)) (lf 103915996881045) (lf 12913288357382577569822) (lf 3309861)) (node (lf 51131384569869) (lf 140200686117023) (lf 136904835916005) (lf 3539285)) (node (lf 125905424130181) (lf 12101532530700077023300) (lf 70926084186161) (lf 98965710602256))) (node (node (node (lf 110512261111943) (lf 131952670539816) (lf 110512261111943) (lf 110512261111943)) (lf 8781505959783715618958) (lf 16174948497) (lf 1148555360443547838)) (node (node (lf 702645114753925252) (lf 16107044971) (lf 702645114753925252) (lf 702645114753925252)) (lf 16845873339) (lf 122060556402896) (lf 3227955)) (node (lf 10805829787) (lf 11806492703664705601584) (lf 136905372803241) (lf 3309923)) (node (lf 15503581351) (lf 8560262142083443753096) (lf 1085498367650955440) (lf 98966247473176)))) (node (node (node (node (lf 1409359877) (lf 109961632350236) (lf 1409359877) (lf 1409359877)) (lf 1044931881915941000) (lf 7315497029) (lf 2089207)) (node (node (lf 25840603766799) (lf 15436611648) (lf 25840603766799) (lf 25840603766799)) (lf 106114751733905) (lf 6376104027) (lf 3178761)) (node (lf 14563877013) (lf 106115557138605) (lf 1062977070778040516) (lf 3293509)) (node (lf 12953329823) (lf 1859779) (lf 139104396091621) (lf 3539313))) (node (node (node (lf 1006706695) (lf 15436333086) (lf 1006706695) (lf 1006706695)) (lf 3288703013) (lf 7449862223) (lf 13946306040904549089338)) (node (node (lf 1204243) (lf 16107724912) (lf 1204243) (lf 1204243)) (lf 1466515) (lf 14832853149) (lf 3277083)) (node (lf 120409073868947) (lf 35738356146207) (lf 1908841) (lf 3293515)) (node (lf 29139809902597) (lf 4899528711) (lf 132507192058031) (lf 3359103))) (node (node (node (lf 13745036271621) (lf 16643981347) (lf 13745036271621) (lf 13745036271621)) (lf 3288719399) (lf 12396716465226540220432) (lf 70927023824991)) (node (node (lf 1677893637) (lf 15301697636) (lf 1677893637) (lf 1677893637)) (lf 846776247694688404) (lf 14966972575) (lf 3309863)) (node (lf 121506840682645) (lf 17114325167) (lf 132506789404873) (lf 3473751)) (node (lf 810742502202318980) (lf 114912455614661) (lf 111225898279995991730552880) (lf 125353990062096))) (node (node (node (lf 110512261111941) (lf 105565196386356) (lf 110512261111941) (lf 110512261111941)) (lf 35737416622097) (lf 22817767492) (lf 70927023808625)) (node (node (lf 810733705035423876) (lf 2064491) (lf 810733705035423876) (lf 810733705035423876)) (lf 16845856923) (lf 122060287901856) (lf 3391797)) (node (lf 1318945) (lf 11806492703664571285536) (lf 9150666052579047833768) (lf 3457381)) (node (lf 26940786647049) (lf 876623) (lf 811059) (lf 109961363914776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb8231fc58b0c7d 0x8ea489c0f503a6 0xfc21a5c34b06aa 0x1ef43be49158ace) (w 0x122a48bc7950efb 0x464358869d0eb2 0x246e07082ce9233 0x14d248ec7c10eb1)) (q (w 0x19ca48fc6090c26 0x183433949218c3e 0xbd40a246078c0e 0x1ac2306c16302d6) (w 0x194a491c48d123a 0x1f043df49258c82 0x224c4928894924f 0x224c2cf8886924b))) (q (q (w 0x67c4244929911e 0xd4c11d492b9152 0x125446b43498692 0x124c3ff492d892e) (w 0x195a497c92d1016 0x1f043a649318c82 0x67c45349338eb2 0x1ef43874935908e)) (q (w 0x1a943db8738926f 0x1c00080a50802 0x29623884f6800f 0x1212352c3231261) (w 0x180249cc4891266 0x19b23d0c69d0f42 0xcb432b493b8d02 0x1eb4380493d8c82)))) (q (q (q (w 0x24fe3de874e8e03 0x1ffc400856f1015 0x24de49b86fe9283 0x121c36287ad0ea1) (w 0x125444d415d82ba 0x1b1624a88da890f 0x19523a8c4951075 0x238411d49438c82)) (q (w 0x1c324a2c1cd03aa 0x1edc35e49478f82 0x1c4438082d48d7b 0x73411d470186ea) (w 0x252e14b823a9293 0x14024a6c2a1071d 0x186c31a494f88e2 0x254e2cf865a92a3))) (q (q (w 0x1cfa4aac1d5043d 0x8b420086ef0ede 0x25662e1823a92af 0x12224adc61b0c65) (w 0xa841c3443d887a 0x257e2e185f092bb 0x195a4b0c3230cad 0x1a5c37849638606)) (q (w 0x17fc28c46f1845a 0x259e197865692cb 0xfd24b4c6450475 0x8ea4b5c3f30846) (w 0x1ef437f496d8496 0x230e461801a92df 0x25c626485a50cb5 0x25ce3aa87730e09))))) (q (q (q (q (w 0x25de242897585a2 0x25e63bf879b0ea5 0x20024bdc519090a 0xb6a4bec8090a82) (w 0xd6c11d497f865e 0x1efe4a387be9303 0x1d524c1c93706fd 0x185c31847558ee6)) (q (w 0x261e0d5887e930b 0x1eaa4c4c5950cb5 0x189c3d5c7110f5a 0x1ea24c6c37d1317) (w 0x2646242898f927e 0x167c2f849938c52 0x1bbe377822c932b 0x8724cbc6170c65))) (q (q (w 0x259a4ccc56703e6 0x11342e8499b898e 0x267e21585ee933b 0x112c25484290825) (w 0x87a4d0c4ff0a02 0x17e24d1c297039a 0x12324d2c5a70532 0x6a34ec69d0eb2)) (q (w 0xadc4bf48399072 0x41c080801a92ff 0x15e4150821c934f 0x269e46589a69353) (w 0x26ae0d08329071d 0x704143898305a9 0x26b607781249307 0x1f144d7c7ad0eb9)))) (q (q (q (w 0x26ce32086729363 0x1a324dac0690f99 0x26de00686ed0f4a 0x16bc1278255043d) (w 0x26ee196823a9373 0x26ea372c7ad0dc9 0x252416e49bb8636 0x26f63d2873a9293)) (q (w 0x1cba4dfc2b705b9 0x147a4e0c74f0f7a 0x16a429049c38b52 0xc74198823a938b) (w 0x1a5634b8694938f 0x1a5e34c874f08fd 0x185234cc2510475 0xe8428f474f857a))) (q (q (w 0x1d824e5c47f1393 0x3b44bf47618ee6 0x273e0e08202939b 0x3d44bf49d18a8a) (w 0x27561a3838893a7 0x275e44e83a51135 0x2766167893706f1 0x276e2fb824f0bdd)) (q (w 0x8ea4eec5ef0b62 0x1dcc39a49df8c92 0x1aea4f0c6e90e6b 0xc941a446bb8d36) (w 0x278e0c9838f071a 0x205a4f2c3a508fd 0x1a3400649e781ba 0x1acc08d468d8d1e)))))) (q (q (q (q (q (w 0x1ac2a583d88d1f 0x22141d2888693d3 0x27b615b82d893d7 0x1baa4f7c2b71119) (w 0x7b411d46eb8d36 0x1a6e34d870693e3 0x148a383c9b70459 0x27ce0dc89b78742)) (q (w 0x21b2116c6ed0459 0x152c47146ed83e2 0x1cee39d840093eb 0x8ea4fbc3130475) (w 0x252218cc32b0632 0x25262c9860f05ee 0x1aca3ccc79b0f31 0x1cba37fc6ff0f7a))) (q (q (w 0xa1c4e849f98efa 0x27f606e882893f7 0xb6a4ffc03505b5 0x3841684a0184a2) (w 0x1cce3cd87329407 0x12124f3c0e113cd 0x2440b54a059382 0x28262d58520940f)) (q (w 0x1aca505c5fd0cd9 0x283e2428a0d927e 0x1a1e34486870019 0x1adc344c79b0dcd) (w 0x28461a886748dcf 0x4524efc59313bd 0x280a509c483141a 0x11fa50ac1b1036a)))) (q (q (q (w 0x1eb435a4a178742 0x286608a86b58e22 0x19d250dc2bd0601 0x251c3ac4a1d8c82) (w 0x287e0f88866928f 0xbf617f82fd0c29 0x27da17fc0870249 0x94419a49f7863e)) (q (w 0x288e066847a9443 0x18c2512c4930c5d 0x14be2978a278c32 0xdfa514c6190c5d) (w 0xd0c3364a199432 0x17fc28b4a2b89aa 0x1b9c08d4a2d85a2 0x28be0358551040e))) (q (q (w 0x28c62a8806b040d 0x164445d8a230c29 0xb62511c5930822 0x180c30486550a3a) (w 0x3da519c6370c66 0x16ac1a54a35818a 0x190419186550712 0x183c12582d8946f)) (q (w 0x255a51cc24f0caa 0x44a095c12b025a 0x1574318412d941a 0x141c29c4a3b8c32) (w 0x43251ec6190aae 0xf7251fc011001e 0x4b424249c19382 0x27b2520c18101ba))))) (q (q (q (q (w 0x290e15b89ff93fe 0xb82522c3a50909 0x17e2523c38f0496 0x243a295c5f50a56) (w 0x24cc2414a4989aa 0x1943ee4933891a 0x24044fb4a4b80d6 0xc9411d4a4d8646)) (q (w 0x16ec4474a4f862a 0x294e270867694a3 0x121252ac3a10a49 0x26ec45449d793ae) (w 0xae40f082d894af 0xd446142318462 0xadc16d89ed018a 0x296e22685ce94b3))) (q (q (w 0x18d252ec5070a69 0xf2252fc4930ac6 0x1e5a1e4c39b0926 0x1e4c2ef47978f5a) (w 0x49401782dc8f27 0x245c2ed4a6181e6 0xe3c1a68a4e94c7 0x293c4ea4a65871a)) (q (w 0x299414e82930476 0x130c234850094cf 0x29ae4bc851494d3 0x1212536c5950ca9) (w 0x13fa537c3cd13d6 0x1f44d64a7188ca 0x27e04f812a94e7 0x29d648884d51091)))) (q (q (q (w 0x18d23bfc79b0efd 0x288231ac6190aae 0x288616e82db05e2 0xe32398c7970e61) (w 0x2a413b479784d2 0x29e630782da94ef 0x121425a80d10cae 0x29b428d4a7b88fe)) (q (w 0xb8416d81b90c1e 0xd3414e823a94db 0x29f61c4838f068e 0x1e9a53fc1f705d1) (w 0x18942468a81923a 0x2a161a3823a9507 0x1232543c1370601 0xd4417449b19362))) (q (q (w 0x16cc2994a898c3e 0x263e4c784829517 0x154c4674a8d8c4a 0x2a462cf8654951f) (w 0x25b2549c6551201 0xb8415c896d84d6 0x2a0a54ac38f05b6 0x184c16c4a9789aa)) (q (w 0x2a6e30e85389533 0xb7254ec45907b9 0x9b41c64a9f8c26 0xe3413686749543) (w 0x109c2804aa38696 0x2a9e23885f6954b 0xf7234ac6950019 0xa4c4fb4aa980d2))))))) (q (q (q (q (q (q (w 0xd343cb82e89557 0x41454b88428f2f 0x153c2a488e2955b 0x41453a8a82955f) (w 0xe341a689f69563 0xd7c4c049f7871e 0x2ace0ee82dc9303 0x121423f814b02e5)) (q (w 0x1f043d6874d0d92 0xe9424687590eba 0x1d7613882e88eb3 0x187c320835f0cea) (w 0x2ad63df866e8f5b 0xb72398c73107b5 0x1ea43124a019402 0x281650283d8956f))) (q (q (w 0x1c5255cc2f70c29 0x26c451547158e2e 0xaa255dc4d51363 0xa244044abd8496) (w 0x1eb44dd4abf8f9a 0x277c33a4ac1856e 0x23bc14487e09587 0x11c42af83f4958b)) (q (w 0x295e4518a56958f 0x2b2647182890fbd 0x2b2e0cf83490719 0x1f32566c04d05d1) (w 0x19fc54b4acf88b2 0xc9c18b823a952f 0x2a2e1dd8a8a95a3 0xcde1178235066d)))) (q (q (q (w 0x2b4e568826d1439 0x1b2a56ac60f0ce9 0xf1456346cb8e2e 0x18a43d5837c958f) (w 0x19dc2e189de95af 0x26f438d4ad98cf6 0x242a38dc3ad0802 0x24224dec6810d0a)) (q (w 0x153c46a4adb8d0a 0x2aac53e4add8aa6 0xa741c749f793ee 0x182c2924aab863e) (w 0x163432a4adf8ca6 0xe2416d8a950c1e 0x19fc4884a958646 0x19e4301867a95c3))) (q (q (w 0x23641d288e68cf3 0xcc12981e08cf7 0x17462c785d095c7 0x17321e5c39b0795) (w 0xe7c28445cd8b1e 0xf1e1cd83c68a13 0xee223dc39d08f5 0xe641db43b98732)) (q (w 0x173e2c785ce876f 0x16ba2d6c58d0b59 0x16342d845af8b1a 0x26762c7899c8b63) (w 0x296a572c61b0c61 0x16142ce4a5b8b1e 0x166e2c2859a8b3b 0xad20f3c1b303cd))))) (q (q (q (q (w 0xe4c1d642b5836a 0xf061ca83c0875b 0x16e20e4c1b10391 0x162428245b98b0e) (w 0x72e0d881ca8a0b 0x297a4ccc0771331 0xcb451c4ae78c32 0x26861cc89a09473)) (q (w 0x10f24dcc58d1371 0x1a4c006443d89a2 0x1a2e345800c8d27 0x30a006c6910019) (w 0x1ab406146918d56 0x30e35780c28d57 0x99a356c6f304cd 0x1bdc15a42678dea))) (q (q (w 0x1bce37c82b48d5f 0xbba15ac6fb0569 0x1cdc20042ef8e12 0x1bde39c84008deb) (w 0x100237cc73d0801 0x1d0420046fb8e7e 0x110e3a184428803 0x1412384c7750a09)) (q (w 0x1ddc28247378ef2 0x18063d186008a0b 0x18fa39cc7b90c7d 0x1f04348463f8f76) (w 0x1ab63e086ac8d23 0xbba221c7c10885 0x1ef430042ef8f7a 0x1a9e3cd86a68c03)))) (q (q (q (w 0x1ae2133c79b04cd 0x1dcc35546b98ee6 0x1b1e38b86c68d57 0x30a354c7170d51) (w 0x1ed439140c38e2e 0x1bd63da86f48e2f 0x1a2a391c7b70f09 0x1edc37b468b8f6e)) (q (w 0x1b4e3d286d28def 0x1c9a36ec7a50db9 0x1e9435747278f4a 0x1c263d287088d5f) (w 0x1c7236ac78f0da9 0x1e3c394471d8f1e 0x363c7800c8e53 0x1b0237cc78f0df1))) (q (q (w 0x1dbc36646c18ede 0x1c7e3b7871e8d9b 0x1da239ec76f0e91 0x1dbc349473f8ede) (w 0x1bee3b786fa8d27 0x1b0a36cc70b0db1 0x1c2c37046c38e16 0x1a8e38586a28dc3)) (q (w 0x6a367c70b0d9d 0x102400d470b9176 0xe761ce801a8813 0x6a1ccc3990035) (w 0xe4400d474190a6 0xe6e1cd801a8723 0x6a1cfc39f0035 0x21ac00d440f881e)))))) (q (q (q (q (q (w 0x1d26459801a8e87 0x6a3b4c8af0035 0x231c00d476f9132 0x1dd6465801a8ee7) (w 0x6a3bbc8bf0035 0x1ff400d4779916e 0x1e3e441801a8f0b 0x6a3cdc7db0035)) (q (w 0x64209401b903a 0x4e00984128033 0x1cda00bc0170825 0x6dc2824413836e) (w 0x1c260db87088a0b 0x28b239bc38115a5 0x4043b747a38382 0x262c1bf47a5820e))) (q (q (w 0x1ede0e0851a8f6b 0x1ee60e089650599 0x233203ac075158d 0x1c1a3ddc5530a92) (w 0x6fc383c2b30562 0x7823dec2d5059e 0x1f0616e8a01005e 0x1ee64b7877d0f71)) (q (w 0x4c00b80191185 0xecc1fb47db91fa 0xe623fec56b08e2 0x230a40ec1070202) (w 0x14e2429c1070202 0x220e0f8886b8c42 0x17e432282990665 0x15b42cf865b0ca6)))) (q (q (q (w 0x22be51082e89133 0x22ce26c84dd002d 0x22de2d682590cad 0x78a156c26b0559) (w 0x159c4cc821b0496 0xcd416d48bb83e6 0x22fe30786491402 0x18a43d5c7ab06f1)) (q (w 0x1ed2463c6810686 0x264431548cb861a 0x189a4c5c0e512cb 0x1a041a187ab8f56) (w 0x11c42bc83f49323 0x231e18688c6945b 0x1614120841f12ad 0x17c2563c5170a32))) (q (q (w 0x133c37d4ad38b76 0xe9446d4ae989a6 0xa2c4c64aeb91d2 0x74c16e498d8d0a) (w 0x221a577c2b715db 0x242a578c88f0a82 0x23a2579c8e90a82 0x20ea57ac8db0a8e)) (q (w 0x233257bc83d0a8e 0x244257cc5410a9a 0x15044844afb8d02 0x15044774afd91ce) (w 0x22de45b865295ff 0x2c064428547110d 0x2c0e473854711b1 0x1a4615981290d21))))) (q (q (q (q (w 0x86c174835b12d9 0x16ec2b0891f043a 0x5d2582c1f10c3e 0x5d40508173013e) (w 0x41c080878e813f 0x16ec0f885348143 0x2c1e30f856d0a0e 0x2b4439b83550719)) (q (w 0xa4414d8a8486ab 0xe3239bc38f0712 0x2b441488b09869a 0xd541c44b0b8e6e) (w 0x14f42d9866a86ab 0xb62586c60b0c72 0x8c611882b9006a 0xe2451c826b0476))) (q (q (w 0x5aa587ca95071e 0x2c4e1708b1195c6 0x120258ac0dd0901 0x16b258bc11b141a) (w 0x195c16c842d04aa 0x2c6630186090caa 0x25a258dc93f0909 0x25a632d8657049e)) (q (w 0x2c3a58ec6410ced 0x9540f04b0f8646 0x183c16c82db006a 0xb6a58fc65b0cae) (w 0x8ea118c2b90462 0x2f2148c29b0522 0x176a14dc20900a6 0x80a590c5850b0e)))) (q (q (q (w 0x1e7a591c1b30362 0xa443f44b258d76 0x1e242ce429191fa 0x1a243d74b278df6) (w 0x2cae06884849653 0x2cb62a7854511c9 0x212a597c4b51311 0x16b2598c34f06a2)) (q (w 0x177a599c655085a 0x191432b4b358b66 0x5c00c876e966f 0x144c2f04b398026) (w 0x1ac1d283dc9677 0x4c00b8774967b 0x1e405e4b3f920a 0x12d424140798122))) (q (q (w 0x2d061a783848123 0x215a1a2c3450cd9 0x2d0e0d881b70a2e 0x19aa5a2c1b913d9) (w 0x11fa5a3c26104c6 0x161c3354b498726 0xadc16f4b4b8b16 0x1bd43c1859a969b)) (q (w 0xadc16d4b4f8b0a 0x29de1ae8a7696a3 0x26ea5a9c3611639 0x162428b4b5583ee) (w 0x24145aa88f496af 0x6cc0d8820496ab 0x2d6e0dc8b4c96b3 0x2d7619183211059)))))))) (q (q (q (q (q (q (q (w 0x1eca5afc32316a1 0x16ec2fb4b618d76 0x2d96035820496c7 0x146a5b3c32313d9) (w 0x1a325b4c41d0842 0xd225b5c73b01a6 0x183c32b4b6d8b4e 0x2dc61918b6f85be)) (q (w 0x24ee19e863d1275 0x14525b9cb5d05c1 0x16543294b758842 0x2de603583da96ef) (w 0xe625abc58516ad 0x1ac08d4b7b8072 0x2dfe2d381e096fb 0x4c00c80170e91))) (q (q (w 0x70c03182089703 0x1a243d7862c8387 0x46c37382089707 0x2ce64518b38970b) (w 0x14525c3c4170d2d 0x19aa5c4c5850b12 0x17044d94b8b8c7a 0xcb42d38942971b)) (q (w 0x2e46118823a971f 0x2db61c58b6d0bf1 0x2e4e13d82830ddd 0x14d25cac32f1699) (w 0xe1a5cbc5bf03ee 0x260433b4b99869a 0x2e425cdc641171e 0x1ad408d4b919376)))) (q (q (q (w 0x2ad655a837c973b 0xa74149834b1585 0x2e8632187da973f 0xa9423a819b16d9) (w 0x14cc138823a8337 0x169c30586450a72 0x1f6a5b6c65b0cae 0x25c43ed4ba38b7a)) (q (w 0x2e9e3228654974b 0x274c19781e113d9 0x27b452181e09753 0x2eb62df853a9757) (w 0x8ec4dd85a70ca9 0x2ec600b8b7a975f 0x2cfe4828019167d 0x8ea4fac55113e9))) (q (q (w 0x2412149c29d0526 0x2ece2c785930ce6 0x3da5dacb8f0695 0x5c3bb4bb782be) (w 0xfca5dcc8f90032 0x14224b5c96b0772 0xc41f645098b22 0x9cc2e643f587ea)) (q (w 0x2ef65608baa9777 0x27b253fc35d14fd 0x2ef432a8bbf84aa 0x18ba5dec6411582) (w 0x2dfc16c4bc18c2e 0x180c304865513fe 0x2f0e22485ce96ff 0xba25e2c1b905b9))))) (q (q (q (q (w 0x22b25e3c1e906be 0x2f261ca839307ae 0x18a25e5c1e905d1 0x37c2404bcd8f52) (w 0x14bc29a44818756 0xf1a297c6170a66 0x11ea5e7c04f0896 0xac04c4bd1819a)) (q (w 0xae05480b90176 0x26626f846109fd 0x2e603e80f30249 0x291e1a5831f148d) (w 0x194a5e9c61f1439 0x13543ac4bd58b3e 0x2f6623d861497af 0x24745edc4cb0911))) (q (q (w 0x60c1a18bd697bb 0x2f8624b895a97bf 0xd561a8861f06a9 0xc5c56882931611) (w 0x16ec5cf4be394fa 0x125c4cb4b9f8c3a 0x2f960098742932f 0x2f9e437854110ed)) (q (w 0x2b441c385e71285 0x7ea5f4ca1d0b86 0x14c602882710a62 0x293a5f5c69d0e99) (w 0x2f92551c3251546 0x2c625f2c019002e 0x2a7c2914b1996fe 0x1a1c38c83ac96ff)))) (q (q (q (w 0xb7450081e097db 0x2fc65af887a97df 0x21da5f9c5ab0cb1 0x141c2904bf58a9a) (w 0x2fe62b4863097ef 0x1d0a3aec2730eb9 0x28f25fdc1090216 0x186c5664bfd83f2)) (q (w 0x2b0432b4acd856e 0xe9458a4bff8c82 0x172456a8a88962b 0x1340fd4ad583ee) (w 0x314026874283f7 0x155c318404d85d2 0x110a601c6191803 0x24742da83bd087a))) (q (q (w 0x19e41368a4e887b 0x278c0c983570712 0x110e30b8b1c8327 0x19e433b875d13bd) (w 0xe944bd49e39302 0x27b41a3896c980b 0x302623885f8980f 0xe3a0a6c14d02e5)) (q (w 0x29ac2424c0b92d2 0x2c2e0d68b0a94d7 0x1952606c0d11401 0x5ec0b14c0f9376) (w 0x11c427f416382f2 0x5ee24f848282f3 0x264a540ca810c51 0x2a12608c39301c2)))))) (q (q (q (q (q (w 0x1852542c3871732 0x6ac27d4c138a0e 0x26b603d89ac982b 0x13f260bc0db0229) (w 0x3842424c1988a6 0x30764b982ce9837 0x247460fc7a70c55 0x308e23b84fc9843)) (q (w 0x171c612c3c30a65 0x7541704c278c3a 0x18742dd86729853 0x25604a860c9857) (w 0x19e2306c4650025 0x6417c85c109ba 0x131c26181410286 0x6400983908283))) (q (q (w 0xb3a616c4650287 0xca432d4c2f81ca 0x30ce24a88ac9863 0x24c2616c46d1859) (w 0x1ea43154c3595a2 0x19041938654986f 0x19044cd4c398b56 0x19041b18a529877)) (q (w 0x1a6c3c043638c2e 0x30f60d583888f03 0x30b261fc5631451 0x125c31b4c2d9172) (w 0x310e0ca84fa9883 0x19da60dc3931835 0x2eee30b86731776 0xe12622c0730439)))) (q (q (q (w 0x7cc54d4c478692 0x13f254dc3c50a0e 0x9b42f74c4988e2 0xe4c50781149897) (w 0x31363208bd4941f 0x1194616c0171859 0x194c280864308da 0x50a627c8b90b3e)) (q (w 0x167c5d34143802e 0x119445c8c2c974f 0x16ec2f74c2d884a 0x50e45c814298a3) (w 0x16ba3fec07d0ff9 0x141c2914c5384b6 0x315e0d58a9498ab 0x121261bc93f186d))) (q (q (w 0x6642734c1d983a 0x316e25e88b698b3 0x177a62ec24b1411 0x283408b4c5f850e) (w 0x31861978952941b 0x17ba631c1b90a4d 0x11c41fb4c658b82 0x31a6540848e98cf)) (q (w 0xe4c5954c6b872a 0x31be0f8821a98db 0x154c43488b503ae 0x31ce0d5835498e3) (w 0x19fc44b88c9118a 0x231263ac8b90d0a 0x50a63bc8b917c6 0x130c25e8c2d18ca))))) (q (q (q (q (w 0x2324462859f189e 0x22f463b88970d02 0x13ac4f1414398ea 0x147c32982510c26) (w 0x19042cf8a910a4e 0x1a0446488c50c3e 0x22f40a181ab112e 0x50e63588b918ea)) (q (w 0x50e0a189511181 0x13ae1ca8c21091d 0x2f8446081430a7e 0x30b619c83768287) (w 0x18ac29f8c711865 0x123c48e87a70246 0x41c0808391072a 0x48c24b88c08247))) (q (q (w 0x31d445e41238286 0x2dda0a1c1ab18ee 0xfda1c8c515096a 0x22b44348471010e) (w 0x15042a38549117a 0x2f8446081231162 0x23042758b778a7e 0x68c27e4c4f97c2)) (q (w 0x39426584531036 0x12142448bc9096a 0x24fc48e87351692 0xe543d487a70f62) (w 0x125445685470726 0x22c45f088c1189e 0x22b42a3862b0246 0x2f844608c4f092a)))) (q (q (q (w 0xc025a4c1231162 0x260449884d90282 0x2e3c5608b9b175e 0x187c32081050f5a) (w 0x231445e86811192 0x22e40a18c75112e 0x220415b8be11182 0x2f1428c41419692)) (q (w 0xe4c49f877d18da 0xadc09188b1072e 0x230455b8b491102 0x2dda0a0c14117c2) (w 0x48c45885471866 0x48e0a08be11182 0x12220a0c183118d 0x2074091414389aa))) (q (q (w 0x22b463884ea918f 0x48c46380310766 0x2302463cbe11182 0x231c29f8be109d6) (w 0x3944df8880918f 0x68c49f881b090a 0xdc24781250eb6 0x40440e8b7b0062)) (q (w 0x48c1c98395020e 0x151c2754031892a 0x22c45f088c1115a 0x2e32018c8c70062) (w 0x1b740f3412389ba 0xc460887fa903b 0x2ade0ea89be918f 0xee25a4c3211035))))))) (q (q (q (q (q (q (w 0xfd61f683f50856 0x187c14c89811585 0x2dde13685ce9587 0x2e360ea82b905b1) (w 0x17c24a5c28d1295 0x196c4e385bf051e 0x7b4147821c975f 0x304631082e89793)) (q (w 0x14ca619c0370771 0x127c2004c4f8c3a 0x18843a74c658842 0x16ec30e853a8e9f) (w 0x31b601c81de98d7 0x1484638c51f04a2 0x31de197881898eb 0x1a5263cc5071105))) (q (q (w 0x1e1263dc0d901ce 0x201c00980170032 0x26ec5f9823a98fb 0x23ba5f9c35d06b2) (w 0x26045e94c7f8a9a 0x964178823a97a7 0x2ee2640c6570ca6 0x305a5dcc8f90026)) (q (w 0xb410a4c178302 0x1c1c1674c83806a 0x2a06540848c8e0f 0x195263cc55b18f1) (w 0x1e5a642c60b0652 0xe245278aa30c1e 0xf02551c61f06a2 0x155c42c4c87886a)))) (q (q (q (w 0x322e26a8a809913 0x2d8608a8b610c55 0x1d02646c4b51265 0x26ec52182db018a) (w 0x216c56682e903d2 0x2162647c61b056e 0x12410e8c918aca 0x186c64886309927)) (q (w 0x32560798ab29923 0xadc08381010e82 0x14fc52e8858992f 0xdf438886e51646) (w 0xa1c64b87f3030a 0x186c5fc885d0d06 0x124c5eb88548dcb 0x2ea440981830c66))) (q (q (w 0x324442686e510ae 0xd7c428883110c6 0xd343ae835d04de 0xce430d82b7045e) (w 0xd9464882308dcb 0x3143a0810b06ce 0x26ec52182b705b6 0x1c4632e885b0dca)) (q (w 0x3dc649815f163d 0x1c444288c07071e 0x3143a0810705ca 0x26ec52182b705b6) (w 0x2ef2388c85b0dca 0x26ec16c8981039a 0x2ea615b885b0dca 0x1c465d4871110c5))))) (q (q (q (q (w 0x76411d82fb1335 0x216c37289bb05b2 0x3da5d4c711056e 0x2f8442c8c13018e) (w 0x76411d82fb1752 0x290c16d82d90e22 0xadc42d86e51376 0x7dc42c42fb8c36)) (q (w 0x1c4624986328dcb 0x1b9c08c4ba98c36 0x323c426806b16b2 0x2154572853f05f6) (w 0x1fcc373c18b1752 0x25fc428881317c2 0x1b9c4284b5996be 0x290c4e983231026))) (q (q (w 0x31408f87410fe6 0xbec566863316b2 0x93410a42fb8c36 0x2d661268c828dcf) (w 0x120a5ebc34d1795 0xbec4304c0d981a 0x304e2ac885885f7 0x6dc0d883a50a31)) (q (w 0x6c40d98b64991f 0x21342ad885896cb 0x14fc609885516ca 0xba2609c7b30dd6) (w 0xb74500820d1302 0x324e30f82b710b6 0x3cc64cc1070e81 0x1a82649cc9301d6)))) (q (q (q (w 0x107c037859b0e46 0x215c5a18519191e 0x2e3c5488b9080df 0xadc42d8ac10f5a) (w 0xa2459147238c82 0x7341088a848513 0x21845b3832310b6 0x2f8c0d587f28423)) (q (w 0xa24102885d00ca 0x2c2c3e981b10366 0x1ebc315428990b6 0x84442682890d12) (w 0x218429f82fb10be 0x189e29f86268423 0x2d9442a855f10b1 0x2a163d986eb0a7e))) (q (q (w 0x6c4005800500dd 0x2162005c223036e 0xa14542800b0aaa 0x1bac3be8b23040a) (w 0x1a0431387b30f52 0x6cc2e9872310c6 0x14fc17d885f0362 0x7f4108885110c2)) (q (w 0xbec313885e8017 0x1a1459186890f5e 0x217c005885d050e 0x844428853f05f6) (w 0xbec315885e8017 0x323c42a406f8a7e 0x14fc647422390ae 0x304c42b87a90efa)))))) (q (q (q (q (q (w 0x159c42c406f80de 0x2c426806f10aa 0x189e0798aee80df 0x3262391c62110b1) (w 0x1bc3f9862701d6 0x2642542c00b109a 0x188453f88310306 0x204c18189bb10b2)) (q (w 0x218c542897f05b6 0x213403787f31926 0x217c15b885b0016 0x2144430853f05f6) (w 0x4043a0400b8422 0x2d7c430406f820e 0x3cc3a0421190a2 0xb410d499181d6))) (q (q (w 0x1a04645402d83a6 0x2e464288863150b 0xb5c0e68c071302 0x42c10d821d1062) (w 0xb9401687410092 0x2c17d885f10b6 0x167c4304c13818a 0xba40f88858991f)) (q (w 0x17ca609c2b71826 0x26ec43045f388e2 0x9ac10b4c9390b6 0x304e3918c129933) (w 0x1d0264dc54710a9 0xb740e981090216 0x4323a0cc13056e 0xb6a064c1ef0192)))) (q (q (q (w 0x2f1c60982b71926 0x20c454288630c3e 0xbec42f82b70e82 0x2e423a0cc130422) (w 0xba25c8c34d06be 0x4144188b910dca 0xadc17d885f0fe6 0x7dc52e4bc78e46)) (q (w 0x29dc5c8883094bb 0x1f4c372875d05d2 0x2c8c102827900ca 0x6cc31587b30dd6) (w 0x1d0442682b70362 0xbec42f8723178e 0x216452e88568dcb 0x1c8c3ae86e50a92))) (q (q (w 0x2c17d885f056e 0x2d92372c741109a 0x76411d47239706 0x26ec2cf8ba70a42) (w 0x2174372800b10b6 0x152442b85070a9e 0x213417d885f10b2 0x2ea5c1c8610e82)) (q (w 0x21625c8c4770352 0x2a1442e886315a6 0x16541088279050e 0x215c41889910a2e) (w 0x6c464b8105020e 0x1ea43be800b036e 0x18b43d986eb1646 0x21345c182fb10be))))) (q (q (q (q (w 0xa2443042118e82 0x1ecc3758741109a 0x2e0c17d885f0c5a 0x217423a85f89063) (w 0x2c4188851050e 0x1c8c42a8b2304f2 0x8443f980650fa6 0x18b43d986eb040a)) (q (w 0x21345c181b10366 0x2e17d885f0e82 0xa1c42e8c8f1685 0x2c2ca883110a2) (w 0x1bac59187a90efa 0xbec42f862d0f66 0x2e3a0884d1706 0x120a0d9c6e51925))) (q (q (w 0x27fc0374211986e 0x28d2037c1b3056e 0x27fc16d86411336 0x46a23ac2b70366) (w 0x5fc3e986b900ca 0xa2453e8b0b0dd2 0x1a0433f885110ba 0xb6c068847510c6)) (q (w 0x2c5c182b710b6 0x1d0442687f30366 0x1bc43082fb10be 0x130c0ee83b68017) (w 0x254c2cf85210a3e 0x764504406f8a0e 0xa2624b86328367 0x287217dc1970711)))) (q (q (q (w 0x1b962dd84758c3a 0xeda374c26d123d 0x187433b47238856 0x1f4e0f68bac8e83) (w 0x2e320cbc197188d 0x2d9442648318626 0x14ba48fc8590aca 0x157442c49918b76)) (q (w 0x2e0e1dd8c7896cb 0x16ec1af8ac30bed 0x1232561c85b0dca 0x11c456188630cbe) (w 0x150442a885910ba 0x1e8448e88610a8e 0x14fc31481b7036a 0x28544b787a90c56))) (q (q (w 0x1ce232fc00b109e 0x153433f83ad0e3a 0x215c329859f10ba 0x18e44308229000a) (w 0x197c2a4884c800b 0x1ea4314862b000a 0x12d420e84a112de 0x3842418485142a)) (q (w 0x213c0db81b50f42 0x12d450b42298016 0x167c28386530a3e 0x153c42b885d10b2) (w 0x204a32fc53f0a92 0xdbc07288511356 0x2c8c16682d104f2 0x18ac3d986eb0d36))))))))) (q (q (q (q (q (q (q (q (w 0x18e443081b10cbe 0x213c0db81b50f42 0xdbe11487f30016 0x26ac0d089d51295) (w 0x26245a1465f90b6 0x1a1442e8a91098e 0x394409865f10a2 0x1df416682d10606)) (q (w 0x18ac3d987a90d36 0x213c43081b1036a 0xca432f471d8016 0x253e24a894e8e73) (w 0x15044c4c85510ba 0x107425080050a8e 0x3942418485096a 0x213c0d587391026))) (q (q (w 0x319a39cc8610016 0x151c42a8087092a 0x107425083a1000a 0x14fc2418485096a) (w 0x215c2cf8bae800b 0x253c42a854710b2 0x39440981a3098e 0x2144342885d000a)) (q (w 0x213438e853f0e72 0x18e4430885b06de 0x213c0db81b50f42 0x1611487f30016) (w 0x131c24180e51025 0x8a6005884f096a 0x16b21b7c3290711 0xb32250c43104b6)))) (q (q (q (w 0x18a43d9869b12c6 0x2c42781b1036a 0xbfe24a82fe8b5b 0x18e443082290b59) (w 0x140db81b50f42 0x154c4c4400590be 0xbe44a545ad8a9e 0x16b442689ab0712)) (q (w 0x216c0d0822902ca 0x215c4a78c9a8b5b 0x190454882290346 0x1a04342886310ba) (w 0x3442d688508453 0x39418188130452 0xb44166862b0fe6 0x1bf43d38629142a))) (q (q (w 0x21840d881b5000a 0x1642f800b109e 0x152442e8a9110ad 0x326c42b42298a9e) (w 0x217454881a305fe 0x213432f88510d0a 0x39418188130452 0xb3431587f301a2)) (q (w 0x6c40da8a1505a2 0x18e4314800b109e 0x24fc34d87a10f52 0x217c00287570e9a) (w 0x1643081b7036a 0x124c3f9891f10a9 0xb4c381868917c2 0xc0c194881301ca))))) (q (q (q (q (w 0x2c42781b1036a 0x8a629f861b0c66 0x21642b185570445 0x6d431c87a10ef6) (w 0x120dbc53f036e 0x25e44f242239912 0x14fc11188571686 0x2d0c3c08a148447)) (q (w 0x215424c856f0fe6 0x18cc005884f0446 0x165429f80050c36 0x6dc32b8655096a) (w 0x1430d86310452 0x131c32b422390c2 0x16b657280048453 0x19542ca8c891685))) (q (q (w 0x25bc3be82cd0606 0xa1c0db8b230dc6 0x16b429f8b6510ba 0x88c4288c91109a) (w 0x2c42781b1036a 0x1402002c861000a 0x188452e400b888e 0x6d615e8a868363)) (q (w 0x26420dbc9730905 0xeec1f942238aba 0x111e03d8124859b 0x196a2d6c303165d) (w 0x11b42fc465f8b4e 0xc43fd471d8b4a 0x14161cb85048063 0x104a384c3970e11)))) (q (q (q (w 0x10c46294413872e 0x1ce62148c328863 0x1d23bdcc1b0061 0x188453f4075892a) (w 0x1fce24a87fc8f03 0x31923fdc5611791 0x15843e947fd8b0a 0x35606a86908fa7)) (q (w 0x22ea348c641117d 0x152c59e4813801e 0x213e2c28b26909b 0x2b52428c61f1735) (w 0x283c01848558c42 0x21660d08aa290af 0x10f242dc6031619 0x187c4f1443d89a2))) (q (q (w 0x217e2b08bae90bb 0x3e607c801101fd 0x3fe29b86050a75 0x2e1a29bc0771025) (w 0xd7c42a453b8832 0x10f622a843c9027 0x21561f9803712d5 0x1fa2430c54911b9)) (q (w 0x230a431c879010a 0x2d9a45dc87900ee 0x545db48bf839a 0x131c6304015801e) (w 0x258e00c8bb0923f 0x1ffa4b5ca8f10e1 0x5aa4c4ca4b136a 0xb42250c65b0942)))))) (q (q (q (q (q (w 0x270423f4991838e 0x2fb24e0c3a5136b 0x25cc16a49d5800a 0x12d4181848312e7) (w 0x5124f1c6530caa 0x5a40b58011032a 0x20620b4cae303c2 0x13044b34a0f898e)) (q (w 0x10ac32d4a158c86 0x297630c889e942f 0x2b9253fc4730a01 0x11c424d4a878aee) (w 0x2d4a547c4fb09fa 0x248c08a4aa38c3e 0x1a4c2db86ee9587 0x17f415982b10cd2))) (q (q (w 0x142cc851305a2 0x2c3607987a495ab 0x2e02570cae11211 0x187c30a4b2391c2) (w 0xcb432d4b278c82 0x130c5914b3d8b4e 0x320456c4b43897a 0x13644d985c304b2)) (q (w 0x24c432985a51646 0x190447081231686 0x2d9637d850496a7 0x2e0619484c70941) (w 0x20345c3c1051091 0x2eb62a4887c9737 0x2ebe37b876d09ad 0x12325d8c23f0395)))) (q (q (q (w 0x151c46a4bb79842 0x1e6a57ccaf911c6 0x1f9400b80130032 0x2e00584fa8f37) (w 0x13f25e3c4c70cb1 0x177a5e4c46d098a 0x13f25f6c25f04ca 0x294a609c46109ba)) (q (w 0x1df43d1435786ae 0x18ac3d987a90d36 0x9044274c1b81c2 0x255a120c5d90bbe) (w 0x146428b841f0b32 0x13343344c21800a 0x133c2464c338c76 0x314e39583c0988f))) (q (q (w 0x1426684d112ad 0x246e158891a98c3 0x319623784670025 0x322645b85ab0ca5) (w 0x4aa647c1850231 0x143de412b800a 0x2b1e0028ac68f7b 0x32343c0050d0d)) (q (w 0x14345400d800a 0x1a5600286948d17 0x1a4a346c0050d19 0x143774693800a) (w 0x27e002809e8ddf 0x8b2378c0050de1 0x144ab422d800a 0x2e4e0028b9292af))))) (q (q (q (q (w 0x1c1a5b5c00516d5 0x1463d4707800a 0x15942b888dc800b 0x3a407788c298f7) (w 0x31bc03d885281d3 0x15dc2b288ee9923 0x7c42ad85349927 0x21c10f4c978a0e)) (q (w 0x3276268866e9937 0x327e30b861911e9 0x32862d2846b0bdd 0x200a651c6950801) (w 0x32964038bb50dca 0x2c742e384a918f9 0x1a94216861d143a 0x329e40183231286))) (q (q (w 0x842654c4dd18f9 0x182416f8cab81a2 0x12f465489b2995b 0x1a9421684b5195a) (w 0x1504191894304aa 0x30e44008ca51012 0x32964038ca70696 0x26cc31984ed071d)) (q (w 0x93c652880b0c2e 0x250c4038ca70696 0x171c4014ca58646 0x250c352842d18fa) (w 0x1a9425e8ca50646 0x329e2cf85f8994b 0x10a450b4ca988e2 0x87403f8784942f)))) (q (q (q (w 0x85a656c5671332 0x1ffa657c21d005e 0x3fa567c809159e 0x142094cb193e2) (w 0x6145614cb3877e 0x8bc11a8332996b 0x32de13185b8846b 0x30ba65cc9810cf9)) (q (w 0x1a144544c2f861a 0x16342c98a929977 0x7c429e43818702 0x23e415088749527) (w 0x32fe2a08549197b 0x330625a865b1201 0x16342c784710bdd 0x16342c986549987))) (q (q (w 0xf744f08208998b 0x154c2a68cbc93c3 0x331e3108c96997b 0xf1a660c58d1981) (w 0xf8407f404b8096 0x163c290851f0416 0x147a1f0c5910b1a 0x153c47c85ef07d2)) (q (w 0x32f446983e110ea 0x163c29f8cbf11c2 0x14d21f4c5910b1a 0x7041044cc98aaa) (w 0x14d402885329997 0xf02028c5910b1e 0x81a666c73b0e4e 0x492667c62b1652))))))) (q (q (q (q (q (q (w 0x3841084cd1818a 0x29560dc8a5499a7 0x19d266ac6bb022d 0x163c2c98cd78c3e) (w 0x7ee0fd82e899b3 0x8dc4808a4d1989 0x33765b3890099b7 0x223266fca1d1201)) (q (w 0x30fc4764ce199b6 0x338e30c8632987f 0x27bc6084ce591da 0x81c10481e50382) (w 0x209c06d82d493df 0x223418183290382 0x25bc4808cdb198a 0xe0413c89ef0dc6))) (q (q (w 0x10442ab8b230a7e 0x21d4035840d080e 0x339e46988ed0aca 0x339c2998051078d) (w 0x18642c8840d0b1e 0x124c61f405191da 0x19d2028c051187f 0x2f743d34ce78c3a)) (q (w 0x11cc0d6862909fe 0x14cc0f883bb0556 0x23e433f86210a6a 0x241411b82331986) (w 0x16442c9838119ce 0x14447e88ed0b1e 0x101c206841118fa 0x7941dd80fe97bb)))) (q (q (q (w 0x19c14f87e499d3 0x32f45bc83db10ea 0x14ca5bcc05111fa 0x1ac6674ceb8c42) (w 0x14d40f281f110ea 0x2f744698cbd0c42 0x163c476859104f2 0x104463e805111fa)) (q (w 0x2c8a5eec407081a 0x6e41d08527074a 0x21d4035820907b2 0x23e422c87e5053e) (w 0x1cd45bc84530bde 0x18ac3d987b10dd6 0x1034203827911a6 0x23f42c7858d0822))) (q (q (w 0x31a2667c3bb00a2 0xf8c2f788f90cfe 0x24142c683bb199e 0x164c2c7838119ce) (w 0x14447e88ed07d2 0x23b42c88bdd19d6 0x10342088c7d0b1e 0x1a5462943e9880e)) (q (w 0x82452a83d897bb 0x12322c0c58100d6 0x33744464a558996 0x314e10189d10372) (w 0x2c8a667c1e51461 0x157c2ac88f918a6 0x1bac103806b11a6 0x83c43a862b0f66))))) (q (q (q (q (w 0x1034203827903ca 0x14447e88ed0822 0x2f6c27f420f8a7e 0x24741dd83e707ca) (w 0xf9629f862b0f4e 0xf941f3c58111a5 0x8cc13c82ab035a 0x14f41dd858d046e)) (q (w 0x1cd43108591041e 0x163c476862b0f62 0x21d402888fd0a7e 0x2c8c4c489ee8557) (w 0xaac15285550abe 0x23b41c0827910ea 0x101c206841118fa 0x2de2155c3e90a7e))) (q (q (w 0x1e6c47c88d308b2 0xaac14f82a10ace 0x23f431587b10e6a 0x14f41dd853f00a2) (w 0x104463e83e9041e 0x16442c78407081a 0x18ac59488ed0c42 0x14447e83e90a7e)) (q (w 0x101c206841118fa 0x16442c683e680a3 0x31a2107c8750a7e 0x163428f42ab8776) (w 0xe0c66043e58b22 0x121423f80d1024a 0x21c1f083e50742 0x194a1c1c8ed00a2)))) (q (q (q (w 0x12d4480858d0b26 0xf8646983a508fe 0x234c33f8cc311f1 0x339c29f8cbd120a) (w 0x163c2c986290c56 0xa221f2c8ed0702 0xf9447e83e78c32 0x332a1f2c05111da)) (q (w 0x15544698b2300d2 0x1034203853f0abe 0x33a41ed43e98822 0x234c65e8069040e) (w 0xfa42f78cc308a6 0x1e6c43a8cdb111a 0x19fc47c82a50542 0x339c48283e711fa))) (q (q (w 0x101c2c7859304f2 0xe042c68411081a 0x1ecc375805111da 0x16061f287b10e6a) (w 0x7044f7c52111c1 0x31b428f4b298372 0x16341198b798a42 0x188429a4bdb8b22)) (q (w 0x33062c7859118a7 0x2ca41014cc391da 0x163413c8cc303ca 0x1bac2c882a110ea) (w 0x2382594c3e50f66 0xa845948cbf17b6 0x14462088fd0586 0x23841c188749653)))))) (q (q (q (q (q (w 0x32f465f854f11a6 0x23f41f287a9127e 0x33021c1c0511882 0x32fe4768cbd83e2) (w 0x80c4e881b913dd 0x164443a858d03ca 0x23e41c18cbf18a6 0x16442c782791652)) (q (w 0xf943d986eb11da 0x158c1f08b228707 0x104420684070aae 0xf943d4893f11da) (w 0x135433e890487c3 0xeec421848b0996 0x164c310853d020a 0x23b41c085910b1e))) (q (q (w 0xf943d3891d00a2 0x101e2c78cde87cb 0x14fc2c08aad11f9 0xf942968407120a) (w 0xe04028838311da 0xf1a028c38307c2 0xeec2444381820e 0x1460288ce08707)) (q (w 0x8cc2af85670551 0x17ba1f0c051046e 0xaa42c6858f08ee 0x14411b8233054e) (w 0xf961dd848e854f 0xe9424280d105b9 0x6e40e0888d056e 0xf9429e81e50406)))) (q (q (q (w 0x1e9c375893f123a 0x188431587b30f52 0x21d413c85910b1e 0x23841f088d30a7e) (w 0xa9c2ae88fd0aaa 0x8dc02882330552 0x23844a2852080a3 0x16442c68239046e)) (q (w 0x8de24983c68467 0xf8411cc04f078d 0x18840f88cbd0a7a 0x1442c8840d0b1e) (w 0x163c3108a9280a3 0x14447642a78b22 0xf8649b837680a3 0x335a203c6950e55))) (q (q (w 0x10462c785930672 0x18ba063c0c708f5 0x23b40fc8533046e 0x163c30d8591081a) (w 0x8dc29a88ec846f 0x8de30d858f0b22 0x85a206c4c7104d 0x2c54403448b8372)) (q (w 0x12d4296c755092e 0x14b43824581904e 0x234c0e080e505aa 0x158c319887511c2) (w 0x8dc30c85650aae 0xb52296c827096a 0x14b4476467d8372 0x163432983290606))))) (q (q (q (q (w 0x3314191888d0b26 0x1594476452d9202 0x38458d4937846e 0x14544fc83d6928b) (w 0x24de49b887493a3 0x23e411b855d11d9 0x30fc671857c93df 0x7f44f785d3046e)) (q (w 0x160438949f9926e 0x194c18184c706fe 0xa1c2c68593198a 0x24dc29688a313de) (w 0x30fc46989f91202 0x13a4329458191c2 0x1a0c4808bb30c66 0x30fc2be86190b02))) (q (q (w 0x228c11b858d0b26 0x174c49b81fd0a5a 0x155c476458193de 0xdfa11bc2370b02) (w 0x131c3294581973a 0x209c480858d0b26 0x14b445182370316 0x201c24b8ce4846f)) (q (w 0x1cd44264237846e 0x187c508452d8f62 0x18aa49bc58f0b26 0x238446988750a5a) (w 0x201c2aa855f0ac2 0x17c429f823711fa 0x23e42c785f508a6 0x14b647680510b1a)))) (q (q (q (w 0x1c2a4f7c0530439 0x2c6a4fcc0bf014e 0x822508c0e1074a 0x1a520dec1bd0506) (w 0x18c02c80bb13f2 0x27e602888b900a6 0x31a2549c0d3022d 0x1a344fc8207008e)) (q (w 0x22e42c1873b0802 0x178258ac23711fa 0x2c54594c5970a76 0x1334053870b017e) (w 0x13e41f580bb09a2 0x1e643d480510996 0x1bac0e184730f5e 0x19fc2a7862d0f66))) (q (q (w 0x8dc47e88070a5a 0x2435787a0814f 0x8240f381c10a1e 0x1ecc37587a7040e) (w 0x144c10143eb8dba 0x16408881e7090a 0x24fc3d986eb07d6 0x255c31d86dd0f52)) (q (w 0x165c2db85b5045a 0x160c2f085df0b32 0xa1c3d787991172 0x18b43d389271276) (w 0x14b433f854f100e 0x1bc2101c23711fa 0x6f4103866904ca 0x1d2c37b89f90c76)))))))) (q (q (q (q (q (q (q (w 0x22e42c1845d0e8e 0x61442187b30dd6 0x62c413805100f2 0x1f94469847302fe) (w 0x8dc47e893b031e 0x12220dec7a7124e 0x14ec0de43eb886a 0x29c0dec20307d6)) (q (w 0x24743d4855911c2 0x19fc2a7862d0f4e 0x14b4143823711fa 0x11cc476805100f2) (w 0x131c469818f0fca 0x614421818b104e 0x1ea2053c17f100e 0x18b43d3891d037a))) (q (q (w 0x8dc47e867f0a9e 0x6f6403852d050e 0x2f6c101c32f178d 0x2a4a1f5c58d0b26) (w 0x160c2008b1513f2 0x1ecc37586bb1172 0x2ca411b88fd0c5a 0x70c0de84d1099a)) (q (w 0x1e405383eb11c2 0x1ea402888d308e6 0x1ebc3cc87b30dd6 0x23f433f854f0c5a) (w 0x14b443a8287046e 0x210c0c787e502fe 0x201c0c58827030a 0x16342c98202814f)))) (q (q (q (w 0xeec310853c837b 0x23841f5820f0afe 0x8240de888d0382 0xf34518806b03ca) (w 0x163c0c58827014e 0x1ecc37585d30b22 0x201c31687b10e6a 0x8dc47e867f0a9e)) (q (w 0x29e2968875050e 0x209c25a80dd1519 0x16342c98bc70cb2 0xdfc181823711fa) (w 0x18b43d98715014e 0x23f433f854f100e 0x14b443a8287046e 0x24432940a79202))) (q (q (w 0x3314194882701b6 0x16342c98cdb111a 0x70e03583dc81b7 0x29c45180db1201) (w 0x153c31687a9127e 0x14b433f880710ea 0x2232053c23711fa 0xdda0dec827037a)) (q (w 0xce4101c685050e 0x24fc06d8cd91146 0x1ecc3d483030e2a 0x14b42a7862b198a) (w 0x8dc47e880710ea 0x29e48080a7120a 0x122447683bb054d 0xc2c18781bc81b7))))) (q (q (q (q (w 0x1e9c48e80da841f 0x8dc47e80a70c52 0x241449b88a281b7 0x23f406d867f0d0a) (w 0x264a06dc52d046e 0x3740de43eb8742 0xe3445141bd81c2 0x201c028817f0316)) (q (w 0x1be43b384bb022a 0x22e42c184d1099a 0x10d620e880701b6 0x6f421a8cd91209) (w 0x318221ac8071202 0xdf410783070502 0x12ec451818b06f2 0x1be44218767069e))) (q (q (w 0x22e42c184d109aa 0x240406d852d100e 0x164c490420f8672 0x83c21a450f8b1e) (w 0x6f44c98a8d083a 0x18b43d986bb0e2a 0x133411b88fd100e 0x132c480850f120a)) (q (w 0x187c48241bd81b6 0x23f40de867f1766 0x36c265852d046e 0x6e407089e281b7) (w 0x23841198521111a 0x240406d853f0a82 0x23f42c8858d0b26 0x29c2968807046e)))) (q (q (q (w 0x13ec239849a814f 0x10642f040db89fa 0xd0419e86ee837b 0x8ce1a7838c841f) (w 0x1f9414283e911d9 0x163c2f885f508ee 0x29a1f4c0510b1a 0x8dc47e8681155a)) (q (w 0x6ec10744359146 0xa1403483770412 0x23f426a8bb688ef 0xe341a78843046e) (w 0x29e05381ab00a2 0x10d2296c4c71861 0x187c51140a7814e 0x10d60538905056e))) (q (q (w 0xc0c186840d0cb5 0x80c47c440d8b1a 0x80e11b88fd07d2 0x80c43a82a711d9) (w 0x247424483bb081a 0x1ecc3d387150dd6 0x104428784cb0c56 0x228c480823711fa)) (q (w 0x10d40538905111a 0x29e0538905126e 0x154c47c85f311a5 0x1442c6858f0a9e) (w 0x29c29f823711fa 0x14465f887480a3 0xf6a028c0a70a7e 0x1d9425d40a780d2)))))) (q (q (q (q (q (w 0x45a11bc6f50407 0x11c10342a780b2 0x10361e0804307d3 0x10dc2ef4411891e) (w 0xc3c1074435887e 0x1664630443f8f6a 0x199c2ef85db0a76 0x143e590833d0682)) (q (w 0x123a2bfc4e11545 0x6145b04583999a 0x2b5c0a783768b1b 0x62c06e8b608b1f) (w 0x164e3fa88150b23 0x321a2ccc3fd0975 0x127c23f4407880e 0x17ce3908401075a))) (q (q (w 0x11fa316c20f1939 0x1e82334c3a916ea 0x1abe2c5822b0de6 0x20a44de8c3b15b5) (w 0x23a430f8b528dbb 0x137c5f246f391ce 0xcbc50a8a8f12e2 0x1c2385c051032a)) (q (w 0x24742474721831e 0x11c41f847e58f4e 0x16ec30e89b2900f 0x1b7634286dc904f) (w 0x26f456d857f1089 0x14c08b48438d0a 0x22361dd880710eb 0x80c21c87170781)))) (q (q (q (w 0x12141d28483083a 0x18ac3d4893f02f6 0x45c5b0818b00b2 0x1ecc35d848d091e) (w 0x80e31587a7123a 0x1c5e20086a300e1 0x12141d0888d091d 0x1aec438886d0abe)) (q (w 0x24fc3d3891d0f66 0xf02451c62b0f52 0x1c9c24781170086 0x12340bd84350e76) (w 0x1aec45188771086 0x1e643d3891d0f66 0x10741c9858d0f5e 0x24fc24283a50906))) (q (q (w 0x80c439862b0f52 0x12141d288a29173 0x80c31587a9127e 0x164c03c8bfa9147) (w 0xa2c3ea8473033a 0x22e413c88a310ee 0x21b42c68833021e 0x1ea449f8485074a)) (q (w 0x80e10185938c56 0x1a54247805907d1 0x123c21c83c087d3 0x123c21c840c9147) (w 0x1bac1f4872b091a 0x18ac3d3891d0f66 0x123245cc0d301be 0x27a41de8401093e))))) (q (q (q (q (w 0xe944f2853b1712 0x13ac1f488b9109a 0x1df449f87b30dd6 0x1cd43d3891d0f52) (w 0x34c06f862b0f62 0x208c5ca88f291a7 0x13841b0867891c3 0x23b642489110b76)) (q (w 0x20bc47cc3610dc9 0x23844768b951022 0x23b665b8b8a91c3 0x23f6340820f09a2) (w 0x2eda357c5890d5d 0x247434a872b1146 0x34c06f862b0f4e 0x1e34476822c9147))) (q (q (w 0x19a42fd866a8f1b 0x24fc3c88401196e 0x1e9c49387a90efa 0x17fc33486f691db) (w 0x18f42dc82ef0f16 0x1b0c378812f1716 0x1ea43be893f11da 0x13345a587a7124e)) (q (w 0xdb410281b911c2 0x10e4023837306d6 0x12342478c8f0232 0x1bac35d88a300b2) (w 0x1e9c493891d0f66 0x34c06e80d10c56 0x234c13d82830ba6 0x1a543a5845e825f)))) (q (q (q (w 0x14ec4f483bf077a 0x1ea4097884d074a 0x37c31587b10e6a 0x234c14285d301a6) (w 0x127c5b5412f89d6 0x27941df853b1712 0x1df449f884d074a 0x37c3d887350f52)) (q (w 0xcbc5ad42ef8872 0x11c4148909040a 0x22e45ee828700b2 0x1bac247843905de) (w 0x18ac3d3891d0f66 0x2edc06980df01a2 0x13ac101812f01ba 0xcbc2638b12825f))) (q (q (w 0x21f4542883286e7 0x131c1b98931032a 0x344285887b065e 0x4bc10180dd102a) (w 0x80e1d4847e825f 0x37c21c82ef17b9 0xc8c63b46c381a6 0x20dc2bf88aa8e97)) (q (w 0x234e1918b1e9147 0x814104825f03cd 0x23863a58b4c84bf 0x2d7c5b3803501ed) (w 0x240623984fc91db 0x1f943b284390de9 0x121420e817b0976 0x1d963d4893f0906))))))) (q (q (q (q (q (q (w 0x228a3f2c2a70d29 0xf02482c4d109a6 0x1f94392848f0012 0x24143f2c4010dee) (w 0x24743d986bb1142 0x121420e817b0f4e 0x18ac3d4893f0906 0x2d5c0dc8b66920b)) (q (w 0x24de21c848e9243 0x1aec48289210fca 0x1e9c48e877d0f66 0xe94241841d02f6) (w 0x1ea449f84850756 0x247449b49058c56 0x241447f87e50f4e 0x5ec20e83a50756))) (q (q (w 0x1ecc35d8483090a 0x1e9c48e87a9127e 0x11c10247e58c56 0x241602c848f008f) (w 0x1bac48286c3091d 0x24863d3891d0f66 0x37406888e11151 0x4bc3f289210372)) (q (w 0x6e45b9862b176e 0x1f9406880dd1242 0x1f96315812f176e 0x3740dc8b4905c1) (w 0x225c242851901a2 0x1df449f8393072e 0x4bc31587a90fca 0x12d4469887a872f)))) (q (q (q (w 0x1ea449f850b0906 0x4bc1cb88670c56 0x1f940688bf08fcb 0x4be1cb812f10ce) (w 0x69c2638a8f0941 0x72c11282b4872f 0x1f9633f8240844b 0x242a490c56b194d)) (q (w 0x79a49dc8e9123e 0x2ec40e582070442 0x1b6c36b822184be 0xe3a4f4c68b0d26) (w 0x1b8412f49f98646 0x234448087e28dc3 0x18c032817f0e36 0x45c5b0843900d6))) (q (q (w 0x12d41c9841d091e 0x4bc241848502f6 0x1ea449f87b30d76 0x132c31587a7123a) (w 0x131c45447e3976e 0x1a545d889049447 0x1dba36cc6d907d2 0x42408588e103ba)) (q (w 0x2274470c8371152 0x340e589049527 0x247411386af0daa 0x2ab621c8bdc8397) (w 0xdac14386d30f19 0x103411f827b1762 0x249c08c8aad120a 0x1b64395848f0872))))) (q (q (q (q (w 0x2f7213dc1cb123a 0x1e3613d86d380b2 0x1aec26b8a930d02 0x70c3b880dd01a2) (w 0x1b640e584010832 0x1bac06f80d309d6 0x10e4161812f0f66 0x127c3d3891d091e)) (q (w 0x1cd43f1847d176e 0x24c2549c62b0f62 0x22a44558b15865e 0x18fc3d04b499032) (w 0x2d243698c8e8c7f 0x72c20084190386 0x3743d887350d76 0x34c27586d9091e))) (q (q (w 0x1bac3d3891d01be 0x12d4161862b0f66 0x127c54984d508fa 0x1f8c5db848f0872) (w 0x4bc31587a7123a 0x1ac1df89e89527 0xfee26b83fb0be6 0x1f8c06e80d111c1)) (q (w 0x1e322f9c12f113a 0x133434084010746 0x1b6424784390d76 0x34c27581cb123a) (w 0x1e9c3d986eb01be 0x24fc0e583fb0c56 0x1dc424784390f52 0x37c06984eb0db2)))) (q (q (q (w 0x1ecc37587a7123a 0x2edc2f981cb8c56 0x11fc161812f0fc6 0x18ac3d4893f1526) (w 0x20645118b4887f7 0x244449d882e8be7 0x1e3602888508ee3 0x1b4a470c56b100d)) (q (w 0x13542f98c8f00d6 0x3743d986bb07f6 0x13ac3f180d301be 0x1e9c48e848f0872) (w 0x239a1fdcbb70c56 0x2d422f9c821072e 0xfec06e80d116ba 0xf444ea43fb8fc6))) (q (q (w 0xf4438d46d38042 0x123c08b84390042 0x2edc49dc17b0fc7 0x1aec4398869025e) (w 0x10743d3891d0f66 0x1ea449f8483090a 0x1232511c3fb0c56 0x120c242841d1276)) (q (w 0x7745ca887a9277 0x2a4e437883317f6 0x21dc36e828b0bc1 0x105c20f88e100e2) (w 0x1a2c369886d0d42 0x323c029804307a2 0x21bc43483a11526 0x1e643d986bb025e)))))) (q (q (q (q (q (w 0x34c06f80d10f5e 0xeec51180dd102a 0x18ac3d3891d091e 0x8da36ec3fb10ce) (w 0x123c21c887310d2 0x1142470c49f123a 0x16cc055801708ce 0x25c2ec87430476)) (q (w 0x21dc09c8135026e 0x654385816502d6 0x21f454286811066 0x2d3449881dd03b2) (w 0x1064210887b065e 0x11fc25a88e1082a 0x21bc08786230dba 0x1e643d4893f025e))) (q (q (w 0x37440a80d10f5e 0xeec24684cb1446 0x18ac3d3891d091e 0x2ae02883fb10ce) (w 0x37440a832116a1 0xfec0558a2301a2 0x4be1ca8bdc8157 0x22521fdc43f15ad)) (q (w 0x10fe41a88930afe 0x1f8a36ec0190f1d 0x1c2e1c9891d1116 0x162c2c482b30f41) (w 0x123c08b893b0da6 0x5ec153891d0e16 0x120c242841d0726 0x5fc48087d6854f)))) (q (q (q (w 0x27ac08b8b6100ca 0x120c24284b50996 0x1ea449f82a70a16 0x18ac3d387b30d76) (w 0x1d940a98b608e17 0x306c0e0858505aa 0x12141c9869b0e16 0x1ea449f82a70906)) (q (w 0x18ac3d387b30d76 0x10fa153cbb70156 0x10fa385cc47099a 0xa1c5c98c8f11fa) (w 0xfa43c580590506 0x100437b86fb0d2a 0xfa6385888b1102 0x1f5c447817f1845))) (q (q (w 0x16414282870232 0x123c17786c31172 0x1ecc35d8893098e 0x132c31587a7123a) (w 0xbbe070888113ce 0xe5a361c6930569 0x21fc44983978652 0x43c311850b05de)) (q (w 0x3844f380d10996 0x1c2e02c83c085df 0x1a0420c81c304f6 0x24fc0e5843f08fe) (w 0x1cac3d887350f52 0xfa444082ef0db2 0x384069848f0872 0x1bac3d3891d124e))))) (q (w 0x72e31587b30d76 0x72c647806b0e15 0x1cac35d848f0872 0x1e9c48e88810db2) (w 0x34c31587b30dd6 0x2edc43f80e105de 0x72e15380ab01c2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1842008535035191302),(3,262470492037476321796196261893),(5,120960776265888),(6,1805979735667294212),(9,1053962173398220933),(10,995384038536683655),(11,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(21,4219246330294769081509776649846929),(22,8560104494653659848837),(24,548888),(35,89464347894028006462652423),(37,113263121064073),(38,74355948470780806523027496),(40,235),(55,626470506219363908129392132277),(58,1085494517279432839),(60,62871559003799854209179781),(72,22818824212),(74,4462669916623847844076646281920645),(76,972891332455694495),(79,389300641935232441916208542080817074249745),(80,98966315237428),(82,1085489570752692425),(83,99135754491495030974652433),(85,815243899651817497),(92,7969898762884168753285),(97,1950086128187113491),(99,14631461013),(100,761200156851003544),(106,1860015785242763283),(109,9150584980634231570577),(116,9150292209824074612856),(124,98966516727957),(127,1071984270166769830),(145,1148557009711145167),(149,2150128559605231334346751075393563),(150,1535745066797269000),(151,2878016373705731522564),(160,4686017966014822866973),(161,188025011748895),(166,708130115659372115452030607389),(174,27807802878564067291856908),(177,8228238736214193242252),(180,37887460549781589250162963966414004372),(188,1085489570484134048),(189,186923352809492),(201,9408893441963420016797),(203,70729281737441757120159897),(205,5132046387553528812586804496818321),(216,1071984270167023791),(217,9335097462319832539309),(218,9224227824150619873437),(219,20737392660),(222,911162558709718157058307104816),(225,99135754491495030840434713),(228,10773132750418941878276),(229,58034637992503699063382020),(243,161631296610310),(253,9076834016644946051240),(257,186923755470925),(263,14905541226988472623148),(264,66527433555988),(272,49187399595453779592100587084940623876),(273,1148554810352263394),(274,1000343807017002160010809196548),(276,139104999669917),(278,1783483730447679532),(280,1026924081684324520),(281,106114684551327),(282,864795044384989340),(283,32039965719552235623956508),(284,13826064583),(288,500916914047738640329096488782097111679042),(303,89471357805394803795492870),(307,128452426897000134244352014),(324,16712122521),(328,9150454357554480742416),(329,1085496166010273969),(333,49185655021042703056313826691548258340),(339,6198651001498677485588),(341,13355712633),(342,8855301951524280041616),(346,1819486138784964626),(358,8560262138234817019975),(375,445694987986157924619724726293),(381,869299194304913561),(382,1108009767241474203),(383,905316444572688532),(396,1053946228801650845),(411,1135011022027219100),(418,115457138711704185023717407),(420,1053948428495978655),(421,1148546560793501868),(426,1148557008905445536),(427,1148555360443310239),(433,1148557009911931039),(439,1139516821348810909),(441,76472970621166809125200020),(448,113263121064089),(449,22952861790),(456,881489781753121847771413585988),(459,626472621691933728950029844628),(460,108311694327940),(461,109411205955716),(462,116008275722372),(463,124804368744580),(470,11953940561512800755716),(475,112163609419908),(476,125358017388676),(480,1468216364308684806),(483,113263121064070),(484,1121522765616701574),(485,126457663250566),(496,11400664334043095466032),(498,2801863),(499,16711999641),(501,108310486261780),(506,71637415128356456089854150),(509,67128610250040862891164607874255290397),(512,15053020595190753755202),(515,24483404498134713598263300),(516,113809252466820),(518,807226369961993509482862608425),(519,120406322233476),(520,846849525246439609191826325545),(521,27381235811),(536,138554573168781),(538,111225898279992692591681584),(542,1860056472676327497),(543,98964502642718),(545,1148557009912316094),(547,7969754636150751002757),(570,1148557009174192318),(571,36906484864752656242797881522467237937995651031057),(573,14631461010),(576,1531279404817391621),(579,977386682523910208),(581,1044931881915957285),(592,626470203840285489743847989396),(629,8121024579),(642,27112800355),(644,15436906723),(647,4650206290807966624812617752350180830123384880),(661,8892393620047616409767),(662,139104060186781),(663,9408961004756541432034),(664,131404995559591),(667,8523422693281852891271),(669,27985059917),(703,17114833055),(704,316932297315451567319388684296),(705,846783026726185151529059106822),(710,4464580475935166504980),(711,792320315233275877970602598421),(712,544992733878788121),(713,415984427043308781529404219412),(716,1567303802917847068),(717,1639371844329504812),(718,1639370194458083372),(726,139095536541757),(727,1135039063399170220),(728,1135037413527748780),(732,1648379043718479918),(742,1080995317645164718),(743,1144046262788145326),(744,1144045712428351662),(761,5030602149466032677128946164989980),(768,229256362475570),(771,140203706269907),(774,8892384605701603426437),(787,99517144965253),(790,8195039304755601077921806696325164),(794,136904701681880),(799,124836496411929454764834866),(815,1139543211641372845),(820,13135613061535890161741),(828,140203706269886),(829,138553767559237),(830,1387199398966370324),(835,1751936540138848260),(836,3481897),(837,1769950938648330244),(838,1787965337157812228),(839,1873515038850056200),(840,9408969986663605567636),(841,1823994134176776196),(842,1842008532686258180),(843,27985150020),(844,1053946229137195173),(845,3547445),(846,3383390),(849,3350793),(850,1148557007965921461),(851,3481873),(852,3547409),(853,1932071729677631507),(854,124825649438156246720233486),(855,1860206555610644498),(858,2629913),(860,3514649),(861,3547417),(862,3219739),(864,3318043),(865,19949416080169151068422148),(866,1144033612632408136),(867,3547421),(869,3547423),(870,3318049),(871,3350817),(873,247610980067397176060280905734),(874,3285285),(878,579421832443704357600170639412),(880,123623585996484372819148806),(882,1148557009375518910),(883,6973648475517619568776),(884,8560329680133324923046),(885,3547433),(886,1040441476293132328),(887,1819512527466643500),(888,1842030525603495980),(889,132506453000292),(890,14352044320389790793794),(891,14499618272979467206722),(892,14794766178158820032578),(893,14942340130748496445506),(895,2531609),(896,160950945671151468505186172948),(899,51177427936563469212387987540404125700),(900,26643038307),(904,16712122569),(906,3547457),(907,144294678971646626545942575684004740120580),(909,2150183033198643116711202311913476),(910,1139543212446818480),(911,3318085),(912,5354734418376218543577812869103620),(913,130305551278212),(915,3252551),(916,3285319),(920,13614165544744260255752),(921,3481929),(922,3514697),(923,1053948428294553745),(924,125359158239381),(925,14610298737421724516418),(926,3318097),(927,3318109),(928,1148555359436914878),(929,756685010740740136),(932,1026900988382969956),(933,1139514621720789020),(935,1126026915603955899),(936,977367990826237982),(938,3514709),(940,30528845261952103863279645),(942,135255970693295),(944,3514711),(946,13909322465368734924820),(948,900800198816596040),(951,864771401797632064),(952,9371761210253755842588),(953,138548264091780),(954,1143994578694602878),(955,1080944183911415920),(956,126453636186244),(957,22817562677),(958,3416421),(959,3481957),(960,127005539819679),(962,684627416702812184),(966,1148557009375445173),(967,810728206269186100),(969,124524082295756912652320816),(971,1107991623152033952),(972,3481969),(973,981897982155816976),(976,227057339220018),(977,881506399244266231986032812052),(978,105563385004096),(981,38690090808144070837764128),(982,140204712542383),(986,38690090808144070703448096),(987,107598382910851808959569961),(988,126034354072493372836585513),(989,1026930674324283433),(990,51177427936563469212387987541813526534),(991,3137857),(992,8412530547011919970441),(1001,9076883578782177681577),(1005,1117012568181407864),(1009,465552803077879324783691209299377065762836),(1010,4103510000078896115692321176743685211910930498),(1017,1085493417767805061),(1021,1085494515534733448),(1022,15053034108739421585474),(1027,8892375589155761586312),(1033,140203236270255),(1038,218256145440774),(1043,1148557009375518942),(1048,1031430430090764457),(1052,711649014467035166),(1057,1080934837189615646),(1062,12101519019901194674201),(1063,32946918338680239438708780),(1064,9408979020804452499637),(1065,136349710581880),(1066,70126110225834137407889544),(1067,4496556052),(1068,1148546560793223321),(1069,945862058632498914051732004926),(1070,1148546562739552428),(1071,626470506366951372618804306077),(1072,1035953266741813289),(1073,9150490359409638965264),(1077,1044962122311188646),(1082,153940822007828),(1089,1044962122311188649),(1094,693319268340639316834523488276),(1100,5132046386041928847735396098187420),(1105,1139516267297243166),(1111,623996135822102931948101140628),(1113,1148546562806874247),(1115,9335178533160573698252),(1117,74960817064825511073480744),(1119,1139516820744937641),(1121,1116972980930379896),(1123,70376864899125),(1125,316949223900316223354356105245),(1129,9335079442971306139816),(1142,9334921795541388165266),(1148,1148557009375518879),(1154,103374078517939334142959623),(1161,846776247090651269),(1162,69823140833611887920095368),(1163,3023205),(1164,423376850027487240),(1165,1387141674538803225),(1166,3383639),(1167,1139543212245295261),(1168,9335137994715271078064),(1169,2302046),(1170,1062970470419120180),(1171,3383679),(1172,1067452075250319412),(1173,138549270151198),(1174,119307280253000),(1175,119305065267224),(1176,140204712886460),(1177,6308986900),(1178,1116981226327506974),(1179,22952009807),(1180,51681744683028),(1181,846853755896521469328711950356),(1182,1148557007965823149),(1183,3416405),(1184,8596867351469420511256),(1185,140204713017532),(1186,229252738228249),(1187,2810177),(1188,9261116804849248575636),(1189,1053948428160475305),(1190,1085473625686220960),(1191,1085488469965537433),(1192,16712007896),(1193,1139543212245614780),(1194,8560320674033514651784),(1195,262470492037476332793191841836),(1196,9408924976509412130988),(1197,2040024),(1198,1085473625820594345),(1199,9408924974860010389679),(1200,1139548159443738805),(1201,8634058124478226407589),(1202,66527433359380),(1203,1139548159443640477),(1204,9335106464568734785710),(1205,1035937876733272169),(1206,1053947328648847525),(1207,3416373),(1208,1139543210634739869),(1209,1535760461839237140),(1210,1535756613347213332),(1211,306273915075067924),(1212,2924885),(1213,3837377684774584614932),(1214,8855464059666629992472),(1215,139100368904340),(1216,140203437580460),(1217,2596428234244067602451461721817108),(1218,17114800360),(1219,810736453880905780),(1220,900803498021822473),(1221,544992734080311325),(1222,36574175475913290428973073),(1223,25300795412),(1224,11363649242107861958661),(1225,70376864907284),(1226,9335137999664684245168),(1227,17114800281),(1228,1040442026653720711),(1229,139104999612573),(1230,1144045712428294318),(1231,8892402627796627202245),(1232,8634049118378147750048),(1233,8560158544446727987336),(1234,9335137996364538290345),(1235,139648245465214),(1236,8892235973167320187016),(1237,1139516820409262233),(1238,7969754636151019479173),(1239,3449175),(1240,4722938507098839326751),(1241,1148557009711120606),(1242,3837337142482669436936),(1243,1044961022799282245),(1244,76171182140357687318487176),(1245,1139539361270243502),(1246,1144046255405473857),(1247,12148048020),(1248,3837377681476855341064),(1249,9335097462319832735940),(1250,9335097462319832735908),(1251,1139539361270186141),(1252,1062977070778040389),(1253,12544848947193273139292),(1254,139100368904339),(1255,89464348029142593159110694),(1256,267426484283635819374929559620),(1257,139100368904325),(1258,247610980104290664207699984388),(1259,12544812900801583775764),(1260,316932297389292598356305248276),(1261,1085498367650955437),(1262,623994626362167588914137268428),(1263,140204578291884),(1264,257515709381282295689798516744),(1265,9335178530949804883988),(1266,186923755470921),(1267,98966515687445),(1268,49183545462248624122910689252371120132),(1269,1026930678283411508),(1270,12617949348),(1271,1044931881915957257),(1272,8634116660276118233255),(1273,1044961022798503973),(1274,1080989261941514281),(1275,1085496166010232992),(1276,1139516820744962208),(1277,89464680070542517336350758),(1278,1080949679992283157),(1279,103366241173637),(1280,99517749108884),(1281,1387137825643986969),(1282,3837251568591855321096),(1283,66497856775238581375606917),(1284,9335097462319832473764),(1285,14093889002891697963059),(1286,187468410421256),(1287,1139532214645030940),(1288,1878056574850080793),(1289,50579682566164),(1290,139102919237789),(1291,139101979844796),(1292,38688024574640083901292564),(1293,1126004373065261210),(1294,1148557009711120574),(1295,1040437078246555688),(1296,76169411045732989051043988),(1298,136905708339401),(1299,16712007911),(1300,136904768807128),(1301,14093889002893577035807),(1302,8892303531561723437192),(1303,279796513545776008663348224020),(1304,89464679944432381115809817),(1305,9335174023512826806453),(1306,85772108734596),(1307,77078356106902126760206496),(1308,139100369068205),(1309,16712081639),(1310,1121523316177813670),(1311,10604445829),(1312,306261819037786120),(1313,12617949317),(1314,186923755315220),(1315,77077654945958849548648596),(1316,1144050652847792159),(1317,900799093062967305),(1318,106115557138606),(1319,1053948428361777309),(1320,9408915964908486393908),(1321,1148555360443285663),(1322,2801887),(1323,864795044452089920),(1324,1116996073828696184),(1325,1144046262788087982),(1326,136905775120448),(1327,136905708331209),(1328,7969808689242353901701),(1329,107901352276055761768742960),(1330,1053948427489247389),(1331,1085496166010060957),(1332,1139529466739499168),(1333,3984965149814424109076),(1334,881489779466072385641662685252),(1335,12544812889798481444884),(1336,1085489570484183200),(1337,7969898751339095335045),(1338,139654889455711),(1339,8781442908838572581009),(1340,138001327235220),(1341,1531362974144831556),(1342,1085496166010290336),(1343,990910678767501457),(1344,8590925918),(1345,70376865202270),(1346,69827109068831),(1347,16712081577),(1348,140200686010534),(1349,9076843046387409870919),(1350,576527279736979476),(1351,9150670550130689835160),(1352,1139548160853319868),(1354,1139516820744831124),(1355,572023680713687071),(1356,124807187701924),(1357,77077581330140232613699719),(1358,99136086640974748669059080),(1359,124806717800596),(1360,1076466426565746848),(1361,140204712902815),(1362,1067474072463057056),(1363,1085498367650898096),(1364,99135754491495030840434705),(1365,1085473625216491680),(1366,28714644866785915709734916),(1367,1080989263015518249),(1368,9372080980671780036712),(1369,1031423832416747653),(1370,316951037510537185169835950112),(1371,125906229469332),(1372,9076816013242291151026),(1373,576530579479601183),(1374,8855301943827497287845),(1375,8855121781692070961176),(1376,1148557008905412789),(1377,51679194193940),(1378,1080990364070191145),(1379,484579372508127609298420768501293839138852),(1380,8855464055267173736489),(1381,1053948427489345695),(1382,136901949825159),(1383,8855337958878606925848),(1384,1139539361538744494),(1385,9408924974860010840240),(1386,2341883671098708059431216075860283890906135945803072585732),(1387,4722911454162846089248),(1388,9408947495606255337644),(1389,1135039056150732865),(1390,1080973869852729385),(1391,9335115476717939490980),(1392,1144052859924390009),(1393,125355601207437),(1394,2040040),(1395,16711999689),(1396,14942340133497141215263),(1397,1144039663100477509),(1398,815249400431542405),(1399,99517144924293),(1400,8855464075059792781364),(1401,9372026978707803414633),(1402,9371972920119112179817),(1403,8412616104406569263134),(1404,1080989268317249641),(1405,1144052852475240513),(1406,1135039062794510441),(1407,1080990362527146085),(1408,8412616116501197168692),(1409,1135032463845695593),(1410,9408924973760431595656),(1411,1148550411634647209),(1412,106114684674208),(1413,139103925969041),(1414,864790644526325824),(1415,76473192193778621430956192),(1416,564567155770944677131247132820),(1417,564567155771003225575670390932),(1418,1148557007965823133),(1419,3394507171931082620936),(1420,9335165015761937146024),(1421,27984953364),(1422,1148557009710989502),(1423,9335079442970970595496),(1424,13577380161132121882672),(1425,1026940575633997924),(1426,3023129),(1427,1148557008368713906),(1428,1032553218662287141958863921200),(1429,22818234436),(1430,1117018059497611305),(1431,139100838273117),(1432,106115690905630),(1433,76473782543651419803058348),(1434,111229993524735998929010736),(1435,139102986404027),(1436,981897982156210240),(1437,7464243680949863555151115881676837),(1438,1139543211641315501),(1439,1144034165945630846),(1440,869298093987987615),(1441,1139536064883048548),(1442,12617949221),(1443,14093889002893576904751),(1446,103366241058964),(1447,33853944744784538091667500),(1448,12617949332),(1449,9408979023553701380196),(1450,9372085504066173853822),(1451,1603340298196131876),(1452,6973648475517619445893),(1454,106115557138460),(1455,139101174407316),(1456,544992731664162836),(1457,9408924972660920287408),(1458,32040224014508261408079938),(1459,139101174407332),(1460,13134550210374026240036),(1462,5132058769069615777323930699219132),(1463,9335043396581295685780),(1464,9335043399330074755220),(1467,1144046262788145329),(1468,71335183677961894102401192),(1469,108312969494662),(1470,10330505466592283009044),(1471,8560320682280187363476),(1472,76473413554707504536199316),(1473,127008962322503),(1474,257506036793989633953746812936),(1475,16912687134),(1476,1603340298196131908),(1478,1031427681311695017),(1479,1148557009375109293),(1480,8892123361184792559752),(1481,14905446628855839596585),(1483,9076883579334148505775),(1484,106115489988783),(1485,16911679512),(1487,9408924973760431792305),(1488,9335183041156771053688),(1489,74962293223237856001622136),(1490,626472622171531067616874700920),(1491,1139543212245352635),(1492,2040009),(1493,1026924081281597608),(1494,9371702663459204046949),(1495,311992929939422357805041467422),(1496,10773348927599706152964),(1498,77078356138430072930951349),(1499,8121024606),(1500,1080983771162443888),(1501,77078245493997728710770894),(1502,9408979016955758813352),(1503,130304745840813),(1504,140204444549336),(1505,1144046262788169902),(1506,99517748903973),(1507,1139548160517439645),(1508,1085489569745600669),(1509,1107989973884592297),(1510,27918336121),(1511,14966915271),(1512,1786067),(1513,1148557009174216876),(1514,1139548160853319900),(1515,1107991623152033961),(1516,9224480046622554079378),(1519,4685927898421127274525),(1520,2039961),(1521,1139543212580937888),(1523,8855464068462723014696),(1524,77078356160951922109980862),(1525,2793566),(1526,111225898279992691584786471),(1527,8412530547011919970436),(1529,626473226376236005192212324511),(1530,8855193826645483528232),(1531,1062977070912282788),(1532,136905708413157),(1534,1121523316177813639),(1535,1148557008905666741),(1536,136905708331237),(1537,16711999717),(1538,3837377684774920159252),(1539,8633945526240131063985),(1540,1085497268139270320),(1541,76473192157749824881803424),(1542,1531323391055077468),(1543,9335178530961952776366),(1544,127006345150630),(1545,1148538865151713440),(1546,999920078052401305),(1547,1261037034802487321),(1548,122060555944017),(1550,306277763567206420),(1551,27649843304),(1552,3969686470582679748221268326546125840978395172),(1553,1085489570752233617),(1554,74357719601440902302261449),(1555,9408884439714182586569),(1556,1031427680908943508),(1557,1148555360108077278),(1558,11806776465076047544368),(1559,1387144422915194909),(1561,1720445434923434075),(1562,9408979016955222040750),(1563,22885113960),(1564,1148557008569901229),(1565,140204712566941),(1566,106115624304793),(1568,16712007833),(1569,999920078052122781),(1570,8560081976655523029127),(1572,1085489570752569504),(1573,8892393620597372231855),(1574,1148557009375502556),(1575,9408911461862038323398),(1576,9408924974860010840272),(1578,1044962122512498852),(1579,1139516820744773780),(1580,9371950412021949014169),(1581,9335178533160573690060),(1582,9335097462319832506541),(1583,911162558709727164256689332265),(1584,314468810017930061361778638892),(1585,1062977070777794597),(1586,1053962173599064197),(1587,8892375597402300121224),(1588,8590925894),(1589,9408924972660920205478),(1590,887308094182588581),(1591,1044962118485704840),(1592,584377824689863841435209760933),(1593,1148557008905445529),(1594,71335183677961894706446504),(1596,127008962560169),(1597,136904835407972),(1598,981897982155882520),(1599,1080990362527146057),(1600,9335178529861501706414),(1601,792726454291046533),(1602,1139540463332106397),(1604,9335178533160036696237),(1605,70377267994655),(1606,14831829012),(1607,1261043631872221192),(1608,74961961145781643725971576),(1609,136904835407984),(1610,1031423832416788613),(1611,1108016365720871081),(1612,8560149533948669903012),(1613,8560194570494699405465),(1615,16712130686),(1616,9335137999664684048585),(1617,262470492037476332790507159556),(1618,9408978994412616089624),(1620,9335137996365947805872),(1621,81921737293916),(1622,571989053166296435671879008280),(1623,1044931881915957381),(1624,589330189420618157237992784041),(1625,30226798274494133749325845),(1626,423374101181308948),(1628,77078245480485830585467052),(1629,1135012667871666289),(1635,130857387729065),(1636,74357830308926942525276326),(1638,262470492037476336092599304198),(1639,89466672372950071207338009),(1640,972865490711109768),(1641,544992735690924057),(1642,238045945298952),(1649,16711999704),(1651,1148555359906750654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11842398013012d 0x96c2d486430936 0x195c27e816b09f6 0x69c263852d0652) (w 0x5c36e425b80a2 0x96c449427b8026 0x279c17788870396 0x2ac15380d101c2)) (q (w 0x2edc2658623021e 0x37c03181168397 0x18ac3d986bb0396 0xa9e37084008397) (w 0x71416a42ef872a 0x10c39043e98616 0x1a8c247811716c2 0x3842c988668db3))) (q (q (w 0x24ec0e580ab10ca 0x1e9c48e87b30d76 0x2194070887310d2 0x18ac3d4893f0396) (w 0x6243b245938156 0x45c5b0804300e2 0x134420086a3091e 0x1e9c48e87b30d76)) (q (w 0xeac0bd8483083a 0x24fc0708485074a 0x21ea351c62b0f52 0x21f430f8351163a) (w 0x219443988690d46 0x2edc26581cb0156 0x1ecc35d893b0b26 0x21cc43487a7123a)))) (q (q (q (w 0x24fc0e5886501c2 0x2ae055862b0f52 0x20322c9c199129d 0x1fdc40787ef1876) (w 0x1b862bf87f08dbb 0x1c2e41d857f11b5 0x1c862af847107d9 0x223c3c5c68518bd)) (q (w 0x3c41908b129173 0x23f6078897e91c3 0x313444749019032 0x288e4498895110e) (w 0x2a4e1d383bd1945 0x2c4e34282871641 0x20ba480c9011151 0xbb43d04b4991fa))) (q (q (w 0x2034652880e85db 0x6844704b4b8fee 0x20b4352882e91c3 0x24043fc48e191c2) (w 0x24044708b4a9203 0x2d6e0fc853891c3 0x38c25b84b91945 0x7c012820896d7)) (q (w 0x162c2c487a0803f 0x6640d487d0804b 0x2dce5a4880e8fa3 0x27e25bac3a30801) (w 0xc2c16a4b8b8356 0x18f41a24b958376 0x10ec31d8400868b 0x10ee378866f0cda))))) (q (q (q (q (w 0x27a601383a513d1 0x1254238856b07d9 0xb54124859a973b 0x1ee25d9c1c10f46) (w 0x16b623f87b70b5a 0x2f6e0288be311c5 0x22a25eec3d104bd 0x240443f4be58d02)) (q (w 0x2fc65af87f69203 0x9f410382650bb9 0x16ec2838c4e840f 0x15fc41e42658aaa) (w 0xef45b2427d91d2 0x2d9437d863e96cb 0x14143d04bfb877a 0x23344a788e28a0b))) (q (q (w 0x12542804c1b9002 0x1f9c46a880908e6 0x20840d18c1a9863 0x68c0054c1b9002) (w 0x203c4178b3f0d8a 0x306c5ea8c4d0c86 0x30fe0d1894e9877 0x26025e9c05117a5)) (q (w 0x10842ce4c4780a2 0x209442c88a08b3b 0x313e02888051206 0x207a629c4c71041) (w 0x15ac2934c77898e 0x131c4144c878b3e 0xcec19f822c993b 0x221c4fb88e2845b)))) (q (q (q (w 0xf444f44ca580a2 0xadc56082da93d3 0xfe61fc8598994f 0x120c242841d13a9) (w 0x14461a880c8b33 0x21242638810986b 0x2dd65ba847e996f 0xacc5fd82ed059d)) (q (w 0x2272176cb651526 0x2d7c44a4b6597b6 0x242c0d08a6697b7 0x686028880f105e) (w 0x24425fdca4d05c1 0x260458e4bdb97b6 0x190432985ab0c3e 0x114c053498180a2))) (q (q (w 0x253c27e87eb11b2 0xac45c940a79846 0x30bc0c18375197b 0x2c7425d8339061a) (w 0x1bec37c861f0ece 0x12d44c088df04fa 0xbb61df82ec997f 0x24245ce8cc191b2)) (q (w 0x32fc47f880d11ce 0xc424783bb0872 0x1ecc34d87150996 0x10740bd87a7123a) (w 0x24fc24283a10906 0x20f2661c62b0f52 0x2b7a662c9811546 0x167c4a983030cfa)))))) (q (q (q (q (q (w 0x2444474890b1997 0x121425a83a11986 0x24fc3d9869b0906 0x1f7a661c62b0f52) (w 0xf740d180691846 0x20044718c1b1042 0x134c65f84191302 0x12d423e849f198a)) (q (w 0x32fe07284cb0062 0x170c2f289c70cb5 0x187c0d189b309fa 0x2004471882118a6) (w 0x131c41245e580a2 0xe8c1df8a9299af 0x26cc17889589527 0x147c128860515b2))) (q (q (w 0x2a442cf856b190e 0x123a4acc0510c82 0x3642678c879526 0x1b6c1648bdc99b3) (w 0xefc252868b0f42 0x31dc2478a931966 0x2474265803112b2 0x335c1d080d901ce)) (q (w 0x17944c08c9d01ca 0x20ea164c0e50996 0xb2423f44a59546 0x36464342c9997e) (w 0x5e624a8178993b 0x13f43f584531551 0x336423f84b51846 0x5e446c81051092)))) (q (q (q (w 0x20b447f84cb0346 0x20344848cb381ca 0x1c5401882c9197f 0x24fc3d9869b0dd6) (w 0x1cd43d3891d0f52 0x2edc661862b0f62 0x190c59f42c98156 0x2f2427e865308ca)) (q (w 0x20bc2cf84c70346 0x203c48888e91216 0x2ac66180e50592 0xfe2164cbb70996) (w 0x2d3c18687890e7e 0x2e5416a8b690b36 0x70424187a302f6 0x166e2638c3e87f3))) (q (q (w 0x166c3c4c1991021 0x11a252c4a502f2 0x14023c48f0086 0x2d3e26984cf0802) (w 0x2d3c2528aa30fe1 0x132c01883a50752 0x16b261fc0e50382 0x21122d6c77d127e)) (q (w 0xea461f8b4f1546 0x2d5c26580310b5a 0x20fa5a7c77d0382 0x2d3c3d44c3f904e) (w 0x1e9c48e87b30dd6 0x24745a7ccbf0c56 0xfe43d887350f4e 0x1a6c3d4893f0efa))))) (q (q (q (q (w 0xc45db862b0f66 0x166c5754cbf8156 0x242c417850b0b5a 0x39465f880f1222) (w 0x2ac01882c907f2 0x24fc3d9869b176e 0xb2631587a90efa 0xc346178cbd06ed)) (q (w 0x1be410787670976 0x332c47f45ad8df6 0x10742d688df11ee 0x12145ca84b50742) (w 0x11dc22f46f98906 0x17402383db0596 0x1c6c00287471526 0x39c20086fb0dee))) (q (q (w 0xa140c8445f81b2 0xb2c107837706f2 0x4c0ef43798376 0x13f4198864308ca) (w 0x167c4a98adf17aa 0x5e44668c77103e 0x68c3c4447780a2 0x312223bc4770ecf)) (q (w 0x1fc43ff84c7032a 0xe8c23bc4770fde 0x21023c4c3a1082a 0x32f64028c49820a) (w 0xb0c018878908bd 0x190c3cd445f81ca 0x13f43ef846517aa 0xeda3cdc7d11846)))) (q (q (q (w 0x5fc0bc84fd0c1a 0x2f5418186430f6a 0x2aa423b8c1b12a6 0x132c055879b050a) (w 0x1ec439a82c3176e 0x1ea449f847f096a 0x2a3a23bc0510c56 0x1fbc3f8860d832a)) (q (w 0x8dc20a841908ee 0x32f422f847f096a 0x247437584cb0c46 0x13543d887350f4e) (w 0x134434086f901ca 0x24fc1648bb7099a 0x1ecc38a869b0f52 0x117e05580310c56))) (q (q (w 0x11de40481051089 0xb245db84d508be 0x2ac4406445f8156 0x1974055845f0df3) (w 0x80a22fc2c90d02 0x1a54101c40116d2 0x2d5c02380e701b2 0x134422f81c107f2)) (q (w 0x2ac01882c9099a 0x1ecc34d86eb176e 0x24743d4877d127e 0x2272164c62b0f4e) (w 0x332c4008b650356 0x5e466080a687f3 0x23fc454880d0356 0x29e1d0803107f2))))))) (q (q (q (q (q (q (w 0x242447189811215 0x5ec25a841d014e 0x29e2658483090a 0x68422fc61f1639) (w 0x6825b2c8a31662 0x314c5078c7712b2 0x336438d84151876 0xc45b284d3099e)) (q (w 0x39462780e70996 0x32cc40649598742 0x2566018895916cb 0x242c45288591051) (w 0x179260dc0511012 0x68445545e59302 0x12d42f28b648343 0xc460d895908fe))) (q (q (w 0x29c07281a10996 0xfe423b40a7923a 0x121425a83a11736 0xca44a943f98906) (w 0x256641b883d1022 0x2d963f7825b1001 0x25664ac81050ff2 0x14942838c851045)) (q (w 0x100400280470372 0x314c5078cd70b3e 0x394068803112b2 0x12d423f87890742) (w 0x39406882c312b2 0x299c416478988ee 0x1e2445489091256 0x133426883f901ca)))) (q (q (q (w 0x247426580a709aa 0x1a343c340a780a2 0x2da41d582b31766 0x704241848505a2) (w 0x3945a781a087f3 0x24740e0804707f2 0x1ec439a82c9014e 0x188c5db87a70dd6)) (q (w 0x1a6c3d4893f0efa 0x2ac018862b0f66 0x133426882028343 0x11c1fc80050342) (w 0xb2405381c116ae 0x2edc05580310c46 0x24fc3d9869b0dd6 0x1e9c48e87a90efa))) (q (q (w 0x29e31587b10e6a 0x232c26b816f06ed 0x1db411b85ad061a 0x5ec5ca841d0dee) (w 0x10d45898483090a 0x17820b7c685050e 0x1c6c0d0c417083e 0x39c21a8cd90407)) (q (w 0x10840de42c9899e 0xb2423f81bd846e 0xb260728435099e 0x187c33b83031859) (w 0xfe642586411262 0x82463280690fd9 0x6e412881df0c82 0x165456f865b0ca6))))) (q (q (q (q (w 0x1254229870b0bc2 0x1440cc84fb09fa 0x16b42bf880e8b5b 0x20ba1fcc28707f2) (w 0xfe42638cb70afe 0x39416184cb093a 0x1bda1fcc3a104fa 0xfe426b876d0342)) (q (w 0xfe614384350062 0x6f621a849f0379 0x6f423f83f91735 0xa1c48e80310592) (w 0xc2c1bb43f981ca 0x1784333841f109e 0x16b6143843518be 0x1b3c0028379008d))) (q (q (w 0x16b420b84010df6 0x6f41fc847f099a 0x10d40b780e50592 0xc414386851626) (w 0x1bac38a8bb70156 0x1ea449f87b30d36 0x1ebc3cc87a7123a 0x2c720b7c0a70c56)) (q (w 0xde630f82c986a2 0x6fc38d82ed091d 0x302a0dfc91d05aa 0x24c440788ab0356) (w 0xd4461e42ed80a2 0xbb448888a9101a 0xc24188895704ba 0x134c11b81bf0606)))) (q (q (q (w 0x6fe20e84b50062 0x203c176c1051095 0x228c598845f0613 0x6fe0df8b9b0996) (w 0x240c4508c7311fd 0x1e821fcc051100a 0x5ec0df42c5858a 0x6fe1fc8483090a)) (q (w 0xdba21ac4c71261 0x117c407882f0356 0x32221b7c8a31662 0x2c741a88c47141e) (w 0x13ea22fc6410c3e 0x1b140d585ad898e 0x117c40788ab105e 0x133c66c871b082a))) (q (q (w 0x132c018836f09a6 0x20b2367c0e701ca 0x2444454880d10b2 0x2aa43f6478780a2) (w 0x22ac60a86c51616 0x105420c845f101e 0x133c23f84b5046e 0x1e1c1b786cf09a6)) (q (w 0xc41fc81bf01ca 0x1442e9891d0996 0x1a6c3d38bb70156 0x1cd43d4893f0f66) (w 0x5bc053862b0f62 0xdbe02e83da837f 0x1e8415986951526 0xe9c12086650e12)))))) (q (q (q (q (q (w 0x13f424383db88a6 0x100439d819909f6 0xc43fc88a1106e 0x134426684d50996) (w 0x13f41ed875088bf 0x1cec20084cb182a 0x13540d584d1099a 0x1c05a43db820a)) (q (w 0x2afc2db80210046 0x11cc120871b0f9a 0x13f424d8453079a 0xf6c3f8819f09f6) (w 0x13542e984cb0062 0x3062003c4d1099a 0x161c40285d90356 0x117c00380238b0a))) (q (q (w 0xc4416a40078996 0x107400340b58376 0x188c2418485096a 0x1ecc35487a70156) (w 0x1ec439a87a9127e 0x5bc31587af0f32 0x29c0df867f176e 0x2474643871a800f)) (q (w 0x36407384d1099a 0x1fe408288368377 0x8a188c4d50483 0xd3c40843db99ae) (w 0x9e40d589ab071a 0x105c20f85e108bf 0x6ee07284d50376 0x6ec23f845f0379)))) (q (q (q (w 0x39418883db16ca 0xc4311800701a2 0x1ea449f84cb0156 0x18ac3d787990f4e) (w 0x19fc5db84d502de 0x19fc37c80a7037e 0x29c05581bf0cba 0x29e1598694800f)) (q (w 0x1e8c16883ab0ffa 0x24dc0e08483090a 0x2ab4247416f8062 0x5bc06c80e7074a) (w 0x1a6c3d4893f0efa 0x24740e080470062 0x18ac3d986eb0f4e 0x2da424f84ba8377))) (q (q (w 0x143b581bb08fe 0x704023816f01ca 0x2edc0558031000e 0x24fc3d9869b0dd6) (w 0x1e9c48e87a90efa 0x16ec66440078c56 0x19da0b7c61d0a0e 0x10020ddc61f06a2)) (q (w 0x6fe0188005126e 0x1761df805d07b1 0xb4624783d10441 0x1e943fc4311875a) (w 0x2d2c54489a687a3 0x2a3c40443d187a2 0x8401882a687b3 0x1b7c38c83110052))))) (q (q (q (q (w 0xc437d86f50dae 0x5ec3d986eb123a 0x24fc2418485083a 0x247449b862b0f52) (w 0x89636b8224854f 0xeb421c843706dd 0x11c112871f0df6 0x107415380090002)) (q (w 0x1cd4241848502f6 0x1ea43d886eb127e 0x2474018862b0f66 0x8960038bb70156) (w 0x214448184d51891 0x8a153c0510996 0x2c4c45083f90cfe 0x120c25a82a711ee))) (q (q (w 0x1ea43d7893f0f32 0x8e40288ff0996 0xc4647b88511205 0x2ac44580230c55) (w 0x307a011c007176e 0x1aaa011c023044a 0x8412f42258252 0x89434a836f8052)) (q (w 0x8dc36f876d09ae 0x107437d86f70802 0x1a621edc031126e 0x194c56f82350c8a) (w 0x14444389290cb6 0xa140c687b487f3 0x2c7c61183030fbe 0x2004471883d0332)))) (q (q (q (w 0x6e45ee848e886f 0x117e1d0859f15be 0xfe421b84b508ee 0x51c1b383a1096a) (w 0xa140c683fa87f3 0xfe438d43fb8d02 0x107437d86df046e 0x1b7c1b743f98062)) (q (w 0x1c26583f886df 0x135434086fb06de 0x1ecc37587a7123a 0xc45db84d10c56) (w 0x14121fcc41d0156 0x91410444378cca 0x317c2ed83d5109e 0x9437d8287086e))) (q (q (w 0x9141fc86f8848b 0x1a0437d836f0e36 0xc41ed865d09a2 0x1ecc37587b10156) (w 0x8c3d38025123a 0x2edc0bd87af0f32 0x24fc2418485083a 0x123a122c62b0f52)) (q (w 0x24dc38d836f877e 0xb2443f43db8002 0xb2630482b7112a 0xf4416482b71125) (w 0xa4010820503ca 0x135c1128695003a 0x20d2102c4cb0062 0xf463fb82c9820a)))))))) (q (q (q (q (q (q (q (w 0xfe644e845f1149 0x6ac1c48c07071d 0x1441fc832311da 0xf5411043f987a2) (w 0x2fc1fc84370fca 0x1ebc3cc86950e36 0x51c37d86df0dae 0x1bdc3b6820509aa)) (q (w 0x10741ed8401046e 0xc43d3891d004a 0x12140bd8483096a 0x1ecc37587a9127e) (w 0x123a05fc62b0f62 0x2fc014802105de 0x2474012841d07b6 0x5ec24180310f4e))) (q (q (w 0x1bac3d4893f090a 0x13545cd862b0f66 0x100411b876d040a 0x10741ed82450dee) (w 0x24fc242817b0906 0x8c01287b10f52 0x1ecc37587a7123a 0xc45db80070c56)) (q (w 0x1e9c48e89370156 0x163a011cbb70c56 0x2c740de80bf8672 0x288c30f82870d0a) (w 0x12d426588951116 0x1745d8841082f7 0x35c0718b6b008e 0x1bdc11b86d70e4a)))) (q (q (q (w 0x1dc2102c47d0df6 0xa9c47b42218bca 0x12e41028245900a 0x12d426580310442) (w 0x6f2153c4d3093e 0xa1c34282050972 0x1bac26982a71626 0x1ec439a87a7123a)) (q (w 0x1ebc3cc817b093e 0xc431587b30e2a 0x9f44c0830882f7 0x5540a887b4840b) (w 0x132c0bd820482ab 0x41c3b9417b896a 0x2acc153c101040b 0x224c40688e7056e))) (q (q (w 0x130c091827a85df 0x2254511888f097a 0x924427427b80a2 0x317c1bb85db082e) (w 0x16cc13d82870d0a 0x187c33b86730672 0x328a124c8950c82 0x9ee26784d307b6)) (q (w 0x238a188c0510621 0x2921eac9810de6 0x242c1fcc8db0d8a 0x9ec1d183d5101e) (w 0x9c018822101ae 0x132c06882ef0622 0x1b5c36f82d08443 0x2ba41ed871b04f7))))) (q (q (q (q (w 0xb4626784d3004e 0x1dc447e878d1051 0x14465343d58dba 0x2cfc22685ee8823) (w 0x167c2b58471173a 0x23a448588db097a 0x10541d18411101e 0xc4188822105a2)) (q (w 0xe8406882ef0996 0x1a140d082d08443 0x9241108b13050e 0x132c01884d3099e) (w 0x24743d986eb0e2a 0x11fc3d787990f4e 0x24fc06882ef02f6 0x21120d0c62b0f52))) (q (q (w 0x8860288aa310a2 0x92601889e9091d 0x3441778221087d 0x236c02382488443) (w 0x6644df81790372 0x344407884b1216 0x10fc1ea80d70442 0x2042110c0d105de)) (q (w 0x187c2bf8677017e 0x1c54320899b0c82 0x1a14184862b0f66 0x68421f8221050e) (w 0x1bac265817b08fe 0x24743d4893f0f66 0x344177862b0f4e 0x22541bc887e817f)))) (q (q (q (w 0x2d7c65388aa82f7 0x132c17780bf02f6 0x9ea05fc05101a2 0x9c1d183db0df6) (w 0x2aa43eb41a18062 0x13f461184530443 0x22140d0847f096a 0x222c265888f02f2)) (q (w 0x92641a87f70332 0x7c01881a10405 0x11fc0aa81bc803f 0x92400fc287003e) (w 0x1ecc37580311116 0x1e9c48e87a9127e 0x1ebc3cc87b10e6a 0x134426684d50c56))) (q (q (w 0x1c6a0aac0bf0d02 0x80e01380310342 0x26fc124c1b9008d 0x8ac01280c10d86) (w 0x9648e80d10062 0x20a440f819902f1 0x1f44618422b9022 0x35c34983fb0f36)) (q (w 0xb740dc80470456 0x1bac068803111fa 0x18ac3d3891d0f66 0x182c28f427b856e) (w 0x167c5ea856b05a3 0x9ec40088090ffe 0x123a13dc0270742 0x11c34587250782)))))) (q (q (q (q (q (w 0x8ac16e80d70372 0x247406884cb0062 0x1bac15b84d109aa 0xbbe31587a70f66) (w 0x147c2e2860b181d 0x167c2b584710bde 0x200440487ff18fa 0x9ec26384bd05de)) (q (w 0x10540d083a10996 0x134401380250406 0x1e9c48e84d5099a 0x14431587b30dd6) (w 0x9e06b8b6a804b 0x10643cd8aa90455 0x9c11b8829082a 0x23f416e81b9008e))) (q (q (w 0x68615b84b501a2 0xc0c3da82850f99 0x2a3c4a9817f033a 0x6843f888011012) (w 0x1ecc37580310c46 0x1ec439a87a7123a 0x1ea449f847f096a 0x9426582450c56)) (q (w 0x1a0426884cd09aa 0x7a012c155017e 0xc434080251626 0x1ea449f87b30dd6) (w 0x1ebc3cc87a7123a 0x2fc26884cd0c56 0xf445af8240803f 0x2f14023402581a2)))) (q (q (q (w 0x135400f802482ab 0x2fc26a8b9b017e 0x8c0038bb70156 0x8e0a98ad6803f) (w 0x9630e85c91365 0x2fe4078c571155 0x1440d58a470711 0x77e2d581de8343)) (q (w 0x2252101c5c71771 0x16ec10140bf817e 0xd2a101c61d1366 0x14411d422b80a2) (w 0x91602889a08477 0x271a13dc0510691 0x14418c42ef80a2 0xc660288a4e8613))) (q (q (w 0x27721a4c051146d 0x144532434b80a2 0xf6e02889f687ab 0x29f220ac05112d9) (w 0x144565445f80a2 0x121e0288ad088ef 0x2b0226bc0511375 0x144582450580a2)) (q (w 0x4e02880128b1f 0x1cda2f2c051161d 0x1444b4460980a2 0x5e02880168ccb) (w 0x22ca00cc0510031 0x1440cd467380a2 0x1a660288b6c8337 0x2fa2354c051148d))))) (q (q (q (q (w 0x14414946ab80a2 0x1b0e0288bbc8527 0x2ed2367c05117fd 0x1445cf46d780a2) (w 0x1bce0288be28dbb 0x299a1aac05106a9 0x14442e470980a2 0x64e02881928e3f)) (q (w 0x301a392c0511615 0x1445f9473780a2 0x1db60288c808ed7 0x217a3b8c0511295) (w 0x1440cb478980a2 0x1e6e0288962832f 0x32c23d0c0511971 0x1444f847e580a2))) (q (q (w 0x7e0fe801e80a3 0x2c4c475882711ed 0x53c0b847fd9206 0x308c3eb41498292) (w 0xe341368a4c829f 0x1fc20d0c1ab0342 0x19e2413c1ab033e 0x1e3a0d0c6a90342)) (q (w 0x41440846798026 0x214614385e08d53 0x52424782610819 0x255c393868d0146) (w 0x1e82051c73b175e 0x2d7c0bd41498eba 0x3332130c9010f0e 0x123c21c8261099a)))) (q (q (q (w 0x247424180d101ae 0x18ac3d487a7127e 0x72c01880070012 0xe940fe8bb70996) (w 0x228a130c01f0752 0x21665cd843f16be 0x2d7c5fd881311e5 0x5ee0bd88929027)) (q (w 0x21fa409cbdb1026 0x11c0dc8813137e 0x134c267873b0d1a 0x204e265803110b2) (w 0x2d7c406810514e9 0x197426a824107a2 0xeac1d482611026 0x7f40e58007176e))) (q (q (w 0x24743d986eb003e 0x24fc24180d10f4e 0x24fc23f862b0f52 0x2e2130c62b0f52) (w 0x40433d8773092a 0x2d2c0d588d3020e 0x22ac2828b1e90b3 0x38c409485d9152)) (q (w 0x12e424280d101ae 0x5ec42e88e110b2 0x1e9c375893f123a 0x132c31587b30f52) (w 0x7c2858261096a 0x7f40e58bb7000e 0xf444698b9a82f7 0x72c0bd84d50482))))))) (q (q (q (q (q (q (w 0x142c0fe8bb7000e 0x5ee13084b5003e 0x103439082871211 0x1c9c479848f0776) (w 0x133c120c4950e76 0x20345cd88d909a6 0x1bac0e58031176e 0x27943d3891d0f66)) (q (w 0x24fc23f83a90742 0x7f40bd862b0f52 0x1b844074261803e 0xf4420882ec87a3) (w 0x1e843ae84d68dc3 0xadc500871e8e43 0x120c0688bb70996 0x204e31587a9127e))) (q (q (w 0x35c16e82490d19 0x1cec4098b73056e 0xc437084d3099e 0x1ecc3758bb70396) (w 0x120c06887a7123a 0x24fc23f83a90756 0x7c0fe862b0f52 0x11c445c424984c2)) (q (w 0xc1c05146e188a6 0xa1406b8375061e 0x6a40d187d7102e 0xce437084ff02fe) (w 0x12544d98b1d0b66 0x221430f84d3099e 0x9243fb8895087e 0x72c018800704c2)))) (q (q (q (w 0x1bac38a8bb70996 0x1e9c48e87b30d96 0x279424187af0f32 0x24fc23f83a90756) (w 0x7f40bd862b0f52 0x6541b940a3803e 0xa542df8a768493 0x214426b880903ee)) (q (w 0x6e42898803169a 0x1a3422e87cd008e 0x9243f780d707f6 0x1bac28587f70fe2) (w 0x1e643d3891d0f66 0x1cec26a83ab0f5e 0x134437a87450df6 0xc4266847f0752))) (q (q (w 0x28c32e86810df2 0x24fc4f2848301a2 0x7c0bd862b0f52 0x7f40e58bb7000e) (w 0x1a3406b86a884c3 0x23f416e81b9008e 0x24743d986eb056e 0x1cec26a83ab0f4e)) (q (w 0x133423f83a909a2 0x197434086f90062 0x24fc24180d10146 0x7c0bd862b0f52) (w 0x9840fe81cb176e 0x28c26a82610592 0x28e0fe8007176e 0x98630f8c470ced))))) (q (q (q (q (w 0x203414ac641127a 0x1dca1b9c7f7101e 0x12540d18a730202 0x5c419d8b928a27) (w 0x1c9c2478045081a 0x52c0a88ae90e76 0x144c41684b9004e 0x72c01888d9020e)) (q (w 0x24743d986cb0dd6 0x127c0bd862b0f4e 0x1160fe8bb709a6 0x308c4848adb1651) (w 0xf7455481ff0fd6 0x20b45b4853b0346 0x11402e8027046e 0x132c0e5803108fa))) (q (q (w 0x1cd43d4877d003e 0x18ac3d787990f62 0x134c24f84b502f6 0x19ea022c1fd176e) (w 0xe841d283a90482 0x2e6c2698045090a 0x1bac00f850b0062 0x24743d4893f0f66)) (q (w 0x127c0bd862b0f4e 0x132c05184b506e6 0x7f40e58007176e 0x3440aa8026808b) (w 0x1ecc37581cb0062 0x7f431587a7123a 0x123c0238ccc8297 0x160a0a8c2dd0372)))) (q (q (q (w 0x3ac0798775007a 0x52c24283a502a2 0x24dc14a8b490972 0x7c0188045056e) (w 0x1ea449f87b30dd6 0x127c31587a7123a 0x132c05184b506e6 0x7f40e58007176e)) (q (w 0x5465288888808b 0x5562d9853b0f16 0x7fe24a86e109ed 0x27ac02e802714dd) (w 0x55411b81ff110a 0x187c26989b30b66 0x1144498895087e 0x72c018800706e6))) (q (q (w 0x24fc00f850b0996 0x1e643d887350f52 0x12d40bd862b0f5e 0x7f45db80a3093e) (w 0x19740e586f8808b 0x5ec022868103fa 0xea4595824882ab 0x142c01882370fde)) (q (w 0x143c011837683ff 0x308c4048023850e 0x1bec1fd87cd033a 0xc43f881ff0972) (w 0x1c5400f84cb0396 0x1e643d4893f0f66 0x127c25a862b0f5e 0x2edc26884d50146)))))) (q (q (q (q (q (w 0x5ec022868103fa 0x3444df41ff82aa 0x2da41d481b9090a 0x9063be893f046e) (w 0x72c0188023176d 0x1ecc38a87a9003e 0x7f431587af0f32 0x4143a840238d02)) (q (w 0xcee15b87c1024a 0x103642281030eed 0x1034611894f0fb9 0xe9419d80eb01e6) (w 0x8c15b814b090a 0x12e437d83fb0fa2 0x72c01881ff0482 0x24fc00f850b0996))) (q (q (w 0x127c25a862b0f52 0x2edc26884d50146 0x52e0bd804503fa 0x166c61182211109) (w 0x14ec2108851111e 0x12d411b88170752 0x223c1fd814e83ff 0x7fc25c80230df6)) (q (w 0x52c3fb88350332 0x1354268868102aa 0x28c25a849f008a 0x132c0e58031000e) (w 0x1cd43d4801f176e 0x18ac3d787990f62 0x1dca011c1fd02f6 0x12542d640458032)))) (q (q (q (w 0x6400b87788147 0x130c101814b8026 0x6ac2f2414f897a 0x1ebc3cc87fc82ab) (w 0x132c0aa88a10c56 0x201400f850b176e 0x7f4003888b0396 0xcea0bdc02311fe)) (q (w 0x142c24189e501a2 0x7fe40288410332 0x305447b8b131141 0xe944688495129e) (w 0x1e640ff8b89096a 0x1ea43d7893f0efa 0x135442081990c56 0x8c402888b02f6))) (q (q (w 0x2edc00384cb003e 0x1fd2003c1fd0396 0x8ca00fc0070156 0xc7c4f640238542) (w 0x2ae15b871f039a 0x16c20bdc1290185 0x17e41f889a30856 0x72e15084710af2)) (q (w 0x31aa0ffc0ab003d 0x22a2101c1f10ac2 0x7fe48884cb03fe 0x120c110c0e11125) (w 0x203431587a9127e 0x334c40741ff83fe 0x1c43d4241912a 0x279417f88d88677))))) (q (q (q (q (w 0xfee31587a9127e 0x10361508aab08ed 0xe341c7831f0455 0x293411583888857) (w 0x10ae215828d052e 0x6ac10880d107f5 0x319a0ffc1ff0676 0x28b21fdc0870af2)) (q (w 0x11de24a808707ca 0x11c4633873909ed 0x7fc454450f8af2 0x7542b68b7e83ff) (w 0x30a406e8b5c8a27 0x14ee06888e7101a 0x160e0d3819f1021 0x7fe00f81ff0a75))) (q (q (w 0x84229dc1e91499 0x88440641ff83fe 0x6400b86788443 0xe3c14b822a8b5b) (w 0x7fc11045b18712 0x6ac0d041ff8422 0x20b20d0c4cb01a2 0x64e26588490326)) (q (w 0x24fc48e8c9d08fd 0x18ac46c87a90f4e 0xc40c984cf05fe 0x6ac44980e5021e) (w 0x7fc19d80d10342 0x64e45482111222 0x686068839713cd 0x7fe0c984cb06f1)))) (q (q (q (w 0xcee13d87710709 0x34406e8397105d 0x67c1c44679901e 0x842354c84b1662) (w 0x188c28581ff0cf2 0x2d2a33cc1930996 0x1b860688b6501ca 0x344443825b13cd)) (q (w 0x30a42f946f981c2 0x1b8406e86f90646 0x132c311821101a2 0x17ce33c801f0326) (w 0x257233cc3170ee1 0x643a146d78dae 0x1dc41c646e18026 0xc9c18b86f98456))) (q (q (w 0xc8c36b47278b62 0x1ce60d587268daf 0xe240b282f90ee1 0x20bc19484c71356) (w 0x43c06880bf01ca 0x191459940bf8356 0x28e43b886651062 0xc8c4fc894d051a)) (q (w 0xe241a387708e77 0x1dc45844743871e 0x1d163a18317090e 0x7fc43e80bf0421) (w 0x2fe0c980070be6 0x9820ffc0d10821 0x206450789310662 0x132c0ff887f01ca))))))))) (q (q (q (q (q (q (q (q (w 0x64c45582110c82 0x5dc06440bf817e 0x8ec15e830105d2 0x38441a40c98c3e) (w 0x10c24741778fe2 0x34c64786950327 0x148c2ad88f283ff 0x84633d81d5153e)) (q (w 0x3152130c08507e1 0x5c02245f38ab6 0xc2c37740458026 0x7fc20046ef860a) (w 0x2e0c444478b975e 0xc2448947c1891e 0x42c08481e90ee6 0xadc30f836105d2))) (q (q (w 0x134c267878a8ffb 0xea441687fd1092 0x120c23f848101ba 0x1e9c35d893f123a) (w 0x2fc31587b30f52 0x2444462800710f6 0xb8412b871e8903 0x4043b981d30076)) (q (w 0x95e04382b7020e 0x344546850f15b5 0x19ec24a808704ae 0x95e003887b0742) (w 0x80e1dd820311e5 0x143e24a80871459 0x189456d8203091d 0x1d3449f891d0f52)))) (q (q (q (w 0x1204406825708fe 0x21ec05f84cb0a16 0x2ada12bc911000e 0x21ec12b88e71956) (w 0x336446c4257800e 0x68c08282ff1092 0x384072880d105a 0x2474241847f01a2)) (q (w 0x224c3d487a7127e 0x21ec46282570c56 0x130c63e4257800e 0x2c742e485c70eda) (w 0x1206320861d1366 0x1e2e2b6859f0a4d 0x1c82409c5a918f9 0x2a340688b511402))) (q (q (w 0x187c3c688090d0a 0x1c8615b880f0c82 0x25fc500871f105d 0x24fc24180d101ba) (w 0xadc390862b0f52 0x1c8612b80bf0996 0xfea42cc19905fd 0x30dc23f43fb892a)) (q (w 0x190430f814890bb 0x1c7c49f8c0c8293 0x1c43e862b0f52 0x41c1cf485f856e) (w 0xa5425e847b164e 0x189c15b841101d6 0x217c31389a710be 0x1c8612b84cb0e42))))) (q (q (q (q (w 0x217e40480e1111d 0x279c3f780e50fed 0x221c07088009147 0x21b40d180a29167) (w 0x22e661f88448147 0x131c62382ef0cbd 0x24fc24188a310be 0x2c741af862b0f52)) (q (w 0xbbc498465f8c3e 0xd7c470c4c71197 0x2a344518b1d1203 0x197e30f865f0d0a) (w 0x20544148477103d 0xc43b38cd90346 0x331249ec0e5021e 0x211465b84a513ca))) (q (q (w 0x21dc17f88d4894b 0x16ec0bc88ce9297 0x24f42528cd91296 0x120c23f80d101ca) (w 0x1ea43d3893f123a 0x2a8c4d981510c56 0x43c018861f000e 0x2fc12b87210cbe)) (q (w 0xad431f41518996 0x213c286830715d2 0x177c2ed837b082e 0x205c3eb80d70516) (w 0xc40bf81a30352 0x1e9c546865f021e 0x1ebc3cc87b30e2a 0x18943d4893f08fe)))) (q (q (q (w 0x133c26981510d0a 0xce44d985b3087e 0x2fc58e8c47047a 0x1c8426582570c3e) (w 0xad63e089ea82f3 0x1c432817905fe 0x132c12b87210cbe 0x1e9c48e8a8d01a2)) (q (w 0x18943d4893f08fe 0x5e605f81510d0a 0x3fc22982791669 0x7c42b38915195e) (w 0x204465b88ca894b 0x187c58e835f0afe 0x6a44c687ce8a1b 0x205231fc17f0346))) (q (q (w 0x232c40f40a38146 0x18fc05182ff18ee 0xce41af850d19b2 0x11fc0bc80e5163a) (w 0x1e9c068893f123a 0x1a143128a8d0f52 0x197c087803102a2 0x2fc26580070c3e)) (q (w 0xbb2051c72104ae 0x68c17f88db19b2 0x11fc06880e5105e 0x1e9c49f891d0906) (w 0x90444a862b0f52 0x1c84051887d1192 0x1ff441640a3800e 0x52426b40bf9092)))))) (q (q (q (q (q (w 0x52615b8b511402 0x54615185790439 0xcac1848c471795 0x187c15b817996a2) (w 0x1ec37382e08483 0xa5443d4257839a 0x34412042ed800e 0x2fc05588a90b1a)) (q (w 0x20b205fc147162a 0x5fc5b042418d9e 0x18fe0c58b608657 0xa54195842b1152) (w 0xdcc05f824101ba 0x7c447940bf85da 0x311c12b87728483 0x187c15b82e90202))) (q (q (w 0x812120c1070482 0xa5412080eb01e6 0x12d426582ed017e 0xc9437c40bf8146) (w 0x7fa102c5b1062a 0x10045d7858d01be 0x22220ffc0a3093e 0xd7c3b6424198f2)) (q (w 0xbb632082578cee 0xefc01343158c3e 0x24fc39a848507ae 0x224a192c7a90f62) (w 0x132c05f861f05da 0x8ea05fc0a3096a 0x1dca195c28f0532 0x6f21b9c8490216)))) (q (q (q (w 0xcfc4ab442b8516 0x1ed43d582b1047e 0x1ecc34d8c2f05aa 0x60c18680e50c4a) (w 0xf461e8880c8b63 0x1d92102c1a70409 0x2fc070862b09d6 0x2c741af88ca89d7)) (q (w 0x1fbc30f880d0cbf 0x28c25a84cb09d6 0x1b9e49b8bae89d7 0x1e9c49f891d0ef6) (w 0x2fc24f862b0f52 0x1be605184eb0972 0x1c8640683790ff1 0x200a3b2c18116c1))) (q (q (w 0x16c434288091856 0xc440687210c82 0x12e437c84d30eca 0x127c26584eb01ca) (w 0x277a275c0bf0146 0x6ec1c68337052e 0x1e1a0ddc3510e86 0x28c25a84cb062a)) (q (w 0x20b219bc4eb021e 0x68c37cc61f05da 0x29a390c4b50996 0x6fc24282cf074e) (w 0xc4269840106de 0xe9e2868b86814f 0x143630f865f10f5 0x242232fc31511b1))))) (q (q (q (q (w 0xc541018adb0856 0xf7434586a100da 0xbfc32f836f07ae 0x34407380d90a1a) (w 0x8dc20c841d090a 0x132c00383a709a6 0x43c018849f096a 0x1e9c48e87a9127e)) (q (w 0x1ebc3cc87b10e6a 0x13ac19b87210c56 0x132c37c80a3017e 0x22a2101c0a3096a) (w 0x28c25a84cb062a 0x29219bc4eb0356 0x1a144368877092a 0x20cc26985b1014e))) (q (q (w 0x43c01884cb000e 0x24fc3d9869b061a 0x18ac3d3891d0f52 0xce44c688b8814b) (w 0x21243e8861f163a 0xe9e0cc817f0996 0x9fc3ee84770fcd 0xfa44ab833f06ea)) (q (w 0x16c405386850e36 0xa405283a709a6 0x247461782d50562 0x1e9c38a869b127e) (w 0x262c31587b30f52 0x6640d48337061a 0xc424f84b502fe 0x2fc07284eb021e)))) (q (q (q (w 0x29605182030972 0xcde43d857f1065 0xe9e43d837910cd 0x187c17681bb1151) (w 0x12d42658007074e 0x80c05f81470586 0x233a0ddc0a50146 0x236446a89b30b76)) (q (w 0x29c34284fb092a 0x187c37384d30b62 0x1e9c34d893f123a 0xc3431587b30f52) (w 0x80c25c80a50376 0x132c275810f0062 0x2fc051849f096a 0x2fe0ea89ec814b))) (q (q (w 0x6ee1ae83590475 0x80e36289ad134d 0x69c176c0c511d9 0x2f6c215c73b074f) (w 0x11de4558911112a 0x13ae0d383290e85 0x67c119c6790465 0x1d9442586a90a1b)) (q (w 0x11dc07084eb105e 0x2444003887d1156 0x121223bc0a5101e 0x24dc0688237083a) (w 0x28c24f814712fe 0x197e05289111192 0x24fc32f8591105d 0x18ac3d3891d0f52))))))) (q (q (q (q (q (q (w 0x1646052880f08ee 0x121420e893703fd 0x24742c8889501c2 0x1ea43d386bb127e) (w 0x203c23b862b0f66 0x7fe05288c90146 0x22ac23bc1ab0e89 0x197e31389a68b23)) (q (w 0x2940ff800710fa 0x29c1fc89bc8cf3 0x134c25c830d0b62 0x6640d1884b105e) (w 0x232424f84b50996 0x24fc3d9869b021e 0x18ac3d3891d0f52 0x7fc2c88679112a))) (q (q (w 0x294003887d1222 0x9e41ba43f98146 0xb2c1168187042a 0x2da40e2806d0372) (w 0x1a3434388e90d3e 0x23d406c81f118f2 0x10741b7848507ba 0x20bc11b82030832)) (q (w 0x1c5408788c9093e 0x1ea43be893f0f66 0x741fc87b10e6a 0x41442589a700f6) (w 0x1e9c48e848f0776 0x164433c88950c56 0x1c43e891103fe 0x13ea0e2c0a3014a)))) (q (q (q (w 0x12e418680a70d8a 0x132c082884b038a 0x1a6c087849f096a 0x24743d4893f0f66) (w 0x19e444a862b0f4e 0x21f448881ff0b22 0xfe405180a5000e 0x18ac3d3891d126e)) (q (w 0xa3414b80c88147 0x2ce2052c351070e 0x9b426b40a78982 0x11ac65086550bf2) (w 0x170c2fa40c98b4a 0x109418d84d70656 0x19042d286530caa 0x7fe0e689ec838b))) (q (q (w 0x4c00c80170035 0xfe6128865a8407 0xfdc02785670795 0x109626e84ef07de) (w 0x982051c0a3176d 0x279441e426188e6 0xe84108449f9076 0x11c42bc85f68423)) (q (w 0x16c625b8a928b23 0x5ea32ac0290b31 0x12410a417b8566 0x1a3601288ca8cf3) (w 0x118427785cd1365 0x11861f983ef0ace 0x15842dd82990be1 0x1a36263868c8d53))))) (q (q (q (q (w 0x1db2362c0170dc1 0xd1c11d46e18f5a 0x1be61c38b990dcf 0x1c8645f83230542) (w 0x20ba3c3c3ab1945 0x1eae06880dd12fe 0x13543e0c1051065 0x1c00f8bb70fa3)) (q (w 0x2fc440647e78146 0x25fc40c47fd8ff2 0x220a465c8a91173 0x1de63bc89378ace) (w 0xcea49ec1f11821 0xcee0b28137826e 0xe14217829f012d 0x4dc13d833b02c2))) (q (q (w 0x25c1cb8a74812f 0x2a5441641378996 0xb840e681d3026e 0x4de5ae85831852) (w 0x37440688271529 0x22e209bc0d1026e 0x1fe40b0c8a901ba 0x24aa09bc0d1026e)) (q (w 0x1cec406433b96be 0x21240848372870b 0x10be17081d3152a 0xadc0848aed06e5) (w 0x10be21783231092 0xe9c495433b8676 0x123c02a8ccc874f 0x6f41d281890226)))) (q (q (q (w 0x24743cc84851652 0x1ebc3f586bb127e 0xa7c3d987a90f4e 0x2d043128a8d04f2) (w 0x2124473890915c2 0x197439d83db118a 0x28c26884cd09aa 0xdca1c2c0bf070a)) (q (w 0x1dc40f48c83018a 0x1cec1c28313149a 0x197409b833b074e 0x1f9c05184d50c46) (w 0xcee084876e826f 0x28d21c2caef0216 0x1e0444f43a793fe 0x3143b7458389ae))) (q (q (w 0xadc4ff810b104f 0x20dc15b83850b06 0x13543f381371152 0x96c0d041378146) (w 0x1d0a0d0c0d11146 0x20d4119c19f0466 0x4dc43f88930b07 0x4de05184d50fce)) (q (w 0x1d0a45ccb5f1059 0x3745ae88b9034e 0x22e63f380d10ffa 0x25661918a7912c1) (w 0x258e0f481f11339 0xa842c889a90396 0x14c0bf81128397 0x144c33d81cb07b6)))))) (q (q (q (q (q (w 0x12141d0895915c2 0x1d6c25a86bb127e 0x2a0c24689330ec6 0x2032289c65d0ffa) (w 0x25540e5442b8856 0x14c03388d90af2 0x5fc0d681130fd6 0x72e57082a107b6)) (q (w 0x191411d87711731 0x72c19188bf12c2 0x24cc3b184b50d76 0x144c2158a83091a) (w 0x22e43f380a30cba 0x3440b041cb826e 0xadc4ff882682c3 0xa3c641833a8857))) (q (q (w 0x42c21584d703d2 0xe14541867f114a 0x144e180823a8677 0x44c0f4828f13dd) (w 0x275c0c084d70af2 0x22a455b88cb16a2 0x15e4195821c904f 0x275c32281ef00ee)) (q (w 0x10ae05f86570856 0xa3c08980530429 0x135c16b818103d2 0x24fc413842b0e96) (w 0x1d6c25a88a50d76 0x12344998a970ec6 0x584454833b106e 0x1f9c05181cb0ff2)))) (q (q (q (w 0x13ac4494161826e 0x201a0e5c87f1146 0x15e42c889a912c6 0x14c03383a1110a) (w 0x24fc1508113090a 0x1d8c3ad888f0d76 0x8cc41a848d152e 0x13ac3eb88170312)) (q (w 0x1fdc0e588930e4a 0x197409b816110fe 0x1a5a09bc7e70146 0x1fac3d48459064a) (w 0x2b8414f882d0c4a 0x10340cb80971212 0x1cec46c8a750cf6 0x30a40e681d305fe))) (q (q (w 0x43c018865d05c2 0x25e05181ab09a2 0x9e013869516e9 0x13540d580d1085d) (w 0x84424241618146 0x2b8431287a9127e 0xc8c53a82ff081a 0x28c0d5865d012e)) (q (w 0x1cec1b9409782c2 0x15cc3b8821e82c3 0x5820cbc1d51062 0x6ac04b80eb01e6) (w 0x28c26a81370fce 0x38c06b8026812f 0x13541c28836804f 0x191411d40d78146))))) (q (q (q (q (w 0x3cc081876e81c7 0x25c41b80d701d6 0x28c26a81370fce 0x35e14b827a812f) (w 0x40e28682fb071e 0x261c43f88351126 0x1f9c05184d5012e 0xd343734097826e)) (q (w 0x72e0d5813682c3 0x74c108cb5f054d 0x2534570429785c2 0xf6c5708ab0853f) (w 0x28c32e82970646 0xa5e3f381370396 0x197439d829f1505 0x1cc10a429f8146))) (q (q (w 0xb5c3b9877103d6 0xa7c1918313149a 0x72c14b80eb01e6 0x1ce04b81370fce) (w 0x4dc03986270f49 0x25c54140738fce 0x224c379888e812f 0x261c43f80970cfe)) (q (w 0x1ce051813700e6 0x1c00f87d10145 0x28c03986811506 0x11f41d586d8812f) (w 0x37c34a4137800e 0x4dc3f141cb81a6 0xe7c3bc8768826f 0x207c49b882283d7)))) (q (q (q (w 0xa7e1d2893a852f 0x2bbc08581090f09 0xf408481ea85f7 0x2082192caef0396) (w 0x1dca19dc8e712fe 0xf044bf803d0212 0x10043348503052e 0x2bbc19d83250e56)) (q (w 0x1df449f82fb01ba 0x28c26884cd0f52 0xa5e55b83bb072a 0x212406e897f1021) (w 0x28c26a82970fe2 0x1ecc35d8136852f 0x1214546841d0802 0x134426687a9127e))) (q (q (w 0x1e9c48e848f072a 0x4de05186810c4a 0x1ed2192c2fb0fe1 0x7240888243047e) (w 0x1b4420c8b6907ba 0x72c343847f0802 0x3741df8a930676 0x1c14b80d301be)) (q (w 0x1cd43d4877d127e 0x133434086250f62 0xc9455b839509a2 0x1cc04b80a309aa) (w 0x121414f813681a7 0x123c1ca832501a6 0x1ea449f87b30d76 0x1a0431287a7123a)))))))) (q (q (q (q (q (w 0x28c26a809700e6 0x31401680f681a7 0x1ffc40181f10ace 0x200c63c8800805b) (w 0x123c1dd802d074a 0x8dc0a3863f123a 0x1334546841d0f4e 0x344242839309a2)) (q (w 0x1a0431287a9127e 0x25c03980d30146 0x1e9c48e836e805b 0x37e083883881a7) (w 0x135457781050202 0x25e04b802d0146 0x3cc075810501bd 0xb405184d5012e))) (q (q (w 0x28c03986811506 0x25e0ea8c54805b 0x654082849b09f5 0xf340698027102e) (w 0x133426588810c46 0xb426a883509a2 0x24fc23f84b5090a 0x1cc34086250f52)) (q (w 0x2a3c44740278146 0x2f412981e281bf 0x11cc64b821900f2 0x18840f88567010a) (w 0xa2c2d988890fae 0x37c0de85d904f2 0x65411b84210832 0x21643fb88a301ba)))) (q (q (q (w 0x34425a8027110a 0x24fc311848508fe 0x18943d787990f52 0x219444080730d02) (w 0x134426684cb000e 0xb405184d5106a 0x31e452d8c96804f 0x135416440bd8c42)) (q (w 0xad206fc02d0146 0x9843eb40eb879a 0x159c0218119031e 0x22041d48889199a) (w 0xeec44287f70742 0x44412088868223 0x3ac3d986bb0776 0x1c43284cd09a2))) (q (q (w 0x18943d3891d005a 0x123c05180730d02 0x1a0431287a7123a 0x37c01380a300e6) (w 0x136c26f85ac804f 0x1a040138a82805b 0x2112013c0a300e6 0x8542b08279037a)) (q (w 0x20f45b481b90436 0x41441f81f118f2 0x123c1ee83bb00a6 0x121407281bf0832) (w 0x1df448e87350f32 0x1ec43d780d3127e 0x9c31287a90f4e 0xc405184cd09aa))))) (q (q (q (q (w 0x6ac3794073821e 0x212441b884501a7 0x227c11988f281bf 0x19fc08280de81d7) (w 0x28c26a80730d02 0x228c621817680e7 0x18943d4893f090a 0x135426580270586)) (q (w 0x188c24d84b50146 0x6541ec4111879a 0xb0c07088a302ee 0x4de33f89650233) (w 0x132c01386230222 0x1cc25a80a309aa 0x41441d407390ba 0x344072876705fe))) (q (q (w 0x1cc26a802712ca 0x140c33441118146 0x159c66385351166 0x16cc401862103e2) (w 0x108420c81190bb2 0x38407287ff046e 0x24fc3be8799090a 0x189446387a90f5e)) (q (w 0x132c01382c30c46 0x28c26884cd09aa 0x8cc3fc41cb896a 0x4dc0e54219901a) (w 0x135426580270c46 0x12d408880730146 0x119427e407390ba 0x7e3e0801e8223)))) (q (q (q (w 0x28c26a800700e6 0x4de1598c8680e7 0x1e9c34d891d185e 0x9c34086250f66) (w 0x72e1c980a3099a 0x123c1dd8c79107d 0x18943d3891d047f 0x72c41e80df0cfe)) (q (w 0x10742688237074a 0x28c26a8393099a 0x9865a383768483 0xa5e1f4820f18c2) (w 0x17f415880290e36 0x1a6c4938c2f05aa 0x18943d987a70e2a 0x211441b867f061a))) (q (w 0x20ec3a883fb182a 0x1bec08282370482 0x9c25a847d083a 0x134426684d50996) (w 0x1cc1c983a10146 0x483 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1842008535035191302),(3,8121024553),(5,120960776265888),(6,1805979735667294212),(9,119860593524869),(10,995384038536683655),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(15,756671264831373342),(17,1085473624411078815),(18,1148557008704356527),(19,66527567872052),(21,4219246330294769081509776649846929),(22,1004414879170551860),(24,548888),(34,138553096519884),(35,12618906069084391374855),(37,113263121064073),(38,74355948470780806523027496),(40,1040433780048076967),(46,12101532526851450544135),(55,626470506219363908129392132277),(57,544993836008202308),(58,1085494517279432839),(60,62871559003799854209179781),(72,22818824212),(74,4462669916623847844076646281920645),(75,8560329707622390735017),(76,972891332455694495),(79,389300641935232441916208542080817074249745),(80,98966315237428),(81,69277353590888),(82,77078245241767558181560472),(83,76472712479359561232523328),(85,1148539963723653289),(90,11363433064927097757716),(92,7969898762884168753285),(94,9372026980363983503529),(95,125906699329705),(97,1950086128187113491),(99,14631461013),(100,76473782548157217380049077),(105,139104395731097),(106,1860015785242763283),(107,869299743322611871),(109,9150584980634231570577),(111,711652861280780318),(113,139105066664108),(116,9150292209824074612856),(117,126455179894848),(124,98966516727957),(127,1071984270166769830),(129,9334921788944586891417),(136,1085489570752618656),(140,614085362985789229420933005333),(145,1148557009711145167),(149,2150128559605231334346751075393563),(150,1535745066797269000),(151,2878016373705731522564),(155,846783026726162629682228797491),(160,4686017966014822866973),(161,188025011748895),(164,1148557008100040852),(165,126458468614348),(166,708130115659372115452030607389),(167,9408979010358219489392),(168,8892235959972979155080),(170,9335079428127093751961),(174,27807802878564067291856908),(176,12953575596),(177,8228238736214193242252),(180,37887460549781589250162963966414004372),(183,1148550411634647206),(187,810734804546076693),(188,77078097613766275418529940),(189,15975119075657098887187),(201,22951305223),(203,8449514115399096279176),(205,626470506219228780348556173457),(208,626472621470442188529159315477),(216,1071984270167023791),(217,9335097462319832539309),(218,9224227824150619873437),(219,20737392660),(221,12819202207),(222,61147084234341886817455780249299451932),(223,6936846556452508757691659521794054),(225,99135754491495030840434713),(226,9408979020802506006697),(228,10773132750418941878276),(229,299613529878632463631710167069),(239,76473302878739515617616004),(243,161631296610310),(245,7305671841799350550600),(253,9076834016644946051240),(255,103366241132713),(257,981897982155915292),(258,140200685936797),(259,7464659628803211030386869069488136),(263,14905541226988472623148),(264,869294244153688196),(268,761195758401093656),(272,138550545940501),(273,1148554810352263394),(274,15827531612268540362771),(276,139104999669917),(277,140200686117036),(278,14610298723676822274079),(280,1026924081684324520),(281,139101174309023),(282,864795044384989340),(283,32039965719552235623956508),(284,13826064583),(285,12483674284),(287,1540356977984782366),(288,51082761127398473762332765),(290,972891882077593760),(292,76472970621166809058091156),(299,9408979025753060131036),(301,626472621728827217097448947860),(303,89471357805394803795492870),(304,7748672788910392995461534075813935),(306,1148550411634647238),(307,128452426897000134244352014),(317,106115691282591),(318,1139536058506838046),(324,16712122521),(328,9150454357554480742416),(329,132504104681649),(330,1148557008100360373),(331,166215145074169928918033804418782383987287746818415518627895091220),(333,49185655021042703056313826691548258340),(339,16912687236),(341,13355712633),(342,8855301951524280041616),(354,15237560097918792671269),(358,8560262138234817019975),(360,1130533264413204676),(374,9334921795541388165269),(375,139100905914525),(381,6678482550441259466776),(382,1108009767241474203),(383,905316444572688532),(388,103915996954781),(392,9335052399928568316011),(394,140204712902876),(396,106115557081245),(402,6678482546592699367448),(405,132503634845865),(411,140199007158302),(413,1026920230775717916),(418,14093889002891697938463),(420,9408979014204630933664),(421,76171219038349435975893196),(426,140204712665248),(427,1148555360443310239),(433,1148557009911931039),(439,22951829511),(444,140204712902849),(448,113263121064089),(449,22952861790),(456,881489781753121847771413585988),(459,626472621691933728950029844628),(460,108311694327940),(461,109411205955716),(462,116008275722372),(463,124804368744580),(467,6936791021114350567573),(470,11953940561512800755716),(475,112163609419908),(476,125358017388676),(480,1468216364308684806),(483,113263121064070),(484,1121522765616701574),(485,126457663250566),(488,83571339673624),(490,106114684551325),(493,132504104640672),(496,11400664334043095466032),(498,2801863),(499,16711999641),(500,11363649248705133256724),(501,108310486261780),(506,71637415128356456089854150),(508,1139540462862180517),(509,1085478024269602969),(512,15053020595190753755202),(515,24483404498134713598263300),(516,113809252466820),(519,120406322233476),(520,140204712566932),(521,27381235811),(522,105015844151461),(530,631416825619886226906153230472),(536,138554573168781),(538,140204712624285),(539,124836496416440201889177650),(541,4259616578594857141785841593246817369824018476),(542,1860056472676327497),(543,98964502642718),(545,1148557009912316094),(547,7969754636150751002757),(559,132504104698016),(560,2843689419446607623812721307072569742623776904),(570,1148557009174192318),(571,139101174309017),(573,14631461010),(576,77078356093387481264881688),(579,139101174472878),(581,1044931881915957285),(591,12544812900799302303774),(592,626470203840285489743847989396),(594,500934029643254321497061058547104789438568),(619,139100905971886),(629,139101174309021),(642,140204712632501),(644,15436906723),(647,1085478024403820697),(649,75564874335436931207626906),(661,8892393620047616409767),(662,139104060186781),(663,9408961004756541432034),(664,131404995559591),(667,8523422693281852891271),(669,869298644079419559),(703,17114833055),(704,316932297315451567319388684296),(705,9334921794992503947294),(710,4464580475935166504980),(711,1148550411634155656),(712,1085498365570318505),(713,1085488469965529241),(716,841829452516177347846678298628),(717,1139543210366050457),(718,1639370194458222636),(726,981897982156111924),(727,1135039063399170220),(728,262471398547351086679644676114),(732,1648379043718479918),(742,1080995317645164718),(743,1144046262788145326),(744,1144045712428351662),(754,9335079428127093751968),(761,1040457421158686884),(768,229256362475570),(771,140203706269907),(772,106115489857681),(774,74962293146670611062562968),(787,99517144965253),(790,8195039304755601077921806696325164),(794,136904701681880),(810,6896266875012635721200460038815750),(815,1144013822497071230),(818,1139531664621707438),(825,140202699489415),(828,792726454291169415),(829,138553767559237),(830,1387199398966370324),(835,1751936540138848260),(836,3481897),(837,1769950938648330244),(838,1148557008704356509),(839,1873515038850056200),(840,9408969986663605567636),(841,1823994134176776196),(842,1842008532686258180),(844,626472017708684324443113701564),(845,3547445),(846,3383390),(849,21103948867122305460950014477883211801),(850,1148557007965921461),(851,3481873),(852,9408924974859943256233),(853,9408979023553701093566),(854,124825649438156246720233486),(855,1860206555610644498),(858,2629913),(860,3514649),(861,3547417),(862,3219739),(864,3318043),(865,1148557008502694056),(866,981897982156013608),(867,3547421),(869,3547423),(870,3318049),(871,140204712886453),(873,247610980067397176060280905734),(874,3285285),(875,9408979020801700700329),(878,1148550411634352305),(880,9408979025751315046578),(882,1148557009375518910),(884,8560329680133324923046),(885,3547433),(886,1040441476293132328),(887,14905446628856040955950),(888,1842030525603495980),(889,139104395731104),(890,14352044320389790793794),(891,14499618272979467206722),(892,106115489988780),(893,14942340130748496445506),(895,2531609),(896,160950945671151468505186172948),(899,51177427936563469212387987540404125700),(900,132504104468637),(901,1139520665343819806),(904,16712122569),(906,3547457),(907,144294678971646626545942575684004740120580),(909,2150183033198643116711202311913476),(910,1139543212446818480),(911,140202632167596),(912,1139543209829376169),(913,130305551278212),(914,16980123793),(915,1148557006153785504),(916,3285319),(920,13614165544744260255752),(921,3481929),(922,3514697),(923,869299744060907697),(924,1148557006153785497),(925,1139516820744904864),(926,3318097),(927,3318109),(928,1148555359436914878),(929,106115489931424),(930,139101174309024),(932,1026900988382969956),(933,1139514621720789020),(935,1126026915603955899),(938,3514709),(940,30528845261952103863279645),(942,135255970693295),(944,3514711),(946,4464580457243334615060),(947,88520953937948),(948,900800198816596040),(949,76473782494107423842148511),(950,1139548159443722414),(951,864771401797632064),(952,106115355779241),(953,138548264091780),(954,1143994578694602878),(955,1080944183911415920),(957,22817562677),(958,3416421),(959,3481957),(960,127005539819679),(962,684627416702812184),(963,2150185509078721687470102641000454),(964,76473450484245343721824413),(965,9335137994714465509540),(966,1148557009375445173),(967,810728206269186100),(969,124524082295756912652320816),(971,1107991623152033952),(972,3481969),(973,981897982156251301),(976,9408965512754617893036),(977,881506399244266231986032812052),(978,105563385004096),(981,9372085499664435191829),(982,140204712542383),(987,107598382910851808959569961),(988,126034354072493372836585513),(989,1026930674324283433),(990,51177427936563469212387987541813526534),(991,3137857),(1001,9076883578782177681577),(1005,1117012568181407864),(1009,465552803077879324783691209299377065762836),(1010,71939646596761015184359593),(1017,1085493417767805061),(1021,1085494515534733448),(1022,684628511516164120),(1027,8892375589155761586312),(1033,76473302878760408888573976),(1038,218256145440774),(1048,1031430430090764457),(1052,711649014467035166),(1057,1080934837189615646),(1062,12101519019901194674201),(1063,32946918338680239438708780),(1064,911162558709718157057434591273),(1065,136349710581880),(1066,70126110225834137407889544),(1067,4496556052),(1069,945862058632498914051732004926),(1071,1080962876816883733),(1072,1035953266741813289),(1073,9150490359409638965264),(1077,1044962122311188646),(1082,153940822007828),(1089,1044962122311188649),(1094,693319268340639316834523488276),(1100,5132046386041928847735396098187420),(1105,98966516727829),(1111,623996135822102931948101140628),(1113,1026919681288339477),(1115,9335178533160573698252),(1117,74960817064825511073480744),(1119,1139516820744937641),(1121,1116972980930379896),(1123,70376864899125),(1129,9335079442971306139816),(1136,140204712509597),(1142,9334921795541388165266),(1148,1148557009375518879),(1150,139100368904345),(1152,140204712648861),(1154,103374078517939334142959623),(1161,846776247090651269),(1162,69823140833611887920095368),(1163,3023205),(1164,423376850027487240),(1165,1387141674538803225),(1166,3383639),(1167,1139543212245295261),(1168,9335137994715271078064),(1169,2302046),(1170,1062970470419120180),(1171,3383679),(1172,1067452075250319412),(1173,138549270151198),(1174,119307280253000),(1175,119305065267224),(1176,140204712886460),(1177,6308986900),(1178,1116981226327506974),(1180,51681744683028),(1181,846853755896521469328711950356),(1182,127006345150633),(1183,3416405),(1184,8596867351469420511256),(1185,140204713017532),(1186,229252738228249),(1187,2810177),(1188,9261116804849248575636),(1189,72541452824113451903811624),(1191,1085488469965537433),(1192,16712007896),(1193,1139543212245614780),(1195,262470492037476332793191841836),(1196,1139531664957284500),(1197,2040024),(1198,1085473625820594345),(1199,9408924974860010389679),(1200,1139548159443738805),(1203,1139548159443640477),(1205,1035937876733272169),(1207,3416373),(1208,1139543210634739869),(1209,1535760461839237140),(1210,1535756613347213332),(1211,306273915075067924),(1212,2924885),(1213,3837377684774584614932),(1214,8855464059666629992472),(1215,139100368904340),(1216,1148557008570138844),(1217,2596428234244067602451461721817108),(1218,17114800360),(1219,810736453880905780),(1220,900803498021822473),(1223,25300795412),(1224,11363649242107861958661),(1225,70376864907284),(1226,9335137999664684245168),(1227,17114800281),(1228,1040442026653720711),(1229,139104999612573),(1231,8892402627796627202245),(1234,9335137996364538290345),(1235,139648245465214),(1237,1139516820409262233),(1239,3449175),(1240,4722938507098839326751),(1241,1148557009711120606),(1242,3837337142482669436936),(1243,1044961022799282245),(1244,76171182140357687318487176),(1246,1144046255405473857),(1247,12148048020),(1248,3837377681476855341064),(1249,9335097462319832735940),(1250,9335097462319832735908),(1252,1062977070778040389),(1253,12544848947193273139292),(1254,139100368904339),(1255,89464348029142593159110694),(1256,267426484283635819374929559620),(1257,139100368904325),(1258,247610980104290664207699984388),(1259,12544812900801583775764),(1260,316932297389292598356305248276),(1261,1085498367650955437),(1263,140204578291884),(1264,257515709381282295689798516744),(1265,9335178530949804883988),(1266,186923755470921),(1267,98966515687445),(1269,1026930678283411508),(1270,12617949348),(1273,1044961022798503973),(1274,1080989261941514281),(1277,89464680070542517336350758),(1278,1080949679992283157),(1279,103366241173637),(1280,99517749108884),(1281,1387137825643986969),(1282,3837251568591855321096),(1283,66497856775238581375606917),(1284,9335097462319832473764),(1285,14093889002891697963059),(1286,187468410421256),(1288,1878056574850080793),(1289,50579682566164),(1290,139102919237789),(1291,139101979844796),(1292,38688024574640083901292564),(1293,1126004373065261210),(1294,1148557009711120574),(1295,1040437078246555688),(1296,76169411045732989051043988),(1298,136905708339401),(1299,16712007911),(1300,136904768807128),(1301,14093889002893577035807),(1302,8892303531561723437192),(1303,279796513545776008663348224020),(1304,89464679944432381115809817),(1305,9335174023512826806453),(1306,85772108734596),(1308,139100369068205),(1309,16712081639),(1310,1121523316177813670),(1311,10604445829),(1312,306261819037786120),(1313,12617949317),(1314,186923755315220),(1316,1144050652847792159),(1317,900799093062967305),(1318,106115557138606),(1321,1148555360443285663),(1322,2801887),(1323,864795044452089920),(1324,1116996073828696184),(1326,136905775120448),(1327,136905708331209),(1328,7969808689242353901701),(1329,107901352276055761768742960),(1332,1139529466739499168),(1333,3984965149814424109076),(1334,881489779466072385641662685252),(1335,12544812889798481444884),(1336,1085489570484183200),(1338,139654889455711),(1340,138001327235220),(1341,1531362974144831556),(1343,990910678767501457),(1344,8590925918),(1345,70376865202270),(1346,69827109068831),(1347,16712081577),(1348,140200686010534),(1349,9076843046387409870919),(1350,576527279736979476),(1351,9150670550130689835160),(1352,1139548160853319868),(1353,32039854962522750940889106),(1354,1139516820744831124),(1356,124807187701924),(1357,77077581330140232613699719),(1358,99136086640974748669059080),(1360,1076466426565746848),(1362,1067474072463057056),(1363,1085498367650898096),(1364,99135754491495030840434705),(1367,1080989263015518249),(1369,1031423832416747653),(1370,316951037510537185169835950112),(1371,125906229469332),(1372,9076816013242291151026),(1373,576530579479601183),(1374,8855301943827497287845),(1375,8855121781692070961176),(1377,51679194193940),(1378,1080990364070191145),(1379,484579372508127609298420768501293839138852),(1380,8855464055267173736489),(1382,136901949825159),(1383,8855337958878606925848),(1385,9408924974860010840240),(1386,2341883671098708059431216075860283890906135945803072585732),(1388,9408947495606255337644),(1389,1135039056150732865),(1390,1080973869852729385),(1392,1144052859924390009),(1393,125355601207437),(1394,2040040),(1395,16711999689),(1397,1144039663100477509),(1399,99517144924293),(1400,8855464075059792781364),(1401,9372026978707803414633),(1402,9371972920119112179817),(1403,8412616104406569263134),(1404,1080989268317249641),(1405,1144052852475240513),(1406,1135039062794510441),(1407,1080990362527146085),(1408,8412616116501197168692),(1409,1135032463845695593),(1411,1148550411634647209),(1414,864790644526325824),(1416,564567155770944677131247132820),(1419,3394507171931082620936),(1420,9335165015761937146024),(1421,27984953364),(1422,1148557009710989502),(1423,9335079442970970595496),(1424,13577380161132121882672),(1425,1026940575633997924),(1426,3023129),(1427,1148557008368713906),(1428,1032553218662287141958863921200),(1430,1117018059497611305),(1431,139100838273117),(1435,139102986404027),(1436,981897982156210240),(1437,7464243680949863555151115881676837),(1438,1139543211641315501),(1439,1144034165945630846),(1441,1139536064883048548),(1442,12617949221),(1448,12617949332),(1449,9408979023553701380196),(1450,9372085504066173853822),(1451,1603340298196131876),(1452,6973648475517619445893),(1453,9076843046387410583687),(1454,106115557138460),(1455,139101174407316),(1457,9408924972660920287408),(1459,139101174407332),(1460,13134550210374026240036),(1463,9335043396581295685780),(1464,9335043399330074755220),(1467,1144046262788145329),(1468,71335183677961894102401192),(1469,108312969494662),(1470,10330505466592283009044),(1472,76473413554707504536199316),(1474,257506036793989633953746812936),(1477,1139516820744962201),(1478,1031427681311695017),(1479,1148557009375109293),(1480,8892123361184792559752),(1481,14905446628855839596585),(1482,11363487112520941248532),(1483,9076883579334148505775),(1486,8892362078356879474841),(1488,9335183041156771053688),(1489,74962293223237856001622136),(1490,626472622171531067616874700920),(1491,1139543212245352635),(1492,2040009),(1493,1026924081281597608),(1494,9371702663459204046949),(1499,8121024606),(1500,1080983771162443888),(1501,77078245493997728710770894),(1503,130304745840813),(1504,140204444549336),(1505,1144046262788169902),(1507,1139548160517439645),(1508,1085489569745600669),(1509,1107989973884592297),(1510,27918336121),(1511,14966915271),(1512,1786067),(1513,140204713033900),(1514,1139548160853319900),(1515,1107991623152033961),(1516,9224480046622554079378),(1519,4685927898421127274525),(1520,2039961),(1522,1135012667871715449),(1523,8855464068462723014696),(1525,2793566),(1526,111225898279992691584786471),(1527,8412530547011919970436),(1530,8855193826645483528232),(1531,1062977070912282788),(1532,136905708413157),(1534,1121523316177813639),(1536,136905708331237),(1537,16711999717),(1538,3837377684774920159252),(1540,1085497268139270320),(1544,127006345150630),(1545,1148538865151713440),(1547,1261037034802487321),(1550,306277763567206420),(1552,3969686470582679748221268326546125840978395172),(1553,1085489570752233617),(1554,74357719601440902302261449),(1555,9408884439714182586569),(1556,1031427680908943508),(1557,1148555360108077278),(1559,1387144422915194909),(1561,1720445434923434075),(1562,9408830375624443101208),(1564,1148557008569901229),(1568,16712007833),(1569,999920078052122781),(1570,8560081976655523029127),(1571,17114325164),(1573,8892393620597372231855),(1574,1148557009375502556),(1576,9408924974860010840272),(1577,1139536064882180124),(1580,9371950412021949014169),(1581,9335178533160573690060),(1582,9335097462319832506541),(1583,911162558709727164256689332265),(1584,314468810017930061361778638892),(1585,1062977070777794597),(1588,8590925894),(1589,9408924972660920205478),(1590,887308094182588581),(1591,1044962118485704840),(1592,584377824689863841435209760933),(1594,71335183677961894706446504),(1595,1139532215181967388),(1596,127008962560169),(1597,136904835407972),(1598,981897982155882520),(1599,1080990362527146057),(1603,103367068692158524131131410),(1604,9335178533160036696237),(1605,70377267994655),(1606,14831829012),(1607,1261043631872221192),(1608,74961961145781643725971576),(1609,136904835407984),(1610,1031423832416788613),(1612,8560149533948669903012),(1613,8560194570494699405465),(1615,16712130686),(1616,9335137999664684048585),(1617,262470492037476332790507159556),(1618,8412584580308085276724),(1620,9335137996365947805872),(1622,571989053166296435671879008280),(1623,1044931881915957381),(1626,423374101181308948),(1629,1135012667871666289),(1635,130857387729065),(1638,262470492037476336092599304198),(1639,89466672372950071207338009),(1640,972865490711109768),(1641,544992735690924057),(1642,238045945298952),(1643,139103052849180),(1649,16711999704),(1651,1148555359906750654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e2c312867f1089 0x20e448e81d70f4e 0x8fe0808107047e 0x37e340867f01bd) (w 0x24fc17f823f093d 0x1ea406880e50ece 0x212406f8625151a 0x13540138241020a)) (q (w 0x37e03983a10146 0xeb211fc5b70bb5 0x17f41588029052e 0x1a6c4938c2f05aa) (w 0x18943d987a70e2a 0x9c34081cb061a 0x1bd438c86fb08fa 0x28c26684d1083a))) (q (q (w 0x1a8c49d40298726 0x28c23e8027000e 0x24fc3d986bb0726 0x18ac3d3891d0f52) (w 0x72c10c87f08397 0x135420e82370052 0xe4c05184d1099a 0x321a014c0df00e6)) (q (w 0x1fc25241cb8726 0x42424787850776 0xf40e587ff1006 0x1cc1d084cd037e) (w 0x1e643d3891d01b2 0x131c08c86250f5e 0x2a3440682c31146 0x334c3f882190d02)))) (q (q (q (w 0x28c26a80df0052 0x6fe31180270996 0x17642d98cc71005 0xea420b841f1166) (w 0x1e642638119037e 0x189454687af1146 0xb0c31182190d02 0x13543f880730996)) (q (w 0xa4669880d0146 0x8da013c0df004e 0x9c00f4029883a 0x2edc051800709aa) (w 0x9e5f58484803f 0xb42039c4130c01 0x28e5ea856d0b3e 0x37e44d83fb1149))) (q (q (w 0xbbc38e826d1941 0x212449580228233 0x78c10b40239212 0x95411d41bf995e) (w 0x86612d83968397 0xe2a039c69500e5 0xce449e42418526 0x1e9c493866b11d6)) (q (w 0x96e2c3858b0c4a 0x228447f872111ed 0xadc12d86810cfe 0xa5e003801f10e6) (w 0xeec46f8c7911d5 0x222a14fc48f16ae 0x23aa14bc01f052e 0xe9428a42b183e2))))) (q (q (q (q (w 0x16144758c7911be 0x1c00f88730b12 0xb2639483c0856b 0x2a3425a829511fd) (w 0xad416486af0182 0x180448e848f0776 0x18943d487a70efa 0x240c2c483ff0b16)) (q (w 0x132c00f888b052e 0x1a1418888fe8183 0x2ae48180ab1142 0x1abc36a81c9053d) (w 0x24000877d123a 0x189406087a90f4e 0x21cc11384cb0156 0x7c4458297000e))) (q (q (w 0x23fc5c788f68003 0xba44508c470d0a 0xac415b861f1512 0x1c43980011506) (w 0x7c14b89031116 0x2661588ea8003 0x335c18a825b1205 0x1c43988ff01ca)) (q (w 0x16242c58601055e 0x7c00086250f52 0xf9415a40018996 0x1e9c3d4891d0efa) (w 0x114c27b40ab8c4a 0xfec24a88f70bb2 0x30626585870b0a 0x19ac19c8c1111d5)))) (q (q (q (w 0x1634420857f1206 0x161c2c580c1100a 0xac43d78799124e 0xe8443986250f4e) (w 0x20943b288408393 0x72445084eb0466 0x12d41d080c1100a 0x23fc0008a8d090a)) (q (w 0x1804157800710e6 0x1ebc3cc85890b16 0x234431287a9127e 0x6541801f0156) (w 0xc62055c4c70629 0x3063a183d5051a 0x23dc47f86410011 0x434086851206))) (q (q (w 0x8cc47f4001803e 0x23fa004c4d51082 0x2284004890306f2 0x1c43984cb0002) (w 0x22ba000cbb7003e 0x6ec5e54007856e 0x186c16d8a010612 0x4244614009856e)) (q (w 0x2bbc004801f8216 0x89e2bd8a248393 0x96e41580dd1015 0x2b9414ac5651111) (w 0x72414fc891052f 0x25fc42441c98002 0x7260e482b1906a 0xbec08480dd0035)))))) (q (q (q (q (q (w 0xb740e9810b020a 0x228a15ac0d1056e 0xbee44882c997c2 0x20445f080dd0649) (w 0x34417d82b5108e 0x34400084d50392 0x243c30f81788393 0x1c7c4884179856e)) (q (w 0xad615b897f1402 0x225444989010885 0xad600082b51122 0xea188c3a107e1) (w 0x132c15a403b8862 0x8541268c46856b 0x24321b9c61f05d2 0x344000890f0292))) (q (q (w 0x18540668774870b 0x83417b8509130a 0x1c19a8acd03e2 0xb6c30d8ab71442) (w 0x26fc0e982b71402 0x8363d5880e800f 0xe140038be10292 0x203a003c36701a2)) (q (w 0xcd64d3882f01ba 0xbea003c4cb000d 0x72415a80070002 0x25fc486400781a2) (w 0xad600080d10393 0x417dc62710a5 0x415a825b070b 0x1464113867a856b)))) (q (q (q (w 0xce433688e70bf6 0x25fc18481e905d2 0xadc16d861b156e 0xe5e06889bf0372) (w 0xeb6473867b0a31 0x18545e8840518b5 0x2a1c57285650a12 0xadc31c85fb075a)) (q (w 0x42440843ad8c36 0xce406e8acd0036 0xeb4515866d064a 0x6e455b822717c2) (w 0x1f241cb89bf03a6 0x12343ad877d0ec2 0x1c15a80d10c36 0x2442003c001053e))) (q (q (w 0xc240f482e906be 0x25fc0bc861b05b6 0x96a00dc2b70002 0x34415acaef10a6) (w 0x1854066839c864b 0xba40f883978a12 0xcd43488c47159a 0x186c4df8a0103a6)) (q (w 0xadc55b801b064a 0xc961b380d10002 0x444882951309 0x1e0038325112a) (w 0x424174853b0edd 0xa5615b810b0376 0x22a2192cb5f1219 0xadc16d897f0642))))) (q (q (q (q (w 0x74c10887a4866b 0x2d7440c4211937e 0xcd410887fd01ba 0x84606882b705b6) (w 0x21fc060c1a70181 0x6ac22380a0875b 0x21fc1d688a3092e 0x28606882111122)) (q (w 0x282108cbd71499 0x722003c001000e 0x7c42340a18002 0xa21d6c4d50393) (w 0x121433784410946 0x24fc3e4817502e6 0x1d841a181850d96 0x123442387630eb6))) (q (q (w 0xf06460801f1266 0xd740dd830903fd 0x41d683c086bb 0x3c407a880b028e) (w 0x28600080070142 0xeb622085fb158d 0x12e41d4808f02b9 0x135c3c088f082bb)) (q (w 0xadc00f89ff07ab 0x328a1ecc001121a 0x840948441007e 0x5cc0ba84850cde) (w 0x1b2c49f87c90226 0x1d8c3ad87610d76 0x24cc24684b9096e 0xf6442384d50686)))) (q (q (q (w 0x20ac1c2880b0316 0x446080070142 0x2860e682d8807f 0xba41af8c470612) (w 0x3b407a88c303de 0x243c30f82b702f2 0x2f420bcc001007e 0x243430a8149095a)) (q (w 0x2adc30f82b70a12 0x135c48641498002 0x7c4608835f07b3 0x2d4400082b70292) (w 0xf620a4c3670d22 0xba40f489ff0002 0x31407b8a3f06c2 0xe140a4861f056e))) (q (q (w 0x401f890f02f2 0x26fc0e982a6807f 0xeb20a4c0f111fa 0x28ac1a2866f0946) (w 0x1f241bd817302ea 0x1d8438a86cb0efa 0x12340c287630eb6 0x231453a82b11266)) (q (w 0xba419c880d11ce 0xc0c184825d03d2 0x26fc16d80090372 0x186c15b8ab712fe) (w 0x432004c65d0292 0xba41ae826b0cf2 0x186c15b830903d2 0x38a0bcc0ed05ae))))))) (q (q (q (q (q (q (w 0xe74174861503d2 0x42c0dd839f0ee6 0x16dc2da8c2081c7 0xd1433785fb0c76) (w 0x1d843be87c91456 0x1354404848d0eb6 0xc440087f1150e 0x11041c98028854f)) (q (w 0x5d4242866f0946 0x1b2c49f87c902e6 0x12343b1875b0ec2 0xac626a81851266) (w 0x20fc1b0c56515c9 0x2b3419c82a70562 0x6e40e680e3021a 0x3d40bc89ed017e))) (q (q (w 0xadc003800901da 0xfc0a481470c36 0x18540f489de8013 0x1dd41cf839d05d2) (w 0x2baa1d6c10b0376 0x14e4281897b044e 0x311c47488f50aca 0x43456681ef009e)) (q (w 0x2fc0dc81cd075a 0x186c15b817913da 0x6c1d6c0f501da 0xfc00381490012) (w 0x18e455d883e8013 0x2adc30d85090c2a 0x4340668361056e 0x11041c98ca28037)))) (q (q (q (w 0x121433780210252 0x1f24089817302ea 0x1d8435d86cb127e 0x12e425b87630eb6) (w 0x6141588933091a 0x8742b2883f09aa 0xa9c00d803d0092 0xb940dd82f1082a)) (q (w 0x280416d8ab70672 0x2f844df81b9056e 0xe5a00dc007007e 0x860f481f11292) (w 0x74c00d8acd05d2 0xadc55b89bf05b6 0x18ca00dc03f0c36 0x47e30d803d823e))) (q (q (w 0x4a61728b590375 0x7a40f884d711e5 0x28fc09482e90293 0x31408f80f71486) (w 0xfc30d82b70036 0x15ec572401b8012 0x311c1b088f4823f 0x186c15b8a0105d2)) (q (w 0xb6c55b861b0042 0x864df81d3056e 0x105410e856511e9 0x7bc02482f1188e) (w 0xb6c5008021159a 0x1dd2010c2b7137e 0xadc079811d06e6 0x43208ec2d7018a))))) (q (q (q (q (w 0x31408e80f70252 0x1dd40e68c46823b 0xba408e8a4313da 0x524062861b056e) (w 0xfc004801b0042 0xe745938772823b 0x4745218775073e 0x6c01080c5056e)) (q (w 0x41c07b411d807e 0x4740a4c0c5001e 0x6c004803f0042 0x58460888f08013) (w 0x230c0f782d9039a 0x244c15b832501da 0x445380010642 0x24fc08f89d68037))) (q (q (w 0x20dc26a848d0eb6 0x43201fc76f0216 0xfc0b08acd01c6 0xeb40e6861b056e) (w 0x3c40bc89ed017e 0x6c19a80f501da 0x243200dc009000e 0x52446180f311da)) (q (w 0x44538325018a 0x24fc11389d6807f 0x20dc26a848d0eb6 0xb6c50081d3052a) (w 0xadc55b89bf0042 0x7a452b40218c36 0x3dc521812905d2 0x2c340628149021a)))) (q (q (q (w 0xfc30d82b70042 0x29340b08bca8043 0x186c15b82db1402 0x3b615b821081c7) (w 0x3b4521803d01ed 0x186c01080e3018a 0x1c004801b007e 0x262b88ae4800f)) (q (w 0x22441b080071111 0x2822003c001000e 0x2140a8401b83a2 0x6e4068897a8043) (w 0x87201ec2d905b6 0x7f413c828b10c6 0x2162df8534807f 0x1194071c4bf0fb5))) (q (q (w 0x3b627f84fb1792 0x87a078ca0d0909 0x2e9208ec579051e 0x1f6a08fc64309be) (w 0x47c547412989be 0x654486832f1336 0x5461d48236823f 0x4420bcc7fb11e1)) (q (w 0x17142fa411189be 0x7be26b8651051e 0x20ac12d818b1425 0x138c3ed42119016) (w 0x167c2b68520844f 0xa9e2d5823a852b 0x23c2158ca090475 0x1cea16bc21b0ace)))))) (q (q (q (q (q (w 0x101427343218356 0x11c427b83b90896 0xee2192c3fb0a1e 0xc961fd83250986) (w 0xcd62b383c510a9 0x135c5c68a990561 0x87e10d821f04d2 0xac60ea80870ae6)) (q (w 0x23ca1b9c5770c6d 0x1c8c290439786c2 0x316427b439d8a46 0x100c20284270a02) (w 0x29ea1d6c8b70ca6 0x87a1ecca6d12f2 0x1ccc54e421f83aa 0x1d8a1ffc75300ce))) (q (q (w 0x4c4061440d99aa 0xf6419788228827 0x1c8a20bc0d101ba 0xde2918521006e) (w 0x2f0c20183b91229 0xf1407f826d16ee 0xee603b81f31332 0xb8415c81cd0475)) (q (w 0xae618481cd85b6 0xb8625f84c50031 0x47a1c8c39108fd 0x131c40b411f898e) (w 0x131c621441f8316 0x41c2880a8843 0xdce24b8372870b 0xd84213cbe11005)))) (q (q (q (w 0x5e21c2c3850857 0x230c322823b0092 0x2cf44e989cd1336 0x85c2b088f0885f) (w 0x140c31080848863 0x5e44bd821311e2 0x6e40ea88e5074a 0x135c19581e90862)) (q (w 0x2d420bcc0010636 0x23c2109c2b7074e 0x5e446b85910b7e 0x84c18d84d70656) (w 0x1a0c483842f04b6 0x5e6000890d021e 0xe9e19184eb0425 0x229c0bc86cf121d))) (q (q (w 0x4486810f074e 0x7be23281ee82f3 0xc8c4838683114d 0x84c282890f03de) (w 0x131c25e84c30fb6 0x43c000890d02f2 0xd8434188ee82f3 0x12f4063442f950e)) (q (w 0x23d43678411164e 0x15c428482b711e6 0x31e2178ae506c2 0x43c47983a7113d) (w 0xe140bc80c706c2 0x11c41224007800e 0x31e1fd850f0356 0x1f6a071c4c501c5))))) (q (q (q (q (w 0x1394113417989ba 0x30a454c8036844f 0x10460c48a12870b 0xa7a217c0671481) (w 0x130c2d6429f8002 0x1c14f4431897a 0x13440218ccc853f 0x1d6c08b848d091e)) (q (w 0xd0413044418d66 0xb541f481c70e0e 0x1c3c3e187570d36 0x2432130c4851636) (w 0xa0411f44478002 0x1acc02d81168503 0x16e1d28a1104c2 0x1e0429a83c30b9d))) (q (q (w 0xf2a24fc1f11106 0x12961f983f7088a 0x12144bd82c50e99 0x252c0d18828858b) (w 0x2dda25fc0d110be 0x149a262c21d0786 0x138e2b981d70766 0xee0eb83b30076)) (q (w 0x247435c87551275 0x1292272c6fd0e0a 0x41c0eb83b318de 0x1296043857310a6) (w 0x23c2273c6050a45 0x15ec467450d83e2 0x1bfc08a45158aca 0x13c1cd451985aa)))) (q (q (q (w 0x159627282ce8a77 0x255a2adc55b18dd 0x9141fd456d8b6a 0x1602122c4710a1e) (w 0x1fa40c780670516 0x1f6c236846f120e 0x140427d800b09b6 0x65408783cd0936)) (q (w 0x202c49780c68aef 0x11b428040c791ae 0x136c26f87db01c6 0x13643ed40e381da) (w 0x161e0dc8c6e81db 0x1da22c5c1850229 0x310a2c6c101020e 0x17f402d45ad89c2))) (q (q (w 0x111a02dc0e1183a 0xd6c20a4447872e 0xd84060882286b7 0x159c2c38c20882b) (w 0x17ec31d85b50b6e 0x28ac1a2866f11e2 0x1d6c3b0877d0f92 0x12341a184d51182)) (q (w 0x21c082884709aa 0x12921a2c001120e 0xe8449c4587892a 0x15cc54d45d98776) (w 0x12140a884828ae7 0x5464b7893f185e 0x1a2a2fac3a90f0d 0x1c435086bd0826)))))))) (q (q (q (q (q (q (q (w 0x1d5c182869b1322 0x1c5a038c485183a 0x63c03883a90756 0x1acc08a81170316) (w 0x982038c0e102a2 0x5462ff85fd058a 0x45a130c2b30bea 0x64e359875b0326)) (q (w 0xeec162cc7911e1 0xa42414413891e 0x1cfc31645f5890a 0x12ee01484bb0b6a) (w 0x1cf416a845d1675 0x19b4107836906d6 0xea425d83fd0c76 0x1f241f48485074a))) (q (q (w 0x63c34d893f0f32 0x1d6c3af87610316 0x12344998ac30ec6 0x211a1b5c29f01c2) (w 0x180626a83fd820a 0x131c2658315121e 0x189634688f0862b 0xa7c07283151055)) (q (w 0xc56000880b088e 0x135403d858f121d 0x23c4082884710a6 0x18ae00086008b1f) (w 0x211c0c180ab1055 0x111c315890f020a 0x1db2316c4cb0002 0x18fe2418637896a)))) (q (q (q (w 0x187c58e835f0c82 0x25ec2ff82d28cd3 0x856172821485a7 0x20410a81cf10a5) (w 0xdec13c828b0fd2 0xc3433487570e2a 0xce462380ab1056 0x18ac487861f163a)) (q (w 0xa7c2c789070c5a 0x4265880b088e 0x130c3ed4081862a 0x11243ed4215897a) (w 0x29a427d84ff097a 0x29aa172c8d7125e 0xb3c1ba85ff0bae 0x60c4d982e5074a))) (q (q (w 0x2c7419c857f108e 0x2ac415830d0c3e 0x175e0008683121e 0x2a7402b80610d29) (w 0x79416b4057874a 0x2740b8812b0d5a 0x23040dc81c70d2a 0x123c1dd846080c3)) (q (w 0x21c03082d30742 0x100402b88d7125e 0x6a43f4828b02ba 0x2474399823d0bae) (w 0xc3438a86cb0d36 0x16cc19c835f188e 0x60c26784d301aa 0x20ac3ab874d0ea6))))) (q (q (q (q (w 0x19a442389b3163a 0x243c2bf861f0156 0xa7c2c789070d06 0x132c40588c1088e) (w 0x15e18a80810002 0x40c3938a49108d 0x18640588a70356 0x13ec04c84bd0fb5)) (q (w 0x20646b892f14d2 0x4223805700c1 0x4cc182837480af 0x5d40b980b30946) (w 0x4144238343030e 0x3434f86bf00da 0xf5c1ee83bf0d0e 0x1b2c49f873313ca))) (q (q (w 0x1d8c3ad875f0e2a 0x23040fe890f091a 0x114c07380d900ae 0x13ec49783a509fa) (w 0x20ac0d18447098e 0x4405829f01ca 0x39441584470c4a 0xe42006c001053e)) (q (w 0x111c51586390bf6 0x18600088d7074a 0x2f3c65785e701fd 0x1b62b0878910a6) (w 0x184341890711e2 0xbfc2868105108e 0x1d8449f877d0f92 0x344487848d0eb6)))) (q (q (q (w 0x20ac0d18447098e 0x186000829f01ca 0x131c080809510a5 0x137426c87db0346) (w 0x20ac006806109c2 0x111c14f80d101ca 0x3600080571016 0xfec48386830689)) (q (w 0x12141d083a511ae 0x243c246875b127e 0x1d6417240618002 0x20ac0c183391366) (w 0x2c742bf88470156 0x3403084470c3e 0x256000880b00ae 0x27c36489af0919))) (q (q (w 0x2540d487e902ba 0x311c1868183047a 0x2ac58e882b0672 0x211c30f88c1053e) (w 0x3403084470afe 0x256000880b00ae 0x27646b892f14d1 0x31ba04fc3a5004d)) (q (w 0xe8421240ab8ace 0x24bc04e8087004e 0x13643ed809f11ae 0x184223809509ba) (w 0x44058057001a 0xca415084a0801b 0x39441589ab098e 0xeb2013c1ab01a2)))))) (q (q (q (q (q (w 0x27400587db0c86 0x12d41d280c7125e 0x24fc0138933090a 0x6ac393848d0eb6) (w 0x111c14f800d114e 0x402b850b1016 0x26426d87da801b 0x16ec6508226804f)) (q (w 0x20202bc6411856 0xa52030c80b0332 0x23c2040cbd50c16 0x214c03d81d70ab6) (w 0x5aa03dc0011016 0x27401340958606 0x66446b892f00c2 0x6dc61740279016))) (q (q (w 0x12d4263882b01ca 0x3403d88e480c3 0x54c0a6400d8002 0x2ce2d5894280f7) (w 0x4545098b250379 0x1a0c3f4818f0516 0x13f424d890708e6 0x23042658421151e)) (q (w 0xa7c00680e1021e 0x65422384c7028e 0x4644b840c78002 0x126c26d85790fb6) (w 0x131c08880e3151e 0x1a0c1b540e3832a 0x31c07189070207 0x2304223857f121e)))) (q (q (q (w 0x31e000800d021e 0xa208cc4d51969 0x121465a84cf09a6 0x45450986b3127e) (w 0x31c095c847030a 0x3407088c1028e 0xdd2063c001053e 0x246c10786f104fe)) (q (w 0x1ae44b7871307d2 0x62c18680e10d66 0x57420086fb022a 0x13440c5830d01c2) (w 0x12d41084133899a 0x4cc3f4819d01b6 0x20ac08788c10996 0x2514033868e81b7))) (q (q (w 0x4ce0c580e1074a 0x2b0a0a6c20f06e9 0x111c2bf890f01b6 0x20ac0c5829f01c2) (w 0x54e0068001018e 0x247424684cb04ad 0x1ac425a86410c3e 0x46460b8211121e)) (q (w 0x31c4158153108e 0x3840878001088e 0xb12063c29f001a 0x108427e849b07c6) (w 0x54e0878195098e 0x15dc46b84e30781 0x1f6c2d4865b0606 0x54c26584df09b6))))) (q (q (q (q (w 0x38c48789070d06 0x34070810f0afe 0x51c06388e5053e 0x4ac0008447098e) (w 0x3407088c1028e 0x104a095c001053e 0x38408a86b1123a 0x54e415818b11ca)) (q (w 0x190c232846d0f35 0x2f5404088990146 0x2c6c32a82d482bb 0x54a0b8c96f127e) (w 0x34095829f018e 0xb4432940c78002 0x243a095c5a9075e 0x54e26584d506f2))) (q (q (w 0x15402f806713a9 0x5ec49f8113090a 0x12e43b1875b0d76 0x1560708933091a) (w 0x211c0bf81531585 0x38422382330e8a 0x31c453829f001a 0x169c37c400d8002)) (q (w 0x1904052405f8542 0xa458d40678e8a 0x29608a8a130d66 0x1f4c0b9c2ef0d31) (w 0x11fc22b823682eb 0x5ee3a6872d07ae 0x200a0dbcbe10019 0x38400681b706c2)))) (q (q (q (w 0x186440141b7853e 0x8f66498ae4844f 0x131c0b9427f801a 0x4541b685e082e7) (w 0x196c27e859508a6 0x1aec3cc84c7032a 0xc343ab87531046 0xe9402d84850606)) (q (w 0xd8446e88b5107e 0x6dc00684470012 0x132c14f827f0d06 0x6de00684d50856) (w 0xd8446e88b50205 0x10ac13f800d0012 0x256a081c00d036e 0x145457241b7925e))) (q (q (w 0x40e081800d04ff 0x6142678c170149 0x23d445a857f107e 0x1d5c35d80e106c2) (w 0x19045dd84850866 0xd8446e88f5074a 0x38411e85d30012 0x34081842b0996)) (q (w 0x20fa11ec29f088e 0xd8447a828b8afe 0xb4e0708cb4858b 0xa7c215823d058a) (w 0x8f60818447001a 0x8f40068001036d 0x132c25a8256836f 0x61412bccb51426))))))) (q (q (q (q (q (q (w 0x15ec46d870b0c82 0x6dc070861b15ca 0x111c006829f047a 0x238445141038206) (w 0x9425e876c836f 0x8f63208b1d0902 0x29a14fc0e5105d 0x9ec1c440a78992)) (q (w 0xe3c06b8388858b 0xe9421740d7833e 0x1c9441f8c7b0fc2 0x9fc075841515ca) (w 0x3ae2158361113e 0xb5e43883e70fe9 0xb960e083a512ed 0x208218ac3290451))) (q (q (w 0x120a1a2c8231806 0x2b9c401436b92ea 0x16543db436d8ffe 0xe4625a847d0cb6) (w 0x18ba1ebc5cb18f9 0xf7630c85630932 0x262455f8acf13c1 0x20040e083a50e4a)) (q (w 0xdb42ab855d0ac6 0x1fd430d86311006 0x14941d089b486db 0x10060348a9c87cf) (w 0x104e2ae856911b9 0xdb60758be106d9 0xdb420acbe10ff1 0x109661c822a86db)))) (q (q (q (w 0xb92215c5950f45 0x2c72172c97b0bfe 0x10be3208675089e 0x18ca219c3231111) (w 0x2c644444447925e 0xf661d283d888c3 0xc8c2f284f3163d 0x11f42ab880288fb)) (q (w 0x1fdc11386330c62 0x222424b8a32844f 0x10cc144861908c2 0x3ac11382890c32) (w 0x28f2113c41506da 0xdb62e783c704e2 0x290c58f815f1469 0x57e1918b5f0bca))) (q (q (w 0x1ac206c40d0919 0x292a219c0e1082b 0xe9417244618e4a 0x241412f42e58382) (w 0x79c0c48a2e8903 0xf3c10387df1592 0x23344278725077e 0x1b6c24081c111c6)) (q (w 0x107401486f7016a 0x1dec2428483091e 0x24fc48e86890f32 0x1adc26884cd12de) (w 0x45c20686b30d62 0x1212103c0e108c2 0x1c941d287d507fe 0x81c43b886d10de))))) (q (q (q (q (w 0x18c42b185570aba 0x1354206420781c2 0x12060cf86f287ff 0x142c172857d1076) (w 0x15f4240883c8933 0xacc21b85dc8903 0x1c9454983cf158a 0x167426688cf11de)) (q (w 0x1bd437d80b50f06 0x120c247841d0052 0x24743cc877b090a 0x1ac435b896f127e) (w 0x38423081170d66 0x2fe420684cd09a2 0x11841ff84990902 0x18c410380e10e22))) (q (q (w 0x279a014c20710e2 0x2d60688a951702 0x13cc0d388d313cd 0x30043198a3b016a) (w 0x81e23e8632816b 0x1f5c3a987330801 0x27ac4478725090a 0x28ec2ab847d110a)) (q (w 0x18cc2498631016a 0x14742968a34816b 0x2d7c5b3815f1486 0x43c05a88890646) (w 0x7640b0415f8c62 0x2d9c23e8a43009a 0x219419182b716be 0x3ac014815f0c66)))) (q (q (q (w 0x6045614029844e 0x186c014415f89aa 0xf3e0af88328053 0x1d4c34d877f0f45) (w 0x1c4446d44378eae 0xd52230c8e905ca 0x18cc240c37909da 0x118607084610933)) (q (w 0x128e318855711e9 0xa411384610932 0x81e103889488c3 0xd4405a86ab0af9) (w 0x18cc2498631040e 0x2d424084a2816b 0xa411380eb0c66 0x2d60148c9f08c2))) (q (q (w 0x121c16782af0f59 0x120c25a89310606 0x454359893f12de 0xc5440a80dd0302) (w 0x190430b83571066 0x13cc1a4847c8303 0x60443286a50c66 0xa405a887d0c2e)) (q (w 0x10aa014c22701d6 0x1d6c32d869b0efa 0x24cc24684b50ec6 0x121456a87a2816b) (w 0x1a6c49f877d0f92 0x1d6c3b0806300b2 0x384246840d0ec6 0x81e2d486528303)))))) (q (q (q (q (q (w 0x1d8c18ac69b05a9 0x70405a848d0606 0xd263218b38816b 0x226c1abca5f113d) (w 0x89c070886705ca 0x2892215c02901d6 0x300444f44618ade 0x10ae014842b113a)) (q (w 0x1d2c0688a791335 0x21fc11380dd1032 0x2832215c0290856 0xd5c44d89d700d6) (w 0xd5c601889e86af 0x3ac43382270856 0xa60148a5d0052 0x237c075c3a514d5))) (q (q (w 0x237c2ab88ea844f 0x124c46880eb81d6 0x16242c286330c62 0xd5e144880501c2) (w 0x34406e8cd712b1 0x18cc24988d101d6 0x20142c485850c62 0xd5c44540eb8512)) (q (w 0x3ae01488a101d6 0x23aa144c19f0589 0xa601480eb0c32 0x8aa075c5bd01fd) (w 0x190c32b42c58b4e 0x2b92053c0a71672 0xa601483578a7e 0x17ba215c5bd0bed)))) (q (q (q (w 0x12a43ed447d8b7a 0x121c4a18931085a 0x2c7423a842f0b92 0x285a240cc390456) (w 0xe463683b7064e 0x167c2aa851f0a42 0x39405a44998a0e 0x93c29684a39056)) (q (w 0x6ac1c4838f02c2 0xca4251424f8002 0x9c4238153049e 0xa4a127c0011016) (w 0xe24250816505f2 0x20ac19489ab098e 0x93c17280d101ca 0x142c0d585e51122))) (q (q (w 0x400688791016 0x1874240424f8052 0xe3c62e816085f3 0x2a840d844818712) (w 0x1204193848702c2 0x235c2ac84a38a0e 0xf9a270c80b0356 0x19942d5824b096a)) (q (w 0xe241c7826b02c2 0x1bf426a869c87cf 0x41415782cf108e 0x121c415879701ca) (w 0x11641f383030652 0x1c9431087e900d2 0x141c1618499120e 0x21e447282f9121e))))) (q (q (q (q (w 0xf340d58001001a 0x2e2c39b838887cf 0x13841f388910646 0x202c12788e50356) (w 0x93e014800111e2 0x148a1f3c26901fd 0x202a0efc51f03be 0x138459644ed81a6)) (q (w 0x13b4483874510f2 0x23c4405824f0356 0xb142f844e18052 0xb1636e85bb0dca) (w 0x21e2276c02909d9 0x13b448385510e8a 0x1384014880b0356 0x77429144e1849e))) (q (q (w 0x285c1db44ed8766 0x241a28ac1dd0a1b 0x152c2a888e500de 0x1e6a037c3cd0a7e) (w 0x2a442f886430b7a 0xebc6368327053a 0x141c2cf85210a3e 0x15242a788011012)) (q (w 0x17a292c53f0fea 0x30242c885bf090e 0xa341c3452d8542 0x15de05e81610ab7) (w 0xafc608457b8cba 0x32b42cec1610b1f 0x15ec18b877100a2 0x150440085070036)))) (q (q (q (w 0x149429f852d1012 0x138416188030ffe 0x204c4a14525849e 0x172461a84870952) (w 0x8ac58e8475085e 0x20242a088011872 0x1494407861d058a 0x1384127853f1006)) (q (w 0x152426388148a4b 0x118c2fc452d98a6 0x190c14983af0f36 0x1eea2bdc5210a3e) (w 0x26522ebc86d0932 0x152424388210b7e 0x1786194853f102a 0xe3a2f3c53f154d))) (q (q (w 0x34c29246258356 0xa4c2df85e681a7 0x18ae5578be68bcf 0x128a316cadd10d9) (w 0x195629f84a38356 0x1384069862b0a4a 0x153c41440d3849e 0x19f42914669902a)) (q (w 0x1ecc1d0869b0ceb 0x1a1e15086248cf3 0x32bc2f8859f03c5 0x121c02885bf042e) (w 0xa843438327062e 0x6ac3a1468b8586 0x1a3e29280d30d1b 0x2be2348c7710439))))))))) (q (q (q (q (q (q (q (q (w 0x14434880870946 0x1a2c3478327062e 0x1384127853f01a6 0x182c2bd40d38a4a) (w 0x128e2cf8a91174e 0x128c18b82931811 0x21842a788ef0b3e 0x11dc2bdc53f10e2)) (q (w 0x138412780d3119e 0x2eb447440d38a4a 0x175c25182c508ef 0x153c48545258a7e) (w 0xe640ef468b90fa 0x12a400b80190026 0x10b42128b1d085e 0x1a2c30e89311286))) (q (q (w 0x14fc292862b0a0e 0x17c42cf88e8885b 0x121c43e85bf0a92 0xc5c29f8293058a) (w 0x11d62e484748a4b 0x18ac3458425090e 0x242a216c42d0a4a 0x172429a45258e72)) (q (w 0x121c149895e8d1f 0x23bc2cf8a91062e 0x190429f88610a9e 0x128c2a488008d2b) (w 0x1a5e29f87ff0fea 0x1a7e443854910c9 0x1454442415582aa 0x167c25185210a3e)))) (q (q (q (w 0x14fc34b81550a0e 0x55606984e1049e 0x1a5e3fa854f1011 0x1a86447854f10c9) (w 0x55434b86550c55 0x17c20aac4e1049e 0x19562cf82930b7e 0xc8c34f86a1090e)) (q (w 0x93c29f8155062e 0xe3a0aac0d309c2 0xe3e15087f7130e 0x31f432284bd12c1) (w 0x26942de85bf0476 0x1ffc238871d0b22 0x14fc1c78b8b0542 0x55415080d3049e))) (q (q (w 0x1fdc4c38742871f 0x1dc402882168d2f 0x141c41881d50036 0x1a8c190897c8d47) (w 0x13841c7853f0d2e 0xe3e127815501a6 0x1fdc44280870d21 0xc9c18b832300a2)) (q (w 0x93c29f8155071e 0x128c477415581a6 0xe3e29f88610a9e 0xc8c1c7832110e1) (w 0x55440188cf1112 0x34e06984e1049e 0x21f4251854911d1 0x55629f82c511b6))))) (q (q (q (q (w 0xc8647a869510e1 0x148428f83230a29 0x21bc283859f0932 0x145629f896b10ee) (w 0x167c0eb850d0a3d 0x2002286c507052a 0x14fc150850d0c4a 0x141c00d85768c4b)) (q (w 0x197429f862515f2 0xb142868af48aef 0x149440446258a7e 0x200a292c5770c4a) (w 0x14542928c7f0d0e 0xf342a9854d0a8e 0x200462283c68a4b 0x17c43f2859f088a))) (q (q (w 0xa8424385bf0bee 0x15de18b832700a2 0x32bc62281010eed 0x1442bb88090ee2) (w 0xe322bbc317064e 0x9c413986910242 0xa84243859f0be2 0x15dc63f880311ba)) (q (w 0x151c28a8525062e 0x34c1e685530a9a 0x34e270824f0a7e 0x486438854f11dd) (w 0x93e1d981d70be5 0x23da270c0510d21 0x15242a788df0946 0x1a3443945258a7e)))) (q (q (q (w 0x23ec00088050a4a 0x149606988d10052 0x23da270c08709c1 0x15242a788df0caa) (w 0xc5c24384e110e6 0x20144688525064e 0x23ec000853f11d6 0x1432270c02901a6)) (q (w 0x21cc47b88df0aee 0xf342a9854d0a8e 0x23ac000853f09c2 0x34e01480d311f6) (w 0x21b443b84a310dd 0x20ec251883c89c3 0x21b4654886e8a4b 0x12d430589ca8aef))) (q (q (w 0x19562cf89531522 0x69c415815f1269 0x120c59787a28d0f 0x1a364b7893f0efa) (w 0x1a1a34ac26d0361 0x1941ff468781c2 0x18241a787e9108e 0x182607086870712)) (q (w 0x45234bc55f0589 0xd44070838902fe 0x2cb4070868d0d66 0xbe44728697120e) (w 0x235c0698609121e 0x1a421a8c02911e2 0x32c0298c11068e 0x1aec29b8113021a)))))) (q (q (q (q (q (w 0x123402a87630a16 0x6b426a882b0fd2 0x5fc49a81a701ae 0x2304087874503e2) (w 0x34c07082c30052 0x19c48740d78ace 0x43c1a8887901ae 0xa447888d701a6)) (q (w 0x132c25a8a8e81af 0x6b626a89348227 0x284a1a8c0d116bd 0x2c7c0bf8537896a) (w 0x2d7a304c0d30bca 0x43c1c481a705da 0x141c0d9816101a6 0x2c7a176c6090ab2))) (q (q (w 0xd441764609991a 0x35c44888f111ae 0x3042176c1fd0052 0xadc0f888bf02c2) (w 0x224417688790d2f 0x35e01488f101ae 0x25bc16782af0f01 0x1940c4811b0d66)) (q (w 0x211c13d838d0522 0xc0c478868702be 0x279c2438317064e 0xc8c44883291056) (w 0xa46069802901ae 0x121c193822b08e9 0x32bc2ce88ba8457 0x159c02887710d22)))) (q (q (q (w 0x8ac487829110f2 0x235c06b8327062e 0x128a06bc02911e2 0x22fc0b042918ad6) (w 0xe36238892085db 0x11d63a2817f1585 0x280c3bd82b30b31 0x164100869b127e)) (q (w 0x10343b1875b00c6 0x3840008549091a 0x233c2eb8adc80c7 0xa4434f420183fa) (w 0x153c0fe8885111e 0x2dc40d38b108947 0x7f429688210b3b 0xd4425145d78a92))) (q (q (w 0x3292355c00100c6 0x5fc4b0860b0902 0x14fc4998ac3096a 0x18c251854f0a92) (w 0x19a2355c6ab0002 0x8642eb881f0522 0x37407084a303fa 0x132c000810f01a2)) (q (w 0x12d4208852c8433 0x67c0cd8a8f0fbe 0x14fc08782910a4a 0x135410c84cb0baf) (w 0x7f4100838f085a 0x1ab600085490d56 0x2114283819f0901 0x10b426a86ad11c6))))) (q (q (q (q (w 0x14fc1618201071e 0x42a7854903fa 0x7f42eb44818d56 0x1aac26a82190996) (w 0xa2210cc0010a92 0x238c283853f0366 0x21142a4854f071e 0x135424084a30432)) (q (w 0x866000854f0d56 0x2e9c0cf827b0481 0x2b7441d85070366 0x86429f88cf0f76) (w 0x120425186ab09aa 0x109458e42198002 0x55448588e30c3a 0x1aac26582190642))) (q (q (w 0x42a7854903fa 0x208c14985e08433 0x90619483171052 0x18c44485e7111d) (w 0x18e00082010a9e 0x14e21c7c42d0641 0x7dc27e84fb07c6 0x67c5bc86510c42)) (q (w 0x179c47188450a0e 0xc5c193853f0af6 0xc8c4f3815f090e 0x132c00082410652) (w 0x121c100838f00c6 0x153c10c83170646 0x18e00081fd0a92 0x1b1432284af0601)))) (q (q (q (w 0xe2c1e182af0526 0x14440b083f11406 0x12142d385a50742 0x1a6c49f865b151e) (w 0x1d6c25a817f00a6 0x24cc561840d0ec6 0x38429f810f091a 0x1384000887108e2)) (q (w 0x18c000853f10da 0x86602f8c088403 0x90600082a10a7e 0x87465780490115) (w 0x233c376808b8e4a 0x429f810f0482 0x5c3b442418542 0x8021f1c0190026))) (q (q (w 0x2112100c0630482 0x13ac119882902be 0x38410088770483 0xa8410c420180c6) (w 0x8044328885111e 0x80603180010a7e 0x37440a852d0b39 0xf3c296421981a2)) (q (w 0x8641ed88d3033e 0x804000886d0522 0xbb41c343cf80c6 0xf3c216c2a107b7) (w 0xe9c43b43cf8402 0x18c0878201079e 0x2f41a6855a8403 0x43c07088b31112))))))) (q (q (q (q (q (q (w 0x19fc54043a788ea 0x6cc0b0804c879f 0x18845af82b709da 0x21b443781210a0e) (w 0x1a5c46e44818a7e 0x8061e782008947 0x22520aac1550641 0x11d2162c889058a)) (q (w 0x429f82c501c2 0x23a414888da858b 0xa841ed82c48523 0x242a162c00102aa) (w 0xb1443b832180ce 0x19c1d342c5821e 0x15042e9810f071e 0x23d21d3c001058a))) (q (q (w 0x19c29f8af30d46 0x43c1d38481079f 0x416285410ba6 0x682100c0630402) (w 0x99c63041a1821e 0x91c04786630cc2 0x18a40f2809b02b6 0x3fc228812702b2)) (q (w 0x16f418086c70f52 0x1d5c3a9893f0786 0x1b141758645057a 0x9e414984830312) (w 0x12d4261852d097a 0xd3c27e87d50716 0x20cc238819f0336 0x21cc436886910e2)))) (q (q (q (w 0x135426580010a7e 0x196c27a85f8811f 0x23c150805f08be 0x18c000853f0a16) (w 0x26e10084cb0342 0x17c42e8850d1645 0x26942d3846508e2 0xe2c25e827b06a6)) (q (w 0xa8438e819f151e 0x23a093c4e10a4a 0x26c21680010432 0x14fc08781270a16) (w 0x197426580630002 0x2112047c20109aa 0x18c04788770466 0x1992047c20109aa))) (q (q (w 0xe2c49f86950122 0x18a40cf834f0f52 0x14fc43781211066 0x26e119883c8123) (w 0x18a43d986bb0229 0x2443a2817f024f 0x135426580630342 0x42a085d30402)) (q (w 0x26a048c08f0cfe 0x15040488481017e 0x18c000808f0ba6 0x2047c20109aa) (w 0x34c06b808f071e 0x302446d40918052 0xc84150806700be 0x429f810f0a82))))) (q (q (q (q (w 0xa406980d7011e 0xa3405e405f8122 0x19c57988f5070e 0xa44485415992ba) (w 0x2f4474415b80ce 0x564033834d11ea 0x43c02f815b0ba6 0x34c06b808f0002)) (q (w 0x18aa02fc0910052 0x562048c50b02aa 0x4087809105da 0x10943a081208123) (w 0x138443786410ba6 0xa420aac53f10fa 0x2440aa83cf0dae 0x17c2658001021e))) (q (q (w 0x35c0318201011e 0x21c202fc02901a6 0x142c436862b0bce 0x1dc40f481be811f) (w 0x14fc285808f0123 0xa4c2bb408f8002 0x56634d867c82ab 0x264c31485070cf1)) (q (w 0x55443b867f10e2 0x429f886510de 0x1ecc0ac85f282ab 0x6e428c41598742) (w 0x7a43a2821702fe 0x13542c180010a7e 0x23c0aa877108ea 0xc5c1938303090e)))) (q (q (q (w 0x18c191832913ce 0x142c048838e80c7 0x236a047c0010a7e 0x240c2724091871a) (w 0x132c1bc82d510ae 0x5563a2817f08ea 0x1e3c44a82bf0f59 0x32bc0dc804902aa)) (q (w 0x1dc40f48217043a 0x14fc243808f071e 0xc5c19383030002 0x18c191832913ce) (w 0xa406980d700be 0x17e2a582e48093 0x7f41e6849911e1 0x34c070805f11ca))) (q (q (w 0x18e01480491122 0xa406984331121 0x24743f1408f8092 0x1d5c3a683a30d76) (w 0x12d42298483136a 0x132c26684fb09fe 0x23ec08783cd0936 0x241c2a8808f1182)) (q (w 0x1ac343805f00c6 0xa444880e10092 0x7c4045406381a6 0x150c48388f10542) (w 0x3429f83cd021e 0x54c02a408b91f6 0x5fc49a882b0fd2 0x22c3a280c10e4a)))))) (q (q (q (q (q (w 0x2304448806310f2 0x15602480d30052 0x14342f885bf090d 0x223c44489290542) (w 0x1452031c53f1602 0x15342a3855308ea 0x254a045c3cd0002 0x23e2cf85f909ea)) (q (w 0x121c2df819f107d 0x1d142cf85f1011e 0x135412082a10136 0x145403180e10116) (w 0x154c2a685470a7e 0xf3406980550002 0x1bc47840558092 0x9e40bf8b8480df))) (q (q (w 0x7640b083870712 0x2d9c0dc806b0646 0x17940d686088117 0x7f403783510116) (w 0x154191804901a6 0x7541c2406f8052 0x21e434b88f08117 0x1be014805500de)) (q (w 0xf3428a808b0945 0x151c2a685530646 0x15403780010a7e 0xbe447840558092) (w 0x2244070805f11ca 0x19c11588f080df 0x1be087806f10f2 0x2d7c1aa801514b1)))) (q (q (q (w 0x243c03786a50646 0x124069810f0052 0x19c47a401580aa 0x34c08783210c4a) (w 0x154c02a85470a2a 0x402483cd0a9a 0x7a42454067802a 0xc5c243877102aa)) (q (w 0x18c07080670606 0x151c28a853f01a6 0xf342a6855300aa 0x18e00a80010092) (w 0x22c47486d711c5 0x14fc28a80630646 0x42a9854d0a8e 0x1241e68055002a))) (q (q (w 0x190c2de8b38802b 0x92c50b8a910be2 0x14845bc851f04a2 0x229444f859f0a0e) (w 0x7f42a4854f113a 0xe406f40498a7e 0x31bc10e829903c6 0x14fc285889f03e2)) (q (w 0x229444d80870002 0x2e9c195838c80ab 0x219c4528055113a 0x402487f91136) (w 0x15600a8029114e 0x7c463c84c5198d 0x174c2a0889d113e 0x14fc3fc808700aa))))) (q (q (q (q (w 0x229c000804910ce 0x5444d865d0052 0x195c2d2834880ab 0x19e1e180ea80c7) (w 0x1be25e84c31671 0x19c03780630cb5 0x12429f889f143e 0x226c01488a70002)) (q (w 0x247449d4063802a 0x1ea43d386bb127e 0x150433f86290f66 0x1540708063114a) (w 0x443f88a1112e 0x15600a8029114e 0x229444e850d113d 0x1541e6854d0a8e))) (q (q (w 0x402488670a7e 0x15600a8029114e 0xcac17982f11821 0x1fe40438a1f043a) (w 0x15402488670a7e 0x227c2a088a51136 0x5401488a70002 0x22e28882d480c7)) (q (w 0x1d8c3ad869b1636 0x16942598b38811f 0x184411d865305ea 0x132c44187d30c16) (w 0x23c247848d0776 0x19c238806f134a 0x18c0708a1f0c42 0x14fc2a088a5113e)))) (q (q (q (w 0x4024886710fe 0x1541818029114e 0x1e92031c0151136 0x219c3fc889f049e) (w 0xa445380010092 0x54031889d1136 0x206425a84108137 0x1f64322831d17aa)) (q (w 0x541c682a30656 0x264c0ac889e81a7 0x34c452867f0c52 0x18c44e809b01c2) (w 0x124433887f1136 0x5401488a70002 0x226202ac0550606 0xedc21184290f12))) (q (q (w 0x141c14a851f03ae 0x229444e889f0b3e 0x14fc1e6854d0a8e 0x1aa2031c04910ce) (w 0x26e2dd8bd30b4e 0x22ac0248867113e 0x229c000806300aa 0x1a3a069c0150052)) (q (w 0x35e30e823b00a2 0x2ce406fc3af1385 0x35c160861508f2 0x93c3b7801b184e) (w 0x227c2b9861d0a0e 0x34c4528541113a 0x226c02a88ab0c82 0x14fc024886700c6)))))))) (q (q (q (q (q (w 0xa400a88a70002 0x156231842a8093 0x2ce423585a50bf1 0x190c322832b00aa) (w 0x3140a4840e80c7 0x19c4ff8b39014e 0x32450f82b716a2 0x1524433889f00c6)) (q (w 0x151c44d80490a7e 0x5401488a70002 0x16fc147859080c7 0x219c024806309ae) (w 0x227c2a3889b0a92 0x5401488a70002 0x16fc23185ee80c7 0x2e9c321823b1672))) (q (q (w 0xf9a053c59f1522 0x16fc2f785f107be 0x147c1d780a709ae 0x226c44f85070366) (w 0x29e2cf853f0aa6 0x7542908507113d 0x22742cf80a710ce 0x229c000853f00c6)) (q (w 0x18e0248029002a 0x8ec02885cb0a69 0x180c32186451672 0x219c15887f880a3) (w 0x22ac613806e814f 0x24fc3d486290cfe 0xe8432b84b508fe 0x27145048051012e)))) (q (q (q (w 0x2f32028c50703aa 0x1214455893f0cfe 0x1d2c18d80dd01ae 0x28241d080a700a2) (w 0x227c0ea8507012e 0x1534433889d1136 0x18c452854f0a82 0x229c000853f0092)) (q (w 0xcd200ac029002a 0xeec1fa402980ee 0x9e43ad85f90912 0x39418687010d1a) (w 0x20ac26a81830686 0x7042cd8471108e 0x28a4448880b004e 0x1a62024c015125e))) (q (q (w 0x190c32687db0786 0x16ec2d38bd280a3 0x18e1ee880f1286 0x195c2548ca102f1) (w 0x243c3208c2b0b76 0x126024806380c6 0x17e2028c60300a1 0x122413c83bb07ea)) (q (w 0x394186808f0e02 0x20ac26a81830686 0x9c238859b108e 0x224440581c1125e) (w 0x18c024801515ce 0x12d426382108093 0x1462d280510cae 0x17bc26184bd1745))))) (q (q (q (q (w 0x2b9c23880510cb6 0x2cfa028c015021e 0x2f4a031c5bb0b7a 0x144024406f8b76) (w 0x120c18689728093 0x8ea028c4b518ee 0x19145cb865b0b4e 0x29e32b80978c16)) (q (w 0x221400a80e100a2 0x186451481c1125e 0x12602488d7110a 0x3262ae855f11ad) (w 0x124069cae711c9 0x183406d40498192 0x243c44684890996 0x211c1d084b500ae))) (q (q (w 0x1d542c584850906 0x1bf4382891d0d72 0x32408780e105aa 0x15e0e0801511f6) (w 0x3ae2d3824d0be1 0x2e420a4c5bb17a6 0x1543f480b10106 0x60c3808279050a)) (q (w 0x20ac11a834301ca 0x9c2cd8075108e 0x224418180c906ce 0x15c0a4890f1016) (w 0x5457388910382 0x12406983030192 0x15608583c68093 0x6540fb811101fe)))) (q (q (w 0x289c46b405785de 0x3092024c0c90092 0x9a42f840838b7a 0x3260da823a8163) (w 0x236a069c575119d 0x124c46741118926 0x34c30d862f0293 0x170c5e940d38092)) (q (w 0x2c20a9c2ef0662 0xce438040b184e2 0x5663df8a0a82ab 0x3842c5868d0d65) (w 0x34c478415b802a 0x31d454840498092 0x15a42cf86030c0a 0x5e602480d397f2)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,991336),(2,1842008535035191302),(3,815244448400998452),(4,16711983273),(5,120960776265888),(6,136350784110696),(9,119860593524869),(10,2072640),(11,119860593524871),(12,119860593524883),(13,9335097462319832473769),(15,136350113235064),(16,1085478022457639057),(17,9298028300793945784350),(18,1148557008704356527),(19,9335169481423849062424),(20,69823878770930478168055943),(21,4219246330294769081509776649846929),(22,1004414879170551860),(24,548888),(27,8560320698774136848533),(29,623994323798522638502382862469),(30,56826192044940169124266052),(31,5030612046638600864382017795006513),(34,138553096519884),(35,12618906069084391374855),(36,76473450448188502444671017),(37,113263121064073),(38,74355948470780806523027496),(40,626464460408958051755535663124),(42,113263121064095),(43,42041724016742029453920392848723927197),(45,174245675508139082773148121130406032875545),(46,12101532526851450544135),(47,454903698095939604),(48,76473708671047347946823730),(49,8892407130847169839230),(51,8892375605649040023718),(54,2821381867769788560186814057012945851031691384),(55,1148557009375518892),(56,9683574657464371154561728542199904073750587580422),(57,1032478868691151475262013620228),(58,1085494517279432839),(60,62871559003799854209179781),(61,86441664509200697687007261),(64,9335137994716076122276),(65,74357830281905344559571145),(66,74357830281905344559308966),(69,93091162381483425000759316),(71,12654939368054990479380),(72,76776124683523665716822088),(74,8117288054694178029629),(75,626473529050466816413818126524),(76,972891332455694495),(77,1148557009375518889),(78,76473708599011747832594456),(79,55531646033940),(80,846776247694762153),(81,9335137994716076343465),(82,262470492037431278103207026708),(83,76473634974204629448622268),(85,1040442026183917704),(88,1085497268139057319),(89,1148557008569860269),(90,76468395468307869854933012),(92,7969898762884168753285),(94,9372026980363983503529),(95,125906699329705),(96,12953395357),(97,1950086128187113491),(99,1116985623434821697),(100,75564874335434732050047133),(105,9335174030110768922792),(106,1860015785242763283),(107,77077581330138582339649705),(109,337586529556357552169966399561527911161881),(111,9335097462319832735945),(113,626472622171310365394529878136),(116,9150292209824074612856),(117,9335137999664683917485),(118,9408956492908831801464),(120,37385073229832),(124,98966516727957),(127,1071984270166769830),(129,92915846938689),(136,1144051209113419848),(137,9150670516041265438813),(140,571992888884535316),(142,8892235963271715520648),(143,626472622171364408590058324088),(144,1080990365681393769),(145,1148557009711145167),(147,576527274904592404),(148,9150589483137300160632),(149,9335097462319430082761),(150,1535745066797269000),(151,2878016373705731522564),(153,30528070462667263039447057),(155,846783026726162629682228797491),(160,4686017966014822866973),(161,188025011748895),(164,136904634474568),(165,126458468614348),(166,8194885799887723269925692030418976),(167,9408979010358219489392),(168,1427420573762736282631082563292849608996323334),(169,1148557009375174813),(170,472912742265432008751646507028),(172,11843386225899132665907),(173,626454483229301966703929057305),(174,626470506108633883748926300316),(175,571974197052645396),(176,12953575596),(177,8228238736214193242252),(180,37887460549781589250162963966414004372),(183,1148550411634647206),(184,8458012414493703636367154459328518),(185,626472017708684324441637109917),(186,5132058769069541985837987443056797),(187,810734804546076693),(188,626472924402814813593043271721),(189,560804118181339986443303505563783516405788),(192,174245675650128338769495381124365569826841),(201,228700096462855),(203,8449514115399096279176),(216,1071984270167023791),(217,9335097462319832539309),(219,9408978987265320747029),(221,12819202207),(222,61147084234341886817455780249299451932),(225,99135754491495030840434713),(226,9408979020802506006697),(228,136348301197342),(229,130304611565733),(230,846776247426293908),(239,626467786025566774630070681732),(243,161631296610310),(245,7305671841799350550600),(247,76473450416678153091457193),(253,9076834016644946051240),(255,103366241132713),(257,981897982155915292),(258,140200685936797),(259,1139548160047939789),(262,9372085499666180849685),(263,14905541226988472623148),(265,103366240993432),(266,1139547059999326328),(271,9335097462316812542088),(272,138550545940501),(273,1148554810352263394),(274,15827531612268540362771),(275,68912756696696125531955220),(276,139104999669917),(278,14610298723676822274079),(280,1026924081684324520),(282,864795044384989340),(283,32039965719552235623956508),(284,13826064583),(285,12483674284),(286,77078356160946423746199576),(287,911162559226249511320072618031),(290,8892303531559777206425),(292,76472970621166809058091156),(295,1040457421494231173),(299,5172640922157994177275806599028756),(301,1116978479696379925),(303,89471357805394803795492870),(304,11693429340264335627368301347037987105325506002950),(306,1148550411634647238),(318,1139536058506838046),(319,16711491656),(320,911162559226249511320072757295),(324,106115489955999),(325,140204712968222),(329,132504104681649),(330,9335137994716478775460),(331,136901278638132),(333,49185655021042703056313826691548258340),(335,1144000075715223573),(339,1139541013222080686),(341,13355712633),(342,8855301951524280041616),(346,74960079298655800555143189),(348,815247201408360596),(356,136901278531605),(358,8560262138234817019975),(360,1130533264413204676),(361,423374102657753113),(363,136900472274968),(368,121509860581523),(370,3837377671029682675732),(375,139100905914525),(381,1116992224732848248),(382,1108009767241474203),(383,905316444572688532),(388,103915996954781),(392,8560226109437932273733),(394,1950091627557322772),(396,106115557081245),(402,42208120912556818514483215469777199236),(411,140199007158302),(413,1026920230775717916),(418,136899667460124),(421,76171219038349435975893196),(427,2039913),(429,140200551784613),(430,860287045972779165),(432,16711999657),(433,1148557009911931039),(437,414360306131959828),(438,5152348606011456168061907068584070),(439,22951829511),(441,136905372278937),(448,113263121064089),(449,22952861790),(454,1139543212245459120),(456,7221164273383223972913916424822805),(459,16913473705),(460,108311694327940),(461,109411205955716),(462,8560320698774136848516),(463,124804368744580),(470,628950013739516831068491284633),(475,112163609419908),(476,5152326320672602230556326653649028),(480,337582042843964309176648545800483879723028),(483,113263121064070),(484,1121522765616701574),(485,126457663250566),(488,83571339673624),(490,76473708526965702559785080),(491,72241841099633027699638296),(492,76471494881629913486237769),(494,136904701452441),(496,11400664334043095466032),(497,981897982156275784),(498,2801863),(500,11363649248705133256724),(501,108310486261780),(508,1139540462862180517),(509,1085478024269602969),(510,136349710483486),(511,571974196784168968),(512,99136086640974748669255697),(515,24483404498134713598263300),(516,113809252466820),(518,51678724390920),(519,120406322233476),(521,136905372803172),(522,423378499898908692),(523,626467179791220044850507489301),(527,76472712362189545466503193),(528,1139532766012235933),(531,16711991320),(535,1148557009710866622),(536,1139532215585505332),(537,423378500704346137),(538,140204712624285),(539,103064911087296948547690516),(541,4259616578594857141785841593246817369824018476),(542,1860056472676327497),(543,98964502642718),(544,8437796863928928358985980289687572),(545,1148557009912316094),(547,1121531555199123480),(560,136905708314825),(571,9371972902526926135401),(573,14631461010),(574,8892393620598915989711),(591,42207978933214922353554031713893818527),(592,626470203840285489743847989396),(594,74961850397780799579693176),(605,34894779011850233023436937081189076322049174372380),(607,72542190509187029289631765),(619,139100905971886),(625,1062975419631083653),(627,1112516666678870180),(630,8560320698774204096645),(642,140204712632501),(644,15436906723),(647,1085478024403820697),(649,75564874335436931207626906),(661,8892393620047616409767),(663,9408961004756541432034),(664,131404995559591),(667,121498182557716),(669,13355860100),(690,262473513909231446855698817044),(694,21103786620225480697436294949256937516),(703,17114833055),(704,316932297315451567319388684296),(707,9150616495386866688120),(709,1261043631872221204),(710,109961431515208),(711,127006345052307),(713,1085488469965529241),(716,841829452516177347846678298628),(717,1139543210366050457),(726,1148538865755349149),(727,1135039063399170220),(728,262471398547351086679644676114),(732,1648379043718479918),(742,1080995317645164718),(743,1144046262788145326),(748,109414628179988),(762,102762605782353958121209876),(768,1116976828751216735),(771,140203706269907),(787,99517144965253),(789,1080989266169765993),(790,8855337967673156640840),(794,136904701681880),(795,1139548157497426013),(799,12544925518279992524820),(810,12544925513334942113980),(815,1144013822497071230),(820,8855193845888011018268),(825,140202699489415),(826,762641190346958604860920340500),(829,138553767559237),(836,3481897),(837,9372026945722454581353),(838,1032518464258541976166102016020),(840,8560158547195238596744),(841,1823994134176776196),(842,1044962122512343215),(844,626472017708684324443113701564),(845,3547445),(846,3383390),(847,8412526037911579992116),(848,8855247895680609230900),(851,3481873),(858,2629913),(860,3514649),(861,3547417),(864,3318043),(865,1148557008502694056),(866,981897982156013608),(869,3547423),(870,3318049),(873,247610980067397176060280905734),(880,9408979025751315046578),(882,1148557009375518910),(884,8560329680133324923046),(885,3547433),(887,14905446628856040955950),(891,14499618272979467206722),(893,14942340130748496445506),(896,160950945671151468505186172948),(899,51177427936563469212387987540404125700),(900,132504104468637),(901,1139520665343819806),(904,16712122569),(906,3547457),(909,2150183033198643116711202311913476),(920,13614165544744260255752),(921,3481929),(922,3514697),(926,3318097),(932,1026900988382969956),(935,1126026915603955899),(938,3514709),(942,135255970693295),(944,3514711),(948,900800198816596040),(949,76473782494107423842148511),(950,1139548159443722414),(952,106115355779241),(953,138548264091780),(954,1143994578694602878),(958,3416421),(959,3481957),(960,127005539819679),(964,76473450484245343721824413),(965,9335137994714465509540),(966,1148557009375445173),(967,810728206269186100),(969,124524082295756912652320816),(972,3481969),(973,981897982156251301),(976,9408965512754617893036),(982,140204712542383),(988,126034354072493372836585513),(989,1026930674324283433),(990,51177427936563469212387987541813526534),(1001,9076883578782177681577),(1005,1117012568181407864),(1017,1085493417767805061),(1027,8892375589155761586312),(1038,218256145440774),(1048,1031430430090764457),(1057,1080934837189615646),(1062,12101519019901194674201),(1063,32946918338680239438708780),(1064,911162558709718157057434591273),(1065,136349710581880),(1069,945862058632498914051732004926),(1071,1080962876816883733),(1072,1035953266741813289),(1077,1044962122311188646),(1082,153940822007828),(1089,1044962122311188649),(1094,693319268340639316834523488276),(1105,98966516727829),(1113,1026919681288339477),(1115,9335178533160573698252),(1123,70376864899125),(1136,140204712509597),(1148,1148557009375518879),(1150,139100368904345),(1162,69823140833611887920095368),(1163,3023205),(1164,423376850027487240),(1166,3383639),(1167,1139543212245295261),(1169,2302046),(1170,1062970470419120180),(1171,3383679),(1173,138549270151198),(1174,119307280253000),(1175,119305065267224),(1176,140204712886460),(1177,6308986900),(1181,846853755896521469328711950356),(1182,127006345150633),(1183,3416405),(1184,8596867351469420511256),(1185,140204713017532),(1186,229252738228249),(1187,2810177),(1191,1085488469965537433),(1192,16712007896),(1193,1139543212245614780),(1195,262470492037476332793191841836),(1197,2040024),(1203,1139548159443640477),(1205,1035937876733272169),(1207,3416373),(1208,1139543210634739869),(1211,306273915075067924),(1214,8855464059666629992472),(1215,139100368904340),(1216,1148557008570138844),(1217,2596428234244067602451461721817108),(1218,17114800360),(1220,900803498021822473),(1223,25300795412),(1224,11363649242107861958661),(1225,70376864907284),(1227,17114800281),(1228,1040442026653720711),(1229,139104999612573),(1231,8892402627796627202245),(1234,9335137996364538290345),(1239,3449175),(1240,4722938507098839326751),(1241,1148557009711120606),(1243,1044961022799282245),(1244,76171182140357687318487176),(1246,1144046255405473857),(1247,12148048020),(1248,3837377681476855341064),(1252,1062977070778040389),(1254,139100368904339),(1255,89464348029142593159110694),(1256,267426484283635819374929559620),(1257,139100368904325),(1260,316932297389292598356305248276),(1261,1085498367650955437),(1263,140204578291884),(1265,9335178530949804883988),(1266,186923755470921),(1267,98966515687445),(1269,1026930678283411508),(1270,12617949348),(1273,1044961022798503973),(1274,1080989261941514281),(1277,89464680070542517336350758),(1278,1080949679992283157),(1279,103366241173637),(1280,99517749108884),(1281,1387137825643986969),(1282,3837251568591855321096),(1283,66497856775238581375606917),(1284,9335097462319832473764),(1285,14093889002891697963059),(1286,187468410421256),(1289,50579682566164),(1290,139102919237789),(1291,139101979844796),(1292,38688024574640083901292564),(1293,1126004373065261210),(1294,1148557009711120574),(1299,16712007911),(1300,136904768807128),(1301,14093889002893577035807),(1302,8892303531561723437192),(1303,279796513545776008663348224020),(1304,89464679944432381115809817),(1306,85772108734596),(1308,139100369068205),(1309,16712081639),(1310,1121523316177813670),(1311,10604445829),(1312,306261819037786120),(1313,12617949317),(1314,186923755315220),(1321,1148555360443285663),(1322,2801887),(1324,1116996073828696184),(1327,136905708331209),(1328,7969808689242353901701),(1329,107901352276055761768742960),(1332,1139529466739499168),(1335,12544812889798481444884),(1336,1085489570484183200),(1338,139654889455711),(1343,990910678767501457),(1344,8590925918),(1346,69827109068831),(1348,140200686010534),(1349,9076843046387409870919),(1351,9150670550130689835160),(1352,1139548160853319868),(1356,124807187701924),(1362,1067474072463057056),(1364,99135754491495030840434705),(1369,1031423832416747653),(1370,316951037510537185169835950112),(1371,125906229469332),(1372,9076816013242291151026),(1373,576530579479601183),(1374,8855301943827497287845),(1377,51679194193940),(1382,136901949825159),(1385,9408924974860010840240),(1388,9408947495606255337644),(1389,1135039056150732865),(1390,1080973869852729385),(1392,1144052859924390009),(1393,125355601207437),(1394,2040040),(1395,16711999689),(1397,1144039663100477509),(1399,99517144924293),(1400,8855464075059792781364),(1401,9372026978707803414633),(1402,9371972920119112179817),(1403,8412616104406569263134),(1404,1080989268317249641),(1405,1144052852475240513),(1406,1135039062794510441),(1407,1080990362527146085),(1408,8412616116501197168692),(1409,1135032463845695593),(1411,1148550411634647209),(1419,3394507171931082620936),(1421,27984953364),(1422,1148557009710989502),(1423,9335079442970970595496),(1424,13577380161132121882672),(1425,1026940575633997924),(1427,1148557008368713906),(1428,1032553218662287141958863921200),(1435,139102986404027),(1438,1139543211641315501),(1439,1144034165945630846),(1441,1139536064883048548),(1442,12617949221),(1448,12617949332),(1449,9408979023553701380196),(1450,9372085504066173853822),(1453,9076843046387410583687),(1457,9408924972660920287408),(1460,13134550210374026240036),(1463,9335043396581295685780),(1467,1144046262788145329),(1468,71335183677961894102401192),(1469,108312969494662),(1470,10330505466592283009044),(1474,257506036793989633953746812936),(1479,1148557009375109293),(1481,14905446628855839596585),(1482,11363487112520941248532),(1483,9076883579334148505775),(1486,8892362078356879474841),(1488,9335183041156771053688),(1491,1139543212245352635),(1492,2040009),(1493,1026924081281597608),(1500,1080983771162443888),(1501,77078245493997728710770894),(1503,130304745840813),(1504,140204444549336),(1505,1144046262788169902),(1507,1139548160517439645),(1511,14966915271),(1512,1786067),(1513,140204713033900),(1514,1139548160853319900),(1516,9224480046622554079378),(1519,4685927898421127274525),(1520,2039961),(1522,1135012667871715449),(1525,2793566),(1526,111225898279992691584786471),(1527,8412530547011919970436),(1530,8855193826645483528232),(1531,1062977070912282788),(1534,1121523316177813639),(1537,16711999717),(1538,3837377684774920159252),(1544,127006345150630),(1545,1148538865151713440),(1547,1261037034802487321),(1550,306277763567206420),(1553,1085489570752233617),(1555,9408884439714182586569),(1557,1148555360108077278),(1561,1720445434923434075),(1568,16712007833),(1571,17114325164),(1573,8892393620597372231855),(1574,1148557009375502556),(1576,9408924974860010840272),(1577,1139536064882180124),(1583,911162558709727164256689332265),(1584,314468810017930061361778638892),(1585,1062977070777794597),(1588,8590925894),(1589,9408924972660920205478),(1591,1044962118485704840),(1592,584377824689863841435209760933),(1595,1139532215181967388),(1596,127008962560169),(1598,981897982155882520),(1599,1080990362527146057),(1604,9335178533160036696237),(1605,70377267994655),(1607,1261043631872221192),(1608,74961961145781643725971576),(1610,1031423832416788613),(1612,8560149533948669903012),(1613,8560194570494699405465),(1615,16712130686),(1616,9335137999664684048585),(1623,1044931881915957381),(1626,423374101181308948),(1629,1135012667871666289),(1635,130857387729065),(1639,89466672372950071207338009),(1640,972865490711109768),(1643,139103052849180),(1649,16711999704),(1651,1148555359906750654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6265bc824b0a41 0x93419982f103f5 0x141c5ea8a91098e 0x624302860b0c26) (w 0xe3423885ef04da 0xd9c46b856b0b3e 0x1260248179002a 0x5e632184c10cb1)) (q (w 0x21b42ba849312a1 0x2742024c04910f2 0x31ac22985950776 0x9ac13785f70be2) (w 0x140c07582f10476 0x157411185bb0dca 0x203c21a88a281d7 0x23a20cdc0e117c2))) (q (q (w 0x186c0cd805f16a6 0x8ec5cb88028337 0x196c30586450b4e 0x2f8445184c70452) (w 0x1574213419f8c36 0xb94070819f0343 0x2e5c11d419f8a96 0x4b20d6c60b0c8a)) (q (w 0x314c241812d8316 0x23720dac015096a 0x7d41e441bf835a 0x17ac27b82770aba) (w 0x17140568451037e 0x8ec0dd846509be 0x19142d385a51646 0x6d432b865b0c86)))) (q (q (q (w 0x22cc08c806b107a 0x66c0cf8be11002 0x228a056c61b002a 0x66e5f0880f02a6) (w 0x15c1dd81430fe1 0x131c0fb85bf01fe 0x2f84451842705de 0x1d6c0d0819b079a)) (q (w 0xb941d287b901c2 0xbba0a1c3030a96 0x62c3de882104ba 0x1a6c0c9811b172a) (w 0xc0c3ab893f0d76 0x15a0cdc8b111be 0xb3a02bc2ef0b7e 0x1ac44b7891d026e))) (q (q (w 0x62c25b811b0d66 0xf3402b88dc826f 0x121409b84131042 0x20f40da819b0906) (w 0x2004459811900d6 0x22c45a98be111d2 0x2b4181814311be 0x23d2056c0150c36)) (q (w 0x1220a1cbc11452 0x3ac49840ad815a 0x225409184311112 0x66e0c5881681d7) (w 0x1aec34c841f0235 0x29bc50287570776 0x15741e689eb002a 0x131c04b8228833f))))) (q (q (q (q (w 0x186c2ae819f13ce 0x152c4448be10fee 0x2f843fb806b110e 0x13c423e8430812f) (w 0x66c08d419f8ca2 0x1d5c41a86bb00ae 0xf3400a8a6f07fe 0x6141dd89188337)) (q (w 0x16fc41a80ff09aa 0x279c177805703ee 0x1574514819f0336 0x2f843fb83cd002a) (w 0x1ac07580971112 0x27ac30d8be10fee 0x2b4443854b079a 0x45204bc0d30092))) (q (q (w 0x38426388150316 0xdd41318670815b 0x674611820f0996 0x71c3ea86930e0e) (w 0x4cc0c585fd0566 0xc0c40a8c1d05aa 0xf3405680a700ae 0x249c38a886910e6)) (q (w 0x20cc34d83e90e9a 0x162c19b887d0326 0x24fc00a87570d76 0x15741d280e1090a) (w 0x186c5f087f510e2 0x34c43740ad90ca 0x25e0248097015a 0x1d6c07f84d50705)))) (q (q (q (w 0x7dc2df890f108e 0xbbc0a980570f72 0x131c05384c70606 0x7dc29e40578c42) (w 0x13f43ed823b0896 0x178c30586430c8a 0x196c32b85a70bd2 0x2b631084c712e2)) (q (w 0x19c424483bd0b71 0x308c107863d0996 0x273c3f482831726 0x1b7c12f81e700d2) (w 0x17400286930f22 0x1b8c397875b0f86 0x54c3dc825d121e 0x23ec2e9830305de))) (q (q (w 0xe940e0854b1182 0x68c26380d901ce 0x38440580e51056 0x15c056801500be) (w 0x68c1d2854b079a 0x38440580e51056 0x23c2002c8f100be 0x6e429080578aaa)) (q (w 0x120c3ab869b05aa 0x131c41580e5061a 0x2a444a9860b096a 0x14472859f002a) (w 0x2b65ca87bc80d3 0x2f54305805716f1 0x23942cf84c70662 0x224443c8069000a)))))) (q (q (q (q (q (w 0x2fda02bc049012e 0x3ae47880d38aaa 0x167c32789e30372 0x4ce034800511ca) (w 0x1914199825101d5 0x541b3813317aa 0x1a400288e50b3e 0x15c448882b01ca)) (q (w 0x16024809710f2 0x12646d83dd101d 0x5c63e83dd0ed1 0x23ba02bc0130032) (w 0x250c2ca85170a8a 0x7041b585ff11ea 0x1a624187530efe 0x23a45e985c905dd))) (q (q (w 0xc0c19882d50382 0x1d5c1818314812f 0x1a60e0848300d2 0x10da075c5c917a5) (w 0x20bc2a289430b2a 0xb54181830d1052 0x4ce3ab869b0382 0x24c4470833101d5)) (q (w 0x131c30c8a5f11b6 0x1a720cdc8f502a7 0xb545dd86fd0996 0x24c445b83030806) (w 0x54c263819b0c82 0x32d4400419b8382 0x29a45dd81a30996 0x16b445b883d0806)))) (q (q (q (w 0x233447484930c82 0x131c00a81530336 0x1b7c39e845c82a7 0x120c20c80650b6a) (w 0x27ec10485db03ce 0x64c21b823f10a2 0x1a342ca86e30f2a 0x1a0c2a282870cb6)) (q (w 0x2d20cdc1c1002a 0x1e643aa8483037a 0xc0c16a87030e0a 0x1a0c2a282870336) (w 0x1ffa05ac1c1002a 0x233405a819b97c2 0x297c46888ad11aa 0x54c26381470c32))) (q (q (w 0x23ac45a80b4833f 0x2c321814a816b 0x200c0d183ad14d2 0x233c0a480b50343) (w 0x1974263814711de 0x136c59140b582a6 0x654210809914d2 0x6d65f088008133)) (q (w 0x124c04c883d0232 0x54c0cf80b5119a 0x101a04cc015000a 0x17fc24485dd044a) (w 0x132c2d9883b0082 0x294c4fd82090a2e 0x1dfc3cc8443143a 0x1c143b6891d0d12))))) (q (q (q (q (w 0x8d42ca86fd0e06 0x195c32982d50756 0x19041868051090a 0xa1c2a281c10266) (w 0x235446688db103e 0xd9c30c8a5f115a 0x173450e40b5802a 0x22dc11a83390806)) (q (w 0x62c32089310e02 0x327c41188f5061a 0x23bc14381c106ce 0x2d400a8069096a) (w 0x4ce5f0880e80d3 0x237405a8069084d 0x136c02b4069816a 0x2c27d850108de))) (q (q (w 0x634497883b0fba 0x1440bf818b0306 0x1a0c0e0830d1306 0x297c46a88cd103e) (w 0xc3441140518c32 0x120c3ab869b05aa 0x11cc3f040578382 0x260c0bf818d0a02)) (q (w 0x208c4678149061a 0x23bc3418057096a 0x1a402888dd002a 0x14600a80050132) (w 0x15e3298aa5116d 0x1243ff86410346 0x1a6263861914be 0x19040d18a69116d)))) (q (q (q (w 0x131c46788f51006 0x384497800500d2 0x297c0cd406980a2 0x233a04cc0e10c32) (w 0x197404c84c70342 0x384497800500d2 0xf74411406980a2 0x39403488a3103e)) (q (w 0x2b9c438405180a2 0x982028c05110da 0x120c1b5893f0326 0x2da2034c4cd09a2) (w 0x6f411b87950efa 0x5426884cd00d2 0x1b8c3ad804680d3 0x1bac4d780468133))) (q (q (w 0x15b2023c7cb0f8a 0x318c4f140b58b6e 0x4ae09585a90852 0x11820a4c645054d) (w 0x295422141538c36 0x12d432985ab188e 0x6143588a13123a 0x236c38586410b16)) (q (w 0x50a0c6c01502a6 0x155c46741438ade 0x50c46d8bc1033f 0x50e028818d125e) (w 0x19642d581bb0191 0x16a426486528193 0x12602488f4831b 0x2c27d84d907c5))))))) (q (q (q (q (q (q (w 0x207c63b81a3031a 0x185c317856f1282 0x142c49780490c82 0x50c07280e100a2) (w 0x194c3058b788093 0x16602c840c8287 0x1ef20c6c2b30ac9 0x64c1bb8b950682)) (q (w 0x1d5c49f87150d36 0x68650c818b0bea 0x13f423389890819 0x190c2d483e309be) (w 0x31dc0ca82290cb6 0x54181830d103e 0x141c46741bf821e 0x16641d0801d03be))) (q (q (w 0x2b43828755090a 0x5c438783770682 0xa1c45688d10a16 0x6340cf80150d06) (w 0x46441d8059037e 0x5428588d1115a 0x14fc29988ce80b3 0xf8c4288449088a)) (q (w 0x114c2ca85a90f32 0x196c3a9860b0c86 0x17d40ca822909fa 0xc0c186881f18ee) (w 0x68434188ad11a2 0x16426584d1099a 0x20ec14386830c36 0x54c46888ad11aa)))) (q (q (q (w 0x254202cc0150232 0x5c6497819b0ade 0x14028804900b2 0x1240a9886c8093) (w 0x3840b8404980a2 0x213a024c0510092 0x14662f85db0836 0x222202cc93f0be9)) (q (w 0x126024888515ce 0x20242bf8cb51089 0x17c4718635092e 0x18d402b4153802a) (w 0x20a424b84c70346 0x1db202bc0e510be 0x110c01285c7029e 0x15c0a984cb1366))) (q (q (w 0x15e30c890b0c82 0x2cfc11d85cb0361 0x190c32285a90b56 0x131c17786570cb6) (w 0xeec39885dc829f 0x2de451e85b30b2a 0x155c11781f70362 0x26dc4a241538a0e)) (q (w 0x46c5c286b30372 0x1ac14385510316 0x2ee0d280ba82e3 0x114c22c804b0fda) (w 0x54c51e85cb04ea 0x53c0fb81b10d2a 0x203c0358171105e 0x18d42ab8507092e))))) (q (q (q (q (w 0x15441e6805f11d2 0x1fb20a7c015050e 0x1ee4237872f0802 0x2bac3218303167e) (w 0xeb428084a111d2 0x131c0d1800b0c6a 0x394407882f092e 0xf340a780d101c2)) (q (w 0x3aa0a7c0570aa2 0x16c20c6c8e1045e 0x284c520891901aa 0x60c035858b0d62) (w 0x545f0827d1002 0x208402f88df1162 0x238206ac05f031a 0x155c283852f0b92))) (q (q (w 0x3c44f98b848337 0x20443f7806b030a 0x31f20cfc2870aa2 0x8f426c84e9040e) (w 0x125c2bf819f02e2 0x141c29785c70336 0x186406a86350aae 0x6da06ac641002a)) (q (w 0x8a41988be101d6 0x68616480eb8c82 0x3520d2c4971145 0x3560a780570342) (w 0x80a0dbcb430ed9 0x3ac3b684bd0986 0x19040db805f01ca 0x15fc0b8819e81d7)))) (q (q (q (w 0x186400a8497047a 0x155c0cd85070c6a 0x3ac31a819b034a 0x26cc22185c70b92) (w 0x15c0a780d50996 0x52432d40578c32 0x23d206ac2ef0cae 0x32d441f40eb80ae)) (q (w 0x5447083631006 0x110c13988e08293 0x2f840a484cb1366 0x32d414541498c2e) (w 0x53e5f080151006 0x62c08d86b506e9 0x208c401830d00d6 0x32241788332833f))) (q (q (w 0x67a0d2c6411262 0x132c221833917c2 0x5244778287029e 0x3844014149802a) (w 0x3ac0a4814f97c2 0x9431b405780ae 0xb4c2658a130886 0x2054320818b066e)) (q (w 0x21c416b8015031a 0xb5a012c05710fa 0x15c01280eb81c2 0x1e645ca8050804b) (w 0xa1c3ab87530d36 0x1344266805880a3 0x1ac08b840d0d66 0x17c46f88b11002)))))) (q (q (q (q (q (w 0x42c1b64057828e 0x5262ab81b10b96 0x3c0cfc3b703bd 0x28f42e585a9078e) (w 0x8bc0fb81b10286 0x6de2ab850701aa 0x131c01283cd00ae 0x62c2c0405797c2)) (q (w 0x1a0c0da81bf80d6 0x2084471830d050e 0x2c6c09b8482836b 0x62c08d86b3127e) (w 0x20a4404830d00d6 0x173a09bc8f7117a 0x28242268b770056 0x6e451e85350f9e))) (q (q (w 0x82440881e5031e 0x4640b88a310236 0x155c30c865d00d6 0x5414385510a0e) (w 0x148c1d0805c8057 0xb541a081b9015a 0xc43f7830d06ee 0x1ccc3cc8b210056)) (q (w 0x1c5435d86eb0d36 0x13c424187570ea6 0x155c25a84c309e6 0x154402f81b50a0e) (w 0x125c09b8683050e 0x333c51e402b802a 0x28143ab83bb0dd6 0x1760358551090a)))) (q (q (q (w 0x134426680590dc5 0x148c0dc84330412 0x206c412805d0742 0x141c2ab806b02e2) (w 0x16600a82870aa2 0x14d429981f9078d 0x440cf405d8b9e 0x1d3c02e840b08f6)) (q (w 0x16ac2d482350666 0x17628386530cae 0x2b62d583f91411 0x8ec2d483d70361) (w 0x190c32280ad0286 0x4dc015805900ba 0x18d42ab8507092e 0xd9c30c8057036a))) (q (q (w 0x17c012865d079a 0x1442fa402b802a 0xdda02bc4d1099a 0x1d5c02887150cce) (w 0x17d2028c683050e 0xe4c5024059941a 0x13442668059072a 0x23ac0a3806b082a)) (q (w 0x2f8447788030aa2 0x200c18681be80b3 0x4dc14386831046 0xac02c8be1002a) (w 0xc0c1c8402b804a 0x79a02cc77d0f72 0x1a4c1e986df17da 0x2644fd82090912))))) (q (q (q (q (w 0x164371875b0f2a 0x3640738beb13ca 0xa1c2a880e10062 0xe940e080150d06) (w 0xddc33385de8063 0xc0c3dc870f0f2a 0x65427e84a108a6 0xc426584d502ee)) (q (w 0x154406888b3074a 0x5442f8683050e 0x131c0db88a3098e 0xac01283cd1146) (w 0xae015814f17c2 0x30c24684a70261 0xa0437786c10d26 0x196c0a885951322))) (q (q (w 0x1a6c48e87990326 0x1d4c49f8303060a 0x121402d87570e9a 0x4643418543074a) (w 0x52406a4031802a 0x51c263803110de 0x21a4439865d079a 0x21dc3fa81191066)) (q (w 0xc600a80250056 0x8ea02cc3a500b5 0x17405686450292 0x16e28385570c32) (w 0x62c02c886f0a6e 0x20cc0188815061a 0xf341b387f50232 0x1a0c43488730cba)))) (q (q (q (w 0x54012802b10ee 0x3ac015887117c2 0x298c5b440258056 0xf4c62f402b8b2e) (w 0x26bc3cc82090912 0x1f2c3e287c70dd6 0x154401582371866 0x245c428402b850e)) (q (w 0x15442cb845716d2 0x10f42da87928063 0x142c537405988aa 0x542c5843e80bb) (w 0x2644cb87f68133 0x225402e87570d76 0x28f433983c680bb 0x1db40f285a90886))) (q (q (w 0x62c2188a2f124a 0x14bc3fb85c70b92 0x155c2838817092e 0x174443819b0c6a) (w 0x223c14383cd1112 0x22543208865002a 0x1760028049004a 0x225402e81a11111)) (q (w 0x1760248005004a 0x2661d2806b01e1 0x264056cbe10fed 0x3ae26380d48187) (w 0x12d45c289f3162d 0xd9c40b805b0316 0x155c432888f050e 0x524075405b8a0e)))))))) (q (q (q (q (q (q (q (w 0x1ac08c883500b6 0x221c31a84970fee 0x15441e680150186 0x94432865d111e) (w 0x1e740de848c80b7 0x27043968735123a 0x1ac1438551109a 0x24c0b140c381ba)) (q (w 0x116427e87d7005a 0x222c0ca80c308a6 0x5444786831102 0x24e4f384c701a2) (w 0x20d426a8923191d 0x2b400a806b0126 0x1f5c02580ba8127 0x116451e85cb04ea))) (q (q (w 0x7dc0d8869508a6 0x228c03580eb02a6 0x155c31a84970fee 0xf3402d8093110e) (w 0x5444782870aa2 0x174444802510ca 0x960028049004a 0x354024c5c90361)) (q (w 0xcfc40e822c8097 0x1acc4b7809680b7 0x142c00a858b02b6 0x27460980ec80bb) (w 0x202c49781a309f6 0x211c46b84c700ba 0xfba02ec90f0afe 0x1f6c23483f70a52)))) (q (q (q (w 0x2c742178a1d09b2 0x60c0aa40938c3a 0x14c49783a10126 0x1d54104858b090a) (w 0x1c0c38286890d72 0x174415830d05aa 0x5414381c10a8a 0x243c2bf884711ae)) (q (w 0x2c7402581a480bb 0x309c3ed84d9097a 0x239428385590256 0x21e41b3861d00ba) (w 0x235c00a8005120e 0x94448890f0c82 0x1fa42638a7e8097 0x60c0c3892f1056))) (q (q (w 0x17646b817f030a 0x12e012804b11e1 0x824185804100b5 0x1bac1bf837d13f6) (w 0x15140e082870e2a 0x2c04e80ec8083 0x24bc0d184c709f6 0x384072880b1056)) (q (w 0x94448890f0096 0x51c03481808097 0x70400a8683050e 0x62c4c1405b8a8a) (w 0x202c02d882b061a 0x1a0c43c88fb1182 0x224400289070096 0x9a02dc025002a))))) (q (q (q (q (w 0x9402d8069821e 0x1224594843a80b7 0x1e7c3e5870f0b6e 0x1041be8ab50ec6) (w 0x13542a28683050e 0x106182830b0686 0x1fa442980ef140d 0x23ec1818041030e)) (q (w 0x1060d188471182 0x10204bc3e105a9 0x25c186882b098e 0x211c08c83431016) (w 0x1a0c14381c100b6 0x21e400a804b120e 0x10601280051122 0x195c0d8860f0eb9))) (q (q (w 0x16e31084c701d6 0x5ac0b3813501f5 0x2b650481db04a6 0x104472855900b5) (w 0xc34415830311ae 0x16e0128891002a 0xaa2056c3310159 0x2b400f80790d2a)) (q (w 0x20ac3f484c708e6 0x28640bf818b031e 0x1a0c14383671016 0x21e400a804b120e) (w 0x23942ac8507000a 0x16c01288d70082 0x2e8202dc02500d2 0x24bc04e86570016)))) (q (q (q (w 0x2e40581a3098e 0x6e40198095012d 0x214c1d980ef0a46 0x141c44884c70346) (w 0x5644ec40338ab2 0x20ac186818306ee 0x4641a1880b0066 0x239402d884709aa)) (q (w 0x1a0c46b82870082 0x21e400a804b120e 0xce01280051122 0x10600a868300ad) (w 0xce012803311e1 0x20ac07083030015 0x94448803301ca 0xddc34e870c8017))) (q (q (w 0x211c02bc4d50686 0x21e4143800b020a 0x14483804b0d06 0xcc070880b002a) (w 0x20aa005c0251122 0x2244181830d086a 0xce012890f002a 0x1db433b842f01d9)) (q (w 0x24c432982350b52 0x171c303404b8c82 0xabc3ed861509ba 0x12c03084bd0986) (w 0xd9c30e8507031a 0x224443c805f11ca 0x243c320800b002a 0x16e01288f1004a)))))) (q (q (q (q (q (w 0x21e400584151015 0x1a60828061804a 0x1e606784b108f5 0x1d4c22b879910a1) (w 0x2562a885f512ae 0x1f1429e89af0705 0x18ec3ed8a2b0b96 0x9740fb8095093a)) (q (w 0x154402c88c111f6 0x188400a8683050e 0x59408380e8812b 0x25411d874f00f2) (w 0x2f1c2ca85ab0b52 0x20ac0d18507098e 0x25431c89b0812b 0x1a442381191016))) (q (q (w 0xc34181868311ca 0x17c02d83050616 0x241c43c80150016 0x1a60128891000a) (w 0xdf455481c30321 0x1ccc36683a308ae 0x1d4c3778c610e2a 0x17d42db86670eae)) (q (w 0x16426a84cd0082 0xc14185830d0d06 0x54143855100be 0x241c005805b00d2) (w 0x23044488879000a 0x94478802511f6 0x25bc50582ce8083 0xddc386870f124e)))) (q (q (q (w 0x1a41a183fc80d3 0x241c341828700c2 0x21e400a805b0082 0x18601280051122) (w 0x18426680510be9 0x16402f88c111f6 0x241c34182870aa2 0x54005805b0082)) (q (w 0x14012889110f2 0x1d3c03c830080a3 0x1804030405f857a 0xa1c02881bf1016) (w 0x16c02089070d06 0x1443c80150016 0x11c3494041804a 0x16dc31d86ef1456))) (q (q (w 0x2794018802b046e 0x41442384d517d6 0x39c46088fb11ca 0x154402c82cb01b2) (w 0x1a0c070880b050e 0x39400a8879120e 0xdbc48e817a8057 0x255c34983a3077e)) (q (w 0x51412e849d0dde 0x18542d582bf0476 0xc1418583030cb2 0xc603c82fd002a) (w 0x28ac3e1804700e5 0x41442380310c72 0x1884015850b0a0e 0x36407388c111f6))))) (q (q (q (q (w 0x154402c82cb058e 0x202c0d18165050e 0x1a0c263830301c2 0x34400a8879120e) (w 0xcc47880e51056 0x224402080050016 0x634415400b804a 0x243c448804101ca)) (q (w 0xae01288f1004a 0xc6341828700ad 0x211c07081051015 0x5443c89070062) (w 0x10401580050016 0x3252002c0251122 0x157c033400b856e 0xc63108b968057))) (q (q (w 0x1e82019c55f0105 0xe5436940478c3e 0x15e0d3870880a3 0x100201dc07f0075) (w 0x125412240598aa2 0x1861c9871a80b7 0x127a011c3670045 0x15840ba40678c42)) (q (w 0x1ce24a832480d3 0x57a028c04300a1 0xbbc064408381ba 0x19e2b38066812b) (w 0x8bc566810b06c9 0x8c43618bab0eea 0x25e19789cd13a6 0x26143ba804f17f9)))) (q (q (q (w 0x274c4e680970aae 0x1b0c57388da812f 0x18d44c28110813b 0x2e1204ec09d0aae) (w 0x4cc056c18b00d6 0x1b0c485882f050e 0x2ee4fa89ed0372 0xdd2061c6c31215)) (q (w 0x1d5c42587150306 0xba424287810672 0x20bc5aa8aeb09ae 0xa1c3618303056e) (w 0x28ec30c80bb0186 0x300c1e68367012e 0x26142ab86c2812f 0x5404e809710fa))) (q (q (w 0x2cc6234097804a 0x1eb40fd86c30a0a 0x9447a82b70c36 0xeec1f64097812e) (w 0x131c51a409d8742 0x135c52182db163e 0x2b942b1883b0f02 0x464601810f056e)) (q (w 0x9404b8447002a 0x1c4446740b38c36 0xcbc2638b1e8177 0x2ee30d80ba8187) (w 0x131c4f6851d0cb5 0x2cc05d40c9865e 0x2ee1d280f08167 0x33e0358ae50826))))))) (q (q (q (q (q (q (w 0x238c414812d1489 0x2b426b8b4481ab 0xadc41e88210f02 0x30c06a82870132) (w 0x5408c806b0aae 0x2b60678ae50a7e 0xd141098303037d 0xa1c341850b021e)) (q (w 0x2b42be80c911de 0x33c00a83cd15ca 0x32651d8426815b 0x2b8c55e84f10535) (w 0x135c4f68b1f0372 0x33e15b8781033a 0x1f340678bdf0fe1 0x1d4c375873300b2))) (q (q (w 0x1fbc1d28a450eae 0xd9c2ab80c31002 0x324404828712b6 0x2f840568ae50a7e) (w 0x1660568427002a 0xce433585d506f9 0x6e402685fb0a36 0xf438a89270efe)) (q (w 0x62c4f68a4307b2 0x135c3ab874d0ea6 0x1e041d28a45102a 0x155c419886f0186) (w 0xb5c51381190a7e 0x5451d88770d06 0x21c402c82b70c36 0x9404b80b300b2)))) (q (q (q (w 0x432026c27f007b 0x274c4e6835d0772 0x25e2028bd080b3 0x40c2c28589044d) (w 0x5457280090a7e 0x2cfa004c03d009a 0x36c472403d897a 0x7c0c58ac3049e)) (q (w 0x46442380e31056 0x202c47d8015121e 0x11c44d2806f0012 0x23ec00a80c70a7e) (w 0x24478404d8012 0x244488041009a 0xea431d84ba809b 0x24fc3e484850cda))) (q (q (w 0x24cc1b4875b0ec2 0x23043418ac3091a 0x243c026890711f6 0x202c00a830d0616) (w 0x4ba026c0091122 0x123c038806f8566 0x24fc00e891d0326 0x13442fa801f0e9a)) (q (w 0x2304186804d099a 0x1041e688fb03fa 0x544878119108e 0x136004880b1122) (w 0x1a6c0c9806f059d 0xb52037c757127e 0x12e4288844112de 0x1bc24184850bea))))) (q (q (q (q (w 0x134400f848f003a 0x134047848d099a 0xf3447d80c71182 0x243c08c88470082) (w 0x244058891002a 0x2394127801e803b 0x243c08c8847003a 0x2440580150082)) (q (w 0x211c02e8256803b 0x74320861d0afe 0x2440583cd002a 0x13626d8128803b) (w 0x76004801d11e1 0x20ac06d818b1585 0x31c2a1890701c6 0x243c47d880b002a))) (q (q (w 0x15202ec0090afe 0x239463c8cc7089a 0x224402e88f10012 0x2400e88d70082) (w 0x124470804a80ab 0x12d452288e511e2 0x1acc509861f127e 0x4642c58185121e)) (q (w 0x14fc1b38055108e 0x23ec00a8041018e 0x24405801d11ae 0xfea025c105003b) (w 0x20aa02ac50f0bb2 0x1c54365837b00f6 0xbfc3b1817f0346 0x214c01a8933091a)))) (q (q (q (w 0x23c40f88c6f007e 0x21c02a89070d06 0x14fc00e809f11ae 0x135447d8041018e) (w 0x12c423890f0686 0x8e202ec0150012 0x1be6638c79089a 0x7426a805511e2)) (q (w 0x243c02e88e50082 0x12e004804b108e 0x31e405e85cb0701 0x161c4788071998e) (w 0x10402e88e50096 0x3242025c009003a 0x1b944298caf06b6 0x17629f88f103e2))) (q (q (w 0x311c0f180390125 0x7c4637821d0496 0x1ee29f850b11e2 0x125403d84a511c9) (w 0x171c11c407b810e 0x23c44728cc718f2 0x241c03d88d70a86 0x31c025805d80ba)) (q (w 0x2447d8041003a 0xb4432c401d802a 0x202a020c4b50742 0x23c2025c0091586) (w 0x47c415407b8abe 0x202c0c2818b108e 0x55c046814c8127 0x1ae43538713016e)))))) (q (q (q (q (q (w 0x194142811b0d6e 0x6743a387e908b6 0x12e427e86f70df6 0x21e446088fb096a) (w 0x11c41e685d31426 0x133426884cb1016 0x1354423811f1056 0x243c00a80930096)) (q (w 0x7a032c009003a 0x135c0f4828f195e 0x15e40858a59011b 0x12c26a884700ca) (w 0x2448780150126 0x274242404b803a 0x1c3c48e893f0912 0x1fa414283750e1a))) (q (q (w 0x253c58f81a90606 0x7400a8933096a 0x2443c849508e2 0xd0c0c1807b00aa) (w 0x9c415884709aa 0x142c025810f11fa 0x74004890f002a 0x182c0d9404b879a)) (q (w 0x135c5d38a910476 0x167c2b585ef04da 0x11c402588e5071a 0x21e2025c01d0012) (w 0x2344ff406596fa 0x27c26a8847003e 0x5447d80c70a7e 0x7415b8009121e)))) (q (q (q (w 0x202c049806480f7 0x234300848c811b 0x1d3435d891d00f6 0x7400a8a450eae) (w 0x2402588d7121e 0x34c0ee801e8097 0x5408c884711e2 0x23942cf890f003a)) (q (w 0x1ee004880b0096 0x1ec005c00b10a5 0x2400e804b11ca 0x92407a83c08097) (w 0x23ec561818b1056 0x12c4838683003a 0x5408c88470a16 0x1ee004880b121e))) (q (q (w 0x1c4c37d820f06f9 0x286435c84b9061e 0x1a0c05281151426 0x3d400f408d850e) (w 0x2340c5882b0492 0x211c03d84d1099a 0x230447d88790232 0x241c487801d002a)) (q (w 0x142c004880b0096 0xc1c18780b480f7 0x1c543e4837b0cde 0x1d8c3b084b9096e) (w 0x236341848d1266 0x7c26b81d31531 0x1354423878100ce 0x164415818b011a))))) (q (q (q (q (w 0x7c401f8c110672 0x1ec063853f11e2 0x243c00a88c111f6 0x12c483801d056e) (w 0xfe28580091016 0x150c003809910f1 0xb0c47d803f11ae 0x202c0258907003a)) (q (w 0x13b400f40078012 0x211c47885070ab2 0x243c00e80150232 0x2400388e51016) (w 0x317c22b8c60803f 0xcf41a086670486 0x1e64389837d06fe 0x154435b86b9170a))) (q (q (w 0x21e4032828700d6 0xfe34188c111f6 0x211c01f83d5017d 0x243c00a8ac309aa) (w 0x12c483801d056e 0x235c00388e51016 0x21e201fc009003e 0x20ac19780bf082a)) (q (w 0x239400a803f0316 0x7c46b801d000e 0x5f202cc0091016 0x4e43b580950152) (w 0x119c23787db0c86 0x131c02c84cb09f2 0x63c423882b0fd2 0xfc0bf81850316)))) (q (q (q (w 0x1c472801f0936 0x2400e80151016 0x21e4143808c800f 0x243c1a188c111f6) (w 0x241c00a82fb0306 0x211c47e882b0096 0x2400e8007020a 0x243c082884709aa)) (q (w 0x135a003c0070012 0x11b450b85ef0b7e 0x34c28f81dd076e 0x7e2cf85550a0e) (w 0x202a01fc57f000d 0x12e00a8009196a 0xb644a182310395 0xadc28587ad0a0a))) (q (q (w 0x12a02cc007003a 0x2402c88e50016 0x2efc4a1404b803a 0x19dc1af8c4709ae) (w 0xfc423804b0996 0x1c320801d0c3e 0x135c0ff403f8012 0x7c4174835f188e)) (q (w 0xfc15b861f11e2 0x1e004801d000e 0xeec1ba89470921 0xe43f483ef050a) (w 0x298416e83030352 0x21e403e80f313fe 0x2a2c3374009856e 0x102c3228bd8803b))))))))) (q (q (q (q (q (q (q (q (w 0xf2c17182e70476 0x2ac10d811d0a12 0x269401c8011001e 0x28b423883fb00e6) (w 0xfc201fc0870af2 0xc6c118404b80a6 0x14f45e7804680b3 0x1240fb85c90ab2)) (q (w 0x187c283805f0476 0x251c1be4047988e 0x23741d2841680cb 0x28fc3c088cf084e) (w 0x28040f0853f0476 0x26fc572871100b2 0x1c068861b056e 0x9540b44067804a))) (q (q (w 0x285432d8b6f0c8a 0x1ee263899b065e 0x1f640180dd1045 0xd12033cbe100cd) (w 0x2b942ab842701ba 0x1c28580d112fe 0x2252012c067004a 0x3944114067853e)) (q (w 0x394410408d9112 0x34403d4093910e 0x1203dc005000e 0x41412d40958d86) (w 0x266012800700f6 0x26404ecbdf108d 0x96c41588e5125a 0x243c00a800700f6)))) (q (q (q (w 0x78204cc025012a 0xadc16e8a010012 0x211c26a81830686 0x34446b802708e2) (w 0x20ac06e825b000a 0x243c00a800700f6 0x2604c8025012a 0x130c10a804d14e1)) (q (w 0x13ec236804c804f 0x2740cc80270a02 0x20ac47280990012 0x54003807b04b6) (w 0x260128095121e 0x60c1a180650919 0x20ac082884709aa 0x1a0c003807b04b6))) (q (q (w 0x9443c8287121e 0x2540048907002a 0x2aec0e44009804a 0x18e448781dd0d06) (w 0x259c483843516de 0x54448891f065e 0x202c12d80e1098e 0x24012800701a2)) (q (w 0x9c0058008804f 0xa5a002c005004a 0x26003800501c2 0x2440283570205) (w 0xeb2004c005002a 0x180c072810319ae 0x265c14b853f0ae2 0xdcc24b8c410c66))))) (q (q (q (q (w 0x140048007002a 0x20244bf89fc8013 0x266c03e400b81a2 0x1c62086310c06) (w 0x26002800906c2 0x2429f88eb0205 0x26002801506c2 0x13f2012c4d70399)) (q (w 0x214c0368caf0bda 0x131c0d1878903e2 0x68c17f853f11e2 0x39441588fb001a) (w 0x38440580d1000a 0x1c2013c009000e 0x23c42a188e500ba 0xbfc01388d7120e))) (q (q (w 0x202c072882b0346 0x1447d800d01c2 0x24448800701a2 0x1c068897e801b) (w 0x34400682b5001a 0x160048005000e 0x21c2003c7bb10d9 0x104241400990c2)) (q (w 0x24fc000853f1326 0x3600286290f52 0x190402484d7008d 0x48428381b30d16) (w 0x3fa013c53f0c56 0x14fc0fb85bf0556 0x153c41940418002 0x2fd4316404d908a)))) (q (q (q (w 0x154c437405d95ba 0x164c41e40658a8e 0x20842418141096a 0x194003859b0126) (w 0x1a0431487a9127e 0x1400a80010d3e 0xc34045899280db 0x154c048407181ca)) (q (w 0x429f818910fa 0x1ee2cf8507000a 0x180c3218033167d 0x135c2e185ee8123) (w 0x167c3208a9108e2 0x147c0bc879a8127 0xbbc02385ab1412 0x11e02486410a0e))) (q (q (w 0x2ee426c84bd1301 0x12f40d28b1c8093 0x1242a786c509b2 0x541b38c27008e) (w 0x14fc02e850701be 0x409086210c56 0x27cc16a4047800a 0x14fc072830d1326)) (q (w 0x18a43d9869b0002 0x2c8c2a486c480bb 0x1874650812309b2 0x14fc32085bb1856) (w 0x403280070012 0x24ec4004095800a 0x152445988df0133 0x1ea449f87b30d76)))))) (q (q (q (q (q (w 0x231c31487a7123a 0x25423b86810d3e 0x27600280150002 0x264c1d0888d18d1) (w 0x2743fa809f81c2 0x18a43d986bb0a7e 0x1a0434f8065000e 0x54000809508ee)) (q (w 0x1c440a409d800a 0x2742cd806d0a92 0x1a6c03280070d3e 0x5434086290f66) (w 0x14000809508ee 0x169c51c85f880db 0x1b402c80410476 0x5434080090a7e))) (q (q (w 0x1c04a847708e2 0x1e002800100ca 0x14fc0c48ad300f5 0x141c2cf80050002) (w 0x180c0424009800e 0x135c25a80b117aa 0x147c1d0865508fe 0x52a02cc59f0a0e)) (q (w 0x17bc25e84c30b82 0x25ac47a8471189a 0x18a032c59f0a7e 0x2442f78653097a) (w 0x7c1d784710126 0x19428380090a3e 0x167c00280010a7e 0x31c40694009800e)))) (q (q (q (w 0xce40fd401f8a0e 0x9b41bb86050c26 0xe342f782790312 0x14fc00f896b08e2) (w 0x18a43d987150b3e 0xe3200fc3030d02 0x135c4b584711896 0x24fc32a801f00b2)) (q (w 0x2434086290f52 0x5429f80070b3e 0x11c003c0050002 0x7dc15585388013) (w 0x141c000853f0c42 0x17433480eb003f 0x4842838009137a 0x400a862b0d42))) (q (q (w 0x1222004c005000e 0x761a184d5003a 0x140008007004d 0xd6402f40278012) (w 0x135c11d804d0c8a 0x6cc310801f003a 0x18ac09085070012 0x2474000853f000e)) (q (w 0x1a0431487a7124e 0x1e0028015004e 0x429f82ab1105 0x3842cd880e8013) (w 0x29a00ec89500ce 0xb5431080278606 0x264c2418511096a 0x23a457a8895003a))))) (q (q (q (q (w 0x1ecc34d80010a7e 0x1431487a9127e 0xfec407404791f2 0x744c9858b0742) (w 0x540008af51096 0x18a43d986bb000e 0x7c4635404d800a 0x30ac26584890776)) (q (w 0x2474023804d0c82 0x429f86290f4e 0x452023c007000a 0x1d8c04786bb06e2) (w 0x12f409e84b2809b 0x8ec30883b1167e 0xeec3e98539100e 0x134246848f0996))) (q (q (w 0x42c1e8877500fe 0x4140d6802b0212 0x269400a862103e2 0x429f800708e2) (w 0x203a026c16d000a 0xfa02ac055196a 0x22c242403f892a 0x2944b7893f061a)) (q (w 0x1662c581850d66 0x13dc1e183b10079 0x125428783fb00e6 0x134c2678059101e) (w 0x13442580550996 0x2bd444a8471003a 0x447489031192 0x1400a8007008e)))) (q (q (q (w 0x2b6200ec0070136 0x11c44d28c4714aa 0x429f8547119e 0x237430f8007000a) (w 0x234047403d91ea 0x169432d830305de 0x170c26c814b0986 0x26946238bd315b2)) (q (w 0x14fc2a388cf08e2 0xf446e861f0246 0x7444488f5000e 0x27a00ec0050002) (w 0x1ecc35d80010a7e 0xfaa01ec6810c52 0x1fc0b988071146 0x31a41cf80410776))) (q (q (w 0x41400481090216 0x188434080010a7e 0x11e0028015000e 0x144425a802705a9) (w 0x429f89930906 0x24fc3d9869b0c42 0x9e00286290f52 0x9c07081050ffd)) (q (w 0x151c00a8681008e 0x12ca013c0050002 0x8ec016801305ea 0x29c32980410b4a) (w 0x42408586110f1e 0x26942188009035a 0x9c58084710056 0x429f862103e2))))))) (q (q (q (q (q (q (w 0x5400e8681000e 0x22cc04c4009800a 0x1aec46f88b1020a 0x24743d4893f0f66) (w 0x1a0400486290f4e 0x260028015003a 0x131c013c3bb00d1 0x50426a87ef0912)) (q (w 0x1e9c48e80070fe2 0x1400a86810c52 0x1400a803d007e 0xae310865d000e) (w 0x31dc40f80270911 0xac57b814109aa 0x1c31487a7123a 0x42a380150d02))) (q (q (w 0x20d2013c621000a 0x1400a8027150a 0x20f2013c009003a 0x1a0400480271916) (w 0x260028015003a 0x233c01e81051005 0x222400a801d0a8e 0x237400280010012)) (q (w 0xfc40140278012 0x42a388cf007a 0x1400a865d000e 0x24444802711ba) (w 0x131c3c44009803a 0x11c423e401d8b3e 0x12f426183b70f36 0x147c0eb801d02ba)))) (q (q (q (w 0x429f850701a6 0x1c002801506ce 0x1e2a00ec0090b3e 0xc0c1d082d50372) (w 0x167c003800d090a 0x1ea449f87b30d36 0x52a006c0050c52 0x187c25e84c30246)) (q (w 0x7400488f5189a 0x41c0808b7a804f 0x200c26380810146 0x1a0400680e1011a) (w 0x1c0028015004e 0x74444801d0012 0x113c256814a8013 0x2e3c3c681c517a6))) (q (q (w 0x284c0d78112801b 0x6ec0c7899b1586 0x844d287ed035a 0x304457a880f08e2) (w 0x188c04d862103e2 0x541b380010a7e 0x2415b8007000a 0x23d40068b26803b)) (q (w 0x72006c2b70a12 0x24006809b041a 0x3404d865f000e 0x18fa006c009000e) (w 0x24fc49387d310b6 0x31a43d487a70776 0x1400a86810c52 0xadc60883390c42))))) (q (q (q (q (w 0x76003800903e2 0xeec06887d30049 0x243108c69003a 0x540068681000e) (w 0x2cdc11d401d800a 0x21d410e402189ae 0x14fc01081e9051e 0x9624184b5167a)) (q (w 0x94068897f00f9 0x1ecc3d486bb127e 0x400e88030c52 0x3434080070012) (w 0x163200ec005002a 0x4143a480730a8e 0x743138101020e 0x14000800d0cba))) (q (q (w 0xe7a006c009000e 0x7bc00b80190026 0x12f4261860b1522 0x340ea8081052a) (w 0x18a2004c0070012 0x1aec3d4858b1086 0xcea006c757127e 0x2372005c00b0a82)) (q (w 0x133c02c401d95fe 0x23dc4228cb509a6 0x49a012c0010a82 0x238c13e8685030a) (w 0xe4c579857f004a 0x44be800d090a 0x9600280150012 0x12141c988df1275)))) (q (q (q (w 0x1e9c48e87b30d76 0x4ba013c6810c52 0x1234634804309a2 0xeac50182b3022e) (w 0x1a6c48e80270a22 0x18a43d987a70d76 0x2be41e680250d02 0x44be800d090a)) (q (w 0x9600280150012 0x2452013c6410dc1 0x45c1398bc300a6 0x1ecc1dd86bb01fe) (w 0x9c4de862918d2 0x9457882b71822 0x121424183a1096a 0x1c29f81f1001a))) (q (q (w 0x7400a897d15f2 0x9600280010012 0x2bc406e80d10015 0x24012897d01c2) (w 0x26f2005c0050002 0xeec1568c69163a 0xfcc1fb81a909de 0xd401c849505fe)) (q (w 0x188400a836703c6 0x14fc637821d0496 0x740f88af9010e 0x14000800b0012) (w 0xe6c0f54025800e 0x943138101020e 0x2457c83cd000e 0x2e00580050002)))))) (q (q (q (q (q (w 0x264c63483a10599 0x35a012c0010a7e 0x311c6088613057a 0x9cc05e402783e2) (w 0x7c01380bc8057 0x141c00d80010a7e 0x2400280010a7e 0x24ea00fc0070016)) (q (w 0x1aec463800b0a16 0x24fc3d3891d0f66 0x92013c6290f52 0x9a012c495010e) (w 0x200a013c00511d6 0x1c4678027004a 0x2400f888918fe 0xbfa012c0050002))) (q (q (w 0x233c04688030346 0x222401280d101c2 0x14000801f18fe 0x122012c009000e) (w 0x35c226874f012e 0x141c63c8cc70036 0x326c404401b8c82 0x250c241824d001a)) (q (w 0x1db42d581d1096a 0x1242178c4706be 0x187c32080150256 0x2c00d8c7f11aa) (w 0x14000853f000e 0x39425f40278012 0x223c00d8c7f004e 0x5401289bd0d0a)))) (q (q (q (w 0x7f400280010a7e 0x960058009000e 0x840f48c9905d1 0x75429384e70ca2) (w 0x8605f832d056e 0x3446780871005 0x87c01083a1090a 0x2c003853f002a)) (q (w 0x240008c7f004a 0x34455b400d800a 0x8400f800c8043 0x36003800b004a) (w 0x1c000853f0035 0x3434289bd0016 0x23bc0048005002a 0x54004800d0d0a))) (q (q (w 0x136c5474005800a 0xe7c1cd8882800f 0x2e0158cc68013 0x30aa004c1090011) (w 0x6ac02d400d89b2 0x6e1a38a1a802b 0x7e0e0854b1809 0x173a010c53f0001)) (q (w 0x9629c853304e2 0x732013c0050ee5 0x2442015c2db0dd2 0x141c435402d800a) (w 0x1a4415e893c806b 0x11a44dc403983e2 0xf61d984e307ee 0xfe32e816d14e9))))) (q (q (q (q (w 0x20b431480e5131d 0x1d4019877305c2 0x23cc28387f30c42 0x12d4000854911ce) (w 0xfc424819909f2 0x11c424a887b0996 0x14449403f9502 0x18841e28b5a8083)) (q (w 0x148412c89ec8087 0xe742ac850703b2 0x2d42023c50703b2 0x33430a82f7018a) (w 0x12615b85070c42 0x440fb80470475 0x96416f40478092 0x8ea026c1d90a42))) (q (q (w 0x14d4062804d0eba 0x141c3108049008e 0xdc5594047856e 0x1022024c1dd09da) (w 0x14ec29c802503f2 0xadc28386210092 0x11ec55c4025808e 0x168c20582df0476)) (q (w 0x13b429083c7006e 0x21aa029c00f03ba 0x15628381f9009e 0x1542cf83990a3d) (w 0xadc2838049004a 0xc6c11d4025808e 0xed402682df0b5e 0x14c2918521006e)))) (q (q (q (w 0x7e41cd81dd09da 0x188429a85330362 0xde02382b70a0e 0x311c03c84d70a25) (w 0x9459386410b92 0xdc15b85070366 0x11c02a8772804b 0xadc2838049004a)) (q (w 0x32ec56d88a4804b 0x840124037921a 0x140128557121a 0x182c32480d68043) (w 0x11e18f80a0804b 0xf2011c0050045 0xfac1f9403d80fe 0x9c102804f15c2))) (q (q (w 0x429f800501fa 0xf457e404981a2 0x21c66881250092 0x1254000853f000a) (w 0x153c484403d8356 0x1401e804990f6 0x14024403d8002 0xa4013404d8002)) (q (w 0xbfc0cb8cd1003a 0xf405c804d010e 0xa600084950356 0x2b845e183111325) (w 0x1406880f7040a 0x1dc01480010a7e 0xa34189802b004e 0x7cc4cc869101fe)))))))) (q (w 0x1dc0cb801d078a 0x9e000853f004e 0xae000800515f9 0x8ec10b81ed11e5) (w 0x75441880470ee2 0x1401382bb0056 0x13c0010a7e 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,991336),(2,253),(3,74962293137662862119133336),(4,8560329674634558488708),(5,9372026980363983642793),(6,1148555360108077275),(9,119860593524869),(10,1085478024068276377),(11,119860593524871),(12,119860593524883),(13,1126006022332702874),(14,1080990369707925609),(15,3726683695788543254548),(16,15504023733),(17,106114214395934),(18,9408970008657193697449),(19,72542965637289626949419129),(20,1080974424440774777),(21,16107995257),(22,2080894),(24,1085495069049110703),(25,9076883578784056991945),(26,1044962122512515238),(27,1135043461646909569),(28,8560329687830778683528),(29,76171182104311845520310405),(31,5111763967973877730892211395960885),(32,1474612),(33,1044962122311213191),(34,138553096519884),(36,1135039058767978601),(37,8560226109437932765193),(38,16107503737),(40,3689691127350883926025),(43,16174817437),(48,262473514794756239832910438404),(55,127008962576553),(65,69821068976153),(85,1040442026183917704),(93,454903696216719368),(96,12953395357),(124,98966516727957),(176,12953575596),(183,1148550411634647206),(203,8449514115399096279176),(272,138550545940501),(285,12483674284),(306,1148550411634647238),(324,106115489955999),(329,132504104681649),(341,13355712633),(348,815247201408360596),(388,103915996954781),(396,106115557081245),(421,76171219038349435975893196),(459,16913473705),(461,109411205955716),(498,2801863),(509,1085478024269602969),(519,120406322233476),(647,1085478024403820697),(661,8892393620047616409767),(664,131404995559591),(711,127006345052307),(826,762641190346958604860920340500),(829,138553767559237),(861,3547417),(935,1126026915603955899),(953,138548264091780),(960,127005539819679),(1001,9076883578782177681577),(1017,1085493417767805061),(1166,3383639),(1173,138549270151198),(1182,127006345150633),(1183,3416405),(1207,3416373),(1211,306273915075067924),(1225,70376864907284),(1231,8892402627796627202245),(1252,1062977070778040389),(1261,1085498367650955437),(1263,140204578291884),(1338,139654889455711),(1346,69827109068831),(1348,140200686010534),(1399,99517144924293),(1405,1144052852475240513),(1406,1135039062794510441),(1409,1135032463845695593),(1411,1148550411634647209),(1439,1144034165945630846),(1457,9408924972660920287408),(1486,8892362078356879474841),(1492,2040009),(1522,1135012667871715449),(1527,8412530547011919970436),(1537,16711999717),(1547,1261037034802487321),(1571,17114325164),(1576,9408924974860010840272),(1588,8590925894),(1596,127008962560169),(1649,16711999704),(1651,1148555359906750654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1652298 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x9c03f81970055 0x45c0288c68804f 0x120c20e87b30d76 0x264c31487a9127e) (w 0x9c06080f88057 0x10e403040278052 0x31a4015848d0006 0xe31487a7123a)) (q (w 0x2c021858f0735 0x2e2838c7903e2 0x2a22014c00511e5 0x2c021839b0196) (w 0xa42838c7903e2 0x1457e80010a7e 0x73c0b0400b8002 0xec00e80ab0072))) (q (q (w 0x14fc002800b00fe 0x1402480270002 0x84479400b8002 0x23cc1f28c78803b) (w 0x1e9c48e800115fa 0x188c00280370c52 0x5ba005c00b009a 0x24f2013cb630416)) (q (w 0x2f94634402b82c2 0x8ec1dd82bd0056 0x14fc002803118f2 0x9c48880010a0e) (w 0x429f800503a2 0x85a013c00b08e2 0x2c1c488402b8542 0x31e201bc00b000a)))) (q (q (q (w 0x7c40158be50556 0x14fc0028027006e 0xd2013c00b0002 0xae000853f0556) (w 0x224c07280571059 0x58415e82e8806f 0xe8428f85a30476 0xdc29f893f090a)) (q (w 0x1d6c2474039800a 0xeec0158be50072 0xc40108005006a 0x141c31080010a7e) (w 0xbd40be402b8016 0x135453a892b0512 0x143ad848d0996 0x22201ac1610cba))) (q (q (w 0x2e741f88527005e 0xd449f84850742 0xa741528293015e 0x17bc29580370a62) (w 0xc42388be50d02 0xcc000853f0086 0xac00585070c42 0xae0028021004e)) (q (w 0xfc11089c91325 0x141c000853f0056 0x8444980270016 0x1074001402b800a) (w 0x203411089930906 0x2c1e68be5007e 0xe002889311fe 0x1e49580071091))))) (q (q (q (q (w 0x192c18c813b0035 0xc0418186748037 0xe844b7864b0a7e 0x2032017c93f090a) (w 0x21243b980830fe6 0x20b4017813d027e 0xc01b81610036 0x9c021850b127e)) (q (w 0x11424e80211126 0x188401980050b42 0xac2d1823b057a 0x14fc283800b0062) (w 0x40420740038002 0x12ac3a740278fe6 0x9c4068c17000e 0x2f94340801b105a))) (q (q (w 0xc35987a90c52 0x168c022823b0c96 0x14449802b0b42 0x10c01880210c46) (w 0x188401980010a7e 0x992001c00b0a0e 0x6400b80130736 0x31444884007967e)) (q (w 0x188401980070b42 0x11c4000853f000a 0x1e00185070016 0x1c48886470019) (w 0xa400280030016 0x8c041882c8007 0x142e988a90182 0x45c1d0804a800f)))) (q (q (q (w 0x1aec000853f1326 0x31a41dd86290f66 0x2c155850e801b 0x21ea009c005101a) (w 0x4c00bc8e70a92 0x4e0018001000a 0x22aa00cc99f0695 0x642dd801b95f6)) (q (w 0x14fc00b801507f6 0x5400b401988e2 0x4c406801917ca 0xc0058001000a) (w 0x2d8c48840138052 0x429f80050542 0x56014800b08e2 0x9400ccc4719cd))) (q (q (w 0x5400d85bb13b6 0x429f8005002e 0xa4001800b08e2 0x1a040038016802b) (w 0x2c0008005002a 0x2a00ac0130006 0x5c1b38013000e 0x1e00180050002)) (q (w 0xc0008005002d 0x18843e982b88007 0x3200bc0d10442 0xf14004401b81ba) (w 0x344110801715de 0x212400d882d001a 0x14fc00288a9150a 0xa400584710002)))))) (q (q (q (w 0x1c00a8013021e 0x9a429a40038006 0x6430e860b13be 0x429f85bb16c6) (w 0x2444014800b08e2 0xb2003c003000a 0x16ec4ed40038006 0x11c401480070006)) (q (w 0xe000853f0016 0x154c43d400780de 0x14001800711b2 0x40028b030002) (w 0x600288f30006 0x25da001c39710f5 0x23ca003c01f0bfe 0x23ca004c49719c6))) (q (q (w 0x3c184810d0f02 0x2fbc16d882d0022 0xadc40680d101ba 0x7f447380bb0082) (w 0x203400188d900d6 0x2e020801d0012 0x1a006cc0311e5 0x34473867b0382)) (q (w 0x2034001800b01c2 0xe5d488d90012 0x1400180011219 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  intro h28 h42 h43 h44 h51 h58 h59 h62 h75 h81 h91 h92 h112 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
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
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3932,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1005,(R u37 (R Z1888 u5 5) 37),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z184,Z4036,Z184,Z184⟩,Z1191,(R (R u42 (R Z2139 u41 41) 42) u44 44),Z3271⟩,⟨⟨(R u91 (R u75 Z541 75) 91),(R Z4159 u62 62),(R u91 (R u75 Z541 75) 91),(R u91 (R u75 Z541 75) 91)⟩,Z1496,(R (R u112 Z2487 112) u128 128),Z3566⟩,⟨Z778,Z1634,Z2699,Z3783⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3953,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1044 21),(R u37 Z1913 37),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z309,Z4073,Z309,Z309⟩,Z1226,(R u37 Z2284 37),Z3352⟩,⟨(R u75 Z596 75),Z1538,(R Z2589 u122 122),Z3641⟩,⟨Z815,Z1712,Z2791,Z3833⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3975,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1080 21),(R u37 Z1974 37),(R u121 Z3132 121)⟩,⟨⟨(R u1 Z414 1),Z4097,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u121 Z1280 121),Z2365,Z3447⟩,⟨(R Z666 u69 69),Z1562,Z2658,Z3670⟩,⟨Z898,(R Z1788 u51 51),Z2840,Z3881⟩⟩,⟨⟨⟨Z154,(R Z4013 u62 62),Z154,Z154⟩,(R u21 Z1131 21),(R u112 Z2042 112),Z3219⟩,⟨⟨(R u42 Z475 42),Z4143,(R u42 Z475 42),(R u42 Z475 42)⟩,(R (R Z1340 u92 92) u122 122),(R u112 Z2418 112),Z3506⟩,⟨Z718,(R u91 Z1598 91),Z2680,Z3722⟩,⟨(R Z932 u81 81),Z1846,Z2885,(R Z3911 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3936,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1015 u28 28),(R u101 Z1894 101),(R u121 Z2938 121)⟩,⟨⟨Z188,(R Z4043 u51 51),Z188,Z188⟩,Z1201,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3318⟩,⟨⟨(R u91 (R u75 Z550 75) 91),(R Z4163 u62 62),(R u91 (R u75 Z550 75) 91),(R u91 (R u75 Z550 75) 91)⟩,Z1506,(R Z2537 u81 81),Z3591⟩,⟨Z788,(R (R Z1655 u92 92) u128 128),(R u37 (R u21 Z2719 21) 37),Z3816⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3957,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1053 21),(R u101 Z1936 101),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z334,(R Z4077 u62 62),Z334,Z334⟩,Z1230,(R u101 Z2304 101),Z3399⟩,⟨Z619,Z1542,Z2626,Z3647⟩,⟨(R u112 Z821 112),(R u42 Z1729 42),Z2796,Z3859⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),(R Z3979 u62 62),(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u21 Z1085 21),(R u101 Z1987 101),(R u121 Z3144 121)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4101,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,Z1296,Z2375,Z3463⟩,⟨Z677,Z1582,Z2662,Z3694⟩,⟨Z904,(R Z1815 u107 107),Z2850,Z3885⟩⟩,⟨⟨⟨Z160,Z4020,Z160,Z160⟩,(R u85 Z1156 85),(R u112 Z2048 112),(R Z3232 u59 59)⟩,⟨⟨Z486,Z4147,Z486,Z486⟩,(R (R u91 Z1389 91) u92 92),(R u112 Z2462 112),Z3514⟩,⟨Z722,Z1609,Z2684,Z3747⟩,⟨(R u91 Z967 91),Z1855,Z2897,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3940,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1028,(R u101 Z1901 101),(R u121 Z2942 121)⟩,⟨⟨Z284,Z4047,Z284,Z284⟩,Z1216,(R (R u43 (R (R Z2196 u11 11) u41 41) 43) u59 59),Z3323⟩,⟨⟨Z576,(R Z4167 u62 62),Z576,Z576⟩,Z1517,Z2557,Z3616⟩,⟨(R Z799 u48 48),Z1659,(R u101 (R u85 Z2745 85) 101),Z3825⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3961,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1062 85),(R u101 Z1941 101),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z352 u69 69),Z4087,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u57 Z1242 57),(R u101 Z2320 101),Z3432⟩,⟨(R Z642 u5 5),Z1546,Z2639,Z3654⟩,⟨(R u21 (R u1 Z836 1) 21),Z1751,Z2804,Z3863⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3987,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1107 85),Z2009,Z3204⟩,⟨⟨Z459,Z4108,Z459,Z459⟩,(R (R Z1312 u28 28) u58 58),(R u43 Z2399 43),Z3488⟩,⟨Z684,(R u91 Z1586 91),Z2666,Z3710⟩,⟨Z922,Z1822,Z2858,Z3897⟩⟩,⟨⟨⟨Z164,(R Z4027 u51 51),Z164,Z164⟩,(R u85 Z1168 85),(R u112 Z2054 112),(R Z3237 u59 59)⟩,⟨⟨Z497,(R Z4151 u51 51),Z497,Z497⟩,(R u85 Z1475 85),(R u112 Z2472 112),Z3525⟩,⟨(R Z745 u11 11),Z1622,Z2688,Z3757⟩,⟨(R u91 Z971 91),Z1867,(R Z2907 u128 128),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3946,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1038,(R u37 Z1907 37),(R u121 Z3027 121)⟩,⟨⟨(R Z298 u69 69),Z4066,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1221,Z2269,Z3331⟩,⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z1532,(R Z2565 u58 58),Z3632⟩,⟨(R u112 Z810 112),(R u101 (R u65 Z1692 65) 101),Z2766,Z3829⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3968,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1073 85),(R u37 Z1969 37),Z3105⟩,⟨⟨Z403,Z4092,Z403,Z403⟩,(R u121 Z1268 121),(R u42 Z2347 42),Z3437⟩,⟨Z648,Z1553,Z2644,Z3663⟩,⟨Z883,(R Z1763 u106 106),(R Z2829 u51 51),Z3870⟩⟩,⟨⟨⟨Z149,(R Z4003 u51 51),Z149,Z149⟩,(R u85 Z1111 85),Z2030,(R Z3209 u122 122)⟩,⟨⟨(R u42 Z469 42),(R Z4112 u62 62),(R u42 Z469 42),(R u42 Z469 42)⟩,(R (R Z1336 u92 92) u122 122),(R u112 Z2411 112),Z3496⟩,⟨Z693,(R u91 Z1591 91),Z2676,Z3716⟩,⟨Z927,(R Z1842 u44 44),Z2880,Z3903⟩⟩,⟨⟨⟨Z180,Z4031,Z180,Z180⟩,Z1182,(R u121 Z2109 121),(R Z3261 u128 128)⟩,⟨⟨(R Z508 u106 106),Z4155,(R Z508 u106 106),(R Z508 u106 106)⟩,(R u85 Z1487 85),(R u112 Z2483 112),Z3559⟩,⟨(R u75 Z757 75),(R Z1629 u28 28),Z2692,Z3774⟩,⟨(R u91 Z982 91),(R u37 Z1873 37),(R Z2911 u128 128),Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3933 u51 51),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1011 u28 28),(R u101 Z1889 101),(R u121 Z2935 121)⟩,⟨⟨Z185,Z4037,Z185,Z185⟩,Z1193,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3273⟩,⟨⟨(R u75 Z543 75),Z4160,(R u75 Z543 75),(R u75 Z543 75)⟩,Z1500,Z2488,Z3568⟩,⟨Z780,Z1646,Z2700,Z3810⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3954 u51 51),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1045 21),(R u101 Z1932 101),Z3052⟩,⟨⟨Z317,Z4074,Z317,Z317⟩,Z1227,(R u37 Z2285 37),Z3359⟩,⟨(R u75 Z600 75),Z1539,(R Z2591 u122 122),Z3642⟩,⟨(R u112 Z816 112),(R u42 Z1723 42),Z2792,Z3835⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3976,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1081 21),Z1983,(R u121 Z3137 121)⟩,⟨⟨(R (R Z429 u11 11) u41 41),Z4098,(R (R Z429 u11 11) u41 41),(R (R Z429 u11 11) u41 41)⟩,Z1288,(R u112 Z2369 112),Z3449⟩,⟨(R Z668 u69 69),Z1563,Z2659,Z3680⟩,⟨Z899,Z1797,Z2841,Z3882⟩⟩,⟨⟨⟨Z155,Z4015,Z155,Z155⟩,(R u21 Z1133 21),Z2043,Z3221⟩,⟨⟨(R u42 Z477 42),Z4144,(R u42 Z477 42),(R u42 Z477 42)⟩,(R u91 (R u75 Z1381 75) 91),Z2424,Z3509⟩,⟨Z719,Z1599,Z2681,Z3724⟩,⟨(R Z934 u81 81),Z1849,Z2886,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3937,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1016,(R u101 Z1895 101),(R u121 Z2939 121)⟩,⟨⟨Z189,Z4044,Z189,Z189⟩,Z1202,(R (R u43 (R (R Z2192 u11 11) u41 41) 43) u44 44),Z3319⟩,⟨⟨(R u91 (R u75 Z555 75) 91),Z4164,(R u91 (R u75 Z555 75) 91),(R u91 (R u75 Z555 75) 91)⟩,Z1511,Z2541,Z3613⟩,⟨Z789,(R Z1656 u128 128),(R u37 (R u21 Z2720 21) 37),Z3820⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3958,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1057 21),(R u101 Z1937 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z343,Z4078,Z343,Z343⟩,Z1231,(R u101 Z2307 101),Z3401⟩,⟨Z621,Z1543,Z2627,Z3651⟩,⟨(R u112 Z822 112),(R u42 Z1732 42),Z2797,Z3860⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3980,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1103 85),(R u101 Z1995 101),(R u121 Z3150 121)⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4102,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,Z1305,Z2382,Z3467⟩,⟨Z678,Z1583,Z2663,Z3696⟩,⟨Z908,(R Z1817 u107 107),Z2851,Z3886⟩⟩,⟨⟨⟨Z161,Z4021,Z161,Z161⟩,(R u85 Z1157 85),Z2049,(R Z3233 u59 59)⟩,⟨⟨Z488,(R Z4148 u51 51),Z488,Z488⟩,Z1447,(R u112 Z2465 112),Z3515⟩,⟨Z723,Z1614,Z2685,Z3749⟩,⟨Z968,Z1864,Z2898,(R Z3916 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3941,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1031,(R u101 (R Z1904 u69 69) 101),(R u121 Z2943 121)⟩,⟨⟨Z288,(R Z4048 u62 62),Z288,Z288⟩,Z1217,(R u112 Z2266 112),Z3325⟩,⟨(R (R Z587 u11 11) u44 44),Z1527,Z2560,Z3618⟩,⟨Z806,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2746 85) 101),Z3826⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3963,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1064 85),Z1958,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z359,Z4088,Z359,Z359⟩,(R u57 Z1245 57),Z2325,Z3433⟩,⟨(R Z643 u5 5),Z1547,Z2641,Z3656⟩,⟨(R u21 (R u1 Z842 1) 21),Z1754,Z2806,Z3864⟩⟩,⟨⟨⟨Z141,Z3990,Z141,Z141⟩,(R u85 Z1108 85),Z2011,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u42 Z463 42),Z4109,(R u42 Z463 42),(R u42 Z463 42)⟩,(R Z1313 u58 58),(R u43 Z2400 43),Z3491⟩,⟨Z687,Z1587,Z2667,Z3712⟩,⟨Z923,Z1825,Z2859,Z3898⟩⟩,⟨⟨⟨Z175,Z4028,Z175,Z175⟩,(R u85 Z1170 85),(R u112 Z2055 112),(R Z3258 u128 128)⟩,⟨⟨Z499,(R (R Z4152 u51 51) u62 62),Z499,Z499⟩,(R u85 Z1478 85),(R u112 Z2474 112),Z3536⟩,⟨(R Z747 u11 11),Z1626,Z2689,Z3763⟩,⟨Z972,Z1868,Z2908,Z3920⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3947,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1039 u92 92),(R u37 Z1908 37),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z300,Z4067,Z300,Z300⟩,Z1222,(R (R Z2273 u106 106) u107 107),Z3339⟩,⟨(R (R Z591 u28 28) u44 44),Z1533,(R Z2567 u58 58),Z3635⟩,⟨Z811,(R u101 (R u65 Z1698 65) 101),(R Z2777 u62 62),Z3830⟩⟩,⟨⟨⟨Z87,Z3969,Z87,Z87⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1970 37),(R u57 Z3117 57)⟩,⟨⟨Z404,Z4094,Z404,Z404⟩,(R u121 Z1271 121),(R (R Z2353 u48 48) u62 62),Z3439⟩,⟨Z654,Z1556,Z2645,Z3665⟩,⟨Z894,Z1765,Z2837,Z3871⟩⟩,⟨⟨⟨Z150,Z4006,Z150,Z150⟩,(R u85 Z1112 85),(R Z2032 u48 48),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z471,Z4113,Z471,Z471⟩,(R (R Z1337 u92 92) u122 122),(R u112 Z2412 112),Z3500⟩,⟨Z694,(R u91 Z1592 91),Z2677,Z3718⟩,⟨Z928,(R Z1843 u44 44),Z2881,Z3905⟩⟩,⟨⟨⟨Z181,(R Z4032 u62 62),Z181,Z181⟩,Z1187,(R (R Z2112 u106 106) u107 107),(R Z3262 u128 128)⟩,⟨⟨(R Z509 u106 106),Z4156,(R Z509 u106 106),(R Z509 u106 106)⟩,(R u85 Z1488 85),(R (R u112 Z2484 112) u128 128),Z3560⟩,⟨(R u75 Z763 75),Z1630,Z2693,Z3775⟩,⟨(R Z985 u81 81),(R u37 Z1875 37),(R u57 Z2923 57),Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3934,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1013 u28 28),(R u101 Z1891 101),(R u121 Z2936 121)⟩,⟨⟨Z186,Z4038,Z186,Z186⟩,Z1199,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3282⟩,⟨⟨(R u91 (R u75 Z544 75) 91),Z4161,(R u91 (R u75 Z544 75) 91),(R u91 (R u75 Z544 75) 91)⟩,Z1501,(R Z2511 u51 51),Z3569⟩,⟨Z783,(R Z1653 u92 92),(R u37 (R u21 Z2710 21) 37),Z3811⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3955,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1046 21),(R u101 Z1933 101),(R (R (R Z3073 u44 44) u58 58) u59 59)⟩,⟨⟨(R Z326 u5 5),Z4075,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1228,(R u37 Z2290 37),Z3384⟩,⟨(R Z617 u92 92),Z1540,(R Z2592 u122 122),Z3644⟩,⟨(R u112 Z818 112),(R u42 Z1726 42),Z2793,Z3854⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3977,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1083 21),(R u101 Z1985 101),(R u121 Z3138 121)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R Z4099 u62 62),(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z1293,(R u112 Z2370 112),Z3454⟩,⟨(R Z670 u69 69),Z1569,Z2660,Z3689⟩,⟨Z901,Z1801,Z2842,Z3883⟩⟩,⟨⟨⟨Z158,Z4017,Z158,Z158⟩,(R u21 Z1142 21),(R u112 Z2045 112),Z3225⟩,⟨⟨(R u42 Z478 42),Z4145,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u91 (R u75 Z1384 75) 91),Z2428,Z3510⟩,⟨Z720,Z1603,Z2682,Z3742⟩,⟨Z936,Z1850,Z2888,Z3913⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3938 u62 62),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1019,(R u101 Z1896 101),(R u121 Z2940 121)⟩,⟨⟨Z261,Z4045,Z261,Z261⟩,Z1213,(R (R (R u43 (R (R Z2193 u11 11) u41 41) 43) u44 44) u59 59),Z3321⟩,⟨⟨(R (R u75 Z560 75) u107 107),(R Z4165 u62 62),(R (R u75 Z560 75) u107 107),(R (R u75 Z560 75) u107 107)⟩,Z1512,Z2547,Z3614⟩,⟨Z791,(R (R Z1657 u92 92) u128 128),(R u101 (R u85 Z2736 85) 101),Z3821⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3959 u62 62),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1939 101),(R (R (R Z3077 u28 28) u44 44) u59 59)⟩,⟨⟨Z346,Z4079,Z346,Z346⟩,Z1232,(R u101 Z2313 101),Z3408⟩,⟨Z622,Z1544,Z2629,Z3652⟩,⟨(R u112 Z823 112),Z1735,Z2802,Z3861⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3981,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u85 Z1104 85),(R u101 Z1996 101),Z3192⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4106,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R (R Z1310 u28 28) u58 58),(R u43 Z2394 43),Z3473⟩,⟨Z681,(R u91 Z1584 91),Z2664,Z3707⟩,⟨Z920,Z1818,Z2855,Z3895⟩⟩,⟨⟨⟨Z162,Z4022,Z162,Z162⟩,(R u85 Z1159 85),(R u112 Z2051 112),(R Z3234 u59 59)⟩,⟨⟨Z491,(R Z4149 u51 51),Z491,Z491⟩,(R u21 Z1456 21),(R u112 Z2468 112),Z3521⟩,⟨Z724,Z1620,Z2686,Z3752⟩,⟨Z969,Z1865,Z2901,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3943,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1036 u92 92),Z1905,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z291,Z4049,Z291,Z291⟩,Z1218,(R u112 Z2267 112),Z3327⟩,⟨(R (R (R Z588 u11 11) u28 28) u44 44),Z1529,(R Z2562 u58 58),Z3619⟩,⟨(R u112 Z807 112),(R u37 (R u1 Z1672 1) 37),Z2753,Z3827⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3964,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1066 85),(R u37 Z1959 37),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z376,(R Z4089 u51 51),Z376,Z376⟩,(R Z1256 u27 27),Z2329,Z3434⟩,⟨Z645,Z1550,Z2642,Z3658⟩,⟨(R u21 (R u1 Z847 1) 21),Z1757,Z2814,Z3866⟩⟩,⟨⟨⟨Z146,Z3993,Z146,Z146⟩,(R u85 Z1109 85),Z2017,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z465,Z4110,Z465,Z465⟩,(R (R Z1314 u28 28) u58 58),(R u43 Z2401 43),Z3493⟩,⟨Z690,Z1588,Z2674,Z3713⟩,⟨Z924,Z1831,Z2863,Z3900⟩⟩,⟨⟨⟨Z176,Z4029,Z176,Z176⟩,(R u85 Z1171 85),Z2056,(R Z3259 u128 128)⟩,⟨⟨Z502,(R Z4153 u51 51),Z502,Z502⟩,(R u85 Z1481 85),(R u112 Z2476 112),Z3540⟩,⟨(R Z749 u11 11),(R Z1627 u28 28),Z2690,Z3769⟩,⟨(R u91 Z979 91),Z1869,(R Z2909 u128 128),Z3922⟩⟩⟩,⟨⟨⟨⟨Z35,Z3948,Z35,Z35⟩,(R Z1040 u92 92),(R u37 Z1910 37),(R u121 Z3036 121)⟩,⟨⟨Z305,Z4071,Z305,Z305⟩,Z1223,Z2276,Z3341⟩,⟨(R u75 Z593 75),Z1536,Z2580,Z3637⟩,⟨(R u112 Z812 112),(R u101 (R u65 Z1703 65) 101),(R Z2778 u62 62),Z3831⟩⟩,⟨⟨⟨Z88,Z3973,Z88,Z88⟩,Z1076,(R u37 Z1971 37),(R u57 Z3118 57)⟩,⟨⟨Z405,Z4095,Z405,Z405⟩,(R u121 (R u91 Z1274 91) 121),(R u112 Z2358 112),Z3443⟩,⟨Z660,Z1557,Z2646,Z3666⟩,⟨Z896,(R u43 Z1770 43),Z2838,Z3875⟩⟩,⟨⟨⟨Z151,Z4009,Z151,Z151⟩,Z1129,(R Z2033 u48 48),Z3211⟩,⟨⟨(R u42 Z472 42),(R Z4141 u51 51),(R u42 Z472 42),(R u42 Z472 42)⟩,(R (R Z1338 u92 92) u122 122),(R u112 Z2416 112),Z3501⟩,⟨Z697,(R u91 Z1596 91),Z2678,Z3719⟩,⟨Z929,(R Z1844 u44 44),Z2882,Z3906⟩⟩,⟨⟨⟨Z182,Z4033,Z182,Z182⟩,Z1189,(R u42 Z2135 42),Z3263⟩,⟨⟨(R Z510 u106 106),Z4157,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u85 Z1490 85),(R (R u112 Z2485 112) u128 128),Z3563⟩,⟨Z774,(R Z1631 u28 28),Z2696,Z3776⟩,⟨Z989,(R u37 Z1879 37),(R u57 Z2925 57),Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3935,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1014 u28 28),(R u101 Z1892 101),(R u121 Z2937 121)⟩,⟨⟨Z187,Z4042,Z187,Z187⟩,Z1200,(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3317⟩,⟨⟨(R u91 (R u75 Z546 75) 91),Z4162,(R u91 (R u75 Z546 75) 91),(R u91 (R u75 Z546 75) 91)⟩,Z1503,(R u121 Z2516 121),Z3570⟩,⟨Z785,(R (R Z1654 u92 92) u128 128),(R u37 (R u21 Z2716 21) 37),Z3813⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3956,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1048 21),(R u101 Z1934 101),(R (R (R Z3074 u28 28) u58 58) u59 59)⟩,⟨⟨Z331,Z4076,Z331,Z331⟩,Z1229,(R u37 Z2291 37),Z3395⟩,⟨Z618,Z1541,(R Z2593 u122 122),Z3645⟩,⟨(R u112 Z819 112),(R u42 Z1727 42),Z2794,Z3858⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3978,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1084 21),(R u101 Z1986 101),(R u121 Z3143 121)⟩,⟨⟨(R u65 Z441 65),(R Z4100 u62 62),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1294,(R u112 Z2371 112),Z3458⟩,⟨Z671,(R u91 Z1580 91),Z2661,Z3690⟩,⟨Z903,(R Z1813 u107 107),Z2849,Z3884⟩⟩,⟨⟨⟨Z159,Z4019,Z159,Z159⟩,Z1154,(R u112 Z2046 112),Z3231⟩,⟨⟨(R u42 Z479 42),(R Z4146 u62 62),(R u42 Z479 42),(R u42 Z479 42)⟩,(R u91 (R u75 Z1387 75) 91),(R Z2434 u107 107),Z3512⟩,⟨Z721,Z1606,Z2683,Z3746⟩,⟨(R (R Z962 u27 27) u51 51),Z1852,Z2889,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3939,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1022,(R u101 Z1898 101),(R u121 Z2941 121)⟩,⟨⟨Z262,Z4046,Z262,Z262⟩,Z1215,(R (R (R u43 (R (R Z2194 u11 11) u41 41) 43) u44 44) u59 59),Z3322⟩,⟨⟨Z565,Z4166,Z565,Z565⟩,Z1514,Z2548,Z3615⟩,⟨Z794,(R (R Z1658 u92 92) u128 128),(R u101 (R u85 Z2742 85) 101),Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3960,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1060 85),(R u101 Z1940 101),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R Z349 u69 69),Z4080,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1235,(R u101 Z2317 101),Z3410⟩,⟨(R Z640 u5 5),Z1545,Z2630,Z3653⟩,⟨Z824,Z1750,Z2803,Z3862⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3983,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u85 Z1106 85),(R u101 Z1998 101),Z3194⟩,⟨⟨(R u65 Z450 65),(R Z4107 u51 51),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1311 u28 28) u58 58),(R u43 Z2395 43),Z3475⟩,⟨Z683,(R u91 Z1585 91),Z2665,Z3708⟩,⟨Z921,Z1819,Z2856,Z3896⟩⟩,⟨⟨⟨Z163,Z4026,Z163,Z163⟩,(R u85 Z1166 85),(R u112 Z2052 112),(R Z3236 u59 59)⟩,⟨⟨Z496,(R Z4150 u51 51),Z496,Z496⟩,Z1470,(R u112 Z2470 112),Z3524⟩,⟨Z734,Z1621,Z2687,Z3756⟩,⟨(R u91 Z970 91),Z1866,(R Z2906 u128 128),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3944,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1037 u92 92),(R u37 Z1906 37),(R u121 Z3026 121)⟩,⟨⟨(R Z296 u69 69),Z4065,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1219,(R u112 Z2268 112),Z3328⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z1530,(R Z2563 u58 58),Z3620⟩,⟨Z809,(R u37 (R u1 Z1678 1) 37),Z2765,Z3828⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3966,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1068 85),(R u37 Z1960 37),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z379,(R Z4090 u51 51),Z379,Z379⟩,(R u121 (R u91 Z1265 91) 121),(R u42 Z2336 42),Z3436⟩,⟨Z647,Z1551,Z2643,Z3661⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1760 u106 106),Z2815,Z3868⟩⟩,⟨⟨⟨Z148,Z4001,Z148,Z148⟩,(R u85 Z1110 85),Z2023,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u42 Z466 42),Z4111,(R u42 Z466 42),(R u42 Z466 42)⟩,Z1331,(R Z2406 u48 48),Z3495⟩,⟨Z691,Z1589,Z2675,Z3715⟩,⟨Z925,(R Z1839 u44 44),Z2874,Z3901⟩⟩,⟨⟨⟨Z177,Z4030,Z177,Z177⟩,Z1180,(R u112 Z2057 112),(R Z3260 u128 128)⟩,⟨⟨(R Z507 u106 106),Z4154,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u85 Z1482 85),(R (R u112 Z2482 112) u128 128),Z3557⟩,⟨(R u75 Z751 75),(R Z1628 u28 28),Z2691,Z3773⟩,⟨(R u91 Z980 91),Z1870,(R Z2910 u128 128),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3949,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1041 u92 92),(R u37 Z1911 37),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z308,(R Z4072 u51 51),Z308,Z308⟩,Z1225,(R u37 Z2278 37),Z3351⟩,⟨(R u75 Z595 75),Z1537,(R Z2588 u122 122),Z3639⟩,⟨(R u112 Z813 112),(R u101 (R u65 Z1704 65) 101),Z2790,Z3832⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3974 u51 51),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1077 21),(R u37 Z1972 37),(R Z3129 u62 62)⟩,⟨⟨Z406,Z4096,Z406,Z406⟩,(R u121 (R u91 Z1277 91) 121),(R u112 Z2359 112),Z3446⟩,⟨Z663,Z1561,Z2647,Z3668⟩,⟨Z897,(R u43 Z1774 43),Z2839,Z3880⟩⟩,⟨⟨⟨Z152,Z4011,Z152,Z152⟩,(R u21 Z1130 21),(R Z2035 u48 48),Z3214⟩,⟨⟨(R u42 Z474 42),Z4142,(R u42 Z474 42),(R u42 Z474 42)⟩,(R Z1339 u122 122),(R u112 Z2417 112),Z3505⟩,⟨Z710,(R u91 Z1597 91),Z2679,Z3721⟩,⟨(R Z930 u81 81),Z1845,Z2884,Z3910⟩⟩,⟨⟨⟨Z183,Z4035,Z183,Z183⟩,Z1190,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3269⟩,⟨⟨(R Z511 u106 106),(R Z4158 u62 62),(R Z511 u106 106),(R Z511 u106 106)⟩,(R u85 Z1493 85),(R (R u112 Z2486 112) u128 128),Z3564⟩,⟨Z777,(R Z1632 u28 28),Z2698,Z3780⟩,⟨Z1001,(R u37 Z1880 37),(R u57 Z2927 57),Z3928⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
