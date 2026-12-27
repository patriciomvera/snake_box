import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s800403 : Store4 := (node (node (node (node (node (lf 57349) (lf 132504104607913) (lf 62129722662989) (lf 105563317338136)) (node (lf 1677893637) (lf 12953559227) (lf 2056379) (lf 1677893637)) (node (lf 18144022437905) (lf 106115624206496) (lf 3195173) (lf 18144022437905)) (node (lf 1044928033423917192) (lf 1810651) (lf 3293533) (lf 1044928033423917192))) (node (node (lf 11074084997) (lf 33538661720085) (lf 140203907735759) (lf 92369580261406)) (node (lf 100615582834823) (lf 35738356244535) (lf 14093889002892771967038) (lf 100615582834823)) (node (lf 106113677893785) (lf 1679437) (lf 3391797) (lf 106113677893785)) (node (lf 90673421238059478307602444) (lf 17114587295) (lf 3244397) (lf 90673421238059478307602444))) (node (node (lf 13745036271623) (lf 170427993702438) (lf 1085498367919390896) (lf 100067638165556)) (node (lf 972865490711134344) (lf 106115691405495) (lf 3260675) (lf 972865490711134344)) (node (lf 99517413531813) (lf 7449862223) (lf 3375425) (lf 99517413531813)) (node (lf 11879702695) (lf 13134568226422340206628) (lf 3252619) (lf 11879702695))) (node (node (lf 927837190414786694) (lf 16845873339) (lf 2039929) (lf 139650862661696)) (node (lf 121506840682645) (lf 7084410014100092207262) (lf 3391763) (lf 121506840682645)) (node (lf 100617059377319) (lf 22817767444) (lf 3211601) (lf 100617059377319)) (node (lf 62125695672361) (lf 1612349146718060582) (lf 3441023) (lf 62125695672361)))) (node (node (node (lf 1106053) (lf 3557187603) (lf 16175177957) (lf 136349643374616)) (node (lf 3556941829) (lf 106115557138605) (lf 16779149500) (lf 3556941829)) (node (lf 35736342732817) (lf 6778560517) (lf 3375401) (lf 35736342732817)) (node (lf 163831125229612) (lf 1810589) (lf 3318163) (lf 163831125229612))) (node (node (lf 13221798021) (lf 1387141674136010772) (lf 139654017433774) (lf 1294366)) (node (lf 819742003734659206) (lf 35738356211743) (lf 1148555359906676926) (lf 819742003734659206)) (node (lf 12953329817) (lf 6241755205) (lf 3359031) (lf 12953329817)) (node (lf 12684992677) (lf 122060556402896) (lf 3260783) (lf 12684992677))) (node (node (lf 22541666230281) (lf 1107989974220161190) (lf 811059) (lf 131953475846196)) (node (lf 50029859676187) (lf 106115691372703) (lf 3416479) (lf 50029859676187)) (node (lf 125906229502117) (lf 16040714383) (lf 3547567) (lf 125906229502117)) (node (lf 11745419407) (lf 1062977070778040516) (lf 3449251) (lf 11745419407))) (node (node (lf 3422724115) (lf 1548349) (lf 25233924200) (lf 2080894)) (node (lf 52231030448159) (lf 35738356162593) (lf 3375385) (lf 52231030448159)) (node (lf 1384489) (lf 2801758) (lf 3473749) (lf 1384489)) (node (lf 62126769446953) (lf 7047258153) (lf 83572547584016) (lf 62126769446953)))) (node (node (node (lf 1089541) (lf 12282405043) (lf 15906676909) (lf 98966515908636)) (node (lf 99516339658901) (lf 12953559213) (lf 2089087) (lf 99516339658901)) (node (lf 88521357631641) (lf 581639) (lf 3522857) (lf 88521357631641)) (node (lf 12483674284) (lf 6376087583) (lf 3391845) (lf 12483674284))) (node (node (lf 10134560903) (lf 103366241173652) (lf 111225898279995991999184944) (lf 139648580960286)) (node (lf 153933775577108) (lf 69823350956063) (lf 70927023743041) (lf 153933775577108)) (node (lf 55528357437477) (lf 15906513101) (lf 3522871) (lf 55528357437477)) (node (lf 15906349229) (lf 120960776274080) (lf 3408241) (lf 15906349229))) (node (node (lf 92919001325703) (lf 4228358203) (lf 2023603) (lf 1490998)) (node (lf 981886983818403986) (lf 140200686117023) (lf 3383707) (lf 981886983818403986)) (node (lf 1368103) (lf 16174948559) (lf 3342661) (lf 1368103)) (node (lf 16040452239) (lf 1062977070777794724) (lf 3187075) (lf 16040452239))) (node (node (lf 14161191059) (lf 35738221977645) (lf 16712007896) (lf 139654620758136)) (node (lf 88521357615255) (lf 11806492703664705601568) (lf 3490073) (lf 88521357615255)) (node (lf 26940786663433) (lf 6376104027) (lf 3408215) (lf 26940786663433)) (node (lf 97318524493969) (lf 62129454227497) (lf 1179664) (lf 97318524493969)))) (node (node (node (lf 2483200005) (lf 12282388627) (lf 69826572574799) (lf 125354795368476)) (node (lf 87421443301523) (lf 12685058205) (lf 69826438225983) (lf 87421443301523)) (node (lf 106113677910169) (lf 181425459019852) (lf 3309867) (lf 106113677910169)) (node (lf 4094009381) (lf 12913288357382577569822) (lf 3359079) (lf 4094009381))) (node (node (lf 13355901063) (lf 1499191) (lf 111225898279994892218925104) (lf 1376296)) (node (lf 119307280507029) (lf 34638307647519) (lf 3187075) (lf 119307280507029)) (node (lf 55528894341157) (lf 1695823) (lf 3244351) (lf 55528894341157)) (node (lf 7449485359) (lf 55531981545509) (lf 3359091) (lf 7449485359))) (node (node (lf 9961593105863934074886) (lf 4228341787) (lf 1126035161941164210) (lf 1572928)) (node (lf 51129505521685) (lf 105015642808479) (lf 3326217) (lf 51129505521685)) (node (lf 3691323431) (lf 14631461010) (lf 3260747) (lf 3691323431)) (node (lf 62125695688745) (lf 7449665575) (lf 3416479) (lf 62125695688745))) (node (node (lf 1677893651) (lf 11658630518499585720348) (lf 8255135803) (lf 1677893651)) (node (lf 8191210140627843072142) (lf 106115691421873) (lf 3522845) (lf 8191210140627843072142)) (node (lf 10920940892388331913224) (lf 1810525) (lf 3539287) (lf 10920940892388331913224)) (node (lf 106114751766697) (lf 136904835899561) (lf 86871619387416) (lf 106114751766697))))) (node (node (node (node (lf 155653) (lf 1466419) (lf 62129722662957) (lf 1245208)) (node (lf 3556974613) (lf 103916399665309) (lf 17114816699) (lf 3556974613)) (node (lf 35736342749209) (lf 106115489988768) (lf 3227941) (lf 35736342749209)) (node (lf 1044931881915957384) (lf 14832853149) (lf 3342685) (lf 1044931881915957384))) (node (node (lf 11074117765) (lf 1387141674136125476) (lf 140203907735727) (lf 98966650126366)) (node (lf 100615985488019) (lf 35738356244511) (lf 1148555360443678942) (lf 100615985488019)) (node (lf 10805813401) (lf 5436448837) (lf 3473717) (lf 10805813401)) (node (lf 11879686309) (lf 1144036915530023070) (lf 3309933) (lf 11879686309))) (node (node (lf 22541666164743) (lf 170428463505446) (lf 1085497268139327664) (lf 105565196386356)) (node (lf 972865490711117960) (lf 106115691405471) (lf 3293443) (lf 972865490711117960)) (node (lf 125905692598437) (lf 7449731087) (lf 3408193) (lf 125905692598437)) (node (lf 12819243183) (lf 13134550210374361710628) (lf 3375481) (lf 12819243183))) (node (node (lf 82209907429036952849072140) (lf 12819325083) (lf 206716776947816) (lf 1867876)) (node (lf 8117288054694580748428) (lf 9371810785588751483038) (lf 3490067) (lf 8117288054694580748428)) (node (lf 96218610196615) (lf 22817570836) (lf 3293521) (lf 96218610196615)) (node (lf 35737416605713) (lf 1908841) (lf 3506559) (lf 35737416605713)))) (node (node (node (lf 1204357) (lf 3959873587) (lf 16175177933) (lf 139648178307096)) (node (lf 83417800140907063963435012) (lf 106115557138589) (lf 16779018428) (lf 83417800140907063963435012)) (node (lf 35736342700049) (lf 1459221259950268420) (lf 3408169) (lf 35736342700049)) (node (lf 1433773) (lf 14832738461) (lf 3342687) (lf 1433773))) (node (node (lf 1105927) (lf 103915996995733) (lf 1974385) (lf 125354929586206)) (node (lf 1253401) (lf 69823350956087) (lf 1148553160883421374) (lf 1253401)) (node (lf 12953329809) (lf 7315497029) (lf 3408183) (lf 12953329809)) (node (lf 11611185293) (lf 122060556402848) (lf 3285391) (lf 11611185293))) (node (node (lf 9739988966106397196292) (lf 1107989974220161174) (lf 203417839222834) (lf 136351522422836)) (node (lf 10404369013426501156891) (lf 140200686117047) (lf 3449251) (lf 10404369013426501156891)) (node (lf 810742502202318980) (lf 1712209) (lf 3178821) (lf 810742502202318980)) (node (lf 16040452263) (lf 1062977070778040484) (lf 3473785) (lf 16040452263))) (node (node (lf 1234013787435204627) (lf 35738222026805) (lf 136905708339416) (lf 131956697071716)) (node (lf 10551816850933027127310) (lf 70922862469153) (lf 3408153) (lf 10551816850933027127310)) (node (lf 26940786663461) (lf 2801734) (lf 3490133) (lf 26940786663461)) (node (lf 62125695639569) (lf 8121098345) (lf 85771570872336) (lf 62125695639569)))) (node (node (node (lf 1409359877) (lf 12550840499) (lf 1080994217999302828) (lf 100066027552796)) (node (lf 99516071190661) (lf 12953559197) (lf 70927023726687) (lf 99516071190661)) (node (lf 106113677910173) (lf 647245) (lf 3162411) (lf 106113677910173)) (node (lf 1417261) (lf 8523604047) (lf 3457381) (lf 1417261))) (node (node (lf 10134610055) (lf 99517749035156) (lf 111225344864161882050265136) (lf 98967321215016)) (node (lf 153933305774088) (lf 34638576148511) (lf 70926621089857) (lf 153933305774088)) (node (lf 29139809902597) (lf 14832738501) (lf 3178813) (lf 29139809902597)) (node (lf 1433647) (lf 827491) (lf 3457393) (lf 1433647))) (node (node (lf 92919001325701) (lf 4094124083) (lf 2056419) (lf 125356540198966)) (node (lf 1286173) (lf 105015911309471) (lf 3178761) (lf 1286173)) (node (lf 30239724216359) (lf 14027448465) (lf 3162443) (lf 30239724216359)) (node (lf 1450033) (lf 7047012391) (lf 3219847) (lf 1450033))) (node (node (lf 10403111059) (lf 35738221977629) (lf 2056315) (lf 10403111059)) (node (lf 8191075032088930599054) (lf 96718788228421268288176160) (lf 3522841) (lf 8191075032088930599054)) (node (lf 10920940892388331929636) (lf 8255152219) (lf 3424599) (lf 10920940892388331929636)) (node (lf 132503030849705) (lf 66527500738601) (lf 125353990062096) (lf 132503030849705)))) (node (node (node (lf 4630683653) (lf 1482805) (lf 69826572574767) (lf 131951865233436)) (node (lf 100615582834835) (lf 12684992669) (lf 14093889002893577404510) (lf 100615582834835)) (node (lf 10805829785) (lf 1695949) (lf 3391789) (lf 10805829785)) (node (lf 7315234853) (lf 17114587355) (lf 3424615) (lf 7315234853))) (node (node (lf 13356032135) (lf 34638307680295) (lf 132507192107241) (lf 125355600674856)) (node (lf 720660063086346376) (lf 69823216672815) (lf 3195139) (lf 720660063086346376)) (node (lf 55528894275589) (lf 6376005711) (lf 3277119) (lf 55528894275589)) (node (lf 4228243495) (lf 57731139018789) (lf 3391859) (lf 4228243495))) (node (node (lf 9961593105864873598982) (lf 8254906427) (lf 17114800375) (lf 125357211287616)) (node (lf 51131384602653) (lf 140200551833775) (lf 3244303) (lf 51131384602653)) (node (lf 2751782919) (lf 6241689621) (lf 3293515) (lf 2751782919)) (node (lf 35737416622097) (lf 1612349146718289990) (lf 3359103) (lf 35737416622097))) (node (node (lf 1946329107) (lf 11658630518499585654812) (lf 1702429936633724986) (lf 1946329107)) (node (lf 1318945) (lf 106115624304816) (lf 3522847) (lf 1318945)) (node (lf 128104447385737) (lf 6241869853) (lf 3178845) (lf 128104447385737)) (node (lf 132503030833321) (lf 136905372803241) (lf 92369177608216) (lf 132503030833321))))) (node (node (node (node (lf 155655) (lf 3691421747) (lf 1639371844329504812) (lf 125354526933016)) (node (lf 1946329093) (lf 12685107381) (lf 15906611389) (lf 1946329093)) (node (lf 18143888220177) (lf 1613893) (lf 3309861) (lf 18143888220177)) (node (lf 1044931881915941000) (lf 1810637) (lf 3211615) (lf 1044931881915941000))) (node (node (lf 11074183301) (lf 1387141674136125460) (lf 132507191861423) (lf 100066161770526)) (node (lf 100615985488007) (lf 69823350956091) (lf 1148555360443678910) (lf 100615985488007)) (node (lf 12953329821) (lf 6241787981) (lf 3506485) (lf 12953329821)) (node (lf 12685025453) (lf 14967054497) (lf 3342701) (lf 12685025453))) (node (node (lf 13745036271621) (lf 105015642742935) (lf 1007715) (lf 1474612)) (node (lf 17044376608787) (lf 140200686117051) (lf 3326211) (lf 17044376608787)) (node (lf 99517145063557) (lf 14966989007) (lf 3440961) (lf 99517145063557)) (node (lf 16040468655) (lf 13134568226422339960868) (lf 3408249) (lf 16040468655))) (node (node (lf 114909770817673) (lf 16845889723) (lf 206716776947816) (lf 1966192)) (node (lf 8117414157133615939732) (lf 1581121) (lf 3522835) (lf 8117414157133615939732)) (node (lf 100616656707719) (lf 22952001606) (lf 3375445) (lf 100616656707719)) (node (lf 62126769446957) (lf 7584161893) (lf 3539327) (lf 62126769446957)))) (node (node (node (lf 1204359) (lf 3691405331) (lf 16175177901) (lf 86871887822876)) (node (lf 99516071190675) (lf 12953559221) (lf 137454792966332) (lf 99516071190675)) (node (lf 10625473221738958618640) (lf 13691822212) (lf 3424553) (lf 10625473221738958618640)) (node (lf 1532077) (lf 1826911) (lf 3514795) (lf 1532077))) (node (node (lf 4764803079) (lf 103915996881045) (lf 62129856946225) (lf 131951999451166)) (node (lf 18143619751945) (lf 35738356146207) (lf 70927023808625) (lf 18143619751945)) (node (lf 1351717) (lf 5167947789) (lf 3473719) (lf 1351717)) (node (lf 15906218149) (lf 122060556337312) (lf 3342703) (lf 15906218149))) (node (node (lf 9740061023700435124228) (lf 1107986125593821334) (lf 2056439) (lf 139650057355316)) (node (lf 87421711769747) (lf 106115691307167) (lf 3514795) (lf 87421711769747)) (node (lf 1026915284316102788) (lf 1513271052884099148) (lf 3227973) (lf 1026915284316102788)) (node (lf 12819226767) (lf 1044961022799544484) (lf 3506553) (lf 12819226767))) (node (node (lf 10134659219) (lf 35738222026781) (lf 16712122600) (lf 139653278580836)) (node (lf 10551960982613844549658) (lf 11806208975238779502624) (lf 3424537) (lf 10551960982613844549658)) (node (lf 22542605918217) (lf 16711884953) (lf 3539285) (lf 22542605918217)) (node (lf 62126769446929) (lf 7584161833) (lf 86871082516496) (lf 62126769446929)))) (node (node (node (lf 4630585349) (lf 12148170899) (lf 1957999) (lf 105563585773596)) (node (lf 99516339626117) (lf 103915996946589) (lf 69827243663455) (lf 99516339626117)) (node (lf 10805829789) (lf 745549) (lf 3244331) (lf 10805829789)) (node (lf 3288703013) (lf 6375989279) (lf 3506533) (lf 3288703013))) (node (node (lf 11208351879) (lf 846776247694688404) (lf 111225898279995991998988336) (lf 100066832859176)) (node (lf 153933775577096) (lf 69823216705591) (lf 1729453183866896448) (lf 153933775577096)) (node (lf 55528894308389) (lf 15906480325) (lf 3277117) (lf 55528894308389)) (node (lf 3288719399) (lf 1868003) (lf 3482023) (lf 3288719399))) (node (node (lf 684626317392527492) (lf 4094124059) (lf 2056371) (lf 131953610063926)) (node (lf 51131384569883) (lf 140200551866551) (lf 3211529) (lf 51131384569883)) (node (lf 3154452519) (lf 16174948557) (lf 3195211) (lf 3154452519)) (node (lf 35737416622121) (lf 7449894983) (lf 3309947) (lf 35737416622121))) (node (node (lf 14161207443) (lf 35738221912093) (lf 8523833435) (lf 14161207443)) (node (lf 8191210140627843104918) (lf 11806492703664705503264) (lf 3195163) (lf 8191210140627843104918)) (node (lf 10920940888539839889416) (lf 6241869851) (lf 3473751) (lf 10920940888539839889416)) (node (lf 106114751783057) (lf 136905372803301) (lf 131951059927056) (lf 106114751783057)))) (node (node (node (lf 4630814725) (lf 33538661834789) (lf 8523735119) (lf 136349911810076)) (node (lf 87421443301511) (lf 7084401006900703232156) (lf 14093889002893577404478) (lf 87421443301511)) (node (lf 10805829777) (lf 1794253) (lf 3309875) (lf 10805829777)) (node (lf 7315365933) (lf 17114587343) (lf 3457383) (lf 7315365933))) (node (node (lf 7305658333200028598407) (lf 1396149973036711974) (lf 132507192107217) (lf 131952670539816)) (node (lf 972865490711134356) (lf 69823216672799) (lf 3227907) (lf 972865490711134356)) (node (lf 10773348923201055662084) (lf 6375989319) (lf 3326271) (lf 10773348923201055662084)) (node (lf 7449468967) (lf 59930162274341) (lf 3506547) (lf 7449468967))) (node (node (lf 113811198697607) (lf 3959840795) (lf 16712130743) (lf 131954281152576)) (node (lf 51131384569877) (lf 140200551833759) (lf 3326223) (lf 51131384569877)) (node (lf 3691372583) (lf 22817767492) (lf 3342667) (lf 3691372583)) (node (lf 35737416605737) (lf 1612349146718289958) (lf 3383707) (lf 35737416605737))) (node (node (lf 3556941843) (lf 106115557187765) (lf 2089211) (lf 3556941843)) (node (lf 18144022470681) (lf 106115624304800) (lf 3326241) (lf 18144022470681)) (node (lf 792726454291169416) (lf 6241755165) (lf 3244381) (lf 792726454291169416)) (node (lf 106114751766673) (lf 131957033566376) (lf 98966247473176) (lf 106114751766673))))) (node (node (node (node (lf 141838207991812) (lf 3959857203) (lf 1639370194458083372) (lf 131951596797976)) (node (lf 3557007381) (lf 12685107357) (lf 16779149532) (lf 3557007381)) (node (lf 35736342732825) (lf 6778626117) (lf 3326245) (lf 35736342732825)) (node (lf 483373) (lf 14832738461) (lf 3277151) (lf 483373))) (node (node (lf 13221666949) (lf 1387137825643986964) (lf 131957436039342) (lf 105563719991326)) (node (lf 711652314142883974) (lf 35738356211759) (lf 1148555360443547838) (lf 711652314142883974)) (node (lf 10805780625) (lf 7315529805) (lf 3522869) (lf 10805780625)) (node (lf 15906250925) (lf 14832836769) (lf 3244399) (lf 15906250925))) (node (node (lf 22541666164741) (lf 855784546461073558) (lf 1007667) (lf 125356405981236)) (node (lf 32437673631771) (lf 106115691372719) (lf 3350935) (lf 32437673631771)) (node (lf 125906229469349) (lf 16040845519) (lf 3522881) (lf 125906229469349)) (node (lf 12819226791) (lf 130307766132901) (lf 3424633) (lf 12819226791))) (node (node (lf 1204243) (lf 9224227824150620029082) (lf 25233981561) (lf 2031736)) (node (lf 8117414157133615890572) (lf 35738356260897) (lf 3178773) (lf 8117414157133615890572)) (node (lf 95668787273862) (lf 22952001606) (lf 3391829) (lf 95668787273862)) (node (lf 35737416572945) (lf 8121032805) (lf 3211649) (lf 35737416572945)))) (node (node (node (lf 9798992004) (lf 11289668611578937106450) (lf 15906676941) (lf 92369446043676)) (node (lf 99516339626131) (lf 106115557073053) (lf 15839494332) (lf 99516339626131)) (node (lf 10625612834976808796184) (lf 647239) (lf 3457321) (lf 10625612834976808796184)) (node (lf 1532079) (lf 8523604059) (lf 3375461) (lf 1532079))) (node (node (lf 4765048839) (lf 103366241173668) (lf 111225898279995991999184976) (lf 136350046027806)) (node (lf 1261025489527668744) (lf 69823350956079) (lf 70927023808577) (lf 1261025489527668744)) (node (lf 29140078370853) (lf 7315628109) (lf 3506487) (lf 29140078370853)) (node (lf 12684992653) (lf 122060287901856) (lf 3375473) (lf 12684992653))) (node (node (lf 84122371432583) (lf 1107989974220062870) (lf 2023651) (lf 105565330604086)) (node (lf 120407194837147) (lf 140200686117039) (lf 3547567) (lf 120407194837147)) (node (lf 1026919682631049348) (lf 1513254010252525584) (lf 3260741) (lf 1026919682631049348)) (node (lf 16040583343) (lf 1062975421309026468) (lf 3539321) (lf 16040583343))) (node (node (lf 10403094675) (lf 33539064504349) (lf 16712122584) (lf 139654083887216)) (node (lf 10551960982613844549646) (lf 11806492703664705601584) (lf 3473689) (lf 10551960982613844549646)) (node (lf 57727112241189) (lf 16644776088) (lf 3359063) (lf 57727112241189)) (node (lf 106114751783081) (lf 8121032745) (lf 100065222246416) (lf 106114751783081)))) (node (node (node (lf 4630618117) (lf 12550856883) (lf 8523751535) (lf 1277980)) (node (lf 702645114753925252) (lf 12685058221) (lf 69827243532351) (lf 702645114753925252)) (node (lf 88521357598865) (lf 745551) (lf 3260715) (lf 88521357598865)) (node (lf 7315267629) (lf 8523603999) (lf 3539301) (lf 7315267629))) (node (node (lf 11208417415) (lf 103366241058964) (lf 111225898279995991730552880) (lf 105564391079976)) (node (lf 1261025489527668744) (lf 69823216705567) (lf 3162371) (lf 1261025489527668744)) (node (lf 55528088969221) (lf 15906611405) (lf 3211583) (lf 55528088969221)) (node (lf 4228259887) (lf 1876069) (lf 3539313) (lf 4228259887))) (node (node (lf 43432789811215) (lf 4228341811) (lf 1859763) (lf 139650191573046)) (node (lf 33537319477269) (lf 140200551866527) (lf 3227913) (lf 33537319477269)) (node (lf 30239321546759) (lf 16174948497) (lf 3244363) (lf 30239321546759)) (node (lf 26941189333009) (lf 6644359207) (lf 3342715) (lf 26941189333009))) (node (node (lf 1220629) (lf 33538661785629) (lf 8523833403) (lf 1220629)) (node (lf 8191210140627843104910) (lf 11806492703664571285536) (lf 3326235) (lf 8191210140627843104910)) (node (lf 10920940892388331929608) (lf 8255168603) (lf 3490135) (lf 10920940892388331929608)) (node (lf 132504104607919) (lf 132506789388457) (lf 85772107743256) (lf 132504104607919)))) (node (node (node (lf 10000343173) (lf 29140480991253) (lf 13503584177088541343790) (lf 139648446742556)) (node (lf 100615985504407) (lf 1564735) (lf 14093889002893577273406) (lf 100615985504407)) (node (lf 12953329823) (lf 14631420108) (lf 3375413) (lf 12953329823)) (node (lf 7315234829) (lf 14966972575) (lf 3178861) (lf 7315234829))) (node (node (lf 1122313) (lf 170428463505458) (lf 1085498367919587504) (lf 139649252048936)) (node (lf 972861642219094152) (lf 96114251527134608856825886) (lf 3252619) (lf 972861642219094152)) (node (lf 10773348927599370608644) (lf 7449731143) (lf 3350935) (lf 10773348927599370608644)) (node (lf 7449600047) (lf 13134568226422340206660) (lf 3539315) (lf 7449600047))) (node (node (lf 927828394321764486) (lf 12819341499) (lf 17114783927) (lf 136352327729216)) (node (lf 85835946946058649289785356) (lf 140200551768223) (lf 3522833) (lf 85835946946058649289785356)) (node (lf 3691307015) (lf 186923151294484) (lf 3178833) (lf 3691307015)) (node (lf 26941055115281) (lf 1612345847780524070) (lf 3408255) (lf 26941055115281))) (node (node (lf 1946361877) (lf 106115557187741) (lf 2056411) (lf 1946361877)) (node (lf 35736342749213) (lf 869299194305052832) (lf 3178789) (lf 35736342749213)) (node (lf 1044931881915957412) (lf 1567303803656044572) (lf 3277149) (lf 1044931881915957412)) (node (lf 132504104607917) (lf 1941613) (lf 100065759117336) (lf 132504104607917))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ce07f82a905e1 0x93a33ac3eb0ca9 0x92a123c24708a2 0xb3c0c8424f8422) (w 0x17642c842c5858a 0x89233bc5b10b23 0x15ba33cc2050106 0x1774294467b8bba)) (q (w 0xaec0a9823c8cfb 0x13fc28a813d0312 0x12dc25e84b9097e 0x19ec2744153800e) (w 0x8fa340c3690cff 0x1784297849f088e 0x15cc2bb84cb099a 0x1336102823e8997))) (q (q (w 0xda2341c5dd0bb5 0x1a161cb84cb8996 0x1a1e32484090c8d 0x302344c44d090d) (w 0xb340c8468b8236 0xecc1ed42c38586 0x1a3e1b686668d1b 0x11f424546918c06)) (q (w 0x15bc2ee85648d27 0x1a5e14686928d2b 0x16e626885b90895 0x122a34cc4af093d) (w 0x10da34dc47d052e 0x16d42ba469d87d6 0x19f428f469f8b3a 0x1a8e2ec85668d43)))) (q (q (q (w 0x1502352c47d0911 0x174c27a45418bba 0x1a9e0a0819089eb 0x642354c4510461) (w 0x80418146ab83f2 0x3ce08880f28d5b 0x89a088c5290479 0x17742d74529840a)) (q (w 0x1abe204848e8b5f 0x156a358c147045d 0x62418c85190b12 0x1ad622e846e8d67) (w 0x10fa35bc20105f5 0x122a35cc4090846 0x9a424546bb851a 0x117c12546bd86f2))) (q (q (w 0x1b060b282468d7f 0xa340a082c505f5 0xf60b2803c8d87 0x122a362c4490785) (w 0x12040c846c78532 0x1b2e0d181908d93 0x123a366c5d90a41 0x1492367c38b0816)) (q (w 0x89c368c56b0b1a 0x164c2da85688da7 0x1b5e1e183630dab 0x91a36cc2990461) (w 0xb540c846db82c2 0x15062a085da85ab 0x11b22b5c58d0ad5 0x4a432146dd88b6))))) (q (q (q (q (w 0x1b861ff848e8dbf 0x171e2a285c90b8d 0x1b9617a86e388ca 0xd8c373c6a30b89) (w 0x1662375c4670dd3 0x117c12646ed8bba 0x146628c81888ddf 0x176a378c45b08dd)) (q (w 0xe2436345af8b5e 0x10340fd84428bb7 0x13442b7836883f7 0x1b6610886d88adf) (w 0x1bce050809b001d 0xa4c18146f58cae 0x17242a246f78242 0x17242b9450d8a1a))) (q (q (w 0x11f425145738bc2 0x14542e084bc8df3 0xa5c0c846fb800e 0x1a9c11946fd850a) (w 0x1bfe2e085568d4f 0x8f2380c2110465 0xa6c0c84703840a 0x4d41e14287850e)) (q (w 0x131626384c48537 0x131e264856706b9 0x8c416981a90321 0x1326108824f0466) (w 0x159e1ae83050791 0x14bc2bbc58d0aed 0x1c1e09a81728e0b 0x85c0c8470987e2)))) (q (q (q (w 0x1c3616082fc8e17 0x902241c4830321 0x133c27947058e0a 0xc0414782c289e7) (w 0x1842387c1130606 0x12f4003471180fe 0x134408844bd897e 0x12fe108822e8223)) (q (w 0x14c2268c4cf0a21 0x14c611e8511899e 0x149a389c0830a51 0xc2433144cf899e) (w 0x1bee37d81888a4f 0xc6228ac5150311 0xa0c0c845578aae 0x1c5630a8283852a))) (q (q (w 0x98622a82610d4d 0x13aa2d9c5b50b65 0x1c22290c5210bb2 0x1fc30b46a783d2) (w 0x1c5e01282308e13 0x1c4238cc1a90461 0x80c11a47118106 0x1c7620883ca8e37)) (q (w 0xd8c38fc6a309d5 0x12e425b80068e43 0x12e62da850e896f 0x143e058867f06d5) (w 0x2c233fc70506d5 0x13b238fc3610e3e 0x1c8e2a284ed8b92 0xaa412147258162)))))) (q (q (q (q (q (w 0x1ca623e84a48e4f 0x126a395c29f0485 0x1774284472d888e 0x1a1615e86848bbb) (w 0x892030c1c900c1 0x1c9417b46a18d42 0xe5c158849e8e4b 0x89c22483c08e5f)) (q (w 0x12241e3822e8e63 0x11bc22684510e67 0x1b404b473588e2 0xbf420882c48e6f) (w 0x1ce623e828d0912 0x122422a81a3045d 0x105c24d473b834e 0x31c06486b28e7b))) (q (q (w 0x3262d78436818f 0x29a2d7c5c90bc1 0x12fa2e4c00b0012 0x8da2f0c2110e2e) (w 0xd820d1c3030346 0x17c238bc3690d2a 0xa3c0c8473f8092 0xe84253427f84fe)) (q (w 0x1d0e34f836a8e83 0x634109814d045d 0xe401d824c831b 0x30c01082328073) (w 0x19dc218403b8126 0xc0c163827e8cef 0x9fc38647458602 0x1d140ff81f70322)))) (q (q (q (w 0x1b5636a83be8e1b 0x16722cdc5af0b35 0x17742cc459d8b6a 0x16be34a835c8b33) (w 0xc022c9c5b50b25 0x115411845b58382 0xb1c0ff81908bbb 0x1a5617e83030582)) (q (w 0xda43a2c67b0b85 0xb040c8474788c6 0x15ce2b983688e93 0x1d2e22f82cb0491) (w 0x1b9e23186e706c1 0x1b2a3a6c4090911 0x8c411b82130386 0x115c11746cb8606))) (q (q (w 0xc040e284a488af 0x1314003474f858a 0xb1c2da8248898b 0xb8e12f82e28b6b) (w 0x92216ac2db05a9 0xb6c25281cb8396 0x9323a8c45f08fa 0x71e108824f038e)) (q (w 0x105c17985410941 0x71c0c845418962 0xf723a9c44d0902 0x71c17147558766) (w 0x1c6411942e3849e 0x2c00480a88e33 0xe5c15885408017 0xac62a485468153))))) (q (q (q (q (w 0xb6412381c901f1 0x151e0e082468393 0xf7a3abc2d5049d 0x15cc39747598766) (w 0x13241714573872e 0xb8e1088231038e 0x1bf2264c45f0ead 0x11623abc2110ea2)) (q (w 0x7ac2f8475b80e2 0xb0c180475d8cca 0xdc124475f823e 0x166e2cd84a08ec3) (w 0x1d8e14882810321 0x1d963b181c50e51 0x151e16385470601 0xbd227dc54909f5))) (q (q (w 0x15323b3c4670b8e 0x153618583190dfe 0x1bfe25784b30cdd 0xf3e2438453079d) (w 0x120c0c882d7094d 0xa3436582fc85af 0x12a422684aa8d97 0x8c0d5814c8953)) (q (w 0xd601a80608047 0x11b2030c45d049d 0xa5c39d41ab88ba 0x130e26180068957) (w 0x1a25dc4bb000d 0x138403540078982 0x1386271806a8983 0x622035c4e500d5)))) (q (q (q (w 0x145c0c444e38a26 0x68628d81a08313 0xc62107c51d041d 0x155418c44e58aa6) (w 0x145e2ac83188a27 0xc6228dc55b0631 0x16ec22543198aba 0x154e2df844a8a3b)) (q (w 0x11ea225c5bd0895 0x175423d45558bae 0x13062ec84c088f7 0x14720d0c5d90341) (w 0x1634278451d8bb2 0x13862c684e089e3 0x137a27cc54909f1 0x152403544df8a92))) (q (q (w 0x138e2e884e280d7 0x1402272c5d109c9 0x174c25d45018ba6 0x144e2e985128977) (w 0x140a26bc5c109ad 0x16ac2d445038b82 0x153e2d5854e8a93 0x622003c5ab000d)) (q (w 0x16ac28b41898b56 0x15662c485628a2f 0x130a2adc5890b01 0x162428d44c38b12) (w 0x14f629f853c8a37 0x141a26ec53f09b9 0x14fc27b45078a7e 0x136629f84d889ef))))))) (q (q (q (q (q (q (w 0x1d9227ec53f09f9 0x4d439842f985f2 0xbde37182f68a7f 0x88a2aec1350789) (w 0x1bea2b1c1350d8a 0x4cc2c0c209040e 0x5322c4c229044a 0x163611987190042)) (q (w 0x158e36685910ac5 0x8fa2d4c2a9047d 0x6c424545ab8a22 0xb5435f45bb8826) (w 0x16fe2e382f08b7b 0x11a22e0c27305ed 0x174604385c78dd2 0x1aca232c5bf08c9))) (q (q (w 0xf041e181970656 0x129c0e782e08b7f 0x1b92170c47d0df2 0x19ca2e9c4b303da) (w 0x51411945d58dc6 0x59400745d78422 0x16ee2dd84868bb3 0xaa410286a10999)) (q (w 0xbe416783008ce7 0x7f43a442cf8ec6 0x7f618182fd03ea 0x7d417cc2c70601) (w 0xbf20fec1fd0ec6 0x14340b942cf859e 0x1afe012822e8d43 0x70c0c8818d0426)))) (q (q (q (w 0x1b2c18182fd0956 0x8dc01180e6831b 0xcdc0d684128047 0x1144244848b045e) (w 0x1a8c1b140e7889a 0x122c0d386c88d8b 0x56c37d41a7891e 0x11f425346c982aa)) (q (w 0x636146818c8dc7 0x8c401281ad0299 0x123c2458455045e 0x1ba60ac87548dcb) (w 0x101e28d85a3080d 0xd8a37dc20d047d 0xde4370473180ee 0x195c16886248dc3))) (q (q (w 0xb2416586308e77 0x1e4058473b8e76 0x122419b84128e93 0x1d9609682348827) (w 0x9021dec3bd0871 0xb4417f476982ae 0xecc20b83da8ed7 0xade15b849e8edb)) (q (w 0x14ea3b7c0430169 0x14ee12882bf0312 0x12723b8c29f05fd 0x10120dbc1b70372) (w 0x8f23b9c4e50b3e 0x65c2024775856a 0x1dd610587748eef 0x1b8a3bcc2110461))))) (q (q (q (q (w 0x4b438d42dd85ba 0x6e40da87548e37 0x11c04080b68373 0xf042c985ca8ef7) (w 0xf6a3bec3b308d2 0x1de23bfc33d0682 0x13cc2e74781851a 0x1e1614f823c8f07)) (q (w 0xf123c3c28d097d 0x1a621e2c329065e 0xefa34cc2a508ee 0x9b406f4789865e) (w 0x1e2e1ff848684db 0x5323c6c029001d 0x640ba478f881a 0x13bc25c81768f23))) (q (q (w 0x131e19184c689df 0x1be23c9c4770939 0x103435244218842 0x80c1184795852e) (w 0x7540ee85188f2f 0x1e6e14c82368f33 0x1e543cec2d5094d 0x1514178479f88fa)) (q (w 0x1c8c05b44ed89da 0x151623f831e816f 0xfa4374833f07bd 0x532391c1590766) (w 0xbd23d0c4bf0bc2 0x1dec25e40b7816e 0x14223b7c76f0e92 0x143417641118222)))) (q (q (q (w 0xa64367450d82ee 0x7fc0fb81908d9f 0x7fe3ca82c483ef 0x8c23bdc0e1012d) (w 0xb7c25246bf8d7e 0x1d5c3d047a38846 0x12240d684be8f4b 0x6b623e87570f4a)) (q (w 0x8ba3d2c45b08d5 0x114424486bf0f1e 0x57411e478f889a 0x58412447a7854e) (w 0xc24040835e8f53 0x1eae03a835886bf 0x68a3d6c51d0bbd 0x1ca20d1c2c50512))) (q (q (w 0x1024243428988be 0x1ec61b686b48f5f 0x151e2a3876305f9 0xb3a3d9c09f0592) (w 0xbe2167c2cb08be 0x1a54140876303ee 0x1ede1b686f08f6b 0xa3e147874f04fd)) (q (w 0x13c08b809d0181 0x30620b84a0809f 0xc2a08bc78f01cd 0x11b23a7c4b70a96) (w 0x73c0e5478f87ea 0x1ee6052800e8397 0x1d8403047bb8146 0x122a3b0c21108ba)))))) (q (q (q (q (q (w 0x59a3dec47d0eae 0x1a7c1ed4037806e 0x1a243c7436786ce 0x71413f43db8812) (w 0x44c16882fd0952 0x116c37141138e1e 0x129c0e58482838b 0xdaa0e5c2d50952)) (q (w 0xe5c38b44838cf6 0x1a7e0d383028d13 0x7f236ac6d506c5 0x1dc38c41fd8256) (w 0xecc1f283c08e1f 0x1f061b883608f7f 0xdac3a2c74508cd 0x119c33e85c28f87))) (q (q (w 0xf8c23647c5847e 0x1f2603f850e8f8f 0x12a23e5c6d10449 0x120c2e147cd8846) (w 0x1f3e2e184688907 0xd5c1d647d18cf6 0x1f4e0a3823686af 0x8923eac351063d)) (q (w 0xa4c24747d7810e 0x1f6e3e8836a8fb3 0x12223eec5c508d1 0x1f7e208847d0522) (w 0x15e23f0c47d0bb5 0xb7c3a045ab8b56 0x176a3f1c45b08fa 0x4a405e47e588aa)))) (q (q (q (w 0x147c11240bd86da 0xdb423847e78b72 0x1f1622387c48fd3 0xbc23f5c3790d25) (w 0x2c23f6c2a90206 0x11f43d747218e42 0xfce1f984688fdf 0x1f723f8c1290d95)) (q (w 0x1f2c1b147dd8d46 0xe8e08d83a28f97 0x9023f9c1590481 0x9a433c47f58a22) (w 0x1fe60ac82428fef 0xe042dd47fb8a22 0x1ffe0f484368ffb 0x1e5a400c2990d5d))) (q (q (w 0xde43c5479780ee 0xb2c123478b877e 0x51c04682329007 0xe761ce8420900b) (w 0x2c2210c1470e01 0x84c11748078106 0x7bc3554809828e 0xcbc1b883188d57)) (q (w 0xad415d86b29017 0x18543638642901b 0x52a407c07f0106 0xf240d4814b8052) (w 0xa6430a41a98796 0x1dae08f876a9023 0x204e03e80890989 0x642144c2d50511))))) (q (q (q (q (w 0x121c0d8825f84be 0x27c02f41b18916 0xce01a82470066 0x7e012801f02f9) (w 0xda201ac5810449 0x1da409e405f8e8a 0x146428a84c30a06 0x7441a484268a07)) (q (w 0xa3c22a85b483a3 0x117c16582fd04fe 0x904017836a84ff 0x173c2e185110cf6) (w 0x142433e8240851f 0x14bc2bb83688693 0x11ee28d847a8b6b 0x11a23a2c39700bd))) (q (q (w 0x1c5a3b4c0b10f06 0x1d6a3c1c07706f2 0x13b4058426584ca 0x7e0d2801e89db) (w 0x2de02481e7016d 0x175a0d2c70f06c1 0x12bc3a2470f8126 0x59403980a68e8b)) (q (w 0x1d6e1cb836880e7 0xda240ac7dd06c1 0xdb423747058e0a 0x46608c82fc902f) (w 0x11b22cdc59b07b9 0xcd4186481987f6 0x9f613e8808866b 0x206e05080510175)))) (q (q (q (w 0x122a40ec29305f9 0xd141d8481f8712 0x20863688360868b 0x1b82411c0530185) (w 0xa4186482584d2 0xc36206848e8053 0x102e20583550885 0x1db23acc3e70eb1)) (q (w 0xf9c3be43e587ca 0x1df622f879e8edb 0x2da13fc12104fd 0x117c0e540b78216) (w 0x85610a88048397 0x131a374c3e90dd1 0x5043c344c7864a 0x24006877a8f3f))) (q (q (w 0xa6e1d9829a8ef7 0x180a400c3891001 0x8143fa48058e7e 0x4440b947f582b2) (w 0x5641f481b9037e 0x8141a441118dd2 0x10b43bb434982b2 0x165c1e183c10656)) (q (w 0x167c1a481730fea 0xecc0ac83e909c6 0x1ba409a82050222 0xd2623c85528223) (w 0x4441a4832b0ee5 0xf0c1e0842d032e 0x1ba439187f50b2e 0xecc0ac83e902e6)))))))) (q (q (q (q (q (q (q (w 0x1454201841e8693 0x4ec113442d8b4e 0x138e368822888f3 0x12241bc826906c2) (w 0xe2430a4553890e 0x11fc1c186c68b3f 0xf2c19980288b4f 0xa620483db0792)) (q (w 0xeaa199c3fb0355 0x117c16e436f86de 0xf6e34080b085bb 0x1a0623e845f08b1) (w 0x1b462068297091d 0x1c8e1c08385063d 0x209e28985850731 0x22a414c20d0481))) (q (q (w 0x4fa045c4b709ce 0x1f441b444e7832a 0xd161a283aa8fa3 0xe1e1aa83870759) (w 0x101a168c2d10e81 0x65e2178437032e 0x3940e681af04bd 0x38e07a80f301c6)) (q (w 0x1aca064c0c90941 0xf0c1e0832b0806 0x11d41c7849a81e7 0x6be1c8836881eb) (w 0x1aca0e6c7c50939 0x121a12fc38f0726 0x2d2217c5bb0822 0xcac202449b8206)))) (q (q (q (w 0x4d41d9829b0782 0x9340b081908537 0x1d0622684550902 0x14123e2c4b709a5) (w 0x1282415c13d0986 0xdcc23d482d8726 0xdce351851d06c2 0xc6223dc07f07b5)) (q (w 0x11241ee482f898a 0x60c010817e9063 0x20ce22a84868043 0x88c11280191055) (w 0x20d608183da9057 0x63e0c5818f0539 0x91c2de81610e15 0x1c2e13987d68b7b))) (q (q (w 0x2052381c1590e05 0x13cc05947d78106 0x20e61c68368906f 0x88c15a819d0221) (w 0x19f436682050e06 0x16441e085090dda 0xfa41d981350a16 0x92401b824a8223)) (q (w 0x14263968224806f 0x12a396c09f048d 0xc441b547c58f8a 0x1fee3fd85ce9077) (w 0xaac2e785110485 0x1c41ac483d82b2 0x1c1c2cc875486b3 0x1c1e09682288b33))))) (q (q (q (q (w 0x4de09b83090785 0x20fe0ad83110eb1 0xdaa420c29f0951 0xbc2624843805a) (w 0x96612c80ca908b 0x1462423c3250871 0xc02424c2af054a 0xe243ec484b8592)) (q (w 0x13942bd837e8fb3 0x213e0178176909b 0xcee1a0833b086d 0x214617b82751091) (w 0x10c4263840304bd 0xa941578499086e 0x10de1d082dc854b 0xbba263c1030ed1))) (q (q (w 0x214e3b380d781ae 0xbda42ac31706fd 0x5cc056813f0332 0x1d3c1ae485782ee) (w 0x1a7421883271016 0x1314282885707b2 0xdac19d83110986 0x1a8c2e784d106d2)) (q (w 0x2042e1867b0b8a 0x16cc25981e900f2 0x1312193c4690b96 0xdc41ae469d9076) (w 0x21662a883190616 0x20b23e1c3110f85 0x94c177482d9092 0xefa42dc20f04ae)))) (q (q (q (w 0x155c183835d1016 0xda41b5833d06ee 0x19ec2e285910d46 0x216c2dc84690b86) (w 0xac434e84c3097a 0x11a42e1867b0b9e 0xecc3e180790102 0xc1c3c4835c877f)) (q (w 0x186c3f086fe8f13 0x1d6419f841e8dff 0x1ddc3b6816b0eaa 0x6e60dc85a50b5a) (w 0x146418c838f0d31 0x1db40b58755083a 0x130c2d281b90eee 0x20fc0ea81dd0d3a))) (q (q (w 0x1a0c376867b02d7 0x1e2403c80810b86 0x171435185910766 0x107c1ee41b988d2) (w 0x1f0419e884c867f 0xca433d836906d6 0x1714351836306c2 0xda220ec4690b86)) (q (w 0x41c3b446998efe 0x13220ec41d0eb3 0x1a642ab47778216 0x1a66376867b097a) (w 0x13242ec4b30dfd 0x18fa42fc31909b2 0xb7430f4861886e 0x218e257879b0c26)))))) (q (q (q (q (q (w 0x4b4431879b0c19 0x83c0c384050eda 0x15bc1c683770b72 0x1694261842b00ee) (w 0xefc34c81af0d3a 0x1bb441f807900fe 0x16443c4841d0102 0x86c1d985c50d46)) (q (w 0x6e423485c30cf6 0x5aa0c3c41d0856 0x61c42e83bf03d2 0x1a8c10d83b30f12) (w 0x1bb433d85c50b22 0x1fc23485c30d06 0x5ae20e80790102 0x13141b58043109d))) (q (q (w 0x6e62c38398830f 0x8e14c83890045 0x45431f87450c41 0xa641c480230d26) (w 0x1fc3078077076e 0x5ae0b583bf883a 0x20ba20ec30706b9 0x210c2b7c1591052)) (q (w 0x2cc3e083290612 0x13cc288836106c6 0xcf42e286a30b9e 0x170c33d836906d6) (w 0x4c43b6474588d2 0xa9c155842d0a2a 0x1fec37484bd0542 0x1e42e186ed107e)))) (q (q (q (w 0xdac19e87450102 0x11a42e1867b06d2 0x5ae0b583bf085b 0x19821dfc28d1021) (w 0x20463278627086e 0x184a12bc257041d 0x9404b484f8bb6 0x1944012c7810f0e)) (q (w 0x15ec32c837f01a6 0x19c1b5833d09ca 0x2ac1b087c10d32 0x20fc3e8867b02d6) (w 0x1e2409b85c30dda 0x171435185910766 0x1f8432b406788d2 0xe3c1df87790c26))) (q (q (w 0x1dc03f80790d32 0x20fc09b878900ce 0x1644351816b0766 0x11a42e186ed0b8a) (w 0xcf427240678fa2 0x1f041bf84830af6 0x1a8c1b083630652 0xbc0ba41378b8a)) (q (w 0x15ee021836b0907 0x82c29b81af057d 0x12ec0df84990632 0x1ba434e87890482) (w 0xecc0ac883f0ff6 0x164435185cf0a22 0xdac19e86ed0b8a 0x11a42e1867b06d2))))) (q (q (q (q (w 0x19c3a280790102 0xa34372406782d6 0xedc1b083790a6f 0x18dc23485c50d46) (w 0x1e0234cc16b00ce 0x18dc31a869900ee 0x138234cc06702d6 0x414080825984b2)) (q (w 0x131402686fb041a 0x210c18c84f709b2 0x2cc3e083290612 0xcf41b083630162) (w 0xdba080c36906d6 0xe343a2c1250712 0xda4080807f0c1e 0x13cc351867b0d32))) (q (q (w 0x17142e185cd0a22 0x19c31b84690b9e 0x19e055846102d6 0x19ba0b5c4ad032d) (w 0xc0a34cc66d1002 0x11c2a647fb851a 0xca41b580b3067a 0x19c1b083630f82)) (q (w 0x171435185cf09e6 0x1f4423485c30cf6 0x1314273857a9003 0x12720c3c507030e) (w 0x5d4431c47707b2 0x1414273879905d2 0x66424b82ee90cb 0x216c1eb813f0b72)))) (q (q (q (w 0x1414432817702f2 0xc4409fc6830986 0x219633d836b016a 0xbc41ea82530b71) (w 0x1e6442484770f26 0x16e21eac68303ba 0x216c433c49707ae 0x14141ea876710ae)) (q (w 0x219402180ad0986 0xa6434940ad895e 0x21a630a866110cb 0xa8c178825501d5) (w 0x1660ea879900b2 0x2162075c2a90ff1 0x2b20eac399062a 0x19ec1b584f30562))) (q (q (w 0x173c268808100f2 0x1a8c0ea84690b86 0x162c1b5833d0b8a 0x19ec0408079030e) (w 0x11a42e784d10b86 0x95641e8468815b 0xcf432c80ad03aa 0x61c2c587d106d6)) (q (w 0x19ec400808100f2 0x19c2e784d10b86 0x11a42e286a30436 0x14cc18884b683ab) (w 0x18541c488688547 0x1a6634c861e8a67 0x1bfc34c877d0ca1 0xf5c2aa85b88dff))))))) (q (q (q (q (q (q (w 0x215c42d825110d3 0x1bfc02c82f70ece 0x6bc03f84fb0562 0x40c3b784db0092) (w 0x130c28284d1030e 0x19ec1b58043064e 0x86c03c80810b86 0x11a42e784f30936)) (q (w 0x7541cb853301d6 0xe342e7851100ce 0xdac19e880100fe 0x1f4423485c30cf6) (w 0x1663a286188093 0x75614687790ca1 0x1344147871b0af5 0x136e2e1867b0b9e))) (q (q (w 0x90c12084991061 0x14440eac1d502b2 0xcf41b883990dda 0x19ec0c3858b06d6) (w 0x11a42e784d10b86 0x20403c80770436 0xc540ea83988a0b 0xcf437685110616)) (q (w 0x61c2c5855106d6 0x173c26885c30cf6 0x1714351835d0436 0x1e403b850508d2) (w 0x1a5c32b41d58102 0x107c0f081728a0b 0x146411a83dd025a 0xae415982030892)))) (q (q (q (w 0x130c0ac87f90482 0xa343bc850509b6 0x61c2d686ed0a22 0x19ec10d85cf09a2) (w 0x1dc1bc84690b86 0x184a26dc0790102 0xa343bc85050712 0x5d427381768a67)) (q (w 0x9e43b281a089cf 0xf7420f81e1051a 0xacc10184490a32 0x1fe426182410572) (w 0xcb4299831102b2 0x144418582a30656 0x16b42a8836b0dda 0x13442e1867b030e))) (q (q (w 0xd74172821b0b9e 0x136c23485c50d46 0x1fc03b81d5072e 0x20403c836b067a) (w 0x61e23485c30cf6 0x1220d0c1bf057d 0x19c3e88801030e 0x19e00a874e8093)) (q (w 0x2cc19e80150a99 0xda43e0818786d6 0x6fe1b083630652 0x7360e683d90485) (w 0xc62024c0490c71 0x1b2435341d58d3a 0x9e6428876683c3 0x190431184370c99))))) (q (q (q (q (w 0x9ec0c485348547 0x1f0433d81868313 0x9ee1b083630652 0x8a409b80db0ed1) (w 0xd842678645026a 0x13cc2e286a304f6 0x12423485c30b9e 0xecc3c4427b8fa2)) (q (w 0x6bc1c782a28573 0xdac19e82b903aa 0x19ec2e285910d46 0x20c03c84690b86) (w 0x1d1432141af885a 0xe340558461035e 0x2b40d7c0830e22 0xc9c34340ad8106))) (q (q (w 0xe5c326847d090e 0x6bc3888389015a 0x4541b740ad8106 0xc9e1c686230573) (w 0xc9c34384b30fd9 0x11f4349848704d2 0xe2405682550c9a 0x1c4415880ab08c2)) (q (w 0x11a42e78083035e 0x12404187d10c86 0x9ec388874504f6 0xe3423080ab0092) (w 0x11c05940ad8fa2 0x173c27980ad0102 0xf640b5404788d2 0x4e411440ad82ea)))) (q (q (q (w 0xb43bb413984e2 0xdac059876902d7 0xe4c43041af89b2 0x40431a81af0632) (w 0x13cc28885cd0612 0xca42e1867b0b9e 0x1f443e0836106c6 0x188423485c50d46)) (q (w 0x18cc0418637098e 0x13cc0df80470092 0x20c2e1867b0b9e 0x171435180470c66) (w 0x4da13dc04908d2 0x1da4016804d020a 0xc6426c836b0166 0x19ec2e784f30726))) (q (q (w 0x1f041b083290b86 0x1a8c04183630612 0x1b8a082c4690b8a 0xcb622f83278596) (w 0x40431a81050c7e 0x173c27985110b9a 0x18cc04185c30cf6 0x12423485c50d46)) (q (w 0x9ec3e8838d008e 0x19ec2e784f3037e 0x11c31980830b86 0x12423485c50d46) (w 0x182c3f085f68093 0xc3c18c427b8bfa 0x10dc334441f898a 0x1b62216c6510c52)))))) (q (q (q (q (q (w 0x1fbc32444db8122 0x5d228cc64d0c8e 0x740ba453387ae 0x19e03381590e9e) (w 0xd3a29ac1290ff5 0x2b60bc80ad03d6 0x844126844d0d75 0x200c32045518a0a)) (q (w 0x193a2a8c5510c9a 0x1aca2bdc61509b6 0x195a2d6c30f02aa 0x1862353c61f09b6) (w 0x1bfe23e87ef0d8e 0x6422bdc57b0c01 0x92c163c2c1058e 0xdec1be882e8e37))) (q (q (w 0x4c3c84765810a 0x4c00c81788edf 0x1dde23e884e8033 0x17b2031c0630095) (w 0x182a2f6c11b024e 0x1fc42ff46a78d4e 0x75c28a47918f02 0x4bc138822883af)) (q (w 0xade23b82b68fc3 0x14fc114819d0809 0x1a5433547ed826a 0x115438d46958ca6) (w 0x10442458655089a 0x123c09486950d5e 0x157441285628d2b 0x1ed4335455d86ba)))) (q (q (q (w 0x113438d45638ca6 0x186c20487af1066 0x1a5414982910c26 0x54a34ac1290ac6) (w 0x54e09a8205025e 0x17fa2bdc57b0c85 0x10ca400c5fd0f02 0x6f60ec8177037a)) (q (w 0x194c33684370c55 0x15fc2a7830a83b3 0x19a2219c32906fe 0x193a21bc6630fde) (w 0x75a2a7c6130526 0xe2430c41d783be 0x200e1c4861683bf 0x75c0da87c502e9))) (q (q (w 0x8c20dac4bd0a2a 0x2152412c2110eae 0x6d40b948318626 0xca43a741b58d92) (w 0x16e23a7c36106c6 0x197211ec23d04b6 0x196a12dc65b0fde 0x96c33045638ac6)) (q (w 0x1c3212dc5190d76 0x187c32b866f0242 0xb5437141218c16 0x121c32a841108be) (w 0x1e62386c47d0f5e 0x3fc176884f840e 0xdfc14f82730e16 0x145c22f857f0dc6))))) (q (q (q (q (w 0x1c340ec86530a36 0xe341b5833d06f2 0x19ec2e784cf0562 0xd8419487c10b86) (w 0x11a42e286a306c6 0x194c16e862a90a3 0x1c1c1e748558e1a 0xf3e20486af04d2)) (q (w 0xc14428866d0cde 0x133c1b0836306f2 0x11a42e286a30b9e 0x10f4143848e8e0f) (w 0x48c37c83ad0846 0x19ac30c81df08be 0x200a0efc6050ca6 0xe340ef870d010e))) (q (q (w 0xb74328443d810e 0x10f438342dd8c52 0x151221ec0490fa2 0xeb4243885186a2) (w 0x10241c48123070e 0x182c336866f0c3e 0x1243838087087a 0x20c21c3c7d1071a)) (q (w 0x1dcc13985a30ab6 0x1f8411483c5080a 0x4d41b0853f0f82 0x10f608d860c880b) (w 0x120e1b5802d0905 0xe541c883191026 0x4d41c6830705ba 0x1644351855c8b47)))) (q (q (q (w 0x173c26885c50b46 0x157623485c30cf6 0x17143518591080a 0x1f4423485cf099e) (w 0xbba1c3c3870cd2 0xdfc139870b109e 0x146c28b88490afe 0xd8c3f083290b47)) (q (w 0x2242a6470786c2 0xbc40f3810c8ee7 0x4bc110884905de 0x1ebc42883ac821b) (w 0x10f2110c6631006 0x180c11082f18246 0x10f63b983210443 0x15143d74773810e))) (q (q (w 0xd5c1d685f306a2 0x12411045458bda 0x213419087d1071a 0xe5c1c6877306ba) (w 0xe4c2578707010e 0x1a8c1c387d1071e 0x173c15884cf0b8a 0x886332804908d2)) (q (w 0x107618c83c50839 0x120c044807d098a 0xe4c1108135080a 0x13443e88387071e) (w 0x164435185cf099e 0x11a42e1867b0b8a 0x158c094865a8443 0xc141c3c3cf0c0a))))))))) (q (q (q (q (q (q (q (q (w 0x19ac386866e879f 0xd8c1bc83cf080b 0x10da1e7c38d06c2 0x186a21bc0871006) (w 0x19bc32e865504fe 0x1c340ef427f8c0e 0x486090866083bf 0xf3c043843704fd)) (q (w 0x18b409487b284ff 0xe1c303865d0caa 0xce01980f8870f 0xd8c1bc8305070d) (w 0xa4c35740f986c2 0xe1e313862b0c1a 0xeb43d7835510a1 0x17da1aac11b0ac6))) (q (q (w 0xd5430083cf8e8a 0x10f41ae4355870e 0xd56043835506f2 0x186c04f83890d29) (w 0x181c32e86550c5a 0xe4c07c808706aa 0xe3413f8397071e 0x1fb425e85a081f3)) (q (w 0x89c1e283090412 0x9fe09a836106c6 0x9fc043855d0241 0x3e433d81350906) (w 0x1f442e184d10442 0x1714351859108c2 0x12423485cf099e 0xe3c1c9841c8243)))) (q (q (q (w 0x120c13f88130242 0x118411080f9026a 0x133c26887d10092 0x17142c886a30b9e) (w 0x3e623485c30cf6 0x17041cc80e905dd 0x161442685a304e6 0x1f043f083290a26)) (q (w 0x7a419d836106c6 0xcac21c41218966 0xcec110c54d0646 0x211a13fc3910112) (w 0xd741aac84d065e 0x21c19d839104fe 0xcec1b8835484ff 0x7a413f842c86ab))) (q (q (w 0x101c13882ee870f 0x1ffc21c84990656 0x120a20ec1e90676 0x146c27e8813021a) (w 0xe3c20e83230632 0x9fc1aa838706ba 0x12cc19d8121010e 0xac43e8804903d2)) (q (w 0x1a8c2e784cf09a2 0x16cc2e1867b0b8a 0x43607c84690b96 0x48611481330a99) (w 0x182c33081290d3d 0x9dc35981b30d26 0x2134090826904de 0x4861948379072a))))) (q (q (q (q (w 0x82410386c907b9 0x894099812f0892 0x12a413484150452 0x7f4019427f8d26) (w 0x209c094809f0672 0x9fc30586570c62 0x4841c688110e76 0xce19483790dda)) (q (w 0xca090c21d0b71 0xce1b083630f82 0x153c30983890d25 0x9fe371845f043b) (w 0x182c30f81291039 0x9fe408873b04fe 0xb2c16a859f085d 0x87423e845f0dc6))) (q (q (w 0x153410ec3210cd2 0xe3413f83950722 0x213219cc089010e 0xe541c8835d043a) (w 0xcc043827f0672 0x1f44024842b071a 0x1a8c2e784cf0b86 0x43407c84690b8a)) (q (w 0xd2c20b81968067 0x189c08d8197875a 0xe3c1cb838d0c02 0xe340cb421d8726) (w 0x65e0948393071e 0x65c2fc811f06dd 0xca410e8397071a 0x11841b0836306f2)))) (q (q (q (w 0x16cc2e286a30092 0x1f4408684690b96 0x65e07c8033095a 0x2241c9838f0a99) (w 0xc04164860c843b 0x194413fc1290dee 0xc8c195843903a6 0x8760438397043a)) (q (w 0x3941a980cf063d 0x153c30985ef075a 0x74c0f5827f0c4a 0xde442683550642) (w 0xf3c094821d06ba 0x65c03b80870cb2 0x1a8c1c6804908c2 0x11a42e585b30b8a))) (q (q (w 0xe4c1c78397021a 0x3e401984ad0fa2 0x202c10484c48067 0xd8c29f82270612) (w 0xdaa067c13506c2 0x33e067810d867a 0x16e420182070369 0xc641d9876d06ee)) (q (w 0x224183836b067a 0x1644067881300fa 0x120c26785c50d46 0x13442e1867b026a) (w 0xdfa0cbc4690b9e 0xd740dac3c506e2 0x21c4098583032e 0xcc09a8483019e)))))) (q (q (q (q (q (w 0x13443e8804901f2 0x164435185cf099e 0x11a42e1867b0b8a 0x11a43fa85ce8067) (w 0x43418c40338066 0x5641f040cf9026 0xe64431836a81f3 0x1a0c33d82eb01fe)) (q (w 0x198437986ee832f 0x19020f5c64f0c02 0x154437a874b0a0a 0x19120f5c1eb0c06) (w 0x118432c836f0a6a 0x3ec0cb817903a6 0xde41c6837f01be 0x145c2bf85130b0a))) (q (q (w 0x974129817502f2 0x5400b820f04ae 0x152c1858003003a 0x13e4268851b09ca) (w 0xd8c19487c10b9e 0x11a42e286a306c2 0x1f4437684490efe 0x138206fc7cf0066)) (q (w 0x31c1364197818a 0x5e40aa81dd0f32 0x7400a801702ea 0xe6407f8197098a) (w 0x144c18c884d0b0a 0xd5200bc3290a36 0x1bfc42a885d03d2 0x83e1bc838d0d4e)))) (q (q (q (w 0x1b443d787530cad 0x5a10ec70d080a 0x42413c4017821a 0x1532129c4af03ce) (w 0x21243c942578652 0xdac0ee879907b2 0x7400a817902ea 0x1a0c257851b04ae)) (q (w 0x173c26885c30cf6 0xca43e8839308d2 0x13e426885cd002e 0x37c2e1867b0b9e) (w 0xd841b187d10f82 0x5e23485c50d46 0x6000810d0a99 0x193432083270c85))) (q (q (w 0x84435d864e83bb 0x7ac22a845103ba 0x7400a817502a2 0xe640cb84c50022) (w 0x113412541dd871a 0x121c164809f1066 0x190434386230c86 0x95c1b041eb8bfa)) (q (w 0x171435183630f82 0x11cc35d425d88d2 0x14cc32c81eb0b72 0x7400a836b015a) (w 0x15842e585b304ba 0x144c2c281dd072e 0xca40008319109a 0xd841bc85c30cf6))))) (q (q (q (q (w 0x171435183630f82 0x11a42e685cf09a2 0xd841948001002e 0x171435183630f82) (w 0x11a42e1867b01be 0x43402487d10066 0x1f4423485c30cf6 0xd5414f8852802f)) (q (w 0x117c0f484b30dc6 0xe3432686410a32 0x20ec3b240ad86f2 0x1a6206fc84d00f6) (w 0xdf406f41dd83be 0xdc41bc838d03ba 0xdf41aa41dd872a 0x7a425980df03d7))) (q (q (w 0x170c33d839503ba 0x172c2d980ad06e2 0x37e23485cf0562 0x195c318809f0439) (w 0x7760ec870d0c16 0x36606e80d905ed 0x7740f484b3041e 0xac41c680ad01be)) (q (w 0x11a42e585b30b9e 0xe7418f40ad86f2 0x14643248381070a 0x67420340dd8c9a) (w 0x1ffc17784310646 0x105406e81e90966 0x117c25384a3053e 0x376326864108fa)))) (q (q (q (w 0xe441ca8001105d 0x67600d854c81bf 0x19a40eec8250ca1 0xe541c880dd00ee) (w 0x16cc2e782b1071a 0x1a8c056835d0b96 0xa8a056c4690b8a 0x2b4334807703ba)) (q (w 0x19041968642815b 0x209433040dd8c9a 0x2b406e87910c9e 0x882056c077071a) (w 0x3641aa40198032 0x660f4801906ba 0x199206cc12d0905 0x1ec26182530a8a))) (q (q (w 0x8cc09684830c2e 0x173c268807709b6 0x84423485c30cf6 0x83e22983c883bb) (w 0x77600d81dd0c05 0x12c09f83d502f1 0x130c269825306d6 0x1ec0968483096e)) (q (w 0xac403b86170466 0x134410884af0cf6 0xe2423485c30b9e 0x674190838d03ba) (w 0xe5c1c783930036 0x1ec3b2404b8ca2 0x4b42418617027f 0x84403b84db0466))))))) (q (q (q (q (q (q (w 0xbdc0f385e8833b 0x1abc07d811d04d2 0x17e4302860706de 0x173c2688461033a) (w 0xd741bc85c30cf6 0xe3423485c50d46 0xe4c1cb804b0ca2 0x6432280ad095e)) (q (w 0x1a8c2e784d1095e 0x11a42e585b30b8a 0x660568393071e 0x1dc32287910cb1) (w 0xcc3e880490032 0x36c3b34017802e 0x37c10681968033 0x2b624b85b88097))) (q (q (w 0x11a42e7851101d5 0x12c001806681bf 0x13441ca8001109a 0x17342e1867b0b9e) (w 0xd841b183290f82 0x12e23485c50d46 0x19e19e834101f1 0x2b437d40eb904e)) (q (w 0x540ba40ad841a 0x56441484c5003a 0x19ec0008319032f 0x134428880eb0726) (w 0x1f042e186ed0b9e 0x1a8c1b083630652 0x602584690b8a 0x12e30587f10cc1)))) (q (q (q (w 0xa3409481a305f9 0x191402586590c06 0x403b839701be 0xb601684e681bf) (w 0xb41b540eb82ae 0xb628084bb02ae 0x216428380eb032d 0x134428880eb862a)) (q (w 0x11a42e286a30b9e 0x1e1425441978036 0x3e41ef84150892 0x65c1b540f982b2) (w 0x170c33d80330fa2 0x564414419788d2 0xe642c2802d033b 0x144401987d1032e))) (q (q (w 0x170c33d85cf09a2 0x1bb4033801b08d2 0x37c00084690b86 0x1243e88033002e) (w 0x12cc0f58826805b 0xcfa033c37103d2 0x9041218449054e 0x161c2a4806702b2)) (q (w 0x173c288833d0732 0x172c2d985c30dda 0xd741b5837108d2 0x19ec06f85c50d46) (w 0x5c01684690b86 0x95402487d10066 0x12c326402d802e 0x1c07581b88097))))) (q (q (q (q (w 0x6c0ac83111052 0x12c376838d01f2 0xcf407c400780ee 0x1bb41c6804b000e) (w 0x6f415f400780ee 0x162c10580130a7a 0x904045832f064a 0x1d9441383990486)) (q (w 0x3e4414883b067a 0xde41b8825b02b2 0x12c003847d06ba 0x173c2688511071a) (w 0x1bb433d85c50d46 0x11a42e585b30b86 0x403b802d01be 0x11c3e88033002e))) (q (q (w 0x1dd40eb400782d2 0x4e25e87c502e2 0xa3411a82030fe5 0x4c0b9812d0cb2) (w 0x139c0038077005a 0x19ec41d84b709fe 0x56428888290b86 0x1f4401980010036)) (q (w 0x11a42e784d1008e 0xcc3228169002e 0x4fc045401b82d2 0x20ec00d835d0ede) (w 0x1c1c981591052 0x11c01987d10002 0x1a8c2e784d10a22 0x11a42e1867b0b8a)))) (q (q (q (w 0x8f2000c169002e 0x47c2fc40078416 0x20fc25e40178252 0x372016c5570037) (w 0x5e2033c57b0f22 0x16fc0cf834d00c6 0x16c098876d01e6 0x11dc3aa81550b5a)) (q (w 0xecc087851d092a 0x135c26e84fd0abe 0xe3c2ab831909ca 0xdac19e8067072e) (w 0xd8403b807b00d2 0x1a8c2c8867b0dda 0x17142e184d109be 0xcc00284690b9e))) (q (q (w 0x5a43e8838d008e 0x1600083070612 0x16e15187911021 0x16c1ca83910059) (w 0xe3c1c9802c80b7 0xc24183800500b6 0x5a402380330fa2 0x1dc2e186ed0002)) (q (w 0x11a42e286a306c2 0x11a42e286a306ba 0x1c0d08242800b 0x1bb41d986e902b2) (w 0xfcc2e785110b86 0xe541c88556800f 0x6c1838539000e 0xd74184819d0dda)))))) (q (q (q (q (q (w 0x14442e185c50d46 0x1400083f30b9e 0xaec12f40078fa2 0x120c10582430262) (w 0x155c25e828f02ae 0x674003838f0726 0x19ec1ae8309060e 0x170c28884d10d46)) (q (w 0x141f985cf0b8a 0x1912002c0010fa2 0xcc1db86590a6e 0x141bc800102d2) (w 0x1e03d801a800b 0xd842e186ed0eee 0xc1c1ca85570612 0x11a42e286a306ba))) (q (q (w 0x6e3e883910002 0xb610887190395 0x1dc3e8838d0036 0x11a42e286a306c2) (w 0x8cc06c84bc8037 0x195c353821100f6 0xe541c885570036 0x13443e88047085a)) (q (w 0x1dc2e1867b0b9e 0xd74183830906c2 0x5a423485c50d46 0x5a401986450002) (w 0x8e08a80228037 0x17e401180070bed 0x170c37683b70bfa 0xe4c2ab83970612)))) (q (q (q (w 0x6c1c7835d060e 0x1714351836100ee 0x1f44019800108d2 0x185a003c169008e) (w 0x4b424184bd00f6 0x194410884db0466 0x170c33d85cf09a2 0xc1c1c985570612)) (q (w 0x1dc00d838f06ba 0x11a42e286a306c2 0x191400387d10002 0x1e72003c1690066) (w 0x6e23e869b08be 0x16e19e83410d19 0xde4328801b0cd1 0x19143e8838d000e))) (q (q (w 0x8a031c1690066 0x21342fb83070e62 0x641774023876e 0x181c00cc1e9054a) (w 0x94c2f4811d06ae 0x17e4011837d0a36 0xac4000838d008e 0x16cc2e286a30b9e)) (q (w 0xdc41bc84690b96 0x1f441c98397000e 0x1403184af02d2 0x1c043cd86128047) (w 0xc1c096836300ee 0x1644351884d078a 0x400c87d0808f 0x16cc2e782b10b8a))))) (q (q (q (q (w 0x6625784690b96 0x19e33283570be1 0x146c12985ed0032 0xe34011804706fa) (w 0xde423485c50002 0xe4c1cb800706e2 0x191400280630fa2 0x90a003c1690066)) (q (w 0x1ba40ac84151082 0x14443e88669071a 0x1c2e186ed0b9e 0x1c41e84690002) (w 0x17ea000c00508d2 0x752002c0010092 0xd841ae8079060e 0x804425400786be))) (q (q (w 0x8e062806a8033 0x170c351867b000d 0xa3a003c4690b8a 0x11e4098033840a) (w 0x126092811f0c19 0xbf418181f90589 0x1a628884cc80c7 0x22e18983150731)) (q (w 0x1b2c38881130c45 0x36603f80770092 0x1c42003c391000d 0xe5400340dd8e8a) (w 0x1e1c6860301b2 0x1c0418087079d 0x1e40a838d08c2 0x182c03f87450c3d)))) (q (q (q (w 0xe342308007102a 0xa343e98058800f 0x1dc301807f01ba 0x141c68461102a) (w 0x84c3554005800e 0xa3411b82310d86 0x16614086aa800f 0x18e206cc1ff0d6d)) (q (w 0x1aac18040df8002 0x18c1488281058a 0x362075c12900c7 0x3ac06f40d9851a) (w 0x98c35540f9800a 0xe2437b82fd01ca 0x12c043861f0526 0x12e09480ab00ee))) (q (q (w 0x69c13e84810825 0x1ab40f784ab0d56 0x1aaa072c28d0ff6 0x43e18182fd0582) (w 0xa043b186ab05f1 0x12c40a4113821e 0x400280f90c7e 0x12e3d182d6800b)) (q (w 0x8c437e82df0f99 0x11f43ca804b08a2 0x3e61d983c08097 0x476228821305c1) (w 0x1ca002c0050cb1 0x85c133824901e2 0x1ce22f85bd0322 0x3c62fc80830c45)))))))) (q (q (q (q (q (q (q (w 0x126c098c8430989 0x21141b5415580f2 0xc6415487270df6 0x6541774157904e) (w 0x9020b8c2231056 0xddc28e836b07ae 0x209c0aa831882f3 0xf04201851482ab)) (q (w 0x8cc37e812d0366 0x12f4101820b0462 0x16441d987c30a3a 0x185a0cbc4690b8a) (w 0x1fc0cec47d0bb6 0x11a42e286a306c2 0xf420cfc6690c06 0x55a0d0c3f70812))) (q (q (w 0x16a0d1c3950722 0x16e23485c30dda 0x19920cec19d0cd1 0x1dc314804b032e) (w 0x199203dc19d00f6 0x1ec25986290096 0x55c1c883770cd2 0x170c288867b00b6)) (q (w 0x1dc32884690b9e 0xc1c1848005071a 0x1f741ae404b902a 0x1b8a025c04b00b7) (w 0x114408e807b85be 0x51c3e982330dfa 0x19a4172811d8cc6 0xd8403b838d01be)))) (q (q (q (w 0x12c23485c50d46 0x1a8c0d2404b800a 0x18fc23485c50396 0xf20cbc2110002) (w 0x144050803903a2 0x23437c800f0efa 0x1c3c108845f104a 0x67c0258669032e)) (q (w 0x20c3244039871a 0x21c2fe403d8c0e 0x3c2025c7110bee 0x20c30240f18572) (w 0x5e441341978c8e 0x170c33d85a9021a 0xd84023858b0116 0x8142d485c50d46))) (q (q (w 0x11a42e785110ca2 0x22e01c8645000a 0xc32086c0390c89 0xf41c482d5050e) (w 0x171435183610096 0x117c37182db08d2 0x5e61438692807b 0x1b8c0cec2db0712)) (q (w 0xf425986e70096 0xc44067403d88be 0x200c0ef83070d1a 0xd7404382dd0722) (w 0x1a8c33d86ed06c2 0x191423485c50b86 0x117c11c86f9082a 0xe4045803d0156))))) (q (q (q (q (w 0x185a01cc38d000a 0x1b8c16d880302f2 0x12cc373810d010e 0x141c6845f0072) (w 0x1852002c6690116 0x55201cc69710ca 0x170c04084f30cf6 0xdc423484c70b9e)) (q (w 0x4c201ec395000a 0x2c405a87490102 0x2d608081be8117 0x90c01784bd0102) (w 0x19ec04580e90df6 0x173428884f30d46 0x11a42e785c50b86 0x1a72045c0010fb6))) (q (q (w 0x19ec1b1808100f2 0x170c194858b0d46 0x11a442683990b8a 0xdc413d87db067a) (w 0xcf43ed4079800a 0x33e1be8081904e 0x1e6002837100f2 0x1ddc327837d0079)) (q (w 0x141bc86970bfe 0x21743c486fe807b 0x16a413484650892 0x203c24581030552) (w 0x1444351859106c6 0xca423485cf0b8a 0x11f41b8827b109a 0xe5400283790d2e)))) (q (q (q (w 0x181418483628203 0x181c0d187ef010a 0x12cc28886a30cf6 0x11942e785c50b86) (w 0xaa407f826908d2 0xc6404586010d26 0xf4080837d0aae 0xde434b8079072a)) (q (w 0x185a01ec00506e2 0x1e6002837910ca 0x1e2045c6970c6d 0x1e60028371019e) (w 0xd8c3f783090c75 0x12cc0d1813f0c7a 0xdac2ea837d005e 0x19ec134860f0e4e))) (q (q (w 0x1a4c36385110d46 0x11f42e785c50b86 0xde4000808b08d2 0x16a2045c395000a) (w 0x1a8c2c887890892 0x173c2e286ff0a22 0xaa42e984690c36 0xde442686150bd6)) (q (w 0x4060948658819f 0x78c2fa87ef0be5 0x9d42ea82ed0966 0xd8c184815d0d66) (w 0x16a40d1820b010a 0x1444351867b0e4e 0x173c2e285c30562 0xdf408082a908d2)))))) (q (q (q (q (q (w 0x4a40918127019e 0x141b8837901f6 0x1e2408e4085872a 0x16a41b1844900ee) (w 0x171428886a30b22 0xe417284690b9e 0xe61bc884d0652 0x19a067c6970cb1)) (q (w 0x175417684b303c6 0x82c0ae86b304ea 0xac428887270b52 0xaa407f84690b9e) (w 0x21401c837d019e 0x1e41ca86510116 0xdc41bc838d007a 0xb543d44039800a))) (q (q (w 0x117c10882950e2a 0xe3400d8038807b 0x6e322800506f2 0xe625382db0361) (w 0x1b02033c45f08fa 0x96437d40798142 0x89c1b1801d097a 0x17340198205008e)) (q (w 0x1a8c2e784cf0a22 0xdca042c4f70b8a 0x12f4104822504d6 0x1a8c1b183090766) (w 0x65415686b28117 0x8a417b8465040e 0x118c2e784cf0e16 0x33e07f8273010e)))) (q (q (q (w 0xca42c5881306c5 0x4061b888270732 0x20c42c180850af9 0x1a8c01983710202) (w 0x4dc23440858b8a 0x5e2080c01b0106 0x43622f86e305b6 0xe3408085f70bfe)) (q (w 0x202080c00506f2 0x14080837d06e2 0x17fc19686008103 0x4c607e8768823b) (w 0x181404583110d19 0x170c38684cf0dda 0x11a425985cf0b8a 0x117c37c80cf082a))) (q (q (w 0x4c42ff811d0aae 0x21c1be8081072a 0xdc41bc838d0202 0x184a040c01b000a) (w 0x434328408b80ce 0x22c0028379071a 0x22e0028379071a 0xde41c680670c9d)) (q (w 0x33e0408129000a 0x17c2080c77f104d 0x1acc15682ed03b6 0x4041ca854d0272) (w 0x8a42248207003a 0xac426786ed0e16 0x174423485cf0b86 0x3ec09380cf04e6))))) (q (q (q (q (w 0x6c043808106e2 0x206002808b06fa 0x18da067c0630c9d 0x33a086c635065a) (w 0xe34000810d00ce 0x19e040800506f2 0x74080839503a9 0x1c2c11484490412)) (q (w 0x170c267867b0dda 0x9cc2e884690b9e 0x22c043837d00ce 0x19e00d800506e2) (w 0xca41b1804710d1 0x2134120836b0566 0xdc40428395099a 0x173c2888205000a))) (q (q (w 0x170c33d85c50d46 0x11e00d806708d2 0x13fc2dc83b90279 0x138426284b70aaa) (w 0x7413780d504ee 0x21c294822506c6 0x173426786a3008e 0x8142e785c50b86)) (q (w 0x6c03384690066 0x1600283710002 0x64200dc147097d 0x43a023c2d905a6) (w 0x212a033c1250526 0x14334405980b2 0x7bc0fc8072800b 0x12fa039c2cb05f6)))) (q (q (q (w 0x143e840818282 0x21606680e2800b 0x8a045c01d0e9d 0xc40be40238412) (w 0x33e184882e819b 0x1dc03f86d90c3d 0x406400860081c7 0x1b2a024c0490d95)) (q (w 0x1dc024807f002e 0x4763f282308093 0x180403f83bf0c2a 0x5a024c0770092) (w 0x2d200bc0fb0ed2 0x144427986a30cf6 0x173c2e285c30b9a 0x39209bc4690263))) (q (q (w 0x141cb8049002e 0x1eec123401781be 0x1de437e816105b2 0x409b40498bae) (w 0x5e00b8658826f 0x43a09ec0dd0bf9 0x4dc320805980b2 0x17f4311811f027a)) (q (w 0x37c23080170c86 0x5e0028397071a 0x43e11f88670481 0x1aea00bc0170fa1) (w 0x16209bc28d0bba 0x4a40724059823e 0x4fe00b80df027b 0x1962042c0990109))))))) (q (q (q (q (q (w 0x7e41614099827e 0x46608c8303027f 0xa4414086ab0ebd 0x188c08cc11902ab) (w 0xe5c04c86df0c86 0x5e00b80df000a 0x2660b1805102f9 0xdaa00bc0170fa1)) (q (w 0x170c341867b039a 0x118c2e785110556 0x6ba0bcc005095e 0x61c000835b0612) (w 0x1fc36c860c830f 0x141cb80490bf2 0x173c2798186832b 0xd8c37383290632))) (q (q (w 0xe4c1c785c50d46 0x12bc23185c30cf6 0x1242fc4187800a 0x61c0ca80de833f) (w 0x37c00b8651033e 0x5c0bc8005072e 0x21343ac8602830f 0xe4c1c786e70652)) (q (w 0x1714351807706c6 0x61c00284af08c6 0x2140074187802e 0x18a4023872c810b) (w 0x1de438c86fd02c2 0x141cb86510422 0x11a0cac0df030e 0x1bf403c84bf0282)))) (q (q (q (w 0x1bf40e1817c8347 0x1e416c81a282fb 0x24c3288629001e 0x141cb8195011a) (w 0x5c0bc818701be 0x1400b84af0e8e 0x1e614c811c802f 0xc3c39e84751099)) (q (w 0x5e00b864481bf 0x3c610d80f10095 0xe3400b84610b8e 0x46208ec005072e) (w 0x14c04241198236 0x185c314809f0176 0x1dc04382f11036 0x27e02c8658810b))) (q (q (w 0xe3400b80850b8d 0x2ee0028379072e 0x6632c80190cc9 0x180205dc0bb00b5) (w 0x2ec08e417980b2 0x16e328805b06f2 0x18e205dc3510759 0x12f202dc00100b6)) (q (w 0x8a4104801d0f86 0x118c2e784cf0e16 0x5c00284af04e6 0x27c194855706b6) (w 0x16c1c98329109a 0xbba04fc005071e 0x27c314411d836e 0x21204fc005072e))))) (q (q (w 0x62042c0871006 0x21437384af095a 0xe5c1c680170236 0xe5c314809f000a) (w 0x6fa00cc651000a 0xd6c00b8001020a 0x1a8c2e784f3000a 0x11a42e1867b0b8a)) (q (w 0x12c1c480f0810b 0x11840bc84af0dce 0xe5c2fc838d0436 0x5c04f87d7000a) (w 0x9f8032 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8121024553),(2,8456708200),(3,1148524019999645844),(5,100066162565253),(9,51510160838873369012589584664519294980),(11,8121024564),(12,6235688614184249712694),(13,1031427681043259561),(15,6973648475517619445893),(16,1044931881915957381),(17,15975119075657098887187),(18,7121267470699968266386),(20,1121528813937533154),(22,1148539963052564628),(25,207261633257479),(26,762589200042650530362150666244),(27,9076653868811560534184),(28,9408965512753544134839),(29,7969808689242353901701),(30,5172489875034758844498768365617180),(35,105015642783903),(36,824258248953815188),(37,98966516727829),(39,972864940955279495),(44,106115154387103),(45,544992735892373558),(47,8590925918),(48,1121500773102297238),(49,140200685936800),(51,106115154387101),(52,238048428613685),(53,1950086128187113491),(57,631424985020559844320461725848),(60,12147990676),(61,1148553159809294495),(64,846777347407716521),(66,4464580492432002031641),(69,102762384326826938356350982),(76,6494042136800291659911),(79,6752269505842155085878),(84,38387564029692099004989471),(86,124833028428547197332021267),(90,8702000573723570721588716492759060),(91,38688024583643434395533329),(93,1085489570752618656),(94,1121502420356219028),(96,14093889002892973293630),(99,23576857594774246954082331),(100,2596462900193605457090606491222064),(102,6494015113553259978887),(103,30528697710525211388035078),(107,792320313167227023218662678549),(108,1148550409084117161),(110,74961592039769430202458133),(111,7748197419632559319612856187019292),(113,9371770247690519257109),(114,106115020169376),(115,1112521064658206901),(117,140200685936793),(121,59152937982236026147248892085931458596),(122,1720445434923434075),(124,1603340847951945764),(128,5608476766340550918168),(134,9408839369072419717160),(135,124833028428545546453966898),(136,10957937992465178337321),(137,106115154387104),(139,1112514464904028328),(140,106114214781081),(142,7748672788910392995461534075813935),(144,15237560097918792671269),(152,1697887298773000212),(155,120959232549012),(156,11363649248705133256724),(158,106115020169369),(159,869299743322611871),(165,887308094182588581),(169,51510160846302823079829717666335080452),(170,106115557040287),(171,56830784678771890793366108016820543492),(181,653653801574235836525544808452),(184,3568538480910622633302666605794871073973616646),(190,57733181571102857730752648),(196,2361457992901016780828),(198,1026926830060634272),(199,864795044384989340),(203,1026919681288339477),(206,140200551833757),(207,55315034729915877442175000),(208,1085493417432391844),(211,120958896971950),(212,71335183677961894706446504),(213,16712007863),(214,1148543261587447976),(216,137453718986926),(218,881518488354874911593370779676),(223,12619104324228978253844),(226,140204444467390),(227,1107986125795221654),(228,8191178623676855869590),(236,1026889990984351774),(240,49183728006410635056475348046046183428),(251,132504104681649),(253,1085495067505172649),(254,12953510033),(263,1130533264413204676),(266,1031423831812808851),(291,104465886920854),(295,1107989974220185750),(299,3689767698990514085892),(304,9261116804849248575636),(306,74357276694911356073320595),(321,103915996954781),(324,140203705950380),(333,901327947130241644524191711273),(344,3547457),(347,14093889002891697938463),(353,106115691282591),(354,140200686117036),(355,106115691372716),(359,140200686051488),(360,1148555360443310239),(362,140200551833772),(363,9408947485157673500831),(368,77078097798421557863170206),(369,76775866208404963610247316),(396,224306412503116),(406,140202632290487),(409,136905372393641),(410,15906414724),(418,120960776265888),(420,886454532365473789395949920292),(428,14631461013),(435,495453140192837702),(462,140204243296463),(465,9371950412021949014169),(478,7464243680949863555151115881676837),(493,51679194193940),(498,1612358493171130438),(517,132506722082992),(527,3320756245873270243332),(528,1031424932129874068),(534,8456159262),(537,3689767698989909770244),(549,235303676428338),(555,124807187701924),(572,11363649242107861958661),(573,51679194226713),(597,12148154541),(604,3481897),(605,216055242866692),(607,103366375415972),(608,1878028534149185555),(609,222652312633348),(610,224851335888900),(612,1148518522441531542),(613,576530577600528439),(614,170428463505461),(615,3547445),(616,3547433),(620,3350793),(621,100617461932185),(625,1535760461839237140),(626,213861052039244),(630,38688024583653880225800212),(631,10367538570177045381128),(632,3514649),(633,3547417),(634,3219739),(637,3547423),(641,51509613221243524374070328495995764740),(644,7748643078349450092307683752714260),(646,2109531549725444853037173026586632),(647,38485054660628),(648,3547447),(649,216060075294796),(654,229256362475570),(656,2531609),(659,15301386245),(664,1950092727203282982),(669,38083524784862568542208030),(671,881506399244266231986032812052),(672,314470925601171357020625174560),(675,869299193969377430),(681,1126029652771766292),(684,3318097),(685,3318109),(691,12544848947193273139292),(693,3514709),(695,767550028065911478903579394052),(697,576530579479601183),(699,3514711),(704,1955584580685928644612),(708,762589200042650530363560067078),(710,8412530547011919970441),(712,3416421),(713,3481957),(716,33249297417062336535273510),(717,316951037510582239310199111718),(718,3481959),(719,121508920295452),(723,14698324125),(725,188570405363762),(727,23019094084),(729,3481969),(730,2547806),(732,227057339220018),(733,1126031863540580556),(740,86871620378757),(747,824258248953725061),(748,824251651749724292),(749,16778698909),(752,103366375415941),(825,2398346975800010727444),(826,1080963974248079414),(827,107901352276055761768742960),(828,1387141674270367769),(829,3383639),(830,3383607),(831,38486598369318),(832,1148542163887775922),(833,3383679),(834,70377267453983),(836,69825162633236),(837,972864940955320456),(839,14563876984),(840,14563606552),(841,17114562748),(843,140202498072757),(846,224873079259140),(848,11843278096073809510436),(849,3416405),(850,17114693820),(852,135802303979668),(853,106115355779241),(854,1085473625686220960),(855,132506520879292),(856,1031427680909017257),(857,3320765255823988736044),(858,16711876791),(860,9408924972660785807535),(861,137453719003317),(862,16777977917),(863,103366241173637),(866,27984953364),(868,2140020493476518051844),(869,106115020095636),(870,3416373),(871,132504909947037),(873,1535756613347213332),(874,3984965149814424109076),(875,3837377684774584614932),(876,100617461932180),(877,855784546259771542),(878,17114800360),(880,12617359453),(881,140204243140798),(882,1026941673937477800),(885,70376864907284),(886,3383655),(888,17114800344),(889,100615582834820),(890,9371635123209427206198),(891,106114684526745),(892,140204243271902),(893,170428463505427),(894,12685058222),(896,100617461989524),(897,1396149973036736553),(898,51680737902630),(900,10469187605),(901,1387144422915194909),(904,98966515687445),(905,1387138925356941337),(907,6308986900),(908,99517749108884),(909,9076667379610442629270),(910,1044961022799356068),(911,50579682566164),(912,37385543032852),(913,1810638),(914,38688024574640083901292564),(915,1396151622304055327),(916,140204243271870),(917,170437120548902),(919,14093889002893577035807),(921,9224421501474652463282),(922,1121522215793688757),(923,702645114888167556),(924,1148543812014350496),(927,79167588868105),(928,1130504123328045206),(929,2940998),(934,137455128584380),(935,12544236341081556434948),(936,140200014921903),(937,1130504123932049558),(938,1612349146718314534),(939,140200417616053),(941,22952271903),(942,131951059410985),(943,106114684649631),(944,1121500773102297223),(945,12953559214),(949,1148524020469465247),(952,869298093987987519),(956,103366375415956),(957,995384038536683655),(960,106115154485396),(961,14832279646),(963,106115154485412),(965,107603621786168744485822532),(966,108312969494662),(967,136905708413157),(969,14093889002892771704891),(971,103366240133141),(975,869295345544569001),(976,8412562074958963245224),(978,140204444549336),(979,1396151622304153647),(981,14631461015),(982,210564664803378),(983,137455128584412),(984,16711606425),(986,132504104657056),(987,17114800281),(988,824246153117843588),(989,100615985488004),(990,140202497990837),(991,1603343596999450660),(992,186923352809492),(995,16712122473),(996,38485054693401),(997,306277763567206420),(1000,8121024606),(1002,132505782591692),(1003,544992735690924057),(1004,15839273117),(1007,140203102052525),(1008,11363487112520941248532),(1009,140204444082335),(1011,4501446939737518915604),(1012,16712007833),(1013,17114300509),(1014,60487095108637490171915278097915912212),(1015,140203907653852),(1017,170427993702441),(1019,1387212592770359321),(1020,170428463505449),(1021,106115020226720),(1022,1126031863540572364),(1023,911162558709727164256689332265),(1025,1810460),(1026,83572547723273),(1027,153935184920601),(1028,1031427681311695017),(1030,38386715538020300621275180),(1035,16712122521),(1036,136905708413097),(1037,6752269527285920596103),(1039,16778756253),(1040,20737392660),(1041,7969754636150751002757),(1042,140200014946452),(1044,170427993604115),(1046,1000371008881298959705439739948),(1047,3320765255821304053764),(1050,423374101181308948),(1051,238045945298952),(1052,2801887),(1057,22951305223),(1060,1819524072808636460),(1062,418884248603820060),(1071,222852783928936186736392847364)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s800403,get4 s800403 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s800403 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f5a078c3291099 0x6404f85ff010a 0x431c805b002e 0x102410740018fa2) (w 0x5fa00cc7af07ee 0xdaa02dc021029e 0x8142e78511021e 0x11a42e1867b000a)) (q (w 0x63e88001002e 0x5043548047049d 0x1eec0e48283046e 0x1fc30440058bae) (w 0x1432240178c3a 0x1b643114005822a 0x1dc0244005800a 0x192c3d8804a8093))) (q (q (w 0x1ec403f819e810b 0x214024862f0c1a 0x41cb800500ee 0x712002c38d00ee) (w 0x1b64325864d033a 0x19c2024c38d0002 0x27e03b8001005a 0x1ec401680e30c15)) (q (w 0x182a016c077013e 0xb8c37a861f00fe 0xb204fc0770472 0x4042402d871a) (w 0x1dc0028049005a 0xb603b86d8800b 0x1ff2024c0010ccd 0xed422c87ab063a)))) (q (q (q (w 0x117410884730666 0x3c051860c810b 0x67c14f807f0ec2 0x1ec4042872f093e) (w 0xb438081450842 0xb8c1b485770bc6 0xb9403b845d0922 0x1632280050092)) (q (w 0x19c400b86f30991 0x1dc10887190bae 0x116403a800e802f 0xb543b0802d876a) (w 0x51404f847d0992 0x5c22e87010e32 0x410884210db2 0x1432282e500ee))) (q (q (w 0x1dc3c0865e800b 0x1c6438d82e2802f 0x51437940858422 0xa3430a409f8e02) (w 0x21404f810100fe 0x5c22e82310db2 0x124403b82390422 0x27e0338642802f)) (q (w 0xdb409488230de5 0x190c04f804b017a 0x1dc00b809f8c96 0xa2c01e8660802f) (w 0x1bcc300403d81a6 0x198430a84c900fe 0x1c640a2803d051a 0x1dc10887010462))))) (q (q (q (q (w 0x1dc0028017013e 0xdd407840058002 0x3b41b184a10686 0x13ec35185e301de) (w 0x11c1418080802f 0x8b40be403d85b2 0x70c06680a68103 0xa0c0b08249007a)) (q (w 0x3ca01ec45d0422 0x111423a841b0832 0x178c39782b70942 0xda42b885770b22) (w 0x17e419983970c0e 0x15dc00b409f8c0a 0x1c5c1b485790ae2 0x18a400bc3970206))) (q (q (w 0x29c3b0829f013e 0x12fc00d812d0f72 0x1b6404780950532 0x12426d80d3000a) (w 0x23c04a800e817b 0x2f41268165010a 0x12422e82110922 0x23c116803c817b)) (q (w 0x33616a8668807b 0x1ee405380e38ec2 0x23c01e84bf0282 0x176412640f3812a) (w 0x23c04a80f30203 0x84426d80bd0db2 0x18a205ec04908ba 0xed422c84730ae6)))) (q (q (q (w 0x1d4108842108ba 0xd0c4174075814e 0xd8c2508015018a 0x178c05780ed01de) (w 0x15dc27984fb0d46 0xdf41bd85790ae2 0x40c00b871706d2 0x1d40158629072e)) (q (w 0x108414f8047013e 0x1c0409682110e32 0x1600280490f62 0x5e0b082610059) (w 0x51400287610492 0x84421087010462 0x11ba002c04908ba 0xb622e802b8172))) (q (q (w 0x7e122801f008d 0x92403ac1610df9 0x25c2f085c9003e 0x844002806d005a) (w 0x1605e804908ba 0xed4038875308b1 0x12fc00d80970282 0x2143d886fd0bc2)) (q (w 0x8442488005038e 0x1605e804908ba 0x84438c80cd0491 0x108422e801708ba) (w 0x1c040a282110462 0x5e108871901c6 0xb60368093001d 0xb404b801f014d)))))) (q (q (q (q (q (w 0x1784007401f80da 0x844124801f005b 0x5c03a806d08ba 0xb402480bd000a) (w 0x124002801700da 0x240508096803f 0x5c00f800980da 0x1600280bd0092)) (q (w 0x1bf200bc6fd0461 0x3a00fc45d038e 0x5041da819104ca 0x7c2f084bf0036) (w 0x71c1268165002e 0x1174002801780c2 0x29a002c2110092 0x196416387610f72))) (q (q (w 0x24401e84bf0282 0x2540808095011e 0x12422e86d9011e 0x9200dc0050422) (w 0x1b4004800f0126 0x26000865f0f02 0x594133806f001d 0x113436d82470322)) (q (w 0x12fc0a0871b058e 0x1e04004828d0d7e 0x2610880010cbe 0x25a00fc28d0461) (w 0x1b414685e10056 0x2422e86590f02 0x2422e8016804b 0x1400d80250422)))) (q (q (q (w 0x261fc81aa800b 0x1b5a002c0050c89 0x8bc118812d00ee 0x6e0ae86b2802f) (w 0x2ea012c3071099 0x1102015c31f073e 0x1bf424281f3084a 0xf603b871e805b)) (q (w 0x12840f28343018d 0x178c17980ef01da 0x15e42bb82b109f6 0x18607f839706d2) (w 0x1841b483070b5d 0x15dc0df4061872e 0x14ac29786a309e2 0x10241fb83ca80df))) (q (q (w 0x115c38e819080e3 0x6140e086fd1012 0x114403d40758302 0x1ee11b82330dfa) (w 0x216028809d0d15 0xb82047c3fb08e1 0x8dc142828d00f6 0x205a03dc23308a2)) (q (w 0xea204ac23308a2 0xc7419883b10746 0x27e2dd84870636 0x1d6c00780850c51) (w 0xd842b2867b0cd2 0x205c226809f06f2 0x2161b687b7011e 0x25403b808d0126))))) (q (q (q (q (w 0x28615885b6812b 0x18a2053c8170091 0xde4061811b00c2 0x11c404f866502f6) (w 0xaac334836d011e 0x194432c86690c2e 0xa3414c86fd0366 0x113422d86a904d2)) (q (w 0x140248095014e 0x1dc046808480c3 0x12404a814500c2 0x51c03a40618cc6) (w 0x14c028800e80eb 0x1841fc821500ea 0x46c07b40538092 0x1504054838d0c52))) (q (q (w 0x74c0f885f10212 0x1740b180990102 0x344028831f0dfa 0x8cc0468093001e) (w 0x196414282690c2e 0x7b40544051851a 0x49c08d85f10c52 0x5ec11680c301f6)) (q (w 0xe1432c82ab00a2 0x27c134828d0702 0x11441fc85db01ce 0x205c2388665089a) (w 0x1bc43288669011e 0x1763a183e480a3 0x16e41ee823b0939 0x1efc2c786ed0d06)))) (q (q (q (w 0x8fa030c3b3082e 0x5ac1b540758a56 0x13c42bb80b10166 0x21641b85788103) (w 0x1c82035c0cb00d5 0x185a049c07f020e 0x1e603b807f00f2 0x5c049828d0cb1)) (q (w 0x19f405684c4802f 0xe4c27483110632 0x2c4287871f06e2 0x1aea04ac10707b6) (w 0x25432c80e5074e 0x185c00b83070612 0x113422886690bb6 0xfec04788190dba))) (q (q (w 0x6a04cc0790766 0xe3c40683dd0f26 0x5c30b401b882e 0x1ec35285db0456) (w 0xe3400d866908fa 0x1a0c1b58369061e 0x66c200867b0dda 0x1b542b2812d07fe)) (q (w 0xecc32883630dae 0x4b4030401780f2 0x11cc247822f07fe 0x176c14c801b88aa) (w 0x1aea030c6171006 0x1c5c1bc828d0036 0x39408f8629072e 0xecc03080950cb2))))))) (q (q (q (q (q (q (w 0x6e04c866500f2 0xdec33e867b02ad 0x143c38f84e9061e 0x18608380b107b6) (w 0x1ee07283a70d2d 0x176c30b80610cb2 0x6c33486f108fa 0x199400b83070612)) (q (w 0x180c32880790132 0x198c0298049000a 0xf2c0138334800b 0x113c2288233079a) (w 0x5e1fc814708da 0x1e4a002c049000a 0x14bc37d401b8f5a 0x11b2013c4c50102))) (q (q (w 0x1912029c6bb089a 0x1e2c1ae4005800a 0xbc2978242812b 0x41c3e48081004e) (w 0xd6c18c884d09b2 0x2ca013c3070612 0x541b1402f9086 0x2060e781b0802b)) (q (w 0x29e1d087e305ad 0x1954054c36d011d 0x1ec432b40ad8f62 0x4f432740b98962) (w 0x2b43db80b90f62 0x2e600280490c06 0x122c04b806d0ea5 0x19c10887790d7e)))) (q (q (q (w 0xb205dc28d0f3e 0x12c4332402d86a2 0xe041ac40bd8666 0x19a43de88250d02) (w 0x6ac1fc83b50422 0xe9c05d40bd817a 0x11bc055865901ca 0x12432880bd08ba)) (q (w 0x20ba05cc0050172 0x11402080c500ae 0x13ec05780ed01de 0x15e41bd837d09e6) (w 0xaf41cb83690e2e 0x199405480488083 0x180a022c0050962 0x9a02bc6630132))) (q (q (w 0x51c0384027871e 0x199440c844f00ae 0x2e402484b1008a 0x1b743344005800a) (w 0x15e3db8668808b 0x24c184830700c1 0x1e423e85db0c2e 0x15c30186690cc6)) (q (w 0x12400b80b9000a 0x1861d386ac800b 0x2e411c836d00a1 0x1042f840518092) (w 0x47c09586170c52 0x1e407280fb024a 0x2e402886030cb2 0x1ec3784051800a))))) (q (q (q (q (w 0x1402886590cd2 0xb0a002c6450092 0x14624482fd0822 0x14741b1821f0785) (w 0x47203dc6a30b22 0x4e409d8035055e 0x177c2b684cf0452 0xd61b186c50a86)) (q (w 0xd8c36b81210ac9 0x13c42b581be8133 0x2a628f85250cf6 0x148405840af8cf2) (w 0x2a411240b98452 0x15b40748068817b 0x20c1b087170e3e 0x31608180b080d3))) (q (q (w 0x11c2057c083015d 0x31e348866307f2 0x9040dd81990a75 0x336188841e8197) (w 0x89c3a7801d06c5 0xd82068c6cd0d46 0x1a8c3858363004a 0xc1c06740258d9a)) (q (w 0x1d60128074819f 0xd8c1b0801d0865 0x1b34351870b044e 0x76102823f0a56) (w 0x12ea071c5ab06d1 0x13426a84f500d6 0x15b413584cf08f2 0x217a026c3630f96)))) (q (q (q (w 0x42c02683070612 0x13ac05880b3020e 0xd2012c083004a 0x33c22484470132) (w 0x20c0b480250412 0x15c40174025800a 0x3c41b0402f89d6 0x156c416403586c6)) (q (w 0x136078837f0832 0x1564114834f0779 0x127c42482e705d2 0xc1c026831708ea) (w 0x16cc2f1813906c6 0x41c08584cf0d46 0x15e42b885750aee 0x20c1b4871707b6))) (q (q (w 0x9c4284406b800a 0xca4078804d0832 0x41c35185e306c6 0xf6c05485710aee) (w 0x13604183690e2e 0xe4c1c782ab00e9 0xc4433f4075840a 0xaac00e409982be)) (q (w 0x114c038401d871e 0x50c3a040cf8f5e 0x3b62048487019e 0x1a92077c1ef034d) (w 0x12c403540f38822 0x3de1cb883480d7 0x1a8c362808b0451 0xcf4078408b8d9a)))))) (q (q (q (q (q (w 0x15e4267867881e3 0xf6c1b480e305ce 0x201a07fc2050106 0x814083870b0a42) (w 0x9440cc81888203 0x19e438981bb01b6 0x15e428884cf0482 0xf6c1b4871701c6)) (q (w 0x44c23e807281b7 0x1d603a801c80e7 0x4348808f0cc9 0x41600280830092) (w 0x200c1db844d013d 0x42e34880c708de 0x4082842b0c06 0x20c04384910092))) (q (q (w 0x1d40024105800a 0xaac087c0e3020a 0x12400280ad040a 0xccc33240ad8c06) (w 0x3fa090c651023b 0x2b4090807580ea 0x2b60248105000a 0x48634886b50ca1)) (q (w 0x198c012831100b9 0x2b425880490012 0xe3c1c9810501ee 0x12400081210ca2) (w 0x15dc2f180f4804b 0x1ac2588369009a 0x40908417004a 0x960568049000a)))) (q (q (q (w 0xaac0028205021d 0x11cc04a4025804a 0x136351859100f6 0x17602480010241) (w 0x1c7c1c683790071 0x10b423e8103106a 0x20c328845d0cd2 0x94024800500ba)) (q (w 0x176348846e8073 0x124000866908b6 0x3c41b5406b804a 0x15dc1b183610f82) (w 0x1334295852f0d46 0x19a422d86e3053e 0x20c07f8101071a 0x9401c806b00f7))) (q (q (w 0x18a2012c049000a 0x46404383790d12 0x1964334810b013e 0x23c1db844d0c06) (w 0x1a44063805d0de2 0x1204355403988c2 0xa4c092881f0606 0xe601c80048093)) (q (w 0x1ae102808301b5 0x1fda047c13f05f9 0xde42bc848b099e 0x256041871706d2) (w 0x554047c08f0605 0xe5c04fc629023e 0xe40358659015b 0xe9c04040c7800a))))) (q (q (q (q (w 0x1bc403184a70df2 0x206334847d08b6 0x1ac1c680c70cb2 0x23a035c0050072) (w 0x149c066408f823e 0x15e42b88023009a 0xd9c30b837d06f6 0xe5c024871706d2)) (q (w 0x198c20b809f0766 0x20c3288009023a 0x196401c806b000a 0x1ad41d28112800b) (w 0x1432c86510102 0x1bb41a4400580d6 0x444113851f0013 0x54a011c205026a))) (q (q (w 0xc12b40398266 0x1a8c068836106c6 0x1c14295830f071e 0x8c04c82410cfe) (w 0x1d7a024c159040a 0x1bdc181860d0522 0xe5c25c817703a6 0xfc12087050a5a)) (q (w 0x21c30181290186 0x18e40ac804900ee 0x81400284610d22 0x136149881e8093) (w 0x52035c6d306c1 0x5d429280130ad6 0xad401c822702e6 0x344295850b0e06)))) (q (q (q (w 0x4e0118159040a 0xdb41d5838d0e09 0x21c30a859f0246 0x18dc3008159040a) (w 0x10ca00ac0050092 0x8941b0836301aa 0xe3c36686a30982 0xc41487050a56)) (q (w 0x540118013040a 0x12431b809902b2 0x482001c005040a 0x22001c00308c2) (w 0xf042cb858f09a2 0x2610283b3026a 0x14fa00ac45b0cd1 0x15c301403987fe))) (q (q (w 0xd1c37140038006 0x1912024c47d094a 0x118402e4057851a 0x45c3488734813f) (w 0x11842fe828d013e 0x31e08b8644813f 0x31c322868f0e69 0x27c02b881708c2)) (q (w 0x11ba001c003000a 0xe9c3724057874e 0x1cca04fc28d031a 0x12ac0c884810426) (w 0xe0018658818f 0xd8c0b683b90c75 0x133c35180b30e26 0x15c42bb844b09e6)))))))) (q (q (q (q (q (q (q (w 0xda438284730af2 0x3460418205012a 0x3560b3806d0499 0x3843bd818b012e) (w 0x6343d085e10dca 0x36e14682110f02 0x1c4a070c4490dad 0x14ac03786cd026a)) (q (w 0x3fe04184cd01e3 0x1fca042c08506d1 0x20c102810180de 0x42e0fe873e820b) (w 0x1942087c0830045 0x41432840238046 0x18e404180230223 0x4761cb80848047))) (q (q (w 0xff4314811f0f69 0x47c2a34121876e 0x3a093c6290592 0xc2c05180a50022) (w 0x13942a58629024e 0x1a8c1b183610652 0x42c08e80b309d6 0x2141c783930106)) (q (w 0x20c085811d0242 0x4631c802308da 0x4da011c09f08dd 0x1dc32286cb00ae) (w 0x1fec0fa80c680af 0x2ca051c28d0256 0x19440ac875d09de 0x1e3c05180ab100a)))) (q (q (q (w 0x11b4237809f0147 0x18e400880570c8a 0x1c6c3ec873680af 0x36c2f08149078e) (w 0xa3410887810f0e 0x15c23680ab0c8a 0x4600180050022 0xf241e582910295)) (q (w 0x41202bc4090e9a 0x1af41b040a5821e 0x1654267856b0452 0x154c1ff83c10b2e) (w 0x29432981350766 0x3f41ed40a58106 0xedc08840b3872e 0x4422e844d014a))) (q (q (w 0x29600286390006 0x1914063c28d022d 0xe5c15e80e281b7 0x1441cb8628820b) (w 0xde41d380770e2e 0xa3435d82310e6a 0x114422680db0c8a 0x460528011000a)) (q (w 0x15a426785930a7d 0x7c32640518ada 0x1c4200fc45508fa 0xc7a052c293051a) (w 0x1c4416283830092 0xf1c11b40498c9a 0xcdc208804908da 0x1dc00f848b0912))))) (q (q (q (q (w 0x19f43f9401f814a 0x19b409a87130a3e 0x814068838d0dc6 0x1241db81008093) (w 0x4410280ff053e 0x12600280030106 0x194419683a5059d 0x124052c66908de)) (q (w 0x8c32640498022 0x19f4188856e81a3 0xcf41c883070612 0x143c1ed872109d2) (w 0x184438880fd0162 0x191c1688623009a 0x8e068802308fa 0x28e32680a308d9))) (q (q (w 0x1b8c07e838d08f5 0x13416286230c22 0x1ce2068c47d05a2 0xa3434b8735074e) (w 0x7c05187df01a2 0xc00282390046 0x4405280490022 0x8140788240803f)) (q (w 0x4400a801e8047 0x18d41018750802b 0x9a43b18679044a 0x1b341b083790d26) (w 0x3f405884eb0d46 0x1884026860f00fe 0x7e23e845b05a2 0x11bc1d38739013d)))) (q (q (q (w 0x116c00f86330d2e 0x1400880150c7e 0x164401c40038006 0x15e42b8848f099e) (w 0x1638b836906f2 0x15e4008c4cf0451 0x4d4002836904d2 0xe0018658800b)) (q (w 0x8a00ac0fb07b5 0xeec1b1401f8106 0x15c426786a30e26 0x8e04183690af2) (w 0xa01cc3e90c71 0x5bc38940498f8e 0x7e041801f0152 0x1184026c69108e1))) (q (q (w 0x28e00183e3013f 0x8c1c680ad0101 0x18407340238072 0x1914029c28d00a6) (w 0x11c401c86510046 0x117400183e3076e 0x1952011c0a30092 0x86c00f865300ae)) (q (w 0x199200fc16907c6 0x191414680c70e9a 0xfb400f8169089a 0x7e22e844f089a) (w 0xf4c17e80fb0a1d 0x13341208269053e 0x81403780a9044a 0x117432880398106)))))) (q (q (q (q (q (w 0xc02480a30046 0x11c4029864680af 0x191414686b080a7 0xc1f1863900a6) (w 0x8c00f805708a2 0x196402480030146 0x22441084788007 0x8e1028104803f)) (q (w 0x22418480e1003d 0x8040948302803f 0x14e075866e8093 0x14b425c859d0691) (w 0x90402bc205026a 0x199a030c20502b2 0x12433240818006 0xfbc1f586030c72))) (q (q (w 0x20a2024c0810002 0x894009851f0cfa 0x4e0ac82050132 0x4a401181130ca1) (w 0x180c31c81190c52 0x8e040800107de 0x18143b186ab0d71 0xa042fd86070c16)) (q (w 0x18ec35c863e8133 0x28c07586688147 0xf9c1f783e303ee 0x14c31e40a38002) (w 0xfbc14087630146 0x8c04c800107d6 0xfac1f783e30092 0x1914040800107ce)))) (q (q (q (w 0x159a011c049051a 0x1abc3a6837908a6 0x1b8429f40498812 0x1b34351859106c2) (w 0x5600a811280a7 0x204cc79f058d 0x29631c80a387de 0x1abc22183810fa9)) (q (w 0xf9c20586630812 0x41f180a50402 0x186c059862c815b 0xbfa033c06700b2) (w 0x3ec1bc829f01de 0x8141ed871701c6 0x2b431e80670caa 0x19e32280a30106))) (q (q (w 0x1dc03f8803026d 0x29435680fb07b6 0x2ec32a40ad80ce 0x1fc38b804106f2) (w 0x3ec31685f50c36 0x394047812b024a 0x2ac03380ad0c7a 0x10600083eb0146)) (q (w 0x1dc2033c3e70001 0x8141ed80e301f6 0x1d343288647032e 0x19c334847d00e6) (w 0x38a03fc2010156 0x26432b83db0f2e 0x36417d80fb053e 0x18e4100807f0d5a))))) (q (q (q (q (w 0x1a5c3c1800680ff 0x1cc32a80950c92 0x1fc31e866f08fa 0x402083eb0156) (w 0x2ac06e40418146 0xd44214843e80ff 0xb0c16681fb081a 0x18a4100811f05fe)) (q (w 0x28c00083e30c72 0x25602083970922 0x25431e808f0c59 0x23e02083970146) (w 0x23a04ac13108cd 0xe2047c00107d6 0x18fc319810d07ce 0x1041c680a30002))) (q (q (w 0xe60118081011e 0x1c8204cc0670101 0x144c266832901d2 0xe541c8806900de) (w 0x179c3a686290c8e 0x80425a847d0ed6 0xe4047842b0cd2 0xe3403f80950132)) (q (w 0x20400180a30082 0x32c26640ad8046 0x2a403780af0e26 0x1fac034406f840a) (w 0xfac337864900de 0xe34000807f015a 0x8c040808f0082 0x19a2001c0990006)))) (q (q (q (w 0x2ac001865100e6 0xe40118081011e 0xe606c86688007 0xf2020c3eb0cdd) (w 0x18c003837901f6 0x18e401c80410d2e 0x28c04780030002 0x16a001c0230102)) (q (w 0x1912003c65302c2 0x19402a4039815e 0x1b6c0c180210062 0x110c16381610f6a) (w 0xe400384090ca2 0xe600083e30156 0xf625680af0c91 0x19d4000404180be))) (q (q (w 0x56020801500ab 0x2e201ec03d0129 0x44c0bf80fb025a 0x41f1805502c2) (w 0x190402c86228083 0x541cb803d0082 0x19c31c86ab0072 0xa0414882690ec6)) (q (w 0x28c14682930e22 0x13c42b580b4802b 0x147c292867d0cf6 0xa4c38886450cf2) (w 0x18f201cc269051a 0x18d41f582890846 0x108c334403d8c7e 0x8a2020c409087e))))))) (q (q (q (q (q (q (w 0x8643a840558152 0xc402a800f0c9a 0x60c36d8021025a 0x19d4163816102fe) (w 0xf435580070082 0xf8c3b180670072 0xa4413480a30002 0xa3414987110502)) (q (w 0x8c0408003002a 0x9cc27140038cb2 0x1e1bc880306c2 0x10ec14480090ca1) (w 0x19a435283ff081a 0x191402283e30cc6 0x1a742d287ec8013 0x15a410484cf0b26))) (q (q (w 0xc241b0806b0ada 0x4d41d986d7060e 0x160200ac3e90106 0x6cc26785b90fc2) (w 0xf040c885970b1e 0xffc20684730902 0x123c245802f0612 0x1e00380530dae)) (q (w 0x198c09a83e90766 0xc23586910106 0x20c003402188ba 0x4d41d987b10c06) (w 0xc01083e30cc6 0xaac02b8702800f 0xc00386630ca2 0x3e2003c6450012)))) (q (q (q (w 0xffc2c9800987d2 0x4d411485530a46 0x34c0da80048043 0x169414d8193053a) (w 0x82400a869d0b06 0xc243f3867b0b26 0x11cc240851f0a46 0xecc01082290dae)) (q (w 0x9a4172813507d2 0x1a4433180830006 0x1c215845d08de 0x198c0308650800b) (w 0x163338645000a 0x113422781a90e99 0x143c783f50812 0x20a41508502800b))) (q (q (w 0x4cc28887030f4e 0xd84035856d025e 0x199a003c159040a 0x1622002c639000a) (w 0x78433740158fc2 0x1a941ff80088047 0x4d4114826b0046 0x1f842b4859309a2)) (q (w 0x261b0856d099e 0x82400483e9003d 0x42004c13500d6 0xd84004856d04d2) (w 0x16c42184009826a 0x1a941ff80508023 0x9cc30d861f07e2 0x133c09a822904d2))))) (q (q (q (q (w 0x18430940318ada 0x1a4c13480208073 0x198c1c4866908fa 0x14c1ff8010807b) (w 0x332008c3f1091e 0x1a0c10483e501ea 0x11cc28f87e70dda 0x4413480210452)) (q (w 0x105c36b8309060e 0xfc40f481350766 0x1994008c0030962 0x14331803d0712) (w 0x1062138728807b 0x14e1bc86930cd1 0x82410381930045 0x148c3f3829d0972))) (q (q (w 0x8a4239847d0902 0xecc02982690042 0xd8c184813505ca 0x2600180090062) (w 0x13cc3d880c50c09 0x1c2b6865303b2 0x102010c00306c2 0x16ec0c7831b0362)) (q (w 0x116c01083790d26 0xb94004866d08fa 0x100c0f040098006 0x144104820709a2) (w 0xd84035801f0ada 0x4200fc3f1026a 0xc332801f06f2 0x9cc08387248023)))) (q (q (q (w 0x4c3d88652803f 0xfb4139801f0c0a 0x19ac30c81e90962 0x1401e80090022) (w 0xff43d240098006 0x20c34880050cd2 0x19dc3df40118012 0x11cc103801a8027)) (q (w 0x100c24386c91092 0x56c261801307fe 0x12c41d984170b32 0x4d433281e907e2) (w 0x141c480110cc6 0x2403e80890006 0x18643d880388023 0x2404380110096))) (q (q (w 0x1ec00140098c72 0xb5441c81c48023 0x19ec1bc84870822 0x31408184e90e3e) (w 0x19a4328842d08fa 0x18a2008c0030022 0x9a42088673014e 0x1c1bc848b090e)) (q (w 0x1ec423e845b0ca2 0xc00886690c06 0x121a003c009076e 0xc7a008c40f0716) (w 0x441a283ab0736 0x180c30b88030246 0x24348866908fa 0x18e400380870106)))))) (q (q (q (q (q (w 0x460218084800f 0x1622009c2090179 0xbc17787e1055e 0x15b435182b1099e) (w 0x6e3928107006a 0xeb41a988050109 0x11fc207831f073e 0x200c08a881f091e)) (q (w 0xc13482730c2e 0xca406f401f8156 0x14942b5836106c6 0xbbc1b282af002a) (w 0x22c2a185710bbe 0xc25881e9076e 0x7c39281070026 0x7a407b86290022))) (q (q (w 0x4600183b70962 0xffc2d984170869 0xeb424785690696 0x185c4018035022a) (w 0x12c40f4826904e6 0xe341c9838f0036 0x18a40f484b10022 0x4600180f70cca)) (q (w 0x7400182ab0995 0x180c25887b10ca2 0xedc00180110cca 0x18e40028009000e) (w 0xaac1c680c88013 0x105c32883ab0696 0x1ec409183b107da 0x185c40181e90962)))) (q (q (q (w 0x1a4431c86650c06 0xc0048083010e 0x1c9a002c007000a 0x1432240078b6a) (w 0x2605082ee800b 0x92a008c3f50051 0x52404b804700da 0x117425f85e10462)) (q (w 0x9a439240138422 0x1d5c07982d4802b 0x11743a88037035a 0x6e00286690422) (w 0x7614c80910d51 0x463c7844f0021 0x13a4371867d0e55 0x41c05883db071a))) (q (q (w 0xc2ed81590c2e 0x180c328847d08b6 0x1400d86690c72 0x1b9200dc6690f6e) (w 0x35200fc2990712 0x1e8404b818b001a 0x84422e85e10462 0x124c24c84ec801b)) (q (w 0xf6c27486ed0eaa 0x11c12481510162 0x41c0068269052e 0x18a41f4801f0c2e) (w 0x2ac22e82110cc6 0x52006c00301ee 0xf1c2474015820e 0x8614c8389097e))))) (q (q (q (q (w 0x8400980150c2d 0x18a433281e90962 0x3dc006878f0356 0x17422e80030156) (w 0x3600d800508ba 0x4542d386cf0055 0xcc41a9831e8027 0x132c2f8838d075a)) (q (w 0x4c33284b1016e 0xa642d38115091e 0x18a415586171006 0x1fe2009c00301ee) (w 0x41c05884e90cfa 0xc32882ab0026 0x179422485308027 0x5620b80c10b36))) (q (q (w 0xfc08481e70a19 0x274027868b0be2 0x534119808d001e 0x1a007c11b0076) (w 0xa5c0078629072e 0x114408b861704d2 0xfa4348846f003e 0xaac008866302b2)) (q (w 0x4c30180030ca2 0x1e002801b001a 0x1cd43ff82690011 0x46c1d783fd0696) (w 0x54348838d08e2 0xaac0ac83ed082e 0x18a40f480130c06 0x1c33284b10d0a)))) (q (q (q (w 0x6c00686510006 0x92003c639000a 0x1c022800987c6 0x6ac328400d8006) (w 0x3e00180070012 0x4e00180750c89 0x4c00180090099 0x4e003800d001e)) (q (w 0xf6c38f833d004d 0x185c08380930f92 0x5c331844d0bb6 0xaac004816908da) (w 0x3c006804d0006 0x1c00180090026 0xe7439187ee800f 0x1e0038666801b))) (q (q (w 0xde4182820f0919 0x4e06b82f4801f 0x1400380790c05 0x53408d800a802b) (w 0x8cc38c80c3017e 0x1ec423784510b1a 0x1c24301400b86da 0x1dc0058014802f)) (q (w 0x1942005c005000e 0x1a84009401b8f62 0x199425881e902b2 0x19a415586390c2e) (w 0xf8c119812d0036 0x11c40088451003a 0x2c00a836d08de 0x14001800700ee))))))))) (q (q (q (q (w 0x11f42ed80168017 0x1c002800b0f6e 0x185c0438644800b 0x1600286668017) (w 0x180c00380830c89 0xc00487e88023 0x27a008c0050022 0xc003800900f2)) (q (w 0x1633380050022 0xf8c375800f06c1 0x119c2e286a30002 0x2940024007800a) (w 0x198c03380048013 0x8a409681a0801f 0x1c1b18269060a 0x173c26784090012))) (q (q (w 0x1423385c50d46 0x1c4227800c800f 0x102423e8553025a 0x19a43f783890016) (w 0x1e32006c00f0012 0x3b400c881b0136 0x2c1c48123019e 0x5c2005c0770c06)) (q (w 0xac415582050066 0x12bc23385cf099e 0x124134800b0ca2 0x171403e80830d46) (w 0x342578467000e 0x1400083e30006 0x3c1db800902d2 0xb418f40038c8a)))) (w 0xe041c284530e9a 0x3c0a380cf00e2 0xfac33280090006 0x50002)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h11 h28 h36 h42 h43 h44 h51 h58 h59 h62 h92 h100 h112 h122 h128
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u48 := (R u112 Z2435 112)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u126 := (R (R (R Z4112 u36 36) u62 62) u100 100)
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s800403 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1226,Z2765,Z3925⟩,⟨(R u42 Z474 42),(R u126 Z1530 126),(R u126 (R u121 Z3138 121) 126),(R u42 Z474 42)⟩,⟨Z782,(R (R Z1657 u92 92) u128 128),Z3489,Z782⟩,⟨(R Z1039 u92 92),(R u126 (R u112 Z2358 112) 126),Z3747,(R Z1039 u92 92)⟩⟩,⟨⟨(R u65 Z64 65),Z1305,Z2840,Z3963⟩,⟨Z546,Z1554,(R Z3236 u59 59),Z546⟩,⟨Z815,Z1905,Z3564,Z815⟩,⟨Z1102,(R u112 Z2418 112),Z3813,Z1102⟩⟩,⟨⟨Z146,(R (R (R Z1365 u11 11) u28 28) u59 59),(R Z2909 u128 128),Z4034⟩,⟨(R Z616 u92 92),Z1580,Z3323,(R Z616 u92 92)⟩,⟨Z920,(R u37 Z1972 37),Z3614,Z920⟩,⟨(R u85 Z1156 85),(R Z2563 u58 58),Z3854,(R u85 Z1156 85)⟩⟩,⟨⟨(R Z349 u69 69),(R u85 Z1482 85),Z3052,Z4078⟩,⟨Z710,Z1600,Z3403,Z710⟩,⟨Z967,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3690,Z967⟩,⟨Z1195,(R (R u51 Z2619 51) u59 59),Z3883,Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u57 Z1245 57),(R u126 Z2790 126),Z3937⟩,⟨(R u42 Z479 42),Z1537,(R (R u126 (R Z3206 u122 122) 126) u128 128),(R u42 Z479 42)⟩,⟨Z791,(R u42 Z1732 42),Z3508,Z791⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u126 (R u112 Z2371 112) 126),Z3756,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1314 u28 28) u58 58),(R (R Z2858 u115 115) u117 117),(R (R Z3969 u36 36) u100 100)⟩,⟨(R Z564 u107 107),Z1559,(R Z3261 u128 128),(R Z564 u107 107)⟩,⟨(R u112 Z822 112),(R u37 Z1910 37),Z3572,(R u112 Z822 112)⟩,⟨(R u85 Z1107 85),(R (R u112 Z2482 112) u128 128),Z3822,(R u85 Z1107 85)⟩⟩,⟨⟨Z158,(R Z1389 u92 92),(R u57 Z2927 57),Z4046⟩,⟨Z622,Z1585,Z3331,Z622⟩,⟨Z927,(R u101 Z2000 101),Z3620,Z927⟩,⟨(R u85 Z1167 85),(R Z2588 u122 122),Z3861,(R u85 Z1167 85)⟩⟩,⟨⟨(R u1 Z414 1),Z1500,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R (R Z4113 u36 36) u100 100)⟩,⟨Z734,Z1614,Z3432,Z734⟩,⟨Z989,(R (R (R u43 (R (R Z2193 u11 11) u41 41) 43) u44 44) u59 59),Z3712,Z989⟩,⟨Z1200,(R u51 Z2651 51),Z3895,Z1200⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1265 121),(R u126 Z2797 126),Z3944⟩,⟨Z497,(R u126 Z1541 126),Z3211,Z497⟩,⟨Z804,(R u51 (R u43 Z1785 43) 51),Z3515,Z804⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u43 Z2395 43),Z3776,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1337 u92 92) u122 122),Z2881,Z3980⟩,⟨(R (R (R Z588 u11 11) u28 28) u44 44),Z1563,Z3273,(R (R (R Z588 u11 11) u28 28) u44 44)⟩,⟨Z896,(R u101 Z1934 101),Z3579,Z896⟩,⟨(R u85 Z1111 85),(R (R u112 Z2487 112) u128 128),Z3827,(R u85 Z1111 85)⟩⟩,⟨⟨Z175,(R u21 Z1449 21),(R u121 Z2938 121),(R (R Z4053 u36 36) u100 100)⟩,⟨(R Z669 u69 69),Z1589,Z3341,(R Z669 u69 69)⟩,⟨Z936,(R u112 Z2045 112),Z3641,Z936⟩,⟨(R u85 Z1171 85),(R Z2593 u122 122),Z3866,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z441 65),Z1511,(R (R (R Z3104 u92 92) u122 122) u128 128),Z4166⟩,⟨Z751,(R Z1629 u28 28),Z3437,Z751⟩,⟨Z995,(R u37 Z2278 37),Z3718,Z995⟩,⟨Z1214,Z2660,(R (R Z3906 u36 36) u100 100),Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z1277 121),Z2814,Z3953⟩,⟨Z539,(R u126 Z1545 126),Z3231,Z539⟩,⟨Z809,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3524,Z809⟩,⟨(R u21 Z1081 21),(R Z2406 u48 48),Z3784,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1341,Z2885,(R (R Z4022 u36 36) u100 100)⟩,⟨Z595,Z1570,Z3318,Z595⟩,⟨Z901,Z1958,Z3609,Z901⟩,⟨(R u21 Z1133 21),Z2551,Z3833,(R u21 Z1133 21)⟩⟩,⟨⟨(R Z323 u5 5),(R u21 Z1461 21),(R (R u121 Z2945 121) u122 122),(R (R Z4067 u36 36) u100 100)⟩,⟨Z684,Z1596,Z3359,Z684⟩,⟨(R u51 Z945 51),(R (R (R Z2112 u97 97) u106 106) u107 107),Z3666,(R u51 Z945 51)⟩,⟨Z1189,(R u51 Z2613 51),Z3875,Z1189⟩⟩,⟨⟨(R u42 Z463 42),(R Z1523 u62 62),(R u57 Z3124 57),(R u42 Z463 42)⟩,⟨Z775,Z1634,Z3458,Z775⟩,⟨(R Z1015 u28 28),Z2329,Z3724,(R Z1015 u28 28)⟩,⟨Z1219,Z2688,Z3919,Z1219⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1235,Z2766,(R (R Z3928 u36 36) u100 100)⟩,⟨(R u42 Z475 42),Z1532,(R u121 Z3144 121),(R u42 Z475 42)⟩,⟨Z783,(R (R Z1658 u92 92) u128 128),Z3491,Z783⟩,⟨(R Z1040 u92 92),(R u126 Z2365 126),Z3749,(R Z1040 u92 92)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1310 u28 28) u58 58),Z2841,Z3964⟩,⟨Z550,Z1556,(R Z3258 u128 128),Z550⟩,⟨(R u112 Z816 112),(R u37 Z1906 37),Z3568,(R u112 Z816 112)⟩,⟨(R u85 Z1103 85),(R Z2434 u107 107),Z3816,(R u85 Z1103 85)⟩⟩,⟨⟨Z149,(R (R (R Z1366 u11 11) u28 28) u59 59),(R Z2911 u128 128),Z4035⟩,⟨(R Z617 u92 92),Z1582,Z3325,(R Z617 u92 92)⟩,⟨Z922,(R u37 Z1974 37),Z3615,Z922⟩,⟨(R u85 Z1157 85),(R Z2565 u58 58),Z3858,(R u85 Z1157 85)⟩⟩,⟨⟨Z377,(R u85 Z1487 85),(R (R (R Z3073 u44 44) u58 58) u59 59),(R (R Z4106 u36 36) u100 100)⟩,⟨Z719,Z1603,Z3408,Z719⟩,⟨Z968,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3694,Z968⟩,⟨Z1196,Z2647,Z3885,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u57 Z1248 57),(R u126 Z2793 126),Z3939⟩,⟨Z480,Z1538,(R (R u126 (R Z3207 u122 122) 126) u128 128),Z480⟩,⟨Z794,(R (R Z1735 u33 33) u36 36),Z3509,Z794⟩,⟨(R u85 Z1060 85),(R u126 Z2375 126),Z3757,(R u85 Z1060 85)⟩⟩,⟨⟨Z88,Z1320,Z2859,Z3973⟩,⟨Z565,Z1560,(R Z3262 u128 128),Z565⟩,⟨(R u112 Z823 112),(R u37 Z1911 37),Z3574,(R u112 Z823 112)⟩,⟨(R u85 Z1108 85),(R (R u112 Z2484 112) u128 128),Z3823,(R u85 Z1108 85)⟩⟩,⟨⟨(R Z163 u36 36),(R Z1390 u92 92),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z4047⟩,⟨(R Z642 u5 5),Z1586,Z3333,(R Z642 u5 5)⟩,⟨(R Z930 u81 81),Z2011,Z3632,(R Z930 u81 81)⟩,⟨(R u85 Z1168 85),(R Z2589 u122 122),Z3862,(R u85 Z1168 85)⟩⟩,⟨⟨(R (R Z429 u11 11) u41 41),Z1501,(R (R Z3099 u122 122) u128 128),Z4144⟩,⟨(R Z745 u11 11),Z1626,Z3433,(R Z745 u11 11)⟩,⟨Z990,(R (R (R u43 (R (R Z2194 u11 11) u41 41) 43) u44 44) u59 59),Z3713,Z990⟩,⟨Z1201,(R u51 Z2652 51),Z3896,Z1201⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1268 121),(R Z2802 u117 117),Z3945⟩,⟨Z499,(R u126 Z1542 126),Z3219,Z499⟩,⟨Z806,(R u37 Z1873 37),Z3517,Z806⟩,⟨Z1076,(R u43 Z2399 43),Z3780,Z1076⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1338 u92 92) u122 122),Z2882,Z4017⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z1565,Z3282,(R (R (R Z589 u11 11) u28 28) u44 44)⟩,⟨Z897,(R u101 Z1936 101),Z3598,Z897⟩,⟨Z1129,(R u57 (R u51 Z2490 51) 57),Z3829,Z1129⟩⟩,⟨⟨Z181,(R u21 Z1452 21),(R u121 Z2939 121),Z4057⟩,⟨Z671,Z1591,Z3351,Z671⟩,⟨Z941,(R u112 Z2046 112),Z3661,Z941⟩,⟨Z1182,(R u51 Z2604 51),Z3868,Z1182⟩⟩,⟨⟨(R u65 Z443 65),Z1512,Z3105,(R u65 Z443 65)⟩,⟨Z772,Z1630,Z3439,Z772⟩,⟨(R Z1011 u28 28),(R u37 Z2284 37),Z3719,(R Z1011 u28 28)⟩,⟨Z1215,Z2662,Z3910,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1288,Z2815,Z3957⟩,⟨Z541,(R u126 Z1546 126),(R Z3232 u59 59),Z541⟩,⟨(R u112 Z810 112),(R u101 Z1889 101),Z3528,(R u112 Z810 112)⟩,⟨(R u21 Z1083 21),(R u112 Z2411 112),Z3787,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1352,Z2886,Z4026⟩,⟨(R Z612 u92 92),Z1571,Z3319,(R Z612 u92 92)⟩,⟨Z903,(R u37 Z1960 37),Z3610,Z903⟩,⟨(R u21 Z1140 21),Z2557,Z3835,(R u21 Z1140 21)⟩⟩,⟨⟨(R Z326 u5 5),(R u21 Z1462 21),(R u121 Z3026 121),Z4071⟩,⟨Z687,Z1597,Z3385,Z687⟩,⟨(R u51 Z946 51),(R u42 Z2135 42),Z3668,(R u51 Z946 51)⟩,⟨Z1190,(R (R u51 Z2615 51) u59 59),Z3880,Z1190⟩⟩,⟨⟨(R u42 Z466 42),(R Z1524 u62 62),(R (R Z3129 u53 53) u62 62),(R u42 Z466 42)⟩,⟨Z777,(R (R Z1654 u92 92) u128 128),Z3467,Z777⟩,⟨Z1031,(R u42 Z2336 42),Z3742,Z1031⟩,⟨Z1221,Z2691,Z3922,Z1221⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z1239 57),(R (R Z2777 u53 53) u62 62),Z3932⟩,⟨(R u42 Z477 42),(R u126 Z1533 126),(R u126 Z3204 126),(R u42 Z477 42)⟩,⟨Z788,Z1712,Z3495,Z788⟩,⟨(R Z1041 u92 92),(R u126 (R u112 Z2369 112) 126),Z3752,(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1311 u28 28) u58 58),Z2842,Z3965⟩,⟨Z555,Z1557,(R Z3259 u128 128),Z555⟩,⟨(R u112 Z819 112),(R u37 Z1907 37),Z3569,(R u112 Z819 112)⟩,⟨(R u85 Z1104 85),(R u112 Z2468 112),Z3817,(R u85 Z1104 85)⟩⟩,⟨⟨Z152,Z1384,(R u57 Z2923 57),(R (R Z4038 u36 36) u100 100)⟩,⟨Z619,Z1583,Z3327,Z619⟩,⟨Z923,(R u101 Z1986 101),Z3616,Z923⟩,⟨(R u85 Z1159 85),(R Z2567 u58 58),Z3859,(R u85 Z1159 85)⟩⟩,⟨⟨Z397,(R u85 Z1488 85),(R (R (R Z3074 u28 28) u58 58) u59 59),(R (R Z4110 u36 36) u100 100)⟩,⟨Z720,Z1606,Z3410,Z720⟩,⟨Z970,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3707,Z970⟩,⟨Z1197,(R u51 Z2648 51),Z3886,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1251 57),(R u126 Z2794 126),Z3940⟩,⟨Z488,(R u126 Z1539 126),(R u126 (R Z3209 u122 122) 126),Z488⟩,⟨(R Z799 u48 48),(R (R (R Z1760 u97 97) u100 100) u106 106),Z3510,(R Z799 u48 48)⟩,⟨(R u85 Z1062 85),Z2382,Z3763,(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1331,Z2863,Z3977⟩,⟨Z576,Z1561,Z3269,Z576⟩,⟨Z883,(R u37 Z1912 37),Z3577,Z883⟩,⟨(R u85 Z1109 85),(R (R u112 Z2485 112) u128 128),Z3825,(R u85 Z1109 85)⟩⟩,⟨⟨(R Z164 u36 36),(R Z1391 u92 92),(R u121 Z2935 121),Z4049⟩,⟨Z645,Z1587,Z3337,Z645⟩,⟨(R Z932 u81 81),(R (R Z2032 u36 36) u48 48),Z3635,(R Z932 u81 81)⟩,⟨(R u85 Z1169 85),(R Z2591 u122 122),Z3863,(R u85 Z1169 85)⟩⟩,⟨⟨(R u65 Z434 65),Z1503,(R (R (R Z3100 u92 92) u122 122) u128 128),Z4147⟩,⟨(R Z747 u11 11),(R Z1627 u28 28),Z3434,(R Z747 u11 11)⟩,⟨Z992,(R u112 Z2268 112),Z3715,Z992⟩,⟨Z1202,(R u51 Z2654 51),Z3897,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1271 121),Z2806,Z3946⟩,⟨Z502,Z1543,Z3225,Z502⟩,⟨(R u112 Z807 112),(R u37 Z1875 37),Z3521,(R u112 Z807 112)⟩,⟨(R u21 Z1077 21),(R u43 Z2400 43),Z3782,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1339 u122 122),Z2883,Z4018⟩,⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z1566,(R (R Z3288 u48 48) u62 62),(R (R (R Z590 u11 11) u28 28) u44 44)⟩,⟨Z898,(R u101 Z1937 101),Z3602,Z898⟩,⟨(R u21 Z1130 21),(R (R (R (R Z2537 u81 81) u97 97) u115 115) u117 117),Z3830,(R u21 Z1130 21)⟩⟩,⟨⟨(R Z189 u100 100),(R u21 Z1455 21),(R u121 Z2941 121),Z4061⟩,⟨Z681,Z1592,Z3352,Z681⟩,⟨(R u51 Z943 51),(R u112 Z2051 112),Z3663,(R u51 Z943 51)⟩,⟨Z1187,(R u51 Z2606 51),Z3871,Z1187⟩⟩,⟨⟨(R u65 Z447 65),Z1514,(R u57 Z3117 57),(R u65 Z447 65)⟩,⟨Z773,(R Z1631 u28 28),Z3443,Z773⟩,⟨(R Z1013 u28 28),(R u37 Z2285 37),Z3721,(R Z1013 u28 28)⟩,⟨Z1216,Z2684,Z3914,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1293,(R u51 Z2823 51),Z3958⟩,⟨Z543,Z1547,(R Z3233 u59 59),Z543⟩,⟨(R u112 Z812 112),(R u101 Z1891 101),Z3560,(R u112 Z812 112)⟩,⟨(R u21 Z1085 21),(R u112 Z2416 112),Z3789,(R u21 Z1085 21)⟩⟩,⟨⟨Z139,(R (R Z1363 u28 28) u59 59),Z2888,Z4030⟩,⟨(R Z614 u92 92),Z1572,Z3321,(R Z614 u92 92)⟩,⟨(R Z906 u17 17),(R u37 Z1969 37),Z3612,(R Z906 u17 17)⟩,⟨(R u21 Z1142 21),Z2560,Z3840,(R u21 Z1142 21)⟩⟩,⟨⟨Z345,(R u21 Z1464 21),(R u121 Z3029 121),Z4075⟩,⟨Z690,Z1598,Z3390,Z690⟩,⟨(R u51 Z954 51),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3670,(R u51 Z954 51)⟩,⟨Z1193,(R (R u51 Z2616 51) u59 59),Z3881,Z1193⟩⟩,⟨⟨(R u42 Z469 42),Z1527,(R u126 (R u121 Z3132 121) 126),(R u42 Z469 42)⟩,⟨Z778,(R (R Z1655 u92 92) u128 128),Z3475,Z778⟩,⟨(R Z1036 u92 92),(R u42 Z2347 42),Z3745,(R Z1036 u92 92)⟩,⟨Z1222,(R (R Z2696 u100 100) u115 115),Z3923,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u57 Z1242 57),(R (R Z2778 u53 53) u62 62),Z3936⟩,⟨(R u42 Z478 42),(R u126 Z1536 126),(R (R u126 (R Z3205 u122 122) 126) u128 128),(R u42 Z478 42)⟩,⟨Z789,(R u42 Z1729 42),Z3496,Z789⟩,⟨(R u21 Z1046 21),(R u112 Z2370 112),Z3754,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1312 u28 28) u58 58),(R (R Z2855 u115 115) u117 117),Z3966⟩,⟨(R Z560 u107 107),Z1558,(R Z3260 u128 128),(R Z560 u107 107)⟩,⟨(R u112 Z821 112),(R u37 Z1908 37),Z3570,(R u112 Z821 112)⟩,⟨(R u85 Z1106 85),(R u112 Z2474 112),Z3821,(R u85 Z1106 85)⟩⟩,⟨⟨Z155,(R Z1388 u92 92),(R u57 Z2925 57),Z4042⟩,⟨Z621,Z1584,Z3328,Z621⟩,⟨Z924,(R u101 Z1998 101),Z3619,Z924⟩,⟨(R u85 Z1166 85),Z2580,Z3860,(R u85 Z1166 85)⟩⟩,⟨⟨Z406,Z1496,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59),(R (R Z4111 u36 36) u100 100)⟩,⟨Z723,Z1609,Z3412,Z723⟩,⟨(R (R Z985 u81 81) u115 115),(R (R u43 (R (R Z2192 u11 11) u41 41) 43) u44 44),Z3708,(R (R Z985 u81 81) u115 115)⟩,⟨Z1199,(R u51 Z2649 51),Z3888,Z1199⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1256 u17 17),(R u126 Z2796 126),Z3943⟩,⟨Z491,Z1540,(R (R u126 (R Z3210 u122 122) 126) u128 128),Z491⟩,⟨(R Z800 u48 48),(R u51 (R u43 Z1782 43) 51),Z3512,(R Z800 u48 48)⟩,⟨(R u85 Z1066 85),(R u43 Z2394 43),Z3775,(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1336 u92 92) u122 122),Z2880,Z3978⟩,⟨(R (R Z587 u11 11) u44 44),Z1562,Z3271,(R (R Z587 u11 11) u44 44)⟩,⟨Z894,(R u37 Z1913 37),Z3578,Z894⟩,⟨(R u85 Z1110 85),(R (R u112 Z2486 112) u128 128),Z3826,(R u85 Z1110 85)⟩⟩,⟨⟨Z172,(R Z1392 u92 92),(R u121 Z2936 121),Z4050⟩,⟨Z648,Z1588,Z3339,Z648⟩,⟨(R Z934 u81 81),(R (R Z2033 u36 36) u48 48),Z3637,(R Z934 u81 81)⟩,⟨(R u85 Z1170 85),(R Z2592 u122 122),Z3864,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z437 65),Z1506,(R (R (R Z3101 u92 92) u122 122) u128 128),Z4164⟩,⟨(R Z749 u11 11),(R Z1628 u28 28),Z3436,(R Z749 u11 11)⟩,⟨Z993,(R (R (R Z2273 u100 100) u106 106) u107 107),Z3716,Z993⟩,⟨Z1213,(R u51 Z2656 51),Z3902,Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u121 Z1274 121),(R u51 Z2811 51),(R (R Z3949 u36 36) u100 100)⟩,⟨(R Z507 u106 106),(R u126 Z1544 126),Z3227,(R Z507 u106 106)⟩,⟨Z808,(R u37 Z1879 37),Z3522,Z808⟩,⟨(R u21 Z1080 21),(R u43 Z2401 43),Z3783,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1340 u92 92) u122 122),Z2884,Z4019⟩,⟨(R (R Z591 u28 28) u44 44),Z1569,Z3317,(R (R Z591 u28 28) u44 44)⟩,⟨Z899,(R u101 Z1939 101),Z3608,Z899⟩,⟨(R u21 Z1131 21),Z2541,Z3832,(R u21 Z1131 21)⟩⟩,⟨⟨Z309,(R u21 Z1458 21),(R u121 Z2943 121),Z4064⟩,⟨Z683,Z1595,Z3353,Z683⟩,⟨Z944,(R u112 Z2057 112),Z3665,Z944⟩,⟨Z1188,(R u51 Z2610 51),Z3872,Z1188⟩⟩,⟨⟨Z459,Z1517,(R u57 Z3118 57),Z459⟩,⟨Z774,(R Z1632 u28 28),Z3449,Z774⟩,⟨(R Z1014 u28 28),(R u37 Z2290 37),Z3722,(R Z1014 u28 28)⟩,⟨Z1217,Z2686,Z3918,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1296,(R Z2830 u53 53),Z3960⟩,⟨Z544,Z1553,(R Z3234 u59 59),Z544⟩,⟨(R u112 Z813 112),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3563,(R u112 Z813 112)⟩,⟨(R u21 Z1086 21),(R u112 Z2417 112),Z3810,(R u21 Z1086 21)⟩⟩,⟨⟨Z141,(R (R (R Z1364 u11 11) u28 28) u59 59),(R Z2907 u128 128),Z4033⟩,⟨(R Z615 u92 92),Z1577,Z3322,(R Z615 u92 92)⟩,⟨(R Z908 u17 17),(R u37 Z1970 37),Z3613,(R Z908 u17 17)⟩,⟨(R u21 Z1144 21),(R Z2562 u58 58),Z3841,(R u21 Z1144 21)⟩⟩,⟨⟨(R Z348 u69 69),(R u85 Z1475 85),(R u121 Z3038 121),Z4076⟩,⟨Z692,Z1599,Z3399,Z692⟩,⟨(R u51 Z956 51),(R (R u42 (R Z2139 u41 41) 42) u44 44),Z3689,(R u51 Z956 51)⟩,⟨Z1194,(R (R u51 Z2618 51) u59 59),Z3882,Z1194⟩⟩,⟨⟨(R u42 Z472 42),Z1529,(R u126 (R u121 Z3137 121) 126),(R u42 Z472 42)⟩,⟨Z780,(R Z1656 u128 128),Z3488,Z780⟩,⟨(R Z1037 u92 92),(R (R Z2353 u48 48) u62 62),Z3746,(R Z1037 u92 92)⟩,⟨Z1223,Z2753,Z3924,Z1223⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
