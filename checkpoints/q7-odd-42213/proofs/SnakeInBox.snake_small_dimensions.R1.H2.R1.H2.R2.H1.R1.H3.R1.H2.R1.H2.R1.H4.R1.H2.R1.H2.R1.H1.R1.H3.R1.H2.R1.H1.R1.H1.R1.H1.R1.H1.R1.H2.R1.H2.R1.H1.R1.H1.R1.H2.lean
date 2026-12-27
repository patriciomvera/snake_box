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
private def s1652298 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1482805) (lf 8523735119) (lf 9518817198302440767492)) (node (lf 3556941829) (lf 69823216705567) (lf 1148555360443547838) (lf 3556941829)) (node (lf 35736342732825) (lf 14027432133) (lf 10469859356) (lf 35736342732825)) (node (lf 1044931881915941000) (lf 120960776274080) (lf 13087719478) (lf 1044931881915941000))) (node (node (lf 11074183301) (lf 3691397158) (lf 1007715) (lf 11074183301)) (node (lf 819742003734659206) (lf 140200551768223) (lf 3162443) (lf 819742003734659206)) (node (lf 12953329817) (lf 12396716465226540220432) (lf 16912728094) (lf 12953329817)) (node (lf 12684992677) (lf 7382827106) (lf 139650862661696) (lf 12684992677))) (node (node (lf 2751602697) (lf 16845889723) (lf 2039929) (lf 2751602697)) (node (lf 17044376608787) (lf 106115489988768) (lf 13087408144) (lf 17044376608787)) (node (lf 99517413531813) (lf 14967087323) (lf 16107462768) (lf 99517413531813)) (node (lf 16040583343) (lf 136905372803301) (lf 16108052592) (lf 16040583343))) (node (node (lf 7674638256168252850312) (lf 139101174472885) (lf 17114816699) (lf 7674638256168252850312)) (node (lf 8117414157133615939732) (lf 6979977224) (lf 10201423896) (lf 8117414157133615939732)) (node (lf 96218610196615) (lf 6375989279) (lf 136350717116456) (lf 96218610196615)) (node (lf 106114751766673) (lf 62129722662957) (lf 106114751766673) (lf 106114751766673)))) (node (node (node (lf 1597573) (lf 32988906012692) (lf 140203773255855) (lf 1597573)) (node (lf 99516339658901) (lf 140200686117051) (lf 70927023808625) (lf 99516339658901)) (node (lf 10805829789) (lf 15906611405) (lf 16912711708) (lf 10805829789)) (node (lf 1925293) (lf 486445941139456068) (lf 131953610063926) (lf 1925293))) (node (node (lf 1105927) (lf 105015642742935) (lf 2056439) (lf 1105927)) (node (lf 1677885448) (lf 35738356260897) (lf 3178845) (lf 1677885448)) (node (lf 319523) (lf 14027432081) (lf 12080021539) (lf 319523)) (node (lf 15906349229) (lf 1908841) (lf 16643981379) (lf 15906349229))) (node (node (lf 92919001391241) (lf 35738221977645) (lf 991336) (lf 92919001391241)) (node (lf 102815008792731) (lf 1728707) (lf 139647641436176) (lf 102815008792731)) (node (lf 125905424130181) (lf 6241755165) (lf 2064547) (lf 125905424130181)) (node (lf 62126769446957) (lf 136355549880548) (lf 2064619) (lf 62126769446957))) (node (node (lf 14161191059) (lf 103915996946589) (lf 139104999932092) (lf 14161191059)) (node (lf 423372451981025306) (lf 1695949) (lf 16912678936) (lf 423372451981025306)) (node (lf 1384489) (lf 17114587343) (lf 105565196386356) (lf 1384489)) (node (lf 7084346957107568115856) (lf 139104396091597) (lf 7084346957107568115856) (lf 7084346957107568115856)))) (node (node (node (lf 1335443) (lf 103366241173668) (lf 70926084186193) (lf 1335443)) (node (lf 87421443301523) (lf 140200686117039) (lf 3293443) (lf 87421443301523)) (node (lf 106113677910161) (lf 14966989007) (lf 92369580261406) (lf 106113677910161)) (node (lf 1532067) (lf 130307766132963) (lf 12885450816) (lf 1532067))) (node (node (lf 11208351879) (lf 1107989974220161174) (lf 2056419) (lf 11208351879)) (node (lf 119307280507029) (lf 576496490592469024) (lf 3309933) (lf 119307280507029)) (node (lf 1368227) (lf 753732) (lf 12885426211) (lf 1368227)) (node (lf 7449468967) (lf 7047258153) (lf 17046683715) (lf 7449468967))) (node (node (lf 112710479093893) (lf 106115557187765) (lf 136905708339416) (lf 112710479093893)) (node (lf 981886983952621714) (lf 827461) (lf 10939990040) (lf 981886983952621714)) (node (lf 8412490009117514285188) (lf 139103053766813) (lf 100066832859176) (lf 8412490009117514285188)) (node (lf 62126769446929) (lf 909419) (lf 16913399920) (lf 62126769446929))) (node (node (lf 1677893651) (lf 7084401006900703232156) (lf 70927023825007) (lf 1677893651)) (node (lf 8191075032088930599054) (lf 1794255) (lf 10940022812) (lf 8191075032088930599054)) (node (lf 468400752277356552) (lf 14967087321) (lf 12080472116) (lf 468400752277356552)) (node (lf 3691421747) (lf 139104127393965) (lf 3691421747) (lf 3691421747)))) (node (node (node (lf 10000343173) (lf 103366241058964) (lf 1085498367919587536) (lf 10000343173)) (node (lf 100615582834823) (lf 140200551866527) (lf 3244331) (lf 100615582834823)) (node (lf 10805813401) (lf 1712209) (lf 125354929586206) (lf 10805813401)) (node (lf 4094009381) (lf 1044961022799544484) (lf 15772155968) (lf 4094009381))) (node (node (lf 1677795335) (lf 12819341499) (lf 1126035161941164210) (lf 1677795335)) (node (lf 972865490711134356) (lf 106115624304816) (lf 83572547584016) (lf 972865490711134356)) (node (lf 29140078370853) (lf 16711884953) (lf 15302156388) (lf 29140078370853)) (node (lf 12819226791) (lf 860201) (lf 131956697071716) (lf 12819226791))) (node (node (lf 113810124955783) (lf 139100906021045) (lf 8523833403) (lf 113810124955783)) (node (lf 51129505521685) (lf 5436383241) (lf 105563317338136) (lf 51129505521685)) (node (lf 2751782919) (lf 139103053652125) (lf 125355600674856) (lf 2751782919)) (node (lf 106114751783057) (lf 1958123) (lf 17047715966) (lf 106114751783057))) (node (node (lf 1677893637) (lf 35738356211743) (lf 576530578674532414) (lf 1677893637)) (node (lf 1318945) (lf 6241787981) (lf 105563585773596) (lf 1318945)) (node (lf 128104447385737) (lf 999920078052524192) (lf 16912908340) (lf 128104447385737)) (node (lf 12550840499) (lf 8523751535) (lf 12550840499) (lf 12550840499))))) (node (node (node (node (lf 1106053) (lf 29140480991253) (lf 140203907735759) (lf 1106053)) (node (lf 99516071190675) (lf 69823216672799) (lf 1148555359906676926) (lf 99516071190675)) (node (lf 35736342732817) (lf 15906513101) (lf 15771861020) (lf 35736342732817)) (node (lf 10994736881380318609442) (lf 827491) (lf 125356540198966) (lf 10994736881380318609442))) (node (node (lf 13221666949) (lf 4161200166) (lf 1007667) (lf 13221666949)) (node (lf 1253401) (lf 7084410014100092207262) (lf 3293515) (lf 1253401)) (node (lf 12953329809) (lf 16174948559) (lf 139648580960286) (lf 12953329809)) (node (lf 11611185293) (lf 60480119652390) (lf 15302418532) (lf 11611185293))) (node (node (lf 2751668233) (lf 9224227824150620029082) (lf 8590925928) (lf 2751668233)) (node (lf 32437673631771) (lf 565315) (lf 125353990062096) (lf 32437673631771)) (node (lf 125905692598437) (lf 14967070931) (lf 16643981347) (lf 125905692598437)) (node (lf 16040452239) (lf 132506789388457) (lf 16643981419) (lf 16040452239))) (node (node (lf 27489535688723) (lf 106115557073053) (lf 139104127525053) (lf 27489535688723)) (node (lf 8117414155484147122316) (lf 647245) (lf 15771828248) (lf 8117414155484147122316)) (node (lf 100616656707719) (lf 8523603999) (lf 16912810024) (lf 100616656707719)) (node (lf 132504104607917) (lf 13429734148749316948012) (lf 132504104607917) (lf 132504104607917)))) (node (node (node (lf 1204359) (lf 29140413874196) (lf 1080995317913600174) (lf 1204359)) (node (lf 99516071190661) (lf 106115691372719) (lf 70927023808577) (lf 99516071190661)) (node (lf 88521357598865) (lf 15906480269) (lf 139648446742556) (lf 88521357598865)) (node (lf 1433763) (lf 486445941139456036) (lf 136351656640566) (lf 1433763))) (node (node (lf 1006706695) (lf 135801968320663) (lf 2023651) (lf 1006706695)) (node (lf 2147688456) (lf 292768064666468384) (lf 3342685) (lf 2147688456)) (node (lf 417827) (lf 16174948497) (lf 12080930868) (lf 417827)) (node (lf 15906218125) (lf 7584161893) (lf 16644595832) (lf 15906218125))) (node (node (lf 86321394720901) (lf 35738221977629) (lf 136905708339416) (lf 86321394720901)) (node (lf 120407194837147) (lf 1859779) (lf 85772107743256) (lf 120407194837147)) (node (lf 125906229502117) (lf 1567303803656044572) (lf 17046683683) (lf 125906229502117)) (node (lf 35737416572945) (lf 131957033566376) (lf 17046683755) (lf 35737416572945))) (node (node (lf 10403111059) (lf 139100905971885) (lf 1139548160517701820) (lf 10403111059)) (node (lf 423372451981025294) (lf 1794253) (lf 139648178307096) (lf 423372451981025294)) (node (lf 468400752277372964) (lf 14966972575) (lf 12080144436) (lf 468400752277372964)) (node (lf 8855301943827497320616) (lf 139104396091565) (lf 8855301943827497320616) (lf 8855301943827497320616)))) (node (node (node (lf 1597587) (lf 103366241173652) (lf 4722875450107926216784) (lf 1597587)) (node (lf 100615582834835) (lf 140200686117023) (lf 3326211) (lf 100615582834835)) (node (lf 10805829777) (lf 16040730831) (lf 98966650126366) (lf 10805829777)) (node (lf 1925307) (lf 130307766132901) (lf 13087801408) (lf 1925307))) (node (node (lf 11208417415) (lf 1107986125593821334) (lf 2056371) (lf 11208417415)) (node (lf 119307280507017) (lf 576496490458251296) (lf 3285391) (lf 119307280507017)) (node (lf 1466531) (lf 6174572564) (lf 12886237248) (lf 1466531)) (node (lf 11879702695) (lf 925801) (lf 17047249022) (lf 11879702695))) (node (node (lf 918828891648401540) (lf 106115557187741) (lf 16712007896) (lf 918828891648401540)) (node (lf 1286173) (lf 565253) (lf 92369177608216) (lf 1286173)) (node (lf 1368103) (lf 16980353229) (lf 105564391079976) (lf 1368103)) (node (lf 106114751783081) (lf 876643) (lf 139654083887216) (lf 106114751783081))) (node (node (lf 1946329107) (lf 9298023808194401632412) (lf 576530579479969886) (lf 1946329107)) (node (lf 8191210140627843104918) (lf 1925327) (lf 92369446043676) (lf 8191210140627843104918)) (node (lf 97318121824421) (lf 14967054497) (lf 15772057652) (lf 97318121824421)) (node (lf 3959857203) (lf 8855504637150434525356) (lf 3959857203) (lf 3959857203)))) (node (node (node (lf 11074084997) (lf 1499191) (lf 1085498367919587504) (lf 11074084997)) (node (lf 100615985488019) (lf 105015642808479) (lf 3260715) (lf 100615985488019)) (node (lf 10805813393) (lf 7583965263) (lf 10604077086) (lf 10805813393)) (node (lf 11879686309) (lf 1062975421309026468) (lf 131954281152576) (lf 11879686309))) (node (node (lf 2751537159) (lf 12685107355) (lf 17114800375) (lf 2751537159)) (node (lf 972861642219094152) (lf 106115624304800) (lf 10939924496) (lf 972861642219094152)) (node (lf 55528357437477) (lf 16644776088) (lf 1925155) (lf 55528357437477)) (node (lf 11745419407) (lf 7584161893) (lf 136354743648356) (lf 11745419407))) (node (node (lf 927837190414786694) (lf 139100906021021) (lf 17114833147) (lf 927837190414786694)) (node (lf 51131384602653) (lf 7046995977) (lf 10201096216) (lf 51131384602653)) (node (lf 3691307015) (lf 1826911) (lf 11275165736) (lf 3691307015)) (node (lf 132504104607919) (lf 1925347) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 3556974613) (lf 69823350956087) (lf 572024230268092478) (lf 3556974613)) (node (lf 18144022470681) (lf 6241755205) (lf 10469531676) (lf 18144022470681)) (node (lf 792726454291169416) (lf 122060556402848) (lf 139650057355316) (lf 792726454291169416)) (node (lf 12148170899) (lf 7584210991) (lf 12148170899) (lf 12148170899))))) (node (node (node (node (lf 1204357) (lf 33538661720085) (lf 140203907735727) (lf 1204357)) (node (lf 99516339626131) (lf 106115691405495) (lf 1148553160883421374) (lf 99516339626131)) (node (lf 35736342700049) (lf 14832738501) (lf 131951865233436) (lf 35736342700049)) (node (lf 1433773) (lf 1053967672365564066) (lf 12214689846) (lf 1433773))) (node (node (lf 13221798021) (lf 34088551858214) (lf 811059) (lf 13221798021)) (node (lf 17593863929864) (lf 9371810785588751483038) (lf 3342667) (lf 17593863929864)) (node (lf 1335331) (lf 14027448465) (lf 11274616867) (lf 1335331)) (node (lf 15906218149) (lf 6980124710) (lf 1925315) (lf 15906218149))) (node (node (lf 92919001325703) (lf 1548349) (lf 8590925928) (lf 92919001325703)) (node (lf 50029859676187) (lf 811075) (lf 136349106503696) (lf 50029859676187)) (node (lf 99517145063557) (lf 1810525) (lf 16644333688) (lf 99517145063557)) (node (lf 8781505959783715618958) (lf 136904835899561) (lf 16644923512) (lf 8781505959783715618958))) (node (node (lf 10134659219) (lf 139101174472877) (lf 139105000063196) (lf 10134659219)) (node (lf 8117414157133615890572) (lf 745551) (lf 131951596797976) (lf 8117414157133615890572)) (node (lf 819750800968704162) (lf 17114587355) (lf 139649252048936) (lf 819750800968704162)) (node (lf 132504104607913) (lf 13429720636300764741676) (lf 132504104607913) (lf 132504104607913)))) (node (node (node (lf 1335431) (lf 32988905898004) (lf 1974385) (lf 1335431)) (node (lf 99516339626117) (lf 140200686117047) (lf 70927023743041) (lf 99516339626117)) (node (lf 106113677910169) (lf 8707854109071898083468) (lf 10603487262) (lf 106113677910169)) (node (lf 1532079) (lf 468429893160960036) (lf 16912924726) (lf 1532079))) (node (node (lf 2617319431) (lf 855784546461073558) (lf 2023635) (lf 2617319431)) (node (lf 17593863929864) (lf 576496490592567344) (lf 3318163) (lf 17593863929864)) (node (lf 811043) (lf 1080978823360118928) (lf 12214255651) (lf 811043)) (node (lf 1433647) (lf 8121032805) (lf 2064451) (lf 1433647))) (node (node (lf 95118293082253) (lf 35738221912093) (lf 16712122600) (lf 95118293082253)) (node (lf 120407194820755) (lf 1613893) (lf 86871619387416) (lf 120407194820755)) (node (lf 125906229436549) (lf 16980353243) (lf 17046986878) (lf 125906229436549)) (node (lf 62126769446953) (lf 136355549880488) (lf 17047576702) (lf 62126769446953))) (node (node (lf 14161207443) (lf 139100905971869) (lf 139104060407996) (lf 14161207443)) (node (lf 88521357615255) (lf 1925325) (lf 86871887822876) (lf 88521357615255)) (node (lf 468396903785332744) (lf 17114587295) (lf 13087703092) (lf 468396903785332744)) (node (lf 8855234388183685070992) (lf 139104127590605) (lf 8855234388183685070992) (lf 8855234388183685070992)))) (node (node (node (lf 873787397950718084) (lf 99517749035156) (lf 4722875450107926216752) (lf 873787397950718084)) (node (lf 87421443301511) (lf 105015911309471) (lf 3350935) (lf 87421443301511)) (node (lf 12953329823) (lf 16040845519) (lf 100066161770526) (lf 12953329823)) (node (lf 1053944579064430754) (lf 1062977070778040516) (lf 125357211287616) (lf 1053944579064430754))) (node (node (lf 1122313) (lf 1107989974220062870) (lf 1859763) (lf 1122313)) (node (lf 119307817394325) (lf 106115691421873) (lf 3252619) (lf 119307817394325)) (node (lf 1859747) (lf 753684) (lf 1597475) (lf 1859747)) (node (lf 12819243183) (lf 991337) (lf 15301697636) (lf 12819243183))) (node (node (lf 918828892453732493) (lf 139101174472891) (lf 2056315) (lf 918828892453732493)) (node (lf 51129237069845) (lf 6778626117) (lf 98966247473176) (lf 51129237069845)) (node (lf 3154452519) (lf 14832738461) (lf 11274838056) (lf 3154452519)) (node (lf 97318524493969) (lf 1007723) (lf 16913465464) (lf 97318524493969))) (node (node (lf 3556941843) (lf 1564735) (lf 576530579479969854) (lf 3556941843)) (node (lf 8191210140627843104910) (lf 1925339) (lf 98966515908636) (lf 8191210140627843104910)) (node (lf 128104447402149) (lf 14832836769) (lf 131953475846196) (lf 128104447402149)) (node (lf 3557187603) (lf 9298240007368015970476) (lf 3557187603) (lf 3557187603)))) (node (node (node (lf 13221568645) (lf 34088551858214) (lf 1085498367919390896) (lf 13221568645)) (node (lf 100615985488007) (lf 140200551833775) (lf 3309867) (lf 100615985488007)) (node (lf 12953329821) (lf 7583965261) (lf 131951999451166) (lf 12953329821)) (node (lf 12685025453) (lf 1062977070777794724) (lf 136352327729216) (lf 12685025453))) (node (node (lf 2751537157) (lf 16845873339) (lf 16712130743) (lf 2751537157)) (node (lf 972865490711134344) (lf 869299194305052832) (lf 92368640737296) (lf 972865490711134344)) (node (lf 29139809902597) (lf 8255152219) (lf 1335403) (lf 29139809902597)) (node (lf 16040452263) (lf 7047258153) (lf 16913301604) (lf 16040452263))) (node (node (lf 1187857) (lf 106115557138605) (lf 16980599003) (lf 1187857)) (node (lf 51131384569877) (lf 6979977284) (lf 13087473688) (lf 51131384569877)) (node (lf 88858040197222780681601030) (lf 8523604059) (lf 15771959336) (lf 88858040197222780681601030)) (node (lf 106114751766697) (lf 2056427) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 1946329093) (lf 69823350956079) (lf 1148555360443678942) (lf 1946329093)) (node (lf 35736342749213) (lf 7315497029) (lf 13087506460) (lf 35736342749213)) (node (lf 1044928033423917192) (lf 122060556337312) (lf 105565330604086) (lf 1044928033423917192)) (node (lf 12550856883) (lf 69826572574799) (lf 12550856883) (lf 12550856883))))) (node (node (node (node (lf 1335429) (lf 32988906012708) (lf 132507191861423) (lf 1335429)) (node (lf 86321931657349) (lf 106115691405471) (lf 9408965512754617893054) (lf 86321931657349)) (node (lf 88521357631641) (lf 15906480325) (lf 136349911810076) (lf 88521357631641)) (node (lf 1532077) (lf 1876069) (lf 15772074038) (lf 1532077))) (node (node (lf 7231862348606289805445) (lf 105015642841239) (lf 8188084274) (lf 7231862348606289805445)) (node (lf 2147688468) (lf 1581121) (lf 3342673) (lf 2147688468)) (node (lf 303139) (lf 16174948557) (lf 11275624488) (lf 303139)) (node (lf 12684992653) (lf 7382827046) (lf 16107044931) (lf 12684992653))) (node (node (lf 92919001325701) (lf 35738222026805) (lf 1048697) (lf 92919001325701)) (node (lf 87421711769747) (lf 1614019) (lf 16912613392) (lf 87421711769747)) (node (lf 125906229469349) (lf 6241869853) (lf 2064419) (lf 125906229469349)) (node (lf 1450033) (lf 136905372803241) (lf 2064491) (lf 1450033))) (node (node (lf 10403094675) (lf 139101174472861) (lf 139105000063164) (lf 10403094675)) (node (lf 1302559) (lf 12175328519692063703106) (lf 136349643374616) (lf 1302559)) (node (lf 783718705347707014) (lf 14967070879) (lf 100067638165556) (lf 783718705347707014)) (node (lf 132503030800529) (lf 139104396091621) (lf 132503030800529) (lf 132503030800529)))) (node (node (node (lf 1597575) (lf 103915996881045) (lf 62129856946257) (lf 1597575)) (node (lf 702645114753925252) (lf 106115691307167) (lf 3227907) (lf 702645114753925252)) (node (lf 10805829785) (lf 7449731087) (lf 10940039198) (lf 10805829785)) (node (lf 1925295) (lf 486445941139210276) (lf 139650191573046) (lf 1925295))) (node (node (lf 10134560903) (lf 1107989974220161190) (lf 2023603) (lf 10134560903)) (node (lf 84122774184073) (lf 4722659250934311682080) (lf 3178861) (lf 84122774184073)) (node (lf 1351843) (lf 119860928987282) (lf 12215148598) (lf 1351843)) (node (lf 4228243495) (lf 860261) (lf 2064579) (lf 4228243495))) (node (node (lf 112710479126669) (lf 11658630518499585654812) (lf 16712122584) (lf 112710479126669)) (node (lf 981886983818403986) (lf 630853) (lf 10200834072) (lf 981886983818403986)) (node (lf 6641602578041397330052) (lf 14832853149) (lf 98967321215016) (lf 6641602578041397330052)) (node (lf 62125695639569) (lf 893035) (lf 136355548954736) (lf 62125695639569))) (node (node (lf 1220629) (lf 139100905906333) (lf 2089087) (lf 1220629)) (node (lf 87421577519247) (lf 1695939) (lf 10469269532) (lf 87421577519247)) (node (lf 468400752277372936) (lf 1144036915530023070) (lf 125356405981236) (lf 468400752277372936)) (node (lf 1466419) (lf 139104127590573) (lf 1466419) (lf 1466419)))) (node (node (node (lf 4630585349) (lf 846776247694688404) (lf 4722875450107657584688) (lf 4630585349)) (node (lf 100615985504407) (lf 140200551866551) (lf 3309863) (lf 100615985504407)) (node (lf 106113677893785) (lf 16040714383) (lf 10603749406) (lf 106113677893785)) (node (lf 7315267629) (lf 1062977070778040484) (lf 12885778496) (lf 7315267629))) (node (node (lf 22541666164743) (lf 4228358203) (lf 1728691) (lf 22541666164743)) (node (lf 720660063086346376) (lf 106115691421857) (lf 3187075) (lf 720660063086346376)) (node (lf 1351717) (lf 557076) (lf 15301640227) (lf 1351717)) (node (lf 16040468655) (lf 8121032745) (lf 15772450916) (lf 16040468655))) (node (node (lf 96217938927759) (lf 103916399665309) (lf 8523833435) (lf 96217938927759)) (node (lf 33537319477269) (lf 112163408068740) (lf 100065759117336) (lf 33537319477269)) (node (lf 3691323431) (lf 16980353181) (lf 13087604776) (lf 3691323431)) (node (lf 132503030849705) (lf 1941739) (lf 139654620758136) (lf 132503030849705))) (node (node (lf 1946361877) (lf 69823350956091) (lf 576530579479838782) (lf 1946361877)) (node (lf 8191210140627843072142) (lf 1053962173398220994) (lf 100066027552796) (lf 8191210140627843072142)) (node (lf 128104984289447) (lf 122060556402896) (lf 136351522422836) (lf 128104984289447)) (node (lf 12282405043) (lf 1957999) (lf 12282405043) (lf 12282405043)))) (node (node (node (lf 11074117765) (lf 4161200178) (lf 1085497268139327664) (lf 11074117765)) (node (lf 711652314142883974) (lf 140200551833759) (lf 3277117) (lf 711652314142883974)) (node (lf 10805780625) (lf 7583965201) (lf 136350046027806) (lf 10805780625)) (node (lf 15906250925) (lf 7047241767) (lf 16913006656) (lf 15906250925))) (node (node (lf 1677860873) (lf 12819325083) (lf 17114783927) (lf 1677860873)) (node (lf 972865490711117960) (lf 106115624206496) (lf 98965710602256) (lf 972865490711117960)) (node (lf 55528894308389) (lf 6241869851) (lf 16107044899) (lf 55528894308389)) (node (lf 12819226767) (lf 7584161833) (lf 139653278580836) (lf 12819226767))) (node (node (lf 6493974569610265067656) (lf 106115557138589) (lf 16980598971) (lf 6493974569610265067656)) (node (lf 8117288054694580748428) (lf 6979878920) (lf 125354526933016) (lf 8117288054694580748428)) (node (lf 100617059377319) (lf 8523604047) (lf 131952670539816) (lf 100617059377319)) (node (lf 132503030833321) (lf 1941613) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 3557007381) (lf 69823350956063) (lf 1148555360443678910) (lf 3557007381)) (node (lf 35736342749209) (lf 7315628109) (lf 125354795368476) (lf 35736342749209)) (node (lf 1044931881915957384) (lf 122060287901856) (lf 12214362166) (lf 1044931881915957384)) (node (lf 6863008549520194945170) (lf 69826572574767) (lf 6863008549520194945170) (lf 6863008549520194945170))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8b6116842f0469 0x86211ac1f70461 0x6522edc08d028a 0x822144c2890522) (w 0x8822eec1f100f6 0xee40ab83a5084a 0x178603d80a68bbf 0x11d624683f908e9)) (q (w 0x37c072823b01a1 0x11dc211821e8477 0x17960f8821e8bc7 0x178a2f3c45b08c9) (w 0xf9c2b745e986c6 0x11922f5c5750af2 0x45429045ed8852 0x43c05e45ef8b3e))) (q (q (w 0xa1c14781948be3 0x17ce1c183a0850f 0x9842fac45b08d1 0x16741e285948bef) (w 0x116c23345f98aa6 0x51c2db81948bf7 0x6522fec12f0282 0x10bc10945ff8282)) (q (w 0x180e0ee81948c03 0x3c2302c1e50581 0xc2c2354107820e 0x18260f8820a8c0f) (w 0x11b2228c43d08a1 0x51c108460b87ce 0x127425684a28c1b 0x113a307c18305ce)))) (q (q (q (w 0x9842344611887a 0xd1412284688c27 0x185e21f82308c2b 0xe3230cc1630459) (w 0x9b4234461b884a 0x187e22f81948c3b 0x52310c19b0329 0x11b22d5c5450b56)) (q (w 0x18961ac862387d2 0x8b2313c26d0425 0xa5c0ca462982be 0x18ae21d844c852f) (w 0x18b6097813102f9 0x10b621684370465 0x8ca20dc3e70835 0x12740c14437887e))) (q (q (w 0x18be21d844e893b 0x18c6087836d06fd 0x107a319c3570c39 0x189a31ac3eb03be) (w 0x24c00a463783ee 0x18e62d9858f0132 0x45e08b82670581 0x2fa31dc27b0439)) (q (w 0x116c23e463d810e 0x190602084b88c7f 0x424c84b5091d 0x9641358194891f) (w 0x12d62ff82148933 0xe5a2ffc1f70429 0x7c410e464387da 0x96c1378194843b))))) (q (q (q (q (w 0x191e0a383968c8b 0x124a324c13f0719 0x6840ca4493892a 0x8d410a8213052a) (w 0x21431b449583ee 0x19360fe81948c97 0x1652327c08d0c6d 0x11840ca465185a2)) (q (w 0x195616883308ca7 0x106232bc07709e9 0xb442b746598632 0x197616885828cb7) (w 0x10e232fc1f70421 0x1ec30446618482 0x123e24781828c13 0x652331c2510329))) (q (q (w 0x13e412bc26904ae 0x8f425a46658b32 0xb7225ac3dd0866 0x84a1ddc2d10776) (w 0x68410946678042 0x82e03d820a8cd3 0x195a335c26d0a09 0xfbc1cb465780f6)) (q (w 0x19be0f882208cdb 0x88a329c3dd0ca5 0x116c23f467184f2 0x18602480608ce7) (w 0x198a33ac2830bd1 0x684139466384ba 0x1860f380608cef 0x29a0f3c06d065d)))) (q (q (q (w 0x19ee03b86798202 0x19f61b1827f08ed 0x5ba33fc0970461 0x11ea340c3bf0086) (w 0xfe4341c3a10842 0x16940f384388d0b 0x79e1ee82f507b6 0x36008800d013d)) (q (w 0xafc15d81d90cc5 0x1a1e03b84f68b4b 0x1a2623383930421 0x114c2278429085e) (w 0xaec1f782888d17 0x1a3622d826108ce 0x119c219819b0421 0xfe4239468f833e))) (q (q (w 0x30c062860e8d23 0x14001809e8187 0x3ec03b80ac818b 0x7dc333865e8d27) (w 0x1a5616883368ccf 0x198a34bc3630bad 0x65234cc2610b92 0x120234dc25304c6)) (q (w 0x194419b469d86da 0x1a8624c859e8d3f 0x61c0fc81510421 0x2fc00d82148d47) (w 0xe0c1d246a58116 0x1aa61fc83a68d4f 0x1a6a355c4250749 0x1ab615f82c10516)))))) (q (q (q (q (q (w 0x892357c4210741 0xf7c23346ab8d56 0xb040f182868d63 0x196c19b46b38576) (w 0x1ade191837e8d6b 0x1ae62ec83630a41 0x85410982390ced 0x1aee0d982be8cef)) (q (w 0x1af612e8663050e 0xaec16081e1050d 0x71602b81c48d7f 0x198c35e828703b2) (w 0x84a35ec6bf04ba 0x1bc23486c18866 0x1b0e1988337068a 0x4dc21986b1071d))) (q (q (w 0x652358c2190426 0xb04142828b03c6 0xa140ca46c58576 0x32606482428d8f) (w 0x1b2621f828d045d 0xe32365c3e708cd 0x1882366c38305a2 0x8640fc8621836a)) (q (w 0x842367c2c10426 0x10d410a46d1886a 0x1b4e1818380886b 0xaea249c4930001) (w 0x8ba36ac24504ea 0x163a35dc28b0d76 0x8e415246d78d56 0xa5e14e82968db3)))) (q (q (q (w 0x3a236dc14d0429 0xb4419b833101aa 0x6f60de822e81ab 0x10fc22d829d08fe) (w 0x8d40dc82328dbb 0x123415746df83ee 0x117c36f81948dc3 0xfe420b46e38852)) (q (w 0x1b7c36c46e5863e 0x19a410a46d9846a 0x1400180a08cd3 0x1b8613f86e08143) (w 0x1b9e0a982750459 0xa6c11681bb01ed 0x8b2374c10f0377 0xa5c11a46eb8366))) (q (q (w 0x1b8607e86e08ddb 0x84c36f84950db1 0x10fc376449583ee 0xa3421f82348db3) (w 0x7dc36e84988ddb 0x131c0e785d08ddf 0x1bc60348438839f 0xafa350c5990d41)) (q (w 0x8ba379c115050e 0xc7c25c46f58066 0x99412a81948973 0x1bdc0db86728def) (w 0x120420286528df3 0x78c16046fb890a 0x10c41cd46fd84ba 0xa6424046ff88ca))))) (q (q (q (q (w 0x119a380c653032a 0x84c367843307ae 0x1212367c2610576 0x16f2241c4830852) (w 0x68c0a8448585a2 0x5920d1c12f003e 0x4cc0ff41658262 0x102e1ec840a83ff)) (q (w 0xcba1c2c2cb0709 0xb1c16b432f8592 0x59e098816685af 0xfd21f9c3d707e5) (w 0x4bc0a843f587ae 0x53e097814e82a3 0x1132381c43d0469 0x4bc3104705887a))) (q (q (w 0xf961e783e48c43 0x5721f1c3cf07c5 0x153431c415d8252 0x199629986648c73) (w 0x1a9a33fc43d0cfd 0x9ac34746a7875e 0x1a8e0c886a28d1f 0x1aa235fc1110d7d)) (q (w 0x44435e46a98766 0x1b961d986e48d7b 0x60a000c4910001 0x128417341838936) (w 0x126e25182e68923 0x1242173c4a505cd 0x12cc0c14491896e 0x625680008307)))) (q (q (q (w 0x5224dc4ad0935 0xb2400a42ef85de 0xb1e16380148593 0x52250c5350029) (w 0x155c00a42cb8596 0x12962d180148947 0x52256c5930029 0x16cc00a44b38b5e)) (q (w 0x14d62c08014896f 0x5226ec4dd0029 0x130400a45578ada 0x5627e80148983) (w 0xbda009c01305ed 0x3c17b40098012 0xbde09a8384801f 0xb2a1c2c1250941))) (q (q (w 0x149c2514135826a 0x128629c84a48597 0x12ca251c5330959 0x153425b44a58a92) (w 0x12ce2978534895b 0x155a25bc4d109b9 0x12ec26044dd8a56 0x5627880148977)) (q (w 0x1b3215ac2b50df1 0x24c25144c1875e 0x9e42f244fd8132 0xe3e09f838e8a6b) (w 0x4fe09f861b040d 0x4f40fa81f3091d 0x54209ec20d0412 0x6e10a86690036))))))) (q (q (q (q (q (q (w 0x2400780130b55 0x24c2d542078b8a 0x9e410f45578132 0x117c0ef82708adb) (w 0xf9c2368465083e 0x19dc11745818786 0xd941b4800e8b27 0xfcc0d484688b47)) (q (w 0x16ce14185e48b5f 0x118433482730425 0x7ec10a44618866 0xa5c30b461b828e) (w 0x65c17e860e8c2f 0x1be61c5838d079e 0x18fc24081c10545 0xfe42ba470788b6))) (q (q (w 0x1c2e16885be8e13 0x1c3613f82790b1d 0x7dc387c1450429 0x10b40b182c88e23) (w 0x16be2d78464885b 0x1c4e04c809309b9 0x1bdc15a8291057d 0x7640f086c68523)) (q (w 0xafa15ac2c10576 0x1bdc0ec87158516 0xa4415d42b5856a 0x1c5e01082108523) (w 0x654351c6a303f2 0xb0415d868f036a 0x6941f947198d9e 0x119c23482110612)))) (q (q (q (w 0x187a38dc429085e 0x187e2368469033e 0x123e0aa8159091d 0x1c6238ec45b0901) (w 0x6940a8471984c2 0x10cc10882130042 0x84a38fc46d08d2 0x652351c1f90d46)) (q (w 0x10520ecc1e103b2 0x13120f0c3cf07a2 0x10562a285c503b2 0xf9624d84b107c9) (w 0x12c6233830907e5 0x12b2390c1570749 0x1c8e2e68009001e 0xe0c392c3f90741))) (q (q (w 0xa0614084768e4f 0xf3c24884af07c5 0x12be0fb821287c7 0x1c720e2c29b0389) (w 0x49c0b64729853e 0x97c28441278252 0x984257472b84c2 0x1cbe130865e8e5b)) (q (w 0x85e10b843308d1 0x119217fc2ff0711 0x94163473187be 0x1cce02180ac858f) (w 0x128239ac3eb02a1 0x1cde0048013001e 0x1ce613085490d31 0xb1a39dc27508ed))))) (q (q (q (q (w 0x100c31f42c7825e 0x9ac1f585fa8e7b 0x1d0614582b88e7f 0x81a3a1c2890df5) (w 0x1894103474588ba 0x1d2622f84668e8f 0x193c13681510cbd 0x197c33381508e97)) (q (w 0xb1e00782c68e9b 0x1c8e2e680130e45 0x1d3e1d883830e41 0x1af42d281c10cc5) (w 0x652088c1110d7e 0x8420f1c1e303b6 0xa222d2c133025e 0x97c2d246bd8e7e))) (q (q (w 0xf6c17b475189e2 0x1c5e38b821285ef 0x11fa3a9c1c10815 0x1d323aac4050542) (w 0x69432f474d8dde 0x116c377874d08ce 0x1d5e21d844a8e9b 0x119c38b87350421)) (q (w 0x85239ac429085e 0xa741174759826e 0x57c117475b82be 0x1d7e036832e8ebb) (w 0x16a3b0c0890425 0xd9c07980f1037e 0x10fc339405b85e2 0x1d961f384648ec7)))) (q (q (q (w 0x10e23b3c36301a9 0xce43084769865e 0xa3421f82908ed7 0x1db613a86828523) (w 0x11e23b7c3390c5d 0x1cd438d477187f2 0x2e401780be8e6b 0x1dd613384f28ee7)) (q (w 0x157a3bbc3ef08d5 0xf04226477987ce 0x6f60e081bc8ef7 0x7dc21e86f50e05) (w 0x116c37784688deb 0x1dfe01981668efb 0x8bc03280330595 0xfc05247818462))) (q (q (w 0xf9c2f6877a8f07 0x1e1621d871c8bdb 0x120c24081bd0ca5 0x6dc2414787852e) (w 0x197c1428620836f 0x8b401880f68f13 0xad609182b48063 0x1b1a3c5c1d1082d)) (q (w 0x18f2363c2b90e82 0xea4226463d808e 0x1e3603d83368e83 0xdea3c7c077014d) (w 0x10142414791821e 0x120c0e180f68f27 0x1e36161878c8f2b 0x8623cbc32b06f9)))))) (q (q (q (q (q (w 0x14411d4799828e 0x1e6e03f820880a3 0x1c823cec26708d9 0x9942334721858a) (w 0x17823cfc3ef08b6 0x116c3aa47a181fe 0x116c150869c8f47 0x10cc31947a58876)) (q (w 0xce409080b88f4f 0x42c02480b68f53 0x1c861dc87208217 0x1c923d5c33908a5) (w 0xb5c1cc42c5858a 0x4641bd46438c86 0x1eb6084837a8e4b 0x1dc27d826d0d85))) (q (q (w 0xb0c3c6856b066e 0x13ee19c84db0b5a 0x109a3d7c3c108a5 0x1d4c24047b188aa) (w 0x11b23a9c43b08fa 0x7c421347b38da6 0x1ede1da84488f6b 0x11223dcc45b0ec9)) (q (w 0xf9c3a447bb875a 0xc4418984828e93 0xdbe087836e8f7b 0x7c43dfc27b043d) (w 0x1f0e0ab82208f83 0x1f163db84530b51 0x16c23e3c2450bb9 0xb143db85a90c5e)))) (q (q (q (w 0x1552162c7c50752 0x169c22983c70e42 0x1edc2d4857f058a 0x15561a685ae858b) (w 0x1edc2d484fb0589 0x13ee0e68416858b 0xb122bfc26d0c15 0xea422445a78ed6)) (q (w 0x1f1624484428e43 0x1f261c483450e61 0x852101c203084d 0x16a2213c1470106) (w 0x1cf22d3c5a70f6e 0x51c2ff473d86d2 0x51c0fc82108f97 0x180e0e986028f9b))) (q (q (w 0x1ec27c861d0ad1 0x940a747cf80ee 0xe5c1ca81a10fa3 0x1d404084928fa7) (w 0x3c00984b68fab 0x6523ebc4e30012 0xa6c14a84990eee 0x33e11f80ce8eef)) (q (w 0x65211fc2970ec5 0x11940d487638472 0x640bd47d988d2 0x33c07847db8042) (w 0x70c18b840a819f 0x10ec31d854a81e3 0x14da0e1c12b0252 0xedc1d685250f96))))) (q (q (q (q (w 0x1f761a283348c77 0xe123efc26b0a8d 0x1264333821300ca 0x1c0c37a822f02be) (w 0x10f40fb853b024a 0x1f8e3ed87108fc3 0x1f961e286a70a6d 0x1f9e094802f02fe)) (q (w 0x1fa629b81290d4d 0x1f9c1c280650c36 0x22c36d461b8fc6 0x26404983850fc7) (w 0x3fc15847e783ee 0x12340e687e7099e 0x1f9e21e877b0a7e 0x1d2c27780fd0ecd))) (q (q (w 0x186c29287e70a6e 0xa74298850d0a96 0x1b7c14d81b9036a 0x9d421e81850516) (w 0x1bc612086f08c37 0x52c0ca82410c65 0x14ec30d84990422 0x9063f481f7024a)) (q (w 0x13bc07e81cd0561 0x1434298848d0482 0x149414a82850a96 0x51c29f8195052e) (w 0x8443f4877b0296 0x49413a861b0932 0x90621e81f70a76 0x1494093c043024d)))) (q (q (q (w 0x1c141d482410fc2 0x1f6a120c76b099e 0xa2c3ae450d833a 0x4b409483a48c37) (w 0x9061208546825b 0x150a222c3a90889 0xea4120874b8892 0x1f8604587108ecf)) (q (w 0x1f9e04c80930709 0x14c41d6848b0885 0x83c0a387890a6e 0x114116817f02fa) (w 0x20c045838502c6 0x1d9c12085430a76 0x151a3f4c43f0a96 0x122c3f5c5310e5a))) (q (q (w 0x150c3f4863b0886 0x18ee21f854b0482 0x18ec3f3808b0e1d 0x1f843f3463b83ee) (w 0x65414284948e1f 0x4942ff81410db2 0x1c3c11a86df0a76 0x22c1c247e78c76)) (q (w 0x8cc0b187e70106 0x18ee0fb863b0e1e 0x51c0ca82f70cc1 0x1c3e29d81250282) (w 0x8e60fb82390421 0x8e40ca87df0421 0x14ec09280690e1e 0x1c3e0fb82350dbe)))))))) (q (q (q (q (q (q (q (w 0x8e40ca819d0e2d 0xe140a280190302 0x1b7c11a81630e1e 0x7dc29d81250466) (w 0x640be42398ece 0x122c2234019828a 0xa5c298854b088f 0x5fc10781410f12)) (q (w 0x641c2802f02fa 0x150c29d81250452 0x1c3e03287670482 0x19e4298872f0a8d) (w 0xe140a2808d09de 0x194387822f0066 0x18ec26781f70472 0x1f1429f403380de))) (q (q (w 0x14dc29883ad03ca 0x5f40bf8147088e 0x8ac00c8385005e 0x10fc2a5876700ca) (w 0x6612085430066 0x8ae29b83ad0885 0x122429f81e50d8d 0x83c0a081470456)) (q (w 0x9042a1853b024a 0x8ae019843f0a96 0x844331828b0c51 0x7dc29d81250456) (w 0x12642a340198032 0x14c2092c53b024a 0x10fc2a58019088e 0x6612085430066)))) (q (q (q (w 0xce0b1806b013d 0x640fb81250425 0x111c2a5843f0eb6 0x1fac120854303ee) (w 0xedc22440198032 0x6429282410a86 0x1ae1d4812c8033 0x8ae3a5812588a6)) (q (w 0x8ac09283b50a85 0x150c1da812c824b 0x4960928339025b 0xdd415d82750449) (w 0x113421484530c26 0x14b4095812904c2 0x4ae3db85430032 0x4ac29881c30899))) (q (q (w 0x6429683a90257 0x14b20e1c7b70a86 0x1edc2a180190256 0x49409384ce8033) (w 0x1f9429241258386 0x1edc2a18019024a 0xce422740198252 0x43608682ba824b)) (q (w 0xb5a093c3c70899 0x9443e6412b860e 0x6600c85468387 0x89618581ab07e5) (w 0x4b421e806b0899 0x14a4094866e80d7 0x66035852d0032 0xe02035c35708d1))))) (q (q (q (q (w 0x7f406441298622 0x4b602380be8193 0x107a115c02505ad 0x1eca11cc3e9064e) (w 0x169c26d424186a6 0x1202188c78d0617 0xeac39343858876 0xeb622d84608757)) (q (w 0x1e1a1dbc3cf07c9 0x7ec21343cf887e 0x109e0a0872e87cb 0x15fa221c3830c91) (w 0x4c163444786ae 0x11860218640858f 0x392101c203066d 0x342112c46d044a))) (q (q (w 0x38c07280050212 0x189a068c1a302a2 0x1dc3e784f90866 0xd5c27c40e380de) (w 0x38e03b80e30347 0x122622e83510c39 0x182c21481270e3d 0x133e1ab826d0c3a)) (q (w 0x165426dc3450ca9 0x10041d044ef8782 0xf8c232845b0b42 0xe341c4813b07be) (w 0xd1c1a483830b22 0x103432884ef0caa 0x154c1d484cf09f2 0x4ee1e08595078e)))) (q (q (q (w 0x191a1f1c30708d9 0x1134215869f07ce 0x133c27c80770276 0x10c05444ef89b2) (w 0x13e4294c0770a4b 0x13642778553099e 0xe5c182822a899f 0x13be1f385ed072a)) (q (w 0x4ee09d87ab099d 0xdea267c3c70e09 0x10fc394452d8676 0x14de04584fc8a63) (w 0x10e229dc5b70e6d 0x11b229fc45b087e 0x14ea2a1c3eb04d6 0x1bea2a3c34d06a6))) (q (q (w 0x18fc20281a90fb2 0x11941f4853b06ca 0x16dc39e85470bea 0x57229dc45b0a72) (w 0x5840bd402d805a 0x4a6094837a82bb 0x151e193835506f9 0xeda149c2930d39)) (q (w 0x65e2098417032e 0x3840df81a70ec5 0x386079810701be 0xe2c17e83e10c1d) (w 0x88a079c019071a 0xd7423941078506 0x3fc05541a788ae 0x30e00c80c2837f)))))) (q (q (q (q (q (w 0x123a09ec0190279 0x6437c42fd8032 0xede00c84928717 0x1272000c0190001) (w 0x640c143e18032 0x11ce00c860e8307 0x65200cc0190fa9 0x10cc22f823302be)) (q (w 0x133c2e8448f8852 0x10ec2c744938b1a 0xb9a24ec705089a 0xc543eb42e7876e) (w 0x1d0c33983b78682 0x9842fd85f70612 0x1cfc27184d10d7a 0x10ec3dd84e68a97))) (q (q (w 0x1c722a5c4df0a96 0x17dc1848673076e 0x152a1dbc2610bf6 0x152e130845b0d96) (w 0x15fe184834d0fad 0x7b22c8c2610571 0x67c38d81950386 0x134427181230b22)) (q (w 0x102413082bb04c2 0x17dc13085fb0afe 0x1f5a0f6c3b70a96 0x7b4241834106d2) (w 0x9842fd85f70612 0xede037833483db 0x17dc1a282610432 0xa2413085fb034a)))) (q (q (q (w 0x7b60f684e309a2 0x11921f1c30507c5 0x12e427244098866 0x6ac0d480e48973) (w 0x152e07f80a68357 0x6360c2818d04e1 0x8b430b815f0c99 0x121e14b84868aff)) (q (w 0xb9a2c8c24b0f35 0xf7423345a7859e 0x8ac1cb460f87ae 0xf6c1eb82ed072a) (w 0x2f403280be85db 0x8760ab821c817b 0xe820ffc1ff0871 0x1dfc1184617884a))) (q (q (w 0x1ce43074627845e 0xcd231dc18f0b92 0x191e1a2864180fe 0xf741eb864988ca) (w 0x99c281863b0ae6 0xe52326c5c90c1e 0xe5a331c3970fa2 0xcac20c417382e6)) (q (w 0x7a40f583d707b2 0xe5a0f4c18f0312 0x64c0c785b70bfa 0x8ba2fec3db07ae) (w 0x79c11946bd83ee 0xbb42db41e783ee 0x11941b8844a85db 0xf5c1ec83dd0c7e))))) (q (q (q (q (w 0x1edc2e285c90876 0x79e21e81e68897 0x1b1e3db87050b89 0xb442e0865905b9) (w 0x108c2fe8475075e 0x9ec2f2821f0ae6 0xf5c1ec86c70b0e 0x112c2e6864d0b32)) (q (w 0x112e04b82a48847 0x7a6326842303d1 0x7a2211c2d10885 0x103c2f944438e42) (w 0xb441ddc3890776 0xf1c2db85c10706 0x15ca2fec3a9078a 0x16dc0f3c1e70846))) (q (q (w 0x17f42ae81eb0782 0x11fc23e836d0546 0x62422185c50876 0x64c0c783d907ba) (w 0x64e0f483a90c9a 0xea40f3874f0b0d 0x7ac1e085b70aba 0x7a40c7864d0312)) (q (w 0xe0c1d483a083cf 0x17041fc83c50b6e 0x17340f481e7078e 0x10bc10841e78326) (w 0x122c22281e88547 0x19342cc81e70b8a 0x5aa0c9c1930b9a 0x5dc0b941e785fa)))) (q (q (q (w 0x5ce0c983db07ae 0x5de39087bb05d9 0x16da176c069065d 0x64c0a981730d4e) (w 0xf0421185b682e7 0x15740bb85c50752 0x5cc0c7818903d6 0x1da20c4c1e90c9a)) (q (w 0xf740c4857303ee 0x59c00583db05ea 0x63c0b98165087a 0x5960bb85c50326) (w 0x18ec30787c70ae5 0x59e3d584e30b92 0x11941ab867b0a05 0x1eac27183d707ba))) (q (q (w 0x59e2e481670b32 0x59e0b387050b0d 0x125a0b9c1370301 0x4dc10640018002) (w 0x6260ab86a882ef 0xbcc3a983710c5d 0xf5c2328167078e 0x1c9c2e6418f87ba)) (q (w 0xf142db83a9031e 0x17240b383c70b82 0xb4416e418f8aba 0x59c1e085b70752) (w 0x17041ec841d0632 0x2aa0b2c16507ae 0x11920c9c18f0086 0x17241eb83dd06ae))))))) (q (q (q (q (q (q (w 0x16640c981010a06 0x1dbc27141938c9a 0x49427141e98326 0x55c1d341938326) (w 0x64c21e858703d7 0xea40f485cd07f2 0x5960c7816502ce 0x59e0a9803502fd)) (q (w 0x2a20bfc2fd0749 0x9dc1f0418f80e2 0x1abc23a419384fa 0xd5c3ce41e987f2) (w 0x59422485c484ef 0x5941da85c484fb 0x6c05b416584fa 0x1a4421083a284fb))) (q (q (w 0x4dc0bd42f387f2 0x12a41a542f582a6 0xdb429843a38922 0x35e06b82ac874b) (w 0xcc2172c2e50695 0x23a16ac2d505fe 0x86396872f0042 0xcb217fc2610581)) (q (w 0x60c24f434b8f7a 0x4242964183849e 0xed61b287d6849f 0x13aa1ebc0890c6d) (w 0x7b626a84e903da 0xbce17986e70ee1 0x8c21ecc1650dc5 0xf6e21484550e76)))) (q (q (q (w 0xa1414581310329 0xf760b282310466 0x1f41a3834905cd 0xf8609082fe80fb) (w 0x4e609c82490419 0x135a106c4590501 0x1462140c4d50e5a 0x110e2c185bf074a)) (q (w 0x79e124824703cd 0x92627b82670af9 0x1c8a171c2e305c9 0x5dc37f42e586ce) (w 0x5de1f3860b048a 0x13b2222c3570a01 0x1c7222cc119021e 0x160c2ca843f051a))) (q (q (w 0x122e1ab85f488fb 0x12460998131045d 0x129224bc03b05bd 0x10c41ca449f8132) (w 0x1f6039807c8953 0x652144c1650511 0x594143419582ca 0x138e0b28644850f)) (q (w 0x1a6a12bc16504ad 0x594346450182ca 0x14c60b286ac8a07 0x18822aec1650d65) (w 0x59414b457382ca 0x161e0b286c4852f 0x1bca2ccc1650d7d 0x59437b45b782ca))))) (q (q (q (q (w 0x12660b284988b83 0x12522e2c1650e01 0x594377449582ca 0x17360b286d88b93) (w 0x1c62004c1650011 0x59430f45fd82ca 0x7660b281d88c1f 0x4a007c165001d)) (q (w 0x5942d1401382ca 0x4460b281108b47 0x1d320f1c16503c5 0x5943be461f82ca) (w 0xa460b282908c43 0xad21e7c165079d 0x5943c442b582ca 0x19160b287768c77))) (q (q (w 0x8fa326c1650fb1 0x594301423f82ca 0x3860b280e08c07 0x121a163c165058d) (w 0x5942bf448782ca 0x5960b2848e8aff 0x1292247c6990431 0x133232cc0b90122)) (q (w 0x1372346c121022a 0x27411644dd8012 0x121e0de84868d37 0x1ab600480130965) (w 0x123a359c0130949 0x304031448f828a 0x1afe03d857880c7 0xafc160825d0511)))) (q (q (q (w 0x1a6414482ba8d8b 0x1b1636281d303ba 0x137235fc6bf09d1 0xa2226ec013001e) (w 0x1b1e15d82c103ba 0x1b66099812f0429 0xb2e00480130595 0x1b8e1448603057d)) (q (w 0x1b9e363826504aa 0x183c0e1845f0961 0x18140e9868f0c06 0x180a258c26105fe) (w 0x1bbe16082bb050a 0x9542e086030e29 0x1d542e246f38dde 0x126415087928def))) (q (q (w 0x1bdc21782130df3 0x12ba37bc45b0e7e 0x7e438346fb8b92 0x1e8c2e24701885e) (w 0x1c040a0830907e6 0x8642fd8469085e 0x1bec22d87990426 0x16406780f68e1f)) (q (w 0x1ec26b4059812a 0x3b401940cf8ace 0x6540fe8243045e 0x144a019c43f0afe) (w 0x1aca076c4cd00f6 0x1262004c009001e 0xf9c1ce41fd880a 0xa8438e44058786)))))) (q (q (q (q (q (w 0x85424c842f0e02 0x1ace0a386d90f32 0xa6424180f101ed 0xa843ca40f1832a) (w 0x3c41f784668533 0x116c08782990932 0x116c21f848681e3 0x139403d8574890f)) (q (w 0x132c03f84d48e2b 0x1ec26f47198cae 0xd5c12747218ade 0x13402783f2849f) (w 0x17d2026c0e508d6 0x1be42fa404f89c6 0x19a424384988df3 0x121e0fb84af0db2))) (q (q (w 0x1994391c2970eb9 0x14cc21f81f704d2 0x9a439182568ccb 0x341194269895e) (w 0x58c21b47238262 0x94c13186e28e53 0x75402f42538d8e 0x37c07280ef09c6)) (q (w 0xa74326404b8096 0x10fc22d848100bf 0x3be04c861881bf 0x77e0eb81df0329) (w 0x1442131c1dd0ca5 0x18662b18551074a 0x652363c1470cbd 0x1bba14ac29b052a)))) (q (q (q (w 0x132371c11d04ce 0x84c10c8433028e 0x1e9c3b0404d84da 0x7b426c473784da) (w 0x74c0ee80328e73 0x15fa019c28d0572 0x50432f457f852e 0x1a1e34384d68e77)) (q (w 0x1a6401982630571 0x1b24248815f0d8a 0xce0fb843f051a 0xcc29986210b3d) (w 0x31c0704263868a 0x4c421b852e818f 0xdb437b428d8266 0x130c1f284ba886f))) (q (q (w 0x12ee0228049008e 0x10da24fc49f0b19 0x7d403144378db2 0x1bde18f878a80c7) (w 0x13a3a1c02f02f5 0x1523a5c3570532 0x9e01383ed07de 0x1561ab81ab0bcd)) (q (w 0xb2a0d5c36d0e95 0x3c35642cb801e 0xa161428194801f 0x1bc03b86370a15) (w 0x136414084e88d5b 0x14c21986068503 0x394109804d0282 0xa8a026c5db0432))))) (q (q (q (q (w 0x1e9c10945db8282 0x4bc39785488c0f 0x1a6e0b1869a8e9b 0x1d5613086c10c25) (w 0x18a23adc2430329 0x1d8e1358499052a 0x1d9e0228095016d 0x652063c091018d)) (q (w 0x774143476988be 0x43608682c103bb 0x99412a86030b6d 0xa12086c10d0eef) (w 0x169425842858516 0x169e16985a68517 0x1a6c314809b096d 0x12bc3348499052a))) (q (q (w 0x7dc26884e90e22 0x176a3bec4cd096f 0x6ec14a823304ae 0x12640da817a8bb7) (w 0x181e13686068eff 0x1e1e1b3836b09b9 0x1e261be831905b9 0x1bc03f8459016d)) (q (w 0x1e36191837c8f17 0x13623c9c2fb0745 0x1c6427484d10dc6 0x12a23cac20100f6) (w 0x12a63b283c307ce 0x37a3cec1a50329 0x74c28047a386ae 0x15fa280c6ef0a62)))) (q (q (q (w 0x7dc2c9405580aa 0x4bc2ff852a8b27 0x95c14a875c825f 0x7dc21e82130cd2) (w 0x27404d85aa8ddf 0x180414a82348f4f 0x6ec12b82190282 0x8d638886ef0f4e)) (q (w 0x1ece283807709cd 0xf1418c865b05b9 0x15e41ab870506fa 0x4bc08482350aee) (w 0x18dc29042358892 0x8d611a87bb8a26 0x1ecc3d386e90931 0x7dc03782130baa))) (q (q (w 0x26c03b80148dd3 0x1ba433f8703096e 0x85414a81450d36 0x12de03781f70cd2) (w 0x19fe2bb876b0e31 0x13b43b580770ef9 0x4bc33f84b70a3e 0x11241b1823500de)) (q (w 0x9a211ac35b00de 0x9a60fb85d7087e 0x12de08c83390171 0x1762374c3c50c55) (w 0x7dc31b8669079e 0x116c1ab805e879f 0x15dc2bd85790f0a 0xd6c224812f079e))))))))) (q (q (q (q (q (q (q (q (w 0x5ec0ce829680bf 0x17520cec43f045e 0x1bc22485d7090e 0x10e403684ac879f) (w 0x5d411e82f70c56 0x164c13987030dea 0x84c21e87cb0cee 0x17fc0a281f70cd2)) (q (w 0x121c35684ea82eb 0x1bc1e781750ed6 0x1dc2754175854e 0x125431c823d8a16) (w 0x5d2139c06f0436 0x112433f417586b6 0x1bc11a805f02ea 0x5d631b85d480bf))) (q (q (w 0x155a11ac44900de 0x1cc42ea43cf8fc2 0x2ec1ba838907b6 0xb4416f8035016e) (w 0x16ec1e7838303ee 0x8d43d987cb0892 0x8d6037805f0892 0x10841edc4850719)) (q (w 0x8bc13a84770b7a 0x4bc31b825702be 0x7dc109843d0f96 0x164e03785ff026e) (w 0x15521edc3db0b79 0xbdc21c875f05d6 0x115421083db099e 0x13b21edc43d03ee)))) (q (q (q (w 0x1dc37a80150136 0x19f423b877d04ea 0x4dc3e5876b07b6 0x12542c985ff028a) (w 0x1bc21e812f08de 0x5602f8235054e 0xf1402fc3ab0add 0x15dc26785750e0a)) (q (w 0x176200ac449002a 0x95c0af822f053a 0x9a421e82130137 0x8d60fb84490c6e) (w 0x1ecc1edc5570b99 0x7dc33487110bae 0x1b4164447780de 0x1bd42aac2f70872))) (q (q (w 0x9cc1d685cd052e 0x10f42ff8669028a 0x7dc3e5823508ee 0x9ce153806f0892) (w 0x6c401c80010059 0x15ac2f986a705be 0xce426a807100f2 0x1ba42b7865b0c5e)) (q (w 0x11242bb821b02d2 0x4bc00a82730af6 0x1dc266400180de 0x1cb42ea401589da) (w 0xe6037859d005b 0x84c31b825f0b3d 0x1cb4252407183ee 0x1e627e80990126))))) (q (q (q (q (w 0x7dc33483dd0929 0x17fc0a280788363 0x1dc39584f880f3 0x1c40d880790502) (w 0x7dc01c843d0426 0x11bc037812f0436 0x1e608e85008073 0x4b438942738ad2)) (q (w 0x1c643d483390242 0x9ce2bb856904e6 0xe6037812f0072 0x1b242ab815f091d) (w 0x9a42ce87b30dda 0xa060fb806f0bae 0x34c12f86650b41 0x1dc27e84d888ef))) (q (q (w 0x123e2d084f90b9a 0x123c24ac61b0d31 0x84c334814508ee 0x7dc140843d0bfe) (w 0x401c827300de 0x6224806f025e 0x1a6a01cc44902e9 0x147c08487a70bb6)) (q (w 0x15140fb835b06c6 0xcfc3c9417582c6 0x3a419b8479061e 0x147c13f80ff01d6) (w 0x9ce2d487a7066a 0xa6c14a82570e75 0x10a431985d48503 0x7dc0ba82730466)))) (q (q (q (w 0x16ac0b180d30892 0x224042808d09ce 0xe622480010072 0x16ec0fb87590d99) (w 0x9ce22481758f96 0xa6e18784210715 0x1b321c5c20f0efd 0x1b1c32f85bb026e)) (q (w 0x3bc0b185d50716 0x22c04185ab008a 0x131223bc4490a8a 0x77c0ea85cf0dca) (w 0x9640af87db038e 0x7dc3d387170932 0x123e22485d50a8a 0xa541ec86290eb5))) (q (q (w 0x197c047814100ce 0x7dc24787630e2e 0x11242ea84770a8a 0xc3c01582e6891f) (w 0xcdc23c80170182 0xd1c05280e901d6 0xd8c13f83350692 0x139c080848f0a3e)) (q (w 0xe4283827308ee 0xae22485a90002 0xa5c12b81410421 0x16ac0b1822f053a) (w 0x7dc1348085011a 0xac2eb843f0a8a 0x11241e740398892 0x9ce334857e84d3)))))) (q (q (q (q (q (w 0x11242a281f704d2 0x155c39485aa84d3 0x9a414ec08b0106 0x1d7a134c1f70892) (w 0x175421c84870686 0x1f2c21f81f705ee 0x12642ea43438892 0x7dc1a18272879f)) (q (w 0xa9c1d684490a8a 0x11242a283ce84e7 0x8bc0af87170687 0x19404780c5053e) (w 0x8421d6c43f03ee 0x15fc36f81410686 0xe41348273075a 0x151401585d7087e))) (q (q (w 0x127a015c1f70892 0x95c0a286df0126 0xf5c3b0812f0bfe 0x10f40fb821b0112) (w 0x11e419f829a8073 0x3a4075867d041a 0x1eec19a80ff055e 0x13a42de85ad0d72)) (q (w 0x6b40af822f04ea 0x1bbc09b824504ae 0x1f2c31b85ff0426 0xe421e81f7025e) (w 0x1d0c04f426988de 0x57c1178281036a 0x9ce21e81f704ae 0x214136820f0a92)))) (q (q (q (w 0x10e40af87688537 0x4d425282c9045e 0x3ca1a1c09d052a 0x108422b83ff07fa) (w 0x19f4106847901e7 0x1334267836309ca 0x14621d6c30b09be 0xb0c3c943cf8d9a)) (q (w 0xcdc23c833f061e 0x3fc19a80e901d6 0xeb41e7833f86c6 0xd0c04f86f504ea) (w 0x1b1c2d281370282 0x214046829b0cbe 0x10f40fb800104d2 0x9a6015803901a6))) (q (q (w 0xa9421681350cc1 0x6c41408085011a 0x1b7c119813102c6 0x7dc23782690e06) (w 0x9a6015843d054e 0x9ca11ac12f0469 0x194a139c085041e 0xb24117843902be)) (q (w 0x27414a84ad026a 0xa5c36685be813b 0x27c14dc6f50503 0x1b1c09b8141013a) (w 0x10f40fb82730cbe 0x124204ec08d010a 0x2742a6800d053e 0x5042e6400d887a))))) (q (q (q (q (w 0x95c256809d8cbe 0x1b7c119813102c6 0x8d4042808d001a 0x10f40fb803904d2) (w 0x19f41e740398056 0x10f417b843908aa 0x17fc09b81f70f96 0xb9a036c09f00da)) (q (w 0x5c060830f0586 0x3a4075833708f2 0xcd41a48347014a 0xf3c1b180ff067e) (w 0xa541d6806d0052 0x7dc33487cb04ea 0xac3b585ff026e 0x12d42aa40178002))) (q (q (w 0x1bd4117802982be 0x17fc1098145002e 0xac21e81f70f96 0x1b6058844e802f) (w 0x143414a40c1887a 0x1aa424942358452 0x8bc0a9815f0932 0x23c33380c5046a)) (q (w 0x86c00b80650182 0xe4015843d03ee 0x1244225808e802f 0x1c0c581910db2) (w 0x10f415380170022 0x5e23780390056 0x1742060c5a7066d 0x10e20c5c4cf0d52)))) (q (q (q (w 0x50417b806907b2 0x199c32f86c7011e 0x6c43b5818b0932 0x1b7c11981530262) (w 0x10f40fb846f002e 0x8ba00bc0390056 0x7dc33487cb0502 0xa421e85ff026e)) (q (w 0x7dc10987cb087a 0x4dc14d85ff028a 0x4bc3e585ff0cd2 0x674256402983ee) (w 0x1940fb808b015e 0x8d404f40af841e 0x2be03280af011e 0x197c2568141052d))) (q (q (w 0x7dc11780af0cce 0x16f2057c065087a 0x12642ec86a70dd2 0x2bc0af818b82a6) (w 0xac01c80170052 0xb2429f84a4815f 0x2bc33384ad026a 0x5c014806503ee)) (q (w 0x26404740af8056 0x18ba001c0650006 0x1c2a6808f0162 0xa40328003015e) (w 0xa600b80390056 0x26610984990ced 0x1b7c11981310315 0x12b2057c1f7087a))))))) (q (q (q (q (q (q (w 0xbdc2bf81950de2 0x199c32f86c70282 0x4c40b18099015e 0xa438186df0466) (w 0xac21e8039002e 0x16ea00bc1f7054e 0x112412f86c70d2a 0xae0a082848053)) (q (w 0xa622480290b39 0xa1437a8343013d 0x50421e81f70d3e 0x224139865f0d8e) (w 0x14ca01cc08d010a 0xac25140af8ea2 0x8cc12b81630cbe 0x2bc01c87030dbe))) (q (q (w 0x10f40388085011a 0x7dc00080d30052 0x842ea4029802e 0x19400185ab0116) (w 0x86224859d005a 0x97434c82850c51 0x90c03385aa8057 0x18a4116819502c6)) (q (w 0x5041ee82850852 0x8401587170cbe 0x11242a2859d005a 0x1f2c34f402183ee) (w 0x8bc0af86a08057 0x27c0478667046a 0xac29b80650006 0xae010843d03ee)))) (q (q (q (w 0x19a434c82850eb9 0xb621e81f70426 0x23a01cc1f70929 0xe4333806780da) (w 0x10f4015802d00ca 0x19c36c402b8042 0x10f40158011000e 0x19840ca402b8042)) (q (w 0x128c0a082f700d2 0x1a84333865f0d8e 0x4c436f87030132 0x8421e823302c6) (w 0x1cec1ee402d83ee 0x8cc098802d0072 0xa4010843d0056 0x5e00081f7002e))) (q (q (w 0x1ad2010c3c50e09 0x11242bb8705078a 0xa72000c001002e 0xc04f401783ee) (w 0x1bec1d2835700ca 0x14e42df86210ed6 0x172404e40038b7a 0x16f429c85bf0006)) (q (w 0x50c33640038042 0x24404a85aa8053 0x84409b838c8057 0x19e1a78206805b) (w 0xdfc1bd85470646 0x1b601a82de80d3 0xcda038c32b0701 0x1c4026808580de))))) (q (q (q (q (w 0x1cdc136833b05a2 0x11741b5874680e3 0x41403884c4811b 0x11242ea873709ce) (w 0x1264311407181f2 0xdac1b38057040e 0x15143cb832b00c2 0x141c06c869480c3)) (q (w 0x1c61a2844900e2 0x14b204cc36b040d 0x17541368633011a 0x1bc053408d8212) (w 0x1cdc273808d009a 0xd142ea826d0212 0x130417a86a6809b 0x4dc260409d83ae))) (q (q (w 0x20c057c215013f 0x11c02285ab03f6 0x3662a28499013a 0x81c0c5c36b0f19) (w 0x11a4236845d07d2 0x13020c8c10f01b2 0x1241c383c902e6 0x173c0e381d1098a)) (q (w 0x5ce13d82ae8093 0x16bc232830306f9 0x5ca11ac45b06da 0xcda024c2450092) (w 0x3760e8817301ba 0x42c10c81450055 0x51603786948217 0x12406e84c50216)))) (q (q (q (w 0x175c2e7850705a2 0xd140878191046a 0x139a024c449070e 0x13428380490f1e) (w 0x12622485d500e2 0x22c107815d0b55 0x16a026c0b70106 0x5e411c405b819a)) (q (w 0x20c02d8215040e 0x11c02285ab03f6 0x151424c81d7009a 0x81a026c5d5021e) (w 0x11a4236845d07d2 0x43c2ea818b009a 0x1124024858a809b 0x1754030804c8093))) (q (q (w 0x101c20e404d821e 0x16e24c846303ae 0xcd2024c0490ca9 0x115433e40618f66) (w 0x3642fa84690bae 0x175c1db870e80e3 0x16c06a835b06c6 0x141c10380fd0646)) (q (w 0xd141ab834d06a6 0xa9c224854500e2 0x9b43d980a680e3 0xd1403040cd89ce) (w 0x116c2fa86330217 0x3fc06685e90bae 0x9e4224807109ce 0x72418780c280e3)))))) (q (q (q (q (q (w 0xabc07580e908f2 0x2ba061c0fd06c6 0xddc380837d016a 0x2bc1ad80d4815f) (w 0x116c23285af0606 0xd141a480c30bae 0x9e41538387058a 0x6b412285cf0b16)) (q (w 0x141c07e85450932 0x1c432a851f04da 0x2d6224858b0a3e 0x11cc1d1824d0185) (w 0xcf41fe83ff05aa 0x19f410684790842 0xd142fa85d706c6 0x3ca066c4490baa))) (q (q (w 0x19f41068479026e 0xd8c19a806f0432 0xda40c3870681d3 0xd341a9820707e6) (w 0x175c2fa85fb0e36 0xe1c16280cd01d2 0x147c13c82a70baa 0x33622485cf0b16)) (q (w 0x3a63d9867909cd 0x9b405a80eb8a0e 0x147c2ea8071019a 0x126224858b0092) (w 0x1ecc27387830989 0x3e408e81210246 0x16742a280718962 0x422485d50092)))) (q (q (q (w 0x12ec0ea817a8093 0x2d62dd8147098a 0x1d9c05b80470b55 0x184c3df859c819b) (w 0x17d40f784330bae 0x3ce1ab826d0422 0x2d40aec1530d51 0xe6a05ac5450932)) (q (w 0x40c06e82cd004e 0xac02380b500ba 0x3cc283810f019a 0x173c21a821907ca) (w 0x51c10a84330eca 0x9e22485bb068a 0x173c01380c30a3d 0x126421981ad0eca))) (q (q (w 0x151410c8215048a 0x141c1a4834504f6 0x11242dd814701e6 0x1340f485ce804f) (w 0x10142e7404d8056 0xd8c19b8771059a 0x1bc045804d0a3e 0x17540a38345004e)) (q (w 0x9e13d84490b76 0x1361f383c3072d 0x2d408181d1055d 0x91413d80f30a0e) (w 0x10d402685cf0432 0x9c1db85bb028e 0x1022013c4490baa 0xd94103835307da))))) (q (q (q (q (w 0x51c10a86b306d2 0x5ec1c581b680bb 0x12641f681610b46 0x116c0a385f508ca) (w 0x22c2d580450fba 0x175c02ec05d00de 0x162c16282a7004e 0x16ec1f285d50a8a)) (q (w 0x180c1f040278892 0x1514013859d0386 0x9e22485d50b76 0xfbc3ed81b90329) (w 0x10cc0fd8467011e 0x180c10c82110572 0x3ac2ce82610386 0x15142c580f3004e))) (q (q (w 0x11242ea85bb028e 0x22e1f78194804f 0xb5a05ac66d0329 0x12401340c3860a) (w 0x48425840278002 0x17ec1a983f28093 0x1b4405a40dd8bea 0x6040d984990f9a)) (q (w 0x24425940b582fa 0x3ae1e384528123 0x21410a842f089d 0x3ce19c8387090a) (w 0x40e08787670cb1 0x3ce013809f01e5 0x16f40b0c3c50f55 0x492079c02701e6)))) (q (q (q (w 0xcda0b9c215085e 0xdbc1bb41818cba 0xba417583030702 0x1f740c3c5af08ca) (w 0x3ac09284290323 0x5cc03783390ede 0x6ce37b84c282e7 0x9c079809f02e5)) (q (w 0x2fc08f81b2836f 0x114c2dc817907f2 0x9842ca833901d6 0x47e21d85bf0c02) (w 0x5e619c80eb0e35 0x6dc092811f041e 0x47e079802702e6 0x2d60a3862d0169))) (q (q (w 0x11c02281350c85 0xf140a383e5016a 0x3ce0798027023e 0x5f208fc3ab0ba1) (w 0xadc1c2417382a6 0x854362843306e6 0x21431786d90432 0x17441c183ba8367)) (q (w 0x9c2de812705a2 0x10bc0a28214836f 0x16f404f85bd036e 0x1a1c13686b0813f) (w 0x516168833700de 0x1bc1ef84090429 0x4dc1a283370712 0xb441c184c10caa)))))))) (q (q (q (q (q (q (q (w 0x181c27f41b7813e 0x16520dcc06f00ee 0x184c0e1c4ff0cf2 0xb6405441c98c66) (w 0x1a440d3835f032e 0x115409385b907f2 0x13fa0e4c1c90852 0x18cc0e141d58cf2)) (q (w 0x7242df845b0bee 0xcd419b834505f6 0x27c0db84df0372 0x3cc0138001058a) (w 0xc1c09383f4813f 0xe641cb842f0352 0xf1421a82150432 0x8c09540f3828e))) (q (q (w 0x854011c399072e 0x51c226842b085e 0x9c04f812b878a 0x27e0ad86aa804f) (w 0x6a630984290899 0x1304353813702e5 0x6de013857882e7 0x15ec1e2805f0ae9)) (q (w 0xce43b7845301d6 0x5f41e3857480bf 0x4dc0a98035081e 0x1a9c16f82dd0712) (w 0x196c1c184c10be6 0x70e22485770ade 0x144c1f6878706f9 0x12fc33a84650236)))) (q (q (q (w 0xfc1a287190632 0xb7c198833705ba 0x63c2d3411b89aa 0x104c0d382d90636) (w 0x17ac35483f902b6 0xe1c166839507be 0x15ec214842b0236 0x70c1e286e9089a)) (q (w 0x159c162805f09aa 0x9c2bb81b70002 0x52406140018892 0x1dec215804d072a) (w 0xe1c2ba85eb0bda 0x1f241984027878a 0x2361ab808c8187 0x2aa08dc32500a5))) (q (q (w 0x52416b40ab807e 0x10c41ca83970602 0x2aa0d3c3c508ca 0x100434140ab820a) (w 0x5c37d41b786be 0x3642dd40178a8a 0x150c1ec84690eca 0x5c2eb848d0b9e)) (q (w 0x1f8402485570b3a 0x11242a283450baa 0x16ec1688332802f 0x58c022838b0d8e) (w 0x1bc04185ab01de 0x11243f0854502ea 0x162c27380170baa 0xce407540178892))))) (q (q (q (q (w 0x1dac0b1c58901df 0x12343b5858e82eb 0xf140c3858c8387 0x113c2298429087a) (w 0x7260ba840d0672 0xb4426c82610059 0x139426f848d0706 0x1c1426781f7078a)) (q (w 0x72426b84eb09d2 0x188427441c9868a 0x7243b784d709a2 0x1242c641c9868a) (w 0x70c3b5852f0afa 0x137a024c1750ede 0x135c38283c50caa 0x400b81c90092))) (q (q (w 0x654017809c802f 0x16ac22f83d90b76 0x193c3258633088e 0x292017c5430a8a) (w 0x16ea024c17b006a 0x12409b81470d9a 0x96424c81df02be 0xf62024c4490a8a)) (q (w 0x1c5c234808f00ca 0x12404ec1f7095e 0xbc28387b30202 0x28c24685cf0a86) (w 0xbe22485d50a8a 0x98421386e30139 0xbc31085d68093 0x151405180490b3a)))) (q (q (q (w 0x16a017c4490baa 0xd5c030405b8646 0x162c2ea802f068a 0xb2017c0a30892) (w 0x16e401c838305a2 0x17e201cc1f70b36 0x1dc19b40618caa 0xb41368505013b)) (q (w 0x17442dc838305a2 0xf140fb84cf091a 0x9b404d415f8e0a 0x374385409b83ee) (w 0x197c0168141090a 0x7dc26783830136 0x26e38283c5087a 0x276242809d0a11))) (q (q (w 0x1ab406ec70b066d 0x14fc1a682ec8283 0x2740a086210df6 0xf1417b81f70136) (w 0xe0af80030e0a 0x1b64047800d0465 0xc00880070262 0x10f40fb80a302be)) (q (w 0x9b41c1802c8007 0x1e42cf86510bf2 0x1e1e281f702d2 0x16f425883750091) (w 0x112401c83ab0bf2 0x1c141e284cf02d2 0x3621e844f0146 0x182008c74d0a65)))))) (q (q (q (q (q (w 0x2740a0803304c6 0xc0088007001a 0x5a42248705078a 0x4ac2c140038146) (w 0xbc001858d028a 0xe00080170146 0x1b0a003c1e50b9d 0x11242ea82d101b2)) (q (w 0x11c0228134801b 0xf941e180b5009a 0x342dd4011828e 0x3622485d50022) (w 0x4a400bc0f9014d 0x1894358820700de 0x141c136848906ae 0xb622482d10cf6))) (q (q (w 0xb5c21883530ec9 0x2d4202804d003a 0xb42dd81470786 0x175400684e70676) (w 0x136c11a400d8892 0x2ba00ec5bb021e 0x116c23285af0606 0x3541ad84db0b76)) (q (w 0x7428f827901fa 0x18cc28382a70436 0x172016c5bb08b6 0x151410d802d07ca) (w 0x12342eb82a70892 0x11242ea800d0b9e 0x116c319850701d2 0x342e7848d0bae)))) (q (q (q (w 0x1672006c4490baa 0x42ea800d00e2 0xe22485450006 0x81a006c35500cd) (w 0x1b0a016c36506d2 0x1b44011402f85a2 0x1b40b940338f32 0x1162de84850073)) (q (w 0x1140a3802301e5 0x8e09383c70856 0x1762022c48d0ba2 0xe22024c44d0876) (w 0xe0c16e805d8822 0xf142e885bd090a 0x1160228049078e 0x16e2030c0ef0005))) (q (q (w 0x10a41e2818709b6 0x18419c812508a6 0x12342378003008a 0xb4401c40678002) (w 0x19ec27f4071878e 0x10a4319807109be 0x51c0264071824e 0x1c6093842b00e2)) (q (w 0xbe017867b0cd5 0x1394017812b0b71 0x114246806700e2 0x142a033c0010006) (w 0x10a427586330cf6 0xf1c09380610c56 0x19c0008003008a 0x10a426d818680c3))))) (q (q (q (q (w 0x1dbc19c81250b7e 0x30a038c7ab078a 0xe0c16884eb08b6 0xb7402e802e80f3) (w 0xbe168838300f2 0x116c080863309fd 0x137c0dc85bf014e 0x4ac0228071005e)) (q (w 0x4001806700c2 0x4dc0428214805f 0x16f2022c2d10982 0xc011812b023e) (w 0x4dc0d9859e8047 0x176400182d10982 0x8c02483c50b7a 0x1812011c02f0006))) (q (q (w 0x9840d4804986ea 0x1761e380eb0276 0x5e413080450bf1 0x4940958453085e) (w 0x8c0b484490672 0x166a022c003005e 0x1bc35882610756 0x130a030c2d10d2a)) (q (w 0x12c407c81230f06 0x165429c84df0372 0x11402e812b00c2 0x116011802f0006) (w 0x30a030c05d00e1 0x165422d80678706 0x1a4a038c5a10ca2 0x142c29184c9007e)))) (q (q (q (w 0x48c22783750bee 0xa2c38d811d022a 0x174095807104c2 0x8c02280610e72) (w 0x49a001c003005e 0xe42b740238876 0xc2bc402f8cb6 0x1034013802e8073)) (q (w 0x9e2248577078e 0xe2017c617043d 0x15ba013c003004e 0x196c2bd845b00ce) (w 0x11438485f2808b 0x1ba42bd40458ade 0x1762248577091a 0x119c15d83ef050d))) (q (q (w 0x19e08a877700c3 0x1c61b182830d05 0x10a438480670a26 0x15a4315844d0af6) (w 0xf14382856700ba 0xe40138575008a 0x400185770a56 0x80c26040018892)) (q (w 0x1752001c38305a2 0x4b408140278892 0x24c2504039821e 0x46431e84b70ee6) (w 0x1fc39084ff0672 0x332022c20100de 0x11d202ec545018e 0x8b41d082750842))))))) (q (q (q (q (q (q (w 0x1e61fc86a902a6 0x24204dc42b0731 0xc8c1034091812a 0x1514070837d0196) (w 0xaca04ec1190a8e 0x173c262810503a2 0xd9c10383270652 0xcec1c0837b0252)) (q (w 0xe02057c1090146 0xdac103800d064e 0x1792006c06906ce 0x1a62ee85e10552) (w 0x15b429080850071 0x12143b5858d03e2 0x13a419c8453078a 0xe601380010b3e))) (q (q (w 0xcda042c36d0f59 0x1a5205ac021090a 0xaa405340c780f6 0x2d42c685dd0bca) (w 0x401c807b0b3e 0xf142264039804e 0x33608e8252816b 0xaea06cc7ab09bd)) (q (w 0x16fa070c27501f2 0x3a622983c50c5e 0x17441e287270b79 0x9c27480ef0f56) (w 0x7c409b820a81e7 0x84226858d0136 0xcdc1668485078a 0x3cc03d80270137)))) (q (q (q (w 0x1fc19b40f38002 0x1ba406684850a12 0xe407985d90a92 0x1d4a013c001004e) (w 0xbcc2eb40398626 0xfe401740cd8b9e 0x81a081c27b01e7 0x1e4c19a411f87da)) (q (w 0x31c0004123866e 0x147c04b805c818f 0x151406f85d706c6 0x17608c835706b6) (w 0x81a096c3450c99 0x147a098c34d06a6 0x48408686e70d2e 0x4d627385450b3a))) (q (q (w 0x1e2a0a0c15b0441 0x1e22073c0e7012e 0x464013835705a2 0x139c000807f0a0e) (w 0x1b407341458892 0x115421080c281cf 0x56e16880270cfa 0xe0c1d084710005)) (q (w 0xb44073851f02b6 0x42eb87c10b16 0x1442ab415b8892 0xd5c2a280550126) (w 0x14d42c540518232 0xd9428f820700a2 0x5140ad836d06d2 0x4037807f0a0e))))) (q (q (q (q (w 0x1a5422484e7004e 0x99c0f2822480a3 0x1fc283811706ae 0x167434a812100de) (w 0x139c013800100a2 0x2da028c449070e 0xfc4103405580da 0x37c2f3836906ca)) (q (w 0x1b62a2857f06ae 0xd2a049c357009d 0x147c01582a10096 0x13c23283ed0ada) (w 0x1f042eb845b0f72 0xdec1be85450166 0x7c408c835b06ae 0x173a059c05d0b16))) (q (q (w 0xd8c28f809d0206 0x162c1ad83570166 0x1bc03f850700ba 0x9c27380510b76) (w 0x147a04ec4490002 0x175c0d580b78ada 0x162c0f880b3013a 0x1fc283811900ba)) (q (w 0x1514013800100de 0x112402885bb09ce 0xfbc0ce85fa80bb 0x1c7414b82270452) (w 0x5241b185d7087e 0x25c2ab851f008e 0x2761ad85450b16 0x12c1f682a10695)))) (q (q (q (w 0xdf43dc8465009e 0x11c22d8357010e 0x12e2c88506808f 0xd6c2a2802b008e) (w 0x43c2eb809d03e2 0x2743e085350a3e 0x1e42e7404f8b76 0xb341a280798952)) (q (w 0x11242eb8337066a 0x2763ee864c810f 0x10fc2bf871d030a 0xd6c2a2808708b6) (w 0x1442dd84490b16 0x12a043c0270892 0x147c08782990126 0x7c43e085350bae))) (q (q (w 0x402e804f010e 0x9c02884e70a8a 0x1d12027c35b0892 0x1760c58765064e) (w 0x106414a831701ed 0xf0c1f383230c6a 0x1d94218804c810f 0x2ce13f8684809b)) (q (w 0x11941b48365023d 0x2cc2eb845b0f46 0x141c1ab804d0b9e 0x11242c5854500fe) (w 0x9fc24687708167 0xa5c016871c81bf 0xfbc06f85d7087e 0x13437f85cf07da)))))) (q (q (q (w 0xcd419b8345059a 0x147c0a480b30a8a 0x139c2c580970aae 0xd5c03c402d8892) (w 0x1fc0738507059a 0x11242c583a50bae 0x173c24680cc8167 0xcdc1a282cd0952)) (q (w 0xe942eb80b3066a 0x1e2059c4490b16 0xd5c08c8055059a 0x162c037807f0a0e) (w 0x37c2e740558892 0xcdc1a282cd0952 0x1562248055066a 0x1b41f786490a0d))) (q (w 0x1542eb845b0afe 0x151401680b30a3e 0xb622484e70b16 0x59202ac07f0a0d) (w 0xf9c232804d0286 0xdb 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,92915846938676),(1,8188108853),(3,9150454352606141546608),(4,138553096519884),(6,74962293119616027949506680),(7,981897982156128310),(8,9335137994713458876569),(9,119860593524883),(10,711654513232298005),(11,10804731924),(12,1842008535035191302),(13,8412530547011919970441),(14,631425893744300615319357169784),(16,136904567087273),(17,140204444623017),(19,138549807366248),(20,9335097462319832473769),(21,9150301217023463555192),(22,42041865971307289040777062620426838040),(23,60480119357495),(24,67102393575606632236368007),(25,8560320677882140893348),(28,77078245493997729314750673),(34,75264044810559924933664789),(35,2843689416621632933018757225398168078972543109),(36,8892326058355617923241),(37,9150287688076867575858),(38,9335137994716076122276),(39,74959636293042664142020632),(40,9150346227178059636760),(42,1116978477548347413),(44,4503234736435614099234905578946695),(45,626470505813427430125217325218),(46,5132063720829588397348999016996984),(47,1121495274604404788),(48,626473226191606417274399096991),(49,238707824627187731),(51,76473782494092578958622879),(52,35737819324441),(53,139104999669917),(54,626470506108633878800385720470),(56,572017632795353119),(62,32039965665502439871258630),(66,1148538865755349149),(67,344405802962584252797945000420061824147606),(69,9335119980315284979874),(70,626472622171364408590058324088),(72,6715330999293802741814),(73,1148557004878659741),(76,9150589483137300160632),(77,9298280502369118789652),(78,9335178506218914463764),(79,57178765844487),(80,100066162565253),(85,4362280977),(87,5030582323383494016307255791026201),(90,136905708314793),(91,9150296695276122333234),(94,972865490711109768),(96,32039854985037997009944582),(97,9335178458385259184196),(98,86871620378757),(99,761166618122035225),(100,75564874335441879613825181),(103,819754098428919829),(104,37887460549781589250162963966414004372),(106,3726665675341310451741),(107,38688024583647283223175189),(108,1121523865865715736),(110,139653278580756),(112,106115489062945),(113,9334917291935585738773),(116,1121515065813483620),(117,136905372663977),(118,810734804546076693),(119,136905372278937),(120,42374274409554355372751187503551291542),(121,572019282062852151),(129,572019282062876727),(131,69822679662623),(133,1117014214092980344),(134,76471679295035155393274009),(136,869294244757758097),(139,1139516820409262233),(141,7711671380095188181124),(145,3911115110478271184916),(146,16712122521),(147,136905708413097),(148,120960776265888),(149,136904567070889),(150,9335178506218914463837),(151,100616253898804),(152,1139547059999326328),(154,76473708436860169336913944),(156,292763115857453076),(157,9335174030108285902912),(158,2150098844208105591415721020260358),(159,3837377668281373466665),(160,3691397127),(167,810742502202318980),(168,1026915284316102788),(174,11208220785),(176,136904566972569),(177,9187298296758539255862),(178,76473819180403598646591638),(179,1044931881914916873),(187,76473450452714097404715028),(191,2150192939136366236044702490181636),(192,125356539822100),(193,32038895677780574146494492),(195,628950013739516831068491284633),(196,69826572116009),(197,1085488470368190623),(198,864795044384989340),(199,1677877256),(200,628950013739516831068222332948),(201,14905541226988472623148),(202,102266259734690),(203,21269940117222111009066642534304415810),(209,1139532214645030940),(211,76473745632149423563350185),(212,9335174025162362724533),(216,76775866167871466177216660),(219,69825968332862),(220,9335079421524586995733),(221,8191178623676855869590),(222,1108016912255041711),(223,35736208482312),(225,76775976713199329022058550),(226,71937838568131166416920721),(231,1135039057156775977),(234,8412417914133369004052),(236,869296994543485073),(238,7121303497298836471967),(239,1085469776657326242),(240,576522881891893296),(241,1085473625552068770),(243,144297004877223096899010250649341482123268),(245,60480119300137),(246,869278299422359576),(254,77078356138432821441503394),(255,619044376919470616649068347538),(259,1117012568181407864),(267,9335043396581295685780),(270,34088551882793),(277,13691822245),(285,544759509646406076895413289100),(286,1144000077460652053),(287,9408979019151762096290),(288,1139529466739392672),(292,9334903781686459678748),(295,9335169516061083279512),(299,851279847053607069),(315,139104060186781),(318,564555368375268550273353826452),(322,869299743725289634),(323,869299742987010207),(324,1148524020670759074),(326,140198672515126),(328,9408978994412750389408),(329,1148555360443310239),(330,860288145685758111),(331,1148522920622260386),(337,135802303979684),(346,1139516820879065233),(354,1491011),(355,981897982156251301),(357,981897982156013608),(363,13691822212),(369,191321265004572),(370,9371950405424745013374),(371,262470492037476332790507159556),(375,932334193106534532),(382,262463237744544753136515039236),(383,1139516820744962208),(389,548888),(392,548917),(407,14631461010),(455,3984965149812410720297),(465,32039965719552235623956508),(466,140204712583327),(474,9408843893572164059160),(475,1220700),(491,1139511323186667673),(492,76473819180408546650243222),(493,5172628522505696250155073262354552),(496,1139516820744962201),(497,139101979844796),(517,131957436039342),(522,9150454357554480742416),(525,9335137999664684245168),(529,57181383073833),(539,9408979020800895213716),(545,9335079391288017469470),(546,139103052849180),(547,1139543212245295261),(552,136904768684215),(556,88520953937948),(560,83572547723273),(570,572024230469181502),(574,77078356079876674463203382),(577,140203706269886),(580,139102919237789),(581,140204712624285),(587,57179168382983),(588,1139514621721690274),(589,14942340130748496445506),(590,136904767946806),(594,138548264091780),(596,9335137994716076343465),(604,1080947483116970008),(608,827428),(615,136905372393641),(621,1810533),(622,981897982156111924),(625,1139514621251829917),(631,9335174030110970650850),(637,38689795687281930933903401),(641,77078356084364336608592032),(658,2751668244),(660,2751701017),(664,7121267467951591915677),(666,35737819324447),(669,9408979023553701380196),(677,35736208482324),(683,9150409303414520447096),(686,8892199941621052342431),(694,35737819299871),(697,105015844151461),(704,5132046386041928847735396098187420),(707,8892199941622461644960),(712,35737685082141),(716,869298093048455313),(722,12617949347),(723,32039854985039649364393990),(725,1116972980930379896),(727,9335178533160573698252),(729,69822679785503),(731,869291496649801887),(736,1139516821281816738),(738,77078097798411661318832287),(740,9408978992213727289506),(742,9408663735841026490518),(750,32989040255001),(751,450601),(752,3557031961),(753,576530577600528439),(754,4161200181),(755,140204713017564),(757,1067452075250319412),(758,1139547611097506012),(759,138549270151198),(760,972864940955320456),(761,7382827109),(762,140204712886460),(764,8597047495454515265576),(765,140204713017532),(766,76472970675217152016138400),(767,100617461989524),(768,135802303979668),(769,869296994543542434),(771,139100368904340),(772,30240126828569),(773,1139543212245614780),(774,1031427680909017257),(775,9335043396581027332258),(776,16711876791),(777,1139548159443738805),(778,139104998891581),(779,7382827059),(780,1148510267580416030),(782,1139548159443640477),(783,77078356079855239423131810),(787,9076653868811560534184),(791,17114800344),(792,1148536666195222681),(793,139104999612573),(797,7121303503347090104497),(799,1148557009711120606),(800,6174449693),(802,5132068668962635908014202881851551),(803,14831493149),(806,9335178522162974015650),(810,827484),(811,98966515687445),(813,125356405727284),(814,125356539945014),(815,103366375415972),(817,71335183677961894102401192),(819,103366375415941),(820,99517749108884),(823,3691421734),(824,35737819201567),(825,1148557009711120574),(826,70377267453983),(832,508933148923707417),(833,572017632795672638),(834,572019282063114302),(835,819740904289386517),(836,76473782512126769952628914),(837,9335174023512826806453),(838,106113676853272),(839,139100369068205),(840,576530579479994462),(842,827412),(846,1148555360443285663),(847,125357210992660),(849,1026924081684324520),(850,7969808689242353901701),(851,827430),(852,8523751462),(853,57178765844518),(855,8255291496),(856,76471494881629913486237764),(858,125356405587988),(859,1085489570484183200),(861,9076667379610442653856),(862,1107989974220185766),(863,138550545940501),(864,138001327235220),(867,1031427681043259561),(869,1139548160853319868),(871,9334921795541790883988),(873,1067474072463057056),(874,106113610014781),(875,9371765713852846030886),(877,1031423832416747653),(878,1148557005482770607),(879,1107986125795221654),(880,38387564029692099004981277),(882,576530578875482129),(883,9408978994411810865312),(884,140204444524713),(885,855784546394038422),(889,9334921796641772290208),(892,631425893485965129097560735903),(894,1085473625216491680),(895,9335115476717939490980),(898,16712007863),(899,631425893670432554441829171358),(900,1080962875139153972),(902,1144014365272825887),(906,1080962876816883733),(907,103366241173637),(908,98966516727829),(909,9335165022361691324597),(910,1148557009710989502),(911,9335079442970970595496),(912,1026919681288339477),(913,9076622340864383107224),(914,999920078052106393),(915,69826572517477),(917,106115557138460),(918,1139516820879220884),(919,1139516820879220900),(921,22542136057876),(922,9335165015761937146024),(924,684616416888258584),(926,1148557009711145167),(927,1148557009375109293),(928,16712122473),(932,1139543212245352635),(933,631425892784718605332130275478),(935,6778445865),(938,1139531664957284500),(939,140204444549336),(946,1139548160853319900),(949,16711606425),(950,860257355198955614),(951,17114800281),(954,9334921799940239065116),(955,9334921799940307173535),(956,9335119980314076512296),(957,136905708413157),(960,609123930057148854216512536616),(961,17593863929873),(962,1148557009912316094),(967,2147721241),(968,999920078052122777),(969,32039965719552235154194460),(970,6752269522881900617749),(973,32988906012701),(974,1067455377946484898),(975,1148557008569901229),(976,35737684926489),(978,1148557009911931039),(981,16712007833),(983,136905372770520),(984,16845127730),(985,1116978479696379925),(986,67076786413621),(987,121),(988,1148557009375502556),(992,69823350890549),(993,3691397161),(1001,71335183677961894706446504),(1003,981897982155882520),(1006,1810452),(1009,1031423832416788613)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdb401580470a0d 0x175c28f8591021e 0x151410f827b04f2 0x1d2c283404783e2) (w 0x147c2c8810f06da 0x87c13d82790bae 0x77a03cc1f10a8a 0x1743b2841f08be)) (q (w 0x2ce2a283c307ce 0x12a066c2cd066d 0x11c03c404b86ae 0x139c000804f005a) (w 0x112401380510b76 0x99c0e9860e805b 0x1a142e74047822e 0x1fc19b82cd0952))) (q (q (w 0x1442dd80470a0e 0x162c2eb82830002 0x1b9c086851f0de6 0x16742a284e70242) (w 0x1124013802d026a 0xd5c02a8334805b 0x40168047868a 0x17ea016c449004e)) (q (w 0xcec006404f87de 0x31c016400d8212 0x1562a5851e80a3 0x141c08085e10001) (w 0x31e051824e80f3 0xfb42368245015d 0x31c1b58367040e 0x342eb85cf091a)))) (q (q (q (w 0x162c01680a3074a 0x9c1ab80510b76 0xb403d80550892 0xb1a028c4490002) (w 0x12a422e8323064e 0x2be3b2804d0b02 0x1124016805100f1 0x1e60f8859080a3)) (q (w 0x4016806900a1 0x31e03d878280a3 0x9c00bc0170de5 0x4016807b0a8a) (w 0x37e22480510b3a 0x36c11b81990305 0x8842ee8609035e 0x7c40538335043e))) (q (q (w 0xb403d80df0b16 0xb622480510002 0x139206dc16309ad 0x36a06fc4cf0ed6) (w 0x403d80df0f82 0xc741d140e7805a 0xdfa07bc2dd0662 0x65c18c810d8672)) (q (w 0xc2c39380f7059e 0xd741af835b00f6 0x1fc1b18459091a 0xb407383f90002) (w 0x8439384de822f 0xb41008117019e 0x40c073800100f6 0x1abc348411781ce))))) (q (q (q (q (w 0x123408b811f87f2 0x1f0400040e781ce 0xb406f80db022f 0x19741a2817681b7) (w 0x37e19b8335059a 0xc4419b81010f25 0x16e209ac335014e 0x16220a2c4cf0042)) (q (w 0xcdc168814501be 0x9c00080db00d2 0x60206dc0e7005a 0x1dac19c8453078a) (w 0x51634a84de81bf 0x4d406f84d70042 0xb4000835f06ba 0x36c246811f01ce))) (q (q (w 0x115406140db822e 0xe1c182d10006 0x33a022c0210089 0xc022858f0ede) (w 0x1dbc26f40c38402 0x45e01085bf01cf 0x163c0a4c76f09ad 0x30e0618695022e)) (q (w 0x116c3d2864d0d39 0x163c29785150876 0xc1a284430042 0x30c03d87a1066a) (w 0x36c013802d0002 0x45e09284ea8187 0x56e38c84d10125 0x1a541ab807f0a15)))) (q (q (q (w 0x114c1e285bf030e 0x45c07783390852 0x1e94076411789d6 0x8042b6876f02b6) (w 0x3341ce415b83e2 0x17141e283ef0286 0x134426f87a506da 0x56c2b6876f099a)) (q (w 0x7c408b843b0006 0x56e30a82088287 0x36c0168143004d 0x30c03480010186) (w 0x5842c140278002 0x11606f8003008a 0x135c01087950289 0xaea022c001008a))) (q (q (w 0x18c06040c3850e 0xcd404f81b7068e 0x10a403384cd0506 0x1c6434a84df016a) (w 0xc2c00082010996 0x117c301406389a2 0x99c08e806b0582 0x1ba400184de80cf)) (q (w 0x1364033806309d6 0x116000804509a2 0xce4214807f0321 0x3bc001812509fe) (w 0x114237800102c2 0x494214806a80c7 0xf140c3406784ce 0x3bc19c842908a6)))))) (q (q (q (q (q (w 0x34c03381a3024a 0x18e237804500c6 0x114031876f022d 0xf1434f40458002) (w 0x91409b817d0576 0x17743048153006a 0x3e413a82210152 0x7c403d80a7043e)) (q (w 0xb040ee82ba80c7 0x1792033c1150eee 0x1774053824501c2 0x18c02240c180f6) (w 0x8428c40638002 0x59c35440db8a2a 0x17b407d8589014a 0x2962c18249078a))) (q (q (w 0xad407c80c70985 0x36c05280210de6 0xcd41a287770c06 0x14e2052c25500f6) (w 0x294010c52f0042 0xfe43b640a58006 0x2d430185b90572 0x11a4214845f024e)) (q (w 0xcd41a28021014a 0x36a052c07b0006 0xc01040c78006 0xd8c06380670043) (w 0x1140008063014a 0x19e00185f8808b 0x1104022857d0e0a 0x116000806302d2)))) (q (q (q (w 0x160c148837308f9 0x12741e285bf01d2 0x127403380210006 0x5a42208063008a) (w 0x56c19a40218002 0xaec03f8774808b 0xfe40178275008a 0xc2ac83c10abe)) (q (w 0x48409287ab0852 0x1342031c1f109a6 0x10a4307844f0672 0xb0415d8469036a) (w 0x82419a8245068a 0x843e1806280cf 0x99c035406383e2 0x31e0ab866e814b))) (q (q (w 0x18e01080630aa6 0x137c3bd84b905c1 0x10f415a84610846 0x36e26884d309ae) (w 0x37e2c183c10b11 0x10f427b824900d5 0x36c03f81250852 0x19a070c02100c6)) (q (w 0x37c1fc80678c2e 0x154421181210f56 0x8406d80e10ed6 0x1dac2be40db80c6) (w 0x18e03180db09b2 0x1c6206dc79f0511 0x38622d8201014a 0x1c741fb837300cd))))) (q (q (q (q (w 0x137c3cf828908fe 0x10ec070862f0846 0x134426984eb08b6 0xe3a033c0630042) (w 0x38616885fb07be 0x1594074c0c70b1d 0x19c092843b087a 0x1c72033c0630042)) (q (w 0x45e22d847f062a 0x19c26c876f0b41 0xdd4227406380c6 0x1b3c3aa860100cf) (w 0x49e26884d504c2 0x15ba0a1c2d10d61 0x1aa42f5415b8caa 0xd140ab815b070e))) (q (q (w 0x11a42a7857b0ace 0x10f4214860108ce 0x1a9c2b7415f824a 0xf04354857482c7) (w 0x55c0b181678f56 0x9842a7857b0ace 0x49c092843d02be 0x17f41ba871e824f)) (q (w 0x1a3c143415f84c2 0x133434682ff0576 0x1af20b1c26109a2 0x1a0c0a984d704ea) (w 0x58c1b183a703d6 0x57c3bd84e507f2 0x58e26984d1089e 0x5ce0ab86a909c9)))) (q (q (q (w 0x10f439a84d70d96 0x135413081630852 0x1a220b1c1ed09a6 0x1a3c0ca845f03f2) (w 0x1cd40ad41758b4a 0x159c0c485ea82b7 0xe1c233854f0af6 0x5e419c868a82f3)) (q (w 0x10a4234834502b6 0x1ad20adc125087a 0x15ec2b3815702ce 0x10f40ad82610a9e) (w 0x49c0378163024a 0x1ce2093c0630042 0x49c237843b024a 0xfe40f5412780c6))) (q (q (w 0x10ec21e85a10afa 0x15a409d859b024a 0x18c09384d90aa6 0x76415e40638042) (w 0x4ee03d8524824f 0x12f422f8275024d 0xfc23480f90bca 0x2a41a280a7048a)) (q (w 0x149c2a883350bba 0x169a093c07b0276 0xfc054415b8586 0x4ec29382b5097a) (w 0x113a01fc07b024e 0x9842d2812782be 0x59e3a7856682c7 0x1bc0b382610285))))))) (q (q (q (q (q (q (w 0x6242f582768287 0x1d520bcc5670cae 0x9842d286cf00ce 0x19e037814302f2) (w 0xbfc15d828f02e9 0x14920a1c261022a 0x1c2033c03f00ce 0x50c2af851107f2)) (q (w 0x1134227815f0ef6 0x19c2a785270aa2 0x1aec3074067807e 0xd5c08e85310866) (w 0x4bc27a826700d6 0x149403780770e5a 0x1e040a5828480e3 0x1cb4397815f0cce))) (q (q (w 0x153c293826103ee 0xfc0338071089e 0x29a01fc0630042 0x4ec031406781f6) (w 0x15440f8804480e3 0x18c010807b00e2 0x11601f843d0852 0x15ba0a1c2610e69)) (q (w 0x57e21e814302ce 0xeda0bac1790a49 0x9843098213068a 0x10a40af838702ea) (w 0x18c010843d085e 0x14420afc045007e 0x13cc037806100ce 0x84c0a1868b06ea)))) (q (q (q (w 0x149c13086130c66 0x10bc022815f0a9e 0x18c010803f0852 0x15ec1308212807f) (w 0x195a022c43308b6 0x1372030c26704c2 0x195c1448351022e 0x8620a1c57b0a56)) (q (w 0xfbc0a1844d0726 0x11423484670612 0x15ea022c06100de 0x19a030c54d024e) (w 0x144c05284f50cae 0x1840b1845b0526 0x3ee07d878e80c3 0x8403080450a49))) (q (q (w 0x116038803f00c6 0x10ec05285290a15 0xfc03180450852 0x29407d84f2808b) (w 0x116c21d82930a22 0x8401f80450aca 0x4ec2a9403f80c6 0x11601f802100c6)) (q (w 0x1142b480e300c5 0x154c0318525007e 0x1712010c03f0042 0x1c741508499009e) (w 0x11634a85b4807f 0x2d4030c5250ab5 0x138403d86950b6a 0x11143aa4063824a))))) (q (q (q (q (w 0x182038c06f00ee 0x1c434a85b50256 0x15c2030c12509c2 0x842cb806100c6) (w 0xf4c1ea87b480c3 0x1c608a80c280c7 0x146c1b1828308f5 0xa8c23381a500e2)) (q (w 0x1614031857104c2 0x10a421d843d0b96 0xf541e8859700c2 0x1d04010c0210a7a) (w 0x18e1d7802080c3 0xecc277833909c9 0xea403180d908a6 0x1c6030842b0042))) (q (q (w 0x9840d480490e35 0x2961d985888093 0x10ac060858309de 0x1c403183a9087a) (w 0x157a038c02100c2 0x153c13086cb0766 0x15ba05ac4290ab2 0x15d2024c4530092)) (q (w 0x98430640c18766 0x2d402484ef0182 0x10bc21580210752 0x8403183b900e2) (w 0xecc2cd404980c2 0x18c2ca83a909de 0x84030842b0092 0x1261a082068043)))) (q (q (q (w 0x140a030c5b30a3d 0x31c2c540638242 0x1574030858a80e3 0x162a030c5450b0e) (w 0x9d42a282850bca 0xb341ce85ba816b 0x11b41a283310caa 0xf3405a819b033e)) (q (w 0x48415d82c100c2 0xee4070406182d2 0xaec06d85ba8183 0x151403085d70182) (w 0xecc00340618242 0x1842b0802d0582 0x8427385c30242 0xe1c26d871e800f))) (q (q (w 0x78c1f0406182d2 0x162a060c5450e92 0xaec31d8275005e 0x173c1fc812107c2) (w 0x1842dd83b90182 0xbc03185d6805f 0xbe2a280610b76 0xecc2dd80110b9d)) (q (w 0xbc2b08001075e 0x139c2e180070aee 0xc7c17040078042 0x76c20a85cf0082) (w 0x4841dc80b5057e 0x70420d402f8aee 0xecc15f85bb0b9e 0xb430183a9075e)))))) (q (q (q (q (q (w 0x1704090802f0ac2 0x1c132825504c2 0x842a284e70b86 0x4743d940078f6e) (w 0x1ec4234402f8146 0xcd41108345073e 0x162a030c07b03e2 0xb42a28061002e)) (q (w 0x1c03d80210b86 0x19c3bb851e802f 0x99c28380070cae 0x186010854504c2) (w 0x1a031c3bd0845 0x19e01085770276 0x19c2b08061002d 0x5e3db80210aee))) (q (q (w 0x9041ab8129040d 0x2a43d98489005e 0x10c13080a30676 0x1e0038021002e) (w 0x16ea017c1470065 0xea40178033875e 0x9840038561005a 0x1edc01085c3002e)) (q (w 0x5e1d985ce800f 0x1c01087b70b39 0x10c40148164800f 0xa606481948043) (w 0x1202017c27b0439 0x8fc14b84030092 0x17ec23483eb07d2 0x12621f845b0a8a)))) (q (q (q (w 0x10a421587d30d95 0x1863bd83c107ce 0x1ee421f873d0261 0x7d40f9817e80cf) (w 0xef400140a3884a 0x137c3908524816b 0x14ea05ac0b50ed6 0xbc2df40c18876)) (q (w 0x2d403185830182 0x10c16f40b5800e 0xef432d876b09aa 0x2d42b781670ade) (w 0xe5c1f1822a816b 0xf9c3658431072a 0x18405a40c18782 0x153c1d78002816b))) (q (q (w 0x30c03085588187 0x11c3054061816a 0x5da023c0630b76 0x81a05ac337059a) (w 0x8ec02e818b061a 0x1bfc0a78005003e 0xd5c3b2845d07ce 0x12ac1718320800b)) (q (w 0x6402082f9094e 0xcc424b82df05ba 0x139c08c8005059a 0xea405a806f00f6) (w 0x9bc3b284310cc6 0x16a420680d306ae 0x11c03185bb07ce 0x1603085770ac2))))) (q (q (q (q (w 0x9c40d080cd0dfd 0xa9c3ee876508be 0x18c2dd83e7000e 0x15dc283807f008e) (w 0x160308561000a 0x16ba00cc40b0ce5 0x1d5a00fc4650da6 0x117c04540478796)) (q (w 0xfbc14a802880bb 0xd64232402988d6 0xdc054406187da 0x11a402e846c806f) (w 0x91c17e405d89c6 0xdc340818f027a 0xb4c09c81cd0086 0x177c2c74037866e))) (q (q (w 0x1c01b84eb0ed6 0xe9a045c5cb0b62 0xefc04583fb02aa 0x1dac074408b8ba6) (w 0x22e045807b09d6 0x16243b5854b09c9 0x24c3d2851d0a6a 0x5ba05ac0070a82)) (q (w 0x91409e803b02b2 0xd1402e8469035a 0x146201dc139066a 0xce43d284df0a96) (w 0xf2c29c87570126 0xe9428740c3800e 0x1344034852f0a96 0x146c01b40c7800e)))) (q (q (q (w 0xea01bc54b0a2e 0x1e9401b830b09c2 0xefc0638093035a 0xde22d8007039a) (w 0xd94009832f03fd 0x21409487070722 0xce43b581190eae 0x96c1ab84650876)) (q (w 0x4e22d806100d6 0xa9c05a80c3006e 0x28a01bc00700c6 0xcdc09c859105a6) (w 0x6608b8018810b 0x27622d80c70139 0x87419a852f0259 0x6413a809d0ed6))) (q (q (w 0x17d200cc43b08b6 0xa9c00c818d0fba 0x3da00cc037000e 0x45c1da40378b4e) (w 0x33a04ec43b0f0a 0x27413a82970bca 0x9bc001872100c2 0x1ec268845b00d6)) (q (w 0x11a001c715077e 0xa9c00183390026 0x18fa001c019000e 0xe61b686310072) (w 0x13dc0f8856d09da 0xc38c83390ed6 0x116c21d801900fe 0x1442001c0070116)))))))) (q (q (q (q (q (q (q (w 0x4c3d284d30f42 0x149c00382a70126 0x1e43d086188033 0xe42884047800e) (w 0xce43b585510a6a 0x64279804709a6 0x116c00386950ab2 0x6600185650876)) (q (w 0x4641ab8013003d 0x1fc26984f30672 0x159422d801900f6 0xe00382a70006) (w 0x139402181010159 0xd7409140138a0a 0x1494272401986be 0x12341df811e803f))) (q (q (w 0xb7a023c0070073 0xd7c1ae81230586 0x7840698043008e 0xefc00381cd091a) (w 0xc2c00c811e808f 0x73424681e1008e 0x34c003801f077e 0xbe0178588803f)) (q (w 0x4641bd835b0072 0xd5c00f83390ed6 0x4d4003401f800e 0xc2c04284ca8073) (w 0x47c1af835d0072 0xefc0e6848d03c2 0x1622009c0070026 0x145201cc50500f2)))) (q (q (q (w 0x40c1ad83630f22 0x123419a8345023e 0xce43b58039077e 0xc003801f0026) (w 0x7e0a080368027 0xde1be831909f5 0xd6c1b180ed0212 0x12341ab83f9023e)) (q (w 0x1c38a8719077e 0xdec1ad811e8073 0x11e19c83570232 0x1861df8007091a) (w 0x7c41af835d003d 0x78403084f7023e 0xbc1df81cd091a 0x1d418580390ed6))) (q (q (w 0x1c009807b00fe 0x4d426940138006 0xd7408185510ed6 0x156c1d9811f06be) (w 0xc009855f091a 0xecc023401f800e 0x1ec03f84d309e6 0x4c2af848d003e)) (q (w 0x105a001c0070006 0x1aaa009c31b07fa 0x1dbc26a401f82ae 0xc2a7857b0a4a) (w 0x6fc289402f800a 0x1c6402180930f4a 0x1dbc295800709aa 0xc2a7857b005e))))) (q (q (q (q (w 0xd5c02e402f800a 0x1dac0f585668073 0x44c1ab8036808f 0x1b9429284bf0e32) (w 0xd8c289804709aa 0x1234384811f06b6 0x153c1df81cd005e 0x1400380030aea)) (q (w 0xbe10281e68007 0x16a42e1803b000d 0x116c03185bb0a8a 0xec04285068077) (w 0x7342d485c30bae 0x158400285cf077e 0xee00180070aee 0x47c003824b0031))) (q (q (w 0xefc2bb85a90b86 0x173c01d848d0ac2 0x6600380050006 0x64a023c1cd0559) (w 0xb3c24d80470272 0x6408f835d066e 0x170c01d848d0026 0x1c0e685770b52)) (q (w 0xc2e78561077e 0x170c0174019800a 0xefc00381cd0b52 0x20400285cf0ac2) (w 0xc2bb801900ea 0x108c1f685ba805f 0x45c1b282070bce 0x9bc1ab82970e3a)))) (q (q (q (w 0xefc2a2843f0916 0x1c403f85070b9e 0x642b080050bae 0xab201dc0030aee) (w 0x11e24681cd04fe 0x24202ec1f70fc5 0x4cc3914061812e 0x2e005805880c7)) (q (w 0x47a02cc3c109dd 0xdb4078406b8766 0x1d61d785f280e3 0xa2005c2f10015) (w 0x18cc279402989c6 0xa54032823080f3 0x199c109814b011e 0x1960fb843d0cbe))) (q (q (w 0x4bc14680b100c5 0x13c14b40638436 0xa7c031861f0b92 0x80431786dd0c4e) (w 0x13aa027c1f7087a 0x13c2b2876b0a4a 0x22430040638006 0x10ac02c408184da)) (q (w 0x1c3436b40598ef6 0xdec1f682e4810b 0x43c3ee84650252 0xce421480850a46) (w 0x37429284eb024a 0x15942c781570772 0x14940a44085800e 0xfe1b6803e8113)))))) (q (q (q (q (q (w 0x1332045c2790d55 0x22c3b784d1007e 0x55c1dc869501ce 0x10ec00380890a4a) (w 0x40403c4089810a 0x1e622d8007014e 0x22403c876f09a5 0x18e0018063010a)) (q (w 0xd5c32f839308d9 0x1640a2407984da 0xa540ae822e810b 0x1334032808984d6) (w 0xf2c03c806b06c6 0x134404284e5091a 0x10f40fb876b0e0a 0x37a042c525000e))) (q (q (w 0xbba047c40d0d2a 0x2e400780830016 0xdec030834d06a6 0xd8c28a810f0d4a) (w 0x1624246806b06b6 0x10bc0408453011e 0x14bc26b81250672 0x2e2928007010a)) (q (w 0x3e18e803d05cd 0xce422983a9003d 0x1c13d8145007b 0x20602c85250016) (w 0x5ca042c48d00d5 0x2c13d8081007a 0x1562005c525000e 0x2242af403d8d2a)))) (q (q (q (w 0xf402c807900ca 0x1134269854b0a22 0x154421e81f70ed6 0xf60058527000e) (w 0xdf41f683250595 0x9b41ab848908da 0x156423a877880cb 0xd5c34a845508da)) (q (w 0x404279826d0c66 0x1c01e827b014e 0x3cc2af40798016 0x1a542ac80590103) (w 0x134c19c84530752 0x2c01e827b00f2 0x2e003800300c6 0x1c01ec3af004d))) (q (q (w 0x116022802680c7 0x1e60d381d7083d 0x22622880eb0149 0x160c1d980590b11) (w 0x1c01380630e0a 0x18c382858480c7 0xea41e2804480c7 0x2a416d8336808b)) (q (w 0x1a42b88001011f 0x18e003804500c6 0x22419c870509ad 0x1a60318007008a) (w 0x9c270876b0b09 0x1a6031800700d2 0x7c406082450411 0xecc26a84df09ca))))) (q (q (q (q (w 0x1eac2708027075e 0x2c022806300d2 0x75426f4063800e 0x1eac21486330d2a) (w 0x114031812b089a 0x262005c0070016 0xebc028404586ce 0x2c2e1800700c7)) (q (w 0x3408580ae80d3 0x1a42dd83b30b9e 0x1c00c8051054e 0x1c02a800b0b86) (w 0x81a006c00b09ce 0xd341a98045010e 0x841d985cf0eca 0x25c08783af0b76))) (q (q (w 0x1441d4800d0a8a 0x2c2e180070032 0x1c03180188043 0x5a02ac00b0b86) (w 0x12c02a85bb0166 0x842c581f1021e 0x64028800d0aee 0x3600585c3000e)) (q (w 0xcdc1a282cd0951 0x1a542dd8019066a 0x2142e740218016 0x175c1b180210097) (w 0x2c006851f000e 0x162c03380328043 0x147c0108535002e 0x15dc00c800d00a2)))) (q (q (q (w 0x36003800b0b86 0x40428f808d0a0d 0x158200cc4e701fe 0x139c00c80218e66) (w 0x156005800d000e 0x1b1c026805b0261 0xf6202dc545028e 0x7dc36582110296)) (q (w 0x10742b986ea80c7 0x81c1cd8323080e 0x1d941a9834d05ae 0x9ac36f83d90856) (w 0x155c031849904b2 0xf9c02d805500ba 0x342a286950b76 0x14202ac00b0b16))) (q (q (w 0x170c010805b8766 0x139c02a85cf000e 0x15402540218016 0x12e00580070bae) (w 0x1914014805701e9 0xca4103845d0196 0x12c1ad8379064a 0x147c28384c506ae)) (q (w 0x3e407f8101020a 0x1a542dd833b0042 0x34003854509ce 0xc2010c00b0b16) (w 0x13042dd814b052a 0x1c5c09b80830b56 0x6ec24c82110426 0xd8c28f8097021e))))))) (q (q (q (q (q (q (w 0x7dc010804b06b6 0x175c00685450b16 0x6405340218016 0x2c003800d09ce) (w 0xa61dc801e8033 0x1a542dd80110ac2 0x1c010827b001a 0x2c2e780190bae)) (q (w 0x7e13d801e8033 0x641df80070042 0xb7a010c00b0bae 0x3e1df82dd001e) (w 0x64010805b0ac1 0x6600580070b86 0x151402481fd047d 0xdb437c40218e7e))) (q (q (w 0xcd41a287b88063 0x55c35380498b76 0x3400c80210b16 0x8600585cf0016) (w 0x158402883af0091 0x2c2e185cf0042 0x162a010c019000e 0x12600c800b074a)) (q (w 0x1c005854b09cd 0x17ec351879c8097 0xe1c36e85c90422 0x340fb800b0a8a) (w 0x52c2e640518032 0x1742e485570422 0x151402885bb0096 0x6400681f70016)))) (q (q (q (w 0x2c2c580490a3e 0x2c29285608093 0x10bc3f1802a8097 0x151400e803f00e2) (w 0x147c0ab808a8057 0x12402584e70056 0x1c0058561077e 0x842068019001a)) (q (w 0x2c2e1802100b6 0xec4355400b800e 0x35c158400d82ae 0x134403b84f08033) (w 0x17433483da8043 0x137a024c54503ee 0x54c353804b8372 0x5440628295045e))) (q (q (w 0x17fc09781b10cd2 0x2c037843d03ee 0x342028c0030402 0x11b410b845f034a) (w 0xd5c319826d0912 0x154028868680ab 0x146005806f0006 0x2ec0a8810f0141)) (q (w 0x6c10a8669017e 0xce43b5844f085e 0x134c03b84f28037 0x1dc00684fe80af) (w 0x6dc03e8654801b 0x132c1d8809f00b7 0x15c00684e109be 0x86c162823d04f6))))) (q (q (q (q (w 0x1bc02a801b00a2 0x3600180070016 0x10c28281cd02e1 0x56c007405180ee) (w 0x1ac009815906ba 0x1cc24681cd0d52 0xc2c27084cb09ca 0x1dec09b83a900a2)) (q (w 0x1a1c21e85ff0e0a 0x1bc303823d00ae 0x9ec014400f800e 0x39408d837c8027) (w 0x19d4266810906d6 0x13ac27287d7091a 0xd6c089806480a3 0x19d42f184bd0a22))) (q (q (w 0x157c13d848d0156 0xfb402885df0aca 0x85c236814b029a 0xd5c223826d0912) (w 0x4c0034051800e 0x3c028823d00ae 0x34001800b00de 0x43c03080b8801f)) (q (w 0x70c03583630a2a 0x114c3b5858f01be 0x7340b540518672 0xea42b285d302ae) (w 0x9ec009808080c3 0x85409b805100c2 0x16421783a90db6 0x3c19c844f08a6)))) (q (q (q (w 0x2c037800d070e 0x52006c003000e 0x88c33882750d3a 0x10ec22d800702ae) (w 0x8402b861f0d0e 0x116c319806f0036 0x4e13c8028801f 0x15c343803f002a)) (q (w 0x116c31980070042 0x13c3b7843b001e 0xe0058003001a 0xbc1de82d1027d) (w 0x16ec00185770ac2 0x1bc02a400d8006 0xc2007c00d0016 0xc2dd854509b6))) (q (q (w 0xd8403e4015801a 0x3f413c865501aa 0xb4424b80150a3e 0x15842d485c3077a) (w 0x162c00385070b76 0x3c2a2800d0c3e 0x1eca00ac0030016 0xc005800f003a)) (q (w 0x6c009851e8037 0x3430f858b000e 0xc2b080150a8a 0x7dc04b827c802b) (w 0x9ec24b805a8037 0x1bc087801b0b16 0x141c00685a90b86 0xef400a85d7000e)))))) (q (q (q (q (q (w 0x3c3d982d10ac2 0x3600185bb0016 0xd8c07e827f01a9 0x141c2dd800d0a3e) (w 0x542eb8007001e 0x11435b400d8006 0x112007c3530262 0x3c1c0837b064e)) (q (w 0x9ec00c400f821e 0x424022837c802b 0x9b4360861c8033 0x1ecc03d83570aee) (w 0xc005806f09ce 0x1d941b881ba8037 0x19a410983d90932 0x15140fb805d0aae))) (q (q (w 0x7c2c5401d821e 0xee421b85d7003a 0x2c0378005001e 0xc003800d0ac2) (w 0xd6c01b400f8036 0x141c03583f906ae 0x15dc01d807f091a 0xefc003810f0016)) (q (w 0xc2b0800f0b9e 0xc015401d8036 0x641928206803f 0x3940a683ed00a6) (w 0x12240c2821708da 0x15141ab803904da 0x6ec1ad806a8033 0x7dc04b82130932)))) (q (q (q (w 0x542c540218a8a 0x123400c85070042 0x73400e801f0bae 0x43c003800f0b9e) (w 0xc2b0800b00de 0x173a007c01b001a 0xbc01d8005008e 0x147c0018561000e)) (q (w 0x120a002c003001e 0xc8c201841d036a 0x17ec098849906d2 0x561f385450f72) (w 0x71c09883230839 0x9141ec82ab0eca 0x17433482130aae 0x661f3854503ee))) (q (q (w 0x162c00ec157020d 0xee434183f70032 0x542eb836304fe 0x1bc223850701fa) (w 0x6c00685610016 0x14001800f0a3e 0x4c2c54015800e 0x34005806f0092)) (q (w 0x14007851f0036 0x3600380030ac2 0x84c28382450dc1 0x19d42c581f707ae) (w 0x73400685d7091a 0x1bc00380150b9e 0x147c00d85610016 0xe0028003001e))))) (q (q (q (q (w 0xc2b883af0001 0x16005807b0e42 0xd5c38a85eb00f1 0x1c642958039070e) (w 0x41d480050766 0x2c001807b0ae2 0x1c270803c800b 0x1e2006c0050006)) (q (w 0xecc38a400f87ce 0x3426f8039001e 0x134427080270752 0xc0038357000a) (w 0x61a002c00b0e32 0x10a403f8027088a 0x1dbc02f83a9078a 0x3bc19c87ab089e))) (q (q (w 0xc002800b000e 0x4dc260804a800b 0x1eac226842f042a 0x14095800b00de) (w 0x1d42da400d8006 0x341d4802707a2 0xc00280070256 0x360598032800b)) (q (w 0x12a402680250aad 0x15141d785bb00da 0xd5c006400f86ae 0x162c0f880b70232) (w 0x170c0168007001e 0x139c001807f0a0e 0x5c002800b00f6 0x170c001802d0aee)))) (q (q (q (w 0x1bc3034007800a 0xb2006c0070016 0x442dd85c3075e 0x2c00687b30006) (w 0xb400b8005000e 0x1edc00285c30006 0x16dc12881e28007 0x15e2002c6fd0aba)) (q (w 0xd3c39240078006 0x87c36a82088017 0x1d42de400d83e2 0x17442ec83f902c2) (w 0x3e2b180ef0ede 0xecc000807b0135 0x3c27485630b8e 0x4ac35f808e8023))) (q (q (w 0x4e27483af0b7a 0x1ec2d985ef0019 0x4c01380010b3e 0x133c011858d0bb2) (w 0x3c27480110ba2 0x177c000c5630b8e 0x9ec0148000801b 0x462c6859f001f)) (q (w 0x1634009c15702dd 0xefc00ac0410ed6 0xca42e881cf098e 0x131a00bc001064e) (w 0xc8c19281cf002a 0x114c00b83a90012 0x16f200ac3390002 0x5e19687af0caa))))))))) (q (q (q (q (w 0x15e412281f10f35 0x167c00b81110b32 0x1dbc2ec8549001e 0x2c28482eb05e2) (w 0x541b3837b068a 0x1632005c10f0672 0x2e19c800b0c22 0x14241a286410af1)) (q (w 0xd9c1b5800906aa 0x43c0058381021a 0x140e740158672 0xd400780130b3e) (w 0x1dbc2ec80010a92 0x1dac2c684530752 0x1619c8015021e 0x2f42f880950949))) (q (q (w 0x113c21786a5000a 0x160878339002a 0x241aa86470a11 0xe04086836706d6) (w 0x2619c810f0016 0x1c30881110021 0x176419c85490012 0x1632002c0050ede)) (q (w 0x43b58521003a 0x16002876f0bb2 0x6fc26381c50a41 0x6f40e381cb02a6) (w 0x95c0b8816d0b3e 0x84c28481370e56 0x2a403780770bfe 0x152400381f70772)))) (q (w 0x10c006858d087a 0x1e00284e90002 0x14274813b0001 0x1edc2ea4001800e) (w 0x30002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h11 h28 h36 h42 h43 h44 h51 h58 h59 h62 h92 h100 h112 h122 h128
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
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
  have u35 := (R u51 (R u43 (R u36 Z1773 36) 43) 51)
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
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have u171 := (R (R (R u43 (R (R (R Z2194 u11 11) u35 35) u41 41) 43) u44 44) u59 59)
  have u205 := (R u171 Z3716 171)
  have u208 := (R u171 Z3718 171)
  have u209 := (R u171 Z3719 171)
  have u213 := (R u171 Z3722 171)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u210 := (R u209 Z3861 209)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3883 u210 210)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3463 u210 210)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3578 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1288,(R u51 Z2823 51),(R (R u1 Z18 1) u5 5)⟩,⟨(R u42 Z479 42),Z1569,(R Z3260 u128 128),(R u42 Z479 42)⟩,⟨Z789,(R u101 Z1932 101),Z3955,Z789⟩,⟨(R Z1041 u92 92),(R (R u112 Z2487 112) u128 128),Z4052,(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R (R Z1365 u11 11) u28 28) u59 59) u155 155),(R u57 Z2923 57),(R u65 Z69 65)⟩,⟨(R Z564 u107 107),Z1599,Z3661,(R Z564 u107 107)⟩,⟨(R u112 Z822 112),(R Z2035 u48 48),(R Z3979 u62 62),(R u112 Z822 112)⟩,⟨(R u85 Z1107 85),(R (R (R u51 (R Z2615 u35 35) 51) u59 59) u179 179),Z4078,(R u85 Z1107 85)⟩⟩,⟨⟨(R u36 Z160 36),(R u85 Z1488 85),Z3052,(R u36 Z160 36)⟩,⟨Z619,(R (R Z1658 u92 92) u128 128),Z3905,Z619⟩,⟨Z920,(R u101 Z2304 101),Z4010,Z920⟩,⟨(R u85 Z1170 85),Z2684,Z4155,(R u85 Z1170 85)⟩⟩,⟨⟨Z404,Z1539,(R u121 Z3144 121),Z404⟩,⟨Z720,(R (R (R u36 (R Z1843 u35 35) 36) u44 44) u164 164),Z3934,Z720⟩,⟨Z968,(R u43 Z2400 43),Z4031,Z968⟩,⟨Z1222,Z2766,Z1222,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2852,(R u65 Z23 65)⟩,⟨Z497,Z1583,Z3269,Z497⟩,⟨(R u112 Z807 112),(R u101 Z1939 101),(R Z3959 u62 62),(R u112 Z807 112)⟩,⟨(R u85 Z1064 85),(R (R Z2562 u58 58) u178 178),Z4061,(R u85 Z1064 85)⟩⟩,⟨⟨Z88,Z1384,(R u121 Z2935 121),Z88⟩,⟨(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140),Z1609,Z3742,(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u112 Z2052 112),Z3983,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1111 85),Z2647,Z4097,(R u85 Z1111 85)⟩⟩,⟨⟨Z184,Z1511,(R (R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59) u188 188),Z184⟩,⟨Z647,(R u101 (R u65 Z1703 65) 101),Z3917,Z647⟩,⟨Z925,(R u42 Z2347 42),(R Z4014 u62 62),Z925⟩,⟨Z1197,(R (R Z2694 u100 100) u115 115),(R Z4159 u62 62),Z1197⟩⟩,⟨⟨(R u65 Z441 65),Z1543,(R (R Z3207 u122 122) u128 128),(R u65 Z441 65)⟩,⟨(R (R Z747 u11 11) u143 143),(R u101 Z1889 101),(R Z3938 u62 62),(R (R Z747 u11 11) u143 143)⟩,⟨Z989,(R u112 Z2416 112),Z4035,Z989⟩,⟨Z1229,Z2793,Z1229,Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1336 u92 92) u122 122),Z2873,(R u65 Z31 65)⟩,⟨Z539,Z1588,Z3325,Z539⟩,⟨Z811,(R u101 Z1986 101),Z3963,Z811⟩,⟨(R u85 Z1069 85),Z2568,Z4065,(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1390 u92 92),(R u121 Z2939 121),(R u65 Z126 65)⟩,⟨Z595,(R (R Z1631 u28 28) u160 160),Z3816,Z595⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58) u170 170),Z3987,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1142 21),(R u51 Z2651 51),Z4101,(R u21 Z1142 21)⟩⟩,⟨⟨Z291,Z1527,(R (R Z3102 u92 92) u122 122),Z291⟩,⟨(R Z670 u69 69),(R u42 (R u36 Z1726 36) 42),Z3921,(R Z670 u69 69)⟩,⟨Z932,Z2365,Z4018,Z932⟩,⟨Z1202,(R u37 (R u21 Z2716 21) 37),(R Z4163 u62 62),Z1202⟩⟩,⟨⟨(R u42 Z463 42),Z1547,Z3213,(R u42 Z463 42)⟩,⟨Z772,(R u101 Z1895 101),Z3942,Z772⟩,⟨(R (R Z1015 u28 28) u148 148),(R u112 Z2462 112),Z4044,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u57 Z1239 57),Z2799,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1340 u92 92) u122 122),(R Z2906 u128 128),(R u65 Z63 65)⟩,⟨Z546,Z1595,Z3521,Z546⟩,⟨(R u112 Z816 112),Z2011,Z3973,(R u112 Z816 112)⟩,⟨(R u21 Z1081 21),(R Z2591 u122 122),Z4074,(R u21 Z1081 21)⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1475 85),(R (R u121 Z2945 121) u122 122),(R u36 Z150 36)⟩,⟨(R Z614 u92 92),(R (R Z1654 u92 92) u128 128),Z3895,(R Z614 u92 92)⟩,⟨Z894,(R u112 Z2268 112),Z4002,Z894⟩,⟨(R u85 Z1166 85),(R u51 (R u36 Z2657 36) 51),Z4144,(R u85 Z1166 85)⟩⟩,⟨⟨Z344,Z1533,(R u57 Z3118 57),Z344⟩,⟨Z684,(R u36 Z1831 36),Z3925,Z684⟩,⟨(R u51 Z946 51),Z2375,Z4026,(R u51 Z946 51)⟩,⟨Z1216,(R u101 (R u85 Z2742 85) 101),(R Z4167 u62 62),Z1216⟩⟩,⟨⟨(R u42 Z474 42),Z1559,(R (R Z3236 u59 59) u191 191),(R u42 Z474 42)⟩,⟨Z777,(R u37 Z1907 37),Z3946,Z777⟩,⟨Z1031,(R u112 Z2483 112),(R Z4048 u62 62),Z1031⟩,⟨(R u121 Z1268 121),(R u51 Z2811 51),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1296,Z2840,(R u65 Z19 65)⟩,⟨Z488,Z1572,(R Z3261 u128 128),Z488⟩,⟨Z791,(R u101 Z1934 101),Z3956,Z791⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 (R u51 Z2490 51) 57),Z4057,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R (R Z1366 u11 11) u28 28) u59 59) u155 155),(R u57 Z2925 57),(R u65 Z70 65)⟩,⟨Z565,Z1600,Z3668,Z565⟩,⟨(R u112 Z823 112),(R u112 Z2045 112),Z3980,(R u112 Z823 112)⟩,⟨(R u85 Z1108 85),(R (R (R u51 Z2616 51) u59 59) u179 179),Z4088,(R u85 Z1108 85)⟩⟩,⟨⟨(R u36 Z161 36),Z1496,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u188 188),(R u36 Z161 36)⟩,⟨Z621,(R u37 (R u1 Z1666 1) 37),Z3910,Z621⟩,⟨Z922,(R u101 Z2313 101),Z4011,Z922⟩,⟨(R u85 Z1171 85),Z2686,Z4156,(R u85 Z1171 85)⟩⟩,⟨⟨(R (R (R Z429 u11 11) u41 41) u137 137),Z1540,Z3204,(R (R (R Z429 u11 11) u41 41) u137 137)⟩,⟨Z722,(R u37 Z1873 37),Z3935,Z722⟩,⟨Z970,(R u43 Z2401 43),(R Z4032 u62 62),Z970⟩,⟨Z1223,(R Z2777 u62 62),Z1223,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2855 u115 115),(R u65 Z25 65)⟩,⟨Z499,Z1584,Z3271,Z499⟩,⟨Z808,(R u101 Z1941 101),Z3960,Z808⟩,⟨(R u85 Z1065 85),(R (R Z2563 u58 58) u178 178),Z4062,(R u85 Z1065 85)⟩⟩,⟨⟨(R u1 Z89 1),Z1387,(R u121 Z2936 121),(R u1 Z89 1)⟩,⟨(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140),(R (R Z1627 u28 28) u160 160),Z3749,(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u112 Z2057 112),Z3984,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1112 85),(R u51 Z2648 51),Z4098,(R u85 Z1112 85)⟩⟩,⟨⟨Z284,Z1512,(R (R Z3099 u122 122) u128 128),Z284⟩,⟨Z648,(R u101 (R u65 Z1704 65) 101),Z3918,Z648⟩,⟨Z927,(R (R Z2353 u48 48) u62 62),Z4015,Z927⟩,⟨Z1199,(R (R Z2696 u100 100) u115 115),Z4160,Z1199⟩⟩,⟨⟨(R u65 Z443 65),Z1544,(R Z3209 u122 122),(R u65 Z443 65)⟩,⟨(R (R Z749 u11 11) u143 143),(R u101 Z1891 101),Z3939,(R (R Z749 u11 11) u143 143)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u112 Z2417 112),Z4036,(R (R Z1011 u28 28) u148 148)⟩,⟨Z1230,Z2794,Z1230,Z1230⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1337 u92 92) u122 122),(R Z2880 u184 184),(R u65 Z32 65)⟩,⟨Z541,Z1589,Z3327,Z541⟩,⟨(R u112 Z812 112),(R u101 Z1987 101),Z3964,(R u112 Z812 112)⟩,⟨(R u85 Z1073 85),Z2580,Z4066,(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1391 u92 92),(R u121 Z2941 121),(R u65 Z128 65)⟩,⟨Z600,(R (R Z1632 u28 28) u160 160),Z3823,Z600⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R u42 (R Z2139 u41 41) 42) u44 44) u170 170),Z3988,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1156 85),(R u51 (R u36 Z2653 36) 51),Z4102,(R u85 Z1156 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1529,(R (R (R Z3104 u92 92) u122 122) u128 128),(R Z296 u69 69)⟩,⟨Z671,(R u42 (R u36 Z1727 36) 42),Z3922,Z671⟩,⟨Z936,(R u112 Z2369 112),Z4019,Z936⟩,⟨Z1213,(R u37 (R u21 Z2719 21) 37),Z4164,Z1213⟩⟩,⟨⟨(R u42 Z466 42),Z1550,(R (R Z3232 u59 59) u191 191),(R u42 Z466 42)⟩,⟨Z773,(R u101 Z1896 101),Z3943,Z773⟩,⟨Z1016,(R u112 Z2468 112),Z4045,Z1016⟩,⟨(R u57 Z1242 57),Z2802,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1341,(R Z2907 u128 128),(R u65 Z64 65)⟩,⟨Z550,Z1596,Z3522,Z550⟩,⟨(R u112 Z818 112),(R u36 Z2017 36),Z3975,(R u112 Z818 112)⟩,⟨(R u85 Z1103 85),(R Z2592 u122 122),Z4075,(R u85 Z1103 85)⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1481 85),(R u121 Z3026 121),(R u36 Z151 36)⟩,⟨(R Z615 u92 92),(R (R Z1655 u92 92) u128 128),Z3899,(R Z615 u92 92)⟩,⟨Z896,(R (R (R Z2273 u100 100) u106 106) u107 107),Z4006,Z896⟩,⟨(R u85 Z1167 85),(R u36 Z2659 36),Z4145,(R u85 Z1167 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1536,(R u121 Z3132 121),(R Z349 u69 69)⟩,⟨Z687,(R u36 Z1834 36),Z3926,Z687⟩,⟨(R u51 Z956 51),Z2382,Z4028,(R u51 Z956 51)⟩,⟨Z1217,(R u101 (R u85 Z2745 85) 101),Z1217,Z1217⟩⟩,⟨⟨(R u42 Z475 42),Z1560,(R (R Z3237 u59 59) u191 191),(R u42 Z475 42)⟩,⟨Z778,(R u37 Z1910 37),Z3947,Z778⟩,⟨(R Z1036 u92 92),(R (R u112 Z2484 112) u128 128),Z4049,(R Z1036 u92 92)⟩,⟨(R u121 Z1271 121),(R u51 Z2813 51),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1305,Z2841,(R u65 Z21 65)⟩,⟨Z491,Z1580,(R Z3262 u128 128),Z491⟩,⟨Z794,(R u101 Z1936 101),Z3957,Z794⟩,⟨(R u85 Z1060 85),(R Z2537 u115 115),Z4059,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1367 u11 11) u59 59) u155 155),(R u57 Z2927 57),(R u65 Z71 65)⟩,⟨(R (R (R Z587 u11 11) u44 44) u140 140),Z1603,Z3670,(R (R (R Z587 u11 11) u44 44) u140 140)⟩,⟨Z830,(R u112 Z2046 112),Z3981,Z830⟩,⟨(R u85 Z1109 85),(R (R (R u51 (R Z2618 u35 35) 51) u59 59) u179 179),Z4094,(R u85 Z1109 85)⟩⟩,⟨⟨Z175,Z1500,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u188 188),Z175⟩,⟨Z622,(R u37 (R u1 Z1678 1) 37),Z3915,Z622⟩,⟨Z923,Z2329,Z4012,Z923⟩,⟨Z1180,Z2688,Z4157,Z1180⟩⟩,⟨⟨(R u65 Z434 65),Z1541,(R (R Z3205 u122 122) u128 128),(R u65 Z434 65)⟩,⟨Z723,(R u37 Z1879 37),Z3936,Z723⟩,⟨(R Z984 u115 115),(R u112 Z2411 112),Z4033,(R Z984 u115 115)⟩,⟨Z1226,(R Z2778 u62 62),Z1226,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2859,(R u65 Z26 65)⟩,⟨Z502,Z1586,Z3273,Z502⟩,⟨Z809,Z1957,Z3961,Z809⟩,⟨(R u85 Z1066 85),(R (R Z2565 u58 58) u178 178),(R Z4063 u62 62),(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1388 u92 92),(R u121 Z2937 121),(R u1 Z91 1)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R Z1628 u28 28) u160 160),Z3756,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z2060 u100 100),Z3985,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1129,(R u51 Z2649 51),(R Z4099 u62 62),Z1129⟩⟩,⟨⟨Z287,Z1514,(R (R (R Z3100 u92 92) u122 122) u128 128),Z287⟩,⟨Z657,Z1712,Z3919,Z657⟩,⟨Z929,(R u112 Z2358 112),Z4016,Z929⟩,⟨Z1200,(R (R Z2698 u100 100) u115 115),Z4161,Z1200⟩⟩,⟨⟨(R u65 Z447 65),Z1545,(R (R Z3210 u122 122) u128 128),(R u65 Z447 65)⟩,⟨Z751,(R u101 Z1892 101),Z3940,Z751⟩,⟨(R (R Z1013 u28 28) u148 148),(R u112 Z2418 112),Z4037,(R (R Z1013 u28 28) u148 148)⟩,⟨Z1231,Z2796,Z1231,Z1231⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1338 u92 92) u122 122),(R Z2881 u184 184),(R (R u65 Z34 65) u69 69)⟩,⟨Z543,Z1591,Z3328,Z543⟩,⟨(R u112 Z813 112),(R u101 Z1998 101),Z3965,(R u112 Z813 112)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2588 u122 122),Z4071,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z141,(R Z1392 u92 92),(R u121 Z2943 121),Z141⟩,⟨Z604,Z1634,Z3854,Z604⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58) u170 170),Z3990,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1157 85),(R u51 (R u36 Z2655 36) 51),Z4142,(R u85 Z1157 85)⟩⟩,⟨⟨(R Z297 u69 69),Z1530,Z3105,(R Z297 u69 69)⟩,⟨Z678,(R u42 Z1729 42),Z3923,Z678⟩,⟨(R u51 Z943 51),(R u112 Z2370 112),Z4020,(R u51 Z943 51)⟩,⟨Z1214,(R u37 (R u21 Z2720 21) 37),(R Z4165 u62 62),Z1214⟩⟩,⟨⟨(R u42 Z469 42),Z1553,(R (R Z3233 u59 59) u191 191),(R u42 Z469 42)⟩,⟨Z774,(R u101 Z1901 101),Z3944,Z774⟩,⟨Z1019,(R u112 Z2474 112),Z4046,Z1019⟩,⟨(R u57 Z1245 57),Z2803,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2909 u128 128),(R u65 Z65 65)⟩,⟨Z555,Z1597,Z3524,Z555⟩,⟨(R u112 Z819 112),(R u36 Z2023 36),Z3977,(R u112 Z819 112)⟩,⟨(R u85 Z1104 85),(R Z2593 u122 122),Z4076,(R u85 Z1104 85)⟩⟩,⟨⟨(R u36 Z157 36),(R u85 Z1482 85),(R u121 Z3029 121),(R u36 Z157 36)⟩,⟨(R Z616 u92 92),(R Z1656 u128 128),Z3900,(R Z616 u92 92)⟩,⟨Z897,(R u37 Z2284 37),Z4007,Z897⟩,⟨(R u85 Z1168 85),(R u36 Z2663 36),(R Z4146 u62 62),(R u85 Z1168 85)⟩⟩,⟨⟨Z353,Z1537,(R u121 Z3137 121),Z353⟩,⟨Z690,(R (R (R u36 (R Z1839 u35 35) 36) u44 44) u164 164),Z3927,Z690⟩,⟨Z957,(R u43 Z2394 43),Z4029,Z957⟩,⟨Z1219,(R u101 (R u85 Z2746 85) 101),Z1219,Z1219⟩⟩,⟨⟨(R u42 Z477 42),Z1562,(R Z3258 u128 128),(R u42 Z477 42)⟩,⟨Z780,(R u37 Z1911 37),Z3948,Z780⟩,⟨(R Z1039 u92 92),(R (R u112 Z2485 112) u128 128),Z4050,(R Z1039 u92 92)⟩,⟨(R u121 Z1274 121),Z2814,(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2842,(R u65 Z22 65)⟩,⟨Z496,Z1582,Z3263,Z496⟩,⟨Z804,(R u101 Z1937 101),Z3958,Z804⟩,⟨(R u85 Z1062 85),Z2541,Z4060,(R u85 Z1062 85)⟩⟩,⟨⟨Z87,Z1379,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),Z87⟩,⟨(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140),Z1606,Z3696,(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u112 Z2051 112),Z3982,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1110 85),(R (R (R u51 (R Z2619 u35 35) 51) u59 59) u179 179),Z4095,(R u85 Z1110 85)⟩⟩,⟨⟨Z181,Z1501,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u188 188),Z181⟩,⟨Z645,(R u101 (R u65 Z1692 65) 101),(R Z3916 u62 62),Z645⟩,⟨Z924,(R u42 Z2336 42),(R Z4013 u62 62),Z924⟩,⟨Z1182,Z2691,(R Z4158 u62 62),Z1182⟩⟩,⟨⟨(R u65 Z437 65),Z1542,(R (R Z3206 u122 122) u128 128),(R u65 Z437 65)⟩,⟨Z724,(R u37 (R Z1888 u5 5) 37),Z3937,Z724⟩,⟨(R Z985 u115 115),(R u112 Z2412 112),Z4034,(R Z985 u115 115)⟩,⟨Z1227,Z2790,Z1227,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1331,Z2862,(R u65 Z27 65)⟩,⟨(R Z507 u106 106),Z1587,Z3321,(R Z507 u106 106)⟩,⟨(R u112 Z810 112),(R u37 Z1974 37),Z3962,(R u112 Z810 112)⟩,⟨(R u85 Z1068 85),(R (R Z2567 u58 58) u178 178),Z4064,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1389 u92 92),(R u121 Z2938 121),(R u65 Z116 65)⟩,⟨Z593,(R Z1630 u160 160),Z3810,Z593⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z2112 u106 106) u107 107),Z3986,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1140 21),(R u51 (R u36 Z2650 36) 51),(R Z4100 u62 62),(R u21 Z1140 21)⟩⟩,⟨⟨Z288,(R Z1524 u62 62),(R (R (R Z3101 u92 92) u122 122) u128 128),Z288⟩,⟨(R Z669 u69 69),(R u42 (R u36 Z1723 36) 42),Z3920,(R Z669 u69 69)⟩,⟨Z930,(R u112 Z2359 112),Z4017,Z930⟩,⟨Z1201,(R u37 (R u21 Z2710 21) 37),Z4162,Z1201⟩⟩,⟨⟨Z459,Z1546,Z3211,Z459⟩,⟨Z761,(R u101 Z1894 101),Z3941,Z761⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z2434 u107 107),Z4042,(R (R Z1014 u28 28) u148 148)⟩,⟨Z1235,Z2797,Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1339 u122 122),(R Z2884 u184 184),(R u1 Z39 1)⟩,⟨Z544,Z1592,Z3505,Z544⟩,⟨Z815,(R u101 Z2000 101),Z3967,Z815⟩,⟨(R u21 Z1080 21),(R Z2589 u122 122),Z4073,(R u21 Z1080 21)⟩⟩,⟨⟨Z149,(R u21 Z1449 21),(R u121 Z2944 121),Z149⟩,⟨(R Z612 u92 92),Z1635,Z3866,(R Z612 u92 92)⟩,⟨Z883,(R (R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58) u170 170),Z4001,Z883⟩,⟨(R u85 Z1159 85),(R u51 Z2656 51),Z4143,(R u85 Z1159 85)⟩⟩,⟨⟨Z334,Z1532,(R u57 Z3117 57),Z334⟩,⟨Z683,(R (R Z1760 u100 100) u106 106),Z3924,Z683⟩,⟨(R u51 Z945 51),(R u112 Z2371 112),Z4021,(R u51 Z945 51)⟩,⟨Z1215,(R u101 (R u85 Z2736 85) 101),Z4166,Z1215⟩⟩,⟨⟨(R u42 Z472 42),Z1557,(R (R Z3234 u59 59) u191 191),(R u42 Z472 42)⟩,⟨Z775,(R u101 (R Z1904 u69 69) 101),Z3945,Z775⟩,⟨Z1022,(R (R u112 Z2482 112) u128 128),Z4047,Z1022⟩,⟨(R u121 Z1265 121),Z2806,(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),(R Z2911 u128 128),(R u65 Z67 65)⟩,⟨(R Z560 u107 107),Z1598,Z3602,(R Z560 u107 107)⟩,⟨(R u112 Z821 112),(R u36 Z2030 36),Z3978,(R u112 Z821 112)⟩,⟨(R u85 Z1106 85),(R u51 Z2598 51),(R Z4077 u62 62),(R u85 Z1106 85)⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1487 85),(R u121 Z3038 121),(R u36 Z159 36)⟩,⟨(R Z617 u92 92),(R (R Z1657 u92 92) u128 128),Z3901,(R Z617 u92 92)⟩,⟨Z898,(R u37 Z2285 37),Z4009,Z898⟩,⟨(R u85 Z1169 85),(R u36 Z2666 36),Z4147,(R u85 Z1169 85)⟩⟩,⟨⟨Z400,Z1538,(R u121 Z3138 121),Z400⟩,⟨Z719,(R (R (R u36 (R Z1842 u35 35) 36) u44 44) u164 164),Z3932,Z719⟩,⟨Z967,(R u43 Z2399 43),Z4030,Z967⟩,⟨Z1221,Z2753,Z1221,Z1221⟩⟩,⟨⟨(R u42 Z478 42),Z1563,(R Z3259 u128 128),(R u42 Z478 42)⟩,⟨Z783,(R u37 Z1913 37),Z3953,Z783⟩,⟨(R Z1040 u92 92),(R (R u112 Z2486 112) u128 128),Z4051,(R Z1040 u92 92)⟩,⟨Z1282,Z2815,Z1282,Z1282⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
