import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2675390 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277139) (lf 57349) (lf 57349)) (lf 100617059360903) (lf 1630403) (lf 61029808365639)) (node (node (lf 13490266249) (lf 12885426211) (lf 13490266249) (lf 13490266249)) (lf 3288719399) (lf 7315497029) (lf 139104127590605)) (node (node (lf 10256777031044682629126) (lf 15772074038) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12282388627) (lf 50583239802948) (lf 16712114357)) (node (node (lf 4362346513) (lf 138553498501216) (lf 4362346513) (lf 4362346513)) (lf 68723570810925) (lf 6241820749) (lf 3187075))) (node (node (node (lf 873787397950718084) (lf 3309935) (lf 873787397950718084) (lf 873787397950718084)) (lf 26391030824968) (lf 7822338331541218279556) (lf 9076870068535266164902)) (node (node (lf 927828394321764486) (lf 15436374118) (lf 927828394321764486) (lf 927828394321764486)) (lf 8781505959783715618958) (lf 6375989319) (lf 1080995317913600174)) (node (node (lf 7896026205551422750854) (lf 1638467) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1499191) (lf 51682885550102) (lf 2056315)) (node (node (lf 319523) (lf 136355548954736) (lf 319523) (lf 319523)) (lf 35738356211743) (lf 6510338135) (lf 3326231))) (node (node (node (lf 13221666949) (lf 123154966773776) (lf 13221666949) (lf 13221666949)) (lf 876591) (lf 8486466157489704943750) (lf 128108474212521)) (node (node (lf 3422740499) (lf 116559507521576) (lf 3422740499) (lf 3422740499)) (lf 91880723694654925561987088) (lf 62128917192781) (lf 9445818464107210014928)) (node (node (lf 119859250970779) (lf 14362935382) (lf 119859250970779) (lf 119859250970779)) (lf 1107986125593821334) (lf 1745097) (lf 563017030879117372)) (node (lf 55528894275589) (lf 105015642808479) (lf 53332622934096) (lf 3195179))) (node (node (node (lf 13355901063) (lf 116558836432926) (lf 13355901063) (lf 13355901063)) (lf 7315267629) (lf 12175328519692063703106) (lf 1941613)) (node (node (lf 14295408787) (lf 125356405981236) (lf 14295408787) (lf 14295408787)) (lf 132504104607889) (lf 8265082710607389065360) (lf 2007251)) (node (node (lf 52229017165847) (lf 136353669906516) (lf 52229017165847) (lf 52229017165847)) (lf 16845856923) (lf 14967070875) (lf 7382745150)) (node (lf 1368103) (lf 141300197744817) (lf 59930162520133) (lf 3342661)))) (node (node (node (node (lf 286727) (lf 3195235) (lf 286727) (lf 286727)) (lf 6715398561535624495238) (lf 55531042086981) (lf 60480052543558)) (node (node (lf 95117487743109) (lf 1597603) (lf 95117487743109) (lf 95117487743109)) (lf 7449468967) (lf 14832771277) (lf 1957999)) (node (node (lf 10671546503) (lf 13087801408) (lf 10671546503) (lf 10671546503)) (lf 32988906012692) (lf 14295916693) (lf 16443547861)) (node (node (lf 10625756967207516225552) (lf 131956697071716) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 139101174472891) (lf 139103053766869) (lf 3260675))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (lf 97318121808009) (lf 56630151012359) (lf 128108608659657)) (node (node (lf 2951695233922430500872) (lf 1925283) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 62125695688745) (lf 14966989007) (lf 62129856946225)) (node (node (lf 1237129) (lf 14362001475) (lf 1237129) (lf 1237129)) (lf 34638307581975) (lf 14430036119) (lf 1007707)) (node (lf 1368227) (lf 4228341815) (lf 6376087639) (lf 3178789))) (node (node (node (lf 2617319431) (lf 15771762704) (lf 2617319431) (lf 2617319431)) (lf 1417379) (lf 15638012103) (lf 9150666052579048063176)) (node (node (lf 14161191059) (lf 11275165736) (lf 14161191059) (lf 14161191059)) (lf 132503030849705) (lf 12396716465226540220432) (lf 9445818464106941382832)) (node (node (lf 6241624091) (lf 1638507) (lf 6241624091) (lf 6241624091)) (lf 4228358203) (lf 2040009) (lf 9445872513900345131228)) (node (lf 99517413531813) (lf 1581121) (lf 15101321437) (lf 3178801))) (node (node (node (lf 1188959098322862084) (lf 126454441230366) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 3984766962290204639244) (lf 1925325) (lf 68727060930605)) (node (node (lf 14295670933) (lf 131953475846196) (lf 14295670933) (lf 14295670933)) (lf 8855301943827497320592) (lf 5704933395) (lf 2023635)) (node (node (lf 7010483411371519295630) (lf 126458199326806) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 4362575931) (lf 68725987057755) (lf 141304224686305)) (node (lf 56628540153895) (lf 141300197630113) (lf 59380406698020) (lf 3293511)))) (node (node (node (node (lf 1204357) (lf 3178861) (lf 1204357) (lf 1204357)) (lf 1384489) (lf 11953940561512599404548) (lf 131407277777123)) (node (node (lf 87420906365063) (lf 14228414548) (lf 87420906365063) (lf 87420906365063)) (lf 11879702671) (lf 15906480325) (lf 7584210991)) (node (node (lf 14429642887) (lf 123158187999296) (lf 14429642887) (lf 14429642887)) (lf 99517816152213) (lf 9003002017000365523092) (lf 16712130743)) (node (node (lf 106113677910161) (lf 131956831289446) (lf 106113677910161) (lf 106113677910161)) (lf 139101174472877) (lf 1008927827197329612) (lf 3350935))) (node (node (node (lf 9463472261) (lf 92368640737296) (lf 9463472261) (lf 9463472261)) (lf 1044931881915957412) (lf 127007486189767) (lf 132506789404841)) (node (node (lf 7674566190327676371080) (lf 16912449571) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 26941055115281) (lf 16040714439) (lf 62129789829168)) (node (node (lf 87970997764232) (lf 15302418532) (lf 87970997764232) (lf 87970997764232)) (lf 34088551759894) (lf 1761493) (lf 16846119099)) (node (lf 29140078370853) (lf 4228243487) (lf 123710025097375) (lf 3326245))) (node (node (node (lf 4765048839) (lf 10603487262) (lf 4765048839) (lf 4765048839)) (lf 1532079) (lf 15638077641) (lf 893035)) (node (node (lf 3556941843) (lf 138549740404776) (lf 3556941843) (lf 3556941843)) (lf 106114751766697) (lf 123709085573265) (lf 1007667)) (node (node (lf 6241624085) (lf 16913072252) (lf 6241624085) (lf 6241624085)) (lf 8254873627) (lf 6241869907) (lf 9335178535360133824700)) (node (lf 125905424130181) (lf 35738289143840) (lf 17248821409) (lf 3326259))) (node (node (node (lf 13490004103) (lf 136350046027806) (lf 13490004103) (lf 13490004103)) (lf 15906250925) (lf 1794243) (lf 110016382146554406048989228)) (node (node (lf 30238650327059) (lf 13087719478) (lf 30238650327059) (lf 30238650327059)) (lf 3557187603) (lf 14698586323) (lf 2056371)) (node (node (lf 8191210140627843072142) (lf 136353804124246) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 8389107771) (lf 8389369947) (lf 141303956250817)) (node (lf 88859811084653856798556166) (lf 9445602264933595480224) (lf 128108474179749) (lf 3244363)))) (node (node (node (node (lf 1335431) (lf 3342701) (lf 1335431) (lf 1335431)) (lf 26391030841380) (lf 125907571875973) (lf 9076870068535266394310)) (node (node (lf 113811198713999) (lf 15033720928) (lf 113811198713999) (lf 113811198713999)) (lf 16040452263) (lf 15906480269) (lf 132507192058063)) (node (node (lf 100615985488007) (lf 15772155968) (lf 100615985488007) (lf 100615985488007)) (lf 1098981675319574676) (lf 52232641372183) (lf 1117028512710705334)) (node (node (lf 15101075617) (lf 16108052592) (lf 15101075617) (lf 15101075617)) (lf 1564735) (lf 1826911) (lf 3211535))) (node (node (node (lf 10000375941) (lf 13087408144) (lf 10000375941) (lf 10000375941)) (lf 1044931881915941000) (lf 127008023044231) (lf 132506789388489)) (node (node (lf 7674638256168252833928) (lf 105564391079976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416572945) (lf 16040714383) (lf 141303419363505)) (node (node (lf 102815008776339) (lf 16107724912) (lf 102815008776339) (lf 102815008776339)) (lf 105015642742935) (lf 2040023) (lf 68727664902236)) (node (lf 55528088969221) (lf 106115691372719) (lf 53332690051153) (lf 3260711))) (node (node (node (lf 10134610055) (lf 100066161770526) (lf 10134610055) (lf 10134610055)) (lf 1053944579064430754) (lf 647245) (lf 1941739)) (node (node (lf 5704425477) (lf 13423247412) (lf 5704425477) (lf 5704425477)) (lf 132503030833297) (lf 132506252353737) (lf 67076786634802)) (node (node (lf 414364153214566412) (lf 126458065109076) (lf 414364153214566412) (lf 414364153214566412)) (lf 16845873339) (lf 4501428942933745877018) (lf 7449862207)) (node (lf 125906229436549) (lf 106115691421873) (lf 106993846205060452603936802) (lf 3350935))) (node (node (node (lf 13490004101) (lf 12080021539) (lf 13490004101) (lf 13490004101)) (lf 12684992653) (lf 5436448837) (lf 132507057823949)) (node (node (lf 47830836371463) (lf 123157516910646) (lf 47830836371463) (lf 47830836371463)) (lf 12282405043) (lf 14698569875) (lf 9224480056518695862450)) (node (node (lf 6509830175) (lf 15033262176) (lf 6509830175) (lf 6509830175)) (lf 4362575917) (lf 68725987057741) (lf 1157563659344150720)) (node (lf 127005338443943) (lf 581699) (lf 9003056068993060733092) (lf 3178833))))) (node (node (node (node (node (lf 155653) (lf 3293523) (lf 155653) (lf 155653)) (lf 127005875364007) (lf 1728707) (lf 61029808365607)) (node (node (lf 7379454313395251101828) (lf 12886237248) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4228259887) (lf 5167947789) (lf 139104127590573)) (node (node (lf 10671546515) (lf 131953610063926) (lf 10671546515) (lf 10671546515)) (lf 1482805) (lf 50583239802900) (lf 16980549861)) (node (node (lf 6509830161) (lf 126459138850916) (lf 6509830161) (lf 6509830161)) (lf 8389107765) (lf 8389369941) (lf 3195139))) (node (node (node (lf 1089541) (lf 3342703) (lf 1089541) (lf 1089541)) (lf 97318121824421) (lf 8412634141899923931268) (lf 9076870067985174806694)) (node (node (lf 927837190414786694) (lf 876579) (lf 927837190414786694) (lf 927837190414786694)) (lf 1450033) (lf 7449731143) (lf 1076488969238724782)) (node (node (lf 10805764245) (lf 1638595) (lf 10805764245) (lf 10805764245)) (lf 34638307680295) (lf 14967038163) (lf 1024123)) (node (node (lf 417827) (lf 138554572243056) (lf 417827) (lf 417827)) (lf 4362592311) (lf 53332690001951) (lf 3277083))) (node (node (node (lf 13221798021) (lf 125353990062096) (lf 13221798021) (lf 13221798021)) (lf 876603) (lf 114912455614661) (lf 136905372803241)) (node (node (lf 3025491222364862709779) (lf 117659019165736) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 91882494649641645491191824) (lf 53331750395921) (lf 9445818464107210014896)) (node (node (lf 119859250946194) (lf 15034024032) (lf 119859250946194) (lf 119859250946194)) (lf 1107989974220062870) (lf 2040021) (lf 68726725247036)) (node (lf 88253503491431971867082756) (lf 864796144299327662) (lf 53332622934048) (lf 3244331))) (node (node (node (lf 13356032135) (lf 117658348077086) (lf 13356032135) (lf 13356032135)) (lf 4094009381) (lf 1695949) (lf 68727060930661)) (node (node (lf 117110136283283) (lf 126455917625396) (lf 117110136283283) (lf 117110136283283)) (lf 7084346957107568115856) (lf 1728595) (lf 2007219)) (node (node (lf 34636696870935) (lf 138552693194836) (lf 34636696870935) (lf 34636696870935)) (lf 9224227824150620029082) (lf 16846119067) (lf 141304224751857)) (node (lf 30239724216359) (lf 106115557105825) (lf 59930162520101) (lf 3162439)))) (node (node (node (node (lf 286739) (lf 3228003) (lf 286739) (lf 286739)) (lf 8486322024707362447522) (lf 46734412128261) (lf 60480052543526)) (node (node (lf 112711552868493) (lf 1638435) (lf 112711552868493) (lf 112711552868493)) (lf 7449600047) (lf 15906513101) (lf 7584211047)) (node (node (lf 12282224791) (lf 13423345728) (lf 12282224791) (lf 12282224791)) (lf 29140413874196) (lf 14832804037) (lf 16443547829)) (node (node (lf 10805829777) (lf 136354743648356) (lf 10805829777) (lf 10805829777)) (lf 139100906021045) (lf 139103322218709) (lf 3293443))) (node (node (node (lf 2483200005) (lf 86871082516496) (lf 2483200005) (lf 2483200005)) (lf 128104984289445) (lf 56630687883271) (lf 128108608659625)) (node (node (lf 2951695242168969052172) (lf 16107044899) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 35737416622097) (lf 16040730831) (lf 62129856716849)) (node (node (lf 1319061) (lf 14362894422) (lf 1319061) (lf 1319061)) (lf 34088551858214) (lf 122609976533143) (lf 1007675)) (node (lf 1466531) (lf 4228341791) (lf 6376054863) (lf 3195173))) (node (node (node (lf 4764803079) (lf 131951059927056) (lf 4764803079) (lf 4764803079)) (lf 1532077) (lf 13490512009) (lf 9150666052579047833768)) (node (node (lf 14161207443) (lf 15771959336) (lf 14161207443) (lf 14161207443)) (lf 106114751783057) (lf 132505178595529) (lf 9445818463007429755056)) (node (node (lf 4093911061) (lf 1925320) (lf 4093911061) (lf 4093911061)) (lf 4094124083) (lf 1117015867253227720) (lf 9445872513900345131196)) (node (lf 125905692598437) (lf 35738356260913) (lf 15101321425) (lf 3227955))) (node (node (node (lf 9731907719) (lf 10604077086) (lf 9731907719) (lf 9731907719)) (lf 11879686309) (lf 1695939) (lf 62129722466349)) (node (node (lf 117110136283269) (lf 136351522422836) (lf 117110136283269) (lf 117110136283269)) (lf 1466419) (lf 6107619411) (lf 2023603)) (node (node (lf 8191075032088930599054) (lf 14362173526) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 68723839311931) (lf 6510321755) (lf 141304224686273)) (node (lf 56627600613383) (lf 869299194305052832) (lf 55531914428452) (lf 3342663)))) (node (node (node (node (lf 1335429) (lf 3195245) (lf 1335429) (lf 1335429)) (lf 26940786663461) (lf 125907840344261) (lf 128108608413863)) (node (node (lf 96216999387271) (lf 14362001443) (lf 96216999387271) (lf 96216999387271)) (lf 16040468655) (lf 13758931085) (lf 7449927759)) (node (node (lf 14429905047) (lf 125357211287616) (lf 14429905047) (lf 14429905047)) (lf 103915996881045) (lf 1761367) (lf 16577781975)) (node (node (lf 123708011454623) (lf 136354877866086) (lf 123708011454623) (lf 123708011454623)) (lf 139100905971885) (lf 1135030266232520916) (lf 3178761))) (node (node (node (lf 10000343173) (lf 98965710602256) (lf 10000343173) (lf 10000343173)) (lf 8560081976655523119240) (lf 127008023060679) (lf 136904835915945)) (node (node (lf 7674638247921714299016) (lf 16912769148) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62125695672361) (lf 13893165199) (lf 62129789599792)) (node (node (lf 1269787) (lf 1925187) (lf 1269787) (lf 1269787)) (lf 279253416822489110) (lf 16711950551) (lf 1135045110511911098)) (node (lf 55528357437477) (lf 96111964126363120197550110) (lf 1008928926708973774) (lf 3162407))) (node (node (node (lf 10134560903) (lf 10940039198) (lf 10134560903) (lf 10134560903)) (lf 1925295) (lf 14027399305) (lf 909419)) (node (node (lf 5704425491) (lf 100067638165556) (lf 5704425491) (lf 5704425491)) (lf 132503030833321) (lf 132505178595473) (lf 811091)) (node (node (lf 270233571573268492) (lf 117661971955796) (lf 270233571573268492) (lf 270233571573268492)) (lf 4501284810151336230938) (lf 8255152219) (lf 9445872510601273245884)) (node (lf 99517413499013) (lf 292768064666468384) (lf 9445746397716005126304) (lf 3277119))) (node (node (node (lf 110512261111943) (lf 138549069316126) (lf 110512261111943) (lf 110512261111943)) (lf 12684992677) (lf 1925339) (lf 110016824881924623630434348)) (node (node (lf 47830836371475) (lf 13423263798) (lf 47830836371475) (lf 47830836371475)) (lf 3959873587) (lf 14295916691) (lf 1859795)) (node (node (lf 8191210140077751713934) (lf 138552827412566) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 35738221977645) (lf 53332555767885) (lf 141303956119745)) (node (lf 88859811120685952352403462) (lf 1153027620231053472) (lf 9003074085041039229124) (lf 3260747)))) (node (node (node (node (lf 1597575) (lf 3211631) (lf 1597575) (lf 1597575)) (lf 216195324652584968) (lf 125908377247941) (lf 9076870068535266394278)) (node (node (lf 96217938911367) (lf 15301640227) (lf 96217938911367) (lf 96217938911367)) (lf 12819226767) (lf 5436465223) (lf 132507192058031)) (node (node (lf 118208171532423) (lf 131954281152576) (lf 118208171532423) (lf 118208171532423)) (lf 1098977826827436180) (lf 51682885648454) (lf 2039929)) (node (node (lf 123708011454609) (lf 16644923512) (lf 123708011454609) (lf 123708011454609)) (lf 35738356244535) (lf 53332690034775) (lf 3211543))) (node (node (node (lf 11074117765) (lf 13422952464) (lf 11074117765) (lf 11074117765)) (lf 385069) (lf 8486466157489772093634) (lf 132506789388457)) (node (node (lf 1204243) (lf 11274838056) (lf 1204243) (lf 1204243)) (lf 62126769446953) (lf 1712209) (lf 132507057856689)) (node (node (lf 120407194820755) (lf 16644595832) (lf 120407194820755) (lf 120407194820755)) (lf 855784546461073558) (lf 15101239497) (lf 68727664902204)) (node (lf 29140078338053) (lf 106115691372703) (lf 53332690051105) (lf 3309863))) (node (node (node (lf 11208351879) (lf 105563719991326) (lf 11208351879) (lf 11208351879)) (lf 1417261) (lf 745551) (lf 1958123)) (node (node (lf 5704687637) (lf 116560312827956) (lf 5704687637) (lf 5704687637)) (lf 106114751733905) (lf 132505178546321) (lf 2023669)) (node (node (lf 1302559) (lf 14227955796) (lf 1302559) (lf 1302559)) (lf 12819325083) (lf 14967087323) (lf 8188182622)) (node (lf 6641602578041397330052) (lf 106115691421857) (lf 15504023779) (lf 3178821))) (node (node (node (lf 11342585993) (lf 12080930868) (lf 11342585993) (lf 11342585993)) (lf 15906349229) (lf 6241787981) (lf 132507057823917)) (node (node (lf 47832447049751) (lf 125356540198966) (lf 47832447049751) (lf 47832447049751)) (lf 12550840499) (lf 8043744303020015894674) (lf 16980582645)) (node (node (lf 35736342749201) (lf 15772418144) (lf 35736342749201) (lf 35736342749201)) (lf 68723839311917) (lf 6510321741) (lf 1157563658807279808)) (node (lf 100616656707719) (lf 680003) (lf 9003074083391570215076) (lf 3211601))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 286725) (lf 286725)) (lf 127005338427527) (lf 1859779) (lf 56631493189671)) (node (node (lf 1155085) (lf 548899) (lf 1155085) (lf 1155085)) (lf 7449485359) (lf 7315628109) (lf 8855504637150434525356)) (node (node (lf 12282159251) (lf 136351656640566) (lf 12282159251) (lf 12282159251)) (lf 33538661720085) (lf 46734747664404) (lf 16980549845)) (node (node (lf 6510092321) (lf 15301697636) (lf 6510092321) (lf 6510092321)) (lf 8389107757) (lf 8389369933) (lf 3227907))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (lf 97318121824393) (lf 1630279) (lf 132506789404901)) (node (node (lf 927837191354310790) (lf 1925155) (lf 927837191354310790) (lf 927837191354310790)) (lf 35737416622121) (lf 7449862223) (lf 1974385)) (node (node (lf 1237141) (lf 14227767363) (lf 1237141) (lf 1237141)) (lf 34638307680279) (lf 14967038151) (lf 8389615707)) (node (node (lf 811043) (lf 138555109113976) (lf 811043) (lf 811043)) (lf 4362592303) (lf 6510338127) (lf 3326235))) (node (node (node (lf 1105927) (lf 126453501706256) (lf 1105927) (lf 1105927)) (lf 10994736881380318609442) (lf 13490512069) (lf 132506789159081)) (node (node (lf 10134659219) (lf 123156577386536) (lf 10134659219) (lf 10134659219)) (lf 106114751783081) (lf 62128917192721) (lf 8892402629997261095088)) (node (node (lf 4093911067) (lf 15302459492) (lf 4093911067) (lf 4093911067)) (lf 9076653868811560468630) (lf 1843401) (lf 139105067180221)) (node (lf 88255274378863047984037892) (lf 864796144299262110) (lf 53332622835744) (lf 3309867))) (node (node (node (lf 7305658333200028598407) (lf 123155906297886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315234853) (lf 1679555) (lf 62129722662957)) (node (node (lf 12147925125) (lf 12080472116) (lf 12147925125) (lf 12147925125)) (lf 8855301943827497320616) (lf 5839167571) (lf 2056439)) (node (node (lf 88521357582479) (lf 123159664394326) (lf 88521357582479) (lf 88521357582479)) (lf 1548349) (lf 1810525) (lf 141304224751841)) (node (lf 56628003282983) (lf 141300197728433) (lf 59930162274341) (lf 3211591)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309923) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486285992611741450374) (lf 55531042021381) (lf 56631426072614)) (node (node (lf 112161729912964) (lf 1638563) (lf 112161729912964) (lf 112161729912964)) (lf 11879702695) (lf 14027432077) (lf 62129856897071)) (node (node (lf 14429708439) (lf 116561118134336) (lf 14429708439) (lf 14429708439)) (lf 32988905898004) (lf 14832803989) (lf 16443416757)) (node (node (lf 12953329823) (lf 138553766936676) (lf 12953329823) (lf 12953329823)) (lf 106115557138605) (lf 139103322218701) (lf 3318163))) (node (node (node (lf 4630683653) (lf 9663963152) (lf 4630683653) (lf 4630683653)) (lf 128104447385737) (lf 12027664488512300269574) (lf 136905372803303)) (node (node (lf 97316511015049) (lf 16107462768) (lf 97316511015049) (lf 97316511015049)) (lf 62126769446959) (lf 14027448463) (lf 62129722499121)) (node (node (lf 1220745) (lf 15033172035) (lf 1220745) (lf 1220745)) (lf 34088551858198) (lf 9076798001593970114710) (lf 16980599003)) (node (lf 1859747) (lf 4228309039) (lf 52232641437727) (lf 3227941))) (node (node (node (lf 2617434119) (lf 136349106503696) (lf 2617434119) (lf 2617434119)) (lf 1925293) (lf 14027399365) (lf 9150666052578913616040)) (node (node (lf 7748434236364146507923) (lf 131952670539816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607919) (lf 114912858284177) (lf 1007715)) (node (node (lf 6241394709) (lf 16107765872) (lf 6241394709) (lf 6241394709)) (lf 4094124059) (lf 1794139) (lf 9445872513900345000124)) (node (lf 99517145063557) (lf 35738356162593) (lf 17248821471) (lf 3277107))) (node (node (node (lf 110510650499207) (lf 15771877406) (lf 110510650499207) (lf 110510650499207)) (lf 12685025453) (lf 1794255) (lf 68726792429645)) (node (node (lf 954862087049461892) (lf 138550545711156) (lf 954862087049461892) (lf 954862087049461892)) (lf 3691421747) (lf 5839151123) (lf 2056419)) (node (node (lf 8191210140627843104918) (lf 15772336214) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094124085) (lf 68725718605909) (lf 141304224555201)) (node (lf 56628540203047) (lf 1153027620231151792) (lf 59380406452260) (lf 3162443)))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 1597573) (lf 1597573)) (lf 22542605918217) (lf 125908377215173) (lf 131407143297191)) (node (node (lf 96217938927759) (lf 14362632278) (lf 96217938927759) (lf 96217938927759)) (lf 12819226791) (lf 15906611405) (lf 7449927727)) (node (node (lf 100615985488019) (lf 126456722931776) (lf 100615985488019) (lf 100615985488019)) (lf 846776247694688404) (lf 52232641470487) (lf 16577781943)) (node (node (lf 12953329809) (lf 138553901154406) (lf 12953329809) (lf 12953329809)) (lf 864795044787683500) (lf 1135030266232520908) (lf 3211529))) (node (node (node (lf 11074084997) (lf 100065222246416) (lf 11074084997) (lf 11074084997)) (lf 1044928033423917192) (lf 127007083520135) (lf 128108608430249)) (node (node (lf 7674638256168252850316) (lf 98967321215016) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416605713) (lf 16040845519) (lf 62129655382064)) (node (node (lf 3959676955) (lf 1925315) (lf 3959676955) (lf 3959676955)) (lf 105015642841255) (lf 1843415) (lf 2072701)) (node (lf 29139809902597) (lf 106115691405495) (lf 1008928926708908190) (lf 3211559))) (node (node (node (lf 11208302727) (lf 92369580261406) (lf 11208302727) (lf 11208302727)) (lf 1532067) (lf 15638012041) (lf 876643)) (node (node (lf 46732801122323) (lf 105565196386356) (lf 46732801122323) (lf 46732801122323)) (lf 106114751766673) (lf 132505178579145) (lf 811059)) (node (node (lf 414348759649124364) (lf 123159530176596) (lf 414348759649124364) (lf 414348759649124364)) (lf 12819341499) (lf 6376087635) (lf 8255299679)) (node (lf 125906229502117) (lf 35738289045536) (lf 1859683) (lf 3309887))) (node (node (node (lf 9731907717) (lf 11274616867) (lf 9731907717) (lf 9731907717)) (lf 11611185293) (lf 1053962173398220994) (lf 110016824868412175078228012)) (node (node (lf 47832446984211) (lf 116560447045686) (lf 47832446984211) (lf 47832446984211)) (lf 3691405331) (lf 14698602707) (lf 1859763)) (node (node (lf 1318945) (lf 125359358771296) (lf 1318945) (lf 1318945)) (lf 4362575925) (lf 68725987057749) (lf 141303419248833)) (node (lf 100617059377319) (lf 1153027620096835744) (lf 9003074085041039229092) (lf 3293515)))) (node (node (node (node (lf 1335443) (lf 3244399) (lf 1335443) (lf 1335443)) (lf 22542538801160) (lf 125907840311429) (lf 8781695141208057757862)) (node (node (lf 113810124955783) (lf 15302156388) (lf 113810124955783) (lf 113810124955783)) (lf 16040583343) (lf 6376005711) (lf 132507191861423)) (node (node (lf 118209782210711) (lf 136352327729216) (lf 118209782210711) (lf 118209782210711)) (lf 9002857884217955877012) (lf 51682885648406) (lf 17249018089)) (node (node (lf 1335331) (lf 16912449643) (lf 1335331) (lf 1335331)) (lf 4362592315) (lf 6510338139) (lf 3277079))) (node (node (node (lf 13221601413) (lf 116557896908816) (lf 13221601413) (lf 13221601413)) (lf 368675) (lf 7896134315035445444742) (lf 136904835899593)) (node (node (lf 1543675923) (lf 13087604776) (lf 1543675923) (lf 1543675923)) (lf 62125695639569) (lf 62128917192783) (lf 141303419314353)) (node (node (lf 120409073901723) (lf 16913031292) (lf 120409073901723) (lf 120409073901723)) (lf 1107989974220161190) (lf 1843413) (lf 68727664771132)) (node (lf 55528894341157) (lf 106115691307167) (lf 53332689952801) (lf 3326247))) (node (node (node (lf 13355835527) (lf 13087522846) (lf 13355835527) (lf 13355835527)) (lf 3288703013) (lf 876623) (lf 1925347)) (node (node (lf 46732801122309) (lf 117659824472116) (lf 46732801122309) (lf 46732801122309)) (lf 132504104607913) (lf 132506252353681) (lf 2056437)) (node (node (lf 34636831121435) (lf 15772319828) (lf 34636831121435) (lf 34636831121435)) (lf 16845889723) (lf 16846135515) (lf 8188182590)) (node (lf 8412490009117514285188) (lf 141300197744829) (lf 8634112179769926238370) (lf 3227973))) (node (node (node (lf 13490069641) (lf 12214255651) (lf 13490069641) (lf 13490069641)) (lf 15906218125) (lf 7315529805) (lf 139104396091565)) (node (node (lf 47832446984199) (lf 126456051843126) (lf 47832446984199) (lf 47832446984199)) (lf 12148170899) (lf 1744981) (lf 16712114405)) (node (node (lf 53328528793617) (lf 131956428636256) (lf 53328528793617) (lf 53328528793617)) (lf 8389140541) (lf 8389402717) (lf 1157561459784024256)) (node (lf 127005875314855) (lf 811075) (lf 9003074085041038983332) (lf 3293521))))) (node (node (node (node (node (lf 155655) (lf 3162467) (lf 155655) (lf 155655)) (lf 127005875298439) (lf 1613893) (lf 61029808136231)) (node (node (lf 3020005381) (lf 1597475) (lf 3020005381) (lf 3020005381)) (lf 4228243495) (lf 14027432133) (lf 9298240007368015970476)) (node (node (lf 14429642899) (lf 138550679928886) (lf 14429642899) (lf 14429642899)) (lf 32988906012708) (lf 50583239688212) (lf 16980549813)) (node (node (lf 53330676293649) (lf 15772450916) (lf 53330676293649) (lf 53330676293649)) (lf 106115557187765) (lf 139103322218715) (lf 3252619))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (lf 128104984289447) (lf 56630687948871) (lf 136904835916005)) (node (node (lf 1187857) (lf 1335403) (lf 1187857) (lf 1187857)) (lf 26941189333009) (lf 14027448519) (lf 62129856946257)) (node (node (lf 1319063) (lf 14228676692) (lf 1319063) (lf 1319063)) (lf 30239992635415) (lf 16577716439) (lf 8389615675)) (node (lf 1351843) (lf 4362592287) (lf 6510338079) (lf 3211553))) (node (node (node (lf 1543577607) (lf 9664552976) (lf 1543577607) (lf 1543577607)) (lf 1433773) (lf 14027399367) (lf 136904835670185)) (node (node (lf 10403094675) (lf 126455112319016) (lf 10403094675) (lf 10403094675)) (lf 97318524493969) (lf 12396644407632502292496) (lf 9445818464107209818288)) (node (node (lf 6241345557) (lf 15436677222) (lf 6241345557) (lf 6241345557)) (lf 1531963) (lf 2040033) (lf 141304224522429)) (node (lf 88255274414894044026257412) (lf 860289795624386718) (lf 53332488618016) (lf 3326251))) (node (node (node (lf 1122313) (lf 125354929586206) (lf 1122313) (lf 1122313)) (lf 7315365933) (lf 1794253) (lf 68727060930637)) (node (node (lf 14295408773) (lf 15772057652) (lf 14295408773) (lf 14295408773)) (lf 8855234388183685070992) (lf 6107603027) (lf 2023651)) (node (node (lf 105014031999119) (lf 125358687682646) (lf 105014031999119) (lf 105014031999119)) (lf 35738222026805) (lf 53332555817045) (lf 141304224751809)) (node (lf 30239321546759) (lf 141300197728417) (lf 59380406698052) (lf 3227975)))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 1106053) (lf 1106053)) (lf 8486322024707295297670) (lf 11953868503918561476612) (lf 60480052314150)) (node (node (lf 9961593105864873598982) (lf 14227767331) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12819243183) (lf 14832738501) (lf 7584211023)) (node (node (lf 12282159239) (lf 117660629778496) (lf 12282159239) (lf 12282159239)) (lf 103915996995749) (lf 121510330671253) (lf 16712130791)) (node (node (lf 15100813471) (lf 15772467302) (lf 15100813471) (lf 15100813471)) (lf 139101174472885) (lf 139103053717709) (lf 3326211))) (node (node (node (lf 4630814725) (lf 10939924496) (lf 4630814725) (lf 4630814725)) (lf 792726454291169416) (lf 12027736546106338197510) (lf 132506789404873)) (node (node (lf 6493974569610265067656) (lf 16644333688) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416605737) (lf 14966972615) (lf 62129789829200)) (node (node (lf 1319049) (lf 15033983072) (lf 1319049) (lf 1319049)) (lf 30239925518358) (lf 16711868629) (lf 16980598971)) (node (lf 1351717) (lf 4228309023) (lf 6376054815) (lf 3309861))) (node (node (node (lf 4764917767) (lf 138548129792016) (lf 4764917767) (lf 4764917767)) (lf 1433763) (lf 15638012101) (lf 1925227)) (node (node (lf 1220629) (lf 136350717116456) (lf 1220629) (lf 1220629)) (lf 132503030849681) (lf 132506252353743) (lf 1007699)) (node (node (lf 6241624097) (lf 16644636792) (lf 6241624097) (lf 6241624097)) (lf 4228341811) (lf 6376104027) (lf 9445872513899808129212)) (node (lf 125906229469349) (lf 35738289143856) (lf 17248821457) (lf 3309875))) (node (node (node (lf 11342520455) (lf 131951999451166) (lf 11342520455) (lf 11342520455)) (lf 11879686285) (lf 1925327) (lf 68726792429613)) (node (node (lf 1237015) (lf 105565330604086) (lf 1237015) (lf 1237015)) (lf 3959857203) (lf 102157552558725185994768402) (lf 2056403)) (node (node (lf 8191210140627843104910) (lf 131955757547606) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 68723570860085) (lf 6241869909) (lf 141303956250849)) (node (lf 88858040197222780681601030) (lf 1153027620231151776) (lf 130307497681061) (lf 3195211)))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 1204359) (lf 1204359)) (lf 26940786663433) (lf 117111478853765) (lf 135805189808295)) (node (node (lf 113810124972175) (lf 15033172003) (lf 113810124972175) (lf 113810124972175)) (lf 11745419407) (lf 14832738445) (lf 110620845065368920025317422)) (node (node (lf 118209782145171) (lf 12885778496) (lf 118209782145171) (lf 118209782145171)) (lf 1098981675319574692) (lf 47834326425623) (lf 16577650871)) (node (node (lf 15100813457) (lf 16107044971) (lf 15100813457) (lf 15100813457)) (lf 1135012671898730668) (lf 1135030266232471756) (lf 3326217))) (node (node (node (lf 13221568645) (lf 105562780467216) (lf 13221568645) (lf 13221568645)) (lf 1044931881915957384) (lf 127008023109831) (lf 136905372803301)) (node (node (lf 7674638256168252850312) (lf 100066832859176) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446957) (lf 14966972559) (lf 141303419363565)) (node (node (lf 10404369013426501148690) (lf 16107044931) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 100617327796375) (lf 1761481) (lf 68727732019293)) (node (lf 55528894308389) (lf 106115691405471) (lf 1843297) (lf 3227943))) (node (node (node (lf 13355786375) (lf 98966650126366) (lf 13355786375) (lf 13355786375)) (lf 1925307) (lf 8560226109437932765320) (lf 1007723)) (node (node (lf 3556941829) (lf 13087703092) (lf 3556941829) (lf 3556941829)) (lf 132504104607917) (lf 114912724066449) (lf 679987)) (node (node (lf 414364153214615564) (lf 125358553464916) (lf 414364153214615564) (lf 414364153214615564)) (lf 12685107355) (lf 8255135771) (lf 8255168575)) (node (lf 125905692565637) (lf 35738154827808) (lf 6913040483) (lf 3326271))) (node (node (node (lf 11342520453) (lf 11275624488) (lf 11342520453) (lf 11342520453)) (lf 15906218149) (lf 1679437) (lf 139104396091621)) (node (node (lf 30238650327047) (lf 117659958689846) (lf 30238650327047) (lf 30238650327047)) (lf 92484965266054652776169490) (lf 14430134419) (lf 1728691)) (node (node (lf 4362346527) (lf 126458870415456) (lf 4362346527) (lf 4362346527)) (lf 68723839311925) (lf 6510321749) (lf 1157563659344281824)) (node (lf 96218610196615) (lf 565315) (lf 8707908163813707907236) (lf 3342667)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (lf 26391030841352) (lf 125908377182341) (lf 9076843046387410583718)) (node (node (lf 113811198828687) (lf 15435874339) (lf 113811198828687) (lf 113811198828687)) (lf 16040452239) (lf 7449747535) (lf 131407143362735)) (node (node (lf 118209782145159) (lf 138551351017536) (lf 118209782145159) (lf 118209782145159)) (lf 1098981675319459988) (lf 47834259308566) (lf 1153058410315284712)) (node (node (lf 303139) (lf 16913358972) (lf 303139) (lf 303139)) (lf 35738356211759) (lf 53332690001999) (lf 3293463))) (node (node (node (lf 11074183301) (lf 117657408552976) (lf 11074183301) (lf 11074183301)) (lf 483373) (lf 8486430125394151096454) (lf 136904835899561)) (node (node (lf 3422724115) (lf 13423149096) (lf 3422724115) (lf 3422724115)) (lf 62126769446929) (lf 53331750412305) (lf 141303419117745)) (node (node (lf 119857371898002) (lf 14228717652) (lf 119857371898002) (lf 119857371898002)) (lf 1107989974220161174) (lf 16711852233) (lf 563017030879117372)) (node (lf 55528357404677) (lf 105015911309471) (lf 53332555735073) (lf 3162411))) (node (node (node (lf 11208417415) (lf 13423067166) (lf 11208417415) (lf 11208417415)) (lf 4094042157) (lf 876635) (lf 2056427)) (node (node (lf 12147925139) (lf 123157382692916) (lf 12147925139) (lf 12147925139)) (lf 132503030800529) (lf 8855446076609906966728) (lf 2007267)) (node (node (lf 34636831121431) (lf 131955623329876) (lf 34636831121431) (lf 34636831121431)) (lf 12550824091) (lf 14832853147) (lf 8188051518)) (node (lf 8412526040113556504708) (lf 106115691323553) (lf 1876069) (lf 3293509))) (node (node (node (lf 110512261177481) (lf 12215148598) (lf 110512261177481) (lf 110512261177481)) (lf 1433647) (lf 6241755205) (lf 132507057627309)) (node (node (lf 10256632915856606773254) (lf 12214689846) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12550856883) (lf 51132995510293) (lf 16712114389)) (node (node (lf 53330676293663) (lf 136354475212896) (lf 53330676293663) (lf 53330676293663)) (lf 4094074925) (lf 68725718556749) (lf 3162371)) (node (lf 127004935774343) (lf 1614019) (lf 1892455) (lf 3342673))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x269e0bb83a107a1 0x26a6213859f0a35 0xcee19d86eb0685 0xc5618a86e3063d) (w 0x1d7a1a1c2f9067d 0x26b61d789ab8e46 0x14024d7c4e50a39 0x1d7a4d8c7390d9e)) (q (w 0x1b743a749b38d9e 0x169c4d6474f8ea6 0x17dc36f85fc8ea7 0xeb40f1832a8bef) (w 0x1ea43e181c5048a 0x1dfc3c287810f0e 0x1bd430d45fd801a 0x1a2c3ae49b58dd6))) (q (q (w 0x26e6368832c936f 0xcb24ddc6d70a39 0x26fe07d89bd85da 0x1cf24e0c4e50a05) (w 0x42401049c38e46 0x3ec28f49c58206 0x16bc28e49c789ca 0x50a4e4c4e501f6)) (q (w 0x1ee24e5c30105fe 0x19dc47047b9903e 0x255a4e6c8e911da 0x273e4af89630cee) (w 0x274638087071349 0x274e3b387651221 0x274c4c08773123d 0x2756372874893a7)))) (q (q (q (w 0x260448f819310e5 0xedc1de825893af 0x276e2a4893e93b3 0x15044b049dd8a86) (w 0x27864ee89df929e 0x278e2a485471285 0x25fc4f2c545129d 0x150446d49e793c6)) (q (w 0x139428d49e991b2 0x27b641487ee93d7 0x27be0cc818d10c9 0x250c4f8c54112a9) (w 0x151429e893e93e7 0x14dc4b249f593e6 0x25024fcc94313ef 0x27f629a89fb8a8a))) (q (q (w 0x150448649f993f2 0xd4409b49ff9216 0x1c8c3ad43518aae 0x2806367875a8aaf) (w 0x2442501c4e50a09 0x2192502c90b0a8a 0x1d72503c85f0a8a 0x261c12c4a098e46)) (q (w 0x282e0d381c9039e 0x2836479854111e9 0x1c8c507c3a30ebd 0x284e39783629423) (w 0xc6250ac79b01fd 0xb4412c4a178dd6 0x23642a488ea9433 0x2876176830a9437))))) (q (q (q (q (w 0xfd250fc3a307a9 0x1b443ad4a2185ba 0x24fc07488d89447 0x1c0437d88ec944b) (w 0x23ac0748960944f 0x28ae33b874e9453 0x257a3c6c78d0f3d 0x1fd23cfc8e901d2)) (q (w 0x91423087c5100a 0x28be0fd8340945b 0x28c607182fd0631 0xcfa519c2dd07d9) (w 0x16842e24a358732 0x28e61c7874c946f 0x1e443e34a3b8e0e 0x26cc28d47c7848a))) (q (q (w 0x28fe0fd833a947b 0x1b542f54a418776 0x291639782589487 0x1d82523c2c505a2) (w 0x1e443d04a498d16 0x292e13582588f43 0x24ee457893b0041 0x293629b854912e1)) (q (w 0x253c527c5391281 0x1c543104a51949a 0x7d419d4a5383fa 0x237c0cc88d494ab) (w 0x25540cc890c94af 0x25940cc890e94b3 0x297616e823894b7 0x297e0d381a90469)))) (q (q (q (w 0x1d7a530c6610e9d 0x19dc3604a638e52 0x1ba437b834094cb 0x29a6368875e94cf) (w 0x8da3e2c7c50489 0x1d22535c63503fe 0x1a243b04a6d8dc6 0xb440e4823894df)) (q (w 0x29ce4d9851c94e3 0x2176429885d0041 0x29d60868111020e 0x225449589c510c5) (w 0x27144304a7594ea 0xd024e2c9271122 0x6ac43f8a778e2e 0x9dc3614a798352))) (q (q (w 0x8da53dc6450472 0x250253ec64505ba 0xf4253fc4370862 0xbb41844a818746) (w 0x2a16391873a9507 0xfaa543c3a30655 0x2a1a544c295051a 0x15842d94a8b85da)) (q (w 0x5c40b484af0ac3 0x2a3e20a85f8951b 0xc1a548c7310df1 0x168428d4a938706) (w 0x2a5e36b8308952b 0x27b623089ed1035 0x6bc10c4a998d2e 0x2a763688a0e9537)))))) (q (q (q (q (q (w 0x2a862d08a9f950e 0x5fc551c3a707a9 0x2a9e4128784954b 0x1a1a554c00d0f86) (w 0x2aae2f985f904ee 0x1a1c13882770471 0xe2c1c98258955b 0x3455387f0955f)) (q (w 0xbc10e4aa788c2 0x2ace20f8aaa9563 0x1fc255ac2ed060d 0xbe418d4ab7904a) (w 0x2aee0c385c69573 0x17ca55ec5770b8d 0x1a042fa4abf8d02 0x2b0e1b283189583))) (q (q (w 0xf52562c2ed0655 0x6dc2f54ac7830a 0x5ac1ad83c29593 0x1e443c74acb82e2) (w 0x1e4617e80cc8f1f 0x2b3628086d30bcd 0xc641df827304b1 0x2b3e17c83430636)) (q (w 0x2b462d081850b85 0x2b4e1cc87210ebd 0x96256ac1b70431 0x1c8c39c4ad785fe) (w 0x2b6e39686f895b3 0x15dc56ec0db0a05 0x2b860db85ec95bf 0x1cea571c36507e1)))) (q (q (q (w 0x15f42e14ae58cd2 0x2ba626285c495cf 0x32575c7010e3d 0x17ca3c2c7870f0a) (w 0xa341f647878dfa 0x1b5c2814aed852a 0xe0c39e4aef8616 0x198c4a64af18e46)) (q (w 0x169c4314af3928a 0x13d45484af58b42 0x2be6240873895ef 0x6a41018ad7067d) (w 0x2bee067850695af 0x1be257ec2f9062d 0x7e412c4aff86ba 0x2c0e20689449603))) (q (q (w 0x2bf2554caa90489 0x1f0c1224b0583aa 0x140c36787388f87 0x1fc63f88460960f) (w 0x1cf2584c38704b1 0x2c362808b0b8d9e 0xc62587c03f0631 0x131441d4b1184e6)) (q (w 0x2c5634185f49627 0x3258bc5770b85 0x27023bfc7810efe 0x15dc28147818aee) (w 0x2a5258dc0cf1633 0x3bc2904b1d89ca 0x2c860c883ea963f 0x170a591c2ff06c5))))) (q (q (q (q (w 0x5442e14b258b42 0x2ca62d38860964f 0x17e2595c0c70285 0x15f44e14b2d883e) (w 0x2cc62ca8510965f 0x2cce18486d10e79 0x26aa59ac5a10a41 0x3bc0b84b378b4e)) (q (w 0x2cee2d088c29673 0x2cf627983010df1 0x2b1a39fc7230e7d 0x2d0615d8b3f8746) (w 0x1e025a1c57715a1 0x1d40584b4581b6 0x2d260778130968f 0x2325a5c3a707a5))) (q (q (w 0x2d3605b80b500ea 0xc225a7c0ef065d 0x2d4e1c18b5181b6 0x140a5aac3a11589) (w 0x5e42e14b57819e 0x2d6e2d3857d16b3 0x254a5aec6630e71 0x1be25afc5430a72)) (q (w 0x24fa1afc36106be 0x15242a18425163a 0x10042a4843d14fe 0x4c253fc53900c6) (w 0x28a5b0c0ef00ce 0x1b3c28d4b63852e 0x5bc081814296cb 0xe345844b6782e2)))) (q (q (q (w 0x2da613983969613 0x2b425b5c0fb10c1 0x9441cb4b6d8afa 0x15d44e14b6f848e) (w 0x2dce06584fa96e3 0x15f45bac1830b85 0x2de60a58b2496ef 0x17d25bdc6910eb5)) (q (w 0x1d7a5bec5f90922 0xcfa5bfc5af074e 0x160c39e4b818216 0x1b542f44b838706) (w 0x27025c3c30b170b 0x2e2e06d8b898b06 0x197449a8b730df1 0x14825b9c65f08e6))) (q (q (w 0xb2c5844b8d8b5e 0xc5a5c7c3f307de 0x9c43a586f104d6 0x2e4e2c185029723) (w 0x1d6a5cac095016d 0x92c1e24b978d16 0x176c30f4b99848e 0xe5a5cdc70f0c4e)) (q (w 0x2c3c57e4b9d86aa 0x1b3439c4b0f85f2 0xe3c4cf8b08973f 0x2e8e2eb860a9743) (w 0x92c17d81dd062d 0x1840318340974b 0x2ea60d78314974f 0x28b25d5c4b10d41))))))) (q (q (q (q (q (q (w 0x270a5d6c6930d2a 0x1b4c3064baf8b06 0x2ece2ed861a9763 0x299c19f82950419) (w 0x7a43074a678dee 0x2ede345860a976b 0x18224d6c5af1359 0x1a2c3584bb98d16)) (q (w 0x2ef636686089777 0xfbc1fa82d713b1 0x29e60898a78977f 0x6a4146810f0419) (w 0x1cea5e0c33d067e 0x10943114bc38cc6 0x26aa5e3c689178b 0x198c2f64bc98732))) (q (q (w 0x25cc2d788729797 0xc641aa8b68979b 0x1843114b698636 0x2f4614683f2979f) (w 0x2f4e1c68b0913b2 0xfbc1fa82d513b1 0xb2c04a82a097ab 0xe345848bd313b2)) (q (w 0x1bc418c4bd397aa 0x1594067874d17af 0x9625ecc5010a0a 0xfd41da83b905ae) (w 0x160c2804bdb87de 0x2f7e101833c97bb 0x9625d8cbb10a3d 0xd418a4be1876a)))) (q (q (q (w 0x17c1044be38066 0x1d2a19cc2950672 0x1d2c4cf4be58cee 0x257c345895897cf) (w 0x2fae2d789aa97d3 0x2e4a525c28f1495 0x15c30f4bed819e 0xc7c17d8a4a97df)) (q (w 0x2e5218fc3f50632 0x16bc4d74bf187ca 0x1b7c37a831697e7 0x1b7c37a831a97eb) (w 0x2fe624c808c97ef 0x1b1a3c7c78f0019 0x2fee16683f3053a 0x2c225fec2710bf5))) (q (q (w 0x2f4419e4bff859a 0x81c1a04c018772 0x2f344d789729807 0x3016077810b0226) (w 0xfd41f983b91611 0x302604880b6980f 0xc6a605c3550789 0xcf2606c70b03b2)) (q (w 0xa541a04c0f8532 0x964608c2f90686 0x2f7a609c6e50e5e 0x1c541a14bdf8e2a) (w 0xd0c6088c0a982b 0x2c46588831a9817 0x78460bc3990675 0x2ea260dc7611833))))) (q (q (q (q (w 0xd6437c4ba986ca 0x307e1be8bae983b 0xf0419d829702e1 0xcea611c18f1843) (w 0x175c3064c25851a 0x30a60ea8316984f 0x30ae33087210ea1 0x302a616c72316fd)) (q (w 0xbe418c8c11159e 0x30be1b28bae9817 0x268a618c77517b5 0x2ba427c84f057a) (w 0xfca619c05500b6 0xcf261ac19313b2 0xc8453c4c3780be 0x30e62a288d894f3))) (q (q (w 0x30ee1c8838904b1 0x30961dc8c2507e5 0x1f7261ec3bb0675 0x2ade2088461156e) (w 0x30fe43980fb120d 0x2ffe6038bff17b5 0x301e1c682d707e9 0x1d24620c6ed0bf5)) (q (w 0x1bc432c874a9887 0xe3c1f78319063e 0xec13a81dc863f 0x2d8e02d8b6284eb) (w 0x9d219cc1a90671 0x6a41054275834e 0x1cce32f87328417 0x1102351c65b0d45)))) (q (q (q (w 0x100421d44418802 0x10fe200843e8877 0x10f22eec4050bb9 0x100c27d443d8802) (w 0x10861ff842089f7 0x822211c3ff0845 0x6a410742098352 0x8360d4820c841f)) (q (w 0x1a12350c65b0d41 0x196434346858cb2 0x7760d381dc8d0f 0x77a0edc1a703b5) (w 0x1c0457e41df834e 0x311e3888342988b 0x2baa55cc7011571 0x69c5254c498e22))) (q (q (w 0x2eae32d8baa9497 0x19ca33ac6510ce9 0x194433846738ca2 0x7be0d081ee8ce3) (w 0x7c20f9c1a103e5 0x68c17b41f18342 0x13be1fd84ee85ef 0x10b2208c3f70821)) (q (w 0xfe4217442d87f2 0x70e0cf81c2885f 0x1a5a207c3f7081d 0x19542ec46978ca6) (w 0x7160cf81c48bb3 0x29020e3c19f038d 0x1cc5354a418232 0x2b063818ac094d7)))))) (q (q (q (q (q (w 0x2c52547c709151d 0x1c445c04b158e06 0x2cb63848b2c9703 0x2e42621c7031885) (w 0xb4c53d4b918726 0x2b5e38a8ad694f7 0x2e92556c6591559 0x6445ea4ba584aa)) (q (w 0x299e3748a6697ab 0x2eb2559c7091565 0x6445e94bad8ca6 0x2b3e6088ace97a7) (w 0x17f25ecc70717b1 0x1e2c00645fd833e 0x1e0e3c1800c8f17 0x912006c7890019))) (q (q (w 0x1f0412247898f7e 0x1efe3e582f6848b 0xbda3e0c7cd05ed 0x1f4417b47cb8f9e) (w 0x1f363f6846085ef 0x11823e7c7ef08c1 0x1fd423047d18fe6 0x11863fb84608fdb)) (q (w 0x13ba3f7c80309dd 0x202c2ec44ef9002 0x1fd640785d88fe7 0x17623fbc8090bb1) (w 0x201c2ec4801901a 0x1ece41387b28bb3 0x1e223f1c8270fc5 0x209c3e64789904e)))) (q (q (q (w 0x176641385d88f9b 0x204a3d5c8290f55 0x20a43c148039052 0x91641482448f07) (w 0x1fda3e7c8290f9d 0x20943d647f79052 0x1ede41287b68f5b 0x1f9a3eec8250fb9)) (q (w 0x20943df47e7904a 0x1fce41287f28f7f 0x1f42006c81f0019 0x20143ef47d1903e) (w 0x1fa640287e88fbf 0x1e2a3fec8050ff9 0x20143f6478b900a 0x1fbe40287ee8fdb))) (q (q (w 0x1ec23ebc7d90fad 0x1f643d247b18fb2 0x1ef63ec87bc8f4b 0xbda3cbc7d90f2d) (w 0x24d401042f78fb2 0x11ae23580208fb3 0x82201c4030041 0x221c01043ff87fe)) (q (w 0x10062008020900b 0x82202c4050041 0x11c4010446588ca 0x201e45e802088e3) (w 0x82404c9310041 0x249c010480b9246 0x203e4848020901b 0x82409c93d0041))))) (q (q (q (q (w 0x24ac010481f9272 0x209e4788020904b 0x82414c92f0041 0x20e4010488791ae) (w 0x7e00f84748043 0x11d241cc88908e9 0x6c23a4015802a 0x11d645488388037)) (q (w 0x17723ecc8a90fb1 0x67440245dd835a 0x10160d68404900b 0x1fd241cc701161d) (w 0x69440047f5834a 0x17660d285d89003 0x1fca3fbc1a50fed 0x21dc40347f3834a))) (q (q (w 0x202644e8808900f 0x2032405c88d1015 0x220c407480d9122 0x204e4598812901f) (w 0x209240fc8ad103d 0x21fc4134825912a 0x20a644c8828904f 0x82443c87b110d)) (q (w 0x1c1c5c84021905e 0x222656b833a905f 0x203a45ec1b7170d 0xc1a46bc10f020a) (w 0x2aa2478c1b71486 0xc240da82f105de 0xd40ee4909861a 0x24ea491c31b1622)))) (q (q (q (w 0x266c00a801b003e 0x43c08283fe924f 0x43c082893a9257 0x24c65c28306925f) (w 0x7f449ac7150c3d 0x1a2c60d8ba29273 0x1a1413d874c927b 0x2b5e14782e89487)) (q (w 0x29ac11a826b03bd 0x26fa587c1ff0c6a 0xe9c1e849bf875e 0x2e1e1ba83d6970b) (w 0x2e125c8c0db0a09 0x12045164c1b86ea 0x17a42f5865104c2 0x23a434588e29897))) (q (q (w 0x313e0e6831a989b 0x1d22628c70705f2 0x7f430d4a439486 0x31560db830698a7) (w 0xfbc16582d517c1 0xee41f94c5787ea 0x315c61d82cb18b3 0x3176203851098b7)) (q (w 0x2f0c62fc6d118a9 0x47c619834098c3 0xa6c0574c338e2e 0xfc18b4c63851e) (w 0x2e965d282fb18cb 0xfbc417828f04b2 0x17a2633c31f07ea 0x139c5534b9f973e)))))))) (q (q (q (q (q (q (q (w 0x6bc2f54aa789d2 0x140406786d3062a 0x9dc3424c698a0e 0x1d2c3a68317092a) (w 0x2912635c6e50dd6 0x29163a7874d04e2 0x2aa60f281eb1551 0x319e1c7870718cd)) (q (w 0xc6401f827703b9 0x1d3c3a686f1062e 0xbec5d2831898db 0xb541658258974b) (w 0x31c61cc83ea98df 0x175c34581e90c15 0x31d62ce8a6298e7 0x31de25e84c108c1))) (q (q (w 0x2e8a63cc6f10ea1 0xaec1eb4c7b83d2 0x194432986b098fb 0x6840cf821898ff) (w 0x240443f8c6e9903 0x205c33a4c83906a 0xbd41964c858fda 0x4741dd833e990f)) (q (w 0x1402644c71705f2 0x16742e14c8b8ace 0x1b62647c567191b 0x1cbc3a64c918bc2) (w 0x325604b80b49927 0x31dc646c56b1919 0x326613581dc992f 0x108a64dc4930119)))) (q (q (q (w 0x1d8264ec4910086 0x32861d78c9f8b4e 0x203a5dcc5d71771 0x328e00a801b003e) (w 0x30ae3578c2b0eb5 0x1b441954ca58d1e 0x32a60f3832e994f 0x140a604c06d1811)) (q (w 0xeca655c7510aca 0x1f5e3eb8cad8e56 0x171a657c3bb07d5 0x1d7a658c5770982) (w 0x17a444d43ab8756 0x2672659c19f034a 0x32d632886570e76 0x32de3318575173d))) (q (q (w 0x1cf265cc6570e71 0x32f61b88cbb8e4e 0x1d7265fc66315b1 0x1d82660c283050a) (w 0x1d72661c283050a 0x19ca662c6570ca6 0x331e32887cd1022 0x329c6604cc984c2)) (q (w 0x1f22653c2830502 0x17b2161c2c30f12 0x1f343fc4ccb805a 0xcaa667c4c9199b) (w 0x1f82668c2f30752 0xfdc016840f0f1e 0x335617c831899a7 0x183266bc6550bd1))))) (q (q (q (q (w 0xa041984cd98daa 0xa0c1954cdb8506 0x32e63288cb899bb 0x2b3266fc25f0e85) (w 0x32ea670c66d0812 0x13c3064cbb86d6 0x33961c7831c99c7 0x1822673c5d70bd1)) (q (w 0x3352674c4a1094a 0x338a675c707071e 0x11e42074ce3809a 0x33be2eb85e699db) (w 0x2bf2665c1b91995 0x240a678c707071e 0x33ce48388ef0ed6 0x33d623f84850bd9))) (q (q (w 0x33de18e86f10e99 0x1d6a664c4851991 0x1d7a67cc6570ca6 0x33f61ce8cfb8e56) (w 0x179a67fc4ff19a5 0x1c1c67b4d01890a 0x340e219861899ef 0x1d6a682c5d719c5)) (q (w 0x16942e28d07893e 0x335e3288cd69a13 0x1b62685c04307fd 0x19f40ee4d0d8bae) (w 0x34462d385c29a1f 0x5400f801b1011 0x337e1308cde9013 0x2e82689c7170685)))) (q (q (q (w 0x1d7a5d0c38f1166 0x69c6854d158732 0x328e48c8ca29a17 0x270a68bc1af0bd9) (w 0x11f45664d1986ca 0xb643634acd88f2 0x194432a85e69a37 0x347e395875c9a3b)) (q (w 0x346a690c6570eb9 0x11f44d84d1b8d12 0x205c33849b188f2 0x1a5a691c2670fda) (w 0x1f9c3f848239046 0xa9415787c49a4b 0x1a6c101861a9a4f 0x5400d88249a53))) (q (q (w 0xfb2695c96d003e 0x33f45164d2d8772 0x34c61df82589a5f 0xcb2699c72f0ea1) (w 0x1a243ad4a9d953a 0x34de397874a9a6b 0x1c0457e883903b9 0x2abc33e874a9a73)) (q (w 0x6c6854d3b84b2 0x16942ce87ec9a7b 0x16942ce87f09a7f 0x322e2738c8a9a83) (w 0x2f4c5c7829d1611 0x170a5e9c19117aa 0xb3412c4d438aea 0x69c18b4d4585ae)))))) (q (q (q (q (q (w 0x35043ad4d478356 0x31a41b28b0c9a83 0x217c5e9883a98d3 0x20f26a4c88d1296) (w 0x22444ae886117a6 0x7c00d881e9a97 0xe8c54e481f9332 0x186414c8208953b)) (q (w 0x19742ee4d4d8c3e 0x327e1d38c9e8bbb 0x862632cc650631 0x25405a4d4f83d2) (w 0xc726a9c2cf1aa3 0x343c18b450f8a1e 0x1b94375874b18ca 0x355625586a09a1f))) (q (q (w 0x10b2674cce90b89 0x7b41954d5780a2 0x126c3044d59873e 0x33a66748d5b893e) (w 0xc605b80310169 0x70a6aec1f50679 0xddc39d41c384ca 0x12bc295843c9abf)) (q (w 0x119c2c9452b80c2 0xe3c18c45938b2e 0x343ce80fe8b2f 0x358e0c28b169ac3) (w 0x2e26b2c0ef0675 0x125c0464d67811a 0x2c405b826f0072 0xc7e383831e892f)))) (q (q (q (w 0x1da43a44d698eda 0x1d226b6c6771ad7 0x30ec1f74d6f8cee 0x35c608583bb184a) (w 0xe2461d8d4518b1 0x1c546014d7397b6 0x35d61ab81429807 0x2bc25f7c05517dd)) (q (w 0x18541064af18afa 0x35ca6bbc0630532 0x13142e34d738ed6 0x35ee07d89ae9af3) (w 0x772687cd0f18d5 0x10426bec0430be2 0x7726bfc77f0fb6 0x8326c0c31b1622))) (q (q (w 0x10ba6c1c2970e2a 0x1cac5164d858946 0x1d843af84a30d22 0x1c3418c4d878a36) (w 0x19ec0ea85f49b13 0x363629281709b17 0x1c7a6c7c70f0e3d 0x186a6c8c70f0c5a)) (q (w 0x171253fc61914fe 0x176c2fa4d938b46 0x365e31b871e9b2b 0x366631385db0f0d) (w 0x82404a828d015d 0x303e14e8c0e9b37 0x311a6cec2071735 0x30de17c8711186e))))) (q (q (q (q (w 0x8326cbc7631b2d 0x176c53f4d9f80be 0x1c7a6d0c70f0c4e 0x1d6a6d1c70f0c4e) (w 0x27546cb4da58d1e 0xfaa4eac6fd0cee 0x5ca6d3c19118de 0xed452541738286)) (q (w 0xcec146820c9b53 0x36a66d48afc9b57 0xf5a62dc19b18b5 0x140a6d6c37b19be) (w 0xcaa2aac54f0aaa 0x2f826d7c1a10346 0x1be25f0c3ed1a5a 0xcb2696c6fd0bb6))) (q (q (w 0x1c8c36c4db18746 0xc6417e8d0a9b67 0x270a6dac511062a 0xa7c0b84db786fa) (w 0x36ee54a89289b73 0x2cba6dec17d15d1 0x168c5ac4dbf86ca 0x370e06d8a029b83)) (q (w 0x174a6e2c1851501 0x18626e3c76909ba 0x27c0b844318862 0x372e0e783149b93) (w 0x37361fd83f91529 0x147a681c7131a05 0x186a6e7c3fb07f2 0x63409f4dd18446)))) (q (q (q (w 0x14dc6dd892c9ba7 0x24841fd83f90a8a 0x36ee20f8510925b 0x4c26e4c5b11b91) (w 0xf526eac18b00f6 0x1c0418c4dd78572 0xe840bf83d49bb3 0x46e08d852c9bb7)) (q (w 0x17e26eec6770be9 0x10542f94ddf8842 0x2a860f48aa09bc3 0x8da6f1c5a11421) (w 0xdd41844de580de 0x1cbc2b181429bcf 0x37a64ec83ea8ac7 0x170a6f5c3830611))) (q (q (w 0x17026f6c56502ea 0x6041ea4def8976 0x35be3818d6e9be3 0x1b2a6f5c2ed1bd5) (w 0x13dc0664df385ba 0x41e08380df05fa 0x17e269bc6771a6d 0x1db451c4df58bb6)) (q (w 0x2f963818be49473 0x2b926fbc3a3079d 0xbb46d84ae586f6 0x37ee13d86869bf3) (w 0x2c525c1c7231705 0xfe428d4dfd84d6 0x6141e84dff87f6 0x365e37e8d969c03))))))) (q (q (q (q (q (q (w 0x1664701c4bb0ba5 0x381e06781309c0b 0xcea704c7691455 0x7843064e0b9a2a) (w 0x1bec3b1871e9c1b 0x16d62ad85b49c1f 0xc6a708c1fd0681 0xf3a709c0e90e1a)) (q (w 0x30c270ac3990546 0xbac1844c318332 0x306e0bb8c1a9c2f 0x383a70cc0e919d5) (w 0x1c2c18d4e1b8c5a 0x37c18d4e1d85f2 0xd8a70fc70b039e 0x73c70e41398272))) (q (q (w 0x5400f880c9c43 0x2032711c95d0036 0x1a82712c0df01ca 0xbec18b4e278526) (w 0xb1450c4e29839e 0x7e416482369433 0x38b638a833c9c57 0x10f2717c4e50a3d)) (q (w 0x38c630d861d0e26 0x38ce242854f08c1 0x38d61d483ad1459 0x7ba71bc04303b5) (w 0x38e6304860d0512 0x1e3a71dc5db1271 0x2c3271ec0d501ba 0x38c3c84b0d8aea)))) (q (q (q (w 0xd6c0a140e389e6 0x39064dd832c9c7f 0x207a721c35504b1 0x28240fc999002a) (w 0x2d8c19d80590216 0x38fe71f816a9c8b 0x391e098807d0a95 0xbb4178802f1ac1)) (q (w 0x358627f8309061a 0x71271dc62b1c75 0x1e2c3d680fd1952 0x1d0a724c7c50f86) (w 0x392e1c0830704ca 0x3f419780510a3d 0x393e24d842e9c9b 0x39461d185a114e5))) (q (q (w 0x26ba729c4e50db1 0x5fc6a14e558b42 0xe9c5394e578b46 0x19846594e598b5e) (w 0x397608288049cb7 0x2014606c0e51819 0x397e17c810f020a 0x3572730c5491115)) (q (w 0x198c6594e638772 0x30a412c4e659136 0xd0c60883b51612 0x22940ce8e651cbe) (w 0x36dc4404c2985f2 0x2edc44f4c299852 0x18ec5d3820c976f 0x1664455852d0c4a))))) (q (q (q (q (w 0xe642ba89ab1852 0xd0c6088341112e 0x139444987170a6a 0x1c8c36c84e305f2) (w 0x397c38581a3034a 0x36de2b289c29853 0x17c472fc3650a22 0x223c0748e130632)) (q (w 0x138c17c870b1852 0x68c0d287230db2 0x3a472f83188be3 0x14dc4454c298e1a) (w 0x223c27288931cbf 0x226c2f584071852 0x68c36c84e30be2 0x1c8c17c81a5033e))) (q (q (w 0x1c340758c4e8be3 0x28be08f8a2e81d7 0x26ba732c17707a1 0x18d45db4e678b46) (w 0x2ede0d281a11116 0x2edc455876b17c1 0xe3c67881c90456 0x17c445888a5033a)) (q (w 0x39a6322888a97c3 0x2ede7348bb71155 0xaec45586391115 0x39a65db88751902) (w 0x1a433988030f29 0x226c65985eb0902 0x87415d82b91cd2 0x2400281a11902)))) (q (q (q (w 0x17c411e81a5033e 0x26ca002cbb710ea 0x344c42883990b4e 0x270428188931912) (w 0x3944028577021e 0x220467580cf01be 0x262f888b1000a 0x144408586e91815)) (q (w 0x170c1d3856510a2 0x14c444985a107a2 0x2c440c283651afa 0x3a470988810632) (w 0x674004888f1c32 0x22c438382f9114a 0x3202004cbb70be2 0x6646b9423d857a))) (q (q (w 0x316c416823d1156 0x21d4452819d0eda 0x225c2f888b117c2 0x5dc5c240098012) (w 0x2400288808be3 0x260878e5c800b 0x22c42b28e5b0ea1 0xc4c0e78b891382)) (q (w 0x20140fd806f046a 0x3a406f80e5111e 0x1b9436d8005019e 0x225a5dbc7171126) (w 0x15140ba84bb146e 0x1094040813108ae 0x17ac30684071116 0x140d2819f0342)))))) (q (q (q (q (q (w 0x1c5444f87171126 0x28de5db8e211136 0x28dc00480e5189d 0x223a51bc2f90db6) (w 0x224c42880eb17e6 0x3bc089810b0012 0x9b472140eb85f2 0x73403b83150472)) (q (w 0x222a5dbc8a5033a 0xe5c13682390102 0xc543838b0906aa 0x14452819d0636) (w 0xbe407583431822 0x1b840664be1946e 0x9641da835b1816 0x2edc4028be10392))) (q (q (w 0x304400288a5033a 0x3ac1a081fb0686 0x20125dbca3705f2 0x313e06f8be181ca) (w 0x3ac1a081fb176e 0x8d2075c2f9146e 0x2e7a019c1cd0066 0x13946d94a378cc6)) (q (w 0x1c34383888f1162 0x30a25dbc1a50346 0x223c08781051a16 0x1ba467588b1175e) (w 0x1b6c18c83650636 0x5fc4fa4c5b85f2 0x21442d78b85135e 0x316c44080ef0216)))) (q (q (q (w 0xd9438b88930676 0x316e17c86db0632 0x15f4659c53d112d 0x22c45d7888f1386) (w 0x1b6c18c836519d6 0xec5fc4d7d85f2 0x20b426d80b30d8a 0xae4033888b1156)) (q (w 0x2204640821d0576 0xa6414b828d1afa 0x21d4002819f0342 0x1b6c18d824701d6) (w 0x399442840b385f2 0xe641dc83c11102 0xc641b280b318b6 0x223a059c2f90db6))) (q (q (w 0x224c4458bf30a82 0x3bc08588510226 0x2eca059c0b31822 0x1845f04bb38406) (w 0x303c6088621018a 0x1417c87150406 0x10940324be18166 0xa6c10e860d00ce)) (q (w 0x39400488050676 0x6940cf81a101be 0x21d45f0889f0166 0x804627400981d6) (w 0x2072004c0b30012 0x15dc5ac40b38fce 0x20762d38b58900b 0x30c444b4b598aee))))) (q (q (q (q (w 0x214434588ab16b2 0x22940ce8b090776 0x6840d2860b0012 0x13740cb80b697c3) (w 0x139c23c8cce9863 0x61428185070b8e 0x20b461888970aee 0x220415d82b91156)) (q (w 0x183430584a317c2 0x81c02d888f113e 0x6940678c4f01d2 0x320415188a3110a) (w 0x67c0d0821d00ce 0xbe41a080eb10ea 0x1c1c4584c5b8686 0xf441b2837d0632))) (q (q (w 0x35f60ba81951102 0x21444498beb1161 0x222c1dd8ceb0a6e 0x35f441682b91102) (w 0xd0c1cc8c5b0262 0x8740338c8105f2 0x3ac43a819f0342 0xfb43b588b097d7)) (q (w 0x3a44478be11712 0x6745848cd5019e 0x32041518009114a 0x224c36d80eb10ea) (w 0x182c34588ab0e2e 0x1c5444f81a1034a 0x19dc44d4be197d6 0x19842a28ce70ef2)))) (q (q (q (w 0x20b426d86c90d8a 0x22ac5f088810572 0x182c44586890d16 0x6945f58715113e) (w 0x398464082a3000a 0x3ac43a819f0342 0x2c245db8cd4800b 0x313c4498e591102)) (q (w 0x42c087811310a2 0x22940ce800501de 0x280428e40058012 0x68c0d08a868013) (w 0x1634342874a81d7 0x227e2a2888a8343 0x2202500c18d07dd 0xe646d74bb781d6))) (q (q (w 0x38a450c83ed17c3 0x21f438388a5033a 0x1d2a5f5c38f000a 0xe6433083ed148e) (w 0x2fac44d8daf0bd2 0x6940cf88a5033a 0xe3c002887d0e0e 0xe6415183ec833b)) (q (w 0x67443a8daf1902 0x2edc002887d071e 0x31da0cec00510fa 0x60c574489b8f42) (w 0xfac16d882d114b 0xe3c44f8897031a 0x291e0ce876b1156 0x2c82277c7d109dd))))))))) (q (q (q (q (q (q (q (q (w 0x8f4640882d0546 0x1d644288a4710ea 0xe3c6d78399075e 0x3ac440876b1156) (w 0x8f60ce800510fa 0xb6c35984c51059 0x2ba44164a478546 0x21d25dbc1750322)) (q (w 0x21d61518a471902 0x291e0028be110f9 0x15dc24284ef0db1 0x36bc35785c70eae) (w 0x16742d085a5098a 0x5d40c88bb7105a 0x214443a8a4707d6 0x1dac455823d1942))) (q (q (w 0x68c0758881071e 0x228c44281a50016 0x227c44b800510fa 0x1c6c3be4005833a) (w 0x3ae24884208017 0x6760d281a31ca5 0x69639185a10eb5 0x150444787230339)) (q (w 0x397c44980051162 0x6346f440059116 0x1c2c1c38e28833b 0x13be258843c847b) (w 0x1bc098482d8c36 0x298243ac10f10a3 0x36c185487d86ca 0x1443c81a3033e)))) (q (q (q (w 0x4c4040854a9103 0x67c0d1830a910b 0x1702445c00510f2 0x1c4438f48978b42) (w 0x228e0ca83f2913f 0x2de2163c2c71729 0x68c183830b02a2 0x32cc0028879033e)) (q (w 0x2a520cfc881111e 0x68e684849b0d9e 0x1712440c7151765 0x2f1c00448ab8976) (w 0xcf407786f50a42 0x22c62d087150676 0x1082523c3750619 0x36c4474a618086))) (q (q (w 0x21e40cf88930a62 0x1b02002c88b000a 0x1254343419f8cc2 0x20061fe880090f3) (w 0x1fd23f9c3fd0fe5 0xff42ec47f587fa 0xff61fe87f68bb3 0x29fa3fbc0e91c49)) (q (w 0x1c0c69b488b8e1e 0x224e3878d2c911f 0x28e24eac76313a9 0x1c5c5174a398e0e) (w 0x29fe3188e2a945f 0x38a25bcc6511c65 0x1b6c50b4bb38e16 0x2ede2bf8ce0942f))))) (q (q (q (q (w 0x31aa587c00f161d 0x19446424bc78db6 0x2fae36d8d0e97c3 0x36d2627c70718d9) (w 0x1c1c69d4c5b8e1a 0x1874373862098d7 0x188617e8e1e8c3b 0x2b32039c073161d)) (q (w 0x15fc4d84acd88f6 0x2c3e0db8a1c9363 0x1182636c1c919e1 0x2b22640c5670ae6) (w 0x7c69e4ac98bae 0x32ce3fa86d8990b 0x35fa0e0c1c10615 0xb643654ce1800a))) (q (q (w 0x190c7074d098cfa 0x34b62ee86f89a1f 0x243a3fec7fd102d 0x12443a74d378a72) (w 0x34f62478a609a77 0x235a6bec643113d 0xd2c19548d781ca 0x198c3a14d7f8692)) (q (w 0x248c03784029b5f 0x36ce0d386f7006a 0x23e44bb8c7b1189 0x20264c388089b6b) (w 0x37a633e83930e9d 0x387e03781fb0469 0x389600b800f01d9 0x3384230856d0a01)))) (q (q (q (w 0xcba714c0050f1e 0x1402715c0f505ea 0x71a57cc57f15f2 0x15044a14e3384ba) (w 0x39662be8d109c87 0x396442f4e5b90c6 0x2cbc4a84e5992a2 0x267a72ec38f06ca)) (q (w 0xa641174e5f965e 0x398632d8b091432 0x390c0e68e5d0629 0x2cc272ec0e90a82) (w 0x3996232847107fe 0x8bc11a82dd0c91 0x399402f80610c46 0x6ac37b82fd1cc2))) (q (q (w 0x1c3418d8bf70dd6 0x1442734c387071e 0x119c2ae8e6b8846 0xe1c1c7870d0e66) (w 0x157438c86f88abb 0x2542736c70d0c62 0xe6457a8e6f9356 0x39b43bb83f31ce3)) (q (w 0x39b6187838f0456 0xe1c739c94b1431 0x39c41504e75834e 0x19742ee8b090c22) (w 0x16473a8de51cda 0x14c4084810f00be 0x39a40d38127071e 0x39742a085430252)))))) (q (q (q (q (q (w 0x36bc4b7461181d2 0x15f42e185a312ce 0x15f451b4daf82f2 0x25446d7886710de) (w 0x217c0bc8e58946f 0x1c646964daf871e 0x21c238ccba114fe 0x36fc38c4d2d96b6)) (q (w 0x4140818a370aba 0x14c438686111cca 0x6bc0d3838f06ca 0x150c0948e69061e) (w 0xc3e0748e5d0a82 0x13cc20181091b5d 0x3a473481a7061e 0x4a42a185411cba))) (q (q (w 0x17c739822e861f 0xc6c0d586f71cca 0x4a41878621039e 0x150472e80e90e1a) (w 0x2e82187c387071e 0x8bc57a81f715ce 0x4c40ba818d07c6 0x6ac37b8e6500de)) (q (w 0x1c3431081cf0636 0xe3c2988e5d01d2 0x1384363455d861e 0x2c24234846f0cb2) (w 0x8e40ff81f70c92 0x6541f183e7045e 0x399403781311cc2 0xc6c0d586f705fa)))) (q (q (q (w 0x150472e80e90e1a 0xf9e1c3838f0a86 0x13861c783651cbd 0x5d42a0838f1cb1) (w 0x3a41878131031a 0x119c2af8e6a8c23 0x1c3427980e30282 0x1c346d98e648e33)) (q (w 0x2cc251bc1a701d2 0xe3c3bb4b318846 0x1b142d98db89b5f 0x12542448daf1b67) (w 0x1dda6d7c46307e6 0x144424884871b66 0xfcc59884631b5e 0x38c38c813b13b2))) (q (q (w 0x8b40378a3709e6 0x2c2450c8611025e 0x15741f381a709c2 0xe341c78387061e) (w 0x150472e80e90e1a 0x202a09dc5430a62 0xc6417e85411bca 0xc3e16280e90e1a)) (q (w 0xbf42a081f71015 0xf9e38680e90632 0x2f3a270caf50b85 0x4c41f58121053a) (w 0x12443a887768243 0x13842b285110846 0x19240ce812102ea 0xb141f3830f045a))))) (q (q (q (q (w 0x14c42a08e5d04a6 0x33546a38dcb0a86 0x1bdc37a86f10dd6 0x724386831905fa) (w 0x486074813b062a 0x1504090894b04b1 0x72418c82fb1a8e 0x1c34074813b062a)) (q (w 0x8b673983f48243 0x11cc32c874b1661 0x28ec737430f88d2 0xe6457a85c30aca) (w 0x6341878a1907da 0x150472e822d02ea 0x1bdc3788d471b96 0x3a409d831905f6))) (q (q (w 0x48609085310e1a 0x1bc46e58e5d061d 0x1c3407483190dee 0x8b43b58594845b) (w 0x11a423984230a22 0x1bdc6e585411cba 0x1c34074813b0632 0xe64737422d8242)) (q (w 0x1dac16e854107d6 0x2542187c53115ea 0xc3c0ba85c30afa 0x14c42a0876b15ea) (w 0x48416e822d033a 0x351c07483150392 0x2cc2187c13b0e1a 0x19421d846308da)))) (q (q (q (w 0x159427043e79cca 0xa6c53f83e71476 0x2bb40ba8127025e 0x6741878a2107da) (w 0x48416e822d04b2 0x1bdc17e82fb0392 0xc646a383150de2 0x3a4386813b1b96)) (q (w 0x48629885411cba 0x3ec2d783af14e5 0x390a116c8650277 0x40c41441218242) (w 0x5d4270430f8212 0x20aa211c18d07cf 0x17ca279c1790306 0x25322aec50b10f2))) (q (q (w 0x7c0104595898a 0x1846424801b002a 0x2f82324c6cf1b49 0x1c6635786b304c2) (w 0xcb4195804d0201 0x12043328a2c90f3 0x28de00285eb0bd2 0x29fe39485a90eb5)) (q (w 0x10ba4dcc9b90eb9 0x16ac5164b318fd6 0x170a5e7c0050b52 0x2eb26d7c5c508f6) (w 0x144844bad800a 0x2aa60028aa89213 0x1dfa625c0051895 0x14006477f800a))))))) (q (q (q (q (q (q (w 0x1e0e0028782801b 0x1e3a553c005154d 0x143c2478f800a 0x1e2e002878a8f0b) (w 0x1f1a3e2c0050f89 0x143e147c7800a 0x1e2600287888f87 0x34ba122c0050489)) (q (w 0x145164d2f800a 0x349e0028d26945b 0x33fa161c0050585 0x146694cff800a) (w 0x361e0028d8699a7 0x35826d9c0051c69 0x1471e4d61800a 0x160028e489b73))) (q (q (w 0x8da6f2c3771385 0x257a71ac06f03f6 0x1d8c6be4e3d8a86 0x1e2c3dd81f09afb) (w 0x39663c587c49c93 0x397666782b51459 0xd0207cc0f90a39 0x18ac30d4e5f936a)) (q (w 0x230a730c5db03fa 0x1182732c967036e 0x1dfc3c94e699b72 0x7143c587ae9cd7) (w 0x35f637d8d7c9cdb 0x1d82737c5ab0ec1 0x6c4144e718b42 0x39ce4bd801f002a)))) (q (q (q (w 0x349a73ac78f08c1 0x39de1e883d70736 0x34ea573c18515cd 0x1cb42c84d3b891e) (w 0xc2a73cc74b0e9e 0xd41184e7b836e 0x1bc45364e7d846e 0x2c060d48b0094db)) (q (w 0xc1c184802b1cd9 0x1d6c24e86ae9cdb 0x1e0c50a4e7f8d1e 0x3a061428696942b) (w 0x3842741c37516a1 0x1c8c4db4e118e2a 0x3a1e2a3897a9d0b 0x25b2744c1fd0c45))) (q (q (w 0x196c31a8d031382 0x6dc5774e8b8cba 0x188a746ce8b1196 0x13643604e8f8412) (w 0x1d2a748c6590cb6 0x3a4e32c865f0e06 0x267a74ac7151cc1 0x19642b285750e9e)) (q (w 0x1c243148de09d2f 0x26aa6f0c65d0cb2 0xe641dd8e9995ea 0x16844d54e9b8a26) (w 0x1d2a74fc3991d3b 0x3a8632c865f0e0a 0x17da751c0570879 0x186c30c8223088a))))) (q (q (q (q (w 0x3a9632e86590cb6 0x17cc11184450c39 0x196c75286db0bea 0x261a752c65d0cb2) (w 0x8640d781b70bee 0x186c30c81e1088a 0x3a9e32e86590cb6 0x267c74f854512f5)) (q (w 0x3a9c36d874b1d53 0x196c32f8d0312da 0x1f6a753c65d0cb2 0x13fc67682890f12) (w 0x17b435a86b1004e 0x2e7c56a8221117a 0x198c630838106de 0xce470345ed836e))) (q (q (w 0x1b6c4ae86231d1a 0x1d3c3a587050aca 0x20244cc85ed133e 0x18a4317844908aa) (w 0x196c32f88cb1d4e 0x193c239846f08d2 0xcca22ac65d0cb2 0x240409882ed01de)) (q (w 0x33c0f081fd044a 0x1b6c4ae8e8b0c36 0x1d3c3a587050aca 0x197431a86590cbe) (w 0x340c4b68ea90cb6 0x196c15184550c6a 0xf641ef83990cba 0x1c54629445587c2)))) (q (q (q (w 0x115622a894a8bdb 0x85409880cf1439 0xbb41968ac501de 0x3a7c7394c5380ce) (w 0x15044a54c6192da 0x1c5428486f89c0f 0x197432f82f919aa 0x2d841964e8b8e1a)) (q (w 0x232c0d782eb0442 0x3a409083150632 0x14f438683df0546 0x239c74589010732) (w 0x37425b0c3d908aa 0x374632e865b0456 0x196c30d80630c31 0x2e9c3114e8b8cba))) (q (q (w 0x3a3632e865b040e 0x1c1c0678b93133d 0x1b5c0d78317062a 0x89c465832b0432) (w 0x240447382a303c2 0x1c1c5c4899e9d4f 0x13ec09886f9019e 0x10e402b806112da)) (q (w 0x3a2c7468ea70c46 0x11cc32d865f002e 0x257447383990cba 0x3aa6224894a9d4f) (w 0xc6437c80c90fb1 0x3aae32e865f18ca 0x188a756c0cf1711 0x197432d861b1d52)))))) (q (q (q (q (q (w 0x340c5c4896c9d53 0x89c18a894b019e 0xc8475482090446 0x257432e82530cb6) (w 0x3a9c7558707133e 0x239c1ec83df16c2 0x14d46954ea988aa 0x26ac2d385af12f6)) (q (w 0x21b4239846f08d2 0x267c75489010776 0xe647538eab0e0e 0x115447383d907be) (w 0x1f9c2174ea796c2 0x3ab44cf4ea98fe2 0x1c4c3a5831912da 0x196432f8ea70db6))) (q (q (w 0x115447383d907c2 0x772753cb6112ba 0xc52755c24d1ba2 0x1fcc2ef8eab1d5a) (w 0x16a436c8af90fe2 0x17fc499864f09ca 0x1c8c3ae84a5001e 0x10e408d4eab9356)) (q (w 0xf1c2cc8eab1a56 0x11a412b82531356 0x25741cc847308de 0xbe437b82eb16c2) (w 0x1d2c4cf845511ce 0xf8432f83d90dc6 0x46e75386eb0cb2 0x4c46e885291d1d)))) (q (q (q (w 0x94c32d80e5062a 0xbe43758be30cba 0xbf408d87d907b2 0xf7c22a88e71d4e) (w 0x1126224843c96c3 0x3744104861b0c46 0x1f645b080e5062a 0x1bac17e82f90236)) (q (w 0x196c22a88e71d4e 0xf6432e846f04a6 0x151472a8e728237 0x11cc23784691296) (w 0x1b6c3758c6488ab 0x381c22a895c96c3 0x43408983c69d1f 0x4c40778e8f1a56))) (q (q (w 0x95c1298be301ca 0x3a3e239846f08d2 0x1d2a753c1130681 0x196432f8eab8e0e) (w 0x3ac629b894a9d5f 0x3ace0748ead12b9 0x1b643ae86030655 0xbac27283990e46)) (q (w 0x3acc66a89010632 0x3ac44b6811b131e 0xf641f08eaf133e 0x232c0f4832a8c07) (w 0x180c4ae853d0242 0xc6466a82eb1202 0x3ac44b683991d66 0x263c1ec8eaf133e))))) (q (q (q (q (w 0x2d22301c3e10236 0xc540ee84550452 0x1c34385895d1d66 0x934758896d0c06) (w 0x3abc4cf83df1d1e 0x2b7222ac3e107b2 0x43c3ec460389ca 0x7a45624b49820a)) (q (w 0x3ad62a4894a9d1f 0x14c429e8c61133d 0x11cc23784691d42 0x31d42158e6898c3) (w 0x26a44048409163a 0x27044cf8e930a02 0xe64499864f1d3e 0x11bc7398e9709ca))) (q (q (w 0x39d24d4c47308d2 0x15144a54e6981fa 0x31844ae89a91d43 0x31867588d2a9353) (w 0x11cc23784691352 0x46c4c783d907c2 0x25ea08dc45511ce 0x1c242f943d98a6a)) (q (w 0x115632e8659082a 0x39cc4d4c1831579 0x2574239846908de 0x12ec4a58e9108aa) (w 0x184432c865b0d82 0x11a4239846f05c2 0x3ac60c185c6957b 0x2af475bc6391295)))) (q (q (q (w 0x3ae620a894a957b 0x33546a7cd4f1201 0x25742ba8507019e 0x101c0d78e371d72) (w 0x39cc4cf85f30bea 0x1dd43b586bd07ca 0x196412682a3157a 0x11cc23788cb0cba)) (q (w 0x14dc6954abd88d2 0x39cc2ba85c10b42 0x18e43608e910976 0x11cc23784690cb6) (w 0xcf44804e918cb2 0x252a75cc1e103d2 0x101c2834e919d22 0x8640d783050bee))) (q (q (w 0x39cc2ba89c31d72 0x267c74887750d7a 0x1c2438188e712ba 0x2af436d86e30e16) (w 0x11cc23784690546 0x2af6465811b0cb2 0x3543fd85550f9d 0x12c3698e29098e)) (q (w 0x182c3ad8667093a 0x2eec39186b30c1e 0x193c3bb85b70d16 0x6d44cf89991266) (w 0x239c4ae8219043e 0x1c2437e87031d72 0xa8c36d86e30e16 0xb9c05388cb0236)))))))) (q (q (q (q (q (q (q (w 0x94c1268987157a 0x1c6c227864a8c1f 0x1c744cd4e298bfe 0x6bc2fa85fb1c52) (w 0x232c32e86590432 0x1c7638e864a9337 0x10c5a4444f889e 0x197432c844f0bea)) (q (w 0x7a4480833b0bfe 0xcea227c1e11196 0x232c0f489011692 0x33342634e2983c2) (w 0x29fc2d085ab08fa 0x1a2c5dd80090d66 0x2c2666c9330c9e 0x94c0858451014a))) (q (q (w 0x38a4007803b08de 0x232c0f489010676 0x17cc2fd871d03c2 0x197432c8067089e) (w 0x474695444f8bfe 0x155c2d385a110da 0x1dcc4cf8e730d16 0x11bc234864b0ece)) (q (w 0x1c764cc85ff08e6 0x17ec38e84191691 0x113c11081af0bea 0x7840f489010676) (w 0x1964151860f1336 0x934173811b0cba 0x232c4c38abd04a6 0x64443643e987d2)))) (q (q (q (w 0x1d6c1b285a707de 0x113e34587231386 0x1d22307c95d0aea 0x183c4cf87030b22) (w 0x11cc234865f0b6e 0x3ae4305460f8cb2 0x1c5c18482eb0daa 0x27045418d2b1202)) (q (w 0x239c2b280db0d16 0x197c381838f0e92 0x1964239846f08d2 0xd946db471d86ca) (w 0x1d6a4cdc99f07de 0x1a2c39186b31c0a 0xfbc38e899f1336 0x2574307897b0336))) (q (q (w 0x934173811b0546 0x261c55e899904a6 0x192a307c3e91196 0x19642fa85fb082a) (w 0x350238ec7090cba 0x34436884c10f0a 0xc3418386b303d6 0x162c0118e730432)) (q (w 0x1d241b288e703b6 0x197c1268e93071e 0x193c239846f08d2 0x1c2446589330cb2) (w 0x113a4cdc68b035e 0x1a2c3ad86b30b72 0x192c2ae444f8e46 0x166425d85d30a76))))) (q (q (q (q (w 0x9340cd875b0d66 0x1c8c4cc87090cba 0x113c739419b933e 0x1a2c4cd899f0336) (w 0x11a4151860f0e3a 0x17fc08d847308de 0x2664129824d05ce 0x66e1f48987157a)) (q (w 0x28b2227c63d08a9 0x14e4695455d8cd2 0x11cc2378469034a 0x2af44cc868b0336) (w 0x16e60cd8e87130e 0x15942c5860312b9 0x1bf432f86590e92 0x1644227894a8c1f))) (q (q (w 0x1d24307847308d2 0x113e37e865f0cb2 0x34ac299852f0b21 0xe3c3a488e7089e) (w 0x197c2dc899f1d26 0x1964239846f08d2 0x261c0cd86fd07d2 0xc6c7598ba08337)) (q (w 0x6bc0db88e7062e 0xfa612982a30432 0x11a4237847318c1 0xcf46cf833e889f) (w 0x1cac1798e528a67 0x1e142a087c312ba 0x183434a842b1296 0x6e40d98e2b1746)))) (q (q (q (w 0x24cc32781e90432 0x3acc4cf45b98bae 0x183e17c8cf10636 0x2e845d78c2912b9) (w 0x7740218b6106ca 0x2f0436d86e90c1e 0xa8c2dc890105f2 0x17fc08d8253049a)) (q (w 0x113c465819b0bbe 0xc2c2768cd28b73 0x16bc4d789bb0a3a 0xcec077810b10da) (w 0x120410c81e103d6 0x46c1518ac919ce 0x232c0cd81b7089e 0x6dc6a785b911ce))) (q (q (w 0x66c15185b911ce 0x288c184419b9196 0x183e750897a8b73 0x184415186b3098a) (w 0x11a4239846f05b6 0x66c16e89990d16 0x1bac36d831a8337 0x192e3c78b308c23)) (q (w 0x19a61a28425163d 0x263a374c7150c46 0x3aba38ec19b1d4a 0x266e4cf82531742) (w 0x17d255ec62f1295 0x6dc30d89870db6 0x87c11081e1035e 0x2c7e32e86590cb6)))))) (q (q (q (q (q (w 0x2cc62fa8e370be5 0x2d2632e8659049a 0x314c73983291669 0x11cc23784690eea) (w 0x1b0259ac2dd1196 0x25b432c8b35088e 0x196c32e894b1a06 0xfa4212819b131e)) (q (w 0x21b40c68b491012 0x1b6c38a89010276 0xc0c30d89b50c3a 0x2c7c4a58d0312da) (w 0x11a423784730cba 0x263c16e88cb0cb6 0xcfa223c2a30336 0x3a2c3ec8209020a))) (q (q (w 0x17dc36d86e30832 0x6bc0db89870bea 0xa8c22381e10432 0x232c08d865904a6) (w 0x19740cd898f05ba 0x1c744a544479296 0x3bc717895c8e3b 0x21b40c681310a82)) (q (w 0x77c480803f0276 0x187411a8715084a 0x204181824d0c36 0x196c32e8d0312da) (w 0x5a45958130966b 0x3bc07d886d031a 0x7f448082ed065e 0x25b40518b3503c2)))) (q (q (q (w 0x252c681808100e6 0x95c12982db0e3a 0x19740cd898f0236 0xc0c32d846f08e6) (w 0x44c717896c80e7 0x1094104833f01de 0x1c2430c8e8b12ba 0x261c2fa86db0dc6)) (q (w 0x78410c8ad5035e 0x1974465865904a6 0x15044ae47098cb6 0x1847178e310e3b) (w 0x11bc62981310652 0x240430e842500ce 0x186c389896d0e2a 0x2c3c067865b0cba))) (q (q (w 0x24044b6880907d2 0x1b6c38a87131692 0x2c7c384861b136a 0x1cc46582e7032a) (w 0x196c12682a3088e 0x11cc237846904a6 0x66c4c7811b0cba 0x3544ae40738606)) (q (w 0x263a223c78307d3 0x252a384c19b157a 0x2b5455ec9870c52 0x111c3ca4b1f931e) (w 0x944a580690a82 0x29c4998215143a 0x9341738b1f03ce 0x66c039870904a6))))) (q (q (q (q (w 0x1b62223c8cb0546 0x4cc0b647098eae 0x147443680c30b32 0x1e5609d80f509da) (w 0x111c11081b71579 0x232c0cd898f0546 0x2e34436444780e6 0x44c085842512da)) (q (w 0x1c5419d862301de 0x197432d84471202 0x111e0cd898f0236 0x232c22381e1163d) (w 0x111e039819b0546 0x252a55ec0f50a39 0x263c03984470c6a 0x399c4ae40738336))) (q (q (w 0x252c2a285411ce6 0x3bc239846f08d2 0x42c436811312da 0x66c4c787150686) (w 0x111e03988e70236 0x13942cc8b390a3d 0x15045b1895d13d6 0x109421e820905b6)) (q (w 0x94c30d86191d16 0x4ec436818d0a26 0x240432d846f0cba 0x46c0cd898f088e) (w 0x37c07287d8963f 0x18402e8172966b 0x151421e4b39802e 0x11bc12b8b3916c3)))) (q (q (q (w 0x16c0b94b8d88e6 0x35d25e0c01700be 0x184418b816f01be 0x82416d822316c6) (w 0x11bc12b82531782 0x1cc473811b08e6 0x1bac36d818d088e 0x184658e871c82df)) (q (w 0x2ce45c6843d1ce6 0x95c0b7861d084a 0x11cc09d886d0a26 0x240432d846908de) (w 0x46c0cd898f088e 0x25b42a285b3163e 0x196c30d8e310e26 0x263c32e847308de))) (q (q (w 0x2c7c4b6416f8336 0x263c0b786170866 0x28c6c646178336 0x3224086820905b6) (w 0x94c0b78617087a 0x5be0c6811b08de 0x2b409880df0285 0x94c0b681710146)) (q (w 0x46c239846f04ae 0x11240868525031a 0x239a051c46f02de 0x2402051c0a300e6) (w 0x21b44b684470276 0x10cc4a540a38146 0x66c4c780a3015b 0x166459c886c8147))))))) (q (q (q (q (q (q (w 0x111c48089eb138e 0x109408d847304ae 0x263c051843912da 0x634436411b8336) (w 0x240407481310276 0x15c039844711ce 0x28c21c896d00c2 0x46c4ae819b131e)) (q (w 0xd945d78ba08147 0x15943a8899e8237 0xc6406785031712 0x1c4c4b684e50236) (w 0x94c32f86db0dd6 0x16443a8416f8cb2 0x267c4cd876d0e0e 0x196423984690cbe))) (q (q (w 0x1124759844e8893 0x46c03988e71c0e 0x257403988e704a6 0xf8c18a44699c0e) (w 0x8640d784690262 0x82402f80551196 0x188c30c81e1044e 0x1cc22388e702de)) (q (w 0xa8c32e82530cb6 0x2574051819b131e 0x18d417240739c0e 0x1cc129824d0c5e) (w 0x5be0bb8aa28147 0x139437c870d12b9 0x66e32e865f09c6 0x21b42cc81751595)))) (q (q (q (w 0x284402f805b07aa 0x8244b683a30276 0x187438a87131202 0x267c151865d0c32) (w 0x137436089190ed2 0xb8c172865b0cb2 0xf8e129824d00e6 0x111e030805d1595)) (q (w 0x25b409d886d16c2 0x94c38a87131202 0x144c5b0446988de 0x14d44b6461788de) (w 0x17442348e8b0c2e 0x137436083e30b9a 0xb8c17286590cb6 0xf8e0398253049a))) (q (q (w 0x11bc4b686110879 0x25ec0568469884a 0x1482056ce8b07c6 0x1740b9886d01f6) (w 0x11a42d0801700c2 0x24041e1896d0b66 0x109405687150e26 0x94c239846f04ae)) (q (w 0x1761f1897b00e6 0x16c6ed817310d9 0x8242d9801700be 0x1c5438989010786) (w 0x95c32d86190c3a 0xa8c32e847308de 0x246412983e312f6 0x11cc59c405f80e6))))) (q (q (q (q (w 0x2b612982570786 0x267a02ec05d00bd 0x28c4a5405f86fa 0x1fc202ec05d07c7) (w 0x11a63c2856f0b02 0x94c4c38a0b0be9 0x174632e865904ae 0x17b632e865b0bd9)) (q (w 0xf8c2f68b3f1201 0x1cc48c897b0546 0x29a419543e380ba 0x21b4595816c8c23) (w 0x5d40778161062a 0x37dc1ea833106ca 0x88c1e183a30c22 0x11cc12b825303c2))) (q (q (w 0x2464190805d0546 0x1514718416180e6 0xf544368175088e 0x1c4c4b683a30276) (w 0x196c0b0861b0c3a 0xa8c32e846f04a6 0x1cc48c832107c6 0xf0e1ba83ce82c3)) (q (w 0x239c03989190546 0x1cc48c83a302c2 0x37c056840082c3 0xc540bb886d01ca) (w 0x3744311837511ce 0xc8432e88a90cb6 0xf3c1b283d5044e 0xe8c151805d02c2)))) (q (q (q (w 0x239a056c0731232 0x1bac18b844786ea 0xd94056822b0db6 0x1741518161079e) (w 0x2b603989190746 0x239a0b0c53507c5 0xcec17c83990786 0x58421e80611d1a)) (q (w 0x7f42f686230146 0x196c05689010e2a 0x2464151865d08de 0x382a056c05d00e6) (w 0x24020b0c0ad0b32 0x146c3678161141e 0x10942cc80731232 0x25b403180ad0a56))) (q (q (w 0xe8c51e41618872 0x98c122422b9202 0x1ca40f88a370f6a 0x13434786910d9a) (w 0x37dc67e8761141e 0x193c1d18611153a 0x8442ff82a31266 0x18ac4c380ad0b32)) (q (w 0x1cc48c86311332 0x149421e43e380ba 0x586056846f02c2 0x197432d87151d11) (w 0x196c1f1861c8a4b 0xf8e02e85251202 0x24041f181e1153d 0x17403989190a4a)))))) (q (q (q (q (q (w 0x25b21f1c0ad0b32 0x28c21985ed0456 0x16641f1842502c2 0x1cc48c805d015a) (w 0x266416f884880bb 0x28b2051c68b030e 0x11f41338d5b1ab2 0x347c36886cd0e52)) (q (w 0x1a2c4db8bbb0d66 0x263c15189330c9e 0x1cc48c83a300ba 0xb7c0c08848815b) (w 0x37dc1ea80ad1332 0x1cc48c82a30746 0x182428c8ccc815b 0x1a2c4db87610d9a))) (q (q (w 0xa8c42482df1332 0x37c20b0c05d131e 0x58403989190546 0x2b4480871712da) (w 0xf8e085833a8457 0x1744c782a31999 0x185e1f1886c8a57 0x24041158399074e)) (q (w 0x8ae0398919015a 0x25744cf84e51955 0xc6406780e906fa 0x22a61b286590cbe) (w 0x25ee03983751231 0x12ec35f86b51331 0x12ec55d46bf8546 0x196c16f86c11092)))) (q (q (q (w 0xb7e03989190cb2 0x37dc1d386171201 0xa8c4bd83cf0732 0x1f6230bc0731232) (w 0x385448c49c7839a 0xbe419e4a0b80e6 0x282c6fb8901147b 0x8ac03989190546)) (q (w 0x1742505c61711ce 0xcc22e8c9870e16 0x1c1c02f4a9f8a32 0x17e47380731232) (w 0xd0437c850916e5 0x197432f82f919aa 0x1cc45489188a13 0x4c418882349153))) (q (q (w 0xf54196817501de 0xbac03989190546 0xd9428489011152 0x239c4b68a0b00be) (w 0xc461d1822b0c2e 0xc445f1806f0fb1 0x142448088a905fa 0x25b4505836500be)) (q (w 0x239c11580731232 0x99c2f443118c2e 0x271c11a450984c6 0xd0408b82f9145e) (w 0x8ac056890105f2 0x22a6188861711ce 0x21224e3c2f91d4d 0xe8c1ea818100f6))))) (q (q (q (w 0xc4445489c71202 0xa8c115861711ce 0x28b2115c0731232 0x47419d43118516) (w 0x271e08583c49153 0x2a1a505c3a710d9 0x115a517c1e919b2 0x13b45544abb80fa)) (q (w 0x24cc3278a95184e 0x4647288900963b 0x1b4048806501de 0x2e8c34a87c280db) (w 0x1f6405d8aa90f0a 0x2c74212806d0856 0x175c2f581b30372 0x193c22a8417130e))) (q (q (w 0x94c12682e31266 0x2a9443685a119fa 0x8ac02e898f1196 0xa8c03989190c1e) (w 0x2d0c4ae406d880e 0x2464307806d0177 0x136c55d406d80e6 0x94c12682e505c6)) (w 0x25b403680730456 0xdb 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(4,60479448473622),(5,1157557060663509113),(6,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,657604719426961424),(24,7674638256168252850309),(25,8560104494653659848837),(46,15772475569),(47,1103511113200803892),(54,71032952155490499710820518),(57,15772164273),(81,581885319667146129647394627617),(86,129204495917111),(89,3006791),(93,1058462467174883393),(113,959366236768223379),(117,1067469673342738564),(124,423386199231815687),(131,118209647952019),(141,869298644079460437),(144,1008923427472842921),(156,75564874335441879278280851),(157,5838921759),(176,8670766944692105363472),(183,4362469407),(185,549711270910478344306795102350),(205,9076856529695279865939),(206,70729281737441757120184479),(207,9445818464106941382765),(208,42540427933790804778689814218281549996),(209,436896998047211552),(210,68726859505751),(224,454892702778163205),(225,10773389459995748507652),(226,10773348923201055662084),(227,10773348927599370608644),(237,810742502202318980),(238,1026915284316102788),(239,1026919682631049348),(247,10846928735012546469894),(248,10847144907794660253702),(249,10847144912193109417990),(260,819750800968704134),(261,1035927981531660455),(262,1035923583082487942),(263,1035927981531652230),(277,1058473467660542118),(278,1008893184392749111),(286,1031430430090764457),(290,1769972931565568044),(314,125355601207437),(353,277330607695589446404865884176),(355,62870599741582824055120008),(367,633898146565761129231288115292),(379,15089697890763104739346),(391,1008893737839919200),(392,2251609936497372893390938420232236),(394,103366241058964),(399,77380587377131808972079252),(412,105014636109975),(413,104465886920854),(417,1107989974220185750),(424,1270082716897075218),(431,9076897086833086128283),(469,67076518010911),(481,35738289086512),(492,15772344416),(497,104465886920863),(499,963858841547317340),(500,1058462464221552659),(510,216060880781411),(511,887298196832829572),(512,896305396087570564),(513,950348591616016516),(514,124804368744580),(519,1459212463857246212),(520,1459221259950268420),(528,954875284611965060),(529,963876433934688348),(534,1468220762757849094),(535,1468229558850871302),(536,74357719601440902302261449),(541,1035945575865450695),(542,963883583378350214),(543,1035941177416278150),(544,1035945575865442438),(547,129204696391741),(548,8670924583879981834364),(551,1925206),(560,15053020595190753755202),(562,923326993851793540),(564,262471398990104467993576652804),(565,932334193106534532),(568,986377388634980484),(570,119860593524899),(587,66800826099900788803485832),(624,963857188186193952),(631,1076477972109123718),(633,86871083065377),(637,981902380739747986),(644,55531914371117),(647,604181540181999570305777287332),(658,1058472919314129065),(661,8670766913905779458064),(665,74357424264358147099312296),(682,52232909922324),(683,8389509214),(686,20771479616327491572077834781940203566),(688,1008928926440472731),(689,139105066508434),(713,138553499295956),(714,1080973868241920017),(715,9335151485721131761812),(730,1008928926910234782),(732,495447640084226068),(744,1058473467928977508),(748,213861857525859),(750,15436906723),(758,1058473471284535465),(760,4362567711),(763,1062977070777794724),(766,144296340263207871467024375518977994047492),(769,50583374045237),(775,1925216),(776,51681207705638),(779,129204495892533),(782,1071984270166769830),(784,125906229469331),(804,62128715882575),(805,30830486412040401280090116),(820,609126650398519927660924878935),(824,13429734148748914294828),(825,13429788193594314162220),(826,13429788191944442740780),(834,1080994217999302828),(835,1135039063399170220),(843,13503521126143398363182),(848,131957436039342),(849,131407076245678),(863,1157554310877683820),(884,4827785482278566801817606686490711),(900,441404995788070962),(908,2515298598550835422096582739853378),(910,15772229716),(921,138555311210682),(927,68726725247036),(935,1153060608667254972),(937,68725986746399),(959,1751936540138848260),(960,53332153114644),(961,1769950938648330244),(962,1787965337157812228),(963,9187541525778134745284),(964,1751958533056086060),(965,1823994134176776196),(966,3318039),(967,1842008532686258180),(968,7748447747163028619411),(970,4766836722435638193782753079754771),(971,3350793),(975,1080945831702069300),(976,3350807),(978,3350811),(981,3219749),(982,3252517),(984,3350821),(985,3186983),(987,3252519),(988,3285287),(990,3350823),(991,14646976032994075500562),(992,14757656497436332810258),(993,1783483730447679532),(994,1819512527466643500),(995,1842030525603495980),(997,14905230450026009223186),(998,14352044320389790793794),(999,14499618272979467206722),(1000,14794766178158820032578),(1003,123617203242902980055646238),(1004,129202415255684),(1006,3252549),(1007,3318085),(1009,3187015),(1011,3252551),(1012,3318087),(1014,14942340130748496445506),(1015,14942268070955837972498),(1016,14610298737421724516418),(1017,218259904036963),(1018,224307217989731),(1019,99515802632276),(1022,2990417),(1024,222108194734179),(1025,3219821),(1026,53332622876703),(1027,756685010740740136),(1028,1026940575633997924),(1029,109960961769604),(1030,954843394345042004),(1031,864771401797632064),(1033,1134987379439861884),(1038,6510313503),(1039,1080983771162443888),(1041,15053047628335000698926),(1042,963850593599782998),(1043,819735405523927094),(1044,1008886589873487968),(1046,4990047236500344315685013342699654),(1047,1153060604975915181),(1052,1121499673590669445),(1063,9298239956233342033961),(1064,761196308023378055),(1070,711649014467035166),(1082,824251651279978631),(1084,84023517582450822507380754),(1086,1153060607592603709),(1088,8781695141208258961583),(1090,614085967227608355171910992020),(1091,810728206269186100),(1092,8634116662475879710870),(1093,9187550532977523703905),(1095,9445872508951535780027),(1097,9224493560170953719986),(1099,53332488675408),(1101,84326745359715936150102082),(1103,1153058410180968631),(1105,1153027620231053457),(1106,62128917299217),(1108,968378385771577503),(1109,114905475432480),(1112,8523251546599468048471),(1118,486444288650321940),(1131,7084373982552213594176),(1144,454900949786730537),(1156,2150098844208105591415721020260358),(1169,73752887527039391577047177),(1171,1117012568181407864),(1173,887309742778802308),(1174,67),(1175,1116993323036344440),(1176,486444289120182308),(1178,8560329705973257527462),(1180,8560329705973257527465),(1181,1116972980930379896),(1182,6752183933051121475678),(1213,129204495032373),(1229,1153050710176604284),(1235,35738154885151),(1236,53332018855953),(1237,8389378110),(1238,68725315657759),(1239,51682885672982),(1240,68725181653069),(1241,6308913214),(1242,1071984270166614182),(1243,67077793439806),(1244,60477300727830),(1245,51682885394454),(1246,34088551882774),(1247,47832447229983),(1248,50583374045204),(1249,8389361724),(1250,954846142989500446),(1251,7084410014100159316119),(1252,47834460512287),(1253,119859049816219),(1254,8744567407048492089396),(1255,8744711522236567945300),(1256,134702322122872),(1257,1157562001754161216),(1258,1139547611097506012),(1259,9297884160865784561694),(1260,8633945526239057166495),(1261,16711843924),(1262,2039892),(1263,16643981396),(1264,983124),(1265,2039904),(1266,16644841592),(1267,983136),(1268,12080283700),(1269,51682885673030),(1270,13540387581146570522690),(1271,106113677393950),(1272,123158791979092),(1273,15033172052),(1274,786516),(1275,123158791979094),(1276,786518),(1277,15101247574),(1278,1843286),(1279,12885590080),(1280,1153027620231151775),(1281,47834460618772),(1282,12885688384),(1283,10603986974),(1284,8389509182),(1285,129203219996735),(1286,12214501430),(1287,67076518060087),(1288,68725785501751),(1289,9334908288592877338778),(1290,19949268407121976427069444),(1291,135802303979668),(1292,8633945523490613698722),(1293,12080578612),(1294,30240126828564),(1295,35737819283488),(1296,9445818439364976648352),(1297,7382745139),(1298,109961162686516),(1299,136905640345652),(1300,1116974629257904180),(1301,9445872508951536042172),(1302,262470492037476332793191841836),(1303,463909248888660009),(1304,1098995419684708499),(1305,9445818439365111021737),(1306,1107986125593690175),(1307,18777495625973433720823837405930176548),(1308,9335178524913699397813),(1309,9445872513898734166197),(1310,1107989974220185766),(1311,855784545856962695),(1312,869295344739147911),(1313,633901773896676373164203933900),(1314,5192923329947815094563755007525026),(1315,35737684967444),(1316,62129319952446),(1317,1053947328648847525),(1318,13489864790),(1319,16711745622),(1320,983126),(1321,8781695141206178586793),(1322,855784546259771542),(1323,810736450055700532),(1324,954851638131720256),(1325,963858837386477632),(1326,8892375584755768656008),(1327,127554691555464),(1328,954875284611965093),(1329,6308978750),(1330,77380587593335931865440464),(1331,69521019978091384634785926),(1332,6308741171),(1333,1040442026653720711),(1334,1153060608667254963),(1335,16039788606),(1336,8560158544446727987336),(1337,51682885484566),(1338,83021986971678),(1339,968374537145335958),(1340,14429905059),(1341,77380144857947019029061768),(1342,8892235973167320187016),(1343,7382720599),(1344,35738154885152),(1345,32989040254996),(1346,8389492796),(1347,35737819299878),(1348,869298093920936096),(1349,35737819324454),(1350,554661822473859659052858130574),(1351,8560320698775009566884),(1352,74357940935341590908985522),(1353,68723033915428),(1354,53332153090118),(1355,45633759518740),(1356,2271904730338006202848682145497134),(1357,90712930852902),(1358,51681409032214),(1359,3505273226209220026406),(1360,3800466176181140906025),(1361,35737349390367),(1362,53330676416543),(1363,262468981064678267941168398340),(1364,2150190453584585897409895756611588),(1365,5111771407403575510474127448834244),(1366,76171182140357687318487176),(1367,9335106447525834768546),(1368,310770916827136005),(1369,5111761502069798697521240633606277),(1370,32989040255012),(1371,262473514794756239832709087236),(1372,1121496924677243028),(1374,423386199232012307),(1375,76473561146694288360972484),(1376,9335097462319832735908),(1377,1098977826827305021),(1378,34088551882790),(1379,53330676531248),(1380,463926291520200745),(1381,549703412597448901392638066830),(1382,55531042119757),(1383,4990076947966394960892562672631956),(1384,53332488675393),(1385,16845889630),(1386,454892702644117542),(1387,8855301951524280041616),(1388,8389492828),(1389,76473634987712128990462130),(1390,50583239802933),(1391,53332018872373),(1392,486444289657053225),(1393,9445602264932790042685),(1394,563017031214440493),(1395,68725987065921),(1396,508960090515308561),(1397,1153058410315186357),(1398,1153027620096827559),(1399,414377898519330836),(1400,8389402677),(1401,1080989268317282413),(1402,117658348167263),(1403,74357940935341591244529842),(1404,563017029335531597),(1405,81919790981188),(1406,1098981675453816996),(1407,74357940935336641831592114),(1408,8634116660276118233255),(1409,1026930671908069381),(1410,9003042535651304448173),(1411,563009333223923732),(1412,8633945525140149616802),(1413,68725651431484),(1414,563003285440069692),(1415,454893802491289620),(1416,1098977826827509908),(1417,900799097895395409),(1418,9335097462319832473764),(1419,53332622876704),(1420,53332018872340),(1421,81920126525522),(1424,7121298999746992791697),(1425,9224227824150620070042),(1426,53332488675360),(1427,436900844995346453),(1428,954849988931477588),(1430,8560320698775009263749),(1431,8389402684),(1432,604186074354943536044875022504),(1433,563000534983155732),(1434,129204764188806),(1435,68725986803743),(1436,67103426665348848495616135),(1437,963862685744357416),(1438,75566940623001156706558099),(1440,508960088569339945),(1441,53332153114689),(1442,53332153114677),(1443,7674566190327676371077),(1444,9003069581441411481768),(1445,292766964349403167),(1446,62871669684270893737582734),(1447,83016819294246),(1448,46733271146546),(1449,68725181423666),(1450,292764215905927199),(1451,81919790981202),(1452,6510256159),(1453,8389402655),(1454,563017031214735452),(1455,16710811732),(1457,113260906021007),(1458,67626274054214),(1459,67103426624814251081195662),(1460,76171329511625752231428244),(1461,7822131103828367826967),(1462,68725987008577),(1463,138551351550127),(1464,68725986992188),(1466,53332622934033),(1467,68725987065873),(1468,15053034108739421585474),(1469,67077793366063),(1470,9003056068993060806820),(1471,67076048298015),(1472,1121500773102272671),(1473,8389304373),(1474,35738154696735),(1475,35737685065760),(1476,68725315903508),(1477,68725315903541),(1479,633896029395861152452834492561),(1480,46734747664437),(1481,68725181661204),(1482,62870636662092569238446216),(1483,67077793439838),(1484,105565935476894),(1485,1121523316177813670),(1486,1135012672032972972),(1487,563009333827960868),(1488,869298644079460476),(1489,60480052568102),(1490,9003038032051945513128),(1491,1107994922022486151),(1492,99515734925349),(1493,131957435981998),(1494,33551491928950896100589612),(1495,8389304380),(1496,463918595072901142),(1497,1031427681311695017),(1498,495452588557656105),(1499,68726255427661),(1500,62129320009798),(1501,62129655570480),(1502,67627347927110),(1503,633898146528692006745246269599),(1504,67103426624814251550957703),(1505,563017031214735420),(1506,9076870067985174544455),(1507,77380587620358628872519861),(1508,12818817118),(1509,563012082606833700),(1510,1135024764445753439),(1511,262472003526792244406432153644),(1512,9445602264932722991264),(1513,77379886400857008009109649),(1514,77379886400860856299806865),(1515,1130537659506532500),(1516,77380587354613805667205188),(1517,633898146528692006746655572128),(1518,68725181661252),(1519,1040435979809603759),(1520,307042076661112988414421516332),(1521,103366240837765),(1522,9445872513900143747260),(1523,77380476926381189179605116),(1524,1080990368634101844),(1525,77380587620352029118341288),(1526,81922005573714),(1527,9076843046387410083975),(1528,5213094309532466471032427897823368),(1529,47834460315670),(1530,124807187701924),(1531,124806717800596),(1532,130303671771268),(1533,77380144848943669407244448),(1534,73752924623199418436657316),(1535,633898146528692003997742284960),(1536,77380329122715877623849120),(1537,1040432131183132807),(1538,1135007721545760853),(1539,9445818439364506919072),(1540,62871559003799854343397511),(1541,4990076947966727011303534261092500),(1542,125906229543045),(1543,1108016912255041711),(1544,1107986125795221654),(1545,626473528607483721824894992534),(1546,1040435979809628310),(1547,100616455241791),(1548,100615380787239),(1549,4362510367),(1550,74357940935336641697374386),(1551,8389304385),(1552,8191178623676855869590),(1553,8302034732903633772694),(1554,9445602261084432236694),(1555,56631627399206),(1556,7859258839086304477309),(1557,626471412470813042770552012880),(1558,68725315739679),(1559,12684599381),(1560,8892344050210917433480),(1561,532369531816794499237045960839),(1562,633896030576466281221019943071),(1563,1121500773102297223),(1564,15100969012),(1565,9335106449725394895010),(1566,869295344537821334),(1567,9297978755151536250903),(1568,9261364533069014925476),(1569,77380587570812985120686244),(1570,1121499673590669476),(1571,1121500773102297238),(1572,1153058409375260853),(1573,2048766033420227578026672261546020),(1574,1080990366486618164),(1575,77380587534779238151790760),(1576,9334876759545986842757),(1578,454896551270432809),(1579,633896029395852146353091379345),(1580,9445602261084499468448),(1581,66498779337639292866560134),(1582,9003002017000365129797),(1583,553998283530739753),(1585,7047444454062500708488),(1586,1098981675319574661),(1587,5192923326925279062997258722361504),(1588,6678284360167790911556),(1589,5192923331761462141452026243301538),(1590,9334921796642577686697),(1591,8633945523490613641361),(1592,869298093987987519),(1593,508963389520142377),(1594,6510305342),(1595,123314603042287727034376258),(1596,9335151509363249086643),(1597,495452590638030889),(1598,508942496047636512),(1599,7584178224),(1600,123314344747336099095494722),(1601,7121280982050014674960),(1602,8634058124478226407589),(1603,34088551628819),(1604,968380035039142047),(1605,53332421550148),(1606,6510305312),(1607,53332421550112),(1608,4501496501875354673202),(1609,9445872510600199241915),(1610,62871780364728738858016908),(1611,123314603042287726430273568),(1612,1026918033095172228),(1613,108313439215748),(1614,1067478469435760805),(1615,60479649619999),(1616,60479649538079),(1617,981897982156210240),(1618,626471412470813042769478156367),(1619,3691388975),(1620,247725470047715335),(1622,96114140846670166331080734),(1623,7121289989798958989471),(1624,508960089911697440),(1625,15053092659383337893938),(1626,16912310332),(1627,4612194980717128228900),(1628,8389484636),(1629,68725651284027),(1630,8389361723),(1631,68727060865116),(1632,8187682863),(1633,6308634671),(1634,876606),(1635,307042983687519092713074475052),(1636,307042983687532610109160570929),(1637,486444287844851717),(1639,277330608654923736974124138512),(1640,3959873574),(1641,3099395315889445421062),(1642,1098981675453816980),(1643,7181475876),(1645,30239858483222),(1646,247725470584791078),(1647,68725651152941),(1648,30225949706249592599789572),(1649,56631425687559),(1650,76473560971027511392895124),(1651,59380540940324),(1652,463924644199129120),(1653,1139516820879220884),(1654,1459212464192790532),(1655,59380540940356),(1656,1139516820879220900),(1657,9482446177196128600118),(1658,55531578957860),(1659,77380587498732848476881044),(1660,876638),(1661,6308741179),(1662,6308765755),(1663,3431436709216217350150),(1664,454917444675936324),(1666,56631627014151),(1667,67076518191183),(1668,77380587593332631719485585),(1669,108312969494662),(1670,549495786166698034),(1671,1139547611433148585),(1672,53332488224799),(1673,968378385771700374),(1674,12818792542),(1675,90716957876292),(1676,12684599388),(1677,77380144848943668064821359),(1678,7181475908),(1679,7382483003),(1680,7382851646),(1681,2271899778577775274351287710793789),(1682,12064648055249806393410),(1683,14905446628855839596585),(1684,74357830281905344559374511),(1685,981902380337037398),(1686,1116979577396068449),(1687,2150168177918171692144604718940204),(1688,70729207927946364633497759),(1689,9335151509363249086651),(1690,16040018014),(1691,136902083264576),(1692,75264044833085625088704680),(1693,1153060606586691772),(1694,995412079304810661),(1695,14942340134597927993410),(1697,563003286044188704),(1698,8892384591956164354210),(1699,134153036538019),(1700,9445633791779783557136),(1701,77379074744117759553290256),(1702,609136625549358428175966994566),(1704,62870636662092569238446220),(1705,72845455265533977341075596),(1706,131957436063918),(1707,1468220762757849127),(1709,56631426162767),(1710,9076653868811560542377),(1711,563017030878896181),(1712,1886474563802689492889026859032582),(1713,53332622876737),(1714,104465886920727),(1715,515044718053547161498277707908),(1716,76472859994752709356159124),(1717,76473782561672966145056988),(1718,76473782561672965675294940),(1719,9445872513900143747292),(1720,633901773306150847883991318687),(1721,76473450475217251263070368),(1723,131404995559591),(1724,508960090381090833),(1725,423386199433338911),(1726,1139547611097129129),(1727,33539064520742),(1728,73752887527039391577047172),(1729,9113515823514512384134),(1730,1468234508263809030),(1731,18777495608639855208526839753340338220),(1732,959370086871089300),(1733,73753367372096930460377261),(1735,1153058410180968679),(1736,1153058410181042407),(1737,436896997979717663),(1738,9003074085041173471396),(1739,1139547611433148645),(1740,1121526065091354820),(1741,3691814546196360548097185681571974),(1742,9187519006128649724039),(1744,1121527164602982497),(1745,1153058410180960485),(1746,67077793366095),(1747,579414276066963901515499298961),(1748,604185468453016533304583037105),(1749,69520245214845237038596230),(1750,563000535318634528),(1751,53332622811168),(1752,35737819299862),(1753,262470492037476332793527459884),(1754,69521499588933697965695072),(1756,15089819494550180372486),(1757,73752924596187168735658117),(1758,508960090515300369),(1759,12684599393),(1760,53332488675359),(1761,47834460618805),(1762,53330676514871),(1763,76473450434700800018350225),(1764,68009715161149554038136982),(1765,1031427680908943508),(1766,6510272579),(1767,5839020054),(1769,981890832444645522),(1770,761195758267564177),(1771,292768063391268881),(1772,1121499673456427156),(1773,436884901674221599),(1774,76473561187228334476247204),(1775,4949482416688578056024804088381572),(1776,1058472921394749641),(1777,563003285574262839),(1778,68725651284021),(1779,35737685082132),(1780,9445872508950931742893),(1781,68723168157716),(1782,121506840191070),(1783,114905475432540),(1785,77380144848956864553558185),(1786,9003056070092773687460),(1787,35738154885168),(1788,35737819324438),(1789,1135039063399170237),(1790,9335097462319832506541),(1791,6308945987),(1792,53330676531260),(1793,9445746397716004733009),(1795,1925333),(1796,9335137994716412084412),(1798,91816133935174),(1799,1139547611433148648),(1800,1040432131183288470),(1801,117110136520868),(1803,98410317651988),(1804,1139527816666603701),(1805,1139547611433148647),(1806,1031424932129833108),(1807,1044935730206638215),(1808,1031424932129874068),(1809,981901280825409620),(1810,116560313360519),(1811,131957436039345),(1813,47832447107091),(1814,1040435979809603750),(1815,47834460635158),(1817,10773348927599706152964),(1818,1044935730676441223),(1820,88859848212345678522023942),(1821,1040457421293019305),(1822,136905304703060),(1823,549711270947254738863902572686),(1824,423386197889835030),(1825,15034130528),(1826,927845989125062799),(1827,614085967227608350223437562001),(1828,252559716987521837668862312452),(1829,563000534513369133),(1830,391858251249369095),(1831,1468229559052197894),(1832,436896996973273110),(1834,53332153114646),(1835,4612122915425703436319),(1836,262463237744553761983627837444),(1837,7895918101014799630368),(1838,152464114477142015958780054190553332850734),(1839,74357719601440899416244374),(1840,9076870067985376010409),(1841,9076667379610442653865),(1842,8412679160296561352741),(1844,17614096576439607659654618920056406020),(1845,1193490186344906756),(1846,2028404386586195586886435954900998),(1847,60478978646078),(1848,60479649800254),(1849,1008926177124515936),(1850,262470492037476332790507159556),(1851,122105418783588137889505312),(1852,633901773675279406685503455420),(1853,454892702778335252),(1854,1044931881915957381),(1855,67077793480783),(1856,13503521126143398363185),(1857,46733606690866),(1858,68727060881470),(1863,463904850171043881),(1866,1071983720276615337),(1867,9445791415012325826645),(1868,963857190065283134),(1869,7121303500594418032727),(1870,68725987008574),(1871,105011749855319),(1873,963883583378350217),(1875,1108003718115508390),(1876,262474119257666047147430658054),(1877,9445872513899807867061),(1878,81922005590101),(1880,53332488618001),(1881,1058445428234625111),(1882,2040043),(1883,132506923639013)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2675390,get4 s2675390 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2675390 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2444d9839902e5 0x11040308a95002e 0x2a94436806d084a 0x95c4b685b30b42) (w 0xb8c151847308de 0x1741158253049a 0x183c2db80731232 0xbe4223406d8a6e)) (q (w 0x252a0dcc0731232 0x39ac034406d80da 0x10ac07e8bb08457 0x105e3d687c285c7) (w 0x2402220c1130675 0xe9c1d1886d1152 0x109451744478732 0x232c48c805d131e))) (q (q (w 0x1bac18b445580e6 0x1b8418b48a98db6 0x6bc454852d05d6 0x3a3c10c836511ce) (w 0xa8c22a8df7150e 0x7a403989190746 0x1744c780ad1196 0x11542cc861088ab)) (q (w 0x263c05688cb03d2 0x1cc48c83a300ba 0x2a941ec40ad821a 0xf6603989190546) (w 0x2b61ec80ad10d9 0x197c1b2837717cd 0x4741e243d98cb2 0xf3c0dc8341067a)))) (q (q (q (w 0xa8c12b8253088e 0x240438b80731232 0x53c4e040ad815a 0xc6406780e912ba) (w 0xa8c1ea83cf06ca 0x2b44b680731232 0xd041cc86db0373 0x42c50544478676)) (q (w 0x1cc48c86db0372 0x271c19e4455888e 0x95c129844708aa 0xe641e1444780e6) (w 0x246422388e70546 0xe9c1e743c380e6 0xa8c085886d06ea 0xd1222ac0731232))) (q (q (w 0x111c47384550786 0xf6460b83ce8787 0x1af422a83c30db6 0x1b422388e70546) (w 0x35921e1c0731232 0x29c0b0852b0732 0xf0c4cc82e905ca 0x25b40398253049a)) (q (w 0x5844b643c3815a 0xba405382e5015a 0x586039824d04a6 0x239c0dc805f1bed) (w 0x24041d182a30c2e 0x17e03989190786 0xe8c5178a9f0c21 0x3adc4c341b983d2))))) (q (q (q (q (w 0x239c1ec8307036e 0x1af40dc890105f2 0x94c12688cb05ca 0x246402e898f00da) (w 0xbac056896d00e6 0x252a02fc05f0dc6 0x17e036805f0c8a 0xe8c2958d651201)) (q (w 0xba40b080a70732 0x94c126805f1332 0x2b44b680731232 0x154112820c80bf) (w 0x89c11185f480db 0x2b602f865d0cb2 0x934113863905c9 0x58602f807304a6))) (q (q (w 0x2ada112c5751bc9 0x1c94670860d0852 0xb406a84810d9a 0x2ccc586873d0e86) (w 0x784499864f06ee 0x177c02e898f00be 0x25742ba80731232 0x17d2126c60f1c0e)) (q (w 0x174438588cb1536 0x784151865d0cb2 0x2d22172c5df00be 0x9344cf8703015a) (w 0x252c0b082e511ce 0x266474b82de815b 0x257415186b50d7e 0x58625d860f1c0e)))) (q (q (q (w 0x193c663868d1459 0x28c1eb424d9266 0x183c5d182a312f6 0x263c0f080731232) (w 0x17c056898700ba 0x7841518ad51196 0x28e056898700be 0x1cc48c81850c1d)) (q (w 0x159c2ba824c85bf 0xf542e385090692 0x115c25d82df07ae 0x17ac24084071296) (w 0x94c03682a319ce 0x128c2eb8e0712ba 0x183c61384251746 0x2b44c380731232))) (q (q (w 0x89c0f0805d131e 0x58422b424d80be 0x94c03684070bca 0x2b44c38c27084a) (w 0x89c0f0805d131e 0x14dc4b6406d80be 0x381c4ae806d1406 0x239c18a80cf049a)) (q (w 0x252c02f82230146 0xd940c283d680db 0x246430782a300da 0x61448c406d80e6) (w 0x1d642e140a380e6 0xa2c1a487c71902 0x6cc05183d707aa 0x193c03688cb0432)))))) (q (q (q (q (q (w 0x381c4ae82a31266 0x183c6138ba30946 0x2b44c380731232 0x17c0f0805d131e) (w 0x17e0d7830c80bb 0x267a036c2bb079d 0xfc0ed407395e2 0x17ac0e185e68147)) (q (w 0x66c077851c815b 0x58617c8715067e 0x66e2d286930eb5 0x8720e1c7891021) (w 0xabc11042238c0e 0x10ac61342278366 0xac2f5424d83d6 0xb961ce8d1e85bf))) (q (q (w 0xba624e868f0d65 0xf0e3e181e70f09 0xf664c784250a49 0x18d419d80610879) (w 0x11bc2f681fd0a4a 0x111e3918b968853 0x1ed222acba10891 0xe641e84525848a)) (q (w 0x1ce423d86ae8a57 0x14940f8447b8cce 0x159e6df83ec8a4b 0x17461d2839d0f89) (w 0x5c22f6c3bb07e5 0x2ef44db461796c6 0x3ec54e465d8d16 0x2cd46ea820c8d7b)))) (q (q (q (w 0x5c438a8bc116c6 0x95c12983430676 0x95e085847308de 0x38ba0a1c14302d5) (w 0x139457c46bf9a0a 0x25ee0a683d092db 0x3aaa4dbc4a308c1 0x28446fb899f06ca)) (q (w 0x2ea4e3c6590cbe 0x95a05dc60f0a82 0xf5442483990316 0x24040c2860f15d2) (w 0x1df4552886d138e 0x183c2db83c90576 0x112212bc6a51d6a 0x112639a838f1c32))) (q (q (w 0x267c3bb8e9b0acd 0x183c2db805d0892 0x349472745679d6a 0x130425e81e7152a) (w 0x18444d98a4918ea 0xfac2b283990b82 0x197c383838f0ea2 0x17449986590c9e)) (q (w 0x4ec436818d0b42 0x36fc1fa465f8c1e 0x3ad402e899f0eee 0x63432f860f0b6e) (w 0x159c480813b10da 0x16cc35282571232 0x144c239846f0b6e 0x252a12bc60f0b42))))) (q (q (q (q (w 0x1b6c29940bb8176 0x3acc6df816119aa 0xbe4224899f1d36 0x58630785a104a6) (w 0x1744d58dbf18e1 0x1dac4cd44498c1e 0x21b40c68449133e 0x24640b089010276)) (q (w 0x232c12b89990176 0x350a0b0c60f0b42 0x183c2d0844902ea 0x2464090895d08aa) (w 0x16dc12981610176 0x1b3430541618c1e 0x263c12bc68b172e 0x144c1f1842903c2))) (q (q (w 0x2a52214c60f0b42 0xe644d98a4907b2 0xf6630785a10852 0xcfa214c49f1459) (w 0x16c10687151396 0x42c0b8816d0676 0x63423982530776 0x146f083e884a7)) (q (w 0xac0db81b1130e 0x24cc3278a83060e 0x6d400243e985da 0x52c50e8b0f0f2a) (w 0xe6417689330c9e 0x1712224c3ad0752 0x1f1c2248455992e 0x1684499864f06fe)))) (q (q (q (w 0xea40b088e70c1e 0x7a47154449875a 0x6dc0d8898f000a 0x2a0c18383e90056) (w 0xfa617689330c9e 0x79c27680231cb1 0xcbc28e87d906fe 0x112407781030212)) (q (w 0x183c2d089330c9e 0xbb405d8919031a 0xeb41d4816111ce 0xea41f4894a8893) (w 0x1dac03943e9875a 0xd9422483f11332 0x183c02e839907d2 0x24640c6816111ce))) (q (q (w 0x6dc51b40738176 0x18bc3148999130e 0x2a0a1f4c9330c9e 0xfa44a54449829a) (w 0x263c21284a30c3a 0x78c54a86cd0e56 0x31d43af8e8f03c2 0x1cc56289b30ec2)) (q (w 0x16cc32d82531202 0x144c239846f0b6e 0x584473860f0b42 0x1ce46580bb1232) (w 0x15040bc8b1712b9 0x1c72129c86d0c1e 0x1dac4cf89c30aea 0x1741f583f306ca))))))) (q (q (q (q (q (q (w 0x94c4a543e98c1e 0x1cc129c60f0b42 0x26641f4894a80e7 0xf660c683bb07b2) (w 0x2a0c2a080db12b9 0xfa602e83eb06ca 0x7844c78635046d 0xfa41cc8ac51492)) (q (w 0x185a1f4c08100ba 0xcbc26d839901de 0x19140f086c5158a 0x2041f4899914fa) (w 0x17432c846f0cb6 0x24044a582ed031a 0x11bc2db85b307b2 0x183c2d0851308e6))) (q (q (w 0x2464039816111ce 0x2da02ec2530176 0x168c35e407380fa 0x17602e844e8177) (w 0x21e40b0c00d0f39 0xf661d18e8e84a7 0x2b7a0c3c1871bad 0x1aca1f4ce830dae)) (q (w 0x53c1e7444f8946 0x14410f446f87aa 0x1742239c42f0096 0x2f3a2b3c3d706f2) (w 0x1acc3588acd0cca 0x31fc1ce83a50eb2 0x11cc727844e8c1f 0x146c027878f0fd6)))) (q (q (q (w 0xf3a227c4e5135e 0xaec30bc3d50296 0x26bc07a844e8c9f 0x3f43c7444f925a) (w 0xd3c1a583ce8cb3 0x3404280465b8f96 0x1f0436c465f8812 0x155a332c6570486)) (q (w 0x10ac35f46bd8946 0x159e2b383d48d7f 0x347a38ece4f0a35 0x1e562e885ab1d02) (w 0x195433247c18f86 0x349c15d87948fb3 0x212656685c68f2b 0x39d2436c4090a01))) (q (q (w 0x7a463d8e2b0ca6 0x239e1a787ca9197 0x21cc38a83bb0685 0x24064ca8907123e) (w 0x874110828103e5 0x24ce028821c9233 0x313a4a5c5e515b1 0x1f2a4aec38f0eda)) (q (w 0x1d6a11fc1c7047e 0x1cea4c3c7510e42 0x8ec0f9498f8e4e 0x246471981c7043e) (w 0xfd43b688649333 0x21ca4cdc38f195e 0x1d724cfc907187a 0x271e10e872b0c0e))))) (q (q (q (q (w 0x1ebc7198d27079a 0x98c3ab83ce9397 0x196c30281c70db2 0x1ebc4e5821f0442) (w 0x71e250878b0c96 0xf44300834b0db1 0x349c2e8872b1a3e 0x79c325434b855e)) (q (w 0x373c1d181b90662 0x196e272851f0942 0x272e10e8e33043d 0x159a501c02719c1) (w 0x284667e8a0b9a4e 0x1d82523c1b7148d 0x181c48c4a9b8c0e 0x33e42518a2c953b))) (q (q (w 0x28b254fc3f90aae 0xabc3ca4aa5884e 0x2aee3c587ca8f2b 0x16ac391896d08c1) (w 0x1ef454e4b0d8b52 0x8741fc84610e32 0x2a762518c2a8e33 0x2c761b981bd0619)) (q (w 0x1d7c3b08553136d 0x2a7a4dbc78b0ba2 0x2a7e2ab89ab0516 0x1a41e782270ba1) (w 0x349c5088181029e 0x24b423087ed0f2e 0x15144a3422799fa 0x2c7e17c833f0e2a)))) (q (q (q (w 0x2c7c595c54511e5 0x23e460a8976963f 0x39bc1cc83a3163e 0x281411384a3084e) (w 0x146c027847f01de 0x89e20689af09ca 0x1f9c0608d0d085d 0x128c23087f10f1e)) (q (w 0x2c7e02785570e46 0x89c599cc3911bd 0x139428285030ade 0x2cd606f8828844f) (w 0x15144a84b3f840e 0x36d25b0c95d1693 0x24f62ff893d0d16 0x1c541a08c65167d))) (q (q (w 0x361a59fc2f919aa 0xacc3e2845b0752 0x113c3c5864b1986 0x25dc59f88f901ea) (w 0x313c3b5897d127a 0x2d844c08707071e 0x146c02780ef125a 0x10342ef89af09ca)) (q (w 0x15b458f444f9666 0x24b4113844f127b 0x11fc2b2851b135e 0x1394282840d0a06) (w 0x1994465864a844f 0x195436c80c1001a 0x89c32b845d08be 0x141423f892d081a)))))) (q (q (q (q (q (w 0x139428d804f0a06 0x180436c4227935e 0x116c2a98a7f085e 0x26640c08068889f) (w 0x113c55b84271422 0x1ecc3f187b10f2e 0x3043ed87e10fbe 0x11fc4968ce10822)) (q (w 0x1b2a22ec51b009e 0x117222fc6770c72 0x11fc4968ce101ea 0x26bc502851b009e) (w 0x2a6c48a445d89ca 0xcec1a083990e2a 0x1872332c1e105f2 0x7a448a862914de))) (q (q (w 0x242c33288ef0652 0x109407788d51226 0x19960f084e50a36 0x1efc0f9844f1549) (w 0x113e12287b50f86 0xe8c0dc8d850ec1 0xabc69387e9089e 0x874140866519fa)) (q (w 0xc013802f0442 0x13c23f892d08ba 0x113e4d784e50a36 0x10bc36c87e91001) (w 0x338222dc45b0aa6 0x117650181e91562 0x1394281844f0a09 0x18144e5444f844e)))) (q (q (q (w 0x154c3f086d90f62 0x338455b84110182 0x241a332c04f08fe 0xfd41c78ba1184a) (w 0x1db43ba89a28f2f 0x28aa3cbc1990f2e 0x26044be838f0ed6 0x131a3cbc79712ea)) (q (w 0x131e1108719057a 0x131c38cc7971665 0x181c53f87cd0ff2 0xbc110821d0546) (w 0x11fc2b280ef0cca 0x146c21389af009e 0x180453f466589ca 0x2adc06085530db2))) (q (q (w 0x109c33280271406 0x139428d804f08fe 0x1ec44cc4553935e 0x10443ed87e10f66) (w 0xacc33a86ae8ccb 0x10bc72784a30e32 0x1ed43dd88030fd2 0xbc11089190546)) (q (w 0x11fc2b280ef0cca 0x2cfc4bb4665809e 0x28e4383838f11f2 0x1c8459983c91202) (w 0x3cc3ed85d90db2 0x9c50184110182 0x159407785530cca 0x139428d804f08fe))))) (q (q (q (q (w 0x128c7374553935e 0xca4193845b1d52 0x280c670802f043a 0x11fc02780f508ba) (w 0x26bc272851b0aa6 0xe3c3b683f488b7 0x116e496845a88bb 0x1f9c0178223085d)) (q (w 0x155c25187f1156e 0x26bc272851b009e 0x116c2b6847f125a 0x9c35e8ab68447) (w 0x113c22d856d0446 0x140c282847f125a 0x88e11384e50a36 0x292a113c2bb18fd))) (q (q (w 0x113e18b83ef0e5e 0x26da111ccf90445 0x794516445b8f1e 0x15dc1114553884e) (w 0x2922111c4e50a06 0x304a2ecc2571832 0x81c30f466580ba 0x1d3456983ee8d7b)) (q (w 0x1c8468a833e8e33 0x6a412c47978dca 0xcfc1a083b50772 0x198468b47b180ba) (w 0x11a23d9c74f19ee 0x126c54e446981b2 0x9401582208f7f 0x1d8425184688fc3)))) (q (q (q (w 0x13c05e892d0746 0x33e44d784e50a36 0x24641d38a9a8fc7 0x1f0c3c687b701fe) (w 0x87415282af1a4e 0x2f4012802b0fc2 0x5445c2478d809e 0x1f8c3c68a15029a)) (q (w 0x24b45028cf919fa 0x146c0278223017a 0x1b623fcc9af09ca 0x20aa32ac6570caa) (w 0x1aba401c18f032e 0x11a4330849b0946 0x1dac32a875112fa 0x2f6417586f10eda))) (q (q (w 0x24b4383838f0632 0x146c27f8565019e 0x2d244c0499989ca 0x13c2c18999136f) (w 0x26bc3fc80bd0a36 0x1fe6181822309ca 0x28144ccc1771421 0x1e2c18187d9142a)) (q (w 0x24b428d804f001a 0xe8c69386169423 0x28445028cf919fa 0x140401680bd0f16) (w 0x146c027892d0ff2 0xc0c11189af09ca 0x29be14587c29423 0x155c4d58cbd070a)))))))) (q (q (q (q (q (q (q (w 0x351c18f4a9b975e 0x1c1c47c81990eda 0x1f0a54ecceb071e 0x66422e42a7854e) (w 0x152c0388828954b 0x6340ce813103a6 0xc546a38aa510ca 0x1c1c1c7831905fa)) (q (w 0x6644bb4ab180ba 0x19c0f486230262 0x88410c8293051a 0x35141358c6f05ce) (w 0x1bd417d8ab10546 0xc5418c81af0dd6 0xe3c54e8d7b1a8e 0x144c27e871b0e0e))) (q (q (w 0x3bc1818223019e 0x139428d8425135e 0x2542558c05d1422 0x84c48c86070aae) (w 0x179456c89508427 0x19c109821d1396 0x3bc0cc81310a8a 0x139428d804f0a02)) (q (w 0x337c5374213935e 0x29be2ab89ab197a 0x2542109c2131302 0x6bc18a8365175e) (w 0x4c42a280670442 0x2602569c0ef0332 0x84c5698a9b9536 0x1ed400683030fb2)))) (q (q (q (w 0x1e143c587af0f06 0x26bc272851b009e 0x29bc4a84213925a 0x139428d804f0f0a) (w 0x2b644ce47d9935e 0xca44d54a6f8ca2 0x19c3ec8951043e 0x3bc0cc81310a8a)) (q (w 0x29bc54d8a6f135e 0x1e145088ab10426 0x140428d802d009e 0x24b427289af017a) (w 0x1fe41818223019e 0x6c41b9830c8427 0x8841e58a688fb3 0x9c017830b061a))) (q (q (w 0x116c1788e828797 0x141423f87d90796 0x11fc1e5845a8ff3 0x26621e5c5050fb2) (w 0x24b43c68a150f16 0x116e67e80bd009e 0x128c3c6c02d0c95 0x6e43f187610a02)) (q (w 0x235405e845b0746 0x84c496822311ca 0x26bc272851b009e 0x6c412f830c88b7) (w 0xeae39583aa8fc7 0x26663f18cc30f85 0x1d7c251872908c1 0x14245014a118ec2))))) (q (q (q (q (w 0xc2c18682210daa 0x28441d887c30362 0x141423f83ab1332 0x13c3c787850a06) (w 0x28544d784e50a36 0x139428d804f125a 0x266667c8509935e 0x109c3458a7f156d)) (q (w 0x22241e08d309537 0x24542ed85fb0d06 0x1c0c704891b1536 0x220c477885b1226) (w 0xd94741805d080e 0xc2c18481af036e 0x24b44cc82f101e6 0x33e44d7851b01de))) (q (q (w 0x140c282847f0aca 0x6dc670499989ca 0x146c02780f5143a 0x140c282847f135e) (w 0x1fe44884ab189ca 0x13c4968ab11332 0x140c67c89af0a36 0x2e5c48c47f989ca)) (q (w 0x38243e1891b0f6e 0xbbc1b2825f0502 0x87448889130da2 0x2874185830d0442) (w 0x6d420680270796 0x14142b287f90006 0x146c027892d0a06 0x36c67c89af09ca)))) (q (q (q (w 0x84c59943cb88b6 0xc3413386728427 0x2ac222dc1b7117a 0x2f6a3fcca1d036a) (w 0x17447d8989113a 0x1b9437887b09333 0x3824341874d1206 0x1d3c0cc89990e06)) (q (w 0xeec1f749998eda 0x2b4e47d88671563 0x1d7c3f983490f85 0x1d3439086d916f6) (w 0x266454d8ad30e06 0xc240db81b106ca 0x142417880f30616 0x146c4d780ef125a))) (q (q (w 0x141423f85650eda 0x66467c84e50a06 0x1ed45cb81f295a7 0x97c14082451332) (w 0x87436882ef06ca 0x9c185830d0442 0x33e456981b5081a 0x26bc28d804f01de)) (q (w 0x139428185650a0a 0x2622122c92d0ff2 0x17447d889d1ae6 0x266634887608f6b) (w 0x2ae11080ab0455 0x17f2569c3a919f5 0x91258fc2ed0362 0x91610983cb01b6)))))) (q (q (q (q (q (w 0x103418582f10a11 0x2cfe2728505036e 0x176c44486830bf5 0x35cc4be8a9b12ee) (w 0x3cc432818d0776 0x24b40d781b50a12 0x226428d89af01de 0x140c282847f080e)) (q (w 0x25d438188f909ca 0x2a6e02e8979167e 0x280c10e8c1914d1 0x2cfc54d830b05e2) (w 0x13c077892d11f2 0x11fc4bc89af0a36 0x1fe427285030a0a 0x6dc58f4a03925a))) (q (q (w 0x91406d8a029537 0x2a7a122c3cb0426 0x2d241b7c56d06de 0x11fc28d82f10612) (w 0xf2e27285030a0a 0x280e32985571339 0x1edc48c856f0aa5 0xbbc14087e30f86)) (q (w 0x9c185821d0442 0x26bc28d804f036a 0x1394281850508fe 0xf2c1b789808aa7) (w 0xbc418583090362 0x141423f85530a12 0x139428d892d0a06 0x15b42ac436f9406)))) (q (q (q (w 0x2be40b184a30fe2 0x26dc39189ab0aae 0x37406a8785142a 0x146c027892d06de) (w 0xdbe50189af09ca 0x1fe21e5c09100c9 0x914109836f01b6 0x5e450a4213925a)) (q (w 0x2f44968b1701b2 0x239c25187ec848b 0x33e43688a690eb6 0x146c027824486df) (w 0x1322122c9af09ca 0x11e46708e4f18e6 0x14042e081830936 0x15dc58b87eb0ffe))) (q (q (w 0x146c027892d0f1e 0x9144d780bd09ca 0xacc4108e808a13 0x128c39587c70fda) (w 0x15cc3b0875f1422 0x322c661832903d2 0xac3f0821d0a02 0x9142848025005a)) (q (w 0x146c4d7892d0446 0x88e1098cf909ca 0xd2639583490ebd 0x84c2728adf0445) (w 0x88e40086d88427 0x142615982a90f85 0x17da153c2b1054d 0x8722a9c6770c72))))) (q (q (q (q (w 0x1f0c15382810456 0x1d023f1c92d0f0a 0x28723fcc72706e2 0x2aa3ffc0dd036a) (w 0x6240ab40ab925a 0x1ed63da89129407 0x154e48585531235 0x349a54fcba10629)) (q (w 0x17c6214af985de 0x38243b4805f86ca 0x17c5154b1f8cee 0x12c499405f8cee) (w 0x134023821c9267 0xf3a499c9330a3e 0x17441ba8e8315f2 0x2c7c4ce4af98fda))) (q (q (w 0x2be44bc8985132e 0x1f642b2840708fe 0x139406d85030a0a 0x16ac2d485a1125a) (w 0x33d44364b1f8426 0x3543c7886d88c2 0x291c66b893301ba 0x16a42d58b1f036e)) (q (w 0x291e109892d09ca 0x1ed44ba81991225 0x1dac48847b580be 0x1ed63da8b1f8ed2) (w 0x21bc4f7876d1ae1 0x22b44be891b1206 0x5c23dac05d0f6a 0x42c26e84cf1c8a)))) (q (q (q (w 0x21cc3ba85d30776 0x241c4d1898113ae 0x159420387b5123e 0x16bc06d85030a0a) (w 0x133e2cc84e50b42 0xbc422d87851029 0x14141858cf5081a 0x21b22e9c1b70a06)) (q (w 0x174c6dc85a90b56 0x133c0db8cd71266 0x84c49684e5148e 0x1f6423f8af8899f) (w 0x89c28185050aaa 0x1ad2174c2bb05d2 0x174e55b84790902 0x24b427280db05d1))) (q (q (w 0xcf2174c4cf0426 0x28123dac1ab0352 0x16bc50347d98b42 0x6a461d48158b42) (w 0x42c1f78c250676 0x16844f788150776 0x380a40ac05d0b5e 0x194c4bc86af13de)) (q (w 0x2cac47c486d8ca2 0x16843ec8815148f 0x6c41bf830c902b 0xcfc3418c7895f3) (w 0x83461d87151112 0xcec0b8805b052e 0x27bc38183bb0216 0x23e44ba889910ca))))))) (q (q (q (q (q (q (w 0x159440a87d90eda 0xba42cc84e50a06 0x17410985af0b42 0x9c41f5481581b6) (w 0xc2420383650bf6 0x213c10f42718a0a 0x33c098806700ea 0xc0440981d704e2)) (q (w 0x222419f82eb0dc6 0xa5c10685db0e2a 0xcec0b881e100b6 0x2f3460289d70776) (w 0x205448f898d120e 0x144c17485a10b5e 0x1a94109859909ca 0x1e3a138c05d099e))) (q (q (w 0xc2c2068b7905e2 0x6dc2818505117a 0x16b450a851e85d3 0xba420682f10942) (w 0x24b427285050616 0x6dc49980db036e 0x9c610984e504e2 0x52454d80f50185)) (q (w 0x393432a87ff06da 0x139428182ed0612 0x7a432540c3943a 0x1d5c6594149865e) (w 0xba6197832d03d2 0x24b413880db0185 0x52628c81488187 0x30a138c5531225)))) (q (q (q (w 0x3fc28f40c39716 0x1eec4e38918899f 0x16bc267892d0fda 0x239c49687cf0f36) (w 0xc01780270f96 0x1fb43e687db0822 0x141423f8555125a 0x2462267c4e50a06)) (q (w 0x1e7401780270f72 0x182406080ff142a 0x128425285ad0a3e 0x141436a892d099e) (w 0x1ebc11f40c189ca 0x8fc3ef8410847f 0x30400380011266 0x1394281850508fe))) (q (q (w 0x244467888de8183 0x84a11fc98111f2 0x30410944cf8b42 0x42c43540c18186) (w 0xe4c3a485af0cca 0x229c70486770ed2 0x16bc43645538e0e 0x265c11389170eda)) (q (w 0x15942bb89790aa6 0x23fc2cc84e50a06 0x84c4728985133a 0xf5a060c0c10186) (w 0x23a22d6c2b90302 0x159a3cec8df0ed2 0x347a2b3c2b90302 0xabc69386070ba2))))) (q (q (q (q (w 0x2464110821d0a3e 0xc017802701fe 0x1a2c11147b98f76 0x1ee455b42238eaa) (w 0x16ac3f687cf0f36 0x30432a892d0b5e 0x141423f82130aaa 0x1eba3aac4e50a06)) (q (w 0x1344e584110fbe 0x4250851f008e 0xcfa023c001156e 0xeec0858a6d0dca) (w 0x23a43ce87031ad6 0x234c4e6885711aa 0x38223cec8df11c2 0x23e448188ef071e))) (q (q (w 0x11fc55b47b991f6 0x1554281892d0caa 0x266a3efc4e50a0a 0x28143ce87b913de) (w 0x88428f82a3098e 0xc017802701fe 0x16bc3fd879b0fbe 0x195423f80470f9e)) (q (w 0x15542818565125a 0x360a001c4e50a0a 0x267c1a184c780b6 0x275c1dd810b02e2) (w 0x23b44838873123e 0x1d542cc85af0006 0x1554281847f008e 0x30c06086550a0a)))) (q (q (q (w 0x16ac272892d0426 0xe10985a10426 0x25e4060c553132d 0x5440a683d68aa7) (w 0x1f8449685d28eab 0x174c3aa85008ba7 0x24b455b45d38576 0x6bc4994755805a)) (q (w 0x261405f8abb1c3a 0x33c49682430caa 0x71c1a582208487 0x159c28f8069085e) (w 0x1e2c50a87930fca 0x6bc499877f0f06 0x33c496831b01a6 0x90c17c85ab0b5e))) (q (q (w 0x291c016870709ca 0x71e2a2894c80d3 0x90e47c87691205 0x24cc1a5c0d308d1) (w 0x33c272831b035e 0x1e4e49682f90e0e 0x19923cec4e50a02 0x21946b78de90216)) (q (w 0x1ee64ba889912fa 0x1ee43ce80c11309 0x291c27285010aca 0x1e4c2a989848183) (w 0x14042b280c10486 0x16ac2d784e500d2 0x89c2e940699666 0x16ac2d484e500d2)))))) (q (q (q (q (q (w 0x2ccc54e8a0480d3 0x84c4db8069019e 0x84c2d080030186 0x1a631285f28007) (w 0x882060c0f5190d 0x1e3c01780270f2a 0x11c3f684611042 0x30466282438b56)) (q (w 0x3022a9c3a30372 0x246a2e9c2f50e12 0x28ec3a489130cee 0xc9c28f47098e0e) (w 0xbc013821d085e 0x20042e986d90f1e 0x8723c9c5ab09ca 0x38ac3c7802f004e))) (q (q (w 0x25f4552891a8f2b 0xacc384c709163e 0xbc01382210546 0x1c84395878f179e) (w 0x7a440087930ba6 0x11843f2879503c6 0x139402387ed0f9e 0x2a923cec5ab125a)) (q (w 0x1db41c78a39089e 0x21ac48b82eb031e 0x154c3ce865512f2 0x15942aa8b330e0e) (w 0x1394281850508fe 0x113e02e892d0b5e 0x97c158818902a5 0xbc01380290442)))) (q (q (q (w 0xd44121878f179e 0x20043c985d30e56 0x1e8c3ca81e303d2 0x1f4423087a70fca) (w 0x11c2d587ed0f9e 0x11fc2d7844f133a 0x139428185050aaa 0x12c4e54029925a)) (q (w 0x147a121c1e7008f 0x1e0c07e81e7008e 0x1a0c0ed40478f56 0xe8c060865a8563) (w 0x3a0469087c0889f 0x1e2c30b82a5055e 0x113c07e864f0f0a 0x139401680471036))) (q (q (w 0xe8c06085ab125a 0x5444bd45538372 0xe8c2a985010aab 0x30c001802909ca) (w 0x176c03445538426 0x2734474870300d3 0x96230bc8e111c6 0x1744ec425980ba)) (q (w 0x196e02e8ab28c9f 0x2b3a3c9c05d1111 0x174555479d80ba 0x1ee602e8b088f57) (w 0x2ffa3e0c05d177d 0x17452547df80ba 0x1ffe02e8bd48ff7 0x30ea40ac05d1869))))) (q (q (q (q (w 0x174557481b80ba 0x21b602e8c0a909f 0x52444c05d171d 0x174633401580ba) (w 0x23fe02e8c5691cf 0x31ba48cc05d1489 0x17400d497b80ba 0x7e02e801e8037)) (q (w 0x2f4a4cfc05d18d5 0x1746a249c780ba 0x275e02e8d72939b 0x36a24ecc05d1b4d) (w 0x17450c4a3980ba 0x67602e819c9433 0x2c02522c05d1909 0x63c6b4405d80ba))) (q (q (w 0x229c4bc886b122e 0xa9c12e82c2914f 0x11cc17987ad19b6 0x1e3472689330486) (w 0xb427280470fca 0x292e3f4842e922f 0x245c00385d31002 0x24b42728617114e)) (q (w 0x14642d58407019e 0xbcc3d68508922f 0x1f94726824308e6 0x1394023878d1557) (w 0x2394069878d805a 0x19ac3584aaf8b56 0x1fcc3e185090fda 0x78c3ac83a91002)))) (q (q (q (w 0x1e3471580c10ba6 0x139448b8aaf114e 0x16ac2d480cf125a 0x11a22e9c0290b5e) (w 0x3f405e892d11ca 0x19ac45384688cd7 0x24b428f80bd01fa 0xa406785530b5e)) (q (w 0x140410985ab0186 0x139410887350006 0x19ae17986d888d3 0x1fa43e283fd0e56) (w 0x10bc66d82b30fca 0x192a3c6c0010fc2 0x1e363c680471556 0x1a5c36c83231371))) (q (q (w 0x1c241fe88210e42 0xa8c66d87e50fd2 0xac3f0842f043a 0x1f0a012c001004a) (w 0xbcc3d68cdb04ba 0x3934499824308e6 0x94023864b0fca 0x15942d5892d0f1a)) (q (w 0x11a428c84e50a02 0x33c2d78553114e 0x30c39a80030052 0xa406982110426) (w 0x84c39a80030186 0x8440618b330422 0x88c1798508804b 0xa9a121c6af0d6a))))))))) (q (q (q (q (q (q (q (q (w 0x1e14115821719a2 0x97c5014217925a 0x1cac1a887e3054e 0x85c4e583270db2) (w 0x343d187851c66 0xa9e496877f0f52 0x1f14055814b04d1 0xcac0f18215011e)) (q (w 0x1e2c36c872b0eae 0x339413840ab925a 0xbac1938219035e 0x2a40c442158e0e) (w 0x78c131808f02ae 0xd44110821f0bfa 0x85436c80ab0e56 0x12042418243054e))) (q (q (w 0x33c453846108f2 0x1e143c784ff080e 0x2f400687a30f16 0x90a006c92d005a) (w 0x185c23084790902 0x1e9c3fa800d11ca 0x1e3c3c2878b0f32 0x147c05e80fd008e)) (q (w 0x94203802d0ba6 0x16bc014892d09ca 0x1cd42a980c30006 0x84410985ab0b52) (w 0xcac3ac8bb4801b 0xe3c18e82eb0292 0x90c10c81af04e2 0x118423c8481042e)))) (q (q (q (w 0x16bc2728707114e 0x16ac2d480cf0aa6 0x1e2c3c28795080e 0xb8c3bf87a91396) (w 0x340f48e2b125a 0x84c0618029005a 0x2ccc10887350006 0x2392012c2110186)) (q (w 0x94280834b114e 0x16ac00681e905c6 0xa42d78553019e 0x24b4061821309ca) (w 0x168410887350006 0x133a006c2110426 0x10bc28f40258422 0x23e3dc8314808f))) (q (q (w 0x2a608587150f39 0x2b0a055c9ef0261 0x26143a082eb0e16 0x194432b88e50caa) (w 0x55e393866a8293 0x16ac391896d0ea9 0x13942c185010b52 0x1f7a0c4c2110426)) (q (w 0x160c0a442158eea 0x84406184e50312 0x3401289b7019e 0x27020a4cb89001b) (w 0xa8c1f541898aea 0x87e00a8886842f 0xcec19f84c702e1 0x90e17c810b0776))))) (q (q (q (q (w 0x16840a480290005 0x8440618213001a 0x361cf87c48007 0xa65cf8ba90e85) (w 0x2c3456c82f71921 0x13942808cbd0e46 0x84449680c30426 0x5264e080d30006)) (q (w 0x522134c7371921 0x160c53741498b06 0x32e20a4c7350292 0x16a475442718b06) (w 0x1f0c0f18218854f 0x19bc0ab82e38fc6 0xbde49687850bc2 0xb8e496878505c5))) (q (q (w 0xb8c36683850e81 0x24cc17b87f90bd2 0x140406980d91296 0x52427285831726) (w 0x237a0a4c2710006 0x140a138c981153a 0x2402171c4e501a6 0x2a744838bcd0216)) (q (w 0x1c1c05442f79872 0x247c477885b122a 0x8fc17b88d51106 0x1e14499824d035e) (w 0x16bc2d485ab0fe2 0x103420482e30b42 0x24b406182130a26 0x33c0a480030422)))) (q (q (q (w 0x139428084e50a06 0x3d446580468153 0x12841534047800e 0x3d4715851f03d2) (w 0x1e49684e5000e 0xe3c3838d4711cd 0x6cc1d68bce849b 0x79c49982f30662)) (q (w 0x1fc43c280fd1c9a 0x102400385a90b56 0x13940548501081a 0xc108892d0426) (w 0x2a65b08980800f 0x8fc4cd803f1931 0x2a454e895d11f2 0x177c5028b3313de))) (q (q (w 0x84c06185a10b5e 0x15940a480030422 0x177c054403f800e 0xc00385650292) (w 0xc5a054c211004a 0x393449982eb035e 0x10340238784854f 0x1f9c153834b0a0a)) (q (w 0x24b427285810fe2 0xc01f80070a9e 0xe3c10882130b56 0x30c59980a90e0e) (w 0x945028211004a 0x4c40c58840800f 0xbe408589230ace 0x1c1c10888f910ca)))))) (q (q (q (q (q (w 0x24cc0698784807f 0x2cac17c831b035e 0x10342ef8707007e 0x16ac3f687f10b5e) (w 0x24b42d485010812 0x1c28180cf136e 0x524012800309ca 0x30c59982110426)) (q (w 0x204a023c0250422 0x5244db40a9820a 0x183c23740d3804a 0x19f43be41498576) (w 0x213c12c874d0ea2 0x5ac1e083bf0ac6 0x20a40c5809102e2 0x159c06f80e51082))) (q (q (w 0x42c2c087ed007e 0x1c6c47c889910ca 0xfe38385650792 0xc49681490425) (w 0x151441d41498422 0x200c0a481c71b8e 0xfc2c087ed0ace 0xc2ef8599125a)) (q (w 0x11c2a78565004a 0x84410985ab0b5e 0x20ca01fc0d3000e 0x1fb447485671b8e) (w 0x215c0c785810292 0x16ac069803f11be 0x11c2b2854f0b5e 0x84c2cc892d0186)))) (q (q (q (w 0x960128211000e 0x113a01fc01f1025 0x24b420684091cd2 0x84c2d585a90006) (w 0x84400383a30182 0x15542824003804a 0x941d180030a02 0x2522001c4e5000e)) (q (w 0x1e2d089790a8a 0xe10882130006 0x3932012c6630051 0x301c40a402985da) (w 0x1ee2023c77505ba 0x6c10f40c383ea 0x19ec2fa40d3803e 0x28620a4c63b0396))) (q (q (w 0x7c403416b8712 0x28641f941c7802a 0x8f439781a08427 0xb144178a191232) (w 0x1c1c1c7845d1442 0xfbc1da8a188343 0x286462c421f87ea 0xa9e10f83891036)) (q (w 0x42404e8e3f02e1 0xb8e6718e38813b 0xfa17bc62b1be9 0x7c201fc0150036) (w 0xdcc3e243238c0a 0x19dc2fb432786ce 0x69c18d43518c76 0x175c2f543fd8356))))) (q (q (q (q (w 0x74009885c889f 0x11be44288c488d3 0x962241c10f147d 0x204a250c2c905a6) (w 0x2344439891f1482 0xc8e19186d8898f 0x133e38581cf15f9 0xefe1e083bf04b1)) (q (w 0x6220b5c16b0bd9 0x5d44424245848a 0x270406785098b86 0x16dc38d851309fa) (w 0x1922a9c9af01de 0x25d22aac1f70136 0x26ba2b1c8df1c42 0x1c942ac456781de))) (q (q (w 0x17b620687848ba7 0x71a2fec3011c21 0xed412c41c78036 0x87c612881a8c1f) (w 0x195617c8e108c2f 0x19ae1cf82ad07a9 0x19be70886f51271 0x168412247098c6a)) (q (w 0x1c9e2a288c4848b 0x22dc67588d1048a 0x350a122c003116a 0x1c1c2cb47378306) (w 0x201c17e873711a2 0x4c4418807900e2 0x3bc42a818d1c8e 0x16dc2d089af1af6)))) (q (q (q (w 0x22d438d851309fa 0x1c9c06782450006 0x1e0439340798006 0x22e445f800300f2) (w 0x1db40d040798006 0x23e467589808343 0x28640638a12848b 0x266c1c781cd1052)) (q (w 0x8fc52083bb05f2 0x226443288f91302 0x21fc0d08906847f 0x69c67888b28b2f) (w 0x5ae0b5821e8e4f 0xcbc3ab83ad0645 0x1804400421f865a 0x263c1a782690db2))) (q (q (w 0x9a6391875b0692 0xc8e36c86011d51 0x13c1d980f306de 0xfdc3f687d50516) (w 0x139428d875b0946 0xd3c1928322869f 0x13c25187ed04d2 0x141428d875b07ee)) (q (w 0x27044d7857f0ada 0x9a627287231356 0x1c1c1c78bd71475 0x213c1df8a548647) (w 0xd3e2508236864b 0x5ae3b6819302d5 0x1ec4085810510b9 0xc5450b81c9039a))))))) (q (q (q (q (q (q (w 0xc3c432436f85f2 0x424405430f88de 0x67411480ab0206 0x151418a81cd0392) (w 0x734187854510be 0x1c6c28984fd062a 0x16bc61789ef0006 0x46c18a40ab8b42)) (q (w 0x2ae05581a7049e 0x46e2a281a112a1 0xc540d381cd061e 0xc38d851309fa) (w 0x2ac2d085af13de 0x15fe1c789b6861f 0x33c055830f861e 0x1cde5c480ab8b42))) (q (q (w 0xc3e39b85a1061d 0x165c39381a1098d 0x7b451b423f847e 0x25d41a385d71746) (w 0x6bc0e481cf04b2 0xe640f08332898f 0xbec50c83eb045e 0x1a2c263831705d6)) (q (w 0x147c2128ea90aaa 0x16bc43285ab0b52 0x8e2199c0450b42 0x73c11e86411432) (w 0x1c9e58f87c0898f 0xccc28280f50bd9 0x25f44e085810fe2 0x152c26389750e4e)))) (q (q (q (w 0x1c1c022806f0212 0x13f443289811052 0x24b438d84e50a26 0x16bc4f785ab0b52) (w 0x37c39b80ab0b42 0x46a055c30f01ca 0x1cdc2d085af13de 0x26041c780aa8237)) (q (w 0x2ae39b85a10236 0x22cc5d087071a8d 0x39411f80ab049e 0x27bc39b830f01be) (w 0x16bc2d0800300f2 0x1bc08481308157 0x2ae05587d88237 0x2ae05585a11665))) (q (q (w 0x28041fa82d10c9d 0xe2450c8814847f 0xb463b6823f0722 0xd0a187c5770aa5) (w 0x291c1b280ef142e 0x2ebc4d68bf30732 0x272412243339356 0x66418789ef0666)) (q (w 0x154e1dc860e8667 0x23e22f6cc6d0906 0x20a44c085ed1af6 0x9a418789ef1132) (w 0xccc06780df01ca 0xcce05580790332 0x10343c287bf0fe1 0xc5411483ea8c1f))))) (q (q (q (q (w 0x3bc0988c2f0453 0xccc4d589af0732 0x1ec239bc0790156 0x165c17c88750152) (w 0x72450b8245153a 0x11ba054c315039a 0x1c6c28984fd0ace 0x193c11442458006)) (q (w 0x69c0778c3f0262 0x6844d783150392 0x69c0548321048a 0xc3c39b857f062a) (w 0x2a603c80ab0666 0x131c4be860f12e9 0x141428d854b0e4e 0x15942c0856f10ca))) (q (q (w 0x26bc4e080fb01ea 0x1c6c272851309fa 0x1bc0228707125a 0x226441485ed11f2) (w 0x8a61878981061e 0x9163838d470341 0x8ba114c2291692 0x2864237c1f700de)) (q (w 0x2e8418988b31026 0x9a4114838f070e 0x2a406780df01ca 0x2a605580790666) (w 0x2ac03c830f1409 0xc3c52b40a98152 0x13f42b388848453 0x234a199c71b0a26)))) (q (q (q (w 0xcca263c61701f6 0x1e405582291872 0xc3c46f43338152 0xc3e05480ab00f2) (w 0x2fcc43d80ef098d 0xc3c168876d10ae 0xccc067826911da 0x2a443d88d50452)) (q (w 0x22fa03cc0790156 0x2ae46280a98a8a 0x7c60f88a4b0f75 0xcc4303828900a2) (w 0x8a6272851f1372 0x7c2134cb4300f1 0x184425186070512 0x13c00183a30ec2))) (q (q (w 0x7c64d784e50a36 0x2ae00182690155 0x9a608a81191051 0x314466a8b11064a) (w 0xb4617c88990e0e 0x178436c80bf0f95 0x13fc55b8cbb15b2 0x2fe3f68723005a)) (q (w 0xe8c2d580030451 0x25b427280be8453 0x16a42728bdd0e46 0x2fe03c892d0b56) (w 0x4c4187c0771015 0x2e22192c8850a8a 0xefc1f140bf817e 0x2c4442781f5140e)))))) (q (q (q (q (q (w 0x1c1c1fe82f919aa 0x2fc4db8a470667 0x2fe05585af0b42 0x120c57e81c9077d) (w 0xa3c11744c7909e 0x18ac11a457f909e 0x64263458183fe 0x151441444c78e0e)) (q (w 0xf0426345979016 0x281c4db85970906 0x3945c484c7948e 0x168405f80cf01be) (w 0x25d205fc0ab0b5e 0xc922f6c9450a8a 0x19040ba885f0236 0x2fdc1b285f907a2))) (q (q (w 0x1c2c0e786211b96 0x140420384090bda 0x3643c784610696 0x1c6c272851309fa) (w 0xc9607e80ef125a 0x5d442f811b1015 0xd942fc83d10c82 0x73c3108dcb17ee)) (q (w 0x8c20685ed0e16 0x101c23f84610f1e 0x139419289c10a0a 0x30405585af0b42) (w 0x1e411480fd0746 0x16a42d5892d017e 0x253432e8946864b 0x2c0c0e783510b02)))) (q (q (q (w 0x38321a5c40712a2 0x17e411a89770baa 0x1c2c0e786410b02 0x1bc1a5854512ea) (w 0x160c20684070b2e 0x141423f84610f1e 0x33c06f80e51382 0x30428c80fd064a)) (q (w 0x24b405f83a30452 0x13942d085a90b56 0x285205fc0ab00f2 0x146c02783f901b2) (w 0x36627289af017a 0x2caa114c56311f1 0x8a62f682291c42 0x11843c7802d05bd))) (q (q (w 0x1d8425182290cbe 0x2dfc1d386cd0e52 0x13c1fc80ab01b2 0x26bc05e84e50a36) (w 0x1e45a18079017e 0xb7e1fc893c81b3 0x2842192c333136d 0xc941d380f30f1e)) (q (w 0x8a420682df148e 0x139428d804f07f2 0x27042828b4308fe 0x2fc4d784e501b2) (w 0x131a06cc0ab00f2 0x1c1c6b642298b06 0x15145a4894d128a 0x20a43208e3485bf))))) (q (q (q (q (w 0xb7c47c894312ea 0x2eb41bc83d30546 0x1e3c754840d1492 0x1d8450884a302ee) (w 0xe9c07987210e52 0x33f41148c2d16fe 0x139428d804f07f2 0x2d0c23f8565135e)) (q (w 0x37c07289c10a0a 0x2fc05580d9019e 0x2fc0f8807909ca 0x2eac73040ab80f2) (w 0x237a05fc7151c76 0x23642a280d99686 0x370c03cc0ab00f2 0x25f44f789d68157))) (q (q (w 0x7c648888991302 0x28140b581a91879 0x112c17f834e82d7 0x19140fe87091c22) (w 0x1d7474083ce8453 0x1e1435f894685bf 0xbc40178e11156e 0xdd4741830d05d6)) (q (w 0x11fc3f884ff00f2 0x160c4db816b07ee 0x16ac2d0810b0a8a 0xf3a0b5c5a90156) (w 0x2c742e88bcf1982 0x16840b58a06864b 0x180c03c416b8b5e 0x2e2c03c416b82d6)))) (q (q (q (w 0x2adc35f89768667 0xbc40178e110f1e 0xdd4741830d05d6 0x10421a5c3f708c2) (w 0x20a43458ba30046 0x7840fe80c712ee 0x24441dd8c3d02da 0x1f343ed834b03e2)) (q (w 0x42c4428e2507ee 0x13f4289871b10ca 0x24421a7c0790606 0x11fc1a7818d0696) (w 0x16a42cc807909fe 0x16bc432810b0b56 0x5ac19986030b42 0x168452380ab00f2))) (q (q (w 0xd2e34886b082d7 0xbbc01783250821 0xdd4741830d0da2 0x1f6c3f684ff00f2) (w 0x16a42d5847f0f9a 0x206c1f7432587ee 0x22e461083bb0eda 0x22dc085818f10ee)) (q (w 0xd3c1928adc869f 0x231442a833311a2 0x16842d780ab02d6 0x1e400184e50b32) (w 0x6ac70888a082d7 0xd3e318866e864b 0x2d24502888d0c2d 0x23e21a8c5b70a8a)))))))) (q (q (q (q (q (w 0xdd46b043d38aee 0x102602783f71836 0x2812208c4e50a36 0x16dc5a483510eda) (w 0xd440cc8a0486a3 0x1e44d780ef0822 0x16dc055833302d6 0x6a461e846886a3)) (q (w 0xa1c3eb44118032 0x39f40ef823088d3 0x28ac01181de898f 0x1a8c40d878f14f6) (w 0x109c26581f508c2 0x8e44bb8457046e 0xb741a786450102 0x25f458f894301e6))) (q (q (w 0x22644c081f11222 0xc0c2728adf0ade 0x11fc1fb84070aca 0x7c6027842501de) (w 0x2b7c4a1870912ed 0x109420481f10bb2 0x13944d780ef0a36 0x2ac199816b00f2)) (q (w 0xf4c59580ab86a2 0x2ae03c86030156 0x2a20b5c4cb0d45 0x2312054c0030156) (w 0x1e427280a915be 0x10ba054c0030156 0x1d5c3f486d90c0a 0x87c197832d0f76)))) (q (q (q (w 0x3a0a055c5ab0a32 0xbc73a41f185da 0x36c282830b08fe 0x16ac055851f01ea) (w 0xa417680030b52 0x2a403c892d09ca 0x1f0c1d68a108007 0xbc131878f0f0a)) (q (w 0x11fc6b0830b0692 0x26bc07a8b9109fe 0xa4176800313d6 0x1e44df892d09ca) (w 0x1e42728add0152 0x194c3ad80070007 0x22ba001c0030cae 0x1e0d3887b1572))) (q (q (w 0xa608c81151275 0x1e6319882d0c3d 0x213a054c2d11301 0xc644d280291846) (w 0x2e0417c80cf13a2 0x2c4418d83bf039a 0xa606789d105f2 0x21c2055c54711d5)) (q (w 0x1c05580290a8e 0x2a44324029819e 0x16bc60f802911be 0x166406780030b42) (w 0x2a600189e48053 0xc0548b4312fd 0x1c042b3886c843f 0x33c003821f0e22))))) (q (q (q (q (w 0xa601483c90006 0xa4055c0ab01b1 0x30c1b740298006 0x21c41dd8a4107c6) (w 0x1ec206cc0cf123a 0xb46488886504d2 0x45419e80c3101d 0x30e17c8119077e)) (q (w 0x2c440e6854705a1 0x36438887011572 0xbe406785a10b5e 0x170c0bc887081b3) (w 0x27944bf85090216 0x247467589a50b06 0x364067851309fa 0x20a45ac885c81b3))) (q (q (w 0x456085810f020a 0xbe458887b110d9 0x7342a3811485a3 0x1c0416881159572) (w 0x33c00380d90e22 0x16842a388de800f 0x170c0bc885681b3 0x20ca1a7c10b0667)) (q (w 0x33c1998dd516ea 0x151c46f8577069e 0x1e00388eb01b2 0x1a06cce630f71) (w 0x25fa003c0030052 0xc4c2bf40298152 0x49408a821e8153 0x2d0c2a38e72822b)))) (q (q (q (w 0x37c238846508d6 0x6a40fd82d101ca 0x1c4417c81150682 0x2da208ac21f0e02) (w 0x2692199c319109e 0x24ea1a7cceb1726 0xd3c062810f01ca 0xd462728003123a)) (q (w 0xe343dc855314a9 0x13945c989d086df 0xd8c063893a87a7 0x295419d825903f6) (w 0x7243d885530dca 0xdbc1e98c6515fa 0x22bc48e834f06a2 0x31e17c800309ca))) (q (w 0x7340618bf310b5 0xbe455c83191622 0x235c07787010e22 0x154c6ae40c3818e) (w 0xbe46ec8b110f72 0x1a7c7010e22 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(2,1182075622925584638699248678375628351238979588),(3,6752269487149181992981),(4,60479448473622),(5,1157557060663509113),(6,122105418783589787358388268),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(18,6678387956154769383516),(20,1116958684728713301),(24,7674638256168252850309),(25,8560104494653659848837),(31,1135026966690889852),(35,596755108134165072296501575839),(46,1040433780048076967),(47,633901773564567414845756317716),(52,9003096605238333579460),(54,508942496182009897),(57,7674750854956036792462),(60,5050929127632399317604550258770054),(71,7121258459652959781012),(78,67103426701361151028117639),(81,810742502202318997),(84,5131922579947303091869184766943368),(85,6641368346325183635508),(86,88255311515560969450618884),(89,3006791),(93,436896996973273119),(95,8855477612800871088297),(96,47832917008403),(97,31905184027980826519990500649916170260),(99,614073574520278496489052307476),(105,981897982156111924),(108,609124836972897019219817078946),(113,959366236768223379),(117,1067469673342738564),(124,423386199231815687),(131,118209647952019),(138,6752323575424821665857),(141,761196308627357831),(144,1008923427472842921),(156,75564874335441879278280851),(157,5838921759),(161,549711270762787298126807056526),(164,9003096601389706879145),(171,563003834994483255),(176,1256540581128093700),(181,8892407130296810021038),(183,4362469407),(185,549711270910478344306795102350),(195,436884902143926289),(196,563003285574426644),(205,67077122302031),(206,7121289985950399873183),(207,9445818464106941382765),(208,76472859994752709825937568),(209,436896998047211552),(210,68726859505751),(220,463918594737496105),(224,454892702778163205),(225,1643872141999194156),(226,10773348923201055662084),(227,981897982156013608),(237,810742502202318980),(238,1026915284316102788),(239,1026919682631049348),(247,10846928735012546469894),(248,46733606707253),(249,10847144912193109417990),(260,819750800968704134),(261,1035927981531660455),(262,1035923583082487942),(263,1035927981531652230),(265,77378373754334914192621728),(266,72846082535909922618753184),(267,869299194304921649),(271,136345281011777),(273,122105677245192745599516722),(274,563003285440045109),(275,62129588150313),(276,72846303932867603347030166),(277,2435051291319650533380),(278,1008893184392749111),(286,1031430430090764457),(287,77378373745318368619266207),(289,67102504256082619969831071),(290,76472859994756558921998496),(294,77380587534764394274947232),(297,1744450652739608897727085804568580),(299,62129319952422),(300,102266259734690),(308,8264965591174996852832),(312,67706967008232606685118516),(314,125355601207437),(339,77380587377132908953485472),(344,76473302878739515617616004),(353,277330607695589446404865884176),(355,62870599741582824055120008),(360,74357940741665912989597844),(367,906208985126926689974234890300),(369,88859848212345678522023959),(370,7382507579),(372,1010189298707611369461237751830),(379,9003051565391419875492),(391,900812844005662854),(392,2251609936497372893390938420232236),(394,103366241058964),(399,77380587377131808972079252),(401,9445872497404247711892),(402,824251651481321574),(403,14905446628856040955950),(409,604172774658078561908974436500),(412,105014636109975),(413,104465886920854),(417,1107989974220185750),(420,6308732987),(421,62129655119919),(423,75262753538481366966222996),(431,9076897086833086128283),(469,6308716575),(479,860288145685758111),(481,17613609726801645310645872814238875652),(485,59847953106111429574983815),(492,463906499438485545),(497,104465886920863),(499,963858841547317340),(500,53332018733109),(510,134152566628500),(511,887298196832829572),(512,896305396087570564),(513,950348591616016516),(514,124804368744580),(519,1459212463857246212),(520,869295344336420894),(523,1319612968828518444),(528,954875284611965060),(529,963876433934688348),(532,2251609936497483573855380341899308),(534,1468220762757849094),(535,1468229558850871302),(536,74357719601440902302261449),(541,1035945575865450695),(542,963883583378350214),(543,1035941177416278150),(544,118210252169382),(547,68727060881502),(548,418867754385711137),(551,56631627382820),(554,123314603042287727302688800),(557,901257829432690471489281269780),(558,9335065917328211706016),(559,77380587593330982452273328),(560,15053020595190753755202),(562,923326993851793540),(564,123617203242902980055588894),(565,932334193106534532),(567,792729753027379335),(568,986377388634980484),(569,12027736546106338050089),(570,119860593524899),(573,563017031214809165),(577,104465886945415),(587,66800826099900788803485832),(592,1085469776657326242),(611,70126110063690805182537894),(615,1031427681043259561),(624,963857188186193952),(631,1076477972109123718),(633,86871083065377),(637,981902380739747986),(647,604181540181999570305777287332),(658,262474118076930293647676858374),(661,105007723020320),(665,74357424264358147099312296),(681,869299743725289634),(682,59848285192545700758487175),(683,8389509214),(686,20771479616327491572077834781940203566),(688,1008928926440472731),(704,8523427179288220205191),(713,138553499295956),(714,1080973868241920017),(726,35738154770449),(730,1008928926910234782),(732,495447640084226068),(744,1819512527936544812),(745,4612109407376003186714),(748,824241202765029470),(750,15436906723),(760,4362567711),(763,1062977070777794724),(766,1040432130579153043),(776,51681207705638),(782,1071984270166769830),(784,125906229469331),(804,62128715882575),(805,30830486412040401280090116),(807,869299742987010207),(810,1040432131384615062),(812,123615875086332472095555588),(813,623994323909329235074650570885),(818,76473819180408546650243222),(820,609126650398519927660924878935),(821,508942495712141344),(824,13429734148748914294828),(825,13429788193594314162220),(826,13429788191944442740780),(834,1080994217999302828),(835,1135039063399170220),(843,13503521126143398363182),(848,131957436039342),(849,131407076245678),(862,74357498236005667501957255),(884,4827785482278566801817606686490711),(908,633901773675207332047424323678),(910,98531217857769513719308294),(921,138555311210682),(927,68726725247036),(935,1153060608667254972),(937,68725986746399),(960,53332153114644),(961,1769950938648330244),(962,1787965337157812228),(963,9187541525778134745284),(964,1751958533056086060),(965,1823994134176776196),(967,1842008532686258180),(968,7748447747163028619411),(969,1040435979809554582),(971,1130504123730542686),(974,609140250555727159211389534356),(975,1080945831702069300),(976,3350807),(978,3350811),(981,623995533130310267332200071364),(982,3252517),(984,9076667379610442629270),(985,633901772789619494721535385668),(986,135252682399907),(987,3252519),(988,869298644079460514),(990,3350823),(992,77380144655277888233537695),(993,1783483730447679532),(994,1819512527466643500),(995,1842030525603495980),(998,14352044320389790793794),(999,14499618272979467206722),(1000,14794766178158820032578),(1006,3252549),(1007,77380144655275140729553056),(1008,26391030702085),(1011,3252551),(1012,3318087),(1014,14942340130748496445506),(1015,14942268070955837972498),(1016,14610298737421724516418),(1019,99515802632276),(1021,105015844151461),(1022,2990417),(1023,9445602263832338882705),(1026,53332622876703),(1028,1026940575633997924),(1029,109960961769604),(1030,954843394345042004),(1031,864771401797632064),(1033,1134987379439861884),(1034,77379554359460933129224351),(1037,1139516821281816738),(1038,6510313503),(1039,1080983771162443888),(1041,15053047628335000698926),(1042,963850593599782998),(1043,819735405523927094),(1044,1008886589873487968),(1047,1153060604975915181),(1052,1121499673590669445),(1060,3726679202636424126496),(1063,1139514621721690274),(1064,761196308023378055),(1070,711649014467035166),(1078,609140250887777570182977994900),(1082,824251651279978631),(1084,84023517582450822507380754),(1086,1153060607592603709),(1088,8781695141208258961583),(1090,614085967227608355171910992020),(1092,77378373754332164943773841),(1093,9187550532977523703905),(1095,9445872508951535780027),(1097,9224493560170953719986),(1099,53332488675408),(1101,84326745359715936150102082),(1103,1153058410180968631),(1105,1153027620231053457),(1106,62128917299217),(1108,135802303979684),(1109,114905475432480),(1112,8523251546599468048471),(1118,486444288650321940),(1139,633901773084789917900367741088),(1144,454900949786730537),(1151,77378373745326065200660625),(1156,2150098844208105591415721020260358),(1164,633901773675207329297907171490),(1169,73752887527039391577047177),(1171,1117012568181407864),(1173,887309742778802308),(1174,67),(1175,1116993323036344440),(1176,486444289120182308),(1177,391858250309730311),(1178,8560329705973257527462),(1180,8560329705973257527465),(1181,1116972980930379896),(1213,869296994543485073),(1219,76473561164703736517214302),(1228,62128715710511),(1231,633901773896662832675353378978),(1235,35738154885151),(1236,53332018855953),(1237,8389378110),(1238,68725315657759),(1239,51682885672982),(1240,68725181653069),(1241,6308913214),(1242,1071984270166614182),(1245,51682885394454),(1246,34088551882774),(1248,50583374045204),(1249,8389361724),(1250,954846142989500446),(1251,9445602259984048185489),(1252,47834460512287),(1253,88255274414892394825711620),(1254,1085473625552068770),(1255,8744711522236567945300),(1257,1157562001754161216),(1258,1139547611097506012),(1259,9335137974922383736992),(1260,58337681405932862709162129),(1261,16711843924),(1262,2039892),(1263,16643981396),(1264,983124),(1265,2039904),(1267,983136),(1268,12080283700),(1270,13540387581146570522690),(1272,123158791979092),(1273,15033172052),(1274,786516),(1275,123158791979094),(1276,786518),(1277,15101247574),(1278,1843286),(1279,12885590080),(1280,1153027620231151775),(1284,8389509182),(1285,14905446628855839531040),(1286,12214501430),(1287,67076518060087),(1290,19949268407121976427069444),(1291,135802303979668),(1292,869296994543542434),(1293,12080578612),(1294,30240126828564),(1295,35737819283488),(1296,9445818439364976648352),(1297,7382745139),(1298,109961162686516),(1299,136905640345652),(1300,1116974629257904180),(1301,9445872508951536042172),(1302,262470492037476332793191841836),(1303,463909248888660009),(1304,1098995419684708499),(1305,9445818439365111021737),(1306,1107986125593690175),(1307,18777495625973433720823837405930176548),(1308,73751596299995726747181233),(1309,9445872513898734166197),(1310,1107989974220185766),(1312,869295344739147911),(1313,633901773896676373164203933900),(1314,981897982156251301),(1316,62129319952446),(1318,13489864790),(1319,16711745622),(1320,983126),(1321,8781695141206178586793),(1324,954851638131720256),(1325,963858837386477632),(1326,8892375584755768656008),(1327,127554691555464),(1328,954875284611965093),(1329,6308978750),(1330,77380587593335931865440464),(1331,69521019978091384634785926),(1332,6308741171),(1333,1040442026653720711),(1334,1153060608667254963),(1335,16912310364),(1336,8560158544446727987336),(1337,51682885484566),(1338,83021986971678),(1339,968374537145335958),(1340,14429905059),(1342,8892235973167320187016),(1343,7382720599),(1344,35738154885152),(1345,32989040254996),(1346,8389492796),(1347,35737819299878),(1348,869298093920936096),(1349,35737819324454),(1350,554661822473859659052858130574),(1351,8560320698775009566884),(1352,74357940935341590908985522),(1353,68723033915428),(1354,53332153090118),(1355,45633759518740),(1356,2271904730338006202848682145497134),(1357,17613609726801645568886776846857846788),(1359,7121258459652959666300),(1360,3800466176181140906025),(1361,35737349390367),(1362,1139534413736353968),(1363,262468981064678267941168398340),(1364,2150190453584585897409895756611588),(1366,76171182140357687318487176),(1368,9445602263833748177055),(1370,32989040255012),(1372,1121496924677243028),(1374,423386199232012307),(1375,76473561146694288360972484),(1376,9335097462319832735908),(1378,34088551882790),(1379,53330676531248),(1380,463926291520200745),(1381,549703412597448901392638066830),(1382,55531042119757),(1384,53332488675393),(1385,6308716599),(1386,454892702644117542),(1387,8855301951524280041616),(1388,8389492828),(1389,76473634987712128990462130),(1391,53332018872373),(1392,486444289657053225),(1393,9445602264932790042685),(1394,563017031214440493),(1395,68725987065921),(1396,508960090515308561),(1397,1153058410315186357),(1398,1153027620096827559),(1399,414377898519330836),(1400,8389402677),(1401,1080989268317282413),(1402,117658348167263),(1403,74357940935341591244529842),(1404,29140078370836),(1405,81919790981188),(1406,1098981675453816996),(1407,74357940935336641831592114),(1409,1026930671908069381),(1410,9003042535651304448173),(1411,563009333223923732),(1413,68725651431484),(1415,454893802491289620),(1416,1098977826827509908),(1417,900799097895395409),(1418,9335097462319832473764),(1419,53332622876704),(1420,53332018872340),(1421,81920126525522),(1423,1157564208629153856),(1424,7121298999746992791697),(1425,9224227824150620070042),(1426,53332488675360),(1427,436900844995346453),(1428,954849988931477588),(1430,8560320698775009263749),(1431,8389402684),(1432,604186074354943536044875022504),(1434,8264956578477043122272),(1435,68725986803743),(1436,67103426665348848495616135),(1437,963862685744357416),(1438,75566940623001156706558099),(1440,508960088569339945),(1441,53332153114689),(1442,53332153114677),(1443,7674566190327676371077),(1445,292766964349403167),(1446,62871669684270893737582734),(1447,83016819294246),(1448,46733271146546),(1449,68725181423666),(1450,292764215905927199),(1451,81919790981202),(1452,6510256159),(1453,8389402655),(1454,563017031214735452),(1455,16710811732),(1458,67626274054214),(1459,67103426624814251081195662),(1460,76171329511625752231428244),(1461,7822131103828367826967),(1462,68725987008577),(1463,138551351550127),(1464,68725986992188),(1466,53332622934033),(1467,68725987065873),(1469,67077793366063),(1470,9003056068993060806820),(1471,67076048298015),(1472,1121500773102272671),(1473,8389304373),(1474,35738154696735),(1475,35737685065760),(1476,68725315903508),(1477,68725315903541),(1481,68725181661204),(1482,62870636662092569238446216),(1483,67077793439838),(1484,105565935476894),(1485,1121523316177813670),(1486,1135012672032972972),(1490,9003038032051945513128),(1491,1107994922022486151),(1493,131957435981998),(1494,33551491928950896100589612),(1495,8389304380),(1497,1031427681311695017),(1499,68726255427661),(1500,62129320009798),(1501,62129655570480),(1502,67627347927110),(1505,563017031214735420),(1506,9076870067985174544455),(1507,77380587620358628872519861),(1508,12818817118),(1509,563012082606833700),(1511,262472003526792244406432153644),(1512,9445602264932722991264),(1519,1040435979809603759),(1520,307042076661112988414421516332),(1521,103366240837765),(1522,9445872513900143747260),(1524,1080990368634101844),(1525,77380587620352029118341288),(1526,81922005573714),(1527,9076843046387410083975),(1528,5213094309532466471032427897823368),(1530,124807187701924),(1531,124806717800596),(1532,130303671771268),(1533,77380144848943669407244448),(1534,73752924623199418436657316),(1536,77380329122715877623849120),(1537,1040432131183132807),(1539,9445818439364506919072),(1540,62871559003799854343397511),(1542,125906229543045),(1543,1108016912255041711),(1544,1107986125795221654),(1546,1040435979809628310),(1549,4362510367),(1550,74357940935336641697374386),(1551,8389304385),(1554,9445602261084432236694),(1556,7859258839086304477309),(1558,68725315739679),(1559,12684599381),(1560,8892344050210917433480),(1561,532369531816794499237045960839),(1563,1121500773102297223),(1566,869295344537821334),(1568,9261364533069014925476),(1569,77380587570812985120686244),(1570,1121499673590669476),(1571,1121500773102297238),(1572,1153058409375260853),(1573,2048766033420227578026672261546020),(1574,1080990366486618164),(1575,77380587534779238151790760),(1578,454896551270432809),(1581,66498779337639292866560134),(1582,9003002017000365129797),(1583,553998283530739753),(1585,7047444454062500708488),(1586,1098981675319574661),(1588,6678284360167790911556),(1590,9334921796642577686697),(1592,869298093987987519),(1593,508963389520142377),(1594,6510305342),(1595,123314603042287727034376258),(1598,508942496047636512),(1601,7121280982050014674960),(1604,968380035039142047),(1606,6510305312),(1607,53332421550112),(1609,9445872510600199241915),(1610,62871780364728738858016908),(1612,1026918033095172228),(1613,108313439215748),(1614,1067478469435760805),(1615,60479649619999),(1616,60479649538079),(1617,981897982156210240),(1618,626471412470813042769478156367),(1619,3691388975),(1620,247725470047715335),(1622,96114140846670166331080734),(1624,508960089911697440),(1626,16912310332),(1627,4612194980717128228900),(1628,8389484636),(1629,68725651284027),(1630,8389361723),(1631,68727060865116),(1632,8187682863),(1633,6308634671),(1635,307042983687519092713074475052),(1636,307042983687532610109160570929),(1637,486444287844851717),(1639,277330608654923736974124138512),(1641,3099395315889445421062),(1642,1098981675453816980),(1643,7181475876),(1646,247725470584791078),(1647,68725651152941),(1648,30225949706249592599789572),(1649,56631425687559),(1651,59380540940324),(1652,463924644199129120),(1653,1139516820879220884),(1654,1459212464192790532),(1655,59380540940356),(1656,1139516820879220900),(1657,9482446177196128600118),(1660,876638),(1661,6308741179),(1662,6308765755),(1663,3431436709216217350150),(1667,67076518191183),(1668,77380587593332631719485585),(1669,108312969494662),(1671,1139547611433148585),(1672,53332488224799),(1673,968378385771700374),(1674,12818792542),(1676,12684599388),(1677,77380144848943668064821359),(1678,7181475908),(1679,7382483003),(1681,2271899778577775274351287710793789),(1683,14905446628855839596585),(1684,74357830281905344559374511),(1685,981902380337037398),(1686,1116979577396068449),(1687,2150168177918171692144604718940204),(1689,9335151509363249086651),(1690,16040018014),(1691,136902083264576),(1692,75264044833085625088704680),(1693,1153060606586691772),(1694,995412079304810661),(1695,14942340134597927993410),(1697,563003286044188704),(1699,134153036538019),(1700,9445633791779783557136),(1701,77379074744117759553290256),(1702,609136625549358428175966994566),(1704,62870636662092569238446220),(1705,72845455265533977341075596),(1706,131957436063918),(1707,1468220762757849127),(1709,56631426162767),(1711,563017030878896181),(1713,53332622876737),(1715,515044718053547161498277707908),(1716,76472859994752709356159124),(1718,76473782561672965675294940),(1719,9445872513900143747292),(1723,131404995559591),(1724,508960090381090833),(1725,423386199433338911),(1726,1139547611097129129),(1727,33539064520742),(1728,73752887527039391577047172),(1731,18777495608639855208526839753340338220),(1732,959370086871089300),(1733,73753367372096930460377261),(1735,1153058410180968679),(1736,1153058410181042407),(1737,436896997979717663),(1738,9003074085041173471396),(1739,1139547611433148645),(1740,1121526065091354820),(1741,3691814546196360548097185681571974),(1742,9187519006128649724039),(1744,1121527164602982497),(1745,1153058410180960485),(1746,67077793366095),(1749,69520245214845237038596230),(1750,563000535318634528),(1751,53332622811168),(1752,35737819299862),(1753,262470492037476332793527459884),(1757,73752924596187168735658117),(1758,508960090515300369),(1759,12684599393),(1760,53332488675359),(1762,53330676514871),(1764,68009715161149554038136982),(1765,1031427680908943508),(1766,6510272579),(1769,981890832444645522),(1770,761195758267564177),(1772,1121499673456427156),(1773,436884901674221599),(1774,76473561187228334476247204),(1775,4949482416688578056024804088381572),(1777,563003285574262839),(1779,35737685082132),(1780,9445872508950931742893),(1781,68723168157716),(1782,121506840191070),(1783,114905475432540),(1785,77380144848956864553558185),(1787,35738154885168),(1788,35737819324438),(1789,1135039063399170237),(1790,9335097462319832506541),(1791,6308945987),(1792,53330676531260),(1799,1139547611433148648),(1800,1040432131183288470),(1801,117110136520868),(1803,98410317651988),(1804,1139527816666603701),(1805,1139547611433148647),(1806,1031424932129833108),(1807,1044935730206638215),(1808,1031424932129874068),(1809,981901280825409620),(1811,131957436039345),(1813,47832447107091),(1814,1040435979809603750),(1821,1040457421293019305),(1822,136905304703060),(1824,423386197889835030),(1825,15034130528),(1827,614085967227608350223437562001),(1828,252559716987521837668862312452),(1829,563000534513369133),(1830,391858251249369095),(1831,1468229559052197894),(1832,436896996973273110),(1834,53332153114646),(1835,4612122915425703436319),(1837,7895918101014799630368),(1838,152464114477142015958780054190553332850734),(1839,74357719601440899416244374),(1842,8412679160296561352741),(1846,2028404386586195586886435954900998),(1848,60479649800254),(1849,1008926177124515936),(1850,262470492037476332790507159556),(1851,122105418783588137889505312),(1852,633901773675279406685503455420),(1853,454892702778335252),(1855,67077793480783),(1858,68727060881470),(1863,463904850171043881),(1866,1071983720276615337),(1868,963857190065283134),(1870,68725987008574),(1871,105011749855319),(1873,963883583378350217),(1875,1108003718115508390),(1876,262474119257666047147430658054),(1878,81922005590101),(1880,53332488618001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2675390 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd3a06cc2f901b1 0x30e06380c3024a 0x1c04061812507f9 0x2e4c48f40c3818e) (w 0x962092c4e5109e 0x7242ee80c915fe 0x20e462284cf101e 0x19543808333024a)) (q (w 0x7ec0d48c11188e 0xbe406387110682 0x1ec40e48c44824b 0xd040d4812501b2) (w 0x45406387110186 0x8da061c00705f2 0x96416982291d46 0x24e414e8bab0962))) (q (q (w 0x1bd419d8633136a 0x31e388834105fe 0x2ae00180c30155 0x236206ccb93144d) (w 0x23b43b3889f0c8e 0x36400188eb1712 0x235400188eb09ca 0x1e00380c30156)) (q (w 0x24ea055c6331b1d 0x253a061c1030212 0x395401440d98006 0x45600180ef0053) (w 0x2682092c69b0c35 0x22bc0c9804716ba 0x2fb444240478b06 0x307c48e8047031a)))) (q (q (q (w 0x1c8c4d68871022a 0xc48284e509fa 0x8e2023c0070a26 0x370443841158592) (w 0xc540e680c28453 0xd4634e86c6869f 0x37c072809d1275 0xd3e1a7888486df)) (q (w 0xf4e48289c910e1 0x25fc0d0c1990341 0x3954204c91d115e 0x2c6c1a744ff934a) (w 0x13fc07d8871031a 0x24741c784090b6e 0x13f402389a5043e 0x144c001890509ca))) (q (q (w 0x2fb46e54047800e 0x160c4c584e51a32 0x1dc49d421f8006 0x21321a7c11b0262) (w 0x87a204c9a11af2 0x1da46b7421f808e 0x14263458bbc89ff 0x146633b863b0be9)) (q (w 0x5c2014c0030051 0x1554054843b095e 0x2a642781f70136 0x26c117828f02e1) (w 0x1a0c2e6825903ee 0x249a257c7510e9a 0x161c2c685c906de 0x2ecc18b86f1095e))))) (q (q (q (q (w 0x24ec03785810152 0x15140c7834f01ca 0x73c310870b115e 0x375428c84088153) (w 0x6142bb870b17ee 0x2c5412c434f839e 0x13945ab834e86df 0x3bc054897f0aee)) (q (w 0x1082054c0030a26 0x19043a885fb091e 0x3943788b150d06 0xc545fa8317033a) (w 0x24741c7823d1432 0xa407d88710152 0x1c2c0e7821f134a 0x241427e80471316))) (q (q (w 0xa60038003115e 0xdba023c635041d 0xa344278bb317ea 0x209a054c2350472) (w 0xbf4187421f8206 0xc3e3278a00847b 0x31a21a7c5470051 0x1c479436f8aea)) (q (w 0x45632181148813 0xc6c08d823d0261 0x123e06789c0847b 0x8f60c68701047a) (w 0x12be6ea8b751075 0x1ce411f877115e5 0x8f40d384af0626 0x3bc5a1890b031a)))) (q (q (q (w 0x217c2bb85a11caa 0xa439189ad1286 0x2544204834f0bbe 0xe5c3b88686847b) (w 0xbec13d84910e3e 0xc6c2fc85f50dd6 0x18fc3808dcb17ee 0x3ab44a2834f839e)) (q (w 0x2602204c029047a 0xd3c06785470f02 0xa411e8409131a 0x292211ec0290a92) (w 0x242c4a689470746 0xd3e47989430b42 0xc541c786430c66 0x1bc03c44098a8e))) (q (q (w 0x383c1a781f9046a 0xe3c37585470812 0xc545fb831b109e 0x1026380851307fa) (w 0x4ac17d8a1907e9 0xe3c3b38d47062e 0x389c30c44af8e02 0x7fc200846b080a)) (q (w 0x4b452f8239046a 0x343c257834f0c66 0x213a0ffc0e501be 0x190c0968a5f022a) (w 0x1c3c454838f069e 0x456204854703fe 0x7fe6878547069d 0x6341a7cdc110bd)))))) (q (q (q (q (q (w 0x1d9c191831f0aca 0x69c2a3894303fe 0x1c014823d022a 0x1d74344861a83ff) (w 0x250c5a1890a8647 0x7fc319871f0ece 0xa411e87010a8e 0x242c5a189e283ff)) (q (w 0x8f40ff8a17071e 0x1d9c18741ff8052 0x2d0c6e0890b10be 0xc4c2a389430aee) (w 0x4540e481a703fe 0x1e0038029047a 0x2a60e78a5f0151 0x1e0148549000d))) (q (q (w 0x3aa014ccc10695 0x3ae2fc85f50082 0x45637386eb0636 0xc5417d81c904b1) (w 0x7b430541ff8632 0x199c2ae41ed8d1a 0x1c0018a1a847b 0xc3e3668a36800f)) (q (w 0x1d72204c54911b1 0x10843d544af8512 0x15562a3897c8a3f 0x10122aec54711f1) (w 0x2a428c807700de 0x14660e786210c76 0x22a22adc55b0b21 0x1a0c3274563839e)))) (q (q (q (w 0x1a2b3c74b07de 0xc4d2856f9716 0x1606156834a8aff 0x1e22cbc6890c39) (w 0x42410f407983fa 0x17265d38400843f 0x31c2107c28d041d 0x70c33845d586ca)) (q (w 0x17b62a4890a8387 0x2542301cb5b10dd 0x1c742e046058a92 0x185e26a86ca8c1f) (w 0x1e20c4c18912fd 0x1bf444f40798e22 0x4141a046438c7e 0x414087880a8cbb))) (q (q (w 0x199e37e871e8cbf 0x152405586fd1289 0x69c0d482308cdf 0x24e422582368d1b) (w 0x2d144c0444b83fa 0x15bc2bf80070a8e 0x10ac2138e748adf 0x10ae2128596884f)) (q (w 0x15fe2d48729172d 0x13942a28adf12fd 0x36606c80070006 0x25fa0e2c4170389) (w 0x105e48e876d0b42 0x322cbc43d0c45 0x193c109400d8736 0x63411f83910712))))) (q (q (q (q (w 0x1afe2608d868427 0x250a384c5a31af5 0x15bc3b2871d8a92 0x1d9c2f68b4301b2) (w 0x279a2b7c56f01b2 0x152447947278006 0x1d065a187268e6f 0x1c9a3aac549128d)) (q (w 0x1e0038757968a 0x22fa3b2c64f07dd 0x6d454d477f8a92 0x1e5614789188f1b) (w 0x17623cccb4513c5 0x14022ecc51d01de 0x18f447d4501880e 0x35ec42f463d91e6))) (q (q (w 0x33ac2d0818d11e6 0x286c4f3888d063e 0x286a3d1c71b0a92 0x109a3d3c71b1bb2) (w 0x286a213ca9514fe 0x328442f47a9871e 0x193c31e868b0f7f 0x20bc51c894d128e)) (q (w 0xfd42ef8d970c4e 0x22341c788e707de 0x152450d89e70256 0x1bec38d871f0f46) (w 0x1c6c5f58a1a8c7b 0x4ac2b387be8e3f 0x23cc4a6868b13ce 0x2f943aa8549111a)))) (q (q (q (w 0x1b9437d871b0e3e 0x1bac3d387110e1e 0x1c38d87a90c7a 0x20bc32740078f32) (w 0x17b222ec45d07de 0x13bc6a64007800e 0x1c3b385ec89df 0xcf45768532800f)) (q (w 0xc3443e88bc8acf 0x1bae0c987648c7b 0x1d2c1f6867d0c9d 0x1d5634c86c88e3f) (w 0x24ea3b2c18d1561 0x37c0918341040e 0x241467582f901ca 0x2fac0c688710e12))) (q (q (w 0x2d14475838f11ce 0xc4c988af01b2 0x48e39385df000e 0xfd4417864f0451) (w 0x8a61c788af07de 0x8a46e0818d10e1 0x2d1447582298aee 0x1402384c003000e)) (q (w 0x9ac48c85fb0aca 0x1bac14785018d06 0x1c0c45783ef07ea 0x1a0c1b28b508d07) (w 0x13944e482ed10e2 0x154a341c0031316 0xfbc1fa828f0a02 0x36c70b45018e06))))))) (q (q (q (q (q (q (w 0x14041b2881b1802 0x139434189050e2a 0xc4c585db115e 0x1bac1e945018332) (w 0x2a941f7882f1472 0x66428088eb071e 0x262c381870912fe 0xc4c988af0246)) (q (w 0x1a3c1874123800e 0xeac3b0875f0d22 0x140626285c0861f 0x391a341c0710261) (w 0x13f44d780ef091e 0xc4bf85770a26 0x15dc280884d032a 0x268420b800312fe))) (q (q (w 0x1c091876d0ed6 0xac42fc41238006 0x29c2158c7030be6 0x391c426448f8102) (w 0x10640ec85f88a03 0x291426586ca8d23 0x17cc39689cd0826 0x1c0c6ee46eb8bea)) (q (w 0x1c9e17f8e2c8e13 0x1e6652f8a19046d 0x2f9444786ed0dd5 0xbda375c6770e06) (w 0x1e6217bc41903a2 0x279a02ec08100ba 0x279a20cc4e515be 0x1c20c88eb0452)))) (q (q (q (w 0x10662ec89048453 0x233c3d1c1e904ad 0x2684272841901b2 0x1c11484170ed6) (w 0x309206cc0030246 0x1e4a091c18d0216 0x18e43754229818a 0x10666368552882f)) (q (w 0x25d222fc4d908bd 0x1bae4be8943082e 0x7c00a801b1015 0x131e0fa84c68f53) (w 0x1a6c40d47bf91f6 0x223c4e647cb8d86 0x104e2098abe8faf 0x24723aac4cb0ea9))) (q (q (w 0x1e00380d90006 0x1d3c06cc67d04b1 0x1d34376872f1a52 0x1f8e1678b948fb3) (w 0x10c23f9c7151cbd 0xa3436144318d32 0x9ac36547f58532 0x1e1c59885f5089a)) (q (w 0x78421547f98c6e 0x17d469d8a608857 0x1bec5f286ed0f0e 0x200631b86770ec6) (w 0x1e4a401c6251b29 0x1fb42e84807877e 0x1d243768b30901f 0x20b63c683069043))))) (q (q (q (q (w 0xe5243ec5a1162d 0xab4193488786aa 0x14060778500913f 0x27c04d829f0b2d) (w 0x165e01e8c9a853f 0x87a453c2f91819 0x11fc67f421f8216 0x1a46385869088ff)) (q (w 0x34a222fc76908bd 0x18bc21848a98e2a 0xfee1fd8aa68863 0x8aa1fbc3f719c1) (w 0x24b450a422b925a 0x192e1fc864a916b 0x36f202ec63500b9 0x351c0ff48cb8b4e))) (q (q (w 0x1e761fe879c83ff 0x2721fcc3f91d51 0x63411f409d802e 0x45636d8114847f) (w 0x8f2225c6350895 0xa5c14f423d8ca2 0xa7e1fe886c852f 0xcca3cbc6f10f2d)) (q (w 0xea468f433387fa 0x1efe12387be90db 0x9123fcc6fd0ff1 0x1c0c28c4245871e) (w 0x276236809c8a33 0x1efa121c18d0485 0x1c3c70d42c5858a 0x1d3c39780d88f7f)))) (q (q (q (w 0x1d0400340d98e9a 0x1a3c345864a800f 0x1ac613386b08c97 0xd8a059c0b30d2d) (w 0xe2c5d2413d827a 0x36c46c46978e0e 0x12840fa823691a3 0x1c1c66a838b109e)) (q (w 0x7fe42781fe8943 0x2a54308842b0ec1 0x121c210442b8b42 0x1bd419f44438886) (w 0x9cc59848d78dce 0x1d82139c5db1006 0x1bd434483450732 0x1094077861f0c3a))) (q (q (w 0x168438a8a950a3a 0x7fe38381fe91db 0x1c1c4278c9304b1 0x1bb436f874c9203) (w 0x2fe14e80be922b 0x1f1231ec1b70c79 0x146a48bc5d11332 0x1fa43f68e4f0aa2)) (q (w 0x7ce02481f28aa3 0x1fe23f4c6a71445 0x1fe62ed87630cee 0x71e2c4858f038d) (w 0xfc61f882cb1231 0x24660d581a90681 0x1184493c1a30b89 0x15ac2bd878f0b42)))))) (q (q (q (q (q (w 0x31da49ec937132e 0x183e2e0860f09d6 0x252e290864b0011 0x13ac4d984a30621) (w 0x36bc28e85210012 0x962188c5a119fa 0x1a9c4c3495d8406 0x24cc45a496d8cc2)) (q (w 0xf4444f83d4930b 0x2464403489f8ba2 0x25c0b848078e2a 0x161c2c68e229233) (w 0x1b5420785ea8b0f 0x176c3148a8e8b1b 0x5c425480b68bd7 0x1e541fa46d5812e))) (q (q (w 0xc94063479587de 0x24e2063c1fd0bfe 0x1e6319807900c2 0x2aa192c28f04b1) (w 0xadc2e840ab8ece 0x18744da8668930f 0x26cc3ad83990d12 0x1c542d088ed0d9e)) (q (w 0x101420089388c3b 0x2fe05f8e948cd3 0x23b61b483790f89 0x261e1e8898707ad) (w 0x16a427587290ab1 0xdb41bf87c48b53 0x261c11d8326931b 0xbbc1844327913e)))) (q (q (q (w 0x188c37a8e2c913f 0x26cc21286890732 0x1c5428e85210012 0x1a245e2851a931f) (w 0x10aa4ccc7611366 0x1482215c5a11366 0x266e07e832f00a2 0x1b9437687210645)) (q (w 0x1c8469a86e88647 0x1c8468a86ed0de2 0x24c60db8930936f 0x26e610180ef131d) (w 0x11d400d801f07fd 0x18724dfc41f0836 0x18419d49c183fa 0x6dc0d880049393))) (q (q (w 0xde41b48916800b 0xbb40024917930e 0x18d44e04005925a 0x27462768abc9383) (w 0x27961d681e31589 0x17f24f5c57b1459 0x1c4fa45fd820a 0x28065cc8ad693df)) (q (w 0x274417482870f8d 0x13b407a8e2b0182 0x98c1768b0f0f1a 0x32a207aca1d1506) (w 0xbb407a82e981fa 0x14543c5822281eb 0xd2419680c103ce 0x3d41d48d7f1a3e))))) (q (q (q (q (w 0xbb450e8b0f036a 0x1d7c28a82228183 0xea43958d1f065a 0xbb4174878d0f16) (w 0x88e0678c5c81eb 0x1456382863d11e2 0xfb2411c7c71045 0x1e5c31886bb0672)) (q (w 0x1d343ec874f136e 0x154c3c943398e2a 0x206c4dc87928d77 0x1e2a1edc3db0722) (w 0x5c23cbc0d101ae 0x1e5c4c645cd8b9a 0x200a3ecc2e90f2f 0xa5440d49b78e06))) (q (q (w 0x7024dcc3f307ea 0xbc466941c181ae 0x20453e4a03861a 0x5a425b85b2940b) (w 0x6344eb416d82da 0x19dc3128272896f 0x281e369851a84e7 0x1e4a111c22315c1)) (q (w 0x15840b84a11824e 0x158604a86d502d2 0x69c1278a9f10f5 0x1b560e48316849f) (w 0x754287c50f0bf5 0x193c37886d49427 0xe3c16e8a330e3e 0x1c7e0c688e68dab)))) (q (q (q (w 0x239e123824b078d 0x63450ac0e9063d 0x288e26288429437 0x35ba513c50b0f0d) (w 0x1a6428589bf0e5a 0x142e33b8da11b32 0xbb44f287d91439 0x1b1c26589428fb3)) (q (w 0x16242c78e730d3a 0x28de31c89428997 0x132c1c886771042 0x1c141c4881b139a) (w 0x226437586771132 0x17a265c5df0d4a 0x17e3828511019e 0x28e2fd80a30a21))) (q (q (w 0xe2440d89cd06a1 0x1c7c116827086a3 0x2264181873501d2 0x9c60748318845b) (w 0x1c141c78be50de2 0x1b1c26988408dd7 0x1eca38fc2a30572 0x1bbc1c7870518ba)) (q (w 0x206c06c47b39476 0x28e609d88f881b3 0x28ee2c4858f1ce5 0x1b1a2b1c38f0ac5) (w 0x3ec72046a38d46 0x24066f48900947f 0xac615884630841 0x1f12522c2cd1035)))))))) (q (q (q (q (q (q (q (w 0x24cc3c54a478752 0xbbc178802d1a4e 0x3154478830d0dae 0x1f62525c1b719ae) (w 0x315466b87d9925a 0x295617688bf036e 0x103a52bc19513ad 0x33243ed863d0fc2)) (q (w 0x170c67487cd0aca 0x1cd442f8179191a 0x335c6ff85d7000e 0x2b240db8ce70902) (w 0x1a942898af5117e 0x23cc25b890a94bf 0x297e52f888d14c3 0xf6c2e185650671))) (q (q (w 0x23cc48589d702ea 0x144c57a8705128e 0x298419cca5f111a 0x22841dd88b087b7) (w 0xf6c0d4888310fe 0x29544a18a5f0672 0x292c5c34339928a 0x373445f818506ea)) (q (w 0xce64a289430672 0x3a43d98ded0499 0x1ece1de83f287b7 0x91c525c2cf1699) (w 0x23641ed890a94ab 0x24421edc3390b42 0xf6c19c88df045a 0xce613f88ec845b)))) (q (q (q (w 0x171a1edc8ed1ced 0xa941ea4a5f8af6 0xe7e1ed839f14c3 0xf6e64687ed1415) (w 0x36bc505c5c50346 0x168467e818514f7 0x24844a488bf151f 0xf5a116c943045a)) (q (w 0x8b44a2492191da 0xb8404b8b4c845b 0x8b62a0822c9537 0x10ba51fc3af147d) (w 0x181c14484a30166 0x1d84534832b152a 0x39441d180fd1366 0x18bc3aa40b38b42))) (q (q (w 0x10be1d28a6081fb 0xe3c0518415117d 0x28ac37686ef0722 0x28e33b87051ade) (w 0x134c05b807d117d 0x20c442a82e1012e 0x170c0ba818302f2 0x16840518565038e)) (q (w 0x20b2051c22d1172 0xbb417489d10752 0xd443da887e8947 0x5d45b384f28eab) (w 0x12b426984a90b8a 0x128c48587550976 0x373402f8415137e 0x1bbc372867719f2))))) (q (q (q (q (w 0x28ac1b2872d0e5e 0x35bc390875f0732 0x18e446c47558b42 0x1c141c783911042) (w 0x26fa3daca2b0cee 0xb3c28886c709a6 0x20860c1883701d2 0x12ec36086391215)) (q (w 0x235448088210b8a 0x1a243aa87b51106 0x1bbc390872d0eb6 0x168433b87051ade) (w 0xba467d878c8d83 0xbb44e884a3060e 0x2fec40d44a399f2 0x2a6c429475582ea))) (q (q (w 0x11d40c181790042 0x1d5400e80130032 0x5d42c785890722 0x640c1802088eb) (w 0xb843eb801d0026 0x1c843ad86890d8e 0x168433b847517ca 0x2d413c8b4c88eb)) (q (w 0x221c1ab816884f3 0x9e416c8395872a 0xd9425188ef0216 0x346c3ad47558606) (w 0x2f94447872104b2 0x216c04b8a550eaa 0x328c0c18179106e 0x168433b84751106)))) (q (q (q (w 0x5d42c785891b9a 0x21ec1a880d288eb 0x143c43d4351871e 0x1a2436387d7034e) (w 0x1bb437887210eb6 0x19dc382835117ca 0x9621a8c58f0b12 0x223c37686f11426)) (q (w 0x25c52a884f17ca 0x60c0bc883710b6 0xd4444188d51946 0x17040ba84bb08ea) (w 0x15942c4858f0b86 0x168433b87050d82 0x5c2051c22d0146 0x12a4269882b043e))) (q (q (w 0xc4c288421f895a 0x1b1a189c7051886 0xf5c15183519156 0x19dc3ad8689030a) (w 0x28ac1b28d6f0e42 0x159456844758b42 0x28e11680a308ea 0x28c11686eb0995)) (q (w 0xb3e167825888eb 0x28c02f84151285 0x17e1168d6f0dde 0xe6410f8d531081) (w 0x37dc1e781750302 0x2dfc432871f07ae 0x165c20f89bf0d3a 0x237c6f4884f0626)))))) (q (q (q (q (q (w 0x1bbc390872d00be 0x226411686771ade 0x28c23a8911118a 0x62c13c405f86ca) (w 0x219442084ab0972 0x2e1415182b90e3e 0xe5210fc365170e 0x25c085827904da)) (q (w 0x5dc420886509a6 0x23e410f81750302 0x237c13989770372 0x87e48888c50cee) (w 0x60442084d314a9 0x219404f83d702ea 0x213c34e871f02de 0x17c2c78a3b043e))) (q (q (w 0x8b433b870506ca 0x11d448888c51132 0x28dc365405f8146 0xf5c151871f0956) (w 0x96451b8d0882df 0x2194269809714aa 0x5d40c081771082 0x226433b837502de)) (q (w 0x23e4134834482df 0x292a10fc3990746 0x5d40c0884109a6 0x78404f821f07aa) (w 0x1c7c5bf821910ca 0x7640ea82590d3a 0x5bc46f850f035e 0x1bc4390858f1476)))) (q (q (q (w 0x223c51586e50dda 0x11d4488805f17ca 0x19dc0518899118a 0x354202fc705045a) (w 0x20c442a809f92f6 0xe2440d818302f2 0x28e0ba88771172 0x5e4419809f10ad)) (q (w 0x21ec1c4881b0306 0x154c451409f91aa 0x22e443b813b116e 0x2540c880b482df) (w 0x25ec0b78855043f 0x2ba41c4881b1062 0x168443b88cd1172 0x9a62a08944845b))) (q (q (w 0x862189c3651262 0x339c0f9c22103e6 0xeac3e381b30566 0x215a0d9ccf9147e) (w 0x11843dd81b3043e 0x9fc4bd8c8d0fda 0x2ba41c4881b1066 0x23a447088d510f6)) (q (w 0x17140d1822d0626 0x126424584770cc2 0x33e46e6827b0d0a 0x48c43341b38b42) (w 0x244c47d881b02f2 0xd9449884a3113a 0x28c04f8dcd0b42 0x122c24c81b302ea))))) (q (q (q (q (w 0x27e330827b0d0a 0x186c30c82050879 0x231c051c5410c9a 0x233445c8b971036) (w 0x26220d9c51310ee 0xd9418985150d4e 0x2362102c5a10b8a 0x6cc102821f8a82)) (q (w 0x1c842d0875b0d12 0x1d2437286ed0dde 0x8b638d809f0e0a 0x22744898c011035) (w 0xd94251851511f6 0x3134051881a8627 0x5d418988d510f6 0x1d6c34481b3045a))) (q (q (w 0x1bbc39085a11b9a 0x1d2453686e50dda 0x1c6c3828513013e 0x28e00389fe813f) (w 0x27e02f809f071e 0x25ec04c81951699 0x171441884bb0367 0x8b643b846315d2)) (q (w 0x129c266864d0c31 0xe564bd8099169a 0x8b40ba81831062 0x2e5c1c8881b118e) (w 0x118c43b88cd1172 0x6cc419422d8b42 0x12ec26283911036 0x171447488d510f6)))) (q (q (q (w 0x1d6c344822d040a 0x1c8439786ef0b42 0x118c52186e50dda 0x20ca0d9c71b0e0a) (w 0xe4440d8183072a 0xc4c46a887b189a 0x1a2411681b302ea 0x1c6c2d08dcd0eb6)) (q (w 0x1bc437786ed0dca 0x118c521872f0e42 0xe3c4ff41b38e0a 0x1c04f81b3040b) (w 0x2645a6409f80be 0x12ec418809992f6 0x170c2e081750306 0xe241c8881b1676))) (q (q (w 0x144c43b88b9038e 0x26120d9c58f0aca 0xbb417889bb01ae 0x31540bc830d0dae) (w 0x71e48988d5036e 0x34c62a87e91261 0x22d2069c809103e 0x26ec016893302be)) (q (w 0xc3436b8a6905e2 0x128c47881b718aa 0xe2404c881a82bf 0x20cc43d80998722) (w 0x8b625d88e9098a 0x22744c480991445 0x3734069822d02be 0x17040ba84bb038e))))))) (q (q (q (q (q (q (w 0x8141b285a10b86 0x15942c4858f0366 0x26602f8007013e 0x20c204fc19507e1) (w 0x21dc382809f114a 0x1c843af8399119a 0x144c59d87050e9a 0x20c43ff885481a7)) (q (w 0x15942e1818302f2 0x21dc45c8b3b01a6 0x88c31e40d38a26 0x3443c741c78e0a) (w 0x11e436984611266 0x2b8466b85e91996 0x166c2cf81b7117a 0x22f40a585c30b8e))) (q (q (w 0x27c42142059262 0x168444e898915d2 0x2ba404f88328447 0x88c0e388e910f6) (w 0xe64377874f0cc2 0x1d3439085a10ebe 0x5d438c41c78e0a 0x9c438285a1038e)) (q (w 0x34c382874d0de2 0xfba0e3c05f0132 0x361c474422382ea 0x17a42f381b708f2) (w 0x1afc4c4422d9366 0x1984342825b045a 0x26cc39086cd0e96 0x33e46e6875f18ea)))) (q (q (q (w 0xe64111422d8b42 0x16842e185c1045a 0x170c0ba824c8447 0x71c2b2858f0446) (w 0x2642d080d30e0a 0x1504485409980be 0x1fb204cc09901a7 0xf5c4c386ab14fe)) (q (w 0x71c1ed88cc838f 0x37342e28daf0346 0x6142d08cfd19f2 0x71e02f809906ca) (w 0x1544275804f1529 0x96c18885d1145a 0x22dc374820304b2 0x283c1cc8689118e))) (q (q (w 0x1cbc3af875b172e 0x24542c086f10e42 0x15944b681a30e9a 0x22ec2e185c51b5e) (w 0x61467e88c910ee 0x1c1428988cd1676 0x245c64687ec8447 0x29ec111422d9b5e)) (q (w 0x168467e8cf91b9a 0x17c04c81c7030a 0x71e2a088f28133 0x26ec484804f0a35) (w 0x2be432982850dae 0x53435786b50612 0x310a111cdff0b7e 0x9e4018868103b6))))) (q (q (q (q (w 0x2154126c0950322 0x20c420a82cb02de 0x171457488bf0976 0xe4443b881b0b42) (w 0x5be45c838f0366 0x1eca0d9c541117d 0x20c442a83118596 0x5bc0ba818302f2)) (q (w 0x21dc46688b91036 0x1b5c07c878482df 0x2be418380d701a2 0x9fc3f88a2d0362) (w 0xd94456881b191a 0x3e62d08daf1b9a 0x35c06880490455 0xacc57c82210432))) (q (q (w 0x37346468a2d0362 0x17140d18daf19f2 0x8ae2d08ae90756 0x2922189c81b04fe) (w 0x17ac11588a10762 0x3e418981a7111a 0x17140d18cf90756 0x48c40d40f98b42)) (q (w 0x128c456890310de 0xc4e2d08dcd06ca 0x71a1cac54110bd 0x32b45cb41c78246) (w 0x71c1ca43f19492 0xd942d08dcd0946 0x95c2348b96838f 0x323445084611492)))) (q (q (q (w 0x206c0d3888d0bd6 0x68c07c8313038e 0x33e425185c51b5e 0x3e61b285a11b9a) (w 0x28fc46983b91145 0x93442b41c78596 0x12ec41982cb038e 0x170c2e28ae90aca)) (q (w 0x21ec40d88d9082a 0x5bc2d080f911d2 0x228a07cc38f0722 0x80c45841c78596) (w 0x5e4091886e849b 0xc4e45689031036 0x13cc42c8553038d 0x2f843688da4838f))) (q (q (w 0x88c2b58af90612 0x37342d0857b029a 0x23cc25d80728447 0x320c04a82230b82) (w 0x5d42d08183106a 0xd9439a81c70246 0x5e440d83910712 0x42c61e40738626)) (q (w 0x21fc0bc8853038f 0x373425180730352 0x215a039c3650b42 0x5e440d88330622) (w 0x177c039887b0306 0x3e40ba838f02de 0x1762039c05f0132 0x3e65cb80998d9e)))))) (q (q (q (q (q (w 0x1652039c0730145 0xe6404f884b0a82 0x15943a687210ebe 0x22b438285c30b8a) (w 0x5be02f80730b42 0x128c06083050fb1 0x3062d08cf91b9a 0x1504446809f1075)) (q (w 0x1c843af83990e0a 0x170c57485650e9a 0x1cc2d0870502de 0x23a470c8902813f) (w 0xc161038e2c82df 0x27441a4878d0fb1 0x168425182ed1336 0x23fc3b284f28623))) (q (q (w 0x24dc188446982ea 0x23a2188c8cd132e 0x28fc188886f1436 0x22b42d084691206) (w 0x11d60038a0c8623 0x11a43b2817910a5 0x11d60d980c108ea 0x5d40038a1513d1)) (q (w 0x6ac138887a8917 0xc4438284750916 0x1ce04f807300be 0x28a04fcd4710f5) (w 0x24dc1ed407380e6 0x68c6d78cfd132e 0x17c46685a10b8a 0x17e039818500e6)))) (q (q (q (w 0x37342e284bd0459 0x17c0c285a119f2 0x2202fc9ef00e6 0x1a2c5dc85d90a2e) (w 0xf74126881a80e7 0xf4415b800c8357 0x130452f400d87ae 0xade06b8cec849b)) (q (w 0x28a188c45b11e2 0xf6e2db805f0ed6 0x1b4423e8d07198d 0xf761bf8e7b117a) (w 0x1d4428885411939 0x9c418a86f10dee 0x1c474879f071e 0x54418844758e0a))) (q (q (w 0x205c3ee847508b6 0x26240d187ed0fe2 0x24b40038735132e 0xc320d1c56b0aca) (w 0xade0db88f1056e 0x251c62d8bef0171 0x1bd437b897b04ea 0x1a5c18a8a1718e6)) (q (w 0x6541c788f304e2 0x223441d88d919d6 0x1504382864d144a 0x22f2188c71b000e) (w 0xadc1b2815112da 0x33e43f887dd0622 0x15944968705000e 0x12f426282690976))))) (q (q (q (q (w 0x15ac6d781b30346 0x1df41ed85c50b86 0xf6c2db805f0e36 0x17042d483dc82a3) (w 0x57c0a7814b028a 0x9d425d8c9482bf 0xc542e0881f12f6 0x15942c4858f0d2e)) (q (w 0x23a43cf8475071e 0x246c425886f02be 0x1c39a88ad1312 0x5d449683db0366) (w 0x57e0a881790306 0x68e0a7814d0619 0x6dc62a8a0311e1 0x3fc2ac889a856f))) (q (q (w 0x1b4436b82f11376 0x52c0a28e7b161e 0x2b541108049056e 0x170410284c10d5a) (w 0x24b40db8cd70346 0xbfc4ec404982f2 0x1c541dd81ab067e 0x1d4413b819c81ff)) (q (w 0x1a5c18a86f112f6 0x236442f838f04e2 0x1cd412785411076 0x3a44f4414b8e0a) (w 0x5e40c1814b0347 0x6cc0a8815f0092 0x1df42e08565000e 0xf6c2db805f0e36)))) (q (q (q (w 0x25ec13a80b48297 0x1ea404b8697062a 0x223441d88d910be 0x163c3a38541144a) (w 0x27fc00383110b12 0x1c024814b0976 0xf6c0d985b700be 0x5440bc818302ea)) (q (w 0x92c4ec404982be 0x260c3c981ab012f 0x42c19d81e104ae 0x10aa0a5c89d0776) (w 0x15044ec864d0732 0x23844c1838f0d2e 0x52c47d80c10f46 0x2274489884310ce))) (q (q (w 0x60c0bc815f0092 0x16dc02f871b02a2 0x4c2024c3db0366 0x1684024414b80d6) (w 0x37fc4e886588093 0x5444dd899a82a3 0x5464e88dff0f1e 0x57e260857b0b81)) (q (w 0x282a102c4bd1949 0x36bc67c824f99fa 0x89c4cb42b7830a 0x16846ff82b6844f) (w 0x93a024c0490366 0xf5a127c1850b42 0xfc215bc379055e 0xa1e12b8a49050e))))))))) (q (q (q (q (q (q (q (q (w 0x54a178c5411299 0x21c5dd87e104ce 0x58c21387c50566 0x794367872b01e6) (w 0x29245cb82870012 0x1fb434587a304ae 0x171425e87d10fa6 0xeca043c5c30ad6)) (q (w 0xfac115897b068e 0x1b3c4d98b7b0732 0x147402783f881e7 0x6ac07941538a36) (w 0x251c0ca80c111e6 0x1314446883b11b2 0x52c62d40f38b8a 0x3cc0ca838f01d2))) (q (q (w 0x148407785411076 0x138c3ad86ab08e6 0x1f9404381530d9e 0x33e43e887cf0fa6) (w 0xbc426284bd0146 0x170c2e285650ad6 0x6cc1ed85a1125a 0x36ba043c5b700be)) (q (w 0x2762043c0870b42 0x3ce1c7827105f6 0x25e1dd80970f25 0xbc20b1c14f0445) (w 0x17c00389ff0ed6 0x26447941ab8b6e 0x272a04cc7a3172e 0x14402585c102c6)))) (q (q (q (w 0x11cc1fc86ab0002 0x1c14079400182be 0x30407f88f28097 0x1484077804b11b2) (w 0xe643d787e50002 0x26cc3ad87ed0f9e 0x1cd436784eb0c92 0x22340af8cf9125a)) (q (w 0x5e442f81831076 0x812000c099128e 0x15ac46c8153071e 0x12e0af873502c6) (w 0x16a41cc813302d9 0x12f40a9854d18ea 0x33e42db85130b82 0x12a060c51d01de))) (q (q (w 0x26400080c10aca 0x5e40ba870510be 0x177c2a0815f19f2 0x17c02481b30356) (w 0x62d080870b6e 0x42db800b00bd 0x170a000c1ab0d4a 0x93a005c59b0ad6)) (q (w 0x22fc2d089491b5e 0x6142a08001125a 0x138c6dd40018002 0x238c70c88fc8093) (w 0x31d44d98d868097 0x21a4450821280bf 0x281414c86c8810f 0x84c06c885f0c8a))))) (q (q (q (q (w 0x223204cc2dd0ed6 0xc1a060c1a9140a 0x6bc0ba8a1d164e 0x191450282391372) (w 0x215c42f82ed0102 0xb7451f80c10426 0x42db81210ed6 0x8416d822e81e7)) (q (w 0x22b444684c50102 0x4c00c81a70352 0x53c22440ff803a 0x24f20a7c5c10267) (w 0xd2a0b1c9890382 0x6ec4c68be1194e 0x35c0e08a1d1506 0x323422a87ed02a2))) (q (q (w 0x36bc49382ed19f2 0x24b42e1816302db 0x58e176899b13a2 0x1fac63b857f0c1d) (w 0x11a0d5c5c119f2 0x2dc11c822f0122 0x6bc16d807f058e 0x70450e8843128a)) (q (w 0x12ec0d5815101ae 0x60c1ca81330b82 0x266c51f8321125a 0x58c178817505da) (w 0x27a400080f30e6a 0x42db8121000e 0xc1c06b858c808f 0xb120b1c1bd061a)))) (q (q (q (w 0x58a0d5c9450c8a 0x1fb451687dd131a 0x28120b1cc8d0fe2 0x58c0d541bb83ea) (w 0x36404c827f0756 0x36bc25d85650182 0x1c49385c50b86 0x26667c876b125a)) (q (w 0xac02781791169 0xc24183851b017a 0xe6453489b314e6 0x5d41fa83f306ca) (w 0x16dc09087050132 0x416e876b008e 0x23640dd80d8809f 0x84c27985c30aca))) (q (q (w 0x13c469887b14ae 0x16dc09087050ed6 0xfaa027c0470002 0xec43b040999036) (w 0x26440b18695017b 0x253443789c10756 0x36bc67c89891206 0xfcc14d881a8183)) (q (w 0x1ec0ca80b707ea 0x1cc422416385b6 0x20d441d88431382 0x84c0b180c115d2) (w 0x249c2e284bb01fe 0x11a2060c92d000e 0x58e45689030626 0x5e410982a710b1)))))) (q (q (q (q (q (w 0x5e404341ab82ea 0x21fc446805d00e6 0x6ac1248255113a 0x13c00080c102c6) (w 0x1a9c2f3405d808e 0x1b4c0e0875b081e 0x1f6c0a986d70d9e 0x171467c8c8d0f9a)) (q (w 0x283413480731b5e 0x21e496892705e2 0xb6c03d85610131 0x212c08583bb0133) (w 0x33cc0bc818310de 0xf242db8735115a 0x1cc43440c182ea 0x54e42f88671382))) (q (q (w 0x95c42284110131 0xeec61e81e103fa 0x5e40c181530216 0x28340ba85b70a26) (w 0x144c02e80870182 0x11c0278001000e 0x12c4e088d880bb 0x5bc47088d300e6)) (q (w 0x484023804f00ba 0x1f12023c0010b6e 0xe6c3c58e6d1a3a 0x11fc015828304ba) (w 0x2a0c18383d707a2 0x2cc4ff402b85da 0x12e3528047000e 0x2e145518cc311d9)))) (q (q (q (w 0xa0c72e404f99f2 0x32341ba8b8707a2 0x1a9449689ff19fa 0x36bc2e2892719f2) (w 0x191407484a080bb 0x242c47788d50102 0x397449040739106 0x3a41fe81ff04fe)) (q (w 0x1c1464687ed13d2 0x249c67c86a5125a 0x1cc67e85c51b5e 0x11c025800700ba) (w 0x6144ff404b8002 0x11c003804b00bb 0x1ce02380a28097 0xbb44cd83750055))) (q (q (w 0x170c49680010422 0x32015c07313a2 0x1fb4043c1ff0672 0x214c42b84bd01d2) (w 0x306496886f10d6 0x236403d82c703fd 0x54e2a0888d1076 0x1fb4006866b11d9)) (q (w 0x54c07488e5001b 0x24b417884bd098a 0xff404341538976 0x20cc42380e90fda) (w 0x62c17884bd098a 0x1c1400580c102a6 0x36bc2e2892d0002 0x1cc05d802b010f))))) (q (q (q (q (w 0x1fb4027402b8096 0x12f42a0892d1292 0x11c069800b05e2 0x13e2e2804b1b5e) (w 0x20ec42f810b1ba9 0x3062a0807391e6 0x1aac06080cf0b71 0x3020a9c375170e)) (q (w 0xbc426281530346 0x171401580d3009e 0x12c0238001000e 0x11c003805c8057) (w 0x1dac6f9402b8056 0xdd406b8a82808f 0x19dc02389fe8097 0x5b446c40478c76))) (q (q (w 0x484178892d0e6a 0x12ec02380a30b6e 0x4003802b0b8a 0x1a94059404f8a82) (w 0x115402581508147 0x2ec05182f1010e 0x24b42a08949009e 0x12ec0a788d48097)) (q (w 0x1c28c804701e6 0x12c0c2802b0002 0x21e09989e8809f 0x6741cc825b00bd) (w 0xb6c163881b07d6 0x217c41d815f00f6 0x3fc2a082f11292 0x48404385c10976)))) (q (q (q (w 0x5e40c1804f00ba 0x16dc003804b02ea 0x1472025c92d0002 0x4c4077865f0092) (w 0x8bc0e585528093 0x38440581fb0906 0x65416d804901ce 0x242c2ca883b00f6)) (q (w 0x22343828007008e 0x120a023c4bb0a82 0x289440583750a56 0x203a024c0e701c2) (w 0x306c03984bf056a 0x23645c3837507a2 0x1c2b580491c42 0x11c4a48daf125a))) (q (q (w 0x1594025854111e6 0x401585c50b86 0x104404c80208057 0x42c52080e701c2) (w 0x144c1ca80c10776 0x60c506800713fe 0x1c0ba85b702f2 0x4025802b030a)) (q (w 0x1dac36a40018b42 0xae32080a88043 0xe3c20c876b1465 0x1263fa8a7c808f) (w 0x12e3cc83b50e4d 0x2c8a000c00113dd 0xb6c590404f876a 0x17e1d283ce80bb))))))) (q (q (q (q (q (q (w 0x1ce0fe87151479 0x21e73d879718a9 0x28b204cc7890f91 0x44a740a3873a) (w 0x298c18740a98a86 0x25ac29b89488167 0x30654b85028177 0x3712069c7630a15)) (q (w 0x78c1e140e186fa 0x3ce09a835281cf 0x3fe4c0876f1345 0x4d66ad849d140d) (w 0x1a642948ba70879 0x53e30d861f0682 0x186c30c80630411 0x54e1c389cc82a3))) (q (q (w 0x58e60387c1102a 0x243a0b6c29517a1 0x20320b7c90d0002 0x25820d1c001000e) (w 0x3e44ac41ab8a7a 0x188c0d4895c8377 0x1c71141bd8bb6 0x1c4fc41cb9a56)) (q (w 0x16dc4f7895283cb 0x14f42db853503ca 0x7fe06d8a8283cb 0x8162d2868f0ec1) (w 0x4e2104c3910c9d 0xfea09cc72f0712 0xab46674213804e 0x1c47a42238556)))) (q (q (q (w 0xc487422b91ee 0x1f1c40c86748493 0x95631385f8849f 0x80c3c9829d0fe5) (w 0x1a240d24269848e 0xbfc4e642719116 0xa1e01b8aac84ff 0x8d470f80770cd1)) (q (w 0x255214dc5fd03fa 0x187a155c0070002 0x199a156c1a9035a 0x152444642b58c6e) (w 0x19dc4db42c5915e 0xbc64d38a74858f 0xc3600185411019 0x202c009801d0032))) (q (q (w 0xb1400c8013003a 0xc3e53c8824858b 0xbb406a80dd04a5 0xc46274850281bb) (w 0x14dc40540d581aa 0x64009801d0627 0x6400e8013104a 0x2c2c28142c5858a)) (q (w 0xe3c383809e8673 0x69c5be409f90f6 0x68c18741ad835a 0x26604c82c08347) (w 0x1822160c0031275 0x27a187c60b1aae 0x121c05c43478606 0xce21bcc4210926))))) (q (q (q (q (w 0x169c73943898b06 0x11c42968a750a6a 0x100c232846b0802 0xa6435043958a26) (w 0xc3a1cdc61f0c32 0x1fec1fa430f8fce 0x16641ca43c387de 0x1524186893a872b)) (q (w 0x119423583131a56 0x11c43d482c508e2 0xc36162846508d6 0x2ff2189c0031019) (w 0xa451643db84d6 0x16142b88371070a 0x63c04e40299786 0x7ec11743dd8b62))) (q (q (w 0x8f41c2873a87e3 0x39fc014423d8f8e 0xa6331872315b2 0xfe606f80e51049) (w 0x103e082810f1049 0x2092208c0e91b11 0x209203ac07500d6 0xf5a213c06f00ee)) (q (w 0xad20bdc2b902f6 0x17ca224c7110ee2 0x1cc409e445b8cf2 0x11964e68776827b) (w 0x95637e85db04a9 0x2a02234c38f1bf5 0x26c42e3447186fa 0x19fc30b44738aea)))) (q (q (q (w 0xc3e18787c288eb 0x14a41348bab0fe5 0x1d842dd83d488ff 0x17e42488286890f) (w 0x39a0e8c1d10bea 0x9fc1f640e785e6 0xa1e231839a84ff 0x1f5a245c6fd1b45)) (q (w 0x1702248c2cd1036 0x1c5c2964499897e 0x1dac24844a1823a 0x128e2d38b168923) (w 0xb2c0c8809504f1 0x1bdc19b852c8323 0xc0408b834084f3 0xdec1d944ab8e2e))) (q (q (w 0x155c1458349145a 0x1fb43ea87230ebe 0x61e1d181868767 0x2212256c29d0d41) (w 0x124c21044bf831a 0x126c09a403d807a 0x124e2d08926826b 0x130608781051019)) (q (w 0x9b61aa826d0649 0x7f431980331571 0x1b4c1714033839a 0x1af2171c5210a36) (w 0x2bf2192c715086a 0x176c0ea85f504f6 0x2a42265c6290e16 0x22a401f825909f2)))))) (q (q (q (q (q (w 0x1c5445986870862 0x33541aa8792807f 0x1c5437c80c90196 0x8a466a443185f2) (w 0x964218835906ba 0x1be406583448453 0x80c4408733053a 0xfc233822904a2)) (q (w 0x1c2c17c87151166 0x176c19286911026 0xd1201fc4cb0c52 0x1c541018881053a) (w 0xd561aa8cd48453 0x3241aa80cb1829 0x31460a40c98e16 0x1be41ac835d19aa))) (q (q (w 0xbe42ed87150192 0xdf448640c98e16 0x9ec06f831c86ab 0x80c12c81d50bea) (w 0x7438582f90bb6 0x3141a043598192 0x10c638a835905f2 0x7542fa827b0639)) (q (w 0x1cb400f427b8e16 0x11143d5401f8826 0x1be400f873308ce 0x8a408b80cb087a) (w 0x10c413d8259024a 0xd6449a861b0962 0x1c5400b801d0192 0x7e38582f90bb6)))) (q (q (q (w 0xc7412c84fb1839 0x10f4075867b08da 0x3c0ec86910bea 0x69441440c98e16) (w 0x45e2398a2c8197 0xc74343838b04b1 0x17d4075841d04f6 0x76434880c90bf2)) (q (w 0x22040d482070802 0x176c38a861b0c32 0x32600f870b05f2 0x104075832507fd) (w 0x176c0ea827b0bf2 0x9ee00f870b05f2 0x1c541038ba71269 0xb021acc2f90bb6))) (q (q (w 0xe6c2f986b71892 0x11ac406882507fe 0x176c38a83590802 0x229c064801f0e16) (w 0x1c2c6c540c9858a 0x26fc22d801a8583 0xd141ae86f909e2 0xbe430a843d00c2)) (q (w 0x22a416082590e16 0x1c5406482c50bb6 0x2cb41ff401b8d32 0x30a440943598bf2) (w 0x7642018d0b0cee 0x6c30f820706b2 0x176c38582f9003e 0x17cc38a80c9058a))))) (q (q (q (q (w 0x187c10383591a16 0x7c38585db0036 0x6e38a80c9058a 0x81c20081d906b1) (w 0x1c2c2ed861b0c32 0x1c5406482c5003e 0xd640ec830c8827 0x8a45d543598e16)) (q (w 0xd64103893500c2 0xb1400f82f90bb6 0x32a114c4130192 0x17cc33b803f0a76) (w 0xc943488415104a 0x104c34482290036 0x7c38585db0192 0x1af201fc5310037))) (q (q (w 0x1a1a064c7150872 0x17d400a838b0d32 0x104685841d063a 0x32e38585db07fe) (w 0x1be439083950eb5 0x32c2fc81d90806 0x1a2413d825915ee 0x187c30c82ad0406)) (q (w 0x7c38582f90e2a 0x176c00d80c9007e 0x4943a286868197 0x13d412c86f90406) (w 0x107418e801515ee 0x7642fc85f501d6 0xbe438a827b0802 0x32401f801f0e16)))) (q (q (q (w 0x32c21b84330bb6 0x6b46ef40158036 0x10cc00a8013034e 0x176c00d803f0196) (w 0x13d456d40158e16 0x229c32e85c88037 0x54162861305f2 0xc4d040158e2a)) (q (w 0x303c0de401f92de 0x2c441c387b9007f 0x1c2c17c871519aa 0x1a82065c015058a) (w 0x2c120d6c73308da 0x6f638585530f72 0x300a114c5af0ec1 0xab617c827b821e))) (q (q (w 0xab615688a70619 0xbe41828c0f0379 0x1c541038623058a 0x6f2182c0150bb6) (w 0xb1438a8c151822 0x1ee41c6803e86b3 0x3141868c65070e 0x1c54065830506b2)) (q (w 0x54162870b05f2 0x1c54082829e802b 0x5615680150e16 0x5600a80df0559) (w 0xfe46080071185 0x254c46e8b5312e5 0x24fc5a989508197 0x23ac00188dc855b)))))))) (q (q (q (q (q (q (w 0x1c4b8430591b6 0x15b42e9435992c2 0x153c54c439589ce 0x1d7414286a9094a) (w 0x1cd465a83cf0ebe 0x270c3918d5f090a 0xbfc3fd428586ee 0xa0c23e8a2c87ff)) (q (w 0x32ec1eb83d10e86 0x4ec43042839b5a 0xe3c3b6845c8803 0x119c2d944038326) (w 0x34f4163441388c6 0x2a1a20ac67700d2 0x12144f644318da2 0x1c8c4e1873b05be))) (q (q (w 0x1294391873d0a9e 0x52a16fca091356 0xbf4186414b8212 0xc5438581d90632) (w 0x2ae37d80aa8867 0x103a21bc58b0b0d 0x1c34518440f8226 0x6861a381a0888b)) (q (w 0x46a20cc3470831 0xd1c023411b831a 0x4e61db8138808f 0x105a0dec3b90379) (w 0x1c0c13943478ed6 0x3663b580d884e7 0x208a127c651049d 0xff416843b78ca6)))) (q (q (q (w 0xff612384c685a3 0x58a04bc10b012d 0x90411141638eea 0x53e38a814e8447) (w 0x372111c2231cb9 0x33e41d940dd925a 0x2ce66b80b28483 0x8b2141ccb90505)) (q (w 0xa44052422d830a 0x243a148c0b90162 0xc321d9c8f71bee 0x54217bc30105ee) (w 0x546362861b051a 0xe0454282651569 0x1184391823c84cb 0xe062ba873c847b))) (q (q (w 0x105e392854f0e79 0x243222dc5530679 0x117648e82498492 0xeda239ccdd0431) (w 0x2eb414586a7093e 0xa2e4d585570b82 0xc521dbc1831075 0x31045f244a581ca)) (q (w 0x131e381876b0cee 0x7640e7844302a1 0x200c2ed87130c32 0x1a6385862500d2) (w 0x546003800112b1 0x110e24f849d0aad 0x1bd417f814904b1 0x13140be8d928293))))) (q (q (q (q (w 0x8a61d3822882fb 0x53a265c43d0735 0x3a8a0a7c1fd0896 0x1e64258844b08fe) (w 0xbfc4da89391432 0x2692225c1fd0dea 0x18454644d38006 0x12c414b829d087a)) (q (w 0x3c28f42979756 0x176c1cd8d4d08c6 0x134e30284d289d7 0x2e02278c7710f81) (w 0x15044a844f98776 0x2ad43cb8a1c8a17 0x39406f85c88a1f 0x62c0a5451585f2))) (q (q (w 0x134c29b89728a2f 0x25ca28cc50b12c6 0x14644a8451b8a72 0x14ee17c8a768a33) (w 0x258a2a6c48d0119 0x12dc1f3454f8aee 0xa3c17343e793ae 0x36cc3d088788aa3)) (q (w 0x1b5c27384e908c2 0x12e0fe804a88c3 0x16a42e181451385 0x2f2a0a2c5a10ad2) (w 0x303c2994559880e 0xb3e16c82ce8a67 0x23620a4c6e30291 0x87c20483050a6e)))) (q (q (q (w 0xb663718750843f 0x1ce2141c2830b8d 0xc162bc85c108fa 0x3022204c57d1b81) (w 0x21e22b6c2e109b6 0xd4a2bcc6d709d2 0xbce39583a905e6 0x9e013802f0441)) (q (w 0x2b6213ec27d17f1 0x2620cfc689033e 0x26635786b304c2 0x9864318af51009) (w 0x22472380df1049 0x2dc05c81670122 0x22544e383e10c9e 0x141c02282128113))) (q (q (w 0x6bc41282210a06 0x319418b8139019e 0xbec15188c30632 0x2244ec83eb00ba) (w 0x57c25e894100fa 0xe3c4e3876b12de 0x1c6c4b588950e0e 0x5d46b1890f09fa)) (q (w 0x60c41f85c10976 0x4e64b285770b86 0x1d6c1bf849f1b65 0x139c23c8a831366) (w 0x36c56f85070d9e 0xfea0afc5770b82 0xb6c25e88c3004e 0x15b405b896f0546)))))) (q (q (q (q (q (w 0x209423c80450122 0x37c07285030a0e 0x1f425d896b019e 0x59e5f887b8804f) (w 0xb844b3802512dd 0x59c18a83eb03b2 0x1f40138e4714ea 0x12ec4b284fd0e36)) (q (w 0x2244318895138e 0x4e428c854b00fa 0x5e425d883f10c6 0x170448781750306) (w 0x13f438d8d630b86 0x4f2013c9650aee 0x259a09cc9d905f6 0x39401d80250bee))) (q (q (w 0x25428c80af011a 0xe341c783e508d2 0x22544e3818d0f72 0x74c53a413d92de) (w 0x582109ce47153e 0x11842bc80450816 0x140c283882509d2 0x84c06780df01ca)) (q (w 0x1ddc12d8735040a 0x4e41cc864f077a 0x24a44b588f7027a 0x1f444a89c702b6) (w 0x15044a989650e36 0x920b0c96f031a 0x259c34b85190aea 0x225421989d900ba)))) (q (q (q (w 0x394007896512a6 0x4f2102c5410a8a 0x113426b84510aee 0x1f444a89c702ce) (w 0x15042a2896512a6 0x74c327413d831a 0x25bc09e84a5040a 0x59c1f5413d912a)) (q (w 0x271c17084db0112 0x6342a0807d112a 0x59e2a28a4d0e36 0x8160b88599004d) (w 0x113422881610395 0x1ddc057808b099a 0xeec1f0864f0112 0x20942bb8091040a))) (q (q (w 0x4f453a8e4701be 0x1c6c2a2896502ce 0x1f42a08953149a 0x22544e3818d02b6) (w 0x137c254809c8113 0x1ac05b80af091a 0x153405b408b8122 0x27612382cb18c6)) (q (w 0xfca09ec5491281 0x54e3b883ef02a6 0x5862488ba51399 0x1c1c1c78aa5048a) (w 0x1c1c0b041678332 0xfd20b0c2dd071e 0x5840b389650846 0x72e44a876b071e))))) (q (q (q (q (w 0x72a102ca2b189d 0xe3c3b582050aca 0x48458b89528397 0x5d40c68af50396) (w 0x59c0b0896507ea 0x72e44a838f0ed6 0xf2452d83991d31 0x288411f81cb0a32)) (q (w 0x296a109c8951466 0xf240ba818d1cb6 0x2502122c1cb0a32 0x1ee4122816d140a) (w 0x9820b6c8950426 0x19145388d19033a 0xb7444a89410102 0x146409089530aea))) (q (q (w 0x5b43ba89650396 0x84e3b48a6482db 0x36bc2e2825f0851 0x327c6618c750756) (w 0xe9c0bf83d5170a 0x78e0f18472848b 0x87a12dc7b9043d 0x10c43ae42cb871e)) (q (w 0xc521a9c3a303d2 0xef432787b903aa 0x176c31282c0877b 0xf962be854e8583) (w 0x102e000800312ad 0x108e4a780011281 0x2fe0fe80bf1c59 0x39a214c509172d)))) (q (q (q (w 0xbe470940e785ea 0x10ce5ad88628863 0xb42226c54910bd 0x23443ef8701024e) (w 0x1c443b889dd019e 0x13942818549111a 0x134c2ba8549129a 0x1c6c4f38a51000e)) (q (w 0x1d5c528445193ba 0x11a610f89dd0e36 0x11342d180fb0a39 0x277427289e7031a) (w 0x54a07dc71b14a2 0x279c23480fb1d3e 0x294400384d3111a 0x15244a689dd0e36))) (q (q (w 0x3ec22888f281f7 0x40c18640fb8a92 0x360406f830c8207 0x25cc269896282a7) (w 0xe3c0b083f488a3 0x11ce2ba850288d3 0x350a24fcd1110bd 0x5ac36144a98b42)) (q (w 0x114c024416b8d96 0x12616e86cb02d6 0x5ae000800712bd 0x40e25f811b0205) (w 0x8dc315039a 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139102516093015),(1,8120885333),(2,17614035657403322253988199937570127876),(3,16979255381),(4,60479448473622),(5,53332421566496),(6,2292174755704676234238833056997408),(10,127008962437301),(13,76473634987712128990503090),(15,1117024663345430613),(16,626471413245598849251845357727),(18,6678387956154769383516),(19,67707741920100840788115541),(20,563012082942648386),(21,9335083936124767641736),(24,7674638256168252850309),(25,9187518980838741319813),(30,116561655931021),(31,1139528367697362984),(35,9335137974922383892649),(36,633898146602654646517913624745),(37,8560329687830308921480),(39,9224241334949502181530),(46,7121298999746523029649),(47,35738154827823),(52,4888650045273899197649841059971253),(54,508942496182009897),(57,1040435979809628329),(58,963850594338021462),(60,616563963369094323335022846103),(67,262473816140654823666065154054),(68,64684947809794536642846806),(69,594278926082371302175202746503),(71,7121258459652959781012),(75,69822587372734632858738833),(76,2292184664060767528668248936874000),(78,477902587829124466117000102020),(79,139101174259764),(81,2150158270771006118245676999884844),(84,139102516740183),(85,1139547610426122409),(86,88255311515560969450618884),(89,34155881069790816532463647),(93,876630),(94,60479448145951),(95,8855477612800871121065),(96,414377898989232148),(97,1116980128896811128),(99,9187518997881305768086),(100,8560329705974398378119),(101,9298122900030184144946),(105,76473745654668521815842913),(106,50583239565331),(108,76473561187221734990135458),(110,212951378718396210411173224454),(112,68725986828343),(113,959366236768223379),(115,262463237633895815541051154436),(117,604184865318429938479321612437),(121,4501284810151336230943),(122,153825244147664717502069400768077677871108),(124,824220861128753239),(125,16711688304),(126,9445818460256972906672),(127,9482761497890326970464),(129,5030592243528567753659634309824644),(131,118209647952019),(138,74659729681894429093699748),(139,170158797699029968320838334887631020982304),(141,41210611658986027038065304755040936084),(144,1008923427472842921),(145,1153027619761283231),(146,74357830281905344559308966),(153,51130982113313),(154,56630687965263),(156,542276074888402490519746502801),(157,5838921759),(158,16711860310),(161,549711270762787298126807056526),(162,68725987041367),(164,72846230064824316528500898),(165,720663361486987399),(167,596757225156504617180370174121),(168,1139537157682937943),(169,73752887527039391576932484),(171,563003834994483255),(175,32040113311523071429369909),(176,9335137974922249642146),(177,72846082535908821832040607),(179,9335137992515241025698),(181,1139542655241158743),(182,8892294519963281334358),(183,9335016377178527531072),(185,549711270910478344306795102350),(189,292766963879632913),(190,508960090045538321),(195,436884901674164241),(196,74961665520467960669052948),(200,62871669760841434258464913),(205,67077122302031),(206,7121289985950399873183),(207,77380144830929266333835356),(208,1139534413736353961),(209,76471310333123285599944825),(210,68726859505751),(213,136354542321748),(214,9298289548613519884462),(217,14295564328),(220,463918594737496105),(221,69521056871549290920206420),(222,8449478085502700003490),(224,55528894382085),(225,277331515939669825596911108140),(226,262473513614020486333089488900),(227,106115154362527),(229,9335137986467927072854),(232,623995533130310267332199784581),(237,810742502202318980),(238,1026915284316102788),(239,1026919682631049348),(241,247725470450524196),(242,2072801),(246,508963389318815791),(247,10846928735012546469894),(248,46733606707253),(249,88859811120687052333850660),(255,46733271162933),(258,77380587593326033307607208),(260,9334921801041160978591),(261,1035927981531660455),(262,1035923583082487942),(263,1035927981732978822),(265,76473450493253093336817872),(266,72846082535909922618753184),(267,869299194304921649),(271,1474612),(273,18611342099260499994968268333807779889),(274,563003285440045109),(275,131948576514089),(276,60478978531359),(277,1139528367697477686),(278,34156065550757746746867777),(286,2535581006945192283979031268245550),(287,9445602263832808669343),(288,2535533960387553430199602225004574),(289,8191223664072585445535),(290,3911146644471756103711),(292,963886881375723584),(294,62128917159968),(295,37480722248663321169739820),(297,1744450652739608897727085804568580),(298,1121523316177797284),(299,62129319952422),(300,102266259734690),(301,869298643609600052),(304,963857188186144853),(306,68723168157741),(308,1044962119425319062),(310,105016045478050),(312,75264192600716634483335255),(313,76473450461726243993059496),(314,125355601207437),(316,74357129229051205103542439),(317,127005875388551),(318,15905955972),(319,633898145016045481903590367394),(321,2535541388632694783153534759567392),(322,4612145421877625995317),(323,74357793388417197140451526),(325,20771398456974889318929187998198612012),(328,515045321926098099812703469702),(331,334877730738144887407620718386919809220767),(333,8560329682331811217570),(335,74357940782199410422628500),(339,77380587377132908953485472),(341,1139533859148005463),(342,1135023667752116274),(344,42041541452770861791985488834793373828),(346,1153058410315260133),(347,35737148137504),(352,1085494519158710445),(353,277330607695589446404865884176),(354,163),(355,1139543212379906212),(357,139101174472756),(359,1085469776657268881),(360,9076897063191639670932),(364,9335178530961013309619),(367,309518863655463425418335862844),(369,88859848194340626935234600),(370,7382507579),(372,391843407506776071),(376,5571511232694460055607),(377,32989308706842),(379,604184563086862428887015825542),(386,563017030140936269),(390,9798992004),(391,2231327530823468051520077376634924),(392,50583239294995),(393,7822077086474584399959),(394,103366241058964),(399,77380587377131808972079252),(401,1130531065322324030),(402,8560329705973458854023),(403,14905478176593689354272),(409,73751559406503730701779092),(412,563000536660934676),(413,104465886920854),(417,1107989974220185750),(419,76473450452703651844030626),(420,6308732987),(421,62129655119919),(423,900806793403007063),(424,633898146676459607517467230240),(425,495452588222111785),(426,954868682508107837),(428,1139547059529613432),(431,9076897086833086128283),(439,6678284360168126455876),(444,524947030216791854562606645380),(448,563017030140862524),(452,68725181480980),(458,563001636575420442),(461,74357793388417197140459718),(463,14905446628855638204448),(469,6308716575),(473,7896071254737473208368),(475,109960827248673),(478,69218124476437017641869460),(479,860288145685758111),(481,9445602263833949544608),(485,59847953106111429574983815),(489,9150404802561591402581),(492,463906499438485545),(493,9003042556542897758381),(494,123708950962311),(497,104465886920863),(498,138552692973661),(499,626470505555109959398689874012),(500,53332018733109),(504,6752301057431852613767),(507,3689691126247949647876),(508,963869836059918422),(509,32039670540121858879045636),(510,70126110077203803356389545),(511,860288146155643045),(512,954849988260298807),(513,9335065917328211591327),(514,124804368744580),(516,68725987008543),(517,1139536058171293783),(519,100615448461398),(520,117110606307506),(521,123160269340877),(522,626471413245770012429454573768),(523,68725852823612),(524,9334921801040758481065),(528,954875284611965060),(529,1139547059529621704),(531,963863238788849750),(532,62129319952454),(533,8560329635047307460663),(534,1468220762757849094),(535,35737282355232),(536,117110270763172),(537,963857190065283158),(539,1139534415615606868),(541,1035945575865450695),(542,963883583378350214),(543,1035941177416278150),(544,118210252169382),(545,8389271631),(546,117110606307475),(547,68727060881502),(548,1121528813735911607),(549,594281345077785237842935750818),(550,16711401502),(551,56631627382820),(552,138552828133500),(554,123314603042287727302688800),(557,74356059173768746019111074),(558,1117010369560707136),(559,9335137994716411928752),(560,17614015441850944126937938658496708638),(562,636377351669915155927980712098),(564,77380587593311189430714528),(565,932334193106534532),(567,792729753027379335),(568,68723839262752),(569,563003285440184340),(570,77380144830927622167199917),(573,563017031214809165),(575,72544109506577676493054118),(577,104465886945415),(579,4058720596511609569328),(581,140754200355045),(583,8560194579841353621673),(584,9335137994714264248482),(585,53332153065504),(587,66800826099900788803485832),(588,436900847076106257),(591,900806793403007008),(592,8191322758108935544991),(593,53332018462751),(594,103366241058949),(596,563003285574426656),(597,118209782268051),(598,131957436039359),(599,67074370428967),(603,9335137974922383736991),(607,5030592243528567753659634309841044),(608,954863736451006548),(611,76473450452700903064961188),(613,4990067043843388858164698697760902),(615,1031427681043259561),(617,138546787311701),(624,963857188186193952),(629,2810228773410230943500361131498120320994689192),(631,40878608940755437874414784485063458950),(632,75264524470952287177801887),(633,86871083065377),(636,1121502422369714335),(637,981902380739747986),(639,9335178533710396661980),(640,5030592243528567605029299116236816),(645,16913178748),(647,32038969437732522441342982),(650,9076694401208408096917),(651,87421107708039),(652,2064508),(653,138555176222806),(655,41875631369449486008200261808541991044),(658,262474118076930293647676858374),(661,105007723020320),(665,74357756485899307592335528),(669,968374537346662550),(680,8855297440227735699600),(681,869299743725289634),(682,136905304703072),(683,8389509214),(684,887277853652852772),(685,1008928926910283980),(686,136901412257846),(688,37222724788103240020365959704943403144),(689,9335165016312028504233),(691,5192905994554511962466671706652840),(694,72845197092181738700021895),(695,141298586280021),(713,138553499295956),(714,1080973868241920017),(726,35738154770449),(730,1008928926910234782),(740,74356280534697629862477956),(742,77681785800844994575253646),(746,869291495843684413),(750,15436906723),(758,16711680064),(760,4362567711),(763,1062977070777794724),(766,127005875314835),(769,1080950780377038945),(770,16913473660),(776,51681207705638),(782,8560329682331609342039),(784,125906229469331),(801,1153058409173934249),(805,4169464099250867585028),(807,869299742987010207),(810,1040432131384615062),(813,623994323909329235074650570885),(818,76473819180408546650243222),(820,574474000446768720772995268740),(823,1153058409308037220),(824,13429734148748914294828),(825,13429788193594314162220),(833,905311496099233927),(835,1135039063399170220),(838,127555161366691),(843,1139536062601142440),(848,131957436039342),(849,633898146602645627224366383278),(856,508967235126427693),(861,8523265057398753345686),(900,9335137996365948010660),(910,16711942240),(921,138555311210682),(923,16711598134),(927,68726725247036),(928,5839167553),(935,1153060608667254972),(937,68725986746399),(939,5839167541),(959,16711483432),(960,53332153114644),(961,1769950938648330244),(962,1787965337157812228),(963,9187541525778134745284),(966,2150098843603716500108249126813702),(968,7748447747163028619411),(970,633901773675207332047424340128),(971,32038969464754120205443078),(974,74357940741665912788271252),(975,1080945831702069300),(976,3350807),(977,508963389050380329),(978,3350811),(979,1121499673254854708),(981,623995533130310267332200071364),(982,3252517),(984,9076667379610442629270),(987,3252519),(988,869298644079460514),(990,3350823),(991,139104932995303),(992,77380144655277888233537695),(995,1842030525603495980),(997,42540427911505465924779328036943560866),(998,14352044320389790793794),(1007,77380144655275140729553056),(1009,72845455265533977341075592),(1015,14942268070955837972498),(1016,14610298737421724516418),(1017,8781695141205171814550),(1019,99515802632276),(1020,626472924403044530714580517032),(1021,105015844151461),(1022,2990417),(1023,9445602263832338882705),(1024,76473745654667421163258044),(1025,9003096605238333579428),(1027,1040432130780553366),(1029,109960961769604),(1030,954843394345042004),(1037,1139516821281816738),(1038,6510313503),(1042,963850593599782998),(1043,819735405523927094),(1044,1008886589873487968),(1047,1153060604975915181),(1052,1121499673590669445),(1060,3726679202636424126496),(1063,1139514621721690274),(1064,761196308023378055),(1070,711649014467035166),(1078,7382458423),(1082,824251651279978631),(1084,84023517582450822507380754),(1086,53332153114656),(1092,77378373754332164943773841),(1093,9187550532977523703905),(1095,9445872508951535780027),(1097,9224493560170953719986),(1099,53332488675408),(1103,32989308690452),(1106,62128917299217),(1107,125906363785349),(1108,8892375605650314944687),(1112,8523251546599468048471),(1125,62128916783121),(1128,109963243069461),(1131,124807321936022),(1139,105015575683230),(1142,1819512527936528430),(1151,77378373745326065200660625),(1164,67103020796430335752716433),(1169,73752887527039391577047177),(1173,887309742778802308),(1174,67),(1175,1116993323036344440),(1180,8560329705973257527465),(1181,1116972980930379896),(1189,34155622783824394998300676),(1213,869296994543485073),(1222,1819512527668027438),(1223,8523220012051395698710),(1228,74357461319966529617059902),(1229,423386197420032007),(1231,633901773896662832675353378978),(1236,53332018855953),(1237,8389378110),(1238,68725315657759),(1239,51682885672982),(1240,68725181653069),(1241,6308913214),(1242,1071984270166614182),(1245,51682885394454),(1246,34088551882774),(1249,8389361724),(1250,954846142989500446),(1251,9445602259984048185489),(1252,896320791733649543),(1254,1085473625552068770),(1255,8744711522236567945300),(1256,51682885427219),(1257,1157562001754161216),(1258,1139547611097506012),(1259,9335137974922383736992),(1261,16711843924),(1262,2039892),(1263,16643981396),(1264,983124),(1265,2039904),(1266,30240126918697),(1267,983136),(1269,2150175606465544500002193808932908),(1272,123158791979092),(1273,15033172052),(1274,786516),(1275,123158791979094),(1276,786518),(1277,15101247574),(1278,1843286),(1279,12885590080),(1280,8855301951524279926928),(1282,1085478024068276390),(1284,8389509182),(1288,1040435979809554593),(1291,135802303979668),(1292,869296994543542434),(1294,30240126828564),(1295,35737819283488),(1296,9445818439364976648352),(1298,109961162686516),(1299,75264340179174479833571541),(1300,1116974629257904180),(1301,9445872508951536042172),(1302,262470492037476332793191841836),(1303,463909248888660009),(1305,9445818439365111021737),(1306,1107986125593690175),(1308,1008906378532282399),(1314,9335137974922786513058),(1315,14905446627756126617644),(1316,62129319952446),(1319,16711745622),(1320,983126),(1321,8781695141206178586793),(1324,954851638131720256),(1326,8892375584755768656008),(1331,69521019978091384634785926),(1333,1040442026653720711),(1335,16912310364),(1337,51682885484566),(1338,83021986971678),(1340,14429905059),(1343,7382720599),(1344,35738154885152),(1345,32989040254996),(1346,8389492796),(1347,35737819299878),(1348,869298093920936096),(1349,35737819324454),(1351,3911146640623465406505),(1353,68723033915428),(1354,53332153090118),(1356,2271904730338006202848682145497134),(1360,3800466176181140906025),(1361,35737349390367),(1362,1139534413736353968),(1364,2150190453584585897409895756611588),(1370,32989040255012),(1376,9335097462319832735908),(1378,34088551882790),(1379,53330676531248),(1381,549703412597448901392638066830),(1382,55531042119757),(1385,6308716599),(1386,454892702644117542),(1388,8389492828),(1391,53332018872373),(1393,9445602264932790042685),(1394,563017031214440493),(1395,68725987065921),(1397,1153058410315186357),(1399,414377898519330836),(1400,8389402677),(1402,117658348167263),(1404,29140078370836),(1405,81919790981188),(1406,1098981675453816996),(1409,1026930671908069381),(1411,563009333223923732),(1416,1098977826827509908),(1417,900799097895395409),(1418,9335097462319832473764),(1419,53332622876704),(1420,53332018872340),(1423,1157564208629153856),(1426,53332488675360),(1428,954849988931477588),(1431,8389402684),(1432,604186074354943536044875022504),(1434,8264956578477043122272),(1435,68725986803743),(1436,67103426665348848495616135),(1438,75566940623001156706558099),(1440,508960088569339945),(1441,53332153114689),(1443,7674566190327676371077),(1445,292766964349403167),(1447,83016819294246),(1450,292764215905927199),(1452,6510256159),(1453,8389402655),(1454,563017031214735452),(1455,16710811732),(1458,67626274054214),(1460,76171329511625752231428244),(1461,7822131103828367826967),(1462,68725987008577),(1463,138551351550127),(1464,68725986992188),(1467,68725987065873),(1472,1121500773102272671),(1473,8389304373),(1476,68725315903508),(1477,68725315903541),(1483,67077793439838),(1484,105565935476894),(1485,1121523316177813670),(1486,1135012672032972972),(1490,9003038032051945513128),(1493,131957435981998),(1495,8389304380),(1499,68726255427661),(1501,62129655570480),(1507,77380587620358628872519861),(1508,12818817118),(1511,262472003526792244406432153644),(1519,1040435979809603759),(1520,307042076661112988414421516332),(1521,103366240837765),(1524,1080990368634101844),(1526,81922005573714),(1530,124807187701924),(1531,124806717800596),(1537,1040432131183132807),(1543,1108016912255041711),(1544,1107986125795221654),(1549,4362510367),(1551,8389304385),(1556,7859258839086304477309),(1558,68725315739679),(1559,12684599381),(1560,8892344050210917433480),(1561,532369531816794499237045960839),(1563,1121500773102297223),(1572,1153058409375260853),(1573,2048766033420227578026672261546020),(1583,553998283530739753),(1585,7047444454062500708488),(1586,1098981675319574661),(1593,508963389520142377),(1594,6510305342),(1595,123314603042287727034376258),(1598,508942496047636512),(1604,968380035039142047),(1606,6510305312),(1607,53332421550112),(1612,1026918033095172228),(1615,60479649619999),(1619,3691388975),(1624,508960089911697440),(1627,4612194980717128228900),(1630,8389361723),(1631,68727060865116),(1632,8187682863),(1642,1098981675453816980),(1647,68725651152941),(1649,56631425687559),(1651,59380540940324),(1653,1139516820879220884),(1655,59380540940356),(1656,1139516820879220900),(1660,876638),(1662,6308765755),(1669,108312969494662),(1672,53332488224799),(1673,968378385771700374),(1674,12818792542),(1676,12684599388),(1681,2271899778577775274351287710793789),(1686,1116979577396068449),(1687,2150168177918171692144604718940204),(1689,9335151509363249086651),(1691,136902083264576),(1692,75264044833085625088704680),(1695,14942340134597927993410),(1697,563003286044188704),(1700,9445633791779783557136),(1701,77379074744117759553290256),(1706,131957436063918),(1709,56631426162767),(1713,53332622876737),(1715,515044718053547161498277707908),(1716,76472859994752709356159124),(1718,76473782561672965675294940),(1723,131404995559591),(1726,1139547611097129129),(1728,73752887527039391577047172),(1736,1153058410181042407),(1740,1121526065091354820),(1741,3691814546196360548097185681571974),(1742,9187519006128649724039),(1744,1121527164602982497),(1749,69520245214845237038596230),(1751,53332622811168),(1752,35737819299862),(1753,262470492037476332793527459884),(1758,508960090515300369),(1759,12684599393),(1760,53332488675359),(1762,53330676514871),(1764,68009715161149554038136982),(1769,981890832444645522),(1770,761195758267564177),(1773,436884901674221599),(1777,563003285574262839),(1779,35737685082132),(1781,68723168157716),(1783,114905475432540),(1787,35738154885168),(1788,35737819324438),(1790,9335097462319832506541),(1792,53330676531260),(1800,1040432131183288470),(1804,1139527816666603701),(1806,1031424932129833108),(1809,981901280825409620),(1821,1040457421293019305),(1822,136905304703060),(1825,15034130528),(1827,614085967227608350223437562001),(1828,252559716987521837668862312452),(1829,563000534513369133),(1830,391858251249369095),(1834,53332153114646),(1835,4612122915425703436319),(1842,8412679160296561352741),(1846,2028404386586195586886435954900998),(1848,60479649800254),(1852,633901773675279406685503455420),(1858,68727060881470),(1863,463904850171043881),(1866,1071983720276615337),(1868,963857190065283134),(1870,68725987008574),(1871,105011749855319),(1875,1108003718115508390),(1878,81922005590101),(1880,53332488618001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2675390 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x257a00fc0fb003d 0x7e4a6801f0a82 0x2532229c49d0b8d 0x138200fc01f0a6e) (w 0x18d402544d78afa 0x1386082830c89bf 0x2a1213fc27f0acd 0x2e0c4a944e98706)) (q (w 0xf7e1ef8daa8a13 0x153602a80530675 0xee44e6867f0d45 0xed623183b50aa6) (w 0x25022a7cb83043d 0x14f449f80030a6a 0x63424f45678a8a 0x22342a787df02ea))) (q (q (w 0x128c42f454f8aee 0x275c25b81750947 0x153e446854f12a2 0x44c085834f1281) (w 0xc4a0434f8aee 0xe6459b885e8af3 0x2e0c10f8d131912 0x153c3b589510af2)) (q (w 0x5741ca434f869e 0xd242e183050516 0x99c39185a71356 0x250a1a4c57515b2) (w 0xd3e2b3801f069e 0x2542211c5310845 0x63442f842316b6 0x1042211c93f1286)))) (q (q (q (w 0x250c10f82f91b7e 0x22344eb8951127e 0x153c57889508a9f 0x3ec1a7842313ae) (w 0x159c4a1888d003e 0x108e4cf821e869f 0x1dac023838f0409 0x13243fe86708a9f)) (q (w 0xc1414544c988fa 0xe141b8814515b2 0x5162be87231386 0x270a145c1d30949) (w 0xb841b8c9ab0baa 0x15f42e1817509e6 0x13221c2c53715ea 0x177c13384430306))) (q (q (w 0x27345d28ad90b82 0x270c1b8836505ba 0x6a41a186db003e 0x170c10f83bb0676) (w 0x7c1c2857d031a 0x5b412141a9869e 0xe140d485990b42 0x7c1a7821f0a6e)) (q (w 0x90e2ba8dc08353 0x42c20784c110ba 0x135a1c2c105021e 0x1326085853702ea) (w 0x135c1f582e109e5 0x4c25281d30aa6 0xbe4208810b070a 0x14dc0d484c91b7e))))) (q (q (q (q (w 0x87c1a7801f0a32 0x74e00189f08353 0x123a1c2c00313e9 0x74c4fc448f8c8a) (w 0x6a61a785670352 0x135423a862f0769 0x74c2868e7883a7 0xd1c1f681dd0cfa)) (q (w 0x33ac0b0854f18ca 0x1c1c023838f19e2 0xbe40d4809f0ed6 0xd3c2b3801f043e) (w 0x58615589f6808f 0x5842b2853707cd 0x1d3c00f834f0ace 0x7c3b585530cfa))) (q (q (w 0x4c00c81a282c3 0x206c0b04013803a 0x25a20b0c3b90026 0xaac4b241a382a2) (w 0x5c08283de8353 0x13c06c855f1ba6 0x9fc4e686db0dca 0x58451989d707da)) (q (w 0x284200bc01f0ed6 0x1dac4eb83ed05ae 0x5e00f8161002e 0x59402c84db0141) (w 0x1bd415086c9068a 0x22a434d820301fa 0xfb2027c62f0e2a 0x7c3b58017059a)))) (q (q (q (w 0x13c4eb401782c2 0x339a050c2cd0ed6 0xfa06cc9671cca 0x42058ce7036e) (w 0x28429b81a301b2 0xd440d440a19036 0x3f6205896681b3 0x244618c5f0eb5)) (q (w 0xa6419d80fd01de 0x6a457a80d90d12 0x48c4eb853702ea 0xd3c2b380a10cc2) (w 0xb341b281610ed6 0x11c00f80171036 0x1b9c37a85328143 0x19dc1398b310d86))) (q (q (w 0xd3c05086390e06 0x5843b580470606 0x5c40d82cd0722 0x19dc02440a1803e) (w 0x191415383fd009e 0x5c40d82cd0142 0x1dac0238303069e 0x4e0098161003e)) (q (w 0x1a8200bc1b71525 0x106c34340498ee2 0x176c37e82550bea 0x2752027c1db0c4e) (w 0x14e411540a1882a 0x9c42ae40d98a86 0x36448386270bb6 0x28206cc53911ee)))))) (q (q (q (q (q (w 0x28606987f90dfa 0x1ae43468149029d 0x176c31388a90c86 0x81c4e48d9c81a7) (w 0x52657a8ae68247 0x18145c18b6d16bd 0x1dec2454161843e 0x1e603c80c682cb)) (q (w 0x1bf438781ad1679 0x13c12582470bb6 0x1a1c598404f802a 0x58600a8160818f) (w 0x7f471d847f00f1 0x11fa0e9c6270bb6 0x75c15842719aee 0x201c1348b150d42))) (q (q (w 0x1c64f88630216 0x152429c89dd03a6 0x176c4458689002a 0x150c06c81610c4e) (w 0x75c6be80a083af 0x28606c801502c2 0x546be82731001 0xc0427b889282c3)) (q (w 0x189c2ed80c91a16 0x6960d2890e83af 0x92c233873303ae 0x17d459880430842) (w 0x1bf424586b70f0e 0x176c313888b0d12 0x11240b0891f002a 0x176c44580d30a86)))) (q (q (q (w 0x152406c80a10c4e 0x122c003877a8087 0x28469b85b713ba 0x13c23540a18086) (w 0x2eac2318d9d0cb6 0xb1431385db0092 0x10f2027c48b0ece 0x1a7c14e8b9b0246)) (q (w 0x14bc29f804f0406 0x189c22580be809f 0x152428f4123858a 0x1be429c84fb0022) (w 0x11b4063824b035a 0x1c3c607804908c6 0x222c091804f002a 0x189c24587670bb6))) (q (q (w 0x3c26540118dfa 0x1eac13b81db08c6 0x1bf43878d9904aa 0x350a0d6c6270bb6) (w 0x4c40b9817515ea 0x12e430f8337066a 0x1245d5846d096a 0x10401b80c7048e)) (q (w 0x5437e870f083a 0x1d9c31385db1116 0xbfc18081230916 0x118c13486a0806f) (w 0x6b401b851f1256 0x13c16280150a92 0x18142ed888b0246 0x1bf4313848b0ece))))) (q (q (q (q (w 0x12d413c40378022 0xdc138861f0736 0x284091801113ba 0x176c387888b0086) (w 0x2552008c0d90c4e 0xf244e980379706 0x122c3b98015043e 0x92c3998b3c8087)) (q (w 0x10f4063830d08da 0x186420d841f040e 0x14fc02781ad0c36 0x176c37e870f0086) (w 0x1d9c22480150c4e 0x14bc01b40438916 0x87c1e489d30086 0x10e2458773002a))) (q (q (w 0x592024c5471301 0x36400880430a8e 0x13e00389648087 0x14e4021854713ba) (w 0x289c0b040438022 0x176c33b89d50ff2 0xda050c0150c4e 0x5410f85430a8e)) (q (w 0x36402180a10092 0xc9417b40118022 0x3a5406981d3017e 0x176c31380d90022) (w 0x14a403c40118dfa 0xcf419d86f51272 0xde31981fd0e1e 0x19a4500803b168d)))) (q (q (q (w 0x4a4087804b046e 0xa6c2fe810b024e 0x12e449c86f51c22 0xa742568bab1aaa) (w 0xdc31981fd058a 0x2c450040438a92 0x172402582370076 0x17f408581270252)) (q (w 0x1c3c0fe82c50536 0x10f425984a7006e 0x1842a486330a52 0x10c52987f3136a) (w 0xde39b863303fa 0xc32021cd3f064d 0x39406f840f1806 0x2e7469c404985f2))) (q (q (w 0x30dc60181191732 0x26bc71e404b85f2 0x44c4b785a301de 0xb44085886f12fa) (w 0xbe413d815301ca 0x2f7a030c70f0e02 0x14fc05440798772 0x180a050c00712be)) (q (w 0x2844d1897d09f2 0x25f474f8b80817f 0x395c71e40c79346 0x2fc48d80c710de) (w 0x268c39b854712fa 0x5c46640bf8142 0xbac05089a31312 0x151c030821f017e))))))) (q (q (q (q (q (q (w 0x5e00880370e6e 0x5e00b853912dd 0xbe441c80790f71 0x1c65b845080c3) (w 0x6dc4a089dd09fa 0x2fe00389dc80f3 0x5c00880791289 0xdc3bf85490a72)) (q (w 0x1840248d8080f3 0x2d2a030c2f90e02 0xd94085886302fe 0xaec0248319053e) (w 0x1c043878061121e 0x15d468c404985f2 0x2fc0a984d31072 0xbe4380827b13ba))) (q (q (w 0x87c162877f0092 0xdc008853900f2 0x5e4f180170e6e 0x14e44b2875712a9) (w 0x1ae40a740378a86 0x1722024c1fd0c36 0x9b45298cd5018a 0x195403982f90d72)) (q (w 0x10140628b6880c3 0x124030823700a6 0x7f403980330caa 0x1c043df82f91132) (w 0x18b462487710e1e 0x31402588288067 0x1efc17c80111b02 0x18b462487710e02)))) (q (q (q (w 0x23e401b821f0066 0x2ebc4ee4011802e 0x1a943168c4901fe 0x4441c83650f7e) (w 0x5c47c8037043e 0x300c0728b348023 0xbe4380870f053e 0x87c62487710022)) (q (w 0x5c31688f9006e 0x8940d240118a8e 0x13e45c584328067 0x312410f89dd0066) (w 0x222c34486e30e6e 0x5c31680110dbe 0x14e437d86ff08a2 0x17b2019c0171b22))) (q (q (w 0xde00b80330ee2 0xbe4024c225043d 0x12e00880370e6e 0xfe414f810b0291) (w 0x87c1bb873c80c3 0x1dc42ba870f00c2 0x9ec00880170066 0x122030c5390e6e)) (q (w 0x1c8c01b80610e02 0x146c5af804b0022 0x12600b80330ec6 0x5c01987630c09) (w 0x445b68048802f 0x147a008c037002e 0x7442a48297050e 0x1c3c37e85db1b42))))) (q (q (q (q (w 0x15bc33740178c66 0x27742ba872316ba 0x5c65f89668067 0x443a98863031a) (w 0x2ac22885750b6e 0x114401986a509fa 0x3ec4ee84fd0156 0x1d044ee401793c6)) (q (w 0x151c00b89651222 0xcc5b889dc8067 0x152400b890b06fa 0xce02680dc802f) (w 0xe8c6fc8a8b0616 0x1c528403785da 0x1c6c00b804988a2 0xcaa00bc9dd09fa))) (q (q (w 0xce176832d0066 0x255200bc539002d 0x2ebc4aa404b809e 0x1862c18cbe809f) (w 0x24b40f182e9010d 0x122039c1b705da 0x12638d89dd09fa 0x94459c40798a72)) (q (w 0x119c209885f095a 0x147c4d684b11756 0x3684277800f09d6 0x1c3c37e85db0c4e) (w 0x16dc00b80110642 0x3ec35287350a72 0x15d465f408793c6 0x3ec5288087128a)))) (q (q (q (w 0x1c6c2a4854313ba 0x1e603c85ed13c6 0x4403c80e113c5 0x1efc5a080a0810f) (w 0x4403c89e3149e 0x14e42a18451007e 0x462a48017010e 0x23200bc37d121d)) (q (w 0xfe05b80b104de 0x1e64868007121d 0x21e30f82970c35 0x1702050c5951095) (w 0xd9c29240ab8b4a 0x31607d890a817f 0x11c44e1814d0611 0x134a063c37d05da))) (q (q (w 0x36600380d39712 0x1fc2018c2cf0061 0x39343c28e6d0cda 0x1b3c39280d101ae) (w 0x392c39e8a830e7e 0x2d9206ec2ed0706 0xe0c06e873d0936 0x3fe29b88be81c3)) (q (w 0x270a08ccc65043d 0x230a091c5750692 0xe5451641278006 0x99c1d8815d0886) (w 0x1cf42e185c1060a 0x15d43918ad91356 0xfba0a4c5a70756 0x9020a6c3f3148a)))))) (q (q (q (q (q (w 0x2aa0a7c9ab1b66 0x198c27440ab8886 0x16ac1d6823c82bb 0x155c504886d08f6) (w 0x9120b0c72314fe 0xbf410f41658b4e 0x2674000895a82e7 0x6b64f2850e834b)) (q (w 0x193c5398b6b11e9 0x74644883990aa6 0x39c44d986071529 0x292453581a283a7) (w 0x75e289839907c2 0x1740edc8a51079 0xe3c08d87f703ae 0x12c2d0871b000e))) (q (q (w 0x26ea0ebc5130eda 0x206c184856101de 0x20f402e82db06ca 0x1c44880cf114a) (w 0x634040804b0b42 0x1762898001043e 0x23d4276899b0c95 0x148428e89bb0012)) (q (w 0x40c077810b0046 0x1684289871b097e 0x68c31a842a8207 0xe641dd8a4911ea) (w 0x1c0eb810300ba 0x43b6804b0b42 0x137c0dd405d8a26 0x174430813b0456)))) (q (q (q (w 0x12c2d080070102 0x17628980010eda 0x87a081c1c9043d 0xc6c10f41bb862e) (w 0x75e1a1821e8393 0x87a0f1c319043d 0xe3410f423d870e 0x3a6074821e8483)) (q (w 0x87a122c31d043d 0xc0c0764247862a 0x37e06f821e81db 0x87a072c0e5043d) (w 0x1c3410f42518e0e 0x9a6385821e84ab 0x87a0e6c1cd043d 0xbec10f426f85f2))) (q (q (w 0x9ce1c5821e84e3 0x87a0e7c1cf043d 0x76410f41d583aa 0x77e18181de83b3) (w 0x87a13bc393043d 0x2bf410f427995d6 0xa1e3ce821e84ff 0x87a14bcbe3043d)) (q (w 0x2c4410f4299905e 0xa76427821e8537 0x87a14fc29f043d 0x222410f42a19822) (w 0xaae5fa821e854f 0x87a158cbf7043d 0xc7c10f42cd974a 0xb465e3821e859f))))) (q (q (q (q (w 0x87a16bc923043d 0x33ac10f42f79a26 0xbee66a821e85f3 0x87a17ecc89043d) (w 0x271c10f43059a96 0xc5e6a4821e862b 0x87a083c107043d 0x1fdc10f43199c32)) (q (w 0xc76614821e8637 0x87a18fc791043d 0x387410f40e381c6 0xc9e310821e864b) (w 0x87a195ca17043d 0x229c10f41218242 0xcde332821e866b 0x87a19ecaa5043d))) (q (q (w 0x23c10f4025804a 0xcce199821e811f 0x87a1a1c4cf043d 0x85410f43459ad2) (w 0x6860d0821e842b 0x87a08ac115043d 0xc0c46843498d2e 0xd4620c821e869f)) (q (w 0x87a1c3c411043d 0xac10f438b8ac6 0x86010821e8057 0x87a0b1c163043d) (w 0x6f410f438d888a 0xe3e201821e837b 0x87a065c3030195 0x1a410f4015802a)))) (q (q (q (w 0xc0e29d821e80d3 0x87a1c9c4a5043d 0x10c410f43958a2a 0x46e08d821e8737) (w 0x87a013c027043d 0x59c10f43b188d2 0x72e0e5821e82cf 0x87a1dac3f9043d)) (q (w 0x22410f416d82da 0x4e609c821e8113 0x87a1dec3bd043d 0x54c10f428b8516) (w 0x816102821e82a7 0x87a1efc48f043d 0xdbc10f42c18582 0x25840088958843f))) (q (q (w 0xf4e1e9897086df 0x21821f3c9fb12c9 0x3721f9c001000e 0x3842e040dd8afa) (w 0x1cf432b80dd0b3e 0x3761c1892d0afa 0x386430800710c5 0xdbe1b7800712d1)) (q (w 0x96a1fcc55f0281 0x168412b41918322 0x100e6d78d2e87fb 0x255a202c01f1235) (w 0x5f44af40298052 0xf7c0e883ec82fb 0x168c49f817d0ed6 0x6340ca8861107a)))))))) (q (q (q (q (q (q (q (w 0x74619e89550596 0xfac1a8813b11e9 0x20f416d82cb032a 0xb420bec95302fa) (w 0x1d9c32382790716 0x6844aa42798596 0x218402e823e8343 0x9e44b081a102fa)) (q (w 0x254c165889112be 0x1dac0e883b080bb 0x254c448805d05ba 0x169c0f0861080bb) (w 0xe641e48a59140a 0x845198a2110c2 0x1dac16582511122 0x159459485c282fb))) (q (q (w 0x8144aa8175031a 0x1dac0be81670762 0x252a0b3c2cb1122 0x2034077899b0046) (w 0x145c72382eb02e6 0x254c4e885b703c6 0x388c266803e82fb 0xe640b881390826)) (q (w 0x2441e581e10c22 0x39418d89c5086a 0x634448807d02fa 0xb2c12885b710c2) (w 0x17446087a312b2 0x14dc4af876703b6 0xfbc14c85508273 0x17409c87ff07ea)))) (q (q (q (w 0x14dc0c688910596 0x2ddc182405d90c2 0x155c5f480110eee 0x27d402e85b712c6) (w 0x21841c789550b42 0x254a02ec8910276 0x134a02ec05d0a6e 0x14dc4a14139800e)) (q (w 0x79c07b832e82fb 0x141c240846081ef 0x15d41f341a18a06 0x76e2a0894083a3) (w 0x1dac0a682090f81 0x79e09e8970829b 0x28a102c335081d 0x614700842f056e))) (q (q (w 0xb5c0b980748147 0x9e60d781c88413 0xa8c15c80af107d 0x25bc22f896485a3) (w 0x2a8c15182bb04c2 0x254c00b817712e6 0x25040ad83c903b6 0x5e00b897285af)) (q (w 0x5a197c17303c5 0x5e19384270056 0x250400b82d71185 0x78410c402b8792) (w 0x23dc13f833b035e 0xd9413483990746 0xb5e01580e514ea 0xb5c1ea818513f1))))) (q (q (q (q (w 0x4c40ba8a1e85af 0x29d447b882500e2 0x78c0ec826f02e6 0xd9413482d7048e) (w 0x76453a42d78056 0x2441da82470262 0x136c0c5807d016e 0xaec15c896f107e)) (q (w 0x218c1b282d70546 0x2502015c9410056 0xf2401588c3002e 0x8e431d896e802f) (w 0xeca015c2a3057e 0xf241e783990906 0x22c2e58aca857f 0x190431d818b016e))) (q (q (w 0xfc411c883f00b6 0xa8c015846f045e 0x3941da8a75057e 0x109c0e780170792) (w 0x375215fc15b064e 0x8bc41f81e1169e 0xc9c21382a30056 0x724175832511ee)) (q (w 0xae0e78269057e 0xc9400b83c90765 0xae01581cf057e 0xac43180170be1) (w 0x25bc61889648057 0x1b441f82a302fe 0xe840bd83cf07a2 0x3c02c805314ea)))) (q (q (q (w 0xbac0778db080a7 0x23dc02983b50392 0x9a400b802b1186 0x14c0ec82f080a7) (w 0x14e10288f7002e 0x1d410e817304f1 0x2a0202cc13100ce 0x172c05b417b802e)) (q (w 0x82c14a828d02e2 0x816048843b00ca 0x9f404681d50bf5 0x2bc05b8379091a) (w 0xa8c1d9408d84d2 0xf7410285db011a 0x1ac0c289650a8a 0xf240ed800f0122))) (q (q (w 0x5d4029802b002e 0x25cc20a84fe811b 0x25bc31282df0646 0x8844b482bb079a) (w 0x1640d781e103d2 0x1f403a81730392 0x25ac0988e4700ce 0xac46182691252)) (q (w 0x76c0298175002e 0x218a057c1e70e36 0x2bc1da808d02ee 0xeca046c17b0642) (w 0xf24046883f0572 0xc8401588c3002e 0x25bc1fc8d6c811b 0xcec1cb82bb077e)))))) (q (q (q (q (q (w 0x1b940f083570442 0xa6c02c831f035e 0xc94723829f03c6 0x1ac03a83b514ce) (w 0xf24134889500ce 0x542d6883f04de 0x230c029808d11ee 0x1c6c0ed80170056)) (q (w 0x5dc295405983ce 0x24402d88630676 0x118c268803e80eb 0x5dc0b88862807f) (w 0x25bc0368c7d0732 0x17ea036c4dd0b96 0x8641cc81af11ae 0xa8c01e827d079e))) (q (q (w 0x78403680b70162 0x151401f843b00ca 0x56404282d0807b 0x25940c2857707ae) (w 0x33c1da8075007a 0xcd413480590262 0x542d6883f12a6 0x230c029808d11ee)) (q (w 0xf60ed80170056 0x62c0cb826112c9 0x230c2d6883f007a 0x76c4a980170056) (w 0x25945ac8952802f 0x22443181db13f6 0x76c4fd871b0a96 0xae00b890f03ce)))) (q (q (q (w 0x1c8c56c8d230e79 0x130c4b781cb12e6 0x16942ce85c7098a 0x25ac01385770306) (w 0x177c4b281e71252 0x20fc0ed89fb12a6 0x5e00b890f0056 0x27aa015c19302c5)) (q (w 0x1314758403d8ad6 0x14e11183d6807f 0x262d0868b0011 0x170a02cc5a10289) (w 0xeaa032c59d0ad2 0x31dc357406d8b4e 0x2361b3889e80eb 0x4c2057c25d1569))) (q (q (w 0x49a058c06b0222 0x2de0d988c101fe 0x2de05b877f119d 0x136562804d1379) (w 0x91a07fcafb0489 0x1347244127839a 0x17bc21c85dc828b 0x164427a801b0a5a)) (q (w 0x2b1200dc593092a 0x2f3a0b1c3ad095e 0x111c23d82e5074a 0x1c8c572868b1d0a) (w 0x64e1a180b682f7 0x291a0cbc3a30509 0x23da0d9c3ad04ca 0x20fa102c8f50006))))) (q (q (q (q (w 0x1642105c83d000e 0x246210ec46308da 0x169424c42458316 0x1946538c4a84bb) (w 0x1b6407381830432 0x2dc12e846102ae 0x2240b688f7107e 0x11c13385e10bca)) (q (w 0x32fc56c886312de 0x24b439181231386 0x25045db81d112d6 0x259c0f3821f081a) (w 0x76c4a94065802e 0x20fa032c06501cf 0x6340ca8af5114a 0x5b613080e682af))) (q (q (w 0x366c639808712d1 0x9d447b86f50c9a 0x824123832b016e 0xc641c385410296) (w 0x254c41f80e90242 0x1c6c0b68027114a 0x55c16582510b6e 0x1944b981cb12de)) (q (w 0x21e0f3801712ce 0x21c57a80891281 0x171c2bb80e6810f 0x21c41f84c50306) (w 0x1944b981cb12de 0x8e405b406587ce 0x94416581e2810f 0x52e0e780b68113)))) (q (q (q (w 0xf920abcdbf052d 0x32f4161416d8e6a 0x337c18b87770d4a 0x329c3a9816d14de) (w 0x16dc1e48083014e 0x14c40ab87350e36 0x1b8437b81e2814f 0xd942cc832b0a5a)) (q (w 0x1cd41f289c306e2 0x4b409480a700ae 0x217a02bc2a30a62 0x14dc02b818d0ea6) (w 0x91a02bc9f900ca 0x6bc2be812d1a32 0x19c4fc80570442 0x5cc0e44057816e))) (q (q (w 0x19b454c40a781be 0x1d7456c8cc110ce 0xdc42ce85a5166e 0x23c0d7821b0e46) (w 0x1a9409683e5125a 0x65447f82d50eee 0x17fc14b83870106 0x8341cc81bd0482)) (q (w 0xbdc2a983b903c2 0x9bc17e81130606 0x1c6c2db88f314f2 0x19e0338735016e) (w 0x44402a830311e5 0x15c05d853700ce 0xa2a02bc9f900ca 0x14dc03240678482))))))) (q (q (q (q (q (q (w 0x99c0bc814e811f 0x1b4c27387391ab6 0xce428189b10d9e 0x17042e180cf125a) (w 0x24fc39a8a6f0b32 0x3a42be808f128e 0x110c230412d93f2 0x99c281892d02f2)) (q (w 0x170c583865108fa 0x33c19c85990b82 0x4441038302829f 0x37c072880b11e6) (w 0x1940968a25029e 0x4b64fc857d011e 0xe5429684e308e5 0x44400c80cf0e2e))) (q (q (w 0xbf4091885c8033 0x37c072892d104e 0x53c00c88f2829f 0x118200cc9f900ca) (w 0x194449681230156 0x1cf413385070902 0x27e458385030d9e 0x27e42be80cf0032)) (q (w 0x22c1f081708033 0x6451240ab8122 0x24fa00cc08f025a 0x52442f41238a62) (w 0x24b4098810d025b 0x1cd4091857514de 0x28658980a08293 0x1cd42ba8a6f0259)))) (q (q (q (w 0x640918149031a 0x1944968057011e 0x13cc251401993f2 0x26a441d405793f2) (w 0x15c0c6814d0142 0x27e400c8519013e 0x23e3b583b080af 0x251a096c81d10dd)) (q (w 0x6c389812d1776 0x6ec3a581110cc2 0x37c138835d061a 0x16d4151897b01ca) (w 0xfd41678565043a 0x16dc3ca8315054e 0x23c27e82cb04a2 0x217a00dc09f032a))) (q (q (w 0x5264fc812d903a 0x222055c1950155 0xe4a0a7c0df02e6 0x12242ad415783b2) (w 0x43404880ab092e 0x13f42db85650292 0x55c18680b100d6 0x27c047814f0596)) (q (w 0x146402b801b032a 0x2c603289f90032 0xd7c0dd85ef0ea1 0x148c293827106c2) (w 0x2ac1f0897b02d2 0x444128808b0122 0x53c1658157061a 0x24604f8195011e))))) (q (q (q (q (w 0x2c404885770291 0x14644fc85b70036 0x6e02b80650032 0x46413a8c3302a5) (w 0x272048c26f04fe 0x1ac04583c70126 0x962007c195001e 0x19c1c9803b18c6)) (q (w 0x244007830d052e 0x6c1a4897b07d6 0x9444fc85b700ca 0x654047814f0596) (w 0x6428c809f00ae 0x19429b80650246 0x662b28d10801f 0x49a00dc0a10b8d))) (q (q (w 0xfea01dc0e51b7e 0x2edc0cd80451606 0x202c28185070e46 0x37c5128945128e) (w 0x270c1b28247019e 0x2974318863b14de 0x19429b803b0e6a 0xee4fc800f0afa)) (q (w 0x270c1b2819d0259 0x15e08180458afa 0x14dc16e803b034e 0xee4fc800f00ca) (w 0x8429b84a3127d 0x5d42db812104a2 0xec28c809f011e 0x8600789f900ca)))) (q (q (q (w 0x14dc16e8057048d 0x11201dc0df003a 0x14dc16e803b0482 0x14dc405801d0a32) (w 0x1dc037806513f2 0x23a00ec00f0042 0x84097801d013e 0xc340888850803b)) (q (w 0x860a782cb024e 0x14dc01dc577127d 0x6a022c5b70242 0x14dc0228175032a) (w 0x1ae16d808a80af 0x4b403583b70035 0x15c01080e5061a 0x1142db814f0a6e))) (q (q (w 0x11427985c68037 0x286411e823f05b6 0x1c6c2db801b0eee 0x8616d80a1058a) (w 0x8fc1fa8175093d 0x8416289c306ca 0x1c6c2db8777008a 0x7429b801b0a32)) (q (w 0x3e4fc8065001e 0x6e29b8539129d 0x1fea007c065001e 0x761fa83ef04e2) (w 0x1462010c0df065d 0x1161b282cb165e 0x140202bc1130541 0x12a472a81750306)))))) (q (q (q (q (q (w 0x19628984fd0b6e 0xc420980c302e1 0x8f400785130322 0xa9c3bb825b012a) (w 0xc6165818d115e 0x3c0c1857d1649 0xc2035c2cb134a 0x15f4035884d1bde)) (q (w 0xb2c12089a50c9e 0x3c2d085b7115e 0x26945e483ea8063 0x16840c6876b05c2) (w 0x1ae4578315001e 0x1ddc1ac85410151 0x16dc457831500d6 0xc6018800f0a26))) (q (q (w 0x22bc0a688a51341 0x213400785a1031a 0x34541f5406b8062 0x9c41e18777139a) (w 0x91c0c688af070e 0x1c8c00785a10b6e 0x152a045c06b134a 0x24ec045813100e2)) (q (w 0x144c0c6897f0186 0x4243414071801e 0x144c189854b0123 0x13f474e89f48127) (w 0x3c0b980710126 0x6341f5839900ce 0x146412381a7033a 0x326404983870002)))) (q (q (q (w 0x1c6123800f031a 0x3c28981210235 0x1ddc000854a8127 0x6741f78271139a) (w 0x9a40ea83bd03c6 0x3c289818d00e2 0x1c60498247034e 0x63403880910619)) (q (w 0xc74e895480e3 0x9a464c83eb0732 0xe340a780210a32 0x91c007818d00e2) (w 0x1644aa40218126 0x24b412885190006 0x1741154071801e 0xb344e68777000e))) (q (q (w 0x3c289854100e2 0x1192038c18d07de 0x152c12a8001059a 0x4c41f7810b00e2) (w 0x55c14b864f033a 0x144c0c6802100ce 0x91c0d38093001e 0x1464032800e8043)) (q (w 0x25fc045896100d6 0x1bc40f140218042 0xf9401240658dba 0xc4aa895712be) (w 0x25fc121887080d7 0x102443340718272 0x1564288408b92ea 0x27ca012c0250aca))))) (q (q (q (q (w 0x170a048c00f0006 0x1cd44aa83e509e6 0x20ec6de885e8127 0x24e00180930a82) (w 0x447a805d127d 0x4e417c89e1001e 0x25f204ac519001e 0x102442f409d8c06)) (q (w 0x277a04fc00f0a92 0x279c007809f00e2 0x90c4b0409f812a 0x2a61c3897f10e2) (w 0xe1c37b80250115 0x91c0d7806b04aa 0x25404e8735013e 0x16840494025801e))) (q (q (w 0x9c41e181950122 0x274012826903c6 0x1cd404f871b0eee 0x96123800f012a) (w 0x2182035c40111e9 0x144c0018205135a 0x22c1e989608117 0x1ec2045c00f0a26)) (q (w 0x246137887509c2 0xd8c148846d027d 0x2a242e7825905ce 0x154c22d83ef07d6) (w 0x4a4082830d00ce 0x19e1378199021e 0x2d40a0846d0149 0xf0c04180cd0b9e)))) (q (q (q (w 0x92c1358055061a 0x1ec41508341006a 0x9a413a80670262 0x22c13782fb0dc2) (w 0xcac29e85450a8e 0x69c1a2851900ca 0xd60128199048e 0x14643d383870115)) (q (w 0x66412381a7068a 0x1dcc29e808a80cf 0x24403382710786 0x146401a8103024e) (w 0xcac0128199068a 0xa2012c247034e 0xa6001895f12b6 0x26844b080611315))) (q (q (w 0x78c28c82690052 0x24b404487a7070e 0xa44a74035801e 0x69c1a28519125a) (w 0x9c41e18773001e 0x940c68247006a 0x42404d85cc8053 0x7541de830d04b2)) (q (w 0xf0c0b981a702ae 0x634123803504e2 0x15140144061804a 0x250a014c53d00c2) (w 0x4c407789af0b42 0x6342a489dd052e 0x3c01480250042 0x2842ba889680c3))))))))) (q (q (q (q (q (q (q (q (w 0x18418685171286 0x1d9c28c854913ba 0x5cc1e180290042 0x940c6803504e2) (w 0x82012c247001e 0x9412381a709e2 0xd62898e988053 0xd4030ca3910c9)) (q (w 0x9c44e683eb0732 0x1e9c3b8801c806b 0xe1c17d8034803b 0xa400e854b04aa) (w 0x3c289808f0a32 0x760128247034e 0x5d428984d700c1 0x9bc007801d031a))) (q (q (w 0xd6000893e8053 0x159401a8b2512fd 0x146409c876b0e9a 0x9403286e30052) (w 0x76007801d02ea 0x144c00e83870a95 0x9435280fb001e 0xa6030800e803b)) (q (w 0x152400780031a59 0x1842a0806a80c3 0x742a480210052 0x11c0544029801e) (w 0x3c352802904de 0x9400e85490042 0x15040b3822a8043 0x8428c813905f2)))) (q (q (q (w 0x940078513003a 0xf0c1388066803b 0x6643ba82150056 0x91c0d38025003a) (w 0x14f4617893e803b 0x151400e82cb0a32 0x964d585188043 0x390c014c0450039)) (q (w 0x84014804f0042 0x74165851906ca 0xc2a28a24803b 0x28a2010c01d001e) (w 0x841ac85191d5a 0x3c289801d01d2 0xc03840218a8e 0xa420489548053))) (q (q (w 0x1462014c15b01d2 0x256c47a805d02c2 0x74074800f125a 0xc0c4402b8d4a) (w 0x168407c40458272 0x1a2c02289550056 0x7407480cf0a92 0x21c2015c021001e)) (q (w 0x60c0bc884d0062 0xd6451485190952 0x3c289804712fe 0xc607d801d01d2) (w 0x74067878112fd 0xc007802101f6 0x1462022c02b001e 0x255447a816700b2))))) (q (q (q (q (w 0xac2028031008a 0x3a4007892d0792 0x745128021003a 0xae06780d88043) (w 0x3c0108031803a 0x11603780b68043 0x9ea018c031001d 0x1ddc182404784de)) (q (w 0x3c3528029007e 0x3a44aa857d0e6a 0x1462014c01d0062 0x23d42a2802900ba) (w 0xc6c0108959008e 0x1a9400e80e90062 0xa600e8031144a 0x13e00e80311449))) (q (q (w 0x15b441e81831649 0xf942048861031a 0x15144aa81670a32 0x23d4014879f009e) (w 0xc418d8959008e 0x8400e80e9001e 0x3a401589588053 0x44010800f003a)) (q (w 0x465c1800f8052 0x4e400ec53903cd 0x464ee871b0022 0x2da010cdeb1301) (w 0x11f41274029846a 0x16dc00189f88057 0xd6460f89a48063 0x151c29a853d0062)))) (q (q (q (w 0xc629e8545127e 0x42c0bb844d10e1 0x16bc1d38024809f 0x44c0bf89650352) (w 0xc72012c031009e 0x2184271839b1a16 0xfcc28c80030a3a 0x94432886315ea)) (q (w 0x42c0878105009e 0xc413780ef0226 0x4c403e8942804b 0x5d401281811082) (w 0x34c4b240258062 0x27e2025c9550096 0x3a4025804f8a26 0x960188025019e))) (q (q (w 0x92018c3e51385 0x18e41094025830a 0x4115404b89b2 0x191405b405d91ee) (w 0x19609c81a480c3 0xd1a033c1a306dd 0x1c0c20a406b858a 0x1c632881c280df)) (q (w 0x2da002c1b50009 0x40c05b408385a6 0x22e16d80b68113 0x2da047c2dd016d) (w 0x18ec05b40918c7e 0x25631580b68127 0x2da04dc641016d 0x18d405b409d8c62)))))) (q (q (q (q (q (w 0x28616480b6813f 0x2da03dc07b016d 0x20405b407f80fe 0x1de03b80b68103) (w 0x2da052c1cd016d 0x7dc05b40a983ea 0x2c60fc80b68157 0x2da05ac1fd016d)) (q (w 0x8c405b40c383f6 0x34e11780b6819b 0x2da06cc237016d 0x84410640b78466) (w 0x40e10881dc81f7 0xa0a084c26f070d 0x4662e3849d082e 0x46e03b84ab0619))) (q (q (w 0xd2a090c7171d4d 0x30c18641238552 0x20c0508258824f 0x2a4147833a8253) (w 0xe6437a8998825f 0x263c077833b0682 0xcea077c715016a 0xe6a09fc0c3023e)) (q (w 0xbfc0944141814a 0x91a0a4c12101b2 0x46a0a7c0e5014a 0x83c014411b816a) (w 0xffc06c4153810e 0x21a0abc33b0682 0x43c27040838106 0x1c741c2897e821f)))) (q (q (q (w 0x5860a5832482b7 0xb6017802d1439 0xa2017c48500e1 0x15dc577407182ae) (w 0x10b20abc1b701b6 0xfdc3f2860d08b2 0xc443c186d31552 0x2bbc0da8adf0a0e)) (q (w 0x36c060837f06da 0x964044808682cf 0x239a02ac0ab00aa 0xe441fa83ed031a) (w 0x33403b81de82d3 0x1ba0b6c1e101b2 0x19dc3e58a2b00d6 0x492035c4910c4a))) (q (q (w 0x1a2092c09d0162 0x17da034c677002a 0x3320b8c0930296 0x1dc186405580aa) (w 0x22413f4173808a 0x41406f829e82ef 0x30c08f8302820b 0x94413b8176823f)) (q (w 0x6060ad896482ef 0x15f41aa81190b85 0x6264868185124a 0x3fa041c0890105) (w 0x17dc2fa84070dea 0x28404340ff84d2 0x2e0c2800a8323 0x18e014806302a5))))) (q (q (q (q (w 0x1fe045807f010d 0xf44026825f017d 0x5fc1d08ddb0502 0x46c03840bf96aa) (w 0x176c06480b50226 0x9c40e440c9812a 0x9a409280eb04b2 0xb142ed82c10296)) (q (w 0x9c40dd411b813a 0x358c229800c824b 0x5fe658892d0aee 0x27405080b101b1) (w 0x12f42cf85c48333 0x614005824d001a 0x66e08981d6801b 0x676157837b07ad))) (q (q (w 0xdf4573857d0231 0x5e442d4119830a 0xeec22041a5830a 0xd3409b41a7816a) (w 0x2e4042815502b2 0x1ec0c587a50116 0x20ec25d8c771216 0x35440e812d0086)) (q (w 0xd3c58b803f0b8e 0x25346588c8f0076 0x10e496893f1292 0x5ca042c3bb027d) (w 0x27405a81490956 0x4fe0898130826f 0x5320a4c43f0941 0x242c0a6c2c5031a)))) (q (q (q (w 0x217c56f86d71bce 0x2e0c58b89510b4e 0x10e021893f069e 0x1e6c283802d0f05) (w 0x24b402688790066 0x522016c0d505da 0x21441d84e3048a 0x2b7c08681a70776)) (q (w 0x23cc42f890b0306 0x10c0c285990b4e 0x26cc1808a34810b 0x33c01c850301da) (w 0x44c03d813f0172 0x60c41d808b0e2e 0x15dc2e084bb1216 0x6140ba808511e6))) (q (q (w 0x61402140398086 0x10c0998038810b 0x53404c894c8173 0x252409682ad0306) (w 0xb41d683a90eb2 0x242c17685bd0b4e 0x10c01c80850172 0x33e40af40438a26)) (q (w 0x24fc01c892d0086 0x1b4c0f5860a8073 0x251c56f81670d16 0x24b42ef803b129a) (w 0x10e01c85130176 0xe402181571289 0xacc0d881f28087 0x20ec1b28096810b))))))) (q (q (q (q (q (q (w 0xfc09680c11216 0xd3c479894d07d2 0x10e16280430076 0x101c0d78365098d) (w 0x3044a289511216 0x2e0c1f4850715de 0x10c01d834f02ae 0x1abc4a640438072)) (q (w 0x101c0d08479098e 0x16943ac8d3f035e 0x2514485802d06ca 0x20744c68a1d0a0e) (w 0x2be40f881ff02be 0xd3c15689e502ae 0x10c17689490076 0x10e01c892d0a26))) (q (q (w 0xb6204bc2c5026d 0xbfc19f40b98de2 0x35616283bf04b2 0x962076c1ed061d) (w 0xb1440d410d858a 0x4ce162829c825b 0xcda09bc2c50845 0xb141df413f858a)) (q (w 0x55616284b68293 0x12420acc2c50d75 0xb141364167858a 0x5d6162839482e7) (w 0x152094c2c50251 0xb140354055858a 0xdfc1b681c480d7 0x36c0ff830b02c6)))) (q (q (q (w 0x35c129418385da 0x37220d3c2ed01a2 0x15044a741b18782 0x6c4d28359036b) (w 0x4e44f041bb95e2 0x25c43ab81aa837b 0x6ae0dd897f0036 0x6ee18387970615)) (q (w 0x241fe83291491 0x1600281ba8013 0x242a091cbe10245 0x27740d540118022) (w 0x21cc09d89068357 0x70e2a381808377 0x6c0f387570355 0x6ae02685248037))) (q (q (w 0x26520e2c25f0d61 0x48c51641a38346 0x72e0f289628247 0x241a0e6c1e512e5) (w 0x98c50e405d80ba 0x2bc6fb41cf9506 0x51c17940af86e6 0xbe1ce802e828f)) (q (w 0x2b1205ec5a70179 0x178c36c4145828a 0xbbc1b6830883a3 0x7460e8830683af) (w 0x25520e6c1cd12c9 0x6ac54541dd8396 0x4c47b41ab8746 0x4c47a41df921e))))) (q (q (q (q (w 0x10c49f41e5921a 0x79e03280ba8087 0x25040f5c139127d 0x196032896a83db) (w 0x73400180010395 0xd44a041f18352 0x167c09a85c4806b 0x7ce2b3801a826b)) (q (w 0x24b460d81a71bcd 0x1361d1804d05da 0x23e20d3c53507cd 0x1364bb8097009a) (w 0x5142b887ef0365 0x13a406889c303a2 0x841c18b830382 0x1cd41768979125a))) (q (q (w 0x25c47c872302c6 0x2b12010c97d12ee 0x5a443283af02da 0x844c08b1f029a) (w 0x23e40268911011e 0x25f44ba8097013a 0x861f381a712ee 0x844b3815d0399)) (q (w 0x840be85350043 0x2d41f188628043 0xa1447b8399074e 0x1364b4892d032e) (w 0x141401186cf0305 0x2b042fc84070842 0x177c06d8a1d035e 0x25545c189810e06)))) (q (q (q (w 0x176c06488f90a62 0x25dc04a87130a6e 0x844fe818112f2 0x8429e815a8043) (w 0x2562a2893e8047 0x840ad80030046 0x14c44a040218036 0x25e05f80208047)) (q (w 0x1ee03d808b010d 0x10ac0d783ad0a1d 0xbb44cd892d00f6 0x17fc01085a119f2) (w 0x8406e850a80f7 0x2fe00d80010bfe 0x3262ff8af10041 0x2fc06480ef120d))) (q (q (w 0x17fc01080010b42 0x8e2a080230036 0x243a05fcde31215 0x8405f804d809a) (w 0x2fe01181ed0bfe 0x6c49681970491 0xa8c14484868193 0x6bc04680b70356)) (q (w 0x254c01b8033005a 0x2bc543842b03c2 0x19403c80970746 0x20404f80c908a2) (w 0x8c2ff8021017e 0xe2019c01b05da 0x84019808d8a6e 0x82019c0230bfe)))))) (q (q (q (q (q (w 0x1cd406585ff01ba 0x7b404bc02305da 0x6ec43140af8046 0xfb40c6876b15e2) (w 0xd941cc83af07d6 0x6bc0f08ab5158a 0xc84047808701b2 0x1ec452820a811f)) (q (w 0x27c047801f0b42 0xcc2ff80210102 0x25c0118451015e 0x6bc03f820a80f7) (w 0x36c2bb830b007e 0x27c047801f05da 0xcc2ff80210102 0x254c04b8451015e))) (q (q (w 0x84046802300f6 0x23d200fc0230bfe 0x7c07788ef044a 0x17fc01085a10046) (w 0x16dc38d854a8067 0x6c01185ff0042 0x8c0198450807f 0x8c2ff8451009a)) (q (w 0x59408580e08067 0x79c05a871500e2 0xcc39a822b00f2 0x24b401f8081013e) (w 0x8c2ff8021003e 0x3bc10240338036 0x842d0801b003e 0x98201fc0230bfe)))) (q (q (q (w 0x254c47b80b5038e 0x17fc0108033007e 0x8c046801f0046 0x60200fc5ff0042) (w 0x2bc40c040218a7a 0x4285853d0047 0xce2a089410036 0x6c0198003127d)) (q (w 0x814063845c807f 0x13600d80330e36 0x1684038c1d30c21 0x17403c89f50746) (w 0x13422881a30272 0x136019801b003e 0xcc00d80dd0409 0x1ec2a2818080f7))) (q (q (w 0x244af403f807e 0x168409d80e1029a 0x68c09c805d03ba 0x6c026803f08a2) (w 0x6a004c033003e 0xe040c4403f8492 0x1c8c019803f06ee 0x6040018094807f)) (q (w 0xfe019801b007e 0x124c2e28daf00a5 0x33f40c28c8d06ea 0x2449685a101f2) (w 0x1e4032801f0346 0x6c019803f08a2 0xcc01f81ea809b 0x114402681a90a8a))))) (q (q (q (q (w 0xfe019801b007e 0x13600d8af10709 0x7742d080f90025 0x13422881a30272) (w 0x7c0198009007e 0xcc28440098036 0xfa44a940138012 0x244fc80330012)) (q (w 0x1362d3815e807f 0x73c2d286d301d9 0x21b406d815f1632 0x3840a6896f0d16) (w 0x25a44b58953125a 0x7342288079003e 0xcc004803f0026 0x25ac4a9892d009a))) (q (q (w 0xcc0048013039a 0x1acc262820a809b 0x1a2c1f582a30116 0x634054896f025a) (w 0x25a40e381550776 0x1742288079039a 0xfc00f8013009a 0x14e00d80330012)) (q (w 0x31da03dc1df0035 0x1ca402881ef0f7a 0x10a412b80bd0132 0x1ec3458dbd172e) (w 0x14c4318af500da 0x7c4b4896b125a 0x2401f81cd08a2 0x26009804d0066)))) (q (q (q (w 0x14c401c40138a6e 0x22009c0090026 0x17a004c013009e 0x10a009c009054a) (w 0xf1200fc5310a6e 0xd0419f872f0402 0x27e2019c0b90ea2 0x3ca00fc513003e)) (q (w 0x3c43c6872b06da 0xebc07b832d035a 0xe6004892d05da 0x1f1c0d0875900e9) (w 0x75c2d2859d005a 0x36c0af8577039e 0xb600489e5125a 0x1201fcae303fd))) (q (q (w 0xba42d08ad313a2 0x6c00f8065125a 0x1600489e505da 0x7c02e801f03b6) (w 0x7c01040438036 0x7c0108af10086 0x34406b80f48043 0xba44968deb035a)) (q (w 0x812021c00905da 0x8400f80650072 0x6bc163404d8036 0x241ec803700ce) (w 0xfa01bc01f12a6 0x1ac0d18e8f0732 0x1e40c6876b02ce 0x38400d8009006e)))))))) (q (q (q (q (q (q (w 0xde00f895308a2 0x25bc01b815701f9 0x6c102800912a6 0x14010801f08a2) (w 0x840c08205009a 0x604578801b003e 0x7c42284037803e 0x6c01080370b6e)) (q (w 0x27ec01b403f803e 0x51c3c64037803e 0xe0c0d680d11386 0xbb4174892d1bd6) (w 0x81401b800312b6 0x8400f803f0012 0x25ac01c40378036 0x6c00f8021040a))) (q (q (w 0xdc01682048073 0x844a9896b0302 0xb601c801f0036 0x6040168af10009) (w 0x6c00f8021040a 0xb600f89fb000b 0x72c4ad80730085 0xdc002802d0006)) (q (w 0x2400f8021040a 0x7c0ed40058036 0x71a010c01f12a6 0x232c56a80e103c2) (w 0x7c0c08009057a 0x2eec0d1402d800a 0xf6c2fd81590cc2 0xfac46b896f0546)))) (q (q (q (w 0xeec0858155031a 0xd9420380e1035e 0x141c40e8aef0e06 0x15dc03c80fd0182) (w 0x6041f4815701b6 0x8427e8973000a 0x27ec00d8009003e 0x7c1f38af1003e)) (q (w 0x84000850a8043 0x7c0c08af10036 0xf42e140378a7a 0x61400982b70926) (w 0x33f44ad892d06ea 0x2400f81810b42 0x6c0108003006e 0xc840f2401383e6))) (q (q (w 0xdc0098963000a 0xe6010801b0006 0x48c3de823b0109 0x15ac0bc849308aa) (w 0x24b41d5881d0af6 0xe407c895b0642 0xc00481dd0b42 0x1400d80370042)) (q (w 0x37f41f5403d8bbe 0x42c0c683bb01aa 0x80c096803d01c2 0x176c38a86290c3a) (w 0x92401c80f900ce 0x1400981dd0b42 0x84001803712c6 0x7b201ec01f0036))))) (q (q (q (q (w 0x85a01fc01f006e 0x7841018ad5025a 0x168407c80671162 0x654002800903ba) (w 0xf44ab802d0416 0x258c0e58039007e 0x4c12480210006 0xb600d801f006e)) (q (w 0xe641dd80b310c1 0xf44ab81b7005a 0x7742d08039007e 0xc0048005125a) (w 0xdc00982490042 0x8a002c01b003e 0x1400d801f0ace 0x2647680a2800b))) (q (q (w 0x5a009cb4112dd 0x1429885190002 0x6c27e89e08037 0x14139888e8037) (w 0x5e0028016803f 0x1640c040218a62 0x6c0108513125a 0x5cc2a6401b8a7a)) (q (w 0x8606180cd0052 0x28402a80df0619 0xac409982730082 0x19dc38481710556) (w 0x8e00280930296 0x1bcc29685990b85 0x61413881c901d6 0x44404380630252)))) (q (q (q (w 0x46c2be8269008a 0x14dc049814b022a 0x54a016c0050036 0xb401bc30d00ee) (w 0x29c29b81150236 0x24c0a5801b04d2 0x5c0118519000a 0xb60c2817e8047)) (q (w 0x2ac09981250219 0x11404380290532 0x2c40994039800a 0xdc03b814f0052) (w 0x140538039061a 0xb6016894c8053 0x2ec47983a318ea 0x5c29b801b127e))) (q (q (w 0x46428c40238046 0x1e843f54039925a 0xbd4671842d0202 0x2a1c19886930c02) (w 0xe8c0f48353145e 0xf605d8165128e 0xf201fcd330219 0x1433b82691006)) (q (w 0x1a6c099803e8083 0x75401e806f00d2 0x9a401c86770082 0x1429b801b125a) (w 0xe6011853711e6 0x1de42ba819f1411 0x359a01ec5b70a32 0x7540ec82a308ee)))))) (q (q (q (q (q (w 0xe7c07f83d51a7e 0x4cc0138577030a 0x136c3f1803d0cee 0x62c1d1863900fa) (w 0x218c47b8187107e 0xf24011896b02ca 0x25c400d89530b6e 0x25040028039125a)) (q (w 0xaec56340398072 0x8c29b8012807b 0x6c49f40138072 0xe8c63a8227005a) (w 0x4e01c80230026 0x5c011c53711e5 0x3c48540138026 0x243a01cc537000a))) (q (q (w 0x242a01fc005001e 0xe401f40418a6e 0x3c48e40138026 0x1140c881328073) (w 0xb1c38480370556 0x52c13480a70126 0x2db428c4037800a 0x54201bc013006e)) (q (w 0x18941d181b90856 0x378c2288aa102a2 0x6c10285130036 0xde00980370a26) (w 0x4e4014809b127d 0x144c00d826908a2 0x812014c0050296 0x144c00d80291bc6)))) (q (q (q (w 0x114401e816a8053 0x144c00d8de30746 0xf400188f4807b 0x16dc01b877d0052) (w 0xa600d83c90026 0x6c0148b4312c1 0x3c12440298026 0x4c002801b0a26)) (q (w 0x1401480390052 0x465a180108027 0xa6009801b13b5 0x1c6c2a480110039) (w 0x722009c0130052 0x140f1401d800a 0xde00282468053 0x39201cc00501bd))) (q (q (w 0x14128403d800a 0x10e0028254807f 0x9ba026c00504d1 0x14138404f800a) (w 0x14e00281d480a3 0x9fa02ac00504ed 0x14143405f800a 0x196002829880c7)) (q (w 0x4ca033c0050535 0x1409b4069800a 0x1b6002810680d7 0xa82037c00501c5) (w 0x1419a4073800a 0x1de002813e80eb 0xe1a03dc0050665 0x1414f407d800a))))) (q (q (q (w 0x21600280ac80ff 0x52043c00501d1 0x141814015800a 0x23600281748117) (w 0xed2013c005004d 0x1418d408f800a 0x26600282fc812f 0x3a04dc0050295)) (q (w 0x14023400f800a 0x27e00280a4808f 0x222012c0050049 0x1402b4089800a) (w 0x28600280a680af 0x582051c0050325 0x1408440a5800a 0x2ae002814e814f))) (q (q (w 0x5da056c0050209 0x1404140af800a 0x2c6002811e8107 0x66a059c0050281) (w 0x2e2400b4005800a 0x4c0be8180816f 0x2f600989e68173 0x117c03282930219)) (w 0x12e3b4801f0096 0x4e289801313f1 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139102516093015),(1,8120885333),(2,135254360178871),(3,16979255381),(4,67128163962743809989046682798271086633),(5,53332421566529),(6,34156065550753897650855991),(7,193),(8,1121506264888303701),(9,15369691318),(10,15504023735),(11,15369683030),(12,121502544691231),(13,1876181),(14,134152365310100),(15,1153060609002873019),(16,8560140531147125874728),(17,14429896758),(18,12281454625),(19,8265105181868898828373),(20,134153036513428),(21,37480722248666069948809260),(22,594271669059109905684322852919),(23,277331515718277365468026486828),(24,1135023662719311932),(25,344406634034352428675581653027189691695239),(26,1139528366891671636),(27,12617810068),(28,1220755),(29,116561655111773),(30,1220741),(31,2072821),(32,14429978688),(33,2007253),(34,9195020328),(35,15503646855),(36,16711860348),(37,1139543212245655753),(38,2007269),(39,1499315),(40,1532083),(41,15369347237),(42,16980091053),(43,135254360121519),(44,68725987008578),(46,963870384137904182),(47,134153036554404),(48,132506789158952),(49,9076897063190163275924),(51,134152365383828),(52,16980091054),(53,9445872513900143394990),(54,14429667475),(55,117108324352147),(56,3800466180030908055607),(57,135252212572310),(58,15369429125),(59,1139548706716352662),(60,1139528367697559616),(61,9002875904114023579796),(62,14295728306),(63,9076897068139576213652),(64,13490004008),(65,1085495065156059176),(66,10773353456489376055300),(67,1745045),(68,11611185192),(69,118209782268054),(70,135253286379669),(71,117657744490582),(72,136904835899432),(73,132506789388328),(74,15101231188),(75,10000318548),(76,118210453495967),(77,15369281576),(78,132506789404712),(79,11074052136),(80,16375906451),(81,125906699345960),(82,125906363514920),(83,14295728311),(84,100617059360808),(85,12617556008),(86,1108019661638131859),(87,139100503253032),(88,118209782013992),(89,117110270369832),(90,127005875298344),(91,1031441970801319956),(92,15369765046),(93,876630),(94,15369420920),(97,100616522227752),(98,136902620348480),(105,792724804889280552),(106,9076622338665963839638),(115,14362001492),(125,1035923583015108649),(129,1026915284114505769),(134,12483674284),(135,12282159236),(139,170158797699029968320838334887631020982304),(140,68725986836545),(144,118209782366374),(147,824250550828695592),(151,824256050333138984),(154,463924093772226592),(156,8322211925),(158,16711860310),(161,549711270762787298126807056526),(164,105015642783903),(178,477434891244937247),(181,1139542655241158743),(183,9335016377178527531072),(189,37783101304556011257348161),(190,15034146912),(191,279806488991789450800054853664),(192,15034138720),(204,1085494515534463016),(206,562985690569449504),(209,1035945570361876582),(210,105563720261665),(216,68009715129624356646543510),(218,16644743288),(222,8322482263),(225,16711860320),(226,62129789444141),(243,8322490475),(273,18611342099260499994968268333807779889),(276,60478978531359),(278,34156065550757746746867777),(346,1153058410315260133),(347,35737148137504),(369,88859848194340626935234600),(370,7382507579),(390,9798992004),(413,104465886920854),(452,68725181480980),(513,17614238570641620622588736080867328032),(517,1139536058171293783),(519,100615448461398),(533,8560329635047307460663),(535,35737282355232),(539,1139534415615606868),(551,56631627382820),(552,138552828133500),(558,1117010369560707136),(585,53332153065504),(608,954863736451006548),(639,9335178533710396661980),(652,2064508),(661,105007723020320),(678,104465886683271),(682,136905304703072),(691,1843321),(758,16711680064),(825,13429788193594314162220),(982,3252517),(987,3252519),(998,14352044320389790793794),(1016,14610298737421724516418),(1060,3726679202636424126496),(1086,53332153114656),(1174,67),(1175,1116993323036344440),(1249,8389361724),(1255,8744711522236567945300),(1264,983124),(1278,1843286),(1279,12885590080),(1346,8389492796),(1351,3911146640623465406505),(1382,55531042119757),(1419,53332622876704),(1462,68725987008577),(1463,138551351550127),(1484,105565935476894),(1501,62129655570480),(1508,12818817118),(1524,1080990368634101844),(1526,81922005573714),(1551,8389304385),(1558,68725315739679),(1594,6510305342),(1598,508942496047636512),(1607,53332421550112),(1655,59380540940356),(1695,14942340134597927993410),(1713,53332622876737),(1751,53332622811168),(1762,53330676514871)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2675390 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x19600d800f1219 0x5a04ac01b0129 0x4c05c80950006 0x3c22e4013817a) (w 0x8205cc01b012b 0x6c4af80970126 0x4c05280a30136 0x4e409080168127)) (q (w 0x146403480a90126 0x2f600980a3009e 0x13403a80a10619 0x2c4050c0130136) (w 0x24c05b80bf8026 0x2f400980a5019e 0x8601080a08127 0x1304022812f01a5))) (q (q (w 0x26c00d80750142 0x28c03480130152 0x256c0bd40458026 0x256405f8953124a) (w 0x1144b18013002a 0x5a022c01b0126 0x24e02280bf0272 0x2fc05280cf016d)) (q (w 0x2e40098093008a 0x2440104045817e 0x4c04d80a3008a 0x218400c80328043) (w 0x1a402f805301aa 0x103c0568057061a 0x941e4804d00ea 0x255400987170a26)))) (q (q (q (w 0x177c4e785350036 0xaa00cc01b12c6 0xb943598bbb038a 0x942ef8c7d085e) (w 0x1a2c01080130576 0x6c4ac80190057 0x14aa00cc013002a 0x1c5c012800506fa)) (q (w 0x250a00cc0130032 0x24b428980bb02ca 0x14c06a885e8067 0x13402b806900be) (w 0xcc08980130e2e 0x14d428c80130a6e 0xcc60f80188067 0x4e44ad81648033))) (q (q (w 0x60400b892d0036 0x30b400b40338032 0xce01980458032 0x4e44af804b127d) (w 0x6400b801b08a2 0x2fa2019c0450066 0x6c61682290272 0x4c00c8017002a)) (q (w 0x5a019c0330d4a 0x2c20140458032 0x10da025c5a10926 0x4c27f806b0362) (w 0x17a00fc769003e 0x7c03b805300aa 0xadc0258955031e 0x114012804d085e))))) (q (q (q (q (w 0x42c010895f12b6 0x4c00d803310c2 0xa94157802e803f 0xf5c54283d11386) (w 0x177c00f845106fa 0x6401280210036 0x3ea00fc92d0026 0x5242a6833b16de)) (q (w 0x2fb401480670262 0xc438892f031e 0x13c026887d0302 0x941e48021002a) (w 0x1c09c80330032 0x1e009807509ca 0x602010c045003e 0x9415a876f10fa))) (q (q (w 0x4c01087110032 0x1552017c045003e 0x84012802f10fa 0x7e022801f0026) (w 0x256400f817b0055 0x5400d895b124a 0x1c00ac0450026 0x640e14007808a)) (q (w 0x11400a800710fa 0x194003c013004a 0x169c0d28b16802b 0x1c007885b1222) (w 0x6600b8535002a 0x1c00d85130129 0x1a41c4891e8037 0x14c067805f06ca)))) (q (q (q (w 0x47403980d500c6 0x5c38b80190132 0x4c02680150036 0x3c00385ed000e) (w 0x14c429b893e800f 0x14dc4a2401381ce 0x2b341114015800e 0x358c2e383d50b4a)) (q (w 0x5e0c28dc506d2 0xe8c63a84fd0076 0x24b405d80150a6e 0x15dc00b40158026) (w 0x8a00bc3a318ea 0xb200ac17d002a 0x31d405d86a50a6e 0x8c00980150746))) (q (q (w 0x15cc424401582fa 0x5600a80408033 0xdc1ad80890219 0x2ac186803900da) (w 0x1a401885188037 0x1402b801b06ca 0x6e38b84fd0162 0x6744e1836b022d)) (q (w 0x13d40a1401f8aea 0x16c1258b990256 0x17c18681030a5a 0x1fc034803d011a) (w 0x1402b808b015a 0x1464003803f0e2e 0x358c2cc85a5003e 0x6c089842f191e)))))) (q (q (q (q (q (w 0x4c05d8025125a 0x16020817d002a 0x24a40c2817f002d 0xe8c63a896b12ce) (w 0x144b28013121e 0x23c0144015800e 0xcec05480c300d2 0x146401f80af0292)) (q (w 0x218c085804f0232 0x5e4b5892902ca 0x9c2d28d3f0011 0x24a400b842f0032) (w 0x94647896b12ce 0x5447b800712ca 0x4c002890f12e2 0x4f429c8005801e))) (q (q (w 0x40da4005800a 0x1c2009c0050013 0x168428980790746 0x4e28c8013000a) (w 0x5649680590009 0x14403e40138026 0x6640418069021a 0x2044a74017813a)) (q (w 0x4c0008993002e 0x2742154017800a 0x144c03c89590746 0x14640098017000a) (w 0x2682009c0050272 0x1428c801302d6 0x6fc3394013802a 0x101c042844f19de)))) (q (q (q (w 0x2044171842508ae 0x1f3425d87ad0f6e 0x171403080810fe2 0x4d401a800b1b5e) (w 0x79c09c85a10bae 0x174205802502d6 0x1302003c0070a26 0x25c1a0801d013e)) (q (w 0x68c02380b50e2a 0x5bc000804f000e 0x4e4496851300ba 0x4e44f08519007e) (w 0x27fa003c013000a 0xcea001cb6d0006 0x2e2d080a91792 0xd5c19d806f024d))) (q (q (w 0x43c005810d00f6 0x21c05980a700ce 0x2582005c04f0086 0x2414012800b10fa) (w 0x140038003123a 0x1e2a180038026 0x1428980490005 0x4e28980488017)) (q (w 0x2db448685490021 0x2c0018007000a 0x1400485188007 0x256c4928a8e800f) (w 0xc09c8007121a 0x4a001c015000a 0x1e002800316da 0xc00385490189))))) (q (q (q (w 0x1e02e89048007 0x6f2001c00f0005 0x600285190002 0x4486895b0019) (w 0x1409c8003125a 0x94249822c8013 0x4486895b124a 0x144c09c8009000e)) (q (w 0x5400180050b42 0x24fa001c5430003 0x400285490022 0x144c0c0800f0006) (w 0xe29e8001800a 0x2002c5470001 0x159c000400793fa 0x3c60f891c8003))) (w 0x1c00189610272 0x50002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h28 h36 h44 h52 h58 h59 h63 h64 h76 h92 h108 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2675390 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3703,(R u1 Z3 1),(R u1 Z3 1)⟩,Z979,(R u101 (R u65 Z1698 65) 101),Z2606⟩,⟨⟨(R u76 Z187 76),Z3987,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u21 Z1130 21),(R u37 Z1911 37),Z2796⟩,⟨⟨(R Z534 u12 12),Z4060,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u121 Z1277 121),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2976 121)⟩,⟨⟨(R u14 Z791 14),Z4139,(R u14 Z791 14),(R u14 Z791 14)⟩,Z1518,(R u14 Z2347 14),Z3318⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3824,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),Z1760,Z2645⟩,⟨⟨(R Z348 u69 69),Z4004,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1180,(R u37 Z1969 37),(R Z2856 u127 127)⟩,⟨⟨Z564,(R Z4079 u36 36),Z564,Z564⟩,Z1341,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3105⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4162,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1559,(R u63 Z2388 63),Z3430⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3909,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1052 21),Z1817,Z2689⟩,⟨⟨(R u1 Z420 1),Z4023,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1203,Z2025,Z2906⟩,⟨⟨(R (R Z668 u69 69) u78 78),(R Z4104 u36 36),(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,(R Z1391 u92 92),(R u108 (R u76 Z2264 76) 108),(R (R Z3183 u58 58) u190 190)⟩,⟨Z903,Z1596,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3519⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3970,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1080 21),(R u37 (R Z1888 u5 5) 37),Z2753⟩,⟨⟨(R u76 Z489 76),Z4042,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1228,Z2059,(R u121 Z2933 121)⟩,⟨⟨Z731,Z4121,Z731,Z731⟩,(R u85 Z1493 85),(R u101 Z2317 101),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z936,Z1641,Z2547,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3767,(R u1 Z10 1),(R u1 Z10 1)⟩,Z983,Z1729,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z285,Z3992,Z285,Z285⟩,(R u21 Z1142 21),(R u101 Z1933 101),Z2806⟩,⟨⟨(R u76 Z543 76),Z4066,(R u76 Z543 76),(R u76 Z543 76)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u108 Z2147 108),(R u121 Z2980 121)⟩,⟨⟨(R Z802 u12 12),Z4144,(R Z802 u12 12),(R Z802 u12 12)⟩,Z1530,Z2361,Z3323⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1027,Z1784,Z2676⟩,⟨⟨(R Z376 u136 136),Z4008,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1189,(R u101 Z1986 101),Z2863⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4083,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,Z1358,(R u108 Z2205 108),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u63 Z1566 63),(R u63 Z2394 63),Z3488⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3913,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1061 85),(R u108 Z1852 108),Z2694⟩,⟨⟨(R u65 Z441 65),Z4028,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1215,(R Z2034 u36 36),Z2910⟩,⟨⟨(R u14 Z681 14),(R Z4108 u36 36),(R u14 Z681 14),(R u14 Z681 14)⟩,(R u21 Z1449 21),(R u108 (R u76 Z2269 76) 108),Z3205⟩,⟨Z920,Z1606,(R u108 Z2462 108),Z3545⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3974,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R Z1102 u150 150),(R u101 Z1892 101),Z2768⟩,⟨⟨(R u76 Z501 76),Z4046,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1232,(R u57 Z2074 57),(R u121 Z2937 121)⟩,⟨⟨Z771,Z4126,Z771,Z771⟩,(R u14 Z1503 14),Z2332,Z3304⟩,⟨Z945,Z1652,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3810,(R u65 Z21 65),(R u65 Z21 65)⟩,Z989,(R Z1735 u36 36),Z2621⟩,⟨⟨Z331,Z3996,Z331,Z331⟩,(R u85 Z1158 85),(R u101 Z1937 101),(R u63 Z2815 63)⟩,⟨⟨(R u76 Z547 76),Z4070,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1322,Z2168,(R u121 Z3029 121)⟩,⟨⟨Z811,Z4150,Z811,Z811⟩,Z1541,(R Z2377 u78 78),Z3328⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3900,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1037 u92 92),Z1797,Z2680⟩,⟨⟨Z401,Z4013,Z401,Z401⟩,Z1194,(R u101 Z1996 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4088,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u108 (R u76 Z2253 76) 108),(R u121 Z3150 121)⟩,⟨Z894,(R u63 Z1573 63),Z2417,Z3496⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3961,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1066 85),(R u108 Z1861 108),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u14 Z465 14),Z4032,(R u14 Z465 14),(R u14 Z465 14)⟩,Z1219,Z2046,(R u57 Z2925 57)⟩,⟨⟨(R u14 Z690 14),(R Z4112 u36 36),(R u14 Z690 14),(R u14 Z690 14)⟩,(R u21 Z1467 21),(R u37 Z2281 37),Z3209⟩,⟨Z925,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u108 Z2480 108),Z3561⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3978,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1106 85),(R u101 Z1898 101),Z2776⟩,⟨⟨Z524,Z4052,Z524,Z524⟩,(R u57 Z1245 57),(R u121 Z2096 121),(R u121 Z2941 121)⟩,⟨⟨Z775,Z4130,Z775,Z775⟩,(R u14 Z1510 14),(R u14 Z2339 14),Z3308⟩,⟨Z959,Z1656,Z2583,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3817,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),Z1754,Z2641⟩,⟨⟨Z336,Z4000,Z336,Z336⟩,(R u85 Z1168 85),(R u101 Z1941 101),Z2838⟩,⟨⟨Z555,Z4074,Z555,Z555⟩,(R Z1337 u92 92),Z2188,(R Z3050 u127 127)⟩,⟨⟨(R u76 Z822 76),Z4155,(R u76 Z822 76),(R u76 Z822 76)⟩,Z1553,Z2382,Z3384⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3905,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1041 u92 92),Z1811,Z2685⟩,⟨⟨Z405,Z4019,Z405,Z405⟩,Z1199,(R u101 Z2000 101),Z2894⟩,⟨⟨Z656,Z4096,Z656,Z656⟩,Z1384,(R u108 (R u76 Z2259 76) 108),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z899,Z1584,Z2437,Z3503⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3965,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1873 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u14 Z477 14),(R Z4038 u36 36),(R u14 Z477 14),(R u14 Z477 14)⟩,Z1224,Z2054,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R (R u14 Z697 14) u142 142),Z4117,(R (R u14 Z697 14) u142 142),(R (R u14 Z697 14) u142 142)⟩,(R u85 Z1482 85),(R Z2299 u173 173),(R u63 Z3231 63)⟩,⟨Z929,Z1634,Z2511,Z3613⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3983,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1110 85),(R u37 Z1906 37),Z2791⟩,⟨⟨Z530,Z4056,Z530,Z530⟩,(R u121 Z1265 121),(R u121 Z2109 121),(R u121 Z2945 121)⟩,⟨⟨(R u14 Z781 14),Z4135,(R u14 Z781 14),(R u14 Z781 14)⟩,(R u14 Z1514 14),Z2343,(R Z3313 u127 127)⟩,⟨Z969,(R u37 (R u1 Z1672 1) 37),Z2591,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3704,(R u1 Z5 1),(R u1 Z5 1)⟩,Z980,(R u101 (R u65 Z1703 65) 101),Z2607⟩,⟨⟨Z190,Z3988,Z190,Z190⟩,(R u21 Z1131 21),(R u37 Z1912 37),Z2797⟩,⟨⟨(R u76 Z539 76),Z4061,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1288,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2977 121)⟩,⟨⟨(R u14 Z792 14),Z4141,(R u14 Z792 14),(R u14 Z792 14)⟩,(R u14 Z1519 14),(R u14 Z2348 14),Z3319⟩⟩,⟨⟨⟨Z35,Z3825,Z35,Z35⟩,Z1016,Z1761,Z2646⟩,⟨⟨(R Z349 u69 69),Z4005,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1182,(R u37 Z1970 37),(R Z2858 u127 127)⟩,⟨⟨(R u76 Z592 76),(R Z4080 u36 36),(R u76 Z592 76),(R u76 Z592 76)⟩,Z1352,(R u108 Z2197 108),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4163,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u63 Z1560 63),Z2389,Z3446⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3910,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1057 21),Z1845,Z2691⟩,⟨⟨(R Z429 u137 137),Z4024,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1206,Z2026,Z2907⟩,⟨⟨(R (R Z669 u69 69) u78 78),(R Z4105 u36 36),(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,(R Z1392 u92 92),(R u108 (R u76 Z2265 76) 108),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z904,(R Z1601 u127 127),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3521⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3971,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1081 21),(R u101 Z1889 101),Z2764⟩,⟨⟨Z495,Z4043,Z495,Z495⟩,Z1229,Z2064,(R u121 Z2934 121)⟩,⟨⟨Z736,Z4122,Z736,Z736⟩,Z1496,(R u101 Z2322 101),Z3301⟩,⟨Z941,Z1646,Z2548,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3769,(R u1 Z15 1),(R u1 Z15 1)⟩,Z984,Z1730,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z289,(R Z3993 u36 36),Z289,Z289⟩,(R u21 Z1144 21),(R u101 Z1934 101),(R u63 Z2811 63)⟩,⟨⟨(R u76 Z544 76),(R Z4067 u36 36),(R u76 Z544 76),(R u76 Z544 76)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u108 Z2154 108),(R u121 Z2981 121)⟩,⟨⟨(R u76 Z808 76),Z4145,(R u76 Z808 76),(R u76 Z808 76)⟩,Z1533,Z2367,Z3325⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3897,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1028,Z1785,Z2677⟩,⟨⟨(R Z377 u136 136),Z4009,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1190,(R u101 Z1987 101),Z2869⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4084,(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2214,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u63 Z1569 63),(R u63 Z2399 63),Z3489⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3914,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1062 85),(R u108 Z1853 108),Z2698⟩,⟨⟨(R u65 Z447 65),Z4029,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1216,Z2043,Z2911⟩,⟨⟨(R u14 Z683 14),(R Z4109 u36 36),(R u14 Z683 14),(R u14 Z683 14)⟩,(R u21 Z1452 21),(R u108 Z2270 108),Z3206⟩,⟨Z922,Z1608,(R u108 Z2466 108),Z3557⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3975,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1103 85),(R u101 Z1894 101),Z2769⟩,⟨⟨Z505,Z4047,Z505,Z505⟩,Z1235,(R u57 Z2076 57),(R u121 Z2938 121)⟩,⟨⟨Z772,Z4127,Z772,Z772⟩,Z1504,(R u14 Z2333 14),Z3305⟩,⟨Z946,(R Z1653 u92 92),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3811,(R u65 Z22 65),(R u65 Z22 65)⟩,Z990,Z1750,Z2630⟩,⟨⟨Z332,Z3997,Z332,Z332⟩,(R u85 Z1159 85),(R u101 Z1938 101),(R u63 Z2823 63)⟩,⟨⟨(R u76 Z548 76),Z4071,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1331,Z2170,(R u121 Z3039 121)⟩,⟨⟨Z813,Z4151,Z813,Z813⟩,Z1544,(R Z2378 u78 78),Z3351⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3901,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1038,Z1799,Z2682⟩,⟨⟨Z402,Z4014,Z402,Z402⟩,Z1195,(R u101 Z1997 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z618,Z4092,Z618,Z618⟩,(R (R Z1367 u59 59) u155 155),(R u108 Z2255 108),(R Z3155 u127 127)⟩,⟨Z896,Z1574,(R Z2429 u127 127),Z3498⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3962,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1068 85),(R u108 Z1862 108),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u14 Z466 14),Z4034,(R u14 Z466 14),(R u14 Z466 14)⟩,Z1221,Z2047,(R u57 Z2926 57)⟩,⟨⟨(R (R u14 Z692 14) u142 142),Z4114,(R (R u14 Z692 14) u142 142),(R (R u14 Z692 14) u142 142)⟩,(R Z1470 u157 157),(R u37 Z2284 37),Z3210⟩,⟨Z926,(R (R Z1630 u64 64) u160 160),Z2485,Z3610⟩⟩,⟨⟨⟨Z177,Z3979,Z177,Z177⟩,(R u85 Z1107 85),(R u101 Z1901 101),Z2777⟩,⟨⟨Z525,(R Z4053 u36 36),Z525,Z525⟩,(R u57 Z1248 57),(R u121 Z2100 121),(R u121 Z2942 121)⟩,⟨⟨Z776,Z4131,Z776,Z776⟩,Z1511,Z2340,Z3309⟩,⟨Z962,(R Z1657 u92 92),Z2588,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3820,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1012 u52 52) u148 148),Z1755,Z2642⟩,⟨⟨Z343,Z4001,Z343,Z343⟩,(R u85 Z1169 85),(R u37 Z1959 37),Z2839⟩,⟨⟨Z556,Z4075,Z556,Z556⟩,(R Z1338 u92 92),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3052⟩,⟨⟨Z823,Z4157,Z823,Z823⟩,Z1554,Z2383,Z3424⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3906 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1044 21),Z1812,Z2686⟩,⟨⟨Z406,Z4020,Z406,Z406⟩,Z1200,Z2011,Z2898⟩,⟨⟨Z657,Z4098,Z657,Z657⟩,(R Z1388 u92 92),(R u108 Z2260 108),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z900,Z1585,Z2439,Z3505⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3966,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1076,(R u37 Z1879 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u14 Z478 14),Z4039,(R u14 Z478 14),(R u14 Z478 14)⟩,Z1225,Z2056,(R u121 Z2930 121)⟩,⟨⟨Z724,Z4118,Z724,Z724⟩,(R u85 Z1487 85),(R u101 Z2304 101),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z930,Z1635,(R u121 Z2516 121),Z3632⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3984,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1111 85),(R u37 Z1907 37),Z2792⟩,⟨⟨Z531,Z4057,Z531,Z531⟩,(R u121 Z1268 121),Z2112,(R u121 Z2973 121)⟩,⟨⟨Z785,Z4136,Z785,Z785⟩,Z1515,(R u14 Z2344 14),(R Z3314 u127 127)⟩,⟨Z970,(R u37 (R u1 Z1677 1) 37),Z2592,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R u1 Z6 1),(R u1 Z6 1)⟩,Z981,(R u101 (R u65 Z1704 65) 101),Z2610⟩,⟨⟨Z247,Z3989,Z247,Z247⟩,(R u21 Z1133 21),(R u37 Z1913 37),Z2802⟩,⟨⟨(R u76 Z541 76),Z4062,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1305,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2978 121)⟩,⟨⟨(R u14 Z793 14),Z4142,(R u14 Z793 14),(R u14 Z793 14)⟩,(R u14 Z1520 14),(R u14 Z2349 14),Z3321⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1021,Z1765,Z2674⟩,⟨⟨(R Z352 u69 69),Z4006,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1187,(R u37 Z1972 37),Z2859⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4081,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,Z1353,(R u108 Z2201 108),(R u57 Z3111 57)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4165,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u63 Z1562 63),(R u63 Z2390 63),Z3449⟩⟩,⟨⟨⟨Z88,Z3911,Z88,Z88⟩,(R u21 (R Z1059 u5 5) 21),(R u108 Z1846 108),Z2692⟩,⟨⟨(R u65 Z434 65),Z4025,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1213,Z2031,Z2908⟩,⟨⟨(R u14 Z674 14),(R Z4106 u36 36),(R u14 Z674 14),(R u14 Z674 14)⟩,Z1393,(R u108 (R u76 Z2267 76) 108),Z3193⟩,⟨Z906,(R Z1603 u127 127),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3524⟩⟩,⟨⟨⟨Z139,Z3972,Z139,Z139⟩,(R u21 Z1083 21),(R u101 Z1890 101),Z2766⟩,⟨⟨(R u76 Z499 76),Z4044,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1230,(R u57 Z2067 57),(R u121 Z2935 121)⟩,⟨⟨Z755,Z4124,Z755,Z755⟩,Z1500,Z2329,Z3302⟩,⟨Z943,Z1647,Z2560,Z3644⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3773,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z985,Z1732,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z3994 u36 36),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u85 Z1156 85),(R u101 Z1935 101),Z2813⟩,⟨⟨(R u76 Z545 76),Z4068,(R u76 Z545 76),(R u76 Z545 76)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u108 Z2156 108),(R u121 Z2982 121)⟩,⟨⟨(R u76 Z809 76),Z4146,(R u76 Z809 76),(R u76 Z809 76)⟩,Z1537,Z2369,Z3326⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3898,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1031,(R Z1787 u36 36),Z2678⟩,⟨⟨Z385,Z4010,Z385,Z385⟩,Z1191,(R u101 Z1988 101),Z2875⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4085,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2222,(R u121 Z3137 121)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u63 Z1571 63),Z2400,Z3491⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3915,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1064 85),(R u108 Z1855 108),Z2699⟩,⟨⟨Z455,Z4030,Z455,Z455⟩,Z1217,Z2044,(R u57 Z2923 57)⟩,⟨⟨(R u14 Z684 14),(R Z4110 u36 36),(R u14 Z684 14),(R u14 Z684 14)⟩,(R u21 Z1455 21),Z2276,Z3207⟩,⟨Z923,Z1614,(R u108 Z2467 108),Z3559⟩⟩,⟨⟨⟨Z174,Z3976,Z174,Z174⟩,(R u85 Z1104 85),(R u101 Z1895 101),Z2770⟩,⟨⟨(R Z510 u78 78),Z4048,(R Z510 u78 78),(R Z510 u78 78)⟩,(R u57 Z1239 57),(R u57 Z2080 57),(R u121 Z2939 121)⟩,⟨⟨Z773,Z4128,Z773,Z773⟩,(R u14 Z1506 14),Z2335,Z3306⟩,⟨Z954,(R Z1654 u92 92),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,(R u65 Z23 65),(R u65 Z23 65)⟩,Z992,Z1752,Z2639⟩,⟨⟨Z334,Z3998,Z334,Z334⟩,(R u85 Z1166 85),(R u101 Z1939 101),(R u63 Z2824 63)⟩,⟨⟨Z550,Z4072,Z550,Z550⟩,(R Z1335 u92 92),Z2183,(R u121 Z3040 121)⟩,⟨⟨(R u76 Z820 76),Z4152,(R u76 Z820 76),(R u76 Z820 76)⟩,(R Z1547 u78 78),(R Z2379 u78 78),Z3352⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3902,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1039 u92 92),Z1801,Z2683⟩,⟨⟨Z403,Z4017,Z403,Z403⟩,Z1196,(R u101 Z1998 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u14 Z621 14),Z4094,(R u14 Z621 14),(R u14 Z621 14)⟩,Z1378,(R u108 (R u76 Z2256 76) 108),Z3158⟩,⟨Z897,Z1580,(R Z2432 u127 127),Z3500⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3963,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1069 85),(R u108 Z1864 108),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z469,Z4035,Z469,Z469⟩,Z1222,Z2049,(R u57 Z2927 57)⟩,⟨⟨(R (R u14 Z693 14) u142 142),Z4115,(R (R u14 Z693 14) u142 142),(R (R u14 Z693 14) u142 142)⟩,(R u85 Z1475 85),(R u37 Z2287 37),(R u63 Z3225 63)⟩,⟨Z927,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2488,Z3611⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3981,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1108 85),(R u101 (R Z1904 u69 69) 101),Z2778⟩,⟨⟨Z528,Z4054,Z528,Z528⟩,(R u57 Z1251 57),(R u121 Z2102 121),(R u121 Z2943 121)⟩,⟨⟨Z777,Z4133,Z777,Z777⟩,(R u14 Z1512 14),Z2341,Z3310⟩,⟨Z967,(R Z1658 u92 92),Z2589,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3821,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),Z1757,Z2643⟩,⟨⟨Z344,Z4002,Z344,Z344⟩,(R u85 Z1170 85),(R u37 Z1960 37),Z2842⟩,⟨⟨Z557,Z4076,Z557,Z557⟩,Z1339,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u108 Z3095 108)⟩,⟨⟨Z830,Z4158,Z830,Z830⟩,(R u63 Z1557 63),(R u63 Z2385 63),Z3427⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3907,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1045 21),Z1813,Z2687⟩,⟨⟨(R u1 Z408 1),Z4021,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1201,Z2019,Z2903⟩,⟨⟨Z660,Z4100,Z660,Z660⟩,(R Z1389 u92 92),(R u108 (R u76 Z2262 76) 108),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z901,Z1587,Z2444,Z3506⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3968,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1077 21),(R u37 Z1880 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z479,Z4040,Z479,Z479⟩,Z1226,Z2057,(R u121 Z2931 121)⟩,⟨⟨Z727,Z4119,Z727,Z727⟩,(R u85 Z1488 85),(R u101 Z2310 101),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z932,Z1636,Z2537,Z3635⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3985,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1112 85),(R u37 Z1908 37),Z2794⟩,⟨⟨Z532,Z4058,Z532,Z532⟩,(R u121 Z1271 121),Z2117,(R u121 Z2974 121)⟩,⟨⟨Z786,Z4137,Z786,Z786⟩,(R u14 Z1516 14),(R u14 Z2345 14),(R Z3315 u127 127)⟩,⟨Z971,(R u37 (R u1 Z1678 1) 37),Z2593,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3765,(R u1 Z9 1),(R u1 Z9 1)⟩,Z982,Z1712,Z2613⟩,⟨⟨(R u14 Z264 14),Z3990,(R u14 Z264 14),(R u14 Z264 14)⟩,(R u21 Z1140 21),(R u101 Z1932 101),Z2803⟩,⟨⟨(R u76 Z542 76),Z4063,(R u76 Z542 76),(R u76 Z542 76)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2979 121)⟩,⟨⟨Z797,Z4143,Z797,Z797⟩,Z1527,Z2358,Z3322⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1022,Z1782,Z2675⟩,⟨⟨Z353,Z4007,Z353,Z353⟩,Z1188,(R u101 Z1985 101),Z2862⟩,⟨⟨(R u108 (R u76 Z598 76) 108),Z4082,(R u108 (R u76 Z598 76) 108),(R u108 (R u76 Z598 76) 108)⟩,Z1355,(R u108 Z2202 108),(R u57 Z3112 57)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u63 Z1563 63),(R u63 Z2392 63),Z3470⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3912,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1060 85),(R u108 Z1849 108),Z2693⟩,⟨⟨(R u65 Z437 65),Z4027,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1214,(R Z2033 u36 36),Z2909⟩,⟨⟨(R u14 Z678 14),(R Z4107 u36 36),(R u14 Z678 14),(R u14 Z678 14)⟩,Z1447,(R u108 (R u76 Z2268 76) 108),Z3200⟩,⟨Z908,(R Z1605 u127 127),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3525⟩⟩,⟨⟨⟨Z141,Z3973,Z141,Z141⟩,(R u21 Z1085 21),(R u101 Z1891 101),Z2767⟩,⟨⟨(R u76 Z500 76),Z4045,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1231,(R u57 Z2070 57),(R u121 Z2936 121)⟩,⟨⟨Z767,Z4125,Z767,Z767⟩,Z1501,Z2330,Z3303⟩,⟨Z944,Z1648,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R u65 Z19 65),(R u65 Z19 65)⟩,Z988,(R Z1734 u36 36),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R Z326 u5 5),Z3995,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1157 85),(R u101 Z1936 101),(R u63 Z2814 63)⟩,⟨⟨(R u76 Z546 76),Z4069,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1319,Z2161,(R u121 Z3027 121)⟩,⟨⟨(R u76 Z810 76),Z4149,(R u76 Z810 76),(R u76 Z810 76)⟩,Z1539,Z2372,Z3327⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3899,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1036 u92 92),(R Z1788 u36 36),Z2679⟩,⟨⟨Z400,Z4012,Z400,Z400⟩,Z1193,(R u101 Z1995 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4086,(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u108 Z2252 108),(R u121 Z3138 121)⟩,⟨Z883,(R u63 Z1572 63),(R u63 Z2401 63),Z3495⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3916,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1065 85),(R u108 Z1858 108),Z2700⟩,⟨⟨Z459,Z4031,Z459,Z459⟩,Z1218,Z2045,(R u57 Z2924 57)⟩,⟨⟨(R u14 Z687 14),(R Z4111 u36 36),(R u14 Z687 14),(R u14 Z687 14)⟩,(R u21 Z1458 21),(R u37 Z2278 37),Z3208⟩,⟨Z924,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u108 Z2478 108),Z3560⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3977,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1105 85),(R u101 Z1896 101),Z2771⟩,⟨⟨Z512,Z4050,Z512,Z512⟩,(R u57 Z1242 57),Z2086,(R u121 Z2940 121)⟩,⟨⟨Z774,Z4129,Z774,Z774⟩,Z1507,(R u14 Z2336 14),Z3307⟩,⟨Z957,(R Z1655 u92 92),Z2574,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R u65 Z25 65),(R u65 Z25 65)⟩,Z995,Z1753,Z2640⟩,⟨⟨Z335,Z3999,Z335,Z335⟩,(R u85 Z1167 85),(R u101 Z1940 101),Z2829⟩,⟨⟨Z554,Z4073,Z554,Z554⟩,(R Z1336 u92 92),Z2185,(R u121 Z3041 121)⟩,⟨⟨(R u76 Z821 76),Z4154,(R u76 Z821 76),(R u76 Z821 76)⟩,(R Z1550 u78 78),(R Z2381 u78 78),Z3359⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3903,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1040 u92 92),Z1808,Z2684⟩,⟨⟨Z404,Z4018,Z404,Z404⟩,Z1197,(R u101 Z1999 101),Z2887⟩,⟨⟨(R Z644 u5 5),Z4095,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1381,(R u108 (R u76 Z2258 76) 108),Z3166⟩,⟨Z898,Z1582,Z2435,Z3501⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3964,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1073 85),Z1867,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u14 Z476 14),Z4037,(R u14 Z476 14),(R u14 Z476 14)⟩,Z1223,Z2050,(R u57 Z2928 57)⟩,⟨⟨(R (R u14 Z695 14) u142 142),Z4116,(R (R u14 Z695 14) u142 142),(R (R u14 Z695 14) u142 142)⟩,(R u85 Z1481 85),(R u37 Z2296 37),(R u63 Z3227 63)⟩,⟨Z928,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 Z2490 57),Z3612⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3982,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1109 85),Z1905,Z2790⟩,⟨⟨Z529,Z4055,Z529,Z529⟩,Z1256,(R u121 Z2106 121),(R u121 Z2944 121)⟩,⟨⟨(R u14 Z780 14),Z4134,(R u14 Z780 14),(R u14 Z780 14)⟩,Z1513,(R u14 Z2342 14),(R Z3311 u127 127)⟩,⟨Z968,(R u37 (R u1 Z1666 1) 37),Z2590,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),Z1758,Z2644⟩,⟨⟨Z346,Z4003,Z346,Z346⟩,(R u85 Z1171 85),(R u37 Z1961 37),Z2851⟩,⟨⟨Z558,Z4077,Z558,Z558⟩,(R Z1340 u92 92),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3100 u92 92)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4159,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1558,Z2387,Z3428⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3908,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1046 21),Z1814,Z2688⟩,⟨⟨(R u1 Z414 1),(R Z4022 u36 36),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1202,Z2020,Z2905⟩,⟨⟨(R (R Z666 u69 69) u78 78),(R Z4103 u36 36),(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,(R Z1390 u92 92),(R u108 Z2263 108),(R (R Z3182 u64 64) u190 190)⟩,⟨Z902,Z1591,Z2450,Z3517⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3969 u36 36),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1078 21),(R u37 Z1885 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u76 Z488 76),Z4041,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1227,Z2058,(R u121 Z2932 121)⟩,⟨⟨Z730,Z4120,Z730,Z730⟩,(R u85 Z1490 85),(R u101 Z2311 101),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨Z934,Z1640,Z2541,Z3639⟩⟩,⟨⟨⟨Z186,Z3986,Z186,Z186⟩,Z1129,(R u37 Z1910 37),Z2795⟩,⟨⟨(R Z533 u12 12),Z4059,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u121 Z1274 121),Z2135,(R u121 Z2975 121)⟩,⟨⟨Z787,Z4138,Z787,Z787⟩,(R u14 Z1517 14),Z2346,Z3317⟩,⟨Z972,(R u101 (R u65 Z1692 65) 101),Z2594,Z3696⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
