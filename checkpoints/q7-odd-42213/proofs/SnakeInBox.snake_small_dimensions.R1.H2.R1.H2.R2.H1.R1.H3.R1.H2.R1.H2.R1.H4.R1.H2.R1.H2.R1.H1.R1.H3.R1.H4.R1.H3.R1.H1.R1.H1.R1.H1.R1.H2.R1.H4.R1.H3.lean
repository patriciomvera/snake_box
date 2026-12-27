import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 125357748158536) (lf 286727) (lf 286727)) (lf 8412526040113556504708) (lf 62128917192721) (lf 3358983)) (node (lf 92919001391241) (lf 16040452263) (lf 123709890928845) (lf 3424597)) (node (lf 117108525703317) (lf 4094124085) (lf 66527500738601) (lf 139647641436176)) (node (lf 8117414157133615890572) (lf 47833655336967) (lf 141303419363505) (lf 16644333688))) (node (node (node (lf 4630683653) (lf 15435874390) (lf 4630683653) (lf 4630683653)) (lf 10920940892388331929636) (lf 123709085524113) (lf 3309861)) (node (lf 112710479093893) (lf 132503030849705) (lf 105785658228184424664121374) (lf 3391845)) (node (lf 47830836371463) (lf 4228341815) (lf 136904835899561) (lf 136349643374616)) (node (lf 1318945) (lf 12175328519692063703106) (lf 991335) (lf 100067638165556))) (node (node (node (lf 11208302727) (lf 139653278580836) (lf 11208302727) (lf 11208302727)) (lf 1433763) (lf 16711852233) (lf 3473717)) (node (lf 82209907429036952849055752) (lf 1387141674136010772) (lf 15101321425) (lf 3482023)) (node (lf 10268893333) (lf 4228358177) (lf 7315693613) (lf 98966650126366)) (node (lf 88521357631633) (lf 7315497029) (lf 25502253116) (lf 116560447045686))) (node (node (lf 22541666230281) (lf 15906349229) (lf 1810525) (lf 3408201)) (node (lf 46732801122323) (lf 136901614297269) (lf 130857454854342) (lf 3473789)) (node (lf 981886983818403986) (lf 55531042021381) (lf 140203773452495) (lf 1597603)) (node (lf 29139809902597) (lf 16040714439) (lf 141303956250849) (lf 15033172035)))) (node (node (node (node (lf 1335429) (lf 136352864600136) (lf 1335429) (lf 1335429)) (lf 88859811120685952352403462) (lf 132505178595529) (lf 3457297)) (node (lf 7379454317793297612932) (lf 8781505959783715618958) (lf 1008927827197329612) (lf 3359063)) (node (lf 117110136348821) (lf 4094074909) (lf 62129453998121) (lf 92369177608216)) (node (lf 122606352326807) (lf 127007083520135) (lf 8892402629997261095088) (lf 100066832859176))) (node (node (node (lf 10000375941) (lf 16643981398) (lf 10000375941) (lf 10000375941)) (lf 6789194545579406164104) (lf 8855378520966094717072) (lf 3424553)) (node (lf 87420906365063) (lf 132503030833297) (lf 123710025097375) (lf 3539301)) (node (lf 100615985504407) (lf 8523341879) (lf 136904835670185) (lf 98966515908636)) (node (lf 53328528793625) (lf 1695939) (lf 1040471) (lf 116560312827956))) (node (node (node (lf 11208417415) (lf 139653412798566) (lf 11208417415) (lf 11208417415)) (lf 1417261) (lf 15101141145) (lf 3350935)) (node (lf 7674566190327676371080) (lf 34638307581975) (lf 1876069) (lf 3408249)) (node (lf 12416458905) (lf 1441185969645944864) (lf 132507057627309) (lf 10603905054)) (node (lf 123705863954577) (lf 14832738501) (lf 2089087) (lf 126456051843126))) (node (node (lf 79791760605864921497911300) (lf 3288719399) (lf 6241869853) (lf 3539273)) (node (lf 46730922074117) (lf 101716973658265) (lf 130857387475110) (lf 83572547584016)) (node (lf 85837127663781805736230924) (lf 112713432342661) (lf 9372026984762365821102) (lf 704547)) (node (lf 55528894275589) (lf 1712209) (lf 141303889133792) (lf 15435874371)))) (node (node (node (node (lf 1597575) (lf 125358553464916) (lf 1597575) (lf 1597575)) (lf 127004935774343) (lf 132505178595473) (lf 3408153)) (node (lf 9887797121270329483268) (lf 7583703087) (lf 53332690034719) (lf 3318163)) (node (lf 30238247673875) (lf 4094074925) (lf 128108608659657) (lf 109961363914776)) (node (lf 105014032031887) (lf 12101532530700077023300) (lf 2040037) (lf 11274993704))) (node (node (node (lf 1105927) (lf 15772418144) (lf 1105927) (lf 1105927)) (lf 8560118009301034123400) (lf 186923151433748) (lf 3162411)) (node (lf 96217938911367) (lf 1080961229026328720) (lf 1008928926708908190) (lf 3309933)) (node (lf 711652314142883974) (lf 105015911309471) (lf 909419) (lf 10469687324)) (node (lf 53328528777241) (lf 1925339) (lf 712759) (lf 126455917625396))) (node (node (node (lf 1122313) (lf 17046683755) (lf 1122313) (lf 1122313)) (lf 11879686309) (lf 123159531028632) (lf 3473729)) (node (lf 7674638256168252833928) (lf 105015642742935) (lf 1603340847951945764) (lf 3506553)) (node (lf 102815008792731) (lf 581699) (lf 1080994218401956012) (lf 131951999451166)) (node (lf 123705863905425) (lf 5436465223) (lf 140754603065566) (lf 136351656640566))) (node (node (lf 92919001325703) (lf 4228243471) (lf 6510321741) (lf 3293515)) (node (lf 83417800140907063963435012) (lf 1116994424494424216) (lf 57731273498665) (lf 98965710602256)) (node (lf 88521223348365) (lf 125908377182341) (lf 13577312605488510992464) (lf 15302156388)) (node (lf 95119098552453) (lf 53331750412305) (lf 3252619) (lf 16107724912)))) (node (node (node (node (lf 872488965) (lf 136353669906516) (lf 872488965) (lf 872488965)) (lf 8486285992611741450374) (lf 132506252353741) (lf 3522841)) (node (lf 95118293082253) (lf 3288670225) (lf 53332689936415) (lf 3473761)) (node (lf 30238247673863) (lf 103916332548268) (lf 132506789404841) (lf 125354526933016)) (node (lf 8191075032088930599054) (lf 13490512069) (lf 1876149) (lf 15771959336))) (node (node (node (lf 4764917767) (lf 126459138850916) (lf 4764917767) (lf 4764917767)) (lf 1433773) (lf 1540282755446259734) (lf 3326251)) (node (lf 26939175837705) (lf 169328817643556) (lf 1585320401457348640) (lf 3342703)) (node (lf 1261025489527685140) (lf 140200551833775) (lf 7584194661) (lf 136349911810076)) (node (lf 53328528744465) (lf 6241787981) (lf 17249018041) (lf 136351522422836))) (node (node (node (lf 40134925950983) (lf 139654620758136) (lf 40134925950983) (lf 40134925950983)) (lf 12684992677) (lf 14967087323) (lf 3178821)) (node (lf 84672462880915) (lf 855785096552431766) (lf 1892455) (lf 3375485)) (node (lf 120409073885339) (lf 55530505183301) (lf 110621361574202983892762670) (lf 12080021539)) (node (lf 1368227) (lf 7449862223) (lf 140203706269886) (lf 14227767363))) (node (node (lf 110510650499205) (lf 11879702671) (lf 105180088500219139439820828) (lf 3244369)) (node (lf 99516339626131) (lf 12685107355) (lf 66528037642341) (lf 123154966773776)) (node (lf 6936696433977169445004) (lf 1630279) (lf 13577312604388730732592) (lf 1925283)) (node (lf 99517413499013) (lf 53331750395921) (lf 3416479) (lf 17047249022))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126457259802696) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368103) (lf 101553310987325458780586000) (lf 3383707)) (node (lf 110511187435657) (lf 12819226767) (lf 123709890928797) (lf 3473749)) (node (lf 99516071190661) (lf 499771) (lf 57731139051561) (lf 85772107743256)) (node (lf 1302559) (lf 98530627489893313900199942) (lf 141303419314353) (lf 17046683683))) (node (node (node (lf 9463472261) (lf 876630) (lf 9463472261) (lf 9463472261)) (lf 10920940888539839889416) (lf 132505178546321) (lf 3326245)) (node (lf 112711552966797) (lf 132503030849681) (lf 140202833862875) (lf 3424613)) (node (lf 87421443301523) (lf 4228341791) (lf 128108474212521) (lf 139648178307096)) (node (lf 18144022470681) (lf 1695949) (lf 991319) (lf 12080144436))) (node (node (node (lf 13355786375) (lf 15772467302) (lf 13355786375) (lf 13355786375)) (lf 1532079) (lf 14295834777) (lf 3506485)) (node (lf 114908697043081) (lf 103916265447589) (lf 17248821469) (lf 3539313)) (node (lf 10268893321) (lf 1441185969645944864) (lf 110016382146554406048989228) (lf 13087522846)) (node (lf 123705863954589) (lf 7315628109) (lf 25502122044) (lf 12214517814))) (node (node (lf 40133852274697) (lf 15906218125) (lf 53332555817045) (lf 3424585)) (node (lf 29139004497941) (lf 101717107875993) (lf 130857454854310) (lf 3506557)) (node (lf 981886983952621714) (lf 97926090784102505085681668) (lf 140203773452463) (lf 13422362659)) (node (lf 55528894308389) (lf 13893165199) (lf 141304291852528) (lf 15033983072)))) (node (node (node (node (lf 1597573) (lf 139651399532616) (lf 1597573) (lf 1597573)) (lf 100617059377319) (lf 114912858284177) (lf 3522833)) (node (lf 7379454317793767399558) (lf 1450033) (lf 1008927827197264028) (lf 3408215)) (node (lf 7822122132367603810436) (lf 499765) (lf 66527500509225) (lf 98966247473176)) (node (lf 87421577519247) (lf 927851487757353094) (lf 9445818464107209818288) (lf 13087604776))) (node (node (node (lf 11074117765) (lf 17046683734) (lf 11074117765) (lf 11074117765)) (lf 8560118009301034123428) (lf 1744981) (lf 3457321)) (node (lf 113809185431687) (lf 132503030800529) (lf 140202833862815) (lf 3359079)) (node (lf 100615582834823) (lf 4228243487) (lf 9150666052579047833768) (lf 100066027552796)) (node (lf 2214846481) (lf 1794255) (lf 1040439) (lf 12080300084))) (node (node (node (lf 13355901063) (lf 16108052592) (lf 13355901063) (lf 13355901063)) (lf 4094042157) (lf 16711950489) (lf 3375425)) (node (lf 7674638247921714299016) (lf 105015777091751) (lf 59930430971941) (lf 3424633)) (node (lf 12416393353) (lf 175926021586976) (lf 130307497500845) (lf 123155906297886)) (node (lf 88521223381137) (lf 14832738445) (lf 69826438225983) (lf 12214689846))) (node (node (lf 84122371432583) (lf 4228259887) (lf 53332555767885) (lf 3162443)) (node (lf 46732801155093) (lf 136901614280873) (lf 1908841) (lf 85771570872336)) (node (lf 86322065875085) (lf 125907571875973) (lf 1974385) (lf 1335382)) (node (lf 88255274378863047984037892) (lf 53331750412361) (lf 3162371) (lf 15436636262)))) (node (node (node (node (lf 1335443) (lf 126458065109076) (lf 1335443) (lf 1335443)) (lf 127005875364007) (lf 123709085556937) (lf 3424537)) (node (lf 86321394720901) (lf 3288703017) (lf 53332690001999) (lf 3375457)) (node (lf 47830433718291) (lf 4094074909) (lf 128108608659625) (lf 116558433779736)) (node (lf 122606218076303) (lf 12101532526851584983048) (lf 2040021) (lf 123156577386536))) (node (node (node (lf 1543577607) (lf 131956428636256) (lf 1543577607) (lf 1543577607)) (lf 8560118009301034107016) (lf 186922681532436) (lf 3244331)) (node (lf 113810124955783) (lf 1482805) (lf 1843297) (lf 3342701)) (node (lf 819738705199775878) (lf 140200551866551) (lf 1941739) (lf 123155772080156)) (node (lf 2214830097) (lf 1053962173398220994) (lf 2039929) (lf 12080472116))) (node (node (node (lf 13745036271623) (lf 17047576702) (lf 13745036271623) (lf 13745036271623)) (lf 12685025453) (lf 136353670561944) (lf 3506497)) (node (lf 1543675923) (lf 104465954168998) (lf 1603338648727093284) (lf 3539321)) (node (lf 120407194837147) (lf 1614019) (lf 1067481769849749676) (lf 136350046027806)) (node (lf 303139) (lf 6376005711) (lf 140754603065534) (lf 139650191573046))) (node (node (lf 110512261111943) (lf 7449600047) (lf 6510321693) (lf 3342667)) (node (lf 83418980732527781374738436) (lf 4228358203) (lf 62129454243913) (lf 13087408144)) (node (lf 103914386137229) (lf 8412670172896167502018) (lf 13577312605488510992432) (lf 15435874339)) (node (lf 125905692598437) (lf 53331750395977) (lf 3293443) (lf 16643981379)))) (node (node (node (node (lf 2483101701) (lf 139652204838996) (lf 2483101701) (lf 2483101701)) (lf 1384489) (lf 123709085556881) (lf 3490077)) (node (lf 112710479126669) (lf 7583703081) (lf 69825498701855) (lf 3490145)) (node (lf 47830433718279) (lf 103916332548252) (lf 136904835915945) (lf 126454038577176)) (node (lf 8191210140627843104918) (lf 14027399367) (lf 1745077) (lf 131952670539816))) (node (node (node (lf 79187223900077411688054791) (lf 15772450916) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1417379) (lf 15101239497) (lf 3375413)) (node (lf 44532435656713) (lf 169328817643540) (lf 1585320401457250336) (lf 3408241)) (node (lf 1261021641035644936) (lf 140200551833759) (lf 7584194637) (lf 139648446742556)) (node (lf 6509830169) (lf 7315529805) (lf 2040041) (lf 139650057355316))) (node (node (lf 13745036271621) (lf 11611185293) (lf 14832853147) (lf 3227973)) (node (lf 1220629) (lf 104465886920854) (lf 13208364209916567142438) (lf 3391869)) (node (lf 102815008776339) (lf 55531042054213) (lf 140203907735783) (lf 12080930868)) (node (lf 1351717) (lf 14027448519) (lf 141304358969585) (lf 14228676692))) (node (node (lf 92919001325701) (lf 16040468655) (lf 123709890978005) (lf 3293521)) (node (lf 117108525670547) (lf 12819325083) (lf 62129454227529) (lf 125353990062096)) (node (lf 8117288054694580748428) (lf 47834058006599) (lf 132507192107185) (lf 16107044899)) (node (lf 125905692565637) (lf 62128917192777) (lf 3449251) (lf 116561655005256))))) (node (node (node (node (node (lf 1106053) (lf 15772221512) (lf 1106053) (lf 1106053)) (lf 56628540153895) (lf 101553901283135817486237712) (lf 3178761)) (node (lf 110512261177481) (lf 16040583343) (lf 123709890863261) (lf 3490133)) (node (lf 99516339626117) (lf 4094124085) (lf 66528037642313) (lf 86871619387416)) (node (lf 34636696870935) (lf 127007486189767) (lf 9445818464107210014928) (lf 17046986878))) (node (node (node (lf 10000343173) (lf 1925206) (lf 10000343173) (lf 10000343173)) (lf 10920940892388331929608) (lf 132506252353681) (lf 3227943)) (node (lf 918828892453707908) (lf 97318390276241) (lf 123710025195679) (lf 3457381)) (node (lf 100615582834835) (lf 4228309039) (lf 136905372803241) (lf 86871887822876)) (node (lf 2214846493) (lf 1679555) (lf 991287) (lf 13087703092))) (node (node (node (lf 11208351879) (lf 131956831289446) (lf 11208351879) (lf 11208351879)) (lf 1925295) (lf 16711852185) (lf 3522869)) (node (lf 114910844559501) (lf 846777897163456660) (lf 17248821457) (lf 3252619)) (node (lf 10268876937) (lf 175926021685296) (lf 132507057823949) (lf 109961766567966)) (node (lf 88521357598865) (lf 14027432133) (lf 208914457788476) (lf 123157516910646))) (node (node (lf 40134926016521) (lf 8707709976289488437388) (lf 6510321755) (lf 3457353)) (node (lf 46731190542357) (lf 136901614297257) (lf 127558852591782) (lf 3539325)) (node (lf 1286173) (lf 97926681079912863791333380) (lf 140203773255855) (lf 13423108168)) (node (lf 55528088969221) (lf 16040714383) (lf 141304291852512) (lf 15301640259)))) (node (node (node (node (lf 1204359) (lf 14227783764) (lf 1204359) (lf 1204359)) (lf 100616656707719) (lf 132506252353743) (lf 3178773)) (node (lf 7379454317793767399556) (lf 3288719401) (lf 1826911) (lf 3178845)) (node (lf 1237015) (lf 499757) (lf 132506789404901) (lf 100065759117336)) (node (lf 105014032031895) (lf 1035941177349128326) (lf 9445818464106941382832) (lf 109962437656616))) (node (node (node (lf 13221666949) (lf 125359358771296) (lf 13221666949) (lf 13221666949)) (lf 8560081976655523119240) (lf 51132995510293) (lf 3506473)) (node (lf 96217938927759) (lf 797232803100295312) (lf 140202699612319) (lf 3178861)) (node (lf 100615985488019) (lf 8523341871) (lf 9150666052578913616040) (lf 109961632350236)) (node (lf 6509830175) (lf 1925327) (lf 843863) (lf 123157382692916))) (node (node (node (lf 13356032135) (lf 16643981419) (lf 13356032135) (lf 13356032135)) (lf 3288702989) (lf 16711753881) (lf 3408193)) (node (lf 7674638256168252850316) (lf 105015777091735) (lf 59930162274341) (lf 3449251)) (node (lf 6789122479188201341064) (lf 175925887369248) (lf 1080994218402152620) (lf 125354929586206)) (node (lf 123705863938201) (lf 15906480269) (lf 141304358887615) (lf 15772074038))) (node (node (lf 92918464454791) (lf 4228243495) (lf 6510321749) (lf 3195211)) (node (lf 46732801187861) (lf 136901614182553) (lf 62129454243941) (lf 86871082516496)) (node (lf 103914386186381) (lf 125908377247941) (lf 62129722695729) (lf 15033720928)) (node (lf 88255274414894044026257412) (lf 62127843434569) (lf 3187075) (lf 1597547)))) (node (node (node (node (lf 1597587) (lf 15772319828) (lf 1597587) (lf 1597587)) (lf 127005875298439) (lf 132505178579145) (lf 3473689)) (node (lf 95117487743109) (lf 3288702993) (lf 69825498701911) (lf 3408225)) (node (lf 17044108140551) (lf 103916399665309) (lf 136905372803303) (lf 10201251864)) (node (lf 122606218043535) (lf 12101532530700077023240) (lf 2039989) (lf 125355600674856))) (node (node (node (lf 2617319431) (lf 136354475212896) (lf 2617319431) (lf 2617319431)) (lf 483373) (lf 1531274456545656852) (lf 3260715)) (node (lf 113811198828687) (lf 33538661720085) (lf 53332690051153) (lf 3162479)) (node (lf 1253401) (lf 140200551866527) (lf 1958123) (lf 125354795368476)) (node (lf 6509830173) (lf 1679437) (lf 25233924200) (lf 15772057652))) (node (node (node (lf 22541666164743) (lf 136355548954736) (lf 22541666164743) (lf 22541666164743)) (lf 11879686285) (lf 136354475868312) (lf 3522881)) (node (lf 10134659219) (lf 104465954168982) (lf 13134568226422339960868) (lf 3187075)) (node (lf 102814874558611) (lf 1630403) (lf 1957999) (lf 139648580960286)) (node (lf 319523) (lf 7449747535) (lf 140754602934462) (lf 13422362691))) (node (node (lf 84122371432581) (lf 11879702695) (lf 6241820749) (lf 3178833)) (node (lf 86321931657363) (lf 4228341787) (lf 62129454243881) (lf 109960827043856)) (node (lf 121506572181645) (lf 7822338331541218279556) (lf 13577312605488510795824) (lf 15436374118)) (node (lf 99517145063557) (lf 62127843418185) (lf 3326211) (lf 16644595832)))) (node (node (node (node (lf 4630585349) (lf 15033172054) (lf 4630585349) (lf 4630585349)) (lf 57727649128485) (lf 132505178579089) (lf 3522845)) (node (lf 112711552868493) (lf 7583703057) (lf 52232909938719) (lf 3514795)) (node (lf 47832447000599) (lf 103915929829532) (lf 128108608430249) (lf 15771828248)) (node (lf 8191210140627843104910) (lf 13490512009) (lf 136354744402100) (lf 136350717116456))) (node (node (node (lf 9597689991) (lf 131956697071716) (lf 9597689991) (lf 9597689991)) (lf 1532077) (lf 16711950549) (lf 3391797)) (node (lf 44533509398537) (lf 169328347742228) (lf 1585320401323032608) (lf 3441009)) (node (lf 1261025489527685128) (lf 140200551768223) (lf 7584194605) (lf 10940039198)) (node (lf 6509830161) (lf 5436448781) (lf 7315628093) (lf 13087719478))) (node (node (lf 22541666164741) (lf 15906218149) (lf 14967070875) (lf 3342661)) (node (lf 29138736029715) (lf 101717107974313) (lf 128108608413863) (lf 3416479)) (node (lf 120407194820755) (lf 46734143692805) (lf 132507192058063) (lf 12215148598)) (node (lf 29140078370853) (lf 14027448463) (lf 141304358969569) (lf 704579))) (node (node (lf 110511187370117) (lf 12819226791) (lf 123709890977949) (lf 3342673)) (node (lf 86321931657349) (lf 104466222637210) (lf 62129454227497) (lf 126453501706256)) (node (lf 8117414157133615939732) (lf 43435608825863) (lf 132507192074417) (lf 16107462768)) (node (lf 8412490009117514285188) (lf 53331750363153) (lf 3514795) (lf 13422477384))))) (node (node (node (node (node (lf 1204357) (lf 131954818023496) (lf 1204357) (lf 1204357)) (lf 56627600613383) (lf 123709085573321) (lf 3326221)) (node (lf 110512261243017) (lf 16040452239) (lf 121510330736797) (lf 3539285)) (node (lf 117108525670533) (lf 4094074925) (lf 66528037642281) (lf 10939990040)) (node (lf 52231030431767) (lf 113812943986823) (lf 9445818464107210014896) (lf 98967321215016))) (node (node (node (lf 11074084997) (lf 16107044950) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331913224) (lf 8855446076609906966728) (lf 3408169)) (node (lf 1171471) (lf 132503030833321) (lf 140202833862863) (lf 3506533)) (node (lf 87421443301511) (lf 4228309023) (lf 132506789159081) (lf 92369446043676)) (node (lf 2214846489) (lf 1794253) (lf 1040487) (lf 109963242962996))) (node (node (node (lf 13355835527) (lf 136354877866086) (lf 13355835527) (lf 13355835527)) (lf 1053944579064430754) (lf 16711950537) (lf 3277119)) (node (lf 6493974569610265067656) (lf 1499191) (lf 9445746397716005126304) (lf 3375481)) (node (lf 12416393365) (lf 175926021685280) (lf 132507057823917) (lf 116558836432926)) (node (lf 123705863954585) (lf 14832771277) (lf 208914457788476) (lf 125356540198966))) (node (node (lf 40134926082057) (lf 1433647) (lf 6241869909) (lf 3490121)) (node (lf 29138736029701) (lf 136901614297241) (lf 1071984270166769830) (lf 3383707)) (node (lf 85837127663781805736280084) (lf 125907840344261) (lf 8855513644349823500462) (lf 14228414548)) (node (lf 55528894341157) (lf 8781650092566125265038) (lf 141304291786976) (lf 15302418532)))) (node (node (node (node (lf 1335431) (lf 123159530176596) (lf 1335431) (lf 1335431)) (lf 127005875314855) (lf 123709085573265) (lf 3375385)) (node (lf 1155085) (lf 3288719377) (lf 53332690034775) (lf 3211615)) (node (lf 17044108140563) (lf 499741) (lf 136904835916005) (lf 10201096216)) (node (lf 122606218076311) (lf 1646665) (lf 9445818463007429755056) (lf 116559507521576))) (node (node (node (lf 7231862348606289805445) (lf 126458870415456) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560118005452542083208) (lf 186923151433796) (lf 3522857)) (node (lf 113810124972175) (lf 1080961229026328744) (lf 140202699514015) (lf 3244397)) (node (lf 100615985488007) (lf 96114251522628260181950494) (lf 893035) (lf 116558702215196)) (node (lf 2214830105) (lf 1794243) (lf 843831) (lf 125356405981236))) (node (node (node (lf 7305658333200028598407) (lf 16644923512) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315267629) (lf 136354475966664) (lf 3440961)) (node (lf 7674638256168252850312) (lf 101717107859607) (lf 1603340847951945796) (lf 3473785)) (node (lf 87421711769747) (lf 565315) (lf 8855504637150434525356) (lf 126454441230366)) (node (lf 123705863938193) (lf 8707854109071898083468) (lf 140203773386943) (lf 131953610063926))) (node (node (lf 110510650499207) (lf 7449468967) (lf 53332555767837) (lf 3244363)) (node (lf 46732801122309) (lf 1116994424628641944) (lf 57731273498697) (lf 10939924496)) (node (lf 121506572230797) (lf 117111747289221) (lf 62129454063665) (lf 15301640227)) (node (lf 99517413531813) (lf 62128917192783) (lf 3227907) (lf 16107044931)))) (node (node (node (node (lf 873787397950718084) (lf 131955623329876) (lf 873787397950718084) (lf 873787397950718084)) (lf 6715398561535624495238) (lf 114912724066449) (lf 3490073)) (node (lf 112709673787525) (lf 7583703085) (lf 53332690001951) (lf 3440993)) (node (lf 47830836387863) (lf 103915996946589) (lf 132506789404873) (lf 123155503644696)) (node (lf 7010483411371519295630) (lf 12101532530700077006856) (lf 1876181) (lf 126455112319016))) (node (node (node (lf 4764803079) (lf 139653010145376) (lf 4764803079) (lf 4764803079)) (lf 10994736881380318609442) (lf 52232641372183) (lf 3309867)) (node (lf 927837191354310790) (lf 1387141674136010772) (lf 1585320401457348688) (lf 3285391)) (node (lf 10330320810210796666888) (lf 105015642808479) (lf 1941613) (lf 126454307012636)) (node (lf 2214797329) (lf 5436448837) (lf 2105593) (lf 131953475846196))) (node (node (node (lf 40133852209159) (lf 139654083887216) (lf 40133852209159) (lf 40133852209159)) (lf 15906250925) (lf 6376104027) (lf 3547567)) (node (lf 10403111059) (lf 101167352037526) (lf 1062977070777794724) (lf 3219847)) (node (lf 120407060603027) (lf 1613893) (lf 110621361578709332567638062) (lf 11275624488)) (node (lf 1351843) (lf 7449731143) (lf 1153061708313116862) (lf 13423370312))) (node (node (lf 92918464454789) (lf 12819243183) (lf 6241820701) (lf 3211601)) (node (lf 99516071190675) (lf 12819341499) (lf 66527500754985) (lf 9664380944)) (node (lf 121508719730829) (lf 8412670170696942895236) (lf 13577312605488242360368) (lf 1335403)) (node (lf 125905424130181) (lf 62128917192781) (lf 3350935) (lf 17046683715)))) (node (node (node (node (lf 2483200005) (lf 15301640278) (lf 2483200005) (lf 2483200005)) (lf 10920688686960707141640) (lf 132506252353737) (lf 3227941)) (node (lf 95118293049477) (lf 97318524493969) (lf 52232641437727) (lf 3539297)) (node (lf 47830836371475) (lf 1564735) (lf 132506789388457) (lf 131951596797976)) (node (lf 8191210140627843072142) (lf 8560226109437932765320) (lf 1040505) (lf 139649252048936))) (node (node (node (lf 10134560903) (lf 136354743648356) (lf 10134560903) (lf 10134560903)) (lf 1925293) (lf 15101239449) (lf 3424565)) (node (lf 82209907429036952849072136) (lf 1387141674136010772) (lf 15101321437) (lf 3457393)) (node (lf 1261025489527668744) (lf 1144019321196232862) (lf 7315693645) (lf 92369580261406)) (node (lf 88521357631641) (lf 6241755205) (lf 25502253148) (lf 109963377180726))) (node (node (lf 40133852209157) (lf 12684992653) (lf 122060556427418) (lf 3162439)) (node (lf 46730922074131) (lf 101717107974297) (lf 131407143297191) (lf 3441021)) (node (lf 120409073901723) (lf 55531042086981) (lf 140203907735759) (lf 1335363)) (node (lf 55528357437477) (lf 14966972615) (lf 141304358904033) (lf 1597526))) (node (node (lf 110512261111941) (lf 11745419407) (lf 121510733455517) (lf 3391829)) (node (lf 99516339658901) (lf 1548349) (lf 66527500738633) (lf 136349106503696)) (node (lf 8117414157133615939724) (lf 56630687899719) (lf 141303419363537) (lf 16643981347)) (node (lf 8412526037914533249156) (lf 62127843385361) (lf 3547567) (lf 123158724870216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a5e30986cd0d2d 0x3ac23681390972 0x7e418b82c490b7 0x7d4162485d820a) (w 0x96c0bc485f820a 0x1b7c2df425984b2 0x135435188618bf6 0x218e29c835b09f6)) (q (w 0x10e2350c6dd0d41 0x4f430786030d12 0x219e24b843890cb 0x1a22434c0eb0575) (w 0x1b7436d486b8dce 0x16fc437c69510db 0xbe40b148718972 0xeca439c17b0302))) (q (q (w 0x5e243ac4a9094a 0x219a43bc14f01f2 0x112c3ff4867822e 0x11244044879889a) (w 0x1c5a43cc879106a 0x21e43908711088e 0x21f636e864c90f7 0x91a43fc6e70d25)) (q (w 0x1b3431f4881867a 0x221622487fc9107 0xcec16c4887903a 0xb52445c20f1113) (w 0x1b7433f488d8676 0x1a22448c695111f 0x83c272487f90fe 0x1a6e34e869a9127)))) (q (q (q (w 0x225e25d88958ca6 0xd0c44cc87d0c79 0x1b3434042b7856e 0x227636e86949137) (w 0x66244fc33b0e19 0x17f430d48a1837e 0x18dc34886708c37 0xb12451c2370742)) (q (w 0x17dc31c48a583de 0x1a5425e4639846e 0x22a62d48858914f 0x18f2455c251048d) (w 0x1fd400b48ad8dba 0x1a7432147f58f02 0x10cc15e8685115f 0x22ce22688289163))) (q (q (w 0x1b0434148b58ffa 0x224425e48b78d4a 0x22ee19982469173 0x1a1245ec8990699) (w 0x76411748bf8d3a 0x1b3436548c183ae 0x1b9c35546cb8c9e 0x2304293877c8d57)) (q (w 0x18de31b82369187 0x117a462c20f05ad 0x1d0c00b415782ae 0x11cc0b447438e7a) (w 0x76416b875c918f 0x4ac09280169193 0x1b7a465c7f90fa6 0x233615d88839106))))) (q (q (q (q (w 0x220c2e148cf8b86 0xb02469c2c111a3 0x23560f1829b117a 0x20aa44cc8990575) (w 0x234415c48d78b56 0x21f436d48d18616 0x18f436e862690fb 0xa6c27e82b90442)) (q (w 0x220c15c48d983c6 0x236e2d487229107 0x1c1246ec5b10e19 0x1b3433148df835a) (w 0x17ec331839491c3 0x239603286e891c7 0x1c52314c6cd0c51 0x1b6c2e148e78b52))) (q (q (w 0x21bc2e148e98bf2 0xae2476c4bd11d7 0x1b6c2e048ef8616 0x1b1433748f18bf2) (w 0x1b7c18585c291e7 0xd6c21786810bf6 0x2246448842e91eb 0x10ba2fac5f70be9)) (q (w 0x236a2fbc5f90cfe 0x223438248f78bb6 0x16c408681ad0e1a 0x1c1247cc4390972) (w 0x23e424b85b1113e 0x180c2fc86890d2a 0x17642e186d90db6 0x16e425985e70616)))) (q (q (q (w 0x1654385846d11ee 0x164c389871509be 0x78c110489f86f2 0x23ee473872291ef) (w 0x78c43148fd8bb6 0x1a2434a88f891ff 0x1b6436d86030bf2 0x179c385830b0b86)) (q (w 0xde438a85950b72 0x23f444f848d0966 0x179e2c9871308da 0x1b6623780ed0861) (w 0x12f244ec89d0c79 0x1a04217489f90de 0x23e62e186df0bf6 0x134e0f1850309a5))) (q (q (w 0x83c38685b10e29 0x12e444a834691fb 0xcec382830b035a 0xc7c13e88fd042e) (w 0x17442e9870b091a 0x1340ec846d0b2a 0x179c2c9871309be 0x16c43d545e791f6)) (q (w 0x21a247ec5950f42 0x17f432189018616 0x11b421889038d0a 0x23f647e890581d6) (w 0x190c483c30b0575 0x10c42fec6850bfa 0x227415d490981d6 0x23f647e85e6913b)))))) (q (q (q (q (q (w 0xeca485c3fb0979 0x16342c383db0a92 0x16c43d0490d86aa 0x24462a48584921f) (w 0x1612489c8eb0971 0x216a48ac58d04ae 0x1edc41381a9022e 0x21fc25c485b8ea2)) (q (w 0x235248bc1a910ce 0x1d34075830b0376 0x235239fc73f0e82 0x1eac40f80eb0616) (w 0x1cfc0d489170f22 0xec4123891510b6 0xcec22884b10736 0x174c24683df0666))) (q (q (w 0x84c2ca85910ba2 0x10ac23688fd041e 0x13740ec84b306f2 0x203239fc5e709be) (w 0x16c43e0485b8b26 0x216c2c985d30676 0xa6c1a548d589be 0x16c43e0820f0f1e)) (q (w 0x219c34486030c96 0x174c3a3831f0352 0xde442d88d50b26 0x24542a9464b89be) (w 0xe6c40b885b8b0a 0xe9c1d885930b22 0x17441ef84b10716 0xeca1d8c04d06aa)))) (q (q (q (w 0x205440b82471222 0x12b41c585930736 0xec419a85d107be 0x764259835504fa) (w 0x137c26e85d3009a 0xec62f3873f0c96 0xd34325c87d0b81 0x14f42e0473f8616)) (q (w 0x199a47ec30b11ab 0x244631686678d3a 0x24662d485b10fa5 0x246e10785ab0f81) (w 0x161a30cc5ff0c31 0xd342e0828b0a6e 0x17e42fd864d0dbe 0xae440b863d0c7e))) (q (q (w 0x6ec18581e311b2 0x206c408891b0f1e 0x16542c985910f52 0x179c26f84dd0406) (w 0xd6c21745fb8762 0x247607287289237 0x10d448fc89b0dbd 0x22fc21849218b7e)) (q (w 0xa491c5c30dc6 0x233a2f7c5f10bde 0x24142f345f18616 0x164440f45fb8bf6) (w 0xe4a493c1e3124b 0x5440cd49298a06 0x1eec2d487aa9257 0x16c4415492d8b2a))))) (q (q (q (q (w 0x24c6030813c925f 0xec61d885fb1259 0x1eba2fdc0671251 0x10ba494c7a706b6) (w 0xd6c3df492d88da 0xf042df49338f8e 0x18be2ff862e8783 0x24d61fd85090729)) (q (w 0x17fc322493780ce 0x24e648487868bff 0x19fe2fc867f0861 0x18cc11b493b8d2a) (w 0x1a0643086808c67 0x91a337c66f0741 0x171a18ac317062a 0x1b0435f486190fa))) (q (q (w 0x15e449ec6990d7f 0x1b6c2df493f897a 0x54c22f46db8bf2 0xd6c2194941895a) (w 0x18f436e86109287 0x25162d587c68dbb 0x1854332c6c10cc9 0x2476075891c928f)) (q (w 0x31a4a4c947027d 0x24c0c0494b8326 0x19c4a48934929b 0x253e17082d49293) (w 0xa4a8c88f0c21 0x66a2f5c5ed0bd6 0x19fc30845ed829e 0x18ae360862a8cff)))) (q (q (q (w 0x43421c49538c2a 0x1d04301888d0d12 0x180e25c89170d26 0x125c2ec833b0e81) (w 0x16a43dd8603091a 0x137c1bc89050376 0x16e62dc859508da 0x16e4301c9090f55)) (q (w 0x180a2dcc59508da 0x243a301c59508da 0x16542dc8603120a 0x180e474864c8b73) (w 0x254409c4689869a 0x12b42ec49178862 0xec42dc85e692ab 0x255e0a983b28b73))) (q (q (w 0x193c309c6cd0c25 0xd2c4adc13912b3 0x257e2d487ba92bb 0x1cc24b0c5a910ad) (w 0x16a43aa49638b52 0x259e2d4881a92cb 0xaea4b4c0510279 0x4f22fcc5f90c7a)) (q (w 0x19c1a6863d92b2 0x205c2ed896692d7 0x25be1fd88ec92db 0x16e429c85911021) (w 0x25ce18585c092e3 0x1e3c0dd829b0e7d 0x1ea42d887c1041e 0x25c42f385b90b2a))))))) (q (q (q (q (q (q (w 0x25c619d85d88bcf 0x25b24bac0e7027d 0xec62dc83b10bce 0x179e0f185030445) (w 0x164c2dc83b11019 0x16e60a7817c8763 0xaea4b6c0990199 0x25de30b88af915e)) (q (w 0x21fc25d49798272 0x251c09e497b8872 0x25f615480cc928f 0x179a4bfc5a90f21) (w 0x17ee03385fb1222 0x3ec488c14f01b1 0x260e19a85d89303 0x12f24c2c6430575))) (q (q (w 0x16a440f4987912a 0x53c0aa833e9313 0x262e0a9817c867f 0x1b6623788b90db1) (w 0x22e618980ed119d 0xc2c4c6c1ad1225 0x264629c85be931f 0x263a46bc8d70f85)) (q (w 0x22bc342499388da 0x11b424b898e8d0b 0x263e13f80c6915f 0x1b624cac2f90631) (w 0xa741a4499787f6 0x266e14c834c9333 0x23624cec1291119 0x218c40f48d98616)))) (q (q (q (w 0x235a4cfc8b5104e 0x8f418e48d79232 0x174446b431b8636 0xd54226838b07be) (w 0x16dc1d884df009a 0x267c4938790863b 0x11b42d985a90f56 0x215c47f879e91af)) (q (w 0x235c3dd880b1082 0x203246bc44d08da 0x216c46b88ff92ce 0xe8c1ef83db0ba2) (w 0x1654226838b075a 0xd5410785930b22 0xec426f84dd009a 0x20da18ec31d0b6e))) (q (q (w 0xf7c1c543b18896 0xec41aa844d0ba2 0x16c440e43b1809a 0x249e2d887c691af) (w 0x684263499f903e 0x240c21949a188c2 0xc2c46685c09207 0x268e29c88cd81d6)) (q (w 0x245415b829b1065 0x91c0f1830b034e 0xcec19987930e96 0x9f418f81d9041e) (w 0x16c43e242b79062 0x20b407582b7134b 0x21ec40e87ad101e 0xe2c1c7839b088e))))) (q (q (q (q (w 0x16542e985d107be 0xd542d985910b26 0xc7426f84dd009a 0xd6c0758902856f) (w 0x13762ca87ba8737 0x240e15b892f0fa5 0x206c405835b0bf5 0x16442c984471082)) (q (w 0x83c3cf85950f76 0xadc39188371206 0x137c1bc82030762 0xf8c4ab42b7863a) (w 0xd5443a819f0336 0x1b3436f85c08763 0x206c29c88690c7e 0x215c2c885931082))) (q (q (w 0xc7441b830b0bc2 0x112c39144df856e 0x137418e883709be 0x137e317822089bb) (w 0x1eb22fdc95b0699 0x16442ca882d11b2 0x13742ee85db1066 0x18fe101831d056e)) (q (w 0x21d618781af0699 0x10ba45cc4771171 0x1a0629c835b0d02 0x11dc29c835b1241) (w 0x14e42e048d981ca 0x1b3435184ce9207 0x24be2e089218dbe 0x1e4c10788d70f89)))) (q (q (q (w 0xadc26e85dd0c7e 0x4a416a42b7863a 0x191415e44dd85ce 0x248a31fc6e50cae) (w 0x9fc05b464588ee 0x248e033822491af 0x3c09849578a12 0x11dc218495b8026)) (q (w 0x6724d4c0e5134f 0x2b406749ab816a 0x143e28784e4935b 0x26be00380050261) (w 0x1e824d8c0990301 0x1bd24d9c59505a6 0x175237ac06700c2 0x19fc09b49b58956))) (q (q (w 0x12c02682d6826f 0x26de0ed82c48cff 0xafa4dcc6cd0d79 0x171215fc0ed0626) (w 0x1b3435145c5923e 0x1b3645b84ce8d47 0x76413a812b0431 0x13a245bc2d305aa)) (q (w 0x15542e8491f86f2 0xafe32082be9377 0x198a4dec6c10d49 0x1a9426946639372) (w 0x78c1ad82bf0d82 0x134e10982d2857f 0xb12352c15105f9 0x26da4dcc025004e)))))) (q (q (q (q (q (w 0x9dc45549bf81b6 0x270602184e49157 0xa4e1c3ff072d 0x10416b45f58bea) (w 0x271e10a82d6938b 0x33a4e4c0ad033d 0xce445d49cb8152 0x273623b85c69177)) (q (w 0xb5a4e7c28105a5 0x26da4e8c2d504fa 0x14e432549b785fe 0x195632b865493a7) (w 0xffc2bc43498692 0x275e45d82d493ab 0xe4a4ecc42501a1 0x2bc1f349db86fe))) (q (q (w 0x277e07689a693bb 0xd2a4f0c5a31151 0xc7c2ea49e38d96 0xe84479865a93cb) (w 0x141c403465b86ca 0x22042ea48f38a16 0x7f2440c55b1306 0x235a0fec02b04b6)) (q (w 0x75c0fe425b808a 0xe361aa838c83fb 0xe2a2b3c5350acd 0xd4c1b9438b86aa) (w 0xdd61a9837486e7 0x85a1bbc35306ed 0x76410c421783b2 0x15a629a85688433)))) (q (q (q (w 0x15422a7c5330a9d 0x14cc2a645518a66 0x154e29985528a9b 0x8020ffc1d703fd) (w 0xb7c4ce420183ae 0x22ae0eb88aa91af 0x8222a1c52f0a85 0xd3c1b2420983aa)) (q (w 0xe0e1a8838286cb 0xd8a2abc5310aad 0x14c42ac4363869e 0x7ae0e981ea8ab3) (w 0x232a0f6c1d303d9 0x8fc48648cb8f0a 0xec60e183b0921b 0xea001c5f30005))) (q (q (w 0x18c411b403b8c02 0x8de31a82368be7 0xe82300c66b0741 0x19c41d046318cda) (w 0xe8633983a08c6b 0x182201dc6e70075 0x1a7430b46098d82 0x187632b861c8c2f)) (q (w 0x197a305c6570c15 0x1b5435a46578daa 0x17ce36a85f28cbf 0x18c2300c6d50c01) (w 0x1b1430f46318dae 0x189636286248c3f 0x19ea11bc6b7046d 0x1a44001466b8d22))))) (q (q (q (q (w 0x18d634886348007 0x181a311c6490c45 0xea400b46078c92 0xd4e1a980168753) (w 0x5a324c7ed002d 0xe9400b435586aa 0xebe1d78016874b 0x5a336c78b002d)) (q (w 0x1f5c00b46718fce 0x19ee3ed80168ce7 0x5a348c7f9002d 0x1f7c00b469d8fe2) (w 0x1ade3de80168d6b 0x5a360c7eb002d 0x1e9400b46c58fc6 0x5e37980168dab))) (q (q (w 0xeca00ac0150765 0x2c1d946d78ec2 0x4600883b28017 0x19221d9c7790dad) (w 0x1d5c33646498eee 0x19c63b886708cdb 0x19ea339c7650ce5 0x1e14348467b8ece)) (q (w 0x1a763be869c8d23 0x1ada35ac76b0d69 0x1dd436046b78eba 0x1b163b686c48d83) (w 0x5a36ac75b0da9 0x78c15e40178dde 0x1b9e0f182b88daf 0x543fa46ef915a)))) (q (q (q (w 0x1bce427800b0022 0x1fd23aec6a109a1 0x17023b0c12b024a 0x1de60f185391106) (w 0x1e2e2a284190b09 0x1e9611782510401 0x27523dec6cb068d 0x202a3ebc29d0a72)) (q (w 0x1ca23edc84106b6 0x22aa3efc30b061e 0x8c411782d30666 0x240a3f1c20f0a32) (w 0x83c27147e790da 0x147c3f6c55b0fd7 0x1fe645e82b88fe3 0xd8a45ec1bb1215))) (q (q (w 0x274c1a649838cb2 0x7f40c049d38536 0x39421849d5858a 0x4442f749e788de) (w 0xfbc1fb83a093d3 0x27b624884b893d7 0xb2609e82c90449 0x15ca4f7c29b0699)) (q (w 0x882298c52f0a62 0xb224f8c1d503a6 0x1b3a164c62f0c32 0x1dfc4f885b50c56) (w 0x141c27e883e93e3 0x118e23189ec93e7 0x27d606f810f0271 0xb6a49dc93b0971)))))))) (q (q (q (q (q (q (q (w 0x2a40cf49f784ea 0x13440f2836293f3 0x167c39d4363899e 0x27f62cf882a93f7) (w 0x211a331c663072d 0x13342bc49ff8b4e 0x19c1fd8397044e 0x1b4c32a834c9403)) (q (w 0x24c0684a038b6a 0x19c1ad8396940b 0x24c03c80d0940f 0x272e03789ca9413) (w 0x4f2505c3f70979 0x1dba506c055022a 0x15c2507c1d309a2 0x4644f44a1187b2))) (q (q (w 0x284e033813c93d3 0xd3c3f28539099d 0x285e23684bc942b 0x264250cc5390eb9) (w 0x28762368a1b90da 0x1194300865906c5 0x15e41f783f70b7e 0x21b435085391402)) (q (w 0x18bc36886670d92 0x1b3c35f85310da6 0x207c14d8a1d0b6a 0x16d436486a1142a) (w 0x272c3fa436393e6 0x175c42c45319412 0x17a41a5831f0b96 0x15cc25c8555091a)))) (q (q (q (w 0x1b8c32a86bf0d36 0x6ec4c886e50dc2 0x27cc29c856b0966 0x272e14d8363107e) (w 0x272c236859b1031 0xd3c217436386c6 0x280619d85d49397 0x19d2504c02109a9)) (q (w 0x174250ec4050c02 0x76c2684a1f8ab6 0x288e29785be9443 0x88e0ea81d30445) (w 0x1504125c24b0b8d 0xd7e1af85f6944b 0x18dc1ad866b0809 0x288c2e18303085e))) (q (q (w 0xc0c2e14a2787a6 0x289e51384bc9453 0x1dcc2ad85170b11 0x197c1c1855709b6) (w 0x10143b186750cae 0x283c111853700ce 0x75400087830ef6 0x18bc145828d144e)) (q (w 0x1aac350888f0da6 0xfa44368a250d8e 0x1b4434d84bd07a6 0xa642da86c906be) (w 0x75629f85be8003 0x88e02e80e9027d 0x1b4a01dc03b0c1d 0x156c2c6435f8c32))))) (q (q (q (q (w 0x7960f28a088707 0x4fa1afc35f0b69 0xc8c1a344db80ce 0x4433845578606) (w 0x92a2c4c00b002a 0x156c2f4424b849e 0x4e232bc5d50bb2 0x18ac112465f8c2e)) (q (w 0x199c36846758c2a 0x139e2ad84e68d57 0x19e2363c6cb0b69 0x10c420280df0bde) (w 0x19e64e5805500c2 0x16fa365c3b70bed 0x19e4113842f099a 0x12e436583d30446))) (q (q (w 0x223c436869b097a 0x1b2436886190c5e 0x13362da89f10da6 0xd6c2da85f70d91) (w 0x1b2e195834a8cf3 0x24420286070cf9 0x157c2e84091877a 0xd8c33c84cc8c0f)) (q (w 0x2bc20880cc899b 0x1d8e1dd85be8cf3 0x4f24f8c55b09c1 0x16844104a098d2e) (w 0x28962ad84e2941f 0xa4c31b4a278a2e 0x84c2714a2b851a 0x133400084b8945b)))) (q (q (q (w 0x1a6c1b185c908da 0x207c28085b50da2 0x64fe859b101a 0x1ad21b1c5a50f85) (w 0x209400a800b0022 0x60dd8000899b 0x155a298c1c10a61 0xcba517ca2910fa)) (q (w 0x4414432f8c8e 0x191e45d85d48003 0x28c6309864f068d 0x88a4acc959027d) (w 0x19941cb4a338c32 0x10543794a358c2a 0x223c4f34a378812 0x122c0e080c893cf))) (q (q (w 0x122e1d580af0822 0x251cc5db143d 0x88c2f740018b2a 0x244a506ca0d13ea) (w 0x192c1a34a3b88e6 0x28f644a84b88c97 0x254e11289530279 0x176251fc20305ad)) (q (w 0x11b425c4a4187c2 0x24ee236893a9487 0x12e2522c3f90979 0x11b42fb4a4788e6) (w 0x292e15180cc9493 0xd3236dc46d0db5 0xc3429e886190c2 0x25464a889a6949b)))))) (q (q (q (q (q (w 0x85a527c87d0699 0xa0627284e10502 0x1cda4f3c9e70c99 0x25144204a518b4e) (w 0x17441428566928b 0x157c42d4a538baa 0x295e04d818094ab 0x296615180ad0199)) (q (w 0x208252dc5af1041 0x11b44314a5d8b4e 0xa3e14786ca90c7 0x33252fc86d03a9) (w 0xd32011c0cf0046 0x126425d4295852a 0x61e0c384b894c3 0x298e2ad851709c1))) (q (q (w 0x10d23f6c5190fd9 0x138a532c36101d2 0xade2e484e1056e 0x299e02583df0715) (w 0x1b42534c0d702c5 0x5d40524a6b8d36 0x33c12a80290796 0xd6c47c40a58192)) (q (w 0xffc33187d682eb 0x198e1ad839284ab 0x240a47cc0411381 0x24842e349c18616) (w 0x12ea536c30b0a72 0x223c4ef4a6f94d6 0x11b425c869514e3 0x29d6200857894e7)))) (q (q (q (w 0x29de14e8401127d 0x19662f5865906c9 0x34244fc89f0b8d 0x14143cd4a798132) (w 0x1b660da86d894f7 0xc76270831d09c5 0x29f60d684970975 0x29fe07e80750299)) (q (w 0x8624e7c285139d 0x164c3c74a818092 0x155414585729507 0x11462c98450950b) (w 0x163a543c1db0eb9 0x1b342194a89883e 0x6240c7817a9517 0x242c43785c68313))) (q (q (w 0xd320c7c4710a76 0x190a125c30d0496 0xc2c3bc465f8cbe 0x2a360d884bc90df) (w 0x1f724e5c46d1395 0x10942634a8f8b46 0x15841c284e09523 0x2a5605088729527)) (q (w 0x157c54bc4a70bad 0xd4428583929533 0x1aac2da4351869e 0xd46033850b06a2) (w 0xaea355c4ab0bad 0x16a43ee4a9b8bfe 0x137e26f86a8953b 0x12e2354c6e50b85))))) (q (q (q (q (w 0xa641a54a9f835a 0xbee17d85d49543 0x1712480c5ff1201 0xc2c4e5846d0a72) (w 0x16443d187d90fca 0x2852551c5950b26 0x1fbc34184fb137a 0xadc3f2855b1396)) (q (w 0x36c15d47e58b22 0x2a9604d8872942b 0x4e22a8c2630aa1 0x1a142194aa7835e) (w 0x235618688d48d0b 0x2aa614e83ff0aed 0x15da555c8e10c9d 0x26c0684aad8536))) (q (q (w 0x10242c64aaf883a 0x1636108822e8813 0x1fca558c31f05b5 0x83c1174ab38b46) (w 0x2aca55bc1f7156b 0x1f943fb4aa39546 0x1f6422687d5153a 0x16b43f485150b26)) (q (w 0x2a8c3f785a30fe6 0x1f9636485b48fb3 0x1f823ecc7d90fb9 0x1fca3ecc7d90896) (w 0x8223ecc7d9151e 0xcec16d47e18c4a 0x1f641a8870e8fd3 0x1fbe185834686a3)))) (q (q (q (w 0x207c3fbc5ad1071 0xe8c2068a54951f 0xcd43524a558bbe 0xa8c1238315153b) (w 0x26c0bd4aa38552 0x9ec2b44ab3890a 0x15a620589dc84f7 0x27760de81ad0dd9)) (q (w 0x16d246fc1bb11bd 0x22ec2e94ab98a0a 0x2af617b82469577 0x2afe0a68083089d) (w 0x159a560c5131125 0xc622b3c28707ca 0x23ba121c2390486 0xc3c48941d383a6))) (q (q (w 0x83c169431988e6 0x28c6518813891df 0x32a4a8c9510271 0x1dfa065c0cf02e2) (w 0x5c63b485950b46 0x74621281d1019d 0x174a561c061027d 0x11b42184ac58ab6)) (q (w 0x138c1f0838a958f 0x5c40e987589593 0x10262af840883a7 0x74a565c55b056d) (w 0x98c2a741d38bfe 0x11ac505454f879a 0x2b2e28a8aca959b 0xc2c48181d30dc9))))))) (q (q (q (q (q (q (w 0x5c43ac85910ede 0x168c3bf8acb0ef6 0x16b43b985a90f06 0x158c51641718ed2) (w 0x1c3e3ec870e83a7 0x2aca2a8c3cd0aa1 0x13ec3eb4759839e 0x1dbe23a8a5e8ed3)) (q (w 0x2952147c1ab051d 0x140c50343ad875a 0x122e1d1848a8ee7 0x9523bdc2971499) (w 0x14046425589f6 0xee40ea408b8116 0x75623a8762811b 0x1dfe3ce80850dfd))) (q (q (w 0x1e0e3ce80730fe9 0x1bd637a88e50e21 0x17422a7c54f0301 0x19623ebc561094e) (w 0x177c548465982e2 0x131c20f84528fb3 0xfec29c889e91cb 0x28b62d68846940f)) (q (w 0x20ec2c44a4d8b46 0x1c4106822e8b13 0x18c434784a094ab 0x1a3e233842e8943) (w 0x223c23a83c1085d 0x18340784a5f90da 0x20aa078c1710bd6 0x1d5224dc49b092e)))) (q (q (q (w 0x126e24d8749092a 0x17621b1c5a306c5 0x16c44144a918ac6 0x10e2559c3630fa2) (w 0x1214263487f90fe 0x9bc2bb4acf8832 0xc342e14ad184d2 0xa560db829495a7)) (q (w 0x2af24d5c33d1355 0x5ec0be828304be 0x2a12fc19b1142 0x4f2141c41b081e) (w 0x12e2450c117034e 0x17aa1dcc4bb0772 0x5c42fa45eb82e2 0x17be0b885ee8beb))) (q (q (w 0x18da001c1710005 0x5c431c463782e2 0x18ce0b886328c73 0x8da2f9c1710be5) (w 0x5c4451423782e2 0x28ae0b88a2a9147 0x27a2506c1711419 0x1164258417182e2)) (q (w 0x27a61f588a28963 0x111641484450e29 0x2af628d85211071 0x2b5607a80fd0fe9) (w 0x203256bc597103d 0x20fa222c5b3088a 0x164441c4ad98b2e 0x83c28984e295b7))))) (q (q (q (q (w 0x207c0f1879095bb 0x1a42f5860495bf 0x7ac001862080d3 0x2b861fd85768c0b) (w 0x5400580110d89 0xdec1c84ae39062 0x6d45234ae587d6 0x98c1308180948f)) (q (w 0x274616f89d084c3 0x11e6300868d08f1 0xae415d801f0c09 0x7ee0fd84d68c0b) (w 0x19ba069c0d301e1 0x1762078c493091e 0x11b454f468d9176 0x218e0f1886295cf))) (q (q (w 0x138a48fc203123d 0x78c1134ae98a1a 0x14f629e88a295d7 0x2a061698a8105a9) (w 0x209226fc4df09a1 0x1de43da4aed8b46 0x2bc607e814c95df 0x20c42f084250b09)) (q (w 0x2bce2998535063a 0x2bcc576caed109d 0x91411f82ad055e 0x214e2d58852855b) (w 0x24b24f1c9e30b69 0xd6c5244af386b6 0xab428a8aec95eb 0x8fe122823f055e)))) (q (q (q (w 0x1faa122c483098d 0x111c1c542ad8a6a 0x146c15b88528fd7 0x8fc29a85a5109e) (w 0xab428d8aec856f 0x8fe11f82b70f9a 0x209215bc5950f69 0x8fc427c8430b5a)) (q (w 0x214e18688a2847f 0x16fa57bc1bb0695 0xcec4da4af988ce 0x2bf6033822695f7) (w 0x209235cc6390d71 0xad41a648258b62 0x11341ad880495ff 0x2414236871d14da))) (q (q (w 0x3ac1ad8a8a94db 0x112c223871d100a 0x210c2768a6d1062 0xc2c3bc8799055a) (w 0x164c40a85950f6a 0x212c2c8883b0a72 0x14cc29a823f0b0e 0x8fe2db88250f9a)) (q (w 0xab611f851b109d 0x1e62276c0eb0bf1 0x145442742ad855a 0xada11fc23f1096) (w 0x28f41a642b78616 0x14d64ac834c8a67 0x20ec2ca82b715dd 0x8fe156823f0b22)))))) (q (q (q (q (q (w 0x1ab2156c35b0d1d 0xc51542b78be6 0x77c14982268b0f 0x8fe11f8aec83bf) (w 0x12f22dbc12d1301 0xefe1f98397077e 0x15e2201c0610805 0xa6c1a245f38536)) (q (w 0x44c08d85f48d1f 0x1c7616e82d48d5b 0x17ba3bcc1bb0fdd 0x11ac25e47998702) (w 0x1b1e363834488d7 0x16d23dac4711489 0xfc445147bd8f7a 0x6f4550428f851e))) (q (q (w 0x1f3607785ee87e3 0xf661ec83d30aed 0x67c022827f0431 0x15de0e187e90676) (w 0x1cac39d87e90e49 0x15de25585768e57 0x175a3f7c4ab0fb1 0x12ac402c33b0bbe)) (q (w 0x15042e048158ab6 0x20c614e8578904b 0x20ee3a0888d0f75 0x2092421c52f12e5) (w 0x177c4724825861a 0x213e46b874a9097 0xb7c16b81d913ad 0x28ac1a148e5847e)))) (q (q (q (w 0x260618b89d492b3 0xb5a427c84f0f89 0x7b41104a3d85be 0x29b618185c0948b) (w 0x13923f0c7e10c65 0xf5c2b84aa1842a 0xc1c1604aed87a2 0x2a4027430783ba)) (q (w 0x27c628689f095df 0x2c0623a84670cdd 0x18ca581c3050571 0x862582c3230656) (w 0xf942ec4045808a 0xcfc06c4b07833e 0x2c260ec82d2867f 0xe4a574c55b15d1))) (q (q (w 0x1c5a1c9c38100b2 0x8fc123484f909e 0xc5611f8314848f 0x216a1d8c23f0761) (w 0x8fc440485b847e 0x22ae11f88aa9103 0x275a45dc23f1175 0x8fc3f149d7847e)) (q (w 0x2e11f800a8fc7 0x52008c23f0021 0x8fc3234015847e 0x2aee11f8aba8c8f) (w 0xa0a551c23f1545 0x8fc12f4283847e 0x8fe11f868c84bf 0x1a363d6884f106d))))) (q (q (q (q (w 0x34e387812101a5 0x171a427c3250c6d 0x14409b49b7936e 0x7cc2a384d6826f) (w 0xcf41234b0b8a3e 0x1e84075870c961b 0x2c3e049802e8f43 0x2c4638b80eb0f59)) (q (w 0x67a589c1b70dd5 0x3b43854b158ace 0x1c6258bc91d0e06 0x2a4258cc7af01d6) (w 0x15542eb4a91867a 0x2c7618187bc9637 0x260258fc53909a9 0x256c16b49818b32))) (q (q (w 0xc54452495b83b2 0x1ba2452c3391176 0x83451e4b218356 0xa8415382469647) (w 0xcdc1988246964b 0x102659284088663 0x1d3212fc14f04bd 0x2aa2593c7451236)) (q (w 0x14744494b298aaa 0x48c12f4b2b8d82 0x37c07485f484bf 0x19ce5958672965b) (w 0x131a12fc01304bd 0x24ac1234b2b881a 0xc4c2e24b2f8662 0x1e022e2c9df08ee)))) (q (q (q (w 0x1fd24efc75b0b2a 0x1ec2598c12f025a 0x2b242724b338b5a 0x2cca59ac51b1593) (w 0x3943904b37841e 0x16b436040e58e72 0x91c06b82fc9673 0xb1442f81ef0fea)) (q (w 0xb4c105820d062a 0xbf642c88a50e3a 0x2cf62d18b3b8b2a 0x146c59a867f09c9) (w 0x1754168838f1666 0x1ee42ee84470f4e 0x23145994b3f8b46 0x2cf43dd8b3f1683))) (q (q (w 0xb4a59fc5a313be 0x1eec3a0833b166e 0x2cfc59d87ad092e 0x2cee24685a313be) (w 0xb4c11482531175 0x2d0c1078a4c9687 0x1ec0fa82c5168b 0x23145164b478ec2)) (q (w 0x168c42c80e5168e 0x1ee25a3c59501b6 0x2c5c2d18b498896 0x125c4ce87409697) (w 0x1eec58b8b4b0f5a 0x277c2d48b3b168e 0x244a5a5c5a301b6 0x23145264b4d88da))))))))) (q (q (q (q (q (q (q (q (w 0x2d463b089d6969f 0x2cf606d8b3d168d 0x299c599851b1125 0x111c5a085a30f72) (w 0x168c3dc80db167e 0x2d1e56587b694cf 0x21b42d689910f62 0x4a43a08ae70d2a)) (q (w 0x2d0423685910f5e 0x1eb42d187b90f76 0x224a5a9ca671683 0x16b421c87b106f2) (w 0x43408b883a96ab 0x10bc494852916aa 0x1a54349888f10d6 0x6ec2c8846d1486))) (q (q (w 0x299c3d68b530e16 0x2d2c2d48b3d0f72 0x2c5a41dc5a313be 0x20ec58b8b411692) (w 0x277c5a585a9167a 0x18c12a483b8b46 0x1474526425586b6 0x215437f82551012)) (q (w 0x8a441f8b25054a 0x22ec0f78599045e 0xb5c169803f0666 0x41439087f5041a) (w 0x1e0417e80ff01f2 0xbf62d185a910b2 0x1d8403d81f51689 0x299e5a785a30f02)))) (q (q (q (w 0x1e040f781f516a1 0x2c5c53382c4962f 0x2c8c3fa4a678b46 0x299c08180f70ec2) (w 0x11dc09b4a678b46 0xb4c45d81ef1686 0x1e040868a4d041e 0x293209bcb4f0b46)) (q (w 0x7bc45d8b1791de 0x6bc3c08137058a 0x2c5a09bc5a30e72 0x35408589af0676) (w 0x1c8409b8b4f0856 0x16a442c82fd14ce 0x2122085c83b0b46 0x165408541378b5a))) (q (q (w 0xbf62b3819c8217 0x2cfc3498ae70f59 0x138c5aa85cf10d6 0x1d042d687b10a36) (w 0x1ee416389b30676 0x16a459d87bb0b46 0x42c59b810d0216 0xd5407e81308b9f)) (q (w 0x1ec428d88930cfe 0xb1c4d9833b0b5a 0x3542d187b90eb6 0x173c08585a90f76) (w 0x2cdc16b810b166e 0x1f7c32245cf8216 0x42c41d85cf0e52 0xb9416e87b88217))))) (q (q (q (q (w 0x5d2085c5a30216 0x1fd22e7c30f08ee 0x8c2091c123024e 0x86c145829d0efe) (w 0x1a4e23e86f28c8b 0x1ca6207841b0de5 0x91a3a0ca9d048d 0x3e4488415582aa)) (q (w 0x20ee0d789508fbf 0x2aca4a8c4a90de5 0x14742c649b38216 0x3fc18a82c48b1b) (w 0x2a762f780f094cf 0x26ca58bc55509c5 0x16b442249b38b2a 0x2cde2d887be964b))) (q (q (w 0x2cee2d685b10f91 0x163259ec5ad1005 0x11b448b458d80e6 0x14f629d853c967f) (w 0x94459a80050401 0x525a0c22f0462 0x10ba5a2c47d090a 0x1e9411846cd8d9a)) (q (w 0x1b3629c86cc8f4b 0x42e08589b3121d 0x243e2bc83d50ae5 0x22824d9c09f005d) (w 0x157c3794b498c32 0x212c56785d708fa 0x15942ec455f8bbe 0x28d651a813c8baf)))) (q (q (q (w 0x1022349c4850d25 0x212c2af8693066a 0x149c3c084ab0386 0x128c25386f28813) (w 0x212e2ef89e08abf 0x1c8243cc4b310f1 0x133c1ad887910d2 0x1b9436f85ff0d46)) (q (w 0x14e418585a31206 0x2d2e2d188550216 0x2d2a542ca8509c5 0x212e2d1883f1096) (w 0x13440ed8a850455 0x1b7c37086a30d7e 0x14e4481851b041e 0x16c442b88490fa6))) (q (q (w 0x17842ee85a90b5a 0x2462268c10b0616 0x212c2ee84d105ca 0xacc2258b1889a3) (w 0x2a162d4884090af 0x134642585dd09a2 0x212e2d185131459 0x1d84526807b156d)) (q (w 0x19a255bc84b0b46 0xb541ca831f0692 0x1bfc0d5829d07fe 0x2ad41bc80510102) (w 0x7cc2d688471582 0x20244258ab713ae 0x2154085830b0f02 0x168c2ef899d0ea6)))))) (q (q (q (q (q (w 0xd241c788788693 0x15841c543498b46 0x2b0456e804b1097 0x159c2ec4ab7949a) (w 0x173416c4b19833e 0x2adc526820f15ba 0x7dc1b584d696a3 0xf642504b538a46)) (q (w 0x1afc2fd8439034e 0x19041bc864510d6 0xaec560820f0c76 0x168c3f9810d149a) (w 0x119c23a80eb0616 0x2d3c291810b1212 0x21541a4872116a2 0x12cc2d488590bbe))) (q (q (w 0xb6a1a4c5a309a2 0x29341078add0b9a 0x173626889e1156e 0x2cc231dc14f0fe9) (w 0x69c29b875316a6 0x185c372813912e6 0x43415d86430bfe 0x42c075830b0b46)) (q (w 0x441b3839e8c83 0x1fd43c180470166 0xe345488b2e808f 0xe7c1d883e30a96) (w 0x1403f836b16a6 0x148c3c0821b008e 0x66c0a78153033e 0x11e25581c30676)))) (q (q (q (w 0x11c20384130de5 0x12ac0e1819b02a6 0x69c4bc40478676 0x1d4c1c6c1170167) (w 0x17344548641008e 0x3ac48484770e72 0x13441a482e30e42 0x2acc08585a30616)) (q (w 0xd261078b34808f 0x11e023859109a1 0x1ec1d8c7e31499 0x1c8455982e30ec2) (w 0x10ac2ce43e3920a 0x2022268c10b0566 0x144043866113b6 0x7cc1ab82331492))) (q (q (w 0x275c42382a71616 0x168c3c082e30fe2 0x13441f18ab30a3e 0x20d42f289050e42) (w 0x11c08585a30bd2 0x13462d4883687c7 0x11b424d898d12c9 0x4a448c449b89a2)) (q (w 0x42c18585db0936 0x2ad43518a208937 0x240c41786df0a36 0x20cc03d85390b5a) (w 0x42c185882d0d8a 0x14a4401452385da 0x125c4c6459d8a36 0x14e45108ab48b9b))))) (q (q (q (q (w 0x1b7c35181750b3a 0x1ec3a685e58b86 0x17343a887430e9e 0x494291846d0b5a) (w 0x42c18581290256 0x1efa24dc49b05da 0x16c43e38175089a 0x126c291c9a508da)) (q (w 0x42c18583e3008e 0x16b446288488937 0xf8c48c82ed0b52 0x16b441746418936) (w 0x1a8e17688c50c8b 0x200a3f1c497153d 0xbb446287f1889a 0x2c9c4458a8e9153))) (q (q (w 0x1f8c454838f06b6 0x1b8c44d869b085e 0x11b42d685c30dbe 0xbb4085830b0d46) (w 0x1b7e0de8a768d47 0x126c32086a30a45 0x42c18583e3008e 0x1b9448188328937)) (q (w 0xaec41b85ff0bb6 0xacc588882d0b52 0x42c18583e3008e 0x1b7c37440478936) (w 0x1c7c2f28539010a 0x1c3438885db05ca 0x16c40ba87230e36 0x241438c85a90b5a)))) (q (q (q (w 0xc2c24d804708da 0xb4a023c3e30216 0x1644023449b9176 0x144c55a404787c6) (w 0x148e29c8a8a87c7 0x176e23a84671145 0x150a2f2c35b0d99 0xf8c51642b7856e)) (q (w 0xec45a5883f03ee 0x168c3b0807b05c6 0x1c842d48859106a 0xb8c5a743b18b46) (w 0x2acc2d187210762 0xf8e19a892a8763 0x17343a981291565 0x19062f78b048b9b))) (q (q (w 0x11b4085830b0b99 0xb8c44645cd8b46 0x278445787531566 0x168c39083b10b9a) (w 0xa7429a43b18216 0x114a29ac1b700c6 0xb6a2e6c135071e 0x13b430846a3866e)) (q (w 0x10ac2e646cd8272 0x222e57d87528dd3 0x1ce420480b30ea5 0x4d4185842b1076) (w 0x2ce404883501d6 0x47408b888b0fa1 0x278408586e90166 0x1f42059c5a3106a))))))) (q (q (q (q (q (q (w 0x1ba64da84098676 0x6dc14e85fb023a 0x131c40484210dfe 0x1d4c25581c30b9a) (w 0x118423b8739071a 0x278405988551212 0xc2c023842b106a 0x42c2d183b101d6)) (q (w 0x11e08583b1120a 0x1a12059c4150b1d 0x3ac2c887db0616 0x236c08580470b52) (w 0xec602384470896 0x105608b81a70d99 0x1c6a2e6c0eb0616 0x20ee56586cd8b5a))) (q (q (w 0x222e1d880470896 0x1d3a44dc1a70271 0xd6c34248a98b5a 0x2cf418580eb151e) (w 0x111c56586858216 0x222c02383b10b22 0x222e08b89788763 0x14e41ad89211205)) (q (w 0x215c225871f0e22 0x215e1858591088e 0x2114291c35b0a45 0x167628d859d157a) (w 0x21ec38f85230e31 0x42c2d188570896 0xec402385910966 0xd2447c8b408a47)))) (q (q (q (w 0x1a1442bc2e5041e 0xec415985ad0b3a 0x1644085852301d6 0x215a2cec047088e) (w 0x54c0bd46858a36 0x236e2c887c690af 0x1f3c2ff86e51206 0x11c18585b10576)) (q (w 0xec42ce810b01d6 0x164434243b18a46 0x16762d481368a47 0x1f8a342c33b09b9) (w 0x1d3c2368a490d2a 0x167434285ad105e 0xe3c1ad84510a46 0x1146023810b0566))) (q (q (w 0x167615985231679 0x11342d4883b0e45 0x11c08584510b3a 0x11342918a8e88a3) (w 0x42c15984510e32 0x1792228c0470b22 0x16b4417884508da 0x1d144ce880a8b3b)) (q (w 0x1ffc38888af0b52 0x42c15985230b3a 0x1146228804705ca 0x16b4169820f0e35) (w 0x16a438287230676 0xe3c226887b115e 0xb9408585a308a2 0x148c3fb4451808e))))) (q (q (q (q (w 0xacc2288719089a 0xec402385910216 0xe6e1cd810a88a3 0x8c426883331155) (w 0x224c169839d156a 0x14a42d6882f041e 0x11c172839b0ffe 0x2414416810b120a)) (q (w 0x114402385910216 0x23d4085439b8762 0x11464d28b3708da 0x11c228844d11b9) (w 0x11442d888da88a3 0x24144d24047808e 0xe6c1d8810b008e 0xe6e56587d2808f))) (q (q (w 0x76411543b18f92 0xe74118445183ae 0x13a22cec20f1126 0xa7453a47118716) (w 0x1fde190884e8f93 0x226a3ffc2e51189 0x24f425d483b822e 0xd6c45848458ae2)) (q (w 0x1944e1484f83c6 0x6e60dc89309137 0x22c63e284470f7d 0x236e384844d0f19) (w 0x2bc246ec0b1048d 0x13ec42a407d80fa 0x23cc3c648f5907e 0x230604388c08f1b)))) (q (q (q (w 0xb0236bc8ad0dad 0xa8c4d642c18dba 0x5660ac845e91f3 0x1e5a48cc1af0e65) (w 0xcd458647978b5a 0x102e20580c8866b 0x4f2490c33105a9 0x6ec4a4492b80aa)) (q (w 0x84e10986a29263 0x25c2351c33109b9 0x24f619d8129162a 0xd324a4c09b079d) (w 0x25960de8897912e 0x25320eec1dd0571 0x11740b1494d81fa 0x263603587f488bb))) (q (q (w 0x2d405882870e21 0x2d616e88c48163 0x26aa143c2e314a9 0x7243f74711895e) (w 0x19661a786588fdf 0x34a3a0c3150e81 0x142444d40d3822e 0x196e1a7865a9137)) (q (w 0x1672452c2dd1149 0x14bc29e459d8a3a 0x2c613f80b08a7b 0x11a12fc0f504bd) (w 0x24c598427f89f6 0x25462528950933b 0x269619889c9165d 0x15a24d5ca1f1459)))))) (q (q (q (q (q (w 0x15624d6c4af0ac2 0x54c0cd45598d72 0x6d40dd87028d73 0x21262d488489387) (w 0x175a4e4c6ef0c4d 0x102a2ebc4af067a 0x70c263440b815e 0x278620784c693b7)) (q (w 0x288614b82910c71 0x1e364798a7b0f19 0x1a42479c2e313ad 0x28943c24a55825e) (w 0x83c24d4a7583b2 0x8d4180860494ef 0x44c32f82bc846b 0xd601a8208857b))) (q (q (w 0xe24097806f15dd 0xd7c09f4209842a 0xd7e033850b0603 0x2484302c1d905ad) (w 0x62c14180c88cbf 0x2bc0cf418b82a6 0x224a490c4a90507 0xd2628d83490096)) (q (w 0x91a11bc237065d 0x164c3e0432f84ee 0x2a2e1aa889294f7 0xb3419881f11569) (w 0x2a2e097812d1516 0x62e04981c30315 0xd4a2dcc0fb0b71 0xdb41d98011002a)))) (q (q (q (w 0x85416c435386e2 0xdc60dd87bc86db 0x2a3e02b838110c9 0x29be55c83fb14dd) (w 0x2a3a495c11b1255 0x2bfc1134a8f8236 0x185c3158653153f 0x2ade14d813d0c2a)) (q (w 0x2c1255ec5a31069 0x142455b4add852e 0x18bc54f4ab780ce 0x10dc25d4a9f8caa) (w 0x2a7c334869f126e 0xfec0dd829b156e 0x25c2334c50900ce 0x29ac45e49378aaa))) (q (q (w 0x18340794a9f9572 0x1c82079c70f0bd6 0xa6c44b45eb8b46 0x2a4064460d87f6) (w 0x2ade0718978912f 0x2bc637f80631011 0x4fa57fc5b10d6d 0x2c2e18480e30582)) (q (w 0x1dd24a3c9470729 0x128c50f4b0d9596 0x228603388a09623 0x2c2a58ac11d12f1) (w 0x8c2585c1af03c6 0x245445d4b278556 0xfcc1f583a0966f 0x2d0631a8a2a967b))))) (q (q (q (q (w 0xcb6196828d0695 0x1fda151c2a3048d 0x1fde1a68347052e 0x1ab25a5c06b0299) (w 0x1744ba4b4f80ba 0x29ae53585b480bb 0x17d2047c08f0301 0x29525a8c0e701ba)) (q (w 0x7426a4a55825a 0x4bc16d401b8036 0xb74169401d842a 0x167c41b44d5841e) (w 0x19a6334893096a7 0x1bae0da81bd0dd5 0x299c14f898f0451 0x72c004809303ea))) (q (q (w 0x280a14fc2e90102 0x3ca498c1bd0532 0x17bc3378b0108d2 0x142457040f38e1e) (w 0x2b860de84ba88d3 0x204a5aac473140d 0x13f42b94b578b5a 0x19fc1c54b598a72)) (q (w 0x2d6e27184e50aba 0xc4447e81e71105 0x1384026821683cf 0x168c40648fd89c6) (w 0x2d7e05b80c696bb 0x2d860db81a70dd9 0x89a5b1c5a30ed5 0x78c03385e704d2)))) (q (q (q (w 0x2d961ad84ce84d3 0x28225b3c5af0d81 0x11fc4a04a0980ce 0x27c40268ae89283) (w 0x77618881dc809b 0x1112188c86f102d 0x1ea25b4c1350b52 0x1644408859510de)) (q (w 0xc46565831096d7 0x1134291c5950a45 0x2dbe437881096db 0x205c5b68b6b0f1d) (w 0x2d5c5b4881b1596 0xd125b4c135088a 0x3540984b6b8616 0x165418887a896db))) (q (q (w 0x204c1c785230f1e 0x266a188c8110b5a 0x146c55a4b71836e 0xc444b34ab585ca) (w 0x259e2d187aa8623 0x1dc21d9c47d0765 0x1df44378b738b22 0x2dde2d6876a96eb)) (q (w 0x2ddc58685a90f09 0x23023b5c7810ed6 0x3c59a82ed0a36 0x2dd433648c183b2) (w 0x1dac5bb87751182 0x1c1c3c085950daa 0x1c1e00780090026 0x2b221d9c4850765)))))))) (q (q (q (q (q (q (q (w 0x1ef23bac1d9001e 0x16643ad48c1835a 0x2c362d186b49593 0x1c1a3e6c0e10f99) (w 0x17643c2470796c6 0xc7c24685550b96 0x19ec2cb87708b97 0x172c2b8846d0a72)) (q (w 0x2a7c0dd8a6f07f6 0x1c1c2da86cf0d7e 0x4c00487f50a0a 0x284445145cb801e) (w 0x1d7c58e84710b7a 0x115c0dd87bd0eee 0xa4414b86cf0d7e 0x16d4369865515ee))) (q (q (w 0x14145378a9f0e0e 0x284638381bb07f6 0x1de454fc5950eb5 0x1e04383869f0caa) (w 0x164c33d4b1d9422 0x2c74485846d16eb 0x240098a110f02 0x242e38381bb001e)) (q (w 0x164c3b38905153d 0x172e48585cb0e0e 0x1b22427c0eb109d 0x166c2da87670db6) (w 0x243fa84f90eb6 0x1b6e29c800f0026 0x21b43ae82b51205 0x14e436d85b50d92)))) (q (q (q (w 0x4c00487f509f2 0x165c33d42b5801e 0x3c004801301d6 0x1c1c15a87711592) (w 0x165c4828766856b 0x4c00485990daa 0x19ee3838771001e 0x236bc6d70fc9)) (q (w 0x19b436b875b0b46 0x19ec27c87070992 0x4c00487f5056a 0xb7446446d7801e) (w 0x3c00480130d6e 0x1b5418f87788db7 0x44435b86db05b6 0xcc00d87c900d2))) (q (q (w 0x1afc09c813f021a 0x1b3c32a86190d42 0x6ec2da86d30d92 0x14e4383875f03b2) (w 0x1fd415a867b09f2 0x172c00780130012 0x165400dc6d70436 0x114404282b08067)) (q (w 0x18fc2e04085845e 0x1b54073830b03d2 0x4c2c886710066 0xce00d800f0012) (w 0x4c2c885390ce1 0x7a600d800f0012 0x7640eb823b0109 0x7a401940858482))))) (q (q (q (q (w 0x8ee1858a9e8067 0x1d5c29482e50109 0x1644338823b13a6 0x15ac2e587650036) (w 0x90600780090026 0x18640b889690459 0xc8437286330516 0x17040f3873f064a)) (q (w 0x1d7c0ec81d70c96 0x21417586d50eee 0xcc4e987570a52 0x6c2c8867103d2) (w 0x1adc2b585cb0eca 0x3c00481bb0482 0x1c1c00d823b0026 0x111c2dd87748037))) (q (q (w 0x1b02019c01b0eda 0x2400980330b4e 0x4c5b34085801e 0x256a0b8c00f0012) (w 0x5c435b82e515f6 0x1d5c04287850bba 0x1db42ca86d510de 0xcc38381350036)) (q (w 0x2dcc00780090026 0xce2d187f48037 0x3c00980090036 0xa740db834c8037) (w 0x5c60db8ac2810b 0x75e36985ff120d 0x1ad20f3c0eb0b6a 0x4c004800f0036)))) (q (q (q (w 0x6e2cf8690801f 0xa0f4c4670b85 0x5e211dc0df01d2 0x168c26642418132) (w 0xebc1d283a90563 0x16442c442b5801e 0xad4379886f05d7 0x3c1d283a9075e)) (q (w 0xad615a87f48643 0xea41d785ad0999 0x2bfa228c00f074a 0x13341aa84510ce6) (w 0x3c1d283a9075e 0xca190c3210cda 0xe941d484cd0b2a 0xc8436a800f075e))) (q (q (w 0x21bc023866c8067 0xe941d484cd0c92 0xcc27d800f075e 0xea417585950daa) (w 0x2dd400783af074a 0x142442a4033856a 0x3dc08186b4808f 0xbae0958b22856b)) (q (w 0xc86092812b0d69 0xebe03a806b0d69 0x222a228c06f112d 0x21f44f7452981d6) (w 0xc3c0d785bb8b8e 0x18fe0de899a8b97 0x192614c81ab0699 0x19b61f984710979)))))) (q (q (q (q (q (w 0x216226fc20509bd 0x31a339c81b0b26 0x4f21eec0d107ba 0x19ee08e82b90dba) (w 0x1ade1fe89870c7d 0x25ea360c29b16d5 0x5e236bc49307d6 0x58a36dc0d501ae)) (q (w 0xf4c20246dd88b6 0x20aa202c4bd0972 0x19ce33987578b46 0x60212fc1bf04bd) (w 0x170a3aec17b132a 0x3ce1f683f501e6 0x1b2a1c1c5df0705 0xfac31a88a31456))) (q (q (w 0x92c25e846307e6 0x21b4329869f1452 0x11b430886170c32 0x16fc56985428d97) (w 0xfec1f5866f055a 0x223c357846d07e6 0x2c141a546af90da 0x1a7c32a824b0ebf)) (q (w 0x28a451586af097a 0x2cf2357c46d10da 0x1abc34a84bd08c6 0x284c08a80030bea) (w 0x1b2c50689f50446 0x2242357c46d0376 0x11b40ea84bd0782 0x1b2e2c887ae8783)))) (q (q (q (w 0x12ea059c5490165 0x121454a47659412 0xfec5564767874e 0x172e23b85ca8edb) (w 0x12de23688eb096d 0x17ba0d8c1b106bd 0x12f202bc05f00ae 0x1341c5477594d6)) (q (w 0xbf42ec477793e2 0x1ebe1288a7685fb 0x196a3e4c5930f71 0x10bc218865b8042) (w 0xda405083ce8fcb 0xd7400f843290fb 0x1ac44b435d83da 0x23ae03b8a049123))) (q (q (w 0x228a3f2c48f0fc9 0x11fc42b44918922 0x214e195885290af 0x6ec2ab8af7069a) (w 0x256e1f58a609217 0x13ec2b888f10d75 0x3f43b345718a72 0x250a3b3c1cd000e)) (q (w 0x94c1974969911e 0x21b446a42f785ee 0x105c228432f8d92 0x261e28585b491ab) (w 0x8942b98203162d 0x1c540718730932b 0x17ae2f587149337 0x2c9a18cc1b50631))))) (q (q (q (q (w 0x1e924fac08105da 0x165459a800500e2 0x29023d2c51b089a 0xf3a1c5c38b07be) (w 0x19021efc36f012e 0xa4c320c10f022a 0x195430c834d027a 0x69c4c387bd0da6)) (q (w 0x4542f74a058a16 0xe245504115821e 0x29062d488289423 0x27f44144a6b90b2) (w 0x2a562d1875294ef 0x1a7254fc59f0f01 0x3c3be469d8066 0x2a862cf87228efb))) (q (q (w 0x27f231ec63d13dd 0x168c42a4ac38b46 0x2b4e2d187489593 0x2bfe1488297046d) (w 0xd1a58bc12b138d 0x2c7602b834d15ba 0x2c8e07c81050d39 0x4ac593c59708a5)) (q (w 0x85427285110a1e 0x1be40d5874a966b 0x3ac07080f2967b 0xaec15c8aad003e) (w 0x1944456886d0d7e 0x2daa079c30b0c9a 0xc414d80f31562 0x2134274855509d6)))) (q (q (q (w 0x14444048ac10f3a 0x143c3dc885509ca 0x143c40c8599042a 0x3cc5b54ab1842a) (w 0x209c3c887fd0536 0xc416c831f0f56 0x3ce41182150aaa 0x1bdc2428aef1549)) (q (w 0x209c5388aa90e62 0x168c2598967110e 0x16d436786bf0d92 0x16d447486c896cf) (w 0x2a943994b738616 0x118423686f915de 0x1b3c35f8aa916e6 0x29c62da86c914e2))) (q (q (w 0x10c401080e10cb1 0x168c443846d1492 0x11b44744659911e 0xc2c32c8a711066) (w 0x16d436483b50062 0x1e1c3b687ac8cb3 0x1afc32c87b70f4e 0x51c5b385b50d9e)) (q (w 0x168c07981490296 0x13a42aa84eb0992 0x143c272851108a6 0x166434e82151582) (w 0x2cd42cb8ab116ba 0x2c9a079c69d0022 0x1a7407985910712 0x1966173867e8a1f))))))) (q (q (q (q (q (q (w 0x1e343ce80471011 0x209c3608790808f 0x259c36986550b46 0x28c43946c18b6a) (w 0x1ee445c87390d26 0xc7c45d86c11032 0x5240a382db0fd2 0x4410a85990cfe)) (q (w 0x165c227804b0efa 0xe242878659008e 0x1ee20a4c69d01e6 0x7cc143421592ce) (w 0x143c0a4851311e6 0x1a743be80f30096 0x9ac1dd88a281e7 0x28a41a683470b8e))) (q (q (w 0x49c5a541498496 0x7ce0e787d8824f 0x12e425d846513d1 0x167c3aa43898772) (w 0x11ec24086f28777 0x12060a8819c88f7 0x1df2287ca750ef9 0x230a32ccb630ed6)) (q (w 0x72c4a6400f801e 0x1b060e489208cff 0x198a3b5c52513e9 0x12bc583466389fe) (w 0x1e360e089a48edb 0xaf21bdc37b0dad 0x13c426f42bd81ba 0x1ade0de86b689bf)))) (q (q (q (w 0x52236bc0671409 0x9e405b41499446 0xe0a443c0d10192 0x10b447448c3883e) (w 0x9843ae48f38616 0x288c32d42618aa2 0x2c422a8c42f0862 0x12944ed465b8bbe)) (q (w 0xc3414a492188fa 0x25365b188ba852b 0x1a724d2ca5f0aa1 0x54c0a789db8016) (w 0x27d622b85c293d3 0x11aa502c41b0b11 0x15241e7446b87e6 0x26c46a4a238146))) (q (q (w 0x29c62d3880291ab 0x22f2525c4251495 0x1ae245ec1bb1412 0x29d62568a09837e) (w 0x4cc54582e511dd 0x2baa477c007135e 0x27a40be49af8a06 0x1840db89529517)) (q (w 0x2a962ee8afa92a7 0x117e0a9847d08bd 0x2ac6107859d16b5 0x1a1a560c55b0639) (w 0xbf2519c6ad1466 0x12b42ea42fd82a6 0x7860f085f495d7 0x1eaa577c4990c69))))) (q (q (q (q (w 0x4d4229884f0b2a 0x240a583c38f0856 0x24aa4dec9bd0dc2 0x2cb435680550076) (w 0x28cc59f403b81d2 0x9b4138803b0862 0x18d44518a2b15ee 0x123c24981bb0742)) (q (w 0x1b8c3b18a168077 0x6ec44788bf0d2a 0x285c52f869484e3 0x6ec138842f076e) (w 0x2d645a342718f52 0xd7410f436586ca 0x1ec41b280671236 0x1afc2d187b90b5a))) (q (q (w 0x1eec139826d0d32 0x3c41968af70972 0x197431086371456 0x24ac596823b0bde) (w 0x195430c862f0496 0x9c40dd87a30f66 0x10c407480df085e 0xcb63d587a91452)) (q (w 0x228c1398b590fc9 0x1edc1258af7117a 0x1ec430b8a390ca6 0x16b43568a2b1256) (w 0x1eec1d086350bde 0x124c24780f10f72 0x290c2d1848d092a 0x28a4196869f0d86)))) (q (q (q (w 0x9c40dd87a30f66 0x1eac21880e901be 0x2a74521432d8f52 0x1b8c30c869b1256) (w 0x37c074832d0dca 0x6ec3d187b30862 0xcb613887a90f56 0x10dc1d08b2d0271)) (q (w 0x28a401d8493091e 0x1b8c125892b1486 0x22fc32a86190d2a 0x9c41968687111e) (w 0x6ec3d187b30f52 0x2d3c09f403b8f56 0x1504430424b8272 0x154a138c293061a))) (q (q (w 0x260a131c263079a 0x45c31e432d8c02 0x1ea44b387c886bb 0x1dcc225870a86cb) (w 0x1af457a88e10f5a 0x14e427e85790d76 0x99c0aa86d4876f 0x18e401880930132)) (q (w 0xc342f7817d0302 0x2c041d082ff0606 0x36c0f280df08c2 0x25a42fb82ad0b82) (w 0x1d6c44786a110da 0x14e427e87a30f66 0xc0c2ed842e8063 0x133c35389bd117e)))))) (q (q (q (q (q (w 0x248c0ef8b5904de 0x14e427e86270d76 0xc20aac0670536 0x5544b4891d039e) (w 0x1eb4378844b0e16 0xfec1fa83ed07fe 0x1ecc3d38929076e 0xc614d84c90f46)) (q (w 0xee215846d0075 0xc401d84470f59 0x259c3dc83650e16 0x1ee41b28031089a) (w 0x6ec50b403192ce 0x556506875e8077 0x1b2a0efca0d1609 0x1ea408587870062))) (q (q (w 0x273c54040318b26 0x8ee11d843083cb 0x257a151c2a90545 0x2ccc01887b71596) (w 0xeac24440318f56 0x293c41242ad8746 0x2d521b2c30d0526 0x1f8a1dbc1b5061e)) (q (w 0x11aa1e6c49710fe 0x251a217c76f0d2a 0x17d402b8a8f096a 0x150c57c44318d5a) (w 0x25f2235c6b30742 0x283433744b58132 0xc601882148a83 0x18ca10ac4731519)))) (q (q (q (w 0xfac25d4553851a 0x18060a484bc8beb 0x89232ec1d51439 0xeac52944038806) (w 0x1ab62538b2a8d4f 0x133625184a70999 0xcb2359cb071019 0x125c3b240218042)) (q (w 0x5b452c432d8352 0x1b2e05681c1033a 0x23a36ac55b1009 0x36c04280c105fe) (w 0x1b4c18086550c16 0xa7455c81b700c6 0x2a406c8670810b 0x4bc338408f832e))) (q (q (w 0x12bc2c440c18b6e 0x30449340d99282 0x7040498173011e 0x12a42c4408f82da) (w 0x23c40f416d894a 0xcc419a8944811f 0x2643b8808f02e7 0x30e06183e6811f)) (q (w 0x5bc2c487111509 0x3141f3430188fe 0x16ac42085650512 0x30402580490f8e) (w 0x16e43388011031a 0x23c0e080ad0602 0x3160a9809b0126 0x33a021c0430185))))) (q (q (q (q (w 0x9dc021804f07b6 0x3140cf827d050a 0x5f433881530022 0x26c0e083010b72) (w 0x207c056808f0126 0x13e23f898a8087 0x364061c9891081 0x672021c0430136)) (q (w 0x5440618335095e 0x2643b88043048e 0x23c0278589015e 0x2512021c09b0382) (w 0x6740cb80d90182 0x2a40b5809b0382 0x24c02180fb0ce2 0x10e04c877102e6))) (q (q (w 0x207c2d18595107d 0x5b441689050062 0x10e02188110136 0x13e40f85a3107d) (w 0x1c6404c87710d46 0x10e40f89270086 0x19c40ab81770d49 0x2b40548589048e)) (q (w 0x26c04c8771015e 0x267a047c0430126 0x67c0a78671025e 0x24c0e0808f033a) (w 0x1dc404c81730086 0x2d14482882c8087 0x16c440f408f8e32 0x210419d899e8183)))) (q (q (q (w 0x4b44cf40c59312 0x1f1c26e804e81b3 0x204448287190182 0x2d142c4882d090e) (w 0xc4057819b08b2 0x53c0cb80ad062a 0x30a027c7710382 0x1c64482882d0956)) (q (w 0x5ec07d80f51022 0x2b418a8031009e 0x1dc406c819b032e 0x3140a780430382) (w 0x2bc0478810809f 0x65c01880fb01ea 0x1b6c0bf887702f2 0x7040a780c5009e))) (q (q (w 0x3ec34e40438086 0x129422f404f820e 0x3062d18a0e811f 0x2082061c5a30e61) (w 0x168c40e40c58b46 0x3ee2d1881e81b3 0x14ec447886d0aa1 0x16ec326848f0926)) (q (w 0x11b414d89ef0a66 0x1134482870c820f 0x5b65b4871282d7 0x5ce38f8905102d) (w 0x1faa0bbc4ad0d71 0x128c2ea418d87c2 0x9ec3d78ab4832f 0x138c2ce83e1073a)))))))))) (q (q (q (q (q (w 0xb9428d877d1126 0xc443fd4277841e 0x9de13b852284f7 0x1efa142c46d14f5) (w 0x29ec018868102d6 0x10c20b5c5910f8e 0xa2607380dd0f32 0x1f142ca828502d5)) (q (w 0xc20b5c2770f9e 0x9fc3e142858b2a 0x12cc21e88b10f82 0x16443e387cb02d6) (w 0x1a020b5c2770f9e 0x24cc219427788da 0x1aec5ac427f8f42 0xc4624788708603))) (q (q (w 0x1f1c1edc86f0509 0x1f3c0b587890b22 0xf9e186863887c3 0x112c38c83db0e11) (w 0x2a0a218c16b0b22 0xd7221ec86f1346 0x1184484435d834e 0x2bac2078a0488b3)) (q (w 0x177419d84ab098e 0x1d340e785a91082 0x19c29a835d0df6 0x2424400881f08c2) (w 0x164c40880eb088e 0x1644185843d0f2a 0xa1421883e102d6 0xc4c0718a9a86bb)))) (q (q (q (w 0x10f437289c0887b 0x21d222fc7950e4e 0x38c189829b1132 0x21bc39a44dd8062) (w 0x164422f803109ba 0xc41ae843102d6 0x27244d7435d8b2a 0x213c225871e8863)) (q (w 0x1e6c41e8031100e 0x16542c98817088e 0xd760b5859106ba 0x5ca22fc33909a5) (w 0xc441981350b26 0x25820b9c35d0b2a 0x1bbc34a44d38d0a 0x125c1858ae709bb))) (q (q (w 0xa4c14683888a67 0x2da229ac557069a 0x134c3a885330b26 0x20cc41e81730e3e) (w 0xd742ca80310f36 0x5ce2c8816b07c2 0x134e24b81ad0a69 0x19bc1d082890495)) (q (w 0x12ec1dc846507d6 0xefc4ba8a9d0972 0x22fc57942899256 0x5cc41343b98c86) (w 0x198434a828882e7 0x140c03386ef0c22 0x18f2144c1e3057a 0x19a434d84bb086e))))) (q (q (q (w 0x207c32983fb00ce 0x21bc18589ef1002 0xaf60b980310376 0x2a0a1dfc86f0e31) (w 0x164c0b64437920a 0x5cc2c883be82db 0xb8417380310e12 0x1cd21dfc16b07c2)) (q (w 0x2002299c72d109e 0x24145b7453590de 0x5ac2c884370b26 0xefc170803102e6) (w 0x401843bf87c2 0xcb608b832c8003 0xaf62c882b30579 0x18320b6c3e102da))) (q (q (w 0xca21bc497035a 0x4a40938a7f0086 0x1bec0e584370e9a 0x11b446786b701b6) (w 0x207c36c87350616 0x5b443183fb0e32 0x5cc1df82bd0a6a 0x41a019c59107c2)) (w 0x1a14185874d035a 0x10e2c98811071e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412152194057900466201),(1,1823994134176776196),(5,119860593524869),(7,905324691513958536),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(13,1143994578694602873),(14,1040435979809448071),(16,2150158272584468679683760567369749),(17,7674638256168252850309),(24,1474612),(25,616566683636592789959471439913),(26,10847144912193109417993),(29,1585320400853270553),(33,2843683971937182802588149924849396880909967401),(34,1035923583082487951),(35,1117024662406365289),(38,1148550411634647175),(39,1080981019094589574),(43,14647043593583743614985),(46,10330415394599735599109),(52,178283314408939000453610389508),(62,60755311558116503454924933),(66,36557015458371517283207853573744566289),(69,900812294652559497),(70,208913987936333),(71,123709756268701),(72,277323052425788736680382013444),(82,66800826099900788803485832),(88,1040441476830716047),(89,77380144830927622167199917),(90,1040432131384615062),(96,1884281),(97,10469974044),(98,15436030054),(101,62870636581021727692275848),(105,26296055177628833498177540),(108,15033376864),(114,9150287705672744869909),(120,119687567288493311217205314),(121,5172608729973948614067075218030724),(125,15301812324),(133,92914571714612),(138,14647012049144898576388),(145,9150301217023463555192),(155,139653412798551),(164,7708107958821392034380084865892384),(170,435607954788799593031473819598297850175513),(171,999920078253432979),(172,999920078253678749),(181,1121528264114118710),(184,1261030437329993745),(185,1121528264113651766),(186,454914145604149308),(187,77077101530108795473338518),(195,106389051208803469509255191),(196,67405731727066671241920652),(197,557121078272726585324201902213),(198,1121527713955897478),(199,4169401052158310711328),(203,1153061707440677054),(216,36573585040478146920652820),(220,10330613552982870114321),(232,72846082459332233862955144),(233,1148545463831945391),(234,208912914194509),(235,25300475924),(238,169328347815977),(239,46525129998359798907724407845826060313),(240,123615100264526885496700934),(242,8818579599613415055528),(243,544992735221162009),(244,208913316880444),(245,10773348923201055662084),(246,10773348927599370608644),(249,77077913344508114605678737),(253,8707908163811694452869),(254,125355601207437),(255,1026919682362613892),(256,1026919682631049348),(260,8523301086194899755143),(265,1040432130981879958),(266,1585320400517308441),(267,819750800968704134),(268,1035923583082487942),(273,10330559509787811454981),(282,762601289780520574314646487046),(283,311992928758686608703401328670),(285,122416283436329225825755142),(287,9408911456361258516642),(288,56825896815999337094086801),(289,12685050031),(290,77379554490085665703985309),(291,102266259734690),(293,1012719580152844817852717539348),(298,4169419070954866417681),(300,6383316631413488566420),(301,113260906135695),(303,8191345248066774179987),(304,72544293924459573616550036),(305,15906668685),(308,732891939054826197901163962393),(312,454914142919532576),(315,508962289740324937),(317,75264044941181362127954004),(319,841868142865294004376612544566),(320,8560329690579020873862),(321,67103020796430335752716433),(322,2039860),(323,8560113501852780404871),(324,144296507045533848257745379835751134658585),(327,435579043897361968613270922093486078681105),(330,175924880547857),(335,6678482549341814923397),(337,1085469776657268881),(342,123160135106767),(344,119860593524857),(346,815235655193903190),(347,277331515939669825596911108140),(351,3726625148993387438109),(352,1265544484197007380),(356,8782540868951955669640180626825224),(373,824258248953766023),(379,105016045478050),(381,1153061707239088283),(382,5172608729671458909241187981582493),(384,15348200036564157726761),(387,1387137825308483604),(392,3984933619668760584224),(394,851279847053607069),(396,6510329885),(397,12685050012),(398,1121527164670107745),(400,824242854582845526),(406,29319661219451688064376857),(407,25300967469),(408,860288145685758111),(410,1148522919883980959),(415,76773836985477766535348371),(420,9187518990184724373655),(424,66525352976425),(425,1031444175731146949),(426,896305396087570564),(430,1121528264114577462),(431,4464440851152645595156),(433,1491065),(434,55528357437472),(438,8523251547150365147271),(440,4464580493529433210905),(441,1026937276964864197),(442,954875284611965060),(443,1026937276696404100),(445,3579060206902842753046),(449,77077913376038260135559344),(452,58488181990143065556479070402932736032),(453,1148527869498474630),(454,3210003713942242926612),(457,99135754523020228232028167),(461,9187564043223360847926),(464,15053020595190753755202),(466,923326993851793540),(468,932334193106534532),(470,9408924972660719100111),(471,689131017068421206),(472,9187564016281567674422),(473,1013431426018992285),(475,508962289740226589),(476,1391667816704942153),(477,139648580919326),(480,1711421190419619872),(486,3579082729298824781846),(492,13577312602189103489072),(493,136896781787177),(494,7637744768020833730696),(495,71334740884036637108084869),(496,1121528264114225206),(497,77077212197062438848536726),(499,1842030525804920878),(504,1441205211233591313),(513,3746928104957490336014461435393789236953268249),(514,7140240110045289796707033200984080),(516,9408956475313490952246),(517,62569327476838052316414088),(522,26297272793355831954579476),(535,3726679198787596525600),(536,30528070440149266177794056),(542,238047824420889),(546,136894969708568),(552,62871558931741709610090631),(556,121501739556889),(558,1004404982089474194),(559,1148544910922014895),(561,12986944727088862855199),(564,111225344864155832655675433),(565,67798335378010706176731892876610912300),(572,2150173130585465956269840052797468),(573,9150598491986426708088),(576,67102393593621030745907342),(581,596754806935844924858555269256),(584,17614238573113873849913672600012554271),(589,9408668240540165521570),(592,2555846082366163931527589801771038),(600,1008928926910234782),(602,72845455256526777952116878),(603,436900846606352444),(614,1148541615004549206),(616,139653009899607),(617,58492522448082074931991714695018258463),(618,1040435979809628329),(621,10330505466592283009044),(622,1589826197825953833),(623,32644797613767974040444964),(627,9408924972660920205478),(630,1878047777884643353),(647,127558852305022),(657,1121523314231533737),(660,26297272793355832021737497),(664,5030552625516973389041000359534712),(665,564561109960881122918252380185),(670,34156176199688194714189870),(672,381133865048022566926482073413704879431705),(673,13429734148748914294828),(678,131957302001836),(679,594282856124500891624589729940),(681,14610298719827592052777),(683,175925820129311),(684,311994441502579288907440308268),(687,9408956494009484279928),(691,131957436235919),(692,71939277553794800009076881),(696,4169459612148075929660),(699,631418941572030865646854316182),(707,262463237744567271133242507268),(710,8523301086745326813319),(731,959367336615452819),(733,4169450599999676424224),(738,59379332587549),(741,4169450596150110560281),(742,391859900382437401),(743,55531042054173),(747,140201625510047),(749,262471398990104467996261335084),(754,4169432590551117111369),(755,89464237222577360865640456),(757,16644243480),(758,67102393472023290916814995),(759,1787965337157812228),(760,6174449684),(761,13577312604388730732585),(762,12986944728737727979552),(763,229254349103172),(764,229252201357332),(765,2213825479221123923988),(766,22884556820),(767,3547445),(768,63145470000274934339295371903099174944),(769,21542699068),(770,101167352012950),(771,1153061708514443471),(772,3481873),(774,34155733495842075012571168),(777,3449113),(779,3514649),(780,3547417),(781,3514653),(782,3547421),(783,3252517),(785,3350821),(786,3252519),(788,3449129),(789,3481897),(791,3547433),(792,14499618272979467206722),(793,1783483730447679532),(794,14942340130748496445506),(795,1819512527466643500),(797,74959267587872811111186552),(798,34154368198067297917779976),(799,1441205211099373585),(800,262463237929012188375112933380),(802,126458870366295),(803,9445881505702342918306),(804,1441184868859109393),(805,59377789141024),(810,3547457),(811,9408956497308086419646),(812,163),(813,1148550411634614491),(814,63140601692129605245771591876732272656),(815,828762948294140054),(817,99136381775375726545518600),(818,3481929),(819,3514697),(821,3318097),(822,1585320400316342304),(823,14610298737421724516418),(825,17046683732),(826,10367538570177045381128),(828,72845418376549429549342860),(829,215419702752330945951726510088),(831,8117414155484079988869),(832,508962289404780617),(836,50581561802784),(838,67704494910301063121977368),(839,1441214007326769193),(840,1143994578694602878),(841,9150598491985956544632),(843,2892057),(845,3514721),(846,131951194325124),(848,3416421),(851,9445881515601102094555),(852,28991782972),(853,9445881514501254660255),(854,77380661380305079072579744),(855,262472607915901564626158215193),(857,7821874398099113582617),(858,80273342496854),(859,3579082721601572380689),(863,3481969),(864,8301967182756440096913),(866,1008886589873487968),(867,544992733677715504),(869,4888610422728648514998616997470353),(870,126454038454296),(874,77077913371531361771774111),(875,2454434027395512070339127830323204),(877,6936696433976968110220),(878,995397782834733202),(879,4169450606599229636625),(883,1387164214594281513),(884,77380661411830272369819702),(885,85771571437601),(887,1878056573977665577),(889,1117012568181407864),(890,900803498021822473),(899,1335320),(903,548888),(910,855784546662424726),(916,9150598490336890331256),(917,50176177573767325092659228),(927,59377185062944),(928,77075699505508196780597405),(929,711649014467035166),(939,17046683769),(940,8301958157414907936913),(942,66497561681378247422673036),(944,9150409303414520447096),(946,240188780329932554224498057238),(947,8301958157964865118341),(948,1657386792057905169),(949,9187564009137426866321),(950,9408771827179080376470),(951,229254953082957),(954,4464580493531446640672),(955,9408924972111030239432),(956,1441205211233689625),(957,62128581353504),(958,1966243),(959,9150490359409638965264),(961,74960817064825511073480744),(965,77380144857964065217847501),(966,549700692145365843257385468049),(971,126455112196136),(976,6715425574331791884309),(978,75264155693694601391292569),(986,1585320400316006417),(990,544992733677715488),(998,14647097636781151133702),(1003,1153061707843379407),(1004,77077913344508114605703313),(1005,9371972920119111884869),(1007,815238954265788563),(1008,262474118076966323544475885574),(1009,1585320401323089951),(1011,229255758520380),(1012,1148518521434792086),(1013,1121520016099434630),(1014,1148550411634270377),(1015,9408924968811890991249),(1016,1121522761320939592),(1018,1116972980930379896),(1019,122113314206249756794478624),(1020,270245117921886240),(1023,1121523313090568342),(1034,9408924972110761615519),(1048,13577312604388730732561),(1053,1261055726500126740),(1057,25502244917),(1058,279807698323500492044639010848),(1060,139653412601943),(1061,9408915964909829283974),(1063,3726625148993387438105),(1065,2150158270771006118244577354137631),(1067,66196547657539709675143308),(1069,77380144857964065150599372),(1070,828761848849604741),(1071,6936804533563372576901),(1074,28412966809682178847457288),(1075,12618009843414641926169),(1076,1387155418501259289),(1077,3383639),(1078,3416445),(1079,62129185398825),(1080,486442092378947616),(1081,544759509646406076895413289100),(1082,175925081907225),(1083,56826191963905616159858828),(1084,123705326764104),(1085,65977140707352),(1086,71334740861516989435453573),(1088,633902378027486230457500319903),(1089,209460992057380),(1090,123705326485576),(1091,515045321926098099812703469702),(1092,9408668240539762811030),(1093,26296350424615404213313556),(1094,1148519072331456662),(1095,3416405),(1096,62870046294220767264604295),(1098,2892097),(1099,62870046294216368882516103),(1101,12101573059248096878609),(1102,194067829268500),(1103,3984933619668022165536),(1104,10330568534579856269337),(1105,262470492037476332793191841836),(1106,631407152995754114171500994708),(1107,1873550777474744352),(1108,126454441107486),(1109,105015844151461),(1110,3416373),(1111,436896998315434015),(1113,110511187230806),(1114,84120693293128),(1115,69520245219352135804977305),(1116,5704687645),(1117,1148522920622260386),(1119,3514709),(1120,4464580493529433210911),(1121,77077913376038260135502000),(1122,1040432681274646678),(1123,85837312131222542831747084),(1124,101166009729078),(1125,9371635123209427206198),(1126,59379332587545),(1127,50581561843732),(1128,6174449700),(1129,414364154623983636),(1130,61964864567030738534408327),(1131,1148518522441425049),(1132,4169419070954866450457),(1133,1121488671024152600),(1134,6862963503626974257287),(1135,86871619936289),(1136,3449161),(1137,15532626928410053623816),(1138,9408663735841026416790),(1139,10201587736),(1140,27985150012),(1141,62870636635070971340005509),(1142,436899746759016480),(1143,41376927459812934974823465647061647493),(1144,27985281084),(1145,1878047778488623125),(1146,9150666049822886010953),(1147,89464348029142593159110694),(1148,72845455265533977341075592),(1149,17046896664),(1150,8781695141205104771240),(1151,17047388244),(1152,238049972101145),(1153,208914793406524),(1154,53332018634777),(1155,20669964308),(1156,50583239565337),(1157,53171270007002193323556708664186495001),(1158,633898146676441616215547707565),(1159,13577312604388730724400),(1160,716158662482231443),(1161,436900847075950624),(1162,9445818464106941382829),(1163,3394583733124747935764),(1164,1008892084880678937),(1167,130857386434599),(1168,9445746396065931976861),(1169,89464347903039054343880729),(1170,16710926422),(1173,10330568516987066195975),(1174,186923486978116),(1175,486445941139210300),(1176,4464580493529298837521),(1178,99136086609449551411879944),(1179,1148539963052384367),(1180,6641584521856076283929),(1181,436900846605959188),(1182,631421964071222991588758380697),(1183,279807093712985204193264795680),(1184,1148538315798208669),(1185,1531279404348022804),(1188,71334740861516989099909265),(1189,552174456161016907438387986568),(1190,1148522920622260345),(1191,1121500773102297238),(1192,9150598493085333971064),(1193,31433842382079911780335633),(1194,1148548761561579679),(1195,89464679944432381115809817),(1196,1000352269719145432245032263712),(1197,12986944720490987782175),(1198,2287612455515962130452),(1201,10470023196),(1202,3579091732649117876241),(1204,1878056575655550996),(1205,22065110033451151834423318),(1206,62870636653085369849487502),(1207,4169401060404647919648),(1208,1148548761762848927),(1209,25502253109),(1210,10330415389651463372805),(1211,154485410668564),(1212,2213847997219260776468),(1213,29319919505397767626555414),(1215,11275329576),(1216,544749234551770163685759361172),(1218,235299515310100),(1219,206716306792489),(1222,74959046177398833338679416),(1223,53199193175658590463164552),(1224,208914793406556),(1225,436900846606131231),(1226,61150491973822808911970412143250317320),(1227,34155733455309677896400925),(1228,11806425148020893155345),(1229,702645110525304853),(1230,614073573708567749238702841976),(1232,9445746397715198877729),(1233,508962288934756377),(1234,8458705741914987886233798327255112),(1235,186922681212948),(1236,186922681212953),(1237,77380661411839072690700375),(1238,77077544328550300773507217),(1240,66497856833787026402869393),(1241,59243748473242993550229637),(1242,1153061707440439455),(1243,114854742080441800375107621),(1244,846777897163235461),(1245,140754602934383),(1247,846777897162416149),(1249,85772108308513),(1250,828762946817564807),(1251,1040432681274491015),(1253,186923486978115),(1254,1711427237733433373),(1256,824258249356419222),(1257,508962287256936480),(1258,4624934140076169162931527503552660),(1259,9408668240540165488790),(1260,72846082459336082153635976),(1261,8855419053362740609158),(1262,86871083065377),(1263,10939727924),(1264,77379554490089513927573649),(1265,544992733677617184),(1266,140754602934335),(1267,1445708812404367385),(1268,72543150154257864512987270),(1269,123314603042287727034376258),(1270,12986944727639021322271),(1271,1441214007192395808),(1272,1148550411634647238),(1273,1117018059497611305),(1274,208913585365052),(1275,855784546394038422),(1276,67102393472023290447011975),(1277,139648446701596),(1278,17046642774),(1279,136354877923448),(1280,1153061707239055519),(1281,544992733543399456),(1283,34155881083315909804130336),(1284,67103463518287554891948182),(1285,12987016787981905797152),(1286,983009019136208714960300400665),(1288,1044962120633344135),(1289,10330505466592283009046),(1290,169334790389813),(1291,1585320400853270560),(1292,1878063174000615460),(1293,229255758520412),(1294,2271892346101135253292025345753104),(1295,1153061708514517214),(1296,1842034377115516977),(1297,72845898136035275568423069),(1298,1148550411701772454),(1299,1148550411634417830),(1300,25502122043),(1301,1819512527466668073),(1302,136354877866071),(1303,50581494562847),(1304,2287666498711490576404),(1306,257515709381282286892631638024),(1307,9150670547930928717944),(1309,436900844928237597),(1310,824258248752439446),(1311,101167351906343),(1312,16644038776),(1313,1585320401457291296),(1314,49187358565167906820731697376048496644),(1315,193520556818461),(1316,229254684647492),(1317,72846082454832482526281868),(1318,16644882519),(1320,126454307217436),(1322,9371770235597569949822),(1323,66498484090639526938181777),(1324,72845455265533977341075596),(1325,15435743287),(1326,15436079190),(1327,27985092685),(1328,12986944721041146249247),(1329,1148550411634417862),(1330,12544240884268098854917),(1331,55617266207344130883035289),(1332,981886983952621719),(1333,17047683192),(1334,25502253115),(1335,4464621025928227135520),(1336,126457260007496),(1337,3579091735397427052573),(1338,77077101530108245583274134),(1339,17047683158),(1340,62870636653085369849487496),(1342,1585320400987488287),(1343,55616491367525793297211525),(1344,8486358059002946240680),(1346,139653278367831),(1347,1878091761571397733),(1348,77380144848956865694474416),(1349,39881302513753237893680934626924855430),(1351,3468379739159299039239),(1352,1148544913472086175),(1353,1148545463832142025),(1354,136350045757470),(1355,9445881514501254799550),(1356,9445881516150522241214),(1358,2150175607069896720337864199553028),(1359,16644333695),(1360,139648178266136),(1361,631422264494694302494345109649),(1362,1148554809278128287),(1363,1261023840260243476),(1364,13577312605488242302993),(1365,2695489),(1366,13577312605488242360361),(1367,72845344589573134576918664),(1368,72846340961464290282700969),(1369,2031798),(1370,9187518980837935972488),(1371,2213847997219529236502),(1372,206716307120201),(1373,9445881514498435940514),(1374,136354475016279),(1375,5030592242923071677556607587352721),(1376,9408961006405808873569),(1377,2080889),(1378,1153061708514517182),(1379,186923486978068),(1380,136355548889175),(1381,140204444623079),(1382,12987016787981436035104),(1383,77380144799411770892746909),(1384,13577312602188096593959),(1385,10604191774),(1386,9150292209824074612856),(1387,14295007318),(1388,136353737015396),(1389,136904633532516),(1390,14610330271414202277919),(1391,1026913079789002789),(1392,1585320401457250321),(1393,1008926177124515936),(1394,99135754568063921825587268),(1395,1585320401457291295),(1396,1148550411634647206),(1397,1153061707037786271),(1398,13577312604388730724423),(1399,1002763471934474052088797610015),(1400,9150485859658302169097),(1402,1878056576460955721),(1403,1441205211233648665),(1404,208914457780309),(1405,1153061707440382111),(1406,89464347903039054343864345),(1407,311995045965313444841175523358),(1409,169328750534692),(1410,1783483730783207455),(1411,3726629659191426752537),(1412,104465954168995),(1413,3726481016211514793992),(1414,80273342496889),(1415,59243416400319521383055493),(1417,702640708921819161),(1418,26296350433634148407255060),(1419,1040432681274515591),(1420,631421964071222995437049077910),(1421,1153061707239112815),(1422,435580207154357872352126771308392391786505),(1423,13134590744420476813348),(1424,684626310412361752),(1425,1080963426908545158),(1426,131956831289431),(1428,13577880060690558427153),(1430,15089819494548301324294),(1431,4503148070659668846165739286274198),(1432,9150409306713055330424),(1435,5192928280801425499380663983726754),(1436,1035908187637710935),(1437,15436529751),(1438,1008893187614048289),(1440,262470492037476332793191866409),(1441,5172482445883365803653988177166472),(1442,1013431426018943123),(1444,1950106469487812616),(1446,436900846606188576),(1448,15089733919008555704326),(1449,139653010104416),(1451,126458064986196),(1452,13577312605488040771625),(1453,72846340961473086442889382),(1454,14228070484),(1455,4178612185840249384178319526789254),(1456,86871082541081),(1458,13134568226422340100169),(1460,1121512867729973332),(1461,175926021627952),(1462,711652314142908550),(1464,1441184868859060241)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11b402189090e31 0x207c54285931022 0xf840b9803310de 0xacc49c40338b22) (w 0x1e3c13b88db08da 0x164401987950b26 0xce142817302d6 0x5cc3c983db1059)) (q (w 0xcc1ae859102d6 0x10e36e81788067 0x20740198acb09a1 0x49e1368236820f) (w 0x1fac1d1840d10b5 0x14542c884e102d7 0x1c0a0b6c0330bc2 0x6220b9c8b90a66))) (q (q (w 0x2c56784850142 0x203215ec08f0386 0x5cc018427b84f6 0x4ec4734173888e) (w 0x25cc37a86e50c32 0x65429b857b0196 0x10645678485079e 0x36c014802d004a)) (q (w 0x23c0e182bd0016 0x5b42ae827b02e6 0x164422584470262 0x14003810d0b26) (w 0xcc2f085950062 0x1ff44278714804b 0x6340b54029903e 0x16a4014402d8bc2)))) (q (q (q (w 0x121423e800a8053 0x940168280811f 0x1401985150b22 0x148c4bf40258436) (w 0x4ca012c025088e 0x1400380250896 0x941cd8032804b 0x83c2238b5a805b)) (q (w 0x1454565879f05ca 0xb401280330197 0x202c4278722805b 0x111c40541339082) (w 0x206c2258723109e 0xc40168acb1082 0x164c2c880250b2a 0xb0441d40258066))) (q (q (w 0x1c8c3aa80eb0616 0x232c52a81e31056 0x32c56588411036 0xc401285930b22) (w 0x1e7a012c0330b2a 0x941d8402d8266 0x9fa012c03309b2 0x165401887a10bfa)) (q (w 0x164c3e08591088e 0x41c065c44b020e 0x9ec014897e8267 0xc422584470692) (w 0x164401281330b2a 0xb2012c1070b26 0x9ec56587ff0052 0xc422385930896))))) (q (q (q (q (w 0xcc01285910b2a 0x1ffc016897f020e 0x1644565844704f6 0xc42c980250896) (w 0x9601981070b2a 0x602014c30b12f1 0x94065402d862a 0x2b043e94025820e)) (q (w 0x9401985150b52 0x23bc10040cb8f86 0xe74153800f156a 0x2ac45ad88c50096) (w 0xb9410787a509ca 0x145406585950b22 0x241447f400f8066 0x2b2c2ca803111f6))) (q (q (w 0x41e0198593004a 0x4ce40585a91169 0x16a43c886e7103d 0x11b42e186e50bfe) (w 0x2c0c2c3413b8616 0x19841dc839311ee 0x292428181e30c4e 0x21443ed882b0f3e)) (q (w 0x384077813b1082 0x4cc236830b119e 0x2d6c10181350e1e 0x16cc0838b69089a) (w 0x32c2ca80310b22 0x14540128acb001e 0x239a007c5930066 0xb9c482872305ce)))) (q (q (q (w 0x1654018800f11fe 0x9456585930196 0x1bbc308400f8066 0xce4828000804b) (w 0x3a065c3b90571 0x3be41580e18b62 0x228a083c29b16b1 0xa744b2413383aa)) (q (w 0x5ae07087148277 0x3c56585ab01dd 0x5ce070881c82db 0x5cc2d8844b0e29) (w 0xfec2b84173801e 0x2b2c41388b30ffa 0x207c18585ab01de 0xc742aa85910b66))) (q (q (w 0x3c2ca80310a36 0x3be0b5817301c2 0x5ae19483250ab1 0xc20b9c561152d) (w 0xe144d6418d8b36 0x80617f88f0832b 0x34213fc1c51121 0x38449242818b02)) (q (w 0x386077879107b6 0x386070816d104d 0x14e443689b71431 0x16c407040ef88da) (w 0xcf40ce40e1801e 0xc54120416d815a 0x3e40a7816d0e82 0x5e404c87408483)))))) (q (q (q (q (q (w 0x21f41d242bd82da 0xb9e18787308583 0x11f418ec01113b5 0x207a192c485168a) (w 0x5418e43298d66 0xfb45768390863b 0x10a219ec6bb0cc2 0x144f4817b0126)) (q (w 0x2c7c17f89be8693 0xd6c35087e712d2 0xedc40f435d89f6 0x2bda1c2c731104e) (w 0x241440643918caa 0x104c18e439b903a 0x111c1cd80e0873b 0x3c2d882850882))) (q (q (w 0x4f406e80568747 0x16444a1881e8763 0x3ac4348643117e 0xe8c3fe80e1101a) (w 0x16c42c982850616 0xe343a2400f801e 0x3ac2d887bf154a 0x21ec3fd87fd0616)) (q (w 0x164c25985b3088e 0x29c2070c5950062 0x111c070880b001e 0x3c2d3871a81c3) (w 0xe8e0d78b12871b 0x29fa1dbc00f0f2d 0x8a1dcc1c10252 0x12bc14143bf8546)))) (q (q (q (w 0x33c011808887b7 0x5264fa814887c3 0xc2206c5171185 0x15c4ba44298212) (w 0x110624985f4886f 0xc2257c30b12ed 0x223c56340ff81fe 0x13ee4a7803089b3)) (q (w 0xfde1fb853b113d 0x14560dd84af027d 0x227a28dc4651225 0xb21fcc53f07f2) (w 0xcec575402d8212 0x44400c80028213 0x4e409f81690232 0x195430c861d0fee))) (q (q (w 0x61411b4111835e 0xd1c553829105ea 0x19543bd811110ea 0x6bc30e81670c32) (w 0x18740b44111861e 0xc208cc4770d52 0x7e40184167862e 0x6160f7803082d3)) (q (w 0xc20f7c85d0061 0xb1401841f985c2 0xb1643b80308523 0xc2170c85f0061) (w 0x3e40184105820a 0x3de07b803081f3 0xc2081c1030061 0xba401842f58b32))))) (q (q (q (q (w 0x7d60fa803085d3 0xc216ec2dd0061 0xacc17842df85be 0x7fe15981fe85e3) (w 0xc218bc2b30635 0xc5401842c38586 0xc6e4dc8030862b 0xc2291c8d70061)) (q (w 0xacc121453393aa 0x14d655180308487 0xc229fc9d10061 0x239401845518e3a) (w 0x157651e80308ab3 0xc205ac0b50061 0x1f7c01845658e82 0x15ee4c080308ae3))) (q (q (w 0xc22c0c8a50061 0x1354018458794ce 0xa7e14f803089ab 0xc22c4c2b30eb9) (w 0x2c8c01842eb85d6 0x98615982608b2b 0xc2159c2b50061 0x90401840ef81de)) (q (w 0xad615e80308483 0xc215ec35d0061 0xc840a6402d805a 0x3c409403185c6) (w 0xd9c1e743219032 0x247c1ca435d8136 0x3f45874599844a 0x4bc09686b48b37)))) (q (q (q (w 0x11fc243831c8b3b 0x58c22e86a68b57 0x17d618785ba8b73 0x386390838f01c1) (w 0x1e72305c00f14b5 0x101c1ce461d93de 0x101e5438290873b 0x1e7443789f30402)) (q (w 0xa42100c83f0a72 0x88417f863983b6 0xa6c32686270c3a 0x21bc4f982010f3a) (w 0x1f9a100c83f0f3a 0x189e29c840705fe 0xc0c18683d502d5 0x18741a581070be6))) (q (q (w 0x814313864d0d76 0x21343e882ef0402 0x1e74437829b13e6 0x8da0b5c83f0a72) (w 0x9cc100c633141a 0xd2c0838303061a 0x193430886bb0c3a 0xa6c3f9884d0b92)) (q (w 0x5ac163883f0f3a 0x10ec22388551032 0x234451420581c2 0x41c2f9827307aa) (w 0x176c50d461d8a72 0x25c41f283248bb7 0x108404c81810192 0x159402880610dfe))))))) (q (q (q (q (q (q (w 0x1d4c11281c30956 0x1df4133832b04da 0x21543ce829b01c2 0x1b0c30c862f0402) (w 0x1fcc42685c90c3a 0x172c39c886f13e6 0x3840b582c70f3a 0x8144368af914da)) (q (w 0x20fc29c843b1032 0x111c18682ff10aa 0x9bc33b840282d7 0xf5404685db0c62) (w 0x18a435f81070be6 0x5ac1a5864f0ca2 0x3841c784b3061a 0xa6c4f987f3109a))) (q (q (w 0x21b457c8a6d0f3a 0x14e421d8819040a 0x23c42238855107e 0x215441f8539040a) (w 0x26c42b2408d888e 0x2cc43c6416b862a 0x5ac0c082390126 0x32403c8b308403)) (q (w 0xc940b783db015e 0x101c177833b0402 0x1df43f382ff056a 0x172c39c886f13e6) (w 0x215441f85390f3a 0x12ac0d0843b1032 0x1bfc21081a70ea6 0x111c070808d036e)))) (q (q (q (w 0x9be03c80c8840b 0x15a41c387f50126 0x23541604387815e 0x5b42a681530de6) (w 0xe1c349816b0472 0x81435d81070aaa 0x1bfc25582410842 0x6840d381b70ea6)) (q (w 0x21bc2e58739011a 0x2064070877d0f3a 0x215441f85390876 0x160426a408d888e) (w 0x6dc14e873e81c3 0x2a40a783a4840b 0xf6c0cf819b0de6 0x1df419d8b3105fa))) (q (q (w 0x1e7414d88748483 0xe1e26d88088583 0xb0642a86550581 0x2a4056859502d5) (w 0x12ac360819f064a 0x1bfc0868753039e 0x21340b8813903be 0xf5618f87810fe6)) (q (w 0xf521f2c2f50119 0x77c09343d581b6 0x11c03389570592 0xc341ea83e51012) (w 0x27bc1a5830b0606 0x4d42e487f3109a 0xa6c31786190caa 0xb0439c879d10aa))))) (q (q (q (q (w 0x11842fb8300824f 0x25c4100835b0aaa 0x12ac17a82ef107e 0x76c3a986ff0522) (w 0x2bf40d081a7036e 0xa6c3c0862f024e 0xc3c39c88550f3a 0xc2c1f280471012)) (q (w 0x14b2023c13505fe 0x174447e85e907ca 0x2d6431386ba824f 0x211c54881270aaa) (w 0x11c40c412789be 0x17a45ac86c3031a 0xcec4b885d50aaa 0x20fc390830b0536))) (q (q (w 0x49a023c8550f3a 0x1f44177829103b6 0xc2c17f829b008e 0x20fc29c879d13e6) (w 0xc0c1f3404790aa 0xad40b68314824f 0x80623883f682db 0xad6251847d03e5)) (q (w 0x241a160c5610bb1 0x70c56742c9915a 0x40c174829085df 0x617a800085d3) (w 0x602180c0c30e71 0x10941f040438086 0x25cc1e1854287ab 0x29da1e1c30b0b86)))) (q (q (q (w 0x17242d38821001e 0xf9622387fc87c3 0x17921f3c44b1051 0x182c41443f789e6) (w 0x101e23683f68807 0x234a26dc1b5132d 0x1494155823303b6 0xc2407684db104e)) (q (w 0x104412d40ed88de 0xac47583b9018e 0x76c46980db0062 0x1dac119830b08da) (w 0x1cc40e585250556 0x4d4222808101da 0xbb420187c3116a 0x31e41483e7103a))) (q (q (w 0x1d2452481ad114d 0x7dc58783b906ae 0x11b40e580810062 0x1ad40ed82868063) (w 0x36c07e80f511a6 0x101c40f85210062 0x3c410830b08da 0x111404080ed0e62)) (q (w 0xbb420187c3026a 0x31c41383fb1052 0xc61f3881d116a 0xeac1d38427110d) (w 0x3f41dc809310e6 0x31e0e58007000a 0x11141f3846d1039 0x23b2076c1351052)))))) (q (q (q (q (q (w 0xff40de80ed0616 0x207445a80310dee 0xc6414828507ce 0x207a076c00f14b9) (w 0x32c3fe428785ea 0x20742c9844d101a 0x207c56f882907ce 0x1622018c0310616)) (q (w 0x26c15484d70792 0x2922065caaf0a8a 0xbb623685f111e6 0xa1441485910061) (w 0xc4c2fc40319052 0xee62d187c2874f 0xe9a1f3c5ad1051 0x24ac5a843a781c6))) (q (q (w 0x177c54c424b8496 0x101e1fe8ae08807 0xc2c1a6824f12e5 0x10462438a56849f) (w 0x212213caab0729 0xedc3ce408587fe 0x240436943b78b46 0x24c0828180888b)) (q (w 0x44608886a888df 0x5261e9830b0291 0x136e447886d1349 0xe5e1cb83d10cc5) (w 0x2ee05d80bd0699 0x1e4205ec5bd0869 0x12a44f043b7876e 0x137e2d780c4886b)))) (q (q (q (w 0x1b22290c30b0fcd 0x256c248454385da 0x13bc5b243898712 0x138c42584e48923) (w 0x15a61ff883089df 0x16be3fe84ff0b69 0x1802141c1c50505 0x1b2443686d30caa)) (q (w 0xeda2e5c6d10d36 0x29e42b242338466 0x27e22e8c8f90a6a 0xeda091c7f50246) (w 0x8bc1db407180e2 0x66c054863a845f 0x2bec40e45db833e 0x17960d381bb0e92))) (q (q (w 0x211a2f9c1bb12d5 0xc52279c4f30a0a 0xb7458482d30416 0x1c6c291874e8bef) (w 0x168414287528c03 0x17aa30ec6010a46 0x18760d6861d050a 0x1c82313c5ad0e29)) (q (w 0xa1439046318b42 0x26436d80428c77 0x18c2021c23d02ce 0x1cc2318c71b050a) (w 0x1d22330c72f0216 0x19840d287470216 0x8e40c2818d0b0e 0x16b43a4410b85be))))) (q (q (q (q (w 0x148c0d286010cc3 0xa1418046018c62 0x74214fc29f0cc7 0x1b141d482ab04b6) (w 0x180414f80810d3a 0x22ec4eb82d3024a 0x148c30e87070216 0x42e31882eb05be)) (q (w 0x2d0c16885f70601 0x1ec174814d050a 0xb7c0d0810303ea 0x5c0d5874283a3) (w 0x15442c08662853f 0x74414f812501ee 0x1bb207bc2eb0a46 0x42c07b81b3034a))) (q (q (w 0x3de31885230e0e 0x112c085ca950e91 0x746291874b0a46 0x18c441085a10061) (w 0xa7e318844b149a 0x22dc169898f1501 0x24c02180751176 0x1ccc37c86c501fe)) (q (w 0x1c1c0958125053e 0x7440d582df0a46 0x187431880f70c02 0x112c18040438342) (w 0x1040a680ff0e66 0x10c29f855d0432 0x18c416f80f70c02 0x112021c1a10c3a)))) (q (q (q (w 0xcec0cf8551015a 0xe8c392872b0956 0x69c2e481a1058e 0x1d4a022c043035e) (w 0x86419c84fb0b42 0x42a07bc5770e9e 0x15dc07b82d703f2 0x3de02181a7008a)) (q (w 0x14ac1fb84d70e99 0x1d141ba82850ea2 0x1bc45582570552 0x103c05580a5019a) (w 0x1b74008874702f2 0x118423e84850906 0x59c002800d0e9e 0x177408540058132))) (q (q (w 0x11740b181f30d4e 0x59c04c800502fe 0x15dc39e88bb0666 0x13ec0854005801a) (w 0x15dc5b080f7000a 0x11402181a70342 0x7bc07c8742800b 0xb5c4eb8581041a)) (q (w 0xb742a8888d0c0a 0x10c0d38045000a 0x3606c8834800b 0x143a5833b09f6) (w 0x1602181a70376 0x26d2022c6451039 0x17dc170869d0bbe 0x14c2052c33b05ba)))))))) (q (q (q (q (q (q (q (w 0x14d404485a303f2 0x1aac1d985d103ca 0x177c20187ef084a 0xcec00b869d0d6a) (w 0x2bac0054089814a 0x12ac2ef840305de 0x74658387fc81ef 0xc5404f84c30301)) (q (w 0x41400485d70aca 0x1532004c1a1136a 0x114c1b783cf05ea 0x22c017429f8142) (w 0x41414f841b078a 0x168c37f408b8142 0xbc03c829f8dee 0x59c161808b06d2))) (q (q (w 0x2c04780a10302 0x41405281f90012 0x4b404480f705fa 0x1402284ab025e) (w 0x10c09a81b70376 0x25c2004c33b0342 0x4b4052800903ca 0x114255833b025e)) (q (w 0x1602181bb000a 0x69c00286610e9d 0x16b439840058086 0x10c0d780050e6e) (w 0x3c0d78300800b 0x1400785eb000a 0x18bc35f89948013 0x19c48186e50dc2)))) (q (q (q (w 0x23429c88090a5a 0xa6c2d18047107e 0x13541db800f05ea 0x7425586d50b2a) (w 0x2a44016402f8676 0x3c56440438906 0x12ac36a802f008b 0xbd4007804513e6)) (q (w 0x1b5419d84d5076e 0x10c194402f8956 0x5b40c580790ffa 0x6dc01786f70126) (w 0xedc00485950bd6 0x1b5426a877d0d3a 0x12ac19d801d025a 0xbd400781a10252))) (q (q (w 0x69c085402f800a 0x17ac0178005001e 0xbea021c005001e 0x5e412384bf0986) (w 0xc540f7802b0a66 0x3fc22f869d0b0e 0x1df402182df162e 0xae00282f50342)) (q (w 0x5e4534823d1575 0x117c2c3831503fa 0xbd416f865901fe 0x12402584e88087) (w 0x196c2ef80430262 0x140d0802b0ab6 0x1634229402b805e 0x6342ca80ff030a))))) (q (q (q (q (w 0x1fb43be85811176 0x3c01582dd09aa 0x964148402b800a 0xb3419c88bb062a) (w 0x158425385d88087 0x1c12022c17d168a 0x543ac8b611642 0x158c2ec84a3094e)) (q (w 0x35c0218045062a 0xac00980d5024a 0x4e01780050342 0x1400781a50601) (w 0x14007810b0026 0x69c38b4013805e 0x32015c8df0e96 0x14009800f0376))) (q (q (w 0x36002800f0bd6 0x5e432b83330db9 0x14cc15681fd0962 0x38418a818d0b0e) (w 0x196409280ff08be 0x684006852305be 0x4c00282f5001e 0x6d40d68724801b)) (q (w 0x1a340d28732805f 0x4d4291802f805e 0x3400985c9058e 0x270c48c87168087) (w 0x36009800d0086 0x27c0c0876d011d 0xc542ca814f0d3a 0x76436a819b165e)))) (q (q (q (w 0x7410987e90956 0x3c08540138676 0x69c0d0800d0026 0x1400785eb000a) (w 0x3c2f540138012 0x1e42d181d08087 0x10441e48b0f101e 0x1b14082846f02d2)) (q (w 0xf6c04c8ae3058a 0x6ec37c8835105a 0x159418a8043036e 0x84c3f4817703b2) (w 0x4c015833b003a 0xbd400781a10012 0x1400680b5076e 0x1be40d5868c8013))) (q (q (w 0x12241e3896d13ba 0x964156845b04b6 0x6342c3857b1156 0x684163802f01fe) (w 0x148c09a80b50b92 0xb542ae86590a7e 0x242ac823d05be 0x2d12009c005001a)) (q (w 0x11f426181630fae 0x3fc2c3857b04b2 0x14fc16f8523016a 0xbe2ac823d0cb2) (w 0x3c18081a50215 0x24009802f0a46 0x160d08005001a 0x112c53580099586)))))) (q (q (q (q (q (w 0x6b4268400d800a 0x22a2009c00d000a 0x4a40098753001e 0x277459e40138062) (w 0x140d68b52805f 0x4c569800d0026 0x6cc39940138252 0x14fc2c386eb0df2)) (q (w 0x40c0a68075004e 0x4d438382df0342 0x20d2013c013001a 0x20dc2cf8043850a) (w 0x1cea022c00d000a 0x6d400280ff12c6 0xa144fd8738808f 0x12602281b5000a))) (q (q (w 0x6a044cabf0dfd 0x1ac29f82d5067e 0x5a00dc2df029a 0x6c01789c51222) (w 0xa14024818d0112 0x1140de8047029a 0x3416f80050342 0x2a82006c0270026)) (q (w 0x62c0bc4013800a 0x225a00bc0930636 0x6ec31d401b8082 0x9e00680090086) (w 0x106c21083250691 0x24c0118a4b081e 0xf52011c0ad020a 0x8c598869d088e)))) (q (q (q (w 0x4b4097820b04ea 0x8e19b82d3015a 0x2cc200bc105002d 0x277c18a8017050a) (w 0x69c39040178046 0x169c3aa40238ea6 0x69c007874f000a 0x68401380170046)) (q (w 0x8a017c00d0012 0x5c0178723071a 0x140068009004e 0x189c38d40178342) (w 0x240068721001e 0x1bdc2d686fc804f 0x9c0db86ff001e 0x1c8a00bc009002e))) (q (q (w 0x15c43fa402f871a 0xb543c0833103de 0x1044e389fe8083 0x69c142875310b2) (w 0x140048017004e 0x1ce40d787208013 0x1060d789fa802f 0x102021c0050012)) (q (w 0x10c5504041800a 0xba021c00d000a 0x240218017000a 0x3c528402f801a) (w 0x5c01781af0e76 0x3400280090086 0x7e402080168013 0x5c009800d0012))))) (q (q (q (q (w 0x4e006800903f2 0x1bfa017ca9f0f09 0x11ba020c7010b3e 0x10e2ed878d02ce) (w 0xc54237801b0fe9 0x10c4a8809b14b2 0x109416d86c10d26 0x644349817e8037)) (q (w 0x26415484b50cf2 0x109419b8331062a 0x11bc598801a8087 0x26c4a8401b8086) (w 0xc5436580ad1496 0x12041df4045884a 0x254436080af1662 0x11e21284850d26))) (q (q (w 0x1260a780f902f9 0x10c02280470036 0xb340cc401b8dfe 0x28c0164043833a) (w 0x6a022c3370662 0x7e400281a11586 0x9c0db80130012 0x240fc8005005e)) (q (w 0x64c4fb80cc8037 0x1d64022802d0312 0x131c490831d0136 0x120c21a84290efa) (w 0x142f180130342 0xb600d800903f2 0x54c25280a90085 0x106c1a4831d0d3a)))) (q (q (q (w 0x16dc21d8435005a 0x4c0d084830852 0x240fc801b0bc6 0x7e4229402d800a) (w 0xb60168009001a 0x32422880790751 0x10d4021814f02de 0xbe21084a9015e)) (q (w 0x53c0c9826f0749 0x26c46a859502f6 0xbc192831d098e 0x68401684211242) (w 0x6c2f1877d0026 0x104002800903f2 0x6dc00481f9000a 0x145a94013804e))) (q (q (w 0x240fc8013106a 0xeea009c0270376 0x4c0118027034e 0x14006800903f2) (w 0x261a887d4800b 0x2ce2006c9f50a35 0xeda009c6b5001e 0x107c1ce401b8a4e)) (q (w 0xb60e088d4804f 0x166a017c5df0d59 0x140c134404180ea 0x11629782b68087) (w 0x82023c00f0cad 0x12b417e4021869e 0x226075891680d7 0x212045c4650621))))))) (q (q (q (q (q (q (w 0x100409d40858a0a 0x27e0e0816a811b 0x275a050c4ff072d 0xeda052c2c71192) (w 0xa941db40b58a4a 0x35e15383b681ab 0xeda070c1f1076d 0x147c1db40f7830a)) (q (w 0x42e28983b681ff 0xeda097c519076d 0xb941db41318a3a 0x58e15583b68277) (w 0xeda0b3c2a1076d 0x21c1db40818102 0x1ee03d83b6810f 0xeda03bc077076d))) (q (q (w 0x1cc1db406d80da 0x5a60fa83b680e7 0xeda0b5c2e3076d 0x82c1db416d85ba) (w 0x5f610883b682df 0xeda0bfc20f076d 0x1fc1db418583ee 0x62610683b680ff)) (q (w 0xeda0c5c22b076d 0x8c41db41918452 0x66611683b68327 0x8620cec21b042d) (w 0x86c0ff41af8436 0x74610d82ae8367 0x27b20ecc21b05e1 0x150c2da41e588ca)))) (q (q (q (w 0x7c637786c883df 0x1fd20cec27d0339 0x2892009cb0d0026 0x13820fac17f025e) (w 0x1a742ad850f06aa 0x2f427641f78d22 0x223c075835b0922 0x4bc0fb40bd8d42)) (q (w 0x27d42e541f78d3a 0x12f41e986c910da 0x27620fcc6d10d36 0x6ec50141fd839e) (w 0x5ac043822e83ff 0x8360c480128417 0x1ce4072830f0221 0x91a088c721109a))) (q (q (w 0x4420b3c0d702ce 0x44639c87f308ee 0x6ba107c5a3104d 0xf406641af8152) (w 0x7c0f5403d81a2 0x4ac0928012803f 0x7ae0078644819b 0x40e08181690521)) (q (w 0x53c0a888dd0025 0x2af20a8c19b033e 0x4bc0c9416983d6 0x7841d041eb82fe) (w 0x78629e853b1606 0x8462be85830ba5 0x84e0bf810b09c9 0x62a0c4c18905ad))))) (q (q (q (q (w 0x14a20c5c2d305ee 0x35c2c742178616 0x1e2a07fc0ff0a8e 0x65c18e42198a1a) (w 0x2c009419782e6 0x6ba005c0150022 0x1ec0094011815a 0x974119401580e2)) (q (w 0xcec58c407184ae 0x5a60b4881c835f 0x242c10dca210741 0x8ae255893c8453) (w 0x33c04d80ab0639 0x103c18e40ab807a 0x1902055c0ab0836 0x8aa02fc29700be))) (q (q (w 0x2bac005422b838e 0x2a116c5df0806 0xfbc5304231815e 0x1f407a820c8467) (w 0xcec094814d05b2 0x1f60df808702d6 0x71453a83db0015 0x26c05782b0841b)) (q (w 0x2be0e480d1019e 0x2be448781330af1 0xc0417389cc8267 0xbdc0c842578b66) (w 0x5fc16d425985a2 0x5ac222871484d3 0x1394277804b05ae 0x2ae4060817f0216)))) (q (q (q (w 0x9be2d187fd104e 0x1b241378521103d 0xd8c3fe88271572 0x2534169426f8b46) (w 0x5ac105819304a2 0x21e0bf8131010e 0x30413785b31566 0x7dc09682da8327)) (q (w 0x2acc098817f1422 0x6140d3831f0e92 0x15b426b834d16d6 0x10cc4b983570a6e) (w 0x17fc45f864d0dca 0x16d415d8643115a 0x17242d9830b088a 0x3ac06081310b46))) (q (q (w 0x207c27c81e68417 0x209c0c987150416 0x138a0c9c5a304de 0x59c0f5420b82fe) (w 0xb4c0928333002a 0x59e0bf816b05ae 0xd8a0f5c17f144d 0x64e060819303ea)) (q (w 0x7de039807f03ed 0x70404c80d501a1 0xa440398b6c84df 0xcec07b818b045e) (w 0x21c16b82d31176 0x1ce098816d02fe 0x1ff42d782bd0d91 0x5b417a8073103e)))))) (q (q (q (q (q (w 0x168c0c980c10cb2 0x1ce2d1882706c6 0x16cc03981f51565 0x11c410d40738182) (w 0x280c19184570932 0x14144608a6f0eea 0x2d72043c1ad07f6 0x12c16b407380e6)) (q (w 0x5fc08584e509de 0xaec481801e8217 0x1ef4582861f0572 0x141418581a7049e) (w 0x21b436985ff0caa 0xaea00fcab90d92 0x86e58281938f9a 0xae0c1802b02a9))) (q (q (w 0x295a0aac1a706bd 0xdf41ca422f8396 0x207202cc3ed00b2 0x141c2da85a30a86) (w 0x164442424f80e6 0x2c14099853d0326 0x2dac0f4832b0646 0x17fc43686670d7e)) (q (w 0x1b44367832f0caa 0x141c2da86d30d92 0xc2c14d88230fba 0x16603985a3049e) (w 0xfa414f83af015d 0x141c2d98aad1552 0x36c0c08253126e 0xc9415880a303ae)))) (q (q (q (w 0x141c2da86cf0d7e 0x1ff40cd814f1412 0xcec0cf80b1165e 0x4a406088b90186) (w 0x93c25581c70cb2 0x1cc2d180590e92 0x4a412781c70eda 0x168c02c87490676)) (q (w 0x16cc559824f0892 0x1640f3871480b3 0x83c03985070b46 0x8cc231854080b3) (w 0xc3458240af959a 0x69c50689ef0696 0x18e411040b18536 0xb4c09582030566))) (q (q (w 0x18820c9c2df05aa 0x16f402a81ed0476 0x41c2b982250442 0xc3411b827304da) (w 0x88c179829b0162 0xbfc18f81930e2a 0x223c35f89ef0696 0x1b3c32a86190c5e)) (q (w 0x17242da86d30d92 0xa6c41187dd0a0e 0x1cc2d187c3000a 0x16610785a500b2) (w 0x4a058c4711415 0x9440bc8b0f029e 0x32413c81d104a6 0x1645ae410781a2))))) (q (q (q (q (w 0x6b4236868880b3 0x1a220e3c1690616 0x76c44141e78616 0x20c10680cb0b86) (w 0x1d243fe881f0252 0x16437b87150e62 0x168c482846d0616 0x13ac285850106c6)) (q (w 0x79c0d081bd03de 0xc7c23688cf01b6 0x71c18580731172 0x79457741c782d2) (w 0x18dc4e583c115ce 0xc34447886d0d36 0x16d450186c90da2 0x188c52241e7835a))) (q (q (w 0xf4c11b846b04da 0x290c264830d0782 0x7fc0dd8223142e 0x18bc30c88230066) (w 0x272c368869b0da6 0x1b244368a29111e 0xa1a019c46d0b6a 0x168c41181e70a02)) (q (w 0x1c520f3c3230656 0x168c01987490a46 0xee402c856b0b92 0x1c62019c07303ce) (w 0x7a617a874d0a46 0x14040f485a30001 0x1cc0f383b90066 0xd2000c0d9038e)))) (q (q (q (w 0x78c47b822704da 0x62d280008067 0x170c2e084750089 0xd344d085c2806b) (w 0x1b2443686d30caa 0x1642b5803481b3 0xc8c2da86c910da 0x283438a40358656)) (q (w 0xbfc18583410326 0xc7c58280350327 0x18bc30c85a30fba 0xd603985b50da6) (w 0xbbc20c82e701b1 0x3663a484ab045a 0x168c18f85b5006a 0xd600080590bbe))) (q (q (w 0x64e3ee831f0325 0x23dc01982070435 0x18940c9834d000a 0x1f743e18823160a) (w 0x186431785ff01b2 0xc7c2da86d30caa 0xd403980590bbe 0x42d188230f86)) (q (w 0xd62ef8ac48067 0x312019c5a50065 0x16403984f7006a 0x26c06d858881b3) (w 0xa7c0618307090a 0x19240d081a5000a 0x19542ff830d069a 0x1d2426680730b66))))))))) (q (q (q (q (q (q (q (q (w 0x9242ef86470956 0x42d180d90066 0x30e32c8059063e 0x1d24255888109bd) (w 0x1b4c06183b9064e 0x36401982490b6a 0xc7c00085a30bbe 0x672000c0590cb2)) (q (w 0x278a019cae9009a 0xc2c36340c3800a 0x64c06183b88327 0x2072061c5a50002) (w 0xd1432685a305da 0x3ea000c0010616 0x30c280800105ea 0xcc3e3400180e6))) (q (q (w 0x1cc27b80c48067 0x9c59b41938186 0x156c32d80330ffa 0x142c27586590326) (w 0x1642ef80730a02 0x406185a301b2 0x1142df40018b4a 0x11b44368a5f1452)) (q (w 0x2bd400284048067 0x1dbc515866b0772 0xcc34d8a2905da 0x16d436486d110da) (w 0x11b414c828d0526 0x15ac03985a31046 0x20742d2800100b2 0x11b446840338b46)))) (q (q (q (w 0x4019821d05ea 0xcc28080fb00e6 0x282019c16900e6 0x1dbc1ad88a300a2) (w 0x95c57c8a6d03fa 0x143429b8263103e 0x10341c1858b0ffa 0x21b433380c10ab6)) (q (w 0xa2c2da86c90da2 0x208c149828d0bbe 0xa7c21285a30fba 0x403982990b66) (w 0x312050c0590066 0x28427584f70706 0x16cc14c829f084a 0x4145805900e6))) (q (q (w 0x1d400940018066 0xa8c054814f01a2 0x1e340cd80a3083a 0x4a410683e3033e) (w 0x4a410640338382 0x286191838880e7 0x62d180011019 0x177c32d82190015)) (q (w 0x1dc34e40c38ab6 0x155c114406d80da 0x291c23981f880ef 0x6d4368869b061e) (w 0x3664818234818b 0x49a0c9c05d0dad 0x28ac501834b0656 0x155c4ad83a10c6a))))) (q (q (q (q (w 0x1b4c32a850b03ca 0x261c368869b0cda 0x2c4119890a833b 0x8ba058c1e50536) (w 0x5fc27341a58202 0x2abc11880ce838f 0x79e0b180cf8382 0x5420f4c17f1111)) (q (w 0x19640498099066a 0x1dfc0f386fe82a3 0xec451841e7946e 0x43c21b811483db) (w 0x1a6c4ad866f03da 0x1de432786530c26 0x782087c1bb0616 0xf6401c8ad101ba))) (q (q (w 0x24d4491813f0af2 0x238431486130d7e 0x19343278651115a 0xfec31e89ef0c1a) (w 0x19c18585090536 0x17432040398376 0xfac24c86190eca 0x6ec05088a30d3e)) (q (w 0x17608783230656 0x2a050c977027d 0x2b62087c40f0836 0x4a08ac85510de) (w 0x73c1ee80ab0126 0x26c00540ab80da 0x73c39480ab01a2 0x17c09f40ab80da)))) (q (q (q (w 0x18441a3834d0272 0x206202fc2c90c9a 0x2f430841e195b2 0x1a6c05741ed827e) (w 0x151420e8948815f 0x18ac332859883df 0x121c23f800a83f3 0x80e33c86f283fb)) (q (w 0x1a7c25c81490979 0x185c30c886d0ca6 0x81e09f81498c22 0xc52106c659048d) (w 0x196445d42198cb2 0x87632c823e8437 0x2cba110c6590ac9 0x19643c642238cb2))) (q (q (w 0x8a632c82f6844f 0xa8a117c6590c8d 0x196404f42318cb2 0x8d632c85d0813f) (w 0x9620b3c65902cd 0x19640c5423b8cb2 0x8fe32c849a8317 0x832019c6590065)) (q (w 0xcec01942478ac6 0x93e48288128493 0x461678011033d 0x28e051854b079d) (w 0x123424b8a010ea5 0xe845a8897884af 0x8da12cca8f06f6 0xd34135829701b2)))))) (q (q (q (q (q (w 0x19542ff886d0ef2 0x1a7c34a81170226 0x95c54784bb04b2 0x21343f984650072) (w 0xfec16388290b92 0x6ec1858855031e 0x29ac42a880912de 0x12cc2f48ab30376)) (q (w 0x20a201cc7210616 0x105c1ef40d984ae 0x704379869d04c2 0x25042db81950412) (w 0x23c43268076831f 0x211203bc5390376 0x1dc1f7897b07ae 0x2d2203bc5390376))) (q (q (w 0x12ec4bd869f006e 0x15bc39f40378376 0x22c1d08b51006e 0x95e18581bb12f2) (w 0xdc34f80691691 0x1dc12b83ef0466 0x39c06e818f0ea6 0x21343f9897901b6)) (q (w 0x22c437838f108e 0x20642cb883f0a72 0x23437f81bb120a 0xde42a88290616) (w 0x1d4c104804f031d 0x23437f8037022e 0x11c4239873901b2 0x17a45598a6b08c2)))) (q (q (q (w 0x241440c830b0966 0xe442a88290e42 0x16dc2984037908e 0x1ce43f1828b0ea6) (w 0x195421e869b069a 0x100437286e30dfe 0xdc44f85c707d2 0xe42cb883f0a72)) (q (w 0x215418589051032 0x2acc39081bb1052 0xf9c423403787ce 0xa7405586fe8073) (w 0x14e439f88550516 0x25042cb883f10de 0x25e407187390b6e 0x2cc41ef86f2809f))) (q (q (w 0x153410e82270ac2 0x20fc43780ab01aa 0x250437f810f0b2e 0x5c0db84830b6e) (w 0x12ac55988550e42 0x13c01b883514d6 0x20d43908a6b10aa 0x13e1858ab3006e)) (q (w 0x17a034c30b156d 0x2d24372405f8616 0x11e433785c700ae 0x28d43268b1c80af) (w 0x15c1fa835911e2 0x165c41f88f50a72 0x127424f805f01ba 0x8c034842b006e))))) (q (q (q (q (w 0x13c3a987f3109a 0x1c8442a830b1012 0x2b7432540579052 0x165c41f85390e7e) (w 0x2a3c07380dd0bde 0x1d4c011805712f2 0x20a442687f3009e 0x211c185872110aa)) (q (w 0x21bc134404f9012 0x1d4c19d8597107e 0x20a4027810d022e 0x2acc3908a6b10aa) (w 0xdc41a843b108e 0x45c014404f87ce 0x10240cd40299052 0x114a02bc10d023a))) (q (q (w 0x159c4b8405f809e 0x90403c80930192 0x6dc03586ff004e 0x16c43e889790676) (w 0x70c255830b01d6 0x20a448484770e72 0x6145984069906a 0x9bc1cc822709ae)) (q (w 0x144437f82130efe 0xdac0fd81d080d7 0x66c0ab8b310a62 0x1ac1ae89e90de6) (w 0x14440e988cd0a6e 0x11dc39c8461107e 0x8240ca833b1212 0x3ac4bc81b70dfe)))) (q (q (q (w 0x20a42d887d10616 0x10e41e984a080d7 0xe7c14583790aea 0x155409683570a62) (w 0x89c219868b0d76 0x9bc2fe82c9043a 0x21bc29c81310efe 0x6dc37f842100d6)) (q (w 0x1a42d887d112f2 0x172442a884d0fe6 0xc2c233847501d6 0x1ce40e184ab0306) (w 0x20d4414890908ee 0x4740d787d080d3 0xdac051406b821a 0x2a4c106869d0de6))) (q (q (w 0x1de28881d31422 0x81437f826f044d 0x20fc437853903ee 0x54c013806b00ee) (w 0x15c1f187d1029e 0x17c034810d023a 0x172442a84ab0386 0x118401b883514d6)) (q (w 0x1c8448484770e72 0x9e414804f1032 0x9c3a98023042d 0x1c84414804f1032) (w 0xe040ee87e0804f 0x2c0c21c85e70086 0x1854456886b0c56 0x78c03386110c1e))))))) (q (q (q (q (q (q (w 0x68c1898978806f 0x2aca021c11701c6 0x290442c855b0416 0x13e01c8027025e) (w 0x6ec0718473040d 0x13419d838a80af 0x2acc520885913e2 0x6ec144883f004e)) (q (w 0xe4414830b109a 0x1c8441a8809009e 0xa4c02e404d8fe6 0xcb42f9851b07e6) (w 0x1343a98117092e 0x20d40dd804f0616 0x2024414884d0fe6 0xe9c308404d8e42))) (q (q (w 0xa6014875280bb 0x177c19d82ef0459 0x1a6122845280bf 0x156c32d890d09cd) (w 0x16b4423812f02fe 0x16c43e8822f01ae 0x20a42d488590bbe 0x1ae246804d004e)) (q (w 0x5c0718b150dd1 0x1c8418588290e72 0x9c52088590bbe 0x17c5594077809a) (w 0x290442c80770157 0x1de246804d004e 0x38c58589a703c1 0x2284308888f00ce)))) (q (q (q (w 0x1c843a9880900d6 0x1c8206cc82900ee 0xa603b80230052 0x1bfc14c89e50685) (w 0x3ac40c848303e6 0x194c06c87390052 0x228442c86170bbe 0x1dc3a980230b52)) (q (w 0x9c414848d00d6 0xc2c02687211012 0x38c02e813e8053 0x1763908739002e) (w 0x2164035c4ab0155 0x17402680271482 0x4bc0e387d080bb 0xde41bf88470b62))) (q (q (w 0x45c2d4886510b2 0x20a402e87530046 0xa43908809004e 0xdc4f8883e80ef) (w 0x21941bc837f108e 0x8c08b88a10b62 0x290442c805d0ea6 0x9c414884d00ee)) (q (w 0xa601487211012 0xcec1ed847b08a5 0x1f4408681c90fde 0x10c58a89790ea6) (w 0x20a439c801701c6 0x1c840148af10616 0x1340138a4110b2 0x2abc2af8068806f))))) (q (q (q (q (w 0x21642ef8037039e 0x19c21281631482 0x134014805115e2 0xa601387211012) (w 0x22e401bc43b1031 0x1ce40148495106a 0xef450e404d9052 0x193446382150176)) (q (w 0x26142fc861b0d36 0xc24247849300ae 0x26a401b405781c6 0xa409f8611111e) (w 0x175201bc72101c6 0x97403881990596 0x8bc00d80d71512 0x1034516405d8bbe))) (q (q (w 0x17403086ff0552 0x1f44117803700a2 0xc240148829162a 0x9c2ef872101c6) (w 0x216402b8835006f 0x1fcc39c8017009a 0x9c2b58829109a 0x1234014838f0e42)) (q (w 0x3c444e87b4809b 0x8c202bc05b0bde 0x1bfc0e0853107c6 0x43408d811300ae) (w 0x16dc257813f0272 0x21343f98b150fa2 0x28dc0dd830b091a 0x1c8448288191282)))) (q (q (q (w 0x1d4c0268a4110b2 0x9c0148829092e 0xe8423883f880af 0x2c0c5a0834c80b7) (w 0x524456865308e2 0x19e18586110c2e 0x19c09e810d1119 0x13c0ec81e31566)) (q (w 0x123c0dd884d0fe6 0x1d4c52088590926 0x165c41f8829092e 0x19e39089051032) (w 0x14e0298b5100b5 0xe84326847111d1 0x1541458b51069a 0x14c37f81e7019e))) (q (q (w 0x28dc02b806700a2 0x20642cb8941107e 0x124c24b89050ea6 0x21343f981bb091e) (w 0x13418587211052 0x290442c80270052 0x1bcc0ab878280a7 0xeb4059807f0d26)) (q (w 0x6c02e80ff01ae 0x6e2ef822f083e 0x15618580a10e41 0x2240e784610fb1) (w 0x1d4c03081170dfe 0x1543e8805f0036 0x1c84075830b162a 0x14c41a843b1032)))))) (q (q (q (q (q (w 0x12340268a4110b2 0x6e41480270052 0x107c0d08459098d 0x20d421d88190bbe) (w 0x1234520885900a6 0x6c39080270052 0x6c44e8a468037 0x1c8439c80e30612)) (q (w 0x29ac2558036809b 0x1c8441480430ea6 0x13441a80170e72 0x193405d84ba806f) (w 0xaec32188ad0d36 0xa401381e70a2a 0x241440c8a6b1282 0x25e408b8753006e))) (q (q (w 0x20a4185801b0376 0x76444640438e42 0x45c3a98a6b0086 0x2c544bc87d1021a) (w 0xc2c39088290376 0x1362db80128087 0x1ac3a980231115 0xdc39080271052)) (q (w 0x29ac02188350616 0x14414580ce8047 0x1622021c67b0ff2 0x14c4154865f133a) (w 0x70402187d10b6e 0xdc4a08a3701b6 0x244c23081d914d6 0x165c41f804f03c6)))) (q (q (q (w 0xa401180eb1032 0xc2c414801b004e 0x1fe2013c7210376 0x78c01386ff0532) (w 0x20642cb883f009e 0x6ec185802301d6 0x1bbc34540278e42 0xdc1e88866806f)) (q (w 0x92c1d084dd0976 0x13c4898471004a 0x6ec28d80270ea6 0x6c414884d0fe6) (w 0x3ac40c8597107e 0x6e18587210046 0x206400d843b1069 0x1c84014802301d6))) (q (q (w 0x8e3b0814c8037 0x48a00ac0150299 0x692012c25f0cfe 0x91c2ec40278b56) (w 0x6fc2db80148053 0x56080816b0252 0xde20388950c7d 0x7f2021c0751319)) (q (w 0x2abc101404f8916 0x40442b85890552 0x13e259804f0036 0x1bcc056815f0419) (w 0x714141819f0336 0x22240bf8a2c80a7 0x11a202ac12902d6 0xa6c32886bf126e))))) (q (q (q (q (w 0x25c202bc1b513de 0x14c04b841d0502 0xcec09481c5045e 0x15fc4aa405380ea) (w 0x584068805b8212 0x14c11e82a9012a 0x7140cd800700ea 0x992003c33b0252)) (q (w 0x2742a487770366 0x83411886f30022 0x56c0ae888d0fd2 0x2b405480070026) (w 0x7141ed819f0336 0xc5c23986b70dfe 0xcec0b2805710aa 0xc2455980550252))) (q (q (w 0x20a4404801b14d6 0x1c2468a3a800f 0x23d2003c309036a 0x215440484f30216) (w 0x14e24b83188023 0x1d4a02bc1671499 0x1e414800700a6 0x5ec2c482531295)) (q (w 0x6fc0808487004e 0x31c01140278136 0x4040b581cb0102 0x281c40c86ff08c2) (w 0x42c41f82770ed2 0x1a6435f83e7108e 0x1543a981ad14fa 0x6c559816b0616)))) (q (q (q (w 0x1ce4259882914d6 0x202442a83fb000e 0xcec58d84688047 0x125c32887530d7e) (w 0x202430689ef091a 0x10c01340538536 0x2062013c01b0b6e 0x17542468027096e)) (q (w 0xcec094807307b6 0x6f40d686ff0ea6 0xc2c55980530342 0x21541fd80230bd2) (w 0x20a44048a6b0036 0x8e00387390966 0x13a013c0f11485 0x68400d80750126))) (q (q (w 0x6b43a981bd0dfe 0x14e00387390046 0x2acc53580570045 0x2fa02ac8290036) (w 0x19440cf8609014e 0xa6401b863f091a 0x13a01bc06507fa 0x1bfc03980430136)) (q (w 0xcec09485b7006e 0xc2c404801b037e 0x1c39c80231566 0x11201bc05514d6) (w 0x1b9c0ee85c1051a 0x17fc4368557069a 0xc2c34f86950caa 0x1b9c0ee83c2808b)))))))) (q (q (q (q (q (q (w 0x18d4456886d0d62 0x11426984410c9a 0x125c28d891308e2 0x15401b87530616) (w 0x20a4404884d0fe6 0x6a01bc0230ad6 0x2d32022ca6b00ae 0x9243a9404f8616)) (q (w 0x1bfc027848d092e 0x11b418580550d6e 0x29ac00d80371032 0x1c39c88291012) (w 0x13201bcab30046 0x107404d827f00a6 0x1d4c535833b00e6 0x1c39c8ab3035a))) (q (q (w 0xdc0de86ff0046 0x1e259844f0036 0x1d4c19d85e90ba9 0x20a4259848d092e) (w 0x6a011ca6b1566 0x29ca01bc0070886 0xd9c083404d836a 0x1cc04d8417005a)) (q (w 0x20fc06d86ff0106 0x6fc43785f1011a 0x264c3a9833b00fa 0x11b4185804d0e72) (w 0x215401180371032 0x2acc0038a6b0036 0xb60228ab28047 0x136a022c8290046)))) (q (q (q (w 0x1bfc31f864d0dde 0x123424784930066 0x8c003838f0036 0x22e439c830b08da) (w 0x20a401b8819008a 0xce5598a6b0676 0x76c0f180cb107d 0x1cc067821111a2)) (q (w 0x13c0de86ff0106 0x6fc53a8a370066 0x1c00d833b0252 0x36c0118a6b1566) (w 0x22e439c846d0be2 0x1e01b8819008a 0x206400388af0ea5 0x2062003c829006e))) (q (q (w 0x6c0038835087e 0x8aa019c8b90047 0xde0b5812903d2 0x5ac0a6818915a9) (w 0x193c1bf88e2808b 0xc7c0bf8999108e 0xb5416b81ab07fe 0x11402880810dfe)) (q (w 0x734414830b02d6 0x202400d8007106a 0x42c51640459566 0x3842c4404d9052) (w 0x118437f80410126 0x14e434086bb0ad2 0x13441f83730fce 0x1143b0876701fa))))) (q (q (q (q (w 0x29ac00880370ea6 0xc2c0198739039a 0x20d440480230856 0x6c559816b000e) (w 0x1c41a844910aa 0x46414802d0036 0x7e2011c819022a 0x238444d402d9652)) (q (w 0x2ab405186bd06ae 0x25c43b685550de6 0x1bfc57d83ff098a 0xcec0bb84ab0a12) (w 0x9412980d08067 0xcc394804302a2 0x12ac0cd814f02ee 0x96094833b039a))) (q (q (w 0x9419284c302e5 0xcec255893d10aa 0x24f45488223039a 0x20fc0e681290956) (w 0x202445c873910de 0x2acc003883514d6 0x4401188550036 0xffc2138648804b)) (q (w 0xb2019c50900ca 0xffc32486510d7e 0xb614d850900ca 0xde56a814706d9) (w 0x26c37981590051 0x1d4c01686ff0b12 0x73442a830b004a 0x22e439c801b14d6)))) (q (q (q (w 0x8c00388350022 0xf405b40299012 0x1754262804192da 0x8e404c818104a6) (w 0x73401b82c10052 0x1d4c01c802d0dfe 0x22e439c830b004a 0x8c5598a6b0036)) (q (w 0x1c41a880910aa 0x28fc11240298022 0xde1ee80510296 0x2ab2020c0990081) (w 0x1041f484c51376 0x28540c08229006e 0x194445686290d7e 0x1a3c04c864d0c9e))) (q (q (w 0xa418f821b0672 0x1bfc14d81cd0a12 0x943a98039005a 0x6c45c87390616) (w 0x21540118ab314d6 0x4400388351012 0x90c12980408053 0x3ca01bc1810b12)) (q (w 0x1d9c04d803701ea 0x157c25384a30982 0xe401686ff0052 0x21bc41f830b039a) (w 0x29ac40488b90e72 0x6c5598007106a 0x1d4c008802310aa 0x131401b4029804a)))))) (q (q (w 0x21cc17c85b90756 0x1bfc33f809302f6 0x20a4423837f0066 0x20d40e688550022) (w 0xce3a9801b000e 0x16241d5825316bd 0x19fc049824310e6 0x50c019802d0dfe)) (q (w 0x1d84092812b0282 0x1ce418581cd0052 0x20d453588091172 0x215400d8ab3000e) (w 0x943a980110046 0x4b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17114497145),(1,1823994134176776196),(2,12281348129),(3,136347495702581),(4,109959283499049),(5,14631420108),(6,1711421190822133792),(7,2040039),(8,136347495342120),(9,9798992004),(10,7859137221553789542440),(11,1116978479696379937),(13,136349643374645),(14,1040435979809448071),(15,299615645572504675338739245081),(16,262470492258846274375459053589),(17,1117024657036967989),(18,9150666045430208331829),(19,8032705744873831675594515201671200),(21,3568500385237318224431173835748942943757787161),(23,9408924968811891384480),(24,10268639318),(26,1148550411634614462),(27,36557989135362405100542407418712260661),(28,16644882552),(29,1585320400853270553),(30,7674638256168252833927),(35,1148544913606688958),(36,66497856775239681491230772),(44,140203840405625),(45,77077913317479368002822303),(47,77077913344508112122667165),(54,1080944184649654312),(56,8744801627218558124072),(57,631411082262931280449613537425),(61,84121834528808),(66,544741980111174542949620064273),(67,299615645572612772726657482783),(69,486442092177580064),(71,1013431426018943109),(72,277323052425788736680382013444),(79,631415917375805841116434145332),(82,1148519072331563158),(87,583971066908357633179257087531747725533209),(88,58492522465415955933984513990274048025),(90,136905372803112),(94,126034317179014572138733593),(96,1884281),(97,9408924972111030395086),(98,207264451936285),(102,100615582834820),(105,26296055177628833498177540),(106,97318390079528),(114,9150287705672744869909),(118,16711147606),(119,8458220411391628345058997580767284),(123,95118829191208),(124,86321663205428),(125,15301812324),(129,6936804518167793008680),(130,86321663090740),(135,123709689569425),(136,74959156884874426858741845),(140,3136216726102398369804),(147,224857241919534),(151,132506789404712),(152,128108608430120),(153,4237642502142462221483859180451749910788030508),(155,139653412798551),(157,136901614297128),(170,4464440851152578486292),(177,132503030603816),(179,9408924972107942797352),(180,1835104),(182,101717106917416),(183,100617059360808),(184,1261030437329993745),(186,454914145604149308),(190,127004801294376),(191,127005875298344),(195,106389051208803469509255191),(197,70124671235671302234996776),(198,1744948),(200,6789194543930004275240),(201,381136357675003503113859832507459961085977),(203,77380661375804778315612350),(206,299613529620278963557804277791),(216,36573585040478146920652820),(220,10330613552982870114321),(234,208912914194509),(235,25300475924),(239,46525129998359798907724407845826060313),(242,1585320401255530527),(245,9408924972109151002664),(246,2089338278756424830636102177161224),(247,72846230231471797868667025),(248,1697912588882845737),(250,1148550411634270248),(254,121510330744989),(255,4464580493529298894873),(256,508960089374687264),(263,16107118704),(266,1585320400517308441),(268,103915527053364),(269,140200551833772),(272,9408623198495705374772),(275,67102135271649454511538321),(281,12987016787981033013279),(282,5172611198900157805622016743637044),(283,311992928758686608703401328670),(285,472950223541218124266982146088),(287,1148519072331563174),(295,8486457093108999299097),(298,4169419070954866417681),(301,113260906135695),(311,62870525909568882736169000),(312,454914142919532576),(315,508962289740324937),(317,9187505485984052994132),(322,2039860),(327,435579043897361968613270922093486078681105),(328,846777896022474804),(330,175924880547857),(346,9408924968811823866001),(350,126037305605606505513033780),(351,3726625148993387438109),(352,1148544913472348350),(354,56825417196149820548546612),(356,27984830484),(367,101717107744820),(378,1876020),(384,16644276252),(400,116556286443604),(404,8412670108016457359385),(414,125732454690528032190963780),(425,1031444175731146949),(433,1491065),(434,55528357437472),(440,4464580493529433210905),(443,1026937276696404100),(450,8855464061864042479689),(451,693321382779867144933582512148),(456,1950111969126514713),(457,99135754523020228232028167),(461,1008922870535331865),(464,15053020595190753755202),(486,3579082729298824781846),(493,77076658808251026444042385),(496,1040470),(498,136904297857096),(504,1441205211233591313),(514,7140240110045289796707033200984080),(517,62569327476838052316414088),(522,26297272793355831954579476),(535,3726679198787596525600),(536,30528070440149266177794056),(552,62871558931741709610090631),(620,229254684647444),(657,1148518520964980788),(664,5030552625516973389041000359534712),(679,594282856124500891624589729940),(681,14610298719827592052777),(683,175925820129311),(687,9408956494009484279928),(708,66497266479428222669914165),(718,824246153117728854),(731,959367336615452819),(733,4169450599999676424224),(738,59379332587549),(742,391859900382437401),(743,55531042054173),(754,9445881484255355478041),(758,67102393472023290916814995),(759,1787965337157812228),(762,4169450599998401282077),(765,2213825479221123923988),(769,21542699068),(771,1153061708514443471),(773,16710811703),(777,3449113),(779,3514649),(780,3547417),(791,3547433),(793,1783483730447679532),(799,1441205211099373585),(810,3547457),(814,63140601692129605245771591876732272656),(818,3481929),(821,3318097),(825,17046683732),(826,10367538570177045381128),(832,508962289404780617),(839,1441214007326769193),(841,9150598491985956544632),(843,2892057),(845,3514721),(848,3416421),(855,262472607915901564626158215193),(863,3481969),(870,126454038454296),(875,2454434027395512070339127830323204),(879,4169450606599229636625),(887,1878056573977665577),(889,1117012568181407864),(903,548888),(939,17046683769),(944,9150409303414520447096),(947,8301958157964865118341),(955,9408924972111030239432),(957,62128581353504),(986,1585320400316006417),(1009,1585320401323089951),(1016,1121522761320939592),(1034,9408924972110761615519),(1053,1261055726500126740),(1057,25502244917),(1060,139653412601943),(1065,2150158270771006118244577354137631),(1078,3416445),(1079,62129185398825),(1080,486442092378947616),(1082,175925081907225),(1084,123705326764104),(1086,71334740861516989435453573),(1095,3416405),(1116,5704687645),(1132,4169419070954866450457),(1153,208914793406524),(1154,53332018634777),(1162,9445818464106941382829),(1163,3394583733124747935764),(1173,10330568516987066195975),(1174,186923486978116),(1175,486445941139210300),(1176,4464580493529298837521),(1181,436900846605959188),(1183,279807093712985204193264795680),(1184,1148538315798208669),(1193,31433842382079911780335633),(1194,1148548761561579679),(1196,1000352269719145432245032263712),(1198,2287612455515962130452),(1219,206716306792489),(1224,208914793406556),(1229,702645110525304853),(1233,508962288934756377),(1237,77380661411839072690700375),(1241,59243748473242993550229637),(1257,508962287256936480),(1267,1445708812404367385),(1268,72543150154257864512987270),(1269,123314603042287727034376258),(1271,1441214007192395808),(1273,1117018059497611305),(1278,17046642774),(1286,983009019136208714960300400665),(1289,10330505466592283009046),(1295,1153061708514517214),(1297,72845898136035275568423069),(1298,1148550411701772454),(1300,25502122043),(1301,1819512527466668073),(1302,136354877866071),(1303,50581494562847),(1307,9150670547930928717944),(1313,1585320401457291296),(1318,16644882519),(1324,72845455265533977341075596),(1329,1148550411634417862),(1330,12544240884268098854917),(1333,17047683192),(1349,39881302513753237893680934626924855430),(1353,1148545463832142025),(1358,2150175607069896720337864199553028),(1362,1148554809278128287),(1369,2031798),(1372,206716307120201),(1377,2080889),(1379,186923486978068),(1386,9150292209824074612856),(1387,14295007318),(1388,136353737015396),(1389,136904633532516),(1394,99135754568063921825587268),(1407,311995045965313444841175523358),(1426,131956831289431),(1430,15089819494548301324294),(1432,9150409306713055330424),(1437,15436529751),(1451,126458064986196),(1462,711652314142908550),(1464,1441184868859060241)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x65c18f86030d1d 0x118424284c30072 0x1ce41858855004a 0x20d453580111172) (w 0x2b62011c023000e 0x19439c83090862 0x9600882991012 0xe42ef84a7143d)) (q (w 0x29ac00388350046 0xafc01288188053 0x4401480c3107e 0x1ce44048007106a) (w 0x9601c802314d6 0x20fc29b850d0b09 0x10fc40c82bf0b8a 0x156c01286ff084a))) (q (q (w 0x1ce453585df0072 0x1c41a80110036 0x17a012c0231012 0x1ddc51640298956) (w 0x19414c8431107e 0xc2c40480111052 0x7345358023005e 0x6c0038835004a)) (q (w 0xaa412d823e8023 0x51c0a2803d0192 0x1bcc04d803715aa 0x4437f8425056a) (w 0xa400d81cd005e 0x2acc011802514d6 0x181a008c007106a 0x29ac2ef84850abe)))) (q (q (q (w 0x8c01280110d26 0x6c2248007106a 0x2c92003c007106a 0x1c52008c007001e) (w 0x3b4003401b8062 0x962c980068047 0x209a016c00f15b5 0x3c36640118022)) (q (w 0x16b400d402f8036 0xde30580068067 0x20bc40982771005 0x16b4127882e8073) (w 0x941cd8007001e 0x3c01c8ada807b 0xca01cc025000e 0x2d5a019c039007a))) (q (q (w 0x6c0128007001e 0x3c226871a8073 0xf400d80070b5a 0x207a019c0110066) (w 0x9440685911346 0xc600380310e2a 0x16c43e0859104f5 0x1060188025000e)) (q (w 0x1d3c59d8aa51091 0x1042d6800f0b9a 0x1060188033000e 0x16b4007844b0e35) (w 0x1c01980310082 0xc60198007088e 0x42016c02d000d 0x9440640118062))))) (q (q (q (q (w 0x294038858e804b 0x1bdc086842502c6 0x184402880630272 0x207c2f280bd03da) (w 0xdc3e1813b0b22 0x3c41080231056 0xe6c2f080b501d6 0x4400380250856)) (q (w 0x10ac003839b07ca 0x16441944011804a 0x1c012842b0022 0x94215839b07ca) (w 0x3c59d8011800e 0x164c5ab4023800e 0x960038011001e 0x1d3a018c5a90021))) (q (q (w 0x16b418580eb082a 0xf40078137154a 0x8c00880250062 0x245410d4011800e) (w 0x9600880388047 0xbe0038011005d 0x11b418581750059 0x4400d85ad004a)) (q (w 0x1c225802e804b 0x1fc2012c02502d2 0xbc0128007001e 0x1e008801b0b5a) (w 0x167c00340118b4a 0x9600387570037 0xb600380e30361 0x1152017c5a3000d)))) (q (q (q (w 0xc6003838f0b66 0x2ae2019c16f05a5 0x167201bc00703ae 0x9bc11385890126) (w 0x443e185b700da 0x12ac04286f7021e 0x250424181c301b6 0x2b5a01cc00700b2)) (q (w 0x266c01c803d90de 0x940038059006e 0x208c00f40258062 0x1d240aa801f800e) (w 0xc2c36b4031800e 0x1d2401880e7003e 0x1c3ee8823004a 0x1a00fc0070b46))) (q (q (w 0xbc38a801f041e 0x5fc512882a803f 0x208409780110f86 0x70408683da804b) (w 0x207c3988a130eee 0x2074377802d0376 0x20ac37b88150676 0x1864410838f0e92)) (q (w 0x1f0c185865516e2 0x261c36986c90022 0x1c00d801f004a 0xb40d38192805b) (w 0x1b2430c886d1086 0x9400489870da6 0x1c00f838f0616 0x168400385a30036)))))) (q (q (q (q (q (w 0x1c2d18715000e 0xc144818ad68013 0xdc457f86c910da 0x207c27c85b503fe) (w 0x20ac0f58597104e 0x1f0c18584b30736 0x208c41087fd0022 0x7e003801b0012)) (q (w 0x1a6c00682330041 0x1b24368886d0592 0x14e427c85b5125e 0x165c413881f0402) (w 0x7c1cd882b03d6 0x6ec48280110f86 0x208441187fd0616 0x6c00384b30012))) (q (q (w 0x46000881a801b 0x168400385a30019 0x4415400d800e 0x1ff440e843b003f) (w 0x24006802f0036 0x17b40094009800e 0x14040f885b4801b 0x860038597103e)) (q (w 0xc2c01080010ead 0x168c00d8009000e 0x260178715000e 0x1a010c00113f9) (w 0x4561402586c6 0x421f8008805b 0x5a4003801b1056 0x19ca017c0070b46)))) (q (q (q (w 0x1392018c00902ce 0x2201bc17d0096 0x543a440398886 0x1c3c1858385010e) (w 0x1c4138009026a 0x1f0c3fe842b0062 0x165c41180390036 0x169400385a3005e)) (q (w 0x304003802d000e 0x165c07d4015800e 0x1c4988014805f 0x6743fe40318616) (w 0x5400481350e1e 0xe60d68823000e 0x1cc0fe835303dd 0x20ac19d83db1282))) (q (q (w 0x1d2409481cb0036 0xc437b84430072 0x240128731104e 0x6c377881e8037) (w 0x1c00a85b50d92 0x5a400380210616 0x6c01e80148037 0x2421f80070042)) (q (w 0x16d200dc007005a 0x2409a870f018a 0x5a200dc01b000e 0xb4004801b087e) (w 0x2600385a3000e 0x1c0048501005d 0x1e003802d002a 0x1c1424009831a))))) (q (q (q (q (w 0x6e00382f4802b 0x8600381c10469 0x960d48617015d 0xb603780790025) (w 0x194c05886970055 0xa6c09a84b3004a 0x960dd846d0ef6 0xb12017c0070521)) (q (w 0x1c10c4031800e 0xf600385228073 0x34a020c0070441 0x1c0774043800e) (w 0x12e00380f8808b 0xaf2026c00705bd 0x1c082404f800e 0x14e003809e80a3))) (q (q (w 0x12024c0070091 0x1c0b64005800e 0x15e00380f680ab 0x4a003c0070205) (w 0x4440c405180a2 0x7e00f88288023 0x166030867502e1 0xd2a02ecb2d070d)) (q (w 0x77c50685570aa6 0xec0ea840480bf 0x184430c886d0d3e 0x18cc3358a0d00c7) (w 0xa4c146846d1456 0x11b451786af0532 0x7943da828e80cb 0x17c30c869f0076)))) (q (q (q (w 0x61c0dc4067852a 0x193c32986130d36 0x19e191846d00ce 0x49c015867d00c5) (w 0x1abc236834d061a 0x7941e9865c8057 0x21b434d803b0972 0x19c015864d0ca6)) (q (w 0xae23686af0656 0xc3443686bf0265 0x185419583230b7a 0x257448b85fb0c22) (w 0x28da01dc1171076 0x14202dc33b00b6 0x184402f404b8096 0x16a41f040518c9a))) (q (q (w 0x641e9809080bf 0x85425c824d0172 0x184434a8875027e 0x136408c89e70222) (w 0xc3c09a80e5002e 0x17c008873908ee 0x15419c8032802f 0x17c004801e8033)) (q (w 0x2031c5ad0067 0x1a033cac30012 0x154066807b0476 0x4c446c8808800f) (w 0x95437f40698e72 0x64409880d51012 0xbc5b6803f006e 0x1c840fa8855107e))))))) (q (q (q (q (q (q (w 0x1c19d80090642 0xb4c42c821b00ae 0x154423817f05ae 0x17c03180671566) (w 0xe4034402f8036 0x24190802f0316 0x86c02b80070e42 0x5fc42a82d705a6)) (q (w 0x2164423801903ea 0x2acc02a8067107e 0x5400d805f00c6 0x108c0168020800f) (w 0x1c14c89528033 0x2400a80108043 0x3c41c401180be 0x1c4f984fd09ea))) (q (q (w 0x168c00f400f8036 0xbe02f800910b2 0xde01883cb0091 0x26c01b8a590071) (w 0xde45318a4c806f 0xe6008846d079a 0xc3c001831f12b1 0x484021811f05aa)) (q (w 0x28a41b08039021a 0x1954447886d125a 0x1f8c49d869f0d2a 0x13401e8753092e) (w 0x441f87f3109a 0x44003846d000a 0xe42001c0090036 0x1f8c032869f0056)))) (q (q (q (w 0xae003801108da 0x18b42f7869b004d 0x894089811b01d2 0x8dc136802100b2) (w 0xa6431f83f10606 0x17c003801100c2 0x640e080368043 0x290c06f8a9c8033)) (q (w 0x1a6c5638a651256 0x193c329888f0c26 0x1bfc01080278c9a 0x2a4c00583b50032) (w 0x29342ad851712aa 0x9c416387f3109a 0x11b400280030e42 0x1d4c19d805b107e))) (q (q (w 0x2400380110002 0x132c10f40218036 0x290c34f862f10e2 0x8dc1368047091a) (w 0xb1c31f83f10606 0xa64030846d04e2 0x2a4c00580190dfe 0x211c2ad895509d6)) (q (w 0x16c19d802109e2 0x142b5802b0ea6 0x1c8400b884d0fe6 0x20fc41a8ab30006) (w 0xbc00088090066 0x2402f8011000e 0x2c1da80270036 0x211c2ad8a9312aa))))) (q (q (q (q (w 0xcec01084eb09e2 0x1c8400b802b0ea6 0x20fc426856b0006 0x202455980050fe6) (w 0x441a803308da 0x240038011005e 0x36c02240038036 0x125c3f1893b0d2a)) (q (w 0x20fc026803d0ea6 0x3c23680050002 0x2e004801b0022 0x102c4d983c913d1) (w 0x4c0bc805304a2 0xc40258531005a 0x99c020809908a2 0x1d4c0e082ff024e))) (q (q (w 0x1c8401280170b76 0x1bfc1f489eb0016 0x14e436f808b127e 0xc42a800f0536) (w 0x1441f87f3109a 0xcc23688091566 0x1c0178001106a 0xe00d80110012)) (q (w 0xf41d0805d0e41 0x1f8c5218753091e 0x199434a8ae50726 0x1a1c341888f0c32) (w 0xcc496846d085e 0x2acc00287f3109a 0x20fc281835b071e 0xbc00088350006)))) (q (q (q (w 0x6c00480070022 0xb040478a8a8007 0x8a005c4ab05fe 0x107c01a855b0a2e) (w 0x7c4048a4d0bbe 0xbc00080031566 0x2642009c05f0012 0x1a8443684cf085a)) (q (w 0x1440088539001e 0x3c002803b06ca 0x3e00880070536 0x1a006cb310019) (w 0x153c43e401793a6 0xbfc0058413090a 0x74025800d002e 0x12ac19d81c3149a))) (q (q (w 0x21e4390800f0ea6 0x20243f9883f109a 0x21545598005003e 0x17c004801b0002) (w 0xc0423b85f48017 0x4c42a85390016 0x441f8ab3000a 0x440038003005e)) (q (w 0x26aa005c01b0012 0x292006c0090002 0x12141bb87611446 0x342af84190ece) (w 0x177c1c78001009a 0x114c00d80090052 0x17c004801f071e 0x155c429834a801b)))))) (q (q (w 0x1d4c326833d13de 0x2134026803d009e 0x14281835b0fe6 0x441f85390536) (w 0x2400d8011000e 0x1a0423a846708a6 0xc559800d10aa 0xbc000883f071e)) (q (w 0x6c00480110016 0xc2e783008007 0xbc000883f0016 0x5400d80090022) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h32 h44 h58 h59 h62 h64 h107 h108 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4106,(R u1 Z10 1),(R u1 Z10 1)⟩,Z934,Z2031,Z3340⟩,⟨Z184,(R u85 Z1168 85),Z2366,Z3710⟩,⟨Z498,(R u32 Z1501 32),Z2662,Z3917⟩,⟨Z723,Z1774,Z2894,Z4012⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4126 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1011 u28 28),Z2055,Z3495⟩,⟨Z291,Z1215,Z2406,Z3776⟩,⟨Z530,(R u32 Z1554 32),Z2688,Z3937⟩,⟨Z777,(R u37 (R Z1888 u5 5) 37),(R u59 (R u57 Z3001 57) 59),Z4034⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4147,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1065 85),(R u108 Z2263 108),Z3568⟩,⟨Z379,(R (R Z1314 u28 28) u58 58),(R u108 Z2466 108),Z3830⟩,⟨(R u108 Z595 108),(R u32 Z1609 32),(R u62 Z2771 62),Z3964⟩,⟨Z805,(R u37 Z1911 37),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z4054⟩⟩,⟨⟨Z158,(R u85 Z1111 85),Z2329,Z3653⟩,⟨Z469,Z1424,(R (R Z2641 u113 113) u123 123),Z3877⟩,⟨(R Z669 u69 69),Z1732,Z2849,Z3992⟩,⟨Z897,(R u101 Z1996 101),Z3307,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4111,(R u65 Z22 65),(R u65 Z22 65)⟩,Z962,Z2043,Z3395⟩,⟨Z191,Z1180,(R Z2376 u126 126),Z3716⟩,⟨Z504,(R u32 Z1512 32),Z2666,Z3922⟩,⟨Z757,Z1801,Z2908,Z4018⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4130 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1036,Z2060,Z3510⟩,⟨Z331,Z1224,Z2417,Z3783⟩,⟨Z544,(R u32 Z1560 32),Z2693,Z3944⟩,⟨Z784,(R u101 Z1894 101),(R u59 (R u57 Z3011 57) 59),Z4039⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4153,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1076,(R u108 Z2267 108),Z3613⟩,⟨Z401,Z1358,Z2541,Z3859⟩,⟨(R u108 Z610 108),(R (R u32 Z1630 32) u64 64),Z2795,(R Z3971 u107 107)⟩,⟨Z812,(R u101 Z1936 101),Z3211,Z4058⟩⟩,⟨⟨Z164,(R u21 Z1130 21),(R u62 Z2339 62),Z3660⟩,⟨Z474,Z1434,(R (R Z2646 u113 113) u123 123),Z3895⟩,⟨Z697,Z1751,Z2856,(R Z3997 u107 107)⟩,⟨Z903,Z2011,(R (R Z3316 u96 96) u126 126),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4116,(R u65 Z27 65),(R u65 Z27 65)⟩,Z972,Z2047,Z3433⟩,⟨(R Z270 u5 5),(R u32 Z1191 32),Z2386,Z3756⟩,⟨Z515,(R u62 Z1518 62),Z2676,Z3928⟩,⟨Z764,(R Z1839 u44 44),(R u122 (R u121 Z2974 121) 122),(R Z4024 u107 107)⟩⟩,⟨⟨⟨Z88,Z4136,Z88,Z88⟩,Z1040,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3517⟩,⟨Z343,(R Z1232 u96 96),(R Z2430 u107 107),Z3816⟩,⟨(R Z560 u107 107),Z1591,(R u37 (R u21 Z2716 21) 37),(R Z3951 u107 107)⟩,⟨Z790,(R u101 Z1901 101),(R u59 (R u57 Z3015 57) 59),Z4043⟩⟩,⟨⟨⟨Z141,Z4160,Z141,Z141⟩,(R u85 Z1103 85),(R u108 (R Z2271 u107 107) 108),Z3617⟩,⟨Z405,Z1384,(R (R Z2563 u49 49) u58 58),Z3863⟩,⟨Z647,(R u37 (R u1 Z1672 1) 37),(R Z2803 u126 126),Z3977⟩,⟨Z821,(R u37 Z1959 37),(R (R Z3258 u123 123) u125 125),Z4062⟩⟩,⟨⟨Z175,(R u21 Z1143 21),(R u62 Z2343 62),Z3668⟩,⟨Z480,(R Z1446 u96 96),Z2651,Z3901⟩,⟨Z708,Z1758,(R Z2880 u64 64),Z4002⟩,⟨Z921,Z2020,Z3322,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4121,(R u1 Z36 1),(R u1 Z36 1)⟩,Z985,Z2051,Z3439⟩,⟨Z287,(R u32 Z1199 32),Z2391,Z3761⟩,⟨Z520,(R (R Z1548 u96 96) u126 126),Z2680,Z3932⟩,⟨Z772,(R u108 Z1846 108),(R u122 (R u121 Z2981 121) 122),Z4029⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4141,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1060 85),(R (R Z2192 u41 41) u44 44),Z3525⟩,⟨Z365,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R Z2458 u44 44) u64 64),Z3825⟩,⟨(R (R Z588 u28 28) u44 44),Z1597,(R u62 Z2764 62),Z3958⟩,⟨Z795,(R u37 Z1907 37),(R u122 Z3091 122),Z4047⟩⟩,⟨⟨⟨Z151,Z4166,Z151,Z151⟩,(R u85 Z1107 85),(R u101 Z2304 101),Z3632⟩,⟨(R (R Z455 u89 89) u105 105),(R Z1392 u123 123),Z2594,Z3873⟩,⟨Z654,Z1724,Z2832,Z3983⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1972 37),(R (R Z3263 u123 123) u125 125),Z4081⟩⟩,⟨⟨Z180,(R u85 Z1158 85),Z2351,Z3691⟩,⟨Z491,(R u85 Z1481 85),Z2658,Z3909⟩,⟨Z718,Z1765,(R Z2885 u64 64),Z4008⟩,⟨Z926,Z2026,Z3331,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4107,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z936,Z2033,Z3341⟩,⟨Z185,(R u85 Z1169 85),Z2368,Z3712⟩,⟨Z499,(R u62 (R u32 Z1504 32) 62),Z2663,Z3918⟩,⟨Z724,Z1787,Z2903,Z4015⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4127 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1013 u28 28),Z2056,Z3496⟩,⟨Z293,Z1218,Z2411,Z3778⟩,⟨Z539,(R u32 Z1556 32),Z2689,Z3939⟩,⟨Z778,(R u101 Z1889 101),(R u59 (R u57 Z3002 57) 59),Z4036⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4149,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1066 85),(R u108 Z2264 108),Z3569⟩,⟨Z392,Z1325,(R u108 Z2473 108),Z3832⟩,⟨(R u108 Z600 108),(R u32 (R Z1627 u28 28) 32),Z2776,Z3968⟩,⟨Z807,(R u37 Z1913 37),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R Z4055 u107 107)⟩⟩,⟨⟨Z159,(R u85 Z1112 85),Z2330,Z3654⟩,⟨Z471,Z1428,(R (R Z2642 u113 113) u123 123),Z3878⟩,⟨(R Z670 u69 69),Z1734,Z2850,Z3993⟩,⟨Z898,(R u101 Z1997 101),(R (R Z3312 u96 96) u126 126),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4113,(R u65 Z23 65),(R u65 Z23 65)⟩,Z967,Z2044,Z3399⟩,⟨Z192,Z1182,(R Z2379 u126 126),Z3718⟩,⟨Z507,(R u62 (R u32 Z1513 32) 62),Z2667,Z3923⟩,⟨Z761,(R Z1813 u107 107),Z2909,Z4021⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4132 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1037,Z2117,Z3512⟩,⟨Z333,Z1227,Z2418,Z3784⟩,⟨Z546,(R u32 Z1561 32),Z2698,Z3945⟩,⟨(R u32 Z785 32),(R u101 Z1895 101),(R u59 (R u57 Z3012 57) 59),(R Z4040 u107 107)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4155,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1078 21),(R u108 Z2268 108),Z3614⟩,⟨Z402,Z1372,Z2554,Z3860⟩,⟨(R u108 Z611 108),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2798,Z3972⟩,⟨Z814,(R u101 Z1940 101),Z3231,Z4059⟩⟩,⟨⟨Z172,(R u21 Z1131 21),Z2340,Z3661⟩,⟨Z475,Z1435,Z2647,Z3896⟩,⟨Z702,Z1754,Z2859,(R Z3998 u107 107)⟩,⟨Z906,Z2016,Z3317,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4117,(R u65 Z31 65),(R u65 Z31 65)⟩,Z980,Z2048,Z3434⟩,⟨Z284,(R u32 Z1193 32),Z2387,Z3758⟩,⟨Z516,(R u62 Z1519 62),Z2677,Z3929⟩,⟨Z765,(R Z1842 u44 44),(R u122 (R u121 Z2975 121) 122),Z4025⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4137,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1041,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3521⟩,⟨Z344,Z1288,Z2435,Z3817⟩,⟨(R Z562 u107 107),Z1592,(R u101 (R u85 Z2736 85) 101),Z3952⟩,⟨(R u32 Z791 32),(R u101 (R Z1904 u69 69) 101),Z3052,Z4044⟩⟩,⟨⟨⟨Z146,Z4161,Z146,Z146⟩,(R u85 Z1104 85),(R u108 (R Z2273 u107 107) 108),Z3618⟩,⟨(R u1 Z408 1),(R (R Z1389 u89 89) u123 123),(R (R Z2565 u49 49) u58 58),Z3864⟩,⟨Z648,(R u101 (R u65 Z1692 65) 101),(R Z2804 u126 126),Z3978⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1960 37),(R (R Z3259 u123 123) u125 125),Z4064⟩⟩,⟨⟨Z177,(R u21 Z1144 21),(R u62 Z2345 62),Z3670⟩,⟨Z481,(R u21 Z1449 21),Z2653,Z3905⟩,⟨Z714,Z1759,(R Z2881 u64 64),Z4003⟩,⟨Z922,Z2022,Z3325,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4123,(R u1 Z38 1),(R u1 Z38 1)⟩,Z989,Z2052,Z3456⟩,⟨Z288,(R u32 Z1200 32),Z2392,Z3762⟩,⟨Z521,(R (R Z1549 u96 96) u126 126),Z2682,Z3933⟩,⟨Z773,(R u108 Z1849 108),(R u122 (R u121 Z2982 121) 122),Z4030⟩⟩,⟨⟨⟨Z113,Z4143,Z113,Z113⟩,(R u85 Z1061 85),(R u108 Z2260 108),Z3563⟩,⟨Z371,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R Z2460 u44 44) u64 64),Z3827⟩,⟨(R (R Z589 u28 28) u44 44),Z1598,(R u62 Z2767 62),Z3960⟩,⟨(R u32 Z796 32),(R u37 Z1908 37),(R u122 (R u108 Z3092 108) 122),Z4049⟩⟩,⟨⟨Z152,(R u85 Z1108 85),(R u101 Z2311 101),Z3635⟩,⟨Z459,(R (R Z1393 u89 89) u123 123),(R Z2617 u49 49),Z3874⟩,⟨Z656,Z1726,Z2837,Z3984⟩,⟨Z883,(R u101 Z1985 101),Z3295,Z4082⟩⟩,⟨⟨Z181,(R u85 Z1159 85),Z2356,Z3694⟩,⟨Z492,(R u85 Z1487 85),Z2659,Z3910⟩,⟨Z719,Z1770,Z2889,Z4009⟩,⟨Z928,Z2028,Z3333,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4109,(R u65 Z19 65),(R u65 Z19 65)⟩,Z945,Z2034,Z3351⟩,⟨Z186,(R u85 Z1170 85),Z2370,Z3713⟩,⟨Z502,(R u62 Z1507 62),Z2664,Z3919⟩,⟨Z736,Z1797,Z2906,Z4016⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4128 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1014 u28 28),Z2057,Z3501⟩,⟨(R Z298 u69 69),Z1220,Z2412,Z3780⟩,⟨Z541,(R u32 Z1558 32),Z2691,Z3940⟩,⟨(R u32 Z780 32),(R u101 Z1890 101),(R u59 (R u57 Z3003 57) 59),Z4037⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4150,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1068 85),(R u108 Z2265 108),Z3570⟩,⟨Z395,(R Z1335 u89 89),(R u108 Z2478 108),Z3854⟩,⟨(R u108 Z606 108),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2791,Z3969⟩,⟨Z808,(R u101 Z1932 101),(R u62 (R (R Z3183 u58 58) u61 61) 62),Z4056⟩⟩,⟨⟨Z160,Z1128,(R u62 Z2332 62),Z3656⟩,⟨Z472,Z1429,(R (R Z2644 u113 113) u123 123),Z3879⟩,⟨Z671,Z1735,Z2852,Z3994⟩,⟨Z899,(R u101 Z2000 101),(R (R Z3313 u96 96) u126 126),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4114 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,Z2045,Z3412⟩,⟨Z193,(R u32 Z1187 32),Z2382,Z3742⟩,⟨Z512,(R u62 (R u32 Z1515 32) 62),Z2674,Z3924⟩,⟨Z762,(R Z1817 u107 107),Z2910,Z4022⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4133,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1038,Z2135,Z3514⟩,⟨Z334,(R Z1229 u96 96),Z2424,Z3810⟩,⟨Z550,(R u32 Z1562 32),Z2699,Z3949⟩,⟨(R u32 Z787 32),(R u101 Z1896 101),(R u59 (R u57 Z3013 57) 59),Z4041⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4156,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1079 21),(R u108 Z2269 108),Z3615⟩,⟨Z403,Z1373,Z2560,Z3861⟩,⟨Z612,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z2801 u126 126),Z3973⟩,⟨Z816,(R u101 Z1941 101),Z3246,Z4060⟩⟩,⟨⟨Z173,(R u21 Z1140 21),(R u62 Z2341 62),Z3663⟩,⟨Z478,Z1440,Z2648,Z3897⟩,⟨Z705,Z1755,Z2872,Z4000⟩,⟨Z908,Z2017,Z3318,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4119,(R u65 Z32 65),(R u65 Z32 65)⟩,Z982,Z2049,Z3436⟩,⟨Z285,(R u32 Z1196 32),Z2388,Z3759⟩,⟨Z517,Z1532,Z2678,(R Z3930 u107 107)⟩,⟨Z768,(R Z1843 u44 44),(R u122 (R u121 Z2976 121) 122),Z4026⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4138,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1046 21),(R (R Z2143 u44 44) u58 58),Z3522⟩,⟨Z346,Z1305,Z2437,Z3818⟩,⟨Z565,Z1595,(R u101 (R u85 Z2742 85) 101),Z3953⟩,⟨(R u32 Z793 32),Z1905,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4045⟩⟩,⟨⟨⟨Z149,Z4162,Z149,Z149⟩,(R u85 Z1105 85),(R u108 (R Z2274 u107 107) 108),Z3619⟩,⟨(R u65 Z434 65),(R (R Z1390 u89 89) u123 123),(R Z2567 u58 58),Z3866⟩,⟨Z650,(R u101 (R u65 Z1698 65) 101),Z2806,Z3980⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1961 37),(R (R Z3260 u123 123) u125 125),Z4079⟩⟩,⟨⟨Z178,(R u85 Z1156 85),(R u62 Z2346 62),Z3689⟩,⟨Z486,(R u21 Z1461 21),Z2654,Z3906⟩,⟨Z715,Z1760,(R Z2883 u64 64),Z4004⟩,⟨Z923,Z2023,Z3327,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4124 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1002,Z2053,Z3458⟩,⟨Z289,(R u32 Z1202 32),Z2395,Z3763⟩,⟨Z522,(R (R Z1552 u96 96) u126 126),Z2683,Z3935⟩,⟨Z774,(R u108 Z1853 108),(R (R u122 Z2998 122) u126 126),Z4031⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4144,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1062 85),(R u108 Z2261 108),Z3564⟩,⟨Z372,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z2461 u44 44) u64 64),Z3828⟩,⟨(R (R Z590 u28 28) u44 44),Z1599,(R u62 Z2768 62),Z3962⟩,⟨(R u32 Z797 32),(R u37 Z1909 37),(R u62 Z3178 62),Z4052⟩⟩,⟨⟨Z155,(R u85 Z1109 85),(R u101 Z2317 101),Z3641⟩,⟨Z462,Z1422,Z2630,Z3875⟩,⟨Z657,Z1727,Z2838,Z3986⟩,⟨Z894,(R u101 Z1988 101),Z3296,(R Z4083 u107 107)⟩⟩,⟨⟨Z182,(R u85 Z1166 85),Z2359,Z3696⟩,⟨Z496,(R (R Z1496 u89 89) u125 125),Z2660,Z3911⟩,⟨Z720,Z1772,Z2892,Z4010⟩,⟨Z932,Z2029,Z3337,(R Z4104 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4110,(R u65 Z21 65),(R u65 Z21 65)⟩,Z946,Z2042,Z3380⟩,⟨Z187,(R u85 Z1171 85),Z2373,Z3715⟩,⟨Z503,(R u32 Z1511 32),Z2665,Z3921⟩,⟨Z743,Z1798,Z2907,Z4017⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4129 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1015 u28 28),Z2058,Z3509⟩,⟨Z300,Z1221,Z2416,Z3782⟩,⟨Z543,(R u32 Z1559 32),Z2692,Z3943⟩,⟨(R u32 Z783 32),(R u101 Z1891 101),(R u59 (R u57 Z3010 57) 59),Z4038⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4151,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u108 Z2266 108),Z3610⟩,⟨Z400,Z1341,Z2485,Z3858⟩,⟨(R u108 Z607 108),(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2792,Z3970⟩,⟨Z810,(R u101 Z1933 101),(R (R u62 (R Z3184 u58 58) 62) u64 64),Z4057⟩⟩,⟨⟨Z161,Z1129,(R u62 Z2335 62),Z3658⟩,⟨Z473,Z1430,(R Z2645 u123 123),Z3881⟩,⟨Z694,Z1750,Z2855,Z3996⟩,⟨Z901,Z2009,(R (R Z3314 u96 96) u126 126),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4115,(R u65 Z26 65),(R u65 Z26 65)⟩,Z971,Z2046,Z3432⟩,⟨Z247,(R u32 Z1190 32),Z2383,Z3752⟩,⟨Z513,(R u62 (R u32 Z1516 32) 62),Z2675,Z3926⟩,⟨Z763,Z1818,Z2911,Z4023⟩⟩,⟨⟨⟨Z87,Z4134,Z87,Z87⟩,Z1039,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3515⟩,⟨Z335,(R Z1230 u96 96),Z2428,Z3813⟩,⟨Z555,Z1579,(R u37 (R u21 Z2710 21) 37),Z3950⟩,⟨(R u32 Z789 32),(R u101 Z1898 101),(R u59 (R u57 Z3014 57) 59),Z4042⟩⟩,⟨⟨⟨Z139,Z4157,Z139,Z139⟩,(R u21 Z1080 21),(R u108 (R Z2270 u107 107) 108),Z3616⟩,⟨Z404,Z1375,(R (R Z2562 u49 49) u58 58),Z3862⟩,⟨Z645,(R u37 (R u1 Z1666 1) 37),Z2802,Z3974⟩,⟨Z818,Z1957,Z3257,Z4061⟩⟩,⟨⟨Z174,(R u21 Z1142 21),Z2342,Z3665⟩,⟨Z479,(R Z1445 u96 96),Z2650,Z3899⟩,⟨Z706,Z1756,Z2878,Z4001⟩,⟨Z920,Z2019,Z3321,Z4095⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4120,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z983,Z2050,Z3437⟩,⟨Z286,(R u32 Z1197 32),Z2389,Z3760⟩,⟨Z519,Z1543,Z2679,Z3931⟩,⟨Z771,(R Z1844 u44 44),(R u122 (R u121 Z2980 121) 122),Z4027⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4140,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 (R Z1059 u5 5) 21),Z2188,Z3524⟩,⟨(R Z352 u69 69),(R (R Z1309 u25 25) u28 28),(R (R Z2456 u44 44) u64 64),Z3823⟩,⟨(R Z587 u44 44),Z1596,Z2753,Z3954⟩,⟨(R u32 Z794 32),(R u37 Z1906 37),(R u122 (R u108 Z3090 108) 122),Z4046⟩⟩,⟨⟨⟨Z150,Z4164,Z150,Z150⟩,(R u85 Z1106 85),(R u37 Z2278 37),Z3620⟩,⟨(R u65 Z443 65),(R (R Z1391 u89 89) u123 123),(R Z2590 u113 113),Z3868⟩,⟨Z651,Z1712,Z2830,Z3982⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1970 37),(R Z3262 u123 123),Z4080⟩⟩,⟨⟨Z179,(R u85 Z1157 85),(R u62 Z2348 62),Z3690⟩,⟨Z488,(R u85 Z1475 85),Z2656,(R Z3908 u107 107)⟩,⟨Z717,Z1762,(R Z2884 u64 64),Z4007⟩,⟨Z925,Z2025,Z3328,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4125 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1010 u28 28),Z2054,Z3491⟩,⟨Z290,Z1214,Z2400,Z3764⟩,⟨Z525,Z1553,Z2686,Z3936⟩,⟨Z775,Z1867,(R u59 (R u57 Z3000 57) 59),Z4033⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4145,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1064 85),(R u108 Z2262 108),Z3566⟩,⟨Z378,(R (R Z1313 u25 25) u58 58),(R u108 Z2462 108),Z3829⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1603 u96 96),(R u62 Z2770 62),Z3963⟩,⟨Z804,(R u37 Z1910 37),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z4053⟩⟩,⟨⟨Z156,(R u85 Z1110 85),(R (R Z2325 u105 105) u125 125),Z3642⟩,⟨Z463,Z1423,Z2639,Z3876⟩,⟨Z660,Z1729,Z2840,Z3991⟩,⟨Z896,(R u101 Z1995 101),Z3298,(R Z4084 u107 107)⟩⟩,⟨⟨Z183,(R u85 Z1167 85),Z2362,Z3708⟩,⟨Z497,Z1500,Z2661,Z3915⟩,⟨Z721,Z1773,Z2893,Z4011⟩,⟨Z933,Z2030,Z3339,Z4105⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
