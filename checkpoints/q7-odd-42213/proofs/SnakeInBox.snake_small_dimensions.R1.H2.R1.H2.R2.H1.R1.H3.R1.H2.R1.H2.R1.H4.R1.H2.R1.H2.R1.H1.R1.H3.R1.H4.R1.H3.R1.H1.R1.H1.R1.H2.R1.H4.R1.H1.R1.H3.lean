import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2753178 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15771877406) (lf 286725) (lf 286725)) (lf 99517413531813) (lf 1794253) (lf 131407143362735)) (node (node (lf 24740957921293) (lf 117659958689846) (lf 24740957921293) (lf 24740957921293)) (lf 11879686309) (lf 121510330785941) (lf 1711436585126035516)) (node (node (lf 117110136348821) (lf 136354877866086) (lf 117110136348821) (lf 117110136348821)) (lf 105015642841255) (lf 9298167940976811278492) (lf 3522847)) (node (lf 88521223348365) (lf 140200551833775) (lf 8707908163813707907236) (lf 3482023))) (node (node (node (lf 4630618117) (lf 14362001443) (lf 4630618117) (lf 4630618117)) (lf 30239321546759) (lf 14832738501) (lf 2007219)) (node (node (lf 113809185431687) (lf 15302418532) (lf 113809185431687) (lf 113809185431687)) (lf 12819226791) (lf 122060220711062) (lf 141304358985951)) (node (lf 14429642887) (lf 16711622825) (lf 140202833862863) (lf 3424565)) (node (lf 86441664369572614550798358) (lf 1728707) (lf 62129454243941) (lf 85771570872336))) (node (node (node (lf 1543626759) (lf 17046683683) (lf 1543626759) (lf 1543626759)) (lf 10920688686960707141640) (lf 14966972615) (lf 16443547829)) (node (node (lf 1543675923) (lf 126458065109076) (lf 1543675923) (lf 1543675923)) (lf 97318457409704) (lf 14698569883) (lf 141304291885280)) (node (lf 10805747849) (lf 8389107771) (lf 6510338141) (lf 3227973)) (node (lf 53328528793629) (lf 125908377182341) (lf 15638241449) (lf 138548129792016))) (node (node (node (lf 1188959098322862084) (lf 100067638165556) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 8560118009301034123400) (lf 14027432081) (lf 140754200461544)) (node (node (lf 46732801122309) (lf 126458870415456) (lf 46732801122309) (lf 46732801122309)) (lf 1387141674136010772) (lf 139103053766869) (lf 3178761)) (node (lf 102814874558611) (lf 1135011022429913260) (lf 1153045214430625952) (lf 3473761)) (node (lf 15100813457) (lf 15638077639) (lf 110016824868412175078228012) (lf 10469900316)))) (node (node (node (node (lf 1204357) (lf 139648580960286) (lf 1204357) (lf 1204357)) (lf 125906229469349) (lf 1925327) (lf 1144045712696787118)) (node (node (lf 86321394720901) (lf 15772074038) (lf 86321394720901) (lf 86321394720901)) (lf 12684992677) (lf 990909030104334484) (lf 141304224522429)) (node (node (lf 30238650327059) (lf 16643981419) (lf 30238650327059) (lf 30238650327059)) (lf 855785096552530070) (lf 69825498701911) (lf 3424553)) (node (lf 121506572181645) (lf 1144019321196298414) (lf 1892455) (lf 3187075))) (node (node (node (lf 11074084997) (lf 15301640227) (lf 11074084997) (lf 11074084997)) (lf 127005338443943) (lf 14832738445) (lf 1859795)) (node (node (lf 927837191354310790) (lf 1925315) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040583343) (lf 8120967255) (lf 140204578824383)) (node (lf 118209782145171) (lf 1414164371881811994) (lf 122610245099679) (lf 3359031)) (node (lf 122606352326811) (lf 55531042021381) (lf 62129454243881) (lf 92368640737296))) (node (node (node (lf 10134560903) (lf 11274838056) (lf 10134560903) (lf 10134560903)) (lf 10920940892388331913224) (lf 14966972559) (lf 991319)) (node (node (lf 14161191059) (lf 138552693194836) (lf 14161191059) (lf 14161191059)) (lf 12282405043) (lf 68725718605909) (lf 3187075)) (node (lf 828750302433935496) (lf 8389107757) (lf 123710025212065) (lf 3293515)) (node (lf 2214830097) (lf 13893165191) (lf 909419) (lf 10940022812))) (node (node (node (lf 11342520455) (lf 117659824472116) (lf 11342520455) (lf 11342520455)) (lf 1433773) (lf 14430150867) (lf 140754200363192)) (node (node (lf 12147925139) (lf 136354475212896) (lf 12147925139) (lf 12147925139)) (lf 6936804533563976614036) (lf 139103322218709) (lf 3457297)) (node (lf 981886983952629915) (lf 1564735) (lf 1603340847951945796) (lf 3391845)) (node (lf 319523) (lf 14027366537) (lf 139104127393965) (lf 10603487262)))) (node (node (node (node (lf 1335431) (lf 12080930868) (lf 1335431) (lf 1335431)) (lf 125906229436549) (lf 1679437) (lf 13577312605488510992464)) (node (node (lf 112710479093893) (lf 139650191573046) (lf 112710479093893) (lf 112710479093893)) (lf 15906218125) (lf 1761367) (lf 9445872513900345000124)) (node (node (lf 10256777044238822162438) (lf 17047576702) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 101717107974313) (lf 69825498701855) (lf 3195179)) (node (lf 8117414157133615939724) (lf 175926021685280) (lf 127008828350631) (lf 3416479))) (node (node (node (lf 13221601413) (lf 1925155) (lf 13221601413) (lf 13221601413)) (lf 127005875364007) (lf 6376005711) (lf 16980582645)) (node (node (lf 114910844690577) (lf 16644595832) (lf 114910844690577) (lf 114910844690577)) (lf 3288719377) (lf 1558297154291458074) (lf 1153061709118423230)) (node (lf 118209782145159) (lf 16845873339) (lf 140202699579551) (lf 3375425)) (node (lf 7010483411371519295630) (lf 15369609413) (lf 136904835916005) (lf 13087408144))) (node (node (node (lf 11208351879) (lf 123156577386536) (lf 11208351879) (lf 11208351879)) (lf 101716168335497) (lf 62128917192783) (lf 1040439)) (node (node (lf 12013756563) (lf 126458199326806) (lf 12013756563) (lf 12013756563)) (lf 12282388627) (lf 53332555767837) (lf 3293443)) (node (lf 101165808402568) (lf 103916399665309) (lf 141302345474257) (lf 3424597)) (node (lf 10805829789) (lf 127008023109831) (lf 2056427) (lf 10469531676))) (node (node (node (lf 9731907717) (lf 15772057652) (lf 9731907717) (lf 9731907717)) (lf 1433763) (lf 14430134419) (lf 16980598971)) (node (node (lf 10537312389) (lf 15772450916) (lf 10537312389) (lf 10537312389)) (lf 9002857884217955877012) (lf 139103322218653) (lf 3211543)) (node (lf 51129237069845) (lf 8523341879) (lf 130307766132963) (lf 3539301)) (node (lf 1859747) (lf 114362498449544) (lf 69826572574823) (lf 100066161770526)))) (node (node (node (node (lf 873787397950718084) (lf 1335363) (lf 873787397950718084) (lf 873787397950718084)) (lf 8412526037914533249156) (lf 7315496973) (lf 13577312604388730732592)) (node (node (lf 25840603766799) (lf 14362894422) (lf 25840603766799) (lf 25840603766799)) (lf 11879702695) (lf 122609976533143) (lf 2089087)) (node (node (lf 10671546503) (lf 138555109113976) (lf 10671546503) (lf 10671546503)) (lf 136901614297257) (lf 123710025195679) (lf 3440941)) (node (lf 17044242358287) (lf 1597507) (lf 1044962122311188646) (lf 3539325))) (node (node (node (lf 7231862348606289805445) (lf 16643981347) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8486322024707362447522) (lf 14027448519) (lf 16980549861)) (node (node (lf 7674638256168252850316) (lf 17047249022) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7583703081) (lf 14832853147) (lf 141304359002337)) (node (lf 12416376981) (lf 16845856923) (lf 9371954918371161129118) (lf 3506497)) (node (lf 8191210140077751713934) (lf 15369543813) (lf 136904835915945) (lf 126453501706256))) (node (node (node (lf 13356032135) (lf 11275206696) (lf 13356032135) (lf 13356032135)) (lf 128105521225897) (lf 15101206735) (lf 2039929)) (node (node (lf 29139004465171) (lf 136353804124246) (lf 29139004465171) (lf 29139004465171)) (lf 169328817643556) (lf 105181121531399715726917660) (lf 3416479)) (node (lf 32437673631771) (lf 139100905971885) (lf 1153045214564942032) (lf 3277149)) (node (lf 15100813471) (lf 8486466157489704943750) (lf 62129722662957) (lf 123155772080156))) (node (node (node (lf 11342585993) (lf 139650057355316) (lf 11342585993) (lf 11342585993)) (lf 1925307) (lf 6241820741) (lf 2072701)) (node (node (lf 14295408773) (lf 139653278580836) (lf 14295408773) (lf 14295408773)) (lf 101717107957911) (lf 139103053652125) (lf 3490077)) (node (lf 88521223397525) (lf 105015911309471) (lf 130307766132901) (lf 3285391)) (node (lf 29139809902597) (lf 127557309071496) (lf 69826572574767) (lf 117658348077086))))) (node (node (node (node (node (lf 286739) (lf 10604118046) (lf 286739) (lf 286739)) (lf 95119098552453) (lf 1925325) (lf 1144045712696983758)) (node (node (lf 42333143965709) (lf 123157516910646) (lf 42333143965709) (lf 42333143965709)) (lf 12685025453) (lf 117112149942421) (lf 141304224768189)) (node (node (lf 117110136283269) (lf 138553901154406) (lf 117110136283269) (lf 117110136283269)) (lf 100617327796375) (lf 9298167940976408625308) (lf 3211559)) (node (lf 103914654638229) (lf 140200551833759) (lf 9003056068993060733092) (lf 3539313))) (node (node (node (lf 2483200005) (lf 14362632278) (lf 2483200005) (lf 2483200005)) (lf 56628540153895) (lf 15906480325) (lf 2056419)) (node (node (lf 113810124972175) (lf 15435874371) (lf 113810124972175) (lf 113810124972175)) (lf 11745419407) (lf 999917328870719638) (lf 141304358887647)) (node (lf 14429905047) (lf 1116994424628740264) (lf 123710025097375) (lf 3473717)) (node (lf 86441664369572614550798350) (lf 1859779) (lf 66527500755045) (lf 86871082516496))) (node (node (node (lf 2617368583) (lf 17046986878) (lf 2617368583) (lf 2617368583)) (lf 10920940892388331929636) (lf 16040714439) (lf 16443416757)) (node (node (lf 1812111379) (lf 15772319828) (lf 1812111379) (lf 1812111379)) (lf 97318457409680) (lf 9224371956933029675162) (lf 141304291852512)) (node (lf 12416458901) (lf 4094074925) (lf 6510321745) (lf 3162443)) (node (lf 2214846481) (lf 8412670172895966150788) (lf 16712016041) (lf 139647641436176))) (node (node (node (lf 9731907719) (lf 12080144436) (lf 9731907719) (lf 9731907719)) (lf 8560118009301034107016) (lf 123709085556881) (lf 1153058410180968632)) (node (node (lf 10182836931262867980292) (lf 15033262176) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 103915996995749) (lf 121510733455517) (lf 3178765)) (node (lf 120407060603027) (lf 1135011022429913244) (lf 15504023779) (lf 3490145)) (node (lf 1008894837821505680) (lf 14027382921) (lf 139104127590605) (lf 136349911810076)))) (node (node (node (node (lf 1335429) (lf 11274616867) (lf 1335429) (lf 1335429)) (lf 125905424130181) (lf 1794243) (lf 62129856946281)) (node (node (lf 95117487743109) (lf 12214730806) (lf 95117487743109) (lf 95117487743109)) (lf 11611185293) (lf 1098999269653364884) (lf 139104127525053)) (node (node (lf 30238650327047) (lf 16644923512) (lf 30238650327047) (lf 30238650327047)) (lf 828762948696850582) (lf 53332690001951) (lf 3457321)) (node (lf 6936696433977169445004) (lf 1144019321196232862) (lf 131407277777095) (lf 3219847))) (node (node (node (lf 13221568645) (lf 15302156388) (lf 13221568645) (lf 13221568645)) (lf 100616656707719) (lf 15906480269) (lf 1859763)) (node (node (lf 1187857) (lf 917571) (lf 1187857) (lf 1187857)) (lf 16040452239) (lf 8120967253) (lf 140203773386943)) (node (lf 100615985488007) (lf 12819341499) (lf 140202699612319) (lf 3408183)) (node (lf 105014166282391) (lf 11953868503918561476612) (lf 66528037642341) (lf 98965710602256))) (node (node (node (lf 11208302727) (lf 13087604776) (lf 11208302727) (lf 11208302727)) (lf 128104447402149) (lf 16040714383) (lf 991287)) (node (node (lf 10403111059) (lf 139652204838996) (lf 10403111059) (lf 10403111059)) (lf 12550840499) (lf 68725718605853) (lf 3195139)) (node (lf 87970997764232) (lf 8389107741) (lf 141302345490641) (lf 3342667)) (node (lf 53328528777233) (lf 15503909063) (lf 1941739) (lf 92369446043676))) (node (node (node (lf 1122439) (lf 123157382692916) (lf 1122439) (lf 1122439)) (lf 1417379) (lf 14698586323) (lf 1153058410180968632)) (node (node (lf 14295408787) (lf 138553498501216) (lf 14295408787) (lf 14295408787)) (lf 9002857885867424759972) (lf 123709890928797) (lf 3490065)) (node (lf 981886983818403986) (lf 4228341791) (lf 1603340847951945764) (lf 3424613)) (node (lf 1351843) (lf 15637979273) (lf 1067481769849749676) (lf 10940039198)))) (node (node (node (node (lf 1597575) (lf 12214255651) (lf 1597575) (lf 1597575)) (lf 6641602578041397330052) (lf 6241787981) (lf 13577312605488510992432)) (node (node (lf 112711552966797) (lf 14227767363) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488437388) (lf 122609976631495) (lf 9445872513899808129212)) (node (node (lf 10671546515) (lf 16643981424) (lf 10671546515) (lf 10671546515)) (lf 12416639157) (lf 105785658228184424664186910) (lf 3244331)) (node (lf 8117414155484147122316) (lf 1441185969645944864) (lf 131407143297191) (lf 3441021))) (node (node (node (lf 11074183301) (lf 1925283) (lf 11074183301) (lf 11074183301)) (lf 127005338427527) (lf 7449747535) (lf 16712114405)) (node (node (lf 6493974569610265067656) (lf 16912449603) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7583703087) (lf 14967087323) (lf 1153061708313116862)) (node (lf 7896026205551422750854) (lf 12819325083) (lf 140202699514015) (lf 3408193)) (node (lf 8191075032088930599054) (lf 13758931077) (lf 15638257893) (lf 116557896908816))) (node (node (node (lf 13355835527) (lf 125355600674856) (lf 13355835527) (lf 13355835527)) (lf 128104447402121) (lf 62127843434513) (lf 843863)) (node (node (lf 14161240211) (lf 14362173526) (lf 14161240211) (lf 14161240211)) (lf 12550824083) (lf 68725987057693) (lf 3318163)) (node (lf 101165808386184) (lf 139100906021045) (lf 123709890896033) (lf 3490133)) (node (lf 88521357631633) (lf 118211393151111) (lf 1941613) (lf 13087506460))) (node (node (node (lf 11342520453) (lf 12080513076) (lf 11342520453) (lf 11342520453)) (lf 1532079) (lf 14698569875) (lf 17114816731)) (node (node (lf 12147990677) (lf 15301738596) (lf 12147990677) (lf 12147990677)) (lf 9002857885867424645268) (lf 139103053717709) (lf 3293463)) (node (lf 33537050976269) (lf 4228243487) (lf 130307497681093) (lf 3178861)) (node (lf 1351717) (lf 1044949476048404616) (lf 62129856897103) (lf 10603749406)))) (node (node (node (node (lf 1089541) (lf 1597603) (lf 1089541) (lf 1089541)) (lf 8412526040113556504708) (lf 14027432133) (lf 2056437)) (node (node (lf 43433863667727) (lf 15033172035) (lf 43433863667727) (lf 43433863667727)) (lf 12819243183) (lf 122060220809414) (lf 69826438225983)) (node (node (lf 12282224791) (lf 139654620758136) (lf 12282224791) (lf 12282224791)) (lf 16711622839) (lf 123710025162959) (lf 3457327)) (node (lf 52228882915351) (lf 565315) (lf 1071984270166769830) (lf 3359103))) (node (node (node (lf 1105927) (lf 16644333688) (lf 1105927) (lf 1105927)) (lf 8486285992611741450374) (lf 14966989007) (lf 16980549845)) (node (node (lf 7674638256168252850312) (lf 117661971955796) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695639569) (lf 14967070931) (lf 141304358969569)) (node (lf 10805764233) (lf 9224227824150620029082) (lf 9371954918370892693662) (lf 3522881)) (node (lf 1318945) (lf 125908377247941) (lf 15638257833) (lf 15771762704))) (node (node (node (lf 7305658333200028598407) (lf 136350717116456) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 6789194545579406164104) (lf 14027448465) (lf 141303956283625)) (node (node (lf 46732801122323) (lf 138552827412566) (lf 46732801122323) (lf 46732801122323)) (lf 169328817643540) (lf 123709890978005) (lf 3449251)) (node (lf 50029859676187) (lf 139100905971869) (lf 1013431976714698912) (lf 3211615)) (node (lf 10805813393) (lf 14027382981) (lf 68727060930637) (lf 125354795368476))) (node (node (node (lf 1187977) (lf 12214362166) (lf 1187977) (lf 1187977)) (lf 1053944579064430754) (lf 6241820693) (lf 208915598770268)) (node (node (lf 14295670933) (lf 15435915366) (lf 14295670933) (lf 14295670933)) (lf 105015777091751) (lf 9298167940976811344076) (lf 3522845)) (node (lf 103914654638235) (lf 140200551866551) (lf 128108474179749) (lf 3375473)) (node (lf 55528894308389) (lf 12175328519692063703106) (lf 69826438291535) (lf 123155906297886))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136350046027806) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692598437) (lf 1695939) (lf 1144045712696983726)) (node (node (lf 9887797121270329483268) (lf 125356540198966) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879686285) (lf 121510330671253) (lf 141304224653533)) (node (node (lf 7822230220957683957892) (lf 139653412798566) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 105015642742935) (lf 1826911) (lf 3227943)) (node (lf 121506840682645) (lf 140200551768223) (lf 9003074083391570215076) (lf 3252619))) (node (node (node (lf 9463472261) (lf 15033172003) (lf 9463472261) (lf 9463472261)) (lf 88859811120685952352403462) (lf 13758931085) (lf 2056403)) (node (node (lf 927837190414786694) (lf 15436636262) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040452263) (lf 6510272597) (lf 141304358887615)) (node (lf 100615985488019) (lf 1531963) (lf 140202833862815) (lf 3506485)) (node (lf 86441664369572614550765582) (lf 1613893) (lf 57731273498665) (lf 9663963152))) (node (node (node (lf 4764917767) (lf 98967321215016) (lf 4764917767) (lf 4764917767)) (lf 10920940888539839889416) (lf 13893165199) (lf 1040505)) (node (node (lf 10134659219) (lf 14227996756) (lf 10134659219) (lf 10134659219)) (lf 97318457376912) (lf 1810525) (lf 141304157634784)) (node (lf 12416360585) (lf 4094074909) (lf 12986944728738600452128) (lf 3244363)) (node (lf 53328528793617) (lf 14430101703) (lf 1117020816129425576) (lf 86871887822876))) (node (node (node (lf 92918464454791) (lf 13087703092) (lf 92918464454791) (lf 92918464454791)) (lf 368675) (lf 15101206673) (lf 140754200461496)) (node (node (lf 10182981046450943836164) (lf 15772418144) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 103916265447589) (lf 139103053766813) (lf 3244301)) (node (lf 837756402579759250) (lf 1135011022429847708) (lf 8634112179769926238370) (lf 3514795)) (node (lf 1335331) (lf 15637995657) (lf 139104127590573) (lf 138548935098396)))) (node (node (node (node (lf 1597573) (lf 11275624488) (lf 1597573) (lf 1597573)) (lf 125906229502117) (lf 1925339) (lf 62129722695761)) (node (node (lf 112710479126669) (lf 136351656640566) (lf 112710479126669) (lf 112710479126669)) (lf 15906218149) (lf 1098995421161226388) (lf 9445872513900345131228)) (node (node (lf 47832447049751) (lf 16912449643) (lf 47832447049751) (lf 47832447049751)) (lf 855785096552431766) (lf 69825498701903) (lf 3506473)) (node (lf 8117288054694580748428) (lf 1441185969645944864) (lf 131407277777063) (lf 3375485))) (node (node (node (lf 10000375941) (lf 15435874339) (lf 10000375941) (lf 10000375941)) (lf 127005875314855) (lf 8707854109071898083468) (lf 1728691)) (node (node (lf 82208726765350394861289480) (lf 1597552) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1450033) (lf 6376104027) (lf 1153061709118554334)) (node (lf 118208171532423) (lf 12685107379) (lf 140202699579599) (lf 3359035)) (node (lf 122608365609119) (lf 11953940561512599404548) (lf 62129454227497) (lf 100065222246416))) (node (node (node (lf 13355786375) (lf 116559507521576) (lf 13355786375) (lf 13355786375)) (lf 101716705222823) (lf 8781650092566125265038) (lf 1040487)) (node (node (lf 12013723795) (lf 123159664394326) (lf 12013723795) (lf 12013723795)) (lf 12148170899) (lf 53332555767885) (lf 3227907)) (node (lf 101165808402580) (lf 33538661785629) (lf 123710025113761) (lf 3359055)) (node (lf 6509830173) (lf 14430036103) (lf 1958123) (lf 98966515908636))) (node (node (node (lf 11342520455) (lf 125356405981236) (lf 11342520455) (lf 11342520455)) (lf 1532077) (lf 14295916691) (lf 17114833147)) (node (node (lf 117108525670547) (lf 139653010145376) (lf 117108525670547) (lf 117108525670547)) (lf 9002857885867424759956) (lf 139103322218701) (lf 3178773)) (node (lf 981886983952621714) (lf 8523341883) (lf 1603338648727093284) (lf 3457381)) (node (lf 1368227) (lf 15638077577) (lf 1135037413930401964) (lf 92369580261406)))) (node (node (node (node (lf 1335443) (lf 12215148598) (lf 1335443) (lf 1335443)) (lf 8412526040113757855906) (lf 5167947789) (lf 13577312605488510795824)) (node (node (lf 918828891648401540) (lf 14228676692) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228243495) (lf 122609976631447) (lf 9335178535360133824700)) (node (node (lf 12282159251) (lf 16912449648) (lf 12282159251) (lf 12282159251)) (lf 136901614297269) (lf 123710025195735) (lf 3309867)) (node (lf 8117414157133615890572) (lf 175926021586976) (lf 1071984270166999238) (lf 3473789))) (node (node (node (lf 13221666949) (lf 917539) (lf 13221666949) (lf 13221666949)) (lf 127005875298439) (lf 7449862223) (lf 16712114389)) (node (node (lf 7674566190327676371080) (lf 16913031292) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7583703085) (lf 14832853203) (lf 1148555359906676926)) (node (lf 10805764245) (lf 16845889723) (lf 8265145767599913156766) (lf 3440961)) (node (lf 8191210140627843104918) (lf 15369674949) (lf 128108608659625) (lf 117657408552976))) (node (node (node (lf 11208417415) (lf 126455112319016) (lf 11208417415) (lf 11208417415)) (lf 128104984289445) (lf 62128917192781) (lf 843831)) (node (node (lf 7748434236364146507923) (lf 15772336214) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 6863008549520194945170) (lf 68725718556749) (lf 3326211)) (node (lf 1269787) (lf 139100906021021) (lf 141302345474209) (lf 3539285)) (node (lf 123705863954589) (lf 127007486173319) (lf 68727060930661) (lf 116558702215196))) (node (node (node (lf 1122437) (lf 136351522422836) (lf 1122437) (lf 1122437)) (lf 1925295) (lf 8043744303020015894674) (lf 17114816699)) (node (node (lf 14295474325) (lf 136354743648356) (lf 14295474325) (lf 14295474325)) (lf 1499191) (lf 121510330736797) (lf 3391773)) (node (lf 85837127663781805736280084) (lf 8523341871) (lf 130307497681061) (lf 3309933)) (node (lf 29140078370853) (lf 127556637982856) (lf 62129856897071) (lf 13087522846)))) (node (node (node (node (lf 4630585349) (lf 14227767331) (lf 4630585349) (lf 4630585349)) (lf 1368103) (lf 14832771277) (lf 2007267)) (node (node (lf 87420906365063) (lf 15033983072) (lf 87420906365063) (lf 87420906365063)) (lf 11879702671) (lf 122060220809366) (lf 1720444884026638398)) (node (node (lf 14429708439) (lf 139654889193596) (lf 14429708439) (lf 14429708439)) (lf 12416622761) (lf 140202833862871) (lf 3375413)) (node (lf 52231030431771) (lf 1614019) (lf 1071983720075411622) (lf 3383707))) (node (node (node (lf 1543577607) (lf 16912449571) (lf 1543577607) (lf 1543577607)) (lf 8486322024707295297670) (lf 16040730831) (lf 16980549813)) (node (node (lf 7674638256168252833928) (lf 123159530176596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7583703057) (lf 16846151899) (lf 141304224751841)) (node (lf 12416458903) (lf 1548349) (lf 9371950412022486253726) (lf 3547567)) (node (lf 18144022470673) (lf 117111747289221) (lf 16712016101) (lf 9664593936))) (node (node (node (lf 1122313) (lf 138549740404776) (lf 1122313) (lf 1122313)) (lf 8560118009301034123428) (lf 123709085573265) (lf 141303956283577)) (node (node (lf 29139004465157) (lf 139652339056726) (lf 29139004465157) (lf 29139004465157)) (lf 169328347742228) (lf 139103322218715) (lf 3514795)) (node (lf 87421711769747) (lf 139100905906333) (lf 1153045214564941984) (lf 3318163)) (node (lf 15100813469) (lf 15637995717) (lf 68727060930605) (lf 126454307012636))) (node (node (node (lf 1384585) (lf 13087719478) (lf 1384585) (lf 1384585)) (lf 3288702989) (lf 5704818709) (lf 208915598770236)) (node (node (lf 99516339626117) (lf 15772467302) (lf 99516339626117) (lf 99516339626117)) (lf 105015777091735) (lf 8265136760400524181660) (lf 3359007)) (node (lf 121506840682651) (lf 140200551866527) (lf 9003074085041039229124) (lf 3408241)) (node (lf 55528088969221) (lf 1695949) (lf 140203773452495) (lf 125354929586206))))) (node (node (node (node (node (lf 1106053) (lf 138549069316126) (lf 1106053) (lf 1106053)) (lf 99517145063557) (lf 1794255) (lf 1076488969238724782)) (node (node (lf 9887797121271134789636) (lf 126456051843126) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 15906250925) (lf 1098999269653364932) (lf 141304224653501)) (node (node (lf 1237015) (lf 1925232) (lf 1237015) (lf 1237015)) (lf 855785096552530086) (lf 53332690034719) (lf 3408169)) (node (lf 121508719763613) (lf 860289795624386718) (lf 9003074085041038983332) (lf 3449251))) (node (node (node (lf 10000343173) (lf 15033720928) (lf 10000343173) (lf 10000343173)) (lf 100617059377319) (lf 15906611405) (lf 2056371)) (node (node (lf 927837191354318991) (lf 1925187) (lf 927837191354318991) (lf 927837191354318991)) (lf 12819226767) (lf 8120885333) (lf 141304358756543)) (node (lf 118208171532435) (lf 4228341787) (lf 140202699612375) (lf 3522869)) (node (lf 88521357615255) (lf 55531042086981) (lf 66528037642343) (lf 10939924496))) (node (node (node (lf 9597689991) (lf 100066832859176) (lf 9597689991) (lf 9597689991)) (lf 10920940892388331929608) (lf 16040845519) (lf 991335)) (node (node (lf 10403094675) (lf 136353669906516) (lf 10403094675) (lf 10403094675)) (lf 97318323159184) (lf 53332555817045) (lf 3162371)) (node (lf 12416458889) (lf 8389107765) (lf 123710025212113) (lf 3260747)) (node (lf 6509830175) (lf 15503843527) (lf 893035) (lf 10469269532))) (node (node (node (lf 9731907719) (lf 116560312827956) (lf 9731907719) (lf 9731907719)) (lf 10994736881380318609442) (lf 1008921229322190992) (lf 136905574121656)) (node (node (lf 10537312403) (lf 15033303136) (lf 10537312403) (lf 10537312403)) (lf 101716973625493) (lf 123709890928845) (lf 3293453)) (node (lf 981871590655615122) (lf 1135011022027194524) (lf 1876069) (lf 3539297)) (node (lf 303139) (lf 15638077637) (lf 130307497500845) (lf 139648446742556)))) (node (node (node (node (lf 1204359) (lf 12080021539) (lf 1204359) (lf 1204359)) (lf 125905692565637) (lf 1053962173398220994) (lf 62129722499121)) (node (node (lf 112711552868493) (lf 138550679928886) (lf 112711552868493) (lf 112711552868493)) (lf 15906349229) (lf 1098999269653250196) (lf 9445872513900345131196)) (node (node (lf 10256777031044682629126) (lf 16913358972) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 855784546461073558) (lf 53332689936415) (lf 3522857)) (node (lf 8117414157133615939732) (lf 175926021685296) (lf 128108608413863) (lf 3391869))) (node (node (node (lf 11074117765) (lf 15436374118) (lf 11074117765) (lf 11074117765)) (lf 127004935774343) (lf 1695823) (lf 1126034062429536434)) (node (node (lf 82209907429036952849055752) (lf 16643981379) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62125695688745) (lf 6241869851) (lf 1153061709118554302)) (node (lf 118209782210711) (lf 12685107355) (lf 122609976598687) (lf 3391803)) (node (lf 122608365592719) (lf 14295867589) (lf 66528037642281) (lf 9664225296))) (node (node (node (lf 10134610055) (lf 117659019165736) (lf 10134610055) (lf 10134610055)) (lf 97318121824393) (lf 1712209) (lf 1040471)) (node (node (lf 14161207443) (lf 125358687682646) (lf 14161207443) (lf 14161207443)) (lf 12550856883) (lf 68725987057749) (lf 3252619)) (node (lf 101165137297544) (lf 68723570810909) (lf 141302345490593) (lf 3391829)) (node (lf 6509830161) (lf 15503777927) (lf 1925347) (lf 100066027552796))) (node (node (node (lf 9731907717) (lf 126455917625396) (lf 9731907717) (lf 9731907717)) (lf 1925293) (lf 14698602707) (lf 16980599003)) (node (node (lf 117110136283283) (lf 126459138850916) (lf 117110136283283) (lf 117110136283283)) (lf 9002839869819446395028) (lf 123709890863261) (lf 3227925)) (node (lf 1286173) (lf 4228309023) (lf 13134568226422339960868) (lf 3506533)) (node (lf 1466531) (lf 127557309087940) (lf 1957999) (lf 98966650126366)))) (node (node (node (node (lf 1597587) (lf 1597475) (lf 1597587) (lf 1597587)) (lf 8412490009117514285188) (lf 7315628109) (lf 13577312605488242360368)) (node (node (lf 918828892453707908) (lf 14362001475) (lf 918828892453707908) (lf 918828892453707908)) (lf 91277957943850287122137102) (lf 118211661586583) (lf 9445872510601273245884)) (node (node (lf 14429642899) (lf 17046683760) (lf 14429642899) (lf 14429642899)) (lf 12416639145) (lf 140202833862875) (lf 3326251)) (node (lf 1302559) (lf 175925887369248) (lf 1071984270166999206) (lf 3506557))) (node (node (node (lf 13221798021) (lf 1335408) (lf 13221798021) (lf 13221798021)) (lf 6715398561535624495238) (lf 100949364644900102929432590) (lf 16712114357)) (node (node (lf 7674638247921714299016) (lf 17046683715) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288670225) (lf 16846135515) (lf 141304359002361)) (node (lf 10134659209) (lf 12550824091) (lf 9371954918371161194654) (lf 3473729)) (node (lf 8191210140627843072142) (lf 14295801989) (lf 16712016103) (lf 123154966773776))) (node (node (node (lf 13355901063) (lf 15771959336) (lf 13355901063) (lf 13355901063)) (lf 101716168319113) (lf 62128917192721) (lf 712759)) (node (node (lf 1220629) (lf 14362214486) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 68725718556701) (lf 3350935)) (node (lf 17044376608787) (lf 103915996946589) (lf 141302345375905) (lf 3359067)) (node (lf 10805829777) (lf 127008023044231) (lf 62129722662989) (lf 117658213859356))) (node (node (node (lf 11342520453) (lf 138550545711156) (lf 11342520453) (lf 11342520453)) (lf 1532067) (lf 1744981) (lf 9372081034554964132026)) (node (node (lf 12147925125) (lf 138553766936676) (lf 12147925125) (lf 12147925125)) (lf 1396149973036613654) (lf 139103053717661) (lf 3440925)) (node (lf 85837127663781805736230924) (lf 8523341855) (lf 130307766132933) (lf 3342701)) (node (lf 55528357437477) (lf 127557309087880) (lf 69826572574799) (lf 116558836432926)))) (node (node (node (node (lf 2483134469) (lf 14228414548) (lf 2483134469) (lf 2483134469)) (lf 30239724216359) (lf 15906513101) (lf 2007251)) (node (node (lf 96216999387271) (lf 15301640259) (lf 96216999387271) (lf 96216999387271)) (lf 16040468655) (lf 118211594469526) (lf 141304358985967)) (node (lf 12282159239) (lf 16711622837) (lf 123710025162911) (lf 3391797)) (node (lf 52228882882575) (lf 1630403) (lf 1908841) (lf 3539327))) (node (node (node (lf 2617319431) (lf 16912769148) (lf 2617319431) (lf 2617319431)) (lf 1384489) (lf 14027448463) (lf 16443547861)) (node (node (lf 1204243) (lf 125358553464916) (lf 1204243) (lf 1204243)) (lf 97318390276241) (lf 14967070875) (lf 141304291885304)) (node (lf 12416376969) (lf 4094124085) (lf 1843297) (lf 3178821)) (node (lf 2214846493) (lf 125907840311429) (lf 136904835899561) (lf 136349106503696))) (node (node (node (lf 22541129293831) (lf 139649252048936) (lf 22541129293831) (lf 22541129293831)) (lf 8560118005452542083208) (lf 15101206733) (lf 141303956185273)) (node (node (lf 46732801187861) (lf 125359358771296) (lf 46732801187861) (lf 46732801187861)) (lf 1387141674136010772) (lf 123709890977949) (lf 3547567)) (node (lf 120407194837147) (lf 851282596235411612) (lf 1153045214564843680) (lf 3408225)) (node (lf 123705863938193) (lf 13356277897) (lf 110016382146554406048989228) (lf 15771861020))) (node (node (node (lf 1155085) (lf 116560447045686) (lf 1155085) (lf 1155085)) (lf 90673421238059478307602444) (lf 1531274456545656852) (lf 208915598639164)) (node (node (lf 117108525670533) (lf 15435956326) (lf 117108525670533) (lf 117108525670533)) (lf 101717107859607) (lf 9298167940976811344028) (lf 3408159)) (node (lf 121508719730843) (lf 105015642808479) (lf 9003074085041039229092) (lf 3457393)) (node (lf 55528894341157) (lf 1679555) (lf 140203773452463) (lf 126454441230366))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x247e0df836f0721 0x248645d84a91179 0x248425584a71199 0x1a5427b87e29243) (w 0x14d2491c33d068a 0x18b425d830f092a 0xba431082f2924b 0xbce164830885d3)) (q (w 0x3f4493c20705d1 0x3c407982129253 0xa24145818a9257 0x1ac03a8018925b) (w 0x1da63c88768925f 0x109404a49318efa 0x1a5c30d8692812b 0x1a5e296849a8d27))) (q (q (w 0x1e3a394c79d0e51 0x24d63af89338f22 0xe0435782a5061d 0x1a4c1aa835d04f6) (w 0x160430e8586926f 0x161e15580a48b03 0x1ab249cc62b0b2d 0x31c0b2493b8c4a)) (q (w 0xcbc0b6417982f2 0x122249ec18d032a 0x122a244c48f0c3e 0x123e31d868d0c4a) (w 0x18ec49fc66d0d19 0xb4c16883889283 0x250e08e849c85a7 0x624a2c79d0f35)))) (q (q (q (w 0x2244a3c1130232 0x12824a4c0b50296 0x253628d894b878a 0x40c4a7c3b70919) (w 0x254e312861b12a3 0x24fa4aac9330ef9 0x246249fc6310d6e 0x5424abc6370c7a)) (q (w 0x1e4437a495983b2 0x256e07d848a8deb 0x256c463831f0cd5 0x170c318866a92bb) (w 0x1bda335c6bd0642 0x1cca37bc7210f0e 0x19b4348495f8f22 0x258e31a866092c3))) (q (q (w 0x170c4b2c6b70cd1 0xc7418f885a92cf 0x25ae35b866092d3 0x23b447588e90b6e) (w 0x1e1c390496d91c2 0x23ac4b388e892df 0x16a4b3c8ed10a2 0xe0c1864971879a)) (q (w 0x25d62e1866892e7 0x1d3a4bbc3830611 0x25ee3af89798f22 0xb7a4bec5c10af9) (w 0x166237bc1770dee 0x1d943b1497f8796 0x26064af871e8ec7 0xb724c1c75f0a89))))) (q (q (q (q (w 0x127a4c2c6d90e3e 0x18c433249878796 0x1d463c387509313 0x121a4c5c51f0939) (w 0xc8443a498d875e 0x1a3a4b4c969108a 0xf34250498f8cda 0x256a4c9c5311323)) (q (w 0x14744c8495b8c86 0x265e3ce8730932b 0x1cc24ccc6b912c1 0x25bc170499b8e52) (w 0x1f524cec38d0e6a 0x43a4cfc7cd01f6 0xebc244410f8de2 0x268607d88448de3))) (q (q (w 0x1e743bd49a3909a 0x18dc31888768ef7 0x269e2e18666934b 0x26a643a80fb118d) (w 0x1be2369c6d30de5 0x18ec46346f38dba 0x3ec43b46f98c62 0x3ec46549ab9192)) (q (w 0x3ec46249ad90f2 0x1d743a449af90e6 0x26c613383fb0e2a 0x1c5a4d9c3cd0031) (w 0x127a38bc2670dae 0xf3433389b58c3e 0x26e6234848a936f 0x250a4ddc64f1235)))) (q (q (q (w 0x7440a549438a62 0x3cc07a8866937b 0x18ec245499f933e 0x106c1fb49bf89ee) (w 0xa0413d49c187ea 0x27163c8871e9387 0x22c641d88b10031 0x271e18b83211119)) (q (w 0x12224e4c3cd093d 0x272e1d784f501da 0x1e6a1bdc37b04f5 0x26041cb4997932e) (w 0x273e3b28752939b 0x1a424d9c39f1365 0x7443fd49d18a9e 0x7b412f49d383ba))) (q (q (w 0x14544c849d583d6 0x27660ee814a93af 0x217a4edc51f0941 0x18b418549dd8642) (w 0x278633784c293bf 0x266238ac71504cd 0x157a4f1c63b09d2 0x1e6a4f2c1d90a4a)) (q (w 0x12e42ae477b8ef6 0xe0414082c28f37 0x279e186826104be 0x24de49b86210d19) (w 0x11ce23981630985 0x1fae3f587f50031 0x1fd608e8121022e 0x208c44c89470ff1)))))) (q (q (q (q (q (w 0xc2c40a47f58fea 0x624a3c1ed03de 0x22444f4c11f022a 0x25bc3c949eb9172) (w 0x27be3c3879293db 0xb844f8c9ed0cfd 0xae44e682e093e7 0x175434049f583f6)) (q (w 0x1adc46d88d709a6 0x1e4c1c8837111ba 0x1c8436c86db0e66 0x8b444082db0e3e) (w 0x27e6269867e93ef 0x213c4fdc9f511ad 0x13d437849f793ee 0xfe420e848893fb))) (q (q (w 0x11b4207892f075e 0x1ad436049ff88d6 0x103c25984e1096e 0x27fc246848b075e) (w 0x3ac00c49ff873e 0x27fe1cf89ff01f2 0x233c0e6834513ed 0xcc07885830fae)) (q (w 0x35c18f8869006a 0x280e4c082da9403 0x1f5c3fc8345123e 0x6406380e70362) (w 0x35c09c81431402 0xa8c18f88691102 0xc8418d82370542 0xadc3da41b183da)))) (q (q (q (w 0x25c39980b7072e 0xec436c83df07b6 0xb6c467871f0b06 0x7341a280df13ee) (w 0xf2c2c8858f0fae 0x1fe40e9894893ef 0xe4415b836f0f6a 0x2ec3da41d3872e)) (q (w 0xf6c0e981bb039e 0x52a0e9c39f07be 0x1ed43fa894980f6 0x28060dd81cf038e) (w 0x74c2c189fb119d 0xb6c38f86d90e66 0x27ee15c88d683a7 0x75c04a4a05872e))) (q (q (w 0x11cc0c9818f0a76 0x1adc342866f0d0e 0x103c340816311b6 0x160c2bf83b10ba6) (w 0x1e3c16c81fb119e 0x281439986d90e3e 0x14fc1cf81d308f6 0x2560048a0111aa)) (q (w 0x58e35b865111b9 0x27dc04a834711b6 0x220442780090426 0x27fc45d81b10546) (w 0x8dc13482a10532 0xf1c46a83210636 0x21a429f81ed0b26 0xf2c3338661063e))))) (q (q (q (q (w 0xe7c02c858f0b22 0x174c2bf88ce812b 0xb6434081f303f6 0x1ccc36c871f0f1e) (w 0x236c2678347140a 0x224059416382c6 0x73c0e687b50fae 0x24bc00c81630376)) (q (w 0xa644ff88bb012a 0x8dc43482a30542 0xc6c18f884f1102 0xe7c33386610642) (w 0x163c02c81ed0a7e 0x23541e385910b26 0x27c416c40958796 0x213c0fd83470167))) (q (q (w 0x233c31b88690642 0x18c446d84cf0c66 0x235a0b1c6351176 0xe5a0d8c6810baa) (w 0x98c0a982ad0376 0x7cc0fd884f00fa 0x1c8416d82d901ae 0x1e4c36c86db0e66)) (q (w 0x6c61a381b10f1e 0x6c20e9c1cb0a89 0x22ec46784cf02c6 0x18d431988db10d2) (w 0xf2c04a86310c6e 0x1df430c40958b1e 0x6c64cd82f682c7 0x1a1e18d831f10c1)))) (q (q (q (w 0x6236dc31b10fd 0x1e3a4cdc0f101ce 0x28061c889f792be 0x17540e3836f0d02) (w 0x1abc32888ca940b 0xc8430d82370542 0x19a433086db0636 0x1e443834a0783da)) (q (w 0xb641218a098e3e 0x282e0fd82b90b5a 0x2836252865710fd 0x24bc507c0f102a5) (w 0x24ba508c11513d2 0x28440a8814d01ce 0x113c36c89829423 0xd417083f90e3e))) (q (q (w 0x24bc285815301ae 0x46c08a89e90fee 0x267415b87b2925f 0x5341b4807b01ae) (w 0x734497830902a2 0xd1c50887d509a6 0x1c243c38734925f 0xae4121839713d3)) (q (w 0x24bc0dd88c50b5a 0x8b442681fb068e 0x197443388bf141a 0xe7c31086370c66) (w 0x1294503821d03da 0x1642c78593012a 0x199c32b86da925f 0x25425288c9125e))))))) (q (q (q (q (q (q (w 0x194436d492f8b1e 0x1adc33388cb0db7 0x164503892f0c62 0x25425285930b1e) (w 0x7b41e389fe812b 0xa842c9858f00b2 0xc6c190823704ea 0x199c02c81ed0a7e)) (q (w 0x163c04a86350cc2 0x24be1da8582812b 0x2ce1a784d30165 0x27fe0e383770729) (w 0x17b2503c66d0d59 0x28362be8583051a 0x1c22509c35904f5 0xd4c50947098f0e))) (q (q (w 0x1b643c7867e9427 0x28563c287448f1f 0x130a50bc2c905dd 0x15f250cc15f09ca) (w 0xd7413d4a1b8bc6 0x7ec2b6435586aa 0x1b5636b86d4943b 0x9ea36bc2cd01a9)) (q (w 0xbbc17683790512 0x18ba1bcc2c905e6 0x7ec1214a1f859e 0x19bc3174a218b5a) (w 0x28961a382da9447 0x289e44285d51115 0xe42500ca010cfd 0x28ae16d8a299302)))) (q (q (q (w 0x28b6357861b0cc1 0x9ea517c2b90729 0x27dc33e4a318cea 0x28d61a383971467) (w 0x28d251bc2ad072d 0x1251ac2b90baa 0x15f2366c6cf0d9a 0xdc10946cf8c66)) (q (w 0x28ee16482ea9473 0x1c9a387c6df0e1d 0xc5450b4a3d8dbe 0x1c4e3898266942f) (w 0x9ea3a2c74507f5 0x1a021a8c35706a2 0x1e043bf435793ee 0x23e251fc7610eff))) (q (q (w 0x2452520c8f70d6e 0x291648b8a438d6e 0x852523c2bf04f5 0x2882524c2e50512) (w 0x1da43834a4b8572 0x186436f8782949b 0x293e22b86df8e76 0xbb2528c03305d9)) (q (w 0x34416a4a538512 0x295e18a8a3a94ab 0x15fa52cc31505e5 0x1b1c0024a5b8bca) (w 0x7ec47b46c78d92 0x1c2a364c633134a 0x1744518470b8f02 0x297633686ae9463))))) (q (q (q (q (w 0x160a3a7c95f0e9d 0x1b743cb495f8782 0x297e1a3867c8dbb 0xc22530c3830d69) (w 0xb6a531c6210cba 0x28aa36cc6d90e3e 0xb44317471f86d2 0x57406a4a6588da)) (q (w 0xb6a534c0ed14cf 0x1bc05a4a6b8e4a 0x5740b0838a94db 0x29be31a866682c3) (w 0x1f02538c4f70915 0xc8442e4a73856e 0x29de190866894eb 0xb6253cc1bb0299))) (q (q (w 0x175433d4a7b9452 0x29fe1908a6e94fb 0x18ba540c4690939 0x2842541c339066e) (w 0x2245364a118636 0x2a1619783608113 0x54a543c2a30149 0x2a2e1908a8980fa)) (q (w 0x7b44cd8a11046e 0xe5a4cdc059073e 0xd1c5054a11856e 0xc7c31b8666951b) (w 0x2a461448364951f 0xd8e1b1826d06cd 0x23e41a38a0b122d 0x18cc43c885f123a)))) (q (q (q (w 0x198454783210c62 0x8da1b3c21d0cd2 0xa84334831b0642 0x1640f68367145a) (w 0x6c60d8839486cf 0xd9e2c7859306cd 0x28b631b83150cc5 0x84a549c51f0ab5)) (q (w 0x1b3c2c180290bce 0x18cc22f83b107f2 0x2a56333832105ae 0x17b45068a390afd) (w 0x2a3447c8a951473 0xc8411b885f04d2 0x7b410e86670636 0x1af448e891100b2))) (q (q (w 0x19f254ac2d7122e 0x1c843c38a978f26 0x7744cd4721868e 0x1c8416d80df0fce) (w 0x2a342ea885f0452 0x18cc31a88f91196 0x163c10e8347152a 0x245c35e891d0b22)) (q (w 0x1c861b3809511da 0x163c3908a8f10f1 0x266e2c78a8e8e43 0x237c54ac6330ccd) (w 0xc6c4cd886b151a 0x1adc475858f043a 0x1c8435d809511ce 0x1d41fc499b86ce)))))) (q (q (q (q (q (w 0x160c3678213083e 0x18cc51c86330762 0x8744358a8d11be 0x8fc47588e503da) (w 0x1c3c1214a3991ce 0x9a45478a389533 0x1640f6899b046e 0x8fc35b85910b1e)) (q (w 0xd9c39086bb012a 0x266e0dd83908b23 0x233251cc1d11515 0x220c1e58a9b8cae) (w 0x1aec2c88851045a 0xd9e04a83670e42 0x164618d811b0611 0x1e6439e872705b9))) (q (q (w 0x5640ad89b08e43 0x2a7631a86648e4f 0x2a7e134826d0715 0x16c4550c5630b31) (w 0x2a962ff827a9547 0x295a4f7c9ef0ed5 0x126a528c2c914a2 0x127a553c46f0a2a)) (q (w 0x2aae0948aa988e2 0x1ac2556c1291161 0x85c1754aaf8a4a 0xc2a558c26d0596) (w 0xba2559c05700b2 0x110c3044ab583e6 0x2ae61458194956f 0x199a55dc5630b2d)))) (q (q (q (w 0xa8411d4abd8b6e 0x18b44ef8309157f 0x2b0e02581509583 0xc2c1848ab3157d) (w 0x41255fc123093e 0x12c0a8814f03ba 0xa8411d800f000e 0xbba562c30b0612)) (q (w 0x2b1e07b81530052 0xb7e06f834f05bd 0x2b26276845f0ac1 0x5d23b5c7870ed5) (w 0x147c2af419d833a 0x2b2e09189468f0f 0x137c2ae4abf957e 0x47c11d4acd8a2a))) (q (q (w 0xc1c18481ed0532 0x2b4603a8a0e959f 0xc2a569c5d50cf9 0x48c56ac49f0b1e) (w 0x1db63c0876c95af 0x2b660a880270299 0x2a4256dc5b11529 0x2a4617782ed0656)) (q (w 0xc1a56ec0f305d1 0xa41744adf8462 0x15411b4ae1804e 0x2302571c2a1060a) (w 0x270a572c8c50be2 0x1342cc49c38536 0x2ba607d848c95cf 0x2bae33d89550c31))))) (q (q (q (q (w 0x2bb630e862b05d5 0x2bbe30e862b05dd 0x2bc6321846915d1 0x12579c41f0ac1) (w 0x20439346d58daa 0x2bd60de817502ee 0xc2a57bc51d0941 0xcac1c54af9846a)) (q (w 0xdee1c0837a95f7 0xd9257ec4d70cfd 0x8441774aff84e6 0xa941834b018c82) (w 0x19b41c086af1607 0xbcc150830a960b 0xbcc57d8b078592 0x2c2e1e783f69613))) (q (q (w 0x1272529ca5305dd 0x1c0994b0d8a3a 0xcf455a4b0f8012 0x2c463a78392956b) (w 0x2c4e15c82b70f79 0x1cea58ac55502a5 0xddc1c9473b8e7a 0x2c661bd82f2962f)) (q (w 0xbb458383791611 0x28c22643798592 0xb245828a129637 0x12341da8216963b) (w 0x1541834b1f85de 0x2b2e17a8aca9643 0x1232591c4e90915 0xd5c1c94b258056)))) (q (q (q (w 0x1b743404b278baa 0x1cf438046dd8ea6 0x1d4e08d814c8e03 0x26ea594c58b0d59) (w 0xd2c3e74b2b8c92 0xda43584b2d911e 0xfec50a8740965f 0x1cec1ca4a15875a)) (q (w 0xb2408d89769663 0x1a3431185849667 0x9ec1be86b0966b 0xa2c10b4b379462) (w 0x112c2c34b39805e 0x2a1e0288a868b0f 0x2ce2571c1ed15c5 0x7b411c4b3983d6))) (q (q (w 0xb560f782d48473 0x180a33bc5d10ced 0xe7c1ec46038b9a 0x181e2e6860687b3) (w 0x1592302c5cd0c09 0xe8423a45658746 0xf0e1ce83c288eb 0x8f211bc1ed046d)) (q (w 0x7b411d423d83da 0x18262e686088477 0x17b22f5c5cb0bd5 0x7ac10b45ed8b96) (w 0x84e0f58212842f 0x86a10cc1eb0431 0x7ac10a421b83d6 0x295e31b8a56842b)))))))) (q (q (q (q (q (q (q (w 0x1b22524c1eb1491 0x18dc50b46c98c62 0x295619b8a54942f 0x270a599c3131665) (w 0x173455b49c383d6 0x17862e385e0956f 0x8922efc5c70bbd 0x7ac495422583d2)) (q (w 0xeb61cd83ac9257 0x264a1d5c39b0755 0x210c4f54993825a 0x24be31f892e93d7) (w 0x294252dc63914b5 0x76c0444a51862a 0x257e31f895e8113 0x2cd2574c64315d1))) (q (q (w 0x9dc5584b358c72 0x248e31d89229563 0x24da55fc2f5157d 0x1b4400249378cda) (w 0x1636580048da3 0x9fa133c71104cd 0x1c6c14b427f8e32 0x1b2e3968328852f)) (q (w 0xfea194c72f0651 0x1d1c1fd47118e86 0x1c6e3a483fa8e33 0x10da1fdc74b07f5) (w 0x1d5c25844378e9a 0x1bf63ce86fc8963 0x10da365c79d0d95 0x1e7425844378f3a)))) (q (q (q (w 0xca63c883288963 0xa5a374c7810dd1 0x1d9437542978f02 0x1bee39e86fa8dd7) (w 0x12388c7890e21 0x1e2c13340058f16 0x1bbe3c286ee84cf 0x1d02382c7850e09)) (q (w 0x1de438c472d8f0a 0x1b9e3ae86e68e33 0x1c6a368c75d0da1 0x22a400c471b8eba) (w 0x101620280188e5f 0x621d0c3a10031 0x205c00c439d873a 0xe661cc80188e7b))) (q (q (w 0x621cfc39f0031 0xffc00c43a38746 0x102e205801887ff 0x623a0c84b0031) (w 0x225400c47439142 0x1d2645a80188e8f 0x623a5c8b90031 0x226400c474d915a)) (q (w 0x1d7643e80188eaf 0x623b2c8a50031 0x219400c4779913a 0x1e163d880188f03) (w 0x103a00cc7d30031 0x206c2074017802e 0x36006840e8f13 0x1e22009c013081d))))) (q (q (q (q (w 0x20cc397440f9066 0x15960f885648e5f 0x1cf23c4c1ef14a9 0x20641cc473d83ca) (w 0xe8e0f883a28733 0x1d023c5c63714a1 0x20ac3a14741901a 0x1d1e40f87468e87)) (q (w 0x1d2a3a4c83f0e91 0x20dc3a6474b9086 0x1d5e41187568e9b 0x1d923aec8150eb9) (w 0x209c3bc4765905e 0x1e0640887808ef3 0x623c2c7a70f09 0x7ec16e40198f92))) (q (q (w 0x15be0fd856e8f23 0xe823cec1fb05b1 0x122c244846d076e 0x1f923d3c63b09d2) (w 0x85a3d8c345068e 0x1f261778a530052 0x3400980171161 0x4541ce47d39216)) (q (w 0x280c1cb4815823e 0x22c240bc0df068a 0xb6240dc11f022a 0x175433e8799147a) (w 0x8b42cc484b83f6 0x145c290801290cb 0x2256147869090fb 0x108c31288998bd6)))) (q (q (q (w 0x123c31d848b0912 0xd94176489d89d2 0x189c33a8a531143 0x22961bd83088ceb) (w 0x22a607580f90e81 0x281c35882a9070d 0x17c443748ad8cda 0xdbc44848b590e6)) (q (w 0xe7c1fa48b986ee 0x294608a811f102a 0x19d252ac20705dd 0x16ac46246758c36) (w 0x16ac47f4b3b917e 0xd2c3e645a38b46 0x8ac1d04b3d868e 0x22643464b3f93be))) (q (q (w 0x2d06236839c9133 0x19b424384231131 0x2d0e274863b1282 0x2d1608f81150f01) (w 0x165a5a3c345123d 0x13dc3494b49845a 0x2d364e682d89697 0xbaa5a7c4c50a89)) (q (w 0x2ac41658b518066 0x2d4e4998ad29563 0xae41cb8b558e66 0xba459c819496af) (w 0x2d6e3b4856a96b3 0x1ac25aec28d0bd5 0x8741214b5f8cda 0xb2c55882ec96c3)))))) (q (q (q (q (q (w 0x114422a83fa9563 0x2d96312849e96c7 0x184a5b3c2b9072d 0x90a5b4c5c70b92) (w 0x28625b5c1e903ce 0x2866337852908de 0x1dd638d87750bc1 0x2db62d785ad11e9)) (q (w 0x1f4a5b7c4270bd5 0x19c43484b718a4e 0x2dd6298849a96e7 0x122a5bbc3c907e1) (w 0x109c3484b798202 0x2df61e2869696f7 0x122a4c6c4f31319 0x14a43e94b7f8206))) (q (q (w 0x19344804b818a5e 0x1d2a5c2c3cb1707 0x2e1e488800d0026 0x2e260f3856b1051) (w 0x26425c5c3cb0fb9 0x17542b44b8d825a 0xe6c44f88b3171f 0x171c33e890c9723)) (q (w 0x232456988be9727 0x2d6e2ea8b5a972b 0x12825cbc12d1391 0x190c4a84b998a5e) (w 0x49c09688b092a3 0x2ab60988aac9737 0x2de6321846916f1 0x2d7a5cec3cb0935)))) (q (q (q (w 0xd0433f4b9f8706 0xe0c29886b09743 0x14c44034ba38cda 0x190c4644ba5923a) (w 0x2ea61e58594974f 0x2eae44885310fe1 0xe425d6c0370739 0x1d0a1a0c34106d6)) (q (w 0x2ebe00680170026 0x2e9a5d8c6c50d61 0x7ac5d64ba78c7a 0x2ece097830e975b) (w 0x14025dac3730729 0xe7a5dbc48d0842 0x4c3ab4bb9802e 0x2eee46a8017001a))) (q (q (w 0x2ef61ca89e9048d 0xb340778a53163d 0x127a58fc9510c86 0xe425dfc3cd0262) (w 0x265c34e4bc18e76 0x13943e94997872a 0x4bc4024bc389f2 0x2e6c5c084a0978b)) (q (w 0x2f264f78568978f 0xfda5e5c4691739 0xcc45584bcd8796 0x28ec3c58216979f) (w 0x2a7c5e8c3150c6e 0x1652584ca591612 0x28025e9c6ad0c46 0xe425eac4d30696))))) (q (q (q (q (w 0x29342b64bd79466 0x244400b8b8697b3 0x232c29887f6970f 0x22dc29887f297b7) (w 0x2f7e097897697bb 0x24425f0c6b7131d 0x2f8e2e685d10d5a 0x127a5f2c4cf111d)) (q (w 0xf345dc4be787ae 0x4c3a64bb9878a 0x166a5f4c907002e 0x2fae1e58bcb0d46) (w 0x15125f6c0ef073d 0x2fbe30c8a3f947e 0xe5a5f8c46912a1 0xd242ee8bf386ae))) (q (q (w 0x134c1a58bf28693 0xf2c2504bf38baa 0xf14297849a97eb 0x2fe603383f697ef) (w 0x2fee4e083c307e9 0x16642ca82a5046d 0xfdc4e0846697fb 0x300621d83f697ff)) (q (w 0x173c2b24c0397fe 0xfdc01583ee8acb 0x301e1e183ee980b 0x126c1d186a10c5d) (w 0x88c0d846a19556 0x3bc2464c0986de 0x303619e8b569817 0xbd424b89471581)))) (q (q (q (w 0x2d465a882ec892f 0xf341ee8c0b073d 0x181a605cbf108d2 0x2d7c5038c0f8552) (w 0x304e5bd8be09823 0x6c260ac04907e1 0x11841f84c1786de 0x19da60cc0710766)) (q (w 0x4c425044b7896e 0x11c41d04c1b879a 0x12c1e183f0983b 0x113c2a24c1f8742) (w 0xc5458e8bd09843 0x4041a882ec9847 0x1a3c1468a56984b 0x1adc3368b1d1846))) (q (q (w 0x265a611c3150c6e 0x30a62888c2786ee 0x2ed2615c43d0c11 0x149c24d42b18562) (w 0x30b61b38596976b 0x5b2617c6990b2a 0x100427f4c318196 0xed410b44ff8a06)) (q (w 0x19a41f685608a07 0x30d622c855e9867 0xa9c0524c378a46 0x262261cc1b50366) (w 0x1aec3324c3b8d7a 0x10a40c48096987b 0x2d405d8285005a 0x2ee31a848c812f))))))) (q (q (q (q (q (q (w 0x54a0c4c3cb1555 0x1d02142c07501ee 0x274261fc1130232 0x13a424449d18a92) (w 0x310e2bb88989883 0x54a56acad5157d 0x273c23f4c458f92 0x312608e898a988f)) (q (w 0x30f2573c04b15cd 0x37c3e54c4b8c66 0x313e014895e989b 0x53a49ac9350a89) (w 0x1a02628c30b0096 0x2f261a385d51792 0x1272629c469177d 0x1bc0a94c558246))) (q (q (w 0x48c4ef849e98af 0x316e22b861898b3 0x2a5262ec06b0741 0x4640a84c5f8b7a) (w 0x318e03181d718c3 0x542632c5f10d39 0x15ec10b4c678242 0x27bc3404c69806e)) (q (w 0x534024815298d7 0x140e1db850298db 0xeb6363873f0759 0xbbc39fca53042d) (w 0x31c632182ec98df 0x31ce07380f10e81 0x31d62ca80950b2d 0x15fa1bfc37f0b21)))) (q (q (q (w 0x158c3674c778ac6 0xaa45814c798b62 0x31ee234849e9607 0x2a8a63ec5030911) (w 0x2c8452c4c7f846a 0x15411d4b218592 0x16c42b18c749903 0x13f61fe84fc9907)) (q (w 0x121a308c77b0c21 0xed4243477b88d2 0x31f663e82ee990b 0x21ea643c5a10ad5) (w 0xedc2434c898caa 0xf2c64488a29917 0x322625f84c10936 0x322a646c3471095))) (q (q (w 0xc7c4314c8f8c6a 0x1f440ee8ad09923 0x325632888b69927 0x1cc5074c978d6e) (w 0xbb41668bac941f 0x31c1cc4c9985d2 0x32766238a6a9937 0x225a64fc1430ab9)) (q (w 0x21ec6448ca18cae 0x328e32788b69913 0x195c43d4ca58d76 0x1572654c897194f) (w 0x32b635e8cab83b2 0x122264dc0f91935 0x32c607f8caf876e 0x77c659c4650ab5))))) (q (q (q (q (w 0x32de325887a996b 0x32e61a584d71401 0x165265dc4a9112d 0x250a65ec5fd078e) (w 0x24449e4cbf88d2 0x146c22c855a9983 0x129c37888929987 0x53403e8322998b)) (q (w 0x14843594cc78296 0x5c00683989993 0x33361dc83f09997 0xb6a667c3b50919) (w 0xa341094cd181be 0x335603e814e99a7 0x1f4266bc5fd0b39 0xb341cc4cd982ba))) (q (q (w 0x336e17482ed0422 0x301a66ec3cb07e9 0x3fc1cc4c07980a 0x33643f94cdf818e) (w 0x338631d8b2299b3 0x32671ca3d05b5 0xcbc59b8c130a66 0x5ac0b3826d04e6)) (q (w 0x1adc31888a71032 0x13dc6574b378cda 0xc840a74caf81f2 0x32bc59b8c9499cb) (w 0x1d3c1c84ce78732 0xe6c06f834508fe 0x33a618f8b508e9f 0x22dc1b8874f10c6)))) (q (q (q (w 0x2cdc26881cd065e 0x2cde31887d102d6 0x269a674c35b19d1 0x16dc4514ceb8642) (w 0x33be1cd8a1c99db 0x88c54cca990ee1 0x228c15c81fb19de 0x16f42db88ab113e)) (q (w 0x1984190859f1092 0x33c635b86310cca 0x18c46788ce910c5 0x2cde59b8651116e) (w 0x52a674c66d1929 0x33c60788195004a 0x1992679c3cb0b35 0x1d40a54cf58642))) (q (q (w 0x224c59b839899ef 0x322465b88af19ce 0x107c0064b3790f6 0x32673c5610a46) (w 0x13c465685231592 0xcbc0b6816b03aa 0x1572656c6bd114e 0x19c40b681d519ce)) (q (w 0x229c27886930d22 0x75665686bd0c62 0x13b400681d9186d 0x5ac0b383390d22) (w 0x226c35e8cad03aa 0x18c464488a7166e 0x7561cc8cb7115e 0x5f418f8ae102a5)))))) (q (q (q (q (q (w 0x2d620bec0fd06b6 0xc7c0e88cdb1252 0x5ac1ad80fd02fa 0x7543c4833702da) (w 0x32dc45786311912 0x11742af40fd8732 0x75651e877082fb 0x5c494c3c5093d)) (q (w 0x2b8606580d3114e 0x1a542f189870ac9 0x34c31880d10c5e 0x32440a64b378196) (w 0x14e41b881a90e9e 0x1f445f081cd116e 0x13e4213889b1126 0x2cdc26284ed09e6))) (q (q (w 0x34c0638631093a 0x2b8657083fd0196 0xbb259bc1d71291 0x73466c4b59863e) (w 0x2b846504c91838e 0x32b65ac886295c3 0x127424f84410a71 0x224c27989b899b3)) (q (w 0x2b866748ae099b7 0x1982673c6b716bd 0x37c64e4ce98b6e 0x14e267cc39b193b) (w 0xf9433086bd0d6e 0x18c40ae817b0296 0x127424f8441018e 0x218a67dc0cb01a6)))) (q (q (q (w 0x3244268831f0e9e 0x2f7444d814d06e2 0x5a40cb898b0352 0x34c24e80c70fa2) (w 0x5c67d8cdb0196 0x225c24e849f0882 0x31c31888a70cae 0x2b8419780cb01a6)) (q (w 0x22bc644887b01fa 0x108424640fd996e 0x11a45db89b88353 0x6a4245474f8c6a) (w 0x262e5db848a8353 0x1d3e64d874f1941 0x253c43d84691941 0x337c65b88af0c6a))) (q (q (w 0x18d44a74ae18732 0x3f4570874e929f 0x21ec6448cb7115e 0x2ede1e8869695c3) (w 0x32441b783471401 0x34c31a848b098a 0x1fcc245817f195a 0x2b8406980d102ba)) (q (w 0x21ec31a874f19be 0x22cc65b88af1912 0x3252068c89b01fa 0x228a0aec87b16fa) (w 0x1ad42fe817f8caa 0x22dc08e816d0666 0x322443d84950ca2 0x5760ae84710c4a))))) (q (q (q (q (w 0x57464a852d1295 0x22aa0aec89710f6 0x19445ee44959722 0x5fa3a7c897032e) (w 0x4743a784a10796 0xadc1ca474f912e 0xdbc3d788491297 0x53c0dd81db0642)) (q (w 0x1d40b380f10296 0x5fa3d7c7f30012 0xe640698ae1930e 0x1d5439d87af17bb) (w 0xf2c2db89c08f5f 0x141435a86071923 0x1d41b781c70342 0x9cc19c8333001a))) (q (q (w 0x41c0658c310732 0x1c0432888b70f5e 0x1fcc0aa88a70eaa 0x194435a88b68e03) (w 0x1d564e084990c0e 0x8543d7c63716b1 0x32443aa85bd0b86 0x1d404883b30072)) (q (w 0xcbc19c8333001a 0x59c1368273066e 0x229c0658c310732 0x16dc3148bfc82cf) (w 0x195445189870796 0x85643d814f0642 0x59c10a807517b9 0x1d3c380847f01ae)))) (q (q (q (w 0x21ec1cd889702ba 0x133c65b88af1912 0x22cc06888931136 0xc84424415d81fa) (w 0x224c252815c82cf 0x1ac2068c89b01a2 0x21220aec3390666 0xc841a3889f1096)) (q (w 0x19a443186331156 0x22dc35d8a8f0cc2 0x8562cf88b30ca2 0xcde64a851d1941) (w 0x18cc19cc5bd0cc1 0x22ac425889f0e03 0xd1c32888b70d76 0xc8418f884910c6))) (q (q (w 0xe1c2628caa8e9f 0x1ac443182a91792 0x18dc44f88ab0d5a 0x30f4625815d0c36) (w 0x22cc3a7839b0d76 0x22bc07e80d1042a 0x21ec64a887b196e 0x346068887b066e)) (q (w 0x198207ec73b0ee1 0xee42c1415d8b62 0x139c24442158422 0x1d5635d86608e9f) (w 0x2d6624d80570939 0x5424c8c1211321 0xf4c2504bdd80d6 0xdbc0e3839487a7))))))))) (q (q (q (q (q (q (q (q (w 0x32262348b589863 0x18224e4c1211391 0x16642ca8233088e 0x10ec23780129937) (w 0xfdc4e0849f0942 0x127a656c04b00aa 0x336e1eb86290242 0x15457b8c9b0941)) (q (w 0x166264dc3d70b32 0x1a8c2504cad995a 0x336c2cc859500aa 0x127a66dc3d70cc2) (w 0x187c2cc8cdf80aa 0x16dc1eb8cdb0c3a 0x195432888a3116e 0x1572068c0d110f6))) (q (q (w 0x3446544cdb83ba 0x2124646886281a3 0x84a654c321151e 0x2a3a67dc5830bce) (w 0x15dc3304cfd8b6e 0x1ac22bbc48f1882 0x30dc620c6ad181e 0x340631a89a699ff)) (q (w 0x35c16d4d038642 0x18b434482ec9a0b 0x22ba683cae90912 0x18fc6674d098952) (w 0x263631d898c999f 0x3d45384d0b88d2 0x34362348a718c76 0x344687c64b115d)))) (q (q (q (w 0xf3c1fa40d190f6 0x344e035814a9a23 0x1a4a68ac6250d21 0x4844eb4d1795e6) (w 0x346e28f8b8c9a33 0x156a3cdc4bf0f35 0xec41f84d1d88be 0x1222690c45f1a3f)) (q (w 0x349607d8d23876a 0x256a693c4691909 0x11c406a4d2988d2 0x34ae08b80e9059a) (w 0x275e4a689d70025 0x261a696c46d0915 0x4c6654d2f88d2 0xc740a94ccb914e))) (q (q (w 0xf4a698c07d01f6 0x34ce28d83d38242 0x4841e68d2113ad 0xa442f649d780d6) (w 0x34d62368cce9a43 0x128269bc51513c1 0x146c6654d39826a 0x19cc2614d3b8a2a)) (q (w 0xd3c67c4d3d8a2e 0x13bc4598cf98fa2 0x332a69fc4c509da 0x1f41fb4d4188b2) (w 0x121c312868c9a87 0x351631d841b083e 0x33ca6a3c07507e1 0x1aec64a4cf38b76))))) (q (q (q (q (w 0x5fa6a5c5591a93 0x353631b831f157a 0x224c6a68d3f10c5 0x14f269fcd4b09ce) (w 0x18dc3324d4b83b2 0x34fa6a8c31f1a9f 0x26e44494337866e 0x34fe06b84c508f6)) (q (w 0x32dc457833710f5 0x33b632a8cec866f 0x32dc4578d5390f6 0x131426f8cf89aab) (w 0x30bc2fe8ccb1a7a 0x22cc32a88a3192a 0x18d431888631126 0x198430e861f0c6e))) (q (q (w 0x22bc068887b1aaa 0x17b2068c337196e 0x35240684337851e 0x34665b88af10f6) (w 0xe6264ac46f16b1 0x322c2458cb781d6 0x328267cc4db08d6 0x2e7444b4d3d88de)) (q (w 0x34f432a86571146 0x2e760688d4110f6 0x21ec5ce8d3b1941 0x32862dc8666973b) (w 0x346068845f1739 0x17bc5cec2b90c2d 0x34f66a986609a77 0x2e4433485ad02cd)))) (q (q (q (w 0x18cc44f876d1aa6 0x1a020b3cd3d0c62 0x35263ca8d41868e 0x175431b886302ce) (w 0x22cc2678633113e 0x224c068889b0c62 0xb620b3cd3d0c6a 0x4e45704d3d868e)) (q (w 0x261a570c469199e 0x32b45fe4d5388e2 0x32da656c5b70796 0x325c0b34cb781f2) (w 0x2b843334d5590f6 0x329c44b863519da 0x34fc6714ae190f6 0x16842b48bc90ee2))) (q (q (w 0xd1c570889f0baa 0x18d465388970736 0x332a570cd551166 0x2fac29382511922) (w 0x212c4248bcb16fa 0x2af432f834708d2 0x1a8c5e54beb8c6a 0x1b045f5889f1906)) (q (w 0x35544598ae11146 0x225c0b380d11136 0x158c6564ae1994e 0xc8444f817f17d7) (w 0x329c44b88a71952 0x1fca0bfc87b19da 0x18cc4a1889f140a 0x1b040bf86670c3e)))))) (q (q (q (q (q (w 0x19e4267834719da 0x224c653889702ce 0x21ec068889b15c2 0x34464b88b281a3) (w 0x21ea068c16710f6 0x22ac06888631a9a 0x59e03e87c881a3 0x5fe31a80f51371)) (q (w 0x343a3e4c3c707ed 0xfc2068c87b01a2 0x484250806b0876 0x21ee0e383908fe7) (w 0x2afa502c0fb1371 0x48c4c3807d028a 0x325e18d8a9495c3 0xf2c653c6471145))) (q (q (w 0x325c4578ca987ea 0x261c6534ced81a2 0x33b4035839908e2 0x34464b88af0246) (w 0x343e237849c99db 0x22bc67680751951 0x15f2654c0d1192e 0x187c314858319a6)) (q (w 0xc6c32488ae99a7 0x33b6654889701a2 0x226c69fc45907f1 0x32a465d4d4d8952) (w 0xe643148c4e9977 0x4dc0248115091a 0x226a09bc63f01a2 0xd141c84c4f9976)))) (q (q (q (w 0x3556116825e9977 0x4d407c8b3f19a5 0x32142448d2508da 0x18fc67680d11032) (w 0x1ac69a84049aaf 0xfe466580750282 0x355c2a984db09ce 0x3ac20241419032)) (q (w 0x4dc03a806b029a 0x50467688191a9a 0x32a444b84a71126 0x3ac69a4137989e) (w 0x353608f8bdc8aa7 0x332c07c84e71989 0x154c6a68cf90732 0x224c31f8141026e))) (q (q (w 0x225c0688c4f094e 0x22ba09bcced1952 0x4de6768137152a 0x5320a0c11f18a1) (w 0x16f409b4c4f83ba 0x4dc2d98ca698a3 0x199209bcc51115e 0x228a628c6310d6e)) (q (w 0x224c53785b70ca6 0x32a66848ca7894a 0x344654831b1a11 0x224c69788a29953) (w 0xc6c45784ab0c8e 0x2afa662c0d10246 0x12340a7862100fa 0x11a45df8987196e))))) (q (q (q (q (w 0x34409184ab1126 0x332e6548897198a 0x6b4353843b0a71 0x353460d83cd07e2) (w 0x2afc11d846f00d6 0xa8418085b719d6 0x32da180c6670cca 0x18d4234848d18a6)) (q (w 0x225c66588af01a2 0x13446234c539952 0x3c467787d10ede 0x53c431839901ae) (w 0x2afc1f282c905a2 0x48c1cd849f177e 0x21242cf8cc501a2 0x277c1808308988f))) (q (q (w 0x2af46758c470c5a 0x344091853f0cce 0x22bc09b889f198a 0x224c65488971996) (w 0x25ec23f430198a6 0x113c0dd80d70a8a 0x133c1fc8151029e 0x22cc28285c300fa)) (q (w 0x18c424e8987157e 0x224c180861f0c42 0x331466588af18a6 0xe6c65488970246) (w 0x2b840a8430181a2 0x1274334854f029a 0x1884180889b0c3e 0x25ee068831b0246)))) (q (q (q (w 0x18844bd85c315a9 0x344091831b0c3e 0x1f44079837892f7 0x2b4c1a3834b10c6) (w 0x22ac5c8876d0f2a 0x25ec3338c3d0b3e 0x227c45388190246 0x226c61d88b3026e)) (q (w 0x229e068831b0602 0x226c4bdcc3d1945 0x225c068831b0602 0x30cc0a84ad5914e) (w 0x131426b87d103ba 0x30ec459839b08fe 0x1252570c0d10636 0x7743e844958b3e))) (q (q (w 0x2b8406b80df029a 0x11fa570c0d10636 0x2e461cd80df09ae 0x47c08a83991926) (w 0x12543b789cf15c2 0x226c61d88b30cb6 0x4dc068831b0602 0x18d4449863710c6)) (q (w 0x3294334413795aa 0xc6c4538897026e 0x4de180889b01a2 0x2bda24ac07d07f1) (w 0x228c3b7c1230796 0x19143238897116e 0x226c453c0d10c92 0x4de09b88af0602))))))) (q (q (q (q (q (q (w 0x121a180c62d0611 0x25024e7c4e90c76 0xc2a56ac4e90d72 0x190c1774ae1845a) (w 0xd40a74c3381f6 0xcac3494c478056 0x12c0268c5898a7 0x32dc662814e9927)) (q (w 0x11a424f8bbf07be 0x12ac44b88930246 0x344453889b0952 0x100429c48a7826e) (w 0x6b41e186a71947 0x54464b8a6f0cd2 0x12741ef83dd078a 0xb442388aab0612))) (q (q (w 0x329618d8123188e 0xff435381ad0a71 0x277c60f86650612 0x187c316846908de) (w 0x306c6a685bd07ce 0xe644db8bbf079a 0x20640918c47194a 0x229c457831b026e)) (q (w 0x329c44b49b781a2 0x229c457831b136e 0x127a4dbc89b01a2 0x228a60fc66707ba) (w 0xe6411a8ca58c9a 0x22dc60f847113be 0x48c62389b7187a 0x34445388af0636)))) (q (q (q (w 0xf2c6524399826e 0x187c586849f116e 0x3444db81230732 0x8ac1ec89c08733) (w 0x206456285c300fa 0xc2c31b8399136e 0x18cc1e183fd0c42 0x229c457831b188e)) (q (w 0x212245bc13701a2 0x87445b822d151a 0x18cc1858863113e 0x30ec45986210c6e) (w 0x22bc18d89b71156 0x225c4bd80d1114e 0x22bc18d89b70732 0x2e42424c0d1114e))) (q (q (w 0x1f4459e84d70dba 0x54c43185d503ba 0xee401a8a17113e 0x45440a8bad0056) (w 0x224c4558849023e 0x30ec45981371032 0x229c457831b136e 0x18d44bd413781a2)) (q (w 0x26dc1cc8897026e 0x34445388af0636 0xe661b48b30826f 0x325a36ec31b14dd) (w 0x1f40a847d18b7a 0x59e0b3814e9033 0x892424c51d0d59 0xa2c10948638e0a))))) (q (q (q (q (w 0x224e03883f08517 0x4c00680170e8d 0x3dc3a348979186 0xf5c60e489f81d2) (w 0x1d1a453c4a1093a 0x1822455c0e701e2 0xb2c175429f853e 0x18c433342cb8412)) (q (w 0xd424283c2916f 0x105c25683fa92f7 0x26de01b821287f7 0x2c6a562c31912e9) (w 0x71c3d14b1b88b6 0x11bc69b4b31839e 0xccc0b54b9189ba 0x116422f8012983b))) (q (q (w 0x32961bd8a5c983f 0xa3c653c32b04f5 0x2fa2654c6910d1a 0xfea5f4c907001a) (w 0xb6c33e80230daa 0x349a1fdc2d90cfe 0x11bc5da46d58c7e 0x27e61a789f8976b)) (q (w 0x128265bc0f714a5 0x112c3034cc58246 0x9cc1b042ab8556 0x1944420436184d2) (w 0x34f2676c6bb1997 0x9044054cef83ce 0x3426328881299f3 0x20c40f2863706f1)))) (q (q (q (w 0xd1c5148cee9a4f 0xc6c6938a29901e 0x71c1bb86511026 0x2cc3e34d378d32) (w 0x53469381d1101e 0x1a6468481e70636 0x3422059cd370fd2 0x29644074d098636)) (q (w 0x19441a283691026 0x349e39d8397072a 0x1c342458763169d 0x1cf4120845708da) (w 0x1d4035880b0f4a 0x79c0f4807d00f6 0x53c02e814d0376 0x202a5a7c5091a12))) (q (q (w 0xaf415c87a500f2 0x12945a7881c9a6f 0x34dc059883d0c62 0x2d3e06b8d09029e) (w 0x1fa440583771779 0x6ec0f481d700f2 0x1a6c2a24d3d80ba 0x1d8c3c1847b0c2e)) (q (w 0x9045de870d0e1e 0x1f1a34dc1e703d2 0x3434057839702e6 0x1c2c40e86eb0e6e) (w 0x202c120869b0e1a 0x34f43d2845700fa 0x79c0f486670b3e 0x1740a681bb0c62)))))) (q (q (q (q (q (w 0x35c684814f1a6e 0x5cc5a7882082e7 0x35c059883d106a 0x16fc3848cf88167) (w 0x2fcc1cb88290e6a 0x5ce0f381e90696 0x2bc30c8419010d 0x1c3438786eb0f06)) (q (w 0x33ba057c2650002 0x9964078347139a 0xd1c0714419951e 0x1cdc37283970dde) (w 0x115c120870b015e 0x76c03e87a51016 0x10642cf81730f8e 0x40f4814d0376))) (q (q (w 0x20f406b81e70006 0x33ba000cd3700ba 0x203c40582411412 0x79c0f4831f0642) (w 0x20d402e8d370002 0x2cc42086b7107a 0x6ec18f82648003 0x202a001c14b029e)) (q (w 0x400182b919ca 0x210435b8835107a 0x20b2000c0d70166 0x2b4c326882915b6) (w 0x1f1c1a58d270f32 0x53469b81bb03ba 0x20f44208d09029e 0x209435e86bb106a)))) (q (q (q (w 0x2a3a000c0d70002 0x193c41040038b72 0x210467688130246 0x195c41040af8d76) (w 0x2ce08d811d1026 0x204c08a80750e79 0x202a071c0490cae 0x1cf41b78073177a)) (q (w 0x208409181171026 0x71c20c859f01c6 0x1740f480af104a 0x2be05987e90092) (w 0x194441081231025 0x20f435b884101c6 0x34dc41a40af815e 0x16dc41640af815e))) (q (q (w 0x20f435b8cca81c7 0xbdc39589c519de 0x7a418d881306de 0x76c15e87a482e7) (w 0xe441a287c7106a 0xbdc3948731072a 0x9960dd81e906de 0xae41ca89e916d5)) (q (w 0x167c1bb8ceb1016 0x1adc3338841106a 0x183c2a244198c62 0x76c3e384d30d02) (w 0x20d428582bd0f4a 0xe5c42086bb104a 0x1d8c39987990c9e 0xd1c39289c5147a))))) (q (q (q (q (w 0x208420c883d19de 0x6ec13288130246 0x1fa40b980af02a6 0x202a0b9c1070166) (w 0x99615c833d124e 0x1af441281c70831 0x203c18f80b30fd2 0x9941ca441982e6)) (q (w 0x1ca441a87310722 0x204c39e836f05ee 0x7a40918121022e 0xc7c05987e9020e) (w 0x202a059c173101e 0x81c3d78829181a 0x285c164873d0422 0x195c409811f022a))) (q (q (w 0x2cc41088350376 0x106441e8173101e 0x203c18f81530376 0x35c00080af02e6) (w 0x2be15c8b6a8003 0x1cf2059c22d060d 0x284c3c582ed018a 0x29645908307044e)) (q (w 0x18dc164883103ca 0x170c1304173862a 0x45439e42658092 0x199c32680e28833) (w 0x2c02071c3150c6e 0x47c08a873d01ee 0x38c420460f8592 0x199a34dc38101c7)))) (q (q (q (w 0xe2c558826504aa 0x1cf4095830505d6 0xc5416482ed018a 0x1a6c509878b0c6e) (w 0x4ae34c81e51062 0xbac1bd82011845 0x794418869b1426 0x95618a82c90c6e)) (q (w 0x1e2c17680e90e79 0x794418869b1426 0x99618a82c90c6e 0x8d41c5c64d1059) (w 0x2104095830b04ca 0x1f4412a83150592 0x4ac3078a588257 0x308c0714255862a))) (q (q (w 0x5cc41881e504aa 0xc546a740e38256 0x5ce2ea856a8257 0x3a45598b3f092d) (w 0x32dc250849d114e 0x296458c86a714a6 0xb2441881e50246 0x95609583150c6e)) (q (w 0x20842db86531059 0xc5431b866704aa 0x2dac5268b8884ab 0x202c41482b90baa) (w 0x9962cf85b90b62 0x210454788350716 0x38e071883d04aa 0x17545c489ef0cf5)))))))) (q (q (q (q (q (q (q (w 0x12ac40e42559052 0x183e091849e8717 0x20e233dcad7157d 0x1b96071869b8c8a) (w 0x2952375c06b0e79 0x2aaa377c6430206 0x1cf2386c6431816 0x2084234870d177e)) (q (w 0x38c41c81e50c92 0x192441c470d903a 0x20745f8882101c6 0x1dbc412470d8e1a) (w 0x1924255882d1042 0x1c3437288410c8e 0x3312372c0e31072 0x191c416470d8a3a))) (q (q (w 0x8ac08f830a8e57 0x106608f84188f17 0x1e963b485d31711 0x208437784a71039) (w 0xc4416481230832 0x329a377c0e31072 0x1cc17482630506 0x1ebe41881e5040e)) (q (w 0xa0c3f4c07d04c5 0x18f41a8832b06ca 0x20c40f282ef05d2 0x1bbc1798b070dca) (w 0x352493c3110592 0x9ec19983790c3e 0x1cf449382011632 0x1b9441881e50f5e)))) (q (q (q (w 0xc2c11582f3160e 0x1ebe18882c90dde 0x3a4493c0f70e79 0xc2c11587af139b) (w 0x1bbe18882c90dde 0x22823d7c1bf0721 0xa143d3864303ba 0x12a42538825103a)) (q (w 0x47c20c81231042 0x38c41c82c903ca 0x1066583827304d2 0x249a3d3c2311575) (w 0x2c1c2cd80c500ae 0x1b9416482311606 0x38c41c872b0832 0x22862348cce8833))) (q (q (w 0x34ba20cc3130831 0x12ac410881d0246 0x8ea493c8250952 0x1ac185873d0312) (w 0xb24189812300ea 0x2fea0c4c4190dde 0x273407d80f71566 0xb241898123029e)) (q (w 0x209220cc1890dca 0x275c40e89e98956 0x48c0a789cd01f6 0x38c41c88310626) (w 0x320c4c1890832 0x50439e80751a7e 0x136c2738ae908da 0x30cc5298c7d0a06))))) (q (q (q (q (w 0x2074189864301f6 0x208425484a7104a 0x20e416488310312 0x38e37786e501c6) (w 0x62641c86bd0cc9 0x38c20cc64b1025 0x1bbe18f88390dcb 0x20e2057c5af015d)) (q (w 0x1b940c449cd8c96 0xbba0c4c63d0dde 0x5c39e46e58c5a 0x27be00686ef8026) (w 0x285e18f863d0cc9 0x2fc42708b7d0ddd 0x207450284691a16 0x20c425484ab1042))) (q (q (w 0x21040c488250c7a 0x204c3288a171072 0x158c5d4418981c6 0x20e435b8840942f) (w 0x204c0c4864b0ca2 0x281440e418981c6 0x167c12a84c5099e 0x20d418f866715b6)) (q (w 0x62441e86bb104a 0x210432b88210c6e 0x204c32a882d0ca2 0xc7c332425581c6) (w 0x19841328834940b 0x204c32a882d04aa 0x18dc0c4883d01c6 0x9562e98c768313)))) (q (q (q (w 0x29ba132c5c3151d 0x6244e64abb863e 0x4a071c0e31026 0x11b458f4189888e) (w 0x20a42ea8b8895af 0x38c677880e963f 0x20a42d58b1e969f 0x15f420f83f8963f)) (q (w 0x303620f857c97e7 0x199a611ca3d169d 0xa442f54c778632 0x416e4c7d8856) (w 0x6071880f03ce 0x1a42653c31b1875 0x37c19e87c709e2 0x203c0f382dd05b2))) (q (q (w 0x26143834ccb81c6 0x13a468a8b22930b 0x10ec2b04b238c76 0x3d41a287c699cb) (w 0x38c407833d1646 0x3e4075873c9647 0x2b4c611879899db 0x18c4414883d068e)) (q (w 0x20d4071880f0c66 0x2f82611c6491072 0xcf441e87070f4a 0x202c5058a8d1496) (w 0x167c2d885b91052 0x20d4071880f03d2 0x193c42086491072 0x199c6118653105a)))))) (q (q (q (q (q (w 0xc6c32488391846 0x195c40986491072 0x28a60718a288f4b 0x1cf2546cb4f1079) (w 0x31fc55583f50772 0x17441683cb17d6 0x904414859f0b52 0x8fc15c8a4b16d6)) (q (w 0x203c0f3883103d2 0x20d43d2882101c6 0x199a120c7230e16 0x175452f4c238642) (w 0x18cc3188829107a 0x38c40788351846 0x9044058a3d0f32 0x906120880b0b86))) (q (q (w 0x16f45c440018002 0x2f8438385d30ed2 0xb644208b6b067a 0x19944058d090572) (w 0x20d40f3863119ea 0x167c12080e3101e 0x33bc41e4b6b8002 0x38c4078b6b1713)) (q (w 0x18c45c44b6b8482 0x9045b580010cc2 0x1a6c000c0e3101e 0x1a6e00089cc8483) (w 0x204c0918b0d13d1 0x208412088410d36 0x90600088390f4a 0x1bba34dc51d0ab9)))) (q (q (q (w 0x13c40ee851519e2 0x1bbe3d288211062 0x18ec40e861f0481 0x273641889ee8483) (w 0x27be1dc807507e9 0x6225b5c1171aa5 0x261c25089c108de 0x2dac39e812115ce)) (q (w 0x158c1e5859513de 0x6263d288211062 0x1cf600086471071 0x20e40c4c1890e55) (w 0x914405472b8002 0x79c0f4805d00fa 0x2084091841883d3 0x91600088390f4a))) (q (q (w 0x1284237843b1399 0xfdc4e08245130e 0x20841e5870f03d2 0x1d437541e98f4a) (w 0x1dc42b683a507ea 0x20b41e58b6b03d2 0x1cac41485ab0e7a 0x20e43d2882103ce)) (q (w 0x345c37741e98002 0x127427881dd0a36 0x332c06f86250f8e 0x1e944108b23103a) (w 0x79c16c833d05ba 0x20d2375c0e3101e 0x34341c541e983d2 0x1bac1a288250f8e))))) (q (q (q (q (w 0x1e9441081e705b2 0x38c40780011072 0x7a62dd81e88dd7 0x1c1c4e282410dd5) (w 0x20e40f4880b015e 0x7a612288350002 0x7a60f4873d1059 0x20f2120c46919c1)) (q (w 0x147424d41e983d2 0x202c2e081888dd7 0x1c2c3b680af163e 0x7a441a8b4f0e46) (w 0x18ba0c4c0011072 0x2a0c3c4815f0cee 0x204c18b8cd483d3 0x35c377c2450ca2))) (q (q (w 0x1e945df88208e57 0x20942a788188e7b 0x1cf4676881d0956 0x1e944108189093a) (w 0x204c18b86ef048a 0x1cf600088390ca2 0xda40dd8cbb0f8d 0x2cfc1848ad901e2)) (q (w 0xc5c39e862d08e2 0x194440982450dde 0x1cac16e89c50e66 0x1e9441081e703ca) (w 0x27a2071c0e3101e 0x6ec514883d0d72 0xc2459f836915b2 0x20e40f28123062e)))) (q (q (q (w 0x38c42081890002 0x11a440e84710c5a 0xe2a0f3c7a51042 0xffc039814f01f2) (w 0xc344e682d10456 0x1a9c293852d0612 0xc5c586849d104a 0x20840f281e70246)) (q (w 0x62400088390f4a 0x20e420c80e31082 0x1ae454640e38002 0x1c2c05741898312) (w 0x21040c488350e46 0x20e4071880b0c8a 0x192c40989270002 0x441c8647105a))) (q (q (w 0x2be2158d208003 0x2f82071c42112f5 0x18d44dc41898c62 0x79e18a8b2083cb) (w 0x3212122c0fb113d 0x10746a2438b8c7e 0x1bbe3218b7e8833 0xb2a395c5b7116d)) (q (w 0x19b433a42cb8c82 0x1cf600a8ad68ceb 0xac23d2c66d1825 0x1ae45a142b18386) (w 0x1dd62e387748f8f 0x3092405c1cd17a9 0x71c614480f8c86 0xd2615a83489027))))))) (q (q (q (q (q (q (w 0xb1a40ec3151611 0x14ea162c2c504d2 0x1e92163c537080e 0x190c60545378d6e) (w 0xfd401a8bfa8a77 0x20860628aa88f4b 0x2aac24f8947167d 0x20a663e8194904b)) (q (w 0x1484356482d8d26 0xeb2418c61b0bfa 0x1ae450343ad8002 0x20e62328560906b) (w 0xb7616e81d50ad9 0x97c1318299148d 0x2402165c2090596 0x2106324883d8ca6))) (q (q (w 0x18ba44fc8f1175d 0x8ac12f48b78cda 0x45c3a5492780d2 0x1c082497b8242) (w 0x40c5f649b9801e 0x128a4f4c48b139b 0x7440b549ef88de 0x315a0b5c1b70372)) (q (w 0x3a40a64a2981ee 0x1cfc6194a47822e 0x237239fc0fb0c86 0x2022546c5110a16) (w 0x2a3654687f90a12 0x2aa6322864b1121 0x2b5e324864b1101 0x2b5c446865711b1)))) (q (q (q (w 0x2c7e6358c869613 0x2b82552c5cd1549 0x1572590c621062e 0x13c434a4b2399ca) (w 0x15402c84a0967f 0x12402684a09687 0x2d3e1e58aa6809b 0xe3a449c3b71125)) (q (w 0x325bfc7990e76 0x2e7a5c4c46308ba 0x17943464b9f8d72 0x43934baf9132) (w 0x2bd60008af48e4f 0x12363c0010d8d 0x436640058002 0x1b4600086d08d9b))) (q (q (w 0x1c5a38ac0010e29 0x438947178002 0x99e00082668e27 0xfea4d8c0011361) (w 0x17ec47f40018002 0x3c445843fb8bee 0x1040d145fb81ce 0x12cc29c4bd58342)) (q (w 0x2fb624f844117c3 0x31da50bc5b3142d 0x18c46754c0b8b86 0x30406181a09827) (w 0x2c842dc8c768183 0xe7a612c1230187 0xc6c3954c2981f2 0x216c0fd8a7a98af))))) (q (q (q (q (w 0x31ac1168cf298d7 0x24044468a1711ea 0x18746114c6b91b2 0x1b0263ec5b918ea) (w 0x2b1463fcceb0c62 0x31ac29f8c7d110e 0x193c32686450ca2 0x71c288869d0bde)) (q (w 0x23ba63ec69906ee 0x221c0fd8c858fa2 0x7ec4274cbb90aa 0xbfc4c34ccb919e) (w 0x18742cd86290cce 0x33862db83cb18ea 0x338442381fb1109 0x29ec65d8c831996))) (q (q (w 0x19143288c6b18fa 0x1a742f7864f0c9a 0x31ae0e3851106ee 0x1e7a3f4c5c30fd1) (w 0x71c1bb8c6b1782 0x1b8636386e08f3f 0x1de25e0c5bf192d 0x239400b800d0026)) (q (w 0x11c4094849c98d7 0x32ee20e83f098fb 0xebc0d48c8b004e 0x984014825c99c3) (w 0x1914323890484bb 0xa44147819499cb 0x33be1898b0699db 0x33c6090804d0295)))) (q (q (q (w 0x4845a1804d12e1 0x33d60918a8099e7 0xd7a67cc20f0b01 0x28ea684c26904e6) (w 0xf5c2cc4d158622 0x27146684d17845e 0x3dc1898b009a43 0x349e1bd86b49603)) (q (w 0x34de213841f0ab5 0x122269ec34519a1 0x2ea269fc3b701f2 0x17342538bbb0b66) (w 0x173c20684090806 0x32643168ae88807 0x190c07d8c6d05da 0x165c02c85948813))) (q (q (w 0xc2a206c5cf0b9a 0x3140a94d458246 0xb243174d5382a2 0x17762ee89b09aaf) (w 0xc226acc5bd0cd1 0x15aa640c3071902 0x3e40a94a999532 0x357642588709ab7)) (q (w 0x26de2bf89b70af9 0x172e2e785cb04de 0x357e07480f70e5d 0x2b0a6b0c4691891) (w 0x16ec1604ac380aa 0x129c46a8ba91ac7 0x173c13a85cd04de 0x9d41378d629753)))))) (q (q (q (q (q (w 0x2a246a98c289ac7 0x235425488e503c2 0x53a419c8330796 0xb0a614c11701d6) (w 0x9bc127824d1066 0x165c5d488c304ea 0x17346b18595081a 0x9d413782c10b9e)) (q (w 0x1944444424d9216 0x16541168367049f 0x173c2e685b90b2e 0x9d413782c1049a) (w 0x20ce0918150849b 0x2ea601a80c7073d 0x52c07880e7073d 0xc4c39f4d6383b6))) (q (q (w 0x17345a4473f8592 0x277c24e4b498b9e 0x359e08d89589acb 0x241a6b4c05707b1) (w 0x35ae156844f0c32 0x35b648885310d69 0x17342e8851d0d69 0xdc46b688009adf)) (q (w 0x17342e8836906de 0x35c632388fc9adb 0x17444244d73849a 0x18c44b548498b9a) (w 0x149418c838692d7 0x1aec35786ad0cd2 0x9e413a85cd0ba2 0xfe43bf8d6a9aeb)))) (q (q (q (w 0x1a041d2879500fa 0x17541a384cf1792 0x21c447888c30b42 0x18dc3198635120e) (w 0x35d447283210cce 0x25ac487824d11fa 0xe3a6b5cd731216 0x3cc1b24d759302)) (q (w 0x9bc6bbc2eb05de 0x193447e4d7984f2 0x35ac488824d1af7 0x35ae3108306849b) (w 0x43a6bec07b07ed 0x1b840304005800a 0x9bc12682c080c3 0x8fc160410f84ea))) (q (q (w 0x1b8613a826f049b 0x215c6b985c31215 0x1282087c10f0dc2 0x33d41c346e1823a) (w 0x9e413a851d1ade 0x16466f4d73997e 0x35fe2fa89b099bf 0x23f26c0c6551111)) (q (w 0x32344874d838caa 0x241c33086311b0b 0xc6442b8a2d10e2 0x23c431985ca9b0f) (w 0x361e51683191b0e 0x8da6c4c6310cc1 0x9d42e68597081a 0x1494356440d8b9e))))) (q (q (q (q (w 0x360a6c5c5cd0ba2 0x361c4448321081a 0x1934488440d8cd2 0x31d447e86b71b07) (w 0x173420686bd11ca 0x1a9c24e4d878b9e 0x187c31083091b1b 0x1fa40f987209b1f)) (q (w 0x1a045e4885708fa 0x23c42ea85a11096 0x23f408786670c66 0x241c2e785cd18ea) (w 0xd1c53788c3099e 0x361c4878a8f10e2 0x43c18d8d80821f 0x173c2e68c7511fa))) (q (q (w 0x35ec5a4824e821f 0x43c47286bb1222 0x212c42b410f881a 0x21c41a38907021e) (w 0x43e6c3890f151e 0x23c43198c230b95 0x1f7a087ca8f021e 0x133c26988c302fe)) (q (w 0x170c42b417f898a 0x2f44438440d821e 0x8fc137833d068e 0x354c39745cb881a) (w 0x1f7c03d8c6315a2 0x71c0e687bb1002 0x21c22e7c1bb039e 0x19946a786311b0a)))) (q (q (q (w 0x16f44788907081a 0x194c47e47bb821e 0x1f7a3f4c10f0b6e 0xcf41a581f315ba) (w 0x35b41118b271532 0x28d443885d50572 0x35e449581668fbf 0x48c5e882c906ca)) (q (w 0x28d443887df1112 0x9e4137890f02fe 0x23f4206823f0b3e 0x196c2de88f10b6e) (w 0x241c3f488d50f76 0x360a0bfc5cf021e 0x16dc47e817f18a2 0x1aec6c5417f821e))) (q (w 0x173e2db810e84df 0xe1c31b85cb1ab9 0x9bc61e88f1121e 0x1aec6258c510d5e) (w 0x9e413a85cd0ba2 0x5fc472840d120e 0x2ff 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,517280375533227856185089708673299401293830),(1,136904701288617),(2,25994340227052891329839108),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(38,122060220211335),(48,2435051291319650533380),(68,936835043887792261),(74,1121523314164293729),(75,66800826099900788803485832),(87,16913375373),(89,8523251547150365376681),(93,1121513419298078868),(96,86441664369572614550757395),(97,1121523313090568342),(104,1491011),(113,125359158239381),(126,2924865),(135,16712032488),(149,140754199961781),(155,67),(160,828762948696703111),(174,1153058410180960485),(176,9371806272641328963731),(177,15348200035464847687728),(179,73752887540551840397705364),(181,549711270910478344306795102350),(185,13134644792564009181220),(188,837758051981418645),(190,9445746397715132317841),(191,140204444573880),(196,1148557009912430780),(206,5760439563852157033776580529463316),(212,1098995421161300116),(216,2287643989510319243286),(233,106389051217826614903808017),(234,2924853),(242,1121517267924459668),(243,1121500773102297223),(244,42208100637574250414168774627279741083),(265,810742502202318980),(266,9003056068993060610181),(267,1026915284316102788),(268,1026919682362613892),(269,1026919682631049348),(274,10847144912193109417990),(283,819750800968704134),(284,1035927981531660455),(285,1035923583082487942),(286,1035927981531652230),(288,1139534415213011092),(290,99515802632276),(294,97318457409577),(295,15772074111),(298,9003056070092773425261),(302,8560118009301034123397),(306,16711590057),(307,1769972931565568044),(319,126941195826498353548787724),(322,101167217770629),(325,810740302977540228),(331,128452426897000134244352014),(335,139654017433777),(341,16040902799),(344,175925014814737),(354,11879645328),(355,1144037465621446814),(357,38884624962770200765417829327782944904),(361,1144019320726470803),(362,837769598330101906),(366,3837377668280903565332),(367,11363757346091306352669),(372,846777897163456660),(377,855785096552554646),(384,950363987329343638),(404,1878035133500973082),(411,138554371571901),(412,140754200461541),(416,1441220604194979871),(420,563012082002665504),(424,8633927506343123763357),(426,9335106447525364908189),(427,1445724207111176252),(432,138551150149807),(433,138551150149788),(435,1121523314164293758),(444,5152336224795645226789932918554772),(445,9408893424920318804130),(447,1121496924476006559),(453,125908847075538),(460,238057085599776),(462,887298196832829572),(463,896305396087570564),(464,950348591616016516),(465,124804368744580),(469,1459212463857246212),(470,30225949706249592599789572),(481,1026937276964839556),(489,122060220784775),(492,1035945575865442438),(509,126452360929359),(511,923326993851793540),(513,1058472921393995861),(514,932334193106534532),(516,959370087072440480),(517,986377388634980484),(519,119860593524899),(524,1153060607123661005),(539,124825649582289029129879566),(569,9224371956933029240979),(570,981902380739747986),(580,120960574849172),(583,9445872506202152935572),(586,127557309071529),(587,569517405619501529370367164550),(600,1860038329325281306),(603,1144052860663341242),(638,8265136760400524206236),(639,1135030266232471708),(641,959375034069352613),(667,9408979025203169960124),(669,8597151129379880214690),(681,15369674899),(690,15436906723),(695,107598382910851808959569961),(699,5192923331459341344516256164389012),(704,1062977070777794724),(707,131401304367238),(712,1121500773102272671),(721,126451958227045),(743,16712032487),(750,20771479616327491572077834781940203566),(751,13429734148748914294828),(752,13429788191944442740780),(757,130307430383788),(758,138554371571884),(765,1116979029250982008),(769,139654017630414),(770,139654017630382),(771,131407076245678),(772,139654017433774),(775,118211594469559),(776,14130714927699797540944),(821,139104932864169),(826,9408969982265559056532),(827,1144052860663316666),(829,70427862038360933633769640),(835,136901613240372),(841,1153060608667254972),(843,1148536116574019782),(845,9445881507354093740192),(848,42706621983219080275587093130988535940),(867,1751936540138848260),(868,1121531005711491109),(869,1860020734991491098),(870,1787965337157812228),(871,9187541525778134745284),(872,1823994134176776196),(873,3318039),(874,125908847091925),(875,7748447747163028619411),(876,229252201357332),(877,1121512867863978068),(878,136904768659639),(879,11843318661460032880688),(880,122060220711071),(882,9002961468658854166676),(883,3318029),(884,3481873),(885,1148541614467727558),(887,990909030104211589),(888,120960574922900),(889,3514653),(890,3416349),(891,227799103071321209012989624332),(892,139104663568468),(893,3547421),(894,3383583),(896,17181909221),(898,3252519),(900,3449129),(901,3481897),(902,1148541614467629239),(903,3547433),(904,14352044320389790793794),(905,1783483730447679532),(906,1819512527466643500),(907,1842030525603495980),(908,14794766178158820032578),(909,14942340130748496445506),(911,860220517733629972),(912,209460522156052),(915,2150128559605231334346751075393563),(916,3383607),(917,139104932913336),(918,3252549),(919,129202415255684),(925,3547457),(926,959367887847751827),(927,8412674664949647474820),(928,756685010740740136),(929,1026900988382969956),(930,14610298737421724516418),(931,954843394345042004),(932,1134987379439861884),(933,1143994578694602878),(934,80273342496880),(935,1013427027905642644),(936,3449173),(937,828762947488833684),(938,1148554810553598177),(939,963850593599782998),(942,819735405523927094),(945,3514721),(946,1035908187637710950),(948,3416421),(949,3449189),(950,3481957),(951,1148544913673740471),(954,307042076661112988414421516332),(956,1008886589873487968),(957,1098999269787607236),(959,3481969),(960,810728206269186100),(962,657604719426961424),(963,9445746393866908729503),(964,100067639189659),(965,828762948696875143),(967,229256563753020),(968,1387164214124421140),(973,1153045214363123867),(974,1387164214594281513),(975,572010483016966175),(978,8560316187477793742984),(979,8781695141208258961583),(983,1441185969645805597),(984,138548934582325),(995,9408979013657022865618),(996,1044962121103302792),(1000,16711983287),(1001,1117012568181407864),(1013,711649014467035166),(1017,968387732627292295),(1018,83021986971678),(1029,68725986803741),(1031,579420320474669516182225436829),(1033,572017632325533727),(1034,887309742778802308),(1035,382835108606115869),(1036,101166412464278),(1037,1116993323036344440),(1038,628948804001783746175322800278),(1040,118210788761747),(1042,532374065510010513126495125558),(1044,71637267518359673010102420),(1046,633901773084911518938060529812),(1048,9445881518349948297423),(1049,968375087236645000),(1050,1148557009174143198),(1052,1153045214430232721),(1054,136354877866071),(1056,16644882519),(1060,1153061708111814871),(1061,4612194980714644938793),(1073,14647174191377277050886),(1074,8560329705973257527465),(1085,1441205211233746975),(1086,9408893443614701092999),(1097,959381083127947397),(1098,77380587633871627382128813),(1099,981901280825409620),(1100,77380587633871626778149068),(1102,9445872501804441968788),(1103,1026940575633997924),(1104,125908511531156),(1106,631420148985217471730276384918),(1107,8523395679379461947524),(1108,959359089606967336),(1109,954849442665644116),(1110,77380661434346623051677854),(1112,1116972980930379896),(1114,1035926878865449012),(1115,9408979022453182972082),(1116,139650191056927),(1167,1441184869798633501),(1168,123159665344633),(1169,626473226892776360600414953525),(1170,554664542999747723825853546654),(1171,8560118013149324804231),(1172,118211594543254),(1174,6383316631413488566420),(1175,1044961022799683748),(1176,3023205),(1177,3416445),(1178,14056855885013754445856),(1179,42540468506035234244706733728592011414),(1180,1071984270166614182),(1181,1153061708313116883),(1182,544759509646406076895413289100),(1183,1148557009912430812),(1184,9445881522748330311893),(1185,140202162667679),(1186,3383679),(1187,101166009729078),(1188,87970997764241),(1189,1441185968370745361),(1190,123709488226454),(1191,1121513419297685637),(1192,117112082702469),(1193,138003004956805),(1194,3121521),(1195,134702322122872),(1196,1013411081899655304),(1197,120960574963893),(1198,633899053149391350708130742356),(1199,8560320698775009263749),(1200,9445881522748867182780),(1201,140754200363221),(1202,1148557009912398008),(1203,67706634867760089721995304),(1204,101712879058984),(1205,140204713124072),(1206,73752739705359132359704672),(1207,3449141),(1208,7932847631706153353351),(1209,9408668240539762811030),(1210,140754199969961),(1211,9408668240540568117398),(1212,3416405),(1213,1144032512986611838),(1214,9003074083391570215081),(1215,1044962122311327910),(1216,2629941),(1217,15348127970173423058976),(1218,163281033789460),(1219,127008023134358),(1220,140754468937912),(1221,623995532539951397781544075412),(1222,139102516822221),(1223,9445881522748867313852),(1224,14899929223),(1225,140202162249863),(1226,1148541614467235975),(1227,4685968442362444513312),(1228,9408979022453115945148),(1229,175932665479228),(1230,18740564052032768300023828),(1231,81919253839900),(1232,959359089606295592),(1233,756686656652083240),(1234,136905640345652),(1235,136905573728425),(1236,1116974629257904180),(1237,1134989028035821620),(1238,1143996227424780340),(1239,81921133150260),(1240,262470492037476332793191841836),(1241,968383332164452484),(1242,134704604430486),(1243,604186074354943536044875022504),(1244,954862087519248519),(1245,139654620708951),(1246,716158662482231432),(1247,1139527817807241364),(1248,127557107761288),(1249,1053947328648847525),(1250,3416373),(1251,101716167950390),(1252,14430126215),(1253,117111746961555),(1254,7859209291242790887558),(1255,1139534415078768836),(1256,76473782561664169179316385),(1257,88521222914078),(1258,1044936279962443912),(1259,1053968221987332231),(1260,1013396237888684168),(1261,1013428126947205270),(1262,1144051206965936168),(1263,950360688727212182),(1264,9335052421375286984858),(1265,1148557008301629628),(1266,1153061707440586911),(1267,5172588908726744346357628562178184),(1268,604181237950603219490953248902),(1269,1143997327339405366),(1270,3121461),(1271,999919528229519510),(1272,169882935853116),(1273,4612100382582011887636),(1274,34155880916661280966967316),(1275,3121473),(1276,1711436584387518493),(1277,117653515935785),(1278,117111746961556),(1279,1441221706256875551),(1280,563000535117430816),(1281,176475643224084),(1282,140754200461493),(1283,1153061709319880926),(1284,2531625),(1285,4169419057209629024294),(1286,623995532908949338447685451972),(1287,828755250907422853),(1288,1441184868859117585),(1289,9335106447525834768546),(1290,262473514794756239832709087236),(1291,130857387729111),(1292,1139531116677685405),(1293,76473561146694288360972484),(1294,13134550210372348321833),(1295,9224471039422762541239),(1296,89464680070535919931039782),(1297,9335151503865624019122),(1298,169333179719700),(1299,1026920778988101686),(1300,828761847977091205),(1301,279256165802835988),(1302,1153058409375260853),(1303,1441214007326613536),(1304,1148555905367113890),(1305,176480005750844),(1307,175933739204640),(1308,1121489226619396244),(1309,9002857885867559002276),(1310,3547445),(1311,13614134027244725207072),(1312,9482747975546707083364),(1313,1157565308677881968),(1314,1157562001888608368),(1315,968375087102427283),(1316,1026924631305814181),(1317,10920981453922841731110),(1318,2924841),(1319,97020466474680590499446801),(1320,8560113498003617153156),(1321,9002839869819446468756),(1322,73751264213560905203613829),(1323,1121499673590669476),(1324,1121500773102297238),(1325,9335097462319832473764),(1326,1153061709319880894),(1327,208915598770229),(1328,9408965508355497320607),(1329,9482747984896851370134),(1330,9224471039422963835027),(1331,63475173286816934754680979),(1332,64383048328718116948459667),(1333,235299515310100),(1334,7674566190327676371077),(1335,136904768659640),(1336,139102516822173),(1337,1134986279256465449),(1338,1135044007711178792),(1339,140754200363177),(1340,101165137297441),(1341,279256165802868768),(1342,1711436585461653596),(1343,136904768659625),(1344,122060220833942),(1345,1099002567986733211),(1346,1135011022027194523),(1347,113260906021007),(1348,101166412464276),(1349,136900540366996),(1350,1144031963700273247),(1351,16712007861),(1352,623995531322313148935049543828),(1353,8302025743298779676831),(1354,136904768790712),(1355,230905831325756),(1357,123159664394295),(1358,140754200207544),(1359,139650795937950),(1360,1044962122512515238),(1361,1121523316177813670),(1362,9408915964908889538722),(1363,123709756727494),(1364,17047142521),(1365,118210789040275),(1366,9150553435095270719608),(1367,9445881521098324426911),(1368,73752887558569537844977832),(1369,896317493198864519),(1370,828761847171096613),(1371,139654017376430),(1372,66497856833789775383339156),(1373,136904768659637),(1374,136905574113464),(1375,69521167673649961752740008),(1376,569516195697485668369336287366),(1377,101166278246535),(1378,140754199961769),(1379,9002839869819446362245),(1380,1153060607928934560),(1381,118209849516195),(1382,9445746396066401747101),(1383,69520245219352135872159912),(1384,101165808459909),(1385,1711436585461653564),(1386,1148557009039925461),(1387,14362787961),(1388,101165808402565),(1389,136904701681848),(1391,8523251547150365376687),(1392,8523224525002509721750),(1393,105014636109975),(1394,1035944471051493460),(1395,1044962122310688903),(1396,117112082825397),(1397,37783101313563760603562032),(1398,1022420481855627428),(1399,1022418282630906004),(1400,118211795779765),(1401,9445800442560800989344),(1402,3166850113202627131669033295454382120826470417),(1403,1148541614467629206),(1404,8523224525002509566087),(1405,1144019321397559454),(1406,1711436583582269469),(1407,1135011021691650204),(1408,1031424932129947781),(1409,1076461478293684399),(1410,77380661434325732129390767),(1411,828762948898250902),(1412,16644751542),(1413,1044962121102721159),(1414,1148541614467727510),(1415,963870386419851397),(1416,1535761561820725280),(1417,9664077865),(1418,9482639885311252005000),(1419,11806488197315359408159),(1420,631420148985217473379543826582),(1421,8781650092015765151889),(1422,5192928284428055190603983178080418),(1423,309519165960709828213360525348),(1424,1103508914581086358),(1425,1153045214430617760),(1426,9002970490149545255045),(1427,309519165702405850142901403680),(1428,77380661420841874503745735),(1429,17047683159),(1430,1135007172124975158),(1431,1153061709118423103),(1432,86871083065377),(1433,140200014946463),(1434,77380587570812985120686244),(1435,87421241950353),(1436,125355601207437),(1437,1026937271394050132),(1438,98966516506685),(1439,76473782561670216627486877),(1440,7859263343234412232836),(1441,122060220457095),(1442,824257697989820468),(1443,1441182120885346333),(1445,9445872506201682968733),(1446,270245117921886240),(1447,127008694296791),(1448,9002857885867424759941),(1449,1878069771674361916),(1450,1445724207446794300),(1451,4612194980714644840480),(1452,122060220809351),(1453,15385147569556574478372),(1454,130307430383781),(1455,1153061709319749822),(1456,10921224649951651635236),(1457,123314603042287727034376258),(1458,138003139313814),(1459,1441214007192395808),(1460,1657386792460812336),(1461,15503909011),(1462,1117018059497611305),(1463,130307430523052),(1464,77078171589914098054824056),(1465,9445872510600199241915),(1466,1148536116573946015),(1467,936862535100989575),(1468,990910129817165981),(1469,77380587633871627382005948),(1470,140202162667727),(1471,209461126332464),(1472,9150589481488032718968),(1473,136354877923448),(1474,1117010918443573368),(1475,1144034165945630846),(1476,8634089656273022886021),(1477,968383331761438748),(1478,122060220391559),(1479,13134644792564009181252),(1480,1139534415481462938),(1481,208924121587772),(1482,114857251049340192068108348),(1483,118211594150023),(1484,968387732626989206),(1485,9150553421901131186296),(1486,13577312605488242360361),(1487,9408979012007553851551),(1488,208915598639163),(1489,9445881522746920722591),(1490,9298163434072474353694),(1491,134702322122836),(1492,7342691439533838475398),(1493,8228216230858358964254),(1494,108312969494662),(1495,77380587633871626241147053),(1496,77078319285482020820205758),(1497,7932955736241568268447),(1498,140202431144134),(1499,1148544913002610895),(1500,70730204196258027511496836),(1501,981902380337037398),(1502,31434358922440823179313160),(1503,118211594346631),(1504,136904567087273),(1505,9335169515514481582200),(1506,9150553435095270621214),(1507,74961333834901890245099640),(1508,37783101295547712826540085),(1509,127008492937429),(1510,1044962121573073032),(1511,75869098218849482701185192),(1513,77380661366798129219485894),(1514,86441664369572614550798343),(1515,563009331210453024),(1516,1337626270712234020),(1517,8228216247351033626654),(1518,101165808402567),(1519,9408807852679108116639),(1520,9371954918371362455710),(1521,140753260757118),(1522,9297978721614351212598),(1523,1040449725516660871),(1524,119860593524848),(1525,75264266387694584629477544),(1526,628941248031114869486241693846),(1527,2292179711696774801765023678332960),(1528,118211795656837),(1529,73753035317191154129731720),(1530,127008492937366),(1531,118211594543263),(1532,1044949476047986823),(1533,8560316187477793636484),(1534,70126220951332925597876358),(1535,8560298169780749336712),(1536,1044957722989609096),(1537,8560298179126598172808),(1538,127557309087877),(1539,8560316187478465282246),(1540,31131869213120133549252630),(1541,136905573720233),(1542,73753035317191154398240964),(1543,131407076245695),(1544,9445881522747927675086),(1545,16980582569),(1546,936857587298787463),(1547,2029358041783033126934),(1548,112713230590085),(1549,122060220588167),(1550,981889732597473426),(1551,1053966022494265479),(1552,12987449133546267705376),(1554,1121523315238166697),(1555,4685968442361504858143),(1556,968391030222250120),(1557,139654017458350),(1558,75264413966151874183225470),(1559,9408961004756541432034),(1560,1441205210763886623),(1561,959367887847833764),(1562,1153045214564835488),(1563,1153045213557817503),(1564,549707643026093256057979797638),(1565,139104932864184),(1566,1148554810553540792),(1567,756692158707171368),(1568,9445881521098660233422),(1569,5192923331761572835453108523466949),(1570,604183654732200676539210399892),(1571,108314244595845),(1572,123709488251039),(1573,1148554809546907832),(1574,6198808617041080418325),(1575,1013411081765437588),(1576,140204713124024),(1577,9445872506202152755387),(1578,122060220809399),(1579,139104932913335),(1580,968382783885336742),(1581,111225344855152483302244369),(1582,950348591616041092),(1583,16711983288),(1584,828750303037816967),(1585,101165741252743),(1586,14093884491596093440062),(1587,968375085692944519),(1588,1049447026616762533),(1589,1008926177124515936),(1590,101165808386183),(1591,604183654732200676539210301572),(1592,7859159753297432559764),(1593,756691059061342248),(1594,9187550532977523703905),(1595,1121530463204597929),(1596,1121526065091354820),(1597,118211795796118),(1598,122060220588179),(1599,1157564758922887337),(1600,69520245219352135872135336),(1601,1121527164602982497),(1602,1121522763334205540),(1603,13134590746619634556964),(1604,122060220833927),(1605,1098999269653364869),(1606,563012082606710825),(1607,1121517267790217349),(1608,1121523315238346888),(1609,968375087236456583),(1610,122060489285767),(1611,136904768790711),(1612,73751743860435318383739014),(1613,8560329705975069728903),(1614,3394583752918306299933),(1615,9445746397716004937877),(1616,1121530463137497257),(1617,9371954918370355814558),(1618,633902378470239620021729198242),(1619,139104932864183),(1620,5192923331761572821935160869372066),(1621,1153045214564941983),(1622,75264266387692935362035880),(1623,139102516387973),(1624,120960574529669),(1625,1013431976714305681),(1626,1013431976714281105),(1627,9002839869819446468741),(1628,562996686826504221),(1629,995408230879887496),(1630,1148545463832297679),(1631,140202162692255),(1632,4462669916623847844076646281920645),(1633,1013430876867518624),(1634,122060220711095),(1635,9150404814658904178836),(1636,9445881514501254799550),(1637,8412679160296561352741),(1638,1031438677165801605),(1639,125908377288852),(1640,1387155418501259293),(1641,70126147096801536703266948),(1642,101166412382356),(1643,9408879933364501004454),(1644,76775054668776904833876118),(1645,1153045214564941981),(1646,1044962121572974728),(1647,118211594215559),(1648,9002970490153370960005),(1649,238048294379540),(1650,17047535737),(1651,1148557009912316094),(1652,140754200461543),(1653,16712106153),(1654,8744747577974843482260),(1655,100617462079638),(1656,999917325514866823),(1657,122060220252295),(1658,122060220833975),(1659,87970997764229),(1660,8707908163811694452869),(1661,40546261376989397139897642915099639940),(1662,16711999669),(1663,633902378359523121837267746975),(1664,136903493353641),(1665,16711852201),(1666,169334790389813),(1667,636377653753746569048830156948),(1668,103915929854108),(1669,139102651064525),(1670,139102651064477),(1671,122060489285782),(1672,1044962120297414791),(1673,87970997764231),(1674,9002857885317668872356),(1675,8560329705974398263431),(1676,123709756727431),(1677,123709487833223),(1678,1013431976714674336),(1679,1031438677636071560),(1680,1878047777884643357),(1681,125908847075476),(1682,125908847075509),(1683,631424986680973997978596769954),(1684,120960709206197),(1685,118209647952019),(1686,1098999269652856979),(1687,127008023158934),(1688,117110136447136),(1689,123709488226439),(1690,125908376780947),(1691,1067476821644779680),(1692,999917328065110165),(1693,13577880060690558484521),(1694,169330495365149),(1695,14765695109),(1696,1711436585126035509),(1697,127557309087913),(1698,968375087236792486),(1699,114362498449541),(1700,1909594968730337333),(1701,76775091584784699926102177),(1702,101167351988359),(1704,17181909173),(1705,101165808377992),(1706,70126220762173494038659208),(1707,9224471039422762508469),(1708,140754200338616),(1709,959367886438203525),(1711,129204764188806),(1712,123709488275615),(1713,60150036978055297937506438),(1714,8191322743814277611670),(1715,1013411083510341768),(1716,1035945575865442455),(1717,1103486374659940518),(1719,1148547112696996030),(1720,15772467321),(1721,1148547112696996053),(1722,169878707732528),(1723,623995531137845708197954158756),(1725,15772467327),(1726,127557309087889),(1727,18777597050402363529304283675741339692),(1732,140754468937960),(1734,9482774990003283419286),(1735,77682892853217634901483670)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753178,get4 s2753178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x76408e8ad9114d 0x24442e78d7a84df 0x195c46a417f82fe 0xc6c44483870a62) (w 0x17444888be30d5e 0x197c13c82750b9a 0x2b4a087c10f02fe 0xc6c127427596fe)) (q (w 0x5ca087c17f021e 0x7cc2c2417383f6 0xb440928a6882ff 0xea42b6424f88da) (w 0x88436641fd83fa 0xae430c42218e26 0xea615c838e84f3 0x2122206c22305ed))) (q (q (w 0x104c30c45cb8d72 0xdd41b687148827 0x43c322890a86eb 0x2b64026872e8b9b) (w 0xac0a9404d82a2 0x174630f8c488b9f 0x196e08786491215 0x357c30f81dd1521)) (q (w 0x31f4559849d009a 0x1c3418982c90246 0x1366b7851d0b96 0x134397c64b1111) (w 0x23f2026c10f1216 0x323447886470806 0x35c2201c10f1216 0x1274316831715c2)))) (q (q (q (w 0x43c485851d0246 0x134438840310ae 0x243c4838d731186 0x43c485872f0b96) (w 0x1734488865b11aa 0x874525404d91ca 0x172e07c814e8807 0x12ac4618d2f1ae1)) (q (w 0x196c46a8123009a 0x242c397810f1216 0xb44533404d821e 0x17360e7894a821f) (w 0x185a32dc0e10d99 0x2e7a218c4350862 0xd2c57e472f8a4a 0x1f7e35c8b5e8f77))) (q (q (w 0x136638c875909b1 0x1c660fd834505c1 0x2c623accb330ff5 0xc4c164830b03da) (w 0x3a43bc47e9809a 0xc2c65b8a53046a 0x23b418982c90fd2 0x1ac3a447e991c2)) (q (w 0x1d663ac88829003 0x1c4a424c3130615 0x8d42cc485790c6 0x2226189888e90e3) (w 0x230e0fa834305c1 0x1d1246ac5e50b09 0x1c4a26ac4d50992 0x352472c36b06e6))))) (q (q (q (q (w 0x105c209416182c2 0xbc145441389b2 0x104a478c5850517 0xb82209c431095a) (w 0x1d22218c1f5069a 0x179410944ad823e 0x9ee026827a91fb 0xd52483c04d126d)) (q (w 0x1341a84355809a 0x242e0268a0c86a3 0xdea487c04d1385 0x134509437b809a) (w 0xde602683789223 0x2c62495c04d1639 0x1344524937809a 0x36026800c914b))) (q (q (w 0x5a009c04d0025 0x13443e4017809a 0x203e026880e90fb 0x275a4e1c04d1771) (w 0x13465449d7809a 0x284e0268cac941b 0x2faa51ac04d1949 0x13460f4a67809a)) (q (w 0xb2e02682ca94d3 0x349a54cc04d1711 0x44c3a4404d809a 0x21ac3ac88ec95bb) (w 0x2c6600687808eb3 0x2c7600680170eb9 0x345a4c0170e91 0x2dfe22f845914d2)))) (q (q (q (w 0x2e2622f8459170d 0x3400b80130ec9 0x2ee62dd83ee973f 0x5c58cc0131631) (w 0x3400b874097a3 0x2fae1c2827a97c7 0x2d2600680131691 0x307e19f83430e29)) (q (w 0xbba611c34b0f95 0x6da652c1ef03d6 0x75c3d04ca98556 0x76c3d14cad83a2) (w 0x32b622b8cad0f8a 0x1572424c22b1091 0x3c43bc4cb78d72 0x82468a4d2781ce))) (q (q (w 0x107c1f94d158c82 0x12b6256888e9a9f 0x7fe1a181ff05b1 0x2f8a6aec2d115c1) (w 0x357e5648be38026 0x1f9a58ec0131639 0x17d430b4d6d89a2 0x14642918bd09adf)) (q (w 0x35ce146827a9ae3 0x35e608d81d90299 0xe26bdcab70b2d 0xdea6c0c581015e) (w 0x360e183825b0506 0xba46c1822d1081 0xb2440d8073040e 0x45465387489b07)))))) (q (q (q (q (q (w 0xecc1f84d85823e 0x206c49b4d8788be 0x206c42488b09b17 0x25d2424c0f701d2) (w 0x1adc4b04d918d76 0x20ec6c18cd492c3 0x360c16488489b07 0x2126253864f1236)) (q (w 0x21264248637134d 0x36446c1c64f10f1 0x1294424887510d6 0xc4443a4849894e) (w 0x212625388490632 0x22c26c9c95515a5 0x1f4a6cac1130232 0x118c3e94d9789be))) (q (q (w 0x179413d4d9988ba 0x366e15e8b268bcb 0xb0a6cec4911611 0x244457682cb14b6) (w 0x170412f82630532 0x296e4248d9c8597 0xb2e104807d0595 0x30ba576c1130eb9)) (q (w 0x17b26cec5b90bfe 0x367e2c1857f0846 0xd46079835105d1 0xff421c83c307f1) (w 0x352c2ac43c397f6 0xff4200841f0ac2 0x6226a5c8990d1a 0x23826d0c5370bd6)))) (q (q (q (w 0x99452d4da38c9a 0x17762ed85dc94b7 0x1e026d2c6bd12e9 0x13bc00b4da78226) (w 0x354c3c04da989be 0x21826d5c1dd15a2 0x21264248a5b0cae 0x10ce30c84330c25)) (q (w 0x20d252dc0e91161 0x13bc6cb4dad8bfa 0x145c29087d29b2f 0x239c61e89169b5f) (w 0x137c6d48b189b63 0x2f426d9c4ef1633 0x18626dac4dd09da 0x44c3a64db7889e))) (q (q (w 0x2b7608c8adc9b73 0xfd41fc843907b1 0x1ad26dec3a51b77 0x1f4a6dfc1b70556) (w 0x4645764dc188be 0x464089874a95db 0x3716559839e9b87 0xf0c21c8c4707f1)) (q (w 0xa6411e43c387b2 0xa66131825f047b 0x35024cdc73b1335 0x27b626b8d3d13da) (w 0xfc26e3c939060d 0x16fc54a4dc9888a 0x372e28b87d2952b 0x221a6e6c1150615))))) (q (q (q (q (w 0x33fa6e7c6530cae 0xc844ba4cff8a4a 0x37463be861692eb 0x24e26e9c4570c2d) (w 0x24e618382cf154a 0x2a960e782bd0729 0x1f4a6eac6df071d 0x1f4a6ebc4dd09da)) (q (w 0x2b242ae8c3709ba 0x376e56488e89bb3 0x377661b85190fa5 0x26626efc2bd18b5) (w 0x37626f0c4f106aa 0x31926ecc8e903b2 0xcf40ca4c6586ee 0x37646ed8ddc9bc7))) (q (q (w 0x23826ecc8e903b2 0x1f9a6eec887194e 0x1cac3ee4de581be 0x37a667488869bcf) (w 0x2d7a6f5c5bd1109 0x19b43578ded888e 0x37c6152830c9bdf 0x1a4429b84b31639)) (q (w 0x84a6f9c66d0c62 0x13443f14df58512 0x37e62fc89b09bef 0x18e42be88fd0b05) (w 0x37ee03588b091fb 0x237a6fec0550b31 0x27526ffc8e70b56 0x20c57a49d580fa)))) (q (q (q (w 0x35ec2cc408382ee 0x35ee1e3859a95eb 0x23ba700c63911e9 0x286a701c8f30b4e) (w 0x1d46fd4a1b8762 0x38162d2856a9bf7 0x1c8c2e98e078eda 0x19bc27286949c13)) (q (w 0xda42c887fc9c17 0xdf61be8bea8b23 0x52a5f5c4f11331 0xc6c3324e0d8236) (w 0x184a708c88b1c1f 0x19bc5cf4e138efa 0x7746a58ac91646 0x352e3038a5c9593))) (q (q (w 0x2bce3468af31131 0x13c45644e1583ba 0x33fe0ec8cfe9593 0x2b646a680e70ec9) (w 0x54270bc31b029a 0x1d4a70cc31b0236 0x19c42f247538636 0xce631883388bcb)) (q (w 0x386e2f184f90d19 0x160a1c4c26d0711 0x1fba70ec02b0052 0x387e1b4836f155e) (w 0x76c5688b4502a1 0x388e20f88989c43 0x1a4a712c1dd0ac1 0x17961aa86910bca))))))) (q (q (q (q (q (q (w 0xd7a6a5cdef1a95 0x388c3464e278656 0x24c649882789c47 0x179260fc2b3183d) (w 0x13b46b84e2989e2 0x76435e85610abe 0x38b62ff87a69c57 0xdbc1b9886311c9)) (q (w 0x35fe2f98d7e90c7 0xe0c08d8ca914c1 0x1184046842c9953 0x38be2f183b109f2) (w 0x117c1fc858b07e1 0x37bc52e85170fa6 0x157252ec6b916be 0x13c441c4e319b96))) (q (q (w 0x6fc0e187e30f7e 0x223241cc8e90376 0x37bc6e54e338ca2 0x178c5068dcb8d62) (w 0x20ec4cc868d1a12 0x38d635c866d0c72 0x11d271bc4bf02d9 0x9e2069c0d30982)) (q (w 0x280c1c74e398efe 0x287c069833a9c77 0xdc471d433b859e 0x14de3188536943f) (w 0x27ba455c0f51155 0xb2458049ef8a4e 0x2bb608d8aec9603 0x249a0aec63302b9)))) (q (q (q (w 0x169450e4927862e 0x32ce0f08cb2943b 0x85271ec3211031 0x18e470d42158c82) (w 0xeb61cd83ac9c37 0x18271fc6351409 0x16840b94061826e 0x36863188da082e7)) (q (w 0x1792165c31d0595 0x18e471445e58c72 0x27a632189e89c53 0x2852412c2f51049) (w 0x147c137439b8736 0x17762e385dc84df 0xde22e4c5c91afd 0x2da42094a15994a))) (q (q (w 0xbb4316848a8827 0xd6c080863d09ee 0x35fe35e8a9c96d3 0x33a2690c34f1a41) (w 0x1caa720c6310d7a 0x76c0a94e43863e 0x391e63b88829c8b 0x239c0fd89851495)) (q (w 0xce444188df0446 0x21ac35b8c510636 0x19e442888ed12da 0x381c39143398c62) (w 0x1a3470482e0930b 0x7ec5f584f1067a 0x34246f94beb8cda 0xda46738def1a96))))) (q (q (q (q (w 0x1fc41a281bf133a 0x222c67f87cf0572 0x390433681fb17d6 0x211c44888611bd2) (w 0x195c65386bd0c62 0x33fe35e8d8897d7 0x37aa6c4c5bd11f1 0x2fac6538cff0cae)) (q (w 0x199a19cc4a50672 0x19544704beb8636 0x76461b8d5e99ff 0xce63278338986f) (w 0x31446afc64f11d9 0x30ec6f4c4a5063e 0x391a19cc339063e 0x18c44b385c30ca2))) (q (q (w 0x129419c823f0642 0xce41908da50cf2 0x259e210868c8673 0x29726f5c627061d) (w 0x1ac1fb4a5d806e 0x2b646a68a5a9be7 0xc4c08d81d91af2 0x117c22c800c94b7)) (q (w 0x2dee5bd898e9c0f 0x14ce29985fd1635 0x17320b5c38502d5 0x35ca1c2c6b506d2) (w 0x24ac175898f1562 0x24da558c313160a 0x24ac40d82eb041a 0x90a582c3131602)))) (q (q (q (w 0x57c0da4b1b8b52 0x35ce19c8b2a82bf 0x38260a980e307e1 0x1764040896f04fd) (w 0x7ec15d8431069a 0x17ec28b8a6884ff 0x13c441685610aba 0x1ae419e83450fc6)) (q (w 0x26741b48dca869b 0x20e448982b9069a 0x3764402866d1bb6 0x7ec2b388e90d72) (w 0x92402f8862869b 0x244c2d6827f1442 0x1c8c38588410b12 0xd1415b82e1133a))) (q (q (w 0x7740f087e30f7e 0x2014484834d0376 0x23a46b986b91bb2 0xce442d81fb094a) (w 0xd3632b888c84ff 0x30d2218cb231c61 0x10c46eb882d8a42 0x10c647486b91bb6)) (q (w 0x11fc20a815b0735 0x1bd44bc817702ea 0x26741c681f90e66 0x375c2178def06d2) (w 0x23d41a28e35098a 0x2014484887504fe 0x1f8c0dd86b91bb2 0x7843df82b703ba)))))) (q (q (q (q (q (w 0x12944748d730862 0x2ac20adc33910b6 0x2c2413fc63d0592 0x1ae441d84910ace) (w 0xce425288e91ae6 0xb24582439b82b6 0x1ae41a6863d1076 0x56c1cd88f51073)) (q (w 0xce425288e91ae6 0x2234328891a82b7 0x206c1bd8a5c8737 0x355413089e70502) (w 0x1f441d85bb045a 0x195c44689c71082 0x56c6b9843103c2 0x56e19c84a511d2))) (q (q (w 0xce61e782331545 0x362a431c4a51abd 0xc4c1648b0114a6 0x1bc0a5496f9076) (w 0x16c42fe8c2e938f 0x293452549e78ac6 0x239c46f8223143a 0x383c43585bd1106)) (q (w 0x11f46f4866112da 0x23a442886310d6e 0x19e44318699094a 0xc7c61d486382b6) (w 0x12443298ac89443 0x297631886bd1c82 0x2ac643080df0f9d 0x21bc564c0df0fb9)))) (q (q (q (w 0x329c32b8ab0960b 0x2976431815b14ba 0x19b435e84f11c29 0xcac1c34d558c62) (w 0x2c126afcd091a96 0x329c6748ab10caa 0x218c35e8a5d1aaa 0x218c510815b0c62)) (q (w 0x297635e87009443 0x2882558c657108d 0x265a510c86314ba 0x10c45954b058bf2) (w 0x21d406f87e303ba 0x2884431853f02b6 0x20ec13f834c9aab 0x9fe5108d551656))) (q (q (w 0x9fc6aac6b91655 0x376213fca2110c6 0x35ce51088630a7e 0x17bc48085b30f4d) (w 0x70c71989970c9a 0x244c3df83770572 0x10c423285051236 0x38a40ee85610aba)) (q (w 0x21d406f87e309e2 0x20ec431853f02b6 0x35cc402827f10b6 0x20e44dd4d739442) (w 0x9fc51088631ae6 0x9fe4318a211aaa 0x1af42e186571c8d 0x18c413f84a512ea))))) (q (q (q (q (w 0x124418b8b089073 0x2122431c27f1072 0x2a240ee87e301be 0x20e425288e910c6) (w 0x56e0ad80d704fe 0x9fe26e85190ab9 0xe7a41cc4a702b5 0x2dcc13d4863879e)) (q (w 0x380a4ddc63d1222 0x4646d345a38b46 0x2a264e287909443 0xd0c1ba8b050e29) (w 0x384a1bacc1f067e 0x892582c5ad1512 0x292c1248225807e 0x99c381822496e7))) (q (q (w 0x89619f8343052a 0x26fa14ac66f1131 0x1c52381c0ed08da 0xcc24446e78dce) (w 0x307e1e0895f137f 0x18ec33688951281 0x148c05181b6912b 0x158c2d9892e8a47)) (q (w 0x138427987d29283 0xa6e14d827a9aab 0x257a6b9c45f07f1 0x1f526c5c5630416) (w 0x21926d3c4e909e2 0x1e026e5c3a3073e 0x16dc5374dd981da 0x2c8c20c8bd09bb7)))) (q (q (q (w 0x4c00b839c9bd3 0x380e1e083bb081e 0xe7a709c46b17a1 0xebc236846b081e) (w 0x122c1e383cf076e 0x38562db83f707f2 0x166457381ed0741 0xac1ef862908da)) (q (w 0x16dc70a848b0912 0x38a623980169c2b 0x14d61fe84010a69 0x1c4a709ccbd1c25) (w 0x1bb40724e3183ea 0x24f2072c1370d8e 0x1bb6018802b1c1a 0x383615c82bd0f51))) (q (q (w 0x357618b81151ab9 0x38d607580f90ef1 0x391e00c834505b5 0x4a04ec09d0169) (w 0xb82724c41b087a 0x17406b82491412 0x3282504c151029a 0x35d43ce4e4b8642)) (q (w 0x393623584869aeb 0x1d32727c63b09c2 0xd143e74e5181d6 0x9a413683869ca7) (w 0x395e1908a9c9cab 0x31aa0eac1d505c1 0x350a72cc4e109e6 0x11642ac4e5b8b76)))))))) (q (q (q (q (q (q (q (w 0x397e22f85589cbb 0x15de274863b0aed 0x36b2207c40f0741 0x11b462e4dad8a42) (w 0x398669f848b0296 0x122408c81130739 0x3d427b8d3f1cc2 0x398e03d83f09cc3)) (q (w 0xde2732c07b07f1 0xde607d83130236 0x1222733c5b307f1 0x116c5c34e6981ea) (w 0x3e47284e6b88c2 0x398631d8e609ca3 0x39b62448815029d 0xfe2737c1db0f59))) (q (q (w 0x39c61da807d0b82 0x286a739c45b0f91 0x7447304e758c52 0x24be2e0892e9cc3) (w 0x154c1da886307e9 0x25040f58d8b00fa 0x4c73a898c90c7 0x393c1fa843907b2)) (q (w 0xed431d807d1ce2 0x39d600683a09b17 0x21143e58b470fd9 0x39de0f0855a968f) (w 0x1eba73cc0f919a5 0xf042c247af868a 0x19544824e7b8422 0xd140e68a7a9cfb)))) (q (q (q (w 0x16944988c869cff 0x7340e787a09263 0xe5c4c0879c9d03 0x3a0e0e683451303) (w 0x3a1642f8371108d 0x54c0a6806f1b71 0x36e60eb8c631ca2 0x181a728c31b0299)) (q (w 0xa942c98e878886 0x1acc3128deb0946 0x48c4c34e898d62 0xf2c2dd85989d17) (w 0x3a3e4da8bea9d1b 0x298a748c51d1795 0x172a6c6c61f1b1a 0xe0474345cb80ea))) (q (q (w 0x187c35886ad0936 0x147435d8c3d0c36 0x14dc2bc8b5c9d27 0x28b44958a570312) (w 0x15e6234849a8313 0x126a516c5c30cf5 0xae44094b5d8c3e 0x3a5e2db85949d2b)) (q (w 0x223c74cc65711b5 0xdbc15c88469d37 0x3a760e38391072e 0x1aec74fc65110f1) (w 0x143e28785449d43 0x31e2751c36f1015 0x1e3c3994ea5876a 0xae4754c3971d4f))))) (q (q (q (q (w 0x73426988731d57 0xc7c19088450696 0x3ab4750886a9d5b 0xc7c3e688770d0e) (w 0x87e10f82209d43 0x91c305860d086d 0xf402080450a26 0x99c2ee86cd0eb6)) (q (w 0x182c14b40458e26 0x1401e8041048e 0x194417b8657008a 0x132c0b886cb043e) (w 0x1cdc09b8a5f0cfe 0x1c2449987310e52 0xb640fc81f50e6a 0x1ccc4e282db01b2))) (q (q (w 0x297a002c2b9071e 0x1f742b1857f0ba6 0x2e4c0f980050fb6 0x35d432f865d05b2) (w 0x19543998933138a 0x163d882b9071e 0x10635d86511239 0x3a84002804591d6)) (q (w 0x87c14b8712800b 0x7d400086cb086a 0x66c16c81f90d9a 0x6084810b033e) (w 0x1d1426a84cb01c9 0x1c520cdc1370d9a 0x26e04d81990d96 0x6663ec86bb0fcd)))) (q (q (q (w 0x66c04d81710345 0x297c33f85db0002 0x4dc08581090da2 0x24cc39886fd0e6e) (w 0xb640fc81f505b6 0xae41c78733138a 0x5641944001837e 0x406c82f7043e)) (q (w 0x7d40fc86510332 0x11416c82db1726 0x1ca44e28933000a 0xae41c787310e66) (w 0x675087b1026e 0x87c363810b05ed 0x5c42ef86cb0ee6 0x37452f867f082e))) (q (q (w 0x1ebc398872901b2 0x6fc53d81f503f6 0x24cc0df8a2b1726 0x245a002c7af0e66) (w 0x239c35d80458ca2 0x194442f40018002 0xc8400088510d76 0x3a143aa88508003)) (q (w 0x22f465f8a9a8137 0x3761b787fb01be 0x18943148a131b7d 0x2a6c298811d1286) (w 0x271439983970376 0x239c15c80dd05b6 0x3a843d887550ff6 0xdc40cc836f06d2)))))) (q (q (q (q (q (w 0x197c18d80010136 0x121a06ec3210cba 0x232c1da857d0c52 0x42e2e984c509ae) (w 0x15fc46e86291891 0x28f416c81f30cae 0x174c085867f0f32 0x323447c836f1012)) (q (w 0x2372085c371122e 0x34f446586571ac2 0xdbc1b88809147a 0x122473c848682b3) (w 0x232c0cdc3b502e3 0x1e6434084c509ae 0x323447c810b02b2 0x374476891d122e))) (q (q (w 0x41b881990136 0xc6c32f865d0642 0x675087b1063e 0x174c4db82690711) (w 0x221c499856314be 0xda41c7864d0e66 0x323444282b91122 0x28f469e409b908e)) (q (w 0x42e33f80dd8f32 0x6663e7815989ae 0xf0401780af0b01 0x28c09f8aed016a) (w 0xe5c0e487ad0a46 0x19fc58e87990e76 0x131426d84e70aa2 0x7640cc887f0336)))) (q (q (q (w 0x221415c87cf0f62 0x211c447888b191a 0x3ac64d875c8333 0x13140f2856301f2) (w 0x2804440887f110e 0x22e432788170c9a 0x26c0cc87f1037e 0x222c15c8c8d110a)) (q (w 0x223c44186bb1122 0xc8400088470f9e 0xc7c18d865f0cba 0x1602000cea10f62) (w 0x3a9c74e409b876a 0x223c3f884d31116 0x26a0ccc7b10f9e 0xb6434081f30ba6))) (q (q (w 0xe5c39989c51266 0x1f7204dc7b1039a 0x24cc32a868104aa 0x3a7453d873303e6) (w 0x26c3e2836f038e 0x26e3d8831b0642 0x35c0f286570fad 0x1f141b781c71456)) (q (w 0x1fb20cdc4c509a6 0x26c15c87cb1d46 0x26e3d883210336 0x200c3f0836f0009) (w 0x4dc04d800590b2 0x240a04dc7b10642 0x26c74d865514ce 0x197c18d8ea10332))))) (q (q (q (q (w 0x26e00083210cba 0x29140cfc2b91d05 0x68e42e88f70fca 0x7d66468ea30ff9) (w 0x17540fcc9330d01 0x8865a388530e66 0x88464681f50fb5 0x26c0d180050336)) (q (w 0xc6c0cc87b1063e 0x1a6475081370642 0x26e000853f0d82 0x1fda002c7b10009) (w 0x73415c88171d46 0x213469087328337 0x3a9a0cdc19b168e 0x1f143ea8e9d099e))) (q (q (w 0x1ec418f80050336 0x4dc190831b0332 0x1604d80011d42 0x7341b780df1455) (w 0x143f288071192 0x40cc87b10136 0x1675083210636 0xc2a04dc123061d)) (q (w 0x8ac4dc81998592 0x167c57286168337 0x18c44628c770186 0x24cc3bf89f91192) (w 0x115c1c987330e6e 0x46c0e688c5057a 0xd1445e879f0fee 0x7d63108cea8347)))) (q (q (q (w 0x88608d83190612 0x256411083690345 0x219c3ea81d70f66 0xc640a7819b048a) (w 0x66e08d8e1903a2 0x66c46581f512ed 0x66e03e811b0632 0x68e2ea85ad0c25)) (q (w 0x165c2ca8059046d 0xcbc0bd816483eb 0xe2110c1a70196 0x9b4148828d02f2) (w 0x17ac1ed83e3073e 0x1a4c31c849b16b2 0x32c0d382210d22 0x19bc1c58e22834f))) (q (q (w 0x1be412ac46b09ba 0x1c047114267918e 0x18ec12a42978c62 0xe2626e8caa84ab) (w 0x32c0d3827702c9 0x10042378b91093a 0x7742ac83890cde 0xfd20d3c4dd0aba)) (q (w 0x15cc57783d9028e 0xd7c2b185710aea 0x1a347118baf0c5e 0x19bc20084070d22) (w 0x213c59088d08783 0x192c4fa88810c8e 0x233c43480df068a 0x105e41c86390c7a))))))) (q (q (q (q (q (q (w 0x594166800f0781 0x2ebc197835f02f2 0x130433784010d22 0x1a4c13685ea82f3) (w 0x105c065822102ca 0x137420081790c72 0x235c0ee87d70376 0x191446e41659072)) (q (w 0x20e41958b5f02f3 0xe5c2d786de8783 0xf041af82cb109e 0x388c5d7833d0ba6) (w 0x130c30f86910d1a 0x208c46b82bd02ca 0x19bc20081dd034e 0xe24227855d0376))) (q (q (w 0x59626e85591072 0x11940b281a70f69 0x59641c84dd0ab2 0x19bc14b81a711b1) (w 0x13740b288390ab2 0x16f44ae835e82cb 0x2ebc711869104ce 0x69e33784dd0802)) (q (w 0x213439b85af1c71 0xd7c15e82cb072e 0xcf440f87b30376 0x130c197817b034e) (w 0x954462844f0aba 0x2ebc711816508ca 0x174c34885590802 0x5ee33784dd0d1a)))) (q (q (q (w 0x1c0445d864904cd 0x19bc711817b08de 0x59426e855904aa 0x69e32488ba82f7) (w 0x130c2ae82211a1e 0x5ec37c866f0c3e 0x59426e855904aa 0x1e0c1cc86b08443)) (q (w 0xaf432286191196 0x2cec11086930ba6 0x23140bd86390df2 0x59423282550f66) (w 0x15742ac81bb089e 0x28320b2c4dd0cde 0x1b9c042417b8c3e 0x88602c830e810b))) (q (q (w 0x956433883910d1 0x56e46c815b0df1 0x3972133c3c50935 0x1da42b442978a36) (w 0x99e28d82668597 0x31f41afcc050741 0x11641e282671836 0x146c61a43898a36)) (q (w 0x2eec41c88968733 0x126c314859c8783 0x5f628d817c882f 0x1a3221ac51502c9) (w 0x14e221bcb65136a 0x1306250849f0976 0x132e28685f70d39 0x13562fe83d10b29))))) (q (q (q (q (w 0x143609881290739 0x29e0d78449014d 0x1b0a0d7c51d0fbd 0x112634986950cda) (w 0x144e2b185b10b29 0x122424684b50a01 0x1ec3d545238c86 0x188431681a88ae3)) (q (w 0xb4409480d48ae7 0x18b424d40d588e2 0xe7c1d0849a8aeb 0x9d61b882748bbf) (w 0x17ae54b876b0ad1 0x21fa305c64b0eb9 0x1782306c8811072 0xbb22f0c7170eee))) (q (q (w 0xb5c19e834b133e 0x30f432788ca8d3b 0x2b0a363c31b0c6e 0xc2c1228b430a9e) (w 0x1b1c45d8123142a 0xb2418d8c3d0256 0x2dc3d946c78c6e 0x24c4151844f08ae)) (q (w 0x16dc4608acf0476 0xa442688bf0baa 0x1d1c1258b01005e 0x23144648115060e) (w 0x207c35b893706f6 0x4ac54786c7117a 0xbbc0f9814114a6 0x92e164831b0c6e)))) (q (q (q (w 0x1b043268c571181 0x4ac363824b1196 0x2c9c2de88be8497 0x232415c834b09a6) (w 0x193446586b7118a 0x2b0c460884d0376 0xc2c1b482350456 0x267c122811f03ce)) (q (w 0xc6c0958a8f0496 0x1b1c45e82c905ae 0x92e1a2879e83cf 0x160a363c34f1095) (w 0x323446446cb8b62 0x79c43388cb18a2 0x231418d8adb117e 0x2132368c5b9109a))) (q (q (w 0x30bc64686a50166 0x19a4464861d0c42 0x1b4462888bf0cce 0x23140f3886715b6) (w 0x22fa368c31b1196 0x2faa36fc633191a 0xd1c373c8c90c62 0x1b440f388670f3e)) (q (w 0x1c5608d87f70b6e 0x21340f386df10cd 0x198a061c7150186 0x16dc18d80c30d82) (w 0x19e436886990a7e 0x22ea061c5b70dce 0x3234327884d184a 0x329c4648adb117e)))))) (q (q (q (q (q (w 0x219c18d80c3117a 0x30e46286d103ce 0x1e92331c3470f3d 0x1274185822b0786) (w 0x298c353861f0c42 0x30c3348c9717d6 0x170c18d807d029e 0x219c1a3879f1196)) (q (w 0x304c46443c383ce 0x193446043c38786 0x232a36fc0c30da3 0xf0c45e86df1b22) (w 0x1f4445f43c38636 0x314446486df991a 0x21340f388670636 0xe3a1e1c8c50786))) (q (q (w 0x1b4446546e7868e 0x309a1e1c0c30786 0x193446546d18572 0xc6c4648c510e2b) (w 0x213436f80c31182 0x219c1e187f70336 0x1b420cdc8c503ce 0x33ac465884d15ca)) (q (w 0xf0e462863118a2 0x150c3b482ad02c5 0xdc5e4856904c6 0x21342e18dbb074a) (w 0xf0c46485d5191a 0x1f4403a88bf0b42 0x219c18d850b038e 0x231406188c103ce)))) (q (q (q (w 0x46c3fb81231176 0x66c08a811f0e8e 0x232c6c8884c8187 0x317c45f864f191a) (w 0x30c45e8ca71192 0x23140cd81231176 0x30e18d81e710ce 0x97c49380731b95)) (q (w 0x58e6ae8317045a 0x16620bfc17f05c1 0x2f420cdc1ed03e2 0x21a20f3c52d0a4e) (w 0x7b42ce43c38c92 0x19543b246df83e2 0xc6c509875d0eb7 0x2c00a81f10642))) (q (q (w 0x18dc6bb47738022 0x9dc0f581ef04d6 0x1f474682988eef 0x1e04646880d0b86) (w 0x1d0c41f88370eee 0x1dcc5658c5f18a2 0x1f7e328875c8ee7 0x4400580151596)) (q (w 0x207c18d87de903f 0x4400580151086 0x7c40f681eb0ee6 0x1dce008800b002a) (w 0x20ac31985b11b3d 0x7ac1358679191a 0x912135c83703e2 0xc7c17787771072))))) (q (q (q (q (w 0x7ac00881ef0c6e 0x208a0f5c7731046 0x1dce41d87730ca6 0x1dde19085b913a9) (w 0x33a42db86b715e9 0x18c413881f103da 0x1ddc3a0826b107e 0x7ac3c08773105e)) (q (w 0x4400580151076 0x7c628e883483d7 0x26c09186ab0941 0x7b40f7864b0eba) (w 0x2c00a86490eae 0x191442141ed8022 0x19243ab83cb03da 0x20bc008800b002a))) (q (q (w 0x461e586de8017 0x2c00886491045 0x2e0f58647105e 0x196a008c4ef1a39) (w 0x11140d941eb81b6 0x204a0f6c4a11872 0x13ac24441ef8be2 0x165c3aa8ab684d7)) (q (w 0x9c631985b11546 0x68a32dc41d0ab9 0x1b7e15c8ad312aa 0x16842f88d930c25) (w 0x4744ed47738baa 0x127c09187de8eef 0x1f7e00583a1073e 0x1d2c40fc51d0bbd)))) (q (q (q (w 0x127a3efc00b0fbe 0x1fd400583a1073e 0x102c3ef8c6b038e 0x124400583ff080a) (w 0x1326264867e8fbf 0x25aa40fc00b103d 0x12ac458482b8b86 0xae43a0882b105f)) (q (w 0x207c63587df072a 0x2c20583ff080a 0x641a287809057 0x20ac3a38d0d15e2) (w 0x2c3ef8391073a 0x1d945518da09057 0x195410e826d065a 0x1d746a882f705aa))) (q (q (w 0x127c628810705f2 0xe8c31886b70c5e 0x19b400583a1073e 0x20bc41587310e52) (w 0xffc202881f18d6 0x1e0216ac00b0816 0x35c12288ab1c8e 0x2c1d0839d091a)) (q (w 0xb543a3863b0e8e 0x9164158733138a 0x2c1d0839f0c1d 0x133c07242d58c16) (w 0x8c060880b0cfe 0xbdc16c8a2b0086 0x24cc4e287290eba 0x1cc437e81a50e66))))))))) (q (q (q (q (q (q (q (q (w 0x41c3f583470722 0xb2435040238246 0x1d6a021c6370256 0x10c3ae8a8f0b6e) (w 0x141429880230f02 0xe841cf849b093e 0x1d2440f8c6b0fbe 0x101416a87d3048a)) (q (w 0x8e00583ff0816 0x1fac021c5310bbd 0x8e011800b06de 0x306164863d116d) (w 0x8c072c60f0eb9 0x8e00583a1073e 0x1d7401186510e95 0xe841cf849f0246))) (q (q (w 0xa9430440238016 0x2ff20d2c5990b2a 0x19245dd42458b6e 0x102c1ff84050046) (w 0x18cc48542d58016 0x323444f82f98b7a 0x102c1d182d50fa6 0x2c1ff8405073a)) (q (w 0x32343a1432d8cf2 0x1d244e783c08c17 0x8c1d0839d065a 0x2c20583ff080a) (w 0x115c15d8618865b 0x1d2417c860a8c1f 0x8c1ce83a30782 0x2c20583ff080a)))) (q (q (q (w 0x7ec3908a7c8c17 0xe8c33c82f90e86 0x131405d80d707fe 0xe741d08635090e) (w 0x23f2350c60b0016 0x640cf889f0b7a 0x121c350874909ee 0xe741d1860b0c6a)) (q (w 0x31ac11f82d70742 0x102c1ff8405065a 0x12a4458460b8016 0x2eec1968c6b0c16) (w 0xffc202840b0046 0x194c5dd432d8016 0x102c1ff84050046 0x1f41fa460b8016))) (q (q (w 0xe7430587650b76 0x1d04305c00b073e 0x195c5dd432d865a 0x102c1ff84050046) (w 0x113c73146a18016 0x1d046ef82790f0a 0x2f3c33b8c3d18d6 0x18bc305839d05f2)) (q (w 0xcb43c083150592 0xe841ff84050816 0x1dfc1d1800b073e 0x1a843ae8a7d0f2a) (w 0x1f4c17c87430baa 0x102c1ce83a305aa 0x19e400583ff080a 0x2f3c61e867685ab))))) (q (q (q (q (w 0xbe41968781063e 0x182c1ce83a30cf2 0x1c8600583ff0816 0x1c846ab86a10eb9) (w 0x121c3a384cf18d6 0x102c1d0839d0746 0x1e0400583ff080a 0x1a8616a84c5065a)) (q (w 0x22c425384870e8d 0xe7416a84c50d42 0x102c0118bbb0742 0xb5600583ff080a) (w 0xb543a48ae90781 0x102c01183a1073a 0x1e0400583ff080a 0x129c3a342d5865a))) (q (q (w 0xb5431b86431162 0xffc20280231776 0xcb43c0800b0816 0x2ff406081a485ab) (w 0x1f4c44f876505f2 0x167c2d785ad0b52 0x1e04305874105aa 0xe7420583a3065a)) (q (w 0xe841ff8405073e 0xa2455c42d58016 0x29fa196cced0b0a 0x18843c543a38b72) (w 0x146c5ac460b862e 0x1c8635c81648d43 0x1d6e1f78c0d1215 0x107c109802907e5)))) (q (q (q (w 0x1d76485857d051a 0x175453e89550c29 0x1e1607c848c8ecb 0x1e2e07480f70ead) (w 0x1f7e08a811f0ead 0x1d5a40fc0fb18e1 0xb52415c06f00c6 0x5c417cbe9001a)) (q (w 0x145c41ac45f14d2 0x1aec2ae8b230ac2 0x276033809c906f 0x2d9a455cc8d122d) (w 0x301a45bc68113ee 0x284247ec5b7078e 0x70c1cb4927839e 0x118c5c34955856e))) (q (q (w 0x15dc44e445d88ba 0x108c62186608aef 0x122c244848f0c4a 0x1a0c176448f8c76) (w 0x1132341c63d0c4e 0x25ec6e1804f058e 0x13840098605029e 0x390c1f383dd07d6)) (q (w 0x294c34a8c990ae6 0xdc1348359051a 0x1a0c5478d0718d2 0x18d46bf82651c7e) (w 0x1554360404f863e 0x207c316895b058f 0x38fc027831f0812 0x31bc1638ac687bb)))))) (q (q (q (q (q (w 0x38fc027831f0c6a 0x31b2171c3dd05c6 0x333c236874b058e 0x13c18f82e30422) (w 0x31a4333404f9c7e 0xf74144804f0912 0x2aea027c31f0c6a 0x232c4d6804f0b86)) (q (w 0x159c6c4404f90f2 0x13e027891a858f 0xb8e01b857b0431 0x26fa1eecb671489) (w 0xed466943e7806e 0x78c05580608813 0x195c448444d8a7e 0x36401f844d0236))) (q (q (w 0x1c2417082430492 0xf743998735138a 0x19e427b87e7068a 0x6c29f82b90d82) (w 0x23742cf89170376 0x53c2348a6f153a 0xdc1f3848d02a6 0x18d40f980f90052)) (q (w 0x3662048cce807f 0x8621eec5671b12 0xb5c42f803f058e 0x2d2c3f3403f94de) (w 0xb1e1a38345123a 0x7cc17080d707b9 0xa3414482c70432 0x2c6a163c2d70426)))) (q (q (q (w 0x1c8c38589170572 0x5744828223058e 0xb5c10c885f03e6 0xf762948d0e858f) (w 0x2412204c34714f5 0x84c14686551d4a 0xc6c44882d70432 0x1074233444d807e)) (q (w 0x36ec1fc83c71cd6 0x1c29f865f07ea 0x18d4246846908d6 0x33a473e460581f2) (w 0x18d418d88910c0a 0x1134014803707ce 0xf9c163403f807e 0xfc47686bd09d2))) (q (q (w 0xa458a83e6858f 0x2a7c180444d81f2 0x28242aa81d9090e 0xae4226821313d6) (w 0x167c1718347122e 0x383c36e831b123a 0x18d40f98891194e 0xfc476885f05ae)) (q (w 0xc0615c86e685c7 0x271445c8733122e 0x11a462482d91012 0x195c48e88dd068e) (w 0x23b417182f5058e 0x246c0f9885f007e 0xb1e0ea8c86807f 0x2414171c6551121))))) (q (q (q (q (w 0x18d41908ca10c0b 0xfc48d86351816 0x1a0e23480ba807f 0x13a4aec41d07f1) (w 0x237201fc8cb007e 0x261c672404f8c92 0xcc4dac46912f6 0x2f9c67249bf9142)) (q (w 0xfc4df88ca939f 0x1654223849a937f 0x110c22384a093ab 0x276e6fe8bfc888f) (w 0x27ae27a84e30019 0xf9c27384db0019 0x86439f8aa89423 0x2a5e465803f137e))) (q (q (w 0x123431d88ab1239 0xcc01b885f08d2 0x2a5c01b8af110f2 0x22ae46589bf11f2) (w 0x26d24dfc31d19a9 0x26d601f88cb006e 0x2aa4672822d1d19 0x11a4019848d0c3a)) (q (w 0x1874410848c952f 0x10ec03681a50e96 0x2f2c2dd8bb907ea 0x2a5c67284690796) (w 0x232c01f88ab136a 0x314065818a80db 0xf3c03383f28317 0xfc036804e87e7)))) (q (q (q (w 0x13e035874a807f 0x1b60c68a850329 0x6361a581c9072d 0x343a16ec1fb05b9) (w 0x158c36548ab8a2a 0xc5433346cb8c66 0x2a162948e02936b 0xa62163c5d5058d)) (q (w 0x1e1254bc25f19be 0x3d43f34785876e 0x2aee271848a9573 0x2b2e3c78733124d) (w 0x156a135c0f504d5 0x18c47004acf89d6 0x158c616851295cb 0x1d473383d88a27))) (q (q (w 0x24b41094aed800e 0x22f461e88ca925b 0x314461e88ea962b 0x23b46bf891c9637) (w 0x173a58acb151636 0x173e645848d0aaa 0x33ac47b89f510b9 0x35343a44b218fa2)) (q (w 0x2cee6bf80f901d6 0x1ec459d81bb1641 0x11dc4d580d7122a 0x240a590cd7f01ea) (w 0x2cee47b8adb0caa 0x6fc3e08c63100d 0xdc450f8a2b057a 0x3ac3a480d7122a))))))) (q (q (q (q (q (q (w 0x14fc58a87e501f2 0x3d423b89ab0f62 0x35fc48a4b479afe 0xae46ba8b3a9697) (w 0x122c0158b409677 0x13ac1358c6d02a6 0x1ec459d402b83ba 0x33ac0158b4b10ba)) (q (w 0x11dc58a8b4706e2 0x2cee6bf883f0a7e 0x122c5de821d13bd 0x39440a7855500ba) (w 0x2d065f5859f1c1e 0x194c5a3cabd1205 0xae45a0812311b6 0x2c541bb891510ba))) (q (q (w 0x201c0df853f08ee 0x2c8401587e51af2 0x35fc41f8b3b111e 0xfac0a94b1599d6) (w 0xfae2458ae90aaa 0x31b463485550911 0x11b41d08a531866 0x173a1f5c3eb0c5a)) (q (w 0x29bc1f5844d0dca 0x21dc4d58ceb1c7e 0x35fc41f8477162a 0x1ec406f8e3a87d7) (w 0x70c4a5444d8fca 0x186c5948b5c8b9f 0x147435d8e93187a 0x26ae59e88b69297)))) (q (q (q (w 0x140258ac2f50d0d 0x119a590c3fd080e 0xf140064b298876 0x33c1af49c39386) (w 0x111c4ea843d00aa 0x320c2b18aa3034a 0x10f447e435f8796 0x2a8e74b81a507fa)) (q (w 0x12cc21d841d17a1 0x2d0635186c09677 0x1314269899f0915 0xeec3a74b4b88ee) (w 0x19e475087008e9f 0x38ac13f8de896bf 0x9fe0ec86bd09d2 0x360a2e8c5d10cc9))) (q (q (w 0x2e462e8886913ca 0x1eac45a82bb0ec9 0x16f423285b710da 0x21244228873089e) (w 0x21a441c88770cd2 0x37523b2cb910ba2 0x2f4415c84df167a 0x1ab4557843d06d2)) (q (w 0x21b430d841d0baa 0x14946258c3d0aba 0x2e44227876510f2 0x212441c884510ee) (w 0x19a42cf887303b2 0x219a2e8c5d110d2 0x15722e8c5d1153a 0x3d4275874f1ae2))))) (q (q (q (q (w 0x9fc43b81d916be 0x113c2758e248e9f 0x175413a8aeb167a 0x2cf40fc877c8ecb) (w 0x157422784eb04f2 0x1d9443c852513ca 0x1d3c43685d50b5a 0x1a1c0ec827f10ee)) (q (w 0x17444b488730572 0x36dc4f241f98cb2 0x9d43ca88790efe 0x2f4213fc5d50d02) (w 0x13bc26f8d71186a 0x113c575474f83b2 0x2cf43a78e250ecb 0x21b42ea85ad04fe))) (q (q (w 0x19644b482b90d0e 0x21da13fc5d110e6 0x10e425045d19312 0x146c5918559027a) (w 0x21bc32a88608e9f 0x2796319815d1c1e 0x1aec557c64d10f1 0xcb40364b5f93ca)) (q (w 0x3302196c091077e 0x242a5c8c40109de 0xcb25c9c5630772 0xcb62b18b9309de) (w 0x108c05783370315 0x32c49686cb0afe 0x4e402b832d0f02 0x2fac2b18e4b13b6)))) (q (q (q (w 0x3a840ee86330b62 0x1af45af886f15b6 0xf7c5fe418b93ca 0x10f40d2432d95ce) (w 0xce41e781f507ee 0xcb40a580e70f02 0x158c72586bb1216 0x77431985b117d6)) (q (w 0x2d7c4378adb1d42 0xcb60c589e50d7a 0xcb41d88cfb18f1 0x158c2d886331c96) (w 0x52a196cb5f10de 0x62c19680f11c3a 0x158c56d8ea103ba 0x1af45af886f0b62))) (q (q (w 0x33da0c5c63313ca 0x3a7c430432d81e2 0x2f4219bcbeb0eaa 0x54c32e8b230f36) (w 0x6540c780250122 0x23f2012c0f103ba 0x137c5758bd1089e 0x2cf401284c509de)) (q (w 0x26942ea8635067a 0x62c43685ad0572 0xce63278868831f 0x63c13a88610246) (w 0x26940c5886d0572 0x6fc50787cc8f37 0x21841b783930376 0x21a413781230fde)))))) (q (q (q (q (q (w 0x54a47ec8110c9e 0x98c3d5803303c2 0x24b603982ad057a 0x19f43cc873b11f9) (w 0x283a47ec92d0baa 0x25a447e8b3d03ba 0x21b432c879b108a 0x1e6e19b89a50316)) (q (w 0xcf459e8db30049 0x68c3c1873b071e 0x25a434382b91c3e 0x20c461786690bde) (w 0x19643cd88790d76 0x187430d818b10da 0x964398337134a 0x1a1c15c818f04e9))) (q (q (w 0x62c436865912d2 0x127419c418f934a 0x63c3348ad90a9e 0x21cc01283370c3e) (w 0x2cf4078814a831f 0x1cec1ca838f0376 0x387c0d180750f06 0x17bc4b486870572)) (q (w 0x21e435d8c2f0cd2 0x26940128873031e 0x196419b861b0c3a 0x1a1a012c18b10da) (w 0x21bc35d86690caa 0x50c01c418f804a 0x21bc0c78aae84eb 0x34fc12a4025804a)))) (q (q (q (w 0x15840a38274831f 0x2924211842b083e 0x21ba0a3c6910d1a 0x21e450982758c9a) (w 0x2f440a386230cda 0x62c0c784350e9e 0x1af42e88321194e 0x25320a3c9a510ee)) (q (w 0x9540c7c399027a 0x17440a384e91b6a 0x2c620a3c8770d7a 0xcde00480f11722) (w 0x26aa1abc3570319 0x9fc3f7442b8376 0x22dc43c81bf0d76 0x175415c8b3d0ee6))) (q (q (w 0x188e3e6818b10da 0x1d426280071b56 0x16dc43785c3108a 0x1d3e0a3802510e6) (w 0xcdc0a5818f161d 0x188c13f81dd01e2 0x21bc3a7831b0cbe 0x16dc03a8873108a)) (q (w 0x940c584c50b86 0x135c215427f828e 0x2aba19bc1dd0f9a 0x219c2ea8337106e) (w 0x34fc439884510de 0x51c01285c30b6e 0x9613f818b10da 0x51e2ea8337106d))))) (q (q (q (q (w 0x21a413fc6570d0d 0x21dc0a388668857 0x21b42158c3b153a 0x21e443986bb0316) (w 0x395c4248866828f 0x10ac0a388448857 0x51e43488790d76 0x21b443985d51355)) (q (w 0x10ae3e681bd0316 0xfc405a805307b1 0x10ac3d585710b6e 0x10ac13f86688857) (w 0x211213fc8690d76 0x21dc433827f1092 0x139c27784210852 0x13146da8b3b0a92))) (q (q (w 0x1fbc5e88869028e 0x149428b851d0a42 0x16dc437414790f2 0x10ae328886084ff) (w 0x193c0a345719c1e 0x1d3e32881468c47 0x324c3c083e51555 0x187c3108a2c8ee7)) (q (w 0x1dcc0a8854f1c1e 0x28023b9c025168a 0x1fbc1bb8b3d037e 0x1e6e0a387cd0a3e) (w 0x188e3cd862310d1 0x313c0738d4d0f01 0x21843438b450f37 0x9431181dd0e9e)))) (q (q (q (w 0x1a1c0ee879a8c47 0x1e6e0128861168a 0x219c36e87730671 0x1a1c3cd87cd09ae) (w 0x1d3c0a3862310c2 0x21dc653842a8c47 0x12720a3c1470c46 0x388c2e88625027a)) (q (w 0x62c33c863104aa 0x10ae0a385590aba 0x175459e84d706ad 0x1f3415e842b10ee) (w 0x15740f081dd0f56 0x21cc0a3818b10da 0xaf41ab442b90ce 0x7743d587cd167a))) (q (q (w 0x62c43685d503c2 0x10f42db8c0e86af 0x175415e8aea8c47 0x113c2cf887310da) (w 0x157c334818b0f56 0x51c43984c506ae 0xd5c2af84650856 0x51c439842b098a)) (q (w 0x1d942af435790ee 0x25a42d683370572 0x196443b85d506ae 0x21b44338873028e) (w 0xcde21584c50316 0x36d412a818f0ba1 0xcde21583370cf2 0xd5e2748c9f0aed)))))))) (q (q (q (q (q (q (q (w 0x1fbc59e836f1ba9 0x15640ec81dd089e 0x6fc3f7442b8aba 0x13ac0fc87cd1356) (w 0x21dc2ea842b098a 0x25a42d682b906ae 0x51c0c5886d0cb2 0x18d4707886110e6)) (q (w 0x62e19b8a9d066e 0x1e020fcc6351c99 0x9d219bc121022e 0xd5e4088337114e) (w 0xce2215c0e7189d 0x62c35d887906ae 0x1e02012c025028e 0x18a423689db00ae))) (q (q (w 0x13842718ea0828f 0x1d9c39d8aa48317 0x116c2a287ab10e6 0x2f441e383f7089e) (w 0x6a424584c50316 0x4fc1b781c7028e 0x18d4725866114de 0x21a42858b4510c2)) (q (w 0x21ac51087ef066e 0x253c0a3c5b7004a 0xef44ae8d3e8317 0x276c63a844317a2) (w 0x4fc0c5862908d6 0x944358a6f17d6 0x16dc0a386351c96 0x116c6e48088828f)))) (q (q (q (w 0xf6465d408980ea 0x21bc32988688317 0x16f44b54147828e 0x1adc4d28e0e8673) (w 0x195413f435790ee 0x269435b866110c2 0x211213fc35710ee 0x22d474a835799d6)) (q (w 0x9fc43c8873134a 0x194417f88608ba3 0x1d3e40985ef0b36 0x127c3a782b912d1) (w 0xf2c55e8aa30c52 0x19642b385d10b6e 0x11dc12a8873134a 0x174613f887910ee))) (q (q (w 0x22d44cb82b906ad 0x174443685bd06be 0x21cc4d2881106ee 0x144443b847704aa) (w 0xd5e0e3827f10f2 0x21e22e8c27f1d3d 0x2a8a3a7c27f04ea 0xf2c4c3835f0c52)) (q (w 0x2184097874f0b6e 0x95413f88110ba2 0xd5c3f7887708ee 0xd5e012886a84ab) (w 0x270c24f425584aa 0x11a46858a810a52 0x1744343435f825e 0x17446ed82748ba3))))) (q (q (q (q (w 0x9fc43c825510ce 0x4b409385de84ab 0x2934123412d914e 0xf2c620427f8ad2) (w 0x1d545ae861b078a 0x2a022e8c6bb0a3a 0x16842b4474f825e 0x1dce31a8ce88ecb)) (q (w 0x1e6e63a861d0ccd 0x19a2418ca7d10d9 0x34c0f448498b6e 0x336066862e83d3) (w 0x21aa45ac1e70939 0x2d3c5e848fd8956 0x12a4435492d88b2 0x10745e88459129f))) (q (q (w 0x257659d8bcb10d2 0x21a44ae84db129d 0x23f24a7cb3b1796 0x219c2538869125a) (w 0x21ba47ec41d129e 0x23f647e892d8c8e 0x21d24a7c93b0d2d 0xd5c43a495d804a)) (q (w 0x253a4f2c8fd13b7 0x31024a7c43d0872 0x4746874a0182ba 0x21b42ea8278941f) (w 0x113c2cf85bd10e6 0x288647e887504aa 0x1b741f68147029d 0x101c59084fb01ea)))) (q (q (q (w 0x14fc12a8679083a 0x1a1c430849113ca 0x38820a3c8fd10ea 0x1dfc5104a2d80f6) (w 0x340434088450f2a 0x28b427f8b3d0dba 0x119c3e8886d0baa 0x19e420e84c510e6)) (q (w 0x21d412a89e50a7e 0x2184343814711fa 0xbe20a3c8fd10ea 0xbe666783b50c52) (w 0x13ea0a3c657028d 0x107420384390af2 0x71c50787ee89f7 0x13ec5078bd09443))) (q (q (w 0x107412a86790a7e 0x21d44f2814710d2 0xe42524cb3b11fa 0x1f3459e80d7033a) (w 0x95426284e30d06 0x28be5178968833b 0xcdc4308ad106de 0x67427f81db18aa)) (q (w 0x1cec37d87630a8a 0x19e426287990f2e 0x288425a82550a7e 0x1a1a0cec8751a1e) (w 0x13fe43a8a2f06de 0x1a1c4b4836f0819 0x21d427f87310e52 0x103462f8830881b)))))) (q (q (q (q (q (w 0x67443a825510e6 0x29243f7887308ce 0xf6c1e5810710de 0x12d4510849b1a1e) (w 0x51c43484fb17a2 0x95433c89e50a7e 0x2cec20e88fd10ea 0x21e20a3c44f098a)) (q (w 0x2184386819d8c8a 0xf2c255886b0c96 0x12d62538869125a 0x192c4378e8b10c1) (w 0x21a427dc4690c8e 0x13fe25a88670952 0x219a0e9c45703a5 0x47459b48318956))) (q (q (w 0x18b418184a291fb 0x24b64e184a08947 0x158c2d982a50b31 0x180e30186090796) (w 0x21d24f2c06b07e1 0x288633c82550c8a 0xf0c091864b10c1 0x28be33c825510ea)) (q (w 0xf0c2348d0b1169 0x292633c825510ea 0x124c1f8842312cd 0x1d462e44938c3e) (w 0x28bc524883092cf 0x95443a8a2110f2 0xaa40bd48318cf2 0x1ae44a68b0d1b6a)))) (q (q (q (w 0x20c443581f1035e 0x95443a83c31022 0x288443c866d0cf2 0xff4651417b945e) (w 0xecc048842c9063 0xb44094830a9443 0x292623489c8945f 0x1df2526c0f91649)) (q (w 0xedc34142cb8596 0x192c19b80f910ea 0x21da552c12310c2 0x3d44ec417b82f6) (w 0x3ac524839e90ef 0x21e445a81a901f2 0x18d4552849f1022 0x22d627d887508d2))) (q (q (w 0x18d433c86c10ae1 0x95445a8699004a 0x376227dc4fb10ea 0x3141cf457181fe) (w 0x22d62bc8c891502 0x27662438ba90985 0x121a524c6731881 0xaa45034aa58c6a)) (q (w 0x283633686b1141a 0x11a464788b503c9 0x2aae499867c916b 0x2e42304c2a90c11) (w 0x2abe0ee800901e2 0x1b2a58cc1211a25 0x94412b859907be 0x1d1a128c5630b7a))))) (q (q (q (q (w 0xa6a12bc11f022a 0x272141c32b0506 0x23c4216409d88c2 0x5e659581788537) (w 0x21c200ec01d0755 0x18242cb43ab879e 0xbb417d837b07bf 0x1b5a478c2c90676)) (q (w 0xbfe16482ed05fe 0x8c43d382a9061d 0x110c19588f08daf 0xb242b18599061e) (w 0x189413680150c82 0x33c064847108da 0xcac17d82ec8f4f 0xb946cf48f18592))) (q (q (w 0x158c19d82f306a6 0x11b4312826d0c82 0x165a172c0cf08e2 0x32417288f10f4e) (w 0x2bd2172c6410ac6 0xb24172862f1462 0x9cc00a86410ac6 0xb9c6cf433b84da)) (q (w 0xcec17f80c505e6 0x2a0c3388331066a 0x158c13682e50c5e 0xbc2172c6410592) (w 0x8342bf828f01d2 0xb242b1823104f6 0xb9e17280150c82 0xc3c31786a90c11)))) (q (q (q (w 0x190416480c50192 0xb9c2cb85990886 0xa3c17840c58ac6 0x326320820d0afe) (w 0xbfe50d866f002d 0x231c47484a511b1 0x242c1ed85591242 0x12dc20084bd13d2)) (q (w 0x18bc17f86bf0cee 0x1b5c18a8129019e 0x32413d8e2d1606 0x16642cb8443018a) (w 0x3c00a82e505ce 0x5632082c90ac6 0x1d5a062c5630755 0x5406287471072))) (q (q (w 0xb9649088d8819f 0x33e2b18215019d 0x2eb2173c215073d 0x17b4485857f0756) (w 0x28c431784750802 0x5432082c90ac6 0xeac1ce40cf819e 0x8340648583006a)) (q (w 0x5432082c90ac6 0xe7c20281a485ff 0x33c00a8563018a 0x3162b1821505fe) (w 0x1b5c2cc805705cd 0xb242b180c50462 0xe72062c00b002a 0x844067c58312be))))))) (q (q (q (q (w 0x165c2ca8235073e 0x2c00a86410ac6 0xb543a64215818a 0x1904067821105cf) (w 0x3242418582819f 0x1aa41bd862f041a 0x15c36b830f156e 0x158c06782350b32)) (q (w 0x2c00a86410592 0x21c2062c215018a 0xd4c2f640c987ae 0x2eb41df82f10afe) (w 0x19042b1839d006a 0x844011874c819f 0xbfc13d80cf0b06 0xb242cc819b0462))) (q (q (w 0x31406480150c82 0x5606283cb0ac6 0x52062c46f1445 0x37346e240158b66) (w 0x3261648b010626 0x2d9a067c4f30d29 0x47c57c419b837e 0xbfe0988af8842b)) (q (w 0x285218ac33d16cd 0xcc61648a53114a 0xcd64268839109d 0xcee320820d11a9) (w 0xd4e2ce86ab061d 0xf6e3db81c30ff5 0x11d631f8e030af9 0x120e463883911b1)))) (q (w 0xf5611a83d519ad 0xf3c1d88d4f18f1 0x12de2b185b115ce 0x1b7225ec6bb0255) (w 0x383442c45838b6e 0x3ac07c84048b2b 0x80b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9482761497894420971616),(1,136904701288617),(2,9482761497894420988060),(5,163),(6,119860593524869),(8,1013431975707672733),(9,119860593524871),(10,127008962437301),(11,119860593524883),(12,702641815212294172),(14,1459212463857246217),(17,968354193227153521),(18,136904298627124),(21,73752776990693435527897236),(31,139649050722388),(32,9482761497897105063991),(33,77076953830054865602134148),(34,17046569015),(38,77078245444448234050519202),(39,1143994578895929470),(48,81073589989720068),(54,623988277361513036796581281932),(65,3166850113202627106908418604445470220431294481),(66,262466260059102798556430442500),(68,932352885542494341),(74,1121523314164293729),(75,66800826099900788803485832),(77,968378385771675814),(78,7563885733582201782407),(83,1004407731942195343),(87,16913375373),(89,8523251547150365376681),(93,1121513419298078868),(96,9408979012556504359093),(97,136903426236500),(98,9335151503865624060082),(100,8449505102702283374754),(102,9224471039422762246291),(103,76473782561670215822319804),(104,1491011),(105,117661972979867),(106,968374535534575763),(108,70126147105799939059515524),(110,209462669778973),(113,125359158239381),(114,64987511328590275713990710),(126,2924865),(133,4612100396326377136157),(135,63475357754257671850197139),(149,140754199961781),(150,8523395679379462021252),(155,67),(160,828762948696703111),(163,121510062096436),(172,562996686692458525),(173,1139547061610004600),(174,140754200355045),(175,67103463518288104782012566),(176,5152252031876799858599500044206227),(177,8560329682331811217570),(178,1153060607929073883),(179,73752887540551840397705364),(181,5172564160201938812958670295548046),(184,604184865318402917431044898984),(185,107599010140683813456879657),(188,139654621479033),(189,12080611380),(190,9445746393866841620625),(191,6247586343998958740120056403238932),(196,633902378470289132129839653026),(197,569519219118942952499522371718),(198,1441220603456757777),(199,1153045214095073465),(204,828762948898177174),(205,11806425146920106450973),(206,139650057314356),(207,4169419077550594138141),(209,111225787599531549271654441),(210,9371990951566763475142),(211,117661972242516),(212,1098995421161300116),(215,1148557008301646014),(216,2287643989510319243286),(233,106389641527148872808505361),(234,1607818055877165076),(242,1121517267924459668),(243,9408843898519966613556),(244,345768760423008260602903235024471647821979),(245,14647097636781151133702),(246,549710363109187388973622886534),(247,4685981958111477760031),(248,1148557009174143191),(250,71939646596776408078729384),(252,1121517268192895172),(254,13134550210373489074181),(255,169331569106989),(265,810742502202318980),(266,1040432681274720391),(267,1026915284316102788),(268,1026919682362613892),(269,1026919682631049348),(271,2150098843603716459575852614696964),(272,7342659925882862485639),(274,262474118261465293877613486089),(283,819750800968704134),(284,1035927981531660455),(285,1035923583082487942),(286,1035927981732978822),(288,1139534415213011092),(290,75264155684695099590377606),(293,572010482547023901),(294,97318457409577),(295,959367336615452819),(296,9187519006127777194121),(298,136901278269492),(299,954863736451006548),(302,8560118009301034123397),(306,16711590057),(307,123709488251087),(309,123709353918621),(311,8523409190179820552351),(312,75264155698221294521008294),(314,126455917830196),(316,13577312604388730732585),(317,102266259734690),(319,267426484283500693791774654472),(321,105016045478050),(322,101167217770629),(325,98967322140813),(330,77380587606841232384024780),(331,1153045214430683343),(332,574473698252265855907775185030),(333,40546241087151246336802813209816236200),(335,139654017433777),(341,16040902799),(344,175925014814737),(354,11879645328),(355,309519165776233357734404456468),(357,1661887643107762244),(361,1144019320726470803),(362,80273342496881),(366,3837377668280903606292),(367,11363757346091306352669),(369,139650191573095),(370,1117015867253227606),(371,9798992004),(372,846777897163456660),(377,855785096552554646),(380,9298280535365206507668),(383,8523364137141049639047),(384,11806479219254102499369),(394,1441255792191021088),(404,1878035133500973082),(406,87971467542661),(408,73751264222569753256050836),(410,1139528367697362984),(411,968372886065676340),(412,140204713124069),(413,9335083949869669720237),(416,1441220604194979871),(420,563012082002665504),(422,136351656640599),(424,6789217066326187851933),(425,5172586445541862751690318784282774),(426,1139514621251829917),(427,136901278040116),(431,9335020892327188381855),(432,138551150149807),(433,138551150149788),(435,1121523314164293758),(442,1000293939306801620494789812256),(444,76775792516004260946919583),(445,1148522920622260386),(446,1148522919883980959),(447,1121496924476006559),(450,792358703388087824163717586961),(452,8560302678328783331490),(453,125908847075538),(460,1153045214095073440),(461,139654621216888),(462,887298196832829572),(463,896305396087570564),(464,950348591616016516),(465,136904701550761),(468,1441214007326769193),(469,1044962122311065735),(470,3689691126247949647876),(480,9335034403677772824780),(481,117659824758836),(489,122060220784775),(490,9408879933364500881543),(492,1035945575865442438),(493,1008893187614048289),(494,120410952949910),(495,76775349875234926388306086),(499,120960574595205),(501,9187577550725788926076),(505,8560329696077518348423),(509,126452360929359),(511,923326993851793540),(513,10921224654903010828329),(514,959380530956247174),(516,562984041838837792),(517,986377388634980484),(518,3752691471361645781828089841704982),(519,65894242622850078675615876),(521,61147003104702867452716371966354128924),(523,8781690632659889864870),(524,1153060607123661005),(533,1013411081765437587),(536,9408979024647776305248),(537,13577312604388730724400),(538,1153060607929049303),(539,77380587570808036982833302),(547,131406069620886),(548,76473708774693921722433724),(550,76168082578365722585899056),(558,9371959419221404950654),(569,9224371956933029240979),(570,71335183677961896652873934),(577,1139547059529613432),(580,120960574849172),(583,9445872513348978516116),(585,5192923331760797973110725486944392),(586,127557309071529),(587,569517405619501529370367164550),(593,8191322751510859112615),(598,9297839136966555172918),(600,1860038329325281306),(602,98964167368756),(603,1121523316177870983),(606,1148554809278128309),(608,76775054655261157344133270),(612,1711436583985127484),(613,14093884491595690663998),(618,9408884439714182652111),(620,2515281263158786803703400460992540),(637,118211795648564),(638,8265136760400524206236),(639,98964167467060),(641,959375034069352613),(646,7932987261437885997188),(647,106389051208812818512216095),(649,9187550532977523728510),(657,623989487504961895271482228884),(665,9408879922918536241297),(666,1008928926440464542),(667,1148557009912176828),(669,8597151129379880214690),(681,15369674899),(690,15436906723),(695,107598382910851808959569961),(696,7859123709654858776628),(697,117111747141780),(698,122060220711091),(699,9445872513349314060436),(700,122060220833990),(704,1062977070777794724),(705,136904701550775),(707,131401304367238),(712,75264044810564872736071710),(714,92368640811048),(721,126459139006569),(740,279808000370424893023302664236),(741,117110337618053),(742,1441205211233591313),(743,1441185968370737169),(744,1148554809748234455),(750,309519165997544756919495245870),(751,8191322731717166416004),(752,307042076882518952194490089516),(754,77380587539282836839481501),(757,4612172464368527114300),(758,138554371571884),(765,1116979029250982008),(769,1144045712361316558),(770,139653413257342),(771,131407076245678),(772,139654017433791),(773,134702456709255),(774,1139528367697477686),(775,111225344855152483302187025),(776,14130714927699797540944),(785,1121527714492850367),(813,9445746397715266904224),(817,572025878662783007),(821,139104932864169),(826,9408969982265559056532),(829,70427862038360933633769640),(833,1121514519011033236),(835,136901613240372),(841,1153060608667254972),(843,1148536116574019782),(845,9445881507354093740192),(846,73751264213560902250299453),(848,1013428127752904839),(867,4612194980714175078429),(868,1121531005711491109),(869,1121523316177797284),(870,1787965337157812228),(871,9187541525778134745284),(872,38387564232372773464571935),(873,3318039),(874,125908847091925),(876,229252201357332),(877,1121512867863978068),(878,136904768659639),(879,4612194985665198784553),(880,122060220711071),(882,9002961468658854166676),(883,1441220604396478512),(884,3481873),(885,1148541614467727558),(886,4462669914206844764081977826623621),(887,990909030104211589),(888,120960574922900),(889,3514653),(890,3416349),(891,227799103071321209012989624332),(892,139104663568468),(893,3547421),(894,3383583),(896,17181909221),(897,139102516387987),(898,3252519),(900,3449129),(901,3481897),(902,1148541614467629239),(903,3547433),(904,14352044320389790793794),(905,1783483730447679532),(906,139652204650580),(907,1842030525603495980),(908,11363649242107258052628),(909,14942340130748496445506),(911,860220517733629972),(912,1148557008301703387),(915,2150128559605231334346751075393563),(916,3383607),(917,139104932913336),(918,3252549),(919,1148557008301383839),(925,3547457),(926,959367887847751827),(927,8412674664949647474820),(928,756685010740740136),(929,1026900988382969956),(930,14610298737421724516418),(932,1134987379439861884),(933,1143994578694602878),(935,999917329071923359),(936,3449173),(937,1121496923267915924),(938,1148554810553598177),(939,963850593599782998),(940,8264708851355110244382),(941,76171329691790631067238596),(942,41875631349641538574462892408747393189),(945,3514721),(946,13134590746619634556996),(948,3416421),(949,3449189),(950,3481957),(951,1148544913673740471),(953,140754200355029),(954,307042076661112988414421516332),(955,123709488152735),(956,1008886589873487968),(957,1098999269787607236),(959,3481969),(960,810728206269186100),(962,134154714497157),(963,9445746393866908729503),(964,100067639189659),(965,963869836059918422),(967,229256563753020),(968,1387164214124421140),(973,9187550532977523359841),(974,1387164214594281513),(975,572010483016966175),(978,8560316187477793742984),(983,1441185969176043549),(984,138548934582325),(989,208915598581789),(995,9408979013657022865618),(996,1044962121103302792),(1000,16711983287),(1001,1117012568181407864),(1007,963870935705747542),(1012,604182445769487558366634754144),(1013,711649014467035166),(1017,968387732627292295),(1018,83021986971678),(1024,1134987379641188476),(1029,68725986803741),(1031,64382089111547529435299997),(1033,572017632325533727),(1034,887309742778802308),(1035,382835108606115869),(1036,101166412464278),(1037,1116993323036344440),(1038,628948804001783746175322800278),(1039,959370087072440498),(1040,118210788761747),(1042,64987068543702455215636612),(1044,71637267518359673010102420),(1045,963850594338021462),(1046,1153061707440578720),(1047,981897982155833478),(1048,1144037465621373086),(1049,968375087236645000),(1050,123709689569486),(1051,1148554809278431392),(1052,16979255381),(1054,136354877866071),(1056,16644882519),(1060,140754200355000),(1061,4612194980714644938793),(1067,262474118076966323544475885574),(1073,1044962122512638121),(1074,8560329705973257527465),(1083,1013427024684040328),(1085,1441205211233746975),(1086,1148541615004549255),(1092,1135008823070654518),(1097,959381083127947397),(1098,9445881522747256512685),(1099,981901280825409620),(1100,77380587633871626778149068),(1102,9445872501804441968788),(1103,1026940575633997924),(1104,125908511531156),(1106,77075810226508334890238102),(1107,8523395679379461947524),(1108,959359089606967336),(1109,123709756727446),(1110,77380661434346623051677854),(1112,1116972980930379896),(1114,9187478468785342161058),(1115,37783101313557161385992224),(1116,139650191056927),(1121,1387137825308483604),(1138,1783483730783207455),(1150,118208171507857),(1155,5192928284428129117191315299475606),(1157,76171329691790631067287748),(1159,105015844151461),(1160,1139514621721690274),(1167,1441184869798633501),(1168,123159665344633),(1169,626473226892776360600414953525),(1170,554664542999747723825853546654),(1171,1441205211099373585),(1172,118211594543254),(1173,633902378470018916152197423266),(1174,8191336271656999207062),(1175,1031448573777354916),(1176,34156139364759487774007332),(1177,3416445),(1178,14056855885013754445856),(1179,77075810226509984157679766),(1180,5172588922931881048809895034667170),(1181,1153061708313116883),(1182,544759509646406076895413289100),(1183,1148557009912430812),(1184,127008962683044),(1185,140202162667679),(1186,3383679),(1187,101166009729078),(1188,87970997764241),(1189,77078208528443739909587127),(1190,123709488226454),(1191,9445881505704490705103),(1192,117112082702469),(1193,138003004956805),(1194,1441184868859109393),(1195,134702322122872),(1196,1013411081899655304),(1197,120960574963893),(1198,123707138703412),(1200,9408979025203170083004),(1201,140754200363221),(1202,1148557009912398008),(1203,116009349562505),(1204,101712879058984),(1205,140204713124072),(1206,73752739705359132359704672),(1207,631424382439402580109776027768),(1208,7932847631706153353351),(1209,9408668240539762811030),(1210,17181909161),(1211,9408668240540568117398),(1212,3416405),(1213,1144032512986611838),(1214,9003074083391570215081),(1215,1044962122311327910),(1216,3726512548007251353632),(1217,15348127970173423058976),(1218,11400574282943886073892),(1219,127008023134358),(1220,140754468937912),(1221,623995532539951397781544075412),(1222,139102516822221),(1223,9445881522748867313852),(1224,14899929223),(1225,140202162249863),(1226,1148541614467235975),(1227,4685968442362444513312),(1228,9408979022453115945148),(1229,238055072448572),(1230,18740564052032768300023828),(1231,81919253839900),(1232,959359089606295592),(1233,756686656652083240),(1234,136905640345652),(1235,136905573728425),(1236,1116974629257904180),(1237,445705566861896854066581282848),(1238,1143996227424780340),(1239,81921133150260),(1240,262470492037476332793191841836),(1241,968383332164452484),(1242,1121530463204597941),(1243,604186074354943536044875022504),(1244,954862087519248519),(1245,77380587498728999716487330),(1246,716158662482231432),(1247,99517144940692),(1248,127557107761288),(1249,981902929958592674),(1250,3416373),(1251,720658413684662405),(1252,14430126215),(1253,117111746961555),(1254,7859209291242790887558),(1255,9371914378823125229689),(1256,76473782561664169179316385),(1257,88521222914078),(1258,70126220951342273326080198),(1259,125909182636167),(1260,340322912878049595222002457726033773895814),(1261,98964100350004),(1262,1144051206965936168),(1263,950360688727212182),(1264,9335052421375286984858),(1265,1148557008301629628),(1266,114362498449543),(1267,1148554809681158351),(1269,995412629462950021),(1270,563009332753899549),(1271,1148538315932745878),(1272,169882935853116),(1273,4612100382582011887636),(1274,34155880916661280966967316),(1275,3121473),(1276,1711436584387518493),(1277,117653515935785),(1278,117111746961556),(1279,1441221706256875551),(1280,77380661420850670462550222),(1281,176475643224084),(1282,140754200461493),(1283,1153061709319880926),(1284,3732359553223034108255305516523556),(1285,4169419057209629024294),(1286,77380661434358720095813794),(1287,122060489285791),(1288,1013427027972497541),(1289,9187519004480523124904),(1290,76775792385399871753076884),(1291,130857387729111),(1292,1139531116677685405),(1293,9335151507164830122189),(1294,13134545706772720951337),(1295,4685743240939995267092),(1296,8707854109071897763973),(1298,169333179719700),(1299,1026920778988101686),(1300,828761847977091205),(1301,279256165802835988),(1302,6789226076823507574836),(1303,968375087236694163),(1305,176480005750844),(1306,77380661434355418943291554),(1307,175933739204640),(1308,1121489226619396244),(1309,9002857885867559002276),(1310,3547445),(1311,13614134027244725207072),(1312,9482747975546707083364),(1313,1157565308677881968),(1314,1157562001888608368),(1315,968375087102427283),(1316,9445881510103007060174),(1317,10920981453922841731110),(1318,1098995421160743045),(1319,97020466474680590499446801),(1320,8560113498003617153156),(1321,9002839869819446468756),(1322,73751264213560905203613829),(1323,1121499673590669476),(1324,1121500773102297238),(1325,9150598471093557911672),(1326,139104932896993),(1327,208915598770229),(1328,9408965508355497320607),(1329,9482747984896851370134),(1330,9224471039422963835027),(1331,9187519006129790566568),(1332,123709689569415),(1333,235299515310100),(1334,7674566190327676371077),(1335,136904768659640),(1336,139102516822173),(1337,1134986279256465449),(1338,1135044007711178792),(1339,140754200363177),(1340,101165137297441),(1341,279256165802868768),(1342,1711436585461653596),(1343,136904768659625),(1344,122060220833942),(1346,69219231389185426411004063),(1347,113260906021007),(1348,1878056573507805204),(1349,136900540366996),(1350,1144031963700273247),(1351,16712007861),(1352,623995531322313148935049543828),(1353,8302025743298779676831),(1354,136904567095465),(1355,4706088545452770078841890384674952),(1356,1013429776952729733),(1357,123159664394295),(1358,140754200207544),(1359,139650795937950),(1360,1044962122512515238),(1361,628948804149573897389529006278),(1362,1121517267790217412),(1363,123709756727494),(1364,17047142521),(1365,229256563884092),(1366,9150553435095270719608),(1367,1013422626704695429),(1368,100066833129512),(1369,896317493198864519),(1370,828761847171096613),(1371,139654017376430),(1372,1144031413340717084),(1373,9002997513400737833108),(1374,136905574113464),(1375,69521167673649961752740008),(1376,569516195697485668369336287366),(1377,101166278246535),(1378,140754199961769),(1379,9002839869819446362245),(1380,8486204891529061244949),(1381,4612122918172804587537),(1382,9445746396066401747101),(1383,8302034749398522790045),(1384,101165808459909),(1385,1711436585461653564),(1386,1148557009039925461),(1387,14362787961),(1388,101165808402565),(1389,136904701681848),(1390,1134994527406293116),(1391,8523251547150365376687),(1392,8523224525002509721750),(1393,105014636109975),(1394,139104663568484),(1395,1044962122310688903),(1396,117112082825397),(1397,37783101313563760603562032),(1398,69218899316263053487014021),(1399,1022418282630906004),(1400,118211795779765),(1401,633901773896676366566932840608),(1403,1148541614467629206),(1405,1144019321397559454),(1406,1711436583582269469),(1407,1135011021691650204),(1408,125906363785349),(1410,279807698323486957053413761044),(1411,828762948898250902),(1412,16644751542),(1413,1044962121102721159),(1414,1148541614467727510),(1415,963870386419851397),(1416,1535761561820725280),(1417,9664077865),(1418,136901614297140),(1419,11806488197315359408159),(1420,118208238616711),(1421,9408961008051854213216),(1422,981897982156128310),(1423,309519165960709828213360525348),(1424,1135030266232430748),(1425,1153045214430617760),(1427,309519165702405850142901403680),(1428,1008928926104912016),(1429,17047683159),(1430,1135007172124975158),(1431,1153061709118423103),(1432,86871083065377),(1433,140200014946463),(1434,77380587570812985120686244),(1435,87421241950353),(1436,125355601207437),(1439,76473782561670216627486877),(1440,1157563658740170975),(1441,122060220457095),(1443,9298280543609596903526),(1444,1135026966690889852),(1445,73752334255292427660927028),(1446,270245117921886240),(1447,127008694296791),(1448,9002857885867424759941),(1449,1878069771674361916),(1450,1445724207446794300),(1451,4612194980714644840480),(1452,122060220809351),(1453,15385147569556574478372),(1454,134705074331846),(1456,10921224649951651635236),(1457,123314603042287727034376258),(1458,138003139313814),(1459,1441214007192395808),(1460,1139527816062607517),(1461,15503909011),(1462,1117018059497611305),(1463,130307430523052),(1464,77078171589914098054824056),(1465,3300910480223486312211331095030585101226680356),(1466,1148536116573946015),(1467,936862535100989575),(1468,990910129817165981),(1469,77380661434362020106969276),(1470,140202162667727),(1471,1135030815786934396),(1472,9150589481488032718968),(1473,136354877923448),(1474,1117010918443573368),(1475,1144034165945630846),(1476,1144038015041675390),(1477,968383331761438748),(1478,122060220391559),(1479,13134644792564009181252),(1480,557134981030346132099586736261),(1481,76171329691791730780242053),(1482,114857251049340192068108348),(1483,118211594150023),(1484,968387732626989206),(1485,9150553421901131186296),(1486,13577312605488242360361),(1487,1035947774888738918),(1488,208915598639163),(1489,9445881522746920722591),(1490,9298163434072474353694),(1491,134702322122836),(1493,8228216230858358964254),(1494,108312969494662),(1496,77078319285482020820205758),(1497,7932955736241568268447),(1498,140202431144134),(1499,1148544913002610895),(1501,981902380337037398),(1502,31434358922440823179313160),(1503,118211594346631),(1504,136904567087273),(1505,9335169515514481582200),(1506,9150553435095270621214),(1507,74961333834901890245099640),(1508,37783101295547712826540085),(1509,127008492937429),(1510,1044962121573073032),(1512,981897982156111924),(1513,77380661366798129219485894),(1514,86441664369572614550798343),(1515,563009331210453024),(1516,1337626270712234020),(1517,8228216247351033626654),(1518,101165808402567),(1519,9408807852679108116639),(1520,9371954918371362455710),(1521,981897982156013608),(1522,9297978721614351212598),(1523,1040449725516660871),(1524,119860593524848),(1525,136905574121655),(1526,628941248031114869486241693846),(1527,2292179711696774801765023678332960),(1528,118211795656837),(1529,73753035317191154129731720),(1530,127008492937366),(1531,118211594543263),(1532,1044949476047986823),(1533,8560316187477793636484),(1535,8560298169780749336712),(1536,1044957722989609096),(1537,8560298179126598172808),(1538,127557309087877),(1539,8560316187478465282246),(1540,31131869213120133549252630),(1541,136905573720233),(1544,9445881522747927675086),(1546,936857587298787463),(1547,2029358041783033126934),(1548,112713230590085),(1549,122060220588167),(1550,981889732597473426),(1551,8560320698775479427205),(1552,12987449133546267705376),(1553,756690507694317608),(1556,968391030222250120),(1557,139654017458350),(1559,9408961004756541432034),(1560,1441205210763886623),(1561,959367887847833764),(1563,77380587521267338415693864),(1565,139104932864184),(1566,1148554810553540792),(1567,756692158707171368),(1568,9445881521098660233422),(1570,604183654732200676539210399892),(1571,108314244595845),(1572,123709488251039),(1573,1148554809546907832),(1574,6198808617041080418325),(1575,1013411081765437588),(1576,140204713124024),(1577,9445872506202152755387),(1578,122060220809399),(1580,968382783885336742),(1581,111225344855152483302244369),(1583,16711983288),(1584,828750303037816967),(1585,101165741252743),(1586,14093884491596093440031),(1587,968375085692944519),(1588,1049447026616762533),(1589,1008926177124515936),(1590,101165808386183),(1591,604183654732200676539210301572),(1593,756691059061342248),(1594,9187550532977523703905),(1595,1121530463204597929),(1596,1121526065091354820),(1597,118211795796118),(1598,122060220588179),(1599,1157564758922887337),(1600,69520245219352135872135336),(1601,1121527164602982497),(1602,1121522763334205540),(1603,13134590746619634556964),(1605,1098999269653364869),(1606,563012082606710825),(1607,1121517267790217349),(1608,1121523315238346888),(1609,968375087236456583),(1610,122060489285767),(1611,136904768790711),(1613,8560329705975069728903),(1614,3394583752918306299933),(1618,1098979476296196244),(1619,139104932864183),(1620,77078245408419437031456927),(1622,5940360551824118497308),(1623,139102516387973),(1624,120960574529669),(1625,123709958094993),(1626,1013431976714281105),(1627,9408979012007554154656),(1628,562996686826504221),(1629,995408230879887496),(1630,1148545463832297679),(1631,140202162692255),(1633,1013430876867518624),(1634,122060220711095),(1635,9150404814658904178836),(1636,9445881514501254799550),(1637,8412679160296561352741),(1638,1031438677165801605),(1639,125908377288852),(1640,1387155418501259293),(1641,70126147096801536703266948),(1642,101166412382356),(1644,76775054668776904833876118),(1645,1153045214564941981),(1646,1044962121572974728),(1648,9002970490153370960005),(1649,238048294379540),(1650,17047535737),(1651,1148557009912316094),(1652,140754200461543),(1653,16712106153),(1654,8744747577974843482260),(1655,100617462079638),(1656,999917325514866823),(1657,122060220252295),(1658,122060220833975),(1660,8707908163811694452869),(1662,16711999669),(1663,126458870366263),(1664,136903493353641),(1665,16711852201),(1666,169334790389813),(1668,103915929854108),(1669,139102651064525),(1670,139102651064477),(1671,122060489285782),(1672,1044962120297414791),(1674,1031427681043259561),(1675,8560329705974398263431),(1676,123709756727431),(1677,123709487833223),(1679,1031438677636071560),(1680,1878069769794920477),(1681,125908847075476),(1682,125908847075509),(1683,1008892638194090080),(1684,120960709206197),(1685,118209647952019),(1686,1098999269652856979),(1687,127008023158934),(1688,117110136447136),(1689,123709488226439),(1690,125908376780947),(1691,1067476821644779680),(1692,999917328065110165),(1693,13577880060690558484521),(1694,169330495365149),(1695,14765695109),(1696,1711436585126035509),(1697,127557309087913),(1698,968375087236792486),(1699,114362498449541),(1700,1909594968730337333),(1701,9445881522747927412910),(1702,101167351988359),(1704,17181909173),(1705,101165808377992),(1706,9335169515514951745656),(1708,140754200338616),(1709,959367886438203525),(1711,5192928284427907616650293788524700),(1713,60150036978055297937506438),(1714,8191322743814277611670),(1715,1013411083510341768),(1716,1035945575865442455),(1717,1103486374659940518),(1718,9371648620262064889941),(1719,111225344837137533896097839),(1721,1044958822367002760),(1722,3726521559055132393513),(1724,1013411083510341780),(1725,1071984270166843558),(1726,127557309087889),(1727,1139547610023633080),(1728,623991905946860888497117528197),(1730,9187491959238963527804),(1731,1013422629388877957),(1732,1144051210187161700),(1733,76473118415829319271751849),(1734,77682892871248528165757078),(1735,77682892853217634901483670),(1736,1148554809278136489),(1738,1116980128896811128),(1739,9150598491985956544632),(1740,9150598490336890331256),(1741,309519165702405850142901272593),(1742,9408961000907847622825),(1744,9408979025202096079020),(1745,126458870620256),(1746,1139547610023395497),(1747,1139534415614607388),(1748,1013431426018943123),(1750,1148557008704381135),(1751,9408956494009484279928),(1752,9187577528179961495648),(1756,959367886371168368),(1757,8560325195776425787526),(1758,8560325195772399239237),(1760,9150598490336890830968),(1761,1144001726661034110),(1762,60150848751903525773131908),(1763,71939646596756617003720870),(1767,15436529751),(1768,15348200036564359315504),(1769,111225344864159682556985361),(1771,9335169517714511872120),(1773,136904701550776),(1774,9335174024054931456054),(1775,13577312604388730871825),(1776,77078356151935922735431837),(1777,8117288054694178029629),(1778,9371648620261259255829),(1779,9335173998769787944988),(1781,1130507972356915350),(1782,9445881522748531531966),(1783,1153061709319626942),(1784,8818399452329718177942),(1785,127557309087879),(1786,851279296895164548),(1787,9150287688079015387221),(1788,21103786620225480697445307646606786604),(1789,136349240860792),(1791,1026943868463816800),(1793,1031444175731146949),(1794,13134568225872583925796),(1795,123709689569413),(1796,68916926115772029073621128),(1797,9335151509363181977757),(1798,92368641335345),(1799,140754200461495),(1800,1153058410179985462),(1801,5172588922933209345002986626514996),(1802,75264635322571110884180116),(1803,75264118597531275795546214),(1805,9445872513899338244253),(1810,1153045214430625949),(1811,860291444757594268),(1812,75566055071188231870718099),(1814,9408884439714383716527),(1815,1139536613564719249),(1816,119687567112829833253822501),(1817,136351656697976),(1818,1008923424519667808),(1819,1004404982089474194),(1821,279256165802967060),(1822,136900540366998),(1824,139104932913377),(1826,828748653032251528),(1828,1076480171736342663),(1829,136905574113449),(1831,139102919499972),(1832,1121496923267842196),(1833,819740898182479925),(1834,105015575683230),(1836,9335061429123894853728),(1837,127007553274025),(1839,1153045214564942029),(1840,1139527814586032285),(1842,127557309071505),(1844,120960574849181),(1845,1144034166146474110),(1846,544757999374687866886466633860),(1847,819743653404000272),(1848,125908377272489),(1849,1044962121035686024),(1850,65894242622850079749456006),(1851,1013431976714698897),(1853,73753182891143744342892677),(1854,139653412798519),(1855,436883252272463901),(1856,85771571437601),(1857,3726679181193464061981),(1859,131407076188334),(1860,77380661294731186580938902),(1861,127008023134391),(1863,9187523502031695700118),(1864,1148544913673740501),(1865,77078208514932941027475639),(1868,138552827412535),(1871,139650056773684),(1875,176480005619772),(1876,563000534983114784),(1877,4612194975766842515488),(1878,9187311783364406968349)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c626d84e717c5 0x213a33bc4a910a1 0x216c69786a98c92 0x243a355c84d0b06) (w 0xc3413086d7859e 0x58c18b807d15c2 0xadc0c641638b76 0x190c59983788e8f)) (q (w 0x23d4646891286f3 0x1e9e57682128e9b 0x21c607580f905cd 0x21a44678c8d11ad) (w 0x46c1bc8d2f0c92 0x109c48548d58016 0x16cc1da81710afa 0x21d22bec63f0ac6))) (q (q (w 0x8fc2be88d50e9a 0x2c1bc85830cf2 0x1aac116816286f3 0x2c08d847706f2) (w 0xde62d8851282c7 0x29a289c8ab1531 0x18c40ad40a7854e 0x5e632c817882b7)) (q (w 0x383a153c4e91cb1 0x48c3ef457d8c6a 0x1d3e28f874e8d57 0x283a390c5170e41) (w 0x4042b847df8a52 0x235631c8a1a8ae3 0x39ea431c5c110c5 0x48c74748f18c82)))) (q (q (q (w 0xfae31a83ea921f 0x253a2bbc6bd0aed 0x18ec067494f8a5a 0x257e31a8e14819f) (w 0x17820c4c6b70311 0x245c845c78b8e 0x27561e889d48bc3 0x25ba4e7c9cf02f1)) (q (w 0x218c6c5496f8c82 0x9c62b1827090c7 0xcc22d2c5a505b9 0x18fc0b84331994a) (w 0x1bb601a86ec82e3 0xd8a249c6250925 0x6f404143639abe 0x2d414e80a88107))) (q (q (w 0xec41fc49e9817a 0x1b41448194941f 0x33b4036428b8516 0x2c1bd4a1b815e) (w 0x28c61348afe9447 0x3961cf83a101c9 0x2a0e4678839117d 0xf1c3008c2b07dd)) (q (w 0xe2300c5b718ea 0x106c03681950512 0x181c0264a99883a 0x1de2303c26d04e6) (w 0x25fa570c1170242 0x2724bfc5630b66 0x137c66d409d811a 0x2be628e8cb695eb))))) (q (q (q (q (w 0x1e1a57fc0ed1a59 0x240232dc51f0cb6 0x12ec5384b0399ca 0x13c4591855d173e) (w 0x230432489010d7a 0x2e7a25dc8d11072 0x12ec2a6816508b2 0x192448086bd0832)) (q (w 0x59646888391182 0x60c4cc864f1209 0x1af40b2856102b6 0x2344324890109e2) (w 0x192446089010aee 0x2e7a0b2c8d11072 0x13c47124183852e 0x117c0c144bb8d7a))) (q (q (w 0x1af421a84f10976 0x1474672418382ca 0x336c0c1890102ca 0x60c581416589e2) (w 0xc3a0b2c1650d72 0x9cc16041838262 0x7440af42c184da 0x162c481415f8a56)) (q (w 0x14745ae86550d5a 0x19a430d865711b6 0x194448e86bb1636 0x269450244bb8a7e) (w 0x15e474c452b84aa 0x107426d8b490872 0x11a474c45478a8e 0x3a6220dc41b090e)))) (q (q (q (w 0x15745918b490a2a 0x3a622bcc57d111e 0x15e409e854d1502 0x223c31a85470836) (w 0x157c20dc3eb0afa 0x1aec5408a9d027a 0x9f410f45478a3a 0x1bdc4ce82f702ae)) (q (w 0xc9439486f302ea 0x1c7439287b1037e 0x29d469e81fb070e 0x201c17a88b3121a) (w 0x9f61b487e501be 0x6c13e83e10cd1 0x280420582a911ee 0x41c08b86ad0d62))) (q (q (w 0x343c5538c950ce6 0x253c5a487df15ea 0x15742af84c5083a 0x232428e86bb107e) (w 0xaf448a401b8a8e 0x34f44e28733071a 0x201c3e087b106de 0x7740ec81e10fca)) (q (w 0x151c464801b0376 0xc6c4a586688037 0x1aec295801b111e 0x157420e855e8037) (w 0xbde326891c84fb 0xc9642e8a751b22 0x8b405986bb07bd 0x21941e38ac50632)))))) (q (q (q (q (q (w 0x188430e84bb111e 0xc944818a750b86 0x195c44740b390ba 0xd140df8a2a864b) (w 0x2cc4d3885c87bf 0x7743d844bb94ea 0x145c2738b488a8f 0x4f42af85610a42)) (q (w 0xc9220dca9d0836 0x6c46d854d8636 0x1d41ec8e088af3 0x223c08f8d851092) (w 0x312c00d88db0cae 0x162e29085610af2 0xda43858b61060d 0x195c4ce8723111e))) (q (q (w 0x37c15b87b10e32 0x7740f087e50f82 0x2dfc2c546f78376 0x1b2447b859f0dee) (w 0x30f462586690c42 0x14ac25d85170af2 0x15e6464801b11b6 0x1ab433486230abd)) (q (w 0x1bdc61e861b0d62 0x188436488f70b3e 0x12ec61e8c4b0cd2 0x162e00d88db0a56) (w 0xda406f81c91339 0x7ec35887e50f62 0x19cc57a87c114e6 0x1c045bf846511ee)))) (q (q (q (w 0x12ec2c5813d0abe 0x15e623b85790a56 0x106e2bc841b1191 0x6c46d857d0649) (w 0x23dc2cf86f6864b 0x312c33486210d92 0x195c447831b1c1e 0x232400d88db0976)) (q (w 0x24522bcc52b064a 0x1ec450486238572 0x30f4364852b0976 0x15e4334859f0976) (w 0xfb471246c98836 0x145c5a486c909de 0x19a40a8858b0a42 0x15e419288c90836))) (q (q (w 0x6e00d88db0a9a 0x382424c84411ad1 0x1ec2af856102a2 0x21246ac81e108ca) (w 0x240c00d82f6864b 0x194444743ed9092 0x24741f6831b0837 0x106020801b8036)) (q (w 0xc6c6a68ad90e91 0x24743268b4687db 0x269418f801b0d76 0xddc226454d84aa) (w 0x24740ee81d9100e 0x6c48a82b90d76 0x11322bcc54d0976 0x3614403837715a2))))) (q (q (q (q (w 0x1aec48e811b0636 0x12ec00d89150572 0x247420d85790a9a 0x2f9a20dc01b0d76) (w 0xfb2226cc9b0c52 0xda41688d750a8e 0x245415c830d0616 0x1f4447b831b0976)) (q (w 0x6ec21583ec8a8f 0xae41c783950f62 0x292c38587370636 0x23dc25d8547043a) (w 0xfb225dc9150fa2 0xc2440382d103b2 0x247425d836906ee 0x223c18d801b0d76))) (q (q (w 0x240a020c41b0082 0x10412a864d19fa 0x10600d86bb123a 0x19344818b7f12bd) (w 0x3d4275848b08d6 0x232431a83eb0002 0x6c35d891d0082 0x1084603401b8a7e)) (q (w 0xc4452a404187de 0x444e143eb8592 0x11ac26d838a87db 0x12ee325888e8837) (w 0x129c46d85478246 0x23245f888da8a9b 0xc222bcc4ab0952 0x2b0460d858b8d4e)))) (q (q (q (w 0x1b262db862d0cbe 0x1bde00d84a71231 0x1c7607b80e90e91 0x1bde37b84a511d5) (w 0xb34394c0751001 0x12b23efc167029e 0xfae1f584ad822a 0xc7437b8d011191)) (q (w 0xfae1f5888e9003 0x20044a5c6491231 0x29343168ac69333 0x12b6256888e933b) (w 0x1cf41428c6d0e91 0x28061e58d7c934b 0x1d72502c4ab1191 0x18fc2b18941076a))) (q (q (w 0x48408b87488ebb 0x246425488ea949b 0xdbc31181b094ab 0x188e4cc885d037e) (w 0x88c4818ddb1295 0x2b7440381070c46 0x266442e86f71192 0x188e2568a4d11b6)) (q (w 0x236c311831f1295 0x192c48c4623949a 0x29ce444831f1297 0x29d623584db12b5) (w 0x2b0627380fb0de1 0x30cc52989990a05 0x18b407d84890c86 0x140e69488db12b6))))))) (q (q (q (q (q (q (w 0x140a57ac64911b5 0x6c4a5450394e6 0x2c0e47588891297 0x252c4478cf515e9) (w 0x269607d89a495eb 0x252c4474b039606 0x2c0c2a48af49297 0x140c475801b1232)) (q (w 0x146c62a894a8a07 0x236c234899911b6 0x2b045a485031332 0x2692281c8eb14ea) (w 0x223a4a5ca731a62 0x269648189998caa 0x228469789bf0e7e 0x1cf4394473f81f6))) (q (q (w 0x1cf607d814f19aa 0x12a446d8bf10e7d 0x1cf418f89190a06 0x29ce2bc89188e7f) (w 0x2a420e82c1016d 0x78c51883650a46 0x2ce41f381871642 0x2d446198a53175a)) (q (w 0xb2408a811f1602 0x3ec44783eb095a 0x4f4281853f0c86 0xb064a5873f0276) (w 0x1cfc57883b71499 0x1f0415b81b086cb 0x1f9448181db0446 0xd9458786231bb6)))) (q (q (q (w 0x6ec1b7864b1232 0x1cfc09e8107100e 0x217416082f51296 0x140c2bc8a4c8583) (w 0xfac25488da87d7 0x236a1f5c5030e7e 0xfac48c83651002 0x62c29142c18582)) (q (w 0x34fc1db8abd1642 0x464281853f0c86 0x47456e813b027a 0x252c16081d101f6) (w 0xb042818add14e6 0x24621b2c73d0317 0x140c1b2831f0952 0x11a41ee898a86cb))) (q (q (w 0x7440c5836511b6 0x190c07d894b0582 0x37120c5c5030a7e 0xb0616480f701d2) (w 0x12ea1b2c18b1409 0x3a43a483cd104a 0x23aa1f5ca4d063a 0x15344df44ad86ca)) (q (w 0xfaa281c18b1192 0x236c132891901ee 0x140c0c588c90dee 0x1b921f5c2651232) (w 0x4845ee45038c3e 0x188e322891c8af3 0x1cf608b84711619 0x1ca44ca871d0295))))) (q (q (q (q (w 0x236c31184ad0e7a 0x151c0c588c90dee 0x62c46486f711b6 0x291c3948150895b) (w 0x236c2568919063e 0x151e0c588c90dee 0xc7c2a382851499 0x1bdc46d84ad1232)) (q (w 0x19ea256c18b1192 0xc7c09182c90d92 0x1822a3cd51151e 0xf4084877103fa) (w 0xe545de81b10e76 0x1f040eb880706de 0x41c3ef403d8376 0x78c1b780f30362))) (q (q (w 0xf405581bb100e 0x1b042a3888f0446 0x240c48a82b9107e 0x317c47b8957157a) (w 0x167c6a8801b063e 0x1bdc46d8919151e 0x23241f5885d095a 0x1c743ef403d8316)) (q (w 0x1b0401e811d1326 0xc7c62f8d5112ae 0x232437b88db0036 0x232201ec9190316) (w 0x18601e818b0a9a 0xf2055c3650079 0xb0419841098c96 0x187c084888f1112)))) (q (q (q (w 0x188c0308b0d15ee 0x236c41f80ab11d6 0xf40c588c90dee 0xcf40f98b1e80c3) (w 0x2ae2ea82ed05de 0xf0a084c01511a1 0x21d425a886709f6 0x7f615e818c8317)) (q (w 0xf0c74884ff10d5 0x67425a886f10ce 0x1f342698356833b 0xd96360877286af) (w 0x21bc0bd867912ba 0xf0e433819d10ea 0x16dc4fe86291c25 0x219c31a899f1696))) (q (q (w 0x276c0bd84d30f9a 0x67443a886f0786 0xd9633c83648787 0xfae3e681cd1355) (w 0x27f41d783f30ae1 0x12b61e78bf887e7 0x87402e83a504fd 0xf1c2cd83f707de)) (q (w 0x257c2718bd10bfa 0x16dc1f984ad0ae2 0x16b422784570f56 0x219c43a817b0baa) (w 0x21ac1b283eb15d6 0x16b443383c312ba 0x21d415c817b0baa 0x21a213fc86f033a)))))) (q (q (q (q (q (w 0x115c3d58a01094a 0x16dc227802510d6 0x21bc0ce887504fe 0x21ac2678aea86cb) (w 0x17542d682b9004a 0x21d413f836502f6 0x9fe323819d833a 0x219a1abc35707d5)) (q (w 0xd9626284cf1cd2 0x195443086871459 0x377c3d5819d06ae 0x21ac2d6817b0baa) (w 0x67613f8875004a 0xd5e3e684d307d5 0x2b446a9805705cd 0xd9453e43c382a2))) (q (q (w 0x21d4012886b06ae 0x15a41d2893304fe 0x17540ce877d0ed2 0x2d9a0bdc5ad02f6) (w 0x13ec43340fd81fa 0x5ec436419d899e 0x122213fc8730b7a 0x18a43ad4357877a)) (q (w 0x18cc67543658936 0xfae32a886e877b 0x1f44e043f38796 0xa6225ac5c307e6) (w 0x1b0227dc5890642 0x18a4330849b03ce 0x9412a86790c3a 0x17f45da800c89ff)))) (q (q (q (w 0x21bc27f8c751546 0xfd41db803709f6 0x21ac003807707e6 0xef42e182f5004a) (w 0x79c0d24037896a 0x8c23889d50936 0x170c1e584ff1a2e 0x21cc25a803707d6)) (q (w 0x21ac0ce8254806f 0x1a9c3604077804a 0x187c0918c5514c6 0xdc4308c0b158a) (w 0xde01282550cf2 0xfbc0cec7631841 0xe542de83b10e72 0x21cc0bd82b910da))) (q (q (w 0x211403b802510d6 0x1fbc0e3836f006e 0x9443581e70a62 0x21ca0d2ce9f0a0a) (w 0x1f441dec86d02f6 0x218401b884507d7 0x162c70741a5834a 0x1ce40ce83f887e7)) (q (w 0xe542de83b100ba 0x5ec15c886d177a 0x21bc43985a90446 0xfac430836f0796) (w 0x141401b884500ee 0x1fbc0e381e7034a 0x1de012886b0a62 0x9d20bdc6330779))))) (q (q (q (q (w 0x1dc43c81a50796 0xf3403d8d6280ef 0xcda0d2c4a1033b 0x79e25083650772) (w 0x4743f781c70819 0x944358659020e 0x1f44533886f18be 0xee45f94275806e)) (q (w 0x11c44b383a11386 0x9d424e8d0f0c52 0x204443981e7079a 0x18cc03b82550cf2) (w 0xdc42283bd0b7a 0x88c0e38c16806f 0x51c675817080ef 0x18d42de83b507f2))) (q (q (w 0xcc10d4147877a 0x254130825f0502 0x21aa04ac5c30f4a 0x21a44338025094a) (w 0x107c3d341e7806e 0x31e4485875b051a 0x34d41de421b8d96 0x51c03580750f02)) (q (w 0x25a42528867133e 0x21a4012886b0cb2 0x5ec3334147806e 0x79a0bdc14704fe) (w 0x51c0bd88451a02 0x33ac13f8844828f 0x129443386350cce 0x94435803710d2)))) (q (q (q (w 0x9443581471d5a 0x1e24317402584aa 0x146c662403781a6 0x179c23a40d387a2) (w 0x5ee07889c6828f 0x1d720f3c6210d29 0x940c542558b66 0x62e2038a48804b)) (q (w 0x9d668783ed15ed 0x236458486470211 0x37c1a782da8213 0x145c2908bba84ff) (w 0x1e644cd8a8a866f 0x133c03e8681012a 0xd1c42588cd109e 0x18dc33480250d76))) (q (q (w 0x376c55e85b71176 0x233c2ea865511a2 0x237462888db18be 0x3743eb436591b2) (w 0x133c04a8a390d02 0x36441b788cd0ff2 0x22ec03e88dd06ca 0x1cac46d83471a02)) (q (w 0x16dc54780250642 0x236c2ea865111b2 0x23642b383210e56 0xe5452787b4812b) (w 0x4a06ec1bb03b6 0x1ac21b2cd190d42 0x134446443bd8ce6 0x187c189833087a3)))))))) (q (q (q (q (q (q (q (w 0xfb62968b7087d7 0xd5a206cbe705cd 0x4845f3447589ce 0x13ee33a8024896b) (w 0x4ee321813b1339 0x13fe16483131865 0xb9a2a6c06b18c1 0x15c62a685698226)) (q (w 0x162e46d86f71191 0x16dc22f818b17d1 0xe6428e85d10abe 0x18be293818a8c47) (w 0x3fe07f80ed05cd 0x2a0233ac61d1425 0x2fdc4f546a1824e 0x1a84358c2e71962))) (q (q (w 0xb9a350c469171a 0x1b265b583cb13ca 0xcb40a5806b05cd 0x1ca62938d0e8e3b) (w 0x9fc1a784d713e1 0x1d2607382e68e7f 0xb9a3adc4e70de1 0x1d761428a470af2)) (q (w 0xb445b58471157d 0x15e440c8ad905ce 0x12c1f847818246 0x4a417347a780b2) (w 0x191c46847ab8262 0x129c46547cd8c92 0x129c3ea47df91ba 0x129c44b47ef8fae)))) (q (q (q (w 0xe7c1f748019776 0x143609881290a1a 0x204626784d30fa9 0x233240cc64911a1) (w 0x192446748258c92 0x15fc1dd85ec907f 0x16c42b186330d96 0x21161908ada8d97)) (q (w 0x21fa365c2130d95 0x2c72430c881094a 0xed44854147828e 0x51e2b181470802) (w 0x1b2c2f68427183d 0x279c4308147136e 0x21140ae86330d82 0x51e44185b10ac6))) (q (q (w 0x3d450d828b0afd 0x8da145c1dd09d6 0x9c455b8c2b1be6 0x1aec2d8856303ea) (w 0x7a40c841f582ba 0x10042138d370a7a 0x26dc05785ed07fa 0xa2c0fa826906c2)) (q (w 0x14fc35d800103ba 0x16c42b18633028e 0x2be4228adb02ba 0x2b6c05782d70d0d) (w 0x1b9c4fb8a5e815f 0x211453380ae828f 0x11dc533860c815f 0x2c720f4c0af108a))))) (q (q (q (q (w 0xed446a86011c9e 0x220c2d8896b0ac6 0x21fc0ae80af0d7a 0x16c464b40af83d2) (w 0x1af421a40af815e 0x7d61df800c83d3 0xef2138c01b11d5 0xb44184428b8a2e)) (q (w 0xd86005881505ce 0x19a21dec8391199 0x165c22186090d4a 0x16e430e8d6b10ca) (w 0x16e463b822d0632 0x1e6c5a08b5c877f 0xf2c1908e4b12ea 0x14f61df88830b72))) (q (q (w 0x220c29e84a51101 0x18c4725453d877e 0x29fc43f453d8a7a 0x14f61df85b90a7a) (w 0x22441e5864f1101 0x29fc6c8861d1546 0x2bc2dc83211c96 0xb521dfc53d077e)) (q (w 0x224229eccb115fe 0x16dc4b586cb8c9e 0x211c4458c8d111e 0x1b9e0578885077e) (w 0x4fc1fa83b705a9 0x34bc1e58b6b0242 0x1a1c37388810b6e 0x118c2b046e79116)))) (q (q (q (w 0x1dc439d89fe908b 0xe9447e856d0fe2 0xf2c03d83f50f4a 0x224415c81fb0b5a) (w 0x198435e888312d6 0x211c646888f0c62 0x15b605788850d0e 0x126c24f813f1805)) (q (w 0x15b450983cb0c52 0x18c42db86610d7a 0x211c3438c8d111e 0x2bc442888b077e) (w 0x1a1a2b6c8810dce 0x15b441c86f7191a 0x2bc44286e710fe 0x15b61df88471116))) (q (q (w 0x9233ac6751579 0x20e437b86e7991a 0x2af23b8c0af110a 0x15b43b888618c6e) (w 0x1dc644583bf108e 0x2202432c11d0fe1 0x15b41df87710cea 0x1dc46ed887e8ee3)) (q (w 0x3d4015456d8ada 0x1dc618d8abc8057 0x10ac5eb81bf0f95 0x2b6418480e506d2) (w 0x48c33d87ed089a 0xc6c1df800b04de 0x1136310861f0ada 0x193c42f86bb1091)))))) (q (q (q (q (q (w 0x19a2433cc8d0636 0x19ec62a844d0a9e 0x187c3108867109e 0x32342ea83bf0ee2) (w 0x11362b6831b068e 0x1134012868710c1 0x19ee0df8816889b 0x2abc0a88c930e85)) (q (w 0x19ec3ed81dd0856 0x48c3fe88ab113e 0x9be18d80d304de 0x212435d864f11f1) (w 0xc6c005826f119e 0x160c2b6426f8572 0x7740798c448cf7 0xe3c0df85908e87))) (q (q (w 0x19fc3cc873b16ce 0x1d0c3ed84d70696 0x9bc01286370592 0xc6c15c867b0186) (w 0x15b4057844d10a6 0x144c2ad426f877e 0x1f6a1c7c51f025e 0x20e43eb444d991a)) (q (w 0x390400d45138faa 0x193c48b426f84de 0xc6c42486bb0b23 0x261c602850c8e87) (w 0x2a8c5f4862908be 0xf2c5a785d10712 0x2c2db874311ae 0x15b4057826f0b06)))) (q (q (q (w 0xe261c08ade84df 0x239c2528ddb0185 0x1032286c56d04de 0xf2c487440d8f56) (w 0x143446b856d0b6e 0x2c12286c56d0636 0xc6c2b645838ba6 0x292c11282488ba3)) (q (w 0x1ccc3838b67072a 0x89615c85ad03f6 0x1a8c2db83cb1545 0x1e6c30e8b5d0cd2) (w 0x1c1e2db8abd0796 0x1c1a3a1c6b71745 0x2bc2e887719bb6 0xcfc1b68d748f37))) (q (q (w 0x1f5664688da86db 0x31b408a806f05a9 0x3d40ed8e5102a6 0x233c25288be85ab) (w 0x1cac2c548499bb6 0x1e6c4248ddb191a 0x2126057850d0ba2 0x19ec433c4a51099)) (q (w 0x1e6c1df8849109e 0x19ec43080248cf7 0x218437345d18ba2 0x1b9e42888df0cf7) (w 0x1434373872b11d5 0x174413780af077e 0x9be3148986815f 0x23ac318865912d9))))) (q (q (q (q (w 0x15b418d80ae877f 0x143631b89b4815f 0x137c006456d804a 0x30ac1fb45d189de) (w 0x68e15c81a28dcf 0x2bc395c65711b9 0x11dc19087068f37 0x2e2472d47078f36)) (q (w 0xf2c38388ed169e 0x30144bd47078f36 0x187467485b70a96 0x284c314849b130e) (w 0xf2c05782f50e0e 0x13940ca48498f36 0x2e1c3f3891d067a 0xc473f840914f6))) (q (q (w 0x7ec1b781c70876 0x20244188c0519ba 0x4e409e813f004a 0x23b418f811d12f6) (w 0x18a44c3849b1092 0x1c1c42f86751426 0x16dc05782f511f2 0x1b9a383c79b0796)) (q (w 0x299c4bf82510452 0xf2c383837918be 0x2bc17a879b0b6e 0x8a41d188ca8453) (w 0x2bc5b5872a84a3 0xb3407782f08747 0x1c4033874a8dcf 0x35c16e89ac80e3)))) (q (q (q (w 0x16b427082dd8916 0x245c1d2846b0d82 0x12b41fa8e6b08ca 0x16dc3b98635079e) (w 0x232c01f894111f2 0x1c1e128885f0452 0x39ac2328e4f0d81 0x1c1c17383b707f2)) (q (w 0x8a446587730b6e 0x154423347078746 0xf1c1738d3f083a 0x1cae1fc83f5079e) (w 0x923cdc5510d81 0x31d431582f1033e 0x1a245228e490fce 0x1e6c33c84e109ee))) (q (q (w 0x18d42a8848511da 0x217c01f894111f2 0xedc17383cf07ee 0x1dcc12887070e56) (w 0x8a446585b70746 0x31d431482dc8c57 0x291423385ad087a 0x250447c86350cf2)) (q (w 0xebc1d2885f007e 0xedc17383cf07ee 0xe8c3b982510e56 0x18ac11488cb0b6e) (w 0x1dcc360870711da 0x9e216ec2291196 0x245c2d685d50596 0x113c16e8e410036))))))) (q (q (q (q (q (q (w 0xedc17383cf07ee 0x16dc383872b074a 0xfc4a088f90ee6 0x94442f82291196) (w 0x7e45c442518746 0x2b9c1d041f98aa2 0x16dc5528d3f0c52 0x12c013874a84f3)) (q (w 0x10f4314859b0176 0x9e420e84670c02 0xf8c1f481f911da 0x232c2db87731086) (w 0xe8c12880710452 0xf3c03a874a80e3 0xe8c12885b707de 0xedc027407180e2))) (q (q (w 0x232c1d1825100e2 0x18c1d0404f8452 0x122a031c14b02f6 0x1c631a831f0a06) (w 0xd5a0fcc6350ef5 0x532114c00d13d6 0x39241fb42518ad2 0x4b213cc3f50b36)) (q (w 0x1944057412d8a62 0xb762dc8a768597 0x22ea1abc657015d 0x22f456d83570ee2) (w 0xb2c02782dd0d76 0xb7619085b914fe 0x13a1d1ca9b015d 0x19a435d83e38ca2)))) (q (q (q (w 0x29da1f4c0af0b72 0xc841f443ef8d76 0x25446b43a38746 0x2bc56d8659119e) (w 0xe8c16e84a50642 0x76c3d88b4c812b 0xcc16181530376 0x97c15681f30406)) (q (w 0x45c173807304ba 0x1a8c24d849d06ce 0x187c0278c2f1b3a 0x345c19086690c62) (w 0xb2c2dc8e4b0c3a 0xe04a8003004a 0x22f204ac12105cd 0x17bc36f4203877a))) (q (q (w 0xdc4027425d8d66 0x17f466442c3815e 0x3234720827085bb 0x14943fe87ed1006) (w 0x1fb412e880286cf 0x323444f425d8ffa 0x76413e8be917c6 0x339c138834704ba)) (q (w 0xdbc6a8802506ce 0x1aec145815d05ba 0x33a212ec369015e 0x3234138827d8c62) (w 0x354447388df004a 0x974145c85102ba 0x161a1b3c0030586 0x4b40db800702f6))))) (q (q (q (q (w 0x36401b412d823a 0x2bb20bdc32d036a 0xee45c980911532 0x5ec09f811305ce) (w 0x16c456d82451a4e 0x2bc17a86330ac6 0x4640af8c6a8227 0x274c0968113096e)) (q (w 0xde400086a30d3e 0x212c46f8adb13ce 0x214434c82d7068e 0x239c35b82710ff6) (w 0x4b667e80248227 0x9741b783670226 0xc05783690586 0x19ec13841138016))) (q (q (w 0x239c56d8c5111be 0x1adc145417b90a2 0x239c46f8c8d04e2 0x5ec18f802510a2) (w 0x195c53388cc82f7 0xc05782f502f6 0x9166a8802482f7 0x2ba12eca8f0049)) (q (w 0x5ee0bd828b87c6 0x6ec0f08b130719 0x22fc69e87da8587 0x5c01183c086cf) (w 0x13b4274800d0026 0x195c31188d68047 0x271439982c30d76 0x13c1a388f30f3a)))) (q (q (q (w 0x44c72082710ca2 0x1aec0ae817b015e 0x5ec0578651009e 0x229a161c00310b2) (w 0xb0c0964095812a 0x1744626884c8587 0x5f42ae87410ce2 0x35c28e873d19e2)) (q (w 0x28f432b82db109e 0x2f5c3cc8e0d0376 0x17541a38ad3028e 0x3544012815d10a6) (w 0xd9a1bcc0af0d76 0x147445a855d03ba 0x19fc2628657119e 0x212c39989c51266))) (q (q (w 0x941a383790602 0x13c35d815d1aa2 0x390413882c30596 0xc089800b015e) (w 0x12d41ce404f82f6 0x7940fc8c8f01d6 0x2a3c10d411388d2 0x5762b186330b6e)) (q (w 0x229a0bdc9e7076a 0x127a04ac095022e 0xf2c6488629027e 0x86e05782f51426) (w 0x1982161c11d1731 0x2bc17a8a130c3a 0x11ac55d42cb8b6e 0xde61e3853286cf)))))) (q (q (q (q (q (w 0x2c2a1c6c34b16ad 0xee4576439d95ce 0xef63cc86808747 0xd5c46785b1151d) (w 0x1f5c0dd88168783 0x2eec3fa815f036a 0x57445d83b10772 0x279c0bd86a5006e)) (q (w 0x33a436086a30d3e 0x14fc17a88d70572 0x2bc001884f0cf2 0x233c64185630c66) (w 0x1fe41e08025009e 0x174c0a3403786ae 0x71c20481f30afe 0x235c01b82b906de))) (q (q (w 0x158c2d883c1004a 0xd5c42788cf0c66 0xde0278003015e 0x1022096cc8d0259) (w 0x4b446b414783f6 0xde01b8003109e 0x75c6318a2904a1 0x2d6c55a8680825b)) (q (w 0x57626785d51266 0xde0578657006d 0x57e6468a670ff9 0x2bc17a8a67006d) (w 0x2dd436042518006 0x284c1e582cb0c52 0x14fc00180af05ea 0xd5e01b8679009e)))) (q (q (q (w 0xdc05782f502bd 0x19d20afc0030fda 0x57c1e0c025063e 0x2bc17a83571006) (w 0x22fa0afc0370006 0x2b4c26284cf0226 0x1ccc49982510cfe 0x2c01283470722)) (q (w 0x71c057836f006e 0x44e67e804f02be 0x2bc17a826f1425 0x23cc0a383c084df) (w 0x71c089885904a2 0xc17a815f06de 0xde01b804f015e 0x44e47b8a4104f9))) (q (q (w 0xbd45338699006e 0x162a0afc003015e 0xdc001896b02f6 0xdc0af81130b62) (w 0x24f2089c28b0d32 0x1adc506415f89f2 0x1dcc35b83e282f7 0x2f645254251815e)) (q (w 0x166c05d821d074a 0x32f41e385fd0c52 0x3d41b389fd1692 0x1b042d6819f0fca) (w 0xf401281fb122a 0x18d43b9825110ba 0x13c29f80030cb2 0x9462db8113006e))))) (q (q (q (q (w 0x2d2453d84b31bc5 0x10ec1b781c70062 0x3014403800519ba 0x4e409f821b0936) (w 0x18a4526811d027a 0xf2c137867503f6 0x162c0128a130596 0xbd432c885d007a)) (q (w 0xdc0578003009e 0xe12885b70226 0xc2db896b07c5 0x381c6024003815e) (w 0x11645348e748063 0x2b9c1fa403788be 0x34207403d879e 0x2be611885c809f))) (q (q (w 0x156024805504f1 0x1bbc08183e70dc9 0x4e61a587d68227 0x137c09fc013105d) (w 0x4fa10dc4ef1b52 0x77c422413f802e 0x2b340be813e84a3 0x281a0bec1df04a2)) (q (w 0x6c20efc5fd0a5a 0x4c027426f855a 0x1a44259813e809f 0x19b435b86310a6e) (w 0x139427c813e84f3 0x1384279813e84fb 0xb2e1e58bb48517 0x1aec41b882d0435)))) (q (q (q (w 0xf062e183ee86af 0x221c1f1c64d1121 0x2b4a1f4c0031782 0x2e521f7c8850696) (w 0x29bc012834f15fa 0x170c1f783190a1a 0x1d941d2849487df 0x23e456285d50a96)) (q (w 0x170c00189051122 0x11043c083d88813 0x188403e83f71566 0x2b1463b854b0a9e) (w 0x102432688870632 0x170c1f787930ed6 0xc1e0801b07d2 0xfbe326891687d3))) (q (q (w 0xc1f4840991fe 0x19343f343e98782 0xc1f487dd081f 0x125632883e98782) (w 0x1ccc28c891f1011 0x1104555813f096f 0xd2c1fc83f7075e 0x14342a589628a1b)) (q (w 0x944f688cb00fa 0x14362e185d504ca 0xaf40e488171195 0x11945c487c30836) (w 0x4fc69084b68a33 0xed41d884411196 0x1f428c83f907ee 0x143447c8265004a))))))))) (q (q (q (q (q (q (q (q (w 0xf0424a87e70696 0x12561f4801b0b86 0x11225bc2650049 0xfa61e083e9092a) (w 0x7741e1854b1a85 0x170c03e832112ea 0x263444c43e987d2 0xfa633583e8892b)) (q (w 0x1e92286c6bd14ed 0x7741e18a8b18be 0xf0e190807d0b86 0xd444387811b75) (w 0x354c4dc81050ca2 0xc842e180031516 0x2c5a28cc2d700fa 0x7643dc87ff057a))) (q (q (w 0x1cec28c81bb03c2 0x1f7426b867f0f32 0x230425b83470786 0x340c286801b0c9a) (w 0x2a5a1e1c5c30006 0xb7c30f81f318aa 0x99451e89a7004a 0x193c33f88d70f32)) (q (w 0x7743f0834b09ae 0x231403e85c30006 0xc846d2801b1a06 0xa6401985de85bf) (w 0x170c00187810af2 0xc8403e8d531516 0xcc32788d68067 0x2c1e183e905be)))) (q (q (q (w 0x1642ab8d4285bf 0xfc12f82991586 0x170c00184770dba 0xa664ba807d0642) (w 0x22e46cd8c5f11f1 0x2f221e1cda50036 0x23e4012850d8b42 0xe941e18bc1151e)) (q (w 0x20241fc834b09ae 0x7642ab87c30fce 0x170c0dd81e103ba 0x245c03e8003120a) (w 0xc846d2801b12ea 0x36ea14cc2991196 0x182c5288035806a 0x1f42e1800318ee))) (q (q (w 0x70c1a38a2a8787 0x119413287c3004a 0x15c4048d431172 0x6c2e1874b1b86) (w 0x1f46a98e3d1b4a 0xa6454580d70642 0x994003803484cb 0x2a2c71e80330786)) (q (w 0x2c16f807d0532 0x170c1f483c10006 0xd62758afe8067 0x49e23881270939) (w 0x25d2132c3711455 0xa6634c803318fe 0xb7e428875510bd 0x2a3c6dd800701b1))))) (q (q (q (q (w 0x16f400180bb12ce 0x2ac205dc553076a 0x13bc12840d98fa2 0xf061db8dba84a3) (w 0x2f8a1e1c28719f1 0x15842ae845f0a2a 0x276424543e98732 0x127633784e10c76)) (q (w 0x121a275c64d10bd 0x100414a45199c06 0xc28b818a852b 0x2df428e8c408a2f) (w 0x2e3a299c61f0c36 0x138414a45378b42 0x1a5c2218a06852b 0xf344f244e18a5a))) (q (q (w 0x262c24388a9083a 0x34fa2a5c3af08d2 0x3d44fe4551883a 0x166e4f58d3e8aaf) (w 0x12322d8cb510049 0xb0a246c61b0c4a 0xf143f942c3878a 0x16e6253884e8b6f)) (q (w 0xed40b845d1909a 0x3384410874082e3 0x21522efc4690352 0x192c32388471d16) (w 0x12465d460188d2 0x31ec1d785df090e 0x2ed42348b7d17c6 0x182e4ad80248bbf)))) (q (q (q (w 0xc30ec64d10a9 0x188e325885a8c43 0x188c001865510a9 0xd1c08080248c57) (w 0x19fa080c679015e 0x195c42784691696 0x3542335c0250c86 0x16424b46718d76)) (q (w 0x48c62a8d650942 0x2ae0558024892f 0x211a33ac655108d 0x151e40685470c56) (w 0x2f243cc847d19c5 0x151c01283471a82 0x19342ea85a110be 0xc42a8c5f10a6))) (q (q (w 0x151e42e84cf10b2 0x151c315c31b0ce9 0x21342a3c00310aa 0x14fc07a854a8ceb) (w 0x18d423481a90802 0x4b4706454b8cea 0x211c48f88590fda 0x28c40e68c81072e)) (q (w 0x122427a87cb1522 0x294c34e8a8f18d2 0x25a42b9881f1866 0x18d423b80030cb2) (w 0x4b642e89a1004a 0x28c4640866b108d 0x31a424484f51522 0x30cc529869d151e)))))) (q (q (q (q (q (w 0x19644b48573103e 0x9431a84770006 0x1ccc499885d1342 0x2dc2ca412d825a) (w 0x10741f883d900a6 0x6a4244846d12ce 0x18d41fe8003101a 0xef22cac2ad075e)) (q (w 0xb6c42c8a3d0baa 0x3644298347077b 0x213c2ab87cb09a6 0x1ccc5a988588cd7) (w 0x12242148595072e 0xebc429866b01ae 0x10a6427834701b2 0x6a457f8c3f00c5))) (q (q (w 0x1ea407a84f50452 0x7340e787ed0f96 0x4b421481bb038e 0xff442e880d0c6a) (w 0x92096c54b0802 0x4b443340f381e6 0xef2096c54b109e 0x3643e5885309a6)) (q (w 0x21344d1810101ea 0x36606b885d094a 0x14a442f86630fd9 0x4844948be30a4e) (w 0x268c23488a916b2 0x3644278547109a 0x9206cc85d025a 0x3343a0410194b2)))) (q (q (q (w 0x2f8c1e686730e52 0x2df41db85df0aca 0x4b400184691142 0x36433a86830c6a) (w 0x336001885509d6 0x31ba06cc2cd0049 0x122431686670af6 0x18d4038811312b6)) (q (w 0x4b618d814080e3 0x8a6001865310a9 0x125a166c0cd109e 0x3e423a43bd8636) (w 0x11d60908d2e8853 0x92100c2010049 0xbac012431f863e 0xbbe177802485d7))) (q (q (w 0x92179c2f30049 0x3ec01242ed85da 0xbc6178802481f7 0x412174c2e90049) (w 0x3a4012410585ae 0x3be077802481d3 0x9207bc0f70049 0x18dc01241038206)) (q (w 0x14a631e8024892f 0x922a3c6430049 0xc74012454b8c82 0x81e1038024863b) (w 0x92188c3110049 0xb2401243138626 0x82610480248593 0x92106c20d0049))))) (q (q (q (q (w 0x254c01242118422 0xc8e16b83228af7 0x862109c2d70425 0xd6c012421985ae) (w 0xd661ac802486b7 0x922cac9570049 0x295c01246379476 0x190616b87888c7b)) (q (w 0x92321cb330049 0x294c012466b95d2 0x19ee54880248ceb 0x92341c9110049) (w 0x24ac0124697942a 0x1a9649b80248d3f 0x92359cb070049 0x2bbc01246dd958e))) (q (q (w 0x1b965d380248dbf 0x92377c9510049 0x20740124707901e 0xa1614280248e57) (w 0x9229dc53b0049 0x3494012474b96f2 0x1dc669580248ecb 0x334a0b3c1670049)) (q (w 0x2fc4012477385ae 0x1e2669480248ef7 0x923cdca470049 0x273401247a99452) (w 0x203e16b89b88fe7 0x9240eccef0049 0xb5c68448219602 0x1fa63f48024905b)))) (q (q (q (w 0x92417cd150049 0x2da4012435186a2 0x20de52d80249063 0xd8a421c96f0049) (w 0x26ec012436385ae 0x212616b8e26908b 0x92430c8f10049 0x624012469d8d3a)) (q (w 0x4ae09580248313 0x331a291c5230049 0x207c012486785ae 0x1b616b806c903f) (w 0x92434c2d71be9 0x12f401240c18182 0xcc61988024897b 0x9214dc2d70535))) (q (q (w 0xcec01240c98192 0x5600a80248677 0x92435c2d71435 0x664012486d94ea) (w 0x18603080248333 0x9212ac2d704a9 0xb0401245038a06 0x13fe27f80248583)) (q (w 0x92084c1090049 0x1e2c012475d8eba 0xfae1f580248f17 0x92373c6e70049) (w 0x2b04012413b8276 0x5760ae802490df 0x5c2089c1130049 0x19c4012417185ae))))))) (q (q (q (q (q (q (w 0x96038802485af 0x1c646380031181 0x5340a8806b0f15 0x39c03587568ce3) (w 0x1d5e568814d02a2 0x1e2e27184f5027d 0xc2c56182530475 0xd2c45b425382a2)) (q (w 0x1c441c88d090e7 0x21e65018b6690eb 0x5a241ac4591069 0x2d3c0c541698972) (w 0x157e28e855f106a 0x365c5668dc10ac1 0x18fc28c48898732 0x351c364451988d2))) (q (q (w 0x14c437046c98796 0x105c57186b4912f 0x128465e85fd0b76 0xf2c24d86290c4a) (w 0xe360e6838c9133 0x227e269893513f1 0xbca450c46916f9 0x21a42c248a98626)) (q (w 0x121c244862901f2 0x22e600583fe90d3 0x31ea072c00b01c9 0x22e2478c3cd182a) (w 0x1d6c4788d3f01d6 0xb9a45cc45f075e 0x34fc45c846906ca 0x130a478c0eb06cb)))) (q (q (q (w 0x5c28a8d0f0196 0x122c30d826706ca 0x32e23488b911e2 0x4fa1b2c1171299) (w 0x139c26d846904ce 0x13b44e140cb8196 0x20e437b426789ba 0x136e3018a168987)) (q (w 0xbba304c6090b39 0x2d742ba84a1027a 0x315409183ea827b 0x1bde1a78afc8aeb) (w 0x20aa45cc7ef0fc5 0x20ae0a6815101ce 0xffe07880e707fd 0x2ea478c63112c1))) (q (q (w 0x7343eb80f51516 0x21e2485c8230376 0x235c42780bb01ae 0x18d4411890b19d6) (w 0x109c17c48239176 0x18a433086cf0d0a 0x16f431a8ccf0912 0x22ec07d88bb076a)) (q (w 0x109e3ea88d685f3 0x2344001817911b1 0x2202330c6990c9a 0x1b3e18d86858caa) (w 0x242e001865511a1 0x193446e490f9102 0x243c18d8c4b1223 0x220465384269257))))) (q (q (q (q (w 0xd143eb49358caa 0x234449a884e926f 0x236401988cf0006 0x125c61e8910926b) (w 0xc4688935063e 0x24ac468493591b2 0x24ae46c89350006 0x22ea25bc4b711b1)) (q (w 0x24d646c83211a02 0x1ed403e8d051c89 0x1f5c3cc8ddf147a 0x2d4c4f686810efa) (w 0xc46885d50b42 0x133c1a388d90642 0x233a49ec92b119a 0x12dc190893d152a))) (q (q (w 0x12de46b88d9126a 0xc84628829911b9 0xa6625b88db11b2 0x227a25bc90b11b1) (w 0x1444368489f8382 0x23442f88299109e 0x24ac46688d90006 0x242e0dd88d70da3)) (q (w 0xc4688e0f0d09 0x242c46e86b702b6 0x233a0adc8d911b6 0x242e24b86330faa) (w 0x1f5449acc5f119d 0xa64427815b0cf2 0xbe446c493d91b2 0xb2434242f988ee)))) (q (q (q (w 0x131417c88cf0156 0xc46880fb004a 0xa6442786791216 0x37409c402591b2) (w 0x23340dd836f164e 0xc46885a91256 0xa6442782b911b2 0x2c9a06ec15b0baa)) (q (w 0x3cc184813906d2 0x220416480ab026a 0xae400188d101ba 0xa6442786791216) (w 0x24f401288bb099e 0x23340ad81bb11b2 0x1b3c46c89351256 0x235c46c800311a2))) (q (q (w 0x235c1c68934804b 0x213c0e887d711b2 0x233401287f90532 0x208c46740dd9256) (w 0x37418f879d1a42 0x4e40c68733138a 0x1f5c49588cd11b2 0x75c3da82b703a2)) (q (w 0x943fc8299109e 0x237419c88ce81bb 0x220415b86511d06 0x233446c831b063e) (w 0x1ed40e887d71256 0x1fe414c884f03ae 0x9606e88db004a 0x236c0128c511221)))))) (q (q (q (q (q (w 0x236400188d101ba 0x3762d488d6804b 0x46c3ab89371411 0x332c46b86d10ff2) (w 0xa64012884f0fa2 0x213c4fd88d90636 0x46c415415b8532 0x71c3eb87b50ff2)) (q (w 0x23340ad81cd039e 0x236418d80251256 0x56c62888dc82b7 0x236448788d90636) (w 0x213c21388ce82b7 0x22020adc29902b6 0x56c46c84b70fa2 0x236400188d101ba))) (q (q (w 0x220206ec299109e 0x41c35587f500ee 0xc4688671050a 0x236406e831f004a) (w 0x235c15c892b119a 0x17b2012c299109e 0x36417640778d16 0x56e079815281bb)) (q (w 0x42601286590211 0x53a0c6c0f5199d 0xc8c0a941d78646 0x75e0eb8b0f0356) (w 0x83c2c282910071 0x1ad402681d68073 0x83e326891a83af 0xa663e682919202)))) (q (q (q (w 0x18fc314803903ae 0xf242208405073e 0xfe42de85b30886 0x259c73883b507e2) (w 0x2c31284690aa6 0x218403b82f0856f 0x348c01c82b70422 0xff41e48405073e)) (q (w 0xfc4314862d0c7e 0xed42a9800b12ce 0x16f40648b0880ef 0x11a403b83d90f4e) (w 0xed41f883f90b66 0x3262a9800b12ce 0x1ccc3c78a5511b5 0xc8c18783690722))) (q (q (w 0x52c0a781bb0f62 0x120427a84f309ce 0x1e9c2de862d098a 0x16cc23483d900ae) (w 0x259c1da83f107f2 0x1dc02780c90016 0x846738855308d6 0x15c187837b0531)) (q (w 0xa6c2f38b0907b2 0xf643d380c90422 0x16f42d98077009e 0x18fc73883f907e2) (w 0x11ac314862d076a 0x154c005896708d2 0x3260e6887880ef 0x322108c41d0a01))))) (q (q (q (q (w 0x1f8c48980c9869e 0x16f442d891911d2 0x84469180d702e2 0x154c2358077006e) (w 0x107c2f642998016 0x18fc497897d040a 0xa6e03b8629076a 0x1efc1a38acb10b5)) (q (w 0x13c48c88e908b6 0x39a44fe80bb098a 0xdc1da829901ea 0x154c235800b00ee) (w 0x3214cc29b08d2 0x9543e6429b8872 0x11a420e804f0872 0xa642a9846b00ee))) (q (q (w 0xabe1578d6e84ab 0x1f3215bc34f0db1 0x11a412a81710b66 0x10e402741718532) (w 0x17044be83f5083e 0x11ac31483b50c7e 0x1dc2a9800b12ce 0x1dcc46a829a84ab)) (q (w 0x33a14cc62907ea 0x13c145841f10d2 0x33e23586250c7e 0xa6e31f88690d29) (w 0x223410e811f00b5 0x1cd438486550486 0x244c15d8923124e 0x185a176c6250742)))) (q (q (q (w 0xbc62f88509147e 0xe417881d71235 0x1f8c0e582bb05da 0x23a448989010f7e) (w 0x11a43e6802510b6 0x18a431f858503e6 0xa6c27b8481098a 0xaec17840398c4a)) (q (w 0x24043df87e30396 0x9442d88e91226 0x19341c2891a83af 0xaec30c87830e76) (w 0x23a448989010f7e 0xe42e987cd10b6 0x10f421f845b0876 0x16f42d983e1019e))) (q (q (w 0xed40b882990b3e 0x113c4b384690c4a 0x11ac0058077006e 0x6c201cc2550aa6) (w 0x22344028223021a 0x1ad4026836906fa 0x1f8c0eb81cb1236 0x94262833b09ee)) (q (w 0x1efc15d890111d2 0x246a067c85b1226 0x1b140e786ad05e2 0x94262844f019e) (w 0x1efc15d890111d2 0x16cc3e6885b1226 0x10e421d83f50b3e 0x2ec027843d08b6)))))))) (q (q (q (q (q (q (w 0xe43b280fb083a 0x259c03b803704aa 0x1894314846b08d2 0xde2a983b50016) (w 0x139c5348b77027d 0x1ac1c583b50836 0xdc3c2855305ce 0x116c5bb40398c7e)) (q (w 0x2ee2d98d1080ef 0xfc414584b30421 0x4841e685b70942 0x2ec3e680cf80d6) (w 0x154c173803900d6 0x6341c5863f0f0a 0x83a0b8c3b5006e 0x33ac36289010316))) (q (q (w 0x218c73882110966 0x33c03580bb0b82 0x1e142a982e70072 0xdc0c6838b0c7e) (w 0x227a0d8c171076a 0x1f8c48c8805151a 0x62e380818b11d2 0xadc0e0850b1305)) (q (w 0x23a43f18919100a 0x50c0d9818b000a 0x62a0d9c02501ae 0x6cc62f8c630d8a) (w 0x119c09f84b30972 0x10e402b80530516 0x2ec2628ccf0cd6 0xb9c01c80cf00d6)))) (q (q (q (w 0x63431f87850aa6 0x10742278171076a 0x24620c5c0370716 0x244c474828b0192) (w 0x5aa064c85b0fc6 0x5ae530823904e6 0x1dfc15783450105 0x15143b387610df6)) (q (w 0x20e0e589090a16 0x20146ca816b00b5 0x75c48d866d0106 0x2c8421e843f0f7e) (w 0x101c217845b0876 0x24043f1885b0192 0x167c2de88e91226 0x4dc227818b07ea))) (q (q (w 0x131466780d70cd6 0x5c4012806b0176 0x154c1738039019e 0x6341c5863f0f0a) (w 0x16e0d883b5006e 0xfc42de83c90191 0x5c40d8805b07f2 0x154c173806b0072)) (q (w 0x1e140c683b50cd6 0xe2c66780d70c7e 0x1ccc48f4037806e 0x20e274882480b7) (w 0x2ee236846b009d 0x1da064c0570441 0xd1c43c406780ce 0x33e3ba861880ef))))) (q (q (q (q (w 0x214416684a910b5 0x2c540c4416b909e 0x19dc06586a882e3 0x11cc64a840a8313) (w 0x62e27185270ce6 0x6260c48601109d 0xf344e185270939 0x263431d880d0bbe)) (q (w 0xc42a84eb08d2 0x21420c6c18910b6 0x216c0c680cd0196 0x20d42ac40cd8312) (w 0x334329884e831b 0x62442d800310aa 0x6263288846819b 0x6c606684ab1099))) (q (q (w 0x14b429385e317c5 0xb340bd8335127e 0x20340d8885b0c66 0x6ce326885f019a) (w 0x2f8a0e0c51d1cbd 0x16240e0862f052e 0x72e323885a8383 0x193442f81c10d76)) (q (w 0x1c020e0c1b310a2 0x129c42d81d78d76 0x6cc42881c1109e 0x334426864d10be) (w 0xc2dc885a8367 0x1d020e0c0cd109a 0x275c5b58b4f0062 0x213425588510443)))) (q (q (q (w 0x16cc001885b019a 0x16cc11042398796 0x8e40e042218796 0x21520d9c1b310aa) (w 0x12ac42d41c18c8e 0x33442687d10473 0x16f412e41898312 0x216c19c82cc84ab)) (q (w 0x6260c4885f0362 0x18cc2de862105bd 0x21340c484a710b6 0x137c5f141b1819a) (w 0x62442881b309de 0x29740008700852f 0x72c0c4885118be 0x6c4427822110aa))) (q (q (w 0x351a0e5c18910a2 0x253408b87410772 0x137c14b89c308b2 0x213c4eb81cb09de) (w 0x6cc0c488510362 0x197c3114189901a 0x48c3a0884715a2 0xf4c1cc8041022e)) (q (w 0x270c22c894d0a36 0x203427784df17c6 0x1060ee8189019a 0x216c32e864d05bd) (w 0x215455383e10c96 0x2f8c28a8b4f0ab6 0x1d044238ad10bc2 0x14fc08e81170246)))))) (q (q (q (q (q (w 0x77402083e91986 0x187442f41b198e6 0x1d045b5873d0367 0x6c60ee81b1065a) (w 0x197c0e5c64510b5 0x15e44ca8bfb10be 0x1c1e6812100d6 0x77402083e90362)) (q (w 0x2132020c189019a 0x21440d8c0cd0472 0x18ac62842218082 0x8e60018855059a) (w 0x8e40d9c0030365 0x10602088510442 0x213c253822910b5 0x106066884d0082))) (q (q (w 0x193442f8cd105ad 0x8863408799147a 0xc42a816b015e 0x21642ea85d110b6) (w 0x124441c84c309ae 0x334426818910a6 0x8820b5c0410f96 0x214c42e80af0baa)) (q (w 0x1f2c066884d0312 0x2be00188550082 0x33443f689c500b5 0x7a42958c37068a) (w 0x33442686790d7a 0x5ac42780410f96 0x217426b80ae80b7 0x1f2c066884d00b6)))) (q (q (q (w 0x1474275405b8082 0x213c02d8847077a 0x2164001885502d6 0x304427e817a80b7) (w 0xc35b862f0c62 0x14c41b18244815f 0x1adc057852d04f2 0x5ac4278003101a)) (q (w 0x10442880cd059a 0x13aa066c05b0366 0x215442782cd0e86 0x16c428816b0006) (w 0x92c42f41b3819a 0x383c09186b70e56 0x18c406681b30fda 0x62402d8851059a))) (q (q (w 0x5ac42780410f96 0x361a02dc1b10083 0x226404a8be300ea 0x14744068b4f0796) (w 0x632066c16b109e 0x5ae28e86b90e42 0x7020c4c0410395 0x216c0c4885f019a)) (q (w 0x10602d88510082 0x39da011c4dd0045 0xc5cf405b88c6 0x14543e940cd8fa6) (w 0x122440a83ea8313 0x13fc07d860b07ce 0x352c41686908363 0xdec6f641b38cda))))) (q (q (q (q (w 0x2dbc34841c1946a 0x20bc02041cb8d1e 0x8a65f2887e8443 0x8e640883d10fc9) (w 0x16240018df700e1 0x232c41c88dc84f3 0xa661e586ea852f 0x1a3214dc6590049)) (q (w 0x239a15bc66d0d72 0x98c02042cd8baa 0x108c20f83f084c7 0x826104804085bf) (w 0xbb607480d905dd 0xbc6312866f19b1 0xbe62bc879b1161 0x1efa06ec0e901b9))) (q (q (w 0x48c40e43358f52 0xcee4d9849e8673 0xd8e08b81211161 0x23d21beca950081) (w 0xa142b84385806e 0xe3606188c68717 0x852034c0690081 0x212c02042158592)) (q (w 0x134c34040338066 0x97c0204399869e 0xe7e5b582e684bf 0xef609183130d49) (w 0x11a4685849d1385 0xc46843c9879a 0xf4617a86551612 0x95a19ac3351161)))) (q (q (w 0x47c00c881504d6 0x129c3d94257822a 0x621e9c7b50f7e 0x1f121ecc779039a) (w 0x5321f3c1cd038e 0x6fc3f543e981e6 0x101607b80e90032 0x102e3fb84a70ff1)) (q (w 0x1fac0e4806f0f45 0x1bc3d0441b8f8a 0x106c0df81c30032 0x5346368153022a) (w 0x198376 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9482761497894420971616),(1,2040039),(2,9482761497894420988060),(5,163),(6,119860593524869),(8,1013431975707672733),(9,119860593524871),(10,127008962437172),(11,119860593524883),(12,6789226064728812584993),(13,138555177050236),(14,1459212463857246217),(17,1139534415615606897),(18,14362280022),(21,9003024534996757266589),(24,1044958823239434373),(25,75263933868855918030454837),(26,1099002018432000147),(27,1876181),(28,15369773269),(30,1044962122311172231),(31,139649050722388),(32,1376296),(33,77076953830054865602134148),(34,17046569015),(38,77078245444448234050519202),(39,981900731069595794),(42,8560329701575210754183),(45,1013431976714674321),(48,16912449588),(49,522459663977790119690865098897),(51,113812608000135),(52,9195020328),(54,623988277066311086771828523061),(56,116556286443604),(59,4612194954325090631700),(65,9335047914476721348704),(66,262466260059102798556430442500),(68,932352885542494341),(74,1040453574143000708),(75,66800826099900788803485832),(77,968378385771675814),(78,7563885733583007129735),(83,122608365469839),(85,40545186275558394884040222593247838260),(87,5172640921854951772798665044017308),(89,9298280544162104180776),(93,117112150016204),(96,9408979012556504358964),(97,136903426236500),(98,9335151503865624060082),(100,896320791733747847),(101,15101255893),(102,981897982155620454),(103,4103505915361082502196378114310708401317216300),(104,1491011),(105,1040455223410811063),(106,968374535534575763),(108,12013690932),(110,1098981675520647220),(113,125359158239381),(114,968354193227153462),(116,10000425012),(119,117107988783156),(121,10537312308),(123,10000310324),(125,14295408692),(126,1607847193405104160),(127,117108525670534),(128,1121500773102043188),(129,117107988668468),(130,7822122130718134927413),(132,125908443381812),(133,4612100396326377136157),(135,63475357754257671850197139),(137,9003002016998620176436),(147,122060220391571),(149,140754199961652),(150,1121496924475785351),(155,67),(156,963856090553565245),(157,7859141720754028060724),(158,67103315980366511281963060),(159,14631420108),(160,828762948696703111),(163,4612140916078169890848),(172,562996686692458525),(173,828750302903599156),(174,69289741610123846512237058394652581940),(175,5131989433544352968066905574359180),(176,5152252031876799858599500044206227),(177,1040448624193167485),(178,1139537164662710374),(179,73752887540550189251199028),(180,995397782834741403),(181,1148557008301686999),(184,9408979025199075967028),(185,107599010140683813456879657),(188,17047404665),(189,77078356174464369454448802),(190,9445746396616157536401),(191,6247586343998958740120056403238932),(193,7932955736241568268423),(196,74961702855361106359713912),(197,77077101642727923417063556),(198,1153045214564942042),(199,1153045214095073465),(204,828762947891413044),(205,11806425146920106450973),(206,7932996257091933094033),(207,4169419077550594138141),(209,13577366650333441073193),(210,8191322731717904744593),(211,117661972242516),(212,1098995421161300116),(215,1148557008301646014),(216,990909028292116532),(217,5192928284428424310152833770160181),(224,77380661434338376513061026),(229,77380587633871626777886892),(233,106389641527148872808505361),(234,1607818055877165076),(235,140204444524769),(239,9445881522747994726607),(242,1121517267924459668),(243,9335178530961013309619),(244,1139547610023682263),(245,14647097636781151133702),(246,549710363109187388973622886534),(247,4685981958111477760031),(248,1148557009174143191),(250,1031444175261311109),(252,1121517267924459716),(254,1441220607818833937),(255,169331569106989),(256,95119098552372),(257,1139533865390080096),(259,92919806599220),(260,125905154768936),(262,125905692565556),(263,139654620708967),(264,9298167940976811319452),(265,774711505958502453),(266,1040432681274368052),(267,1026915284316102788),(268,1026913085091250229),(269,123709890871453),(271,2150098843603716459575852614696964),(272,1031427681042202664),(274,8437762201608271202776146350776352),(276,9298113876332685008950),(283,819750800968704134),(284,1135023664799686749),(285,1035923583082487942),(286,1035927981732978822),(288,1139534415213011092),(290,17181909044),(293,572010482547023901),(294,97318457409577),(295,959367336615452819),(296,1153045213423575185),(297,576949578330841125005674414230),(298,16711983156),(299,68008829591320030394089500),(302,16712007732),(303,8560118003803140194344),(305,8560118009300698333224),(306,4685743240939995136020),(307,9335065932723656384674),(309,123709353918621),(311,6530426655509198405654),(312,138555176222816),(314,631417430304219994807736705174),(316,8523350610944776216669),(317,102266259734690),(318,139103053660317),(319,1387177410411536413),(321,105016045478050),(322,101165808263220),(325,139103053717710),(328,139654621610104),(330,9445872510600736366805),(331,1144053407936053374),(332,1148544913673740498),(333,16711860310),(335,139654017433777),(339,1139532216055480416),(341,16040902799),(343,111225344837137533896089641),(344,175925014814737),(347,9408979022453854183644),(352,7342632904284024512564),(353,14430101663),(354,11879645328),(355,309519165776233357734404456468),(356,12282388532),(357,140203236483287),(358,1008875043323420768),(361,1144019320726470803),(362,75263491412749013681840241),(363,140204444491828),(366,9445881510652964102334),(367,130305886830728),(369,139650191573095),(370,1117015867253227606),(371,9798992004),(372,846777896022474804),(373,9002857885867223318580),(374,1098979475155214388),(375,9002839868169239298100),(376,76776124728556915828965526),(377,855785096552300596),(379,139654889177191),(380,74961333744809005164724276),(383,8523364137141049639047),(384,11806479219254102499369),(392,101717107875892),(393,12416639028),(394,1441255792191021088),(398,12416524340),(399,16711622708),(401,1116994424628641845),(402,1153058408905506961),(404,1878035133500973082),(406,87971467542661),(408,9002839870917078843444),(410,614073875976866592099987259408),(411,9408852910117939150934),(412,118209782341684),(413,7933045796687364374660),(416,1441220604194979871),(420,563012082002665504),(422,136351656640599),(424,6789185535631103860788),(425,5172586445541862751690318784282774),(426,1139514621251829917),(427,1148554809277939869),(428,139100905906228),(429,139100905775156),(431,9335020892327188381855),(432,7268872950138115506308),(433,1117010915222388856),(434,123709488226451),(435,1098998719897116820),(438,4685927890723740713001),(442,1000293939306801620494789812256),(444,1148544912465322129),(445,1148522920622260386),(446,136904567095336),(447,1121496924476006559),(450,136353737015396),(452,9408879910273146044591),(453,828750303037939764),(454,116560514449492),(455,557139516531424126707732455557),(460,14020088505352818434077),(461,139654621216888),(462,1044962122311270535),(463,127008022511748),(464,950348591616016516),(465,8449572670442267271301),(468,1441214007326769193),(469,1044962122311065735),(470,3689691126247949647876),(478,9408807852128613974068),(479,9187487424301442580576),(480,70126184003809825900249221),(481,8560320682279919001733),(484,9335052418626105172130),(488,14362001463),(489,1117010369560313872),(490,9408879933364500881543),(492,8264843986837091418145),(493,1008893187614048289),(494,120410952949910),(495,279252316035719188),(497,139650191384630),(499,86871888371745),(500,828750302903713844),(501,950360136756658228),(502,9408956492909435781240),(503,17046569063),(505,631424684670830462719195758742),(509,126452360929359),(511,923326994590113926),(513,10921224654903010828329),(514,5829873770756697391137),(516,17047535728),(517,963886879094022174),(518,8523364151434700537988),(519,139648446554140),(521,61147003104702867452716371966354128924),(523,8781690632659889864870),(524,1153060607123661005),(532,123709353992325),(533,1013411081765437587),(536,9408979024647776305248),(537,13577312604388730724400),(538,1153060607929049303),(539,77380587570808036982833302),(547,131406069620886),(548,76473708774693921722433724),(550,68914527665196939723743260),(558,9371959419221404950654),(570,127008023158919),(577,1139547059529613432),(580,120960574849172),(582,138003005079700),(583,9445872513348978516116),(585,633901772900421572850433499272),(586,633901773896676366566597238994),(587,16712114228),(593,8191322751510859112615),(598,1044962121102794887),(600,1860038329325281306),(602,127008023134343),(605,138550679928953),(606,1148554809278128180),(608,76775054655261157344133270),(609,8322211925),(612,1711436583985127484),(613,14093884491595690663998),(618,9408884439714182652111),(620,2515281263158786803703400460992540),(621,1144041314314805454),(624,9445881522746920943823),(637,9408969982263881269300),(639,117110270623796),(641,950360687451996212),(646,37783101291044113199169589),(647,106389051208812818512216095),(649,1139528367697264668),(651,1153061709051338971),(652,8449599697538193727694),(657,623989487504961895269804441652),(660,16980549684),(665,9445881518349881188567),(666,1008928926440464542),(667,13134644792563942072388),(669,8597151129379880058932),(670,9003002016996808245361),(675,16443416628),(677,16443547700),(678,101165808476295),(680,117112015790213),(683,14295867549),(687,1153061707440644256),(690,15436906723),(692,87421308944516),(694,136904768413748),(695,107598382910851808959569961),(697,117111747141780),(698,999917327058370612),(699,1139547610023633044),(700,118209849327751),(701,138003004563508),(702,140754200207543),(704,1062977070777794724),(705,586817734834412952495115804692),(707,131401304367238),(709,138552828133500),(712,17046569047),(714,134698496884788),(717,117111814070405),(721,126459139006569),(722,3800484180133484503060),(728,9002857885867223064628),(739,37480722248663321169739820),(740,279808000370424893023302664236),(741,117110337618053),(742,1441205211233591313),(743,1441185968370737169),(750,309519165997544756919495245870),(754,77380587539282836839481501),(757,4612172464368527114300),(758,138554371571884),(765,1116979029250982008),(769,1144045712361316558),(770,139653413257342),(771,631424986385772040807891001506),(772,76775312959217785179201702),(773,120960574963764),(774,1139528367697477686),(775,111225344855152483302187025),(776,14130714927699797540944),(791,1153061707776221399),(795,9002857885867558862900),(798,1121499673590530100),(800,100067571884085),(801,140200014766132),(813,9445746393866707402911),(816,14362337366),(817,572025878662783007),(824,7896035213850121519156),(826,9002839868169843277876),(829,623995531322313147284305641524),(833,1139514621251829812),(835,136901613240372),(841,1153060608667254972),(843,76775792385399869672685620),(845,9445881507354093740192),(846,73751264200020963558400052),(847,633902378470018916152197267508),(848,999917329071726749),(853,100615448461398),(856,64987622063105061868945542),(857,828762948495392820),(867,4612194980714175078429),(868,127008023118020),(869,139650191253558),(870,1787965337157812228),(873,3318039),(874,125908847091925),(875,860288146155643045),(877,1121512867863978068),(878,9002839868168970739764),(879,1022418281489924148),(880,122060220711071),(882,134698496589876),(883,9002970478055991173172),(884,3481873),(886,544759511011577729990475792517),(887,117112082309172),(888,120960574922900),(889,3514653),(890,3416349),(891,1711436583582212125),(892,139104663568468),(893,3547421),(894,3383583),(896,17181909221),(897,139102516387987),(898,3252519),(899,64382089098034530724585524),(900,3449129),(901,3481897),(902,1148541614467629239),(903,3547433),(904,14352044320389790793794),(905,1783483730447679532),(906,139652204650580),(907,1842030525603495980),(908,11363649242107258052628),(909,14942340130748496445506),(910,720662262109601938),(911,860220517733629972),(912,140204712927451),(915,2150128559605231334346751075393563),(916,140202431144086),(918,3252549),(919,1148557008301383839),(925,3547457),(926,140202833797267),(927,68725181423645),(930,14610298737421724516418),(931,1441220602986995729),(932,86321663099012),(933,990910129816969268),(934,9150611950002508308521),(935,1013428127954034847),(936,3449173),(937,1121496923267915924),(938,1148554810553598177),(940,8264708851355110244382),(941,123709353992340),(942,118209849327668),(945,3514721),(948,3416421),(949,3449189),(950,3481957),(951,1148544913673740471),(952,118207835955252),(955,123709488152735),(956,1008886589873487968),(957,118211795263540),(959,3481969),(960,118209849516192),(963,9445746393866908729503),(964,120960709206068),(965,121510330744989),(968,1387164214124421140),(973,968375085693034548),(974,1387164214594281513),(975,572010483016966175),(978,8560316187477793742984),(980,828750302098268212),(981,118209782145156),(983,1441185969176043549),(984,138548934582325),(989,208915598581789),(995,9408979013657022865618),(996,1044962121103302792),(998,15436791929),(1000,16711983287),(1001,1117012568181407864),(1002,76170222351147474696445993),(1007,1144031967324389497),(1012,604182445769347933582436073524),(1013,711649014467035166),(1015,963886878959804444),(1017,7859209280796557885492),(1024,8043744303019680432249),(1029,68725986803741),(1031,954848892909838389),(1033,572017632325533727),(1035,382835108606115869),(1036,126458199482470),(1037,1116993323036344440),(1038,100617059221556),(1039,959370087072415796),(1040,125906363392052),(1042,123159664599136),(1044,71637267518359673010102420),(1048,1139527816062410804),(1049,968375087236645000),(1050,15101280465),(1051,9150598471092081197108),(1052,16979255381),(1054,136354877866071),(1055,125358687854692),(1056,16644882519),(1057,77078171616918099740000308),(1058,77380587498725151291490356),(1060,860291444220592181),(1067,262474118076966323544475885574),(1074,968373985576665118),(1075,9150404803663116795957),(1077,76171071383292465822990389),(1078,123709756710964),(1079,123709353992244),(1080,14295408774),(1081,37783101313557160110850077),(1082,9335088446873300566118),(1083,1013427024684040328),(1084,4169234405775810756628),(1085,1441205211233746975),(1086,1148541615004549255),(1092,77380403053824951515848824),(1097,959381083127947397),(1098,9445881522747256512685),(1099,140202162569375),(1100,1148544913472413903),(1102,9445872501804441968788),(1104,140202162692303),(1106,77075810226508334890238102),(1107,8523395679379461947524),(1108,104465886789684),(1109,123709756727446),(1110,77380661434346623051677854),(1112,1116972980930379896),(1114,9187478468785342161058),(1115,37783101313557161385992224),(1116,1117010369560412188),(1121,1387137825308483604),(1130,1139538264443338957),(1138,1783483730783207455),(1144,1148557009912299708),(1150,118208171507857),(1155,5192928284428129117191315299475606),(1167,1441184869798633501),(1168,123159665344633),(1169,626473226892776360600414953525),(1170,554664542999747723825853546654),(1172,118211594543254),(1174,8191336271656999207062),(1176,34156139364759487774007332),(1177,3416445),(1180,5172588922931881048809895034667170),(1181,1153061708313116883),(1183,1148557009912430812),(1185,140202162667679),(1186,3383679),(1187,101166009729078),(1188,87970997764241),(1190,123709488226454),(1191,1153061706769506511),(1194,1441184868859109393),(1196,1013411081899655304),(1201,140754200363221),(1202,1148557009912398008),(1203,116009349562505),(1205,140204713124072),(1208,7932847631706153353351),(1209,9408668240539762811030),(1211,9408668240540568117398),(1212,3416405),(1215,127008962699430),(1216,3726512548007251353632),(1218,11400574282943886073892),(1219,127008023134358),(1220,140754468937912),(1221,623995532539951397781544075412),(1223,9445881522748867313852),(1224,14899929223),(1225,140202162249863),(1226,1148541614467235975),(1227,4685968442362444513312),(1228,138550679928935),(1231,81919253839900),(1234,138553901629564),(1236,1116974629257904180),(1238,1143996227424780340),(1239,81921133150260),(1240,262470492037476332793191841836),(1241,968383332164452484),(1246,716158662482231432),(1248,127557107761288),(1249,981902929958592674),(1250,3416373),(1252,14430126215),(1253,117111746961555),(1255,1144029764140458105),(1256,76473782561664169179316385),(1259,125909182636167),(1262,1144051206965936168),(1263,950360688727212182),(1264,9335052421375286984858),(1265,1148557008301629628),(1268,515045321926098099812703469702),(1271,1148538315932745878),(1273,4612100382582011887636),(1274,34155880916661280966967316),(1275,3121473),(1278,117111746961556),(1279,1441221706256875551),(1280,1044962121573073041),(1281,176475643224084),(1285,4169419057209629024294),(1286,77380661434358720095813794),(1287,1044961021591658632),(1288,1013427027972497541),(1291,130857387729111),(1292,1139531116677685405),(1294,13134545706772720951337),(1295,4685743240939995267092),(1296,8707854109071897763973),(1297,140200551833772),(1298,169333179719700),(1299,1026920778988101686),(1301,279256165802835988),(1303,968375087236694163),(1304,138551150108828),(1305,176480005750844),(1307,175933739204640),(1310,3547445),(1313,1157565308677881968),(1314,1157562001888608368),(1317,10920981453922841731110),(1320,8560113498003617153156),(1330,9224471039422963835027),(1333,235299515310100),(1334,7674566190327676371077),(1335,136904768659640),(1336,139102516822173),(1340,101165137297441),(1342,1711436585461653596),(1344,122060220833942),(1345,1139536064413335652),(1346,69219231389185426411004063),(1347,113260906021007),(1348,1878056573507805204),(1353,8302025743298779676831),(1358,140754200207544),(1359,139650795937950),(1360,1044962122512515238),(1364,17047142521),(1366,9150553435095270719608),(1367,1013422626704695429),(1372,1144031413340717084),(1377,101166278246535),(1380,8486204891529061244949),(1383,8302034749398522790045),(1384,101165808459909),(1385,1711436585461653564),(1386,1148557009039925461),(1387,14362787961),(1388,101165808402565),(1392,1008924524165496928),(1394,139104663568484),(1401,633901773896676366566932840608),(1403,1148541614467629206),(1404,9408979012007419895968),(1405,1144019321397559454),(1410,279807698323486957053413761044),(1412,16644751542),(1414,1148541614467727510),(1416,1535761561820725280),(1417,9664077865),(1418,136901614297140),(1420,118208238616711),(1421,9408961008051854213216),(1422,981897982156128310),(1427,309519165702405850142901403680),(1428,1008928926104912016),(1429,17047683159),(1430,1135007172124975158),(1431,1153061709118423103),(1432,86871083065377),(1434,77380587570812985120686244),(1435,87421241950353),(1439,76473782561670216627486877),(1441,122060220457095),(1446,270245117921886240),(1447,127008694296791),(1449,1878069771674361916),(1450,1445724207446794300),(1452,122060220809351),(1454,134705074331846),(1457,123314603042287727034376258),(1458,138003139313814),(1459,1441214007192395808),(1461,15503909011),(1462,1117018059497611305),(1465,3300910480223486312211331095030585101226680356),(1469,77380661434362020106969276),(1470,140202162667727),(1472,9150589481488032718968),(1473,136354877923448),(1474,1117010918443573368),(1477,968383331761438748),(1483,118211594150023),(1485,9150553421901131186296),(1486,13577312605488242360361),(1488,208915598639163),(1490,9298163434072474353694),(1493,8228216230858358964254),(1494,108312969494662),(1496,77078319285482020820205758),(1497,7932955736241568268447),(1498,140202431144134),(1499,1148544913002610895),(1501,981902380337037398),(1503,118211594346631),(1505,9335169515514481582200),(1506,9150553435095270621214),(1507,74961333834901890245099640),(1509,127008492937429),(1510,1044962121573073032),(1513,77380661366798129219485894),(1514,86441664369572614550798343),(1517,8228216247351033626654),(1519,9408807852679108116639),(1520,9371954918371362455710),(1525,136905574121655),(1526,628941248031114869486241693846),(1527,2292179711696774801765023678332960),(1529,73753035317191154129731720),(1530,127008492937366),(1533,8560316187477793636484),(1535,8560298169780749336712),(1536,1044957722989609096),(1538,127557309087877),(1540,31131869213120133549252630),(1541,136905573720233),(1548,112713230590085),(1549,122060220588167),(1550,981889732597473426),(1556,968391030222250120),(1560,1441205210763886623),(1565,139104932864184),(1566,1148554810553540792),(1568,9445881521098660233422),(1571,108314244595845),(1572,123709488251039),(1575,1013411081765437588),(1576,140204713124024),(1577,9445872506202152755387),(1578,122060220809399),(1580,968382783885336742),(1581,111225344855152483302244369),(1583,16711983288),(1585,101165741252743),(1586,14093884491596093440031),(1587,968375085692944519),(1589,1008926177124515936),(1590,101165808386183),(1597,118211795796118),(1598,122060220588179),(1602,1121522763334205540),(1603,13134590746619634556964),(1605,1098999269653364869),(1606,563012082606710825),(1607,1121517267790217349),(1609,968375087236456583),(1614,3394583752918306299933),(1619,139104932864183),(1620,77078245408419437031456927),(1622,5940360551824118497308),(1623,139102516387973),(1624,120960574529669),(1625,123709958094993),(1626,1013431976714281105),(1628,562996686826504221),(1630,1148545463832297679),(1631,140202162692255),(1633,1013430876867518624),(1634,122060220711095),(1638,1031438677165801605),(1650,17047535737),(1657,122060220252295),(1658,122060220833975),(1660,8707908163811694452869),(1663,126458870366263),(1666,169334790389813),(1669,139102651064525),(1670,139102651064477),(1677,123709487833223),(1679,1031438677636071560),(1680,1878069769794920477),(1683,1008892638194090080),(1687,127008023158934),(1689,123709488226439),(1692,999917328065110165),(1693,13577880060690558484521),(1694,169330495365149),(1695,14765695109),(1696,1711436585126035509),(1698,968375087236792486),(1700,1909594968730337333),(1702,101167351988359),(1705,101165808377992),(1706,9335169515514951745656),(1709,959367886438203525),(1715,1013411083510341768),(1718,9371648620262064889941),(1721,1044958822367002760),(1724,1013411083510341780),(1725,1071984270166843558),(1726,127557309087889),(1727,1139547610023633080),(1728,623991905946860888497117528197),(1731,1013422629388877957),(1732,1144051210187161700),(1734,77682892871248528165757078),(1735,77682892853217634901483670),(1738,1116980128896811128),(1740,9150598490336890331256),(1741,309519165702405850142901272593),(1744,9408979025202096079020),(1745,126458870620256),(1747,1139534415614607388),(1750,1148557008704381135),(1751,9408956494009484279928),(1752,9187577528179961495648),(1756,959367886371168368),(1758,8560325195772399239237),(1763,71939646596756617003720870),(1767,15436529751),(1768,15348200036564359315504),(1769,111225344864159682556985361),(1771,9335169517714511872120),(1774,9335174024054931456054),(1775,13577312604388730871825),(1776,77078356151935922735431837),(1778,9371648620261259255829),(1779,9335173998769787944988),(1781,1130507972356915350),(1783,1153061709319626942),(1784,8818399452329718177942),(1788,21103786620225480697445307646606786604),(1789,136349240860792),(1791,1026943868463816800),(1793,1031444175731146949),(1794,13134568225872583925796),(1797,9335151509363181977757),(1800,1153058410179985462),(1803,75264118597531275795546214),(1805,9445872513899338244253),(1812,75566055071188231870718099),(1814,9408884439714383716527),(1815,1139536613564719249),(1816,119687567112829833253822501),(1817,136351656697976),(1818,1008923424519667808),(1819,1004404982089474194),(1821,279256165802967060),(1833,819740898182479925),(1834,105015575683230),(1840,1139527814586032285),(1842,127557309071505),(1844,120960574849181),(1846,544757999374687866886466633860),(1847,819743653404000272),(1849,1044962121035686024),(1854,139653412798519),(1856,85771571437601),(1857,3726679181193464061981),(1859,131407076188334),(1860,77380661294731186580938902),(1861,127008023134391),(1865,77078208514932941027475639),(1875,176480005619772),(1876,563000534983114784),(1877,4612194975766842515488)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753178 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x101408f8ac30615 0xc4c0dd82c90032 0xc4c0dd8d4c8033 0x3dc07482e6880b) (w 0xc4c00c84051af2 0x3cc1898d788033 0x12c18544058032 0xc4c53c441b8592)) (q (w 0xcd2211c01901e6 0xcd60dd88050386 0xb2424b86dd05cd 0x129c12b44278626) (w 0x70c20542578d56 0x95c037813b07a6 0x47c08a8427066a 0xc4c0dd84230246))) (q (q (w 0x101400c816f0016 0x6ec00c80f302a6 0x71c3f540198626 0x2cc41ed413b8ef2) (w 0x47c08a813b0f52 0x6418981bb0236 0x1edc0e487d88277 0xa440e83511d02)) (q (w 0x6ec07b814900de 0x4ec00c800b0626 0x106c08787788053 0xc4c079814907d6) (w 0x4ec189814c80df 0x318c1ec41498376 0x1edc0a480e9066b 0x1fec03787d90392)))) (q (q (q (w 0x4ec00c83130376 0xcd4740406f8052 0xc4c07980e907ce 0x1bc53c80290032) (w 0x1f62014c3130276 0xa40df81c707d2 0x6ec18980190276 0xa614686368033)) (q (w 0x126a037cc0b0081 0x2dea09dc4690792 0x14b409f41498cda 0x76c04e43358a4e) (w 0x57e200815e813b 0xd4627c84e51639 0x13a1e4c65707a1 0x18c40594017802e))) (q (q (w 0x2ce2a386e6809f 0x145a19bc51d066d 0x206443a43d18d76 0x856189821487b3) (w 0x3a4a1edc0031bb9 0x49408743e98006 0x49631d8294821f 0x2262089c5470225)) (q (w 0x18c40bd42958a5a 0x10060018c4082f7 0xb52160c3130581 0x2c04a42d58636) (w 0xabe2d482ae812b 0x385a202c0031761 0xd1c34e440b8006 0x9de13b86068837))))) (q (q (q (q (w 0x18a004c0090dd9 0xb4c0b0406383b6 0xb4e31d849482c3 0x2292211c34f1939) (w 0x102213c2f5128e 0x10e633483218642 0x10215fc2bf0081 0x16fc02042018402)) (q (w 0x10fe2e180408877 0x102231c5b50081 0x16ec02044678b82 0xc6618c804088d7) (w 0x10212cc2590081 0x1f4020407980f2 0x1ce039804080fb 0x102032c0650081))) (q (q (w 0xc5c0204207840e 0xc461888040862f 0x102113c2270081 0x8b4020422f845e) (w 0x8161028040845b 0x102105c20b0081 0xc74020422b8456 0x96e12d8040863b)) (q (w 0x8da020c2610081 0x8fc11d4237847e 0x85e11f82168477 0x862109c23f0425) (w 0x8fc1624219847e 0xb1611f85c484c3 0x199a11fc23f0645 0x11ce31983238642)))) (q (q (q (w 0x8da1fac07d07e9 0xc4c40f44818542 0x1f412f44958592 0xc5c6a2449b862e) (w 0x12ce11582e6893b 0x12de35a85931989 0x101c1fe883b1259 0x38bc1f681a487fb)) (q (w 0xf341158c58834b 0x1f4091814f0bf6 0x11442874407862e 0x264c238804288a3) (w 0x20ec23b84831286 0x4744de40439232 0x120c3f180f100ea 0x246423b84d10086))) (q (q (w 0x1e00383c08087 0xc1a0c4c51b0311 0x11c05c43c18456 0x47c1734047817a) (w 0xb9a05ccd5302a2 0x1e40a844b980d2 0x534649874889bf 0x2b64271c12302a2)) (q (w 0xe7460282e689cb 0x16cc2b18603087a 0x62a1cec3cb142e 0x31aa0c5c8a10b36) (w 0x10f6413818b1142 0x13ae08f811505cd 0x209208cc1190ad1 0x10f607a89fd087a)))))) (q (q (q (q (q (w 0x8ea277c64b1105 0xb4451783090702 0x1f403582e716d6 0x13ce091814f00ea) (w 0x128227cc64711c1 0xf2c316862906a6 0x13e41a9c1231d16 0x10741aa844889fb)) (q (w 0xb7c35786c90d8a 0x2ffc635858d0766 0x189430f896700c6 0xf2c14a82310ef2) (w 0xbec27c8b6b1d16 0x1ca432c882709fa 0x13e2118c4f30246 0x29c4b842fb846a))) (q (q (w 0x18b403182fb0306 0x3c5df806b1836 0x13bc41381230462 0x220a0c1c43d1242) (w 0x347a118c64b05f6 0xd4c05382c508c2 0x13bc4e0852d124a 0x4c24f89930cb2)) (q (w 0xf3439484a10a5a 0x1ae090806b12e2 0x8c4035849d09dd 0x4841e6849f0c5a) (w 0x10f449081831a4e 0x2ed41e584f880d7 0x60e1b78a2a814f 0x11ca118c00319fd)))) (q (q (q (w 0x111c35642fb8876 0x1006298811d0802 0xfca21dc6551105 0x128411888830636) (w 0x11c43168ae11366 0x220a1f9c61f104e 0x8c40a7843d8636 0x10ee091843a8893)) (q (w 0x259c1f980f10892 0xc470882708e2 0xc21d88e087e7 0x10ee03a80f10892) (w 0x1954441831b09e5 0x127c63583cd07fe 0x2df421d8ae10e52 0xc470882707e6))) (q (q (w 0xffe03583f391d2 0x23ac21dcc8d11cd 0x112638088df18a2 0x1a9c239cc1b0475) (w 0x32340cc81010d66 0x363433341018006 0x237c4738101087e 0x40662888eb18be)) (q (w 0x4ac3348449087d 0x14b425041018202 0x1ca441389c318d6 0x127603984b88893) (w 0x13f623e847b0a19 0x220c29b822b1b79 0x2b4c3c986570ed6 0x13f416381f304be))))) (q (q (q (q (w 0x1f421f8a6f117a 0xc4708c8d0642 0x2332163c347119a 0x23841ff84fd8ca6) (w 0x1ae03588e90006 0xffe27a83bb0911 0x25ac4b1800114dd 0x18fc21d88de89eb)) (q (w 0x220c09187291316 0x12d471a88eb0c96 0x342c635443b88d2 0x23a445080a70876) (w 0xc47488250006 0x13d432388e88877 0x10ee035843b11c2 0x51a280c03711bd))) (q (q (w 0x18fc04d88df06d2 0x31ac4c5858f0ae6 0x220c091872918f6 0x12d40df864b1c6a) (w 0x1f6447584f9176e 0x1fec234843b00d6 0xf3463d4147997e 0x122c6458e3515c2)) (q (w 0x51c31d88a1054e 0xb9a0a3c82508d2 0xf36316846d025a 0x2c6c4738c8d0a01) (w 0x23a431a88830636 0x51e0a388e90462 0x11a44c5853b1769 0x8ec183443b8a8e)))) (q (q (q (w 0x4b4236c67b1462 0x195c44182c9092a 0xc7c35b843b119a 0x209c00184f5048a) (w 0x11b2096c54701f6 0xc4c16484950282 0x31aa0a0c54701f6 0xb2e2348bb70596)) (q (w 0x10ee23480a71315 0x41c15c8c091105 0x14b449488e719ea 0xb2c470843b054e) (w 0x1e240d487fb037e 0x3ec3ec8469197e 0x209409688e90a8e 0x1ac0a3812d11d2))) (q (q (w 0x48c30f87e8820f 0x237a096c5891d16 0x16cc1a281bf13ea 0x259c06f89c111ce) (w 0x1a644138e8b025a 0x29c14a8c6b16d6 0x225c3fd800311d2 0x192c47440a78796)) (q (w 0x248405388830006 0x1ac3ec800311d2 0x13e4053c107117a 0xc6c0918100825b) (w 0x1c044b580008203 0x23aa000c5bd18be 0x1db46288e05059a 0x1c6444187230636))))))) (q (q (q (q (q (q (w 0x446f81fb0caa 0x22f403587d901be 0x23a405388e1020e 0x1c9c0ba4147825a) (w 0x19543ac42a7837e 0x11f40fb85f5054e 0x15ac0d18433074e 0x1bec3b5877f0a6e)) (q (w 0x1a043cc87930f2a 0xae400088df0baa 0x239c2cf84d70696 0xc7c24b825d1636) (w 0x238409688e9028e 0x226c08388bd014e 0x1ac3ec869911c6 0x250c298893a814f))) (q (q (w 0x41e47486c51242 0x41c21f827f04b9 0x184c3cc85ef147a 0x19e423b80a70d02) (w 0x1ac3ec834b09ae 0x18942238c40825b 0x24844a18531023a 0x41e47486c5020e)) (q (w 0xab40f9807d04c5 0x1dac096856b087e 0x1a043c987950efe 0xc8417d88df0baa) (w 0x11dc2c480a7020e 0x1f641a584d70cf2 0x13ba083c8e700d6 0x4b64a1862d17be)))) (q (q (q (w 0x23a4096831709dd 0x23ac1018531015e 0x1ac4138477020e 0x32fc27e40af814e) (w 0x2be3fd80af117a 0x239a083c43f09e9 0x1684473412d8b4e 0x4b447482fb11be)) (q (w 0x225a057c0a7015e 0xc47489210796 0x4b465f8824825b 0x2bc470800311d2) (w 0xedc1fa40af8ff6 0x11ac69783cb15c2 0x23a2096c82509f2 0x78a083c12d020e))) (q (q (w 0x4b60a7814d00f2 0x41e03580a7020d 0x51e18b81831105 0x220c325823111d1) (w 0x40444141a38246 0x37c05781bf0306 0x41c45e806b0fb2 0x118450084f88203)) (q (w 0x7dc23584f883ef 0x1f40a881e30892 0x65c053810111d2 0x51c03580af0346) (w 0x2bc0df80a701be 0x41c45e806b0fb2 0x51e21f825c8203 0x3dc074822b0ef1))))) (q (q (q (q (w 0x220c09184f30332 0xc740a388e90c96 0xcea080c0a70202 0xbac07b81350c5a) (w 0x38a0d1c0dd05d2 0x118434a83f10412 0x26cc096844905be 0x78c0d1820715c2)) (q (w 0x14a406e807d0eba 0xd14475831d0cda 0x209c080833d0696 0x65c053806b0fb2) (w 0xb1c46f406b815e 0x23a417d814711ce 0x1ac46689210986 0x1ae0538107117a))) (q (q (w 0x48c745822d13bd 0x191447640a7862e 0x2dac1ce40af80d6 0x54411f80f681bb) (w 0x356c05c40e38296 0x41e21f84388203 0x368a096c6c10489 0x23b405788e90006)) (q (w 0x81c17440af80d6 0xc4c34b41a381ee 0xa8411d41f78a8e 0xb440948a2f0612) (w 0x8c632688ec8407 0x97a13fc63500dd 0x10211ec263047a 0xa86186830b0dae)))) (q (q (q (w 0xb3c186822704f5 0x12ca153c8a506f6 0xab64bb897305a2 0xb1e11684631541) (w 0xc4c164841b16cd 0x10fc53742cb8032 0xa86150825e859b 0xe1c72a832b0395)) (q (w 0x259c66682e6859f 0x4fa175c47119e6 0x15d2195c4ed09ba 0x107c629433b8582) (w 0x10d42ac800d115a 0x6bc04a8c4918aa 0x77c1958a0d0c3e 0xb3a006c51d0016))) (q (q (w 0xaa4336870d05d6 0xcac22584e1129e 0x6ac28e8b5d03e2 0x2c0b5826715ee) (w 0x4fa0d5c55f035e 0xa3413141af8a42 0x3a419841df850e 0x19412d4115822a)) (q (w 0x4c40cc40658456 0x3a22098c3110456 0x99e2988383025e 0x20ca087c471021d) (w 0x5943ee4287862e 0xaa61958a0c82cb 0xb0c08e8729027d 0xbae15e8dd2859f)))))) (q (q (q (q (q (w 0x6aa188c4ab00d5 0x20d454941ab8d72 0xe1e323890286f7 0x191c44343a78356) (w 0x35c38f8308883f 0xa1c279862d0376 0x147418b812318aa 0x192c20f443580fa)) (q (w 0xe9c1a38435083f 0x191c46043a78622 0x2e21d3c3a7086b 0x1f418b80b995a2) (w 0xe9c3e6443b83ba 0x147419d870c874f 0x192c443833b8016 0xc441d384498c8e))) (q (q (w 0x56e0ee815a874f 0xe9e21a83a70f99 0x56a225c64b10fd 0x2562236c07d063a) (w 0x96a1c5c1d90716 0x8f2182c3050506 0x3202cc25f00b2 0xee41cf400d8d72)) (q (w 0x8bc1e5846b07ea 0x270409f447d92fe 0x11ac03e8bb5052a 0x288c49c44b38796) (w 0xc5c24d80410502 0xa06116846b00fa 0xc423880550741 0x2d3c1e5829915ee)))) (q (q (q (w 0x126e41a856080ab 0xa0458444dd83ba 0xe9c23580550cb2 0x152270c3110016) (w 0x1ae415444ed88d6 0x2c27642a98a3a 0xe9c005828089df 0x132140c4e10896)) (q (w 0xe9e13483811be2 0xc2435a8e870945 0xb143d2444b861a 0x189c1d3844a8947) (w 0xc3c152823a874f 0x592064c0c90d6a 0xc041d48903068a 0x189431680c906d2))) (q (q (w 0x14743868c550246 0x8ee151823a82cb 0x322151c1ab111d 0xe0c55742a58c5a) (w 0x348406489c30fba 0x1894316846f0e66 0x1c34091890305ce 0x6ac60d8c5502ca)) (q (w 0x191c28e88870e7a 0x192c14083110016 0x59432388fe82cb 0x9f434a41658f9a) (w 0x112e3b784ba8753 0x15225bc4b70135 0x32343b788850b66 0x192c140844b0016))))) (q (q (q (q (w 0x361888165001a 0x1dbc02ac64b1115 0x360b28311001a 0x112e2b185b311a9) (w 0xade31c85e3056d 0x144c11280df1511 0xadc0dd81dd119e 0x1c8441a88010ac2)) (q (w 0x129c01186b911a6 0x16246d6864b0502 0xcdc04689e889c3 0x38a417344f580f6) (w 0x186c1d883b9066e 0x86c435857f0b02 0x1fbc06b81f303ba 0xd1c69e82db05b2))) (q (q (w 0x158c2d98cbd0b16 0xc4427087d5119e 0x5940068281094e 0x119427a8cb485b7) (w 0x6ec1e987ef098a 0x2d9c4aa86f70cfe 0x271451e87330f32 0x162c1a3865905b6)) (q (w 0x158c2d98cbd032e 0xc4427087d5119e 0x5940068281094e 0x233c2b185b30756) (w 0x129c18884e10faa 0xb6e0b2800d0502 0x31c1fb83a305cd 0x29459b846500f6)))) (q (q (q (w 0x16cc7168cbd0756 0x46c1c181b5036e 0xb6c3fc852503b2 0x13843ea88cf0ac6) (w 0x3414084a70622 0x3432c8b0902ca 0x59625388d6814b 0xe82006c00d014a)) (q (w 0x13cc63e8c1b01ee 0x2eaa052c31318aa 0xcec15141b5838e 0x2cb40cd87ce8547) (w 0x3422483108337 0x2d3c14a813e85b7 0xb6c04a8197155e 0x1eea16dc3110a3a))) (q (q (w 0x66c39983379266 0xa8c16d86790f9e 0x3418882810676 0x26cc03a80e28337) (w 0x1fc43bb81d9023a 0xa0400586590336 0x34188833b0e7a 0x66e14e824c81c7)) (q (w 0x9d2071c64b01c5 0x66c05a42758a3a 0x2bdc31280c88337 0x4fa064c51d161a) (w 0x1b2404a8bb50766 0xc4214ec3cb052a 0x38c02a800d0676 0x2b4412b867081c7)))))))) (q (q (q (q (q (q (q (w 0x95e189816f03ba 0x1a7c4c780290395 0xa635c866d0a52 0x4e42ea84d7116d) (w 0x95c3eb80290b16 0x641898109119e 0xc44006800b1102 0x192c0718281094e)) (q (w 0x1282006c0e302ca 0xa60918c55054a 0xc52071c00d0869 0x107438586950e6e) (w 0xecc45f86c91496 0xe7c0e3844b05be 0x187c4b38bdb066a 0xf2c5fa821d046a))) (q (q (w 0x38c5b583531d16 0x34462800b0d32 0x38e091866d0502 0xd6419a86a70291) (w 0xc4c1de80a505e6 0x232409180e30dca 0x3445e887f0016 0x150c69d8a16814b)) (q (w 0x24cc3bf867f1182 0x22fc39987370c8e 0x16bc1a38c8d16ce 0xda4405899e81c7) (w 0x38c18982f309e6 0x99c3fb81c70246 0x196405286790d8a 0x22f443f88c50502)))) (q (q (q (w 0x111c15440a5801a 0x12dc06440e383e2 0x38c464830106d2 0x3154312861f0c5a) (w 0x2314005833b0246 0x7d42c240c98a3a 0x174c0f980d3114e 0x19f445f82d91182)) (q (w 0x23241a38c8d0c8e 0x1ccc07189c51266 0x324394861f0c52 0x2c19d812318aa) (w 0xa04006887f118a 0x8da052c0a50a3a 0x16cc2b1803d0bfe 0xf61d88a1712fe))) (q (q (w 0x292064c3a50d91 0x3600681a70c96 0x32a46f580510475 0x22a2028c11b036e) (w 0x87418740a58246 0x342c19a813a81c7 0x3e424641398016 0x2d64620811705ce)) (q (w 0x4fc1d784691502 0x45e00688a10c5e 0x172c24f8c291365 0x11a418b812300fa) (w 0x2c1d383088277 0x196436281168293 0x45e00680cb0272 0x1cc233820b04c5))))) (q (q (q (q (w 0x69e3998a3682cb 0x45e0068bcb022d 0x62c4d989cb1385 0x72e00588a10b36) (w 0xc320f8c6471715 0x3ec0d44237845a 0x95e4e482e68477 0x3423480eb01f2)) (q (w 0x4fc378800c81f3 0x99e08b852d0a4e 0x34259813b083d 0x3a2c1c342818016) (w 0x4fc2348d0b0976 0x3408b852d0a4e 0x39945898ea88547 0x134c07c82670422))) (q (q (w 0x107c091849f03e2 0x14742348659058a 0xdc1d782a30cf2 0x14b4293813f0aae) (w 0xb9a07cc00d022e 0x12d45b586c90aa2 0x4fc07c83af08d2 0x3408b852d0a4e)) (q (w 0x3e614082a3068e 0x3407c855707cd 0x14b4293813f0a62 0x151c11d40f9822e) (w 0x4fc006846901f2 0x1ac08b852d0a4e 0x232a035c1170a3a 0xc6433340f99ada)))) (q (q (q (w 0x45e203843f0c62 0x224435b83211311 0x277433341f1911a 0x846318843f12d6) (w 0x12cc11dc6551201 0x7c4108891b04cf 0x10fc19141f1822e 0x1842140c6310423)) (q (w 0x1c6c2e984cb0bee 0x99419e83750d26 0x131423d85430a82 0xdc448484cd098e) (w 0x1f4c04e85fa84cb 0x201450c82c311fa 0x9940e781c70f7e 0x1a64140888d0d86))) (q (q (w 0x45c068853f03e2 0x2741408912813b 0x79e31381e6813b 0x22320f8c4b31201) (w 0x9961338117822e 0x99448d8651022d 0x18c42cf8322822f 0x231a04ec09d022e)) (q (w 0x246a08bc09d1a1a 0x1be410842658272 0x2f1a04ec09d022e 0xdc68581251386) (w 0x92c36188051916 0x1f8c29f82650d32 0x2c46384690df2 0x3ac25a82e6822f)))))) (q (q (q (q (q (w 0x134408b421188d2 0x27604e84c50fc6 0x45e005853102f5 0xcd40d985e91091) (w 0x24fc0bd88f10d6e 0x6ce00586310006 0xb3204ec2810139 0x60c44642658642)) (q (w 0x31ec4fe8aad01ae 0x2df40e5818b0fa6 0x11a43cf81c71236 0x34bc148418b8016) (w 0x20143508b9b0a62 0x231c3f18cb10316 0x246426784d3068e 0x1b020c5c09d098a))) (q (q (w 0x10fc4b183af066a 0x14fc26288b503f2 0x195411441cb8016 0x2702140c38d04cf) (w 0x363c3d5849900e6 0x10fc18c806f0cd2 0xa0403842a3866a 0x62c0e584cf0503)) (q (w 0x187c62a41cb813a 0x223c037c06f0546 0xc4818655123a 0x1a6436084388547) (w 0x14fc0e5843f0546 0xb9a04ec18b013a 0x1f3c3f880ed172e 0xdc3a640ed88d2)))) (q (q (q (w 0x75450e418b918e 0x3d43ee41cb83f6 0xa8e07a87da83ab 0x1f12152c52f1509) (w 0x2ae433182a501ea 0x72c15183bb066a 0x7941d280d703aa 0xc1a388b503f2)) (q (w 0x134c0c582810016 0x2742628679099e 0x31418186408317 0x4fc23789e113de) (w 0x16cc225897f09aa 0xe12062c3cb0ac6 0x1f8c1a283a50396 0x84448089191a1a))) (q (q (w 0x122c645848701ae 0x131437c88c708d2 0x8460c58919013a 0x27143bf88c3019d) (w 0x33e15c87330e6e 0x1da43df877d1bbd 0x174c414856f03b6 0xa0648985ad0ace)) (q (w 0x112c1ce83ed0189 0x842062c8f515ca 0x30c411242a388f6 0xa960e382b90e66) (w 0x2dac06289091512 0xb7a154c9131202 0x261c21b813f12ce 0x10c08e82c30d86))))) (q (q (q (q (w 0xa8c15488051432 0x14fc2628b6b0796 0x1f8c0c58919013a 0x2c480821109a2) (w 0xb6e0ed8948859b 0xcfc34a85c90b05 0xae44fa833d0686 0x69600581a485e7)) (q (w 0xcfc3b485c91ba1 0xae44fa8a1d0686 0x17cc5ce43018b52 0x16a439b80cf0efe) (w 0x1a542f183ec819f 0x2d9c1b4833d0052 0x23d457280cf072a 0x19b423c85430602))) (q (q (w 0x19540f7888d1236 0x246445784c5038e 0x84426684c70316 0x244c15c82cd0b12) (w 0x10da067c2a3013a 0xc0e58285d3170a 0x178c13482131669 0xc0c47a85e50762)) (q (w 0x1b0c196813f0be2 0x74408e82c31236 0x33c4028a190086 0x131448982b90546) (w 0x62c48c809d0a7e 0xb3410884d10fc6 0x386c19a40438016 0x2c336817b0d6e)))) (q (q (q (w 0x84618d84e4819f 0xa8e001816f03a9 0x23bc1518e830fb9 0x23fc15c81e50daa) (w 0x71c4fa42a38006 0x33c19e87ff11de 0xc47f88f1022e 0xcfc1fd8df8822f)) (q (w 0x23ec3cf88130686 0x221a166c8ff1146 0x47420583038ca2 0x241416687ff03a2) (w 0x13343ee847b022e 0xa8c03884c709a2 0x27426288ff0572 0x10c001818b1206))) (q (q (w 0x7ec07e8c86822f 0x2f6c19e88bf038e 0x5ec47880cf0ba6 0x2c46288cb127e) (w 0xa8e061887e81fb 0x79407e82cd8ca2 0xe3443f431181ae 0xc440d980f90ca2)) (q (w 0x131406b81e51192 0x45c021818b013a 0xebc19a82f68623 0x2c46488b503f2) (w 0x1adc06782d285ef 0x23e2169c4690cda 0xe9416986d50b4a 0x3b207ec0fd03f2))))))) (q (q (q (q (q (q (w 0xae432881ef177e 0x169447940ed88d2 0x3fc1d280ed0daa 0x11a40fc81e5191e) (w 0x131417b80fd02de 0x131417b80fd059a 0x27d41da88f681db 0x1f943d881f9039a)) (q (w 0x3b426289151192 0x27d41da88f881fb 0x245c1a281cd03f2 0x193426287e701f2) (w 0xc4407680fd0366 0x10c0c5809d098a 0x48c10840ed822e 0x115c23c830081f3))) (q (q (w 0x3e40dd81db0f82 0x133426388b3111e 0xbca07ec47b0caa 0x31440dd81d105e2) (w 0x18c4091831b01f2 0x6d417940ff826e 0x3fc448866d02f6 0x195407e8631026e)) (q (w 0x1334263853f098a 0x99a07ec00b08f6 0x3f423b88f70fa2 0x2fac6288d8881ff) (w 0x22120bdc6310636 0x33c17141b58caa 0x3f407f817b036a 0x261417040fd898a)))) (q (q (q (w 0x174c19e88f303f6 0x245c49f88f1019e 0x11ec26280fd122a 0x194444540cf8c9a) (w 0x8e40d9840e81fb 0x3b423b84d1019e 0x10c0c5809d098a 0xdc47b4043822e)) (q (w 0x33e0e588f8813b 0x1aec1e8851d0319 0x3fe35d869a81db 0x137208bc043015d) (w 0x80a0bdc6bd03d2 0x1fc2007c003001e 0x1934181418b86ee 0x6ce0ee80f90006))) (q (q (w 0x3e40d980ff0c09 0x45c00184c503ba 0x45e32887ce81ff 0x6ce61d80cb0db5) (w 0x146c28a8e0311dd 0x23fc45a81f9191a 0x6cc138864d1182 0x6ce00580af0006)) (q (w 0xe9406b8e03019d 0x7e40f2851b0a2a 0x232c4828345116a 0x3b400181b30fce) (w 0x319a067c00b015e 0x3ac173854f093a 0x22d40f28c8f153a 0x3ae005832108d2))))) (q (q (q (q (w 0x33c075871500e1 0x38ea067c0af01da 0xae40c6851f0316 0x37c1a286551116) (w 0x1af40f48ca7022e 0x287c1ed827081d7 0x2b2415c84d7068a 0xc32688ff0fba)) (q (w 0x9c465382e28317 0x62c3f3890509ae 0x131405780ed0006 0x1f8401987da81db) (w 0x30ec13887b109ae 0x2bc076832105f6 0x10c26280ff019e 0x3b606588c6819f))) (q (q (w 0xae42d4841318c9 0x156c455883481ff 0x62e0ee851f023a 0x20141bb847b1c75) (w 0x3434463818b1236 0x1474262817d0d7e 0x244c15c804311d2 0x934023417d819e)) (q (w 0x38dc2fd826d04e6 0xcf40c88195018e 0x13140c581dd02fa 0x62404685151b32) (w 0x31e067804311d2 0x27a412c80531af9 0x1e40a880bd016a 0x7746cc808d018e)))) (q (q (q (w 0x2abc1b185150a36 0x23a4262818b0312 0x38c2063c0cf0086 0x38ec16c832903d6) (w 0x189459f417d938a 0x2b9405f85e3081a 0x1b4c525811111ea 0xd0c19f837510ae)) (q (w 0x2f54446817d067a 0x231c25786510342 0x124433c8d0d09b2 0x10440b788af1212) (w 0x17e43998189155e 0x1cd438486fd0bee 0xaf44cb85f11202 0x1efc2e787310386))) (q (q (w 0x62c4028377018e 0x246c2828913098a 0x33c02188e90a3a 0x2fc35f8888817f) (w 0x10c474851d03ba 0xc5c27140bf819e 0x2abc05f8e33018f 0x77428e81891236)) (q (w 0x131402188e90316 0x315471940bf819e 0x2fd2088cd9908de 0x3fc4808e330246) (w 0x1cc439b89450efe 0x19e408887bf0b9e 0x22bc34c83770d7e 0x244c0c5880502de)))))) (q (q (q (q (q (w 0x77405f855d0ab6 0x131402180cf11d2 0x774091827481ff 0x1d404a41118016) (w 0x195406b890102a6 0x44411f888d144a 0x1efc4aa8733138a 0x2be448c8347196a)) (q (w 0x62c40280ff1236 0x33c47481dd017e 0x31a05fc4c50086 0x31e18b812315b2) (w 0x23a40ee80bf1c66 0x240207fc0cf0086 0x3fc48d865509da 0x77405f80c7111a))) (q (q (w 0x2c02180cf11d2 0x246426b80ec817f 0x3b60918e32818f 0xf7a07fc1e109bd) (w 0x44628f880506ee 0x35c06f8241118d 0x6260ec837a82fb 0x62440283771455)) (q (w 0x1efa0c4c8ab068a 0x6ec0e4855b08ca 0x5f408880ed0312 0x23a405f87e3098a) (w 0x1f8c0638043019e 0x10c06788e9017e 0x246c0b580c681db 0x23a405f87e301da)))) (q (q (q (w 0x10e2628043019e 0x52205fc43f0cd1 0x146c28c40c7846e 0x2efc35840cf8a2a) (w 0x1f4a076c469049e 0x4fa0b5c94d1156 0x17b20bec94d1156 0x119c0b285810786)) (q (w 0x626005827a82cb 0xd520c5c00b120d 0x2c341418d8016 0x6560058a508323) (w 0x229a0d9c00b0e0d 0x2c3f941cb8016 0x136005804c83cb 0x21120f4c00b1bc1))) (q (q (w 0x2c73041eb8016 0x80e0058e6c83f3 0x259a0b8c00b02e1 0x2c14142118016) (w 0x676005819c846f 0xd7a11cc00b0581 0x2c03142598016 0xae005802a80c7)) (q (w 0x702133c00b1365 0x2c0d841c18016 0x9ce00583bc8363 0xa9a13dc00b0609) (w 0x2c13a42838016 0x2e005813a84eb 0xc9c01084150109 0x1bcc1c8817502ee))))) (q (q (q (q (w 0x29ac15e82b30e66 0xd2440b84231a42 0x24641a289091226 0x2161a7810a8043) (w 0x247c085c9f71a81 0x32fc48c88050baa 0x23d4326891b0272 0xd144898043006e)) (q (w 0x5540dc413b9202 0x14c435a81750556 0x19b41b486f3023a 0x28ac48d8725100a) (w 0x194469e81830042 0x10c09d88c701be 0x160209dc345039a 0x5220aac1df040a))) (q (q (w 0xff20a4c5310706 0x118405b41838a5a 0x60c3e980a9011e 0x9a40a481e3057e) (w 0x193448d82830e52 0x1e04005814f101e 0x48c480807d062e 0x1f8c474813b111a)) (q (w 0x250c3128028811f 0x2462054c5310706 0xdc09c88f50d8e 0x34f4463413b9226) (w 0x193448d813b0293 0xae41cb8733138a 0x7344898901011e 0x23e47487e3068a)))) (q (q (q (w 0x92c4028b810dc1 0x11ac25989c11236 0x52209dc3cb00fa 0x23d43998037138a) (w 0xd140e6819f16ce 0x1f8c474808f0276 0x7d40bf408f9226 0x1ccc47a89c50bc6)) (q (w 0x1efc0e4839713ea 0x25402d861f0c52 0xd140888dd718aa 0x34c09f89130572) (w 0x231c06f81231156 0x196c402405b8196 0x1afc01081bb037e 0x32c46380df00b6))) (q (q (w 0x34c09f80430d32 0x2012010c1231156 0x24041e58777123e 0x34f44e287330caa) (w 0x23c1a280cb118e 0xda46cd405b8fc6 0x78406388f50f7e 0xa1c18b84670376)) (q (w 0x6ac48c851d1226 0x117c586821107f2 0x265439e82e70766 0x201204ac12302fa) (w 0x2540548879037e 0x10c480864d1236 0x32c46380df1226 0x1c3448d4095868a))))))))) (q (q (q (q (q (q (q (q (w 0x2541e580a70042 0x1f8c047805b111a 0x33d41ff83ec8043 0x1954646888d11ea) (w 0x231c68680f51232 0xb7c21b405b8042 0x2f0c3e980e704ce 0xb0c50c814b065a)) (q (w 0x2232047c1d1023a 0x8420380958caa 0x151428385dc818f 0x115c62d8451055e) (w 0x34e2d481c50576 0x5b4048835d0325 0xa413b82671446 0x1ca405484a118fa))) (q (q (w 0xc3a014c66d0246 0xd0c0f385c70806 0xac4353836b067a 0x1c3c0c585cd16ce) (w 0x2fbc3b385d30e76 0x71c15c85050a8a 0x17ec014409188ae 0x2f0c39487d31322)) (q (w 0x128a014c1230306 0x1ec0d282db033a 0x2f0c01480910f7e 0x16a401080431232) (w 0x2014489805b08ee 0x1f4c20880c70152 0x223409181830e52 0x240410788e90caa)))) (q (q (q (w 0x1efc5d080d28053 0xb6c499877f0ec6 0x35c39987370e72 0xa41a38879072e) (w 0x48c0548805038e 0x31c15c8655111a 0x22bc0218913041e 0xa647489010042)) (q (w 0x47428f801102d5 0x48c04a405b83ba 0x774480829104ea 0x26a014c0210052) (w 0x8d431686290c12 0x39c2fd840d07ae 0x2a624084168137 0xa425980a70735))) (q (q (w 0x23c1088986818f 0x2dca047cb6b023a 0x1cd438987090e0a 0x27fc32883430bf2) (w 0x23c402879f1026 0x7ec646836d1232 0x37436188f516da 0x162401089091236)) (q (w 0x31c48982b90052 0x1c24525408f91d2 0x7fc39a833f043e 0x34e15c8c310f3a) (w 0x2fd403180910f7d 0x34c44681231d16 0x38406d82a5138a 0xaa40628b6d01ae))))) (q (q (q (q (w 0x10c33c827d0896 0x2dac2c48909115e 0x201447480c71226 0x155c4638411112e) (w 0xa541e58bb50fa6 0x18e0108029011e 0x18c48c83471d55 0x23c44b8805038e)) (q (w 0xa41e5804311d2 0x8fa031c0c71226 0x22c40af85790136 0x330c3e98aaf084a) (w 0x31c5b586bf09e2 0x840ee888900b6 0x18c5a788350d92 0x147414e40218052))) (q (q (w 0x18c5a788350042 0xc641be40218052 0x33c273813e8053 0x76c07c405b8a36) (w 0xc328890480c7 0x246278817a811f 0x1f9202dc05b19e9 0x18e44787c100c6)) (q (w 0x26e3f887d10ff9 0x1992048c0910041 0x31600186bb0a66 0x23bc063c64d11f1) (w 0x33e1a380030066 0xc360804f0812 0x199c31880bf05f6 0xfd2027c321087e)))) (q (q (q (w 0x321c1d281f300b2 0x2fe2ea807d0a6e 0x199c31880031349 0x13c0378321087e) (w 0x3e60da88ee81bb 0x221c3ff836f10f5 0x1e4c39d876b017e 0x3e42ea8d410f32)) (q (w 0x1db46a44111868e 0x238446f80bf0baa 0x195444540bf8222 0x2fc09dc8ff0223) (w 0x3144a1806f01ba 0x10fc333861f009e 0x13e00182fb0642 0x11c410883b117e5))) (q (q (w 0x1be4a182cf0c52 0x1f4400183031209 0x1f4432a83e2817f 0x3a9c61840bf817e) (w 0x240c3ff82b9068e 0x3aa2062c8ff110e 0x26c44781c7068e 0x3142b382b90caa)) (q (w 0x1adc31985bd00de 0x13c3e88701017e 0xfcc06281110006 0x75c35b806f000a) (w 0x1c042de8633017e 0x13c00187d118be 0x1c62002c0430042 0x7440618de71592)))))) (q (q (q (q (q (w 0x1be18d800304b2 0x1d8c3dc84570a89 0x27fc3ee873903b6 0x1bc3ff824b0a22) (w 0x1e040dd8225138a 0x23c44383db0636 0x23bc15c8c8d1206 0xc47d88ff120a)) (q (w 0x194473e406f809e 0x26e00183e3011f 0x193447c8de513e9 0x3160e8840e817f) (w 0x96447c81731749 0x30c326876919ea 0xd141cb80bf0e66 0x1e040dd81d1018a))) (q (q (w 0xae40cb809b0636 0x1fc204dc04f00de 0x23e205fc89103de 0x1ccc32689c50f3a) (w 0x53a062c2b9072e 0x2d941088695030a 0x99a06ec3c51252 0x9f409f83e11442)) (q (w 0x174c70580dd0982 0x2fac3e184571262 0x1f9c0fd863103b6 0xd1432688f9123a) (w 0x6ec062833d068e 0x48c18d8781001e 0xae429f809b017e 0xc027806f011e)))) (q (q (q (w 0x63c01180ea8137 0xa8c61d86bd0122 0x220c64680cb0036 0x1bc0478891110a) (w 0x1404d8003009e 0x8c2011c0430042 0x3141a382711876 0x8c18d87810376)) (q (w 0x14037804f0136 0x1bc1f780430042 0x8e00280430042 0x1e4406d80e101a5) (w 0x221c3ff82a5138a 0x230418d8401077e 0x314433686b70356 0x23bc64689030272))) (q (q (w 0x4dc00188fb11fe 0x24632a806f8d32 0x71c04dc2b91301 0xd4472a8dee817f) (w 0xcf472988f11b42 0x1adc20087f1017e 0x2214646888f0cda 0xa4c21340bf8122)) (q (w 0x24c45df85d30c5a 0x115c10c82e704c2 0x18c078818103b6 0x27d419e83450f62) (w 0x6ec03b88f703f6 0x1e040078c5101ae 0x2fc091831b09e6 0x3e027806f0122))))) (q (q (q (q (w 0x221446f831b07d1 0x31440d5843c80c7 0x2440318c8d04e2 0x27ca007c04f001e) (w 0x314406b8915068e 0x1954445831b09e6 0x3c479804f03f6 0x13c002802300de)) (q (w 0x1b2002c0210086 0x179c216400f805e 0x118c2cb40218126 0x4ca011c563045a) (w 0x161a017c4ad1aa6 0x2a1c2cb8599079e 0x10e2d98563197a 0x13e0028b2b11b1))) (q (q (w 0x13dc07a8caf0405 0x3d46fd814a80c7 0x74408d88c7049e 0x1be0028b0880db) (w 0xab203bc4a5118d 0x24608d83170b96 0x1f8c0e683450136 0x11dc01b806d11ea)) (q (w 0x142c402806f009e 0x236403b800511b2 0x79a036c913000a 0x194185828d0512) (w 0xa0c43882bf0456 0x1f469f881b0406 0x12140334065862e 0x22c05b406790e2)))) (q (q (q (w 0x1114220804d057e 0x53c40d88930886 0x1946aa845b00ce 0x136336831700fa) (w 0x244026806303c5 0x13603e83170202 0x11545b187270961 0x11442a283730e2e)) (q (w 0x1cec3b187af0682 0xd243cc878d0f2e 0x42a031c4d30732 0xaf469f8397098a) (w 0x76c0a787bf1036 0x22bc03187e301ea 0x244402806d1212 0x1f418b81010376))) (q (q (w 0x13448c85d5068e 0x244c29f804f00de 0x248a026c03711ea 0xe944c0833d0502) (w 0x13dc4028e69038e 0x67c3f180f503f2 0xae464689190cda 0x13c01b88f5009a)) (q (w 0x1446c80771226 0x18e2fe8d7a809b 0x109a032c4d70845 0x34fc31688951036) (w 0xe427487c70d72 0xda4519839280cf 0x53c438822b061a 0xc5c03e81010376))))))) (q (q (q (q (q (q (w 0x366a036c5d5057a 0x13142aa848d165e 0x10a469f83b71b5e 0x2464036881b026a) (w 0x1efc327891b00ce 0x23d40dd81e1068a 0x1446c80390202 0x1f8c03e8913062e)) (q (w 0x1bc02688e90876 0x11fc1b48b1080db 0x22e1d28c4706c2 0x20f2048c46702a9) (w 0x366c1b4830d045a 0xaf4045809111ea 0x3fc0a787bf101e 0x135c06f89130506))) (q (q (w 0x246c0df84c3069e 0x1f46b388050c9e 0x23a421d87e3062e 0x1446c806f009a) (w 0x592045c06d118e 0x119c1dc820b1ae6 0x17bc1168dc68123 0x10cc30a89010b3e)) (q (w 0xdcc39384530ca6 0xaf46cd808106d2 0x17540df8909115e 0x27a42228a6c8103) (w 0x1efc23283f103c2 0x1fc20a83a50102 0x1dfc0bb817508fe 0x1e4c3ca86fb0ea2)))) (q (q (q (w 0x23d42ea8d410f32 0x22c40d811f0122 0xd3c6b38805037e 0x120c26180df09ae) (w 0x10ec3f1806d118e 0x1446c891300fa 0x1bc18b804d11d2 0x23d401c88c680db)) (q (w 0x17ec6ca886680ff 0x1b411f854d15a2 0x20602688e903ba 0x120c37c823f0055) (w 0x1446c89190986 0x22e036804d11d2 0x1c0c07a881b0e39 0x24640458483195e))) (q (q (w 0x205c03f408b800a 0x724048cc8d00ff 0x23a40ec84311232 0x244c15d804f009a) (w 0x50c44e409380da 0x10c435c803900ce 0x23a2033c8e90906 0x19c48c81bd0122)) (q (w 0xaec049880500de 0x134027806d1226 0x19e3f187bf000a 0x23d401c8085118d) (w 0x149465984c5191a 0x24643f1891300da 0x23a403381e10862 0x1fa042c04d009e))))) (q (q (q (q (w 0x201415c8c8d037e 0x7842188919010a 0x23a403687e300ce 0x19e489804f009a) (w 0xe0c0db804300a1 0x323447a80810236 0x244c027806d0a4a 0x23a403381dd0116)) (q (w 0x27146824043809a 0x1efc1a389550e66 0x10c402806d0116 0x134474806703ba) (w 0x360467c800e80a3 0x1ad42f786170b3e 0x52c40d82fd0772 0x37ec05c805110d6))) (q (q (w 0x20d422c86731c52 0x323447a855b089e 0x1cdc3bf89130576 0x195c446834712aa) (w 0x1b404588d90f7e 0x142188043100a 0x19c0ee8011009e 0x2b2007c04d11d2)) (q (w 0x1b3404c808700be 0x1c443a289b10dc6 0x10bc06d80e10bb6 0x21e445b83491742) (w 0xaec0b784c50436 0x132439b86e90386 0xd1c4aa87331266 0x167c07182468023)))) (q (q (q (w 0x1c742c0805d05a2 0x84c028886b0296 0xec4010881b1446 0x3c6d7845f155e) (w 0x1cd444687090022 0x10c40289550cae 0x242445787bf0576 0x231c1a3800511b2)) (q (w 0x10c464688f50072 0x7740458913009e 0x134474806d00ce 0x17ec0508096801f) (w 0x206c1dc80888023 0x77410d80110296 0x2f2008c07b08ca 0x2341d880210336))) (q (q (w 0x1bc0088cb51b5e 0x23d4007846500f6 0x19c0ee808b191a 0x134474806d1226) (w 0x15f4061400f809e 0x8600280248023 0x10e00780031b9e 0x23ba026c7d111f1)) (q (w 0x193c026404f806e 0x136061827f033e 0x36e40fd8b131699 0xc6c01b880311e6) (w 0xd1402689170496 0x3c26180c304fe 0x9fc4b288c8809b 0x42028c43f0632)))))) (q (q (q (q (q (w 0x46061809d0d6e 0x440cf8a431c21 0x13402880c30c6a 0x73417a84c3001e) (w 0x13a008c0210086 0x30c13f8c8d0ca6 0x23fa026c003094a 0xc02680518ca6)) (q (w 0x10c0088021001e 0x1432987d68023 0x4400780030fba 0x1e40804011815e) (w 0x193c6d8404d83c2 0x17618d853f0c6a 0x17e00786bd020d 0x16f40a181250935))) (q (q (w 0x13a46bf857712c6 0x454140678d7a 0x88c3288a0b052e 0x17c033860d07b2) (w 0x14fc1388003000a 0x61a2800f0022 0x40088ca7001d 0x44007853f04e2)) (q (w 0x403388c48003 0x14138829b1072 0x6008800f0a7e 0xcc0278039018d) (w 0x4400186350eaa 0x4007843f069e 0xc39f88c080bf 0x1d5432b86ca80cf)))) (q (q (q (w 0x41a036c43f0c66 0x1b4063806f8d76 0x17c010803300ce 0x41a78011001e) (w 0x18d43aa80448067 0x1140ac88c4808b 0xd3c00880331116 0xce007843f0002)) (q (w 0x19a435d8029019d 0xa6007843f0632 0x1aec014859111ad 0x10fc01983190cd2) (w 0x4008800f000a 0x194c0018c848053 0xa40008c8d0042 0x72010c00f0086))) (q (q (w 0x1d1c3de401d8e5a 0x2714399831b064a 0x1aec38088f30e32 0x17446280df0b22) (w 0xa4021802111ae 0x4400780050002 0x1f9c20c887c8003 0x21c408b85610aba)) (q (w 0x30ec35e8ca70286 0x130c2898da70aee 0x143eb853f04e2 0x860008011001e) (w 0x1f74326806f0fcd 0x4008800f0006 0x1f9c3e881168053 0x113431985bd0eaa))))) (q (q (q (q (w 0x43f080210052 0x4fa000c00f0022 0x994007401188b6 0xa60e887528043) (w 0xc65783cd0605 0x123c35b890514e2 0x5bc007800303aa 0x2019c00109ee)) (q (w 0xf34538404383f2 0x10c3f880f5008b 0x432881ef195e 0x8401980af0572) (w 0x1adc2474033801e 0xc047804381ea 0x114448405d89ee 0x174021816f1572))) (q (q (w 0x427b8033195e 0x32c41e64033801e 0x10e07a86350916 0x92450e801d11c9) (w 0x1cec38787690b9a 0x142c2a287670ebe 0x10c2628029100e 0x115c49885d70bb2)) (q (w 0x130c16a87c1039e 0x243415c80050536 0x3d400189030b52 0x2744cc81fb001e) (w 0x8405780331206 0x7600780010006 0x23241ec86550545 0xa6c2618003003a)))) (q (q (q (w 0x3f200ec005001e 0x3d42478a450086 0x7448a88c509ee 0x3c14d84c30002) (w 0x3d42bb401d800a 0xd5c14b40298036 0xa415181dd0ca2 0xa6c261801d0036)) (q (w 0x76000800f000a 0x92014c77d18b5 0x323402780050ca6 0x3c0018021003a) (w 0xc002802500a2 0x194c460401d801e 0x9400e800f0006 0x2bc01284a5000a))) (q (q (w 0x194c482401d800a 0x9432781dd06ae 0x40078003000a 0x13ac2154001803a) (w 0xc6c6a68ad105ce 0xdfc129400583ba 0xc6c00181d90236 0x7632487d6801f)) (q (w 0x232a010c227060d 0x1ac44840338482 0x1ac46840439102 0x1ac46d4045920a) (w 0x1ac404404f923a 0x1ac47640518ff2 0x20d45e6405d919a 0x233a033cb4f00bf)))))))) (q (q (q (q (q (q (w 0x245a036c8f900d6 0x42037c8d700d6 0x3414b401188c2 0x23b406588ca80f3) (w 0x1ac3eb407f80d6 0x3446540818fce 0x21e1a38b52810b 0x22626d83650739)) (q (w 0x23fc045c0a711ad 0x168c05388ce811f 0x102048c0010b56 0xe403e800d053e) (w 0x8c1638443015e 0x8e18b8001045a 0x22ac0be8835141d 0x2384468812300fa))) (q (q (w 0x167c04780910046 0x32c0188bfa8047 0x235c47383cb169e 0xc647f859f00fa) (w 0x23fc018847d11ad 0x233c03e80668063 0x42d5859f1bfe 0x1f7c32888808073)) (q (w 0x8c0008037001a 0xe423e80310072 0x194402240318062 0xc40008023110e) (w 0x1f4235805e8047 0x4322806e8063 0x1160358ce48073 0x1914000405f8002)))) (q (q (q (w 0x1f5c0fe87b480cf 0x2c241358317009a 0xd1c39985eb074a 0x432c85d5010e) (w 0x4d41878042809b 0x2bcc3258849045e 0x18b414780f510e2 0x278c44e80830c76)) (q (w 0x2b5435c866d0f8e 0x34467804d11b6 0x2bc000806711ba 0x8e01c802311a2) (w 0x17c018cb4f0061 0x8e0578023009b 0x19c46e80370019 0x2bc02680230002))) (q (q (w 0x8c32480008047 0x8bc02b85988047 0x22040b187f8809b 0x29c4328d2e80af) (w 0x21c0d3405780ae 0xc5c116808b0082 0x198c0e3806d0086 0x1f4000834700ae)) (q (w 0xedc1cf404188d6 0x11ac1e5847507ea 0x1aac1458d3e80af 0x8b446e82a100c6) (w 0x220446d8067062e 0x1f4235804100ae 0x12a42c48023006e 0x192c00085890046))))) (q (q (q (q (w 0x192c00040418002 0x8c29f892080bf 0x18e00080410b12 0x21fa043c4ab1195) (w 0x17c03180a70956 0x42c480230082 0x10600087cd0047 0x10202fc4ab015d)) (q (w 0x8e0008023008a 0x106000806b1551 0x12fc69f80d504cd 0x11667a853917c2) (w 0xcb458c810f01c9 0x18e09182f503a2 0x11a463d89290089 0x21c000806b0246))) (q (q (w 0x116000806b11da 0x1ac23489cf10e1 0x21c045c1230002 0x1ac4768045011f) (w 0x19c03180458002 0x1b1c03740638082 0x18ec31f804f00da 0x11a4494813f0352)) (q (w 0x48c00084910046 0x23b40318081010e 0x124402283dd00d6 0x10409180670002) (w 0x1ac03388ed011e 0x3392022c0410002 0x4035871d16d6 0x11402081dd0246)))) (q (q (q (w 0x10e325804280c7 0x21e0118a0312a9 0x21c3e186bf04a1 0x35c32c804f068e) (w 0x1244033805100d6 0x48445580130002 0x3c417380451a66 0x2cfa047c06301ce)) (q (w 0x2efc5b282df0c3e 0x21c19e82e704ce 0x34cc09088ab0026 0x17a459f409185ce) (w 0x127c0c6824d0c3e 0x11c029809f16ca 0x1f0c22e808d016a 0x514009808f0122))) (q (q (w 0x14402084e31156 0x1ac248802300ce 0x34cc06b81dd0002 0x3c41738121008a) (w 0xb9c68d806301ce 0x11403180e701e2 0x10609189488027 0x232c3ce805b00d9)) (q (w 0x21c3998de5138a 0x48c45580230e8e 0x2041a2864b1122 0x11e000806b0922) (w 0x3392020c1e10081 0x22c46580650192 0x11c3e1845d0082 0x192c44881231156)))))) (w 0x1ac24880510102 0x379401940478002 0xce000806b01ae 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,983093),(1,2040039),(2,136904298651805),(3,8560325195777566638213),(4,66498963746530484617977989),(5,118211795673128),(6,17114497145),(7,9187528011127874535583),(8,14631444625),(9,14429691957),(10,127008962437172),(11,119860929085644),(12,12281348129),(13,138555177050236),(14,117658214146076),(16,7010591510958326538280),(17,434216),(18,14362280022),(20,125732454690528033398718481),(21,1099002018432221341),(23,315820422301959877394944959823200551837832),(24,127008694263848),(25,76472860093818154846167061),(26,1099002018432000147),(27,1876181),(28,7516897333),(30,77077544427637189627002921),(31,139649050722388),(32,1013428125940482193),(33,100064014835798),(34,15034146869),(35,68010010164929097672663093),(38,8560329705970103017512),(39,1134976383652405334),(40,711638018477965342),(42,12214804592),(43,127008023158824),(44,574473698805677192465142054952),(46,1008875593884500054),(47,15033376853),(48,16912449588),(51,1040437),(52,9195020328),(53,17114521721),(54,1026889992394014806),(55,69277353640022),(56,116556286443604),(57,9195003944),(59,1117009263874285655),(60,1139528367697019001),(62,1122344),(63,968343197238165588),(64,702630819223224348),(65,9335047914476721348704),(66,116556689252436),(67,270245116780904465),(68,1144041314314887383),(69,968391030155157557),(74,136351656640615),(75,66800826099900788803485832),(82,118210252169268),(84,4827785481070563386967805299572777),(85,40545186275558394884040222593247838260),(87,1835104),(89,959370085729984564),(93,117112150016204),(96,9408979012556504358964),(101,15101255893),(102,981897982155620454),(104,1491011),(108,12013690932),(116,10000425012),(118,968391030155239581),(119,117107988783156),(121,10537312308),(123,10000310324),(124,126459139506276),(125,14295408692),(127,1013411081295634472),(129,117107988668468),(130,7822122130718134927413),(132,125908443381812),(137,990909028358987828),(138,1098979476430282804),(140,10671546500),(147,122060220391571),(149,140754199961652),(150,1144052860529147956),(152,968374534258720808),(156,140204712845525),(157,15436529776),(158,67103315980366511281963060),(159,14631420108),(160,76170813097362880813498409),(163,16710533160),(173,1013411081765322804),(174,69289741610123846512237058394652581940),(176,628937015609942896494368686227),(179,73752887540550189251199028),(180,995397782834741403),(184,1148557009911996468),(188,17047404665),(196,12483674284),(200,139100905914420),(202,1044935728998449284),(204,828762947891413044),(207,4169419077550594138141),(209,846777893941313576),(215,1148541615004664012),(216,120960574742580),(217,7859141735599918260276),(224,9445881522746383851692),(229,1040453574142902404),(233,106389641527148872808505361),(242,959376132037197876),(244,9408979022453115568285),(245,9445872497402972569652),(246,549710363109187388973622886534),(248,9408956488505013092392),(251,9371905356780463620148),(254,1441220607818833937),(256,95118829191208),(259,90718635196456),(260,125905154768936),(262,125905692565556),(264,14161166473),(266,127005875036212),(267,1026915284114505769),(272,1031427681042202664),(276,9298113876332685008950),(277,100616522227752),(278,127005875298344),(283,12819341489),(284,109413689106484),(285,136354877866039),(286,574473698252265853157117050920),(290,17181909044),(297,576949578330841125005674414230),(298,16711983156),(299,118211594043524),(300,1139528917520408735),(301,6789194543930004275240),(302,16712007732),(303,8560118003803140194344),(305,8560118009300698333224),(307,118210855846020),(309,123709353918621),(311,6530426655509198405654),(313,1148536114761793588),(316,8523350610944776216669),(317,472950223541218124266982146088),(321,9408668240540165390376),(322,101165808263220),(330,140203236450511),(332,1148544913673740498),(333,16711860310),(337,136903425425462),(347,9408979014206778736845),(354,1117020816129425449),(356,12282388532),(357,792355376369711211374258323497),(363,140204444491828),(366,9445881510652964102334),(367,130305886830728),(370,1117015867253227606),(371,9798992004),(372,846777896022474804),(373,13577312605488242499601),(374,1098979475155214388),(375,9002839868169239298100),(380,74961333744809005164724276),(381,16711983144),(383,8523364137141049639047),(393,12416639028),(395,12416639016),(398,12415565864),(399,16711622708),(405,139103322218702),(408,9002839870917078843444),(411,229256563695645),(412,118209782341684),(413,1148541614467506228),(422,136351656640599),(429,139100905775156),(433,1117010915222388856),(435,1098998719897116820),(444,1148544912465322129),(452,9408879910273146044591),(453,1013411081899540532),(455,557139516531424126707732455557),(463,127008022511748),(468,76473782561670215352418461),(470,3689691126247949647876),(480,7010591510958326210600),(484,1753143),(490,9408879933364500881543),(494,120410952949910),(501,950360136756658228),(514,77078319285472674971369662),(525,9002839868166621528125),(552,106389641527147772424486943),(558,9371959419221404950654),(563,15638241320),(565,15638257704),(566,123705594642472),(569,69521425950584441463431209),(574,127008962699304),(577,1139547059529613432),(580,120960574849172),(585,633901772900421572850433499272),(586,117110606323764),(587,16712114228),(593,614087781132846627121720786985),(604,80273543823400),(606,1148554809278128180),(609,8322211925),(629,12282159236),(631,1148544913673740328),(633,1148536114828992660),(637,9408969982263881269300),(639,117110270623796),(641,950360687451996212),(657,623989487504961895269804441652),(660,16980549684),(666,1008928926440464542),(670,9003002016996808245361),(675,16443416628),(677,16443547700),(678,101165808476295),(683,14295867549),(690,15436906723),(694,136904768413748),(699,1139547610023633044),(701,138003004563508),(709,138552828133500),(714,134698496884788),(728,9002857885867223064628),(773,120960574963764),(775,111225344855152483302187025),(795,9002857885867558862900),(798,1121499673590530100),(801,140200014766132),(816,14362337366),(826,9002839868169843277876),(835,136901613240372),(843,76775792385399869672685620),(853,100615448461398),(868,127008023118020),(878,9002839868168970739764),(879,1022418281489924148),(880,122060220711071),(887,117112082309172),(890,3416349),(900,3449129),(912,140204712927451),(915,2150128559605231334346751075393563),(919,1148557008301383839),(925,3547457),(926,140202833797267),(933,990910129816969268),(935,1013428127954034847),(941,123709353992340),(942,118209849327668),(945,3514721),(948,3416421),(952,118207835955252),(955,123709488152735),(957,118211795263540),(959,3481969),(960,118209849516192),(963,9445746393866908729503),(964,120960709206068),(965,121510330744989),(973,968375085693034548),(980,828750302098268212),(996,1044962121103302792),(998,15436791929),(1000,16711983287),(1031,954848892909838389),(1037,1116993323036344440),(1040,125906363392052),(1048,1139527816062410804),(1050,15101280465),(1051,9150598471092081197108),(1055,125358687854692),(1056,16644882519),(1057,77078171616918099740000308),(1078,123709756710964),(1079,123709353992244),(1080,14295408774),(1081,37783101313557160110850077),(1083,1013427024684040328),(1102,9445872501804441968788),(1104,140202162692303),(1109,123709756727446),(1115,37783101313557161385992224),(1116,1117010369560412188),(1168,123159665344633),(1177,3416445),(1190,123709488226454),(1212,3416405),(1221,623995532539951397781544075412),(1224,14899929223),(1236,1116974629257904180),(1238,1143996227424780340),(1239,81921133150260),(1248,127557107761288),(1256,76473782561664169179316385),(1259,125909182636167),(1265,1148557008301629628),(1268,515045321926098099812703469702),(1278,117111746961556),(1288,1013427027972497541),(1297,140200551833772),(1299,1026920778988101686),(1330,9224471039422963835027),(1336,139102516822173),(1342,1711436585461653596),(1347,113260906021007),(1359,139650795937950),(1364,17047142521),(1377,101166278246535),(1383,8302034749398522790045),(1384,101165808459909),(1386,1148557009039925461),(1387,14362787961),(1388,101165808402565),(1405,1144019321397559454),(1412,16644751542),(1418,136901614297140),(1427,309519165702405850142901403680),(1428,1008928926104912016),(1430,1135007172124975158),(1441,122060220457095),(1446,270245117921886240),(1447,127008694296791),(1449,1878069771674361916),(1450,1445724207446794300),(1458,138003139313814),(1459,1441214007192395808),(1461,15503909011),(1462,1117018059497611305),(1473,136354877923448),(1483,118211594150023),(1494,108312969494662),(1497,7932955736241568268447),(1498,140202431144134),(1501,981902380337037398),(1503,118211594346631),(1506,9150553435095270621214),(1513,77380661366798129219485894),(1526,628941248031114869486241693846),(1527,2292179711696774801765023678332960),(1530,127008492937366),(1536,1044957722989609096),(1548,112713230590085),(1550,981889732597473426),(1560,1441205210763886623),(1565,139104932864184),(1566,1148554810553540792),(1575,1013411081765437588),(1576,140204713124024),(1578,122060220809399),(1590,101165808386183),(1597,118211795796118),(1598,122060220588179),(1603,13134590746619634556964),(1606,563012082606710825),(1622,5940360551824118497308),(1628,562996686826504221),(1631,140202162692255),(1650,17047535737),(1663,126458870366263),(1692,999917328065110165),(1695,14765695109),(1706,9335169515514951745656),(1731,1013422629388877957),(1738,1116980128896811128),(1741,309519165702405850142901272593),(1789,136349240860792),(1817,136351656697976),(1847,819743653404000272),(1849,1044962121035686024),(1854,139653412798519)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753178 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x27a4016839f19c9 0x11740f0894d00f6 0x192c44881231156 0x22c407800100d6) (w 0xcc04387c30082 0x192c4488047009e 0x19c0288081068a 0x114000806b0922)) (q (w 0x8440a5402d8026 0x315408e8c7d03b2 0x111454340338a3e 0x7b460e81b71766) (w 0x10c000404198fa 0x28c19586be808f 0xe3c22e80970f0e 0x203c0828041004e))) (q (q (w 0x315401988ab0c5a 0x19c023874f18fa 0x1ddc08e81d90a3e 0x124432c8013005a) (w 0x4e022800100d6 0x4c00086490ff1 0x40098ad6804f 0xce01b88ce805b)) (q (w 0x18a405d83d50f99 0x453885570a7a 0x7427b863b0026 0x22ec03388dd005a) (w 0xe4000801311b6 0x67c01b883e803b 0x8c0578039003a 0x7600988bb0002)))) (q (q (q (w 0x19c46e838103d1 0xb9c43b804b061e 0xd9c004862d0d56 0x3d4135803514e2) (w 0x13a431d802d03ba 0x7400988bb11b6 0x2d340fd883e8013 0x7045dd81bf056e)) (q (w 0x2b54390828f004e 0x23744f1872f0d72 0x243eb834500ce 0x7427480390572) (w 0xb400080231176 0x5e2004c01311b6 0x2423b801d801a 0xca004c0130002))) (q (q (w 0x4c0048023191a 0x4c000801d0072 0x4e25480ae8013 0x600086490011) (w 0x422004c12303ed 0x3bc177401d8002 0x22011c00101b2 0x4b2004c00101f6)) (q (w 0x418e40278002 0xb9c039823c805b 0x27040588b288067 0x97c02c8b4307ee) (w 0x1f43ae803304c6 0x152c176847d08ce 0xb429f80010412 0x345544035803a))))) (q (q (q (q (w 0x332020c0370073 0xa5401e83cb176a 0xf648d86551202 0x236401a888d0ca2) (w 0x1dc25480358082 0x412a8035006e 0x31b43d482e6806b 0x11600080f303b6)) (q (w 0xa6a023c00104a9 0x4177404b8986 0x14600082e8809f 0x3da029c00101d1) (w 0x408140598002 0x18e00080d880b7 0x14a2032c001092d 0x42a340678002))) (q (q (w 0x1ee000854a80ef 0x832043c0010591 0x42bd408b8002 0x23e000835a811b) (w 0x1652048c0010c15 0x44d440938002 0x26600089ae812f 0x18f204dc0010c6d)) (q (w 0x4343409d8002 0x286000825c813f 0x19d2051c0010c85 0x40c840a78002) (w 0x2c600086dc815b 0x13ea05ac0010dbd 0x437740b78002 0x2f600081b28173)))) (q (q (q (w 0x16c205fc0010509 0x43a540c38002 0x31e0008770818b 0x59a064c0010489) (w 0x43bd40cd8002 0x34e0008788819f 0x79206ac0010f35 0x441040d98002)) (q (w 0x376000869681b7 0x210a06fc001106d 0x40f540e18002 0x39600089ac81c7) (w 0x4aa073c00102e1 0x429140e98002 0x30600080c081d7 0xcc2077c0010979))) (q (q (w 0x407d40f18002 0x56000801481eb 0x2aa07bc0010331 0x403040ab8002) (w 0x3ee000850280c3 0x13fa07ec0010471 0x42b641018002 0x416000875c8207)) (q (w 0x2ca083c00107d5 0x443740b38002 0x42e00088308213 0x21b2087c00102b9) (w 0x418941118002 0x46e0008b14822f 0xc7a08fc00105ad 0x407941218002)))))) (q (q (q (q (q (w 0x44e000811281e7 0x822092c0010279 0x417c412b8002 0x4ce0008214825b) (w 0x6209ac001040d 0x40d840198002 0x4f60008272826f 0xce20a1c0010401)) (q (w 0x417641458002 0x52e00082208293 0x68a0aac0010929 0x423641598002) (w 0x56e000815a82bb 0x4520afc0010595 0x40a341158002 0x5060008140828f))) (q (q (w 0x4c20b1c0010715 0x419d41318002 0x600080a482cb 0x52423389d70065) (w 0xce095807b005a 0x244a052c1211875 0xd40574167823e 0xb9c029814c82d7)) (q (w 0x7642a680bf0232 0x224019816a817f 0xb403e81628113 0x12c2414119900a) (w 0x214463414d8b16 0xdc006808882d7 0x1744744089803a 0x246c277803280bb)))) (q (q (q (w 0xd402e801d0112 0x3446e40338ca2 0x874137405d91b2 0x97c131836f037e) (w 0x57403e810d1172 0x119c2488119005a 0x5ac25388e90256 0xcc01b80350ca2)) (q (w 0x6fc1ca403385f6 0x10401e403586de 0x194402e80330ca2 0xce0238657006e) (w 0xdc02380391119 0x2aa444640338066 0xc32688868073 0xb9a01cc8910072))) (q (q (w 0x4ac03d80db0292 0x2ba01ec033062e 0x2f141844041894a 0x231a044c36906ee) (w 0x8dc12d41499242 0xf4034822b0782 0x52c18b812b010e 0x19340b5403d8066)) (q (w 0xdc01980151182 0x4ae01987d100d3 0x22e056808b0135 0x1a64019801519c9) (w 0x52e01980151706 0x5401b800d19c9 0x22c09e416d8066 0xcc03d8117028a))))) (q (q (q (q (w 0x5b448c814b1236 0x4f665c87e28117 0x4078836901e6 0x1ec06d81171036) (w 0x5b4045812b0032 0x5b4489408b8066 0xcc3e8808a8257 0x11e023812a8117)) (q (w 0x4ae045864f0039 0x90c0ab801f0759 0x1c240ba817708fe 0x1ccc39a86f512f2) (w 0x135c43983950bb6 0xda410e803b0696 0xc2418582e70fc6 0x4542d480d701e6))) (q (q (w 0x38406d81171036 0x129c48d84c31202 0xdc03d856702d6 0x7400c8015010e) (w 0x11c15c80330116 0xcc3e8812b007a 0x162c03c814c802b 0x76045801c803f)) (q (w 0x129405780df1009 0x1a400a8033094e 0x5601987d1003a 0x9b419782170165) (w 0x5406980c702d2 0xce3228e32803b 0x122c0948bed18f9 0x33c5df80f505ce)))) (q (q (q (w 0xde234869900ee 0x3b45cb80d91315 0x4bc1ee8c7b04b2 0x13a01dc46900ee) (w 0xf603b805b026a 0xde019803b006d 0xde01b8645118d 0xdc46c869902f1)) (q (w 0x38cc01dc05f006f 0x14c02c82e6808f 0xc5c091807d029e 0x50c0c4405b8262) (w 0x14c06380510666 0x3da034c15905ce 0x45c0a28bf508e6 0x3c407e84a080f3))) (q (q (w 0x53a03dc067022e 0x3cc08381611bf6 0x5140008123022e 0x85c0d68a9e8117) (w 0x2b4061809b025a 0x45c04380610126 0x48c03c81450002 0xae448940b3802a)) (q (w 0x19fc3cc873b0726 0x6434c80b30696 0x1f8c268800106d2 0x22e34c805b0116) (w 0x23a2044c0870111 0xdc023803b0116 0xde01b847705ca 0x2a7c10b403b828e))))))) (q (q (q (q (q (q (w 0x1640d6809b008f 0x2ce09180dc8117 0x99c1f28059029d 0x30e08e86e1024e) (w 0x1ec056808b04a5 0x40a280b30d82 0x28406480870246 0x194404f864d110e)) (q (w 0xec03280030d32 0x19640128015006e 0x12a44894037806e 0x2b440c381128077) (w 0x31e05382168117 0x34fc245862d01f6 0x193c01b40d3802a 0x12442528148806f))) (q (q (w 0x54456c84b881af 0xb40ec811d01aa 0x274456182e681ab 0x3dc5b280ad00b2) (w 0x2cc08a80fd00f6 0x34e4092407b828a 0x36e0798c4e81b3 0x45c04488c7027a)) (q (w 0x223400c80090246 0x1a2004c0370d32 0x4c4000814515f6 0x2261b181ca80d3) (w 0x13a015c0770055 0xe2027c015018e 0x48c03d40398d32 0x45c03380370d32)))) (q (q (q (w 0x22033c0330cc2 0x18433082f50c8a 0xe2004c03300ce 0x85c06c40338ca2) (w 0x3f40348a9f0a9e 0x2cc007825300b2 0x1a640918001028a 0x46c04380650006)) (q (w 0x5401b810301d2 0x2432c80250066 0x1bc48940098c9e 0x24021400f8012) (w 0x12241d780ba8067 0x11dc04b8d550122 0x4d407d80b8806f 0xb403e814f1b2a))) (q (q (w 0x17a01cc477012e 0xcc04a404381aa 0x19e3c580c48067 0xcc037c5891081) (w 0x151422a87268067 0x1bfc3af81a108a2 0x2374355828280f7 0x2c07a803d014e)) (q (w 0x2418b808700ee 0x17402180688017 0xc5c005816b001a 0x2dc532400b8012) (w 0x13ac078404385ce 0x21c03b803d01ea 0x129c0b54069862e 0xcc005c00b00d2))))) (q (q (q (q (w 0xe0401040698012 0x10a010c317010e 0x26a021c07710e2 0x124511814304f6) (w 0x10c115830b060e 0x21c03b803d017a 0xca010c021062e 0x246c010805d00b6)) (q (w 0x16242b2803300d2 0x8603780150012 0x240b5803100bd 0x2374010890500ae) (w 0x13417340318012 0x1f423580b9029e 0x8c07d80b5005a 0x5ac01f80e500ee))) (q (q (w 0x240168021120a 0x2c22011c031094e 0x1f22011c02300d6 0x7c2018c13f106a) (w 0x8c48d88d90042 0x228403340338012 0xf1c6008bd2807b 0xd9c362813f0bfa)) (q (w 0x10e03b810b13fa 0x24cc15a82b300f5 0xd2c2698681164e 0x39cc01b89190baa) (w 0x71c02187e303c6 0x54c086836f0a16 0xe4235807d100a 0x246c47a890901a2)))) (q (q (q (w 0x14fc0108901111a 0x244c07a802d0066 0x35c00a80090046 0xc201bc0330a7e) (w 0x3d4235807d0eb6 0x23a401089010222 0x3fa018c023006e 0x1efc0f08465005e)) (q (w 0x135c1a581bf1b36 0x5740b1836f0fc6 0x23d4235807d0232 0xdc4748901111a) (w 0x840188071003e 0x244c01680330922 0x7e00a80090046 0x562005c0090016))) (q (q (w 0xc5c275807304f6 0xc1c48d8a230286 0x21c480822d0616 0x84005801f062e) (w 0x142005c1470012 0x2d4c643833d03e6 0x245a00fc5d50ed2 0xec05740218012)) (q (w 0x7412b400f801e 0x11a401e80cf197e 0xc09d401d8016 0x48c46b400f801e) (w 0x1dc07a811701e2 0x244c00788c50026 0x504045804e8027 0x39c04c802382aa)))))) (q (q (q (q (q (w 0x21c00980030236 0x844628077001e 0x6bc567400f8016 0x7740888109106a) (w 0xb60358ad68027 0x288c0a0855505b9 0x29c0418a110162 0x45c0808137009e)) (q (w 0x1dc0358055010e 0x8429f801301ea 0x3c0b3800b001e 0x5aa007c8c50042) (w 0x402010c009023e 0xbe00488cb007e 0x1440648689004d 0x1dc072812101a6))) (q (q (w 0x246c0058009007e 0x9e00488910c96 0x2cb445b402d805a 0x1eb463680450376) (w 0x1df405c860f05ce 0x2ac00f862d00c6 0x221c03084c50baa 0x3d40018c5101a6)) (q (w 0x2214446809f0b5a 0x7405780770792 0x3c01680150016 0xc4774027804e) (w 0x2c5b685ad0b52 0x1c0ca402d802a 0x84407a8117019a 0x106c5aa400794ca)))) (q (q (q (w 0x3c036815f022e 0x54005808700ee 0xb1400340318012 0x39c33681390182) (w 0x542b2808700ee 0x45c01140078016 0x2c043807701ea 0x1012003c0070047)) (q (w 0x288c05680eb0a6a 0xe245d6808b011a 0x4cc00e804f014e 0x45c051811502aa) (w 0xbc00380f50202 0x2c03b8027010e 0x21432a8070800f 0x24003816b0546))) (q (q (w 0x760178aa8800f 0x9e35c80f51139 0x19240184033802a 0x1fc019806115ae) (w 0x2400e80070a7e 0x20243998034803b 0xac05f801f0fce 0xc0908061120a)) (q (w 0x2244072891b0aee 0x3c15c88f9005e 0x7e00580150012 0x9e00a802700c1) (w 0x19e408f80230699 0x9400f80270b12 0x8e003801d0196 0x6fc3df83791009))))) (q (q (q (q (w 0x2d4c3998b6703fa 0x1f8c480813f0696 0x47c084801311ea 0x8c00a800b0222) (w 0x3c00e801f004e 0x84465400f800e 0x1e0048007001e 0x17c48d400f88ee)) (q (w 0x246a009c009000e 0x247200ec0091552 0xe540718733066e 0x1e0415c854f0a92) (w 0x1e428f8a9f122e 0x41b481450032 0x45c09180db0102 0x2c0048007094e))) (q (q (w 0x246c253805d003a 0x1c00780090026 0x19b404783a88027 0x3c00680610126) (w 0x24cc2678a7c803b 0x2c15c8c310e66 0x8cc056401f800e 0x108435186950b3a)) (q (w 0x95c36486290926 0x3064008808905ce 0x345b58dfb05be 0xa541e58bb5027e) (w 0x2a2008c00f0cda 0x17bc28286b51322 0x443df82eb03a6 0x7433687e304f2)))) (q (q (q (w 0xb7c00f80610126 0x1d8c5da8dfb027e 0xf2c5b582950efe 0x30c448087370e72) (w 0x236444688f50caa 0x2c00689130572 0x8ea008c015001e 0x2014298811d17ea)) (q (w 0x3446c888d0022 0x244a008c00f0026 0x344748011005a 0x23a4252800f0026) (w 0x3c0038013001a 0x37ec17f84a28023 0x16407e805305ce 0x21c46c811709e6))) (q (q (w 0x2c009800d0022 0x23a4252800f002a 0x1c0078013001a 0xa546c380168023) (w 0x8ec14c83cb169e 0x1cf44c88dfb05ce 0x2234007800d0a3a 0x3c009800d0022)) (q (w 0x5e009801102ca 0x56c06d807509d5 0x21ca00ecb09022e 0x7445c802189ae) (w 0x2c2400c89130baa 0x3447a8017029a 0x1c00580110026 0x39f2006c015001e)))))))) (q (q (q (q (w 0x272008c0090006 0x2b402c81ad008e 0x40a280b300f2 0x41400888910246) (w 0x19409080c90d82 0x2400a800b001a 0x77401087e68023 0x6c2ea81050376)) (q (w 0x245c47c80a50242 0x5400480070016 0x3e2008c00d0022 0x7c47f4013802a) (w 0x18432a87ff002f 0xc061801118a2 0x33fc00681210142 0x1eb200dc00d0006))) (q (q (w 0x3cc0ed810f0052 0x8a415c88730f9e 0x6c441888b144e 0x3144030859f0026) (w 0x28408281bb0022 0x1c00681210006 0x6e00a800f0016 0x17545f788731959)) (q (w 0x133c0dd88030572 0x5a00ec0070016 0x34001801d0caa 0x5e006800319fe) (w 0x21cc22b8e6f0f9d 0x289c11482b917de 0x4c00b88831116 0x6ec00d85050a62)))) (q (q (q (w 0x31442cf8061020a 0x3400181210142 0x54007800b0022 0x435380788007) (w 0xc00580c90246 0x4408f8011001a 0x1040124001801a 0x1c000800d0cb2)) (q (w 0x3e00083c88007 0x3444280ef11f1 0x4600a80090006 0x3400080210095) (w 0x1f9a005c0070016 0x175400c800b000a 0x402589171122 0x3c00680030022))) (w 0x30f2000c0070012 0x340328001013e 0xf0006 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h58 h59 h64 h76 h100 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753178 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3976,(R u1 Z6 1),(R u1 Z6 1)⟩,Z920,(R u101 Z1891 101),Z2851⟩,⟨⟨Z261,Z4055,Z261,Z261⟩,(R u85 Z1103 85),Z2150,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z504,Z4151,Z504,Z504⟩,Z1378,Z2379,Z3467⟩,⟨Z708,Z1597,Z2590,Z3830⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3997,(R u1 Z42 1),(R u1 Z42 1)⟩,Z944,(R u101 Z1936 101),(R u121 Z2934 121)⟩,⟨⟨Z333,Z4088,Z333,Z333⟩,(R u85 Z1166 85),(R (R Z2221 u108 108) u123 123),Z3240⟩,⟨(R u76 Z547 76),(R u76 Z1440 76),Z2416,Z3566⟩,⟨Z747,(R u101 (R u65 Z1703 65) 101),Z2648,Z3896⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4015,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1010 u28 28),(R u101 Z1995 101),(R u121 Z2981 121)⟩,⟨⟨(R u1 Z408 1),Z4117,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1230 u96 96) u120 120),(R u101 Z2320 101),(R (R Z3314 u96 96) u120 120)⟩,⟨(R u76 Z602 76),(R u32 Z1504 32),(R u44 Z2436 44),Z3635⟩,⟨Z781,Z1758,(R u100 Z2689 100),Z3916⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4034,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1040,(R u100 Z2050 100),(R (R Z3099 u108 108) u123 123)⟩,⟨⟨Z479,Z4134,Z479,Z479⟩,(R (R Z1314 u28 28) u58 58),Z2361,Z3351⟩,⟨Z650,(R Z1548 u96 96),(R Z2487 u108 108),Z3761⟩,⟨(R u76 Z821 76),(R u100 Z1850 100),Z2778,(R Z3957 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3980,(R u65 Z21 65),(R u65 Z21 65)⟩,Z924,(R u101 Z1896 101),(R Z2856 u120 120)⟩,⟨⟨Z284,Z4060,Z284,Z284⟩,(R u85 Z1107 85),(R Z2165 u108 108),Z3200⟩,⟨⟨Z524,Z4156,Z524,Z524⟩,(R Z1390 u123 123),Z2388,Z3510⟩,⟨Z715,(R Z1601 u96 96),Z2594,Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4001,(R u65 Z64 65),(R u65 Z64 65)⟩,Z969,(R u101 Z1940 101),(R u121 Z2942 121)⟩,⟨⟨(R Z352 u69 69),Z4094,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1170 85),(R u44 Z2229 44),Z3252⟩,⟨Z554,(R (R Z1470 u25 25) u61 61),Z2421,Z3572⟩,⟨Z754,Z1732,Z2654,Z3900⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4020,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1015 u28 28),(R u101 Z1999 101),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨(R u65 Z441 65),Z4122,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1265 121),Z2335,Z3318⟩,⟨(R u76 Z612 76),(R u32 Z1515 32),Z2465,Z3668⟩,⟨(R u32 Z791 32),(R u100 Z1798 100),(R u37 (R u21 Z2716 21) 37),Z3942⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4040,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1060 85),(R u121 Z2093 121),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u76 Z488 76),Z4138,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1335,Z2367,Z3395⟩,⟨(R Z668 u69 69),Z1553,(R (R Z2562 u49 49) u58 58),Z3776⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1857 100),Z2799,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3984,(R u65 Z26 65),(R u65 Z26 65)⟩,Z929,Z1905,(R Z2880 u64 64)⟩,⟨⟨Z291,Z4064,Z291,Z291⟩,(R u85 Z1112 85),Z2170,Z3207⟩,⟨⟨(R Z536 u12 12),Z4161,(R Z536 u12 12),(R Z536 u12 12)⟩,Z1422,Z2392,Z3519⟩,⟨Z721,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2636,Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4006,(R u65 Z68 65),(R u65 Z68 65)⟩,Z980,(R u37 Z1960 37),(R u121 Z2973 121)⟩,⟨⟨Z399,Z4098,Z399,Z399⟩,(R u32 Z1190 32),(R (R Z2299 u41 41) u61 61),(R Z3260 u123 123)⟩,⟨Z558,(R u85 Z1482 85),Z2427,Z3614⟩,⟨Z771,(R u100 Z1750 100),Z2675,Z3905⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4025,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1023,Z2019,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨(R u65 Z449 65),Z4126,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1277 121),Z2342,Z3325⟩,⟨(R (R u76 Z616 76) u108 108),Z1532,Z2475,Z3710⟩,⟨(R u76 Z804 76),Z1808,(R u101 (R u85 Z2746 85) 101),Z3947⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4045,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1065 85),(R u121 Z2106 121),(R u121 Z3138 121)⟩,⟨⟨(R u76 Z496 76),Z4143,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1339,Z2371,Z3424⟩,⟨Z678,(R u32 Z1560 32),Z2568,Z3783⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R u100 Z1866 100) u108 108),Z2811,Z3965⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3991,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z933,(R u37 Z1915 37),(R Z2885 u64 64)⟩,⟨⟨Z308,Z4084,Z308,Z308⟩,(R u85 Z1156 85),Z2214,Z3211⟩,⟨⟨(R u76 Z543 76),Z4165,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1429,Z2412,Z3530⟩,⟨Z735,Z1659,(R Z2644 u123 123),Z3879⟩⟩,⟨⟨⟨Z87,Z4011,Z87,Z87⟩,Z984,(R u101 Z1985 101),(R u121 Z2977 121)⟩,⟨⟨Z403,Z4102,Z403,Z403⟩,(R u32 Z1200 32),(R u101 Z2311 101),Z3293⟩,⟨(R u76 Z594 76),(R u85 Z1493 85),Z2432,Z3618⟩,⟨Z776,(R u100 Z1754 100),Z2682,Z3911⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4030 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1033,(R u100 Z2042 100),Z3052⟩,⟨⟨Z465,Z4130,Z465,Z465⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2353,Z3331⟩,⟨Z621,Z1544,(R Z2482 u108 108),Z3746⟩,⟨(R u76 Z810 76),Z1817,Z2766,Z3952⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4049,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1073 85),(R u44 Z2128 44),Z3158⟩,⟨⟨(R u76 Z500 76),Z4147,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1370,Z2375,Z3456⟩,⟨Z698,Z1591,Z2580,Z3823⟩,⟨Z897,(R (R u100 Z1870 100) u108 108),Z2815,Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3977 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,Z921,(R u101 Z1892 101),(R Z2853 u120 120)⟩,⟨⟨Z262,Z4056,Z262,Z262⟩,(R u85 Z1104 85),Z2152,Z3188⟩,⟨⟨Z505,Z4152,Z505,Z505⟩,Z1381,Z2381,Z3500⟩,⟨Z709,Z1598,Z2591,Z3832⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3998,(R u1 Z43 1),(R u1 Z43 1)⟩,Z945,(R u101 Z1937 101),(R u121 Z2939 121)⟩,⟨⟨Z335,Z4089,Z335,Z335⟩,(R u85 Z1167 85),(R Z2222 u123 123),Z3245⟩,⟨(R u76 Z548 76),(R Z1442 u96 96),Z2417,Z3568⟩,⟨Z748,(R u101 (R u65 Z1704 65) 101),Z2649,Z3897⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4016,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1011 u28 28),(R u101 Z1996 101),(R u121 Z2982 121)⟩,⟨⟨(R u1 Z411 1),Z4119,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1232 u96 96) u120 120),Z2325,(R (R Z3315 u96 96) u120 120)⟩,⟨(R u76 Z603 76),(R u32 Z1511 32),(R u44 Z2446 44),Z3661⟩,⟨(R u32 Z785 32),Z1763,(R u100 Z2693 100),Z3917⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4036,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1041,Z2052,(R Z3100 u123 123)⟩,⟨⟨(R Z480 u12 12),Z4135,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1319,Z2362,Z3372⟩,⟨Z651,(R Z1549 u96 96),(R u121 Z2516 121),Z3762⟩,⟨(R Z827 u96 96),(R u100 Z1851 100),Z2796,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3981,(R u65 Z22 65),(R u65 Z22 65)⟩,Z925,(R u101 Z1898 101),Z2860⟩,⟨⟨Z285,(R Z4061 u120 120),Z285,Z285⟩,(R u85 Z1108 85),(R Z2166 u108 108),Z3204⟩,⟨⟨Z529,Z4157,Z529,Z529⟩,(R Z1391 u123 123),Z2389,Z3512⟩,⟨Z718,(R Z1603 u96 96),Z2626,Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4002,(R u65 Z65 65),(R u65 Z65 65)⟩,Z970,(R u101 Z1941 101),(R u121 Z2943 121)⟩,⟨⟨Z353,(R Z4095 u120 120),Z353,Z353⟩,(R u85 Z1171 85),(R u44 Z2235 44),Z3257⟩,⟨Z555,(R u85 Z1475 85),Z2424,Z3574⟩,⟨Z756,(R Z1734 u36 36),Z2658,Z3901⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4021,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1019,(R u101 Z2000 101),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨(R u65 Z443 65),Z4123,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1268 121),Z2339,Z3319⟩,⟨(R (R u76 Z613 76) u108 108),(R u32 Z1516 32),Z2469,Z3670⟩,⟨Z792,(R u100 Z1799 100),(R u101 (R u85 Z2736 85) 101),Z3943⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4041,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u85 Z1061 85),(R u121 Z2096 121),(R Z3104 u108 108)⟩,⟨⟨(R u76 Z489 76),Z4139,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1336,Z2368,Z3397⟩,⟨(R Z669 u69 69),(R u32 Z1556 32),(R (R Z2563 u49 49) u58 58),Z3778⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1860 100),(R Z2802 u120 120),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3985,(R u65 Z27 65),(R u65 Z27 65)⟩,Z930,(R u37 Z1907 37),(R Z2881 u64 64)⟩,⟨⟨Z293,Z4081,Z293,Z293⟩,Z1128,Z2207,Z3208⟩,⟨⟨(R u76 Z539 76),(R Z4162 u120 120),(R u76 Z539 76),(R u76 Z539 76)⟩,(R u76 Z1423 76),Z2405,Z3521⟩,⟨Z722,(R (R u32 Z1630 32) u64 64),Z2639,Z3876⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4008,(R u65 Z69 65),(R u65 Z69 65)⟩,Z981,(R u37 Z1961 37),(R u121 Z2974 121)⟩,⟨⟨Z400,Z4099,Z400,Z400⟩,(R u32 Z1191 32),(R u101 Z2304 101),(R Z3262 u123 123)⟩,⟨Z564,(R u85 Z1487 85),Z2428,Z3615⟩,⟨Z772,(R u100 Z1751 100),(R u100 Z2676 100),Z3907⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4026,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1025,Z2021,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R u65 Z450 65),Z4127,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1280 121),Z2345,Z3326⟩,⟨(R (R u76 Z617 76) u108 108),Z1533,Z2476,Z3713⟩,⟨Z805,Z1809,Z2753,Z3948⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4046 u120 120),(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1066 85),(R u121 Z2109 121),(R u121 Z3143 121)⟩,⟨⟨(R u76 Z497 76),(R Z4144 u120 120),(R u76 Z497 76),(R u76 Z497 76)⟩,Z1340,Z2372,Z3428⟩,⟨Z688,(R u32 Z1561 32),Z2573,Z3810⟩,⟨Z883,(R u100 Z1867 100),Z2812,Z3967⟩⟩⟩,⟨⟨⟨⟨Z35,Z3992,Z35,Z35⟩,Z934,(R u101 Z1932 101),(R u121 Z2931 121)⟩,⟨⟨Z320,Z4085,Z320,Z320⟩,(R u85 Z1157 85),(R (R Z2217 u108 108) u123 123),Z3231⟩,⟨⟨(R u76 Z544 76),Z4166,(R u76 Z544 76),(R u76 Z544 76)⟩,(R u76 Z1430 76),Z2413,Z3540⟩,⟨Z737,(R u37 (R u1 Z1666 1) 37),(R Z2645 u123 123),Z3880⟩⟩,⟨⟨⟨Z88,Z4012,Z88,Z88⟩,Z985,(R u101 Z1986 101),(R u121 Z2978 121)⟩,⟨⟨Z404,Z4114,Z404,Z404⟩,Z1201,(R u101 Z2313 101),Z3296⟩,⟨(R u76 Z596 76),Z1496,Z2433,Z3619⟩,⟨Z777,Z1755,(R u100 Z2683 100),Z3913⟩⟩,⟨⟨⟨Z139,Z4031,Z139,Z139⟩,Z1036,(R u100 Z2044 100),Z3089⟩,⟨⟨Z469,Z4131,Z469,Z469⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2356,Z3333⟩,⟨Z622,Z1545,(R Z2483 u108 108),Z3752⟩,⟨(R u76 Z814 76),(R u100 Z1845 100),Z2767,Z3953⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4051,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u85 (R Z1075 u69 69) 85),(R u44 Z2130 44),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u76 Z501 76),Z4148,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1372,Z2376,Z3458⟩,⟨Z700,Z1592,Z2583,Z3826⟩,⟨Z898,(R u37 (R Z1888 u5 5) 37),Z2823,Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3978,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z922,(R u101 Z1894 101),(R Z2854 u120 120)⟩,⟨⟨(R Z270 u5 5),Z4057,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1105 85),Z2161,Z3198⟩,⟨⟨Z510,Z4153,Z510,Z510⟩,Z1384,Z2382,Z3501⟩,⟨Z710,Z1599,Z2592,Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3999,(R u65 Z62 65),(R u65 Z62 65)⟩,Z962,(R u101 Z1938 101),(R u121 Z2940 121)⟩,⟨⟨(R Z349 u69 69),Z4090,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1168 85),(R u44 Z2224 44),Z3246⟩,⟨Z550,Z1447,Z2418,Z3569⟩,⟨Z749,Z1712,Z2651,Z3898⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4017,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1013 u28 28),(R u101 Z1997 101),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨(R u65 Z434 65),(R Z4120 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1233 u96 96) u120 120),Z2329,(R (R Z3316 u96 96) u120 120)⟩,⟨(R u76 Z605 76),(R u32 Z1512 32),(R Z2459 u64 64),Z3665⟩,⟨Z786,(R u100 Z1796 100),(R Z2695 u120 120),Z3940⟩⟩,⟨⟨⟨Z173,Z4037,Z173,Z173⟩,(R u21 Z1045 21),(R u100 Z2055 100),(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R Z481 u12 12),Z4136,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1325,Z2365,Z3375⟩,⟨(R Z665 u69 69),(R Z1550 u96 96),Z2537,Z3763⟩,⟨Z830,(R u100 Z1854 100),Z2797,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3982,(R u65 Z23 65),(R u65 Z23 65)⟩,Z927,(R u101 Z1901 101),Z2871⟩,⟨⟨Z288,Z4062,Z288,Z288⟩,(R u85 Z1109 85),(R Z2167 u108 108),Z3205⟩,⟨⟨Z531,Z4158,Z531,Z531⟩,(R Z1392 u123 123),Z2390,Z3514⟩,⟨Z719,(R u32 (R Z1627 u28 28) 32),Z2627,Z3873⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4003,(R u65 Z66 65),(R u65 Z66 65)⟩,Z971,Z1957,(R u121 Z2944 121)⟩,⟨⟨Z374,(R Z4096 u120 120),Z374,Z374⟩,Z1182,(R u37 Z2278 37),(R Z3258 u123 123)⟩,⟨Z556,(R u85 Z1478 85),Z2425,Z3589⟩,⟨Z760,(R Z1735 u36 36),Z2660,Z3902⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4023,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1020,Z2009,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨(R u65 Z446 65),Z4124,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1271 121),Z2340,Z3321⟩,⟨(R (R u76 Z614 76) u108 108),Z1517,Z2470,Z3680⟩,⟨(R u32 Z793 32),(R u100 Z1800 100),(R u101 (R u85 Z2742 85) 101),Z3944⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4042,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1062 85),(R u121 Z2100 121),(R u121 Z3132 121)⟩,⟨⟨Z492,Z4140,Z492,Z492⟩,Z1337,Z2369,Z3412⟩,⟨(R Z670 u69 69),(R u32 Z1557 32),(R (R Z2565 u49 49) u58 58),Z3780⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1863 100),(R Z2803 u120 120),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3986,(R u65 Z31 65),(R u65 Z31 65)⟩,Z931,(R u37 Z1912 37),(R Z2883 u64 64)⟩,⟨⟨(R Z296 u69 69),Z4082,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1140 21),Z2209,Z3209⟩,⟨⟨(R u76 Z541 76),(R Z4163 u120 120),(R u76 Z541 76),(R u76 Z541 76)⟩,Z1424,Z2409,Z3524⟩,⟨Z723,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2641 u123 123),Z3877⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4009 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,Z982,(R u37 Z1972 37),(R u121 Z2975 121)⟩,⟨⟨Z401,Z4100,Z401,Z401⟩,(R u32 Z1197 32),(R u101 Z2307 101),(R Z3263 u123 123)⟩,⟨(R u76 Z592 76),(R u85 Z1488 85),Z2430,Z3616⟩,⟨Z773,(R u100 Z1752 100),Z2677,Z3908⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4027,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1028,Z2025,(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z455,Z4128,Z455,Z455⟩,Z1282,Z2346,Z3327⟩,⟨Z618,Z1536,Z2477,Z3715⟩,⟨Z807,Z1810,Z2764,Z3950⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4047,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u85 Z1068 85),Z2112,(R u121 Z3144 121)⟩,⟨⟨(R u76 Z498 76),Z4145,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1341,Z2373,Z3452⟩,⟨Z694,(R u32 Z1562 32),Z2574,Z3816⟩,⟨Z894,(R (R u100 Z1868 100) u108 108),Z2813,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3995,(R u1 Z39 1),(R u1 Z39 1)⟩,Z936,(R u101 Z1933 101),(R u121 Z2932 121)⟩,⟨⟨Z331,Z4086,Z331,Z331⟩,(R u85 Z1158 85),(R (R Z2219 u108 108) u123 123),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u76 Z545 76),Z4167,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u76 Z1434 76),Z2414,Z3563⟩,⟨Z740,(R u101 (R u65 Z1692 65) 101),(R Z2646 u123 123),Z3881⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4013,(R u1 Z90 1),(R u1 Z90 1)⟩,Z988,(R u101 Z1987 101),(R u121 Z2979 121)⟩,⟨⟨Z405,Z4115,Z405,Z405⟩,(R u32 Z1202 32),(R u101 Z2316 101),Z3302⟩,⟨(R u76 Z597 76),Z1500,Z2434,Z3620⟩,⟨Z779,Z1756,(R u100 Z2687 100),(R Z3914 u120 120)⟩⟩,⟨⟨⟨Z141,Z4032,Z141,Z141⟩,Z1037,Z2046,Z3091⟩,⟨⟨Z476,Z4132,Z476,Z476⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2358,Z3337⟩,⟨Z645,Z1546,(R Z2484 u108 108),Z3756⟩,⟨(R u76 Z816 76),(R u100 Z1847 100),Z2768,Z3954⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z4052,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u21 Z1079 21),(R u44 Z2132 44),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z502,Z4149,Z502,Z502⟩,Z1373,Z2377,Z3460⟩,⟨Z701,Z1595,Z2588,Z3827⟩,⟨Z899,(R u101 Z1889 101),Z2849,Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3979,(R u65 Z19 65),(R u65 Z19 65)⟩,Z923,(R u101 Z1895 101),(R Z2855 u120 120)⟩,⟨⟨(R Z272 u5 5),Z4058,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1106 85),(R Z2164 u108 108),Z3199⟩,⟨⟨Z512,(R Z4155 u120 120),Z512,Z512⟩,(R Z1389 u123 123),Z2386,Z3509⟩,⟨Z713,(R Z1600 u96 96),Z2593,Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4000,(R u65 Z63 65),(R u65 Z63 65)⟩,Z967,(R u101 Z1939 101),(R u121 Z2941 121)⟩,⟨⟨(R Z350 u69 69),Z4092,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1169 85),(R u44 Z2226 44),Z3247⟩,⟨Z551,(R u21 Z1461 21),Z2420,Z3570⟩,⟨Z751,Z1729,Z2652,Z3899⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4018,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1014 u28 28),(R u101 Z1998 101),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨(R u65 Z437 65),Z4121,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1234 u96 96) u120 120),Z2330,Z3317⟩,⟨(R u76 Z608 76),(R u32 Z1513 32),Z2463,Z3666⟩,⟨(R u32 Z787 32),(R u100 Z1797 100),(R u37 (R u21 Z2710 21) 37),Z3941⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4039,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 (R Z1059 u5 5) 21),(R Z2061 u120 120),(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R u76 Z486 76),(R Z4137 u120 120),(R u76 Z486 76),(R u76 Z486 76)⟩,Z1328,Z2366,Z3378⟩,⟨(R Z666 u69 69),(R Z1552 u96 96),Z2541,Z3764⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1856 100),Z2798,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3983,(R u65 Z25 65),(R u65 Z25 65)⟩,Z928,(R u101 (R Z1904 u69 69) 101),Z2875⟩,⟨⟨Z289,Z4063,Z289,Z289⟩,(R u85 Z1111 85),(R Z2169 u108 108),Z3206⟩,⟨⟨(R Z534 u12 12),Z4159,(R Z534 u12 12),(R Z534 u12 12)⟩,(R Z1393 u123 123),Z2391,Z3515⟩,⟨Z720,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2630,Z3874⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4004,(R u65 Z67 65),(R u65 Z67 65)⟩,Z972,Z1958,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z379,Z4097,Z379,Z379⟩,Z1189,(R u37 Z2285 37),(R Z3259 u123 123)⟩,⟨Z557,(R u85 Z1481 85),Z2426,Z3591⟩,⟨Z770,(R u100 Z1749 100),Z2665,Z3904⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4024,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1021,Z2011,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨(R u65 Z447 65),Z4125,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1274 121),Z2341,Z3322⟩,⟨(R (R u76 Z615 76) u108 108),Z1519,Z2471,Z3708⟩,⟨(R u32 Z797 32),(R u100 Z1801 100),(R u101 (R u85 Z2745 85) 101),Z3945⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4043,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1064 85),(R u121 Z2102 121),(R u121 Z3137 121)⟩,⟨⟨Z495,Z4141,Z495,Z495⟩,Z1338,Z2370,Z3415⟩,⟨Z671,(R u32 Z1559 32),(R Z2567 u58 58),Z3782⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R u100 Z1865 100) u108 108),Z2806,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3990,(R u65 Z32 65),(R u65 Z32 65)⟩,Z932,(R u37 Z1913 37),(R Z2884 u64 64)⟩,⟨⟨(R Z298 u69 69),Z4083,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1154,Z2211,Z3210⟩,⟨⟨(R u76 Z542 76),(R Z4164 u120 120),(R u76 Z542 76),(R u76 Z542 76)⟩,(R u76 Z1428 76),Z2411,Z3525⟩,⟨Z724,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z2642 u123 123),Z3878⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4010 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,Z983,Z1983,(R u121 Z2976 121)⟩,⟨⟨Z402,Z4101,Z402,Z402⟩,(R u32 Z1199 32),(R u101 Z2310 101),Z3291⟩,⟨(R u76 Z593 76),(R u85 Z1490 85),Z2431,Z3617⟩,⟨Z775,(R u100 Z1753 100),(R u100 Z2681 100),Z3909⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4029,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1029,Z2031,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z459,(R Z4129 u120 120),Z459,Z459⟩,Z1288,Z2348,Z3328⟩,⟨Z619,Z1543,Z2481,Z3733⟩,⟨(R u76 Z808 76),Z1811,Z2765,Z3951⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4048,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1069 85),Z2117,Z3155⟩,⟨⟨(R u76 Z499 76),Z4146,(R u76 Z499 76),(R u76 Z499 76)⟩,(R (R Z1362 u25 25) u28 28),Z2374,Z3454⟩,⟨Z697,(R u32 Z1563 32),Z2579,Z3817⟩,⟨Z896,(R (R u100 Z1869 100) u108 108),Z2814,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3996,(R u1 Z41 1),(R u1 Z41 1)⟩,Z941,(R u101 Z1934 101),(R u121 Z2933 121)⟩,⟨⟨Z332,Z4087,Z332,Z332⟩,(R u85 Z1159 85),(R (R Z2220 u108 108) u123 123),Z3239⟩,⟨(R u76 Z546 76),(R u76 Z1436 76),Z2415,Z3564⟩,⟨Z742,(R u101 (R u65 Z1698 65) 101),Z2647,Z3886⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4014,(R u1 Z91 1),(R u1 Z91 1)⟩,Z989,(R u101 Z1988 101),(R u121 Z2980 121)⟩,⟨⟨Z406,Z4116,Z406,Z406⟩,Z1220,(R u101 Z2317 101),(R (R Z3312 u96 96) u120 120)⟩,⟨(R u76 Z599 76),(R u32 Z1501 32),Z2435,Z3632⟩,⟨(R u32 Z780 32),Z1757,Z2688,Z3915⟩⟩,⟨⟨⟨Z147,Z4033,Z147,Z147⟩,Z1039,(R u100 Z2048 100),Z3096⟩,⟨⟨Z478,Z4133,Z478,Z478⟩,(R (R Z1313 u25 25) u58 58),Z2359,Z3339⟩,⟨Z648,(R Z1547 u96 96),(R Z2486 u108 108),Z3759⟩,⟨Z818,(R u100 Z1848 100),Z2776,Z3956⟩⟩,⟨⟨⟨Z247,Z4054,Z247,Z247⟩,Z1102,(R (R Z2142 u41 41) u58 58),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z503,(R Z4150 u120 120),Z503,Z503⟩,Z1375,Z2378,Z3462⟩,⟨Z707,Z1596,Z2589,Z3829⟩,⟨Z901,(R u101 Z1890 101),Z2850,Z3974⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
