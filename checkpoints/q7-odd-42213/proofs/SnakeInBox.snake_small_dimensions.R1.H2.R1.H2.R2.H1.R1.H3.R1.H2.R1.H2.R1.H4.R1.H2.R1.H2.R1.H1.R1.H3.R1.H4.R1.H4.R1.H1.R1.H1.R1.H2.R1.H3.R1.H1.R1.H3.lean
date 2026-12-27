import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 15503843527) (lf 14020088509751603462204) (lf 9518817198302440767492)) (node (lf 85837127663781805736230924) (lf 1108007568553951382) (lf 3522881) (lf 85837127663781805736230924)) (node (lf 15906218149) (lf 12986944728738600517664) (lf 12080930868) (lf 15906218149)) (node (lf 106115557187741) (lf 958515) (lf 139652339056726) (lf 106115557187741))) (node (node (lf 13825851535) (lf 7315628109) (lf 9445881521099733975230) (lf 13825851535)) (node (lf 18144022470673) (lf 1810525) (lf 3539297) (lf 18144022470673)) (node (lf 3691421747) (lf 1108012517094375590) (lf 14227767336) (lf 3691421747)) (node (lf 35738356211743) (lf 2056419) (lf 16913358972) (lf 35738356211743))) (node (node (lf 117110136283283) (lf 62128917192721) (lf 3187075) (lf 117110136283283)) (node (lf 1008911880453079196) (lf 139103322218701) (lf 3441023) (lf 1008911880453079196)) (node (lf 93696104730989123407855654) (lf 68727060930637) (lf 123157516910646) (lf 93696104730989123407855654)) (node (lf 140200551866527) (lf 7852564533) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 118209782145171) (lf 1744981) (lf 3244331) (lf 118209782145171)) (node (lf 385069) (lf 140202833862875) (lf 123155772080156) (lf 385069)) (node (lf 35737953542185) (lf 132507192058063) (lf 15436636262) (lf 35737953542185)) (node (lf 141300197728433) (lf 16577650871) (lf 141300197728433) (lf 141300197728433)))) (node (node (node (lf 2483200005) (lf 1712327) (lf 9445872513900345131196) (lf 2483200005)) (node (lf 6936696433977169445004) (lf 53332287348821) (lf 3244363) (lf 6936696433977169445004)) (node (lf 11879702695) (lf 123710025212065) (lf 14362632278) (lf 11879702695)) (node (lf 106115557138605) (lf 1007699) (lf 139653010145376) (lf 106115557138605))) (node (node (lf 10403094675) (lf 13758931085) (lf 141304359002353) (lf 10403094675)) (node (lf 53328528793617) (lf 53332555767837) (lf 3252619) (lf 53328528793617)) (node (lf 12550856883) (lf 925799) (lf 15435874344) (lf 12550856883)) (node (lf 69823216672799) (lf 1859763) (lf 69823216672799) (lf 69823216672799))) (node (node (lf 117110136348821) (lf 15101206733) (lf 3326211) (lf 117110136348821)) (node (lf 1466531) (lf 139103053717661) (lf 327696) (lf 1466531)) (node (lf 135802505322647) (lf 139104396091597) (lf 131953610063926) (lf 135802505322647)) (node (lf 9371810785588751483038) (lf 16443416757) (lf 9371810785588751483038) (lf 9371810785588751483038))) (node (node (lf 1319063) (lf 102762974708232082422267924) (lf 3424565) (lf 1319063)) (node (lf 1925293) (lf 123710025162911) (lf 139648446742556) (lf 1925293)) (node (lf 11511056563710617616424) (lf 132507191861423) (lf 117661971955796) (lf 11511056563710617616424)) (node (lf 1153027620231053472) (lf 8389615707) (lf 1153027620231053472) (lf 1153027620231053472)))) (node (node (node (lf 4764917767) (lf 1679555) (lf 2089087) (lf 4764917767)) (node (lf 1302559) (lf 6376104027) (lf 3490133) (lf 1302559)) (node (lf 11745419407) (lf 1153045214564843680) (lf 15436374118) (lf 11745419407)) (node (lf 139101174472877) (lf 2056437) (lf 16107044964) (lf 139101174472877))) (node (node (lf 29139004465171) (lf 14027448519) (lf 141304358904001) (lf 29139004465171)) (node (lf 10805829789) (lf 68725718491165) (lf 3375485) (lf 10805829789)) (node (lf 93091568025198314593337364) (lf 925737) (lf 16912449576) (lf 93091568025198314593337364)) (node (lf 140200686117051) (lf 1024117) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 30238650327047) (lf 1728595) (lf 3514795) (lf 30238650327047)) (node (lf 11544076450) (lf 9298154428528259072156) (lf 86871887822876) (lf 11544076450)) (node (lf 1107989974220161174) (lf 1135037413930401964) (lf 126456722931776) (lf 1107989974220161174)) (node (lf 11806208975238779502624) (lf 8523800663) (lf 11806208975238779502624) (lf 11806208975238779502624))) (node (node (lf 87421711769747) (lf 1098995421161226388) (lf 3424567) (lf 87421711769747)) (node (lf 1053944579064430754) (lf 140202699612375) (lf 105563719991326) (lf 1053944579064430754)) (node (lf 1548349) (lf 1974385) (lf 15772319828) (lf 1548349)) (node (lf 1630403) (lf 16980598971) (lf 1630403) (lf 1630403)))) (node (node (node (lf 25840603766799) (lf 1794255) (lf 14093884496544365527102) (lf 25840603766799)) (node (lf 105014166282395) (lf 16846151899) (lf 3391835) (lf 105014166282395)) (node (lf 35737416622121) (lf 131407143297191) (lf 12214255656) (lf 35737416622121)) (node (lf 139100905971869) (lf 2056439) (lf 138553901154406) (lf 139100905971869))) (node (node (lf 10537312403) (lf 16040845519) (lf 141304224555201) (lf 10537312403)) (node (lf 123708011454623) (lf 121510733455517) (lf 3539325) (lf 123708011454623)) (node (lf 1098977826827436180) (lf 1941739) (lf 131953475846196) (lf 1098977826827436180)) (node (lf 106115691307167) (lf 8389566565) (lf 106115691307167) (lf 106115691307167))) (node (node (lf 14429642899) (lf 14698586323) (lf 3522847) (lf 14429642899)) (node (lf 126455515504802) (lf 53332690001951) (lf 100066027552796) (lf 126455515504802)) (node (lf 3825655861) (lf 69826438291535) (lf 15033983072) (lf 3825655861)) (node (lf 141300197744829) (lf 17114783959) (lf 141300197744829) (lf 141300197744829))) (node (node (lf 981886983952629915) (lf 103367511432038939215151126) (lf 3178813) (lf 981886983952629915)) (node (lf 11879686309) (lf 140202699514015) (lf 10604019742) (lf 11879686309)) (node (lf 68723570810925) (lf 1153054011731607728) (lf 14362116182) (lf 68723570810925)) (node (lf 55531042021381) (lf 2072701) (lf 55531042021381) (lf 55531042021381))))) (node (node (node (node (lf 1335443) (lf 15503909063) (lf 141304224522429) (lf 1335443)) (node (lf 88521223397525) (lf 1108003719927611542) (lf 3547567) (lf 88521223397525)) (node (lf 12684992653) (lf 12986944728738600452128) (lf 12215148598) (lf 12684992653)) (node (lf 139101174472891) (lf 1007735) (lf 15033204832) (lf 139101174472891))) (node (node (lf 1204243) (lf 15906513101) (lf 9445881521099197104318) (lf 1204243)) (node (lf 35736342749213) (lf 68725718605909) (lf 3309933) (lf 35736342749213)) (node (lf 12282405043) (lf 1108016365720617126) (lf 14362001448) (lf 12282405043)) (node (lf 69823350956087) (lf 2056403) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 12147990677) (lf 15101206735) (lf 3227907) (lf 12147990677)) (node (lf 303139) (lf 139103322218653) (lf 3539327) (lf 303139)) (node (lf 93696104730989123407855638) (lf 68727060930605) (lf 12214632502) (lf 93696104730989123407855638)) (node (lf 140200551833775) (lf 7852433461) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 963870386419851410) (lf 51133264076821) (lf 3309867) (lf 963870386419851410)) (node (lf 10994736881380318609442) (lf 123710025195679) (lf 10469802012) (lf 10994736881380318609442)) (node (lf 4362543157) (lf 132507192058031) (lf 1925315) (lf 4362543157)) (node (lf 869299194305052832) (lf 64878971387960) (lf 869299194305052832) (lf 869299194305052832)))) (node (node (node (lf 4630683653) (lf 13960265924) (lf 9445872513900345000124) (lf 4630683653)) (node (lf 8117288054694580748428) (lf 5973401685) (lf 3293515) (lf 8117288054694580748428)) (node (lf 12819243183) (lf 1153045214564942032) (lf 15033720928) (lf 12819243183)) (node (lf 106115557138589) (lf 1007667) (lf 15435874404) (lf 106115557138589))) (node (node (lf 10403111059) (lf 15906611405) (lf 141304359002337) (lf 10403111059)) (node (lf 53330676293663) (lf 68725987057693) (lf 3449251) (lf 53330676293663)) (node (lf 12282388627) (lf 843817) (lf 876584) (lf 12282388627)) (node (lf 96111964126363120197550110) (lf 1728691) (lf 96111964126363120197550110) (lf 96111964126363120197550110))) (node (node (lf 954862087519248530) (lf 16174948557) (lf 3350935) (lf 954862087519248530)) (node (lf 1859747) (lf 8265136760400524181660) (lf 15033171984) (lf 1859747)) (node (lf 135801968320663) (lf 139104396091565) (lf 138550679928886) (lf 135801968320663)) (node (lf 1581121) (lf 1040503) (lf 1581121) (lf 1581121))) (node (node (lf 1319061) (lf 1098999269653364932) (lf 3506485) (lf 1319061)) (node (lf 1532079) (lf 140202833862863) (lf 10940039198) (lf 1532079)) (node (lf 4228358203) (lf 140203773452495) (lf 123159530176596) (lf 4228358203)) (node (lf 1153027620096835744) (lf 8389615675) (lf 1153027620096835744) (lf 1153027620096835744)))) (node (node (node (lf 24740957921293) (lf 1794253) (lf 14093884496544902529118) (lf 24740957921293)) (node (lf 86441664369572614550798358) (lf 104576584825608357357961242) (lf 3359063) (lf 86441664369572614550798358)) (node (lf 16040452263) (lf 1153045214430625952) (lf 1925283) (lf 16040452263)) (node (lf 139101174472861) (lf 2007267) (lf 16912449636) (lf 139101174472861))) (node (node (lf 46732801122323) (lf 14966989007) (lf 141304358772929) (lf 46732801122323)) (node (lf 123705863954589) (lf 123709890978005) (lf 3391869) (lf 123705863954589)) (node (lf 846776247694688404) (lf 893035) (lf 17046683688) (lf 846776247694688404)) (node (lf 106115691372719) (lf 958565) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 47832447049751) (lf 5839167571) (lf 3547567) (lf 47832447049751)) (node (lf 1368103) (lf 9298167940976408625308) (lf 10940022812) (lf 1368103)) (node (lf 1107986125593821334) (lf 1957999) (lf 131954281152576) (lf 1107986125593821334)) (node (lf 11806208975238511067168) (lf 8523800631) (lf 11806208975238511067168) (lf 11806208975238511067168))) (node (node (lf 120407194837147) (lf 1098999269653250196) (lf 3506487) (lf 120407194837147)) (node (lf 1417261) (lf 140202699612319) (lf 13087522846) (lf 1417261)) (node (lf 68723839311931) (lf 1153054011731837136) (lf 131955623329876) (lf 68723839311931)) (node (lf 1728707) (lf 17114816731) (lf 1728707) (lf 1728707)))) (node (node (node (lf 43432789811215) (lf 1925327) (lf 14093884494345342271550) (lf 43432789811215)) (node (lf 7010483411371519295630) (lf 14967070875) (lf 3318163) (lf 7010483411371519295630)) (node (lf 35737416572945) (lf 1108016365720846534) (lf 12885426216) (lf 35737416572945)) (node (lf 9298023808194401697964) (lf 2023651) (lf 139653412798566) (lf 9298023808194401697964))) (node (node (lf 12147925139) (lf 14966972559) (lf 141303419248833) (lf 12147925139)) (node (lf 12953329821) (lf 123709890928845) (lf 3359103) (lf 12953329821)) (node (lf 9002857884217955877012) (lf 1958123) (lf 105565330604086) (lf 9002857884217955877012)) (node (lf 140200686117039) (lf 8389566549) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 12282224791) (lf 14295916691) (lf 3309861) (lf 12282224791)) (node (lf 26940786663461) (lf 69825498701855) (lf 105563585773596) (lf 26940786663461)) (node (lf 35737953558569) (lf 69826438291503) (lf 819267) (lf 35737953558569)) (node (lf 106115691323553) (lf 17114783927) (lf 106115691323553) (lf 106115691323553))) (node (node (lf 981886983952621714) (lf 118211661586583) (lf 3211583) (lf 981886983952621714)) (node (lf 15906250925) (lf 9371954918371161129118) (lf 139648580960286) (lf 15906250925)) (node (lf 68723570810909) (lf 1153054011597390000) (lf 126458199326806) (lf 68723570810909)) (node (lf 14295867589) (lf 14020088513050675347548) (lf 14295867589) (lf 14295867589))))) (node (node (node (node (lf 1597587) (lf 127008023109831) (lf 139104127525053) (lf 1597587)) (node (lf 103914654638235) (lf 1108007568553853078) (lf 3342663) (lf 103914654638235)) (node (lf 15906349229) (lf 12986944727638820388896) (lf 1597603) (lf 15906349229)) (node (lf 103916399665309) (lf 974931) (lf 126458870415456) (lf 103916399665309))) (node (node (lf 1543675923) (lf 14832738501) (lf 9445881518900173848766) (lf 1543675923)) (node (lf 53328528793629) (lf 68725718605853) (lf 3211631) (lf 53328528793629)) (node (lf 12550840499) (lf 9076870067985174806694) (lf 15033172008) (lf 12550840499)) (node (lf 69823350956063) (lf 2056371) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 14295474325) (lf 16174948559) (lf 3252619) (lf 14295474325)) (node (lf 1351843) (lf 139103053717709) (lf 10469212176) (lf 1351843)) (node (lf 105015642742935) (lf 68726792429645) (lf 126456051843126) (lf 105015642742935)) (node (lf 140200551833759) (lf 16980549845) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 10805764245) (lf 102762974726248130400632900) (lf 3326251) (lf 10805764245)) (node (lf 1433773) (lf 123710025162959) (lf 126454307012636) (lf 1433773)) (node (lf 3825639465) (lf 140203907735759) (lf 16107724912) (lf 3825639465)) (node (lf 1153027620231151792) (lf 2056315) (lf 1153027620231151792) (lf 1153027620231151792)))) (node (node (node (lf 1543626759) (lf 12175328519692063703106) (lf 9445872513899808129212) (lf 1543626759)) (node (lf 8117414157133615939732) (lf 6510288983) (lf 3391829) (lf 8117414157133615939732)) (node (lf 16040468655) (lf 1013431976714698912) (lf 819235) (lf 16040468655)) (node (lf 139101174472885) (lf 679987) (lf 876644) (lf 139101174472885))) (node (node (lf 7748434236364146507923) (lf 7449731143) (lf 141304359002305) (lf 7748434236364146507923)) (node (lf 53328528777233) (lf 68725718556749) (lf 3187075) (lf 53328528777233)) (node (lf 1482805) (lf 925797) (lf 1925160) (lf 1482805)) (node (lf 106115691405495) (lf 9224480056518695862450) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 1237015) (lf 132506252353741) (lf 3416479) (lf 1237015)) (node (lf 55528894308389) (lf 9298167940976811344028) (lf 819216) (lf 55528894308389)) (node (lf 855784546461073558) (lf 132507057627309) (lf 139650191573046) (lf 855784546461073558)) (node (lf 11806208975238779568176) (lf 974935) (lf 11806208975238779568176) (lf 11806208975238779568176))) (node (node (lf 10738647188) (lf 990909030104334484) (lf 3522869) (lf 10738647188)) (node (lf 1925295) (lf 123710025097375) (lf 10603528222) (lf 1925295)) (node (lf 12819341499) (lf 140203773452463) (lf 14227898452) (lf 12819341499)) (node (lf 581699) (lf 17114833147) (lf 581699) (lf 581699)))) (node (node (node (lf 42333143965709) (lf 1925325) (lf 14093884496544902529086) (lf 42333143965709)) (node (lf 86441664369572614550798350) (lf 14967087323) (lf 3424599) (lf 86441664369572614550798350)) (node (lf 16040583343) (lf 7315693637) (lf 16107462768) (lf 16040583343)) (node (lf 103915996946589) (lf 2007251) (lf 17046683748) (lf 103915996946589))) (node (node (lf 46732801187861) (lf 14966972615) (lf 141304224686305) (lf 46732801187861)) (node (lf 12953329823) (lf 139103322218715) (lf 3416479) (lf 12953329823)) (node (lf 1098981675319574692) (lf 909419) (lf 116560312827956) (lf 1098981675319574692)) (node (lf 106115691372703) (lf 958549) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 10671546515) (lf 6107603027) (lf 3178773) (lf 10671546515)) (node (lf 127005875364007) (lf 1826911) (lf 10469310492) (lf 127005875364007)) (node (lf 1107989974220062870) (lf 69826572574799) (lf 14228676692) (lf 1107989974220062870)) (node (lf 106115691421873) (lf 7986667575) (lf 106115691421873) (lf 106115691421873))) (node (node (lf 120407194820755) (lf 1761367) (lf 3522871) (lf 120407194820755)) (node (lf 7315234853) (lf 140202699579599) (lf 117658348077086) (lf 7315234853)) (node (lf 68723839311925) (lf 1153054011731837104) (lf 138552693194836) (lf 68723839311925)) (node (lf 1859779) (lf 17114816699) (lf 1859779) (lf 1859779)))) (node (node (node (lf 113811198828687) (lf 1794243) (lf 9445881521099734106334) (lf 113811198828687)) (node (lf 8191210140627843104918) (lf 14698569883) (lf 3375457) (lf 8191210140627843104918)) (node (lf 132504104607919) (lf 1108016365720846502) (lf 548904) (lf 132504104607919)) (node (lf 9298010295745849426076) (lf 2023635) (lf 16108052592) (lf 9298010295745849426076))) (node (node (lf 14295408787) (lf 8781650092566125265038) (lf 1157564759124345024) (lf 14295408787)) (node (lf 15100813469) (lf 139103322218709) (lf 3383707) (lf 15100813469)) (node (lf 1098981675319459988) (lf 2056427) (lf 13087719478) (lf 1098981675319459988)) (node (lf 105015911309471) (lf 8389566517) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 14429708439) (lf 14698602707) (lf 3162411) (lf 14429708439)) (node (lf 2751782949) (lf 69825364418591) (lf 13087506460) (lf 2751782949)) (node (lf 4362543159) (lf 110620845065368920025317422) (lf 1597540) (lf 4362543159)) (node (lf 141300197744801) (lf 16577781975) (lf 141300197744801) (lf 141300197744801))) (node (node (lf 1286173) (lf 1108007568553951430) (lf 3375425) (lf 1286173)) (node (lf 12684992677) (lf 9371950412022486253726) (lf 327715) (lf 12684992677)) (node (lf 95507501207548606221221916) (lf 1007733) (lf 15772336214) (lf 95507501207548606221221916)) (node (lf 12027736546106338197510) (lf 14020088513050675347516) (lf 12027736546106338197510) (lf 12027736546106338197510))))) (node (node (node (node (lf 13020446866) (lf 1035945575865442498) (lf 9445872513900345131228) (lf 13020446866)) (node (lf 121506840682645) (lf 9076798001593970114710) (lf 3195211) (lf 121506840682645)) (node (lf 7449600047) (lf 141302345490653) (lf 14228414548) (lf 7449600047)) (node (lf 139100906021045) (lf 974899) (lf 131956428636256) (lf 139100906021045))) (node (node (lf 10134659219) (lf 15906480325) (lf 9408965512754617893054) (lf 10134659219)) (node (lf 35736342749201) (lf 68725987057749) (lf 3342703) (lf 35736342749201)) (node (lf 12148170899) (lf 843877) (lf 819240) (lf 12148170899)) (node (lf 69823216705567) (lf 1859795) (lf 69823216705567) (lf 69823216705567))) (node (node (lf 14295670933) (lf 132506252353743) (lf 3293443) (lf 14295670933)) (node (lf 1368227) (lf 121510330736797) (lf 10603446288) (lf 1368227)) (node (lf 135802505322663) (lf 110016382146554406048989228) (lf 15772074038) (lf 135802505322663)) (node (lf 140200551768223) (lf 16980549813) (lf 140200551768223) (lf 140200551768223))) (node (node (lf 1237141) (lf 102762974726248130400632852) (lf 3391797) (lf 1237141)) (node (lf 1532077) (lf 140202833862871) (lf 138548935098396) (lf 1532077)) (node (lf 4362543145) (lf 140203907735727) (lf 16913031292) (lf 4362543145)) (node (lf 1153027620231151776) (lf 8523849851) (lf 1153027620231151776) (lf 1153027620231151776)))) (node (node (node (lf 2617434119) (lf 1695949) (lf 9445872510601273245884) (lf 2617434119)) (node (lf 8117414157133615890572) (lf 6510288981) (lf 3424597) (lf 8117414157133615890572)) (node (lf 12819226791) (lf 1153045214564941984) (lf 1335396) (lf 12819226791)) (node (lf 106115557073053) (lf 2023669) (lf 1925220) (lf 106115557073053))) (node (node (lf 1220629) (lf 7449862223) (lf 141304358904033) (lf 1220629)) (node (lf 53330676293661) (lf 68725718556701) (lf 3219847) (lf 53330676293661)) (node (lf 93091568025198314593337380) (lf 827433) (lf 16107044904) (lf 93091568025198314593337380)) (node (lf 106115691405471) (lf 2007157) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 30238650327059) (lf 16175079633) (lf 3449251) (lf 30238650327059)) (node (lf 88255274378863047984037892) (lf 9298167940976811278492) (lf 15435874320) (lf 88255274378863047984037892)) (node (lf 1107989974220161190) (lf 1080994218401956012) (lf 12885721152) (lf 1107989974220161190)) (node (lf 11806208975238779568160) (lf 974903) (lf 11806208975238779568160) (lf 11806208975238779568160))) (node (node (lf 1269787) (lf 1098999269653364884) (lf 3359031) (lf 1269787)) (node (lf 1532067) (lf 140202833862815) (lf 100066161770526) (lf 1532067)) (node (lf 12685107355) (lf 9372022478413690945710) (lf 126458065109076) (lf 12685107355)) (node (lf 1614019) (lf 16980599003) (lf 1614019) (lf 1614019)))) (node (node (node (lf 13691617421) (lf 1695939) (lf 14093884496544902398014) (lf 13691617421)) (node (lf 88521357615255) (lf 14832853147) (lf 3490135) (lf 88521357615255)) (node (lf 1450033) (lf 1892455) (lf 12080021544) (lf 1450033)) (node (lf 139100905971885) (lf 2007219) (lf 131956831289446) (lf 139100905971885))) (node (node (lf 10182981046450943836164) (lf 16040714439) (lf 141304224686273) (lf 10182981046450943836164)) (node (lf 15100813471) (lf 139103053766869) (lf 3441021) (lf 15100813471)) (node (lf 1098981675319574676) (lf 1007723) (lf 12080414772) (lf 1098981675319574676)) (node (lf 140200686117047) (lf 958517) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 12282159251) (lf 14430150867) (lf 3522845) (lf 12282159251)) (node (lf 100067236438178) (lf 69825498701911) (lf 98966515908636) (lf 100067236438178)) (node (lf 35737953558581) (lf 69826572574767) (lf 14362894422) (lf 35737953558581)) (node (lf 106115691421857) (lf 17114783975) (lf 106115691421857) (lf 106115691421857))) (node (node (lf 837756402579759250) (lf 103367511432038939215151174) (lf 3227961) (lf 837756402579759250)) (node (lf 7315365933) (lf 140202699579551) (lf 123155906297886) (lf 7315365933)) (node (lf 68723839311901) (lf 1085498367919390896) (lf 123159664394326) (lf 68723839311901)) (node (lf 55531042086981) (lf 9372081034554964132026) (lf 55531042086981) (lf 55531042086981)))) (node (node (node (lf 11678236815) (lf 1053962173398220994) (lf 9445881521099734106302) (lf 11678236815)) (node (lf 1318945) (lf 9224371956933029675162) (lf 3408225) (lf 1318945)) (node (lf 132504104607917) (lf 1071983720075411622) (lf 1597480) (lf 132504104607917)) (node (lf 1564735) (lf 2023603) (lf 16912449643) (lf 1564735))) (node (node (lf 117108525670547) (lf 1712209) (lf 3162371) (lf 117108525670547)) (node (lf 15101075617) (lf 123709890928797) (lf 3408255) (lf 15101075617)) (node (lf 1499191) (lf 1941613) (lf 117659958689846) (lf 1499191)) (node (lf 140200551866551) (lf 7852564565) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 14429905047) (lf 14430134419) (lf 3195179) (lf 14429905047)) (node (lf 3288670247) (lf 123710025195735) (lf 116558702215196) (lf 3288670247)) (node (lf 3825655849) (lf 140203907735783) (lf 15435874371) (lf 3825655849)) (node (lf 106115557105825) (lf 16577781943) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 33537051025429) (lf 999917328870719638) (lf 3408193) (lf 33537051025429)) (node (lf 11611185293) (lf 1843297) (lf 1335336) (lf 11611185293)) (node (lf 106115557187765) (lf 958547) (lf 131955757547606) (lf 106115557187765)) (node (lf 14430101703) (lf 14020088513050675216444) (lf 14430101703) (lf 14430101703))))))
set_option maxRecDepth 65536 in
private def p2749055 : Prog := (q (q (q (q (q (q (q (q (q (w 0x168e05181a1039d 0x16960b3815d0a31 0x15aa2d3c3b507c5 0x15da2d4c569051a) (w 0x15de2d4828f0516 0x5360a6839f02a9 0x4ce09983970279 0x105a0aac12302a1)) (q (w 0xf4c0d485a987ce 0x16b612982788b57 0x16be07e80ff0111 0x16c61fd838904c9) (w 0x6c60d881bb01e1 0x16ce1c28389082d 0x103200bc229002d 0x9f2114c40f0722))) (q (q (w 0x124a206c3d905ea 0x12f4237440f897a 0x16d616d85aa88df 0x127c2dbc4b50965) (w 0x16ee18083fb0b73 0x20e041802900ed 0x11cc20b838b0285 0x125c22784510982)) (q (w 0xe3413c4473892a 0xe541364497870e 0xfb4203426d84e6 0xf641404273878a) (w 0x1a2dfc05d0b7b 0x12f425d45c18076 0xffc20b84b10b87 0x17161f383d105ba)))) (q (q (q (w 0x9fe13f839d0509 0x3c2142c2e503fe 0xf8a0d7c1af0372 0x10b420541b98762) (w 0x11c13745c787da 0x172e25a847e8b93 0x13da243c4af090d 0xc2a2e6c0bf016a)) (q (w 0xfb420545cf849e 0x6341e385c68ba3 0x175625e849c8ba7 0xedc1f145d78976) (w 0xf6c0e281508bb3 0x176e25a848c838b 0xa341f145dd893e 0x124e2ea84928bbf))) (q (q (w 0x172c23345d584ee 0x178e10182828bc3 0xc12247c4ab091d 0x1796246844d093e) (w 0x17222f3c3ed0811 0x68c20b45c98792 0x12f625e847c8bd3 0x11f22f5c0bb09a1)) (q (w 0x11c26f45ed88de 0x7ec13644d789ae 0x17c612783128bdf 0x834231849b0915) (w 0xf1420545f381c6 0x17de1d983e28beb 0x1196071844b08c9 0x5422fcc25704dd))))) (q (q (q (q (w 0xf1c20545fb87b6 0xbdc2df45fd8332 0x10c022853485ef 0x3e407844d789ae) (w 0x119e25a84668a6b 0xf8a2dfc3490451 0x4da2ffc3b702c6 0x6fc07846018332)) (q (w 0x12ee25e84ba837f 0x7c400344bd83a6 0x181614583e28c07 0xba413f4607876a) (w 0xe741d5815285d3 0x182e1f7829e8c13 0x4d2303c3cd0c0d 0xb04185460d8756))) (q (q (w 0x118e23180e28c1f 0xbbe05b82ef0621 0x9e2308c22706e5 0x13cc00346138b66) (w 0xf840a944eb89d6 0x31c064850309e7 0x48c1e386008c2b 0x185e02b80068c03)) (q (w 0x17ba2f6c5ed039d 0xa841ff4619858e 0x43c08481e28c37 0x68c2f681408c3b) (w 0x172c25945ed87a6 0x129230fc1cf0b97 0x121e1ae820d090e 0x125626084ab0929)))) (q (q (q (w 0x11c2252c3ed0839 0x105c0a084c10956 0xeb61fb83ac88e3 0x61e0c3819701e1) (w 0x12cc1ff43f7826e 0x16e41ff44ab889a 0xf4416b82768983 0x506090814084ef)) (q (w 0x175c20b45b982ae 0x112622584488c43 0x4dc0de80fd01e1 0x6f609181550272) (w 0x99a094c12901e1 0x112e1e182a9006a 0x79a311c3e707fd 0x17541804625835a))) (q (q (w 0x189e2f081ce8bab 0xd3410f46298262 0x7c41bc83750462 0x130626083008463) (w 0x18ae1bc80fb06e5 0xd42316c4930601 0x3c2317c3730c56 0x172c1fe463187ea)) (q (w 0x123e24784b68b97 0x12441ff838904cd 0x11ac2278451096e 0x110c000444f88d2) (w 0xeec2274443888a 0xde41118350888b 0x4a40a8444f86ea 0x4d2094c0c701aa)))))) (q (q (q (q (q (w 0x114c23a44518246 0x114e229846c88d3 0x4c21fdc33f07f5 0x11840714445888a) (w 0x11ae244820c88c3 0x3c2236c17f01e1 0xffa0c2c195030a 0x123425982650712)) (q (w 0x3f409b4195889a 0x11361c5841681fb 0x10fe220843f0001 0x107a220c2a90601) (w 0xcf43184475836e 0xb5c31682768913 0x12361f6841e84ef 0x31c06b812307ed))) (q (q (w 0x148c16b853287ef 0xfc038802c8923 0x9ba01fc25b0256 0x179422540718592) (w 0x1112259c2530552 0x11161de817b006a 0x4ba25bc1a10b71 0x29426045b98c4e)) (q (w 0x189e1de817b0bcb 0x66a316c2570501 0x444010419b82de 0x11b60c4846c8043) (w 0x105a222c2af0889 0xdd2318c2dd034a 0x4d2319c3790446 0x3ec20483a501f2)))) (q (q (q (w 0x18d6157826681f7 0x9f231bc2e504f9 0xa0a31cc25d05be 0x18ee1f0806104be) (w 0x18f60f580f90265 0x18fe0c685a108d9 0x6060c0818f01e1 0x39c09280d10269)) (q (w 0xd641ad85f2831f 0x54408780d886b3 0x18261d5860906b7 0xd6e02f835b02a5) (w 0x7a22d5c2dd0b55 0x6cc0c04641823a 0x1892321c1e903d6 0x47c08e80f10302))) (q (q (w 0x92418941818c86 0x6ba321c2c10c4b 0x19160f381eb023e 0xd6c323c05f0c29) (w 0x91c172831086b7 0x5ec15785c48c93 0x193608481e88c97 0x102c327c3a5026d)) (q (w 0x99413482a1005e 0x6cc08f80f084d3 0x19460f381eb035a 0x16b2329c0d5029d) (w 0x6dc0a74495892a 0xcc42b245ad87b6 0x114407c80d08cab 0x196619885488caf))))) (q (q (q (q (w 0x79c21d865702be 0x17020f1c0bf03c6 0x170232ac43b0caa 0x42423686578ac6) (w 0x78c05f865503d2 0x7d410e83ac8cab 0x3b430b83ad83e6 0x185a076c14b0246)) (q (w 0x634076846d0ac6 0x2fc03640ed82fe 0x122419d841e8cb7 0x10cc0f4810908da) (w 0x62405f814b01da 0x10ec32c40ed8cb6 0x151c236810903d2 0x195405f815f01da))) (q (q (w 0x48c06b40ed83c6 0x51406b41e3826e 0x43c06b4145821e 0xce420485a08a8f) (w 0x7ac07c80f1067a 0x3c219ec63f08a2 0x11440f580f90cae 0x1b22d0c0bf03c6)) (q (w 0x168423685630b82 0x94c2bd45a1817e 0xeb42e0463f8ade 0x10e40ec81e30cae) (w 0x6dc0d681470b42 0x43c0a285470246 0x42c29a40ed81da 0xb7424a85aa828f)))) (q (q (q (w 0x51a0ecc3d500a6 0x7ac09b813d024a 0x4f62b08006824b 0x6b41fc84390679) (w 0xcac09e41e38366 0x54c03683df0076 0xeb219ec0bf0246 0xcf430b81490ac6)) (q (w 0x48c2d681ad03c6 0x11c1384149817e 0xf7c195856083c7 0x5240a6814f0c2e) (w 0x6a42e241498246 0xeb62248000867b 0x11260af832f0a85 0x12560d9864d029d))) (q (q (w 0x52229ac61700d9 0x52e224838f0296 0x7ac09981ad028d 0x52c24a846d03ce) (w 0x112409180bf00da 0x11240768148828f 0x185c197855c81db 0xb4417e830e8293)) (q (w 0x7c4108821d0506 0x6d40a48007042e 0x10c01d81e7036e 0xe541fc814708da) (w 0x3b41c784950792 0x51e05f84490246 0x5261c8838f08e9 0x51e0a3832f0b1d))))))) (q (q (q (q (q (q (w 0x52e198832f0b21 0x14d20a3c1470876 0x3b41e385670b82 0x3b605f8449028e) (w 0x7220a3c3d10c61 0xd7c06c416d82da 0xf6c20f814f06ce 0x11d60d285c4843b)) (q (w 0x53a0dfc1c3037d 0xfb40e1841f0226 0x43c0a9449587b6 0x194a087c12302aa) (w 0xcbc2a7453587be 0x3b607681670a8f 0x5b22b0c3df02a9 0x4e20b6c155021e))) (q (q (w 0xb9c2de40fd81fa 0x59c0af853a8ac7 0xabc0bb84748acf 0x120624184808b43) (w 0x5b22dec1090299 0x48c09b810f037a 0x6dc1ed8154837b 0x48c24a81868b83)) (q (w 0x185e244841e892b 0x7a2326c0d10271 0x191a329c0b9035e 0xcbc2874647827e) (w 0x14da076c0ed0cab 0x3b60768165065e 0x195e0c8818301e1 0x19661e180350c69)))) (q (q (q (w 0x3ae07280eb0339 0x43632b810d0919 0x7a20cec3a5083d 0x192a2dec1b30b7a) (w 0x120c22c464b877a 0x196e02d806c88b3 0x1362318c3e70c61 0x12222a5c54b02ee)) (q (w 0x1976212842106ce 0x12f631881a50979 0x716091805b0389 0x197e0c4811f03d5) (w 0x4941d283390811 0x4960c681e7026e 0x108e21183990849 0x51207fc0ff01a1))) (q (q (w 0x31407f4145818e 0xcee19d836e81ff 0x35a0f8c1f1040d 0x31c06c40d7818e) (w 0x81e19c834e81b3 0x34219cc33906a1 0xccc1a340d1818a 0x7b60f681fc868f)) (q (w 0x33a0fec33506b9 0xf240f140c38186 0x78e1e58416819f 0x18d21a7c3d30bd1) (w 0xf4431843518776 0x3ee0cb80fa86bb 0x4a21b7c3d308e5 0x3a4118412987be))))) (q (q (q (q (w 0x3be077818e81d3 0x18220c7c2890965 0xf4c2384231873a 0x11c61558626884b) (w 0xf8a1fbc3c707ed 0x784086447382ce 0x7861e884bc821b 0xd62259c3cb07c5)) (q (w 0x4fc1ad4359866a 0x9a61e3826886b7 0x38a000c4470001 0x117c071444788ba) (w 0x836245820c81c7 0xa4e25a84990525 0x111a22bc48308ad 0x12bc0714447895a))) (q (q (w 0x1176254847681c7 0x832000c49b0001 0x85c003420d8936 0x7ce0f98006842f) (w 0x1a0f7c1ef000d 0x84400341f583ea 0x117e28f80068423 0x1a23bc55d000d)) (q (w 0x159400344838aaa 0x12662ab80068917 0x1a24dc53d000d 0x137400344a98ab2) (w 0x16002821e800f 0x87e2898505043d 0x117a0fac0cb03e9 0x143c23b445f89fe)))) (q (q (q (w 0x120e283848288ef 0x1262245c5150915 0x140c24d44998a12 0x4f6288813c8937) (w 0x1a254c50b0951 0xf1c07d400789a6 0x4a6094814c81f7 0xd6a086c1d50219)) (q (w 0x96c0f941d587c2 0xf1415e835b84de 0x4e407e80d0895b 0x12d602b81ee895f) (w 0x12f60d080530285 0x134e26184690285 0x4840d485ab02b2 0x102a26ec3cd00a6))) (q (q (w 0x140e1038105820a 0x117a282c1bf0bf5 0x6842a64513807a 0xa2c0ec4515834a) (w 0x15b4196857283b3 0xc9c19685968a3f 0x140e28184068a7b 0x15561d883b30b25)) (q (w 0xbac2abc2470615 0x157612d81ee8ab3 0x15961d983b70a6d 0x7a22cbc05708bd) (w 0x43632b810d0376 0x79a0ddc1b303d1 0xd4c20a410d821a 0x42c07780f086a7)))))) (q (q (q (q (q (w 0x3ee0f581e701f6 0x42e09980ff011d 0x3ea210c3ed0841 0x34207dc18d078e) (w 0x102c1d281350202 0x16cc13345e98452 0x127c24e85db0b86 0xfc420545fb8602)) (q (w 0x3e607c80d087e3 0x167a210c42d0841 0xcde199833707fa 0xffa0bec47902f9) (w 0x80c13e43eb87d6 0x48c09b447987ba 0x7940c4865c8b3f 0xfaa304c431036e))) (q (q (w 0x62c273417382e6 0x6342cf43eb831a 0xd7c1bc44e7878e 0xf1c0c685e68c4f) (w 0xf1c0c684508c63 0x19861e485748c6b 0x198e1af82030635 0x11da332c34b01a1)) (q (w 0x95c2f14667800a 0x19861e386608cd3 0xc8a335c3e102a9 0x7ba336c3d906be) (w 0x894167466f818a 0xd2c2f3427184e2 0x179e1e38197059f 0x17461e384290ba1)))) (q (q (q (w 0x7f2338c0050c05 0x35418e41fd894e 0x10a42f344a786c6 0x19d619785788ce7) (w 0x6dc304811f0cb9 0x1262304c43107b6 0xc6a2bec57d000a 0x80c1af8287074e)) (q (w 0x5141d08426850f 0xd7c33682870636 0x19320a2c20307ba 0xf24093804101fa) (w 0x99612a8264850f 0xe0e20d83830831 0x106621881b10cb9 0x47c08e81b10c2d))) (q (q (w 0x1242cf441b8862 0x105a213c3c90316 0xd7c319459f8b86 0x185e218835f0836) (w 0x188a23cc25708f1 0xd2c204461f8c3e 0x1302319c0f1030e 0x197616d864d87ce)) (q (w 0x11422e5c5cb039d 0x47407844518202 0x31409a466d823e 0x179c0d841358192) (w 0x19de33681e48bcf 0x122a338c1ff0ce1 0x50a2cec59d000a 0x180a0a1c47d08de))))) (q (q (q (q (w 0x44c06b46798082 0x8c233dc3210636 0x8c609f827b0c2a 0x9ee18085dd04cd) (w 0x104e18085d70825 0x9ca2ebc3650c5d 0x19da2eec349058a 0xd7c294461581de)) (q (w 0xd140fb85b08cef 0x7de2db85db0772 0xff21a2c3d90cc5 0x84c16643b982ea) (w 0xb6427642cd85a6 0xff6193852685a7 0xb6c29183d90a65 0xff429445b185b2))) (q (q (w 0x146433ec3df0cc7 0x110614784408cff 0x14ba340c2430621 0x195c3288683865a) (w 0x145c0ac85190366 0x149c27f852d01f6 0x1a1e01d845e8d0b 0x145c2cb868980da)) (q (w 0x1a12345c1630b4a 0x1a16345851b0872 0x165c036803908bd 0x754101863a8d1b) (w 0x4ac290864b0a46 0x1354036845f0a26 0x6dc29985970d1a 0x5640b185190a36)))) (q (q (q (w 0x19c344464b833e 0x62431e40678a2e 0x14ca31ec4330362 0x148c290863d03b2) (w 0x19c22f8059050e 0x165c28c85a50a36 0x14c432585170d12 0x13b427f852d0d0a)) (q (w 0x10e41e3812480cf 0x14bc1968526824b 0x5fc325c66d0c7b 0x14cc21981e703d2) (w 0x1484092853103b2 0x146c2918517050e 0x14642d2805902b2 0x14b4036859708be))) (q (q (w 0x49603384ed09fe 0x49609286870a2d 0xf7c06c80eb0c39 0x53422f812b02a2) (w 0x146428d868d0b2e 0x494096815902c6 0x1232075c06707f2 0x60c325412587b6)) (q (w 0x146c21c81e703d2 0x19c07585310d16 0x82033c4ff0a5a 0x26c0a6809d0476) (w 0x58c014851b036a 0x1b4344851708be 0x15422f402180b6 0x56428b86890137)))))))) (q (q (q (q (q (q (q (w 0x19e03380210a32 0x694299842f0439 0x27609184ff033e 0x148c14583150329) (w 0x100429980690ac6 0x5dc23f85b70c46 0x135415780bf0a36 0x19dc1bc4069817a)) (q (w 0x1714299842f064e 0x752075c2af02ee 0x93c07585230bc6 0x1a40e881170b2e) (w 0x5dc196852f013a 0xf2429885270a42 0xe441ca83af078e 0x135405f851b071e))) (q (q (w 0x27c05b84ed017a 0x1ac07e40698246 0x48c27f852d0a0a 0x27628b859700d2) (w 0x11d429082a10b91 0xe741f085230b42 0x1a1c0de40eb82ee 0xec404e853301d6)) (q (w 0x2fc28d84ff0a5a 0x2dc27680bd09aa 0x27628b859700d2 0x5440b680ef0391) (w 0x165c0348123021e 0x2fc05b84110a2e 0x114420440eb8cfa 0x10ac28283ed092a)))) (q (q (q (w 0x27429880eb0a66 0x145c09180690b2e 0x2fc28d85a502c6 0x19e27f852d00ce) (w 0x1a60db83db0219 0x60c32b866d0375 0x56428c409d8ca2 0xf5c1af841a81d7)) (q (w 0x5b60b8861a821b 0x5440c1c12b08bd 0x146a0ddc05f032b 0x165c28c41c982c6) (w 0x746289806d02b2 0x9e20eac05908bd 0xa020ecc3010926 0xb5416c852300be))) (q (q (w 0x9e61a5863c8477 0xf9c23843158812 0x165c0ca437985b6 0x12ac25f41958cfa) (w 0xaac0bd85a907ce 0x14bc1a5837a875f 0xc5211fc23f0482 0x12742e1841707ca)) (q (w 0xf2c1d785310606 0x9e41144303876e 0xf1411f83030542 0xf2c16d83af0a62) (w 0x6b40db80f10a66 0x67c0eb81db0366 0x13b427f852d032a 0x2ec26a84c9016a))))) (q (q (q (q (w 0x58c28d81590a32 0x14940e8809f076e 0x7740ca41d780ce 0x56428d851903ae) (w 0x11c20b1c1d102c6 0x135427686590712 0x13020cac0bb016a 0xf0c32c817b0712)) (q (w 0xa9c180849f0bb6 0x6ee1f081ba83a3 0x7440ebc68d09a9 0xc0424f85db032a) (w 0x196a0cac2a7051e 0xb6413384ed005e 0x7460dd852304a6 0x19642d882510475))) (q (q (w 0x2ec05a84d509da 0x74615383c303a2 0x17c13f81450461 0x16c429985230476) (w 0x1354276837905b2 0x51616a80bb016a 0x6ec01082d30a45 0xc14120852f028a)) (q (w 0x6540e885db093e 0x19c292828f054e 0x1a2010c1630a42 0x14b40dd8491085a) (w 0x1084299406989fe 0x2d427685b105b6 0x362034c2d500d2 0x12320a2c1130632)))) (q (q (q (w 0xd642944195885a 0x2040948013002a 0x13f429681710322 0x80c29440138a3a) (w 0x102c21b852f0652 0x104c14a81a70026 0x65429982fb0b66 0x8d41d28397028a)) (q (w 0xa0c0a8814d0502 0x95429183e100be 0xe141c4825104a6 0x115c2ed85c30896) (w 0x1104250849f093a 0x135427680350552 0x1a414780bb016a 0x63c0eb40138a4a))) (q (q (w 0x10dc04e40158482 0x148c00a852f00d3 0x8429880130376 0x19c29284ff0a5a) (w 0x4e26481630a42 0x135400ac0ad0991 0x165c036845f0072 0x19c2928013013e)) (q (w 0x8605484c88027 0x842fd82a903ad 0xa3c16d806d005e 0xd415485fa8043) (w 0xf0c04f80bb09aa 0x2042cb80208103 0x14cc27682db051e 0x4c0cf81b7036a)))))) (q (q (q (q (q (w 0x14841e180670a4a 0x4e07581c902c6 0x117c01585af01a1 0x2ec0c5806d0266) (w 0x7e413240218086 0x6c23185f30002 0x24c0b9800d0032 0x176c2db81f7012a)) (q (w 0x128424f806f08b2 0xc04011802d01e6 0x4cc11d845f01a2 0x67c0c284ed0992) (w 0x544087809f0162 0x1694147859700da 0xe5c1e38531054e 0x13f4296838f072a))) (q (q (w 0x149427f852b0a3a 0x8428d804300ce 0x149c1df80130a2e 0xb641408522801b) (w 0x48c2d2401985aa 0x8428d8043095e 0x148400680130a2e 0x6412f8522801b)) (q (w 0x117a00cc2d90b62 0xb54248828104be 0x16a4298401b838a 0x127401785c307ee) (w 0x67c00d84410bf6 0x14b40a88153021e 0x165c09183b5051e 0x71429983cb0552)))) (q (q (q (w 0x304036401b8cfe 0x72c2cb845f0076 0x145c2d2815d0036 0x149405785210026) (w 0x6e00684d500ce 0x10b431e85e70c29 0x13fc29683c7031a 0xa7c1ca860c8043)) (q (w 0x39c08081330106 0x8e10983f30672 0x6c408086870265 0x1be27f852d0c2a) (w 0xd941a6800508bd 0xe3c1c8841d0832 0x13fc296802300de 0x185c19c4023816a))) (q (q (w 0x4cc294810107ae 0x176c133802f064e 0x11042dd849f0712 0x14b404f802305aa) (w 0xed414782a909fe 0x8e19f85270a62 0x1be32f81b103cd 0x79408683270a51)) (q (w 0x20629684ff0a4e 0x76c193867706e9 0x14b403780230102 0x113a011c52709fe) (w 0x11b40c4811d06ce 0x149427f852d0046 0x149c28b868300ce 0xcb4218852e8047))))) (q (q (q (q (w 0x148426a85270046 0x6c28d8021059a 0x19c00680130a2e 0x1b405a84ec8043) (w 0x6622f803b0032 0x5c40c686230a61 0x67c0aa85188047 0x13b429885a90b6a)) (q (w 0x4dc05a838f078e 0x117c01d812700da 0x12742db85c30046 0xaa400c8441093e) (w 0x14cc1e583b5002a 0x124412981d88033 0x6402681d50a46 0xa3c01085330796))) (q (q (w 0x6c28d85210552 0x145c00684d5002a 0x3603385250026 0xeac093866f019d) (w 0xf2402381370266 0x12bc093845e802b 0x145c00683c9008e 0xe240ec400d8026)) (q (w 0xf2409b40138982 0xdb40ce85ac8033 0xb242e3401b81aa 0x188418040218326) (w 0x19e08480d88047 0xc42040c3b10965 0xd9c2114083849e 0x25614783e28127)))) (q (q (q (w 0x76204ec15f0019 0x14c060c2d9014a 0x3561e781b8819f 0xc6a075c3b50129) (w 0xcbc2ad40f38402 0xd7c20e41018a3a 0x95c17b414587ae 0x58e1ee85e282ab)) (q (w 0x5ce1b282f90845 0x73a0c2c27104dd 0x11f42d141438286 0x64e1f3834e831f) (w 0x1c20cec227040d 0x9ba038c3c5008a 0x4c20d3c29d052e 0x97c01641bb8242))) (q (q (w 0x71602c803b024e 0x182a0e4c1a30c3d 0xf1401041d185be 0xf7410183228043) (w 0x75e12f816283ab 0x17e20edc2d90601 0x97414041dd808e 0x7de1db860483cf)) (q (w 0x177a0fcc3cd0bfd 0x89e1db8207879a 0x8c615e83c504d5 0x8d602383c90271) (w 0x175a11dc04709cd 0x8fe217820f048e 0x9062b880050905 0x7c2128c03b0905))))))) (q (q (q (q (q (q (w 0xc6a0f8c20b046e 0xf74334426587ae 0xa9c1f385ba84cf 0xf9c20942718776) (w 0x9740e84279854e 0x6fc09241d1856a 0x6fe1468300824b 0x9fa075c3cd01d5)) (q (w 0x3d4200427f80be 0x16dc2338179025e 0x5e61e685a681eb 0x143214ec05f0505) (w 0xfea166c4fd065e 0xeac09c42d38542 0xd7c1eb848c85ef 0x11b40d8864085f7))) (q (q (w 0x195a037c06f0cbe 0x8cc189430386ce 0xc161f785028467 0x75a18ac1a5039d) (w 0x9341bd41d780b2 0x10a417d43198692 0x946023825085f7 0x15620eec3c903b9)) (q (w 0xf5425e4339885e 0xa1e0018286869f 0x185a10dc21b047d 0xf1c2f4423f87ae) (w 0x1be218806e86b3 0x18ca00dc3df0035 0xe6c191436d878e 0x59c006431f863e)))) (q (q (q (w 0x85610a823e8647 0x12ba00dc1c30035 0xcbc2c541c38792 0x193c2fe423f8656) (w 0xf1416480490332 0xffc24783508093 0x6661dd838b071a 0x57c1a8c23b0a85)) (q (w 0xe162c7866686f3 0x65e1a581970451 0x9ba1c4c32f0a65 0x11c0e1438b8cf2) (w 0xb6c16c85808387 0x13d416b84fa871b 0xf3c29f438d871a 0xec419e439b879a))) (q (q (w 0x131c05684d0867b 0x29405484c4815b 0x8cc18740ad815a 0xf7410186388467) (w 0x7b624281ec875f 0xeb21dfc2cd087d 0xb3422143ad859a 0x616680008787)) (q (w 0x11821fbc2cd08c9 0xb3422343fb859a 0x38e16680e287ff 0x1132166c2cd0be5) (w 0x422d4387870e 0x18414044018186 0xb2a20bc25f07c2 0x1076204822907de))))) (q (q (q (q (w 0xc4a0cac3030329 0x242004303817e 0x14b2098c12f0262 0xb32200c58f065e) (w 0xf5c20f42cd8686 0x7b61d681ec8687 0x177a076c0ed0019 0xa430143ad8762)) (q (w 0xdf42e181e2883f 0xf2c0e983e308fa 0x70e09181c283a7 0x7320dfc2a7037d) (w 0x125c26941e38bc2 0x3341e0812e8843 0x14c24b834e819b 0x36c09742d985b2))) (q (q (w 0x11a422981cd0282 0x93c10540db8902 0x10c0c5810a825f 0x50602186008217) (w 0x542085c0bb0215 0x31c07841cd836e 0x5440a981ad0366 0xf6c0e6434f8802)) (q (w 0xab4151846a839b 0x324063814e855b 0x2e00581ec829f 0x3c20d8c4010361) (w 0x10040d740f18802 0x4a62008128835f 0x11b20f6c401089d 0x100431743c18802)))) (q (q (q (w 0x10ae20086448847 0x61a21fc4010ca5 0x10040de41878802 0x11062008504837b) (w 0x1207dc40101f5 0x100420d40058802 0xdb6200836c8837 0x19b220cc4010831)) (q (w 0x100403744438802 0x436200810c80df 0x602034c40100d1 0x100433841818802) (w 0x4962008124888f 0x5f20cac4010329 0x4d407d417d87fe 0x10060c683c707ff))) (q (q (w 0x10ce21984310b0d 0x17aa225c00508bd 0x71c049444d816a 0x108a0e3c1870127) (w 0x5dc26a444f86be 0x324062813888a3 0x10a40e385d08273 0xa4e1f48292838f)) (q (w 0x6b60d981ad01e1 0x16c1f4c0b700d9 0x3f41a781bc88af 0x3dc0be434f8246) (w 0x11dc02a84f882fb 0x33e1ea80ce88b3 0xb2a166c3410599 0x93418942cb852a)))))) (q (q (q (q (q (w 0xf56125837a8683 0x6c218fc361063d 0x2e427644618696 0xbec230837488c7) (w 0x160a1bac10d06be 0x32230c525065e 0x2fc230446582ca 0x195427f446983d6)) (q (w 0x11c6232817888db 0x160a242c14b0c79 0x1652246c587065a 0x11b41ba83898712) (w 0x8fc294448f890a 0xcbc28b448f891e 0x8b400544918a6e 0x176c2e1838304d2))) (q (q (w 0x127c24e8011004a 0x764180827704f6 0xed41e6825305ae 0xa840f2819f08d2) (w 0x3bc1ac809f0886 0x11b424883c707fe 0xf8a005c4710202 0x2c2424011801a)) (q (w 0x960c684908017 0x2e24784710016 0x4a60d680570251 0x2e00584370909) (w 0x9a6245832d08ed 0x2c13bc32b07f9 0x2d402d85bc8017 0xe0e1da80108603)))) (q (q (q (w 0x162a1fec00d0c0d 0xc7a194c5910652 0x5640dd431f8402 0x2c197851a8377) (w 0xf8a005c00b0a9e 0xd8407943ff82be 0xda61b4837281e7 0x17b40e784bb070d)) (q (w 0x88c28143878346 0x10d418c4223880e 0x6ee1db81ba8633 0xee21dbc3df094d) (w 0xc09443b9877a 0x3d61de80f48253 0x6621c5c3c90715 0xccc1664199855e))) (q (q (w 0x6f609c81bc859b 0xdb2203c3cd0759 0xcbc27c41c18382 0x8fc331436d89da) (w 0x1494195858488d3 0x2c191817888e3 0xcac2cd400b8516 0xfc407841798a66)) (q (w 0x14421f8c3c7030e 0xca2245c50f064e 0xb1422543298a7a 0x414139448f856e) (w 0xf8a082c3c507da 0xf4430944938aca 0x125e1e685d8892b 0x4041df8455006d))))) (q (q (q (q (w 0x10d415e85f0806f 0x7f61fb81fc877f 0x3ea066c1e30199 0x103c16c40fb816a) (w 0x6c40ca41e388de 0xb840a241918322 0x24e17c8092832b 0xc420d8c0bf0465)) (q (w 0x1a216cc24705da 0x65c1f84069817e 0xbce1798384832f 0xc8c17cc3cd0bed) (w 0xfde232849687e3 0xcbc1e6800d0bed 0x16541ba8468881f 0x12521bac54f0a1e))) (q (q (w 0x6a4029836f0842 0x6a407d84f88353 0xd4416b850f079a 0xdd41fb853706f2) (w 0x118420785270a9e 0x5cc04981c081f7 0x2ac0ed409387da 0x7061f880fa82e7)) (q (w 0x76e1e685ff01f5 0x138c02282c906b5 0xb2628783c5015e 0x143c04982f3038d) (w 0x13e40f1818e838f 0xd9c0928543038e 0x143c2e8819702e2 0x12740b9418f8ce6)))) (q (q (q (w 0x49427c854303c6 0xadc1c283650126 0x19cc271818f0542 0x17740ed85370092) (w 0x3ec0e0850f0646 0xdf406f84248093 0x68c0e982070702 0x70c2a1409385ae)) (q (w 0xc8c29382c90126 0x1242ca81f90a6e 0x160a024c0fb0382 0x3ec19180490bee) (w 0xa342304049879a 0x1522024c4850092 0x140206fc5390476 0x17dc29340fb826a))) (q (q (w 0x153a092c28d079a 0xa341e684370bee 0x4d624282ff0092 0x14da0b9c28d05f1) (w 0x24c2a182270386 0x4d4092828d015e 0xbfc02484290b2a 0x5042a1418f82e6)) (q (w 0x138c16480930926 0x49414683cd031e 0x1242148595026a 0x24e242817305fe) (w 0x151a092c04504d9 0xc8c17f8049086e 0x154a024c093001a 0x57c024833101be))))))))) (q (q (q (q (q (q (q (q (w 0x24c2328323001a 0x24e18b83288093 0x37e12d804104dd 0x118209ac4630a35) (w 0x1ac25640498092 0x11b424284350be2 0x6a2024c049057a 0x17c0b1406b85ba)) (q (w 0xc6c07480f08283 0xe841f983f5076e 0x10c41af810d0686 0xa9401b40e9836e) (w 0x4041e1846b055a 0xb8c159830c81e3 0x10fc0bf844282c7 0x1da0b9c65f0856))) (q (q (w 0x25c015816f010a 0xe3c104827c8057 0x88a015c02b0816 0xf1415a83ef049e) (w 0xa041c7822280ef 0xfbc12e81d10056 0xad4187830b049e 0x2c19685788057)) (q (w 0xac127800b0afe 0x147a015c2b50616 0xc2c015824f00ee 0xcbc2b6402b856a) (w 0xb7c01540778a42 0x15ea042c4390057 0x19d42914097864e 0x15ca042c085031f)))) (q (q (q (w 0x1a629080690662 0x21400580490a0e 0x6a60248506810b 0x16020e0c1ff04f9) (w 0xb940e041c78796 0x7460ef82288383 0x4ba0e9c2e50d01 0x142ce81ef088e)) (q (w 0xd240e8831883b7 0x76c16086430b22 0x74621c8331065e 0x74c03680050095) (w 0x1a2025c0bf00be 0x12c0c7800b0352 0x10e432180850802 0x12e16182bd017e))) (q (q (w 0x15f4034c3e10539 0x7cc11882410016 0x87c00281ef0c06 0x10e4321804b0466) (w 0xc92025c0bf010a 0x2161ee827d074e 0x190c10f81d10895 0x2fc21c802b03a6)) (q (w 0xdac10282648353 0xe7c1d5827c83a3 0x77e02d856083a7 0x5c40bb84d7026d) (w 0x167c23e41e3825a 0x31c065832083f3 0x32e28483dd0406 0x18920ffc28f0bb1))))) (q (q (q (q (w 0xf1c07d42078576 0x9b207dc501031a 0xb9c3164209857e 0x89e159830e8447) (w 0x31606280c90469 0xe12064c05d05d1 0x5d40a14229865a 0x29c0f042318242)) (q (w 0x90602b8498846b 0x16e200cc0470031 0x18da12ec3bd02ea 0xd02132c3dd040a) (w 0xa5c03d427d8576 0x22c0cd808e80f7 0x66e0b28406811f 0x4ba140c2df03cd))) (q (q (w 0x114104429d8406 0x37e1e480de8413 0x3c40c9822f0829 0x24018800f0b86) (w 0x18a40a182b108fa 0x17b40e481cf04ba 0xf4c1f3812102ae 0x3e0bb83bd0346)) (q (w 0xafc104855d04dd 0x3c621786268063 0xa0a0abc34d07a9 0xb5c326428380b2) (w 0x46e08d8234854b 0x4761b9811d0675 0xa9c1dd825304f5 0x47608e837a846b)))) (q (q (q (w 0xb3a13dc3d90831 0x10dc1ec827b0322 0x9f621d827c84f7 0x73a156c41f053d) (w 0x15c24142b18976 0x71e1e681c68587 0x48c07e84410379 0x111401a819881fb)) (q (w 0x95415182928333 0xf403a802c837b 0x7ec0f7844b04b6 0xacc15d844a80eb) (w 0x9541d6852484ab 0x14c41e6800d04da 0xfc22f42938092 0x1d201fc4ed09aa))) (q (q (w 0x13b414981ef0256 0x177c25440758a26 0x2640a84293879a 0x96c01e812b005a) (w 0x7bc09782928133 0x5461d882690c06 0xf4036809906d9 0x58a04cc3df02a2)) (q (w 0x26433a4151816e 0x16c19182670122 0x115c0c2409988da 0x3cc03e8393074e) (w 0x144c01f8219090a 0x99c04c852300ea 0x16c04883f907be 0x5ac0be403f88da)))))) (q (q (q (q (q (w 0x2661ec822280eb 0x9020b1c0a303c1 0x97c141417d80be 0x1ae1e8806a83c3) (w 0x662074c3db01d1 0xccc03a419982f6 0x7f619a81fc80eb 0x5ca111c139069d)) (q (w 0x87c0ed41738876 0x8d6144823483b7 0x33207ec13901f9 0x3b430340cd82c2) (w 0x5e00b808e81db 0x20e21d80bf0105 0x23e21783f30329 0x2fc04182950be1))) (q (q (w 0x164c19785308273 0x656308842282c3 0xc72120c10d01e1 0xf5c1d084890212) (w 0x8f6123823c8213 0x126a12dc42f05dd 0x1a630181f300d2 0x5ac03f81bd0599)) (q (w 0x8c152849f00ea 0x8d40df835506ae 0xf441388279054e 0x91c1c2407587ce) (w 0x2c2b6407f849a 0x10f20dfc579037b 0x7ce119830d048e 0xcfc2e1835306ed)))) (q (q (q (w 0xf9c0e785cb08fa 0x1242b742358762 0x9c62bd825f8016 0x13940b882ab0bc9) (w 0xa0e09184270032 0x8b407b816b03f9 0x16ec32e8023020e 0xb5c1e8807504f2)) (q (w 0x133a03ac2a707ce 0x1752054c5850152 0xa9c05480750c7e 0xf9c1d882830ade) (w 0x9d412f828d0b32 0xf440e5812d0abe 0x16142e0859b05ae 0x14c4024852080eb))) (q (q (w 0x7f617182268153 0x89e12c82b30b91 0xbda116c03b0c05 0x48c279425f872a) (w 0x96e127825a84f3 0x9fa141c42f0b9d 0x59c259427f85ca 0x89414e811c8527)) (q (w 0x3bc221411d8456 0x106a077c18d078e 0x6dc1ed81e903e2 0xa8e037849083e3) (w 0xd601a817b0375 0x9020bdc3c10921 0xb4c1b941bb849e 0x90612382330472))))) (q (q (q (q (w 0xb2626f82a707d5 0xb2415582a90ae9 0xb2621a860e8553 0xb361ca839d01f9) (w 0x240278051006d 0x48412e86290286 0x3d406140378342 0xf8c22d80dd04c6)) (q (w 0x1442378001096e 0x2423e847f0066 0x9740e786290286 0x4841d8815d079e) (w 0x29c26640018342 0xec40ae86290013 0xda019c1a10242 0xec40ae83cf0002))) (q (q (w 0x30e04f806c806f 0x160c09882ab01e9 0x165425b809901ba 0x15b4007846f08ce) (w 0x401b847d08fe 0x15e4061825d039e 0x134027805100a6 0x5741e7855b0b1a)) (q (w 0xbc0d081210762 0x240a140018066 0x5741e781a10002 0x116403640018242) (w 0x26076856d008a 0x11da007c05d00d9 0x242bc800f0072 0x15b2004c00109f2)))) (q (q (q (w 0x3e1e78045012a 0x1b2017c0490379 0x2c40048583001e 0x13e402e815d0762) (w 0x1112004c1750002 0x16540aa856d051e 0xec415580af0392 0x427c812102ba)) (q (w 0x3e00484e302ea 0x188c194825b0b29 0xabc22984b90406 0x2427183b1006a) (w 0x5d400084f90192 0x180a004c00f0b06 0x15b41f480c9007a 0x17400785830012))) (q (q (w 0x5d400084f90a1e 0x261e685788003 0x3e0c680ef03d5 0xaa4152837f03b1) (w 0xb5c0b081710316 0xd61e781fe8067 0x101a01bc2bb0bdd 0x804097403982be)) (q (w 0xc4414a8312809f 0x25621d813880a3 0x26628380ed0a11 0x140f786030415) (w 0x11a2058c24f043e 0x10ec025842306c2 0x121404a80b1049e 0x18ec14084468097))))))) (q (q (q (q (q (q (w 0x122a030c3e100c2 0x7ba04ac2750196 0x11a4101829d0c76 0x2fc1034095812a) (w 0x842061c43b0163 0x30e061809900ae 0xbf4112821503e1 0x10ec05f80830be2)) (q (w 0x264109820f049e 0x47c09480d88197 0xc040f4814d0422 0x32c05c81b50876) (w 0x25405880c30132 0x12e242843b0096 0x16a204ac2530181 0x6341ac40b185b6))) (q (q (w 0x75c06c40c1886e 0x191c09f806980d2 0xf8402f8153021e 0x10c03640c38246) (w 0x1d2065c09f015a 0x5a40d586750656 0x38c040845d08f6 0x41c07b856107f6)) (q (w 0x13040cf816b066a 0x72c01184130b76 0xec41e58491027e 0x70c2bb402387ce) (w 0x8e24880c30046 0x1b405d81c309bd 0x8c15382ab09ae 0x1244061838d0196)))) (q (q (q (w 0x29427140238822 0x11a203ac36d065e 0x124401181b503be 0xa9c04a40238096) (w 0x5f416184eb000e 0x1e02b805b009a 0x2560ec825300ed 0x32e15382ab09bd)) (q (w 0x15dc0658095031d 0xe341e581230032 0x70c01940958822 0x63c019c3cb051a) (w 0x30c04f80bb012a 0x3204ac05b009a 0xa3401981b900ea 0x1341e5818b0932))) (q (q (w 0x1a019c05b00ae 0x48c00c85770796 0x1ec07380d0800f 0x42c09980ff0112) (w 0x25401980070086 0x30c011805b00ae 0x1184248804b02c2 0x43403340078096)) (q (w 0x6c238401983ca 0x10cc2d680190782 0x48c2858589036e 0x15dc06584c08037) (w 0x19402f83b1030a 0xf9414c809f02c2 0x8740a482d50746 0x10c403786090b82))))) (q (q (q (q (w 0x6b40c581710246 0x31c1e081130312 0xf040d6853502f2 0x62400d8123018e) (w 0x6c2d683888037 0x53c00c401b8246 0xf6c0db84310b5a 0x1214003801b0712)) (q (w 0x1e24881230096 0xd2c0ab823b0839 0x3bc060808701a2 0x63431a84e7001e) (w 0x1c07d8437078e 0x1e02584850922 0x3e225832f0709 0x4ea00cc02f0af1))) (q (q (w 0x36a00dc1270082 0xd1a011c12102b6 0x128c0708119019a 0x884117820d090e) (w 0xee40c984150522 0x12e42618623066e 0x4041e983e70046 0x68c1de81750242)) (q (w 0x1144298402387f2 0x14134402f8a36 0xa7c01481ee8067 0x924019402984d6) (w 0x10e0d182308083 0xadc1e282ad04dd 0x123c2fa405787de 0x1960c5849080b7)))) (q (q (q (w 0x7f413e82d90895 0x19e0e584ed026a 0x1242037c2130609 0xadc0374015802a) (w 0x103411b84a480df 0x67203ac3d905ea 0x9cc082826b0322 0x95c03a848f00b6)) (q (w 0x1241e2852307b2 0x16e27f842d07da 0x11a203ac1e108bd 0x14cc1ec80750406) (w 0x1ee23c846880eb 0x1d4043c4070a45 0x14cc006805b0a62 0x1d600680ea80b7))) (q (q (w 0x226147800d01a9 0x8ac165827b0c79 0x13fc31885d3078e 0x124204ac42d05fe) (w 0x2242988095006a 0x16c29080750a46 0xd603e8533001a 0x148414783cf0705)) (q (w 0xec400840218042 0x1ec29040118a62 0x841e78011051e 0x11430c401189aa) (w 0x341f1828f0a42 0x8429883b1079e 0x4417a82f10896 0x21c299803509aa)))))) (q (q (q (q (q (w 0xd426a80210a62 0x1212008c533001a 0xd6003802186e2 0x146402f81830399) (w 0x101c1da80a880b7 0xf34146800d07c6 0x16c03dc52300eb 0x11a2008c5330022)) (q (w 0x8429784ff0376 0x4600885250a66 0x20c09c824105f9 0x16ac25f85b7017e) (w 0xec41f380670122 0x148c07680a90a42 0x146421d80110822 0x474225405b8096))) (q (q (w 0x93c20880510626 0x2fc008805b0876 0x4405f86488023 0x11a2008c43b00b6) (w 0x1ec02dc45f03ae 0x117a008c0110a4a 0xe541cb8073005a 0x26c0fd835b0896)) (q (w 0xb627f8125008a 0x17602e826708d1 0x9b2008c0110909 0xb22033c1fb0a26) (w 0x2c03b4073849a 0x1f609b849080f7 0x1242043c17f0921 0x11c24840898312)))) (q (q (q (w 0x24609d8490808f 0x124204ac1330921 0xf1c248403b8076 0x3061e484908137) (w 0x1242061c5c90921 0x43c24840c7830e 0x33633084908197 0x124206ac66b0921)) (q (w 0x71424840d9850e 0x376128849081b7 0x1242070c4af0921 0xe2c24840e383ba) (w 0x3be111849081d7 0x124207ac1970921 0x5cc24840f783c6 0x316062849081f7))) (q (q (w 0x124206fc0df0921 0x4b400b40fd81fa 0x3fe1138490802f 0x1242080c2790921) (w 0x8b4248410584be 0x42e1668490820f 0x10200dc01b0921 0xa5c03c40418486)) (q (w 0x153c21d830280f3 0xb9c14140018002 0x105c0008542821b 0x10d42c9847701be) (w 0x11a2000c24f0b9e 0xb7c1c281fb053a 0xda000c00105ca 0x1860018061007a))))) (q (q (q (q (w 0x43e030848b0421 0x184101812f04d1 0x4f2087c10f03f6 0x1860308477064e) (w 0xebc089c22903b5 0xf840e0810f00c2 0x10c2a8406184ae 0xc342cd843b013e)) (q (w 0xf3c127810d0b9e 0xebc2a282df02b2 0x1342cc832900c2 0x18e40f380eb00ae) (w 0xebc16f851104ae 0xe64014826e8087 0xb7c2888043071e 0x4f2014c257075e))) (q (q (w 0x7041c7826f004e 0x10e12b828504ca 0xa602180290225 0xa74133802704d1) (w 0xa40fd803708d2 0x2014c093004f 0x60138029064e 0xacc00280590509)) (q (w 0x85a002c0010576 0xaec089800508da 0x15a2000c0010566 0x2c0b0400580f6) (w 0x8641688232804f 0x2e407d4029841e 0x1360bb81c88087 0x31a02bc0810b11)))) (q (q (q (w 0x1492030c40306d2 0x9c054407580ea 0xbb405981f280f7 0x10441f3814709da) (w 0xce424240938a36 0x5c40ba80148153 0x12040d280a7039e 0x24c17684c309da)) (q (w 0x2f4054853303e6 0x148c024807b001a 0x132428d82bf0002 0x45c11a40158022) (w 0x24e1e68163034a 0x27c04980b709d9 0x24a053c07b001a 0xc3417684ed0146))) (q (q (w 0x4428d802f014e 0x3412383390a66 0x4291804900f6 0x29e242801509aa) (w 0x13b400e803f01ad 0x14cc1838475047a 0x146c017821b032a 0x44100804f063e)) (q (w 0x148c03d83b10092 0x29c15080150002 0x12142348361048e 0x2340818016802b) (w 0xbf414d80ff0116 0x82405e830d005a 0x148c024824f008a 0x4400a82550002)))))))) (q (q (q (q (q (q (q (w 0x93c04940178822 0x148c03d800d0146 0x13b2006c4d50002 0x124017800d02a2) (w 0x146c00b80010a46 0x19c22540018022 0x5412a8001001b 0xb840064001849e)) (q (w 0x95400085330506 0x603a8485002a 0x4006c05b0a45 0xd740d282b08003) (w 0x6940fc83148023 0x41fe8520802b 0xb042df4001801a 0x2e005818e801b))) (q (q (w 0x6c41df806f0065 0x10e405f8643057a 0x1200bc00b000a 0x6a40058017078a) (w 0x2e1938270800b 0x42a00bc6650811 0x11c061826d096a 0xb619781be803b)) (q (w 0x7a2017c3cf07fd 0xcbc23b40338886 0x7d433d404f8002 0x11a41ee81d70406) (w 0x19e0c7813f00b7 0x40406a81b300d1 0x19c02d864700be 0x17c065405b831e)))) (q (q (q (w 0xeec14482a480cf 0x13c02a806c80d3 0xe441d2807c80ab 0x1d6197800080df) (w 0xcbc2c180390a85 0xe42a4407b8002 0x58400080210b0e 0x15040af806a8117)) (q (w 0x16c2c4800109ee 0x1c03d805a811b 0x5a03dc48506e2 0x1ec0b0809b086e) (w 0x5e242809500de 0x2fc21d80f903d5 0x5e04a8485002e 0x364151802905f9))) (q (q (w 0x16c13a80630006 0x20c05f8065004a 0x262001c43b0272 0x9d40018043018a) (w 0x5c036848500b6 0xd9c0f64003817e 0x110c044802502f6 0x5c043848508da)) (q (w 0x10e06285068053 0x30413780d10209 0x138405084ca80c7 0x13ea036c0ad09ee) (w 0x1be2a684e9019e 0x143c24281af0065 0x21c0448001065e 0x18a019c0b5002e))))) (q (q (q (q (w 0x4540f640638542 0x10c0bd844303d2 0x9424280870112 0x1a40374043802e) (w 0x94c145808d054e 0x584032817100b6 0x2740354069804a 0xa94155844d09b2)) (q (w 0x5841d8806502e2 0x1ae02d828d004a 0x13ec15580530025 0xa34035854d09d2) (w 0x5c402d8275071a 0x940b083b100ca 0x13dc031833c8027 0x4c2c485410ad6))) (q (q (w 0x2240b880690086 0x1b4014802502c2 0x5c03280030066 0x4e02d82750736) (w 0x16c00180250115 0xa600b80130862 0x202019c0390a99 0x584000828d0892)) (q (w 0xe602d8017004a 0x58402d80290065 0xe40008017004a 0xa406c84a88053) (w 0x10c402b40338006 0x15dc000848d02be 0x4c01485410066 0x58402d82750006)))) (q (q (q (w 0xe01a8017004a 0x4e001803b04d1 0x1c24d809d07c5 0xf34145801306e2) (w 0x9c1dd80030076 0xe00180dd00b6 0x752009c0450061 0x2ac268401786c6)) (q (w 0x10d40064025815e 0x9e1278040801b 0x3da00dc0c10035 0xc00e402982ea) (w 0xc62028060803b 0x242019c3a70281 0x5b403e40358182 0x3ba01cc0c104de))) (q (q (w 0x4ac027403b8182 0x10e23980008083 0x11616082b50225 0x7a029c2e50aad) (w 0x8f406480850222 0x42200fc2e5040a 0x15e1af80f10c56 0x16e0fe82ed001d)) (q (w 0xc4418782b3004d 0xbac170800e804f 0xbf2013c207004e 0x144211805b0472) (w 0x1182028c27d0622 0x934007405b851e 0x5141d0805703a2 0x15e047842f05ce)))))) (q (q (q (q (q (w 0x121411f82fb0b25 0xd12030c001065e 0x2ec0c040338066 0x18e2a884e50862) (w 0x14ea032c0e90a9d 0xcc23440698006 0x419784850a86 0xcc00483e28067)) (q (w 0x419783b502ce 0x664031400980b6 0x6dc003806102ca 0x11b42a180650aa2) (w 0xcbc195848506e2 0xbc004805b0002 0x1e00083b500b6 0x3b423480570af1))) (q (q (w 0x4236832f000e 0xc2a74007890a 0xb601681608013 0x3a003c00700ed) (w 0x164027402f856e 0xce00383d90c5a 0x8fc12582030415 0x3c00381fb0296)) (q (w 0x401982f505e2 0x136c05284f08067 0x14c0074025804a 0x14e21a80730056) (w 0x15e16382b9001d 0x41a02cc46d01e9 0x11b4009406188da 0xc623680308027)))) (q (q (q (w 0x72031c46d0c05 0xf4027401d88da 0x7e1b0801e807b 0x142032c2bb001d) (w 0x14621d824f004e 0xba008c0a30021 0xcc2bc402f858a 0xacc032406b8b2a)) (q (w 0x142032c2830436 0x2dc02a40518b9a 0x13c0eb858a80ab 0x1b6000832b065e) (w 0x1be000832f0032 0xcbc039c06d0af1 0x66c2c9407b8002 0x1ec000832f00de))) (q (q (w 0x206217844e80fb 0x8c26e80510a9d 0xf401b80810b2a 0xcc40a5823f049e) (w 0xcbc03785930656 0x1f4230807b0002 0x46c266402380da 0x13e401b80810b2a)) (q (w 0x8fc127803f007a 0x150c025854f0296 0x1ec03e84610046 0xcbc0b2806f0b26) (w 0x7dc2bc40238002 0x8c00381c70ada 0x40b2806d065e 0x8140f0804e8047))))) (q (q (q (q (w 0x17c01d403787ba 0xee01183e1008e 0x26a00ac2db0029 0x8c060403f8046) (w 0x12e01180c2808f 0x36a028c0230199 0x8c070406d8046 0x1f601180e280df)) (q (w 0x162040c02301dd 0x8c06f40598046 0x21601180fc8107 0x6a030c02300c1) (w 0x8c018401b8046 0xe01180028063 0x19a00ec0230039 0x8c01c40678046))) (q (q (w 0xd601180348073 0x1a2004c0230011 0x34400d40238046 0x1b403c80e702de) (w 0xa200dc04f00fa 0x11c00a806303a6 0xecc026401587ce 0x5427c84ef09a2)) (q (w 0x5603e82a10796 0x5742aa854b0c45 0x104428a80b08053 0x1340ae84ee809b) (w 0x5401484b10b86 0x6140d3829500da 0x95c02383cb004a 0x5603e82a1007a)))) (q (q (q (w 0x15c0008037047d 0x18c0e9402580fa 0x16d425f85b70072 0x8c278806d0766) (w 0x540d382950a9e 0x5841f38025030a 0x1f401e8257008e 0x54038801a802b)) (q (w 0x3cc007401584ae 0x118400a818e801f 0x17403b401580ee 0xea00ac015031e) (w 0x6e00a80770822 0x5f404283df012d 0x15a401e8579008e 0x153a00ac0150036))) (q (q (w 0xf2c021401b80ea 0x6c00a83b500b6 0x17c04040158006 0xd407280d08037) (w 0x914011c03101ae 0xe7c137802f063e 0x7ec0074025873a 0x12c13683a704b2)) (q (w 0x9141d48022801f 0x3c017831f01e6 0x1240b0400f804a 0x413a802d002a) (w 0xa3400a4023802a 0x541d88292802b 0xc01180010a8e 0x6600c8592802b))))))) (q (q (q (q (w 0xe1a00ac01508c1 0x27c00b817101a6 0xc4c02c800d05aa 0x7c022838500a6) (w 0x57421a802b00fe 0x162c00a80050a9e 0x162bc859104ee 0x164030827f0089)) (q (w 0xfc20880670036 0x150c1f08015086a 0x16442c98579000a 0x1413a8018800b) (w 0x4402a84f8800b 0x11c00984e302ee 0x15b401e80150012 0x14039801501da))) (q (q (w 0xa8423a84f8801b 0x138c00e845702ee 0x340ae80130a86 0x141d88009007a) (w 0x54076856d008e 0x16010807500e6 0x9c1848083009d 0xe22004c42f00ca)) (q (w 0xcc00c400d800a 0xcc18b800a8023 0xf4007400b82c2 0x2c024857f0af6) (w 0x440b080510066 0x101c035400b801a 0x159c2308075000a 0xc00080770016)))) (q (w 0xf4023806e8007 0xe001804100ee 0x1ec02480090295 0x1dc000800d0006) (w 0x613080010662 0x80070019 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2749055 : (runProg 5 (evenMask 217) (s2749055,get4 s2749055 0) p2749055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  intro h52 h60 h64 h68 h76 h92 h100 h108 h114 h188
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u100 (R u76 (R u68 Z176 68) 76) 100)
  have u66 := (R u100 (R u76 (R u68 Z182 68) 76) 100)
  have u72 := (R u100 (R u76 (R u68 Z185 68) 76) 100)
  have u84 := (R u100 (R u76 (R u68 Z187 68) 76) 100)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u100 Z1797 100),(R Z3184 u64 64),(R (R u1 Z18 1) u5 5)⟩,⟨Z697,(R Z2219 u108 108),Z3619,Z697⟩,⟨(R u85 Z1109 85),(R Z2458 u64 64),Z3984,(R u85 Z1109 85)⟩,⟨Z1529,(R u57 Z2918 57),Z4132,Z1529⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),(R u37 Z1913 37),Z3260,(R (R (R Z349 u67 67) u69 69) u72 72)⟩,⟨Z779,Z2329,Z3764,Z779⟩,⟨(R u57 Z1239 57),(R Z2644 u116 116),(R Z4023 u84 84),(R u57 Z1239 57)⟩,⟨Z1559,(R u121 Z2939 121),Z4159,Z1559⟩⟩,⟨⟨Z495,Z2031,Z3318,Z495⟩,⟨(R Z827 u72 72),Z2369,Z3883,(R Z827 u72 72)⟩,⟨Z1363,Z2767,Z4056,Z1363⟩,⟨Z1595,(R u57 Z2955 57),Z1595,Z1595⟩⟩,⟨⟨Z554,Z2117,Z3521,Z554⟩,⟨(R u21 Z1044 21),Z2411,Z3952,(R u21 Z1044 21)⟩,⟨Z1405,Z2838,Z4090,Z1405⟩,⟨Z1647,(R u121 Z3041 121),Z1647,Z1647⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u100 (R u68 Z1851 68) 100),Z3206,(R u1 Z43 1)⟩,⟨Z718,Z2224,Z3665,Z718⟩,⟨(R u85 Z1156 85),Z2465,Z3998,(R u85 Z1156 85)⟩,⟨Z1537,(R u57 Z2924 57),Z4140,Z1537⟩⟩,⟨⟨(R u65 Z437 65),(R u101 Z1938 101),Z3292,(R u65 Z437 65)⟩,⟨Z786,Z2342,Z3854,Z786⟩,⟨(R u121 Z1274 121),(R u60 (R u52 Z2652 52) 60),(R Z4027 u84 84),(R u121 Z1274 121)⟩,⟨Z1572,(R u121 Z2943 121),Z1572,Z1572⟩⟩,⟨⟨Z504,(R u100 Z2048 100),Z3327,Z504⟩,⟨(R u85 (R u65 Z873 65) 85),Z2374,(R (R Z3900 u72 72) u84 84),(R u85 (R u65 Z873 65) 85)⟩,⟨Z1386,Z2793,Z4061,Z1386⟩,⟨Z1603,(R u121 Z2982 121),Z1603,Z1603⟩⟩,⟨⟨(R u76 (R u68 Z596 68) 76),Z2141,Z3566,(R u76 (R u68 Z596 68) 76)⟩,⟨(R u85 Z1064 85),Z2415,Z3960,(R u85 Z1064 85)⟩,⟨(R Z1415 u12 12),Z2842,Z4114,(R Z1415 u12 12)⟩,⟨(R Z1657 u92 92),(R u57 Z3111 57),(R Z1657 u92 92),(R Z1657 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u101 Z1890 101),Z3211,(R u1 Z103 1)⟩,⟨Z724,(R u37 Z2278 37),Z3713,Z724⟩,⟨(R u85 Z1167 85),(R Z2486 u108 108),Z4004,(R u85 Z1167 85)⟩,⟨Z1541,(R u121 Z2931 121),(R Z4144 u114 114),Z1541⟩⟩,⟨⟨Z465,(R u101 Z1985 101),Z3299,Z465⟩,⟨(R u76 Z804 76),Z2349,Z3873,(R u76 Z804 76)⟩,⟨Z1311,(R u60 (R u52 Z2665 52) 60),(R Z4032 u84 84),Z1311⟩,⟨Z1583,(R u60 (R u57 Z2947 57) 60),Z1583,Z1583⟩⟩,⟨⟨Z529,Z2064,Z3337,Z529⟩,⟨(R (R (R Z932 u66 66) u84 84) u114 114),Z2380,Z3940,(R (R (R Z932 u66 66) u84 84) u114 114)⟩,⟨(R Z1390 u92 92),(R Z2804 u114 114),Z4072,(R Z1390 u92 92)⟩,⟨(R Z1630 u64 64),(R u57 Z3011 57),(R Z1630 u64 64),(R Z1630 u64 64)⟩⟩,⟨⟨Z645,(R Z2167 u108 108),Z3575,Z645⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2420,Z3966,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1500,Z2859,Z4119,Z1500⟩,⟨(R u101 (R u65 Z1698 65) 101),(R u121 Z3138 121),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨Z308,(R u101 Z1895 101),(R Z3235 u64 64),Z308⟩,⟨Z753,(R u101 Z2316 101),Z3735,Z753⟩,⟨Z1187,Z2639,(R Z4018 u84 84),Z1187⟩,⟨Z1545,(R u121 Z2935 121),Z4152,Z1545⟩⟩,⟨⟨(R u76 Z486 76),(R u101 Z1998 101),Z3306,(R u76 Z486 76)⟩,⟨Z813,Z2362,Z3879,Z813⟩,⟨(R Z1338 u92 92),(R u101 (R u85 Z2736 85) 101),Z4046,(R Z1338 u92 92)⟩,⟨Z1587,(R u57 Z2951 57),Z1587,Z1587⟩⟩,⟨⟨(R u76 Z542 76),(R u121 Z2096 121),Z3467,(R u76 Z542 76)⟩,⟨(R (R Z985 u67 67) u84 84),Z2389,Z3945,(R (R Z985 u67 67) u84 84)⟩,⟨(R u60 Z1398 60),Z2823,Z4086,(R u60 Z1398 60)⟩,⟨Z1636,(R u121 Z3037 121),Z1636,Z1636⟩⟩,⟨⟨(R Z668 u69 69),Z2193,Z3598,(R Z668 u69 69)⟩,⟨(R u85 Z1103 85),Z2428,(R Z3973 u114 114),(R u85 Z1103 85)⟩,⟨Z1518,(R Z2910 u116 116),(R Z4125 u114 114),Z1518⟩,⟨Z1732,Z3158,Z1732,Z1732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u100 Z1799 100),Z3200,(R u65 Z31 65)⟩,⟨Z698,(R Z2220 u108 108),Z3620,Z698⟩,⟨(R u85 Z1110 85),(R Z2459 u64 64),Z3986,(R u85 Z1110 85)⟩,⟨Z1530,(R u57 Z2919 57),(R Z4133 u114 114),Z1530⟩⟩,⟨⟨Z406,(R u101 Z1934 101),Z3261,Z406⟩,⟨Z780,Z2335,Z3816,Z780⟩,⟨(R u121 Z1265 121),(R Z2645 u116 116),(R Z4024 u84 84),(R u121 Z1265 121)⟩,⟨Z1560,(R u121 Z2940 121),Z1560,Z1560⟩⟩,⟨⟨(R u76 Z497 76),(R u100 Z2042 100),Z3321,(R u76 Z497 76)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2371,Z3886,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1364,Z2768,(R Z4057 u114 114),Z1364⟩,⟨Z1597,(R u57 Z2956 57),Z1597,Z1597⟩⟩,⟨⟨(R Z564 u67 67),Z2130,Z3524,(R Z564 u67 67)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2412,(R Z3953 u114 114),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u60 Z1407 60),Z2839,Z4094,(R u60 Z1407 60)⟩,⟨(R Z1653 u92 92),(R (R (R u60 Z3075 60) u64 64) u188 188),(R Z1653 u92 92),(R Z1653 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R u100 Z1865 100) u108 108) u116 116),Z3207,(R u1 Z44 1)⟩,⟨Z719,(R u60 Z2226 60),Z3668,Z719⟩,⟨(R u85 Z1157 85),(R Z2482 u108 108),Z4000,(R u85 Z1157 85)⟩,⟨Z1538,(R u57 Z2925 57),(R Z4141 u114 114),Z1538⟩⟩,⟨⟨(R u65 Z443 65),(R u101 Z1939 101),Z3293,(R u65 Z443 65)⟩,⟨Z787,Z2345,Z3861,Z787⟩,⟨(R u121 Z1277 121),(R u60 (R u52 Z2656 52) 60),(R Z4028 u84 84),(R u121 Z1277 121)⟩,⟨Z1574,(R u121 Z2944 121),Z1574,Z1574⟩⟩,⟨⟨(R Z510 u66 66),(R u100 Z2049 100),Z3328,(R Z510 u66 66)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2377,(R Z3909 u72 72),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1387,Z2794,Z4063,Z1387⟩,⟨Z1606,(R u60 (R u57 Z3000 57) 60),Z1606,Z1606⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),(R Z2164 u108 108),Z3569,(R u76 (R u68 Z602 68) 76)⟩,⟨(R u85 Z1066 85),Z2416,Z3962,(R u85 Z1066 85)⟩,⟨(R u21 Z1449 21),Z2849,Z4115,(R u21 Z1449 21)⟩,⟨(R Z1658 u92 92),(R u57 Z3112 57),(R Z1658 u92 92),(R Z1658 u92 92)⟩⟩⟩,⟨⟨⟨Z261,(R u101 Z1891 101),(R Z3232 u64 64),Z261⟩,⟨Z747,Z2299,Z3716,Z747⟩,⟨(R u85 Z1168 85),(R Z2487 u108 108),Z4008,(R u85 Z1168 85)⟩,⟨Z1542,(R u121 Z2932 121),(R Z4146 u114 114),Z1542⟩⟩,⟨⟨Z469,(R u101 Z1986 101),Z3300,Z469⟩,⟨Z807,Z2356,Z3874,Z807⟩,⟨(R Z1335 u92 92),(R u37 (R u21 Z2710 21) 37),(R Z4033 u84 84),(R Z1335 u92 92)⟩,⟨Z1584,(R u60 (R u57 Z2948 57) 60),Z1584,Z1584⟩⟩,⟨⟨Z531,(R u57 Z2067 57),Z3339,Z531⟩,⟨Z936,Z2381,Z3942,Z936⟩,⟨(R Z1391 u92 92),Z2806,Z4075,(R Z1391 u92 92)⟩,⟨(R Z1631 u64 64),(R u57 Z3012 57),(R Z1631 u64 64),(R Z1631 u64 64)⟩⟩,⟨⟨Z648,(R Z2169 u108 108),Z3578,Z648⟩,⟨Z1076,Z2424,Z3968,Z1076⟩,⟨Z1504,(R Z2906 u116 116),Z4120,Z1504⟩,⟨(R u101 (R u65 Z1703 65) 101),(R u121 Z3143 121),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨Z309,(R u101 Z1896 101),(R Z3236 u64 64),Z309⟩,⟨Z771,(R u101 Z2317 101),Z3756,Z771⟩,⟨Z1199,(R Z2641 u116 116),(R Z4019 u84 84),Z1199⟩,⟨Z1548,(R u121 Z2936 121),Z4153,Z1548⟩⟩,⟨⟨(R u76 Z488 76),(R u101 Z1999 101),Z3310,(R u76 Z488 76)⟩,⟨(R u76 Z815 76),Z2366,Z3880,(R u76 Z815 76)⟩,⟨Z1339,(R u101 (R u85 Z2742 85) 101),Z4050,Z1339⟩,⟨Z1588,(R u57 Z2952 57),Z1588,Z1588⟩⟩,⟨⟨(R u76 Z544 76),(R u121 Z2100 121),Z3495,(R u76 Z544 76)⟩,⟨Z990,Z2392,Z3946,Z990⟩,⟨Z1399,Z2824,(R Z4087 u114 114),Z1399⟩,⟨Z1640,(R u121 Z3038 121),Z1640,Z1640⟩⟩,⟨⟨(R Z670 u69 69),Z2211,Z3608,(R Z670 u69 69)⟩,⟨(R u85 Z1106 85),Z2432,Z3980,(R u85 Z1106 85)⟩,⟨Z1519,(R Z2911 u116 116),Z4126,Z1519⟩,⟨(R u100 Z1749 100),(R Z3179 u64 64),(R u100 Z1749 100),(R u100 Z1749 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1808,Z3204,(R u65 Z32 65)⟩,⟨Z700,(R Z2221 u108 108),Z3651,Z700⟩,⟨(R u85 Z1111 85),(R Z2461 u64 64),Z3992,(R u85 Z1111 85)⟩,⟨Z1532,(R u57 Z2921 57),Z4134,Z1532⟩⟩,⟨⟨(R u1 Z408 1),(R u101 Z1936 101),Z3262,(R u1 Z408 1)⟩,⟨Z781,Z2339,Z3820,Z781⟩,⟨(R u121 Z1268 121),Z2646,(R Z4025 u84 84),(R u121 Z1268 121)⟩,⟨Z1563,(R u121 Z2941 121),Z1563,Z1563⟩⟩,⟨⟨(R u76 Z498 76),(R u100 Z2043 100),Z3322,(R u76 Z498 76)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2372,(R Z3896 u72 72),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1384,Z2770,Z4058,Z1384⟩,⟨Z1598,(R u121 Z2978 121),Z1598,Z1598⟩⟩,⟨⟨(R u76 Z592 76),Z2138,Z3525,(R u76 Z592 76)⟩,⟨(R u85 Z1060 85),Z2413,Z3954,(R u85 Z1060 85)⟩,⟨(R u60 Z1409 60),Z2840,Z4096,(R u60 Z1409 60)⟩,⟨(R Z1654 u92 92),Z3105,(R Z1654 u92 92),(R Z1654 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u37 (R Z1888 u5 5) 37),Z3208,(R u1 Z99 1)⟩,⟨Z720,(R u60 Z2229 60),Z3708,Z720⟩,⟨(R u85 Z1159 85),(R Z2483 u108 108),(R Z4001 u114 114),(R u85 Z1159 85)⟩,⟨Z1539,(R u57 Z2928 57),(R Z4142 u114 114),Z1539⟩⟩,⟨⟨Z455,(R u37 Z1970 37),Z3294,Z455⟩,⟨Z792,Z2346,Z3866,Z792⟩,⟨Z1288,(R u60 (R u52 Z2658 52) 60),(R Z4029 u84 84),Z1288⟩,⟨Z1580,(R u121 Z2945 121),Z1580,Z1580⟩⟩,⟨⟨Z512,Z2051,Z3331,Z512⟩,⟨Z898,Z2378,(R (R Z3910 u72 72) u114 114),Z898⟩,⟨(R Z1388 u92 92),Z2795,Z4064,(R Z1388 u92 92)⟩,⟨(R Z1628 u64 64),(R u60 (R u57 Z3002 57) 60),(R Z1628 u64 64),(R Z1628 u64 64)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),(R Z2165 u108 108),Z3570,(R (R (R u76 Z614 76) u92 92) u108 108)⟩,⟨(R u85 Z1068 85),Z2417,(R Z3963 u84 84),(R u85 Z1068 85)⟩,⟨(R u85 Z1475 85),Z2850,(R Z4116 u114 114),(R u85 Z1475 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u121 Z3132 121),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨Z262,(R u101 Z1892 101),(R Z3233 u64 64),Z262⟩,⟨Z748,(R u101 Z2304 101),Z3719,Z748⟩,⟨(R u85 Z1170 85),(R u52 Z2553 52),Z4010,(R u85 Z1170 85)⟩,⟨Z1543,(R u121 Z2933 121),(R Z4147 u114 114),Z1543⟩⟩,⟨⟨Z478,(R u101 Z1995 101),Z3304,Z478⟩,⟨(R u76 Z809 76),Z2358,Z3875,(R u76 Z809 76)⟩,⟨(R Z1336 u92 92),(R u37 (R u21 Z2716 21) 37),Z4039,(R Z1336 u92 92)⟩,⟨Z1585,(R u60 (R u57 Z2949 57) 60),Z1585,Z1585⟩⟩,⟨⟨(R u76 Z539 76),(R u57 Z2070 57),Z3412,(R u76 Z539 76)⟩,⟨Z980,Z2382,(R Z3943 u84 84),Z980⟩,⟨(R Z1392 u92 92),Z2814,Z4082,(R Z1392 u92 92)⟩,⟨Z1634,(R u57 Z3015 57),Z1634,Z1634⟩⟩,⟨⟨Z657,Z2170,Z3579,Z657⟩,⟨(R u21 Z1083 21),Z2425,Z3971,(R u21 Z1083 21)⟩,⟨Z1513,(R Z2907 u116 116),Z4122,Z1513⟩,⟨(R u101 (R u65 Z1704 65) 101),(R u121 Z3144 121),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨Z346,(R u101 Z1898 101),Z3258,Z346⟩,⟨Z773,(R u101 Z2320 101),Z3758,Z773⟩,⟨Z1217,(R Z2642 u116 116),(R Z4020 u84 84),Z1217⟩,⟨Z1551,(R u121 Z2937 121),Z4155,Z1551⟩⟩,⟨⟨(R u76 Z489 76),Z2009,(R Z3312 u124 124),(R u76 Z489 76)⟩,⟨(R u76 Z816 76),Z2367,Z3881,(R u76 Z816 76)⟩,⟨(R Z1340 u92 92),(R u101 (R u85 Z2746 85) 101),Z4052,(R Z1340 u92 92)⟩,⟨Z1591,(R u57 Z2953 57),Z1591,Z1591⟩⟩,⟨⟨(R u76 Z545 76),(R u121 Z2102 121),Z3517,(R u76 Z545 76)⟩,⟨(R u52 Z993 52),Z2401,Z3948,(R u52 Z993 52)⟩,⟨(R u60 Z1401 60),Z2829,(R Z4088 u114 114),(R u60 Z1401 60)⟩,⟨Z1642,(R u121 Z3039 121),Z1642,Z1642⟩⟩,⟨⟨Z671,(R Z2217 u108 108),Z3614,Z671⟩,⟨(R u85 Z1107 85),Z2434,(R Z3981 u84 84),(R u85 Z1107 85)⟩,⟨Z1521,(R u57 Z2915 57),Z4128,Z1521⟩,⟨(R Z1788 u36 36),(R Z3180 u64 64),(R Z1788 u36 36),(R Z1788 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z1817 u67 67),Z3205,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z710,Z2222,Z3663,Z710⟩,⟨(R u21 Z1144 21),Z2464,Z3996,(R u21 Z1144 21)⟩,⟨Z1533,(R u57 Z2922 57),Z4137,Z1533⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1937 101),Z3263,(R u65 Z434 65)⟩,⟨Z785,Z2341,Z3825,Z785⟩,⟨(R u121 Z1271 121),(R u60 (R u52 Z2649 52) 60),(R (R Z4026 u84 84) u114 114),(R u121 Z1271 121)⟩,⟨Z1569,(R u121 Z2942 121),Z1569,Z1569⟩⟩,⟨⟨(R u76 Z501 76),Z2045,Z3325,(R u76 Z501 76)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2373,(R Z3897 u72 72),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1385,Z2776,Z4060,Z1385⟩,⟨Z1599,(R u121 Z2979 121),Z1599,Z1599⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z2140,Z3564,(R u76 (R u68 Z593 68) 76)⟩,⟨(R u85 Z1062 85),Z2414,Z3959,(R u85 Z1062 85)⟩,⟨(R u60 Z1412 60),Z2841,Z4100,(R u60 Z1412 60)⟩,⟨(R Z1655 u92 92),(R u57 Z3106 57),(R Z1655 u92 92),(R Z1655 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u101 Z1889 101),Z3210,(R u1 Z102 1)⟩,⟨Z723,(R u60 Z2235 60),Z3710,Z723⟩,⟨(R u85 Z1166 85),(R Z2484 u108 108),(R Z4002 u114 114),(R u85 Z1166 85)⟩,⟨Z1540,(R u121 Z2930 121),(R Z4143 u114 114),Z1540⟩⟩,⟨⟨Z459,(R u37 Z1972 37),Z3298,Z459⟩,⟨Z793,Z2348,Z3868,Z793⟩,⟨Z1310,(R u60 (R u52 Z2662 52) 60),(R Z4030 u84 84),Z1310⟩,⟨Z1582,Z2946,Z1582,Z1582⟩⟩,⟨⟨Z524,(R u100 Z2054 100),Z3333,Z524⟩,⟨Z906,Z2379,(R Z3911 u72 72),Z906⟩,⟨(R Z1389 u92 92),(R Z2802 u114 114),(R Z4071 u114 114),(R Z1389 u92 92)⟩,⟨(R Z1629 u64 64),(R u60 (R u57 Z3003 57) 60),(R Z1629 u64 64),(R Z1629 u64 64)⟩⟩,⟨⟨Z618,(R Z2166 u108 108),Z3572,Z618⟩,⟨(R u85 Z1069 85),Z2418,Z3965,(R u85 Z1069 85)⟩,⟨(R u85 Z1481 85),Z2858,Z4117,(R u85 Z1481 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R u121 Z3137 121),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),(R u101 Z1894 101),(R Z3234 u64 64),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨Z751,(R u101 Z2311 101),Z3722,Z751⟩,⟨Z1182,Z2594,(R Z4017 u84 84),Z1182⟩,⟨Z1544,(R u121 Z2934 121),Z4150,Z1544⟩⟩,⟨⟨(R Z481 u12 12),(R u101 Z1996 101),Z3305,(R Z481 u12 12)⟩,⟨(R u76 Z810 76),Z2361,Z3876,(R u76 Z810 76)⟩,⟨(R Z1337 u92 92),(R u37 (R u21 Z2720 21) 37),(R Z4042 u114 114),(R Z1337 u92 92)⟩,⟨Z1586,(R u60 (R u57 Z2950 57) 60),Z1586,Z1586⟩⟩,⟨⟨(R u76 Z541 76),(R u121 Z2093 121),Z3458,(R u76 Z541 76)⟩,⟨(R (R Z983 u67 67) u84 84),Z2388,Z3944,(R (R Z983 u67 67) u84 84)⟩,⟨Z1395,Z2815,Z4084,Z1395⟩,⟨Z1635,(R u121 Z3036 121),Z1635,Z1635⟩⟩,⟨⟨(R Z665 u69 69),Z2191,Z3583,(R Z665 u69 69)⟩,⟨(R u21 Z1085 21),Z2427,Z3972,(R u21 Z1085 21)⟩,⟨Z1516,(R Z2908 u116 116),Z4124,Z1516⟩,⟨Z1729,Z3155,Z1729,Z1729⟩⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),(R u101 (R Z1904 u69 69) 101),Z3259,(R (R (R Z347 u67 67) u69 69) u72 72)⟩,⟨Z777,Z2325,Z3759,Z777⟩,⟨Z1223,(R Z2643 u116 116),(R Z4021 u84 84),Z1223⟩,⟨Z1553,(R u121 Z2938 121),Z4158,Z1553⟩⟩,⟨⟨Z492,Z2011,Z3317,Z492⟩,⟨(R u76 Z822 76),Z2368,Z3882,(R u76 Z822 76)⟩,⟨Z1341,Z2753,Z4055,Z1341⟩,⟨Z1592,(R u57 Z2954 57),Z1592,Z1592⟩⟩,⟨⟨(R u76 Z548 76),(R u121 Z2106 121),Z3519,(R u76 Z548 76)⟩,⟨(R u52 Z996 52),Z2409,Z3950,(R u52 Z996 52)⟩,⟨(R u60 Z1403 60),Z2837,Z4089,(R u60 Z1403 60)⟩,⟨Z1646,(R u121 Z3040 121),Z1646,Z1646⟩⟩,⟨⟨Z677,(R Z2218 u108 108),Z3615,Z677⟩,⟨(R u85 Z1108 85),Z2435,(R Z3982 u84 84),(R u85 Z1108 85)⟩,⟨Z1527,(R u57 Z2917 57),Z4129,Z1527⟩,⟨(R u100 Z1796 100),(R Z3181 u64 64),(R u100 Z1796 100),(R u100 Z1796 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2749055 ok2749055)
