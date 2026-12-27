import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2720568 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15436636262) (lf 155653) (lf 155653)) (lf 12550824083) (lf 119311441666201) (lf 2023635)) (node (lf 774704907479523460) (lf 680003) (lf 53332690001951) (lf 9445881518900173848766)) (node (lf 102815008792731) (lf 8560262142083443769480) (lf 61029942616135) (lf 9663963152)) (node (lf 1532077) (lf 53331750363153) (lf 139104127590605) (lf 1376291))) (node (node (node (lf 11074084997) (lf 139651399532616) (lf 11074084997) (lf 11074084997)) (lf 9224227824150620029082) (lf 16846151899) (lf 16980549845)) (node (lf 114910844559497) (lf 117111747322053) (lf 140202833862871) (lf 1157563658807279808)) (node (lf 34636831121435) (lf 7315529805) (lf 62129454243941) (lf 1376408)) (node (lf 11879686285) (lf 132505178546321) (lf 110621361578709332567638062) (lf 1474728))) (node (node (node (lf 10134610055) (lf 138552827412566) (lf 10134610055) (lf 10134610055)) (lf 139100905971885) (lf 51132995575837) (lf 16980598971)) (node (lf 12147990681) (lf 56630687883271) (lf 53332690051105) (lf 3326251)) (node (lf 1315075282931302404) (lf 8707854109071898083468) (lf 132506789388489) (lf 86871887822876)) (node (lf 11879702695) (lf 14698602707) (lf 508967238281003088) (lf 1474627))) (node (node (node (lf 110510650499205) (lf 15772467302) (lf 110510650499205) (lf 110510650499205)) (lf 140200551768223) (lf 139103053717709) (lf 9445872513900345000124)) (node (lf 87421443301523) (lf 1646665) (lf 106993846205060452603936802) (lf 3211615)) (node (lf 127005338443943) (lf 16040714439) (lf 1941613) (lf 10603487262)) (node (lf 132503030849705) (lf 135804653084887) (lf 9445818463007429755056) (lf 14362869846)))) (node (node (node (node (lf 1204357) (lf 16107724912) (lf 1204357) (lf 1204357)) (lf 516135) (lf 123709622395033) (lf 2056371)) (node (lf 96216999387271) (lf 1728707) (lf 69825364451415) (lf 141304359002305)) (node (lf 981871590655615122) (lf 1679555) (lf 468430992672604198) (lf 13087408144)) (node (lf 1925307) (lf 132505178595529) (lf 9298240007368015970476) (lf 1597475))) (node (node (node (lf 13221601413) (lf 126458065109076) (lf 13221601413) (lf 13221601413)) (lf 1423171021246398492) (lf 68725987057755) (lf 16443416757)) (node (lf 936845489248256136) (lf 125907571875973) (lf 140202699612375) (lf 3326211)) (node (lf 999903581552459918) (lf 7315496973) (lf 62129454243913) (lf 1597592)) (node (lf 15906218149) (lf 8855378520966094717072) (lf 140203907735759) (lf 13423149128))) (node (node (node (lf 13355901063) (lf 15033262176) (lf 13355901063) (lf 13355901063)) (lf 9298010295745849426076) (lf 123709890978005) (lf 2072701)) (node (lf 14295670937) (lf 118211393167559) (lf 53332622835744) (lf 3350935)) (node (lf 99517145063557) (lf 7449747535) (lf 1080992019110461640) (lf 12886179868)) (node (lf 11745419407) (lf 63777849122898) (lf 132507192107217) (lf 14362771542))) (node (node (node (lf 92919001391241) (lf 16108052592) (lf 92919001391241) (lf 92919001391241)) (lf 141300197744829) (lf 9298167940976811344076) (lf 2089087)) (node (lf 118207768879239) (lf 3837283095438648967176) (lf 59930430971973) (lf 3178861)) (node (lf 126455515504774) (lf 16040714383) (lf 68727060930637) (lf 13087522846)) (node (lf 132503030833321) (lf 135804116066455) (lf 1007715) (lf 1572971)))) (node (node (node (node (lf 1597587) (lf 117661166649416) (lf 1597587) (lf 1597587)) (lf 34088216215574) (lf 1794139) (lf 9224480056518695862450)) (node (lf 113811198713999) (lf 55530505183301) (lf 52232641437727) (lf 141304224686305)) (node (lf 3394471143134332141580) (lf 1794255) (lf 131407143526599) (lf 123154966773776)) (node (lf 4094042157) (lf 132505178595473) (lf 62129856897103) (lf 15033172003))) (node (node (node (lf 1105927) (lf 138552693194836) (lf 1105927) (lf 1105927)) (lf 139100906021045) (lf 68725718605853) (lf 2056315)) (node (lf 1466515) (lf 8412634141899923931268) (lf 122609976598687) (lf 3326235)) (node (lf 53328528793617) (lf 15906513101) (lf 7047258185) (lf 15033630816)) (node (lf 8707709976289488437388) (lf 1728595) (lf 140203773452463) (lf 15302197348))) (node (node (node (lf 1188959098322862084) (lf 139653010145376) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 8523341871) (lf 121510733455517) (lf 563017030879117372)) (node (lf 810733705035399300) (lf 127007083520135) (lf 9445746397716005191888) (lf 3293511)) (node (lf 125906229436549) (lf 7449862223) (lf 893035) (lf 117658213859356)) (node (lf 16040452239) (lf 14832804037) (lf 141303419347153) (lf 1474667))) (node (node (node (lf 7379382255801213173892) (lf 17047576702) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1153027620231151792) (lf 9298154428528259072156) (lf 69827176546366)) (node (lf 963857191810515078) (lf 128107132035271) (lf 130307497435301) (lf 3285391)) (node (lf 792726454291169416) (lf 62127843434569) (lf 110016382146554406048989228) (lf 123155906297886)) (node (lf 132504104607913) (lf 9076770979996205891734) (lf 549502932790951986) (lf 17047224446)))) (node (node (node (node (lf 2483134469) (lf 13422649416) (lf 2483134469) (lf 2483134469)) (lf 12819341499) (lf 14832853203) (lf 8389566565)) (node (lf 927837191354310790) (lf 55531042086981) (lf 123710025195735) (lf 1157564759124345056)) (node (lf 121506572230797) (lf 1053962173398220994) (lf 9076843046387410583718) (lf 139647641436176)) (node (lf 7315365933) (lf 132506252353741) (lf 69826438291535) (lf 1925155))) (node (node (node (lf 9597689991) (lf 126458199326806) (lf 9597689991) (lf 9597689991)) (lf 139101174472885) (lf 68725987057741) (lf 8523833435)) (node (lf 14295441555) (lf 56630151028807) (lf 8265145767599913156766) (lf 3162411)) (node (lf 319523) (lf 13758931085) (lf 128108608659625) (lf 1925272)) (node (lf 7449485359) (lf 6107619411) (lf 9372026984762365821102) (lf 16107503728))) (node (node (node (lf 92919001325703) (lf 131956697071716) (lf 92919001325703) (lf 92919001325703)) (lf 106115691307167) (lf 123709890928797) (lf 139104664395965)) (node (lf 5838659603) (lf 127008023044231) (lf 1153045214564909264) (lf 3260747)) (node (lf 1368103) (lf 14966989007) (lf 1941739) (lf 15771861020)) (node (lf 62125695672337) (lf 51682885648406) (lf 9445818464107210014896) (lf 17047126142))) (node (node (lf 86321394720901) (lf 140750441906352) (lf 69825498701915) (lf 9445881521099734106334)) (node (lf 118757524684936) (lf 8560262142083443769540) (lf 9003056068993060733092) (lf 3219847)) (node (lf 1044931881915957384) (lf 44535388905489) (lf 132507057823949) (lf 15771877406)) (node (lf 1466419) (lf 119311441764553) (lf 2007251) (lf 14362001475))))) (node (node (node (node (node (lf 286727) (lf 1925187) (lf 286727) (lf 286727)) (lf 12685058213) (lf 123709622493385) (lf 2023603)) (node (lf 918828891648401540) (lf 811075) (lf 69825498701903) (lf 9408965512754617893054)) (node (lf 120407194837147) (lf 8560262142083443753096) (lf 61029808365639) (lf 11275468816)) (node (lf 1925293) (lf 62127843385361) (lf 139104127590573) (lf 1474595))) (node (node (node (lf 13221568645) (lf 117661971955796) (lf 13221568645) (lf 13221568645)) (lf 1548349) (lf 9224371956933029675162) (lf 16980549813)) (node (lf 792713258540826760) (lf 125907840344261) (lf 123710025162911) (lf 3195139)) (node (lf 855771350710796430) (lf 6241755205) (lf 7047274597) (lf 1474712)) (node (lf 15906250925) (lf 132506252353681) (lf 140203907735783) (lf 1573032))) (node (node (node (lf 11208351879) (lf 139652339056726) (lf 11208351879) (lf 11208351879)) (lf 139100905971869) (lf 68725718556701) (lf 17114816731)) (node (lf 14295474329) (lf 98530627489893313900199942) (lf 53332689952801) (lf 3178801)) (node (lf 99517413531813) (lf 1695823) (lf 132506789388457) (lf 10469269532)) (node (lf 12819243183) (lf 14430134419) (lf 508967238281003056) (lf 1597620))) (node (node (node (lf 92919001325701) (lf 131956831289446) (lf 92919001325701) (lf 92919001325701)) (lf 864796144299262110) (lf 121510330736797) (lf 9445872513899808129212)) (node (lf 118207768879251) (lf 44535120453701) (lf 15504023779) (lf 3318163)) (node (lf 127004935774343) (lf 13893165199) (lf 68727060930661) (lf 11275583518)) (node (lf 106114751783057) (lf 122610110881943) (lf 1007733) (lf 15033958496)))) (node (node (node (node (lf 1597573) (lf 16913031292) (lf 1597573) (lf 1597573)) (lf 516119) (lf 1008925627905638600) (lf 1859795)) (node (lf 113809185431687) (lf 1859779) (lf 52232909938719) (lf 141304358904033)) (node (lf 981886983818403986) (lf 1794253) (lf 495453140528185382) (lf 109960827043856)) (node (lf 128655344124076) (lf 114912858284177) (lf 9298226494919463764140) (lf 13422362659))) (node (node (node (lf 1351813) (lf 14227955796) (lf 1351813) (lf 1351813)) (lf 106115557187765) (lf 53332555816989) (lf 17114783975)) (node (lf 936845489248239752) (lf 125908377247941) (lf 122610245099679) (lf 3350935)) (node (lf 999903581552427150) (lf 3984911095072614285324) (lf 7047274569) (lf 13423018056)) (node (lf 12684992653) (lf 8855446076609906966672) (lf 140203907735727) (lf 14228455508))) (node (node (node (lf 13356032135) (lf 15772418144) (lf 13356032135) (lf 13356032135)) (lf 1564735) (lf 139103322218715) (lf 563017031416119388)) (node (lf 12147990661) (lf 127007486189767) (lf 53332488618016) (lf 3178821)) (node (lf 125906229469349) (lf 6375989319) (lf 1080992019110461608) (lf 13087506460)) (node (lf 16040452263) (lf 63777379336260) (lf 132507192107185) (lf 15033860192))) (node (node (node (lf 110511187435657) (lf 16912449643) (lf 110511187435657) (lf 110511187435657)) (lf 141300197744817) (lf 8265136760400524181660) (lf 69827243663455)) (node (lf 118208171532435) (lf 468418346611163144) (lf 4280131071041755430980) (lf 3309933)) (node (lf 97318121824421) (lf 8781650092566125265038) (lf 68727060930605) (lf 109961766567966)) (node (lf 106114751766673) (lf 9076798002144061571270) (lf 1007699) (lf 1925312)))) (node (node (node (node (lf 106662426886276) (lf 123158724870216) (lf 106662426886276) (lf 106662426886276)) (lf 1531963) (lf 6376104027) (lf 1024117)) (node (lf 96217938911367) (lf 55531042054213) (lf 69825364418591) (lf 141304224686273)) (node (lf 414364153013288972) (lf 1925327) (lf 9076870068535266394310) (lf 15771762704)) (node (lf 7315267629) (lf 123709085556937) (lf 62129856897071) (lf 15301640227))) (node (node (node (lf 4764803079) (lf 139652204838996) (lf 4764803079) (lf 4764803079)) (lf 139100906021021) (lf 53332555767885) (lf 8523849851)) (node (lf 1728659) (lf 8412670172895966150788) (lf 140202699579551) (lf 3211553)) (node (lf 53328528777233) (lf 14027432077) (lf 7584161865) (lf 15302066276)) (node (lf 1433647) (lf 5839167571) (lf 140203773255855) (lf 15436415078))) (node (node (node (lf 84122371432583) (lf 126459138850916) (lf 84122371432583) (lf 84122371432583)) (lf 8523341855) (lf 139103053766813) (lf 563013732344234044)) (node (lf 954848893111255172) (lf 127008023109831) (lf 1013431976714764496) (lf 3162443)) (node (lf 810742502202318980) (lf 7449731087) (lf 909419) (lf 123155772080156)) (node (lf 8781505959783715618958) (lf 9003002018649834406084) (lf 132507057660081) (lf 1925300))) (node (node (node (lf 7379454313395251101828) (lf 138554572243056) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 140750441922748) (lf 9298167940976408625308) (lf 69827176415294)) (node (lf 10268893321) (lf 114912455598217) (lf 9003074085041039229124) (lf 3342703)) (node (lf 1044931881915957412) (lf 62128917192783) (lf 110016824881924623630434348) (lf 125354929586206)) (node (lf 132503030800529) (lf 9076798002144061472918) (lf 2023669) (lf 13423370312)))) (node (node (node (node (lf 4630814725) (lf 15772221512) (lf 4630814725) (lf 4630814725)) (lf 12685107355) (lf 16846135515) (lf 8389566549)) (node (lf 1187857) (lf 55531042021381) (lf 140202833862875) (lf 1157564759124345024)) (node (lf 14832345229) (lf 1679437) (lf 9076870068535266164902) (lf 10470227996)) (node (lf 7315234829) (lf 123709085556881) (lf 69826438291503) (lf 16107044899))) (node (node (node (lf 10134560903) (lf 14362173526) (lf 10134560903) (lf 10134560903)) (lf 106115557073053) (lf 53332555702301) (lf 8523833403)) (node (lf 12147990675) (lf 56630687899719) (lf 9371954918371161129118) (lf 3195179)) (node (lf 417827) (lf 15906611405) (lf 132506789404873) (lf 16107372656)) (node (lf 4228243495) (lf 5839151123) (lf 1974385) (lf 16912810108))) (node (node (node (lf 110511187370119) (lf 138553766936676) (lf 110511187370119) (lf 110511187370119)) (lf 140200686117039) (lf 139103322218701) (lf 139104127525053)) (node (lf 2080563207) (lf 7896134315035445444742) (lf 1153045214430691536) (lf 3293515)) (node (lf 6912598055) (lf 16040730831) (lf 1958123) (lf 131951865233436)) (node (lf 1369121227842879504) (lf 47834259308566) (lf 8892402629997261095088) (lf 1597632))) (node (node (lf 95117487743109) (lf 1597507) (lf 53332690034719) (lf 9445881521099734106302)) (node (lf 50029859676187) (lf 7969930299079227113608) (lf 9003074083391570215076) (lf 10201726992)) (node (lf 1044931881915941000) (lf 62128917192781) (lf 132507057823917) (lf 131951999451166)) (node (lf 417811) (lf 119311441764505) (lf 2007219) (lf 14362894422))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1597547) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16443154597) (lf 123709622493337) (lf 2056419)) (node (lf 918828892453707908) (lf 1614019) (lf 53332689936415) (lf 141304359002353)) (node (lf 120409073901723) (lf 12175328519692063703106) (lf 495453140528414790) (lf 12080775184)) (node (lf 1532079) (lf 62128917192721) (lf 139104127393965) (lf 1572899))) (node (node (node (lf 1155205) (lf 123159530176596) (lf 1155205) (lf 1155205)) (lf 68723570860061) (lf 1810525) (lf 16443547861)) (node (lf 936828446616682632) (lf 112713432342661) (lf 140202833862863) (lf 3227907)) (node (lf 999886538786652302) (lf 7315497029) (lf 57731273498697) (lf 1573016)) (node (lf 12684992677) (lf 8855446076609906966728) (lf 132507192058063) (lf 1376323))) (node (node (node (lf 13355835527) (lf 125359358771296) (lf 13355835527) (lf 13355835527)) (lf 139100905906333) (lf 68725718491165) (lf 17114816699)) (node (lf 12147957893) (lf 98531217785703672605851654) (lf 53332622934096) (lf 3211569)) (node (lf 95119098552453) (lf 5436465223) (lf 128108474212521) (lf 11275567132)) (node (lf 16040468655) (lf 1744981) (lf 508967238012370992) (lf 13423247432))) (node (node (node (lf 110511187370117) (lf 139653412798566) (lf 110511187370117) (lf 110511187370117)) (lf 1144019321196232862) (lf 139103053717661) (lf 9335178535360133824700)) (node (lf 87421443301511) (lf 468418346611163204) (lf 1053968771944571074) (lf 3309923)) (node (lf 127005338427527) (lf 16040845519) (lf 62129722662989) (lf 12080889886)) (node (lf 132504104607919) (lf 122609976533143) (lf 958563) (lf 15302393956)))) (node (node (node (node (lf 1204359) (lf 17047249022) (lf 1204359) (lf 1204359)) (lf 4228276247) (lf 1008925627905638552) (lf 1859763)) (node (lf 96217938927759) (lf 1613893) (lf 69825364451359) (lf 141304358904001)) (node (lf 1286173) (lf 1925325) (lf 131407277777095) (lf 116557896908816)) (node (lf 1417261) (lf 132506252353743) (lf 1957999) (lf 14227767331))) (node (node (node (lf 1613957) (lf 15772319828) (lf 1613957) (lf 1613957)) (lf 106115557187741) (lf 68725718605909) (lf 17114783959)) (node (lf 1237139) (lf 125908377182341) (lf 140202699612319) (lf 3211529)) (node (lf 8191210140077751713934) (lf 14027432133) (lf 7584161893) (lf 14228324436)) (node (lf 15906349229) (lf 8855446076609906933904) (lf 132507191861423) (lf 14362673238))) (node (node (node (lf 7305658333200028598407) (lf 131956428636256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8523341883) (lf 123709890977949) (lf 563017031416119356)) (node (lf 14295670941) (lf 127008023060679) (lf 123709890961617) (lf 3211591)) (node (lf 125905424130181) (lf 7449731143) (lf 1080992018976014504) (lf 109961632350236)) (node (lf 12819226767) (lf 63777849122884) (lf 141303419363505) (lf 15302295652))) (node (node (node (lf 110512261177481) (lf 16913358972) (lf 110512261177481) (lf 110512261177481)) (lf 141300197728433) (lf 9298167940976811344028) (lf 69826438225983)) (node (lf 118208171532423) (lf 468418346611146760) (lf 4280131071041755430948) (lf 3342701)) (node (lf 128104984289447) (lf 1712209) (lf 68726792429645) (lf 116558836432926)) (node (lf 132504104607917) (lf 8191327264458147414166) (lf 1007667) (lf 16107700336)))) (node (node (node (node (lf 2483101701) (lf 125357748158536) (lf 2483101701) (lf 2483101701)) (lf 4228358203) (lf 4501428942933745877018) (lf 958565)) (node (lf 113810124955783) (lf 46734143692805) (lf 69825364353055) (lf 141304224555201)) (node (lf 414364153214640140) (lf 1794243) (lf 9076870068535266394278) (lf 131951059927056)) (node (lf 4094009381) (lf 132505178579145) (lf 69826572574799) (lf 15435874339))) (node (node (node (lf 4764917767) (lf 123159664394326) (lf 4764917767) (lf 4764917767)) (lf 106115557138605) (lf 68725987057749) (lf 8389615707)) (node (lf 10537345171) (lf 1630279) (lf 140202699514015) (lf 3326241)) (node (lf 1297054836638056464) (lf 14832738501) (lf 132506789404901) (lf 15436284006)) (node (lf 3288719399) (lf 6107603027) (lf 9372026984762366017742) (lf 1376363))) (node (node (node (lf 92918464454791) (lf 15301697636) (lf 92918464454791) (lf 92918464454791)) (lf 106115691405471) (lf 123709890928845) (lf 141304224653501)) (node (lf 954862087519223940) (lf 118211393151111) (lf 1153045214564942040) (lf 3195211)) (node (lf 1026915284316102788) (lf 4058707078566841466894) (lf 876643) (lf 125354795368476)) (node (lf 1450033) (lf 1761367) (lf 141303419314385) (lf 16107602032))) (node (node (node (lf 42333143965709) (lf 139654083887216) (lf 42333143965709) (lf 42333143965709)) (lf 1153027620231151792) (lf 1826911) (lf 69826371108926)) (node (lf 14563877015) (lf 119310502109321) (lf 9003074085041039229092) (lf 3252619)) (node (lf 8560081976655523119240) (lf 53331750412305) (lf 110016824868412175078228012) (lf 126454441230366)) (node (lf 132504104607889) (lf 9076798001593970114710) (lf 2056437) (lf 14227767363)))) (node (node (node (node (lf 9463472261) (lf 131954818023496) (lf 9463472261) (lf 9463472261)) (lf 12819325083) (lf 14832853147) (lf 7852564565)) (node (lf 26940249612297) (lf 97926090784102505085681668) (lf 123710025195679) (lf 1157564759124213952)) (node (lf 990895282651873420) (lf 5436448837) (lf 9076870067985174806694) (lf 10604445726)) (node (lf 11879686309) (lf 132506252353737) (lf 69826438094895) (lf 16912449571))) (node (node (node (lf 11208302727) (lf 15772336214) (lf 11208302727) (lf 11208302727)) (lf 139101174472877) (lf 68725987057693) (lf 17114833147)) (node (lf 14295670931) (lf 47833655336967) (lf 9371950412022486253726) (lf 3244331)) (node (lf 811043) (lf 14832738445) (lf 132506789404841) (lf 16912679036)) (node (lf 7449468967) (lf 14430150867) (lf 62129856946257) (lf 17047027838))) (node (node (node (lf 110512261111943) (lf 139653278580836) (lf 110512261111943) (lf 110512261111943)) (lf 140200686117023) (lf 123709890863261) (lf 9445872513900345131228)) (node (lf 5838725143) (lf 8486430125394151096454) (lf 1859683) (lf 3342667)) (node (lf 6912532487) (lf 14027448463) (lf 1925347) (lf 138548935098396)) (node (lf 106114751783081) (lf 51682885550102) (lf 9445818464107209818288) (lf 13423345736))) (node (node (lf 112710479126669) (lf 565315) (lf 53332690001999) (lf 9445881521099733975230)) (node (lf 10404369013426501148690) (lf 8560226109437932765320) (lf 9003074085041038983332) (lf 85771570872336)) (node (lf 10994736881380318609442) (lf 53331750395921) (lf 139104396091597) (lf 138549069316126)) (node (lf 12550840499) (lf 123709622509769) (lf 2056439) (lf 15033983072))))) (node (node (node (node (node (lf 1106053) (lf 1925315) (lf 1106053) (lf 1106053)) (lf 1098981675319574692) (lf 119311307448473) (lf 2056403)) (node (lf 87420906365063) (lf 1630403) (lf 69825498701855) (lf 141304359002337)) (node (lf 837756402579759250) (lf 1695949) (lf 495453140528414758) (lf 12886081552)) (node (lf 1925295) (lf 123709085573321) (lf 8855504637150434525356) (lf 548899))) (node (node (node (lf 11074117765) (lf 125358553464916) (lf 11074117765) (lf 11074117765)) (lf 68723570745373) (lf 53332555817045) (lf 16443547829)) (node (lf 936845489248256140) (lf 125908377215173) (lf 140202833862815) (lf 3252619)) (node (lf 999903581552459926) (lf 7315628109) (lf 7584161895) (lf 1245251)) (node (lf 11611185293) (lf 8265082710607389065360) (lf 132507192058031) (lf 1597608))) (node (node (node (lf 11208417415) (lf 126458870415456) (lf 11208417415) (lf 11208417415)) (lf 7084401006900703232156) (lf 105181121517887267174711324) (lf 16846119099)) (node (lf 14295441541) (lf 98531217821735768159698950) (lf 53332622934048) (lf 3178813)) (node (lf 125905692598437) (lf 6376005711) (lf 132506789159081) (lf 12080873500)) (node (lf 12819226791) (lf 522468140014780484) (lf 508966138500743216) (lf 14228553812))) (node (node (node (lf 110512261111941) (lf 16107044971) (lf 110512261111941) (lf 110512261111941)) (lf 106115691421873) (lf 139103053652125) (lf 9445872510601273245884)) (node (lf 118208171548823) (lf 360328107062231048) (lf 1876069) (lf 3342691)) (node (lf 95668787273862) (lf 14966972559) (lf 62129722662957) (lf 12886196254)) (node (lf 106114751766697) (lf 135804653068439) (lf 958547) (lf 15436611686)))) (node (node (node (node (lf 1597575) (lf 116561655005256) (lf 1597575) (lf 1597575)) (lf 4228177943) (lf 1008925627771322520) (lf 1728691)) (node (lf 113810124972175) (lf 46734412161093) (lf 69825364418639) (lf 141304358772929)) (node (lf 33537319477275) (lf 1695939) (lf 131407277777063) (lf 117657408552976)) (node (lf 3288703013) (lf 123709085573265) (lf 69826572574823) (lf 14362001443))) (node (node (node (lf 13221798021) (lf 131955623329876) (lf 13221798021) (lf 13221798021)) (lf 139101174472891) (lf 51133398294557) (lf 16577781975)) (node (lf 1269907) (lf 7822338331541218279556) (lf 140202699579599) (lf 3326221)) (node (lf 53328528793629) (lf 14832771277) (lf 62129454227529) (lf 14362542166)) (node (lf 15906218125) (lf 8855446076609772716176) (lf 140203773452495) (lf 15033761888))) (node (node (node (lf 1122313) (lf 138553498501216) (lf 1122313) (lf 1122313)) (lf 69823216705567) (lf 139103053766869) (lf 563017031415988284)) (node (lf 14295670917) (lf 118210990497927) (lf 141302345474257) (lf 3227975)) (node (lf 125906229502117) (lf 5302181903) (lf 1925227) (lf 116558702215196)) (node (lf 16040583343) (lf 14832836821) (lf 132507191877809) (lf 15436513382))) (node (node (node (lf 110512261243017) (lf 17046683755) (lf 110512261243017) (lf 110512261243017)) (lf 106115624304816) (lf 9298167940976811278492) (lf 69827176546398)) (node (lf 711652314142883974) (lf 114912455614661) (lf 4280113054993776934948) (lf 3211631)) (node (lf 128104984289445) (lf 53331750412361) (lf 68726792429613) (lf 117658348077086)) (node (lf 106114751733905) (lf 9076798002144061571222) (lf 811091) (lf 16913006716)))) (node (node (node (node (lf 4630585349) (lf 126457259802696) (lf 4630585349) (lf 4630585349)) (lf 8254906427) (lf 14967087323) (lf 958549)) (node (lf 927837190414786694) (lf 55530236715013) (lf 105785658223678075989245982) (lf 141303419248833)) (node (lf 12684861595) (lf 1925339) (lf 8781695141208057757862) (lf 138548129792016)) (node (lf 7315234853) (lf 114912724066449) (lf 69826572574767) (lf 876579))) (node (node (node (lf 4765048839) (lf 125358687682646) (lf 4765048839) (lf 4765048839)) (lf 106115557138589) (lf 53332555767837) (lf 8389615675)) (node (lf 12147957907) (lf 47834058006599) (lf 9371954918371161194702) (lf 3227941)) (node (lf 303139) (lf 15906480325) (lf 128108608659657) (lf 1245291)) (node (lf 4228259887) (lf 5704933395) (lf 8855513644349823500462) (lf 1925288))) (node (node (node (lf 110510650499207) (lf 15772450916) (lf 110510650499207) (lf 110510650499207)) (lf 140200686117051) (lf 139103322218709) (lf 141304224522429)) (node (lf 1237015) (lf 127007486173319) (lf 1153045214564942032) (lf 3244363)) (node (lf 1026919682631049348) (lf 14027448519) (lf 1007723) (lf 126454307012636)) (node (lf 62125695688721) (lf 51682885648454) (lf 9445818464107210014928) (lf 16912908412))) (node (node (node (lf 9887797121270329483268) (lf 139654889193596) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 140750441922736) (lf 53332690034775) (lf 141304358756543)) (node (lf 14563877001) (lf 128107668971721) (lf 8707908163813707907236) (lf 3187075)) (node (lf 1044928033423917192) (lf 53331750395977) (lf 139104396091621) (lf 10604077086)) (node (lf 8855234388183685070992) (lf 123709622509781) (lf 2007267) (lf 14228676692)))) (node (node (node (node (lf 1122437) (lf 138551887888456) (lf 1122437) (lf 1122437)) (lf 16845889723) (lf 14967070931) (lf 16980549861)) (node (lf 114908697059465) (lf 97926681115943859833552900) (lf 123710025162959) (lf 1157564758318907584)) (node (lf 1302559) (lf 6241787981) (lf 1908841) (lf 1245219)) (node (lf 12685025453) (lf 123709085524113) (lf 110620845065368920025317422) (lf 17046683683))) (node (node (node (lf 13355786375) (lf 131955757547606) (lf 13355786375) (lf 13355786375)) (lf 139101174472861) (lf 68725718556749) (lf 16980599003)) (node (lf 10537345157) (lf 56630687948871) (lf 1843297) (lf 3309867)) (node (lf 1351717) (lf 15906480269) (lf 128108608430249) (lf 17046896766)) (node (lf 7449600047) (lf 14698586323) (lf 62129856946225) (lf 1573044))) (node (node (node (lf 84122371432581) (lf 15435915366) (lf 84122371432581) (lf 84122371432581)) (lf 140200551866527) (lf 139103322218653) (lf 9445872513900345131196)) (node (lf 5838659591) (lf 8486466157489704943750) (lf 6913040483) (lf 3277149)) (node (lf 96218610196615) (lf 14966972615) (lf 2056427) (lf 139648446742556)) (node (lf 97318524493969) (lf 119311441748167) (lf 9445818464106941382832) (lf 14228652116))) (node (node (lf 112711552868493) (lf 581699) (lf 69825498701911) (lf 9445881521099197104318)) (node (lf 87421711769747) (lf 8560262138234951729288) (lf 1892455) (lf 86871082516496)) (node (lf 1433773) (lf 62128917192777) (lf 139104396091565) (lf 139648580960286)) (node (lf 12148170899) (lf 123709622509721) (lf 2023651) (lf 15302418532))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf5a43cc2bb07ad 0x19ca15fc2bf08fa 0x21f6129887b8c66 0xf1a43fc3b307b1) (w 0x62a440c64b0bd6 0x19ca441c25704b6 0x14fc17e48858bd6 0x222634784da910f)) (q (w 0x198e33385f50cc5 0x199e31684af07d5 0x21f2445c2bb07b9 0x17dc27e488d890e) (w 0x163c33844f789ee 0x1804303867889fb 0x15dc01682b0911f 0x188431f865d07a6))) (q (q (w 0x18f432e42b1877e 0xecc1e448918c42 0x225631683ee9127 0x18cc327489781ce) (w 0x38407280129133 0xecc06e83da9137 0xfb430083f2913b 0xfce24f82c907db)) (q (w 0x1f543eb85770f99 0x20c42bb8826913f 0x17f432e48a1905e 0x95412c818a9147) (w 0x229e26f8504914b 0x22a63e284070f8d 0x22ae31e86890cc1 0x1982456c6f90da9)))) (q (q (q (w 0x8e445548af8c7a 0x1c9439e873f0c52 0x188c45548b18e5a 0x1a3c26a48b38472) (w 0x204c2038824916b 0x1024202880e916f 0x149c2e248b7916e 0x204c20088349173)) (q (w 0xffc20488109177 0x17bc27748bb9176 0x22fe1668518917b 0x19ba460c2cd07e1) (w 0x128c1f748c38c66 0xf5c2f5866e918b 0xf3630b83cc918f 0xf2a464c2a107a5))) (q (q (w 0x10243f148cb8c2e 0x18cc33848cd8fba 0x234631e865e919f 0x50c0a588570315) (w 0x235616783ec91a7 0x1d3a457c687115d 0x62a46bc7470192 0x220c41948d983ce)) (q (w 0x7c413c48db905a 0x237e1ce84da91bb 0x23863a684090ea5 0x1eac471c0c90f41) (w 0x239e06487c491cb 0x15dc33148e9901e 0x23b631087c691d7 0x23be3ec80c91065))))) (q (q (q (q (w 0x20ba476c62311d9 0x19ca478c7d50192 0x1b8c36d48f38c62 0x23d60be83050d7e) (w 0x23de2ad85ab0315 0x231a47cc22f047a 0x9c21a7c34f06a6 0xb3c009435383e2)) (q (w 0x188c11c8660918f 0x23f612e827691f7 0x1b060be86ab0d81 0x5da47fc5f907e1) (w 0x97409549018096 0x241644182709207 0x241e12186230cc1 0x225a484c6410315))) (q (q (w 0x30c3e348978966 0x235e46b80c11217 0x243617f832d0601 0x198a487c19d0315) (w 0x244e23389118afa 0x245639d852d0e65 0x231a48bc4350e79 0x7c40bd48c7850e)) (q (w 0x246e26f84ee9233 0xfb248ec49911a9 0x18e4339491f8946 0x248e31f84229243) (w 0x5f2492c45b09a1 0x163c33a46bf8d7e 0x14fc0b18178924f 0x24ae34b85de9253)))) (q (q (q (w 0xd7c20b83350631 0x14121afc4d909b6 0x5ea496c4df0b1e 0x9da497c1e70286) (w 0x129c481493183e2 0x24ce44283d89207 0x38c3b4c7690025 0x1dba49ac0e701d2)) (q (w 0x24d649a87fb1136 0x226e3fb889b0ed9 0x24de2a381f102f1 0x204249cc23f04f1) (w 0x1c3a49dc2d30596 0x39c095493d8152 0x25063238610927f 0x167c18288ad0ddd))) (q (q (w 0x251631e86789287 0x16224a3c6f50d49 0x252627984f90352 0x16240d181a902f5) (w 0x8c4120818a9297 0x144a386d6929b 0x17a42764947860a 0x254623f83d6929f)) (q (w 0x254e08184530845 0x18424aac58109e5 0x62a4abc2010c82 0x1aa2119c233048a) (w 0x17bc27542458d56 0x23ca355c3c70d53 0xecc1eb49598496 0x2576319864a92b7)))))) (q (q (q (q (q (w 0x1f724afc63f0c21 0x132a4b0c7e50526 0x68c2eb496386fe 0x19140c549658bbe) (w 0x9dc11d88a492cf 0xe14264496984f2 0x25b614983c692d7 0x192a4b7c36d0995)) (q (w 0x1a9400249718ac2 0x70413846a58d4e 0xcc42c546a7838e 0x193a4b9c5d90bbe) (w 0xf044a049758446 0x1f1414987cc9283 0x25e6192864a92ef 0x19c24bdc1610315))) (q (q (w 0x16fc4bec26f0496 0xa5440a45bf83aa 0x7bc137497f8536 0x260e1bf87b89303) (w 0x5f24c2c3810995 0x17ac32546bd8d7a 0x17a427549878792 0x1b5e36b83049313)) (q (w 0x193a4c5c22b0315 0x263e1e3898d8bd6 0x2646149852f05c9 0x1c2a4abc3c312ad) (w 0x13d24c9c37f070a 0x17b433949958b06 0x265e21983c68bdb 0x1d744ccc4370791)))) (q (q (q (w 0x2676111826e9337 0x256a4cfc437098d 0x157c4b349a188fe 0x268e0b5826e92cf) (w 0x1db24d2c63d0cf5 0xab427c49a7890e 0x26ae2b1864a9353 0xdfc41049ad8c32)) (q (w 0x1eb423f87bc935f 0x26ce12f86829363 0x28c054807d0749 0x26de21b8892936b) (w 0x2a24dcc05f0149 0x4bc26349bb80d2 0x26fe212864a937b 0x125c18288ad0dc1))) (q (q (w 0x1b8603c89b8892f 0x25a456c6451365 0x8d44c549b38392 0x26e60f989ba9317) (w 0x17624ddc133098d 0x1f224e0c5df0662 0x17bc28249c387d6 0x78c4c549c587b6)) (q (w 0x220a4e3c27704e6 0x8e432f82730b06 0x7ac44149c98c7a 0x81a4e5c27304f2) (w 0x68c32f8609033a 0x273e04680a8939b 0xf224e8c58f0cdd 0xe742a549d38886))))) (q (q (q (q (w 0x27561fe82fb05fe 0xfaa4ebc5b10315 0x12641f549d9893e 0x22f41e549db8782) (w 0x17824eec61d0526 0x262a287c5dd0a1e 0x62a4efc23910da 0x19f24f0c22d0476)) (q (w 0x18741e549e3894e 0x279e26f850693cb 0x27a631984430c9d 0x55410349eb8c36) (w 0x23d24f6c18103fa 0x14224f7c5990b36 0xf407c49f18bde 0x27d62c7850693e7))) (q (q (w 0x9da4fbc49310f9 0xe4c26d49f983ca 0x22924fec45b13f7 0x27fe139827903da) (w 0x1362500c38d09b1 0x127c26c4a038946 0x158c3264a05871a 0x2826125887a940f)) (q (w 0x210443b84930ef9 0x283600f80f89417 0x2294507c1c104ed 0x2292508c2351316) (w 0x284e139827903d6 0x22940f1808d03a5 0x284c11a898b1422 0x137c15d85089423)))) (q (q (q (w 0x285e3098898942b 0x88250cc9f107b5 0x27c41eb4a1b8202 0x184c1e449f18576) (w 0x59a50ec4430766 0x197a0b3c1c7008e 0x163c4144a1f8aee 0xaec1ed4a21905e)) (q (w 0x243e0e1890e9447 0x274a512c03f0a31 0x163c46149d38c2e 0x273e13689ce944f) (w 0x81a514c49310fd 0x1462306c5f70c1a 0x183427a4a2b8c56 0x28be19884da945b))) (q (q (w 0x28c62a0839d0bbd 0x12519c33f0109 0x12641f64245848a 0x28de25083ec946b) (w 0x138c29a862f0a31 0x28ee1c185c69473 0x142a51ec0dd0ef5 0x2340954a3f8576)) (q (w 0x290e04380a89483 0xc02522c47510fd 0x128444a4a4785a2 0x2400380f09493) (w 0x3c62c785c28013 0x1f9a525c58d0d05 0x137c2844a4d8576 0x15843188664949f))))))) (q (q (q (q (q (q (w 0x294e047836a94a3 0xc0252ac9670cf5 0x28a52bc39d0a76 0x9da52cc03d0086) (w 0x1c0694a5b914a 0xe0c37d40d3801a 0x8f4117818a94bb 0x2986271851294bf)) (q (w 0x259a52bc2d114ad 0x298e340867d0b56 0x299611a81ed04f1 0x19f2533c60509f5) (w 0x29a64b3818b04be 0x19fe33f85fd0d01 0x1a064e689090cc1 0x16d24d9c0431365))) (q (q (w 0xa1c16f45b58ab6 0x16de2ad85b685bf 0x139216ec28705b9 0xa1c16d44e58516) (w 0xace14282b285b7 0xfca157c285055d 0x156c2dc43f387fa 0x161e2ac85868b73)) (q (w 0x162a2c4c5590b11 0x15442ba458b8ab2 0x15ce2a885728aeb 0xa7a2b8c5510ae1) (w 0x9fc161429f84fa 0xb1e13f82c68587 0x502162c27f0589 0x154c2d04141826e)))) (q (q (q (w 0xa7613e829c8b43 0x13822cfc5530b3d 0x17449444e18aaa 0x265630f89949253) (w 0x28524d4c6251351 0x9044e64a158a4a 0xd7e142835e939b 0xac24a5c5591295)) (q (w 0x123c1a742b1862a 0x27be2a989ee869f 0x2722535c52113cd 0x1a8c00249c98c3e) (w 0x1a8e35c817c800b 0xc120bec6bb02f9 0x1b5418246b98da6 0x1b4e36c83048d77))) (q (q (w 0xc1236ac6db0609 0x1b9c27043058dba 0x138637284e08db3 0x1ae2351c6f70d45) (w 0x1be400246b98dee 0x5f637c817c800b 0x1ada35dc6f90d75 0x1bd436746b78dea)) (q (w 0x1b4e37886d28d9f 0x1b52368c6e30da1 0x1b2435846d58dc6 0x1abe36486ae8d63) (w 0x4a35ac6c90d69 0xc3c00946c9900e 0xa261448012861f 0x4a142c2850025))))) (q (q (q (q (w 0x201400946db8f12 0x9ee13d80128dbb 0x4a143c2870025 0xc24009428b8516) (w 0xc5618a80128613 0x4a371c7a70025 0x1fcc00946e58ffe 0x1bc63fb80128dcf)) (q (w 0x4a37ac7db0025 0x203400946f79016 0x1e2640480128df3 0x4a3d3c7fb0025) (w 0x1ca400947db9002 0x1fce3fe80128e53 0x4a3e1c7c30025 0x1d2c00947098e12))) (q (q (w 0x4600883188027 0xc62005c00b0631 0x4f436c400f801e 0x138609e84e08633) (w 0xac236cc6231399 0x1a244e442b18616 0x1fde02d8a568e97 0x281a3fdc2a90605)) (q (w 0x129400747fd8c32 0x6b433047ff8936 0x55a402c5871003 0x14fc4948177033a) (w 0x151c180419d82c6 0x18544134807873a 0x73c13148098c2e 0x202e31e89450cfa)))) (q (q (q (w 0xa4403a83790655 0x1f3a03ac56d088a 0x2082195c7d50b1e 0x1f321bcc85d0526) (w 0x21d2406c7d50a5a 0x21724e4c85d0a5a 0x1daa4e6c8210a62 0x2052503c7730a62)) (q (w 0x218a52bc52d0a66 0x1972536c5230a5a 0xe342684805900a 0x29c630a87cc94df) (w 0x29ce3e285310f99 0x124c53ac0dd10fd 0x28ee2998a3a94ef 0x28a53cc58d0ce1))) (q (q (w 0x81a53dc1c3039a 0x27b40fe8a7d8056 0x1b640e1818b13db 0x192a53fc27904e6) (w 0x2a0630c84ed0bd2 0x251e1db83b5128d 0x132a541c37f05d9 0x4fc2774a8586f6)) (q (w 0xcec0d48586950f 0x180c32f8661040e 0x68c4844a898bfa 0x19f2484c6630cc2) (w 0x188c53f4a8b8c7a 0x78c0c54a7f8472 0x92c13741eb83d6 0x2a3e23c8920951b)))))) (q (q (q (q (q (w 0x2a461b9837b0609 0x1992549c6390829 0x15942e04a958c12 0x2a6630383f0952f) (w 0x19cc21286310cc1 0x154c2e14a9b898a 0xf044a94a9d8aa2 0x15d24a9c63f0956)) (q (w 0xf1a54fc6d50dd6 0x11e42634aa1884e 0x2a2a552c4271547 0xcec2c34aa78c5a) (w 0x2a162198a849553 0x1a24259825d154d 0x2a8e2158aa29557 0x19d2556c3390109))) (q (q (w 0x2ac61298aaf890e 0x199a559c33b0cc1 0x11844644ab58592 0x3c00886f4956f) (w 0x29443374ab98016 0x3c37c4a518b82 0x2aa55dc8710016 0x290a55ec07900c2)) (q (w 0x15842e04a4380ae 0x2b0612e8274957f 0x1e4a561c24f0ce5 0x2b1609b813d09da) (w 0x2352563c58f0b81 0x158c27548d581da 0x155c326886a9593 0x1b1c1144acb8aa2)))) (q (q (q (w 0x158c21a8a808453 0x2b362ab864a8d8f 0x2b3e11286370c9d 0x19c2568c62d0d05) (w 0xf1a569c1b70372 0x19d256ac28104fa 0x23420dbc1b70372 0x1ba42b941b98d12)) (q (w 0x2b0256bc5510d72 0xb341f54ac18d1a 0x1a144a24ad98c5e 0x2b763428aa695b7) (w 0x2b7e2ad81cb1299 0x1aaa566c5511599 0x1fc2570c56d0532 0x251a571c7670966))) (q (q (w 0x2b541e483cd0532 0x8e411b875c95ab 0x2b9e2d185de95cb 0x21ba574c4df09d5) (w 0x2bae43587e91166 0x2bb634286890fd9 0x2bb43f8869310e9 0x1fbc346887695db)) (q (w 0x13aa576caed10e6 0x18a44184aef864e 0x2bce166851295e3 0xbf257ac5a30a76) (w 0xd243374af78742 0x193257cc4830992 0xa1257dc56f0322 0x253c57d4afd805e))))) (q (q (q (q (w 0x15fc0aa494f8ade 0x4400786e482ab 0x121c43d4afb8016 0x2bc63118af095ff) (w 0x13aa55cc7eb1571 0x19c22aac5510aaa 0x15fc4684b018c76 0xa1a581c6230482)) (q (w 0x7b413a4b058022 0x2c1e346825d14c6 0x66436a86eb0ae1 0x167e379859e8dd7) (w 0x1e9a379c6cf0dad 0x20f4008800b001e 0x2c2e32086649613 0x2c36346888314c5))) (q (q (w 0x7b40f2888314a9 0x223c1f54a558d1a 0xfe41de8ad8961f 0x2c4e15a83ec9623) (w 0x14ec58ac2cd0601 0x2c66320865e962f 0xf1c274c4e90c95 0x25140e78a689637)) (q (w 0x197a58ecb03154e 0x2c7e0c5894d0afe 0x3ba590c3c307e9 0x2c8e1f783eb0092) (w 0x2bf2592c487098d 0x11e436a4b27801e 0x11e436b4b298906 0x24ec28d4b2b8906)))) (q (q (q (w 0xed4550493b8b4a 0x21c40088aba9543 0x2cb62b185c69577 0xe92597c425098d) (w 0x73c4c54b3186ae 0x28465098a11138e 0x284e0f681e50315 0x21c2599c3810991)) (q (w 0x2cd62ad855f0cf2 0x9c2581cb031105 0x158c3554b379426 0x9e2355c61d086a) (w 0xb3c5824b3983ea 0x3c3c44b058592 0xa1a59dc8690022 0xa941814b3d817a))) (q (q (w 0x243415982fe967f 0x13962ae84e49683 0x2d0e180802305f1 0x16da5a2c2b305f1) (w 0x2a9c4a28b47839e 0x2d2601d82fa954f 0x184152839705f5 0xa961e1828880c3)) (q (w 0x2d2e2be84611121 0x2cda5a6c6a51655 0x5541034b3793da 0x17f4301865f14fa) (w 0x2d3e1ad85b882ab 0x1864148856d09d5 0xde01b82c296a3 0x22025a9c2cf0511)))))))) (q (q (q (q (q (q (q (w 0x2d5630c856d0532 0x2d5e1a483450a09 0x16825acc2b505c9 0x168c2ed45a18dde) (w 0x121426446ef8a7a 0x2d7625483ea96b7 0xb7257ac62d15e9 0x131a286c50d06c2)) (q (w 0x3143714b5f8902 0x11cc185846c96c3 0x1d1421b88e488db 0x7404244738182) (w 0x136200ec0a70152 0x73404b4b63870e 0x2625b2c127024a 0x2d9e1b381cd0082))) (q (q (w 0x9419e811b0109 0x46e05280a90342 0x136426d80f916ce 0x686204839f00d6) (w 0xcf63db8a7f0f41 0x3e405b805b0dc5 0x15dc10f865e96cf 0x70c36c81f70316)) (q (w 0x187c3db823904f2 0xcf40d087a116d3 0x2d9a0d0c7a30d2a 0x28743d64b67818a) (w 0x2dae3a286e301d2 0x2d9c47280c1016e 0x1eec20487a1018a 0x291433f41a18342)))) (q (q (q (w 0x9cc13b898b038a 0x1eb44fb87bd0d1e 0x35c37180e90f46 0x23940628b67016e) (w 0x1d8c20487b70f42 0x8e43d04a458342 0x1e8c34a827316db 0x6860d08a450f76)) (q (w 0x2d9c07080e50dc5 0x10240d087a1018a 0x2916348865c8343 0x46a5b3c5770cb9) (w 0x3c029808b071e 0x31413986e316d2 0x1edc11c8a7f016e 0x1e8422d844b0d2a))) (q (q (w 0x9e40e1868096d3 0x1e84311823904e6 0x1e8c34a87b716d2 0x2dbe14983cc96d3) (w 0x2daa5b8c0c10e89 0x1eec3d080c1018a 0x2dae07c80ad16d2 0x1d145b9c0c10f41)) (q (w 0xffc3d68b75943a 0x23945b487bb16d6 0x262c0f28a5a96d7 0x1e843b18a6513fe) (w 0x2dde34b87b713ee 0x295631585a314a9 0x9cc5bcc98b0f41 0x79434b8a1304ae))))) (q (q (q (q (w 0x2de212bc7b70f46 0x2dee13b827904b6 0x1eea5bbcb770f59 0xb725bacb6916ea) (w 0xfbc1f8849f007e 0xffc07388c496fb 0x1ee42b588f4918b 0x1d8c0f2834d049e)) (q (w 0xdb425189e105d6 0x110c26d84d50e8a 0x1934212843f085a 0x9cc13b8223142e) (w 0x1ed43d287810f6e 0x19bc43d81bf0496 0xa22127c61b0c66 0x4ac50680b30072))) (q (q (w 0x39c25180b3918a 0x1ecc31782530ec6 0x93c34b87b90b1e 0x13c43d866f0496) (w 0x2ca127c3ff0c66 0xffc129876301ce 0x39c58940b38496 0x94c10487630a16)) (q (w 0x19b4059862f0f66 0x2c4e23a83ff16d6 0x1d8c374848d0d71 0xa3c14989ff0ae2) (w 0x192c17682230332 0x1364212836d142e 0x1edc3dc869709aa 0x186c31987b50f4a)))) (q (q (q (w 0x3cc1f6457188ea 0x2dac02782eb056a 0x2dfe0d087a907fe 0xdb42de89bf09a5) (w 0x19c41a8857116fe 0xffc12784751626 0x6843d48b750f5a 0x186c5b5804f0f46)) (q (w 0x93e5b487bb0c66 0x59c27b85d304ed 0x1cc1468a0d0042 0x145415a803f05ce) (w 0xdb4271804f0a26 0xb9c3198a7885cf 0x1ea426c80b30746 0x2ce31783ff0d2e))) (q (q (w 0xe64007800b00e5 0xf451242e78746 0x2c2bc84f68747 0x1782011c0210046) (w 0x7d400885718af2 0xe8c01180730dc6 0x2814059849905ce 0x1a5c3db83ff0c5e)) (q (w 0x1ecc3d88b7709c6 0x14cc29585310f72 0x6843d4824f0a3e 0x2da43dd8b6b0f46) (w 0x1ce3db8b7a8047 0xea41ab835b161d 0xcbc03982570142 0x18b425084d909aa)))))) (q (q (q (q (q (w 0x1a3c5ba87ad07fe 0x1e8c0d080230f7a 0x13aa011c8e516d6 0x14b43dc40a18ac2) (w 0xe043d440b38f62 0x93e34489a48343 0x171a12bc37f0991 0x16c14442e7870a)) (q (w 0x14c07280f88ba7 0x164415c850491cb 0x28962438926937f 0x239406280b70dc5) (w 0x29944418272961f 0x2da60ad89e69627 0x4cc3b18b0f0e05 0x120443f4b0f825e))) (q (q (w 0x38c5b5c7630f5a 0x2daa5bac0d701c2 0x2dae06b80e501d2 0x2dde3d4852b0f65) (w 0x14c02d81a10e05 0x1b8a0d0cb6b01f2 0x2d825b5c0b7141a 0x132c0d08b6b16ea)) (q (w 0x2dcc3a28b0f086e 0x8c3d787a10f56 0x5560aa8a888343 0x682587c2bb05c9) (w 0x2c6a0d0c7a10192 0x26dc3a24b1b8c66 0x185c01187af0182 0x10043d684070f56)))) (q (q (q (w 0x185c44949b78342 0x2dae29380f096c3 0xd342cb863b11e9 0x2dce1eb86750ce6) (w 0x19ca4dbc9b70f41 0x121c12b4b758c76 0x12042624b7b825e 0x25d64ba826e96ff)) (q (w 0x1ca5c0c223142d 0x1edc3168b0d03da 0x7945bc40738d1a 0x12043b188fd13fe) (w 0x1edc34680730f5a 0x1ce23a80230f5e 0x26dc0d088e30815 0x74449f41ed8046))) (q (q (w 0x18c409786830ec6 0x1d1421a864f0996 0x8dc4c587bb1106 0x1edc1118239046a) (w 0x163445648e38c5a 0x9bc0ea81eb0b8a 0x4bc381876304ba 0x1edc21b84cb0266)) (q (w 0x14cc3d088e316e2 0xfec31687ab0c2e 0x1cc3dc837f03da 0x1ea40d080230f5e) (w 0x2d32039c475136e 0xf341db828f052a 0x1b8c21b80310792 0x30405b80c50e8a))))) (q (q (q (q (w 0x1ea43da87a50f02 0x53c27a41ed8c2e 0x7b43d547a58af6 0x1ef44d887a107f6) (w 0x68401187af00e6 0x10f45c04073936e 0x8dc3a282390f76 0x260a0f6c0230f5e)) (q (w 0x271c456c4c50d1a 0x220c26381330e06 0x1d1421e81ed0f7a 0x8e411a82370f76) (w 0x1ea401187af0f6e 0x7b63d08073136e 0x97438181310ec5 0x238e3db82731396))) (q (q (w 0x1ee449fc37f0989 0x131c45688e29307 0x1ebc4db87a900e6 0x1ee2456c1ed0046) (w 0xe041bf87031672 0x1ea401187af098a 0x238e0f68073136e 0x8c3d786931305)) (q (w 0x260e03989b70f52 0x1c0c0fa8a0904dd 0x1ebc34c84c50702 0x238c4c187bd0f76) (w 0x26dc3d48023115a 0x1ebc23981ed00e6 0x8e3d187a10046 0x2682039c61d12d9)))) (q (q (q (w 0x138c27a41ed856a 0x1c0e1de83f088e7 0x171a011c0230e41 0x119445548ad86fe) (w 0x7542e14465847e 0x25b60cb8ad691c7 0x165415b834f06a9 0xd5630c8ac8869f)) (q (w 0x13ba4c1c3bd07a5 0x7ac13749b18526 0x282645987ba936f 0x2b2620182a707a5) (w 0x178259cc4570cc5 0x1aa41e54b4d873a 0x137c29084ec96f3 0x2e161ce84d89707))) (q (q (w 0x138c3084b8787fa 0x2e2e01683d29713 0x4aa5c6c5ab0cfd 0x25aa5c7c67f03a2) (w 0x12044de4b918262 0x16bc16585129727 0x168c33c42cb8c56 0xe1c2694b958c56)) (q (w 0x129433f4b97893e 0x2e6e31783f09733 0x23025cec23f0cc5 0x129c33f48c18c5e) (w 0x16a425a867e973f 0x2d165a18b449743 0x187c31e823d0cbd 0x1241f74ba38b06))))))) (q (q (q (q (q (q (w 0xcdc2c34ba587d6 0x2ea616a83ec974f 0x3b41fa4bab81da 0x2ebe2bb84f4975b) (w 0x19f25d8c04707e1 0x5e25a3c679168e 0x188455b4bb380b2 0x2ed61de83f9156f)) (q (w 0x1f025dbc8a504dd 0x232c3fa4bb98192 0x1fd613e82811772 0x684465c05901f1) (w 0x1c9e3fa87268343 0x28aa3fac61f16cd 0x28ae16884e302c6 0x13525b3ca2f0cc5))) (q (q (w 0x128c46a4bb98d2a 0xe4c15182fa9777 0x2efe2c788ce977b 0x7c42f04bc184a6) (w 0xfcc48e800e9787 0x5cc0e38276923b 0x2c662bb8b18978b 0x2ea25e3c1c30bb9)) (q (w 0x24725d4c49f01d2 0x16c07482cf177a 0x2ef627184f8923b 0x119250fc61f143d) (w 0x190c21144658c42 0xd6c33f4bc98936 0x181c32e4bcb86b2 0x1884196833107a6)))) (q (q (q (w 0x18bc166851a979b 0x2f460d68588979f 0x23025e9c3c11749 0x1a1458e4bd58786) (w 0x150415382f8963b 0x17625ebc2c90712 0xd6417d4bd98b5a 0x2f765e585dc97b7)) (q (w 0x260a5efc16302ed 0xf041f74983854e 0x2f8e1ce830297c3 0x19725f2c05b01f1) (w 0x187c31e85770d0a 0x2fa6037830297cf 0x2fae22b862107a5 0x2fb622b86871121))) (q (q (w 0x10245f7c06f01f1 0x2c00886f097e3 0x1bc25f9c82d001e 0xa925fac0b7018a) (w 0x18bc1f683ef05b2 0x2fde0e285b8854b 0x2fe60a581fd040d 0x5e246cc1dd11b1)) (q (w 0xaca5fdc16103c2 0x144a5fec02d07a2 0x94447a4bff8c56 0xbc0a94c01849a) (w 0x90e12187489807 0x80c0bd81c102ed 0xe2c5294c05929a 0x26fe29489be94a7))))) (q (q (q (q (w 0x301e11f86930cc5 0x2c2e0c582331615 0x2c00780110e51 0x8740854c098e72) (w 0xe1c1c9800e9817 0x14ac2998862981b 0x6b410c818a90c7 0x2cea607c6610cba)) (q (w 0x5c259dc8690016 0x260a608c02b003e 0xf045ae49838c4a 0x302c0924b5d8c5a) (w 0x304e09884c89817 0x16da464c4551191 0x1e6a0e8c1d106d2 0x4dc4d849f593ea))) (q (q (w 0x31436d4c15827a 0x26f260bc0b70db7 0x121c4de4c19886e 0x1e7260ec4371837) (w 0x178c3198ac50aee 0x15dc2394c1f8ac2 0x14ac3c987950296 0x308628f86230a62)) (q (w 0x308e22d85870cbd 0x2364340821f17f2 0x9cc46e86d903ba 0x1e043c2823904f2) (w 0x3012340c6230f32 0x13d43c5860d00de 0x188c3cc85771842 0x58c60b4c058296)))) (q (q (q (w 0x1e12613c177184b 0x1e6a340c6810d2a 0x30863c085331842 0x62c46c816102e5) (w 0x1e043ca814b17f2 0x15dc2c1879b0a4e 0x147c11c86230f32 0x30ae0a789949853)) (q (w 0x9e413986d91149 0x2692616c2390f32 0x1e4a617c5a30c56 0x301628f8523180a) (w 0x9c450f81f1166d 0x2c0c31187990472 0x1e7c3c2863d0f32 0x7c44948c16966f))) (q (q (w 0x18c460f865e9863 0x1d8424382530ce6 0x2cdc3118239185a 0x308459bc6810f22) (w 0x30c43c04c1f8f0a 0x1e1460f878b0e3e 0x307c6028794983f 0x1e32602c7810e3e)) (q (w 0x1c7c30b8c1f8192 0x1e146028b369863 0x1bc0a58c26966f 0x1e043ca8793180b) (w 0x3084293852d0f16 0x308659b879b0a3e 0x1e2c56285371809 0x163c1bf85bd0f2a)))))) (q (q (q (q (q (w 0x94c2438ab11536 0x30b43b087810c46 0x1a043c88b370f36 0x8e4618871f1842) (w 0x23644824a9b8f0a 0x15845628bf91746 0x30c454d879f11a2 0x1c7c3c082391842)) (q (w 0x241631187990f0a 0x28b60a585451459 0x1446308851107e9 0x2a6e48286890f09) (w 0x27d2579c4e315e5 0x1e1409e81390d26 0xb644d0878e93eb 0xad40648c170f1a))) (q (q (w 0x2cde34087910a36 0x1e2c3c98c15183d 0x1e32602c53f0a72 0x32428b878f03da) (w 0x301459b85ff0c5e 0x1e4438f8781184a 0x4cc4b541ed8d02 0x1e542c681ec966f)) (q (w 0x241454d879f13ea 0x17141c2870083db 0x1c063c081d503de 0x3094602814302e5) (w 0x1e64452871f0f02 0x7b43808ab10ec2 0x1e543c286930f36 0x241454d879f13ea)))) (q (q (q (w 0x1c0413786810f22 0x8e4349879b03da 0x241434087910f0a 0x30a451641ed9862) (w 0x14b43c0878b0f26 0x8e4349879b0a66 0x7b43c289050c46 0x1a0619b82ae83db)) (q (w 0x1c06341860707e9 0x2416319847f0cdd 0x3043c68a1d0e85 0x7b43ce89f58192) (w 0x2a6e16c8c16945b 0x13e43cd8579055d 0x52c062837f09ea 0x1314313853909c6))) (q (q (w 0x1e3460a84350f26 0xb840f6879d0c26 0x30163c084750192 0x1b6e07480e30db5) (w 0x18bc54d8c0507ea 0x128443e879e980b 0x23141f5876108ea 0x1d860f6879d07fe)) (q (w 0x18bc3b08c050f21 0x309451c479f9536 0x14cc298879b0f26 0x1e7e54d87810f3e) (w 0x1e2c20086db1181 0x274c3a146db8f3e 0x1e340f6879d0182 0x1c7c36d83b1077a))))) (q (q (q (q (w 0x1b6c516878e8db7 0x8ac5fc46db8e3e 0x1bc38f479f8c4e 0x23640a5854502f6) (w 0x23163cc87850f3e 0x305a516c15f182d 0x28b40b84a3980b2 0x1e7c46c814b1472)) (q (w 0x1312516c7990f0a 0x14243c8847505c6 0x1e3c3b083f5079a 0x1e343a18a1d0886) (w 0x32406086030c1e 0x5a410380470096 0x28e40b88a2d1316 0x52c313813d0272))) (q (q (w 0x1e643c2879f11b2 0x1e5429381ed0f3a 0x1c7c462878b0db6 0x5ec51c871e8e87) (w 0x23643a1879b0a86 0x1e143cc814b0f3e 0x220c4fc47438f02 0x1d865898a651316)) (q (w 0x1aec31a83b50be1 0x1e3414982c30d9a 0xc09d83d50192 0x15b438f87970f0e) (w 0x184c09b84ef158a 0x141c1a681ed0f3a 0x1e4c291813d0a12 0x4e436d87950e86)))) (q (q (q (w 0xc4fa878e8007 0xe0f6879d0e3e 0x4de0f8853d02f1 0x237a001c0030f05) (w 0x16ac52f41398812 0x4f61ac84da8277 0x25420f6c47f098d 0x1b6e57c83450bd6)) (q (w 0x1c7e23a836d0991 0x293a3a1c1a30b0d 0x38c5ea47818a46 0x1e1620088c08f07) (w 0x244a3c3c45b16cd 0x18c433e478b847e 0x138614184e08f1b 0x2ff2141c2830631))) (q (q (w 0xff45dd4319866a 0x1e463448ba28f1f 0x2fd23c9c685185d 0xfe44c147958192) (w 0x1e0e20087828f2f 0x1fda3c5c6930f15 0x148c4f347998812 0x1e760fa8ac08f37)) (q (w 0x2f323fbc6251591 0xff45cb48c5865e 0x244e30f8b1891bf 0x2f5a4c1c53d17f5) (w 0x189c5fc49e787f2 0xac622782b093eb 0x2d52496c5211259 0x100448e49f9887e))))))))) (q (q (q (q (q (q (q (q (w 0x676003819c923b 0x263a516c5f31511 0x154454f498f8c36 0x293e30d8ae09473) (w 0x2a9a4c6c5e71319 0x17cc0aa4a898c5a 0x1d86346876082ab 0x2f1254dc68d1605)) (q (w 0x14b41aa4a9f83ba 0x2a9e3118b1e86ab 0xd3a4a7c18f129d 0x18bc288434f891e) (w 0xebc18383ac8a23 0x145c2ff851a875b 0x67602e819c875f 0x253a28bc43f149d))) (q (q (w 0xdc41a7451b8c32 0xdc63168b1c869f 0x253e17f802d1681 0x293e21384330609) (w 0x17c2560c011164d 0x36410682450506 0xf6443d82bd0576 0xa54001872707ae)) (q (w 0xf1c1d9861b0526 0x2512141c3b30c36 0x114c4834ac58d0e 0xcdc33149078c7e) (w 0x2b8615d85049593 0x215c57d4af989be 0x2c0e3448b9c95f7 0x17962f785e50791)))) (q (q (q (w 0x352589c3310b0d 0x132a58cc00d000e 0x15942754b1d884a 0xa462f785e70522) (w 0xfd22f3c0cf1679 0xf1a58fc62d0782 0x132a4bcc43f12f2 0x10f41c08b278266)) (q (w 0x2d56240888a967b 0x2d9e24384811085 0x2d9c3b7847f0efd 0x2164298881c96cf) (w 0x16c41d74a5794ae 0x124c1298932972f 0x94c33a4ba381ba 0x4cc3a04bbb8b1e))) (q (q (w 0x4c437e46ff8dfe 0x275a37ec6ff025e 0x1bfe315851d0ab6 0xe061c283811039) (w 0x3c00580110e11 0x4f426a49d78e26 0x18b425083f4827b 0xe6422e84d6978b)) (q (w 0x6d40de85c4979b 0x2f561fb8bea836b 0x28e24f1c25d13c5 0x28e62e085c50326) (w 0x2f5e023804b07d9 0x2fd601d803f07d9 0x13b4192856711e9 0x276a192c00309de))))) (q (q (q (q (w 0x19ba5fcc62f059a 0x8a5fdc6390912 0x23d25fec40917de 0x30160018489091e) (w 0x3056264831f098d 0x124f7c00313dd 0xc4a340058006 0x9160018244928f)) (q (w 0x1afa352c0030d49 0xc36046bf8006 0x1af600186bc8d83 0x5f2351c0030d45) (w 0xc56a417d8006 0x23d600188f495ab 0x30025b9c00316e5 0xdbc47a40038006))) (q (q (w 0x1b4e36986de9803 0x171236fc53715e5 0x3c3f94af386fe 0x305e42580110016) (w 0x307e2be83950bad 0x3022610c2450609 0xb92612c46708a6 0x1ca2613c36f056e)) (q (w 0x30a6103801f03fe 0x1c82616c9e104f1 0xd946044c2f86a6 0x2a6c6174c31882e) (w 0x30be11c86890e72 0x2a2c2d784171811 0xcec344862b049e 0x8e431181b91166)))) (q (q (q (w 0x93c6188a8a9867 0x6e4459833b0d12 0x238a618c2390c46 0x1634138873b0ac2) (w 0x8e431181b90d12 0x1cd4617873b0a4e 0x26f438d48e39866 0x21fc3968465185f)) (q (w 0x12d4398871d01ba 0x11d420b8c09094a 0x18b439788e30cfe 0xcec21286891862) (w 0x8e431181b91166 0x68c344827888cb 0x220c11c86230372 0x2b22232c73908ca))) (q (q (w 0x18fc23548e3866a 0x93a564c65f0cc6 0x840b9413b8276 0x2974395402182f2) (w 0xffc26d4a5d8e76 0x30ce4bd83ae9863 0x30d615282dd07d9 0x17c0f5807b0145)) (q (w 0x19bc1a385c0986f 0xb6428c4c398b2a 0x30f631781631877 0x132c1e4836f128d) (w 0x1b5a61fc28f052a 0x2cd2620c47d08ee 0x2aee0058abb0c5a 0xaba59ac28f1841)))))) (q (q (q (q (q (w 0x7c43db4c43805a 0x2d8441e4c4590d2 0x10d4331886c988f 0x21ea624c559084a) (w 0xfc16d4c4b88fe 0x2d661468b58989b 0x1ce2627c5350a29 0x1eda628c7d30192)) (q (w 0x30439c416d82da 0x1b5c36782c498a7 0x30450e875898ab 0x316616c8bac98af) (w 0xc3418983171811 0x17cc3018a7c98b7 0x13ec0a587b698bb 0x15645b788570c4e))) (q (q (w 0x9ac1338c490aba 0x188c32f4c499036 0x312262fc5590abe 0x10044168c17055e) (w 0xc4c18683fb07fe 0x20b2624c0c5062e 0x3244168443188e 0x20b2623c0c10eb2)) (q (w 0x311a62bc0c918ae 0x9ac62f886d1892 0x3244164c4784ce 0x18cc23f82829893) (w 0x317c62b886c8507 0x1eda133c26704d6 0x1b2407480f900b2 0x311c1338b09016e)))) (q (q (q (w 0xc5c189830d018a 0x311e05680f884cf 0x3112133c2670fa5 0x99c6044c458a4e) (w 0x99e1868313062e 0x1564153862509e5 0x10dc2654c618aba 0x305c3ac8c638266)) (q (w 0x20b418b830d0626 0x319e14683cc98cb 0x311c07c80e90d91 0x11c411b87d298d3) (w 0x31ae1398317061a 0x1b22636c56b11e9 0xb9c60b4c6f8172 0x7bc4eb81d50d1e))) (q (q (w 0x311418683170626 0x1edc0f888690ac6 0x3241c28c6485cf 0xc5c189830d182e) (w 0x312643f8c4898cb 0x3194253877901ba 0x18b423a80c1107a 0x275c173867b0cfe)) (q (w 0xc3418b831303de 0x99c3db81f110d2 0xb9e3e9855f0ab6 0x21b44ef868918bd) (w 0xb9c6044c65830e 0xc4c18687d318ca 0x32460442e7862e 0x13ec2a2802d055e))))) (q (q (q (q (w 0xc4c186814b09ea 0x1f4c2ae8559062e 0x156c42b867b0be6 0x3243e94c718abe) (w 0x305c2628435105a 0x31ce18b830d0626 0x3408580c10fa5 0x61c093812b012e)) (q (w 0x25e18b83130312 0x3943648c5d0fa5 0x1a0c3bc809701c2 0x156c63984750902) (w 0x1a3c60b83850abe 0xc5c18989d718e2 0x1fec6344097861a 0x206c2a2806f0802))) (q (q (w 0x12cc3bc813104ae 0x157c316868308ea 0x25c41e47fb8ab6 0x1a3c60b88570ff6) (w 0xc5c18989d718e2 0x1a3c1d58c09061a 0xc4c0f78c7104da 0x7c4434830d062e)) (q (w 0x25e17382670f6e 0x25e04b8c650fa5 0x1a5460b83851171 0x9cc32c84da85cf) (w 0xe0c425881b0812 0x196645c836d070a 0x196432f89df0fa5 0x15640c3855f03aa)))) (q (q (q (w 0xc4c0f789d704ce 0x21b42c7830d062e 0x21c43db81f110d2 0x7541738739012e) (w 0xc5c18981ef13ae 0x25c438858f061a 0x21b43db81f110d2 0x318463584d685cf)) (q (w 0xe1442b884b0a8a 0x22e423a856306da 0x19242c789d101e2 0x25c4388c450c66) (w 0x7bc4eb81f110d2 0x1edc18683170626 0x196617381d504ce 0x196440d83831171))) (q (q (w 0xc4c0f789d703aa 0x21a42c7830d062e 0x25c43887b703e2 0x12401686c88cb3) (w 0xc0462380f90606 0x206c2a2806f0812 0x158c1b6838310ae 0x275c34c80f11172)) (q (w 0x163c18683170626 0x149c43888690c92 0x7c443481ef03aa 0x196417380970f6e) (w 0xc5c189830d1812 0x61c4ef8c5e812f 0x3641ec40f190da 0x1966315824e85cf))))))) (q (q (q (q (q (q (w 0x1ce605b80c50d91 0x1fee02480450255 0x316c06280b7050d 0x2e414348578fa6) (w 0x11d43fd877893af 0xad4133895b113a 0x218442b82d9107a 0x31444164267812e)) (q (w 0x5b4289426784ce 0x27a44ef416d8a3a 0x199443647fb8446 0x1fec1e48a1d084a) (w 0x20f43ac86170766 0x18ac31780c110e2 0x15640c3855f0be6 0x188c23586648ff7))) (q (q (w 0x157c43680f10d2a 0x15662ac8317061a 0x156c3e987fb02d9 0x25c4308c5b0aba) (w 0x25e628882d04ce 0xa1a0b6c04713e5 0xa1a133c02d015e 0x1faa2aec0bf016a)) (q (w 0xef45ea4097812e 0x215e0638c6e8ff7 0x6560ca819909d9 0x2186200806b0601) (w 0xb0616080df1431 0x5060a086b70d79 0xfb235bc0dd1115 0x180c103489d81ce)))) (q (q (q (w 0x12c5d8495b8be6 0x27ce02582dc93d3 0x193250cc59311e9 0x10a44f74bb18c66) (w 0x1b240298c6897ab 0x1312622c0b7018a 0x159447a4c5188fe 0x14c07c4c5d8ace)) (q (w 0x318602282dc98bf 0x19ba634c43516dd 0x1ba2635c4830b32 0xe7c26946e98d46) (w 0x18d4209864a873f 0x31be0c888f48827 0x31c626f829306a9 0x31ce2e281930b81))) (q (q (w 0x15a4325831f0b81 0xd1c1a582e498eb 0x21b434a80f098ef 0x25e61d9897881e3) (w 0x2e7262bcc5718b5 0x1ce25cec69508be 0x31e662d80f900b2 0x1ce2078cc5701e1)) (q (w 0xffc63c8c7b81d2 0x316c3f580f1107a 0x3c642587d30046 0x141a425c443078d) (w 0x163c4e88c7d8bd2 0x316c1058c4898ff 0x82e078887108fe 0x3244ef80c10ab1))))) (q (q (q (q (w 0x1f4c105887b0fd6 0x21c423f8c5b030e 0x14f40b4420b81e2 0x31922acc17b02e2) (w 0x82c3e987eb18ae 0x5760ae82c08417 0xb060dd81bf0a0d 0x20b43ac8133133d)) (q (w 0x311438980c90182 0x1fae62d80f10802 0x5c421b8b6f11a5 0x61c06080f70eb2) (w 0x3c462d80970312 0x2964099871291a7 0x234c3ac8085133e 0x31e406280c10e72))) (q (q (w 0xc340c187eb1036 0x20b4105883d012e 0x31ec62d80f10192 0x82c41e8c5b0f6e) (w 0x4fc0b847eb8fa6 0x215e42b8c5a988b 0x22f2624c40117dd 0x157c56848bd8526)) (q (w 0x11d4105883d0ab6 0x121c43882630fd6 0x3c40c481870ef2 0x187c27a42638fd6) (w 0x157e62987d28ab7 0x10c52c81250df9 0x31e440d88d3187e 0x25c401854f1892)))) (q (q (q (w 0x1fac23a820b107a 0x1d6421b83cd0f6e 0x1ce401880f10c2e 0x60c18680c5010a) (w 0x62462d80b70216 0x60e3e9855f062e 0x20b41fd88cb10ad 0x20f462d87b70306)) (q (w 0x2a438941838416 0x4bc265836d070a 0x1edc031855f0eb2 0x61c04c8097086a) (w 0x1a24436868d10d2 0x38c36484751576 0xc5c186831301d2 0x1fac3bc848710e2))) (q (q (w 0x60c073826301e2 0x25e105883d18b6 0x3a404b88571059 0x316c105883d0306) (w 0xd441a385c4812f 0xa6457783c681e3 0x61e1a688c28307 0x90a0c4c48f07ae)) (q (w 0x18dc326420b8472 0x98e2e088668487 0x171a186c1d504e9 0x8ec53141918322) (w 0x25e41824313960e 0xc5e244848f0c66 0xbe21a3c34d14a1 0x13821a8c53b073a)))))) (q (q (q (q (q (w 0xadc610454f8da2 0x1a5413c455f852a 0x119439f464d8472 0x9ca232c7230e7a) (w 0xd1a364c66112b2 0xd342e04347868a 0x18ec5614345868a 0x1c4e1268b748da3)) (q (w 0x13239cc58309f5 0x8543394759810e 0x138c5ff47798c76 0x13823dbc5350b46) (w 0x1f4e15b82bb0daa 0x213a270c4e10be1 0x1fae42887cb1166 0x1f52401caeb0fa1))) (q (q (w 0x1f643e687d717ce 0xa3c15e855e9037 0x20b62048b848abf 0x20f634886930fc5) (w 0x1f8a42bc69510a1 0x1fc2434c6890d0e 0x2a5242bc86910ae 0x3641ed48698b06)) (q (w 0x138c2d18c4e90db 0x1a443ea48718c56 0x163c27048d38f96 0x181427944e18cd6) (w 0x256629a84f28cd7 0x256252cc58302a5 0x1f5430f895989c6 0x298e3e687cf113e)))) (q (q (q (w 0x62a441c0971105 0x25c1af418b812e 0x229604b88a486bf 0x25ca4b4c09712d1) (w 0x25c1194973812e 0x252604b89488467 0x27824c5c0971315 0x25c3a549e1812e)) (q (w 0x27fe04b89fe8e97 0x296a487c097121d 0x25c52f4a5b812e 0x253604b894c94bf) (w 0x271a534c09714d1 0x25c00549c7812e 0x29fe04b8a7e8017 0x24224e5c0971395))) (q (q (w 0x25c0f54909812e 0x3e04b800e83d7 0x1ffa008c0970021 0x25c1b847ff812e) (w 0x2a5604b8aa686e3 0x2842553c0971619 0x25c5094a11812e 0x1d8604b87609427)) (q (w 0x295254dc0971535 0x25c5824a55812e 0x247604b891c9577 0x303a4dbc097136d) (w 0x25c46c4ac3812e 0x2bae04b8c0c91b3 0x2eda577c0971615 0x25c5604b05812e))))) (q (q (q (q (w 0x2c1e04b8c2c9583 0x30da585c0971865 0x25c4bd4b0d812e 0x25e04b813a92f7) (w 0x2d8209dcacd10d5 0x7541374acd886a 0x2e1600587c296eb 0x1f8a114c6a30451)) (q (w 0x2dc37a47eb8fd6 0x102403580f8976f 0x303e00886f6981b 0x2c008800f0fb5) (w 0x30b629f82f89843 0x2362619c98b04e5 0x1a3c13b82730456 0x1cfc38e873104ba))) (q (q (w 0x1a344264c378e4a 0x8dc46e4c3f8d1e 0x314e3468930989f 0x1f540f888fd0ec9) (w 0x7c45328a5a98af 0x1cc4104c5b8d2e 0x31e611a888298cb 0x9ca63dc27704f2)) (q (w 0x79c4c58c819106 0x220a63dcc7b03ba 0x320e13b82790476 0x2f8e037854717c5) (w 0x2e12642c68f18f5 0x32260088c87801e 0x9cc13c81e71105 0x51c2bd84f49917)))) (q (q (q (w 0x13da647c543191b 0x32462a181470af6 0x324e0a58a9f1315 0x3256157806302f5) (w 0x9ba64bc64908c9 0x326e4528c9991b2 0x23f4645822f11b1 0xd4a47ec6890eca)) (q (w 0x443714a9b9536 0x236413b4c9d8016 0x8f41178c9f9106 0x2a6a650c6891916) (w 0x322a54dc2390d12 0x5ea651c6890472 0x308a652cb05028e 0x2364484879f0c82))) (q (q (w 0x193446e81dd0db2 0x2e32611c6230472 0x9840c54b8d84c2 0x180c0fe880a994f) (w 0x254605812a9953 0x23dc341409581ca 0x2ef247bc60903fa 0x3c6074bbd8a72)) (q (w 0x1bc4034c0b8016 0x15dc27b48078812 0x10245f14c0f8a86 0x19fc0e8812a97c7) (w 0x29a40c5862b04be 0x2e3e1308b8e94d3 0xe1437d4a6994d2 0x151c5a64cab8996)))))))) (q (q (q (q (q (q (q (w 0x32b64598724969b 0x2d8421a84250e7a 0x32c6060875c995f 0x22cc659c0c10e91) (w 0x32bc658ccb1196b 0x2d8421b8435084a 0x8dc3478c8a995f 0x1c6c01187310e4a)) (q (w 0x32dc221873c996f 0x2d842128cad16c2 0x32143a44cad995e 0x3043a28753196f) (w 0x1e8a65cccad195e 0x32143f74a099412 0x25340728b8e9977 0x1a1c33087670dea))) (q (q (w 0x32ec31e86231166 0x1fac50480b7018a 0x109423a8cb90886 0x32e66568caf16c2) (w 0x1faa65dc0c10ea5 0x2d842128cbb0886 0x2ef23f5ccad195e 0x2584657c6270296)) (q (w 0x3046564cbd851a 0x2d842218023196e 0x70c5e54cb78fd6 0x246e09f891a997f) (w 0x28265b084251411 0x32fe55c8cbf02e1 0x32fa658c4251961 0x41c37a8bc902be)))) (q (q (q (w 0x31410180f70c02 0x8c44a6880b016e 0x22bc26b84d50662 0x18f431186870cba) (w 0x32c40868c850fde 0x47c3f58cb71412 0x109423a8cad1972 0x8ec64f40f796c2)) (q (w 0x1a3c116cc8b045a 0x1d1c3d087bf0477 0x2d8421a87cb0886 0x32843df44d781ee) (w 0x3dc26b87d70f42 0x7840f4818a81ef 0x5d62a3817509af 0x1fae4668bef0fb9))) (q (q (w 0x1f621cfc409073d 0x110c466c75f0182 0x282607b873f16c2 0x23325f7c0f70e7d) (w 0x2fbc07b8b61086e 0x1fc442b8c22919b 0x21dc4668bef90a2 0x1f6407b87bd1412)) (q (w 0x119439240f781ee 0x286a504cacd119b 0xd9425c4c9f8bf6 0x1ee2656ca8b134a) (w 0x93c2c685cb0b86 0x22ac2b081d50be6 0x1a2411f8b0304ea 0x10d421b87bb0e8a))))) (q (q (q (q (w 0x1d8c12e8b61084a 0x3dc3d1887f01ba 0x1d1606087d68b97 0x10dc21a8ca10eba) (w 0x172e50485cb16c2 0x32c625684b51571 0x10d43f78cb50f7d 0x28245b08425086e)) (q (w 0xafc36b45cb8b96 0xa6c0ce86a50f9e 0x13215fc3b309ce 0x4a504c15f0126) (w 0x32d60058011001e 0x30da65bc0f710fd 0x3dc011872314ea 0x2e3c6194a758b96))) (q (q (w 0x3743b184a704ba 0x1e8443f868f01ae 0x29325c7c7af0f46 0x110c65d4a4d997a) (w 0x10944598c85109e 0x1f9c65e83ca9867 0x185c1d983d70576 0x32dc06b87eb05c2)) (q (w 0x29d45c78b611866 0x1d1a53ac0f70b96 0x328411d87d7143a 0x2e3c53a87bf0f96) (w 0x1ca207bc5cb01ee 0x172e38d80bb0196 0x1a9253ac6350829 0x151c2ef4b8f8536)))) (q (q (q (w 0x15145894c33873a 0x1bc20482ff05f6 0x30de0078c9c9627 0x1d7a64ec0f70e7d) (w 0x21445b080c1086e 0x32de07b87d9193a 0x21dc0608a1d0ebd 0x1f6465b84bf17de)) (q (w 0x3de07b87bd193a 0x1cd4493820f18fd 0x172c02e82ff0a7e 0x1cac36486930e76) (w 0x1cf42af8ae50c46 0x10dc06c87230e4a 0x2b341468425084e 0x9fc15a83cb0792))) (q (q (w 0x11fc206887f12a2 0xecc1ea83c5097e 0x2fbe01180f70c2e 0x32760948041024d) (w 0xb5c4948c4d02e1 0x32de2c681630a3a 0x327264dc1011935 0x1cd264ecc9b114a)) (q (w 0x256c5df8671196e 0x50c0f380030c1a 0x2ec3948c9d031a 0x316c11b873b0196) (w 0xf54398871d0e36 0x124c23a8bef0046 0x18cc4bc848f0912 0xecc1e5827d143a)))))) (q (q (q (q (q (w 0x1c8c392861701ee 0x308e34a8c22996f 0x32dc65cc7310e7a 0x49a65bc02317de) (w 0x32dc3924cbb815e 0x140c62a4cb78e46 0x364106855f0be2 0x19bc13e8035069a)) (q (w 0x10fc21683cb07ae 0x18cc43d8b6110fe 0x140e07b86170766 0x32dc5f780231972) (w 0x313a5f7c7230e4a 0x1f4c2f84c4f8d2e 0x91406c81fb07b6 0x23843e9c2950526))) (q (q (w 0x16407283cb01f2 0x4c3a083170062 0x30405b80c5087e 0xecc3198a1d16c2) (w 0x124c23f87270c2e 0xc92470c0f70912 0x84c26f879b02b6 0x50c0a5818b108a)) (q (w 0x5641084cb7827e 0x236413781710496 0x32dc10381f903fa 0xad462a8a090b1e) (w 0x1dc4247848907b6 0x7e6018847f0926 0x1e7c2a288d902f5 0x20f44ff4cb78296)))) (q (q (q (w 0xf2c06c8b8e9973 0x2d8422086d703f2 0x32dc4228cb9109a 0x39407c840b05c2) (w 0x1fcc311803100b2 0xf143b8884f0ea6 0x1c9c30b83b307aa 0x11fc249848f0912)) (q (w 0x2dc06088e101ee 0xb8c51c41f9818a 0x3640fd83db09c2 0xf2c14a8293048a) (w 0x110440f86d5060a 0x21cc07c8b610812 0x316c018805901ca 0x308c505875d0dee))) (q (q (w 0x19a430b83b307aa 0x3dc24784890e4e 0x31405b80c111c2 0x213c11c81f883f7) (w 0x238407b847f03f6 0x288a0fccbef0046 0x32f412287e701b2 0x110418283cb052a)) (q (w 0x122430b83b316c2 0x1fac17080f7091e 0x1d2437a803101ca 0x1d9c06080b7018a) (w 0x2fbc393802303f2 0x7e607b849308fe 0x9cc13c81e71149 0x91646c8a5a83f7))))) (q (q (q (q (w 0xb8e0fd823d045e 0x1f4c3e243db8d2a 0x16407280f90812 0x2fc05a87c30062) (w 0xc5c4bc87470796 0xf6c3eb8633143a 0x7e43e587bf0eca 0xecc23f84930912)) (q (w 0x1c9c01180f70c2e 0xd1c36b41f997de 0x1d5418bc29b0d4a 0x3e420580d9196e) (w 0x4c34980590eb6 0xd431186c90796 0x25443ae80b7018a 0x10dc06b8ae50182))) (q (q (w 0x21fc2128433084e 0xf1425f8b61159a 0x3dc30b83b307aa 0xc5c42243478e4e) (w 0x102c65c8cb7109a 0x3e43b883cb07ae 0x3642128441085e 0x21fc5b080d701ba)) (q (w 0x185c1d983d5078a 0x188c3a9872701ee 0xd1c3f980590062 0x157a18bc347109e) (w 0x3e4204881f01b2 0x1d7437b842f00b2 0xf2c1eb80d70e4e 0x185c1d9887f16c2)))) (q (q (q (w 0x5c218bc3171846 0x23641a3c15f00b2 0x8ac4ef82030dee 0x31428183170472) (w 0x2fbc01180c1016e 0x10dc659431783f2 0x2d82220c7e316c2 0xb8452644e1886e)) (q (w 0x35c3f583cb07ae 0x12fc30b83b310fe 0x2fbc01183170882 0x150c0ab431783f2) (w 0x1762220c17102f2 0x1f543e6889f0a86 0x171c2b08aee8abf 0x32941b681d503ce))) (q (q (w 0x187c2a287d505fa 0x7ec50487cd0d26 0x37406c8765057e 0xa3415a80f90816) (w 0xf2c4a8803100b2 0x2fc11f80b50f86 0x10cc213874701ae 0x2d84270887f084a)) (q (w 0xecc1ea83c50f96 0x2fbc3df87270c2e 0x140c3eb80f70046 0x1d9206cc31703f2) (w 0x1f5c06c83db14ee 0x7e418b87bf0a06 0x2cd206cc0f70046 0x165c33840f7852a))))))) (q (q (q (q (q (q (w 0x1a5c34887ee83f3 0xafe2cb85c2852b 0x150c2bb861f0cd5 0x2f8c3f642fd8fea) (w 0x1a4c13843178fba 0xc7e18f82e48797 0x219c1118b751539 0x1fa46118c5b1596)) (q (w 0x1ddc23f824b1092 0x155c5d1866f0ce2 0x3643da86170aa6 0x13aa281c0d90fa2) (w 0x321442446c98526 0x155c2a8864b086a 0x200c21283c88aaf 0x185c1d987e90aae))) (q (q (w 0x140c43787d10f6a 0x66411440d981b2 0x292a2abc1bf0a07 0x51c4ca477788ea) (w 0x1f4e2d385148f6b 0x1fd22eec5ad0bb9 0x150c27a47eb8d22 0x26540c5486f8aee)) (q (w 0x201c2a3890090ff 0x14fc5ef48e180de 0x14fc168894e9203 0x27d4306887e92a3) (w 0x5dc0bd81c1129a 0x52c037854510ff 0x26264c489aa92f3 0x1bda141c4350505)))) (q (q (q (w 0x13d24cac06300b2 0x28bc32e49ab8d02 0x52c43f49df900a 0xafe56982be90ff) (w 0x13e427a802d0d01 0x1a0602e8900805b 0x2d3c18382b3110d 0xb441d781c517ee)) (q (w 0x71602e81631252 0x24a416885cd075d 0x56c28345cd82c6 0x15a4636415b8b26) (w 0x240607087c28b27 0x1176226845d0021 0xc9230dc61b078d 0x8fc3df43258bd2))) (q (q (w 0x311c3e14a098e8e 0x5341574a0b817e 0x18c02c828a943b 0x2dc2a1887f10de) (w 0x18ac562487f8296 0xa8c27b4a2f8b5e 0x138c4374a4b8af2 0x2a76306802c949b)) (q (w 0x321a562c14b12b5 0x1f4a22ec44d08ba 0x3222565c18b12f6 0x1a0a572c44b08b6) (w 0x13da59ac12b03a2 0x2d3e2a2814d0552 0x32725b0c1c102d1 0x17125c7c1e704da))))) (q (q (q (q (w 0x326c08e4bdf83aa 0x2a3208ec1e704da 0x14e40bd4a8d8446 0xd7c5f14bef83de) (w 0x136a1afc39d100e 0x110c38d4be38732 0x114c041811c98db 0x48c1b384b70616)) (q (w 0x7bc1358b8f1936 0x2fc11f8ca503ce 0x4762a28a2a8107 0x242225bc08d0315) (w 0x28ae49c823f03ba 0x1604151866b0cb9 0x39437a466b8c3e 0x229413940e181c2))) (q (q (w 0x321e0e18908971f 0x19f464dc7911105 0x32e611f88aa9967 0x18f433d83651515) (w 0x9cc36c88a4997b 0x16c5db4cbf8c9a 0x38606280e101f2 0x220a07bc27d01ed)) (q (w 0x15fc452427d8afe 0x54a5dbc65f04e2 0x9f446841a5834a 0x16942ef4cc18f26) (w 0xabc11e88e29987 0x13cc27a802f1806 0x138c30f85770a6a 0x165c2ca8324805f)))) (q (q (q (w 0xc9636886750ce6 0x13e2368c3730989 0x296630f84f314b2 0x168c3c9827d0bb1) (w 0x117c515479394aa 0x28ae037892e88bf 0x2956154815109f1 0x544601c8e3055d)) (q (w 0x2b041c485e0998b 0x13cc31f8a130546 0x29dc3b14ac189ea 0x2ebe30f8bae8ec7) (w 0x311c004845f01a9 0x117e46c81788013 0x287c48986051581 0x1ef2560c5770c3e))) (q (q (w 0x2962663c51f0f26 0x3c008800b050a 0x326c5458cbd082e 0x18ac45588d10676) (w 0x2cc30f84e30f7a 0x196252cc51f198e 0x326c52f86598b62 0x296466380b30f7a)) (q (w 0x2134296884494b3 0x332665088749517 0x1f12004c00917e1 0x2b0427a84f3198a) (w 0xcf430f84e30aee 0xcf606c851f078a 0x28a63bd8a3d1451 0x147c6158b8f0ec5)))))) (q (q (q (q (q (w 0xcf43d080b309c6 0x2e4a19ecb6d01b2 0x237419e4763886e 0x29360a58a4c947b) (w 0x1c144848131165d 0x2cbe30f81ef03ba 0x2cbc49c87630e8d 0x223b1c2e30eca)) (q (w 0x124c3b187cb0812 0xb8c037861f0eca 0xf1439187c5101a 0x25ec0b9400987aa) (w 0x1e7c0a587b511b2 0x30643ad476389c6 0x30643aa4b2f8ef6 0x11fc597852d0ee6))) (q (q (w 0x308c17180c11516 0x147c0048763122a 0x2606c833d147a 0x1c8c3e2806f08bd) (w 0x8f4117823912f6 0x36428f833d0012 0x10dc09781ec8013 0x308c17188470eea)) (q (w 0x1f3c06087570f66 0x1ef2004c0090e6a 0x296466380b30e96 0x32843ec40b38f66) (w 0x1d8c65189c8867b 0xcf628f88dd067a 0x25e454d8a6d10a5 0x1ece43288170f9e)))) (q (q (q (w 0x25ec3e2806f02f1 0x8f4117823911b2 0x233405987b3067a 0x36428f86490012) (w 0x13cc11c8cc48013 0x138c2bb802f09ea 0x2ddc3dc87b10c3e 0x300c279402f8a3e)) (q (w 0x138c4378577029a 0xb8c51440b38c3e 0x2cc4e6433d91ba 0xcf4664851f0f26) (w 0x237443140b3878a 0x14cc298802f0166 0xb6a059c3c505c2 0x15dc1ab87331766))) (q (q (w 0x169c2ef85d91616 0x8f44bd81f114be 0x29dc6644793845e 0xf543c982e30ef6) (w 0x16ac53b88648f27 0x297c2bb87750bb2 0x218c42981f105c6 0x14c401780b30f26)) (q (w 0xf1400482e10a66 0x2dc2004c0d90a3e 0x1a543d087af09c2 0x2ef2017c0090e42) (w 0x1c8a059c2a9029a 0x2434989150ec6 0x1c8606c851f005e 0x2ac2041c0e50105))))) (q (q (q (q (w 0x20c1d787650b1a 0x2d43e182d102c6 0x1f2c037868907aa 0x20e30f80b30d2a) (w 0x32940f789bb0e09 0x1d923c9c7cb086e 0x1d1c21b87931726 0x1f2c037847f0106)) (q (w 0x1a4c28f87c5101a 0x20e34487d90d2a 0x2dc3c4852d0dc9 0x295c28f8a7d038a) (w 0x1e4e4bd845e838b 0x1bc49781c503fa 0x20c311876314ae 0x1a2434983c50e42))) (q (q (w 0x36428f802f0012 0x214c65b87ce8107 0x1cd440b8a6d00de 0x1c8c03787c4838b) (w 0x8bc11c897b02f2 0x714041823d04da 0x1a4c06c851f005e 0x1d8c3ea402f8012)) (q (w 0x14cc4318a570f72 0x24349802f05c2 0x1e4a004c0d90a3e 0x2b043d8402f80de) (w 0x3322041c7a90f72 0x147c041833d11ba 0x25e43ea408381b2 0x20743dc873b10b2)))) (q (q (q (w 0x149c29180830d26 0x1762041c00901b2 0x297c46c845f0396 0x1e843ea889f00de) (w 0x8bc32487c50e46 0x149c28f80830472 0x71600480d90a46 0x149c0e286930fa9)) (q (w 0x24041823901b2 0x20c29580d88107 0x220c32c40098012 0x1992041ca5f047a) (w 0x150456041c58b0e 0x2c00786e6867b 0x149c42946598022 0x244c509472190b2))) (q (q (w 0x1e4e0a58a9c8ec7 0x25523d4c0090f7d 0xc6444347b18546 0x24a41d785cf1212) (w 0x2dc37a82d102c6 0x1c940378983018a 0x330a2e7c7a30c46 0x139c2e747b38712)) (q (w 0x1ea428f85230fce 0x2406c85310fba 0x30cc27087e28b9f 0x253410585a703c2) (w 0x1f743d187a90b9e 0x36429187e70a62 0xbcc0ba44e18012 0x1f742ec85e115be)))))))))) (q (q (q (w 0x2534118852b03c2 0x18142718a1f0fce 0x1e8c0a58c0f09ea 0x147c27087e50aee) (w 0x1ea4311800901b2 0x1e8c4bc872482eb 0x14cc3f287dd09c3 0x5d42e7c7ed0a5a)) (q (w 0x5d600480d90f52 0x31405b85cd0de9 0x25422e6c7a30e4a 0x147c2e647bd80ba) (w 0x3643f285230fce 0x243ee81750f52 0x243d487dd09c2 0x1f9452687e682eb))) (q (q (w 0x3640ba85310a56 0x243d187a90c46 0x2406c87a90b9e 0x5d62bf818a8013) (w 0x329a2e6c5ad0bad 0x14d4239425f84be 0xdd61ba84c888e7 0x173e32e83311009)) (q (w 0x2ab22c8c5911431 0xff45fc45d78052 0x1ea62548b1e8f47 0x292a36fc62f0dbd) (w 0x14bc148486f8a82 0x221e34789e28523 0x2952484c61312b9 0x9138c4e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,314468809833471633322033012780),(2,1769950938648330244),(4,16979255381),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(14,62871669684270893469147278),(16,1044931881915957381),(17,168),(22,73753035317191154599526564),(23,574474001110959607013480669337),(27,12027664488512367419431),(48,7969916788280344584325),(57,454914145604223049),(58,4612140924325849178129),(65,1148557008704118973),(74,549711271537546043973914738823),(75,77078356160951919358492861),(80,8744279165676485886020),(89,9003051565391755419781),(105,116558702772359),(108,6980034645),(112,7969898768932892041369),(120,508963938873499696),(123,262470492295739760873408970758),(141,995409876590117000),(142,9408879935013365555335),(155,8892371081156141301896),(156,9445818456959310438553),(157,138546250604636),(158,1153045214430691535),(160,3910970977696532963332),(170,77380587620352029118341288),(173,508963939410526255),(174,57181517570055),(179,105014636109975),(182,118758464233607),(186,1139543212782207150),(190,1769972931565568044),(193,35062686146509021792321613),(195,572025878461669447),(196,572025877991931983),(197,12483674284),(200,4169450606598088532013),(202,4280113054993776877613),(206,8523422693281852891271),(208,118757524684935),(210,851279296895164548),(218,508963937866604583),(219,69825296998447),(220,9408979022453853921468),(226,5132068673496845767985539390603436),(232,131957436235919),(245,106115355779217),(246,572010485164728352),(252,572024230469156911),(253,1153027620096778399),(261,139100905971740),(276,3910984495092619116572),(278,1153061705292783773),(281,139100905914525),(285,1148541612990996637),(289,563013732343971899),(290,9445602262733498425503),(295,9408979023553499766974),(299,508960090515644448),(303,140200551743647),(305,8854932610720404930640),(307,109414628679814),(317,80273342496835),(318,9408979020804653588671),(321,4686035998007800537161),(322,108311694327940),(323,109411205955716),(324,116008275722372),(325,124804368744580),(328,508962288800735305),(330,141303419248764),(334,11953868503918762827780),(335,11953940565911115702276),(338,8523395679932774531204),(343,954875284611965060),(344,77380587593325485431103688),(345,1026937276964839556),(351,4686022496006420889647),(352,468430992672546863),(353,12027664488512367419398),(354,12027736546106405347334),(355,12027736550504854511622),(357,9408884439714182586569),(365,963883583378350214),(366,1035941177416278150),(367,1035945575865442438),(369,1153060605781155999),(371,51682885648403),(382,77380587593330983257538729),(386,15053020595190753755202),(388,112709740839044),(390,1153027620231151665),(391,113809252466820),(393,5192928282312693409319150031200413),(394,120406322233476),(395,68009309341783832677711944),(396,15302631621),(399,3837341644433029382212),(402,1416255229902441518336545914659845108759035935),(405,1080990366486749295),(414,77380587593330981982445756),(418,508966138500735047),(419,6494042136800291659911),(423,572019280922140745),(424,72846304040972138493558980),(425,9445818439365111021737),(426,563012082607079492),(431,77380144799408472089501849),(440,77078356138423477337497759),(442,436900846203306001),(444,9371972920119111884869),(448,1080973868241920017),(463,8302034753246343667857),(465,9076843046387410083975),(470,1080987069898621072),(471,1071984270166769830),(485,9335137974922853712048),(486,6174711876),(493,1139534413736255647),(502,999917878962077846),(505,1013428127551529110),(521,563013732344258651),(544,596741507091464576815783280772),(558,8302030241950336450717),(559,8560158547195238596744),(562,106113073660028),(566,1135030266232471708),(569,9003096605238333579428),(587,2555846082063747991168796903096350),(603,837764099362398351),(619,132503634845865),(624,1139536613296570549),(626,15436906723),(628,37783433390986434754347077),(635,1062977070777794724),(638,572024230469492798),(641,4021867623168180863004),(646,1076488417469587590),(647,77380144848956314797605031),(648,5071206587893929989214439466221718),(651,563007134804648013),(653,563007134804353069),(679,179776997064803),(682,522476387627212868),(683,33551713361930227492012060),(684,72844274669414608440197254),(685,9335115478367811158180),(686,109411944308870),(687,633897237842002364171157373028),(696,77380144830940816776732848),(697,13429788193594314162220),(698,13429788191944442740780),(707,1080994217999302828),(708,1135039063399170220),(709,1135037413527748780),(712,2292187139941694766759676633104428),(713,2535581007852476998544656895000622),(719,15053047628335000698926),(720,14462814868921438027822),(730,1144046262788341966),(731,1080995317645164718),(732,1144046262788145326),(735,58337607344201802940522545),(741,99516003958812),(742,77380144848956864553672879),(743,633901773896676373164203933905),(745,7785431306752970793092),(747,108313439338637),(750,77380144848943670346776751),(754,6644531285),(755,117111344504966),(758,69825297104947),(774,124807187701924),(781,563000536661114948),(806,1139534413736353968),(812,981897982156275784),(817,1153060608667254972),(819,9408812373322977894598),(821,77380587552798586611278025),(831,1153061708313116862),(832,1040442026183917703),(849,1751958533056086060),(850,1787965337157812228),(851,1153027620096827559),(852,4280131071041755308100),(853,37783101295547713162223684),(855,3350797),(856,3350811),(858,3350817),(859,463922444504735775),(860,14352044320389790793794),(861,14499618272979467206722),(862,1783483730447679532),(863,1819512527466643500),(864,1842030525603495980),(867,37783101295547713162223652),(868,35062833733974060490727497),(871,3252551),(872,508960090515800143),(873,12876304794493026664514),(874,14942340130748496445506),(875,14610298737421724516418),(876,1153060604975915181),(877,4685909891720273322016),(878,80273342496875),(879,1071983720276877513),(880,7674552683927042113669),(881,92368775725188),(882,1026900988382969956),(883,900800198816596040),(884,1643872141999194156),(885,2271899778577775274351287710793789),(887,77077913394052657503928489),(888,954843394345042004),(889,12064648055249806393410),(890,105562915258500),(891,1134987379439861884),(892,1143994578694602878),(894,711654512695975969),(895,77077544414117043620905126),(896,631423777755100336306609701014),(897,9076770979996407218326),(900,657604719426961424),(905,8523595835),(911,122609573044256),(912,1080990369707794532),(915,67),(916,83572682702980),(924,76473561133181838197891236),(929,1080994217999302833),(930,138549002444924),(933,1148557008569901237),(940,59847953106111429574983815),(944,140203907358901),(945,77380587593330981445533873),(948,711649014467035166),(955,9408965512751395758175),(956,69825297096763),(960,56631627399206),(961,1040449724912705683),(962,8523364151435908554902),(963,9445872500154570481852),(964,1080944183911415920),(965,1139543210634780829),(966,9445881518899099844731),(967,1013428127148531847),(968,1148557008569901229),(969,604184865318366881486663491753),(970,99516071067732),(971,1031445275377049801),(972,8892371098750474723463),(973,60480052568102),(974,9408924951217557463185),(975,1031430430090764457),(977,1040455223679312073),(978,73753367372096930460377261),(979,963850593599782998),(980,1148538315932745878),(984,76473561146694288360972489),(985,77380144830941916221218992),(986,9335097462319832473769),(987,1148550411634647238),(990,69823878770936527629656199),(993,98965845491844),(1001,74357830281905344559308966),(1005,1035908187637710950),(1013,9335178533710396661980),(1017,1008886589873487968),(1018,9445872513900143747292),(1019,8449622216635707965641),(1021,1139534415213011140),(1022,563017031214735420),(1023,1148541615004549255),(1024,77380587633871627382128813),(1025,120954735788139),(1026,633901773896676373164203933900),(1027,8892344063958369771673),(1028,15302557813),(1029,633902378470275642222282490014),(1030,131956697628777),(1037,8117378109642684366948),(1046,9445818456959444656281),(1054,141304224686176),(1061,4612208482718910545949),(1067,141304223744096),(1072,70125630574459423940616337),(1073,131956831232073),(1076,76473561133178539126186157),(1078,47834259308563),(1079,1085493418036633764),(1080,1148550411634647206),(1084,463922444504809545),(1085,69827377741886),(1086,69827377741855),(1087,76473561187226681987113113),(1088,4612208495363965493316),(1089,140200686117036),(1090,69825297276990),(1091,9408965512753745240223),(1092,9408852908468805959873),(1093,463922444504735766),(1094,69827377766431),(1095,1153061708313116883),(1096,9445881522748330311893),(1097,63777849139285),(1098,9408839395470833500310),(1099,9408812373322977501337),(1100,572025879938170940),(1101,7822108621017824526366),(1102,8191327264457341788313),(1103,1067452076055724132),(1104,8744711522236567945300),(1105,9445872512251077689564),(1106,106115691282591),(1107,495453140528439366),(1108,977380085454241864),(1109,9408979022452780179644),(1110,4169450606599229481008),(1111,9408979022453115945148),(1112,8117382627536097214548),(1113,1148557007965921461),(1114,9408852909568586088641),(1115,977365238222061640),(1116,508967237945262128),(1117,977365238222078024),(1118,35062686146501874832449572),(1119,74357498236005668642955430),(1120,8523368657784919367830),(1121,69827377872990),(1122,9445872495206566863053),(1123,968384434159108228),(1124,73752777004220180550230217),(1125,972870438513459335),(1126,10201579644),(1127,69827377872958),(1128,9445881522748867313852),(1129,1157564204535644256),(1130,8191327264457543114887),(1131,10268344348),(1132,106115355779241),(1133,7822288786995836600404),(1134,1153054008711545001),(1135,1013430876867518665),(1136,72846082571931021915398279),(1137,1153060606586691772),(1138,972864940955279495),(1139,117111411384392),(1140,109961431121992),(1141,9445872508951536042172),(1142,16980549716),(1143,139648245416020),(1144,131951663906900),(1145,137997232881726),(1146,262470492037476332793191841836),(1147,631423777865780787003830722732),(1148,9408979020804787806397),(1149,9445872513898734166197),(1150,9408978994412549120030),(1151,9076901584935490994326),(1152,6641544022998964551812),(1153,9408852893621573304462),(1154,572025879535558743),(1155,1153060607526084765),(1156,69827377856604),(1157,98966583844948),(1158,8560262140434176327816),(1159,105015844151461),(1160,9445872508950931939516),(1161,8560320698774204096645),(1162,131956697399401),(1163,1134990675491397717),(1164,8892375584755768656008),(1165,6087948019062444695620),(1166,8449622213886123122823),(1167,8302007728899599098006),(1168,69825297342526),(1169,9335052421375286984858),(1170,77380587521269540660576461),(1171,572019281996005438),(1172,1040442026653720711),(1173,72846562326919316090921136),(1174,572019281996062790),(1175,8560158544446727987336),(1176,1153054008711561385),(1177,572008835561537558),(1178,689133764974657566),(1179,8892235973167320187016),(1180,1153060605781213341),(1181,609139345669368572183893950536),(1182,64685205987628932890542096),(1183,508960090515800137),(1184,74357940935341591244529842),(1185,2271904730338006202848682145497134),(1186,9445881522749001547998),(1187,262468981064678267941168398340),(1188,623995533130310267332200071364),(1189,76171182140357687318487176),(1190,139100905971886),(1191,70126110225840184923570312),(1193,1139531116677685405),(1195,76473634987712128721838227),(1196,9003096605238333579460),(1197,135802303979684),(1199,76473634987712128990462130),(1200,1026930679088848965),(1201,508960090381426720),(1202,9445818464106941382829),(1203,140204578291884),(1204,1153027619291390109),(1205,508960090515308561),(1206,307042983687519092713074475045),(1207,114905475416096),(1208,1067421839351775324),(1209,633901471333153050184327233708),(1210,58337681351856129391362140),(1211,1026930678283542597),(1213,1040433780048076967),(1214,7121289985947379646574),(1215,1026930671908069381),(1216,869299194304995473),(1217,1085494515534733448),(1218,436899746289025041),(1219,563013732344234069),(1220,309520072839564499570345607236),(1221,106115557138606),(1222,68725651431484),(1223,563000536661000252),(1224,4169419070955336572998),(1225,900799097895395409),(1226,9297920205609078169724),(1227,4280081520999218651204),(1228,522470888793849885),(1229,76168082578382767365202002),(1230,106115624206397),(1231,436900846605959197),(1232,572010484829167686),(1233,7121298999746523095205),(1234,9445881522749001547966),(1235,7822131125819473125460),(1236,8560320698775009263749),(1237,4949482416688578056022604863799428),(1238,563017031214735452),(1239,9371846778646742966353),(1240,35062686146509021792247844),(1241,113260906021007),(1242,4868332964281059952613237246247048),(1243,869299194305134737),(1244,8892267485169498333326),(1246,436900847075713053),(1247,508963389319012425),(1248,9445818464106941358256),(1249,74357129233561402807320662),(1250,4058752127208035762198),(1251,1153027620231094417),(1253,1153061705292939409),(1254,1144039663100477545),(1255,636364051456599911014633447560),(1256,572024230469492830),(1257,68725181661213),(1258,4665518777507808689520197888180360),(1259,959376132305633412),(1260,74357239914028594649227462),(1261,9076811514592278274246),(1262,468429892288585764),(1263,5192923331761572848961158962184408),(1264,106115557081245),(1266,55531042127940),(1267,8892362086054467592393),(1268,9076770979996205637767),(1269,572025877857533981),(1270,9003038032051945513128),(1271,314470321470415540720478142508),(1272,3837386689776091471910),(1273,1035941177416278183),(1274,1031427681311695017),(1275,69827377684511),(1276,68726255427661),(1277,9445746396616225038537),(1278,9445872500154570481865),(1279,1153054008711544991),(1280,9445818456959444779215),(1281,9445746394417134698655),(1282,9445818456959042117839),(1283,1026930676807311390),(1284,139100905963548),(1285,7969804174097384538246),(1286,118757524684933),(1287,1153027620231045287),(1288,1153027619626934417),(1289,132504104681649),(1290,463926292795432998),(1291,69827377725500),(1293,75564874335441879278280861),(1294,69218825511269061470003365),(1295,9445872513900143747260),(1296,8855473099851636269140),(1297,463918595878494230),(1298,4685981958111477874719),(1299,572025879736934494),(1301,70125113998060368868745369),(1302,77380587620358628872519861),(1303,9408979015306290381007),(1304,77380144857962415681773744),(1305,1067447680156934276),(1306,8302021240249378193558),(1307,9408852906269715513494),(1308,20605326119329653072614739004164243522),(1309,508966136420106257),(1311,4058752127208035786790),(1312,8191210148874180280465),(1313,7674750854955969683591),(1314,76473782561672966145056988),(1315,70126220906302428157116551),(1316,9408852906269715611798),(1319,123314344747336099095494722),(1320,42041784819391696973237511897744130128),(1321,71939277553794800009076881),(1323,131956697792617),(1325,1153027619291496607),(1326,1080973871933423697),(1327,139101174472878),(1328,9076870068535266418886),(1329,76471790025018299609038948),(1330,1153054008711487661),(1331,9261364533069014925476),(1332,77380661375799826956148886),(1333,508967237945434150),(1334,131956831232101),(1335,77380144799411771899838671),(1336,15302295669),(1337,125357748813929),(1338,4612109407376003186714),(1340,131400163344446),(1341,860283745827127432),(1343,9445872501802294223016),(1344,4612172464368527310884),(1345,4169432588350818648072),(1346,508960089911697440),(1347,6087948019062310453316),(1348,633902378470248625024578281678),(1349,1080989269927731296),(1350,106114683756605),(1351,69825498669118),(1352,123314603042287727034376258),(1353,4685896383670841393178),(1354,77380587633869974691815598),(1355,4169459613798752714829),(1356,9261373529272213880982),(1357,9408979020801700700329),(1359,9445777906967457898660),(1360,522470889196527684),(1361,572010485097168925),(1362,572010485097603104),(1363,9408947495606255362220),(1364,1080994217999442092),(1365,1148557007630377119),(1367,572017632325648415),(1368,69826371133471),(1369,77380587633871627382005948),(1370,9408812373322977894601),(1371,9335025395928628043977),(1372,119860593524928),(1373,8043748802220925706372),(1374,7674750854955835465861),(1375,1067415241476603984),(1377,77380587633871626241040558),(1378,1112515014659842217),(1379,4685981960860727042128),(1380,5192923329947888899567644306800796),(1381,609139345669368582630597296297),(1382,68725987008597),(1383,563013731270221853),(1384,9408965508355497582782),(1385,69827176046639),(1386,287234129375084692239252766724),(1387,307042983687519092713074475052),(1388,8523395679932775022793),(1389,9408979023553701462238),(1390,9408979020803647135934),(1392,4058752127208774099017),(1393,1004420927289540638),(1394,1139534415615606964),(1395,77380661380308928101482672),(1396,4280131071041889673284),(1397,1013429776953188487),(1398,141295700902000),(1399,76473561164703735578198173),(1400,134702322122836),(1401,4169459613798484222000),(1402,9408924972110828986569),(1403,72846340826363998915141768),(1404,4058752127208975425609),(1405,1026940575633997924),(1406,108312969494662),(1407,572025878662856735),(1408,69826370846779),(1409,9408979018054733668509),(1410,869298093988085919),(1411,1153027619291512989),(1412,981902380337037398),(1413,71939646596761015184359593),(1414,58337533764408135539343493),(1415,3837386685927331012676),(1416,1040453574143418569),(1417,4868365156464516008258654713487513),(1418,70126220906306276918108296),(1419,72846304000439192561197192),(1420,116560313417863),(1421,314474553190467105579088912466),(1422,121502545084448),(1424,9076798001593164415123),(1425,609133602681357536391301628050),(1426,572010485164277791),(1427,436899746758762513),(1428,122408425186410819356295234),(1429,119688342092277903713206338),(1430,4612194982366664065072),(1432,8855446076609772716231),(1433,436900845800652817),(1434,5172633493308612027649046307135638),(1435,508960090515283985),(1436,9445872506202488479932),(1437,1080983771162443888),(1438,563003284634443793),(1439,70125667467949770584162437),(1440,574473094970082794893887996036),(1441,8560262142083443769477),(1442,574473094970082798742581878982),(1443,633902378359595187678180262094),(1444,65289669010057028514799751),(1445,9445881522748665798861),(1446,77380144848953015792959657),(1447,1062975419631083653),(1448,4612154448320548937801),(1449,7933050321730756821124),(1450,3800466176181677580310),(1451,468430992672694351),(1452,896324634722041929),(1453,436893149621911583),(1454,1148538315999994054),(1455,436899747228549151),(1456,126455716831366),(1457,9445746397715736682697),(1458,67102983763327300746215558),(1459,1144031963700273247),(1460,495453140528439343),(1461,572019282331623472),(1463,55531511914569),(1465,172882219891445379294602827415091591757868),(1466,106115624304689),(1467,126457260343401),(1468,4280131071041755324484),(1469,4685981954811332124701),(1470,4990042282926429514369593045598345),(1471,436899747228942367),(1472,103912372674652),(1473,4280153591239049781284),(1474,8043708269822869651590),(1475,9445818456959444771017),(1476,75566940623003906559590578),(1477,9003002018649834406021),(1478,9445881516150320652447),(1479,1153027620096802975),(1480,508960090515300369),(1481,436899747228540957),(1482,9445881521099398504670),(1483,9408884439712303276198),(1484,9445881514501254799550),(1485,8523368657784919343254),(1486,1139540463197888669),(1487,9445881514501254660255),(1488,9445881516149314142367),(1489,8523538463),(1490,9076798002144061571207),(1491,1080994217999245484),(1492,8302007728900203028615),(1493,8191327264457945768071),(1494,74357129229057803179778183),(1495,9335137996365948010660),(1496,572025879938302012),(1498,1139528917520589001),(1499,5192923331761572853445514652680351),(1500,9335065933273747882177),(1501,572019281996005407),(1502,9003051565391419875492),(1503,572025879736934462),(1504,572025879736934431),(1505,77380144848956864553558185),(1506,9408852905719624155286),(1507,77380144857966262831538351),(1508,9408852908469007302810),(1509,1153061706366836926),(1510,9445818456959444689053),(1511,8781695141207319584934),(1512,1135039063399170237),(1513,9076798003793396162695),(1514,21104030009139818081447655068085469228),(1515,999917878961823879),(1516,77380144848956864486310063),(1517,67405584369311056089612424),(1518,633902378027517763353822347440),(1519,797199263834374224),(1520,9076798003793396162710),(1521,9445818456959310561485),(1522,972888030699503751),(1523,1148557009375502556),(1524,70125667467947571225632921),(1525,9335065929974743187652),(1526,1148557009039925461),(1527,69823915560818241636016264),(1528,1013420428419604630),(1529,981901280825409620),(1530,999917878961578119),(1531,1144046262788145329),(1533,69826371084375),(1534,123708548259990),(1535,9408911461862038323398),(1536,17614238560735380151456110419145769004),(1538,2576128491667288936085707345477676),(1539,9335137998564367016093),(1540,119860593524888),(1541,1135026966690889852),(1542,1013420427345838225),(1544,96768366002309),(1545,436900846270406673),(1546,53332622811168),(1547,1008926177124515936),(1548,436900846605951005),(1549,572010485164269597),(1550,572010484694507549),(1551,77380587593335931865243849),(1552,1035947774888738918),(1553,1139534413736353961),(1554,1139532215585317016),(1555,3837359664329499680836),(1556,73751411787505797157691526),(1558,69823436013043914066395305),(1559,5756068751473363353631),(1560,9445746396616157954201),(1561,77380144857960215047700649),(1562,549710667369995835210221011076),(1563,119860593524904),(1564,4686022496006420889679),(1565,74357498236005668642668679),(1566,8560329705974398263431),(1567,1157565304919687264),(1568,119687567288493311217205314),(1569,116561924391109),(1570,792726454290939941),(1571,118757524660360),(1572,968384432145899670),(1573,572025878663061566),(1574,963883583378350217),(1575,8892344059559182409885),(1576,572010485164728400),(1577,1148550409084190889),(1578,2150187984958800258232302042628102),(1579,77380661164107554523840542),(1580,74357461301979076927676551),(1581,8892344059559182409887),(1582,2292182188181463838263381710028846),(1583,972861642219069575),(1584,1035941177416278159),(1585,436895898468065297),(1586,76774168810667520975085650),(1587,13221199957),(1588,563005485268770889),(1589,572024229798355023),(1590,702645113142878293),(1591,2150158270771006118243477641109550),(1592,4612194981816908292169),(1593,508967238012370989),(1594,37783433390990833404936269),(1595,468426593351049284),(1596,1148524020670898357),(1597,1153061705292882089),(1598,554003234286264358),(1599,4685981958661636603942),(1600,1153061705292939436),(1601,1153061705292841117),(1602,1148541612991094953),(1603,77380587606836832391102641),(1604,119860593524916),(1605,1153061705292939433),(1606,73753367372096930460311721),(1607,9003096601389706879145),(1608,1085493417432424617),(1609,77379812776016898638127273),(1610,4706043976286440924873786215661721),(1611,139101174169726),(1612,869299194305134761),(1613,1148557008569901247),(1614,549703715050255731682994004103),(1615,75566903486297736943493277),(1616,140204712665257),(1617,1148557006153883817),(1618,574473396352879371023644090504),(1620,633902378470167539337812926622),(1621,5608458778882962325536),(1622,5192928284428498070106432943407262),(1623,1040457421158785193),(1624,1148540514217754783),(1625,633902378470293669817414828225),(1626,981897982155915292),(1627,8449514115399096279176),(1628,9408979022452780179613),(1629,999903581552427155),(1630,9445881522749001294014),(1631,77380587521253595862704287),(1632,633902378470266645471005515964)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720568,get4 s2720568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc2140c281128d 0x192453143718966 0xd7e204835e928f 0x2e42017c53f005d) (w 0x9fc62a4951890e 0x23de30188f684ff 0x2c4a04ac00d0129 0x15442c94955900e)) (q (w 0x25762a88c5c8b27 0x16423c9c6270f25 0x18740c145918aa6 0xc4e12e83128307) (w 0x2be24bcc61d15a9 0x187c43f49bb8a4a 0x256188809490ff 0x2792189c68d0625))) (q (q (w 0x19040ba49c98526 0x5d611986610cc6 0x8ce1c485ad0bbd 0x16b631f844b13bd) (w 0x1d0e32f874304f1 0x278e1c983870015 0x882468cab311a1 0x45c09149e5820a)) (q (w 0x28660c28aee822f 0x2e12514c31905f5 0x129424d87ff0022 0x112c24e84d4947b) (w 0x292e1688286893b 0x293642e852310c9 0x29563e685230f9d 0x1cd2280c50107ad)))) (q (q (q (w 0x205a52cc7330a46 0x214a531c5310a46 0x298e53188150a56 0x169c4c18c4d1615) (w 0x29b439045a7830a 0x1f5429387ce8e43 0x80610082209307 0x205a480c0e51201)) (q (w 0x1972536c81d0a4e 0x118461b4a778c7e 0x20c4554a7d889e 0x18f44008890953b) (w 0x79413a48018c42 0x2a20bac23f02ea 0x23e047812b06b2 0x2ab61398c8704f1))) (q (q (w 0x5cc01081a902ad 0x2ace0e1818a8043 0x2b06271814d1351 0x122624483b91525) (w 0xa12549c5330b81 0xab4155800f0022 0xa7e365829e8557 0x3222156c6951559)) (q (w 0x91a56ac44f08c2 0xeec17342478436 0x14741b4804c85cf 0xd6c00742d785ae) (w 0x13c454f4adf865a 0x16b432e8beb0a72 0x297c25e863f077e 0xf6c5dc82ad027a))))) (q (q (q (q (w 0x115c20287bf0d2a 0x1c8c1ea80230f96 0xa145f542ad8c42 0x3c00580110512) (w 0x136c09e82b10732 0x1a4420284570272 0x13c615687230563 0x1f2a2cfc6c10b3d)) (q (w 0xab639182ad0562 0x1f1a239c61f08e5 0x297a54fc009055a 0x2be613b8279038e) (w 0xf4a589c44f1009 0x2c7e310844f077e 0x9c2597c0831981 0x19fa13ec1b904fa))) (q (q (w 0x29f425688ab11f2 0x2e845a58621186e 0x7c413e48f984ba 0x15841468ae884fb) (w 0x196c5ee84b894fb 0x24da25cc67f089e 0x15dc0104b6d80de 0x8629e897b0bb2)) (q (w 0x120435b88a90e45 0x2411c87650f9e 0x22aa2ecc621165e 0x176631085d9079e) (w 0xf4c5388a5514f9 0x18045f3881b1122 0x220c2d580970972 0x8bc3e78a130316)))) (q (q (q (w 0x2cbc3248239047a 0x9f43d040978c42 0xf5431084bf012e 0x9f454d815484fb) (w 0x18f450f8883195a 0x6e42bf88ab089e 0x18841ea84bf012e 0x32439f40978bb2)) (q (w 0x32439241558fb2 0x324466427d8f7e 0x2e3225cc7bf0c92 0x8bc644818b095a) (w 0x9745d08239047a 0x322454d88f88bb3 0x2e842ec88ab089e 0x176612e86211696))) (q (q (w 0x180611c84e71459 0x1e440c5879f0f71 0x19fc2d9860110b2 0x118459d84b5197a) (w 0x17643ea88b3089e 0x50c10345d984ba 0x2edc45286090c03 0x1ade11c81f106a6)) (q (w 0x1e460bf818104c9 0x287a3dcc0dd0e39 0x18fc155481b8c0a 0x1fd217ec7f505fa) (w 0x181c1e948918c7e 0x28b624d8b9491f3 0x1ed426b8bd90315 0x150c2bb86050c82)))))) (q (q (q (q (q (w 0x29f612d8b9889af 0x2a6e39a89bb0e55 0x2ada17ec4d705f9 0x8e456244d7880e) (w 0x22262028888956f 0x44562c28917d5 0x126c3ff82ab0016 0x160422b84051772)) (q (w 0x30c1234b2f97da 0x22bc1df8bc90192 0xf4a123c62108ae 0x2e4462800f050a) (w 0x136c2d68607018e 0x115c310840513be 0x277e202813c8b5b 0x173a53ec5b314f9))) (q (q (w 0x115c3108889165e 0x19a464b48898c7a 0x29b64318a6c965f 0x81a444c889165d) (w 0x8e447d814b0c12 0x22bc53e8a5e9697 0x136a457c4570c42 0x188431e85cf080a)) (q (w 0xe1c26845cf88ae 0x115c4ef85ac94fb 0x18042c38b388b5b 0x115c40286090472) (w 0x129451748058c42 0x2ce60f28a5e945f 0x132a04bc5d9012d 0x1f0a2ecc3770876)))) (q (q (q (w 0x16ec04b4b7180a6 0x94c06e8932812f 0x1ece29d87b29267 0x6ae05381ab0039) (w 0x297c0f580910039 0x1dea048c23d045e 0x25ac37d4b859746 0x4cc37d4b8d8e76)) (q (w 0x82c5044b918e36 0x282603583028417 0x2e664e885eb10f1 0x23e631088f90cc1) (w 0x1d52223c6d3088d 0x10ec26246d38186 0x1b6c264443b86f6 0x2e862c685da8db7))) (q (q (w 0xf5c1ec803504fd 0x2a3c4428b72806b 0x1a4c04b815484ff 0x1d7c097877e812f) (w 0xf5e2c78bfa82ab 0x9e413b81cd14bd 0x7360f780690152 0x2f0a5b9c0c90f7d)) (q (w 0x58452f4bb38d26 0xc0a5dbcca502f2 0xa9c203806f0a8a 0x9fe0c6827e9773) (w 0x12e406480970fa9 0x1a4c17140979746 0x12e606487650faa 0x95c5e1c09716e6))))) (q (q (q (q (w 0x16ec5e14bc98046 0x10944014bc38046 0xee415b84c5088e 0xf641ee837f0522) (w 0x37404b8ba30da6 0x1c9c0048649025e 0xccc59844479792 0x58c05480a3009a)) (q (w 0x2e43e1808701ca 0x1f645cc87cf018e 0x1c1447e806903de 0xb843df87650faa) (w 0x1b4e25f81330192 0x1b4c06480c30e8d 0x2f240118bc3088e 0x21fc25c87be888f))) (q (q (w 0x4bc46b46d38b76 0x12e625c87ec9007 0x14e403481ef176d 0x1c1409988d690ff) (w 0x1f645cc87cf10fe 0x12e43b287bf11fa 0x32400488030da6 0x111e2238bc90046)) (q (w 0x1c143ec86890399 0xe145b9836d0192 0x25e01180971746 0x3e462380e50f85) (w 0x1d94454806f018e 0x132404b80c90f8a 0x25e22380230012 0x1f0c09780e50ec9)))) (q (q (q (w 0x311c06480c711ae 0x239c203806f01f2 0x8c0048447012e 0x32447e87d8812f) (w 0x120423f802316e6 0x26ec42f4097812e 0x154c13140e58aa6 0x6f42d042638aa2)) (q (w 0x3944dd8a150d76 0x6f634482e281cb 0x1ab400283bb10d9 0xb94175801700a2) (w 0x1639382bb02ba 0x2332028c60b0f61 0x57633480970c92 0x1ada1ddc5b303a5))) (q (q (w 0x2e8c38e44478d26 0xd2223c4470973 0x9bc1258927110a 0x2a8c5c6837f03de) (w 0x1cdc36d84c9182a 0x1c8c11c873b08fe 0x1c8c066871b088e 0x8c31087250e7e)) (q (w 0x229201ac15d012e 0x7bc137824b04fe 0x1cec38d8b910876 0x1c8c11c8447019a) (w 0x8c31089330e3a 0x1cdc39280350e4e 0x25c0ae873f08fe 0x1dd44998864806b))))))) (q (q (q (q (q (q (w 0xa9c52582fe812f 0x2b04203806f0172 0x1cd4293873a82bb 0x1f9c29187e484ff) (w 0x168629587c4888f 0x135a2d9c5310ea9 0xd5c16f800f00a2 0x1bc5dc8b1f05fe)) (q (w 0x1461538621080e 0x147c3908a6d04fe 0x135e2d087ce85bf 0x168639a852b0e55) (w 0x1ab63f685270fcd 0x1ade3f6852d0fc9 0x21e414683b117d5 0x13541b6847505ca))) (q (q (w 0xaec22b840509b6 0x277c1238ab88da7 0x115c5f688010b02 0x308424e80968db7) (w 0x135426d8475118a 0x25e22b89df080a 0x1cfa24ec6db0e49 0x3243e546db91de)) (q (w 0x200601a8731006a 0x1c8c62d84b91161 0x1c9422b80090c92 0x12e640080230562) (w 0x20045b986950b59 0xa8447c45ad8972 0x100c39188050472 0x2cbc39f858f1536)))) (q (q (q (w 0x1ccc39d87250d2a 0x200422b84b90b5a 0x33c39444b98046 0xe241ca800a9007) (w 0x115c17e87ea900b 0x1fae457888885fb 0x1514028449d893a 0x3c1558ac490bf)) (q (w 0x277c12380b9018e 0x160422b8687080a 0x142a123cbed0b06 0x21962c789c5041e) (w 0x2e1241ec83d05f9 0x1daa436c7ed07b6 0x21b21edc7dd07b6 0x217c1ed82bb10ca))) (q (q (w 0x8c25c883d07aa 0x1b4a41ec253006a 0x1b4e3f6881d0d2a 0x124c2f48ae107b5) (w 0x1b4c2c789270ce2 0xbf634882fc87b7 0xbf440980510e61 0x14628f82df0a56)) (q (w 0x2442b849d0db5 0x20f416fc2fd006a 0xf5401a80511002 0x1fb224ec0230972) (w 0xf6a369c7d51846 0xb7c17e885f093a 0xf5401a80511002 0x2d2a028c0230972))))) (q (q (q (q (w 0x1c8c16fc7250d2a 0x1884400845700a2 0x25a028c4b90046 0x8c3f38ca10d2a) (w 0x14439a8035108e 0x13c434385ce80a3 0x14439180350562 0x308c39240979002)) (q (w 0x8c04b88010b5a 0x1c8c12382ac812f 0x91e04b8051006a 0xab412386890fd5) (w 0x8c17e8051006a 0xb7a01ac801012e 0xd4064862108ae 0xd604b88010046))) (q (q (w 0xc92028c6a30d85 0xa4c35540979242 0xff41f542478a5e 0x14fc28c42ad8942) (w 0xdfc13142df859a 0xfdc1f542fd90ce 0xa4c2aa4325877a 0x169453043db8c2a)) (q (w 0x12e62fc83ea893b 0x1da278cb430509 0x17d464f43298652 0x296c1158a128aab) (w 0x283a2d2ca6513fe 0x1a1c54445ad838e 0x17d622584d48b9f 0x1f32351c62d110d)))) (q (q (q (w 0x198a355c97716f2 0x1f22361c57f047a 0x1bc236dc7c70012 0xfaa3f5c0350012) (w 0x127c53e48018592 0x215e1498ae8907b 0x2002048c23f0121 0x2d8a400c49f07fa)) (q (w 0xd4242fc3fd093e 0x2cec61082851576 0xff400780110016 0x219e00880d490cb) (w 0x21b6584800917e5 0x18bc1f5860b0a39 0xd5c00782dc90f3 0xe6c608808490ff))) (q (q (w 0x297c0e68af914f6 0x9e413b8939047a 0x221e34a81ef00d2 0x3cc16e8a350021) (w 0x11040108b1901aa 0x5fc61183ff0562 0x73c49c85ad030a 0x8c34a81dd04ee)) (q (w 0x115c22588668043 0x308c01083a91862 0x8c0ee8939110e 0x17cc45140218d2a) (w 0xba64bb82e890cf 0x147c29c87c50f8e 0x16b461186050a2a 0x1a540ee8277039e)))))) (q (q (q (q (q (w 0xba43e2488986da 0x147c30f8c2311da 0x222432e85f70a2a 0x219c1f88b7d056a) (w 0x38c62383c3009e 0xdb4462833101aa 0x308c010845b1862 0x73c49c85ad07fe)) (q (w 0x8c34a81dd04ee 0xba607187c28043 0x7742d68c110041 0x17d2010c0230d2a) (w 0x297c3c345f58932 0x84644869507fe 0x8c61186950bea 0x17cc25c402187fe))) (q (q (w 0x1b4c51d87048973 0x7544438c230f8a 0x1584502802304f2 0x13641ab84b90cbe) (w 0x1a541ff8021093e 0x9e413988d9043e 0x17de34a802314be 0xac0ee85ad02e1)) (q (w 0x38c18785f700c6 0x13641ab83ed01d2 0xffc0118021093e 0x7740b840218d2a) (w 0x16b4011806f0bef 0x2e72369c6950042 0x308c0f380d512aa 0x2aec52f82790046)))) (q (q (q (w 0x44144828517d6 0x17d44fe800b001e 0x1a54010885f07fe 0x77449c80d48f0f) (w 0x9ca443c6951846 0x54c3268239121e 0x5fc0c286d3110e 0xa241428beb0f0e)) (q (w 0x17d4005800f0022 0x1a5401089fd10be 0x18b4156402187fe 0xab6010872882a7) (w 0x8a369c6170f8d 0xc0415987878a8a 0x127c22b8bf505f6 0xab4575800f107a))) (q (q (w 0x1a541fe85f51576 0xff434a89fc90bf 0x22262fe8a98910f 0x222443388ff0cb9) (w 0x217e443885e9147 0x194632885e30ca5 0xfb41f8841f0975 0x120c2ca8674883f)) (q (w 0x14a62948b0e910f 0x22be2d782d317fd 0x22c63e480d911ad 0x2316382806b0f89) (w 0x21c2473c23d1149 0xf4a438c7b70096 0x1942477c2ab08aa 0x8ac12248f98ac2))))) (q (q (q (q (w 0x91601181fb046a 0x23f6143828907d5 0x10f437880cd0025 0x3643f048ff886a) (w 0x165c2ca895c921f 0x1b0437685749243 0x1bb61bd8a968aeb 0x164a499c47f1731)) (q (w 0x2b3c32789558c6a 0x18dc4aa49bb887a 0x27165a888f492ab 0x277e00480351049) (w 0x7c446c879f0a91 0x32224fec17102ee 0x13c2507c4af0952 0x1e0c20082f913d2))) (q (q (w 0x1b6a278c2cd0c5e 0x11ca36dc7c9006a 0xffc26c44738aee 0xc7e191831e93d3) (w 0x392107c20f1115 0x292e27f86330c6a 0x287a4ccc6171331 0x23d252dc63d0d0a)) (q (w 0xda43804a7d8696 0xda6095862d06c6 0xfb45b283630249 0x2a5e0998b328e03) (w 0x27ea54cc35705b9 0x88c4c649fb88aa 0x2b164c683c89537 0x27a2570c4850989)))) (q (q (q (w 0xf724f4c68f0942 0x1440ed42b7856e 0x2be61268b0080a3 0x220614785691101) (w 0x1412161c6f30585 0x261a01bc507006e 0x1352379c4350c26 0x24224c3c4990892)) (q (w 0x26344e94b018ac2 0x185c5624b0f8886 0x2c7e23a887c958b 0x247e1ff80e7123d) (w 0xbea597c4b307e9 0x220238fc3eb0e3e 0x121c60b443f887e 0xfd447e893507fe))) (q (q (w 0xc241878287062a 0x23d2599c3d50512 0x17a410b8193137e 0x22e44e885c10376) (w 0x6ee299858f18fe 0x48c0808c990dc5 0x1ad409a809b1366 0x16342ca851d060a)) (q (w 0x6ec3ed8b750b8a 0x10dc37b8cb5047e 0x131421a8433084e 0x47c299837f04ae) (w 0x305c25d86f10dce 0xffc1fd840107c6 0xa1c13d86dd0516 0xc2418a830f1572)))))))) (q (q (q (q (q (q (q (w 0x40623a824b0cd2 0x48e1ea82531269 0x1bc421984270375 0x9ec36e842507a6) (w 0x13141bf8289050a 0x312437141bb86fe 0x247c60b81bb0cb2 0x18bc3ed82530ed2)) (q (w 0xa2414383f10be6 0x48c1848315061e 0x6ec1f081008377 0x26fc527410188ea) (w 0xdfc4e884c50bd2 0x85e14783cc8377 0x6ec2418b29149e 0x17040c986bf0d82))) (q (q (w 0x934128858f15e6 0x1b9c53687db06fe 0x10043178c170de2 0xfb41fa83ff07f6) (w 0x1b742dd81230202 0xc3c144828704f6 0x4063948309062a 0x146428981cb0b71)) (q (w 0x6ee31989ac8247 0x1b3c01b43e1886a 0x18a41fb83d28d6b 0x23fc2218c170de2) (w 0x1bdc0098a17084a 0xa141118239046e 0xc541878ab90512 0x18a41e946dd8612)))) (q (q (q (w 0x14b44a48afa9367 0x2bea4dfc5bb0a3e 0x26fe29689bf0c4e 0x1f6c3178b330e51) (w 0x1bdc43d8475177e 0xab455c4a4f8202 0x293c1848315061e 0x1b9c4ae86c8855b)) (q (w 0x32bc29f86f10dca 0x147c60486e30192 0x16342cb862f0a26 0x178c2f4863b0fb6) (w 0xa2c33989270cea 0x221c142828704f6 0xab460b8101151e 0x40618a8309061e))) (q (q (w 0x180c23586010389 0x3240608ab70bfa 0x11d460486e31666 0x1b7455c85bb0202) (w 0xc3c1568a4f0c46 0x4063e183150612 0x328c26288ff0ded 0x1b9c37181c586fe)) (q (w 0xa2414383f10802 0x1f0c23a862d1572 0x40437c84a1182e 0x9ee18a830f0612) (w 0x305c23a81c51571 0xc2408086f90942 0x4a0e2c315061e 0x1bc060871f025e))))) (q (q (q (q (w 0xf8c37181c50cb2 0xa1c14287c304f6 0x12cc3b4862d0512 0x40437c84a1182e) (w 0x7161848315061e 0x7141f580f507e9 0x1be43168289050e 0x260207ac7290202)) (q (w 0x324394410184ba 0x1fac4df80d90de2 0x3d458482850516 0x1f0c184830f062a) (w 0x89c15f88f481eb 0x7162228431044a 0x2e9213dc49f1749 0x31c14542ad8932))) (q (q (w 0xfec1f78ba501c6 0x1ff215fc60b0bfe 0x18cc4848c39038a 0x3143d341c58ac6) (w 0x110c5b74309816e 0x17c02987a687c7 0x16403187a6888b 0x187445e83c68c07)) (q (w 0x1276169849c878f 0x18ee055835d0145 0x21fa32ccbdb07d9 0x135426c844908aa) (w 0xd841b283ec8d93 0x18bc16989d886c3 0x1b7622a8be286cb 0x1942323c64713c9)))) (q (q (q (w 0x175a371c2270ad6 0x10f45c945d7834e 0x11cc50e89588e3f 0x12645f047698c3e) (w 0x22f60f881728fd7 0x252a1a8c2cd06a1 0xaa45a783030726 0x252e649879291ff)) (q (w 0xa1a4dfc23917a1 0x30d24ecc02b0162 0x1a2c57349e58946 0x293e59486be943b) (w 0x2ade2bc85430bc1 0x2ae6183831108dd 0x18d420a810f0c9d 0x310436b84c70772))) (q (q (w 0x37c1ee4415887a 0x1e743df42bd857a 0x66c03b43dd8446 0x3f41ee81110ca6) (w 0x1d943ec86b10d5e 0x120423f84c3060a 0x1c1435282bd08ee 0x1f5421e8acf167a)) (q (w 0x1f5c1b7841506fe 0x1f043e883d50db6 0x1ac407e811280ef 0x309c27783050032) (w 0x2e543e74019852e 0x11f43df8a4b0d1a 0x16ec3e084c508ea 0x1da07ec631087a)))))) (q (q (q (q (q (w 0x663e887c10032 0xca408a84c305cd 0x2e4c00c40018002 0xdbc18286af0002) (w 0x15bc2b187d501fa 0x194c2f486350ada 0x2cf43ec8acf0c9e 0x1f443e08a73142e)) (q (w 0x10f417087cd0c32 0x6646287228003 0x1de55d82c90015 0xb7c3e1895712f5) (w 0x2cc61e862f0f6a 0x1e844c1861f09c6 0x1f1207ec51f101a 0x16ec29989831622))) (q (q (w 0xd641978c888223 0x11246444113882e 0xe6c1c78c88822b 0xa5e07482e88337) (w 0x1d9215ec1cf0315 0x18e44e842df81ce 0x1b3436786bb1656 0xba635a86bc85cf)) (q (w 0xa9407680eb11f9 0x119c2be88a2860b 0x254c1f684b11912 0x2b945f18c888653) (w 0x32221cdc5f5140a 0x13521eec38d0732 0x10565028bcd08ba 0x135426d849907b9)))) (q (q (q (w 0x177c0d682bc88bb 0x55a0d6c2190bc2 0x1b7408a42bd83ce 0x11761fb845d140a) (w 0x2e0a23bc83d1911 0x18542b38b6b031e 0x4bc480876489b7 0x194e3e388d7018e)) (q (w 0xad4166892d0f9d 0x93412882288d4b 0x11d423f89c28453 0x1ac609787468d5f) (w 0x15c2173c2e7006d 0x297c3b14571872a 0xa8464446b583ca 0xef41b283510f46))) (q (q (w 0x279c46481148d7b 0x1af452a86250f2e 0x322208ac3f7077a 0x1faa35ec62511de) (w 0x2b043e186bd015a 0x138c1b287a1187a 0x45426b8a730c5e 0x45628f83bd07ee)) (q (w 0x2c41f784210c21 0x18bc31283bd015a 0x18bc24e40b189c6 0xaac2bc89588843) (w 0x1f0c05884211912 0x1e843ea8c3d1582 0x1f1426b853309c6 0xbe2058c6250a3e))))) (q (q (q (q (w 0x127658882cd0226 0x32242288b270e8d 0xdb41d083950e0a 0x15e63cb89e7084a) (w 0x1e842bc8bb90e45 0xa9c3cb849d1306 0x1c8a058c51f0162 0x15e658b849d80de)) (q (w 0x1d92367c0c7052d 0x1c1464484ab1826 0xdb41d0839506b2 0x1e8458884750af2) (w 0x2c4539880d14aa 0x15e61fd87228163 0x126435e40b18162 0x260c406811106ca))) (q (q (w 0x1f2c1fb81150faa 0xfc2058c3bd0162 0x34416c8111852e 0x2252068c62f0f86) (w 0x2e043eb4115941e 0x2d745e982dc86cb 0x1d8e43e87648daf 0x1e763e285330fa9)) (q (w 0x10143e480d90f8d 0x2e43e3483d87fe 0x1b4c1e4489581b2 0xfd41d883bd0f8e) (w 0xd5c089842501ce 0x1312464c4870eca 0xfec1f548ef890e 0x100444e48fd877a)))) (q (q (q (w 0x227609887230eca 0xe2c3e58705163a 0x1b6c089836d070e 0x843df495786ae) (w 0x18bc53049598db6 0x270e28f84d714e6 0x132c09780bf0e8d 0x25643e5842506da)) (q (w 0xfb40738765052e 0x279e36d811306ae 0x292e36d8aab0f7d 0x2dc2530c2e30f41) (w 0x46445280a3161a 0x4ac235821d01fe 0x279c07383fb024a 0xc4436d832f0226))) (q (q (w 0x17140ea872306ba 0x1a4c3ea83ad0656 0x270c1b6862f14c2 0xd6c25f835712ae) (w 0x1c8a08cc7bf0db6 0x13143ec81191192 0x1b6c212836d1496 0x1f2c48f87228233)) (q (w 0x46636d83570232 0x23ba10ec9590e45 0x8743e5842506da 0x251434487be9193) (w 0xd6c46487d90c5a 0x1d92464c1130db6 0x2b2208cc8c90232 0x17cc1d286930afe))))))) (q (q (q (q (q (q (w 0x23261f683f50802 0x13fc1468293128d 0xe9454c82e50b76 0x23be15a836d0f8a) (w 0x2324477840101f1 0x21c04688a514be 0x39c0928127013e 0x4cc3b287050f7e)) (q (w 0x10941b684cb025e 0x106420e86db0226 0xcbc64484530e8e 0x2b943e58ad50f8e) (w 0x2c9c382409f8232 0xdb407e88c98742 0x114c3a386db084a 0x2b943e5832f1912))) (q (q (w 0x1e82477c09f0232 0x135c53985770ed2 0x27c47783a50ed3 0x4645728ad5065e) (w 0x2d43e1409f8e46 0xe9c04380bf0233 0x39c089841d024a 0x22343b28c510f92)) (q (w 0x1f2c21287d706da 0x1c8c19784690622 0x260a477c09f08da 0x23543c287010742) (w 0x1d9407388ef0802 0xdb4628888d0f92 0x1f2c3eb8113084a 0x11a420c8723083a)))) (q (q (q (w 0x19e2380c09f065e 0x1e845a785d10b92 0xa5c1668a551306 0x18b420083ef16ba) (w 0x2e5434687be8b93 0x17241d284d70ba3 0x106c20c87230226 0x27c19784690622)) (q (w 0xb6a2e4c7010fb2 0x135c53987b710e2 0x8b43d042db874a 0x802438c7bf0d1a) (w 0xbc44180f513c2 0x5e40a3814d02c2 0x47403681ef02f6 0x1e844c1880d0f7e))) (q (q (w 0xb6c43887d50756 0x1c8c38087d90b92 0x11b4188841b083a 0x147c04f832f08d2) (w 0x8646488248805f 0x7c413c8c4304ee 0x11340a6c7bf0f42 0x29cc29987d507ba)) (q (w 0x133c04f832f0f8a 0x311c06a4201805e 0x1134391806f11fe 0xe7464487a1101a) (w 0x27c1978201070e 0xbe01784cd0a3e 0x8061c387a31911 0x32241ee83870f39))))) (q (q (q (q (w 0x926017832f0892 0x1d9407f82550251 0x58c44687c30f7e 0x1edc1d78b0b0fb2) (w 0x11bc1ad835706ba 0x1f5c19781131912 0x323412487cb013e 0x138c29987d50c4a)) (q (w 0xbc3e287a11582 0x3fe28f8a7309ae 0xc4416d8c510fb1 0xcbc212836d01fe) (w 0x2c43e482490f96 0x138c4a440ff805e 0x147c40682a70c4a 0x10941b688c90253))) (q (q (w 0x9243e5809f065e 0xbc228874701fe 0xb6c464898285b7 0x10941b684510e8e) (w 0x3fc01782490f96 0xe2409489828493 0xbc07f82491912 0x1c8a017c09f065e)) (q (w 0x32241c3846f0186 0x49a07fc09f065e 0x1f64093c25d0ca6 0x1c8c3df84c508fe) (w 0x1f2c2658b7f0eca 0x1f2407f8449083a 0x10941b683c51622 0x2d3c3e640ff8226)))) (q (q (q (w 0x92620087228253 0xb34234841907d6 0x3643e4862f0402 0xcbc08980ff0f8e) (w 0x2fba07fc02f013e 0x1f34011805f0056 0xa5c15a87bf1322 0x1f243178be107d6)) (q (w 0x112420c87c701b2 0x44c1b68c890752 0x1f143ea802f065e 0xae266872301fe) (w 0x18dc0eb81d91389 0x26b42e385e90c6a 0x2b04187405f8ac6 0x1f2406c87c7112a))) (q (q (w 0xebc28981630c5e 0x17c3e684e30a72 0xd0c1b687d10f82 0xe3c382835706b6) (w 0xbc212802b0046 0x1f1404f87d70faa 0x2ae2015c72301fe 0xe9418884690186)) (q (w 0x1c8c19780ff0056 0x5344bb402b813e 0x18bc1f582b505ca 0x10643e380d90f92) (w 0xf743e28449089a 0xdb426784cd073a 0xbc04f832f0226 0x17443ec405f8056)))))) (q (q (q (q (q (w 0x39c3b2888d01ff 0x8063468b9483b3 0x18bc5f081d90e45 0x2d405f831485b7) (w 0x1d9407383f505b2 0x103c31784c5090e 0x1f2c20d841905b6 0x109408987d70056)) (q (w 0x11b4197846906da 0x106c07f805f013e 0x27c197805f08d2 0x132a07fc1130056) (w 0xe841668705113a 0x44c212836d01fe 0x3fe02f87cb0056 0x1c8c1fd81d917c1))) (q (q (w 0x1c8a0ecc62f0836 0x18bc089835711fa 0x76464442db81fe 0xcbc08980ff05b6) (w 0x1f5c02f87cb0056 0x106c2e840ff813e 0x11bc18987be83b3 0x11fc3ec862b03b2)) (q (w 0x1f245bf8765098a 0x44c212836d01fe 0x17c3e5802b065e 0xbc41f6402b813e) (w 0xafc0638949052e 0xcbc08982a70c4a 0x1f64367811480bf 0x17c3e68563158e)))) (q (q (q (w 0x1f5c197836d0faa 0xac3e7802f013e 0xcac467405f877a 0x247c3b287d904a6) (w 0x4a401140ff96ba 0x1f6456385610ac6 0x1f3c1f48297168e 0x2db43df41298faa)) (q (w 0x1e043ea81590f42 0x158427987cd0ac6 0x1f642f985ff1212 0x766200811517c2) (w 0x1f2c15fc1310995 0xdb41d0839d0e0a 0x17c05f846c85b7 0x1d9416d82970802))) (q (q (w 0xbc420c81d901ce 0xcbc15a807705de 0x109401587cf0226 0x4a202fc09f0fae) (w 0x1d9416d805f099e 0x106c20c81d901ce 0xd5c03b82ef05e2 0x44c212836d056a)) (q (w 0xbc04f87d7065e 0x322202fc02b0f9e 0xb6c197838701fe 0x17c1f680e70eca) (w 0x1f5c01581130802 0x322207fc425013e 0x1f643828b5d0716 0x1f2c265888d0262))))) (q (q (q (q (w 0xfb4073876501fe 0x10941b6840100be 0x27c3eb832f0226 0x21c092405f8e46) (w 0x1aea07fca990092 0x1ea43ec8483042e 0x4d407380ff0d66 0x10943e887c10eca)) (q (w 0x26c3e2802b0226 0x1074208805f0e46 0x26e22887c7021a 0x121c3ec868d1905) (w 0xcbc1c88c890136 0x3fc1f6409b83ea 0x4bc1fd876501ce 0x27c089874708da))) (q (q (w 0x3fe25f805f0056 0x107407f809b0f7d 0x131419783911912 0x1c8c212836d0996) (w 0x39c1fd83ec8137 0xc441ab876508d2 0x26c38283a70262 0xdb425f84cb0e46)) (q (w 0x27c1978113084a 0x2c6454c409b80be 0x1f32094c91f01ff 0x89c4f78517029a) (w 0x18cc50b82530ce2 0x2c6454c8b5d0fb2 0xcbc3e081290eca 0x1f1c1ee841100be)))) (q (q (q (w 0x10543a38acf08ba 0x1f2c2678113099a 0xac3e7802f0136 0x109404f87d70c26) (w 0x4a615c80f68137 0x1efa04dc09b0e45 0x2efc111824b04ea 0x3fc5ae87d9142e)) (q (w 0x1b8c2c885c503aa 0x1f1c3a38881159e 0x1f042088449089a 0xbc309842506da) (w 0x17c3e2809b0faa 0x27c3eb802b0f9e 0x223c33340ff899e 0x92c18687be826b))) (q (q (w 0xcac5df82230b8a 0xd6c09a87d9142e 0x133c07f8c8910fe 0xcbc089842506da) (w 0x17c04d87d5005e 0x27c3eb802b0f9e 0x2efc0cc822881ff 0x199c3ec8a17158e)) (q (w 0x2ae4234810d077a 0x3fc1d28b310622 0xcbc212836d0fa2 0x17c04d87d5005e) (w 0x27c3eb802b0f9e 0xc442bc846881ff 0x26c07f84cd074a 0x17e04f832f00be))))))))) (q (q (q (q (q (q (q (q (w 0x1d9439180bf1201 0xd743b2825d0256 0x11443e58c8916fe 0x44c212836d08b2) (w 0x1f2406c87c7065e 0x26e3df802f00be 0x1e845118a9b1915 0x1f1412e876501ba)) (q (w 0x112464483871796 0x1f1c1978425099e 0xbc02f87c901b2 0xac3e7809f0fae) (w 0x49c39140ff8f7e 0x132c5bf841d0eca 0x26c07f87cb08de 0x44c212836d0f7e))) (q (q (w 0x17c3e480d9065e 0xf7204dc09f005e 0x75c60240ff8892 0x1c144e885690b8a) (w 0x66c3ea832b159e 0x116422480ff0e8e 0x24240cc8c510f96 0x26c3ec8633142e)) (q (w 0x17c3e480d90f8e 0x184c017802b0f9e 0x1f443e0809f0fae 0x4d2015c42506da) (w 0xd52017c35b06ae 0xb7c1f6405f89be 0x1f5204dc475090e 0xbcc07c409f924e)))) (q (q (q (w 0x1b3c1f885f307a6 0x3fe1fc83bd0056 0x3fc1808547013d 0x25b204fc7cf00de) (w 0xa3427584ef0b7a 0x30541a4842507a6 0x1d1c09784c9098e 0x188406183bd0162)) (q (w 0x29c43e687c107f6 0x1ba207fc7d70db6 0x44e56b85730b3a 0x13143e387fb0f95) (w 0x1b6c191831d0532 0x1f2a093c28d0fae 0x1f1c14e87fb06fe 0x4d614687d70db6))) (q (q (w 0x25dc35282491859 0x1e842e3836d026a 0x1ae447a86cb031e 0x13ac146801b024e) (w 0x165c2ca832b12ba 0x1f443e085bb012e 0x18e42f486750e26 0x1f5c36d82530ce6)) (q (w 0x2fa204bc4e710fa 0x1f541b687a10a8e 0xbec167855c826b 0x1d1c38288c50742) (w 0x131426484370262 0x1b6c3918401026a 0x4d63ea887d0fae 0x1e8461981f10f7d))))) (q (q (q (q (w 0xa4c09a87cb11a6 0x94c33a858d12ee 0x1f54273887d0fae 0x1c8a09ac28d012e) (w 0x19d43fd87cb01fe 0x94c33986390bd2 0x3fe43e87d70db6 0x1f1a0a6c5470f41)) (q (w 0x139c14680ff026a 0x13bc0cb811281ff 0x1f443e080ff09d6 0x18e42f486750e26) (w 0x25c43e82530ce6 0x1f2c22b8a4481ff 0x15841908327098a 0x49c3e388ed09d6))) (q (q (w 0x25c3ea80ff0306 0x17a431887d7110a 0x25e43e82530ce6 0x108c3b281030e8d) (w 0x132c23a8487086e 0x283c5ca40ff8992 0x227425587648207 0x297c19e41138262)) (q (w 0x307c08141278d26 0x147c31e86850b46 0x3fa081c6db01fa 0x1c141e0863f0226) (w 0xdb401583a1100a 0x1bc1808b410f96 0x3f428f8401100e 0xb343d080b10f8e)))) (q (q (q (w 0x295408187d90db6 0x224464440b18e46 0x15c42f082330056 0x147c34986b5024e) (w 0x1b6c07e80b10aee 0x12c464440b18f7e 0x3ac3e140fd8956 0x40e34986b481ff)) (q (w 0xac53b41138f7e 0x15c42f082331912 0x44c3df8693024e 0x44e30f85770a82) (w 0x1c8c07380fd1481 0x10dc265812f0eca 0x82c34a87cb0756 0x199432e8a5f04d2))) (q (q (w 0x1b6c188830b0c7e 0x49e015836d0f7e 0x28e409ac32b0fb1 0x10dc3a38b03031f) (w 0x22742658433084e 0xe1c36f87050f96 0xd0c1ac835b0716 0x2c43e08c8900ee)) (q (w 0xdb408987d509ce 0x1b6c01587970f8e 0x318c105419b8c92 0x18143e587050cca) (w 0x66c3d88393072e 0x1efc089861f024e 0xac3cb87c706da 0x32e40c741278db6)))))) (q (q (q (q (q (w 0x10cc21384370e8e 0x1c143e5889d0996 0xd6c1c583870dbe 0x322403b834306b2) (w 0x187c27380b10f82 0x1f1c1b681130faa 0x192436d802b0f2e 0x163436f832a831f)) (q (w 0x1d942438a510337 0x82c65c89530fb2 0x1efc30f80b10e8e 0x76608987d50db6) (w 0x2aac07387850269 0x4bc3b287230b82 0x1f5405886db0996 0x1f1c08981d9086e))) (q (q (w 0x1efc36d83c10f2e 0xff434a85f4826b 0xcc40c781350f96 0xdb401581270ac2) (w 0x11da093c7bf0db6 0xff434a85f50cd6 0x326c65e41358db6 0x10dc262418f8c5a)) (q (w 0x219c10586070d5e 0x85e55f86630cba 0xc0410b83850031 0x1f2c3ea812705c2) (w 0x1e5c05887c7026a 0x44c0cd861f0f7e 0x63c3ec82490db6 0x28e200cc7bf0db6)))) (q (q (q (w 0x3f444e8a85154a 0x1f041c289510eca 0x66c3ea84e70162 0x85e32486db0226) (w 0x13d407580ed15f9 0x181430383f509e6 0x8a630f86650bfa 0x160c2e188a516e9)) (q (w 0x3f404882290ac2 0x2ac43b240918db6 0x85c382819b0122 0xd0c00c86890fb2) (w 0x1f2c05881130faa 0x1e5c3e387bf026a 0x322403b81270db6 0x1b422f40198db6))) (q (q (w 0x163c283808102b2 0x51c3ec823f045e 0x9c33287cf034a 0x137427184f70d12) (w 0xa8c33583410c0a 0x44c3ea85810f62 0x1d92013c61f0162 0x1f640d5808d1836)) (q (w 0x297c0f1823f0d12 0x78c04681aa8103 0x1f6454e8a888123 0x4bc4cf8475090e) (w 0x10dc04080910eca 0x44c11f8a5f0416 0x1efc36d87970f8e 0x41425b40818c3e))))) (q (q (q (q (w 0x3f44a98923003a 0x170c0ea8ab10eca 0x1f642b085830336 0x1f5404088ab0cca) (w 0x187c3df80b10226 0x18fc36d83c10622 0xe1463181d8803b 0x9c00c801d0e0a)) (q (w 0x1e5c3e381350f96 0x1efc08987d50db6 0x39c07c4019824e 0x1d94200806b003b) (w 0x4bc3918705004f 0x1b6c21284cb0266 0x20600c84530e8e 0x1b6c09780270e45))) (q (q (w 0x9e00c84530e8e 0x18bc16684e30245 0x125c0cd80370f9e 0x1b6c1ea811f1556) (w 0xc4408980b105c2 0x1f4420886bb0d9a 0x18b465940918f82 0x2444cf41058d12)) (q (w 0x1c144cc80270bde 0x1d941bd838506e6 0x4143ec8c1b0102 0x113c20b87470f8e) (w 0x1efc36d863f08a6 0x44c3ea8019084a 0x138c17387ce804f 0xf1423587b109ba)))) (q (q (q (w 0xb841ea87d10f82 0x66c25f861f0162 0x1f541b9837b0db6 0x1dc17c40818226) (w 0x2461fc8bb5054e 0x1c8c38284011411 0x20415184cb0266 0x12fc212810d08d6)) (q (w 0x20636d80910f8e 0x85c38288610e45 0x119c64480770686 0x2443e380810e8e) (w 0x30643a340818db6 0x1d9423a8a0f08ce 0x1f6431e8aab020a 0x9c04887c70102))) (q (q (w 0x6409387bf0db6 0x1f2c01087228033 0x1efc36d8019004f 0x642a287a08033) (w 0x206344818e8033 0x138c29b81cb0a31 0x16d42dc862f059a 0xfe45da81148123)) (q (w 0x173a082c6db077a 0x1942e941138942 0xacc14b865880cb 0x646448077017e) (w 0x19420083bd0782 0xbea08ac6db0786 0xcdc19880bf16a6 0x8fc08a84670cca))))))) (q (q (q (q (q (q (w 0x10042fc86070f7e 0x45636d83c300ca 0x4543a383b11331 0x1c8c36d83bd0f8e) (w 0x9e3df86db004e 0x39c07e836114a5 0x25c4b587650e0a 0x6453887cd0162)) (q (w 0x322455a87d90136 0x8743e58077004e 0x3f41f641158db6 0x454391412381ce) (w 0x1b841b383ea822b 0x30c2a582b30c5e 0xe2c43081cd05f6 0x4bc38288c50e8e))) (q (q (w 0x1c8c09187650262 0x1b6c6448077022a 0x1efc2dd801905c2 0x30e10e87cb004e) (w 0x198414b85f3083d 0x1d1c1058453017e 0xc4410e87cb025e 0x1d9436d8b5d0c7e)) (q (w 0x2fc2f98110822b 0x1d1c10584530cc2 0x2c4a088c63f0db6 0x49e31f87c711da) (w 0x4d65ae809b0fb1 0x1a940c7ca890fb1 0x1b6c23a8135059a 0x1f2c2dd80190f9a)))) (q (q (q (w 0x1f6209ac311043a 0x1b6c55581230d4a 0x48e3df80190f9a 0x1f643168a0f168d) (w 0x6962dd82cd0d4a 0x6940888115133d 0x1f3436d81350246 0x49c31f8311004e)) (q (w 0x1f2c00c85bb0186 0x131a061c723043a 0x198c21284670d62 0x220c23a823d0b0a) (w 0x2aac4d28a890eca 0x229c3ec858d0c5a 0xad416687cf0d4a 0x16ec00c87cd0162))) (q (q (w 0x1f2c36d83070f7e 0x121c0c74111843a 0x152a08ac6db08ea 0xcc417c82fb093a) (w 0x82c23388e30cc6 0x16ec08a8c190e8e 0x1f1c00c8111060e 0x1f2c36d80c3176a)) (q (w 0x82c3314115843a 0x13142b08425086e 0xb9c1b98483068a 0x2aac3ec892d0656) (w 0x1f3c26f81150eca 0xb841ea87d10f82 0x2c418d87bf0b76 0x2ed43e380190f9a))))) (q (q (q (q (w 0x8743e586db0186 0x48e0738722822b 0x1b6c01381151182 0x163418685c2824f) (w 0x15842c28883049e 0x20c3a384670cc6 0x49c3b284bb1832 0x45431783eb08ea)) (q (w 0xc1c01387bf0162 0x1b6c5da87c70616 0x30c088821d0f96 0x1f340588096804f) (w 0x121c041c01914e2 0x1efc01386890fb2 0x1f0a013c21d0f96 0x31243d040c38172))) (q (q (w 0x9c3b286db01ce 0x2b545c540278e46 0x1b6c12480268223 0x4563c587be804f) (w 0x1342093c62d15b5 0x234c1ce83fd15ca 0x9c3ea86db0f96 0x1dc1338922826b)) (q (w 0x23b41de8bb507a6 0x63e36d82cf0f8e 0x1f543df869314c1 0xfe40c741a5804e) (w 0x267c26387c7084a 0x6940418764831f 0x4543a341ab88ea 0x1f2c3e38131133e)))) (q (q (q (w 0x1f642508a0f020a 0x1b6c23a83e50356 0x1d9438280270faa 0x121c04b4105834a) (w 0x17cc2bf8aa70fb2 0x18fc22986610cc6 0x434105878b00ee 0x643e68a710162)) (q (w 0x41409a81a50eca 0x1efc34986db0592 0x63a04bc0270faa 0x163409387d9090e) (w 0x643e680b1114e 0x1f3c15a80270faa 0x41409a8131059a 0x6943b286db0592))) (q (q (w 0x25e04b87470e0a 0x4163d085471765 0x1a4c0fa814d0bbd 0x1f542c680970742) (w 0x643e688a7004e 0xb343e780b1056a 0x1f2a04bc7bf0db6 0x151c01140b1843a)) (q (w 0xcd409ac2f9022b 0x1b6c04b8b5d1912 0x92401580270faa 0x92425c418f8db6) (w 0x73c04b818f1586 0x18f436d812715ba 0x1f6401387d50d0a 0x9c08287d4831f)))))) (q (q (q (q (q (w 0x283c1ca857d0f7e 0x1f5436d87d9031e 0x100404d4105804e 0xfb446a80fe8137) (w 0x20c08240ff8956 0x228c2be80fc8107 0x9c3ea86db07da 0x48c36d418f812e)) (q (w 0x1c12091c0830eca 0x1d1c030899f0266 0x48c1f6832901fa 0x1efc34980970db6) (w 0x1d9405880270faa 0xef408840618106 0x1b6c03087c711da 0xbec18c818e80c3))) (q (q (w 0x4cc39188c501ce 0x1e2c3e38747133e 0x3fc6448395176a 0x1b6c041876500c2) (w 0x1efc349809705c2 0x6405880270faa 0x1c8a030c6db0492 0x2c408280610136)) (q (w 0x2d0a030c6db012e 0x10041f68297029a 0x1841c480970e46 0x20e36d80270faa) (w 0x1e842a3809f1689 0x1f541c48307012e 0x10041298475004e 0x12bc3ec80190e46)))) (q (q (q (w 0x18404184b10eca 0x13c449d40838db6 0x1c8c041862f0a76 0xe2417086db07aa) (w 0x20e01387d500c2 0x64200814d1689 0x1f541c48307012e 0x20c1de8061004e)) (q (w 0x49a00cc7230db6 0x265a013c5a9095e 0x14d42104061851e 0x25e60387be8107) (w 0x131421284370e8e 0x1f0456b848306de 0x192400c87c50b76 0x10cc1e6409b8ac2))) (q (q (w 0x26c427581970136 0x643e285311542 0x19bc1a682e48137 0x272204fc48306de) (w 0x1f344bb809b0bde 0x26e00c87c514e2 0xb941768033058d 0x120c1b784c48163)) (q (w 0x192c2ab88c281ff 0x18cc43d8a17042a 0x5b426b883c820b 0x11c0b187cb17e2) (w 0x92c51287d48223 0x9cc3ec81f10eca 0x27841168b0703f6 0x2a41b680048247))))) (q (q (q (q (w 0x1f5c59e870503de 0x22a43e486db09ae 0x3541e283fb080e 0x10c003800d021a) (w 0x16408881630f9e 0x27dc3b2412782da 0x1a3465287d9029b 0x147c52a898303e2)) (q (w 0x10043eb87c91162 0xed4094418f8032 0xf241e68509076e 0x28e2094c6170bca) (w 0x31fc19584830f36 0x32843ea87d906fe 0x10cc21387d70d26 0x1f1426b8129086a))) (q (q (w 0x27840b688d7031e 0xc43e887c10e8e 0x1f3c0af815900b2 0x4a6093811102c6) (w 0x4a409381230e8d 0x57c0b187cf0222 0x1d9457f87d68223 0x9dc4b489390496)) (q (w 0x8b409187d903ba 0x2241dd89b48247 0x132c21a890a824f 0x96c09387050262) (w 0xdfc25f86490d32 0x2aba093c7d50f8a 0x1f6412581298656 0x1f5c105868904de)))) (q (q (q (w 0x2c12093c747024e 0x240412c8093022e 0x55c2a281270eca 0x7741a3845f0882) (w 0x164003817f030a 0x1d1c3e781230222 0x16042338aee8127 0x22c425980fd0d32)) (q (w 0x79c0f88c9d0aaa 0x1d1c4f0826f11b2 0x1f6434487d681fb 0x95c2658487086a) (w 0x1d9409888d706fe 0x7bc3ea870501fa 0x48c25f826f03e2 0x1d1c04989e10f9e))) (q (q (w 0x1d92049c4d70f8a 0x220c45287d90252 0x5e40b88543028e 0x164049824b04d6) (w 0x1d1c3e781230222 0x5e415e81768127 0x4fc4d888d681fb 0x3f42a481f102e2)) (q (w 0x24c3e68a7109be 0x16400387c509ae 0x3122049c7cf0222 0x235c06c87c901d2) (w 0x16404989371306 0xe1462840938222 0x10d438287d90f92 0x138c08e87d5187a)))))))) (q (q (q (q (q (q (w 0x24dc29b87d703de 0x44400c8929033a 0x30f208bc09300b2 0xa02091c4e30a72) (w 0x1f6400ac015013e 0x17ac2f78ca11362 0x272454183270fae 0x1f44355824716de)) (q (w 0x1f343e285330c2e 0x1f24091812792ee 0x1f14018853301b2 0x4dc3ea81170253) (w 0x235c02c81110126 0x3e414b88b08127 0x24040a64117907a 0x1f2436d8bf10fae))) (q (q (w 0x203429981230f8a 0x1f6408881370faa 0x24c3e581170476 0x53600380590e8e) (w 0x5e40a681f11305 0x24c3e581170a3e 0x24e0888059000e 0x14cc3e2815d01a9)) (q (w 0x3f40f887d51306 0x1c006851f02f2 0x24c086811100b2 0x1f1c0ae87c4822f) (w 0x1b6c06c87d7167a 0x7bc09187050f92 0x164003817901fa 0x1f5a07ec0930222)))) (q (q (q (w 0x3420a6c6db167a 0x1c00683fb077a 0x7bc6228a8081a3 0x1f5c3828563087a) (w 0x1f1c06886db029a 0x14fc3e687c50252 0x4dc3ea80fd0a72 0x24c086811100b2)) (q (w 0x175405540d1822e 0x55c11181a704f2 0x1f5c3e485490002 0x12000c2e10db6) (w 0x42a187d506fe 0x1c140f7817902e2 0x44402c8007029a 0x3443e781170126))) (q (q (w 0x2d7c3b240018f92 0x22a407c89010ca6 0x3643eb843d0002 0x16400387c90db6) (w 0x352000c1170126 0x3407480f907f6 0xac26a4005800e 0x1af43e6400d89b2)) (q (w 0xf642f583b10ffa 0x1ffc25286dd0faa 0x88c00684750936 0x27dc3ec868f1916) (w 0x3e406b89010eca 0x1f5c3e587c7107a 0x1f2436d800101b2 0x1640038117000a))))) (q (q (q (q (w 0x2a9a000c093021a 0x2be447a40058c5a 0x137c26d815b0dda 0xb645cd402b8b1e) (w 0x30e06380c28127 0x32068c0590045 0x23d206ac4a10d1e 0x6540a040fd88f6)) (q (w 0x31c00087c28223 0x45e05c87a10f7e 0x1c8a094c9850e09 0x1a5c36e414d822e) (w 0xf4c133842282af 0x221c0158a3882bb 0x1f54195837f177e 0x2a3c3e787d10f82))) (q (q (w 0x6163098bb08057 0x25120c7c643168d 0x18f433e8ac3039e 0x6761b78b5a832f) (w 0x4060fd81010d31 0x69627185390f69 0xa60148339055d 0xa4c2b186a91391)) (q (w 0x8640cf8ab2834f 0x6ae1e180ee833f 0x3920e6c4e30a99 0x189c3d240e589fe) (w 0x13e44d4828483b3 0x3d607a87888417 0x82e313820b02a2 0x3d210bc3c112bd)))) (q (q (q (w 0x13ea10ec0bb0196 0x2439742298052 0x53c39c422f8e5a 0x10b453a42338c4e) (w 0x2f4401423b876a 0x3d429d82fe847b 0x140a11fc287050a 0xcf453f4249842a)) (q (w 0x93e348835f0472 0x99e11c8695197d 0x138c313814b0059 0x18945c442758a7a) (w 0x13242148c008533 0x1f0a14ecc15098e 0x32411e42af8786 0xace11a8600847b))) (q (q (w 0xab215cc69706bd 0xff41a842ad8782 0xbe257802e857b 0x215a163c6930679) (w 0x12d41b442db8c3a 0xb9e2a8857485bf 0x6b2176c62f0609 0x1544124419f833e)) (q (w 0x9262a9859e835b 0xf1a177c6970b49 0x5fc2d342f18526 0x5d6349817485e7) (w 0x23fa182c481185d 0x14b40e2430b80ce 0x2ce059823e838b 0x148c3b9411d823a)))))) (q (q (q (w 0x2c045a6430d8eea 0x14c438d872b0886 0x1ccc627869703e2 0x2439e80d9122a) (w 0x1a5c518872a8627 0x72c39a827f0a56 0x236411a898b12f6 0xf461441cb8f3e)) (q (w 0x23640b9817b0396 0xc4c3cf86270296 0x8c06c851f0e4a 0x1c94642873e8397) (w 0x72e39180230396 0x14cc3f382750fd9 0x2ca13ac7dd0a56 0x238435640b38d02))) (q (q (w 0x5dc0e080b302d2 0x9d4037840902f6 0x147c05b86270296 0x30442587488167) (w 0x16ec2988317051a 0x1efc05986b70fca 0x2406c83c50fde 0x72c01183b30c2e)) (w 0xa1c062880c8167 0x1c8462387bd129e 0x147c15c806f0812 0x2758046))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,869293695471657095),(1,314468809833471633322033012780),(2,9408924967162288283820),(4,16979255381),(5,119860593524869),(6,1153045214564909236),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(10,11602029736068157787280700902224247733958324854790),(12,16980189364),(14,972895727683575944),(16,1139534415212847257),(17,168),(19,1148557009375387855),(20,116561655931021),(21,4868347811700820000754521655025726),(22,73753035317191154599526564),(23,9445881502405955821775),(26,16980287575),(27,807170154911494033511581073480),(40,3910970979345934680080),(47,563012082741321796),(48,4280081520999218651209),(50,950370032562618505),(57,454914145604223049),(58,4612140924325849178129),(59,981902929958609095),(64,9408979014206107541697),(65,1085494519158989007),(71,62568921720526025079791752),(72,76775645059170552631640265),(73,8523368657784918950023),(74,8191286701271551254663),(75,9335137998564366909597),(77,76473450448188502914637909),(79,38387896246746154290192452),(80,8744279165676485886020),(88,807168341448901064183173947460),(89,123707943739477),(97,117110069207174),(104,10268778631),(105,116558702772359),(106,9408852906269715472564),(108,6980034645),(112,7969898768932892041369),(114,20937612818534210775861838628795260994),(120,508963938873499696),(122,131951194325124),(123,262470492295739760873408970758),(126,17614238573113873849913672600012554271),(127,572010485164662857),(128,623994323614019179415038320785),(129,1139543212245393585),(130,38388006981258740885061660),(136,19275956131821324398311097261646716932),(137,77078356133924276428005582),(138,16175145161),(139,14295662745),(140,810734254858223748),(141,995409876590117000),(142,5172618633494262888099325437689992),(145,1040457422433755271),(147,4624884623985607394212792003895302),(148,6641476438214268493856),(154,8892303535410215698628),(155,8892371081156141301896),(156,9445818456959310438553),(157,138546250604636),(158,1153045214430691535),(160,3910970977696532963332),(166,1745076),(169,9408852905719624179910),(170,9371657643955940237345),(171,8892344072205713907905),(173,508963939410526255),(174,41543324325933788479261859339273035910),(179,105014636109975),(182,118758464233607),(186,76473561187221734990266525),(190,1769972931565568044),(193,3837377684775725842509),(194,69827377856572),(195,572025878461669447),(196,572025877991931983),(197,12483674284),(199,633902378211994207992644591822),(200,4169450606598088532013),(202,4280113054993776877613),(203,77380661434359821083853020),(205,72543998754047942340894831),(206,436892599463444511),(207,9445818460806795747517),(208,118757524684935),(210,1139537714687090857),(211,37783212016546201601744969),(213,7933050298088102748294),(214,490926998093676572),(218,508963937866604583),(219,69825296998447),(220,9408979022453853921468),(221,572025879736918108),(222,1148557006153785503),(226,38388006967747942472499229),(229,123705259384917),(230,8855486621102590460072),(232,131957436235919),(236,8892375604550803300525),(245,106115355779217),(246,572010485164728352),(252,572024230469156911),(253,1153027620096778399),(256,9408965510005369061569),(261,594281345004146896828609216646),(263,3800452665382795730983),(267,76473634987712128990503090),(270,131953543323782),(276,604186074244249553108496318605),(278,1153061705292783773),(279,139102583947416),(281,9335083949869669720237),(285,563001636575420442),(286,14295670918),(287,69823435981488475943780484),(289,563013732343971899),(290,140750441848991),(291,4612194980717128228937),(292,33854018585804027250196524),(295,76473450434689253334491289),(299,508960090515644448),(303,140200551743647),(305,131948576833616),(307,1139534413736353951),(314,68917073707740667130880105),(317,74357239914028594649227399),(318,1745088),(319,131956831617129),(320,32039670540121858879045636),(321,4686035998007800537161),(322,108311694327940),(323,109411205955716),(324,116008275722372),(325,124804368744580),(328,508962288800735305),(330,141303419248764),(331,968372886200049796),(332,75566940564456010818404530),(334,20771337609746077662833545067477958688),(335,14315123807345938309124),(338,8523395679932774531204),(341,1031444175731146949),(342,9076811514592278274183),(343,968389930442080388),(344,1139543211977121945),(345,9002880402216092803241),(347,423386199030833174),(348,8892344063958034227353),(350,8892371098751414640836),(351,436899746758778897),(352,468430992672546863),(353,2150158273188931589491075288940550),(354,12027736546106405347334),(355,9335137994714801250492),(357,9408884439714182586569),(363,609136323133350497794323972231),(365,3984965150914137202761),(366,1035941177416278150),(367,9408807865323961442454),(369,1153060605781155999),(371,37480722248663321169739820),(372,149741855825782718108923087000120150310956),(374,8523395679932774604932),(375,1085491218207907999),(376,3837377681477190885412),(377,596757225156450586630701834409),(382,1080922741421121609),(386,5756068751473229094943),(388,963869836328353878),(389,5111761501465225089229586915729541),(390,1035953269224841246),(391,113809252466820),(399,468425493705203782),(402,9076811516241478590662),(405,1080990366486749295),(419,6494042136800291659911),(423,572019280922140745),(425,9445818439365111021737),(426,563012082607079492),(434,1135011022026825820),(440,9408979020803177095327),(442,436900846203306001),(444,9371972920119111884869),(448,1080973868241920017),(461,77380587593328783966003380),(463,8302034753246343667857),(465,9076843046387410083975),(470,1080987069898621072),(471,1071984270166769830),(485,9335137974922853712048),(486,6174711876),(491,572019281995980887),(493,481942341511979081),(496,4686036006804833181781),(497,563005484463366173),(502,999917878962077846),(505,1013428127551529110),(521,563013732344258651),(541,508960090515677213),(543,4612208498112274735177),(546,7895895594564756512854),(547,126459139588201),(562,106113073660028),(569,1139543212379906212),(580,572007736318550042),(587,2555846082063747991168796903096350),(604,1103503968993730758),(619,126457260441705),(621,572019281996062765),(624,1139536613296570549),(626,15436906723),(628,37783433390986434754347077),(632,574474001627545014367587459225),(635,1062977070777794724),(638,572024230469492798),(640,4095650118955552137298),(646,1076488417469587590),(647,77380144848956314797605031),(648,5071206587893929989214439466221718),(651,563007134804648013),(653,563007134804353069),(660,4169428079254102941764),(679,179776997064803),(684,72844274669414608440197254),(685,9335115478367811158180),(687,633897237842002364171157373028),(707,1080994217999302828),(708,1135039063399170220),(709,1135037413527748780),(712,279808000370424893023302664236),(713,309519165997544756919495245870),(720,126457260212329),(726,140750441799847),(729,1026906483994468380),(731,1080995317645164718),(732,1144046262788145326),(735,58337607344201802940522545),(741,99516003958812),(742,77380144848956864553672879),(747,108312969576589),(748,436891499951816733),(750,77380144848943670346776751),(754,6644531285),(755,117111344504966),(758,69825297104947),(762,9445872500154771898583),(763,7121231435306550722696),(769,7895967656007152246870),(774,124807187701924),(781,563000536661114948),(797,932341889620869256),(803,8080529691580627828895),(806,1139534413736353968),(808,68726725247036),(831,1153061708313116862),(849,9408965501208202059935),(851,1153027620096827559),(854,131956831944809),(860,14352044320389790793794),(861,14499618272979467206722),(863,1819512527466643500),(864,1842030525603495980),(865,9445872508950931841197),(867,37783101295547713162223652),(868,633894821650777292974023311559),(872,508960090515800143),(873,14228553845),(874,14942340130748496445506),(875,5172623584951930333818784113606856),(876,1153060604975915181),(877,16980295860),(878,9445818456959042101453),(879,1071983720276877513),(881,563012082002665501),(882,1026900988382969956),(883,900800198816596040),(885,2271899778577775274351287710793789),(887,77077913394052657503928489),(888,954843394345042004),(889,68726725288021),(890,105562915258500),(891,1134987379439861884),(892,1143994578694602878),(894,711654512695975969),(895,77077544414117043620905126),(897,9076770979996407218326),(900,657604719426961424),(905,8523595835),(911,563003285573984285),(912,131956832239721),(915,67),(916,83572682702980),(929,5192923331761572848961157552677052),(930,138549002444924),(933,1148557008569901237),(940,59847953106111429574983815),(944,140203907358901),(945,810734802869133406),(948,76473450376144107915870313),(955,9408965512751395758175),(956,69825297096763),(960,56631627399206),(961,1040449724912705683),(963,15638241481),(965,1139543210634780829),(966,9445881518899099844731),(967,1013428127148531847),(968,139650795937950),(969,70126147101307335890870441),(970,99516071067732),(971,1031445275377049801),(972,8892371098750474723463),(973,60480052568102),(974,131954818580585),(975,1031430430090764457),(977,1040455223679312073),(979,963850593599782998),(980,1148538315932745878),(985,9445818460256972906672),(988,86871619854359),(990,69823878770936527629656199),(993,98965845491844),(1001,74357830281905344559308966),(1005,1035908187637710950),(1013,9076811514592278274198),(1017,1008886589873487968),(1018,9445872513900143747292),(1019,8449622216635707965641),(1024,9076811512392852299977),(1026,1085487370991116421),(1027,8892344063958369771673),(1028,15302557813),(1029,633902378470275642222282490014),(1030,131956697628777),(1037,9445872508951536099516),(1046,9445818456959444656281),(1071,76472860093842898354847876),(1073,131956831232073),(1074,557138912068617926376648736870),(1076,76473561133178539126186157),(1078,9335034403677772824780),(1079,1085493418036633764),(1084,71939609662750368669941926),(1085,69827377741886),(1086,69827377741855),(1089,140200686117036),(1090,69825297276990),(1091,572019281593229374),(1092,1130522268155822230),(1093,463922444504735766),(1094,69827377766431),(1095,1153061708313116883),(1097,63777849139285),(1099,9408812373322977501337),(1100,572025879938170940),(1101,7822108621017824526366),(1103,1067452076055724132),(1104,8744711522236567945300),(1106,106115691282591),(1107,495453140528439366),(1110,4169450606599229481008),(1111,9408884439714182652111),(1112,963869286572294172),(1113,1148557007965921461),(1114,9408852909568586088641),(1115,977365238222061640),(1116,508967237945262128),(1117,977365238222078024),(1118,8892375584755768672420),(1119,74357498236005668642955430),(1121,69827377872990),(1122,810732054760718352),(1123,968384434159108228),(1125,972870438513459335),(1126,10201579644),(1127,69827377872958),(1128,77380661434362020106969276),(1130,8191327264457543114887),(1131,10268344348),(1132,106115355779241),(1133,7822288786995836600404),(1134,1153054008711545001),(1135,1013430876867518665),(1138,972864940955279495),(1139,1139516821416157343),(1140,109961431121992),(1141,9445872508951536042172),(1144,131951663906900),(1145,137997232881726),(1146,262470492037476332793191841836),(1147,77077913330979720920457388),(1148,130300517253180),(1149,9445872513898734166197),(1152,810735354369990788),(1153,9408852893621573304462),(1154,572025879535558743),(1155,1153060607526084765),(1156,69827377856604),(1158,8560262140434176327816),(1159,117660629925973),(1160,9445872508950931939516),(1161,8560320698774204096645),(1162,131956697399401),(1163,1134990675491397717),(1164,8892375584755768656008),(1165,6087948019062444695620),(1166,8449622213886123122823),(1167,1013428126947205273),(1168,314470926228558835352844386362),(1170,77380587521269540660576461),(1171,572019281996005438),(1172,1040442026653720711),(1173,72846562326919316090921136),(1175,8560158544446727987336),(1176,1153054008711561385),(1177,4685981958111478079561),(1178,689133764974657566),(1179,8892235973167320187016),(1182,64685205987628932890542096),(1183,508960090515800137),(1184,74357940935341591244529842),(1185,2271904730338006202848682145497134),(1187,9334935305787561263204),(1189,633895426261216008084578017449),(1190,139100905971886),(1193,1139531116677685405),(1194,37783470270965980770877486),(1197,135802303979684),(1198,279807395833728110513388732462),(1200,1026930679088848965),(1201,508960090381426720),(1202,9445818464106941382829),(1203,140204578291884),(1204,1153027619291390109),(1207,114905475416096),(1208,1067421839351775324),(1209,633901471333153050184327233708),(1210,58337681351856129391362140),(1211,1026930678283542597),(1212,32040260876468462655946756),(1213,1040433780048076967),(1214,7121289985947379646574),(1215,1026930671908069381),(1216,869299194304995473),(1217,131956831846505),(1219,9445746396066469306581),(1220,309520072839564499570345607236),(1221,106115557138606),(1222,68725651431484),(1223,563000536661000252),(1224,4169419070955336572998),(1225,900799097895395409),(1226,9297920205609078169724),(1228,53332018872349),(1229,76168082578382767365202002),(1230,106115624206397),(1231,436900846605959197),(1232,572010484829167686),(1233,7121298999746523095205),(1235,7822131125819473125460),(1236,8560320698775009263749),(1237,4949482416688578056022604863799428),(1238,563017031214735452),(1239,9371846778646742966353),(1241,8117540287063797563573),(1242,4868332964281059952613237246247048),(1243,869299194305134737),(1244,8892267485169498333326),(1245,20771540473460729793991271328740917277),(1246,436900847075713053),(1247,8855504620655411175605),(1248,9445818464106941358256),(1251,1153027620231094417),(1252,55531042127945),(1253,1153061705292939409),(1254,1144039663100477545),(1255,636364051456599911014633447560),(1256,572024230469492830),(1257,68725181661213),(1258,4665518777507808689520197888180360),(1259,959376132305633412),(1260,109413420802182),(1261,9076811514592278274246),(1262,468429892288585764),(1263,139103254085719),(1264,106115557081245),(1265,1013429776953188485),(1266,4564077015905960893318921152675972),(1268,9408852905719489896601),(1269,572025877857533981),(1270,9003038032051945513128),(1271,314470321470415540720478142508),(1272,3837386689776091471910),(1273,1035941177416278183),(1274,1031427681311695017),(1275,69827377684511),(1276,68726255427661),(1277,9445746394417000456393),(1278,569512871483514114816647397512),(1279,1153054008711544991),(1280,9445818456959444779215),(1281,9445746394417134698655),(1282,9445818456959042117839),(1283,1026930676807311390),(1285,7969804174097384538246),(1286,118757524684933),(1288,1153027619626934417),(1289,132504104681649),(1290,463926292795432998),(1291,69827377725500),(1292,76473561164703736450613405),(1293,75564874335441879278280861),(1294,77077913376038260135559344),(1295,9445872513900143747260),(1296,8855473099851636269140),(1297,463918595878494230),(1299,572025879736934494),(1300,68916926151806324791885960),(1301,70125113998060368868745369),(1302,77380661420846272550281435),(1303,1148557008704381135),(1305,1067447680156934276),(1306,8302021240249378193558),(1307,9408852906269715513494),(1308,20605326119329653072614739004164243522),(1309,508966136420106257),(1310,1148541615004549300),(1311,4058752127208035786790),(1313,7674750854955969683591),(1314,76473782561672966145056988),(1315,70126220906302428157116551),(1316,9408852906269715611798),(1318,1144040764491153513),(1319,2576128492272046993798201285656620),(1323,131956697792617),(1324,126459139260521),(1325,1148557009375502524),(1326,1080973871933423697),(1327,139101174472878),(1329,126459139653737),(1330,1153054008711487661),(1331,9261364533069014925476),(1332,77380661375799826956148886),(1333,508967237945434150),(1334,131956832010345),(1335,77380144799411771899838671),(1337,125357748813929),(1338,4612109407376003186714),(1340,131400163344446),(1341,860283745827127432),(1342,2150170653798176453410861072367660),(1344,4612172464368527310884),(1345,4169432588350818648072),(1347,6087948019062310453316),(1349,1080989269927731296),(1350,106114683756605),(1351,69825498669118),(1352,123314603042287727034376258),(1353,508967238280806473),(1354,77380587633869974691815598),(1355,436900845800628241),(1359,9372085527155850346583),(1360,522470889196527684),(1361,572010485097168925),(1362,572010485097603104),(1363,9408947495606255362220),(1364,1080994217999442092),(1365,1148557007630377119),(1366,9445872510600199282876),(1368,69826371133471),(1370,9408812373322977894601),(1371,77380144817418472820965545),(1374,7674750854955835465861),(1378,68725651447868),(1379,4685981960860727042128),(1381,609139345669368582630597296297),(1382,68725987008597),(1383,563013731270221853),(1384,9408965508355497582782),(1385,69827176046639),(1388,8523395679932775022793),(1391,1076480171736342663),(1392,436899746759172127),(1393,1004420927289540638),(1395,77380661380308928101482672),(1396,4280131071041889673284),(1397,1013429776953188487),(1398,141295700902000),(1400,134702322122836),(1401,4169459613798484222000),(1402,9408924972110828986569),(1403,72846340826363998915141768),(1404,8523726907),(1410,869298093988085919),(1411,1153027619291512989),(1412,981902380337037398),(1415,68725181480989),(1416,1040453574143418569),(1418,70126220906306276918108296),(1421,314474553190467105579088912466),(1423,122604070346783),(1424,9076798001593164415123),(1425,609133602681357536391301628050),(1426,572010485164277791),(1427,436899746758762513),(1428,122408425186410819356295234),(1430,4612194982366664065072),(1431,77078097766906256881344662),(1434,5172633493308612027649046307135638),(1435,508960090515283985),(1436,1139543209829441713),(1438,563003284634443793),(1439,70125667467949770584162437),(1440,574473094970082794893887996036),(1441,8560262142083443769477),(1444,65289669010057028514799751),(1450,3800466176181677580310),(1451,468430992672694351),(1452,896324634722041929),(1454,1148538315999994054),(1456,126455716831366),(1459,1144031963700273247),(1460,495453140528439343),(1462,8892235973167320187033),(1463,55531511914569),(1466,106115624304689),(1467,126457260343401),(1469,4685981954811332124701),(1472,103912372674652),(1475,9445818456959444771017),(1477,9003002018649834406021),(1479,1153027620096802975),(1480,702645114417979425),(1481,436899747228540957),(1482,9445881521099398504670),(1483,9408884439712303276198),(1487,9445881514501254660255),(1488,8892393620597372223599),(1489,8523538463),(1490,9076798002144061571207),(1491,1080994217999245484),(1492,8302007728900203028615),(1493,8191327264457945768071),(1494,74357129229057803179778183),(1495,9335137996365948010660),(1497,76473450484245892672528553),(1498,1139528917520589001),(1501,572019281996005407),(1502,9003051565391419875492),(1503,572025879736934462),(1504,572025879736934431),(1506,9408852905719624155286),(1507,77380144857966262831538351),(1511,8781695141207319584934),(1514,21104030009139818081447655068085469228),(1515,999917878961823879),(1517,67405584369311056089612424),(1519,797199263834374224),(1520,9076798003793396162710),(1522,972888030699503751),(1530,999917878961578119),(1531,1144046262788145329),(1534,123708548259990),(1540,119860593524888),(1541,1135026966690889852),(1542,1013420427345838225),(1548,436900846605951005),(1549,572010485164269597),(1550,572010484694507549),(1553,1139534413736353961),(1554,1139532215585317016),(1556,73751411787505797157691526),(1564,4686022496006420889679),(1565,74357498236005668642668679),(1566,8560329705974398263431),(1567,1157565304919687264),(1569,116561924391109),(1571,118757524660360),(1572,968384432145899670),(1573,572025878663061566),(1575,8892344059559182409885),(1576,572010485164728400),(1577,1148550409084190889),(1579,77380661164107554523840542),(1580,74357461301979076927676551),(1583,972861642219069575),(1584,1035941177416278159),(1586,76774168810667520975085650),(1587,13221199957),(1588,563005485268770889),(1589,572024229798355023),(1590,702645113142878293),(1591,2150158270771006118243477641109550),(1592,4612194981816908292169),(1593,508967238012370989),(1594,37783433390990833404936269),(1595,468426593351049284),(1596,1148524020670898357),(1597,1153061705292882089),(1598,554003234286264358),(1599,4685981958661636603942),(1600,1153061705292939436),(1602,1148541612991094953),(1604,119860593524916),(1605,1153061705292939433),(1607,9003096601389706879145),(1608,1085493417432424617),(1609,77379812776016898638127273),(1610,4706043976286440924873786215661721),(1613,1148557008569901247),(1616,140204712665257),(1620,633902378470167539337812926622),(1621,5608458778882962325536),(1623,1040457421158785193),(1624,1148540514217754783),(1627,8449514115399096279176),(1629,999903581552427155)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe34179898b14e5 0x7c413b8279033e 0x9d45318a570d2e 0x324213ac0230a3e) (w 0x135a189c147192a 0xe64189818b05e6 0x9e40cf8219071a 0x147c34b81f104ee)) (q (w 0x67e3ce82750046 0x1a5c0b9816114d9 0x1e4c4a588d91316 0x147c0cf814b0f3e) (w 0x3d20cfc2750046 0xc2c65b8c470002 0x67c15c806f0812 0x8c0e580b304ea))) (q (q (w 0x147c00483c507aa 0x7e435f40b381b2 0x25ec45e419f8daa 0x138c0ec814b0f3e) (w 0x86634b882c8397 0x9d634586431459 0xae610c84170271 0x1452185c5011185)) (q (w 0x18ac30289670382 0xc5600580f48383 0x189c657814b1355 0xa8c432431789c6) (w 0x13fc15e80830f46 0x2cc3f042bd8b76 0xd2412443198fbe 0x13144f781bf0b7a)))) (q (q (q (w 0x1c2a0dfc87b1186 0x220c1a942498266 0x14dc45f431b8d1a 0x287a18ec62f09c6) (w 0x187c349857714ce 0x18b42508ba48647 0x3e401f89e4864f 0x39c48f83ff141a)) (q (w 0x2401a88288653 0xd2c0c343319072 0x1eec01a87aa830f 0xcf601784d88673) (w 0xd0626a832f09b1 0xd161df84490fed 0x52c3cf88d902e5 0x1d144cc875c8693))) (q (q (w 0x1cf4059884f0766 0xd36060899a8697 0x2a425683331815 0x23e04780a30256) (w 0x1bda1a8c68d15cd 0x31241a9c0e901c6 0x324418834b1082 0x258c439435d818a)) (q (w 0x974047435f903e 0x1c5c3be81ef010e 0x1d841af8133025e 0x1d7421b86f70fde) (w 0x3e41ff884f0182 0x2dc4ca80c506a6 0x324418834b1082 0xedc07b408f86ba))))) (q (q (q (q (w 0xf3407f80f7876a 0x185c0478877069a 0x3e41ff884f086e 0xd4c4ca86f70062) (w 0x30406280b70eba 0x2104435835d103e 0x23e06488310696 0x3de1e680f70791)) (q (w 0xd36074840117c9 0x2922047c08f0f75 0xd4e1ff80e30786 0xd7630a852315d1) (w 0xd7e30b844301ed 0x9cc36c81c303ed 0x93c11c86950c9a 0x16f4325424f9846))) (q (q (w 0x94c4218633119e 0x150451443619086 0xd8441f86970272 0xc0412788410886) (w 0x22ec07c89350092 0x1d443f0836d106a 0x32441186170182 0x3143d3881100b6)) (q (w 0xcfc2c54049816e 0x6540c24139835e 0x43c08241958ade 0x10a424484c7142e) (w 0x1214368424f88fe 0xcfe327865112aa 0x171215fc385057d 0x282a1b0c4c50eee)))) (q (q (q (w 0x1d1c4628401069a 0xd9e3e2812f0e46 0x321b4c43d11ad 0xdee34586dd147a) (w 0x1dc3e18395167d 0x2f841e18065059e 0x1322032c3ef07da 0x259c341438986de)) (q (w 0x6b432743918b6e 0x6b631986131212 0xf343e6828d1921 0x151c032439596de) (w 0xe9e2fd866480cb 0x10e426283210c95 0x7d41d08a428643 0x17c458d854e8753))) (q (q (w 0x21ec06f820d058a 0x268418583d90312 0xb8406c83b308fe 0x1f1c21a86330c26) (w 0x643eb87cb029a 0x43e087823a81bf 0x131c098c13106cd 0x100400e8765090e)) (q (w 0xb843d0872300de 0x1f2c0a687c7086a 0x37c3e480190fae 0x6ec0cd87cc81bf) (w 0x62600c87d70b76 0x138c2898b5909e5 0x66e2c6832b0c5e 0x28e433885eb00c1)))))) (q (q (q (q (q (w 0x1f04273861f0336 0x2a3c0a686d30f8e 0x1863ea837f0fae 0x1b14541809d03b5) (w 0x2574173817d051e 0x19b45798a930326 0xdfc26584c508f2 0x22643eb409d81fe)) (q (w 0x24c413786930446 0x1b4c06f879d03e2 0x1efc12587a1029a 0x9bc349836482fb) (w 0x6ee3d081f11262 0x131448484790b25 0x6ec3ea837f013a 0x934128817d01fe))) (q (q (w 0x1f2c3e087d10496 0x5343e380df0f8a 0x88c0fd409d8f7e 0x19a43248a170d32) (w 0x22944d1851482fb 0x6942c68655177a 0x28e403082e30c3e 0x138c29c817d0fae)) (q (w 0xa4c4bb802b0c5e 0x1d941e6828d051e 0x1f541bf84c5090e 0x2a3c3e387a10f82) (w 0x1f140a680ff013a 0x2763e587bf01be 0x139c52f81cf0abd 0x1f5c349809b04f2)))) (q (q (q (w 0x1efc0f885bb0f96 0xe54452417d8f42 0x6ec0be888d0eca 0x1f143e587a1013a) (w 0x1efc0a687c701be 0x6c41348ab6813b 0x32441898029065a 0xa60f8857b028e)) (q (w 0xa4452888d0ec9 0x25d43d080df0f96 0x1c8c0a686d30c66 0x1e843df81f10a3e) (w 0x37c04e8a730f3a 0x251c1968bb28053 0xa43eb889f0ed2 0x1e7429985310a56))) (q (q (w 0x1e843df809d0a3e 0xa60a680df0f8a 0x138c0d28a191595 0x135c44f861f0c5e) (w 0x1e74299853114e6 0x2763eb87c50a3e 0x10dc3a380970fad 0xa421287c7086a)) (q (w 0x26a04bc14d0f96 0x25c21a87d70aee 0x5343e580290f8e 0x1e8409387ca812f) (w 0x264454180330f7e 0x274019c7cd12ee 0x1f1c21a84370e8e 0x5343d08029084a))))) (q (q (q (q (w 0x1f2c04b87d506fe 0xb9a04dc0df0f8a 0x2be454982510326 0xae195802b1172) (w 0x26c27385390f9e 0x10dc3a3809d0866 0xa421287c7086a 0x1f541bf814d0f42)) (q (w 0x37c3e287cb012e 0xdfc27f802a8137 0x64c579402b8faa 0xdfc2b082e70336) (w 0x1f5c30f84e70faa 0x3222093c251049a 0x66c289858105a6 0x254c0938a930b1a))) (q (q (w 0x1f541bf82530eca 0x138c31787d70c3e 0x49e273802b0f9e 0xa3410b89d91779) (w 0xad416982e51912 0x28e42c0858d0a26 0x138c093888700c2 0xac3e7862f0246)) (q (w 0x10cc3e084e70c3e 0x1d1c04e87d7084e 0x10943e38435086e 0xdfc0a687a10052) (w 0x1f143e580970faa 0xdfc019809b01be 0x1d1c04e80970faa 0xa42128435086e)))) (q (q (q (w 0x1f2c3d0814d0f8e 0x612014c0df0f8a 0xc842c980030322 0x93c1268251069e) (w 0x1f543ce837f10f6 0x11fc3e287c10fa2 0x27c2015c6330c26 0x10f44584033841e)) (q (w 0x1b6c3eb872318a2 0xdbc3e580290f92 0xc8448280331286 0x1f4443d824f04a2) (w 0x184c23f87c50f82 0x1f5c01585bb0c66 0x37c01487c90db6 0x10a44b840338f96))) (q (q (w 0x24142c689430bb6 0x16ec319861304a2 0xdb41bb836f10f6 0x7c423f87c10fa2) (w 0x14ac28f87bf0056 0xa43e486db0fae 0xcc3d087c50f96 0x312c3eb406181be)) (q (w 0x1f2c01487c90db6 0x2c1417989e0812f 0x250c3a3834303e2 0xc844828429087a) (w 0x94c128876518a2 0x138c6478061012e 0x29cc26b852b0c4a 0xac2dd80330a3e))))))) (q (q (q (q (q (q (w 0x18cc14187c70f7e 0x1b6c23f87d70c26 0x37c3e280290f92 0x1e843e587c10fa2) (w 0xdcc23e84c48053 0xce21a83688057 0x1c8a030c68d0459 0x1b6c3eb87cb0066)) (q (w 0x224c3e3403387aa 0x1b6c3eb86130186 0x1efc000803307aa 0x1f0a019c7a10e46) (w 0x1f2a04bc9011976 0x26e01987c90262 0x1d9444b83b10791 0xa43ec84c70136))) (q (q (w 0x10d420082e10da6 0x1f1c3e580190fae 0x6601987c9022e 0x4bc3ea80610e8d) (w 0x10d426284c706fe 0x1f643d08ca10fae 0x643e287c70052 0x2763df81170f96)) (q (w 0x314c21a893f0fa9 0x1d94555825d0fae 0x1e843e587bf013a 0x45c3e380290fb2) (w 0x643e280330f92 0x2fc14b40198e46 0x1e8401987c91892 0x258c3e2409d8e46)))) (q (q (q (w 0x32843eb8435013a 0x1e843e580610faa 0x45c3e380290fb2 0xd8c644409d8e46) (w 0x1f243168be107da 0x11d401487d90066 0xabc1fa40c38032 0x1f6431683630116)) (q (w 0xa5c00c84750052 0x37e39180330f92 0x2763a3809d0f7d 0x1ea2091c1af1465) (w 0x30c644840118c2 0xcc3e480290fb2 0x143df40c38e46 0x48c37780c300fe))) (q (q (w 0x11d401487d901be 0x1f2404e810d0032 0x7cc05589b90066 0x9439187a100d2) (w 0x7cc39180690156 0x100403240c38f42 0xcc3e4862d0f42 0x6423a80290fb2)) (q (w 0x30c09440658e46 0x45c3e3809d086e 0x1943e287230f96 0x1f1c04e843712de) (w 0x1963e58723022e 0xa5c03181450ab1 0x7c4002817f00ca 0x1f643d087bf0002))))) (q (q (q (q (w 0x11d401987c90052 0x1f0a032c7230032 0x7bc62380ab004a 0x1f1438288c50802) (w 0x1f2c1b6837f070a 0x1c8c00080330f92 0x12e408e40258f42 0x1bc20082cd0f06)) (q (w 0x1e843ce8983101a 0xcc3e480290fb2 0x30e391801908ea 0x1f5426580250f7d) (w 0x1f2c04e843700ca 0x9639181170f8e 0x100404d801d0ec9 0x1f243d082e100de))) (q (q (w 0x19601287230066 0x26e073825d05bd 0x7bc31d80790231 0xafc09787050e8e) (w 0xa43ec809b0eca 0x6401287d50982 0x401987c90f96 0x1e63d087230f7e)) (q (w 0x6cc12d899d067d 0x1d1c0f789b50132 0x1d9415f812f0e0a 0x643ea84c10f82) (w 0x19408b86d30f96 0x1efc65087d70002 0xa43ec8723004a 0x1c1203cc0790f42)))) (q (q (q (w 0x1d1c11181330202 0x97404b80bf158a 0x45c3e3847500f2 0x400c87cb0982) (w 0x943df8ca10fae 0x1e8401487d90e46 0x1f0c15a8b2080f3 0x13c03182eb052e)) (q (w 0x1f143df800100f2 0x18b43d080c300ca 0x1c8c23a80290fb2 0x9426180330f92) (w 0x315a00cc7cb0032 0x1843468747025e 0xa43ec87a10f96 0x1efc00c85bb004a))) (q (q (w 0x64202837a8033 0x12841ff800c804b 0x943e380b30f92 0xe6a012c0190d16) (w 0x6436d869107fe 0x1f1c05987c88053 0xce00c840507fe 0x1d8a030c03d02d1)) (q (w 0x1f1c05987c90946 0xcc0068475029a 0x1f6401487d70d2e 0x1c8c00c87bf004a) (w 0x2cc0a687c6801b 0xa600c80258f92 0x61c47a800303f1 0x274c21f82eb076a)))))) (q (q (q (q (q (w 0x2b141c18225044e 0x1a43a387050886 0x2d43e2879d009e 0xa5c3e18bfd01f2) (w 0x401987c10fa2 0x1f1c00687d50046 0x1f5c319814d0da6 0x1efc00c87230042)) (q (w 0x10fc0cf40018052 0x8941138495091a 0x1f443e28a1710f6 0x18cc00687d50f82) (w 0x19c2027c2530886 0x13c00687d50312 0x1d1c22186330da6 0x1f5c0a687c7017e))) (q (q (w 0x743b282530042 0x64011800100c6 0x1efc01487230066 0x1f6406a80248003) (w 0x1c8c01987bf0002 0xc440c740018032 0x17140c98050801b 0xd8c63040198b82)) (q (w 0x1dbc5b38c18803b 0xa605b87a6804b 0x2a4055808700f6 0xce508826b114a) (w 0x21c05481ef0f59 0xdb405b80c50f4e 0x273c4c5404f80d6 0x13e027876e80a3)))) (q (q (q (w 0x1dbc06288e50051 0xa4027840a8053 0x4cc097872f0e1e 0xf1426384c50fc2) (w 0x13e41a8751086e 0x1964db81fd0c8d 0x23405180c50109 0x28444c5823504da)) (q (w 0x229449787ac80f3 0x196035807900ca 0x47c60680c51269 0xcc028826e80f3) (w 0x1ac50881f50742 0x4ac23a804e80a3 0xbdc032886c80f7 0x1a64051807f0716))) (q (q (w 0x97413588a50066 0x2dc3d3808700f6 0x14406289350182 0x32441180790052) (w 0xa6508811f00d6 0xccc1d283590129 0x21c02980a90146 0x2a419980848067)) (q (w 0x1460bf81e314f6 0x14dc02d8aeb0601 0x204445d841105a2 0x163c1af85931072) (w 0x1fe441d85950b2e 0x16e25f80311046 0x12638783830091 0x3e41cf80410235))))) (q (q (q (q (w 0xd7c22288111176 0x11d4078836d0092 0x20dc02d866f0b8a 0xc43fc883b038a) (w 0x19a405b80c50f4e 0x24240ea84bf0c66 0x1d4406488230886 0x86440840498182)) (q (w 0x21f424a847506be 0x1d4441d82ef0ede 0xc406488230182 0x19605b80c50f4e) (w 0x1945678049107d 0x32441184430c2e 0x25f2024c0c10ea2 0x2424327805b0446))) (q (q (w 0x1fe441d81c5106e 0x18cc41184430c2e 0x3143d38049159e 0x208c2218617016e) (w 0x12606087510192 0x20e441b81630691 0x147c293852d0f5a 0x2dc06287a70092)) (q (w 0x22c22280a48093 0x2c2404281f7071e 0x1b6422d844b0386 0x19345568c2304e6) (w 0x23c31182390d2a 0x1e9c06085bb0092 0x284a024c0b7018a 0x308c02dc10313da)))) (q (q (q (w 0x1ae31182390c9a 0x20fc0358065011d 0x188c02d40498092 0x1a4c13c81f10472) (w 0x324c4b9405b8472 0x208a032c23503e2 0x150c41b83e30192 0x73c5b6881100ca)) (q (w 0x262c3a882770b5a 0x16c04788dd046e 0x94082406583e2 0x24bc5c08b0516ce) (w 0x31a4408806f0a8e 0x1a3442181f11076 0x32441184350c26 0x1a5c41a805b011e))) (q (q (w 0x180c0bd402580ca 0x20dc05b814b0a86 0x2012c1f1004a 0x262c00040658ec2) (w 0x1e63cf800080d7 0x2c2203dc2390001 0x2c2203fc49b094a 0x135426c8449071a)) (q (w 0x23c39e40858dba 0x3a04bc035010f 0x76204cc2ad04f6 0x261a04dc4e30a6a) (w 0x10dc418409d87ee 0x29634889248147 0x2d6420834b1061 0x5a205fc4a90019)))))))) (q (q (q (q (q (q (q (w 0x2441740c3838e 0xd3407a40d5806a 0x23c206fc0c5016e 0x406f883f0166) (w 0x2132078c81d0e76 0x35443980f1159a 0x32439d40d5907e 0x35600080d5105e)) (q (w 0x440e80df0e75 0x1bc65b40d581aa 0x210c059883281e3 0x6fc090823a8203) (w 0x21ec3bc84c70642 0x24240cc8633090e 0x2081c4350c2e 0x25c05a4105952a))) (q (q (w 0xc840df40979082 0x89c112824f1212 0x10f43198613142e 0x21ec5468a16816b) (w 0x10d421e874e821b 0x4662a38a2a822f 0x20d208dc01f061d 0x10e45ea411d93be)) (q (w 0x4862558c08823f 0x24a091c0091069 0x2b341a5409381da 0x18644c441278012) (w 0x2b7c18041298ac6 0x2092098c2ff075e 0x31e44e341238246 0xe8c52341459396)))) (q (q (q (w 0x53621a83cc828f 0x4c20b4c9e31685 0xc52098c03b008e 0x1f820bec011001e) (w 0x2a1a0bfc7df0012 0x58c61e817709ba 0x14bc30e81a6830f 0x63e1c087148313)) (q (w 0xa120c8cb5d02f9 0xf4c5c58423015e 0x6661c9817c8327 0x44a0cdc6b9053d) (w 0xfba089c4a1067a 0x32075c3c301d6 0x18840ae400d8c5a 0x20aec63f089e))) (q (q (w 0xaac1e9419f846e 0x53c11a8206834b 0x7f412a8a1a834f 0x40c50b41af846e) (w 0x14ec5e74103886a 0x9dc59c82728377 0x73e3d18168837f 0x6de2cb81b70b89)) (q (w 0x20ecc0d90671 0xe6405240cd819a 0x16ac5e3867a814b 0x78e060800083b7) (w 0x7d618884a90dad 0x17120fbc1ff0001 0x1db20fcc59715a6 0x19a45d18a9f04ce))))) (q (q (q (q (w 0x7fc650883283ff 0x7fe01a83d5023a 0x8363248ca103b1 0x31444d88cb0f29) (w 0x20cc5d18001045e 0x7fc25f840b041a 0x19241ea82e103b2 0x1b0a0ecc0d9006a)) (q (w 0x24a419841ff8d26 0xf54125826b124e 0x260459b870c841b 0x3043a78795041a) (w 0x11fc5d1876d05c6 0xce461182390246 0x1cb41ea86490002 0x14e43c940c18012))) (q (q (w 0x27a4347802e8247 0x50e0a18000805f 0x2103c2070001 0x8d4000420d8456) (w 0x3260648000841f 0x2065c0cb0001 0x2dc00040bb8176 0x2f605e8000816f)) (q (w 0x2062c0c50001 0x188c00040cf819e 0x8ae3148000842f 0x2116c6270001) (w 0x5240004205840a 0x7f60fe80008293 0x2117c2310001 0x53c000414b8296)))) (q (q (q (w 0x5460a88000829f 0x2101c2030001 0x24bc00042318482 0x8de3a58000846b) (w 0x211cca650001 0x2534000423b8db2 0x93e30680008483 0x212acaf10001)) (q (w 0x22cc000425b86e2 0x9ee508800084d3 0x214bc8fb0001 0x27d4000429f8f2a) (w 0xabe2f38000855b 0x215fc9070001 0x256c00042c59852 0xb7e326800085a7))) (q (q (w 0x2171cca90001 0x32dc00042e591ee 0xbce2e5800085cf 0x217bcc850001) (w 0x308c000430198f6 0xc3e62780008617 0x2070c0e10001 0x244c000431389c2)) (q (w 0xace1598000862b 0x2122c2450001 0xbbc000432193fa 0xcae4d9800085df) (w 0x2196c9bf0001 0x72c000426784ce 0x82e10580008397 0x218bc3170001)))))) (q (q (q (q (q (w 0x874000423d847a 0x8ce1198000843b 0x2198c3490001 0x37c000408f811e) (w 0x126024800081bf 0x2027c04f0001 0x16c0004087810e 0xc26184800080b7)) (q (w 0x2012c0250001 0x25c00040298052 0x46608c8000812f 0x2078c0f10001) (w 0x514000409b8136 0x69e0d38000828b 0x20d7c1af0001 0xffc0fa40018246))) (q (q (w 0x1db45d188da8247 0xc2c01141f59046 0x137c2c780368617 0xbdc0248100806f) (w 0x210a17bc0230e5e 0x92c23a807f10f6 0x24c40ab80851082 0x1a5c17b84050562)) (q (w 0x1fe3d6872f107e 0x216228846302f9 0x104c10a8ad318dd 0x233c0c28c390b86) (w 0x18cc3098c751186 0x19140fe861082af 0x6661c38198830b 0x3210ac3fd1629)))) (q (q (q (w 0x13645c381990f46 0x18940d2400d8942 0xaba0d2c3f7077a 0xac617c8303007e) (w 0x14fc43c81670d05 0x181c1f682cb0b5e 0xb3431783eb0c16 0xef41fc8ab482cf)) (q (w 0x21942dd817c85f3 0x26415789da8667 0x1cd219cc3bd07fa 0x64c16783ed01d2) (w 0x126419c85f30bfa 0x64e1de83fd0f46 0xef41fe82a10655 0x237c0c983328673))) (q (q (w 0x2d2438141938672 0xcf606389d68667 0x134a19fc78f0479 0xff423a8343873a) (w 0x1aec36680368693 0x12341ae85510aca 0x17c43b4037892a 0xdc02f877c869f)) (q (w 0x2f0442d4037869e 0x35401b885d0ee6 0x1c8417083d510be 0xc9c393872509fe) (w 0x2f4146834901ea 0xef41fe80cf0656 0xde19f81930f2e 0x3bc3f5807707e1))))) (q (q (q (q (w 0x3a02fc3fd0132 0xb3c1fe83f3146a 0xd0e1fe83428693 0xd3c5138bbb0ef9) (w 0x1dcc43e885a869f 0xb8406a834f10ba 0x86c5d38665051a 0x5f2083c1070302)) (q (w 0xd0c083842311be 0xf4c142834907ce 0x17cc2fe862d1716 0x1e5c1de83fd00be) (w 0xcfc01b83390326 0x3cc4ea4037817a 0x3d41428703100e 0xef41fe8099067a))) (q (q (w 0x31c19c84ff0f2e 0xd2202fc1930172 0x17cc1e9828501d2 0xff406380b900be) (w 0xda02fc339077a 0xfca01bc05f019a 0x11542248011015a 0x2fd408d405f806e)) (q (w 0x127c04cc3d105f6 0xff40be819900ee 0x17c01b84550892 0xff416480988173) (w 0x2e41ce805f006e 0xa1409a4099893e 0x264007800b050e 0x115402f80b9073a)))) (q (q (q (w 0xde1fe80370892 0x208c6508ba31065 0x6f4060883280bf 0x208c417805f0eda) (w 0x304411405f80b6 0x50204cc0df105e 0x2a040948acf0036 0x12a433c40b98ac6)) (q (w 0x310a060c62d0c86 0x23ac1638323066a 0xd2a063c07b0d26 0x24436f40f38012) (w 0x46e1ab8a02820f 0xc1c18884710279 0x27a419788b48253 0x239c4ff41358942))) (q (q (w 0x24f209ec693037e 0x10c265836d070a 0x50c0f3860302e2 0x20fc21b812f0f5a) (w 0x19418480b70ea2 0x208c17b883503c6 0x9743b788830192 0xab459688368283)) (q (w 0x236441a870f070a 0x9bc34781d503de 0x314c41f806b04e6 0x210c65088410282) (w 0x45c56288228327 0x20d4111819f0192 0x77413b826f0d1e 0x50465088410326))))))) (q (q (q (q (q (q (w 0x3c441b41939086 0x64c299852d1022 0x210c0a08c53107e 0x4bc59281418f5a) (w 0x3e420580290ede 0xc243a88053086e 0xbdc41a882303c6 0x24d2014c7e10192)) (q (w 0x208c0278487018a 0x5040f182f7106a 0xa606487e10052 0x18cc48486eb0c9d) (w 0xdf441f805b1082 0x120c23c84cb070a 0x1d4402784370266 0x20d430b87f91076))) (q (q (w 0xbdc41184e703c6 0x504014870f0192 0x943d640298fc2 0x96397883f0fc2) (w 0x11ba09cc1390155 0xe145934193865e 0x6fe0fb8610837b 0x1c94173805d0479)) (q (w 0x13da13bc0230192 0x184c325428591f2 0x195c2e68240855b 0xb2623f80b4858f) (w 0x31f2183c59302ad 0x6d62c781f9036a 0x6ba188c03101ed 0x28433241af8c82)))) (q (q (q (w 0x2442050c6310bd2 0x2417b432388b6 0xf6c42a4335878a 0x3240fa43399032) (w 0xb7c13382730476 0x1ec34a8021066a 0x99e2c6836a83eb 0x1982139c30b0fc1)) (q (w 0x3ca16fc65f1552 0x14c439542838506 0x88c12743358e66 0xa740ce80fc867b) (w 0x67629282da81fb 0xcc214ec96706c1 0x8d429c807912f6 0x28c3ae42db8a72))) (q (q (w 0x6f438640a3822e 0x186c2f582ac8663 0x54e1668152867f 0x210c3f086690281) (w 0xd0e06488228283 0xd0a1a4c1e30ea1 0x13e25f81e3009e 0x10dc4bc829b0799)) (q (w 0x32418488230062 0x120c01488371076 0x13e1a48141009e 0x50402780491069) (w 0x13e0bd80228093 0x1b920a0ca1710a1 0x14c43ed80230396 0x72e07a851f0a56))))) (q (q (q (q (w 0xc3c11189eb0025 0x8c07a869711ba 0x2dc3788021011e 0x2dc03280f48043) (w 0xa6c01086f88537 0x2dc3f94021816e 0x32402480c50042 0x125424688f48043)) (q (w 0x31d40da8225044e 0x185c1c18a171186 0x163c29386330886 0x9a419d81b88537) (w 0x2112134c21700f6 0x14c442380230002 0xf8c42243098a56 0xcee0a58022861f))) (q (q (w 0x73437f4343908a 0x285c4288065172e 0x1ac04787530886 0x1ec0cf820f041a) (w 0xc3c04741cd8446 0x61a187c217045a 0x7f4149820702de 0x8c00088d9108a)) (q (w 0xc2413780d1061e 0x78c3a988130c2e 0x17da0c3c825069a 0x80c0b281cd00b2) (w 0x209416c818700d6 0x2c3c3a94165869a 0x88c03d819f011e 0x15942178590830f)))) (q (q (q (w 0x1d4c5b785c50ace 0x78c42283831476 0x213410980790e22 0x8c0f888d903de) (w 0x14ac0c3826f03aa 0x204c3938165108e 0xb7a0b2c825069a 0x1dc414d808f061e)) (q (w 0x1e410f871110a2 0x7bc64581fb109a 0x9ac0f881e711b2 0x246a0c3c8490e4e) (w 0x7f442282070526 0x4f442641cd80f2 0x1e4443d8c7f011e 0xfd423a867710a2))) (q (q (w 0xc8430781590096 0x62c0a182b305a6 0x61c13c830f039a 0x3a402c81e30ea6) (w 0x92c1a688130c2e 0x2fda09ec02309fe 0x147416b826b1916 0x58c09b824f02e2)) (q (w 0x4dc09f89dc826f 0x8c02c8001108a 0x4f4423862f05b2 0x204c184816501d2) (w 0xd0a09bc825069a 0x8a09ec13f13ba 0x4dc0e1813d068e 0xd34409830902ca)))))) (q (q (q (q (q (w 0x1240648021104a 0x220c2218140826f 0x67c107808f0ea6 0x59409b822300f6) (w 0x840648049104a 0x1a5c0f28278826f 0x4dc1ff81a0827b 0x86024802101d2)) (q (w 0x4de3b6888d1065 0x208438c8b3d0ebd 0x216409789628283 0x63a0b2c7550ee6) (w 0x40c41041879326 0x30743b9418f8ed6 0x1d320d0c85d0eaa 0x1dea0e1c76b1836))) (q (q (w 0x70c1bf875b1836 0x7344d78aec839b 0x9940448050839b 0x1e00380530066) (w 0x20bc3a78b7b0ed9 0x14e02d80de80a3 0x18b40c2851109c9 0x132044c64503fa)) (q (w 0x182c1ef8c3d03a2 0x191431686830112 0x12cc2548108809b 0x5ac0b7804c8113) (w 0x16da026c1fd040e 0x17e41fa82d505b2 0x8840448683009a 0x77403c81fd0c8a)))) (q (q (q (w 0x136316826f11b2 0xfd4116860f034d 0x5c40b1804b0a92 0x19dc1358143046a) (w 0xd1a025c62d1106 0x134035820304da 0x3a402c80f90096 0xc0406280b701ea)) (q (w 0x132a025c1e301be 0x231c5a0404d830e 0x246417381490113 0x2dc200806f0a8e) (w 0x124032804a8213 0x3194419404b8046 0x61650b898d10ba 0x141c567822713dd))) (q (q (w 0x217442983b5051e 0xf241e685e50eaa 0x4320f2c61316de 0x1e6c2b6859b149e) (w 0x20a44848acf044e 0x794419874f104e 0x192408b813b0e4e 0x25fc14041e58c26)) (q (w 0x18cc28b8c6b0062 0x205c37383c9079a 0x7944748821102a 0x56409d8185016e) (w 0x24640b8853d0a86 0x314309864903e2 0x45c02580490212 0x79601080230192))))) (q (q (q (q (w 0x6820e1c1c31041 0x2c140e1813716de 0x52c08b81850446 0x4240f881e50286) (w 0x8c02580490192 0x16cc3a641378042 0x8345828a071836 0x52c53189cd12f6)) (q (w 0x147c11a817b02f2 0x7c40258117026e 0x8c06480490212 0x23a09bc1e30042) (w 0x4de09b817b80b6 0x4c3738b3d0e11 0x32408481e3016e 0x18c02c80490042))) (q (q (w 0x23c011813700d2 0x1a6124874c8027 0x4a084c18f101d 0x78c051401380b6) (w 0x1460288832826f 0x1d5c4e480010ea9 0x121c1298927110a 0x10dc3af875b0e82)) (q (w 0x1d32000c07b00a2 0x4028c80f086e 0x2a0c05080148003 0x5614989dd1392) (w 0x236410388691609 0x1ec10b80790296 0x1d542198014830b 0x10943af874f0eb6)))) (q (q (q (w 0x5c40b18548802b 0x1645828143046a 0x171c1098920831f 0x63c0ea88d915e6) (w 0x20cc417882706fe 0xbf400a84370856 0x40c2880914ae 0x31407a803100a2)) (q (w 0x109439380df03c6 0x4dc05b807b042e 0x1bf402640018192 0x269c0aa401583c6) (w 0x59426584c505e2 0x81c09f81c3039a 0x1c03c81fd14ae 0x540f7826f04f2))) (q (q (w 0x32403d82170c92 0x31407a81e3097e 0x7bc0194007816e 0x93c11481b0802b) (w 0x2c140c781430b06 0x2bca019c07b042e 0x146419882f1442 0xf3407b80ff06f1)) (q (w 0x1141d7806900a2 0x11d404a812b0b72 0x5ac0b784c504c6 0x202452b8207009a) (w 0x23640ee807903fa 0x61c01981d504d6 0x3a400381fb002a 0x3140f180f50062))))))))) (q (q (q (q (q (q (q (q (w 0x85c03d80b700a6 0x1e00084bf0192 0x426581e30df9 0x236410681fb03de) (w 0x61c25f80070d32 0x55407e401583de 0x15ac13d81090efe 0x21d40a086370ad2)) (q (w 0x4ec50b864f0ca2 0x6cc30984bf0d32 0x78c13c822300d6 0x40648727002a) (w 0x1c04784bf0d32 0x8c025801301be 0x81a000c0210092 0x50c18d40078c1e))) (q (q (w 0x31a406a80230027 0x54032882e802b 0x540328858802b 0x4c3d74015811e) (w 0x1db2009c015109a 0x1db200ac8250902 0x12f2010c10113ee 0x27dc41940318252)) (q (w 0xac4dd40338eda 0x8a015c43d0ca2 0xc1a022c20d11b2 0x2efc57c848f04a2) (w 0x20ac39389d107ae 0x149c31980c90166 0x40fa808f0b1e 0x86415c80308093)))) (q (q (q (w 0x124c44588e9116e 0x1a5c177876d01ba 0xf54334804911e2 0x2cc0fa84bf03c6) (w 0x8a018c0c90002 0x404024c68f0602 0x406483d50062 0x5405189bc8063)) (q (w 0x235c412805f0eda 0x3240f1800107aa 0x24641018b050062 0x4640f8806f0a8e) (w 0x12e01182e101aa 0x4c18689f71499 0x12c079800901b2 0x151c48c8203160a))) (q (q (w 0x406a811903e2 0xb8401884ff0192 0x2601180f100de 0x24000852701b1) (w 0x1b8c0ad80b88027 0x23c30c852109be 0x20ac02f88270146 0x2400988d7104a)) (q (w 0x78c1ea802301e2 0x2601880010192 0x20bc0dc8563011d 0x50c276831b0ac2) (w 0xc8409f8203040a 0x2854011815900b2 0x427f84df0c2a 0xa7c00488e90a56))))) (q (q (q (q (w 0x75445640138192 0x326c13885611142 0x23c03d86890372 0x23a42958031104a) (w 0x324413822d0012 0x1db406b8b548097 0x2cf438688e518be 0xa7c46b80130096)) (q (w 0xc441283d50816 0x2447480c90002 0x23c405a817a8027 0x4c419893308fe) (w 0x23a441588d70e4e 0xc406488250012 0x52c48c40138002 0x29b45318b7700b2))) (q (q (w 0x437380d90a3e 0x2427f80b7018a 0x4c06c852b0026 0x58c42940098002) (w 0x7c448c81790296 0x295a009c0590012 0x8c0098a6d062e 0x31417085310396)) (q (w 0x4e28f80b70192 0x78c09389d30ea5 0x405983b301e6 0xa7c07887bc8063) (w 0x8c00480c91052 0x7bc198404b8812 0x78c08b80231252 0x24414829f11ae)))) (q (q (q (w 0x1360648031104a 0x18f413482370e85 0x1ec04c88330d12 0x12c026808f04aa) (w 0x12e2dd80c90062 0x131438688e50029 0x20941bf8b3d0146 0xb6a00ac3d50816)) (q (w 0x714413802300b2 0x23c00a80490202 0x12c474853303b2 0x235c0f183d50e4e) (w 0x2441480011056 0x560648031053e 0x23c417780650041 0x76404783d5002a))) (q (q (w 0x20a447480010026 0x8600480c90062 0x1c3403288e50065 0x842058825167a) (w 0x23a400981d9011e 0x20a400088d707aa 0x23c4064829f0012 0x7b2009c031002a)) (q (w 0x19438688330266 0x28c38f876d0752 0x1e64412805b011e 0x20a400a88f10026) (w 0x401888d7053e 0x600480c903c6 0x8a004c1770045 0x1e0c11f4013926e)))))) (q (q (q (q (q (w 0x181410040158802 0x1cc2010c4af115e 0x57403b40318002 0xce16783bd176a) (w 0x2b1a017c3ff005d 0x1a4419140498ad2 0x13631e88d08097 0x14625484af02f9)) (q (w 0x14e31680e7165d 0x119202cc39d0331 0x12c45d5405f8002 0x1de31680be80d3) (w 0x69a03cc40313f5 0x12bc0b34095845a 0x361fe800c8133 0x3ca05ac3ff0269))) (q (q (w 0x18b409140bf87c2 0x38600080e081bb 0x652078c59b16d1 0x196c16340f78c2a) (w 0x2862f180a081fb 0x8a07fc1e70045 0x50c011410183d2 0x45e0ee80228213)) (q (w 0x8a08cc1ef0045 0x150c011412383e2 0x4ae29c80228253 0x8a09ac53d0045) (w 0x7cc01141378a7e 0x4fe0f080228277 0x8a0a0c1df0045 0x1bc011406d80da)))) (q (q (q (w 0x18e031802280df 0x8a02ac0550045 0x524011405d80ba 0x5260af80228287) (w 0x8a0a5c1610045 0x19c011415582c6 0x5760b9802280cf 0x8a0afc1710045)) (q (w 0x186405c402382f2 0x58600086f48173 0x58e116833b09f1 0x596200806f05fd) (w 0x59e08a806d15ed 0x58a0b5c0c90fbd 0xa1c289416f8252 0x1be414580f50b46))) (q (q (w 0x18ac0b8c0f5026a 0x5860b0872882e7 0x62a0b9c1730df1 0x29a0bbc101027e) (w 0x1cb201cc0ab0072 0x582053c73d006a 0x2d0c0b0417981a2 0x138c048835b028e)) (q (w 0xb3431786df0a6e 0xb440aa83ae8123 0x5ee09d804e828f 0x4ac27181511351) (w 0xec01f870282a3 0x13c5b08008830b 0x406080804e830f 0xab20c7c0010fc5))))) (q (q (q (q (w 0x29f20cac569063e 0x19c445388c30582 0x66631984df13de 0x76a0d0c18f0e61) (w 0x13432e8241065e 0x69e10b863d0afa 0x51a0d8ca5b09c9 0x13a0dcc1150b46)) (q (w 0x52401e818b0212 0xf3c0c2815e8387 0x58433081050292 0x81c067860903fa) (w 0x188403d80bd05a6 0x52c3e941058246 0x440b04185826a 0x112c005c00b001e))) (q (q (w 0x127c537400f88b6 0x72e18587de8023 0x73606280b70de9 0xcec07e881b175d) (w 0x25940e040fd8252 0x1c20e0c5a3143a 0x2d40be4071803e 0xc92017c02f00ee)) (q (w 0x128431683f70d92 0x70e0e1815c816b 0xd444e0838d0015 0x168c13a81350246) (w 0x27436e800a83b3 0x16204ec3f7140a 0x100c26c84d50892 0x129424d800a83b7)))) (q (q (q (w 0x13d203cc07903b6 0x53e30f8583029e 0x68e0d181a9009d 0x1f7a0d4c2fd1031) (w 0xcec2a441db921e 0x1d220eec15f0046 0x78621b81df83c6 0x784265812f03bd)) (q (w 0x77e3ee87ed06fe 0x93c3f28c670465 0x97c118810916de 0x18b431e81e1166a) (w 0x39c3348ae30fba 0x14a0f0c1df0ece 0x4940e8801d111e 0x78c05b81810216))) (q (q (w 0x784350807714d2 0x77c3b38ae301ce 0x29b433487df03b6 0x6c200ec725031e) (w 0xb8c4058611045e 0x69c00584a90782 0x9c10b868504b6 0x76c00e862d0c7a)) (q (w 0x14e3ee87e70a56 0x2c3a085c36f15c1 0x78c3a4802d067a 0x1f94094833b045a) (w 0x1f743ef801d18d2 0x1f8c39280530fde 0xffc3438112803b 0x22c0be4053811e))))))) (q (q (q (q (q (q (w 0xe601c80a900fa 0x14c0f18b0f0e91 0x8b4003407d8e4a 0x5843f283270676) (w 0xffc02980c50312 0x88c3f6872506a6 0x1f7400e831900fa 0xd0400540078fbe)) (q (w 0x1a2c1ff80dd1402 0x65a003c0070942 0x1c18c4053801e 0x3202003c725003a) (w 0x4003401d81fe 0x3fc08b829c80fb 0x17a045c26f03aa 0x37600380a98cd2))) (q (q (w 0x4bc38d83110439 0x42c39d837f0996 0x1cc40d484350c2e 0x88c562410b8e56) (w 0x1c741bf825d0116 0x1cc421a862d0e76 0x1f406e872b0216 0x1c032800714da)) (q (w 0x67c00e827880fb 0xbc39e401d8d1e 0x2f12045c30b0d1e 0xb433c80ef0a1a) (w 0x182430781f701a6 0x12843168207049e 0x220c3c640dd845a 0x3be111820f0c9e)))) (q (q (q (w 0x81c06e86090d45 0x1ccc19d822d01de 0x1cd438d8c710886 0x22c00e86170e76) (w 0x18b4250868f005e 0xbc395800700fa 0xbe03e80070d1e 0x34c061807102bd)) (q (w 0x83c084814504e2 0x48c3478001003a 0x12840178005000e 0x2b42002c00700fa) (w 0x45c57989670b1a 0x7613781d501fe 0x1c017c0010e59 0x3643974005800a))) (q (q (w 0x40028a6d00e3 0x168406c407d800e 0x1403e85bb004a 0x439680070002) (w 0x50c0b04005800e 0x1e07480e3030e 0x44203ec1090201 0x137c1aa801b02b6)) (q (w 0x100400380f88037 0x37c392400780de 0x18dc00d408b8b76 0x1b1c2b189ad0ca2) (w 0x45400387248037 0x1e002808b0fda 0x319c27b408b83b6 0x68c2c440c38ac2))))) (q (q (q (q (w 0x58c27a82a305ea 0x34e116833b0f0e 0x3764c7828d0509 0x1c92071c13f009d) (w 0x86c10340ef83c6 0x10c0bb812d05ca 0x24027804704be 0x1bc0c38cb100fa)) (q (w 0x1d245c987250ece 0xcec116886f01de 0x1fbc22386ad086a 0x140bf87e10fc6) (w 0x10e003808b0a3e 0x10a045c44301b9 0x1e3ef80070632 0x187c03b804d0015))) (q (q (w 0x9ba021c6890102 0x2cc17b404d8232 0x10e03d804280ef 0xa8c4638ab50321) (w 0x58c18a80d30c1e 0x67c12780bb040e 0x206116833b0f0e 0x37608c806d009d)) (q (w 0x28c080cb911955 0x10c04080dd0e62 0xb8406a87870676 0x10e0038001000a) (w 0x1cdc39984350035 0x185c000805f0e6a 0x1417080d50cd2 0x1c0218031000e)))) (q (q (q (w 0x6e003800104fe 0x1400d868f0019 0x40384005800e 0x1c002800104fe) (w 0x140178006800b 0x52002c00700ca 0x4dc03781650552 0x1e18e8155059a)) (q (w 0x2d7404c890d02f9 0xb3409b806f0802 0xf0c0988288801b 0xb340a98a3702d2) (w 0x201200dc3fd0f46 0x1004278801516ba 0x6ec0dc813500de 0x2bd430582cd0b46))) (q (q (w 0x22bc1cc800a802b 0x12845ca86050382 0x1cca021c2750d16 0x1c6395873b048e) (w 0x1a3406080210015 0x4dc00d40218b46 0x1cec299872a8037 0x26619d802c8103)) (q (w 0x28e19d822d0059 0xcfa085c4e30256 0x13d427c8561051a 0x446271833b045a) (w 0x1a140d380c10015 0x138c0514027804e 0x4ac04c40a3826a 0x81a04cc21709c6)))))) (q (q (q (q (q (w 0x4bc24b40c183fa 0x1cc2658c770522 0xdfc5508437098a 0x1f743f289610e92) (w 0x1c9c1ea86690fda 0x26452b86170672 0x1404781e3001a 0x19a44664073831e)) (q (w 0x19c0b9407380e6 0x4ac088408f80ba 0x10d412387e50133 0x1f7400687248223) (w 0x1cc00287ed0222 0x9c043400d8fc6 0x1f92013c62b0b46 0x10d43ee809918d2))) (q (q (w 0x1cc00a872480e7 0x1f8c002800d004e 0x562b186f2801b 0x1f8c00681270fc1) (w 0x1c2013c0a9001b 0x3400080270216 0xcdc0c84071800a 0x13d427c80d30596)) (q (w 0x4dc271833b045a 0x543994073859a 0x354013864900e6 0x34000807105c2) (w 0x27040104027800a 0x48c34685a3026a 0x8401380308043 0x23a010c005001a)))) (q (q (q (w 0x162404a81a303ee 0x8b427a84f9066e 0x9e09b84e30676 0x2a432480150e66) (w 0x19a403882e101aa 0x56002800d0002 0x36454580270215 0x19a400a8835023a)) (q (w 0x194010800d000a 0x28bc029400d801a 0x12843158687042e 0x1540768758802b) (w 0x1fba010c2d902aa 0x56002800d002a 0x1fb2013c10b0009 0x6c3f287dd0312))) (q (q (w 0x1400d8015004e 0x560068319001a 0x5409a80430631 0x1caa00ac00d000a) (w 0x17c39d87330312 0x1dc0ec801b0216 0x3400a80010d1e 0x74a002c0050cd2)) (q (w 0x52c130808d0282 0xbc3ef400d8b62 0x2eb2002c005002b 0xb200dc0f5118e) (w 0x7f44a04027849e 0x1f940008732805f 0x1c9406480048087 0x14401983ea80a7))))) (q (q (q (q (w 0xfe41de862d176a 0x3d402e82fa8067 0x2f40428193118e 0xfe41de80cf0656) (w 0x2a028c17d0542 0x11c1fa4055889e 0x220c1c8407193e6 0x772039c0ff022e)) (q (w 0xfe16e89f3007e 0xfd4038803b03b9 0x18b4039823d007e 0x99a01fc005077a) (w 0x75408c8af3075a 0x11c020803b03ba 0xef431682d507ea 0xfc11e8a6d000a))) (q (q (w 0x1cec39580050e62 0x2d201dc0530002 0x14029803b0d1e 0x190c27281be8077) (w 0x33c0288277118e 0xbe401983eb0456 0x18b401d803707f2 0x72019c005077a)) (q (w 0x1c7412e800d00d6 0x10f408084cb025e 0x17c39d837f0e36 0x2c44000872b0cd2) (w 0x1cc406680050066 0x3600280530002 0xfdc19382af0649 0x30ea00ec3bd0c5a)))) (q (q (q (w 0x7dc0b8803b82aa 0x13e415586430532 0x54419d84e3115e 0x74006851f14ae) (w 0x19a40198b110456 0x3600283bd0c5a 0x14c3468239154d 0x1c6a006c00d0c5a)) (q (w 0x95c097801d819a 0x12cc23a873b0e3a 0x194002800d0192 0x324398403380a6) (w 0xcc00684a1000a 0x1d2409787668067 0x231c0c98332807f 0x2f419580cd047a))) (q (q (w 0xfe40678bb50542 0xef431680c90e56 0x12a400584a1000a 0x36019800d095e) (w 0x92c3368b750b89 0x10630483a68067 0x2a028c12b09e9 0x1a4405285f50022)) (q (w 0x1f8c21a87ee80a7 0x22940ba405f8fbe 0x245c396407183fe 0x1de0e8867e80e7) (w 0x692042c62f18b1 0x1cb2046c499093e 0x56c174408f98da 0x26616681ce812b)))))))) (q (q (q (q (q (q (w 0x2ea2052c2b5123d 0x3fc5c740a987fe 0x115400540b592d2 0x122046c49f011a) (w 0x12623c8b291522 0x1860ae8061009d 0x146271862500a1 0x25a405a811713c1)) (q (w 0x34e3478078816b 0x3b624580fb14e9 0x13c27a80ff0b11 0x3ee18587ec81eb) (w 0x240c253825d00ed 0x2efa03bc0d70f72 0x35e2c78a3f0412 0x582088c38b0015))) (q (q (w 0x2eba033c06700ba 0x289a089c7f50c0a 0x72c41840498092 0x4961398840822f) (w 0x49e347825d173d 0x1f82098c30b0e79 0x1b5209ac7f1001a 0x17645518b290712)) (q (w 0x15623080548283 0x20d20a1c137179d 0x16410a4125824a 0x156a0a5c1370f46) (w 0x4420a9c12b09c6 0xd408b4111872e 0x45e08e81250166 0x2af40b080570071)))) (q (q (q (w 0x20ca01cc11103d6 0x5a41764057800a 0x20d403f87e08223 0x476091892a80ff) (w 0x4dc3d182cd0221 0x29a088c4a307fa 0xf0c40040a781e6 0xff431781070122)) (q (w 0x23624c808c8123 0x41e3ef82830fb9 0x62a092c1330281 0x6140b782ab005e) (w 0x18bc271809b0106 0xe8c0b0402f845a 0x58c19b80f5017a 0x138c095805102a2))) (q (q (w 0x20e19d822d0c5e 0x41204dc0c90e79 0x49400c41058d26 0x6d457c8c730d7e) (w 0xea092c37f0b1e 0xec10541418256 0x218c31784e3017a 0x49439a403b8a3e)) (q (w 0x33438d87370e4e 0xec39d800d0e7e 0x9dc395833b020a 0x93c169823d0282) (w 0x4c4398807b0676 0x1cbc04d80c90e4a 0xee064809b006a 0xcec34881290225))))) (q (q (q (q (w 0xa6014872e8137 0xac204ec6970139 0x1e1c1a2840300b2 0xe8c1624059854e) (w 0xcdc19680f505a6 0x138c095805102c6 0x1c9c164801c80a3 0x8f207ac0010e6e)) (q (w 0x48c030815d0292 0xbe19d802f0252 0x57a089c7270249 0x2fd45eb82d3008a) (w 0xfdc11e808d174a 0x20439a81130e62 0x1cac017873b0106 0xec32483bd04ee))) (q (q (w 0xcec066871b0e6e 0x13c01e823c805f 0xcec094812302ba 0x19241168050808b) (w 0x146022833b0076 0x1cc402c80d70e55 0x14439a827f0592 0xbc39780450e76)) (q (w 0x1cdc39280cd0e36 0xbe393803b0192 0x3b2041c0590e55 0xaa046c3b90862) (w 0x9bc111806b0366 0x464182871d04ba 0x184c393843d0202 0xae38d800d0e5e)))) (q (q (q (w 0xbac00b81950335 0x23429484910bd6 0x1c7452e888b1446 0xaec122814500ee) (w 0x1cc4041868f00b2 0x1cd413f871b0056 0x14439780cd0e76 0x1cfc392800d008a)) (q (w 0x139c01780c90e6e 0x5e393803b078a 0x70a017c68f0289 0x30c484403b827e) (w 0x240b68186808b 0x4a419d800700de 0x18c0c340078802 0x3040c5405182c2))) (q (q (w 0x2411d81490482 0x58202cc0d1009e 0x2dc02c8063818a 0x5c063831280b3) (w 0x11d409640778676 0x2b460d84c70e3a 0x2e440e381c9015e 0xb140cf806b0e36)) (q (w 0x13c0ae805d00ce 0x1cc392812301ba 0x5c1168077000e 0x112003c1290676) (w 0x12fc00b87df00be 0x3440bd8706808b 0x1f743a48051167a 0x28c00081e3016e)))))) (q (q (q (q (w 0x1ae00b81290676 0x574111803d0589 0x1c940918a17009e 0x8b4043806b00e6) (w 0xf600b81290676 0x904117803b00a1 0x2ebc392824f016e 0x1c051803d018e)) (q (w 0x1e094833b002e 0x4d401dc0010e7d 0xf40038028807b 0x1f82003c017000a) (w 0x2efa035c72f0002 0x1f9c0fc8125035a 0x21c02f810b0c66 0x14cc1bf87e9097e))) (q (q (w 0x1de3ee80170fda 0x4ac3a481250fcd 0x14cc03b805903c6 0x8b419d80df0fba) (w 0x43f687e90e4e 0xf425f80010d3e 0x1ac0038017000a 0x1c7405a810080ef)) (q (w 0x21c34c8073111a 0x37400b8005097e 0x20e39d833b0f0e 0x5840c581490011) (w 0x7f40a7831500ce 0x1ec103824f03ee 0xcec11687870106 0x21c61280408107)))) (q (q (q (w 0x874024820700d2 0x1afc2b0871d033e 0x2be4639871b0d82 0x4940da8a931562) (w 0x42c1bf87350b1e 0x20c207872b0102 0x12fc393822d0676 0x1cec39b8005007a)) (q (w 0x1dc392806b000e 0x38c1204007802e 0x2ebc028824f01a2 0xcec05b812908e6) (w 0x5fc19d80448083 0x1fc41ea81db0a3e 0x43ef80f3000a 0x2e440f64045802e))) (q (q (w 0x13c02e82c5033e 0x8b419d812301ba 0x5c39684350e4a 0x1cac06c851f014e) (w 0x1cb4002873f0506 0xa0c3958083002e 0x114396873f0e4a 0x1e0038017000a)) (q (w 0x7e05d801f02c1 0x2ec4a981af0071 0x7c02e802c808b 0x67c091824f009e) (w 0x4a419d8017045a 0x3f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581209),(1,314468809833471633322033012780),(2,2089172),(3,1876065),(4,127554490237064),(5,14631420108),(6,2089175),(7,139103322218702),(8,77380144799410672119767247),(9,1085478024068251784),(10,1736788),(11,1876181),(12,279807698249713506401535770640),(13,4990067040820483941253023037276292),(14,14295433244),(15,132506520658077),(16,1040449722094067847),(17,127555161342088),(18,14362214486),(19,73753035317183457212727460),(20,15369683030),(21,77076142146290174917484641),(23,140202833617041),(24,15033966688),(25,477901679363660632343372759103),(26,16980287575),(27,123709488275657),(28,594277112730611943866042040465),(29,17047232638),(30,17046683734),(31,864778000343506977),(32,139104396026009),(33,1867876),(34,626470203360584578183191568529),(37,1139543211977056444),(38,106115624304785),(39,127555161325704),(40,8560325168285749493894),(41,76473450434700800018809047),(42,139103053717710),(43,14228111444),(44,9445872510601004351641),(45,16980517057),(46,13490004103),(47,1135030265628328029),(48,1044961569199734948),(49,10268852358),(50,17114734785),(51,13490077833),(52,972895730904850567),(53,1753174),(54,13490069641),(55,13490135177),(56,76473561187221734990012573),(57,1135023664531251293),(58,4612140924325849178129),(60,1153061707440627913),(61,16980123837),(62,132506721820808),(63,117655261151318),(66,8523395679382683246727),(67,2064508),(68,4706083593995028985776418560475268),(69,70126146885093315177840669),(70,562999987039100957),(71,954848893111083101),(72,76775645023141756283838665),(73,8523368657784919023751),(74,153825908883399168727401978209427800932396),(75,16913186940),(76,70126220946839223790018693),(77,1139543212245655772),(78,1085491219684565185),(79,38387896246746154290192452),(80,626471412470813048267707555908),(81,1085494519158964424),(82,1013428124329910343),(83,10201563223),(84,1013428127551135879),(88,807168341448901064183173947460),(89,15100207189),(90,140750441668765),(91,1253523),(92,2535581006945708896404681315942429),(93,1286291),(94,1745043),(95,4685981957011966451797),(98,1253509),(100,1745049),(101,1286277),(102,1745053),(103,1745029),(104,10268778631),(105,1148541614333436097),(106,16107044936),(108,6980034645),(110,1044945627421900945),(112,118760745984153),(114,20937612818534210775861838628795260994),(117,9076798002144061153427),(119,1573021),(120,572014334193737775),(122,7859182239955729260631),(123,4686036001857030864941),(125,139104328884336),(126,77380587593330983324745935),(127,12953460909),(128,5756068777313161715804),(129,4686035998007666163743),(130,9335137987019025162404),(131,7822320312739963871319),(132,1417381),(133,127008962674888),(134,7121235915813681872988),(135,37782400260717318534078493),(136,1040455223410761887),(138,16175145161),(139,139102583226464),(140,12953460881),(141,77379554463065167384600735),(142,8892402627797768077505),(143,2576175538225075449395465035399212),(144,8228216244057733849240),(145,16174817457),(146,2576145826153012246262525664444445),(147,1148548761964257439),(148,16175145189),(149,15638257893),(152,123708011380860),(155,15638257865),(156,76171071419347652396064904),(157,16174686353),(158,1085491218207965359),(159,16174686383),(161,1071983719337238694),(163,1071984270166794375),(165,1040455223410761864),(166,68725986992196),(169,1139540463600836772),(170,15503515783),(171,314474553079809162984198832194),(173,508963939410526255),(174,127555161342116),(175,96768164659336),(176,9798992004),(179,1085478024404041873),(181,12886155348),(182,118758464233607),(187,16174760113),(188,84122438541444),(191,139102583947456),(193,3837377684775725842509),(196,563012082606973001),(204,172884213733463819398723349341585698930732),(206,486445391383535689),(207,12953559197),(208,1835104),(213,7933050298088102748294),(214,4686035995257410535452),(215,1139516821147476125),(219,4685981958661032509487),(222,508960090381066257),(226,38388006967747942472499229),(230,12886155398),(236,9445881516150925041857),(241,1286297),(246,572010485164728352),(254,1532083),(259,134153036513444),(267,2072821),(270,16107413638),(277,2007253),(278,2007269),(286,1745030),(288,16980091054),(289,563013732343971899),(299,508960090515644448),(318,1745088),(319,131956831617129),(330,141303419248764),(331,1153060609606779073),(338,8523395679932774531204),(347,423386199030833174),(350,8892371100951109099721),(351,140754468692125),(353,2150158273188931589491075288940550),(354,9002857874870361989254),(356,38388006936217796339056669),(361,16577429668),(375,132506252222623),(377,10201645084),(389,16980385985),(393,139103590490304),(396,123709421158592),(404,8302003220352303620249),(410,125357748584553),(413,1876133),(442,436900846203306001),(485,9335137974922853712048),(486,6174711876),(497,563005484463366173),(502,999917878962077846),(541,508960090515677213),(547,126459139588201),(621,572019281996062765),(628,37783433390986434754347077),(635,1062977070777794724),(638,572024230469492798),(647,77380144848956314797605031),(653,563007134804353069),(707,1080994217999302828),(735,58337607344201802940522545),(747,108312969576589),(750,77380144848943670346776751),(758,69825297104947),(762,9445872500154771898583),(851,1153027620096827559),(861,14499618272979467206722),(881,563012082002665501),(897,9076770979996407218326),(905,8523595835),(915,67),(960,56631627399206),(963,15638241481),(965,1139543210634780829),(973,60480052568102),(985,9445818460256972906672),(988,86871619854359),(1085,69827377741886),(1090,69825297276990),(1091,572019281593229374),(1092,1130522268155822230),(1093,463922444504735766),(1106,106115691282591),(1116,508967237945262128),(1121,69827377872990),(1123,968384434159108228),(1127,69827377872958),(1130,8191327264457543114887),(1145,137997232881726),(1146,262470492037476332793191841836),(1158,8560262140434176327816),(1162,131956697399401),(1166,8449622213886123122823),(1167,1013428126947205273),(1171,572019281996005438),(1193,1139531116677685405),(1200,1026930679088848965),(1231,436900846605959197),(1275,69827377684511),(1276,68726255427661),(1286,118757524684933),(1291,69827377725500),(1299,572025879736934494),(1309,508966136420106257),(1314,76473782561672966145056988),(1324,126459139260521),(1326,1080973871933423697),(1333,508967237945434150),(1334,131956832010345),(1340,131400163344446),(1351,69825498669118),(1355,436900845800628241),(1360,522470889196527684),(1362,572010485097603104),(1368,69826371133471),(1388,8523395679932775022793),(1404,8523726907),(1410,869298093988085919),(1411,1153027619291512989),(1423,122604070346783),(1425,609133602681357536391301628050),(1438,563003284634443793),(1451,468430992672694351),(1472,103912372674652),(1480,702645114417979425),(1488,8892393620597372223599),(1498,1139528917520589001),(1503,572025879736934462),(1517,67405584369311056089612424),(1519,797199263834374224),(1530,999917878961578119),(1540,119860593524888),(1548,436900846605951005),(1549,572010485164269597),(1567,1157565304919687264),(1588,563005485268770889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720568 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x9e00b822d004d 0x3f2016c0170029 0x1a4404d800f071a 0x10600380410e62) (w 0x2dc3c3891d00a1 0x3ec42640498676 0x10604380070082 0x1de19d808b0ea5)) (q (w 0x34400483ff02d9 0x2619d80b700a2 0x1dc00480b30051 0x5dc0fe82070446) (w 0x2dc02880d1009e 0x13fc003822d03c6 0x1a9a004c1290676 0x574030808f1702))) (q (q (w 0x1c9434b8123003e 0x13fc00b80050e7e 0x2439881290676 0x26003802d0082) (w 0x1cec00fc0010fd9 0x682004c0090083 0x5c051404f800e 0x243f38051857a)) (q (w 0x2cc014804f0002 0x1cba03bc02d009e 0x1dc39a80b300a2 0x260278009005a) (w 0x4ac02c8655004d 0x9e116833b02a6 0x582004c0090081 0xc2c3b340518196)))) (q (q (q (w 0x3a403140598efa 0x17a428282b507da 0x163c493867108ea 0x142c052805880c7) (w 0x163c031820904a6 0xffc0138a6d0fce 0x16ec39280b70626 0x13c043830b0012)) (q (w 0xaa4075801a804f 0x13dc25185ff0c16 0x94c2b0871d09ea 0x1c9c11688cf02ae) (w 0x13c1fe80090b76 0xcec2dd827f0e6e 0x1cd42c780270f0e 0x6e004804f0092))) (q (q (w 0x1d9c48f811b0651 0x2dc3f3806304a6 0x19a400083ff0d36 0x16ec5368649009e) (w 0x297401940498012 0x16ec0cf8033809a 0x88c019404d8496 0x92c026808f142e)) (q (w 0x163c4618725177e 0x5c53680490e6a 0x6c00480270b76 0x6c048810a8037) (w 0x19a400485bb002e 0x2cc0164009809e 0x26004804f0052 0x6e00280b310a1))))) (q (q (q (q (w 0x5c00480050079 0x1c00b80570036 0x40c04340078012 0x5e13e87de8013) (w 0x33c1fc88d502c1 0x6c03481208037 0xfe45da80bd047a 0x2dc0628088804f)) (q (w 0x1c200811500de 0xb624183748053 0x231a019c0e1007d 0x39c1f680b7018a) (w 0x267c23a84870ece 0x1d243f184010066 0xcc4b083cc8067 0x1f8c3a484370e4a))) (q (q (w 0x1f8400b80ef000e 0xf608a873a8067 0x161a01fc19f1609 0x1ec14b86650d26) (w 0x2f6c02a4049800e 0xb4c084804907a2 0x8ac38183ed1112 0x1ec05e88c700ce)) (q (w 0x4240af404d819e 0x23cc024404f81fe 0x438e8487084a 0x13402384c7009e) (w 0xfe45da806702c2 0x121c05e822b019e 0x1c6c38e812f04a6 0xa5a023c001019a)))) (q (q (q (w 0x19cc60d8631084a 0x1cac12b873b0d26 0x121c129812f008e 0x4066871b0e3a) (w 0x6340db88f4808f 0xdfc21d8887151e 0x9bc39d824b114a 0x2a5c37d811900b6)) (q (w 0x439b87270e26 0x48c1e5404980f6 0x424452404d80f6 0x18e082804d00ab) (w 0x49423a80850e69 0xcd4395873b0092 0x8f4023802700c6 0xef439b8727010e))) (q (q (w 0x1c00080cd0e36 0x289c01e890c804f 0x11d425587350016 0x231c00d809300d2) (w 0xef405e823d00ce 0x66200dc3f9019e 0x43439a856d08f2 0x8f408c80210c96)) (q (w 0x2cf411382250df6 0x6c19a872b142e 0x18cc21e8c1b0e3a 0x1854066871b004e) (w 0x1c9c39680430e6e 0x18200dc0070002 0x8612c88a50212 0xcc018801b0065)))))) (q (q (q (q (q (w 0x163c0a187348037 0x163400080130e76 0x16641618780804f 0x1cd40aa82f2807b) (w 0x56410880db007a 0x22142f48183004e 0x2ac454786730bda 0x121c39b80430e4e)) (q (w 0x1c00082e104a6 0x1ecc15f8c08804f 0x296409186930f16 0x2ec0338027122a) (w 0x2400380010e36 0x262438c190e4e 0x19cc1e684250141 0xa4c043821700f6))) (q (q (w 0x2419a872b0206 0x1c9c000848704a6 0xfa004c0070086 0x1a64091811500fa) (w 0x9e05d80b500ce 0xf65528479021d 0xc1b68ba1119d 0x1bec5c8802d0996)) (q (w 0x66439a82cd02ce 0x48c08a8561007a 0x53439d864b051a 0x714113822513f2) (w 0x10c3938617142e 0x438d86330e6e 0x5540094003800e 0x13a41e6401380ba)))) (q (q (q (w 0x1c30b80430c66 0x21c03980270006 0xe1e280010cd2 0x7540ac804f007d) (w 0x163c1c285c50f36 0x19c01c873b0df6 0x2ec4a981af00b6 0x9e00380430002)) (q (w 0x48c02681150041 0x2545ab80188043 0x56c26d81bd15f2 0x10dc010873b0b1e) (w 0x1cd426f80270e36 0x2438e87370086 0x6600382e10002 0x229408482c500f9))) (q (q (w 0x85c000804d0026 0x8a010c13700f6 0x51c0aa858d17be 0x1bec1c2821d026e) (w 0x1cec05d804500ce 0x9ba013c0010042 0x40408c80dd00aa 0x1cec013871b086e)) (q (w 0x1c7400c81370042 0x6603d80010012 0x6448a802114b1 0x6c004871d0006) (w 0xe00380330002 0x6742c785bf1171 0x1cec366837f0162 0x1c6c04f80710d76))))) (q (q (q (q (w 0x109421b84330142 0x85c03d8aa1079a 0x1cac1498c69010e 0x2438e8003066a) (w 0x185c00080430e6e 0x1c39380330036 0x2605d80508007 0x1ac01980030061)) (q (w 0x6600387e48007 0xd400183d502fd 0x6b200dc003010e 0x3c412680f7023e) (w 0x111c43d82c91186 0x1c9c001847f0fd2 0x6c00384df09fe 0x4e428740218032))) (q (q (w 0x1c1c09d83a10046 0x78c3a481ed0266 0x1f9c02f813700de 0x1c3248003020e) (w 0x19a4324869d0192 0x8400d87250fda 0xf5401a80968037 0x3d400140218006)) (q (w 0x9e00d80210047 0xc00d8001014d 0x2ac2eb8302805b 0x2e4403683a101ba) (w 0x48c00981ed0012 0x36428f8a59066a 0x439d872d00e6 0x103401680070c92)))) (q (q (q (w 0x400183d5004e 0x2fc00c40098036 0x24001827d0fbe 0x6601080230027) (w 0x402180bf0e59 0x240098019000e 0xa2001c1a10006 0x1c0214009806e)) (q (w 0x2c05481608027 0x17d402580c5016e 0x5e200cc3ff0d22 0x2dc00dc0f9141a) (w 0x1772010c3ff01ce 0x1a44007865b071a 0x18c4522400f8482 0x11d400586730afa))) (q (q (w 0x4fc00780530022 0x17d410b80190482 0x45408e400b87fe 0x4f4583400f873a) (w 0x460918697033e 0xef425180850479 0xa945fa81aa8033 0x44077402395b2)) (q (w 0x2c39240118006 0xa5402c830b04a6 0x5aa005c003010e 0x243a487dd07c6) (w 0x27400140098002 0x29e400740278e4a 0x9c39683e30e56 0x1c9438e871b04a6))))))) (q (q (q (q (q (w 0xc00586330012 0x1c92004c0130022 0x2400182ef0042 0x2600184bf00fe) (w 0x26004873b003e 0xc00080c90631 0x45c04b400b87aa 0x461ea84bf001f)) (q (w 0x7e38e80010ecd 0x8638d80010e91 0x9e39b80010fd1 0x1c9417789f7003d) (w 0xc00880030192 0x2400180b3002a 0x3a400d40098082 0xc1ff81cd016e))) (q (q (w 0xa658f801e8037 0x4c200dc01b0e49 0xb600d80030002 0x242c7820914d5) (w 0x24016863309fa 0x2c7c01140318026 0x4dc0a5801f0132 0xb400183fd0222)) (q (w 0xa459140238002 0xef41fb80bd0032 0x66317802d0006 0x1cac00c81890029) (w 0x401687350046 0x2400980310036 0x44001401980d6 0x71400e40118032)))) (q (q (q (w 0x2cc01380150016 0x1c9c00880190006 0x1cfa001c0130012 0x26001872f001a) (w 0x2e001803b0fe1 0x5c004c0010011 0x4066802a8023 0x440068035012e)) (q (w 0x1cea008c00b002e 0x2c13e800100ca 0x4600180570022 0x1f8c3ee868b00f1) (w 0x2c00880d500ca 0x222a00ac00300ae 0x23403a80e50922 0x7c37d87350f72))) (q (q (w 0xc39380430042 0xbc17781d9000e 0x400680250342 0x33439d800b187e) (w 0x5413e8001012e 0x2c0068025006a 0x1e001801100ae 0x68200ac6e30171)) (q (w 0x34c39540198022 0x15c00b80190002 0x90a00cc0030016 0x124415b401b844a) (w 0x7c3dc801b11ea 0x163400a81270862 0x1d42e0851b03ae 0xbc37d8a5d1476))))) (q (w 0x1c9c01387310042 0x158c00082e10b76 0x2430985330026 0x6400b80cd001e) (w 0x4402b800b001a 0x12000c003000e 0x58001078a 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h44 h60 h64 h74 h80 h81 h91 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u26 := (R u60 (R u28 (R u27 Z1398 27) 28) 60)
  have u32 := (R u60 (R u28 (R u27 Z1401 27) 28) 60)
  have u20 := (R u60 (R u28 (R u27 Z1403 27) 28) 60)
  have u12 := (R u60 (R u28 (R u27 Z1404 27) 28) 60)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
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
  have u142 := (R Z3452 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720568 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4090,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u121 Z1280 121),Z2258,(R u121 Z2937 121)⟩,⟨(R Z294 u69 69),(R u37 (R u1 Z1677 1) 37),Z2389,Z3262⟩,⟨Z647,Z1869,Z2600,Z3898⟩,⟨(R u85 Z1062 85),Z2029,Z2796,(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4113,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1496,(R u101 Z2316 101),(R u121 Z2978 121)⟩,⟨Z398,Z1749,Z2414,(R Z3316 u124 124)⟩,⟨Z727,(R u37 Z1908 37),Z2648,(R (R Z3922 u12 12) u20 20)⟩,⟨(R u85 Z1105 85),Z2056,Z2830,(R (R Z4017 u20 20) u26 26)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4131,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1544,Z2347,(R u121 Z3138 121)⟩,⟨(R u74 Z497 74),Z1785,Z2439,Z3525⟩,⟨(R (R Z904 u20 20) u26 26),Z1957,Z2685,Z3940⟩,⟨(R u85 Z1156 85),(R u121 Z2102 121),(R (R Z2880 u64 64) u184 184),(R Z4036 u26 26)⟩⟩,⟨⟨⟨Z180,Z4149,Z180,Z180⟩,Z1599,Z2372,Z3207⟩,⟨Z539,Z1818,Z2511,Z3752⟩,⟨Z969,(R u101 Z1996 101),Z2753,Z3961⟩,⟨Z1215,Z2202,Z2911,(R Z4069 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4096,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u28 (R u27 Z1346 27) 28),Z2267,(R u121 Z2941 121)⟩,⟨Z332,(R u101 (R u65 Z1703 65) 101),Z2394,Z3294⟩,⟨(R Z666 u69 69),(R u101 Z1890 101),(R (R Z2618 u59 59) u179 179),Z3905⟩,⟨(R u85 Z1073 85),Z2043,Z2803,Z3990⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4117,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1521 u26 26) u32 32),Z2332,(R u121 Z2982 121)⟩,⟨(R Z404 u80 80),Z1754,Z2420,Z3327⟩,⟨(R Z774 u80 80),(R u37 Z1915 37),Z2653,(R Z3927 u12 12)⟩,⟨(R u85 Z1109 85),Z2060,Z2840,(R Z4022 u20 20)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4135,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1551,Z2356,Z3158⟩,⟨(R u74 Z501 74),Z1796,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3613⟩,⟨Z923,(R u37 Z1961 37),(R Z2694 u124 124),(R Z3946 u32 32)⟩,⟨(R u85 Z1167 85),(R (R (R Z2140 u10 10) u44 44) u170 170),Z2888,(R Z4040 u26 26)⟩⟩,⟨⟨⟨Z184,Z4155,Z184,Z184⟩,Z1636,Z2376,Z3211⟩,⟨Z547,(R Z1841 u164 164),Z2553,Z3810⟩,⟨(R (R Z988 u81 81) u91 91),(R u101 Z2000 101),Z2767,Z3968⟩,⟨Z1221,Z2216,(R u57 Z2923 57),(R Z4073 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4104,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R u27 Z1367 27) u59 59) u155 155),Z2276,(R u121 Z2945 121)⟩,⟨Z336,Z1724,Z2400,Z3304⟩,⟨(R Z695 u142 142),(R u101 Z1895 101),Z2632,Z3909⟩,⟨(R u21 Z1078 21),Z2047,Z2812,Z3999⟩⟩,⟨⟨⟨Z88,Z4122,Z88,Z88⟩,Z1533,Z2339,Z3105⟩,⟨(R u74 (R u65 Z440 65) 74),Z1761,Z2426,Z3449⟩,⟨Z786,(R u101 Z1934 101),(R u60 Z2661 60),(R Z3931 u12 12)⟩,⟨Z1128,Z2064,Z2850,(R Z4026 u20 20)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4140,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u27 Z1571 27),Z2362,(R (R Z3182 u64 64) u190 190)⟩,⟨(R u74 Z506 74),Z1801,Z2482,Z3649⟩,⟨Z929,(R u37 Z1972 37),(R u37 (R u21 Z2710 21) 37),Z3951⟩,⟨(R u85 Z1171 85),(R u74 Z2161 74),Z2899,(R Z4044 u26 26)⟩⟩,⟨⟨⟨Z189,Z4161,Z189,Z189⟩,(R Z1654 u92 92),Z2380,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z564 u91 91),Z1850,Z2586,Z3823⟩,⟨(R Z1036 u92 92),Z2017,Z2776,Z3972⟩,⟨Z1226,Z2220,(R (R (R u57 Z2929 57) u59 59) u185 185),(R Z4078 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4108,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1475 85),(R u101 Z2307 101),(R u57 Z2951 57)⟩,⟨(R Z352 u69 69),Z1729,Z2409,(R Z3311 u124 124)⟩,⟨Z706,(R u101 (R Z1904 u69 69) 101),Z2644,Z3917⟩,⟨(R u21 Z1085 21),Z2051,Z2823,Z4006⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4126,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1539,Z2343,(R u57 Z3117 57)⟩,⟨(R u74 Z489 74),Z1771,Z2430,Z3517⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1938 101),Z2677,(R Z3935 u12 12)⟩,⟨(R u21 Z1133 21),(R u57 Z2076 57),Z2856,(R Z4030 u20 20)⟩⟩,⟨⟨⟨Z175,Z4144,Z175,Z175⟩,Z1587,Z2368,Z3203⟩,⟨(R u27 Z528 27),Z1811,(R Z2486 u80 80),Z3666⟩,⟨Z936,(R u101 Z1986 101),(R u101 (R u85 Z2736 85) 101),Z3956⟩,⟨Z1198,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2907,(R Z4049 u26 26)⟩⟩,⟨⟨Z284,(R (R Z1658 u80 80) u92 92),Z2385,Z3258⟩,⟨(R (R Z616 u80 80) u92 92),Z1865,Z2591,Z3868⟩,⟨(R Z1040 u92 92),Z2024,Z2791,Z3976⟩,⟨Z1235,Z2251,(R u121 Z2933 121),Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4092,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u74 Z1331 74),Z2260,(R u121 Z2938 121)⟩,⟨(R Z296 u69 69),(R u37 (R u1 Z1678 1) 37),Z2390,Z3263⟩,⟨Z648,Z1870,Z2606,(R Z3900 u20 20)⟩,⟨(R u85 Z1064 85),Z2030,Z2797,(R Z3983 u26 26)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4114,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1500,Z2325,(R u121 Z2979 121)⟩,⟨(R Z400 u80 80),Z1750,Z2415,Z3319⟩,⟨(R Z771 u80 80),(R u37 Z1910 37),(R u60 Z2649 60),(R (R Z3923 u12 12) u26 26)⟩,⟨(R u85 Z1106 85),Z2057,Z2837,(R (R Z4019 u20 20) u32 32)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4132,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1545,Z2348,(R u121 Z3143 121)⟩,⟨(R u74 Z498 74),Z1787,Z2444,Z3545⟩,⟨Z920,Z1958,Z2686,Z3941⟩,⟨(R u85 Z1157 85),(R u121 Z2106 121),(R (R Z2881 u64 64) u184 184),(R Z4037 u26 26)⟩⟩,⟨⟨⟨Z181,Z4150,Z181,Z181⟩,(R Z1600 u91 91),Z2373,Z3208⟩,⟨Z542,Z1819,(R u121 Z2516 121),Z3756⟩,⟨Z972,(R u101 Z1997 101),Z2764,(R Z3963 u20 20)⟩,⟨Z1216,Z2203,(R u57 Z2915 57),(R Z4070 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4100,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u28 (R u27 Z1347 27) 28),(R Z2270 u124 124),(R u121 Z2942 121)⟩,⟨Z333,(R u101 (R u65 Z1704 65) 101),Z2395,Z3298⟩,⟨(R Z669 u69 69),(R u101 Z1891 101),(R (R Z2619 u59 59) u179 179),Z3906⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2044,Z2804,Z3993⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4118,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1527,Z2333,(R u121 Z3036 121)⟩,⟨(R Z405 u80 80),Z1755,Z2421,Z3328⟩,⟨(R Z775 u80 80),(R Z1931 u166 166),(R u60 Z2655 60),(R Z3928 u12 12)⟩,⟨(R u85 Z1110 85),Z2061,Z2841,(R Z4023 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4136,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1553,Z2358,(R (R Z3179 u64 64) u190 190)⟩,⟨(R u74 Z502 74),Z1797,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3632⟩,⟨Z924,(R u37 Z1969 37),(R Z2695 u124 124),Z3948⟩,⟨(R u85 Z1168 85),(R (R (R Z2141 u10 10) u44 44) u170 170),Z2889,(R Z4041 u26 26)⟩⟩,⟨⟨⟨Z185,Z4158,Z185,Z185⟩,Z1641,Z2377,Z3225⟩,⟨Z551,(R (R Z1843 u44 44) u164 164),(R Z2562 u178 178),Z3816⟩,⟨Z1016,Z2009,Z2768,Z3969⟩,⟨Z1222,Z2217,(R u57 Z2924 57),(R Z4074 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4105,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1447,(R u37 Z2278 37),(R u60 (R u57 Z2947 57) 60)⟩,⟨Z343,Z1726,Z2401,Z3305⟩,⟨(R (R Z696 u10 10) u142 142),(R u101 Z1896 101),Z2641,Z3913⟩,⟨(R u21 Z1080 21),Z2048,Z2813,Z4001⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4123,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1536,Z2340,(R u57 Z3106 57)⟩,⟨(R u74 (R u65 Z441 65) 74),Z1763,Z2427,Z3470⟩,⟨Z792,(R u101 Z1935 101),(R u60 Z2664 60),(R Z3932 u12 12)⟩,⟨Z1129,(R u57 Z2067 57),Z2852,(R Z4027 u20 20)⟩⟩,⟨⟨⟨Z172,Z4141,Z172,Z172⟩,(R u27 Z1572 27),Z2365,(R (R Z3184 u64 64) u190 190)⟩,⟨(R u74 Z507 74),Z1808,(R Z2483 u80 80),Z3661⟩,⟨(R Z930 u81 81),(R u37 Z1974 37),(R u37 (R u21 Z2716 21) 37),Z3952⟩,⟨Z1180,Z2164,Z2901,(R Z4045 u26 26)⟩⟩,⟨⟨⟨Z190,Z4163,Z190,Z190⟩,(R (R Z1655 u80 80) u92 92),Z2381,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u74 Z593 74),Z1857,Z2588,Z3825⟩,⟨(R Z1037 u92 92),Z2019,Z2777,Z3973⟩,⟨Z1227,Z2221,(R u121 Z2930 121),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4109,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1481 85),(R u101 Z2310 101),(R u57 Z2952 57)⟩,⟨Z353,Z1732,Z2411,(R Z3312 u124 124)⟩,⟨(R u74 Z715 74),Z1905,Z2645,(R Z3918 u12 12)⟩,⟨(R u21 Z1086 21),Z2052,Z2824,Z4009⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4127,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1540,Z2344,(R u57 Z3118 57)⟩,⟨(R u74 Z491 74),Z1773,Z2432,Z3519⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1939 101),Z2679,(R Z3936 u12 12)⟩,⟨(R u21 Z1140 21),(R u57 Z2080 57),Z2859,(R Z4032 u20 20)⟩⟩,⟨⟨⟨Z176,Z4146,Z176,Z176⟩,Z1588,Z2369,Z3204⟩,⟨(R u27 Z529 27),Z1813,(R Z2487 u80 80),Z3668⟩,⟨(R u27 Z954 27),(R u101 Z1987 101),(R u101 (R u85 Z2742 85) 101),Z3957⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2908,(R Z4066 u32 32)⟩⟩,⟨⟨Z285,Z1659,Z2386,Z3259⟩,⟨Z622,Z1866,Z2592,(R Z3895 u12 12)⟩,⟨(R Z1041 u92 92),Z2025,Z2792,Z3977⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2253,(R u121 Z2934 121),Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4093,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u74 Z1334 74),Z2262,(R u121 Z2939 121)⟩,⟨(R Z298 u69 69),(R u101 (R u65 Z1692 65) 101),Z2391,Z3292⟩,⟨Z660,(R u37 (R Z1888 u5 5) 37),(R (R Z2615 u59 59) u179 179),(R Z3901 u26 26)⟩,⟨(R u85 Z1066 85),Z2031,Z2799,(R Z3987 u32 32)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4115,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1510,Z2329,(R u121 Z2980 121)⟩,⟨(R Z401 u80 80),Z1751,Z2416,Z3321⟩,⟨(R Z772 u80 80),(R u37 Z1911 37),Z2650,(R (R Z3925 u12 12) u32 32)⟩,⟨(R u85 Z1107 85),Z2058,Z2838,(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4133,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1546,Z2349,(R u121 Z3144 121)⟩,⟨(R u74 Z499 74),Z1788,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3546⟩,⟨Z921,(R u37 Z1959 37),Z2689,(R Z3943 u20 20)⟩,⟨(R u85 Z1159 85),Z2117,(R (R Z2884 u64 64) u184 184),(R Z4038 u26 26)⟩⟩,⟨⟨⟨Z182,Z4153,Z182,Z182⟩,(R Z1605 u91 91),Z2374,Z3209⟩,⟨Z543,(R (R Z1839 u44 44) u164 164),(R Z2537 u81 81),Z3773⟩,⟨Z981,(R u101 Z1998 101),Z2765,(R Z3964 u26 26)⟩,⟨Z1217,Z2214,(R u57 Z2916 57),(R Z4071 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4102,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 Z1353 27),(R Z2272 u124 124),(R u121 Z2943 121)⟩,⟨Z334,Z1712,Z2398,Z3299⟩,⟨Z671,(R u101 Z1892 101),Z2626,Z3907⟩,⟨Z1076,Z2045,Z2806,Z3995⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4119,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1529,Z2335,(R u121 Z3037 121)⟩,⟨(R u74 (R u65 Z434 65) 74),Z1758,Z2424,Z3352⟩,⟨Z776,(R u101 Z1932 101),(R u60 Z2658 60),(R Z3929 u12 12)⟩,⟨(R u85 Z1111 85),Z2062,Z2842,(R Z4024 u20 20)⟩⟩,⟨⟨⟨Z139,Z4137,Z139,Z139⟩,(R u27 Z1566 27),Z2359,(R (R Z3180 u64 64) u190 190)⟩,⟨(R u74 Z504 74),Z1799,Z2472,Z3644⟩,⟨Z925,(R u37 Z1970 37),(R Z2699 u124 124),Z3949⟩,⟨(R u85 Z1169 85),(R (R (R Z2143 u10 10) u44 44) u170 170),Z2894,(R Z4042 u26 26)⟩⟩,⟨⟨⟨Z186,Z4159,Z186,Z186⟩,Z1647,Z2378,Z3231⟩,⟨Z556,(R (R Z1844 u44 44) u164 164),(R Z2563 u178 178),Z3817⟩,⟨Z1022,Z2011,Z2770,Z3970⟩,⟨Z1223,Z2218,(R u57 Z2925 57),(R Z4075 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4106,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1449 21),(R Z2299 u173 173),(R u60 (R u57 Z2948 57) 60)⟩,⟨Z344,Z1727,Z2402,Z3306⟩,⟨(R (R Z697 u10 10) u142 142),(R u101 Z1898 101),Z2642,Z3914⟩,⟨(R u21 Z1081 21),Z2049,Z2814,Z4003⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4124,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1537,Z2341,(R u57 Z3111 57)⟩,⟨(R u74 Z486 74),Z1765,Z2428,Z3475⟩,⟨(R (R Z798 u12 12) u32 32),(R u101 Z1936 101),Z2674,(R Z3933 u12 12)⟩,⟨(R u21 Z1130 21),(R u57 Z2070 57),Z2853,(R Z4028 u20 20)⟩⟩,⟨⟨⟨Z173,Z4142,Z173,Z173⟩,Z1582,Z2366,Z3199⟩,⟨(R u74 Z510 74),Z1809,(R Z2484 u80 80),Z3663⟩,⟨(R Z932 u81 81),(R Z1983 u167 167),(R u37 (R u21 Z2719 21) 37),Z3953⟩,⟨Z1182,Z2170,Z2902,(R Z4046 u26 26)⟩⟩,⟨⟨⟨Z262,Z4164,Z262,Z262⟩,(R Z1656 u80 80),Z2382,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u74 Z595 74),Z1859,Z2589,Z3854⟩,⟨Z1038,Z2020,Z2778,Z3974⟩,⟨Z1228,Z2222,(R u121 Z2931 121),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4110,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1487 85),(R u101 Z2311 101),(R u57 Z2954 57)⟩,⟨Z370,Z1734,Z2412,(R Z3313 u124 124)⟩,⟨(R Z721 u80 80),(R u37 Z1906 37),Z2646,(R Z3919 u12 12)⟩,⟨(R u85 Z1103 85),Z2054,Z2826,Z4013⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4128,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1541,Z2345,(R u121 Z3132 121)⟩,⟨(R u74 Z495 74),Z1774,Z2434,Z3521⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1940 101),Z2680,(R Z3938 u12 12)⟩,⟨(R u21 Z1142 21),(R u121 Z2093 121),Z2862,(R Z4033 u20 20)⟩⟩,⟨⟨⟨Z177,Z4147,Z177,Z177⟩,Z1589,Z2370,Z3205⟩,⟨(R u27 Z531 27),Z1814,Z2488,Z3670⟩,⟨(R u27 Z956 27),(R u101 Z1988 101),(R u101 (R u85 Z2745 85) 101),Z3959⟩,⟨Z1213,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2909,(R Z4067 u32 32)⟩⟩,⟨⟨Z288,(R u37 (R u1 Z1666 1) 37),Z2387,Z3260⟩,⟨(R Z644 u5 5),Z1867,Z2593,Z3896⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2026,Z2793,Z3979⟩,⟨(R u121 Z1268 121),Z2254,(R u121 Z2935 121),Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4094,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1336 u92 92),Z2264,(R u121 Z2940 121)⟩,⟨Z331,(R u101 (R u65 Z1698 65) 101),Z2392,Z3293⟩,⟨(R Z665 u69 69),(R u101 Z1889 101),(R (R Z2616 u59 59) u179 179),(R Z3903 u32 32)⟩,⟨(R u85 Z1068 85),Z2042,Z2802,Z3989⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4116,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1520,Z2330,(R u121 Z2981 121)⟩,⟨(R Z403 u80 80),Z1752,Z2418,Z3322⟩,⟨(R Z773 u80 80),(R u37 Z1913 37),(R u60 Z2652 60),(R Z3926 u12 12)⟩,⟨(R u85 Z1108 85),Z2059,Z2839,(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4134,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1547,Z2354,(R u121 Z3150 121)⟩,⟨(R u74 Z500 74),Z1791,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3598⟩,⟨Z922,(R u37 Z1960 37),Z2692,(R Z3944 u26 26)⟩,⟨(R u85 Z1166 85),(R (R Z2138 u44 44) u170 170),(R (R Z2885 u64 64) u184 184),(R Z4039 u26 26)⟩⟩,⟨⟨⟨Z183,Z4154,Z183,Z183⟩,Z1634,Z2375,Z3210⟩,⟨Z545,(R (R Z1840 u44 44) u164 164),Z2541,Z3774⟩,⟨(R (R Z983 u81 81) u91 91),(R u101 Z1999 101),Z2766,(R Z3966 u32 32)⟩,⟨Z1219,Z2215,(R u57 Z2917 57),(R Z4072 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4103,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u27 Z1358 27),(R Z2275 u124 124),(R u121 Z2944 121)⟩,⟨Z335,Z1723,Z2399,Z3300⟩,⟨Z674,(R u101 Z1894 101),Z2627,Z3908⟩,⟨(R u21 Z1077 21),Z2046,Z2811,Z3997⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4120,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1530,Z2336,(R u121 Z3039 121)⟩,⟨(R u74 (R u65 Z437 65) 74),Z1760,Z2425,Z3380⟩,⟨Z781,(R u101 Z1933 101),Z2659,(R Z3930 u12 12)⟩,⟨(R u85 Z1112 85),Z2063,Z2849,(R Z4025 u20 20)⟩⟩,⟨⟨⟨Z141,Z4139,Z141,Z141⟩,Z1569,Z2361,(R (R Z3181 u64 64) u190 190)⟩,⟨(R u74 Z505 74),Z1800,Z2475,Z3645⟩,⟨Z927,(R u37 Z1971 37),Z2700,Z3950⟩,⟨(R u85 Z1170 85),(R u74 Z2156 74),Z2895,(R Z4043 u26 26)⟩⟩,⟨⟨⟨Z187,Z4160,Z187,Z187⟩,(R (R Z1653 u80 80) u92 92),Z2379,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z559 u91 91),Z1845,(R Z2565 u178 178),Z3820⟩,⟨Z1028,Z2016,Z2771,Z3971⟩,⟨Z1225,Z2219,(R u57 Z2926 57),(R Z4077 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4107,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1462 21),(R u101 Z2304 101),(R u60 (R u57 Z2949 57) 60)⟩,⟨(R Z349 u69 69),Z1728,Z2408,Z3310⟩,⟨(R u74 Z703 74),(R u101 Z1901 101),Z2643,Z3916⟩,⟨(R u21 Z1083 21),Z2050,Z2815,Z4005⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4125,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1538,Z2342,(R u57 Z3112 57)⟩,⟨(R u74 Z488 74),Z1770,Z2429,Z3491⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1937 101),Z2676,(R Z3934 u12 12)⟩,⟨(R u21 Z1131 21),(R u57 Z2074 57),Z2855,(R Z4029 u20 20)⟩⟩,⟨⟨⟨Z174,Z4143,Z174,Z174⟩,Z1583,Z2367,Z3200⟩,⟨Z512,Z1810,(R Z2485 u80 80),Z3665⟩,⟨(R Z934 u81 81),(R u101 Z1985 101),(R u37 (R u21 Z2720 21) 37),Z3954⟩,⟨Z1192,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2906,(R Z4048 u26 26)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4167,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1657 u80 80) u92 92),Z2383,Z3247⟩,⟨(R u74 Z606 74),Z1861,Z2590,Z3866⟩,⟨(R Z1039 u92 92),Z2022,Z2790,Z3975⟩,⟨Z1231,Z2250,(R u121 Z2932 121),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4112,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u85 Z1488 85),(R u101 Z2313 101),(R u121 Z2977 121)⟩,⟨Z386,Z1737,Z2413,(R Z3315 u124 124)⟩,⟨Z724,(R u37 Z1907 37),Z2647,(R Z3920 u12 12)⟩,⟨(R u85 Z1104 85),Z2055,Z2829,Z4015⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4129,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1542,Z2346,(R u121 Z3137 121)⟩,⟨(R u74 Z496 74),Z1782,Z2435,Z3524⟩,⟨Z883,(R u101 Z1941 101),Z2683,(R Z3939 u12 12)⟩,⟨(R u21 Z1144 21),(R u121 Z2096 121),Z2863,(R (R Z4035 u26 26) u32 32)⟩⟩,⟨⟨⟨Z178,Z4148,Z178,Z178⟩,Z1595,Z2371,Z3206⟩,⟨(R u27 Z532 27),Z1817,(R u57 Z2490 57),Z3746⟩,⟨Z968,(R u101 Z1995 101),(R u101 (R u85 Z2746 85) 101),Z3960⟩,⟨Z1214,Z2198,Z2910,(R Z4068 u32 32)⟩⟩,⟨⟨Z289,(R u37 (R u1 Z1672 1) 37),Z2388,Z3261⟩,⟨Z645,Z1868,Z2594,Z3897⟩,⟨(R u85 Z1060 85),Z2028,Z2794,Z3980⟩,⟨(R u121 Z1271 121),Z2256,(R u121 Z2936 121),Z4088⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
