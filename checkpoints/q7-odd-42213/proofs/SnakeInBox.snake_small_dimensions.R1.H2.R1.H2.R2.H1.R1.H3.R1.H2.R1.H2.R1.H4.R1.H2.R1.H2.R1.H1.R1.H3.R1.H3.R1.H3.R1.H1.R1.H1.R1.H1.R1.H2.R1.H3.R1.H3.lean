import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s1885734 : Store4 := (node (node (node (node (node (lf 155655) (lf 123709622509781) (lf 3162395) (lf 155655)) (node (lf 53328528777233) (lf 123710025162911) (lf 3514795) (lf 53328528777233)) (node (lf 68723839311901) (lf 16175145161) (lf 125354526933016) (lf 68723839311901)) (node (lf 7315496973) (lf 16443547829) (lf 126457259802696) (lf 7315496973))) (node (node (lf 1220629) (lf 123709622395033) (lf 3211569) (lf 1220629)) (node (lf 123708011454609) (lf 6913040483) (lf 3244399) (lf 123708011454609)) (node (lf 1153027620096835744) (lf 69826572574799) (lf 139648446742556) (lf 1153027620096835744)) (node (lf 14966989007) (lf 2072701) (lf 138552827412566) (lf 14966989007))) (node (node (lf 1761433) (lf 68725987057693) (lf 3375433) (lf 1761433)) (node (lf 7449468967) (lf 15973810407) (lf 3539321) (lf 7449468967)) (node (lf 47834058006599) (lf 62129856913489) (lf 1753174) (lf 47834058006599)) (node (lf 132506252353681) (lf 210015244632158) (lf 136355548954736) (lf 132506252353681))) (node (node (lf 103914654638229) (lf 1826911) (lf 3473749) (lf 103914654638229)) (node (lf 4094074901) (lf 132506789404901) (lf 86871082516496) (lf 4094074901)) (node (lf 12101532530700077023240) (lf 1007699) (lf 136351522422836) (lf 12101532530700077023240)) (node (lf 1531274456545656852) (lf 141304224686273) (lf 1531274456545656852) (lf 1531274456545656852)))) (node (node (node (lf 4764803079) (lf 136904298930391) (lf 3326235) (lf 4764803079)) (node (lf 88521357631641) (lf 1843297) (lf 3391845) (lf 88521357631641)) (node (lf 139101174472861) (lf 62129722662989) (lf 138548666662936) (lf 139101174472861)) (node (lf 15906513101) (lf 1153058410180968664) (lf 139651399532616) (lf 15906513101))) (node (node (lf 46732801155093) (lf 8255168603) (lf 3506485) (lf 46732801155093)) (node (lf 161631296610310) (lf 13134568226422340206628) (lf 3375473) (lf 161631296610310)) (node (lf 55531042054213) (lf 13503521126143398363182) (lf 109961766567966) (lf 55531042054213)) (node (lf 16040845519) (lf 1711436586065559612) (lf 131956428636256) (lf 16040845519))) (node (node (lf 1261025489527668744) (lf 123709890978005) (lf 3162443) (lf 1261025489527668744)) (node (lf 35737416605713) (lf 1908841) (lf 3391869) (lf 35737416605713)) (node (lf 56630687948871) (lf 13577312605488242360368) (lf 1966192) (lf 56630687948871)) (node (lf 6107603027) (lf 141304359002337) (lf 139654889193596) (lf 6107603027))) (node (node (lf 1288081172622204954) (lf 69825498701911) (lf 3408215) (lf 1288081172622204954)) (node (lf 12617949332) (lf 132506789404873) (lf 116557896908816) (lf 12617949332)) (node (lf 119310502125705) (lf 2056437) (lf 117660629778496) (lf 119310502125705)) (node (lf 9003002018649834406036) (lf 141303956119745) (lf 9003002018649834406036) (lf 9003002018649834406036)))) (node (node (node (lf 40133852209159) (lf 136903762043033) (lf 3440927) (lf 40133852209159)) (node (lf 88521223381137) (lf 1585320401457250336) (lf 3539301) (lf 88521223381137)) (node (lf 1581215) (lf 139104396091597) (lf 98966515908636) (lf 1581215)) (node (lf 15906480269) (lf 140754200363224) (lf 131955623329876) (lf 15906480269))) (node (node (lf 99516339658901) (lf 9224371956933029675162) (lf 3408193) (lf 99516339658901)) (node (lf 15570698376) (lf 134156258181349) (lf 3391859) (lf 15570698376)) (node (lf 117111747322053) (lf 140203907735759) (lf 126454441230366) (lf 117111747322053)) (node (lf 53331750395977) (lf 9445872513900345000124) (lf 126459138850916) (lf 53331750395977))) (node (node (lf 10404368998033204142098) (lf 139103322218709) (lf 3293515) (lf 10404368998033204142098)) (node (lf 12953460881) (lf 66528037642343) (lf 3506557) (lf 12953460881)) (node (lf 127008023060679) (lf 132507057856721) (lf 105565196386356) (lf 127008023060679)) (node (lf 14698586323) (lf 141304358969537) (lf 14698586323) (lf 14698586323))) (node (node (lf 1318945) (lf 52232909938719) (lf 3539287) (lf 1318945)) (node (lf 4362510361) (lf 136905372803301) (lf 86871619387416) (lf 4362510361)) (node (lf 181425459019852) (lf 16980582645) (lf 131954281152576) (lf 181425459019852)) (node (lf 1540282755446358086) (lf 3293443) (lf 1540282755446358086) (lf 1540282755446358086)))) (node (node (node (lf 13490069641) (lf 136903762026697) (lf 3195179) (lf 13490069641)) (node (lf 123705863938193) (lf 9445746397716005191840) (lf 3457383) (lf 123705863938193)) (node (lf 1581121) (lf 138554371768524) (lf 125354795368476) (lf 1581121)) (node (lf 6375989319) (lf 8523833403) (lf 123159664394326) (lf 6375989319))) (node (node (lf 98966516727957) (lf 53332555767885) (lf 3547567) (lf 98966516727957)) (node (lf 3288702989) (lf 1892455) (lf 3424633) (lf 3288702989)) (node (lf 125358017413317) (lf 139654017630414) (lf 1474612) (lf 125358017413317)) (node (lf 101553901283135817486237712) (lf 2089087) (lf 131956831289446) (lf 101553901283135817486237712))) (node (node (lf 51129237069845) (lf 139103053717661) (lf 3211601) (lf 51129237069845)) (node (lf 131954281685136) (lf 62129454227529) (lf 3441023) (lf 131954281685136)) (node (lf 1646665) (lf 9445818464107209818288) (lf 123157382692916) (lf 1646665)) (node (lf 1531274456545771588) (lf 141304224751857) (lf 1531274456545771588) (lf 1531274456545771588))) (node (node (lf 53328528793625) (lf 123710025195735) (lf 3408225) (lf 53328528793625)) (node (lf 11585104750433446281242) (lf 16712016101) (lf 109961363914776) (lf 11585104750433446281242)) (node (lf 14631420108) (lf 16980549861) (lf 116561655005256) (lf 14631420108)) (node (lf 119311441748167) (lf 3514795) (lf 119311441748167) (lf 119311441748167))))) (node (node (node (node (lf 141838207991812) (lf 136903762043093) (lf 3244315) (lf 141838207991812)) (node (lf 53330676293661) (lf 140202833862863) (lf 3539297) (lf 53330676293661)) (node (lf 68723570810909) (lf 16712016073) (lf 126454038577176) (lf 68723570810909)) (node (lf 100344827939109294114897932) (lf 16443416757) (lf 131954818023496) (lf 100344827939109294114897932))) (node (node (lf 46731190509587) (lf 136904298930329) (lf 3375413) (lf 46731190509587)) (node (lf 7084274890716363292816) (lf 194620404039779) (lf 3260783) (lf 7084274890716363292816)) (node (lf 1613893) (lf 69826572574767) (lf 1294366) (lf 1613893)) (node (lf 16040730831) (lf 68727732019293) (lf 139652339056726) (lf 16040730831))) (node (node (lf 1761439) (lf 68725718556749) (lf 3408201) (lf 1761439)) (node (lf 7449468943) (lf 15571148998) (lf 3187075) (lf 7449468943)) (node (lf 56630687899719) (lf 62129856716849) (lf 1835104) (lf 56630687899719)) (node (lf 8855378520966094717072) (lf 1153061709118554334) (lf 138554572243056) (lf 8855378520966094717072))) (node (node (lf 6936696433977169445004) (lf 53332690034775) (lf 3490133) (lf 6936696433977169445004)) (node (lf 3557072917) (lf 128108608659657) (lf 1179664) (lf 3557072917)) (node (lf 12101532530700077006856) (lf 1007667) (lf 139650057355316) (lf 12101532530700077006856)) (node (lf 119311307415701) (lf 141304224555201) (lf 119311307415701) (lf 119311307415701)))) (node (node (node (lf 2617368583) (lf 123709622509721) (lf 3522845) (lf 2617368583)) (node (lf 123705863954585) (lf 1585320401457348688) (lf 3424613) (lf 123705863954585)) (node (lf 139100905971869) (lf 68726792429645) (lf 139648178307096) (lf 139100905971869)) (node (lf 14832738501) (lf 140754200461544) (lf 117661971955796) (lf 14832738501))) (node (node (lf 46731190509573) (lf 14967087323) (lf 3522875) (lf 46731190509573)) (node (lf 1441928) (lf 13134550210374361710628) (lf 3408241) (lf 1441928)) (node (lf 55530236715013) (lf 13503584177088541343790) (lf 117658348077086) (lf 55530236715013)) (node (lf 1712209) (lf 14020088513050138345532) (lf 136354475212896) (lf 1712209))) (node (node (lf 10805780629) (lf 139103322218715) (lf 3195211) (lf 10805780629)) (node (lf 62126769446957) (lf 62129454243941) (lf 3416479) (lf 62126769446957)) (node (lf 56630687883271) (lf 13577312604388730732592) (lf 2031736) (lf 56630687883271)) (node (lf 6107619411) (lf 141304359002305) (lf 6107619411) (lf 6107619411))) (node (node (lf 10551960966121102983182) (lf 53332690001951) (lf 3424599) (lf 10551960966121102983182)) (node (lf 16376103093) (lf 16175145191) (lf 131951059927056) (lf 16376103093)) (node (lf 8560262138234951729288) (lf 2007251) (lf 123158187999296) (lf 8560262138234951729288)) (node (lf 9003002017000365523092) (lf 141303419248833) (lf 9003002017000365523092) (lf 9003002017000365523092)))) (node (node (node (lf 40133852209157) (lf 123709622493385) (lf 3522847) (lf 40133852209157)) (node (lf 106113677893785) (lf 1585320401323032608) (lf 3359079) (lf 106113677893785)) (node (lf 2089153) (lf 139104127590605) (lf 105563585773596) (lf 2089153)) (node (lf 5436465223) (lf 2056315) (lf 136353669906516) (lf 5436465223))) (node (node (lf 117108525703317) (lf 1810525) (lf 3473729) (lf 117108525703317)) (node (lf 15570698376) (lf 129757943210180) (lf 3252619) (lf 15570698376)) (node (lf 125908377215173) (lf 140203773452495) (lf 131951999451166) (lf 125908377215173)) (node (lf 62128917192777) (lf 9445872513899808129212) (lf 131956697071716) (lf 62128917192777))) (node (node (lf 10404369013426366930962) (lf 123709890928797) (lf 3342667) (lf 10404369013426366930962)) (node (lf 16174817457) (lf 62129454243913) (lf 3539325) (lf 16174817457)) (node (lf 117661570236615) (lf 141303419347121) (lf 109963242962996) (lf 117661570236615)) (node (lf 14698602707) (lf 141304358904033) (lf 14698602707) (lf 14698602707))) (node (node (lf 18144022470681) (lf 69825364418639) (lf 3178845) (lf 18144022470681)) (node (lf 8120705077) (lf 132506789388489) (lf 1245208) (lf 8120705077)) (node (lf 1695949) (lf 16712114405) (lf 136352327729216) (lf 1695949)) (node (lf 188022797295698) (lf 3326211) (lf 188022797295698) (lf 188022797295698)))) (node (node (node (lf 13490135177) (lf 119311307448473) (lf 3260715) (lf 13490135177)) (node (lf 123708011454621) (lf 9445746397716005126304) (lf 3260777) (lf 123708011454621)) (node (lf 1441187618913386528) (lf 1957999) (lf 126454307012636) (lf 1441187618913386528)) (node (lf 7449731143) (lf 17114833147) (lf 125358687682646) (lf 7449731143))) (node (node (lf 116558702772373) (lf 68725987057749) (lf 3227973) (lf 116558702772373)) (node (lf 7315267629) (lf 13208364209916567371846) (lf 3449251) (lf 7315267629)) (node (lf 125358554284229) (lf 1974385) (lf 1572928) (lf 125358554284229)) (node (lf 132506252353741) (lf 1720444884832075870) (lf 136354877866086) (lf 132506252353741))) (node (node (lf 85837127663781805736230924) (lf 9298167940976811344076) (lf 3375445) (lf 85837127663781805736230924)) (node (lf 3959857203) (lf 66527500738633) (lf 3506559) (lf 3959857203)) (node (lf 44535120453701) (lf 9445818464106941382832) (lf 125356405981236) (lf 44535120453701)) (node (lf 1531274456545771540) (lf 141304224751841) (lf 1531274456545771540) (lf 1531274456545771540))) (node (node (lf 53328528793617) (lf 140202833862875) (lf 3440993) (lf 53328528793617)) (node (lf 1548349) (lf 15638241481) (lf 116558433779736) (lf 1548349)) (node (lf 6241787981) (lf 16980549845) (lf 117661166649416) (lf 6241787981)) (node (lf 14564384967) (lf 3547567) (lf 14564384967) (lf 14564384967))))) (node (node (node (node (lf 4630683653) (lf 119311441764505) (lf 3277083) (lf 4630683653)) (node (lf 53328528744465) (lf 140202833862815) (lf 3342691) (lf 53328528744465)) (node (lf 106115557138589) (lf 1941613) (lf 131951596797976) (lf 106115557138589)) (node (lf 14027432133) (lf 2039929) (lf 136352864600136) (lf 14027432133))) (node (node (lf 46732801122323) (lf 136903761928345) (lf 3391797) (lf 46732801122323)) (node (lf 55528894341157) (lf 1876069) (lf 3285391) (lf 55528894341157)) (node (lf 46734412161093) (lf 69826438291535) (lf 98966650126366) (lf 46734412161093)) (node (lf 14966972615) (lf 1711436586065690716) (lf 125359358771296) (lf 14966972615))) (node (node (lf 14362591384) (lf 68725718556701) (lf 3457353) (lf 14362591384)) (node (lf 1450033) (lf 130857454854342) (lf 3219847) (lf 1450033)) (node (lf 47833655336967) (lf 13577312605488510992464) (lf 1867876) (lf 47833655336967)) (node (lf 1728595) (lf 141304359002361) (lf 139654083887216) (lf 1728595))) (node (node (lf 8117414157133615890572) (lf 69825498701915) (lf 3539285) (lf 8117414157133615890572)) (node (lf 11363464594523139899412) (lf 15638257893) (lf 105562780467216) (lf 11363464594523139899412)) (node (lf 114912455614661) (lf 811091) (lf 109964048269376) (lf 114912455614661)) (node (lf 9003002018649834406084) (lf 141303956250849) (lf 9003002018649834406084) (lf 9003002018649834406084)))) (node (node (node (lf 4764852231) (lf 136903762043081) (lf 3359007) (lf 4764852231)) (node (lf 123705863954577) (lf 1585320401457348640) (lf 3457381) (lf 123705863954577)) (node (lf 105565801316508) (lf 13429788193594314162220) (lf 86871887822876) (lf 105565801316508)) (node (lf 15906480325) (lf 140754200461528) (lf 125358553464916) (lf 15906480325))) (node (node (lf 46732801187861) (lf 16846135515) (lf 3350935) (lf 46732801187861)) (node (lf 1900720) (lf 13134568224772871192612) (lf 3457393) (lf 1900720)) (node (lf 55531042086981) (lf 140203907735783) (lf 123155906297886) (lf 55531042086981)) (node (lf 53331750412361) (lf 1711436585126035516) (lf 138553498501216) (lf 53331750412361))) (node (node (lf 14563877013) (lf 139103053766869) (lf 3244363) (lf 14563877013)) (node (lf 62126769446929) (lf 66527500755045) (lf 3441021) (lf 62126769446929)) (node (lf 12027736546106405347334) (lf 132507192107217) (lf 2064508) (lf 12027736546106405347334)) (node (lf 5839151123) (lf 141304358969585) (lf 5839151123) (lf 5839151123))) (node (node (lf 1288081172622204942) (lf 69825498701855) (lf 3473751) (lf 1288081172622204942)) (node (lf 134153036538004) (lf 16712016103) (lf 136349106503696) (lf 134153036538004)) (node (lf 8560262142083443769480) (lf 2056403) (lf 125357211287616) (lf 8560262142083443769480)) (node (lf 9003002018649834291348) (lf 3227907) (lf 9003002018649834291348) (lf 9003002018649834291348)))) (node (node (node (lf 40133852274697) (lf 136904298930389) (lf 3227943) (lf 40133852274697)) (node (lf 123705863938201) (lf 9445746397716005191888) (lf 3408231) (lf 123705863938201)) (node (lf 2089119) (lf 131957302001868) (lf 109961632350236) (lf 2089119)) (node (lf 6376005711) (lf 8523849851) (lf 138552693194836) (lf 6376005711))) (node (node (lf 117110136316053) (lf 53332555817045) (lf 3506497) (lf 117110136316053)) (node (lf 163831125229612) (lf 134155989721284) (lf 3375481) (lf 163831125229612)) (node (lf 125908377247941) (lf 131957436235982) (lf 138549069316126) (lf 125908377247941)) (node (lf 53331750363153) (lf 9335178535360133824700) (lf 136354743648356) (lf 53331750363153))) (node (node (lf 10604478619) (lf 139103322218701) (lf 3391821) (lf 10604478619)) (node (lf 16174686353) (lf 66527500755017) (lf 3359103) (lf 16174686353)) (node (lf 126457663258823) (lf 9445818464107210014928) (lf 116560312827956) (lf 126457663258823)) (node (lf 1744981) (lf 141304358904001) (lf 1744981) (lf 1744981))) (node (node (lf 53328528793629) (lf 52232641437727) (lf 3318163) (lf 53328528793629)) (node (lf 8120606745) (lf 16175145189) (lf 98966247473176) (lf 8120606745)) (node (lf 1794253) (lf 16712114389) (lf 138551351017536) (lf 1794253)) (node (lf 188022327492678) (lf 3350935) (lf 188022327492678) (lf 188022327492678)))) (node (node (node (lf 13691388045) (lf 136903762026649) (lf 3309867) (lf 13691388045)) (node (lf 123705863905425) (lf 9445746397715736690848) (lf 3178861) (lf 123705863905425)) (node (lf 12953559201) (lf 69826572574823) (lf 131951865233436) (lf 12953559201)) (node (lf 7449731087) (lf 16980599003) (lf 131955757547606) (lf 7449731087))) (node (node (lf 116560313385109) (lf 53332555767837) (lf 3227975) (lf 116560313385109)) (node (lf 3288719399) (lf 13208364209916567371814) (lf 3473785) (lf 3288719399)) (node (lf 125358554316997) (lf 62129856946257) (lf 1638472) (lf 125358554316997)) (node (lf 132506252353737) (lf 210015244730478) (lf 138553901154406) (lf 132506252353737))) (node (node (lf 88521223397525) (lf 9298167940976811344028) (lf 3391829) (lf 88521223397525)) (node (lf 1482805) (lf 66528037642313) (lf 3539327) (lf 1482805)) (node (lf 12101532530700077023300) (lf 9445818463007429755056) (lf 126455917625396) (lf 12101532530700077023300)) (node (lf 1531270608053633044) (lf 141304224751809) (lf 1531270608053633044) (lf 1531270608053633044))) (node (node (lf 53330676293663) (lf 123710025162959) (lf 3473761) (lf 53330676293663)) (node (lf 35738221977645) (lf 136905372803273) (lf 117657945423896) (lf 35738221977645)) (node (lf 7315497029) (lf 16980549813) (lf 123158724870216) (lf 7315497029)) (node (lf 14967038163) (lf 3383707) (lf 14967038163) (lf 14967038163))))) (node (node (node (node (lf 4630814725) (lf 123709622509769) (lf 3293467) (lf 4630814725)) (node (lf 53330676293657) (lf 9371950412022486253726) (lf 3375461) (lf 53330676293657)) (node (lf 139101174472885) (lf 68727060930661) (lf 136349643374616) (lf 139101174472885)) (node (lf 14832771277) (lf 25233924200) (lf 138551887888456) (lf 14832771277))) (node (node (lf 46731190542357) (lf 8265118743802991411352) (lf 3473717) (lf 46731190542357)) (node (lf 55528894275589) (lf 13134568226422340206660) (lf 3342703) (lf 55528894275589)) (node (lf 55530505183301) (lf 69826438291503) (lf 105563719991326) (lf 55530505183301)) (node (lf 16040714439) (lf 1711436586065690684) (lf 126458870415456) (lf 16040714439))) (node (node (lf 1253401) (lf 105181121517887267174711324) (lf 3490121) (lf 1253401)) (node (lf 62126769446959) (lf 15973802182) (lf 3375485) (lf 62126769446959)) (node (lf 56629748359175) (lf 13577312605488510992432) (lf 1884262) (lf 56629748359175)) (node (lf 5839167571) (lf 141304359002353) (lf 138555109113976) (lf 5839167571))) (node (node (lf 1302559) (lf 53332690001999) (lf 3359063) (lf 1302559)) (node (lf 134702859460757) (lf 136905372803303) (lf 109960827043856) (lf 134702859460757)) (node (lf 110514274869385) (lf 1666398938913718322) (lf 116561118134336) (lf 110514274869385)) (node (lf 8117540287063797563540) (lf 141303956250817) (lf 8117540287063797563540) (lf 8117540287063797563540)))) (node (node (node (lf 1122313) (lf 119311441666201) (lf 3408159) (lf 1122313)) (node (lf 123708011454623) (lf 12986944728738600452128) (lf 3506533) (lf 123708011454623)) (node (lf 138551351550108) (lf 139104396091621) (lf 1277980) (lf 138551351550108)) (node (lf 13758931085) (lf 136905574121688) (lf 126458065109076) (lf 13758931085))) (node (node (lf 46732801122309) (lf 14832853147) (lf 3375425) (lf 46732801122309)) (node (lf 1900680) (lf 13134568226422339960868) (lf 3482023) (lf 1900680)) (node (lf 11953940561512800755716) (lf 132507192058063) (lf 125354929586206) (lf 11953940561512800755716)) (node (lf 62128917192783) (lf 9445872513900345131228) (lf 139653010145376) (lf 62128917192783))) (node (node (lf 972865490711117960) (lf 123709890928845) (lf 3260747) (lf 972865490711117960)) (node (lf 11216124826914795126800) (lf 57731273498697) (lf 3473789) (lf 11216124826914795126800)) (node (lf 118211393167559) (lf 141303419363505) (lf 2080894) (lf 118211393167559)) (node (lf 14430150867) (lf 141304358969569) (lf 14430150867) (lf 14430150867))) (node (node (lf 10805829787) (lf 69825364451415) (lf 3490135) (lf 10805829787)) (node (lf 16376045716) (lf 15638257865) (lf 85772107743256) (lf 16376045716)) (node (lf 8560262142083443753096) (lf 16779215058) (lf 126456722931776) (lf 8560262142083443753096)) (node (lf 1761367) (lf 3252619) (lf 1761367) (lf 1761367)))) (node (node (node (lf 10268844169) (lf 123709622493337) (lf 3309863) (lf 10268844169)) (node (lf 106113677893777) (lf 8302034753247350751392) (lf 3424615) (lf 106113677893777)) (node (lf 17047224478) (lf 138554573168844) (lf 123155772080156) (lf 17047224478)) (node (lf 7449747535) (lf 8523833435) (lf 139652204838996) (lf 7449747535))) (node (node (lf 117110136348821) (lf 68725718605909) (lf 3522881) (lf 117110136348821)) (node (lf 3288703013) (lf 134156258156740) (lf 3408249) (lf 3288703013)) (node (lf 116561924391109) (lf 139654084813006) (lf 139648580960286) (lf 116561924391109)) (node (lf 62128917192721) (lf 9445872510601273245884) (lf 138553766936676) (lf 62128917192721))) (node (node (lf 1286173) (lf 139103053717709) (lf 3178833) (lf 1286173)) (node (lf 132504104607889) (lf 66528037642341) (lf 3383707) (lf 132504104607889)) (node (lf 126458200178887) (lf 8892402629997261095088) (lf 117659824472116) (lf 126458200178887)) (node (lf 51132995510293) (lf 141304358772929) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 18144022437905) (lf 69825364418591) (lf 3375457) (lf 18144022437905)) (node (lf 8120705049) (lf 136904835899593) (lf 105563317338136) (lf 8120705049)) (node (lf 1794255) (lf 16712114357) (lf 139650862661696) (lf 1794255)) (node (lf 188022797295686) (lf 3416479) (lf 188022797295686) (lf 188022797295686)))) (node (node (node (lf 1812111379) (lf 136904298930377) (lf 3326251) (lf 1812111379)) (node (lf 123708011454617) (lf 9445746396616225063072) (lf 3211631) (lf 123708011454617)) (node (lf 17248559293) (lf 62129856897103) (lf 136349911810076) (lf 17248559293)) (node (lf 14027448519) (lf 139654890217690) (lf 136353804124246) (lf 14027448519))) (node (node (lf 1302681) (lf 53332555702301) (lf 3342663) (lf 1302681)) (node (lf 7449485359) (lf 13208337187768711561254) (lf 3506553) (lf 7449485359)) (node (lf 1630279) (lf 62129856946225) (lf 1736788) (lf 1630279)) (node (lf 123709085524113) (lf 210015244730462) (lf 139653412798566) (lf 123709085524113))) (node (node (lf 103914654638235) (lf 9298167940976408625308) (lf 3424597) (lf 103914654638235)) (node (lf 29140480991253) (lf 13282196226605860028488) (lf 83572547584016) (lf 29140480991253)) (node (lf 12101532526851584983048) (lf 1007715) (lf 131953475846196) (lf 12101532526851584983048)) (node (lf 12544200348022960848916) (lf 141304224686305) (lf 12544200348022960848916) (lf 12544200348022960848916))) (node (node (lf 53328528777241) (lf 140202833862871) (lf 3490145) (lf 53328528777241)) (node (lf 68723839311925) (lf 16712081641) (lf 123155503644696) (lf 68723839311925)) (node (lf 7315628109) (lf 16443547861) (lf 125357748158536) (lf 7315628109)) (node (lf 999917878962176198) (lf 3522841) (lf 999917878962176198) (lf 999917878962176198))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xefa2e5c14303e1 0x71c0f945cd872a 0xe941b081d88b9f 0x174e1b083be8ba3) (w 0x12222eac3d7053d 0xda41d945d78996 0x135c23343b3876e 0x13222ecc441076f)) (q (w 0x177623c85db8996 0xf0a2efc31d0779 0xc3c09c45e186da 0xdec1ce83af03ca) (w 0x17402a45e383a2 0x7b41b581e680bb 0xebc1b681e883cf 0xe6c1d741ed86f6))) (q (q (w 0x135c26a45e586f6 0x17a62ed84aa8bcf 0x15522f5c2a10575 0x17b62b085530432) (w 0x17be10e82250af1 0x17bc2c2821b0b25 0x13e410c84fa8bdf 0x15f22f7c5ef0a0e)) (q (w 0x16122f8c2250446 0x16ae2f885ab0442 0x141c27c821f09fd 0x135c25a45ab8b56) (w 0xf2c1d845f189aa 0xd40f445f38736 0x119c26b845a8beb 0x15b418785e48bef)))) (q (q (q (w 0x159c2ba85770ae2 0x17ee1cd83b08bf3 0x17ce083837d0be5 0x13542fec4d708ed) (w 0xe22300c2910bff 0xdd41c4460386e2 0x181e1e783908c0b 0xa42304c3c50711)) (q (w 0xfe621a83f908fe 0x11b2305c36503e1 0xe42306c499095e 0x132c22e460f8606) (w 0x119a309c4790c23 0x11e414945fd8bfa 0x7c230ac45d07ee 0x54416146178bfa))) (q (q (w 0x11fe240847e8c33 0xe321fcc3f90235 0x12ec22f461b86e2 0x18761b083ba88bf) (w 0x18041df461f83e2 0x17d61c185f48c03 0x17ea310c4d7085d 0xb342d245fb8792)) (q (w 0x189617e83908c47 0x154a313c1bd053d 0x12a2314c579006a 0xc0c1c744a989ae) (w 0xdc41bd85928c57 0x158c01a85968c5b 0x157c01a85908b2f 0x107423a84508c5f))))) (q (q (q (q (w 0xec2228c0b502e2 0x18ce1be8631820e 0x107e05a83f5083d 0xec231ac1cf03d1) (w 0xf021d8c10b06fa 0x132c2124637863a 0x83c112859e884b 0x1614108857a841f)) (q (w 0x12bc230420f841e 0xb5c280457b891a 0x42c07646398a0a 0x188631084d48c77) (w 0x118a30ac61503c1 0xf141c544638902 0x166404f85688c7b 0x2ce06980b28b33))) (q (q (w 0x22604a80890a59 0x12da31fc4bb0971 0x135c24946418c22 0x190e1cb83be8927) (w 0x1522322c39d0461 0xa52323c0af0602 0x107405a464984aa 0x12a625484d4883b)) (q (w 0x5e226ac18d06a9 0xa7c0d2822b0316 0x19041c3422b853a 0x19361be863a8c97) (w 0x1332059c3010165 0xc1c1d6464f8976 0x194e1ba838e8ca3 0x11aa32ac1330569)))) (q (q (q (w 0x195e26c846b8976 0xe6c1e1465983e2 0x17762ee83a88cb7 0x7c232ec4b30899) (w 0x132c221465f84d2 0x198e0ae866188ba 0xefa332c3130561 0x9b430046678bfe)) (q (w 0xfce1fa83f28c03 0x12240ec8365054d 0x131a1fac3f708ba 0x12042374489876e) (w 0x19a61ca83a488df 0xea2335c3770715 0x6cc148466d872a 0x19c61b8838a8cdf))) (q (q (w 0x159230bc6170519 0xa4a339c56d0252 0x177414642938366 0x19d618c83548bbb) (w 0xffa223c481088d 0x4a40ec43fb87f6 0x120622f84cc87ff 0xc1409183a503c2)) (q (w 0xa33bc2b1056a 0xd521f6c3ef07da 0xdcc1c543558356 0x154c094855a87df) (w 0xe9424081da8cf3 0x19f61af82a68cf7 0xea2226c44d02e1 0x117426481d906c2)))))) (q (q (q (q (q (w 0x12bc25643f787ee 0x4a416c815c88bb 0x110e2eb8442895b 0xe2a264c3d90715) (w 0x111233fc37107ba 0xd8c1df4445895e 0x1a0611e828c86c7 0xff61fe846703e9)) (q (w 0x1002341c1c70cbd 0x17f414844018986 0x80c1c7468583ee 0x1a260d986848d0f) (w 0xd6a345c21d0ca5 0x9640f4435b87b2 0x1a3e11283908d1b 0xa2a348c3070749))) (q (q (w 0x1f430b46938bfa 0xdcc1c7461784d6 0x1a5e00d804e8d2b 0x4542934699844a) (w 0x1a761bb838e8d37 0xd1a34fc4d10d21 0xac2254c3bb0952 0x762350c2b5031a)) (q (w 0x1a8e09483ad0902 0xefa352c4d7090d 0xdd434346a784ee 0x50c13b81f68d0f) (w 0x7d41b282ba83ef 0x1aae104838c8d53 0x76a356c31d0775 0x8541c646af848a)))) (q (q (q (w 0xf941c546b186ea 0x19840b146b385ce 0xe9c327848a8cc3 0x17dc0ed46b5855e) (w 0x69c19b46b78b9e 0xc9419384508d73 0x77c24083aa8d77 0x122a240c12d0616)) (q (w 0x15ec153448b8976 0x126625784988d7b 0x1ad235fc307074d 0x14d235ac129060e) (w 0x1b062d085c904ee 0x12e2246c4af0919 0x12be1c383a90c9e 0xedc25a44b9872a))) (q (q (w 0x12e612284b88c9f 0x7ca2f8c5f1070d 0x71c327c3870c9e 0x1b1632b85ce8d87) (w 0x3a22f8c5f10b99 0x19040ed46c78042 0xc742c74641870e 0x9dc2f8458f8b22)) (q (w 0x16740a185828d93 0x119e35284668d97 0x50c09481f50556 0x17a41a546a58542) (w 0xfcc00146cd874a 0x1b361ca86cc87e7 0xf02367c2e10585 0x188618e811b0c42))))) (q (q (q (q (w 0xe1a15ec2a10579 0xc741a346d1896e 0x1b5607d80e88da7 0xafa21bc439086d) (w 0x1b660a186d78542 0x9dc353865703e5 0x12ec24b46db872a 0x7a612881e8892f)) (q (w 0x1ada25dc02d0d5d 0x10e420946af838e 0x189610f86248827 0x10ea35bc3950d4d) (w 0x197609781710cba 0x1b762c381290b6d 0x3ba36fc37701d5 0xf9431246e186ee))) (q (q (w 0x19961bc86648c4b 0x1b6232ac37f0ca9 0x90c24046d9859e 0x1ad616c86b48903) (w 0x2d2001c3f10005 0x106c05a43f18832 0x3e621580f8816b 0x5c220cc44902e1)) (q (w 0x113c0b8441b8896 0x5c622981708857 0xa8a0c1c4550305 0x12c41b342a3890a) (w 0x103626b840c86cf 0xd9a0c1c4cb0305 0x10e420543678996 0x3e621c80f88817)))) (q (q (q (w 0xfc220cc4c30831 0x131420d43f1898a 0x105625984148837 0x10f221cc4b30875) (w 0x1294251443b8966 0x1126252849a887b 0x10aa05ac4a50169 0x11d4203442b894a)) (q (w 0xe23a8002880f 0x178a204c42d0811 0x1f4300442d82ea 0x113e16786a48897) (w 0x7b40f3818d0629 0xc040b641ed84a2 0x5f4228416d837a 0xaa615482ab0176))) (q (q (w 0x114e2c682db0af1 0x115616682d70b71 0x11d607f81010a21 0x139a242c315075d) (w 0xb0224dc583019a 0x48c0f5432d865a 0x184436381e08947 0x9961328642894b)) (q (w 0xf0e18d82610785 0x14da258c5ff0519 0x76a259c1110226 0x11dc30885e70ba6) (w 0xaea261c28d08f2 0x1afa262c2a1063a 0x63c09c44cb872a 0x106424e830c89af))))))) (q (q (q (q (q (q (w 0x106422b430d8176 0x4b41fa44578372 0x41c076449d8616 0xa8415344e786fa) (w 0x163608380ea8a23 0x5fc18645e386fa 0x17fe1cc83be861b 0xf1e1e383cb0ae1)) (q (w 0xf1c2bb83e10b89 0x15d41ea85c8878f 0x14d21e3c3c70b86 0xc141d743cb822a) (w 0xf8633e83a687ab 0x18060e7803703d5 0x12f2198c3310cb5 0xc141aa44998932))) (q (q (w 0x7240ec46438636 0x4ae095815e8393 0x1772258c4b10b99 0x19f613685dd872a) (w 0xfda352c1b70d99 0xfd2252c4a501f6 0x143a1fac23b060e 0x41407446c7806e)) (q (w 0x1b8e2eb82a68d9b 0x3aa06bc0d70241 0x76a372c50f020a 0xcd432d46138c26) (w 0xc4412b85e48dcf 0x1ba61e6838884af 0xc2e093830b054d 0x1bae0cb81930575)))) (q (q (q (w 0xcb2376c49f0655 0xd8425746ef85d6 0x11ec31f8386895f 0x972378c28d0c7f) (w 0x193212ec25f02ea 0x6d4148425f8062 0x20c3404085810a 0x1a061b085ca8c9b)) (q (w 0x12a618e83950951 0xe3230dc3db0c35 0x6940ab46f3879e 0x19060e386408deb) (w 0x186a37bc3df075d 0x9440f346f98446 0x1bf618783ae8df7 0x1b4237fc4db0781))) (q (q (w 0xeaa252c129094a 0x118c26781df06c2 0xeae153848f091a 0x1b4611183e90721) (w 0x7ca380c3d10719 0xa3423b8703876e 0x6cc31f82908e0b 0xf641c6463f85ba)) (q (w 0xbdc34a470786e2 0x1c2e13686368e13 0x50c2e583c30575 0x77407182aa8787) (w 0xc7423786fe8e1b 0x175c38646ff8b96 0x12d41c3470d8c22 0x1bc611986f08e1f))))) (q (q (q (q (w 0xe2a252c2db0949 0x1c4e1e6871185e2 0x1c0a388c3d90e21 0xa44225847706c2) (w 0xc140d583588897 0x199e333828c86b3 0xe2c1c88375044d 0x183630682ba8e2b)) (q (w 0xe3a388c3730e21 0x4cc0f24717841a 0x80431a47198426 0xedc24986a88c6b) (w 0xd760de835c8d53 0x193238dc6bd03b9 0x85c2fa464d84d2 0xf7c0e0829a8e3b))) (q (q (w 0x1c860d582968e3f 0xed2391c00f02bd 0x7a2392c37b04b2 0xbf437441e986f6) (w 0x1c9e03e828c8dd3 0xe22389c3730e25 0xf941c44729841a 0xc3c158472b8412)) (q (w 0x1cbe112862a8e5b 0x1a361bd80330d19 0x1bf2398c1cf040a 0x27c14c46fd86f2) (w 0xa1414d473387c6 0xa6e13f8294850b 0x18c2322c2790c89 0xdb41d7463187c6)))) (q (q (q (w 0xdec0c2818903ca 0x1cde04582868e6b 0x1ce61f282ff0721 0xa3239dc20d0719) (w 0x5540ff473d84d6 0x1d0616d83868e7f 0xcaa3a1c1bd02dd 0xf141c6432b8182)) (q (w 0x8741c6474586e2 0x8cc1ea474786ea 0x37c1b343d5854e 0x13261b884c88e93) (w 0x79224cc499070d 0x17923a5c25106f6 0x3ba3a6c2510792 0x1a2a3a7c0350706))) (q (q (w 0xb9c264475185fe 0x1c2611287088ea7 0xcc23aac38101dd 0x84434a43318506) (w 0xdc41c7475785e2 0x85610a86048eb3 0xaec15f80c10151 0x9401783f28c0b)) (q (w 0xfde11d83f68eb7 0x191612581d30c89 0x1d7616a82dd0b71 0x13e00d821b009d) (w 0x1d7e0da807b0521 0x113a3b0c2e50585 0x88c379444f838e 0x187630e81f28ec7)))))) (q (q (q (q (q (w 0xed618280fb0769 0xbfc3b2c3cd0715 0x1bce10486f28ecf 0x1da61ca82690775) (w 0xb0c16081a702a5 0x1cf603c873c8ed7 0xe423b6c13f0ec1 0x884313476f843e)) (q (w 0x6460c883148c4f 0xa7a34bc2210d2d 0x5ec12341a18342 0x1dce17f86868ee3) (w 0x1b5a300c3830c01 0xdfc38c46d7859a 0x61e0c387348e33 0x10b2318c37d0c61))) (q (q (w 0xb2c262424d849a 0xf1e1e385f8885b 0x1272225c2690895 0x8e40b8449d8486) (w 0xdc31d44c5846a 0x1d240ee45f986f6 0x11a41b483c28c77 0x6440324369892a)) (q (w 0x7621e1c3b30323 0x12560e381290cc2 0x1322330c3c90cb5 0x6341d9473585fe) (w 0x7743ad84c48e93 0x7340fa477587fe 0xbfc1c541cd8286 0x1de617c80ac8eef)))) (q (q (q (w 0xa8415dc1430575 0x5740e284a28ef7 0x111c25a83b703e2 0x84c14a44a3897e) (w 0xfc29a477d837a 0x50c0fa477f8a12 0x9b413585a28f03 0x14ac13485368b47)) (q (w 0x68414c452b8b46 0x14de1e2865a8343 0x8ec14585fd0b9d 0x2f406083488b47) (w 0xd26100874a817b 0xe5e1cb826f0775 0x9be137827308a1 0x5ee148817b0519))) (q (q (w 0xe3a139c3d90c05 0xeee2e085b305f2 0x17f638380410a0d 0x17f42cf87110b35) (w 0x79409182ad0776 0x16722cdc37b06be 0x166c0e7859f0e0e 0xd6e17f835a8b37)) (q (w 0x81628382050b3d 0x814101821d09f9 0x14243a885c2840b 0x8cc102859b0b8e) (w 0x7743ab86dc8b37 0x17f62d085950b86 0xeec2c881290559 0xeee1af837106b6))))) (q (q (q (q (w 0x16722fec5fd0a11 0xd6c1dd85050422 0x2c21ddc1590bfa 0x5c09485b505ea) (w 0x141c2e084ed03ba 0x172c2cd83bb0b26 0x32405b81b90652 0xc342288459093e)) (q (w 0x6ac1a181970836 0xc6c146829102f6 0xa3a0dcc0bf018a 0xd0c190841f098a) (w 0x16c21ddc0bf0196 0x16f222cc2ed05f2 0x127e1c783710582 0x6c428e823f051d))) (q (q (w 0x6e408d423f8e62 0x1234231847f0862 0x109c2148425076e 0xf042e9807d0846) (w 0xefc1cc82650b9a 0x1c2c2de41b984da 0x49c15344238b86 0xcfc22c858108a2)) (q (w 0xd7c132870b0642 0xf0405f83bf0732 0xc0c17682c904da 0x162c10884fa867f) (w 0x16541ec8590884b 0x10a61c88653084f 0x16e2246c0c50159 0x16722c5c321064a)))) (q (q (q (w 0x16e42e5859b8082 0xedc19f85050b06 0x5ec23c84770bae 0xbb4181858b08a2) (w 0x2fc05b848d05fe 0xe6413283c10ba6 0x3cc07881b901ca 0x9b41df836300fa)) (q (w 0x167411f84508c07 0x16cc19385cb014a 0xedc28285830b72 0x162c21a847f085e) (w 0x1144184834a847f 0x11642c080a50366 0x163c11f86210646 0xbe418184230b16))) (q (q (w 0x174c16482ff05da 0xe6413285cd0782 0x3cc07881b901ca 0x117413683bf06c6) (w 0x1f4301811b0866 0x17bc0d983f8847f 0x1642211c621093e 0x1dda22cc505043a)) (q (w 0xdd410e850907b2 0x165421386708b1f 0x10a422c84278b1e 0xf0418d823f0846) (w 0x9b407880f30b9a 0x1a0a11fc60300fa 0x161c2fe815b82b6 0x7740ea8509044a)))))))) (q (q (q (q (q (q (q (w 0x160c0ad859c8847 0x132428282250422 0x3c41fc81dd0846 0x10c4308842f076e) (w 0x1d642e1415b8236 0x131409681de8847 0x16dc052841f08a2 0xc9c21183d90d2a)) (q (w 0x56c1c8849f064a 0x17341e0831b0ba6 0x18441df839904ca 0x4ba0adc11b0862) (w 0x11440038439014a 0x5ec0ee81b3089a 0x56c191832107f2 0xe6413283c10ba6))) (q (q (w 0x11fc2188611077e 0x1602003c11b086a 0x1aea097c6210366 0x4bc2dc85b3014a) (w 0x10d423f83f902f6 0xbb417c83030236 0x180c11f800705fe 0x3941cc82650782)) (q (w 0x1f407980f10372 0x1e13683bf06c6 0xa3c1a5817f08a1 0x16142da81b3014a) (w 0xc842dd82ef05ca 0x117416486210646 0x46c21a847f0866 0xa9c0bf828e825f)))) (q (q (q (w 0x29422881270362 0x16142da8325064e 0xbac18082f50b76 0x175c23f812f0b82) (w 0xb2408d8431086a 0x4be136875e814b 0x16c2c987310a3d 0x5fc0c0859f03be)) (q (w 0x175c1db82a70b96 0x11e423b840b0c22 0x1aec093812f0906 0xbd42dd85850b6a) (w 0x170406782eb0602 0xd7c13285d300fa 0xb242e685c70a0e 0xf0405f83f10842))) (q (q (w 0x16e13683bf0732 0x13b4067c0170155 0x2dc02d80cd024f 0x9941e080a5018a) (w 0x6e4072839906be 0x3cc00380f10a0e 0x1f41368363077e 0x7cc020859e80b7)) (q (w 0xedc283826d014b 0x16c246811b085e 0x1f407980f1000e 0x1a2003c26d0ba6) (w 0x14c034405980b2 0x1643b8802500b7 0x5c420c840908e6 0xa34148817b032e))))) (q (q (q (q (w 0x11fc217840d016f 0x29428340e5886a 0x3c42e9846b01e6 0x11ec05b40a584da) (w 0xf0403e80a50822 0xefc1cc82650b9a 0x2a2052c00704da 0x7c0058003082e)) (q (w 0x1a2005c06900da 0x674035401f803e 0x5c4204805a80d7 0x1064029806a816f) (w 0x1ae12384730802 0x4be1f6840300b5 0xc6c385833f093d 0x56e13685cd0782))) (q (q (w 0x2c3ba8147057d 0x123c209849308c6 0xaa40948491090e 0x16e42c585b30b06) (w 0xbfc17682f90606 0xbc05f826d0592 0x16e409f82c4828f 0x2da0bfc5cb0cbe)) (q (w 0x11dc148817b032e 0xb423883b70826 0x5fc2ce40b7804a 0x108c11282110b06) (w 0xfb4250417f8a0a 0x197c0cd81450652 0x65c26241818b96 0x103423b828d0522)))) (q (q (q (w 0x94016875b025e 0x104c036412f805e 0x6740cb82910906 0x60c23c419784da) (w 0x2e40bd81b1024a 0x2d421584c50176 0x16da05ac4050812 0xd6c28485a10eae)) (q (w 0x75c18681ab055a 0x175c23b828d0522 0x14c034840f081a 0x174c0c08197016a) (w 0xb405f80c50636 0xf0405b802f004a 0x32422840b584da 0x2e6148817b08ae))) (q (q (w 0xb7c15f800d00d9 0xca40ec800b025a 0x10f4224842b098a 0x1a402984050812) (w 0x11dc20986110926 0x1f405c848308f2 0x1324284400b817e 0x2c192849e801b)) (q (w 0xe141af812f041e 0x340178025005a 0xefc1cc80b702fe 0xf0418d807d04ca) (w 0x7cc13685cd0ba6 0x174c0a3817f016a 0x2dc1af85cd0636 0xf0413283bf0732)))))) (q (q (q (q (q (w 0x16a005c26d00fa 0x120c20e8413080e 0x9400583bb0196 0xe64132807d005a) (w 0x9b41e080bf077e 0xe1410284248017 0xedc0ad81f3001b 0xa4423c84770bae)) (q (w 0x174c03e83430196 0x16e2029c26d0782 0xbfc17683030d96 0x10a4213817e80b7) (w 0x16e0f7865f00b6 0xa340bd805900d5 0xedc2098477003e 0x166c282401f88e2))) (q (q (w 0x16c006842905fe 0x46c0058053003e 0x174c03e80f101ca 0x9942e683c10636) (w 0x1c13683bf0732 0x1e00380e3014a 0xb02005c2ed071d 0x314055400d85ca)) (q (w 0x1d7c0d984eb002e 0x136c23f826d0522 0x137421b82ff0236 0x126a00fc07d000e) (w 0x46c062801f019e 0x137421b830305fe 0x141200fc07d000e 0xc0c00f84f90cde)))) (q (q (q (w 0x136c23f826d05fe 0x2b403e800701e2 0x137421b811b018a 0xd5a00fc07d000e) (w 0x6c05540538672 0x16140da812680b3 0x141c14880c500b2 0x46c07980f1003e)) (q (w 0x137426d843708fe 0x1e03e826d000e 0x186a00fc3030e2d 0x9a426140598412) (w 0x6b40a0815c80b7 0x1ae0c5874880d3 0x29613382630899 0x2d6226843b0299))) (q (q (w 0x40c12283070755 0x2e61ca85de816f 0x1dba05dc1cf0e7d 0x73c1a440bf85ee) (w 0x3961b8863c8193 0xac2093c03f022d 0xc20b412d86fe 0x9a414540038c0a)) (q (w 0x110c0ae412f8366 0x19643564141854e 0xd9424b82ba828f 0xc74356814709b2) (w 0x4a40ee41478286 0x5ee11d84a482b7 0x5fe09482370391 0x7d20c0c3950d59))))) (q (q (q (q (w 0x5320c1c3f30296 0xfcc21f817102fe 0x5c601f852c829b 0xd120bfc03f0a51) (w 0xa8a0cbc1930336 0x14ea0cdc3f3029a 0xf5c142419d8226 0x6c6045850c835b)) (q (w 0x149a0b8c17109fd 0xfc29541b9807e 0x1e0432e41c98a16 0xfc2864005800a) (w 0x81636a83ac83bf 0x3bc025804d0531 0xfb2107c37d0792 0x7d401580230296))) (q (q (w 0x12741db81db089a 0x71c25b84b50c22 0xae2ed82048047 0x12da102c19d0a9d) (w 0xae18383870056 0x1d0a108c5f70f01 0x7d211fc01b0602 0x88400d816d027e)) (q (w 0x98e0148538848f 0x153a132c7550a89 0xa429242678226 0x148a142c11509e2) (w 0xfc292428d807e 0xeb2151c0f3051f 0x3dc27942a981fe 0x191a15fc205055b)))) (q (q (q (w 0xffc015817f0036 0xfc3aa877f0a5e 0x9ac0e382bf008e 0x12dc30886410042) (w 0xa1432042df870e 0x81413582df0546 0x81407b81ef0392 0xa1617282b48393)) (q (w 0xbbc28e80230b71 0x1a5c123816b012a 0x12d41db82210036 0x12dc30881d90246) (w 0x6642a1853d038e 0xffc15f81c9027e 0xe1c25b8611038e 0x7d432080210056))) (q (q (w 0xe1c0e384b5076e 0x8e320802104ca 0xfc0bf84a50a5d 0x77c0b880950d2e) (w 0x3b41c082ad008e 0x8a41d480fb0202 0x840e4802304e2 0xe1c25b85db0c82)) (q (w 0x3cc27a4023840a 0x8c102817181ee 0x157c23a865082ff 0x19e434b8247012a) (w 0x3cc15281c70ab2 0x7d43b6855c8333 0x162ad81c7000a 0xeb434b809508e9))))))) (q (q (q (q (q (q (w 0x14092817d0aa6 0x1564147827504e2 0x18440ec80230332 0x176c25a83b7038e) (w 0x19040108387096e 0x3cc0bf82050392 0x6c0b64005840a 0x142a640238442)) (q (w 0xbd418782b2800b 0x5b6110823e824b 0x19040bec02101dd 0x145a002c00506fa) (w 0xd72044c0890362 0x1429c417f8602 0x1a6a002c20501e6 0x42c07541998be6))) (q (q (w 0x3dc27741b186fa 0x8cc1e581990362 0x1411e823b04d6 0x77c12f877e8333) (w 0x8ec11e8199008e 0xaba0ccc00504d6 0xe0414241b1860e 0x6660cc85428393)) (q (w 0x8a627880f70a4d 0x8a211fc0f70a75 0x112114c113022a 0x19e0f7822900ce) (w 0xc1c2a386ef0a91 0x4a407d83e10f02 0xedc132853d01d2 0x12dc25a85d70bb6)))) (q (q (q (w 0xc404a8697070e 0x914033850f038e 0x112033c199000a 0x91e0f78229822a) (w 0x19c123820f0a99 0x98400282330332 0x3cc0ce40058a72 0xe040754005800a)) (q (w 0x16002854e80cf 0x1b0a0ccc66303b9 0x3d42794005800a 0xa440db84e4841f) (w 0x1692048c0710122 0x14ba123c5590eaa 0x151a132c52907fe 0xbbc16142718ec2))) (q (q (w 0xa16088852284eb 0xa8e29d800504ee 0x1b0a157c5e30a99 0x12e428742a38546) (w 0xafe1be80ea8567 0xa32151c2ad0545 0x1600282a304ee 0x177a151c03f0a5d)) (q (w 0x1b0a16fc2bb06be 0x1ae40064005800a 0x4942a6430d8ec2 0x105422641258a92) (w 0x1b842a540a98152 0xbb43b543218a72 0xc9610f838e8647 0x1ae416043278606))))) (q (q (q (q (w 0xca617682c30d66 0x153219fc21f0c1d 0x1f438243438df2 0x1401083208693) (w 0x193411e861286af 0x142a5423d838e 0xd76018832086b7 0x21c02dc23b00b5)) (q (w 0xc86002832086c7 0x4a418282b70a89 0x176c0ee83a70246 0x71c3c084690c22) (w 0xca419385470a7a 0xee41ca83630a86 0x3ec08584f30a9a 0xd741ab86df06ee))) (q (q (w 0x153a193c00506b6 0xd7419381ef0452 0x1b143534229800a 0x3bc093803a864f) (w 0xd6c1bb811903aa 0x1dda194c3b90452 0x1343a2435787ca 0x153c075803b021e)) (q (w 0xddc08c81d50642 0x8a6194822906b6 0xddc190c6e50a75 0xca6114805706b6) (w 0xec08f804d0719 0x75429d80ef01d6 0x8a4194835b06ee 0xbb41c5404d8a72)))) (q (q (q (w 0xca62f486be8453 0xffa1a4c26b0691 0x1bf2108c1c70422 0xbd4158435d87be) (w 0x5d4143430f861e 0x6f414a813d034a 0xd8e1ef816d0046 0x5b41b182550279)) (q (w 0x9562f380b882db 0x62414f87370529 0x12141d7817302ea 0xd96332813686c7) (w 0x1dec0ae831b06a9 0x195c2ef43558286 0xf1433543858f02 0xe6635e81d8871b))) (q (q (w 0xe64231835f0d3d 0x7621d3c30703b2 0xabc29d41d987aa 0xd541828398855f) (w 0x116c24981290542 0x71c1ff8461088a 0xcce199866086ab 0x50c36e8723015d)) (q (w 0x161c3c0846d088a 0x8943074399838e 0x11a4308863a844b 0x4a40e38781089e) (w 0x37c15543a98542 0x18442eb836703ba 0xaae1d4804c81bf 0x65c0a280250335)))))) (q (q (q (q (q (w 0x11740fa81dd054e 0x133c1db845f0916 0xea405384c7099a 0x90c09486b50d7e) (w 0x29e0e383070d46 0x7d40cb81450299 0xedc23184ab0f02 0xbc243848f0bae)) (q (w 0xd7c38d82a7004a 0x4a43518243014e 0xaa2053c307038e 0x12ec122846309a2) (w 0xfc36d8532828b 0x9920a6c5c5038e 0xa240448699007e 0x66c353854e8337))) (q (q (w 0x8407181b103ae 0x179c0e38307028a 0x1334245845f098e 0x142071c0ff0d7e) (w 0x2d406d80f90002 0x32c063831d04de 0x10140d5834b068a 0x65c130842b052e)) (q (w 0x2240e381f50b9e 0x51407f82890d6e 0x4a42a781c7009a 0x19ec0ee8233046e) (w 0xc1c11180e30902 0x179c1db84d3038e 0x1174266845f098e 0x13407f86bf099e)))) (q (q (q (w 0xe542a74001829a 0x3c427940018002 0x142044c04d00a3 0x1341f283cf0002) (w 0x14d4360832680a3 0x2d62e481ef007e 0x11a42e7803f0d81 0x71c0f781290e1a)) (q (w 0x32e00d80ae818f 0xd7c06385870606 0x55a05ac04d016a 0x3c428440c7833e) (w 0x14402680b501b7 0xe12028c35b079e 0x3c402640b5872a 0x146028854481c7))) (q (q (w 0x16ac19180b50a05 0xbe41c781ef0a0a 0xe3c11180e306e6 0xbe41448005038e) (w 0x38c28540b586e6 0xdcc17c838f0446 0xdcc17c8325016a 0xd6c1f283cf00a2)) (q (w 0xbe41118694816b 0x1341ad80b501b6 0x12242e7405180a2 0x2d611d82690cda) (w 0x8ec0e383490a45 0x146028803f0a86 0x2d206dc26b0e4d 0x14404440b581fe))))) (q (q (q (q (w 0x30e061845080a3 0x1102028c0510a99 0x6cc0a184ad07fa 0x17642e740f9838e) (w 0xfb426280a500d2 0x8e4012802f0eb6 0x6cc0a18198804b 0x14c2017c1c70252)) (q (w 0x1cbc01f80698646 0xfa429d40a586e6 0x536028853a828b 0x150c028814506b5) (w 0x51609483a680a3 0x55e0d986930b95 0x13ca0cbc3e70a91 0x1a6429e4199807e))) (q (q (w 0x1da419e83a48337 0x136c0cd850b072a 0x11bc03881b30bb6 0x1c142d1802108d2) (w 0x66429586af0b9e 0x66e11d81c703de 0xe543b4833d0cf5 0x65a0cfc23b038e)) (q (w 0xd6c0a683d10336 0x67c145419780a2 0x116c30885e708f2 0x66e11d81c703b6) (w 0x18320cbc1970a99 0x51c0a185cb06be 0x66a0cfc31d04d2 0x1cf42a484b304d2)))) (q (q (q (w 0x8ec0ed861108f2 0x15340cdc029038e 0xd6c0a683e7032e 0xa9a028c04d00a2) (w 0xea4108814d8746 0x11a42eb82a10252 0xd220cbc1c70f02 0xd620d8c23b038e)) (q (w 0x1da41d2828b0636 0x14ea0fac39504d2 0x88c279804d01e2 0x15ba11bc35b0e72) (w 0xbe41f74243832e 0x1514000808884cb 0x401f84f68003 0x51c176856e8113))) (q (q (w 0xe5411182770722 0x13dc29385710aca 0x8dc04480010aee 0x1441ad8265067e) (w 0x141405384f88003 0x151a044c04d01fe 0xbb429e804d032e 0x151404482230722)) (q (w 0x1441ad8265067e 0xa8437183688113 0xc1c1c882ed0ade 0x15b433982230ec6) (w 0x22427b85710aca 0x71c19f82650002 0x611b835b00a2 0xd6c00083430a11))))))))) (q (q (q (q (q (q (q (q (w 0x22602680f10003 0x1c6c15083230add 0x15c42b68673060e 0x7bc132833f0112) (w 0x8dc1ad8051038e 0x22602680010052 0x404480f10ae9 0xaac2d34001809a)) (q (w 0x2260268395016a 0x16bc2df823b06a9 0x11e406d40898112 0x169c298823b07ee) (w 0x175c0a680de814f 0x29c1aa82a106d2 0x1c541918089007e 0x71c0f781590252))) (q (q (w 0x1ddc17f804d01fe 0x14a2044c35b00a2 0x7bc38a803f0692 0x29e11d82ff038e) (w 0x142c08a834909e1 0x8ec0538225016a 0x140e380890b56 0xd6c17f8391009a)) (q (w 0x50c30b408980a2 0xc8c01f85b10a5e 0x140411d82250afe 0x71c0f780890b4a) (w 0x226028835b04ca 0x16e4053c23b0289 0x65c02640db8b4e 0x36e0e380db01bf)))) (q (q (q (w 0x2d429481150b11 0xc8c06d857d0362 0x2241ad804d03de 0x13c408a850a81b7) (w 0x8942d581b1016a 0x1406d81590c1e 0x2d61ad8051009a 0x16c40ab826b0545)) (q (w 0x8ec112857f0646 0x2d42d285010b66 0x9940e381ef0112 0x90a044c05106b6) (w 0x15b411285650646 0x1340f7808909ee 0x1441ad82650002 0x1c5417f85708113))) (q (q (w 0x15ac0f78159005e 0x19ec321828a805f 0x71c1ca82690ed2 0x9ac29340b58476) (w 0x36e2bb81150d5e 0xe5405a86910ae1 0xbc2b2830301b6 0x179c132856d008e)) (q (w 0x1344308847908b6 0x15ac11d81db08c6 0x5a4057402f838e 0xbb419183910586) (w 0xa4071802f0ade 0x14402681ef0112 0xe62017c00106b6 0x89419185bd05fe))))) (q (q (q (q (w 0x1441ad826503de 0x3e42e14089805e 0xc8c2db85bd0112 0x42d681ef04ca) (w 0xd6c28482250b0e 0x15d4078802f00a2 0x14f2000c04d005e 0x151a017c5ab0c1e)) (q (w 0x5640cb80898646 0x13400281ef005e 0x16fa017c35b00a2 0x16e406981f50226) (w 0x402881ef0646 0x116c2f3815906b6 0x118c268861108f2 0xbc053823b07fe))) (q (q (w 0x14f2017c0df038e 0x14401784f3044a 0x7bc044402f86b6 0x29a05ac159014f) (w 0x1341ad8159032e 0x36e06980ac814f 0x5a405840df85fe 0x37c00040b18586)) (q (w 0x29c29e40e386b6 0x29c19f8542814f 0x2053c35b00a2 0x13401780a70336) (w 0x9942a2400181c6 0x1441ad8001005f 0x179c16f40018a9a 0x15ca028c31d0926)))) (q (q (q (w 0x240ae40a781e2 0x150a004c02502c6 0x961ad800107b6 0xd6c13483c50a9d) (w 0x13ca071c0250002 0x67c03440f98e5e 0x664278872f0a52 0x15241b881c703de)) (q (w 0xd6c00083d9004a 0x13401280e1000e 0x4bc0eb800880d3 0x24434c85650366) (w 0x1a427b85710a26 0x11b41db844508ee 0xd6c1ec83dd0b9e 0x8407180250002))) (q (q (w 0x1522004c04d005a 0x41ad806987b2 0x4a4052852e8123 0x71c0f78529033e) (w 0x6bc06140a5807e 0x17fc07e806d0782 0x1e03e80070896 0xdc4279872f0149)) (q (w 0x41ad8091000e 0x9435782350472 0x11bc26d84710826 0x173c234861103ba) (w 0x2402681c701c6 0x41ad83dd0a76 0xd6c00083c50a9e 0x14ea003c04d01e2)))))) (q (q (q (q (q (w 0xd6c003800107ba 0x150c111829c800f 0x9639a85488013 0xe4c30885d703b1) (w 0x71c3c083a908d2 0xdc401782a10252 0xd6c036c04d016a 0x14f2048c0070002)) (q (w 0x30e1c580a58606 0x1c000835b06e2 0x1c03640018122 0x1b600383710186) (w 0x19fa048c30f0a91 0x1b629d806d0592 0x1b42a540c386b6 0x3861bc872c80db))) (q (q (w 0x14f2071c2c9015d 0x13cc07180fd8036 0x3f405740e38186 0xc3a097c4f301fb) (w 0xb2406d414586f2 0x30c07182dd0a92 0xc342a240c380da 0xcec16882d70a8e)) (q (w 0x53607a853881c7 0xafc036c0c300da 0x16cc16885b08187 0x1b408380c282af) (w 0x15141b2812480db 0x1b429d40c38742 0x49617082b080db 0x58e1d781890909)))) (q (q (q (w 0x2ea0c4c2d10da5 0xbbc06540bb8406 0x2c617780b0832f 0x51a016c02d016d) (w 0x8840b640b785a6 0x5b61ed86b0828f 0x1dea048c3790121 0xb5c0154199859e)) (q (w 0x66e11e85148057 0x67e2d3823d0a35 0x20d7c2fd0d1d 0x3c403641b18592) (w 0xdc41ed838a83af 0x75e0eb853883b3 0x14f407cc37101f1 0x16ac1c741d783ae))) (q (q (w 0x6c41c6854e83bb 0xf041a0804c83eb 0x11bc23b84db0522 0x9a406e85cf076e) (w 0x150c0368087004a 0x960d881d903ea 0x7662c4872f0a15 0x3e427c825f0335)) (q (w 0xdc401281dd03b2 0x75c03681b1071a 0xb64034838a804b 0x30a034c1b106e2) (w 0x66e0ea81590362 0x1a40cd82d30169 0x1d4c2af40698002 0x1a401240b58aba))))) (q (q (q (q (w 0x1a613b8636804b 0x66e1ce824b06c5 0x5f2012c0250a95 0x98c07c41b186e2) (w 0xdc430440f9804a 0x76607c853c83af 0x151c07c81ef0645 0xb4c16780c283bb)) (q (w 0x76407c81d503ba 0x92061c0010592 0x962a580c30362 0x30e0b28185026d) (w 0x1b407cc0f30a71 0x188c2d34165804a 0x76613487028363 0x15120eec6ef0a9d))) (q (q (w 0x7740fac547059a 0x1404166850283bb 0x940ee80048407 0xf0418d82c083bb) (w 0x9a40f9846f09b6 0x9400282c9038e 0x14620f9c1dd0a86 0x80c12f819f059a)) (q (w 0x6c4036823d01ee 0xdf40be8025000a 0x2440f981dd02ca 0xab4036417d8676) (w 0xb6c29e419f804a 0x51e01f8545028e 0x6c616d82cd0b01 0x6c42bf82d50b61)))) (q (q (q (w 0xee40a3819e8363 0x140ea81ef03ba 0x153a0a3c17d004a 0xb6c07e417d865a) (w 0x51a0cfc2c90a8a 0x55a0a3c33b0122 0x3dc31c415788aa 0x94002814700da)) (q (w 0x940cf800483bb 0xb5c2a241dd83ba 0x59c3b041f38a92 0x72433280af026e) (w 0x9400282c903aa 0xad20b2c1dd02ca 0x6c2c1416786f2 0x6c28141c98a0a))) (q (q (w 0x3dc0e482d10b02 0x1d74164806d015e 0x5940128147000a 0x160c1688580804b) (w 0x51e171865480db 0xedc2f3831b0c39 0xa4409f8477058a 0x158c0d982690d0a)) (q (w 0xbb41c780e50bda 0x21c0788561016a 0x9431682b90a76 0x1564078856a816b) (w 0xf6c11440b5816a 0x594053856082cb 0x29e05a80250c5a 0x18b42a583dd0451))))))) (q (q (q (q (q (q (w 0x1542053c0a7004a 0x29e053817101ea 0x179c13485d303b1 0x5960c28138816b) (w 0x29c0e4c1110089 0xb1a053c4f303de 0xe7414381a9034a 0x4fc18d861e834b)) (q (w 0x1c7a0d4c761001a 0x3d42a541d98132 0x8860e2864e83bb 0x58a111c0f30a95) (w 0x1ccc14f81a5061a 0xdec025853b07c6 0x69601f821704a2 0xc340f683e30a75))) (q (q (w 0x7bc10b8223034a 0x69629c8543014e 0x68412681bb02f1 0x85c1288627053e) (w 0x3cc29d41bb87be 0x29c2a581bb013e 0x69629c8543034a 0xdec0d2821d0015)) (q (w 0x9429f41a5814e 0x2ca111c1a503db 0x7441b740b38036 0x874383422982f2) (w 0x12140c681e6843b 0x79e1cd837b0bca 0x13e211ac09f0375 0x1bea11bc5030332)))) (q (q (q (w 0x8e610b80350272 0x175211ec3310a9d 0x79a121c217013e 0x97e1288217006a) (w 0x85c399827b02f1 0x98e3a6831304a2 0x74438e868d0219 0x85c1bd82510bf6)) (q (w 0x66c0c3817884df 0xdec10b809f053e 0x27c0d0418784a2 0x1c74086419b842e) (w 0xa5404a81a30bc2 0x68e14182170342 0xdec121826302c5 0x1b2131c39b04a2))) (q (q (w 0x12c14f406d8eba 0xe6c0b1821703ce 0x61a025c25106f6 0x4320c3c2510336) (w 0x9441bd85fb00c2 0x436141833280c3 0x2de05b83610dfd 0x135a075c0eb0a71)) (q (w 0xdb434681eb0436 0x24c0c880650e4a 0x42412c837b0066 0xc7c0a485ea8323) (w 0x2ce059853c8293 0x138c055c0d10155 0x152429e81b70036 0x7ae3a78538836f))))) (q (q (q (q (w 0x96419d80b5078d 0x6a428d427b8a26 0x144c0898521016e 0x1d8408885308353) (w 0x6c17d816e8507 0x138a0b7c1330436 0x6d4067c0d3019e 0x11fc148853b0a92)) (q (w 0x6d61c3863f097e 0x14e4143c03501dd 0x6d60da80f306f6 0x6d403d80cf0a75) (w 0x1d40c8850e853b 0x6460da829d0a76 0x149c05a81150a9d 0xa140c88387096a))) (q (q (w 0x5c05540b58322 0xa3a00bc11109c2 0x20c07981df0bf2 0x6d405a807d0107) (w 0x2ac31f80908157 0x157c3178754816b 0xe84067827a8323 0x12d403d8075054a)) (q (w 0x2ac05a807d070e 0x9c203dc549004a 0xcc251813f0286 0x1ec0d981a904b2) (w 0xe1c25a83b70bce 0x2d41bd807d00ea 0x20400b407b8156 0x4fc0a18282802f)))) (q (q (q (w 0x5c0d480330946 0x2440d9828b0466 0xedc2f3847f0372 0xdec1c384b5097e) (w 0x20c03d80ab016a 0x6da00bc0b500f6 0x11fc14880170166 0x1ee29d8387097e)) (q (w 0x17d2040c0170a79 0x20410d80f90442 0x148a03dc6f100f6 0xcc01f850f00ea) (w 0x1ec29e8071009e 0x3043764017802e 0xce0cc86d90836 0x9ac027c1150a45))) (q (q (w 0x5c134854f002e 0x14e407a801789e6 0x1d41d082ae80eb 0x195200bc01701ee) (w 0x1b1c076407585f6 0x140c168850480f7 0x5bc063816a8103 0x6e099821b0036)) (q (w 0xb240ab806d0102 0x5140fa80168103 0x67c15780a68107 0x24404180170742) (w 0x67c15640838676 0xcec0488083002e 0x1b409981668107 0x20c00b82c902ae)))))) (q (q (q (q (q (w 0x20c0f9801680db 0x69c0a38152802f 0x1b400b800d0ec2 0x9dc340400d83de) (w 0x5e2f383b70d4e 0x172c09181c50e95 0xa640d5826102ba 0x94404f8217053e)) (q (w 0x18414f406d8286 0xf240f3825f02c6 0x186128837b0736 0x150a041c5970a15) (w 0x8d429d4091801a 0x61a055c09109e6 0x9441f1819b04c6 0x2ac04881ef0a76))) (q (q (w 0x2ce24c82368157 0x14e2055c0ab09e5 0x2ac07a80b58b1a 0x2a2055c53b06f6) (w 0x2a61a280bd0612 0x153c1cd82570451 0x2f61ef837b047a 0x3063be86f50045)) (q (w 0xc4401182390aa5 0xe4c0f886f7027e 0x5c35385d301e6 0xedc128837b04ee) (w 0x2ac29184b50bce 0x5e1c381bb0116 0x8e1ef82510181 0x24405e801709e5)))) (q (q (q (w 0x85c030854e802f 0x5c04880ab0232 0x1a42a4406189e6 0xe1c25a828d0bce) (w 0x46c1da8188817b 0x1c404684df019a 0x18dc1c98261052e 0x13c405481ab0bbe)) (q (w 0xaf403483970296 0x179c22e842d0292 0x12d425e84370926 0x9441bd83870982) (w 0xc740598213063a 0x18405e85010a0a 0x5e04880ab002e 0x55c0d880230405))) (q (q (w 0x5e0f78091002e 0xa011c0130255 0x5a001c143039a 0x6a00bc0ab01ee) (w 0x9bc0bc401b85f6 0xdec2fd83c90346 0x1863a6831304a2 0x1aa2034c0f30409)) (q (w 0x50c0a285a9063a 0xe1c25a800d0afa 0x340f784ff0036 0x1b2054c069002e) (w 0x1b62b8858307c6 0xef41af82bb0a79 0x179c223806d063a 0x12d425f83b70926))))) (q (q (q (q (w 0x5140f7801b070e 0x1a405484f3002e 0x514040406981e6 0x156401a824680db) (w 0x1b403482a509fe 0xd60f7800d002e 0x2dc13087330a75 0x94410285490a7a)) (q (w 0x6c01a8217028a 0x158a040c1ef002e 0x20e1bd808301de 0x2a62a9862901dd) (w 0x2a40c880510e1d 0x20408c80610106 0x1a41bd80250036 0xd40a281ef00da))) (q (q (w 0x14ea00bc4f3002e 0x3d400dc37b016a 0x151c00b80f7002e 0xd61e4804a802f) (w 0x43412b824d02f1 0x85c00b80350792 0x29c00682230122 0x5f401a404b802e)) (q (w 0x88c04880170772 0x29c006804b05de 0xdec1434035802e 0xd627980350097) (w 0x14ea00dc0dd0035 0x3dc01a40518b1a 0x1840d240358156 0xd400b800d014e)))) (q (q (q (w 0x5c00681a50226 0xab400d800d8122 0xa006c00d0096 0xfd2001c3b70926) (w 0x96a00bc2d90252 0x81c0ff401b845e 0x54413a403584fe 0x56c2bd85108097)) (q (w 0x65430540618252 0x7ec0a940698dd6 0x1b616082c3065e 0x5d40bb824d0385) (w 0x6f438c81628103 0x744125839d0102 0x20e2c9862d0103 0x942cf806f0c89))) (q (q (w 0xa6404682950106 0xd441c840838496 0xebc0ba81770386 0x2461ce824b06e2) (w 0xdc40de80bf02c5 0xe741258091014f 0x23414a80830123 0x159a041c24b0532)) (q (w 0x9400684fb01ee 0x2061bd8080811b 0x15a4054c0f709f9 0x92c03782988157) (w 0x1bc32280aa80df 0x23c0458083011a 0x5c2037c24b0532 0x6fc051839d0762)))))))) (q (q (q (q (q (q (q (w 0x92c14c8119052a 0x154322408380de 0x254059c06f0117 0x150404ac24b0532) (w 0x1662041c0250106 0x92c14c8289012a 0x2d607a8556812b 0xe742b484fd0c66)) (q (w 0x14ea05ec0250496 0x2f432280550136 0x1bc14c8083012a 0x1502041c24b004a) (w 0x2f601280958082 0xd340ff82c102a9 0x191402f83b306a2 0xa5414c817703a6))) (q (q (w 0x94055405f8496 0xa64051805f0157 0x70405e808300de 0x13ca051c24b052a) (w 0x26c05940bf817a 0x2fc05a824b0532 0x92c1ce80a30c66 0x22c05540a3804a)) (q (w 0x28c0e180a10132 0x5d40bb8083017a 0x1bc1258299052a 0x26402f81c28107) (w 0xa640ba81770166 0x24202fc24b052a 0x99418a408b8382 0x167c1b883af0116)))) (q (q (q (w 0xa541ce817500be 0x22e04180250496 0xe7404580a70a95 0x20e041824b052a) (w 0x274045c0810a7d 0x20c12582950532 0x159c27385548123 0x12407b80f50042)) (q (w 0x114c1c384c107f6 0x13a42bc835d002a 0x5dc04081c309f6 0x206125839d02ea) (w 0x2662b3800d0ad1 0x7440f4805d0461 0x13ea02ec24b073a 0x28404c805d01ee))) (q (q (w 0x1c403780910102 0x17c1258299052a 0xe40f4405f8106 0xd4417c81628073) (w 0x164c1d782950712 0xe7402f862d00ba 0x20c037824b0532 0x17e07a855480bb)) (q (w 0x18cc02f406f89f6 0x1740df808a80bf 0x176041824b052a 0x1ba038c0b509f9) (w 0x232037c071001a 0xe74125806f0c62 0x1bc31880990152 0x159a037c24b073a))))) (q (q (q (q (w 0x80427d80f700be 0x174125839d00de 0x17c10b853e80bf 0x942a0405f80ba) (w 0x7202fc04300be 0x4241e1806503b2 0xf402f837900aa 0x18cc0ba854b06de)) (q (w 0x74c322839d0496 0x174100820b0412 0x15200ec3e304f2 0x191400e808f0136) (w 0x141c0b684fa803b 0x15600681ec807b 0x72202ec01d0a81 0xf200ec01d008e))) (q (q (w 0x9400e854b0df2 0x3429f401d80ba 0x7602e8025003a 0x14fc006816d0a95) (w 0x1760a781fe807b 0xe60e782010071 0x26c03581a102f1 0x32401c82510212)) (q (w 0xf8c2a0853f0402 0x7601e801d0bc6 0x14e201cc1290a21 0x4641d082af03ba) (w 0x942a084f300b2 0x81c02e401d803a 0x7b42a0403d84fa 0x17e00e804100bb)))) (q (q (q (w 0x17c2a5800d0129 0x172a00ec01d0df2 0x17e0e3803908ce 0x1ae1c180370c69) (w 0x90429f86010a1d 0x2da037c2330476 0x50c344407184d2 0x5cc0c280528103)) (q (w 0x20e30c854080a7 0x1660b6805900b9 0x14e202ec2f107dd 0x84014808b81de) (w 0x2461e681ae811b 0x26629e82fd01f9 0x276012821d0a7d 0x14f429f82cf0001))) (q (q (w 0x49c1e680910e8e 0x262048c0410a82 0xb04197815302b2 0x2442a382e70586) (w 0x4da048c54b0082 0xac40c687090d16 0x15141b982f1056a 0x49a048c54b0122)) (q (w 0xb4c00040998772 0x1d1c29f82250a7a 0x14f418180fc8147 0x150c03e826b0102) (w 0xfc29180a3079e 0x150429d80990a9e 0x2442a4854b0082 0xbb4065408189e6)))))) (q (q (q (q (q (w 0x10404085470646 0xdba040c4f30a96 0x1daa048c1cf06f6 0x7aa04cc5470082) (w 0x1429f80a381e6 0xb2429d8541014f 0xe6c04840998132 0x26602080988123)) (q (w 0x2a617780a70105 0x14ec05482c90195 0xb1a04cc0990a8e 0x1429f40a982a2) (w 0x3f417d819f0157 0x28e29d81590146 0x28c29e82d5014d 0x20427980990a76))) (q (q (w 0xb5432a853c8103 0x20404a40998592 0x4a42a2408189e6 0xae404c81f4812b) (w 0x150c03885488133 0x13cc368812f01b6 0xc0c09740a38102 0x125401740a782b2)) (q (w 0x8ec16981b307a2 0x150c00785490a9e 0x1b4405780db0146 0x942a6808109e6) (w 0x22017c0a70a7a 0x50413081ab0366 0xa84183812900be 0xbfc00385450a92)))) (q (q (q (w 0x50c01782c905f2 0x153427980a70a7a 0xb540974009804a 0x14f2017c0050592) (w 0x2429f405f814e 0x15041f4809f0d62 0x2627980810082 0x14fc108823b0a99)) (q (w 0x1743a38545013a 0x150c038854907ce 0x20402085410012 0x44c2a7805f09e6) (w 0x1adc29140098102 0xe1c25a85e70222 0xbc2a6853f0132 0x1504004854b00aa))) (q (q (w 0x13cc089854f0082 0x3ec25740098102 0x3bc075802103b6 0xdf4075402f8a72) (w 0x3aa02ec539020e 0x20202fc0fb01fe 0x26608c807181ee 0x27604c82f90a95)) (q (w 0x28e15886a1062d 0x9a4135804f0a9d 0x8cc0468614809f 0x2742a284850252) (w 0x1b9c29f817301ca 0x153c1cd83c50122 0x20404381b30676 0x150413083710232))))) (q (q (q (q (w 0x27604c854b009e 0x9b4053c0430a45 0x2760278541013a 0xdba059c2ed0581) (w 0x2d61cd81d703f2 0x2cc17682c30d72 0xcec0278541013a 0x13e04c854b06e2)) (q (w 0x1dac16180b50a9d 0x2cc18d82ed0782 0xffa04ec37102b2 0xadc1d785450466) (w 0xd140b98305026e 0x56419d831b066a 0x2d629f854705a6 0x24405a81fd0a6d))) (q (q (w 0xdbc0e285cb0a82 0x18dc2a7839b078a 0x179c22e809d0a8e 0x11dc23e8611076e) (w 0xdc4027829108f2 0x46404080870366 0x1512027c0990a96 0x31429f8779002e)) (q (w 0x3bc08d810f006e 0x14e41bb805f01d6 0x120c23c843701e2 0x152c08c8081010e) (w 0x5e027854d0132 0x202048c6c701dd 0x2d608c809d81e2 0x90405a80910a71)))) (q (q (q (w 0xa4c11d853f06ea 0x4640408087002e 0x2642a5804f0a9a 0x13e02084f2802f) (w 0x1542a0863f00f2 0x9b416e85f10a9a 0x444291819d0a9e 0x151a05ac0170a76)) (q (w 0xf0431b831b0166 0x1e414884770bce 0x9b40d9804109e6 0x444291819d0a9e) (w 0x2d42a580170a76 0x150405b80888083 0x9b405a854b0082 0x674088854f0a46))) (q (q (w 0x5e00b853b02b2 0x14e2020c2f90145 0x5dc1cf407b80f6 0x2260e780bb06de) (w 0x151a05ac3730081 0x2de2798009032e 0x3dc07a805d0a75 0x20a05dc00900bb)) (q (w 0x15405d854705de 0x2ee2a580170a7a 0xb8c0a380ab0105 0xe0417d80a28157) (w 0x2ec00b853d0676 0x2dc2a2854b029a 0x2da05ec0170a7a 0x5c29e854b01ee))))))) (q (q (q (q (q (w 0x14fc1c18320817f 0x176c334823b0482 0x14e42a78387096e 0xc1c05b80f50226) (w 0x2ec2a680bd05ae 0x14ec00b853d0a96 0xdcc05140b7817e 0x6406c40bb85ee)) (q (w 0x150200cc0af015a 0x195429f80250e52 0x2ec1838544817b 0x5c29e833b0a9a) (w 0x8640f640bf816e 0xdc439d83910a82 0x2f2060c3dd0606 0x151a05ec2f706e2))) (q (q (w 0x8641ba84a90016 0x1c056853f018a 0x2dc00b853d0606 0x429f400784d2) (w 0x2e10682190a82 0x8ec27186a50a9d 0x2fc06280d107a2 0x304056860f0a9a)) (q (w 0x2dc005853f0606 0x1502063c0170a7a 0x1a1c2a680bf000e 0x153c18180c10c1e) (w 0x2c06383750e02 0x1e00b853d016e 0x2dc00383030031 0x1e19d80170a7a)))) (q (q (q (w 0x46400382c90031 0x2e19d80170a7a 0x6605d83dd0179 0x1ae40b483d10721) (w 0x151c16082c3015e 0x14ec00c85450596 0x2dc00382c90016 0x1e19d80170a7a)) (q (w 0x1c2a183e9067d 0x1c35885428017 0xa40308546802f 0x7bc0e3804d0646) (w 0x6042a740198a7a 0x8cc14c826104fe 0x179c231809b03c2 0xb4243848f0a1e))) (q (q (w 0x151c01482a10072 0xe441bb82ed0a72 0x642a082090d56 0x1642a6830705b2) (w 0xfa400b853f0252 0x2c29e80070a86 0x1b4417685468017 0x150c00584f30012)) (q (w 0xe7a005c545000e 0x73c1b7808904f2 0x1c02c8542802f 0xcec00583730082) (w 0xb0c30386b88017 0x150c104833b0582 0xb0a00cc2ed000e 0xcec1e786b905da))))) (q (q (q (q (w 0xc8a016c0070a86 0xb601680190c1e 0x150c016821f0645 0x43a00cc019000e) (w 0x14e407580ef006e 0x6600c80b2805b 0xddc06e800b0059 0xe541948346806f)) (q (w 0x10618382cb063a 0x150c379804d0a81 0x292026c37701ba 0x133424580ad0072) (w 0xe5402086bf018a 0x14fc02f804d0a9e 0x14ec0038377006e 0x642a382cb0016))) (q (q (w 0x14ea00cc54d060e 0x6429c800b013a 0x3fc080807a8017 0x2d42a2401981f6) (w 0x150c02c833b0016 0x1742a5400b800e 0x464040800b006f 0x7ca01cc37d00a2)) (q (w 0xba020c2c90146 0x37419d80410c96 0x14fc122800b0a96 0xbe01c854d0a1e) (w 0x2a40a88035066d 0x152a01ac36b007a 0x39c2a2800b0056 0x14fc122802f0702)))) (q (q (q (w 0xae01c854d0a1e 0x47413c82490531 0x44c1b7839f023e 0xac1c181cf0402) (w 0xe408780070a86 0x151c12a854e8057 0x151405182e50226 0x176c25a80fb0d7e)) (q (w 0x1042a68387096e 0xe4087833b0706 0x99a017c00b0a96 0x43c2a6802f072a) (w 0xe04020402f8072 0xbc075403d83e6 0x374002853f0706 0x2c2a58039007a))) (q (q (w 0xe0c01d402f8676 0x11c06e80eb01d2 0xee01785410056 0x9140f080950a79) (w 0x14fc01080350702 0x1d3c074854701d6 0x184401d84f30012 0x1c2a18387096e)) (q (w 0xf42a6850f01ba 0x1504015833b0072 0xae005854b005e 0x2c017c0f70a95) (w 0xee040853b0073 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6980034645),(1,1022569908321504767206523715588),(2,66527433515093),(3,925793),(4,843800),(5,2039921),(6,139102516093015),(11,5152356036371959437411411155394760),(12,1098995415455899709),(13,9298167940976408625307),(14,16980385985),(15,136905573982409),(17,99135754586070623149301765),(18,16979255381),(21,12147982449),(22,1135041260811714612),(23,16643530777),(25,59485508672314747789346716269643661385),(26,9039985587036943474889),(27,16980574233),(28,7583834137),(29,1572977),(30,1135039059640393833),(37,15503909065),(39,1761304),(41,628946386445513125418585596080),(42,16979533911),(45,38388006895679902000087060),(46,16979533849),(51,15369470133),(52,886468435123296013549608493126),(53,8302025743299115393181),(54,1085495069049037000),(55,7932982756736263528541),(56,12885893185),(58,15369674953),(64,1572888),(65,127558852616278),(66,12986944728737324933137),(69,16375775284),(70,134146123046933),(72,134154714259484),(76,991297),(78,12885434421),(83,1761310),(85,1040457421493837928),(88,127008157278384),(92,1720444885033427047),(97,116562259927237),(107,9445818439364976574609),(109,16175136961),(111,16712081601),(112,139104396050661),(113,139646097825897),(117,16376102964),(146,1099010816069132517),(150,129757943210197),(151,15569846296),(162,16980517093),(178,125358352957637),(189,54708505568571484302647369),(191,9445818463006959935664),(193,123625283092460846325055492),(214,77077323026172059369865375),(216,1035953272043544681),(230,1540287703248609299),(238,16643432473),(251,12618144960200697258015),(263,10201538613),(266,1153058409375604949),(277,77379554463061318557016224),(287,12885893145),(289,77077323026174809155838105),(302,1135030266232471708),(306,17181909221),(307,1581182),(313,1139547611097530584),(322,1581086),(333,77380661308244735987212496),(345,47152793000981740894462012),(389,107599010100150317097787465),(405,13503584177088541343783),(427,136905574195425),(475,3383639),(507,15385147560759206117436),(509,3547417),(546,3481929),(547,3514697),(585,3383655),(598,99136086627470547662479430),(600,4686035998008270356512),(613,14020097521898996146236),(618,77380144857964063808397509),(744,114860497212369227316109380),(747,3416421),(749,3416445),(750,38388006895683750760775712),(755,3383679),(757,13208364209916567396422),(760,572025880273813598),(776,3416405),(786,136905372737737),(789,136905573990601),(803,13489995888),(804,77380587521269540660576461),(819,4686022487209388245024),(821,140754200363189),(826,633901471333153050184327495884),(827,604184865317975025431685537812),(830,38388006895682649101434911),(840,14020088513050473963612),(846,136904768684213),(848,134155989721293),(859,1720444885033213983),(868,4686036011203080937503),(870,106115020071060),(871,132506655170758),(875,13208413748962578186278),(884,9408961008055680172233),(905,140204444623077),(912,8302034753247350358097),(917,9187577559523157352663),(922,16980582641),(928,206716307021897),(946,1148554810553671912),(947,140204444647665),(949,127558852722888),(953,136905372655829),(955,140754200461553),(956,16711983280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1885734,get4 s1885734 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1885734 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xe042a784cb0a89 0x41406e80eb0226 0xe1c25b85db0056 0x2c2a580390a76) (w 0xe407d80668073 0x14f439084ac8083 0xb1c01a813f03f6 0x8cc130831b0a8e)) (q (w 0x1a442f883bd0172 0xe542ed85e7088e 0x153c25b84b5097e 0x14ec089809b070e) (w 0x1042a280f701d6 0x150c19d803901f6 0x14fc01580dd000e 0x3aa01ac00b0a96))) (q (q (w 0xd42a6837d0216 0x14f201ac02b01ba 0xb4416e85470096 0x1b3201cc00b0a96) (w 0xc627980810062 0xe401a825300d5 0xac01880070a86 0xc61c18090800f)) (q (w 0x15401e80050a7e 0xac02b80070a82 0x1e005854b0676 0xae00580e30a95) (w 0x13cc01f86c90a45 0x153c02a854d01ea 0x152c00385390056 0xae01d81130016)))) (q (q (q (w 0x3d4015804f0a81 0x2c2a580070a72 0x9fc10481fe800f 0x4c00880028017) (w 0x83417e82728007 0x4e13485dc8023 0x1ba2015c09701ad 0xfec0244035841a)) (q (w 0xee0c781368073 0x152201ec19300d1 0xe0c29c403f800e 0x6600c80ff0083) (w 0x12636b832b0bd5 0x191a025c23f0101 0x36c01f404d800e 0x1460c68052809f))) (q (q (w 0x14ea00bc375002d 0x141648053809e 0xb2402740558132 0x16626a867480af) (w 0x19aa00fc377003d 0xbc4395405f87ce 0x1a617e872a80c3 0x852035c0b100d9)) (q (w 0x18203dc2ff07ca 0x9b4333406186e6 0xdfc092407d80fa 0x2461ef86488113) (w 0x14f401f82fd009d 0xfc180804e812b 0x20e1748082812f 0x6c204cc0970a79))))) (q (q (q (q (w 0x9a407d85f100ce 0x1aa033c5390026 0x14e2035c2c1069e 0x5a402640a38cd6) (w 0xb9c1c882c300da 0xf9c29d404d807e 0xe3a036c03f009a 0xfc173837700d6)) (q (w 0x27429c406b809a 0xfc02683e700d6 0x6c031404d80da 0x18e312803e8037) (w 0x14e2035c1050a71 0xddc29c406d81da 0x2961c08538813b 0x14e2054c69d0a71))) (q (q (w 0x1bc29c40ad82f6 0xc6018853880df 0x14e200fc01f0a71 0xdd4034405f80be) (w 0x1a4038854a80d3 0x1a604b853b007e 0x1c61f580d302fd 0x6a012c0250a99)) (q (w 0x6e12e803b0316 0x192036c02100d9 0x176c2e8401b8036 0x1ac15940658c22) (w 0x151a02bc05701f6 0x2743bb40098012 0x2741ab803e812f 0x5cc0aa800a8163)))) (q (q (q (w 0x4ec09c8017039e 0x8fa005c04d00c2 0x1a409e818d00e2 0x7bc01f80830012) (w 0xa5413f8338802f 0xf9400882fd00b2 0x5cc0c580170a96 0x1a40f78083027a)) (q (w 0x4601f81bd040e 0x152c00bc0f700a5 0x4403082f300b3 0x7bc01f80830012) (w 0xfc03080588023 0x30c1a6808880c3 0x27c36782c10456 0x204004820b07d6))) (q (q (w 0xbd401f806109e6 0x17c42a74061807e 0xfac14a826104fe 0x1a61278201007e) (w 0x12a044c3d30535 0x2c2a582db00d2 0x4e42a2853d0742 0x4403081650276)) (q (w 0xa0408b400b807e 0x2c2a6801d0122 0x594100824f0112 0x44030813b0272) (w 0x1cd42a5400b807e 0x8fa025c00d0023 0x179c35b85230222 0x18616d8387096a)))))) (q (q (q (q (q (w 0x20400482eb01b5 0x152a030c06100d3 0x15342a2806100f6 0x4c409a853d0096) (w 0x12e01f800b0a82 0x14ec01f807b005d 0x23c0d6402f8102 0x153c0178243008a)) (q (w 0x2c0c581850096 0x4e417a804e808b 0x12e01f804502b2 0x14f403a831900e1) (w 0x74022803f0096 0x18c09b401d805e 0xfc17883730d42 0x7429f80550a96))) (q (q (w 0x4ea017c00b0a82 0x1542a5802f00c6 0x2c2a0801d0a7e 0xbf407880a28017) (w 0x14ec0268009007e 0x150200ec159012a 0x3c42588269003e 0xf342a6854f0476)) (q (w 0x14ec043801d07b2 0x150c02680950012 0x4ec0ac853f0016 0xc0400b401d807e) (w 0xfc0418009003f 0xbe00e854b0276 0x141648017025d 0x152c09d81590a7e)))) (q (q (q (w 0x1532002c02f003a 0xe7c1b7401d80ba 0x3d4020802d0226 0x4e40ba802f839e) (w 0x7400f83a1000a 0xfa022c541007e 0x1142a580050ee6 0x11601f80690a82)) (q (w 0x153a025c069007d 0xbac03f824100ce 0x3d400b80310226 0x12c0058543007e) (w 0x14022800d0a9a 0x8fc025803f003e 0x3c057400d8096 0x342a5803f05fe))) (q (q (w 0x138c23e8084801f 0x1440af80d5088a 0x48c29e81390286 0x151c01f82ff0096) (w 0x3c006854b009a 0x2c2a182690772 0x864315400f808a 0x141ba800f003f)) (q (w 0x153a007c00d0a96 0x152c1ba800f0ece 0x36002803f001a 0x151c167801f0a79) (w 0x342a2804d06ea 0x341648059000a 0x5c03440058096 0x3e164803f001b))))) (q (q (q (q (w 0x152c13283530ef1 0x14164812d001e 0x23433b4017807e 0xe5402683730012) (w 0x2c2a1853f0476 0xfc00280e10a9a 0x7c006854a803f 0x3601f82c9002e)) (q (w 0x153c00787130a95 0x36002803f001a 0x1417880f100a5 0x3e0268009007e) (w 0x22c1f381e30721 0xbc41b980e1005a 0x3e0078005007e 0x153c01a80010a81))) (q (q (w 0x3c29f801f026e 0xfc17883730d42 0x1b2000c00d000a 0xfdc0f0800f81f6) (w 0x2200bc23b0c22 0x7841828029024a 0x12dc3088065002e 0x153200bc23b070e)) (q (w 0x1401f801f828a 0x2ac01d801a806b 0x143c27980090126 0x40c01080290a76) (w 0xfdc0f080fb01fe 0xe1c05284b70c22 0xd41d0823b002e 0x150c091803f0a7e)))) (q (q (q (w 0x42a5800d0016 0x40ee4009800a 0x6e1208030802f 0x14ec18280190759) (w 0xdfc17a80db0562 0x2401f80170036 0x176c0058543000a 0xfc1c384b700d2)) (q (w 0x7c000854b001a 0x202000c005007e 0x153401f8011003a 0x1a406f8036800b) (w 0x162a68005007e 0xb2004c04700d1 0x16c012400b8082 0x4605282b4801b))) (q (q (w 0x12200bc00100dd 0x26429d4019859a 0x2401f401b81ee 0x4617a80108013) (w 0x14ea00ec009041d 0x2427980f101b6 0x742a5803f05fe 0x2a200fc0b1003b)) (q (w 0x89c00e803f05fe 0x7540f7800902b2 0x3c0094021803e 0x2743b2854f001a) (w 0xbf4002823b003a 0x14ec043803f0a7a 0x7c2a18021012a 0x25a006c00909e6))))))) (q (q (q (q (w 0x2a007c03f003a 0x3429f800f07ce 0x152c00283a1007e 0x1f4053400b803a) (w 0x14ec2a78017072a 0x1cac02f87650a86 0x27401f800505fe 0x152c0058541003a)) (q (w 0x794116802e8017 0x1040e7820106de 0x2c00283a10002 0x3600e800909e6) (w 0x9140f0803908c9 0x138c2878015004e 0x14ec00280a10136 0x3429f812901ee))) (q (q (w 0x2c00885450036 0x400e800909e6 0x15c2a7400f807e 0x14fc00781210226) (w 0x14ec1f580d3001a 0x13cc01f800501ee 0x36005801d0012 0x143c271806b0055)) (q (w 0x13cc01f807300ee 0x34053801d0012 0x13cc11f803f07d6 0x2a006c00b0012) (w 0x3e00484f301ee 0x4e00e804101d5 0x4c07d867d04cd 0x148c03c800f0a76)))) (q (q (q (w 0x7400b853f0086 0x13cc0068543000a 0x2b42a2400f8012 0xfc002801b0022) (w 0x7400484f30002 0x3c00685430016 0xfc175876b001b 0x72c0c184a6801f)) (q (w 0x50c24980330032 0xa12009c3b7039a 0x8c01e801303ee 0xc223830b02c2) (w 0x12fc2eb83b70926 0x1400384b7096a 0xa8407b853b05b6 0x3c2a381430a8a))) (q (w 0x24279801b02b2 0x1d0400685410016 0x2427985450036 0x400e80110016) (w 0x7e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h58 h59 h64 h81 h91 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u84 := (R u81 (R Z3982 u20 20) 81)
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u95 := (R (R (R u91 (R (R Z1389 u83 83) u89 89) 91) u92 92) u123 123)
  have u75 := (R (R (R u91 (R (R Z1391 u83 83) u89 89) 91) u92 92) u123 123)
  have u31 := (R u95 Z1553 95)
  have u11 := (R u75 Z512 75)
  have good : Claims4 f s1885734 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z2250,Z3441,(R u1 Z9 1)⟩,⟨Z792,Z2415,Z3763,Z792⟩,⟨Z1516,(R u84 Z2692 84),Z3932,Z1516⟩,⟨(R u37 Z1915 37),(R u121 Z2981 121),Z4107,(R u37 Z1915 37)⟩⟩,⟨⟨Z459,Z2267,Z3546,Z459⟩,⟨Z823,(R u57 Z2490 57),Z3821,Z823⟩,⟨(R Z1658 u92 92),Z2814,Z3960,(R Z1658 u92 92)⟩,⟨(R u101 Z1986 101),Z3158,Z4131,(R u101 Z1986 101)⟩⟩,⟨⟨(R u91 (R u75 Z548 75) 91),Z2345,Z3652,(R u91 (R u75 Z548 75) 91)⟩,⟨(R u21 Z1142 21),(R (R (R Z2642 u83 83) u113 113) u123 123),Z3864,(R u21 Z1142 21)⟩,⟨Z1770,Z2865,(R u81 Z3998 81),Z1770⟩,⟨Z2057,(R (R (R Z3236 u31 31) u59 59) u64 64),Z4162,Z2057⟩⟩,⟨⟨Z709,Z2382,Z3712,Z709⟩,⟨(R u28 Z1300 28),Z2674,Z3897,(R u28 Z1300 28)⟩,⟨(R Z1843 u44 44),(R u57 Z2924 57),Z4047,(R Z1843 u44 44)⟩,⟨(R (R Z2143 u44 44) u58 58),Z3305,(R (R Z2143 u44 44) u58 58),(R (R Z2143 u44 44) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2255,Z3449,(R u1 Z92 1)⟩,⟨Z804,Z2435,Z3776,Z804⟩,⟨Z1542,Z2765,Z3938,Z1542⟩,⟨(R u101 Z1934 101),(R Z3099 u123 123),Z4113,(R u101 Z1934 101)⟩⟩,⟨⟨Z475,(R u37 Z2290 37),Z3569,Z475⟩,⟨(R (R (R Z957 u17 17) u20 20) u27 27),(R Z2563 u58 58),Z3826,(R (R (R Z957 u17 17) u20 20) u27 27)⟩,⟨Z1726,(R Z2829 u53 53),Z3969,Z1726⟩,⟨(R u101 Z1998 101),(R (R Z3181 u58 58) u64 64),Z4137,(R u101 Z1998 101)⟩⟩,⟨⟨(R (R Z587 u11 11) u44 44),Z2356,Z3661,(R (R Z587 u11 11) u44 44)⟩,⟨Z1196,Z2647,Z3874,Z1196⟩,⟨Z1782,(R Z2884 u64 64),(R u81 Z4010 81),Z1782⟩,⟨(R u57 Z2070 57),Z3293,Z4167,(R u57 Z2070 57)⟩⟩,⟨⟨(R (R Z747 u11 11) u31 31),Z2388,Z3718,(R (R Z747 u11 11) u31 31)⟩,⟨(R (R (R Z1335 u82 82) u89 89) u92 92),Z2679,Z3907,(R (R (R Z1335 u82 82) u89 89) u92 92)⟩,⟨Z1853,(R u121 Z2931 121),Z4069,Z1853⟩,⟨Z2166,Z3309,Z2166,Z2166⟩⟩⟩,⟨⟨⟨Z150,Z2259,Z3463,Z150⟩,⟨Z814,(R (R Z2460 u44 44) u64 64),Z3783,Z814⟩,⟨(R u95 (R u91 Z1585 91) 95),Z2793,Z3944,(R u95 (R u91 Z1585 91) 95)⟩,⟨(R u101 Z1941 101),(R (R Z3103 u92 92) u123 123),Z4120,(R u101 Z1941 101)⟩⟩,⟨⟨Z497,Z2325,Z3615,Z497⟩,⟨(R (R u84 (R Z1040 u83 83) 84) u92 92),(R (R Z2589 u82 82) u113 113),Z3835,(R (R u84 (R Z1040 u83 83) 84) u92 92)⟩,⟨Z1749,Z2840,Z3974,Z1749⟩,⟨Z2022,Z3207,Z4141,Z2022⟩⟩,⟨⟨(R Z640 u5 5),Z2367,Z3668,(R Z640 u5 5)⟩,⟨(R u84 Z1225 84),Z2652,Z3878,(R u84 Z1225 84)⟩,⟨Z1799,Z2897,Z4035,Z1799⟩,⟨(R u121 Z2096 121),Z3297,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩,⟨⟨Z777,Z2395,Z3724,Z777⟩,⟨(R u28 Z1406 28),Z2684,Z3919,(R u28 Z1406 28)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2973 121),Z4075,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,⟨(R (R Z2191 u44 44) u59 59),Z3325,(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z2263,Z3519,(R u84 Z186 84)⟩,⟨Z818,Z2484,Z3789,Z818⟩,⟨Z1606,(R (R Z2804 u86 86) u117 117),Z3953,Z1606⟩,⟨(R u37 Z1969 37),(R u57 Z3118 57),Z4124,(R u37 Z1969 37)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z2340,Z3620,(R (R Z506 u66 66) u73 73)⟩,⟨(R u21 Z1079 21),Z2594,Z3860,(R u21 Z1079 21)⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z2858 u87 87) u117 117),(R u81 Z3984 81),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2034,Z3211,Z4150,Z2034⟩⟩,⟨⟨Z678,Z2374,Z3690,Z678⟩,⟨(R (R Z1232 u86 86) u87 87),Z2659,Z3883,(R (R Z1232 u86 86) u87 87)⟩,⟨Z1818,Z2909,Z4041,Z1818⟩,⟨(R (R Z2138 u44 44) u58 58),Z3301,(R (R Z2138 u44 44) u58 58),(R (R Z2138 u44 44) u58 58)⟩⟩,⟨⟨Z784,Z2409,Z3759,Z784⟩,⟨(R Z1470 u31 31),(R u84 Z2688 84),Z3928,(R Z1470 u31 31)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2977 121),Z4103,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,⟨Z2198,Z3337,Z2198,Z2198⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z2252,Z3445,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z793,Z2416,Z3764,Z793⟩,⟨Z1519,(R u84 Z2693 84),Z3933,Z1519⟩,⟨Z1931,(R u121 Z2982 121),Z4110,Z1931⟩⟩,⟨⟨Z466,Z2268,Z3563,Z466⟩,⟨Z824,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3822,Z824⟩,⟨Z1712,Z2815,(R u81 Z3962 81),Z1712⟩,⟨(R u101 Z1987 101),Z3166,Z4132,(R u101 Z1987 101)⟩⟩,⟨⟨(R u91 (R u75 Z557 75) 91),Z2346,Z3653,(R u91 (R u75 Z557 75) 91)⟩,⟨(R u21 Z1145 21),(R (R (R Z2644 u83 83) u113 113) u123 123),Z3866,(R u21 Z1145 21)⟩,⟨Z1773,Z2869,(R u81 Z4000 81),Z1773⟩,⟨Z2060,(R Z3258 u123 123),Z4163,Z2060⟩⟩,⟨⟨Z718,Z2383,Z3713,Z718⟩,⟨(R u28 Z1302 28),Z2676,(R u81 Z3899 81),(R u28 Z1302 28)⟩,⟨(R Z1844 u44 44),(R u57 Z2925 57),Z4049,(R Z1844 u44 44)⟩,⟨Z2158,Z3306,Z2158,Z2158⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2256,Z3458,(R u1 Z100 1)⟩,⟨Z810,(R (R Z2456 u44 44) u64 64),Z3778,Z810⟩,⟨Z1545,Z2770,Z3939,Z1545⟩,⟨(R u101 Z1936 101),(R (R Z3100 u92 92) u123 123),Z4114,(R u101 Z1936 101)⟩⟩,⟨⟨Z477,(R u101 Z2304 101),Z3596,Z477⟩,⟨(R (R u84 (R (R Z1036 u82 82) u83 83) 84) u92 92),(R Z2565 u58 58),Z3827,(R (R u84 (R (R Z1036 u82 82) u83 83) 84) u92 92)⟩,⟨Z1728,(R Z2830 u53 53),Z3971,Z1728⟩,⟨Z2011,(R Z3183 u58 58),Z4138,Z2011⟩⟩,⟨⟨(R u75 Z592 75),Z2358,Z3663,(R u75 Z592 75)⟩,⟨Z1197,Z2648,Z3875,Z1197⟩,⟨Z1785,(R Z2885 u64 64),(R u81 Z4012 81),Z1785⟩,⟨(R u57 Z2076 57),Z3294,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩,⟨⟨(R Z748 u31 31),Z2389,Z3719,(R Z748 u31 31)⟩,⟨(R (R (R Z1336 u82 82) u89 89) u92 92),(R u84 Z2680 84),Z3914,(R (R (R Z1336 u82 82) u89 89) u92 92)⟩,⟨Z1868,(R u121 Z2933 121),Z4070,Z1868⟩,⟨Z2168,Z3310,Z2168,Z2168⟩⟩⟩,⟨⟨⟨Z156,Z2260,Z3467,Z156⟩,⟨Z815,(R (R Z2461 u44 44) u64 64),Z3784,Z815⟩,⟨(R u95 (R u91 Z1586 91) 95),Z2796,Z3946,(R u95 (R u91 Z1586 91) 95)⟩,⟨(R u37 Z1959 37),Z3105,Z4121,(R u37 Z1959 37)⟩⟩,⟨⟨Z498,Z2329,Z3617,Z498⟩,⟨(R (R u84 (R Z1041 u82 82) 84) u92 92),(R (R Z2590 u82 82) u113 113),Z3854,(R (R u84 (R Z1041 u82 82) 84) u92 92)⟩,⟨Z1752,Z2849,Z3977,Z1752⟩,⟨Z2028,Z3208,Z4144,Z2028⟩⟩,⟨⟨(R Z643 u5 5),Z2368,Z3670,(R Z643 u5 5)⟩,⟨(R u84 Z1226 84),Z2653,Z3879,(R u84 Z1226 84)⟩,⟨(R (R Z1813 u67 67) u97 97),Z2900,Z4038,(R (R Z1813 u67 67) u97 97)⟩,⟨(R u121 Z2102 121),Z3298,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩,⟨⟨Z778,Z2399,Z3742,Z778⟩,⟨(R u28 Z1407 28),Z2685,(R u81 Z3921 81),(R u28 Z1407 28)⟩,⟨(R u101 Z1889 101),(R u121 Z2974 121),Z4076,(R u101 Z1889 101)⟩,⟨(R (R (R Z2193 u11 11) u44 44) u59 59),Z3327,(R (R (R Z2193 u11 11) u44 44) u59 59),(R (R (R Z2193 u11 11) u44 44) u59 59)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z2264,Z3522,(R u84 Z187 84)⟩,⟨Z819,Z2485,Z3797,Z819⟩,⟨(R (R Z1630 u31 31) u64 64),Z2806,Z3954,(R (R Z1630 u31 31) u64 64)⟩,⟨(R u37 Z1970 37),(R u121 Z3132 121),Z4125,(R u37 Z1970 37)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z2341,Z3635,(R (R Z507 u66 66) u73 73)⟩,⟨(R u21 Z1080 21),(R Z2615 u59 59),Z3861,(R u21 Z1080 21)⟩,⟨(R (R Z1762 u66 66) u97 97),Z2859,(R u81 Z3988 81),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2051,(R (R Z3232 u59 59) u64 64),Z4151,Z2051⟩⟩,⟨⟨Z697,Z2376,Z3707,Z697⟩,⟨(R u57 Z1242 57),Z2661,Z3885,(R u57 Z1242 57)⟩,⟨Z1819,Z2910,Z4042,Z1819⟩,⟨(R (R Z2140 u44 44) u58 58),Z3302,(R (R Z2140 u44 44) u58 58),(R (R Z2140 u44 44) u58 58)⟩⟩,⟨⟨Z786,Z2411,Z3760,Z786⟩,⟨Z1500,(R u84 Z2689 84),Z3929,Z1500⟩,⟨(R u37 Z1907 37),(R u121 Z2978 121),Z4104,(R u37 Z1907 37)⟩,⟨(R u75 Z2205 75),Z3339,(R u75 Z2205 75),(R u75 Z2205 75)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z2253,Z3446,(R u1 Z44 1)⟩,⟨Z795,Z2418,Z3774,Z795⟩,⟨Z1538,Z2753,Z3936,Z1538⟩,⟨(R u101 Z1932 101),Z3052,Z4111,(R u101 Z1932 101)⟩⟩,⟨⟨Z469,Z2269,Z3564,Z469⟩,⟨Z901,Z2541,Z3823,Z901⟩,⟨Z1723,Z2823,Z3964,Z1723⟩,⟨(R u101 Z1995 101),(R (R Z3179 u58 58) u64 64),Z4133,(R u101 Z1995 101)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z2348,Z3656,(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1182,(R (R Z2645 u83 83) u123 123),Z3868,Z1182⟩,⟨Z1774,(R Z2880 u64 64),(R u81 Z4002 81),Z1774⟩,⟨Z2064,Z3291,Z4164,Z2064⟩⟩,⟨⟨Z723,Z2385,Z3715,Z723⟩,⟨(R Z1313 u58 58),(R u84 Z2677 84),Z3903,(R Z1313 u58 58)⟩,⟨Z1845,(R u57 Z2926 57),Z4067,Z1845⟩,⟨Z2164,Z3307,Z2164,Z2164⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2257,Z3460,(R u1 Z101 1)⟩,⟨Z812,(R (R Z2458 u44 44) u64 64),Z3780,Z812⟩,⟨(R (R Z1547 u86 86) u93 93),(R Z2777 u53 53),Z3940,(R (R Z1547 u86 86) u93 93)⟩,⟨(R u101 Z1937 101),(R (R Z3101 u92 92) u123 123),Z4116,(R u101 Z1937 101)⟩⟩,⟨⟨Z478,(R u101 Z2310 101),Z3613,Z478⟩,⟨(R (R u84 (R (R Z1037 u82 82) u83 83) 84) u92 92),(R Z2566 u58 58),Z3829,(R (R u84 (R (R Z1037 u82 82) u83 83) 84) u92 92)⟩,⟨Z1729,Z2837,Z3972,Z1729⟩,⟨Z2016,(R (R Z3184 u58 58) u64 64),Z4139,Z2016⟩⟩,⟨⟨(R u75 Z595 75),Z2361,Z3665,(R u75 Z595 75)⟩,⟨Z1202,Z2649,Z3876,Z1202⟩,⟨(R Z1788 u33 33),Z2888,(R u81 Z4014 81),(R Z1788 u33 33)⟩,⟨(R u57 Z2080 57),Z3295,(R u57 Z2080 57),(R u57 Z2080 57)⟩⟩,⟨⟨(R (R Z749 u11 11) u31 31),Z2392,Z3721,(R (R Z749 u11 11) u31 31)⟩,⟨(R (R Z1337 u89 89) u92 92),(R u84 Z2682 84),Z3915,(R (R Z1337 u89 89) u92 92)⟩,⟨Z1869,(R u121 Z2940 121),Z4071,Z1869⟩,⟨Z2169,Z3321,Z2169,Z2169⟩⟩⟩,⟨⟨⟨Z159,Z2261,Z3501,Z159⟩,⟨Z816,Z2482,Z3786,Z816⟩,⟨(R u95 (R u91 Z1598 91) 95),(R (R Z2802 u86 86) u117 117),Z3949,(R u95 (R u91 Z1598 91) 95)⟩,⟨(R u37 Z1960 37),(R u57 Z3106 57),Z4122,(R u37 Z1960 37)⟩⟩,⟨⟨Z501,Z2330,Z3618,Z501⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2591 u82 82) u113 113),Z3858,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1755,(R (R Z2855 u87 87) u117 117),Z3979,Z1755⟩,⟨Z2029,Z3209,Z4145,Z2029⟩⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u93 93),Z2369,Z3672,(R (R (R Z665 u69 69) u73 73) u93 93)⟩,⟨(R u84 Z1227 84),Z2655,Z3880,(R u84 Z1227 84)⟩,⟨(R (R Z1814 u67 67) u97 97),Z2906,Z4039,(R (R Z1814 u67 67) u97 97)⟩,⟨Z2117,Z3299,Z2117,Z2117⟩⟩,⟨⟨Z781,Z2400,Z3756,Z781⟩,⟨(R u28 Z1410 28),(R u84 Z2686 84),Z3923,(R u28 Z1410 28)⟩,⟨(R u101 Z1891 101),(R u121 Z2975 121),Z4077,(R u101 Z1891 101)⟩,⟨(R (R (R Z2194 u11 11) u44 44) u59 59),Z3328,(R (R (R Z2194 u11 11) u44 44) u59 59),(R (R (R Z2194 u11 11) u44 44) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z2265,Z3524,(R (R (R Z296 u66 66) u69 69) u86 86)⟩,⟨Z821,Z2486,Z3810,Z821⟩,⟨(R u95 Z1635 95),Z2811,Z3957,(R u95 Z1635 95)⟩,⟨(R u37 Z1974 37),(R u121 Z3137 121),Z4129,(R u37 Z1974 37)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z2342,Z3645,(R (R Z509 u66 66) u73 73)⟩,⟨(R u21 Z1130 21),(R Z2616 u59 59),Z3862,(R u21 Z1130 21)⟩,⟨(R (R Z1763 u66 66) u97 97),Z2862,(R u81 Z3994 81),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2054,(R (R (R Z3233 u31 31) u59 59) u64 64),Z4152,Z2054⟩⟩,⟨⟨Z698,Z2378,Z3708,Z698⟩,⟨Z1288,Z2664,Z3886,Z1288⟩,⟨(R Z1839 u44 44),Z2911,Z4043,(R Z1839 u44 44)⟩,⟨(R (R Z2141 u44 44) u58 58),Z3303,(R (R Z2141 u44 44) u58 58),(R (R Z2141 u44 44) u58 58)⟩⟩,⟨⟨Z787,Z2413,Z3761,Z787⟩,⟨Z1511,Z2690,Z3930,Z1511⟩,⟨(R u37 Z1911 37),(R u121 Z2979 121),Z4105,(R u37 Z1911 37)⟩,⟨(R u75 Z2209 75),Z3341,(R u75 Z2209 75),(R u75 Z2209 75)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z2254,Z3447,(R u1 Z45 1)⟩,⟨Z796,Z2434,Z3775,Z796⟩,⟨Z1539,Z2764,Z3937,Z1539⟩,⟨(R u101 Z1933 101),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4112,(R u101 Z1933 101)⟩⟩,⟨⟨Z472,Z2271,Z3568,Z472⟩,⟨Z903,(R Z2562 u58 58),Z3825,Z903⟩,⟨Z1724,Z2824,Z3966,Z1724⟩,⟨(R u101 Z1996 101),(R (R Z3180 u58 58) u64 64),Z4134,(R u101 Z1996 101)⟩⟩,⟨⟨Z565,Z2354,Z3658,Z565⟩,⟨Z1191,(R (R (R Z2646 u83 83) u113 113) u123 123),Z3873,Z1191⟩,⟨Z1775,(R Z2881 u64 64),(R u81 Z4004 81),Z1775⟩,⟨(R u57 Z2067 57),Z3292,Z4165,(R u57 Z2067 57)⟩⟩,⟨⟨Z724,Z2387,Z3716,Z724⟩,⟨Z1333,Z2678,Z3906,Z1333⟩,⟨Z1848,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4068,Z1848⟩,⟨Z2165,Z3308,Z2165,Z2165⟩⟩⟩,⟨⟨⟨Z141,Z2258,Z3462,Z141⟩,⟨Z813,(R Z2459 u64 64),Z3782,Z813⟩,⟨(R (R Z1550 u86 86) u93 93),Z2790,(R u81 Z3942 81),(R (R Z1550 u86 86) u93 93)⟩,⟨(R u101 Z1938 101),(R (R Z3102 u92 92) u123 123),Z4117,(R u101 Z1938 101)⟩⟩,⟨⟨Z479,(R u101 Z2311 101),Z3614,Z479⟩,⟨(R (R u84 (R (R Z1039 u82 82) u83 83) 84) u92 92),(R Z2567 u58 58),Z3830,(R (R u84 (R (R Z1039 u82 82) u83 83) 84) u92 92)⟩,⟨(R Z1735 u33 33),Z2838,Z3973,(R Z1735 u33 33)⟩,⟨Z2019,Z3205,Z4140,Z2019⟩⟩,⟨⟨(R Z617 u92 92),Z2366,Z3666,(R Z617 u92 92)⟩,⟨(R Z1205 u20 20),Z2650,Z3877,(R Z1205 u20 20)⟩,⟨Z1796,Z2894,(R u81 Z4016 81),Z1796⟩,⟨(R u121 Z2093 121),Z3296,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨(R u75 Z751 75),Z2394,Z3722,(R u75 Z751 75)⟩,⟨(R (R (R Z1338 u82 82) u89 89) u92 92),(R u84 Z2683 84),Z3918,(R (R (R Z1338 u82 82) u89 89) u92 92)⟩,⟨Z1870,(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u123 123),Z4072,Z1870⟩,⟨Z2170,Z3322,Z2170,Z2170⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z2262,Z3505,(R u84 Z184 84)⟩,⟨Z817,Z2483,Z3787,Z817⟩,⟨(R u95 (R (R Z1603 u87 87) u93 93) 95),(R (R Z2803 u86 86) u117 117),Z3952,(R u95 (R (R Z1603 u87 87) u93 93) 95)⟩,⟨(R u37 Z1961 37),(R u57 Z3117 57),Z4123,(R u37 Z1961 37)⟩⟩,⟨⟨Z504,Z2335,Z3619,Z504⟩,⟨(R u21 Z1077 21),(R (R Z2592 u82 82) u113 113),Z3859,(R u21 Z1077 21)⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z2856 u87 87) u117 117),Z3980,(R (R Z1760 u66 66) u97 97)⟩,⟨Z2031,Z3210,Z4146,Z2031⟩⟩,⟨⟨Z671,Z2372,Z3689,Z671⟩,⟨Z1228,Z2658,Z3881,Z1228⟩,⟨(R (R Z1817 u67 67) u97 97),Z2908,Z4040,(R (R Z1817 u67 67) u97 97)⟩,⟨Z2135,Z3300,Z2135,Z2135⟩⟩,⟨⟨Z782,Z2401,Z3758,Z782⟩,⟨(R u28 Z1413 28),Z2687,Z3925,(R u28 Z1413 28)⟩,⟨(R u101 Z1895 101),(R u121 Z2976 121),Z4078,(R u101 Z1895 101)⟩,⟨(R (R (R Z2195 u11 11) u44 44) u59 59),Z3331,(R (R (R Z2195 u11 11) u44 44) u59 59),(R (R (R Z2195 u11 11) u44 44) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z411 1),Z2266,Z3525,(R u1 Z411 1)⟩,⟨Z822,Z2487,Z3820,Z822⟩,⟨(R u95 Z1636 95),Z2812,Z3958,(R u95 Z1636 95)⟩,⟨(R u101 Z1985 101),(R (R Z3155 u93 93) u117 117),Z4130,(R u101 Z1985 101)⟩⟩,⟨⟨(R u91 (R u75 Z544 75) 91),Z2344,Z3651,(R u91 (R u75 Z544 75) 91)⟩,⟨(R u21 Z1133 21),(R Z2618 u59 59),Z3863,(R u21 Z1133 21)⟩,⟨Z1765,Z2863,(R u81 Z3996 81),Z1765⟩,⟨Z2055,(R (R (R Z3234 u31 31) u59 59) u64 64),Z4153,Z2055⟩⟩,⟨⟨Z700,Z2381,Z3710,Z700⟩,⟨Z1296,(R Z2673 u20 20),Z3895,Z1296⟩,⟨(R Z1842 u44 44),(R u57 Z2923 57),Z4046,(R Z1842 u44 44)⟩,⟨(R Z2142 u58 58),Z3304,(R Z2142 u58 58),(R Z2142 u58 58)⟩⟩,⟨⟨Z790,Z2414,Z3762,Z790⟩,⟨Z1513,(R u84 Z2691 84),Z3931,Z1513⟩,⟨(R u37 Z1913 37),(R u121 Z2980 121),Z4106,(R u37 Z1913 37)⟩,⟨(R Z2217 u123 123),Z3439,(R Z2217 u123 123),(R Z2217 u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
