import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2714885 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 4094009381) (lf 5839167571) (lf 8389615725)) (node (lf 113810124972175) (lf 31339772796967) (lf 1117012018828214424) (lf 3473717)) (node (lf 100615582834835) (lf 105015642808479) (lf 125909249589412) (lf 3482023)) (node (lf 52228882915351) (lf 99135754527527676485877828) (lf 679987) (lf 139650862661696))) (node (node (lf 13221666949) (lf 91277957943850287122137102) (lf 102762974708232082422267924) (lf 140204310388959)) (node (lf 15944596496403) (lf 35737953558581) (lf 51132995575837) (lf 3260741)) (node (lf 7896026205551489900678) (lf 12953452704) (lf 9076870067985174806694) (lf 3506557)) (node (lf 88521357631641) (lf 972888033719779464) (lf 8121131061) (lf 138553901154406))) (node (node (lf 7305658333200028598407) (lf 1450157) (lf 103367511405016791359471638) (lf 3252619)) (node (lf 86321931657363) (lf 33539064504349) (lf 52232641437727) (lf 3391829)) (node (lf 7969714099905612644488) (lf 125907571875973) (lf 139104127590573) (lf 139648178307096)) (node (lf 12148056197) (lf 14832771277) (lf 7986667575) (lf 12148056197))) (node (node (lf 13490004101) (lf 12282388627) (lf 66526426865689) (lf 3522841)) (node (lf 6641530511650192507012) (lf 69823216672815) (lf 15504023779) (lf 3342687)) (node (lf 837756402579759250) (lf 127008023060679) (lf 15906513073) (lf 1474612)) (node (lf 11208532105) (lf 13893165199) (lf 16712122584) (lf 11208532105)))) (node (node (node (lf 9798992004) (lf 11611185293) (lf 12470404365078758055954) (lf 114852565098911132447113276)) (node (lf 44531361898505) (lf 93694038668630720082395158) (lf 8255168603) (lf 3408183)) (node (lf 100615582834823) (lf 7084410014100092207262) (lf 57731273482279) (lf 3375481)) (node (lf 88521357615255) (lf 114912455614661) (lf 2023635) (lf 126457259802696))) (node (node (lf 2617319431) (lf 12819226791) (lf 119311307415701) (lf 1148555359906676926)) (node (lf 46731190509587) (lf 66524816023607) (lf 121510733455517) (lf 3375433)) (node (lf 84628054144109948558278664) (lf 55531042054213) (lf 66527500738633) (lf 3539327)) (node (lf 106113677910161) (lf 745549) (lf 7852564533) (lf 106113677910161))) (node (node (lf 40133852274697) (lf 1450129) (lf 9076798002144061571222) (lf 3416479)) (node (lf 117108525670547) (lf 35738221912093) (lf 122610245099679) (lf 3539285)) (node (lf 972865490711117960) (lf 1026932878649892996) (lf 69826438291503) (lf 1277980)) (node (lf 125906229436549) (lf 13758931085) (lf 16712130743) (lf 125906229436549))) (node (node (lf 15944059559941) (lf 93089501971846011145191444) (lf 119311441764505) (lf 3522845)) (node (lf 30238247673875) (lf 106115691405495) (lf 57731139264549) (lf 3457381)) (node (lf 51131384569883) (lf 127007486173319) (lf 15973613744) (lf 139650057355316)) (node (lf 96768164659336) (lf 8781650092566125265038) (lf 2040024) (lf 96768164659336)))) (node (node (node (lf 4630585349) (lf 1433647) (lf 14698602707) (lf 16980476124)) (node (lf 7674638256168252833928) (lf 93696104730989123407757334) (lf 14967070931) (lf 3178813)) (node (lf 118209782145171) (lf 4362592289) (lf 108203214782563847118798886) (lf 3506553)) (node (lf 18144022470681) (lf 114912455614601) (lf 2056371) (lf 1753174))) (node (node (lf 4765048839) (lf 16040583343) (lf 972894631594852500) (lf 8523849793)) (node (lf 46731190542357) (lf 66524279119897) (lf 139103053717661) (lf 3162443)) (node (lf 84628054252200188107194376) (lf 46734412128261) (lf 1639370194458083372) (lf 86871619387416)) (node (lf 864779649745649808) (lf 1794253) (lf 8121147495) (lf 864779649745649808))) (node (node (lf 9731907719) (lf 3959857203) (lf 1777753) (lf 3178761)) (node (lf 117108525703317) (lf 95507501207548606221221916) (lf 140202699579551) (lf 3490135)) (node (lf 10404369013426501156891) (lf 56630687899719) (lf 17114718415) (lf 105563719991326)) (node (lf 56628540137479) (lf 1695823) (lf 16577781975) (lf 56628540137479))) (node (node (lf 918828892453732493) (lf 93091568025196665124454420) (lf 136903762026697) (lf 3178789)) (node (lf 30238247673863) (lf 106115691372703) (lf 107598678076773038304280644) (lf 3408231)) (node (lf 121506840682645) (lf 1035945575462789254) (lf 958547) (lf 125356540198966)) (node (lf 163831125229612) (lf 114912858284177) (lf 13946306041455445753914) (lf 163831125229612)))) (node (node (node (lf 10000343173) (lf 4228243495) (lf 51132995510293) (lf 8523604031)) (node (lf 12013707411) (lf 1107989974220161174) (lf 1810525) (lf 3522881)) (node (lf 118209782145159) (lf 12953567408) (lf 1108016365720846502) (lf 3342715)) (node (lf 35736342749209) (lf 119311039013001) (lf 1126035161941164210) (lf 2064508))) (node (node (lf 11208351879) (lf 1450159) (lf 52232641372183) (lf 3162371)) (node (lf 29139004465157) (lf 4228341787) (lf 1826911) (lf 3293515)) (node (lf 88520954912905) (lf 125907840344261) (lf 15906676909) (lf 109961363914776)) (node (lf 1315106069726666756) (lf 6241755205) (lf 8523800663) (lf 1315106069726666756))) (node (node (lf 13490004103) (lf 12282405043) (lf 66526426882121) (lf 3522835)) (node (lf 99516339626117) (lf 35738356211743) (lf 1144036915530023070) (lf 3277149)) (node (lf 120407060603027) (lf 12027736546106405347334) (lf 140203773452463) (lf 139648580960286)) (node (lf 12282290311) (lf 14966989007) (lf 8121147497) (lf 12282290311))) (node (node (lf 43432789811215) (lf 99517749035156) (lf 1117012018962530504) (lf 3457327)) (node (lf 47830836371475) (lf 140200686117023) (lf 130307497681093) (lf 3539303)) (node (lf 990879889489035404) (lf 57729259987013) (lf 1007715) (lf 109964048269376)) (node (lf 12483674284) (lf 14027432081) (lf 17114816731) (lf 12483674284))))) (node (node (node (node (lf 1106053) (lf 7315365933) (lf 6107603027) (lf 68727732019293)) (node (lf 113811198828687) (lf 31339772698647) (lf 6376104027) (lf 3506485)) (node (lf 118207768879251) (lf 140200551833775) (lf 1062975421309026468) (lf 3359091)) (node (lf 86441664369572614550798358) (lf 99135754527523827993837576) (lf 111830139851395718072385586) (lf 117661166649416))) (node (node (lf 13221798021) (lf 11879702695) (lf 102762974726246480931749908) (lf 1148555360443678942)) (node (lf 29138736029715) (lf 31339772813337) (lf 68725718556701) (lf 3211591)) (node (lf 7896026205551422750854) (lf 1613893) (lf 66527500755045) (lf 3383707)) (node (lf 88521357631633) (lf 972891882211819656) (lf 8389566549) (lf 139653412798566))) (node (node (lf 1122313) (lf 106114751766673) (lf 103367511432038939215052822) (lf 3293443)) (node (lf 99516071190675) (lf 35738221977645) (lf 69825364418591) (lf 3424597)) (node (lf 972865490711134356) (lf 125908377247941) (lf 1135037413527748780) (lf 98966515908636)) (node (lf 15369412773) (lf 15906513101) (lf 17114800375) (lf 15369412773))) (node (node (lf 10268844169) (lf 12550824083) (lf 66526426767385) (lf 3326235)) (node (lf 7822122132367603810436) (lf 69823216672799) (lf 15436906723) (lf 3514795)) (node (lf 981871590655615122) (lf 118210990497927) (lf 15973843152) (lf 125356405981236)) (node (lf 11879620745) (lf 16040845519) (lf 2040054) (lf 11879620745)))) (node (node (node (lf 1089541) (lf 15906218149) (lf 14430150867) (lf 139105000063196)) (node (lf 7674638247921714299016) (lf 93696104730989123407855654) (lf 14967087323) (lf 3473719)) (node (lf 118207768879239) (lf 9371806279240076607646) (lf 57731273252903) (lf 3408249)) (node (lf 122608365592719) (lf 119310502125765) (lf 2023603) (lf 136352864600136))) (node (node (lf 4764803079) (lf 11745419407) (lf 121510330671253) (lf 1148553160883421374)) (node (lf 46732801122323) (lf 66524279136281) (lf 139103053766813) (lf 3408201)) (node (lf 84628054252200188107210772) (lf 46734143692805) (lf 1941613) (lf 3211649)) (node (lf 106113677893785) (lf 745551) (lf 7852433461) (lf 106113677893785))) (node (node (lf 9739988966106397196292) (lf 12953460881) (lf 9076770979996205891734) (lf 3514795)) (node (lf 117110136283283) (lf 33538661785629) (lf 140202699612319) (lf 3359063)) (node (lf 17044376608787) (lf 1026937276964839556) (lf 17114718439) (lf 126454307012636)) (node (lf 1026919682631049348) (lf 15906611405) (lf 17114783975) (lf 1026919682631049348))) (node (node (lf 24740957921293) (lf 93091568025198314593337380) (lf 136903762043081) (lf 3408159)) (node (lf 47830433718291) (lf 106115691405471) (lf 59930162520101) (lf 3506533)) (node (lf 51131384602653) (lf 127008023044231) (lf 15839396016) (lf 105565330604086)) (node (lf 11141415048) (lf 1712209) (lf 2056315) (lf 11141415048)))) (node (node (node (lf 2483200005) (lf 3288719399) (lf 14430134419) (lf 2089087)) (node (lf 82814444134824463330082835) (lf 93696104730988573316399126) (lf 14967070875) (lf 3277119)) (node (lf 100615985488007) (lf 96716463925156082222497824) (lf 108203214755541699262988326) (lf 3539321)) (node (lf 18144022470673) (lf 119311039013061) (lf 1859795) (lf 1867876))) (node (node (lf 10134560903) (lf 1450033) (lf 990909030104334484) (lf 8523817025)) (node (lf 29138736029701) (lf 66524816023577) (lf 139103053652125) (lf 3195211)) (node (lf 88520954929301) (lf 55531042021381) (lf 1639378441399271468) (lf 98966247473176)) (node (lf 1351717) (lf 1794255) (lf 8121147479) (lf 1351717))) (node (node (lf 110510650499207) (lf 3557187603) (lf 48934106603593) (lf 3227913)) (node (lf 99516071190661) (lf 1564735) (lf 140202699514015) (lf 3539287)) (node (lf 87421711769747) (lf 47833655336967) (lf 17114718383) (lf 117658348077086)) (node (lf 12282355879) (lf 6375989319) (lf 16577781943) (lf 12282355879))) (node (node (lf 918828892453707908) (lf 93091568025198314593222676) (lf 119311307448473) (lf 3244331)) (node (lf 47830433718279) (lf 140200686117047) (lf 107598678076773038304280612) (lf 3424615)) (node (lf 8117288054694580748428) (lf 1035945575865442438) (lf 958515) (lf 126456051843126)) (node (lf 1433773) (lf 14027448465) (lf 17114833147) (lf 1433773)))) (node (node (node (lf 11074084997) (lf 3154436111) (lf 102762974726248130400632900) (lf 69827243532351)) (node (lf 10403111059) (lf 1107986125593821334) (lf 68725718605909) (lf 3547567)) (node (lf 6715326495144419672198) (lf 12953567392) (lf 1071983720075411622) (lf 3391869)) (node (lf 18143888220177) (lf 972891882211819716) (lf 8389599349) (lf 2080894))) (node (node (lf 11208417415) (lf 106114751783057) (lf 103367511432038939215151174) (lf 3187075)) (node (lf 46731190509573) (lf 12819325083) (lf 69825364451415) (lf 3342667)) (node (lf 119307817394325) (lf 112713432342661) (lf 16980484301) (lf 1245208)) (node (lf 12148121765) (lf 7315497029) (lf 8523800631) (lf 12148121765))) (node (node (lf 9731907717) (lf 12550840499) (lf 48934106505241) (lf 3375385)) (node (lf 117108525670533) (lf 69823350956087) (lf 1144036915261587614) (lf 3342685)) (node (lf 120409073885339) (lf 118211393167559) (lf 1144045712428351662) (lf 100067638165556)) (node (lf 15503646887) (lf 16040730831) (lf 8121131113) (lf 15503646887))) (node (node (lf 87420906365063) (lf 99517749035156) (lf 977398781112287384) (lf 3211569)) (node (lf 47832446984211) (lf 105015911309471) (lf 130307497435301) (lf 3178861)) (node (lf 1302559) (lf 40136939708425) (lf 1007667) (lf 1572928)) (node (lf 1417261) (lf 14027399313) (lf 17114816699) (lf 1417261))))) (node (node (node (node (lf 1204357) (lf 11879686309) (lf 5704933395) (lf 68727731888189)) (node (lf 927837191354318991) (lf 34638307680295) (lf 8255152219) (lf 3522869)) (node (lf 100615985504407) (lf 140200551833759) (lf 129757741613220) (lf 3391859)) (node (lf 86441664369572614550798350) (lf 99135754527527676485877768) (lf 2056439) (lf 1638472))) (node (node (lf 7231862348606289805445) (lf 12819243183) (lf 102762974726248130400518164) (lf 1148555360443678910)) (node (lf 46730922074131) (lf 66524279136309) (lf 12839492372788972978204) (lf 3227975)) (node (lf 1253401) (lf 46734412161093) (lf 57731273498697) (lf 3441023)) (node (lf 106113677910173) (lf 972891882211803272) (lf 8389566517) (lf 106113677910173))) (node (node (lf 40133315338247) (lf 12953460909) (lf 9076798002144061571270) (lf 3326211)) (node (lf 117108257235091) (lf 35738221977629) (lf 12913288357382577569822) (lf 3473749)) (node (lf 972861642219094152) (lf 125908377182341) (lf 1957999) (lf 100066027552796)) (node (lf 15369281669) (lf 14832738501) (lf 16712130791) (lf 15369281669))) (node (node (lf 13490069641) (lf 1482805) (lf 119311441764553) (lf 3440925)) (node (lf 1237015) (lf 69823216607263) (lf 1876069) (lf 3375461)) (node (lf 981886983818403986) (lf 127008023109831) (lf 15973843120) (lf 126455917625396)) (node (lf 96768164659336) (lf 14966972559) (lf 16712122584) (lf 96768164659336)))) (node (node (node (lf 1409359877) (lf 15906218125) (lf 14698586323) (lf 16980590828)) (node (lf 7674638256168252850316) (lf 93696104730989123407855638) (lf 16846135515) (lf 3506487)) (node (lf 118209782161559) (lf 1581121) (lf 61029808365607) (lf 3449251)) (node (lf 8191210140077751713934) (lf 110514274869385) (lf 2056419) (lf 139651399532616))) (node (node (lf 2617434119) (lf 16040452263) (lf 990910679573217476) (lf 9408965512754617893054)) (node (lf 15944596496389) (lf 35737953542169) (lf 139103053717709) (lf 3457353)) (node (lf 84628054252196339615170568) (lf 55530236715013) (lf 68726792429645) (lf 3309953)) (node (lf 106113677861009) (lf 181425459019852) (lf 2023543) (lf 106113677861009))) (node (node (lf 9740205138888510980100) (lf 1466419) (lf 9076798002144061472918) (lf 3547567)) (node (lf 86321931657349) (lf 68723570810925) (lf 140202699579599) (lf 3408215)) (node (lf 32437673631771) (lf 1630279) (lf 16040911055) (lf 98966650126366)) (node (lf 1368103) (lf 14832738445) (lf 17114783959) (lf 1368103))) (node (node (lf 42333143965709) (lf 93091568025198314593337364) (lf 119311441666201) (lf 3490079)) (node (lf 30238650343447) (lf 140200686117051) (lf 55531981545509) (lf 3539301)) (node (lf 85837127663781805736280084) (lf 963883583378350214) (lf 974965) (lf 117659958689846)) (node (lf 11812520072) (lf 44535388905489) (lf 8523849851) (lf 11812520072)))) (node (node (node (lf 4630814725) (lf 4228259887) (lf 14698569875) (lf 8523833439)) (node (lf 10134659219) (lf 855784546461073558) (lf 14698569883) (lf 3350935)) (node (lf 118208171532423) (lf 106115691323553) (lf 108203214782563847118569510) (lf 3187075)) (node (lf 35736342749213) (lf 114912455598217) (lf 1859763) (lf 1884262))) (node (node (lf 11208302727) (lf 1369121227842879504) (lf 990910679573102740) (lf 8389599297)) (node (lf 46730922074117) (lf 4228358203) (lf 995415378645057692) (lf 3244363)) (node (lf 88520954929289) (lf 11953940561512800755716) (lf 16980484325) (lf 100065759117336)) (node (lf 55528894341157) (lf 14631420108) (lf 8121147447) (lf 55528894341157))) (node (node (lf 10268778631) (lf 3959873587) (lf 66526426882133) (lf 3326217)) (node (lf 117108257235077) (lf 35738356244535) (lf 1004422578034032798) (lf 3178845)) (node (lf 120407194837147) (lf 56630687948871) (lf 16040714415) (lf 1294366)) (node (lf 11745419399) (lf 7449862223) (lf 16577650871) (lf 11745419399))) (node (node (lf 17043571204103) (lf 12148162724) (lf 136903762026649) (lf 3260715)) (node (lf 47832447000599) (lf 106115691307167) (lf 107598678058756990325784612) (lf 3457383)) (node (lf 990879889489084564) (lf 1646665) (lf 974931) (lf 138550679928886)) (node (lf 1532077) (lf 14027432137) (lf 16980599003) (lf 1532077)))) (node (node (node (lf 13221568645) (lf 4228243471) (lf 102762089264516544363790356) (lf 115457101795695841518534718)) (node (lf 7748434236364146507923) (lf 1107989974220062870) (lf 51133398294557) (lf 3178821)) (node (lf 7895918115861830975622) (lf 106115624206496) (lf 1108012517094375590) (lf 3416479)) (node (lf 35736342732825) (lf 7969930299079227113608) (lf 8121131109) (lf 126459138850916))) (node (node (lf 13355901063) (lf 12953460911) (lf 103366625961301253300994070) (lf 3195139)) (node (lf 46732801187861) (lf 1126004372998078618) (lf 52232909938719) (lf 3342675)) (node (lf 119307817394313) (lf 125908377215173) (lf 16980484269) (lf 125354526933016)) (node (lf 11611185285) (lf 7315628109) (lf 7986798679) (lf 11611185285))) (node (node (lf 10268778629) (lf 12148170899) (lf 66526426882073) (lf 3408153)) (node (lf 117110136348821) (lf 69823350956079) (lf 1859683) (lf 3211615)) (node (lf 102815008776339) (lf 127007486189767) (lf 16040960209) (lf 105565196386356)) (node (lf 15503515783) (lf 14966972615) (lf 8121032761) (lf 15503515783))) (node (node (lf 113809185431687) (lf 12148048020) (lf 1117012018962530456) (lf 3375413)) (node (lf 47832447049751) (lf 140200551866551) (lf 129757741859012) (lf 3309933)) (node (lf 52231030448159) (lf 57729259986953) (lf 811091) (lf 125357211287616)) (node (lf 3288703013) (lf 941365585509941392) (lf 16846119099) (lf 3288703013))))) (node (node (node (node (lf 1204359) (lf 15906250925) (lf 6107619411) (lf 8389501021)) (node (lf 927837191354310790) (lf 34638307581975) (lf 6376087635) (lf 3359031)) (node (lf 118208171548823) (lf 140200551768223) (lf 1892455) (lf 3252619)) (node (lf 86441664369572614550765582) (lf 99135754527527676485861384) (lf 2023651) (lf 125357748158536))) (node (node (lf 1105927) (lf 16040468655) (lf 121510599237781) (lf 1148555360443547838)) (node (lf 29139004465171) (lf 35737953558553) (lf 139103053766869) (lf 3342663)) (node (lf 84626873552489231146975240) (lf 55530505183301) (lf 66527500755017) (lf 3506559)) (node (lf 106113677910169) (lf 647245) (lf 7852564565) (lf 106113677910169))) (node (node (lf 40133852209159) (lf 1581233) (lf 8191327264458147414166) (lf 3350935)) (node (lf 99516339626131) (lf 68723839311925) (lf 140202699612375) (lf 3490133)) (node (lf 972865490711134344) (lf 954875284611965060) (lf 69826438291535) (lf 105563585773596)) (node (lf 99517413499013) (lf 15906480325) (lf 16712130775) (lf 99517413499013))) (node (node (lf 13490135177) (lf 29140480991253) (lf 136903762043093) (lf 3490077)) (node (lf 17044108140563) (lf 96114251527134608856825886) (lf 57731139264581) (lf 3391845)) (node (lf 33537051025429) (lf 118211393151111) (lf 130857723101360) (lf 138550545711156)) (node (lf 11812520100) (lf 16040714383) (lf 16712122584) (lf 11812520100)))) (node (node (node (lf 2483101701) (lf 1062946280693858444) (lf 14295916691) (lf 16980590812)) (node (lf 7674638256168252850312) (lf 93696104703966975552176150) (lf 14832853147) (lf 3522871)) (node (lf 118208171532435) (lf 35738356260897) (lf 108203214782563847118798918) (lf 3473785)) (node (lf 1318945) (lf 119311039013063) (lf 2056403) (lf 1736788))) (node (node (lf 4764917767) (lf 12819226767) (lf 990910679573217428) (lf 8523849849)) (node (lf 29139004497941) (lf 66524816023605) (lf 121510330736797) (lf 3490121)) (node (lf 84628054252200188107210760) (lf 55531042086981) (lf 68726792429613) (lf 1179664)) (node (lf 725166411895472272) (lf 1695949) (lf 8523817079) (lf 725166411895472272))) (node (node (lf 84122371432583) (lf 3691421747) (lf 9076798001593970114710) (lf 3383707)) (node (lf 99516339658901) (lf 68723570810909) (lf 122609976598687) (lf 3473751)) (node (lf 50029859676187) (lf 47834058006599) (lf 16040911023) (lf 100066161770526)) (node (lf 56628540203047) (lf 15906480269) (lf 17114783927) (lf 56628540203047))) (node (node (lf 112710479126669) (lf 93091568007182266614972436) (lf 136903762043033) (lf 3522847)) (node (lf 47830836387863) (lf 106115691372719) (lf 57731139018789) (lf 3359079)) (node (lf 85837127663781805736230924) (lf 1035941177416278150) (lf 958563) (lf 1490998)) (node (lf 11812503688) (lf 14027448521) (lf 8523833435) (lf 11812503688)))) (node (node (node (lf 9463472261) (lf 7449485359) (lf 1744981) (lf 8523735135)) (node (lf 10403094675) (lf 1107989974220161190) (lf 9224371956933029675162) (lf 3375425)) (node (lf 118209782210711) (lf 106115624206496) (lf 1108016365720846534) (lf 3219847)) (node (lf 18144022437905) (lf 119310502109321) (lf 1728691) (lf 2031736))) (node (node (lf 13355786375) (lf 12953460911) (lf 1761367) (lf 211114689265728)) (node (lf 46732801155093) (lf 8254890043) (lf 1135028616763637916) (lf 3260747)) (node (lf 119307817394327) (lf 117111747322053) (lf 15906676941) (lf 105563317338136)) (node (lf 55528894275589) (lf 6241787981) (lf 8523800679) (lf 55528894275589))) (node (node (lf 110511187370119) (lf 3691405331) (lf 48934106603545) (lf 3490067)) (node (lf 117110136316053) (lf 35738356211759) (lf 1144036915530088606) (lf 3244381)) (node (lf 102814874558611) (lf 56630687883271) (lf 140203773452495) (lf 138549069316126)) (node (lf 15503581351) (lf 14027448519) (lf 2039929) (lf 15503581351))) (node (node (lf 25840603766799) (lf 12148162708) (lf 136903761928345) (lf 3309867)) (node (lf 30238650327059) (lf 140200686117039) (lf 107598678076773038304034852) (lf 3506535)) (node (lf 990878240020267148) (lf 48933166964805) (lf 974899) (lf 139650191573046)) (node (lf 1532079) (lf 114912724066449) (lf 16980598971) (lf 1532079)))) (node (node (node (lf 11074183301) (lf 7449600047) (lf 102762974726248130400632852) (lf 140204578824415)) (node (lf 1220629) (lf 9076653868811560468630) (lf 68725718556749) (lf 3227973)) (node (lf 7896026205551489900690) (lf 106115624206496) (lf 1108016365720617126) (lf 3441021)) (node (lf 35736342700049) (lf 936859236700815496) (lf 8121131093) (lf 139653278580836))) (node (node (lf 13356032135) (lf 12953460909) (lf 103367511432038939215151126) (lf 3227907)) (node (lf 46732801122309) (lf 35738222026781) (lf 69825364418639) (lf 3375445)) (node (lf 720660063086346376) (lf 117111478853765) (lf 15906480301) (lf 126454038577176)) (node (lf 15369347237) (lf 14027432133) (lf 7986798647) (lf 15369347237))) (node (node (lf 110511187370117) (lf 12550856883) (lf 66526426865737) (lf 3490073)) (node (lf 117110136283269) (lf 34638576148511) (lf 6913040483) (lf 3318163)) (node (lf 120409073868947) (lf 113812943986823) (lf 16040730801) (lf 109963242962996)) (node (lf 1035927981531652230) (lf 16040714439) (lf 113643491687329514818043960) (lf 1035927981531652230))) (node (node (lf 96217938927759) (lf 1499191) (lf 1117012018962432152) (lf 3391797)) (node (lf 47832446984199) (lf 140200551866527) (lf 129757741858980) (lf 3285391)) (node (lf 34636696870935) (lf 57729259970569) (lf 811059) (lf 138551351017536)) (node (lf 7315267629) (lf 1728595) (lf 2072701) (lf 7315267629))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e963c784550f21 0xa5614a858b0539 0x9f214ec2590531 0x36606c87a78382) (w 0x7e23d4c401087d 0x1b9a3d5c2ed05ee 0x15d421e47ad8e3a 0x193c365843d8886)) (q (w 0x9b2221c12f0cb6 0x1ebe12785ab016e 0x1ec62e684cd0889 0x1a1a3d9c7230d95) (w 0x1ede32d87b58e46 0x1ee6127812b051a 0x1c7438d47bb816e 0x18ec33881b88e37))) (q (q (w 0x14620dcc0010c72 0x4aa338c58b0b2a 0x22a3dec0f508ae 0x1ce1da807300fa) (w 0x1f62c4858f0c45 0x10bc29a80210691 0x10342fa860b085a 0x58604b81608f7f)) (q (w 0x10fa3e0c7b30cb5 0x10ba3e1c5770b02 0xa323e2c60b0b1e 0x1f2607e87c7849e) (w 0x107a3e5c5f30c15 0x11223e6c40108a6 0x1f4608387cf8b9a 0x170422980fd0881)))) (q (q (q (w 0x162422647d38802 0xcfc2184447888e 0x2bc136444d81be 0x15c415682c50fab) (w 0x161430547d78b02 0xbac17a81f88fb3 0x1f760d381468fb7 0x1e123efc4df0a1d)) (q (w 0x1cec3cb87e188ee 0x1f962f9860e8fc7 0x1f9e36587230d7d 0x1d523f4c5350f95) (w 0x1fb60a387eb834e 0x115421d87e70841 0x160a3f7c4010b3e 0x1e3a381c64f0e06))) (q (q (w 0x1e423f8c78508e6 0x1dea3f9c78508da 0x17a43cb47ed8fda 0x1bd438086ce8feb) (w 0x1fe63da867c8fef 0xc1414a47fb8516 0x173c18282988ffb 0x200638e86c08fff)) (q (w 0x1daa401c2a504dd 0x112a402c7810ffe 0x1c34361480786c2 0x5bc21186650d87) (w 0x202619b842c8ccb 0x111a405c5f30c19 0x16cc3f7480d86c6 0x203e29187928fdf))))) (q (q (q (q (w 0x9da408c7b50d2d 0x86c14548138b16 0xcdc21a421d843a 0x205e1238320902b) (w 0x9a2401c24f1005 0x1842134c2730ae6 0x164430642738a6a 0x192e32586668ae7)) (q (w 0xeb433b86df0d71 0x171c2f2466783e2 0xa6a2f2c78b0f06 0x97413b481983b2) (w 0xc6240ec0cb1037 0xd8c004481f848e 0x10742b884249043 0xa943fd8802883b))) (q (q (w 0x19fc38e870a884b 0x93c2da84248ff7 0x208e2e78298884b 0xc62412c1d90529) (w 0x20a60dd88278f56 0x1f42415c5f703f1 0x12c421747d189a2 0xe841df83a2905b)) (q (w 0x20c610281f8905f 0x1842419c71d0cfd 0x12ce25988358a76 0x1b1c41bc6e30d05) (w 0x20ee210826f1073 0x20f62d5824f0542 0x20fe37487010d89 0x112a420c4f50842)))) (q (q (q (w 0xbf40fc484386c6 0x21162e185e085fb 0x20ea363c6e30d8d 0x170c2f1483b8b56) (w 0x212612381ee908f 0x1d52425c1ab0ef5 0x14ac30841a18342 0x213e400870a909b)) (q (w 0x158a377c7230ddd 0x165c14d48518a6a 0x160421048538b12 0x19de33b81f090ab) (w 0x156a42bc1dd03d9 0x56424b485987be 0x6ec0f74159882a 0x9042b5485b847e))) (q (q (w 0x1924344485d8a7a 0xa94127867f051a 0x217e2da85a11006 0x1592430c5d50535) (w 0x9da431c1ef0416 0x91c0f6486584b2 0x21a60d5832090cf 0x2052435c48d0b31)) (q (w 0x11442f4486d895e 0x21c619e850090df 0x1782439c58104d9 0x17cc311487588e2) (w 0x19cc383863e90ef 0x93c13548798002 0x21f638386b490f7 0x1aaa43fc5c50bc5)))))) (q (q (q (q (q (w 0xa2a440c6c10e3a 0x16ec1508883849e 0x19163238644910b 0x13c2323c25d0139) (w 0x1b04373841b0afa 0x1b8c36846498c92 0x206a373c68d0d83 0x97c0fc481b818e)) (q (w 0x221616d8884910f 0xc6a444c5f50b31 0xca43bc488b85d2 0x170421d47798efa) (w 0x119c2f0488d8802 0x223e373843c88cf 0xa8c3e4c5c10f91 0x224e2fd81f89123))) (q (q (w 0x1aba44ac6e7051d 0x27c0bb46af8dc6 0x1986326866082ef 0x106a44bc1a50641) (w 0x2c43a148998652 0x1b0e361871e8e87 0x18fe320863f0001 0x190611482230631)) (q (w 0x1c7e1378581083d 0x150a44dc3eb0ac5 0x22762b285690786 0x1a3a44fc25904e9) (w 0x75c0fc468f8c9a 0xa8c127826e9143 0x193434248a3816e 0x1a1643c81f08c9b)))) (q (q (q (w 0xa2a339c67303e1 0x63c09848798afe 0x1ad635a83ac914b 0x132c0aac155092d) (w 0x1c7432e48a78bf2 0x1eb4355467f8cfe 0x16ac05b826e9153 0x3b417187ba9157)) (q (w 0x1c0435647bb8b76 0x1d0e05b87428d5b 0x1972456c54109fd 0x18e400048af9002) (w 0x1f0422046398c76 0x10042e080f50f7a 0x225644a84408c77 0x22c620f88af0255))) (q (q (w 0xc5a459c8af083d 0x97c15e43178352 0x170416c8290916b 0x22e62f98624916f) (w 0xa2614885770511 0x1402148c0ef0e9d 0x160422048bb868a 0x22fe0598130917b)) (q (w 0x193e3278687051d 0x15b432f883704d9 0x1a1e1a284348adb 0x22522f0c4750bc1) (w 0x11dc2f448378b82 0x11be23785e8912b 0x2306279883f083d 0x1102461c40b0891))))) (q (q (q (q (w 0x170414986e78dce 0x231e3fc826c918b 0x2312391c7230dc9 0x1592464c2e301fa) (w 0x21a465c5690786 0x115c31d40878456 0x143c2bc861c8457 0xd44261843c8c77)) (q (w 0x15f428748cd88b6 0x128c3e648cf8882 0x234e251841e91a3 0xe1a46ac70d0e49) (w 0x104c22543879102 0x107a088c5d50222 0x4a2440c7a90fce 0x169c21048b39166))) (q (q (w 0x1de63be877911af 0x11023bec8050ea1 0x1df2402c5150fee 0xe0a3bec0e501de) (w 0x1f9c22048a99152 0x16f41a884530f9a 0x15ec14947cd8802 0x1c04392868b0c3a)) (q (w 0x15ee37986f50e1a 0x15fc37186f70a25 0x222c0fc46d18da2 0x1c361908245047a) (w 0x16f422086d11189 0x15ee2bd85108da3 0x108c361c6c30c11 0x222e37186ea8e4b)))) (q (q (q (w 0x1bca41fc83f09e1 0x1f6a379c61d11aa 0xc6c462c321048a 0x1bd638086f491ab) (w 0x52c03a80770d09 0x64c0c18187029a 0x734072829a8327 0x1ba638086e891b3)) (q (w 0xc6c19082430fb5 0x23762c8827691b7 0x126404f88df8c1e 0x1c22470c41b0842) (w 0xba40fc48e38f66 0x173c179829691cb 0x213e427841e91cf 0x1b2a474c5350c19))) (q (q (w 0xca422084f50e46 0x9f2365c4df06a2 0x8944184723813e 0xc8413b827d04b6) (w 0x20c606b8430844b 0x9e2475c59504e9 0x102c41848ed8b2a 0x89e11386249063)) (q (w 0xbf2322c6450001 0x8b414b42fd8606 0x23be26f85108607 0xa7234cc69b0d31) (w 0x137c28948f185fa 0x23c247ac35111e7 0x16f447a48f18b9e 0xbcc2e7829c91eb))))))) (q (q (q (q (q (q (w 0x23e6449862491ef 0x47a445c88b0cbd 0x1ea208fc121000e 0x2f4469412188a6) (w 0x138428b48fb8b56 0x2206200888091fb 0xa5247fc3510875 0x1a6c337490185e2)) (q (w 0x189c2a988928cdf 0x21f434f49038c56 0x189a34fc335075a 0x21f644981f905fe) (w 0x18aa112c2250635 0x48a314c6290b0a 0x21a091c25904ba 0x171c23340398072))) (q (q (w 0x119e2e485e2810f 0x9da315c4691061 0xa8c3d74831819e 0x200e2d088028f5f) (w 0x228a42bc05910ad 0x149447a48a38b56 0x10962d0842491eb 0x22da466c0ef1199)) (q (w 0x168c46948b781fa 0x218e120886291a7 0x1df23ddc2a30f75 0x6a446d477d81ea) (w 0x20162de880491b7 0x15ea31dc5b70c75 0x16f4365457b8b7e 0x190e32180008d97)))) (q (q (q (w 0x24a000c63d0001 0x1964049463d8cae 0x7c633a81f08127 0xeb2110c6790441) (w 0x1acc1d646578d62 0x19d635b83ac8cb3 0xeb233cc6b90759 0x1af420443ad8d76)) (q (w 0x160e38285828813 0x160a2f8c7190be1 0x1c0411045838e3a 0x197e371865e8443) (w 0x18f2336c6e30cd9 0x1a6c334463d8dc6 0x24e34d80928cd3 0x232bc7150cad))) (q (q (w 0x1c5c32c40018e2e 0x194e38386528cb3 0x1a8234dc7070d49 0x1bfc0f846a18dfe) (w 0x19d637f867483e3 0x19e2321c6df0c85 0x1a5433146798dbe 0x195634a86548cc7)) (q (w 0x1ca34ac3b10f7d 0x149436540738006 0x1f2440883128d4b 0xcf41d246b185b2) (w 0x42408080088d67 0xb6407e828c8d6f 0x1aee2e9851c8d73 0x1a3c14646bd83b6))))) (q (q (q (q (w 0xb8c15287c88d97 0x1b8e17e88228dbf 0x13d40ff83bb0ccd 0xabc3ad41ff89e6) (w 0x152c2b243bb8552 0x189c11883088dff 0x1e7a184c5f310ee 0x1ea2380c78d0a52)) (q (w 0x22382c5b308aa 0x14a43b1470783b2 0x1a433247158ebe 0x1ac2332c5a70666) (w 0x224a358c2c50542 0x189428c853903ae 0x13842e5854b0dfe 0x152c0ed85188e2f))) (q (q (w 0x8ec12188e48e33 0x9d211dc3210636 0x6cc27a4243803e 0x106c04f857d04fa) (w 0x20043d685a7083a 0x183c103882a8e3b 0x17cc31342078c22 0x1e36074863e8ebf)) (q (w 0x1a123dfc58f0895 0x43c04e481184aa 0x95c146482b8826 0xa62074c0e9120b) (w 0x17343af490785e2 0x1ddc17c874e9213 0xbc417987588e9f 0x39c095474f8e9e)))) (q (q (q (w 0x15d414640e7814a 0x20043da841f0b02 0x3b4095865d0cb6 0x1d662c0828c8aeb) (w 0x2422485c5f70c1d 0xe72486c4d105f2 0xd6c3d8490f86be 0x202625688089223)) (q (w 0x1e32050c0a10c85 0x454406478d81e2 0xb9c0f88692901b 0xb4c18e41f1856a) (w 0xb9e232842e856b 0x18b2349c1151085 0x14f4405462d8b9a 0x14ca489c7ab1087))) (q (q (w 0xc72299c6570df6 0xd8422246fb8fb6 0x119422449158ba2 0xc143af49178816) (w 0x246e17983189233 0x192248ec57f0a25 0x144a296c52d065e 0x84c477491f805e)) (q (w 0x1ba43874213842e 0x16c426f85df09e6 0xb448f49218b3a 0x248e3308712923f) (w 0x15a2492c5df025e 0x137c27849278a96 0xb9e20582e69253 0x183a495c53d0fb5)))))) (q (q (q (q (q (w 0x13c2496c27b0b22 0xd8428b43bd877a 0x16c426f891e925f 0x24ce1fd839e9263) (w 0x22479c5b111e5 0x119440349358046 0x16c447749378816 0xa762ea829c9273)) (q (w 0x24ee21883c5096d 0x69448182450639 0x1bf4298493d85f2 0x24ac2b545318cf2) (w 0x9144814679863a 0x1bf62e782f31236 0xc6248dc2ef0631 0xbf4313493f85e2))) (q (q (w 0x250e2f988431283 0x240a201c4030835 0x1eac47c49458f56 0xc5a47cc245047a) (w 0x6a433c43178496 0x232a125c24b07f6 0x19e62a588f90a96 0x251e232840b1229)) (q (w 0x147428b822d03f1 0x183c29e858d0bee 0xfd41da451d8c22 0xf141a4494987de) (w 0x18324a5c42f0862 0x8c443e494d8bee 0x2426421890910ee 0x18324a7c54f0a3d)))) (q (q (q (w 0x20d24a8c1f90a7a 0x163428b4835895a 0x1a3c37c49538c46 0x4bc3db828892ab) (w 0x91411e81f88f6f 0x25660b880e292af 0xed24adc7ad09e1 0x32c004495d86b6)) (q (w 0x2586205844c92bf 0x20bc4b1c34b0741 0xe8c00e839a92cb 0x259e1a5839a803b) (w 0x9da4b4c0cb0861 0x104c00442438486 0x14ec25687ca92d7 0x154c183862492db))) (q (q (w 0x25c606e827692df 0x1d4a13dc42b04f5 0xb64146475381da 0xf1c1a4497381da) (w 0x25de0e8828e92eb 0x19dc33986430f1a 0x23c00b808c92f3 0x2362638444802f)) (q (w 0x25ee19980b50839 0x22024bcc5bf12f1 0x11c42f4497d8b3e 0x17c069814892ff) (w 0x260e2e788b89303 0xc6a4c2c5350c15 0x15f4392498785e6 0x152c47c45798af2))))) (q (q (q (q (w 0x14dc2b547258b96 0x434429844a9313 0xc84176895690a7 0x15c00442ed8636) (w 0x26361ee836e9317 0x3f4382498f8892 0x264e47685009323 0x1a7631c869d0669)) (q (w 0x2262090c0fd0241 0x8c418148998b4e 0xc0e205844a8463 0x265621e87f70a1d) (w 0x1f6629a87d90bc5 0x179a4cbc5b91101 0xbe418d446b88d6 0x1d7a4ccc1a50bcf))) (q (q (w 0x171c2f1499b8b86 0x189c1188892933b 0x233a118c2fd0c52 0x1082467c7b30dde) (w 0x73c408499f907e 0x2046144828d01d2 0x121e2418487083d 0x1c224d0c0f50881)) (q (w 0x13842cc49a38f6a 0x10b4010842e934b 0x9dc12e8934934f 0x2bc09549a984fa) (w 0x20e641c826c9357 0x10d24d6c5530c51 0x145a4d7c0db067e 0x172c2ab89b186ba)))) (q (q (q (w 0x26d60e1827c9367 0x26de2e5854b0c45 0x26e620584690fa1 0x9b2497c5d1125d) (w 0x14d440549bb817a 0x6ac0d38162937b 0x26fe2e8844a82c7 0x50a4e0c24710d1)) (q (w 0x174440349c3834e 0x271619e8430900f 0x271e2a884d30c51 0x202a4b3c01d12cd) (w 0x1b2c36945418a82 0x9603880248d97 0x1bb2038c5f312dd 0xf7422549c98c9a))) (q (q (w 0x2c411549cb8892 0x273e151828c939b 0x10c24e8c24f01da 0x10ba4e9c42f078a) (w 0xfd41d2493b9276 0x27424ebc33b13ab 0xf422449d985c6 0xd9c223403d888a)) (q (w 0x13fa4eec11513b7 0xec22549df8a6a 0x278e024812e93c3 0x93c2d282a104d9) (w 0x279e02a81ec93cb 0x202620584651011 0x102c23480d11059 0x27ae1f783a493d3)))))))) (q (q (q (q (q (q (q (w 0x10ba4f3c24713cd 0x1f9224ac495091e 0x173448449ed8932 0x16142c7803c9213) (w 0x27c6127858293df 0x15aa4f9c24f04d9 0x103c21749f5848e 0x253629a894c93ef)) (q (w 0x177a4edc10b13b5 0x27124fcc59f08aa 0x20e421049fb881e 0xf641ed86289073) (w 0x17441b0851e87b3 0x27fe16d828c93fb 0x11aa500c5ed0e05 0x104c403446b8b8e))) (q (q (w 0x281640985e29407 0x242503c47b0bd1 0x15a2048c3f900de 0xf6c2b24a0987de) (w 0xcf41cd4a0b8ad6 0x1122506c35b07de 0x164c27e4a0f8822 0x27ee06289fa9423)) (q (w 0xa52133c2670b05 0x76c14d4a1385e6 0xd401b8852942b 0xec426c40358baa) (w 0x230e2ea88c290a7 0x285e2e78305053d 0x14020aec15d0579 0x2dc3de44298852)))) (q (q (q (w 0x286e3e1828e9433 0x111c224836b12d5 0x96c13a496b8ba2 0x8e40f64a1d8386) (w 0x174c14b4a1f83ae 0xf7c01b83729443 0xd2a511c39b074a 0x145a215c0210856)) (q (w 0x174449b45178b96 0x152c2e5851e926f 0x289e27086bc944b 0x28a605580bf0c89) (w 0x191e20780cb0c8d 0x177a4c1c2fd1305 0xa32515c2b10b42 0x3d42e08a2d8f86))) (q (q (w 0x26aa517c7b30f6a 0x104404649ab8322 0x1634306408d8b9a 0xa3c01884409463) (w 0x1c4c384868f0f66 0x248c2ef4a3381fe 0x10043524a358256 0x23d43fb843c8d4b)) (q (w 0x11944b047f786a2 0x248e491813092c3 0x4760ec809b0239 0x277a51bc53b1015) (w 0x69c18d4a398386 0x102c23289c49477 0x152c2e588b8947b 0x151425c8628947f))))) (q (q (q (q (w 0x290e1e383469483 0x253a522c5cb0c4d 0x152c44e494f83ae 0x1bee0d386fa948f) (w 0x10ca098c19b0261 0x15445044a49867a 0x292e23a85e89413 0x1154526c2a50bbd)) (q (w 0x1c4c326826a949f 0x4fc033847894a3 0xbcc40f4a538286 0x295e258860e94ab) (w 0x29662e782f31171 0x156a501c1031405 0x296e2b2856b07b6 0x184252ec023068d))) (q (q (w 0x10c4524a5f8a7a 0x201e2368806914b 0x27ea215c3c50855 0x172c2f149fb88e6) (w 0x280e2368a0294c3 0x24e2479c52311e5 0x148c49849398a46 0x1c662e587189263)) (q (w 0x28324fcc5b313f1 0x129c34a4a0d88ca 0x1ae62e086b88d2b 0x2482358c1950d61) (w 0xa9c4b949218a46 0x26862e089a092e7 0x1a9250cc2a31431 0x173c4a146a588a6)))) (q (q (q (w 0x19e62e586789287 0x14b2324c5a70c91 0x15bc2bc452d8b46 0x15e62d9897c8adf) (w 0x28ca467c5bd119d 0x2ec332497d8b82 0x8c62e782308ccb 0x136a50dc5c11435)) (q (w 0x147a26bc4d70766 0x1a9226dc51b0b0e 0x127c296451b8b4e 0x14b622a85788a3f) (w 0x227a2bcc0590011 0x1c4ac46a58376 0x2b405049598006 0x12c406e88de8143))) (q (q (w 0x3761338420815b 0x106a133c1b704dd 0x16142f14387870e 0x12ac3074a338c1e) (w 0xf1c3084a638bea 0x1ed43d98a1a94cb 0x13fc1e28a5c9437 0x1f6629a87d909fa)) (q (w 0x16a413789c909e9 0x24662e789189393 0x1f0609587c10f51 0x85c10a88790a21) (w 0x137c1a8850e842b 0xaac07a812c842f 0x21e62f98a448a23 0x29162f985cf0b31)))))) (q (q (q (q (q (w 0x297608581030011 0x1b7632c86dd0989 0x299e2de83510881 0x10ba4afc0df12bd) (w 0xe2e4af84330716 0x1c14471c8e313f1 0x1e9e06b87a694d3 0x13cc535c4df0f29)) (q (w 0x1b3429587ad143e 0xd343cc843d0c1a 0x1e6c02084c30c5e 0x1e4c2ce87ab045e) (w 0xc64190813703aa 0x15437d875501fa 0x14a4004895703f2 0x96c3b781b30376))) (q (q (w 0x9f43c9859104ba 0x35c4da827710ca 0x11cc3c284510f4e 0x11d43cb84690f22) (w 0x29b6317879a8df7 0xbbc0e981370529 0x29c6317879894df 0x48a539c0d704f9)) (q (w 0xec13b89a90c56 0x7840a48145034e 0x48e53986fb01ae 0x9dc12e89e70011) (w 0x48e09187a701ae 0xee01d803f088d 0x78607784bd087d 0x18ae32286a706b1)))) (q (q (q (w 0x4bc095802b016a 0xcc421046fb81ce 0x1a8c32c8001016a 0xa24074803106b2) (w 0x1ecc4d086fb02fa 0x12f434786611002 0x29a4389870b0e12 0x3bc2cf840113f2)) (q (w 0x66409743318556 0x122c26a465981de 0x1bee24584d88d47 0xa6c3d3c1d303f1) (w 0x26a62c285910bee 0x29ce2e080f50f81 0x29d629d83f50ac5 0x15ba53bc6450759))) (q (q (w 0x1934381827109d6 0x169421186c90d7e 0x13ae489881e8847 0x12d21e2c3c514c9) (w 0x15be30686110bea 0x79a489c5b51499 0x13c200dc1ed0036 0x43446148a99152)) (q (w 0x293622b87a89187 0xdbe4b5836f088d 0x9ac13680130371 0x1b8c0e988868027) (w 0xb144dd46e3852a 0xc9453b49bb8b56 0x174e2e98a14864b 0x28562c685950579))))) (q (q (q (q (w 0x170415180f50519 0x200438f4a79849e 0x1c7e389870b0c9a 0xdb253dc1cd0a41) (w 0x2dc096436d806e 0x29fe330812c94fb 0x160614785811341 0x2a0608180c50289)) (q (w 0x2a0e01080970011 0x3d43acc7591341 0x1c243d987130d1e 0x80410184f2950b) (w 0x2a1e08384468407 0x2782544c58b04e9 0x3440a149e1807e 0x13e02781468287))) (q (q (w 0x100e194849b0805 0x2a2e07580f30c89 0x3d401580290b01 0x2a3601886448b03) (w 0x1a1a0a8c2b902a1 0x11e40a342b981b6 0x50e0d5814288f3 0x28d20f4c1cb03d1)) (q (w 0x1a1e2d9819901de 0x2a2c32283570881 0xcbc1de841a951f 0x2a460cf804c877b) (w 0x19d633a86d90949 0x23c1f0807b06e5 0x1b6c252407b873e 0x110421d8a8b090e)))) (q (q (q (w 0x10841dc87090f66 0x1c2c4008401083e 0x2a4e23e83a087c3 0x2a562a585cb10ed) (w 0xd621d5c3ab0949 0x191435383ad0806 0x227c00f80e28807 0xf4c32b40e390ca)) (q (w 0x121c25283e10daa 0x100420f84210772 0x18f21f0c70b1002 0x95c0cd819702a2) (w 0x1954322804d01d2 0xccc2c083ad0cc6 0x144424383b90652 0x167c20f84210f7a))) (q (q (w 0x115420089a107a6 0x14462d980f5149a 0x1d52353c2f910f1 0xdec34f4879834a) (w 0x110409683d30022 0x10841dc8a4d090e 0x9a21bdc401083e 0x6d4134416b82d6)) (q (w 0xac548469f8586 0x137c50083e09523 0x19141ac819b04a6 0x4b451a802b009a) (w 0x1954545869b0882 0x16cc25f83ad0d6a 0x1c243d987130cc2 0xccc243841f0772))))))) (q (q (q (q (q (q (w 0x100405b84210652 0x11544fc870b1002 0x1f943c043598b3e 0x87c47743e18efe) (w 0x121e1798298843f 0x1a6e17482ef03f1 0x21943b742998532 0x152c27085168f03)) (q (w 0x2a5e2e784869403 0x195c350834f0669 0xee425286d50db2 0x127c24d86b4866b) (w 0x126e29a8504869f 0x6121d5c3a70755 0x1a720c2c2190436 0x86e20f84210772))) (q (q (w 0xade24282b70be1 0x1e6c242c7e50f31 0x1dbc48c8754894b 0x195e3f487928be3) (w 0x1d7a2f8c5f10f35 0x18f2350c5cf05e6 0xbcc313463d81f6 0x1dbc3bd86d58b9e)) (q (w 0x13042f887988db3 0x13f254cc4b9097e 0x161c27e4a9b8b1a 0x186e30d8702953b) (w 0x186c482c0fb1209 0x138427e425784ae 0x1da435387648c37 0x1cea353c74d0eba)))) (q (q (q (w 0x1bf43b74a9f8fd6 0x2a860d587488dfb 0x19da089c1130529 0x1bf43cd42d785ae) (w 0x80c16846fd8ef6 0xb4635387668407 0x1d92353c5cf1281 0x2a3c1d649418a96)) (q (w 0x107c20d80a5065e 0x16cc2cf840112f6 0x152c4a94a8f88aa 0x12e437e49538b96) (w 0x1cc454f85e69547 0x87a2f3c7370e82 0x14bc4088677050a 0x95434882030c12))) (q (q (w 0xd5c2c186390c86 0x1c6c3d680f509be 0x63c169831a8407 0x1604018812f0512) (w 0x16cc3cc82030806 0x198434780f504ca 0x26844bd86ef0e26 0x29405887090f66)) (q (w 0x200420d832f083e 0x100415589f90e16 0x12243bd84550b3e 0x268419783d30dba) (w 0x1c2440087b30836 0x179c15589f90e16 0x11542cf84011546 0x9643528230843f))))) (q (q (q (q (w 0x24e0a580928463 0x1ecc44c8a8f0661 0x27e438587091002 0x11542d984010556) (w 0x12e439d86fd050b 0x87e10f84bd0982 0xc7c198c5fb12ad 0x100e39a8a9f0daa)) (q (w 0x2dc3a189990e99 0x1c2c51587608a5f 0x100c297841f1002 0x16cc2cf84010e9e) (w 0x80c4a0440388aa 0x1b7417c84890c52 0xcbc1e987670e9a 0x268405b80b1014a))) (q (q (w 0x1bbc4bd841f0836 0x1c2434788010f66 0xaac4fc87130e16 0x167c20084030e76) (w 0x87c25c84550b66 0x2dc4278a2a8407 0x167c3ae87370807 0x1da420187408a5f)) (q (w 0x2dc3b046918b3e 0x1d940e688ee8e37 0x16442a5854511ce 0x1d6c17986d50c52) (w 0x2004377870b1456 0xa1438d841f0d7e 0x80c26084bd0e76 0x100410f852f0d22)))) (q (q (q (w 0x12e422a85b30b3e 0x49454f82ec8407 0x25f2142c203043f 0x1dea297c24f054a) (w 0x14bc5144285850a 0xa16142879a8e63 0x2274523855303bd 0x19c013885b10ce)) (q (w 0x22641d687850c8a 0x91c27288010a3e 0x19c42d88268a3f 0x254c3ca4741848e) (w 0xd343a0878514ce 0x147c36687438882 0x2ec054823101fa 0x11542008aa10dfa))) (q (q (w 0x2a63cc82ed0b66 0x16cc37e80fd0e85 0x167c20f86bf0f66 0x2a6054840108aa) (w 0x191438c83570f29 0x1b6422083ad0b1a 0x6040a5806d0ede 0x1c2c0b6816f149e)) (q (w 0x200433286690f66 0xb3c39786c90d7e 0x2a840d680bd11f6 0x167c200818f0ec2) (w 0x130425c84550b66 0x1f9c53340bb897a 0x1e6405d88168303 0x130425e84b90152)))))) (q (q (q (q (q (w 0x1dec3cd8203050a 0x2ee0e189928153 0x1e4a101c8790e91 0xa1604f8231936a) (w 0xaac37e451f8152 0x200438589f90e76 0x167c200851f083e 0x1eaa28fc4b908aa)) (q (w 0x1c6c39d46658a72 0x13fa3a1c51f0e33 0x295439a474d8a72 0x16cc2cf8733149e) (w 0x1d360df874c8e67 0x28ac1558a550eb5 0x200438589f90e66 0x147c3488743083e))) (q (q (w 0x11542d9859f0802 0x1a4605e8aa08a3f 0x1540ef47338ec2 0x14e40f781e70dfe) (w 0x1ccc1904743837e 0x147c14282470eb7 0x14e4282475d8152 0x1a3c3e44767837e)) (q (w 0x4e40f747698e26 0x1e4c12382310386 0x182209cc76105da 0x17ac036806b0a62) (w 0x5bc26084bd0e5e 0x1fac0d686d9059e 0x1b625c818f1542 0xbdc3d587430ee1)))) (q (q (q (w 0x8c6123831f05e6 0x19a4118806d0f31 0x293c36387210d92 0x107c400870b0272) (w 0x167c2d9840108aa 0x2a428f875d0f36 0xea4262406d8ef6 0x2dc39d40a9874e)) (q (w 0x20a412d89568273 0x1b2118c27d04ee 0x21f2036c79b09d6 0xc1c4d6431f92de) (w 0xc7e409831e874f 0xc262c5825b0611 0xc240dd807110f9 0x219413b827d0b16))) (q (q (w 0x1b6036877a80e3 0xaf414b81890239 0x173c37181f904be 0x11542008730823b) (w 0x191401584408313 0xacc05280ef0cb2 0xea622a85b30802 0x22dc4828a8d0881)) (q (w 0x1b741d682d901fa 0x14c631a87988a3f 0xbfc0fc460980da 0x1d52334c3070cb3) (w 0xc7e42185f3063e 0x1e6a1a9c3530881 0x12e42608721863e 0x147c25e87208e63))))) (q (q (q (q (w 0x1c2434787b30e62 0x1e0415489f90e26 0x11542d98401013e 0xccc304806d0972) (w 0xaa43b744bd865e 0x147e400870b13f2 0x167c20084bd083e 0x13d225ec06d08aa)) (q (w 0x147c20d44f589be 0x11542cf8401097a 0x26f43b844bd80da 0xa1420f451f8eee) (w 0xaa44fc870b1002 0x167c20084bd0a3e 0x12f6304806d08aa 0x12e425e89430f35))) (q (q (w 0x2a543ca44bd8c12 0xf4c1ea87df0a3f 0x137c28f47218972 0x1c8436e84890b06) (w 0x18242d986b90972 0x1b8405487090dde 0x1c2c400841f0312 0x1ae420084550b3e)) (q (w 0x1c4c347876f049e 0x1b425e83bb13f2 0x2a625e87610f26 0x1d221a9c0ff06a5) (w 0x23a405441a18342 0x2a63cd86090be6 0x12cc30884ab0769 0x1d2417e85510a7a)))) (q (q (q (w 0x1c2c400841f017a 0x1d7c3b082af13f2 0x11542cf840110ee 0x182425e80a90b9e) (w 0x1b63cd84b900da 0x2a615982a90e69 0x10044d082ab11c5 0x179c3b783bb88aa)) (q (w 0x120c36e83d30c6a 0x1912244c06d093e 0x4bc07380b50b02 0x3f422a85b30f7a) (w 0x14441bd40e78556 0xa24018863f016a 0x1ecc073817d120a 0x1c4434786611002))) (q (q (w 0x27e4389870b0e12 0x16cc2cf83bb0556 0x1cec073c0fd08aa 0x13041d686b50ede) (w 0x12240368483093e 0x1b424c87e50f32 0x12f624c860e8913 0x126442586350909)) (q (w 0x179e31a877a8a3f 0x147c3f28799102e 0x129228fc4990e92 0x1b424c851f0946) (w 0x20143ca44898912 0xa5c07281cd03b6 0xc143ff83d307aa 0xc162e787550dba))))))))) (q (q (q (q (q (q (q (q (w 0xea228fc27f0df9 0x1c4c38486610f66 0xacc34389f9016a 0xc1426083ad0a3e) (w 0x11542cf8401093e 0x96403684830972 0x1264252873b0912 0x1adc478430580da)) (q (w 0x227c1d4c1bb0382 0xc162448305094b 0xbf404d8707052d 0x5d413e820911e2) (w 0x3642e7825902f2 0xeb407386dc8137 0x1b4241849f069e 0x1d82073c3bb07a6))) (q (q (w 0x80c2f34179860a 0xac40c78a3501de 0xac02642098b66 0x4b40cb83290666) (w 0x3bc095837b0882 0x120c1a786dd0ca6 0xae2008421093e 0x285c28781db0f29)) (q (w 0xb1c136824d0afe 0x1d5407288170ef6 0xf4c1ea84c10882 0x1ecc37782090056) (w 0x1dbc330864d1002 0xac4389870b0e12 0x1cec38c8a2b01ce 0x11542d9859f0802)))) (q (q (q (w 0x1b4251817904ca 0x39e31a884a809b 0x22104c1091049 0x205a060c0c1019a) (w 0x128c3a4804d01ce 0x7e2026c5e700da 0x18f2066c2390482 0x5431f890502a2)) (q (w 0x93c0c4826f0842 0x167c20082a50a5e 0x1a3c38884550b66 0x1c2c40087130c9a) (w 0x3d41bd40e78cc6 0x11542d9859f0a22 0x120c54c867482a3 0x167c20084210772))) (q (q (w 0x200438487b302a2 0x1c4c34786610e16 0x11542d98a2b0e22 0x12e42f841898562) (w 0x3bc4d542978f32 0x1ecc0a88189052e 0x1c4434786611002 0xac4389870b0e12)) (q (w 0x16cc39d87191456 0x5e4132806d08aa 0x212c4c34151809a 0x26dc53541898ef6) (w 0x20042f98657077a 0xabc4fc870b0f5a 0x10043a486750312 0x120c24c84550b3e))))) (q (q (q (q (w 0x13043b7817900da 0x54402687990be2 0x84c33342978972 0x1a7c3ca831304a2) (w 0x1e4c2a582d31376 0x1d7c34c864d0dde 0x1c4c38487e910ee 0xabc162819513f2)) (q (w 0x2f425086a10ef6 0x173c2f884c1052e 0x126425c85b30ede 0x1e640bc806d0906) (w 0x28a42104195809a 0x1b7426283b90dc2 0x39c36b42138906 0x167c10983ab0db6))) (q (q (w 0x100422a852f0906 0xbb2073c70b1002 0x39c35c877b1096 0x1a3c12782a50e92) (w 0x130435a40e78e26 0xbb431e87eb0c7e 0x10843bd801502d2 0x12844dd880304da)) (q (w 0x193440080e7017a 0x93c389870b0e22 0x65448982a50a5e 0x167c200804d02a2) (w 0x5e4036848308aa 0x3bc0c88a34809b 0x227a036c5b30562 0xbec0fc40e78386)))) (q (q (q (w 0x1343cd41518602 0x5a6432876a809b 0xc6411b823f0239 0x167c201411d85e6) (w 0x17cc08e898682f3 0x3d41558a68832b 0x22e41f184d48427 0xbf437142518ebe)) (q (w 0xbee29e87ca852f 0x15743084301852e 0x13b415b8702860b 0x6ac17642b78c8a) (w 0xeae29d860c8357 0xeee26584d30769 0x9bc1368267056d 0xcc418c42b78842))) (q (q (w 0x1dec179870d023a 0x1cea08ec76f086e 0x13408e83318426 0xea61d4827c823b) (w 0xef63b7852d013e 0xef407288f70ef5 0x4cc17643bd8ede 0x26a1d4c8f70752)) (q (w 0xf8204dc84b019e 0xea404d87470946 0x1d841de84990ede 0x1e4c19487848137) (w 0x1dec19180bb0e82 0x1b3404f88010836 0x167c20087a90a5a 0x1dea05dc4550b66)))))) (q (q (q (q (q (w 0x2ee05d80fd043e 0x1e6417684a31541 0x5d21d4c4990fca 0xea43bd417582a6) (w 0x13408e809b0176 0x1ffc3aa409b8ec2 0x1cec3b780ef04b2 0xacc53440bb81ca)) (q (w 0x26c026873b0176 0x2ee02683310ec2 0x1e0208ec059073d 0x14b415483a9813e) (w 0x28dc1dd43bd94d2 0x27c18fc755063e 0x27e43858801083e 0x12943b782a901fa))) (q (q (w 0x167c2008799077a 0x26c05d863508aa 0x121205dc761009a 0x2ec04d86350932) (w 0x18fc1a787988137 0x9bc1aa80150fca 0x1ffc0ed824d0f2a 0x1264158877b1202)) (q (w 0x1084389864d02f2 0x16cc515870b1002 0x1d542cf84550802 0x86e00a821a8177) (w 0x1e5413782b706a2 0x1ff43ff81db049a 0x115420084210b66 0x289c3c9434f8b3e)))) (q (q (q (w 0x18d41a743bd8f2a 0x3ac21d87550176 0x1ecc07280ef01e6 0x29a43b7864d1002) (w 0x84c389870b0e12 0x1c6451582b102f2 0x11542d984010e76 0x2ee04d8265009a)) (q (w 0x3ae47d8aa1102d 0xdca049c2530125 0x92079c3a1147e 0xca43c98541038a) (w 0x108419180f30f0a 0x4dc09983b30762 0x6241288733035a 0x1740758799130e))) (q (q (w 0xbcc10481010012 0x1dbc40085cf020a 0x29a43d482a50d9a 0x167c200843701ca) (w 0x1dec13284550b66 0x3ae11f8318804b 0xa943b782f3052e 0x3ce012877b14d2)) (q (w 0x2402e81bd03dd 0x824243823f04c2 0x1dec2e782f3052e 0x3f410f4025804a) (w 0x3cc012876f020b 0x28243c240258ef6 0x12ac44c83b501e7 0x90425987930932))))) (q (q (q (q (w 0x2f43a488e905f6 0x1c2c40084550802 0xa5c2f982af13f2 0x86a0c4c76f01ca) (w 0x108420f826f056e 0x1dbc07283008437 0x20040c4841f0932 0x115431a87990e16)) (q (w 0x29a42cf89f90802 0x26c05d8025055e 0xdd423c4189809a 0x27c060821b00aa) (w 0x100421b841714a6 0x11542d9859f0bae 0x3ec4dd87490342 0x18d40c4824f01fa))) (q (q (w 0x20043d9843b005e 0x1c2c38480e50c9a 0xabc4fc8a690e26 0x16cc20080bb004a) (w 0x9604d804d08aa 0x3943be874f1045 0x9042b2402f81de 0x246c472404d8a96)) (q (w 0x2ee123809b8632 0x943cd41898d4a 0x86e1998a76804b 0x87e2e985950d79) (w 0x892120c62f0049 0x2a7c11242538406 0x1dec04f82530162 0x3d41558a34844b)))) (q (q (q (w 0x2a7c43282538ede 0x167c40b85b3031e 0xaf43d3429788aa 0x26a43aa87db1202) (w 0x1a940718095012e 0x94c43c841704b2 0x167c0c78a9f0f32 0xa5c40b84550b66)) (q (w 0x130c120822501c7 0x7640894225804a 0x1d84112877a8227 0x89419883a8844b) (w 0x94c12080e284a7 0x126429588c081c7 0x10c1148866852f 0x17dc094831903f2))) (q (q (w 0x183c0c7824714be 0x246a15bc775102e 0x183c2fb81f912ae 0x198415b87990d4a) (w 0x1ea44cb86d30932 0x167c071873b01de 0x90401284550b66 0x894198822504a6)) (q (w 0x84c04f816881c7 0x2404a89a884a7 0xade12c82430c1e 0x126452f81510226) (w 0x219422a859f132e 0x25c15e81f885f7 0x44c14a800903a6 0x90c0dd81511352))))))) (q (q (q (q (q (q (w 0x3944328259113e 0x3340f6409785f6 0x1de42fb81d900b2 0x297c073860f056e) (w 0x1b3424c880102d2 0x1d4407787a9132e 0x94c120877f012e 0x38c39b82130ed6)) (q (w 0x11542d9859f0802 0x25e3b08225004a 0x70c50e895703dd 0x1fac46a875481c7) (w 0x940a8c4c30227 0x28ea0b4c77b012e 0x7344f34225918a 0x97434782930012))) (q (q (w 0x9dc36981c1049a 0x3f44c882e304fa 0x94e2d987eb0f02 0x826352869b0411) (w 0x1e4c03c814b0435 0x238413981870306 0x128424e866f1002 0x14b436986cd0932)) (q (w 0x1dbc07e899105c6 0x243cc80270412 0x90455087eb0e5e 0x94c04f80c301a6) (w 0x167c200818f035a 0x5a404b802508aa 0x1540f24079902e 0x1e43bd409783aa)))) (q (q (q (w 0x341c140798ec2 0xc92006c32b0842 0x200400641698656 0x3638886af0e16) (w 0x1e6012863300f1 0x9c20c1c7eb0e19 0x13dc2bf85330596 0x1ba4364864d1082)) (q (w 0x1dea104c4210d8a 0x9426186330306 0x86e515873a8307 0x94e21088010e16) (w 0x16cc2cf84010272 0x1dba149c07908aa 0xa4e14981838306 0x27c05e81a1027d))) (q (q (w 0x167c38c8252827f 0x91c44b425384ca 0x540b588be856f 0xd641bd8a8b0022) (w 0x11542d9859f0562 0xee41d6841900f2 0x198401284bf0976 0x1c2c40087130c9a)) (q (w 0x16cc51587090f66 0x19d439d807908aa 0x9425f84bb0772 0x4612081830526) (w 0x1e400881790e75 0x60c20085b308aa 0x82413987928023 0x1e1403381ef0366))))) (q (q (q (q (w 0x87c3ca835106aa 0xd343d9870501ca 0x1fbc250849d0d7e 0x91c3998aa10842) (w 0x18cc3bd87990e1a 0x9422a859f0802 0x904008807904ca 0x1004129876f0932)) (q (w 0x5ae03c84550b66 0x60e4c285351535 0x82600d81cb03cd 0x1844174820b03f1) (w 0x219c0f781d30632 0x1e4c194878500ce 0x1e643bd82470306 0x126412080250c66))) (q (q (w 0xef2129c16b0646 0x100421d834d06a2 0xa4e19484550b66 0xac454988a50e19) (w 0x18cc39d877b0f0a 0x1ecc21d834d0526 0x86c38987090cc2 0x100421b841704a6)) (q (w 0x9422a85b30bae 0x1064191801100f2 0x156a0b5c76f02d6 0x2174431825387de) (w 0x74c18c82e903f2 0xd443c2806703da 0x10ec1a6821f0f2a 0x14b435f80e50f66)))) (q (q (q (w 0x91c3868733083e 0x1004319877b0f32 0x184c22a85b30b3e 0x4403c8265004a) (w 0x5e439d816b0482 0x16cc22a807902d6 0x294a008c76f0802 0x27c20b873b0342)) (q (w 0x19141db83ac82d7 0x1abc0b4800d0702 0x13b434e400d8e22 0x108413783b9002a) (w 0x5ae05e816a82f3 0x175c21b800d02f2 0x1b7c400864d0a5e 0x18542c184bf0976))) (q (q (w 0x29e4482870b0802 0x1864146843901ca 0x16cc12782a5004a 0x4448987130d1e) (w 0x3603c859f08aa 0x394006816b083d 0x10dc30c828d14f2 0x93c15285b30bae)) (q (w 0x1b7c38588010802 0x115448987130d1e 0x9400880790b3e 0x1dec54f8816801b) (w 0x18cc389868f0dbe 0x167c4898213004a 0x4403c800d08aa 0x128c16786c2801b)))))) (q (q (q (q (q (w 0x2c439d401191f6 0x5a421040258e92 0x5ae1b681ec80f3 0x146203cc80100f1) (w 0x22bc3de41798a9e 0x19d2109c4010842 0x60444c4241865e 0x1b041bd41818802)) (q (w 0x1a2434688010cbe 0x23ac45681f88527 0x7ac0f78223143a 0x169c4cf42fb8386) (w 0xe042a2889a8603 0xa32192c351042e 0x2a444d0432b8d12 0x197c360812b025a))) (q (q (w 0x1b4a198c2a701ea 0x674109434f94fe 0x290a1acc0b1054e 0x8628084ff0042) (w 0xea62c3858b04f2 0xd5e1ab81d10da1 0x4761af83ef0239 0x9f412d81bb03f1)) (q (w 0x1a3407443b184ee 0x3a615386450662 0xa5e0d9809f052d 0x204c26f860d0c1e) (w 0x178c3ca85851512 0xede3c985a710fe 0x70c13c858b0bc5 0x128c0cd88b28773)))) (q (q (q (w 0x2439780c70e92 0x10c02c806100ca 0x1dec2d180f501c6 0x27c20087990ede) (w 0xef641f841a818f 0x3a4018868d0511 0x19540ce89cd0662 0xccc20c83ad0cea)) (q (w 0x3d422b8401065e 0xc6018828881d3 0x1b0437a87270c75 0x12fc2a3843b0d9e) (w 0x119c3b7432f86aa 0xd5600687970663 0x178a1eac00d0f2d 0x256a1d4c1c30752))) (q (q (w 0x14ac1de43e18c0e 0x1bbc19484df064a 0x226436286ad0d7e 0xce428243258802) (w 0xbfc06643bd8a6e 0x106624584b48807 0x70c4da88eb0041 0x10ee31887988043)) (q (w 0x178c23cc5c30f35 0x1b32242c43b0907 0xa5c30643e187c2 0x161430788131512) (w 0x12ec07442978b4e 0x1e4c26f829681d3 0x178c43f84010f2a 0x161c51c85e908a2))))) (q (q (q (q (w 0xa5e1ea84850bc6 0x1e4c19284a30e91 0x1e641d485a31062 0x105c3f084770f2a) (w 0x11442f1858b10fe 0x66c45843a98bd2 0x219c0e6857a88ef 0x130c44e80590a8a)) (q (w 0x1d540dd800905a6 0x90c544881b0632 0x91c2f1858b112e 0x21fc3ca84df09ca) (w 0xa0423b872e890b 0x1c0c3aa88ef11b6 0x1afc26186170dde 0x9425188d3132e))) (q (q (w 0x100426f84850e92 0x21fc3ca84510b82 0x17a420b843708f6 0x120c3cc85ed0b46) (w 0xee2140c73b01ea 0x11ec1408793018e 0x11441d4873b0ef6 0x9fc21b84170bd2)) (q (w 0xa5c1ea83550b82 0x161447483b6818f 0x31c2f485e308a2 0x24ca063c3d50802) (w 0x6bc1b9828180ca 0x10ac25a87db0766 0x5c41e5853d12b2 0xc64306881311d2)))) (q (q (q (w 0x28cc23d85850642 0x17a42f1877b048e 0x31c3b0417190fe 0x6041f08a66818f) (w 0x19040ef429789be 0x15ac1c984fc86ab 0x1b3440080dc8753 0x16ac2008a670a36)) (q (w 0x37626f832908a6 0x19c41ef80cd02d5 0x76c2e9821f04be 0x87e0db883c82d7) (w 0xdca1dbc0430259 0xee61d083a507ae 0x1ecc32f86c706f5 0x1ebc1bdc67d0d06))) (q (q (w 0x18c43cd43e181ea 0xae1e9802a88ef 0x13c2242c4ed0841 0xca406e81810c06) (w 0x1b343d685ab09be 0x20e206ec40114ce 0xfd42b541818b56 0x5f43478890890f)) (q (w 0x107c44088b10d92 0x3bc05b85ab0802 0x2934015841e8913 0x1ecc32f86c71342) (w 0x1dca015c67d0d06 0x4fa24fc5bd0b82 0xc0618088a90086 0xf8605b85ab07c1)))))))) (q (q (q (q (q (q (q (w 0x3d42e084010055 0x178c2e184768057 0x1e643bd83d50943 0x131625183248983) (w 0x1cec2628aa10e19 0x1f8c2f444c58b56 0x144643f879489db 0x131600684ed098a)) (q (w 0x131626285bd0a21 0x108e25182cf0845 0x1d2228cc2650eb5 0x91c28c88690846) (w 0xca420085ed0847 0x29843cd451b849e 0x131439d876f0a36 0x146c2e0876e8a37))) (q (q (w 0x3427684c50f2a 0xca42d583008a37 0xc9430184228603 0x1dbc12780fd0602) (w 0xd4406e80e50e76 0x13142d584010652 0x37628d84df0b7a 0x1f8c180c5e907a9)) (q (w 0x1304063800d01ba 0xb340f840dd87aa 0x2934147821902fa 0xa8c53c8a190f5e) (w 0x1a3c2e0824f01ea 0x1ecc364864d0cc2 0x63c190417d8d7e 0x1004381865b1432)))) (q (q (q (w 0x107a192c24f0b56 0xac0be87af0c0a 0x1dbc15183250bda 0x1e542de84df08ce) (w 0x16ac200824710fe 0x2dc1ea84c1061a 0x9c2015c0c701ba 0x14ac32684ff0366)) (q (w 0x23ec16780110d92 0x37612385188023 0x37443480110e91 0x100439d876f049e) (w 0x161c23382470b56 0x17b43cd40118bc6 0x31c3c988470022 0x4601583d50982))) (q (q (w 0xb4c17182030635 0xf8414982cf14f2 0x119c3b780f50546 0xf5426085ab0b72) (w 0x31c00880b70056 0x463cc83d50906 0xa3c10c820103e1 0x4422883008057)) (q (w 0x6e400783828023 0x60436282c30d5a 0x93c2d5883d0842 0x90420f40dd8542) (w 0x20cc40089bb0842 0x5419a417d8b56 0x9bc210841f0882 0x20cc40086c11376))))) (q (q (q (q (w 0x100414686890d1a 0x87a00ac24f0b56 0x1b2c3d441818666 0xb6c0be832a8373) (w 0x93c20084bf0976 0xa844ff41f18542 0x14f40fc421f849e 0x9c625e88808483)) (q (w 0x22e2161c2d505ad 0xb562e58559060e 0x52112c1a70449 0xa842e084bb05b6) (w 0x21a411b8206802b 0x25340668a0a840f 0x19343d742d78a6a 0x29340dc830f0da6))) (q (q (w 0x170415680b714e6 0x26a180c0f5049e 0xe1a04dc2470a7a 0x7c400a43078932) (w 0x1ea0f8c0f5002b 0x299c288407b80ca 0x100410f868d0d82 0xc3e233876f0b72)) (q (w 0x1d541f6830702e9 0x18c004872f0e92 0x4fc021805d00aa 0x2f404f85ab0342) (w 0x3fc51483ad0e32 0x994200830f01ca 0x1dbc25d84bf0986 0x18e1ea80c708ce)))) (q (q (q (w 0x3fc369868f043d 0x1004031816906a6 0x12ec25f80ab0b72 0xf5406384670ede) (w 0x2dc1ea800d09da 0x162c04e4063818e 0x1d540a985e30b12 0x17402a80090e92)) (q (w 0x1c6405e809f027e 0xb6c0dc80e501fa 0x119c3b7824f0542 0x31c2dc83d504ca) (w 0xfb4025406380c6 0x19441d683830702 0x5f431c86450d56 0x93c0b480dd0302))) (q (q (w 0x3ec21c804b8542 0x12fc25d801501fe 0x442ff80c70802 0x2212055c0630b72) (w 0x1c9c2c1861d0a1a 0x1b3436085ef0d1e 0xcbc446804b0da6 0x3fc07d851106a2)) (q (w 0xb6c27680ab0372 0x494198824f0542 0x31c2d5800d0802 0x16e400883d50bfe) (w 0xc02025c73b00c6 0x31c025833103e2 0xf5403185b90bfe 0x196c09540118022)))))) (q (q (q (q (q (w 0x18e2c288e88097 0x461ea80110905 0x13b2031c0630bc5 0x24c03c40ab8bae) (w 0xcbc36986cd093a 0xb8c3e987cd06ae 0x89405e875501fa 0x31c2d584010e92)) (q (w 0x1cec3bd83510b82 0x1dea03cc3310156 0x1e5439d80791382 0x7aa03cc48310fe) (w 0x228c0e680430366 0x1984326828f025a 0x100421f86d30d1e 0xa8c07a824f016e))) (q (q (w 0x91c3ed83188157 0x66c46d872e81bb 0xa8c05b85ab1162 0x10043aa8749097a) (w 0x1d5415b84c301ea 0x3ee26185e30b0a 0x1704055877b018e 0xcc424180c700f2)) (q (w 0x18941f1875e80f3 0xd3c3d440ab8be6 0x4fe0d4823a81ff 0x5a626182e30371) (w 0x27c20bac64d04d1 0x153426d417d8b56 0x68629e87aa8303 0x10820f8c5f50c1d)))) (q (q (q (w 0x193440088a309de 0x3d43d486d30d9a 0x8ee05b85ab0802 0x9a6306892b0631) (w 0x175c3ca852509d9 0xc1e2f185c500f2 0xc3e29a82470751 0x17a43f183750fb1)) (q (w 0x175c20b83070f26 0x1e6a183c5e30b0e 0x1d8207dc23b01f6 0x105c3b780fb02e2) (w 0x170c2d68079086e 0xc1c09285e30b92 0xc962e2879481f7 0x142c18d818f0455))) (q (q (w 0xa4c53c828f05a6 0x16ac07a824f0546 0xc3c3ec431b816e 0xc6c3b8830f8bd2) (w 0x17242d68587082e 0x178c18380fb064a 0x5c43b1407980f2 0x161c21b8417061e)) (q (w 0xc1c07d8079024a 0x15a203cc77b0bc6 0x3f40b440fb8a9a 0x5c61e2834682d3) (w 0xf520b4c24f02d1 0x1e43cb430780f2 0x28fc0d0856480f3 0x1402187c7250a96))))) (q (q (q (q (w 0x5a218dc3410392 0x15aa0b4c5b3054a 0x255c19c83b507de 0x1dba192c4fd0bea) (w 0x5aa0b4ca9f02d2 0x76c0f68067026a 0x10dc1908169026b 0x97c5104169848e)) (q (w 0xcbe4ab81ec8657 0x5a639d816900f1 0x23a44a6858d0649 0x5a43ca43258a6a) (w 0x1e54187879a82d3 0x9da0b4c169066b 0x70412d80090186 0x215c50f81ef0616))) (q (q (w 0x89409a878500ce 0x1d8440b83190e76 0x91c3098169086e 0x13f20b4c3350f2a) (w 0x277c29a81c502e2 0x105c3c9817189c2 0xc3c0b88700868f 0xf041ed83fc861f)) (q (w 0xc842b58565035a 0x1e74123853504e6 0xdd429483470e7e 0x5a603c830702d2) (w 0xc1e39c83250e79 0x9cc2b783c10ad5 0x21a43c983478a6a 0x148c1838417048e)))) (q (q (q (w 0xc1e0b48079001a 0x1e41a7c5270019 0x28820b4c169060e 0x9640ed86a50d36) (w 0xd4e352869a860f 0x1e141abc3250f25 0x184404d876e870f 0x8ec05b852d0932)) (q (w 0x1d521d4c5b3001a 0xbc63b7831905e2 0x8ec12383a901de 0x1d841c385b3001a) (w 0x19040bc87948477 0x6ec2ca825b03f2 0x27c409827d04ee 0xf1607a876e8753))) (q (q (w 0x148c1d485dd0f81 0xf140c7800d0b66 0x205c123831906a6 0xad211dc23b070e) (w 0x13a42c142b5831e 0x185453c885f0d12 0x93c07a85b30c32 0x1d842cf800d0802)) (q (w 0xbc21eac23b0e36 0x8ec26183d5048e 0x95c018862a85e3 0x196c27383330f6a) (w 0x1ef4109822b05a6 0xea440b818f0632 0x100415580f5048e 0x148c25f859f0b66))))))) (q (q (q (q (q (q (w 0xd4c18c4031801a 0xbc401882470ede 0x5a419a823b070e 0xe1c03c800d0a46) (w 0x228c0158a788063 0x16cc1bd829307c2 0x93c07a82ab0b3e 0x27b4244402b85a2)) (q (w 0x8260e982088477 0x3fc1bf837d0fdd 0x3fe07a82ab001a 0x3fc30c829314f1) (w 0x14a42cf85b9016e 0x95e07a82ab001a 0xa4e38a81710ec9 0x5c63b881710ee5))) (q (q (w 0x1f04072816b0f29 0x105c0b8870d031e 0x14a429385b9086e 0xd1a0b5c375001a) (w 0x5c43c9870d10f2 0x95c0b584c3048e 0x149c14982b1016e 0x105c03c800d0a52)) (q (w 0x5ae018837502d2 0x8aa12bc94d12ad 0xaac142821306f2 0x205c183818f0ee2) (w 0xdd420b80210f3a 0x3429385290b3e 0xc40b4816b00f2 0xc3c11d87a282d7)))) (q (q (q (w 0x16cc07f84b90056 0x149c14980b70562 0x5ac03c800d0a52 0x105c01883750bfe) (w 0x6543d1402b82d2 0x10dc015830f02e2 0x14a42938169024a 0x34018837502d6)) (q (w 0x1e7a015c41700f2 0x14a4015802109d6 0xdd40b58079001a 0xae3bd84170062) (w 0x27ca018c35d0301 0x14f40264079854a 0x3ee1f780fa809b 0x23a207fc53b0ad5))) (q (q (w 0x14d40e184ff0b1a 0xb5429e865882d3 0x26c20b5c80b147e 0x88c2b241718a9a) (w 0x6743a44181845a 0x84e1dd8918832b 0x26ea111c5bd11fd 0x11a4461422b849e)) (q (w 0xa162d089128477 0x87a149c4691501 0x168403c421f8b76 0xb46268890880f3) (w 0x99a0f0c40703c1 0x16f410b42678b52 0x24e0538092842f 0x1c7a16ac45714e5))))) (q (q (q (q (w 0x170454242f18b56 0xc2612c8308860f 0x1f02187c5bd1329 0x73c10a433588ae) (w 0xd1e2e08580842b 0xba036c0af00d9 0x17040dc402f84fe 0x85e29282168373)) (q (w 0x1b210ac5bf0429 0x184c017406d88ba 0x86e2d7821a805f 0x235a038c23100e1) (w 0x161c3ec42318652 0x17dc120427f8bc6 0x15a2120c60f0c22 0xc021bcc3ef0aaa))) (q (q (w 0x1d8407a85b9002a 0xcc4276802b0bfe 0x4741da40158906 0x364531834b0012) (w 0xf4c07440d99036 0xd644e682d51162 0x169c06c8749033a 0x100420b85ff0f26)) (q (w 0x16141d582db0b82 0x3d401582a70bc6 0x1e142f185871472 0x54198848309da) (w 0x3662928010802b 0x105c074c27f0f25 0x1494288411d86ea 0x474015801104ff)))) (q (q (q (w 0x463cb886f002a 0x154450484030c51 0x3f415081b8802b 0x144a08ec24f05b2) (w 0x67409541b992aa 0xc06327865a85ab 0x106c01184991259 0xd6620b83230696)) (q (w 0x1e121bdc4570e75 0x1c64008437d88a6 0x364015437f912a 0x1e143ca841701d2) (w 0x366437837f10fe 0x364008809f1409 0x13417e40118f2e 0xeec3aa404d947e))) (q (q (w 0x12e43b78a75023a 0x152c4db804d0f0a 0x1e4c3cd85290be6 0x1154015800d0ec2) (w 0x148c3d140d98022 0x203c3ca40e98f3e 0x364008800d023b 0x4422a802b0c66)) (q (w 0x14d4405879a81b3 0x1154015863301b2 0x1343cd40d98022 0xf8c24883b4809b) (w 0x210c4a18a371306 0x13427180e9148a 0x3f4138404d84b2 0x16cc0b5876f0eaa)))))) (q (q (q (q (w 0x12e400884550b3e 0x1343cd85f3136e 0x9c6008800d01b2 0x1354021835d1525) (w 0x196c35f812f06b2 0x3d40cc8a630f0a 0x1d543a48529145e 0x10dc05887930ede)) (q (w 0x342eb8401082e 0x12e404f80d90b3e 0x4422a802b0152 0xf741b640a98e76) (w 0xec450f894f00ce 0x10dc51b816b0152 0x17cc4db809f01b2 0x1e6c51f82d30b96))) (q (q (w 0x3406c804d04e2 0x44006811d0022 0x4422a802b0c66 0x440b480d88023) (w 0xae48581f88023 0x13629485230f11 0x1343c385270f39 0x2a62c6860e809b)) (q (w 0x366064840f1059 0x10d20b4c4b10c21 0x9c61a288bb003e 0x8f6120823d0639) (w 0x72a1acc4e110e1 0x6e0f3801b0416 0xdb6123809b0ad5 0x19da1bfc3c70859)))) (q (q (q (w 0x19da15fc2bf0592 0xed2164c2c10596 0x266c05584cb146e 0x1ae416987550f36) (w 0x196c3da8a79043e 0xed2055c24f01ea 0x10340aa42cb8686 0x278a0aac4b10bea)) (q (w 0x3d41484343833e 0x90417a823c8523 0x14841f38040847b 0x35400442f586d2) (w 0x91c09a40c5818a 0x29c05c8642826b 0x28444e240a78592 0x10b205cc535067a))) (q (q (w 0x1592164c4a7081a 0xbfc06681f90a7a 0x4ac33f807885ff 0x68418c4369854a) (w 0x19c43341a19016 0x125c0b0842e870f 0x9b20b0c5f5081a 0x1ecc21f87c30ae2)) (q (w 0x4ac32e865b1066 0x12c40d2823c8753 0xa943b48284834b 0xeae1f7836c847b) (w 0x22842b285350035 0x3f444787c887a7 0x3d585c6 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242866692),(6,66527433515093),(8,16979255381),(9,51177630844839428511210078645851930630),(10,1148539964663341215),(11,7674638256168252850309),(13,1067478468093411494),(14,972891882211819653),(16,125908310098101),(18,85772108210197),(21,139102986289324),(23,77075773310452154306338839),(24,127007486189734),(26,7969961814377993674887),(28,113260906135695),(29,999917878961823879),(30,9076798002144061571207),(37,124522606299482950872514580),(38,1035953272043544681),(39,7969714099905612619911),(49,16980582629),(54,299616552193145460409961259033),(56,1148557008100040852),(57,4422080338314117699579800034803847),(60,11363739317949035880468),(61,4665484110048257434146167672004753),(62,140203706269907),(67,16711868629),(70,1148538315999994054),(72,7563957791726800871560),(73,130869245478019521155612691),(75,792729752691744903),(77,139104127295671),(80,1823973793681547270),(83,2250741493063529701382),(84,16980402396),(85,46694265418143385620415391832188821529),(86,139102516584605),(92,9335083944373252595860),(93,12953510060),(96,86321931657350),(98,117108257235078),(99,57180443811892),(102,1523889),(108,1139529467276009619),(110,12953419935),(113,125907034873992),(115,15369429173),(116,9371981942711529709673),(117,12953567405),(121,140201625518152),(125,127007486189744),(127,139102181236912),(130,9408708756438432276503),(136,972895730301067411),(137,12953264158),(142,126459139006569),(143,963870386419859607),(144,846786653651258485350775316511),(145,117110941851801),(152,693273020434010430175254290440),(154,8523359638489224454297),(156,83568588398613),(159,106115154305169),(161,7969952812676565639318),(168,869278849245634647),(170,9335052420825128099997),(172,9224371956933029240979),(174,9224227823600260079763),(176,5131999341600316051704229162893468),(177,8043649699386536173714),(180,139104060350621),(181,140204712976543),(184,1108012517094449353),(186,15975150614599996571668),(187,990878240020201493),(188,1108012517094187174),(190,1032478869355378396349382189109),(192,15839125671),(193,139103590645956),(194,86441664302022468498087962),(196,12953510069),(201,5801001898111737049873366395265028),(202,85766269313049),(208,140204712665264),(210,1139527816666407069),(213,140200685838489),(220,93998336375069806460190758),(240,103367511418528140332621849),(244,68915413338628501955215492),(248,16980345051),(255,484581366410975945541715262895598315356196),(257,106113676853276),(259,1139531664957087897),(260,8412539555311223431340),(265,1148557006892097695),(266,886458763716739079472035536943),(267,13208364209366677250121),(269,113644635425997230235648053),(270,93696104703966975552249871),(271,11437553318590417379350),(272,128452426897000134244352014),(273,103366958029716727928602697),(274,12953313433),(275,9408965512751396298927),(277,93090424349583742872231965),(280,102762421305909871135760404),(285,999917329071923353),(286,299612924825390811113144623135),(288,16980345006),(289,12148162693),(293,1139521219596640401),(296,77078356160939276384059550),(297,9372022476213258363054),(299,139103590424753),(307,93091014604860055328292869),(308,1139548157631660191),(312,8449626720235536687237),(313,16980418780),(317,8154420255614295228580),(319,136896244916297),(320,110514207752337),(322,13872496536165005320245),(324,11437260579666835849238),(328,819741999438700567),(329,968391028141875336),(330,104465886920854),(331,1393954483208468545276599381456186535232176150),(332,9076667379610442629270),(334,968378385771700374),(346,106114683756577),(347,12953313437),(348,8449599696438547423365),(351,1819489987679600669),(353,1819489987813892140),(356,1139531116745236676),(357,1031444175731146949),(360,140204712845471),(362,693273020766173422891324063764),(363,16980418767),(371,990910129817329812),(374,17114341536),(376,933434598162037657476048125972),(378,609136323133350497794323972231),(381,139103590326408),(382,140200551833772),(383,9408979019152298983583),(384,84931392511760914035556374),(385,9076770979996407218326),(386,139104261734609),(387,933433389199257004003780124697),(388,77078356052838589461323934),(391,2231322579063310946033274303594518),(395,106115624067217),(397,1031448572972146821),(399,1148557005348306974),(402,139103590490305),(405,1040435980078080166),(407,106115355689096),(408,2039862),(410,2393557092255555536847344857432084),(417,693273021061361875310730199057),(419,6937351633872806237982882082660359),(423,544992185599828041),(425,106115691372725),(426,1035934029382475910),(427,139101711376484),(428,1040457422299799716),(436,2454389457624683023001919437324308),(438,139102181138615),(439,549710667369995835210221011076),(444,113812943798447),(445,83568857112661),(446,109957136179285),(447,8744747601617900683469),(451,110513871962265),(453,66498779337646440900370566),(467,140202632143007),(468,160628897400700892340355656180010655596564),(469,1139524518668673207),(470,224306412503116),(472,12148129940),(475,84629862177247793858658324),(476,69521204585161854402232454),(477,140202699489439),(478,125907840344228),(482,100061396803607),(489,76473339781238161631740076),(490,2576098778990725875606413187129375),(492,140201759989950),(516,15052948535398095282194),(524,1004424227167240348),(526,12544200349672429617172),(530,36572293687334791633207316),(532,8449626718586067517589),(533,125359158239381),(541,16912474177),(542,12617996333166656798742),(545,1906764406486890619787100750528520),(547,999917878962077846),(550,7969952822025367494789),(563,2039991),(565,16711868617),(567,16711868569),(571,17046675521),(572,16712130686),(577,2039934),(578,6896306497859711949325325142630420),(579,129756131041456),(586,986407079945396372),(589,139103590449316),(591,126456051982423),(592,16711131201),(594,140200014946457),(601,16980222109),(619,139652943757470),(621,130857387475110),(629,17114833089),(634,107598678058758090038738980),(648,2039910),(651,1148548762367180998),(654,1139545961158901958),(664,16912425025),(694,84931429423264009921380372),(695,1139540462325563548),(697,16980476083),(698,157906306158329487247986210662206088093716),(700,110510717608068),(752,136905708183705),(754,972887478728573000),(755,12885926009),(781,129757876101316),(788,140203706269886),(790,9408965508355497582782),(797,7748766872050519959116362566647870),(801,222652312633348),(802,224851335888900),(803,959366236768223379),(804,1032474637598514425730978979908),(805,3514653),(806,3547445),(815,3514649),(816,3547417),(818,1148548212476879039),(820,140200551743647),(822,3514655),(823,3547423),(825,217707194990636),(827,222105241501740),(828,140203236368577),(831,2531609),(834,2140029502323630850052),(839,3547447),(840,7121168376110237786133),(841,74356907868128918866485383),(842,1139531116745236680),(844,3547457),(845,106115691372716),(848,1148557008100139191),(849,1004424227301474462),(851,1148555358832615596),(855,3514697),(856,26296534901074886576562205),(857,8449581680390435315848),(859,100615582834820),(860,93694961046367352297766943),(861,1040455772025577638),(864,3514711),(874,1148555358832697527),(876,1148555358831640630),(879,93696437038111870624899103),(883,93998336303003415255498774),(884,3481957),(887,3383655),(889,108505778332911723763974206),(890,3481959),(893,1144036915731349662),(895,140203572125872),(897,124826092412252981700476978),(902,12953510048),(907,1148544913941971120),(910,1032496700494722392713417367620),(913,12148047893),(914,140203236270257),(934,15369781421),(937,7895918079571503816727),(940,465557787926222720482502222486873475063830),(947,15369535661),(960,12147916854),(966,1787959290313760772),(978,117661972242521),(981,140200686117036),(982,3416421),(983,11363577188362450542617),(984,9408812373322977894598),(985,3383639),(986,3383607),(987,1785005566613209172068741805162504),(988,19607897943394122334570776875350802452),(989,314463369482712331315556114457),(991,9261373529272213880982),(994,9335115471769868869780),(995,93696104730989123407880214),(997,140204713017564),(999,9408839395470833500310),(1000,9408812373322977501337),(1002,762606125262424593148619759641),(1003,11363568183911840456729),(1005,106115691282591),(1006,7969862721992052097160),(1007,108203214782563847118823494),(1008,136903761535048),(1010,17114833116),(1013,106113677860894),(1014,7969682573058013397022),(1016,119307279958088),(1017,119307279974472),(1018,1769592),(1019,255046176938117856474140295190),(1020,2548021),(1021,3088693),(1024,3416405),(1025,11363739315200122454036),(1027,8523364151435908554902),(1028,1139528917520589001),(1030,8191327264457543114887),(1033,16577372308),(1034,8117540287063462060180),(1035,1581216),(1036,1107986125593690247),(1038,14295670931),(1039,1581246),(1040,968384434159108228),(1045,7932901679850289528979),(1046,9335025395928627650708),(1047,972890232944377992),(1049,3416373),(1050,16980287693),(1051,1785067471473744751977227037753366),(1053,1785062519713513823478733091405844),(1057,17114833069),(1058,17114800344),(1059,2089209),(1060,12953354376),(1061,88521223381056),(1062,16980344941),(1064,139104194699472),(1065,1144036914724708510),(1066,102762974708232081482604564),(1068,1144045712428294318),(1069,106115020202120),(1071,36572293687334791498874900),(1072,968374537145335958),(1075,12953370760),(1076,106114684526745),(1077,9076816019291618558130),(1078,7969952819276588228756),(1079,2039897),(1080,1031448573777617060),(1081,93091568128783305247465492),(1082,136905708183753),(1083,1148557009711120606),(1084,106113677893662),(1085,93091568025198314727579684),(1087,2040039),(1088,2393611563733162676467502080507924),(1089,93696104730989123407880230),(1091,100617327853740),(1092,9335160511064878760114),(1093,2924825),(1097,140204578291884),(1098,16711753881),(1102,1135037963283333292),(1105,11363577185613537116185),(1107,9408830389920510238877),(1109,93090424309049696622772249),(1112,19275672138467955724196192034754838548),(1114,1126004372998119578),(1118,103367511405016790554009622),(1123,93998262389909286474366996),(1124,2576083923407838528698169916964895),(1125,15973589168),(1126,103367843513964111937658905),(1127,1022571721747150195846537592854),(1128,841837009925958029095454613524),(1132,1107986125592780823),(1133,12953313425),(1134,16845807764),(1135,139102986346644),(1136,841875697950393032850553847876),(1140,16980590821),(1141,15235195044),(1142,124806717800596),(1143,108203214782563847118823462),(1145,13208413748962578186278),(1146,13208332683068834390054),(1148,1148553160883183793),(1149,102763306749625409194074141),(1150,1108016365720871110),(1153,1148553159809417388),(1155,9076667379610442522774),(1158,1148557007630377119),(1159,65289669037080275546341511),(1160,9408812373322977894601),(1162,8523395679932775022793),(1163,9076798001594171465878),(1166,108203214755541697383784486),(1167,108203214755541699262603271),(1168,36573991003988746660413476),(1169,113944505377854945593819144),(1170,20106967047813607907177487843408920584),(1171,140203236393136),(1172,107598678076773038438522948),(1174,1139531664151838868),(1175,1071983720075550921),(1176,13208413748962577801223),(1178,108312969494662),(1179,1040449725718405270),(1180,13208413752811003355174),(1181,76170370389032406965518484),(1182,9408947485158948462749),(1183,106115154444447),(1186,1148553159809441964),(1187,1040453574143418569),(1188,14631444681),(1189,68916741670855888258367620),(1192,139104999653550),(1194,2941239),(1195,12953534641),(1198,981902929958609095),(1199,117110136283270),(1200,968391031363379333),(1201,564565947730730927420475506820),(1202,68916741666347340694356100),(1203,68916741666351189388239046),(1204,7969952822025031950483),(1205,8523395679932774531204),(1206,140204712829133),(1208,117110136520861),(1209,93696104744499372198453273),(1210,1067478469435760772),(1211,767558491468895913001336619015),(1212,421967249968927848407219898209318868238340),(1215,16711852233),(1216,7969898762884168753285),(1217,1148557009173799084),(1218,139105000005852),(1220,125908041703600),(1221,905307647540011140),(1222,1035950523265114246),(1223,4990042280206309504225034221305990),(1229,1148557009912316094),(1230,2040023),(1233,3088695),(1234,9224480049372071608498),(1235,990910679573217413),(1237,693273020434118519865450110998),(1239,8117540287063193264261),(1241,1148544913740783817),(1242,15369412756),(1243,140204511650014),(1244,1148536116774953113),(1245,93090424349583742737989661),(1246,17114833125),(1247,8523368657784919343254),(1248,12953297049),(1249,7969862721992052097172),(1250,8449581680390569533588),(1251,140201625632927),(1252,2109620692288900960889202582781972),(1253,9076770979996205965462),(1255,767558489956258394258014412822),(1256,93696104730988573517668377),(1257,972894631594926228),(1258,972890232944361608),(1259,972890232943870085),(1260,93696437024583479422345241),(1261,8191327264457945718919),(1262,8191327264457945768071),(1264,9076770979996205637767),(1265,693273021061321329719944331281),(1266,93091900089111838659616788),(1268,1139528917520195737),(1269,972891332455989384),(1271,1130525566757953671),(1274,15839396033),(1275,990910679572709523),(1277,1031441426146336915),(1278,1071983719337238694),(1280,140203236565190),(1281,1040449724912705683),(1283,1121513969188143256),(1284,140201625723056),(1286,1031442526463713481),(1287,9076798003793396162710),(1289,1148524020133838998),(1290,124807321968794),(1293,1022566885453503851782761398294),(1294,15369461941),(1297,72241804197143180798927044),(1298,140203236311206),(1301,113643491687322916674248729),(1302,56830784658964547859598668365763633174),(1304,16980476131),(1305,16980582620),(1306,20106967047813607907177487843408920596),(1307,17114833101),(1310,1031442526463664276),(1311,140204712976574),(1312,140200484135007),(1316,8449599694789079015572),(1317,16711852185),(1318,103367511432038389324652566),(1320,113945538413550667857018916),(1322,17114341559),(1323,139104999874717),(1324,1148557009173881015),(1325,1144044063160664238),(1326,118207768879236),(1327,16980345005),(1329,16980336797),(1330,139102986543301),(1331,103366958002694580072947734),(1334,17046675577),(1335,8006756223335087218841),(1336,16912474233),(1340,11437373172956055117849),(1341,9076870067985174806567),(1342,693273021504043199033845661704),(1345,108312298430598),(1347,8191327264457341788313),(1355,1148524020133937302),(1358,135805525598404),(1359,106113676853272),(1360,106113677860892)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2714885,get4 s2714885 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2714885 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15a21f0ca6f0e19 0x1ecc51643e78726 0x177c38987090d1e 0x129c01543ed8b66) (w 0xbf44c182510aa6 0x9460dd82748057 0x94213dc27b0a05 0x207c13487db0b22)) (q (w 0xf9c23f4269848e 0x1ca17ec433085e 0x7d418543e780a2 0x170c2f041f583e6) (w 0x4ac2bb856c8617 0x6c30643a98752 0x12e50d804a8807 0x26140c185f50595))) (q (q (w 0xa3c2be81b88307 0x109c13b41b9906e 0x11643c2441b9466 0x108e1f185668843) (w 0x25b42e782130055 0x1cbc3ed83168057 0x84e0c8819b0eaa 0xfb21d3c4d3074d)) (q (w 0x10e607e84c305c6 0x14a43b782e30479 0x1d5400887f107c2 0x1a6c14f43e1844a) (w 0x10fc3b780e503a6 0x1b9434787b30dbe 0x47426f84f10dda 0xed42aa83d30f2a)))) (q (q (q (w 0xffc295853b0646 0x10d40b085890b2e 0x16cc1f0842f0f8a 0x1d8412387930b3a) (w 0x135c0fb81f3040e 0x13ac3cd84c3086e 0xed20e9c2250eaa 0x5843c2853b06f2)) (q (w 0x74c22884590f8a 0x10dc0fb84eb09ae 0x5861038225048e 0x31406a81cb012d) (w 0x9040f9824702c2 0x8b419f81e882c3 0x10cc17e847f072e 0x183a0e9c1f3085e))) (q (q (w 0x91c21b81d30b1e 0x74e3cb81610482 0x14a40f4c3790f09 0x14ec2fa8a35076a) (w 0x3d4308860f0426 0x7cc123859d0b66 0x81e158845d0482 0x1e4c10382090edd)) (q (w 0x1d8412081f3048e 0x7540bc811c840f 0x1614004876f0872 0x324054809b0eaa) (w 0x18440d28a5701b6 0x1f943cd82070e92 0x117415881d3013e 0x16743b081610e76))))) (q (q (q (q (w 0x2a612087970f26 0xed41f983e70011 0x6bc29d80cb01be 0x205c30888df0bea) (w 0x2b409182690c1e 0x91c12081f30152 0x32e15284388153 0x7a205dc1f30175)) (q (w 0x2ec3b780cb08b2 0x13ac1e9879b023a 0x16740f981f70aaa 0x129c1da82470f26) (w 0x8943aa8761095a 0x47407d87848177 0x23d206dc7930a52 0x1ecc377843d11b2))) (q (q (w 0x101c11140df86a2 0x1bdc32286c1075a 0x7343fb88f301f2 0x11421881370536) (w 0xe14191832d064e 0x37c35483510702 0x15143798216808b 0x16cc02283eb0ace)) (q (w 0x4cc40c40458986 0xeac3c28045018a 0x16142c785910bd6 0x26c09a860d0f2a) (w 0x167421b80cb0ede 0xb4c112875507a2 0x1cbc0d0879b103e 0x1161238321035a)))) (q (q (q (w 0x3ec1d188590ad1 0x11643c2806707de 0x2ec0d0804508a2 0x129c1da80db0f26) (w 0x1163b08247095a 0x3d453c82b51469 0x28ac389868f0562 0x1dba05dc5b308ba)) (q (w 0x1b43aa80bb127e 0x1d84022873b015e 0x12c43a487930b3a 0x12b425383b501b6) (w 0xaac21c4045848e 0x1d541a9845d0ede 0x9a43cd881f0e76 0x36c02284eb0246))) (q (q (w 0x2a425384ad076a 0x1e5c3c9859d048e 0xe9c17f89c6808b 0x154412786b90eaa) (w 0x1c4c34782af0f36 0xae421802a80db 0x19c054c3ef0745 0x4743c287f106ba)) (q (w 0x1d5205dc7930a52 0x8cc1ee86b1002a 0x19c1f78a090746 0x177c22884590f0a) (w 0xabc015876f00da 0x16742d984370ec2 0x1c200ac79b0ef6 0x3f42ce83ed0972)))))) (q (q (q (q (q (w 0x3ca036c2a905b2 0x1dbc11c806d08b2 0x35c25283b1063e 0x1d241da80bb002a) (w 0x443f284b1094e 0x1e6c4b6877b0f26 0x1dbc07a8368802b 0x1d8401582c5015e)) (q (w 0x1dec0ce845d086e 0x7fc0fe86768057 0x784189857f04aa 0xafc3aa82d912e6) (w 0xf440ce8211074e 0x4bc1a380a10762 0x1a3c33087ad0f66 0x1c2c384809f0d32))) (q (q (w 0x16cc2ef8a350e26 0x674159845d0b3a 0x210c4c1876f01ea 0x90c004406d8aa2) (w 0xaec2ca81dd0c8e 0x26cc0668031023e 0x36c3c2816b147e 0x260c0368529023a)) (q (w 0xed42a8802b1086 0x1f9425884a70e92 0x1e6c4b680150e76 0x1e4c022877b0c66) (w 0xed200ac797086e 0x60c015c4a7095a 0x5600a82d70063 0x1e2022c19b13c5)))) (q (q (q (w 0x130c1ea406d815e 0x2861b883e880e3 0x29e205dc09501c1 0x28cc00a40cb918e) (w 0x85c30b843c81b7 0x1b0434586f506a2 0x1d8453c85110d1a 0x1cec07a845b002a)) (q (w 0x2ac09540df85b6 0x3d4153819d015e 0xa8c0e681b88157 0x106c3b08403049e) (w 0x1e542c2858b06a2 0x21fc12385e90bc6 0x292c39d845b01ea 0x54198877b0b82))) (q (q (w 0x3e6525801481e7 0x1d8406f84790155 0x3e439d845b002a 0x17a421388128157) (w 0x1d2400a80ab0bc6 0x5407983310962 0x2ae3c280db0f26 0x25fc05580630029)) (q (w 0x9fc00a40ab802a 0x18c3c940ab8156 0x1e12031c0150156 0x5600a806312fe) (w 0x1ed43d9834d0eb1 0x4bc0e6865b09b6 0x18e07a85c10f6e 0x5600880150f1d))))) (q (q (q (q (w 0x10b2055c3370769 0xe7a06dc33d08e6 0x60443340df867a 0xf0c1df84fc81e7) (w 0x286c285843c81f3 0xba4195411f8f66 0x3d410f4133865e 0x58620688a6826b)) (q (w 0x5ae1d280370735 0x117407a82ab0255 0x60635b814482f3 0x1bbc46782870a29) (w 0x67617488b48307 0x6860e483450a05 0x23f20dcc9230bbd 0x21cc20f41c98a9a))) (q (q (w 0xc6415e895683a7 0x7862dd89d883ab 0x4862dd84c30241 0x159a0f4c0ed1469) (w 0x268c44141f787be 0x81e2e6887683ff 0x6e2104c5850f7d 0xc08d421388c2)) (q (w 0x112c24884d8842f 0x12a40b0421f888e 0x155c1b2851682c3 0x1b6167806c844b) (w 0x62e0c583e50109 0x32a0aec5f702b9 0x1f5c53340cb849e 0x197432d88330f66)))) (q (q (q (w 0xab422d80af05aa 0x128c20088b0845b 0x112a119c12506f6 0x1754086823b131a) (w 0x107a11cc4690816 0xa943e34243880a 0x126442684f084ab 0x2d432142698afa)) (q (w 0x93c4e740a5814a 0x9fe06a8430816b 0x722143c0a30001 0x82c52d41c986ca) (w 0x283a14fc1f3040a 0xc0409742a78992 0x22023c04703a2 0xa62097c10f022a))) (q (q (w 0xf8c22341d1910e 0x12a41da429987be 0x103c4b442bb895e 0x9fe19f827e857f) (w 0x2216ac4a9085d 0x121a04cc01f0132 0x40c22542d78a7e 0xebc1d984b68207)) (q (w 0x13244ae844a85fb 0x45c2058809122e 0x3fe1fc80fe85ff 0x24f2180c00301c1) (w 0xfd44c4431f89a2 0x276131809c864f 0x186a0e4c5d10391 0x1754227432b8a6e))))))) (q (q (q (q (q (q (w 0x11a4222432f822e 0x71443843478816 0x1f603e87b086a7 0x262a1aec91f12ed) (w 0xebc429436980be 0x1544266820686e3 0x113c09b8444840f 0xde62e68944826f)) (q (w 0x37a1bdc36b137d 0x112206fc05906be 0x1c180435f8ba2 0x10b454184968603) (w 0xa1e0598286870b 0x21aa1d3c1070fb9 0x18c43bd43ab882a 0xec62088888875b))) (q (q (w 0x10c421684a90601 0xcdc4ea43d1881a 0x4c6057813087a7 0xa221eac2b114f9) (w 0x100407a84570dce 0x62e117818a87bb 0x241a1f0c4210f2d 0xbac0ae43e38b92)) (q (w 0x40e209810282bb 0xf5203ec4cd00f9 0xa8c06542eb88c2 0x12e07a804a8197) (w 0x84a0c1c5bf0305 0x16fc1ae42138b3e 0x8ce058823286bb 0x2052023c0f1008d)))) (q (q (q (w 0x56c0ce40f18192 0xce4195419d8bfa 0xa8c2d2826c8657 0xb3c3ea426d849e) (w 0x117c2ef43d58b4a 0x3244fb43e78b3e 0x97c3a681f887d3 0xf6c018425f8b2a)) (q (w 0x13429a89f50aca 0x163453d4031848e 0x1bfc332871687b7 0x3bc19a43eb848e) (w 0x29c40143f9816e 0x29e15285a110f6 0x21821ffc7ab103d 0x76c099440384b2))) (q (q (w 0x8341e785428267 0x1ecc45e828c841b 0x61a1e7c5c10f6a 0x91c49340898112) (w 0x1e61678078880f 0x7fc1424415817a 0x106e50e876083ff 0x10a6475842904f9)) (q (w 0x1d821bdc10b06f5 0x1f842f4443391ba 0x10fe4ce847a8873 0x11061ea867f0261) (w 0x8ca114c22903bd 0x1e441e2878f0546 0x8ce2d2818f0ede 0x1e3c0c787bb0405))))) (q (q (q (q (w 0x1592119c2330ede 0x8ca129c56b04a6 0x1144235897f08ce 0x72c42442338bd2) (w 0x14f41aa800300b2 0x21fc12382650036 0xe64079401b88ce 0x3ce123856b04a6)) (q (w 0x21fc07985350035 0x205c30982330f32 0x1cec24187850bd2 0x3743aa401b8872) (w 0x227206ec8810986 0x91c0e1861d0a8a 0xb8c52686c10e4e 0x37425182030986))) (q (q (w 0x9dc13a809f053e 0x1dbc1e285a30bda 0x17a422888470e76 0x162c43f8467093e) (w 0x25fc3c787990bc6 0x1d8400a88470f36 0x10e440b801b0f0a 0x1794043843e8037)) (q (w 0x1e4206ec5d70f06 0x10e400d80dd08d6 0x73c10a82208037 0x376170821d0a92) (w 0x17e426381591041 0x1f614c807c81e7 0x5662e684c7141d 0x7e43d588930579)))) (q (q (q (w 0x87603380e2842b 0x72110c46505fd 0x91416b423386c2 0xb5e05b82f0857b) (w 0xbc629a82570ad5 0x1aea0c4c1890ec1 0x4cc0ed83911462 0x255c29e836d04a6)) (q (w 0xbbc17487850d36 0x543c84133903e 0x8862ea822084a7 0xb52174c3f30ad1) (w 0x9dc3b042d5881a 0xbfe0d9887a84ef 0x21da1aac0f50ea5 0x1ee21b6c557099a))) (q (q (w 0x19fc13643c58546 0x1e62136c2a30256 0xee221fc01111a2 0xe14217433f867e) (w 0x27221c2c5f5094e 0x21da0dbc333036e 0x173426687b107be 0x115608389c28893)) (q (w 0x3c6257846501e1 0x1d820f4c5b503d1 0x1fe403644578e46 0x1214455406d93a2) (w 0x1c4c326857f0afa 0x11ae05b870b1002 0x1d82067c0cf0ec1 0x71c3b0425d84ba)))))) (q (q (q (q (q (w 0x6ee0dd8760838f 0x1d8213ac2750ec1 0x35c3b0427984f2 0x9f613e876081af) (w 0x1d82070c26501c1 0x34c3b040c38186 0x7060e0876081a7 0x1d8212cc2590ec1)) (q (w 0x70c3b0425b84b6 0x72e13281ca8387 0x1d8223cc85b0ec1 0x23b43b0447b91c2) (w 0x121638e876088ff 0x1d8214ec29d0ec1 0x24b43b0444d889a 0x12264b88760890f))) (q (q (w 0x1d8224ec9810ec1 0x25843b044a3936a 0xe2e1c58760894b 0x1d82091c1230ec1) (w 0x257c3b040ad815a 0x12f63c087608977 0x1d82184c3090ec1 0x39c3b040e381c6)) (q (w 0x12fe46f876081cf 0x1d82260c8130ec1 0x9ec3b0431b8636 0x946128876084f7) (w 0x1d8217dc2fb0ec1 0x99405d41a18342 0xafe15f87608177 0xf42262c81d0ec1)))) (q (q (q (w 0x99418043d184ca 0xc06201876084cb 0x1d82201c4290ec1 0x843b0421d843a) (w 0xccc42a82668043 0xcce024813084cf 0x10a62fd825b0b31 0x2a1a23fc47f0a01)) (q (w 0x119448844cb89a2 0x131c31144d18816 0xa3a269c5cd0bf2 0x1e6226ac24f054a) (w 0xd5e3bd878506ae 0xac1da8a650859 0x102c2ea89cb054e 0xd9401844d7822e))) (q (q (w 0x66c024832f0372 0xac39780af099e 0x69412083170e92 0x1144234873b0562) (w 0x102c2d0878509ae 0x1dbc08b829d0442 0x1e443bd87550f1e 0x1e62018c5af0f32)) (q (w 0xc60188221802a 0x742008c0110f31 0x1dbc2ea811701d6 0xc400887910eaa) (w 0xb7417282e10ef6 0x74a018c2d30422 0x3ae2d588331002 0x93c147817f1105))))) (q (q (q (q (w 0xce429b84fc822f 0x7460e1850482ff 0x9da0e9c9490749 0x11cc359421184ba) (w 0x12da147c9fb06d2 0xf5c1da429d8782 0xcf427e83a10786 0xda4206859308e6)) (q (w 0x243a147c28f13f6 0x262c1d242dd87e2 0xb9603383a085c3 0x1e62197c8950f2d) (w 0xed425383870bce 0x9fc17083ef0782 0xfc14780db13f6 0xcf423980570742))) (q (q (w 0xa3c13f8009065e 0x1dea06dc9fb08e6 0x1e6400d884508ee 0x1e6a13fc3750f2e) (w 0x18bc31a824f0db2 0x1cec22e82b10882 0x1e443cc87490e5e 0x6405d844704fe)) (q (w 0x122c253848d138a 0xfec1f783b5081a 0xe841cd80430782 0xed200cc0db067a) (w 0x283419e88090592 0x26942e5879a84ff 0x12344e280990c5e 0xd6419584b7081a)))) (q (q (q (w 0x643cc82fd06e6 0x1f3c536409984a6 0x78c193428f8816 0xa3c24584b7077a) (w 0x1e6451e80610176 0x78e04c80db04fe 0xa3e51e8095051d 0x14142ae84d314d9)) (q (w 0x122c1478009003e 0x1e640f183a5053a 0xcf404c8a3d04fe 0x2660438796803f) (w 0x7c3cb41e3803e 0xf7c42882fc803f 0x21fc1dc83730722 0xcf400c81e3003e))) (q (q (w 0x164c0bf84b68033 0x9941e889c50172 0x6606d833d0032 0x164c207827101c1) (w 0xcf400c842d086a 0x27ac1da401981b6 0x240bf801f80b2 0xae41f48593081a)) (q (w 0x2e600c833d085a 0xed400483ef01bd 0x32400440df881e 0x12a400f80df138a) (w 0xcf400c80b9095e 0x32403081d28193 0xcf400c80b90952 0x2e615f80088033)))))))) (q (q (q (q (q (q (q (w 0x7e00f83f502d5 0x32618d85930899 0x1db2070ca6d0f31 0x7b20e9c29106aa) (w 0xdc01f81d10ac2 0xafc064800902d6 0xe820b5c33d0032 0xafc064816b0af2)) (q (w 0x2a7200cc33d0032 0x32631489450aba 0xed20b5c11f0cb5 0x12a43a441d1881a) (w 0x1cec04f80af1492 0x38c3bd41e381b6 0x1dba132c2b10566 0x28d432d8a55023e))) (q (q (w 0x1d540cb80ef0256 0x78c06484b90776 0x1dec3ca80e30f56 0x99407086351402) (w 0xe3c228833d0ece 0xed406d873b0732 0x1e442d983fb0e5e 0x119412987990b36)) (q (w 0x641fa83ef03a2 0x47e07a826c8193 0x97c25c802f0751 0x106c08f876f0d4e) (w 0x1ec3aa402f83f2 0x63c0cd81910e5e 0x1cec22882cf005e 0x101c232879101b6)))) (q (q (q (w 0x15a42a981f90836 0x1dec19e8767048e 0x5ac0f4402f8032 0x125c0c781790972) (w 0x1d540e9831d0ede 0x12a40b0819d02b6 0xac40f1802f0e92 0x1e542a981f90836)) (q (w 0x91c3d584070ad2 0x38431a85f90ef6 0x36c39d80c908a2 0x94c3cc859b0f22) (w 0xcf43b3801908ca 0x91c50480e0805f 0x94c3cc86350ef6 0x1dea03dc01908ca))) (q (q (w 0x154431a8a0911f2 0x18d44fa877a82b7 0xbc03d83b50a6e 0x119412987990192) (w 0xd4c06f402f8032 0xbc2c9840d02fe 0x47c15a80ca805f 0xbc3cb407b8b4a)) (q (w 0xb7200cc01908e2 0x71c13c405380a6 0x37e31880108193 0xb6441802d04a9) (w 0x200a0b5c0bf04cd 0x85a0bcc2850ff6 0x11ac278417f800a 0x27c11841918652))))) (q (q (q (q (w 0x1214134847a833b 0x71e3d688010652 0x5e04083f3002d 0x7461d783b30969) (w 0x74e237862f0f2d 0x78e0e080d304f9 0x78c00480c30421 0x23a437d89ee83c7)) (q (w 0xa0c044421184e6 0xe0c1c083e70c2e 0x1c2c28785130113 0xca433586ab0de2) (w 0x8443c981c709be 0x184c2cf834d06ce 0x71e293845f0b5e 0x8241b884190c1d))) (q (q (w 0x71c3ca4211888e 0xfc180876f06d6 0x91c18c82d30422 0x1e14309818f0f1e) (w 0xbec4b141c78f2e 0xdc402b83630006 0x1e640e38363088e 0x11bc085861303a6)) (q (w 0x1fac0d3830d1096 0x1eaa0e3c1ad0e5e 0x112c2cb81d504a2 0x5640b185cd0412) (w 0x1c08581c70f36 0x81411b821483a7 0x255a102c59104ea 0xc6410281d504b6)))) (q (q (q (w 0xc540dd81e483ab 0xdc01f81d50f56 0x1e6c0ac816303a6 0x78c0858007038e) (w 0x1f7a003c1230f22 0x1abc38588f30112 0x1bac3d6866f0dde 0x13d43cd86ed0dca)) (q (w 0x6ec3c987ab0652 0x6cc169859f0946 0x1bec09b40378b6a 0x9dc25f859703a2) (w 0x212c0dd87ab01c2 0x9f426081a7061a 0x63c3c78037069a 0x9f40d6872f0fd6))) (q (q (w 0x2142c982f4806f 0x1040c5822f026e 0x1e540ee836b0216 0x13040d681a7006e) (w 0x1e4a01bc46f0f2e 0x12f2010c5290042 0x11bc3cb8021006e 0x11b422881e30246)) (q (w 0x4f409d87f30f22 0x1e40b881f000e 0x25a010c1ad009d 0x6ec1ff4037846e) (w 0x7e41138318807f 0x10cc26081bb0f56 0x29b413b825b04fa 0x178c00382210f2e)))))) (q (q (q (q (q (w 0xbc3c2404f8982 0x39c08e402f8f1e 0x35c3c74085801a 0x18bc0744089809e) (w 0x4419780c7007e 0x141c00388490112 0xbb201fc21d00ce 0x88a04bc8450276)) (q (w 0x10fc35f87b302a2 0x13c067809f0e92 0xdf400885a30802 0x1c21c803f0112) (w 0x13c04b879a819f 0x1540714097819e 0x1e2c004800d009a 0x13c06180d3000e))) (q (q (w 0x25c044803f0a0e 0x33e0d382ec807f 0x25c01f834f0f2d 0x1e7201fc0070112) (w 0x21240f681c303ba 0x2402a803f048e 0x13c06180d30a52 0xfe01f8794812f)) (q (w 0x1e1401f81dd070d 0x30c0698009012e 0x1c0638797009e 0x21fc01f40078112) (w 0x142431d4007800e 0x5f437a87270a1a 0x232436686cf0d82 0x100409084c305c6)))) (q (q (q (w 0x44c1a885c1049e 0x1c198887f0f2a 0x21bc21c84830bda 0x13e2378790807f) (w 0x44027403f807e 0xfe525878f007e 0x17344f08a130edd 0x159a027c0090216)) (q (w 0xbbc18a88590a72 0x51c3b782950d36 0x1bec1fe842d0692 0xc0c4e583711042) (w 0x84027803d13c2 0xe9c14980090216 0x129c215801e807b 0x72c01b401f8482))) (q (q (w 0x1dba01bc00703e6 0x241bd803d0baa 0x53c204403d8526 0x3dc0b687030c8a) (w 0x217c19686070c02 0x6cc16984f509e6 0x91c2a281e50c4a 0x1bbc374864b0fbe)) (q (w 0x1e6c33e86810d06 0x18bc03c82cf09be 0x1e1454f8aa10f26 0x16d402687990f2a) (w 0x63c003824f024a 0x25d427d81ea809b 0xfc3cb404f8c16 0xec02780e08113))))) (q (q (q (q (w 0x22408587cf13de 0x255c2b3403b885a 0xf1c02685fb0c3e 0x168420b82cb077e) (w 0x13600383b501c2 0x1a403581cf0d09 0x5bc0a6814b022e 0x134216849902da)) (q (w 0xc0c3da864b069a 0x133433e868313c2 0xb3c03c85cd02b2 0x9c21b879901c2) (w 0x16d40a2809f031e 0x49454f8007054a 0x1e54010872f1542 0x861bd810b028e))) (q (q (w 0xed4015837f0f95 0x24a2013c159099a 0x1eb437a851306ee 0x1e4c344868b09be) (w 0x14ac29a888303fe 0x1614020860d039a 0x13644e5836707ca 0x9c3cd82e30d2a)) (q (w 0x1e1454f85270042 0xdec1d381250f2a 0x16842da810b028e 0xf40448007054a) (w 0x9e01580e08043 0x843e789db0076 0x7a010c10b0112 0x173406d80e1006e)))) (q (q (q (w 0x51414988210606 0x7e01080890216 0x11b414980218012 0x2a7c171879a806f) (w 0x16344db403b824a 0xf0c1da84cd044a 0x134c39286ff080e 0xf6c144403d8a96)) (q (w 0x12e4347834d136e 0x177c1f68713060e 0x8f4003873b0556 0x172c2a584590a52) (w 0x94c3cc859b0b66 0x3f4169887f0f2e 0xf43c882f90eaa 0x18a020c2f30ede))) (q (q (w 0x1cec021818f0556 0xb4c003847905da 0x1dbc43f87970f56 0x5dc3a4404d85e6) (w 0x16cc03681970096 0xa9412987990f22 0x1cec03388488097 0x28940e6804b009f)) (q (w 0x1a34360843d069a 0xb4c2d9804d04aa 0x1dbc3c8875501fa 0x1394129820d05e6) (w 0x1eac2a585650416 0xfec397887f0f2e 0xbe435184b9124e 0x17e44db8493007a))))))) (q (q (q (q (q (q (w 0x19e439280fb076a 0x13a025c0410f0a 0x1594105804b08ba 0x1c942a580410f0a) (w 0x1e4443f87970f56 0xfac3c94041807a 0xf641da40418082 0x17e439288cb124e)) (q (w 0x152c2e580410c4a 0x18342fb89568083 0xe1c3c2404b8ad6 0x13e41783b4809b) (w 0x164c248836902e2 0x133c26483b480c7 0x1e3c00c879280d3 0x2572035c59f0b3a))) (q (q (w 0xd8c2058809070a 0x22629d83b480f3 0xc7204bc245041d 0x66439d40c38f56) (w 0x65439d40c78eaa 0x35e0cf873a81a7 0x1e12071c6330f35 0x3a6205844500f2)) (q (w 0x44e26c86fb03e1 0x277208bc26302b9 0x35c3974121899e 0x48e348800681af) (w 0xdb209bc5b504a9 0xa84115413b8b96 0x52e2da84d4827b 0xf72016c5b50059)))) (q (q (q (w 0x16d40ff414d8b82 0x5462d5816a829f 0x1b20aec40d0709 0x2fc0db406d8b6a) (w 0x11e2df8046817f 0x3720b1c2ab03d1 0x114c14b40dd8b6e 0x442d185250802)) (q (w 0x11b4172416b8652 0x5be2be84f282db 0x79a0bbc2e3026d 0x7342b2889d0416) (w 0x3c137417d8a8a 0xbaa007c0b3025a 0x84a014c9310052 0x190a058c0b10336))) (q (q (w 0x107a052c0a50486 0x4b640087ad02de 0xcfa0b7c2c713c9 0xe8a0c5c00308e6) (w 0x3543c7419580ce 0x356086805d028a 0x3540ccc055003d 0x1dba06ac40b0472)) (q (w 0x5de072810d02ee 0x67e4fe81d70481 0x184c30e80e10a8a 0xc140cf41a78b5e) (w 0x69c2f68799033f 0x12e437d82e30e52 0x5dc222876f0d1e 0x252410f8411021a))))) (q (q (q (q (w 0x5ec309823307de 0x6de1b085d108da 0x2974403806312d5 0x17441b08a03036e) (w 0xda4054406388da 0x29742368103043e 0x18cc00f877a836f 0x162423682e50696)) (q (w 0x184c0bd8371036e 0x261407041b780ae 0x297422382090df6 0x65417283ef0682) (w 0x71e236817b0c26 0x4640e8c01d0011 0x36407041118222 0x65c09380af0e92))) (q (q (w 0xbac08d872f0f1e 0xe8c021805900ca 0x1d540f0868d0cbe 0x39439d82b10c26) (w 0x4540e841198ede 0x4460888119021e 0x10d208cc04303dd 0xed4004848b012a)) (q (w 0xfd41f7805900c2 0xed204ac39b0742 0x1e6c268811b811a 0x2541b083370c5e) (w 0x102c49b891506c2 0x102c228842c83a3 0x11843c7845d0f22 0x2e625280b883a7)))) (q (q (q (w 0x13a0eac2bb135d 0x244108059011a 0x11743c884d103aa 0x11843c784630f0a) (w 0x11743c880f108a2 0x11843c784630f0a 0x23425480f2809f 0xed2078c4d103aa)) (q (w 0x1e1426880f1009e 0x1174231878f0f22 0xed2027c45108c2 0x1dea078c0f109a2) (w 0x522079c6350082 0x19c0eac6351096 0x3c4129879901a2 0x1144078c0d110da))) (q (q (w 0x2720eec04f0e76 0x3342b5409d82ae 0x29740048413013a 0xe94060833b078e) (w 0x19c41783f506c6 0x5644ae8102813b 0x3062e68a5d0012 0x40e4ae89490329)) (q (w 0x134a0abc02303d5 0x55c1d281ed0abe 0x27403380c10206 0x13c39d81dd0f4a) (w 0xfbc1da40c188a2 0x42c1b18159032a 0x114404e80c102af 0x7743d2804f0e76)))))) (q (q (q (q (q (w 0x8a42a9862c8183 0x27841b0810d03be 0x2340ac84c70bf2 0x30404e81030822) (w 0x11440ee87a50b9a 0x75204ec04f0e76 0x102c4e58a5d00ba 0x27a43cc80d10b9a)) (q (w 0x3063c7873b0f22 0x34406082d50769 0x102c4e9878f0e76 0x1e3c39d879101a2) (w 0x1084228878508be 0x11443fa804f013a 0x2764378796809f 0x5644ae807d0769))) (q (q (w 0x11244b683b480fb 0x30620586350f32 0x170c2e683e10f21 0x40e1e0861081a3) (w 0xda403e89d71041 0x41c26587850826 0x1e5c3d2845f0fa2 0x56620b84510bd2)) (q (w 0x18d40cac8450f2d 0x26e43c880150f32 0x1d5422881590f1e 0x94c079879882b3) (w 0x776129853083ab 0x23426380790f31 0x1e60ee80c10c6a 0x1e603c830b0f2d)))) (q (q (q (w 0x1e620eec5e10f2d 0x114431a80c10d2a 0x3440ee84210f22 0x144203cc45100f2) (w 0x4dc14687970b7e 0xa84127867d0f6a 0x4343b7813d05b2 0xf2404540c181ca)) (q (w 0x9240f683a50072 0x51c0d883f7075e 0x1e1401cc06700fa 0x1144437879708be) (w 0x1e3c060817b061a 0x1e4027874902b2 0x6c412481ee8117 0xe452e849d0382))) (q (q (w 0x1e5c22f878500ce 0xc340278451108a 0x1e43c7815902f6 0xcbc1be40398116) (w 0x1e3c01c87910f4a 0x764509403980f2 0x255444140798212 0x15143b788ef054a)) (q (w 0xc642b282d305e6 0x7bc0e581cd0416 0x1e5408e818b03da 0x19c3c98041048e) (w 0x1e941f085b301b6 0xfc3cb80070f22 0x55a045c0390ef6 0x1eac17b81df057a))))) (q (q (q (q (w 0x7b418c804105e6 0x77a060c24700ce 0x207c3bd40d193c2 0x6f401041098072) (w 0x1eac17b80d103ca 0x91c2e682930212 0x117c3c780d50816 0xfc3cb80c10f0a)) (q (w 0x1dec02084510116 0x263c18140218072 0x17402a8a5d01a3 0x117c3c7840b0042) (w 0x114402080c10f0a 0xe43bd803f0f2e 0xe72010c08b0b9a 0x202419b842d053a))) (q (q (w 0x1344205808d076a 0xd8427183aa8073 0x64015825d1276 0xd8c1c588210976) (w 0x102c2e6844d0072 0x1b43aa403989a2 0x1e643b782d305f2 0xd8c0ae86d50c4e)) (q (w 0xed404684c70bf2 0x1cec3a4803907a6 0x1dec04387970b9a 0x1f2036c78509a2) (w 0x49c07281d30796 0x15143ef86f90cc2 0xe341c8856b0ad2 0x1cbc0cd8043069a)))) (q (q (q (w 0x1e1400c879300ca 0x1d2405785b108c6 0x1cec1588451009e 0x2ac04a408b8042) (w 0x17340468303088a 0x2e2046c4d10816 0x474046838d0116 0x10412380190f2a)) (q (w 0x118c3c2805908a2 0x8439d80870f2e 0xcdc1c6811a8117 0x22c036408d89a2) (w 0x1144043879708c6 0x1dec010873b009e 0xd8c019830280db 0x1e1423180988067))) (q (q (w 0x1b2045c0210e76 0x1b604387970c6a 0x1f417389a70175 0x1b43cc88090056) (w 0x102c010804f08a2 0x2e2036c08b09a2 0x1b401c8059011a 0xe6045804f08a2)) (q (w 0xe43c8845d0329 0xe6010873b08a2 0xe43c784610fe9 0x8622880210e76) (w 0x1e4201cc4610139 0x6c027c08708b6 0x1b601c878f0ef6 0x10ac0298121035d))))))))) (q (q (q (q (q (q (q (q (w 0x1614260860f0056 0x12942628009015a 0xecc1f7807280a7 0x1a4c08981af03ea) (w 0x2402980e90066 0x91c40484c50632 0x8422880ad102e 0x1e1400c84a50816)) (q (w 0x1e44010812501c2 0x1dec231818908ba 0x1b43cb80390f1e 0x111c08780088067) (w 0x12540554053901a 0xd6c25d825d1056 0x203402980090172 0x2ec1734053894a))) (q (q (w 0x69c2f6879914c6 0xb8c0f0868f0e52 0x1e5c092876f02fe 0x24dc3bd83750036) (w 0x1b63aa89470972 0x1b409981d10f31 0xfbc03483b50df6 0xd844a3811107ea)) (q (w 0x843cd8451126e 0x1e5c01c878f024a 0xcc3bd83750036 0x1ce09980e080db) (w 0x1f6010880901c1 0x49a043c02114d9 0x66c07289291116 0x1d2414c852b015e)))) (q (q (q (w 0x1e6406c85690ad6 0x194004872f010e 0x74191804300b2 0x25741f7839b0746) (w 0x1e4c2d48451076a 0x47403e82470562 0x1e5c03687950032 0xcc3bd83750036)) (q (w 0x7c2019c0390f1e 0x384036c3b30056 0x8400d87970066 0xe43c783750ef6) (w 0x1e4422e809c8067 0x13c3cb40338066 0x1e3c019878508c6 0x19c3f640338072))) (q (q (w 0x13e3aa81070073 0xfc3cb837500e5 0xcc39d877b0042 0xc01a801e80e7) (w 0x1bec217401f8816 0x7c0628455006b 0x1e3c205823b1396 0x434039878508be)) (q (w 0x1e5c01084510baa 0x1dec019873b007e 0x297401a836e803f 0x314205802108a2) (w 0x1e1422f878f00ba 0xcc39d803f0f2e 0x17439d40358ef6 0x23a44a540738066))))) (q (q (q (q (w 0x50c4e585851276 0xd41d9807314ba 0x1e3c06284550816 0xfc3cb878508be) (w 0x11443bd80330e76 0x64c30b8938806b 0x91c0f281b5039a 0x1e4c2d0879509ea)) (q (w 0x1d40da80a680e7 0x12e40c3819300ee 0x1cc2e88365068e 0xd1449a87930a52) (w 0xfc3cb80070646 0xa4c004800b05c6 0x102c00f876f0862 0x1cbc550818f01ca))) (q (q (w 0x1eb44198149035a 0x19b434586f50d12 0x1c0a281770d1a 0x1e3c06284550eaa) (w 0x1cec01f879708be 0x1e6c228877b0066 0x9c217400b8042 0x8422880350016)) (q (w 0x117c3c780c50816 0x1dec01f87970f0a 0x662005c0330e76 0x2c013c0030816) (w 0x11443c2845f0f1e 0xcc39d803f0f2e 0x6dc01c400b8ef6 0xfc3cb80210f36)))) (q (q (q (w 0xd8c22380030ef6 0xcc39d810b0016 0x20bc034400388a2 0x843cd81c70eaa) (w 0x15c3bd803f0f2e 0x42c0058363088e 0xc22880330e76 0x41c15389488007)) (q (w 0x17443aa8009003a 0x11440318a0306c2 0x1e5c00380210f36 0x1dec019873b007e) (w 0x212200ec0030016 0x1402f83a1126a 0x1dec019873b08a2 0x2592002c0030016))) (q (q (w 0x1e6c0e38067006e 0x1dec01f87970042 0x1400484130016 0x1144019873b0006) (w 0x11440028a5d0072 0xe00580330e76 0x734145895511e5 0x93c152824703da)) (q (w 0x48c0a04005800e 0x7142128a5d013e 0x7b40f781cd0366 0xfc3cb8007048e) (w 0x11440028793005e 0x1dbc010879b0b5e 0x1cec01f8797003e 0x2c1ba877b0066)))))) (q (q (q (q (q (w 0xc1a6801d0f2a 0x2c019873b00ce 0xc171804e8007 0x114400f876f0016) (w 0xcc39d80210f36 0x94c04387988007 0x1dec01f87970006 0x72a001c0330e76)) (q (w 0x62c0f681eb047e 0x2a2002c0db000e 0x38a005c3b512ba 0xe04e80030042) (w 0x1dea00ec40b01a1 0x11d43c7803f01be 0x1dea00fc4830bd2 0x8615482a5000e))) (q (q (w 0xbe21b825314e1 0x752019c01f0f2e 0x1e5c019879b086e 0x62c0c04035803e) (w 0x1b242ee8174806f 0x19c23980368073 0x2a5a01bc079018a 0x174433403f84c2)) (q (w 0x1e450981010012 0x12027c0330f36 0x290421e400580ce 0x16cc14682d30306) (w 0x93c01080330f36 0x1c243d987130d1e 0xc00f8797050a 0xd43ca8351000e)))) (q (q (q (w 0x143c2810500af 0x343c7804f0ede 0x1e6c00f8797086e 0x160e680350066) (w 0x73400285270099 0xd43ca801f0f2e 0xb3c05e8038800b 0x10043a481b311f6)) (q (w 0x91c3c7886903de 0x1e64001811d01b6 0x10dc00f879704a6 0xe60338035000e) (w 0xa1416781b314a1 0x1d240f78021049e 0xdc07882470ede 0xe4006878f0fe2))) (q (q (w 0x166c001878500ce 0x1e5c21b82530f32 0x1c019879b003e 0x2474135400d806a) (w 0x1c4c384864d0dde 0x29543b740378bbe 0x6cc01b82a50073 0x166c2d9800303de)) (q (w 0x342938351000a 0x1d2416780350f2a 0x1c019879b10d2 0x7c3cb82530f32) (w 0x40401f4005886e 0x1dbc07e8056806f 0x15402e8009006e 0x1e6c0678755000a))))) (q (q (q (q (w 0x1e5400685270066 0x91c00f8797006a 0x1e5c12987990bce 0x1e5a002c437003e) (w 0x1439d82b30942 0xf43ca400d8442 0x1e1200fc79b0ef6 0x1e5408e85270032)) (q (w 0xce01587e48033 0xed429d81030ac5 0x17cc4db854b098e 0x1e6412980358276) (w 0xe4c222403781e6 0x14e4282856b0712 0x10442638379037e 0x1dec1238327076a))) (q (q (w 0x26f43cc863502b6 0x149c3c2811d0b9a 0x20ea01ec0370f2a 0x6cc0e1824f0272) (w 0xc191839503de 0x13f201fc0050802 0x1eac2c386290aba 0x1dbc01f8767128a)) (q (w 0xc9c1da85f90daa 0x852026c2471412 0x162c02c800902be 0x7e41a0894503de) (w 0x154c511853909f6 0x1e3c02685690ad6 0x175c3c8800508fa 0x91c5048327076a)))) (q (q (q (w 0xfe40c780c2809f 0x124431084290eaa 0x13c0fc84b90776 0xed429c84f90f1e) (w 0x28242a9811d0032 0x1e64070873b01e6 0x177421b8015000a 0x38200ac3c70bb2)) (q (w 0x7ba02ac535007a 0x44a02bc967072e 0x15c4a3805d80d2 0xdc1b080fb01c2) (w 0x543c88055023a 0x15ac1e385690ef6 0x1e6c01e825280ab 0x15e31a86330f32))) (q (q (w 0xf44a380fb00b9 0x1e441a5811d0a86 0x5401184fb0416 0x15a42b583c700aa) (w 0x1dec12380570ef6 0x6bc40b401580ae 0x164004811714c6 0x5b4140839f00c2)) (q (w 0x153c1b083b503f2 0x14f429d811d01f6 0x5407082530a6a 0x1dec123856b0ad2) (w 0x1423e402380ae 0xf400c87911446 0x542b48023006e 0x15c3bd85d7048e))))))) (q (q (q (q (q (q (w 0x27c0e1847e802b 0x3bc0cb833507f2 0x12e41dd873b0eaa 0x1e443c7804f000a) (w 0xdc01e811d0032 0x15c3bd85d90bba 0x541fd872f07ea 0x13e192811c8047)) (q (w 0x1d5202ac55d0c19 0x9416987db0aea 0xac247878f142a 0x75c0fc82410932) (w 0x1542b284db0a7a 0xc53187490336 0x16639d85f5048e 0x5b402c8055125d))) (q (q (w 0x17d43b7804f06c2 0x8c07082530266 0x15c3bd85dd0bb6 0xfbc1fa83b506ea) (w 0x8e00a83fb0e5e 0x104448a848b033d 0xfbc1fa83b504a6 0xe4c070804f01c2)) (q (w 0x15c3bd80150046 0x2140cb83f8809f 0x12e41dd876f0eaa 0x14026803f0e76) (w 0x47400c87910f1e 0x91c0278037007a 0xfd41fd872f0046 0x1dec2ec85dd002a)))) (q (q (q (w 0x17d402a401580ae 0x72407c8565076a 0x38412982f10a6a 0x1e543c9803709c2) (w 0x1e142938529048e 0x5602b877b002a 0x9dc0c7809f02c5 0x1a3c146824d102e)) (q (w 0xaac2da85df0e26 0x70c13d401981da 0x9cc474858d0b22 0x16743c787930a6a) (w 0xc17180190b3e 0x13742e881708033 0x14ac49084f30f2a 0x6cc1da83ef0096))) (q (q (w 0x9413c84b314c6 0xdd41ab8253013e 0x1c2c3d685ff061a 0x8e00185b50bbe) (w 0x4b4012c1b304e9 0x17d44a440378a56 0xdc01ec60d0096 0x17441b0851d0932)) (q (w 0xc341ba83570006 0x9449040378bfe 0x94c01180370f2a 0xc341ba8357024a) (w 0xf4295870b0bfe 0xc2da806b0bbe 0x255c18c40238556 0x1f6c011825b004b))))) (q (q (q (q (w 0x643aa803d0a7a 0x1e3c23280528047 0xf429d80690046 0x8e00c875504a6) (w 0xac0b280830319 0x9743078951094e 0x9dc056859104b6 0x66c0dc80e5013e)) (q (w 0xc5c3978049008a 0x2b43a4853d0fb6 0x16d42ef87130cc2 0x9201bc2ab0006) (w 0x7da012c60d0bee 0x324004403d87ae 0x111408a810f084e 0x943ed803d089e))) (q (q (w 0x16442fb802b12ae 0xdc30686110b0a 0x4ba012c2530816 0x16142c6844f0342) (w 0x95c474802b007a 0x16743c9853504e6 0x1e1400c8755004a 0x96129840b0046)) (q (w 0x94c012883500d1 0x12a012c0190eaa 0xde29d86110782 0x11141da89570079) (w 0x16142c785f50bee 0x674243403f8c1a 0x13c424c81b30afa 0x1e4c194864909ee)))) (q (q (q (w 0x1a401f852b0a6a 0x1c2c40087ad006e 0x1e3c240859f07ce 0x1d540118785004a) (w 0x94c00185d70032 0x6615585b5024a 0x79401881cd029d 0xb043c680430ce6)) (q (w 0x63c1018a350426 0x1f6c0a88247063a 0x17fc29a853d0f26 0x20042d082ab0b6a) (w 0x1a3c0f087550e16 0x6cc3d78201016e 0x86c389864d1146 0x8e00c81250006))) (q (q (w 0x12ac3a481190161 0x1cbc1fa83ef076a 0x91c3c2824b0ad6 0xc8c24d87930652) (w 0x8c3088499083a 0x16d405b88a30366 0x1c2c400864d0556 0x1c4c34781e10eaa)) (q (w 0x6409280030436 0x240d480168047 0xccc08a810f0e5e 0x119401e8785089e) (w 0x17dc034803f12ae 0x1834256802b0b0a 0x1d2420580030c22 0x1b40054017834a)))))) (q (q (q (q (q (w 0x4c43c2804308ca 0x1f6c18b872f0666 0x1d2400b853d0a76 0x1d54011878f034a) (w 0x1c4c347866103c2 0x13ac3cd80190436 0x94c00a80030556 0x4fc397400b824a)) (q (w 0x86c38986610666 0x6943cd81330e92 0x4941298003121a 0x108c22740178562) (w 0x14f4015803d07e6 0x91c18c869b14be 0xccc4d5872f01ca 0x94c20582b10baa))) (q (q (w 0x1c4c33080170eaa 0x5e09280030436 0x5c3a4809b02d1 0x81c01940178ede) (w 0x1e6c00b81328033 0x5e3b782530032 0xc8c194849b0f25 0xc16b841d0366)) (q (w 0x8e3858801016e 0x18443c9852b0321 0x1eb4011849904e6 0x184c10d81330e16) (w 0xac42d081250006 0xa424c80a48047 0x1bbc308815111de 0x14ec330864d1002)))) (q (q (q (w 0xed4389870b0e12 0x131c2a287931456 0x29644de85b10e5a 0x7c31b82070d42) (w 0xc3400180230f36 0x16843b782530bfe 0x2c00b878f0562 0x2c3b78189002a)) (q (w 0xa6c0ed829e8017 0xc6434d853d0ae6 0x94c08685d5048e 0x76c11c856e802f) (w 0x15cc1e6829b03b2 0x1a6c52f853d012e 0x4342ea82470632 0xdd4186884b002e))) (q (q (w 0x5e38682530266 0x8e00589c10e75 0x102c23484b906bd 0x3743c781850f2a) (w 0x21ec05380bd02ce 0x93c01085a102f2 0x1bbc326866f0e1e 0x1c4c34781770e12)) (q (w 0x79a012c003050a 0xb40e680250366 0x63c54f803b029e 0x8c3a482470642) (w 0x8414287130d1e 0xc30980170ede 0x1cec0038253002a 0x24c3a440178016))))) (q (q (q (q (w 0x44e080f7080a 0x1c2434786ef06ba 0x93c14280bf0e26 0x137c52a876f0042) (w 0x1cac3aa87930f1e 0x18dc48689bd0032 0xc00b879b003e 0x94c2ff830d002a)) (q (w 0x6005873b000e 0x2e06080270039 0x25e416682ff03c9 0x249416f80a30086) (w 0xc740c7887902c6 0xb4c12381cd0432 0x166c05a814b001e 0x1d24330868f0b62))) (q (q (w 0xa14389864d07aa 0x3e12782a50006 0x3c076831f0ea9 0x1043ca83d50e92) (w 0x1934152824f0b9a 0x5e00182850e26 0x2a00ec1ab0e75 0x1d2420a878f08d2)) (q (w 0x173402080e5003a 0xc14287130c9a 0xb4c40f400b8e76 0x1a3c00b800b026e) (w 0x2e00182850e26 0x1d540dd845702c5 0xbb417c87ab031e 0x1cec00182470632)))) (q (q (q (w 0x166c0058007800e 0x1a005c7990072 0x29543b780f5001e 0x1cec02087950b36) (w 0x1e640058791000a 0x600080e1002a 0xed2003c4ab0fc9 0x81c3a480070966)) (q (w 0x182a003c79904a6 0x3ac24c83b10112 0xb144dd80bd049a 0x81c2f984e3000e) (w 0x193400c878f0b9a 0x16c42ef870b0e26 0x1e6412980350f2a 0x1dec15780030b42))) (q (q (w 0x138a003c799137a 0x131c1848599137a 0xb4451b83b50822 0x81c2e68035000e) (w 0x1e643cd82530be6 0x43bd86350c66 0x143c84001802a 0x1e04083b4800b)) (q (w 0x9d2002c0050e75 0x54c004400b84b6 0x1bc028805b02e6 0x261248091095e) (w 0x68c0488007011d 0x1c1f983b4800f 0x1e0d182490122 0x1e6a007c99d0f2d)))))))) (q (q (q (q (q (q (w 0xb4c16d84b91336 0x47c1e283a90f32 0x1e542de800301ea 0x1e6200ac00d10fe) (w 0x94c3bf401784a6 0x7600787908033 0x1dd200fca570e95 0x3c00c402184a6)) (q (w 0x161452b87568047 0x1d2401185e3056e 0x116c03880af0f2e 0xf12011c01d06a2) (w 0x127c22d876f01ea 0xb4c3cb887f003a 0x7e00f87a0804b 0x8c3ba8a570e89))) (q (q (w 0x63c01280af003e 0x178c19083190b0a 0x1e5c233887f048e 0x8200fc00f0032) (w 0x3c233801f0546 0x120c3cb401f8f2e 0xdd4503801f0043 0x7e0078797024a)) (q (w 0x3c00f801b0031 0x14443cb40198f2e 0xb3c1018320803f 0x1d5415b87488047) (w 0x1c4011807b015e 0x7422d801f06a2 0x1e5c233876f048e 0xa8c3b7401f875a)))) (q (q (q (w 0x7e3cb8467003e 0x7c011c01b0759 0x6601080190f2e 0x1442aa83f30141) (w 0x90400383b500fe 0x12c412480ff02aa 0x1d5439784b90f32 0xd0c21e86310e92)) (q (w 0xdd41a8822d119a 0x197c07a82ad001e 0x1b04001887f0f2a 0x6400e81350d1a) (w 0x295c069401f8f2e 0x8615681250256 0x27c057882d0e91 0x162421d80030042))) (q (q (w 0x1e1423888750b0a 0x1a3432f878f003e 0x3d400c8797026a 0x3c00b401f803a) (w 0x5841db8006802f 0x34c06380d70cbe 0x4940b7811f0d06 0x8616380f5055a)) (q (w 0x4c47a81cf0469 0x19f437a83130686 0xf3c34586970cb6 0xd4407a82c314f2) (w 0x4e156824f008e 0x10c02480070e5d 0x19a448184b90886 0x7f4189400782c2))))) (q (q (q (q (w 0x1ed4419869704d6 0x1d544b982d90d12 0x19ec00981fb000e 0xab402382870c86) (w 0x28c05980f5049e 0x1e1a880af0e92 0x241da855105d1 0x31c06b81610492)) (q (w 0x1e543a48007031e 0x170c010809f015e 0x7424f81250f36 0xb1c2d2879710fe) (w 0x21d43c240078032 0x1e5c003879b0b86 0x1dbc00f80170f1e 0x1e3cb84670006))) (q (q (w 0x1dbc06583110029 0x4416380b70b56 0x1c3cb801d0032 0x3c002879708ce) (w 0x43cb40078002 0x70c20185e90013 0x1c0054013800e 0x178c2e38a068017)) (q (w 0x5e0038276802b 0x122200cc00704b1 0x1c0e1401d800e 0x1e00380e6803f) (w 0x1cec002846f0011 0x3e000800e8043 0x35c1a880650f09 0x10c0e687b7029a)))) (q (q (q (w 0x33416d81ef03ce 0x7c423800b0f36 0xc009878f024a 0x3407a887f0f2a) (w 0x6c1ba80148017 0x3c3c8800b0ef6 0x49400980010f2e 0x1e003876f0042)) (q (w 0xc3a005c00f0f21 0x137c29287f702fa 0x2a006c00706a2 0x4e1d6800f8442) (w 0x1bbc467817d11e9 0x56003852506a2 0x196c094809f002d 0x1cbc0cd8049002a))) (q (q (w 0x130c3a4875511b6 0x91c2c5800d003a 0x10dc00280f50bc6 0x2c00785ff0006) (w 0x6c3c9887f0f2a 0xe00380130012 0x39407783e30ea9 0x3600c8437000a)) (q (w 0xe00480030661 0x8a007c02f0015 0x1e5c43f879502d6 0x10dc00280f5001e) (w 0xc3c780110f26 0x5aa002c0070016 0x1e54009801b001a 0x1dbc000879710fe)))))) (q (w 0x1e3c3c9800b000a 0x211c3cd80070006 0x12 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  intro h20 h48 h64 h81 h92 h94 h112 h116 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u84 := (R (R (R Z4025 u20 20) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u53 := (R (R Z4135 u48 48) u112 112)
  have u117 := (R (R Z4136 u48 48) u112 112)
  have good : Claims4 f s2714885 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1081 21),(R u57 Z2067 57),(R u64 Z3160 64)⟩,⟨Z335,Z1343,(R Z2275 u112 112),Z3568⟩,⟨Z541,Z1596,(R (R Z2591 u116 116) u122 122),Z3830⟩,⟨Z737,Z1839,(R u57 Z2928 57),Z4078⟩⟩,⟨⟨(R u65 Z70 65),Z1154,Z2141,Z3254⟩,⟨Z460,Z1395,Z2347,Z3637⟩,⟨Z563,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2646,Z3878⟩,⟨Z804,(R Z1868 u116 116),(R u57 Z2950 57),Z4152⟩⟩,⟨⟨Z139,(R u120 (R u84 Z1221 84) 120),Z2194,Z3322⟩,⟨Z486,Z1506,Z2400,Z3708⟩,⟨Z613,Z1754,Z2797,Z3939⟩,⟨(R u84 Z923 84),(R u101 Z1933 101),(R u57 Z3015 57),(R u84 Z923 84)⟩⟩,⟨⟨(R u84 Z183 84),(R u121 Z1277 121),Z2239,Z3439⟩,⟨Z506,Z1571,(R u121 Z2516 121),Z3757⟩,⟨(R Z665 u69 69),Z1799,(R u120 Z2901 120),(R (R Z4041 u48 48) u112 112)⟩,⟨(R u84 Z1018 84),(R u101 Z1997 101),(R (R (R Z3099 u116 116) u122 122) u128 128),(R u84 Z1018 84)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1108 85),(R Z2086 u33 33),Z3183⟩,⟨Z360,Z1362,(R u37 Z2290 37),Z3574⟩,⟨Z546,Z1600,Z2598,Z3858⟩,⟨Z751,Z1845,(R u121 Z2937 121),Z4107⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1166 85),Z2158,(R Z3261 u128 128)⟩,⟨Z466,Z1401,Z2362,Z3652⟩,⟨Z587,Z1726,Z2661,Z3886⟩,⟨Z811,(R u37 Z1875 37),(R u57 Z2955 57),Z811⟩⟩,⟨⟨Z159,(R u120 (R u84 Z1227 84) 120),Z2219,Z3331⟩,⟨Z492,Z1514,Z2421,Z3715⟩,⟨(R Z617 u92 92),(R Z1761 u97 97),Z2824,(R (R Z3952 u48 48) u112 112)⟩,⟨Z929,(R u101 Z1938 101),(R u121 Z3029 121),Z929⟩⟩,⟨⟨Z258,Z1309,Z2253,Z3458⟩,⟨Z515,Z1580,Z2545,Z3780⟩,⟨Z681,Z1810,(R (R u120 (R Z2910 u116 116) 120) u128 128),Z4049⟩,⟨(R (R u84 Z1038 84) u116 116),Z2009,(R (R (R (R Z3104 u92 92) u116 116) u122 122) u128 128),(R (R u84 Z1038 84) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1129,(R u121 Z2102 121),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨Z405,Z1366,(R u101 Z2313 101),Z3598⟩,⟨Z554,(R u64 Z1616 64),Z2616,Z3863⟩,⟨Z778,Z1851,(R u121 Z2941 121),(R (R Z4124 u48 48) u112 112)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1170 85),(R Z2167 u122 122),(R u64 Z3268 64)⟩,⟨Z472,Z1410,Z2374,Z3661⟩,⟨Z591,Z1730,(R (R Z2776 u53 53) u56 56),Z3919⟩,⟨(R Z827 u112 112),(R u101 Z1891 101),(R u57 Z3001 57),(R Z827 u112 112)⟩⟩,⟨⟨(R u84 Z173 84),(R u57 Z1242 57),Z2223,Z3351⟩,⟨Z498,Z1521,Z2427,Z3722⟩,⟨(R Z642 u5 5),Z1773,(R u120 Z2840 120),Z3966⟩,⟨Z956,Z1958,(R u121 Z3039 121),Z956⟩⟩,⟨⟨(R Z297 u69 69),Z1313,Z2263,Z3488⟩,⟨Z520,Z1585,Z2562,Z3786⟩,⟨Z710,(R Z1815 u97 97),(R u57 Z2917 57),Z4057⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2044,(R Z3129 u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1140 21),Z2135,(R u64 Z3221 64)⟩,⟨(R u65 Z440 65),(R Z1390 u92 92),Z2329,Z3619⟩,⟨Z558,(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z2642 u116 116),Z3872⟩,⟨Z783,Z1862,(R (R u121 Z2945 121) u122 122),(R (R Z4139 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z126 65),(R u120 (R u84 Z1215 84) 120),Z2188,Z3317⟩,⟨Z476,(R u21 Z1461 21),Z2382,Z3668⟩,⟨Z602,Z1750,(R u120 Z2792 120),Z3928⟩,⟨(R (R Z906 u17 17) u20 20),(R u37 Z1910 37),(R u57 Z3011 57),(R (R Z906 u17 17) u20 20)⟩⟩,⟨⟨(R u84 Z177 84),(R u121 Z1265 121),Z2231,Z3410⟩,⟨Z502,Z1559,(R Z2432 u112 112),Z3746⟩,⟨Z651,(R Z1788 u33 33),Z2850,Z3980⟩,⟨(R u84 Z970 84),(R u101 Z1986 101),(R u64 Z3057 64),(R u84 Z970 84)⟩⟩,⟨⟨Z309,(R (R Z1338 u92 92) u122 122),(R Z2270 u112 112),Z3540⟩,⟨Z525,Z1589,Z2573,Z3792⟩,⟨(R Z723 u94 94),Z1821,(R u57 Z2923 57),Z4067⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u120 Z2053 120),(R u121 Z3143 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1085 21),(R u57 Z2070 57),Z3166⟩,⟨Z346,Z1349,(R u37 Z2278 37),Z3569⟩,⟨Z542,Z1597,(R Z2592 u122 122),Z3833⟩,⟨Z747,Z1842,(R u57 Z2929 57),Z4104⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1156 85),Z2142,(R Z3258 u128 128)⟩,⟨Z462,Z1397,Z2348,Z3644⟩,⟨Z564,Z1712,Z2649,Z3881⟩,⟨Z805,(R Z1869 u116 116),(R u57 Z2952 57),Z4153⟩⟩,⟨⟨Z141,Z1222,Z2195,Z3325⟩,⟨Z488,Z1511,Z2401,Z3710⟩,⟨(R Z614 u92 92),Z1755,(R Z2804 u117 117),Z3944⟩,⟨(R u84 Z924 84),(R u101 Z1934 101),(R u121 Z3026 121),(R u84 Z924 84)⟩⟩,⟨⟨(R u84 Z184 84),(R u121 Z1280 121),Z2243,Z3449⟩,⟨Z507,Z1572,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3763⟩,⟨(R Z666 u69 69),Z1800,(R (R u120 (R Z2906 u116 116) 120) u128 128),Z4042⟩,⟨(R u84 Z1027 84),(R u101 Z1998 101),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u128 128),(R u84 Z1027 84)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1109 85),(R u121 Z2093 121),(R (R Z3205 u122 122) u128 128)⟩,⟨Z402,Z1363,(R u101 Z2304 101),Z3577⟩,⟨Z547,Z1605,Z2604,Z3859⟩,⟨Z770,Z1846,(R u121 Z2938 121),Z4111⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1167 85),Z2161,(R Z3262 u128 128)⟩,⟨Z469,Z1404,Z2365,Z3653⟩,⟨Z588,Z1727,Z2753,Z3888⟩,⟨Z815,(R u37 Z1879 37),(R u57 Z2956 57),Z815⟩⟩,⟨⟨(R Z162 u20 20),(R u120 Z1228 120),Z2220,Z3337⟩,⟨Z495,Z1517,Z2424,Z3716⟩,⟨Z619,(R Z1763 u97 97),(R u120 Z2837 120),Z3954⟩,⟨(R Z934 u81 81),(R u101 Z1939 101),(R u121 Z3036 121),(R Z934 u81 81)⟩⟩,⟨⟨Z261,Z1310,Z2257,Z3462⟩,⟨Z516,Z1582,Z2548,Z3782⟩,⟨Z687,Z1811,(R (R u120 (R Z2911 u116 116) 120) u128 128),Z4050⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),Z2011,Z3105,(R (R (R u84 Z1039 84) u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1130 21),(R u121 Z2106 121),Z3211⟩,⟨Z429,Z1367,(R u101 Z2317 101),Z3610⟩,⟨Z555,Z1627,Z2618,Z3864⟩,⟨Z779,Z1855,(R u121 Z2942 121),(R (R Z4133 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z116 65),Z1182,(R Z2168 u122 122),(R u64 Z3271 64)⟩,⟨Z473,Z1413,Z2375,Z3663⟩,⟨Z592,Z1732,(R (R Z2777 u53 53) u56 56),Z3923⟩,⟨Z883,(R u101 Z1895 101),(R u57 Z3002 57),Z883⟩⟩,⟨⟨Z174,(R u57 Z1245 57),Z2225,Z3353⟩,⟨Z499,Z1553,Z2428,Z3724⟩,⟨Z645,Z1774,(R u120 Z2841 120),Z3971⟩,⟨(R u84 Z967 84),(R u37 Z1969 37),(R u121 Z3040 121),(R u84 Z967 84)⟩⟩,⟨⟨(R Z298 u69 69),Z1314,Z2264,Z3521⟩,⟨Z521,Z1586,Z2563,Z3787⟩,⟨Z719,(R Z1817 u97 97),(R u57 Z2918 57),Z4058⟩,⟨(R u85 Z1060 85),(R u120 Z2047 120),(R u121 Z3132 121),(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1141 21),Z2138,Z3227⟩,⟨(R u65 Z443 65),(R Z1391 u92 92),Z2335,Z3620⟩,⟨Z559,(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z2643 u116 116),Z3874⟩,⟨Z788,(R Z1865 u116 116),(R u57 Z2947 57),(R (R Z4140 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z128 65),Z1216,Z2191,Z3318⟩,⟨Z477,(R u85 Z1487 85),Z2394,Z3670⟩,⟨Z604,Z1751,(R u120 Z2793 120),(R (R Z3931 u48 48) u112 112)⟩,⟨(R u84 Z920 84),(R u37 Z1911 37),(R u57 Z3012 57),(R u84 Z920 84)⟩⟩,⟨⟨(R u84 Z179 84),(R u121 Z1268 121),Z2232,Z3432⟩,⟨Z503,Z1560,(R Z2433 u112 112),Z3749⟩,⟨Z654,Z1796,(R Z2858 u117 117),Z4034⟩,⟨(R u84 Z971 84),(R u101 Z1987 101),(R u64 Z3063 64),(R u84 Z971 84)⟩⟩,⟨⟨Z331,(R (R Z1339 u94 94) u122 122),(R Z2271 u112 112),Z3546⟩,⟨Z528,Z1591,Z2586,Z3810⟩,⟨Z724,Z1822,(R u57 Z2925 57),(R (R Z4070 u48 48) u112 112)⟩,⟨Z1076,(R u120 Z2056 120),(R u121 Z3144 121),Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1103 85),(R u57 Z2074 57),Z3168⟩,⟨(R Z350 u69 69),Z1352,(R u37 Z2284 37),Z3570⟩,⟨Z544,Z1598,(R (R Z2593 u116 116) u122 122),Z3835⟩,⟨Z748,Z1843,(R u121 Z2935 121),(R (R Z4105 u48 48) u112 112)⟩⟩,⟨⟨Z87,(R u85 Z1157 85),Z2143,(R Z3259 u128 128)⟩,⟨Z463,Z1398,(R Z2353 u48 48),Z3645⟩,⟨Z565,Z1723,Z2650,Z3883⟩,⟨Z806,(R Z1870 u116 116),(R u57 Z2953 57),Z806⟩⟩,⟨⟨Z148,(R u120 Z1223 120),Z2217,Z3327⟩,⟨Z489,Z1512,(R Z2406 u48 48),Z3712⟩,⟨(R Z615 u92 92),Z1758,Z2806,Z3945⟩,⟨(R u84 Z925 84),(R u101 Z1936 101),(R u121 Z3027 121),(R u84 Z925 84)⟩⟩,⟨⟨(R u84 Z186 84),Z1288,Z2251,Z3454⟩,⟨Z512,Z1573,Z2541,Z3775⟩,⟨(R Z669 u69 69),Z1808,(R (R u120 (R Z2907 u116 116) 120) u128 128),Z4043⟩,⟨(R (R u84 Z1036 84) u92 92),(R u101 Z1999 101),(R (R (R Z3101 u92 92) u122 122) u128 128),(R (R u84 Z1036 84) u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1112 85),(R u121 Z2096 121),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨Z403,Z1364,(R u101 Z2310 101),Z3578⟩,⟨Z548,Z1606,Z2607,Z3861⟩,⟨Z776,Z1848,(R u121 Z2939 121),Z4113⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1168 85),(R Z2164 u122 122),Z3263⟩,⟨Z470,Z1406,Z2372,Z3656⟩,⟨Z589,Z1728,Z2770,Z3891⟩,⟨Z820,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2999,Z820⟩⟩,⟨⟨(R Z164 u20 20),Z1235,Z2221,Z3339⟩,⟨Z496,Z1518,Z2425,Z3718⟩,⟨Z621,Z1765,(R u120 Z2838 120),Z3964⟩,⟨Z936,(R u101 Z1940 101),(R u121 Z3037 121),Z936⟩⟩,⟨⟨Z262,Z1311,Z2258,Z3465⟩,⟨Z518,Z1583,Z2551,Z3783⟩,⟨Z694,(R Z1813 u97 97),(R u57 Z2914 57),Z4055⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),Z2024,(R u57 Z3106 57),(R (R (R u84 Z1040 84) u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1131 21),(R u121 Z2109 121),(R u64 Z3214 64)⟩,⟨(R u65 Z434 65),(R Z1388 u92 92),(R u101 Z2320 101),Z3613⟩,⟨Z556,Z1640,Z2619,Z3866⟩,⟨Z780,Z1857,(R u121 Z2943 121),(R (R Z4134 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1205 u20 20) u56 56),(R Z2169 u122 122),(R u64 Z3277 64)⟩,⟨Z474,(R u21 Z1449 21),(R Z2377 u112 112),Z3665⟩,⟨Z596,(R Z1735 u33 33),(R u120 Z2790 120),Z3924⟩,⟨Z901,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z3003 57),Z901⟩⟩,⟨⟨(R u84 Z175 84),(R u57 Z1248 57),Z2226,Z3359⟩,⟨Z500,Z1554,(R Z2430 u112 112),Z3742⟩,⟨Z648,Z1782,(R u120 Z2842 120),(R (R Z3972 u48 48) u112 112)⟩,⟨(R u84 Z968 84),(R u37 Z1972 37),(R u121 Z3041 121),(R u84 Z968 84)⟩⟩,⟨⟨Z305,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2265,Z3522⟩,⟨Z522,Z1587,Z2565,Z3789⟩,⟨(R Z720 u94 94),Z1818,(R u57 Z2921 57),Z4063⟩,⟨(R u85 Z1062 85),(R u120 Z2049 120),(R u121 Z3137 121),(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u21 Z1143 21),Z2139,Z3237⟩,⟨Z455,(R Z1392 u92 92),Z2336,Z3632⟩,⟨Z560,(R (R Z1656 u94 94) u128 128),(R Z2644 u116 116),Z3875⟩,⟨Z789,Z1866,(R u57 Z2948 57),Z4141⟩⟩,⟨⟨(R u65 Z129 65),(R u120 Z1217 120),Z2192,Z3319⟩,⟨Z478,(R Z1496 u94 94),Z2395,Z3706⟩,⟨Z609,Z1752,(R u120 Z2794 120),Z3932⟩,⟨(R u84 Z921 84),(R u37 Z1913 37),(R u57 Z3013 57),(R u84 Z921 84)⟩⟩,⟨⟨(R u84 Z181 84),(R u121 Z1271 121),Z2233,Z3433⟩,⟨Z504,Z1562,Z2488,Z3752⟩,⟨Z656,Z1797,(R u120 Z2888 120),Z4035⟩,⟨(R u84 Z972 84),(R u101 Z1995 101),(R u64 Z3070 64),(R u84 Z972 84)⟩⟩,⟨⟨Z333,(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z2272 u112 112),Z3563⟩,⟨Z531,Z1592,(R (R Z2588 u116 116) u122 122),Z3816⟩,⟨Z734,Z1828,(R u57 Z2926 57),Z4071⟩,⟨(R u21 Z1077 21),(R Z2059 u112 112),(R u121 Z3150 121),(R u21 Z1077 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u85 Z1106 85),(R u57 Z2076 57),(R u64 Z3172 64)⟩,⟨(R Z352 u69 69),Z1358,(R u37 Z2287 37),Z3572⟩,⟨Z545,Z1599,Z2594,Z3854⟩,⟨Z749,Z1844,(R u121 Z2936 121),Z4106⟩⟩,⟨⟨Z88,(R u85 Z1159 85),Z2156,(R Z3260 u128 128)⟩,⟨Z465,Z1400,Z2361,Z3651⟩,⟨Z586,Z1724,Z2655,Z3885⟩,⟨Z809,(R u37 Z1873 37),(R u57 Z2954 57),Z809⟩⟩,⟨⟨Z150,(R u120 (R u84 Z1226 84) 120),Z2218,Z3328⟩,⟨Z491,Z1513,Z2420,Z3713⟩,⟨(R Z616 u92 92),(R Z1760 u97 97),Z2823,Z3946⟩,⟨Z926,(R u101 Z1937 101),(R u121 Z3028 121),Z926⟩⟩,⟨⟨(R u84 Z187 84),Z1296,Z2252,Z3456⟩,⟨Z513,Z1577,Z2544,Z3776⟩,⟨Z677,Z1809,(R (R u120 Z2909 120) u128 128),Z4048⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),(R u101 Z2000 101),(R (R (R Z3102 u92 92) u116 116) u122 122),(R (R (R u84 Z1037 84) u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1128 u94 94),(R u121 Z2100 121),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨Z404,Z1365,(R u101 Z2311 101),Z3579⟩,⟨Z551,Z1609,Z2615,Z3862⟩,⟨Z777,Z1849,(R u121 Z2940 121),(R (R Z4115 u48 48) u112 112)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1169 85),(R Z2166 u122 122),(R u64 Z3265 64)⟩,⟨Z471,Z1407,Z2373,Z3658⟩,⟨Z590,Z1729,Z2771,(R (R Z3909 u48 48) u112 112)⟩,⟨(R Z825 u112 112),(R u101 Z1889 101),(R u57 Z3000 57),(R Z825 u112 112)⟩⟩,⟨⟨Z172,(R u57 Z1239 57),Z2222,Z3341⟩,⟨Z497,Z1519,Z2426,Z3721⟩,⟨Z622,Z1770,(R u120 Z2839 120),Z3965⟩,⟨Z954,(R u101 Z1941 101),(R u121 Z3038 121),Z954⟩⟩,⟨⟨Z288,Z1312,Z2259,Z3467⟩,⟨Z519,Z1584,Z2557,Z3784⟩,⟨Z697,(R Z1814 u97 97),(R u57 Z2916 57),(R (R Z4056 u48 48) u112 112)⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),(R u120 Z2043 120),(R u57 Z3117 57),(R (R (R u84 Z1041 84) u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1133 21),Z2117,(R u64 Z3219 64)⟩,⟨(R u65 Z437 65),(R Z1389 u92 92),Z2325,Z3614⟩,⟨Z557,(R (R Z1653 u92 92) u94 94),(R Z2641 u116 116),Z3868⟩,⟨Z782,Z1859,(R u121 Z2944 121),(R (R Z4138 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z118 65),(R u84 Z1213 84),Z2170,(R u64 (R (R Z3288 u48 48) u56 56) 64)⟩,⟨Z475,(R u21 Z1456 21),(R Z2379 u112 112),Z3666⟩,⟨Z598,Z1749,(R u120 Z2791 120),Z3925⟩,⟨Z903,(R u37 Z1907 37),(R u57 Z3010 57),Z903⟩⟩,⟨⟨Z176,(R u57 Z1251 57),Z2227,Z3408⟩,⟨Z501,Z1558,(R Z2431 u112 112),Z3745⟩,⟨Z650,Z1785,Z2849,Z3979⟩,⟨(R u84 Z969 84),(R u101 Z1985 101),Z3052,(R u84 Z969 84)⟩⟩,⟨⟨Z308,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2269,Z3524⟩,⟨Z524,Z1588,Z2567,Z3791⟩,⟨(R Z722 u94 94),Z1820,(R u57 Z2922 57),Z4064⟩,⟨(R u85 Z1066 85),Z2050,(R u121 Z3138 121),(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u21 Z1144 21),Z2140,Z3251⟩,⟨Z459,Z1393,Z2346,Z3635⟩,⟨Z561,(R (R Z1657 u92 92) u128 128),(R Z2645 u116 116),Z3876⟩,⟨Z794,(R Z1867 u116 116),(R u57 Z2949 57),Z4147⟩⟩,⟨⟨(R u65 Z130 65),(R u84 Z1219 84),Z2193,Z3321⟩,⟨Z479,Z1503,Z2399,Z3707⟩,⟨(R Z612 u92 92),Z1753,(R u120 Z2795 120),Z3933⟩,⟨(R u84 Z922 84),(R u101 Z1932 101),(R u57 Z3014 57),(R u84 Z922 84)⟩⟩,⟨⟨Z182,(R u121 Z1274 121),Z2237,Z3437⟩,⟨Z505,Z1565,(R u57 Z2490 57),Z3756⟩,⟨Z663,Z1798,(R u120 Z2895 120),Z4038⟩,⟨(R Z988 u81 81),(R u101 Z1996 101),Z3076,(R Z988 u81 81)⟩⟩,⟨⟨Z334,Z1341,(R Z2274 u112 112),Z3564⟩,⟨Z532,Z1595,(R (R Z2589 u116 116) u122 122),Z3823⟩,⟨Z736,Z1834,(R u57 Z2927 57),Z4077⟩,⟨(R u21 Z1080 21),Z2064,Z3158,(R u21 Z1080 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
