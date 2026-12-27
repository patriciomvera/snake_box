import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2722678 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3522841) (lf 548871) (lf 548871)) (node (lf 811043) (lf 100067638165556) (lf 811043) (lf 811043)) (lf 35737953509409) (lf 6510338129)) (node (node (lf 15944059559941) (lf 3277139) (lf 15944059559941) (lf 15944059559941)) (node (lf 90673421238059478307602444) (lf 139652339056726) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 745549) (lf 139104396091597)) (node (node (lf 47830836371463) (lf 3506557) (lf 47830836371463) (lf 47830836371463)) (lf 33538930286629) (lf 14027448465) (lf 2056439)) (node (node (lf 846764701413228684) (lf 16644276252) (lf 846764701413228684) (lf 846764701413228684)) (lf 106115557187765) (lf 53332555702301) (lf 2089087))) (node (node (node (lf 78582687194285503361908741) (lf 3211559) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 99517413499013) (lf 13087719478) (lf 99517413499013) (lf 99517413499013)) (lf 1153027620231053472) (lf 6913040483)) (node (node (lf 113809185431687) (lf 3293533) (lf 113809185431687) (lf 113809185431687)) (node (lf 7449468967) (lf 15772467302) (lf 7449468967) (lf 7449468967)) (lf 6241787981) (lf 110620845065368920025317422)) (node (node (lf 100615985488007) (lf 100065222246416) (lf 100615985488007) (lf 100615985488007)) (lf 31339772698647) (lf 5839151123) (lf 8523800663)) (node (node (lf 8191210140627843104918) (lf 16644292638) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7084401006900703232156) (lf 15101304989) (lf 141304359002337))) (node (node (node (lf 10134560903) (lf 3506485) (lf 10134560903) (lf 10134560903)) (node (lf 127004935774343) (lf 126456722931776) (lf 127004935774343) (lf 127004935774343)) (lf 1876165) (lf 108203214782563847118798918)) (node (node (lf 7674638256168252850316) (lf 3408231) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 35737416605713) (lf 16913465468) (lf 35737416605713) (lf 35737416605713)) (lf 15906480269) (lf 9372022478413690945710)) (node (node (lf 87971199107208) (lf 10939990040) (lf 87971199107208) (lf 87971199107208)) (lf 9076653868811560468630) (lf 5839151175) (lf 17181909238)) (node (node (lf 35736342732817) (lf 14362632278) (lf 35736342732817) (lf 35736342732817)) (lf 69823216672799) (lf 53332689936415) (lf 141303956119745))) (node (node (node (lf 92918464454791) (lf 3506497) (lf 92918464454791) (lf 92918464454791)) (node (lf 1433773) (lf 16107044931) (lf 1433773) (lf 1433773)) (lf 15503777927) (lf 1007723)) (node (node (lf 29139004497941) (lf 3482023) (lf 29139004497941) (lf 29139004497941)) (lf 8855301943827497320592) (lf 13893165199) (lf 1153054011731607728)) (node (node (lf 120407194820755) (lf 139648178307096) (lf 120407194820755) (lf 120407194820755)) (lf 35738222026805) (lf 1794139) (lf 2072701)) (node (node (lf 106113677893785) (lf 17046986878) (lf 106113677893785) (lf 106113677893785)) (lf 105015642808479) (lf 140202833862815) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 3293467) (lf 1204357) (lf 1204357)) (node (lf 1859747) (lf 117659824472116) (lf 1859747) (lf 1859747)) (lf 11806208975238511067168) (lf 12986944728738600452128)) (node (node (lf 95117487743109) (lf 3490135) (lf 95117487743109) (lf 95117487743109)) (node (lf 15906250925) (lf 15772418144) (lf 15906250925) (lf 15906250925)) (lf 1695949) (lf 139104127590573)) (node (node (lf 87421443301523) (lf 3408255) (lf 87421443301523) (lf 87421443301523)) (lf 93091568025198314593337380) (lf 15101206733) (lf 2056419)) (node (node (lf 990895282651873420) (lf 10940039198) (lf 990895282651873420) (lf 990895282651873420)) (lf 139100906021045) (lf 12839366271999406604316) (lf 14093884496544365527102))) (node (node (node (lf 11074117765) (lf 3195179) (lf 11074117765) (lf 11074117765)) (node (lf 8412490009117514285188) (lf 126456051843126) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 581699) (lf 59930162274341)) (node (node (lf 113811198828687) (lf 3375457) (lf 113811198828687) (lf 113811198828687)) (node (lf 12819243183) (lf 139653412798566) (lf 12819243183) (lf 12819243183)) (lf 7315497029) (lf 132507192058031)) (node (node (lf 6715326495144419672198) (lf 117657408552976) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 93696104730989123407855654) (lf 1728659) (lf 7986667575)) (node (node (lf 18144022470681) (lf 1376419) (lf 18144022470681) (lf 18144022470681)) (lf 35738356244535) (lf 16980353229) (lf 141304358969537))) (node (node (node (lf 11208351879) (lf 3424567) (lf 11208351879) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 16644571200) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 15369543813) (lf 1108016365720846534)) (node (node (lf 1543675923) (lf 3539303) (lf 1543675923) (lf 1543675923)) (lf 11216124826914795126800) (lf 6376005711) (lf 13577312605488510992432)) (node (node (lf 10738671752) (lf 105563317338136) (lf 10738671752) (lf 10738671752)) (lf 35737953542169) (lf 52232641470535) (lf 2056315)) (node (node (lf 53330676293657) (lf 15302156388) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405495) (lf 69825364418639) (lf 9482770506746634698944))) (node (node (node (lf 11342520455) (lf 3293509) (lf 11342520455) (lf 11342520455)) (node (lf 1433763) (lf 16912449603) (lf 1433763) (lf 1433763)) (lf 8486466157489704943750) (lf 2056427)) (node (node (lf 1237015) (lf 3424627) (lf 1237015) (lf 1237015)) (lf 3557187603) (lf 1712209) (lf 958547)) (node (node (lf 15944730714125) (lf 11275567132) (lf 15944730714125) (lf 15944730714125)) (lf 68723570860085) (lf 6376087579) (lf 14020088513050138345532)) (node (node (lf 106113677861009) (lf 1376323) (lf 106113677861009) (lf 106113677861009)) (lf 7084410014100092207262) (lf 140202699579599) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 3522845) (lf 1335431) (lf 1335431)) (node (lf 10773132750418740527108) (lf 12080472116) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 141300197744801) (lf 141302345474209)) (node (node (lf 918828892453732493) (lf 3227993) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 15906349229) (lf 139653010145376) (lf 15906349229) (lf 15906349229)) (lf 1695939) (lf 1957999)) (node (node (lf 100615985504407) (lf 3539327) (lf 100615985504407) (lf 100615985504407)) (lf 93091568025198314593222676) (lf 123709085556881) (lf 1859763)) (node (node (lf 86441664369572614550798350) (lf 105563719991326) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 139101174472885) (lf 15101305051) (lf 9445881521099734106334))) (node (node (node (lf 1105927) (lf 3326251) (lf 1105927) (lf 1105927)) (node (lf 56628540137479) (lf 16644489270) (lf 56628540137479) (lf 56628540137479)) (lf 1630403) (lf 107598678076771388835266596)) (node (node (lf 26939175854089) (lf 3514795) (lf 26939175854089) (lf 26939175854089)) (node (lf 16040452263) (lf 2031851) (lf 16040452263) (lf 16040452263)) (lf 14027432133) (lf 140203773452495)) (node (node (lf 7896026205551422750854) (lf 15771762704) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 93696104730988573316399126) (lf 14832787653) (lf 16712130743)) (node (node (lf 18144022437905) (lf 12215148598) (lf 18144022437905) (lf 18144022437905)) (lf 35738356211743) (lf 9298167940976811278492) (lf 141304224751857))) (node (node (node (lf 13356032135) (lf 3227961) (lf 13356032135) (lf 13356032135)) (node (lf 792726454291169416) (lf 14362894422) (lf 792726454291169416) (lf 792726454291169416)) (lf 56630687883271) (lf 1108016365720617126)) (node (node (lf 12013723795) (lf 3211631) (lf 12013723795) (lf 12013723795)) (lf 132504104607919) (lf 7449862223) (lf 141303419347153)) (node (node (lf 50029859676187) (lf 123155503644696) (lf 50029859676187) (lf 50029859676187)) (lf 4094124059) (lf 1108007568553951382) (lf 8523833435)) (node (node (lf 106113677910173) (lf 1925283) (lf 106113677910173) (lf 106113677910173)) (lf 106115691372703) (lf 123710025195735) (lf 3187075))) (node (node (node (lf 92919001325701) (lf 3162443) (lf 92919001325701) (lf 92919001325701)) (node (lf 1053944579064430754) (lf 123159664394326) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 14027366537) (lf 62129722662957)) (node (node (lf 30238650343447) (lf 3449251) (lf 30238650343447) (lf 30238650343447)) (lf 12550840499) (lf 62128917192781) (lf 974899)) (node (node (lf 51131384602653) (lf 10469531676) (lf 51131384602653) (lf 51131384602653)) (lf 68723839311925) (lf 14832853147) (lf 141304224653501)) (node (node (lf 7084274890716363292816) (lf 15302197348) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9371810785588483047582) (lf 8265145767599913156766) (lf 3293455)))) (node (node (node (node (lf 873787397950718084) (lf 3522847) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692598437) (lf 138550545711156) (lf 125905692598437) (lf 125905692598437)) (lf 141300197630113) (lf 1153045214564941984)) (node (node (lf 25840603766799) (lf 3391835) (lf 25840603766799) (lf 25840603766799)) (node (lf 4228259887) (lf 16644866148) (lf 4228259887) (lf 4228259887)) (lf 1925339) (lf 69826572574799)) (node (node (lf 118209782161559) (lf 9663963152) (lf 118209782161559) (lf 118209782161559)) (lf 12148162724) (lf 132506252353681) (lf 8389566517)) (node (node (lf 105014166282391) (lf 123155906297886) (lf 105014166282391) (lf 105014166282391)) (lf 103915996946589) (lf 14832853149) (lf 9445881518900173848766))) (node (node (node (lf 2617434119) (lf 3375413) (lf 2617434119) (lf 2617434119)) (node (lf 96218610196615) (lf 13087801408) (lf 96218610196615) (lf 96218610196615)) (lf 1459208065340948484) (lf 129757741613220)) (node (node (lf 82209907429036952849055752) (lf 3424613) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8781505959783715618958) (lf 17047576702) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14832738501) (lf 9372026984762366017742)) (node (node (lf 2214797335) (lf 139647641436176) (lf 2214797335) (lf 2214797335)) (lf 1107989974220161190) (lf 14765670596) (lf 16577781975)) (node (node (lf 53330676293663) (lf 1597475) (lf 53330676293663) (lf 53330676293663)) (lf 34638576148511) (lf 53332690001999) (lf 141304224686273))) (node (node (node (lf 13745036271621) (lf 3375425) (lf 13745036271621) (lf 13745036271621)) (node (lf 96768366002312) (lf 15435874371) (lf 96768366002312) (lf 96768366002312)) (lf 15503843527) (lf 1925227)) (node (node (lf 945853788618670227) (lf 3375473) (lf 945853788618670227) (lf 945853788618670227)) (lf 132504104607917) (lf 16040730831) (lf 1153054011731837136)) (node (node (lf 102815008792731) (lf 15771828248) (lf 102815008792731) (lf 102815008792731)) (lf 16845873339) (lf 6510272537) (lf 16980598971)) (node (node (lf 123705863954585) (lf 2031779) (lf 123705863954585) (lf 123705863954585)) (lf 140200686117023) (lf 140202833862871) (lf 3293443))) (node (node (node (lf 10268844169) (lf 3293515) (lf 10268844169) (lf 10268844169)) (node (lf 3288702989) (lf 15772336214) (lf 3288702989) (lf 3288702989)) (lf 13289160840) (lf 68726792429613)) (node (node (lf 47832447000599) (lf 3391869) (lf 47832447000599) (lf 47832447000599)) (lf 6863008549520194945170) (lf 12396644407632502292496) (lf 811091)) (node (node (lf 85837127663781805736230924) (lf 125354795368476) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 33538661785629) (lf 1810525) (lf 1153060609606910140)) (node (node (lf 1335331) (lf 16107503728) (lf 1335331) (lf 1335331)) (lf 35738356260913) (lf 9371950412022486253726) (lf 3375385))))) (node (node (node (node (node (lf 548883) (lf 3162395) (lf 548883) (lf 548883)) (node (lf 1351843) (lf 105565196386356) (lf 1351843) (lf 1351843)) (lf 11806208975238779568176) (lf 6510321745)) (node (node (lf 24740957921293) (lf 3342675) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879686309) (lf 125359358771296) (lf 11879686309) (lf 11879686309)) (lf 745551) (lf 139104396091565)) (node (node (lf 47832447049751) (lf 3539325) (lf 47832447049751) (lf 47832447049751)) (lf 33538930286613) (lf 132506252353743) (lf 2023651)) (node (node (lf 990879889489084556) (lf 138548935098396) (lf 990879889489084556) (lf 990879889489084556)) (lf 106115557187741) (lf 68725987057693) (lf 14093884496544902529118))) (node (node (node (lf 9463472261) (lf 3227943) (lf 9463472261) (lf 9463472261)) (node (lf 125906229502117) (lf 117659958689846) (lf 125906229502117) (lf 125906229502117)) (lf 1153027620096835744) (lf 15504023779)) (node (node (lf 96217938927759) (lf 3342685) (lf 96217938927759) (lf 96217938927759)) (node (lf 7449600047) (lf 131956831289446) (lf 7449600047) (lf 7449600047)) (lf 7315529805) (lf 110621361574202983892762670)) (node (node (lf 118208171532423) (lf 105562780467216) (lf 118208171532423) (lf 118208171532423)) (lf 34638307680295) (lf 12470404365078690807826) (lf 8523800631)) (node (node (lf 8191210140627843104910) (lf 138549069316126) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 9298023808194401632412) (lf 139103322218701) (lf 141304359002305))) (node (node (node (lf 11208302727) (lf 3522869) (lf 11208302727) (lf 11208302727)) (node (lf 127005875364007) (lf 12885778496) (lf 127005875364007) (lf 127005875364007)) (lf 1613957) (lf 108203214782563847118798886)) (node (node (lf 7674638256168252850312) (lf 3424615) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 62126769446957) (lf 17047683198) (lf 62126769446957) (lf 62126769446957)) (lf 8707854109071898083468) (lf 1974385)) (node (node (lf 10738671766) (lf 11275534360) (lf 10738671766) (lf 10738671766)) (lf 35737953558581) (lf 6376054855) (lf 17181909238)) (node (node (lf 53328528777233) (lf 15033172003) (lf 53328528777233) (lf 53328528777233)) (lf 69823216607263) (lf 69825498701855) (lf 141303419248833))) (node (node (node (lf 9731907719) (lf 3522881) (lf 9731907719) (lf 9731907719)) (node (lf 1417379) (lf 16107724912) (lf 1417379) (lf 1417379)) (lf 127008023109831) (lf 1941739)) (node (node (lf 29138736029701) (lf 3539313) (lf 29138736029701) (lf 29138736029701)) (lf 1466419) (lf 16040845519) (lf 1153054011597390000)) (node (node (lf 981871590655615122) (lf 86871887822876) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738222026781) (lf 6376104027) (lf 14020088513050675347548)) (node (node (lf 123705863938201) (lf 12080971828) (lf 123705863938201) (lf 123705863938201)) (lf 140200551833775) (lf 140202699612375) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 3326235) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 123157382692916) (lf 1351717) (lf 1351717)) (lf 11806208974138999439392) (lf 141302345490653)) (node (node (lf 95118293082253) (lf 3539287) (lf 95118293082253) (lf 95118293082253)) (node (lf 12684992677) (lf 131956428636256) (lf 12684992677) (lf 12684992677)) (lf 1679555) (lf 8855504637150434525356)) (node (node (lf 100615582834835) (lf 3441023) (lf 100615582834835) (lf 100615582834835)) (lf 93091568025198314593337364) (lf 16174948557) (lf 2056403)) (node (node (lf 990895282853224588) (lf 11275583518) (lf 990895282853224588) (lf 990895282853224588)) (lf 139100906021021) (lf 12839492374438441861148) (lf 14093884494345342271550))) (node (node (node (lf 13221601413) (lf 3244331) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 12214689846) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 680003) (lf 107598678076773038304280644)) (node (node (lf 927837190414786694) (lf 3408225) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16040468655) (lf 16107044971) (lf 16040468655) (lf 16040468655)) (lf 5167947789) (lf 140203907735759)) (node (node (lf 7895918115861830975622) (lf 123154966773776) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 93696104730989123407855638) (lf 14698602707) (lf 17114800375)) (node (node (lf 18144022470673) (lf 12080021539) (lf 18144022470673) (lf 18144022470673)) (lf 35738356244511) (lf 14832738461) (lf 141304358904033))) (node (node (node (lf 13355835527) (lf 3473719) (lf 13355835527) (lf 13355835527)) (node (lf 97318121824421) (lf 138551351017536) (lf 97318121824421) (lf 97318121824421)) (lf 1630279) (lf 1108016365720846502)) (node (node (lf 1812111379) (lf 3178857) (lf 1812111379) (lf 1812111379)) (lf 106114751783081) (lf 7449747535) (lf 13577312605488510795824)) (node (node (lf 1269787) (lf 10201096216) (lf 1269787) (lf 1269787)) (lf 1405158271937314840) (lf 103367511432038389123694614) (lf 8523849851)) (node (node (lf 53330676293649) (lf 15435874339) (lf 53330676293649) (lf 53330676293649)) (lf 106115691405471) (lf 69825364418591) (lf 9482770504547611443392))) (node (node (node (lf 84122371432581) (lf 3211591) (lf 84122371432581) (lf 84122371432581)) (node (lf 1532079) (lf 16913031292) (lf 1532079) (lf 1532079)) (lf 14027382981) (lf 1941613)) (node (node (lf 17044108140563) (lf 3473779) (lf 17044108140563) (lf 17044108140563)) (lf 3959873587) (lf 62128917192783) (lf 958515)) (node (node (lf 51129237069845) (lf 98966515908636) (lf 51129237069845) (lf 51129237069845)) (lf 68723570860061) (lf 104576584825608357357961242) (lf 114852565098911132447113276)) (node (node (lf 123705863905425) (lf 1597608) (lf 123705863905425) (lf 123705863905425)) (lf 9371810785588751548590) (lf 122609976598687) (lf 3178761)))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 1597575) (lf 1597575)) (node (lf 10773348923200854310916) (lf 15772057652) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 106115557105825) (lf 141302345375905)) (node (node (lf 918828892453707908) (lf 3277145) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15906218125) (lf 126459138850916) (lf 15906218125) (lf 15906218125)) (lf 1794255) (lf 69826572574823)) (node (node (lf 118208171548823) (lf 83572547584016) (lf 118208171548823) (lf 118208171548823)) (lf 103915996995749) (lf 16175079633) (lf 1728691)) (node (node (lf 86441664369572614550765582) (lf 10603749406) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115557073053) (lf 139103322218715) (lf 9445881521099734106302))) (node (node (node (lf 1006706695) (lf 3522861) (lf 1006706695) (lf 1006706695)) (node (lf 10846928735012479320070) (lf 138550679928886) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1728707) (lf 129757741859012)) (node (node (lf 44533509398543) (lf 3539297) (lf 44533509398543) (lf 44533509398543)) (node (lf 12819226767) (lf 16912449643) (lf 12819226767) (lf 12819226767)) (lf 14832771277) (lf 140203773452463)) (node (node (lf 1253401) (lf 131951059927056) (lf 1253401) (lf 1253401)) (lf 105015642742935) (lf 14765670596) (lf 17114783975)) (node (node (lf 35736342749209) (lf 12885426211) (lf 35736342749209) (lf 35736342749209)) (lf 69823350956087) (lf 1826911) (lf 141304224751841))) (node (node (node (lf 7305658333200028598407) (lf 3277119) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96768366002340) (lf 15033172035) (lf 96768366002340) (lf 96768366002340)) (lf 12027664488512300269574) (lf 62129454243941)) (node (node (lf 14161207443) (lf 3244399) (lf 14161207443) (lf 14161207443)) (lf 106114751766697) (lf 7449731087) (lf 141303419347121)) (node (node (lf 10404369013426366930962) (lf 125354526933016) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4228341787) (lf 1108003719927611542) (lf 8523833403)) (node (node (lf 123705863954589) (lf 16107044899) (lf 123705863954589) (lf 123705863954589)) (lf 140200686117047) (lf 140202833862875) (lf 3195139))) (node (node (node (lf 10268778629) (lf 3195211) (lf 10268778629) (lf 10268778629)) (node (lf 1417261) (lf 125358687682646) (lf 1417261) (lf 1417261)) (lf 13960265924) (lf 68727060930637)) (node (node (lf 47830836387863) (lf 3187075) (lf 47830836387863) (lf 47830836387863)) (lf 12148170899) (lf 53331750395921) (lf 1007715)) (node (node (lf 51129237020685) (lf 13087506460) (lf 51129237020685) (lf 51129237020685)) (lf 35738221912093) (lf 14967070875) (lf 141304224522429)) (node (node (lf 8264866511433774596240) (lf 15436415078) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9371806279240076607646) (lf 9371954918371161194654) (lf 3457297)))) (node (node (node (node (lf 872488965) (lf 3178789) (lf 872488965) (lf 872488965)) (node (lf 99517145063557) (lf 139650057355316) (lf 99517145063557) (lf 99517145063557)) (lf 869299194305052832) (lf 9445746397716005126304)) (node (node (lf 43432789811215) (lf 3178845) (lf 43432789811215) (lf 43432789811215)) (node (lf 7449485359) (lf 138553766936676) (lf 7449485359) (lf 7449485359)) (lf 1053962173398220994) (lf 69826572574767)) (node (node (lf 100615985488019) (lf 10939924496) (lf 100615985488019) (lf 100615985488019)) (lf 103366241173668) (lf 8855446076609906966672) (lf 7852564533)) (node (node (lf 122606352326807) (lf 125354929586206) (lf 122606352326807) (lf 122606352326807)) (lf 139100905971885) (lf 139103053766813) (lf 9408965512754617893054))) (node (node (node (lf 4764917767) (lf 3391797) (lf 4764917767) (lf 4764917767)) (node (lf 127005338443943) (lf 117660629778496) (lf 127005338443943) (lf 127005338443943)) (lf 1679557) (lf 1892455)) (node (node (lf 6493974569610265067656) (lf 3457381) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1450033) (lf 16644964464) (lf 1450033) (lf 1450033)) (lf 15906480325) (lf 9372026984762366017710)) (node (node (lf 2214797333) (lf 85772107743256) (lf 2214797333) (lf 2214797333)) (lf 1107989974220161174) (lf 1802436) (lf 16577781943)) (node (node (lf 18143888220177) (lf 1335363) (lf 18143888220177) (lf 18143888220177)) (lf 69823216705591) (lf 69825498701911) (lf 141304224555201))) (node (node (node (lf 1188959098322862084) (lf 3408193) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 96768365985928) (lf 15436636262) (lf 96768365985928) (lf 96768365985928)) (lf 13893165191) (lf 893035)) (node (node (lf 29138736029715) (lf 3408241) (lf 29138736029715) (lf 29138736029715)) (lf 106114751733905) (lf 14027448463) (lf 1153054011731837104)) (node (node (lf 120407194837147) (lf 131951596797976) (lf 120407194837147) (lf 120407194837147)) (lf 12819325083) (lf 23086235734) (lf 17114816731)) (node (node (lf 123705863954577) (lf 16912449571) (lf 123705863954577) (lf 123705863954577)) (lf 105015911309471) (lf 123710025162911) (lf 3326211))) (node (node (node (lf 11342585993) (lf 3342667) (lf 11342585993) (lf 11342585993)) (node (lf 7315267629) (lf 131955757547606) (lf 7315267629) (lf 7315267629)) (lf 13960265864) (lf 139104396091621)) (node (node (lf 30238650327059) (lf 3416479) (lf 30238650327059) (lf 30238650327059)) (lf 1482805) (lf 12396716465226540220432) (lf 811059)) (node (node (lf 121506840682651) (lf 126454307012636) (lf 121506840682651) (lf 121506840682651)) (lf 68723570810925) (lf 68725987057755) (lf 1153060609606779068)) (node (node (lf 303139) (lf 2031784) (lf 303139) (lf 303139)) (lf 35738356228145) (lf 1843297) (lf 3408153))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3244315) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368227) (lf 12080144436) (lf 1368227) (lf 1368227)) (lf 11806208975238779568160) (lf 6510321697)) (node (node (lf 42333143965709) (lf 3359063) (lf 42333143965709) (lf 42333143965709)) (node (lf 12685025453) (lf 126458870415456) (lf 12685025453) (lf 12685025453)) (lf 745539) (lf 132507057627309)) (node (node (lf 47832446984199) (lf 3359103) (lf 47832446984199) (lf 47832446984199)) (lf 31339638464533) (lf 123709085573265) (lf 2023635)) (node (node (lf 990895282853224602) (lf 139648446742556) (lf 990895282853224602) (lf 990895282853224602)) (lf 139101174472891) (lf 68725718491165) (lf 14093884496544902529086))) (node (node (node (lf 11074084997) (lf 3309863) (lf 11074084997) (lf 11074084997)) (node (lf 125906229436549) (lf 123157516910646) (lf 125906229436549) (lf 125906229436549)) (lf 1597507) (lf 8634112179769926238370)) (node (node (lf 113810124972175) (lf 3211615) (lf 113810124972175) (lf 113810124972175)) (node (lf 7449468943) (lf 16644882534) (lf 7449468943) (lf 7449468943)) (lf 5436448781) (lf 140203907735783)) (node (node (lf 118209782210711) (lf 9664225296) (lf 118209782210711) (lf 118209782210711)) (lf 34638307581975) (lf 1761491) (lf 7986798679)) (node (node (lf 8191210140627843072142) (lf 139648580960286) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 9298010295745849426076) (lf 123709890863261) (lf 141304358969585))) (node (node (node (lf 13355786375) (lf 3359031) (lf 13355786375) (lf 13355786375)) (node (lf 127005875298439) (lf 15772155968) (lf 127005875298439) (lf 127005875298439)) (lf 15369543813) (lf 108203214755541699262988326)) (node (node (lf 7674638256168252833928) (lf 3457383) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62126769446929) (lf 139654889193596) (lf 62126769446929) (lf 62126769446929)) (lf 1695823) (lf 62129856946225)) (node (node (lf 10268885128) (lf 98966247473176) (lf 10268885128) (lf 10268885128)) (lf 31339772813337) (lf 6376054807) (lf 2040054)) (node (node (lf 53330676293661) (lf 15033720928) (lf 53330676293661) (lf 53330676293661)) (lf 96111964126363120197550110) (lf 69825364451415) (lf 9482770506747171700928))) (node (node (node (lf 92919001325703) (lf 3547567) (lf 92919001325703) (lf 92919001325703)) (node (lf 1532077) (lf 2031683) (lf 1532077) (lf 1532077)) (lf 118211393151111) (lf 1958123)) (node (node (lf 29139004465157) (lf 3359091) (lf 29139004465157) (lf 29139004465157)) (lf 3691421747) (lf 16040714383) (lf 974965)) (node (node (lf 981886983952621714) (lf 10469269532) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723839311931) (lf 6241869907) (lf 14020088513050675347516)) (node (node (lf 123705863938193) (lf 12215189558) (lf 123705863938193) (lf 123705863938193)) (lf 140200551833759) (lf 122610245099679) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 125356405981236) (lf 55528894341157) (lf 55528894341157)) (lf 106115691421857) (lf 141302345490641)) (node (node (lf 112710479126669) (lf 3178841) (lf 112710479126669) (lf 112710479126669)) (node (lf 11611185293) (lf 16644833376) (lf 11611185293) (lf 11611185293)) (lf 1794253) (lf 9298240007368015970476)) (node (node (lf 118207768879251) (lf 3473791) (lf 118207768879251) (lf 118207768879251)) (lf 93091568007182266614972436) (lf 14027432081) (lf 2056371)) (node (node (lf 1302559) (lf 98966650126366) (lf 1302559) (lf 1302559)) (lf 106115557138605) (lf 12839492372788972978204) (lf 115457101795695841518534718))) (node (node (node (lf 13221798021) (lf 3260715) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 15772074038) (lf 1368103) (lf 1368103)) (lf 811075) (lf 107598678076773038304280612)) (node (node (lf 927837191354310790) (lf 3473761) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12819226791) (lf 16108052592) (lf 12819226791) (lf 12819226791)) (lf 7315628109) (lf 140203907735727)) (node (node (lf 7896026205551489900690) (lf 125353990062096) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 93696104703966975552176150) (lf 14430134419) (lf 16712130791)) (node (node (lf 35736342749213) (lf 12080930868) (lf 35736342749213) (lf 35736342749213)) (lf 69823350956091) (lf 16980353181) (lf 141304358904001))) (node (node (node (lf 11208417415) (lf 3506487) (lf 11208417415) (lf 11208417415)) (node (lf 92919941079177) (lf 139650862661696) (lf 92919941079177) (lf 92919941079177)) (lf 56630687948871) (lf 1071983720075411622)) (node (node (lf 5570207763) (lf 3260777) (lf 5570207763) (lf 5570207763)) (lf 97318524493969) (lf 5436465167) (lf 13577312605488242360368)) (node (node (lf 17044376608787) (lf 13087473688) (lf 17044376608787) (lf 17044376608787)) (lf 4228358203) (lf 1108007568553951430) (lf 8389615707)) (node (node (lf 88521357631641) (lf 15436374118) (lf 88521357631641) (lf 88521357631641)) (lf 140200686117051) (lf 69825364353055) (lf 9482761497348356702400))) (node (node (node (lf 92918464454789) (lf 3227975) (lf 92918464454789) (lf 92918464454789)) (node (lf 1925295) (lf 17046683715) (lf 1925295) (lf 1925295)) (lf 13356277897) (lf 68727060930661)) (node (node (lf 30238247673875) (lf 3539315) (lf 30238247673875) (lf 30238247673875)) (lf 3691405331) (lf 53331750412305) (lf 1007735)) (node (node (lf 51131384569883) (lf 100066027552796) (lf 51131384569883) (lf 51131384569883)) (lf 35738221977645) (lf 14967087323) (lf 14020088509751603462204)) (node (node (lf 123708011454617) (lf 14362673238) (lf 123708011454617) (lf 123708011454617)) (lf 9371810785588751548574) (lf 140202699579551) (lf 3227913)))) (node (node (node (node (lf 1335443) (lf 3408159) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 131953475846196) (lf 99517413531813) (lf 99517413531813)) (lf 141300197728433) (lf 1153045214564942032)) (node (node (lf 1171471) (lf 3293529) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 15772450916) (lf 1433647) (lf 1433647)) (lf 1925327) (lf 62129856897103)) (node (node (lf 100615582834823) (lf 85771570872336) (lf 100615582834823) (lf 100615582834823)) (lf 103366241173668) (lf 15101206673) (lf 1126035161941164210)) (node (node (lf 88521357615255) (lf 13087522846) (lf 88521357615255) (lf 88521357615255)) (lf 139101174472877) (lf 123709890977949) (lf 9445881521099733975230))) (node (node (node (lf 4764803079) (lf 3178801) (lf 4764803079) (lf 4764803079)) (node (lf 10847144907794593103878) (lf 139650191573046) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1859779) (lf 129757741858980)) (node (node (lf 26939175837705) (lf 3375461) (lf 26939175837705) (lf 26939175837705)) (node (lf 16040583343) (lf 16913358972) (lf 16040583343) (lf 16040583343)) (lf 15906513101) (lf 131407143362735)) (node (node (lf 18143619768341) (lf 16644177936) (lf 18143619768341) (lf 18143619768341)) (lf 135802505322663) (lf 1802450) (lf 17114783959)) (node (node (lf 35736342749201) (lf 12886237248) (lf 35736342749201) (lf 35736342749201)) (lf 69823350956079) (lf 53332690034775) (lf 141304224751809))) (node (node (node (lf 1122313) (lf 3309887) (lf 1122313) (lf 1122313)) (node (lf 792726454291169416) (lf 15033983072) (lf 792726454291169416) (lf 792726454291169416)) (lf 12027736546106338197510) (lf 197919610052710)) (node (node (lf 12013756563) (lf 3285391) (lf 12013756563) (lf 12013756563)) (lf 97318390276241) (lf 14027448519) (lf 132507057660081)) (node (node (lf 10404369013426501148690) (lf 126454038577176) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12819341499) (lf 1108007568553853078) (lf 17114833147)) (node (node (lf 88521357598865) (lf 16107462768) (lf 88521357598865) (lf 88521357598865)) (lf 106115691307167) (lf 123710025195679) (lf 3227907))) (node (node (node (lf 11342520453) (lf 3244363) (lf 11342520453) (lf 11342520453)) (node (lf 3288703013) (lf 126458199326806) (lf 3288703013) (lf 3288703013)) (lf 114362498449544) (lf 68727060930605)) (node (node (lf 30238247673863) (lf 3219847) (lf 30238247673863) (lf 30238247673863)) (lf 12550856883) (lf 62127843418129) (lf 1007699)) (node (node (lf 85837127663781805736280084) (lf 117658213859356) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723839311917) (lf 14698569883) (lf 139104127525053)) (node (node (lf 8265006124671624773784) (lf 1376363) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1581121) (lf 9371954918371161129118) (lf 3178773)))) (node (node (node (node (lf 2483200005) (lf 3195173) (lf 2483200005) (lf 2483200005)) (node (lf 125906229469349) (lf 105565330604086) (lf 125906229469349) (lf 125906229469349)) (lf 1153027620231151792) (lf 1153045214564843680)) (node (node (lf 9961593105863934074886) (lf 3195229) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 4228243495) (lf 139653278580836) (lf 4228243495) (lf 4228243495)) (lf 1679437) (lf 69826438291535)) (node (node (lf 118208171532435) (lf 11275468816) (lf 118208171532435) (lf 118208171532435)) (lf 12617949348) (lf 1728595) (lf 2023543)) (node (node (lf 122606218043535) (lf 126454441230366) (lf 122606218043535) (lf 122606218043535)) (lf 139100905971869) (lf 15101305037) (lf 141304359002361))) (node (node (node (lf 4765048839) (lf 3424565) (lf 4765048839) (lf 4765048839)) (node (lf 100616656707719) (lf 123158187999296) (lf 100616656707719) (lf 100616656707719)) (lf 15369609413) (lf 57731273252903)) (node (node (lf 7674566190327676371080) (lf 3539301) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 35737416622097) (lf 138554572243056) (lf 35737416622097) (lf 35737416622097)) (lf 13758931085) (lf 8855513644349823500462)) (node (node (lf 84626873552489231146975240) (lf 86871619387416) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1107986125593821334) (lf 1761367) (lf 16577650871)) (node (node (lf 35736342732825) (lf 1597603) (lf 35736342732825) (lf 35736342732825)) (lf 34638307647519) (lf 53332690001951) (lf 141303956250849))) (node (node (node (lf 1188963496369373188) (lf 3440961) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 385069) (lf 876611) (lf 385069) (lf 385069)) (lf 15503909063) (lf 909419)) (node (node (lf 29139004465171) (lf 3441009) (lf 29139004465171) (lf 29139004465171)) (lf 132504104607913) (lf 14966972615) (lf 1085498367919390896)) (node (node (lf 120407060603027) (lf 16644243480) (lf 120407060603027) (lf 120407060603027)) (lf 9224227824150620029082) (lf 23086153752) (lf 17114816699)) (node (node (lf 123708011454623) (lf 16912769148) (lf 123708011454623) (lf 123708011454623)) (lf 140200551866551) (lf 140202833862863) (lf 3350935))) (node (node (node (lf 11342651529) (lf 3178833) (lf 11342651529) (lf 11342651529)) (node (lf 7315234853) (lf 16644751446) (lf 7315234853) (lf 7315234853)) (lf 13960249480) (lf 132507057823949)) (node (node (lf 47832446984211) (lf 3441021) (lf 47832446984211) (lf 47832446984211)) (lf 33538930286643) (lf 15101206735) (lf 679987)) (node (node (lf 121508719730843) (lf 15771861020) (lf 121508719730843) (lf 121508719730843)) (lf 68723570810909) (lf 68725718605853) (lf 1139548160517701820)) (node (node (lf 319523) (lf 16912810108) (lf 319523) (lf 319523)) (lf 35738222010417) (lf 6510338141) (lf 3424537))))) (node (node (node (node (node (lf 1106053) (lf 3277083) (lf 1106053) (lf 1106053)) (node (lf 1466531) (lf 13087703092) (lf 1466531) (lf 1466531)) (lf 11806208975238779502624) (lf 6510223393)) (node (node (lf 86321394720901) (lf 3424599) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879686285) (lf 15033262176) (lf 11879686285) (lf 11879686285)) (lf 12175328519692063703106) (lf 139104127590605)) (node (node (lf 84023517438318590189256710) (lf 3383707) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 93089501971846011145191444) (lf 132505178595473) (lf 2023603)) (node (node (lf 8117414157133615939724) (lf 10603487262) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103916399665309) (lf 12839492374438441861196) (lf 14093884496544902398014))) (node (node (node (lf 13221568645) (lf 3162411) (lf 13221568645) (lf 13221568645)) (node (lf 6641602578041397330052) (lf 125356540198966) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 565315) (lf 1876069)) (node (node (lf 113811198713999) (lf 3318163) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879702695) (lf 138553901154406) (lf 11879702695) (lf 11879702695)) (lf 6241755205) (lf 132507192058063)) (node (node (lf 118209782145159) (lf 13087408144) (lf 118209782145159) (lf 118209782145159)) (lf 93694038668630720082395158) (lf 1794259) (lf 7986798647)) (node (node (lf 1318945) (lf 1376291) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 139103322218653) (lf 141304358969569))) (node (node (node (lf 10134610055) (lf 3408183) (lf 10134610055) (lf 10134610055)) (node (lf 8486285992611741450374) (lf 131954281152576) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 15369609413) (lf 108203214782563297027211302)) (node (node (lf 1204243) (lf 3506535) (lf 1204243) (lf 1204243)) (lf 11215908654132681342992) (lf 5436465223) (lf 13577312605488510992464)) (node (node (lf 87971199107208) (lf 100065759117336) (lf 87971199107208) (lf 87971199107208)) (lf 35737953558553) (lf 5839052823) (lf 2097401)) (node (node (lf 35736342700049) (lf 15301640227) (lf 35736342700049) (lf 35736342700049)) (lf 96114251522628260181950494) (lf 69825364451359) (lf 9482770506747171569856))) (node (node (node (lf 10268778631) (lf 3178821) (lf 10268778631) (lf 10268778631)) (node (lf 1925293) (lf 2031811) (lf 1925293) (lf 1925293)) (lf 127008023044231) (lf 1925347)) (node (node (lf 10182728842672787832836) (lf 3391859) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 3959857203) (lf 8781650092566125265038) (lf 1007733)) (node (node (lf 1286173) (lf 10940022812) (lf 1286173) (lf 1286173)) (lf 33539064504349) (lf 6376087635) (lf 14020088513050675216444)) (node (node (lf 123708011454621) (lf 12886278208) (lf 123708011454621) (lf 123708011454621)) (lf 140200551768223) (lf 140202699612319) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3490077) (lf 1204359) (lf 1204359)) (node (lf 55528894275589) (lf 126455917625396) (lf 55528894275589) (lf 55528894275589)) (lf 141300197744817) (lf 141302345474257)) (node (node (lf 918828891648401540) (lf 3211609) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15906218149) (lf 138553498501216) (lf 15906218149) (lf 15906218149)) (lf 1925325) (lf 9298226494919463764140)) (node (node (lf 87421443301511) (lf 3506559) (lf 87421443301511) (lf 87421443301511)) (lf 93091568025196665124454420) (lf 132506252353741) (lf 1859795)) (node (node (lf 86441664369572614550798358) (lf 100066161770526) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557138589) (lf 12839492374438441746460) (lf 141304358985951))) (node (node (node (lf 882795696314450053) (lf 3309867) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 56628540203047) (lf 131953610063926) (lf 56628540203047) (lf 56628540203047)) (lf 1614019) (lf 107598678058756990325784612)) (node (node (lf 1187857) (lf 3490145) (lf 1187857) (lf 1187857)) (node (lf 11745419407) (lf 2031723) (lf 11745419407) (lf 11745419407)) (lf 7315496973) (lf 132507191861423)) (node (node (lf 7896026205551489900678) (lf 126453501706256) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 93696104730989123407757334) (lf 14698569875) (lf 16712130775)) (node (node (lf 53328528793629) (lf 12214255651) (lf 53328528793629) (lf 53328528793629)) (lf 35738356211759) (lf 139103053652125) (lf 141304358772929))) (node (node (node (lf 13355901063) (lf 3522871) (lf 13355901063) (lf 13355901063)) (node (lf 97318121808009) (lf 14362001475) (lf 97318121808009) (lf 97318121808009)) (lf 47834057990151) (lf 1108012517094375590)) (node (node (lf 10403111059) (lf 3162479) (lf 10403111059) (lf 10403111059)) (lf 132503030849705) (lf 5302181903) (lf 13577312604388730732592)) (node (node (lf 32437673631771) (lf 117657945423896) (lf 32437673631771) (lf 32437673631771)) (lf 4094124083) (lf 999917328870719638) (lf 8389615675)) (node (node (lf 88521357631633) (lf 1335403) (lf 88521357631633) (lf 88521357631633)) (lf 106115691372719) (lf 105784551419033653416149022) (lf 3162371))) (node (node (node (lf 9731907717) (lf 3293511) (lf 9731907717) (lf 9731907717)) (node (lf 1925307) (lf 17047249022) (lf 1925307) (lf 1925307)) (lf 14027382921) (lf 62129722662989)) (node (node (lf 17044108140551) (lf 3252619) (lf 17044108140551) (lf 17044108140551)) (lf 12282405043) (lf 62127843434513) (lf 974931)) (node (node (lf 51129505521685) (lf 105563585773596) (lf 51129505521685) (lf 51129505521685)) (lf 35738221977629) (lf 16846135515) (lf 141304224768189)) (node (node (lf 123708011454609) (lf 15033761888) (lf 123708011454609) (lf 123708011454609)) (lf 9371810785588751483038) (lf 140202699514015) (lf 3211535)))) (node (node (node (node (lf 1597587) (lf 3490079) (lf 1597587) (lf 1597587)) (node (lf 95119098552453) (lf 16644472884) (lf 95119098552453) (lf 95119098552453)) (lf 141300197728417) (lf 1013431976714698912)) (node (node (lf 17043571204103) (lf 3359067) (lf 17043571204103) (lf 17043571204103)) (node (lf 3288719399) (lf 131956697071716) (lf 3288719399) (lf 3288719399)) (lf 1794243) (lf 62129856897071)) (node (node (lf 118207768879239) (lf 86871082516496) (lf 118207768879239) (lf 118207768879239)) (lf 12617949362) (lf 16174948497) (lf 8389566565)) (node (node (lf 88521357582479) (lf 117658348077086) (lf 88521357582479) (lf 88521357582479)) (lf 139101174472861) (lf 16980353243) (lf 9445881521099197104318))) (node (node (node (lf 1543626759) (lf 3211569) (lf 1543626759) (lf 1543626759)) (node (lf 100617059377319) (lf 12885450816) (lf 100617059377319) (lf 100617059377319)) (lf 1613893) (lf 125909249589412)) (node (node (lf 82209907429036952849072140) (lf 3391845) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16040452239) (lf 17046683755) (lf 16040452239) (lf 16040452239)) (lf 14027432077) (lf 140203773255855)) (node (node (lf 1677910037) (lf 138548129792016) (lf 1677910037) (lf 1677910037)) (lf 855784546461073558) (lf 1720516) (lf 17114783927)) (node (node (lf 53328528793617) (lf 548899) (lf 53328528793617) (lf 53328528793617)) (lf 69823350956063) (lf 69825498701915) (lf 141304224686305))) (node (node (node (lf 13745036271623) (lf 3350935) (lf 13745036271623) (lf 13745036271623)) (node (lf 92919873962120) (lf 15301640259) (lf 92919873962120) (lf 92919873962120)) (lf 14430101703) (lf 197919610052708)) (node (node (lf 14161240211) (lf 3342703) (lf 14161240211) (lf 14161240211)) (lf 132503030833321) (lf 14966989007) (lf 141303419117745)) (node (node (lf 87421711769747) (lf 10201423896) (lf 87421711769747) (lf 87421711769747)) (lf 12685107355) (lf 9076798001593970114710) (lf 16980599003)) (node (node (lf 106113677910169) (lf 2031651) (lf 106113677910169) (lf 106113677910169)) (lf 140200686117039) (lf 123710025162959) (lf 3252619))) (node (node (node (lf 92919001391241) (lf 3260747) (lf 92919001391241) (lf 92919001391241)) (node (lf 4094042157) (lf 14362173526) (lf 4094042157) (lf 4094042157)) (lf 114362498449544) (lf 68726792429645)) (node (node (lf 47830433718279) (lf 3375485) (lf 47830433718279) (lf 47830433718279)) (lf 12282388627) (lf 62128917192721) (lf 1007667)) (node (node (lf 85837127663781805736280076) (lf 123155772080156) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68723839311901) (lf 9224371956933029675162) (lf 1153060609606910172)) (node (node (lf 8265006124671624773776) (lf 1925288) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738356260921) (lf 9371954918370892693662) (lf 3211543)))) (node (node (node (node (lf 4630814725) (lf 3227941) (lf 4630814725) (lf 4630814725)) (node (lf 125905424130181) (lf 12214362166) (lf 125905424130181) (lf 125905424130181)) (lf 1153027620231151776) (lf 1153045214430625952)) (node (node (lf 87420906365063) (lf 3277149) (lf 87420906365063) (lf 87420906365063)) (node (lf 3154436111) (lf 15435915366) (lf 3154436111) (lf 3154436111)) (lf 5436448837) (lf 69826438291503)) (node (node (lf 118209782145171) (lf 98965710602256) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 6107619411) (lf 8523800679)) (node (node (lf 8191075032088930599054) (lf 131951999451166) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 139100905906333) (lf 16980386013) (lf 141304359002353))) (node (node (node (lf 9597689991) (lf 3473717) (lf 9597689991) (lf 9597689991)) (node (lf 127005875314855) (lf 125357211287616) (lf 127005875314855) (lf 127005875314855)) (lf 13758931077) (lf 56631493189671)) (node (node (lf 7674638247921714299016) (lf 3359079) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 62126769446959) (lf 139654083887216) (lf 62126769446959) (lf 62126769446959)) (lf 15906611405) (lf 9372026984762365821102)) (node (node (lf 88520954929289) (lf 10200834072) (lf 88520954929289) (lf 88520954929289)) (lf 1107989974220062870) (lf 6376054867) (lf 17181909238)) (node (node (lf 53328528777241) (lf 14362001443) (lf 53328528777241) (lf 53328528777241)) (lf 69823216672815) (lf 69825498701903) (lf 141303956250817))) (node (node (node (lf 84122371432583) (lf 3473729) (lf 84122371432583) (lf 84122371432583)) (node (lf 10994736881380318609442) (lf 1925187) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 14430036103) (lf 876643)) (node (node (lf 15944596496389) (lf 3457393) (lf 15944596496389) (lf 15944596496389)) (lf 132503030800529) (lf 16040714439) (lf 9445818464107209818288)) (node (node (lf 102815008776339) (lf 138548666662936) (lf 102815008776339) (lf 102815008776339)) (lf 1548349) (lf 23086235672) (lf 9372081034554964132026)) (node (node (lf 88521223381137) (lf 17046683683) (lf 88521223381137) (lf 88521223381137)) (lf 140200551866527) (lf 123710025097375) (lf 3391749))) (node (node (node (lf 1155085) (lf 3211601) (lf 1155085) (lf 1155085)) (node (lf 7315365933) (lf 138552827412566) (lf 7315365933) (lf 7315365933)) (lf 647245) (lf 132507057823917)) (node (node (lf 30238650327047) (lf 3473789) (lf 30238650327047) (lf 30238650327047)) (lf 33538661834789) (lf 16174948559) (lf 111830139851395718072385586)) (node (node (lf 121508719763613) (lf 131951865233436) (lf 121508719763613) (lf 121508719763613)) (lf 68723570745373) (lf 68725987057741) (lf 1153060608667254972)) (node (node (lf 417827) (lf 17047027838) (lf 417827) (lf 417827)) (lf 35738221944865) (lf 53332690051153) (lf 3490073))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x6b4563c3b10809 0x1df42d689809593 0xcfa565c35f06de 0xc7219bc3370e0e) (w 0xcea110c2210732 0x86c18e433f85de 0x2b3e3a58786959b 0x602568c7230782)) (q (w 0x9c2569c28b051a 0x1e1a56ac3cd07ae 0x22da56bc6ef0dea 0x2b6646d88b791f6) (w 0xc5a25ec4bd011d 0x17a42a64adb871e 0x241c4424add8e6a 0x2b86483884495bf))) (q (q (w 0x23e2571c5c315a1 0x2b9e4558ae591f6 0x1f3c3e8881b0425 0xadc0554ae9800a) (w 0x1c1c388864a8157 0x2bb6349878495d7 0x126c04980a1017d 0x1c14385879095df)) (q (w 0x2bce37b832a95e3 0x242c4268af58f0e 0x221c44487e30fca 0x177c2ea849a8fc7) (w 0x2be6385853495ef 0xb941954afb8eee 0x1d543bb4afd8206 0x2c06483890495ff)))) (q (q (q (w 0x1d9c3c38b0391ee 0x2c163a587210b96 0x2c1e084810f0031 0x153e2a787050aa9) (w 0x14da584c5d708ae 0x2b9446d4b0b8886 0x2c3e3638763161b 0xdbc588c0e10615)) (q (w 0x1ba637e86e90692 0x2c4e3da87b31479 0x2c4c54787c11495 0x2c5e0ec8146962b) (w 0xf2e1e583d504e1 0x190258cc1d7028d 0x23ec4064b1b8c42 0x1d543d1877a901b))) (q (q (w 0x2c7e3d98746963b 0x2a344d081dd1491 0x2c8e47d885a9643 0x2c963d4879d1495) (w 0x2c9456287b51499 0x2c9e47a8872964b 0x26623f7c4870fde 0x1852594c1ed03ae)) (q (w 0x1d543bd4b2b8a26 0x241448388a8965b 0x1fa447286fe965f 0x23963ce87468fd3) (w 0x20f2598c3e704e1 0x1e8c524483d91e2 0x2c965928ac11586 0xcda599cae11071))))) (q (q (q (q (w 0x1d1c5184b3587ca 0x1cdc1f2833a966f 0x22be45888ae9673 0xcea59dcb231075) (w 0x11742a94b3d8e7a 0x2d063a58782967f 0x1e125a1c43b0a65 0x1d543bc4b458e96)) (q (w 0x17b422f8554968f 0x2a5413845558e6a 0x2d261018215043a 0x1e1a5a5c45f0a9d) (w 0x167c30a4b4d8766 0x2d464838858969f 0x23da5a9c7a11659 0x2b8442c4b55920e))) (q (q (w 0x2d66383831696af 0x9c2083c7f7020d 0x10ec29d47f785a6 0x2d7616e842296b7) (w 0xc1a5afc5130c3d 0x2a02183c3110dd6 0x2362188c72b0e5e 0x2d8e45f8b61920e)) (q (w 0x10225b2c7310e89 0x1f944074b6796ae 0x203e47d88da8fcb 0x21e25b4cad90d9d) (w 0x97c243882f114e 0x2db6397874296d7 0xc5a5b7c7310e85 0x117c00c4b7185e6)))) (q (q (q (w 0x2dd610a831c96e7 0x10825bbc3910ef5 0x20c25bcc1d707b2 0x14d2418c25f0fba) (w 0x1cdc19d4b7b8a4a 0x2dfe17b833a96fb 0x9c25c0c7211585 0x2cbc5684b838eb2)) (q (w 0x16b429a4b2f8c12 0x2e1e0e6898a970b 0x2e2623c84b108f5 0x20ea5c5c28304e1) (w 0x299c00c4b8d91f6 0x16ac29d4a6793b2 0xe7418b4b8f8876 0x2e4e11b83369723))) (q (q (w 0x24125cac3dd04e1 0x2e662048b9796a2 0x2c3a5cdcb3b0815 0x1d2c33686930ca6) (w 0x282c0f68a02973b 0x2dce2188b72973f 0x2e860f181cd1331 0x2e8e101820504ad)) (q (w 0x22fa5d2c1e30281 0x1d443c34ba7920e 0x2eae3ab85769753 0x97a5d6c7370679) (w 0x1cac3a1482f905e 0x2ec62cf8b52975f 0x2ece0ec85e10c39 0x1862482cb611209)))))) (q (q (q (q (q (w 0x24143c24b618ae2 0x2ede1208258976b 0x15da5dcc4bb0db1 0x96a0aec52f02ba) (w 0x9625ddc2d3042a 0x4c4138804d0596 0x2eec5d180d105e2 0x26244ca80189777)) (q (w 0x44c08b810d132b 0x29445838996977b 0x5e2583cbbd1382 0x1cf419e4bbd8b06) (w 0x81410389b1177f 0x2e461778b909783 0x10125e1c2dd04b1 0x20f447e4bc596ae))) (q (q (w 0xdf43b3830b178f 0x2f2638c80e10b06 0x1d9a5e5c8f111f9 0x160c3b34bcd978e) (w 0x15be2b78714979f 0xc2a5e8c72d0e89 0x1e40a04bd39676 0x2f5e0e1860897ab)) (q (w 0x1d925ecc5790ecd 0x2d5c1934bdb9606 0x23da5eec3b11592 0x18143b34bdf95c2) (w 0x241c42c88f7080a 0xecc3918329108a 0xecc19448458e96 0xecc5e2832897c3)))) (q (q (q (w 0x2c8c47c4be38e46 0x1a325f2c4051647 0x1c644224be78976 0x110431b484586e2) (w 0x160c5e6830897d3 0x24f25f5c71906fa 0xddc2054bed8372 0x221e478888697df)) (q (w 0x21225f8c7550f21 0xca4424c90b11e2 0x23bc3ea4bf38f0e 0x1a325fac0051056) (w 0x2fde3198637051e 0xe261c4839b04e1 0x2fe63f088f90ecd 0x1d925fdc2e50611))) (q (q (w 0x1bcc3164bfd91f2 0x3006177831897ff 0x166e0ad859b0aed 0xca2601c6870c65) (w 0x301e1a18c0585ca 0xe7c1384c098e46 0xd6c1f5438b8716 0x1f6a1adc1a5033e)) (q (w 0xbcc06c439f8fba 0xa243698be687d7 0x87431a825b0c6e 0xf6c14582708fb7) (w 0xbbc19f8319062e 0x222645888888fbb 0x2fca5f3c3b31811 0x1d2c3b34c098766))))) (q (q (q (q (w 0x170c1e08bf29817 0x28ba606c74b0e46 0x1d9a607ca270cda 0x2cec2024c1197ca) (w 0x126a60ac30b1827 0x1b8436d84d50d0a 0xa2436c4c178862 0x1ca457e4c198dc2)) (q (w 0x1b6460c868e95fb 0x30763ae82709837 0x102c60fcb230ec9 0x1d92610c3710e32) (w 0x1f845fe4c238cea 0x3096362876497fb 0xf2a400c7e71001 0x74421184210726))) (q (q (w 0x1f5c3ea8004984f 0x1b8425a868e8fab 0x5640d047d78db6 0x30ae33586dc9853) (w 0xc52616c4a90ec5 0x1f9c4274c2f85de 0x30c611d8270909f 0x210a619c34717c1)) (q (w 0x2fd412f48438fce 0x20ae415825e97eb 0x18aa61ac6fb0651 0x21d42434c378de6) (w 0x30e61c0827090eb 0xe1e1cc838704e1 0x237a591cb230ed9 0x22b645688df91c2)))) (q (q (q (w 0x30ee3ce87a51579 0x30ec56287b1157d 0x30f60ad85769877 0x238a61fc75b0bce) (w 0x1f9e43186cf0fce 0x2802620c28b062d 0x280a621c349068e 0x31166218a1d068a)) (q (w 0x1c8c1d98b671865 0x311e1af8be29867 0x18d2624c0870315 0x3c41974c4b8d12) (w 0x1bdc3c34c4d8e46 0x1f443e78004989f 0x1f461e08c4c8f9f 0x101260ec6691839))) (q (q (w 0xd1c4f34c4d86ee 0x56c24d4c5193ca 0x1ff647887fc98a7 0x315639483b1065d) (w 0xc9a62bc7550f25 0x263a193c32f0de2 0x2d44442432f81e6 0x2d462bc8534910b)) (q (w 0x18da62cc7b513cd 0x1bac6084c5b8892 0x31763a58be30766 0x301a62fc3e50f35) (w 0x55c0c24c07978a 0xc2c37b876698c3 0x1f8441d88f918c7 0x200e47988028fc3))))))) (q (q (q (q (q (q (w 0x27fa41dc4490a75 0x1c52632c9ed0b76 0x362633c52905ee 0x31ae17b8c6982ae) (w 0x318a636c3df0f35 0x318e38c89011082 0x3022637c06b0179 0x56c0c24c098e46)) (q (w 0x304e609830898e3 0x1542639c66d0ec5 0xdec3b24c758a4a 0x2c9c4524c778cea) (w 0xabc05d48a5890e 0x31be0438c6e964f 0x522636c75d18d9 0xb142034c7980fa))) (q (q (w 0x30e61c68c3898f7 0xc2a63ec28b0745 0x13846294c7f9666 0x10c457b81a50342) (w 0x18dc25d863498a7 0x320e21b853a9903 0x102a642c5250a6d 0x31e2643c377037a)) (q (w 0xedc3c34c89839a 0x44419d4c8b8b96 0x1b8425a86da991b 0x324615780ac991f) (w 0xc525dacbb50d91 0xa243bc870d0506 0x325634987829927 0x325e0a7815116d5)))) (q (q (q (w 0x1e0c64cc9050d99 0x3276478890a9937 0x1d0264fc7c10e85 0x188c3274ca18f7a) (w 0x1c0954ca38e5a 0x2f2c45c4ca58012 0x329e2eb854c9797 0x154a654c2ef062d)) (q (w 0x32ae39e811f0a5a 0x9c2656c11f14cd 0x1e521c1c3830726 0x2d5445f4caf8bc2) (w 0x188433686430eca 0x14419e48bf8e2e 0x137c35f4b55809e 0x1a7434f8b6a9963))) (q (q (w 0x32d6311864a9967 0x230c36488f111b9 0x32de116864291bb 0x51a46ec8dd0c85) (w 0x1a4c45f4cb98086 0x19b446e48bf8e96 0xc6265dc6210d26 0x2b4265ec149004a)) (q (w 0x2b643644cbf8b96 0x330e16884209983 0x108421183cf0705 0x331e3798640998b) (w 0x168c664c5090c3d 0x22e647888b89997 0x326a64ecc9d1185 0x2bdc4c64c9b8e96))))) (q (q (q (q (w 0xf2a57bca071426 0x333620f842305b2 0x91a462c8e11189 0xcec10282a7022a) (w 0x1cc0a44ccf8672 0x334e04c8c9699a3 0x53404b809917e9 0x6ac0c78193029e)) (q (w 0x2663368764812f 0x31f245dc8e11175 0x31f618c831706aa 0x9c266ac2a70841) (w 0x108c1e483cf05b2 0x90c19c4cd7883e 0x336e0ac835c99b3 0x337639b83d30671))) (q (q (w 0x193a5c5c2a91715 0x9c31b4cdf808a 0x338e388831899c3 0x12672c5130dc1) (w 0x20c64b439f873e 0x339e0d5817502f2 0x107a674c7330c95 0xcf2675c35f074e)) (q (w 0x2c144d04ced848a 0x28bc081899e99df 0x33ce04f80c299e3 0xfba67ac7211915) (w 0xedc58243ef86aa 0x2e561f18b9499ef 0xc6267cc26b0745 0xac419c4cfb844a)))) (q (q (q (w 0xcfc156833c99fb 0x2e5c3c54cff85de 0x190a680c693080e 0x1cec66c4d038c42) (w 0x341639d833e99b3 0xfbe19f8cff07dd 0xc62683c46108f5 0x1c0984c419882)) (q (w 0x22242a54d098012 0xedc6804d0b921e 0xe9c19b4d0d8b96 0x203c3644d0f845a) (w 0x18440a4480f91f2 0x218e432886291f3 0x101a688c911080e 0x2e5419f4d13876e))) (q (q (w 0x33fc3ee83ee9a2b 0x34521f7c2ef062e 0x1cdc19f47dd8e6e 0x2942734d1587a6) (w 0x346660e87929a2f 0xc6429b84410451 0x3476289847a9a37 0x3e097800f0259)) (q (w 0x4b60ee83cb0841 0x14d2097c8f11185 0x16cc30c48c38b3e 0xe541c282709a3f) (w 0x98413583a49a43 0x348e3868792874b 0x524692c0270a6d 0x2c8c2034d278e0a)))))) (q (q (q (q (q (w 0x34446454b238cda 0x344639083b70e96 0x2b3a40cc8651031 0x4440a14bdb97b6) (w 0x34ae2308d1c9a53 0x25b2645c74b1915 0x3072696ca3306ee 0x34be3cc87950d5a)) (q (w 0x34c6553837712f5 0x2e62699c3a70f29 0x2ce25cccc8b076e 0x34ba69ac2ef0222) (w 0x1ccc3528c6d1662 0x268c0818a329663 0xe3416c84229a6f 0x9c41ef87949a73))) (q (q (w 0x1c043cc4d3b983a 0xbcc09847978f2e 0x172c567479985de 0xa414682289a7b) (w 0x2ae27280aa9a7f 0x324225ec02b0979 0x80c69f4c918092 0xbe610382f89a7f)) (q (w 0x1b023afc6690ebd 0x199435c46c18cca 0x11a621884688d73 0x1aea35ec6650d79) (w 0x10d431246bb8cca 0x92610282488c4b 0x1afa123c205048d 0x198c34546bf8cca)))) (q (q (q (w 0x1a36331868c8d17 0x8a2347c6630d1d 0x80c11342298406 0x8ae101822a844f) (w 0x1d126a0c731067d 0x80c5c54d438e5e 0x32c63328cb09717 0x8ca6a2c7bd0e8d)) (q (w 0x7f411a423383fa 0x148e2158522846b 0x1152229c42908a5 0x7ec10844558852) (w 0x10e621384388423 0x1a82351c65d0d45 0x7ec10946a18cba 0x155609185548427))) (q (q (w 0x32325dbc069176d 0x77c6374c8d8e62 0x351e38f8aec98df 0x2f825a6c7231699) (w 0x40c62a4be18e46 0x322e3908c8a98ab 0x34f2649c39b1925 0x1c8c3f14d3d8e42)) (q (w 0x305e1338c168fc7 0x32ea629c1d318a5 0x194c45f4cbb8ca6 0x30ce1a38c32917f) (w 0x2c8a5f9c72317e5 0x1c946864b238e2e 0x340638f8d009a1b 0x32ca5ccc7211731))))) (q (q (q (q (w 0x4c5774cb38cba 0x2ba60fd8ae895df 0x123ecc7d90009 0x1f7c01040058fa6) (w 0x1f4e413825e8043 0x97a3efc82904bd 0x20cc140425f905a 0x209e43884868503)) (q (w 0x121a414c873090d 0x21e4243482d90ee 0x121e43d84869067 0x148a438c8810a45) (w 0x225c2b545239106 0x15ae44c856a90e7 0x1bfa43bc8e70dfd 0x23b437f487991d2))) (q (q (w 0x1bfe47586fe90f7 0x21ca409c9071025 0x23ec0104873920e 0x15ae47d856a8043) (w 0x1fca43bc8fb10ed 0x23c443c47f391c2 0x1ffe45887fe90f3 0x204240bc8b1102d)) (q (w 0x2194140481190ca 0x219647988ce8503 0x209a3e9c8f30fa5 0x23d440e482791e6) (w 0x220647a889c903b 0x1f7a002c8f50009 0x23d441447df91ea 0x1fb647787ec9053)))) (q (q (q (w 0x208a40fc8ef103d 0x23bc428482391de 0x21b6477886c90a3 0x2332441c8ef1121) (w 0x235412f489191aa 0x20b646a882c84bf 0x20223f8c8a70fe1 0x229c4344809914e)) (q (w 0x21be453886e90d3 0x228244ac8a71129 0x229c3ec4897914e 0x20ce45388328fb3) (w 0x62405c8571015 0x10cc00c44918922 0x10be21780188867 0x6242bc9b90031))) (q (q (w 0x10c400c4425884a 0x10d621a80188863 0x62245c48b0031 0x27ac00c4497892e) (w 0x227651c80189133 0x62450ca6b0031 0x298c00c48a794de 0x233652880189163)) (q (w 0x62467ca210031 0x253400c48d594b6 0x239e52a801891c3 0x62474ca070031) (w 0x25cc00c48eb924e 0x5e00b849a8033 0x126a476c9bd0935 0x4c24d400d801a)))))))) (q (q (q (q (q (q (q (w 0x126e4e888ec8027 0x215a312c2090c49 0x26ec21241f983f2 0x10d61048434884b) (w 0x227242bc9a91131 0x27744504899936a 0x22864f088a6913b 0x2332453c9d51161)) (q (w 0x26c446748b19382 0x233e4e688d4919b 0x239a46ac94111c1 0x26b447448e1938a) (w 0x23a648d88ea91cf 0x32ea00cc9670031 0x1c7c45f48eb8e3e 0x23b60038aee917f))) (q (q (w 0x10ca477c2ef1775 0x14d429d85290886 0xb9c5fa48f18b3e 0x110423e48f385d2) (w 0x8a247dc51311eb 0x241e18c8c41004a 0x34009801714cd 0x42c217491b9562)) (q (w 0x42c5334927822a 0x40c195494d822a 0x1c5c04c49678762 0x8fc39d864e8133) (w 0x26e6427832a92e7 0x18d4178867f0745 0x874671831d0632 0x174c2ee8012937b)))) (q (q (q (w 0x2746148877a939b 0x12ec38589eb8d16 0x167c57d85350a76 0x2640b68762940f) (w 0x242440c8ae5031e 0x172c1e08cbf1222 0x8aa0b6c66d0e96 0x9045db82570506)) (q (w 0x31041d183169443 0xc6251cc70d0eba 0x2e545be4a5185e6 0x1e5415a83e894ab) (w 0x283a1f4c75517e2 0x28d252dca150d26 0x11e2531c3b70762 0x42c08a89270862))) (q (q (w 0x29be10d831894d7 0xddc4b54aef85de 0x27ac3bb4afb86e2 0x2df6294842e93d7) (w 0x27aa5ddc53b0a6a 0x2bfc3aa85330976 0x1c5c0b64cbb8b3e 0x63c669819282db)) (q (w 0x2bf204dc1930136 0x215a669c2e518fe 0x239a6a4c1150216 0x192a6a5c1150216) (w 0x353e3528d4d847e 0xc226a8c3d70841 0xf3c2104b9b9736 0x355643384389aa7))))) (q (q (q (q (w 0x2b9431686f30ec5 0x1a2a6abc717116e 0xa245c14d59851e 0x1e525c1c77f0ef6) (w 0x3b43ea4d5b8eaa 0x357e1d3841a9abb 0x121a5d4c5b71751 0x1b1a6b0c4eb09e2)) (q (w 0xbc466d4d638cde 0x359e3a4877a9acb 0x1d5c2f2852b0b35 0x14b408e80d88b37) (w 0xcaa6b4c15705e6 0x35ae07682ed85da 0x1a2a6b6c7351ab5 0x178c48d4d6f897e))) (q (q (w 0x35ce3ac877a9ae3 0x35d61e085c30f15 0x1dea6bbc45b08e9 0x115c56e4d79897e) (w 0x35f62d48b429af7 0x246c6bfc5970a69 0x36062928d7b1afa 0x360e2f585e51235)) (q (w 0x35f439e81250aa2 0x4c4504d858a4a 0x3126c3cab9001a 0x356a6c4c08700de) (w 0x18c6794d8b8f46 0x1884349864099e7 0x27c04580ba9b1b 0x3d607a8d5c9b1f)))) (q (q (q (w 0x63a5a5c1231695 0x36464888d5d9032 0x22a44278b0115e9 0x19b43154af59166) (w 0x36563a580989b27 0x1d9a6cbc5eb0a9d 0x366e1b58d998e9e 0x367608e812314cd)) (q (w 0x1e12656c1271959 0x1e2a6cfc2990536 0x2d1a6d0c2990536 0x4942a94da38f46) (w 0x13ec413887c9b4b 0x1ce422e854c89f7 0x369e3cf8bf090fb 0xc9a32fc65f0c59))) (q (q (w 0x36626d4c299052e 0xec3224d9986ca 0xa6c14b8d028077 0xee01c803a8537) (w 0x1b826d5c49f0871 0x18843154dad8d4a 0x36c604e81929b5f 0x1986330865d0f05)) (q (w 0x19226d9c153031d 0x36de3528db588ba 0x10126dcc5250a71 0x196c32f4dbb86be) (w 0x36f661b87648cbf 0x10126dfc02d085d 0x1f321d5c3650756 0x37063ca879b0d4a)))))) (q (q (q (q (q (w 0x36fa6e1c525167d 0x4941a04dbf8406 0x371e3a987849b8b 0x16c26e4c0f10659) (w 0x2fc26e5c5370972 0x1a0c5a34dcd8d56 0x1e7c5964dcf8736 0x374600b8430965b)) (q (w 0x374e35482430c95 0x5c00680131161 0x214c1e34dd594f2 0x1cf46568550878f) (w 0x346e6208d1a90a7 0x154a6ebcb0b05e6 0x376639e845f024e 0x246c285843b08e9))) (q (q (w 0x15342a985e30082 0x117c29287351af6 0x1e2c37687889bb7 0x10243c5cb970f13) (w 0x377e3ac877c9bbb 0x1e226f0c1251341 0x205c0c94de3993a 0x36746c1854e9bcb)) (q (w 0xcac37b8b4c9bcf 0x34ba6f4cae11602 0x34626f5c7ad15aa 0x1eb416c82d115aa) (w 0x37b658087869a33 0x1d8c6f7cbcb0c55 0x37c638b8677093e 0x2fa43ec52510f9)))) (q (q (q (w 0x246a0cbc0c5032e 0x2b8a6f9c4ff0a16 0x2f946054df59092 0x4a26fbc3b317cb) (w 0x37e62a8854d009e 0x19226fdc7a50e85 0x23226fec7910e12 0x38061948dff909e)) (q (w 0x3042697c3e71a5d 0x1012608c58306ee 0x16dc4194c1f983e 0x16dc43a4e038b7e) (w 0x5c6c34e058b7e 0x1c8c3c24d879572 0x38265808ace9c0f 0x2d1a705c7ff0279))) (q (q (w 0xb441384e0d8f3a 0x80c18a42d985b2 0x373c56a4e0f840e 0x38461c7831c9b9f) (w 0x374622b845f1ba1 0x2ab400b8013114d 0x3856570832a9c27 0x1c8c6f44e1790b2)) (q (w 0x1b3c45686089bd3 0xec42e18de8915b 0x2bd63918af49c33 0x2c2a70dc2610d15) (w 0x10fc23e4e1d8a4a 0x1d343b1443f8a1a 0x115c2f5854c9c3f 0x37a61d98de89c43))))) (q (q (q (q (w 0x11ea21fc06f087d 0x146a711c0630a2e 0x11ea712c47b1712 0x199c3124e2789ae) (w 0x11ec01384728c4b 0x37a442c84089c53 0xad435e4e2b8766 0x35b66b68bf11c5b)) (q (w 0x1822717c52d0865 0x11d42bc8e3189d2 0x38d63558c1a9c67 0x38de34085a915fd) (w 0x37ea71cc387062d 0x3c44cb4dfb8e56 0x1d1438285349c77 0x38fe26c86be9c7b))) (q (q (w 0x8d214dc29b0811 0xcaa720c82b1046 0x114a721c0f10762 0x1bdc70a4e45807a) (w 0xec45648c1110b2 0xec40c94e1581e2 0x8bc1944e4781e2 0xcb2194c727075e)) (q (w 0x1f6407a8e498462 0x1902725c82f1056 0x302726c4cb098e 0x102a011c0c30046) (w 0x8dc19c4e4f8582 0x394e2f1854c9ca3 0xc9a6dbc7351b6d 0x392a72ac0f10762)))) (q (q (q (w 0xdc43b24e4b8e4e 0x27b439a89fe9caf 0x152a72cc5bd0b86 0x2dac28f88770c7e) (w 0x9fc1a884a3045e 0xb9458287630662 0x40c1e0874b0e32 0x2c2c68d435195ca)) (q (w 0x13341a889e31a37 0x22bc0c781930c12 0x243c4278819110e 0x2b8c48889091216) (w 0x27cc4f283c10206 0x1cb439889ff13da 0x269c4fd872b0e5e 0x1c144d489f513d2))) (q (q (w 0xd4672c871d0e0e 0x1d1a72cc4410451 0xc5c4f14e5b8f7e 0x3976383835f06e2) (w 0x4240878cd110ad 0x13f430e4e5f8286 0x398e43b89089cc3 0x1d0a732c7c10e8d)) (q (w 0x2b9404c4e678f66 0x2d944f24e699212 0x1e404a80c29cd7 0x100448e81930a2a) (w 0x244440c82bb058a 0x172c39889e50206 0x351c3a2872f13da 0x1d2c5e889f3076e))))))) (q (q (q (q (q (q (w 0x1ecc4fe87c113ce 0x1e9c4ff8d4513f2 0x100672f898b0e8e 0x2474736c0790291) (w 0x172c2008d01036a 0x1d143978e5d13da 0x27f44ff89e7076e 0x1d1c3d987a70f82)) (q (w 0x35144fc8bd113e6 0xfc2200ce5f1316 0x2eba1f6c3ed04d6 0x40c0b643f18f4e) (w 0x19b43a58bb482db 0x100620089fa976b 0x215a72ec73718ad 0x27f272fc109021e))) (q (q (w 0x2db46a387b30e96 0x343442c89ed1602 0x2c7c4fe4e6f880e 0xfc44ff8e6f06ee) (w 0x27e45e882c513e6 0x27941d889fb1a8a 0x27fc1db8e6e9ce3 0x27e45e883f113e6)) (q (w 0xb144fe83771a8a 0x351439889f91cce 0x39ce3db87769cdf 0x279c7388e6f13f5) (w 0x7b44c58969123a 0x69c0ec81e303d6 0x10c42b44018802 0x39c63988e669cdf)))) (q (q (q (w 0x1dda73ac59f0a75 0xb646a94e778cf6 0x335e66b83851a42 0x14da676c73b19d9) (w 0x32f40138e798e26 0x1ccc3528d189cf7 0x39f633b876a9a33 0x39ba73fc35f17b1)) (q (w 0x10c66f4e6f85ee 0x3a0633e86e299bf 0x51a741c02518b5 0x3a1e0878e8580ce) (w 0x2fd2744c7a9175d 0x1fc11782310042 0x25a442781810662 0xc0418189111212))) (q (q (w 0xd7c1b4837b06fa 0x27f438c8b05159e 0x279c4c587b50782 0xb940638109019e) (w 0x215c21b85790686 0x27b429a89e513e6 0x349c29b89ff18ca 0x1c1438e87310e5a)) (q (w 0x1d1c3a2872b1a86 0x27bc4fa89e9134e 0x10407480550802 0x864fd81490286) (w 0x15c41a18c590b61 0x1cc406c89e502f6 0x215c3a387450e0e 0x84200813f00ce))))) (q (q (q (q (w 0xc0629b85350972 0x1d143da835113f9 0x279c0eb898b0e8e 0x5146a489e50686) (w 0x27bc29a85790602 0xc0601081a70802 0x1d9c181cae70c11 0x1c643a5837d09ee)) (q (w 0x25a448e89fd13f2 0x7a43da87bf13fe 0xd460d38e8903c2 0x2b9e19e80430289) (w 0x160c4fe4bf59a92 0x7843da835112d2 0x2fd44f2834313ce 0x1c4c294874310ae))) (q (q (w 0x10044f783010e0a 0x39bc59a40218042 0x27946a48b39028a 0x262c74489e70686) (w 0x10044f785bd18ca 0x43442b43018a7a 0x14943978551022e 0x842d9830113da)) (q (w 0x37bc3b640219616 0xc0638d83710cda 0x841a8c7050e89 0x10062928dd88043) (w 0x24225fac7b50e8d 0x2b3c5fcc74b17f2 0x27ea62cc58306fa 0x1e8c62b40218042)))) (q (q (q (w 0x335e3dc8cd69a4f 0x1d0a6a4c06b0291 0x1ec43a14def8f6a 0x3a2e02288569cdf) (w 0x10ca367c4f70d9d 0x43c0a34e8d80ce 0x1e2202fc05f03aa 0xedc2e18e8f8d26)) (q (w 0x34e456a841e9d23 0x1c143838d1a9d27 0x8601089e31352 0x27ea68dc501017d) (w 0x860108e958e8a 0x52274bcbcb0ed9 0x396274cc1430082 0x31041144e598886))) (q (q (w 0x3a6e37387868453 0x2ea74ec72d0e81 0x2b3a74fc0a3054e 0x2d946284ea18e42) (w 0x33f615a8cfc98a3 0x3a8e08d812110ad 0x250a752c55913d9 0x14942a94ea78ab2)) (q (w 0x3aae02682469d53 0x1d0e39a87a90e85 0x3ab61cb85ad1639 0x3abe3498bd113e5) (w 0x364a64ac71f1929 0x27b26c9c6210e2e 0x844a185591a86 0x24143634eb193f6)))))) (q (q (q (q (q (w 0x3ace3498c95120b 0x27ea75ac72b1ab5 0x11042994c5198a2 0x27bc73289fa9d6f) (w 0xa9c1234eb19d62 0x3aee3a389fa9d73 0x1e1275ec5130dc5 0x3ac46284ebf993a)) (q (w 0x18b2010c0211286 0x54a628c6210ca6 0x14ca758c82f1012 0xecc5364ec18886) (w 0x3b163e086189d87 0xf040c74ec783da 0x2b8c2e189111032 0xc5c1798dbe9d93))) (q (q (w 0x3b0c51b4ecb863a 0x3b0e30c8ec50f4e 0x152a762c3470811 0x14d2766c5cb0fc6) (w 0x1e122bac5710aea 0x242447b8403184a 0xdc443b87e910b6 0x10b421582e50686)) (q (w 0x342a612c3b30e96 0x10a40818c8b0b96 0x1e5a685c7290856 0x110c29d4ecf8d5a) (w 0x3b4e3db8b2a9da3 0x79476ac5150c2d 0x3b6622c86489daf 0x1e4276dc7330d62)))) (q (q (q (w 0x222a76ec7330d4a 0x10a4766488b9aba 0x152a6aec1030856 0x222e21584291116) (w 0x1e5a766c07113d1 0xddc6054edf8bba 0x3b8e01281489dc3 0x522772c4410a6d)) (q (w 0x75c0b14ecd9d9a 0x3b362128ecd03c2 0x512773c28f044d 0x55c4b84ee980fa) (w 0x2cfe39c8b3e9dd7 0x1e5a776c3970ef5 0x1df2777c6ab0bde 0xe543bc4ef18b5a))) (q (q (w 0x264a779c6890eaa 0x167c7604eeb9dd6 0x156470e8a4e9deb 0x26ec4784ef7884a) (w 0x40c2de888a9df3 0x69c0e689930762 0x9c445c7290292 0x16b45bd853b149e)) (q (w 0x5140ca81489df7 0x3bec0b18073032b 0x3be45298ef71296 0x15d450f84250296) (w 0x3be65328bf5146e 0x154a77dc559149d 0x293c3978efd88ae 0xc5c5024eff8ab2))))) (q (q (q (q (w 0x3c0e39785509e03 0x35c52f8efd002d 0x2dea782c72f019e 0x3c167828f078b52) (w 0x3c025eac1d517a9 0x1f412b4f098686 0xc24116820b13d2 0x216c5708b8d180a)) (q (w 0xdbc38d840510b2 0x17bc3ca4f0b85ca 0x29b44c9872b0f3a 0x3c361d383b30762) (w 0x295c18b8f0b1409 0x14dc4b88441038a 0x1ca42ac894b0b5a 0x7147754f0b9e12))) (q (q (w 0x35c7854eeb8372 0x294a786cf0d01aa 0x35c29a8f0d0b3e 0x3c145278d7d002e) (w 0x35c52f8bf5146e 0x1fa441c830a9e0b 0x230e06b88c28fd3 0x15442a984dd0be9)) (q (w 0x1c8c4c98d5d149e 0xdbc7804d5d94da 0x1e1c4888863080a 0x1c8c5278f030b66) (w 0x14d2780c3b31e12 0x55c4b88f011e16 0x230c5298eeb1aba 0x33c06b8f090766)))) (q (q (q (w 0x37ba06aca6d01aa 0x1d5406a8a370e02 0xcaa06ac7010e92 0xb9407888c3868a) (w 0x35606a8f049abb 0x1d1a75ac79d1d69 0x35c29a8eeb8ee6 0x15d450f8ef901aa)) (q (w 0x12e429b40d594ca 0x14946e58b7a8973 0x12e625c85349df3 0x3bea6e5cdcb0a69) (w 0x65277cca531df2 0x10cc0b189e900e2 0x3be44a58dcb01ae 0x1cc44541639376))) (q (q (w 0x149452784250296 0x9c0a4488b943e 0x3b344458a369df3 0x5ec77c488b8aea) (w 0x109444585350a6e 0x109477b894a884b 0x294c2ba80d502c6 0x3bfc0a1894a884b)) (q (w 0x5ec00b80d7019e 0x109406b85350972 0x29942ba8a5f02c6 0x101206bca5301aa) (w 0x1d2c5a641639c2e 0x222e1f88a6c884b 0x3b363a58e630849 0x1a4c6a38c9d0c81))))))))) (q (q (q (q (q (q (q (q (w 0x296277bc42d0852 0x1d2c77b8ef997a2 0x399451b4efb94d2 0x231448687850766) (w 0x2f4452c86930c82 0x29a43a5842d0852 0x35c6a28a610e46 0x35650f8a6501aa)) (q (w 0x38f277fc0f90a95 0x3bfa780c7470c16 0x357277fc42b0852 0x167429d4f038782) (w 0x194c7728a569e0b 0x1c143968a6114b2 0x3543a387450f7a 0x35c4458a6501ae))) (q (q (w 0x13c2a840d594ca 0x11942a740d78a9a 0x1022091c12308cb 0x35a445c3b10372) (w 0x2132784c72f0a4a 0x1cbc6504f0b902e 0x3c3e02685529e1b 0x2b663158ad90d8d)) (q (w 0x1862612c7191849 0x1c0c3ed4f1183a6 0x194c0348a570e8a 0xecc5028ef713d2) (w 0x298451b874b184a 0x1ef43e08a6d14d2 0x1d1c52f87a70f66 0x1ca45e88a5914a6)))) (q (q (q (w 0x287c06a8d43149e 0x3c562dd84249e27 0xecc53487b5146d 0x1a4c64a87890e96) (w 0x377451b4f178b76 0x9640d381d70576 0xc9419081471326 0x191c0748103045a)) (q (w 0x242c443812f0a96 0x10ac21486931e2e 0xc862dd8729085a 0xb9438c83430615) (w 0x342c0ca8992864b 0x1ec43df8a69146e 0x1cac536832114c2 0x15644a580670e8a))) (q (q (w 0x2964789874713d2 0x287c6a18a4f17a2 0x1dcc18b40d581aa 0x191e2928b84832b) (w 0x1dea789c4ff08f9 0x1c2c06b4f178e16 0x3c2c1954f198e02 0x6f42024f0b831e)) (q (w 0x3c762ed8b4a9e37 0x2d8278fc2e50615 0x142430b4b618ae6 0x35606a8a649e43) (w 0xec4791c1b30809 0x3c9e220853a9e4b 0x1b7a794c5290a69 0x45c2324f2b8552))))) (q (q (q (q (w 0x51c026825688cb 0x3cbe2948ee49e5b 0x185a798c6230c6d 0x2e341854f338bbe) (w 0x135c26c87969e6b 0x3ce603e847a9e6f 0x194279dc70b0eed 0x11a279ec73908ba)) (q (w 0x11f4239872f00ce 0x293a79fcbd10e8a 0x264c6858f419a86 0x76451b8a6d14d2) (w 0x185c76387a70f66 0x17e2685c59d0c2a 0x122430f8b6d03b2 0x3cfa763c3f1091a))) (q (q (w 0x29643298a57087a 0x1c8c2448efb17a2 0x28dc1d987bd14c2 0x342c2ce8ec70f82) (w 0x3b1c3d983f114da 0x3092685c59d1a16 0x298451b8c258e46 0x1ef43e08a6d14d2)) (q (w 0x3ac2763c7a70f66 0x63c1bb8375053e 0x3c941d58e551c8e 0x176c4c980f10366) (w 0x20644438eff149e 0x24444858863109e 0x1c8c1d98425068e 0x1f045368a69146e)))) (q (q (q (w 0x16cc3a387a70f66 0x12140018a5d136e 0x61a001cd0b1296 0x16940f28187811a) (w 0xddc1628971124a 0x354792840906be 0x1ef453087b314d2 0xd1c3d38a6d0766)) (q (w 0x1f0451b81b3143e 0x26dc72040d594ca 0x308a000c00114ba 0xa8400083ab86ea) (w 0x351c3c286eb05d6 0x2c045728e431caa 0x35442c885b15c2 0xecc39187bd14c2))) (q (q (w 0x29b43d98a690e96 0x1f0451b83470f4e 0x185a000ca1f14ca 0x2dea06ac5a503a6) (w 0x3e452744858af2 0x8b462e8327090a 0x295c39686230c96 0x1e1404c8a590d22)) (q (w 0x2c045708ae51a8e 0x6f4202885910b6 0x264c06a897106ee 0xecc3a583470002) (w 0x29a45308a370e46 0x1ecc3de87c114da 0xc685894b0f4e 0x1852000ca1f14ca)))))) (q (q (q (q (q (w 0x287c00180010b3a 0xecc195400194ca 0x3563a38a648007 0x18d418a82910d19) (w 0x8743a287030e0e 0x3bdc32989e914ae 0x176e534874b14c2 0x281439183b31df2)) (q (w 0x1f047638a6d146e 0x3543d387b30f7a 0x65328a1f0002 0x2812492c74514c9) (w 0x184c7638ec30bb6 0x3543d987bd0c1e 0x29b438e8001143e 0x24943968a590e56))) (q (q (w 0x18343a340d594ca 0x14240008a6501aa 0x1f419040018002 0x29644f485591296) (w 0x1d1c0008a530e5a 0xc2206ac745143e 0x1cac3a2432186e2 0x35606a8a6d0bb7)) (q (w 0xcaa492c52d167d 0x3547a0497181d2 0x10ac2dd8ecc81ab 0x1ca40008a53085a) (w 0x10b638c8a1f05ca 0x29842168dfb14d9 0x10b66a18a4f01aa 0x3b944c9c07d120d)))) (q (q (q (w 0x1d140a287050e0e 0x15642a5894b01d2 0x16ec212890b110e 0x10b45028dfb14da) (w 0x4529842b0852 0x293c39480d514c2 0x1d1a000ca1f1a86 0x35453084298f62)) (q (w 0x28da000c00114d2 0x35453080011cb6 0x35627f86e08003 0x10ae37184d90db5) (w 0x2992216c22d04a5 0x110423940018002 0x26de22c847a9297 0x154250fc1c50809))) (q (q (w 0x1cc0a24a378a56 0x295e387863294a7 0x1c3c31b8ee70c65 0x2976289847c94b3) (w 0x2b9a536c59d16b5 0x78c0a14ae7822a 0x308e2cf853296b7 0x17d262ec23f0679)) (q (w 0x2d945324d0b891a 0x87418c4e418002 0x3ac603e81469c87 0x37324c9c9930289) (w 0x1cdc62f4dcd8bba 0x1cdc1f2834098bf 0x3b1e1b884049d87 0x38d2766c06f08e9))))) (q (q (q (q (w 0x38d63d584890a06 0x38ba6b2c3df1ac9 0x1ce42a7855108ce 0x1fde16587f69c5f) (w 0x11a2773c73b0671 0x11cc23e84df008a 0x3be639986489def 0x3bee2568563090d)) (q (w 0x19426e1c7391b85 0x2daa77fc6a50e66 0x8ca79fc3bb077e 0x3d0632086450542) (w 0x345a7a1c62312e5 0x6e448b4d178a02 0xd0c4a34f458396 0x7245f64f478692))) (q (q (w 0x1bac372832a97db 0x9c41c58dde9e93 0x3d2e29483ea9bbf 0x3d3627e85090025) (w 0x9c272ecb951cb9 0x1dec3bb829106aa 0x2ab40068e129e9f 0x741cf8efa9c27)) (q (w 0xc243b3830b0eca 0x23ce479830a9df7 0x394e39a852b1ca5 0x2f3e3a5837d179d) (w 0x1db25a1c59d1685 0x139435e4f5184fa 0x3d4418446bd856e 0x3d465728b8d06f6)))) (q (q (q (w 0xc860fd81ff0641 0x261c7a9cc0d135d 0x7fc0fe81130232 0x7e403889a69eab) (w 0x3d664d7810b1eaf 0x1040ff81fd181a 0x3d760848f569eb7 0x5240208f5b130e)) (q (w 0x5227adc1e10286 0x75c084810f1eae 0x7e420b8cbc9ebf 0x4540858ca905de) (w 0x3d7c4c38c0d135e 0x25945f589ab03fa 0x7ec0ff874b1eb6 0x261c6a08f52997b))) (q (q (w 0x32f40a181d70822 0x3d6c4b28beb1356 0x277c4e189db0e96 0x7f43d487c10f6a) (w 0x31d2208c1fb03fe 0x1f44d34cbd8e5e 0x1dc4d34d41828a 0x351a7a9c2c51232)) (q (w 0x2f841d9884f1222 0x2f444e58b65135e 0x272a7adc1ff03fa 0x1d2c7ad4f5f97a2) (w 0x1ef43d389d313be 0x44460489ae9eb7 0x1047ae4c09930e 0x31541d88b669ebb))))))) (q (q (q (q (q (q (w 0x1040fe8f5916cf 0x3d667ae89870372 0x3d644df810d1ead 0x3d5e0208f5b1386) (w 0x3d6e4df8119135d 0x170c0dc8f591c56 0x1e743d989df1386 0x3d744c38f5713b6)) (q (w 0x30044d54f5781d2 0x7e4202802506e2 0x26bc488810b10c6 0x6e41db8c0d19ea) (w 0x1d2c02081ff03fa 0x16ec6048f55137e 0x277c3a58f55137e 0x1ef43d289db1386))) (q (q (w 0x3d5c7a989d30f62 0x10444d981ff03fa 0x112c22184789813 0x16ec56b8f538a96) (w 0xc827aac7290766 0xb145f743218e32 0x7540e6891912ca 0x274c4ed8149034e)) (q (w 0x3d544ef87a50f3a 0x213444484111366 0x213c4888ae110b2 0x7fc0fe8729065a) (w 0x270c0ec814897df 0x26bc4df81f917de 0x4440898109021e 0x24625f7cc0901d2)))) (q (q (q (w 0x25944e981df058a 0x10144ed836f0f62 0x2e3442c83210812 0xec4193884715c2) (w 0x26ba7aac1a703fa 0x5247aa8f5796ca 0x3a45f789871812 0x26ba7aac4111366)) (q (w 0x1c1c3988317188e 0x269a623c1ff03fa 0x1d127acc35f159a 0x277c4e181b9188e) (w 0x10444d9879d0f66 0x3d544d58bef130e 0x21647ac8404988f 0x7e41d8832715c2))) (q (q (w 0x46408b810d135e 0x3a420889b303fa 0x3d544d58bef130e 0x77c1bb89649eb3) (w 0xb1442c8919080a 0xec462a8b6715c2 0x269a5b3c1a703fa 0x42c60081f90436)) (q (w 0x7e65b389af022a 0xbbc4318dbb062d 0x303464589af1222 0x274c3d289df076e) (w 0x7f47ac89bf03f2 0x261c20889b303fe 0x276c7aa89ab17de 0x3d6a0fcc1a7188e))))) (q (q (q (q (w 0xddc1628bdd1732 0x274c4ef89651232 0x1ef43d381e303d6 0x7f40d381f91386) (w 0x3a420889b303fe 0x311c4ed8bef130e 0x7e66a08c090292 0x33d2208c8d10d41)) (q (w 0x234637388591602 0x270a48cc7311bdd 0xf3c7284b678ab2 0x2fbe5b289d697bb) (w 0x30a604c2431969 0xc62606c51903d6 0x7640a14c478e26 0x3a4081898718ab))) (q (q (w 0x2fa24c3cbef135e 0x1ecc4eb4cb5843a 0x3b926a0c9d70e8e 0x1ccc62b4dbb8a4a) (w 0x1d1c4eb4c578d4a 0x36d63118db49bdf 0x271a438c82d10e1 0x272c3298cb5996a)) (q (w 0x1d144e987030e5a 0x269c6f789d70f62 0x378e6f186429ca3 0x272c4df86930b76) (w 0x7f43a28bd10e5e 0x35044e18e510402 0x26cc1d987b113a6 0x277c5f789af0f6a)))) (q (q (q (w 0x35066f789d70f3a 0x1c8c4eb879d13bd 0x2fbc4d78def1a82 0x37be38e87449a83) (w 0xcc2728c8490f09 0xfc44ef83b3130e 0x2fbc4d781ff03fa 0x26cc6a189bf1bde)) (q (w 0xd1c19649879cca 0x7f44c3893f01f2 0x37bc5f789af03fe 0x39944d98d43137e) (w 0x3d563d38740930f 0x1ef44e986931ebd 0x1d2c1d987850e8e 0x213c48883f113be))) (q (q (w 0x26bc73289b3130e 0x37bc6a089db17de 0x1d2c2dd8c94930f 0x1cac39689df1396) (w 0x22d458087451eb3 0x7ec38b866d0c5a 0x276c6a189bf0402 0x3d6e4c389c31a82)) (q (w 0x3d763a287070631 0x271e7ad89c7043a 0x3d6e3a585bb0f05 0x269a4e3c9c7134d) (w 0x1cb44e58653196a 0x271e4e387450e06 0x1f44e5c0e90289 0x213c4d38331196b)))))) (q (q (q (q (q (w 0x16ec1d98b4d1222 0x7f46fd89df0e96 0x37bc5f789af03fe 0x271c4e98d43137e) (w 0x35044ed89871386 0x35042ac893e9a83 0x261c4e18d43137e 0x261c72d89b2930f)) (q (w 0x31e24c3c9c713a6 0x14a46eb49c783da 0x1eb435287d69a83 0x30e456a8cc29baf) (w 0x275a661ce931a72 0x31e44d34987930e 0xdf44d9896503c2 0x269e4c389ab06e2))) (q (q (w 0x1c645728bd90a69 0x269c4c389ab17b3 0x26ac38c88770a3a 0x269e0ff8201130e) (w 0x261c4d583490641 0x270c7ac89d28643 0x1d1c2d089d38f7e 0x24444eb85350e8a)) (q (w 0xcb4070884f12ca 0x26bc1a280f9061a 0x24fc19089b317de 0x7f443b851d134e) (w 0x1c6410081fb03fe 0x8065c689871356 0x193a06ac6ab01a9 0x277a190c24108c2)))) (q (q (q (w 0x8044eb874b0bb6 0x269e25a86328403 0x2f9c4d98e6513a5 0x1cc439589af13be) (w 0x24244eb87450e8e 0x26ac0fe8201108e 0xa4c3454201930e 0x2c7c4ed49d38982)) (q (w 0x16b44b24bef8402 0x2fd44ed49658ef6 0xdbc4b24e938402 0x2e34373830906be) (w 0x2f841d9884717e6 0x1cac4d789df0b76 0x7fc0fe87010e62 0x276c4c389ab03f6))) (q (q (w 0x26cc5f789c30402 0x2d9a0fdc73f1d26 0x7e449f41fd97de 0x3d5a0fcc1fb03fa) (w 0x3a4c4d981f90686 0x1dea0fcc9871356 0x135c30f41fb8b5a 0x7fe1db840483fb)) (q (w 0x3022100c4a10b19 0xbd466d493f8e76 0x7e60fc89d692cb 0x7e60fc8def13ad) (w 0x7e60fc8d43137d 0x1b02492c10d1249 0x261e36d86e309b2 0x275a4d5cc9d1929))))) (q (q (q (q (w 0x1e8c77941f983f2 0x26ce3cf8c56935f 0x353a4dfc3471ca9 0x1c8c6ba49c38e66) (w 0x276e3298d8c93af 0x28e24b3c72912cd 0x546a049df8eaa 0x2d9e0d98e469473)) (q (w 0x38d25f0c3471e49 0x1c645e74bef892a 0x28860038a20979f 0x30425f9c7a11975) (w 0x12846f84c09838a 0x315e39a8d6c9823 0x373a65dc7ad1985 0x1c5c6de4cc38f5a))) (q (q (w 0x353e3998dc09a83 0x17ce2f984930bed 0x17de32687030ca1 0x276a326c2f31c85) (w 0x1c847ad46518e3e 0x28860348a2093b7 0x24d262cc71918b1 0x299a6b6c9fb00f6)) (q (w 0x378a6bac9fb00d2 0x274c0c54d8d8e3e 0x3706107830c9b7b 0x187a6e7c7a117e1) (w 0x30d43214de38a2a 0x37be3928aa4986b 0x1dfa6f8c2ab1c7d 0x187a71ac6830736)))) (q (q (q (w 0x1f0c28985a103ce 0x8a611483189c87 0x2c2a723c1ed0291 0x14e272aca6f0e26) (w 0x122c24b842f0b62 0x170c2de8a809d27 0x265c2dd89a49de7 0x1ca453e4ef39de6)) (q (w 0x8e41284f259462 0x2ffe5ff80989eaf 0x3d6618b87070e89 0x2ac40eb811711dd) (w 0x1f43a28c79028a 0x1c4c1798537085e 0x23be18b8e0f0e0e 0x52274bce9718a1))) (q (q (w 0x9627adc413049e 0x38927afcf5b00fa 0x372c3eb849308d2 0x14a408682b10476) (w 0x1d1c5588a6704e2 0x5140f48417009a 0x3d6c7af824d0292 0xe441c68203043a)) (q (w 0x3954477838f0702 0x1fdc7ab82708faf 0x372c749849900ca 0xc64103871305e6) (w 0xe441c0838f0fae 0x1f5e72a88ef071a 0x23a2422c2e51089 0x24c4009800d002e)))))))) (q (q (q (q (q (q (q (w 0x7f60fe861891df 0x1df2498c79d17e1 0xa843664e258b4e 0xf646574e93852e) (w 0x3d5e1ba8766995f 0x100a727c1c71c9d 0x1c8c1728e179c2e 0x32643c44f5b8766)) (q (w 0x12a43388b6a9933 0x12a60fc862f0c5a 0x3d7e1e08103064d 0x1e0a766c4431d99) (w 0x67a7b0c7510b8a 0x17245b5419f83b6 0x39ba7b1c1f90b8a 0x7e404b4f658e5e))) (q (q (w 0x325e0fc8c96812f 0x32ca673c1f919cd 0x7e43e74cb383f2 0x160fc80048f9f) (w 0x1f521cfc1f9073d 0x7e43ec47d583f2 0x20be0fc882e8fb3 0x20c204dc1f90135)) (q (w 0x7e4415483183f2 0x1f4e0fc87d29057 0x97a3efc1f90fbd 0x7e45b5425f83f2) (w 0x3d60fc80f496d7 0x3cfa725c1f91c95 0x7e44794f3f83f2 0x7e60fc8efa91e7)))) (q (q (q (w 0x3c8a77dc56d0be1 0x1bc46274f23876e 0x28bc5b28aba989f 0x1a0c016822a9ecf) (w 0x1b7412d847d0cf6 0x3dae29385349ed3 0x1f47b48df30b2e 0x8f412c4f699576)) (q (w 0x8fc12c4f6d80ca 0x3a4449a8aa500ee 0x28c47b4cf69058a 0x2b3c348895d1582) (w 0x170c1db87890576 0x1d143968a289edf 0x3a467488f7196ca 0x2d9451987b1145d))) (q (q (w 0x3dd67488f738e8e 0x2e3442d84071ede 0xedc2e18acf0372 0x3dc43498f729eef) (w 0xedc2e18acf0f12 0x313c0dc8c150686 0xedc2e187870dce 0x3de603e825a9ee7)) (q (w 0x3df64ae8f7b8576 0x29f47bfc1190289 0x3a47a98a6a9f03 0x29ae5d18f81028a) (w 0x2b7c4ae85c300fa 0x28c47be840710b2 0x3ddc187820b1ee6 0x30541a183490042))))) (q (q (q (q (w 0x313c56b81b905f6 0xedc2e187870dce 0x25742e18a6a9ea7 0x101442c8adf15ae) (w 0x170c0dc8f53060a 0x8b412b4a6b876e 0x29ac5188be71ee7 0x101442c8ae10416)) (q (w 0x6e41db8f53060a 0x29f2535c95d00fa 0x3dde2ac8b850a4a 0x804416c82d113d) (w 0x2b047bb89808403 0x170c5678a6b01c2 0xc2244fcf53076e 0x29ae1a48f231676))) (q (q (w 0x112c2218e330a75 0x4644a68a7d0a96 0x22bc03e814501d2 0xaec7b44e3390c2) (w 0x2b045188e33080e 0x20f4184834312ba 0x2b5c0dc82fb110e 0x29ac56787890d22)) (q (w 0x313c3c386e7113e 0x3dba41ec3b70b86 0x217420384050686 0xbec44f8a6b107a) (w 0x1e1c3738c4f0372 0x17d241ec3b70b86 0x20f44fd48878ada 0x14ec2208a72907b)))) (q (q (q (w 0x2d944b6489f96f6 0x29ac2d6889e94d7 0x38ce6a18a7e913f 0x201c12f820d113e) (w 0x63c0c98153054a 0x3842ac81371aba 0x6e42e183b701b6 0x259c719489f8cba)) (q (w 0xedc6278b651466 0x1f644174e338b86 0x3dbe5b28a329ed3 0x38ce57083051c65) (w 0x157432b88911125 0x157444188749eef 0x10a47b34f7d89e2 0x32c0c74e919d22))) (q (q (w 0x200c3fa40cb8192 0x3a42401c0e702a6 0x2b3c71983051c32 0x3d0270cc3b70b86) (w 0x20ac350820d0cae 0x84a32bc8d30cba 0x195431548d39036 0x97434f88d30c57)) (q (w 0x358443a84a30cae 0x219c32e84cb1b56 0x134c0c846559196 0x18242c0816b10ea) (w 0x1f641cf88250caa 0x259c2a381010faa 0x2ea43c4865d189e 0x1e1c3a986f30dce)))))) (q (q (q (q (q (w 0x32c3fa80e7060a 0x741db85c30372 0x1d4c44f888d0aba 0x1e245678ba90f0e) (w 0x84a2c0c3b70b86 0x84e12e869f0c56 0x1a841068f770075 0x207444882131056)) (q (w 0x157444788931106 0x3df441384a3093e 0x200c0b586090996 0x1f3c08080370322) (w 0x197470c858110ca 0x2e9c00e86f30dce 0x2b8444f81b90196 0x1d4c3c48ba91026))) (q (q (w 0xedc2e18acf0f0e 0x218445b88af1c82 0xc14202885910b6 0x20f47a983b70372) (w 0x20f45678f74806f 0x1b9c01b8c130686 0x170c0dc8c4f0f0e 0x2bac19e4037876e)) (q (w 0x4063118d4c8197 0x28c44fd823f1e79 0x1c8c3a28a7d154a 0xdc38e87210e3e) (w 0xedc2e187890d22 0x984220822a806f 0xb45e880510492 0x5ae03e847d08f6)))) (q (q (q (w 0x18240c8c5791c79 0x1f412c816b09d2 0x170c7a38f7b05f6 0x101c15d890f115e) (w 0x244443184050042 0x2d940dc83b7006e 0x84e4a6814482d7 0x135423e807d0886)) (q (w 0x42c0a2449f80fa 0x127c251c4791b7e 0x3dfc234449f80fa 0x96411f849f0946) (w 0x25747b6807d04b6 0x8420382bb1462 0x10141a4816b0686 0xedc01b891110c6))) (q (q (w 0xa0c36e40378372 0x194c6c6416b851e 0x1faa24fc6210d26 0x8ca251c05b0f9e) (w 0x24c2265c82b1046 0x16ec3c4455d8e56 0x1cac3968aa88b03 0x3400988e08c57)) (q (w 0x301232aca89002e 0x8bc34f83bf1ca2 0x96401282528caf 0x200e1028c308d43) (w 0x2076413889b0b11 0xc24185801d15d1 0x98413583a0904b 0x16e42da8874907b))))) (q (q (q (q (w 0x220e5ca879a90cb 0xcac446cb571591 0x1cec62e48918762 0xd1407c832a9127) (w 0x1d1a44dc2e50e52 0x39e244fcab1081e 0x232e74c83171d96 0x2ac2469c10b0285)) (q (w 0x1d2c57649318e8e 0x198c220863295d3 0x1a4c5da4aed8cce 0x2b3c2e38cb2976b) (w 0x19d45b54c318f0a 0x1ea4395879298bb 0xce4755833a9a9b 0x363658582289ac3))) (q (q (w 0x2ac270cc0731c8d 0x19a4332889f1a9a 0x2ad45fa8ab08ccb 0x271e4e387d6913f) (w 0x326c2dd8d431ba9 0x2ac43e0865509ee 0x125416d88ef0576 0x1a4c38f848f0932)) (q (w 0xb7455686651572 0x123e498889f13ee 0x123c3298aed1529 0x123e4fb82dd155a) (w 0x2a8424acbd11561 0x3bc44be448f891e 0x82c31a4665956a 0x14862908876913f)))) (q (q (q (w 0x26e2477c7331a4d 0x13465c493181d2 0x326e08681449373 0x16ec08181b91c55) (w 0x2a545a486349973 0x199c331826f04da 0xdbc1b8866484db 0x1996331866906be)) (q (w 0xce2334c04f08d1 0xbcc18a4b4985de 0x35362ed8ab09a4f 0x2ed259dcb3b0805) (w 0x2ab455a8bb58ca6 0x375654487bd0f66 0xc5c3b9817f0745 0x3d7429a824f0292))) (q (q (w 0x1d1c247826f04ce 0x99e3a287070e0a 0x1c6421285c903f1 0xd0c52f86590e96) (w 0x1a4c2c041f985ca 0x1ec43d98aad1512 0x2e3457281f9156a 0x216c07e81051602)) (q (w 0x19942018f5b10b2 0xecc1338a130686 0x350c5b28a79145a 0x12545508a450576) (w 0x2ae40fcc747091e 0x3752133cab11a9a 0x29e413389590ab2 0x1d14516872f0766))))))) (q (q (q (q (q (q (w 0xaec136874716ca 0x1c7c558848f148a 0x12545508d4d1572 0x3e43328f5a84cf) (w 0x123c52283430576 0x123e5b28a2c84df 0x29e413781f912b1 0x2d9451687450e5e)) (q (w 0x353455c82671426 0x1408341f99562 0x7e60fc89f6820f 0x20aa133c1c90811) (w 0xc52137c211103e 0x14478744958e0e 0x196641888d68b03 0x18d2136c26d13ed))) (q (q (w 0x226a331c6670cc6 0x2b6c6e54667978a 0x207e3a287050e0e 0x25f40f08c7913ed) (w 0x2b9440f8a13179e 0x350c53c89db1212 0x1a4c3da8ab50932 0x1f045448bd11542)) (q (w 0x1ea455c87bf155a 0x2a223d4c9590e8e 0x1ea43a387c10ab2 0x1ea46a18a788f53) (w 0x199418b8a128f53 0x714431840506be 0x2e143c4897d1222 0x28b438287070766)))) (q (q (q (w 0x1ea45228b650e8a 0x2ab45e88aa10d26 0x350c53c85bb0f62 0x1ecc544879d1572) (w 0x65429a46658e8e 0x1c1438383431426 0x2d943a28665145a 0x6563d48a450e8e)) (q (w 0x372c114817f18f1 0x2bb45858535062e 0x12643a287050e0e 0x94a114c5fb032a) (w 0x27dc18484998416 0x2114488822d1086 0x1c640fc842505ca 0x29e42dd848f06e2))) (q (q (w 0x2ad43d48a451a86 0x284c2ed8ab9032a 0xd0c24746658452 0x29141148a130cca) (w 0x32441242298f52 0xd0c172830b0656 0x2f9c1d580990462 0x213c3a5871906e2)) (q (w 0x242457289111086 0x9b2064c3b315d2 0xd7c18b426d8132 0x32450987070757) (w 0x1cb45508731145a 0x2ab43d38ab90e3a 0x2ad41148a890f7a 0x1d1c3d48a45032a))))) (q (q (q (q (w 0x324509826d14be 0xecc574890915ca 0x1cb43988aa1145a 0x1ea45228a5f0e3a) (w 0x2ae43a587bd155a 0x1d1c1148a890f4e 0x8a63a28195156a 0x194c4fb84990c59)) (q (w 0x7e438b86210cda 0x1d2c6a38909116e 0x27dc10e866283f3 0x7e40648a951426) (w 0x24444278327045a 0x2a243de8aad1a8e 0xd1c1d980f90ab2 0x1cbc5508a2d14f2))) (q (q (w 0x1d1438e872d0e62 0x297c2ed8ab90e96 0x2ad43d48a450e8e 0x6561148959032a) (w 0x26436483f91a8d 0x231457288d9121a 0x1a4c33688c1174e 0x19bc5b541f98e96)) (q (w 0x1c7c06442298ce2 0x9b606d8e4a8193 0xfe62df869d0f05 0x14a417b811b18d1) (w 0x12661d68dc6891f 0x198e3a783690ec9 0x100a332c74b1929 0x9ec36347838586)))) (q (q (q (w 0x1fb441547a98d9a 0x724763405b80b6 0x207e3ef88208fdb 0x8d2410c7370f35) (w 0xeb44174235903e 0x11b431c481f876a 0x235e3798642904b 0x1f524acc693192a)) (q (w 0xa8c321497d820a 0x7840a1429d853a 0x6560ca8ab093ef 0x132626884c90d99) (w 0x1d92509c1db0c3d 0x1cdc5544a2d8e9e 0xc1a522c33d0e76 0x266252fc36d041a))) (q (q (w 0x28b253cca251a6a 0x9143274a2d86ca 0xf3c1028270848b 0x65419d833d0792) (w 0x2a5634d87889513 0x1e1a550c09f00a5 0x2e52556c753069a 0x26d60ca83d3136a)) (q (w 0x2de0b9816f016d 0x362a0b7c1d912c5 0xce2558c73707a6 0x1e5255ac207040a) (w 0x227255cc73707a6 0x29e44a84adb822a 0x1ccc3598dce94f3 0xbb607e82ec95db)))))) (q (q (q (q (q (w 0x9c256ac19515a9 0x6544764271832a 0xf2e0ca83ca91db 0x1f6a5e2c195184d) (w 0x6541c547db832a 0xe1e0ca83868717 0x30e25fbc19517ed 0x6541c14c27832a)) (q (w 0x30e60ca8c528707 0x331260dc1951835 0x6546664c53832a 0x2cc60ca8b3098d3) (w 0x2e525c5c1951715 0x6540964b95832a 0x33160ca8d20825b 0x34ea1c4c1950711))) (q (q (w 0x6541f74ccd832a 0x1f760ca87dc87df 0x3252ac19514a9 0x6545c1400d832a) (w 0x4e0ca80129707 0x273200bc195002d 0x6546f549cd832a 0x34ee0ca8e389a43)) (q (w 0x32ea16cc19505b1 0x6546614cbb832a 0x34660ca8d189987 0x374266bc19519ad) (w 0x6547a74d4d832a 0x37460ca8e5c9b9f 0x3d323fbc1950fed 0x6546ef4dd5832a)))) (q (q (q (w 0x375e0ca8dd69bbf 0x200a441c1951105 0x42444e4195832a 0x25440ee893c9007) (w 0x29e45484b299652 0x344734a799416 0x38ae09083369bd7 0x25b44b18d351309)) (q (w 0x38e61d7882e9c67 0x375400680171139 0x361a723c50909fa 0x2a2a728c50909fa) (w 0x37aa72ec7af0f5a 0x215a6f5c0170026 0x1fda73cc00d002e 0x3a46211841f0792))) (q (q (w 0xe1466287f71aa5 0xf9c7674d539d22 0x3aae1f382709d23 0x3b1e38382f107d1) (w 0xc22787c3710ed9 0xdb44174f418dee 0xddc4b44f4786c2 0x3d3e0e389149e9b)) (q (w 0x3d4e10382030631 0x25da7adc6210c5d 0x25a20b7cba102de 0x8f419c4b87970e) (w 0x3d9e16f82589743 0xf8c5ca838716e9 0x3db611e8bac96eb 0x3dd616782d704e1))))) (q (q (q (q (w 0x79c4c84f7784aa 0xf6c1384f7d83a6 0x2eb44d84f7f87c2 0x15aa4d8c207040a) (w 0xbbc7b6456b8e9a 0x2b6e56d8a32975b 0x3db61b6820d0611 0x1b6a7c0c2bf0805)) (q (w 0x39e27c1c6a505ae 0xf241384e798026 0x224e17788928793 0x3e1616e8ef719c9) (w 0xf2a715c23d1c55 0xf3c1e44f8785a6 0x46c09088e08793 0x3e2e34d87849f13))) (q (q (w 0x8aa7c6c3e11725 0x9546c480c5051a 0x3d0c65881009f1f 0x14547c741018e76) (w 0x367c2014f8f80f6 0xf6e1ed8b8a9b3f 0x31525c5c2cb0705 0x46c5334f918222)) (q (w 0x32c43254f938242 0x3e5e0d789a09f2b 0xbbc6208a8907dd 0x2f765ee8c269513) (w 0x31f27ccc7bd16dd 0x2f727cdc3170712 0x1af40d14bdd85de 0x32545e88a0e9f3b)))) (q (q (q (w 0x312e10c8c4a9f3f 0x3d9a586cb0d0131 0x43c5334fa180f6 0x144448d4fa38212) (w 0x30746b24fa58a0a 0x8e412c4d6584e2 0x177c48d4fa7859e 0x3eae35786de9f53)) (q (w 0x363a7d6c5e71235 0x1a4c6634d8f80c2 0x3ebe1628b22998f 0x17e27d8cadf0a95) (w 0x4244664fb3891a 0x30de61b8c729f6b 0x3ede03880651139 0x9227dcc3870639))) (q (q (w 0x218c4714fbb80a2 0x1e14348864a9f7b 0x28f447083b30482 0xb146864fbf9522) (w 0x3f06423832a9a1b 0x10b27e1c2750d91 0x371a216c2bb0416 0x398e3a982eb1cc6)) (q (w 0xc74178821504e1 0x3f1e1c38fc5862e 0x190a6c7c2d51b1d 0x317234bc697045e) (w 0x4244734c5d8ce6 0x3f2e33c8f629f93 0x246a7e6c2a10f09 0x35b412a4fcf82b6)))))))))) (q (q (q (q (q (q (w 0x101420181c70576 0x3f4e15f84089fa3 0x33327eac50913d5 0x177448d4d2f9a5e) (w 0x17bc7d64fd78ba6 0x367e1da8d9e9f5b 0x11a2401c10f1005 0x3f6623c847d09aa)) (q (w 0x246a7edc6910bed 0x132a7eec4fd0a12 0x43c7da4fdf876a 0x43c08488a09f6b) (w 0x3afe75f8d029fc3 0x10c27f1c20b18a1 0xa9c1244b5596aa 0x3f9e12d82571fcb))) (q (q (w 0x3fa627482bb0d99 0x299a7f5c4e108e9 0xf7c6144fed85ee 0x3fbe281891a9853) (w 0x3fc66058b031e29 0x4047f9c3e10681 0x1ccc7ce4101847e 0x143e287861e9f3b)) (q (w 0x32ba7fac50b0dc5 0x246c3ad8b611f3a 0x186430e84b31e6e 0xf642f0879703ba) (w 0x32be2e9891a96c3 0x3e7639287291451 0x60a788c5e11e21 0xe0c211418382b6)))) (q (q (q (w 0x112c7ed4ff783c2 0x3fe627b86cc9fb7 0x3fee0e582c50811 0x4027fec0a50185) (w 0xaf46ee41018e76 0x164c2d1891a857b 0xb941a180028b47 0x3ffe6658a8c8007)) (q (w 0x38e2367c2c50d9d 0xe2c5a94e398752 0xedc74750018b4e 0x34061628d00a007) (w 0x2262802c689168d 0x132a803c109021e 0x40261d683b50586 0x7445e28f87083d))) (q (q (w 0x26be4d78ad49f0f 0x1d543c984e31ab5 0x40360ab8ad2a017 0xf9c1c490051999) (w 0x1a9c2fb43e79ab6 0x40163418ad4999b 0x2d1a807cd451429 0x1b82802c9b3200a)) (q (w 0x19c53350118d4e 0x11141128636a027 0x2e8c3fb8258a02b 0x23be35988ee8fef) (w 0x192a5d1c07d1745 0x87c79850178d66 0x137c23a4445888a 0x2e9c58089589e63))))) (q (q (q (q (w 0x5e40428ce6a033 0xaae155893e99cf 0x23ba49fcf950c9d 0x23be662839515aa) (w 0x3e0a666c4591999 0x65480b4f838d06 0x300a0cac73304e2 0x13fc8084c03887a)) (q (w 0x405e3418270a023 0x1c243ac8dd30efe 0xf7c1384dd38ef6 0x32e39d80caa037) (w 0x3b62809c0732025 0x259413846a78d4e 0x3b6635786d892cb 0x1014627cb97189d))) (q (q (w 0x25da80ec3b317c6 0xf7c755501f837a 0x40865808b4c9d57 0x3142811c5a716a5) (w 0x177c30a4cc19982 0x3dfc4b2502589fa 0x3a3a344c77d0d12 0x12d44f549659092)) (q (w 0x90c7f950278eee 0x40a615f8f469fe7 0x16bc286808d0985 0x1862261c687087a) (w 0x313c60a45af995e 0x1e548058cae989f 0x1ddc41e86871b9e 0x1e843aa89d916a6)))) (q (q (q (w 0x2d4e39d8ff2907b 0xb941d98b3b0615 0x32be3978e669677 0x3ed26dac7391b69) (w 0x1e846e64fb58222 0x3d863908f609b9b 0xa176c72905d9 0x1c6c6e040038e46)) (q (w 0x21161a188449b83 0x7e25dac71f1769 0x1c7c57441f98ca6 0x220e39b888295d3) (w 0xfe263bc71918ed 0x1c6c7b643f98e3e 0x35961c38d649edb 0x3c3a72bc7191cad))) (q (q (w 0x1c5c6394f0f8e32 0x1a5e393869698e7 0x3f127e3cf531f8d 0x1c647a84e0f9c1e) (w 0x195e39186569ea3 0x3b1a3f6c3490fd9 0x196c62e4ec785de 0x8a632d822898bb)) (q (w 0x406232dc7af16c1 0x3d4c1f74b618e3e 0x199e1a2866687df 0x3e6a4acc71f12b1) (w 0xeec7314f9b9ea6 0x33063298cc09cc7 0x3e3a59dc3431675 0x6ac04d4f8f83ca)))))) (q (q (q (q (w 0x12a632f84a88137 0x16b418b87130a69 0x73c6c7465f873a 0x398e3918e629b1f) (w 0x3a72344c38b0d11 0x2bb46e74fc58f66 0xf9c1f44aed9ab6 0xfa60d38d1e87cf)) (q (w 0x405a646c2ef1919 0x347e3bd877f0eb2 0x1abc3704d5b8716 0x312c1384ff389fe) (w 0x1a2634487090eb2 0x312e0e68fb5028d 0x27fa80bcb651469 0x172c801501987e2))) (q (q (w 0xfc47328a4ca057 0x2c4e5898746a05b 0x230419385470c89 0xd02817c725108e) (w 0x3ea2818c7010e1a 0x2a47e74fa98baa 0x1a1c7d481a50342 0x8dc1f090311c4a)) (q (w 0x26042d381d30d12 0x6964ec835f06de 0x11ea344ce911ab5 0x35e45a34fcf80ce) (w 0x196632c86a2968f 0x16ba351c1b51269 0x177473045af83fa 0x1e847ff85af0b46)))) (q (q (q (w 0x313c20245a3951a 0xc2a386508b5f 0x2444485884f025e 0x19046ff80028a8f) (w 0x151c74785430a8a 0xecc31086930ca6 0x7140e4893a8a8f 0x1e7439583e6989f)) (q (w 0x35e634d8ddc87cf 0x5226ffc6211549 0x3ea430d4e618c26 0x1ec474e461b83a6) (w 0x40c61c48e0e9fff 0x2792799c4fd1e65 0x118421850338766 0x26cc7c18b94a06b))) (q (w 0x305c0ca49b38f3e 0x8244e141959eea 0x35cc13849b39366 0x1a946744d738712) (w 0x33a6102820913c2 0x4c00b800d0869 0x1f07 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,11437553318590417379350),(2,1769950938648330244),(6,119860593524869),(7,963870386419859607),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(16,1376313),(17,7674638256168252850309),(27,4685909879624235917343),(29,108203214755541699262603271),(45,262460819450183652363227676676),(47,87421443252359),(75,389300641935207681905832873525591345864708),(76,14020088513050473963580),(77,389300641935232441916208542080267184160785),(85,131401304367238),(91,673467491848248150193405566990),(100,314474553079777614694311190581),(101,1071983717189468310),(106,1153061708514320560),(107,1108007568553951367),(122,14647012062339038109700),(128,5152326320370296786001746906570902),(131,212945635140021792123253735428),(145,999917328669073543),(150,77379554359460933129224351),(151,3449191),(174,9224371956933029240979),(177,2393485284176568275008928950255638),(181,1085498366040055973),(182,2576175538829464527169595507990557),(183,725163659088871452),(193,8117553768722198667404),(195,66498484090639526938230929),(200,2039901),(202,348491517758056674542501813002600841552034),(203,62870636590030026458628232),(207,68010268423848631332905102),(210,344406966037087984985498031968450328895541),(252,108505778346419773397311553),(253,1153060609606516893),(254,1153045214430617760),(255,96718751334932021088878623),(256,2515281262251981717995589676318748),(264,1315079681447600132),(265,1116993323170594948),(272,99517413433477),(275,810742502202318980),(276,279807395833728110513388732462),(277,1026919682631049348),(281,1324087980348203014),(282,32040297616812779986280454),(290,9076838540037124972679),(291,1035923583082487942),(292,1035927981531652230),(303,1806001728584532012),(307,96717644530288698027540505),(310,231979223474086450316355096172058013672210891461009412),(311,32038674276312695781498884),(312,102266259734690),(320,130870204740245898366582796),(333,487337520944197132207103449395312938311712),(334,108203214755541699262930991),(341,1040457420286337199),(350,2576138394884560044429112944885777),(364,1085473625552068770),(374,11437373172956122243091),(380,837769598330101906),(384,2535581006341135292622127065735221),(385,14056855885013754445856),(387,11363464596172608667668),(392,136905774579798),(400,1108012517094137991),(402,93091900089111838659616788),(403,11437260579666835849238),(404,93695551342177711003418671),(407,6715326459403781218327),(411,104465886920854),(415,1107989974220185750),(424,2040019),(429,5152281742740121736583994464714894),(449,869298643609600157),(451,851279847053607069),(452,1139514621721690274),(453,1139514621251829917),(463,1842008532686258180),(466,1135011022027219100),(469,12148162621),(483,120897230824728158263427102),(484,869299743725289634),(485,869299742987010207),(493,860288146021327007),(499,42374274431837276079937585243319869602),(500,1153045214429700129),(501,945855437886111891),(502,1144019871287656606),(503,9372053980518184034454),(504,17114800353),(508,14093884496543895789647),(512,14429905031),(520,14462751817976295047214),(530,14093884498192558989367),(532,16980582641),(533,1153054011597381808),(534,92912021200933),(535,887298196832829572),(536,896305396087570564),(537,950348591616016516),(538,124804368744580),(540,178125984538628),(543,13758505093),(546,127008962322565),(553,1468220762757849094),(554,1468229558850871302),(562,999917328669024391),(564,1035945575865442438),(578,1761373),(579,15053020595190753755202),(581,923326993851793540),(583,100615985537171),(584,932334193106534532),(586,135802303979684),(587,986377388634980484),(588,14093884494345342033979),(589,119860593524899),(591,38387564200851427920691238),(593,2435051291319650533380),(596,3969690555134157295794631275832246199942234148),(604,1720525),(606,108313439240333),(609,1139536613564719249),(612,13577312602189103489072),(613,32038674285319895036256262),(637,277330608654923736974124138512),(647,9445818456959310471328),(656,1032478869355459468289835941907),(657,1837518131762454546),(675,2576158207668988381890030942478389),(679,122060220711062),(682,140202162249863),(686,1148557009912447198),(693,126035128804232467466305562),(695,9076816019291618558130),(698,1794203),(704,1108003719927357575),(717,1139531116677685405),(721,1148557009844699232),(727,21103847425351937794003856275733217300),(749,2089209),(761,1144037465621446814),(763,130857387475110),(781,633900261816956547207403921565),(786,15436906723),(789,136905774579814),(803,16980304029),(806,125906229469331),(808,13208440776058035019846),(810,1008926177124515936),(811,38387896242220013063675951),(812,311994441502579288907440308268),(813,9408956502255955615903),(815,16980025501),(816,1720444884563615838),(817,14020088509751603191861),(818,14093884498193834369118),(819,215421214167891416914290016281),(820,1035945575865442455),(836,5192928284428313593659592614863005),(837,1080994217999302828),(838,1135039063399170220),(839,1135037413527748780),(843,108203030288100962167349295),(848,96768366002309),(849,1116971876787429407),(851,1108018014988288207),(860,1144046262788341966),(861,1144046262788341934),(862,131957436235919),(863,1144046262788145326),(864,1144045712428351662),(871,111225344855152483302383633),(884,11363568183911840456729),(895,128150638416193211930918962),(929,140204444410049),(943,1144052860663316666),(961,96718234826099057001693229),(964,1720444884026638398),(965,1445725306757038142),(971,1153061708313116862),(972,7896021713497137275014),(980,13577312605488242360365),(999,1751936540138848260),(1000,93696436745360301518741529),(1001,1751958533056086060),(1002,1787965337157812228),(1003,1008912431551160473),(1004,1823994134176776196),(1005,77682782100701645718757512),(1006,9408663735841026490518),(1007,1769972931565568044),(1008,1032479775975929095683020595220),(1009,103670074928321627548999702),(1010,3514653),(1011,11843318661460032880688),(1012,20273120547284908781218140492195577876),(1014,96718677692073663508422681),(1015,9998612718994336612418),(1016,3318031),(1017,3481873),(1019,869296994006646920),(1022,3449113),(1023,3514649),(1024,3547417),(1025,9297875169613139968124),(1028,3318043),(1029,3350811),(1030,3416349),(1031,14056927951404959334448),(1032,3547421),(1033,3383583),(1035,3514655),(1036,3547423),(1038,262472305979671133941301526556),(1039,14905541226988472623148),(1040,9408965508355497377975),(1041,3252519),(1042,1062975419496824969),(1043,14352044320389790793794),(1044,14499618272979467206722),(1045,1783483730447679532),(1046,12876304794493026664514),(1047,1819512527466643500),(1048,1842030525603495980),(1049,14942340130748496445506),(1053,15369732229),(1054,42374274429366534194503241379519824028),(1057,3547445),(1058,38388006895667805359087654),(1060,3137847),(1063,3547447),(1064,3252537),(1065,9150584977888808198276),(1067,92368775725188),(1073,3547457),(1074,119687567288493311217205314),(1076,3318085),(1078,3252551),(1079,3318087),(1080,262470492332655769768214151186),(1081,124826092304153396034289690),(1082,14610298737421724516418),(1083,126035018231867610875183154),(1084,127243944051482240049889330),(1085,130568490055422470280331314),(1086,15503966423),(1088,3219805),(1089,77078245444448234050519202),(1090,2810177),(1091,9371954918371362455710),(1092,3514711),(1093,96717644530285399425548319),(1094,93996380822013768234164253),(1096,2393485283571957786742675004956694),(1097,1040432131384615062),(1098,3318105),(1099,3318109),(1100,864771401797632064),(1101,11437373172956055117849),(1102,1134987379439861884),(1103,129757741858853),(1104,1143994578694602878),(1106,12950091770787864870978),(1107,1080944183911415920),(1110,2292179711696774801765023678332960),(1111,3514721),(1112,963850593599782998),(1115,3416421),(1116,3449189),(1117,3481957),(1119,38388006967746293205008422),(1121,767558489956258394258014412822),(1122,3481959),(1125,103366241026201),(1126,819735405523927094),(1127,1035908187637710950),(1128,11843381716801477419039),(1129,100616052613267),(1130,684627416702812184),(1131,108203399286036679835312166),(1134,2393604140929220610521119093817382),(1135,3481969),(1136,1008886589873487968),(1138,17114833145),(1139,810728206269186100),(1140,657604719426961424),(1141,38388006967746293204910118),(1142,4422080338314117699579800034803847),(1143,9408979015304142626978),(1144,139103321735302),(1145,3434472669205577010997255577311419462680887300),(1146,15369633928),(1148,1157548814124654728),(1149,132506520920200),(1154,14130714927699797540944),(1155,1026920232789541001),(1164,139104932602039),(1165,136354073264332),(1170,127008022667411),(1171,7268841412844082880644),(1176,130871791421452713095258162),(1183,76775866424604137023193254),(1189,15369633990),(1190,1116993323170717828),(1196,945894393560867997995703713830),(1202,11474446833129337110590),(1203,93694961046367352297766943),(1208,93697322468302865973043250),(1209,1040455772025577641),(1214,119989097627488584571437060),(1219,77380624486822979638263982),(1225,1026920232789418134),(1226,711649014467035166),(1235,1031448573509214404),(1237,13245334269153927553118),(1239,9408979014204631015586),(1240,140198672515126),(1241,9408979020804250853545),(1242,1148522920622260288),(1243,127007553347720),(1244,91819959591047),(1246,76171218997795045942567068),(1247,11437274089914821238809),(1249,9408924972110828724393),(1251,106115020169369),(1253,10268770327),(1254,1148541615004549255),(1256,9445872513899875238061),(1257,131957302001805),(1259,14093884489946423025695),(1261,14093884498193632993367),(1263,1148555906575147164),(1269,77380587633869427754893516),(1275,106113409425558),(1283,1153060608935756001),(1289,9445746396615687790737),(1295,96717644530288698296041501),(1296,1040456870329131143),(1302,14020088509751603241019),(1307,1108007568822427798),(1308,12148080787),(1314,6752310062980900307046),(1320,12148048019),(1321,10268885125),(1322,9408663734191759048854),(1323,129757741736132),(1324,8449559153044570308740),(1325,8855473082259450224692),(1326,132506252247176),(1327,93091014645394101443600404),(1329,1144014365272825887),(1331,136349240836228),(1333,136899667083292),(1334,1843405),(1335,99517749076101),(1340,67704494910301063121977368),(1348,9372053975570247336086),(1354,14093884491595489198127),(1360,59847953106111429574983815),(1366,14093884494344268259387),(1368,1148557008100139191),(1370,135252682399907),(1372,9445881521098123124919),(1379,96716463916146683877261343),(1380,96716463916146683877253149),(1381,76473782579684604398510133),(1382,103366241099909),(1383,14093884498194169839678),(1384,14093884498192558907423),(1385,779213455983091866),(1386,1148524020670759074),(1387,1720444882952806462),(1388,2353039321721917269672125079879748),(1389,76167972019532010070442038),(1390,1148536116574019782),(1391,3383639),(1392,3383607),(1393,14093884498192760234015),(1394,3416445),(1395,1107986125593714823),(1396,14093884498193834369086),(1397,130857387319462),(1398,42540468506039465927846805389405028514),(1399,100617462030469),(1400,1153061708313116883),(1401,93696289450634738238152726),(1402,106692389477358200485765142),(1403,8302039248048467902494),(1404,2056412),(1405,810733703222796349),(1406,93694961032856553415680031),(1407,1153061709319864540),(1408,3383679),(1409,3137917),(1410,314474553190408551085338230815),(1411,689133764974657566),(1412,123709488226454),(1413,1720453),(1414,13614260143428863828028),(1415,2535603292889062664220725840937040),(1416,762606125262424593148619759641),(1417,139104931807296),(1418,1157562001754161216),(1419,1013397337601654920),(1420,869282149525799048),(1421,108203214782563847118823494),(1422,1148557007965921468),(1423,16980582625),(1424,1116981224716894238),(1425,2535581005434108737882547498123296),(1426,141295700901952),(1427,53199193175658590463164552),(1428,869283245211238424),(1429,1153054010859307228),(1430,1148557009375428796),(1431,2576175533993503016825790451154975),(1432,633902378027486230457500319903),(1433,2548021),(1434,1148518521434792086),(1435,17181360182),(1436,1148518522240098454),(1437,314471831225602389870454898708),(1438,968378385771675798),(1439,127008023134358),(1440,14093884498194169970782),(1441,15101214925),(1442,14093884498194169970750),(1443,9445881522749269713084),(1444,1107989974220185766),(1445,122060220391559),(1446,14093884496543291547703),(1447,1153060607929073872),(1448,1720413),(1449,8523220018653901873302),(1450,74356280534697629862477956),(1451,2629943),(1452,16577429685),(1453,123705595469974),(1454,9445818439364976648352),(1455,1153054010859290784),(1456,124826276857169123925016614),(1457,3023207),(1458,2039991),(1459,86441664383096057816621070),(1460,13171484234767120597040),(1461,262470492037476332793191841836),(1462,17181909207),(1463,17181909175),(1464,12617949331),(1465,968383332164452484),(1466,77076068480927015890075805),(1467,9445872513898734166197),(1468,9445881489758954447001),(1469,1802455),(1470,950367834143244420),(1471,1107989974219931795),(1472,139654620700759),(1473,77380587498732848208527522),(1474,16980263069),(1475,756693258352181276),(1476,13758939272),(1477,7121294490099581730973),(1478,3416373),(1479,1679517),(1480,139100503318685),(1481,855784546259771542),(1482,1148522920622260386),(1483,3137857),(1484,314474552120375780576875249695),(1485,2352920464364654436887582388551712),(1486,314474553190503135476223541328),(1487,6641553030194527731764),(1488,9076653868811560493191),(1489,11342733465),(1490,1013396238090027144),(1491,3383655),(1492,14093884494344469831742),(1493,9335052421375286984858),(1494,9408663735840825065607),(1495,17181958393),(1496,140204712927420),(1497,9445881507353287975065),(1498,38388006967746293205024816),(1499,127005405552775),(1500,9445818464105330745541),(1501,120957151789188),(1502,703187724824897537175839735820),(1503,968374537145335958),(1504,118208439959606),(1505,1085473624411127944),(1506,9445602257235269116061),(1507,3121461),(1508,309521885637763895933809172505),(1509,3121509),(1510,11400650854583918886972),(1511,14020097521897922011165),(1512,2040039),(1513,97020576938945859411132436),(1514,87421443293329),(1515,106389051217826614903808017),(1516,15385530382123178360885),(1517,2576175541550174941234547688718396),(1518,74356059200793093166407842),(1519,3121463),(1520,11806208974138932191257),(1521,314456417236916848212670988320),(1522,2576175539735826751411898984890400),(1523,11437553318590417379366),(1524,15369781412),(1525,309521885637763895933809229853),(1526,711652310518341665),(1527,9408974517204422500559),(1528,9445881522749001547998),(1529,9408979020254294057170),(1530,16980582593),(1531,9298240002969432588484),(1532,14130777986341454708796),(1533,93091568025198314727579684),(1534,15385147574505182167100),(1535,63145550647122476797166260155119534116),(1536,12282405028),(1537,139103590695117),(1538,93696104730989123407880230),(1539,2393485284176568275008929151631392),(1540,309521886338924824917369618461),(1541,14020097521899197399100),(1542,72846082459332233862955144),(1543,8855464076159572877366),(1544,37783433336941040001228877),(1545,2352920464969264934159934936088608),(1546,2352920464969264934159934936055828),(1547,77380144857956366622785709),(1548,1153054011731607725),(1549,77380550699847784177729740),(1550,1148555905367113890),(1551,2535603292888877994092713793224736),(1552,309521886043632799601534566432),(1553,139103322128580),(1554,38388006967726499579748405),(1555,869298644079460514),(1556,77077212197062438848536726),(1557,1085498366040080493),(1558,114852565098911131373248581),(1559,103366375415972),(1560,4259615217133407037068699517697311712884391967),(1561,314456417052422382028715196441),(1562,59489240650539215899052608955766726694),(1563,63145550647122476797166260155119796292),(1564,68009604521225754697244822),(1565,1157562001888608368),(1566,75566055071195379098968221),(1567,9408830389920510238877),(1568,12148162733),(1569,819754092590473241),(1570,864791196093325337),(1571,14161453220),(1572,8117414157133615865989),(1573,5866771764702901993526),(1574,96718677547956825762299933),(1575,702645111263600673),(1576,107598678099293235598630948),(1577,77378373722804218773110941),(1578,123705729687702),(1579,633902378470248625024578281678),(1580,314474553264218049226603929629),(1581,125909249327237),(1582,309519165997544756919495245870),(1583,9408965508355497320607),(1584,8117414157133750182035),(1585,129359674799147903906914324),(1586,1144031964371361887),(1587,1126035161940942995),(1588,77380144655277888233537695),(1589,7748456757111532208275),(1590,9408947493956987871391),(1591,7674552683927042113669),(1592,8117553784115428581533),(1593,14020088513050473963612),(1594,135254830145686),(1595,14020088513050473570349),(1596,11342708889),(1597,96718234826099057001496593),(1598,9298023809293577765020),(1599,93998262389909286474366996),(1600,125909249663140),(1601,1802309),(1602,1761476),(1603,96718677547953526690521113),(1604,92919404142745),(1605,14093884498192089227295),(1606,9187334333254019047577),(1607,1153054011731583152),(1608,113260906135695),(1609,1153060604975915181),(1610,14093884496544566927454),(1611,2150128559605231334346751075393563),(1612,314470926191642825358326612016),(1613,118207768846472),(1614,3137895),(1615,136905708282049),(1616,136905708413153),(1617,1121523316177813670),(1618,963857191877664901),(1619,9076811512392852299974),(1620,12617965749),(1621,118210789040275),(1622,1117010917370028164),(1623,139104932864215),(1624,1144046262788087982),(1625,314470321470415540720478142508),(1626,11342651415),(1627,108205022599515166275854434),(1628,314466089639638478173122199583),(1629,9408924951217087725728),(1630,136904097587350),(1631,14093884498192089145375),(1632,287236245327382478658266857508),(1633,77078356138407532808282274),(1634,1139516821281816738),(1635,886403456061535570322036416582),(1636,1153045214430601376),(1637,1153060607928934560),(1638,132506654990502),(1639,609136019573621941037767655577),(1640,10738671749),(1641,2352974934330993490893130210467860),(1642,9445602264932722991264),(1643,9335137974922383736992),(1644,1040435979809603759),(1645,75564874335441879278280861),(1646,1148524020133937318),(1647,1108012517093875847),(1648,1031448570488758405),(1649,15235195044),(1650,1153054011731746992),(1651,3166850113202627106908418604445470220431294481),(1652,132506654630014),(1653,1153027618216861757),(1654,1040432131183132807),(1655,5030428809146035426556830275846204),(1656,8855256897381701705751),(1657,7674638256169192398983),(1658,14093884496542821785631),(1659,314474553190408551085539557407),(1660,9298023808193663434908),(1661,125906229543045),(1662,1108016912255041711),(1663,1107986125795221654),(1664,2576145825245948775514051426123793),(1665,108203214782563847118823462),(1666,1040435979809628310),(1667,127007552766087),(1668,963870386419851397),(1669,9371954918370355814558),(1670,2576145825245690521095918101717009),(1671,100615380787239),(1672,314474552120375782775898505247),(1673,96718751334932020552007711),(1674,1148524020133961878),(1675,8781650092015765151889),(1676,9408924972108614082722),(1677,7637744759774295195784),(1678,132506252263560),(1679,77380587593326033307549858),(1680,77078097884006443927306402),(1681,9445881518900173586611),(1682,14093983877),(1683,103366241058963),(1684,100616052662425),(1685,1085494518889906311),(1686,9297978754048064987190),(1687,633902378211998707190869541023),(1688,9298194926832661831741),(1689,9445881521099733975103),(1690,1148518522441425049),(1691,9297978755151536250903),(1692,9445818439364506919072),(1693,815249400767201437),(1694,14093884498192089202719),(1695,125355601207437),(1696,940942028867007175288410374204),(1697,2040023),(1698,16712081633),(1699,14093884496544566927422),(1700,87971199066245),(1701,6752319063033396625460),(1702,8043748802220791185540),(1703,5172638446277990141194655717916862),(1704,9445881489758954578080),(1705,77380587377132908953485472),(1706,213310356627460),(1707,126035128867289459990429732),(1708,1080994217999302821),(1709,77380587593326032367927453),(1710,93696104730988573517668377),(1711,869298093987987519),(1712,74357424264358147099312296),(1713,111225344864159682825683021),(1714,77075699505508196780597405),(1715,1153060607593250939),(1716,968373436358566035),(1717,93696104730989123407650835),(1718,16644120592),(1719,1080994217999442092),(1720,9408956492909435797708),(1721,77380587498728999716487330),(1722,136349240860804),(1723,936862535100989575),(1724,2576145822524795756710762406862880),(1725,140202162667727),(1726,16980263117),(1727,16980336850),(1728,140204713115863),(1729,1117015317564457119),(1730,1139547059596484767),(1731,1144034165945630846),(1732,7674638256169058181253),(1733,9408979023552426025150),(1734,1026936175909552296),(1735,6383334645262242160775),(1736,115758115495227372037423126),(1737,107599010140684363347304516),(1738,14020097521898996146236),(1739,968387732626989206),(1740,14020088509750529499195),(1741,14020088509750529450013),(1742,1117010915759415428),(1743,7748672788607977055102741042888751),(1744,14093884494344268161071),(1745,1148557009039663292),(1746,9076766473646994022559),(1747,9408979023553701462238),(1748,11437233557518913232918),(1749,178126320082948),(1750,9445881516150924902576),(1751,107598678076773038438522948),(1752,389327891109150983242244042177918649106438),(1753,389329884951174371177438968872876080545810),(1754,130857387729111),(1755,1148550411634622679),(1756,14765711556),(1757,1876183),(1758,72544293960510362747142301),(1759,108312969494662),(1760,93091014604860055328292869),(1761,15503909014),(1762,74356870862035935812698271),(1763,14093884494345342009403),(1764,767558489734897463723427094553),(1765,1135030266031128732),(1766,9408979023553701355727),(1767,77380587633858430155210914),(1768,77380661434355418943291554),(1769,5192923330552536308345290353991842),(1770,123709689569415),(1771,631425591254550762235765325996),(1772,118211594346631),(1773,1148554260596318343),(1774,314470018906806646048475709472),(1775,76473265944715673285705885),(1776,1117010917370028062),(1777,1153045214430232721),(1778,129660762420795607546511374),(1779,9150553446643297149060),(1780,124826276771579287373799446),(1781,981897982156111924),(1782,15237582629114894598206),(1783,136354877857879),(1784,1144046262788169905),(1785,136355616866513),(1786,11474446839726003904543),(1787,2576175539735826751410799204818976),(1788,609133602644441514852582883474),(1789,17114800369),(1790,77380661402830224773333190),(1791,136354877710435),(1792,108505446021268330798006310),(1793,122408425186410819356295234),(1794,119688342092277903713206338),(1795,14093884496544365264951),(1796,15237582630764162039870),(1797,129659360333134167904780296),(1798,1148557009912430780),(1799,103366241140905),(1800,106115020128413),(1801,1080983771162443888),(1802,1393957207461124122863912534668262649907879961),(1803,2393485284176568275008928950386710),(1804,123708011389061),(1805,1080994217999302831),(1806,1761413),(1807,14020088509751603462235),(1808,1108003719927685279),(1809,132504439890055),(1810,9335178530961348853917),(1811,122609439654024),(1812,13960265861),(1813,855784545857036423),(1814,1080995317645164735),(1815,8523395679379461947524),(1816,12987449133546267705376),(1817,54709649410832983379918876),(1818,9445872508950931742893),(1819,1153061709319905485),(1820,14905446628856175190060),(1821,7895918079571503816727),(1822,2040028),(1823,1144046262788169902),(1824,67),(1825,132506252222621),(1826,1468220762757849127),(1827,1135030815786934396),(1828,767558491468895913001336619015),(1829,28317776302989068642133190450579977017154502541316),(1830,108203214755541699263078479),(1831,96716463916146683206115345),(1832,1144038015041675390),(1833,140202431144134),(1834,12148088965),(1835,14020088513050138124341),(1836,108313439436965),(1837,16712081601),(1838,1157565304919687264),(1839,756692158841544836),(1840,1157548813319348360),(1841,38387674912839417496821815),(1842,16711950529),(1843,139104933036257),(1844,14130768977492731273276),(1845,16711483446),(1846,10738671761),(1847,139104933036273),(1848,139104932864183),(1849,9335178533710866424028),(1850,16980385988),(1851,9445872513900143747292),(1852,119860593524904),(1853,815239503753060485),(1854,940872213290279993158461399100),(1855,14020520895449146540148),(1856,9445818459157528420528),(1857,125909249106053),(1858,87971199107207),(1859,87971601784967),(1860,17114800321),(1861,896308694622478468),(1862,7785255666367503343748),(1863,14093884491596093440062),(1864,9445881516150320652447),(1865,13577312602188096593959),(1866,2015400),(1867,2535588436701712375976671587041316),(1868,10738671751),(1869,14093884494345812033598),(1870,17181909223),(1871,52896666541324006669254792),(1872,14093884498192559169598),(1873,824251101457080452),(1874,117659019255833),(1875,92369178075223),(1876,135254360244374),(1877,1148522919883980959),(1878,140204712665245),(1879,1121488674715738223),(1880,92919471218838),(1881,314473646385435442613838397520),(1882,1148557009912316094),(1883,15369732306),(1884,1035925232349929606),(1885,2097320),(1886,1153054011597529264),(1887,2576168112700718207387145928687654),(1888,14765670533),(1889,9408663734191356371094),(1890,96716463925153332906426393),(1891,633902378470167539337812926622),(1892,314474552489265612859512143894),(1893,108314513285254),(1894,114362498031749),(1895,9445881516150320775343),(1896,1802373),(1897,1139543211977195740),(1898,1013431976714305681),(1899,1013431976714281105),(1900,9445818463005819134127),(1901,140203236540623),(1902,9445881521099398504670),(1903,9445881514501254799550),(1904,114852638899398225093468189),(1905,90720447963269),(1906,1876178),(1907,1040435979809603750),(1908,11342651542),(1909,139104932831421),(1910,9445872513898734166173),(1911,9445881516149314142367),(1912,1139548160517439645),(1913,1144031963700273247),(1914,139103322128517),(1915,1076486769141743812),(1916,1148548762367180998),(1917,8265145769249180598430),(1918,1108003719927685270),(1919,1148550411634393254),(1920,16711950559),(1921,93696437024583479422345241),(1922,15101173956),(1923,16980304077),(1924,136904097587335),(1925,19608019637851744244579809760379093014),(1926,136905372737751),(1927,14020088505352482988085),(1928,9445881507354093281437),(1929,132505044287624),(1930,115457101809195093984813111),(1931,1153060607593439420),(1932,138003609215111),(1933,96716463925156082222342169),(1934,123709487833223),(1935,93091568025198314727579668),(1936,1013431976714674336),(1937,96718751334932021088870425),(1938,136353804632183),(1939,1876188),(1940,1802387),(1941,77380144857966262831538351),(1942,6235738175223916200071),(1943,1876115),(1944,1076474674043977864),(1945,1013430876330262687),(1946,126034796609696959604080660),(1947,1153061706366836926),(1948,114362498228377),(1949,1153060608667254995),(1950,130857387614374),(1951,2576128490155799620174094440783916),(1952,93091826531819124884414500),(1953,1040457421293019305),(1954,711647912471830561),(1955,14905446628856040955950),(1956,11437508280944943357974),(1957,99516138307731),(1958,756690507694350397),(1959,5756032705080064180249),(1960,126035128795205474451865645),(1961,1482915),(1962,140204444664033),(1963,114852565098911131373150253),(1964,16711647413),(1965,107598678058758090038738980),(1966,16711590052),(1967,93696436884972440863948831),(1968,1720444884026613847),(1969,2576128491667288936085707345477676),(1970,139104932995287),(1971,1085460430070096008),(1972,262463237744553761983627837444),(1973,1802459),(1974,93091014645394101443641389),(1975,138555176222774),(1976,16710942774),(1977,92919739514919),(1978,1085469776657326242),(1979,72844643581776435227148424),(1980,96768365985945),(1981,92919739654193),(1982,1013398437381013534),(1983,860288145685758111),(1984,96718234826099057001693231),(1985,124809201172684),(1986,5192893615155299808382027172421801),(1987,77378373745318368619258013),(1988,8264965591174996852832),(1989,115457101795695841719599151),(1990,824254950418931862),(1991,564568666633107321234807562385),(1992,123707340349593),(1993,1116993323573371012),(1994,628947897750357090495676924070),(1995,1116979575516307485),(1996,136905372737719),(1997,7084410011351044702364),(1998,126456051982423),(1999,945861452287701431454964367412),(2000,132502493905041),(2001,1116980129031184516),(2002,1117016417277452433),(2003,1085463728806232199),(2004,1117016417612955807),(2005,77380144848943670346776751),(2006,1148554259388268703),(2007,2535581005434108737882547497992209),(2008,124825944730198056974729238),(2009,9371950409822926119070),(2010,716156463525953590),(2011,9297920205609078169724),(2012,815247201072857245),(2013,1035937327917416615),(2014,3023169),(2015,285869540317526062319312187462983346998407400711258167),(2016,125732638950776796537569302),(2017,111225344864161882049978405),(2018,139104932913377),(2019,99517480640669),(2020,54407528636407517608443956),(2021,172884213794315999365151217887529065201710),(2022,115457101795695838296924199),(2023,114362498097287),(2024,53174150287452250281214785597586472985),(2025,96718234826099056733184032),(2026,633901773896658352168423358673),(2027,1148554259522642124),(2028,1035945575193837702),(2029,127004733988935),(2030,136354543124689),(2031,2576128482599459764189059174686726),(2032,9371662145907978174590),(2033,107600485893726007131431013),(2034,1035927981732978822),(2035,8486322021958314688646),(2036,13577744987886713684072),(2037,936862535101046920),(2038,1116993324915409028),(2039,9150670551779823460556),(2040,2576175539736011340463570250334263),(2041,1153054009650970799),(2042,1153054011597365424),(2043,77378373691277921869865113),(2044,111225344864159682556985361),(2045,96718234970215894479208465),(2046,62871780364728738858016904),(2047,139104932995303),(2048,9408979012004332454045),(2049,115457101755155197461012511),(2050,633902378470253129172015087778),(2051,7084265880767993774144),(2052,2576145826151573220057150113767430),(2053,9445881522749001294014),(2054,6383316631413622808723),(2055,1121520014353891380),(2056,1153054011261837488),(2057,136349710696585),(2058,125909249466501),(2059,139654687866934),(2060,136904298528894),(2061,9408699760789754757279),(2062,314465182133594509959883964448),(2063,8264843959344669401113),(2064,15237582629113283747895),(2065,1148557008301424797),(2066,1153045214430617759),(2067,77380587633869427754893521),(2068,122105677222655503727239217),(2069,115457101755155196991250463),(2070,136904298184768),(2071,8437739917780722064221640073863206),(2072,1139510223205376162),(2073,819747499681521727),(2074,1040440926202380420)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722678,get4 s2722678 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722678 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11f281bc7090ef5 0x21bc22a4fd59faa 0x3f260878fc888ab 0x30ee5618c3b0e7d) (w 0xdb440f8d79105d 0x83c4794d7986c2 0x40e638d8a5f060e 0x16ba6bcd0291af1)) (q (w 0x3f14541503b903e 0x408c4c0503d9532 0x2a2a811c35f06de 0x27aa81fcabb1cce) (w 0x3f144f750418eae 0x250c821c55913f6 0x165c2d48e78a08b 0x41262948b84a08f))) (q (q (w 0x2c72825c3d32015 0x1aa4370504d91de 0x2d7c6e98cc50826 0x1eec2cf873b0a26) (w 0x332c7d486188d53 0x2a343dd8b211342 0x274457f4ccb9492 0x81419e49d18eaa)) (q (w 0x14545094aff840e 0x101481484089427 0x188c5f45029903e 0xf1e12f83c6a09f) (w 0x41462cb85a91235 0x3b0c1d385af1585 0xaa41384ec38682 0x414e5b28a8c8553)))) (q (q (q (w 0x156451250558ab2 0x35f448d5055a0aa 0xe8282bc70b0eae 0xbd44b98d7d1872) (w 0x3dfc1a087110e26 0x415c3bd87770522 0x276411f873b204a 0x2caa1d0c59f1ce2)) (q (w 0x3f520cdcb5f0336 0x415c221844500ea 0x39c41d090251f26 0x3c8c5614c398b3e) (w 0x1cec6e989b306be 0x66c61c4fd593b2 0x16ba0cdc59f0742 0x16cc1db8b011d36))) (q (q (w 0x30ec1af8b8110b2 0x374c4d98fd51656 0x276439d87610d86 0x6cc1a48e710b3e) (w 0x415c22c89728743 0x16ba4d9c77b206e 0x172c1db8f2311a2 0x281a468c1b30692)) (q (w 0x37443599001107a 0xd7c4688ac313a2 0x66c4d083a11366 0x292450b89d90e76) (w 0x2b2a0cdce710b3e 0x74c79990571b7a 0x39c41b781a51302 0x36f471241a58b3e))))) (q (q (q (q (w 0x39c40e98f3320ae 0x3b0481a43a18b3e 0x1c4438982f712e6 0x2e347c590388d67) (w 0x216442d86f71602 0x26040de8405182a 0x2a641d083a70e36 0x3dc0d281010682)) (q (w 0x2abc11f873b01d2 0x2e04561834914ca 0x27642cf86b31576 0x48447847119ce2) (w 0x69673889d9034a 0x15c12a82d51269 0x4f481c820b00aa 0x2e343fe8f8b060e))) (q (q (w 0x216c42e86f71602 0x6f42028c1510b2 0xe9c7bf89810e36 0x4041a083a11532) (w 0x2994557823f0e76 0x2aec561834913b2 0x3f720d2c1a51ce2 0x1d4760847d0a4e)) (q (w 0x1c440d243a18886 0x4f20d2ce711702 0x3b0c3fe87118a8a 0x3f440de805510ba) (w 0xa14145898104aa 0x1c6c0d2835f0716 0x2d4c54c83a71efe 0xe847c981010682)))) (q (q (q (w 0x276411f873b0d66 0x285c52483490b3e 0x4063db87a11ce2 0x1c2471f8e1b1595) (w 0x25cc2fb8b8908f6 0x299c6ba84611e86 0x41242cf823f0742 0x2344738836f1302)) (q (w 0x1edc56181011342 0x285c524819b0f42 0x3f1451841019ce2 0x40682290550202) (w 0x24640cdc5591519 0x25cc67e8cb0834b 0x1dec81b870d0c96 0x3fb21a0c23f0e76))) (q (q (w 0x2e4c19c86a10082 0x331420684130fee 0x1cec3548341070a 0x354c2cf904d047e) (w 0x69448c89d90f76 0xd063da8e9c834b 0x411408081a51462 0x696161881e8203)) (q (w 0xe2e21a843112e5 0x1a861b18373105d 0x69620281a50815 0x1a046be870b1ce5) (w 0x1e842f08aec8d53 0x3d1a359c7550e66 0x69681481a504ba 0x16ba12ec0611541)))))) (q (q (q (q (q (w 0xb9c18547f7876e 0x251c5b2895c8ffb 0x145423e41018202 0x39d242ec441107b) (w 0x61c34549198882 0xb341388ddf02b2 0x3184533418785aa 0x188c7ca8ca292e7)) (q (w 0x1cb412a82cd030e 0x2384120825505be 0xd7c1058c4918c2 0x16b44e2830b061a) (w 0x26843598ac2830f 0x9562cf8fc513b2 0xdb418382750815 0x11f421d8fa88d67))) (q (q (w 0x268449a85150c2e 0x1e1a4d9cfc50b3e 0x26ca550c84f1222 0x29240d381c71ada) (w 0x74c4b949b3951a 0xdbc15d8981176e 0x26cc333840906be 0x167c1d083451342)) (q (w 0x21641d98559151a 0x3e4524800315c2 0x11547a343a18202 0x368401984d30a96) (w 0x4f4204878915ae 0x6cc46885cb0326 0x222442c89110742 0x2b8442787ff102e)))) (q (q (q (w 0x18ec00183b3109a 0x4041a280f90e52 0x199a1d0ca49155e 0x408c22ac3b10366) (w 0x2a341d08ac304aa 0x9562ac81011492 0x40f431184451f7d 0x61c82486e70e36)) (q (w 0x6f4495897700f6 0xd1417281a7038e 0x1cfc58a87b311ca 0x40f21d0c7610e5a) (w 0x1b9c38d8fbf0c46 0x41240e781871892 0xb144bb892b0b5a 0x10241af836f00aa))) (q (q (w 0x1ca41d08667027a 0x3ffc81f834505ca 0x1ffc4238b8d0766 0x24445708859109a) (w 0x1ecc5488003109e 0x1cb439f8b1511ca 0x2720c3c0f90ec2 0xcc26980b10fe2)) (q (w 0x10240d287891b42 0x6cc2e58193027a 0x216448881871332 0x2b8442787ff102e) (w 0x2a1c00183b3109a 0x40fc3d98b151522 0x1cb47ff88e50e7e 0x3e4394876104aa))))) (q (q (q (q (w 0x2c62ac8101068a 0x24441af8d670f0d 0x226c38d884f19a6 0x24642e583c11532) (w 0x167c8268ccb1586 0xd044ec8a8d0f76 0xd142ac80b107ea 0x282a058c1010e52)) (q (w 0x1cb473381018ab2 0x2c682180b1142e 0x25720c3c49d16d5 0x3eca058cbd10162) (w 0x5c21741a58912 0x1124223849b0026 0xe861a48a4884ab 0x11267938a2111e1))) (q (q (w 0x16b43ab85271879 0x27642248a8c91a3 0x27ec2ac89810b5a 0x2f440588a1701c2) (w 0x167c7938a068163 0xcbe07c832e8893 0x17c6244848d0be1 0x39043e787f501cd)) (q (w 0x2f44058895c81cf 0x1fd6162891c8163 0x2f212ec44b04b9 0xdbc4484919813e) (w 0x1edc2cf8b5e9123 0x26ce2d6818492e7 0x28864ae8f7913f5 0x3632576c7372095)))) (q (q (q (w 0x3b925a9c7050e0e 0x2e4e33d844114ae 0x14ca5dbc0e51b81 0x30ee2cb8c398a4e) (w 0x2f0a61ec8ef2009 0x1c4c19c4c4980fa 0x1ec12c4ca38e0a 0x98413283f29997)) (q (w 0x4c219853887e7 0x95424d8017001a 0x16b477645398d0e 0x334e27186de8d0f) (w 0xe1466282d91f55 0x354e2e98edc870b 0x347a6b3c5ef1d21 0x13fc23d4d1f998a))) (q (q (w 0x165c2d486549b1b 0x1adc1eb8ede9b43 0x18540ee85f88d6f 0x370627e86149b7b) (w 0x226a6e8c5090c29 0x1c2c6114c7f98fe 0x14e479d8c229ba7 0x10ca29cc59f04aa)) (q (w 0x22dc7f14c238936 0x35ce71a8d729bbf 0x406a70dc2d11989 0x3a326b3ceef1ace) (w 0x3b4429a81410a52 0x43c084842e9c4b 0x16b47688e250a76 0x38fe03c847c9c4b))))))) (q (q (q (q (q (q (w 0x102c20282c31c71 0x362467988569ce3 0x20b42c64cf3839e 0x1a542268b1a8b1b) (w 0x14342808e788d2b 0x3a6e3498f609ce7 0x39c435083af1fa5 0x249c0a246a19066)) (q (w 0x1f423e4e9d8a76 0x3f44be4ec38882 0x3bb628089b692fb 0x3892601c70f1805) (w 0x14047fe4e25839a 0x1a263cf86889e77 0x314223bc44108ed 0x15243204f4385fe))) (q (q (w 0xafc26545498df2 0x3e5605889548df3 0x3cbc220903508f1 0x18ca222c44500fa) (w 0x11127d5c4b50962 0x2902222d04f0406 0x35f27d9c9550fae 0x11a40098c039806)) (q (w 0x3b0c61d847909aa 0x10ca7dfc44100fa 0x167c3544fc5801a 0x3f4607c80028d53) (w 0x11ca61fc527187d 0x39227e9c47d008a 0x38e441587d912fa 0x150c7474fd58752)))) (q (q (q (w 0x2e9c5808fdd8ca2 0x13fc285800c9fc7 0x3ff616186c89fdb 0xc8638787050641) (w 0x35663be8d590635 0x2d2611f873b1691 0x3ffe3d887b91491 0x40061b781c51825)) (q (w 0x14d2802cb1f13f5 0x1c145ac901b8ee6 0x40cc4ff50238e8a 0x3bc425d8d58a04b) (w 0x2e1429d870b0e26 0x1e1a25dc5ad073a 0x9426acc7530776 0x86c7dc82cd164e))) (q (q (w 0x1dc0ef800b010e 0x3bc6292854c964f 0x1d127dcce29085d 0x170430450298e06) (w 0x21d42be80e68b83 0x2af2819ce410faa 0x395a81aca8f0f7a 0x2c0448187850d8a)) (q (w 0xc2c59d88391086 0x1c8c3a5871905ca 0x17542c886168d8b 0xefc1178ebe9677) (w 0x1c1c66d4ebf8e46 0x1c8c7814cdb8e02 0x4b41c082d89e07 0x3352096cd3918d2))))) (q (q (q (q (w 0x1c0c5fb42ad855a 0x144c75b902685b3 0x185429385930eae 0x3ef436543818b26) (w 0x1b2e6a28a7c8b27 0x29344d28ac71469 0x71c0d98916958f 0x26440d8892299ab)) (q (w 0xe543bf41b199aa 0x115c2a64d398d06 0x409e45b8dae9f7b 0x3ef236fc4df0dbd) (w 0xe8450b4fbd8bae 0x1db281bcc450e62 0x1e223b4c7690dce 0x30fa2dfc5bf0d32))) (q (q (w 0x110431c476d8b32 0x1ac42318ef8987f 0x49c08f842ea07b 0x10145ab8f48a07f) (w 0x385a5abc3b317ca 0x1f2a70bc3431c72 0x1dfe3bf877d0eaa 0x23a2821c079123d)) (q (w 0x1e403989170212 0x1e60a481431d32 0x2cf21e5c3950795 0x1c4c25c504587a2) (w 0x8946718c5aa097 0x57e0af83a2a09f 0x5f60be83570745 0x36282ac57b090d)))) (q (q (q (w 0x14b629682f7023e 0x416638387130a99 0x21626b1c4f11ac5 0xdbc01b4ded9bda) (w 0x41761b88036a0b7 0x417e0f38383083d 0x383a63fc2e518fd 0x8243274e0f984e)) (q (w 0x270439c845d040a 0x11cc2c08fb8a0c3 0x3ee622e8739124a 0x26a2831c86d1055) (w 0x25064a08ba39746 0x173a832cafb1815 0x15e43b445cf914a 0x18a621b86290a76))) (q (q (w 0x2fa22d2c5a51e41 0x3322452c2090406 0x1f0c5af4cc98b3a 0x80c6404b5f8b3a) (w 0x1a3631a868d0412 0xedc4668dc51311 0x2c10380150766 0x81e1d382050022)) (q (w 0x82410182630d19 0x1f7c41b82c684c7 0x1a361dd8dc6858f 0x1564640cd431161) (w 0x4400580151282 0x44005801514ce 0x190c72286409b8b 0x387e2bd8e1e9c8b)))))) (q (q (q (q (q (w 0x3c866e28e651389 0x32c2833c5a10a75 0x1b0c325864f1eaa 0x1cb41348209040a) (w 0x1b22134cdc5138a 0x194c349874b161a 0xfc44e24b0d8cda 0x2c041d38dc69963)) (q (w 0x23dc3988ab50996 0x233414b82c3007a 0x22fc5868b1b0132 0x1a4c38f874b0192) (w 0x194c4e789bb03f2 0x22641b88269119e 0x4400580151e42 0x27846e28cb084d3))) (q (q (w 0x27747a988e704d2 0x9a6008800b002a 0x1b0c13482631391 0x98e6e289c5163e) (w 0x102a134c5910c31 0x126a467c2c5038e 0x3ada24dc59d0b22 0x98c53349bb8b22)) (q (w 0x98e00a800b0022 0x2726172837102c5 0x230a4e7c86d1c89 0x168429948c385ca) (w 0xdec1068f4093c3 0x146a58dc71b18ee 0x32c6239847900f6 0x11cc658860f0a65)))) (q (q (q (w 0x10c421786c30e8e 0x98c24584910866 0x2e62658c85714ce 0x65477c4b998366) (w 0x1a94384875b0eba 0xe8a0cac7ab1dba 0x37161aa826107ae 0xe0277cc23d04a1)) (q (w 0x269c5fb4f218f42 0x20ba7a0c473134f 0x337254ac81f152a 0x33761778d15009a) (w 0x22c25d6c1151759 0xa6a68ac06500e2 0x3c4214dc621053a 0x34658429d8f4e))) (q (q (w 0x375400b8e139c26 0x18c48c4f118a12 0x216c57287689233 0x408e81187469eab) (w 0x3e84135804d0491 0x3f843e483a303ee 0x3ba44e3861102fe 0x1c145ac853518f2)) (q (w 0x2f443a3874516ca 0x408c4ff821b042a 0x156454843a39436 0x19b44e3cabf1a8a) (w 0x18bc45d88ff0ed2 0x271a7d0c7170c42 0x10dc5628fa10ca6 0x14dc1af85790ee6))))) (q (q (q (q (w 0x1c141888b590a6a 0x2f4455487450e8e 0x16145b549c7953a 0x87410589c69f43) (w 0x2b0c1d189611436 0x271e04f80be8747 0x984141828f130d 0x18ae31587448507)) (q (w 0x14ea1d1c3a313fd 0x110452c4987805a 0x31426d80baa0d3 0x41a68348ee489b7) (w 0x304a835c5e5146d 0x2d6a836c71906e2 0x20e44c28ae112e2 0x298c8368bfb035a))) (q (q (w 0xb9438c83710686 0x3f840a14971946a 0x25c25adc1d91dc6 0x2b145b287450e3a) (w 0x40b45ad89a5163e 0x1f243a349718416 0x3b8e3b083f516b7 0x298c172834320d9)) (q (w 0x26940dc8b65146a 0x22444c2502d9522 0x1c141888b850206 0x1c9c3a2834305ca) (w 0x26945e88aa9146a 0x41be18f90169123 0x82c8168ac51122 0x10640a4489192e2)))) (q (q (q (w 0x3cbc115497184b2 0x134450824904c2 0x1d1c6a18d0912e2 0xbec0a2906f17a2) (w 0x2b0c4ff8891149a 0x3f82448c9ff00fa 0x1c140a28537005a 0x2b0c448807d0e8a)) (q (w 0x2e2c7c3489193fe 0x15641884971978a 0x2f164b08b8b8e8a 0x29347c3c7c11522) (w 0x40344504fe18e8e 0x22447f0500d9b1e 0x1c1475b4fe19586 0x261c806822b0e8a))) (q (q (w 0x2a444c289390b42 0x69c0e481bd038e 0x1bdc04c500d85f6 0x210c47f83090133) (w 0x19b462888bd1176 0x332c49c502d8e32 0x102c467822d0576 0x2e34570885b065a)) (q (w 0xb945fd80f91072 0x1d1451a8a810e3a 0x1c641a48b651a86 0x2afc562832d86e2) (w 0x82c54887bd0f66 0x40364b08747201a 0x4032837c55912c1 0x27fc4488fe1178a)))))))) (q (q (q (q (q (q (q (w 0x2a425e2cac30746 0x2a027f0c7b320de 0x3f862d68fe116f6 0x1dec806c7010e7d) (w 0x28d4531866706be 0x3f845b68a8116de 0x199e2d689610366 0x2934592900d0d0d)) (q (w 0x224456187610cce 0x3e1c3a34667934a 0x298c172906c8d0f 0x82c5b28b6d946a) (w 0x26944b081b30692 0x1a1e5628687149a 0x2db47cc832d157d 0xcb654881b30692))) (q (q (w 0x224456186670d0d 0x216c5b78ac68ccf 0xc1c5628b8d0f66 0x29341a4836f065a) (w 0x3841058a911cca 0x2e2c4d289610352 0x2f14333898512c2 0x2b0c1d189ff1122)) (q (w 0x16ac2cc800c865b 0x1ce42318ca68747 0x143e2ce850e8ccf 0xc1a343c0cf0301) (w 0x592448c0e106fa 0x14a429b41658ae2 0xdfc33a87688ae3 0xddc0e0840a958f)))) (q (q (q (w 0x17462e88a3696db 0x210c47f8099061d 0x1c6462888bd1176 0x14423d40998cda) (w 0x1b5c12b8fe7117b 0x15644b08f7900fa 0x2d943a38d431502 0x27fc315863b065a)) (q (w 0x166429a462b9586 0x3b9438786369717 0x168430b4bc58882 0x9dc13a8306994f) (w 0x6f40708c1484ef 0x1e12183c2e50686 0x2c04819842509a2 0x216400e80dd0072))) (q (q (w 0x41b460a81630b0a 0xd0c5f18df7080a 0xc1c391874b05ca 0x13461bb87190766) (w 0x3e1e1d8834315f9 0x3e6647283f1151d 0x2df27dbcfb713f9 0x3a640a48535004e)) (q (w 0x9e0f185a120ce 0x31e45bec6110e8d 0x3f863a287050a6a 0x36b2806cb1f13fa) (w 0x380c41750338f56 0x1a163428ff49c07 0x3fd624484930b61 0x296a837c07b123d))))) (q (q (q (q (w 0x41c64728a1b17a2 0x2cfc4eb811d1319 0x239c5008a090a52 0x283c0348b650162) (w 0x41c4366865313c6 0x237c50b88e51436 0x1b0c42c885f1602 0xecc7fd82c509ee)) (q (w 0xd045008c451406 0x28343298a0f16ca 0x2514714847b1296 0x28221a0c8e51436) (w 0x35f46a68b3f8ab2 0x11b44738c3b0a52 0x41c64a289ad008a 0x41ce22e80b11411))) (q (q (w 0x110423e807520e1 0x283c32989e3141a 0x28321a0c34120e6 0x194c6be84b514ae) (w 0x13542358a0f0a36 0x239a235c6c320e6 0x11e403a80691e5e 0x194c4f18a0d0882)) (q (w 0x135c28d4a57941e 0x2c45048f0710fa 0x17ec361846b14ae 0xd0450b446b815e) (w 0x115c006434188d6 0x153461d846b9a9a 0x285c506872f0882 0x3c1c43e8a0f0ca6)))) (q (q (q (w 0x11f228dc9ad0a4a 0x3b0c220834120de 0x283c32989e3141a 0x247a52bc45909aa) (w 0x252c1a08d4d8a02 0x194c4f18a0d1f7e 0x285a1a0ca57141e 0x300c6f54a5797a2)) (q (w 0x194c50684411876 0x146c52b8a0f0682 0x135c2598dea8683 0x327c501451b8ada) (w 0x111e2238f0494af 0x300e5868ceb1769 0xe9c3b28b0315d1 0xaec211842106be))) (q (q (w 0x1d2c38b866d1806 0x2bec5fc84249807 0x327e4248f5e9877 0x1c0c5a1844117ed) (w 0x3c163a28ceb8e0a 0x3d7e3a387bd0f66 0xb1448f81eb0291 0xadc056506f80e2)) (q (w 0x41c61058cc0856f 0x278c038906f04ae 0x194c0fc8d03045a 0x1ef450a8a5b0cda) (w 0xfc450d871f0e8e 0x280c7af8a0d0e2e 0x41be5e88a0f1cca 0x1ecc39f87051de9)))))) (q (q (q (q (q (w 0x2db277ad06f1432 0xedc5f24f559eaa 0x2b445818c72a0df 0x1cbc77850738e96) (w 0x41ba83bca0920eb 0xfc450d507986ee 0x41f65b28a00a0f7 0x1d2c2128afb1cd1)) (q (w 0x300c3968a0e9cd3 0x280c5cf8a570f82 0x3d7c50685fb1cd2 0x1cb683e907b0b66) (w 0x403c39689ad004d 0x434473472da01a 0x7e43284a57822e 0x38bc2258a0f173f))) (q (q (w 0x295e4d68a570a9e 0x263448f8afb1a19 0x2c5c0d381eb03c6 0x1f44f14b17828e) (w 0x278c15d82589807 0x352c50083b3176a 0x340c1168c03162e 0x283c52d865303f2)) (q (w 0x286452b8a090e42 0x28543e08a030f66 0x283477a872d0f7a 0x1d1c3d38a1b1ebe) (w 0x170c839472d97a2 0x296e57a860894af 0x1cc2808feb18dd 0x247c0f487c8962f)))) (q (q (q (w 0x278c27b874718f2 0x286c2dd874b1d66 0x282c3b0866d0bb6 0x194c3618a090e5a) (w 0x8aa601cbd1141e 0x7dc12c825705aa 0x110c24f8fc9045a 0x280c29b8b850766)) (q (w 0x2d943da87051402 0x1d1c03e874518f2 0x189c5e88a0f0e5a 0x3ba450c88e51436) (w 0x239450d85bb13c6 0x31be3968a0b1432 0x2862686c3b3093d 0x1d4464a4d4b91ca))) (q (q (w 0x21ac43688291c0a 0x273e4e7882a90db 0x1a5c5b582291ff9 0x358c34a8151029e) (w 0x2e14506896b0c42 0x15640c789451f7e 0x1c141a08a030372 0x1d1450585f30f6a)) (q (w 0x4bc46f8b1f0e8e 0x2444485890d1032 0x284450286931d1e 0x28645e88a0f0e46) (w 0x2d9450081030782 0x28244c685cb13c6 0xd066a58a1b1a86 0x28641a084291429))))) (q (q (q (q (w 0x2bdc59589ea8683 0x1c043828d7d1d6e 0x28643d9859f0e7e 0x25121a0c341031a) (w 0x10a450c4d4b8ab2 0x3efc6378a0c9c5f 0x38bc50a8559128a 0x28245e883411416)) (q (w 0xd0650c89e31a86 0x30d250cc3b31401 0x8aa61ac84f025e 0x2c047cf4c6f85a6) (w 0x2c0464a4e2f9152 0x38bc3044e699152 0x25ac48f858309ee 0x1d2c0d381e103d2))) (q (q (w 0x1d2c7174ef58682 0x33447e44e2f8682 0x13dc30481b7131a 0x3d7c82181489ebf) (w 0x16ec77a81431c5e 0x396c50a8d431412 0x3c9c6018a0c9c5f 0x28546a18e2f0af2)) (q (w 0x36ba601c3411cb6 0x300c6a54e2f8ca6 0x352e7448a169807 0x35460f08d511fed) (w 0x1e144888c351215 0x300c5044c358e46 0x21b64368e449807 0x300a77acba71602)))) (q (q (q (w 0x285c6a58a1b1a86 0x300c7328a0a9807 0x142c7404c03942e 0x3a0606887149a97) (w 0x14ea15bc4e5056d 0x13f46f5447188e2 0x3b72272c4b30b22 0x170c5974edd8f5a)) (q (w 0x13962728a0a965f 0x285a56ecaf115b9 0xecc7034f5f975e 0x1f7c62e84109c0f) (w 0xa946cc87631eae 0x1e24372871f09a6 0x2b945808193159e 0x22cc45588a91032))) (q (q (w 0x1d2c2e183b70c12 0x2d5c2cc8afa8823 0x26340928a011886 0x1cbc51b80e90822) (w 0x15e42748a11140a 0x3d7c50d85610a36 0x13940e48a170682 0x139459f8c031406)) (q (w 0x3c545b78a0089a7 0x1b964548b010682 0x3a408984111319 0x2844502872f146e) (w 0x1822208c5610682 0x104450485bb0dca 0x44c51b4411928a 0x16644b54b3f8e5e))))))) (q (q (q (q (q (q (w 0x134c2088d99838a 0x15e42748f5f1436 0x280c50b84e50a36 0x2ebc50d44119806) (w 0x300c50186e509a7 0x134a372ca1709ca 0x72c37286090b76 0x300c501857909d2)) (q (w 0x37ac6a68a1709ca 0x146c83b84b30822 0x10446f584d5142e 0x3c5450044118966) (w 0xd0439587311436 0x28045b28a1689a7 0x22bc6cc86088a37 0x15e42dd8f15121e))) (q (q (w 0x1b942ed8a1a8dcb 0x139425984e91bd6 0x300c5018a170682 0x1c3c5fb451b8a36) (w 0x2ebe77284410dcb 0x300c36185db0f91 0xd043b084e50bf6 0x146a208ca170822)) (q (w 0x104450a44e589fe 0x135483a441189ca 0x10446a18a0889cb 0x13dc5eb4411942e) (w 0x2856368877c8a37 0x283a01dc03b1c91 0x26bc8054bd78c46 0x19024d7c7a30e6a)))) (q (q (q (w 0xac43274d4d8896 0x1afc39c845d0c46 0x2bcc703464f8d72 0x1afe01e84ca8d73) (w 0x342a579c0731d19 0x1cd46d34d0b8912 0x95a6ccc6ab0bd2 0x41ca637c25918de)) (q (w 0x3344384da78b96 0x1cd469040cd8ace 0xbdc08f833c8acf 0x116c23b48718e7a) (w 0x409c46d447780d2 0x2d8e5b186c69a43 0x285a724c2a1105d 0xdd41e24e8d9a86))) (q (q (w 0x2d041518aad16d6 0x20cc42a874b0f0e 0x60e2cc81828547 0xf167478d0f12b1) (w 0x2fc242ac79f1c6d 0x1d543ca8dcf056a 0x77c04942b58f3e 0x35024acc0bf0186)) (q (w 0x3b12556c8b715ca 0x34843644d0f8766 0x35063498d218ca6 0x38de221903f1b85) (w 0x32768018c9d0ca1 0x172440f84ad1065 0x2d043c287650ece 0x210c58089031ec2))))) (q (q (q (q (w 0x3b163a587211072 0xaa27abcb970809 0x2462142c355050a 0x3844ba42a98a1a) (w 0x1dc7b34919929e 0x387e38b8e1e9ebf 0x3ae07580ef0fa9 0x3be0f285a11bc5)) (q (w 0x162e2c784810b15 0x163e39d84610489 0x32a2297c52f0add 0x34c682435586aa) (w 0xd64654435586aa 0x188c39d83550e2a 0xa44617435585de 0x90c13882230c6a))) (q (q (w 0x90e1aa80150c46 0x88c31a82910635 0x88c67e82708447 0x541aa82430c96) (w 0x88e17786230e76 0x10ba121c38b10ad 0x229a18dc63718b6 0xc6c11283559962)) (q (w 0x163c80a8242844b 0x88e1118623114a 0x90e39d84670489 0x67a122c26313a9) (w 0x37720cfc15b0baa 0x6cc4b142638b96 0xd6608a8cec8637 0xfba1c5c12719d9)))) (q (q (q (w 0xfbe1778c4114aa 0x119e49581b51331 0x14da12ac2550c65 0x167473c456f8a4e) (w 0x10bc23c46378b22 0x142c23e48a78862 0x8745eb49d58876 0x2f5e2208c3f0c66)) (q (w 0x30fe2c8859d1235 0x9120acc1590345 0x1e8c57641a399d2 0x33a62cf8da095db) (w 0x3c8235bc7af0d6d 0x179459f4ced8ba6 0x36862ce8dd0967f 0x4112331c7190cc5))) (q (q (w 0x1c8c6ac4dd1824a 0x1a36391868c9ab3 0x30f2064cc250191 0x1ee468f4c258f46) (w 0x1a563928694987b 0x2dba2a4c6ef0a91 0x17a456e46ef8f3a 0x139626b84e495bb)) (q (w 0xe12544cf531511 0x11147df43858f72 0x31fe1a28c7e888b 0x3ee2096c7c30259) (w 0x3d4c1f74205840a 0x806250820087df 0xea68fc3771ea9 0x1c942a3403b8e4e)))))) (q (q (q (q (q (w 0x6ae0d58ce68a8f 0x3f52151c6610545 0x144c8194ce78e4a 0x3c8634c8b409bc7) (w 0x354e3d5875b1aa5 0x40ca5dccbb91835 0x160c5824d199a32 0x33e61308cf8960b)) (q (w 0x3c8a5d9c7ab1765 0x3d4e6458f23972e 0x5227aac2750c59 0x29044ce8f6183ae) (w 0x3dc478a8ae31ecf 0x3d9a7b8c07d17a2 0x31e27b3c3c10766 0x2f3c4bd8f9f83c2))) (q (q (w 0x3ecc3da8a0f154e 0x3ece4aa85fb1482 0x2a4c7b8871717f1 0x1f6c1af8579154e) (w 0x1f418b85352046 0x29d438387050e06 0x2a9a5fcc7450e5e 0xdbc1b8897b170a)) (q (w 0x3ee465a81629f73 0x2fe450782e50686 0x28a47b387050e46 0x283e3a2807d16ca) (w 0x2674551816d1525 0x40346a28eb712f6 0x2a1430881e303b2 0x2d9451481a7141e)))) (q (q (q (w 0x1d143978a750e0a 0x2c0c7d94a0f98f2 0x39945538a851ee2 0x29d45078a410f6a) (w 0x25543a387450e5e 0xd1438c830a941f 0x1d2c6394bf985ca 0x1c641be8b10996b)) (q (w 0xd3c1a6832a9623 0xaa604682a8869b 0x381a14ec5a10539 0xd3e0de83b31eae) (w 0x28d450e8b9f144d 0xedc1314f679466 0x9a62ea826884c7 0x21027b8d00d12bd))) (q (q (w 0x6641f64e0b9c16 0x194c81a87468333 0x3e47b74fb38bf6 0x3ee653f900d12be) (w 0x2314427890d0d71 0x94a35cc3b31192 0x12a4364820b0576 0x82c18c4fbf8452)) (q (w 0x391c23984370c5e 0x3d247318fbf0ac2 0x15041168911109e 0x1a5434b8fdd0896) (w 0x22d446c86510c86 0x3ecc7f186b90682 0xecc1a385470c42 0x1c1c6758a331536))))) (q (q (q (q (w 0x1c94534874516ca 0x2a9c7cc8ac50d26 0x27f46a28abd17a2 0x3ee47b885fb162a) (w 0x29a66a1874714fe 0x381c2a989311221 0xecc37e86f50a3a 0xb941a18c148a3b)) (q (w 0x71c1628d0e9263 0x3dc62d08ed09c8f 0x56e0ad85950aed 0x339a2bbc5271375) (w 0x179c3ca45958652 0x42c56d47958eb6 0xb7c36e49bb95de 0x200c36081f70a2e))) (q (q (w 0x264c63c868f1fea 0x85410d84b90a6a 0x3d7467c87050e0e 0x37ec4de8f590e8a) (w 0x200e5e88a690fae 0x1d143a3872b0f91 0x29a43eb8803137b 0x26ee4dd8a329007)) (q (w 0x2b6e4fe88031581 0x2272673c7ad1b59 0x14d26d6c117021a 0x3ece2938f998b22) (w 0x2a3c4ee802715b5 0x5840ab8dca804f 0x27f21f5c52907d6 0x28e47db4fb998f2)))) (q (q (q (w 0x27f251cc1451dd2 0x36b24ddca391376 0x36b651c8c850886 0x3d647d3817f1775) (w 0x200c7e387d7137a 0x27f45608dad1a12 0x28e409f89bb063e 0x3ee401385fb13ba)) (q (w 0x9c0e68ada804f 0x9462340279f72 0x45c74248039a4a 0x27761778bbe9377) (w 0x3a5a51cc45b08f5 0xc5c18c835f0416 0x13043474adb8cda 0x3b0c4f142938526))) (q (q (w 0x1eac59544c1941a 0x2efe1628b6c9777 0x1bac1758c5d183d 0x58c34d86990afa) (w 0xecc07c834f16ae 0x6f41bb87210e96 0x35564138d549a4b 0x21a641788691b55)) (q (w 0x36ae1b282eb02c5 0x19b45748bd71419 0x216460f8b010cd6 0x280c0b184050dd6) (w 0x2f5e1a0874b1806 0xc9c7c58ae90469 0x8d63a58ae11602 0x217423d80511f1d))))))))) (q (q (q (q (q (q (q (q (w 0x391c15d891f0a2a 0xdd411a88590812 0xd54018806917ae 0x25ac2d08f291da2) (w 0x36ac1f88a1b1a4a 0x310c3618a051422 0x1ca407c8c031406 0x282c1a089e31402)) (q (w 0x2bdc30b42358ab2 0x26342d085150552 0x26362d08ed490bb 0x2bdc42e843f11cd) (w 0x25ac2d08f29131a 0x71c0d981bd123e 0x15645058235034e 0x25145b28c031406))) (q (q (w 0x286450d42358e5a 0x300c5018b6507e2 0x33f46b04235846a 0x8d611a900e887f) (w 0x2822396c4df1835 0x11f211ac2351d1a 0x3a0c52c485d80ea 0x8d408048e78e1e)) (q (w 0x14ca080cd431412 0x110423e841106a2 0x137c7ba8c2a923f 0x11ec6f5835d0ec6) (w 0x5fc0bd8ae50e96 0x66438b84110b32 0x2d4429a89091436 0x1cac63c8ee9141a)))) (q (q (q (w 0x1c04382870709a6 0x2e3c4de8b65123e 0x26b44f1807d0e8a 0xd0411a8a0b0ec2) (w 0x350c5048c031406 0x6664b58101128a 0x182438b84e90981 0x286c45785bb1876)) (q (w 0x1cc4395890f1402 0x350c504874509a6 0x7140b38101128a 0x6642c18c031406) (w 0x40611a8a0b0682 0x41920ccc1db0185 0x8d665386170af2 0x1cdc09285ed18e9))) (q (q (w 0x10460e98ca68683 0x9ec16344c18bc2 0x285a163c6c70d9a 0x12dc04941018202) (w 0x134e0f687d6896f 0xab462446c796ba 0x27043638c2709a6 0xab43e187d6855b)) (q (w 0x134e65d8100855b 0x3462363cc270201 0x144c7c246cd8a26 0xe461c88100923f) (w 0x24a24a2c4a71859 0x3fec7798eb103aa 0x1ecc1958a7101d2 0x351c7478a7f0dee))))) (q (q (q (q (w 0x217c425890d15d2 0x25ae1d987810e4e 0x112c12c8fe908f5 0x237c3218651045a) (w 0x1f43a3896b118a 0x194c393869313da 0x3fc073496b8c42 0x39e0b1801d01f6)) (q (w 0xec4172906d182a 0x3fe0d3814281f7 0xe0a4c6c59918e1 0x12bc2e743d587aa) (w 0x2d5c0bc876901f2 0x109442d8ae5101a 0xddc20288591602 0x552257c3470766))) (q (q (w 0x173c40580f91b56 0x15a42578585090e 0x2b845808d6b084a 0xd1c1bb840510b2) (w 0x35c2257c7230766 0x38dc23c45698bd2 0x202e6638c948b9f 0x39ea4d6c9df0201)) (q (w 0x396c55f413f827e 0x278e72d899e93bf 0x25fc2e183c118b1 0x1c8c0eb81e113c6) (w 0x1ed455e87c11516 0x396c74489df0e8e 0x280463c89f89403 0xd52500ce5b145e)))) (q (q (q (w 0x28167438a038212 0x2c143a387c11515 0x396c0868a0994f6 0xd544dd8a089417) (w 0xf046688e5b1416 0x3a6479781309377 0x281438b8a971b76 0x26ec4bf4a0999a2)) (q (w 0x40472d835f071e 0x396c5178a091196 0x50c50289e30202 0x2af474489df19a2) (w 0x232e72d8a0117ea 0x1d9c428834b1e91 0x26c0a8837f10ea 0x170c3a58e411d92))) (q (q (w 0x2cbc27684f30782 0x244440c884f0b06 0xd2e571890915ca 0x33c4279cd4314f5) (w 0x24cc4f1897f0696 0x7a40eb81e11516 0x2af446581a703da 0xfd45178a0117ea)) (q (w 0x277c72d8aab0266 0x29ea1a5cb651d12 0x156427948518ab2 0xd2c4ad8e651516) (w 0x26ee3a58bda9197 0x232a4efc0f51c09 0x37d478148cb9cb6 0x28061e08c7e93c7)))))) (q (q (q (q (q (w 0x2dca0adc5d502b5 0x5763ad85e302ba 0x28260f385a10c31 0x282e781884915a1) (w 0x283639a85e3146d 0x3212508c45b08e5 0xbdc1aa4a179d96 0x148617485209433)) (q (w 0x286e093811f06a9 0x2aea51bc5d71de1 0x12fc3474af79196 0x28de22b8a36960b) (w 0x2d7630e856d0c3d 0x10e0218041066d 0x47c65585d108d5 0x170c56745d18e7a))) (q (q (w 0x2f6e3318b6a97af 0x14d479489870865 0x9e013895e930f 0x102a168c2d10839) (w 0x1bdc79a45938b26 0x395a601cc2110b6 0x29a45474c278dee 0x3b447948cb0985b)) (q (w 0x1ac42318adc9887 0x3126288861e95bb 0xc2a638c3751061 0xf8c66c4c27984e) (w 0x22dc5728bfe98eb 0x6025ffc66d0e2e 0xdc47a9416582ca 0x1fde0d987f68303)))) (q (q (q (w 0x30da148c2910d1d 0x19b438b88b715ca 0x32ee7088100986f 0x50a663c3a91b55) (w 0x744be4a039406 0x48368163182a 0x1c641728729063e 0x3740834cf186e2)) (q (w 0x41e8008c15003a 0x2d362d986e71699 0x58a5edcc7717b5 0x34660818cfd8762) (w 0x32d2362c3b30d89 0xebc32c4bcb9796 0x1ac476f46598766 0x285e50b81009a4b))) (q (q (w 0x2e2a6b0c1131b2d 0x18a45ff4b8b8a4e 0x18a6572866d155a 0x341a556cc191d55) (w 0xc5c0804bff99be 0x17c6a48a02862f 0x40c0b1405f83aa 0xdc44c583b10372)) (q (w 0x280e39482e50042 0x2a5266fc5ad12e9 0xe458087d91ab2 0x83c10680dd10b2) (w 0x16bc2028be302c6 0x341e0e2836f2002 0x3f126b8c0f91c75 0x142628484fd1baa))))) (q (q (q (q (w 0x308a428c8511515 0x5ac72c4c23801a 0x3d344fe4d979a4e 0xa1c0494dab93ce) (w 0x384a143c0c3017a 0x31226d6c0170026 0x21247034c4983ca 0x1c8c37e86f50656)) (q (w 0x15f45b54deb8766 0x308e0098c229beb 0x36b2702c36f060d 0x4134708c5970b52) (w 0x213c7814add95ba 0x2f1c3b44e139222 0x25d457d866d1622 0x29fc53d8a3b14e6))) (q (q (w 0x15fc73e4e3785f6 0x1b161b886c49c77 0x307c836866b113d 0x272244fc3710e32) (w 0x2f1c5fc4e598762 0x39ee1be87190eca 0x18640fe85d31b59 0x38473d41fd9892)) (q (w 0x39ee1a189c89893 0x365273ecb65145d 0x3a163328e839606 0x2bec4bd8307141d) (w 0x1c645e880c90766 0x3c1451f4afb8202 0xdf44848ae51b2a 0x2bec520896f0cca)))) (q (q (q (w 0x29a47328bd10202 0xd3e1a3834e95f7 0x251a743c3471e35 0x2d9450e4e8d96ca) (w 0x198c10788689d2f 0x314475f8eb31c5e 0x1c6445b86930cda 0x2424572874b18ee)) (q (w 0x21a632986638cca 0x3434628842d1769 0x22dc1d987170cda 0x27aa216c6651212) (w 0x3ac675b8d0d9afa 0x25961d989651fa1 0x1b244378275103d 0x237c7228ae918a2))) (q (q (w 0x23fc7268b011172 0x32d458788f711fa 0x1a4c0fc86210e3e 0x21be3a586530cda) (w 0x13a4726c43715b1 0x3b0e03e8f3908f2 0x15242e28e631f7d 0x8b438b8621085a)) (q (w 0x1a5475f871f1a06 0x242445b81f90ca6 0x1a4c703890d11be 0x3b0c4a3894f0e96) (w 0x194c5cf844b20ea 0x390431087170cda 0x254a216c69316ca 0x2f44507842d1fc2))))))) (q (q (q (q (q (q (w 0x1b0c3b08f051e02 0x283e58f8c2c885b 0x344a216c5fb085a 0x9d47b14d13858a) (w 0x1b24332868d128a 0x23644868e2f18a2 0x2e9c46288b715ca 0x3b0c22586511182)) (q (w 0x1c5c33686531d7e 0x33ac51d8a3f0c42 0x2d943a28d43143a 0x1a4c58f8b150e96) (w 0x290452189490e8e 0x17ec5e886c3085a 0x256a13ace411cca 0x9d613a8fe11a8a))) (q (q (w 0x26e402886131e71 0x2d9419682571fce 0x10b63a3807d17a2 0x251631086530601) (w 0xfc413a842d12c1 0x39442c88c3884eb 0x361a216c3f108fa 0x2cac2c8859f0e5a)) (q (w 0x26e63de85131a3a 0x22d45d38f730c89 0x1c9c38b866d1c5e 0x2d3a322c6530c42) (w 0x112c3228c2d0f66 0x2f4455485fb08f6 0xe02322cabf065a 0x2da471743818f66)))) (q (q (q (w 0xe0453487170cda 0x14547288939058a 0x2aa455f865309d2 0x16442354b4f97a2) (w 0x2d3c3224b6996f6 0x10ec2208a9d1372 0x2934780842d086e 0x3ca2216c3f11cca)) (q (w 0x32f454046458b42 0x2a724dcc0e901f2 0x30b438d859f1d6e 0x1fec5c68bf90616) (w 0xdbc07089b9027a 0x4041728645130a 0x71c196852914a2 0x1ec03489391142))) (q (q (w 0xd1c216805500ea 0x293413a8f010bf6 0xfc480b83f11cca 0x31243368a3e885b) (w 0x213c4888ae89373 0x27225a7cf030782 0x9145b449c98766 0x149483a8f0d1686)) (q (w 0x28a45d78f6696d3 0x30e65b28bd1145e 0xecc7e88e0512e9 0x8d4481884f1872) (w 0x1684732876116d2 0x16446d6844b09fa 0x8d608087190b3a 0x31fc33a86731e7d))))) (q (q (q (q (w 0xdf40708c490b8a 0x2874523896f15f6 0x1c6411a8a431476 0x413a83f10202) (w 0x1d847808b6916ca 0x1684732842d0e96 0x16742c88dad098a 0x9241708258846b)) (q (w 0x11b467c828b050e 0x124429b8ecb14a2 0x39945e882351caa 0x1684122876116ca) (w 0x36b4270845b09fa 0x25ba11ac59d0b22 0xb8650e8a471372 0x248211acb7d0469))) (q (q (w 0x38da236ca2f119e 0x213c23682e51fa2 0xdc4605890310c6 0x1d2c3b0871905c2) (w 0x24860de8f4e85c3 0x289c4dcc71715b5 0x2d5a528ca2f1452 0x26e451f49219242)) (q (w 0x24844dcca41148e 0x5f47a580e914a2 0xbcc5b88c4106be 0x1a424882e10202) (w 0x11ec4a58e2900f6 0x9143b08b6517a2 0x21741aa42e18af2 0x116c11a85290a62)))) (q (q (q (w 0x16446d684fd05c2 0x9d473285a10b3a 0x8d67808b69085a 0xb8617283b31829) (w 0x31fa42ec4512011 0x8d471e4afb8276 0x2cac6d642359a8a 0x167c1c08da11b82)) (q (w 0x17ec11a8c2d0f66 0x375451c42359e02 0x1c5c6904b699b5a 0x291c51f86930cda) (w 0x3d9c5144b7d9482 0xaec5be8347145e 0x2df6225805104b2 0x30e638b862115b1))) (q (q (w 0x289c60786530d26 0x30e2607ca2f1452 0x28fc349866d0ca6 0x303c1a38a41148e) (w 0x1a45be847b09d2 0x14cc794843706aa 0x15e44dc4b7d9caa 0x26e41a38a509373)) (q (w 0x33ac81b8b7d0af2 0x1d145b287050e0e 0x29a46a28e6517a2 0x9d42168235163e) (w 0x13c477a423587e2 0x194c6398b0f11ee 0x188438f86930cda 0x2d8c436442d8e96)))))) (q (q (q (q (q (w 0xfe4216857f0bfe 0x194c310871f0cca 0x10b6349866d0e96 0x11f44dcc4371c5d) (w 0x3acc48484e9116e 0x19b43a586530cca 0x1b241058f7a94a3 0x243445b88df18a2)) (q (w 0x23aa587c6531212 0x3de412b82bb045a 0x83466048eb80fa 0x14da5b1c2c30ce2) (w 0x91a5bec44106a2 0xbdc19d833d07c2 0x3f62607cea310ae 0x16b47684c398886))) (q (q (w 0xe3e1c7810099d7 0x28da1c2c5070709 0x12348204cf98e5e 0x361e3298d929a43) (w 0x1c5c2168b031969 0x1d0c4ff8b51085b 0x27bc4fa89e90a4a 0x2f444f989f11cca)) (q (w 0x1d0e29e8e5b13f2 0x24243018ae51969 0x1a4c3a589db1d66 0x27b474489ff18ca) (w 0x27c4329866d0e86 0x39944f78bd113e6 0x180e5be8e5b13f2 0x275a3a1c5971a41)))) (q (q (q (w 0x2bd428d4d219c26 0x358c79f4af58782 0x180c5fa89fc9b27 0x368638585368c07) (w 0x3582702c60313f5 0x386c20f4d6188ae 0x3cfc1514e138842 0xe4c04742a3959e)) (q (w 0x12340e8898d0306 0xe4e08e854e811f 0x26363388fc30c59 0x11cc23e883b1d15) (w 0x386e22085330a52 0x39ca71bc5250971 0x39467608ecd0ada 0x14946bd8e371cf1))) (q (q (w 0x13142294e559ca6 0x27f43ef904710d6 0x15e44fa8cb5131a 0x114c6dd89f088a7) (w 0x18fc117863d1cc6 0x213c1938f49007a 0x23dc45a88d91222 0xecc6f4851d1d1e)) (q (w 0x16cc29e89e70042 0x1cbc75480e920ea 0x27fc349871f1c0a 0x27ec5e889f31caa) (w 0x1fd46ee403d8896 0x262c72881b3076e 0x4640928a1b1286 0x3aa429289e70042))))) (q (q (q (q (w 0x381483a85b30e5e 0x39544ff86930d86 0x4664fd8bd113e6 0x4644f2803d16f5) (w 0x1c6478f403d8896 0x27e475787c48233 0x3cac3c9445393fe 0xca4415451d8d5a)) (q (w 0x18fe2f68d2e8c7b 0x1f823c9cadb0201 0x1cc41f747e18e32 0x180c07480f913ca) (w 0xd461a884b895b7 0x39e2679ce7319e5 0x216259fcb3f1ac2 0x2cfc4a14d2f9c12))) (q (q (w 0x279c0dc81c91316 0x1e5473c4b3f8c06 0x3a0442b4e059dde 0x39e422f875b141a) (w 0x35ec2218e550c4a 0xd445e885251b76 0x39e2506cc850e5e 0x14ba704c56d0bd6)) (q (w 0x41d442b846b01a2 0x1cbc4d48cbd1e12 0x215c1af8d969ca3 0x41740208be50202) (w 0x1394271847b076e 0x39e4235898b1dfa 0x27e4728856d1c12 0x27c4312871710de)))) (q (q (q (w 0x28344ff8dbb0886 0x14946428b7b0af2 0x8429e872f167e 0x27cc4fe89a913ea) (w 0xd4430189e717a2 0x1e3e3c7873e89cb 0x17ec2f98e5f1d4d 0x1e3c38a486f93da)) (q (w 0x2836395852901a2 0xb8c177896713c9 0xc0438a88470202 0x10dc298878f186e) (w 0x215c329804108ea 0x37ec506898b13f2 0x84437872b0bde 0x15e44f6860313ce))) (q (q (w 0x252c4f886210c4a 0x2f444f984d709ba 0x21be5798ea68bdf 0x24585844308ea) (w 0x27b44d485ef0013 0x222f7c4d709ba 0x14a443740099352 0x21be4d4853708ea)) (q (w 0x137423d80671d4d 0xbcc080496789ae 0x1c54329830105e7 0x1cac6fd878f13f2) (w 0x27cc310860313ce 0xdc47f8478f97a2 0x123c1f589e50202 0x215c3c789ff0be6)))))))) (q (q (q (q (q (q (q (w 0x21bc21b853112ce 0x189438b85ef0012 0x2f444fe894b13e2 0x13944f6860313ce) (w 0x13742fd85b10af2 0xd442b68e7909ae 0x26a4579847a8013 0x15644a184d709ba)) (q (w 0x149c73c85350a52 0x27b41a880090a6a 0x2d4c3a2400989ca 0x1e6a1f5c10116fa) (w 0x1c2c38983a7087e 0x10dc42d8537080a 0x194c4f283010c52 0x27c44fc8a030c42))) (q (q (w 0xdc40dc8b7d1bf6 0xfac82e89ff0e56 0x279c5e889f31316 0x215a21fc0210c06) (w 0x14a44f28ae71da2 0x160c29a80fb0e26 0x15644a1843f0af2 0x1c6482e89ff0e56)) (q (w 0x262c0dc83eb06e2 0x1c9430189e70042 0x2daa07dcbd113e6 0xa6c47f82c3145a) (w 0x216c46088bb0816 0x194c33686291b5e 0x352472f43eb8e2e 0x27b400480fb0286)))) (q (q (q (w 0x24740d389fd09ca 0x279c0e489430396 0x2e2c73c443f8c06 0x13fc5568eee8a63) (w 0x397a2f7c6ab0f4a 0x4040a481431006 0x1fd42948cf28e17 0x10dc20585370576)) (q (w 0x194c314830110b6 0x17bc4f889f90c42 0x1c646fb89ff16fa 0x34a44f2870b06e2) (w 0x27cc4d48021170e 0x63430189e717a2 0x14c4753849302ce 0x27b400480fb06a2))) (q (q (w 0x10fc0c889fd09ca 0xe9c64690248603 0x287a298c60313ce 0x27fc63285311a5e) (w 0x1c9430189e70042 0x37ec5e889f313da 0x3ec0808ea51286 0x18f2298c9f913da)) (q (w 0x1bdc3a78cf115c2 0x30244f2827310b2 0xe9c1f28eab143e 0x8439587a51c0a) (w 0x2f444f989a913ea 0x9ce38c860313ce 0x27fc6328c3b1cd5 0x14c417d871904e6))))) (q (q (q (q (w 0x3ec30189e713f2 0x2f3a139c96913da 0x27c2298c6651606 0x1fd468f866d16fa) (w 0x279c010805f123a 0x9cc75386c30c06 0x10fc18089691b56 0x27b400480fb0322)) (q (w 0x180c4fe835109ca 0x3ee65481008013 0x30240e286f71829 0x34e2139c71906de) (w 0x38435943018f72 0xe640804351837a 0x85610a81008733 0x40217cc2fb05f1))) (q (q (w 0xc640804315862a 0x88611081008633 0x40219fc33f0201 0xc74080438d871a) (w 0x10fe5668100863b 0x40210dc21b0201 0xc4c08042ef85de 0xbc617881008627)) (q (w 0x89a10ec21d0201 0xbec115422785f6 0xe761ce81008457 0x4021cdc39b0201) (w 0x1f6c08045ef985e 0x1ace17d8c448c7b 0x4023c7cb910201 0x30040804387870e)))) (q (q (q (w 0x1fd669a81008fb7 0x402401cc930201 0x31f408048579882 0xe261c4810090df) (w 0x4023eec7dd0201 0x33ec080494b99fe 0x280e671810092cf 0x4021d2c2fb0749)) (q (w 0x1e640804a0d9ad2 0x241e48381008f33 0x402516cd3b0201 0x3b2c0804aad9986) (w 0x2b9e5bb8100959b 0x402537ca6f0201 0x3d2c08049939326 0x296617d8a58967f))) (q (q (w 0x402326c64d0201 0x3d740804b539c6a 0x1f5e3eb810096ef 0x402577caef0201) (w 0x2a240804495892a 0x2e1e68281009513 0x4025c8cec70201 0x224c0804bdd97ba)) (q (w 0x30066b281009127 0x402617cf9b0201 0x2dd40804b7196e2 0x30ee719810096eb) (w 0x4025accb590201 0xf9c080465f8cbe 0x310680a810087cf 0x402622d0310201)))))) (q (q (q (q (q (w 0xbec7ca4b499692 0x32366b9810098fb 0x402593cb270201 0x413c08043ab8756) (w 0x4b609681009927 0x2c2654ce0f0201 0x12ec08040b185f6 0x2eb65d681008977)) (q (w 0x402661ccdd0201 0x89408043ef87de 0x31be17d8c6e844b 0x402111c2230201) (w 0xbec47349dd93ba 0x311e623810091cf 0x402013c0270201 0x349c08042ad855a))) (q (q (w 0x4fe09f810099bb 0x40217dc2fb20d1 0xc84219410195b6 0x40c72c43218a52) (w 0x18843498e4495b7 0x48408d88b099c7 0x16642d58dac99e3 0x33ee72d8a7a99e7)) (q (w 0x10b4539844105b1 0x293c53b85790b56 0x1b0c1888bd114ea 0x17fc3314cff8ec2) (w 0x194c310842d15b2 0x10dc2208a730cda 0x293c53b8cff0a66 0x2f4453a86930e0a)))) (q (q (q (w 0x29c4331c3110e32 0x25c43da87c114fe 0x2f224b8ccfb1382 0x29fc5388bc98e96) (w 0x25d43a387b50f82 0x34844cb89ed12e2 0x33ec349834505ca 0x1f061888bd114ea)) (q (w 0x1f063e08e6514e1 0x25c611782bf1865 0x3e62619c07b1dd9 0x8d44a14cfb8a52) (w 0x399c5344cff92ba 0x1e842244d058e56 0x3b92224cd051582 0x1d845d746e58dca))) (q (q (w 0x2c2a5d7ca6d0892 0xa40bc80e1188e 0xa605e828700fe 0x138455289b908e9) (w 0x2a6455d80291866 0x1e4c55240299302 0xe9c51882ef1692 0x2efc7d783470692)) (q (w 0x22e44fd8029126a 0x240c47e88631022 0x185c2bc8c3f0ed2 0x2a64336871714da) (w 0x26040de83771576 0x26b462f40299492 0xd1c1a486911462 0x216c46d8bbf0d92))))) (q (q (q (q (w 0x26041bb866d0c52 0x246a03fca49058a 0x116423088a719f6 0x11f423d8aa50886) (w 0x24d40f8807f0ca6 0x14d23c9ca6d1fae 0x27ec2218c3f0642 0x246a190c47d1dda)) (q (w 0x29b44dccc3f1ed6 0x2b6434888829867 0xd2427c82ef10ae 0x1bb441483eb10fe) (w 0x1d942c2857d0e92 0x38bc45d88ff0ed2 0x6f41bb866d0e2e 0x14da1f5c6210ca6))) (q (q (w 0x11d430884df15e2 0x13141f584370a76 0x216c5f08a311866 0xc8455286530c52) (w 0x1e4c05781db1342 0x33fc12285fb0052 0x3f5c55d8a65155e 0xddc5d78a9914da)) (q (w 0xa62248a491302 0x2082190c0af1ad9 0x28c41d38691135a 0x2f8420386c90692) (w 0x216c46d89a1177e 0xddc336862900fe 0x29241628981037a 0xe9c5a48a3080ff)))) (q (q (q (w 0x2efc20383470692 0xfae16281bd06ee 0x2b943b485791e51 0x1a453383eb10b6) (w 0x194c4fd8aa500ea 0x3f5c190893500fe 0xddc54c866d14da 0x26e203fca491302)) (q (w 0x33fc03f802909fa 0x112455d8baf14da 0x38bc5ff8aa48053 0x1fe3368717116e) (w 0x2f841d38ba11461 0x1fc42d89fb080e 0x1c3c28484c11342 0x310c5c587050e26))) (q (q (w 0x14ec21b8f290a6a 0x3b5c49a82c5038e 0x29245368fd70b42 0xc86389831680ff) (w 0x1fc1af83710a6a 0x91452480290b42 0x2aec5d78a9919fe 0x1f940d540298892)) (q (w 0x31fc5fc83bd1082 0x27ea03fc37d01c2 0x2abc03fc07f1952 0x131454c871714ca) (w 0xef60f789350d6e 0x1dac1af837d01f5 0x2a9471788bb11fe 0xf4c55c8d250e92))))))) (q (q (q (q (w 0x19b421b83bd1462 0x18746e085791302 0x30cc51b8a7d09fa 0x3f5c5048a990e2e) (w 0x11ca1dec7af14da 0xef46d0879109be 0x30cc27e8abb048a 0x3f5c3d7865b1342)) (q (w 0x1fc53e43bd94da 0xef439b87351462 0x18742bc81ef126a 0x131427e8dc10d6e) (w 0x196c4c089a11866 0x1c5c01487af1412 0x2abc5328fd71532 0x29b42248cff048a))) (q (q (w 0xbc438a4029975e 0x216c5b6407f8eba 0xa61f8802883df 0xc521dec4fd1e21) (w 0xfae3b5820b06be 0x233a224cb751691 0xdc40e382c51806 0xa9c15780c28983)) (q (w 0x3b9227ec38703ca 0x11f402282250e1e 0x235a112c57108e6 0xd94638465b8dda) (w 0x15343878eda8ebb 0x40b23b5c45d0e72 0x29f23c9c37b041a 0x1a7473147af8ab2)))) (q (q (q (w 0x15ec2438e4b0a46 0x1d943b38e3b0cf2 0x128a291c6210e96 0x64c1bc8033012e) (w 0x205c5db830b027a 0x21340a68b8d0ffe 0x246a34ecf0b108e 0x2f3a2b6c56d0966)) (q (w 0x35ea410c5830606 0x2b9461348d78a4a 0x1fda4dcc719171a 0x2b0c4d0895d0742) (w 0x3c0c5998b109413 0x2684560834505ca 0x257451889811586 0x4f402a8d1c946f))) (q (w 0x325a55cc84d0ffe 0x3c2c0c9878d054a 0x1d2c33c8677019a 0xfac31840cd8782) (w 0xa9657288b70e2e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,11437553318590417379350),(2,1769950938648330244),(4,138555176583265),(6,119860593524869),(7,963870386419859607),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(16,1376313),(17,7674638256168252850309),(19,138546787024920),(20,140203840512152),(27,4685909879624235917343),(29,7261870192367526728186649626689543),(30,118208775200839),(33,104465886683271),(45,262460819450183652363227676676),(47,131952066896017),(60,87971198124048),(63,9408947487359112798260),(71,8080543186434577793156),(75,389300641935207681905832873525591345864708),(76,309519165776233357734404456468),(77,389300641935232441916208542080267184160785),(85,131401304367238),(88,1139537709519003701),(91,673467491848248150193405566990),(100,38388006967746290789048373),(101,1071983717189468310),(102,86399650105265189868962719974876113917084011017266697576952643891826480300053),(106,1153061708514320560),(107,1108007568553951367),(115,10779299433934358609316527681843013485578617552917),(117,14647012049144898576388),(119,140752589136017),(122,14647012062339038109700),(125,12617965620),(127,10268885025),(128,9187235201277000622103),(131,5825745083067565227783581841853048908484777320433614107893766),(140,93091900066591641499508756),(145,999917328669073543),(150,72846082535898376337350708),(151,3449191),(159,689133765310586932),(172,67102393593621030745907342),(173,9224385467181551575197),(174,631415919036265032420110344324),(175,623979815212817127169307402387),(177,2393485284176568275008928950255638),(178,547226323740569427308912459916),(181,1085498366040055973),(182,2576175538829464527169595507990557),(183,725163659088871452),(190,9298154414233064145051),(192,314474552120375780577210785817),(193,986376289995956364),(195,507587455961990950708201242668),(200,2039901),(202,77077913371531361771659426),(203,62870636590030026458628232),(204,68009751991578509574258824),(205,136354474942489),(207,68010157743385838343037070),(209,15503483006),(210,1144036915261579422),(213,386578382959305066761281567924922548912145),(216,864777999537676313),(247,125732897218704626883469329),(252,108505778346419773397311553),(253,1153060609606516893),(254,633902377990565719612000018577),(255,96718751334932021088878623),(256,307041169708493862060008423452),(258,8523364151436378431641),(259,9076766447803705073727),(264,1315079681447600132),(265,1116993323170594948),(266,95119098552372),(269,92919806599220),(270,125905424130100),(272,95118292983860),(273,127008962437172),(274,8855468594057616572468),(275,774711505958502453),(276,279807395833728110513388732462),(277,1026915284114505781),(281,1324087980348203014),(282,16711950505),(289,1040455773166428295),(290,1966243),(291,1035923583082487942),(292,1035927981531652230),(298,1062975421309206734),(302,51083240913905368058355783),(303,1806001728584532012),(305,314470018648552225717470101535),(307,96717644530288698027540505),(308,1153045214363123871),(310,231979223474086450316355096172058013672210891461009412),(311,32038674276312695781498884),(312,102266259734690),(313,309514328670826707031288946708),(314,136904298536984),(315,11363446580124563382292),(320,130870204740245898366582796),(321,9445877012551230136485),(322,105016045478050),(323,515044717463179285298995593348),(328,1135037413527748797),(329,138554371768461),(333,59489443474633438990124932787111059488),(334,1148554809277931677),(337,34894767858756205590257700058195897279868710518814),(338,69289619858720075916241357908323369012),(340,7563885733583007129735),(341,1040457420286337199),(342,72845676707532602547552308),(346,77078356160951921304895650),(347,131402243891334),(350,2576138394884560044429112944885777),(355,61146779990770191806619569453269368848),(360,9445818439365111021743),(364,9298271534214339461316),(368,2576153241400134782323466004856852),(374,11437373172956122243091),(375,12282388532),(376,12550823988),(377,12013690932),(380,837769598262722613),(381,125905356750901),(384,1139543211641413805),(385,14056855885013754445856),(387,287221736446443472858439196697),(392,136905774579798),(393,103915862663220),(394,103366039732276),(395,12617924660),(396,11946721332),(397,5829873724570430832665),(398,12617809972),(400,14161510452),(402,93091900089111838659616788),(403,11437260579666835849238),(404,93695551342177711003418671),(406,17047003262),(407,819741999438700567),(411,104465886920854),(415,1107989974219931700),(416,140202162446495),(421,136902150922352),(422,93696104726487173115076630),(423,314473646274561299195126587417),(424,792374714829082662683344609305),(426,131951194325124),(428,1040432131183157383),(429,5152281742740121736583994464714894),(448,1139547610023706843),(449,869298643609600157),(450,626470506366829754536063942801),(451,851275997957562420),(452,1139514621251829812),(453,1040449723704950919),(454,106115557072948),(455,106115556941876),(456,139101174472756),(457,999917328065093779),(460,103915459944500),(461,139100905906228),(462,139100905775156),(463,1842008532686258180),(464,1116998264529788953),(465,121509860581509),(466,1135011021691519029),(469,11945877556),(478,131956496613585),(482,7748766888976957276835357435682910),(483,311992928758686608703401328670),(484,869299743725289634),(485,9334921801041160978591),(490,7121303503895436451997),(493,860288146021327007),(499,42374274431837276079937585243319713844),(500,1153045214429700129),(502,1144019871287656606),(503,1107991073731559476),(504,17114800353),(505,1144019320927789214),(508,14093884496543895789647),(512,14429905031),(520,1013431975908991133),(530,14093884498192558989367),(532,16980582641),(533,1153054011597381808),(534,21104030014092485154350856367713730626),(535,887298196832829572),(536,896305396087570564),(537,950348591616016516),(538,124804368744580),(540,178125984538628),(543,103365435498548),(546,1139536614168797337),(547,15369773261),(548,77077544220446315114635316),(553,77682855991268429306069103),(554,26296534923593984560586777),(562,999917328669024391),(563,8264852992934283845665),(564,1035945575865442438),(565,981902929958592674),(566,6490965339398829265720892677603353),(568,14765662345),(571,1031438677770051719),(578,1761373),(579,15053020595190753755202),(581,923326993851793540),(583,100615985537171),(584,932334193106534532),(586,135802303840308),(587,986377388634980484),(588,14093884494345342033979),(589,123709890871459),(591,38387564200851427920691238),(593,2435051291319650533380),(596,3969690555134157295794631275832246199942234148),(599,95044101629416455944657294607261976236796273777385492),(603,941346890590560388),(604,1720525),(605,1139542662422175796),(606,108313439240333),(608,20771540473460426381845660613059182609),(609,1139536613564719249),(612,13577312602189103489072),(613,32038674285319895036256262),(616,314474552821352054828417941533),(617,9408924951215812640820),(621,7637744768020833730696),(626,1135044009724805217),(633,136905304703062),(637,277330608654923736974124138512),(638,4564057201005875482563798098837556),(644,8302016733900568805522),(647,1153054010859167904),(653,106389641527148872808505361),(654,633902378359595188228338614447),(656,1032478869355459468289835966483),(657,92282312810183649284710162488563033141644064414161256341876480842460829990916),(662,118209782169747),(663,9076816019291618295955),(664,314474553079777631738687561757),(668,9445872502354197823694),(675,314470925933374893678213390389),(676,108202919607636519708975187),(679,122060220711062),(682,140202162249863),(686,1148557009912447198),(691,77077913330993465621053602),(692,1148554259388358860),(693,126035128804232467466305562),(694,1117015317967151310),(695,1794244),(696,1605779),(698,1794203),(699,15369773275),(704,1108003719927357575),(709,1567320846489067548),(710,307041169708493860410606764060),(711,127008761110663),(713,2292184664665230442980263334379552),(714,28317776302992558027903688022739890441053253287940),(717,1139531116677685405),(721,1148557009844699232),(722,1013431975707672733),(727,21103847425351937794003856275733217300),(735,14093884491595690663998),(736,106389051208812818512216095),(743,8523364144837630902408),(744,8302003219251651166355),(749,2089209),(759,103366375276596),(760,1008928926440464542),(761,1144037465621446814),(763,130857387475110),(769,16711688360),(781,633900261816956547207403921565),(786,15436906723),(788,15385147569556574478396),(789,139654150996065),(795,123709890871464),(798,77682782100701644913180724),(799,633902378211998703342578843807),(802,15100780691),(803,16980304029),(806,125905423982644),(807,9372026984762030350542),(808,13208440776058035019846),(810,1008926177124515936),(811,38387896242220013063675951),(812,2251609940124150302693580440264748),(813,13208422760010325221414),(815,16979828788),(816,1720444884563615838),(817,41377231653863400271483320091592286261),(818,14093884498193834369118),(819,1040455223410835663),(820,1035945575865442455),(834,1153054009516753069),(835,6936696433976968110220),(836,631425893485965129096285642909),(837,1080994217999302828),(838,1720444884026351671),(839,1135037413527748780),(842,108203030288100962368938063),(843,108203030288100962167349295),(846,1048116474895722361729850396598291753165754532174266645593147217985556),(848,3568273057008844520987282489614879135558271005),(849,1116971876787429407),(851,1108018014988288207),(852,139104395993293),(857,864791187838902297),(859,1148541613930717359),(860,888879335955602834946219499542),(861,1144046262788341934),(862,131957436235919),(863,32039153918684608174850087),(864,1144045712428351662),(866,314474553079606472410241867796),(867,869298643609600052),(869,132506252394582),(870,9408924972110761697442),(871,111225344855152483302383633),(879,77380144848943670346965168),(882,1135039062862299332),(884,11363568183911840456729),(887,140204713124023),(892,2292174748148151892795913272614918),(895,128150638416193211930918962),(901,756692709000028212),(904,693275137198014489384867495944),(918,633901471333108000992504938695),(929,1153060608935755995),(942,15089999660526313381934),(943,1144052860663316666),(948,1711436585126035516),(949,1148544913472413903),(950,140202430685341),(959,626472622134718654160500687036),(961,96718234826099057001693229),(964,1720444884026638398),(965,1445725306757038142),(967,139100503121972),(969,37783101291044110783127597),(970,9445881518898898518175),(971,1153061708313116862),(972,7896012694752540540980),(980,13577312605488242360365),(983,136353803935769),(992,616568798629556285809763983385),(999,1751936540138848260),(1000,93696436745360301518741529),(1001,1751958533056086060),(1002,1787965337157812228),(1003,1008912430745722932),(1004,1823994134176776196),(1005,12282265652),(1006,9408663730892552978484),(1007,1769972931565568044),(1008,126035128795207673676472340),(1009,103670074928321627548999702),(1010,3514653),(1011,11843318661460032880688),(1012,20273120547284908781218140492195577876),(1014,96718677692073663508422681),(1015,9998612718994336612418),(1016,3318031),(1017,3481873),(1018,1148518520964980788),(1019,21103847425351937720198863931641634836),(1022,93091568025199964062130196),(1023,3514649),(1024,3547417),(1025,1153060604707446836),(1028,3318043),(1029,7748766872050815147554488925798470),(1030,3416349),(1031,14056927951404959334448),(1032,3547421),(1033,3383583),(1035,3514655),(1036,3547423),(1038,262472305979671133941301526556),(1039,14905541226988472623148),(1040,314474552489441279634735104029),(1041,3252519),(1042,1062975419496824969),(1043,14352044320389790793794),(1044,14499618272979467206722),(1045,1783483730447679532),(1046,12876304794493026664514),(1047,1819512527466643500),(1048,1842030525603495980),(1049,14942340130748496445506),(1053,15369732229),(1054,123708212650120),(1057,3547445),(1058,38388006895667805359087654),(1060,3137847),(1063,3547447),(1064,1080987070233444377),(1065,9150584977888808198276),(1066,140204713058509),(1067,11946795060),(1070,172882219891467661308025227170367893020711),(1073,3547457),(1074,119687567288493311217205314),(1076,2576175538829649066693219569819701),(1078,2341921085449179524859513423507037690847414707777910177858),(1079,9298023809293376258100),(1080,118209782268051),(1081,124826092304153396034289690),(1082,14610298737421724516418),(1083,126035018231867610875183154),(1084,127243944051482240049889330),(1085,130568490055422470280331314),(1086,15503966423),(1088,3219805),(1089,77078245444448234050519202),(1090,2810177),(1091,9371954918371362455710),(1092,3514711),(1093,96717644530285399425548319),(1094,93996380822013768234164253),(1096,93091900048575592447320089),(1097,1040432130579152948),(1098,3318105),(1099,3318109),(1100,864771401797632064),(1101,11437373172956055117849),(1102,1134987379439861884),(1103,38053735513435526596586587642946535456),(1104,1143994578694602878),(1106,1876131),(1107,729663413110751364),(1110,2292179711696774801765023678332960),(1111,3514721),(1112,963850593599782998),(1115,3416421),(1116,3449189),(1117,3481957),(1118,114360417583239),(1119,38388006967746293205008422),(1121,93696104730988573517619222),(1122,3481959),(1125,16711688304),(1126,819735405523927094),(1127,96718234826097957221376017),(1128,1139532766213562525),(1129,100616052613267),(1130,684627416702812184),(1131,17114521807),(1134,2393604140929220610521119093817382),(1135,3481969),(1136,1008886589873487968),(1138,17114833145),(1139,8449559153043764748341),(1140,657604719426961424),(1141,418473304882338445146926669925),(1142,4422080338314117699579800034803847),(1143,9408979015304142626978),(1144,139103321735302),(1145,3434472669205577010997255577311419462680887300),(1146,15369633928),(1148,1157548814124654728),(1149,132506520920200),(1154,14130714927699797540944),(1155,1026918582850756660),(1164,7895909108658213396501),(1165,136354073264332),(1167,633898146381262183639578845353),(1168,212360125638765262168133710587355023482902),(1170,127008022667411),(1171,7268841412844082880644),(1176,287221736446443472858439221268),(1183,76775866424604137023193254),(1184,1335320),(1186,309519165776233375327597371445),(1189,1107986125392363572),(1190,1116993323170717828),(1196,4219246330294658315468693994274948),(1202,2576145825245948874594892160344089),(1203,125906027847732),(1205,338956797405665096393760235597961542172727),(1208,2576145825244878819315182056243225),(1209,139104395993248),(1214,14647106643980540108804),(1219,120957353345158),(1222,7464808182514804135206361469042733),(1225,1026918581844230196),(1226,711649014467035166),(1235,9298240002969432629444),(1237,13245334269153927553118),(1238,1148555906574942260),(1239,77078356084376432981581986),(1240,140198672515126),(1241,1139514070556450970),(1242,1148522920622260288),(1243,127007553347720),(1244,1032479775680659593313728765972),(1245,314474553264303625318252920892),(1246,1135044011402985664),(1247,11437274089914821238809),(1249,9408924972110828724393),(1251,62870636590026727588167815),(1252,2576175540339293496502987849465878),(1253,10268770327),(1254,1148541615004549255),(1255,3991994022093203360272890240274414771796033580),(1256,1153061709319733421),(1257,131957302001805),(1258,16174915720),(1259,14093884489946423025695),(1261,14093884498193632993367),(1262,968374536339898420),(1263,21103644608692608973194863281422131204),(1264,123709152592029),(1265,38388006895662307666550809),(1269,77380587633869427754893516),(1275,106113409425558),(1280,2576153248049226785699225850290196),(1281,15235055668),(1282,8855157818742407356548),(1283,1153060608935756001),(1284,345768094754156690167844734089397946195988),(1285,38388006882151508784439321),(1286,968361341596360756),(1287,136904298168416),(1288,114363102429319),(1289,1153045214430224529),(1290,77682819088773634267422908),(1291,118210117550132),(1292,1080964527896445060),(1293,1080982120351064196),(1295,96717644530288698296041501),(1296,136351254347800),(1302,801736402056486964),(1307,628949711434013703850769449013),(1308,114363101937799),(1314,6752310062980900307046),(1320,336758078692604697362341601374),(1321,10268885125),(1322,9408663734191759048854),(1323,314474553079768624539298619423),(1324,8449559153043764707381),(1325,21103462059577629325639993877820866582),(1326,132506252247176),(1327,93091014645394101443600404),(1329,1144014365272825887),(1331,136349240836228),(1332,138555177050236),(1333,136899667083292),(1334,1843405),(1335,97867877359668),(1340,67704494910301063121977368),(1348,1144049557564473396),(1354,8195039304452853096163089016373292),(1360,11474446838078146068542),(1366,77078356138407532808126516),(1368,1148557008100139191),(1370,135252682399907),(1372,6308426141843987571335349584183316),(1379,14020088508101261893661),(1380,96716463916146683877253149),(1381,76473782579684604398510133),(1382,108314512900148),(1383,14093884498194169839678),(1384,14093884498192558907423),(1385,779213455983091866),(1386,1148524020670759074),(1387,1720444882952806462),(1388,2353039321721917269672125079879748),(1389,2535593380602265058317868655181855),(1390,633902378470248625573864153250),(1391,3383639),(1392,3383607),(1393,14093884498192760234015),(1394,3416445),(1395,9445872513898734166068),(1396,14093884498193834369086),(1397,130857387319462),(1398,1148557007093506231),(1399,100616656429108),(1401,950348592085876873),(1402,172882219708903693465056883652379491352593),(1403,16107708528),(1404,2056412),(1405,287228385538451353318900113433),(1406,93694961032856553415680031),(1407,135252212474006),(1408,3383679),(1409,3137917),(1410,1135037413527888044),(1411,689133764974657566),(1412,123709488226454),(1413,1720453),(1414,38388006967746293205008432),(1415,7768581348177560984756617976012901),(1416,93091900048575593386844185),(1417,139104931807296),(1418,1157562001754161216),(1419,7637834838364650610821),(1420,869282149525799048),(1421,940927521757194316084163289133),(1422,1148557007965921468),(1423,16980582625),(1424,1116981224716894238),(1425,2535581005434108737882547498123296),(1426,141295700901952),(1427,6235706646177697013812),(1428,869283245211238424),(1429,1153054010859307228),(1430,1148557009375428796),(1431,314474552489432272435614580767),(1432,633902378027486230457500319903),(1434,1148518521434792086),(1435,17181360182),(1436,1148518522240098454),(1437,1013430326641557663),(1438,968378385771675798),(1439,84672462872628),(1440,14093884498194169970782),(1441,15101214925),(1442,14093884498194169970750),(1443,9445881522749269713084),(1444,1040435979809529908),(1445,122060220391559),(1446,14094316844857841688631),(1447,314474553079777608646191734809),(1448,1720413),(1449,9445872508950931677236),(1450,74356280534697629862477956),(1451,2576175532481275687022846613389334),(1452,16577429556),(1453,9372081033455855206592),(1454,1153045214363517088),(1455,1085491219013312672),(1456,124826276857169123925016614),(1457,287236245327359959558202499117),(1458,2039991),(1459,86441664383096057816621070),(1460,8855450585157201887367),(1461,262470492037476332793191841836),(1463,17181909175),(1464,12617670708),(1465,968383332164452484),(1466,77076068480920418350506036),(1467,16711450676),(1468,9445881489758954447001),(1469,1802455),(1470,2040037),(1471,1107989974219931795),(1472,139654620700759),(1473,77380587498732848208527522),(1474,16980263069),(1475,1040435979809374260),(1476,13758939272),(1477,1794205),(1478,3416373),(1479,1679517),(1480,633902378470167539337678536756),(1481,16980517093),(1482,1148522920622260386),(1483,3137857),(1484,314474552120375780576875241497),(1485,2352920464364654436887582388551712),(1486,314474553190503135476223541328),(1487,38388006967746293205090369),(1489,1335449),(1490,1013396238090027144),(1491,3383655),(1492,14093884494344469831742),(1493,9335052421375286984858),(1494,9408663729242681434164),(1496,140204712927420),(1497,9408924968811085684889),(1498,38388006967746293205024816),(1499,93091014604860055328366597),(1500,77380550699847784177729733),(1501,1148550411231936732),(1502,703187724824897537175839735820),(1504,118208439959606),(1505,1085473624411127944),(1506,1876132),(1507,3121461),(1508,314474552489270128005286699033),(1509,13171547294508356771932),(1510,11400650854583918886972),(1511,14020097521897922011165),(1512,2040039),(1513,97020576938945859411132436),(1514,87421443293329),(1515,115457101809206639527968799),(1516,15385530382123178360885),(1517,4237311749177297981555786200275051154778791982),(1518,74356059200793092361044020),(1519,3121463),(1520,11806208974138932191257),(1521,314456417236916848212670988320),(1522,2576175539735826751411898984890400),(1523,11437553318590417379366),(1524,15369781412),(1525,309521885637763895933809229853),(1526,711652310518341665),(1527,9408974517204422500559),(1528,9445881522749001547998),(1529,9408979020254294057170),(1530,16980582593),(1531,9298240002969432588484),(1532,93091900066591091609247764),(1533,93091568025198314727579684),(1534,15385147574505182167100),(1535,1108012517094457479),(1536,77075441242078467832651828),(1538,93696104730989123407880230),(1539,2393485284176568275008929151631392),(1540,309521886338924824917369618461),(1541,14020097521899197399100),(1542,72846082459332233862955144),(1543,74357424232824702095114372),(1544,37783433336941040001228877),(1545,2352920464969264934159934936088608),(1546,2352920464969264934159934936055828),(1547,77380144857956366622785709),(1548,1153054011731607725),(1549,77380550699847784177729740),(1550,1148555905367113890),(1551,2535603292888877994092713793224736),(1552,309521886043632799601534566432),(1553,981900731069595794),(1554,9408979020804250935458),(1556,77077212197062438848536726),(1557,1085498366040080493),(1558,138555176222816),(1559,7084410009701508677684),(1560,4259615217133407037068699517697311712884391967),(1562,2576168110282645202702860428959782),(1563,126035128889807458127282244),(1564,1035945571167289477),(1565,47153752236140336288874524),(1566,9335137989766461898914),(1567,136354543149262),(1568,125909249073204),(1569,14765047921),(1570,1139506374579077172),(1571,14161313844),(1572,37783433354930146722947097),(1573,5866771764702901993526),(1574,96718677547956825762299933),(1575,702645111263600673),(1576,107598678099293235598630948),(1577,77378373722804218773110941),(1578,123705729687702),(1579,633902378470248625024578281678),(1580,314474553264218049226603929629),(1581,125909249327237),(1582,309519165997544756919495245870),(1584,8117414157133750182035),(1585,129359674799147903906914324),(1586,1144031964371361887),(1587,1126035161940942995),(1588,77380144655277888233537695),(1589,7748456757111532208275),(1590,9408947493956987871391),(1591,68915892922445920463781941),(1593,14020088513050473963612),(1594,1148544910854865071),(1595,14020088513050473570349),(1596,11342708889),(1597,96718234826099057001496593),(1598,9334737104521325355032),(1600,1121476580557750358),(1601,1802309),(1602,1761476),(1603,96718677547953526690521113),(1604,92919404142745),(1605,14093884498192089227295),(1606,77380587593326032367927348),(1607,1153054011731583152),(1608,113260906135695),(1609,15369019444),(1610,14093884496544566927454),(1611,2150128559605231334346751075393563),(1612,314470926191642825358326612016),(1613,118207768846472),(1614,314470925933374897526839713823),(1615,115759333092939423302336543),(1616,136905708413153),(1617,116011228913830),(1618,963857191877664901),(1619,1013431975908999325),(1621,118210789040275),(1622,1117010917370028164),(1623,139104932864215),(1624,80273342496881),(1625,314470321470415540720478142508),(1626,14020097521898996146268),(1627,108205022599515166275854434),(1628,314466089639638478173122199583),(1629,106113879220276),(1630,136904097587350),(1631,14093884498192089145375),(1632,287236245327382478658266857508),(1633,1148524020133584948),(1634,1139516821281816738),(1635,309520675531366173035708284950),(1636,140752589529248),(1637,96768366002321),(1638,132506654990502),(1639,609136019573621941037767655577),(1640,10738671749),(1641,77380144848951916751347888),(1642,711647910324084761),(1643,9335137974922383736992),(1644,1040435979809603759),(1645,9113547359708362563741),(1646,103365100068916),(1647,1139532216121606172),(1648,1031448570488758405),(1649,59489565191378213216601385787728773198),(1650,1153054011731746992),(1651,9408924972109620846768),(1652,139103053660256),(1653,16979828869),(1654,140204712927451),(1655,5030428809146035426556830275846204),(1656,7896030709700805820502),(1657,131956228079773),(1658,14093884496542821785631),(1659,314474553190408551085539557407),(1660,136904298913999),(1662,2393485283571957786742675072081942),(1664,2576145825245948775514051426123793),(1665,108203214782563847118823462),(1667,6378258787859984637345928530744111596724206686380807053262877),(1668,963870386419851397),(1669,1144037465621373086),(1670,77380587633869427754893522),(1671,96718751334929271772938265),(1672,314474552120375782775898505247),(1673,792320012706673068033370742801),(1674,7895967656007152246870),(1675,8781650092015765151889),(1676,2393539754444991196451996392751135),(1677,7637744759774295195784),(1678,132506252263560),(1680,38387453493340096380002329),(1681,9445881518900173586611),(1685,1085494518889906311),(1686,9297978754048064987190),(1687,11843381721201604542526),(1688,9298194926832661831741),(1689,9445881521099733975103),(1691,9297978755151536250903),(1694,14093884498192089202719),(1695,125355601207437),(1696,314471832996706020120186093616),(1697,2040023),(1698,16712081633),(1699,14093884496544566927422),(1700,87971199066245),(1701,1153054011127603376),(1702,108206203191135883687157858),(1703,5172638446277990141194655717916862),(1704,77380661164105355031191705),(1705,1148550411634614491),(1706,32039854985043497856811012),(1707,126035128867289459990429732),(1708,1720444882952609847),(1709,77380587593326032367927453),(1710,93696104730988573517668377),(1711,869298093987987519),(1712,118211392823449),(1713,111225344864159682825822285),(1715,77380661380295180246335647),(1717,93696104730989123407650835),(1718,16644120592),(1719,1080994217999442092),(1720,963857185367072791),(1722,136349240860804),(1723,936862535100989575),(1724,67128589932964404224782481017440477216),(1725,140202162667727),(1726,16980263117),(1727,16980336850),(1728,140204713115863),(1729,1117015317564457119),(1730,1139547059596484767),(1731,13134644792563942072388),(1732,7674638256169058181253),(1733,9408979023552426025150),(1734,132505044304008),(1735,6383334645262242160775),(1736,115758115495227372037423126),(1737,275381894428727563850984708452245631397117784807104556),(1738,14020097521898996146236),(1740,1148557009375387855),(1741,14020088509750529450013),(1742,1117010915759415428),(1743,7748672788607977055102741042888751),(1744,2056388),(1745,1148557009039663292),(1746,9076766473646994022559),(1747,314474553079768621790184005663),(1748,11437233557518913232918),(1749,1135012670489198653),(1750,131956026753228),(1752,389327891109150983242244042177918649106438),(1753,389329884951174371177438968872876080545810),(1754,130857387729111),(1755,1148550411634622679),(1756,14765711556),(1757,1876183),(1758,42540448154296152099453737660669501601),(1759,108312969494662),(1760,1153045214564942031),(1761,15503909014),(1762,9408974489714014150812),(1763,14093884494345342009403),(1764,767558489734897463723427094553),(1765,1135030266031128732),(1766,9408979023553701355727),(1767,77380587633858430155210914),(1768,968380035039117471),(1769,139105067081924),(1770,123709689569415),(1771,631425591254550762235765325996),(1772,118211594346631),(1773,1148554260596318343),(1774,314470018906806646048475709472),(1775,126036604642849102045700197),(1776,1117010917370028062),(1777,1148550411634614448),(1778,129660762420795607546511374),(1779,9150553446643297149060),(1780,124826276771579287373799446),(1781,38387453430295199356477462),(1782,11843381719552337100862),(1783,136354877857879),(1784,1144046262788169905),(1785,136355616866513),(1786,20771337599837721755952508793843449885),(1787,2576175539735826751410799204818976),(1788,609133602644441514852582883474),(1789,17114800369),(1790,77380661402830224773333190),(1791,136354877710435),(1792,108505446021268330798006310),(1793,2576128492272046993798201285656620),(1795,14093884496544365289527),(1797,93391585744695292663595016),(1798,1148557009912430780),(1800,139104328851662),(1801,77380587593311190034694304),(1802,1393957207461124122863912534668262649907879961),(1803,549915913207270752794039535923839021449238),(1804,123708011389061),(1805,125908847034536),(1806,1761413),(1807,14020088505353087230043),(1808,1108003719927685279),(1809,132504439890055),(1810,1139499776838181017),(1811,122609439654024),(1812,13960265861),(1813,855784545857036423),(1814,1080995317645164735),(1815,107598678099293235598630980),(1816,12987449133546267705376),(1819,1761485),(1820,14905446628856175190060),(1822,2040028),(1823,114362363879569),(1824,67),(1825,132506252222621),(1826,7261909810680282510471119617310798),(1827,96718751551107551914565649),(1828,14905469169393964777511),(1829,28317776302989068642133190450579977017154502541316),(1830,3995921928164706455996816526426192),(1831,96716463916146683206115345),(1833,140202431144134),(1834,140202162569384),(1835,14020088513050138124341),(1837,16712081601),(1838,1157565304919687264),(1840,1157548813319348360),(1841,38387674912839417496821815),(1842,16711950529),(1844,13023973340269412933726),(1846,10738671761),(1847,139104933036273),(1848,8194885795656482901274490455908384),(1850,16980385988),(1851,9445872513900143747292),(1853,309520675531379683284700364822),(1854,136905304703030),(1855,14020520895449146540148),(1857,14130777986341253455932),(1858,38388006967746293205286972),(1859,96716463925156082155233305),(1860,17114800321),(1862,136899398647832),(1863,14093884491596093440062),(1864,9445881516150320652447),(1865,13577312602188096593959),(1866,2015400),(1867,136902083084342),(1868,10738671751),(1869,14093884491596093415511),(1870,8117391640234722132100),(1871,52896666541324006669254792),(1872,14093884498192559169598),(1874,117659019255833),(1876,135254360244374),(1877,1148522919883980959),(1878,140204712665245),(1880,9445872513900076564690),(1881,314473646385435442613838397520),(1882,1148557009912316094),(1883,15369732306),(1884,1035925232349929606),(1885,2097320),(1886,1153054011597529264),(1887,314473646274736963223181254703),(1888,14765670533),(1890,420610109544301462175157514935315024281644),(1892,314474552489265612859512143894),(1894,114362498031749),(1895,9445881516150320775343),(1896,1802373),(1897,1139543211977195740),(1899,1013431976714281105),(1900,9445818463005819134127),(1902,9408965510005369061569),(1904,114852638899398225093468189),(1905,9372067517708096217153),(1906,1876178),(1907,1040435979809603750),(1909,139104932831421),(1910,127007485730952),(1911,9445881516149314142367),(1913,1144031963700273247),(1915,1076486769141743812),(1916,6752301057431852613767),(1917,8265145769249180598430),(1918,1108003719927685270),(1919,1148550411634393254),(1921,11437553313092724842521),(1923,16980304077),(1925,19608019637851744244579809760379093014),(1926,136905372737751),(1927,14020088505352482988085),(1929,132505044287624),(1930,115457101809195093984813111),(1931,1153060607593439420),(1932,138003609215111),(1934,123709487833223),(1936,115457101809206640601972815),(1937,115759332993862430590492697),(1938,136353804632183),(1939,1876188),(1940,1802387),(1942,6235738175223916200071),(1943,1876115),(1944,1076474674043977864),(1945,1013430876330262687),(1947,1153061706366836926),(1949,7637744768021773295752),(1950,130857387614374),(1951,2576128490155799620174094440783916),(1952,9298240002969432539332),(1953,7220825055145248243908484553678899),(1954,711647912471830561),(1955,14905446628856040955950),(1960,126035128795205474451865645),(1961,314474552120375782776435367961),(1962,881448370804924729788666880045),(1963,14130498728526183071776),(1965,107598678058758090038738980),(1967,1085460430070161553),(1968,106113543643272),(1969,2576128491667288936085707345477676),(1970,139104932995287),(1971,5152356030023180206816579912515638),(1972,262463237744553761983627837444),(1974,93091014645394101443641389),(1975,138555176222774),(1976,15100780677),(1979,72844643581776435227148424),(1980,96768365985945),(1982,1013398437381013534),(1983,860288145685758111),(1984,96718234826099057001693231),(1985,124809201172684),(1987,11437373174605322559519),(1988,8264965591174996852832),(1990,824254950418931862),(1992,123707340349593),(1993,1116993323573371012),(1995,1116979575516307485),(1998,126456051982423),(1999,106114214764697),(2000,20771337599841348607198328976205774877),(2001,1116980129031184516),(2002,1117016417277452433),(2004,1117016417612955807),(2005,125909249695949),(2006,1148554259388268703),(2007,2535581005434108737882547497992209),(2008,124825944730198056974729238),(2009,1843419),(2010,716156463525953590),(2013,1035937327917416615),(2014,1108009217821393103),(2016,125732638950776796537569302),(2021,172884213794315999365151217887529065201710),(2022,115457101795695838296924199),(2023,114362498097287),(2024,93696436884977388666396697),(2025,13960249479),(2027,1148554259522642124),(2028,1035945575193837702),(2029,127004733988935),(2031,2576128482599459764189059174686726),(2032,136904298537113),(2033,124826276857168574034927678),(2034,1035927981732978822),(2035,8486322021958314688646),(2038,132505782591621),(2039,9150670551779823460556),(2040,2576175539736011340463570250334263),(2041,1153054009650970799),(2042,1135030266232430748),(2044,111225344864159682556985361),(2045,96718234970215894479208465),(2046,111225344864161882050142253),(2047,141304224686144),(2048,2352999694038547350184795199275037),(2050,16980385960),(2051,7084265880767993774144),(2053,9445881522749001294014),(2054,136904298406012),(2056,1153054011261837488),(2057,136349710696585),(2059,139654687866934),(2060,136904298528894),(2061,141304224432317),(2062,314465182133594509959883964448),(2063,8264843959344669401113),(2064,15237582629113283747895),(2066,1144014372185055295),(2068,2040035),(2069,115457101755155196991250463),(2070,309519165776233357734605922340),(2071,8437739917780722064221640073863206),(2076,419245490366227134823456305071734728589318),(2077,4504923412821537818381296363627434114575237140),(2078,1148544913740849359),(2084,16979828883),(2085,1679539),(2088,139104865722574),(2089,15033884768),(2090,1010196854899879905402200621122),(2091,139105067270350),(2092,122060220711091),(2093,4685909879623765975069),(2094,4686035998006323879967),(2095,77379554359468629844836509),(2096,15503482966),(2097,1472735356159115308),(2099,15101100189),(2101,1108005919286091926),(2102,309504657153562302308401053728),(2103,2576175539735826751410799204630559),(2104,408555275982403930960687833136),(2105,314474553079768622890031177759),(2108,2576175539735826751408598570754077)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722678 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c5c3a580cd10ed 0xbac3a58c30819b 0x205c4888ab9019a 0x131429e884d109e) (w 0x18845578b0901d2 0x19dc33c83c10352 0x2dac2e3856a819b 0x1bf4175822f192e)) (q (w 0x19dc066832b0fa2 0x131400082a50cf2 0x14dc21b8a3720b2 0x14940748fbd0e3a) (w 0x2abc2bc846b0bae 0x16844c0810d12ba 0x1d2c6dd8a990c42 0x26841e0859f1582))) (q (q (w 0x235c5618b09023a 0x164400b8cf91462 0x545bd859d0ba2 0x37c002888e819b) (w 0x347402a813d0ab6 0x211c3fd87d10462 0x31c29e85fb019a 0x6a4074800108d6)) (q (w 0x4344ae85a11302 0x2b0c584811d1342 0x5c67c8a3111ae 0x2dec2ce85d10b22) (w 0x1f0c75e40cd802a 0x34745248291049e 0x841a38b710632 0x41644ae8a31019a)))) (q (q (q (w 0x4740868dbb146e 0x33e446b85d71612 0x17442c8846b002e 0x167c2d080150b3a) (w 0x199c67c8aa516f6 0x2dec2ce8591002e 0x2f2c6c340cd8a4a 0x2a6455d8ac31582)) (q (w 0x14dc21b80cd154a 0x33e446b86671b76 0x167c2bc8525002e 0x3365bd859d0b22) (w 0x338c346898d20c5 0x2e9c58088b911be 0x3afc47b88fd11fe 0x18843298cb50e2e))) (q (q (w 0x3d0206fc74b0d26 0x2b0406f8a990882 0x2abc5188abb1586 0x37e46b84c50a7a) (w 0x2a92152caf7148d 0x1c0c38e873d01be 0x11ac67c86671f7a 0x15e429282451b5a)) (q (w 0x2dec2ce85910b3e 0x4a40208d1c81bf 0x115c58480df019a 0x4a62928fbd0e7a) (w 0xbae2928b0b0921 0x3340948f1d13b2 0xbaa094c0df1e1a 0x4a409984651282))))) (q (q (q (q (w 0x11ca094c0cd0bae 0x126c0068431085e 0x37c28981290026 0x2dec2c8859d019a) (w 0x37e13d8f54819b 0x30dc6cd801f04dd 0x4a63368ae51aae 0x1cd43ad85e30f21)) (q (w 0x9ee412854c84df 0xd7c175c5791bed 0x11960b8858a87d7 0x127a24dc7070631) (w 0x62a2b5c5c30782 0xd0c170416582ca 0x10f433e86328317 0xb941b7816285c3))) (q (q (w 0x58c37b834e887b 0x162e1a383b30e46 0x1d1c33187b514fd 0x8d453888cb0e8a) (w 0x29ca2e3cb651446 0x82c7258bc51eda 0x1b9c0c5830901c6 0x29dc3498d470932)) (q (w 0x3b45f1822f149e 0x29d439382e502c6 0x21645808ae117a2 0xecc202885b171a) (w 0x8ac7bb44998686 0x1c04130826b1cee 0x29ec3d88e6f1ab6 0x7245f1822d0932)))) (q (q (q (w 0xdc4cb8e25129e 0x33ac4588a8100d2 0x270482488e50b5a 0xd0c172823514e2) (w 0x2d9451185c71476 0xe7c2918a7e84d7 0x38c1358ae115ca 0x216c118822f01da)) (q (w 0x30544ba89ed10b2 0xc1c2028be302c6 0x1c7c5278a770392 0xd0c1728bd114ea) (w 0x25d2076c71b0766 0x8c408389ed1912 0x1c7c5278be302c6 0xd0c1728bd114ea))) (q (q (w 0x1c6c01b89970766 0x2c1a083c94f14e6 0x145c5ea8e3f0886 0x253c08381cb1252) (w 0xdc4cb8a7301da 0x14da076cdfb1502 0x337c53f41078e0a 0x18e2135c37106de)) (q (w 0x1eb41684307843a 0x148e0d78b2e85a3 0x31a22e3cfed08f9 0xf2e3dc8e130796) (w 0x174653e8fe113d9 0x196a2ebce8315d1 0x1a4c4258c35118a 0x18f2318c3b317ce)))))) (q (q (q (q (q (w 0x24a231cc64d1a2a 0x227c11681cb1ebe 0x29c41a182e5108a 0x18e43a583b30ba2) (w 0x18e653e90290ec2 0x2b8a31ec74514f9 0x264c47b8b071602 0x29c41d58a6f1816)) (q (w 0x29cc31e87070e2e 0x1e042e887c90c72 0x1c145a88a3b0ec2 0xdc4076464d8c7a) (w 0x29c43e486390c9a 0x1d8451d8a7d0ba2 0x3b653e87470f02 0x3b453e83110c79))) (q (q (w 0x14d43b9831681db 0x29cc4b583430c73 0x1d1c22287050e0e 0x239453d8a810e8a) (w 0x29d40768a7f0852 0x3b651d8a7d17a2 0x3b4222cb651445 0x29f45fa80ed94fa)) (q (w 0xab427b8a7a8c9b 0xf042c18c59165e 0xab43268a7e855b 0x25d449489971de6) (w 0x69c0f081e903ae 0xc443958a2318f2 0x3b431e871d0e62 0x27b42e88a7114fa)))) (q (q (q (w 0xab61b88c0681db 0x23d2096c1dd0259 0x7764528f2f15e6 0x1f82135c26b1475) (w 0x308a2e8c37d0b06 0x18cc23c84b509aa 0x2bcc293870f0882 0x7760ee8f2f114a)) (q (w 0x16746ea8d771b59 0x19c75b84410aee 0x7745858f2f06aa 0x7760ee8ee4896b) (w 0x16c47c1867b04a9 0x9542938ee484ab 0x11cc259851309fe 0x1f0c48f463d8882))) (q (q (w 0x198e4738ee48c9b 0x193647d84410c9a 0x198e22080750cc5 0x1b74481866b1e1d) (w 0x89c448824f1086 0x19340b583a11492 0x11bc3318ff509be 0x15e42208fd908d2)) (q (w 0x7744ae8dbb0c7a 0x89e560820b1302 0x89c22c8c3f0335 0x29f40ee895d0c7a) (w 0x89e5e28b931b76 0x11043de81070e7d 0x19ec3d886d8820f 0x11bc26f81071fea))))) (q (q (q (q (w 0x89c5e88fd908d2 0x41e220863d1b76 0x1a417088fb0b61 0x3b945c982fb0e1e) (w 0x110408380070ade 0x4a083c4410a76 0x10cc17080691e26 0x3ca4387852714b2)) (q (w 0x110445285331076 0x10cc27f8476844f 0x22942948c2314b2 0x13fc508424f8882) (w 0x93c77242e18026 0x41c11385ab0b32 0x93c33185c6849f 0x110408382270b32))) (q (q (w 0xb846208490820f 0x3b945c5870f1846 0x41c2b888a5171e 0x144c12a42278882) (w 0x124421984730a66 0x15c445284310916 0x3f4a113c2270882 0x89c127c2e10a16)) (q (w 0x89e0838c930882 0x9561978d711445 0x27ec18386d504b1 0x1c0c3a2804500a2) (w 0x229464984971fa6 0x110408382270ae2 0xb846ba847885c3 0x15c464987030e8a)))) (q (q (q (w 0x3aea170c441020e 0x2fa4319821d0da2 0x89c24b8fd305c2 0x229408385711926) (w 0x149c61141078882 0x18c4e342278a52 0x1dcc76c838880c7 0xbee35786dc85c3)) (q (w 0x7744ae8dbb0f5d 0xcbe2ac895c860f 0x11042238e750dc9 0xc1e1838a8d020e) (w 0x32c2197c32f14f9 0x18c05f8cdd00de 0x38341f389d3051e 0x24741af836f0576))) (q (q (w 0x3fec202840909b2 0xe9c71683df1d56 0x26a42ae8eb50d7a 0x279c0e28bd10042) (w 0x18e36189fb0c06 0x156448e805f1285 0x8403190251ff6 0x1b0c4fd860313ce)) (q (w 0xbbc1d5840480c7 0x1bbc4ff905b076e 0x180c4f381c50042 0x11446d8406f93f6) (w 0x24442a58819089a 0x1a4c81587e31bd6 0xf7e1d881030e4a 0xf7c1f3c8e513fd))))))) (q (q (q (q (q (q (w 0xb1415f882f0fe2 0x2b24445836306e6 0x262c2de806f13ca 0x2f444f9802113ea) (w 0x27ec30189e7038a 0xd8e0ed861680df 0x39541b9cd7f08d5 0x36b21efcd7d1352)) (q (w 0x39bc6be8e211afe 0x111e4fd872f0a4a 0x27c21efc52507bd 0x27fc2e18c9d1dca) (w 0x27e44f7803d07be 0x2f444f98e6f019a 0x1cbc292860313ce 0xf6223898b13f6))) (q (q (w 0xf427280cd13dd 0x240c63b403d93f6 0x1c643a588431d8a 0x111e2d08e3c87bf) (w 0x1cc44f2834f12d2 0x180c4f389431d2a 0x2f444f986930e96 0x324385446f93f6)) (q (w 0x27cc5b281d913ca 0x27ec30189e717a2 0x1ef4595446f88de 0x12bc4f2447793f6) (w 0x27d4406817516de 0x122e30189e713d2 0x216c2028b6f2049 0x180c4f380210916)))) (q (q (q (w 0x27ec3de87810bf6 0x2dbc49089e48917 0x250c24580e10202 0x18740d381d903b6) (w 0x1684262850312d2 0x1ef423b85790c6e 0x279c010846f13f2 0x27ec01e89ed0c06)) (q (w 0x142430b4101831a 0x168479481d30a6a 0x26a40808dab1716 0x4063b089fb0c06) (w 0x404237d01913f5 0x11dc1de86148203 0x29a43d9859f0702 0x10f2080c9fb0202))) (q (q (w 0x27ea1c0c3b10206 0xedc7ab44779c7a 0x27b4237848b9916 0x279c0d68021007a) (w 0x36ac4fe89fb0c06 0x11dc2cf85a112d2 0x27ec30181011316 0x11be01e8ea48203)) (q (w 0x4044f788e50011 0x2d944fd447793f6 0x218c031806e892f 0x2f444f98e8f1222) (w 0x31944ff800913da 0x409408089ef007a 0x180c4f38477092e 0x10a44fc406393f6))))) (q (q (q (q (w 0x27bc004806300df 0x38f2031c9fb0202 0x18c4b484778b5a 0x27ec08089ef0012) (w 0x3fec02f891c80c7 0x3a3c4a1891110c6 0x1e041d985590be6 0x279c5e889f30042)) (q (w 0x16cc01e89ed0c06 0x27944fd86c300c6 0x27ec1f3900513de 0x4065b789fa8043) (w 0x5145298067181d 0x17cc23789430222 0xf45e881010f3a 0x27ec010873100c6))) (q (q (w 0x2c7c4f740218bf6 0x27ec03789fb0042 0x182c3068e1a8043 0x8400489ef1d76) (w 0x361a033c06313f6 0x22dc4fc860b1906 0x180c2298b411212 0x3aec3d389ff0f7a)) (q (w 0x18c2d9800913de 0x27b4392802113fa 0x27ec5e889f3007a 0x2403389f08013) (w 0xc2413e86c88013 0x100a010c36d0586 0xf616186c904fe 0x18e1db8ded03fd)))) (q (q (q (w 0x1f7c379886b1c89 0x19e38f8dc70f0a 0x2b0a037c3b3143d 0x29b448d41019cca) (w 0x2ec46628ced0d6e 0x40608083f113b2 0x33920ffc3f30839 0x37042718a0705ba)) (q (w 0x167c79387bb0b3e 0x9fe2bb853884fb 0x1d0c1de8dbd0c3d 0x14d2184c59f0f76) (w 0x9fc18486a9044e 0x4043c087bb04fa 0x406004859f019a 0xae413ec2cb0011))) (q (q (w 0xae63d08a0684ff 0xe02165c1d912e5 0xc261a18729035a 0xe0642c86e72041) (w 0x19421f3c2ef1325 0x35bc3bd44539356 0x3f34602446f8ef2 0xefc3918ae11602)) (q (w 0x27647c68a2c892f 0x2bbc7c944af85de 0x2dd419c44af895e 0x322a272c2ef0e6e) (w 0x22284cd951606 0x864004450b9692 0x14e644980088433 0x157641888a30b11)))))) (q (q (q (q (q (w 0x190c32082bf0d7d 0x16c611f80088b13 0x6562ec81950011 0x139a2e3c0770011) (w 0x1f0451140a98152 0x1766482878489cf 0xecc2f9c0fb1445 0x1e246e38e028c07)) (q (w 0x21644888d63007a 0x212c570884f11be 0xb8c539832b0ca6 0xc7418b8295043a) (w 0x27045278a77188a 0x29d453d86930e3e 0xd1c540860317a2 0x23943d98a710be6))) (q (q (w 0x3b44a784290012 0xf63a387b51476 0x236c305cd6316d5 0x12a466088b70586) (w 0x371c2df86e70452 0x1a4c38f87851752 0x24a2254c6530c42 0x4bc723865104ba)) (q (w 0x12543a2425d90c6 0x8e412e460d843a 0x12a465889111216 0xa54105821b05e6) (w 0x29cc622831d062e 0xf407482550c1a 0x29dc30185f3063e 0x2f4453a89c1149e)))) (q (q (q (w 0x10a453d80ed129e 0x28ec00488e51502 0x1d1c3d98a710f6a 0x3a1c5cb84a8807b) (w 0x12dc05d42558766 0x4ac49480410186 0xe9c14282b31a02 0xce477981f501a6)) (q (w 0x8dc4a58cf10e2a 0x189412a8a230e62 0x82c10e831314e6 0x29d44e08a4f14ee) (w 0x28ec0e48a8117a2 0xd7c53880ed129e 0x21b2069c975052a 0x18d453986531ac6))) (q (q (w 0x2e9c58088df0b7e 0x3a1c379885910be 0x280c51183b3069e 0x1c7c5278a770fb6) (w 0x253c5e88a750d26 0x86c069412b81da 0xe241ce89750256 0xd7c3b8876f0736)) (q (w 0x1ecc51d8a71007a 0x29ec4e087470f6a 0x239454080090852 0x1d045b784e6807b) (w 0xf4076894f0f6a 0xaec665892881a7 0xecc0e48d0f1ff6 0x238c01080668257))))) (q (q (q (q (w 0x381c2df86e7174e 0x216c4318b01171a 0x18c4116812b10b2 0xecc1a4869314ee) (w 0x860e482e512e2 0x1264220826b0a65 0x194c53981c90e0a 0x28ec11a8a710042)) (q (w 0x2394540803d01a6 0x29d4076894f0012 0x1d142148a7b17a2 0x36443c34021888a) (w 0x34e3eb8008807b 0x11d2095c21b0011 0x96c00441f59fda 0x95621f80088437))) (q (q (w 0x2212dc2150011 0x904004406580ca 0x87610e80088483 0x229a12ec2f30631) (w 0x45c533426ba0c2 0xbc41ae4295821a 0x94612880088567 0x154a11dc23b0011)) (q (w 0x45c0a280450642 0x1bac37b8bfc8627 0xc86202816310b6 0x221cec70d062d) (w 0x12a60f6849998f2 0xc1c54c40d381a6 0x139e5ee8008896f 0x2a1413ac2750011)))) (q (q (q (w 0x16fe2e188208aa7 0x268c0eb8a051631 0x2c2c637822d0ad6 0x243a2807d0e0a) (w 0x2af40ee8a9b01a6 0x30b45e88aa70f7e 0x1d1c7b78e89158a 0x2ca46af456b97ea)) (q (w 0x16ec2e58ae906be 0x294458788bf0496 0x15ac38c813311d6 0x8b46a180ed0d26) (w 0x1d143828b0b18de 0x92e06981dd00fa 0x24245728b510ec5 0x1c641258a8313b6))) (q (q (w 0x1a4c2b5874b01a6 0x1d143828e6503ba 0x25e2125cd4301da 0x24245728bcf1f3e) (w 0x92c3368a8313b6 0x7747328d4301da 0x92e349856b01a6 0x222f9c1dd144d)) (q (w 0x75c03c424b8496 0x146a301cbd1133a 0x2b4430185530b06 0x23dc4808b01115e) (w 0x34c099837d1b2a 0x2a4c5b28a290ad6 0x154e5e8824b03ba 0x2674621857920e5)))))))) (q (q (q (q (q (q (q (w 0x27dc6688a051d32 0x15ac2a9897b03c2 0x2a4c5b28a290d86 0x154e5e8824b03ba) (w 0x2a142dd8d4301d9 0x2f44099855304ea 0x1da2125c34b0496 0x3f9a1a5c37d0b06)) (q (w 0x1d1c03e84191e5a 0xcb45e8831f1ef2 0x154e0048e890496 0x154c744824b202d) (w 0x1ddc20b877c8497 0x95e12b8008882f 0x5122a9cbc30011 0x2504453456b822e))) (q (q (w 0x15ae0998c9b0ad6 0x9ae29e892504d5 0x3b72301c74d1065 0x18362f4903d0e12) (w 0x17962f585e50ca9 0xdce2928f0706e5 0x2bf40818de51099 0x415c3bd46358b7a)) (q (w 0x2a844614637a0a2 0x2f4453a463d8e46 0xc7c3938f250c87 0xce411b83868c9b) (w 0x2ea331c2ef156a 0xabc4ca808700d6 0x333c19c81150216 0xfbc1c38b950cc6)))) (q (q (q (w 0x30ec48b831710ae 0x1e04177831f0fea 0x2ea157c9410e6e 0x28c11b82a7120e) (w 0x8844b380871802 0xce4090811b11aa 0xf9439b82ef1672 0xabc5f68913189e)) (q (w 0x69c0e281b90396 0x2205dc3f51282 0x48446a82af95de 0xf9419f867d8236) (w 0x1a1c0b246b78e6e 0x22e13283990116 0x9c446a80cf0565 0x8dc045843f073a))) (q (q (w 0x2dd4272833f0cc6 0x3be2045c93b0e6e 0xce45ca82d5042a 0x24045823d00c2) (w 0x24f40d681b51226 0x1cdc0d382ef0d6e 0x85418c408b9282 0x2c9c4ca416585de)) (q (w 0x324460642b392c6 0xd54470849105be 0xce40858aef00ee 0xbbc0b28b950fba) (w 0x1fd405d89410e6e 0x265203bc08b175a 0x2bbc46988e9036a 0x1dc5d687f5034e))))) (q (q (q (q (w 0x419a03bc0090116 0x42c08a8019124e 0x2ee0a4808b827e 0x1cdc4b183e5067d) (w 0x4fe03b81bd0366 0x2419f8aff16e9 0x17ba09fc737027e 0xce411b8c01042a)) (q (w 0x1cdc1778663156a 0x13920b2c00907ca 0xbbc0048a2d046e 0x1dc0d981651312) (w 0x46c157801882cb 0x4fc0b289630242 0x1de03b81b3037a 0x4fe03b83e50a15))) (q (q (w 0x3bfc1048aef16a9 0x8fc39b82ef1386 0x5941228b7482cb 0x59603b80091692) (w 0xe1c3438d3f0639 0x112411182ef18ea 0x1dc0d38165002a 0x6f40d6893c82cb)) (q (w 0x82418d893a8413 0x69c0d680ba8413 0x2ee09f81650412 0x26540e08d49122d) (w 0x85610481a71876 0x42c10a8ba30175 0xc7c0b2820906b2 0x4fc03b878105de)))) (q (q (q (w 0x26640d989508177 0x6e44b1413f97da 0x6b44bb4209838a 0x4cc3fa820914f2) (w 0x59405d8781063e 0x313c80f8950842b 0x2ec0b282150447 0x245a03bc0770a72)) (q (w 0x258c4ca81c100d6 0x6403589148177 0x42c05d81ad036a 0x69c0a18e990292) (w 0x22c07f40199f22 0x640b381331282 0x265200cc1a70292 0x119a035c8e10372))) (q (q (w 0x2bbc4f7408b9e8a 0x454085806b0372 0x262a035c0190222 0x1ac4cc81c50566) (w 0x44408a810b0116 0x1cc454440198032 0x6600c80fe80d7 0x22e7bf8d8f0011)) (q (w 0x2ee48981c91255 0x3fe0e381cb12a1 0x25720b2c06b1519 0x5940e4821580d6) (w 0xce20b2c01900ee 0x3dfc1c380251d3e 0x215c18b8319010e 0x257446a823f8e62)))))) (q (q (q (q (q (w 0x3e22159c2ef1282 0x7244e28a8d047e 0x594090811b0566 0xbbc09f80ff0176) (w 0x8a0b2c019034e 0xd52011c0a30a2a 0xa9c0118f931a8a 0x2f211fc11b0242)) (q (w 0x12bc4b38087120e 0x1cc40ad8f931f4a 0x8fc19c8ca30e02 0x28e17783e10146) (w 0x276205ec2ef1459 0x28c05e82451a8a 0x26840d9895c8147 0x8fe11a8008817b))) (q (q (w 0x640d380a3017a 0x19f449e40a382ca 0x28c00c8913036a 0x22fc6508932854f) (w 0x3dfc1af8339045a 0x88418b892d14d2 0x24bc00589670f1e 0x46c5e8873111d2)) (q (w 0x335449a89390242 0xbbc05182a7038e 0x22051c16500ee 0x1ac49a411b847a) (w 0x8540518077038e 0x8f6051801900ee 0x28c00c80770429 0x28c03b806a842b)))) (q (q (q (w 0x8845b88a6680d7 0x27641f08f7f070e 0x31ac0118a6680ef 0x12bc38282471d72) (w 0x1dc19f8b87066e 0x10c27e8b588047 0x3e94045833f066e 0x2764011809f033e)) (q (w 0x8540d9806b1342 0x69c0b280a3047a 0x26040de895c8047 0x1ae71580088087) (w 0x10a03bc25b0bdd 0x640118223047e 0x179468b86548033 0x166c4e284c308d6))) (q (q (w 0x14941b9854c8047 0x28e3aa8b468117 0x5962f185e91b59 0x299a0cfc07d114d) (w 0x276210ac009046a 0x88621788b11a86 0x8842ac8941085d 0x299a110c21511c2)) (q (w 0x8f644e83551eca 0x27642ac823511c1 0x2504004823d1162 0x8d40cf8008846b) (w 0x14cc2ac8ce8833f 0x67c46a84330442 0x67e11a8491113a 0x67e0cf823d1161))))) (q (q (q (q (w 0xef211ac7290c99 0x17ac091423d8a26 0x8fe26b856c8247 0x1a5205dc0ff0175) (w 0x73c15440ff8ca6 0x91e2d08ed6839f 0xb42153c5e90ed5 0x80c4c342a987ae)) (q (w 0xace39a863e8407 0x2882168cbd11a9d 0xdc41d5431b97a2 0xd6634f8ebe867f) (w 0x35521c3c7230d71 0x197432c4399884e 0xeae1a189c8873b 0x2d8a0fec1e503f9))) (q (q (w 0xd0c31843bd8e36 0x109e1b889b887af 0xf9a0dac1b51a25 0x1d2c6cf43e783ba) (w 0x10ce38f880a885f 0x10f221fc72915b5 0xd0c156443d8686 0xb863ba82e0855b)) (q (w 0x1302224c3490fed 0xb9470b44678692 0xc7c4d88a54895f 0xb4e16980088983) (w 0x2216ac2d50011 0x85c00442d785ae 0xb6e16d8008842f 0x2216ec2dd0011)))) (q (q (q (w 0xb3c00442df85be 0xb361668008859f 0x2203dc07b0011 0x1c4004407d80fa) (w 0x1b6036800880e3 0x22030c0610011 0x8dc004406980d2 0x8e611c8008846f)) (q (w 0x2210fc21f0011 0x934004407580ea 0x94e1298008849b 0x2822004c2590011) (w 0x1984151425987ea 0x4a638b81288547 0x11e2261c1dd147d 0x156447044d780fa))) (q (q (w 0x1cdc691833889cb 0x2e8c21884d689fb 0xddc7f844d78442 0x68c21886488a17) (w 0x228421a83550d4a 0x23342188da48347 0x41bc6fb8207132a 0xd24103c19f17ca)) (q (w 0x15e40e483711142 0x1cfc6dc88990f4a 0x238453388cb0e5e 0x8841aa8cb1019a) (w 0x67c38c84d711aa 0x8dc1c1419f8a4a 0xf445e083370836 0x68a110c31f024a))))))) (q (q (q (q (q (q (w 0x85427244318e66 0x22c410ac4d711aa 0x854640419f833e 0x10c4450421594ce) (w 0x9443882148863 0x10d603e8008804b 0x95c77382170791 0x139608d821489af)) (q (w 0x2f444aa824b1481 0xb5c16782708a73 0x243c46384328adb 0x13ae27585c08867) (w 0x22192c3710649 0x1f40a0459b8b62 0xd0c5e98e708b83 0x18c60038c388bcb))) (q (q (w 0x96231fc07d08f5 0xcaa12ccac106e2 0x28c2195c3b30e46 0xfc0604649868a) (w 0x19410a403f818a 0x38640f6814911a6 0x7b610b82508183 0xcda10bc5911b59)) (q (w 0x1e0a093c11b024e 0x38a410a464d86da 0x188c32784d917fe 0x136622e87391b6a) (w 0x3b42327c3d30841 0x2e2c32a43a38746 0x16640ae4659971e 0x57646b83a31ca6)))) (q (q (q (w 0x45608a810b0429 0x197608781090429 0x2a32330c3b11261 0x1a410a46639a86) (w 0x176c546467d80ea 0x118412085f68d0f 0x68c08480d88bef 0x1c3c6e58b0b0aea)) (q (w 0x1ccc3c0864b15d6 0x2a3206cc6a50bee 0x220d1ca8517a2 0x171c0fb45758236) (w 0x316a325c1450286 0x173a34ac623043e 0x2e9c65b45cf88ba 0x314415d88b50012))) (q (q (w 0x85410580691982 0x1bac1718b71062a 0x175a35bc6530df6 0x1adc1af88bf0646) (w 0x1d1451287051616 0x2a44349871f16ca 0x269a35bc66d0d0e 0x11043a282250e06)) (q (w 0x271435b8a83044b 0x89235bc7610d86 0x1ae63b086c3138a 0x114c484854110ed) (w 0x1c5c3a5871f0cca 0x231432846bd8c42 0x1b2629f85430dfe 0x18846a18a710d7a))))) (q (q (q (q (w 0x1d2c38f8a830e2e 0x1adc35c86871522 0x1adc58a87468d6f 0xc5a35bca3d1196) (w 0x2a3235cc5351cfe 0x21a20d1c1a30d6e 0x1d1c58a874b0d92 0x232c390871b0c42)) (q (w 0x2c4c5fb46b785ca 0x11042998633097e 0x1cc451286b71506 0x2a4454387030e0a) (w 0x2f4454281a30d0e 0x29c454688cb0d86 0x2a343a28a3d0cc6 0x9c417a84d68347))) (q (q (w 0x95c169827d0456 0x126a25fc5b10012 0xb9410a87450256 0x266443d8109021e) (w 0x2b3c3a58cbf0a7e 0x2f44542871f1222 0x2a440d183b3151a 0x350c53844d78d0e)) (q (w 0x31340b74633951a 0x32fc26b8147034e 0x213c42c89110c66 0x1a1c54883b315c2) (w 0x2dc410a41478346 0x100c31f835f009e 0xaec36b812b10c6 0x29c4004825709ae)))) (q (q (q (w 0xc1938d43045a 0xecc0a3814501d2 0x18840d186871522 0x1d1c3d88a8f0e2e) (w 0x2f4454286531516 0x2d945124003951a 0xe5468003009f 0xe00181dd1505)) (q (w 0x77454185470c71 0x1c14383872f14e2 0x2d943a38745144a 0x2a4454784291516) (w 0x2f4454281a30d0e 0x2f6435c4147951a 0xaec004416f95ca 0x40bc20184d7845a))) (q (q (w 0x29c419f816f10b6 0x1c14383872f0766 0x68c5b28745144a 0xc3438a910e96) (w 0x2a345e88a850c42 0x2dda001c1470e2e 0x1514750416f843a 0xb9442389090656)) (q (w 0xecc19f816f17b2 0x29c451287050e0e 0x2a0c6a18b650e8a 0x2a443a581a30006) (w 0xe54681470d0e 0x2a340d18343009d 0x18e43e440038006 0x1d1438287070e8e)))))) (q (q (q (q (q (w 0x68c1fa86870d86 0x2662001c003151a 0x15e438b8cf70cba 0x14d419f81451506) (w 0x1a1c54881dd0c62 0x10a45478bd10346 0x29c43a287070e0a 0x2a340018a8b1a86)) (q (w 0x10247f188588007 0x13c26b8d02809f 0x125410e8a830ca6 0x197c4bb858b06be) (w 0xfd43a387450f92 0xd1c1c383b30e3e 0x2f445428a8b0d26 0x3e40d186871522))) (q (q (w 0xc4a88b65144a 0x88c32f8b5a828f 0x68c1fa8687028e 0xb7c06141478006) (w 0x88c28b8659014a 0x68c0d3813f0176 0x32ca0b7c003028e 0x8762c2857d0cf2)) (q (w 0x2d642bc835f16ad 0x1ec43828a8f0a6a 0x51c0b787470e8a 0x1a1c5488a7101f2) (w 0x68c5b28a25068e 0x2a346a1800312a2 0x32f45a68c14828f 0x216407481371602)))) (q (q (q (w 0x25441a4840502c6 0x2a441d987230006 0x51c17281a30d0e 0x3d1c44a855a82df) (w 0x2a3c7b28a8b12e2 0x2544543816f06e2 0x1a1c548853d0006 0x2a140a382e50346)) (q (w 0x2a0a0b7ca8d17a2 0xf5c15886530046 0x1a1c548822d0492 0xac6542831f0346) (w 0x194c264869700cd 0xb3435d80231506 0xffc10582b104a2 0x16cc185830d1696))) (q (q (w 0x351c74786e70de6 0x3d9454586930c9a 0x21644888325151e 0x213c5c688c511be) (w 0x230c423884b15c2 0x4ec09f80bb0446 0x2f44542816f0272 0x25441a48a87151a)) (q (w 0xecc391853d0006 0xb940d186871522 0x1cf43a24023828e 0x8e5468023144a) (w 0x116c495850d0ca9 0x11e423e856f1c8e 0x41c2208a8b1fb2 0x2b8442c8a8d17a2))))) (q (q (q (q (w 0x2a448298a251fa2 0x8c53881a30d0e 0x19e0a3800312a2 0x94405f828d0455) (w 0x388c16f804b00a2 0x25da003c0070a2e 0x10f41af870103f6 0x2a3c73787b1080a)) (q (w 0xecc39083490756 0x3f44570885901f2 0x19c54185471516 0x2a440d19053144a) (w 0x2a345e88a850d0e 0xc4a8802314e2 0x4124470404b828e 0xb7c0038a8f1b12))) (q (q (w 0x2ec11183250a2e 0x2a2c02581a70276 0x2e340338a830a8e 0x414c5128fd1108e) (w 0x29c45468bd1150a 0x51c3438a910046 0xe00189510346 0x1ec001400780fa)) (q (w 0x2d641f58f288047 0x1a403a874511c2 0x3e41a38a8d0756 0x1c8400189510176) (w 0x2a44011866314e2 0x1c38b81a30d0e 0xeac08382248097 0x254405d80f9151a)))) (q (q (q (w 0x29c439081a3138a 0x8c3438a910cc6 0x1f40258a830ec2 0x3bac794404b8006) (w 0x41244bb843d16e2 0x3e4034807511c2 0x2a3400389510176 0x68c1d9804b151e)) (q (w 0x198c53887210006 0xe01186871522 0xe00190531449 0x1e10d8fe504ad) (w 0x1392011c2d70435 0x12e59c8b3505ee 0x1ff2033c69307bd 0x135436f40bb86d2))) (q (q (w 0x141c66985568273 0xb7420e41398272 0x12cc28e413b87a6 0x1a0405187770712) (w 0x1d423e40a38eaa 0x51e1058250827f 0x154a093c3d3024d 0x17da0b7c0690236)) (q (w 0x8dc27e41fb8d4a 0xe9415442238d5a 0x10740eb83f2844b 0x15aa154c3950846) (w 0x12e410b42b19616 0x3410a42178a6a 0x140c006c0170026 0x354c16e8ce7191e))))))))) (q (q (q (q (q (q (q (q (w 0x177c00640138d4a 0x164411e401784d2 0x3216bc61d0c32 0x332416b85dd0ba6) (w 0x5c27185f8861b 0x2d7c30e8b5d1836 0x194038819e872b 0xa24147821a874b)) (q (w 0x1de1cd807687af 0x36b21efc0a30019 0xfc061808d0142 0x14442828dac807f) (w 0x43c055403f807e 0x4ec11183828143 0xec7b440ab87a6 0x4ee1628ff8821f))) (q (q (w 0x8a111c1e30931 0xa14128402384b6 0x14400342858666 0x9f482f405184ae) (w 0x86a1c1c1e70842 0x159c10c867f04f6 0x352c00685e30a56 0x1cd43d682dd01aa)) (q (w 0x1e54342800c8433 0x1eb406a83d90566 0xa4c371427b8e6a 0x7cc28b807b017e) (w 0x35413d8219015a 0x7ca056c7ad05ba 0x339400685170bce 0x1ab47678c8f0dc2)))) (q (q (q (w 0x35426986c71b8a 0xe3c1c880d30f5a 0xa9c5c48dac8433 0xace22e807d1ca6) (w 0x8141358e531fd9 0x1a9479e81fb00fa 0x8166db870f08ba 0xf741d2856d0b35)) (q (w 0x2bac0658ee70216 0xe92065c6a50b62 0x32084c1490212 0x1a943d6826f0c1a) (w 0x28c137800c8217 0xc52051cd990f3e 0x1d4218426b85e2 0x1ccc6fe426f80d2))) (q (q (w 0xb3c11d800887bb 0x1a94647810a87ff 0xf7a085c2dd0f5a 0x305a1efc7ab1b9a) (w 0x31b459883dd0ada 0x354c35287330bc2 0x1bb460444098f56 0x28fc06989528843)) (q (w 0x1dcc1898a168847 0x594045431396f6 0x22e12287351e0e 0x596030806d06a9) (w 0xad4122c5970019 0xd5639a88551b32 0x5400580110429 0x463d18c568017))))) (q (q (q (q (w 0x1c542ab80d105f1 0x2fc431283cd09be 0x1d544d787a31b16 0x5600585250e6a) (w 0x34603a821f0435 0xbe600587a315b9 0x85e2928667042d 0x2c0ae8b8f08d5)) (q (w 0x10c63d6864e879b 0x420cac00b0329 0x2dfc0cf4011802a 0x1f44ea40159436) (w 0x11cc2598470833f 0x11c621d845d08f2 0xf2e00581d70795 0x32259c2371989))) (q (q (w 0x1b6c38486af1f56 0x21542b444b98dc6 0x13260058735056a 0x379a269c08b1585) (w 0x13567838ec106e6 0x135e5528653096d 0xd0c03783810315 0x39c836438186de)) (q (w 0xd0c33083b10e4e 0x39e38c837105ca 0x246a27ec0f119f9 0x14946bd815d171e) (w 0x141e56185038016 0x277a28ecd2f0fd9 0x62c1d5851d01c6 0x1c641b883b30e46)))) (q (q (q (w 0x74136451d8392 0x2fec19283a90586 0x210c3f6840b0652 0x1c641b88863109e) (w 0x13f200ec34905ca 0x9b61a482e50e4e 0x3dfc13882f50675 0x6e407342f58016)) (q (w 0xc966f6840481cf 0x13f628285110019 0xaac10f8ce104a1 0x188c121893f042a) (w 0x85210fc5b10e7a 0x79426d803f010e 0x234006403f82ca 0x7947d2803f018a))) (q (q (w 0x1c6412c403f82ca 0x19ec25c40879582 0x1a4c2ec408d9cee 0x9dc40740c58e3e) (w 0x21c20b2c67518ee 0x2320f2c21f0b62 0x30f416e8e770eae 0x1352046c00b1ffe)) (q (w 0x2a9210fc00b0a4a 0x90e11685b116c2 0x12fc43880751ae9 0x68212cc00b0b62) (w 0x4740ab8c6107aa 0x153a08ec00b03a2 0x2c768811d16e6 0x4745c78d82823b)))))) (q (q (q (q (q (w 0x88208eced11b3a 0x1142a9415783a2 0xf4c00a40458236 0x2daa00ac735024e) (w 0xb4c1e441278b9a 0x246a0d0c00b18a6 0x74677e85510ae6 0x1e040f2c1e504b1)) (q (w 0x462f480108443 0x1a5c34687a90c15 0x20fc5d38b0111be 0x9de31086931072) (w 0xaae3938697139d 0x213c46c8d931185 0xd9c15588c9174e 0x38413b830b06f2))) (q (q (w 0x1a4c393834505ca 0x182213bc6210e36 0x9dc2db87511cd2 0x110c074847509d2) (w 0x379c54c854f00ea 0x26842f5830708d6 0x4456186931a42 0x2abc242853d063e)) (q (w 0x135c55281bf14ca 0x4600584c51576 0x1534656823f1c51 0x28c439e846b1dfa) (w 0x165c70885a90022 0x257400589810a4a 0x35b2008cb7b151a 0x3a423d89a115ea)))) (q (q (q (w 0x370c71085b3047e 0x1ce4242834510fa 0x28c213bc4630a4a 0x3844561827703ca) (w 0x2a340088abb05f2 0x465bd895d1302 0x26842758151104d 0x12ac21c834110ce)) (q (w 0x2ef40ba8d871462 0x204445c88af17f2 0x240c47e89011086 0x264561834b041e) (w 0xc1c54c842d0cda 0x2abc242853d154a 0xdf407081bf14ca 0xd2c33684b68133))) (q (q (w 0x3845fc88431206 0x1a5412c41e586fa 0x28c41108ac3002a 0x44560809903ca) (w 0x2aec546895d1302 0xb4c13e82f48023 0x5639e8157024a 0x2a620abc6470021)) (q (w 0x121429e8307085a 0x2a9455d8a65155e 0x21f42388d828443 0x25744f189a104ef) (w 0x2a340ab8ac10442 0x2b0c28180108443 0x11c400642218442 0xa9e005815d054e))))) (q (q (q (q (w 0x2b0c2b483cd0a99 0xc1c54c842d171e 0x2abc242853d0a4a 0x2a9439e8abb14ca) (w 0xa9c26c825885eb 0x28c417a85b110e2 0x440ab8ac10442 0x10ac8284011951a)) (q (w 0x3ffc16e808d0cf6 0x38a46f3408d87ea 0x165c1b981579be6 0x87e0058f07043e) (w 0x3c0c2e183c10d39 0xd1417280e1037e 0xd52110c0f10e36 0x26841108ac30ad2))) (q (q (w 0x29945578f07043e 0x88600581071532 0x6c72580830945 0x8c41dc814d027a) (w 0x5d40bc80f1045e 0x1f944d08dc91aba 0x210413d8ae10ffe 0x2f245888ac31072)) (q (w 0x1c9c1108ac106fa 0x2abc24282e5068a 0x3840df82dd14ca 0x107200dc00b1302) (w 0xf44041c3370966 0x20a0a6c00b024a 0x4e482840838016 0x20c1e483010d06)))) (q (q (q (w 0xfd47ff873d05ba 0xe12041c00b0a4a 0xb46dc90510eea 0xb74662823704a2) (w 0x2c0418cad00da 0xf2419981ec805b 0x32b4036802d083a 0xfd47ff82dd0106)) (q (w 0x3ffc0a681f30016 0x2c66b82dd07ea 0x2dcc21d813e805b 0x3aa417b891b1be6) (w 0x4946e88e2120d6 0x20e00585250e7a 0x54425281ab09f5 0xf0c0ba817907f2))) (q (q (w 0x208462c88111602 0x1c7c2e1890311ee 0x4e61be8bcf0e96 0x2b0c21882250159) (w 0x5bc04189a10272 0x6c518802d1582 0x29945578485154a 0x6fc00882dd0d86)) (q (w 0x25744c080e1151a 0xb613b801b8016 0x94c0f980610049 0xb742d8859b19ae) (w 0x1c8c11040618016 0x2a3401680611462 0x42c561895d1302 0xe2a016c0110036))))))) (q (q (q (q (q (q (w 0x82c012830f05c6 0x28c42d8859b04a6 0x2f3c481884317f2 0xb4560871906fa) (w 0x38400d810b1586 0xb74546895d1302 0x3fcc6ad401b8022 0x3ffc00585ad0c6e)) (q (w 0xb7400d839707ea 0x2f345fc40258022 0x1664006402d8e32 0x11ac0ab40618b56) (w 0x2c08e85ab0b32 0x141a041c01b0022 0x257404189a113c6 0x94560801b151a))) (q (q (w 0x2c3d680aa804b 0x342c1d188528107 0x7d2055c5250912 0x1d4221849308ae) (w 0x74429640ad8746 0x2ac0568cad042a 0x54041816f0a4a 0x6c0128a310e7a)) (q (w 0x11c455240118022 0x574481800d003a 0x19b45618f0f11ae 0x191c56083711bee) (w 0x12141838a990e36 0x7241d08a65155e 0x445248abb12ba 0x2b0200ac00b151a)))) (q (q (q (w 0x257413b8d850132 0x366482884c88037 0xdc438c8df6803b 0x268400d8a30804b) (w 0x1c6c0e4905b0316 0x3841b783071532 0x32ac137401b92ba 0x264518845d0b9e)) (q (w 0x2b0c0458ac103ca 0x2c55d895d0036 0x251421b8c848037 0x233c6b685cf154a) (w 0x19b4787890310c6 0x545608a3106e2 0x2aec00d89810c8e 0x441d08a49090a))) (q (q (w 0x257454683071532 0xb8c59e40158016 0x2b041398bc9074e 0x26845188125043e) (w 0xe84561905b0316 0xc1c54c871b0392 0x29241b78a8d002a 0x6e4ae80e10022)) (q (w 0x4f407a80eb078d 0x20d416480b50102 0xd4c13c882b0fa6 0x321c0ba81790532) (w 0x318c42d87fb0fca 0x7456082730ba2 0xdbc070801b0f02 0xe845328aaf090a))))) (q (q (q (q (w 0x2a340088a490392 0x6e00a86c312ba 0x1cf46ec848f040d 0x37dc8378a311342) (w 0x2b0c3238ac106e2 0x6c4c080ad0a06 0x7241d08485002a 0x1c6c29280111492)) (q (w 0x257454683071532 0x56835800c8023 0x3841a28e0b0231 0x2c56a401b86fa) (w 0x2060058270803b 0x1b1a041c00b1839 0x2c5ca408b8016 0x2ae0058cc48133))) (q (q (w 0x2e0a056c00b0711 0x2c47840b58016 0x3d6005849081d7 0x2ab2085c00b1459) (w 0x2c23541198016 0x4960058dce823b 0xf2209cc00b1105 0x2c7bf413f8016)) (q (w 0x55e0058c24829b 0x38920aec00b11dd 0x2c74e41758016 0x7960058c8c83a3) (w 0xad20f6c00b15e5 0x2c36641f38016 0x4b6005812c83eb 0x2dca103c00b05c1)))) (q (q (q (w 0x2c344421f8016 0x9660058d668443 0xe0a065c00b0195 0x2c10c42718016) (w 0x9ce0058d508433 0x12fa13bc00b0509 0x2c2b642798016 0xa1600584e684f7)) (q (w 0xf7a051c00b0145 0x2c20442998016 0xa9e078801a8017 0x1d410d8dbf14b9) (w 0x10dc4a242b5842a 0x46066801085c3 0xac20d7c1af0b7d 0x46008807d0a4a))) (q (q (w 0x9ca158d0510601 0x2e246f342738f5a 0x115c31f42f5843e 0x170c52d42f989fe) (w 0x3d609180f48603 0xb45ec81351f81 0x1d2c39180250766 0x9c2016c37105ca)) (q (w 0x3209ac1e70342 0xf0418041a18b3a 0xc061b7806e84e3 0x20f2008cd430021) (w 0x2f1c6ca430f80f6 0x2b62199c37d1622 0x163410084ad094e 0x2b04080819a8403)))))) (q (q (q (q (q (w 0x29244ae801114fa 0xd4e00887ae8683 0x210c05d816516d5 0x59638c8bdb1206) (w 0x59445f82971619 0x1d2c40e80e106fa 0x596329866d0d26 0xd5625384a115b1)) (q (w 0xd545578a6502c9 0x1a4c33686530c42 0x114a0b2c7191586 0xd9e3a5844d0b92) (w 0x242445b8f4310ed 0x17142b28e9b1d0a 0x19b4310836702ca 0x29f45c083071532))) (q (q (w 0x2b0c3a587190022 0x3a40dd813c82cb 0x9e419e80551ada 0x240c2d8873b1002) (w 0x31246ca82e31462 0x1d2c070837d0666 0x8f2171ca990cda 0x329c12389a1011e)) (q (w 0x79c56185b30b96 0x91c04743339ee2 0x26847998fa91236 0x23e7b881e71416) (w 0x28c413c80691885 0x207424e8333011e 0x4453e8aaf14ca 0x2a3455d8ac30af2)))) (q (q (q (w 0x21245a243739302 0x2b4c12943799136 0xcf409f840f019e 0x1d46ba82f71dce) (w 0x16c409a873b04f2 0x2c6c2ae40cf83ce 0xefc1dd884315ca 0x2d0431e89111212)) (q (w 0xdcc23f86990b92 0x26040678a3101f2 0x2abc1838a9905c6 0x1d2c0088a7d1702) (w 0x5945528a8d1586 0x2aec1a08a4906a6 0x29b4047413592ba 0x260418380cf1462))) (q (q (w 0x2a9409a857d0b8a 0x29f41a98a8d02ca 0x29242bc895d0022 0x4d655d8ac30682) (w 0x8b41d38ca30a69 0x20741be88bf0bae 0x28c42bc8aaf14ca 0x29f41b3895d068a)) (q (w 0x194c31083550022 0x156438c86930cda 0x2b0c0088a7d12ba 0x242417e8876827f) (w 0x17142b28e9b1d0a 0xc1c54c8621027e 0x1c640088a7d1702 0x286209fcac30e96))))) (q (q (q (q (w 0xf3c13e8cd901a2 0x16c4311858f127e 0x3ca46ba40d18e76 0x2a94068827900ea) (w 0x4d41a28a31027e 0xd04524857912ba 0x20b42c340d19576 0x4fe2568354826b)) (q (w 0x5962b185bb0269 0x7141b780e12075 0xd241008833026a 0x21fa09ac71b027e) (w 0x71c27c84651102 0xa6c74982670806 0x340c26583b5057e 0x21dc09788df05ce))) (q (q (w 0x242c486845110c6 0x3a6c22989111212 0x259409a87510aca 0x4fc1de834902ca) (w 0x4d6349871b0c42 0x2a542ac88970b0d 0x114c4628753121a 0x120c22680ff0b92)) (q (w 0x18841de813f026a 0x1a4c1838a990e36 0x2b040588aa509ae 0x29f45c08aaf14ca) (w 0x4d6561895d0022 0x24d42ac8a131519 0x36544818863119e 0x26842bc83071532)))) (q (q (q (w 0xd2456183711ea6 0x1d843e2801114fa 0x34409a895d07ea 0x14541b140d19576) (w 0x172c54689a10b3e 0x8f209ac5b30b76 0x26840e98ca711a2 0x16cc2dd85cb151a)) (q (w 0xb1427a8592827f 0x3ea41b14165838e 0x23747ef8ddc8403 0x18841a481c7058a) (w 0x127a133c693077a 0x2f41db82630df2 0x24d428a82011342 0xb14027426384ce))) (q (q (w 0x20cc49a8043103e 0x29942e48135027e 0x13e1838a99155e 0xeb45d380ff16d5) (w 0x233c6808859076a 0x11443284135838e 0x242c15f812f0466 0x13e4747849f1932)) (q (w 0x20cc411887f103e 0x8ce34988751052 0x210c2a581370615 0x232444486f70dea) (w 0x113407f843308a6 0x299402781350466 0xd2426b8b81155e 0x156434983bd0e36)))))))) (q (q (q (q (q (q (w 0x2a64561854712ba 0x29f40588aa5060e 0x3c8c815404f8022 0x24d428a82011342) (w 0x13c24e866f02ca 0x2b0c0588aa50d26 0x167c1838a990692 0x29f44ae85590006)) (q (w 0x131482b404f8022 0x35e433588331596 0x2abc53281c704ce 0xc1c54c83491702) (w 0xdbc4c0813f06c2 0x4d60088a7d1586 0x32744d081cf0401 0x24d41198515089a))) (q (q (w 0xef45578a65026a 0x167c34983071532 0x2b0c1b78981027e 0x4d6018801114fa) (w 0x4d424e866f04c5 0x260409f8c430062 0x167c027836106de 0xef42ac85470006)) (q (w 0x2e0455783071532 0x2c4552869309ae 0x2aec0088a7d1582 0x25741a083491586) (w 0x132c1da8f80809f 0x1dfc6e98aca826b 0x3d6c2d6866b086e 0xdbc17f898118a2)))) (q (q (q (w 0x1144173813506be 0xef42298d0310ee 0xc1c54c871b0c42 0x242c43188b7025e) (w 0x3a6c4b289111212 0x13c3a885c50a3e 0x1a4c1a083f50692 0x2b040588aa509ae)) (q (w 0x2b0c55d895d155e 0x13e0088a7d1702 0x3d8c79f869b06f1 0x4d61bd83690b92) (w 0x29b42d08f63011d 0x2fec54683bb041a 0x299424b85591136 0x1c640088a7d155e))) (q (q (w 0x4de1838a990e96 0x33e06783531519 0xb8c4c081371462 0x210c42788f712ba) (w 0xc1c54c8c731206 0x33ba09bcac30e96 0xbdc19c83a707a2 0x1cec13c80751aea)) (q (w 0x4dc1a28a310b62 0x1c644ae801114fa 0xa8a03ac3071586 0xdec78181351e42) (w 0x33e067895c826b 0xdf44c081351462 0x23dc4278b0100ea 0xc1c54c8c731206))))) (q (q (q (q (w 0x2e044ae8aaf14ca 0x2b0c3a5801114fa 0x2a940278abb01a2 0x1684199808e826b) (w 0x33c5188559151a 0x4453e82e31302 0xc1c55d8ac312ba 0x6ec0bc408f809e)) (q (w 0x26046b680e1010a 0xd1451880cf04f2 0x204424e895d011e 0x2aec33987631206) (w 0x344561874b0e32 0x192209bc04f060e 0xc1c4ae808f019e 0x2a9409b837d1302))) (q (q (w 0x13c5248135093a 0x120403a8a48811f 0x79c2d0818480eb 0x21cc2ac81a30296) (w 0xc1c54c8c7311ee 0x147c2e28a490e96 0x26041af801114fa 0x2a94047807506fa)) (q (w 0x2b0c02780d112ba 0x7c1cc40759576 0x2e746c38c511822 0x135c54c866d0c42) (w 0x18ec3a58aaf060e 0x2c0445c86650b92 0x4453e88f711fa 0x32d425b408f8e32)))) (q (q (q (w 0x13c03a808f019f 0x23e55d8ac301a2 0x3a6c4848ae5019d 0x4453e8075011e) (w 0x2aec561804f01a2 0x33247d482d680eb 0x29f42ac8a8d03b6 0x218c46789350022)) (q (w 0x1f1467b89031342 0xfd41a483711816 0x13c3b0871900ea 0x4453e8ac301a2) (w 0x2a340148abb12ba 0xcba027c95d06a6 0xa454640758022 0xb1401f8934811f))) (q (q (w 0x102a01fcabb0576 0xc341ca40cf8fce 0x13c3e18513020e 0x2a3459081010022) (w 0x3460c68a4900ea 0x1541288fbb08f5 0x4d60d48a31054e 0x1b04249875f18cd)) (q (w 0x94c15a83d3066a 0xa3c09a816f083a 0x1a3c148826104ca 0x268477b86250876) (w 0x41c0808ac101a2 0x1b8475e8e431302 0x2a343e1851305ba 0x440278a4900ea)))))) (q (q (w 0x16c4129413592ba 0x1a3c1478a011462 0x30fc59585f9091a 0x4d40fa90111586) (w 0x3444d082dd1d7a 0x38408387190f86 0x13c721898106fa 0x2b044ae801114fa)) (w 0x292403a8a8d0202 0x1a3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,1835104),(2,1769950938648330244),(3,1035927980860309638),(4,11812520072),(5,1148550411634614431),(6,14631420108),(7,963870386419859607),(8,1761333),(9,9445881516150925041857),(10,9076766471448373223574),(11,9445746398264686805151),(12,100609676443681),(13,309501634506863772821818097672),(14,140200686117036),(16,139104932773974),(17,132502762094644),(18,314474552304843221314440699936),(19,138546787024920),(20,140203840512152),(22,4259620491319155632250237210763289),(27,4685909879624235917343),(29,7261870192367526728186649626689543),(30,2576168112700127722386565512773654),(31,614090803336742198309974188081),(33,1116978479695929377),(34,1085476924556763271),(37,1148518520964956292),(39,136355549216821),(40,1035937327917334664),(45,262460819450183652363227676676),(47,131952066896017),(48,14832746653),(49,2576168112700127735912759235444767),(50,10268778631),(51,420610109544294033325885302574594197520437),(52,1122439),(53,104465886863495),(54,9731907717),(55,792320012116377257676275900445),(56,10268778629),(58,136349643186229),(59,139100503253044),(60,87971198124048),(61,1187977),(62,1253513),(63,9408947487359112798260),(64,12483674284),(65,140204578291884),(67,5152356036066554791174276804681748),(69,106115557081140),(70,1139547061341692097),(71,1148554260528693344),(75,389300641935207681905832873525591345864708),(76,140200551833772),(77,389300641935232441916208542080267184160785),(80,8818259823696691724431),(81,77078356160951922378596404),(84,71939277558301698171461791),(85,139101174472878),(86,139100905914420),(88,1139537709519003701),(90,9445872497403912134830),(91,673467491848248150193405566990),(93,93091900318794869966807060),(94,1116979579207557153),(96,123708011634841),(98,314473646385435442613838282814),(100,38388006967746290789048373),(101,9408924972107942797365),(102,1843415),(103,2292179711696147481844534563176480),(104,136349642915893),(105,12953264180),(106,1153061708514320560),(107,1108007568553951367),(108,5172638443557279826206146493120665),(111,107598678058756990325628973),(115,2535556245423401041441494002794520),(117,16980385926),(118,14362550358),(119,140752589136017),(122,968387730009636996),(125,12617965620),(127,13208377720165559361615),(128,16980385985),(131,1974501),(132,720663361822580789),(133,97868213100596),(135,2194765593743438132360505210396327332390070581572409638916),(138,100615582834820),(140,9408979020801700782132),(141,12282290311),(142,119861197504711),(145,118211392823431),(146,9445872513898734149806),(147,21103644603739337658778825546034151455),(148,567611759503734256304188192348828246310941),(149,11074052148),(150,1085491218207727668),(151,3449191),(156,9408965508355497320620),(157,111225344864159682557124625),(163,96768164429861),(166,105015642783903),(171,1148557009375518913),(172,67102393593621030745907342),(173,9224385467181551575197),(174,1148557008704118973),(175,623979815212817127169307402387),(177,2393485284176568275008928950255638),(181,1085498366040055973),(182,2576175538829464527169595507990557),(183,132504104657031),(186,139098892509337),(190,9298154414233064145051),(192,314474552120375780577210785817),(193,986376289995956364),(195,507587455961990950708201242668),(197,314471831225602389870454767636),(200,2039901),(202,1148550411634614487),(203,62870636590030026458628232),(204,68009751991578509574258824),(205,136354474942489),(207,16174915737),(208,123709890969806),(210,1144036915261579422),(213,386578382959305066761281567924922548912145),(215,38388006895676051561898013),(216,864777999537676313),(218,96718751551107552250159121),(231,923325345322639495),(232,990892533604221060),(238,1876121),(242,9445872508950931685428),(246,116008745582729),(247,125732897218704626883469329),(249,9408979023553701331164),(250,1148550411634614465),(252,108505778346419773397311553),(253,140203907670151),(254,77380661375801479444799633),(255,633902074024950218950148726942),(256,74961702841846459052318865),(257,14765301894),(258,1148550411634532505),(259,76473450416678704055296052),(260,711654509541597217),(264,1315079681447600132),(265,1116993323170594948),(266,9798992004),(267,131956899324119),(268,9408924951217624711220),(269,11812503688),(270,21104030009141631691574044039229947933),(271,118210855846020),(272,77078356138423477672861853),(273,15100780697),(274,77078319244919384315232309),(275,14161658060),(276,279807395833728110513388732462),(277,1026915284114505781),(282,14362271799),(283,12282355879),(284,11745419399),(285,15503581351),(286,15101280465),(287,136354408931537),(288,15503515783),(289,1022613432602800716017547673694),(290,139103053660364),(291,123709957578897),(292,1035927981531652230),(293,16711688345),(294,11208532105),(295,132505782485127),(296,96768164659336),(297,11812520100),(298,12617556020),(299,11141415048),(300,9445881516149313994911),(301,11611185204),(302,11007057972),(303,1806001728584532012),(308,1153045214363123871),(309,103366643712052),(310,255035295351214090317166010393),(311,127003392024702),(312,2576106207839629090034713740173334),(313,9408924951216752140441),(314,16711950360),(315,7047507517102942773384),(316,8523422688884007436341),(317,16174760113),(318,12953460911),(319,8781519478279179124878),(320,130870204740245898366582796),(321,9445877012551230136485),(322,1107991623890296884),(323,515044717463179285298995593348),(329,138554371768461),(330,1117010915356762244),(332,77078356160951921506205748),(333,59489443474633438990124932787111059488),(334,1148554809277931677),(338,16107044928),(340,633902076238582025793431773337),(341,3991987216445864941503620972782266136431878188),(342,309520675531379683284700413984),(343,12282011700),(344,9335169526509598154925),(345,1148549861878718617),(346,1085491217066770566),(347,131402243891334),(348,1148557009308385505),(350,2576138394884560044429112944885777),(355,61146779990770191806619569453269368848),(357,1139543211976679577),(358,11879702673),(359,16174686383),(360,631425591586592153365460287678),(361,12953460909),(362,11879686289),(363,140752589668512),(364,9298271534214339461316),(365,12953460881),(366,16174817457),(367,16174686353),(368,487786158579730872423454089269),(373,4482726996960209450631394123767840),(374,11437373172956122243091),(375,12282388532),(376,12550823988),(377,12013690932),(378,9150553421900795674756),(380,132505581248665),(381,8892393607403165581487),(384,792320012116377255477185519645),(385,14056855885013754445856),(387,2031845),(388,3210026233041367851037),(390,140754602959008),(391,15101100177),(392,136905774579798),(393,9482765999846794141748),(394,103366039732276),(395,12617924660),(396,11946721332),(397,127005405511704),(398,12617809972),(400,20771581025887237229109400102475399190),(402,2576168112700127735913859015704608),(403,11437260579666835849238),(404,93695551342177711003418671),(405,93696436785893249061896214),(406,17047003262),(411,104465886920854),(415,97864924012605),(421,14020088505352818434077),(422,93696104726487173115076630),(423,314473646274561299195126587417),(424,792374714829082662683344609305),(428,38387896246749454301323311),(429,5152281742740121736583994464714894),(435,38388006967746293205229647),(448,2576106208443538593015117901963284),(451,108505778278839387553194006),(454,106115557072948),(455,106115556941876),(456,139101174472756),(457,999917328065093779),(461,139100905906228),(462,274853519207739438184538759212),(463,1842008532686258180),(466,84122438541365),(469,314474553264073912597447180310),(482,7748766888976957276835357435682910),(485,1139543209829195929),(491,15906218120),(493,860288146021327007),(494,9445881514501657575622),(499,100615582826548),(500,1153045214429700129),(501,4482880502129876018672452749418528),(502,1144019871287656606),(503,1107991073731559476),(504,17114800353),(505,1144019320927789214),(511,132506654728328),(512,14429905031),(520,1013431975908991133),(523,9335178530961013350561),(528,309520979644560113945488588829),(529,1026875694917255192),(530,14093884498192558989367),(531,126035128867268016493469716),(532,16980582641),(534,21104030014092485154350856367713730626),(535,7748672788608087735567183300198447),(538,11812520089),(542,292173496603562474858977927190),(543,309511306356250648310832168991),(546,136903559659574),(547,16711950493),(548,2576153250165031459983562138394644),(553,38387896287281850947977286),(554,26296534923593984560586777),(563,2535588436701712204813492971274257),(564,1035945575865442438),(566,6490965339398829265720892677603353),(567,77380587633869427754631340),(571,16980582557),(579,15053020595190753755202),(581,314474552120375782776435376159),(583,100615985537171),(586,135802303840308),(588,1310873),(589,16577232948),(591,38387564200851427920691238),(596,15101075609),(599,67128407373934418065678654287443755030),(602,131956765106329),(603,2031716),(605,1139542662422175796),(606,108313439240333),(608,1148518522240204950),(609,105563384741952),(616,314474552821352054828417941533),(617,1139547061274468478),(619,136354877808745),(626,100616522317956),(629,106389641527147772424486943),(633,136905304703062),(637,277330608654923736974124138512),(638,123709689569425),(644,314474553079768619039928582175),(645,2576175539736011340463570250293277),(647,1153054010859167904),(653,106389641527148872808505361),(654,21104029996758603524979576041539805209),(656,1032478869355459468289835966483),(657,314474552489432272435614572573),(663,9076816019291618295955),(664,314474553079777631738687561757),(668,136896043286552),(675,314470925933374893678213390389),(676,108202919607636519708975187),(681,132504104517768),(682,140202162249863),(692,1148554259388358860),(696,1605779),(698,100617126215815),(699,15369773275),(704,1108003719927357575),(708,32702415033071574984971967466806802440969645334572),(713,2292184664665230442980263334379552),(714,28317776302992558027903688022739890441053253287940),(717,127005875372168),(721,1148557009844699232),(722,1013431975707672733),(727,21103847425351937794003856275733217300),(728,15503646887),(736,10738671766),(739,10268844169),(747,38388006967746293205024828),(749,2089209),(754,549915581042350186385196155090118658752532),(759,103366375276596),(760,1008928926440464542),(761,100065826603062),(763,15973802119),(769,122408351476000664844861506),(781,633900261816956547207403921565),(786,15436906723),(788,15385147569556574478396),(789,139654150996065),(792,126458199605381),(794,1967609151861464174380842211336206),(795,1153060609472446652),(799,13960265881),(801,136903559790678),(802,15100780691),(805,8265006123022223089814),(808,13208440776058035019846),(811,38387896242220013063675951),(813,13208422760010325221414),(814,87421443301508),(815,16979828788),(818,14093884498193834369118),(820,1035945575865442455),(830,1196169),(837,1080994217999302828),(838,1720444884026351671),(839,1135037413527748780),(843,108203030288100962167349295),(848,3568273057008844520987282489614879135558271005),(849,1116971876787429407),(851,1108018014988288207),(852,139104395993293),(857,864791187838902297),(860,114855701297610190945681460),(863,32039153918684608174850087),(866,314474553079606472410241867796),(869,132506252394582),(871,111225344855152483302383633),(884,11363568183911840456729),(904,693275137198014489384867495944),(918,633901471333108000992504938695),(929,1153060608935755995),(942,15089999660526313381934),(948,1711436585126035516),(950,140202430685341),(959,626472622134718654160500687036),(964,1720444884026638398),(965,1445725306757038142),(967,139100503121972),(969,37783101291044110783127597),(971,1153061708313116862),(972,7896012694752540540980),(983,136353803935769),(999,1751936540138848260),(1001,1751958533056086060),(1002,1787965337157812228),(1004,1823994134176776196),(1007,1769972931565568044),(1008,126035128795207673676472340),(1010,3514653),(1012,20273120547284908781218140492195577876),(1015,9998612718994336612418),(1017,3481873),(1023,3514649),(1024,3547417),(1025,1153060604707446836),(1028,3318043),(1032,3547421),(1033,3383583),(1036,3547423),(1039,14905541226988472623148),(1040,314474552489441279634735104029),(1045,1783483730447679532),(1047,1819512527466643500),(1049,14942340130748496445506),(1057,3547445),(1063,3547447),(1064,1080987070233444377),(1066,140204713058509),(1067,11946795060),(1070,172882219891467661308025227170367893020711),(1073,3547457),(1074,119687567288493311217205314),(1076,2576175538829649066693219569819701),(1079,9298023809293376258100),(1080,118209782268051),(1082,14610298737421724516418),(1084,127243944051482240049889330),(1086,15503966423),(1090,2810177),(1091,9371954918371362455710),(1094,93996380822013768234164253),(1098,3318105),(1110,2292179711696774801765023678332960),(1111,3514721),(1115,3416421),(1117,3481957),(1118,114360417583239),(1119,38388006967746293205008422),(1125,16711688304),(1131,17114521807),(1135,3481969),(1142,4422080338314117699579800034803847),(1145,3434472669205577010997255577311419462680887300),(1148,1157548814124654728),(1164,7895909108658213396501),(1165,136354073264332),(1189,1107986125392363572),(1190,1116993323170717828),(1196,4219246330294658315468693994274948),(1209,139104395993248),(1214,14647106643980540108804),(1222,7464808182514804135206361469042733),(1225,1026918581844230196),(1235,9298240002969432629444),(1238,1148555906574942260),(1241,1139514070556450970),(1242,1148522920622260288),(1243,127007553347720),(1245,314474553264303625318252920892),(1246,1135044011402985664),(1247,11437274089914821238809),(1253,10268770327),(1254,1148541615004549255),(1256,1153061709319733421),(1257,131957302001805),(1259,14093884489946423025695),(1261,14093884498193632993367),(1262,968374536339898420),(1264,123709152592029),(1269,77380587633869427754893516),(1286,968361341596360756),(1287,136904298168416),(1290,77682819088773634267422908),(1295,96717644530288698296041501),(1308,114363101937799),(1314,6752310062980900307046),(1321,10268885125),(1323,314474553079768624539298619423),(1326,132506252247176),(1327,93091014645394101443600404),(1329,1144014365272825887),(1331,136349240836228),(1332,138555177050236),(1333,136899667083292),(1334,1843405),(1348,1144049557564473396),(1354,8195039304452853096163089016373292),(1368,1148557008100139191),(1379,14020088508101261893661),(1382,108314512900148),(1387,1720444882952806462),(1388,2353039321721917269672125079879748),(1391,3383639),(1392,3383607),(1393,14093884498192760234015),(1394,3416445),(1395,9445872513898734166068),(1396,14093884498193834369086),(1398,1148557007093506231),(1404,2056412),(1405,287228385538451353318900113433),(1406,93694961032856553415680031),(1408,3383679),(1409,3137917),(1410,1135037413527888044),(1413,1720453),(1414,38388006967746293205008432),(1416,93091900048575593386844185),(1418,1157562001754161216),(1419,7637834838364650610821),(1422,1148557007965921468),(1423,16980582625),(1424,1116981224716894238),(1425,2535581005434108737882547498123296),(1426,141295700901952),(1429,1153054010859307228),(1430,1148557009375428796),(1431,314474552489432272435614580767),(1435,17181360182),(1437,1013430326641557663),(1439,84672462872628),(1440,14093884498194169970782),(1441,15101214925),(1447,314474553079777608646191734809),(1448,1720413),(1449,9445872508950931677236),(1451,2576175532481275687022846613389334),(1452,16577429556),(1453,9372081033455855206592),(1458,2039991),(1459,86441664383096057816621070),(1460,8855450585157201887367),(1461,262470492037476332793191841836),(1463,17181909175),(1464,12617670708),(1468,9445881489758954447001),(1469,1802455),(1470,2040037),(1472,139654620700759),(1474,16980263069),(1477,1794205),(1478,3416373),(1479,1679517),(1480,633902378470167539337678536756),(1484,314474552120375780576875241497),(1485,2352920464364654436887582388551712),(1487,38388006967746293205090369),(1490,1013396238090027144),(1491,3383655),(1493,9335052421375286984858),(1497,9408924968811085684889),(1498,38388006967746293205024816),(1499,93091014604860055328366597),(1500,77380550699847784177729733),(1501,1148550411231936732),(1506,1876132),(1508,314474552489270128005286699033),(1511,14020097521897922011165),(1512,2040039),(1514,87421443293329),(1515,115457101809206639527968799),(1516,15385530382123178360885),(1519,3121463),(1520,11806208974138932191257),(1525,309521885637763895933809229853),(1527,9408974517204422500559),(1529,9408979020254294057170),(1530,16980582593),(1540,309521886338924824917369618461),(1541,14020097521899197399100),(1542,72846082459332233862955144),(1544,37783433336941040001228877),(1545,2352920464969264934159934936088608),(1548,1153054011731607725),(1551,2535603292888877994092713793224736),(1552,309521886043632799601534566432),(1556,77077212197062438848536726),(1557,1085498366040080493),(1558,138555176222816),(1559,7084410009701508677684),(1562,2576168110282645202702860428959782),(1563,126035128889807458127282244),(1567,136354543149262),(1569,14765047921),(1571,14161313844),(1573,5866771764702901993526),(1576,107598678099293235598630948),(1578,123705729687702),(1580,314474553264218049226603929629),(1582,309519165997544756919495245870),(1585,129359674799147903906914324),(1587,1126035161940942995),(1593,14020088513050473963612),(1597,96718234826099057001496593),(1598,9334737104521325355032),(1602,1761476),(1603,96718677547953526690521113),(1605,14093884498192089227295),(1610,14093884496544566927454),(1611,2150128559605231334346751075393563),(1614,314470925933374897526839713823),(1615,115759333092939423302336543),(1617,116011228913830),(1618,963857191877664901),(1619,1013431975908999325),(1622,1117010917370028164),(1623,139104932864215),(1626,14020097521898996146268),(1628,314466089639638478173122199583),(1629,106113879220276),(1631,14093884498192089145375),(1632,287236245327382478658266857508),(1633,1148524020133584948),(1635,309520675531366173035708284950),(1636,140752589529248),(1638,132506654990502),(1640,10738671749),(1642,711647910324084761),(1645,9113547359708362563741),(1653,16979828869),(1657,131956228079773),(1658,14093884496542821785631),(1659,314474553190408551085539557407),(1665,108203214782563847118823462),(1667,6378258787859984637345928530744111596724206686380807053262877),(1668,963870386419851397),(1670,77380587633869427754893522),(1671,96718751334929271772938265),(1672,314474552120375782775898505247),(1676,2393539754444991196451996392751135),(1677,7637744759774295195784),(1685,1085494518889906311),(1686,9297978754048064987190),(1688,9298194926832661831741),(1689,9445881521099733975103),(1691,9297978755151536250903),(1694,14093884498192089202719),(1696,314471832996706020120186093616),(1697,2040023),(1698,16712081633),(1702,108206203191135883687157858),(1705,1148550411634614491),(1708,1720444882952609847),(1712,118211392823449),(1713,111225344864159682825822285),(1717,93696104730989123407650835),(1718,16644120592),(1722,136349240860804),(1728,140204713115863),(1731,13134644792563942072388),(1733,9408979023552426025150),(1734,132505044304008),(1738,14020097521898996146236),(1741,14020088509750529450013),(1742,1117010915759415428),(1744,2056388),(1745,1148557009039663292),(1747,314474553079768621790184005663),(1748,11437233557518913232918),(1750,131956026753228),(1753,389329884951174371177438968872876080545810),(1761,15503909014),(1765,1135030266031128732),(1771,631425591254550762235765325996),(1773,1148554260596318343),(1774,314470018906806646048475709472),(1775,126036604642849102045700197),(1776,1117010917370028062),(1777,1148550411634614448),(1780,124826276771579287373799446),(1783,136354877857879),(1784,1144046262788169905),(1785,136355616866513),(1786,20771337599837721755952508793843449885),(1787,2576175539735826751410799204818976),(1788,609133602644441514852582883474),(1789,17114800369),(1791,136354877710435),(1792,108505446021268330798006310),(1795,14093884496544365289527),(1800,139104328851662),(1802,1393957207461124122863912534668262649907879961),(1806,1761413),(1807,14020088505353087230043),(1811,122609439654024),(1815,107598678099293235598630980),(1816,12987449133546267705376),(1819,1761485),(1820,14905446628856175190060),(1823,114362363879569),(1824,67),(1827,96718751551107551914565649),(1828,14905469169393964777511),(1830,3995921928164706455996816526426192),(1831,96716463916146683206115345),(1833,140202431144134),(1835,14020088513050138124341),(1837,16712081601),(1838,1157565304919687264),(1840,1157548813319348360),(1841,38387674912839417496821815),(1842,16711950529),(1846,10738671761),(1853,309520675531379683284700364822),(1854,136905304703030),(1858,38388006967746293205286972),(1860,17114800321),(1862,136899398647832),(1863,14093884491596093440062),(1864,9445881516150320652447),(1867,136902083084342),(1869,14093884491596093415511),(1876,135254360244374),(1878,140204712665245),(1880,9445872513900076564690),(1881,314473646385435442613838397520),(1892,314474552489265612859512143894),(1894,114362498031749),(1896,1802373),(1897,1139543211977195740),(1904,114852638899398225093468189),(1905,9372067517708096217153),(1907,1040435979809603750),(1910,127007485730952),(1911,9445881516149314142367),(1917,8265145769249180598430),(1918,1108003719927685270),(1923,16980304077),(1925,19608019637851744244579809760379093014),(1927,14020088505352482988085),(1930,115457101809195093984813111),(1931,1153060607593439420),(1932,138003609215111),(1938,136353804632183),(1939,1876188),(1940,1802387),(1943,1876115),(1944,1076474674043977864),(1945,1013430876330262687),(1947,1153061706366836926),(1949,7637744768021773295752),(1960,126035128795205474451865645),(1961,314474552120375782776435367961),(1968,106113543643272),(1971,5152356030023180206816579912515638),(1974,93091014645394101443641389),(1976,15100780677),(1982,1013398437381013534),(1987,11437373174605322559519),(1992,123707340349593),(1993,1116993323573371012),(1995,1116979575516307485),(1998,126456051982423),(2000,20771337599841348607198328976205774877),(2001,1116980129031184516),(2004,1117016417612955807),(2006,1148554259388268703),(2007,2535581005434108737882547497992209),(2008,124825944730198056974729238),(2009,1843419),(2010,716156463525953590),(2021,172884213794315999365151217887529065201710),(2023,114362498097287),(2025,13960249479),(2027,1148554259522642124),(2028,1035945575193837702),(2029,127004733988935),(2033,124826276857168574034927678),(2039,9150670551779823460556),(2040,2576175539736011340463570250334263),(2042,1135030266232430748),(2046,111225344864161882050142253),(2047,141304224686144),(2048,2352999694038547350184795199275037),(2051,7084265880767993774144),(2053,9445881522749001294014),(2054,136904298406012),(2057,136349710696585),(2061,141304224432317),(2062,314465182133594509959883964448),(2069,115457101755155196991250463),(2070,309519165776233357734605922340),(2076,419245490366227134823456305071734728589318),(2084,16979828883),(2085,1679539),(2088,139104865722574),(2090,1010196854899879905402200621122),(2093,4685909879623765975069),(2094,4686035998006323879967),(2099,15101100189),(2102,309504657153562302308401053728),(2104,408555275982403930960687833136),(2108,2576175539735826751408598570754077)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722678 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e8209acfad0441 0x1724605842f06a2 0x2c0457283710b8a 0x2ec3ff88610ff2) (w 0x2c44378871901c2 0x2ee1a487fb171a 0x161463187e502f1 0xdc42e285c910ea)) (q (w 0x4fe2cf8ed2826f 0x1f542438085026d 0xa1c0528c3e826f 0x59649a81db0402) (w 0x17242e2839f026d 0x1fa46958dfe826f 0x13c06382e914ce 0x384068836f0692))) (q (q (w 0x16409b40c792ba 0x38405d871100ae 0x2a6406381650692 0x2974220843b0886) (w 0x172c4d087210a7e 0x1543a587190a26 0x4fc56080bb0e22 0x13c2d985bb151a)) (q (w 0x26040708a65155e 0x257406883490086 0x66a05dc01114fa 0x25740088a7d027e) (w 0x2fba063c5b3009e 0x1eac30a8c3f020e 0x31c2ac8a8d0a26 0x4453e80bb1586)))) (q (q (q (w 0x2ee2d9895d009e 0x16cc2e584111341 0x29f42dd8a8d0a26 0x31e008804f0176) (w 0x2a3409bc5a11775 0x2ec0638ac300ea 0x112205dc04f0b66 0x2a6456189a10e36)) (q (w 0x1aa40838fd71f52 0xdbc05d804f027e 0x25744c080e101a2 0x152a063c075151a) (w 0x15f407b8b6b089e 0x1ba41a890390cee 0x109c3f08adf10c2 0x1fec3fc87ff171a))) (q (q (w 0x596070836f0692 0x395c34882bb1855 0x216c4818b41190e 0x20e45c688431602) (w 0x13c03a8a8d0a26 0x1d2c0088a7d1702 0x31c56083491586 0x2ec4ae898101a2)) (q (w 0x152c4428c8682f3 0x4f402b80350592 0x40e43e980f7106a 0x5940bc86e914be) (w 0x2e042d783b5075a 0x1b0c5578a651586 0xdbc02180bb0692 0x1c644c080e101a2))))) (q (q (q (q (w 0x41c54c80c71582 0x13c4ae801114fa 0x41c0638bee806b 0x1d4546804f006a) (w 0x7c421d830e80af 0x30fc59585e11fae 0xd43d5830d00ae 0xfd40278075151a)) (q (w 0x1a7c15e403581a2 0x1f543ec882b103e 0x2004290813d00b2 0x1d2467a89111212) (w 0xd7c1b683610ef6 0x268401880f30892 0x85449a8cd51586 0x19140778fd70c36))) (q (q (w 0x4fc3db86a91ee2 0x188403a8a8d0a26 0x37bc0838a990e36 0x2b0405885ad154a) (w 0x4453e8aaf14ca 0x25740688349009e 0x93a02bc0350176 0x2cec5338fa90876)) (q (w 0x28c47b8848f194e 0x144c1b887190316 0x21c0e98ac3009e 0x15c3b080d10176) (w 0x16603a8a8d006a 0x24d42d08a6d0401 0x25740438059038e 0x1d8401a80bb01a2)))) (q (q (q (w 0x1d4546851300ae 0x29b47eb4057809e 0x2a3402b8059826e 0x15e01a804f00ea) (w 0x21e2028e4f103d 0x204c3a887531b65 0x3cc1db8859064a 0x24d41af8805010e)) (q (w 0x1dec3ea87d91342 0x1edc0188fa901de 0x2abc53280eb027e 0x2be4536816714fa) (w 0x3ea465340318b42 0x604560408783a6 0x21c4d080bd0062 0x1d4546851314da))) (q (q (w 0x4453e8ac31702 0x2ec0688349009e 0x15c06d80e3006a 0x164546403192ba) (w 0x13c01a803100ea 0x9f4055841e8063 0x1e8c5bc81d707b2 0x16f456189a1006b)) (q (w 0x3e5c4c0404f8b76 0x26ca02bcead006a 0x325c4c081e1072e 0x26340c780ff0296) (w 0x236440c812f1ac6 0x2444485822f116a 0x3a3c349849f1fc6 0x299455284d70c42)))))) (q (q (q (q (q (w 0x152a02cc3c1155e 0x2b5c3c4822d1fb6 0x2b8456f8b010662 0x9f420980b480eb) (w 0x2be420b40878832 0x21c18d822b051e 0x24d428d85791da2 0x4cc0f081e91302)) (q (w 0x2924560804f060e 0x21e0088a7d0062 0x2aec03a88a90292 0x8d41728a7d009e) (w 0x1f47b089a10782 0xc452480111582 0x6dc73182c68157 0x194402c85410c0e))) (q (q (w 0x2434117812f11be 0x3a3c349849f1216 0x2ac55284d70c42 0x1c6c55d8aaf0782) (w 0x29f402783071532 0x2b0403e8f611342 0x2ae0188a490022 0x5746d183d708dd)) (q (w 0x17c46c540b18eaa 0x34344f5840d0e0a 0xa0205ac755163a 0x5a418280df0ce2) (w 0x1c6c0c78afd012e 0x25e0728ae11026 0x18bc3388305021d 0x1c1429b84371c5e)))) (q (q (q (w 0x25c1d383b92016 0x22dc0d580dd01ca 0x182445988ab1022 0x13dc05a857920a2) (w 0x2abc53281e9126a 0x268438d85fb0062 0x2b04756898105ca 0x4453e80ff15c2)) (q (w 0x2a643108ba70d2e 0x22a428d40979576 0x2d404b89350af2 0x2a9426b814903d2) (w 0x3ab402b89810162 0x17ec0558ac3164a 0x29f402783071576 0x44560807d1ec2))) (q (q (w 0x253202bc0311492 0xf141d38ca31616 0x2e9c5808fe30486 0x74204bc3071532) (w 0x146c2bc80ab9da2 0x7840f48981126a 0x13c04b88a900fa 0x13e03e8a310292)) (q (w 0x2ac45768efb0169 0x5240278ac3164a 0x28c413c8aa509ae 0x17ec03e8f6100ae) (w 0xc455d8a7d1492 0x15e0088ac1060e 0xaa41158d0914a5 0x18c4141822a812f))))) (q (q (q (q (w 0x1f410d80970b36 0xf2c16e8fff0f02 0x44524808d0062 0x18c4158822a812f) (w 0x55c03e80d50436 0xb7404680971586 0x3ffc0088a490062 0x15e5608057011b)) (q (w 0xc0a04bc2d30101 0x24d42c1834b09ee 0x69c0f081e91302 0x19b42de81490062) (w 0xc1c7b08a991342 0x1f40088a7d0062 0xc402b8a491576 0x2d616e82728163))) (q (q (w 0x11a42218ff503a1 0x11f45188279008a 0x13a41e083070c7e 0x17ec4c081af18b2) (w 0x16f4018807d0ec2 0x4453e8b811586 0x1140f08148808b 0xc403e8f611342)) (q (w 0x375c1eb86da808b 0x2ee3d682dd0d4a 0xf4c124804d0289 0x18c4115828b083a) (w 0x2400883070176 0x1eb416e807d0436 0x11401880b5044a 0x15c3b08a490162)))) (q (q (q (w 0xc403e89ca808b 0x562022c04500af 0x336c614879b0142 0xdf404180811302) (w 0x2b0416d827d05a6 0x75c1af80350836 0x268452483d90062 0x16cc2dd85bd1586)) (q (w 0xd6022801114fa 0x2924018807d1ec1 0x21c03a88a88107 0x2aec17283c100b2) (w 0x1c6c04189a1006a 0x2b0c56083071532 0x15c0088a7d1702 0x13a02bca490062))) (q (q (w 0x28c413c8aa509ae 0x44560830714fa 0x13e524803100fa 0x24d40db80570291) (w 0xc403e80831342 0x13e55d8ac3009e 0x1f402781e90291 0x146a027c0311492)) (q (w 0xcc449a884d115e 0x107411681e9074e 0x2aec03e82510292 0x2c742bc8ead1302) (w 0x1d542378289051e 0x3c945188da3060e 0x2b043d1863715da 0x28c417281031492))))))) (q (q (q (q (q (q (w 0x13c3d1863715da 0xd7c52480311582 0xd40088a7d008a 0x126201ac0831342) (w 0x2604524804f83c2 0xc4022803506fa 0x260201acac1011a 0x2924022837d009e)) (q (w 0x341a01ac0350062 0x1c6c1d9834305ca 0x2e3c57c89ea808b 0x2a6402289810b5a) (w 0x299455d87cb060e 0xfd45c085fb155e 0x2b0456185bb006a 0x304a022c01114fa))) (q (q (w 0xd0c17283250dce 0x39243c4404f8766 0xe43a98b010fb2 0x2164107820d01ba) (w 0xe0480e843d064a 0x7141b783012002 0x1c6c1d9834305ca 0x89c22d8fce8073)) (q (w 0x299c02bcdf3033e 0x33ac5c290491716 0xc1c54c80391302 0x2abc5328ac1008a) (w 0x16ec01a8b810062 0x1160088a7d1586 0x1d2c7f886050649 0x1d638c805986e2)))) (q (q (q (w 0x2e041a183b3008a 0x29f456185bb006a 0x33ac0e840458022 0x404c0a040838b5a) (w 0x21e0e68111091e 0x444046c07d0289 0x2b0c01a905b1342 0x2860228a310062)) (q (w 0x1f2c22d8df31f9d 0x3c5c5c5822714ce 0x16b45c2904919d6 0x417401b8ac106be) (w 0x26040438b8f1342 0x2b0c0228a310142 0xd41fa85fb0062 0x246c1ab8baa806f))) (q (q (w 0x27443828eef0102 0x1d5459681f3024a 0x1163cf8e9110aa 0x2e3421e8f6d1c71) (w 0x2194419885b12fa 0xd0c17281c50d42 0x2682043c5b90b6a 0x2cb41af81351a32)) (q (w 0x28653e85ad10aa 0x21c41980e50bc9 0x16d41b7871b05ca 0x194c1ce40878b72) (w 0x2e6c0678593041a 0xea438d834305ca 0x3cec1138b0a8163 0x24d40ea8bd51f46))))) (q (q (q (q (w 0x10f405882bb058a 0x1514300849d0cde 0x2abc53285b9010e 0x447928a3114fa) (w 0x2aec1838a990062 0x172058c03506de 0x2e401987cf0fd6 0x182406e80b702e6)) (q (w 0x2e343f988af0616 0x216c42f8861041e 0xb1427b840b1736 0xdbc38d834305ca) (w 0x7540c680788067 0x2c40198031126a 0xd4518813314ca 0x1f455d83071532))) (q (q (w 0x3cdc798405d8062 0x39ec22183a70f2e 0x3eb448d80e91f46 0x1db42e08ac10f9a) (w 0x26040ba8b8f039a 0xfd42fd807d00ba 0x3c945188035006e 0x62202ec0310022)) (q (w 0x52c2d6877f13a6 0x58c7858ac106be 0xec4081843f1302 0x1744d085bd0612) (w 0x3c9453e83f50bf6 0x28c41a182e50022 0x96202ec307006a 0x414435584ff1832)))) (q (q (q (w 0x3022022c79f008a 0x20cc5b58e390e9e 0x5dc06e815480f3 0x240c42188110616) (w 0x19dc04288090696 0xd0c17280791c72 0xebc2c1836f0e36 0x3d4416081ee80f3)) (q (w 0xd0c1728079010b 0xac7d140798b06 0x145c5ea81971c7e 0x1e4058c93505be) (w 0x16e42a2843d198e 0x29f45578a650b6a 0x28c41a180111e4a 0x6341838a99006a))) (q (q (w 0x3eb40228ac100fa 0xdc02e8031033e 0x20bc1948aa4816b 0x1d3c3ec8ae101b2) (w 0x2164116820d041e 0x41b460480fd020a 0x299421e8a1f055a 0x3c9453e85fb155e)) (q (w 0x28c41a182e50022 0xdbc1838a990e36 0x11456080351302 0x174018819f1f5a) (w 0x25f47d840b7806e 0x18fc10788f70896 0x147c6f98beb0ece 0x29f453285610e9a)))))) (q (q (q (q (q (w 0xd0c17280111e4a 0x2a6438d80311462 0x160c01a836f060e 0x2edc06e85948173) (w 0x213c42187e1154a 0x1d6c45988ab05a2 0x1314276891b0c12 0x299441580b900f2)) (q (w 0xdc1fa85fb155e 0xd0c172801114fa 0x67c1b783071532 0x2b042c1803100ba) (w 0x28c41d483af074e 0xd0c1728085006a 0x2b042c180351462 0x11405a80b70162))) (q (q (w 0xdc03e819f1f5a 0x26040c6805d0062 0x1cc221847c808b 0x1db42e08df31f46) (w 0xc401b8045039a 0x284560404580ba 0x2684184843f1302 0x29f401b805d008a)) (q (w 0xd0c17280111e4a 0x2c5a022c0351462 0x170448d8fa30886 0x26044d08b8f0eda) (w 0x72c0e281b9126a 0xd40188045034e 0x294c0254045806e 0xdc018804b8222)))) (q (q (q (w 0x29f42de89a1008a 0x1f4055405d8022 0xb5404480be80e7 0x137c27084dd0272) (w 0x14040a2894d1d9a 0x1d5403e807320a2 0x1e404181f680f3 0x1e603e81490096)) (q (w 0xdc022804b0c95 0xc42fd803507ea 0x25342218e3e8107 0x22bc30484e90106) (w 0x7dc2c1834b1202 0x69c025805d1302 0x2b04336807d0292 0xfd401b804500f2))) (q (q (w 0x2aec01885fb006a 0x3c3a025c3071532 0x13dc76885790606 0x77c0a28935129a) (w 0x1e4560866d0096 0x17ec03e8149034e 0x11401a803707ea 0x2a64018805d1576)) (q (w 0x18c41094035860e 0x114008807d0196 0xd60188035006e 0xde54684a91491) (w 0x11623d8df10011 0xde0188035006d 0x2684025c1d90931 0x29f451889810612))))) (q (q (q (q (w 0xd45468011006e 0x12c47eb405d8062 0xfa03cc6190c3e 0x10fa01fc6451716) (w 0x3f5c56082470d46 0xd0c0088a7d0b46 0x2a340188b8f03c6 0x225454a4083806a)) (q (w 0x2b0c2e5855f1ab2 0x2e344888f6d0106 0x26847c38847109e 0x3dc45d28a991f46) (w 0x4cc53e8aaf096a 0xb9401a8a8d0062 0x20e0088abb0686 0xcaa042c3430d89))) (q (q (w 0x20a044cd9517be 0xdc018805d00fa 0x9a47f7405d9462 0x7643d58bb30a1e) (w 0x29461f86168107 0x171c6068c55033a 0x70449a851905be 0x2b040418ac309a2)) (q (w 0x28c455781d90596 0xd4546805d006e 0xc244d040838062 0xdc0088a7d0106) (w 0x3fbc30b40839462 0x29b40158fa90306 0xae83385a103c6 0x3e8c5d286450749)))) (q (q (q (w 0xc401a8a8d0056 0x2b0c3d580788057 0x3e1c42789111916 0x25cc560802b1342) (w 0x26040f185a120ce 0xc40088a7d0106 0xdc5188035151a 0x167c055402b80ba)) (q (w 0xde4d085091582 0x1c4c4e8894d0981 0x167c5f987a11da2 0x34cc7d7405d896a) (w 0x3f5c2bc86111b42 0x25345368ed10886 0x1cdc02e8ac1011a 0xdbc49a80371586))) (q (q (w 0x2a6452481a703d6 0x12d40608f910292 0x1f455d801114fa 0xd454682231302) (w 0xc201bc0310056 0x110c4a6405d811a 0xdc03e8a5d00ba 0xd454680310056)) (q (w 0xc60d6848a8057 0xd656081011491 0x39b201bc1c109a1 0xc443a2405d83aa) (w 0x288c17283451792 0x8453f80ed129e 0xaa03cc02b0022 0x1e603c808396ca)))))))) (q (q (q (q (q (q (q (w 0x19bc10d82bb019d 0x194c043807d09e2 0x293454e836f0686 0x15644b0824b03ba) (w 0x2adc55f8a35065a 0x3e7400085bb1552 0x1c14758408797a2 0x2a4a046c73f0e02)) (q (w 0x2aa429c81dd0072 0x3e740008a9f18fa 0x24e2050c02b17a2 0x1764b089a500ba) (w 0x2964ab824b1485 0x2ae526824b12c1 0xac5e880a1154d 0x11ec0978d4c8143))) (q (q (w 0x7dc4eb85011216 0x51470890071322 0x188458585350292 0x252403e84c30ca6) (w 0x1d1c34987050f6a 0x1e47ce80ab0e8a 0x1ba058c02b17a2 0x1be34983b30f16)) (q (w 0x1740ee80331539 0xc241a1806f12c2 0x403c80b106de 0x257c1258b5a8067) (w 0x21c2ac80a10066 0x512019c0790056 0x263c03e86311f6a 0x251c1258a1d20b6)))) (q (q (q (w 0x442ac8033146a 0xce015807917a2 0xe41058bc5152d 0x2afc517836f009e) (w 0x21c0198aab054a 0x2f4403c8f9d0002 0x39b449140338056 0x13e0d387b51292)) (q (w 0x1764af824b1495 0x70c02e804f0e8d 0xac01981bf038a 0x254c1258a3e8067) (w 0x257c0ee8a9a809f 0x21e2ed802a80df 0xca050c24b128d 0x14c2019c083010e))) (q (q (w 0x156429c80ab0b76 0x2c601582a50bb6 0xcc05880871dc5 0x2612019c02b00f2) (w 0x92c4b785db0a8e 0x444ba81dd12f2 0xac5e8897b1276 0x25d4015855914d6)) (q (w 0xc019897f0022 0xcc2fd8a0e8067 0x3b44a740798056 0x1d942e48c5c810f) (w 0x240c3328e9b0d1a 0xc2c41c88431602 0x1a4c17287190cae 0x92c4ad40b18e96))))) (q (q (q (q (w 0x1acc05840b5948e 0x9d4000837d01c2 0x2f4452083f1149a 0x447328a3b143a) (w 0xcc04182a50056 0x214540408380f2 0x4407689191446 0x28a42688aa8810b)) (q (w 0x3e423640b1953e 0x1543ff885b027a 0xc3c23e8c630fc2 0x3c9c220823d0af2) (w 0x2a7202ac3490aee 0x6a05bca270192 0xea401d8ab700b6 0x6f417280c901f2))) (q (q (w 0x1144479401b8692 0x28ac51a8f6700ce 0x2304202829b0036 0x109c107885b108e) (w 0x19b4816879308ce 0x15405b86210ca6 0x3840de83490162 0xfd41be87190ec2)) (q (w 0x21413a8f9d0002 0xac0198bd107e2 0x256a00dc08300f2 0x24cc0d381bd1cda) (w 0xfc455f803709a2 0xcc00d8a2f1556 0x2d94015808300f2 0x3994015401b8056)))) (q (q (q (w 0x25b40648984806f 0x2f444bd8b6507e2 0x1e401b896f0056 0x6e00d897f0066) (w 0x172010c02114fd 0x1d1c58a87b50ab2 0xcc23b8a4a8067 0x4401580210036)) (q (w 0xde2ac80028067 0x269a01dc5010019 0x110423e85330e1e 0xac23b801a80ab) (w 0x734084814280b7 0xac02d89bc80bb 0x232019c03307ea 0x29a400d87b30b4e))) (q (q (w 0x2b62019c0330056 0x10b4310866d0bfe 0x293c21b844114e6 0x29ca02dc69314ee) (w 0x15e42d5842d05b2 0x29dc52787610a66 0x16c43440678e0a 0x19c2208a730ca6)) (q (w 0x2d943a28a230622 0x445388a7714ea 0xcc38c801b17a2 0x33ca02dc0370056) (w 0x15423c8fd908b6 0x2f442208f2f0cfa 0x342808a3880ab 0x48410a4067839e)))))) (q (q (q (q (q (w 0x4402d885080f3 0x255402e899c80b7 0x1744d2408397a2 0x1744cd408592c2) (w 0x1cac042408d92a6 0x16f42dd80858e8a 0x6c02d80870006 0x282058c02b0022)) (q (w 0x1cac05587c910d2 0x14e402787450e8e 0x1545b2805b014a 0xac00d80330ec2) (w 0x10fa027c0b10022 0x20c51481b90686 0x39c046408397a2 0xb82046c167144e))) (q (q (w 0x19c6218fd90af2 0x6c5e8801100f6 0x212033c02b0066 0x1d8402a808d1d0a) (w 0x13c04180b106e2 0x44001808716ca 0xcc015801b00b6 0x39c2ed8a34810b)) (q (w 0x20c0468e85010a 0x154058804f06e2 0x6c0b3802b16ca 0xc01980870ec2) (w 0x251a027c01100b6 0xfd44de40838be6 0xac02d804f016a 0x9b2027c0330ec2)))) (q (q (q (w 0xa740fe89970362 0x29d40648a810f4e 0x16840158bd10022 0xcc1b8801b009e) (w 0xed41d686be80b7 0x2644125893c810b 0x13a472689e0811b 0x16946538f33044e)) (q (w 0x2d3c2d98f7d1322 0x194c336869310d2 0x29045218a4d0c42 0x1c645e88a1d147e) (w 0x22455440a18b42 0x13bc30140899526 0x33c61084af09ea 0x2961b881c7058a))) (q (q (w 0x24e428a8b3b00cd 0x19b43c981d3014a 0x2dc55b89a50ca6 0x3e422a80890192) (w 0x2f44172823500b6 0x2841b886b30002 0x1d8402a8e6507e2 0x6c0278b650022)) (q (w 0x21202dc0330056 0x3d9c2eb88bf0f26 0x28a45158a27146a 0x1acc050837100b6) (w 0x2d9402a8e6507e2 0x1d8400d8bd10022 0x156015804f0066 0xac02a8275009d))))) (q (q (q (q (w 0xecc57d83aa80ab 0x28bc4ad8abf01f2 0x1c645b2822307e2 0xdc45e88aa30e4a) (w 0x13c02a8a7b054a 0xcc00d802b0022 0x4472d8a3a8037 0x92019c02b0036)) (q (w 0x7241a4851d0afe 0x8453b8a4f088a 0x9600880330056 0x242420283e90849) (w 0xb45ec857910b6 0x1c143988a230766 0x9453887bd0e7e 0x841b8801b0e96))) (q (q (w 0x4401983490056 0x946fd8a80804b 0x9601580110036 0xda016c7470055) (w 0x6c015802d0f7a 0x41c4a94025804a 0xce214806e805b 0x13e01584290035)) (q (w 0x15636188cb1d2d 0x252202dcb650105 0x94015801b1cb6 0x92c803814480cf) (w 0x19c5e8807d0c62 0x9ea037c02b0022 0x5fc0bd800906ba 0x5241988535045a)))) (q (q (q (w 0x3164488896f109e 0xfb408183c115c6 0x1c14383806f011a 0x2d943a282e50e02) (w 0x16ec525807d00aa 0x6c6a280030852 0x4404385390e4a 0x9405580670496)) (q (w 0x6c0158dfb0056 0xecc02c895e80cf 0x3a3438d804f0686 0x6c00185bb005a) (w 0x2554392896100ce 0x94043802b17a2 0xac00d8d450022 0x32e40598270805b))) (q (q (w 0x34dc2bc8635126e 0x14d40d381df1346 0x1c144c1814900ba 0x2acc3a2803900fa) (w 0x16ec2148e410066 0x6c0158d450006 0x4401280870e42 0x19c1d98343063e)) (q (w 0x19c1a183b300ea 0xac6a280030b76 0x9404387210036 0x5ac11540338022) (w 0x18fc4ed80510d22 0x208447b84e91602 0x312c4b681c5179e 0x1f482e8b0b131e))))))) (q (q (q (q (q (q (w 0x16c51987050c4e 0x16ec0198b650e8a 0x351400184290c56 0x6c0158bd1005a) (w 0x19c0088025010e 0x11cc7e984688023 0x6c6fd8010804b 0x8dc19c40118056)) (q (w 0xae13e80968037 0xea016c5a90489 0x332400b40338a1a 0x15fc82a401785ae) (w 0x89c0ad800c8073 0x16845368f3315f2 0x16440d0403b83a6 0x13e0838bbb17de))) (q (q (w 0x17ac09183930429 0x165c0168443023a 0x1462928b7b0a6e 0x297469584430429) (w 0x2e3c0f840598cfa 0x2fbc006830d05be 0x1eac00581f51bc6 0x52005c1071aa6)) (q (w 0x2200ac1131ac2 0x16e19b825707b6 0x2642028cf0700a1 0x17657189971e2a) (w 0x28c2033cd9d1341 0x2df4183406f868e 0x2160088cba80eb 0x972044c88d137d)))) (q (q (q (w 0x170c031408d8022 0x283407a806080c7 0x25e00885250a6a 0x148a050c5a10a69) (w 0x1c400340a58b06 0x9ac0404007842a 0x95c4018239015a 0x19600880650436)) (q (w 0x95412b823b0159 0x19410a800700e2 0xc52003c01104ba 0x4418c40658022) (w 0x2d600883168163 0xc7205bc0110719 0x4417940b98022 0x30600882108177))) (q (q (w 0xbc2063c01105dd 0x441c840c98022 0x33e008839a8197 0x22a068c0110bdd) (w 0x4442b408b8022 0x36e008886e81b3 0x252a056c0110159 0x443cc40dd8022)) (q (w 0x38600889ac81bf 0x462071c0110215 0x4456640e58022 0x3be0088ae681cf) (w 0x2cfa07ac0111325 0x445a940f78022 0x406008849481fb 0x2a22082c0110f1d))))) (q (q (q (q (w 0x445c841078022 0x42e0088c2e8213 0x792087c01116b1 0x4425d41118022) (w 0x4760088b708233 0xfba090c0111985 0x444ee41238022 0x4d60088c46824b)) (q (w 0x197a013c011004d 0x441c741378022 0x4b6008812c8273 0x1fa094c0110251) (w 0x44103407f8022 0x4fe008849a827b 0x4aa069c01101a5 0x4400c412b8022))) (q (q (w 0x50600883e68033 0x3ea0aac01104b5 0x4412a40fb8022 0x566008821882af) (w 0x8a03bc01100ed 0x4435c40238022 0x576008828482b7 0xa620b1c011055d)) (q (w 0x4421141658022 0x28e00880a282cf 0x11ea008c0110625 0x327c69e416980d2) (w 0x334432e814282d7 0x5d609c80b482e7 0x2b020bbc0c90101 0x380432d4179985a)))) (q (q (q (w 0x5ee3918c350dee 0xcea0c0c64314f9 0x60e1d383b71bc2 0x6165bd82f90059) (w 0x1820c5c7231461 0x3b820c6cb7b05f2 0x2a644c081978e2e 0x298c5eb419b80ea)) (q (w 0x23dc58089a10f02 0x2dec2bc818b0336 0x614013818d1492 0x320c2cabb12ba) (w 0x614043418d8d4e 0x15ec59741858006 0x201c16481530166 0x64c3e9825f106a))) (q (q (w 0x20646878d6b1b52 0x24441ba8859109e 0x30247648cc71bd2 0x1c5c2e18ae300c6) (w 0x2a644d083b301e2 0x62c3a58a31155e 0x18da031c0750392 0x37cc27f8757142a)) (q (w 0x3ca410f8d7508f6 0x363482840b39c3a 0x3874059821f1aea 0x2f841af811d0167) (w 0x18c6f48ac110b2 0x26841a380f10b86 0x292453e8a311576 0x3d2031c003030a)))))) (q (q (q (q (q (w 0x38dc08980150e0e 0x387404b401580ea 0x44e00a895c812f 0x2440958443005d) (w 0x8c0e681d50cba 0x1f40cf8173028a 0x44c4a78a7b005f 0x1d2c38b8c088123)) (q (w 0x25c02889811582 0xd1c089c0751532 0x18c0488a310766 0x18e0018a4914fa) (w 0x48a048c12b0161 0x31c39e8091195a 0x2b405a406380c6 0x1dc0a68337046e))) (q (q (w 0x18c53e4077818e 0x85408f812280c7 0x1cf406384010122 0x3bf40bf810e8163) (w 0x5fc668411f8286 0x45c08680e7042a 0x2dec2928061023e 0x387414a410d990a)) (q (w 0x257408680150c96 0x64c26782aa802b 0x24444278819069a 0x18847478c9d070e) (w 0x2abc55284d70d26 0x43603a83b31532 0x21f4776888716f5 0x62c3c08d6d021a)))) (q (q (q (w 0x343c1618e47126a 0x37a442c8be10392 0x28c407883470b86 0x541a381131342) (w 0x29f40318a310766 0x29f40588a490006 0x1cf40638182802b 0x1df43dc868a80c7)) (q (w 0x3be03a80cb01de 0x47410f810f1d51 0x9fa086ce1d0196 0x3c642fa808109c6) (w 0x3be07787570eb2 0x44e169815504a1 0x1494069810f1bf1 0x389c02880cb023a))) (q (q (w 0x87c02880ef005a 0x4340268113008e 0x47433e8e1d042a 0x1ee420e40ef8196) (w 0x852089c0cb05ba 0x8e42a9411782ae 0x57405a411f80d2 0x372a091c0c70e7a)) (q (w 0x47408b414382c2 0x32408f8080829b 0x4e40ba814d02aa 0x26c27d4085810a) (w 0x1d8c26686790cee 0x54440c8ae50326 0x29476489111212 0x170c07883c115c6))))) (q (q (q (q (w 0x160c0df87170e96 0x38746ba82f48137 0x2940a180f6814b 0x260404d89a11b3a) (w 0x2abc5328abb010a 0x38742928ac11532 0x34c4ae81231462 0x295a042c075151a)) (q (w 0x25c5bd89a10af2 0x19a04bc0751532 0x2a945808dc315c6 0x160c639842d11ee) (w 0x28c404280971302 0x2a645578a650246 0x5470e8ac10e96 0x19e03a8a7d151a))) (q (q (w 0x32c237840f0011 0xac004408580ea 0xfcc05980850eb2 0x3bc08e8069009a) (w 0x1e04091814d021a 0x29f40288f070196 0x350c00ac01500ce 0xd7c087874480a3)) (q (w 0x843a581c9064a 0xd1c1d981810e3e 0x43a033c0ed129e 0x17f43a28df706be) (w 0x43c1f58534810b 0x19a04bc7450e0a 0x8438b81c9010a 0x3b44a7834714e6)))) (q (q (q (w 0x28ec222801500ea 0x232c001801500a2 0x6442164067802a 0x29cc0c08a4f0042) (w 0x29c4033807514ee 0x4c200ac01500a2 0x14d4794852700ae 0x852028c53d0c96)) (q (w 0x14d4794822708b6 0x15e0cf8ed10c7e 0x7dc0a682df11d9 0x8c0a484ff027a) (w 0x1f40cf802d0b2e 0x5409b831f00a2 0x19e013895d005e 0x11ec042c72d0019))) (q (q (w 0x1d403e819f1be6 0x142a052cb8b0137 0x5405289810b06 0x29244ae87170ec2) (w 0x1e0403387610f8e 0x542ac8abb096e 0x20406480b480cf 0x2961ff8023015a)) (q (w 0xffc011817701c5 0x45403b864a8167 0x8dc16784348197 0xcdc07b84e481db) (w 0x204071810b06ae 0x3ec06c811501da 0x28c44ae80c702c6 0xcda033c0671576))))))))) (q (q (q (q (q (q (q (q (w 0x22076c23707c2 0x5343be80690da6 0x2043ac80ad0222 0x24794867c81df) (w 0x19a077c0ef059e 0x43a033c015006e 0x1d143a387052036 0x43603380270217)) (q (w 0x432087c0370029 0xbea086c0150ab2 0xb3c0308b0509fe 0x1d4071853501b2) (w 0x18fc7fa8668823b 0x3d603a853501ea 0x1d44a981971275 0x3d41048e30823f))) (q (q (w 0x2b94457811f005e 0x14f42128909121e 0x2d445e880150b76 0x1c143b08707023a) (w 0x2c0c02e40f58e8a 0x252438b802f02b6 0x1c1438380f5147e 0x1d2c00a853d0e8a)) (q (w 0x1d8403389bd00ea 0x17600a8037021a 0x2d4419f8cf7131d 0x1c143838717005e) (w 0x1d1404180551d1a 0xbe00a803716ca 0xbc51787c916dd 0x4343b080670f02)))) (q (q (q (w 0x10ec0c6402f80ba 0x14d429d870f0a4e 0x176069895c80ab 0xbc033c015006e) (w 0x12f414680648107 0x3d629a853b0e26 0xbe01788cb0105 0x63c04e81510fdd)) (q (w 0x24d402f89a10326 0x237c07f8d630276 0x242c4868819025e 0x3a3c118822f1222) (w 0x16ec3298693093e 0xecc18f80010d86 0x36b202fc1c5155e 0xcc7768e3f0876))) (q (q (w 0x1c0958fa303ee 0x514074805f154a 0x292418f807d0292 0x1f2c3a1895d096e) (w 0x26043c0802f0d86 0x1d400a8027026e 0x4140654007821e 0x31c048895d004e)) (q (w 0x5401b80071462 0x32d43898b50800f 0x24244dd8ae5067e 0x1c8452484250766) (w 0x12dc33687170b76 0x1e003802f002a 0x28c40b181150281 0x5401b800712ba))))) (q (q (q (q (w 0xdc013810b000f 0x1d1c0034033802a 0x1b0c01987610f92 0x19c003c781005e) (w 0xdc5fa80268067 0x17e00380150066 0x112c27481690299 0x194c2298eb306be)) (q (w 0x59c29c866d1d0a 0xdc03a874b0b76 0xbc00a805f0066 0x3f2a003c00707ea) (w 0x1c00140158b0a 0x3b2017c0cd000f 0x244071848f00f2 0x35140034033818e))) (q (q (w 0x17e03a8a971532 0x21a033c2950289 0x2dc0ff4079805e 0x276045814c8107) (w 0x15f433c82a1024d 0x2241a783250b0a 0xddc83c8cc7183e 0x3c40d487170e96)) (q (w 0xbc36540898782 0xbc53e40cb800e 0x32c2798aba81e3 0xc61bb80308197) (w 0x3fe2cf851300ad 0x268407f8031004d 0x1c111804b1302 0x32c4ae80d31492)))) (q (q (q (w 0x62405780f48063 0x52c41b85a10592 0xd7c1ba89810fbe 0x5ac663803d052e) (w 0x172c5cc8f530112 0x17c00389a1017a 0x299455781330e42 0x1d2c1d980cb01f2)) (q (w 0x307c00a8324807b 0x10c1bb8cc71bee 0x2abc06587211302 0x1c5c3a583b314ca) (w 0xddc175401580be 0x1644c080431e52 0x2a9409980070076 0xddc34f834e80b3))) (q (q (w 0x1c01d8981002a 0x1d2c06580f90266 0x3ac11c80ee802b 0x2263db80fd0222) (w 0x22203bcf9300ed 0x17ec0bc80898b3e 0x5402c40af800e 0x2bc02f8717007a)) (q (w 0xd7c05a40158062 0x14d40be80f6807b 0x2440a6821501b2 0x46c034805a80b3) (w 0x166063805900b7 0x85406c815f01ed 0x162069c091029a 0x26847c981070e0a)))))) (q (q (q (q (q (w 0x31c048803d1ea6 0x1d843c080151462 0x32c01880af07ea 0x1a3c0d28b2a802b) (w 0x1e0428986e3160a 0x20c018c075000e 0x14f43c0831f00b3 0xb743e180af0ec2)) (q (w 0x532041c007025a 0x1f0c0b78031016e 0xc616e8007025a 0x5452480831462) (w 0x32c29e80af0ec2 0x15a00ac0071a8a 0x144c4ae80270b3e 0x25747d9809a8107))) (q (q (w 0x216042863e8137 0x144c03e88f900ad 0x1d8404d895d015f 0x5403780070106) (w 0x34a00ac0071a8a 0x2440198f9300b6 0x19f42ba4033818e 0x15e415d8f29056a)) (q (w 0xcc4d08cf71a22 0x2245608717007a 0x6406383f500be 0x351400380cb002a) (w 0x2bc0424015800e 0x1d42898fb314da 0x4b416e805880b7 0x16600387810f86)))) (q (q (q (w 0x292202ec05d1491 0x14f401a876100b2 0x1660658015000e 0xd43b080311491) (w 0x5400380cb0a7a 0x560038d4500b2 0x64467b40319576 0x1c5c4bf899f06ee)) (q (w 0x17c80682230096 0x1c01880150196 0x1c58f803080b3 0x1c5c0d980968107) (w 0x1c0418a6900be 0x5402c895b068e 0x8741a740858062 0xddc6638c1f16ae))) (q (q (w 0x2a8c5308721037a 0x1c5c3a5803117a2 0x3e41a3801500be 0x25fa02fc3b30196) (w 0x2144cf805f0076 0x20c534805912b6 0x39f400a8031000e 0x541528031002a)) (q (w 0x2ed41fe85d6802b 0x8453e4031802a 0xaaa02cc02f0043 0x3141618365098e) (w 0x2e7c0fc8bb50bae 0x29d434986530c42 0x1d2c33680f117a2 0x29dc539801500b2))))) (q (q (q (q (w 0x288c03a83b3005e 0xdd42c4405f805e 0xe9c60f8bb506ca 0x7e4681822d0672) (w 0x1c7c34986530c42 0x19b453e81810e62 0x5402c874b0e2e 0xc7c0178a7714e6)) (q (w 0x1d402f8019018e 0x3740488cac80b3 0x31c39e80fb015a 0x17ec0bc8caf00de) (w 0x1e402c8021000e 0x17e1af81168043 0xaec49a806d04a1 0x240c431840718f6))) (q (q (w 0x32b4095805f1b2a 0x2a942d8812510e2 0x2a6400c84010062 0x1d400a806f00c6) (w 0x18e1fd8b0c80bf 0x289c514803107ee 0xc2036c075002a 0x1b2031c01500c6)) (q (w 0xfd402f8bd10162 0xfdc031405f868e 0x29cc0c080318062 0x1e402c802100be) (w 0x206c060402180ea 0x399453e40598fa6 0x16600f805880bf 0x84017805f1475)))) (q (q (q (w 0x1c4c0504021800e 0x5c46d3402f82ea 0x17e010801502da 0x7ac27e85c70185) (w 0x64c15d892d012a 0x6b40818d11036a 0x25e44cd83770b96 0x841118fb30096)) (q (w 0x2ba4488881910c6 0x2a4c0038b1f14d2 0x541d98a9917a2 0x321c4bc406380ea) (w 0x1c1400480a10576 0x24b4116874500f6 0xd1c07c8e47064e 0x218c427806312a6))) (q (q (w 0x2c7c5348ae91222 0x289c5e883b31526 0x8400a80071532 0x2da4075406380ea) (w 0x14d45368f2903da 0x1b0c58f895d1f66 0x1b6003859f002a 0x244404a881916cd)) (q (w 0x3c2e5902b00a6 0x8429e80151342 0x662007ca310266 0xaec49a809f0a2a) (w 0x150c42c8ddd1c8e 0xecc01080071fc6 0x112c00780150d26 0x5ec1c38641045a))))))) (q (q (q (q (q (q (w 0x18c39086930c42 0x46402180f90766 0x3ac09980150d86 0x1d400380211462) (w 0x1142fb400f80de 0x1b0c3c0824108c2 0x3a022c069002a 0x1a40228aa509ae)) (q (w 0x1c0368b1f01d6 0x7c002400f802a 0xbb46c3862d10fe 0x304442788b709f2) (w 0x3144888909058a 0x17ec1d98e07176a 0x19b438b874b000e 0x1884018869306ce))) (q (q (w 0x8400a8b9f08a2 0x1f4730863e800b 0x112c0028947166e 0x18c0008015173e) (w 0x1c2fd800f02f2 0x34c4284899c803f 0x2f444aa82230096 0x17ec0bc8021002a)) (q (w 0x5b45184031800e 0x88c4d08981035a 0x8400a895d0096 0x17ec007817900c6) (w 0x194c00f404b800e 0x18c00a804b0062 0xfc5cc401f801e 0x5401086c3000e)))) (q (q (q (w 0xc401d89a08063 0xddc60f4031800e 0xecc01889810086 0x1c5c3a58a3100de) (w 0x17ec00781790cda 0x4cc0318015000e 0x111c0034031803e 0x34c40de83208077)) (q (w 0x1201fc34712f6 0xecc07c803f0ca6 0x5e433680210e42 0x1600a80070bf6) (w 0x2c345cf885d0bad 0x34b45158a29117e 0xc45e8803b000a 0x17ec0078179003e))) (q (q (w 0x40108015000e 0x2c7c01a400580c6 0x3e00385fb02f2 0x1a4c6a080591981) (w 0x37d4094401f802a 0x2ba406289091822 0x7c15d841b074e 0x17c1b5837f1642)) (q (w 0x400385fb06be 0x19b438b8a49155e 0xd64310802106ce 0x1d2c00a8a990ca6) (w 0x1d45188005001e 0x2e9c2a488788063 0x22fc47b88fd0646 0xfe6ca85d71d0a))))) (q (q (q (q (w 0x1a4c32986210062 0x1d2c0108721002a 0x3c54c87171462 0x532018c075000a) (w 0xc4552835f008a 0x14524802f1302 0x80c1294043800e 0x116435a80a88097)) (q (w 0x12c7d4860f187e 0x105411d800714da 0x5c022814d0116 0x2c0465f8b211342) (w 0x2a940218d9511ee 0x17ec01789810062 0x2a640078015000e 0x1452480211462))) (q (q (w 0x17c742401780ea 0xbe01080150b96 0x8e45b485d506b5 0x245a1804d0092) (w 0x1e043a280690e0a 0x1c00b80150d86 0x40415d90708063 0x1c5c349814d0062)) (q (w 0x3c00a8a3f0cda 0x1d400b8745000a 0x84390803e8063 0x194c38b86930e96) (w 0x22f201fc621002a 0x1a43a380090c26 0x53400f82bb0062 0xfc1af836b06fe)))) (q (q (q (w 0x25bc1ac802f1322 0x1c5c336803b0ca6 0x3c3a58a3f1486 0x1400b8007002a) (w 0x5c0038e6500ea 0x3c7328a40801f 0x1c00b8bd1000a 0x3c7328a1c801f)) (q (w 0x1600b8005000e 0x3ff435f400f80e6 0x5440a7829f0452 0x206446f818f0326) (w 0x127c488890d089a 0x135c349902b193a 0x2abc18f8015154a 0x260400c8a9914ca))) (q (q (w 0xd41db85cb026e 0x167c007895d01e6 0x31c04880771342 0x1c2fd8179000a) (w 0x3aa007c0750042 0x5e40078007008a 0x92003c0070bf6 0xcc4d0400f8876)) (q (w 0x541fa803d0a12 0x1c3b08a990042 0x5e03a8005018e 0xd7c4848ddf01a1) (w 0x1d2c0028e85192a 0x54003866d0e2e 0x532003c0751532 0x1cec022801582ba)))))) (q (q (q (q (q (w 0x3b404e4019800a 0x26841e88f9300d6 0x6455280070b96 0x24401080171492) (w 0x145b28005018e 0x3548288056800b 0x5240fb82df0a2e 0x3fc09b879f00fa)) (q (w 0xfd44ae8abb1586 0x422003c005004e 0x1d542b487150022 0x25742928e370e6a) (w 0x18941fa80871586 0x4603a80050c76 0x24c01682cd1a35 0x412c0aa85350102))) (q (q (w 0x2e402387130192 0x1f409b814d016a 0x14ec21d8226802f 0x256200cd0510a6a) (w 0x642448501014e 0x5c05680cf059a 0x52432581f71a12 0x4429e83f500fa)) (q (w 0x257456182b9026e 0x1d401380070d86 0x4d45854007800a 0x1f40a28fa30256) (w 0x1e003895d0023 0x2b0c53e8d811581 0x2245464017800a 0x1564003401f8ab2)))) (q (q (q (w 0x4cc00f808f002e 0x2b0400b8ac3000e 0x38740334007800a 0x5e53e895d00fa) (w 0x14ba00fc06116f5 0x85429a8dcb0176 0x3a41d883208043 0x2aec75489a10cda)) (q (w 0x846ed845f0aaa 0x72400f898106ee 0x387429288d7151a 0x29f439a8761019a) (w 0x2fa012c0051586 0x2ee437182b70526 0x7c403d830f05be 0x92013c0750a26))) (q (q (w 0x12dc003863b0c4a 0x28c4393801700de 0x72470a401780ea 0x116c073402586ee) (w 0x15c31f847d02fe 0x1f45c5800d09fe 0xc82016cb8f0932 0x5ca017cabb0cda)) (q (w 0x1d72018c95d039a 0x18a45d380390d2e 0x131446d88d9115a 0x19b436782c509ee) (w 0x2e3c55d800d0ca6 0x16f449a802d1716 0xc4d081a703be 0x411180310292))))) (q (q (q (q (w 0x5c00384b70c42 0x257403e8a31155e 0x18fc0268468805b 0xb7c28b8ff50012) (w 0x7dc0a2853d00a2 0x2574008807d0292 0x18242788c968013 0x2054455818f09d6)) (q (w 0xc432986288063 0x2aec59182bf0586 0x17ec2c185bd0012 0x12dc000863b07ea) (w 0xddc55780170ec2 0x69c003802d1302 0x1f40a280e90292 0x257400889a10762))) (q (q (w 0x216c63d40099462 0x2aec49a86530c52 0x24001805b03d6 0x5244d081a70762) (w 0x28c43b084b70022 0x26041bb895d00fa 0x13a001c007005a 0x8545368029139a)) (q (w 0x3f4a004cf710c8a 0xc340138fd70876 0xbc3d58513009e 0xfd44d080bd0762) (w 0x2b0c004898106ee 0xa2004c0050ec2 0xdc00485e1009e 0x37bc0038761096e)))) (q (q (q (w 0x1bc0998ac30c76 0x5c518800301f2 0x3846334003800a 0xf8c00d4007842a) (w 0x1a004c737018e 0x9dc06840078e6e 0xce4020809902aa 0x38c003811b067a)) (q (w 0x2439b80c70122 0x18940018ac3000f 0x1d400283f50c76 0x333403085348007) (w 0x9bc294808d049a 0x26da004c0050166 0x2b0a00bc00d047a 0x2a94002895d040a))) (q (q (w 0x2a9200dca7d0006 0x2b0c53e80030566 0x6e002801b12ba 0x29f400fc8d7003d) (w 0x372a013c0051586 0x28c016c45d1ca6 0x149456187330d4a 0x1084012402f800a)) (q (w 0x9c01740258762 0x2a945618a7d032a 0x29f2017c0050006 0x2b04002802f09a6) (w 0x26842f6887c8067 0x2a6438b8ac3004a 0x9600280751302 0xcc01282171519)))))))) (q (q (q (q (w 0x6c037802f004e 0xc5528a3114fa 0x37c06d82d08037 0x3840528ff51df6) (w 0x1f40fd80550c96 0x2b0c39980110012 0x2a941fa800512ba 0x6c2fd853d0006)) (q (w 0x116471383dc8013 0x2e2c3e6800d0d62 0xc2006c137171e 0x2c8c57282c3057e) (w 0x19b41bb85830ed2 0x7dc77680191582 0x16f40dc800d1302 0x26840a481030762))) (q (q (w 0x41fa801100fa 0x28c45618a99155e 0x6c2fd8003154a 0x140048abb12ba) (w 0x2600d855900ea 0x3ecc03e8a6d002d 0x2a340018aa512ba 0x594005400d8012)) (q (w 0xc55287331aa6 0x4cc0048a8d1586 0x2b0a005c005001a 0x4cc0048a8d0052) (w 0x26002800b001a 0x454038827702ad 0x85402082768017 0x36063808d00ca)))) (q (w 0x55400580b1194a 0x2914773809907ca 0x31c5618aa50b62 0x141fa80030012) (w 0x7 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1491011),(1,2031681),(2,127),(3,140202900717751),(6,860288145148797060),(7,1035945575999717581),(9,9445881516150925041857),(10,135252883726470),(14,140200686117036),(15,17114521757),(16,623996137076675201335842357380),(17,16174653576),(20,140203840512152),(21,12953534641),(22,77078319199900433156554908),(27,15033098265),(39,1148556459619655902),(46,16643522584),(52,1122439),(58,229),(63,1148553160078016699),(72,1458309),(85,1144051203006005272),(99,1499315),(102,1843415),(107,1108007568553951367),(114,1148557009375207615),(137,139104395731134),(144,140200686051463),(159,2023588),(163,96768164429861),(166,1540230),(170,1417381),(172,1148550409084182704),(195,507587455961990950708201242668),(271,118210855846020),(287,136354408931537),(338,16107044928),(366,16174817457),(406,17047003262),(619,136354877808745),(629,106389641527147772424486943),(682,140202162249863),(692,1148554259388358860),(696,1605779),(704,1108003719927357575),(728,15503646887),(749,2089209),(786,15436906723),(830,1196169),(843,108203030288100962167349295),(948,1711436585126035516),(983,136353803935769),(1117,3481957),(1242,1148522920622260288),(1379,14020088508101261893661),(1394,3416445),(1563,126035128889807458127282244),(1576,107598678099293235598630948),(1697,2040023),(1728,140204713115863),(1741,14020088509750529450013),(1806,1761413),(1807,14020088505353087230043),(1838,1157565304919687264),(1842,16711950529),(1860,17114800321),(1907,1040435979809603750),(2027,1148554259522642124)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722678 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0xcb4001813f0e89 0xe00185db000a 0x72004c0051585 0x53420e80690046) (w 0x29243d682dd02b2 0x2e0048003054a 0x87c06b823f08e9 0x15c4299814d0cfa)) (q (w 0x30dc3b4843706be 0x387439a852515ca 0x246c08ac10cda 0x51a008c0751532) (w 0x314401580690b02 0x1894552807f0042 0x7c29280031492 0x19b438b8e1d0e6a))) (q (q (w 0x2a640048d811582 0x1494016401780ea 0x13ac0c34019803e 0x1a5c70f8d9b158e) (w 0x230447f89a10ad2 0x22ec2aa80d71156 0x5c01086210022 0x643128aa509ae)) (q (w 0x1c5c33681bf0b06 0x1cd470e8ac11302 0x242928d81003e 0x17454c8aaf0bf6) (w 0x28c43d780750006 0x4001800b00ba 0x2e07281128003 0x144c7eb85dd001d)))) (q (q (q (w 0x292400580cd009e 0x397400980090006 0xc5248abb151a 0xa2005c0010012) (w 0x174099800b0d86 0x240018001151a 0x26d40aa800c8003 0xc2d88ee7067a)) (q (w 0x2e06380910e6e 0x189400381210029 0x2400087370016 0x176c526400180ea) (w 0x1e00280030002 0x3a2405580371501 0x1c00080031a86 0x40038e65000a))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h20 h44 h60 h64 h74 h92 h100 h106 h116 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722678 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3439,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4034,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1623,(R u44 Z2440 44)⟩,⟨⟨Z258,Z3703,Z258,Z258⟩,⟨Z1102,Z4132,Z1102,Z1102⟩,(R u37 Z1875 37),Z2793⟩,⟨⟨Z530,Z3878,Z530,Z530⟩,Z1299,(R u100 Z2044 100),(R u121 Z2935 121)⟩,⟨⟨(R Z718 u74 74),(R Z3958 u60 60),(R Z718 u74 74),(R Z718 u74 74)⟩,Z1527,Z2344,Z3211⟩⟩,⟨⟨⟨Z61,Z3500,Z61,Z61⟩,⟨Z926,Z4052,Z926,Z926⟩,(R Z1657 u92 92),(R u57 Z2490 57)⟩,⟨⟨Z333,Z3747,Z333,Z333⟩,⟨(R u21 Z1142 21),Z4149,(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R u37 Z1907 37),Z2829⟩,⟨⟨Z555,Z3902,Z555,Z555⟩,Z1349,(R u57 Z2080 57),(R u57 Z3011 57)⟩,⟨⟨Z773,(R Z3978 u60 60),Z773,Z773⟩,Z1547,(R u106 Z2368 106),Z3293⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3569,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z972,Z4072,Z972,Z972⟩,(R u106 (R u100 Z1752 100) 106),Z2615⟩,⟨⟨Z403,Z3786,Z403,Z403⟩,⟨Z1196,(R Z4165 u60 60),Z1196,Z1196⟩,(R u101 Z1941 101),Z2858⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z3921,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,Z1393,(R u44 Z2172 44),(R (R (R Z3100 u92 92) u116 116) u122 122)⟩,⟨⟨Z791,Z3998,Z791,Z791⟩,Z1572,Z2391,Z3309⟩⟩,⟨⟨⟨Z173,Z3618,Z173,Z173⟩,⟨(R u85 Z1060 85),Z4095,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u100 Z1801 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z471,Z3830,Z471,Z471⟩,Z1232,(R u101 Z1997 101),(R Z2910 u116 116)⟩,⟨⟨Z657,Z3939,Z657,Z657⟩,Z1501,Z2276,Z3158⟩,⟨⟨Z815,Z4016,Z815,Z815⟩,Z1596,Z2418,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3447,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4040,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R Z1631 u64 64),(R Z2459 u64 64)⟩,⟨⟨Z285,Z3722,Z285,Z285⟩,⟨(R u85 Z1106 85),Z4136,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u101 Z1889 101),Z2797⟩,⟨⟨Z539,Z3882,Z539,Z539⟩,Z1310,(R u100 Z2048 100),(R u121 Z2939 121)⟩,⟨⟨(R Z722 u74 74),Z3962,(R Z722 u74 74),(R Z722 u74 74)⟩,Z1533,(R Z2351 u42 42),(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3519,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z932,Z4058,Z932,Z932⟩,(R u37 (R u1 Z1672 1) 37),Z2560⟩,⟨⟨Z346,Z3758,Z346,Z346⟩,⟨(R u85 Z1157 85),Z4153,(R u85 Z1157 85),(R u85 Z1157 85)⟩,(R u37 Z1911 37),Z2839⟩,⟨⟨Z559,Z3908,Z559,Z559⟩,Z1363,(R u121 (R u106 Z2100 106) 121),(R u57 Z3015 57)⟩,⟨⟨Z778,(R Z3982 u20 20),Z778,Z778⟩,Z1554,(R u106 Z2372 106),Z3297⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z988,(R Z4076 u60 60),Z988,Z988⟩,(R u106 Z1758 106),(R Z2641 u116 116)⟩,⟨⟨(R u1 Z408 1),Z3792,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1205 u20 20),(R u37 Z1960 37),(R Z2881 u64 64)⟩,⟨⟨(R (R (R Z617 u74 74) u92 92) u108 108),Z3925,(R (R (R Z617 u74 74) u92 92) u108 108),(R (R (R Z617 u74 74) u92 92) u108 108)⟩,Z1406,Z2181,Z3105⟩,⟨⟨Z796,Z4002,Z796,Z796⟩,Z1580,Z2399,Z3314⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3639,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u85 Z1065 85),Z4099,(R u85 Z1065 85),(R u85 Z1065 85)⟩,Z1817,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z512,Z3837,Z512,Z512⟩,(R u57 Z1245 57),Z2011,(R u57 Z2917 57)⟩,⟨⟨Z676,(R Z3943 u20 20),Z676,Z676⟩,Z1507,(R u37 Z2291 37),(R Z3182 u64 64)⟩,⟨⟨Z820,(R Z4020 u20 20),Z820,Z820⟩,Z1600,Z2425,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3458,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z904 u20 20),Z4044,(R Z904 u20 20),(R Z904 u20 20)⟩,Z1642,Z2477⟩,⟨⟨(R Z297 u69 69),Z3727,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1111 85),Z4140,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u101 Z1894 101),Z2806⟩,⟨⟨Z544,Z3886,Z544,Z544⟩,Z1314,Z2052,(R u121 Z2943 121)⟩,⟨⟨Z748,Z3966,Z748,Z748⟩,Z1539,(R u106 Z2356 106),Z3258⟩⟩,⟨⟨⟨Z88,Z3525,Z88,Z88⟩,⟨Z956,(R Z4062 u60 60),Z956,Z956⟩,(R u101 (R u65 Z1698 65) 101),Z2566⟩,⟨⟨Z359,Z3763,Z359,Z359⟩,⟨(R u85 Z1168 85),(R Z4157 u60 60),(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R u101 Z1932 101),Z2849⟩,⟨⟨Z564,Z3913,Z564,Z564⟩,Z1367,(R u106 Z2148 106),(R u121 Z3029 121)⟩,⟨⟨Z782,Z3986,Z782,Z782⟩,Z1559,Z2379,Z3301⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3583,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1036 u92 92),Z4084,(R Z1036 u92 92),(R Z1036 u92 92)⟩,Z1785,(R Z2645 u116 116)⟩,⟨⟨(R u65 Z446 65),Z3820,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1217,(R u37 Z1972 37),Z2899⟩,⟨⟨Z622,Z3931,Z622,Z622⟩,(R u21 Z1455 21),(R Z2219 u108 108),(R u57 Z3117 57)⟩,⟨⟨Z806,Z4008,Z806,Z806⟩,Z1585,Z2409,Z3318⟩⟩,⟨⟨⟨Z181,Z3661,Z181,Z181⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4124,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u100 Z1857 100),Z2766⟩,⟨⟨Z518,Z3861,Z518,Z518⟩,(R u121 Z1268 121),Z2025,(R u57 Z2922 57)⟩,⟨⟨Z687,Z3947,Z687,Z687⟩,Z1513,(R u101 Z2311 101),Z3199⟩,⟨⟨Z824,(R Z4026 u20 20),Z824,Z824⟩,Z1604,Z2430,Z3388⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3467,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z922,Z4048,Z922,Z922⟩,Z1652,(R Z2484 u108 108)⟩,⟨⟨Z308,Z3735,Z308,Z308⟩,⟨(R u21 Z1131 21),(R Z4145 u60 60),(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R u101 Z1901 101),Z2814⟩,⟨⟨Z548,Z3898,Z548,Z548⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),Z2057,(R u57 Z2953 57)⟩,⟨⟨Z756,Z3972,Z756,Z756⟩,Z1543,(R u106 Z2362 106),Z3262⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3563,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z968,Z4066,Z968,Z968⟩,(R (R Z1734 u36 36) u42 42),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z379,Z3778,Z379,Z379⟩,⟨Z1180,Z4161,Z1180,Z1180⟩,(R u101 Z1936 101),Z2853⟩,⟨⟨(R u44 Z572 44),Z3917,(R u44 Z572 44),(R u44 Z572 44)⟩,(R Z1389 u92 92),(R (R u106 (R Z2168 u74 74) 106) u122 122),(R u121 Z3039 121)⟩,⟨⟨Z787,Z3990,Z787,Z787⟩,Z1565,Z2387,Z3305⟩⟩,⟨⟨⟨Z152,Z3614,Z152,Z152⟩,⟨(R (R Z1040 u92 92) u116 116),Z4089,(R (R Z1040 u92 92) u116 116),(R (R Z1040 u92 92) u116 116)⟩,(R u100 Z1797 100),Z2700⟩,⟨⟨(R Z455 u74 74),Z3826,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1223,(R u101 Z1987 101),(R Z2906 u116 116)⟩,⟨⟨Z647,Z3935,Z647,Z647⟩,(R u85 Z1482 85),(R u44 Z2230 44),(R u121 Z3138 121)⟩,⟨⟨Z810,(R Z4012 u60 60),Z810,Z810⟩,Z1589,Z2414,Z3325⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3668,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u21 Z1079 21),Z4128,(R u21 Z1079 21),(R u21 Z1079 21)⟩,(R (R (R u100 Z1868 100) u108 108) u116 116),Z2771⟩,⟨⟨Z522,Z3874,Z522,Z522⟩,Z1282,(R Z2033 u36 36),(R u57 Z2926 57)⟩,⟨⟨Z697,Z3953,Z697,Z697⟩,Z1517,Z2329,(R Z3206 u122 122)⟩,⟨⟨Z830,(R Z4030 u20 20),Z830,Z830⟩,Z1608,Z2434,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3441,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4035,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R Z1628 u64 64),(R u44 Z2446 44)⟩,⟨⟨Z261,Z3706,Z261,Z261⟩,⟨(R u85 Z1103 85),Z4133,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u37 Z1879 37),Z2794⟩,⟨⟨Z531,Z3879,Z531,Z531⟩,Z1300,Z2045,(R u121 Z2936 121)⟩,⟨⟨(R Z719 u74 74),Z3959,(R Z719 u74 74),(R Z719 u74 74)⟩,Z1529,Z2345,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3501,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z927,Z4055,Z927,Z927⟩,(R Z1658 u92 92),(R u121 Z2516 121)⟩,⟨⟨Z334,Z3749,Z334,Z334⟩,⟨(R u21 Z1144 21),Z4150,(R u21 Z1144 21),(R u21 Z1144 21)⟩,(R u37 Z1908 37),Z2832⟩,⟨⟨Z556,Z3903,Z556,Z556⟩,Z1352,(R Z2086 u42 42),(R u57 Z3012 57)⟩,⟨⟨Z774,Z3979,Z774,Z774⟩,Z1550,Z2369,Z3294⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3570,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z980,Z4073,Z980,Z980⟩,(R u106 (R u100 Z1753 100) 106),Z2616⟩,⟨⟨Z404,Z3787,Z404,Z404⟩,⟨Z1197,(R Z4166 u60 60),Z1197,Z1197⟩,Z1957,Z2859⟩,⟨⟨(R (R (R Z614 u74 74) u92 92) u108 108),(R Z3922 u20 20),(R (R (R Z614 u74 74) u92 92) u108 108),(R (R (R Z614 u74 74) u92 92) u108 108)⟩,Z1395,(R u44 Z2175 44),(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨⟨Z792,Z3999,Z792,Z792⟩,Z1573,Z2392,Z3310⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3619,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u85 Z1061 85),Z4096,(R u85 Z1061 85),(R u85 Z1061 85)⟩,Z1808,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z473,Z3832,Z473,Z473⟩,Z1235,(R u101 Z1998 101),(R Z2911 u116 116)⟩,⟨⟨(R Z666 u69 69),Z3940,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1503,(R u37 Z2278 37),(R Z3179 u64 64)⟩,⟨⟨Z816,(R Z4017 u20 20),Z816,Z816⟩,Z1597,Z2420,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3449,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z883,Z4041,Z883,Z883⟩,(R Z1632 u64 64),Z2464⟩,⟨⟨Z287,Z3724,Z287,Z287⟩,⟨(R u85 Z1107 85),Z4137,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u101 Z1890 101),Z2802⟩,⟨⟨Z541,Z3883,Z541,Z541⟩,Z1311,(R u100 Z2049 100),(R u121 Z2940 121)⟩,⟨⟨(R Z723 u74 74),(R Z3963 u20 20),(R Z723 u74 74),(R Z723 u74 74)⟩,Z1536,(R Z2352 u42 42),(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3521,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z934,Z4059,Z934,Z934⟩,(R u37 (R u1 Z1677 1) 37),Z2562⟩,⟨⟨(R Z349 u69 69),Z3759,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1159 85),Z4154,(R u85 Z1159 85),(R u85 Z1159 85)⟩,(R u37 Z1912 37),Z2840⟩,⟨⟨Z560,Z3909,Z560,Z560⟩,Z1364,(R u121 Z2102 121),(R u121 Z3026 121)⟩,⟨⟨Z779,Z3983,Z779,Z779⟩,Z1556,(R u106 Z2373 106),Z3298⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3577,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1016,Z4077,Z1016,Z1016⟩,Z1765,(R Z2642 u116 116)⟩,⟨⟨(R u1 Z411 1),Z3793,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1213,(R u37 Z1961 37),(R Z2883 u64 64)⟩,⟨⟨Z618,Z3926,Z618,Z618⟩,(R (R Z1420 u20 20) u60 60),Z2196,(R u57 Z3106 57)⟩,⟨⟨Z797,Z4003,Z797,Z797⟩,Z1582,Z2401,Z3315⟩⟩,⟨⟨⟨Z178,Z3644,Z178,Z178⟩,⟨(R u85 Z1066 85),Z4100,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u100 Z1845 100),Z2753⟩,⟨⟨Z513,Z3839,Z513,Z513⟩,(R u57 Z1248 57),Z2019,(R u57 Z2918 57)⟩,⟨⟨Z678,Z3944,Z678,Z678⟩,Z1510,Z2299,Z3183⟩,⟨⟨Z821,(R Z4021 u20 20),Z821,Z821⟩,Z1601,Z2426,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z906 u20 20),Z4045,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1646,Z2481⟩,⟨⟨(R Z298 u69 69),Z3729,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1112 85),Z4141,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u101 Z1895 101),Z2811⟩,⟨⟨Z545,Z3895,Z545,Z545⟩,Z1319,(R u100 Z2054 100),(R u121 Z2944 121)⟩,⟨⟨Z749,Z3967,Z749,Z749⟩,Z1540,Z2358,Z3259⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3534,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z957 u20 20),Z4063,(R Z957 u20 20),(R Z957 u20 20)⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z363,Z3764,Z363,Z363⟩,⟨(R u85 Z1169 85),Z4158,(R u85 Z1169 85),(R u85 Z1169 85)⟩,(R u101 Z1933 101),Z2850⟩,⟨⟨Z565,Z3914,Z565,Z565⟩,Z1384,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z3036 121)⟩,⟨⟨Z783,Z3987,Z783,Z783⟩,Z1560,Z2382,Z3302⟩⟩,⟨⟨⟨Z139,Z3610,Z139,Z139⟩,⟨(R (R Z1037 u92 92) u116 116),Z4085,(R (R Z1037 u92 92) u116 116),(R (R Z1037 u92 92) u116 116)⟩,(R Z1787 u36 36),Z2648⟩,⟨⟨(R u65 Z447 65),Z3821,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1219,(R u37 Z1974 37),Z2900⟩,⟨⟨(R Z643 u5 5),Z3932,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u21 Z1461 21),(R Z2220 u108 108),(R u57 Z3118 57)⟩,⟨⟨Z807,Z4009,Z807,Z807⟩,Z1586,Z2411,Z3319⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3663,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1076,Z4125,Z1076,Z1076⟩,(R (R (R u100 Z1865 100) u108 108) u116 116),Z2767⟩,⟨⟨Z519,Z3866,Z519,Z519⟩,(R u121 Z1271 121),Z2026,(R u57 Z2923 57)⟩,⟨⟨Z689,Z3948,Z689,Z689⟩,Z1514,(R u101 Z2317 101),Z3200⟩,⟨⟨Z825,(R Z4027 u20 20),Z825,Z825⟩,Z1605,Z2431,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3488,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z923,Z4049,Z923,Z923⟩,(R Z1653 u92 92),Z2485⟩,⟨⟨Z309,Z3742,Z309,Z309⟩,⟨(R u21 Z1133 21),Z4146,(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u101 (R Z1904 u69 69) 101),Z2815⟩,⟨⟨Z550,Z3899,Z550,Z550⟩,(R (R Z1339 u74 74) u122 122),Z2061,(R u57 Z2955 57)⟩,⟨⟨Z757,Z3973,Z757,Z757⟩,Z1544,Z2365,Z3263⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3564,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z969,Z4069,Z969,Z969⟩,(R u106 (R u100 Z1749 100) 106),Z2594⟩,⟨⟨Z400,Z3780,Z400,Z400⟩,⟨Z1182,(R Z4162 u60 60),Z1182,Z1182⟩,(R u101 Z1937 101),Z2854⟩,⟨⟨(R u44 Z578 44),Z3918,(R u44 Z578 44),(R u44 Z578 44)⟩,(R Z1390 u92 92),(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),(R u121 Z3040 121)⟩,⟨⟨Z788,Z3991,Z788,Z788⟩,Z1566,Z2388,Z3306⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3615,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z1041 u92 92) u116 116),Z4090,(R (R Z1041 u92 92) u116 116),(R (R Z1041 u92 92) u116 116)⟩,(R u100 Z1798 100),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z462,Z3827,Z462,Z462⟩,Z1225,(R u101 Z1988 101),(R Z2907 u116 116)⟩,⟨⟨Z648,Z3936,Z648,Z648⟩,(R u85 Z1487 85),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u60 60),(R u121 Z3143 121)⟩,⟨⟨Z812,Z4013,Z812,Z812⟩,Z1591,Z2415,Z3327⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3670,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u21 Z1080 21),Z4129,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R (R (R u100 Z1869 100) u108 108) u116 116),Z2790⟩,⟨⟨Z524,Z3875,Z524,Z524⟩,Z1288,(R Z2034 u36 36),(R u57 Z2927 57)⟩,⟨⟨Z701,Z3954,Z701,Z701⟩,Z1518,Z2332,(R Z3207 u122 122)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4031 u20 20) u60 60),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1611,Z2435,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3445,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4036,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R Z1629 u64 64),(R u44 Z2448 44)⟩,⟨⟨Z262,Z3716,Z262,Z262⟩,⟨(R u85 Z1104 85),Z4134,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u37 Z1882 37),Z2795⟩,⟨⟨Z532,Z3880,Z532,Z532⟩,Z1302,Z2046,(R u121 Z2937 121)⟩,⟨⟨(R Z720 u74 74),Z3960,(R Z720 u74 74),(R Z720 u74 74)⟩,Z1530,Z2349,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3505,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z929,Z4056,Z929,Z929⟩,Z1659,Z2537⟩,⟨⟨Z335,Z3752,Z335,Z335⟩,⟨(R u21 Z1145 21),(R Z4151 u60 60),(R u21 Z1145 21),(R u21 Z1145 21)⟩,(R u37 Z1909 37),Z2837⟩,⟨⟨Z557,Z3904,Z557,Z557⟩,Z1358,(R u121 (R u106 Z2093 106) 121),(R u57 Z3013 57)⟩,⟨⟨Z775,Z3980,Z775,Z775⟩,Z1551,Z2370,Z3295⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3572,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z982,Z4074,Z982,Z982⟩,(R u100 Z1754 100),Z2618⟩,⟨⟨Z405,Z3789,Z405,Z405⟩,⟨Z1202,Z4167,Z1202,Z1202⟩,Z1958,Z2863⟩,⟨⟨(R (R (R Z615 u74 74) u92 92) u108 108),Z3923,(R (R (R Z615 u74 74) u92 92) u108 108),(R (R (R Z615 u74 74) u92 92) u108 108)⟩,Z1397,(R u44 Z2177 44),(R (R (R (R Z3102 u92 92) u108 108) u116 116) u122 122)⟩,⟨⟨Z793,Z4000,Z793,Z793⟩,Z1574,Z2394,Z3312⟩⟩,⟨⟨⟨Z175,Z3620,Z175,Z175⟩,⟨(R u85 Z1062 85),(R Z4097 u60 60),(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1809,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z476,Z3833,Z476,Z476⟩,(R u57 Z1239 57),(R u101 Z2000 101),(R u57 Z2914 57)⟩,⟨⟨(R Z670 u69 69),Z3941,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1504,(R u37 Z2281 37),(R Z3180 u64 64)⟩,⟨⟨Z818,(R Z4018 u20 20),Z818,Z818⟩,Z1598,Z2421,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z901,Z4042,Z901,Z901⟩,Z1635,Z2469⟩,⟨⟨Z288,Z3725,Z288,Z288⟩,⟨(R u85 Z1108 85),(R Z4138 u60 60),(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u101 Z1891 101),Z2803⟩,⟨⟨Z542,Z3884,Z542,Z542⟩,Z1312,(R u100 Z2050 100),(R u121 Z2941 121)⟩,⟨⟨Z724,Z3964,Z724,Z724⟩,Z1537,(R Z2354 u42 42),Z3237⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3522,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z936,Z4060,Z936,Z936⟩,(R u37 (R u1 Z1678 1) 37),Z2563⟩,⟨⟨(R Z352 u69 69),Z3761,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1166 85),Z4155,(R u85 Z1166 85),(R u85 Z1166 85)⟩,(R u37 Z1913 37),Z2841⟩,⟨⟨Z561,Z3910,Z561,Z561⟩,Z1365,(R u121 Z2106 121),(R u121 Z3027 121)⟩,⟨⟨Z780,Z3984,Z780,Z780⟩,Z1557,(R u106 Z2374 106),Z3299⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3578,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1018,Z4078,Z1018,Z1018⟩,Z1782,(R Z2643 u116 116)⟩,⟨⟨(R u1 Z415 1),Z3797,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1214,(R u37 Z1962 37),(R Z2884 u64 64)⟩,⟨⟨Z619,Z3927,Z619,Z619⟩,(R u21 Z1449 21),(R Z2217 u108 108),(R u57 Z3111 57)⟩,⟨⟨Z804,Z4004,Z804,Z804⟩,Z1583,Z2402,Z3316⟩⟩,⟨⟨⟨Z179,Z3645,Z179,Z179⟩,⟨(R u85 Z1068 85),Z4101,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u100 Z1848 100),Z2764⟩,⟨⟨Z515,Z3841,Z515,Z515⟩,(R u57 Z1251 57),Z2020,(R u57 Z2919 57)⟩,⟨⟨Z681,Z3945,Z681,Z681⟩,Z1511,(R u101 Z2304 101),(R Z3184 u64 64)⟩,⟨⟨Z822,(R Z4024 u20 20),Z822,Z822⟩,Z1602,Z2427,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3462,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z920,Z4046,Z920,Z920⟩,Z1647,(R Z2482 u108 108)⟩,⟨⟨Z300,Z3730,Z300,Z300⟩,⟨Z1129,Z4143,Z1129,Z1129⟩,(R u101 Z1896 101),Z2812⟩,⟨⟨Z546,Z3896,Z546,Z546⟩,(R (R Z1336 u92 92) u122 122),(R u100 Z2055 100),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z751,Z3968,Z751,Z751⟩,Z1541,Z2359,Z3260⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3545,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z959 u20 20),Z4064,(R Z959 u20 20),(R Z959 u20 20)⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z365,Z3775,Z365,Z365⟩,⟨(R u85 Z1170 85),Z4159,(R u85 Z1170 85),(R u85 Z1170 85)⟩,(R u101 Z1934 101),Z2851⟩,⟨⟨Z566,(R Z3915 u60 60),Z566,Z566⟩,Z1385,(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),(R u121 Z3037 121)⟩,⟨⟨Z785,Z3988,Z785,Z785⟩,Z1562,Z2383,Z3303⟩⟩,⟨⟨⟨Z141,Z3611,Z141,Z141⟩,⟨(R Z1038 u116 116),Z4086,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R Z1788 u36 36),(R (R (R Z2672 u20 20) u36 36) u60 60)⟩,⟨⟨(R u65 Z449 65),Z3823,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1220,(R u101 Z1985 101),Z2901⟩,⟨⟨(R Z644 u5 5),Z3933,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u85 Z1475 85),(R Z2221 u108 108),(R u121 Z3132 121)⟩,⟨⟨Z808,Z4010,Z808,Z808⟩,Z1587,Z2412,Z3321⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3665,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u21 Z1077 21),Z4126,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R (R u100 Z1866 100) u108 108),Z2768⟩,⟨⟨Z520,Z3868,Z520,Z520⟩,(R u121 Z1274 121),Z2027,(R u57 Z2924 57)⟩,⟨⟨Z694,Z3951,Z694,Z694⟩,Z1515,(R u101 Z2320 101),Z3204⟩,⟨⟨Z826,(R Z4028 u20 20),Z826,Z826⟩,Z1606,Z2432,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3489,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z924,Z4050,Z924,Z924⟩,(R Z1654 u92 92),(R Z2486 u108 108)⟩,⟨⟨(R Z323 u5 5),Z3743,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u21 Z1140 21),Z4147,(R u21 Z1140 21),(R u21 Z1140 21)⟩,Z1905,Z2823⟩,⟨⟨Z551,(R Z3900 u20 20),Z551,Z551⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),Z2064,Z2999⟩,⟨⟨Z768,Z3974,Z768,Z768⟩,Z1545,(R u106 Z2366 106),Z3291⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3566,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z970,Z4070,Z970,Z970⟩,(R u100 Z1750 100),Z2604⟩,⟨⟨Z401,Z3783,Z401,Z401⟩,⟨Z1190,Z4163,Z1190,Z1190⟩,(R u101 Z1938 101),Z2855⟩,⟨⟨Z586,Z3919,Z586,Z586⟩,(R Z1391 u92 92),Z2170,(R u121 Z3041 121)⟩,⟨⟨Z789,Z3992,Z789,Z789⟩,Z1570,Z2389,Z3307⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3616,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u21 Z1044 21),Z4091,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u100 Z1799 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z465,Z3828,Z465,Z465⟩,Z1226,(R u101 Z1995 101),(R Z2908 u116 116)⟩,⟨⟨Z651,(R Z3937 u60 60),Z651,Z651⟩,Z1496,(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u60 60),(R u121 Z3144 121)⟩,⟨⟨Z813,Z4014,Z813,Z813⟩,Z1592,Z2416,Z3328⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3689,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u21 Z1083 21),(R Z4130 u60 60),(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R (R (R u100 Z1870 100) u108 108) u116 116),Z2791⟩,⟨⟨Z528,Z3876,Z528,Z528⟩,Z1289,(R u100 Z2042 100),(R u57 Z2928 57)⟩,⟨⟨Z707,Z3956,Z707,Z707⟩,Z1519,Z2339,(R Z3209 u122 122)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4032 u20 20),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1617,(R u44 Z2436 44),Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3446,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4037,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R Z1630 u64 64),(R u44 Z2453 44)⟩,⟨⟨Z284,Z3719,Z284,Z284⟩,⟨(R u85 Z1105 85),Z4135,(R u85 Z1105 85),(R u85 Z1105 85)⟩,(R u37 (R Z1888 u5 5) 37),Z2796⟩,⟨⟨Z534,Z3881,Z534,Z534⟩,Z1309,Z2047,(R u121 Z2938 121)⟩,⟨⟨Z721,Z3961,Z721,Z721⟩,Z1532,(R Z2350 u42 42),(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3517,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z930,Z4057,Z930,Z930⟩,(R u37 (R u1 Z1666 1) 37),Z2541⟩,⟨⟨Z336,Z3756,Z336,Z336⟩,⟨(R u85 Z1156 85),Z4152,(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R u37 Z1910 37),Z2838⟩,⟨⟨Z558,Z3905,Z558,Z558⟩,Z1362,(R u121 (R u106 Z2096 106) 121),(R u57 Z3014 57)⟩,⟨⟨Z777,(R Z3981 u20 20),Z777,Z777⟩,Z1553,Z2371,Z3296⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3574,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z985,Z4075,Z985,Z985⟩,(R u106 Z1755 106),Z2620⟩,⟨⟨Z406,Z3791,Z406,Z406⟩,(R Z1203 u20 20),(R u37 Z1959 37),(R Z2880 u64 64)⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z3924,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1400,(R u44 Z2179 44),(R (R (R (R Z3104 u92 92) u108 108) u116 116) u122 122)⟩,⟨⟨Z794,Z4001,Z794,Z794⟩,Z1579,Z2398,Z3313⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3632,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u85 Z1064 85),(R Z4098 u60 60),(R u85 Z1064 85),(R u85 Z1064 85)⟩,Z1811,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z481 u42 42),Z3835,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u57 Z1242 57),Z2009,(R u57 Z2915 57)⟩,⟨⟨Z671,Z3942,Z671,Z671⟩,Z1506,(R u37 Z2287 37),(R Z3181 u64 64)⟩,⟨⟨Z819,(R Z4019 u20 20),Z819,Z819⟩,Z1599,Z2424,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3456,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z903,Z4043,Z903,Z903⟩,Z1641,Z2475⟩,⟨⟨(R Z296 u69 69),Z3726,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1109 85),Z4139,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u101 Z1892 101),Z2804⟩,⟨⟨Z543,Z3885,Z543,Z543⟩,Z1313,Z2051,(R u121 Z2942 121)⟩,⟨⟨Z747,Z3965,Z747,Z747⟩,Z1538,(R Z2355 u42 42),Z3240⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3524,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z954,Z4061,Z954,Z954⟩,(R u101 (R u65 Z1692 65) 101),Z2565⟩,⟨⟨Z353,Z3762,Z353,Z353⟩,⟨(R u85 Z1167 85),(R Z4156 u60 60),(R u85 Z1167 85),(R u85 Z1167 85)⟩,(R u37 Z1915 37),Z2842⟩,⟨⟨Z563,Z3911,Z563,Z563⟩,Z1366,(R u121 Z2109 121),(R u121 Z3028 121)⟩,⟨⟨Z781,Z3985,Z781,Z781⟩,Z1558,Z2375,Z3300⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3579,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1027,Z4083,Z1027,Z1027⟩,Z1783,(R Z2644 u116 116)⟩,⟨⟨(R u65 Z443 65),Z3818,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1215,(R u37 Z1971 37),(R Z2885 u64 64)⟩,⟨⟨Z621,Z3930,Z621,Z621⟩,(R u21 Z1452 21),(R Z2218 u108 108),(R u57 Z3112 57)⟩,⟨⟨Z805,Z4007,Z805,Z805⟩,Z1584,Z2404,Z3317⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3649,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u85 Z1073 85),Z4102,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u100 Z1851 100),Z2765⟩,⟨⟨Z517,Z3854,Z517,Z517⟩,(R u121 Z1265 121),Z2021,(R u57 Z2921 57)⟩,⟨⟨Z684,Z3946,Z684,Z684⟩,Z1512,(R u101 Z2310 101),Z3188⟩,⟨⟨Z823,(R Z4025 u20 20),Z823,Z823⟩,Z1603,Z2428,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3465,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z921,(R Z4047 u60 60),Z921,Z921⟩,Z1648,(R Z2483 u108 108)⟩,⟨⟨Z305,Z3733,Z305,Z305⟩,⟨(R u21 Z1130 21),Z4144,(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R u101 Z1898 101),Z2813⟩,⟨⟨Z547,Z3897,Z547,Z547⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),(R u100 Z2056 100),(R u57 Z2951 57)⟩,⟨⟨Z755,Z3971,Z755,Z755⟩,Z1542,(R u106 Z2361 106),Z3261⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3546,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z967,Z4065,Z967,Z967⟩,Z1712,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z377,Z3776,Z377,Z377⟩,⟨(R u85 Z1171 85),Z4160,(R u85 Z1171 85),(R u85 Z1171 85)⟩,(R u101 Z1935 101),Z2852⟩,⟨⟨(R u44 Z569 44),Z3916,(R u44 Z569 44),(R u44 Z569 44)⟩,(R Z1388 u92 92),(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),(R u121 Z3038 121)⟩,⟨⟨Z786,Z3989,Z786,Z786⟩,Z1563,Z2385,Z3304⟩⟩,⟨⟨⟨Z146,Z3613,Z146,Z146⟩,⟨(R (R Z1039 u92 92) u116 116),Z4087,(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,(R u100 Z1796 100),(R (R (R Z2673 u20 20) u36 36) u60 60)⟩,⟨⟨(R u65 Z450 65),Z3825,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1221,(R u101 Z1986 101),Z2905⟩,⟨⟨Z645,Z3934,Z645,Z645⟩,(R u85 Z1481 85),Z2222,(R u121 Z3137 121)⟩,⟨⟨Z809,(R Z4011 u60 60),Z809,Z809⟩,Z1588,Z2413,Z3322⟩⟩,⟨⟨⟨Z184,Z3666,Z184,Z184⟩,⟨(R u21 Z1078 21),Z4127,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R (R u100 Z1867 100) u116 116),Z2770⟩,⟨⟨Z521,Z3873,Z521,Z521⟩,(R u121 Z1277 121),Z2031,(R u57 Z2925 57)⟩,⟨⟨Z695,Z3952,Z695,Z695⟩,Z1516,Z2325,(R Z3205 u122 122)⟩,⟨⟨Z827,(R Z4029 u20 20),Z827,Z827⟩,Z1607,Z2433,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3491,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z925,Z4051,Z925,Z925⟩,(R Z1655 u92 92),(R Z2487 u108 108)⟩,⟨⟨Z331,Z3746,Z331,Z331⟩,⟨(R u21 Z1141 21),Z4148,(R u21 Z1141 21),(R u21 Z1141 21)⟩,(R u37 Z1906 37),Z2824⟩,⟨⟨Z554,Z3901,Z554,Z554⟩,Z1341,(R u57 Z2076 57),(R u57 Z3010 57)⟩,⟨⟨Z772,Z3977,Z772,Z772⟩,Z1546,(R u106 Z2367 106),Z3292⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3568,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z971,Z4071,Z971,Z971⟩,(R u100 Z1751 100),Z2610⟩,⟨⟨Z402,Z3784,Z402,Z402⟩,⟨Z1191,Z4164,Z1191,Z1191⟩,(R u101 Z1939 101),Z2856⟩,⟨⟨Z596,Z3920,Z596,Z596⟩,(R Z1392 u92 92),(R u44 Z2171 44),(R (R (R Z3099 u108 108) u116 116) u122 122)⟩,⟨⟨Z790,Z3997,Z790,Z790⟩,Z1571,Z2390,Z3308⟩⟩,⟨⟨⟨Z172,Z3617,Z172,Z172⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4092,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u100 Z1800 100),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z470,Z3829,Z470,Z470⟩,Z1227,(R u101 Z1996 101),Z2909⟩,⟨⟨Z656,Z3938,Z656,Z656⟩,Z1500,(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u60 60),Z3155⟩,⟨⟨Z814,Z4015,Z814,Z814⟩,Z1595,Z2417,Z3330⟩⟩,⟨⟨⟨Z247,Z3690,Z247,Z247⟩,⟨(R u21 Z1085 21),Z4131,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u37 Z1873 37),Z2792⟩,⟨⟨Z529,Z3877,Z529,Z529⟩,Z1293,(R u100 Z2043 100),(R u57 Z2929 57)⟩,⟨⟨Z713,Z3957,Z713,Z713⟩,Z1520,Z2343,(R Z3210 u122 122)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z4033 u20 20),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1620,Z2437,Z3437⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
