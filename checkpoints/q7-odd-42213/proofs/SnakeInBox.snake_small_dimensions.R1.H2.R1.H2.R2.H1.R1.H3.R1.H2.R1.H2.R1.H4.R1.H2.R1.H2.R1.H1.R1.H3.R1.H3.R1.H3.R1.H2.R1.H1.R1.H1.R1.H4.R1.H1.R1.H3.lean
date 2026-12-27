import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2722678 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1035941177349128326) (lf 3522847) (lf 9518817198302440767492)) (node (lf 100615985488019) (lf 104576584825608357357961242) (lf 15435874339) (lf 100615985488019)) (node (lf 12685025453) (lf 15638257833) (lf 139654620758136) (lf 12685025453)) (node (lf 12685107379) (lf 16712114405) (lf 12685107379) (lf 12685107379))) (node (node (lf 11208302727) (lf 15906480325) (lf 3490135) (lf 11208302727)) (node (lf 1286173) (lf 14832738461) (lf 1925288) (lf 1286173)) (node (lf 11879686313) (lf 16980484269) (lf 11879686313) (lf 11879686313)) (node (lf 106115557073053) (lf 17114800375) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 936845489248256140) (lf 6107619411) (lf 3416479) (lf 936845489248256140)) (node (lf 125906229502117) (lf 140202699579551) (lf 15772155968) (lf 125906229502117)) (node (lf 103915996881045) (lf 15906709713) (lf 103915996881045) (lf 103915996881045)) (node (lf 106115691307167) (lf 8523849851) (lf 106115691307167) (lf 106115691307167))) (node (node (lf 117110136316053) (lf 103367511432038389123694614) (lf 10469269532) (lf 117110136316053)) (node (lf 97318121808009) (lf 9003056068993060733092) (lf 117661971955796) (lf 97318121808009)) (node (lf 1107989974220161190) (lf 2023635) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12953551024) (lf 115457101795695841518534718) (lf 12953551024) (lf 12953551024)))) (node (node (node (lf 1204359) (lf 1679555) (lf 3391797) (lf 1204359)) (node (lf 118209782145159) (lf 14832853147) (lf 17046683683) (lf 118209782145159)) (node (lf 15906349229) (lf 909419) (lf 15906349229) (lf 15906349229)) (node (lf 1548349) (lf 16980549845) (lf 1548349) (lf 1548349))) (node (node (lf 13356032135) (lf 16040730831) (lf 3391845) (lf 13356032135)) (node (lf 86441664369572614550798358) (lf 52232909938719) (lf 13087703092) (lf 86441664369572614550798358)) (node (lf 12953460881) (lf 69826438291535) (lf 12953460881) (lf 12953460881)) (node (lf 139100905971885) (lf 17114783975) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 7748434236364146507923) (lf 14698602707) (lf 3383707) (lf 7748434236364146507923)) (node (lf 1368103) (lf 1818832) (lf 1597512) (lf 1368103)) (node (lf 1098981675319574676) (lf 130857723101360) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 140200551866551) (lf 17114816731) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 7822230220957683957892) (lf 1108003719927611542) (lf 10603487262) (lf 7822230220957683957892)) (node (lf 792726454291169416) (lf 131407277777095) (lf 138552693194836) (lf 792726454291169416)) (node (lf 35737953558581) (lf 2056371) (lf 35737953558581) (lf 35737953558581)) (node (lf 1859779) (lf 1148555360443547838) (lf 1859779) (lf 1859779)))) (node (node (node (lf 1089541) (lf 1925327) (lf 3408183) (lf 1089541)) (node (lf 1253401) (lf 68725718556701) (lf 1376323) (lf 1253401)) (node (lf 16040452263) (lf 2056427) (lf 16040452263) (lf 16040452263)) (node (lf 68723570745373) (lf 16443416757) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 92919001325701) (lf 1712335) (lf 3457383) (lf 92919001325701)) (node (lf 303139) (lf 14967070879) (lf 138550545711156) (lf 303139)) (node (lf 12148170899) (lf 17114718415) (lf 12148170899) (lf 12148170899)) (node (lf 69823350956087) (lf 16577781943) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 99516071190675) (lf 102762974726246480931749908) (lf 11275534360) (lf 99516071190675)) (node (lf 96218610196615) (lf 1053968771944571074) (lf 16913031292) (lf 96218610196615)) (node (lf 1499191) (lf 111830139851395718072385586) (lf 1499191) (lf 1499191)) (node (lf 7084410014100092207262) (lf 114852565098911132447113276) (lf 7084410014100092207262) (lf 7084410014100092207262))) (node (node (lf 87421443301523) (lf 5839167513) (lf 12080021539) (lf 87421443301523)) (node (lf 1044931881915941000) (lf 8781695141208057757862) (lf 138552827412566) (lf 1044931881915941000)) (node (lf 66524816023607) (lf 9224480056518695862450) (lf 66524816023607) (lf 66524816023607)) (node (lf 125908377247941) (lf 8523849793) (lf 125908377247941) (lf 125908377247941)))) (node (node (node (lf 11074183301) (lf 14027432133) (lf 3547567) (lf 11074183301)) (node (lf 10268885128) (lf 14832804045) (lf 14362673238) (lf 10268885128)) (node (lf 11879702697) (lf 16980484325) (lf 11879702697) (lf 11879702697)) (node (lf 103916399665309) (lf 8523800663) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 112711552868493) (lf 1712273) (lf 3391859) (lf 112711552868493)) (node (lf 55528894341157) (lf 17114587343) (lf 13087801408) (lf 55528894341157)) (node (lf 93091568025198314593337380) (lf 140203773452463) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 140200686117051) (lf 136905708437736) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 99516339658901) (lf 1098999269653364884) (lf 117657945423896) (lf 99516339658901)) (node (lf 1035923583082487942) (lf 130307497681061) (lf 1925192) (lf 1035923583082487942)) (node (lf 93696104730988573316399126) (lf 2007251) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 96716463925156082222497824) (lf 1139548161054572732) (lf 96716463925156082222497824) (lf 96716463925156082222497824))) (node (node (lf 118208171548823) (lf 8120868937) (lf 589859) (lf 118208171548823)) (node (lf 1925293) (lf 66527500755017) (lf 16644923512) (lf 1925293)) (node (lf 66524279119897) (lf 8389566517) (lf 66524279119897) (lf 66524279119897)) (node (lf 56630687899719) (lf 3383707) (lf 56630687899719) (lf 56630687899719))))) (node (node (node (node (lf 1106053) (lf 1035945575395639430) (lf 3244331) (lf 1106053)) (node (lf 118209782145171) (lf 14967087323) (lf 1925155) (lf 118209782145171)) (node (lf 15906250925) (lf 16712016101) (lf 139654889193596) (lf 15906250925)) (node (lf 12819325083) (lf 16712114389) (lf 12819325083) (lf 12819325083))) (node (node (lf 13355786375) (lf 15906611405) (lf 3359067) (lf 13355786375)) (node (lf 85837127663781805736280084) (lf 16980353181) (lf 16644374648) (lf 85837127663781805736280084)) (node (lf 106114751766673) (lf 15906480301) (lf 106114751766673) (lf 106114751766673)) (node (lf 139101174472877) (lf 16712130791) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 10134659219) (lf 14430150867) (lf 3441021) (lf 10134659219)) (node (lf 125906229436549) (lf 14899970256) (lf 136352327729216) (lf 125906229436549)) (node (lf 134702322458773) (lf 15638077617) (lf 134702322458773) (lf 134702322458773)) (node (lf 140200686117039) (lf 17114833147) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 117110136348821) (lf 1108007568553951430) (lf 11275567132) (lf 117110136348821)) (node (lf 128104984289445) (lf 1892455) (lf 126458065109076) (lf 128104984289445)) (node (lf 1107989974220161174) (lf 2023603) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1614019) (lf 140203773386943) (lf 1614019) (lf 1614019)))) (node (node (node (lf 1597575) (lf 1794253) (lf 3424565) (lf 1597575)) (node (lf 6715326495144419672198) (lf 14967070875) (lf 12080971828) (lf 6715326495144419672198)) (node (lf 11879702695) (lf 1941739) (lf 11879702695) (lf 11879702695)) (node (lf 35738221977629) (lf 16980549813) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 84122371432583) (lf 14966972615) (lf 3424613) (lf 84122371432583)) (node (lf 86441664369572614550765582) (lf 69825364418591) (lf 116560312827956) (lf 86441664369572614550765582)) (node (lf 3691421747) (lf 69826438291503) (lf 3691421747) (lf 3691421747)) (node (lf 9298023808194401632412) (lf 17114783959) (lf 9298023808194401632412) (lf 9298023808194401632412))) (node (node (lf 1220629) (lf 14430134419) (lf 11275468816) (lf 1220629)) (node (lf 56628540203047) (lf 1802448) (lf 14228676692) (lf 56628540203047)) (node (lf 1098977826827436180) (lf 130857454665904) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 140200551866527) (lf 17114816699) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 1237015) (lf 1108007568553853078) (lf 11275583518) (lf 1237015)) (node (lf 1044931881915957412) (lf 128108608413863) (lf 139652204838996) (lf 1044931881915957412)) (node (lf 31339772813337) (lf 1859795) (lf 31339772813337) (lf 31339772813337)) (node (lf 1613893) (lf 1148555359906676926) (lf 1613893) (lf 1613893)))) (node (node (node (lf 10000343173) (lf 1794243) (lf 3424567) (lf 10000343173)) (node (lf 84122774184073) (lf 14832853205) (lf 1597608) (lf 84122774184073)) (node (lf 16040583343) (lf 1941613) (lf 16040583343) (lf 16040583343)) (node (lf 106115557187765) (lf 2023543) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 684626317392527492) (lf 14027448465) (lf 3506535) (lf 684626317392527492)) (node (lf 319523) (lf 14967038159) (lf 139650057355316) (lf 319523)) (node (lf 12550856883) (lf 17114718383) (lf 12550856883) (lf 12550856883)) (node (lf 69823216672799) (lf 16577650871) (lf 69823216672799) (lf 69823216672799))) (node (node (lf 117108257235091) (lf 121510330671253) (lf 13087473688) (lf 117108257235091)) (node (lf 127005338443943) (lf 107598678076773038304280644) (lf 17047249022) (lf 127005338443943)) (node (lf 93696104730989123407855654) (lf 2023669) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9371810785588751483038) (lf 139104127525053) (lf 9371810785588751483038) (lf 9371810785588751483038))) (node (node (lf 100615582834835) (lf 8120885321) (lf 12214255651) (lf 100615582834835)) (node (lf 10994736881380318609442) (lf 9076870068535266164902) (lf 139652339056726) (lf 10994736881380318609442)) (node (lf 66524279136281) (lf 8121131061) (lf 66524279136281) (lf 66524279136281)) (node (lf 125908377182341) (lf 8523817025) (lf 125908377182341) (lf 125908377182341)))) (node (node (node (lf 13221666949) (lf 14832771277) (lf 3293515) (lf 13221666949)) (node (lf 10268868744) (lf 16980353237) (lf 15302197348) (lf 10268868744)) (node (lf 106114751783057) (lf 15906676941) (lf 106114751783057) (lf 106114751783057)) (node (lf 139100906021045) (lf 8523800631) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 25840603766799) (lf 1728595) (lf 3424627) (lf 25840603766799)) (node (lf 99517413531813) (lf 14966972575) (lf 12885491776) (lf 99517413531813)) (node (lf 93091568025198314593337364) (lf 9372022478413690945710) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 106115691372719) (lf 16712122612) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 117108525703317) (lf 1098995421161226388) (lf 126454038577176) (lf 117108525703317)) (node (lf 1035927981531652230) (lf 130307766132933) (lf 16643981384) (lf 1035927981531652230)) (node (lf 105015642742935) (lf 2007219) (lf 105015642742935) (lf 105015642742935)) (node (lf 106115624304816) (lf 1139548160517701820) (lf 106115624304816) (lf 106115624304816))) (node (node (lf 100615582834823) (lf 5704851481) (lf 14227767331) (lf 100615582834823)) (node (lf 1532079) (lf 66527500738633) (lf 16913358972) (lf 1532079)) (node (lf 66524816023577) (lf 7852564565) (lf 66524816023577) (lf 66524816023577)) (node (lf 127008023109831) (lf 3375389) (lf 127008023109831) (lf 127008023109831))))) (node (node (node (node (lf 1204357) (lf 12175328519692063703106) (lf 3309867) (lf 1204357)) (node (lf 100615985488007) (lf 14832853203) (lf 16643981347) (lf 100615985488007)) (node (lf 12684992677) (lf 15638241449) (lf 12684992677) (lf 12684992677)) (node (lf 16845889723) (lf 16712114357) (lf 16845889723) (lf 16845889723))) (node (node (lf 11208417415) (lf 14027448519) (lf 3318163) (lf 11208417415)) (node (lf 85837127663781805736230924) (lf 9298154428528259072156) (lf 16912810108) (lf 85837127663781805736230924)) (node (lf 12953460909) (lf 9298226494919463764140) (lf 12953460909) (lf 12953460909)) (node (lf 139101174472861) (lf 16712130775) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 14161191059) (lf 14698586323) (lf 3539325) (lf 14161191059)) (node (lf 1026915284316102788) (lf 1818844) (lf 138551351017536) (lf 1026915284316102788)) (node (lf 846776247694688404) (lf 130857723298000) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 140200686117023) (lf 16980599003) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 117110136283269) (lf 999917328870719638) (lf 13087506460) (lf 117110136283269)) (node (lf 128104447385737) (lf 108203214782563847118798918) (lf 15772319828) (lf 128104447385737)) (node (lf 1107986125593821334) (lf 2056419) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1630403) (lf 1148555360443678942) (lf 1630403) (lf 1630403)))) (node (node (node (lf 1597587) (lf 1695939) (lf 3506485) (lf 1597587)) (node (lf 7895918115861830975622) (lf 9224371956933029675162) (lf 12215189558) (lf 7895918115861830975622)) (node (lf 12819243183) (lf 1958123) (lf 12819243183) (lf 12819243183)) (node (lf 68723839311925) (lf 16443547861) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 92919001325703) (lf 16040714439) (lf 3408231) (lf 92919001325703)) (node (lf 18144022470673) (lf 14967070935) (lf 117659824472116) (lf 18144022470673)) (node (lf 12282405043) (lf 17114718439) (lf 12282405043) (lf 12282405043)) (node (lf 9298010295745849426076) (lf 17114783927) (lf 9298010295745849426076) (lf 9298010295745849426076))) (node (node (lf 46732801187861) (lf 8043744303020015894674) (lf 136349106503696) (lf 46732801187861)) (node (lf 56628540137479) (lf 6913040483) (lf 14362894422) (lf 56628540137479)) (node (lf 9002857884217955877012) (lf 129757943038128) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 140200551833775) (lf 2072701) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 47832447000599) (lf 5839167561) (lf 136350046027806) (lf 47832447000599)) (node (lf 1044928033423917192) (lf 9076870068535266394310) (lf 15772336214) (lf 1044928033423917192)) (node (lf 66524279136309) (lf 1859763) (lf 66524279136309) (lf 66524279136309)) (node (lf 55530505183301) (lf 1148553160883421374) (lf 55530505183301) (lf 55530505183301)))) (node (node (node (lf 11074084997) (lf 1053962173398220994) (lf 3473719) (lf 11074084997)) (node (lf 84122707067016) (lf 16980353243) (lf 1376328) (lf 84122707067016)) (node (lf 1450033) (lf 68726792429645) (lf 1450033) (lf 1450033)) (node (lf 106115557187741) (lf 8121147479) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 756683911430455428) (lf 1712333) (lf 3482023) (lf 756683911430455428)) (node (lf 417827) (lf 17114587351) (lf 13087719478) (lf 417827)) (node (lf 12282388627) (lf 16040714415) (lf 12282388627) (lf 12282388627)) (node (lf 106115691405495) (lf 2039929) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 117110136283283) (lf 1098999269653364932) (lf 10201137176) (lf 117110136283283)) (node (lf 100616656707719) (lf 107598382910851810972958756) (lf 14227767368) (lf 100616656707719)) (node (lf 93696104730989123407855638) (lf 2056437) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9371806279240076607646) (lf 1139548161054703836) (lf 9371806279240076607646) (lf 9371806279240076607646))) (node (node (lf 118207768879251) (lf 5839069209) (lf 12885426211) (lf 118207768879251)) (node (lf 1433773) (lf 1908841) (lf 136354743648356) (lf 1433773)) (node (lf 35737953542169) (lf 8389566565) (lf 35737953542169) (lf 35737953542169)) (node (lf 954875284410613892) (lf 8389599297) (lf 954875284410613892) (lf 954875284410613892)))) (node (node (node (lf 13221798021) (lf 15906513101) (lf 3424597) (lf 13221798021)) (node (lf 32437673631771) (lf 14832803997) (lf 15436415078) (lf 32437673631771)) (node (lf 12953460911) (lf 15906676909) (lf 12953460911) (lf 12953460911)) (node (lf 106115557138605) (lf 7986798679) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 43432789811215) (lf 6107603027) (lf 3252619) (lf 43432789811215)) (node (lf 99517145063557) (lf 140202699612375) (lf 116561118134336) (lf 99517145063557)) (node (lf 93091568007182266614972436) (lf 16040960233) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 106115691372703) (lf 16712122600) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 99516071190661) (lf 1098999269653250196) (lf 136349643374616) (lf 99516071190661)) (node (lf 128104447402149) (lf 128108474179749) (lf 16912449608) (lf 128104447402149)) (node (lf 135801968320663) (lf 2056439) (lf 135801968320663) (lf 135801968320663)) (node (lf 12953567420) (lf 1139544861982818492) (lf 12953567420) (lf 12953567420))) (node (node (lf 118207768879239) (lf 8120868889) (lf 14362001443) (lf 118207768879239)) (node (lf 128655344124076) (lf 15638257893) (lf 17047576702) (lf 128655344124076)) (node (lf 1531963) (lf 7852433461) (lf 1531963) (lf 1531963)) (node (lf 127008023044231) (lf 3440925) (lf 127008023044231) (lf 127008023044231))))) (node (node (node (node (lf 1597573) (lf 1695949) (lf 3375413) (lf 1597573)) (node (lf 118209782210711) (lf 16846135515) (lf 16912449571) (lf 118209782210711)) (node (lf 15906218149) (lf 16712016041) (lf 15906218149) (lf 15906218149)) (node (lf 9224227824150620029082) (lf 16980549861) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 13355901063) (lf 14966989007) (lf 3514795) (lf 13355901063)) (node (lf 1302559) (lf 1826911) (lf 17047027838) (lf 1302559)) (node (lf 12953460905) (lf 1957999) (lf 12953460905) (lf 12953460905)) (node (lf 103915996946589) (lf 16712130743) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 10403111059) (lf 14295916691) (lf 3359103) (lf 10403111059)) (node (lf 1026919682631049348) (lf 14899970256) (lf 139650862661696) (lf 1026919682631049348)) (node (lf 1098981675319574692) (lf 130857723297968) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 105015911309471) (lf 16980598971) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 6641530511650192507012) (lf 1108007568553951382) (lf 136349911810076) (lf 6641530511650192507012)) (node (lf 128104984289417) (lf 108203214755541699262988326) (lf 136353669906516) (lf 128104984289417)) (node (lf 1107989974220062870) (lf 2056403) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728707) (lf 1148555360443678910) (lf 1728707) (lf 1728707)))) (node (node (node (lf 106662426886276) (lf 1794255) (lf 3359031) (lf 106662426886276)) (node (lf 7896026205551422750854) (lf 1810525) (lf 12886278208) (lf 7896026205551422750854)) (node (lf 12819226791) (lf 1925347) (lf 12819226791) (lf 12819226791)) (node (lf 68723570810909) (lf 16443547829) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 84122371432581) (lf 16040845519) (lf 3424615) (lf 84122371432581)) (node (lf 35736342732817) (lf 17114587355) (lf 136351522422836) (lf 35736342732817)) (node (lf 12550840499) (lf 16040911055) (lf 12550840499) (lf 12550840499)) (node (lf 1564735) (lf 16577781975) (lf 1564735) (lf 1564735))) (node (node (lf 86321931657363) (lf 1744981) (lf 10200834072) (lf 86321931657363)) (node (lf 100617059377319) (lf 15504023779) (lf 16644595832) (lf 100617059377319)) (node (lf 1098981675319459988) (lf 679987) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 140200551833759) (lf 8389615677) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 47832447049751) (lf 8120885333) (lf 1376291) (lf 47832447049751)) (node (lf 1044931881915957384) (lf 9076870068535266394278) (lf 136353804124246) (lf 1044931881915957384)) (node (lf 35737953558553) (lf 1728691) (lf 35737953558553) (lf 35737953558553)) (node (lf 55531042054213) (lf 8523849849) (lf 55531042054213) (lf 55531042054213)))) (node (node (node (lf 13221568645) (lf 1679437) (lf 3408193) (lf 13221568645)) (node (lf 10268885140) (lf 139103053766869) (lf 14228455508) (lf 10268885140)) (node (lf 106114751783081) (lf 68726792429613) (lf 106114751783081) (lf 106114751783081)) (node (lf 139101174472891) (lf 8523800679) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 24740957921293) (lf 14027432081) (lf 3359091) (lf 24740957921293)) (node (lf 811043) (lf 14967038111) (lf 136351656640566) (lf 811043)) (node (lf 1482805) (lf 140203773452495) (lf 1482805) (lf 1482805)) (node (lf 106115691405471) (lf 8121032761) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 86321931657349) (lf 990909030104334484) (lf 116558433779736) (lf 86321931657349)) (node (lf 127005875314855) (lf 107598678058756990325784612) (lf 14362001480) (lf 127005875314855)) (node (lf 93696104703966975552176150) (lf 2007267) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1581121) (lf 1139548161054703804) (lf 1581121) (lf 1581121))) (node (node (lf 87421443301511) (lf 8120885273) (lf 1597475) (lf 87421443301511)) (node (lf 1532077) (lf 57731273498697) (lf 136354877866086) (lf 1532077)) (node (lf 66524816023605) (lf 8389566549) (lf 66524816023605) (lf 66524816023605)) (node (lf 1026932878448541828) (lf 3227907) (lf 1026932878448541828) (lf 1026932878448541828)))) (node (node (node (lf 10134560903) (lf 14832738501) (lf 3490133) (lf 10134560903)) (node (lf 50029859676187) (lf 16980353229) (lf 1376363) (lf 50029859676187)) (node (lf 106114751766697) (lf 16980484301) (lf 106114751766697) (lf 106114751766697)) (node (lf 139101174472885) (lf 7986667575) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 927837191354310790) (lf 5704933395) (lf 3449251) (lf 927837191354310790)) (node (lf 125906229469349) (lf 140202699579599) (lf 117660629778496) (lf 125906229469349)) (node (lf 93091568025196665124454420) (lf 16040927409) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 140200686117047) (lf 16712106216) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 117108257235077) (lf 1761367) (lf 138548666662936) (lf 117108257235077)) (node (lf 128104984289447) (lf 9003074085041039229092) (lf 17046683720) (lf 128104984289447)) (node (lf 855784546461073558) (lf 2023651) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12953567408) (lf 2089087) (lf 12953567408) (lf 12953567408))) (node (node (lf 118209782161559) (lf 8120770585) (lf 15301640227) (lf 118209782161559)) (node (lf 11879686309) (lf 16712016103) (lf 138555109113976) (lf 11879686309)) (node (lf 12819341499) (lf 16980582645) (lf 12819341499) (lf 12819341499)) (node (lf 963883583311200390) (lf 3440927) (lf 963883583311200390) (lf 963883583311200390))))))
set_option maxRecDepth 65536 in
private def p2722678 : Prog := (q (q (q (q (q (q (q (q (q (w 0x59a282c1710919 0x53a0afc15f06c6 0x58a0a2c14506b6 0x70c07e4167825a) (w 0x110421445078372 0xf741aa83da8853 0xeac15f826287b7 0x103e224840e87bb)) (q (w 0x14261b0836707c9 0x96418c801b03ed 0xe241e283d504aa 0xd6412b450b848a) (w 0xd9c12c425784ba 0x55212ec38907aa 0xf52286c06f0256 0x99a287c3890786))) (q (q (w 0x112422345118756 0x9941b0826a888f 0x9ae1ae83d484cb 0x70407e45138776) (w 0xf0c1ec41b7836e 0x145603082588383 0xef220bc441082d 0x144a1dec3bf06a6)) (q (w 0x10dc1a843bf86fe 0x6a41ec43f987f2 0x10fc20544378786 0x144e20784068817) (w 0x73e1d681cf02c5 0x102209ec16d0279 0xeea0ecc1d9082e 0x10fc20e441786fe)))) (q (q (q (w 0x145e1e183d6883b 0x3f228cc3910a29 0x49c0f0451b823e 0x4f6095813c8a3b) (w 0x147e24b80610915 0x1486257806109cd 0x81420284250835 0xe941dd420581e6)) (q (w 0xe2c1bf84ae880b 0x109606a81648837 0x77a291c3a70775 0xd6413441c5838a) (w 0x149e12182588a4b 0x3f2294c3ad02c5 0x1104204452b81fe 0x133e267800e8813))) (q (q (w 0x3f2296c0cf02bd 0xd3c128452f8392 0x109c20f434f827e 0x14c615b8264883f) (w 0x14ce1b0836f02c9 0xeea29ac29f0585 0x8841a245378742 0x14ee09381de8a73)) (q (w 0x110a29ec1a503c1 0x6c40a9453f8816 0x6c602b809a82a7 0x104a2a0c3c307c9) (w 0x10f41fb4413887e 0x3f2000c0010806 0x3f20cdc19b0352 0x52c0a481c7020a))))) (q (q (q (q (w 0x10820e3c12d02ce 0xf141b843f7884e 0x8941918214878b 0xc8e0f2834b068e) (w 0x100e1a581030689 0xc92210c39f0a19 0x3f2213c3450806 0xe141dc443d8796)) (q (w 0x150e09681468a1b 0x3f22a2c18506e1 0x4079454781a6 0x3ce0c980fc8003) (w 0x64e0d3819901f9 0xf9a082c1050291 0xc4421e41a7837e 0x12340b7848e887b))) (q (q (w 0x15261e183e682df 0x152e123813506e1 0x4ea079c19d01e5 0xbac1de45138a26) (w 0xd2c10e834685d7 0xda407f81468a9b 0x812081c10307ae 0xeea2a7c09d013e)) (q (w 0xe1420245518706 0x155615682628aa7 0x155e0f080ff0289 0x6560ca81a101f9) (w 0x3dc09780c5028d 0x9c01481648ab3 0xca419582048ab7 0xca600e80c4840b)))) (q (q (q (w 0x262195c10f01b1 0x156c195455d8042 0x1fc134816502c6 0x43c2ae80d88657) (w 0x52a2adc16502c6 0x157e02e809b002a 0xd3a2b0c11d03bd 0xd3e026818f0522)) (q (w 0x77c0f081bb0329 0xa0604f82808ac7 0x52a215c43f0855 0x11241fd456585ba) (w 0x27c14080a30846 0x10d4218409f8482 0xa0611882c88483 0xb221fdc2b70591))) (q (q (w 0xcea211c2310566 0x10c61648349045e 0x58c085807b01b1 0x4c04b40d982c2) (w 0xbfc1de44358132 0x159e08581de8893 0x6d40dd812501f9 0x5822b4c1dd03c2)) (q (w 0x15ae0dd83ad0ace 0x5822b6c1b501f9 0xf5a2b7c3ad037e 0xfbc27445718632) (w 0x14ae086852a8ae7 0x7840a4814f025e 0x15d6030825a829f 0xdb61ab836d0295)))))) (q (q (q (q (q (w 0x28c05280370a9d 0xab41324037815a 0x77c08983488147 0x64401b40a5823a) (w 0x2a401e803b0a9e 0x2b41fe83ff0156 0xee08e80f2806f 0xf61aa8353034d)) (q (w 0x7840ef81bb01e5 0x6460bf81d28157 0x52a0d3c1cd0a5d 0x582061c38f0186) (w 0x7341f381118222 0x5921fec3ad0786 0xffe0968167021e 0x52a0c8c1670322))) (q (q (w 0xad42884105820a 0x14001808e8a23 0x153e0d381668a5f 0x5241ff81c70321) (w 0xeb42a74577825a 0x6fc1d681668a9f 0x4b41fe819a8af3 0x15ee21e83e687fb)) (q (w 0x136a2bec3850a45 0x6dc0ef457f84ea 0x10be21f842e8b03 0x3f22c1c29b04b1) (w 0x6b22c2c1a3032e 0xbb22c3c0f501f6 0x5c12d4589859e 0xd841a9805f0136)))) (q (q (q (w 0x100620c84008b17 0xfb41f483330879 0xc64194814a8833 0x95c12e836f0642) (w 0xca6030829b0a2a 0xee055803b0ad1 0x2ae0ce812503c1 0x10f407e81cb07d1)) (q (w 0xda418583d68397 0x67c0ee8149029e 0xfac1ae83ec829f 0xcee186833a87d7) (w 0xb42100c1e50401 0x7940ff41e983d2 0x9360f3824c83ff 0x7da0fac1e303e9))) (q (q (w 0x79410141f783c6 0xb4618583248407 0x10da09ec3730279 0xe442ba43258716) (w 0x54e1cd815287db 0xc8a081c1a90205 0xde41a740f981f2 0xd3e109850a8647)) (q (w 0x81204fc2a9013d 0xffc0e342058612 0xaa621c8350838f 0xaa2184c43b06a1) (w 0x10fc18442a98882 0x836106800e8613 0x3a0f3c1e7001d 0x11dc00741e383c6))))) (q (q (q (q (w 0x7960f2800e86a3 0x3a104c209001d 0x124c00742138426 0x10e6264800e886f) (w 0x3a21dc4cb001d 0x1344007443f8972 0x11de269800e8883 0x3a249c4cd001d)) (q (w 0x114c00744b5896a 0x12a6254800e88a7 0x852007c465001d 0x1c10a400d801a) (w 0x2e0058214800f 0xd3a081c38b0205 0xecc195420b8416 0x41400a80c4842b))) (q (q (w 0x34267432b8296 0xd3e27c80070016 0x119618d82350689 0x12e615782b90015) (w 0xf2c08281ab0291 0x4c40a544c986d2 0x69c29444cb817e 0x14c02f8436899b)) (q (w 0x9bc13984d489a3 0xc04196834689a7 0xfa408981d08a17 0x52a0e8c3c30a82) (w 0xe2c0968515817a 0xfd41f985028a53 0x13261aa84c88a07 0x78a2bac2310585)))) (q (q (q (w 0x144c210458d848e 0x1cc21b44218256 0x34c21e451380f6 0x142c1f382ef063a) (w 0xc1416783a9065a 0x163e0dd81de81a7 0x4bc2c8c019028d 0x43407e85598ab2)) (q (w 0x53c0f081dd0206 0x16561d285508b27 0x164a2cbc3c307d1 0x5222c9c19f0716) (w 0x3f22acc12f0ab2 0x9a208dc1230236 0xeac2cb412386ce 0x166e03282588b33))) (q (q (w 0x1c005800d087d 0x167e19085168b3b 0xe2c0cf812d0291 0x168e196834a8b43) (w 0x16961c5819f0a85 0x167a2cec4c10b39 0x124a2cfc38b0352 0x13b400680070016)) (q (w 0x16a60dd81da8b4f 0x49408e85070af5 0x96c10f81f68af7 0x1402a85ab84b2) (w 0x16b61e383d6800b 0x16642a081130395 0x1c0fb41cb8b3e 0x166612c825b043e))))))) (q (q (q (q (q (q (w 0x496092811d01f9 0x5220f4c30f03d1 0x92c0f3430f8b22 0x167e19884268b23) (w 0x18e03181930291 0xdd40f6831505a5 0xb4e11081f683db 0x16be06781cd02c1)) (q (w 0x98a2d8c0cf02c1 0xbac17745b3857a 0x802175c3a105da 0xba617485b5845a) (w 0x1a22dbc38304b5 0x14be04d80990a5e 0x3f418c818507ad 0x67c0f0810d0206))) (q (q (w 0x129a081c3870942 0x6742ab418587de 0xe2c0a745578a0e 0x15261d68548829f) (w 0x129a2dcc3f50949 0xfcc25145bb87e2 0x133408385168b7b 0x13361c58543025a)) (q (w 0xf1c1ff81d302c5 0x16f22dfc12d06ba 0x9341b845bd874e 0x1442ac829505b2) (w 0x74c2a183d707b2 0xffc0b181910aee 0x16fc1c5812d0942 0x29c0eb824f0b7a)))) (q (q (q (w 0x25a0c8c4a704be 0x8421b41d38a3e 0x15dc2af809900a2 0x4b425083b302ca) (w 0x4b42de8164849b 0x14402e84370aba 0xb642de81c685b3 0x129c250819108d6)) (q (w 0xe2c0eb824d0932 0xea0c8c13703a6 0xff426641c78942 0x12840e3848f0322) (w 0x6442af85128323 0x105a0c8c12d0716 0xa6c12b41c7874e 0x93618c83d483a7))) (q (q (w 0x26403480090069 0x163a16cc435012e 0x15a40cb8585024a 0x128c0bb848f07af) (w 0x12840c8848b038e 0x164c08181dc8323 0x1262081c4a1033e 0xdfc20281c784da)) (q (w 0x40c245816d0946 0xff60c8848d092a 0x128c1de8341077d 0xb2c194848b02da) (w 0xff424b83890536 0x125a1a0c191091a 0xca424c83bf84da 0x128c245841b080a))))) (q (q (q (q (w 0xd04247850502d2 0x6460c8848d092a 0x26a1a0c5370b75 0x125c28f83910656) (w 0x6442dc432b8916 0x122c1c2834087fb 0xd6c224855a8683 0x106e1d385130a46)) (q (w 0x133624c8551077d 0xe9c20d843500fe 0x128c1a08169091a 0x644252849507fa) (w 0xff618e85068683 0xbd41de83b70945 0xea4196857a8837 0xef40b684a28a0b))) (q (q (w 0x15ec06c833f091a 0x774079848b0302 0x141408e81250372 0x3662508341091e) (w 0xeb4251816d0919 0x3cc24580d90742 0x47409281b903ba 0x3661a0848f0942)) (q (w 0xad413182e907c9 0x10c034852f0006 0x26c04c835506b2 0xef429b83a10aa2) (w 0x1234245816d0946 0x6fc0e180f3032a 0x3640e281df03c2 0x6061a0848f0942)))) (q (q (q (w 0x5fc0ea8079038d 0x10dc03e81c68373 0x12540dc858700ae 0x7840ef81810322) (w 0x2640218341091e 0x1fc0e341b98136 0xeec24b83850372 0x6e624a85510132)) (q (w 0x6440e2c3ef0949 0x75219fc181094e 0x134402d80770b0e 0x12641df817f00c2) (w 0x26c04c83a7074a 0x78419f84a30372 0x123c0c8849503be 0x20dcc1810682))) (q (q (w 0x8fc05c80cb019a 0x104c184832302b2 0xdc000c41d0816 0x6cc0958463042e) (w 0x122c0088057000e 0x12341c2843708d6 0x101403e80790566 0xa0c136849900fe)) (q (w 0xb340f782a7051e 0x126c16482cb072e 0x11241818343093a 0x127c248846f077a) (w 0x5f4094844b0782 0x12c24784a1024a 0x32e1bb806b0086 0x32c066c3ef0945)))))) (q (q (q (q (q (w 0xd040c884a5092a 0x26c0dc8181094e 0x2e410240cb8132 0x10ac172813f03da) (w 0xb341bc842f0816 0xdc18a83d08173 0xa3c04f80b90886 0x127424d82cb03f2)) (q (w 0xef422483030686 0x4ac0d982ab0946 0x63c056816d0736 0x118c246846b0932) (w 0xde4289807700fa 0x147c02f84d100b6 0x12c03580cb092e 0x1244237809b0132))) (q (q (w 0xf0420d8495093e 0x6442528181094e 0x4940be81290896 0xd0424784a10372) (w 0x4a60b6848a8197 0x8020acc26d0929 0x99c13482b30046 0xdc0be80008303)) (q (w 0x294218804d024a 0xa3c150822308c6 0x128410b82350596 0xddc24f849108de) (w 0xb3409583c107be 0x1a000c1b3093a 0x11aa0dcc2010aaa 0x108c03c81b90002)))) (q (q (q (w 0x10dc008802f0896 0x604035801f00ea 0x125424d81ef0942 0x12942248215091a) (w 0xd641d280cb0322 0xe14245838106b6 0x12641a0848f080a 0x1124100400182b2)) (q (w 0xb241338027044a 0x10141ac83a504c6 0x41cb849c8023 0x126400882a70892) (w 0x4a4246400182b2 0x129400080cc805f 0xc6c1a640018322 0x70c079802e819b))) (q (q (w 0x12840ef81e1037e 0x366251802f81b2 0xbe1a0802f091d 0x126415a801101b1) (w 0x123c00084a702b2 0xbc0c240018682 0x460c884a50946 0x147c195856507d9)) (q (w 0x7da017c4970916 0x96414c80d98606 0x86406c41298706 0xd8409482530596) (w 0x2a206cc5510b16 0x110c20080b9013a 0x2e204ec18f088a 0xd2401b812502fa))))) (q (q (q (q (w 0x2741e88313062a 0x6cc03780ad013e 0xa9c11782bb08d6 0xc0c118849b0592) (w 0x118c015818f0896 0xa7402584d10016 0x96c14782930532 0xde409580d904aa)) (q (w 0x12741e081f9005e 0xe8c24c84a7091a 0xd8c1c983a1074e 0x16541c182f506c2) (w 0x125c00883bd0aa2 0xd0424780cb0002 0x128424a8191094a 0x624f849108de))) (q (q (w 0x46055850703b9 0xae00e82dd0189 0xbe04b801f0135 0xb7a01bc3910291) (w 0x71204ec31d0182 0xb3c16f409f833e 0x2b618183b88153 0xaa05cc1130221)) (q (w 0x12842b4402b820a 0xe142518173091a 0x129a060c00108a2 0x3cc05c83ef007a) (w 0x12940b9848d0182 0xd6c1c2838b0946 0x422884a106a6 0x1234096856a807b)))) (q (q (q (w 0x3cc000845102e6 0x27c25340b98942 0x9d424a409f8172 0x101424c800108a2) (w 0x27e01e809f0946 0x2e60da852b03c1 0x2e2060c1b50a55 0x27c01e85430942)) (q (w 0x126205cc09f03ba 0x5cc251840504e2 0x114424b80b9091a 0x31205cc03d0002) (w 0xc3c0a380ff0606 0xf42a883bd06c6 0x2e604f81e10172 0x128a060c0c10a85))) (q (q (w 0x30424681730172 0x114425081dd03c2 0xf604f803d0002 0x125a04fc29b07b5) (w 0x128c1d3855104f6 0x122c0b5848d02f2 0x12540008451007a 0x2b61c080ac807b)) (q (w 0x5d4245857d02dd 0xf4247817b0946 0x15b2000c00108a2 0x96201ec1db0b52) (w 0xe0c05cc2550036 0xa2414582c4818b 0xea419683e48197 0x3fe159857481b3)))))))) (q (q (q (q (q (q (q (w 0x132a088c04d0275 0xe242c14129871e 0x5ce11a82ca82df 0x5e6133822b04d1) (w 0x5ee1fc84070275 0x60612c821f04b5 0x99a0c2c3850291 0xee2013c263004e)) (q (w 0xc6416f4191874a 0xd5c19682ea8373 0xc0c1de41c38772 0xc6418f81f6838b) (w 0x256016809483db 0xf6210fc3870499 0xeac0e5422b86ce 0xd741b380268397))) (q (q (w 0x936095813a847f 0x77a129c19f0a39 0xa2608c80eb021e 0xd22145c3190b59) (w 0xe1c2b842ab821a 0xabc1e4828c85d7 0x9541b383d4851b 0x8761c48219043a)) (q (w 0x9a184c37f0809 0xc1c1de43158492 0x6360c681388637 0x98a191c3070a19) (w 0x184293432b8402 0xd061248266867f 0x58a1a1c3a70159 0xe2412a437786de)))) (q (q (q (w 0x35c0b243bf8536 0x1841c8814a87bf 0x10061d3855087f3 0x102e096838f0295) (w 0x167a209c2b507c9 0x10ea20dc2070462 0x13940058007001a 0x99c0fe8590883b)) (q (w 0x146a0fec3af04ca 0xea4176442b822e 0x10c60d38548885f 0x424221c17f01f9) (w 0x3a2222c3d907aa 0x16ca225c0190026 0x99224fc3ab0492 0x2d40c644cb80fe))) (q (q (w 0x2fc23f418d8162 0x6361bc818c89a3 0xc8e23783a70645 0xb9a282c1bb0b61) (w 0x2dc059839d03f2 0x143603f826885cf 0x144e1c880650a29 0x1212044c0890849)) (q (w 0x146e191842587de 0x41406e81a702c1 0xeb409684830296 0x132e15a84ca81bb) (w 0xc8c28fc3f50909 0x149e06a83508a47 0x2dc05881ef05ad 0x37c07981da8a5f))))) (q (q (q (q (w 0x6fc2b7846f019e 0x146c244852308ea 0xf206fc12d0906 0x67c2d280bb01c6) (w 0x76e06f84870906 0xd4406a807b02c9 0xeb406e805100ba 0x37c243838b025a)) (q (w 0x76e0ed846e81bb 0xc94287833d0861 0x120c14d83f30912 0x37c2438323090a) (w 0x11ea06fc1db08ea 0x121406f832584fa 0x17429440df8646 0x146e1f98488867b))) (q (q (w 0x11bc06f844f01ba 0x76c23a8323090a 0x1ec039835081bb 0x76e1f9847481bf) (w 0x3bc07681410182 0xd4406a802d02be 0x1214241805100ba 0x12241a980dd0646)) (q (w 0x16842434523875a 0x148c1f983ef08ea 0xeb42448323090a 0x37c02e85148a47) (w 0x145609683530a46 0x3cc291c3f508e9 0x5140768487019e 0x17405e8031067a)))) (q (q (q (w 0x121406e848301be 0x40422140df8646 0x2f4018814501e2 0x148c243433d8906) (w 0x5141c5844381e6 0x37c1ff84830296 0xc8c2428515025a 0x15dc1ac80488a47)) (q (w 0x153c07e81b50306 0xcf41a885230176 0x59c1ff80dd0906 0x4b406f816501aa) (w 0x1741a8433d8a2a 0x35419e852380a2 0x4b428a80df02ca 0x3f40f4854481bf))) (q (q (w 0x120c0a180bb017e 0xe2c1f88486867b 0x5fc2448475028e 0x72609681c9036a) (w 0x15e428ac3ef0911 0xe2c24383f508ea 0x110a2a2c323090a 0x3f42a281470352)) (q (w 0x120c022833d0392 0x59406b816707fe 0x1161918485025a 0x3f40808545061d) (w 0x2f400980f10392 0x59c06a804506a2 0x4b4241816507fe 0x4c076404581ba)))))) (q (q (q (q (q (w 0x146c23a41a9817a 0x50405d80c1034e 0x7c07680ef0286 0x120c0ad81a906a2) (w 0x10c06e8323090a 0x50e1fa84868183 0xc920e4c12708e9 0x94187c3510a26)) (q (w 0x11402180c102c2 0x113c1918485025a 0xfcc0e4404581be 0x6a41a8801f01de) (w 0x122406e804302ba 0xc8c2428045075a 0x2ec093803c8183 0x14b201ec4830282))) (q (q (w 0xf40a380f30376 0x1141a9812d0906 0xeb424481db0182 0xf61918485008a) (w 0x11619183f30909 0xd44060c5290285 0x12240e78081010a 0xc8c242812d008a)) (q (w 0x66c0a14045807a 0x20619184850906 0x61c06a80470119 0x153c0d380fd02c2) (w 0x5240a283550176 0xf409684830102 0xfcc24483ad04be 0x37c1918485008a)))) (q (q (q (w 0xfcc24483ad0b5e 0x1161918485025a 0x4341a880bd01d5 0x33c1ff81610106) (w 0x4b41d9808901ba 0x113c041830e8103 0x4b41d9808901be 0xc8c242804508fa)) (q (w 0xc8c0608484810b 0xe2c0a1408d807a 0x1240c180fd020a 0x59c04683510496) (w 0xecc0448081010a 0x4b4241804508fa 0x11601e8323090a 0x59c0b080470a4d))) (q (q (w 0x2ec07e81b5030e 0x5141a98355017a 0x4b424180f30292 0x11e0228475007a) (w 0x11c067856f0a29 0x11423a85a1090e 0xc8c242812d007a 0x1c1a8403d88de)) (q (w 0x1212022c4b9001a 0xc7c28b4047877a 0x20620284848093 0x2161c5829b067d) (w 0x120405f83190151 0xe2c17d82f908fe 0x165a046c47905ea 0x11e2054c3ab056a))))) (q (q (q (q (w 0x204042847b04f2 0xb9c23c40818716 0xdec297408585ea 0xca423f847908f6) (w 0xbd41c583070606 0x1204042842d0852 0x11f420b83bd0746 0xdbc0a540858102)) (q (w 0x37603580988183 0x3740168523012d 0xb5426840dd80d6 0xdbc0f5831307f2) (w 0xa6c2c181d304ba 0x10a4137847b00c2 0x2d405981570822 0xe7c1c580b70162))) (q (q (w 0x214242803d08e6 0x20423e846f01ba 0x5c412984748103 0xf4239846f0102) (w 0x121201ec085090a 0x11bc01e8085011a 0x2c0068350807b 0x9fc23c4081800e)) (q (w 0x11ba042c03d089e 0xbd41de408d8a3a 0x11e413a847c81bb 0x113c0428485080a) (w 0x7d201ec38b007a 0xc1c23740858442 0xef2082c3b901bf 0x121c28f80df81be)))) (q (q (q (w 0x141c2b04141807a 0x4600880ab01e6 0x121c24183ef0912 0x11d406f8485007a) (w 0x63c230403d8282 0x2d4025805b027e 0xf423883790162 0xbd41db80468157)) (q (w 0xb5c181847e808f 0x16dc0f58047077a 0x11c41bc80b70162 0x10240558429007a) (w 0x12240df853a808f 0x11bc23a80ab87de 0x12140b6817708e6 0xaa411d847b008e))) (q (q (w 0x2dc01e847106f2 0x1ec04a4047816a 0x6240468474812b 0x2c4023818d0272) (w 0xf423883790812 0xe0c0824047816a 0x5d40c6408d874e 0x121205bc03d08e2)) (q (w 0x113c23d808d04ee 0xe8c082408d808e 0x4fe23c82e70902 0x90413b84850706) (w 0x5ac0368157082a 0x2d4059803d08e2 0x34c1fe850a80db 0x120423f8489024e))))))) (q (q (q (q (q (q (w 0x121417c82fb07de 0x11e4237848301ba 0x11d4046847300da 0x11ec023844f016e) (w 0x5dc0c640478812 0x412036c03d08e2 0xf0424483830742 0x2d41e78138811b)) (q (w 0xf423883790162 0x11ca05bc409008e 0x2dc0b6846f0156 0x1b423a803d08e2) (w 0x11ec023808d090a 0x9cc23c40478812 0x11c216813e80db 0x11ec03684850706))) (q (q (w 0x11e036848501ba 0x1b606f826f0909 0x120c1eb4047808e 0x11d40b68473011b) (w 0x2ae01e847102ee 0x87415d82b10101 0x120c14d82cb058a 0x1b423d8047090e)) (q (w 0x2cc0ab806f08d2 0x8ac2c140b3816a 0x12c0c483890536 0x1044204813d0272) (w 0x11ec05880b50166 0xdcc023848700da 0xf423880df090a 0xb1411382ca807b)))) (q (q (q (w 0xabc24180448163 0x10c42cb822f063e 0x7042878109034e 0xa6c1c48483075a) (w 0x121c04684750a36 0x1214036847b008e 0x2ac01e847301be 0x11c24380df090a)) (q (w 0x121417f81c2807b 0x12041cc8489072a 0xf601e8393073a 0x1161ac835b0429) (w 0x26a023c2b50589 0x120c040406d8062 0xc7c11a834c8103 0x2ae11c82c8811b))) (q (q (w 0x108c14f82950101 0x2ce01e847d058a 0x20405ac29f02e5 0x121c05982b3055a) (w 0x1092059c03d08fa 0x802059c0b301be 0x127c18a83e5065a 0x108c11a80810792)) (q (w 0x12241d582b50592 0xf601e847d0166 0xa2a040c21b0439 0xe442cd40b3870e) (w 0x2261d98088816f 0x1322069c2970415 0xe4400240dd8786 0x37e108841a800b))))) (q (q (q (q (w 0xbca031c39100c5 0x12082c2f106be 0xac1fc4005848e 0xeec1b0836307da) (w 0xb740fb402b80c2 0x13da09cc181003a 0xb9209ec395073a 0xad4055413f83f2)) (q (w 0x1f403a84768157 0x2400180688283 0x1d402880968287 0x1540948004828f) (w 0xf601e8204800b 0x4a60278057099d 0x56077801501d5 0x52624b827b0929))) (q (q (w 0x55e13f827b09cd 0x5760fe820104c9 0x442061c05d0185 0x1382088c37d0316) (w 0x59e26984d704f2 0xf7a0b5c27909b1 0x49c25041718762 0x5de1f784fa82eb)) (q (w 0x5920c0c2fd05dd 0x10c04d418380fe 0x17c04d41878132 0x96012855c80bf) (w 0xc2c188838907a9 0x6a612183be831b 0xa6c1c482430171 0x70e29982668383)))) (q (q (q (w 0x13e20e4c3f309f1 0x9cc26c41cf877a 0xc441d5841283b7 0x9cc27641eb861a) (w 0x13f40fac4d903d6 0x73c0ba84c107e6 0x7f618384a0839f 0x7d60e781f509f2)) (q (w 0x13f40e481fd039d 0x5d60ba84c103ea 0x8020e4c1eb09d9 0xc341a341cf8052) (w 0x128418381750616 0x63614d818c82eb 0x13940ba816b09f1 0x5d427c8177031a))) (q (q (w 0x5d40ed84f882d7 0x5ae0b584fd0392 0x58c0da81bb01f9 0xfbc262416382d6) (w 0xb3c217417587e6 0x69a0bbc2fd065a 0xcb40c0418d82d6 0x7720c0c3a9059e)) (q (w 0x141a0d3c16b0aae 0x5ac07e41bb82d6 0x6de0b581b681fb 0x3ca0c9c16b0325) (w 0x5ac0ca40f382d6 0x7260b58426832b 0xea0edc16b0ac5 0x5ac295403b82d6)))))) (q (q (q (q (q (w 0x7d60b5858083d7 0x66a0fec16b0b09 0x5ac003419b82d6 0x8160b58592800f) (w 0x2a08dc16b0235 0x5ac006400b82d6 0x82e0b584b8801b 0x16620e5c16b0395)) (q (w 0x5ac031421182d6 0x4960b5812480c7 0xf5a008c16b0021 0x5ac222421582d6) (w 0x8ae0b5842a843b 0x12a20b5c16b0a8d 0x34220422f800e 0x65608b81948483))) (q (q (w 0x77c0f0819d0375 0x3cc0dd81dc848f 0x91e1238117023e 0x77c0f081a10375) (w 0x34005822e8343 0x78408f81ba84cb 0x63420c411f83ba 0x3421b427b875a)) (q (w 0x8ac0ef428b800e 0x47c0d181970376 0x7740da822a823f 0x4bc0e8419783c2) (w 0x2c12041a386c6 0x3421c41b5800e 0x10fa0ddc00b000e 0x48407e41d187ea)))) (q (q (q (w 0x2fc2a1422b8232 0x8b41f24241871e 0xa2e005828a852f 0x31a154c3ef0961) (w 0xb3e07480ef060a 0x6560cb819503b5 0x3ca072c0e50135 0x133a0cbc12d0a0a)) (q (w 0x10f20edc07100ee 0xb422042d58806 0x64c0a242d78062 0x6c042419380b2) (w 0xd8c0a582e105be 0x9b426d401b86be 0xd3a16ec26f010b 0x99216fc2af0572))) (q (q (w 0x36a170c295053e 0xfc427f40db8216 0xb9e1f8850085cb 0xbc614a829f069d) (w 0x4fa179c32101f9 0xe1c0dc413f873a 0xbd619c82ee8373 0x932059c0b30249)) (q (w 0x5ac17a424d82da 0xd1217ac3a901fa 0x4ac08842f9866a 0x30e09680c28223) (w 0x72a126c3730499 0xe0c01541cb8582 0x70e1d981c28057 0x6a0d1c12d0345))))) (q (q (q (q (w 0x3140fb401b86a6 0x95411083bd05b6 0xd7414d83d506c2 0xbca160c37f0aa2) (w 0xb6e1ec83db078e 0xabc105800d045d 0xc6c0ac420b8572 0xbd20acc26f010a)) (q (w 0x125a07cc22b01f2 0x6412b422b82b2 0x10608d80408033 0x46e14a829f0839) (w 0x3ac00a8107018d 0x31e08680fc802b 0x15fa083c21903ed 0x340f1410d84ee))) (q (q (w 0x7c60f981f10016 0x340f381e3077d 0x34c11a800b000e 0x7ce14d82cb0162) (w 0x1252117c1f7077d 0xac1de42f38636 0xd1c18c80148057 0x75200ac30102d6)) (q (w 0xbaa0b5c0f501ee 0x88412b41d586ca 0xbae15780d88443 0x115216dc1fd05b5) (w 0xb1a13bc27704e6 0x9cc25d42c7846a 0xe2405c822e85eb 0x10c03340b98536)))) (q (q (q (w 0x8ae0f9822a8087 0x8be11882bb0591 0x7cc12f816709cd 0xc6c11542bb82b2) (w 0xa40ff422b8576 0x98a15dc2ed05de 0xddc13342ed8486 0xbfe197858885f7)) (q (w 0xf42183c35904c5 0x134148813b0a7e 0x159a185c18f06f2 0xa54162430d821e) (w 0xc460138200861f 0xc4e13e827908a9 0x13bc18cc31b0931 0xc8e11584e08643))) (q (q (w 0x9f4192c15709b5 0x8b41a44329849e 0xce61d9850c866b 0xcf62d381590839) (w 0xcfe03480350135 0x1a1a3c3ab0a81 0x1f403a833f0846 0xa54151829f05b2)) (q (w 0xa5414f828a8547 0x9e411a81ba85b3 0xb2c18484a30162 0x125c0ddc2c5055a) (w 0x8cc16c42a38546 0xb24159828a8467 0xa8a16cc295053e 0xb640dd824f0466))))))))) (q (q (q (q (q (q (q (q (w 0x78c0d441bb8376 0x6ec0f984968467 0x8140cf80b28377 0x40e08181ba8167) (w 0x24c10080a30019 0xb3c00a814300d2 0x3ec07a825303e6 0x77c089853d061a)) (q (w 0x9aa00ac103022e 0x2d400a409386a6 0x134204824c802b 0x4ac0aa843b0822) (w 0x12a41cd816d02de 0x12d426781e7001e 0xbc03580750282 0xc2410a8015012e))) (q (q (w 0x62429e811f04a6 0x45c0ef81af03c2 0x112c036400f8206 0x40c08b830d001e) (w 0x56156830e801f 0x40c00781fd0a39 0x1ae1a98306801f 0x48a007c423001d)) (q (w 0x14941ea40a386ba 0x10ba049c0a30126 0x602051c33703f6 0x12b2014c1770052) (w 0x89410040fb8456 0x45e15a82c88207 0xfea08fc29d04ad 0x99c131808b0206)))) (q (q (q (w 0x48e10d82c48117 0xab40a0c2930589 0x8b40df83ea8287 0xad41d582010116) (w 0x55603c85308117 0x5b60ee81eb03c1 0x6262548247086d 0x10ba0ddc2ad004d)) (q (w 0xd941e483cb01f2 0x3e606c832d0602 0xbfa01bc061006d 0x4e412d41dd83f6) (w 0x6600e80188273 0x131a00ec29902e5 0xab41a041eb8a06 0x47e02d811e83fb))) (q (q (w 0x12920aec2b702b9 0x5c2c642058636 0x47c017809b04b2 0x86c1324017853a) (w 0x122a10ac283044e 0x44c07e42278636 0xe0018066849b 0x108c170817304c9)) (q (w 0x8d41324067802a 0x42412641738462 0x9360bf834d0696 0x21e0de808705f5) (w 0x7720dec227095d 0xc5410041dd875e 0xe340fb4253893e 0x7de12b82590432))))) (q (q (q (q (w 0x7fa033c06701f5 0x12ca07dc1770052 0xa4c0b9421987de 0xa1c06c821884af) (w 0x19c258821502e6 0xa140dd8102842b 0x12cc0b983ab093e 0x85403384b107de)) (q (w 0x5ce28483dc8207 0x12b413782570955 0x5ca081c1bd0206 0xd1a0b9c229044a) (w 0x7720ddc331057e 0x40c16241bd85fa 0x20c0b241038592 0xa041c3b3026a))) (q (q (w 0x44c2a040038012 0x44e1e183e9043a 0x46c18782c70839 0x8ac27081bb056a) (w 0xfd41f984e909d6 0x5fc08080c68237 0x4060ab8456818f 0x2720eec3ef09d5)) (q (w 0x9241e2409d871e 0x9dc13f84d6842b 0x116210cc10d09de 0x13ba10ec45702b2) (w 0xa2a114c4e702b2 0x123a124c2930532 0x804134425781f2 0x5c604483b302e2)))) (q (q (q (w 0x8061498299069d 0x5ca10cc0910431 0x31c1264173857e 0x22e0458202849b) (w 0x722101c3c905d5 0x42c17741c98a72 0x42e1d48365087a 0x12d212cc2a90965)) (q (w 0x79e0f281e70672 0x130c25e826f097d 0xeac15a802684cb 0x99e1818190804f) (w 0x10d404c802302b9 0x13c2011c07902aa 0x50203cc4e904de 0xc4403541418562))) (q (q (w 0x140a3807882bb 0x9bc27f407985ae 0x1d42204269840a 0xa4c28c426b80fa) (w 0x1e404d4283848a 0x18410284ff094a 0x26c0a382d680f3 0x1e4274826909e2)) (q (w 0x9ac16b8098840b 0x13c4102805d00a2 0x129403c84e904d2 0x74105810280f3) (w 0x82e1c08266840b 0x40a0aec35902b9 0x12ac13784ad056a 0x40e11384af040a)))))) (q (q (q (q (q (w 0x12bc081806704b1 0x49c0594067844e 0x2c411a85a68167 0xae414041038596) (w 0x169c1f784f3040b 0x40c14d829909e2 0xfbc06984f08207 0x914065828d09e6)) (q (w 0x32e0b381030526 0xb12008c01100cd 0x3cc03340d3855e 0x62c0ec813a81e7) (w 0x19a081c04d0256 0xae42d3418b833e 0x37403341d9855e 0x67c05981e081bb))) (q (q (w 0x67e14e82c48167 0xb42113c2b504f5 0x9bc27542458446 0x99e1f7825989e6) (w 0x57a01dc03b00cd 0x117a0afc021003e 0x8ac065426980f2 0xcbc0fd810484d7)) (q (w 0x7ee08482d0820b 0x19a13dc3850775 0x640604185830a 0x53200cc0b700ca) (w 0xf9428483690272 0x1ac14b815c816f 0x1124035c2b506aa 0x133417940c18742)))) (q (q (q (w 0x30429b41398742 0x8bc14540c18272 0x4e62358141003a 0x16ac0c7804b0841) (w 0x1144015858b00ce 0x2c414e846304ea 0x15441b083830002 0x30425382f30366)) (q (w 0x100424685950932 0x71424d83750272 0x952015c2c1094a 0x92416580c5020e) (w 0x15441b083830056 0x12e0a4802b838a 0x5f4223803d07c1 0xc5c092823d080e))) (q (q (w 0xc2c1a4817b0276 0x118c19d804d031e 0xb2c11182a1014a 0x4ac1458217046a) (w 0x123415382ad0366 0x1294022815d0782 0xc24202842300ce 0x9b424c83a50aa6)) (q (w 0x4248804b08a2 0xb3406084a7072e 0x126c1bd8449093a 0xbcc0158497038a) (w 0xadc211815c8003 0x71c22483a5080a 0x125c179800108d6 0x7c412a40018056))))) (q (q (q (q (w 0xd541b3825a8057 0xb2c15c8248807b 0x34c14540458592 0x7402282310492) (w 0x9e424a4045894e 0x11400084a3092e 0x108c05a828a808b 0x129c03585368097)) (q (w 0xe9418484a507e2 0x1ae000848f0892 0x12941f880c1094d 0x424784990456) (w 0x8d429a400180d6 0xad40dd828b00d7 0xfcc25284a7002a 0x29600084a307ea))) (q (q (w 0xfbc25280150095 0x128c052848f008a 0x114247404b8002 0x1262022c3f507de) (w 0x114252822b0096 0xf9a000c0010946 0x19a022c3330556 0xaf4129404b80b2)) (q (w 0x4c40334059841e 0x2d60b98116814b 0x19a05dc0bb00cd 0x67403340c18296) (w 0x1860308066818b 0x19a083c14d00cd 0x4dc0344125828a 0x146028806680d3)))) (q (q (q (w 0x19a02ac05500cd 0x194033405d80ba 0x4c61c5806680cb 0x19a09cc39100cd) (w 0x2f4033413b871e 0x4b60968066817b 0x19a0a2c1370359 0x664033412f825e)) (q (w 0x2fe05f80668293 0x19a0a5c54300cd 0xdb4033414d8336 0x5ee0e5806682e7) (w 0x19a031c06300cd 0x102c033417d87f2 0x51e0a38066831f 0x19a002c00500cd))) (q (q (w 0x69c03340c38186 0x66e0d180668333 0x19a0cbc19700cd 0x91c033419d8482) (w 0x53e0a780668347 0x19a0c9c19300cd 0x4dc021401b8036 0xde01b80668087)) (q (w 0x19a0d3c55300cd 0x4dc001409d813a 0x4de14180668007 0x19a03cc07900cd) (w 0x2cc03341ad84d2 0x6ce13d80668167 0x19a00cc01900cd 0x11242714067816e))))))) (q (q (q (q (q (q (w 0x4bc1b840b789ce 0xc6c00041c78796 0x4bc0a481068397 0x90c1c6802a820f) (w 0x52611984408057 0xf92107c3ef08ed 0x85e1d583c9057a 0x27c0e081ed0351)) (q (w 0xa64149859c813f 0xd4c1b180c083db 0x8dc01c80408447 0xfc0b8834f006a) (w 0x92c0fe809902f2 0x4d40b180f701ea 0x29c03f83b3099e 0x1a404a84a2806b))) (q (q (w 0x26004824f0142 0x2423381950945 0x1fc21a4009806a 0x56425b84ef0012) (w 0xad409181168013 0x108c17882ca806b 0xfe11181b28073 0x7aa020c0cb0641)) (q (w 0xbe40a6406982ea 0x28611584ee812b 0x32a053c35302b9 0x56419080f582b2) (w 0x2c614d80b081ef 0x2c422a827908ad 0x48e007826a822f 0xc2422e4117822e)))) (q (q (q (w 0x4d608b80b1043a 0x3c0aec22b0641 0xc6208bc117026a 0x4d605882290456) (w 0x2c409a83090649 0x9fc08b4135822e 0x9f426a4163826a 0x2c408b813502c6)) (q (w 0x45e156834e8163 0x574007832508b9 0xd241748092826b 0x10c040831f011a) (w 0x69408e834f0006 0x27c16d801502de 0x4d41c481c10486 0x57400780b105e2))) (q (q (w 0x402001c15d0612 0x1352040c3b504f2 0xc040c0810626 0xe0f980030246) (w 0x3dc0a780610645 0x2ca046c003001e 0xca422e40038006 0x27e05e81248127)) (q (w 0x2058c3050001 0x35c00040b3833a 0xad407c800081af 0x3e6180800081ef) (w 0x205ec0bd0001 0x27c00040f181e2 0x1b60368000813f 0xfbc03c410180ba))))) (q (q (q (q (w 0x69c267800f023b 0x51c0c44123828e 0x4d40918476826b 0x2ec0004123828e) (w 0x10408081228177 0xb601680008203 0x2fc00041238132 0x4d603e8122817f)) (q (w 0x302080c0410202 0x133a028c051014a 0x203ec07500fa 0x97c13340a581d2) (w 0x404074c25f0452 0x1e40cc8185006e 0x4940b6812f029e 0x5760ee84e6829f))) (q (q (w 0xfa0b1c2dd0201 0x57201fc3bd01ca 0x3840fa808f000a 0x3ca070c0c504be) (w 0x1407440e58512 0x1e4080825f011e 0x39c0ef81b70316 0x26c04b80e101ca)) (q (w 0x1e40628101005e 0x401f81630316 0x1600081a3029e 0x12017c1970001) (w 0x23408e40058076 0xec00882588077 0x404002806104be 0x72c16e85208077)))) (q (q (q (w 0x1601d80050202 0x5a01dc53b0001 0x3b4000401780b6 0x28c1b280d8807f) (w 0x2240004079857e 0x3540004089825a 0x34c0a0816a811b 0x8ac220408f8526)) (q (w 0x28c0a484928147 0x28c13c843a8147 0xc241a740c58872 0x84c051833d018a) (w 0x28e10682090882 0x162062c2b503b1 0x4e400c40598756 0x34e0b481108033))) (q (q (w 0x25206ac1690205 0x484000409587a6 0x396093800081c3 0x2073c1190001) (w 0xc400040e381c6 0x33e06780008063 0x2068c0d10001 0x3bc00040e981d6)) (q (w 0x19e09c80668003 0x28a075c3ef0145 0x5fc0a240ed87ea 0x47c0f081df01df) (w 0x28c07281d08203 0x3141d582ec8207 0x79c0aa815102d6 0x4040ef82730926)))))) (q (q (q (q (q (w 0x10e408180ed087e 0xf340f181e50412 0x140e840c58146 0x10e2062c0a3018a) (w 0x31421d810184f2 0x40e0e584ce818b 0x40408140c5818a 0x4042ca843a8203)) (q (w 0x44407684ce8223 0x44407584ce81db 0x67c021803c81d7 0x11dc15a851101b2) (w 0x90c06281e301d6 0xbb201ec1010876 0x90c1d582b50116 0x3b421f803d041e))) (q (q (w 0x28c06281010876 0x10e201ec111099e 0x124c062845304ea 0x4423b403d807a) (w 0x28c1fa83ef087e 0x60a021c103007a 0x384078408b8766 0x38407380fc8147)) (q (w 0x3ae1598116818b 0x17a076c053012d 0x1ec02141018062 0x3b203dc1870132) (w 0xb4021407380e6 0x14e029804281db 0x1c603b80710085 0x22c00081330189)))) (q (q (q (w 0x17e02f807a8003 0xfa03bc05d013d 0x63a03dc0f101b6 0x89419a408b817e) (w 0x53410d8044813f 0xf0c18f804907aa 0x2ec07840458262 0x86068802101fa)) (q (w 0x1c005800d0085 0x34614f82950093 0x36406880a70225 0xad41e183ab0376) (w 0x137a053c22b0196 0xfcc05384eb04f2 0xb2c11a859c814f 0x32c00780150846))) (q (q (w 0xd22053c0a70456 0x29c04040db818a 0x32c21180d0814f 0x6e2053c0a70456) (w 0x2c405f809503aa 0x27e04f8262812b 0x2e207ec2790975 0x90c07f81f1003a)) (q (w 0x29c00a81a90536 0xd32053c22b0196 0x2e6058831d01c2 0xfd408d827909b9) (w 0x3f425e40e1814e 0x9c19540fd81c2 0x2d4081c3ab056a 0x29c03481118486))))) (q (q (q (q (w 0x9cc065411381fa 0xfd426e8113022f 0xbd40654119814e 0x6d2089c1190226) (w 0x46617e81bd08ca 0x7fc112810f05a9 0xa40bb81810232 0xfac06c820305fa)) (q (w 0xa641634029865a 0xfd40708203036a 0x43e05380690226 0xa408780f901bd) (w 0x29c034811307ea 0xd5c1b582548053 0xcb4087c2bb0392 0xa6415a80fb0752))) (q (q (w 0xae40da823501c2 0x44c10183f50052 0x44c07c80a700d2 0x38617e84648053) (w 0xcb42d184030215 0x44c12b80688217 0x43a08cc029014e 0x3ec1d4832d01f2)) (q (w 0x8d415a80fd03da 0xa408c82b90b3a 0x29c03481130406 0x4e00980328053) (w 0x1c006800b0079 0xd405a8059000f 0x202006c1670017 0x36014800d000a)))) (q (q (q (w 0x81400340338222 0x740bf8145011e 0x140d081e103be 0x3413b800781ca) (w 0xcc06580a70052 0x8601080e8801b 0x1534019c2310091 0x80c07c80e50b46)) (q (w 0x36014800d065a 0xa400681bf0075 0x29c2b984ea801b 0x137c1f784dc8053) (w 0xa201ac00d014e 0x3601a800d04f2 0xab4014c01d0091 0xa4c024403b8566))) (q (q (w 0xb2400e82c50462 0xec08b4069801a 0x3601a800d00d2 0xa621181430051) (w 0xd601680310079 0xd9c11f85b504c5 0xee1d583e907d6 0x8407880310085)) (q (w 0x12c0c9810701ce 0x2fc09d80510162 0xf605d80a28043 0x12e0ad80c70149) (w 0x122034c07f0385 0x1e6196821700f2 0x6ec02282170091 0x3e42a6807880ff)))))))) (q (q (q (q (q (q (w 0x1a203cc0e5065a 0x3840244069856a 0x332040c32d0406 0x20c01a408f8162) (w 0x607c80d70002 0x24c0e5802909cd 0x3aa049c1cb0107 0xe601c82c5046a)) (q (w 0x13fc16282b505cd 0x28e0e5828f0072 0x1ac00a80ff0091 0xab4159802a802b) (w 0x1ae01481568057 0x26c04b80750069 0x40402940a58126 0x48a053c13500a7))) (q (q (w 0x119c02b812900fa 0x29405384e70522 0x130c049800f09fe 0x13d202bc1cb0146) (w 0xadc043408f811e 0x1ac26d40878766 0xa6c015801480d7 0x7840b580ee802b)) (q (w 0x3c07281df0046 0x20c005800f8846 0x24236400b8986 0x260418151010e) (w 0x240058079001d 0x20c261802909ce 0x2e14d80388013 0x3e01c842305e1)))) (q (q (q (w 0x94408a81ef011d 0x2bc11a823b01aa 0x11341528103035e 0x16402382810076) (w 0xfc428082b50156 0x103420f800f09fe 0x139c1be804d01a6 0x136c23380570052)) (q (w 0xa040e740238012 0x140415a84cb00d2 0x2400784ff07e2 0x8e0418023096e) (w 0x1404004800b05c9 0xe2005c02301ee 0x32427f810505e2 0x101c207815307e2))) (q (q (w 0x5a400584e701a6 0x3dc25b85010256 0x20c011800101f2 0xd2000c4670012) (w 0x2604c8097009e 0x1d403e80350361 0x72c04180010012 0x408684ee8003)) (q (w 0x14c04b400988ba 0x2e08081db0246 0x5c1ac81f70595 0x5e14e810100b6) (w 0x2c011c26d09cd 0x136c00084ef02d6 0xc0ef817f028a 0x130c00480e503c2))))) (q (q (q (q (w 0x2c00380228017 0x136c001800109de 0x139a001c4c30012 0xc00b800785ba) (w 0xe004800109de 0xb2416282310401 0xfc4280801d05be 0x4277822b09fe)) (q (w 0x427780070006 0x2e004805f0007 0xc00580730069 0x427780070012) (w 0xe14d82288003 0x2610f83650371 0x600681cb0001 0xca005c0cf02c1))) (q (q (w 0xacc04f401d846a 0x362011c04903f6 0x20411882b90216 0x3410584fe8057) (w 0x2c40044015802a 0x282004c001017e 0x72c00684ff002a 0x8404e81aa802b)) (q (w 0x1172010c0010162 0x4bc0104033801a 0x541e6800502fa 0x18405f8173024a) (w 0x13ba00ac0330002 0x54086800d0052 0x8601582e6802b 0x3a401f80c702bd)))) (q (q (q (w 0x52014c0b1011a 0xc403d4015838a 0x34273402b8086 0xe600a81c5006b) (w 0x2406882310129 0x406040098002 0x11e00080548077 0x192026c00100b9)) (q (w 0x4098404f8002 0x156000813880a7 0x4b202bc0010275 0x4097405b8002) (w 0x17e000814a80bb 0x372032c00101e5 0x40bd40698002 0x18e000806280e7))) (q (q (w 0x51a008c0010021 0x406140758002 0x1ee000819a80f3 0xda00dc0010035) (w 0x40d640378002 0x20e00081368103 0x182033c00100cd 0x400c40618002)) (q (w 0x21e00081c68033 0x12047c001017d 0x405e40058002 0x25600080ba8127) (w 0x112028c00100a1 0x405940458002 0x22e000808a813b 0xf203bc00100ed)))))) (q (q (q (q (q (w 0x4044403d8002 0xbe000802e8113 0x202000c00100fd 0x9401f407f8012) (w 0x15c028802b005a 0x9605882e3011e 0x2c402b81910065 0x6c056402b804a)) (q (w 0xac22c826f08ba 0x5404780b1004a 0xbf4010401b8072 0x6c27b807f038a) (w 0x714261800d038a 0xca010c005001a 0x6c010845b0892 0x2400684fe8037))) (q (q (w 0x82c19440098416 0x6c00a800d09ce 0x71410c40218416 0x117200dc01b0042) (w 0x72c11440218396 0xae00684c2804b 0x54004800d0049 0x1e402880428013)) (q (w 0x9600d808f00ae 0x82c00d80890066 0x11740148024805b 0x71400d809d011e) (w 0x9601c802d01ea 0x2e401e82390025 0x2c41f88501044e 0x6c04580890416)))) (q (q (q (w 0x3401280910012 0x9c41a184ee8013 0xe400680090036 0x33c0744009804a) (w 0xaa009c0e500ca 0x2741d9802f0416 0x992012c0090036 0x5405881c50026)) (q (w 0x2400d809d011e 0x13c0214009804a 0x24c01d4013808e 0x20200ac055009e) (w 0xdbc2d5401b87e2 0xa600684f4804b 0x25c04d803100e1 0x26421a80ec8057))) (q (q (w 0x204184800e805b 0x3e006832107e2 0x8400281cb0985 0x34035800f001a) (w 0xaa007c0410396 0x64169402180c2 0x18400181d304ba 0x130c12f801b0012)) (q (w 0x34003845d000a 0x72c007810d001e 0x1f4026806c8007 0xa2002c075005a) (w 0x1dc012400f8012 0x85200cc009006e 0x1141f1804900f6 0x14c00080a90376))))) (q (q (q (q (w 0xb8c0f481d70756 0xc27784ff0a02 0x13fc28080730012 0x8ac001800d09de) (w 0x13ba000c00d09fe 0x16006845d000a 0x31406f802300cd 0xad4176822d040e)) (q (w 0x90c01380130756 0x21c08180590012 0xb8c0f480550486 0x13bc1d58001079a) (w 0x24001800d0a02 0x1400684db02ae 0x4241228220800b 0x98200dc00903f6))) (q (q (w 0xb0c11d83f7054e 0x4fc10082110866 0xb8c09e83270662 0x7e400e850100aa) (w 0x8e001800909b6 0x36c071805d0075 0x6c01183450692 0x7426d801905ee)) (q (w 0x20c010846d00de 0xf34166805500c2 0x3c002845d096e 0x140038001001a) (w 0x6002810d001a 0x1e02180690a95 0xeb402d81cd0015 0x15400980068017)))) (q (q (q (w 0x12c02f4007875a 0x58400f818d012a 0x18c003808d02ca 0xeb402d8055002a) (w 0x56400240078016 0x342808007006a 0x75c17181e90002 0x13da000c0090006)) (q (w 0x13bc280800101ee 0x62002c003001a 0xcb400e83e7049a 0x18402a83a901f2) (w 0x5c03080690106 0x13dc28081d708ba 0x434001800d0002 0x21405b4007800a))) (w 0x3400280070002 0x3428040018396 0x4426140038006 0x72c0018001001a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2722678 : (runProg 5 (evenMask 217) (s2722678,get4 s2722678 0) p2722678).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h44 h64 h80 h81 h92 h100 h112 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722678 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1814 u100 100),Z3467,(R (R u1 Z18 1) u5 5)⟩,⟨Z550,Z2299,Z4003,Z550⟩,⟨(R u85 Z1104 85),(R u120 Z2680 120),Z4166,(R u85 Z1104 85)⟩,⟨(R u85 Z1478 85),(R u121 Z2974 121),(R u85 Z1478 85),(R u85 Z1478 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u101 Z1937 101),Z3722,(R u65 Z117 65)⟩,⟨Z671,(R u112 Z2370 112),(R Z4029 u20 20),Z671⟩,⟨(R u120 Z1221 120),(R u120 Z2794 120),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1540,(R u121 Z3026 121),Z1540,Z1540⟩⟩,⟨⟨(R Z403 u80 80),(R u57 Z2076 57),Z3875,(R Z403 u80 80)⟩,⟨Z927,Z2427,Z4074,Z927⟩,⟨Z1331,(R u120 Z2897 120),Z1331,Z1331⟩,⟨Z1587,(R u57 Z3106 57),Z1587,Z1587⟩⟩,⟨⟨Z501,Z2196,Z3941,Z501⟩,⟨Z1027,Z2591,Z4114,Z1027⟩,⟨(R Z1389 u92 92),(R u121 Z2937 121),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R (R Z1658 u80 80) u92 92) u128 128),Z3237,(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R (R Z1658 u80 80) u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u101 Z1890 101),Z3564,(R u65 Z25 65)⟩,⟨Z558,(R u101 Z2311 101),Z4015,Z558⟩,⟨(R u85 Z1111 85),(R u37 (R u21 Z2716 21) 37),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1500,(R u121 Z2978 121),Z1500,Z1500⟩⟩,⟨⟨(R u65 Z130 65),(R u101 Z1987 101),Z3776,(R u65 Z130 65)⟩,⟨Z747,Z2395,Z4037,Z747⟩,⟨(R u120 Z1228 120),Z2823,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1544,(R u121 Z3036 121),Z1544,Z1544⟩⟩,⟨⟨Z455,(R u121 Z2102 121),Z3881,Z455⟩,⟨Z936,(R (R u112 (R (R Z2486 u80 80) u108 108) 112) u128 128),(R Z4080 u100 100),Z936⟩,⟨(R Z1337 u92 92),(R (R u120 Z2909 120) u128 128),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z1592,(R u121 Z3143 121),Z1592,Z1592⟩⟩,⟨⟨Z510,(R Z2220 u108 108),Z3961,Z510⟩,⟨(R Z1036 u92 92),Z2626,Z4122,(R Z1036 u92 92)⟩,⟨Z1395,(R u121 Z2941 121),Z1395,Z1395⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z3260 u128 128),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨Z35,(R u101 Z1896 101),Z3574,Z35⟩,⟨Z565,Z2348,(R Z4020 u20 20),Z565⟩,⟨(R u85 Z1168 85),(R u101 (R u85 Z2746 85) 101),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1520,(R u121 Z2982 121),Z1520,Z1520⟩⟩,⟨⟨Z181,(R u120 (R u112 Z2045 112) 120),Z3789,Z181⟩,⟨(R u21 (R u1 Z836 1) 21),(R u112 Z2412 112),Z4048,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u121 Z1271 121),(R u120 Z2840 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1560,(R u121 Z3040 121),Z1560,Z1560⟩⟩,⟨⟨Z488,Z2142,(R Z3922 u20 20),Z488⟩,⟨Z968,(R Z2537 u81 81),Z4100,Z968⟩,⟨Z1341,(R u57 Z2929 57),Z1341,Z1341⟩,⟨Z1600,Z3183,Z1600,Z1600⟩⟩,⟨⟨Z539,(R u44 Z2227 44),Z3983,Z539⟩,⟨(R Z1041 u92 92),Z2643,Z4131,(R Z1041 u92 92)⟩,⟨Z1401,(R u121 Z2945 121),Z1401,Z1401⟩,⟨Z1755,(R u64 Z3268 64),Z1755,Z1755⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 Z1932 101),Z3620,(R u65 Z69 65)⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R u112 Z2366 112),(R Z4024 u20 20),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u120 Z1215 120),(R u120 Z2790 120),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1532,(R u57 Z3011 57),Z1532,Z1532⟩⟩,⟨⟨Z289,(R u120 (R u112 Z2057 112) 120),Z3835,Z289⟩,⟨Z901,(R u112 Z2416 112),Z4066,Z901⟩,⟨Z1310,Z2850,Z1310,Z1310⟩,⟨Z1583,(R (R Z3100 u92 92) u128 128),Z1583,Z1583⟩⟩,⟨⟨Z497,(R Z2166 u108 108),Z3930,Z497⟩,⟨(R Z985 u81 81),Z2574,(R Z4109 u100 100),(R Z985 u81 81)⟩,⟨Z1367,(R u121 Z2933 121),Z1367,Z1367⟩,⟨Z1627,(R Z3207 u128 128),Z1627,Z1627⟩⟩,⟨⟨Z545,(R u44 Z2237 44),(R Z3993 u100 100),Z545⟩,⟨(R u85 Z1064 85),Z2655,Z4157,(R u85 Z1064 85)⟩,⟨Z1410,(R u57 Z2953 57),Z1410,Z1410⟩,⟨Z1773,Z3341,Z1773,Z1773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1815 u100 100),Z3521,(R u65 Z19 65)⟩,⟨Z554,(R u101 Z2304 101),Z4006,Z554⟩,⟨(R u85 Z1106 85),(R u120 Z2684 120),Z4167,(R u85 Z1106 85)⟩,⟨(R u85 Z1487 85),(R u121 Z2975 121),(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u101 Z1939 101),Z3733,(R u65 Z118 65)⟩,⟨Z694,(R u112 Z2371 112),(R Z4031 u20 20),Z694⟩,⟨Z1222,(R u120 Z2795 120),Z1222,Z1222⟩,⟨Z1541,(R u121 Z3027 121),Z1541,Z1541⟩⟩,⟨⟨(R u65 Z434 65),(R u121 Z2093 121),Z3876,(R u65 Z434 65)⟩,⟨Z929,(R (R u112 (R Z2482 u108 108) 112) u128 128),Z4076,Z929⟩,⟨Z1334,(R u120 Z2904 120),Z1334,Z1334⟩,⟨Z1588,(R u121 Z3132 121),Z1588,Z1588⟩⟩,⟨⟨Z504,(R Z2217 u108 108),(R Z3943 u20 20),Z504⟩,⟨Z1028,Z2594,Z4117,Z1028⟩,⟨(R Z1390 u92 92),(R u121 Z2938 121),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3257,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u101 Z1891 101),Z3566,(R u65 Z27 65)⟩,⟨Z559,(R u101 Z2317 101),(R Z4017 u20 20),Z559⟩,⟨(R u85 Z1156 85),(R u101 (R u85 Z2736 85) 101),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1512,(R u121 Z2979 121),Z1512,Z1512⟩⟩,⟨⟨Z172,(R u101 Z1995 101),Z3778,Z172⟩,⟨Z749,Z2401,Z4039,Z749⟩,⟨(R u57 Z1239 57),Z2824,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1550,(R u121 Z3037 121),Z1550,Z1550⟩⟩,⟨⟨Z459,(R u121 Z2106 121),(R Z3900 u20 20),Z459⟩,⟨Z954,(R (R u112 (R (R Z2487 u80 80) u108 108) 112) u128 128),Z4082,Z954⟩,⟨(R Z1338 u92 92),(R (R u120 Z2910 120) u128 128),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z1595,(R u121 Z3144 121),Z1595,Z1595⟩⟩,⟨⟨Z512,(R Z2221 u108 108),(R Z3963 u20 20),Z512⟩,⟨(R Z1037 u92 92),Z2630,Z4123,(R Z1037 u92 92)⟩,⟨Z1397,(R u121 Z2942 121),Z1397,Z1397⟩,⟨Z1712,(R Z3261 u128 128),Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u101 Z1898 101),Z3575,(R u65 Z63 65)⟩,⟨Z593,(R u112 Z2356 112),(R Z4021 u20 20),Z593⟩,⟨(R u85 Z1170 85),Z2753,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1527,Z2999,Z1527,Z1527⟩⟩,⟨⟨(R Z189 u100 100),(R u112 Z2046 112),Z3791,(R Z189 u100 100)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u112 Z2413 112),Z4049,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u121 Z1274 121),(R u120 Z2841 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1572,(R u121 Z3041 121),Z1572,Z1572⟩⟩,⟨⟨Z489,Z2161,Z3927,Z489⟩,⟨Z969,Z2562,Z4102,Z969⟩,⟨Z1363,(R u121 Z2930 121),Z1363,Z1363⟩,⟨Z1603,Z3204,Z1603,Z1603⟩⟩,⟨⟨Z541,(R u44 Z2231 44),Z3985,Z541⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2645,Z4132,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1404,(R u57 Z2950 57),Z1404,Z1404⟩,⟨Z1758,(R u64 Z3271 64),Z1758,Z1758⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u101 Z1933 101),Z3668,(R u65 Z70 65)⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R u112 Z2367 112),(R Z4026 u20 20),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨Z1216,(R u120 Z2791 120),Z1216,Z1216⟩,⟨Z1533,(R u57 Z3012 57),Z1533,Z1533⟩⟩,⟨⟨Z308,Z2064,Z3837,Z308⟩,⟨Z920,(R u112 Z2417 112),(R Z4067 u100 100),Z920⟩,⟨Z1311,Z2858,Z1311,Z1311⟩,⟨Z1584,(R (R (R Z3101 u92 92) u108 108) u128 128),Z1584,Z1584⟩⟩,⟨⟨Z498,(R Z2167 u108 108),Z3933,Z498⟩,⟨(R Z988 u81 81),Z2579,(R Z4111 u100 100),(R Z988 u81 81)⟩,⟨Z1384,(R u121 Z2934 121),Z1384,Z1384⟩,⟨(R (R Z1654 u92 92) u128 128),(R Z3208 u128 128),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩⟩,⟨⟨Z546,(R u44 Z2238 44),Z3995,Z546⟩,⟨(R u85 Z1066 85),Z2661,Z4159,(R u85 Z1066 85)⟩,⟨Z1413,(R u57 Z2954 57),Z1413,Z1413⟩,⟨Z1808,Z3451,Z1808,Z1808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u37 (R Z1888 u5 5) 37),Z3524,(R u65 Z21 65)⟩,⟨Z555,(R u101 Z2307 101),Z4011,Z555⟩,⟨(R u85 Z1107 85),(R u120 Z2686 120),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u85 Z1488 85),(R u121 Z2976 121),(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u101 Z1985 101),Z3756,(R u65 Z128 65)⟩,⟨Z697,Z2380,(R Z4032 u20 20),Z697⟩,⟨(R u120 Z1223 120),Z2804,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1542,(R u121 Z3028 121),Z1542,Z1542⟩⟩,⟨⟨(R u65 Z441 65),(R u121 Z2096 121),Z3879,(R u65 Z441 65)⟩,⟨(R Z932 u81 81),(R (R u112 (R (R Z2484 u80 80) u108 108) 112) u128 128),Z4077,(R Z932 u81 81)⟩,⟨(R Z1335 u92 92),(R (R u120 Z2906 120) u128 128),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z1589,(R u121 Z3137 121),Z1589,Z1589⟩⟩,⟨⟨Z505,(R Z2218 u108 108),Z3948,Z505⟩,⟨Z1031,Z2615,Z4119,Z1031⟩,⟨(R Z1391 u92 92),(R u121 Z2939 121),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z3258 u128 128),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u101 Z1894 101),Z3569,(R u65 Z32 65)⟩,⟨Z560,Z2325,(R Z4018 u20 20),Z560⟩,⟨(R u85 Z1157 85),(R u101 (R u85 Z2742 85) 101),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1513,(R u121 Z2980 121),Z1513,Z1513⟩⟩,⟨⟨Z175,(R u101 Z1996 101),Z3786,Z175⟩,⟨Z779,(R u112 Z2409 112),Z4040,Z779⟩,⟨(R u121 Z1265 121),(R u120 Z2837 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1551,(R u121 Z3038 121),Z1551,Z1551⟩⟩,⟨⟨Z478,Z2112,Z3915,Z478⟩,⟨Z956,(R u57 Z2490 57),Z4084,Z956⟩,⟨Z1339,(R (R u120 Z2911 120) u128 128),Z1339,Z1339⟩,⟨Z1597,Z3158,Z1597,Z1597⟩⟩,⟨⟨Z522,(R u44 Z2225 44),Z3978,Z522⟩,⟨(R Z1039 u92 92),Z2641,Z4128,(R Z1039 u92 92)⟩,⟨Z1398,(R u121 Z2943 121),Z1398,Z1398⟩,⟨Z1724,(R Z3262 u128 128),Z1724,Z1724⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 (R Z1904 u69 69) 101),Z3577,(R u65 Z64 65)⟩,⟨(R (R Z612 u80 80) u92 92),(R u112 Z2358 112),(R (R Z4022 u20 20) u100 100),(R (R Z612 u80 80) u92 92)⟩,⟨Z1182,Z2770,Z1182,Z1182⟩,⟨Z1529,(R u57 Z3002 57),Z1529,Z1529⟩⟩,⟨⟨(R Z190 u100 100),(R u120 (R u112 Z2051 112) 120),Z3830,(R Z190 u100 100)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u112 Z2414 112),Z4052,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u121 Z1277 121),(R u120 Z2842 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1580,Z3052,Z1580,Z1580⟩⟩,⟨⟨Z495,(R Z2164 u108 108),(R Z3928 u100 100),Z495⟩,⟨Z970,Z2564,(R Z4103 u100 100),Z970⟩,⟨Z1364,(R u121 Z2931 121),Z1364,Z1364⟩,⟨Z1605,(R Z3205 u128 128),Z1605,Z1605⟩⟩,⟨⟨Z542,(R u44 Z2232 44),Z3987,Z542⟩,⟨(R u85 Z1060 85),Z2647,Z4145,(R u85 Z1060 85)⟩,⟨Z1406,(R u57 Z2951 57),Z1406,Z1406⟩,⟨(R Z1760 u100 100),(R u64 Z3277 64),(R Z1760 u100 100),(R Z1760 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 Z1934 101),Z3710,(R u65 Z71 65)⟩,⟨Z621,(R u112 Z2368 112),(R Z4027 u20 20),Z621⟩,⟨(R u120 Z1217 120),(R u120 Z2792 120),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z1537,(R u57 Z3013 57),Z1537,Z1537⟩⟩,⟨⟨Z309,(R u57 Z2070 57),Z3854,Z309⟩,⟨Z923,Z2420,Z4068,Z923⟩,⟨Z1312,(R u120 Z2886 120),Z1312,Z1312⟩,⟨Z1585,(R (R (R Z3103 u92 92) u108 108) u128 128),Z1585,Z1585⟩⟩,⟨⟨Z499,(R Z2169 u108 108),Z3937,Z499⟩,⟨Z1019,Z2583,(R Z4112 u100 100),Z1019⟩,⟨Z1387,(R u121 Z2935 121),Z1387,Z1387⟩,⟨(R (R (R Z1655 u80 80) u92 92) u128 128),(R Z3210 u128 128),(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z1655 u80 80) u92 92) u128 128)⟩⟩,⟨⟨Z547,(R u44 Z2239 44),Z3997,Z547⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u120 Z2674 120),Z4161,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1447,(R u57 Z2956 57),Z1447,Z1447⟩,⟨Z1811,Z3454,Z1811,Z1811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u101 Z1889 101),Z3563,(R u65 Z23 65)⟩,⟨Z557,(R u101 Z2310 101),Z4013,Z557⟩,⟨(R u85 Z1109 85),(R u120 Z2691 120),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1496,(R u121 Z2977 121),Z1496,Z1496⟩⟩,⟨⟨(R u65 Z129 65),(R u101 Z1986 101),Z3763,(R u65 Z129 65)⟩,⟨Z724,Z2382,(R Z4033 u20 20),Z724⟩,⟨(R u120 Z1226 120),Z2806,(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z1543,(R u121 Z3029 121),Z1543,Z1543⟩⟩,⟨⟨(R u65 Z443 65),(R u121 Z2100 121),Z3880,(R u65 Z443 65)⟩,⟨(R Z934 u81 81),(R (R u112 (R Z2485 u80 80) 112) u128 128),Z4078,(R Z934 u81 81)⟩,⟨(R Z1336 u92 92),(R (R u120 Z2907 120) u128 128),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z1591,(R u121 Z3138 121),Z1591,Z1591⟩⟩,⟨⟨Z506,(R Z2219 u108 108),Z3958,Z506⟩,⟨Z1034,Z2618,Z4121,Z1034⟩,⟨(R Z1392 u92 92),(R u121 Z2940 121),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z3259 u128 128),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u101 Z1895 101),Z3572,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z564,Z2329,(R Z4019 u20 20),Z564⟩,⟨(R u85 Z1166 85),(R u101 (R u85 Z2745 85) 101),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1519,(R u121 Z2981 121),Z1519,Z1519⟩⟩,⟨⟨Z178,(R u101 Z1998 101),Z3787,Z178⟩,⟨Z791,(R u112 Z2411 112),Z4047,Z791⟩,⟨(R u121 Z1268 121),(R u120 Z2838 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1553,(R u121 Z3039 121),Z1553,Z1553⟩⟩,⟨⟨Z486,Z2117,Z3920,Z486⟩,⟨Z967,(R u121 Z2516 121),Z4098,Z967⟩,⟨(R Z1340 u92 92),(R u57 Z2928 57),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z1598,(R u64 Z3162 64),Z1598,Z1598⟩⟩,⟨⟨Z531,(R u44 Z2226 44),(R Z3981 u20 20),Z531⟩,⟨(R Z1040 u92 92),Z2642,Z4130,(R Z1040 u92 92)⟩,⟨Z1400,(R u121 Z2944 121),Z1400,Z1400⟩,⟨Z1726,(R u64 Z3265 64),Z1726,Z1726⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1905,Z3615,(R u65 Z65 65)⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z2361,(R Z4023 u20 20),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨Z1213,Z2771,Z1213,Z1213⟩,⟨Z1530,(R u57 Z3010 57),Z1530,Z1530⟩⟩,⟨⟨Z261,(R u112 Z2052 112),Z3833,Z261⟩,⟨(R u21 (R u1 Z849 1) 21),(R u112 Z2415 112),Z4062,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1288,Z2849,Z1288,Z1288⟩,⟨Z1582,(R u64 Z3070 64),Z1582,Z1582⟩⟩,⟨⟨Z496,(R Z2165 u108 108),Z3929,Z496⟩,⟨Z971,Z2565,(R Z4104 u100 100),Z971⟩,⟨Z1365,(R u121 Z2932 121),Z1365,Z1365⟩,⟨Z1606,(R Z3206 u128 128),Z1606,Z1606⟩⟩,⟨⟨Z543,(R u44 Z2233 44),Z3990,Z543⟩,⟨(R u85 Z1062 85),Z2650,Z4151,(R u85 Z1062 85)⟩,⟨Z1407,(R u57 Z2952 57),Z1407,Z1407⟩,⟨(R Z1761 u100 100),Z3321,(R Z1761 u100 100),(R Z1761 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u101 Z1936 101),Z3713,(R u65 Z116 65)⟩,⟨Z622,(R u112 Z2369 112),(R Z4028 u20 20),Z622⟩,⟨Z1219,(R u120 Z2793 120),Z1219,Z1219⟩,⟨Z1539,(R u57 Z3015 57),Z1539,Z1539⟩⟩,⟨⟨(R Z352 u69 69),(R u57 Z2074 57),Z3861,(R Z352 u69 69)⟩,⟨Z924,Z2425,Z4069,Z924⟩,⟨Z1313,(R u120 Z2892 120),Z1313,Z1313⟩,⟨Z1586,(R (R (R Z3104 u92 92) u108 108) u128 128),Z1586,Z1586⟩⟩,⟨⟨Z500,Z2170,Z3938,Z500⟩,⟨Z1022,Z2589,(R Z4113 u100 100),Z1022⟩,⟨(R Z1388 u92 92),(R u121 Z2936 121),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),Z3211,(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z1657 u80 80) u92 92) u128 128)⟩⟩,⟨⟨Z548,(R u44 Z2243 44),Z4001,Z548⟩,⟨(R u85 Z1103 85),(R u120 Z2678 120),Z4165,(R u85 Z1103 85)⟩,⟨(R u85 Z1475 85),(R u121 Z2973 121),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z1813 u100 100),Z3463,(R Z1813 u100 100),(R Z1813 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2722678 ok2722678)
