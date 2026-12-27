import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15771762704) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288703013) (lf 6107603027) (lf 1859795)) (node (node (lf 112710479093893) (lf 1925155) (lf 112710479093893) (lf 112710479093893)) (lf 33538930286629) (lf 139103322218653) (lf 140203773386943)) (node (node (lf 118209782145159) (lf 15301640259) (lf 118209782145159) (lf 118209782145159)) (lf 139100905971885) (lf 108202919607636519910162470) (lf 3522857)) (node (node (lf 99517145063557) (lf 138553901154406) (lf 99517145063557) (lf 99517145063557)) (lf 4899528773) (lf 68726792429613) (lf 3375461))) (node (node (node (lf 4630683653) (lf 123155772080156) (lf 4630683653) (lf 4630683653)) (lf 1433647) (lf 5839052823) (lf 17114783927)) (node (node (lf 792713258540826760) (lf 11274977320) (lf 792713258540826760) (lf 792713258540826760)) (lf 1499191) (lf 140202833862875) (lf 141304224751841)) (node (node (lf 981871590655615122) (lf 14362001480) (lf 981871590655615122) (lf 981871590655615122)) (lf 17114325175) (lf 66528037642343) (lf 3424567)) (node (lf 56628540137479) (lf 1925339) (lf 69826572574799) (lf 3375473))) (node (node (node (lf 9597689991) (lf 10603790366) (lf 9597689991) (lf 9597689991)) (lf 16040452239) (lf 6510256201) (lf 8389615675)) (node (node (lf 29139004465171) (lf 117659824472116) (lf 29139004465171) (lf 29139004465171)) (lf 1107989974220062870) (lf 6510338141) (lf 3326211)) (node (node (lf 86441664369572614550798358) (lf 16107044948) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 17181409456) (lf 132506789404901) (lf 3408201)) (node (lf 31339370061863) (lf 8707854109071898083468) (lf 13577312605488510992432) (lf 3473785))) (node (node (node (lf 9740205138888510980100) (lf 12215148598) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879653521) (lf 68725987057755) (lf 1711436585126035516)) (node (node (lf 30238650327047) (lf 125356540198966) (lf 30238650327047) (lf 30238650327047)) (lf 33539064504349) (lf 55531981545509) (lf 3391773)) (node (node (lf 811043) (lf 15772418144) (lf 811043) (lf 811043)) (lf 97926090784102505085681668) (lf 893035) (lf 3359063)) (node (lf 792726454291169416) (lf 62127843434569) (lf 811091) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 139647641436176) (lf 1597573) (lf 1597573)) (lf 7315234853) (lf 6107586579) (lf 16980582645)) (node (node (lf 17043571204103) (lf 16107462768) (lf 17043571204103) (lf 17043571204103)) (lf 11363464594523139899412) (lf 1826911) (lf 9445881521099197104318)) (node (node (lf 10067542152) (lf 1925187) (lf 10067542152) (lf 10067542152)) (lf 34638576148511) (lf 131407277777063) (lf 3309867)) (node (node (lf 125906229502117) (lf 16643981419) (lf 125906229502117) (lf 125906229502117)) (lf 44535120437257) (lf 132507057823949) (lf 3506533))) (node (node (node (lf 11074084997) (lf 15771861020) (lf 11074084997) (lf 11074084997)) (lf 4228243495) (lf 1108007568553951430) (lf 2039929)) (node (node (lf 936845489248239752) (lf 126455112319016) (lf 936845489248239752) (lf 936845489248239752)) (lf 11437233557518980268054) (lf 123710025162911) (lf 17249050849)) (node (node (lf 51129237069845) (lf 876616) (lf 51129237069845) (lf 51129237069845)) (lf 140200551866551) (lf 66527500754985) (lf 3359035)) (node (lf 100616656707719) (lf 7315529805) (lf 140203907735783) (lf 3482023))) (node (node (node (lf 10134610055) (lf 125354929586206) (lf 10134610055) (lf 10134610055)) (lf 26941055115281) (lf 1794139) (lf 17114833147)) (node (node (lf 46732801187861) (lf 12080472116) (lf 46732801187861) (lf 46732801187861)) (lf 66524279119913) (lf 141302345490653) (lf 3449251)) (node (node (lf 999886538786652302) (lf 123159664394326) (lf 999886538786652302) (lf 999886538786652302)) (lf 680003) (lf 132506789404841) (lf 3539273)) (node (lf 57728186064937) (lf 7449862223) (lf 132507192074417) (lf 3375485))) (node (node (node (lf 11342520453) (lf 589859) (lf 11342520453) (lf 11342520453)) (lf 1466419) (lf 53332555767837) (lf 9445872513900345000124)) (node (node (lf 10671546515) (lf 131953610063926) (lf 10671546515) (lf 10671546515)) (lf 68723570810909) (lf 13134568224772871192612) (lf 3359007)) (node (node (lf 1859747) (lf 139653010145376) (lf 1859747) (lf 1859747)) (lf 56630151028807) (lf 1941739) (lf 3539287)) (node (lf 1044931881915941000) (lf 53331750363153) (lf 2023669) (lf 10939924496)))) (node (node (node (node (lf 1335443) (lf 92369446043676) (lf 1335443) (lf 1335443)) (lf 12685025453) (lf 6241820741) (lf 16980549813)) (node (node (lf 96217938927759) (lf 16912769148) (lf 96217938927759) (lf 96217938927759)) (lf 103915996881045) (lf 69825498701903) (lf 141304359002337)) (node (node (lf 1212552) (lf 16107724912) (lf 1212552) (lf 1212552)) (lf 69823216672815) (lf 9076870068535266394278) (lf 3375413)) (node (node (lf 8412526040113556504708) (lf 17046683755) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1695949) (lf 139104127590573) (lf 3424615))) (node (node (node (lf 11074183301) (lf 139648446742556) (lf 11074183301) (lf 11074183301)) (lf 12819243183) (lf 1108007568553853078) (lf 1153058410315284712)) (node (node (lf 10134659219) (lf 136350717116456) (lf 10134659219) (lf 10134659219)) (lf 100617327796375) (lf 140202699612375) (lf 17248952545)) (node (node (lf 85837127663781805736230924) (lf 16912449608) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 17248542909) (lf 62129454227497) (lf 3522875)) (node (lf 127005875364007) (lf 14832771277) (lf 140203773452463) (lf 3424627))) (node (node (node (lf 13355901063) (lf 136350046027806) (lf 13355901063) (lf 13355901063)) (lf 11879702697) (lf 16846135515) (lf 17114816699)) (node (node (lf 10537312389) (lf 138550545711156) (lf 10537312389) (lf 10537312389)) (lf 12819341499) (lf 123709958095056) (lf 3178761)) (node (node (lf 18144022470673) (lf 15772336214) (lf 18144022470673) (lf 18144022470673)) (lf 1728707) (lf 136904835899561) (lf 3293515)) (node (lf 89464347826477860678582280) (lf 14027448463) (lf 9445818464107210014928) (lf 3473789))) (node (node (node (lf 15944059559941) (lf 14362001443) (lf 15944059559941) (lf 15944059559941)) (lf 3959873587) (lf 68725718556701) (lf 2089087)) (node (node (lf 12282224791) (lf 589891) (lf 12282224791) (lf 12282224791)) (lf 16980091067) (lf 9003074085041039229092) (lf 3522847)) (node (node (lf 29139809902597) (lf 131956697071716) (lf 29139809902597) (lf 29139809902597)) (lf 56630687883271) (lf 1941613) (lf 3178845)) (node (lf 1925293) (lf 123709085573265) (lf 2007219) (lf 9664225296)))) (node (node (node (node (lf 1409359877) (lf 13087506460) (lf 1409359877) (lf 1409359877)) (lf 11611185293) (lf 12544200348022960848916) (lf 16712130775)) (node (node (lf 82209907429036952849072136) (lf 100066832859176) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1098981675319574692) (lf 69825364418639) (lf 141304358904033)) (node (node (lf 50029859676187) (lf 16913031292) (lf 50029859676187) (lf 50029859676187)) (lf 12819325087) (lf 62129454243941) (lf 3506485)) (node (node (lf 30239321546759) (lf 139654083887216) (lf 30239321546759) (lf 30239321546759)) (lf 1695939) (lf 1957999) (lf 3178861))) (node (node (node (lf 4764803079) (lf 98966650126366) (lf 4764803079) (lf 4764803079)) (lf 11745419407) (lf 8120885333) (lf 140754200461544)) (node (node (lf 10403111059) (lf 12080144436) (lf 10403111059) (lf 10403111059)) (lf 855784546461073558) (lf 8265145767599913156766) (lf 3227907)) (node (node (lf 990878240020267148) (lf 15301640276) (lf 990878240020267148) (lf 990878240020267148)) (lf 140750240579760) (lf 66528037642313) (lf 3293509)) (node (lf 8486322024707295297670) (lf 15906480325) (lf 9372022478413690945710) (lf 3375481))) (node (node (node (lf 40134925950983) (lf 11275624488) (lf 40134925950983) (lf 40134925950983)) (lf 11879686313) (lf 14698569883) (lf 1711436586065690716)) (node (node (lf 810733704834072708) (lf 12214403126) (lf 810733704834072708) (lf 810733704834072708)) (lf 16845889723) (lf 6913040483) (lf 3424531)) (node (node (lf 1335331) (lf 139652339056726) (lf 1335331) (lf 1335331)) (lf 46734143692805) (lf 1117020816129425576) (lf 3424597)) (node (lf 128104447402121) (lf 16040845519) (lf 9445818463007429755056) (lf 3383707))) (node (node (node (lf 95117487743109) (lf 15301640227) (lf 95117487743109) (lf 95117487743109)) (lf 12148170899) (lf 123709890977949) (lf 1720444884026638398)) (node (node (lf 14429905047) (lf 14362001475) (lf 14429905047) (lf 14429905047)) (lf 16980091061) (lf 9003074085041038983332) (lf 3375401)) (node (node (lf 55528894275589) (lf 15435915366) (lf 55528894275589) (lf 55528894275589)) (lf 127008023044231) (lf 68727060930637) (lf 3490145)) (node (lf 1532067) (lf 1080987069898670284) (lf 2023603) (lf 117657408552976))))) (node (node (node (node (node (lf 1106053) (lf 131951059927056) (lf 1106053) (lf 1106053)) (lf 4094042157) (lf 5704933395) (lf 1859763)) (node (node (lf 774704907479523460) (lf 1335403) (lf 774704907479523460) (lf 774704907479523460)) (lf 11363464596172608782372) (lf 139103053652125) (lf 9445881521099734106334)) (node (node (lf 7896026205551422750854) (lf 15302418532) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 139100905971869) (lf 13208337187768711561254) (lf 3162411)) (node (node (lf 125906229469349) (lf 139653412798566) (lf 125906229469349) (lf 125906229469349)) (lf 40136939708425) (lf 110016382146554406048989228) (lf 3391845))) (node (node (node (lf 78582687194285503361908741) (lf 125354795368476) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3288719399) (lf 52232641372183) (lf 16577781975)) (node (node (lf 936828446616682632) (lf 117659019165736) (lf 936828446616682632) (lf 936828446616682632)) (lf 34638307680295) (lf 123710025195679) (lf 17249050873)) (node (node (lf 981886983818403986) (lf 15033172040) (lf 981886983818403986) (lf 981886983818403986)) (lf 12819226783) (lf 62129454243913) (lf 3473719)) (node (lf 88859811084653856798556166) (lf 1053962173398220994) (lf 69826572574767) (lf 3408241))) (node (node (node (lf 10134560903) (lf 10603888670) (lf 10134560903) (lf 10134560903)) (lf 8781505959783715618958) (lf 8120967253) (lf 8523833435)) (node (node (lf 46731190509587) (lf 123157382692916) (lf 46731190509587) (lf 46731190509587)) (lf 31339772813353) (lf 53332690051153) (lf 3350935)) (node (node (lf 86441664369572614550765582) (lf 16643981396) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1597507) (lf 136904835916005) (lf 3424585)) (node (lf 31339370061861) (lf 1695823) (lf 111225344864161882050265136) (lf 3539321))) (node (node (node (lf 9731907719) (lf 1597475) (lf 9731907719) (lf 9731907719)) (lf 16174686377) (lf 68725718605909) (lf 139104664395965)) (node (node (lf 47832447049751) (lf 126456051843126) (lf 47832447049751) (lf 47832447049751)) (lf 68723570860085) (lf 13134568226422340206660) (lf 3440925)) (node (node (lf 1351843) (lf 131956428636256) (lf 1351843) (lf 1351843)) (lf 112163408068740) (lf 909419) (lf 3424599)) (node (lf 1044931881915957412) (lf 62127843418185) (lf 811059) (lf 85771570872336)))) (node (node (node (node (lf 1204359) (lf 86871887822876) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 14698602707) (lf 16712114405)) (node (node (lf 25840603766799) (lf 16643981347) (lf 25840603766799) (lf 25840603766799)) (lf 11363464596172608667668) (lf 69825498701915) (lf 9445881518900173848766)) (node (node (lf 1228948) (lf 1597547) (lf 1228948) (lf 1228948)) (lf 69823216705591) (lf 128108608413863) (lf 3326251)) (node (node (lf 125906229436549) (lf 16644923512) (lf 125906229436549) (lf 125906229436549)) (lf 4899512329) (lf 139104396091597) (lf 3539301))) (node (node (node (lf 13221568645) (lf 131951865233436) (lf 13221568645) (lf 13221568645)) (lf 7449468967) (lf 999917328870719638) (lf 206716307046456)) (node (node (lf 1204243) (lf 11275165736) (lf 1204243) (lf 1204243)) (lf 11437260579666835849238) (lf 140202833862863) (lf 141303956250849)) (node (node (lf 51129237069837) (lf 1925192) (lf 51129237069837) (lf 51129237069837)) (lf 140200551833775) (lf 57731273269289) (lf 3391803)) (node (lf 127005875314855) (lf 7315497029) (lf 132507192058031) (lf 3539313))) (node (node (node (lf 11208351879) (lf 126454441230366) (lf 11208351879) (lf 11208351879)) (lf 62125695672361) (lf 6376104027) (lf 16980599003)) (node (node (lf 46732801122309) (lf 15772057652) (lf 46732801122309) (lf 46732801122309)) (lf 1531963) (lf 141302345490641) (lf 3514795)) (node (node (lf 999903581552459926) (lf 125358687682646) (lf 999903581552459926) (lf 999903581552459926)) (lf 811075) (lf 136904835915945) (lf 3162443)) (node (lf 89464347826477860678582308) (lf 14027448519) (lf 132507057856721) (lf 3391869))) (node (node (node (lf 11342585993) (lf 1335368) (lf 11342585993) (lf 11342585993)) (lf 3691421747) (lf 68725987057741) (lf 9445872513899808129212)) (node (node (lf 12282159251) (lf 136351656640566) (lf 12282159251) (lf 12282159251)) (lf 68723570745373) (lf 13134568226422339960868) (lf 3408159)) (node (node (lf 1351717) (lf 126459138850916) (lf 1351717) (lf 1351717)) (lf 56630687899719) (lf 1958123) (lf 3359067)) (node (lf 10994736881380318609442) (lf 62127843385361) (lf 2056437) (lf 92368640737296)))) (node (node (node (node (lf 1597587) (lf 98966515908636) (lf 1597587) (lf 1597587)) (lf 11879686285) (lf 6241820693) (lf 16443547829)) (node (node (lf 927837190414786694) (lf 17046683683) (lf 927837190414786694) (lf 927837190414786694)) (lf 134702859460773) (lf 69825498701855) (lf 17249067261)) (node (node (lf 1269787) (lf 16643981379) (lf 1269787) (lf 1269787)) (lf 69823216672799) (lf 9076843046387410583718) (lf 3391797)) (node (node (lf 1368103) (lf 17047576702) (lf 1368103) (lf 1368103)) (lf 1679555) (lf 8855504637150434525356) (lf 3457383))) (node (node (node (lf 13221666949) (lf 10603487262) (lf 13221666949) (lf 13221666949)) (lf 11879702671) (lf 9076798001593970114710) (lf 140754200477940)) (node (node (lf 10403094675) (lf 138549740404776) (lf 10403094675) (lf 10403094675)) (lf 105015642742935) (lf 122610245099679) (lf 9482770506747171700960)) (node (node (lf 103914386186389) (lf 17046683720) (lf 103914386186389) (lf 103914386186389)) (lf 17248542897) (lf 66527500738633) (lf 3547567)) (node (lf 127005875298439) (lf 15906513101) (lf 9372026984762366017742) (lf 3506547))) (node (node (node (lf 13356032135) (lf 138549069316126) (lf 13356032135) (lf 13356032135)) (lf 132503030849705) (lf 14832853147) (lf 9372081034554964132026)) (node (node (lf 12147990677) (lf 139650057355316) (lf 12147990677) (lf 12147990677)) (lf 12685107379) (lf 140752589668572) (lf 3178765)) (node (node (lf 53328528793629) (lf 131955757547606) (lf 53328528793629) (lf 53328528793629)) (lf 1859779) (lf 136905372803241) (lf 3342667)) (node (lf 89464347826477860678565896) (lf 14966972615) (lf 9445818464107210014896) (lf 3506557))) (node (node (node (lf 24740957921293) (lf 14362632278) (lf 24740957921293) (lf 24740957921293)) (lf 3691405331) (lf 68725718491165) (lf 1720444884832075870)) (node (node (lf 14429708439) (lf 1597512) (lf 14429708439) (lf 14429708439)) (lf 139100906021045) (lf 8707908163813707907236) (lf 3178789)) (node (node (lf 55528894308389) (lf 136354743648356) (lf 55528894308389) (lf 55528894308389)) (lf 98530627489893313900199942) (lf 68727060930661) (lf 3318163)) (node (lf 1433763) (lf 132506252353741) (lf 2056439) (lf 13087408144)))) (node (node (node (node (lf 4630585349) (lf 10469572636) (lf 4630585349) (lf 4630585349)) (lf 15906218149) (lf 1761367) (lf 16712130743)) (node (node (lf 82209907429036952849055752) (lf 11274838056) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1098981675319574676) (lf 69825364418591) (lf 17249067249)) (node (node (lf 102815008792731) (lf 17046683715) (lf 102815008792731) (lf 102815008792731)) (lf 17114325179) (lf 66527500755045) (lf 3522869)) (node (node (lf 56628540153895) (lf 138555109113976) (lf 56628540153895) (lf 56628540153895)) (lf 1794255) (lf 69826572574823) (lf 3309933))) (node (node (node (lf 2617434119) (lf 100066161770526) (lf 2617434119) (lf 2617434119)) (lf 16040452263) (lf 6510272585) (lf 2056315)) (node (node (lf 12013723795) (lf 13087703092) (lf 12013723795) (lf 12013723795)) (lf 1107989974220161190) (lf 9371954918371161129118) (lf 3252619)) (node (node (lf 990895282651873420) (lf 15435874388) (lf 990895282651873420) (lf 990895282651873420)) (lf 17181425852) (lf 66528037642281) (lf 3211591)) (node (lf 1384489) (lf 15906611405) (lf 1974385) (lf 3408249))) (node (node (node (lf 40133315338245) (lf 12080021539) (lf 40133315338245) (lf 40133315338245)) (lf 132503030833321) (lf 16846119067) (lf 1711436586065690684)) (node (node (lf 1237015) (lf 12214501430) (lf 1237015) (lf 1237015)) (lf 16845856923) (lf 106993846205060452603936802) (lf 3522835)) (node (node (lf 303139) (lf 125359358771296) (lf 303139) (lf 303139)) (lf 55530236715013) (lf 1117024664621465768) (lf 3473749)) (node (lf 128104984289445) (lf 14966972559) (lf 1007715) (lf 3408255))) (node (node (node (lf 95118293082253) (lf 15302156388) (lf 95118293082253) (lf 95118293082253)) (lf 12550856883) (lf 139103053766813) (lf 14093884496544365527102)) (node (node (lf 118209782145171) (lf 14362894422) (lf 118209782145171) (lf 118209782145171)) (lf 12684992669) (lf 1892455) (lf 3408169)) (node (node (lf 88255274378863047984037892) (lf 15772467302) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 963883583311200390) (lf 68727060930605) (lf 3514795)) (node (lf 1925307) (lf 1080978823360118928) (lf 2056419) (lf 123154966773776))))) (node (node (node (node (node (lf 1204357) (lf 136349106503696) (lf 1204357) (lf 1204357)) (lf 7315267629) (lf 6107619411) (lf 1728691)) (node (node (lf 918828891648401540) (lf 1925283) (lf 918828891648401540) (lf 918828891648401540)) (lf 11363464596172608782356) (lf 1008927827197264028) (lf 9445881521099734106302)) (node (node (lf 10134659209) (lf 15435874371) (lf 10134659209) (lf 10134659209)) (lf 9298010295745849426076) (lf 13208364209916567142438) (lf 3195179)) (node (node (lf 125905424130181) (lf 16107044971) (lf 125905424130181) (lf 125905424130181)) (lf 5436416071) (lf 110016824881924623630434348) (lf 3424613))) (node (node (node (lf 9463472261) (lf 126454307012636) (lf 9463472261) (lf 9463472261)) (lf 4228259887) (lf 12617996332616565440534) (lf 16577781943)) (node (node (lf 936845489248256140) (lf 123156577386536) (lf 936845489248256140) (lf 936845489248256140)) (lf 11437260579666835947558) (lf 123710025162959) (lf 141304224686305)) (node (node (lf 981886983952621714) (lf 15301640264) (lf 981886983952621714) (lf 981886983952621714)) (lf 17114325167) (lf 62129454243881) (lf 3506487)) (node (lf 100617059377319) (lf 1679437) (lf 69826438291535) (lf 3441009))) (node (node (node (lf 11208302727) (lf 117658348077086) (lf 11208302727) (lf 11208302727)) (lf 1450033) (lf 8120868937) (lf 8523833403)) (node (node (lf 46732801122323) (lf 125356405981236) (lf 46732801122323) (lf 46732801122323)) (lf 66524279136309) (lf 12986944728738600452128) (lf 3391749)) (node (node (lf 105014031999119) (lf 16912449620) (lf 105014031999119) (lf 105014031999119)) (lf 565315) (lf 128108608659625) (lf 3457353)) (node (lf 31338833158153) (lf 6376005711) (lf 13577312605488242360368) (lf 3187075))) (node (node (node (lf 11342520455) (lf 1335363) (lf 11342520455) (lf 11342520455)) (lf 16174686353) (lf 68725718605853) (lf 9445872513900345131228)) (node (node (lf 47832446984199) (lf 12214689846) (lf 47832446984199) (lf 47832446984199)) (lf 33538661785629) (lf 13134568226422340206628) (lf 3490077)) (node (node (lf 1368227) (lf 136354475212896) (lf 1368227) (lf 1368227)) (lf 125357547602052) (lf 876643) (lf 3473751)) (node (lf 1044928033423917192) (lf 62128917192781) (lf 679987) (lf 86871082516496)))) (node (node (node (node (lf 1335431) (lf 10469269532) (lf 1335431) (lf 1335431)) (lf 90673421238059478307602444) (lf 14430134419) (lf 16712114357)) (node (node (lf 43432789811215) (lf 16644333688) (lf 43432789811215) (lf 43432789811215)) (lf 103915996995749) (lf 69825498701911) (lf 9408965512754617893054)) (node (node (lf 10067542152) (lf 1925315) (lf 10067542152) (lf 10067542152)) (lf 69823216705567) (lf 131407143297191) (lf 3440941)) (node (node (lf 6641602578041397330052) (lf 16912449643) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 99135754491495030974873608) (lf 132507057627309) (lf 3359079))) (node (node (node (lf 10000375941) (lf 136349911810076) (lf 10000375941) (lf 10000375941)) (lf 7449600047) (lf 1108007568553951382) (lf 141303956283625)) (node (node (lf 1543675923) (lf 15771959336) (lf 1543675923) (lf 1543675923)) (lf 11437260579116744491030) (lf 123710025097375) (lf 17249018097)) (node (node (lf 85837127663781805736280084) (lf 16107044936) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9371806279240076607646) (lf 66528037642341) (lf 3473723)) (node (lf 127004935774343) (lf 7315628109) (lf 140203907735727) (lf 3359091))) (node (node (node (lf 13355835527) (lf 15771877406) (lf 13355835527) (lf 13355835527)) (lf 62125695639569) (lf 104576584825608357357961242) (lf 16980598971)) (node (node (lf 10537312403) (lf 131953475846196) (lf 10537312403) (lf 10537312403)) (lf 4228358203) (lf 141302345474257) (lf 3547567)) (node (node (lf 999903581552459918) (lf 126458199326806) (lf 999903581552459918) (lf 999903581552459918)) (lf 1614019) (lf 136905372803301) (lf 3195211)) (node (lf 89464347790445215167578120) (lf 14966989007) (lf 141303419347121) (lf 3416479))) (node (node (node (lf 756683911430455428) (lf 688163) (lf 756683911430455428) (lf 756683911430455428)) (lf 3959857203) (lf 68725987057693) (lf 9335178535360133824700)) (node (node (lf 14429642899) (lf 138550679928886) (lf 14429642899) (lf 14429642899)) (lf 12685107381) (lf 130307766132901) (lf 3440927)) (node (node (lf 29140078370853) (lf 15301697636) (lf 29140078370853) (lf 29140078370853)) (lf 56629748359175) (lf 1925347) (lf 3391835)) (node (lf 1433773) (lf 62128917192721) (lf 2007267) (lf 98965710602256)))) (node (node (node (node (lf 873787397950718084) (lf 100066027552796) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906250925) (lf 5704818709) (lf 17114800375)) (node (node (lf 927837191354310790) (lf 17046986878) (lf 927837191354310790) (lf 927837191354310790)) (lf 134702859460757) (lf 69825364451415) (lf 141304358969569)) (node (node (lf 17044376608787) (lf 16644595832) (lf 17044376608787) (lf 17044376608787)) (lf 69823216607263) (lf 9076870067985174806694) (lf 3424565)) (node (node (lf 30239724216359) (lf 136355548954736) (lf 30239724216359) (lf 30239724216359)) (lf 1794253) (lf 9298240007368015970476) (lf 3506535))) (node (node (node (lf 13221798021) (lf 10940039198) (lf 13221798021) (lf 13221798021)) (lf 16040468655) (lf 6510272597) (lf 136905708437736)) (node (node (lf 12013707411) (lf 139649252048936) (lf 12013707411) (lf 12013707411)) (lf 135802505322663) (lf 140202699579599) (lf 3162371)) (node (node (lf 121506572181645) (lf 14362001492) (lf 121506572181645) (lf 121506572181645)) (lf 17248526513) (lf 66527500738601) (lf 3178821)) (node (lf 6715398561535624495238) (lf 14027432077) (lf 8855513644349823500462) (lf 3539315))) (node (node (node (lf 7305658333200028598407) (lf 139648580960286) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702673) (lf 14967070931) (lf 2072701)) (node (node (lf 12147925125) (lf 12214362166) (lf 12147925125) (lf 12147925125)) (lf 12685107355) (lf 140752589668560) (lf 3375377)) (node (node (lf 53328528793617) (lf 136353804124246) (lf 53328528793617) (lf 53328528793617)) (lf 55530505183301) (lf 1117024664621465828) (lf 3375445)) (node (lf 97318121824393) (lf 16040714439) (lf 9445818464107209818288) (lf 3539325))) (node (node (node (lf 42333143965709) (lf 15033172003) (lf 42333143965709) (lf 42333143965709)) (lf 12282405043) (lf 105180088500219139439820828) (lf 1720444884832075838)) (node (node (lf 12282159239) (lf 688195) (lf 12282159239) (lf 12282159239)) (lf 12685058221) (lf 9003056068993060733092) (lf 3309861)) (node (node (lf 55528088969221) (lf 138553766936676) (lf 55528088969221) (lf 55528088969221)) (lf 127008023109831) (lf 62129722662989) (lf 3375457)) (node (lf 1532079) (lf 123709085556881) (lf 2023651) (lf 9664266256)))) (node (node (node (node (lf 4630618117) (lf 10469670940) (lf 4630618117) (lf 4630618117)) (lf 12684992653) (lf 6376054867) (lf 17114783975)) (node (node (lf 97316511015049) (lf 13087604776) (lf 97316511015049) (lf 97316511015049)) (lf 1098977826827436180) (lf 69825364353055) (lf 17249067233)) (node (node (lf 120407194837147) (lf 17047249022) (lf 120407194837147) (lf 120407194837147)) (lf 12819292335) (lf 57731273498697) (lf 3359031)) (node (node (lf 56627600613383) (lf 139654620758136) (lf 56627600613383) (lf 56627600613383)) (lf 1925327) (lf 62129856897103) (lf 3342701))) (node (node (node (lf 4764917767) (lf 10603749406) (lf 4764917767) (lf 4764917767)) (lf 12819226767) (lf 8120967255) (lf 8523849851)) (node (node (lf 14161240211) (lf 12080185396) (lf 14161240211) (lf 14161240211)) (lf 1107989974220161174) (lf 9371950412022486253726) (lf 3260675)) (node (node (lf 990895282651824268) (lf 876628) (lf 990895282651824268) (lf 990895282651824268)) (lf 140750240579760) (lf 62129453998121) (lf 3227975)) (node (lf 26940786663461) (lf 14832738445) (lf 62129856946225) (lf 3424633))) (node (node (node (lf 40134925950981) (lf 12080930868) (lf 40134925950981) (lf 40134925950981)) (lf 11879686289) (lf 9224371956933029675162) (lf 1711436586065559612)) (node (node (lf 30238650327059) (lf 117659958689846) (lf 30238650327059) (lf 30238650327059)) (lf 9224227824150620029082) (lf 15504023779) (lf 3277079)) (node (node (lf 319523) (lf 126458870415456) (lf 319523) (lf 319523)) (lf 55531042086981) (lf 1117024664621449384) (lf 3490133)) (node (lf 128104447385737) (lf 16040714383) (lf 1007699) (lf 3441023))) (node (node (node (lf 112710479126669) (lf 15435874339) (lf 112710479126669) (lf 112710479126669)) (lf 12282388627) (lf 139103322218701) (lf 141304358887615)) (node (node (lf 118208171532423) (lf 15033172035) (lf 118208171532423) (lf 118208171532423)) (lf 16980091053) (lf 13208364209916567371846) (lf 3424553)) (node (node (lf 99517413531813) (lf 131956831289446) (lf 99517413531813) (lf 99517413531813)) (lf 1035941177349128326) (lf 62129722466349) (lf 3228003)) (node (lf 1053944579064430754) (lf 1728595) (lf 2056403) (lf 125353990062096))))) (node (node (node (node (node (lf 1335429) (lf 138548129792016) (lf 1335429) (lf 1335429)) (lf 4094009381) (lf 5839151123) (lf 9224480056518695862450)) (node (node (lf 918828892453707908) (lf 16107044899) (lf 918828892453707908) (lf 918828892453707908)) (lf 11363446580124630417428) (lf 1135028616763637916) (lf 9445881521099733975230)) (node (node (lf 10067542152) (lf 15436636262) (lf 10067542152) (lf 10067542152)) (lf 1564735) (lf 131407277777095) (lf 3244331)) (node (node (lf 99517413499013) (lf 16108052592) (lf 99517413499013) (lf 99517413499013)) (lf 44535120453641) (lf 139104396091621) (lf 3457381))) (node (node (node (lf 10000343173) (lf 10469859356) (lf 10000343173) (lf 10000343173)) (lf 7449485359) (lf 122609976533143) (lf 16577650871)) (node (node (lf 936845489248256136) (lf 125355600674856) (lf 936845489248256136) (lf 936845489248256136)) (lf 11437260579666835947542) (lf 140202833862871) (lf 17249050865)) (node (node (lf 1286173) (lf 15435874376) (lf 1286173) (lf 1286173)) (lf 17114325151) (lf 66527500755017) (lf 3522871)) (node (lf 127005338443943) (lf 6241787981) (lf 69826438291503) (lf 3457393))) (node (node (node (lf 13355786375) (lf 123155906297886) (lf 13355786375) (lf 13355786375)) (lf 62125695688745) (lf 8120967241) (lf 8255135803)) (node (node (lf 29139004465157) (lf 126455917625396) (lf 29139004465157) (lf 29139004465157)) (lf 66524279136297) (lf 123710025212113) (lf 3416479)) (node (node (lf 855771350710796430) (lf 17046683732) (lf 855771350710796430) (lf 855771350710796430)) (lf 581699) (lf 136905372803303) (lf 3490121)) (node (lf 31339370061833) (lf 7449731143) (lf 13577312604388730732592) (lf 3219847))) (node (node (node (lf 9731907717) (lf 1597603) (lf 9731907717) (lf 9731907717)) (lf 8855234388183685070992) (lf 68725987057749) (lf 9445872513900345131196)) (node (node (lf 10256777031044682629126) (lf 15772074038) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 68723570810925) (lf 13134550210374361710628) (lf 3522845)) (node (node (lf 1466531) (lf 138553498501216) (lf 1466531) (lf 1466531)) (lf 1630279) (lf 1007723) (lf 3490135)) (node (lf 1044931881915957384) (lf 62128917192777) (lf 1666398938913718322) (lf 9663963152)))) (node (node (node (node (lf 1597575) (lf 10940022812) (lf 1597575) (lf 1597575)) (lf 11879686309) (lf 5704933445) (lf 16980549861)) (node (node (lf 113809185431687) (lf 16912449571) (lf 113809185431687) (lf 113809185431687)) (lf 103915996995733) (lf 53332690001951) (lf 141304359002361)) (node (node (lf 1228936) (lf 16107044931) (lf 1228936) (lf 1228936)) (lf 34638307647519) (lf 9076870068535266394310) (lf 3178801)) (node (node (lf 8412490009117514285188) (lf 16913358972) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12175328519692063703106) (lf 139104127590605) (lf 3408231))) (node (node (node (lf 11074117765) (lf 138548935098396) (lf 11074117765) (lf 11074117765)) (lf 11879702695) (lf 1108003719927611542) (lf 1153058410315284712)) (node (node (lf 82814444134824463330082835) (lf 131952670539816) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 105015642841255) (lf 140202833862815) (lf 17249018081)) (node (node (lf 85837127663780156267462668) (lf 16643981384) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 12819341489) (lf 62129454227529) (lf 3506491)) (node (lf 100617059360903) (lf 14027432133) (lf 140203773452495) (lf 3391859))) (node (node (node (lf 11208417415) (lf 131951999451166) (lf 11208417415) (lf 11208417415)) (lf 11216124826914795126800) (lf 14967087323) (lf 17114816731)) (node (node (lf 12147925139) (lf 136351522422836) (lf 12147925139) (lf 12147925139)) (lf 94905178124558541550665754) (lf 1153045214564942032) (lf 3383707)) (node (node (lf 999903581552427150) (lf 14362173526) (lf 999903581552427150) (lf 999903581552427150)) (lf 1630403) (lf 132506789388457) (lf 3244363)) (node (lf 89464347826474012186542088) (lf 16040730831) (lf 132506789224625) (lf 3441021))) (node (node (node (lf 1155085) (lf 1335380) (lf 1155085) (lf 1155085)) (lf 3557187603) (lf 68725718556749) (lf 9445872510601273245884)) (node (node (lf 10671546503) (lf 139650191573046) (lf 10671546503) (lf 10671546503)) (lf 12685107357) (lf 9003074085041039229124) (lf 3490079)) (node (node (lf 55528357437477) (lf 15772450916) (lf 55528357437477) (lf 55528357437477)) (lf 56630687948871) (lf 2056427) (lf 3440987)) (node (lf 1532077) (lf 132506252353743) (lf 2007251) (lf 100065222246416)))) (node (node (node (node (lf 1089541) (lf 10469531676) (lf 1089541) (lf 1089541)) (lf 12684992677) (lf 51132995510293) (lf 16712130791)) (node (node (lf 1187857) (lf 98967321215016) (lf 1187857) (lf 1187857)) (lf 846776247694688404) (lf 69825364451359) (lf 17249067257)) (node (node (lf 32437673631771) (lf 16912449603) (lf 32437673631771) (lf 32437673631771)) (lf 12819325111) (lf 1908841) (lf 3473717)) (node (node (lf 56628003282983) (lf 138554572243056) (lf 56628003282983) (lf 56628003282983)) (lf 1925325) (lf 9298226494919463764140) (lf 3539303))) (node (node (node (lf 1105927) (lf 92369580261406) (lf 1105927) (lf 1105927)) (lf 12819226791) (lf 5839167561) (lf 140754200477928)) (node (node (lf 14161191059) (lf 100067638165556) (lf 14161191059) (lf 14161191059)) (lf 135801968320663) (lf 122609976598687) (lf 3187075)) (node (node (lf 846763051944411276) (lf 15033172052) (lf 846763051944411276) (lf 846763051944411276)) (lf 12752224432) (lf 57731139051561) (lf 3227973)) (node (lf 8486285992611741450374) (lf 14832738501) (lf 9372026984762365821102) (lf 3252619))) (node (node (node (lf 1122313) (lf 11274616867) (lf 1122313) (lf 1122313)) (lf 16174686383) (lf 14967070875) (lf 68726792364093)) (node (node (lf 99516339626117) (lf 13087719478) (lf 99516339626117) (lf 99516339626117)) (lf 12819325083) (lf 140752589652176) (lf 3440913)) (node (node (lf 53328528777233) (lf 138552827412566) (lf 53328528777233) (lf 53328528777233)) (lf 55531042054213) (lf 1080992019110461608) (lf 3391829)) (node (lf 128104984289447) (lf 13893165199) (lf 9445818464106941382832) (lf 3359103))) (node (node (node (lf 9887797121270329483268) (lf 15033720928) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12550840499) (lf 139103322218715) (lf 1720444884831944766)) (node (node (lf 14429642887) (lf 1597524) (lf 14429642887) (lf 14429642887)) (lf 12685058205) (lf 9003074083391570215076) (lf 3211559)) (node (node (lf 55528894341157) (lf 139653278580836) (lf 55528894341157) (lf 55528894341157)) (lf 118211393151111) (lf 62129722662957) (lf 3408225)) (node (lf 1925295) (lf 132506252353681) (lf 2023635) (lf 9664364560)))) (node (node (node (node (lf 2483200005) (lf 117658213859356) (lf 2483200005) (lf 2483200005)) (lf 15906349229) (lf 6376054855) (lf 17114783959)) (node (node (lf 114910844559497) (lf 11274879016) (lf 114910844559497) (lf 114910844559497)) (lf 1098981675319459988) (lf 123710025195735) (lf 141304224751857)) (node (node (lf 102815008776339) (lf 688200) (lf 102815008776339) (lf 102815008776339)) (lf 12819292319) (lf 57731273498665) (lf 3408183)) (node (node (lf 56628540203047) (lf 139654889193596) (lf 56628540203047) (lf 56628540203047)) (lf 1794243) (lf 62129856897071) (lf 3285391))) (node (node (node (lf 4765048839) (lf 13087522846) (lf 4765048839) (lf 4765048839)) (lf 16040583343) (lf 8120885321) (lf 8389615707)) (node (node (lf 1220629) (lf 12080283700) (lf 1220629) (lf 1220629)) (lf 1107986125593821334) (lf 1843297) (lf 3293443)) (node (node (lf 1302559) (lf 1925204) (lf 1302559) (lf 1302559)) (lf 17181425840) (lf 66527500509225) (lf 3375433)) (node (lf 31338833174565) (lf 15906480269) (lf 13577312605488510992464) (lf 3449251))) (node (node (node (lf 40134926016521) (lf 12214255651) (lf 40134926016521) (lf 40134926016521)) (lf 16174686381) (lf 1810525) (lf 14020088513050138345532)) (node (node (lf 47832446984211) (lf 123157516910646) (lf 47832446984211) (lf 47832446984211)) (lf 1548349) (lf 1876069) (lf 3375389)) (node (node (lf 417827) (lf 15033262176) (lf 417827) (lf 417827)) (lf 55531042021381) (lf 1925227) (lf 3539285)) (node (lf 128104984289417) (lf 1712209) (lf 1007667) (lf 3473791))) (node (node (node (lf 112711552868493) (lf 15436374118) (lf 112711552868493) (lf 112711552868493)) (lf 1482805) (lf 123709890863261) (lf 141304358756543)) (node (node (lf 118209782210711) (lf 15033983072) (lf 118209782210711) (lf 118209782210711)) (lf 16980091037) (lf 13208364209916567371814) (lf 3457321)) (node (node (lf 95119098552453) (lf 136354877866086) (lf 95119098552453) (lf 95119098552453)) (lf 44535120453701) (lf 68726792429645) (lf 3342691)) (node (lf 1417261) (lf 5839167571) (lf 2056371) (lf 126453501706256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26862238443123d 0x268e49a843d126d 0x268c22184391291 0x18c03380149347) (w 0xae42fc82c0934b 0xa5c2f8829e8573 0xb0613a82bc852f 0x60606b8181052d)) (q (w 0xc4c4d3c63d0ced 0xc6c19281fc9353 0x26b63e687829357 0x17ac33549af8f46) (w 0xbdc14d466b8cde 0x187c25a84288cdf 0x26ce3ec87609363 0x26a24dac7d90e39))) (q (q (w 0x1f343e549b78926 0x19644ddc7771373 0x13cc2f684f8937b 0xc440ca82a489e7) (w 0x1bcc383817b03d6 0x1ad435c86b70d76 0x180c28844f98002 0x166c33a46f38bf2)) (q (w 0x17dc2fe8682937f 0x4f416a81249383 0x177c15341398272 0x1b2c3ee87250cee) (w 0x270e3b187670d92 0x271625684a30745 0x271e25584a10745 0x38c4e4c26b054d)))) (q (q (q (w 0x33c06a80149397 0x10b4311837c939b 0x1f643eb49cf8856 0x19dc4e9c7c913a3) (w 0x18f424d89d58cba 0x3a4077801493af 0x10ac2fb843081d3 0x27664dc87a28857)) (q (w 0x19924edc5bf0cb2 0x233c46886090d46 0xbe4351866693bb 0x277e4a189450c12) (w 0x278630686111335 0x278e35186af12cd 0x18cc4f2c5f30cc9 0xc8c0fe49e78d46))) (q (q (w 0x136427e49e98632 0x1b863e686e093d7 0x27b63eb87d90f71 0x27be31986151265) (w 0x18de31c85e90c6d 0x18e636787ad0bcd 0x1c524f8c69d09a5 0x14842e249f38f7e)) (q (w 0x1e4c3d4876493eb 0x27e64da871093ef 0xa1a3abc7cd0ead 0x1b3c38849fb858a) (w 0x1de63bd877893fb 0x18ca4ffc6270579 0x1efc3ac4a018c12 0x280e254842c8eb3))))) (q (q (q (q (w 0x7f2502c7d90f91 0x26ac4a34a0784b2 0xd02504c86f127e 0xefc3364a0b84c6) (w 0x283e38e82a4941b 0x25624fdc26b13f5 0x1e82508c6150c32 0x28563c68a138fb2)) (q (w 0x285e306860911a1 0x19aa50cc61b0c69 0x1b2c3724a1b8b0e 0x287e3048942943b) (w 0x1e8a510c611117d 0x1dcc3a84a238f9a 0x28960f5838f0e12 0x2484513c6190c65))) (q (q (w 0x6a415f4a29925e 0x28ae30d86328353 0x28b6497860d1179 0x1c2a517c327067d) (w 0x10ba385c1eb0d86 0x1f343dd4a318bde 0x188415e4a338e26 0x28de2f184e6946b)) (q (w 0x28e618186110cd1 0x22fa51dc64d03f9 0xafa51ec81d01a6 0x83c0fe4a3f8be2) (w 0x290e3e687129483 0x291644689150029 0x120e241858b0cd5 0x162e3ae877b0e31)))) (q (q (q (w 0x7f2523c1a50571 0x179420c43298652 0x1dec3ae4a498512 0x292e3df87bc8ebb) (w 0xc8c18c821503f9 0x2936254842a8647 0x1e04527c7d90f19 0x17dc30282be94a3)) (q (w 0x2946528850294a7 0x7aa52ac0b3028d 0x18543194a578e12 0x296e23f89c694b3) (w 0x1f5a52ec45f09ad 0x297e33a8a139426 0x199251cc4811471 0x98c19f4a618be2))) (q (q (w 0x3dc076801494c7 0x299e069811094cb 0x20fe41a883f0029 0x29a607980f701da) (w 0x21cc47d80e91089 0x3a44214a6994d2 0xafa535c8f710de 0x5940b388610c4e)) (q (w 0x3d4075801494db 0x29c617f834094df 0x1f3a539c3751241 0x1efc3e74a7593e6) (w 0x29e653a865c94ef 0x131253dc46d0cb9 0x110449a4a7d82ae 0x2512540c92114ff)))))) (q (q (q (q (q (w 0x22fa541c9310882 0x196a542c8bd0882 0x26d43e44a8793a6 0x236422088da9513) (w 0x275631e89d49517 0xc1c33f84891266 0x19fe07c82bd139e 0x24e435685731281)) (q (w 0x2a3632e865b08ce 0x15cc2f1838b09d1 0x14dc4a08283039e 0x247c49c86ad02e6) (w 0x19fc1358a8a89d3 0x119c49281730506 0x1c543c284e90882 0x1f3c36386c90df6))) (q (q (w 0x17c42f78a8d0f96 0x2a143048a830c16 0x105414344e98c1a 0x1e1427284eb0bc6) (w 0x19643e786c90e2a 0x1ab449685730a62 0x1104233892502e6 0x8dc11783368cff)) (q (w 0x34406680148d93 0x6d407c810b0e2b 0xba433f881d0d92 0x64c0b284e905be) (w 0x1824541860b0376 0x251a274c60d150a 0x1a5c499467f8d2e 0x4c2546c67f0882)))) (q (q (q (w 0x206c372815305d2 0x29406686cb00de 0xfe400a806d0fa6 0xe5405f80270cb2) (w 0x12ec085810f0ae6 0xccc49680951082 0x119c49286ad063e 0x1312037c4bf0882)) (q (w 0x20740a9846d137a 0x15cc0138015019a 0x210c085810f07ce 0x24e4356831f1282) (w 0x273c244806f123e 0x2a2c07c81b1057a 0x2a1431e84e90586 0x1824306860b1506))) (q (q (w 0x59430b85ef0be2 0x18d454686710376 0xdd4029834f0c2e 0x2282037c50b1502) (w 0x13a644f83f98882 0x24c00a830714a9 0x122403580690cee 0x3cc4e7810b021e)) (q (w 0x1f5c4db88410127 0x15cc32c87c90d9e 0x2a3431e86ad125a 0x1b2e2208467124a) (w 0x18f44db80931085 0xb9c1718a248127 0x168c2d0846b08c2 0x1f242df86590cb6))))) (q (q (q (q (w 0x24c3eb86cf0f42 0x25041f385730a5e 0x21b4546863d0d5a 0x24e448f893d11ea) (w 0x6ac0d38a8b0d96 0x182c5418a8509d2 0x18d42f786090c1a 0x14c0b2834f00de)) (q (w 0x185c2858a8106ea 0x1bea037c50b0c6e 0x72c049c7130f9a 0x1b9606881108d97) (w 0x10d4389c43b123d 0x1652037c06f137b 0x1b343b449cf8772 0x1d8a3b4c727084a))) (q (q (w 0x19243414a558f7e 0x1c863df87209503 0x19dc1528a8d8fba 0x2a463db86b8951f) (w 0x181a549c0010e0e 0xc040fe4a958ca6 0x1bf63df86fc952f 0xbcc54b4a998f4a)) (q (w 0x4548874e85e7 0x1f2c32e4a91871e 0x26ec32e46c78d8e 0x2a6e1358282952f) (w 0x117254ec2750539 0xa9208ec11d08f6 0x5cc273447b84d6 0x1b0636186c0953f)))) (q (q (q (w 0x13d410a85cd139d 0x7a60c184f103d2 0x72a2e6c77b0ecd 0x7f2361c53102e6) (w 0x18f432c49cf84f6 0x2a8e1898a8e9543 0x139a552c63d0926 0xcea553c1730a6e)) (q (w 0xb7c19e4aa9862e 0x23842b988e89557 0x194632881fc955b 0x27a2557c77b0e8d) (w 0x2ac61a0833f05f6 0x1f3a559c60d0c61 0x1ae40004ab58eb2 0x283a35dc6bb156f))) (q (q (w 0x182c27746cf8d9e 0x8dc1178338941f 0x175c1d985968673 0x15cc4964ab98ba6) (w 0xd5c4624abb924a 0xd5c46c4abd917a 0x273c15e4abf91c2 0xa624e7c1650362)) (q (w 0x1b343804ac184ea 0x2b0e36687268e03 0x7f2562c2790029 0x2a9c4574ac7834e) (w 0x1b3438d4ac9925a 0x2b2e13080a88d9b 0xd661af83591249 0x2b02549ca9303d5))))))) (q (q (q (q (q (q (w 0x1c1c0f54acd8312 0x2b462f182a4959f 0xe3a569c5db09c5 0xbb40fe4ad58e9e) (w 0x2b663d487a695af 0xa6a56dc9ad0df5 0x85c14d4add8062 0x1d163d4874495bf)) (q (w 0x2b861f383ed0fe9 0x2571c5df0ced 0x25d235ac6b70d6a 0x1ade3058a1702e6) (w 0x1bfa4d9c9b30e21 0xb7c19b46ff8f52 0x2b9e190868495cb 0x1a12328c56f0ca1))) (q (q (w 0x9ac15446498c92 0x2bae249884295d3 0x275a576c313109d 0x14dc0e74aef8626) (w 0x12242164af182e6 0x1ec0524af381b6 0xa142ef865c95eb 0x2be612e80a495ef)) (q (w 0x1be257dc0670145 0x2bfe38e8afd8fb2 0x522580c0bf0215 0x15cc32c41498166) (w 0x2a961358aa49607 0x2c162bd82e70cb5 0x2b5a583c60d0c69 0x284c2e04ad785ea)))) (q (q (q (w 0x168c1238b098ce6 0x2c363ec87809617 0x1392587c0f10579 0x2c4e1438b118bc6) (w 0x1ccc3df871b0f0a 0xa1a58ac7d50f9e 0x139427585e3082e 0x1f2438887810cb2)) (q (w 0x105e2b9853102e6 0x2c5e2eb83b30ba5 0x1f2c27582810cb5 0x8e404a4b198f06) (w 0x2c76107818e9637 0xa6c14c834101ae 0x83c1a040d785ee 0x2c7e14d8031031e))) (q (q (w 0x19ea52fca5f0b81 0x2c8e27e8b218bb6 0xcfc19d825515ad 0x199c2768298964b) (w 0x18dc31985f30bf2 0x9744d544ed8c1a 0xa62593c33b0682 0x85433385ff041e)) (q (w 0x2c7c0c489e89653 0x19ca595c2990676 0x4645124b2d8b36 0x2c343eb4b2f822e) (w 0x2cc650985c4961b 0x1efc3ee4b338ce6 0x151c3558630966b 0x13742894b378c2e))))) (q (q (q (q (w 0x22da59cc6170a86 0x2cee2f8860d0576 0xcec11a821104cd 0xc7c45b4b3d867e) (w 0x2d063578a26967f 0x29dc3c24b438c1a 0x2d1e275865b168b 0x23025a4c4a50851)) (q (w 0x2b745604b4b9682 0x127c2144add84ea 0x10ba5a7c40b169b 0x2d4631380fb081a) (w 0x2d4e1a0820f052d 0x2d562ea85090bb1 0x1a7432e863d1339 0xbe44c78ad696af))) (q (q (w 0xbbc17d81fc96b3 0x2d76257868696b7 0x4dc09e84790249 0x1e3209bc3410426) (w 0x15cc27f865b140a 0x63c14c4a0589b2 0xa625afc1ef04ee 0x14c15f4b61963e)) (q (w 0x121c2674b6380a2 0x2d9e1ea85b696cb 0x14c42b9859b14bd 0x2da631e86b1132a) (w 0x2dae2d285a71449 0x1e442e087bf0f49 0x2dbe11b81b696db 0x2dc63028a53057a)))) (q (q (q (w 0xc2c18884951449 0x19cc1e283a90af6 0x1f742e285c10cea 0x1e443ec87bf0f42) (w 0x18f40cd85050f1a 0x2db427f43a98b36 0x2dce022810e96db 0xafc15e8b6316dd)) (q (w 0x6da5b7c0f9085e 0xafc15e823716e6 0x18f42cd8a0496eb 0x166c2b98b6c940b) (w 0xa414e4b6d89b2 0x26a25bbc0d50222 0x2ddc0744b798936 0xab42f2842496f7))) (q (q (w 0xab23b2c7230eca 0x1f74391867b0bbe 0x1e443c987bf0f52 0x13944d785c096fb) (w 0x2dfe02089cc935f 0x27a45c0c257067d 0x2e0e59582f515ae 0x29225c2c6af0c6d)) (q (w 0x292606482e908e2 0xcfc1a0831d16b5 0x7f45ad8aa8970f 0x2aa65c3825f04ae) (w 0x2e264f482f51655 0xc4c071849b0ec9 0x178c39382ac8ecb 0x2df43f084ff0e66)))))) (q (q (q (q (q (w 0xc4c071849b16f2 0x2e3625181229717 0x33c119814f028e 0x2e240858b8f867e) (w 0x7f45c5884116f6 0x1abc49888f31256 0x166c2fc85e90a2e 0xbdc17682f510d6)) (q (w 0x21025c8c8bd05f2 0x24c44958b2b1716 0xa640b18b1f09da 0x1abc2cd8b91117a) (w 0x2c7e2fc85e90a2e 0x2daa5c8cb7d09fd 0x544224812d022e 0xfbc1f987f50746))) (q (q (w 0x15fc2c085d507ee 0x1f2436f865f0ae2 0x18f4494886911e6 0x113608c844c9727) (w 0x2ad620c8ab50cbd 0x1e125cac35d0afe 0x2d142724b978f7e 0x2e662c0816f0cbe)) (q (w 0x9c42268b9516d6 0x1f6438e876b055a 0xffc2388b911726 0xcfc05f891f047e) (w 0x126c0c78257053a 0xbd456b831301c6 0x210426c881b05be 0x18f449280d716c2)))) (q (q (q (w 0x24a4498854d1706 0x6ec496886b10d2 0x2ddc0cd85170d5e 0x1da5c9c5e90bf2) (w 0x4b420c801d02a2 0x1b4c36f8755025e 0x1c0c3b587c50fb2 0x2dac0f58119089a)) (q (w 0xa640b18b60803b 0x2e4c03bc2f909da 0x17e42f486af0376 0x2c7c097c8bd1256) (w 0x66c1a381bb06d6 0x17541fb87f88da7 0x197c096857102a2 0x1ca43ec87c90dbe))) (q (q (w 0x1dae1388117059e 0x10642bf840116d5 0x18f43e487550cbe 0x139456d81cc9727) (w 0x2dac02b81750afe 0x374200810f0002 0x66c15685e701b6 0x2e6e31e831309b2)) (q (w 0x2e545b584970039 0x1c743d68b9b0bca 0x1edc35c8b930fb2 0x11c45cc81eb0e0e) (w 0xe3a00ec4d90c7a 0x197c20c857f0802 0x1e343ec87c90eaa 0x1dcc3a8801d09fe))))) (q (q (q (q (w 0x2e643b581eb0e12 0x8fc49a847106ae 0x18f414e833f017e 0x255c0c7822104ae) (w 0x2b5c40f84d90626 0xdb416f82f905ea 0x35c4a5884506d2 0x15345c18a2916c2)) (q (w 0x145c35786290376 0x2544439819b068e 0x2ddc30c894f10e2 0x1712383c5e90bf2) (w 0x1f2c3e687a3070a 0x7341c385c4870b 0x1f5c3ec86f90f42 0xa64183816b0cea))) (q (q (w 0xe1e2fc85e90676 0x24d423883850cb9 0xe1c16f82f7103e 0x145c314863d1452) (w 0xe162cd86190bd2 0xe1e17c84ed16c1 0x1c1c4a9838512ae 0x6ec36988731182)) (q (w 0x18642fc85e90d5e 0xdac49943858336 0x2e14161838512b2 0x26ba1c2c6190c2a) (w 0x13645b68573037e 0x15c433346d38b36 0x23741b588d88e0f 0xe1630d8619070a)))) (q (q (q (w 0x236c4d7c43711b1 0x2cd659a87909727 0x186c30c8b9311b9 0xf7c24484d49737) (w 0x2e7e17c84ec973b 0x2e762e28b9d0ce5 0x2c7a599c63d1665 0x255c4ef8b1f886e)) (q (w 0x17a431489dd13ce 0x53a4eec6190be6 0x2e24087810b16fe 0x24643b2885316f6) (w 0x255c4688891131e 0x2d2c58f88be93bf 0x131c4ef866705f2 0x17cc2f486af13ba))) (q (q (w 0x1e4c3d486190bf2 0x1e841ef85c30ae2 0x166c282878d0fb2 0x271441c44c78a2e) (w 0x155c5cf88bb1196 0x1ea42dd86af0eca 0x145c2cd85050f26 0x21cc1c388c093bb)) (q (w 0x17a4357847d13ba 0x13da4eec6190bf2 0x42c1dd83b70522 0x155c5bd8b2b138a) (w 0x263c48c876510a6 0x27744ab88d11122 0x1ea426384d509ae 0x1abc2cd85050f26)))))))) (q (q (q (q (q (q (q (w 0x17e42fa85e90a2e 0x267a263c5bb0c32 0x1abc4698895070e 0x17a43578076870f) (w 0x97c4f440778bf2 0x7f24e2c33b0682 0xbf417889e91702 0x1ea43b28839138a)) (q (w 0x231426c85030f26 0x232c5a588cd0a9a 0x145c357807710ba 0x1ea43c940778bd2) (w 0x13643b2850313bb 0x15345c1897510a6 0x23444cb8891131e 0xe1c263807712ae))) (q (q (w 0x17e42f485170d5e 0x24e203bc6190c2a 0x13640978387886e 0x1ea43c985030696) (w 0x131e0cd85170eca 0x15fc200849d071d 0x1d4432f84190cf6 0x1dcc3e487550fba)) (q (w 0x1e4438487d90f7e 0x140c0f5801d0f1a 0x136401b876b1732 0x252c4e6847106ae) (w 0x23ec49a881f1452 0x131c43888f9129e 0x186428b86290c7a 0x2fc16f80d70336)))) (q (q (q (w 0x2d8417a818f053a 0x17a45bb854d0376 0x8fc18382210bf2 0x763578257067e) (w 0x27bc01bc437128d 0x254456b40d792b2 0x2d8406b84c7003a 0x185435781bb0a9a)) (q (w 0x762f485f90c32 0x178c2f087690559 0xc4c3d487930a06 0x2664071849b0eca) (w 0x185428b801d12a6 0x2b5a00ec19b0c32 0x42c17b82ed171e 0x213c5bd8b2b1712))) (q (q (w 0x210a3aac9871222 0x1e4e4208769886e 0x10dc49f49df908a 0x254458fc92b13cf) (w 0x1d544ef8b831657 0x186435781bb003a 0x2e7200ec5e90bf2 0x1f643df87a10fba)) (q (w 0x166c282878d0f22 0xdc49947558c7a 0x277e21b8932806f 0x1d5401bc03712b1) (w 0x185428b86af003a 0x21ba00ec19b0c32 0xea40978755886e 0x2194441889510e6))))) (q (q (q (q (w 0x185428b801d02b2 0x10dc45f401d8c32 0x2d2c46983a9025e 0x7442d88b91192) (w 0x2e6c0cd82c300ee 0x6ec2f48615070a 0x135200ecb850a2e 0xf7c46080778952)) (q (w 0x139c0e2838d086e 0x1e343ec873f0f02 0x231426c8abd0a06 0x23042548428870b) (w 0x2cea5b0c36706d6 0x18340c9819b167e 0x182c2f78b61070a 0xe1635786330c1a))) (q (q (w 0x129c45b89a911a5 0x230426a8b6f0912 0x7141c6843707be 0x1cfc3c087dd09ce) (w 0x1e343c887d90f7e 0x136455e885d0376 0x2dbc46041c5918a 0x140c0cd88b7086e)) (q (w 0x136442e81bb038a 0xbac5cc41c5918a 0x1db43e686ea9677 0x100408c844d0282) (w 0xb2c0a88b3b16d6 0x97c13281fd0fda 0xeec2ea881304ae 0x135c2cc845f08fe)))) (q (q (q (w 0xc4c1d283f31722 0x66c46983a30c7a 0x129c24f84a501b6 0x10a421788b70912) (w 0xd9c1b588c116de 0x13641c28839038a 0x232c42d88b91192 0x285c462885d1176)) (q (w 0x182c2f885ef0376 0x46635786330c1a 0x20544078b6f103d 0xe1607c8a6c838b) (w 0x129426a476d96de 0x239c1d18a6d87de 0x237259fc76d11ae 0x2d8643989511552))) (q (q (w 0x2dfe1f9847f09ad 0x2e0e24f847909a5 0x7145b08b7f167e 0x1d6c38b8a49086e) (w 0x5cc55387870f52 0x71616181bb06ae 0xcfa52ec3df14b9 0x2cfe19086850b92)) (q (w 0x2dbc5b0c4371295 0x7145c4c87b11c2 0x71616181bb0aae 0x2dbc5c7c43712ad) (w 0xb0c0dd88ed1122 0x7f418b82ba9733 0x2e6e12b825f036e 0x2e640e284d91711)))))) (q (q (q (q (q (w 0x17bc28b81190586 0x182c2ab86090be2 0x4660dd86af0c66 0x1bb404d812b0281) (w 0x1d8c3ec87bf0daa 0x1b5204dc1510ec2 0x50404c86e90fb2 0x7ac1c78117011a)) (q (w 0x1dcc3db87090e9e 0x67400086bf0d72 0x1e32095c151032e 0x140c0e681c595fa) (w 0x26c21284070256 0xf7c1fb87f700be 0x117c239846509ae 0xdac43688f5127a))) (q (q (w 0x10944d982888137 0x4ae203826f0182 0x179c2bf826d16d5 0x1ecc32f844d1646) (w 0x1f243b787dd0f2a 0x1d9c3ec87bf0ef6 0x136421287610ec6 0x16e2239c49b0c7a)) (q (w 0x1b5626a85d507b2 0x7f40ff809b13ad 0xc5c18e82df103a 0xcfc1a08b87060e) (w 0x210c00b8b9b0936 0x3c453780f5128e 0x2dd459f893501b6 0x13640b988db16de)))) (q (q (q (w 0x22fc4a289390586 0x46443788f7127e 0x2e1428b81bb0aae 0x18242f885ef0bd6) (w 0x74319860d0c16 0x27f43d6409b8d5e 0x413785e70512 0xe3c3a787b70d72)) (q (w 0xfbc1f983a30892 0x11cc36a836f06e2 0x3240ff821f172a 0xb7c40d81fd08e2) (w 0x2e1c1838317063a 0x2e6c31e833f0682 0x24cc1ff8841002e 0x36c0788a6f01ea))) (q (q (w 0x2dbc5ba8b3f1242 0xb0c26c817311b2 0x23cc4348929124a 0x28b4435893111e2) (w 0x17ac28b86290376 0x182c30485f10bde 0x1abc319891f1256 0x18cc30581bb0aae)) (q (w 0x3d40db44738d5e 0xaec15e8165045e 0x23bc16188d28d73 0x285c16188ec8dd3) (w 0xb0c46247098c12 0x22c597476191c2 0x1d9e23889d68ec7 0x22c549478d85d2))))) (q (q (q (q (w 0x50c08b81150112 0x11ca3cac1510282 0x765c2801d0136 0x249a04dc5730cb5) (w 0x182c2ab47ad886e 0x10dc4a647b38c66 0xb0c471876d1367 0x17bc2f8860d118e)) (q (w 0x24ec49381bb0c66 0x18644d949fd8d5e 0x26ce49d892713fa 0xd9c28a401d803a) (w 0x170c1c681930b32 0x27f602f83eb039a 0x18f432c8a5d0b8d 0x135452d84d694bb))) (q (q (w 0x271c2cc868294b7 0x296c1ef83f50b86 0x27f43f78a5d0dd2 0x1d6c38b8a49102a) (w 0x1bec3a087a30f9e 0x1e1c3e687bf0f52 0x2ab427587830f0a 0x236446b88e7157e)) (q (w 0xb0c0b988db11d2 0x10dc46049c78ec2 0x134c57ec4a714b7 0x141c2148a5a9647) (w 0x269a59fcafd0d06 0x134c19d8489060e 0x196432d845f05be 0x1e9c3d487d10fbe)))) (q (q (q (w 0x2cfc374863d0b8e 0x12a452d47a78a2e 0x1f343ed89a91072 0x15cc31e86590f96) (w 0x2bf43744b3f8912 0x135426b845f167e 0x28b42b987a707be 0x271c45f88cd116e)) (q (w 0x145c31487090ec2 0x17ac31b85430a8e 0x18cc30685ef0bda 0xaea3d3c6170d5e) (w 0x142619086850a12 0x18a445f8a5b1459 0x15cc5a349c78c1a 0x252c0b98afd86ae))) (q (q (w 0x2cfe16f863d086e 0x2cfc5a3c43712b1 0x2dbe21b8952967f 0x2c441444b3f967e) (w 0x1ccc3df871b0f0a 0x196c06487d50f9e 0x5cc5ad863d1036 0x24944958abb1266)) (q (w 0x13aa38dc2df167e 0x1e140e685c70712 0x1f343df86fb0f46 0x18f432d87cb0f9e) (w 0x247c4a381730ae6 0xb7c38d89411272 0x25145c789308713 0x214a1c4c3890e37))))))) (q (q (q (q (q (q (w 0x2cfe4ab899f0936 0x171a3c9c49b0f25 0x2d1c4994a239446 0x3e41c489c6968f) (w 0xaf40c981650362 0x151c28b833b0576 0x1e9c28486090a86 0x18dc31985eb0be2)) (q (w 0x2e1a1c4c6170d5e 0x202441889c784ba 0x1d6c38b89fd1492 0x1ea437d87410f46) (w 0x13ac3c187870f9a 0x5cc1ab857303fa 0x24cc4bb88951326 0x29724fec999128e))) (q (q (w 0x1e143d187bf0f9e 0x15cc58c84eb0f9a 0x1e1631e817306ae 0x25ba4e3c9c703f9) (w 0x197a58cc9870f0a 0x29225c4c4eb168a 0x10625ccc75b0e2e 0x1784144858b8b16)) (q (w 0x1ea43c38ac90bc6 0x20ac23880c91732 0x6ec0b983570f0a 0x10bc28582be9593) (w 0x24925cec0f91737 0xba45644b9f96c2 0x1e144e38ac99056 0x275c4904ba19632)))) (q (q (q (w 0x271c40d82e908e2 0x2e7c5d0892b1082 0x269c1748a869743 0x271c2b9849b103a) (w 0x250449c89351086 0x271e31e8ba1127e 0x21bc444878510d5 0x1e8452e4ba190f6)) (q (w 0x269c3eb87d90f92 0x24844208a5d8936 0x1b23c2c7850ae6 0x42c15f8045004e) (w 0x2b244964ba3821e 0x284c2e347858f0a 0x1e4c1f589a71593 0x247c49a87f70ae6))) (q (q (w 0x14523c2c7851282 0x24341cc834f0b6e 0x7f45ad81368f27 0x24fc58c892a974b) (w 0x24945b089389633 0x1c545d247858f0a 0xacc3c98b190f0a 0x271c5d180eb01ea)) (q (w 0xc1c0dd89fd1742 0x1c6c18e8317063e 0x17b42a185470a2e 0xe242f585090c12) (w 0x17bc2f887a7173a 0x185c35786370c66 0x20e42b98a5c8e2b 0x233446288c111a6))))) (q (q (q (q (w 0xc7c5ce8715142e 0x1e9c2848389060e 0x17ac2f785f10c1a 0x18cc28b85470a86) (w 0xe2630b86af0c6e 0x42a38ac7a90f0d 0x18d23c2c10f004e 0x185c2a187938c16)) (q (w 0x271e2a386368f4f 0xfac51149fd8d56 0x33c4d24a238f96 0x7252ec10f0216) (w 0x8bc19f401d8712 0xbd456b89e90713 0xd0412e89e89633 0x2441214ba18676))) (q (q (w 0x2b5c58c89e904aa 0xd02048cba105ea 0x97c0fe4243842a 0xcec1a08317063a) (w 0x2e960d882ba9633 0x7f23deca770f79 0xc8415d4a77862e 0x2d8c00a4ba78c42)) (q (w 0x10c62168431016e 0x2ea60138029052d 0x6dc00780f514b9 0x10e45224bab84ce) (w 0x273407c88f711f6 0x2eac31281b30582 0xa6c10780d5019e 0x2eae0dd82751582)))) (q (q (q (w 0x6d45d6c04f16e5 0xcdc19d86b11756 0x2b5a364c1bb0d92 0x23ea5d5c9cd035e) (w 0x10e44a84baf8872 0x27340d78ad71763 0x6be1608627175e 0x235c5d9cb731399)) (q (w 0x2eac46d41af835e 0xb1c0d788f7127e 0x6bc5b98a44835f 0x2eca0d7c0cf01aa) (w 0x1a743294bab921a 0x8bc15b833f0c0e 0xe7c1638ad711ae 0x2914486835106a6))) (q (q (w 0xa3c0d7804f139a 0xbb417c80d5019e 0xe7c54a41af8d92 0x249a303c35106a6) (w 0x29ba329c53f0a52 0x7dc3038a9596ee 0x2a525dac2b704ea 0xbe45da8ad7121a)) (q (w 0x1a1254ac27505da 0x8bc56b86510ad6 0xadc54a869d067e 0x236254ac10b05ea) (w 0x2ede46d8bb5888a 0x255254ac2c7152a 0x2dec532885116f2 0x2ee648a828d0052)))))) (q (q (q (q (q (w 0x15c42b984f712e5 0x24bc29e83eb0b8e 0x544d2802b100a 0x2ee414e860304f2) (w 0x1f2c3e687a30fb6 0x4444a1847116ae 0xbe44cd891505be 0x1ac44ca82f7105a)) (q (w 0x13c3e5c69d133a 0x2b5c117833f0216 0x29bc0854b579316 0x149450289730316) (w 0x9d40d8829d12fe 0x26544ce8b5711d6 0x8bc19f86b10d3a 0x262c48a899b15ae))) (q (q (w 0xb7c17c81af152a 0x6d20d7c1930d92 0xa6c0838275008a 0x1aa45b4899a8d93) (w 0x83c0c4834112e6 0x13c0da4a9592fe 0x199a5abc2370566 0x2dcc0da4b698b0e)) (q (w 0x2dce0dd8b57046e 0x15bc2b48667131d 0x2b041a0820f03fa 0x2eac0fe4bb996b2) (w 0x1b245608341041e 0x2ef602289cc9777 0x2b5c4868bb30215 0x166c49d4bbb9776)))) (q (q (q (w 0x181c5d94bbf9282 0x1aa419886c91756 0xc8418b82b51776 0x8dc5ab8b7304ea) (w 0x254a0d7c1bb035e 0x1aa435889570da6 0x83c0c483411296 0xc740fe8ad71582)) (q (w 0x2b0215ac951062e 0x262c0fe8ad7152a 0x181e18e8317060e 0x1b264c582c711cd) (w 0x290251cc6a91471 0x83c14f4a418462 0x290254ac2f50682 0xd0414d829f04ee))) (q (q (w 0x3e447d8a6e853f 0xad629482b496e7 0x256415a86251299 0x2dcc15c82bf0c4e) (w 0x2ee215ac275174e 0xc7418b86550d52 0x2ece21f891e9757 0x10e447b4bb98872)) (q (w 0x2ddc5dc82b49777 0xfc405142b584ea 0x21c024858704ce 0x4144e6818f0746) (w 0x11f423b8231042a 0xd0419d829f0532 0xbe451c86690cce 0x297413340498d52))))) (q (q (q (q (w 0x2d7c02486670b0e 0x2ca40fe827705b2 0xa7c1a080d50462 0x23b4024c2f90676) (w 0x1244cd4a3991ae 0x6ec51c82c7122a 0x266a024c01d0d92 0x12435488ed058e)) (q (w 0x27642e34049803a 0x10dc4aa4a398cb2 0x14525e1c9431783 0x188c2cc836509ba) (w 0xe8c2cd83c112fe 0x129426584c91666 0x2f0c2158489093e 0x28e42b889150106))) (q (q (w 0x11c4402892f07d6 0x267431e8943105a 0x20e35889950d3a 0x17e4302842f1785) (w 0x11c17a81890532 0x25cc309810f139a 0x20141f58a390ae6 0x20b4238891514ba)) (q (w 0x18f4085894301a6 0x1ac44ca869d133a 0x273402380450106 0x43c3c28a5d01a6) (w 0x24ba041c9150216 0xf0653283659786 0x1f2a5e1c91501aa 0x2b123e5c1110086)))) (q (q (q (w 0x1f2c562c29b1752 0x24545e181110086 0x2b123e5c61311d6 0xbdc0698a670086) (w 0x1f2e00e87ca958b 0x255432c89d316f1 0x3a4532847110a2 0x44441680d51286)) (q (w 0x2f1631e891514ce 0xa5c5bc82df150d 0x2de60c7895510a2 0xb7c4028a230cb5) (w 0x2de2511cba900ce 0x24bc51180e914ca 0x25cc2b9863d122a 0xcb419b4b79820a))) (q (q (w 0xa5c5d4820f01d2 0x2de40f681ef05ea 0x25cc2b98bc5020a 0x23ac48a81bb0f96) (w 0x744ce86b1132a 0x20c49740e98d3a 0x20e00e86c901d2 0x20c074c53d125d)) (q (w 0x20e358801d132a 0x20c107c2c7176d 0x1f2e21b892e8107 0x2f0e0888bc3021d) (w 0x2f0a58ecb1d052d 0x30c55b4bc3803a 0x2cbc3a7812d0f6e 0x15fc0468089071e))))))))) (q (q (q (q (q (q (q (q (w 0x1b8c32f80990b02 0x1d0c3df87cf0dae 0xfcc243838d0892 0x109c26a84d307be) (w 0x11c40a8865506ce 0x180c14e408986ae 0x188c28a40998bda 0x18f42ac80890187)) (q (w 0x26ac11f899d1572 0x195412b833f16ae 0x25cc44589131312 0x2264978221105a) (w 0x26ac3458235067d 0x2652213c61f094e 0x26744a1808916f2 0x15c0798851084e))) (q (q (w 0x2b5c17a82f705be 0x1a2422881228113 0x267425784d3029a 0x8d4119899516f2) (w 0x40c4f4833f04ae 0x24bc29b80990112 0x5c0148067100a 0x41447581bb000a)) (q (w 0xbb417b89730086 0x165a044cad705ea 0x5362ea84d70776 0x8fc0a683f700d9) (w 0x1a12119c257067e 0x109e4d5833f046a 0x26542988b79133a 0xa742f485eb0466)))) (q (q (q (w 0x22400a818f04f2 0x19540dd82f515ae 0x10c08288eb122a 0x2ea458e408992e6) (w 0x4140dd80890682 0x135c22784868113 0x11462c485cb09aa 0xeec2cbc3b309ad)) (q (w 0x13dc27a84510b2a 0x184c014802b0132 0x17541df808688a3 0x8fc03683f7014a) (w 0xefe12b833f047a 0x2cba2e5c6c10001 0x544096813100e6 0x24bc21b89428d83))) (q (q (w 0x2a5422883c08daf 0x4140448613158a 0x245404186550d92 0x10aa044cbc3003a) (w 0xe8c5e083c1893e 0x1d0e48a83ef07e6 0x95c19f823f0ba9 0x12f42f48a308e9f)) (q (w 0x97c0fe89ab16be 0x2b5c19d8341138a 0x121c1c883bb0e9e 0x1d0c26a84d7089e) (w 0x28e631e8a388e87 0x255254ac4a70855 0x267454a8ab78f96 0x26542b983eb1472))))) (q (q (q (q (w 0x6ec4b985370e86 0x24bc41684710caa 0xfcc2c4874e958b 0xf0425283a2963b) (w 0x2c745e08b798856 0x1b0258ec91515ae 0x2340458b2f05d6 0x1b8c37681430282)) (q (w 0x188c289408b82a2 0x11325e2c4dd0a82 0x1b041758b6b0802 0x1f7433d85a50b4e) (w 0x18f423886e30ede 0x14ac37e81cc889b 0x2f144bf819b089a 0x10ac5bc8489074a))) (q (q (w 0x222c48989151312 0x267414c816b1782 0x7f44d582cb04ee 0xc1c118825f10a2) (w 0x2c7419d8341138a 0x137406141cd8c26 0x2ccc2cc859b12fe 0x10ac54a8489133a)) (q (w 0x265429e83eb1782 0x11c4978ac5039a 0x2734402882d008a 0x297405f80d31286) (w 0x1b24044810b0f0a 0x7447589150106 0xcea041cbc300ae 0x30e16f8089860e)))) (q (q (q (w 0x20a0e6c25715ad 0xb1c4764083841e 0x20c024861113c2 0xc741c482ba8093) (w 0x2ddc56b85e90107 0x42c0888a6f1752 0x181c4ce444d84ea 0x2e9c15c85e90c4a)) (q (w 0x43c52e80451746 0x6ec06a89cd14de 0x288a303c91504ea 0x14f431e89730ae6) (w 0x24bc4ca899d0c26 0x29bc358869d16ee 0x181c0858111089a 0x7448a898b04ea))) (q (q (w 0xadc15a46078092 0x290215bc0490bd2 0xcec1a08297062e 0x42c15b808315ae) (w 0xad215bc04904ea 0x6be024801d035e 0xad65378bbb16e5 0xc5c0fe825d1746)) (q (w 0x2b5c06a833b0682 0x17a404181bb056e 0x12413a8607035e 0x17ac2f48ae6856f) (w 0x288e07c8bb08edf 0x24fc5118a5d1745 0x9d40dd82b7121a 0x181c0d785e90092)))))) (q (q (q (q (q (w 0x254c369894c856f 0x256254ac4391296 0x25c254aca950872 0x2a52562c53b0a6a) (w 0x9d41988ad7174a 0x10e45b94a95958a 0x2a5607c8a951752 0x24ec1988ba515ad)) (q (w 0x250453786d31752 0x2a5447b89471272 0x2b1413a810b0222 0x23dc2178bae8da7) (w 0xafc02289cd069e 0x9d406a82b5021e 0x2b16511893e952b 0x1a7454a810b0da6))) (q (q (w 0x17bc30982b70d62 0x181c02481af0bd2 0xbe45d5833a856f 0x181e4cd89e10d52) (w 0x1b4e0878045057d 0x113406a89cd14de 0x17a43088919131e 0xadc3038275035e)) (q (w 0xafa226c01d0092 0x10e44ab4ae78366 0x2ef415f4b7381f2 0x25145b9810b021e) (w 0x246413a81af0bd2 0xadc303844d0d52 0x28aa024c01d0092 0x7f44c581af8c1a)))) (q (q (q (w 0xcfc17682f5063a 0x269408842b78682 0x3d4075844d939a 0x934402860794ba) (w 0x1abc3588915132a 0x2b5a15bc245056e 0x2dce1a0833f063a 0x42a15bc2b70091)) (q (w 0x288e14a893f1446 0x2e8c49f86271761 0x288c5bb8a6f14ba 0x9d41a08b73121a) (w 0x2e8e21c895296f3 0x9343ff8a050ff9 0x93440447ff9746 0x281449d4ba39332))) (q (q (w 0x1ffe3ff89391282 0x1ffc51181b115ad 0xb7c19882bb1746 0x3e415a8ba900ce) (w 0x184c54a810b0222 0xcc613a85e90bde 0x2a5402283511399 0x42c0878275057e)) (q (w 0x269412687f88fff 0x2e8a4e6c8fb12a6 0x1fda511c91d134a 0x23dc4a089a5049a) (w 0x1ffc31389cd0872 0xad4085810f019e 0x9d40e0833116ee 0xadc5bc869d0d62))))) (q (q (q (q (w 0x6ec02482450392 0x9343038806856b 0x1ac415a8919132e 0x9140dd8b790d52) (w 0xab215ac2b70092 0x1dec3928789146e 0xd5c1b3838d0e8e 0x15641ef892f0a2a)) (q (w 0x2b5c11f8ab9029a 0x262c47589731286 0x17a42f6860d0c26 0xc1c1a082f505f2) (w 0xade19f8b5701b6 0xd9c3ec873f0719 0xd5c15685150e3a 0x25cc2ac83df1286))) (q (q (w 0x26449785f904d2 0x2ddc2288ab9029a 0x262c475823f0052 0x3b4513832d148a) (w 0x2d5c06d830701e6 0xefa198c1110086 0x2b5c4f48103000a 0xefe02182f505ee)) (q (w 0xcb431985f916f5 0xefc0fb890d1316 0xbdc17c833f0662 0x4441a082f505da) (w 0x26ac52c898a8663 0xcfc15b8331077f 0x255215bc34105ea 0x2014577806714ca)))) (q (q (q (w 0x11c4126899d10a2 0x250c4ca89ab13d2 0x262c48a88eb105a 0x93440243318c1a) (w 0x29144ca806708a3 0x156602180ed144e 0x27a423889d710a1 0x20b44ce89551286)) (q (w 0x24b2303c3071316 0x205238ec953086e 0x13fc23885e3055a 0x1f2439387910cba) (w 0x1f743ec87330f7e 0x166c33a87d70fc2 0x2e2a38ec63d0e3a 0x250442187278b36))) (q (q (w 0x1d1e38e88db126a 0x1c743a3813f14d5 0x185c5bb89b3006e 0xc1c30386330bf2) (w 0xbd4198855901b6 0xcfc1a082df05ee 0x7240e082b5056e 0x6ec12281c70386)) (q (w 0xcc41df80490222 0x71c0dd8111056e 0xad40e081c90386 0xbd417b82df067e) (w 0x71e02482450682 0x267442889d712a9 0x26ac4f48a6508e2 0x262c48a882d1286))))))) (q (q (q (q (q (q (w 0x1e3c27f42b7860e 0x15fc3c18b6b0f9a 0x9243b58b8909ce 0x1fe4238835709b2) (w 0x23e44a789211296 0x2374422881f10e2 0x4ba198c63d048a 0x26bc21b812f91e2)) (q (w 0xc1c1a082df0662 0x15342dd8245067e 0xefe1b584c68663 0x236c49a8a6b123e) (w 0xe8c2248330898f 0x3c1f983ef07ee 0x27a411f8103029a 0xbe419f827f15ae))) (q (q (w 0x9141a082f505ee 0xcb22acc6370a9a 0x181e0fb890d16f6 0x153401b8559098d) (w 0x185431b827f0b76 0x131c3a38036898f 0x181c30b89e91366 0xadc51386330c2a)) (q (w 0x354067828f052a 0x70c06d81c7017e 0xb7c15a81c10392 0xd0417a82ed05ee) (w 0x124122833f060e 0x24bc58e8742806f 0x262c4a18a45008e 0x1e1408782f705f2)))) (q (q (q (w 0x210a0e3c10b019e 0x236c49a891f077e 0x35c2a685bb0662 0xfcc1f783a30892) (w 0x8cc0a6800f00c6 0x6ec56b89e9047e 0xbdc17c833f04fe 0x153451380bf05ea)) (q (w 0xa5431986150c6e 0x26cc59582450682 0x6ec0e38a27166e 0xad40e081c90386) (w 0x42c14a8785021e 0x1241228341006e 0x265452e845081af 0x38c427414d922a))) (q (q (w 0x108428241c791d2 0x19d43ee87bf0f22 0x18f43a381c70b36 0x24341b184f6838f) (w 0x71c4f483970ad2 0x185c51189b30aae 0x18cc4e685f50c2a 0x35c0a68637144e)) (q (w 0x1e1406782950522 0x6ec01b810b021e 0xb7c15a81c10392 0xc1c1a082f505ee) (w 0xde0248245067e 0x16ec2a683bf025d 0xdac28240d784fe 0x265c2cd893116fa))))) (q (q (q (q (w 0x2cfc4c080e301ae 0x255c30b899f10a6 0x289c31989ab13d2 0x266c4f0898f0c6e) (w 0xbd4183803711da 0x9141a0833f05f2 0xad402481c10392 0x3dc076844c806f)) (q (w 0x2014357891506ca 0x1ac44ca814d049a 0x83c02480370d5e 0xcac1944037856a) (w 0x35e238865c8093 0x4be309818b0539 0x13fa0a6c23b0575 0x18945d241c789b2))) (q (q (w 0x8ce56f829c841f 0xa3e00280030205 0x13b410d847d0b25 0xa642f986670cd2) (w 0xa4630686330bf2 0x140a14ac22f0571 0xb0215ac36b09b2 0x1a1215bc3210c42)) (q (w 0x1abc51543298ca2 0x265a1dfc60d0663 0x2502226c807049a 0x1fd2228c7f7049a) (w 0x1ff2263c92d049a 0xcfa2acc971049a 0x13c15d460793d2 0x1d0e59a86788e3b)))) (q (q (q (w 0xe123a3c7bf0f21 0x10e4437476b8542 0x22323c1c76b10e6 0x21aa3c1c783077e) (w 0x289c439886f086e 0x1e46446860d0d5e 0xdc3c18861058e 0xdc21f88bc806f)) (q (w 0xbc40fe47838592 0x11c00a47d785fa 0x189c302827d085e 0x1fc1fa8af88fff) (w 0x7f41d18b1b00da 0xc74022849f094a 0xafc218831f062e 0x43c3c287ff057a))) (q (q (w 0x10c631380f90216 0x22ec46587831182 0x1e0e01b81bb0592 0x1f2a3ffc3df0b8d) (w 0x7d418249a58f06 0x8d432449cd83da 0x17fc34249d78fae 0x1e0c4d2894293c3)) (q (w 0xc7414a833e934b 0x364005806c852b 0x28de2cc85149447 0x297612683eb1665) (w 0x24544d2843112a9 0x10c63c181bb1316 0x204a3c1c4371179 0x234c41c8b870ece)))))) (q (q (q (q (q (w 0xdc46588d1117e 0xc1c30d86330c12 0xb7c19f831f0642 0x10c400e82450682) (w 0x26cc08c84728ecf 0x10dc498447393fa 0x2e1c3c6881a922b 0xc1c49589331082)) (q (w 0x1e3619f831f0642 0x1e324d2c63d15f9 0x18cc3048915086e 0x10c400e82450c36) (w 0x1ccc37847678ece 0x1e5c00b87950de3 0xad406d8a6f0fee 0x247c5ba893b07ee))) (q (q (w 0x145c2f889fd0daa 0x24f449f88f70c6e 0x182c49c886d11ea 0x186c31989470936) (w 0x15cc54389a68f1b 0x7fc10f878d1282 0x7f424d863d103a 0x251c4218939170e)) (q (w 0xb7c3b3893f128a 0xc1c190831f062e 0x9140e0833f0682 0x18243058083003a) (w 0x186c0dd86330be2 0x3c408541c18862 0x10c435781c08ecf 0x17c45ce876c8383)))) (q (q (q (w 0xa8451386370bde 0x2bf4490478d8c36 0x11cc4ac89530c7a 0x252c49a832105be) (w 0x182c4ab833f0682 0x9140e181c90c12 0x7431986370f1a 0x10c430d81c10d5e)) (q (w 0xb1c45b41c18376 0xb0c4754431919e 0x22fa218c4310592 0x26ce01b878d8f06) (w 0x27f446381191179 0x299601b86af0c6e 0x10a4537c5070d05 0x155c4d286e9094e))) (q (q (w 0x22fc53288cd117a 0x17bc384860b0ec2 0x23045a586190bd6 0xd0431b82df1366) (w 0x9140e181c90d5e 0x70421881bb003a 0xb0c5c949b3806e 0x186408c88da94cb)) (q (w 0x238c46c8a6511ba 0xb0c357863713fa 0x26ba08cc0370862 0x29964d982c30382) (w 0x236a543c63d0ce9 0x26cc16181c114ca 0x2e6417d881494cb 0x1e1c37487a91356))))) (q (q (q (q (w 0x2afc46c84eb134a 0x182c3b08aad11b6 0x299446e8a270e12 0xd0416f811911d2) (w 0x70c0e486af067e 0xb0c00e88e7048a 0xdc0e084311366 0x22244d2886a8233)) (q (w 0x21bc448887b08e6 0x2254304860b05be 0x2e9c31b86330682 0x9140e181c90c36) (w 0x223400e88610d5e 0x59442e82c90586 0x7601b811902ce 0x1a2c34385ad0ca1))) (q (q (w 0x14fc29d892c806f 0x2dcc0e68b188233 0xbd412f83408383 0x19942fd84f68387) (w 0x17fc2b486668393 0xbe419d829b053e 0x1a242f9868a839b 0x2ca451d8668853f)) (q (w 0x24c41ab89748863 0x16b624d89a688e7 0xbe0178219031d 0xba10cc04b1635) (w 0x15ac2dc402f82c6 0x16ce2b585b28b73 0xdf22dac56b0b69 0xd3c1bd437d869e)))) (q (q (q (w 0xd361a6836286f7 0x6e20dac1650369 0x5940db41b982ca 0xd8e2b585b6836f) (w 0x16522c9c5690b25 0x58c0c745958ad2 0x6360b1818c831f 0xb020c8c1630321)) (q (w 0x182435b45b78c36 0x1a2e3068a9c8d13 0x2d9a35bc1631481 0x34c33747098ad6) (w 0x16162b085848cdf 0x68a2c1c5610b05 0xd1c1b941a382ba 0xd861a2836086e7))) (q (q (w 0x5ea26dc56509b5 0x186c587417b82b6 0xad628e82b48f0f 0x2ca20e4c60f0391) (w 0x18944e743018602 0x7e60fc8b5e8f53 0x28124d9c51916d9 0x14bc4d249cf8a32)) (q (w 0x28162fb8b70934b 0x2e72520c46f1729 0xcd44eb4a658c46 0x1426310850893af) (w 0x7a254ac56316d5 0x7bc09b41e98c1a 0x1db6150876c826f 0x13e21d4c5250751)))))))) (q (q (q (q (q (q (q (w 0x1afc00044f982b6 0x635e80008d7f 0x2ba011c6c50045 0x1b6c05746bd8db2) (w 0x1b1638181ea815f 0x8320f5c70503d5 0x1ca4167420d8e1a 0x1b6e39582ce8db3)) (q (w 0xb3a381c72f059d 0x1cc416747058e5a 0x1c363a5838e859f 0xe3a394c74d071d) (w 0x1d4c1c7472b8ea2 0x1cb63be84da871f 0x179a26dc77f09b5 0x1ec42f3472f8f5e))) (q (q (w 0x179e3da85e68e63 0x8a36cc7d90db1 0x1f3436d40238f9a 0x1cbe3e6872e8db7) (w 0x1cc235ec7bf0d79 0x1dec37747318f7e 0x1b9e39986e68ddf 0xb3a057c733015d)) (q (w 0x1f1436242cf8e66 0x1c363e2870c8d8b 0x1ca20f5c7c703d5 0x1edc39b47298f8e) (w 0x1cde3db873c8e67 0x2396c7b70e59 0x1dcc39c40018f3e 0x1afe3b986be8e73)))) (q (q (q (w 0x52395c7730e55 0xe6400a473d921a 0xd461a880148733 0x523a5c8630029) (w 0xd0c00a474d9216 0xd3e1a780148687 0x521a9c3530029 0xe7c00a43938726)) (q (w 0x1d4644e8014873f 0x523a9c9030029 0x23dc00a477391e6 0x1df648c80148ef7) (w 0x523bfc91d0029 0x23ec00a479f9222 0x1ec646b80148f5f 0x523dac9070029))) (q (q (w 0x22ec00a47b791fe 0x1f163f980148f7f 0xe8a00ac8190029 0x219c1d140138026) (w 0x2600483a28f8f 0x1f1a007c00f0745 0x221439e43a3910a 0x1d2e0ac874a8e7b)) (q (w 0xd0a3a6c8830e99 0x5a41a9434390ca 0x1f1e3068adc86a7 0x1cb226dc16109b5) (w 0x21643a8472d82c2 0x1d4e43d87528ea3 0x1dea3e6c86b0ee5 0x22443be477b90de))))) (q (q (q (q (w 0x1dfe44a877e8efb 0x1eba3cfc8890f3d 0x21843d847af90e6 0x1ed643f87b48f63) (w 0x1efa3dbc8770f6d 0x1fa43e247bf90ba 0x5640780148f8b 0xae2180c6110601)) (q (w 0xcbc4eb47a98f52 0x7a62a881e88fb3 0x1db209bc2fb026d 0x5cc589476d8c4e) (w 0x1fce0b984ea8fd3 0x206629f85351249 0x218e137826d1525 0xa741198029031d))) (q (q (w 0x3c0098a4490cf 0x291244ec98b0012 0x74a45dc0f501d6 0x2c4414148d780be) (w 0x1f543e786cd172e 0x5cc29885730cb6 0x23de312851291e7 0xfcc2e848fb8356)) (q (w 0x12ac00748ff8b12 0x87c33449038942 0x28cc14249078b26 0x242e162826b0c56) (w 0x158410283ab1449 0x231a486c4e509ce 0x231a488c8bd06d6 0x24ca48cc8cd0b36)))) (q (q (q (w 0x25da48ec97706ae 0x24924ebc9330a66 0x2362519c52d0a72 0x247a54ec8e10a66) (w 0x199256ec9390a66 0x14cc4984907920e 0x1d8c0a14adf92ea 0x2360a1808d0282)) (q (w 0x50e07a80eb0f7d 0x176c38b871509c9 0x5cc29888f30506 0xc9419f47638ae6) (w 0x29da3ecc7d70fb2 0xd0419d825504ba 0x2be618e833e94ef 0x2bf653b87d704aa))) (q (q (w 0x1d8a3ecc7d90675 0x2823b1c8f30bbe 0xa62479c231047a 0x7e60fc82770062) (w 0xcec180823103fa 0xd82587c1cd0682 0xbc09e47358e6a 0x176c32c402f852e)) (q (w 0x2c464d689b909ca 0x2a4620184011521 0xa641dd821b0b25 0x17cc2fc86670cd2) (w 0x19a410a8a3a9627 0x67454942158cd6 0x1844587419d832e 0x7e414d4a3b85f2)))))) (q (q (q (q (q (w 0x9540fe41f984ee 0x15d42df4b0f84ba 0x2c760cd81c69637 0x2ca60ae815b0395) (w 0x192c259840b0239 0x2cfe18f82bc823b 0xaa25a5c19b0a05 0x3c3bf4b578332)) (q (w 0x13f25afc9930012 0x2dae26c8b678b36 0x21e25b6c30d0ced 0x2dc60ad816109ca) (w 0x245c5b9c57309c5 0x2dd61a2834b1202 0x15842b3865b1319 0x2dee31e809a96f3))) (q (q (w 0x10aa5bec9451272 0x190432e4b89896e 0x2e4e30f868c9717 0x2e5611282270ce9) (w 0x158438687990b09 0x93c362870e973b 0x16161028584849f 0xa92387c56509c9)) (q (w 0xf42814ba3844a 0x89c11181c6807b 0xf601d803c844f 0x175a5d2c3070549) (w 0x136427145d78b52 0x184417c8ac09757 0x159c2b18672975f 0x1c3e2b0870e9777)))) (q (q (q (w 0x1d4a5dec01f039d 0x2f060048013001e 0x2d62160c6270581 0x10aa5acc2f91122) (w 0x2f0e06d83670912 0x2f1e40482651331 0x2f262b0856509c5 0x1f025e5c6450ce9)) (q (w 0x1e6c2c14bcd93ba 0x3c3d7472b8e56 0x1e6e4a880130012 0xde34d89ab006d) (w 0x197a5e7c1c503a1 0xca25e8c4e50bb6 0x1a6c12f82571356 0x139c56d81ce8653))) (q (q (w 0x10a25e9c4d90336 0xf1c2814bd59382 0x66c26c851f163a 0x2f5e1b3842a878f) (w 0x1e5a5ecc64d0ccd 0x2f761528bdb9586 0x2f7e248848b15a9 0x2d7a367c6cf0df1)) (q (w 0x2b5a5afc9930026 0x2e840488b25047e 0x97c12b81fc8123 0x15bc341899297c3) (w 0x59c0b1829897c7 0x2f8e2b58be297cb 0x1fda5f3c5ff0539 0x21bc49f88430122))))) (q (q (q (q (w 0x4c007879e97d3 0x8ec0da4beb930e 0x16d25f6c5130a1e 0xb7c3834bef847e) (w 0x71c0de85c08e0f 0xd425f8cad909ca 0x18f43394bf3881a 0x2fde1e7836297eb)) (q (w 0x2fe61aa857f09c5 0xaea01fc03f06e5 0x12c42144373834a 0x141c1ea837c97f7) (w 0x2ff605c81248a0f 0x276a5ffc6ad0c6d 0x1af2600c59b0c7a 0x18f458446bd822a))) (q (q (w 0x1a845004b098b36 0x300e34a8a589403 0xb41de8135010d 0x28e05180a70426) (w 0x4d62b9863d14bd 0x444087828f01b1 0x161c16c86668427 0x8c4180826703fa)) (q (w 0x216445682f90682 0x3540884a5f8c1e 0x26ac17a8b52980b 0x18440e64b538d3a) (w 0x2802603c6a9039b 0x161c3324c098c36 0x42c511810e9817 0x18843ec4a238f0a)))) (q (q (q (w 0x111444f47d98642 0x3024607c8b1181b 0x2f8457c4c119142 0x304e58c82f10fae) (w 0x18c04783f10145 0xcec3a88a5f001e 0xbe451d80cf01aa 0x1aa442c88ad180e)) (q (w 0x228a051c47d08ee 0x30565138a5f886e 0xb144588c178c12 0x226444f80a3112e) (w 0x227a051c6a91822 0x10c260bc6a9182e 0xbe419d83410462 0x22c416288970c22))) (q (q (w 0x216445680a3182e 0x22843548c111132 0x10c65cd876c8147 0x2ad2573c62515cd) (w 0x197a55ac5db0bc2 0x1d743e884190bba 0x304627187890e2a 0x20441748471156a)) (q (w 0x228c07b875101a2 0x2c43068897086e 0x4440878633017e 0x15742ab86af0c2e) (w 0x28c45988af0ae6 0x157644f88a706ae 0x1e2460bc75d0831 0x2ad432f84e30bba))))))) (q (q (q (q (w 0x30665c288b08bbb 0x34c4084c1b888a 0x196444b8471052e 0x13ac2ed816b0502) (w 0x42a140c2df09c6 0x157460d4c1d81f2 0x30522aec8a1113e 0x228444f86af0c16)) (q (w 0x307e22288b0982b 0x227c2ae88a1182a 0x145c29c8c188abb 0x157644f88af0aba) (w 0x305630e85a90651 0x22645c282c51161 0xb4c19486b90b92 0xc6c19d8ad7112e))) (q (q (w 0x305412b86b117c2 0x226260cc8ad10b2 0x185431088b1058a 0xcec56b88971832) (w 0x22b412b8be10636 0x1a0a60cc6b110b2 0x129c2148c218a0e 0x2c406c82130006)) (q (w 0x44408785eb0bde 0x22c45c28c030c2a 0x2d6c44c8897058a 0xd04190832515ae) (w 0x22b460c8a2f067e 0x84e2ae86b110b2 0xb4419680f314bd 0x1d4407b8a5e9847)))) (q (w 0x227c61189cd01a2 0xd0419f82130146 0x43c058855d0d62 0x3e452f4c238222) (w 0x18cc450860d1846 0x1574358889f021e 0x1847 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372529668),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(14,15099961385),(17,126033025614159698469126149),(23,68916889132202542184505492),(27,77078097884013042943230114),(30,13208337187768711176199),(31,12027664488512367419431),(36,9408893424920318804130),(55,1121523314164293729),(59,1153045214095081631),(65,1153056756819443887),(68,17181409343),(69,314292731255246468189317730161955249549109068986220561),(70,26125523834744210752942738446213621525698821931025),(72,9445786907568770375825),(73,2531625),(76,124806717800596),(77,14020088513050473963580),(81,1139534412057616424),(87,130869245464505973024653331),(97,17180385341),(107,14020088513048594579485),(116,1116958685869711401),(140,131949516365865),(142,1139531116677685405),(149,1906761925468508367274303178326035),(151,1031423832416747653),(154,314474553079809160784839688240),(155,77379554269379043970416786),(156,66498963570875804693971084),(161,824257697989820468),(164,8191070523541165334670),(166,9076874549041927962799),(189,10773348923201055662084),(192,846776247090651269),(198,810742502202318980),(199,1026915284316102788),(200,1026919682631049348),(206,17614360195764927671581866039235985412),(209,10847144907794660253702),(212,9076622340864785694855),(215,140754199961781),(218,819750800968704134),(219,1035923583082487942),(220,1035927981531652230),(224,9445818461904629571746),(225,140753663074477),(226,2941225),(227,13208364209916567396390),(228,77380587570812985120686244),(230,1153060604975792276),(244,5213203265182545509298726564601992),(245,14499618255385133416482),(252,9003038032051945513128),(262,126941195826498353548787724),(263,1040435979809603759),(265,9408852879876133691432),(266,5192923329947815094563755007525026),(268,113260906135695),(275,13208337187768912715823),(281,1098977826827509908),(289,140753394696365),(295,277330607474187983474303189008),(320,4237626177727637293373932390604379178265944104),(327,963870386419851397),(328,633901773859764867319538876597),(330,140749770711190),(331,103366241058964),(335,1153061708313116862),(346,13208332683068834390054),(347,140200014946454),(348,104465886920854),(352,968378385771700374),(359,130870721258093759498174490),(377,9335106447525834768546),(384,1153060604975915181),(401,8744810638266372210847),(404,77078097884015242771832994),(408,136905574064311),(412,140750106255527),(417,80273342496835),(422,13691822212),(423,896305396087570564),(424,950348591616016516),(425,124804368744580),(428,125350030385157),(432,11953868503918762827780),(433,1144046262788145326),(434,16644751480),(441,9076653868811560542377),(445,117661570228358),(446,126457663250566),(450,118209782243382),(451,125351037165641),(452,140750240473255),(455,15053020595190753755202),(457,923326993851793540),(460,932334193106534532),(463,986377388634980484),(465,119860593524899),(468,1416267480067650669641118391654492923136122914),(479,136904298651829),(480,1013430327111630998),(483,13208332683068297371689),(508,92365486891048),(523,8356662278590716477052135865229353),(531,633902378359595184375953981602),(533,122060220711062),(536,609136927190445455633911447702),(550,9298239956233342033961),(552,1080943081043664937),(569,1135032458745126981),(573,11437260579666835972134),(577,9445872508949925167261),(611,1080943080238358569),(621,1837524729771876418),(628,11275083816),(630,9445872513349582291125),(633,1062977070777794724),(636,231981141728482844655400983932343267865469223761395716),(643,131407277514886),(644,77380661420841874503426226),(684,8855464055267173736489),(686,8855450557664847142952),(705,13429734148748914294828),(706,13429788193594314162225),(709,11400502215452968648724),(713,1080994217999302828),(714,1135039063399170220),(715,1153051811836035277),(726,14093884498192089202719),(729,1144046262788341966),(730,1080995317645164718),(731,1121500773102297238),(732,1144045712428351662),(741,15089733908562725355524),(742,3514711),(747,77380661380308928101482672),(750,63140865368410444705342629295335899156),(755,1945622115810689074),(771,9445786904820662419615),(795,17181909224),(796,1860053722890649650),(804,9445881522749001547966),(808,1148555905367113890),(809,126451958226985),(821,1153060608667254972),(823,134152566751389),(831,141303955308628),(836,1121531005711491109),(837,1121496924677243028),(858,14351864145614343290884),(859,1053947328648847525),(860,74357424264358147099336872),(861,14647012050793696116740),(862,1042370297902406326266942881811),(863,14942159955973048942596),(864,25942836127355921462632720756362311845709443399697),(865,732894659137843769623208861734),(866,14352044302795457003554),(867,1878069772278267964),(868,1117021912418426921),(869,93393356740225405496377380),(870,3547445),(871,10957645233750387605542),(873,1107986125593690247),(874,42540448193915069650232242272866795694),(875,16643981399),(876,124826092160020613624643610),(877,126035017979635242799349786),(880,3416349),(882,10537205893),(883,3547421),(884,9371765743541136334889),(887,3514655),(888,3547423),(889,1071984270166614182),(894,3449129),(895,3481897),(896,3547433),(897,129359563983575473029791770),(898,128150638163960843855085594),(899,9445872513900344090685),(900,1144046262788087982),(901,15089914065743839068194),(902,14352044320389790793794),(903,1603340298196131876),(905,6510272596),(906,3481957),(909,16913186940),(910,9076653868811560345735),(912,3449143),(915,2576175538829575279709225532833823),(916,14499618272979467206722),(917,2271899778577775274351287710793772),(918,1787985133870800962),(919,1878068121400131634),(920,1896082519909613618),(921,3252549),(922,14315051745353585434628),(923,3252551),(924,3318085),(926,129202415255684),(929,1616862092597116990),(930,3481929),(931,3449191),(933,80273342496803),(934,80273342496875),(935,1153054011597389999),(936,756685010740740136),(937,1026900988382969956),(938,10939457609),(939,3416405),(940,3449173),(942,3514709),(944,8412535051706494820393),(945,37783101282014371540017193),(946,128150822743997068924469279),(947,12282224788),(948,86867257663518),(949,14429905059),(950,8486470663287281696936),(951,1153061708783009975),(953,729663412976517192),(956,3514721),(957,80273342496852),(958,1134987379439861884),(959,1143994578694602878),(961,98961885667380),(962,1228933),(963,1121500773102272671),(966,12080308276),(968,123707206164600),(969,136905708339429),(970,3189150858733221330172583010611119795462086660),(973,981902380337037398),(975,1080944183911415920),(979,16711999717),(980,8634116662475879710870),(982,126450683011157),(983,963850593599782998),(984,819735405523927094),(985,77380440041902439904624808),(986,1035908187637710950),(987,1008886589873487968),(990,3121529),(991,810728206269186100),(994,657604719426961424),(995,1121499673590669445),(997,136347495620693),(998,80273342496840),(1003,1139539361270186146),(1004,9445881522748195791010),(1012,7221300422609028972431230869250068),(1017,107598382910851808959569961),(1023,13577744952702006001712),(1036,125352446599209),(1055,711649014467035166),(1073,2150098842092411620113824656441348),(1075,73752887527039391577047177),(1102,1117012568181407864),(1117,1116993323036344440),(1131,732891938021731965830582009873),(1145,860283745827127432),(1147,8560329705973257527462),(1149,8560329705973257527465),(1151,77380144857964065217847501),(1153,9408893443614701092999),(1155,633901773896676373164203933900),(1157,4464580473187998277652),(1158,3969674219586581375372662935562599130225475618),(1160,1035926876180766772),(1162,138546787311701),(1164,8855473082259450224692),(1166,1144039658134085701),(1232,991329),(1233,15034138745),(1234,314474553079768617940953825316),(1235,1720444885033271358),(1236,14093884498192558907423),(1237,1148546560659128482),(1238,3416421),(1239,100061397295158),(1240,1148536116574019782),(1241,38388006967746293204910118),(1242,3383607),(1243,14093884498192760234015),(1244,3416445),(1245,3121505),(1246,794711),(1247,14093884496544566927422),(1248,1153061708313116883),(1249,103670074928321627548999702),(1250,9445818461904964960415),(1251,140754200436967),(1252,11437260579666835972118),(1253,93694961032856553415680031),(1254,1135011022027219100),(1255,38388006967746293205008422),(1256,3383679),(1257,3137917),(1258,4686035996358868451388),(1259,1144039658134380649),(1260,3121521),(1261,309521886228302930912586989648),(1262,3481959),(1263,139646433157205),(1264,9445881518900173586611),(1265,141303955292256),(1266,9445872512251077689564),(1267,15771295817),(1268,1053947327709200543),(1269,13208364209916567396422),(1270,3137913),(1271,1153058410180100168),(1272,140202833854684),(1273,3449141),(1274,111225640025578959729721392),(1275,2941271),(1276,2548021),(1277,11363739315200122454036),(1278,136905372786913),(1279,968378385771675798),(1280,139104933036257),(1281,9076811512392851906710),(1282,69521019978091384634785926),(1283,8633913993345218453666),(1284,105014904209492),(1285,140753663131817),(1286,76473782561661419192287373),(1287,9187541525778134745284),(1288,136905774579798),(1289,3137905),(1290,3023207),(1291,136905640345652),(1292,136905574121655),(1293,9445872508951536042172),(1294,3514653),(1295,139104663568468),(1296,139104663273524),(1297,810740302373634192),(1298,2150158270771006118241827568320546),(1299,140754200461527),(1300,1153055653079203912),(1301,140754200461495),(1302,134698228056116),(1303,140754602557599),(1304,1108020212937572502),(1305,125352446664809),(1306,1148522370866495638),(1307,9076838540037124833391),(1308,314474553079800153584981114928),(1309,77380587561805233492656290),(1310,81919253839900),(1311,1108020210789826710),(1312,309521885785468468857410125844),(1313,3416373),(1314,1116972980930379896),(1315,855784546259771542),(1316,841892318614237775160523653149),(1317,3449209),(1318,1013428126947205270),(1319,3383655),(1320,13171443699621292458022),(1321,116010759012502),(1322,3449175),(1323,14905446625006743552034),(1324,140754603155700),(1325,963869282008637492),(1326,2576175538829796645145559173505041),(1327,963862684938870824),(1328,9445872513899808129203),(1329,140753663148201),(1330,8597223188074167984306),(1331,12147990664),(1332,83021986971678),(1333,83021986955294),(1334,1153054010859249871),(1335,633902378359595183829956673735),(1336,140754468339869),(1337,1040445326731427912),(1338,3121461),(1339,9445786911418470383761),(1340,1391681012522254396),(1341,14020088513049399885853),(1342,106389051217826614903808017),(1343,117654254436425),(1344,9445881522749001547998),(1345,16912449633),(1346,12080390196),(1347,1720444885033402430),(1348,3121463),(1349,12214607926),(1350,3137847),(1351,314473645684251975838515740710),(1352,2150145892881844370974053398265860),(1353,2150098843603384418178676142686212),(1354,2576140873485644109582156943425570),(1355,1589839396126556220),(1356,3023145),(1357,11363464596172743024676),(1358,1026920778719633462),(1359,107598235323386771133603881),(1360,1711437685778645084),(1361,314473645684224953690660061215),(1362,314474552489270129104999727135),(1363,107598124629397786098835497),(1364,9445818461904629416093),(1365,140750240481341),(1366,8855464076159572877366),(1367,3514697),(1368,9445786904819991306397),(1369,1153058410315186357),(1370,309517654471344368206515503124),(1371,136353804124245),(1372,5192920853161189796119410466226348),(1373,1080989263283986504),(1374,1026919676791791668),(1375,1026920776303419446),(1376,1098981675453816996),(1377,3547447),(1378,129204898422905),(1379,70730683680981960566825122),(1380,14130714926600017281072),(1381,936841640957542536),(1382,9003042535651304448173),(1383,14610298719827390726178),(1384,11437427216151650689062),(1385,13134635782615975370820),(1386,14610298737421724516418),(1387,1053946228801650850),(1388,3481969),(1389,2924841),(1390,125352446599252),(1391,1135032458745421929),(1392,79172421296209),(1393,1720444882952634419),(1394,12752126013),(1395,1040432131183132807),(1396,11437233557519181594646),(1397,711638566623240276),(1398,8855148793948214386743),(1399,38388006873161902185701407),(1400,732891031327367257607480066056),(1401,1108003719926767639),(1402,7674638263315883761806),(1403,940927521757099717952000139284),(1404,140749770719407),(1405,936828446616682629),(1406,9445872505100157862033),(1407,2548009),(1408,1228821),(1409,14020088513050473963612),(1410,14020088513050473570349),(1411,136905708339381),(1412,314474553079800153585719427120),(1413,314473646385435442613234032681),(1414,3137893),(1415,1053944579265675409),(1416,126035128867289459990429732),(1417,633901773785995908721946362037),(1418,943342954769967026144683524116),(1419,9445818464106941358256),(1420,9445818461904965132450),(1421,111225344864159682825683021),(1422,108202919607636520111366185),(1423,1925207),(1424,14093884489946557562942),(1425,633902377437140857407310209076),(1426,9445786912517847793809),(1427,9445881512299748147345),(1428,10920940896786848227363),(1429,1925334),(1430,14093884496544566927454),(1431,17613853160286055090968586459025743899),(1432,14130714927699528908848),(1433,314474553079809160784370073648),(1434,3137895),(1435,1121530463808970977),(1436,1121523316177813670),(1437,2535603289261842429467073706270749),(1438,9445813961054250926224),(1439,1107986125593763990),(1440,136905574064343),(1441,136904298913973),(1442,3121509),(1443,139652339056725),(1444,9076811512392852299974),(1445,108202698242201285109932073),(1446,9076811514592211124422),(1447,1108009218089869510),(1448,118210789040275),(1449,77077655090074037624520852),(1450,77380144848956314797605031),(1451,93693817303195486557224967),(1452,103915996954748),(1453,1053946228331790493),(1454,77380661420849020926410911),(1455,1144034165945630846),(1456,1026938369496227913),(1457,1107994922022486151),(1458,633901470742785174533660311708),(1459,108203546837467972772839494),(1460,77380587633871627650638012),(1461,108203546837467972772864070),(1462,14093884496543291498527),(1463,1080981565829980233),(1464,1603406818918072355),(1465,107599010140684363213062212),(1466,13135216812939207835715),(1467,134152566751365),(1468,208924121587772),(1469,14020097521898996146236),(1470,114857251049293462823927868),(1471,1153054010859167901),(1472,140753663148207),(1473,1153045214363574429),(1474,16712007905),(1475,9445786908669221552285),(1476,968387732626989206),(1477,1711436584052031547),(1478,68010305438936717872816274),(1479,1135024762163732553),(1480,21103725755664602793293956060455157782),(1481,9408965508355497582782),(1482,1720444884831576111),(1483,3449189),(1484,128150748948012475185659933),(1485,609136927780763798834496553110),(1486,307042983687519092713074475052),(1487,125358687682645),(1488,9445786911417061073041),(1489,93693817303195487094300710),(1490,11437841544018766741542),(1491,140200014921894),(1492,103366240837765),(1493,13134568226422474448964),(1494,1368199),(1495,139100503318692),(1496,129206978551893),(1497,8120885332),(1498,100063678996534),(1499,12214804534),(1500,991319),(1501,210015244607582),(1502,732891937394475107831146151941),(1503,1080990362929848404),(1504,8634103167071704154212),(1505,118203875909655),(1506,8892371100950437871782),(1507,1144011620587798544),(1508,1603340298196131908),(1509,1720444884026376251),(1510,3088743),(1511,108504929485408270180204552),(1512,7708197100478522779962659396091940),(1513,2109625644955752467122372967956488),(1514,77380661402830224169296070),(1515,122060220317767),(1516,9445872510601272983739),(1517,2941239),(1518,13245041498890372005926),(1519,119688342092277903713206338),(1520,1085496165540438178),(1521,1153056760309465214),(1522,134153036538019),(1523,1130537659036631188),(1524,1153021016046551056),(1525,8855419053362740494448),(1526,609136625549358428175966994566),(1527,1080995317645164735),(1528,578539513939224389471367449420518606520361),(1529,968389929234120836),(1530,1720444885033402462),(1531,1144046262788169902),(1532,107599010100150317097787465),(1533,9408947483511157833926),(1534,981886983952621719),(1535,16712081640),(1536,314474553079800153585719410768),(1537,140204444647649),(1538,12147818629),(1539,1139534412930891924),(1540,139104932864183),(1541,77380587633871627650638044),(1542,92367097602088),(1543,136350716829736),(1544,20771378191898562058808354532296720404),(1545,9445872508951871283362),(1546,9408924973760431661218),(1547,15827720793143261036564),(1548,77077913344483372103573544),(1549,8560302652482071896104),(1550,14429905044),(1551,1116985072269467688),(1552,633902378359595183829352505478),(1553,616568496803853235665827733544)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2282606cc0d1141 0x1864612c8a3086e 0x227c60688b11846 0x67c0d08a92981b) (w 0x2924156840302ee 0x1d644f987210e62 0x20441d2808b1847 0x344004831304d6)) (q (w 0x1d4441b8897002e 0x3cc25288990c1a 0x228c07c8a2701ee 0x122422f844f086e) (w 0x135426b84d906ae 0x15342e788a9114e 0x226c42b8b8513fa 0x1fac31e86b11156))) (q (q (w 0x22b45f082cb04ca 0x36c05880bf10b2 0x28c459889f181e 0x303410988b50aba) (w 0x84e450810f0222 0x227a2aec2c5112d 0x11c1be45cf886e 0x10b421784a5181b)) (q (w 0x22c1658c22981f 0x1d3c36a80c917c2 0x117c23f83bb1022 0x22b41d283f309ae) (w 0x2164455889b10ae 0x1364135863d0ce2 0x2236ac3131152 0x20da5a6c37d169a)))) (q (q (q (w 0x29b40798b4d0daa 0x1d4400b80670fd6 0x303c06d804301da 0x229c1ab88ad0aae) (w 0xa0404d46d5913e 0xa062b989ad1372 0x26a23f5c0f31405 0x22bc44c82810fb6)) (q (w 0x22cc31e89fd14ca 0xd5c2f88b850146 0x20dc44f860b114e 0x1abc51385ef0fd6) (w 0xa062e788a30c32 0xa043b686d51131 0x2e1410980a31166 0x182c2f885ef0c32))) (q (q (w 0x1abc513860d112e 0xfea051c5cf1146 0xdf43a889fd00ce 0x1441d883cb01da) (w 0x134c21484d5085a 0xa0651385ef0c32 0x1abc14084890145 0x28e2e788a30426)) (q (w 0x307a2aec55d1131 0x1b2051c89f0146 0xfdc1f9800f0012 0x28c28b8c1a8dab) (w 0x2b5c2ae40a3913e 0xcfc1a08321064a 0x300a192c859115a 0xf3c5ea455d8c16))))) (q (q (q (q (w 0x306404f83fb0796 0x134c45883b1064a 0x187c253828109aa 0x22d434e85cf1146) (w 0x27e45082130146 0x19e2051c69714b1 0x1140864213946e 0x1a8c3194281857e)) (q (w 0x1b1e36387da864b 0x275623682e913a9 0x19223ecc6930fb1 0x1a9c60946498d26) (w 0x28de03381109407 0x8ec0db4a5981a2 0xaf415d850901ea 0x1dbc2f585f10c6e))) (q (q (w 0x2d3630d80a30d2e 0x22925eac6090649 0x306604f8c1389d2 0x306e07c8a53085d) (w 0xbfc19d83230ccd 0x109c5ad43239562 0xf4c1be442785f6 0x1034611c42f085a)) (q (w 0x3bc0874c278c32 0x13f2615c0631853 0x19e21b4c59d06d2 0x26ac19d4c2d8b36) (w 0x3dc0874c2f8386 0x149c4544c3180c6 0x33c0854c33913e 0x30de023810e986b)))) (q (q (q (w 0x10c0884c398856 0x3cc0854c3b8216 0xa74119818e987b 0x8e431281b6987f) (w 0x310632286768473 0x18c2621c539115d 0x1bc2884c458c2e 0x13742784c478a1e)) (q (w 0x150c26e8a0e9893 0x53611f814c941f 0x9d430d871d0b6d 0x312e1ec85b48e3b) (w 0x6c42d889e1174d 0x313602781b693c3 0x313e30b85430c61 0x140a5b9c4d916e5))) (q (q (w 0x284c2df49f793ee 0x31462cd8b2d1427 0xcec14f823516b5 0x1a1a558cab1064e) (w 0x8bc0db4c538d2e 0x315659a8674845f 0x315e26c851909c9 0x31660ae815f0549)) (q (w 0x1ee262dc63d122d 0x1abc2694c5d936a 0x3186229845718bf 0x1f8437883130281) (w 0x18da0a0c9b70926 0x186434b8c639842 0x19c53388b898cb 0x1cbc3f8881704d6)))))) (q (q (q (q (q (w 0x5043ed815502a6 0x319448d89b70c7a 0x318447e8bd5122e 0x2e41a180f3107a) (w 0xd24216842901b6 0x116c08988d50696 0x44e30c845708b2 0x23f20a0c0690dc9)) (q (w 0x152c1be445b98be 0x126c4e1842498c3 0x23d421a88f898cb 0x114c22b845b0226) (w 0x2cc05c810a8227 0x23d422288f08173 0x44c22dc91308a7 0x18742d486828227))) (q (q (w 0x206040813898cf 0x38c1a4834718c9 0x319625384d48273 0xd0e00980090685) (w 0xf440a74c6987de 0x3241424c6b89aa 0xb5417b812298db 0x31c6311842e98df)) (q (w 0x31ce1a583471695 0x2f52634c3f318d1 0xb5c09283230be6 0x182448488650676) (w 0x244c08982ff0d46 0xfc426a432388a6 0x31de366878a98eb 0x48c16a82d70675)))) (q (q (q (w 0x244c08986a30646 0xf4c21742d588a6 0x1c441424323885a 0x18245134c798c72) (w 0xa1263ec6a318f7 0xd141a480c90b16 0x2ce059810a8b17 0x44205cc0b905a9)) (q (w 0x14ac63942d580d2 0x3206135863898ff 0x320e47e844111e1 0x2dd44874c8591ea) (w 0x3226306829a990f 0x1a1a634c90918d1 0x2ca16dc2db05ae 0x2e12059c12517fa))) (q (q (w 0x2cd427e41258a2e 0x23e421b88f097fb 0x2ca646c4a71917 0x323462982db064e) (w 0x185460185eb11ea 0x32043c040b38d5e 0x18343058b751172 0xcfa16dc34b0692)) (q (w 0x323e1228c81860e 0xd1c2cd8bfd1659 0x23d25fec63d0696 0x23e44788c91886e) (w 0x32563578a271927 0x241444d878f18e5 0x9ac4fe85530e5e 0x183416d88b9121e))))) (q (q (q (q (w 0x2cc48d863d192a 0xd2c1a48b850a2e 0x114c489811311aa 0x2ce64280b9122e) (w 0x2e621480510859 0x135a089c0f71871 0x243c03286d50d56 0x3c5fe847f021e)) (q (w 0x12a4252891b0242 0x3dc0058909094e 0x48664184570912 0x245c08988f50a2e) (w 0x246c4d4883c88af 0x23f44e884a70952 0x23c45ba84410f02 0x115c4828547121e))) (q (q (w 0x44c24488f50a2e 0x4844824457922e 0x23d408984570a86 0x2cc46a89170a2e) (w 0x4861bb842a8227 0x10ba089cc7d0225 0x18d408785ef008e 0x44c059861901ee)) (q (w 0x44e2c384f08167 0xb6a22bc04f085d 0x18cc28b860918b6 0x2cc64942db8c6e) (w 0xa4617c82908167 0x133a5fec54d0c6d 0x43a267c3df0912 0x324447c4c3980ca)))) (q (q (q (w 0x1a0c5f7868698b7 0xcda639c61517df 0xba41424c8393d2 0x302e3078c0a9923) (w 0x134a64ac5970cd5 0x9ac3974c978d52 0x326e13582849933 0x327613582c51921)) (q (w 0x31a2059c0b308b5 0x3c1a14c69801e 0x2f662c38bd88687 0x31a61f7890918d1) (w 0x4821a1c9090685 0x137427a412181ee 0x2da63078b68993f 0x328624f84a50685))) (q (q (w 0x162a651c72f0e3d 0x329640b858b85d2 0x321a653c6af09a9 0x1c5428b85510aa6) (w 0x7404f875b0c6e 0x9ac064858b0832 0x27e48b83450692 0x322a2c5c43711f1)) (q (w 0x27c45c860d144e 0x11fc26488f5102e 0x27e653845f08fa 0x27c40bc6af09ad) (w 0x4ee03e813a813f 0x114c489809f11a9 0x1354650858a813f 0x27e04f88f511e2))))))) (q (q (q (q (q (q (w 0x162e22f84791949 0x27a643c60d0c65 0x27e22989130d5e 0x18ca652c40b0171) (w 0x317c48944cd899a 0x114c48984cd08a6 0x2ce45ba44cd813e 0x74463f8193120a)) (q (w 0x1cfc38089ad149e 0x17c1c687490e82 0x23c43f8853d049a 0x31a41f883cb121e) (w 0xf7c1a283470686 0x324a59cc655003a 0x114c4898c938c32 0x23d4135858a9953))) (q (q (w 0x17bc306845d1172 0x2ce465484cd0bd6 0x114c48980b311aa 0x245a266c01d013e) (w 0x114c48984cd1402 0x31fc50a85c28b17 0x1fc429e824d0b36 0x31a41f8890f11e2)) (q (w 0x199422e85710686 0x18241ef80b311aa 0x2ce622989130d42 0x93463f805f179d) (w 0x243c47887f10a7a 0x11dc1a18c6907e2 0x246c482819b1672 0x17cc2fb86150c2e)))) (q (q (q (w 0x235426689170b16 0x7404f84531226 0x20f41898138899b 0xd0c25084a31236) (w 0x133465083cd11f2 0x4e604f88d5003a 0x18dc16d8553121d 0x128e26584a11236)) (q (w 0x1aac265c5530c6d 0x162e2298913099b 0x15cc48d845f1801 0x24144808c7308ba) (w 0x15442f585ef122e 0x18cc50085170a96 0xe6c1ef80b30c6e 0x27c251858b121e))) (q (q (w 0x226c46a84531226 0x152c31a40b38272 0x244c35780b28273 0x1a0c48d40b388a6) (w 0x117631982db0bd6 0xf341e7890f0d5e 0x2354059834318d2 0x2ce04f84531226)) (q (w 0x2ca1a1c61918b5 0x2ce22989131926 0x23d464682db1235 0x114c48988d50686) (w 0x2cc1f9890f11e2 0x17cc50042db813e 0x2412251c6090cca 0x293c5ba8c7f141e))))) (q (q (q (q (w 0xe343a0873f135a 0xd161a2834700be 0x152c2f58c730b65 0xd0c22e86370c66) (w 0x14f41a24343921e 0xb6c25183431136 0xf7c229891311aa 0xecc1d783b10722)) (q (w 0x1fc41f9890f11e2 0x1abc04f80b307ea 0x23d204fc4531226 0x3212059c8f10882) (w 0xdf4214409f813e 0xd0e13280a885b7 0x43a1a2c0db0551 0x102c216445381f2))) (q (q (w 0x128e0d581e488bb 0xa022c5c61b0f25 0x30dc1be428181ea 0x16ce217842d07a6) (w 0x1a3e304868f0c65 0xae23f8c54717fd 0x1ab42ab483d8642 0x2cc5c288fc91ab)) (q (w 0x240463084309203 0x10b421784a516c6 0x23f430d85ef0be2 0x10c604f80f90166) (w 0x10c4480c6af0c65 0x27c05988fd0c36 0xaf2059c8f51916 0x2cc22d44318c0a)))) (q (q (q (w 0x116e0d582be8167 0x43601580330219 0x189c02280471835 0x24161ca84ba91fb) (w 0x44248dc8fd021d 0x2f52507c02b0066 0x184c14e4b398c36 0x33c14e4b6384ea)) (q (w 0x1a0a5bac6130306 0xd1c5b34bcf894e 0x47c16e4b678696 0x2d8e0c18b6285bb) (w 0x3c00480130ef5 0x3543bd4c37927e 0xde45f94c5b819e 0x2fce311842b085a))) (q (q (w 0x31a606680d10ef5 0xa6211ac23506c5 0x281a639c18304ee 0x182431a4a0784a2) (w 0x18742874c7f8c2e 0xeb4225838e990b 0xc2c1888a249917 0x63601a818c991b)) (q (w 0x5221b4c52306d1 0x14e44be41498162 0x245f54c938a4e 0x172c6454beb930e) (w 0x1974142865b003e 0x9c0f04c8b8506 0x218c1424ca18062 0x187c2058bfa90c7)))))) (q (q (q (q (q (w 0x18f41748a7a97f7 0x32a6173865c94f7 0x4ba655c43b10d1 0x18341924cad81aa) (w 0xc741b943258c36 0x5741b5850286e7 0x1a5c0d74caf82c2 0x20cc18387869963)) (q (w 0x1f7c59686750926 0x5742cd84ff13ba 0xd5c4364cb382c2 0x5840ad89ad09ce) (w 0x21c446a8a26996b 0x21a465a878f195e 0x221c2a9854d10f2 0x183413a85171966))) (q (q (w 0x21d4192888f0c7a 0x32c4449887d077e 0x235630d860d0c6a 0x1962659c61b160d) (w 0x19bc3e8880d08da 0x21e42b98b710e2a 0x145c2a38543110e 0xefc43a88d51966)) (q (w 0x223c65888930c7a 0xc9613a860d064a 0x15cc5b88b450cb1 0x3e421748d590f2) (w 0x2996532876c9963 0x32ce436844510d1 0x32d6438843f10d1 0x32de43e859b09fd)))) (q (q (q (w 0x139a0d4c1010351 0x32e60b0815b06ae 0x18aa65dc24d1651 0x13fa65ec6ff0f82) (w 0x1d2a5e6c62b179a 0xaea3a5c0cf01aa 0x32fe31281b1063a 0x222a660c44510d9)) (q (w 0xc961928cb39966 0x7e416c8b6904cd 0x43c0fe806500c6 0x1d2c180823101ee) (w 0x1aa40e683410676 0x1844440815905f2 0x145c6578868839b 0x21a465c886c8e97))) (q (q (w 0xa4428b854d10f2 0x21f43a5878f135a 0x1a8450086370c2e 0xa460e688711102) (w 0x32d23a5c6050539 0x736148888b039a 0x199a148cc5d0c55 0x2ca262ec47d0b26)) (q (w 0x2b0c3808c59191e 0x7346558874996b 0x32ae3088a2710e2 0x330e445844710d1) (w 0x32ae0e688751956 0x73443a86a31985 0x1d0c27f41cd9956 0x2a6654c85c48e87))))) (q (q (q (q (w 0x19d2655c60d144d 0xee41a64cc3951a 0x21a4220886c998b 0x331c5a08874998f) (w 0xffc4364cc78c1a 0x33260b0815f0c72 0x315c28b8c4510f9 0x15cc664878109ca)) (q (w 0x20ca664c16102b6 0x32ec07187e70122 0x1e5c56187010552 0x21f4434801d195e) (w 0x5742a8854310ae 0x1abc440815902be 0x331c4388b850a2e 0x224a3f3c32510be))) (q (q (w 0x21e4664863d1806 0x18340e6888f0fce 0x7363578cc710e2 0x215c3cb801d1969) (w 0x2e1428b8553195e 0x221c59b886910fa 0xc9442f86af039a 0x73666388710c1a)) (q (w 0x21d4663843b10e1 0x19ca0e6c869039a 0x222a192c63d091a 0x73643481cd1982) (w 0x1f9e43c857316e1 0x20ce30982ed18e5 0x70c56b89ab1701 0xc84531488b985e)))) (q (q (q (w 0x2cde29d862a94c7 0x21e25b8c43710d1 0x2aaa5c0c8691972 0x2ca41418307048a) (w 0x2b0c38086cd18b2 0x216c161815b02be 0x12043344b29839a 0x30be36687968cd3)) (q (w 0x135a5b8cb7110d9 0x14dc65c4c59879a 0x132e35684ca98e7 0x1db62f785f10ed9) (w 0x1e2c594885f144e 0x151c43c886918e6 0x21c45ff85170a9a 0x132c42b86ad16e2))) (q (q (w 0x150c65b4b2990da 0x1c5c52787150fce 0x221c0b0815d0e22 0x2e020b0c5171652) (w 0x2e0643685170aa2 0x19642b9879310f1 0x223c43a863d08ce 0x1a5c35186af1126)) (q (w 0x18645c0863718e7 0x2ca44438b7110e2 0x1f5438b871510da 0x18646394b818d9a) (w 0x2ca44438b7110e2 0x31ce36687d510da 0x21e444785310fcd 0x2ca4443860b0c12)))))))) (q (q (q (q (q (q (q (w 0x2e0442b87170e2a 0x1864639862e9703 0x18be5c08b7110e2 0x2e045b88a2710e1) (w 0x224c0b0888e9703 0x18bc5c086970d46 0x21d4220886882c3 0xd02317c86d0d5e)) (q (w 0x224c088842703be 0x57c14489a5017e 0x20342f5888102b2 0x21e443483571492) (w 0x182c3f387890eba 0x2ca4443862f144e 0x223c0ad81610a2e 0x2dc4438861917aa))) (q (q (w 0x109e43681cd10b6 0x281c4d9831b1125 0xb7c1a0833b048a 0x5742a5887d084e) (w 0x182c43c888102b2 0x2ca4443862f144e 0x21c430c8bd5111e 0x9141a0415996e2)) (q (w 0x72c213c2df0637 0x299442f82c30506 0x1e2c380815910ae 0x17c4305888f0fce) (w 0x5745138bd50bde 0x21c430c815b02be 0x216c594888716e2 0x18bc28b8161039a)))) (q (q (q (w 0x2354297886882b3 0x119c43c88930c7a 0x223c43a860b0d2e 0x2f545c286350c6e) (w 0x221c5b888710c32 0x5660ac886d1652 0xd320adc29108f5 0x11f464a415d806a)) (q (w 0x58617f848282bf 0xd020e6c3f309ad 0x564659448385be 0x18be1908a3482b3) (w 0x136a396c34b0e59 0x1854347434b8696 0x586353816089b7 0x314a347c617188d))) (q (q (w 0x183c5ec475d8c2a 0x6a631381a88fcf 0x306a406c51916d5 0x2c61348578c4e) (w 0x217e2f48b1290b7 0x222a36ac3ef0da9 0x18944f048698d36 0x21c63548afc90db)) (q (w 0x2f4a43ac6251735 0x9e45ba48798a3e 0x220628f8b1c90fb 0x2a7a436c32b10d9) (w 0x194c619488789b2 0x16bc25586829117 0x2a4a447c5eb0bd2 0x89416680ad007a))))) (q (q (q (q (w 0xaa40e582870506 0x2b0c38086cd08f6 0x8960ac819b04d6 0x8940e582030505) (w 0x66c13587010d9a 0x8b436781ca8407 0x22040cd851f044e 0xf405686be844b)) (q (w 0xa1c27382a90042 0x1be452189ad136a 0xa8404f826b0df6 0x66c28f817309b2) (w 0x64143402182b2 0x27c13586cd0406 0x100c2f3403d8542 0x161435f83610c7e))) (q (q (w 0x6c1c183ab0b7a 0x1e2c27384e5121a 0x73c0e58039007a 0x1b1439c87990042) (w 0xf1c150809f14ae 0x13640cd851f0a06 0x158c0b9826b044a 0x179a010c1591102)) (q (w 0x179a056c6470812 0x1ccc32083611522 0x5641d58ad5173a 0x1ad420087348407) (w 0x80c32380ad0bce 0xeac2de82050042 0x1e2c27384e50706 0xf1c150809f007a)))) (q (q (q (w 0xe40e588810ac6 0x66c28f8503039e 0x2a0201cc15909b2 0xee433540ad8d22) (w 0x8161db815c8407 0x8961438c7709cd 0x13f2113cad109fd 0x2f02116c4d906d6)) (q (w 0x3b43bf436192de 0xc06c438381ee 0x15d427143ab8016 0xaa21dcc5e106aa) (w 0xaa21e3c2b517b6 0x28da204c0df04e6 0x3b461a458581aa 0x124c24789588b7b))) (q (q (w 0x211424688548bcf 0x11b457745e78bce 0x25c4299892c8c8f 0x77408846919466) (w 0x1f940ab880a83bb 0x54c0aa87e282af 0x2c3c3fa415582ae 0x55e1f383ed1256)) (q (w 0xfa61f683e91259 0x1b3e2f885e908b5 0x3c00480130f89 0x316426947339002) (w 0x187c25384328e6b 0x88c11585c48e73 0x1f8e1938b5c8447 0x10aa449c9ad0fd1)))))) (q (q (q (q (q (w 0x18aa46ac043008e 0x27864d4890d93da 0x2cc433c49ed858a 0xc4c07182aa946f) (w 0x190c24a86729493 0x125424c8a249503 0xfc4004449582b2 0x5643ca449987ea)) (q (w 0x2a4e0ac8b2e8f2b 0x1b02045c1590115 0x5641d446c182b2 0x2a560ac8a948753) (w 0x1ad20cec1590339 0x56400046b582b2 0x2a460ac8a908003 0x1aea2e5c1590b95))) (q (q (w 0x56435f46bb82b2 0x295e0ac8a568d7f 0x1c2a046c1590119 0x564567470b82b2) (w 0x1b160ac86c4953f 0x28920f5c15903d5 0x5641274a2582b2 0x2b3e0ac8c8c849f)) (q (w 0x322a431c15910c5 0x344522415982b2 0x1afc52b4ad1819a 0x2c4e1b6850295fb) (w 0x228a379c6f3057d 0x78258ec94b02e6 0x1ad43684b2980d6 0x5ec35f86f48d6b)))) (q (q (q (w 0x1b461f385c482f7 0x4c004800f0f6d 0x172c1c746f592c2 0xaa42f184fe965f) (w 0x11ea598cac3149e 0x67c2d383111986 0x189c07d842c96bb 0xedc1014b6b881a)) (q (w 0xede0b982868407 0x2dc60f3802903c5 0x2b1a530c5ff14c1 0x11640914ac782ca) (w 0x235408440bd817a 0x3e415e410981ee 0x11d2091c6050bee 0x10aa22cc70d0ee2))) (q (q (w 0x5ea23acbf306fa 0x7e1418285003e 0x19c58780790141 0x19cc1e285be8143) (w 0x2b643dc89d10b42 0xde4289417b8f82 0x2bda0d6c623035a 0x26e452184710192)) (q (w 0x126024868c878b 0x2ee449084451269 0x1c36222892a8bef 0x116a3b8ca0f0699) (w 0x1bf43ee445b8c4a 0x14940cd86750396 0x321a37ec63d0b36 0x1cf257bc6170666))))) (q (q (q (q (w 0x43c06880cd00a2 0x64c02b85150222 0x2e6436181d31052 0x1e2c38a801d0e02) (w 0x5cc22087f312c2 0x24ac456857306ae 0x152c4c7893f130e 0x2f541b085170a8e)) (q (w 0x2bdc46587a70c6e 0xe5c2b582450c2e 0xccc2b683a1073a 0x2bdc222898a95ef) (w 0x261c13188ac95ef 0x2bde57b892a96eb 0x15a42b7860f0ccd 0x13bc0ae84f09703))) (q (q (w 0x5762b68569072e 0x262c5cdc4471255 0x2f060b981d2973b 0x24fa5e9c70d1315) (w 0x2ea46024af795ee 0x301607c82be97b3 0x12e260dc439127d 0xe744c98be3064e)) (q (w 0x2ec39e44b98742 0x2ee61d810b0536 0x30ac0c7854d04cd 0xa64196873d03b6) (w 0x2ec2fc861b019e 0x183405186370c66 0x2f640fd81f703e2 0x24fc5e98333065e)))) (q (q (q (w 0x76e60d89508177 0x9ac0f8c291054d 0xdf42174291858a 0x1c36386893e97b3) (w 0x2c608780b10221 0x11ec57fcaff03a1 0x77c45682c30336 0x2f8e28b824500ae)) (q (w 0xb0c0cd8aff054d 0x27e41434c1b84d6 0x3dc59549f9854e 0x2f8c08780b10e7a) (w 0x232c57b897b060e 0x1c344c586370176 0x3d439e4c278666 0x77c0db4c3381d6))) (q (q (w 0x30cc08782bf008a 0x239c30d86330be2 0x1c344c58637184e 0x309e57b833303ee) (w 0x309c3c280f91655 0x11c42b98c10986b 0x18243334c1185d2 0x1364608898f188f)) (q (w 0x1544495836106ae 0xe841ce83970ade 0x7c2629c5170ad2 0x145c629898b058a) (w 0x2fc01881e5127e 0x1a44c388290222 0xccc18382630282 0x6e43c280db065e))))))) (q (q (q (q (q (q (w 0x9ac613800303ee 0x30d447380bb1196 0x263a0dccaf712f6 0x25bc4148b811922) (w 0x4440b980bf01a2 0x91428b8be30396 0x1bfc38f8a430336 0x9ac16182a70e46)) (q (w 0x13ca0f8c78501b6 0x5cc088896f0066 0x306c0e5805702d6 0x7c431b898b0a52) (w 0x66c15387230dfe 0x9ac0dc88ad0586 0x1e1406d8c3511ce 0xc1c2b48245184e))) (q (q (w 0x2bdc4bd832f0666 0xa1a05dc0bb1196 0x9ac161819b0d96 0x7c60cd847a8373) (w 0xcbe290852916e9 0x4d2199c63d137d 0x15bc62344f38b36 0x1ab45fe46cb8ad2)) (q (w 0x26fc386898a937f 0x2bde5cd86f4937f 0x66c5bac2bb11cd 0xc4c1994b818326) (w 0x264c42688e717c7 0x1e6c34e87eb0d72 0x2744221843912c2 0x262c4c7862b0f72)))) (q (q (q (w 0x17c4305860f127e 0xe741cb85e90bde 0x149427d80bb0742 0x25bc4df88ad130e) (w 0x43c07b873c9837 0x1dc427b473d8162 0x15a41cb81cb02d6 0x22b44c385250ada)) (q (w 0x30d61cb8770984f 0x13dc08880311865 0x15b42b48057186a 0x22b40cd88e70572) (w 0x3fc3cd4c358326 0x2ccc249848d109a 0x1bd44c981570b36 0x1a8c3578697131e))) (q (q (w 0x7ec44282450ab6 0x13ec1d0839d072e 0x13c445689870a4a 0xae461a81d302d6) (w 0x309c0c9819b11ce 0x15b42b482451836 0x26fc4c385250176 0x171260dc8ad12de)) (q (w 0x1bd44c9859b02ae 0x18ac4c586af0d2e 0x1bfc38087c10f56 0x7ec44282451836) (w 0x14941d0839d072e 0x22b44b789bf130e 0x576305815c9837 0x65c07f8bd70a09))))) (q (q (q (q (w 0x15e45678a2511ce 0x197432c820b059a 0x1e6c199893f08ce 0x26e452789d1109a) (w 0x124c246848b0922 0x2ccc3d187a10912 0x91449581570da2 0xe741cb81fb110a)) (q (w 0x1494484855f0742 0x166c351898f0c7a 0x1aca245c6971326 0x30cc2428a350cda) (w 0x2b040c582750cde 0x1b2416488cb0c26 0x7437a848b1316 0xe5c2b783351836))) (q (q (w 0x2ec2b483a1073a 0x25bc4df8987115a 0x122e30f8bb0866b 0x13fa324c56b0c92) (w 0xa1413485e31702 0x239c3668a4f0c4e 0x242c3e187b90f36 0x264c2cd862b0872)) (q (w 0x20a446580c90c92 0xe741cb82ff05f2 0xb7c00e85250742 0x122e24586848c93) (w 0x117c32e863d1326 0xb7c49f856b0ade 0x122a359c98f0676 0x19ca245c56b0ade)))) (q (q (q (w 0x166c31e85c5099e 0x2b64359848b1326 0x1ee43e089b913a2 0x19244c78b370f76) (w 0x2e744b0801d0676 0x9144c5893f0a4a 0x25bc4df89870176 0x2892245c335115a)) (q (w 0x289c3cd44cf8af6 0x1ace21d892a8c93 0xe741cb8b1f0c91 0x182c19a86498742) (w 0x1a1219ac96f0916 0x76a245c6970c2a 0x122c4c586850c3e 0x76e2b7856b0176))) (q (q (w 0x262c0ed869d15ed 0xe5c2b5856f0916 0x76e05d83a1073a 0x742364c0ed0215) (w 0x2e02414c2c70336 0x239a426c62704ea 0x5cc465884d1052 0x26fe28f81d303a2)) (q (w 0x239c46581730371 0x1cf407c80bf01aa 0x91402b810f0222 0x6e619a88ad0a3e) (w 0x740dc8cbd137d 0x2ec1228b9b12c2 0xe843cd88ad0a3e 0x6e619a8397073a)))))) (q (q (q (q (q (w 0xa0c185820b0041 0x26d4521826b03e2 0x26b427286f9149e 0x147c26c81730df6) (w 0x82e35186ca8043 0x15cc4c386ad0675 0x2ec16f820b131e 0xaec62682bc8417)) (q (w 0x82c14182690e7b 0x26b4272802111ce 0x2ec0fb86fb1486 0x264c28f84d909f6) (w 0xe843cd861903b6 0x6e44c58397073a 0x82e19a88ad02e6 0x66c47380f90571))) (q (q (w 0x5cc10581cb0326 0xcd428f80bb048a 0xe741d0879b115a 0x2134473420b872e) (w 0x26cc4c7484d8336 0x26fe35686a3130e 0xe843cd884d1956 0x232a560c397073a)) (q (w 0x2ec1228ac10416 0x76c4c98335115a 0x6da105c1b91316 0x48c15c842f00a6) (w 0x7dc16188e701f2 0x18ca560c619115a 0x232c306884d137e 0x262c30c820b1582)))) (q (q (q (w 0xe5c122879b0372 0x13ec05d83a1073a 0x76c4c98335115a 0x840e541b9963e) (w 0xcd61f5892a8417 0x258419d866309ad 0x2dd2331c3df07da 0x71c3158193058a)) (q (w 0x1e843d28a4f1496 0x232c1b0866313ea 0x17a42f886110c1e 0x198e1d0839d072e) (w 0x2b1415c81d5021d 0x75631582c511ce 0x1f0456c833513e9 0x199c5ac88cb03aa))) (q (q (w 0x7dc2b782450cc6 0x98439980bb0ad2 0x166c1cb83a1073a 0x98c4c3832f131e) (w 0x7560ed89930372 0xe740ea86a915ed 0x7564c783970742 0x7de30486a30c91)) (q (w 0x7564c781d51316 0xe3c10382cd0e15 0x2fe4272809b06d2 0x26b44dc8a4f0896) (w 0x1e8c3d08c010452 0x13644d984f30ae6 0xfac1b08b330b8a 0x18dc49585170aa2))))) (q (q (q (q (w 0x157c1d0839d072e 0x81e31e859b1212 0x122422384d512c1 0x24ac1fd83eb1666) (w 0x914103898b065e 0xe841ce82610e66 0x261c0ea859b072e 0x76c4c981b904c6)) (q (w 0x25bc2a8815c840f 0x2ccc2608c010ae6 0x262c35786f507da 0x98439982450e1a) (w 0x166c1cb83a1073a 0x98c4c381db1326 0x57610381d50372 0x261c0ae85231255))) (q (q (w 0x25820aec1b904c6 0x117c1ef8157102e 0x26e43d586590b8e 0x221412286fb0e02) (w 0x264c31e851703f6 0x15bc2b580bb0916 0xd842a389870ae6 0xe840ae897b0a86)) (q (w 0xa0a0abc39d072e 0x9ac049c1d30126 0x2fc08841b982e6 0x15bc304866483ab) (w 0x1d8c46541db8ad2 0x18cc4c782df0c1a 0x1abc00e8a010676 0x13c40c684ee83f7)))) (q (q (q (w 0x8a600e8c18840f 0x134a166c39d06f5 0x7ec4b7432f890e 0x27f43d388ad130e) (w 0x262c4b08b8518c2 0x24ac49f84450882 0x2ec1ce82cd0c46 0x254205dc15d12f6)) (q (w 0x2ec4958379086e 0x2ee49f815d12f6 0x262a0fdc04f0369 0xb3630b86231762) (w 0x18cc22086af12c1 0x1c344c5860d1256 0x5744bd893f059a 0x1b0c00e8960866b))) (q (q (w 0x25bc4c3844102ae 0x1e9c2a3892b131e 0x22b40c9824517aa 0xb34287851503ae) (w 0x25ec05d856b127e 0xcd4465856d02ba 0xa9205dc93f17a6 0x1ee456189d115c6)) (q (w 0x294c21641578f86 0xb36078810e82bb 0x15ac2b7861f179d 0x76e0ed898e866b) (w 0xaea1b4c51909e5 0x5cc10542bb8be2 0x672105c51f0336 0x221a1cec26d04de))))))))) (q (q (q (q (q (q (q (q (w 0x1ad403044c186ae 0x117c23381da80c3 0x13ce220893e83b7 0x157e31f84630cb1) (w 0xa62324ccab1195 0x115a331c5e90bf2 0x14c1be445780a6 0x1b0e2cf8a248d6b)) (q (w 0x18d2386c63d0cb5 0x1acc4a847338c32 0x1abc4b087330d67 0xf9c49547338c6e) (w 0x15cc28c846713b6 0x1ccc305896f127e 0x166c351898f0c7a 0x1abc4b0868f12f6))) (q (q (w 0x1ab44c3856d0ad6 0x15b631b86971326 0x24aa399c6191655 0x2e5c5f847a589e6) (w 0x1f243e787d1149e 0x24044b0481789b2 0x1dbc473484d8f4a 0x2694141899304d6)) (q (w 0x1e2c366834105be 0x5cc1ab857309d6 0x151c456892b130e 0x145c05d856b0a96) (w 0x24fc0fb898f0ada 0x232c3d289610d5e 0x2542442c84d0c1a 0xdac0c988e710ae)))) (q (q (q (w 0xe34578887906ce 0x1e2402f8701155e 0x221c0b988010f16 0xd5c45683df07ee) (w 0x261c49585530baa 0x145c05d85690ad6 0xccc4c947898ada 0xc1c21b8951066a)) (q (w 0xd5c271878113a2 0xcfa19ac4d90ae6 0xcd449548018176 0x22144bd87891002) (w 0x24fc426860d1196 0x145c3d289610d5e 0x1ccc0fb898f0ada 0x25bc30586328e67))) (q (q (w 0x320419947898e66 0x1414400c9dd0fbe 0x25442cd819b06d6 0x186c30c899311ce) (w 0x145c05d87890c2a 0x154445681f7131e 0x150c4bd854d130e 0x15b4399896f1256)) (q (w 0x1abc279896083ef 0x19220fbc92b03ee 0xc8425c88e70586 0x13ce3d289608973) (w 0x7dc2b6854b0452 0x199417f84848c93 0x15bc4c786090d96 0x1ab42b483a1072e))))) (q (q (q (q (w 0x7dc2b685530452 0x183416188ca872f 0x1854190863311ce 0x7dc2a9833f115a) (w 0xe8605d86ad0ada 0x76c2608b450cb9 0x18cc306893f1196 0x24ac324897b0a2e)) (q (w 0xb7c2a6896f115a 0x18f435680bb0682 0x8a44b083a11326 0xe5c0fb856d0aa6) (w 0x2cd415a41db930e 0x25440cd848d134e 0x76c30d861911ce 0xcfc18383a11326))) (q (q (w 0x22b4495864912f6 0x1ab44b0854d12de 0x7dc2a982290176 0x76e4c383970ada) (w 0x25421cbca270d65 0x263c3048a2713ce 0xcd449f43a19256 0x76c324897b0a2e)) (q (w 0x15b4495855112de 0x2ec3d28961067e 0x12e424543358742 0x15ac2b789930c2a) (w 0x205c241809a890b 0xe5a05dc0bb0ae6 0x18f405d896f0c16 0x15b428b84850b36)))) (q (q (q (w 0x22b40ed864912f6 0x7dc19a822912c2 0x14c50240bb8742 0x14e0ae842d0856) (w 0x2ee05d86af09e5 0x28920edc16b03a5 0x2fca0fbc5770aea 0x43a19ac0f30f0a)) (q (w 0x5cc141439780c6 0x136026837c8743 0x19ca242c26d0505 0x1e62248c4910b4a) (w 0xd7c27344b98d8a 0x66435d44f382ea 0xb8c32d4569953e 0x15b6512856b8c82))) (q (q (w 0x2cb22b7c5a3153d 0x24344d346498c7a 0x7ae0f586f68ce7 0x15e432c83a70b7d) (w 0x1f0456c87bb1372 0x68e0f581a2874f 0x2ee49f80bb17a5 0x13fa0f5c5ef0fd5)) (q (w 0x166c59686b38bb6 0x1b2e2308a248d8b 0x73a37bc0e50d75 0xf60b984d9007a) (w 0xba0dec1bd038d 0x2084017c0d305ee 0xbe435483408e67 0x1e660d985128f13)))))) (q (q (q (q (q (w 0xc5c18e816503f9 0x1e9605d82bd057e 0x2db240bc0191779 0xc2c620484d8c8a) (w 0x9ac0b684f890af 0x91c54f488582e6 0x118c56a42478496 0x120440d424b88de)) (q (w 0xb8c24248ad9246 0x23bc5548998890b 0x232e05d88951062 0x239e31083210d0d) (w 0x74a484c19b0a09 0x12c11c42098412 0x13742a084ee8097 0x24ae05d89aa8473))) (q (q (w 0x27a20fec0bb03f9 0x2ec3d4493f8176 0x7a605d81e88f53 0x2b5a4a8c0bb1571) (w 0x2ec5ad49618176 0x25ee05d8b8692df 0x7024c3c0bb1389 0x2ec35b41c18176)) (q (w 0x262e05d8b188d6f 0x181a4c7c0bb1741 0x2ec3eb46078176 0xbce05d82f28faf) (w 0x224c9c0bb1649 0x2ec51d40098176 0x26ce05d8a769357 0x8524dfc0bb164d)))) (q (q (q (w 0x2ec58742158176 0x3e05d800e938b 0x240a009c0bb0025 0x2ec19449038176) (w 0xde05d80368653 0x1b524f3c0bb16a5 0x2ec04846d58176 0x27a605d8be08123)) (q (w 0x3052434c0bb10d1 0x2ec50149f58176 0x1f6605d87d89407 0x2ac2502c0bb1551) (w 0x2ec4384a3b8176 0x281e05d8a0690e3 0x320a24cc0bb0931 0x2ec0244a778176))) (q (q (w 0x28605d80a08093 0x18e205dc0bb158d 0x72a320c64104e2 0x20c39e4aa9848a) (w 0x2abe13a86210642 0x1efa0e0c6b10381 0x12c0a74ab18012 0x3c418f82b9057a)) (q (w 0x184c337404b84ea 0x2b065d387b09573 0x26aa399c7331185 0xbe430889ab97ca) (w 0x2400987b0958b 0x2b3e009877c958f 0x24009800f0f69 0x2be08a80ae95af))))) (q (q (q (q (w 0xd0408ac2f51255 0x24ac19d4ae3867e 0x2b8c128825912c2 0xd0417d892a95c7) (w 0x3c5584af7867e 0x24aa58cc013161f 0x2c7e19d834104b2 0x1c00681651581)) (q (w 0x1d42560c01102ce 0xcfa592c0090026 0xbc4593c92b140e 0x1a4e3498b1f05fa) (w 0x854419864d18b9 0x282c1288301140e 0x20ce30882f90f12 0xd0419d8317140d))) (q (q (w 0x1f5c5038af89657 0x139257ccb2b05e2 0x1c2c1a54b5389b2 0x2d662a28c9e8697) (w 0x2b3e004800f159d 0x59e0b381630539 0x19b403d807d0b25 0x15cc275407b827a)) (q (w 0xbbc17d8b2680fb 0xbee34e82ef963e 0x19b606680d10f6d 0x1ea3eccac10fb1) (w 0xa6c14b85ff0306 0x1a0a03dc6110606 0x3c00a4ac187aa 0x2ba593c0090026)))) (q (q (q (w 0x9f422d40af84de 0x2c960078b2496b7 0x7f2563c00f158d 0x17fc5064317862e) (w 0xa6c03d817d010a 0x6043088297027a 0x216354883280f7 0xcec1a08259127d)) (q (w 0xbc4503860682fb 0x1aa40bec17d05fa 0xa6e18e83168303 0xc5e3088be50109) (w 0x7840f3854f0321 0x28362d186749067 0x17025b6c6b11409 0x32c57e4b758b46))) (q (q (w 0x6440f14b81818a 0x1943e64b8796e2 0xcf64f4833c9737 0x2cac4bd825112dd) (w 0x2174345888c9657 0x1c242884b9d82c6 0x2ec62a588c69743 0x8ce13a82330f49)) (q (w 0xdce13a837312c1 0x4e2334c6a10cd1 0x10e44974bbd8c36 0x2f3c1df8922979f) (w 0x10dc45e8437086a 0x2f4e2a58c44979f 0x14424ecc9d90135 0x11e444e4bd78b56))))))) (q (q (q (q (q (q (w 0xfc41fa889c97c3 0x1a941fb84d697e3 0x306e0328a44982b 0x30a2613c4390f95) (w 0x24fc19d4c2980ca 0x2b4e5698b029867 0x30d603480650ef9 0x2c1c31b85f503d1)) (q (w 0x165c33241e98aa2 0x18344804597920e 0xa8e15183329203 0x273c3e489d10c72) (w 0x249c16f84d90136 0x24b448086170cc6 0x300c499863d099a 0xa8c0e349078c1a))) (q (q (w 0x1e0452789d10c72 0x249c26c859b18ae 0x241c0b589010c2e 0x133449689251576) (w 0x183460189330c7a 0x7a40348b9a838f 0x248c46c81c710fa 0x10d41ff841b0e36)) (q (w 0xbe442f41c7886e 0x13345ea86370aa2 0x71c0f4c9230d42 0x309c5e78435086e) (w 0xa8e5ca8b74838f 0x217e2a9869f0c6d 0x170209cc6170271 0xcc66242018402)))) (q (q (q (w 0x17e414e84f509e2 0x67c27f40338bea 0x15e4267487d8b3e 0x11e423f8012899f) (w 0x241e3518bd29203 0x19d20e3c1c70f05 0xcc559422b8456 0x2f82019c5510306)) (q (w 0x12ac44e418388fe 0x300c4cc44ab8942 0x18340194b7592c6 0x11e44808b0e8067) (w 0x11dc23e8b18961f 0xcec2c8893e972b 0xdac40645918cce 0x1b3e3678bbc9737))) (q (q (w 0x2f3e2f485f509e9 0x28925e9c54b124d 0x1e4a5f0c46f08c6 0x12e42c147938aa2) (w 0x31062a586368973 0x18c2623c4af09a5 0x2ad46084c4d8c16 0x324629c47105d2)) (q (w 0x1dbc0d28c4a98b3 0x17c42f58ba711ce 0x122c625875c834b 0x96612c82511256) (w 0x18da3aecb8512b5 0x312e492876f8aa2 0x31761b8836f165d 0x1f32639c9d31605))))) (q (q (q (q (w 0x1a403286bf0156 0x67c0d081e114ae 0x3c44284c838326 0x11dc23e889c9917) (w 0x324604187d6991b 0x165a64ac85f1259 0x248c45684df0be6 0x22b63048c4b0c66)) (q (w 0x249a64fca2b11b1 0xe2622cbd3188a 0x1c441af8caf949e 0x13640108287044a) (w 0x32ce161826b02e6 0x13e2442c1711109 0x8c410a44f982e2 0x19a617f8668842b))) (q (q (w 0x32d62a3854d12d5 0x32de470854d11d1 0x1e2c3c08701195d 0x9ac26c817309ca) (w 0xca62e48328995f 0x1fa2121c2430b25 0x1d7c3ad86cd0e2a 0x172611d82b88b27)) (q (w 0x1a3a334c6090cd1 0x13b44d5475b8b32 0xbe43518609010a 0x13b64428286810b) (w 0x6341a682fd0405 0x150427784f1006a 0xd626e860f0b0e 0x30620c6c04f0a25)))) (q (q (q (w 0x183c089475f8592 0x5a442c853510f6 0x227a089c51702c6 0x8fc19f41698232) (w 0x277427980388a6b 0x1c7c39189ad0dfe 0x1fa6135817309b2 0x26ae0c4829b0675)) (q (w 0x32e652789d10d89 0x1b0265dc0f10529 0x144a03ac13100ea 0x44c44441319742) (w 0x1f32089c53b0376 0x2e860098009001e 0x31aa65ecc991191 0x16ac3eb44ad895a))) (q (q (w 0x1f9c4f44c6b8ba6 0x326e1628c9a8fcf 0x7c2379c6250de5 0x147c5a94cc18fd2) (w 0x81c10b84f096a7 0x183c2f985f516d2 0x85e2a6869f0b0e 0x32ca278c5411891)) (q (w 0x2a34616469f8a3e 0x16743614a8d83e2 0x2da60b682828d87 0x280202cc05903a1) (w 0x9d46564c498c32 0x313e3058c4e995b 0xee2443c51f110d 0x1a743f143b98a5e)))))) (q (q (q (q (q (w 0xd261a48a908fc7 0x122414c5291051 0x14dc26040498c42 0x576313815c8983) (w 0x82a030c0b300c1 0x1a6c531420b8586 0x1f6615087d894c7 0x282057c0c1015d)) (q (w 0xb0c01040a1800e 0xcd625483348043 0x7da267c561099d 0xd1c62e41f78ac2) (w 0x9661318258868f 0x1b0a3f4c2c30fd1 0x32460846c38ac6 0x1ee181807a9523))) (q (q (w 0xe2181c51f195d 0x183c2c8403982e6 0x2360a8808c8b23 0x320a442c2c31109) (w 0x14741164c119252 0x7c616181f0845b 0xf1218bc2f9062d 0x147c3f443c585d2)) (q (w 0xe616180388fd3 0x3042546c2c31519 0x14ac4be4c1191e2 0xc1c0f84c5d8a7a) (w 0x32be336810a9907 0x32ce32584770b2d 0x330e52786ff0071 0x331621b84db1265)))) (q (q (q (w 0x1e3c15484211211 0x199a210c19b0e3e 0x185c49342438486 0x22f446c869f17aa) (w 0x248c6048cc5113e 0x2c82663c437086a 0x126c5618b910fc2 0xc1c42081f101c6)) (q (w 0xa1416f833b0b22 0x66c2cd84211486 0x145c2f98927125a 0x2f541358c4f042e) (w 0x21ac45e8925170a 0x302466388d9113e 0x1a8c4918229198a 0x248a10bc435086e))) (q (q (w 0x2c8621a86a3886e 0x212662ca4f1211 0x10dc10b8b2110d6 0x5e41ae8346842f) (w 0xa2420c8643084a 0x2bc3ab8c9914aa 0x1f843ed87dd0d9a 0x38c26c826b07fe)) (q (w 0x5dc60843478936 0xa22608c16b02f2 0x7dc6088c5718ee 0xd1c33d86430c8a) (w 0xc4c11082511722 0xb7c3eb80e30936 0xf0c0be82431082 0x166c22f847d1742))))) (q (q (q (q (w 0x9ac26c8cb30b2e 0x24a44358933192a 0x22b42f985170aa2 0x18dc64f8c451896) (w 0x217c59086a11402 0x10dc30488bd09b6 0x7a410b80b3086a 0x7a621b8435042e)) (q (w 0x80c2e885ab05e5 0x13bc0c5834d07e6 0x18442a084dd09e2 0x1f2a0fbc5870d4a) (w 0x10d44b241e983d2 0x22dc06488148407 0x206c06488bc842f 0xd1e064882485e7))) (q (q (w 0x324411434d918e 0x17cc33444ef918a 0x7a421b82f317aa 0x59c04245ab9642) (w 0x7a405f86090b56 0x1c8a0b3c7cb1642 0x4c55841e995b2 0x227a2d5c4a11206)) (q (w 0x14cc45346699032 0x5a2334c8190cd2 0x21620b4c1191886 0x10e40b341138226) (w 0x17d430182bc90bf 0x14cc28d89268beb 0x2494293896a8a37 0x14cc435451b8a36)))) (q (q (q (w 0x1484493487b90f6 0x290c44948ad925a 0x240e4e280a49127 0x2ac623b847d186d) (w 0x85619d82150681 0x78c5b8821b0321 0x78e11881fc8323 0xe3c2ba83e30b7d)) (q (w 0xb9452b421b9502 0x9b4142457585c2 0xbfc35482149503 0x310e18389ca96e3) (w 0x15ba622c3f5186d 0xf8c2e385c50afa 0x11ea123cad5048e 0x2d6a1f1c311032a))) (q (q (w 0x1a460d456f81d6 0x3960728b568afb 0x1afa56ac29b0f51 0x2d5e2ba80c1018e) (w 0xe82278c60f09e1 0x8dc3eb4b5b84d6 0x64260dc33f0682 0x152405d85d30b0e)) (q (w 0x7b40f7832c8177 0x174e1618c188323 0x1c043668817076d 0x5cc1818b530f16) (w 0xc0e0cd826b0a3e 0x9ac18187070741 0xad40e28af08e0f 0x2d4e21f8922838b)))))))) (q (q (q (q (q (q (q (w 0xad264ac4a118cd 0x45c54f4c9f8336 0x5d41ad84e69967 0x324c45641758a6e) (w 0x22b643883fa89cf 0x66c64f89dd0ec9 0x24b429289268ecb 0x148c4544c5d98ba)) (q (w 0x317662e88af113e 0xf201ac1f70069 0x2d4a01ec7010336 0x1c3c01e41f7887a) (w 0xbe4103403d82e6 0x302c50d85fb05fa 0x271430342078b0e 0x302e0cd8cb88e1f))) (q (q (w 0x27aa5f2cbe510b9 0x1f5a649c59d06de 0x29c1a0833f047a 0x1f12663c26100d6) (w 0x340b181651652 0x1bda0b2c011000e 0x14e449946f781be 0x23a429c88d88f8b)) (q (w 0x332629988229653 0x20aa3e2c7c51331 0x243a665c81b0a72 0x14cc491490f96ce) (w 0x166451b4b6792b6 0x333e03287b6999b 0x24ba640c9c51901 0x8a668c9650876)))) (q (q (q (w 0xd6c063807100b6 0xf542da402382f2 0x189c5188a1880b7 0x18bc2f880a280e3) (w 0x16d64a780f9018f 0x334e494844712bd 0x335649e84451251 0x239466a85b51311)) (q (w 0x1ef431545b59322 0x335647e874c8f7b 0x42c3c2810f019a 0x335e07c82e9104e) (w 0x19e2218c4310859 0xae40ae83070912 0x33663138bd482bb 0x9f422b87850e99))) (q (q (w 0x3e431382bd0c0a 0x2f241ab893c8e9b 0x25e43d3896d1252 0x26b42b285170e86) (w 0x1d0e2b186790fb6 0x2f262b38cd70135 0x23245e486ad1309 0x1d0c2c58b0712da)) (q (w 0x158c33c87db1372 0x1d3418381930c4e 0x140233cccd9131a 0x145c285897918aa) (w 0x10b41b385ef1432 0x159c33c84890856 0x3e431385650ac6 0x14063a683070326))))) (q (q (q (q (w 0x10bc22b83d318c1 0x18dc2f78a65085a 0x1d341578501144e 0x2de2157c0f90c4e) (w 0x5743ed89b919ae 0xabc15f82751192 0x189c2b18cd9131a 0x3354087415d81f2)) (q (w 0x24a2157c0f90f0a 0x1f74525862b0a7e 0x140621684891776 0x15942b185291799) (w 0x140420682ae8a17 0x262407c86270ebe 0xaba280c1bb02ba 0x15bc15745298b7a))) (q (q (w 0x1d0e2068c0e8cf3 0x3e4313810f055e 0x14044558cd30cf2 0x5744c485291192) (w 0x17bc214415d91ca 0x14061ab8a90855f 0x5764a7815d0b69 0x1b6a294c1950ad1)) (q (w 0x9f459f4117822e 0xb3403480650ef6 0x19fa166c61b01e2 0xad44ee87df0b5a) (w 0x162c3048939128a 0x7641838a190c6e 0xafc15e89350326 0x9f4075885b1276)))) (q (q (q (w 0x1943bd891f0ade 0xb34421861b00d2 0xa1453a865e859b 0x15a617480c908e2) (w 0x181c2b7c2ed13d1 0x28ea2c5c1c3130e 0x8dc1c444af895e 0x16b629884ea8713)) (q (w 0xdf22dac477192d 0x280c45646078172 0x16d233cc3950736 0x217c46045b5893e) (w 0x17a415d46db917e 0x25540b38a1e8577 0x1d3625088e682cf 0x1aa423b867909ad))) (q (q (w 0x250a33cc5b510e6 0x19e442f8a1f1456 0x1894648475f8d52 0x15c45df866b14c2) (w 0x135c1ef85c70b8a 0x114431587c115b2 0x280c4a088710a76 0x251c57c82291142)) (q (w 0x19e442f875f10de 0x1aa4325874d08ee 0x21cc42f886e8c97 0x2ebc17c89aa8cf3) (w 0x2ac42c7866a8e9b 0xd5c5d5466b986e 0x25cc29b892e8ebf 0x3a60748994915b)))))) (q (q (q (q (q (w 0x1aa4456860f040e 0x222a103c5171162 0x1aa40898169006a 0x44e00980d8806b) (w 0x12f2445c6271961 0x1f5c65d829501f2 0x1cd426b83fb02be 0x1f6432586a909a6)) (q (w 0x19e214ac8711406 0xa5614a864b8ed6 0x217c3ecc5f712a9 0x1d3456248ad9812) (w 0x1d36354864b15f2 0x217c473c5f71285 0x22b449a49ab8836 0x288a456cc091356))) (q (q (w 0x21c43a688ad01f2 0xa54240864b15f2 0x1b408842958d52 0xe240fd464b81b2) (w 0x1d36300851483f7 0x25ca438c6230852 0x233c4bf88eb0d3e 0x56a456c8b1133a)) (q (w 0x210449383130336 0x236445e8933113e 0x10a20adcc5d088a 0x183c27a8bcf0c02) (w 0x2b630f80ac9357 0x156c4d5815b1159 0x24ec10588da915b 0x251c4508451117e)))) (q (q (q (w 0x26ac4568a3b9272 0x29862ad80bf0062 0x324408817310f1 0x2be40ad88ce95f3) (w 0xbcc277834d06ae 0x26ac51d88ad042e 0x298408880570052 0x7ec438855b015a)) (q (w 0x129426a83cb079e 0x3b4325800914da 0x1dc451180f301ee 0x8a414a86a91892) (w 0x56e23b848108fa 0xe0c3a980c90d3d 0x1ec43df80150f6a 0x7ee07680f70ea2))) (q (q (w 0x32341a6c4451741 0x192e23b847d0ab7 0x24e40e4816b0125 0x2504228853d0372) (w 0xebc02f826b05be 0x236c0af83f30766 0x30dc45087f7117e 0x135c1148295123e)) (q (w 0x1aa4269849f0e6a 0xebc0e484ee8127 0x204459383a10766 0x326c14180c902d6) (w 0xa0e16f82ff04d6 0x1b34141815f0699 0x1cd4114862b0f86 0xd433442838d52))))) (q (q (q (q (w 0x2e1410340358506 0x1bfc0ed42078a2e 0xa144b987170392 0x20b412680c90372) (w 0x17c16f82ff132a 0x57c1f983b3075e 0x22c444e8805125e 0x8a41358035040e)) (q (w 0x127c39a84d718f6 0xd604986a909a6 0xa5401a8bb511d5 0xd604986a918f6) (w 0x233c0dcc4451179 0x56c049803503b7 0xfd4103c6a918f6 0x127c39a84d71632))) (q (q (w 0x84a141c6a909a6 0x2b5c0c989d10c46 0xc4c54681570f72 0xd3c1a9883f0c56) (w 0x2c945638b5f0746 0x2fac0b4800f0026 0x30545f883f50932 0x129c2548283006a)) (q (w 0x134c39a8489093e 0x1aa463d829509ae 0xfc432540358452 0x1354252855a82af) (w 0x11dc23e86a918f6 0x31ec0ab815a8427 0xd410980350d52 0x129463a8206806b)))) (q (q (q (w 0x55e01a86a91562 0x1cd424f8c450125 0xd40ab84d709a6 0xddc02a40358d52) (w 0x3dc5d68063011e 0x31d202ac66b0ef6 0x1542ad808f894a 0x8c423b80d504ce)) (q (w 0xcec0af8215180e 0x16f45f283010fce 0x18443c48ac505f2 0x1aa463d803504fe) (w 0xfd46508086806b 0x1f5c6638c1b11e6 0x594538811105fa 0x9840358341067e))) (q (q (w 0x4a02ac6a9012e 0x364082837d0782 0xc5c41980bb0756 0x29c41c481f503da) (w 0x1aa4128833f047e 0x11dc0894093806a 0xc5c04983fb09ae 0xd41288a7100aa)) (q (w 0x17a44f240938d52 0x201448587ec8177 0x1c1457e41138fde 0x16843ca8a9301c2) (w 0x2744144867b02ee 0x1d1437886cd0046 0xe343a487410e7e 0x20b44ca897306ae))))))) (q (q (q (q (q (w 0x2624428892f133a 0xc1c135890b1286 0x2edc475415787be 0x22f422288be82b7) (w 0x56c0ab8165919e 0x144428b85450226 0xa5404f85fb0c76 0x5f41c48221062e)) (q (w 0xb7c53881f30d26 0x94419f823f0682 0x76c51042078d52 0x38435d41db862e) (w 0xa240bb8795153e 0x1d0437886cd0046 0x19141ab838d0e92 0x24bc4ce882d12e6))) (q (q (w 0x242c2b38a1f10a2 0x56c0ed815704d6 0x183c28885170226 0xd9c10386650bda) (w 0x15c05d842f181e 0x2ac07680b1081a 0xfcc1d9848901b2 0x11f426b84d307be)) (q (w 0x27c05f8093074a 0x15418b8c7b052a 0x1a4c0be83890442 0xd0416f8a7103e6) (w 0x94419f823f060e 0x326a049c0350d52 0x1dec38f80c91486 0x1efc162826b054e)))) (q (q (q (w 0x3b43d88a45002a 0x24c0858c3b01b6 0x29c418b8c7b052a 0xcfc183834105be) (w 0x5601a86a904a2 0xe2400a8ca105a9 0x5601a86a904a2 0x1c00487d702bd)) (q (w 0x32448540938d52 0x203c43781c910f6 0x58c430885d111a 0xbfc3eb83b3075e) (w 0x11f40af84d705be 0xc5c3548c7b052a 0x55e222877a8227 0x4c44e8ba1001e))) (q (q (w 0x31ec00a80930226 0x5601a86a90b6a 0x24e28b89ab0d21 0x236a089c2911769) (w 0x36c04981130522 0x2ba089c3070856 0x1d42ba86bf0806 0x15c42e187ab0dce)) (q (w 0x67c0d0860f0cce 0x7944bf85550b36 0x10ac06d819310e2 0x2be0a889951312) (w 0x25fc2b8859b0b85 0x56e3078b590cce 0xab20afc5e9055d 0x9ac057815b03d2))))) (q (q (w 0x21444ce882d132a 0x44c4a188eb100a 0xc1c21580db013e 0xa540b289ab0a2e) (w 0xf0c02a831718f6 0x1cd43b8848108be 0x3cc1e780ad07be 0xd04122833b0856)) (q (w 0x29b41c880350486 0x129426a83cb02be 0x2fc16c86a9002a 0x1a416a8031140e) (w 0xe641a0833b002e 0x3b407b80350fae 0x1aa426a83cb0856 0x2ac015094a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,139103322169550),(14,15099961385),(15,419244492735331102007930362238493387800582),(16,89767428043307229095829545),(17,126034243265919892595023877),(23,1026941673467609245),(25,1153058409173917865),(26,139103322169512),(27,9408947495606255190178),(28,7261835529744121302002566739337220),(30,71951727255941422761915239876901904425),(31,12027664488512367419431),(36,77078245444448234050519202),(37,999899734738272415),(38,126457663250575),(41,609136020754357679691429855382),(42,1139534415212691618),(44,732891938021731965830582026247),(45,1080995317645107374),(48,2656412220204165152772),(55,1121523314164293729),(56,9187523502031695700118),(58,3166850113202627106908418604445470220431294481),(59,1153045214095081631),(61,76473413518672111051448468),(62,107599010140684363212816420),(64,544759511306613043529272934533),(65,1153056756819443887),(66,1139547610023370914),(68,17181409343),(69,38365811920806453636391324482660539411576364630033),(70,389300641935232441916208542080267184160785),(71,1153045214095073425),(72,1153021021282099345),(73,5132043908046045580174709824102505),(76,124806717800596),(77,14020088513050473963580),(79,1491011),(80,837764648178663557),(81,17114800372),(86,9408979019154581078231),(88,1204360),(89,67),(92,1108007568553951367),(93,1153060609405583580),(94,116010960257179),(97,17180385341),(99,140204444147862),(107,14020088513048594579485),(114,93694961005834405560000519),(116,1117024657037140009),(132,122060220301447),(134,13221675141),(138,1148522921024987298),(139,1032478867289171909012273487901),(140,131949516365865),(142,1139531116677685405),(144,122060220784775),(145,118211661512887),(146,16711950441),(149,1906761925468508367274303178326035),(151,1031423832416747653),(152,628947897750361596845895303334),(154,314474553079809160784839688240),(155,77379554269379043970416786),(156,136905574113449),(157,8117490733720444027025),(160,11342684293),(161,824257697989820468),(164,999886538451083406),(166,1108016912255041711),(170,711654512695975969),(171,657599221734514761),(172,284377893859581741964303672503540174671538277199265798),(174,7181353014),(175,134705074331846),(176,139104395829405),(179,1139547061610004600),(180,131952670613609),(186,13134536697924534214661),(189,113945944521174806136946767),(192,1139534412125585567),(193,9150598491985956544632),(198,74357498236005667501695111),(199,1026915284316102788),(200,1144019320927789214),(206,2150190453584585897409895756611588),(209,262474118076930293647676858374),(210,77380661398327724590162089),(212,968374537145360519),(214,8560329705974398263431),(215,140754199961781),(218,819750800968704134),(219,1035923583082487942),(220,98964167368756),(222,886398317425758372751909134373),(224,1085491217536819362),(225,140753663074477),(226,2089338279360887753965761592606728),(227,761165517469425716),(230,1153054010859290829),(234,1114133),(238,128104447385748),(241,860289795288826018),(245,1108020213608800415),(248,11437445230550093045801),(251,15033376855),(252,9003038032051945513128),(253,345765104721474054072374532804511806816341),(254,102266259734690),(256,111225344864161882049978405),(257,1117015860943970389),(258,14832672933),(260,732893450322704616687311069192),(261,38387195256937462955900969),(262,126941195826498353548787724),(263,1040435979809603759),(266,9445872510600199241890),(267,6715425576530815139861),(268,113260906135695),(269,37272551695187691657453164375678201947836954255426),(273,13577312602188096593959),(274,2109620692288900960889202582781972),(275,7261870194180952373618037546737702),(276,15100870713),(277,14093884496541143916583),(278,13208364209366677250121),(279,1035925232349929606),(281,9076897063191639670932),(282,1144046262788145329),(284,9003096605238333579460),(289,633901773896676373164203802812),(291,4416048466056957611287766147088211074752135209),(293,119688268305299409180672066),(295,33853833920188962826453008),(300,77078245493992227595428002),(320,1107986125593673863),(327,963870386419851397),(328,4464580474287509905430),(330,16980385975),(331,103366241058964),(333,105015642783906),(335,1153061708313116862),(337,945897415875457571913424764975),(346,13208332683068834390054),(347,140200014946454),(348,104465886920854),(349,134702926586022),(352,968378385771700374),(358,1121496923871715412),(359,130870721258093759498174490),(362,11342610565),(365,74357424408490929508958342),(366,75564874335441879278280851),(375,1153061703682113693),(377,810733700538499093),(381,1148541611380326557),(385,32644797613768524266119209),(395,139103321890985),(397,17181409329),(401,1108003719927685270),(402,14093884498193632993367),(404,9408947495606993428642),(407,77380550627781393375658140),(408,136905574064311),(409,14093884498193834369086),(410,1040455223410442399),(412,140750106255527),(414,9445818437715709345954),(417,1085481869137510536),(418,11437661400033671921702),(419,8486204891529061244949),(420,32039670540121858879045636),(421,32040297805993102333558828),(422,981897982155628629),(423,896305396087570564),(424,950348591616016516),(428,125350030385157),(432,1026940575633997924),(433,1144046262788145326),(434,16644751480),(436,38388006967746293205024816),(441,9076649365212134449314),(445,117661570228358),(446,126457663250566),(449,1144032512986611838),(450,118209782243382),(451,125351037165641),(452,17181302951),(455,15053020595190753755202),(457,923326993851793540),(459,10067517575),(460,932334193106534532),(462,2150190453584401461496005454520324),(463,986377388634980484),(464,93091014622876103306788905),(467,113945870734198511432958029),(468,172884213875445638383925584918761343156265),(469,98966516703367),(475,93091014604860055328464916),(476,13134590742770001485897),(479,136904298651829),(482,15385147554160190070813),(483,2089338279360887753966861708214294),(497,93696436745360302525505577),(500,131947905556497),(508,92365486891048),(516,11437373169657520111635),(523,8356662278590716477052135865229353),(528,8437754773363609411126034650513449),(531,17180368945),(533,122060220711062),(536,9076798001592627814550),(550,9298239956233342033961),(552,1080943081043664937),(553,14429905032),(555,1108003719927357575),(556,2150173130585465956269840052797468),(557,1040432131183288470),(558,1108007568822427798),(569,1135032458745126981),(570,67103316016394208050987140),(573,11437260579666835972134),(577,17181311037),(578,11363757331797856657444),(581,1148555360645005502),(584,14093884496543895789647),(586,2576128491667288936085707345477676),(588,1013429776952729733),(593,8560329682331811217544),(597,9408956494009484279928),(598,9445746389467654250646),(599,9445881507350200967325),(604,277331515939669825596911108140),(608,107598198429891477224464425),(611,1080943080238358569),(613,16712081577),(614,136905372737705),(615,309519165997544756919495245870),(621,17114833145),(627,131956831363177),(628,11275083816),(630,231997675199921141856040808626261644378003478927261702),(632,9335137998565105508516),(633,107598235323386772274356229),(636,1900389513039731463417044860373756957269681058753605156870),(640,2535581006341135292618279110483997),(643,131407277514886),(644,77380661420841874503426226),(645,4464594007626447396902),(653,126459139006569),(660,2150098843603716459575852614696964),(666,140753528815791),(684,8855464055267173736489),(686,140204444524769),(687,1711436585126027349),(692,309521886043722871594081992733),(693,1711436585125765173),(694,517249969098023311461261407400700556984364),(695,1085471426193268898),(702,1116985626119446648),(705,13429734148748914294828),(706,12147892357),(709,1153054007906025631),(712,77380587633863377756111007),(713,844307751627136604152753627156),(714,1135039063399170220),(715,633901773896676373164203974876),(725,77077323039681759478710324),(726,107598567396306944564469796),(729,1108011966600462486),(731,1121500773102297238),(732,1144045712428351662),(734,14429888659),(740,1076464776828543126),(741,1842008532686258180),(742,3514711),(743,92364815900712),(745,92362802389045),(747,77380661380308928101482672),(750,63140865368410444705342629295335899156),(755,1144031963700273247),(762,124807321936022),(763,1753209),(771,74357424408490929508958407),(791,140200014921878),(795,17181909224),(796,1860053722890649650),(800,15237573608719084118071),(803,314474552489409743442361442333),(804,14093884498193834369118),(808,1148555905367113890),(809,126451958226985),(817,135802303979684),(820,125355600846953),(822,1008892638194090080),(823,134152566751389),(825,38388007003775639510040632),(828,16980295843),(831,141303955308628),(836,1121531005711491109),(837,1121496924677243028),(839,9187550532977523703905),(840,131956697145449),(847,314467903544966805623409025044),(849,123151745474645),(857,13208422760010325221414),(858,126457663250599),(859,105015844151461),(860,74357424264358147099336872),(861,1787965337157812228),(862,1042370297902406326266942881811),(863,1823994134176776196),(864,3166850113202627131669033295454382120826470417),(865,279808000370424893023302664236),(866,945894393560867997995703713830),(867,1724947384947671100),(868,14429618323),(869,20771337609745775615891122542405337132),(870,3547445),(871,1121523313090568342),(872,111225344864159682557190192),(873,1107986125593690247),(874,8892344073304956797065),(875,16643981399),(876,124826092160020613624643610),(877,139102583685172),(880,3416349),(882,10537205893),(883,3547421),(884,9371765743541136334889),(887,3514655),(889,8781695141205171814550),(890,1008926177124515936),(891,14647106643980540108804),(894,21104030014091576947150446275720454180),(895,3481897),(896,3547433),(897,129359563983575473029791770),(899,419270416474529977786601226243887751143465),(900,1144046262788087982),(901,1842030525603495980),(902,1711437685778645052),(903,9445570729838854267025),(905,6510272596),(906,3481957),(909,16913186940),(910,1121500773102297223),(912,3449143),(915,2576175538829575279709225532833823),(916,14499618272979467206722),(917,2271899778577775274351287710793772),(918,218259904036963),(919,1878068121400131634),(920,1896082519909613618),(921,68917036850263168278495260),(922,140752589652175),(923,3252551),(924,9408852905719624155286),(926,74357424264358147099312296),(929,74357424422001724364054665),(931,3449191),(933,1098994319703179412),(934,9076870067984168173734),(935,1153054011597389999),(936,756685010740740136),(937,1026900988382969956),(938,10939457609),(939,3416405),(940,3449173),(941,9187523510829667180641),(942,1121523865865715808),(943,107598382910852910686052425),(944,8412535051706494820393),(945,37783101282014371540017193),(946,2576121065840441939717401652568095),(947,12282224788),(948,86867257663518),(949,14429905059),(950,1103508366972870824),(951,140754200338601),(952,1671365),(953,729663412976517192),(956,3514721),(957,80273342496852),(958,1134987379439861884),(959,1143994578694602878),(961,98961885667380),(962,1228933),(963,1121500773102272671),(964,139103321890992),(966,12080308276),(968,123707206164600),(969,136905708314793),(970,389300641935207681905832873525591345864708),(972,74357498236005667501957255),(973,981902380337037398),(975,1080944183911415920),(978,1107986125593870486),(979,16711999717),(980,1040435979809554582),(982,126450683011157),(983,963850593599782998),(984,819735405523927094),(985,77380440041902439904624808),(986,1035908187637710950),(987,1008886589873487968),(990,209465086115896),(991,810728206269186100),(994,1144046255204147305),(995,1121499673590669445),(997,136347495620693),(998,80273342496840),(1003,139100905914530),(1004,16644751446),(1009,1148555360443572383),(1011,77380587593330981109899426),(1012,93997782959226897801060393),(1013,1108009217821393055),(1016,16712081639),(1017,107598382910851808959569961),(1023,13577744952702006001712),(1024,108510537836082069515411559),(1030,13208440776058035019846),(1035,89464347826474012186419205),(1036,125352446599209),(1044,89464975227449398050234376),(1054,140200014823574),(1055,711649014467035166),(1062,1720444882952609823),(1067,1720444882952609847),(1069,1121522765482082451),(1071,16979255381),(1073,419245489656327940694835022079388746301444),(1075,73752887527039391577047177),(1076,140203907260578),(1078,1153061707843035311),(1080,8781690632659889864870),(1082,70428452356703584127434902),(1084,255046175978743031858834210824),(1086,108203030288100962167349295),(1088,13208364209366676987945),(1090,421971238626495623837783361260723659489286),(1091,13134545706772720951337),(1093,118211594469559),(1095,9445881518349948297423),(1097,1032474637598514405937420509204),(1102,1117012568181407864),(1117,1116993323036344440),(1125,9445876949321391718428),(1130,122060220211335),(1131,732891938021731965830582009873),(1139,16644751444),(1145,860283745827127432),(1147,8560329705973257527462),(1149,8560329705973257527465),(1150,118209782030471),(1151,77380144857964065217847501),(1152,1013431426018943123),(1153,7674683293264038183052),(1154,9371954918370355814558),(1155,1139547611298848937),(1156,108202919607636518030991401),(1158,210564597743672),(1159,13208949690512576405571),(1160,1035926876180766772),(1162,138546787311701),(1164,8855473082259450224692),(1165,118209782136967),(1166,1144039658134085701),(1173,140200551743650),(1183,105014904504479),(1192,633901471333153050184327233708),(1200,103915996954786),(1207,103915527094429),(1213,1153022121733275805),(1219,1153054008375787679),(1221,1153054008375959714),(1223,1153024869572796561),(1225,1153025970359517329),(1232,991329),(1233,15034138745),(1234,314474553079768617940953825316),(1235,1720444885033271358),(1236,14093884498192558907423),(1238,3416421),(1239,100061397295158),(1240,1148536116574019782),(1241,1153024870982107281),(1242,3383607),(1243,14093884498192760234015),(1244,3416445),(1245,3121505),(1246,794711),(1247,1153061704957182097),(1248,1153061708313116883),(1249,103670074928321627548999702),(1250,102266460979345),(1251,140754200436967),(1252,11437260579666835972118),(1253,93694961032856553415680031),(1254,1135011022027219100),(1255,38388006967746293205008422),(1256,3383679),(1257,3137917),(1258,38388006895683748747452445),(1259,1144039658134380649),(1260,13614260143428863828028),(1261,309521886228302930912586989648),(1262,3481959),(1263,139646433157205),(1264,314474553374930038865850195999),(1265,141303955292256),(1267,9408852892523538170004),(1268,132503634845858),(1269,13208364209916567396422),(1270,314474553374930038865783070751),(1271,1153058410180100168),(1272,140202833854684),(1273,3449141),(1274,1148550411634221218),(1275,12654934865557425012774),(1276,153521491862242325274445398036),(1277,11363739315200122454036),(1278,136905372786913),(1279,968378385771675798),(1280,139104933036257),(1281,139104395649186),(1282,1153054008040243357),(1283,102266461036706),(1284,105014904209492),(1285,140753663131817),(1286,14093884496544566591535),(1287,1613957),(1288,136905774579798),(1289,14130714927699797540944),(1290,3023207),(1291,136905640345652),(1292,136905574121655),(1293,9445872508951536042172),(1294,3514653),(1295,139104663568468),(1298,262470492037476332793191841836),(1299,140754200461527),(1300,1153055653079203912),(1301,140754200461495),(1302,134698228056116),(1303,140754602557599),(1304,1108020212937572502),(1305,125352446664809),(1306,1148522370866495638),(1307,314470926191642825358326612016),(1308,314474553079800153584981114928),(1310,81919253839900),(1311,1108020210789826710),(1312,309521885785468468857410125844),(1313,3416373),(1314,1116972980930379896),(1315,855784546259771542),(1316,93696436884972440863948831),(1317,3449209),(1318,1013428126947205270),(1319,3383655),(1320,13171443699621292458022),(1321,116010759012502),(1322,3449175),(1323,1819512527466643500),(1324,10537279621),(1325,963869282008637492),(1326,2576175538829796645145559173505041),(1327,963862684938870824),(1329,140203907276969),(1330,8597151127729539006632),(1331,12147990664),(1332,83021986971678),(1333,83021986955294),(1334,1153054010859249871),(1335,633902378359595183829956673735),(1337,1040445326731427912),(1338,3121461),(1339,846773498512949407),(1340,1391681012522254396),(1341,14020097521897922011165),(1342,106389051217826614903808017),(1343,117654254436425),(1344,11363464597822077575188),(1345,16912449633),(1346,12080390196),(1347,1720444885033402430),(1348,3121463),(1349,12214607926),(1351,314473645684251975838515740710),(1352,2535581006341135292618278774939677),(1353,2150128559605231334346751075393563),(1354,314470321470415540720478142508),(1355,1589839396126556220),(1356,10957874947021486030896),(1357,11363464596172743024676),(1358,1026920778719633462),(1359,1783483730447679532),(1360,1711437685778645084),(1361,314473645684224953690660061215),(1362,314474552489270129104999727135),(1363,107598124629397786098835497),(1364,89467041267289802433413156),(1365,140750240481341),(1366,8855464076159572877366),(1367,9445881510100389503144),(1368,1139534415615606868),(1369,1153058410315186357),(1370,309517654471344368206515503124),(1371,136353804124245),(1372,125906229543069),(1373,1080989263283986504),(1374,1026919676791791668),(1375,1026920776303419446),(1376,77380661420849020725223623),(1377,3547447),(1379,981897982156128310),(1380,14130714926600017281072),(1381,936841640957542536),(1382,9003042535651304448173),(1383,1135026966690889852),(1384,1116979029250982008),(1385,7708197100478707265419444872773700),(1386,1040432130780577942),(1387,1035947774888738918),(1388,3481969),(1389,2924841),(1390,125352446599252),(1391,1135032458745421929),(1392,79172421296209),(1393,1153061704487477410),(1394,12752126013),(1395,1040432131183132807),(1396,11437233557519181594646),(1397,711638566623240276),(1398,8855148793948214386743),(1399,38388006873161902185701407),(1400,732891031327367257607480066056),(1401,1108003719926767639),(1402,7674638263315883761806),(1403,1153061704151875741),(1405,936828446616682629),(1407,93997819650032720083730440),(1408,1228821),(1409,14020088513050473963612),(1410,14020088513050473570349),(1411,136905708339381),(1412,314474553079800153585719427120),(1413,314473646385435442613234032681),(1414,3137893),(1415,68010231742057156204273716),(1416,126035128867289459990429732),(1417,108202698242201285311119367),(1418,943342954769967026144683524116),(1419,9445818464106941358256),(1420,981897982156111924),(1421,111225344864159682825683021),(1422,8412679160296561352741),(1423,1153061704957239458),(1424,15033098325),(1425,633902377437140857407310209076),(1426,981897982156013608),(1428,1080963974248079414),(1429,1153022121263513757),(1430,14093884496544566927454),(1431,262470492037476332790507159556),(1432,8783305930102920443747412010647574),(1433,314474553079809160784370073648),(1434,3137895),(1435,1693419987928547369),(1436,16980582583),(1437,2535603289261842429467073706270749),(1438,9445813961054250926224),(1439,1107986125593763990),(1440,136905574064343),(1441,136904298913973),(1442,3121509),(1443,139652339056725),(1444,9076811512392852299974),(1445,108202698242201285109932073),(1446,1148554806929318056),(1447,1108009218089869510),(1448,118210789040275),(1449,123153423269975),(1450,77380144848956314797605031),(1451,262463237855265752723526688774),(1453,93091014622876103441031209),(1454,38387896242220013063675951),(1455,1144034165945630846),(1456,1026938369496227913),(1457,1031424932129874068),(1458,633901470742785174533660311708),(1459,1026943868463816800),(1460,93089501971846011145265193),(1461,122060220588179),(1462,1085491217536663709),(1463,1080981565829980233),(1464,9335151503315934920861),(1465,107599010140684363347304516),(1466,9187577558966287073376),(1467,134152566751365),(1469,14020097521898996146236),(1470,114857251049293462823927868),(1471,1153054010859167901),(1472,2150145887743171664255145149112326),(1473,1153045214363574429),(1474,16712007905),(1475,70126110063690805182537894),(1476,968387732626989206),(1477,1711436584052031547),(1478,68010305438936717872816274),(1479,1135024762163732553),(1480,21103725755664602793293956060455157782),(1481,9408965508355497582782),(1482,9335065932723052249140),(1483,3449189),(1484,128150748948012475185659933),(1485,108203546837467422882717769),(1486,824248351939559476),(1487,125358687682645),(1488,119860593524808),(1489,93693817303195487094300710),(1490,11437841544018766741542),(1491,140200014921894),(1492,103366240837765),(1493,13134568226422474448964),(1494,1368199),(1496,9187527986387922763828),(1497,8120885332),(1498,100063678996534),(1499,12214804534),(1500,991319),(1502,1121530463137489065),(1503,1080990362929848404),(1504,732891939054749636707565772808),(1505,118203875909655),(1506,8892371100950437871782),(1507,1144011620587798544),(1509,1720444884026376251),(1512,7708197100478522779962659396091940),(1513,1121524411662123080),(1514,16980582646),(1515,74357830281905344559308966),(1516,74357424376962983069401222),(1517,2941239),(1518,13245041498890372005926),(1519,119688342092277903713206338),(1520,2535563671855448907461402672087084),(1521,115457101809203891151495199),(1522,134153036390452),(1523,1130537659036631188),(1524,1153021016046551056),(1525,1080983771162443888),(1526,609136625549358428175966994566),(1527,633902378359595187678180262094),(1529,8523395679379461947524),(1530,1720444885033402462),(1531,1144046262788169902),(1532,107599010100150317097787465),(1533,140202431144134),(1534,140754200436965),(1535,16712081640),(1536,314474553079800153585719410768),(1537,140204444647649),(1538,1108003718115508390),(1539,1139534412930891924),(1540,139104932864183),(1541,1022576860013929463193736241193),(1542,126457663250569),(1543,74357424422001728390611081),(1544,29246443889537342462511394060205613093),(1545,15033761832),(1547,15827720793143261036564),(1548,11274756136),(1550,14429905044),(1551,1116985072269467688),(1552,633902378359595183829352505478),(1553,9076834030390988685446),(1554,117659019059240),(1555,16643711061),(1556,11342700679),(1557,10671497351),(1558,14093884491596093440062),(1559,2941237),(1560,14429593735),(1561,1153024870243909791),(1562,1135000024628928636),(1563,119860593524820),(1564,11342626951),(1565,1212551),(1566,14429708436),(1567,73752887527039391577047172),(1568,140754200354985),(1569,93698798068213875686678559),(1570,8302016732800855711828),(1571,1153061707440685215),(1572,139104932864215),(1573,1153058405146722376),(1574,1153058410315186405),(1575,140754200355045),(1576,314473646385435442613838397520),(1577,20771479613851007436457157337637167124),(1579,13134590746619634556964),(1580,2535581007550171806208149089067037),(1581,99515802632276),(1582,131956831748201),(1583,136904298971356),(1585,633902378359608701775060197510),(1586,1153061707440644304),(1587,9445881521099398504670),(1588,86321663098964),(1589,5192923329041194570895913798467746),(1590,93090424327065744601137181),(1591,981888634763567250),(1592,1040449725517054102),(1593,14130768977492731273308),(1595,2924853),(1596,302086991293749620346058063892),(1597,140754468937943),(1598,16980582615),(1599,139104932921575),(1600,1153023770061054015),(1601,11437841569857290018857),(1602,9408911461862038323398),(1603,140754200477877),(1604,1121499673456427156),(1605,1116993323036246046),(1607,17180385329),(1609,108203030288100962368938063),(1610,77380661420846272550281435),(1612,15385134050509878386741),(1614,93091900341310668878880788),(1615,108202661339699891323461673),(1616,792726454291046533),(1617,1400686560898859058),(1618,1108007568822427783),(1619,136904298971344),(1620,14020088513049064284205),(1621,140754200223925),(1622,125906363785349),(1623,1008892638261198944),(1624,1108003719927611575),(1625,119687567058781688916320283),(1626,1121528814003601508),(1627,9187527987483609169974),(1628,124826276857169123925016614),(1630,126037158072189611890327607),(1631,127005875388591),(1632,2109625644956379683443027552411689),(1633,8621046651157975999391358970568708),(1634,124825649627337669183201321),(1636,8412417925680925843484),(1637,1080949680596918300),(1638,591773726342617122580099219504),(1639,8264902533632448561248),(1640,136354475212887)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x225404983130521 0x218442e888d106a 0x24e21580db02c6 0xc4128838903c1) (w 0xe6402a806905aa 0x3cc07b80ed0126 0xf2c1e7842b015a 0x29b425284d50ee2)) (q (w 0xd418b80150722 0x563548c7b052a 0x10ac21784550975 0x16bc1ba8c84806b) (w 0x15ec2b9801e80ab 0x1d1c0de84e4803f 0x2c243ed87dd135a 0x15cc26c86490b36))) (q (q (w 0x2b618f89fe8127 0x2be32682f105b9 0x44e0f781f504cd 0xe3a0adc2e716d1) (w 0x1814214416388c2 0xd4421441658bf2 0xf9458d417d869e 0x3ac5bb877a837b)) (q (w 0x183413a82810466 0x3d436941c98c36 0x9d430d81c918b6 0x76e30d8b3e8393) (w 0x124c5ea89d51289 0xba43b141e98c36 0x8a44fe89451282 0x251c0f489371812)))) (q (q (q (w 0x24e40ed8843018e 0x2284634881d0f4e 0xafc22d83070366 0x72445f861b057a) (w 0xa2453a8b7c83d3 0x25120f9c65505d2 0x25040f981f597aa 0x24e4450854702e6)) (q (w 0x186c3d381391432 0x9a405f81c9117e 0x1452103c1e90be2 0x18c0238451199a) (w 0xf9c249810f1282 0x228428b83070c36 0x151c4a0891f0a96 0x6cc15c831f1086))) (q (q (w 0x84c19889368427 0x31a40f486030be2 0x1c22109c207103a 0x1bcc289823f0d5a) (w 0x17c430d82130c62 0xae433881e90c06 0x81c40e8c690366 0x7a4063894683d3)) (q (w 0x17ac2f8850883d3 0x186c4a3867f0c66 0x178c5cb84e4840f 0xba404d81f30f9e) (w 0x7ce49c863d0ae6 0x22840b9820703ea 0x145c2a3854b1282 0x2fc0e488bf0c36))))) (q (q (q (q (w 0x24e407a8c69103a 0x7ca109c1e90f4e 0x7ce49c81730a62 0x1e9c0f986ad1281) (w 0x182445089450cfe 0x84c31a86370946 0x31a43bd881d0062 0x7a407a80eb020a)) (q (w 0x72445f861b017e 0x81c33f8636820b 0x1944169850883d3 0xcfc19d821103fa) (w 0x24d20f9c32110da 0x152c2f88a650e26 0xa6a103ca2b0bde 0xba419d881d026e))) (q (q (w 0x1d9c3b180eb05be 0x81c49b82290216 0x186c4378bd5128a 0x250408281c9117e) (w 0x24e42a588a10a8e 0x10ec49a42078a86 0x8ce48f821381f2 0x42a128c46d1471)) (q (w 0x81c35789370466 0x81e50c8105820a 0x6f458582e30d95 0x14c45be8659160a) (w 0x1f7c45089b915b2 0xc941e188fb0fb6 0x5341b187090ae6 0x182c34789390b32)))) (q (q (q (w 0x18f410385ed0be2 0x24d42f38c7f128a 0x24f447a80f901e2 0x19c40e488bf0c36) (w 0x5360f485bb020a 0x9142288af515a9 0xc1c29883dd026a 0x24e42cc836317ee)) (q (w 0x17c4305868f057a 0x16ec082861b0bda 0x7a433886cf1142 0x41450c886f029a) (w 0x1ea411f86f2837b 0x5340de81ed0362 0x1d6c5fa41bd820a 0x1f2418389d10bea))) (q (q (w 0x6f440e8a7b13aa 0x53408281c9117e 0x25120dec1e9091a 0x6f608281bd18fe) (w 0x1c431a806f147d 0x186c0a681bd126a 0x2e1449b4071820a 0x1c60828071029b)) (q (w 0x1c44a0810517fd 0x4163568a0480e3 0x6742d28a930db1 0x140c4f58bf9032e) (w 0x1c4438b8a4f0e2a 0x1364174863d0742 0xe744fb8424837b 0xa6c0ff81bd0bca)))))) (q (q (q (q (q (w 0x5cc39e812b060e 0xba449c89cd09b2 0x1534450898b0be2 0x8a4515881d0a2e) (w 0x23d45b68b85099a 0x36c30d886f127a 0x3ac07a877b002e 0x24ec48f836b0d5a)) (q (w 0x72445f865500e2 0x210c07c89350936 0x10ec49b412b81e2 0x247c07c89350256) (w 0x6f613d89e88257 0x2734531873d067e 0x4ac4a383211316 0x1c40e4861b0caa))) (q (q (w 0x4ae43781050d5a 0x21bc0958a031289 0x8dc5d681b68257 0x28ac2f882bd057e) (w 0x7a630d86ab099a 0x7a4103c713126d 0x289a095c0710256 0x24d4038876d0d5a)) (q (w 0x43a095c4cb0256 0x14c49a4233859a 0x14e43784890936 0xa0636886af126d) (w 0x29ec0318c691039 0x1abc49b810f0216 0x18cc48f828108a2 0x24e44dc8ad90c16)))) (q (q (q (w 0x192404987db0fbe 0x228429281c9117e 0x4ac5df893b1282 0x8cc063894700a6) (w 0x186c0fa861b00e2 0xae4022877a80a7 0xc7c087827d0f0a 0x14c421861b167e)) (q (w 0x31e48f821300a7 0x2e1419f81d70d71 0xac406389370d5e 0x14c038861b0566) (w 0xb340bf81e0818f 0x2c2404982451142 0xa6c4a385730936 0x182c15d8ba71272))) (q (q (w 0x251451585170be2 0x21bc60486af170a 0x3c4421812b1282 0x24d407580f50ef6) (w 0x1c449d805301f2 0x3e449a8207018e 0xaec319405380a6 0x1ab451540718c36)) (q (w 0x4ae0348cce818f 0x31320bfcc490cf1 0xe143d841c98a9a 0x7d600680070022) (w 0x13c2109cbdb193d 0x243433a42338b0e 0xeb422c42818c7a 0x6841b685048507))))) (q (q (q (q (w 0xdf41e584d48523 0x1c0088156855f 0xdf2159c86b001a 0x320c19f42cd8796) (w 0xea43cb82451586 0x289c439836b1212 0x21943a885570c16 0x1f3428b84fb1106)) (q (w 0x1abc5c2817f1122 0x166c008800d000e 0x107432442d39112 0x1e3c4ee872f0fbe) (w 0xb6626c863d1736 0x1e0441f89d117c5 0x21bc2f7875f0fd6 0xb643d78619144e))) (q (q (w 0xb4c2a887530ae6 0x1f3428b826b1112 0x1abc5c2817f1122 0xb4e008800d000e) (w 0x15c1c581d50449 0x13640108af102e6 0x1d442e987530336 0x1f3416985530a9a)) (q (w 0x1c0088b850a2e 0x1dea0eac26b001a 0x3400380110882 0x21dc16cc86b05a7) (w 0x57a0eac89503aa 0x1ebc25384d5059a 0x1f34220843710ee 0x75434b80a310de)))) (q (q (q (w 0x1c00882b3111a 0x21ca0eac4fb001a 0x24a16ec76b0eaa 0xb7443540938a3e) (w 0x4400680070f62 0x4d6122813485bb 0x2f920eac1d505b9 0xb7642e82f90c22)) (q (w 0x75442e82b30f21 0x754169887683ab 0x1a7463241d590d6 0x440ea87b48567) (w 0x2f2a169c00d000e 0xb144e443018616 0x13fc01f84fc864b 0xb7613f82dc807f))) (q (q (w 0x9ac3888cc30e2d 0xd042948aa88663 0xb7c17180cb018a 0x9ac54d828702b6) (w 0x1b3421b87af03ea 0x5cc3f9878b0e02 0xd5c319860d0f7e 0x75443f861710de)) (q (w 0x1abc4418865003a 0x22442b987cd0a5e 0x1d4c16c887702fe 0x5fe00680070022) (w 0x7545c2854b10fd 0xb6443b817f10b2 0x5fc62782d282ff 0x5fe16c88770d5e))))))) (q (q (q (q (q (q (w 0x17020fac3b109a5 0x14642cd863d13b2 0x111443542d98ae6 0x34437817f148a) (w 0x10a20bfc0070022 0x3cc52643538c32 0x31441bf84e286db 0x1d4c2b9880d09b2)) (q (w 0x18f428b85510f9a 0xc4c3d843778f6a 0xdfe20d80f914d2 0xe1637a84471741) (w 0x2914189883f06da 0x10bc31386190f62 0xe7c1cc8351069e 0xdfe1bf817f0726))) (q (q (w 0x144c287823b06c5 0xe262928c0a8477 0x2b0c4ee87e10d89 0xd3c658438b8e46) (w 0xe760bf861906a2 0xa9c114854b06ed 0x1f7456189ad0e8e 0x269c13587e10fb6)) (q (w 0x31ec655877d0f7e 0x122421780db170a 0xd441a783530d5e 0x1ec430c837f02fe) (w 0x29a42174377873a 0x186420d8351069e 0x19c425d813f02fe 0x5fc1cf839906ee)))) (q (q (q (w 0x5f60bf861902fa 0xdfe19d86b70681 0x1dec0be834d1489 0x5fc1cc839f0726) (w 0xd3644587b082fb 0x2e821cec4a706a5 0xe7437a877b0882 0xe7c1cc8351069e)) (q (w 0x5f43bf817f0726 0x1dfc25383848747 0xe7c1c9839902fa 0x10a41d18a4502fe) (w 0x187c0bf8351069e 0x6920bec17d0efe 0x5fc3b943858d3a 0x5f421b879a8747))) (q (q (w 0x5fc1cf83930732 0x2e20bec77b0746 0x127c05c4393894a 0x924104865a8733) (w 0x13c5d3420985d6 0x1eba124c275056e 0x1eba15bc0cf01aa 0x2ba2175c06700c6)) (q (w 0x1ab40e4439f8336 0xe8e259845c8393 0x7f21d6c5df0135 0x10a21d7c7a504f6) (w 0xece311850f07b2 0x2d220c6c18d17d9 0x8921e0c62306ea 0x137447b43d989b2))))) (q (q (q (q (w 0x1076171852887bb 0xf6222ac6ab17f9 0x127c22e43d982e6 0x1f441d6828888b3) (w 0x315c3c587150d9a 0x66c52843ad8ae6 0x128e28f84d9110e 0xe84251835b0661)) (q (w 0x12a423a44a384d6 0x12ee076842e88eb 0x113c1e683b11631 0xb640618368879b) (w 0x196c4e983328187 0xd0419f82df060e 0x18f42b980c3048a 0x18640f58a268187))) (q (q (w 0x7ae45e88bf14b6 0x200216cc7831181 0x24441d48909048a 0x289c46988c11232) (w 0x231c46488b90146 0x182c51588b7189e 0x233428b876f112e 0x31ec36d43698a9a)) (q (w 0x2e141b484ef91a2 0x11fc04043698d5e 0x1a842774081872a 0x204587439591a2) (w 0x2a2277c00501a2 0x2302278c111005a 0x1a0c21b850702be 0x185460185eb117e)))) (q (q (q (w 0x1aac45e8b850006 0x144e52d88be8a0b 0x141645e8505094e 0x1bbc57d87950fd9) (w 0x2cec3a78725012a 0x204c1de83bb0556 0x13bc58c819b0626 0x289c3b684a5116e)) (q (w 0x5c00188c91172 0x1e1406d8b850a2e 0x225c35781eb1072 0x231c26c84cd0452) (w 0x18f41b488c513fa 0xe5422f850511a6 0xef622783cd0912 0x29b41de85ef05b5))) (q (q (w 0x27f42898619144e 0xb6e35788bd0006 0x2734196c2d10659 0x28e41228341067e) (w 0x13bc283868311a6 0xc07c83c10852 0x1e1422f86550a2e 0x22fc2f585ef14b6)) (q (w 0x22f45c286170c66 0xb6c466857303d6 0xf7c1ca8369118a 0x40a1dec6af09aa) (w 0x121c051838517f6 0xb34061814111a6 0xec41de88c70aae 0xc00288c509aa)))))) (q (q (q (q (q (w 0x7ac3c28655170a 0x23341ca83690d5e 0x31cc4d4410385b6 0x22dc214c63d077b) (w 0x144c15980f911a6 0x23340818489079a 0x1e140f5883905b6 0xda446288bd0d5e)) (q (w 0x171a081c45f072a 0x9341f582df13b2 0x19c01287ed027a 0x44431e80d10ae6) (w 0x2e1428b8369118a 0x34445e8103072a 0x1cd404085aa804b 0x234c34a8c4709a6))) (q (q (w 0x40c00280d1004a 0x4f60818c5e804b 0x42c18980f9116d 0x122425486771072) (w 0x2fc21b88c1027a 0x2e5c27185e10832 0x1f243e789d10eb2 0x2e1428b863d1606)) (q (w 0x23142b98abd117a 0xe5445f847106d2 0x2c8a012c0251026 0x22fc01288d30d2a) (w 0xe72012c8bd0206 0x71c46084a71842 0x300c2f585ef117e 0x145c00186150d2a)))) (q (q (q (w 0x2c3419942db970a 0x91427887ec879b 0x314458483df07d6 0x234c31e813d0912) (w 0x152c03488c705b6 0x23142b98025112e 0xe545c2851706d2 0x73458c4025917a)) (q (w 0x1e3446084a5093e 0x9446686ab0206 0x2302012c10318be 0x2cf434241038f1a) (w 0x234c2538102827b 0x292410988bc839b 0x43a109c01d0336 0x151c0fd82db981e))) (q (q (w 0x23320fdc619099a 0x9415081fb077a 0x18f425488390ce2 0x18cc2f78637117e) (w 0x12240e68369118a 0x11fc5ca88d108be 0x132422784a51632 0x7ee3c688c10c32)) (q (w 0x22dc07c887505b5 0x18cc2f785f103f6 0x1e3446086190c6e 0x21d41be41fb8992) (w 0x1efc2068b5104fa 0x50c087814311fa 0x22dc5c284a5004a 0x84c46041038206))))) (q (q (q (q (w 0x225c58c88c7093e 0x233426683f30a8e 0x7ac26b88390852 0x40c5c286af0e6a) (w 0x23140fd81cd0912 0x23f416c410386d2 0x43c0668a3d0f7e 0x22dc0a181270216)) (q (w 0x11c445f42d9804a 0xb6608182d91026 0xc1c1228ac90ced 0x2f8216dc33b0682) (w 0x215c5fa83bd8b42 0x26943e4816f13a2 0xf7c16d82df0136 0x2c2c35784d7117a))) (q (q (w 0x15cc31e81fb0a62 0x73408182d9117e 0x23241b488c50912 0x30c5d8409b9172) (w 0xda44628b850d5e 0x26e0e6809b112e 0x23044fe8213118d 0x1cd41f98b19093e)) (q (w 0x7341b488c509ae 0x7ac41c84cd112e 0x7ec04d88cd0d56 0x50c4fe81e88207) (w 0x26c4668103116e 0x1efa04dc395004a 0x17bc21680b901da 0x26c0128619144e)))) (q (q (q (w 0x9635788bd0a26 0x9cc20484071945 0x2f7c3218b2c8137 0x40e39d87370e52) (w 0x50e5618747044d 0x12941c982af06a5 0x95c2dc416f8c32 0x2a1446141cd8ba2)) (q (w 0x1f22012c8cf004a 0x14a20f5c7d51662 0x7342ec41fb84e2 0x1f840a187dc839b) (w 0x17b431a41438cea 0x10c2109c6170d1e 0x2e1a113c31f01fe 0x40c01f42af83da))) (q (q (w 0x40e52789d1007f 0x1f9a012c1b90049 0xdf20dcc2570fae 0x319a16ccbfb194a) (w 0x27044d842db8d36 0x11721a9c3cf0796 0x29f21b4c61901e6 0x1a9c0dc439387da)) (q (w 0xe56079810e8373 0xac630282b10865 0x24121f6c36709f9 0x187c01b44078722) (w 0x10c61bc8c70806f 0x189c13e80fb057d 0x132650a85be88bb 0x252277c64f17dd)))))))) (q (q (q (q (q (q (q (w 0xb5c0f144f1847a 0x8fe11f836285af 0x20600280d10101 0x13f645e80d31035) (w 0x78e168821103c5 0x8461918c0d085d 0x1e62282c17d0f3d 0x2222283c62506f2)) (q (w 0x2584566417f82fe 0x2b9a289c6130536 0x3a4458455581ea 0x217c4aa40e982d2) (w 0x9ec35b41699286 0x8e410282328ab7 0x116c5ec42058b0e 0x2a8a0d4c1a90c4e))) (q (q (w 0x18240b3423384d6 0x8e6304890682cf 0x2c1a0fbc1f719a1 0x12cc1b4445b8c32) (w 0x15d618e8a4686d3 0x212050c1ef0141 0xb0c181408585ba 0x2b607f80ac85bb)) (q (w 0xe62057c319015d 0x103425d40ff8816 0xc6625a83528607 0xf8a18ec31d0a25) (w 0x12045b843538586 0xece1ba83b28733 0xe21f1c0f51235 0x1ac42c5403984d6)))) (q (q (q (w 0x128e16184a28903 0x1c1a1ecc51f07b1 0x147c01e44bb8586 0x1d60a88074807b) (w 0x86a123c53d048d 0x149c4c0421b8a5e 0x32f447245139262 0x325228fc5670aca)) (q (w 0x121a2b2c6990c9e 0x149c41245678722 0x14e44cb457b9036 0x24282458b9262) (w 0x16be4d089228b57 0xd361a783510699 0xd3e2a986ad1565 0xd4631f844b0cb9))) (q (q (w 0x112e1f983ef06c1 0x135c39a83f506c1 0x76e2f881da8b6b 0x72a2e0c63d1605) (w 0x3dc3db45c39746 0x35414b45d181da 0xfc41fa8ba08bbf 0x18f42ae89328bcf)) (q (w 0x1576330865d1576 0xcc400d80190449 0x66c0108a9b039e 0x660b984d904d6) (w 0x6446c80f103d1 0x145c49382df124a 0x2e143f8898708aa 0x1aac44f822910d6))))) (q (q (q (q (w 0x6c24088bc8037 0x2cec40d401b90d6 0x1aec3378a570496 0x9c428183710d7e) (w 0x26b439789dd09e6 0x1c7c39185a50b4e 0x38c24d8a491722 0x6c04d88410626)) (q (w 0x217c1ff89310c7a 0x247c2fc851709b2 0x28a431b89250336 0x1154114889f0c66) (w 0x23c449484cd0d56 0x183460189330c52 0x28a40e3891e8037 0x18dc28b860d0c52))) (q (q (w 0x217c498409b917a 0x227c0cd891f0e4e 0x28a431b85170136 0x183460189330c52) (w 0x92e45e801b125a 0x1f240f584231971 0xb7c23883a90aba 0x24419d881b098e)) (q (w 0x18f40a183071572 0x155c42089310b36 0x6c125885f125a 0x227c493891f0336) (w 0x17e430b85170452 0x28a431b809b11b2 0x24cc35781af0c66 0x21ac314860d1806)))) (q (q (q (w 0x6e45e88f11252 0x26e25481f500ed 0x1e14087804708e9 0x238a0f5c0f306da) (w 0x285c31941f58c4e 0x32943278c628497 0xec418c8acf169e 0x1a5430a84d309aa)) (q (w 0xec426a4423894e 0xfcc2ab447589a6 0x17a42d9871a89e7 0x1af2281c54b0bde) (w 0x295c37686bf0806 0x2e5c106455d8f2a 0x5dc03982e50ebe 0xb2c403855d0aee))) (q (q (w 0x32841228a0704c2 0x2e440c981a1033e 0x2fc417815f0912 0x5bc088814106fa) (w 0x166c1358313002e 0x214c61a88ed06ee 0x3b407c80f7133e 0x245c4c684230fd6)) (q (w 0x285c2f785e91122 0x24c43168517128a 0x260426c8553132e 0x36c30589750a96) (w 0x22cc5c2871b0a06 0x5be303815e80e7 0x12fc38d89e3144d 0x14dc5e0407380e6)))))) (q (q (q (q (q (w 0x20c0db8ba6841b 0x1c6a041c0f503e6 0xf2c56741f38846 0xdb41b4809b00ee) (w 0x3c40ed8a2a80ef 0x1de03b871a83b7 0x135c22785670979 0x178460b437789aa)) (q (w 0x89422f87190797 0xfd413584d7076e 0x2b3c476897508e6 0x1164532860b0d12) (w 0x1c6c30c8a27011e 0x33c05a80b711a2 0x2c036810b017e 0x1cc00e81bb000a))) (q (q (w 0x2e31b8517128a 0x10bc1bc87850ef9 0x186451385ef0422 0x24c44a28b8f0016) (w 0x1bfc22681d28017 0xa9c4c087230a8e 0x19c189826b10f2 0x1df4476897508e6)) (q (w 0x3e4125860b0d12 0x1c6c30c8a2701da 0x15c00580db0086 0x7cc4cf8073003a) (w 0x145c4a2807710a6 0x2fc4fc400b8c6e 0x9ac087811101b6 0x1a2453288ed0626)))) (q (q (q (w 0x289c12585ef0be2 0x1cc00e81bb0c32 0x1dc42981f3133e 0x24c45c7800b0c6e) (w 0x2e25f89e3128a 0xcc2039c9cd0671 0x934030407786be 0x1e1a030c1cf0396)) (q (w 0x5c42e5408f863e 0x2a6c5ab89fa816b 0x1a6c2eb40b7858a 0x73e2f58be68397) (w 0x24c20f9c5ef0e95 0x259a112c945088a 0x266c125c00b1506 0x75c0414225844a))) (q (q (w 0xc843108631067e 0x20e3178ba70d2e 0x32413585d307b1 0x167c0cb84fe83af) (w 0x5be2f7816e832f 0x1e741c785830abd 0x9601288be8673 0xd7e219850d0d19)) (q (w 0x13ba19ec6a70679 0xf5c02644238736 0x248453f8948809b 0x29c1da808687af) (w 0xbd40f1823d11e6 0x1104490408792c2 0x25340b586fc814f 0x198c4a988a30452))))) (q (q (q (q (w 0x91413282610c2e 0x18cc112895911ba 0x21460183bf0682 0xc1c04383d70d5e) (w 0x354069860d10e6 0xf5a043c0cf05d6 0x21cc04389930d5e 0xcec2b7833e810f)) (q (w 0x7e44f441e38d5a 0x1e2418b823d8372 0x8f218bc61105f2 0xd0413182f90c22) (w 0x8f643982f90d4e 0x154c019853512a1 0x258417a87d904c6 0x8f611e88731416))) (q (q (w 0x1ac435689a312a9 0x8a459b423d847a 0x2b0c38085c2876b 0x21a40124433832a) (w 0x113e0648c9c889b 0x6f619f81bd0d71 0x1e6a239c9610049 0x9223bc47708fa)) (q (w 0x1d5c20c42f985f2 0x1874327868688fb 0x13be2348944897b 0xf245128a0d0e55) (w 0x14121e4c9a70cea 0x3dc21844ff8862 0x7ee13981fa8a07 0x1fd2139c3211699)))) (q (q (q (w 0x27cc18383f70116 0xa2c0de837701b6 0x10d4491801d03d2 0x21041ff849b1482) (w 0xba4047892102e6 0x1db4516863d08e2 0x206c17989310be2 0x2ce406381af1266)) (q (w 0x14c30d8273020a 0x24a443580b30c52 0x24942a9889f0fe2 0x24b435686370a9a) (w 0x9142418018818f 0x6c0d7c20b0033 0x174c00c41bd803a 0x28a200cc89f0416))) (q (q (w 0x64516891f1642 0x1fc44938629037a 0x24942a9889f0a2e 0x6635686370a9a) (w 0x75c14483590661 0x5cc40d82f305d2 0x2bdc498891f04d6 0xca426d860d145a)) (q (w 0x6449989ef0c2a 0x227c49280c711b2 0x18dc49385530a9a 0x24b443586ad0fe2) (w 0x1c8404540198c52 0x30fc0678504818f 0x75e2588422837b 0x9ac1db807707b1))))))) (q (q (q (q (q (q (w 0x24e430c81c880ef 0x29d465441e9926a 0x11c453c420b82b6 0xfde22783d985d2) (w 0x51a227cc3b0a09 0x14120a5c14b07b6 0xeba080c10101f6 0x189c16082b900e6)) (q (w 0x1ef438640738536 0xf6e3de8aa0875f 0x20721d7c2e9075d 0xae2241c81f0872) (w 0x303a021c0450086 0x103422e83f316aa 0xd345d0825f043e 0x1e14087845900e6))) (q (q (w 0x3e41f18a6d1316 0x10e4490862716da 0xa54358886b123e 0x2892039c2a1125a) (w 0x177a10fc30d062a 0x11b440e4187830e 0x10dc4a4425f88ce 0x1a5c1b1430d9246)) (q (w 0x1440a743158d5a 0xd8e005896680a3 0x18da29ac4a10979 0x14441ea823f0cfa) (w 0x185c2f682bb11f6 0xaee5de81ab0a96 0x1abc2aeca8b11bd 0x2b1a15dc2bb1882)))) (q (q (q (w 0x18040c645678782 0xdd425283c10856 0x9143ff84d6831b 0xb7c20c834108be) (w 0x1b341db828b0bca 0x1fcc3d1878b0d5e 0x14c40b988930b26 0x2d0c012456f8ae6)) (q (w 0x8a444c856f0b07 0x15be4708c4911da 0x2e0c2f780810acd 0x3b43578b41069a) (w 0x2d0c10b810b1876 0x5fc19a856f017e 0x26bc46e8abf11d2 0x85e2ae87a70576))) (q (q (w 0x236a07ec0fd0861 0x2244d34217842e 0x224c24d82df0fb6 0x227c42089330ec6) (w 0x1abc28b81db086e 0x15cc1148273170a 0x25ec09b82668113 0x10dc40d41db82fe)) (q (w 0xa6c2f8820e8abb 0x1abc09b863303b6 0x19c2ae817f0c2e 0x30ec08580eb02fa) (w 0x2fc06487670222 0x14c1df80250112 0x2e62044c2170576 0x4de0b987f30e2a))))) (q (q (q (q (w 0x1fe4122805f0419 0x1e2c4d983410e02 0x26941ab807d05be 0x228c4ac8921163a) (w 0x142428b822914ca 0x942f585ef0be2 0x1abc1df86330c6e 0x1e9c30b80530112)) (q (w 0x22615d821702fe 0x17c40298a6516c1 0x1abc31989250bde 0x22425f86170eba) (w 0x22615d82170f4e 0x85c0448c090015 0x17bc2f88a648113 0x2dbc5c286af1456))) (q (q (w 0xaec0448941125a 0x40427f4089842e 0x24b4220894083b7 0x1172107c08912c6) (w 0x1be30b830300de 0x76c0be81b314a5 0x85c03787850367 0x1be10b80f9041e)) (q (w 0x9d43e38cbf12c1 0x248421a805283b7 0x1426220805289ff 0x13fa128c57304a1) (w 0x1be10b806f0a12 0x5fc2aa81db0379 0x32ba0dec2750c1a 0xc3441080f907c6)))) (q (q (q (w 0x15cc2988357026e 0x94491895b114a 0x31f44a44137837a 0x4de09b896710be) (w 0x24da0dec3810849 0xaec10b820f026e 0x1be03780890f4e 0x22623f84790011)) (q (w 0x1c5438c83cb154d 0xba40648b990516 0x1ba09bc47102e6 0x1be03786ad138e) (w 0x25da0edc6af1881 0x2dfc5af420f8f4e 0x151c355818d1706 0x1c544b4807d1332))) (q (q (w 0xa8430b87170882 0x6365a3835700de 0x15c03e8adb15e1 0x14a43f881111332) (w 0x121405f80c50196 0x20c40c683b702b6 0x14dc1ab8173026e 0x24cc4c882a1013e)) (q (w 0x1bc16181bb04d6 0x31f44cf418d841e 0x25a20c6cb47031a 0x76c499820f8882) (w 0x2d1a10bc18d116a 0x83c10b80251686 0x1f2107c9471266 0x85e0b983b718ee)))))) (q (q (q (q (q (w 0x15cc4d689b915a5 0x15cc1748bd08577 0x11e64dd86608797 0x81a27fcb050ad9) (w 0x142649a854b170a 0x6b43bd8c690d91 0x152c09c81410bda 0x14bc4ed45098a12)) (q (w 0x18f42b9891f07ce 0x19fc49c85991282 0x18dc3d382130fe2 0x251449b850904be) (w 0x8e62a58239170a 0x29e11c80a7086a 0x2522284c4410031 0x10dc00c4531970a))) (q (q (w 0xa242708ab48aab 0x1f543e486cd0c72 0x11c406482e90cba 0x2e14351823889c3) (w 0x152c05385310a96 0x8d428682ae814f 0x1fc434b823b0e12 0x18dc22d86170426)) (q (w 0x17b42f783b30f4e 0x8ee053854b0272 0x1f6c1568af31351 0x42a157c3130e3e) (w 0x208433681410ba2 0x248c1ab852f18b2 0x1fc43ae89630ae6 0x6b411d836303b6)))) (q (q (q (w 0x1e9c2f68609004a 0x8e4053813908b6 0x2d142e040a78a96 0x14dc1ab857309d6) (w 0x258c34b8173031a 0x1d7401288a51246 0x29c22d8b850c6e 0xa9a09cc7f10f4e)) (q (w 0x211c18982af037e 0x7cc08580db01e6 0x178c2f08419017e 0x1fcc271816b004a) (w 0x1f3c3ac8b970b5a 0xaec107871f0b82 0x15cc03786170d2e 0x1e9c4ad87f112c6))) (q (q (w 0x15c2948af0831b 0x1b34088815b090a 0x2fc06280cb0e02 0x6b63f982170f16) (w 0x9413585d302e6 0xd5c2b9818d1956 0x257c452892312c6 0x1bc150809f12b6)) (q (w 0x8320c6c7f10f4e 0xe8402b82df0636 0x2fc38086cd0222 0x5cc03e82170f16) (w 0x374065852880fb 0xa9c1db815b090a 0x27c56186cd08f6 0x6fe0b9826b0542))))) (q (q (q (q (w 0x10bc0edc0f70a09 0x1d241c683670606 0x200c189805f037e 0x129c1ef83f5041e) (w 0x11fc0408c5f09ae 0x20ac4278b8317d6 0xd5c09b807d130a 0x5fc19a86af0c2e)) (q (w 0x2d0c012826b0fe2 0x2d042f783c100de 0x15e417183c8841b 0x1964105865d092e) (w 0x27c31e83131352 0x1f843ea826b0542 0x129c537839c8473 0xb8c27c423b8c2e))) (q (q (w 0x42c05f8285050e 0xa9c0cc80db01ba 0x82c56186cd08f6 0x25b442483130472) (w 0x9ac150809f12e2 0x6fc3ea420b8c7a 0x24a442085c10626 0x1e9c105820d125a)) (q (w 0x943f8817f066a 0x1d420dfc06f1686 0x317c05c80891202 0x10a42b484891022) (w 0x20dc45388af0ae6 0x8ec107863d037e 0x17ac2f7826b0782 0x2d0419a8229004a)))) (q (q (q (w 0x145c0c686af1686 0x29c03786170272 0x2263f8817f0f4e 0x88c2df85a109fd) (w 0x1f7c11989b915b2 0x22bc4d485730fb6 0x27c41b88ab114e 0x26a205cc63d0542)) (q (w 0x24b4420841713a2 0x5fc19a806f041a 0x145c5a180250fe2 0x172a09cc63d170a) (w 0xa9c0b8838f01ba 0x2b0c38081d30b42 0x1f8402f8b330332 0x26a43fe85590466))) (q (q (w 0x249442485b50626 0x2e409c897112da 0xf7c135820f0c7a 0x145c24484a7093e) (w 0x8a462f84d7004a 0x1abc5a18b85066a 0x1e9c03782a1013e 0x85a05cc7f102fe)) (q (w 0xd5c13585d30826 0x248c4b187330a6e 0x118c05c895b114a 0x22422f847108de) (w 0x29c03787a70fe2 0x27c2b981ac8113 0x5cc1ab826b0542 0x22418640b98a6e))))))))) (q (q (q (q (q (q (q (q (w 0x6361ab807c8273 0x3940ad84851701 0x1e2c56186cd0866 0xa8404f87f3042e) (w 0x3960b9826b0ae6 0x6344908929082a 0x18cc306802504d6 0x1abc31b85170c2e)) (q (w 0x21020d6c06f0452 0xb7c257833b1886 0x10442e0865f041e 0x13942ed85691036) (w 0x224c38b871f0e2a 0x3940d683b7162a 0x5cc0c689211252 0x16ec0bf85730452))) (q (q (w 0x9413586370a2e 0x1abc30b86330c1a 0x297c44f40e580de 0x29c09c808901ca) (w 0x644fe8b6e81cb 0x6b66438024831b 0x4e404480e50319 0x135423f83fa81cb)) (q (w 0x313c5cf418d93e2 0x39409c86af0112 0xd0418381348113 0x3963b182df0676) (w 0xcec4df86810319 0x4d6357817f12de 0x14d409e8c4509ad 0xa9c1e5830708be)))) (q (q (q (w 0x1b344da87150faa 0x38c1d087110e2e 0x1f8c40e884305d2 0x83c44785b1026a) (w 0x17ac114859901ca 0x1834012817304d6 0x1abc30b88a10c66 0x17840de413580de)) (q (w 0x1c944d685cd09ca 0x122407189cb0e3e 0x122c3418843060e 0x1bc35786170fc6) (w 0xc1c4e181bc8273 0xcec24a86f7080a 0xb9c1718a9f144a 0x1d8c2d185a105be))) (q (q (w 0x4d409c820f01ca 0x17ac49e82a1013e 0xd541ad81730ae6 0x9ac11488a100fa) (w 0x1bc319860d004a 0x4d63578617123e 0x99c16b847f0275 0x11240c88231186e)) (q (w 0x289419d8341103a 0xb7c17382e905c6 0x3943b185a30b42 0xcd41e0823b041e) (w 0x1f41aa8135126a 0x17bc306802504d6 0x228449c891f0bd6 0x27c30b8633127a))))) (q (q (q (q (w 0x150c28b806f0542 0x8a4357854702fe 0x151c4a08937014e 0xd8a03ec089029a) (w 0x1f630b807d17aa 0x27c15381fb0555 0x30c428240898542 0x4d60ed8bf281cb)) (q (w 0xa8404f82e70839 0x4d40768bf28273 0x4ee2208938826b 0x2c041db414d924a) (w 0x2b0c15380db0d9a 0x534274818d84d6 0x6f64db83130fc2 0x51c4e681330215))) (q (q (w 0x4ce0f68a7701e6 0x6fe42184411081 0x8d412081bd0266 0x17bc1d98315047e) (w 0x18d410980250bda 0x1f430b863708b6 0x1e9c053806f18fa 0x4ce33887f102fe)) (q (w 0xd20decae50ec5 0x1614534883f06f2 0x202c128824d0fca 0x942de833705ee) (w 0x20dc42083e7037a 0x19c420d84bf109e 0x14140208146806b 0x1e141ca85bd18de)))) (q (q (q (w 0x119c4a041bd81e6 0x1b343ea865d16f6 0x6f4012826b050a 0xcdc08582df017e) (w 0x185c01a836901e6 0x1f43f880a700de 0xd609985170c7a 0x1b3413583b709d1)) (q (w 0x1d320edc9a70fc2 0xde407e8045808a 0x76c01285bd0a0a 0x42c09a80bf0912) (w 0x5fc07983950f0a 0xc1c11f81bf01fb 0x19c43f880a70c2e 0x13fa0edc07d00de))) (q (q (w 0x1684230846b1372 0x28e451e87a30ac6 0x18f412885c71666 0xf9c48f41fb8ae6) (w 0x47c0a341fb83f6 0x30ac4e2809d02fa 0x7ec2338a3915c2 0x42c3c282450ae6)) (q (w 0x47e2848940813b 0xc4409a8489013a 0x3cc1ca80fd0f0a 0x76c01a8235037e) (w 0x29c150809f0c2e 0x1bc33887f102fe 0xd6099851700fa 0xdd40df80f31711)))))) (q (q (q (q (q (w 0x9201ac07d006a 0x2074450802f031a 0x29c22f846d08ce 0x26dc3f083130f4e) (w 0x276037807d006a 0x124c04e8429023d 0x1f403787f1006a 0xd63d3807d029a)) (q (w 0x27622f802f04bd 0xbdc2de8ba9089d 0x10c207eca6701a6 0x43c2828379008a) (w 0x11620d8a690b7a 0x3cc57081550989 0x166402287850b0a 0x1e12022c0fd17ea))) (q (q (w 0x4d40df813381e6 0x1de44db80450912 0x17043e487d313a2 0x2740a6811f02fe) (w 0x185c01a85d3004a 0x1fc4053806f00fa 0x110403e40358f4e 0x91457085c6808b)) (q (w 0x1e8c40d8af7137e 0x1d8c58882df05d2 0x249444f8abb02e6 0x91457b409d82fe) (w 0xba43d1881d0b8e 0x5cc2b987631622 0xf9c02289391142 0x174c08f817f013a)))) (q (q (q (w 0x9431b851700de 0x83c30b8697190e 0x29c3f887a7006a 0x1c0446b409d80fa) (w 0x171c4df87ab0fee 0x1d8c1f3824505be 0x228457b81730ae6 0x119c12f8939123e)) (q (w 0x145c2e9811f013a 0x1a5c6438637004a 0x1f430b8035041e 0x5fc3d380a700de) (w 0x1f463e8a830fe2 0x26fc08a8992806b 0x27621d807c80df 0x248448f843500f9))) (q (q (w 0x116022807d806a 0x1f401a809d1269 0x32c09c4035808a 0x32240124045818a) (w 0x27642f893880fb 0x29e009800f0b55 0x4c2062c3e91005 0x13ec0c981a30442)) (q (w 0x4c634b8b1e822b 0x5ba09cc6950c6d 0x5362f5815f1582 0xf3c5b2415f894e) (w 0x108c5f786830722 0x324c43e86c0831b 0x22c37587470dc2 0x68e07184d90f2a))))) (q (q (q (q (w 0x1fd403585e71595 0x24ac0ff821d0346 0x1284098833f060e 0x57c490818d0912) (w 0x23641ae83591082 0xba412c87e305e6 0xe1451684711522 0x300c00585eb0c1a)) (q (w 0x145c01a862917aa 0x1364496892911e2 0x5fc17d881b17a6 0x185434a891f0aa6) (w 0x4c609c8551124a 0x4e632489d316f5 0x24cc35780c31895 0xd40058019124e))) (q (q (w 0x217c49041318262 0x4c60988c49123e 0x40a0d1c6af0185 0x2c0c4ed87c907ca) (w 0x13642cd85730a32 0x132401f41038c7a 0x1244081846b0986 0x18f428c84d90c92)) (q (w 0x18da01fc59b0ae6 0x2d3a081c0350f66 0xca408141bf8c32 0x7ee17b802483b7) (w 0xd40af84411149 0x6445086150d5a 0x309400c420b8b76 0x82c513420d8b76)))) (q (q (q (w 0x62105c6ad041a 0x83645285bb07f2 0xb2c4e88a950cf5 0x16044f484010e22) (w 0x15a42ea8c79050a 0x20442dc80c905d2 0x135c1dd847f0e9e 0x9ac59283a507e6)) (q (w 0x2264244849f0626 0x22cc3b6816f0c7a 0x31245138a6d004a 0x10dc45186191686) (w 0x1ab442c8c191136 0x22a426c820b116a 0x83422a88a7006a 0x82e2dd80191142))) (q (q (w 0x10dc4518a6d03d5 0x83410588370d5a 0x21642dd80191142 0x12a4536816e8417) (w 0x83601a8619144e 0xd430a84a10845 0x1abc1058102841f 0x173c450420b8c32)) (q (w 0xa62105c20b1146 0x2dca0c4c18905ea 0x274c2e042138a32 0x82c609403f807e) (w 0x85e30a81028417 0x1392037c06f0049 0x92100c5770402 0x16dc01240d381a6))))))) (q (q (q (q (q (q (w 0xe6c25882d88447 0x8d613c80248463 0x8e6159869d0631 0x9211dc66f0049) (w 0xa74012423f8532 0x94617680248483 0x92133c2f50049 0x9fc06c4279852e)) (q (w 0x33e067802481b3 0x9206ac0d50049 0x184c01242978c1a 0x9d613a80248533) (w 0x9214ec27f0609 0x9dc012428d851a 0x62e0c5802484ef 0x92149c2930049))) (q (q (w 0xefc01242cb8d16 0x70e0e1802485af 0x1d8216cc27f0dd1 0x2ea401242ed84fe) (w 0xbde5bb802485eb 0x92097c12f0049 0x9fc4e640998132 0x7e60fc80248607)) (q (w 0x92182c8670049 0x2fa401242c18582 0xc564f38024861b 0x92048c0910049) (w 0x32ac01243198e3a 0xcde5b180248637 0x921aac5bd0049 0x9fc1d543598b0a)))) (q (q (q (w 0xda6331802486b7 0x921c2ccad0049 0x12c012402f805e 0xe3655780248097) (w 0x921b9c3730049 0x301c012439d95c6 0x7060e080248743 0x9203dc07b0049)) (q (w 0x21401240338066 0xbce13f82f2810b 0x921d5c4810049 0x30fc01243b388b6) (w 0x9261248024876f 0x9218ec31d0049 0x9fc28f434f869e 0x73e0e7802484ff))) (q (q (w 0x920f9c1f30049 0xc5c01243bf8bbe 0x78e0f18024862f 0x9215bc2b70049) (w 0x8f40124087810e 0x61e0c38024847b 0x920dec1bd0049 0x62401240fd81fa)) (q (w 0x62629c8920804b 0xf2e4a180351275 0x13c21e7c06b1595 0x9ac6364145828a) (w 0xd6e1ad8c3a87cb 0x87a1a2c3450959 0x295a10fc49d092e 0x1b740738309061e))))) (q (q (q (q (w 0xa2a000c0010d7e 0xc2c44240e782da 0xf7c5098c2c87d3 0x166c26984d70912) (w 0x2eb40ec81b687f3 0x25620ecc10f057e 0x154c0d289530346 0xd44a6829512ae)) (q (w 0x1abc515860b1296 0xd5c09b881e834b 0x30c4a98019140a 0x228c139822912b2) (w 0x2534305894b034a 0x1abc51582d700a6 0x17dc4aa80350a62 0x252414a895710e6))) (q (q (w 0xe62200c4bf034b 0x2a640e8441182ce 0x9543fc805f07d6 0xcec19f896f048a) (w 0x66c2928143060e 0x166c43988a30452 0x10562a8853084ab 0x30c4a5892104aa)) (q (w 0x207c20889570c7a 0xd44a684bf10e6 0x255420088dd0d5e 0x12fc20a894a84ab) (w 0x66c5ee88808823 0x28941ae82ba882f 0x15cc4dc855f17c2 0x107623889428577)))) (q (q (q (w 0x1f6c4dc863d0cba 0x2bfc1544429934e 0x11862468cb888b7 0x16629480590d7d) (w 0x118e5d58b450bb9 0x1972109c3cd0425 0x243461643cd9512 0x327c61784ba88db)) (q (w 0x115448f809d0be6 0x133445086a51402 0x24d204ec943143e 0x21bc18b809d002a) (w 0xc5e5d98934813b 0x12c4341446f8796 0x5d2240c61f0c9e 0x2d6c38b83310e2a))) (q (q (w 0xca457b881d05d2 0x2f542e98637128a 0x16ec00c886f0636 0x24ec26c86190d5a) (w 0x251a0bac1bb006a 0xc6c0ba85d3035e 0x6428e86ad0376 0x7a401a893b0b76)) (q (w 0x5d620d84cb1142 0x24520f4c5210501 0x17e4120433190be 0xba406b448b8bd2) (w 0x120e241882c81af 0x20b224ac8bb0215 0xbe22f8471005e 0x1b41fa807f1205)))))) (q (q (q (q (q (w 0x2540d4889d03de 0xc8c60781b10f4a 0x2914206845d04fa 0x43c1f1878508b2) (w 0x2234220896501f2 0x23ac4aa813f0c4e 0x38415441a9886e 0x121c39a41b18332)) (q (w 0x27c20f7c3910736 0xec625382b30762 0x44407b80d51489 0x10361aa857d021e) (w 0x116a243c48b0359 0x66c4a9826b049a 0x237422a848701b6 0x14ac0d286af0216))) (q (q (w 0x228c11489210ff2 0x9c014806905d6 0xd44a6894900ae 0x16444ab42eb800a) (w 0x290c14282df05d2 0x17cc0cd82a90e3e 0x182c3b786331146 0x9ac01a894d10e6)) (q (w 0x116e54889528553 0x13341ab84a192ae 0x1dc45181310302 0x21cc154894b09b2) (w 0x23743578035129a 0x12fc2988517034a 0xd5c26c84a08553 0x24842088181099a)))) (q (q (q (w 0x207c49a82a90ba6 0xa3c05f80d1056e 0x2374088851701b6 0x21cc0d285310f0a) (w 0xc25f8035129a 0x148c26c85008553 0x2c741ab8878856f 0x23743578487126a)) (q (w 0x15c01a894d0802 0x8a44518029004e 0xbac4a5892100d2 0x11f2154c4bf0552) (w 0x220420b878f0bca 0x9c450e870285d7 0x169454a8a9300ea 0x8842bf844905d6))) (q (q (w 0x11cc2318b3b0f36 0x11c427987f905be 0x2fc043823f06ae 0xc1c49a81ef06ee) (w 0x8a41db8845031e 0xeac0e181e31146 0x254c00c881f047a 0x17e4061863d0476)) (q (w 0xa5c04281ad12ae 0xaa447c8873129e 0xd44a6894b09b2 0x145c0d288dd0d5e) (w 0x21e33884bf0a62 0x6be4518229035d 0xa241dc81790691 0x27cc5cb82910832))))) (q (q (q (q (w 0x1b7c3718a4f0eb2 0x117c23b83c300ea 0xb7c3eb82210b2e 0x1ac0ef87f90682) (w 0xd5c3d780c90162 0xd6c12a85f3108a 0x2f541cc8181126a 0x68c2cd895702ce)) (q (w 0x6bc09884cd12a6 0x21cc4a7808704d6 0xaa401a894d11f2 0x69446e86af1296) (w 0x255425f85310a2e 0xd5c22d881e810f 0x21cc09882fb099a 0x145c01a894d09b2))) (q (q (w 0x136c4ab84bf0a62 0xc241878b8082f3 0x33040d880770b02 0x228c11482dd0fd2) (w 0x24d43f1884502f2 0x6b42f5895704d6 0x256450880a309b6 0x14c446e8517010e)) (q (w 0x253c4a581a50d5e 0x12fc01a894d11f2 0xf7c653408792aa 0xe243d584890b8a) (w 0x15c0e886f90e02 0xcfc5348245021e 0x18f40a183070626 0x145c35782290552)))) (q (q (q (w 0x69446e819b0a62 0x25342cd88a3097e 0xbf43874179806a 0x742057c98f015e) (w 0x290c37f8285084e 0xc4c0f8871f0e46 0x15c03680af108a 0x9ac06487af0162)) (q (w 0xe6449a825506b6 0x17e40bc8957010a 0x145c4ac819b12a6 0x28c46e84550c66) (w 0x21cc0d286af0a62 0xaa425f8035129a 0x228c4aa80870c16 0x277435940af8452))) (q (q (w 0x2ba0bcc7230286 0x255425f8087082a 0x119c220803e810f 0x60604383d6815f) (w 0x1aca0d2c28f0f09 0xa403641ad8d86 0x6be0888c3b090e 0x5e60cd817903e1)) (q (w 0x4f20e8c5f70301 0x218a0efc1cf0916 0x5b40b885e3032e 0x16fa0b6c28b050a) (w 0x62c1df419787c2 0x78e60f88a08317 0x18640df80ff06f9 0x227c10581e281ff)))))))) (q (q (q (q (q (q (w 0xd41cd80fe837f 0x11ec01d832481ff 0x217c2fb80868077 0x82e00a85f683c7) (w 0x804180870b0435 0x26b43d087df0442 0x1e3c52789dd0fae 0x137c11684d90486)) (q (w 0xf0c1c882a1013e 0xd1442142018b36 0x1e5c18383131586 0x8a40cd890902f2) (w 0x80449c876f037e 0x145c4a089470b36 0xdac04e8c030be6 0x11bc49e8bd5170a))) (q (q (w 0x59c0b4891f10de 0x82c00a81e30302 0x2482100c26b0d52 0x86e48f885f002a) (w 0x88644e803515ad 0x82c00a812502d1 0x217c04e83ca824b 0x21e1058015010e)) (q (w 0x85204eca4307c9 0x540bf86a902ce 0x78c55880870bee 0xfe210ac201002a) (w 0x251c2c783fb1902 0x25040bf8c030b2e 0x2ec2b884d70be6 0x540f18ab117aa)))) (q (q (q (w 0x82c0b481670d52 0x21c092820108de 0x854178801503c6 0x78c04288e68177) (w 0x295a05dc0bb002a 0x166150809f00b2 0x27e17b8a6b0215 0x26d44e8822b08f5)) (q (w 0xed40df41258622 0x5b40ce8b1282cf 0x178c136826f02e2 0x5a629582850516) (w 0x5b612f84ef105d 0x236c42189a9128d 0x684597419d928a 0x80634b831a83c7))) (q (q (w 0xaba105c0d50221 0x66c32e82691372 0xb2c4ae824111be 0x11144b28035052e) (w 0x7ce24581f30c7a 0x25a4100844512c9 0x894410847103e6 0xb7c17c81fb1246)) (q (w 0x4ac01482f5037e 0x1461e88470416 0x160e8893701aa 0x129c34e83150d0d) (w 0x2cec09789728257 0xa9c04482690bc6 0x13d20f9c989002e 0x145c29b89730532))))) (q (q (q (q (w 0x82c1e681f28417 0x23ac31e831308e2 0x11144ce8851105a 0xac0df82290b06) (w 0xbd40fd82df0132 0xa40e7848b0256 0x4bc334402b800e 0x292c153862b04d2)) (q (w 0x19743ea87cf1586 0x24cc18984710c7a 0x236449788411036 0xb7c11485830056) (w 0x122c09582f503f6 0xae0038029039e 0x1c044dc82090111 0x18ac3e187bb1586))) (q (q (w 0x207431e83130a7e 0x210c4a1891f11b6 0xac4a3893d0fee 0x73c24581fb0256) (w 0x36c02b802905ea 0x42c0888225187a 0x8a41ac81bf183a 0x142c182d50742)) (q (w 0x744003801701aa 0x160c0ab8a44800b 0xae1aa87cd06aa 0x1401583550f6d) (w 0x12f4211400583a2 0x2972015c61f006e 0x23543fd81bf0912 0x43c491806300ca)))) (q (q (q (w 0x258c2cd808981ee 0x2574356851712d2 0xc6c1d983630402 0x8fa04cc03518fa) (w 0x74c2f7860502d6 0x1940df8431058e 0x10ba095c0f700ae 0x188c1bc85150c02)) (q (w 0x1114491412f81ee 0x74449b809912ca 0x27844184099800a 0x251a0e7c80b102a) (w 0x111442188db13c2 0x7ce11481bf0a7e 0x11c431e86c71351 0x210449984fd11b2))) (q (q (w 0x10a20f9c1f3123e 0x20b4428899d0626 0x160c16f81f311d6 0x1ac412b834083e7) (w 0x166c097897e8413 0x9341f58a370b32 0x24bc0df899501d2 0x7345e28972825f)) (q (w 0x10620e6c5170a6e 0x178c2f28b4b0702 0x1d5c4da8a4f054a 0x66c0e986fb0df2) (w 0x2f1411f897f02d6 0x20b423880bf0532 0xda4518416b81a6 0x7340b5818f03f2)))))) (q (q (w 0x7f412283bb04ee 0x8240e1834109ae 0xc4c09786b10daa 0x24bc4758851133a) (w 0x160c0018943100a 0x11c0318057175a 0x3c0f98229037e 0x12a424f84a7094a)) (w 0x34c03288d50912 0x30ec07b810f07c6 0x4be0068015044a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17614015394803177156301048845757890564),(2,73673722216500),(4,119860593524869),(5,138555177050236),(7,119860593524871),(9,119860593524883),(10,16980386007),(12,16711024712),(13,136904297742388),(14,15099961385),(15,3434484920534732819563188177372518783377358854),(16,89767428043307229095829545),(17,126034243265919892595023877),(18,1099004215106576436),(21,633902377326455908613926256802),(23,614087174455935674909694009396),(25,1153058409173819444),(26,2040039),(27,9408924967162288111778),(28,886454532439467932373360123908),(29,93696215411453565665189895),(30,8783169831047500055721520677691433),(31,172884213875445638384442215364310881337410),(33,104465886683271),(34,2535563669436711720926666868187157),(36,77078245444448234050519202),(37,999899733865783348),(38,15436669071),(40,8191250689517163757703),(41,16711606356),(42,9408884439714182652111),(44,27038962371686821130885031877121731659566615248900),(45,1080995317645107374),(48,402913099889380481749245399099470516371460),(55,1153061703212212276),(56,1153058406556688550),(57,1013410529593393224),(58,386578382959305066761281567924922548912145),(59,255046176605932330365764313108),(61,76473413518665513176301620),(62,1121499673254854708),(64,1013422626704695429),(65,9408961008051787546786),(66,139104932864052),(67,139104395993143),(68,4543792106240799336482930995036256),(69,38365811920806453636391324482660539411576364630033),(70,389300641935232441916208542080267184160785),(71,136901480038559),(72,1153010575720194100),(73,38388006967746293205286953),(76,123151745466420),(77,1153045214095057055),(78,126033652911564389746122781),(79,9002812830073431162910),(80,95117487751301),(81,17114800372),(83,131956026753228),(86,118209782366367),(87,21104030014092485154350856367311069250),(88,1204360),(89,67),(90,123615100264526885496700934),(91,51177732271744540592822693277680771078),(92,20771479608898339994601065114990190633),(93,16980385847),(94,116010960257179),(97,9445304991619027361893),(98,1080943082923106385),(99,28409332016489677506128721559780861340170324181009),(103,10000425012),(105,10537312308),(106,10000310324),(107,14020088513048594522141),(108,702643465285042229),(114,1080982117867987076),(115,93089501971846010809688084),(116,136355549347945),(126,131955825025076),(127,136904298946775),(128,1080982120351064196),(129,1153058410315251880),(130,1121528810648649885),(132,122060220301447),(134,13221675141),(137,1080966726785761424),(138,2832529517943985306995213925517512490407485446),(139,1032478867289171909012273487901),(140,131949516365865),(142,1139531116677685405),(143,136905304703073),(144,122060220784775),(145,118211661512887),(146,124826276897675129070723119),(149,402932708253953001837036564453784275025968),(151,1013428122719027252),(152,136904298537032),(153,14429708421),(154,8855477608954727776388),(155,2535551290036761647530132134764573),(156,38388006967746293205286972),(157,125351037247561),(158,633902378359595187675495465104),(160,11342684293),(161,2576168110282645202702860428959782),(162,927846536733384838),(164,999886538451083406),(165,932349587141902486),(166,77380661402834072996921559),(170,711654512695975969),(171,657599221734514761),(172,284377893859581741964303672503540174671538277199265798),(173,93091900048575593386975273),(174,7181353014),(175,77380661402834072996946135),(176,139104395829405),(177,1010196854899879905402200621122),(178,122060220711091),(179,1693477166224711793),(180,32704533603864770719248528624749722762829185228820),(182,138548934877277),(183,9076901592632542290126),(186,1121528812795494455),(188,2576138397908276546015288344617001),(189,113945944521174806136946767),(190,80273342496881),(191,1966243),(192,14362280022),(193,9150598491985956544632),(195,103365703934004),(196,963836848294928470),(197,125906698936372),(198,42540468503563585849316579985233526940),(199,1026915284316102788),(200,1144019320927789214),(203,111225344864161882050256969),(206,115461787854193702896123988),(209,75263933877869715160621157),(210,117659959279749),(212,9150125539249365631007),(214,487304788603388880635069062198890726785062),(215,9445854454415415705652),(216,93693817303195486557298695),(217,594281042255989469686505963633),(218,819750800968704134),(219,1035923583082487942),(220,1139543212245262498),(222,72543592925672274021048372),(223,1376296),(224,1085491217536663604),(226,2089338279360887753965761592606728),(227,761165517469425716),(228,136905708413157),(229,9408924972660920287408),(231,42206680655955148702089181132784861212),(232,1753174),(234,1335399),(235,77380661402831324217827543),(236,74357535124966574451441814),(237,633902378322701695678913249442),(238,128104447385748),(239,5192928280497422868791362279571508),(241,17614360255192095367082411884791611396),(244,314474553374970580061743726648),(245,1013428127484100767),(247,1153060058173137052),(248,11437445230550093045801),(249,2832500930070454196387812521948976522889773108),(250,1112515566226948150),(251,16644833367),(253,12684861492),(254,102266259734690),(256,140204444409908),(257,1117015860943970389),(258,9335151512112766689501),(259,15033098324),(262,9445854494552758083743),(263,9445881520549575532763),(264,9076834030390988685449),(265,38388006967746293205073982),(267,1153061709051461800),(268,113260906135695),(269,16980385864),(271,314468810017930061362114166815),(272,981897982155620454),(273,1121500773102043188),(274,2064508),(275,1108007568553730207),(276,15100870713),(279,1035925232349929606),(280,1148553160346525911),(281,314473645684224953690861387807),(282,12013690932),(284,140202833797327),(291,539068416266718458408634578121970246172713),(292,140200014569524),(293,16913473660),(295,33853833920188962826453008),(296,12685107252),(300,77078245493992227595428002),(303,85770296369245),(307,12684992564),(313,140204444147880),(314,12282388532),(315,12550823988),(316,103365100077108),(319,1878101107352944693),(320,38388007003778938716012600),(321,2211045119104011747347490360803356),(326,103915862663220),(329,134702859329588),(330,16980385975),(331,16712114228),(332,16443547700),(333,105015642783906),(334,9298010295745312423989),(335,1153061708313116862),(337,945897415875457571913424764975),(344,74357129229051205103542439),(345,140202833797328),(346,13208332683068834390054),(347,309519165776233371479642120221),(348,104465886920854),(349,4649875533854591027643909413584288548213080108),(352,968378385771446324),(358,126457864577158),(359,130870721258093759498174490),(361,1884323),(362,11342610565),(363,136904298651700),(364,9371765713849691840553),(365,1148555360108077278),(366,3984960646211910934569),(374,8412535007723143995433),(375,1153061703682113693),(377,702608275946250261),(378,103363288014900),(379,134152365056052),(380,16980090932),(385,1135011021691519029),(386,73752887513523093794529332),(390,1152967687585120272),(395,14362288212),(396,1121500773101920308),(397,140754200223796),(398,1031429330310545460),(401,1108003719927685270),(402,11437526295343385714710),(404,9408947495606993428642),(406,9371806280889344049310),(407,77380550627781393375658140),(408,8322211925),(409,14093884498193834369086),(410,1040455223410442399),(411,1031424931324395572),(412,555403963680349886941672969790262272868396),(414,9335137973273452036258),(417,1085481869137510536),(419,8486204891529061244949),(421,32040297805993102333558828),(422,7932829615108083712054),(423,1121531563320090676),(424,1711436584253612092),(425,11437553313092724973609),(426,14429610036),(428,9731874868),(429,10470088757),(431,42374213577181429352227435052864430230),(432,1026940575633997924),(433,138555176222816),(434,16644751480),(438,123709488152735),(441,9076649365211329085492),(443,633902076201832670428421931164),(445,117661570228358),(446,126457663250566),(447,140750106345637),(449,1144032512986611838),(450,125906363392052),(451,125351037165641),(452,124826276857168573564903465),(453,93998668456996079970009126),(454,9445881510100389396532),(455,15053020595190753755202),(457,106389641527148872808505361),(458,14429708424),(459,10067517575),(462,1153061703682113588),(463,93695551301644764466978838),(465,1108005919286091926),(467,113945870734198511432958029),(468,172884213875445638383925584918761343156265),(469,1085491216127352884),(470,309519165776233357734404456468),(471,314474553374948058761917800477),(472,140202833797325),(473,136904768675892),(478,172884213875458018691234231915361341915180),(480,1040455223410835663),(482,15385147554160190070813),(483,2089338279360887753966861708214294),(484,34894767858756870265132534910787480476180216758316),(485,8053899348),(487,114360551874700),(492,11400650854581838192669),(493,38388007003777839204630584),(494,8560329707622524969126),(497,14429905031),(498,93090424327065744735379485),(500,421971238626495625348940635779010127872006),(502,13208765033582005379170),(507,37783433413493434687594525),(515,1144037465621373086),(516,11437373169657520111635),(518,1117010916430250036),(526,1116961435118444573),(528,8437754773363609411126034650513449),(533,122060220711062),(537,1072087508158732360147104243748),(549,8892357587952733921380),(550,140203907104820),(551,131951328641156),(552,1080943081043664937),(553,14429905032),(554,136905372770529),(555,1108003719927357575),(556,1108009218089869462),(558,118209782268051),(560,1022576860013929463193937829926),(561,20771378191899166632398626289141383188),(566,314473344153962524007675183160),(569,103915527094324),(570,140752589668557),(572,1589839395187032124),(573,11437260579666835972134),(576,1153061708313092311),(577,136353804419100),(578,11363757331797856657444),(579,1153058404811571252),(584,14093884496543895789647),(586,1116993322835017848),(588,1013429776952729733),(593,255046176163273525740431646761),(597,9408956494009484279928),(604,277331515939669825596911108140),(608,107598198429891477224464425),(611,1080943080238358569),(613,16712081577),(615,309519165997544756919495245870),(624,2535603290470768190529410703966237),(627,131956831363177),(630,231997675199921141856040808626261644378003478927261702),(641,127008023134343),(642,131951194325124),(643,8560329705974398378119),(645,4464594007626447396902),(649,1135033558257049705),(653,126459139006569),(666,9445881510652964200638),(682,136896714563669),(685,860288146155643045),(686,85767746134044),(690,1148550411634614491),(693,1711436585125765173),(698,100617059377302),(701,1035913684323213340),(705,136904298913844),(709,1135039055815188585),(714,1135039063399170220),(727,15033376840),(740,1076464776828543126),(745,92362802389045),(763,1753209),(791,140200014921878),(795,17181909224),(800,15237573608719084118071),(803,314474552489409743442361442333),(804,14093884498193834369118),(809,126451958226985),(825,38388007003775639510040632),(831,141303955308628),(840,131956697145449),(847,314467903544966805623409025044),(858,126457663250599),(859,105015844151461),(861,1787965337157812228),(870,3547445),(875,16643981399),(880,3416349),(882,10537205893),(883,3547421),(890,1008926177124515936),(896,3547433),(901,1842030525603495980),(905,6510272596),(912,3449143),(915,2576175538829575279709225532833823),(918,218259904036963),(920,1896082519909613618),(924,9408852905719624155286),(929,74357424422001724364054665),(931,3449191),(937,1026900988382969956),(946,2576121065840441939717401652568095),(948,86867257663518),(950,1103508366972870824),(962,1228933),(969,136905708314793),(970,389300641935207681905832873525591345864708),(978,1107986125593870486),(982,126450683011157),(986,1035908187637710950),(987,1008886589873487968),(994,1144046255204147305),(997,136347495620693),(998,80273342496840),(1009,1148555360443572383),(1012,93997782959226897801060393),(1030,13208440776058035019846),(1035,89464347826474012186419205),(1036,125352446599209),(1044,89464975227449398050234376),(1054,140200014823574),(1062,1720444882952609823),(1069,1121522765482082451),(1071,16979255381),(1080,8781690632659889864870),(1084,255046175978743031858834210824),(1090,421971238626495623837783361260723659489286),(1125,9445876949321391718428),(1130,122060220211335),(1150,118209782030471),(1151,77380144857964065217847501),(1156,108202919607636518030991401),(1159,13208949690512576405571),(1166,1144039658134085701),(1173,140200551743650),(1183,105014904504479),(1232,991329),(1233,15034138745),(1236,14093884498192558907423),(1238,3416421),(1239,100061397295158),(1242,3383607),(1243,14093884498192760234015),(1244,3416445),(1246,794711),(1248,1153061708313116883),(1250,102266460979345),(1255,38388006967746293205008422),(1256,3383679),(1259,1144039658134380649),(1263,139646433157205),(1270,314474553374930038865783070751),(1274,1148550411634221218),(1277,11363739315200122454036),(1283,102266461036706),(1284,105014904209492),(1286,14093884496544566591535),(1287,1613957),(1293,9445872508951536042172),(1299,140754200461527),(1301,140754200461495),(1303,140754602557599),(1305,125352446664809),(1306,1148522370866495638),(1313,3416373),(1314,1116972980930379896),(1315,855784546259771542),(1319,3383655),(1322,3449175),(1324,10537279621),(1334,1153054010859249871),(1337,1040445326731427912),(1338,3121461),(1339,846773498512949407),(1344,11363464597822077575188),(1347,1720444885033402430),(1349,12214607926),(1351,314473645684251975838515740710),(1352,2535581006341135292618278774939677),(1355,1589839396126556220),(1358,1026920778719633462),(1359,1783483730447679532),(1362,314474552489270129104999727135),(1365,140750240481341),(1366,8855464076159572877366),(1371,136353804124245),(1373,1080989263283986504),(1377,3547447),(1379,981897982156128310),(1384,1116979029250982008),(1388,3481969),(1390,125352446599252),(1391,1135032458745421929),(1392,79172421296209),(1397,711638566623240276),(1398,8855148793948214386743),(1399,38388006873161902185701407),(1403,1153061704151875741),(1410,14020088513050473570349),(1413,314473646385435442613234032681),(1419,9445818464106941358256),(1424,15033098325),(1428,1080963974248079414),(1429,1153022121263513757),(1430,14093884496544566927454),(1433,314474553079809160784370073648),(1434,3137895),(1440,136905574064343),(1445,108202698242201285109932073),(1448,118210789040275),(1449,123153423269975),(1454,38387896242220013063675951),(1459,1026943868463816800),(1461,122060220588179),(1466,9187577558966287073376),(1469,14020097521898996146236),(1471,1153054010859167901),(1473,1153045214363574429),(1474,16712007905),(1477,1711436584052031547),(1478,68010305438936717872816274),(1481,9408965508355497582782),(1486,824248351939559476),(1490,11437841544018766741542),(1494,1368199),(1498,100063678996534),(1499,12214804534),(1500,991319),(1505,118203875909655),(1506,8892371100950437871782),(1507,1144011620587798544),(1515,74357830281905344559308966),(1520,2535563671855448907461402672087084),(1527,633902378359595187678180262094),(1530,1720444885033402462),(1534,140754200436965),(1536,314474553079800153585719410768),(1537,140204444647649),(1538,1108003718115508390),(1544,29246443889537342462511394060205613093),(1550,14429905044),(1553,9076834030390988685446),(1555,16643711061),(1556,11342700679),(1561,1153024870243909791),(1564,11342626951),(1565,1212551),(1566,14429708436),(1573,1153058405146722376),(1576,314473646385435442613838397520),(1577,20771479613851007436457157337637167124),(1582,131956831748201),(1587,9445881521099398504670),(1589,5192923329041194570895913798467746),(1598,16980582615),(1605,1116993323036246046),(1607,17180385329),(1609,108203030288100962368938063),(1612,15385134050509878386741),(1614,93091900341310668878880788),(1615,108202661339699891323461673),(1625,119687567058781688916320283),(1626,1121528814003601508),(1627,9187527987483609169974),(1631,127005875388591),(1634,124825649627337669183201321),(1636,8412417925680925843484),(1637,1080949680596918300)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ae4a384451265 0x2f1432941c38ce6 0xcec18381c31032 0x6fc0238bad0d62) (w 0x12a425381f30452 0x34c03288d50912 0x30ec07b810f07c6 0x11e0978015044a)) (q (w 0x20a442583131305 0x6fc02b812b0386 0x1114263405780ca 0x27440ce8bb500ae) (w 0x18ac3e187b90e02 0x7cc097804701d2 0x12a425381bf0452 0x34c03180650912))) (q (q (w 0x30ec08783e311aa 0x2642c18015044a 0x160e8800501ee 0x55c3e640479342) (w 0x18e133818680af 0xb0204ccae10189 0x3dc61c40c5863a 0x4ae664881a81d3)) (q (w 0x249a03dc0d300f5 0x24cc4928035007e 0x24ea01fc92f1252 0xf9c2b984411802) (w 0xecc28b80350276 0x4bc220867e825f 0x11044a1412f8636 0x11c059803f025e)))) (q (q (q (w 0x1412097c1d1000a 0x265209dc78500ca 0x14023812f023e 0x4be30c8792823f) (w 0x55e4a18441125d 0x14023811f025e 0x31f40ab411f83a2 0x14023811f044a)) (q (w 0x1ec416411f83a2 0x117c63e894308d2 0x1ec07e816c80f7 0x1402381d1023e) (w 0x103430c834e80f7 0x1ee02381d100f6 0xd0419d82770d6d 0x31607c80c4823f))) (q (q (w 0x61e02381570009 0x70e07680f71489 0x1ab41aa835901c9 0x26dc42040e58636) (w 0x6742208a8b1266 0x554262877513a2 0x2f20aac09902da 0x6f40a38a770226)) (q (w 0x12240128155127e 0x84446a86050816 0x31407b810f0082 0xb4c1aa85570a0a) (w 0x31f430c80fd044a 0x1ab401a82970766 0x155a05ec0e50636 0x1ab401a83b30316))))) (q (q (q (q (w 0xdf40b240c58636 0x13dc2ca8391080e 0xbdc2ab8603051a 0x18c5078c3d018a) (w 0x1ab405e800301aa 0x31f418d83b3052e 0x74403d8187006a 0x55a031c005097e)) (q (w 0x74403180050402 0xbd40884005808e 0x18e21a8004808f 0x1ee00284bf03ed) (w 0x210a05eca970725 0x1c9a062c937091e 0x2ee41b240e58336 0x3f6002841b00fa))) (q (q (w 0x11c07e8235089d 0x1f4356811e808f 0x11c13c800503ee 0xdfc13b80fc80fb) (w 0x9e4023807d0d62 0x24ec0728946808f 0x10dc4a0884311b6 0xa40c780910a9a)) (q (w 0x145c0888487035e 0x6c05186af05a6 0x1401a8b85052e 0x11c17c822504ce) (w 0x10fc4a14029837e 0x3f6002807d923e 0x106c07e8439156d 0xa601480fd800a)))) (q (q (q (w 0x143578c2700f9 0x2e140ee848680fb 0xa6014807d01fa 0x80a03ec2970145) (w 0xa403e80050872 0x1f4437844c80fb 0x268c05189428227 0x19842b989390532)) (q (w 0x97c1c987771372 0x207406287f71282 0xb7c002841b126e 0x31617c822503f6) (w 0x21bc133892b067d 0x31208fc04700fa 0x9444e281130052 0x11c03e886f023e))) (q (q (w 0x31409f809e818b 0x27140ef828d0526 0x24ac089811f140e 0x944133807d10de) (w 0x123405e407d808e 0x251c3fb825f0c7a 0x7ec16f8005103a 0x27e49b82f9044a)) (q (w 0x281c21c81af12c9 0x2bbc423893f067e 0x25a446f882108e2 0x99c0fd82df000a) (w 0x27c2dd817f04a2 0xbe4112802900fa 0x1404f8435008e 0x27e023807d0052)))))) (q (q (q (q (q (w 0x2084423847115dd 0x2f621a896911be 0x251c186852501c9 0x1401a893b11b6) (w 0x2f410340c5837e 0x16ec0bf809f0122 0x8940fd82df000a 0x1f4014804705f2)) (q (w 0x10e403d89648123 0x24401480050aaa 0xcfc12b894080f7 0x1ec4378473127e) (w 0x1ee048804704ce 0x248a04fc43f0009 0xa4002809f087a 0x20b4323899c813f))) (q (q (w 0x27c428896511d6 0x8940fd82df000a 0x1f4014804705f2 0x10dc49b407b80f6) (w 0x24403d80190876 0x1203dc029000a 0x33143e4407d937a 0x11c40e3865d037e)) (q (w 0x248c291836b126e 0x25a44b1859b0c7a 0xd434b86ad12ba 0xbe411282df000a) (w 0x1f441088df00f6 0x1ee014804703f6 0x1ec4b28b530009 0x1552014c02900fa)))) (q (q (q (w 0x1edc1c2895b0126 0xdcc075849b037e 0x88c18c8969108e 0xa5c041808f0c36) (w 0x32fc4ae843912ca 0x21dc49b84730536 0xbe41128267000a 0x1ee0148275008e)) (q (w 0x14c4a1406380c6 0x1ec21e802900c6 0xe741c64063800a 0xe1424a407b8d3a) (w 0x1f6014806305ae 0x64c24d8c8b0571 0x1f44b989cf0272 0x26544bf807b133a))) (q (q (w 0x11cc14d81c1197e 0x99c16f8005173a 0x9d402382f9044a 0x1f6014806305ae) (w 0x24e4421849b0271 0xbe411282df01e2 0x1f421c8029008e 0x17a41824083800a)) (q (w 0x20c3d28a47020e 0x21bc14d847304ea 0x99c002807d0872 0x210a041c029008e) (w 0x2cb4244849b0096 0xcdc0b387b913a2 0xa400284390106 0x89431e807d00c6))))) (q (q (q (q (w 0x25044a3804705f2 0x70465f807b1276 0x1f421c886f08e6 0x11c014827500c6) (w 0x2ee40024029800a 0x251c14b8c02808f 0x300c3e5404b9286 0xaaa031c005008e)) (q (w 0x66c1d280e3018e 0x12242558851060e 0x120c4c48805005e 0x2fbc3f1813d11d6) (w 0x17a42f582970532 0x106c05981ef00c6 0x11c27d80d3017e 0x16ec002885f0662))) (q (q (w 0x354067817d0492 0x8a40df806f0052 0xbe0ea869d073a 0x267400284370035) (w 0xbe023804b005e 0x11c02585551339 0x2dd2025c02f000a 0x12c2268995052e)) (q (w 0x11c25f81d5005e 0x12e21b8940805f 0x236c42187651271 0x132c22a81bf086e) (w 0x641b5804b0756 0xbc0ea800505ae 0x11e02380050dae 0x53c0a382511719)))) (q (q (q (w 0x104012893f1866 0x3bc614810f0aae 0x16ec0ea84fb01a6 0x354067804702fa) (w 0x18cc2fc8b850052 0x9607e86af052e 0x10dc599824d0189 0x2e1428b82d70b36)) (q (w 0xddc1ef80470016 0x214002841b004a 0x34c01786710d5e 0xa60df80fd0052) (w 0xbc014849b0ed1 0xe1a012c005004a 0x1400d80250066 0x21400581a30d5e))) (q (q (w 0x2e023802f01fa 0x2c8400582070009 0x6fa005c00b000a 0x1eb449d401b80ca) (w 0x1400580fd006a 0xb4c0ed8b84800b 0x2e30a8697006a 0x9634b85bb042d)) (q (w 0x6401281311245 0x962012c437086a 0xb4c601800b0bd6 0x2cac081400b806a) (w 0x15744d781050c36 0x208a014c03505a6 0xbe41288310186 0xa4019c6af1641))))))) (q (q (q (q (q (q (w 0x1c4625822e8053 0x10dc01a8033067e 0xc1c406835b11b2 0x49c3248333083e) (w 0x1f244e88a4f086e 0xa4002863d01ae 0xce01a8437124e 0x182c4bb82b71265)) (q (w 0x260c47786af1456 0x9401a803312d2 0x10d42aa80050052 0x9601289de8053) (w 0xce1d4836f17c1 0x10621b8035124d 0xb7c12280330cb9 0x9fc19d833f02b6))) (q (q (w 0xc1c1858a431372 0x145c0df81790842 0x2cc5c286af0262 0x166c13582a107fe) (w 0x10dc00c863d16ba 0x940208029000a 0x4c459040259642 0xa421b80250ba6)) (q (w 0x119c01f4025800a 0x4c431486711246 0x18fc60881ac8053 0x5dc2708a4f0c82) (w 0xeb4207835d0f92 0x9641748a910cc2 0x14642f582f31036 0x1a5c05182ef09b2)))) (q (q (q (w 0x24cc4928abb08ce 0xd41698923124e 0x4c4002826b0b76 0x60400c812f0052) (w 0xa605980250c52 0x40a019c0050ba6 0x60430c89330d2e 0x642dd8629004a)) (q (w 0x1224599403f8052 0x235404c84c70083 0x216c3c287cd072e 0x2a9442080f3072a) (w 0x249c62e859b0336 0x16ec01a80051246 0x2422023c1bf0032 0x166c2928649166a))) (q (q (w 0xa4023803e8097 0xcc31480250302 0x3b410880b08053 0xfe31e80d68067) (w 0xa435781310205 0x18a401281810c32 0x237a014c0190b76 0x1e140be4047815e)) (q (w 0x18e07c83e310b6 0x940c0803511b2 0xa601480190c52 0xa2031c03500c5) (w 0x1fa40f840658882 0x2094411806f860e 0x9cc57b833f102a 0x142658265037e))))) (q (q (q (q (w 0x182c34b803505a6 0xbbc41540718146 0xb4c34b80710206 0x940c08619006a) (w 0x1bc4bb40718c52 0x72419f88cb037e 0x26645e386ad0996 0xd400280711306)) (q (w 0x18a401281810c32 0xe5c282406f812e 0x1c601a885b0f0a 0x2841a183d10289) (w 0x1da03dc78500ce 0x1d4c1a687b50ba6 0xcc0fe821d00f6 0x17bc18182d106b6))) (q (q (w 0xd0419f81270192 0x9940378a27037e 0x16ec35684cb0392 0x195401a82d3000a) (w 0x18a401281810c32 0x2a41e8809480df 0x19c0f6825d0142 0x1abc34b896880cf)) (q (w 0x14141c18c3880ef 0xadc01988310282 0x144c1899912ee 0x289c30585ef006a) (w 0x19403b86190206 0xa431480250302 0x256c15b89628067 0x57c177895d1042)))) (q (q (q (w 0xb4c00281030066 0x182c0148619006a 0x6040328077144e 0x2082019c629004a) (w 0x2bdc2e98357026e 0x57c19488df12b6 0xa430c800505a6 0x1db40df860b0c6e)) (q (w 0x289c01a80330996 0x940c0806500ee 0x17c43c407b8c52 0xb6440488ef02e6) (w 0x1ec4c18977123a 0x132c03781bf0eda 0x1dc513860b0066 0x604002803500ca))) (q (q (w 0xce0148629004a 0x1e040658a4f0071 0x86260869f0042 0x3fc5368b7f0441) (w 0x4dc010895d104a 0xcc00280350ba6 0x60426581bf0d5a 0xa41ab8629004a)) (q (w 0x2b1c5bf88148073 0x8a407f8a6d026e 0x141ab803911be 0x132c3b681bf0052) (w 0x6043568a27006a 0x27201cc629004a 0x7c4411871f05d2 0x212426b831308fe)))))) (q (q (q (q (q (w 0x83453683610896 0x256c65b82ed01fe 0xcc0028039196a 0x18dc30c81c90b76) (w 0xd4265876d037e 0x940c086ad144e 0xe601484410c52 0x574474804711c5)) (q (w 0x84220895c808f 0x1abc31a876d008e 0x2cc0dd81030aae 0x60430c8035000a) (w 0xcc0148629004a 0x4ea010c4df0072 0xd4079839510b6 0xd4076885a808f))) (q (q (w 0x211c0d1884e80df 0xf3a03bc0351096 0x32cc096407b8932 0x1b840cf81a10d76) (w 0x1cc437582ad0806 0x22c0a887950e42 0xe942c0807b1006 0x5bc05384630912)) (q (w 0x2fc01682e908e2 0xb5406d882b03de 0x141400b87850282 0x3fc26c851d01d2) (w 0x25f44c28b410d5e 0x195401a80b312c6 0xd5c037863d0c32 0x1dc189800504d6)))) (q (q (q (w 0x840df804700ca 0x18a401281810052 0x314a016c0330072 0x14140a0802f068e) (w 0x1435781a301d2 0xe40198671006a 0x18a4012818100de 0x840df835709be)) (q (w 0xbe014852f0ae6 0xb4017821312b9 0xd403280770626 0x6fc02383570066) (w 0x60401480390042 0x237a016c629004a 0x604220802f00c6 0xb40148629004a))) (q (q (w 0x2e142f881d8805f 0x15d422089631682 0xb401788e901f2 0x186401a8021037e) (w 0xa431480250302 0x11044b140218072 0x6044b8860b1682 0xe40148629004a)) (q (w 0x2354036402d8042 0x2122017c3950f0a 0x2d0203bc12f008e 0x25744b5807b8c16) (w 0x1ec470407d806a 0x504282407b91be 0x6fc09780e91046 0x2b0c4dc81f1007e))))) (q (q (q (q (w 0xc4c19987e10fb6 0xcc002806300f6 0x1f4016806f0072 0x940c0802100ca) (w 0x4cc28240638c52 0x40c3578089108e 0x148c2cd806300ee 0x84016806500fa)) (q (w 0xa4019803900de 0x18a401281810c32 0x31f422083628043 0x18a401083310302) (w 0xcc40c08c7d1262 0x92a010c0210c52 0x1c4c0c0402598fa 0x24dc31480250053))) (q (q (w 0x92c02988db0176 0x132c4a040258042 0x93c02c402d8042 0x17c17187010866) (w 0x128c3cb80df00ba 0xdac64f83c7038a 0x5cc0cd851d04d6 0x602019c2dd0b02)) (q (w 0x14c46d862902ea 0x174c01940398042 0x94002802d037e 0x236c31483cb127a) (w 0x250401c801900a6 0x2ff449c40198042 0x844a086ad0032 0x18a409780288033)))) (q (q (q (w 0x842a88b85126e 0x18440b82868053 0x1c441b8840907d2 0x1184025838b0df2) (w 0x9ac059843b091a 0x66c2e9863d0286 0xb60df85250b36 0xf9c2288041005d)) (q (w 0x604079891f00e2 0x166c5528843005a 0x94357867f126e 0x142e985bb127a) (w 0x6fc0cd80190a4a 0x236c31483cb0052 0x1c4a016c02100a6 0xb451381810042))) (q (q (w 0x50a017c6290c16 0x18f42cd83a9191e 0xbc49b8c03128e 0x289c48f818106d6) (w 0x174c292819b005a 0x2cc3058029037e 0xf2c49e8025000a 0x8402988db0c52)) (q (w 0x10140f140298032 0x1d1c21282b51926 0x1bac376802314aa 0x2c403587f7011a) (w 0x14140ff83a50156 0x2824053848901c6 0x63442181a5060e 0xcfc40e835b03de)))))))) (q (q (q (q (q (q (q (w 0xbbc10785eb145e 0x251c30a80a30016 0xb4c05989370186 0x16ec49e8655006a) (w 0x247c1b5841b0a32 0x642b982dd037e 0x1402988db004a 0x18a41e580291272)) (q (w 0x8448f843b0042 0x54c23c84c48017 0x5b440e848905d2 0xd416982ef029a) (w 0x210c51386190caa 0x16ec0058181008e 0xb740df891f07ce 0x14c46d80250ae6))) (q (q (w 0xf2c0148939000a 0x8e00c80210c52 0x251c31e849318a1 0x247c28c83e70046) (w 0x2c0c080471086 0x15cc16e81bf0b76 0x14c46d80250032 0xf2c0148939000a)) (q (w 0x251a011c0210c52 0x8c49b80c302be 0x2c0c08619144e 0x24e40128019006a) (w 0x18a401083cb0052 0x31440238aea8017 0x247c38983e70302 0xb740df85190b76)))) (q (q (q (w 0x14c46d80190ae6 0xf2c0148939000a 0x18f435789370c52 0x94010800b0cfe) (w 0x660f281be8017 0xb6a010c445126d 0x8e25a80550bf6 0x9625b84b30de9)) (q (w 0xa602280dd09d9 0xac2012c4a90049 0x187c0eb402d8bf2 0xce30f8230805f) (w 0x4d201ac60f0409 0x158425c403982fe 0xe00180668083 0xd7a015c92b0055))) (q (q (w 0x4040d940458c3a 0x12e16180b8808f 0x2029c2c302f1 0x96c0df40018166) (w 0x16613081be80ab 0x6fa02ec263037d 0x15140df405f8a9e 0x18e2a481be80c3)) (q (w 0x6fa032c253037d 0x69c0df406780d2 0x1ae0d581be80d3 0x6fa037c185037d) (w 0x79c0df407183c2 0x1ee0dd81b480ef 0x1b203ec1bb036d 0x15841e4406d8376))))) (q (q (q (q (w 0x216168829c8107 0x15e02b800b1489 0x3012044c06708ba 0x17fc022408b8c4e) (w 0x116091883d0c5e 0x143c28a807b00c5 0x1ee63385a90bf6 0x15602a806503f9)) (q (w 0x174358805f0bb1 0x65a02fc3f30b12 0x6c08740658b3a 0x43c07a8056811b) (w 0x10c02b408f8162 0x166c0f44043811e 0xf8c0668056811f 0x24607c8c1d0f0a))) (q (q (w 0xae409184571845 0x1e12049c0f90c4e 0x1ac22e804701f2 0xb1416488db0b76) (w 0x36c3c24047888a 0xfb42154095864a 0x19d406d84890bb6 0x2b0c189832508da)) (q (w 0x1ee44e88a4f0f86 0x207204bc59b0c56 0x248a04cc81b088a 0x2c4b240218042) (w 0xd5c09b40218042 0x178c5d28b92813b 0x293c4848b4b0b32 0x53a04fc19b136a)))) (q (q (q (w 0x28e21580a1809a 0x22c03b827b00a9 0x22e1e986b480ab 0x1f2054c06b0111) (w 0x3ec22e82bd046e 0x156c03b407d84fa 0xa03bc2b9057e 0xb8c540400380f2)) (q (w 0x121405a838e80f3 0xf72055c4cf0af2 0x62057c06b00c2 0xd450d401980ee) (w 0x2daa01ac58718d6 0xd203bcb510116 0x2f5a01ac1b90a82 0x15a034c06300d2))) (q (q (w 0x26004800f0026 0x3e05d829511b5 0x29a009c54111fd 0xa017c02f0762) (w 0xfec29a802b064e 0xacc1d88039014e 0xe253817f0472 0x22015c239005d)) (q (w 0xbe1d882390066 0x72c58b83ef0011 0x16a42b2806300ba 0x145402787388067) (w 0x16a44e0861d00f6 0x13e2538c670bf6 0x241f9858d0ba9 0x15a027c04f06ea)))))) (q (q (q (q (q (w 0x1e0088007001a 0x214c006c31303e1 0x464cf898111da 0x2203dc2e907c9) (w 0x22e5368b8316fe 0x6e00d806700ad 0x6a053c9a10041 0xbc05340b184fa)) (q (w 0x110c01040b58bee 0x1a7401585f68173 0x2a400c402b8172 0x1374283806b01f2) (w 0x8c00440bd80c2 0x8e2d4869b0902 0xce34e80330005 0x30e05a80b90bee))) (q (q (w 0x16a40318b170045 0x24da011c05d0d36 0x30e06180c59342 0x17dc06180330169) (w 0xcac2e480488187 0x16c016404983da 0x12415c8a351726 0x17f41b3809e805b)) (q (w 0x36c30f842d0856 0xc840224049873e 0x1a74001404581f2 0x17dc05c802b0007) (w 0xc84022802c8057 0xb607c862f0bfe 0xb2022c02b0189 0xac46d84a7000e)))) (q (q (q (w 0x10cc05b402d808a 0x18ac3e186cd04d6 0x205c4fd4045858e 0x66c06e800102e2) (w 0x1b3438081f1073e 0x2b0c13582c70362 0x124001893a8003 0x2b0c3dc80a7094e)) (q (w 0x250429d862b0f86 0xb406182c70056 0x3e0078944805b 0x10a016c02d0009) (w 0xb418b40438f0a 0x9ac0ad402b8056 0x1261718b8a805b 0x1a642d48565009d))) (q (q (w 0xa7c190803703da 0xde34c84a70b52 0x1a642b280130011 0xdc2fb40138b52) (w 0xac05380b513ea 0x1441be402b800e 0x117400d4037809a 0x13e031806b00aa)) (q (w 0xcf4004811b0295 0x1c17f811d02c2 0x13e003804e80a3 0x1561f883f50011) (w 0x2f8202dc2e701cd 0x5a432b80651616 0x1d1c56c805b00f2 0x1f843ee87df0d9a))))) (q (q (q (q (w 0x16e292863d165a 0x2592032c5a30779 0x3b400d409f82ae 0x232053c1110216) (w 0x20b40688ad10386 0x266c053894308e2 0x266a046c09f002a 0x2d604f8015083a)) (q (w 0x2142045c6b10115 0xc4c090842b006e 0x16c0298489060e 0xbc4bf899d0b36) (w 0x544cd89890166 0x250c04888eb003a 0x3440e18ad1017e 0x22c4ca892f0a7a))) (q (q (w 0x23404f80b5105a 0xb403c834a806f 0x8cc3668c99032a 0x26a431e87e10fb6) (w 0xdb4244899d10a2 0xde401c800307fa 0x262401b84fb0a06 0x23400e80151336)) (q (w 0x27c045809111d6 0x20b456880d1017e 0x12c4974037816a 0x544cd8989006e) (w 0x265404888eb011a 0x27c05a882d0116 0x42416640379286 0x2144254836d09a2)))) (q (q (q (w 0x26742cd80530626 0x244475845f005e 0x2344bf8525006e 0x2d4416808b132a) (w 0x1c19a405b813e 0xde01b810a816f 0x2a1c032841300f1 0x2b0c52187e1005a)) (q (w 0xdc06d82a70e3e 0x23400e89890166 0x266c4ca894304d6 0x2dc4288313002a) (w 0x22c02d8003133a 0x2d4416809111d6 0x2a7a01bc00b013e 0x89a02dc2e305ce))) (q (q (w 0x6e2032c6270952 0x1c0f54079800e 0x1e0038034811b 0x21441b680f30141) (w 0x122404988eb0626 0x27441998649060e 0x267431e865d0f92 0x266c01b897f005e)) (q (w 0x1640384035802a 0xab403a8193100a 0x44406d80c90062 0xe403387851286) (w 0x26a45068489093a 0x244c4c4826b0626 0x1b9c56180b710a2 0x19743e489d10faa))))))) (q (q (q (q (q (q (w 0x2654019899d0c7a 0x544cd82e9006e 0xce0d489428063 0xd405b88510062) (w 0x266c174892f132a 0x1ec4a14031802a 0x194019885080b3 0x1f54366805911d6)) (q (w 0xc4ce863d0cba 0xba4018801d006a 0x265401b80151336 0xc604f882d125e) (w 0x2341a081910109 0x29b400a805d067e 0xf641f240338d62 0xba44758033003a))) (q (q (w 0x18f40188943105a 0x544cd802f133a 0x6a44284035813e 0xca02cc2a100ca) (w 0xe8c19740238046 0x5425480f30136 0x19ec24484748067 0x144422c85990012)) (q (w 0xa94153819301b6 0x18f401988510626 0x13740098541133a 0x1c444b989b513a2) (w 0x8c00e83e5013a 0x23ac01a826b0c46 0x29b4174894300b2 0x27c00a86b11336)))) (q (q (q (w 0x4e4978031105a 0x1804086806f09e9 0xc8c5b580570bde 0x3e431384a50242) (w 0x42c066801a8047 0x6c3724031821e 0x4c01880ed0386 0x38406e86ba8067)) (q (w 0x3cc25480a2806b 0x14c183831310a2 0x267447589950b36 0x27c01780910116) (w 0x25fc019852b0026 0x283402d402f925e 0x32643f0865d0e5a 0xa9c38f8ac31372))) (q (q (w 0x12941fe842b01b6 0x18f427d83c106ea 0xa432e405384d6 0x1b344dc82a70092) (w 0x1f843ed81991586 0x9ac31e89a9151e 0x29641fd40298626 0x122401c84d10102)) (q (w 0x12c02981830052 0x23ac42883131286 0x2dc00e899b133a 0xcc00a80030122) (w 0xbc4c48913006e 0x2654009809f125e 0xe009809f0116 0x12a4009c3070145))))) (q (q (q (q (w 0xe0058002803b 0xa601f8a7500f5 0x137403580610a21 0xafc0588018805f) (w 0x66312806300d6 0x2c4a18003156d 0x2e22380208007 0xa017c625005d)) (q (w 0x188c0fa40339342 0x57405d898c806f 0x2ec14a88ee807f 0xc4d0895c8097) (w 0xac4d0896880a7 0xac4cf40598006 0x15ac141804880c7 0x19601588548093))) (q (q (w 0x122033c02b12d1 0xb8c4268351093a 0x1ae2d283388093 0x189c07d827d0f49) (w 0x1c6007893680df 0x18c015804b12d1 0x18e04389228097 0x248a03ac02b1331)) (q (w 0xac499407b8436 0x21e2358162810b 0x1ce491807311b1 0xc2b9852d075d) (w 0x243c10f8b2c811b 0x26e452789d1160a 0x18ac3dd87b9074e 0x16ec2cd8521011e)))) (q (q (q (w 0x2422047c63d0006 0x2461c4839f1786 0x24e49085331295 0x146c0018691009e) (w 0x3d41bd409b8006 0x2f41ea89530032 0x66312802f015e 0x189c22c805f0011)) (q (w 0x25344be80f90046 0x145c04d801912ba 0x8e51980028033 0x139c31280bd1241) (w 0x642dd85390046 0x22c09540198006 0x2a74348863d07ee 0x8e001802b13ae))) (q (q (w 0x2b74011801515bd 0x2d9c00180930032 0x17dc00140238006 0xcfc1968340805f) (w 0x17e05b805d0d62 0xc01584dd00d2 0x11144a040698c46 0x840018069125a)) (q (w 0x8e00c802f0046 0xc034c4451275 0xa011c023124e 0x15a049c0230312) (w 0x3b407b801b0dca 0xa466580318062 0xb1448f807b0b16 0x24c01587c51652)))))) (q (q (q (q (q (w 0x8c29c85bb0032 0xc0c1a040198006 0x22c02e86b100be 0x8e02780030056) (w 0x8a027c01511d9 0x2a42294023802a 0x2b0c04a405f87c6 0x18ac24487c30072)) (q (w 0x23a4162831313da 0x265c05b884f00be 0xc0118075002a 0x249a011c02f0032) (w 0xc011806980d2 0x236a03ac0210047 0x5ec2b582a30576 0x2cc0ae88e1155a))) (q (q (w 0x1ee44e885bb00be 0x18f458287c115b2 0xc31587bb1372 0x119416780828127) (w 0x197409485790626 0xba464e83af1092 0x1f0c36680b3011a 0x18f458287b913a2)) (q (w 0xc31587bb1372 0x5c01a408384d6 0xe402d8325002f 0x202c2448b7b0626) (w 0x20c41381cf1046 0x17c01580b3016e 0x26e43e18ac30b76 0x1ee431e81250f76)))) (q (q (q (w 0x24c01880030c56 0x24c4222800e806b 0x6401a805b802a 0xd603a802f0006) (w 0xd4162804711b1 0xc017807500be 0xac0b5800300d2 0xa01ac0210006)) (q (w 0xc4c01d4047976e 0xebc0608843003e 0x2cc01482e9193a 0x1f0c3668ac304d6) (w 0x7e00182c50c56 0x2dc00f80310131 0x7e001805f008e 0xb9401d811508f5))) (q (q (w 0x214c1f2831305c2 0x5401880b7105e 0x1b3400f803f001e 0xb1431587c31586) (w 0x188c02f84dd008e 0x16ec01a801900c2 0xc017802b0046 0x1e143a180d8801f)) (q (w 0xdc07c8c1d08a6 0x24ea00cc03111c6 0x18f4412801907ee 0x3c00a89810062) (w 0xac0b5802f0006 0x2ee4007c0210006 0xc27d89a10006 0x7e018802e8033))))) (q (q (q (q (w 0x8e4108015105d 0x265c358805d0681 0x111403d402992ce 0xf9416f80290063) (w 0x3c366809700e2 0xb1431587c30836 0xbc00f80230006 0x1340a4801a8053)) (q (w 0x30f407984a9021e 0x644b3885306da 0xa40388031005e 0x7c04c40298006) (w 0x158c06e815905d2 0xa04153803b093a 0x1b34059831313da 0x2b0c13587bb1372))) (q (q (w 0x18f4162862b0f86 0x52406c40318006 0x12a4087804d004e 0x20841b68c3d01e6) (w 0x7c01780191016 0x327405f80a6804f 0xc40178003004e 0x18ac3e186cd0052)) (q (w 0x144a013c003058a 0x24b400c800300c6 0x3c01385270a42 0xa6017841b0006) (w 0x642bd83f7123d 0x3c0138527003e 0x18f4017841b0006 0xac019816b0052)))) (q (q (q (w 0x3e0018bb70006 0x7e0078453005d 0x23f400d80770111 0xbc0078019003e) (w 0x21042228842801f 0x191417081168033 0xa9c02280dd110a 0x2cc13583130362)) (q (w 0x18ac3e18ac30f76 0x6e001800f0592 0x257446f800d108d 0x36007800300ce) (w 0x293c3e18ac30121 0x3c164862b0f72 0x209200fc59b0006 0xb244c0893b078a))) (q (q (w 0x32013c003001e 0x2b0c00880150066 0xb24015862b0f86 0x7c2008c003001e) (w 0xcc4c08967003a 0xf9200ec0f3001e 0x24dc01180791556 0xc1c028803312b6)) (q (w 0x26b436681f1007a 0x3cc3dc8a4f0f76 0x2b0c00e86a7002a 0x3c164862b0f86) (w 0x7400a80530006 0xb2431587c31586 0x460088003001e 0x9c0f883130031))))))))) (q (q (q (q (q (w 0x1eec019800d0116 0xb2431587c31586 0x4432a8003001e 0xf6c1d28040801b) (w 0x12dc25980870012 0xc1c18580a30e16 0x7c401e84910a16 0x1eec4d680b30336)) (q (w 0xb43dc89d1149e 0xd4c36680030592 0x18f43e18ac3001e 0xe94035401d81e6) (w 0x12a40128bf5126e 0xc2c051870b0912 0x7c401e850b060e 0x26e44d680b30336))) (q (q (w 0x1ee44e88a4f0f76 0x1b3400182c9005a 0x1f0c561800f06a6 0x22c013402381e6) (w 0x1eec019802312ba 0x4400686550b76 0xc00782c90c56 0x28c2548058801b)) (q (w 0x19406d8307004b 0x260c000839f03e2 0x44016800d1322 0x1f0c3668ac30836) (w 0x3c164802b0c56 0x7c576400d8006 0x18ac3e18ac303e2 0x46001800f0592)))) (q (q (q (w 0x265c00a803312c5 0x540054027803e 0xc01389271302 0x2f8449d4015801a) (w 0x37405583db0ad6 0x6c4192849d092e 0x25e44be83131352 0x26e405980111096)) (q (w 0x9ac3dc89d10f76 0xb45618353001a 0xb2431587c30d9a 0x3600a8003001e) (w 0x18ac00f801d0045 0x1a4001800f0592 0x360018015001a 0x401684470095))) (q (q (w 0x2644366841b0592 0x3c001802b1266 0x401280648003 0xe7c0f880db060e) (w 0x1f0c561800d1306 0x3c164802b0c56 0x13c00540018006 0x2e00088d90006)) (q (w 0xf1446f808b1029 0x18ac3dd88db0066 0x36001800f0592 0x20ec005808f11d2) (w 0xac477800f0592 0x447188e50006 0x12a400983328023 0xcc00688df11d2))))) (q (q (q (q (w 0x18ac3dc89d10016 0xac477800f0592 0x3cc00088e30006 0x16c01040018022) (w 0x262005c0330006 0x24f44a0801b0116 0x36001802b128e 0x111404c808b1259)) (q (w 0xb2400c800d078a 0x18ac3dd8003001e 0x2c010800f0592 0x91a006c0030066) (w 0x1241928039002e 0xc4c244849d092e 0x247c421819d0036 0x2b0c0598947127a))) (q (q (w 0x27443dd89b90f86 0x18ac3e08ad90f72 0x1954000800f0592 0xc01580330016) (w 0x22008c00d0b76 0x21c422c808114e6 0x64c06d85990072 0x11ec1928a870912)) (q (w 0x1114042831313da 0x2b0c20d80190132 0x188c3dc89d10f86 0x16ec01980210002) (w 0x2c00883c5001a 0x3c164862b0f76 0xcc010400b8006 0x2c00080b7001b)))) (q (q (q (w 0x9f40214001808e 0x292005c31f015a 0x97410c800900fe 0x1f4037845d06ea) (w 0x1b402b805516a2 0x11643c2810f07c6 0x3e4313800f001a 0x407c800b0002)) (q (w 0x1e35380068003 0xfdc40d808b0b5d 0x206400389310c7a 0x247c04281190ca6) (w 0xc00780010a7e 0x1c2218072800f 0x429f853b123e 0x140178003001e))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  intro h44 h58 h59 h64 h76 h80 h92 h96 h100 h106
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3913,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1077 21),(R u57 Z2070 57),(R u121 Z2942 121)⟩,⟨⟨Z291,Z4006,Z291,Z291⟩,Z1299,Z2371,Z3257⟩,⟨⟨Z558,Z4087,Z558,Z558⟩,Z1544,Z2617,Z3515⟩,⟨⟨Z923,Z4152,Z923,Z923⟩,(R u44 Z1820 44),Z2771,Z3775⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3952,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1129,(R u44 Z2179 44),(R u121 Z3038 121)⟩,⟨⟨(R Z400 u80 80),(R Z4023 u106 106),(R Z400 u80 80),(R Z400 u80 80)⟩,Z1341,Z2411,Z3302⟩,⟨⟨(R Z666 u69 69),(R Z4104 u100 100),(R Z666 u69 69),(R Z666 u69 69)⟩,(R u96 Z1586 96),Z2652,Z3575⟩,⟨Z956,(R u101 Z1901 101),Z2814,Z3826⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3969 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1171 85),(R u44 Z2234 44),(R u57 Z3112 57)⟩,⟨⟨Z465,Z4040,Z465,Z465⟩,(R Z1392 u92 92),(R u44 Z2436 44),Z3327⟩,⟨⟨Z747,(R Z4120 u106 106),Z747,Z747⟩,(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2674,Z3653⟩,⟨Z994,Z1957,(R Z2881 u64 64),Z3862⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3986,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u96 Z1225 96),Z2332,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z529,Z4057,Z529,Z529⟩,Z1506,Z2551,Z3452⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4136,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1734,(R u37 (R u21 Z2710 21) 37),Z3716⟩,⟨(R Z1036 u92 92),Z2017,(R u57 Z2926 57),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3917,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1083 21),(R u57 Z2083 57),(R u121 Z2973 121)⟩,⟨⟨Z305,Z4010,Z305,Z305⟩,(R Z1313 u58 58),Z2382,Z3261⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z4092,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,Z1565,Z2627,Z3524⟩,⟨⟨Z927,Z4156,Z927,Z927⟩,Z1831,Z2791,Z3782⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3956,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1140 21),(R Z2217 u108 108),Z3052⟩,⟨⟨(R Z405 u80 80),Z4027,(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1365 u59 59),Z2415,(R u96 Z3306 96)⟩,⟨⟨Z678,(R Z4108 u100 100),Z678,Z678⟩,Z1592,Z2656,Z3589⟩,⟨Z970,(R u37 Z1908 37),Z2837,Z3830⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3973,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1194,Z2276,(R u121 Z3132 121)⟩,⟨⟨Z478,Z4044,Z478,Z478⟩,Z1409,Z2464,Z3333⟩,⟨⟨(R Z772 u80 80),Z4124,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u37 (R u1 Z1677 1) 37),Z2680,Z3660⟩,⟨Z1007,(R u37 Z1972 37),Z2892,Z3873⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z3993 u100 100),(R u76 Z181 76),(R u76 Z181 76)⟩,Z1235,Z2342,Z3207⟩,⟨⟨(R u76 Z539 76),Z4061,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1519,(R Z2566 u58 58),Z3460⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4140,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1771,(R u101 (R u85 Z2736 85) 101),Z3724⟩,⟨(R Z1041 u92 92),Z2029,(R u121 Z2930 121),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3943,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1104 85),(R u44 Z2128 44),(R u121 Z2979 121)⟩,⟨⟨Z334,Z4014,Z334,Z334⟩,Z1331,Z2390,Z3293⟩,⟨⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z4096,(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108)⟩,Z1571,Z2642,Z3563⟩,⟨⟨Z934,Z4160,Z934,Z934⟩,(R u101 Z1889 101),Z2797,Z3787⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3960,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1157 85),(R Z2221 u108 108),(R Z3100 u92 92)⟩,⟨⟨(R u65 Z434 65),Z4031,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1381,Z2420,(R u96 Z3310 96)⟩,⟨⟨Z697,(R Z4112 u100 100),Z697,Z697⟩,(R u96 Z1636 96),Z2660,Z3596⟩,⟨Z980,(R u101 Z1933 101),Z2850,Z3837⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3978,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z1213 96),(R u101 Z2310 101),(R u121 Z3144 121)⟩,⟨⟨(R u76 Z496 76),Z4048,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u85 Z1475 85),(R (R Z2483 u80 80) u108 108),Z3351⟩,⟨⟨Z779,Z4128,Z779,Z779⟩,(R u101 (R u65 Z1703 65) 101),Z2688,Z3668⟩,⟨Z1014,(R u101 Z1988 101),Z2906,Z3877⟩⟩,⟨⟨⟨Z258,Z3997,Z258,Z258⟩,(R u57 Z1248 57),Z2348,Z3211⟩,⟨⟨(R u76 Z544 76),(R Z4079 u100 100),(R u76 Z544 76),(R u76 Z544 76)⟩,(R u96 Z1530 96),Z2589,Z3467⟩,⟨⟨Z897,Z4144,Z897,Z897⟩,Z1785,Z2753,Z3742⟩,⟨(R u85 Z1064 85),Z2046,(R u121 Z2934 121),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3948,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1108 85),(R Z2142 u58 58),(R u121 Z3028 121)⟩,⟨⟨Z378,Z4018,Z378,Z378⟩,(R Z1336 u92 92),Z2399,Z3298⟩,⟨⟨Z622,Z4100,Z622,Z622⟩,(R u96 Z1582 96),Z2648,Z3569⟩,⟨⟨Z944,Z4164,Z944,Z944⟩,(R u101 Z1894 101),Z2806,Z3810⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3964,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1167 85),(R u44 Z2226 44),(R (R Z3104 u92 92) u108 108)⟩,⟨⟨(R u65 Z443 65),Z4036,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1388 u92 92),Z2430,Z3321⟩,⟨⟨(R Z719 u80 80),(R Z4116 u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,(R u96 (R Z1654 u92 92) 96),Z2664,Z3639⟩,⟨Z988,(R u101 Z1937 101),Z2858,Z3858⟩⟩,⟨⟨⟨Z151,Z3982,Z151,Z151⟩,(R u96 Z1219 96),(R u101 Z2320 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z510 u106 106),(R Z4053 u100 100),(R Z510 u106 106),(R Z510 u106 106)⟩,(R u85 Z1488 85),(R u57 Z2490 57),Z3405⟩,⟨⟨Z830,Z4132,Z830,Z830⟩,Z1727,(R Z2697 u100 100),Z3710⟩,⟨Z1025,(R u101 Z1998 101),Z2911,Z3881⟩⟩,⟨⟨⟨Z285,Z4001,Z285,Z285⟩,(R u121 Z1271 121),Z2359,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u76 Z548 76),Z4083,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u96 Z1539 96),Z2593,Z3508⟩,⟨⟨Z903,Z4148,Z903,Z903⟩,Z1811,Z2767,Z3762⟩,⟨(R u85 Z1069 85),(R Z2058 u100 100),(R u121 Z2938 121),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3914,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1078 21),(R u57 Z2074 57),(R u121 Z2943 121)⟩,⟨⟨(R Z294 u69 69),Z4007,(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z1310 u58 58),Z2375,Z3258⟩,⟨⟨Z564,Z4088,Z564,Z564⟩,Z1545,(R Z2618 u59 59),Z3517⟩,⟨⟨Z924,Z4153,Z924,Z924⟩,Z1822,Z2776,Z3776⟩⟩,⟨⟨⟨Z61,Z3953,Z61,Z61⟩,(R u21 Z1130 21),Z2188,(R u121 Z3039 121)⟩,⟨⟨(R Z401 u80 80),Z4024,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1352,Z2412,(R u96 Z3303 96)⟩,⟨⟨(R Z669 u69 69),(R Z4105 u100 100),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u96 Z1587 96),Z2653,Z3577⟩,⟨Z959,(R u101 (R Z1904 u69 69) 101),Z2815,Z3827⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3970 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1180,(R u44 Z2235 44),(R u57 Z3117 57)⟩,⟨⟨Z466,Z4041,Z466,Z466⟩,Z1396,Z2437,Z3328⟩,⟨⟨Z749,(R Z4121 u106 106),Z749,Z749⟩,Z1659,Z2675,Z3654⟩,⟨Z1000,Z1958,Z2882,Z3864⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3990,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u96 Z1226 96),Z2335,Z3203⟩,⟨⟨Z531,Z4058,Z531,Z531⟩,Z1507,(R Z2562 u58 58),Z3454⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4137,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R (R Z1760 u100 100) u106 106),(R u37 (R u21 Z2716 21) 37),Z3719⟩,⟨(R Z1037 u92 92),Z2023,(R u57 Z2927 57),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3940,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1085 21),(R u121 Z2102 121),(R u121 Z2974 121)⟩,⟨⟨Z308,Z4011,Z308,Z308⟩,(R Z1314 u58 58),Z2385,Z3262⟩,⟨⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),Z4093,(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108)⟩,Z1566,Z2630,Z3525⟩,⟨⟨Z929,Z4157,Z929,Z929⟩,(R u44 Z1833 44),Z2793,Z3783⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3957,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1142 21),(R Z2218 u108 108),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z406,Z4028,Z406,Z406⟩,(R Z1366 u59 59),Z2416,Z3307⟩,⟨⟨Z680,(R Z4109 u100 100),Z680,Z680⟩,Z1597,Z2657,Z3591⟩,⟨Z971,(R u37 Z1911 37),Z2839,Z3832⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3974,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1195,(R u37 Z2278 37),(R u121 Z3137 121)⟩,⟨⟨Z479,Z4045,Z479,Z479⟩,Z1447,Z2469,Z3337⟩,⟨⟨(R Z773 u80 80),Z4125,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u37 (R u1 Z1678 1) 37),Z2682,Z3661⟩,⟨Z1011,(R u101 Z1985 101),Z2897,Z3874⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z3994 u100 100),(R u76 Z184 76),(R u76 Z184 76)⟩,(R u57 Z1239 57),Z2343,Z3208⟩,⟨⟨(R u76 Z541 76),Z4062,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1520,(R Z2567 u58 58),Z3462⟩,⟨⟨Z883,Z4141,Z883,Z883⟩,Z1773,(R u101 (R u85 Z2742 85) 101),Z3733⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2030,(R u121 Z2931 121),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3944,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1105 85),(R u44 Z2130 44),(R u121 Z2981 121)⟩,⟨⟨(R Z349 u69 69),Z4015,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1332,Z2392,(R u96 Z3294 96)⟩,⟨⟨Z618,Z4097,Z618,Z618⟩,Z1572,Z2644,Z3564⟩,⟨⟨Z936,Z4161,Z936,Z936⟩,(R u101 Z1890 101),Z2802,Z3789⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3961,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1158 85),Z2222,(R (R Z3101 u92 92) u108 108)⟩,⟨⟨(R u65 Z437 65),Z4032,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1384,Z2421,Z3311⟩,⟨⟨Z703,(R Z4113 u100 100),Z703,Z703⟩,(R u96 Z1641 96),Z2661,Z3620⟩,⟨Z982,(R u101 Z1934 101),Z2853,Z3840⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3979,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1215,(R u101 Z2311 101),Z3155⟩,⟨⟨(R u76 Z497 76),Z4049,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u85 Z1478 85),(R (R Z2484 u80 80) u108 108),Z3372⟩,⟨⟨Z781,Z4129,Z781,Z781⟩,(R u101 (R u65 Z1704 65) 101),Z2691,Z3670⟩,⟨Z1015,(R u101 Z1995 101),Z2907,Z3878⟩⟩,⟨⟨⟨Z261,Z3998,Z261,Z261⟩,(R u57 Z1251 57),Z2349,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u76 Z545 76),(R Z4080 u100 100),(R u76 Z545 76),(R u76 Z545 76)⟩,Z1533,Z2590,Z3488⟩,⟨⟨Z898,Z4145,Z898,Z898⟩,Z1787,Z2764,Z3756⟩,⟨(R u85 Z1065 85),Z2051,(R u121 Z2935 121),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3949 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1109 85),Z2170,(R u121 Z3029 121)⟩,⟨⟨Z379,Z4020,Z379,Z379⟩,(R Z1337 u92 92),Z2401,(R u96 Z3299 96)⟩,⟨⟨Z647,Z4101,Z647,Z647⟩,(R u96 Z1583 96),Z2649,Z3570⟩,⟨⟨Z945,Z4165,Z945,Z945⟩,(R u101 Z1895 101),Z2811,Z3816⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3965,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1168 85),(R u44 Z2228 44),Z3105⟩,⟨⟨(R u65 Z446 65),Z4037,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1389 u92 92),Z2432,Z3322⟩,⟨⟨(R Z721 u80 80),(R Z4117 u106 106),(R Z721 u80 80),(R Z721 u80 80)⟩,(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2665,Z3644⟩,⟨Z989,(R u101 Z1939 101),Z2859,Z3859⟩⟩,⟨⟨⟨Z154,Z3983,Z154,Z154⟩,Z1221,(R u101 Z2322 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z512,(R Z4054 u106 106),Z512,Z512⟩,(R u85 Z1493 85),Z2511,Z3410⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4133,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1728,(R Z2698 u100 100),Z3712⟩,⟨Z1028,(R u101 Z1999 101),(R u57 Z2923 57),Z3882⟩⟩,⟨⟨⟨Z287,Z4002,Z287,Z287⟩,(R u121 Z1274 121),Z2365,(R Z3237 u59 59)⟩,⟨⟨Z554,Z4084,Z554,Z554⟩,(R u96 Z1540 96),Z2594,Z3509⟩,⟨⟨Z906,Z4149,Z906,Z906⟩,(R Z1813 u100 100),Z2768,Z3763⟩,⟨(R u85 Z1073 85),(R Z2060 u100 100),(R u121 Z2939 121),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3915,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1080 21),(R u57 Z2076 57),(R u121 Z2944 121)⟩,⟨⟨(R Z296 u69 69),Z4008,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1311 u58 58),(R Z2377 u106 106),Z3259⟩,⟨⟨(R u76 Z593 76),Z4089,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1551,(R Z2619 u59 59),Z3519⟩,⟨⟨Z925,Z4154,Z925,Z925⟩,(R u44 Z1823 44),Z2777,Z3778⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3954,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1131 21),(R Z2196 u59 59),(R u121 Z3040 121)⟩,⟨⟨(R Z403 u80 80),Z4025,(R Z403 u80 80),(R Z403 u80 80)⟩,(R Z1363 u59 59),Z2413,Z3304⟩,⟨⟨(R Z670 u69 69),(R Z4106 u100 100),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u96 Z1588 96),Z2654,Z3578⟩,⟨Z967,Z1905,Z2823,Z3828⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3971,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1182,(R u44 Z2237 44),(R u57 Z3118 57)⟩,⟨⟨Z469,Z4042,Z469,Z469⟩,Z1398,(R Z2459 u64 64),Z3330⟩,⟨⟨Z767,(R Z4122 u106 106),Z767,Z767⟩,(R u37 (R u1 Z1666 1) 37),Z2677,Z3656⟩,⟨Z1003,(R u37 Z1960 37),(R Z2884 u64 64),Z3866⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3991,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u96 Z1228 96),Z2339,Z3205⟩,⟨⟨Z532,Z4059,Z532,Z532⟩,Z1517,(R Z2563 u58 58),Z3456⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4138,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R (R Z1762 u100 100) u106 106),(R u37 (R u21 Z2719 21) 37),Z3721⟩,⟨(R Z1039 u92 92),Z2025,(R u57 Z2928 57),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3941,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1102,(R u121 Z2106 121),(R u121 Z2976 121)⟩,⟨⟨Z309,Z4012,Z309,Z309⟩,Z1319,Z2388,Z3263⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4094,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,Z1569,Z2639,Z3530⟩,⟨⟨Z930,Z4158,Z930,Z930⟩,Z1841,Z2795,Z3784⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3958,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1144 21),(R Z2219 u108 108),Z3089⟩,⟨⟨(R u1 Z408 1),Z4029,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1367 u59 59),Z2417,(R u96 Z3308 96)⟩,⟨⟨Z694,(R Z4110 u100 100),Z694,Z694⟩,Z1605,Z2658,Z3594⟩,⟨Z972,(R u37 Z1913 37),Z2841,Z3833⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3976,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1201,Z2299,(R u121 Z3138 121)⟩,⟨⟨(R u76 Z486 76),Z4046,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u21 Z1449 21),Z2475,Z3339⟩,⟨⟨(R Z774 u80 80),Z4126,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u101 (R u65 Z1692 65) 101),Z2684,Z3663⟩,⟨Z1012,(R u101 Z1986 101),Z2900,Z3875⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z3995 u106 106),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u57 Z1242 57),Z2345,Z3209⟩,⟨⟨(R u76 Z542 76),Z4063,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u96 Z1527 96),Z2580,Z3463⟩,⟨⟨Z894,Z4142,Z894,Z894⟩,Z1775,(R u101 (R u85 Z2745 85) 101),Z3735⟩,⟨(R u85 Z1060 85),Z2031,(R u121 Z2932 121),Z3901⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3945,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1106 85),(R u44 Z2132 44),(R u121 Z3026 121)⟩,⟨⟨(R Z352 u69 69),Z4016,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1333,Z2394,Z3296⟩,⟨⟨Z619,Z4098,Z619,Z619⟩,Z1573,Z2646,Z3566⟩,⟨⟨Z941,Z4162,Z941,Z941⟩,(R u101 Z1891 101),Z2803,Z3791⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3962,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1159 85),(R u44 Z2224 44),(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R u65 Z440 65),Z4033,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1385,Z2425,Z3317⟩,⟨⟨Z715,(R Z4114 u106 106),Z715,Z715⟩,(R u96 Z1647 96),Z2662,Z3632⟩,⟨Z983,(R u101 Z1935 101),Z2855,Z3841⟩⟩,⟨⟨⟨Z139,Z3980,Z139,Z139⟩,(R u96 Z1216 96),(R u101 Z2313 101),Z3158⟩,⟨⟨(R u76 Z499 76),Z4051,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u85 Z1481 85),(R (R Z2486 u80 80) u108 108),Z3392⟩,⟨⟨Z786,Z4130,Z786,Z786⟩,Z1724,(R Z2694 u100 100),Z3707⟩,⟨Z1021,(R u101 Z1996 101),Z2909,Z3879⟩⟩,⟨⟨⟨Z262,Z3999,Z262,Z262⟩,(R u121 Z1265 121),Z2351,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u76 Z546 76),(R Z4081 u106 106),(R u76 Z546 76),(R u76 Z546 76)⟩,(R u96 Z1537 96),Z2591,Z3495⟩,⟨⟨Z899,Z4146,Z899,Z899⟩,Z1808,Z2765,Z3758⟩,⟨(R u85 Z1066 85),Z2052,(R u121 Z2936 121),(R Z3906 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z3950 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1110 85),(R u44 Z2171 44),(R u121 Z3036 121)⟩,⟨⟨Z385,Z4021,Z385,Z385⟩,(R Z1338 u92 92),Z2402,(R u96 Z3300 96)⟩,⟨⟨Z648,Z4102,Z648,Z648⟩,(R u96 Z1584 96),Z2650,Z3572⟩,⟨⟨Z946,Z4166,Z946,Z946⟩,(R u101 Z1896 101),Z2812,Z3817⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3967,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1169 85),(R u44 Z2229 44),(R u57 Z3106 57)⟩,⟨⟨(R u65 Z450 65),(R Z4038 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1390 u92 92),Z2434,Z3323⟩,⟨⟨(R Z723 u80 80),(R Z4118 u106 106),(R Z723 u80 80),(R Z723 u80 80)⟩,(R u96 (R Z1656 u80 80) 96),Z2666,Z3645⟩,⟨Z990,(R u101 Z1940 101),Z2863,Z3860⟩⟩,⟨⟨⟨Z157,Z3984,Z157,Z157⟩,(R u96 Z1222 96),Z2325,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z524,Z4055,Z524,Z524⟩,Z1496,(R u121 Z2516 121),Z3427⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4134,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1729,(R Z2699 u100 100),Z3713⟩,⟨Z1031,(R u101 Z2000 101),(R u57 Z2924 57),Z3883⟩⟩,⟨⟨⟨Z288,Z4003,Z288,Z288⟩,(R u121 Z1277 121),Z2369,Z3246⟩,⟨⟨Z556,Z4085,Z556,Z556⟩,(R u96 Z1541 96),(R Z2615 u59 59),Z3510⟩,⟨⟨Z920,Z4150,Z920,Z920⟩,(R Z1814 u100 100),Z2769,Z3769⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2064,(R u121 Z2940 121),Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3916,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1081 21),(R u57 Z2080 57),(R u121 Z2945 121)⟩,⟨⟨(R Z298 u69 69),Z4009,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1312 u58 58),(R Z2380 u106 106),Z3260⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4090,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,Z1553,Z2626,Z3521⟩,⟨⟨Z926,Z4155,Z926,Z926⟩,Z1825,Z2790,Z3780⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3955,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1133 21),Z2214,(R u121 Z3041 121)⟩,⟨⟨(R Z404 u80 80),Z4026,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1364 u59 59),Z2414,(R u96 Z3305 96)⟩,⟨⟨Z671,(R Z4107 u100 100),Z671,Z671⟩,(R u96 Z1589 96),Z2655,Z3579⟩,⟨Z969,(R u37 Z1907 37),Z2824,Z3829⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3972,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1189,(R u44 Z2240 44),(R u57 Z3124 57)⟩,⟨⟨Z476,Z4043,Z476,Z476⟩,Z1403,Z2463,Z3331⟩,⟨⟨(R Z771 u80 80),(R Z4123 u106 106),(R Z771 u80 80),(R Z771 u80 80)⟩,(R u37 (R u1 Z1672 1) 37),Z2678,Z3658⟩,⟨Z1006,(R u37 Z1970 37),(R Z2885 u64 64),Z3868⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3992,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1231,Z2341,Z3206⟩,⟨⟨(R Z534 u12 12),Z4060,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1518,(R Z2565 u58 58),Z3458⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4139,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1765,(R u37 (R u21 Z2720 21) 37),Z3722⟩,⟨(R Z1040 u92 92),Z2028,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3942,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1103 85),(R u44 Z2119 44),(R u121 Z2977 121)⟩,⟨⟨Z333,Z4013,Z333,Z333⟩,Z1320,Z2389,Z3291⟩,⟨⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),Z4095,(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108)⟩,Z1570,Z2641,Z3545⟩,⟨⟨Z932,Z4159,Z932,Z932⟩,(R u37 (R Z1888 u5 5) 37),Z2796,Z3786⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3959,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1156 85),(R Z2220 u108 108),(R Z3099 u108 108)⟩,⟨⟨Z429,Z4030,Z429,Z429⟩,Z1378,Z2418,(R u96 Z3309 96)⟩,⟨⟨Z696,(R Z4111 u100 100),Z696,Z696⟩,(R u96 Z1634 96),Z2659,Z3595⟩,⟨Z979,(R u101 Z1932 101),Z2849,Z3835⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3977,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1206 u32 32),(R u101 Z2304 101),(R u121 Z3143 121)⟩,⟨⟨(R u76 Z488 76),Z4047,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1470,(R Z2482 u108 108),Z3341⟩,⟨⟨(R Z775 u80 80),Z4127,(R Z775 u80 80),(R Z775 u80 80)⟩,(R u101 (R u65 Z1698 65) 101),Z2686,Z3665⟩,⟨Z1013,(R u101 Z1987 101),Z2904,Z3876⟩⟩,⟨⟨⟨Z247,(R Z3996 u106 106),Z247,Z247⟩,(R u57 Z1245 57),Z2346,Z3210⟩,⟨⟨(R u76 Z543 76),Z4064,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u96 Z1529 96),Z2588,Z3465⟩,⟨⟨Z896,Z4143,Z896,Z896⟩,Z1782,(R u101 (R u85 Z2746 85) 101),Z3737⟩,⟨(R u85 Z1062 85),Z2045,(R u121 Z2933 121),Z3902⟩⟩⟩,⟨⟨⟨⟨Z35,Z3947,Z35,Z35⟩,(R u85 Z1107 85),Z2135,(R u121 Z3027 121)⟩,⟨⟨Z353,Z4017,Z353,Z353⟩,(R Z1335 u92 92),Z2398,(R u96 Z3297 96)⟩,⟨⟨Z621,Z4099,Z621,Z621⟩,(R u96 Z1580 96),Z2647,Z3568⟩,⟨⟨Z943,Z4163,Z943,Z943⟩,(R u101 Z1892 101),Z2804,Z3792⟩⟩,⟨⟨⟨Z88,Z3963,Z88,Z88⟩,(R u85 Z1166 85),(R u44 Z2225 44),(R (R Z3103 u92 92) u108 108)⟩,⟨⟨(R u65 Z441 65),Z4034,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1387,Z2426,Z3318⟩,⟨⟨(R Z718 u80 80),(R Z4115 u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2663,Z3635⟩,⟨Z985,(R u101 Z1936 101),Z2856,Z3854⟩⟩,⟨⟨⟨Z141,Z3981,Z141,Z141⟩,(R u96 Z1217 96),(R u101 Z2317 101),Z3178⟩,⟨⟨Z502,Z4052,Z502,Z502⟩,(R u85 Z1487 85),(R (R Z2487 u80 80) u108 108),Z3394⟩,⟨⟨Z792,Z4131,Z792,Z792⟩,Z1726,(R Z2696 u100 100),Z3708⟩,⟨Z1022,(R u101 Z1997 101),Z2910,Z3880⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4000,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1268 121),Z2358,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u76 Z547 76),(R Z4082 u106 106),(R u76 Z547 76),(R u76 Z547 76)⟩,(R u96 Z1538 96),Z2592,Z3500⟩,⟨⟨Z901,Z4147,Z901,Z901⟩,Z1809,Z2766,Z3759⟩,⟨(R u85 Z1068 85),Z2057,(R u121 Z2937 121),(R Z3907 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3951,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1111 85),(R u44 Z2175 44),(R u121 Z3037 121)⟩,⟨⟨Z398,(R Z4022 u100 100),Z398,Z398⟩,(R Z1340 u92 92),Z2409,Z3301⟩,⟨⟨Z656,(R (R Z4103 u100 100) u106 106),Z656,Z656⟩,(R u96 Z1585 96),Z2651,Z3574⟩,⟨⟨Z954,Z4167,Z954,Z954⟩,(R u101 Z1898 101),Z2813,Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3968,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1170 85),(R u44 Z2231 44),(R u57 Z3111 57)⟩,⟨⟨Z459,(R Z4039 u106 106),Z459,Z459⟩,(R Z1391 u92 92),Z2435,Z3325⟩,⟨⟨Z724,(R Z4119 u106 106),Z724,Z724⟩,(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2667,Z3652⟩,⟨Z991,(R u101 Z1941 101),(R Z2880 u64 64),Z3861⟩⟩,⟨⟨⟨Z160,Z3985,Z160,Z160⟩,(R u96 Z1223 96),Z2329,(R Z3183 u58 58)⟩,⟨⟨Z528,Z4056,Z528,Z528⟩,Z1500,Z2541,Z3451⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4135,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1732,Z2700,Z3715⟩,⟨Z1034,Z2011,(R u57 Z2925 57),Z3884⟩⟩,⟨⟨⟨Z289,Z4004,Z289,Z289⟩,Z1288,Z2370,Z3247⟩,⟨⟨Z557,Z4086,Z557,Z557⟩,(R u96 Z1542 96),(R Z2616 u59 59),Z3512⟩,⟨⟨Z921,Z4151,Z921,Z921⟩,Z1819,Z2770,Z3774⟩,⟨Z1076,(R u57 Z2067 57),(R u121 Z2941 121),Z3911⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
