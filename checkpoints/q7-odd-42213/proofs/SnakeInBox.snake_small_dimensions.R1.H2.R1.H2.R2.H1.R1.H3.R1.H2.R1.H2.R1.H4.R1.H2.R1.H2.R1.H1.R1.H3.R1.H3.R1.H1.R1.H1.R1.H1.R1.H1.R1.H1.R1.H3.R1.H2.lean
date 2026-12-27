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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3408231) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044928033423917192) (lf 14027448463) (lf 140203907735727)) (node (node (lf 918828892453707908) (lf 10940022812) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879686289) (lf 14967087323) (lf 16712130791)) (node (node (lf 14429642887) (lf 16912769148) (lf 14429642887) (lf 14429642887)) (lf 12685107355) (lf 6510338129) (lf 141304359002361)) (node (node (lf 1351717) (lf 17046683715) (lf 1351717) (lf 1351717)) (lf 1614019) (lf 66527500738633) (lf 3260715))) (node (node (node (lf 9463472261) (lf 3359091) (lf 9463472261) (lf 9463472261)) (lf 7315267629) (lf 132506252353741) (lf 141303419363565)) (node (node (lf 7674638247921714299016) (lf 139648446742556) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550856883) (lf 139103322218715) (lf 140754200477940)) (node (node (lf 17044376608787) (lf 138549740404776) (lf 17044376608787) (lf 17044376608787)) (lf 12685107357) (lf 8634112179769926238370) (lf 17249018097)) (node (node (lf 125906229436549) (lf 15772336214) (lf 125906229436549) (lf 125906229436549)) (lf 56630687948871) (lf 136905372803241) (lf 3506487))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (lf 7449485359) (lf 14832787653) (lf 1007667)) (node (node (lf 29139004465171) (lf 136350046027806) (lf 29139004465171) (lf 29139004465171)) (lf 1098981675319574676) (lf 69825498701911) (lf 9372081034554964132026)) (node (node (lf 103914386186389) (lf 12214362166) (lf 103914386186389) (lf 103914386186389)) (lf 34638307647519) (lf 9003074083391570215076) (lf 3383707)) (node (node (lf 96218610196615) (lf 131956697071716) (lf 96218610196615) (lf 96218610196615)) (lf 1794253) (lf 68727060930661) (lf 3162443))) (node (node (node (lf 11342520455) (lf 92368640737296) (lf 11342520455) (lf 11342520455)) (lf 16040452239) (lf 118211661586583) (lf 2056371)) (node (node (lf 1237015) (lf 14362632278) (lf 1237015) (lf 1237015)) (lf 135801968320663) (lf 123710025162959) (lf 9445872510601273245884)) (node (node (lf 999903581552459918) (lf 14362894422) (lf 999903581552459918) (lf 999903581552459918)) (lf 9371806279240076607646) (lf 9076870068535266164902) (lf 3522847)) (node (node (lf 31339370061861) (lf 17046683755) (lf 31339370061861) (lf 31339370061861)) (lf 14832771277) (lf 9298240007368015970476) (lf 3178845)))) (node (node (node (node (lf 1597573) (lf 3539303) (lf 1597573) (lf 1597573)) (lf 10994736881380318609442) (lf 16040845519) (lf 131407143362735)) (node (node (lf 43432789811215) (lf 10469531676) (lf 43432789811215) (lf 43432789811215)) (lf 132503030800529) (lf 16846151899) (lf 17114783959)) (node (node (lf 118208171532423) (lf 100066832859176) (lf 118208171532423) (lf 118208171532423)) (lf 12550824091) (lf 141302345490653) (lf 141304358969569)) (node (node (lf 55528894308389) (lf 15301640264) (lf 55528894308389) (lf 55528894308389)) (lf 1613893) (lf 66528037642281) (lf 3457327))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (lf 11879686309) (lf 1080987069898670284) (lf 132507057856721)) (node (node (lf 1204243) (lf 98966650126366) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 15101305037) (lf 2056315)) (node (node (lf 102814874558611) (lf 13087703092) (lf 102814874558611) (lf 102814874558611)) (lf 12685058205) (lf 13134568226422340206628) (lf 3162371)) (node (node (lf 8412526037914533249156) (lf 139652339056726) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 127007486173319) (lf 1117024664621465768) (lf 3522875))) (node (node (node (lf 13355835527) (lf 3539325) (lf 13355835527) (lf 13355835527)) (lf 4228243471) (lf 134155184259268) (lf 1666398938913718322)) (node (node (lf 1220755) (lf 11275624488) (lf 1220755) (lf 1220755)) (lf 1499191) (lf 69825364451415) (lf 1711436586065690684)) (node (node (lf 990878240020267148) (lf 123157516910646) (lf 990878240020267148) (lf 990878240020267148)) (lf 11732696719070832476190) (lf 13208364209916567371846) (lf 3440913)) (node (node (lf 127004935774343) (lf 15435915366) (lf 127004935774343) (lf 127004935774343)) (lf 1925327) (lf 68726792429645) (lf 3342667))) (node (node (node (lf 756683911430455428) (lf 13087408144) (lf 756683911430455428) (lf 756683911430455428)) (lf 62125695688745) (lf 999917328870719638) (lf 9224480056518695862450)) (node (node (lf 30238650327047) (lf 15302156388) (lf 30238650327047) (lf 30238650327047)) (lf 1107986125593821334) (lf 123710025097375) (lf 1720444884832075870)) (node (node (lf 53328528793617) (lf 15302418532) (lf 53328528793617) (lf 53328528793617)) (lf 17248526513) (lf 66527500755045) (lf 3227941)) (node (node (lf 89464347826474012186542088) (lf 139654083887216) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 13758931085) (lf 62129856897103) (lf 3408225)))) (node (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (lf 1532079) (lf 62127843434569) (lf 9372022478413690945710)) (node (node (lf 113810124955783) (lf 123155772080156) (lf 113810124955783) (lf 113810124955783)) (lf 3691421747) (lf 1810525) (lf 16577650871)) (node (node (lf 10134659209) (lf 117659019165736) (lf 10134659209) (lf 10134659209)) (lf 33539064504349) (lf 123709958095056) (lf 17249067233)) (node (node (lf 88255274378863047984037892) (lf 16107044936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 15369609413) (lf 136904835916005) (lf 3424565))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (lf 11611185293) (lf 5839151123) (lf 9445818464107210014928)) (node (node (lf 10403094675) (lf 10603790366) (lf 10403094675) (lf 10403094675)) (lf 11363446580124630417428) (lf 123709890863261) (lf 8523833435)) (node (node (lf 981886983952621714) (lf 125356405981236) (lf 981886983952621714) (lf 981886983952621714)) (lf 16980091037) (lf 130307766132933) (lf 3260675)) (node (node (lf 56628003282983) (lf 15772418144) (lf 56628003282983) (lf 56628003282983)) (lf 44535120453701) (lf 909419) (lf 3227973))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 1098999269451923604) (lf 2007251)) (node (node (lf 12147990677) (lf 12215148598) (lf 12147990677) (lf 12147990677)) (lf 11437233557518980268054) (lf 52232641437727) (lf 141304224522429)) (node (node (lf 17044242358287) (lf 15772074038) (lf 17044242358287) (lf 17044242358287)) (lf 12819292335) (lf 13208364209916567142438) (lf 3375389)) (node (node (lf 6715398561535624495238) (lf 138553901154406) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1679437) (lf 132507057823949) (lf 3359063))) (node (node (node (lf 42333143965709) (lf 125353990062096) (lf 42333143965709) (lf 42333143965709)) (lf 62125695639569) (lf 9076798001593970114710) (lf 16712114357)) (node (node (lf 10256777031044682629126) (lf 1925155) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 66524279136309) (lf 140202699579599) (lf 14093884496544365527102)) (node (node (lf 303139) (lf 1597547) (lf 303139) (lf 303139)) (lf 140750240579760) (lf 62129454243913) (lf 3375401)) (node (lf 97318121824393) (lf 1695823) (lf 69826438291535) (lf 3228003)))) (node (node (node (node (lf 1409359877) (lf 3441009) (lf 1409359877) (lf 1409359877)) (lf 1053944579064430754) (lf 62127843385361) (lf 13577312605488510992432)) (node (node (lf 82209907429036952849072136) (lf 15771861020) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3691405331) (lf 68725987057693) (lf 141303956300009)) (node (node (lf 10067542152) (lf 11275165736) (lf 10067542152) (lf 10067542152)) (lf 68723570810925) (lf 1859683) (lf 141304224686305)) (node (node (lf 99517145063557) (lf 123159664394326) (lf 99517145063557) (lf 99517145063557)) (lf 1630279) (lf 136904835915945) (lf 3359031))) (node (node (node (lf 4764917767) (lf 3187075) (lf 4764917767) (lf 4764917767)) (lf 8707709976289488437388) (lf 1794259) (lf 9445818464106941382832)) (node (node (lf 12013723795) (lf 126454441230366) (lf 12013723795) (lf 12013723795)) (lf 103915996881045) (lf 16980353181) (lf 16980599003)) (node (node (lf 51129237069845) (lf 131953475846196) (lf 51129237069845) (lf 51129237069845)) (lf 1564735) (lf 9003074085041039229124) (lf 3416479)) (node (node (lf 56628540203047) (lf 139653010145376) (lf 56628540203047) (lf 56628540203047)) (lf 99135754491495030974873608) (lf 1958123) (lf 3424585))) (node (node (node (lf 40134925950981) (lf 85771570872336) (lf 40134925950981) (lf 40134925950981)) (lf 11745419407) (lf 6376054855) (lf 2023635)) (node (node (lf 1482901) (lf 1597603) (lf 1482901) (lf 1482901)) (lf 105015642841239) (lf 105785658228184424664121374) (lf 9445872513900345131196)) (node (node (lf 122606218043535) (lf 139650191573046) (lf 122606218043535) (lf 122606218043535)) (lf 17114325167) (lf 9076870068535266394310) (lf 3359007)) (node (node (lf 1384489) (lf 16643981419) (lf 1384489) (lf 1384489)) (lf 7315497029) (lf 132507057627309) (lf 3490135))) (node (node (node (lf 112711552868493) (lf 138548129792016) (lf 112711552868493) (lf 112711552868493)) (lf 11879702673) (lf 8120967241) (lf 2007269)) (node (node (lf 10671546503) (lf 16107462768) (lf 10671546503) (lf 10671546503)) (lf 4228358203) (lf 9371954918371161129118) (lf 9445881521099733975230)) (node (node (lf 1351843) (lf 16643981379) (lf 1351843) (lf 1351843)) (lf 565315) (lf 57731273269289) (lf 3522857)) (node (lf 128104447385737) (lf 100949364644900102929432590) (lf 140203907735783) (lf 3424613))))) (node (node (node (node (node (lf 1106053) (lf 3424615) (lf 1106053) (lf 1106053)) (lf 1044931881915957384) (lf 14966972615) (lf 132507191861423)) (node (node (lf 1171471) (lf 92369446043676) (lf 1171471) (lf 1171471)) (lf 16174686381) (lf 16846135515) (lf 16712130775)) (node (node (lf 14429905047) (lf 17046683683) (lf 14429905047) (lf 14429905047)) (lf 16845873339) (lf 6510321745) (lf 141304359002353)) (node (node (lf 29140078370853) (lf 17047249022) (lf 29140078370853) (lf 29140078370853)) (lf 1630403) (lf 66527500738601) (lf 3309867))) (node (node (node (lf 10000343173) (lf 3391859) (lf 10000343173) (lf 10000343173)) (lf 4094009381) (lf 123709085556881) (lf 132507192107217)) (node (node (lf 936845489248256140) (lf 10603487262) (lf 936845489248256140) (lf 936845489248256140)) (lf 12282388627) (lf 123709890977949) (lf 136905708437736)) (node (node (lf 32437673631771) (lf 139649252048936) (lf 32437673631771) (lf 32437673631771)) (lf 16980091067) (lf 1876069) (lf 17249018081)) (node (node (lf 6641602578041397330052) (lf 131955757547606) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 56630687883271) (lf 1117024664621465828) (lf 3522871))) (node (node (node (lf 13355786375) (lf 3441021) (lf 13355786375) (lf 13355786375)) (lf 4228243495) (lf 14161584277) (lf 811091)) (node (node (lf 29139004465157) (lf 138549069316126) (lf 29139004465157) (lf 29139004465157)) (lf 1098977826827436180) (lf 53332690001951) (lf 2072701)) (node (node (lf 103914386186381) (lf 13087719478) (lf 103914386186381) (lf 103914386186381)) (lf 69823216672815) (lf 9003074085041038983332) (lf 3522823)) (node (node (lf 127005338443943) (lf 136354743648356) (lf 127005338443943) (lf 127005338443943)) (lf 1925325) (lf 62129722662957) (lf 3195211))) (node (node (node (lf 9731907717) (lf 98965710602256) (lf 9731907717) (lf 9731907717)) (lf 8781505959783715618958) (lf 135804653068487) (lf 1859795)) (node (node (lf 30238650327059) (lf 15033172003) (lf 30238650327059) (lf 30238650327059)) (lf 855784546461073558) (lf 140202833862871) (lf 2089087)) (node (node (lf 999903581552427150) (lf 15033172035) (lf 999903581552427150) (lf 999903581552427150)) (lf 12819341489) (lf 9076870067985174806694) (lf 3211553)) (node (node (lf 57728186064937) (lf 17047576702) (lf 57728186064937) (lf 57728186064937)) (lf 15906513101) (lf 9298226494919463764140) (lf 3211615)))) (node (node (node (node (lf 1204359) (lf 3178861) (lf 1204359) (lf 1204359)) (lf 1433773) (lf 14966972559) (lf 140203773255855)) (node (node (lf 96216999387271) (lf 13087506460) (lf 96216999387271) (lf 96216999387271)) (lf 16174686353) (lf 14967070875) (lf 17114783927)) (node (node (lf 118209782210711) (lf 11274838056) (lf 118209782210711) (lf 118209782210711)) (lf 16845856923) (lf 141302345490641) (lf 17249067257)) (node (node (lf 55528088969221) (lf 15435874376) (lf 55528088969221) (lf 55528088969221)) (lf 55530505183301) (lf 62129453998121) (lf 3178801))) (node (node (node (lf 13221601413) (lf 3375481) (lf 13221601413) (lf 13221601413)) (lf 12685025453) (lf 1080978823360118928) (lf 132507057660081)) (node (node (lf 1543675923) (lf 100066161770526) (lf 1543675923) (lf 1543675923)) (lf 33538661834789) (lf 16980386013) (lf 8523849851)) (node (node (lf 981871590655615122) (lf 12080185396) (lf 981871590655615122) (lf 981871590655615122)) (lf 16980091061) (lf 13134550210374361710628) (lf 3187075)) (node (node (lf 8412526040113556504708) (lf 125359358771296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 127008023044231) (lf 1117024664621449384) (lf 3277119))) (node (node (node (lf 11208417415) (lf 3359103) (lf 11208417415) (lf 11208417415)) (lf 7449600047) (lf 120960373522580) (lf 2023669)) (node (node (lf 10537312403) (lf 12080021539) (lf 10537312403) (lf 10537312403)) (lf 34638441930791) (lf 52232909938719) (lf 1711436586065559612)) (node (node (lf 990895282651873428) (lf 125356540198966) (lf 990895282651873428) (lf 990895282651873428)) (lf 12819325111) (lf 13208364209916567371814) (lf 3522833)) (node (node (lf 127005875364007) (lf 15772467302) (lf 127005875364007) (lf 127005875364007)) (lf 1794243) (lf 68726792429613) (lf 3457357))) (node (node (node (lf 1155085) (lf 9664266256) (lf 1155085) (lf 1155085)) (lf 62125695688721) (lf 1108007568553951382) (lf 16980582645)) (node (node (lf 47830836371463) (lf 15435874339) (lf 47830836371463) (lf 47830836371463)) (lf 1107989974220062870) (lf 140202833862815) (lf 1720444884832075838)) (node (node (lf 53328528777233) (lf 15435874371) (lf 53328528777233) (lf 53328528777233)) (lf 12752224432) (lf 57731273498697) (lf 3309861)) (node (node (lf 89464347826477860678582280) (lf 138555109113976) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 15906611405) (lf 62129856897071) (lf 3490145)))) (node (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (lf 1925295) (lf 62128917192781) (lf 1974385)) (node (node (lf 927828394321764486) (lf 125354795368476) (lf 927828394321764486) (lf 927828394321764486)) (lf 3959857203) (lf 68725987057755) (lf 2039929)) (node (node (lf 10067542152) (lf 123156577386536) (lf 10067542152) (lf 10067542152)) (lf 68723570860085) (lf 140752589668572) (lf 141304224751857)) (node (node (lf 99517413531813) (lf 16643981384) (lf 99517413531813) (lf 99517413531813)) (lf 13758931077) (lf 128108608659625) (lf 3473717))) (node (node (node (lf 1105927) (lf 3473785) (lf 1105927) (lf 1105927)) (lf 15906218149) (lf 6107586579) (lf 9445818464107210014896)) (node (node (lf 12013707411) (lf 117658348077086) (lf 12013707411) (lf 12013707411)) (lf 11363464594523139899412) (lf 139103322218653) (lf 8523833403)) (node (node (lf 1286173) (lf 126455917625396) (lf 1286173) (lf 1286173)) (lf 139100905971885) (lf 130307766132901) (lf 3293443)) (node (node (lf 30239321546759) (lf 131956428636256) (lf 30239321546759) (lf 30239321546759)) (lf 4899528773) (lf 876643) (lf 3293509))) (node (node (node (lf 22541129293831) (lf 3473791) (lf 22541129293831) (lf 22541129293831)) (lf 11879702671) (lf 134155184144532) (lf 2007219)) (node (node (lf 1286293) (lf 548899) (lf 1286293) (lf 1286293)) (lf 11437260579666835849238) (lf 69825364418591) (lf 139104664395965)) (node (node (lf 86441664369572614550798358) (lf 131953610063926) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12819292319) (lf 131407277777063) (lf 3440925)) (node (node (lf 8486322024707362447522) (lf 139653412798566) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 6241787981) (lf 132507057823917) (lf 3408215))) (node (node (node (lf 95117487743109) (lf 15771762704) (lf 95117487743109) (lf 95117487743109)) (lf 11216124826914795126800) (lf 6510272585) (lf 16980549861)) (node (node (lf 10671546515) (lf 1335403) (lf 10671546515) (lf 10671546515)) (lf 66524279136297) (lf 122609976598687) (lf 140204578824383)) (node (node (lf 319523) (lf 1925315) (lf 319523) (lf 319523)) (lf 17181425840) (lf 62129454243881) (lf 3408169)) (node (lf 128104984289447) (lf 6376005711) (lf 69826438291503) (lf 3309923)))) (node (node (node (node (lf 4630585349) (lf 3457393) (lf 4630585349) (lf 4630585349)) (lf 1417261) (lf 62128917192721) (lf 111225344864161882050265136)) (node (node (lf 82209907429036952849055752) (lf 131951865233436) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12282405043) (lf 68725718491165) (lf 141303956283625)) (node (node (lf 1228936) (lf 15771959336) (lf 1228936) (lf 1228936)) (lf 68723570810909) (lf 6913040483) (lf 17249050865)) (node (node (lf 125906229469349) (lf 125358687682646) (lf 125906229469349) (lf 125906229469349)) (lf 56630151028807) (lf 136905372803301) (lf 3408183))) (node (node (node (lf 79187223900077411688054791) (lf 3219847) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1433647) (lf 1728659) (lf 9445818463007429755056)) (node (node (lf 14161207443) (lf 10604077086) (lf 14161207443) (lf 14161207443)) (lf 134702859460773) (lf 9298167940976811278492) (lf 16980598971)) (node (node (lf 85837127663781805736280084) (lf 136351522422836) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 34638576148511) (lf 9003074085041039229092) (lf 3449251)) (node (node (lf 56628540137479) (lf 126459138850916) (lf 56628540137479) (lf 56628540137479)) (lf 12175328519692063703106) (lf 1925347) (lf 3457353))) (node (node (node (lf 40134926016521) (lf 86871082516496) (lf 40134926016521) (lf 40134926016521)) (lf 16040452263) (lf 52232641470487) (lf 2023603)) (node (node (lf 10537312389) (lf 589859) (lf 10537312389) (lf 10537312389)) (lf 105015642742935) (lf 123710025195735) (lf 9445872513900345000124)) (node (node (lf 122608365592727) (lf 589891) (lf 122608365592727) (lf 122608365592727)) (lf 17114325151) (lf 9076870068535266394278) (lf 3440927)) (node (node (lf 26940786663461) (lf 16644923512) (lf 26940786663461) (lf 26940786663461)) (lf 7315628109) (lf 139104127590605) (lf 3539287))) (node (node (node (lf 95118293049477) (lf 139647641436176) (lf 95118293049477) (lf 95118293049477)) (lf 16174686383) (lf 1794139) (lf 16443547829)) (node (node (lf 12282224791) (lf 16643981347) (lf 12282224791) (lf 12282224791)) (lf 94905178124558541550665754) (lf 9371950412022486253726) (lf 9445881521099197104318)) (node (node (lf 1368227) (lf 16644595832) (lf 1368227) (lf 1368227)) (lf 581699) (lf 66528037642341) (lf 3162411)) (node (lf 128104984289417) (lf 14027448519) (lf 132507192058063) (lf 3457381))))) (node (node (node (node (node (lf 1204357) (lf 3457383) (lf 1204357) (lf 1204357)) (lf 1044931881915941000) (lf 16040714439) (lf 140203773452495)) (node (node (lf 17043571204103) (lf 98966515908636) (lf 17043571204103) (lf 17043571204103)) (lf 11879653521) (lf 14832853147) (lf 16712130743)) (node (node (lf 118208171532435) (lf 17046986878) (lf 118208171532435) (lf 118208171532435)) (lf 12819325083) (lf 12986944728738600452128) (lf 141304359002337)) (node (node (lf 55528357437477) (lf 14362001480) (lf 55528357437477) (lf 55528357437477)) (lf 1728707) (lf 57731139051561) (lf 3326251))) (node (node (node (lf 11074084997) (lf 3473779) (lf 11074084997) (lf 11074084997)) (lf 7315234853) (lf 132505178579089) (lf 132507192074417)) (node (node (lf 936845489248256136) (lf 10940039198) (lf 936845489248256136) (lf 936845489248256136)) (lf 12550824083) (lf 16980353243) (lf 140754200477928)) (node (node (lf 50029859676187) (lf 100067638165556) (lf 50029859676187) (lf 50029859676187)) (lf 139100906021045) (lf 59930162274341) (lf 17248952545)) (node (node (lf 8412526040113757855906) (lf 136353804124246) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 127008023109831) (lf 1080992019110461608) (lf 3391803))) (node (node (node (lf 10134610055) (lf 3473789) (lf 10134610055) (lf 10134610055)) (lf 3154436111) (lf 16443482309) (lf 811059)) (node (node (lf 10537312403) (lf 139648580960286) (lf 10537312403) (lf 10537312403)) (lf 9002857884217955877012) (lf 69825498701903) (lf 68726792364093)) (node (node (lf 121508719730837) (lf 12214403126) (lf 121508719730837) (lf 121508719730837)) (lf 69823216672799) (lf 1892455) (lf 3178761)) (node (node (lf 100616656707719) (lf 138553766936676) (lf 100616656707719) (lf 100616656707719)) (lf 1695939) (lf 68727060930637) (lf 3244363))) (node (node (node (lf 11342520453) (lf 100065222246416) (lf 11342520453) (lf 11342520453)) (lf 1450033) (lf 122609976533143) (lf 1859763)) (node (node (lf 47830836371475) (lf 15033720928) (lf 47830836371475) (lf 47830836371475)) (lf 1107989974220161190) (lf 123710025162911) (lf 69827243663455)) (node (node (lf 18144022470673) (lf 15033983072) (lf 18144022470673) (lf 18144022470673)) (lf 17248542909) (lf 1908841) (lf 3178789)) (node (node (lf 89464347826477860678582308) (lf 136355548954736) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 14832738501) (lf 1957999) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 1335431) (lf 1335431)) (lf 1532077) (lf 16040714383) (lf 8855513644349823500462)) (node (node (lf 96217938927759) (lf 10469572636) (lf 96217938927759) (lf 96217938927759)) (lf 8855234388183685070992) (lf 14698569883) (lf 16577781975)) (node (node (lf 118209782145159) (lf 13087604776) (lf 118209782145159) (lf 118209782145159)) (lf 9224227824150620029082) (lf 141302345474257) (lf 141304358904033)) (node (node (lf 55528894341157) (lf 876616) (lf 55528894341157) (lf 55528894341157)) (lf 55530236715013) (lf 66527500509225) (lf 3375413))) (node (node (node (lf 11074183301) (lf 3408249) (lf 11074183301) (lf 11074183301)) (lf 15906250925) (lf 1728595) (lf 141303419314353)) (node (node (lf 82814444134824463330082835) (lf 10603749406) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11363464596172608782372) (lf 15101304989) (lf 8389615707)) (node (node (lf 981886983952629915) (lf 117659824472116) (lf 981886983952629915) (lf 981886983952629915)) (lf 12684992669) (lf 13134568226422339960868) (lf 3227907)) (node (node (lf 1368103) (lf 126458870415456) (lf 1368103) (lf 1368103)) (lf 963883583311200390) (lf 1925227) (lf 3547567))) (node (node (node (lf 13355901063) (lf 3383707) (lf 13355901063) (lf 13355901063)) (lf 91277957943850287122137102) (lf 134155184259220) (lf 2056437)) (node (node (lf 12147925139) (lf 12080930868) (lf 12147925139) (lf 12147925139)) (lf 11437260579666835947558) (lf 69825364451359) (lf 14020088513050138345532)) (node (node (lf 990895282651824268) (lf 126456051843126) (lf 990895282651824268) (lf 990895282651824268)) (lf 12819325087) (lf 108202919607636519910162470) (lf 3490067)) (node (node (lf 127005338427527) (lf 131956831289446) (lf 127005338427527) (lf 127005338427527)) (lf 1925339) (lf 110016382146554406048989228) (lf 3457359))) (node (node (node (lf 15944059559941) (lf 117657408552976) (lf 15944059559941) (lf 15944059559941)) (lf 26941055115281) (lf 1108003719927611542) (lf 16712114405)) (node (node (lf 47832447049751) (lf 15436374118) (lf 47832447049751) (lf 47832447049751)) (lf 9076653868811560468630) (lf 140202699612375) (lf 1720444884831944766)) (node (node (lf 1297054836638056464) (lf 15436636262) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 140750240579760) (lf 57731273498665) (lf 3211559)) (node (node (lf 89464347826477860678565896) (lf 139654620758136) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 14832738445) (lf 69826572574799) (lf 3514795)))) (node (node (node (node (lf 873787397950718084) (lf 3375473) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532067) (lf 62128917192777) (lf 62129856946281)) (node (node (lf 927837191354310790) (lf 126454307012636) (lf 927837191354310790) (lf 927837191354310790)) (lf 3557187603) (lf 68725718605853) (lf 8121032761)) (node (node (lf 10067542152) (lf 125355600674856) (lf 10067542152) (lf 10067542152)) (lf 68723570860061) (lf 140752589668560) (lf 141304224751841)) (node (node (lf 95119098552453) (lf 16912449608) (lf 95119098552453) (lf 95119098552453)) (lf 15369543813) (lf 136905372803303) (lf 3506485))) (node (node (node (lf 4764803079) (lf 3506553) (lf 4764803079) (lf 4764803079)) (lf 12684992653) (lf 12470404365078690807826) (lf 8892402629997261095088)) (node (node (lf 14161191059) (lf 123155906297886) (lf 14161191059) (lf 14161191059)) (lf 11363464596172608667668) (lf 16980353229) (lf 8255135803)) (node (node (lf 51129505521691) (lf 12080472116) (lf 51129505521691) (lf 51129505521691)) (lf 139100905971869) (lf 128108474179749) (lf 3326211)) (node (node (lf 56628540153895) (lf 136354475212896) (lf 56628540153895) (lf 56628540153895)) (lf 40136939708425) (lf 1007723) (lf 3375433))) (node (node (node (lf 40134925950983) (lf 3506559) (lf 40134925950983) (lf 40134925950983)) (lf 16040468655) (lf 1761367) (lf 2056439)) (node (node (lf 12147925125) (lf 1597475) (lf 12147925125) (lf 12147925125)) (lf 11437260579116744491030) (lf 69825364353055) (lf 139104127525053)) (node (node (lf 86441664369572614550765582) (lf 136351656640566) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 17114325175) (lf 128108608413863) (lf 3490077)) (node (node (lf 8486285992611741450374) (lf 16107044971) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7315529805) (lf 139104396091597) (lf 3424599))) (node (node (node (lf 112709673787525) (lf 131951059927056) (lf 112709673787525) (lf 112709673787525)) (lf 11879702697) (lf 8120967255) (lf 2072821)) (node (node (lf 12282159251) (lf 1925283) (lf 12282159251) (lf 12282159251)) (lf 66524279119913) (lf 140202699579551) (lf 9445881521099734106334)) (node (node (lf 417827) (lf 16107044931) (lf 417827) (lf 417827)) (lf 17181409456) (lf 66527500755017) (lf 3424553)) (node (lf 97318121808009) (lf 7449731143) (lf 110620845065368920025317422) (lf 3375461)))) (node (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (lf 3288703013) (lf 132506252353743) (lf 13577312605488242360368)) (node (node (lf 792713258540826760) (lf 136349911810076) (lf 792713258540826760) (lf 792713258540826760)) (lf 12550840499) (lf 12839366271999406604316) (lf 1153058410315284712)) (node (node (lf 1212552) (lf 131952670539816) (lf 1212552) (lf 1212552)) (lf 68723570745373) (lf 106993846205060452603936802) (lf 17249050849)) (node (node (lf 125905424130181) (lf 126458199326806) (lf 125905424130181) (lf 125905424130181)) (lf 56630687899719) (lf 132506789388457) (lf 3424567))) (node (node (node (lf 9597689991) (lf 3375485) (lf 9597689991) (lf 9597689991)) (lf 3288719399) (lf 14698602707) (lf 1007715)) (node (node (lf 7748434236364146507923) (lf 15771877406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 846776247694688404) (lf 1826911) (lf 17114816731)) (node (node (lf 85837127663781805736280076) (lf 138550545711156) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 69823216705591) (lf 8707908163813707907236) (lf 3514795)) (node (node (lf 88859811084653856798556166) (lf 15301697636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1695949) (lf 2056427) (lf 3490121))) (node (node (node (lf 9740205138888510980100) (lf 9663963152) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12819226767) (lf 52232641372183) (lf 2056419)) (node (node (lf 12147990677) (lf 1335368) (lf 12147990677) (lf 12147990677)) (lf 135802505322663) (lf 140202833862875) (lf 9445872513899808129212)) (node (node (lf 855771350710796430) (lf 1597512) (lf 855771350710796430) (lf 855771350710796430)) (lf 140200551866551) (lf 8781695141208057757862) (lf 3473695)) (node (node (lf 31338833174565) (lf 16912449643) (lf 31338833174565) (lf 31338833174565)) (lf 100344827939109294114897932) (lf 139104127590573) (lf 3359067))) (node (node (node (lf 112710479093893) (lf 86871887822876) (lf 112710479093893) (lf 112710479093893)) (lf 11879686313) (lf 6376104027) (lf 2007221)) (node (node (lf 14429708439) (lf 16644333688) (lf 14429708439) (lf 14429708439)) (lf 12819341499) (lf 1843297) (lf 9445881518900173848766)) (node (node (lf 1466531) (lf 16912449603) (lf 1466531) (lf 1466531)) (lf 680003) (lf 62129454227529) (lf 3195179)) (node (lf 792726454291169416) (lf 14966989007) (lf 132507192058031) (lf 3539301))))) (node (node (node (node (node (lf 1335429) (lf 3506535) (lf 1335429) (lf 1335429)) (lf 385059) (lf 13893165199) (lf 140203773452463)) (node (node (lf 25840603766799) (lf 100066027552796) (lf 25840603766799) (lf 25840603766799)) (lf 16174686377) (lf 14967070931) (lf 17114783975)) (node (node (lf 118209782145171) (lf 98967321215016) (lf 118209782145171) (lf 118209782145171)) (lf 16845889723) (lf 123710025212113) (lf 17249067261)) (node (node (lf 29139809902597) (lf 15033172040) (lf 29139809902597) (lf 29139809902597)) (lf 1859779) (lf 66528037642313) (lf 3440943))) (node (node (node (lf 13221568645) (lf 3539315) (lf 13221568645) (lf 13221568645)) (lf 7315365933) (lf 132506252353681) (lf 132507191877809)) (node (node (lf 936845489248239752) (lf 92369580261406) (lf 936845489248239752) (lf 936845489248239752)) (lf 6863008549520194945170) (lf 14832853149) (lf 140754200461544)) (node (node (lf 87421711769747) (lf 12080144436) (lf 87421711769747) (lf 87421711769747)) (lf 12685058221) (lf 13134568226422340206660) (lf 9482770506747171700960)) (node (node (lf 8412490009117514285188) (lf 138552827412566) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 118211393151111) (lf 1117020816129425576) (lf 3440955))) (node (node (node (lf 11208351879) (lf 3506557) (lf 11208351879) (lf 11208351879)) (lf 7449468967) (lf 14832672917) (lf 679987)) (node (node (lf 12147925139) (lf 11274616867) (lf 12147925139) (lf 12147925139)) (lf 1098981675319459988) (lf 69825498701855) (lf 1711436586065690716)) (node (node (lf 846763051944411276) (lf 117659958689846) (lf 846763051944411276) (lf 846763051944411276)) (lf 69823216607263) (lf 61029808365607) (lf 3375377)) (node (node (lf 127005875314855) (lf 139653278580836) (lf 127005875314855) (lf 127005875314855)) (lf 1794255) (lf 68727060930605) (lf 3293515))) (node (node (node (lf 11342585993) (lf 9664225296) (lf 11342585993) (lf 11342585993)) (lf 26941189333009) (lf 1108007568553951430) (lf 1728691)) (node (node (lf 47832446984211) (lf 15301640227) (lf 47832446984211) (lf 47832446984211)) (lf 1107989974220161174) (lf 140202833862863) (lf 69826438225983)) (node (node (lf 53328528793629) (lf 15301640259) (lf 53328528793629) (lf 53328528793629)) (lf 17248542897) (lf 62129454243941) (lf 3195173)) (node (node (lf 89464347790445215167578120) (lf 138554572243056) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 15906480325) (lf 69826572574823) (lf 3375457)))) (node (node (node (node (lf 1597575) (lf 3211631) (lf 1597575) (lf 1597575)) (lf 1925293) (lf 1712209) (lf 9372026984762365821102)) (node (node (lf 113811198713999) (lf 117658213859356) (lf 113811198713999) (lf 113811198713999)) (lf 1466419) (lf 9224371956933029675162) (lf 16577781943)) (node (node (lf 7896026205551422750854) (lf 11274879016) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1548349) (lf 1153045214564942032) (lf 17249067249)) (node (node (lf 55528894275589) (lf 1925192) (lf 55528894275589) (lf 55528894275589)) (lf 11953832472922519257092) (lf 132506789404901) (lf 3391797))) (node (node (node (lf 13221666949) (lf 3424633) (lf 13221666949) (lf 13221666949)) (lf 12684992677) (lf 6107619411) (lf 132506789224625)) (node (node (lf 10134659219) (lf 13087522846) (lf 10134659219) (lf 10134659219)) (lf 11363464596172608782356) (lf 139103322218701) (lf 8389615675)) (node (node (lf 981886983818403986) (lf 123157382692916) (lf 981886983818403986) (lf 981886983818403986)) (lf 16980091053) (lf 125909316706469) (lf 3252619)) (node (node (lf 30239724216359) (lf 15033262176) (lf 30239724216359) (lf 30239724216359)) (lf 1035941177349128326) (lf 893035) (lf 3178821))) (node (node (node (lf 13356032135) (lf 3408255) (lf 13356032135) (lf 13356032135)) (lf 11879702695) (lf 134154513055892) (lf 2007267)) (node (node (lf 10537312389) (lf 12214255651) (lf 10537312389) (lf 10537312389)) (lf 11437260579666835947542) (lf 69825364418639) (lf 1711436585126035516)) (node (node (lf 1302559) (lf 12214689846) (lf 1302559) (lf 1302559)) (lf 17114325179) (lf 13208337187768711561254) (lf 3277079)) (node (node (lf 127005875298439) (lf 136354877866086) (lf 127005875298439) (lf 127005875298439)) (lf 1053962173398220994) (lf 139104396091621) (lf 3227987))) (node (node (node (lf 24740957921293) (lf 123154966773776) (lf 24740957921293) (lf 24740957921293)) (lf 62125695672361) (lf 1108007568553853078) (lf 2040053)) (node (node (lf 47832446984199) (lf 876579) (lf 47832446984199) (lf 47832446984199)) (lf 31339772813353) (lf 122610245099679) (lf 1720444884026638398)) (node (node (lf 1335331) (lf 1925187) (lf 1335331) (lf 1335331)) (lf 17181425852) (lf 66528037642343) (lf 3309863)) (node (node (lf 92919941079177) (lf 139654889193596) (lf 92919941079177) (lf 92919941079177)) (lf 15906480269) (lf 69826572574767) (lf 3539297)))) (node (node (node (node (lf 1089541) (lf 3408241) (lf 1089541) (lf 1089541)) (lf 1925307) (lf 53331750363153) (lf 13577312605488510992464)) (node (node (lf 1187857) (lf 10469859356) (lf 1187857) (lf 1187857)) (lf 3959873587) (lf 68725987057741) (lf 206716307046456)) (node (node (lf 1228948) (lf 126455112319016) (lf 1228948) (lf 1228948)) (lf 33538661785629) (lf 140752589652176) (lf 17249050873)) (node (node (lf 125905692598437) (lf 17046683720) (lf 125905692598437) (lf 125905692598437)) (lf 1026932878448541828) (lf 132506789404841) (lf 3522869))) (node (node (node (lf 2617434119) (lf 3539321) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 1761491) (lf 9445818464107209818288)) (node (node (lf 10403111059) (lf 125354929586206) (lf 10403111059) (lf 10403111059)) (lf 103915996995749) (lf 14832738461) (lf 17114833147)) (node (node (lf 33537051025429) (lf 15772057652) (lf 33537051025429) (lf 33537051025429)) (lf 9298010295745849426076) (lf 130307497435301) (lf 3350935)) (node (node (lf 56627600613383) (lf 138553498501216) (lf 56627600613383) (lf 56627600613383)) (lf 4899512329) (lf 1941739) (lf 3408201))) (node (node (node (lf 22541129293829) (lf 3539327) (lf 22541129293829) (lf 22541129293829)) (lf 12819226791) (lf 6376054867) (lf 2023651)) (node (node (lf 1220741) (lf 1335363) (lf 1220741) (lf 1220741)) (lf 105015642841255) (lf 105784551419033653416149022) (lf 9445872513900345131228)) (node (node (lf 86441664369572064459407374) (lf 138550679928886) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 12819226783) (lf 131407143297191) (lf 3522845)) (node (node (lf 8486322024707295297670) (lf 16108052592) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6241755205) (lf 139104396091565) (lf 3473751))) (node (node (node (lf 112710479126669) (lf 136349106503696) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849705) (lf 8120885321) (lf 16980549813)) (node (node (lf 14429642899) (lf 16107044899) (lf 14429642899) (lf 14429642899)) (lf 1531963) (lf 8265145767599913156766) (lf 9445881521099734106302)) (node (node (lf 811043) (lf 16107724912) (lf 811043) (lf 811043)) (lf 1597507) (lf 66527500754985) (lf 3457321)) (node (lf 128104984289445) (lf 7449862223) (lf 110621361578709332567638062) (lf 3391845)))) (node (node (node (node (lf 4630683653) (lf 3539313) (lf 4630683653) (lf 4630683653)) (lf 4094042157) (lf 123709085573265) (lf 13577312604388730732592)) (node (node (lf 936828446616682632) (lf 138548935098396) (lf 936828446616682632) (lf 936828446616682632)) (lf 12148170899) (lf 15101305051) (lf 1153058410315284712)) (node (node (lf 1269787) (lf 136350717116456) (lf 1269787) (lf 1269787)) (lf 12685107381) (lf 15504023779) (lf 141303956250849)) (node (node (lf 125906229502117) (lf 14362173526) (lf 125906229502117) (lf 125906229502117)) (lf 56629748359175) (lf 136904835899561) (lf 3473719))) (node (node (node (lf 10134560903) (lf 3391869) (lf 10134560903) (lf 10134560903)) (lf 4228259887) (lf 14430134419) (lf 1007699)) (node (node (lf 1220629) (lf 131951999451166) (lf 1220629) (lf 1220629)) (lf 1098981675319574692) (lf 69825498701915) (lf 17114816699)) (node (node (lf 85837127663781805736230924) (lf 139650057355316) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 69823216705567) (lf 9003056068993060733092) (lf 3547567)) (node (node (lf 100617059377319) (lf 15772450916) (lf 100617059377319) (lf 100617059377319)) (lf 1679555) (lf 1941613) (lf 3539273))) (node (node (node (lf 9731907719) (lf 10939924496) (lf 9731907719) (lf 9731907719)) (lf 16040583343) (lf 12617996332616565440534) (lf 2056403)) (node (node (lf 12147925125) (lf 14362001443) (lf 12147925125) (lf 12147925125)) (lf 135802505322647) (lf 123710025195679) (lf 9335178535360133824700)) (node (node (lf 999886538786652302) (lf 14362001475) (lf 999886538786652302) (lf 999886538786652302)) (lf 140200551833775) (lf 9076843046387410583718) (lf 3490079)) (node (node (lf 31339370061863) (lf 16913358972) (lf 31339370061863) (lf 31339370061863)) (lf 14027432133) (lf 8855504637150434525356) (lf 3440987))) (node (node (node (lf 918828891648401540) (lf 10469269532) (lf 918828891648401540) (lf 918828891648401540)) (lf 132503030833321) (lf 104576584825608357357961242) (lf 17114800375)) (node (node (lf 12282159239) (lf 16912449571) (lf 12282159239) (lf 12282159239)) (lf 12685107379) (lf 6510338141) (lf 9408965512754617893054)) (node (node (lf 1859747) (lf 16913031292) (lf 1859747) (lf 1859747)) (lf 811075) (lf 62129454227497) (lf 3244331)) (node (lf 1044931881915957412) (lf 16040730831) (lf 140203907735759) (lf 3359079))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27c602f80630029 0xb8e171865b05d5 0xaf615e8653058d 0x1bb2175c29b05cd) (w 0x27d61a289f38d56 0x27de1178231028d 0x27e61a783590431 0x1fda4fdc7110a2d)) (q (w 0x27fe40b89fd9082 0x1b7203fc3e900fd 0xb0236ec6e10c9a 0x13c423346e18652) (w 0x21343e84a018d12 0x153c32282d08fa3 0x281642687989407 0x20fa503c4c713e9))) (q (q (w 0x282e3f48a099082 0x14f629e864f0a85 0x8241a181af0599 0x1cbc3b2877f0322) (w 0x4394872d0e56 0x1d960f8836a8a87 0x283632d86650ab5 0x1bd2507c5e70dd5)) (q (w 0xe5a508c6590cbe 0x11342e78a13805e 0x19d435c86d70892 0xc040984a158872) (w 0xb3a50bc149029a 0x1e8450cc6ed0c82 0x1f6439d873d10a2 0x137c1e7473b8faa)))) (q (q (q (w 0x19442254a1b89d2 0x197c226444b88a6 0xb3a229c6750dae 0x287e0768a1d8522) (w 0x288633a86b70dad 0x3f4511c68908d5 0x31c06a8014944b 0x28a6426884a944f)) (q (w 0x1b2c3768a2b907a 0x28be35584d3145b 0x28c607980f90029 0x11a6234865908dd) (w 0x1b1c519ca09102d 0x1c5c36b4a358c2e 0x28de49d893d0cd6 0x28e6338867713d5))) (q (q (w 0x28ee38b8723136d 0x1a8451ec6550dad 0xd5c10c4a3f8e2e 0x146c2a44a41869a) (w 0x212c426882a9487 0x1adc38386da948b 0x292606c844c948f 0x292e350867f132d)) (q (w 0x2936385871713dd 0x1a96353864b0d49 0x28fa353c83b0f85 0x21343f34a4f8cd6) (w 0x20843244a519096 0x1c4428948218e82 0x1e4252ac4eb14a7 0x15bc30e47919062))))) (q (q (q (q (w 0x27ac38389ec94af 0x28143c64a4d949a 0xac252dc2cd14b3 0x1fb43f54a5d85e2) (w 0xb9a52fc5050fd7 0x19ac3504a618d22 0x2996272846a94c7 0x2922533c6b70db1)) (q (w 0x3644424a698cfa 0x29b613e821894d7 0x91612482450599 0xb32124c28706e9) (w 0xa4452e4a6f8f32 0x19fc34189a894bb 0x29ce06c890694e3 0x205253ac0d91255))) (q (q (w 0x29e63ff8a77909a 0x29ee338866b1279 0x249253ec4bd0a09 0x1a143514a7f81b2) (w 0x2a0e06c893a9503 0x1d52542c5cf0db9 0x36449e473d8e7a 0x2a1e06c893e8eab)) (q (w 0x1f1a544c841102d 0xeec545c7830fca 0x1a0c3504a8d8412 0x2a460e282e8951f) (w 0xb9a549c6850d41 0x1cdc3c24a958672 0x296c52e47858412 0x21044164a5b85e2)))) (q (q (q (w 0x10dc2264a978f1e 0x296e1488a5a9533 0x58a54dc68b05cd 0x19142954a9d86b6) (w 0xcd433b86da953f 0x2a8635d8218866b 0x27d2512c4f51449 0x29aa528c50514a2)) (q (w 0xa6c1604a6b81a6 0x2a9611482189547 0x52553c8410f1d 0x862554c8fd12f6) (w 0x5ec1004aab86ba 0x16fc36e4aad82f2 0x2ac6418882e955f 0x12a4559c49f079d))) (q (q (w 0xd341168218956b 0x1394234434d86ae 0x2ae642687fe956f 0x1ac43764abb8fea) (w 0x196433382e8957b 0x2b0655d854e957f 0x822561c28f05d1 0x19fc3504ac58f06)) (q (w 0x29de53b884a958f 0x2b2617e825706c1 0x1baa565c4850a25 0x12cc19a4acd94ee) (w 0x12041f283ce866b 0x12ce28a85170806 0x2a72567c28706e5 0x3dc00a4a9d89d6)))))) (q (q (q (q (q (w 0x34408e4ad18202 0x2294457801495a7 0x3f408080f7115f 0x258451888b295ab) (w 0x4fa56bcad511c2 0x1a441744ad98932 0x2b6e0bd817d11a2 0x2b76568810311a1)) (q (w 0x2b7e07f80f50029 0xdd2570c98312b2 0xe944c24ae38662 0x2b9e3c8884295cb) (w 0x1b2a574c8311085 0x12643654aeb95ce 0x2bbe38b89a695db 0x1412578c0510239))) (q (q (w 0x19bc3514af382d6 0x2bde24886ca95eb 0x1b2257cc395089d 0x281441e4afb9456) (w 0x28b63558a2c95fb 0x2bfe12b824f06d5 0x2c063c788410ee5 0x2fc08c4b0383ca)) (q (w 0x2c1e067811c960b 0x1e8c22f873f0fb5 0x2c2e3408af49613 0x2bac1564b0d8aaa) (w 0x203a575c31b0932 0x1f52587c3bb0d4e 0x20c43dc47d59062 0x2c4e35b86f49623)))) (q (q (q (w 0x1e7642888310f39 0x82258ac6ed059a 0x1cb258bc33f068e 0x2c66000877f1052) (w 0x14e429f82330bc1 0x2c7636086689637 0x1dd258fc3330431 0x2c7a590c8191062)) (q (w 0x20fc3654325864a 0xe5458d4b1f8e72 0x2c9614882ac9647 0xb32593c63d0a51) (w 0x6242954b298522 0x1cd639b87349657 0x79239bc7ed0fb1 0xa8410c47d98312))) (q (q (w 0x2cbe35586c6965b 0x131c598c3451629 0x16142954b338d56 0xd2c1b74b358312) (w 0x252c2e08952966f 0xfec2ec83ce9673 0x2cee1c186390c66 0x2cf631c822d0c61)) (q (w 0x86259fc6310bc6 0x1fb43de4b418d7e 0xdcc1968a409687 0x19c434f4b4586ea) (w 0x1cbc3968000968f 0x1cbe3a08a6e8e5b 0x178a3a0c66d0a71 0x29be319863907c6))))) (q (q (q (q (w 0x2d264c485c11321 0xb9a5a5c3d90d8d 0x2d360bd81cb165a 0x1de25a7c29b057d) (w 0x2d460f587798e7e 0x525a9c73f0f45 0x70c10c4b55853e 0x1704390893896af)) (q (w 0x1cfc3cb4b599262 0x1e5e58c82088e7f 0x82258cc19f169d 0x1914166477f8efe) (w 0x2d7631e852696b7 0xeea5afc5851381 0xc7c10c47c58f8a 0x206e40e881a96c3))) (q (q (w 0xb025b1c02d0581 0x20743dd4b65845e 0x105420d886a8f77 0x10a621480a696cf) (w 0x1bb25b4c5dd0a75 0x1ca40004b6b8c82 0x1f443c647298e56 0x2db640e87768e57)) (q (w 0x1bda5b7c30f06d5 0x16f45a04b7186aa 0x2dce35b86f69683 0x11325bac29105a1) (w 0x2de605f8b778922 0x525bdc4151255 0xe5429f4b7d804e 0x2e061a288be96ff)))) (q (q (q (w 0x525c1c345145d 0x16140f44b858062 0x12f42354b878312 0x49c0a54b8981c2) (w 0x2e3632086ca9717 0x1e3c41f8b8f855e 0xa0405147398e72 0x2e461ca844a8f1f)) (q (w 0x2e4e48884c11245 0x2e5621d82a30cd1 0x2e3e4238795171d 0xac5cbc063013d) (w 0x2e6e42687709733 0x12e422647998f32 0x2e7e05f8116973b 0x11aa5d0c5c10d8d))) (q (q (w 0xc243344ba3886e 0xa4459943098616 0x171c18c86c8974b 0x3840288112974f) (w 0xeec35387e29753 0x2eae40e88448d4f 0x2d825d6c6710d45 0x29dc30c4b61864e)) (q (w 0x29641574baf8dd2 0x2ec6272851094b3 0x14425d9c3890895 0x2c840f54bb587f6) (w 0x2ede21b844e9643 0x14a25dcc0fb05cd 0x2ef61588bbb8c8a 0x2efe31c83e30c65))))))) (q (q (q (q (q (q (w 0x69a5e0c2590129 0x8a41ba4bc38452 0x2f16160802d034e 0x2d82566cacd0c31) (w 0x2f1e1b9836f04f2 0x12ac35086590891 0x1b6429982be9793 0x1a9435086550cb6)) (q (w 0xa044fc4bcb8ce2 0xafa5e6c36f06ea 0x8b436c86610452 0x2f140cf8a40979f) (w 0x1ba25e8c2bf06de 0x4945464bd38bce 0x29dc30e4bd58246 0x2c5a5ecc6e917af))) (q (q (w 0x1c403783bb1516 0x2f6e41888509517 0x1c8c5eec66f0d41 0x165438f869e97bf) (w 0x147c2af4be18d02 0xa325f1c6810b22 0xdcc1b782550456 0x2f9e3918a8e97cb)) (q (w 0x119a5f4cae90ff1 0x2f9c4964beb89c2 0xa6c5b18b4e97db 0x41c21f846c96c7) (w 0x8a415e4bef8d22 0x277c5b04bf186ea 0xcb410c4bf38656 0x13ac37c4bf58642)))) (q (q (q (w 0xa740d382be97ef 0x2f1415f4bf9841a 0x13402782e897f7 0x2ffe0c082bc97fb) (w 0x2a32600c4050c1d 0x153a601c5f10be6 0xc40d34c058c86 0x302628f855a980f)) (q (w 0x200c30c88311031 0x303612b81d49817 0x303e3338abf05ce 0xcf41a184c91519) (w 0x1ba41f983d50b8e 0x214430e86190dd6 0x200c4268831102a 0x1aac0da85510ffe))) (q (q (w 0x190c22f43d58bce 0x302c2a54c118a92 0x304e020811a9817 0xba41738bfd1819) (w 0x302a606c10308da 0x302e28d85e70b82 0x35408e80250585 0x305e26989f4982b)) (q (w 0x117a60ccc151461 0x1e7c3eb82d50c8e 0x1bc432082d49837 0x20c440e88510f3e) (w 0x186260ec803100a 0x289a60fc52913fe 0x9ec1b94c21807a 0xc9c5b08a411847))))) (q (q (q (q (w 0x1c8c3524c2597a2 0xdd41a88bf4984f 0x2fd459b4c2986e6 0x30a4141827b0432) (w 0x30ae31e8548966f 0x30b6520832717a1 0xd1407684d31835 0x19143d182d49837)) (q (w 0x307442b854b0f5a 0xd1407684d3182e 0x57426f812e8f47 0xdcc063825302c6) (w 0x30646168117183b 0x263c10c87a31162 0x1594391899512ba 0x23742f3865b0c96))) (q (q (w 0xcac194831f064e 0x1e8c4584c2f9256 0x2f2c4ca898f17a2 0x24ac15f8179178a) (w 0x159439185e7185e 0x11fa5e2c65b0c96 0x20c43fc447f824a 0x1b345f48528985f)) (q (w 0xb0a0c2c5cb030a 0x2fec19381a714ea 0x7644c888dd0b36 0x192c32d8c150e46) (w 0xafc0bc8bfa9863 0x24aa619c32b1796 0x7641ce8bc51862 0x3641614bc5836a)))) (q (q (q (w 0x2fec19381a71863 0x1c8c0ec8c358b36 0x305434188e1186f 0xb0a61cc64b0cb6) (w 0x36461dc44f0a6a 0x192c2b28c0b1336 0x30f6341865b0cb2 0x30fe1958bcb17f5)) (q (w 0x30e44d18c3d134e 0x7645e288e1125a 0x1a0c32d864b0e46 0xe744cb4bc5836a) (w 0x309c1778bc51352 0x307a5e2c6830cfe 0x146c60585c103ba 0x16fc36c4c1f8bce))) (q (q (w 0x251c1ce89449873 0x2f163428683178a 0xc9c0d38a7f0585 0x7644928c1517f6) (w 0x2fee29188d10e46 0x191c149847f1805 0x152436682b30b92 0x200442187df0f26)) (q (w 0x1fec4208831103a 0x1aac28d87f70ff2 0x1f7442687508fbf 0x10bc092847f0276) (w 0x214458b86f08ea3 0x200c3f288310f06 0x300c1dd85490f8e 0x219417b81650ea2)))))) (q (q (q (q (q (w 0x18dc141828b066e 0xfc420e85150812 0x1124254849f079e 0x14ac2df85c90712) (w 0x250c0c287df0a52 0x253c4a088cf12a2 0x1b0c0c482a90a36 0x134c099830f0d56)) (q (w 0x11342108a128f07 0x196432585170892 0x113c01383968fef 0x1fe632c864b023a) (w 0x12440a28783110d 0x107428a8a1b1156 0x25444a1849f079e 0x200a0a2c0bf0952))) (q (q (w 0x1524378878397b6 0x1d4429485c91806 0x61417b81650fbe 0xa2c18d836110ca) (w 0xdd4443833904a2 0x2fc0a284ad06de 0x12f450d88ab0ff2 0x127c1e7841d0a2a)) (q (w 0x254c3fb84910952 0x19642b286ab183e 0x233c4a8894312b2 0x146c291894f1282) (w 0x251c5fd81890e46 0x196c33f86850d06 0x12ac3fb47df8c96 0x1fe629186851286)))) (q (q (q (w 0x148c3ef89570b4a 0x2f14613872303b2 0x12f428a47df8d0a 0xcac5e54a13881e) (w 0x249453f8c3a962f 0x2f6e32d86590c96 0x284e30e8a130dd1 0x2fee3558817109e)) (q (w 0x1b2c18d84ad110d 0x2f6c5fd8841107e 0x124425589570d56 0x254c2f385650e46) (w 0x1a1433f89590b36 0x2f663558bd897b7 0x255c51f85311791 0x145c25e840f17b2))) (q (q (w 0x254c2f38bdb0a26 0x25643ef894b0b36 0x192c61385650e46 0x28da3efc6850cfe) (w 0x195432586931492 0x30840b14a378cb2 0x3064616811b022e 0x277c4bf8c1b1186)) (q (w 0x12ac4d3893d1202 0x192c3918a370a0e 0x201440e86830cb6 0x2054207861b0b7e) (w 0x179c2a887ff109a 0x306c4544a378aca 0x24dc50d88a8947f 0x169458b8bdb9252))))) (q (q (q (q (w 0x207430987231836 0x15942f38551100a 0x238461f892c962f 0x192c39184af162e) (w 0x150258bc6830cb6 0x45c1f583e50572 0x169460c8bd11436 0x277c4bf8c1b1186)) (q (w 0x2c5c4d3893d1202 0x207451b85150a2e 0x1c8c2f38551100a 0x196c32b864b0aca) (w 0x27ba15cc6130d06 0x1c8c49f8905187e 0x192c3918c32946f 0xa0c5204b178cb6))) (q (q (w 0x8625fdc36f06ea 0xcbc1918a411846 0x207460d88a917f6 0x24c428d854f100a) (w 0x24dc5f689390b36 0x15943918b17119a 0x20744024b178c96 0x146c60d854f183f)) (q (w 0x166c61289c51186 0x24f44f3890113be 0x28dc15c8b17134e 0x196c32585650e46) (w 0x30da15cc6830cfe 0x28de325865b182a 0x19143218b0905a9 0xd1440e88050a9e)))) (q (q (q (w 0x27a407684d31836 0x19fc2b28a371346 0x2d8251bc1b50d06 0x45c194831f183a) (w 0x22fc60c8bd1185a 0x28dc61a89d712ee 0x196c60a872303b2 0x21445094a378c96)) (q (w 0x200c4268831102a 0x1aac2f385510ffe 0x69c29a844e962f 0x76416182c1045e) (w 0x28dc58b8a87182a 0x196432585650e46 0x28de0da867f0cb6 0x192c51b81791861))) (q (q (w 0x107428a4a378cb6 0x127c1e78a1b162f 0x22a450dc7f70952 0x153c402881d1836) (w 0x24e42cd89310a36 0x24d45f6893f07aa 0x24a449b88cb124e 0x6d417782b9146e)) (q (w 0x192c33f8bc50fbe 0x309c2b2872303b2 0x1f7e27285148573 0x2b6a0c2c31d0309) (w 0x2f166068a378206 0x2f4620e84e10a29 0x303621084b10a2d 0x307626d84a30a25)))))))) (q (q (q (q (q (q (q (w 0x75410c834b05c9 0x1ffa610c27b0506 0x1cac1594b9b9736 0x10c414a80c108be) (w 0x18dc20486108e57 0xae45ee4c258a2a 0x3fc0ea42b98e46 0xb94173817b049e)) (q (w 0x2564177893e985b 0x252c17789309867 0x30de0438bd4986b 0x48404280870f2d) (w 0x5940a981550246 0x12a429a8396987b 0x36452482c3089e 0x25341778933182a))) (q (q (w 0x1a8432c865b0d0a 0x30fe352896d0cde 0x30fa620c5c10d91 0x2f7a15cc2b90e46) (w 0x154c1724c3f8d02 0x230a2a9c3550dee 0x310e4d389ef09a6 0x1b32544ca890c3d)) (q (w 0xba2622c52d17d2 0x40c623c46d0aaa 0x1fee40e87fa9893 0x312e08d8023022d) (w 0x1a8a626c4910895 0x1a042c88c4f8cda 0x314e2ca86a498a3 0x10645444c558e3e)))) (q (q (q (w 0x31c4f8483f907e 0xae2544c11b022e 0x93c1b942b9987e 0xc9c5b08a4118af) (w 0xdd41408a4098b3 0x2341314c5b86de 0x2d8462c8a4104f2 0xdd2131cc5b064e)) (q (w 0xd644fc8b610502 0xa0c10c4c59978e 0xdbc1ba834b06a2 0x20be574882e98bb) (w 0x1c943194ae98d96 0x112c05d8b8498bf 0xd2c10c4b85889a 0x1a2c1aa82e498c3))) (q (q (w 0x2d45fe801498c7 0xaf2237c46b08de 0xb02632c023004a 0x304a633c29b01b2) (w 0x319c0e88c698096 0x289a635c1d915fe 0x31be4b98c6d9826 0xe141c383cb1639)) (q (w 0x16342bb898a963b 0x31ce60a8ade98e3 0xb8414d8213163a 0x2d844b98c7298eb) (w 0xa6c18f832b18ea 0x2d042dc86f698e7 0x1c441b9824f16c2 0x45c19382e118e6))))) (q (q (q (q (w 0xa7c5be844e85c3 0x2eac3654b7d8cce 0x2e140f384910eee 0x1445be82c30302) (w 0x1aac08b811d0096 0x1c444a989590b12 0x2d8412783730e4a 0xb844a1895112ae)) (q (w 0xcac18781ad05e6 0x204051806885c3 0x30545c284a90a1a 0x4744bd8b7d0586) (w 0x230460b89a48eef 0xadc0128c1915a2 0x7643bb4bab92f6 0x12c639c329064e))) (q (q (w 0x276c5b08259049e 0x2d841278373022e 0x31ac06c82e113b6 0xa6c02081d085c3) (w 0x742635c2c10226 0xb6e12b82db0096 0x74263ac5cf0db1 0x76416d82571826)) (q (w 0x16dc36c89de9827 0xdd411482190b7a 0x86263bcbf3169e 0x2d3c1ba822918de) (w 0x31b408b4c7998d6 0x31e663c8b6112e6 0x31ee4d1839d1321 0x31ac6378b1d18d9)))) (q (q (q (w 0xb7463c871d06ca 0x304c14d83550696 0x764170825705b6 0xb762c789c285b7) (w 0xb864ed82f312a1 0x2a9219ac71d0669 0x10c2af4aa584a2 0xdd411482c69827)) (q (w 0xa745524c6b864e 0xb1e1ba82c1058e 0xd2c361871d18ed 0x36408b4c6d86a2) (w 0xb7c4b98b1c98df 0xd2c6368c6f15be 0x2c7614d8c1518c6 0xe04636c0d9089d))) (q (q (w 0xb8c1728adf0cb2 0x2c7614d8c15163a 0x173c146841f013d 0x69c1e78081008a) (w 0x9441168111144e 0xb1c15f84af0942 0x1b6c36c837506de 0x27e38e832b066a)) (q (w 0x1b642e78a890519 0xa741838bf9013e 0x3541288bcf0432 0xcac1b782c706ea) (w 0xcd64a18957013f 0xbcc4bd809f13d5 0xae417081d9066a 0x255c17989ea813f)))))) (q (q (q (q (q (w 0x27e15c809f0e3a 0xcd63638a330c3d 0x31ca63bc2a91505 0x31ce08e803f06d2) (w 0x2d561608c6516a9 0x2aa42d480270a7d 0x196c332829f0ac6 0x1b2a63cc67b0586)) (q (w 0x1d840aa8157026a 0x1eb41a284d3107a 0x215c46089a5109a 0x2eac60c8ad11096) (w 0x98463c82b70342 0xc3c5b08c730106 0x31dc08e803f16aa 0x25ec39281d9113a))) (q (q (w 0x1c444f686ab12aa 0x2d52041c67b01c2 0xca40688ad3007e 0x3f40318092826b) (w 0x31cc20383ad15a2 0x134513811d16aa 0x19ec16d81350106 0x20e15c897b05c2)) (q (w 0x24e1548a830239 0xaf460b830f15f5 0x55e0d389a51182 0xc3c43b883f0d91) (w 0x55a41fcc6500c6 0x264c41f8a3115a2 0x270c2e086ab12f6 0xd841b541578222)))) (q (q (q (w 0x31941148a31107f 0x82c1068327057a 0x20c049811102ae 0x27944aa897b03b2) (w 0x1c4415c89ed0e4a 0x162c4c9408398de 0x1c9415c89e50106 0xaa453f811c8107)) (q (w 0xb0c60a81a6944f 0x250c193867d16fa 0x2d5257dc03f0222 0xfc08889430cfa) (w 0x31ce23b89449757 0x305456e8c77928e 0x2eac57d867b16fa 0x2b764a18111007e))) (q (q (w 0x289c56e8a7f022d 0xaa40ec808305e6 0x2bee5e182bc8107 0x158a049c2b90125) (w 0x10dc6364bab8d1a 0x120c0974bc38cfa 0x13ac28981610df6 0x94c4f2815713da)) (q (w 0x29041b9827b04aa 0x264c2c28bc3021e 0x25540ec8005004e 0xc7c19489c3007e) (w 0x178a63ccb61064e 0x31f631b851707d6 0x97c63e842700d1 0x1bda63ec27b06e6))))) (q (q (q (q (w 0x27b44fc837304aa 0x31f44f2857f02ae 0xa7c161864b0c9a 0x2d8463c8015034e) (w 0x25ec36181d9064e 0x270c01f811112aa 0xdd46328afa82af 0x55e08881d902ae)) (q (w 0x305257dc3e30a2d 0x20263cc67b16fa 0x109c051863707de 0xdcc12e825f00d2) (w 0x1cd400043ef84f6 0x4fc0378bd48e6b 0x156a09fc1650276 0xfec0514c7d8d0e))) (q (q (w 0x127c040855d079e 0x31b422683910a6a 0x79c0da89cf0a3e 0x27cc425884d0ee2) (w 0xce412e825f09a6 0x31645e3827913da 0x27944c980690b16 0x2ec161818107de)) (q (w 0x5446089a5053e 0x2d8463c8a3115a2 0xb6c09a8b5518d6 0x44401f81570cf6) (w 0x25ec04182e103b2 0x24c02882b912aa 0xdcc12f86368107 0x1aac19a409384f6)))) (q (q (q (w 0x2f5418e813e82af 0x5540a98089010e 0x2b460b287530eb6 0x45a041c08318dd) (w 0x289e51381d915ba 0x2b76187833906dd 0x289a62cc27b16c1 0x289e17982a914fe)) (q (w 0xbcc4ab40838106 0x20c04f86771472 0xd4462b82e48107 0xae416d8b1c813f) (w 0x192c5b840838106 0x19f404142db8c9a 0x28e60e782e88107 0x2d8253fc6711525))) (q (q (w 0x2c761ba837306a2 0x2dc64f4827110f5 0x3641c28381089d 0x9c44364c5795be) (w 0x305462b8c6e98d7 0x2f0a62bc29b0cfa 0x3dc5478aa9004e 0xfba63cc11d007e)) (q (w 0x2d84520810f000a 0xfbe01f83270652 0xd84350865b1831 0xfbc109897313b6) (w 0xdd418f837318f2 0x2b1c4ed43ef823a 0xdcc33e83ef13f2 0x21da1f7c375064e))))))) (q (q (q (q (q (q (w 0x179c3d14c1984e2 0xf3c20f80a28f47 0x2e14254849f0102 0x97460a82c310ee) (w 0x27945b08b7d04e2 0xca41b989db12f6 0xfc1328375064e 0x14d40d34b7d823a)) (q (w 0x196c2278c150586 0x2df435286a10cb2 0x9941ba832703b2 0x315c0ec83ef0cfa) (w 0xfbe06c808304ca 0x25ec4f28a891831 0x254c07688be9513 0xfbe1f78c6e96fb))) (q (q (w 0x113404783e51565 0xc9c5b08777089e 0xfc4f88b550176 0x19f409a89db023a) (w 0x21dc541872312f6 0x1c944f28a8904e2 0xaa40ec83ef0e46 0x315c513808304ca)) (q (w 0x18042fc81d48107 0xc0c34586f705ca 0xd7c555413586ba 0x19ec0d082c287df) (w 0x289e2f286f68eef 0xba2541c25b05c9 0x2a2614d82eb04ae 0xbaa555c51b0a95)))) (q (q (q (w 0x2d941614ab38d1e 0x2d962718a2296ab 0x2e160028003021d 0x2f2c11984af0bbd) (w 0xafc32a86d90db6 0x306633886a10cb6 0x186262bc33905c5 0xc3c5ff4c798bce)) (q (w 0x31fe12782e297ff 0x32061ce851b0a9d 0x2a4a641cb410ded 0x321e3388c858e46) (w 0x21e643c827113cd 0x21aa644c26506d5 0xdca645c99104e2 0x12c1724c8d9482))) (q (q (w 0x32463c186ee991f 0x324e1ce85e70aa2 0x28da64ac8311005 0x5f46184a378592) (w 0x20c64bc67d02f2 0x3266255844c8107 0xa8409a80ff05cd 0x8ac1aa827b0432)) (q (w 0x326e23b892a826b 0x326a64ec0410029 0x86264fc2f50106 0x52650c32f0646) (w 0x199c151846d0086 0x312c64e4ca38d22 0x147c2a04c9d8236 0x108c3c74ca58cf2))))) (q (q (q (q (w 0xf3c5e0806900f2 0x10426d84e10432 0x11bc1a9834b06a2 0x312c65182e705d2) (w 0x1a4408181170236 0x24dc64f892d08df 0x20c0ec82f51252 0x327e2b189ce8f1f)) (q (w 0x328e1058211066d 0x329e650825516e5 0x954654c6610ded 0x32ae1aa8373013e) (w 0x18dc1a582370431 0xb743184cad86e6 0x1b340f385bf0312 0x156216ec83d0ee2))) (q (q (w 0x2cfe59f86318a3e 0x4f4545842f08fd 0x172461e834717aa 0x210c3a986cd0b96) (w 0x1f740f387751062 0x270c42681890eb2 0x2cfc2b2858f05ba 0xa8461082e5035a)) (q (w 0x9941158363066e 0x14542018409195a 0x276c4ec81d9083a 0x24ec18d88fb12f2) (w 0x134c1f8889d02ca 0x20c65189eb0d56 0x273c65289c2827b 0x55c2f385bf0b82)))) (q (q (q (w 0x162c138841917b2 0x276c09e8c5c83cf 0x134c0f389e50e4a 0x4d4146413d93d6) (w 0x32ac1b783730456 0x4f44f6871106aa 0x12b4254849f079e 0x21dc22584910956)) (q (w 0x9403180271326 0x5c06b811d00a2 0x3ec07f8adf1182 0x25ec4ed81d901c2) (w 0x31fc1b941358f1e 0x61c159413d86a2 0x1fb43ad8795187a 0x79e3dc87bd1062))) (q (q (w 0x14ec1ce858f139d 0x10841c483970772 0x25ec28b8449081e 0x102465642dd9326) (w 0x300a23fc41d0a2a 0x264038815105f6 0x1bc415981e10136 0x1d243d388510f2a)) (q (w 0x1ef40f388310fda 0x163c16e89cf0f72 0x11ec1cb853b0aca 0x112427d840f0842) (w 0x11fc55a85130a2e 0x23ec4bc897b13b2 0x1aac18786e308aa 0x5942698ca113d6)))))) (q (q (q (q (q (w 0x276c5fa889d1182 0x327a0a8c0831276 0x10645ec85e50bce 0x27942c5827103cf) (w 0x86c117823702a2 0x1994460821909a6 0xd2c1b1828f0ca6 0x21dc4c9833906a6)) (q (w 0xb8c1748abf0086 0x32464e801513e2 0x46c62580bf00a2 0x32844f5897b022e) (w 0x1e3c4ed8135027a 0x8ac15083368ea7 0x1d6e25586dc8eb3 0xdbc1a58219045a))) (q (q (w 0x1d4c1ba89db027a 0x79a3bac1350f1e 0x10c4c986650b16 0x32464e801505d2) (w 0x46c625877513d6 0x2794132897b022e 0xd4c46084d318ba 0xd2c10c828110ee)) (q (w 0x276c09a813d06de 0x79e3c7875306ea 0xb9c5fa8ca10eb1 0x27b41aa836f06e6) (w 0x20c4ed813d03ce 0x32720f3c1350f1e 0x1d4e17382e30546 0x16fc0c0806b0471)))) (q (q (q (w 0x106436482b30136 0xc6c0b2828f04e2 0x227417488771326 0x3240698c9d13e2) (w 0x213441e87470f1a 0x86426986ed1096 0xd441b283671182 0x1d4c19c83530696)) (q (w 0x45c08d80bf00a2 0x27b4355897b13b6 0x1c9438889eb13ca 0x24ec09a81e70e3a) (w 0x113a035c78f0106 0x79e08e8135804e 0x1964325823981ae 0x1ac4bd8adf0e8f))) (q (q (w 0x10644c947538f1e 0x21dc36c89eb17b2 0x179c2698281045a 0x279446082190ae6) (w 0x317413283530696 0x1d664ed837506de 0x300c0ef80710135 0x214440386f10a9e)) (q (w 0x1ef441887ed0e92 0xa4c16e847b0f72 0x108455a83cf0c8a 0x309423f8151081e) (w 0x23ec4bc897b13b2 0x15e465089eb0d56 0x134c4e78993073a 0x2274460816513da))))) (q (q (q (q (w 0x20c49d89db17ea 0x9c420c8bd88137 0x26c4f285e702a3 0x134c10d822f046e) (w 0xd8c2bc88c10432 0x264c19c83530696 0x32744f882e310ee 0x1d6465089eb0192)) (q (w 0x192c4bd89db027a 0x27b432c86570caa 0x1ac34789cf0d16 0x14408b80bf1896) (w 0x26e3c787530236 0x1040628ca303a9 0x45c1b282e3193a 0x1040ea42dd8236))) (q (q (w 0x5444c9447f95fe 0x134c06489f110ee 0x11fc17183531182 0x27942b985e705ba) (w 0x26c38e872513d6 0x7643a981170236 0x1a2c4f6808312f6 0x1e3c035868f139e)) (q (w 0x1ac23789a480d7 0x1e3c0ec89db12f6 0x26e3d6876080d7 0x1ac0a8c68517b9) (w 0x11be07d811685bb 0x45c08d80c913e1 0x1ac39182dc88ff 0xb763428bde80d7)))) (q (q (q (w 0x1d2649d82f31249 0x1d4e17a82ef12a9 0x28fc49f47498e92 0x2074350867f1436) (w 0xe7464088050cde 0x166c499892b186a 0x1a9449b892918aa 0x20c49287490e46)) (q (w 0x22a4518847e8eb3 0x1544402881d1836 0x24cc2f3892b073a 0x19fc3408747127e) (w 0x9c4431866f0d42 0x78c49487591272 0x249439182b903be 0x11fe041806b0e92))) (q (q (w 0x1d2423f866f17d9 0x113a23fc08300d6 0xe244ac8957028a 0x196433f87f90fee) (w 0x19bc3fa86a1166a 0xe7464087ff109a 0x253428d89451286 0x1a942cd8c3518aa)) (q (w 0x20c3a482ef0e46 0x1d663378a8e828b 0x78c0a28761928e 0xae4132837503be) (w 0x20c3a482ef0e46 0x1dd629886d6828b 0x1e3e33784ab1792 0x255c3dcc6ab0dd5))))))))) (q (q (q (q (q (q (q (q (w 0x200c41888510f1e 0x16942f3839d0aa2 0x19fc3408959129a 0x19bc35089450caa) (w 0x1a940ef81e303b2 0x1c8c13283730672 0x1d2415c814512a6 0x11fc177806b0106)) (q (w 0x11fc17787230ec2 0x1ae041806b0e92 0xbbc47e82dd11a1 0x20c03588cd05ea) (w 0x1be43008b4080d7 0x301c16140838dfa 0x114c33385d70b9e 0x3642558a490896))) (q (q (w 0x2d5429b85de828b 0x114c33383e70586 0x3642558a490896 0x78c2db845283c7) (w 0x5160a280d90956 0x78e2c685891321 0xae658e8c5918b9 0x11fe193828306e9)) (q (w 0xb1c33085b70db1 0xb1e195836f0582 0x1bee37d86550df9 0x1bf65e78aa10db5) (w 0x1d2614d829f021d 0x69a3b0c4d313e5 0x1fa014c0290462 0x11c5e0407f8056)))) (q (q (q (w 0xa60bc80288f1f 0xa9a0e9c17b03a5 0x16f436042a782fa 0x18462dc86108d83) (w 0xeba306c5b90c19 0xe1c29043af8706 0xeb61c183ac8a43 0x7421cbc381072d)) (q (w 0x5ec0eb41d182f6 0x7560bd81d483af 0x177a307c5b90c1d 0x16dc2f045df8b6e) (w 0x178e2db85e28bc3 0x68a0d3c179034d 0x5e40d441a382f2 0x6ae0bc81aa8353))) (q (q (w 0xbaa0d2c1790349 0x1a145a347bd8d0a 0x1fde3418af48fbb 0x30023fcc1791549) (w 0x34437047ff8b72 0x17362d785cc8dc3 0x10d20dec1730379 0x16c42fb443586fa)) (q (w 0xe3e1bc838e8bef 0x14722fac5b10be9 0x5c40c8451d8b66 0x200e4828ae08323) (w 0x2ee2402c67316d1 0x19e45bf48318d0a 0x213633e8c6c9097 0x2f224bdc56b1901))))) (q (q (q (q (w 0xccc5e749f18e2a 0x12ce1c084b28667 0x2cea50dc68f1699 0x8545fc4a31841e) (w 0x29262b38c0a947f 0x2852545c659181d 0x19e45914a158796 0x2ad63468c48954b)) (q (w 0x1d4256fc369194d 0x1a2c2a947518996 0x2b862b88c928aa7 0x2f1257fc5b11805) (w 0x15cc1ea4b1d8592 0x150e0b8854287ab 0x2399c7330001 0x1d0c01d40018e62))) (q (q (w 0x2b63a680ac8077 0x822398c77b0411 0x1e0410447438efa 0x1d363c4824c8413) (w 0xbea126c7870499 0x1e9c17d477b8f4a 0xbee3d482fa8efb 0xeea3c0c7c10775)) (q (w 0x1f1c1dd47878f86 0xeee3e483ba8f13 0xfe21eec7cb07b9 0x1f3c21a43f98f9a) (w 0x1e963f8851c886b 0x192228ec7f30a39 0x209c32447a79046 0x192641286488f53)))) (q (q (q (w 0x1e9a3bdc8410ef5 0x20743a647a79082 0xf7640e83dc8e9b 0x1d7a1fcc81d07f1) (w 0x1fb4056475f8fda 0x1d5e3d68756815b 0xea3a5c7ad0e95 0x1eb417d403b8f5a)) (q (w 0x1cc641c873085f7 0x1d9a3c0c8390f01 0x20ec3a147679076 0x1e1e41d87868e87) (w 0x1ec23b4c8290ed1 0x20a421a47ad9052 0x1e9641487a4886b 0x822000c8110001))) (q (q (w 0x1f943d942099022 0x1cce3f287328f63 0x523c4c7e50f11 0xf1400a47b392e6) (w 0xe161c28014878b 0x521c0c3810029 0x25c400a47c191aa 0xdde1bb80148f87)) (q (w 0x521c1c3830029 0xefc00a4387870e 0xf2e1e58014877f 0x523e3c90d0029) (w 0x257400a47c992d2 0x1f364bf80148f97 0x523e7c9830029 0x258400a47e592ee)))))) (q (q (q (q (q (w 0x1fc64a180148fdb 0x523f9c96d0029 0x24a400a481192ca 0x208e4348014903b) (w 0xf3a00ac88b0029 0x23641e740138026 0x2600483ce904b 0x2092007c00f079d)) (q (w 0x23d43d943cf91ea 0x14860bf85208f67 0x1f0a3e0c16f0f81 0x235c1bb47c391e6) (w 0xe1e0bf838686ef 0x1472412c67116c5 0x5dc3d2451d82ee 0x1f1e46487c68f4b))) (q (q (w 0x1f2a3e4c8e90f91 0x24043e6482791ba 0x1f3e48287ce8f9b 0x1fb23f2c8f90fc9) (w 0x23443f847ed91c2 0x1fce47687f28fe3 0x2072408c8e51021 0x217c411481d919a)) (q (w 0x5644080149047 0xcca414c66f13e1 0x286c17143338cee 0x20ee1e08a149073) (w 0x2c72420c36315bd 0x6245de485f8d22 0x22062df854090d3 0x113c24886630d9e)))) (q (q (q (w 0x14b2445c6790896 0x2a7c15648d18312 0x160c4c448d58312 0xa4c3cb48d98b1a) (w 0xabc0c388e9852a 0x940d3490d856a 0x2352494c2c316aa 0x2aa246acaa713fa)) (q (w 0x276c004800f0026 0x3fc07a8aa89287 0x30bc5dd82ac92bb 0x1b2442488430e7e) (w 0x25860c4857f0b82 0x71c4b2c68f0abd 0x215c5a982ce92d3 0xd1460b82f112db))) (q (q (w 0x3a4b8c0ed0522 0x1b6a4b9c4dd09ce 0x197c4bbc5df046e 0x19d4226844b07ce) (w 0x287a4bfc4ab08a6 0xaba4c1c34505e2 0xbc41488697152e 0x28561f78a9a93e3)) (q (w 0x286e06480d70f8d 0x2a5e495839d1265 0x2a7e2cb85f90c65 0x2b7e49c85e71265) (w 0x2c764cb8581138d 0x2c8e2bd85871311 0x2cee55f81c50709 0x143a4bbc9770dad))))) (q (q (q (q (w 0xe0259fc4e7083a 0x112c5348b478876 0x11241f38976969b 0x24ac2c0893096c7) (w 0x54c61b815496d3 0x287a5bfc1550112 0x1f1a52cc29114b2 0x20725dcc0ff01ea)) (q (w 0x14a25ddc0ff01ea 0xab431e87930ff6 0x17040c4857f12c2 0x21041ac83729783) (w 0xa0463048419942 0x2f161ba836f04f2 0x9e45e4c35106e5 0x14125e7cbc51942))) (q (q (w 0x21041b74bd58922 0x25843208bc09083 0x2f06070846c92c3 0xa745f6c02d057d) (w 0x94410c8a3f947e 0xb1c1ba836f0666 0x1ebe3d7838e97f3 0x300615e80290299)) (q (w 0x2824294863d0d8d 0x281c4f64c0393fa 0x1b6c1168aa0980f 0x6dc3cb422d8dba) (w 0x1adc37c4aa18362 0xcac33b8bf89817 0xa7451f82c097f3 0xa0413c8218947f)))) (q (q (q (w 0x179c0da854a981f 0x6d45554c218a36 0x5cc0b881e4984b 0x10fc08280bc986b) (w 0x312614c82ce986f 0x302a62cc35305cd 0x13b44a14c618d12 0x31fe32382ce98db)) (q (w 0x1c1c27a835b18c1 0x32061f4808098c3 0x1bba649c1b50a9d 0x113264ec345098e) (w 0x37c2264c9f81ba 0x13cc2778942994b 0x32ae0d982d0994f 0x278c004800f0f9d))) (q (q (w 0x32be3838c0a995b 0x146c658c5e70a91 0x32d619f86ec9967 0x32de2d785b10c2d) (w 0x5c40bb852911cd 0x2d4c5148a189973 0x149a50cc7ef0fce 0x259c4be8cbb8b82)) (q (w 0x277265ec37906fe 0x32fe2d785b50d92 0x1eaa660c6ab1881 0x82617c83490412) (w 0xd261f4802b072d 0x11a23d5c5b50d8d 0x1abc3654cc389e6 0x1a2437f4cc5862a))))))) (q (q (q (q (q (q (w 0x33263468466998f 0x2aa2665c4b71285 0x1baa666c1050212 0x299a667c23f0482) (w 0x1cc43c54cd18e0e 0x7c296427384e6 0x334e3818b128f17 0x153a66ac5b30a51)) (q (w 0x8fc1664cd78c8a 0x1eae2d787aa99b3 0x336e0b9817103d1 0x2aaa01cc0390a9d) (w 0x20ca11ec241047a 0xdc01c4cdd8ff6 0x337e19c82cc8073 0x1e2a670c5f90c71))) (q (q (w 0x16c4374418b8316 0x17e437d478b8b6a 0x339621b845099c7 0x1b2266ac5af19a9) (w 0x2d743644ce7843e 0x33ae018838099d3 0x1f22676c01d03d1 0x33be0048013001e)) (q (w 0x2fca678c69105d5 0x33aa5f9c32b1202 0x12f42344ceb82f2 0x33d6333846a99e7) (w 0x33ce070839919e5 0x12ea67bc6b30dd5 0x20ca67cc44f07ca 0xa0c1b84cfb983e)))) (q (q (q (w 0x33f6387835b0106 0x20363c4880d0b99 0x33fe2fe81cb0ab5 0x4c004800f0fd9) (w 0x329c2344d019342 0x27e40414ca7999a 0x2e6c0f54ccd8e1e 0x9ec4fc8c829a07)) (q (w 0x2a8a641c70f0506 0x341633e832901ba 0x15b461283f50a9d 0x11a2683c1b50a36) (w 0xf941cb4d098732 0x334685c44d089e 0x1aec36c4d0d800a 0x230c26389ee9a1f))) (q (q (w 0xf9400483969a23 0x2022689c44d089e 0x12fc3c44d1596a6 0x12fc3e24d17898a) (w 0x1cbc3b84d19898a 0x278c0098cac8e5f 0x346e1cc8bc0995b 0x34764cb84f51161)) (q (w 0x347e4c084f51159 0x2d825afc58b16bd 0x316c1318bc704be 0xa0c13d821884c7) (w 0x16f437a89e29a43 0x5f40bc82be9a47 0x348e2dc8d229a4b 0x1ba2693c6610585))))) (q (q (q (q (w 0xeac2364d199a32 0x156412d81d09a53 0x16ec2904d2b8abe 0x336066844e8a43) (w 0xb242308adb1515 0x2a2e5f682c088c3 0x30e25f6c25f0c19 0x120c3604c39861e)) (q (w 0x2aac0ed86189a5b 0xe12697c81b0a52 0x1aac3744d31887e 0x1de03b814c9a67) (w 0x288269ac6010ded 0x183a69bc5d5096a 0x17242934d3987fe 0xf9c1cb4d3b8716))) (q (q (w 0x34fe0dd82d09a7b 0x119a6a0c3df1285 0x2c342ad4d4389da 0x351e20283ae9a8b) (w 0x13420184650759 0x352605b813088cb 0x1a5a41ac7eb1069 0xcac1604d4b8ad2)) (q (w 0x353e39086a49a9b 0x28c05280210101 0x179c3558a348043 0x35463d3884e814b) (w 0x2ebe2f386ab175d 0x354e33f860d0ded 0x3102531c71514c5 0x2b1a6aac84f1412)))) (q (q (q (w 0x11404a4d578e12 0x19bc22740458816 0x17043558acc9ab3 0x27e41938bf0959b) (w 0x19dc1634bf18e22 0x356e06b8bb8858f 0x298a6aeca73022d 0x12ac2254d5f8d0a)) (q (w 0x358e2e786d69ac3 0xd4c09e8ca106dd 0x1a2c4204d6581f6 0x10c50d484186aa) (w 0x10dc08b811b08da 0x10aa6b3c6910206 0x359c27d83c11076 0x12ac28b851307fa))) (q (q (w 0x32846908bc89ad3 0x35a26b5cc5d0646 0x1c745e78d651082 0x25da6b2c8c91236) (w 0x195431483e30a62 0x298c3528a4f1052 0x51448382f1123e 0x1c7433a84ab0a2e)) (q (w 0x293e6b289091192 0x19f46b2c9290239 0x28e26b4c90714e6 0x12445174a398d1e) (w 0x3dc4538911169a 0xfc46487c701e6 0x17042a089149adb 0x309c48f4d6f8b7e)))))) (q (q (q (q (q (w 0x35ce08181169ae3 0x309c5ee86810b49 0x2424178891f0e46 0x46c53980d71772) (w 0x32546084d75823a 0x305c26988510faa 0x245c491839d0bce 0xbc448f8c511aae)) (q (w 0x40448488a71222 0x286c0708bb901f2 0x47408d8a7301ae 0x293c490890f0cf2) (w 0x35c2608c91d1aea 0x247460885650b0e 0x1a5448f4c11921e 0x320a34ac565184e))) (q (q (w 0x247a6b8c6870bf2 0x18944848c2705e2 0x241c17f8c83185a 0x34841a7836f16c2) (w 0x23246b8827b0e4a 0xbc448446259236 0x19fc3458c83923e 0xdbc5b089070c4a)) (q (w 0x246c13d8d21069e 0x2f72312c7251192 0xbc448f8d758cfe 0xd645b08909120e) (w 0x18941b9837506aa 0x304439288c91236 0x30443928bdc8c4b 0x46c6ad811c9aef)))) (q (q (q (w 0xbc4539811c9ab7 0xd826adcd5b1212 0x286c06980f91946 0x46c34282fd01b2) (w 0x356c48f8d77023a 0x1c94527837306ea 0x2bfa6adc6251822 0x15241598d3b031a)) (q (w 0x146c64a8791185e 0x2b442e486cc8f23 0x12443a887911086 0x245c48a8517073a) (w 0x309c62a859b0c5e 0xa441a284d3123e 0x244418d816505e2 0x4044418909114e))) (q (q (w 0x286c0698bb901f2 0x2fc0708a7301ae 0x242c463811d0236 0x1a54392890f1232) (w 0x248431289230d56 0xbdc1458861149e 0x232448d8d5b1a42 0xc0409746259822)) (q (w 0x2ee602183ae8d2b 0x3046235846d09c2 0x304a532c0fd14c9 0x19b46ab4c138082) (w 0x35de23b89109ab7 0x35ee48f8d79921e 0xfc07b80270f8d 0xbc44838d5d1786))))) (q (q (q (q (w 0x247c6bd8d671212 0x30ec6b44d5d8c4a 0x229a61dc90714e6 0x220c079831b1706) (w 0xfc24884ad0f8e 0x35a63378117089a 0xf7c215859b072d 0x17c28b851307fa)) (q (w 0x19646b48a1b088e 0x248c3ac89110e8e 0x2f7434289090cfe 0x60439f82b29ad3) (w 0x2943658d6f1092 0x54a6b7c6ab0832 0x210c04d87910246 0x1e426bdc31b1092))) (q (q (w 0x18dc5688d2105ee 0x35ec36685bf0b92 0xd1407681650ea2 0x12f420484e9114e) (w 0x166c20e89150a2a 0xc6c4308d6f123a 0x286c007888300be 0x127c25484ad017e)) (q (w 0x35a4224844f0922 0x1aac1ce8c3b0522 0x24444918909122e 0x196c33f86850d02) (w 0x19bc2b286570cb2 0x1c8c6138bdd0eb2 0x293c49086251aba 0x242c463891b121e)))) (q (q (q (w 0x57a312c8c91232 0x4ec282811f097a 0x243c430816b082e 0x3e408d803d00be) (w 0x28a43f58a07114e 0x212441e88470eae 0x1b3624c86ab0d96 0x1b323abc70b158d)) (q (w 0x11cc48746cd8636 0x1d64430c9110f23 0x248c36689210e2e 0x244c178891f0eae) (w 0x220c50d80bf0c4a 0x359c43046cd81a6 0x244c36689091193 0x232464146cd8c4a))) (q (q (w 0x189448986cd0cde 0x359c23a89108d9b 0x189448982f11212 0x293e23989109193) (w 0x9c4878d59086e 0x3dc4304ac7823a 0x232448f8ac70f8e 0x1b3408e8117007e)) (q (w 0x1412366c6251226 0x1c5c35048c99416 0x2b1e081846a9417 0x213a568c0bf0565) (w 0xc6c5164b1f963e 0x2fc2374a2d8932 0x210638388409877 0x35aa5b9c70716e5)))))))) (q (q (q (q (q (q (q (w 0x18c08e4c838e36 0x236046815c9abb 0x11b26b3c66b1415 0x1b626b4c103157e) (w 0x2d14198836f069a 0x27dc33d81a6869b 0x1f1c14f80b70dc2 0x45c01f8c65057a)) (q (w 0x3460688ad30652 0x11ac4fbc403075d 0x1a0c21f8ad388da 0x3e403187c69adf) (w 0x229c08b811d01e6 0x35f607c811a9af7 0xe6c2a44d7f80be 0x179c377439b8bd2))) (q (q (w 0x360e4f989209b03 0x361623f89f906dd 0x245a6c3c1010235 0x45a6c4c90f0aea) (w 0x10c08d4d8b818e 0x35326c7c4691b1b 0x241c33e80d90cb6 0xc41cb4d4d8d9a)) (q (w 0x364e23c891e9b23 0x364429a890f15ea 0x199c4268a69096a 0x189448982c1057a) (w 0x1b34483867d01b2 0x1b34483832b1a9a 0xc429a81a69a9b 0x365602181189b23)))) (q (q (q (w 0x1b3a6cbc10108da 0xfc3e34d9997d2 0x10ec08b8c15023a 0x366e33e80d90cce) (w 0x2d54334852f034d 0xfc08e452f8586 0x1f1c6cfc1171b3b 0x19f406c852f053e)) (q (w 0x21341f284bb0906 0x29a43128d4d01a2 0x34636689071b36 0x344297c0270239) (w 0x241c06c8d9b109a 0x35ec03440d18d9a 0x4746b6803f068a 0x19fc4848923022e))) (q (q (w 0xc4160830f0d0a 0x196c06c884d0586 0x243c6c9867d0cb2 0x241c312891301a2) (w 0x3466a689210d9a 0x69a312c0fd022d 0x752366c2c316aa 0xb0212cc2590d1e)) (q (w 0x67c29d4d4d8cfa 0x161c48e4d6d8ba6 0x364e340869e9af7 0x366e34085950d3d) (w 0x14ea6d0cd450ab1 0x147c3a04da38a3e 0x97c5414da58b22 0x369e21b846c9507))))) (q (q (q (q (w 0xa6c3428c8f0f79 0x181c6548c62991f 0x12c0ea4ca98396 0x36ae20a861e9b53) (w 0x36b61908c0f1689 0x36be19884b9148d 0x1a042c8851f1b41 0x1a042c8869e9b63)) (q (w 0x36d62f686e89b67 0x185a65dc51b1975 0x29de2f38bd314ee 0x316a6dbc4370891) (w 0x2d546c84c5b9b5a 0x36e60c08c029b5b 0x369a6ddc7830dd5 0x159c2944dbd821a))) (q (q (w 0x5d41664dbf8a36 0x1aac4be4dc182e6 0x1c746e2c9811b87 0x20aa6e3c5130e22) (w 0x1c8c2894dc9940a 0x1124017844c9b97 0x54a6e7c66f1b9b 0x131c42b809b068a)) (q (w 0x1945834dd1940e 0x37562cc83ae9ba7 0xaf4160829f19d5 0x134c39d845e9baf) (w 0x376e05883769bb3 0x376a6eec47312b5 0x1234337844d1b9e 0x17946d84ddf890a)))) (q (q (q (w 0x378638a85129b63 0x256a6edc0d71bb5 0x2dc08b4de388f2 0x32f26f3c0b11bcb) (w 0x259c410857b0fea 0x113449386790522 0x1c744ba8ddb14d2 0xdf42898dc70e4a)) (q (w 0x378c4b18dc786fe 0x25e4242848b091a 0x1132246c9411bbe 0x149a6efc46b0c96) (w 0xde42bd869719ba 0xaf26f4c5c106fe 0x17e437a4deb8336 0x10dc5124ded8d0e))) (q (q (w 0x37be2078510944b 0x285a5dac4e11769 0xdec6ec407d80fa 0x1bea50bc0ed06fa) (w 0x37c62ff8dd989ce 0xdda6f9c4e30a29 0x10746fac0130012 0x37e64b783e11bef)) (q (w 0x14546fdc40102c5 0xc04194812e9bfb 0x375c333884c9bff 0x376c6ff8e018582) (w 0x380e6ed8de50cfa 0x258a702c47712b5 0x256c09584ad08f2 0x38144af8c4b01fa)))))) (q (q (q (q (q (w 0x12346ed8de506ee 0x3826346846c9c0f 0x1e9c705c82d0d2d 0x27f47054e0d8d56) (w 0x384619886dc9c1f 0x3712709c0e1022d 0x11346e3867509c6 0x11e44af8963086e)) (q (w 0x1e9c4ad8ddb08ee 0xdf470189270522 0x324a6e2c82d06fe 0x1b6a6e3c37f06f6) (w 0x381c6e24e158662 0x256a6e2c941091a 0x113433c89670b02 0x1a5c7038ddb086e))) (q (q (w 0x10846fb4dc59b8a 0x381e702895e9bef 0x380c4934dc59b8a 0x12344a08dc505e2) (w 0x1c946f489749b8b 0x385e27586fa9c07 0x19cc35b832f0db1 0x36c1bb4e198bba)) (q (w 0x19d464c40b18162 0xdf435488209c37 0x19546b34e1d86fe 0xc14098834d1c3f) (w 0x19ac4b788d706de 0x25e424683310e2e 0x1cfc3fe434d9b8a 0x388e32c844e9c43)))) (q (q (q (w 0x3896180830506dd 0x123438b834d025e 0x11b21a6cdc512f2 0x11aa713c46b0806) (w 0x19ac5474e298d06 0x3262716c7171c57 0x379c1a64e2f8cd6 0x379e1f2844e869b)) (q (w 0x19bc21b8cf91531 0x379e6f3844c9c63 0x47267cccf90899 0x37744af4e3380ca) (w 0x258c6ed8e311c6b 0x79c21b8e349c63 0x2c46e289790cde 0xa240534e3786ee))) (q (q (w 0x38e61d28a008513 0xd347188e3712c5 0x37942468dc512f2 0x25e42468e310162) (w 0x371a058c34d1b8a 0xa444104de58af2 0x38de33882c09c63 0x1be26fbc96f1bed)) (q (w 0x152271dc30b060a 0x1c8c6ba4e3d8f06 0x249c71887f49c7f 0xdf4338866d197a) (w 0xce41b94e3186fe 0x1bac721c2651c83 0x307c40a88530c3a 0x25ac2f385491572))))) (q (q (q (q (w 0x25d471886a10d02 0x372c28a840f1bf2 0x1594391837f06f6 0x37e64be86ab184e) (w 0xdec2f38e3d17a5 0xe5a71ec6ab06fe 0x376c254844f0e8e 0x25d46fb859b0a2e)) (q (w 0x1964340896b1c7a 0x309c2b287230d42 0x242c4008dc69bb7 0x31542d087a712d6) (w 0x38c449389750522 0x37e425e8ddb0ce2 0x159471f89810d56 0x25041bf837d184e))) (q (q (w 0x25f46e28979091a 0x112a058c0b1069a 0x134235434d8952 0x38f44ba448d88ce) (w 0x53c2908d1f0b36 0x34c097812b0612 0xe9c4b5800f1bce 0x11b425e848b0756)) (q (w 0x4043378437091a 0x2c4005896f12fa 0x11a2184c5650d06 0x347e08483a7874e) (w 0x1232184ce2d0611 0x1e826e2c683086e 0x10c2364ddb8ebe 0x404351811b0ca2)))) (q (q (q (w 0xc2618480b10d06 0x4c26fcc04b08d9 0x24454e4e459596 0x4bc28984b1001e) (w 0x1c2471d800b12de 0x39143848acb0d02 0x1a04058800b1c76 0x38940984a9d8e12)) (q (w 0x1c24005848b09d6 0x2a7407c8e449c4b 0x2c3848e251c76 0x185a384c6810162) (w 0x258a4ffc52713fe 0x257c3848a9d9bba 0x1c8c4b147098612 0x370c7184e259bba))) (q (q (w 0x1a9435085650cd6 0x1a72718c6811b87 0x38c44ba85950cde 0x250438489811c4a) (w 0x1c26340830912be 0x1c8c4b7832b1831 0x38962cd86a49833 0x1a5260cc7231832)) (q (w 0x12ac229875b01ba 0x1a5431485168d2b 0x18a6255800b1076 0x1a9431480d912fd) (w 0x18a64b187231832 0x19541cb83e70dad 0x12ac33586a11052 0x1d6a414c7230d2b))))))) (q (q (q (q (q (q (w 0x3c09785db0602 0x378406984e90916 0x2d4c16880ed115a 0x6d46e3806b1012) (w 0x25bc414859f1216 0xa4439180030016 0x258c2558629124e 0x18a64b589750ae2)) (q (w 0x504097848b1bc1 0x1a7432a86db0602 0x19ac391800b0c52 0x1a72314c9630956) (w 0x114c6b086590a62 0x1c8c3148e2f12fe 0x18a64b184ab0cd6 0x35842e785d5072d))) (q (q (w 0x4ba2eac4ab08a6 0x1a5454283010282 0x12ac314883b0baa 0x258c39180030016) (w 0xff4210800e8283 0x175628985170916 0x24418280f902c5 0x3c095812f09d2)) (q (w 0x25bc24284a9095a 0x38f2314c9630016 0x13ac4ba89810ae2 0x25bc28985d5097a) (w 0xc2c1828d528d3b 0xff409884fb0422 0x144c28b85d50916 0x25f4314869d0016)))) (q (q (q (w 0x258c4b787230282 0x1be20a0c95f12d6 0x19fc108c6f517da 0x2c40a0895a8617) (w 0x50638489410612 0x5060a083091c69 0xabc0c080bf1115 0x2fc1574309855a)) (q (w 0x18a603082028bab 0x1a7633a80d31739 0xc6c1574709886e 0x34c3c688891053) (w 0x25e25cec821017e 0x34c08c4bed9bc6 0x2fb60a08bec9833 0xb1a6a9c0610225))) (q (q (w 0x19cc6b14dc781b2 0x378632f86da9ac7 0x4ae24584e50255 0x38be32a865f0919) (w 0x376e0a98ddb059d 0x144a718cafb0db9 0xa441574e358e3a 0x34c256844c9c77)) (q (w 0x11a4236812b0c96 0xfc23b895f086e 0x257a095c00b0086 0x4ae09584771b0e) (w 0x38f614882f11051 0x256a245c48b1595 0x25e45f689630256 0x18ea058c0b10282))))) (q (q (q (q (w 0x1c9428b412b850e 0x2b2e0078df68283 0x2f25f6c43714d1 0x3dc063829f087e) (w 0x391621d844c9bef 0xdca6fac00f1be9 0x343a723c1ff04ae 0x25bc5654d0f8b9e)) (q (w 0x39261f08acb883a 0x257c45680ed08bd 0xdf41bd8bd109d2 0x25bc6fa4e4b897a) (w 0x37d472585149beb 0x20ac34b4e4b9c92 0x18da727cab91c9b 0x4041d34e5184a2))) (q (q (w 0x2f0c0138376874f 0xfc23b895f1bee 0x256c0588117023a 0x19cc63a4e5381b2) (w 0x136c2708df498eb 0x36be33a8dae9cab 0x1bea72bc4e70a29 0xe0a72cc3fd07fe)) (q (w 0x2d9450080f7091a 0x256c23b895f0d12 0x222c2738441072a 0xab435581811302) (w 0x20b439f8a090f4e 0x27c434b80bf106e 0xa441bf837d11ae 0xc6c254849f1bea)))) (q (q (q (w 0x37a44b384ad1112 0x2226255897d05e2 0x2226444858712b5 0xe9421b84e11991) (w 0x15d423b896b12be 0x12a424f8df512b6 0xdfc1be8e0c9117 0x26043868e569993)) (q (w 0x22244ba888b1992 0x127c254897d1bea 0x222e17882910956 0x127c724888912e9) (w 0x37341bb48899116 0x119c08080f70c96 0x11dc4af843708d2 0x14441fe83fb12b6))) (q (q (w 0x260a445c9271112 0x26044af80ed1612 0x13a427384e1115a 0xdf41bd888b097a) (w 0x35444fa488b924e 0x2c261bf837d0d56 0x20ac1878e1d0dbd 0xbc4148869713e2)) (q (w 0xf9c1c889670b02 0x32644ad8449017e 0x37d4584897d0cea 0x138c26d88ad1302) (w 0x38144af843709ca 0x249c4448291097a 0x2c264a08e531116 0xf8c224865f0dad)))))) (q (q (q (q (w 0x1132664c67507be 0x123c32686a9173a 0x2e761bf837d0872 0xe442878e0312cd) (w 0x3546178844907be 0x25d42108e030a1d 0x381a6f4c2f11bd2 0x259c33c8d51086e)) (q (w 0x2c245ce8df51bd2 0xa4417888891116 0x2c44a08e53124e 0x25f44448e349117) (w 0x394c4938b091116 0x1c8c28a48899282 0x12a439185169117 0x256c6f2896a9613))) (q (q (w 0x2c244bc4b9d8b2a 0x1a844bc4b099112 0x22244bc866f1112 0x2604658896a9aa3) (w 0x15946a8867f0d02 0x22244bc837f06f6 0x22244bc86a51572 0x32f42b389669aa3)) (q (w 0x25e26f4c66b0cda 0x355a701c8890d4a 0x25e46a887f51bd2 0x22b2702c9811112) (w 0x117c6fa80ed09d2 0x145428b84bd0902 0x201c39b8a8f12be 0x37a470285e70a92)))) (q (q (q (w 0x25041bf837d06f6 0x1fd4584888912f2 0x37a670185651aa2 0x249c702c6710d41) (w 0x256c4b3890b166a 0x25ac34085910b32 0x35443fa8e031bd2 0x22244bc837f06f2)) (q (w 0x145c26f8e4a9aa3 0x260460d88ad0a2a 0x19c45478d5712be 0x27f439b8b35124e) (w 0x6d44008807183e 0x256c4b3890b1bca 0x25ac352859b0b42 0xdec6a8897518aa))) (w 0x25e44a0837f06f2 0x25e43918b091112 0xb099112 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372529668),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(16,62871669684270893469147278),(20,125355601207437),(28,13208337187768711176199),(29,130868802688602808906743815),(34,1004398385019674767),(53,15099961385),(59,8117490733720443977873),(62,544759511306613043529272934533),(63,108313439240333),(65,633902378211998707192077582498),(70,7010550965365929853073),(73,1153054011597389999),(77,3547423),(79,1153056756819443887),(82,314474553079800153585719410768),(86,129660319644891343849947155),(88,12215083075),(102,1098993770954137747),(104,11274756136),(149,9445818463007429755049),(154,1098993767732551813),(158,140749770711190),(159,25942836127355921462632720756362311845709443399697),(160,132506252443856),(162,77380587606839580498919586),(168,17181909175),(171,314474553079800153584981114928),(194,2535603289261842429467073706270749),(197,107598382910851807147368453),(200,10773348923201055662084),(209,810742502202318980),(210,1026919682631073957),(211,1026915284316102788),(212,1026919682362613892),(213,1026919682631049348),(222,10847144907794660253702),(232,819750800968704134),(233,1035927981531660455),(234,1035923583082487942),(235,1035927981531652230),(241,131949516365865),(243,134154512662661),(260,311992928758700115104102629406),(264,633902378359595187678180262094),(278,5192923329947815094563755007525026),(284,16376283269),(286,13208337187768912715823),(290,11437233557518980341775),(292,140753663131817),(294,126941269622481847775969294),(300,9113515823514512384134),(305,9445786907568770375825),(313,277330607474187983474303189008),(324,8892267485168961421448),(339,837769598330101906),(348,9445818461904629571746),(350,103366241058964),(355,1153060604975792276),(365,1153061708783009975),(366,16711950519),(368,1117021912418426921),(369,104465886920854),(373,1107989974220185750),(381,130870721258093759498174490),(388,7708078289670069414946650274046002),(389,633902378359608698477062373582),(402,9335106447525834768546),(409,1153060604975915181),(410,309521886228293921513503588400),(420,15302434957),(422,123708817047700),(443,80273342496835),(448,887298196832829572),(449,896305396087570564),(450,950348591616016516),(451,124804368744580),(455,1459208065542299652),(459,125358017388676),(461,108203030288100962167545929),(467,122060220784775),(470,117661570228358),(471,126457663250566),(477,15053020595190753755202),(479,923326993851793540),(482,932334193106534532),(485,986377388634980484),(487,119860593524899),(490,1416267480067650669641118391654492923136122914),(494,128452353245149422426816524),(503,9408893424920318804130),(508,128452427041132916653998094),(532,594278926303858340644437196936),(538,1787978535861379090),(549,14765555860),(553,1153060608667254932),(560,69521167678161807717236870),(562,14966907031),(564,122060220711062),(567,12282224788),(575,140753663074477),(581,140752589643931),(582,1108007568553951367),(601,9445786931761113522373),(654,1819510331262394434),(656,15436906723),(663,13221658757),(670,1062977070777794724),(673,231981141728482844655400983932343267865469223761395716),(681,77380661420841874503426226),(742,13429734148748914294828),(746,11363865418738669363250),(751,1080994217999302828),(752,1135039063399170220),(753,1135037413527748780),(762,13503521126143398363182),(763,13503584177088541343790),(774,1080995317645164718),(775,1144046262788145326),(776,1144045712428351662),(786,14429708436),(788,1044931881915957383),(792,9076870068535266418886),(804,1909593318791725106),(842,9445872513349515485316),(846,16980263069),(850,17181909224),(851,12950091770787864870978),(864,1144052860663316666),(870,73752887527039391577047172),(878,1153060608667254972),(880,134152566751389),(893,1153061708313116862),(894,42540427918932501254666283220869693602),(900,16980304029),(916,14351864145614343290884),(917,1906761925468508367274303178326035),(918,14647012050793696116740),(919,10957645233750387605542),(920,14352044302795457003554),(921,14942159955973048942596),(922,15089733908562725355524),(923,3514711),(924,126035128795207673676472340),(925,103670074928321627548999702),(926,3514653),(927,3547445),(928,9187541525778134745284),(929,14499618255385133416482),(931,2023557),(932,7896021713497137275014),(933,3547409),(934,128452426897000134244352014),(936,2474681780119004701627357191184404),(937,1116992766971650089),(938,138548465336372),(939,17114800372),(940,17181909207),(941,1153060608667295932),(943,3514655),(944,14093884498192089202719),(946,855787294636171401),(947,3219749),(948,3252517),(954,633901773896676369315980345541),(955,1031423832416747653),(956,3547433),(957,126035017979635242799349786),(958,126941712344346214680379418),(959,14610298719827390726178),(960,14352044320389790793794),(961,3137895),(962,15089914065743839068194),(963,14499618272979467206722),(964,14942340130748496445506),(965,210015244607582),(967,113260906135695),(968,92365487005736),(971,2150098843603384418178676142686212),(972,2548009),(974,3137847),(977,2576175538829575279709225532833823),(978,1787985133870800962),(979,1878068121400131634),(980,1945622115810689074),(981,208915598762076),(982,3252549),(983,1747438441694011396),(984,3318085),(985,129202415255684),(988,1720444885033402430),(989,3481929),(990,1121500773102297238),(992,80273342496803),(993,80273342496875),(994,14610298737421724516418),(995,756685010740740136),(996,1026900988382969956),(997,729663412976517192),(998,1134987379439861884),(999,1143994578694602878),(1000,3383639),(1002,3449175),(1004,732891939054749636707565772838),(1006,1153058409375260853),(1007,1153045214095081631),(1010,1080944183911415920),(1013,3514721),(1014,963850593599782998),(1016,819735405523927094),(1017,1035908187637710950),(1019,16712007895),(1020,1053947328648847525),(1021,3481957),(1023,1144046262788087982),(1025,1143997327339405366),(1026,9335097462319832473764),(1030,2271899778577775274351287710793772),(1032,1008886589873487968),(1037,3481969),(1038,810728206269186100),(1040,1860053722890649650),(1041,657604719426961424),(1042,1121499673590669445),(1043,80273342496840),(1044,93091900048575593386844180),(1047,3121529),(1048,1121500773102272671),(1050,3088737),(1052,8634116662475879710870),(1053,1153060609002799323),(1055,76773726359070265446875294),(1056,1148557008905363618),(1061,1044961022799282309),(1062,14094467253),(1071,8486470663287281696936),(1072,117659019255848),(1076,7221300422609028972431230869250068),(1084,9298239956233342033961),(1088,9003042556542897651821),(1092,123707272929347),(1093,136904298971344),(1111,711649014467035166),(1124,14056855885013754445856),(1128,107598382910851808959569961),(1130,1032473428561865710277509947433),(1132,125352446599209),(1140,2150098842092411620113824656441348),(1158,3434459051264638490172088500874364156452700166),(1172,73752887527039391577047177),(1185,1117012568181407864),(1198,1116993323036344440),(1200,37783101282014371540017193),(1202,8560329705973257527462),(1204,8560329705973257527465),(1206,14130485214428430483478),(1208,38388007003766291043885087),(1209,9408893443614701092999),(1211,633901773896676373164203933900),(1213,13208332683068834390054),(1215,9445872508401713160340),(1217,93696437038111870624899103),(1272,4464580473187998277652),(1273,1720444885033271358),(1274,14093884498192558907423),(1275,126458804101254),(1276,1148546560659128482),(1277,140202833838288),(1278,3416421),(1279,279807698323500494243930701892),(1280,1148536116574019782),(1281,7261870192367526602085860060217366),(1282,3383607),(1283,14093884498192760234015),(1284,3416445),(1285,139104933036276),(1286,1071984270166614182),(1287,14093884496544566927422),(1288,1153061708313116883),(1289,63478101359357183623363319362843639856),(1290,77077654900915705845399702),(1291,38386604808008565411733535),(1292,106692389477358200485765142),(1293,92368977051688),(1294,11437260579666835972118),(1295,93694961032856553415680031),(1296,1153061709319864540),(1297,1148539965200285846),(1298,17114521759),(1299,9445881521099733713007),(1300,3383679),(1301,3137917),(1302,38388006895683748747452445),(1303,38388006873161902319960095),(1304,633898146676441616215547707565),(1305,3121521),(1306,309521886228302930912586989648),(1307,14429905059),(1308,1040432131183132807),(1309,141303955292256),(1310,9445872512251077689564),(1311,9003038032051945513128),(1312,1053947327709200543),(1313,13208364209916567396422),(1314,3137913),(1315,1148557009576755388),(1316,38388006967746293204910118),(1317,1153058410180100168),(1318,141295700902008),(1319,963862685744177192),(1320,2576175533993503016825790451154975),(1321,140202833854684),(1322,140202833838239),(1323,111225640025578959729721392),(1324,215420307399721715249061290004),(1325,36572293687334791633207316),(1326,11363739315200122454036),(1327,15827743316089871400992),(1328,968378385771675798),(1329,139104933036257),(1330,1108009217821393055),(1331,9445881522748867313852),(1332,14765670581),(1333,9999646748),(1334,8633913993345218453666),(1335,5192920853161189796119410466226348),(1336,136905774579798),(1337,92368976379944),(1338,9999810612),(1339,314473646385435442613838397520),(1340,3023207),(1341,136905640345652),(1342,12987512183940916576288),(1343,140754199961781),(1344,136905574121655),(1345,1108016912255041711),(1346,9445872508951536042172),(1347,139647976980532),(1348,1107986125795221654),(1349,1098981675319574661),(1350,2150158270771006118241827568320546),(1351,140754200461527),(1352,9076622340864785694855),(1353,140754200461495),(1354,1107986125593690175),(1355,1035926876180766772),(1356,134155184300180),(1357,1148522370866495638),(1358,15033098307),(1359,77380661380311127124476073),(1360,17614360195764927671581866039235985412),(1361,1098981675453816980),(1362,623994323983129723818510745733),(1363,3416373),(1364,1116972980930379896),(1365,13208364209916567396390),(1366,127554691555464),(1367,1153060607593250925),(1368,3449209),(1369,1040435979809628310),(1370,8597223188074167984306),(1371,1013428126947205270),(1372,3383655),(1373,2941285),(1374,1720444882952871998),(1375,116010759012502),(1376,13171443699621292458022),(1377,1107986124788383795),(1378,14905446625006743552034),(1379,1108007568553951415),(1380,9371806280889343991966),(1381,8892344073304957091907),(1382,314474553079809160784839688240),(1383,140753663148201),(1384,11363865418738468012068),(1385,9076834030390988685446),(1386,118207634505758),(1387,83021986971678),(1388,703187724824897537175839735820),(1389,118208439959606),(1390,17180385341),(1391,8855473082259450224692),(1392,314470925933343368481358725158),(1393,140754468339869),(1394,1040445326731427912),(1395,3121461),(1396,1697925787183448124),(1397,309521885637763895933809229853),(1398,14020088513049399885853),(1399,1157562007794188374),(1400,1212425),(1401,106389051217826614903808017),(1402,16712122600),(1403,1711489362825265212),(1404,1099004217253855365),(1405,1153051811836035277),(1406,3121463),(1407,2576140873485644109582156943425570),(1408,2531625),(1409,93393356740225405496377380),(1410,10067443733),(1411,10537205893),(1412,123709018259523),(1413,16712007911),(1414,136904701436071),(1415,13540387581146570522690),(1416,3449161),(1417,9445881522749001547998),(1418,314473645684251975838515740710),(1419,1153054010859307215),(1420,9003042535651304448173),(1421,5111771407403575510474127448834244),(1422,1144039658134380649),(1423,1724947384947671100),(1424,111527244034444843116969992),(1425,125352446664809),(1426,11363464596172743024676),(1427,13134635782615975370788),(1428,11437260579666835972134),(1429,107598235323386771133603881),(1430,8633900483645847994530),(1431,1711437685778645084),(1432,314473645684224953690660061215),(1433,314474552489270129104798400543),(1434,107598124629397786098835497),(1435,9445818461904629416093),(1436,8855464076159572877366),(1437,63777589254200074196631684),(1438,9445818464106941382829),(1439,9445881516150522347727),(1440,1148555905367113890),(1441,3514697),(1442,9445786904819991306397),(1443,950367834143244420),(1444,1080989263283986504),(1445,14020088513049064480837),(1446,8117382633035131830404),(1447,1098981675453816996),(1448,130870057148278909912268808),(1449,3547447),(1450,1098977826827509908),(1451,70730683680981960566825122),(1452,77682671415708311308050484),(1453,11437427216151650689062),(1454,13134635782615975370820),(1455,1080989261941514281),(1456,1053946228801650850),(1457,5192923331761572848966106965835986),(1458,1148541614467727510),(1459,79172421296209),(1460,1026919679208005684),(1461,1720444882952634419),(1462,3481897),(1463,12752126013),(1464,9372026932528314458153),(1465,1148557009711120574),(1466,11437233557519181594646),(1467,134154512662621),(1468,134154512211989),(1469,810710061843882036),(1470,8855256897381701705751),(1471,26125523834744210752942738446213621525698821931025),(1472,8855148793948214386743),(1473,38388006873161902185701407),(1474,963870386419851397),(1475,732891031327367257607480066056),(1476,1108003719926767639),(1477,8117414156583860076691),(1478,1711436584052031539),(1479,129359674799147903906914324),(1480,125908846542981),(1481,9371909852130196578344),(1482,9224480056518695641235),(1483,936828446616682629),(1484,936857034120347781),(1485,2941225),(1486,108208048419553626290577449),(1487,1228821),(1488,14020088513050473963612),(1489,135254830145686),(1490,314474552489270129104999727135),(1491,14020088513050473570349),(1492,9932300297),(1493,8781690634858913120422),(1494,136905708339381),(1495,314474553079800153585719427120),(1496,1013430876867526815),(1497,14765162565),(1498,1013430876867518663),(1499,134154848600212),(1500,126457663250569),(1501,824257697989820468),(1502,7221300422609028972431230869209108),(1503,9445818464106941358256),(1504,1108003719927611415),(1505,14430011573),(1506,9445786911418470383761),(1507,9445786912517847793809),(1508,140749770719407),(1509,9445872513349582291125),(1510,9445881512299748147345),(1511,9445872505100157862033),(1512,1153054010859249871),(1513,14093884496544566927454),(1514,12987503176741796053024),(1515,14130714927699528908848),(1516,314474553079809160784370073648),(1517,8302039248048467902494),(1518,17181909238),(1519,16712122593),(1520,1121530463808970977),(1521,1121523316177813670),(1522,9445813961054250926224),(1523,136905574064343),(1524,3121509),(1525,9076811512392852299974),(1526,14765711541),(1527,118210789040275),(1528,77077655090074037624520852),(1529,103915996954748),(1530,1053946228331790493),(1531,77380661420849020926410911),(1532,77380587561805233492656290),(1533,9445818461904964960415),(1534,1107994922022486151),(1535,99515734925349),(1536,68916889132202542184505492),(1537,126035128867289459990429732),(1538,13208337187767704928294),(1539,945862965953724135466091339807),(1540,9076870068535266418854),(1541,9445881522749001416894),(1542,1153054010859167901),(1543,1053944579265675409),(1544,74357424422001728390611081),(1545,9076843046387410083975),(1546,134152566751365),(1547,14093884498192089145375),(1548,10537320584),(1549,128150822743997068924469279),(1550,1153045214363574429),(1551,3481959),(1552,886403455692537632955302338601),(1553,140753663148207),(1554,108202919607636520111366185),(1555,16712007905),(1556,9445786908669221552285),(1557,13208422760010325221446),(1558,74357424264358147099336872),(1559,3449189),(1560,134152566751396),(1561,9371765743541136334889),(1562,10920940896786848227363),(1563,7932901679850289528979),(1564,9445872513900344090685),(1565,12282224661),(1566,3189150858733221330172583010611119795462086660),(1567,16711999713),(1568,14020088513050473963580),(1569,9372081014208897974367),(1570,2535603290470878943056945564057636),(1571,609136927780763798834496553110),(1572,11437260579666835718163),(1573,1228933),(1574,13154549853),(1575,136905708339429),(1576,16711999717),(1577,140754200436967),(1578,136905372786913),(1579,100616455241791),(1580,1107986125593763990),(1581,9445786897123208568977),(1582,9445818461904965132450),(1583,8892402629997261234352),(1584,140204712845471),(1585,140200014921894),(1586,103366240837765),(1587,134153036554421),(1588,1368199),(1589,7895855044022208176169),(1590,77078171589914098054824056),(1591,1482902),(1592,126451958226985),(1593,100063679012918),(1594,9445872513900143747260),(1595,117659958976566),(1596,111225861386506744800010288),(1597,1080981565830127687),(1598,9408911461862038323366),(1599,11437355158557612761110),(1600,887303695062114436),(1601,1139543212580855970),(1602,136905574064311),(1603,136904298651829),(1604,12752224305),(1605,1080943080238358569),(1606,9445786904820662419615),(1607,1121500773102297223),(1608,1616862092597116990),(1609,108202698242201285109932073),(1610,3449191),(1611,1482915),(1612,1139544861244539028),(1613,98964167385140),(1614,14093884489946423025695),(1615,1098999269451800733),(1616,1139539361270186146),(1617,1135011022027219100),(1618,1098999269451800709),(1619,74961333834901890245099640),(1620,77380661402826373730853039),(1621,93693817303195486557224967),(1622,1144034165945630846),(1623,1148557009710989502),(1624,108203546837467972772839494),(1625,108203546837467972772864070),(1626,14093884496543291498527),(1627,1657386792460812368),(1628,1603406818918072355),(1629,107599010140684363347304516),(1630,13135216812939207835715),(1631,208924121587772),(1632,14020097521898996146236),(1633,968387732626989206),(1634,1711436584052023325),(1635,9408965508355497582782),(1636,1153060607593423053),(1637,9150580475938179620984),(1638,77078097884013042943230114),(1639,1720444884831576111),(1640,1148557009576886460),(1641,9408979023553701462238),(1642,1603340298196131876),(1643,13208337187766832357414),(1644,93693817303195487094300710),(1645,10920940896786378416136),(1646,3088741),(1647,11437841544018766741542),(1648,77380661380308928101482672),(1649,9445881516150925017278),(1650,1098999269787467924),(1651,14020088513050137993261),(1652,940942028867007175288410374204),(1653,108312969494662),(1654,732891937394475107831146151941),(1655,8634103167071704154212),(1656,968378385771700374),(1657,118203875909655),(1658,1108007568553697430),(1659,1720444884026376251),(1660,76171329655755785660235924),(1661,3088743),(1662,77078097884006443591680159),(1663,74357830281905344559374511),(1664,981902380337037398),(1665,108504929485408270180204552),(1666,12282405021),(1667,13208332683068297371689),(1668,122060220317767),(1669,1099003667498041476),(1670,1099003667498311827),(1671,77380587606848379813331131),(1672,9372080983420290474079),(1673,73753109099659451629682836),(1674,2941239),(1675,122408425186410819356295234),(1676,8032780027623971792185835504894018),(1677,1108003719926571031),(1678,1004420922859913246),(1679,999917328669073543),(1680,1085496165540438178),(1681,1153056760309465214),(1682,134153036538019),(1683,1130537659036631188),(1684,9076838533990616055943),(1685,609136625549358428175966994566),(1686,1144052860663341242),(1687,578539513939224389471367449420518606520361),(1688,968389929234120836),(1689,1720444885033402462),(1690,77380661420849022000152751),(1691,1153061709319905485),(1692,1144046262788169902),(1693,107599010100150317097787465),(1694,130307430326404),(1695,93695551301644764265496583),(1696,9150566960191495512184),(1697,9408947483511157833926),(1698,75264709141079201391853767),(1699,131407076188294),(1700,981886983952621719),(1701,1693419987257827384),(1702,103366241173652),(1703,16712081640),(1705,92918800089223),(1706,14130768977492731273276),(1707,140204444647649),(1708,136903292125332),(1709,140204444524769),(1710,9933299845),(1711,139104932864183),(1712,139103322013844),(1713,9445872513900143747292),(1714,9003038028203050729620),(1715,16980582646),(1716,1108003719122182310),(1717,9445872508951871283362),(1718,73753367372096930460377261),(1719,9187514494829219438726),(1720,9408924973760431661218),(1721,14429905044),(1722,17181958393),(1723,963862687354789928),(1724,117659019452456),(1725,8855193826645483528232),(1726,10671423623),(1727,10671497351),(1728,14093884491596093440062),(1729,115461713688884798493802536),(1730,77380661380310024727208098),(1731,14429520007),(1732,1035920281392980008),(1733,12147933331),(1734,13355892871),(1735,122060220317831),(1736,1049447026616762533),(1737,1153058410180968679),(1738,109411474505863),(1739,1108003719927201927),(1740,1607853793696514108),(1741,1153058410181042407),(1742,10134651015),(1743,1212551),(1744,9187586565073144701154),(1745,9003074085041173471396),(1746,1121526065091354820),(1747,135254360244374),(1748,1035923583082487959),(1749,111225344855152483302449200),(1750,604185166369090540742127165588),(1751,17114833053),(1752,136904701681775),(1753,1153058410180960485),(1754,14093884496544566853711),(1755,134155184300228),(1756,126036604683378749644513372),(1757,1616862093402554430),(1758,1108003719122182279),(1759,13134590746619634556964),(1760,1396149973103861795),(1761,77380440041840309443256375),(1762,136904097587335),(1763,140754468380834),(1764,3088695),(1765,136904298971356),(1766,134155184259205),(1767,136903963328645),(1768,314474552489265612859512143894),(1769,11342684293),(1770,9187528000683587739782),(1771,9002898420463094104198),(1772,9445881514501254799550),(1773,1906700024235119248655621244010518),(1774,6510272579),(1775,8191345278856656502932),(1776,9445872510600199430332),(1777,8120967235),(1778,13208332667674329276457),(1779,134154513129620),(1781,1031427680908943508),(1782,9445881521099398504670),(1783,123709958094929),(1784,9445881516150522241214),(1785,1153061707440644304),(1786,119860593524803),(1787,118209647952019),(1788,9076766473646993891463),(1789,8191295734861366812822),(1790,77379554490082365961134230),(1791,981888634763567250),(1792,1098981675319328902),(1794,140754200477877),(1796,1040449725517054102),(1797,228706539601976),(1799,196270946582584),(1800,1153060608667254941),(1801,1212439),(1802,9445872513900345000093),(1803,9445881514501254660255),(1804,1153061709319807149),(1805,139103322128532),(1807,16980599033),(1808,2924853),(1809,135806062198932),(1810,140754200436965),(1811,1108003719927685270),(1812,1121518367436062870),(1813,140754468937943),(1814,16980582615),(1815,138003609215111),(1816,9445872500154838917308),(1817,11342610565),(1818,139103322226908),(1819,1121499673456427156),(1820,1148544913002610895),(1821,11363464596172743024660),(1822,93091900341310668878880788),(1823,17114800353),(1824,17181311039),(1825,17180385329),(1826,134155183751315),(1827,9445777897621609062564),(1830,226507516346424),(1831,197370458210360),(1832,77380144857966262831538351),(1834,1013432526134935619),(1836,1153061706366836926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdda6a8c43d0919 0x14343504de98192 0x22246e589789c07 0x2c2444489791c06) (w 0x25ac5f18cbc9c07 0x2ae40f58de5035a 0x1edc3da877913fa 0x9c402d83b90f7e)) (q (w 0x25d44ad88670b16 0x37d4565841f07f6 0x1ac207837906f6 0x127c24747bf8d86) (w 0x2f8e05886550cb2 0x1efc5f1866f1c05 0x2c2444489791282 0x1efc531897c8f7f))) (q (q (w 0x186a5f1c88912f2 0x9c42f38de514f2 0x25d44ad88670b16 0x16fc6fa8acb083e) (w 0x2c44a086d7091e 0x25e438a866b081e 0x16c681461b9112 0x219c2c582711bca)) (q (w 0x2b2c20f897512b6 0x6d430d84a11bea 0x19fc340898112d6 0x25f45f186550cb2) (w 0x22244bc89410f7e 0x285a30dc06b1612 0x137c4c088ad068a 0xff44af8df509ba)))) (q (q (q (w 0x2504035861b1caa 0x16844ba461b9612 0x13744c086a51b86 0x1684352450b8a16) (w 0x25e4456c71f0f7f 0x12440524a179112 0xc2c24785c11302 0x19444be896b12ce)) (q (w 0x15942cc859f0c9a 0x2c435286a114c6 0x285c4ba83c7081e 0x22244bc8b090a16) (w 0xc2e30d890b1282 0xc2a247c5990d45 0xc2e44489790e46 0x370c32686f51301))) (q (q (w 0xffc4ba87230d42 0xc2c6fa8acb07fa 0x2c2444489791282 0x167c34a8cbc8617) (w 0x20044fe86a50e8e 0xdfc1bd85710a92 0x25ac33f89810bce 0x242c4ad850b8d02)) (q (w 0x22244bc830b0c36 0xc2c3df89748617 0x22244bc861b1216 0xc2e44489790e46) (w 0x22244bc850b17b9 0xc2c210897512b6 0x298c65e450b9612 0x37944b586811b4a))))) (q (q (q (q (w 0x1edc3da89fd1572 0x242c2c5805b0772 0x25041bc837b0a16 0xf7c207888912f2) (w 0x10844ba895b07c6 0x2c24185842310ce 0xc2e44489790e46 0x256c239875912bd)) (q (w 0x257a285c30b12c6 0x2a7230dc473151e 0x35c6f446958616 0x1ede38b850a8f6b) (w 0x307c2a485650d45 0x260435585e70c92 0xdfc1be837b0e16 0x1a544af86830a16))) (q (q (w 0x25f433789410522 0x159465e46498f6e 0x20843fa86a318a2 0xdf438589810d56) (w 0x257c341850b06fe 0x19244b5897d0d2a 0x2504148866f0f6e 0x32f42e08d9886fb)) (q (w 0x375c18786d112fa 0x12441f283970006 0x10dc534884d01b2 0x142c4b3895b0afa) (w 0x249c338869512be 0x365c1bb450b86fa 0x213406c8df7072a 0x257c34180b1086e)))) (q (q (q (w 0x142c1be89270d2a 0x249c338861a8163 0x2e7440089fd166a 0x16842cd890b12ce) (w 0xdfc1bc87210d4a 0x25d418589631282 0x2a62058c95b0162 0x18ca1bbc66f01a6)) (q (w 0x18ca1bcc63b07fe 0x7642d3437d8c06 0x186e1a28ad68a17 0x25e41858de312c5) (w 0x35c57c40b18162 0x19261d784668617 0x11aa34ac1030235 0x1a1462746d1887a))) (q (q (w 0x100c6c683ae8f6f 0x219e081846d08d6 0x1a82444c7191509 0x353a380c66b0e02) (w 0x35cc058490b8b2a 0x1ed24a0cddd12be 0x10dc23689411b1a 0x257c05881030d22)) (q (w 0xd5417149419bba 0x25ae39085a492cf 0x2c44a08c8512c5 0x3fc3da49418cde) (w 0x1ed6058811b023a 0x37a24bec66705cd 0x11b462581170086 0x257c21b86910206)))))) (q (q (q (q (q (w 0x2c43da895b08ee 0x11223dac94112f2 0x28824a0c4ab0cea 0xba250bc4ab0e0a) (w 0x19f41614a63838e 0xbc08c4a7981b2 0x10c6b44a85804e 0x13e254ec6910082)) (q (w 0x2a7408d4acb8782 0x9c017811c95f3 0x2cd63488ba29613 0x1a145cec72117b9) (w 0x32163428d6697c7 0x19ec0cd80c70585 0x340e27186f4997b 0x32c61bf837b1961))) (q (q (w 0x11a423583ab1a61 0x9543074d318d1a 0x66c14e82be9b2f 0x29b613a8a6c857f) (w 0x15626ccc68f05c9 0x1a341d64da58d0e 0xeea6e1c55b0aba 0x2a326eec3db08fa)) (q (w 0x68a6f1c33d0686 0x147c4b44de58062 0xe6e2b8839a9bd3 0x2732182c305025d) (w 0x8626fac5750b0e 0x1b6c36b823705fa 0x7439a8ddc9c07 0xab436582af0d92)))) (q (q (q (w 0x23a647482ae9bbb 0x10f6344843d1a85 0x57a6a1c0f90229 0x3242274305860a) (w 0xb1a703c6590c96 0xc6c57642c78e2e 0xc643654aed8d56 0x37a62c98de89c1b)) (q (w 0x1da40778cab0321 0x1da6562877f0e66 0x183270ec2250d9d 0xab2724c261081a) (w 0x282455383191c3a 0x392e330809e9c3b 0x40c4518b33119d 0x394e0ba817301fa))) (q (q (w 0x237c72ac47311b5 0x238c47f81171ca6 0x1c2c39187171206 0x17d272bc0bf1ca7) (w 0x3543bb45f5901e 0x1a143388a0a901f 0x5cc1ce854e9417 0x17042944e5b82ee)) (q (w 0x29fe3858a7e9cbb 0x131c45183391061 0x307c4298bd30dd6 0x5dc0b985e70a96) (w 0x39861c4884c9cbf 0x27f43d3852b085a 0x398e0bb817102ea 0x396c46f896b151d))))) (q (q (q (q (w 0x239c46d8e631002 0x397c47b85a10b36 0x1aac338829b0aca 0x321c4718a0b11fe) (w 0x1a8c53f890311d6 0x2eb272fc6850ce2 0x12643634e638d0a 0x1fec370884510fe)) (q (w 0x23dc47385c11972 0x398c2b285950b22 0x1aac64388e31cbe 0x282c47f8a7f1206) (w 0x1b1a505c29b0ce2 0x239c2e08cb917d2 0x2fa6081846c94ff 0x236a55acab510bd))) (q (q (w 0x397e46f8c8788ee 0x23ac731c5e70a95 0x29e429a884c9ccb 0x4360868a909ccf) (w 0x1a5a548c2711869 0x152a734cb6d1066 0x32e267dc69719f6 0x321c47d4e6b8b7e)) (q (w 0x31c06a87c09cdb 0x39c6601882c9cdf 0xb92604c1cb1811 0x39ce34781cb06a2) (w 0x23ec72f810318dd 0x163446d4a0b9416 0x236a73bc8c71ceb 0xb0a73cc5651cb6)))) (q (q (q (w 0x5bc0a24e7b8cce 0x372434b41458cee 0x12bc2ef86d89cfb 0x1bf418382bf1cff) (w 0x924199827514da 0x514195837506de 0x1c7433b88f102de 0x3c00987c0828b)) (q (w 0x390c61a46fd8012 0x2d4c3bc8c359b82 0x51472a88e29b83 0x390e33b8a8f11be) (w 0x238c72ac47911b5 0x40407b87c09d03 0x395672a88fa9d07 0x390e0a288e31c86))) (q (q (w 0x236a742c5e71939 0x1c5c72a4e878b0e 0x516721814511c6 0x2a3a648cc910a95) (w 0x1e743754e438ce2 0x3a2e3858e429d13 0x126454c80dd10fd 0x19c40a288ff0922)) (q (w 0x371425e8bd281bb 0xa7c60f87c110a6 0x2134733854b0a5e 0x164447585e701b2) (w 0x5cc21b80dd14fe 0x3a2c48186ab02ee 0x1a8c2b2814511fe 0x19c4350872111ee))))))) (q (q (q (q (q (q (w 0x2f9c47140dd8d06 0x23aa06ec67101ba 0x2f7434086a51cf2 0x364c475452f9572) (w 0x1fd42948dbf0aca 0x5dc0b885c10a5e 0x217413188a28a5f 0x1de41688a9101da)) (q (w 0x1ac72d880916a6 0x164446388eb11b6 0x5bc0ba81730b3e 0x309c2b2872311e2) (w 0x282c46780dd11be 0x98c29788e684c7 0x237c338814511fe 0x3702131c72301ba))) (q (q (w 0x396c463880900d6 0x23ac61385650b42 0x98c47b8be111b6 0x19c450588cf0e46) (w 0x237a131c0dd11be 0x98c47180dd08e6 0x13045e940dd91b6 0x1a0448188eb0d56)) (q (w 0x5cc73142638cfe 0x1304374452f82ee 0x1843e0485d8d56 0x1943e04a9180ca) (w 0x2f8608b811d01ee 0x398e1d58d939cde 0x1de41688ba919b5 0xbcc0ba817316a6)))) (q (q (q (w 0x37447d8a0b119e 0x2ea441b86969753 0x398c4638e7705e6 0x282c46783ab1cde) (w 0x1a5a5d4c0dd11f6 0x163450588cf05e6 0xb42731c0dd11f6 0x398c41b8b531782)) (q (w 0x23ec0ba817305e6 0x2f0650588cf01ba 0x3645f0c10117c1 0x2ea45e088c708da) (w 0x1a5a5d4c8db0d1a 0x2ea25e0c5c11ce2 0x3747364ba9886e 0x2ea65d488df1cc7))) (q (q (w 0x399e47385c11971 0x39c62ae83fb1b85 0xafe33d831f057d 0x45a73bc47911c5) (w 0x3645e183951d06 0x397e06e88fb1cbe 0x11fc5b089f91845 0x352c473447f9b0a)) (q (w 0x23ec5d488eb1cbe 0x4047374c2381ba 0x398c46f811b023a 0x352c0308d929a97) (w 0xbcc4638e6311be 0x23ec50588cf1846 0x2c3c2fb4a0b81ba 0x234c10386ab0d5a))))) (q (q (q (q (w 0x32e42e085c911de 0x51447f882d13fa 0x2ae42a7854b07ea 0x15a40bb8a0b1056) (w 0x2ea44758e5f11ce 0x5160b980dd11f6 0x5143d3842d1099 0x20b44fe852b0712)) (q (w 0x397c47385691416 0x37447d8ba911d6 0x3760bb817102ea 0x34c159831b10fd) (w 0x232c0b88175017e 0x2bdc226414581ba 0x514504866f040f 0x19e410343f5954e))) (q (q (w 0x239c2c0852a840f 0x5dc0b88389040e 0x2a9c0a28a0913fa 0x234e1aa8ace840f) (w 0x2a9c0a282070895 0xfd447d86cb0922 0x1e9c21688db1412 0xeb2103c17502ee)) (q (w 0x354a1fac55b080a 0xa8c3e048ef81fe 0x23bc08982e900ca 0x238a477c68f038e) (w 0x19bc22684ad08e6 0xc6c43f847711f6 0x236c5538145040e 0x37446587a7085a)))) (q (q (q (w 0x399a103c17502ee 0x25a243fc8e70af6 0x98c47b4a0b87ea 0x35d2131c72111c6) (w 0x1aac4818af78e16 0x812103c2071cda 0x1f0410c8065032a 0xa840e281bf14da)) (q (w 0x5bc54d82e30546 0x1a5a0e2c35511e2 0xb444674b0f8b12 0x308e74386969753) (w 0x1a04481852f11d5 0x10b42264cb98cfe 0x1aac53f88210922 0x1cfc38581451206))) (q (q (w 0x164473387fd0fea 0x2bd446d8e5b11d6 0x5dc0ba8cb917ba 0x23ec33782071002) (w 0x39e46a74d4b990e 0x352c47b890b11d6 0x321c47d82071002 0x1a9461382629a97)) (q (w 0x23ec6a5856515ea 0x81e103884f190e 0x2aba131c30f0565 0x1c5c3524aaf861e) (w 0x2eca643c20711fe 0x359c47f4bb3817e 0x98a6a5c685040e 0x16fc22786d9017e)))))) (q (q (q (q (q (w 0x27f429585290712 0x32e440488010e7e 0x239c47b86550cb2 0x1c5c2cf85a117ba) (w 0x5c40ba82ef118e 0x19d406e88cb02ee 0x388c5ee42638aca 0x14ac05f8e570712)) (q (w 0x200439f89fd0562 0x239c475897b1012 0x5cc2cf859911b6 0x232c0bb817102ea) (w 0x98c2b2867501ba 0x23fc6438d4b119e 0x1445824cb9840e 0xb4466d82b101c2))) (q (q (w 0x5cc5a987790e7e 0x374465817102ea 0x352c46782630aca 0x231c10388ff190e) (w 0x19645ee4b059972 0x354e10388ff0e2e 0x1e4c5028b6d1869 0x356405f82b10f1a)) (q (w 0x1ff429583891aa6 0x5dc0b88175160a 0x32e4463871704c6 0x81c47f8d4b119e) (w 0x3744658c870aca 0x396c6e08808960b 0x239c2c888eb11b6 0x32e44638717160a)))) (q (q (q (w 0x15946a588cf04c6 0x81e10388ff190e 0x3282131caa71c15 0x81c73648e78c02) (w 0x12ac6f08c98840f 0xff428b4b058cea 0xf9c0078e35186b 0x197c35c87c11282)) (q (w 0x1d6c36d80d70192 0x19d4478830f160a 0x1a3c318475b8956 0x30263478c08960b) (w 0x217a3dfc7210f7d 0x1d6242fc6510ca6 0x321e10388df0e42 0x32e61038e2d11bd))) (q (q (w 0x1fec73385911cc9 0x5cc3c687931572 0x159464388f702ee 0xbbc6b988ce9a97) (w 0x124453f859f118e 0x352c0a28e53089a 0x2a3c3ab89030d56 0x232c2b28cb911fe)) (q (w 0x10dc64388f701ba 0x2bd410388df0cde 0x29fe10388df0d06 0x2ea237ec8f10df9) (w 0x14ba5d4c0e10206 0x29fc47d856f1c9e 0x5d40b98ba8990f 0x23ea5d4c20711be))))) (q (q (q (q (w 0x161c41b8a7f0d2e 0xab265cca7f11f6 0x232c0b88d4b8eb6 0x1cfc73b817501ba) (w 0x354e53f88fb1972 0xe9450683510c1d 0x71c6b482e905c6 0x32626c2c1030d22)) (q (w 0x10dc471875b15a2 0x14bc404873f08f2 0x7144818d8511d6 0xbc446388cf0206) (w 0x236c2c38d5305ea 0x237c0b8817511ee 0x232c53f88fb040e 0x18420e2c67501ba))) (q (q (w 0x1846319863b07fe 0x5bc1788d6b119d 0x23ec06e88cb11e2 0x39d447d475b94fe) (w 0x5bc6b54ad194fe 0x35ae0e28c9991e2 0x336a6c9c05103d1 0x370608a80511cd2)) (q (w 0x29926f0ca7f11f6 0x228e41088a3085a 0x2fc131c2630561 0x5c40ba8ad11bc2) (w 0x7143ad80dd1196 0x4a6f0ca7f11f6 0x1f04698846d0806 0x10dc2268de7094a)))) (q (q (q (w 0x2fc08c806100ca 0x231c1438e4114b6 0x5bc0b9868d1bc2 0x374465817111e2) (w 0x29fc47d820711be 0x35ac46781c50cea 0x2e7c7208a5a9bc3 0x232c0b88173050e)) (q (w 0x71453f88fb01ba 0x98a6b5cd6b119e 0x374465817102ea 0x3702131ca7f11f6) (w 0x2fc53f88fb0aee 0x29fc47d857704c6 0x370673e8b2884c7 0x23ac6b58263118d))) (q (q (w 0x98e0e2875b1bc2 0x232c0b88aa71a95 0x23ec740817501ba 0x98c5d4879b14fe) (w 0x236a0e2c1c50eb6 0x5d4158873f1972 0x98e06e88cb02e2 0x1b641198a9103f9)) (q (w 0xa8c650821914da 0xd441a586610ca6 0x71c08182e305d2 0xbd417888c7119e) (w 0x232c478816f04c6 0x1a3453f88fb01ba 0x23ba131c20711be 0xbc446388cf0206)))))))) (q (q (q (q (q (q (q (w 0x23ec10388df05ea 0x1d6e06e88cb14fe 0x2fc3ad8d5311b5 0x1bf2131c8f704c6) (w 0x1bd41f584ed09e2 0xc3c2f286db14ce 0x1cfc55c82ad0a96 0x5d40b988371056)) (q (w 0x374465817702e2 0x237c34481c50aca 0x159434b86b7040e 0x240c53f88fb038a) (w 0x23dc13188eb190e 0x1d6c33985a28eb7 0x98e13181c514fe 0x38c23adca7f1ca9))) (q (q (w 0x1bf465088db895e 0x238c27084db027a 0x40c478816f0eb6 0x23ec13182f1119e) (w 0x237c06e88cb14fe 0x10fc59d48f1840e 0x1a440b7846b1896 0x299e10388df0206)) (q (w 0xbc446388cf11e2 0x29fc47d826305ea 0x3264131c0dd1196 0x31d473586d891e3) (w 0x19d4235830f0cbe 0x1cfc4fe8ba9055a 0x5d441b882d16a6 0x232c10388df02e2)))) (q (q (q (w 0x98c0e2856501ba 0x159453f88fb0d2e 0x34242a74a91838a 0x20ac5a98ab91752) (w 0x1a344758697106e 0x23c446782f11522 0x81c46f817702e6 0x3744658a7f11f6)) (q (w 0x14520e2c1c50aca 0x10dc70d48f1884e 0x326621085169523 0x138426d86fd095e) (w 0x98c0e2875b11c6 0x71610388df11fe 0xd22131cba9022d 0xd260a6844b0cf2))) (q (q (w 0x35c67c44af889a 0x12a424f86fc9973 0x136c21086fc9a13 0x237c5e885130a2e) (w 0x237c5e88d09040e 0x34263ad88e3040e 0x23da6a5c30f06e9 0x29fc47d8d091846)) (q (w 0x1cfc0a282629847 0x714611883716a6 0x32454e83be838b 0x136c08b811b0dfa) (w 0x40c5338c4b09c2 0xbd417888c7119e 0x374465816f038a 0x29fc47d820711be))))) (q (q (q (q (w 0x12ba0b7c75b11c6 0x1c7474041c5861e 0x98e0b78a7f11f6 0x15bc297878317a5) (w 0x361453388eb097a 0x1b8c10388df11ee 0x23fc3558a7f11f6 0x1c94740426384c6)) (q (w 0x29fc47d816f04c6 0x299e33c844c84c7 0x40c7134c23895a 0x11346f384a50dfa) (w 0x81c46f84370d22 0x36343e046fd8cea 0x40c06b80c908da 0x237c34884370dfa))) (q (q (w 0x51447746fd840e 0x1ff439f85a30206 0x23ec10388df10fe 0x5bc39288f714fe) (w 0x40c0a281168b47 0x23ac29788090e7e 0x81c46f85a30b26 0x23dc37e88ff0aca)) (q (w 0x5bc3ad88e30e4a 0x2f8408b414584c6 0x228a131c20711be 0x297452d878d068a) (w 0x23ac131868d017e 0x23fc47b86ab190e 0x5d40b9871d0e4a 0x81c46f817702e2)))) (q (q (q (w 0x51446782f102de 0x3744658a7f11f6 0x5ce3ad88e2828b 0xd5454d4145828a) (w 0x5cc388816e82ef 0x231a0a2c1451206 0x4620b7c14515a2 0x336c0288b531752)) (q (w 0x1cfc15880bf0ef2 0x231c17a8697106e 0x5d453f88fb028a 0x5bc0b880dd1196) (w 0x5161bf851c81bb 0x1120b7c37f0f49 0x19bc54c404582b2 0x5c621b8e2882b3))) (q (q (w 0x1c020b9c7071c31 0x1c3459f41758cfe 0x98e3408da0840f 0x343a1bfc3e11991) (w 0x1a446de451d8ce6 0x168e33e8ca48a5f 0x20ea086c6910219 0x15cc61046fd894a)) (q (w 0x1d6e2b38cb28e03 0x35a23d2c67d1a19 0x2c6b747c18d22 0x21fe06c8b4c9077) (w 0x391a23fc70f08fd 0x1a3c65448a384ea 0x232e38e8bce918f 0x1582467c68f188d)))))) (q (q (q (q (q (w 0x32f22aec55d0cae 0x15b46124561853e 0x1e9621d87a491bf 0x2cea1afc35f118d) (w 0x2fbc348846d15b6 0x238e28d8b2a918f 0x1e5a475cc711b11 0x8fc17c80ab0072)) (q (w 0xb440f282b1055a 0x2d4c3bc873f1652 0x1e5e06e81b50522 0x1e5c0f2821f0559) (w 0x6d414887790e7e 0x92c39781e48f2f 0x237c0da856d047a 0xe40558732847b))) (q (q (w 0xac429582d1003e 0x1dc455389fd140a 0xb2405882910ee6 0x6d42b681890a36) (w 0x64158401f81ba 0x2c4148873f0f2e 0xf641c7424b8592 0x14ac294801b076a)) (q (w 0x7c0f4824b0ffa 0x15b42a78ac50f62 0xa4411e851b036a 0x37446f85b10312) (w 0x1ad421987a8803f 0x1f143d6838e847b 0x1ca43d7443387b2 0x88400f8433047a)))) (q (q (q (w 0x14ac29483b507b2 0xb24058824b0ffa 0x79446f85b11a0e 0x15b42a781e9006a) (w 0xd606e851b036a 0x29e211ec18f0561 0x196432d884d1b5a 0x14aa1dac0d90d42)) (q (w 0x152a219c2b11c42 0x90411f86b596b6 0xc429a8396847f 0x1841c242419bce) (w 0x5e433380251252 0x1e5e1ce85488e5f 0x26fc67747a98a36 0x40407b87ce8f5b))) (q (q (w 0x1f162c189228f5f 0x13663c387e309b1 0x1e1e4bd8d1505a1 0xa66073829905a1) (w 0x362a3f1c0d51ab9 0x19f436648df81ee 0x36471948ef81b2 0xe0425d845091ef)) (q (w 0x26a2228c3bf0796 0x2312261c4c70986 0x130e26188b30982 0x264247dc4991705) (w 0x23fe59189c10b02 0x36433e872f08a1 0x7040fe472f82f2 0x24a65938c409207))))) (q (q (q (q (w 0x342a53fc5610f49 0x19f46f582c10cce 0x7e408e42c181b2 0x1cba54dc0d91533) (w 0xcac47b82030c52 0x472314c19b0652 0x1e94314472f83ea 0x18a606c872f0336)) (q (w 0x2a6c31481ef0239 0x7be47b82c101b2 0x18453689030431 0xa7c67c8451079a) (w 0x7bc161817d0cce 0xc9c195831f0652 0x23dc06c867d0582 0x216c0b5887c83df))) (q (q (w 0x59c0b4885882d7 0x303c435416b82d6 0xb0620a841b131e 0x114623a84791309) (w 0x105e20d84171321 0x18a6329864b14c5 0x3c00480131045 0x30d4289472f90e6)) (q (w 0x21661ad8bf69047 0x11a2434c9fd10d1 0x1a5a481c03f0086 0x2a6e4fa8a45948a) (w 0x4146984ad185e2 0x2b6e008800509ca 0x2a32593cbd70ddd 0x14ac29483d90b86)))) (q (q (q (w 0x3b416943d981ba 0x132437445c3868a 0x133c5464b2b8d62 0x2259dc0dd0992) (w 0x1b5a59fc423083e 0x30f22eec9770bba 0x37409f4b4d81ba 0xf5606e83d4827f)) (q (w 0x243257fc0dd15fd 0x374550490d81ba 0x1ca606e87289543 0x1cd2000c0dd0001) (w 0x374396473581ba 0x1cce06e87328e5b 0x2dfa562c0dd1589 0x3743c24b5b81ba))) (q (q (w 0x1dfe06e877e8f0b 0x1d0a398c0dd0e61 0x374546474381ba 0x9ce06e8272951b) (w 0x378a104c0dd0411 0x3744744b7f81ba 0x2ea606e8ddc91d3 0x2a0206ec0dd0ed1)) (q (w 0x167c4dd47698b3e 0x1a044a64bcf8b32 0x149a5ebca810d46 0x6f21c5ca8d0716) (w 0x13e23b7c7330ede 0x1ccc5624be18902 0xe7e1cf854e97ef 0x156a610ca0d05d1))))))) (q (q (q (q (q (q (w 0x309628f81c70b26 0x30d64cd81891221 0x1daa394c7290e89 0x18723a2c1910e66) (w 0x1a044e94c3d882a 0x3c4084c478cfe 0x321e4d880130012 0x2ca2652c7350775)) (q (w 0x6e42f983431d12 0x1a44083846a9953 0x6241584cb3887e 0x239e4738b72997b) (w 0x4525abc17b16ad 0xb9a664c1011206 0x336e33386590206 0x127259ac1031669))) (q (q (w 0x11a2677c7810fc2 0x1d12683cd31075e 0x1d1615682af003a 0x18c60780730139) (w 0x1ba41f986169a13 0x206c4158a290bda 0xeac2af43f39066 0x2cb2686c68d0392)) (q (w 0x6fe1718a15037e 0x2f7250ac68f14c5 0x2cb61b38a638d02 0x343e4eb82871235) (w 0x1b626a9c57b0b06 0x35762db85bd0ce6 0x30926b4c28713ad 0x11e44c74d6b8d1e)))) (q (q (q (w 0x2cb46c2c9db1adf 0xf341e183c9190e 0x16f433a86d89b13 0x13941b04d8b8b6e) (w 0xb3c070846b16ca 0xa4434b883716a6 0x85c109895105e2 0x3686328864b0672)) (q (w 0xbd448d81030c51 0x2cd425e89f28c53 0x18a434b882b1452 0xce46d0835513c6) (w 0x368618d88988c53 0x12442568a090d96 0x1aac3b08513109e 0xd4c4f188bd09f6))) (q (q (w 0xce41e683c906aa 0x10c1d64dad9342 0x38408d85631b7b 0x2d4c59482cf035a) (w 0xbc41488697106e 0x192c3148dad12a2 0xce42dd83c90b72 0x34c6d089f08c53)) (q (w 0xb3c0708117017e 0xa4434b883716a6 0x11546d6895105e2 0x2d941b04dad8672) (w 0x84c1538adb0172 0x312c3d94adb842e 0x2e5416c846d0756 0x1a3421b866915b6))))) (q (q (q (q (w 0x16f43148dad1a02 0x16ec1e683c90786 0x2cb44ed8d890552 0xd9c1b18d8b13be) (w 0x37942c38d6885b3 0x19e429d8539131e 0xb642b28d53137e 0x276c2dd85b7041e)) (q (w 0x22f216cc2a9165a 0x163c2ad46298ec2 0x2cb60c481ec95b7 0x2e5633e8c6705c1) (w 0x19f406c8d9f1c01 0x156c027855898cf 0x35a61b18c669aa7 0xba216cc2d9126e))) (q (q (w 0x19dc36c4d898206 0x13da6d6c5b70b7a 0xf244f18d2306b6 0x34c44c44f7879a) (w 0xabc6ae89df0636 0x1e6c0c48aa7137e 0xa440da82cd14b6 0x296e17a8d9f017e)) (q (w 0x46c54e84771341 0x296c4a880ff131e 0x39f41674a5b8672 0x2544691c2f10522) (w 0x46c2b780e101fe 0x246c143806113ae 0xd8c1b3833914b6 0x35a449b82d91396)))) (q (q (q (w 0x3146d082ae94b7 0xb3c0708117017e 0x1a5c41b8b530e7e 0xbc41488d8b13be) (w 0x45a6c5c9cb0ade 0x377607a8da18192 0xa1c4eb8d8b12a2 0xb641b183670672)) (q (w 0x296c3d98d69126e 0x46c057811c9b17 0x2db40f580511bc3 0x25440da8b290f3e) (w 0x246c17a85771bba 0x99452d87b31b16 0x24dc16c89cb0672 0x1e640f54a5b9ad2))) (q (q (w 0xbbc0da8b291b17 0x99402881fb1236 0x362c1674de38aca 0x37ae14882ef036a) (w 0x1ecc07c8d7506c1 0xb246f1811b1bc2 0x272c19c82170426 0x1a946b4893705b2)) (q (w 0x38061b38a5b13b6 0x386607a80ff0f65 0xba402081fb03a9 0x1a843298e190236) (w 0x1a9470089510d0a 0xd9c1098a5b13b6 0x11dc4c74a5b85b2 0x2f74711c9db1c03)))))) (q (q (q (q (q (w 0xd9c08182df1342 0x1b6216fca5b1896 0x35c08e4e298cd6 0x296c723c0651c63) (w 0x357441489de9ca7 0x2fc06789bf1132 0x378c0f2811d0312 0x2a9c0da82650aca)) (q (w 0xb3c3cf8b6d0f36 0x312c070829105de 0x26fc017853c9bc7 0x1440c08189023a) (w 0x276c2bb8deb03ca 0x1e7c5b68de30d4a 0x246c17781b5059e 0xb7c4a882911ca6))) (q (q (w 0x99452d8c4b01c2 0xd8c1b383390b6e 0x35a449b82d91396 0x6d458182b0805f) (w 0x2ca216cc29105de 0x15dc68742df836a 0x1aac507453d8ade 0x296e2f38acc941f)) (q (w 0x2b362db85bd1c51 0x33aa581c7211c49 0x340406c88df1b3e 0xf341e4898f08ee) (w 0x16ec29d85390786 0x14e429d8de50b6e 0x276c2dd85b7041e 0x11e46434d0f9606)))) (q (q (q (w 0x276c1e683c30792 0x1aac57486969ad3 0xc3c27189df13c6 0xdbc28a84910956) (w 0x1ac23b8d010a2e 0x343c317898f1ad2 0xf341e4891b005e 0x2c0c4ed853d0786)) (q (w 0x14ec6338de495d3 0x2ba431683690a72 0x2ba62dd85b7041e 0x2542687ce6903d9) (w 0x6b40da8d6985ca 0x263c02d81eb1bc7 0xbd434b88370ef2 0x192c329867b126e))) (q (q (w 0x2c0c4ed853d15d2 0xf0c132828b0e5e 0x246c01783cd0792 0x2c0e33c89be95d3) (w 0x378408d81010f65 0x151434985a89bd7 0x386415386689c53 0x46c06c80d70886)) (q (w 0x276c34c811d1bc2 0x14429d85411c52 0x16f40f281eb0302 0x15cc2dd85b7042e) (w 0x3862714c91b13ae 0xb8c028811d01ae 0x6b448d81b512a2 0x22f40858d009ca7))))) (q (q (q (q (w 0x179c5ec84c70982 0x277c64389e30582 0x16a438b87230e16 0xf0c10b88f504ca) (w 0x15cc2a283cd0792 0x60429d891b13ae 0x25441718e5303da 0x2c0c71481ad036a)) (q (w 0xbc2dd85b704ca 0x26fc57489d70ae6 0xb0430e4b039236 0x1c2c64389e30bce) (w 0x207c34b89db0e46 0x2c0c5b687791066 0xf0c10b88f504ca 0x275c2b983cd0792))) (q (q (w 0x2c0e48d89bf15d2 0x1a0c6e284370c91 0x12f42608d011c53 0x23d413282c117b2) (w 0xf341e483c3042e 0x1c5c4ef85730a8a 0xb0638589e30bce 0x276c17a8b95126d)) (q (w 0x2c0c0358c870582 0xf341e483c306d2 0x26fc57489d71236 0x16dc2d4853a8583) (w 0x792581c6790b76 0x254417081b51cd2 0x16e42de86f70d16 0x34625cac9db0ae6)))) (q (q (q (w 0x30432084130e5a 0xad4156861d036e 0x1cfc514881b03ca 0x20dc41588330ef2) (w 0xbd400b8c870d2e 0x226449b81a30956 0xcc419586d7061e 0xf0c2de820f1aba)) (q (w 0x16dc2d683cd0792 0x19e448d857312de 0x187268cc5e70302 0x28a440d86e90a02) (w 0x179c2b9882b1066 0x103c28a45018d56 0x28a440d8a129abb 0x1ac34b882b1066))) (q (q (w 0x1aac4ed89d71236 0x40c6784a1393be 0xbd423a89371a02 0x321c280869705c2) (w 0x179c68c89df1426 0x2c0c0c08b9513c6 0xf241e1826513b6 0x15cc2a2802f079a)) (q (w 0x246c4df8ae913ae 0x171c54645018582 0x2c0e5478d009427 0x25425cac66d151d) (w 0x263c1ce83d51526 0x16b41328b951342 0x19b4160891b12de 0x26fc57489d70a02))))))))) (q (q (q (q (q (q (q (q (w 0xabc322879695d3 0x1b5a5cac73f1572 0x16f42db8d198956 0x11cc4c74e538cda) (w 0xf0c72bcc871cab 0x2c0c72983cd0792 0xf241e18ae913be 0x140433682c1079a)) (q (w 0x19fc37b4ae9937e 0x140457489e31607 0xbc2dc85bd0582 0x14063858b028583) (w 0x1bdc3448e011341 0x16e4017850113b6 0x7541724ae98b7a 0x47406b8dea9607))) (q (q (w 0x1c446b78c869ca7 0x16f428089db15d2 0xf341e483c30b72 0x3dc08b4ae9805e) (w 0x6d40f54e5b8192 0xe643ad4e5f85e6 0x1a4414d8de29cc7 0x378c72f89509bc7)) (q (w 0x7b40f58189126e 0x62416c4e5f8ada 0x2fc06a8951126e 0x46c08e8deb0206) (w 0x246c2b6826500a2 0x39a472f42d98582 0x35bc4d8806b05b2 0x246c2b6802f04ca)))) (q (q (q (w 0xf0c1e483cd1a02 0x89c00f42d98582 0xa4416f82ad067a 0x1dc455c8a05154e) (w 0x6243b989fd0a52 0x2b326b7c56d0a36 0x1c841b74e5f8e2e 0x397c4ef85c113ae)) (q (w 0xb9a72fc02f061e 0xa3c732c2e51b52 0x35bc4a88e5f055a 0x1dcc55389fd0a52) (w 0x146c2a2802f0426 0x1a0c57489e30ada 0xf0c1e483cd1a02 0x246c0c482d913b6))) (q (q (w 0x40c1714e5f8582 0x6b40da89511ccf 0x9940c48e5f03ca 0x246c160856d005e) (w 0xf0c1e483cd1a02 0x6d46f189509cbf 0x275c52489de9bc7 0x390c734c7210e2e)) (q (w 0xf241e68d011bc6 0x397c49b4e6b8786 0x246c01782651cd6 0x276c57489e30582) (w 0x13c0ea4e5f85b2 0x40c66d82e308da 0x246c10982ef12a2 0xa6c5814e6b8d06))))) (q (q (q (q (w 0x39a43504b03991e 0x39ac49b86711bc6 0xb644ed86831cbe 0xf241e182651a02) (w 0x246c2a2802f079a 0xb6657489e30582 0x1a92581c6851605 0x39a41dac671076a)) (q (w 0x15145818951036a 0x278c48d8213005e 0x2c0e13282c115d2 0x84c4ef8bf31599) (w 0x30c614d8c30959b 0xa6c1758da905c9 0xb044bd898e991f 0x246c4a881b505b2))) (q (q (w 0x246c2b682e11c9e 0xb861608b0313b6 0x83c6188c15034d 0xb84647829b0c96) (w 0x148c2a2802f0426 0x380416c42e18582 0x17042608bae9607 0x1c8439189d7190e)) (q (w 0x277c1e683c90786 0x39943298d670d42 0x99458189db0d0a 0x15b42a2802f0426) (w 0x246c16c8ae913c6 0x35bc0f242d98582 0x25440da82ef1607 0xb8449b818905b2)))) (q (q (q (w 0x246c160856d04ca 0x263a160cae913c6 0x1b4c28b42d98832 0x103c20d89b106de) (w 0x6b41788d6885c3 0x2ae45588aab0d2e 0xb8452b88151032 0x19dc33989370f5a)) (q (w 0xf241e1864b0ca6 0x391c70c42e1879a 0xb8c0f8811a8da7 0x1a5c17889510da6) (w 0x206c16c8a5683e3 0x2fcc49b81f11066 0x16f413282e10db2 0x1cbc01785b70426))) (q (q (w 0xf0c1e683c9050a 0x275c29e89df0bce 0x2ba44f182c1050e 0xb8c3b2811a85b3) (w 0x319c49b42e18da6 0x1a5c170895105e2 0x106c52b88191562 0xb641b4871d190e)) (q (w 0x1cbc01782650a7a 0xf0c1e683c9050a 0x275c57489e30bce 0xb664ef82c1050e) (w 0xf241e184ab1cad 0x16f42db86d7079a 0x1c5c3358a8f1342 0x277c16c89db05c3)))))) (q (q (q (q (q (w 0x88c17c878485b3 0x14a4620839b0776 0x282455c847d1a76 0x2054052824313fa) (w 0x292452d85c1102e 0x1eb45ec861d0a36 0x263c2b2859f0832 0xf341e483c30d4a)) (q (w 0x1aac2f3896f0b5a 0x1d9628a89b08737 0x1d920f8c1f1126d 0x10645ec84bd08f2) (w 0x276c29e898f0856 0xa1439782650736 0x179c1e183cd0792 0xb0414389d705b2))) (q (q (w 0x7c21cdcae913c6 0x295c40c8c671562 0x263c2f382650832 0xf24142872f005e) (w 0xa1c4eb83c3079a 0xda457489e30582 0x167c3fb41f18736 0x2942e089bf0a7b)) (q (w 0x2f6426084ff1a02 0x276c3918c870836 0xa14397826503e2 0x179c1e183cd0792) (w 0xa1c4eb8ae913c6 0x7c61cd82d90582 0x275c0f88571131d 0xab20f8c2c1050e)))) (q (q (q (w 0x62414881ed1602 0xb6634386f68583 0x4721cdc1810a75 0x9c1cb44ff817e) (w 0x36b23b2c11d0e5f 0x20664ef821317e6 0x292629d8de50a71 0x2dca52bc0bf13e1)) (q (w 0x3543d94ae98d0e 0x1ac0684b73818e 0x30c61e483ac97e7 0x744146862f1ce1) (w 0x26c403280630a2a 0x40c07b84790706 0x47408b89db08ca 0x16e4107836917ba))) (q (q (w 0x1a342dd821311ea 0x7c44e58c31131e 0xa343168dc2991f 0x194031810303a2) (w 0x83c08e811706de 0x16ec1e482130b72 0xbe0f889cb005e 0x45c01780f70705)) (q (w 0xbe61888f5191e 0x8c316c0c90705 0x30c447a802f1ca6 0x276c61f89b0805f) (w 0x30c64c7847708e6 0x272c01783ab1342 0x30c44e5402f83e2 0x12c0e84c3183e2))))) (q (q (q (q (w 0x156423681f30206 0x268434684370ac6 0x16ec10985b91862 0xbe01781f11396) (w 0x7c607b80c90231 0x16dc2de86750dad 0x323e21b89409863 0x12ac33a84371b99)) (q (w 0x36a655f846a9ad3 0x14a26d6c0fb0235 0x340a111c223044e 0x340e2dc85bd0d12) (w 0x296a6e1c10b05c5 0x194c1724a5b8ace 0x6d40c48b029bc7 0x19e429d4b038ada))) (q (q (w 0x176394805c9bcb 0x1eca394ccd70599 0x390c49b4cd780be 0x11b45dc81149c03) (w 0x74c027852e9c9f 0x13c6fc41d383aa 0x17dc3c288129bf3 0x204e2f58a8c8bef)) (q (w 0x6246df8abb003d 0x17044b083190626 0x395e35586c8803f 0x268272fc6830d45) (w 0x26c472f8e659caa 0x397e33786a50e46 0x1f8c3d9805f1bd5 0x12445f64deb91be)))) (q (q (q (w 0x37ac439827102ae 0x394c3978d589bd7 0xc6c21b889901a6 0x26846f5893712c2) (w 0x397c2b283c31caa 0xb844ef85c10a46 0x1122397c98f082a 0x1cbc4f14e53872e)) (q (w 0x246c4eb8bdd0e16 0x1cbe72f85990b2a 0x105453b84bd1c51 0x397c2b283c9131e) (w 0x39a62e086ab1396 0x211455c8c2f1a5d 0x34be28d883d1086 0x39a672a8e691341))) (q (q (w 0x1c2c4f1872113ae 0xb844ef872f0d42 0x397c34d8bdc8e5f 0xbc1b9469b8e5e) (w 0x1a6c5ef89b08e5f 0x1a6c3418e648d37 0xee473089369cd7 0x201c3bc8b43170e)) (q (w 0x21cc2a7805b1012 0x246c2078427036a 0x263c2d08637073a 0xbc2db85b913ae) (w 0x2d0e28d8e5f0aca 0x2cac10e841116fd 0x36fc30b8619141e 0x27f440a88531a76))))))) (q (q (q (q (q (q (w 0x1ea44008ab9183e 0x2d0c2e085e7131e 0x268428d8e6b1362 0x1a0c4f189cb12a2) (w 0x19fc34086990d0a 0x25bc2d6869b0cb2 0xb844ef8e5f0aca 0x26fc33686a0843b)) (q (w 0x39045074411843a 0x154434dcc1f10a6 0x26842f381b5073a 0x1a1434189e312a2) (w 0x159401784110cfe 0x167c48d82e113be 0x16444e5859b13ae 0x397c10e89bf131e))) (q (q (w 0x154468d82d08823 0xd4c6e14b43836a 0x2d4c64a8b4312a2 0xa3c5e9885710a2) (w 0x38a433484bd09f2 0x84c2de843703a6 0x19b42dd83cd0792 0x1aac34c859f1236)) (q (w 0x275c2f384731342 0x278c39189b10b36 0x272c4c784110e16 0x277c10e89bf0b22) (w 0x74e72f856505c2 0x2b1419c8d171629 0x84e187831306d6 0x13dc4a882ef1c01)))) (q (q (q (w 0x1404385821d86aa 0x1a042dc85bd13c6 0x397c2cc8bf31236 0xd4c58682e285c3) (w 0x2cd408184f908da 0x24dc1778951086e 0xf2472a89a11bd6 0x246c3408565079a)) (q (w 0x16645f989b1082a 0x74c17086e3131e 0x298c38b89df0b82 0x16544eb8591137e) (w 0x2f8c4a842e19cbe 0x1c84566893705de 0x74c72f85a11236 0x19c417789368823))) (q (q (w 0x19fc1aa86a112a2 0x74c2d083731236 0x13de01787211cbe 0x25ea2ddcb9d13ad) (w 0x6d426089f30f06 0x1a1434189511342 0xce427b89e30b76 0x263c17089cb06e6)) (q (w 0x26c42cd89bf1236 0x16845f9802f0e42 0x275c2088e5f03a6 0x13de5478e648823) (w 0x16ee72a87591341 0x16f44ef866b1a31 0x16ee2dd89b10b6e 0x179c3558d550dd5))))) (q (q (q (q (w 0xc3c2dd8d7513c6 0xbc1b983750672 0x26fc20882e11396 0x1402566ce5f0b3e) (w 0x16f44f1867f043a 0x352c620421d8b72 0x140601785c11a5e 0x14044df866d09ed)) (q (w 0x159410e85e70d56 0x104417089cb1cbe 0x2b345f989b11236 0x26fa0e9c5bb03a6) (w 0x278c72f859f1cd2 0x277c39189b10e16 0x335c439421d8e2e 0x9c4625811b1076))) (q (q (w 0x12f427c8bd901fa 0x87448d83cd0792 0x263c23989a1082a 0x278c2f387231362) (w 0xb844e584110e16 0x15940e9871713be 0x11cc4d08e291cbe 0x1c8c4d883c9131e)) (q (w 0x12ea0e9c2e103a6 0x8762248d5901a6 0x34c2170c0d3022d 0x1eca1e6c0fd1896) (w 0x104608d8c4b153a 0x313227bc05f0235 0x62415645018712 0x16f624881568b77)))) (q (q (q (w 0x3972024c049075d 0xab2439c51b0312 0x17c4374491b8526 0x12b45d84acd898a) (w 0x1cc6398880a961b 0x202e3bf81b30e59 0x2c56356847d0d8d 0x2ec635783130d91)) (q (w 0x12ac6184c4d951a 0x87e10f8a8c9863 0x2f4a66bc04d0759 0x29144f94d198d56) (w 0x1db63a1876c9a37 0xf4e36383d30c2d 0x206c4168a090b8a 0x1db40de4d2f9066))) (q (q (w 0x124405f8a66837b 0x299e1ce898e8edb 0x272c53385e70aa1 0x277c38e88189397) (w 0x1a3c0d689ca9033 0x275a175c2eb05c6 0xbc1b982eb0e4a 0xce41a9862885d7)) (q (w 0x310440789be8c53 0x1c941878e1913ae 0x18a41b9836b05d6 0xbae14d86ab005e) (w 0x268408188df0821 0x2cec6da42eb85d6 0x12542e285c716fe 0x275c36586c91132)))))) (q (q (q (q (q (w 0xdac392830f0652 0xce419e834306e6 0x1aac017896f0b5a 0xf645ff8c408823) (w 0x2a324e5c96f0b5a 0x263c3648d3b0b96 0x275c3928375061e 0x91c3bb89bf1396)) (q (w 0x1ecc1478645052e 0x3cc07c82cf05a6 0x132406c8c6f01c2 0x104468d86eb07ee) (w 0x25bc2d68c17117a 0x20dc5a986ab005e 0x28a4175895113fa 0x20b4504882b1572))) (q (q (w 0x20640e989db0d2e 0x13944fa88bc852f 0x240c3d94411897a 0x2f0a2d6c11b1896) (w 0x4043d987779612 0x268446f84110b5a 0x28a41758951052e 0x20b44158a091572)) (q (w 0x74c4ed88190d2e 0xbae1878a56852f 0x1eca40cc0270895 0x1c7461849038192) (w 0x272e3288a6492df 0x312c08b8c691205 0x36c5c84a6785c6 0x12444df8a671c32)))) (q (q (q (w 0xcdc4eb86cb1882 0x1cbc1b58725061e 0xbc10b820f0c52 0x28a44168a090d56) (w 0x25bc4ef86971056 0x83e0e989db052e 0x312c08b8a9d1205 0x83c4d081030236)) (q (w 0x85e0e98e22841f 0x3f416783451179 0x18c683462981c2 0x332439281150856) (w 0x124405f85130a22 0xf0c47a86cb13e2 0xf0e0e989db0792 0x226408b80c50b59))) (q (q (w 0x104431483c30636 0x254414882171342 0x2d4c5048a29041e 0x1a5c41b882d1056) (w 0x24dc4b789df0d56 0x74c4ed89b1052e 0x46c0308b72841f 0x38cc3d94297822e)) (q (w 0xa5c46f810116e6 0xa5e5f982171342 0x312c08d80611205 0x25445f986d3022e) (w 0x276c14b893705e2 0x83e4d8820f03a6 0x18da14bc02b0299 0x1c4468143c3884e))))) (q (q (q (q (w 0x83c4f182171342 0x317c4eb420f9362 0x16dc2dc898f0b0e 0x26c40e989db005e) (w 0x152a017c20f0aca 0x179c5e9820f8c7a 0xbc0e98d84842f 0x146c12581e8805f)) (q (w 0x1c1460541d38312 0xf2630b89d48497 0x20e67e832d0105 0xdd20edc1db1555) (w 0x2a32208c32b0e3a 0x157a2d6c3a10362 0x5ec10c45b7839e 0xb9c174834b06a2))) (q (q (w 0x6467645b9805e 0x1b4e3598cb48c53 0x62414881830a85 0x17e428f8da48a87) (w 0x51441047058b1e 0x1cbe189891a828b 0x1ece383871d1371 0xad244cc05103d5)) (q (w 0xb6245ec183062e 0x17e456d48f58bf2 0x1be2481c6870a3e 0x154248dc68b06aa) (w 0x3940564937836a 0x179c0a240ad8242 0x8940f640e58dca 0x11e0238258828b)))) (q (q (q (w 0x14e212cc65d0a71 0x39c62446e58b1e 0xbc5f8836e92a3 0x1b9628f86e492df) (w 0x8624c7c02f13f1 0xbc2594219805e 0x26860178a408967 0x20e24d8c02f1549)) (q (w 0xbc5a24839805e 0x275e0178a6e937f 0x2d824edc02f1635 0xbc5fa49df805e) (w 0x27e60178c2893c7 0xae2520c02f17f5 0xbc3fc42b9805e 0xfbe01783ee8ff3))) (q (q (w 0x3232533c02f18b9 0xbc6504a6f805e 0xc960178324954b 0x2256dc02f178d) (w 0xbc5fc4009805e 0x2c6e0178bc49613 0x8b259dc02f1799 0xbc607422d805e)) (q (w 0x3e017800e968b 0x25ca009c02f0025 0xbc6894973805e 0x2dce0178ccc96c3) (w 0x34825e2c02f17e1 0xbc23f4bc7805e 0x2f360178d7088ff 0x21025f8c02f1905)))))))) (q (q (q (q (q (q (q (w 0xbc59b4841805e 0x2fd60178c5a966f 0x380a465c02f1195 0xbc5364bf9805e) (w 0x2cfe0178b3e94db 0x2d5a5fdc02f1a11 0xbc4734b57805e 0xbe01781be91cf)) (q (w 0xae20dfc0f30f99 0x2440e4bff8e4a 0xb9c0238162981f 0xa6c07d835305c6) (w 0x30a663187f0808f 0x2dfc546833b09b1 0x2c266928b0889b3 0x24009800f0fe5))) (q (q (w 0x1c4438789b29863 0x316e193898e9893 0xdcc1ba832d131d 0x303e0078c0e98bb) (w 0x9f44c74c5f8026 0x277a637c36f06ea 0x30a2641c19b1146 0x5f4003800d02f6)) (q (w 0x1c41ee4c298022 0xf761918a6c80e3 0x323600480130f8d 0x32864c78a6d06e5) (w 0x1c1c637832f0646 0xafc35d8e7e996b 0x9d41998a6d045a 0x19dc19584110492)))) (q (q (q (w 0xdbc1a58a6c857f 0x29b45e4433386ea 0xcce1998323154a 0x58a208c51b0a51) (w 0x24607c8091060a 0xc1636586410559 0xa225e4c51b0a55 0x17042964289884e)) (q (w 0xc841968ca09993 0x9fc10c4ca198de 0x30a44204ccd84ee 0x49609283ba9083) (w 0xba614c4050de9 0xa8c50a402f87de 0x32360078c8c99db 0x25a21a5c34b0431))) (q (q (w 0x3662332ca150cca 0x1c7415f4969838e 0x33f60308d42857f 0xdbc1ba827d1341) (w 0xc8c5368a6e9a07 0x1c74681cd03065e 0xd2e1a8834a9a13 0x29b40e0806103f9)) (q (w 0x344e2f786ea8383 0x1a3c6f487ff1849 0x137c2748c5e984b 0x350e11282ac9a43) (w 0x2b3a6aac725166d 0x18626b8c3530e4a 0x165c3324d858bde 0x173c33982588ccb))))) (q (q (q (q (w 0x322212ccd630b3a 0xfd42af4c898672 0x36d63ff855a87eb 0x5826e1c7830aa1) (w 0x36f410141619c92 0x1ba46d889329bd7 0x65c4024db197a6 0x38065198c40900b)) (q (w 0x380e07980f91551 0x250a2fec5fd0ab5 0x145a70cc41f0846 0x13a44a14e23884e) (w 0x395630186369c93 0x30aa72ec0611551 0x167429d4e5f8bce 0x3cc3f84e618b9e))) (q (q (w 0x35f60308d7c9ccb 0x1f3a5aecb5d1741 0x1843e64e6980c2 0x2bec36b4e6b80ca) (w 0x333c6c24afb92ee 0x168438986a49b0b 0x123e340848e9cdb 0x39be2f581b90a95)) (q (w 0xdd2509c5c51425 0x12c40094e75845e 0x18f41ec4e778946 0x39e612386ea87b3) (w 0x250a73fcb851509 0x303a740c4dd09ce 0x37aa251c4a31cee 0xa845068405199a)))) (q (q (q (w 0x19960e38a150cca 0x1d6a0dfc0f9037d 0x18141d64a15873a 0x192c32b853e981f) (w 0x37ae07c8e64999b 0x399607c80f30f9d 0x75a5fecbfd0705 0x39de1028201049e)) (q (w 0x1732627c59f189d 0x2d0451345cd8e62 0x289e2028dbc8e63 0x122c42c868702c1) (w 0xf8472c89430d7a 0x13ac37d85130a2a 0x3d4174416186b6 0x3d407f88268917))) (q (q (w 0x3a0e336869e9b7b 0x3a1e2d085991399 0x3a260bc817b03fd 0x2e82745c59f0d49) (w 0x6ec5fb4e8d9456 0x5e473088f897ef 0x3a3e55c80349cc3 0x7942a1c1870a85)) (q (w 0x1e6416f4e9184ca 0x8b23ccc33903d6 0x1a046b3422d84a2 0x16542cd89ba84a3) (w 0x252c2cd89529d27 0x1fd43bc8e8e9d2b 0x146c0c485290ffa 0x5cc4c74e8f8522)))))) (q (q (q (q (q (w 0x302a74cc6f91d2f 0x302e35b86f70812 0x1cfc45ec8bd1219 0xafc5e58b08921b) (w 0x2c2619587170cd6 0x1bb42f785ed07b1 0x27921ecc6d30dde 0x157a5e5c9c30afa)) (q (w 0x193c2ac404b8096 0x3a7617a80d09d37 0x80a74fc1e3121d 0x271a556caad14da) (w 0x181c57447c58f8a 0x26cc2bd89aa8c0f 0xd2c07a883895d3 0x245c2c489cc9d43))) (q (q (w 0x2d5e5ab8aac9d47 0x3a9655c8a29042d 0x3022753c0fb0279 0x36d42af425584aa) (w 0xcbc4c786069b6b 0x3c4134607954a 0x37f2754c0130012 0x14745e34dfd89d2)) (q (w 0x3aae1788e3a8a3b 0x3082756c5d70431 0x15b42084c218d1e 0x2924117853a8823) (w 0x19cc32a865718ea 0x3abe2cd87130b9e 0x36026d1c58f1b45 0x25da3cec2df0f3a)))) (q (q (q (w 0x204a4bbc6d707c6 0x60c15648138bd2 0x3ace02a81ea9d63 0x320275ac05f1551) (w 0xa6c4074c818056 0x37ae07d8dea9d6f 0x238a6d9c66d1b65 0x1c4442c48e38ada)) (q (w 0xa26033828890b3 0x33fa730c17f1cc1 0x15bc63c4cff8d1e 0x36a63488da898f3) (w 0x2c0a02ec7b500b9 0x159c4394b0385de 0x2b621880ac90e7 0x2102218c70f11a5))) (q (q (w 0x4475048418592 0x231e16488c691a7 0x7a5fdc00717f5 0xbbc6b7401f85de) (w 0xf3627283cc9adf 0x2424b7c71112dd 0x16bc509400b8016 0x58638881608123)) (q (w 0x8fa409c5b11025 0xd6c041423f8372 0x284e2b68e8e8107 0xd2332c5970cc9) (w 0xdec2d640358312 0x16b60b28b5a86f7 0xe5a2a1c2ef0a85 0xf9c35285311b9e))))) (q (q (q (q (w 0x12ac36b86590892 0x1c543358bdd0caa 0x19ae3398e608a63 0xb7a38ac56b0f51) (w 0xf1c00542df85de 0x20e38780828017 0x1e7201ac2ef0069 0xfec2ac479d85de)) (q (w 0x162c2bc89cc8f53 0x1b7435d8eac96b7 0xce416f46bb8db6 0x1ae42508afa9cc3) (w 0x2ae45b680349d1f 0x3ab61a28a1e9d43 0x335a724c4df1c91 0x35ac6f48665080a))) (q (q (w 0x2d4c60f87288ccb 0x1e7a394c7db0fae 0x236448747d79036 0x15bc2bb891c99af) (w 0x335c2c089149bd3 0x35ec74f4cd791b2 0x8bc5244d7b83c6 0x274a74fc51f1b46)) (q (w 0x262a75cc9c70ad2 0x26ea2b4c5810ad2 0x15a62b489890aea 0x5fc48285f918f9) (w 0x97c6124c7d82f6 0x26442b7898a984b 0x21a655388689d77 0x222275ec6b90dad)))) (q (q (q (w 0x3afe2c785cf1d3e 0x291a708c4b91c21 0xb42254ec18c0e 0xdc613d83709d87) (w 0x26e2762c1cb0431 0xdd2763c7190e06 0x250a116c36f045a 0x158a764c4a5096a)) (q (w 0x282a69ccd3907f6 0x212a505c1c70d1e 0x35aa765c51f033a 0xf9c2244c25984a) (w 0xc4418b8ac49d9b 0x3b461ef83969d9f 0x158a5c5c0cb1715 0x10e427d4ed387fe))) (q (q (w 0x3c00983809dab 0xe541c88ed7879e 0x3b6e1c488d49db3 0x3760c4818301b9) (w 0x262276ec71d0459 0x2d7e5af89910afe 0xb24058829101b9 0x2e665cc839681bb)) (q (w 0x3b7e1a181af1651 0x2042676c0f519d9 0x3972770c0c901ae 0x22c04e4e5d80ca) (w 0x3b8e13c83728117 0x392077c0ef1955 0x33dc16786ed08b6 0x150c399833d0d66))))))) (q (q (q (q (w 0x116e14880ef1452 0xf3c1c283811281 0x108400780090026 0x12ac28b88230dfa) (w 0x2ecc15a47198e32 0xd2c41c4bb391aa 0x30406187329957 0x7b458082b49dcb)) (q (w 0x46c08b8051017e 0x3b3e7728ece9603 0x16ea772c6731b45 0x3b3c65e4ee78522) (w 0x8f6061823c9dd3 0x1294775c4390891 0x3243f24eed8cea 0x32f406180349ddf))) (q (q (w 0x1e7c5538b6d183e 0xd617782910f36 0x3a7a778c3fd0c6d 0x199c1724e9f8b1e) (w 0x23f46e34ef38cb2 0x82c10683609b8f 0xcbc4c788e69deb 0x3bde17780d091cf)) (q (w 0x1de439f86291979 0x62450984110ffa 0x284e0da82910ada 0x1dfc13980570e59) (w 0x3bc76f8221067a 0x284c59481e90532 0x35bc581856d006a 0xb240588291036a)))) (q (q (q (w 0x30e42dd40578312 0x2e1a61cc2911426 0x385277cc97b1736 0x3b6225cc6750972) (w 0x9666b182590d72 0x261a468c38911a1 0x4dc65e4e1588ee 0x2a945e38e54826f)) (q (w 0x13746f64e558646 0x3bf60da897a9df7 0x321a35dcaa50d75 0x96477fc4a5096a) (w 0xa1c1be8aa49e03 0x3c0e1ac8dd886fb 0x2400983851281 0x13744b98ed9079e))) (w 0x285c2ed84ab1c6a 0x12e7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(5,999912927401312391),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(15,37783101291044110716018729),(16,62871669684270893469147278),(20,125355601207437),(23,9408663730893022838934),(26,93997782959210404992327709),(28,13208337187768711176199),(29,130868802688602808906743815),(34,122607224676495),(35,999899734738272415),(36,126457663250575),(37,74357498236005667501695111),(43,172882053737968192425371738119251415080989),(46,2656412220204165152772),(53,15099961385),(56,1052281677784264068520481103889),(59,8117490733720443977873),(62,544759511306613043529272934533),(63,108313439240333),(65,77078097884006441846825117),(69,6494042123604541374599),(70,7010550965365929853073),(72,309519165997544756919495245870),(73,1153054011597389999),(77,3547423),(79,1153056756819443887),(82,314474553079800153585719410768),(86,129660504112334830194294803),(88,1491011),(102,1098993770954137747),(104,11274756136),(110,3456759799952352037430425803351889702669139972),(114,8377635460247446709232008524611634),(119,93694961005834405560000519),(134,968374537145360519),(146,1010191111469124477347149619227),(149,9445818463007429755049),(154,1098993767732551813),(155,6247232240250835160568904196268059),(158,140749770711190),(159,3166850113202627131669033295454382120826470417),(160,132506252443856),(162,732893450322704616687311069192),(168,17181909175),(171,314474553079800153584981114928),(172,136903963369620),(176,9408956502255955337336),(181,711654512695975969),(183,218259904036963),(184,136904097587350),(185,140204712960173),(186,17114833145),(187,140200014921878),(194,2535603289261842429467073706270749),(197,107598382910851807147368453),(200,10773348923201055662084),(209,810742502202318980),(210,1026919682631073957),(211,1026915284316102788),(212,1026919682362613892),(213,1026919682631049348),(222,262474118076930293647676858374),(223,1134994527406293116),(224,6862977018274482765959),(226,990907377279729725),(232,819750800968704134),(233,4828598669014896731004698670680720785988198438),(234,1035923583082487942),(235,1035927981531652230),(237,886398317425758372751909134373),(241,131949516365865),(243,134154512662661),(247,15033868457),(248,14429610120),(259,1148550411231920335),(260,38085074311364760144543774),(263,13208422760010325221414),(264,633902378359595187678180262094),(265,8838937844706456308254810157446419722999414005042991549743142),(267,945894393560867997995703713830),(268,102266259734690),(270,623997044435122703362938208452),(271,2150158270771006118243477641109550),(273,13134550210374361653293),(278,9445872510600199241890),(284,16376283269),(286,93091014604860055328366597),(287,886458763716739079472035536943),(288,9003060562145381228692),(290,11437233557518980341775),(292,140753663131817),(293,9408979023552627589310),(294,126941269622481847775969294),(296,16980582631),(298,8560329707621518287023),(300,77380587593330983257620649),(305,1121527164670107874),(313,33853833920188962826453008),(324,1085491216597000332),(331,8117454704923425013893),(332,11437373169657520111635),(339,837769598330101906),(348,1153054008040399010),(350,103366241058964),(351,1139534412930949282),(352,2109620680803662948188856632287240),(355,1139547607070425236),(364,9445881521099197178046),(365,1153061708783009975),(366,16711950519),(367,11437445230550093045801),(368,1286294),(369,104465886920854),(373,6973540362734121967669),(381,130870721258093759498174490),(386,940927521757099717952000139300),(388,7708078289670069414946650274046002),(389,134155788238981),(402,1139514621721690274),(409,1153060605110067362),(410,309521886228293921513503588400),(420,1103502867602579604),(421,105015642783906),(422,123708817047700),(431,1153061707843035311),(440,1153054008510218415),(443,136903963369629),(444,9445818463007429746864),(445,17614360255194815450199064448174727207),(446,5192923329041194570882719658877090),(447,140754468610253),(448,887298196832829572),(449,896305396087570564),(450,950348591616016516),(451,124804368744580),(453,32519615815150316170870776291770212797987491790892),(455,1459208065542299652),(459,125358017388676),(461,9003074085041039228965),(463,108202698242201285311119367),(467,122060220784775),(470,117661570228358),(471,126457663250566),(474,140754199945384),(477,15053020595190753755202),(479,923326993851793540),(481,77380144857966263972266129),(482,932334193106534532),(484,111230030337156604477898832),(485,986377388634980484),(486,1040455223410442399),(487,119860593524899),(489,7708226811039982178460666365280333),(490,172884213875445638383925584918761343156265),(492,34897321296802865514502310159146617903784384561183),(494,1139514621453213858),(503,1148522920622260386),(505,113945944521174806136946767),(506,74357498236005668575559814),(508,128452427041132916653998094),(520,13134568225872583925796),(523,131947905556497),(532,594278926303858340644437196936),(536,140203907276969),(537,2109620692288900960889202582781972),(538,1787978535861379090),(542,140202431144134),(549,14765555860),(552,14362288225),(553,1153060608667254932),(557,2531914614652254937633266160316485114300921305664575389700),(560,69521167678161807717236870),(562,14966907031),(564,122060220711062),(567,12282224788),(575,140203907260578),(581,1107986125593821331),(582,1108007568553951367),(583,136905574113449),(593,68010231742057156204273716),(599,990907379360178324),(601,1153045213625245893),(604,140754468946077),(609,1144031963700273247),(620,144295676237479092629783422816950273032236),(635,10067517575),(639,1114133),(640,9932873797),(645,1117020816129425449),(654,77380587593330981109899426),(656,15436906723),(663,118210789040263),(664,16980582625),(670,136904567349417),(673,421971238626495623837783361260723659489286),(681,77380661420841874503426226),(686,1071984270166769830),(688,125906229469331),(692,126459139006569),(721,120960373399685),(726,389300641935232441916208542080267184160785),(731,74357498236005667501957255),(732,1107986125593870486),(733,93091014622876103306788905),(734,547207885371105830547598475312),(737,93696436884972440863948831),(742,277331515939669825596911108140),(746,11363865418738669363250),(750,633901773896676373163666931885),(751,1080994217999302828),(752,1135039063399170220),(753,1135037413527748780),(762,14462751817976295047214),(763,311994743918519647700338982956),(766,74357830281905344559308966),(771,1148557008704086178),(774,1080995317645164718),(775,1144046262788145326),(776,633902075796053850299794063534),(781,5571511255235857735735),(786,14429708436),(788,89464347826474012186419205),(790,896305396288897156),(792,9076870068535266418886),(804,74357424408490929508958342),(818,72846304058985436283216034),(821,1139536611148849264),(842,14429905032),(845,108510537836082069515411559),(846,16980263069),(850,17181909224),(851,12950091770787864870978),(858,7261870194180952373618037546737702),(861,77380587606848379209236642),(864,1144052860663316666),(870,73752887527039391577047172),(872,1108007568822427798),(873,1720444882952609823),(878,1153060608667254972),(880,134152566751389),(882,9003096605238333579460),(893,1153061708313116862),(894,140754468872411),(896,108203546837467422882455593),(898,1148550411634647238),(900,16980304029),(906,13208364209366677250121),(908,16980517089),(916,849258302821425414186044153894),(917,1906761925468508367274303178326035),(918,1787965337157812228),(919,11363757331797856657444),(920,633902378211768997221594579055),(921,1823994134176776196),(922,1842008532686258180),(923,3514711),(924,126035128795207673676472340),(925,103670074928321627548999702),(926,3514653),(927,3547445),(928,9187541525778134745284),(929,1769972931565568044),(930,419244492735331102007930362238493387800582),(931,2023557),(932,7896021713497137275014),(933,3547409),(934,128452426897000134244352014),(936,2474681780119004701627357191184404),(937,1116992766971650089),(938,138548465336372),(939,17114800372),(940,17181909207),(941,13208440776058035019846),(943,3514655),(944,14093884498192089202719),(946,125358017388692),(947,3219749),(948,1121530463003271337),(950,125908175003669),(951,252559716987521837668862312452),(954,633901773896676369315980345541),(955,14429888645),(956,3547433),(957,126035017979635242799349786),(958,126941712344346214680379418),(959,1783483730447679532),(960,14352044320389790793794),(961,3137895),(962,1842030525603495980),(963,2089338279360887753966861708214294),(964,14942340130748496445506),(965,210015244607582),(967,113260906135695),(968,92365487005736),(971,108202919607636519910301769),(972,31737428024996221322945990795324604424),(974,314470925933343354736255344681),(977,2576175538829575279709225532833823),(978,15302303891),(979,1878068121400131634),(980,74357719601440902302277839),(981,208915598762076),(982,1026940575633997924),(983,1144032512986611838),(984,3318085),(985,141304223744096),(986,67),(987,136904768790711),(988,1720444885033402430),(989,3481929),(990,1121500773102297238),(991,16712081577),(992,118210789040294),(993,80273342496875),(994,9371972902526926135401),(995,756685010740740136),(996,1026900988382969956),(997,729663412976517192),(998,1134987379439861884),(999,1143994578694602878),(1000,3383639),(1002,3449175),(1003,3023159),(1004,732891939054749636707565772838),(1006,1153058409375260853),(1007,1153045214095081631),(1009,12147892357),(1010,1080944183911415920),(1013,3514721),(1014,963850593599782998),(1016,819735405523927094),(1017,1035908187637710950),(1019,16712007895),(1020,105015844151461),(1021,3481957),(1023,1144046262788087982),(1025,1143997327339405366),(1026,9335097462319832473769),(1029,17613609726801645310645872814238875652),(1030,2271899778577775274351287710793772),(1031,125906229543045),(1032,1008886589873487968),(1033,279808000370424893023302664236),(1036,120956212289669),(1037,3481969),(1038,810728206269186100),(1040,1860053722890649650),(1041,140752589652175),(1042,1121499673590669445),(1043,80273342496840),(1044,93091900048575593386844180),(1047,3121529),(1048,1121500773102272671),(1050,3088737),(1052,1040435979809554582),(1053,1121522765482082451),(1055,76773726359070265446875294),(1056,17114833079),(1061,1044961022799282309),(1062,14094467253),(1068,1148555360443572383),(1070,14093884498193632993367),(1071,1103508366972870824),(1072,117659019255848),(1075,1108011966600462519),(1076,1032474637598514405937420509204),(1081,107599010140683813456879657),(1084,9298239956233342033961),(1087,990891434696556676),(1088,9003042556542897651821),(1092,9335137994716412084412),(1093,136904298971344),(1100,89465565527763906139070502),(1105,1153049059701104804),(1110,136905372737705),(1111,711649014467035166),(1118,419245489656327940694835022077740082954246),(1123,7932991765037983121540),(1124,14056855885013754445856),(1125,1139534413065109649),(1127,70428452356703584127434902),(1128,107601666449312979251273769),(1129,127005875339411),(1130,1032473428561865710277509947433),(1132,125352446599209),(1133,1153060607928934588),(1135,14429888659),(1137,13134545706772720951337),(1139,9408979023553701060770),(1140,419245489656327940694835022079388746301444),(1141,126455112474729),(1143,1026920232789540996),(1144,1153054010859307153),(1146,9445881521099398504638),(1147,12148088965),(1149,314474552489409743442361442333),(1151,131956697145449),(1153,1148550411634647206),(1157,16712081639),(1158,589386673116797172426522325793624188682246),(1165,1153061709118423223),(1172,7708197100478707265419444872511524),(1179,108202919607636518030991401),(1184,139103322128580),(1185,1117012568181407864),(1192,11437373172956122243091),(1198,1116993323036344440),(1200,37783101282014371540017193),(1202,8560329705973257527462),(1203,140200014823574),(1204,1040435979809603753),(1205,9482747978302466326696),(1206,14130485214428430483478),(1207,9408852890874270728340),(1208,38388007003766291043885087),(1209,1148557008570163406),(1211,633901773896676373164203933905),(1213,13208332683068834390054),(1214,1108001519562055830),(1215,9445872508401713160340),(1217,93696437038111870624899103),(1223,140200551743650),(1232,105014904504479),(1240,76171182117838041390874757),(1247,1153018272503029917),(1253,1108020213608800415),(1259,633901471333153050184327233708),(1261,623995533130310267332200071364),(1263,103915996954786),(1265,103915527094429),(1272,4464580473187998277652),(1273,1720444885033271358),(1274,14093884498192558907423),(1275,126458804101254),(1276,1153022121733275805),(1277,140202833838288),(1278,3416421),(1279,279807698323500494243930701892),(1280,1148536116574019782),(1281,7261870192367526602085860060217366),(1282,3383607),(1283,14093884498192760234015),(1284,3416445),(1285,70126220951341721758015622),(1286,1071984270166614182),(1287,14093884498193834369086),(1288,1153061708313116883),(1289,32644797613768524266119209),(1290,108203546837467422882717769),(1292,106692389477358200485765142),(1293,92368977051688),(1294,11437260579666835972118),(1295,93694961032856553415680031),(1296,1153061709319864540),(1297,1148539965200285846),(1298,17114521759),(1299,131406002446473),(1300,3383679),(1301,3137917),(1302,38388006895683748747452445),(1303,38388006873161902319960095),(1304,633898146676441616215547707565),(1305,3121521),(1306,309521886228302930912586989648),(1307,14429905059),(1308,1040432131183132807),(1309,141303955292256),(1310,9445872512251077689564),(1311,9003038032051945513128),(1312,1153054008375787679),(1313,13208364209916567396422),(1314,210564597743672),(1315,1148557009576755388),(1316,604186074354943536044875022504),(1317,1153058410180100168),(1318,141295700902008),(1319,963862685744177192),(1320,2576175533993503016825790451154975),(1321,140202833854684),(1322,140202833838239),(1323,5497674726698989838389),(1324,215420307399721715249061290004),(1325,38388006967746293205024816),(1326,11363739315200122454036),(1327,15827743316089871400992),(1328,968378385771675798),(1329,17181909223),(1330,1108009217821393055),(1331,1153054008375959714),(1332,14765670581),(1333,9999646748),(1334,102266461036706),(1335,1153018273174143135),(1336,136905774579798),(1337,92368976379944),(1338,9999810612),(1339,314473646385435442613838397520),(1340,12148162724),(1341,136905640345652),(1342,12987512183940916576288),(1343,12148088979),(1344,136905574121655),(1345,1108016912255041711),(1346,13221675141),(1347,139647976980532),(1348,1107986125795221654),(1349,1098981675319574661),(1350,262470492037476332793191841836),(1351,140754200461527),(1352,139103322169492),(1353,140754200461495),(1354,1107986125593690175),(1355,1035926876180766772),(1356,128104447385748),(1357,314474553374930038865850195999),(1358,118209782030471),(1359,77380661380311127124476073),(1360,2150190453584585897409895756611588),(1361,1098981675453816980),(1362,139100905914530),(1363,3416373),(1364,1116972980930379896),(1365,13208364209916567396390),(1366,1044937379474096264),(1367,1153060607592603709),(1368,3449209),(1369,1040435979809628310),(1370,8597151127729539006632),(1371,1013428126947205270),(1372,3383655),(1373,2941285),(1374,1720444882952871998),(1375,116010759012502),(1376,13171443699621292458022),(1377,1107986124788383795),(1378,1819512527466643500),(1379,1108007568553951415),(1380,9371806280889343991966),(1381,9371954918370355814558),(1382,14093884496543895789647),(1383,140753663148201),(1384,314474553374930038865783070751),(1385,9076834030390988685446),(1386,118207634505758),(1387,83021986971678),(1388,703187724824897537175839735820),(1389,1153025970359517329),(1390,17180385341),(1391,8855473082259450224692),(1392,314470925933343368481358725158),(1393,140754468339869),(1394,1040445326731427912),(1395,3121461),(1396,8855464099249048592480),(1397,309521885637763895933809229853),(1398,14020097521897922011165),(1399,1157562007794188374),(1400,1212425),(1401,106389051217826614903808017),(1402,16712122600),(1403,2089209),(1404,118209782136967),(1405,633901773896676373164203974876),(1406,3121463),(1407,314470321470415540720478142508),(1408,371413446070785582392838266916),(1409,38387195256937462955900969),(1410,8781695141208259084471),(1411,10537205893),(1412,1139547610023370914),(1413,16712007911),(1414,1013428127618293917),(1415,1693419987928547369),(1416,3449161),(1417,9445881522749001547998),(1418,1711436585126060123),(1419,1153054010859307215),(1420,9003042535651304448173),(1421,1153024870982107281),(1422,1144039658134380649),(1423,1724947384947671100),(1424,111527244034444843116969992),(1425,125352446664809),(1426,11363464596172743024676),(1427,314470926191642825358326612016),(1428,11437260579666835972134),(1429,1720444884026613847),(1430,732891939054749636707565772808),(1431,1711437685778645084),(1432,314473645684224953690660061215),(1433,314474552489270129104798400543),(1434,14899929271),(1435,1153054008040243357),(1436,8855464076159572877366),(1437,1153061704957182097),(1438,9445818464106941382829),(1439,1013429776952729733),(1440,1148555905367113890),(1441,3992255381550085614448602153536274507959255081),(1442,102266460979345),(1443,950367834143244420),(1444,1080989263283986504),(1445,14020088513049064480837),(1446,389300641935207681905832873525591345864708),(1447,1098981675453816996),(1448,130870057148278909912268808),(1449,3547447),(1450,1098977826827509908),(1451,8560329683981280026760),(1452,77682671415708311308050484),(1453,1080990361453142057),(1454,7708197100478707265419444872773700),(1455,131956697014313),(1456,9003038048546163638420),(1457,5192923331761572848966106965835986),(1458,1148541614467727510),(1459,79172421296209),(1460,1026919679208005684),(1461,1720444882952634419),(1462,3481897),(1463,12752126013),(1464,9372026932528314458153),(1465,9408947495606255190178),(1466,11437233557519181594646),(1467,134154512662621),(1468,134154512211989),(1469,810710061843882036),(1470,8855256897381701705751),(1471,2576128490155799620174094440783916),(1472,8855148793948214386743),(1473,38388006873161902185701407),(1474,963870386419851397),(1475,732891031327367257607480066056),(1476,1108003719926767639),(1477,990895282786115731),(1478,1711436584052031539),(1479,129359674799147903906914324),(1480,125908846542981),(1481,9371909852130196578344),(1482,589437683133670394063408502183974790406164),(1483,936828446616682629),(1484,8412652158497456267406),(1485,2941225),(1486,16712122609),(1487,1228821),(1488,14020088513050473963612),(1489,135254830145686),(1490,314474552489270129104999727135),(1491,14020088513050473570349),(1492,284377893859581741964303672503540174671538277199265798),(1493,8781690634858913120422),(1494,136905708339381),(1495,314474553079800153585719427120),(1496,1711436585125765173),(1497,69292256807171717672991369741520412708),(1498,1013430876867518663),(1499,134154848600212),(1500,126457663250569),(1501,824257697989820468),(1502,7221300422609028972431230869209108),(1503,9445818464106941358256),(1504,309521583996821001808432791588),(1505,14430011573),(1506,9408852892523538170004),(1507,132503634845858),(1508,13134550211474074664996),(1509,9150666049822886010953),(1510,1148550411634221218),(1511,1121524411662123108),(1512,1153054010859249871),(1513,14093884496544566927454),(1514,12987503176741796053024),(1515,1121530463203934262),(1516,314474553079809160784370073648),(1517,8302039248048467902494),(1518,17181909238),(1519,16712122593),(1520,9371954918371362455710),(1521,16712081591),(1522,9445813961054250926224),(1523,136905574064343),(1524,1108003719927611575),(1525,9076811512392852299974),(1526,14765711541),(1527,118210789040275),(1528,139104395649186),(1529,15100870713),(1530,1153010575720292497),(1531,17614360195764928077432756408097587204),(1532,633901773896676362166604251298),(1533,837764648178663557),(1534,74356280534697629862477956),(1535,1085491217536819362),(1536,68916889132202542184505492),(1537,126035128867289459990429732),(1538,13208337187767704928294),(1539,945862965953724135466091339807),(1540,8781695141208258961583),(1541,9445881522749001294014),(1542,1153054010859167901),(1543,9408915964910768808070),(1544,74357424422001728390611081),(1545,9076843046387410083975),(1546,134152566751365),(1547,14093884498192089145375),(1548,10537320584),(1549,128150822743997068924469279),(1550,1153045214363574429),(1551,3481959),(1552,8781695141205171814550),(1553,1031448023820116116),(1554,76775645023141754001875113),(1555,16712007905),(1556,77380661420849020725223623),(1557,13208422760010325221446),(1558,74357424264358147099336872),(1559,3449189),(1560,1035947774888738918),(1561,9371765743541136334889),(1562,8412679160296561352741),(1563,7932901679850289528979),(1564,419270416474529977786601226243887751143465),(1565,12282224661),(1566,111225344864159682557190192),(1567,16711999713),(1568,14020088513050473963580),(1569,9372081014208897974367),(1570,2535603290470878943056945564057636),(1571,136905774579814),(1572,141304357847136),(1573,1228933),(1574,517249969098023311461261407400700556984364),(1575,136905708314793),(1576,16711999717),(1577,140754200436967),(1578,136905372786913),(1579,100616455241791),(1580,1107986125593763990),(1581,1148522921024987298),(1582,1153061704151875741),(1583,981897982156111924),(1584,140204712845471),(1585,140200014921894),(1586,103366240837765),(1587,1540277),(1588,1368199),(1589,7895855044022208176169),(1590,77078171589914098054824056),(1591,1153061704957239458),(1592,126451958226985),(1593,100063679012918),(1594,9445872513900143747260),(1595,117659958976566),(1596,111225861422538290866479152),(1597,1080981565830127687),(1598,1085495069048594558),(1599,11437355158557612761110),(1600,108313439338637),(1601,77379812776014699077902498),(1602,16980582583),(1603,1008926177124515936),(1604,12616982577),(1605,1080943080238358569),(1606,981897982156013608),(1607,139103322169540),(1608,314470019275912684102266372134),(1609,108202698242201285109932073),(1610,3449191),(1611,1482915),(1612,1153054010859290829),(1613,98964167385140),(1614,14093884489946423025695),(1615,1098999269451800733),(1616,1153061703682113693),(1617,1135011022027219100),(1618,262470492037476332790507159556),(1619,74961333834901890245099640),(1620,38387896242220013063675951),(1621,1040432130780577942),(1622,1144034165945630846),(1623,1148557009710989502),(1624,13208440776058102145091),(1625,122060220588179),(1626,140204712468642),(1627,1657386792460812368),(1628,76171329655755785660235909),(1629,107599010140684363347304516),(1630,93091014604860055328464916),(1631,208924121587772),(1632,14020097521898996146236),(1633,968387732626989206),(1634,1711436584052023325),(1635,9408965508355497582782),(1636,107599010140684363212816420),(1637,9150580475938179620984),(1638,1112516666678870180),(1639,1720444884831576111),(1640,1148557009576886460),(1641,9408979023553701462238),(1642,1603340298196131876),(1643,125355600846953),(1644,93693817303195487094300710),(1645,118211661512887),(1646,3088741),(1647,11437841544018766741542),(1648,77380661380308928101482672),(1649,9445881516150925017278),(1650,1098999269787467924),(1651,14020088513050137993261),(1652,940942028867007175288410374204),(1653,108312969494662),(1654,127005875314835),(1655,262472305979671133941301526556),(1656,968378385771700374),(1657,118203875909655),(1658,1108007568553697430),(1659,1720444884026376251),(1660,76171329655755785660235924),(1661,36574064795469741308706854),(1662,92919404068999),(1663,8892375605650314944687),(1664,981902380337037398),(1665,1153060604170485919),(1666,12282405021),(1667,67103316016394208050987140),(1668,1139534412125585567),(1669,1099003667498041476),(1670,8560329705974398263431),(1671,36573843218337834285170696),(1672,9372080983420290474079),(1673,14093884496544566591535),(1674,2941239),(1675,122408425186410819356295234),(1676,14093884498193834369118),(1677,38388007003775639510040632),(1678,1004420922859913246),(1679,999917328669073543),(1680,8302039248048468779060),(1681,4464580474287509905430),(1682,134153036538019),(1683,1130537659036631188),(1684,9076838533990616055943),(1685,609136625549358428175966994566),(1686,1144052860663341242),(1687,113945870734198511432958029),(1688,8523395679379461947524),(1689,1720444885033402462),(1690,77380661420849022000152751),(1691,1153061709319905485),(1692,5152341178370925285346085134778534),(1693,107599010100150317097787465),(1694,130307430326404),(1695,93695551301644764265496583),(1696,9150566960191495512184),(1697,93091309770781282659614765),(1698,75264709141079201391853767),(1699,131407076188294),(1700,981886983952621719),(1701,17181311037),(1702,103366241173652),(1703,16712081640),(1704,1108007568822427783),(1705,9076870068535266394247),(1706,1085491217536663709),(1707,140204444647649),(1708,136903292125332),(1709,140204444524769),(1710,140752589668433),(1711,139104932864183),(1712,139103322013844),(1713,9445872513900143747292),(1714,9003038028203050729620),(1715,16980582646),(1716,139103322169477),(1717,1071983720276615337),(1718,73753367372096930460377261),(1719,89767428043307229095829545),(1720,1085491217536721055),(1721,14429905044),(1722,17181958393),(1723,963862687354789928),(1724,117659019452456),(1725,131952670613609),(1726,11342700679),(1727,10671497351),(1728,14093884491596093440062),(1729,115461713688884798493802536),(1730,945897415875457571913424764975),(1731,14429520007),(1732,1108003718115508390),(1733,93997819650032720083730440),(1734,13355892871),(1735,122060220317831),(1736,1049447026616762533),(1737,89465565527763905669283876),(1738,109411474505863),(1739,1144046262788145329),(1740,1040435979809603750),(1741,1153058410181042407),(1742,10134651015),(1743,1212551),(1744,1228947),(1745,9003096605238333579428),(1746,9408911461862038323398),(1747,135254360244374),(1748,999917327058518166),(1749,111225344855152483302449200),(1750,12282224776),(1751,17114833053),(1752,7748497031952146794153035915051060),(1753,140754200355045),(1754,628947897750361596845895303334),(1755,134155184300228),(1756,126036604683378749644513372),(1757,1616862093402554430),(1758,100615448461384),(1759,13134590746619634556964),(1760,36573843245363831035568166),(1761,14130701413602044723238),(1762,136904097587335),(1763,1153060609472241784),(1764,3088695),(1765,136904298971356),(1766,134155184259205),(1767,136903963328645),(1768,314474552489265612859512143894),(1769,11342684293),(1770,9187528000683587739782),(1771,9002898420463094104198),(1772,9445881514501254799550),(1773,1906700024235119248655621244010518),(1774,1499283),(1775,8191345278856656502932),(1776,1204360),(1777,1108020211259728038),(1778,1062977070778040484),(1779,134154513129620),(1780,1080956277666685031),(1781,87421308928054),(1782,9445881521099398504670),(1783,123709958094929),(1784,9445881516150522241214),(1785,1153061707440644304),(1786,1080990362527146057),(1787,118209647952019),(1788,1108003719927357575),(1789,8191295734861366812822),(1790,9445746389467654250646),(1791,981888634763567250),(1792,13614260143428863828028),(1793,1116980128896811128),(1794,140754200477877),(1795,16577495187),(1796,1040449725517054102),(1797,228706539601976),(1798,14020088513049064284205),(1799,196270946582584),(1800,140754468831389),(1801,1212439),(1802,123153423269975),(1803,9445881514501254660255),(1804,9150598490336890331256),(1805,139103322128532),(1806,126035128795205474451865645),(1807,16980599033),(1808,2924853),(1809,1153054010859290769),(1810,140754200436965),(1811,1108003719927685270),(1812,1121522765952377038),(1813,140754468937943),(1814,16980582615),(1815,138003609215111),(1816,1114245),(1817,11342610565),(1818,139103322226908),(1819,1121499673456427156),(1820,1148544913002610895),(1821,11363464596172743024660),(1822,93091900341310668878880788),(1823,17114800353),(1824,17181311039),(1825,140754200223925),(1826,134155183751315),(1827,1384581),(1828,9150598493085333971064),(1829,1153059509826412719),(1830,226507516346424),(1831,74357424376962983069401236),(1832,77380144857966262831538351),(1833,9003038049645675249796),(1834,633901773564598933446817456290),(1835,1711437685778645052),(1836,1153061706366836926),(1837,1761427),(1838,1116985626119446648),(1839,108203546882508916916019270),(1840,11437841569857290018857),(1841,13208765042928458195045),(1842,1144001726661034110),(1843,118210252169382),(1844,9371707178055021658238),(1845,1135000024628928636),(1846,139104932995241),(1847,108203030288100962167349295),(1848,71939646596776409890603142),(1849,127005875388591),(1850,140749300932773),(1851,70126183859670450447646854),(1852,14093884496541143916583),(1853,1098994319703179412),(1854,170982179143736),(1855,963878634367729797),(1856,9408956494009484279928),(1857,1153058410315186405),(1858,115457101755155197662257183),(1859,1121524411662205030),(1860,127555161366691),(1861,140754200338601),(1862,14130768977492731273308),(1863,77380587606847829990711515),(1864,1900515980339121061953635022913666413222415784795338588166),(1865,1121528814003601508),(1866,9187527987483609169974),(1867,1148557008569884834),(1868,633902378470293669817414828194),(1869,9076901597031260020934),(1870,92367097372725),(1871,604187585659801015770146046120),(1872,8621046651157975999391358970568708),(1873,8855473075661977755750),(1874,124826276857169123925016614),(1875,140749770711199),(1876,119860593524808),(1877,11363739317949035880468),(1878,93696436884972440864071711),(1879,76473745681695617137934504),(1880,93089501971846011145265193),(1881,732891938021731965830582026247),(1882,9150242665829321703544),(1883,125906363785349),(1884,9371981942711529709673),(1885,1080990362527146056),(1886,9445872510601273245915),(1887,5132053817309347941824291428270248),(1888,9408979022453518598306),(1889,120959433744517),(1890,8523233532201361793186),(1891,1157564208629399648),(1892,1139547059999326328),(1893,1044962122512277637),(1894,1099008615971963085),(1895,262463237855265752723526688774),(1896,125358352932996),(1897,74357461319990176701268134),(1898,9371950409823261671582),(1899,981897982156251268),(1900,125908712800453),(1901,1032501536198000833635782402089),(1902,9335151503315935133858),(1903,93696436745360302525505577),(1904,123155302629472),(1905,140750240473233),(1906,9335137998565105508516),(1907,93091014622876103441031209),(1908,3434459057080132678569024700351018828506046470),(1909,134155184332996),(1910,16980336836),(1911,1080945833178857584),(1912,77380144857966263838302384),(1913,116011228913830),(1914,1144019320927789214),(1915,92362802389045),(1916,2089338279360887753965761592606728),(1917,77380661420846272550281435),(1918,108202661339699891323461673),(1919,1139533865859792992),(1920,633901773564567417045451612256),(1921,9445881514501254799535)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf3c00783810891 0x197c06b80c906fe 0x2bec4bf85171d1e 0x22a4bfc4ab0cea) (w 0x285e1e5808b80be 0x208a305c60b1e05 0xea42b14afb8956 0x25da0e6c609039a)) (q (w 0x12ac33a89fb12e6 0x10bc65243a98d6e 0x25de6fa8eba885f 0x25fe255882312fd) (w 0x32413c808b0701 0x11346e68aa51902 0x3bb436d85dd0972 0x10ac4a186b90872))) (q (q (w 0x19d4411851706fe 0x10aa045c8fd0956 0x18fc22f44b99196 0x3a441b945dd8de2) (w 0x2262640c339067a 0xc3c2ea489984ca 0x175633a86db089a 0x32964878a131255)) (q (w 0x19d435c87751dd9 0x37d61e783848eeb 0x2d6c4c885731315 0x202439f8c3896b7) (w 0x107427485149873 0x1de40da81d29d1f 0x3a4613d8aa483a7 0x74a75dc4751c29)))) (q (q (q (w 0x820e9c18919aa 0x3b8a781c0a3046a 0x73c6cc4ee38696 0x3c1e0da8ea49e0b) (w 0x290a692cd251199 0x22521d0c5e90742 0x18c41345e981a6 0x3bbe06b8eee9e13)) (q (w 0x4aa785c0c90f9d 0x2dc087412b8e36 0x16bc2d883c89e1b 0x3c3e2c389968793) (w 0x3c461f183df0a71 0x3846446871b1c21 0x265a787cf0f13d1 0x24aa789c9d30aea))) (q (q (w 0x3aea78ac9330aea 0x3aec4bf8f178e32 0x25ce57d89729e33 0x185c75485bf1d79) (w 0x20cc207837f1036 0x179c41186970a2e 0x19d423b89971322 0x25cc5f984ab1af6)) (q (w 0x3af623b898a92e7 0x3aec78b8f1912e6 0x12ba4b9cebb0e3a 0x1c744bf4f1981a6) (w 0x3c5e78b8ebb1e37 0x46c734c0c91cd1 0x32c44ba4f1d9896 0x22241be825892eb))))) (q (q (q (q (w 0x19ac2e7859d0956 0xdf466848898c26 0x19d444489b91e02 0x19ac76385cf0b3a) (w 0x2bec1d4437d8c26 0x3b741ee83728753 0x3aec25583a9120a 0x11d43d9837d0cea)) (q (w 0x239474b89b887bb 0x228c29b86d68cd7 0x2a9435c87751dda 0x208c71a8edd09f6) (w 0x12ac1d489051a12 0x11543d983dd0cd6 0x3c5c23a837d0cea 0x1c6c444437d92e6))) (q (q (w 0x237468488b08753 0x1c7419943dd88ee 0xcce23b894511ba 0x20dc5a9898307b9) (w 0x25cc19982f10d2e 0x261a199c37d1d76 0xdf64bb85750752 0x11dc49588dd057d)) (q (w 0x3aec23a837d0666 0xafe75e89731e2e 0xcce4d58581130d 0xb121bec7191e35) (w 0x15021eec6df0a6e 0x7341924537872a 0x2d1472041cd8702 0x1b6c2ea832316d6)))) (q (q (q (w 0x3aa421586b90872 0x265c28b84bd06fe 0x1c747608e351046 0x28a446e84ab0cea) (w 0x1a5c41b882b0e7e 0x19d475f892b1af6 0x2fcc2558f17057e 0xf72192c4771d76)) (q (w 0x358476c8395039a 0x197c333843b0872 0xc9453480d90cb2 0x147c33a847711ba) (w 0x3aec25582bf1e2e 0xc8c0338b56839b 0x145c76e837f0856 0x12ac33a871d1046))) (q (q (w 0x3aec1d4847711ba 0x3c5c28f8593100a 0x3bf20e6c1cd057e 0x11cc4c942bf9872) (w 0xea638b8325936a 0x7341d486a50649 0x262c652898887bb 0x19ae23989128bab)) (q (w 0x26b44d58e1f057d 0x1694389866b08e6 0xafe33a83dd0b4e 0x175402b85bf1c21) (w 0x26244c6890f132e 0x5d430982bf1316 0x15e1ee85a70b4a 0x24bc15fc4731255)))))) (q (q (q (q (q (w 0x251202bc0570bab 0x2a4c335c94908e6 0x1752389c7130cea 0x169438980571dee) (w 0x15e1be83dd0b4e 0xed402b81cd1b8d 0x7341d4805780ae 0xdf438e805686fb)) (q (w 0xdf60e6832480af 0x209a1d4cabd07b1 0xf6608e8d9f004e 0x15e02b825106f9) (w 0x15e02b87191e36 0x33fc2ac8a310431 0xb6432e86bd0d7e 0xd5438785f9179a))) (q (q (w 0x275420a83c884a3 0xf26329875686fb 0xf764cf810302ee 0x169e4c68479135d) (w 0x175621b810316ca 0x253c2ea83dd13b1 0x1a5a1eec9e1133e 0x10dc23345d5905e)) (q (w 0x1ece54e87c28e27 0x45c625811b018a 0x2016081831b112e 0x36a419c84bd0ddd) (w 0x1a446b3482f85c6 0x37e462587c29113 0x1a4417386670546 0x10dc46747c38206)))) (q (q (q (w 0x16cc2b28c911392 0x201462048cf8b62 0x1c844ea49738b6a 0x2eb44de893512e6) (w 0x213c50488cf0f6e 0x40c34885b10dde 0x1f0c16b8339035a 0x15323dbc88913ba)) (q (w 0x15942aa89c91b76 0x11ac1cc86511502 0x16d43db84bd08d2 0x40c34885b30b62) (w 0x15363e18339035a 0x11b46fc84031ba9 0x1a943288ab508d6 0x1f0c16b854d151e))) (q (q (w 0x32fa16bc1030d22 0x20bc4278a09100a 0xb5c174829b126a 0x1a442d8888913ba) (w 0x1ecc08d42d78206 0x26322a6c1031896 0x214455886970b1a 0x16d623584bd0f16)) (q (w 0x16cc2d8857719f5 0x16d421f854c8f67 0x276408186911d3a 0x15322dac1d905ae) (w 0x33b42a647b791be 0x153421f8c108f87 0x1f0c08186910236 0x24d42da89190b4e))))) (q (q (q (q (w 0x253c16b89d90f6e 0x15362fd863085af 0xf722d3c65108cd 0x335216bc99f05ae) (w 0x15b40c48a431576 0x6bc40543dd8b62 0x18c6091877a8b6b 0x1ede2748dfb0a21)) (q (w 0x7423e1c58b1879 0x20162ad8559009e 0x10aa405c31f178d 0x20be1e083c70dfa) (w 0xeba444c4a11c69 0x2fc425c48cf891a 0x19a225cc3c1078e 0x1b720bec17d02fe))) (q (q (w 0x222236ec5d7065e 0x192c6f1488989b6 0x25ce26e891a9233 0x1c7425084b90a2d) (w 0x2a9225cc88911c2 0x145c47e882f1dc6 0x19d436d832f1526 0x128635c84a10e3a)) (q (w 0x22e38e87190115 0x128625c81cd0941 0x3b1225cc4050c6d 0x1b6e28f856302f6) (w 0x2382417c3471a25 0x160c4cd4889946e 0x2fa2518c911134a 0x40c27d4a818d22)))) (q (q (q (w 0x236c5528ea7027a 0x144c41185170856 0x2fc442084a10e3a 0x734444413d9196) (w 0x12ac6af808b027a 0x4f6034811c8117 0x3702250c6630ac5 0x3c1d744fb836a)) (q (w 0xe04647484187f6 0x2cfc0078013079e 0xdfc21548898846 0x208c26d88890e32) (w 0x1c7425585170a26 0x232e3258a3c9113 0x348a2d3c64b0b4d 0x121c27c48db868a))) (q (q (w 0x3692243c46908da 0x1d1251ec605074a 0x92a55ac5c70b82 0x1562125c68909c6) (w 0x2aee340851f0b22 0x27f464a81db0a51 0x179c5d7884f10a2 0x76e2e0851b1a32)) (q (w 0x22c443580f31e11 0x2af608e81171b3e 0x298259fc32f1341 0x13c4814a6186a6) (w 0x12a42244b578e0a 0x3ac25f8ced9175b 0x199c6f34c398632 0x124c1dd4c918ca6))))))) (q (q (q (q (q (q (w 0xe0c1c28466994b 0x334625e8d1a9963 0x33a267dcab10d2d 0x33ee67d88431c1e) (w 0x14fa684c31b12c1 0xbfc2a94d238b22 0xdbc11582191682 0xbfe1aa835f06e6)) (q (w 0x2cda1afc49902ad 0xa845e34b378e42 0x95c63481d49abf 0x2a4c32982e705d2) (w 0x3696342871f115a 0x36ee35786ad0121 0x1a826e0c9e306dd 0x2a4a48cc6851232))) (q (q (w 0x10644374dc78e42 0x166c7414dd58c3a 0x37ee1438e889bc7 0x2eae0bf817b1755) (w 0x3b92707cd151df9 0x29143754e118b9e 0x341fa4e1f8d56 0x135a1fac17f02f6)) (q (w 0x124436744d78d4e 0x5e46f246a78896 0x27dc2364de582fe 0x10dc3488103166a) (w 0xe2429286a693ef 0x1a9e6f383968a4b 0xf1c203812f02bd 0x340088463075e)))) (q (q (q (w 0x20a400a415f842a 0x1c00880bf01a6 0x11e446e4829801a 0x2224741c8e51c83) (w 0x1c00881cd0fda 0x2c340af4e89801a 0x341d783fb1746 0x229456b84e508d2)) (q (w 0x239422a8545000e 0x20a4709415f9c82 0x20dc5a9873f059e 0xd1446e85750d2e) (w 0x2404178829102be 0xfec1d7415f9d12 0x138c28a800d0e26 0x1f3c74186890e22))) (q (q (w 0x34003801102be 0x11dc46e415f8a8a 0xdca0afc15f11c2 0x20241328b531cc2) (w 0x23841ce893707aa 0x1f1c2d2866d151e 0x15942a288f311ae 0x309c2988901104e)) (q (w 0x4400680070e46 0x3462414c8f90bce 0x307c3d3885308ae 0x146c3558a151002) (w 0x115c3ac87ec88af 0x23e4414859f0f92 0x14c448088270522 0x340038723184e))))) (q (q (q (q (w 0x13fc21948298022 0x2e1c0c48051076e 0x1f240da851b1ade 0x16842cd87c71dee) (w 0x309c2b288271052 0xa4400680070022 0xf1c2448e2889ff 0x1a0c0be8d670d82)) (q (w 0x11cc3f6866f086e 0x85400680070022 0x241427f88e511ba 0x1c2c5ee44ff8a8a) (w 0x23f457b84fe9053 0x2f7c472415f82be 0x1a1451b88e108e6 0x22962b681da89ff))) (q (q (w 0x1c3f884ff11b9 0x209a27fc011001a 0x23ce55488d788ee 0x1fc451b88e109fe) (w 0x34003801102be 0x13fe64b88cc82bf 0x19dc692415f82be 0xb3a586c8cd0656)) (q (w 0x1c446f9461b8c36 0x37ce0af87f29a4b 0x39060af8c5111d9 0x1b041e084831ca5) (w 0x37ca0bec17d0eae 0x1b0600680070022 0x287267bc33d19ed 0x359c0be4a1d85e2)))) (q (q (q (w 0x19bc34184371c82 0x11e423988fd0fda 0x85400680070022 0x3a744b0417d91ba) (w 0x2c361548b0c91fb 0xa443c68ea10f25 0x57c53188ec9be7 0x298e0be88e50e46)) (q (w 0x2e8a720c4ad0895 0xd143ce4e6189c6 0x3a261f085129d07 0x179c3558e010c31) (w 0x144a700c5c10ace 0x3a8626d8e9d893e 0x237267dc5c119f5 0x1c5318aa90b0e))) (q (q (w 0x23ca753c00d0022 0x34008800714c6 0x1fe033807e91e7 0xf3a758c4771551) (w 0x3b4a1e7c4a9093e 0xf3c0bf817b07f6 0x57c69288ed0a26 0x239434484e30e22)) (q (w 0x1c47987ed02fa 0x1fc20bfc00d0022 0x2e8c59a80e111b6 0x236e21b8a65115e) (w 0x299425e8ad1115d 0x28dc3f8843711b6 0x222447689010d1a 0x20740be88e502be)))))) (q (q (q (q (q (w 0x23cc3f68ea7192e 0x298c554817f120a 0x5f60068011000e 0x1a44085835305d9) (w 0x236e341846682ff 0x1fca479c0fd156d 0xec42934a638d1a 0x17043ad851b14ee)) (q (w 0x15942cf88270f92 0x1fc21d8c7f30d56 0x11540818ad7068a 0x321c23c8ea88a4f) (w 0xd1445788f3156f 0x1a4434187f11552 0xf141c2838308da 0x149c0be83bf0796))) (q (q (w 0x325e33c844e8a4f 0x157c2ac825b0c1d 0x3a9e2b98f0684b7 0x2d4c60f8857042d) (w 0xe0c5f442178f3e 0x2fa60be8683070a 0xb3c5f985990761 0x21445a989fd192a)) (q (w 0x27cc1488857109e 0x38ac72187cd103a 0x12f423680e1184e 0xe141c188db0e46) (w 0x1fc4341852702fa 0x2b5c23643b197d2 0x1a0c22a83850706 0x1b8c27c814f02fa)))) (q (q (q (w 0x5f41e583c50762 0xec60be86831962 0x236e1b787f906e9 0x2fa60be83811785) (w 0x15942b7825b0fe5 0xf141c183870c26 0x1b8c2b78a6302fa 0x11a212dc3b11552)) (q (w 0x1bac32082cf01c2 0x20dc5a986910fe2 0x28a46c084bd0706 0x96c2f386971056) (w 0x149c34687f302fa 0x1f32320c3b11552 0x3f468d84f9191e 0xf2c658846d097a))) (q (q (w 0xe141e283830702 0x149c0be86410dc6 0x96e12d83b11552 0xbc4320ca810fe1) (w 0x2aa412d8be9103a 0x5f41c283830762 0xec6385875884b7 0x2ada531c25b0f9e)) (q (w 0xf1412d87cf09c6 0x2aa40be83cb077e 0xe141c1846714c6 0x96c3e7868902fa) (w 0x19bc256844884b7 0x106c138861e94c7 0x1f2e0be87ca9503 0x2ade1c283811099))))) (q (q (q (q (w 0x2ada5f4c59f13b5 0xaac3644ab782fa 0x27f450487a71b7e 0x17043558a151002) (w 0x166457a42ab8a36 0x25046434e2b8d02 0x1fcc15587c89c87 0x123c3e787cd17d2)) (q (w 0x11cc6438d571282 0xe141c083870c26 0xefc1e2825b1a02 0x20743e5817d0796) (w 0x3402155c66f156e 0xefc1e2825b08ae 0x1f2c323817d0796 0xe141c0821c88af))) (q (q (w 0x5f41e583bf0cde 0x1f2422b87cf1c7e 0x184c1c3866f17d2 0xefc1c082ab0f9a) (w 0x38ac3f942ab82fa 0x11cc68042ab8556 0xefc1e2845784b6 0x390c3e5817d0796)) (q (w 0xf141c083cb0556 0xaae0be8385077e 0xc6c4b08d5b0f59 0x20743e387cd002a) (w 0xaac4a083c517e6 0x298c1e583bf156e 0x2fa60be8381070a 0x1b2c4248b951079)))) (q (q (q (w 0x2fa43e786ab0bce 0x1eb44ed85910fe6 0x2fc3e6831b12c2 0x35644a080150922) (w 0x184c5f98a630892 0x34041c28381070e 0xf2c1df83c504b6 0x19bc55b881d02fa)) (q (w 0x1f2c15587c70b16 0xaac22b8c868557 0x5f41e583bf078a 0x19bc10e42ab8f96) (w 0x115e2f38796843b 0xc5418e8d851519 0x16aa18ac49b092a 0x16ae2b18559038e))) (q (q (w 0x34043e582ab1d61 0xf2c1e283bf04b6 0x13a4005425b82fa 0x24418e86c88557) (w 0x1c9471143cb8f0a 0x9b40a286c88f5b 0xc2c1c34145863a 0x195c235848d01ee)) (q (w 0x3102136c6630c9e 0x1aac59783f3062a 0x28a44168a090b82 0xc2e419881b1056) (w 0x35606380d50fd9 0xc5607a80ff0fd9 0x1fb218ec0d91a99 0x1fb23e5c06300be)))))))) (q (q (q (q (q (q (q (w 0x9324a0c06100ca 0x10ca126c54b192a 0x16ea4edc9590522 0x298e5538a09171a) (w 0xc165538a090609 0x319c15b866f1ac9 0x10ec6cf87ce856f 0x2e3623989b8956f)) (q (w 0x1a8c5388b95984e 0x2adc4268d91132e 0x8bc33782b70342 0x1a9c42642b798ce) (w 0x19bc35186590d4f 0x1a9e33786a6956f 0x66c0cc8a99156d 0x66649f8a87056e))) (q (q (w 0x184215bc3a50a99 0x184610582290466 0x27b2120c241089d 0x14d40d441998332) (w 0x6d45ba4ab78062 0x2fa60188ec296eb 0x27605384010139 0x14e26a6c7211bc5)) (q (w 0x9e44f14d5b8ba2 0x14cc11786d89acb 0x113c06b81a90346 0x195432c86a5156e) (w 0x14ce3378d670e2e 0x35c0d182291ce9 0x2f7435286590482 0x2ade15482298cde)))) (q (q (q (w 0xdec4ac87c11351 0x152c1cc81ad036a 0x1ab42e288130a92 0x1b2c3678cc50c7a) (w 0xad4400873f1092 0x86c24c831b060a 0x35c06981a31142 0x6044c089e1017e)) (q (w 0xdee49185730552 0x19bc21b82410fed 0x260623989968483 0x472120c2411352) (w 0xdec1204d85804a 0x274c55b872113d2 0xaa429989ef18a2 0x8a639182288483))) (q (q (w 0x1f3c54e84731351 0x200c08b811b0192 0x90477b8c33132e 0x8a44dc89230352) (w 0x35c6c242298552 0x1b42114c2290483 0x8a44f6437b89de 0x1d1c11781aa8453)) (q (w 0x167c0fb8bdd06ea 0x45a299cc270e46 0x904732811b1cd2 0x14ce15485328483) (w 0xb2408d8e471005 0x834117883e9007 0x47406b81ab0416 0x200e401859f03ee))))) (q (q (q (q (w 0x29c441fc9811371 0x14cc154880315ea 0x29c2401c9ed0452 0x7e457a899708e6) (w 0x8a429989b91006 0x399408d41f993da 0x7e2299c11d01ae 0x35620fcc2290482)) (q (w 0xb46ac4229886e 0x662120c4370062 0xa8410c419983f2 0x11dc4cb41f98b72) (w 0x248a4c0c9a91007 0x3c4c2c6851f1a1a 0x32b255bc9970aca 0x138426d8ed9175a))) (q (q (w 0x1f3a5d6c679086e 0x163455b8923033a 0x2eb45d14ab7932e 0x1a3423c89b901ee) (w 0x1a5c4cb8f13156e 0x12a44204ab78332 0x2eb62898515093e 0x2974553882d156d)) (q (w 0x1f3c57c895905e2 0xb406487af150e 0x2ade0cc8181017e 0xc4619c7af022d) (w 0x19e455b8437089e 0x12042018ed8956f 0x1a3421b8d3108da 0x156420484669b0b)))) (q (q (q (w 0x10242344d918d1a 0x12c6954e43880a 0x129c04e80088097 0x129c004409d896e) (w 0x35240a34d2b896e 0xc1418d88a1094e 0x8bc4f78697105a 0x24fc0d28675041a)) (q (w 0xb42488bc3089e 0x3f43d78be90062 0x1f1401484370302 0xbcc08189588053) (w 0x1a341d28bea834b 0x248c0d280288f8b 0x19f45438d0a8053 0x2adc21b81a90552))) (q (q (w 0xb40128114834b 0x66455b8029034a 0x136c24f8dde8053 0x53409641a5886e) (w 0x8c46ca87cf017a 0x6ac272820d045e 0x19f4222846d08d6 0x10dc018864b0ca6)) (q (w 0xc421b8d0b034a 0x6a623c8996834b 0xc43d781a51372 0x11b41d58f0a834b) (w 0x10ca118c4370d1a 0x153c0d68a871586 0x10dc348846d0732 0x1fd455c81a5017e)))))) (q (q (q (q (q (w 0x6044e9851b0a56 0x66455b89c70712 0x2adc54381a4888b 0x146c4ed452b8332) (w 0x271c0c089d3088a 0x2adc0d280bf0712 0x8c475c852b0332 0x66455b81a50062)) (q (w 0x3246c687ce8463 0x14ac1788959118e 0x2adc01481a50062 0x10ca0d2c2310332) (w 0x1ebc0d242318a36 0x19f406640318062 0x6965e089ee819b 0x112c22784910cea))) (q (q (w 0x33746df444593d2 0x27a44f785c10d2e 0x323c23c89b88a57 0x6044e9852b118f) (w 0xe943d7846c8a57 0x10dc77684b5195a 0x12444f481a50d1a 0x6042278449005a)) (q (w 0x2ef20d2c52b086e 0x20dc416873f13fa 0x17042228697017e 0x19f433a893f13de) (w 0x10dc0c089e9034a 0x32c08687ce834b 0xc6c4ac828f1142 0x2fc15a8a5d0562)))) (q (q (q (w 0x1cfc0c0802d150e 0xa458e8697106e 0x18d2086c199156e 0x11161fe84091532) (w 0x153c52182470bed 0xe641d289d30a36 0x169a123c3f113c2 0xa1c6568247088a)) (q (w 0xc4c45084b7094e 0x16fc2e583050636 0x124433e8c03127e 0x2ae4086844b089e) (w 0x60434b882d1056 0x265c0d28613086e 0x271c0148031163a 0x3262086c199156e))) (q (q (w 0x231c4f741a58952 0x6640188997021a 0xbc45e1893e821b 0x40c78e8116848f) (w 0xc4086824712b2 0x2592014c1990052 0xa844b440318a3e 0x51a086c1c7155a)) (q (w 0x4c205bc0af016e 0x10ec0664131890a 0x91e18985b4819b 0x2602016c02d1c65) (w 0x3892014c1990052 0x62411841998e3e 0x111626d86d08463 0x14ae336851f1a45))))) (q (q (q (q (w 0x22822a7c4ef1db1 0x129c22645f781a6 0x238c0da8ac0918f 0x37ca4b4c56d0a36) (w 0xa442dd8969071a 0x26060698e4092d3 0x147c6238d451575 0x5d46ab89b693b7)) (q (w 0x26e429889ee82eb 0x301422f417582ea 0x15e460d8729183e 0x134c5f98921036a) (w 0x24da543c39d01da 0x21e42f381eb1736 0x3be44e2819913ce 0x1a044e8839d036a))) (q (q (w 0x28ec61386a10aca 0x17c5f98921132a 0x3243aa87cd1cd6 0x46c08b8c4b00a2) (w 0x1d5627e81750a62 0x21e61a28a871329 0x307c39b88530bb9 0xe7450a85e7100e)) (q (w 0x22b44ca89c513ce 0x310c1a288791d16 0x274407080f91186 0x1a844d386810eaa) (w 0x5d46ab8a3b151e 0x35c06487cd09fa 0x9c5a345dd8a62 0x26046cf811d089a)))) (q (q (q (w 0x21e44614737895a 0xe0468580f30b3e 0x1d5422789d11b3e 0x1d1c32c86810bba) (w 0x309c35089a712ae 0x240451d8a8f1526 0x5d627e853102ea 0x2b122eec70d19c1)) (q (w 0x326c49d47559a2e 0x21e607b846c900f 0x24061de83c70975 0x317a50ac4bd1a0d) (w 0x2a1e24083fd07c2 0x124424c8a6b0899 0x2ade32c8bde9533 0x317a1a6c3910699))) (q (q (w 0x144c20e8abb893e 0x2b060d28d210a2a 0x296e7008add14b5 0xce43648a2b141d) (w 0x9941ba8373061e 0x28ae35585c114b6 0x207424f841d001d 0x348406484490a2a)) (q (w 0x24e40d28d0b072e 0x1d1c49f89331456 0x1d5c39186590d02 0x296e498866f17be) (w 0x2a3a560c71f1581 0x1a6a4e5c6831396 0x1a6e1ea893704ca 0x296c2cf8a97120e))))))) (q (q (q (q (q (q (w 0x249449f893315be 0x2a4c6ab81750d02 0x1594496866f17ba 0x24d449386a51396) (w 0x1a6a4e5cac11272 0x24fc4968adf152e 0x24d44938757151e 0x2a4c4928db31266)) (q (w 0x159474589070cda 0x19b40ba859b1272 0x1f234dc723184e 0x25203ec3c10962) (w 0x29ec0ba426184c2 0x33c03e84a28963 0x1c7c6ba407d800a 0x2e5c5a68862819f))) (q (q (w 0x24c3d080950ebe 0xfb41f582d3030a 0x317c0da8345110a 0x217c270892500fa) (w 0xc49a8927151e 0x3846138565002e 0x1c8c4e588a91896 0x146c4568bf3120e)) (q (w 0x1a6c4988c551266 0x1244067893f0d56 0x120454384bd0962 0x272c16e8b8480fb) (w 0x194432440938e46 0x1a0c5478bd100fa 0x1c8c0018c550126 0xbf41b0407d9896)))) (q (q (q (w 0x30fc72385a48127 0x1f603e869b184e 0x33e3558e8d13e9 0x373a0c2cc9918bd) (w 0x61203ec07d156e 0x24fa0c2c4e109b6 0x2f9437b43619c7e 0x170c707892a8947)) (q (w 0x24e22e1c06b036a 0x170c48388ad1456 0x249435086811266 0x12a4549893d17b6) (w 0x1a6c498866f0956 0x317a284c50906c2 0x24b424084e10952 0x1a0449945098a12))) (q (q (w 0x24c45ef87231456 0x24ca42fc3610d36 0x136c4968c550b86 0x145c411842118be) (w 0x241c1b0869b1262 0x1c7c56088a9115a 0xd86284885f1272 0x24945dd8c551b49)) (q (w 0x1f442f893906c2 0x357405243618962 0x24c40ba85c106c2 0x1a942b289390d36) (w 0x24cc3378d57127e 0x1122258cbdd0d02 0x124428785099da2 0x19bc5ee86590962))))) (q (q (q (q (w 0x12c61b0807d0d36 0x2072287c66f1dd5 0x11ac246871f81ee 0x1f43418a8f0ca2) (w 0x170c49f407d86c2 0x19bc5498d57124a 0x3154499807d125a 0x22b4483869b1262)) (q (w 0x1f62588ac11152 0x1f21b0c1010e3d 0x3a5c605407d8e46 0x170e07e88a88963) (w 0x24f453d8717151d 0x1c7e03e892e8d37 0x12f426385c302e1 0xafc34d892c8b87))) (q (q (w 0x2d4c64a86b48d37 0x1a6e34d871e8d6b 0x201a0c2c1850a25 0x42c5d1480780fa) (w 0x23ca4e5c69110bf 0x15dc49689370732 0x2fcc587882b1572 0x5fa52dc8a9120e)) (q (w 0xe642a881ad19ea 0x2494479810b0d22 0x15dc49688a914b6 0x346425e8ab915be) (w 0x2fcc587882b1452 0x24cc03e893b120e 0x339c63c417f9272 0x133426a8091151a)))) (q (q (q (w 0x34640bf8347067e 0x34bc5048a291036 0x387c416882b1066 0x24d449386ab161e) (w 0x241c2bb8bf3100e 0x24ec49c8adf1266 0x222449e417f80fa 0x5fe403892d02fe)) (q (w 0x6145e881a51575 0x201c496817f0e4a 0x2e846d8893082ff 0x1fa43f38a091452) (w 0x29dc2cf8b58830b 0x24cc3fb85c30ae2 0x11cc247892d0eb2 0x1efc49c84150cde))) (q (q (w 0x1f4497869b0d56 0x2bdc49f48079276 0x24b2403c93b100e 0x24bc52dc4730eb2) (w 0x193c1314a7b80fa 0x98e34085950d3e 0x193e03e8473125d 0x35c1b08d290a4d)) (q (w 0xe246ac86ed0192 0x7845148c2f0a5a 0x2e840ab883d1086 0x2d6433784371532) (w 0x1a6c3558c511262 0x78634184150b16 0x11b41b082410a6d 0x14643368683086e)))))) (q (q (q (q (q (w 0x32542a8854b0732 0x24c442885bf03be 0x76c5e98a7717b2 0x1aac0f0893315be) (w 0x24e420a858b0d36 0x77e1d5852e83b7 0x241c32781db1259 0x29ec3908af7127e)) (q (w 0x24b20edc07d125e 0x76c26081e18b86 0x24bc4038af7127e 0x61203ec93b00fa) (w 0x24aa0c2c69b0d56 0x19bc49d407d80fa 0x396428a41db8eae 0x20e27a80828483))) (q (q (w 0x21420edc1db1275 0x149e37588570d6a 0x13140488b7b0149 0xd0c19e8927097e) (w 0x24e434d86ab0a4e 0x191421b8b42898b 0x85c4288c950a96 0x6d434d84c51a66)) (q (w 0x2212262c6831272 0x1314248849906ee 0xafc49643778d36 0x24ec03e8377057f) (w 0x24aa03ec1db127e 0x1f41bbc72114b6 0xddc56f407d9276 0x24fc49d854500fa)))) (q (q (q (w 0x1c84131407d83b6 0x11b46bf862c84c7 0x3f443181171896 0x33c0ab88a904e2) (w 0x19bc21b85c31532 0x24ac20a8473125a 0x1a040ed893f119a 0x179413189390b82)) (q (w 0x1f44998c511262 0x24e2131c93b0d36 0x1a6c2e08b5918a6 0x185a1bbcc511262) (w 0x24ac3908939082a 0x214c40d866f0d42 0xdde49d83770d02 0xddc42e81e11a65))) (q (q (w 0x24fc03e893304c6 0x1f649d869b03b6 0x12f4263885f1151 0x2a640c2850483c3) (w 0x1a6c49f866f086e 0x6140b38884830b 0x40c495841505c2 0x24fc49d868503c2)) (q (w 0x61603e892503b6 0x24cc56f8dc31a31 0x1a8c23683990aaa 0xb8c3298667035a) (w 0x614454835318b2 0x24fc34d81e10206 0x1f4492868503b6 0x61615f86131276))))) (q (q (q (q (w 0x24940c28be31271 0x24c203ec93b00fa 0x15cc2bf893318a2 0x159435287211272) (w 0x24aa03ec93b00fa 0x24ec62889330ae2 0x24c42be892a830b 0x4141e24185830a)) (q (w 0x11ac71488a91b9a 0x124434184371b8a 0x28d449684bd098e 0x24ac20a847314ee) (w 0x38ac4998adf0cde 0x1aac46689310b82 0x24ec34d81db127e 0x614309807d120e))) (q (q (w 0x1a8c34182be820b 0x24ec082866d0b3e 0x24e2082c07d120e 0x1f448381050f7e) (w 0x9ec4f1407d9276 0x187a082c9bf1482 0x2c6a0c2c58b04de 0x1c7a0edc9f91aca)) (q (w 0x147203ec93b00fa 0x2f20f0c27b154a 0x12243344263854a 0x2ce05780b308d6) (w 0x120c6c280b90cd1 0x10dc059844d089e 0x2ce28f868d0cf2 0x1b92152c68d056d)))) (q (q (q (w 0x317c15bced90ba2 0x3b2c40e80b3054a 0x147c48389391a1a 0x24ac78a858d0b0e) (w 0x2da433c8565119a 0x2ce00280b2857f 0xeba1bbc71b0df9 0x207221ec43d1aa2)) (q (w 0x103413044839b42 0x103633c839684c3 0x1226225844d07be 0x37b2262c691158d) (w 0x2d5c1d6451d8e1e 0x1a34389452d8e0a 0x14de71883608a5f 0x24aa2e1c4c714a1))) (q (q (w 0x1d1c1b0462d88f2 0x11dc496871308d2 0x127c62f83fb1256 0x18b449783e1150e) (w 0x1a6e5088a008c9f 0x1b4235ac3ff07f6 0x1c4a372c68301fa 0x1c7e1fd87058d06)) (q (w 0x1132327c64f00f9 0x2bca403c44b081a 0xe469f485f8836 0x78638d81e08073) (w 0x46a258c6890961 0x1a2474c486381fa 0x1c1c25848a98e0e 0x15261cc85488963))))))))) (q (q (q (q (q (q (q (q (w 0x2b2a466c4bf16fd 0x1a246694907877a 0xa92492c5ff09e2 0x8d404042a58b1e) (w 0x24ce26980ce8103 0x193e28a864f0a25 0x2dca496cc9b1259 0xeac70449f98d12)) (q (w 0xa8c08382e894a3 0x1c941e14a5b8d22 0x35c09a43c38516 0x11ac3258483026b) (w 0x1c9449c4a7b886e 0x1a5c44289310616 0x24f45f98981192e 0x35a403280270c9e))) (q (q (w 0x249c53d83610222 0xafe15f8437126a 0x22161b081111031 0x120c40cc0d71031) (w 0x136c62f84a9110a 0x5fa15fc2bf09c2 0xafc080806114a2 0x1c44327417f886e)) (q (w 0x5fe0bf893f09c6 0x8a449584791275 0xafe1b08111004e 0x120e316817f125d) (w 0x8a46f384811dad 0x10c40e80c902b2 0x5c409a846d1c4e 0x120c49d866f0d06)))) (q (q (q (w 0x5fc49d4483886e 0xafc013892f0452 0x5fe24183610222 0x5fc08d42bf8a6e) (w 0x1a34235417f857e 0x5c40578382857f 0xe5a1b0c7051b8a 0x1c940d24483920e)) (q (w 0x84635e82108a6f 0x34da316c70f19c5 0x97c589464f8e06 0x207635b86f917f2) (w 0x10dc6e7836102b1 0x19d4381881c910b 0x27f45048ce88e07 0x249e12f860e903b))) (q (q (w 0x1b3c31e80391569 0x1cfc5048ab90d96 0x20b441580c116a6 0x15bc34b89f1106e) (w 0xe618d82f10522 0x24ae7138bb908d9 0x67c29d8237169d 0x302412f82ec925f)) (q (w 0x2a8a498c68f0396 0x2ec559493585fa 0x2d633d80b5126a 0xc1c55180af1565) (w 0x1a3c05a86690606 0x2d633d829b0a3e 0x147c0e5892f0431 0xc0e05a80110cf6))))) (q (q (q (q (w 0xc0c14d80af05d1 0x8dc162492f8d1e 0xb1633d819f0a76 0x24bc1628a830431) (w 0x4405a83030ab6 0x2d614d851f0d1e 0x5e40be8e1111f1 0x24be33d8d6c8607)) (q (w 0x10e476c8d5b001d 0x13417683070cd2 0x19ec14d8557075a 0x147c67f892f0432) (w 0xc1e2fd868f07ea 0x155e29f884b0701 0x209c31087dd1d61 0x73c2ab81a10fda))) (q (q (w 0x19ec05a83070abe 0x14e434783f50a3e 0x157c0e7855719d6 0x2d433d851f060e) (w 0x155a183c68f07ea 0x15640e783830342 0x2d433d851f0ab6 0x1f92310c68f07ea)) (q (w 0x155c0d087dd84b6 0x110c29f41a18cf6 0xfbc334819f058a 0x24c417687ff0de6) (w 0x6840e78965009a 0x2d433d829b0a3e 0xc1c310868f07ea 0x33ac5e141a18c42)))) (q (q (q (w 0x147c0d080b50aae 0x34b45f640b58cf6 0x5f447c83031206 0x19a405a817b042a) (w 0x147c14d81a1086e 0x16da05ac67b0d1e 0x2d410ac68f0756 0x23e205ac51f0342)) (q (w 0x122c5fe41a182fa 0x6842aa829b1d6e 0xb1634780b50b1e 0x277c176ca830db5) (w 0x1a3c5518b55063e 0x163c0d0867b0536 0x1b7a181c2c5016a 0x277c58c4307896a))) (q (q (w 0x28e21fac67b0696 0x2a0c1fa444381fe 0x163c0d0829b1e0a 0x1a3c0e78563016a) (w 0xfd2245c2c50a3e 0x6843478ab31512 0xbb22abc0b50b1e 0x2a2c18f89df064e)) (q (w 0x122c2ab80af0fba 0x19ec14d868f0606 0xb1405a858f0342 0x19e476c8538815f) (w 0x32406b83c4816b 0x127c2548c8c858b 0xc0e15087f885db 0xd1434b8dc905a5)))))) (q (q (q (q (q (w 0x122e2c889da85a7 0x239427183cf14a5 0x2eac1d288dd08f2 0x23e40af88ed0bf2) (w 0x235c470415f82fa 0x44003800d02be 0x1a24730415f931e 0x127c254894282fb)) (q (w 0x158e1488b308aaf 0x3a8a2dbcc7d0341 0x12ac77f46219bd2 0x182e388860a8cf7) (w 0x682192cebb0649 0x40c18a46db9bf6 0x122e2a2848a862b 0x1b9236fc4e51395))) (q (q (w 0x2c3416346e589de 0x1bce1068bfa858f 0x284a3f2cb0d1611 0x1af44b947ff85de) (w 0x42e0858a6091db 0x5d22a6c58f0a99 0x10fc43c41758cde 0x1ad627886b490f3)) (q (w 0xfd2183c675060d 0x1c6c35d43f586a2 0x23e61778ede8d77 0x9423bac4a50ee9) (w 0xe946c842518d16 0x115e2b88456925f 0x1a6a498c0ff15f1 0xff438f469b89e2)))) (q (q (q (w 0x24d638d8e548e3f 0x23f2160c2ef0581 0x36435348fd83b2 0x24e617789688d4f) (w 0x16aa118c56d0461 0x389c72745ab8d1e 0x74e2b681d2927b 0x372185c57b0615)) (q (w 0x33541d440dd85de 0x26542ba89d08753 0x1c3435e8efa927f 0x2d04127855a92cb) (w 0x3aa24b4c6870cba 0x1f724b9cc310aea 0x89459249cb8012 0x20dc39f83191cae))) (q (q (w 0x2cba112c82d1412 0x1aac04883cb093a 0xf2e3c087e10776 0x12761c183850c81) (w 0x19064d588e31359 0x1b2a3c0ccc50121 0x2e8223ec6ad08fa 0x33640f247e18d56)) (q (w 0x3dc080881093b7 0x6c00c84329427 0x35bc59281e91be6 0x62428d8291036a) (w 0x1a24271848c8033 0x127c2548ea88037 0x29ee0658e4494c3 0x1f7e2728e890fbd))))) (q (q (q (q (w 0x96425a84a512e5 0x4ac38d863307fe 0xa1c2b485650b9e 0xaba095c97711d6) (w 0x96614882cf15ba 0x145226fc4df1d39 0x169a4b9c51307c2 0x161459648cf919e)) (q (w 0x27c0ea8c62950f 0x149a04fc0ff05fe 0x280a544c1b50bce 0x20dc4158b531572) (w 0x2a2e1a288c29407 0x5da086cc250219 0x2712549c0f50546 0x162c2c289e71a9a))) (q (q (w 0x794138805c952f 0x392c146405d83d2 0xdcc1b7822b0946 0xd4c41841e586aa) (w 0x20c60c38734851b 0x2a6653f8e6b0239 0x2a8e09a86671829 0x28ea559c4771329)) (q (w 0x2acc4f583b508e6 0x297251dca99132a 0x2a661788b251d9e 0x1f3255ac70f19c1) (w 0x23ba55bc10101ee 0x1a9e62886a70cce 0x2aee21c849f14d1 0x2a8c55b8a3b134d)))) (q (q (q (w 0x19f406c8117023a 0x2b0633e8aa29477 0x39ea561c64d1a4d 0x10fc5b24ac78ca2) (w 0x7cc04f4acb81ee 0xd54345869f06e6 0x27e0bb8c630e16 0x102430685530d49)) (q (w 0x193416d891b1506 0x1c2c4708613013e 0xea204fc3c90d16 0x1fa43f389fd1452) (w 0x1f6349807c85b7 0xea64218ab1161d 0xf262f581b10a95 0x1bd22a5c3930895))) (q (q (w 0x194446745538c9a 0x1a7e33687688c1b 0x282a3b4c6791b45 0x147c2c9810d1826) (w 0x5fc496410d8d1e 0x23b203ec07d1276 0x76c0f2417f8e22 0x6162e3818483b7)) (q (w 0x3282467c70f159d 0x1040eb491b8e1e 0x112a496c1ff040a 0xf1c108493b87be) (w 0x12620380488423 0x101e0b385c3128d 0x1c841b7880b06e5 0x78451f8bc69017))))))) (q (q (q (q (q (q (w 0x28fe2c689849417 0xa1c19586771415 0x2384195871b06ea 0xa1c64189d68cef) (w 0x1e944a049d7864e 0x275c2ce80d9023a 0x9244ef837304be 0x926143867711c2)) (q (w 0x926124872503dd 0x2c3a4ebcaa310fd 0x2baa505c91117e6 0x1de44ed4a838d56) (w 0x2c5a4edc1af16a6 0x24d436c4aa389ce 0x11fe23f807c926b 0x201256ecacf17e5))) (q (q (w 0x1a1c2fc851f0b1e 0xdcc6af8c2c900b 0x2bae26e8a5295bf 0x277c03e4af3893e) (w 0x19de33b807c95ef 0x2d2a195c32b00f9 0x139c68043d787ae 0x10746804af989ba)) (q (w 0x6942898515093e 0x1a1c35e86f89613 0x50c04689e2961b 0x2a34689880c811b) (w 0x50e4f986eb07ee 0x31b21abc35713c5 0x397c5e943f789e2 0x2c7606487dc9633)))) (q (q (q (w 0x2cb621b8e1b1ad2 0x2942598c4a90a95 0xa6c53c4b418202 0x2d1e5f189909687) (w 0x2d2e1328d4b0031 0x3bdc5a54b4f9606 0x1f25a5c90f1606 0x262c5a58b55876a)) (q (w 0x26242d085651216 0x168639086a50b36 0x25142d0866f1495 0x16864c88721168e) (w 0x99411085c90425 0x6d43ff80191952 0x1aac1488b030ada 0x3cc3ee421385de))) (q (q (w 0x1b3406387dc8443 0x30e45738e0c818f 0x292e18d89f08b93 0x17cc0dc823f0e99) (w 0x144a11fc343048a 0x23442254245895a 0x2fda2f9c4910d8a 0xbc450e82d10486)) (q (w 0x13b436842438522 0x127c52946d18d12 0x23466cf87dc8e9b 0x33e2573cb5318fd) (w 0x175472b4b478da2 0x2d661f585e29697 0x2d2a2eac5d5165d 0xfc1714b2f8636))))) (q (q (q (q (w 0x14dc4c84b658082 0x23b46f88ea896d3 0x29247294b7b8e4a 0x2e6e32586570e8e) (w 0x22f404382670131 0x209c030890f17e6 0x45c02880bf0192 0x3840758c4b0236)) (q (w 0x21ac20781650b5a 0x1cfc3a58e230a2e 0x215c248849b0136 0x265c26989f3145e) (w 0xd4c1aa821b1162 0x26344ad83390696 0xae403e808b132a 0x299c1878d55111a))) (q (q (w 0x373204cc72511ba 0x7e46de84651d36 0x18ac21c8b9b15be 0x144c75486270c5e) (w 0x299c65188230a2e 0x237415c808b1aaa 0x1c941b98283159e 0x23ac58288d881d7)) (q (w 0x102420186970aca 0x107442185151562 0x3ac2488a610d96 0x2b3c4cb890f0d56) (w 0xc3c04c8add16f6 0x1c944c28b6914ce 0x22c4ca88dd1322 0x6947508ea88133)))) (q (q (q (w 0x2644392809917a2 0x3ae17f82508133 0x259a0fcc1350231 0x94608189f71bf2) (w 0x3392133cd0500f9 0xd1c54642b98cf2 0x1c2c30742ff867e 0xe442f044658e42)) (q (w 0x147c336852b0a76 0x12c528452b8b22 0x1340b1404b8756 0x189e0ba89b68c1f) (w 0x2f5a317c4dd1619 0x16662cc85450cde 0x300c43480bf0be5 0x1a6a2f9c18913fa))) (q (q (w 0x127234dc605074a 0x68408080f70472 0x127211cc4370cde 0x1d2e21b8d0b0192) (w 0x1d2c54280d70451 0x10dc3378c5114a2 0x342a11cc1a10472 0x11cc4a341e783ce)) (q (w 0x1d2e4a289490472 0x1d2a084c10914a1 0xb743a5c68117be 0x6245538bb290d3) (w 0x23742488a6291bb 0x26cc239899092cf 0x268a56ec86914c7 0x157256ecadd0472)))))) (q (q (q (q (q (w 0x38b4490455d8812 0x209473989de960b 0x322c2de48258536 0x474031881916ce) (w 0x2e5a4efc2e11b7a 0x110c146825b0f1e 0x12ec1f083ed10d6 0x10ec21c8ef31202)) (q (w 0x113c225885f0cce 0x300c19c83890fd2 0xc6c24c8a2d188a 0x17040c489df111a) (w 0x19bc3ab89970d56 0xfb63408d67132a 0x96c51681cf18ad 0x34c0648dbd111a))) (q (q (w 0x265c26083ed01ae 0x19bc6b38757132a 0x1c2c0ed41cf8d02 0x26240e7898483b7) (w 0x18c12d41cf96be 0x45c08e8d9f01ea 0x73a25dc0d307db 0x21a456e823908e6)) (q (w 0xcd242fc74b18a2 0x1aac3e5849918d6 0x46c44780c90b82 0x359c1708117134e) (w 0x277e4d484150d02 0x21b440c82710b79 0x269c1f6811d0b82 0x277c18a8d6701ae)))) (q (q (q (w 0xfb64d484150d02 0xfb21afc5c106bd 0x73c5af885f013e 0x31443a588690472) (w 0x11cc4cd409f95ba 0x31440e7809f07db 0x8e456e88690e96 0x33241eb838e813f)) (q (w 0x21820e7c9fd1412 0x27e2cc809f0472 0x6842218825018d 0x1f4063c29b0ce2) (w 0x1d2c2cc8c51013e 0x27f45048928813f 0x124440c429b8b82 0x9c420c8069066a))) (q (q (w 0x34c6cf886f023a 0x261c48988910976 0x54438589b90d56 0xe3e1d9845e866b) (w 0x1d8419c82e701c2 0x199c14688b509a6 0x190c15980bf089e 0x332429483890c8a)) (q (w 0x2124421873f185e 0xa6c66087d3109e 0x1c2c4dc83350636 0x266402b86270b82) (w 0x15fc340823902a2 0x31c03e89130312 0x2b744c3866f1356 0x21a462885990e96))))) (q (q (q (q (w 0x4c40a3409f813e 0x1c84629809e818f 0x8dc2f1409f813e 0xa440c484328263) (w 0x8e661f883e828f 0x3322146c7211b35 0x82c23243359c42 0x1644245852b125e)) (q (w 0xa3421b80290a3e 0x3c2a146c7170cde 0xa341cb89070212 0x22146e787590e46) (w 0x8e44d4843702b2 0x28245ae428d920a 0x10a21ebc5c113fa 0x9945b8809d1202))) (q (q (w 0x170420a88170c3e 0x293449189b907ae 0xac24787170e46 0x271c685857d004e) (w 0xe244cb866f0d26 0xf9422384410922 0x314448589e9051a 0x27633786810d42)) (q (w 0x1f3a146c66f1b6d 0x32406b87af14a2 0x27604e8229086e 0x27604e82391351) (w 0x8e60048d2b0a95 0x45a1ebc31b0d9d 0x2e9c62644298442 0x110661389988867)))) (q (q (q (w 0x50a221c1010fb9 0x1b2c26685c50626 0xd144fa86c70b92 0xa4416480b10d56) (w 0x1f2232c8571092 0x2f7c4d9448b9c0a 0xb3c6448a86891f 0xb8408e80e100a2)) (q (w 0x22443cd877301a6 0x2584187831b0be6 0x170448982911dee 0x152e560811c8a57) (w 0x1f42bfc6a701b2 0x30fc4d589870a56 0x15942ca8591091e 0x38ac04f868115ea))) (q (q (w 0x14ac6b386268a57 0x18146ec452b8d02 0x88e111838a8b23 0x16d21c5c4431a61) (w 0x2d041c040ab8156 0x5641468dcf0192 0xc641234159886e 0x34c2123c2c90162)) (q (w 0x25821c5c38b01ee 0xeac243444396de 0x216c3f18ad7115e 0xca443e835f04e2) (w 0x110c03e88df06d6 0x22fc45388b1082a 0x110e371845509fa 0x37fc3ee803d02b9)))))))) (q (q (q (q (q (q (q (w 0x3f4625886311be 0x16562488158890f 0xabc39f88490d96 0x2fc243807d0522) (w 0x3f41b58117061e 0x27c34084430dca 0x14ac48581a11c56 0x110e58585650d56)) (q (w 0x28b465e82e11105 0x27cc42b873f0522 0x42402084a0890f 0x1f446f87dd0756) (w 0xe2c05f84bd090e 0x3f44318c4b022e 0x62c05540418342 0x32f416682cf0626))) (q (q (w 0x25845a9873f185e 0x2124421826f0522 0x319c3f0815700fa 0x1d640ac83650922) (w 0x22ec45885c1082a 0x249c02088bf114e 0xb2405886810672 0x1b8c48581a11c56)) (q (w 0x2c2c2b2852b013e 0x10542ca81568157 0x68445f88b10b82 0x125c5048432890f) (w 0x205c2d885ed0926 0x187c5ec815714d6 0xd7e2e086ab06be 0x35fc249c0c904b5)))) (q (q (q (w 0x312c132835f16ce 0x424777435f822e 0xe2c25e835f086e 0x10462581170686) (w 0x9946cb848701fa 0x2c434080ab0886 0x242c0d08e2b0592 0x1594295809f0dc6)) (q (w 0x3f466140419616 0x1c7c2058b988157 0x216c21b821d0e0a 0x22fc453848704e2) (w 0xef41e383a50156 0x38b429584fd0082 0x15944858c511c56 0x6842ca40419616))) (q (q (w 0x1ddc353421d9216 0x226c07082e086bf 0x1f41488a2d059e 0xd144858e2b06be) (w 0x33c503885716a6 0x27c29584c7043a 0x124c08b40418082 0x10dc07e81091896)) (q (w 0x28b417088928213 0x2d4c16780e1098e 0x42445b834508ca 0xd7c248807d0522) (w 0x24544e089bd02b2 0x3144715852b0082 0x10604f890b0342 0x10477b835f00f9))))) (q (q (q (q (w 0x272020ce2b013e 0x2ada020c0410762 0xb84069811d026a 0xb6c2824159886e) (w 0xd140ac889f02ce 0x42404e8d111186 0x62410e866f0762 0x2a5c4f3841500fa)) (q (w 0x26544908a3b138a 0x38b44858c510082 0x27c16480b10d02 0x2652020c52b1c56) (w 0x359c4d3821d88e6 0xb6e020852b0d02 0xd7e59d8c5b15b5 0x2af2221c4730a55))) (q (q (w 0x205c44680d31502 0x6244b085f31506 0x119648782911dee 0x1f453a854b0d4d) (w 0x14ac04f814f08ca 0x2d7c5a489890b42 0x31444858e2b121e 0x11963378757013a)) (q (w 0x34c53d8d9d021d 0x124424c888d05c2 0x27423288b11266 0x26144c4866f0eae) (w 0x104295809f0592 0x20a2232c5a118a2 0x110c23244878d02 0x18c436444385b6)))) (q (q (q (w 0x281c1388ad7023a 0x213c17080d30c3e 0x2a0c2f9888f102e 0xa4477b8c3512c2) (w 0x110c488857f00fa 0x38ac04f85c10afa 0x121c04e8c510082 0xb6c232852b082a)) (q (w 0x1194628804107da 0x268a04ec2db0a56 0x242c232809d08e6 0x106295804105b6) (w 0xa344428dcf0905 0x27e21c88c6813b 0x170440e85250535 0x38dc03e428d9412))) (q (q (w 0x35fc3f1842885b7 0x10a60708a1887db 0x1b32221c0091be9 0x39ea232cd0b0cce) (w 0x37e2d180df17d2 0x121e009800f1395 0x110a249c41710e9 0x17b40484443801e)) (q (w 0x129425a84868943 0x68434d8ec10a4b 0x6f411d8db48a57 0x223a0dec545035a) (w 0x17b45bf454b8932 0x4122bec5c5092a 0x137424341058e42 0x137628b85130846)))))) (q (q (q (q (q (w 0x15fe18c8d430d91 0x19342d38c290c19 0x16663918a2a8b2b 0x1412287c49f0a1d) (w 0x188470f45a382d2 0xca6194807c8b7b 0x14ea2f1c67f1739 0x166c32b8a490c22)) (q (w 0x1816020866d1bc6 0x1682308ca8f1221 0x1c843ac8613149e 0x3a3c64646219226) (w 0x1a0645384df0a6e 0x342c18d80bf14b1 0x220c1da874700fa 0x19bc0688823095a))) (q (q (w 0x248c1a28bdd0cb2 0x24243ac89110bc6 0x664390868105ba 0xed631085311242) (w 0xbb428b8dcf0a11 0x2f7432c866f076a 0xed631081990e42 0x96c2f1c0691bc1)) (q (w 0x1454176841f0556 0x3b64224425b8a26 0x96a340c2ed0c43 0x1a0441184e9095a) (w 0x196435285a50e8e 0x1043378bdd09be 0x96e39183b5123a 0x1cec42b8ae708bd)))) (q (q (q (w 0x14c44904681941e 0xe7407684d30d02 0xd14020891701a2 0xed448e89230c22) (w 0x19bc12d88a70e46 0x355c48782dd1212 0x319c03e425b8cde 0x18462b38cba8a63)) (q (w 0x131c0b880fd114d 0x1042d287f682e3 0x28243f04681876a 0x217453b884f0a06) (w 0x248c5c985e70d56 0x1a04488866f0eae 0x245c48a85670b82 0x247412d89130082))) (q (q (w 0x4d43e34503876a 0xb8408e8d9f01ee 0x38a2340c43701a6 0x2fb467c89010902) (w 0x10dc020807d14e6 0x1ba425e81708d43 0x1a84576883d1452 0x1aac43086811106)) (q (w 0x19b43ab89230bce 0x244c3618041122e 0x140c1da891d04b6 0x1e444894171960a) (w 0x5c60b8891104b6 0x13c450084051625 0x11e4487425b8d12 0x140e0b8891f076b))))) (q (q (q (q (w 0x113a340c3391439 0x1452350c64d0cbe 0x139c17646a78e22 0x244c38885150a2e) (w 0x1f2372c9230a06 0xbb4289435f86be 0x243c6bb84e30d6a 0x1c440b8891f0dca)) (q (w 0x140e49185031226 0xdba372ca1b022d 0x16f2374c3731d22 0x247c06889170bce) (w 0x16f648e850302e2 0x335a382c0bf1c79 0x1a5a38fc8eb054a 0x1cee48f80d111d6))) (q (q (w 0x12e0258a1b0899 0x159466b851f0cf2 0x1a3421b80d10d2e 0x19e4176804a8e97) (w 0x335c34687c50a3e 0x12e21b856511d6 0x286c25e8e1b1b05 0xb3c0708a5108d6)) (q (w 0x20ac1488b531452 0x1d2c1a2807d106e 0x299417688a714d2 0xb24068868d0f8a) (w 0x1c945e8474b886e 0x248428183450b7a 0x16f431288a68b7b 0x248a2dec4371c36)))) (q (q (q (w 0x169c25e84e315a2 0x29a422688a700fa 0x16f41d782ed11e6 0x10dc50d8e1b1242) (w 0x18322d3c2c90096 0x11341a2864b19a2 0x16f400d82ed1246 0xb24068804b0b4e)) (q (w 0x5c448f42ed886e 0xbb645382ed0b7b 0x2a9c41681710e75 0xa44441831b055e) (w 0xbb405f8a7301a6 0x394437b417181a2 0x13c23042ed8c02 0x40c2628da908d2))) (q (q (w 0x11863de807c809f 0x10f61e384ed0879 0x1b3214fc29f00f9 0x37c56386a30a6a) (w 0x113433386590896 0x19e415b40df8cde 0x14d606b8b30856f 0x2522300c71b0db9)) (q (w 0xbcc4cc860d966a 0x2602366c1d917e6 0xc6c44784ad052e 0x1b2c1878c6700fa) (w 0x35c34b882d1412 0xac56b8116852f 0x34c2568981029a 0x1cee18d85308dbb))))))) (q (q (w 0x269c18786dd111e 0x1dde51f86968dbb 0x1b7423e88431562 0x132403584cd134e) (w 0x11f42558e3488fb 0x1c4435a447d897a 0x64c03e46dd9a4a 0xa9e15482a68327)) (q (w 0x1f2370c6e100f9 0xc7c03e42c38586 0xc9e193807c863f 0x1f206cc0d900f9) (w 0x2bd857a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(5,999912927401312391),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,2576123542325499870564838168502313),(13,1148541614467727495),(15,37783101291044110716018729),(16,62871669684270893469147278),(20,17047003262),(22,11342749829),(23,9408663730893022838934),(24,8560329707622524969126),(26,93997782959210404992327709),(28,20771641885506934479092479140827562013),(29,130868802688602808906743815),(32,2040039),(34,122607224676495),(35,999899734738272415),(36,15436669071),(37,68010010273022085463613480),(39,1035949974515802280),(43,139103523110999),(46,402913099889380481749245399099470516371460),(53,15099961385),(56,1052281677784264068520481103889),(59,8117490733720443977873),(62,1474612),(63,887303695934529673),(64,918838238302544004),(65,77078097884002593556127901),(69,16980385975),(70,470474342650882534234549002381),(72,309519165997544756919495245870),(73,9371806280889344049310),(76,1013410529593393224),(77,3547423),(78,5152348602384125257348516043571358),(79,134155116716180),(82,314474553079800153585719410768),(85,118211393142943),(86,129660504112334830194294803),(87,127008962437301),(88,1491011),(89,8523427206779433664659),(90,8707908163813708087502),(91,846763051743076492),(99,547226323740560419559297925260),(102,13154820243),(103,314474553079768622890031177759),(104,11274756136),(106,963869836059918422),(108,1220660),(110,421967749017621098016838501415330152333316),(111,1121517265642389652),(114,8377635460247446709232008524611634),(117,9445881516150924697762),(119,93694961005834405560000519),(130,1121528809239339165),(132,127008022716529),(133,118209782366367),(134,76775645023141755545378985),(146,1010191111469124477347149619227),(149,139103656943721),(152,1135037413527748797),(154,134154512572549),(155,6247232240250835160568904196268059),(158,756686110923473028),(159,3166850113202627131669033295454382120826470417),(160,132506252443856),(161,34894767858756870265132534910787480476180216758316),(162,517278381691273795611808827939139029704712),(163,2109620692288900960890302295777300),(168,17181909175),(171,314474553079800153584981114928),(172,1135041260945645692),(175,140200551743609),(176,9408956502255955337336),(181,711654512695975969),(183,218259904036963),(184,569520428081484892646987456552),(185,140204712960173),(186,16711950460),(187,140200014921878),(190,140202833797270),(191,140202833830071),(194,111225787599515054718165033),(197,107598382910851807147368453),(200,10773348923201055662084),(201,95119098552372),(204,136905372770529),(208,1966243),(209,810742502202318980),(210,140753663434957),(211,1026915284316102788),(212,139646433435745),(213,1026919682631049348),(222,2832529517943985306995213925517512490407485446),(223,1134994527406293116),(224,6862977018274482765959),(226,990907377279729725),(230,16979533911),(231,69292581090522209244604207390913757188),(232,819750800968704134),(233,8783169831047500055721520677691433),(234,1035923583082487942),(235,1035927981531652230),(237,631424684744693999656936685725),(239,127008022913159),(240,1139543212245262498),(241,131949516365865),(242,77380661402831321063293072),(243,134155721130132),(247,15033868457),(248,14429610120),(252,1098993767866859653),(259,1148550411231920335),(260,38085074311364760144543774),(263,13208422760010325221414),(264,77380661402831324217852123),(265,21104029996760417836185813808983744553),(266,8560329705974398378119),(267,93998668456996079970009126),(268,102266259734690),(270,138546787393623),(271,2150158270771006118243477641109550),(272,1080951331877863556),(273,32519615815150316170870776291770212797987693215790),(274,113945944534654265380479021),(276,136903627669652),(278,9445872510600199241890),(280,255046175978743030759926603796),(284,981897979001733253),(286,93091014604860055328366597),(287,70622499146272974635121726990330511407),(288,9445881507354227892414),(289,3456780220052196516919280683034774613589639172),(290,140752589668509),(291,2535563662182935433296210846433284),(292,1085485170088550486),(293,1148557008301646014),(294,2231322579063310801896093310566414),(296,9408947489558471786679),(298,8560329707621518287023),(300,767615921090031294442459283476),(301,9445881522746920943823),(304,131402243891334),(305,7748474768760792842387),(307,12282208308),(310,125909316911319),(313,33853833920188962826453008),(324,1085491216597000332),(326,126035977494082992298827836),(331,37388878146435774266214955287858298936),(332,11437373169657520111635),(333,126035128889807458127020068),(335,12013690932),(338,1085494519158989007),(339,837769598262722613),(341,1013423726283423879),(347,8892371100950639263949),(348,1031445275376910484),(350,103365100077108),(351,1040453574143393942),(352,257522055762161382530610438152),(353,1098976176620339252),(354,113810326331526),(355,139104932503700),(361,314473343821704931506752053270),(363,7181353014),(364,9445881521099197178046),(365,1121499673254854708),(366,16711950519),(367,11437445230550093045801),(368,1286294),(369,104465886920854),(373,6973540362734121967669),(374,633902378359595188228338614447),(381,130870721258093759498174490),(383,2576128490155799620174094440693791),(385,860288146155643045),(386,126035128795207673676472356),(387,1139548160517578940),(388,7708078289670069414946650274046002),(389,7646782895130054720405976321114141),(394,100615448461398),(398,12617949362),(399,12685107252),(402,16644833367),(403,12684992564),(404,12684861492),(405,16980090932),(409,1026943868463816800),(410,93394131760212470410018852),(420,1103502867602579604),(421,105015642783906),(422,125909182554260),(427,860291443549528221),(431,1153061703212212276),(432,9187478466033005797508),(440,1153054008510218415),(443,16980517083),(444,9445818463007429746864),(445,1108005919286091926),(446,13577884560991651110985),(447,140754468610253),(448,887298196832829572),(449,896305396087570564),(450,950348591616016516),(451,124804368744580),(453,8855477608954727776388),(455,103366625956794904290566166),(459,125358017388676),(461,9003074085041039228965),(463,108202698242201285311119367),(464,108203030288100962368938063),(467,122060220784775),(468,1715937986065399849),(470,117661570228358),(471,126457663250566),(472,17114800343),(474,92367097700392),(477,15053020595190753755202),(479,923326993851793540),(481,1085498367919530129),(482,932334193106534532),(484,108203030288100962167283753),(485,4237314471934693842528054887920280583996391470),(486,1040455223410442399),(487,123709890871459),(489,7708226811039982178460666365280333),(490,172884213875445638383925584918761343156265),(491,14020088505352482889757),(492,108311828643912),(494,3948067158065498464297),(502,1080963427042754705),(503,1148522920622260386),(505,113945944521174806136946767),(506,1031429330310701218),(507,9408956492909435781240),(508,128452427041132916653998094),(515,35560540600268916693626272998060449821),(518,134703866224772),(520,13134568225872583925796),(523,131947905556497),(532,106693275069710118836174903),(535,2150150844642001512495151921020932),(536,140203907276969),(537,4237311749177297981555786200275051154778791982),(538,1787978535861379090),(542,1148553160346525911),(544,1121523864926158934),(545,981900731069595794),(546,1108009218089869462),(549,14765555860),(552,14362288225),(553,1153060608667254932),(555,108203546837467422681391177),(557,2531914614652254937633266160316485114300921305664575389700),(560,1121500773102043188),(562,9003038028202379477124),(564,122060220711062),(567,12282224788),(574,68009973131810118270935081),(575,140203907104820),(577,76775202269755489448607876),(579,131956026753228),(580,990907380769390724),(581,140754200477748),(582,1108007568553951367),(583,1121531563252514912),(585,1080943082923106385),(590,7932829615108083712054),(592,2576175538829833561149505236582446),(593,633902378359595187675495465104),(599,990907379360178324),(600,9408979014206107541666),(601,1153045213625245893),(604,77380144848943670346965168),(605,100615851221105),(609,1144031963700273247),(610,122060220809399),(619,2150173131189928875084353894891550),(620,144295676237479092629783422816950273032236),(622,77380661375801479445201041),(623,140752589643935),(635,10067517575),(637,299612925378680540035212025897),(639,1335348),(640,9932873797),(641,11275321384),(644,9003038049645675290756),(645,1117020816129425449),(647,136904298946756),(654,1148555360108077278),(656,15436906723),(658,139104328851662),(659,2576168110282645202702860428959782),(661,77380661434358721303863511),(662,9408924972111030304974),(663,127008492937414),(664,1540148),(665,139648648151166),(666,15101173893),(667,16175079629),(670,136904567349417),(673,421971238626495623837783361260723659489286),(676,13208765033582005379170),(677,7895909093815544946774),(678,9076883578784258318534),(679,8449613206687204286623),(681,9445881518900643741918),(683,1117016417478754424),(686,8560329704324594188454),(688,125906229469331),(689,314473645684224953690861387807),(692,126459139006569),(702,1416267480067752096550160367624577235917570077),(703,940927521757234823741596647469),(712,9445881510652964102334),(714,77380661402834072996921559),(716,75263933877869715160621157),(720,16711024712),(721,106389051217826614903824401),(723,569520428081484879452579487784),(725,614090803816416130059610931383),(726,389300641935232441916208542080267184160785),(730,2150098843603716459575852614696964),(731,127558852305022),(732,1107986125593870486),(733,93091014622876103306788905),(734,11275272232),(737,314474552489432272435614580767),(740,309521885453296455196713787433),(742,277331515939669825596911108140),(746,38388007003777839204630584),(750,77077913376038260135559344),(751,1080994217999302828),(752,1135039063399170220),(753,756685561167659140),(756,126453837250588),(761,8458074322377402419114149098725417),(762,14462751817976295047214),(763,139647976980508),(766,74357830281905344559308966),(768,139104395952301),(770,633902076091224275676239921320),(771,1148557008704086178),(773,140202833731759),(774,1008928376750866486),(775,8191250689517163757703),(776,13134644792563942072388),(781,6287920874923119923884510396432406),(784,9003042553245839540430),(786,14429708436),(787,138555176222816),(788,89464347826474012186419205),(790,1148550411634589886),(791,9445881510652964200638),(792,1032478867289171909012273487901),(800,881482829618542753614930550825),(804,74357424408490929508958342),(807,140204713058509),(818,72846304058985436283216034),(821,123157516836918),(827,1139543211237883956),(829,139103053660256),(832,11437841579752894668822),(842,14429905032),(845,1153061707843297487),(846,16980263069),(847,136904567087273),(848,16845930644),(850,17181909224),(851,140202833854672),(858,1153061706769506511),(861,9335151512112028041378),(864,1884323),(870,8190899357064282710057),(872,140202431144086),(873,1720444882952609823),(877,15570641059),(878,140202833797327),(879,123709488029855),(880,134152365252660),(882,92369044160552),(884,1153060609002553506),(889,95117487751301),(893,1153061708313116862),(894,140754468872411),(896,108203546837467422882455593),(897,77078356160951921304895650),(898,93092785803076889464971293),(900,16980304029),(905,135254830145734),(906,13208364209366677250121),(908,16980517089),(911,8892299031258617290857),(916,849258302821425414186044153894),(917,1906761925468508367274303178326035),(918,1787965337157812228),(919,11363757331797856657444),(920,633902378211768997221594579055),(921,1823994134176776196),(922,1842008532686258180),(923,1099002015009448084),(924,126035128795207673676472340),(925,103362482118685),(926,3514653),(927,3547445),(928,9187541525778134745284),(929,1769972931565568044),(930,419244492735331102007930362238493387800582),(931,2023557),(932,7896021713497137275014),(933,571996308160055636154087039016),(934,140202833854683),(936,2474681780119004701627357191184404),(937,1116992766971650089),(938,2576128492272046993798201285656620),(939,17114800372),(940,17181909207),(941,13208440776058035019846),(943,3514655),(944,14093884498192089202719),(946,125358017388692),(947,3219749),(948,1085497268072390820),(950,125908175003669),(951,252559716987521837668862312452),(954,1153060608466002139),(955,13872915380276065402921),(956,3547433),(957,126035017979635242799349786),(958,126941712344346214680379418),(959,1783483730447679532),(960,63140865380791355923420545956343824413),(961,3137895),(962,1842030525603495980),(963,2089338279360887753966861708214294),(964,14942340130748496445506),(965,210015244607582),(967,113260906135695),(971,108202919607636519910301769),(972,31737428024996221322945990795324604424),(974,314470925933343354736255344681),(977,2576175538829575279709225532833823),(978,15302303891),(979,1878068121400131634),(980,74357719601440902302277839),(981,208915598762076),(982,132506252443793),(983,1144032512986611838),(984,3318085),(985,4464594007626447396902),(986,67),(987,8302025738899525197974),(988,1720444885033402430),(989,3481929),(991,16712081577),(992,118210789040294),(993,111225344864155832655675433),(994,1040455223410835663),(996,1026900988382969956),(997,963850594338021462),(998,1134987379439861884),(999,1143994578694602878),(1000,3383639),(1002,3449175),(1003,3023159),(1004,732891939054749636707565772838),(1006,131951194325124),(1007,1153045214095057055),(1009,12147892357),(1010,139104932864181),(1013,3514721),(1014,963850593599782998),(1016,819735405523927094),(1017,1035908187637710950),(1020,105015844151461),(1021,3481957),(1023,3984960646211910934569),(1025,139646433435735),(1026,77077913371533558110601384),(1027,990907380433846404),(1029,1121528811118567586),(1030,2271899778577775274351287710793772),(1031,125906229543045),(1032,1008886589873487968),(1033,279808000370424893023302664236),(1036,14765072517),(1037,3481969),(1038,126035128867289459990233148),(1040,1860053722890649650),(1041,140752589652175),(1043,80273342496840),(1047,14093884496544566468639),(1048,123615100264526885496700934),(1050,3088737),(1052,1040435979809554582),(1053,1121522765482082451),(1055,139653010145367),(1056,1035947775090065607),(1061,1044961022799282309),(1062,14094467253),(1068,1148555360443572383),(1070,14093884498193632993367),(1073,14429708424),(1075,1108011966600462519),(1081,107599010140683813456879657),(1084,135254360244371),(1087,990891434696556676),(1088,9003042556542897651821),(1092,16980386007),(1093,136904298971344),(1100,89467041415934979422363686),(1105,1153049059701104804),(1106,38388006967746293205286953),(1108,77078356178959722744570018),(1110,136905372737705),(1111,711649014467035166),(1118,419245489656327940694835022077740082954246),(1124,14056855885013754445856),(1125,1153060609405583580),(1126,21103644608692609047026881622398394412),(1127,140203907334313),(1128,131951328641156),(1129,127005875339411),(1130,1032473428561865710277509947433),(1131,657599221734514775),(1132,125352446599209),(1133,140750106345637),(1134,1032508487521463617753536962601),(1137,13134545706772720951337),(1139,9408979023553701060770),(1140,419245489656327940694835022079388746301444),(1141,126455112474729),(1142,1153061707440677047),(1143,1026920232789540996),(1144,1153054010859307153),(1145,123709488152735),(1146,9445881521099398504638),(1147,12148088965),(1148,11437553313092724973609),(1149,314474552489409743442361442333),(1150,37783396483985286678093865),(1151,131956697145449),(1152,1135030266232430748),(1153,1148550411634647206),(1155,1144037465621373086),(1158,589386673116797172426522325793624188682246),(1164,1153058406556688550),(1165,1148550407473348765),(1170,1148557009375387855),(1173,9076834030390988685449),(1174,70126183859674299409703076),(1175,8560329705974398599375),(1176,14429905031),(1178,5192923331761572853469155495108770),(1179,108202919607636518030991401),(1180,255046176163273525740431646761),(1181,120960306487444),(1182,9076834030390988685460),(1183,1135033558257049705),(1184,963863238788849750),(1185,1117012568181407864),(1192,11437373172956122243091),(1198,1116993323036344440),(1200,37783101282014371540017193),(1202,1148550411634614491),(1203,1032479775533247770310637690921),(1204,631425288912419899384035377314),(1205,9482747978302466326696),(1206,14130485214428430483478),(1207,9408852890874270728340),(1208,38388007003766291043885087),(1209,140752589668557),(1210,13208949690512576405571),(1211,131956831363177),(1213,13208332683068834390054),(1214,1108001519562055830),(1215,1153060608935756001),(1216,15101100189),(1217,93696437038111870624899103),(1223,140200551743650),(1232,105014904504479),(1240,76171182117838041390874757),(1247,1153018272503029917),(1259,9003001999404957769862),(1261,1072087508158732360147104243748),(1265,103915527094429),(1272,4464580473187998277652),(1273,1720444885033271358),(1274,14093884498192558907423),(1275,126458267099270),(1276,9408924967162288111778),(1277,140202833838288),(1278,3416421),(1279,279807698323500494243930701892),(1280,1148536116574019782),(1281,933438225492831269580582469654),(1282,3383607),(1283,14093884498192760234015),(1284,3416445),(1285,113647329042470999075725398),(1286,1071984270166614182),(1287,14093884498193834369086),(1288,1153061708313116883),(1289,1008924524165496928),(1290,64987363592510298475495519),(1291,542270936400149693301561327748),(1292,106692389477358200485765142),(1294,11437526295343385714710),(1295,93694961032856553415680031),(1296,1153061709319864540),(1297,1148539965200285846),(1298,17114521759),(1299,131406002446473),(1300,3383679),(1301,9445304991619027361893),(1302,38388006895683748747452445),(1303,38388006873161902319960095),(1304,9150611998933997396054),(1305,3121521),(1306,309521886228302930912586989648),(1307,14429905059),(1308,1040432131183132807),(1309,16912916604),(1310,9408884439714182652111),(1312,1153054008375787679),(1313,13208364209916567396422),(1314,210564597743672),(1315,1148557009576755388),(1317,37783396443427600794361876),(1318,141295700902008),(1320,1040449725516660871),(1321,140202833854684),(1322,140202833838239),(1323,5497674726698989838389),(1324,215420307399721715249061290004),(1325,118209782268051),(1326,11363739315200122454036),(1327,15827743316089871400992),(1328,123709890871368),(1329,131956428636247),(1330,1108009217821393055),(1331,1153054008375959714),(1332,14765670581),(1333,9999646748),(1334,102266461036706),(1335,1153018273174143135),(1336,136905774579798),(1340,12148162724),(1341,134155183825043),(1342,12987512183940916576288),(1343,12148088979),(1345,314474552489270128005286756381),(1346,13221675141),(1347,732891031327367257607949852680),(1348,2576168111189339567413832309989417),(1349,9297870651718048931895),(1350,262470492037476332793191841836),(1352,139103322169492),(1353,17114259603),(1354,1107986125593690175),(1356,51177732271744540592822693277680771078),(1357,314474553374930038865850195999),(1358,118209782030471),(1359,77380661380311127124476073),(1360,2150190453584585897409895756611588),(1361,1153061708514468047),(1362,139100905914530),(1363,3416373),(1364,1116972980930379896),(1365,13208364209916567396390),(1366,1044937379474096264),(1367,1153060607592603709),(1368,3449209),(1369,138546787590231),(1370,9408924972660920287408),(1371,1135025313731870844),(1372,3383655),(1373,15101288629),(1374,81368692539408),(1375,116010759012502),(1376,12147826821),(1377,138000857333908),(1378,1819512527466643500),(1380,9371806280889343991966),(1381,140202833797267),(1382,14093884496543895789647),(1383,140753663148201),(1384,314474553374930038865783070751),(1385,9076834030390988685446),(1386,118207634505758),(1387,83021986971678),(1388,703187724824897537175839735820),(1389,1153025970359517329),(1391,633899657944387576350782062754),(1392,314470925933343368481358725158),(1393,140754468339869),(1394,1040445326731427912),(1396,8855464099249048592480),(1397,140202833838299),(1398,14020097521897922011165),(1399,1157562007794188374),(1400,1212425),(1401,17114603739),(1402,16712122600),(1403,103915527094324),(1404,9408852910117939150934),(1405,140754468741327),(1406,3121463),(1407,314470321470415540720478142508),(1408,371413446070785582392838266916),(1409,38387195256937462955900969),(1411,10537205893),(1412,9445818456959444762710),(1414,9445881510652762874046),(1415,1693419987928547369),(1416,3449161),(1417,9445881522749001547998),(1418,1711436585126060123),(1419,1153054010859307215),(1420,945894393560867997995703713862),(1421,1153024870982107281),(1422,131951395651716),(1423,1724947384947671100),(1424,111527244034444843116969992),(1425,125352446664809),(1426,11363464596172743024676),(1427,314470926191642825358326612016),(1428,11437260579666835972134),(1429,1720444884026613847),(1430,1139542662221324422),(1431,314474553374948058761917800477),(1432,123708816654469),(1433,314474552489270129104798400543),(1434,14899929271),(1435,1121528810648649885),(1436,8855464076159572877366),(1438,9445818464106941382829),(1439,1139515721770090655),(1440,127008023134343),(1441,12282405028),(1442,102266460979345),(1443,5172638444463715895991878848528532),(1445,38388007003777839204368440),(1446,389300641935207681905832873525591345864708),(1447,5192611326740677909274215798186025),(1448,130870057148278909912268808),(1449,3547447),(1450,140754199838772),(1451,1148550411634647175),(1452,1135037413527888044),(1453,131956831232041),(1456,9003038048546163638420),(1457,5192923331761572848966106965835986),(1458,104465886683271),(1459,79172421296209),(1461,1720444882952634419),(1462,3481897),(1464,9372026932528314458153),(1465,9408947495606255190178),(1466,93695551301644764466978838),(1467,134154512662621),(1468,134154512211989),(1470,8855256897381701705751),(1472,8855148793948214386743),(1473,38388006873161902185701407),(1474,963870386419851397),(1475,732891031327367257607480066056),(1476,1108003719926767639),(1477,990895282786115731),(1478,1144037459110846537),(1479,129359674799147903906914324),(1480,125908846542981),(1482,9372067513303472726089),(1487,1228821),(1488,14020088513050473963612),(1490,314474552489270129104999727135),(1491,14020088513050473570349),(1492,284377893859581741964303672503540174671538277199265798),(1494,1153047963545354439),(1495,314474553079800153585719427120),(1496,1711436585125765173),(1498,1013430876867518663),(1499,134154848600212),(1500,126457663250569),(1503,9445818464106941358256),(1505,14430011573),(1506,9408852892523538170004),(1507,132503634845858),(1508,13134550211474074664996),(1509,9150666049822886010953),(1510,1148550411634221218),(1511,1121524411662123108),(1512,1153054010859249871),(1513,14093884496544566927454),(1514,12987503176741796053024),(1516,314474553079809160784370073648),(1518,17181909238),(1520,9371954918371362455710),(1523,136905574064343),(1526,14765711541),(1527,118210789040275),(1528,73752924618707915652055245),(1529,15100870713),(1530,1153010575720292497),(1535,1085491217536819362),(1536,68916889132202542184505492),(1537,126035128867289459990429732),(1539,945862965953724135466091339807),(1540,8781695141208258961583),(1542,1153054010859167901),(1543,9408915964910768808070),(1544,74357424422001728390611081),(1547,14093884498192089145375),(1548,10537320584),(1549,128150822743997068924469279),(1550,1153045214363574429),(1551,3481959),(1552,8781695141205171814550),(1553,1031448023820116116),(1555,16712007905),(1557,13208422760010325221446),(1559,3449189),(1560,1035947774888738918),(1561,1144032512785285246),(1562,8412679160296561352741),(1563,7932901679850289528979),(1564,93091900048575593386975273),(1565,12282224661),(1566,111225344864159682557190192),(1568,14020088513050473963580),(1572,141304357847136),(1573,1228933),(1575,136905708314793),(1582,1153061704151875741),(1584,140204712845471),(1585,140200014921894),(1586,103366240837765),(1588,1368199),(1591,1153061704957239458),(1592,126451958226985),(1593,100063679012918),(1594,9445872513900143747260),(1595,117659958976566),(1597,1080981565830127687),(1600,1900515987555285396274968181556739675151916997095496761350),(1602,16980582583),(1603,1008926177124515936),(1605,1080943080238358569),(1606,981897982156013608),(1608,13758783636),(1609,108202698242201285109932073),(1610,3449191),(1614,14093884489946423025695),(1615,1098999269451800733),(1617,1135011022027219100),(1618,1010196854899879905402200621122),(1619,74961333834901890245099640),(1620,38387896242220013063675951),(1621,1040432130780577942),(1623,1148557009710989502),(1624,74357129229031411410845828),(1625,122060220588179),(1626,140204712468642),(1627,1657386792460812368),(1628,76171329655755785660235909),(1630,93091014604860055328464916),(1631,208924121587772),(1632,14020097521898996146236),(1634,1711436584052023325),(1635,9408965508355497582782),(1636,107599010140684363212816420),(1637,9150580475938179620984),(1638,1112516666678870180),(1639,1720444884831576111),(1643,125355600846953),(1645,118211661512887),(1647,11437841544018766741542),(1653,108312969494662),(1654,127005875314835),(1655,262472305979671133941301526556),(1656,968378385771700374),(1657,118203875909655),(1659,1720444884026351671),(1660,76171329655755785660235924),(1661,309521583996821001806822211640),(1662,92919404068999),(1664,981902380337037398),(1665,1153060604170485919),(1667,67103316016394208050987140),(1668,37783101282012172315336733),(1669,1099003667498041476),(1671,36573843218337834285170696),(1672,9372080983420290474079),(1674,2941239),(1675,122408425186410819356295234),(1676,14093884498193834369118),(1677,38388007003775639510040632),(1678,1004420922859913246),(1679,999917328669073543),(1682,140202833797328),(1687,113945870734198511432958029),(1689,1720444885033402462),(1690,77380661420849022000152751),(1692,5152341178370925285346085134778534),(1693,107599010100150317097787465),(1694,130307430326404),(1696,9150566960191495512184),(1699,131407076188294),(1702,136905708413157),(1703,16712081640),(1705,9076870068535266394247),(1706,1085491217536663709),(1708,136903292125332),(1712,139103322013844),(1713,9445872513900143747292),(1715,16980582646),(1716,139103322169477),(1717,1071983720276615337),(1719,89767428043307229095829545),(1720,1085491217536721055),(1721,14429905044),(1724,117659019452456),(1725,131952670613609),(1726,11342700679),(1728,14093884491596093440062),(1731,14429520007),(1732,1108003718115508390),(1733,93997819650032720083730440),(1735,122060220317831),(1737,89465565527763905669283876),(1740,1040435979809603750),(1743,1212551),(1744,1228947),(1747,135254360244374),(1749,111225344855152483302449200),(1750,12282224776),(1751,17114833053),(1754,628947897750361596845895303334),(1755,134155184300228),(1756,126036604683378749644513372),(1757,37783470270965980770877486),(1758,100615448461384),(1760,1153025969889755293),(1763,136905574195383),(1765,136904298971356),(1766,134155184259205),(1768,314474552489265612859512143894),(1769,11342684293),(1770,7464481374806913532116191987441712),(1771,9002898420463094104198),(1773,1906700024235119248655621244010518),(1774,1499283),(1776,1204360),(1778,129757943210147),(1779,134154513129620),(1781,87421308928054),(1782,9445881521099398504670),(1783,123709958094929),(1784,9445881516150522241214),(1787,118209647952019),(1788,1108003719927357575),(1790,9445746389467654250646),(1793,1116980128896811128),(1795,16577495187),(1797,228706539601976),(1801,1212439),(1802,123153423269975),(1803,9445881514501254660255),(1804,9150598490336890331256),(1805,139103322128532),(1806,126035128795205474451865645),(1807,38388007003778938716012600),(1811,1108003719927685270),(1814,16980582615),(1815,138003609215111),(1816,1114245),(1817,11342610565),(1820,1148544913002610895),(1821,11363464596172743024660),(1822,93091900341310668878880788),(1825,131406069620886),(1828,9150598493085333971064),(1830,226507516346424),(1835,1711437685778645052),(1836,1153061706366836926),(1837,1761427),(1838,1116985626119446648),(1841,13208765042928458195045),(1842,1144001726661034110),(1843,118210252169382),(1846,139104932995241),(1847,108203030288100962167349295),(1848,71939646596776409890603142),(1851,70126183859670450447646854),(1852,14093884496541143916583),(1854,170982179143736),(1855,963878634367729797),(1856,9408956494009484279928),(1857,314470925933343350887830331423),(1858,115457101755155197662257183),(1859,1121524411662205030),(1861,140754200338601),(1865,1121528814003601508),(1866,9187527987483609169974),(1867,1148557008569884834),(1871,604187585659801015770146046120),(1872,140752589643991),(1874,124826276857169123925016614),(1875,124826276857168573564903465),(1876,119860593524808),(1877,11363739317949035880468),(1878,93696436884972440864071711),(1879,76473745681695617137934504),(1881,732891938021731965830582026247),(1882,9150242665829321703544),(1885,15033376855),(1886,126451958202455),(1892,1139547059999326328),(1894,1099008615971963085),(1895,262463237855265752723526688774),(1896,125358352932996),(1898,9371950409823261671582),(1900,125908712800453),(1901,1032501536198000833635782402089),(1904,123155302629472),(1907,93091014622876103441031209),(1908,3434459057080132678569024700351018828506046470),(1911,131951395651696),(1912,77380144857966263838302384),(1914,1144019320927789214),(1915,92362802389045),(1916,2089338279360887753965761592606728),(1918,108202661339699891323461673),(1921,62871669742819887648219278),(1926,7896026205551691227270),(1927,1144046255204147305),(1928,9003056068993060839629),(1929,1144040757646008425),(1932,120960373457053),(1933,139104328909025)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f2338c67100f9 0xaa419b467d8cfa 0xa7614e807c866f 0x1f20cdc19b00f9) (w 0xaa40d1419f833e 0x6ae15481aa8347 0x1f215dc2bb00f9 0x213403e479198ca)) (q (w 0x1f1e5e1807c8f7b 0x328a3e9cadb00f9 0x21fc03e47e18552 0x1d263a4807c8fef) (w 0x1f2412ccf100f9 0x2f1403e47a58f4a 0x2136600807c9053 0x1f242dcdd700f9))) (q (q (w 0x37dc03e485f94d2 0xb1e163807c90c3 0x1f2434ca7900f9 0x158403e486f97da) (w 0x7be0f7807c8ac3 0x1f23f1c7e300f9 0x23bc03e487f94fe 0x22164b7807c9107)) (q (w 0x1f2023c04700f9 0x1f9403e48c797fe 0x237e1548eae8fcb 0x3a7a18ec31d00f9) (w 0x33403e48ef8552 0xfd61fa807c819b 0x1f2407c80f00f9 0x2aec03e40af815e)))) (q (q (q (w 0x23de47b807c920b 0x1f2485ca3b00f9 0x2b0403e490f9586 0x247e5a1807c922b) (w 0x1f2405c80b00f9 0x92403e40d581aa 0x249e4eb807c8493 0x1f21f6c3ed00f9)) (q (w 0x327c03e446588ca 0xaa615486049253 0x261203ec0df00f9 0x9c468740df8b0e) (w 0x20144ce46058b12 0x24ce1348eb2900b 0xbfe26a84cd05fd 0x44a4b7c3451439))) (q (q (w 0x2b12089c3731132 0x1d3c078833b0682 0x266a000c0010e66 0x16044ce89110cca) (w 0x3c647085750b1a 0x46c08b80c91281 0xf6c2d680e10ccb 0x28244368e570d96)) (q (w 0x215c42782890136 0xd2c4f9821b046a 0x35c456788b30672 0x3554447895f133e) (w 0x2384533830f097a 0x2c2457c89a90d56 0x22c4d385370e4a 0x26740a28afe8513))))) (q (q (q (q (w 0xbdc43688ef00b6 0xa2c24a849b0cf2 0x1b2c4cd8d33178e 0x28244b38a2906e6) (w 0x20ac2df83390ef2 0x2cbc68d8837105a 0xa245f989110d2e 0x2be418789a90d56)) (q (w 0x2c24533888f097a 0x257c4708d550a6e 0x3c404589a70e4a 0x238446389a30132) (w 0x12dc24340f19346 0xcf42a14145894e 0x346467b87548513 0x66c4cd43db8bce))) (q (q (w 0x1d3e2c4857b1222 0x139c1aa87110481 0xb8c63482c48483 0x2fcc14b4755822e) (w 0x4746bd88190922 0x1d5418a80d71c66 0x1aac47080f10c26 0xa5e4d4808b134e)) (q (w 0x31a412781f303a9 0x110439183731232 0x266414b89a50082 0x223c3c085d483e7) (w 0x257c41182450922 0x223a127c9a907e2 0x124425686cb0636 0x6b428f8d388eab)))) (q (q (q (w 0x9c430281eb186a 0x107c4c2886d00b6 0xd9429887550a22 0x11f44ce868f049e) (w 0x17bc3bc8a09097a 0x20dc4168d1b0bce 0x2fcc50585891c3e 0xce407886131222)) (q (w 0x269c4d486ab06a2 0xd5416e89a50116 0x14645d88222849f 0x16ac26685c11982) (w 0x261408688b31336 0x7cc1fd8353049e 0x269c349895f133e 0x179437186130116))) (q (q (w 0x179c4ce85ef0bda 0x223a086c99901e2 0x2504185811d01a6 0x267c6b58ced1336) (w 0x179404589a712be 0x7ce07885e7133a 0x340444780d3013d 0xf2c04883d1165e)) (q (w 0x20b4504895f133e 0x88e2f785ed0d2e 0xabc2e2813919dd 0xa4c5d8877b0d96) (w 0x144408682230626 0x257c4cf84bd0dce 0x17b44fe88370e7e 0x267405787550cf2)))))) (q (q (q (q (q (w 0x1a5c4168a090bce 0x22c4d380f10d56 0x30ec459410d9332 0xc4c149833f055e) (w 0x27cc19c82970446 0x20dc39f86e3021a 0x269c34b882b1452 0x267405786790116)) (q (w 0x4364cc80f10bce 0x14d4224831512f9 0xce414b84871db2 0x43423d847d13e6) (w 0x184c33c80af0eaa 0x20b450486ab0dc6 0x7cc488882b1452 0x1a3c04589a70d2e))) (q (q (w 0x266407885e7133a 0x223c2f98266815f 0x266c18585c11982 0x267c0f98911015e) (w 0x20b450480f112be 0x266404589a70d2e 0xbe4667821e815f 0x2d2c1f98619162a)) (q (w 0x20cc40d882d1412 0x20ac5148d331c3e 0x43635586971a5e 0x135c19f83470795) (w 0x32401e87ec83e7 0x36b423781631896 0x13540f9421f81f6 0x87c45981f3899a)))) (q (q (q (w 0x34cc6978339097a 0x282451480af1c3e 0x1aac34b882d1056 0x269c078895f133e) (w 0x792045c9990116 0x14d426e8315005e 0x23b411584870952 0x1c44120836f06e6)) (q (w 0x1fb2017c68b06aa 0x45c17180c918d2 0x2fcc04540af862a 0x26a406b8e331af6) (w 0x26640788613005e 0x162404541e591c2 0x3244a0891117e6 0x79418a81170236))) (q (q (w 0x3c4309802f1352 0x2692017c99911c2 0xbe4cc802f05ba 0x167c220408b89fa) (w 0x241452b844c81e3 0x367c3f641e58872 0x112c22683950876 0x6cc499421f8cf2)) (q (w 0xeec3b587350322 0x1ab42e28dbb0f12 0x387436586cf0182 0x12ac25689a7111e) (w 0x121c1f8821f0922 0x257c4cf8523069a 0x28243bc80bf0c26 0x1cfc156801d105a))))) (q (q (q (q (w 0xa441788697106e 0x13f4017894713e2 0xa3478d89a6843f 0x27c405f86131336) (w 0x251c1788697105a 0x87c111c4fd005e 0x23c13c8f02843f 0x12a40348ed9083e)) (q (w 0x249c3d28561019a 0x367c39b89150fda 0x3642988af7023a 0x336470821f0cfa) (w 0x24140f286790445 0xbc4a380cd093e 0x12446dc40cd89fa 0xa6a0f2c84d057a))) (q (q (w 0x7962e081e5061e 0x188210fc4850259 0xb42111c4370cf2 0x1304752422b9b16) (w 0x16d47598732849f 0x9e675387e684cf 0xa5e24083e11285 0xa6e24c88c915d9)) (q (w 0x1b2a156c0d71721 0xbe63558a1d15fa 0xf2e34b87391059 0x324a1f9ca451b01) (w 0x2d4c55c82cd0c8a 0x20b2166c8371056 0xbd4182c697060a 0x13b437a447b8636)))) (q (q (q (w 0xb4223ec6890d7a 0x387a240c29105e2 0x196c16144858ade 0x6d416644d78c96) (w 0xcb4063814c859b 0x3a416840c7841a 0xf84529420d8366 0x244226ec4e31a4a)) (q (w 0x11444cc45118eee 0x269447088850b57 0x250408e46058eae 0x34022b0c0d90ac2) (w 0x364482834d0c16 0x26944708af70b56 0xdc2305c6790eae 0x182c30246bd8e1e))) (q (q (w 0x217a302c0d90cf2 0x2fcc34b460b8922 0x114442189991562 0x1aac488858d0d96) (w 0x2b5a373c9851352 0x45c3f18315080e 0xe546cf813c880f 0x26644d18415080e)) (q (w 0x1ef45aa87230e42 0x36430586e7134a 0xc3c30289a90ac2 0xcac4d38329111e) (w 0x3646cf413d930a 0x10ec40787ed080f 0x4f6298813d0cce 0x268a2b0cb530901))))))) (q (q (q (q (q (q (w 0x2bbc74546058f3a 0x25c0b480690b86 0x359c46f86048c17 0x3bdc0da8ba5134e) (w 0xd14020899d1222 0x105c3054605898e 0x3a2c033872110da 0x3bdc54444178c0a)) (q (w 0x167c35589a31222 0x11040ba81990aca 0x251c1a284171332 0x45c08e831515ae) (w 0x1043ab899d1352 0x1fb421d844d0922 0xc5633c813d1b3e 0x33217cc34505f1))) (q (q (w 0x2c244d184178b0e 0xbe44d48af90e22 0x269c0708ad70636 0x12ac08b8947111e) (w 0x23844cc802f0e6e 0x11342488de7130a 0x4f46cf87ed0876 0x114418a89a50cf2)) (q (w 0x1b9a17cc315134a 0x223c4d388590636 0x35847198117170a 0x11444cc802f1302) (w 0x1a841568491027a 0xbe41ca844f0cb2 0x942a043158cf2 0x105451a811d0b7e)))) (q (q (q (w 0x268c35585e71332 0x26144d387230aca 0x2bd46a6899d1352 0x1043ab8d6717ba) (w 0x19643318315134a 0xab41ca8491089e 0x290217cc67905f2 0xc5638d86e9167e)) (q (w 0x19645ee896b15e9 0x122a302c0411ab2 0x9c4115448b89ae 0x3840da89a30522) (w 0x45c4a381990916 0x21b42bc802f0e46 0x1f2c4888bf3130a 0x144011802500ca))) (q (q (w 0x14020899d1332 0x167c66686a28457 0x8c302448b8cda 0x38c41158065004e) (w 0x364232422b89fa 0x28ac4d182490ce2 0x266c11587e5134e 0x9263918041133a)) (q (w 0x18164888bf3169d 0x22b44d1859902e9 0x1044ce82490c0a 0xbc4a387231336) (w 0x269427e84410aca 0x18165388bdc8493 0x9264d287230492 0x12f430e840f1115))))) (q (q (q (q (w 0x1dc43bc8ea7103e 0x99408d805103d6 0xce41a2837315ae 0x2fcc11586ab0a4e) (w 0x6d422085650e46 0x244427e802f128e 0x5d4020899d0bce 0x1d5c0cc89a91346)) (q (w 0x6664d282490cda 0x1e7c2938c1f041d 0x9240788198841f 0x342a078c9a509fa) (w 0x2920ccc0d31ba6 0x261444784150932 0x26a4078899901a6 0x26742b385c10e16))) (q (q (w 0x269439089a30082 0x2694627899b17ba 0x92662789a48457 0x27fa220cbdd1349) (w 0x261420a80a50a02 0x110438589a90bce 0x1efc4d185c10ace 0x8ac124899b0a36)) (q (w 0x3c44cc8041133a 0x359c4d3422b934a 0x8ae4d2822b0493 0x16fc0b38bd50dad) (w 0x1fac5718617111e 0x214c42a82651036 0x179c20a8d81164e 0x192c020899d0ae2)))) (q (q (q (w 0x19fc26189850caa 0x22cc1a280f11332 0x251c47087171a06 0x26941158a710d0a) (w 0x110473689a28883 0x1efc4d24441934a 0x28ac745899a8a03 0x14044d18441134e)) (q (w 0x8ac5388041133a 0xb473b4567934a 0x3cc56b80f91282 0x1a14020814f0cca) (w 0x8ac4d285670d32 0x182e5c28c4a805b 0x3540628a2d111d 0x46c08b80611282))) (q (q (w 0x5a45bb85c281ab 0x19c088886d16ce 0x14044d186590c96 0x251c459834501aa) (w 0x19fc01684c30d0a 0x8ac5388441134e 0x14060788999134a 0x21b408f81691ba1)) (q (w 0xd9c1b48285061a 0x1fb46348203155a 0x35407085011bc2 0x22cc26183450c16) (w 0x269c2b38699005a 0x195407889990882 0x251c33f8a710cb6 0xb64d2822b0d0a)))))) (q (q (q (q (q (w 0xd44cd85cf0551 0x1044ce867705be 0x269438b802d1222 0x1264535807c81ab) (w 0xb407889990922 0x364163407d934a 0x2c7c503411f934a 0x26a445989470d56)) (q (w 0x23841ac89a106a2 0x1872115c30f134e 0x1aac2f386cb1466 0x15cc20d87571352) (w 0x1f4c4d1826510da 0x2674115880b06e6 0x244407889990082 0x1f44d28671005a))) (q (q (w 0x2bdc187811f134e 0x8ae298832711c2 0x1864209826f07b5 0x251c67b8091014a) (w 0x12f426184bf008e 0x28a440d8d19159a 0x267c365883d108a 0x1f4078899912be)) (q (w 0x179c08f89a70d56 0xb448885731352 0x268c4d28041133a 0x8ec115870b0e42) (w 0x2384298830f15ee 0x3bdc71d4047934a 0x2fc06b80af128e 0x21cc19c899b05f2)))) (q (q (q (w 0x2444020899d141e 0x19bc3ab89a9005a 0x84c4cd407d934a 0x371c35289470b36) (w 0x30bc03e89a30e42 0x20f4421873f1452 0x267c18d8aed1092 0x2664020899d12be)) (q (w 0x11c016891101e2 0x269433787571352 0x35419c86e880fb 0x1c5c337875711c2) (w 0x1f44d38c85128e 0x83c16f40af934a 0x1dd409740d5836a 0x94c0648c3502ba))) (q (q (w 0x2a9419181171602 0x22cc56b8265061e 0xce41a2837306de 0x2bc4d185e701aa) (w 0x1d1c4a385651dee 0x1c5c6b38c850d4a 0x1d5c4d4807d134e 0x1044ce88e10cde)) (q (w 0x4cc4d2802d1222 0x2f1c1ba407d808e 0x19c43708329053a 0x1e641b740af8e42) (w 0x2f1c436832100b6 0x15e447082650516 0x2e944d4411f836a 0x47c5718c5d134e))))) (q (q (q (q (w 0x22cc0da80af1dee 0x1c8459b8105128e 0x267447089a30b42 0x244407889990082) (w 0x1f444789a5005a 0x26a45d288b2815f 0x2b8c62e89bf134e 0x223c078899911c2)) (q (w 0x267448881b500fa 0xb477b89a50082 0x207c02d8b50820b 0x26145fa8c3d10da) (w 0x179c06a83451166 0x223c078899911c2 0x6d4057857300fa 0x2694020899d1222))) (q (q (w 0x414132802d1dee 0xbe2082c9a50c0a 0x47e03e888f01a6 0x26644af82131336) (w 0x1c5c4d3891101e2 0x26a40168041133a 0x267c4d281050e16 0x4be34281da820b)) (q (w 0x266c23784c31149 0x3c44cc811f01a6 0x184c09789a91222 0xb403e888f015e) (w 0x2694020899d11c2 0xb64d286850492 0xb44a38105008d 0x7942a58c02805b)))) (q (q (q (w 0x1a5c4d3882d0b82 0xdd44cd82f30e0e 0x1fe40cf874f1222 0x268c4cc81810326) (w 0x238423f8829057a 0x11e1a7802d02be 0x287203ec4510059 0x2be41b8b531c26)) (q (w 0xbc428840f1805a 0x1a5a082c0f1005a 0x246c4d180f101be 0xbc419c88e1020a) (w 0x1abc3be40f1805a 0x3c402341058626 0x47e0b98c3481e3 0x16d44d381230209))) (q (q (w 0x2a6461a81871d2e 0x287410681af01c6 0x2ac45a9873f1652 0x267c4888511106e) (w 0x86c19c895f11c2 0xa441ad88b302be 0x2662082c02d05e2 0x31bc097c4510e22)) (q (w 0x11c078888f020a 0x266a023c02d11c2 0x15942bd8205032e 0x1c3c18d89a313e2) (w 0x31bc13e8941134e 0x3c601688e1196a 0x15dc51888051345 0x57648886930b12)))))))) (q (q (q (q (q (q (q (w 0x1cfc4d3811f0561 0x1a5c4f888370636 0xbc444780f102ba 0x36406980c90522) (w 0xd64016815f0592 0x223a023c047017e 0x11c57b832d020a 0xb40af88e106b2)) (q (w 0x25042b2820481e3 0xb405f80c913e2 0x24b454f89a2820b 0x47e01685650b0e) (w 0x261408f80af0d2d 0x8bc17880f1020a 0x2bdc1b28363046e 0x57c1ac8047061e))) (q (q (w 0xb416488e10672 0x261406685aa808f 0xdba057c02d061e 0x233c4d180af025e) (w 0x37c01689a9008e 0x11c01688cf1346 0x38f444740af9352 0x3c601680bf01a6)) (q (w 0x20dc39f899b05f2 0x2bc48882f3161e 0x36ac4cc4105805a 0x1ec43888265039e) (w 0x2b1431e836f06d6 0x1cbc294830f0316 0x23f465e85c113b6 0x206c61c81050312)))) (q (q (q (w 0x20b4419873f13fa 0x267c5878589106e 0x244417989a9008e 0x416148802d015e) (w 0x44e24080e10225 0x2fc41b8b530ef2 0x26744f88697036a 0x9ec5e6830f02ba)) (q (w 0x2384387837306de 0x244417980470592 0x6d4089411f805a 0x181c4f8899d017e) (w 0x2d4c3bc836f061e 0x1a5c4d388370e0e 0x47c4d18589020a 0xbcc4d4804711c2))) (q (q (w 0x41601680af1222 0x44e48784d70945 0x604687805b1309 0xd7c132886d0226) (w 0x1624179804706e6 0xb4488847f1346 0x4f44cd411391c2 0x266424c86cf0b82)) (q (w 0x223c4d381130e22 0x44e18783290656 0x9940c08af11a1d 0xbcc023836b057a) (w 0x238423f89a30b12 0x2824089802d1222 0x16241798697105a 0x2444470847f1346))))) (q (q (q (q (w 0x26a408280d9005a 0x38430d4047815e 0x4163718046815f 0x3ae38788e101d5) (w 0x1a2c075843115bd 0x268c38788e106aa 0x3ac082894681d7 0x221c18d895681d7)) (q (w 0x44e52f8b8e820b 0x23a208fc3e30bc1 0x60c0c386450792 0x1ce2097c2b5055e) (w 0x110a0aec31b0932 0x34d20b9c43b0872 0x3a04353418b8e1e 0x2f440d28c8c8327))) (q (q (w 0x1c7c15b8c8c833f 0x67a0e7c8eb19ae 0x242459a872509b6 0x1d2c0b8419f93ea) (w 0x67c25e84c51212 0x20ac51488891242 0x10dc06885030d2e 0x1c945d6419f829e)) (q (w 0x299427288f30d1a 0x67e21b819f114e 0x24243468d8f0b4d 0x1b7c53284e501fa) (w 0x222449041db886e 0x140a0b8c1db02e2 0x1b920b8c1710e96 0x28a458c891703be)))) (q (q (q (w 0xe6434b882b1572 0x12f42718da71246 0x242459a86910206 0x67c48e80d102e2) (w 0x1a34081844481a3 0x23ac6bd804b039e 0x1c346f8404b81a2 0x5c6187873a81a3)) (q (w 0x244a025c04b1af1 0x12e2de804b076a 0x14ea0cfc4bd1bdd 0x28720e7c53919d6) (w 0x4b201bcb29006e 0xdb2096c0bd0646 0x1c7457d41db9dea 0x250c0208c3083cb))) (q (q (w 0x83e26d8942840b 0x68438e86750459 0x285a109c4ab0e32 0x5cc5a28e1b0192) (w 0xdfc2158081090e 0x2a944bf8517055a 0x12ac10983230662 0x1c740f287190342)) (q (w 0x7961ff87a88103 0xef4010808f0431 0x84e2ed8486811f 0xb2405882671589) (w 0x8ae04083248163 0x28145148e791651 0x353c4e6422d8686 0x2eda11dc0411d0e)))))) (q (q (q (q (q (w 0x2de436540238046 0x4bc550839e8493 0x19141498295030e 0x4be2bc82af056a) (w 0x157a129c127186d 0x1b2a133c55b181e 0xc6c097427b8636 0x397444e804b17e6)) (q (w 0x36406480d3174e 0x25e408d8117017e 0x190c22f80e113b2 0x28243ea8c9508ae) (w 0x215c42788510e7e 0x8ac4f586ab1a32 0x26944f689cf073a 0xaa62c28966852b))) (q (q (w 0x2662163c59f0a75 0x11c4a342f98102 0x47448a8ad6861b 0x220a190c0d9022e) (w 0x53c3a4810f10fe 0xc8408b8d9f122a 0x1f401780d9023a 0x19f40f3407d827a)) (q (w 0x4f603e843701b2 0xca418f821f10c1 0x19f427f885b0702 0x36431287c710de) (w 0xc841ca813c8643 0x1f603e87c7080e 0x1a244fc8b0d0421 0x66e0cd804a827b)))) (q (q (q (w 0x21f44438a9b1141 0xc8623c89448423 0x2092196cb670925 0x1843ee433187ea) (w 0x1fe21a8cc4b0687 0xd7e1ba836f053a 0x281a198c1030661 0x345416a4363909e)) (q (w 0x3dc0808aa886cb 0xdfe50388b086cf 0x4721cfcd470dfd 0x13f419243b58f22) (w 0x1f21edc07d0793 0x11cc03e43f5864a 0x104e0da87a2880f 0xed418e829f11a1))) (q (q (w 0x47401287dc876b 0x1c841af441b9b3e 0xaf403e832505b6 0xa7418e42db876a) (w 0xed416d872511b6 0x107c781429d857a 0x69c2278de71db2 0x1f8c48288690576)) (q (w 0x2bdc5a287d304ba 0x43c3a480110176 0xc9c194807d08aa 0x45c6cf829d063e) (w 0xa2c0ad83728177 0x45c05d83ed11e2 0x24546cf80688177 0x2ee05d815b823a))))) (q (q (q (q (w 0xd34286808f090d 0x18c02f84650fee 0x56c33e811d120a 0x2ec1b487250342) (w 0xa7418f83270652 0x21fc48a834280bf 0x23e02f8725023a 0x29bc05dc87f021d)) (q (w 0xc9c22a817903ea 0x1b6c4518af6821f 0x1f422a80ba82f3 0x2ec27f89a08177) (w 0x43c0bc81fb06e6 0x1f46cf811d022e 0xa7402f808f064e 0x23e23c899080bf))) (q (q (w 0x1f40f78b550649 0xf6c4da40bb80be 0x5e623b807c821f 0x1f40bc8475130d) (w 0x12c0da8ae082f3 0x26b453181ef130e 0x25241a280410e42 0xc9403e88b509a6)) (q (w 0x69e02f80bb00fa 0x26e40fac70b07e9 0x69e02f80bb034e 0x7d605d805f03e9) (w 0x2af44c584131289 0x25c239861316b6 0x1d2443480690052 0x367c08e81170c16)))) (q (q (q (w 0x69c48581ef0096 0x1c9c020807d08aa 0x7d405d805f0c26 0x227204bc29d0656) (w 0x27b4460895511f6 0x1f404b8a630e42 0xcac4858329061e 0x69c05d805f053a)) (q (w 0x1f40d3847503ea 0x69e23a807c812f 0x1c8404b83ed02b5 0x69c087815b8176) (w 0x23dc11041f580be 0x7d404b8cfd022e 0x17c0d3810f0e42 0x7bc0ad40978176))) (q (q (w 0x385403e40bb80be 0x17c04b80bb136a 0x202c07a841a80bf 0x13fc1a5891f08c2) (w 0x1f602f829d064e 0x101c03e81791325 0x1f60bc807d136a 0x3fc3ee89150239)) (q (w 0x17c27f88c701ea 0x12a02fc11700fa 0x36402f407d80c2 0x2284515889280bf) (w 0x1e0c49b4097912a 0x2ee2f385731a32 0x252087c4c70535 0xa0437980a70802))))))) (q (q (q (q (q (q (w 0x26e204ac0630416 0xd420adc7230e16 0x10407e88631076 0x10407b883a82f3) (w 0x22d42cc88be834f 0x22da0f7c0411172 0x2f9a0bcc53d02f2 0x7d64a4894b0cda)) (q (w 0x10407e892b10c5 0x2adc49541fb8d06 0x272110c437026a 0x1fac29e85050922) (w 0x327474188550096 0x265420a869512ae 0x179c0ba86c100be 0x27bc3ac872113ce))) (q (q (w 0x59c1d88d1113a2 0x227c21b81fb1186 0x19bc110862702b2 0x27602086831c5a) (w 0x274016821d0c4d 0x11cc4d941598d26 0x876349802d0b42 0xa240708d930235)) (q (w 0x2634077829905a2 0x13042398771042e 0x6d414887b5049e 0x88602f85e701aa) (w 0x2ae45a288151ba9 0xdbc49b82650646 0x8844c3839d06e6 0x1b042f380d50672)))) (q (q (q (w 0x15c2cd821d0082 0x17c77b8693005a 0x1c5c35285650096 0x20fc04e817502b2) (w 0xb46b3867f02ea 0x15e0ac8693013a 0x15c4d684731315 0x1a4c04e802d0082)) (q (w 0x2d8c36b405782ea 0x88673f8396843b 0x1b542ef827d03b5 0x2a940d581c083b7) (w 0x76c36c832f0646 0x88422780d7058a 0x3a2c10e8525096a 0x1b0402f8e6d1a06))) (q (q (w 0x54404e86750082 0x19fc32c86550e2e 0x19aa0e0c1591ace 0x27401681c100ae) (w 0x1c5c0a881750d26 0x9cc058405782b2 0x16c189877913b6 0x24e440480e700b2)) (q (w 0xe7477e87871df2 0x6240da856b0522 0x3bdc02cc7ff0b96 0x17431482b0813b) (w 0x1e341d182990512 0x93c05d82170ee2 0xa443da84730982 0x6d477b86ab0a4e))))) (q (q (q (q (w 0x17602585730bce 0x168a058c0bf1c75 0x19c458886b065a 0x113408e80f30922) (w 0x223417080d307b2 0x195c32c8aed0e82 0x313c2cf8a090fd6 0x21744c4884f10aa)) (q (w 0x19bc02f84730982 0x17042df85e70c26 0x66444940e780ae 0x34644278a0915da) (w 0x14f40bc8437098e 0x1a4c02f80e7005a 0x15c2e086130cde 0x14f45f389aa81cf))) (q (q (w 0x142428b41598cde 0xc6c45b8b830922 0x34c3e480971afa 0x196459c8d0b0192) (w 0x1c8c5ee82dd0e8e 0x1d5c02f80411356 0x56401686130cde 0x25e34980570b82)) (q (w 0x2cac0dc84cf09b1 0x28a42a88a0f1a32 0xaca0bac5e71572 0x2da0ccc6cb16f2) (w 0x34c20d811d00fe 0xc3c18d889105c2 0x5d441e878d0332 0xe741488181032e)))) (q (q (q (w 0x252416387410ae2 0x1c8c32b8659130e 0x1a7c7458c4f0b3e 0x39c0ac802d012e) (w 0x16fc2e085c50b8e 0x1a4c02f87b50b5e 0x15c30986ab0cde 0x185c20a89aa80ff)) (q (w 0x313c2b287231312 0x19643088af517ba 0x15c225844d0712 0x1c8c1ba40978cde) (w 0x186420a82651122 0x34c44685710c2e 0xc3c18d8491012e 0x1fd440a86c90d8e))) (q (q (w 0x25e02f8057107a 0x7bc613859f116d 0x217408d80f9116a 0xd843ee802d00c2) (w 0x1b0434980c901ae 0x3a2a05bc0570082 0x10ec45a8d0b0e46 0x367c08b87dd01e6)) (q (w 0x119a073c66f1c66 0x1a0c0bc84371cc6 0x2dc07384c1005a 0x12f455c86130d26) (w 0x1fc04b8a291a32 0x2de02b86ab0bce 0xd140168be70c19 0x12f405b84c709a6)))))) (q (q (q (q (q (w 0x25c5148a0f1a32 0x1aac337869300fe 0x252203fc5e700ae 0x19bc0208be7009e) (w 0x36b45b28ee0812f 0x2de4a488b508de 0x127c2438deb1bf9 0x372c4b987471156)) (q (w 0x2dc3918bdd05ba 0x12f404b802d09a6 0x1a4c5078d190672 0x25e03f861300ae) (w 0x91424881050d95 0x1b0c39182dd1b96 0x2da0acc05f00ae 0x5644a488b506a6))) (q (q (w 0x15c35584bd09a6 0x2fc0ee88bc816f 0x224418d81170332 0x117c07082e1157e) (w 0x190c0d681b1036e 0xe743cb85510c8a 0x1ed44a489af130e 0x566337805f00ae)) (q (w 0x45c08280bf025d 0x190c22f80e105c2 0x25144a7839d0f2e 0x2dc0ac82dd17e6) (w 0x15cc2f386c30f6a 0x32543ea88570e7e 0x2e9c03f804b10a2 0x1aac04b884f1412)))) (q (q (q (w 0x7d205bc05f00ae 0xb4341843710ce 0x213c4fe8873016e 0x1a4c020805f012e) (w 0x25e03f804b00ae 0x2f9c21b81fb1169 0x20541e940b78cde 0x9bc0488a8d1412)) (q (w 0x133c26488011572 0xe7405d855107aa 0x1aac3da89af130e 0x2ee0da85730bce) (w 0x2a9c50482491c75 0x24dc22e8d1882b3 0x1e6c400884f05a2 0x5d60da85730bce))) (q (q (w 0xc3c0ba865902b1 0x2ec3918bdd06de 0xd1419e80b7005a 0x3bdc65480d50672) (w 0x17c34980970522 0x179c02b86ab0cde 0x25e03f804b0ae6 0x130402e85af175d)) (q (w 0x8a205bc04b0ae6 0xb840698ad5072a 0xb40fd88b710fa 0xc3c1b58265016e) (w 0x1aac337869302b2 0x179c06a8339003e 0x2e945048aed0ae6 0x1fc02581b51dee))))) (q (q (q (q (w 0x2de02f809700ae 0x1e9c01685b300b9 0x1a4c05b842d086e 0x25c03f80570d56) (w 0x369a02ec05f0522 0xb407083990d06 0x20040ba82d1126e 0x3bdc0da805d0f36)) (q (w 0x15c349805f0522 0x1fc02585730bce 0x131c02788aa80bb 0x104433404f897a) (w 0x127205bc4370d06 0x69c0808229072a 0x252c44382e101a6 0x213c5048aed016e))) (q (q (w 0x7ec0278d19114a 0x104360805f086e 0x25c03f804b00ae 0x322c5ec404f80ba) (w 0x251444684bb065a 0x11cc4278a0915da 0x13c016885d0982 0x12c2b9809700ba)) (q (w 0x1a4c02f85e700fe 0xb2027c61300ae 0x1a4c05b805d88e6 0x1044c582dd135a) (w 0x10dc0fd407f809e 0x11cc45c802d012f 0x2bb441e8a29140e 0x253402b869300be)))) (q (q (q (w 0x13c020898b00fe 0x1a4c07e805c816f 0x2dc44a82e11316 0xb205dc041009e) (w 0x374c3ee847301ee 0x215c5a982cf1dee 0x2ec45c8345140e 0xb8406980e11b3e)) (q (w 0x15c34980b7112a 0x253402f82910c26 0x13c020898b00fe 0x342c18d85e8816f) (w 0x2fcc5e7859f1982 0x213c5a98a09059e 0xd140768c1710ae 0x2ee148866f0082))) (q (q (w 0x1d1c0738d7d1639 0x812073c72317ba 0x178c3ee417597e2 0x12b428a800b083e) (w 0x16940ba882309d2 0x2ec45c84df01ce 0x2f7401686590e8e 0x26b45f38c270e46)) (q (w 0x13c03f894d016e 0x1a4c020805f0c26 0x3ab2005c66f00ae 0xaac3c688b9140a) (w 0x2fc61887f3197a 0x342c4c0850f1c0e 0xbbc0d28747072e 0x1d64016823b0096))))))))) (q (q (q (q (q (q (q (q (w 0x166c5ee86590d26 0xa4439086a51d26 0x2c4e68dc7129a 0x13e02f80410cde) (w 0xb402784731359 0x1a4c4e687210eb2 0x13e00585a10082 0x19bc06987471a15)) (q (w 0x1a942cd8bdd0cb2 0x1d6402e407f8e42 0x2c2d087210d26 0x2ee49889f6816f) (w 0xd142398953005a 0x1a4c020805f145a 0x168405b88bf098e 0x172073c0570016))) (q (q (w 0x12442e141758206 0x21d41968a7b02d2 0x3bdc6e980670fba 0x281c42b8b53059e) (w 0x5d44a98291068a 0x34c070811d1b3e 0x22fc073889b05c2 0x19bc349805f016e)) (q (w 0x2de02b800b0b42 0x1a4c05b809700b9 0x224a02ec00b0b42 0x1f2204bc8871272) (w 0x21c205bc7f11272 0x3a073c8651272 0x5a60d284df0556 0x5d64a489391355)))) (q (q (q (w 0x3a5445b834514b1 0x4fc1e180e682f3 0x104469d81b10b7e 0x2ae43fd873d12f6) (w 0xad43c687930f2a 0x640c483dd1156 0x222c20481790a36 0x5a400783f1083a)) (q (w 0x112405f80b70922 0xe5c685850f1c0e 0x5d40d28bf30e8e 0x17c02b87b5012e) (w 0x1fc3378dc700ba 0x2f7432c87bf0096 0xe74352859b0aca 0x1a4c3908759005a))) (q (q (w 0x25e00585a1009e 0x41444988970139 0xb42cd80970636 0x1fc3ac86a50096) (w 0x17c3908dc70f7e 0x19bc02b86c30d26 0x1fe027800b0b42 0x324a04bc0d30e6d)) (q (w 0x1ca460f845f0c86 0x6d426983451836 0x3cc0258bf3117e 0x342c3ee80e11d16) (w 0x19643918d9f022e 0x2f9c63d8693005a 0x123c3a3804f0cde 0xb744a98c270aca))))) (q (q (q (q (w 0x2c03f805d1366 0xb7c14c8c80813b 0x1e343c98a0516da 0x1ed403581b51c76) (w 0xb439189d5009e 0x309c2b2869317ce 0x226c18d82dd12a6 0x19bc02e89b3012e)) (q (w 0x17c02b80410d82 0x2747778033017e 0x208205bc00b00fe 0x1cac3c6838d085e) (w 0x39e28d82b31792 0x59457f84950ea1 0xa14536887505ee 0x39c0c0818d03fa))) (q (q (w 0x307c69d87150be2 0x275435587b50ff6 0xa442b285a118f6 0x25c44d831b12a6) (w 0x17c02b80410d82 0x1846348033017e 0x22fc26982dd16fa 0xb404e8eef1afa)) (q (w 0x146c349866f17ce 0x2dc025859f1382 0x1fc02e89b3184e 0x21d2027c04f0016) (w 0x6340fe8b4d050a 0x1e4c1598181031e 0x134c1a2804f0eba 0x18445f8b7d1382)))) (q (q (q (w 0x2dc0258d7d0b3e 0x27405f8eef18d2 0xa4404b889b0636 0x309c16e802d12a6) (w 0x1fc4ea89b317ce 0x1a4c3da800b00ba 0x17c02b80410d82 0x1644e3400b8cde)) (q (w 0x25640258ef70b36 0x1c846e387bf0d4a 0x15c02f85a113d2 0x10400589d313c2) (w 0x45a027c66f0eae 0xb84450831b0162 0x3bdc0da82d101c2 0x274c02b805f0522))) (q (q (w 0x19bc3ab80410016 0x16602587930f3e 0x54402ec47302b5 0x2c337875712b2) (w 0x82c13e892c80ff 0x195c1c8853b0bc2 0x1642cf8c4f0916 0x1044cb807f0592)) (q (w 0x2c01480570d86 0x13c309866f0eae 0x12441eb88a080b3 0x276227844901a6) (w 0x19bc3ab800b1729 0x211404e805e8163 0x1644e380570b82 0x13c33787570016)))))) (q (q (q (q (q (w 0x111c28b409d8cb2 0x19bc3a38d0b1da2 0x1a6404e8b8d0cb2 0x19bc3ab800b00b2) (w 0x126436740598162 0x1745ee409d8636 0x265c00580590163 0x16633787570016)) (q (w 0x1d5c005807f132d 0x2e7c097407f8cde 0x30e407080ed0412 0x2d4c39f82df05a2) (w 0x3bdc14889e10f6a 0x1fc49b85eb036a 0x265c1ce8573183e 0x12c02c805f00ae))) (q (q (w 0x10400589d3009e 0x2dc205bc66f0eae 0x3240f587cf09ee 0x46c625811700a2) (w 0x15cc02c8b6d0c26 0x6d402f8ef7009e 0x10400589d300fe 0x39e025866f0eae)) (q (w 0x39c73287470161 0x19bc3ab800b132e 0x124413d88a08163 0x56c4dc8dcb048a) (w 0x3b422f8473097a 0x1f6c42480b1118a 0x324c31e8643016e 0x15cc4cb839d00fe)))) (q (q (q (w 0x274c02f80570096 0x19bc3ab80410016 0x2c602c8c1f009e 0x59454686ad0ea1) (w 0xa14536887b05ee 0x1f3c18d806103fa 0x34c06b84911142 0x381c2278449017e)) (q (w 0x14a41c481ad031a 0x25ec1d08d3b1cde 0x271c28d85c10c22 0x1ed45ee8e8b0cb2) (w 0xa402f80570d82 0x16460f87fb13c2 0x274c02785710162 0x19bc3ab80410016))) (q (q (w 0x19bc3ab88c500ba 0x1d5c00589970016 0x1d5c299404f8cde 0x368202bc00b0cde) (w 0x18403287cf1cca 0x2c403f804f00ae 0x13e005866f0eae 0x10dc49581350f5d)) (q (w 0x1663d7811a80af 0xb453880571c61 0x1d5c0058693009e 0x15c02c80410cde) (w 0x2c027802d14e2 0x104349866f0eae 0xb62e986368017 0x13e3f88a370939))))) (q (q (q (q (w 0x24d202bc1f11b0e 0x80402540598e36 0x18652589b680bb 0x321c33d8ecd1441) (w 0x1fe36884f10e0e 0xcb434b88350a09 0x12d4252800e8163 0x163c5df8c86816f)) (q (w 0xf8449d40e7854a 0x57c097c5d90c6e 0x3b845b0864d05b2 0x1a6c64384371682) (w 0x11f40738041136a 0x17e438788e5179a 0x28f432e851c81cf 0x11dc4da413f89e2))) (q (q (w 0x261c07389990082 0x13cc2778c868083 0x171424b80a481cf 0x15c42c389ce814b) (w 0x32c46b4898682a3 0x121a0adc437091a 0x3bd20b2c4ed09e2 0x5a624f8aeb09be)) (q (w 0x5020bcc58f0d81 0x5063ee83df07ca 0x37943118e710d81 0xe5c1c0817b070e) (w 0xe5c0bc87dd0282 0x63e0a083810fba 0x69e1c081790fb9 0x1454259855d079d)))) (q (q (q (w 0x5ec0d386c10a2e 0x63c3ee87250702 0x1b6a0a0c141072e 0x209a0bdc6c10b2e) (w 0x2c554818f88f2 0x5060a081a79022 0x69a0bdc17b0095 0x2be20d3c7cd0102)) (q (w 0x13cc68f41b189c6 0x76e1fe82968383 0x8e2073c4e501cd 0xef415b40db81b6) (w 0x7be33e892883bb 0x3b9a0fac6890879 0xd6435e41fb85de 0x62e1ac818a8403))) (q (q (w 0x892102c6b71151 0x6841c5420985e2 0x8862d785cc842f 0x203204ac0030129) (w 0xbbc0a342258b5e 0x2361ab808c828f 0x1282114c64b0b29 0x1a1c13342398bde)) (q (w 0x4f64c7813c8477 0x14aa00cc56d0031 0xbbc06a42498cea 0x87633a821c81ab) (w 0x206ec18701b9 0x17cc4b340018f6a 0x97613e804a849f 0x12a133c27f0095))))))) (q (q (q (q (q (q (w 0x9d40254195832a 0x9d6143804a84df 0x12a13dc59d0095 0x165c025427d8b26) (w 0x9de13b804a84ff 0x12a0fbc1f70095 0x194025406780ce 0x70e0e1804a80cb)) (q (w 0x12a0e4c1c90095 0x65c02541c7838e 0x6760ce804a832f 0x12a0ffc1ff0095) (w 0x80c02541fd83fa 0x7460ec81d08097 0x68a0eac1d903a9 0x7642d441a383b2))) (q (q (w 0x1a60ec80688407 0x116a0a1c5af0285 0xb4c3e741d985de 0x11b465880e10362) (w 0x11541df83850706 0x2a6c0708a14850b 0xcc43f8428785a6 0x2aa413d82f505e6)) (q (w 0x27da144c7dd0b36 0x1f3a14bc7dd0b1e 0x22bc14282870d12 0x69c23c881111e6) (w 0x209c2b283c50706 0x6d4144859b1552 0x163c3f982970fe2 0x68a142c7dd04f6)))) (q (q (q (w 0x68e29f85390466 0x5041c3805f0cf2 0x71c2af4233850a 0x9360dc824c850b) (w 0xdd41b982fd066d 0xa264c08725050f 0x1c4a14bc2750fb9 0xb2477a81b10d12)) (q (w 0x11dc3f6849d11e6 0xa5c392828906e6 0xefc41384791022 0x5043ee817b0706) (w 0x2042144c1a70d86 0xc6c00a898108f2 0x50434b882d0552 0x5614482f5034e))) (q (q (w 0x19e411981790345 0x5043ee80150f92 0x209c3f68289070e 0x542c68826802b) (w 0x74200ac8d70512 0x5402f414184ae 0x5e63478284802b 0x69e00a800b1551)) (q (w 0x17e42db83830ab1 0x7463e783870fba 0x742119c1c705c5 0x9d20e8c7dd04fe) (w 0x1502142c265150e 0x296c0d342898cf2 0x18ac08f429780ca 0xa663488d88823f))))) (q (q (q (q (w 0x99e13382770431 0x318a107c4e1041d 0x13441c4277838e 0x5e60bc834b075a) (w 0x9d4392827b0c75 0x28a14dc4210ba2 0x66201ec0a7007a 0x19e428f827d0736)) (q (w 0x330436489c30b7e 0x12b478c40a78d56 0xc3c0b8889d0333 0x279438e89eb014e) (w 0x1c8c38889ed0e4a 0x9f44e1417180be 0xe6418d855f1982 0x198c04b845f113a))) (q (q (w 0x5c432c8651085a 0x287c16a806b035a 0x2d4c39f8a090faa 0x215c4278851052a) (w 0x3b41a284d30522 0x23044f6805f182e 0x264c4aa89eb13ca 0x684388871d134a)) (q (w 0x17a0b8c7230e4a 0x25c4559429d85e2 0xac623b88b08557 0xc6c20b42b58556) (w 0x1c944d389851346 0xad440142b78e3a 0x5c438e805f056e 0x19e404b42b78e22)))) (q (q (q (w 0x27a40d0828d138e 0x1c4438e89ef0e4a 0xaee34b882d01a6 0xc3c2578651012d) (w 0x228425680d30576 0x1c9414e81a11e1e 0xaee15b81710e22 0xe5c410852302dd)) (q (w 0x1dfc1f4802b085a 0xc3c189814d095e 0x17bc41582090057 0x387c34b80cd0bce) (w 0x161c4c084ad01a6 0x268c44786ab068a 0x267c4d389851166 0xa4415b82bb056a))) (q (q (w 0x1c74392829d00be 0x5360b88c7702e2 0x46c0648b650029 0x1b2a00acdbd022e) (w 0x194248806b0752 0x35c1ec811d0896 0x1ac5874005800a 0x5c60328e3082df)) (q (w 0x69a14ec07d0235 0xad66f0811b01fe 0xade15a8b65034d 0x260415dc4771119) (w 0xce415b8e31004e 0x12a15ecddd0ec2 0xc412a8c09144e 0x72c2b281e311fe)))))) (q (q (q (q (q (w 0x72c28f8db48397 0x72e347856511fe 0xad46ee807d034d 0x11dc4a2825582e2) (w 0xb4617a82f1058f 0xaf400a831b0009 0x346c41583391452 0x251426981e3161e)) (q (w 0x7344ca86ab0556 0x5c400a40058c26 0x7344ca87610672 0x2ac40e58696802b) (w 0x140e3801510a2 0x73415589451d76 0x1b8c16884771162 0x1675e84550c26))) (q (q (w 0x2144558816f04a9 0x3aec0e689951a32 0x134c158401588ee 0x2512002c005002a) (w 0xac423b81cd0556 0x179c2424005800a 0xc4c2da876e802b 0x38c10b8ba9002e)) (q (w 0x282450e8b29006e 0x8242f78b530e7e 0x12f426a8837105a 0x184c54d86971c3e) (w 0xa44355898d12b6 0xbc41a280151316 0x26c405981a682df 0x282421983d11d52)))) (q (q (q (w 0x2ca42b1879b099a 0x354c2ac81ad074a 0x17bc2f686150ab6 0x256c30981a10bca) (w 0xd144ca86ab131a 0x72e28f85650d1a 0x38c0de83130e89 0x287459480370afe)) (q (w 0x213c5a9873f1412 0x147c0e587b910ae 0x15940f188ff0af6 0x544c5868d02de) (w 0x1b8c14882f1068a 0x1aac4c6895b0c26 0x740c8416f932a 0xc4c149872f055e))) (q (q (w 0x399a0c8c7670e86 0x147c6da855b04be 0x15940f188ff038e 0x251434886130dc6) (w 0xa8c0e741bd82de 0x2d0417385550ca6 0xce466d8e6708da 0x72e081851f0d22)) (q (w 0x1e24216829301c9 0x12f4266846b0472 0x72c3dc8d1b0bda 0x26242df85c50206) (w 0x26344ad8cc11696 0x28a44168a090d22 0x69a072c6971056 0x35cc6258931018a))))) (q (q (q (q (w 0xc6c44681cb8206 0x25144ca81bd01ca 0x135404840e582de 0xcfc5148d19099a) (w 0x54415810d068e 0x25dc4c586970bce 0x26344ad861301ca 0x37e456940e5932a)) (q (w 0x40c34882e319b6 0x5c46088056821b 0x28245768987086e 0x43419c87b9109e) (w 0x40c348898b0bce 0x6f64a281cb111a 0x69c14b819503f9 0x1f0452d825d0756))) (q (q (w 0x40c0de81c71956 0x5bc4a280e505ea 0x184c0d08985132a 0x5be0818c4a81cb) (w 0x5c45a08e5b009d 0x6f617882f5086e 0x2d040e7ce5b034d 0x2e2454d425f886e)) (q (w 0x25244db8345143a 0x206424f84868527 0xa4c3e28e310a6a 0x312a149c68d086e) (w 0x97a155ca1d01c2 0x2d4c23c86130526 0x161c0de8697106e 0x93a12fc00501ca)))) (q (q (q (w 0x35c0fc424f8b82 0xb9c32982a3009e 0x40c21b82c90672 0x69c10d88d2809f) (w 0x121c1e88535151a 0x1ac42f785ed088a 0x27cc37686ef136e 0x389c25e86d3009e)) (q (w 0x10dc0ef8103166a 0x1a343da84790c26 0x6f434b882b1452 0x97c16482d70b0e) (w 0x7ca027c00501ca 0x3464697834505ae 0x20b450485e7002a 0x1aac34b882b1452))) (q (q (w 0xc6c0cc889483bf 0x38c26a8ba9061e 0xd1450e80371536 0x26b405d894d0522) (w 0x11e435581df1392 0x20dc39f8b530f6a 0x161c34b882d1412 0x15242344199886e)) (q (w 0x1bac07084bd0c7a 0x2d4c1a28a1d07e6 0x20ac5148ab9106e 0x2c620f9c5e70d2e) (w 0x2cd46d384bd0732 0x7cc4ab86910206 0x2ae4514819913a2 0x3942c386971056)))))))) (q (q (q (q (q (w 0x7e603e8d868333 0x1f40e7425f93ee 0xbd40e7c17100ae 0x14027819905e2) (w 0xbc40178946809f 0x2604256802a8333 0x251c447829101e2 0x20bc066802f0636)) (q (w 0x1cfc5048a29174e 0x77c41b882d1056 0x266435581990d2e 0x1ed4027899f134e) (w 0x1407284790b0e 0x1422882f8805f 0x2a74770404f805e 0x19ec6e6844d00ae))) (q (q (w 0x252434881031c4e 0x39621b86751112 0x389c1a280e11439 0x2d4c770844d0cf6) (w 0x26b441b868d1682 0x39417881f30d2e 0x161c4448675086e 0x13c0178889130e)) (q (w 0x77e06481a681cb 0xa4e2928dcd089a 0x2d4c50e80e11c4e 0x262c41b868d1682) (w 0xbc41a281f30d2e 0x7ce21b86750c26 0x15c0648a9d031d 0x389c2928dcd089a)))) (q (q (q (w 0x11e44a286910206 0xa4a0c7c4370cea 0x23fc5a0851f125e 0x63c0f985650256) (w 0x39423c8675086e 0xbe027802f0c26 0x384081896f1291 0x28141788e4c809f)) (q (w 0x396081804f1292 0x33ea0a5c30f0295 0x63e4d589b315d2 0x3e607c80f3034d) (w 0x19040da85610ff9 0x93c41641f3935a 0xbd402086971366 0x20b458742938b06))) (q (q (w 0xabe2c182f5049e 0x98a03dc07b018d 0x1040fa40c78252 0x98e032811c8253) (w 0xac63098c490df5 0x98c36682cd0d2d 0x25242ba82b10672 0x13141cc8a13135a)) (q (w 0x280471385ff1c72 0x1a2421b898709e2 0x321a158c99901a6 0x4a64cc82b10252) (w 0x26dc34482931279 0x36c509867d0e12 0x19e44d583c1077a 0xa4e06984371bce))))) (q (q (w 0x9fc06382670c69 0x1b8c2fc8b4103a2 0x3b44149893d0d12 0x19e42258a131a7a) (w 0xf046f384b701b6 0x10dc4728129077a 0x31e4cc80d30d12 0x24f40de81c5031d)) (q (w 0x19f42258a130712 0x379c25b80db0cf2 0x34c21b83bd0782 0x3aec4cc8709136e) (w 0x253 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2150148362716445149295238034014212),(2,5829743150972931858485),(4,119860593524869),(5,249),(7,119860593524871),(9,119860593524883),(10,38388007003780587916345400),(12,314467903544854216182614892585),(13,1148541614467727495),(15,37783101291044110716018729),(16,62871669684270893469147278),(17,1098996519732846725),(20,17047003262),(21,309063388067793831361749934760437430991754424201101356),(22,77380144857962414540718253),(23,5829743150972931579935),(24,8560329707622524969126),(26,93997782959210404992327709),(27,93696215411453565665189895),(28,20771641885506934479092479140827562013),(29,130868802688602808906743815),(30,936845489248239751),(32,1148550411634606176),(34,122607224676495),(35,117656200593463),(36,15436669071),(37,1044931881714384936),(39,6288101639254951974807060703780895),(43,118206627872822),(44,626473226745224938659165888674),(46,1044926384022028328),(47,52),(48,5111721853831664195683530607665172),(50,9195003944),(51,9731907624),(52,648593671881523241),(53,15099961385),(56,1052281677784264068520481103889),(59,8117490733720443977873),(61,6383285104566225485957),(62,9195020328),(63,5172640920343794502783978068688992),(64,2072801),(65,77078097884002593556127901),(69,123709420920918),(70,57127722438029772881797261),(71,131949516423265),(72,309519165997544756919495245870),(73,9371806280889344049310),(74,779209606685622405),(75,134155519410333),(76,1013410529593393224),(77,3547423),(78,14020088505352818434077),(79,134155116716180),(82,314474553079782138637051363405),(83,34714098538968011726871047799312283659025928044584),(85,118211393142943),(86,129660504112334830194294803),(87,767568466177138662583558398002),(88,4868134868181558494277222453936160),(89,8523427206779433664659),(90,8707908163813708087502),(91,139103053660295),(93,15436800183),(99,77077913339968774206128214),(102,557137699674391536141433643068),(103,314474553079768622890031177759),(104,1148550411231813822),(106,314470019275912664308439752745),(108,1220660),(109,119860593139845),(110,51509734987502575441508606129801043986),(111,963836848294928470),(114,4543792111076502596922100442112031),(115,1004420928095117408),(117,140202094755926),(119,93694961005834405560000519),(120,93095183987895063867220021),(124,10671546500),(130,9297978754047796494389),(132,127008022716529),(133,118209782366367),(134,126458267156663),(135,314474552489378214395135647773),(137,20771155060631400357405034913361821716),(143,1135037412252459180),(146,1010191111469124477347149619227),(148,74357793352374101839126624),(149,139103656943721),(150,42041257451983505357324370221982711955),(151,77380144857949218253676692),(152,1135037413527748797),(154,134154512572549),(155,6247232240250835160568904196268059),(158,77380661294733387281825954),(159,9408924972660920344783),(160,860287595594170409),(161,4259615217133407014784872632749628052252082220),(162,131956228079773),(163,257522057164172480027539349524),(165,990878240020267069),(166,1157548813655130270),(168,1117019159009239113),(171,314474553079800153584981114928),(172,8458368982935135597618757265449013),(173,626472017007631450510367391816),(174,126035128817723472588546068),(175,140200551743609),(176,9408956502255955337336),(178,1148549861341847756),(180,9445746396064791314605),(181,711654512695975969),(183,14429905029),(184,1089576),(185,14161658060),(186,37887541590262628033770625578773684265),(187,140200014921878),(188,4706091024657542326575001849053224),(189,16174571560),(190,140202833797270),(191,140202833830071),(194,111225787599515054718165033),(197,1148555360443703471),(200,65304572584608967016055999448767365160),(201,9408956494008477646968),(202,95118829854760),(203,125905692565544),(204,7895751451884929884213),(205,125905154768936),(206,125905155432488),(207,123709822853201),(208,1966243),(209,604184865318429929678664278057),(210,140753663434957),(211,9798992004),(212,139646433435745),(213,1026915284114505781),(216,1148541615004549206),(222,1040449719543210037),(223,1134994527406293116),(224,118211392823431),(225,127005338427432),(226,990907377279729725),(227,127005875298344),(228,127004801294376),(229,14429905053),(230,16979533911),(231,14428848168),(233,8783169831047500055721520677691433),(234,1035923583015108649),(235,1035927981531652230),(236,309071608233917839066560810585508399901809738808180740),(237,1117015317967151224),(238,1085494519159013581),(239,10000318596),(240,1139543212245262498),(241,131949516365865),(242,9076843046387410673871),(243,134155721130132),(247,120960373202996),(248,14429610120),(249,38219929822839675074815955810717605910),(250,140203169374423),(251,128104984256552),(252,14429511720),(253,11363649245956488470569),(254,792724804889280552),(255,1044931881714614312),(256,140203907317935),(257,1117024664621465641),(258,9408979014206577369250),(259,1148550411231920335),(260,113945944534689999508381741),(262,93693817303195486557298695),(263,9150598493086072537208),(264,42206680655955148702089181132784861212),(265,9335133495515099644110),(266,8560329705974398378119),(267,1080990919061856388),(268,102266259734690),(270,77380587633869427754893522),(271,995397782834741403),(272,33853944789819433645621292),(273,1031445275578392782),(274,277331515718263861816842534956),(276,9445881518349881163991),(277,16980574295),(278,124826276897675129070723119),(280,255046175978743030759926603796),(281,1040435979809374248),(284,314474553079813667132507963450),(285,77077581330138584218648710),(286,93091014604860055328366597),(287,70622499146272974635121726990330511407),(288,140202833731767),(289,3456780220052196516919280683034774613589639172),(290,140752589668509),(291,2535563662182935433296210846433284),(292,9445881522748598837463),(293,1148557008301646014),(294,2231322579063310801899941668446222),(295,1032479775865302696976280100905),(296,9408947489558471786679),(297,7932901679850490855571),(298,1499176),(300,767615921090031294442459283476),(301,9445881522746920943823),(302,11879686184),(303,126458267099176),(304,131402243891334),(305,9933201448),(307,1085469776657268776),(310,125909316911319),(311,11879702568),(313,33853833920188962826453008),(314,16174686248),(315,1148544910854864936),(316,106692389562949135944310825),(317,132506789388328),(318,128108608659496),(319,132506789404712),(322,732933347568179209939536224264),(323,9445867969613955039285),(324,1062975421309026468),(326,126035977494082992298827836),(330,5152346127108546462809597175119945),(331,7932924201695576113192),(332,118209782366374),(333,1085493419378843688),(334,10067435560),(335,12013690932),(338,1085494519158989007),(339,837769598262722613),(340,1032479775422441205078814007337),(341,11437580370974976958517),(342,15369732229),(343,4612231016111485132841),(346,12282036356),(347,104465886756996),(348,1031445275376910484),(349,85770027851804),(351,1040453574143393942),(352,257522055762161382530610438152),(353,1098976176620339252),(354,113810326331526),(355,66526292394024),(367,11437445230550093045801),(368,1286294),(369,104465886920854),(373,6973540362734121967669),(374,633902378359595188228338614447),(381,130870721258093759498174490),(383,314468810017930061362114166815),(385,860288146155643045),(386,309521583664725542743728103460),(387,1139548160517578940),(388,7708078289670069414946650274046002),(389,7646782895130054720405976321114141),(390,117659959017558),(394,139104395477151),(400,100063679094838),(402,16644833367),(409,1026943868463816800),(410,93394131760212470410018852),(411,9298010295745312423989),(420,1103502867602579604),(421,105015642783906),(422,125909182554260),(433,15348263095205009743903),(434,13245041498340280549398),(435,1117010915222388856),(440,1153054008510218415),(443,16980517083),(444,9445818463007429746864),(445,1108005919286091926),(446,13577884560991651110985),(447,115458245516350257065689143),(455,103366625956794904290566166),(463,631424986976103888760514003078),(467,122060220784775),(470,117661570228358),(471,126457663250566),(477,15053020595190753755202),(481,1085498367919530129),(484,16643792983),(485,309521583664725542743728103444),(486,1040455223410442399),(492,108311828643912),(503,1148522920622260386),(507,9408956492909435781240),(508,128452427041132916653998094),(518,134703866224772),(532,106693275069710118836174903),(537,4237311749177297981555786200275051154778791982),(538,1787978535861379090),(546,1108009218089869462),(549,14765555860),(552,14362288225),(553,1153060608667254932),(564,122060220711062),(573,309521583664725538894430634013),(574,1153061708313092311),(576,11437526291494960676886),(577,76775202269755489448607876),(579,131956026753228),(580,990907380769390724),(582,1108007568553951367),(599,990907379360178324),(600,9408979014206107541666),(604,77380144848943670346965168),(610,122060220809399),(622,140202833797325),(623,140752589643935),(637,299612925378680540035212025897),(644,9003038049645675290756),(645,1117020816129425449),(656,15436906723),(658,139104328851662),(662,9408924972111030304974),(663,127008492937414),(666,15101173893),(667,16175079629),(673,421971238626495623837783361260723659489286),(678,9076883578784258318534),(679,8449613206687204286623),(681,9445881518900643741918),(683,1117016417478754424),(692,126459139006569),(702,1416267480067752096550160367624577235917570077),(712,9445881510652964102334),(726,389300641935232441916208542080267184160785),(730,2150098843603716459575852614696964),(732,1107986125593870486),(733,93091014622876103306788905),(740,309521885453296455196713787433),(746,38388007003777839204630584),(750,77077913376038260135559344),(762,14462751817976295047214),(763,139647976980508),(766,74357830281905344559308966),(768,139104395952301),(775,8191250689517163757703),(784,9003042553245839540430),(786,14429708436),(788,89464347826474012186419205),(790,1148550411634589886),(791,9445881510652964200638),(792,1032478867289171909012273487901),(804,74357424408490929508958342),(807,140204713058509),(829,139103053660256),(830,2007092),(832,11437841579752894668822),(842,14429905032),(846,16980263069),(858,1153061706769506511),(861,9335151512112028041378),(870,8190899357064282710057),(872,140202431144086),(878,140202833797327),(893,1153061708313116862),(894,140754468872411),(896,108203546837467422882455593),(897,77078356160951921304895650),(898,93092785803076889464971293),(900,16980304029),(905,135254830145734),(908,16980517089),(918,1787965337157812228),(919,11363757331797856657444),(920,633902378211768997221594579055),(921,1823994134176776196),(922,1842008532686258180),(926,3514653),(927,3547445),(929,1769972931565568044),(931,2023557),(934,140202833854683),(937,1116992766971650089),(941,13208440776058035019846),(943,3514655),(944,14093884498192089202719),(946,125358017388692),(948,1085497268072390820),(950,125908175003669),(956,3547433),(959,1783483730447679532),(962,1842030525603495980),(965,210015244607582),(967,113260906135695),(978,15302025268),(979,1878068121400131634),(981,208915598762076),(982,132506252443793),(983,1144032512986611838),(985,4464594007626447396902),(986,67),(987,8302025738899525197974),(988,1720444885033402430),(989,3481929),(993,111225344864155832655675433),(994,1040455223410835663),(1000,3383639),(1003,3023159),(1004,732891939054749636707565772838),(1006,131951194325124),(1007,1153045214095057055),(1008,1135011021691519029),(1013,3514721),(1021,3481957),(1023,3984960646211910934569),(1025,139646433435735),(1027,990907380433846404),(1032,1008886589873487968),(1033,279808000370424893023302664236),(1036,14765072517),(1037,3481969),(1038,126035128867289459990233148),(1041,140752589652175),(1048,123615100264526885496700934),(1056,1035947775090065607),(1061,1044961022799282309),(1084,135254360244371),(1088,9003042556542897651821),(1092,16980386007),(1125,1153060609405583580),(1126,21103644608692609047026881622398394412),(1130,1032473428561865710277509947433),(1132,125352446599209),(1134,1032508487521463617753536962601),(1137,13134545706772720951337),(1139,9408979023553701060770),(1145,123709488152735),(1146,9445881521099398504638),(1148,11437553313092724973609),(1150,37783396483985286678093865),(1151,131956697145449),(1152,1135030266232430748),(1153,1148550411634647206),(1155,1144037465621373086),(1158,589386673116797172426522325793624188682246),(1170,1148557009375387855),(1176,14429905031),(1179,108202919607636518030991401),(1180,255046176163273525740431646761),(1181,120960306487444),(1182,9076834030390988685460),(1183,1135033558257049705),(1185,1117012568181407864),(1192,11437373172956122243091),(1198,1116993323036344440),(1200,37783101282014371540017193),(1202,1148550411634614491),(1204,631425288912419899384035377314),(1206,14130485214428430483478),(1208,38388007003766291043885087),(1210,13208949690512576405571),(1211,131956831363177),(1216,15101100189),(1217,93696437038111870624899103),(1223,140200551743650),(1232,105014904504479),(1261,1072087508158732360147104243748),(1265,103915527094429),(1272,4464580473187998277652),(1273,1720444885033271358),(1274,14093884498192558907423),(1275,126458267099270),(1277,140202833838288),(1278,3416421),(1280,1148536116574019782),(1281,933438225492831269580582469654),(1282,3383607),(1283,14093884498192760234015),(1284,3416445),(1286,1071984270166614182),(1287,14093884498193834369086),(1288,1153061708313116883),(1289,1008924524165496928),(1292,106692389477358200485765142),(1294,11437526295343385714710),(1295,93694961032856553415680031),(1296,1153061709319864540),(1297,1148539965200285846),(1298,17114521759),(1300,3383679),(1303,38388006873161902319960095),(1305,3121521),(1308,1040432131183132807),(1310,9408884439714182652111),(1313,13208364209916567396422),(1315,1148557009576755388),(1318,141295700902008),(1320,1040449725516660871),(1321,140202833854684),(1322,140202833838239),(1324,215420307399721715249061290004),(1325,118209782268051),(1326,11363739315200122454036),(1328,123709890871368),(1330,1108009217821393055),(1331,1153054008375959714),(1342,12987512183940916576288),(1345,314474552489270128005286756381),(1346,13221675141),(1349,9297870651718048931895),(1352,139103322169492),(1353,17114259603),(1354,1107986125593690175),(1356,51177732271744540592822693277680771078),(1357,314474553374930038865850195999),(1361,1153061708514468047),(1363,3416373),(1364,1116972980930379896),(1365,13208364209916567396390),(1367,1153060607592603709),(1369,138546787590231),(1370,9408924972660920287408),(1372,3383655),(1378,1819512527466643500),(1380,9371806280889343991966),(1381,140202833797267),(1382,14093884496543895789647),(1384,314474553374930038865783070751),(1385,9076834030390988685446),(1388,703187724824897537175839735820),(1394,1040445326731427912),(1396,8855464099249048592480),(1397,140202833838299),(1398,14020097521897922011165),(1401,17114603739),(1408,371413446070785582392838266916),(1409,38387195256937462955900969),(1411,10537205893),(1415,1693419987928547369),(1416,3449161),(1417,9445881522749001547998),(1419,1153054010859307215),(1421,1153024870982107281),(1424,111527244034444843116969992),(1425,125352446664809),(1426,11363464596172743024676),(1427,314470926191642825358326612016),(1428,11437260579666835972134),(1430,1139542662221324422),(1431,314474553374948058761917800477),(1432,123708816654469),(1433,314474552489270129104798400543),(1434,14899929271),(1438,9445818464106941382829),(1440,127008023134343),(1443,5172638444463715895991878848528532),(1446,389300641935207681905832873525591345864708),(1449,3547447),(1451,1148550411634647175),(1452,1135037413527888044),(1456,9003038048546163638420),(1461,1720444882952634419),(1462,3481897),(1465,9408947495606255190178),(1466,93695551301644764466978838),(1472,8855148793948214386743),(1473,38388006873161902185701407),(1474,963870386419851397),(1475,732891031327367257607480066056),(1477,990895282786115731),(1488,14020088513050473963612),(1491,14020088513050473570349),(1492,284377893859581741964303672503540174671538277199265798),(1494,1153047963545354439),(1498,1013430876867518663),(1499,134154848600212),(1500,126457663250569),(1503,9445818464106941358256),(1507,132503634845858),(1508,13134550211474074664996),(1509,9150666049822886010953),(1510,1148550411634221218),(1512,1153054010859249871),(1513,14093884496544566927454),(1520,9371954918371362455710),(1527,118210789040275),(1537,126035128867289459990429732),(1539,945862965953724135466091339807),(1542,1153054010859167901),(1547,14093884498192089145375),(1548,10537320584),(1550,1153045214363574429),(1552,8781695141205171814550),(1553,1031448023820116116),(1557,13208422760010325221446),(1561,1144032512785285246),(1564,93091900048575593386975273),(1568,14020088513050473963580),(1573,1228933),(1582,1153061704151875741),(1584,140204712845471),(1588,1368199),(1592,126451958226985),(1593,100063679012918),(1594,9445872513900143747260),(1603,1008926177124515936),(1608,13758783636),(1609,108202698242201285109932073),(1618,1010196854899879905402200621122),(1619,74961333834901890245099640),(1621,1040432130780577942),(1623,1148557009710989502),(1625,122060220588179),(1627,1657386792460812368),(1628,76171329655755785660235909),(1630,93091014604860055328464916),(1631,208924121587772),(1632,14020097521898996146236),(1634,1711436584052023325),(1635,9408965508355497582782),(1636,107599010140684363212816420),(1637,9150580475938179620984),(1647,11437841544018766741542),(1657,118203875909655),(1660,76171329655755785660235924),(1667,67103316016394208050987140),(1668,37783101282012172315336733),(1669,1099003667498041476),(1675,122408425186410819356295234),(1676,14093884498193834369118),(1678,1004420922859913246),(1682,140202833797328),(1687,113945870734198511432958029),(1696,9150566960191495512184),(1699,131407076188294),(1706,1085491217536663709),(1713,9445872513900143747292),(1719,89767428043307229095829545),(1721,14429905044),(1731,14429520007),(1740,1040435979809603750),(1743,1212551),(1747,135254360244374),(1751,17114833053),(1754,628947897750361596845895303334),(1755,134155184300228),(1760,1153025969889755293),(1766,134155184259205),(1773,1906700024235119248655621244010518),(1774,1499283),(1779,134154513129620),(1781,87421308928054),(1782,9445881521099398504670),(1788,1108003719927357575),(1793,1116980128896811128),(1797,228706539601976),(1803,9445881514501254660255),(1804,9150598490336890331256),(1806,126035128795205474451865645),(1807,38388007003778938716012600),(1811,1108003719927685270),(1815,138003609215111),(1816,1114245),(1820,1148544913002610895),(1821,11363464596172743024660),(1822,93091900341310668878880788),(1825,131406069620886),(1828,9150598493085333971064),(1836,1153061706366836926),(1843,118210252169382),(1854,170982179143736),(1856,9408956494009484279928),(1857,314470925933343350887830331423),(1858,115457101755155197662257183),(1872,140752589643991),(1875,124826276857168573564903465),(1877,11363739317949035880468),(1882,9150242665829321703544),(1885,15033376855),(1886,126451958202455),(1892,1139547059999326328),(1895,262463237855265752723526688774),(1898,9371950409823261671582),(1900,125908712800453),(1901,1032501536198000833635782402089),(1904,123155302629472),(1908,3434459057080132678569024700351018828506046470),(1912,77380144857966263838302384),(1914,1144019320927789214),(1926,7896026205551691227270),(1928,9003056068993060839629),(1929,1144040757646008425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x113422586790ec9 0x34c21b8e39028a 0x266434480c70252 0x98c509418f9d76) (w 0x63c0fa8c871c4e 0x31c09480d3086e 0x63e75d89990d12 0x252458781b51405)) (q (w 0x1314366839901c2 0x321c2788a011c4e 0x1a2421b89ad03ea 0x7464c385871332) (w 0x113433c82af1355 0x74471c814503de 0x31c4d98129031e 0x1a2438480d3136e))) (q (q (w 0x31e75d8999086e 0x31c0c7c00b1369 0x12dc1c8844a818f 0x19ec1568a1283df) (w 0x2394258820500fe 0x68a03fc4370cf2 0x2ae476c8c930a32 0x38f4509878d1c4e)) (q (w 0x26dc67c80bf01ae 0x266421b81f500fe 0x224400589b5064a 0xa4e33c8545018e) (w 0x1a24158c3251331 0xa4c0ba42bd8cfe 0x5d61648579057a 0x3b8433c807f19f1)))) (q (q (q (w 0x369c070810103e6 0x26d40ba83990766 0xc944cc81f5086e 0x151406382bd0016) (w 0x5d4128894882eb 0x2c1928999086e 0x19ea0bac545057a 0x19d43838a4704b6)) (q (w 0x10dc187831b136e 0x926383824883e7 0x33e41ca8a130da1 0x23f44d58679176e) (w 0x1044d98249136e 0x2d04770889103e6 0x5d44d68249886e 0x26d4192899903e6))) (q (q (w 0x261c06388910016 0x1a4c291850a82eb 0x112424883ca84a3 0x35c5098e271db2) (w 0x19e40fa8cf9017e 0x5d42b282511356 0x7cc21b868905ea 0x9244db80c71122)) (q (w 0x3b842264249818e 0x10dc71c8b410cf6 0x249410142518cea 0x1b4476c850a8407) (w 0x19ec2248dcd1426 0x92433a82510406 0x5d63498175086e 0x5d4101cebb1331))))) (q (q (q (q (w 0x7541724175831e 0x5d60ba805e831f 0x17943228cdf198d 0x281455c89371926) (w 0xa344164249836a 0xbc44f88697017e 0xac600582b08527 0x290a15ecdf903ad)) (q (w 0x2f241d9822f0e62 0x1e343c98ab90ff6 0x60413d8b251356 0x1f8415e81fd0096) (w 0x1a24472836d11ce 0x26b42ba82750e1e 0xbc421b889103e6 0x31c4c3825f1292))) (q (q (w 0x17c02082b102ea 0x2042166c00b136a 0xaf40fe81951b0e 0x7c4166815f06b2) (w 0x97c21b82750d12 0xac40ba800b136a 0x284c569415f8082 0x10dc0af806500fa)) (q (w 0xac434481750082 0x252414989aa8083 0x94413b8679136e 0x321c1d78c911bce) (w 0x21e471381f31dc2 0x69c2c386d1087e 0x19403e89871426 0x17c0ba80c71122)))) (q (q (q (w 0xac4344800b136a 0x212a0afc0411366 0x97e13e851f033a 0x97c4d58ae90525) (w 0x20444db81031292 0x3b840f882510232 0x22445a089b303e6 0x26d40ba805f018e)) (q (w 0x57c02082b10016 0x872128c2b1086e 0x1c1c12d807f0cf6 0x15a03fc4370d6e) (w 0x26aa02bc94902de 0xe414989f10eda 0x10dc03f89b700ae 0x9444d6856f03e6))) (q (q (w 0xac402089b302be 0x5d402f800b136a 0x106063889112c6 0x22d202bc395176d) (w 0x17c02089b9005e 0x2522017c00b136a 0x12d4448893100c2 0x112405f80d31dc2)) (q (w 0x13cc0738ed91bce 0x2c4da805f09de 0x1baa030c679086e 0xce455c8a291856) (w 0x1a5c2f381631056 0x1a3417889ad0092 0x2cd423583991292 0x1044dc805f08d2)))))) (q (q (q (q (q (w 0x26d44c384370b0e 0x1fe01780fd0016 0x26b47708ea70539 0x10dc325868d16c2) (w 0x12f427984ef01fa 0x17c17886971056 0x26e4017807f00c2 0x26d44c385870082)) (q (w 0x3b845b040c78016 0x26b44db8b410cea 0xe64448875b0616 0x2ae4063846d0252) (w 0x258c17886971056 0x1044dc805f135e 0x13cc27780fd086e 0x1fc03089ab01ce))) (q (q (w 0x26cc4c38587005e 0x2ea03fc00b136a 0xbc03f89490212 0x2064206402f9366) (w 0x241c5f0844d0896 0x3b8408c862500ff 0x10dc59a8e271262 0x31e02086910206)) (q (w 0x201a094c40d0895 0x284c683890717c2 0x3b8421b804111ca 0x192c072846a82bf) (w 0x206409a858d17c2 0x1044dc815f00ca 0x26d44c3843700be 0x389a0afc8b50016)))) (q (q (q (w 0x4d42c6864b01ca 0x17c02089b900ca 0x39600589b5086e 0x1c6c63a8301043d) (w 0x113467c8d0b017a 0x389c32586550cb6 0x394509881105c2 0x10dc017815f078e)) (q (w 0x261c7708625116a 0x22d205ecee1023a 0x16c139404f809e 0x1ffc6b781e9044e) (w 0x6d40c480191606 0x57e024816281cb 0x26ac030816388d2 0xb7c19c833d01ca))) (q (q (w 0x1044dc89af11f2 0x2524178802f0c26 0x15d4080805f018e 0x10dc05e8b41135a) (w 0x22d400589b5130e 0x2524178829d1cfa 0x15d4080805f018e 0x10dc05e8b41135a)) (q (w 0xbe00589b5130e 0x12341d380b71195 0x10247784061886e 0x173c0f0806109f2) (w 0xd1427d81f880c3 0x2d044d68575005e 0x26e44c38437017a 0x31c4a482f10082))))) (q (q (q (q (w 0x80c00589b500be 0x99a017c00b136a 0x2de14c804b0542 0x2aaa05ece310569) (w 0x10dc56940c786ca 0x5be0218da681cb 0x5ba011c0270045 0x71c14b4027807e)) (q (w 0xa7c0cd82c2807f 0x7520b7c67d0f4a 0x41c52d82e704ae 0xc0c02541758546) (w 0x69a0cdc2e305d2 0x9fc02541f39bba 0x1cc04a4203838e 0x1cbc41883ba80e7))) (q (q (w 0xc204ac0910b8a 0x17210fc1c704fa 0x634294419b8336 0xfec25c42278b96) (w 0x7a4029827284a3 0x2a6406085b50fb2 0x32f44ed83170622 0x8f43bc81fb0312)) (q (w 0x20a029c2910e7e 0x1cfc0fd40838d12 0x6ae11781aa847b 0x75212bc4791329) (w 0x19840c586f70bf2 0xd54733810302ee 0x1ad431c41778d12 0x1f8410041d58bfe)))) (q (q (q (w 0x9fc0e185fc8403 0x13b41098a208387 0x81625882050a4a 0x240078013034d) (w 0x138c00d86488013 0x192c2a9400f8d12 0x177459e89688027 0xd6c03942138bf2)) (q (w 0x121c215862f027a 0x1b7469284dd042e 0x3a039c4e30342 0x10dc38986fb080a) (w 0x2a4c15b413d89c6 0x121a0d0c35502e2 0x2a4c12082b70a6a 0x121a0bfc17f06aa))) (q (q (w 0x22120c5910c5e 0x9ce26e86dd03ea 0xcdc0b48aa30011 0xdd41b981a505fa) (w 0x9d402f817b18ba 0x694579800882d3 0x2efc20e800882f7 0x259413f8275156a)) (q (w 0x10844fd42778bf2 0x25942c880090952 0x1c00681a6852f 0xd1416f40078022) (w 0x27444ab88c3001b 0x694004401193de 0x107424f80088533 0xa7e28a81a50a26))))))) (q (q (q (q (q (q (w 0x1f7c26f8bd10011 0x1d1c150818e8563 0xadc13a8bc70006 0xa62001cddd06e6) (w 0x220c7cbd11d42 0x2214cc4df09d2 0xa865e88c1d181a 0x9540ff8ac906e5)) (q (w 0xa6413f827506ea 0x1da215ac29f034a 0x5ea15ec1970ba6 0x1940d3417b89ce) (w 0x1f6151806580fa 0x119a161c37d1319 0x1bec32f8e2f1a8e 0x69a166c6890df2))) (q (q (w 0x9bc6e042d181ee 0xfc0cd426f86e6 0x147c10a81c70206 0x99c101421584fa) (w 0x366407a835d00ca 0x9fc0e38a0d1842 0x108400440f58bf2 0x37b432e8213147a)) (q (w 0x80e4b2870d09c6 0x3ce08e80f300c9 0x1c3c23e813f0011 0x9dc039413f8bf2) (w 0x2efc09f42138e22 0x9d438785f904fe 0x10c026819a827f 0x147c13e80310476)))) (q (q (q (w 0x9da018c1c70d0e 0xe6412440438e1a 0x1a2423584690cbe 0x1ca11dcb7501c2) (w 0x276c54c40738e22 0x1a5c41b873f0522 0x18a452e424985e6 0x6d40718001030e)) (q (w 0x1cfc3bc82df16ea 0x2d4c14882f3041a 0x9de62582b68003 0x5064818b570281) (w 0xe7a15bc2911871 0x10dc3448713091a 0x3aac187830685a7 0x379c22480bf07ce))) (q (q (w 0x1a0216bc675096a 0x11ac16982d981c2 0x10dc34482d702ca 0xb6423541658d6e) (w 0xb3621b8689059a 0x1c0c16bc4a50011 0xb66344864f124a 0x5bc0d380230239)) (q (w 0x10dc34480d9091a 0x1c1c12d40238cfa 0x4720b7c43712ae 0x33e216dc0f700ca) (w 0xce458382d30c9a 0x3dc50e80650fba 0x7e423582c501c2 0x1c1e384370d12))))) (q (q (q (q (w 0x12430783ae85bb 0x11c405c82a68093 0x14841a784050cd2 0x19d43838caf1626) (w 0x10dc34486b70962 0x59416e40b9800e 0x1a5c41b8b530e7e 0x11e44fb894505e2)) (q (w 0x119c1d7897709fa 0x59621b8689091a 0x8c0b282730081 0xa9e71881a682cb) (w 0x85c71c85251b99 0x85a16ec675086e 0x5960b282e382e2 0x1a5c41b8b530599))) (q (q (w 0x594387832105e2 0x8c0b2813f005e 0x65c136853a8047 0x15942b486790ba6) (w 0x1c0b2868916e6 0x2cd40b2813f0046 0x2d6411b83748047 0x99c0ea825104f6)) (q (w 0x17fc10386f50d7e 0x1c4c16c8437001e 0x3e003870d0d12 0x3c003827f0405) (w 0x2742007c1650046 0x38405c816f16ea 0x1a5c41b8b5308d6 0xebc00782f503c6)))) (q (q (q (w 0x10dc344848d0e26 0x4d45838cf88047 0x69c06b82d30c9a 0x12340fa846b01ee) (w 0xc8205cc689086e 0x38405c8339143a 0x1a5c41b8b5308d6 0x3c17a843703c6)) (q (w 0x8e01186c30d12 0xef401181d11365 0x1c4c0078455075e 0x8e21b8689091a) (w 0x262202bc67900ad 0x95c04782af08f2 0x85c06b805705ba 0x26da047c023001e))) (q (q (w 0x23c4d589b3055e 0xb7410b80d700ae 0x8e59a8023001e 0x23e1d7850b03a9) (w 0x38e4009847d16c1 0x2dcc141808f0bf2 0x69c06b80570e1e 0x1c4c235848d01ee)) (q (w 0x3c21b86890d26 0x2742011c0070046 0x17a047c9570476 0xb6459640238046) (w 0x1c21b801b12ae 0x1cc38882968173 0x287419c824b011e 0x384007806b0172)))))) (q (q (q (q (q (w 0x2d4c415802302fa 0x1c34122408f906e 0x93c1548953020a 0x69c06b80571296) (w 0x10dc00d806b1596 0x23c34b40b98d86 0x23e007802300d6 0x8c03580b91c15)) (q (w 0x23e007858d011e 0x1c4409e829700e5 0x20dc5a98a1d0672 0x1ac344808f0d2e) (w 0x1634011817d01c2 0x2642047c05f001e 0xabc4c583390c5a 0x5f4070823b143a))) (q (q (w 0x13f4344815b132a 0x20dc5a9882b1312 0x35c02b88d90d2e 0x10dc00d8acb034e) (w 0x8c035808f128a 0x2cd402f8007001e 0x6e102821c801f 0x6a011c0d300ed)) (q (w 0x1adc32784b50e0e 0x69a00dc007086e 0x7c4153407781ae 0x8cc086408f80ce) (w 0x3b6415c40b98206 0xb8406d82d0820b 0x23e047816a827b 0x27da05cc3550171)))) (q (q (q (w 0x379a07ac00701ea 0x36633e843701b2 0x112c1878edb1389 0x240698023020a) (w 0x193417689e28047 0x112c6f384af07ce 0x24ec003870f01a6 0x102082c4b701a6)) (q (w 0x56e00784e308f2 0x2fc44684990795 0x6c4ca416582b6 0x3c27884ed0012) (w 0x19c08e416b82b6 0xc6c25e80b102ca 0x7e409e888d0932 0xbc400784f109da))) (q (q (w 0x19e0ad80b9128a 0x19e412f81df1bcd 0xe44c5806711fe 0x223424c80b9128a) (w 0x56c4c88009086e 0x13c427681f9027a 0xe60b587b5001e 0x7f42b281810609)) (q (w 0x3dc17880650096 0x75c4a2831b0932 0x80407a888d01ca 0x56c34481f918ba) (w 0x4fc13a870f0d86 0xe60b58039000e 0x12e63881dd11b1 0x2fc069815d1119))))) (q (q (q (q (w 0x262441686791bce 0x10dc17a82af0d2e 0x3c27884ed0012 0x11ea033c15b1322) (w 0x379c33c89890312 0x223418d849902ca 0x2421b8689020a 0x56c00784f109da)) (q (w 0xe40b5806705ea 0x162402589908163 0x13c427680090162 0xe601c815b001e) (w 0x12e0fc813d011d 0x223408281e300cd 0x1b8c68e899502ce 0x6c0ad84370d12))) (q (q (w 0x3c27884ed0012 0x13b427a80390096 0x2406c800f09e2 0x10400784f109da) (w 0x192007c00f09c6 0x9fc0e380b714b6 0xe600383148037 0x10602a81b703d1)) (q (w 0x12e2f782690f85 0x2200dc0070035 0x18cc32e86031e22 0x193c1fb40558c76) (w 0x19e00386890e06 0x69a058c1511325 0x2de21b80c91682 0x36c3298253034d)))) (q (q (q (w 0x2d042268e2706f6 0x1a3421b80d301fa 0xa940ee89428173 0x3d6279854e81b3) (w 0x162c4e180d913c9 0x8f43fe413d8b0a 0x107c211800882b7 0x358c2e7805482bb)) (q (w 0x1ffc557801880ab 0x179c19c80d482cb 0x9ec35c805482d7 0x1c6c35d82751ac6) (w 0x2340a44055800e 0x1c06581271716 0x136c2708222811b 0x37340fc81de8197))) (q (q (w 0x49e33a8437089a 0x5be4f581498922 0x329c4f6816b0091 0x273c63081c101ea) (w 0x24c44aa89e50162 0x131c74140498722 0x27b452682048163 0x270c02488c10162)) (q (w 0x25543a982910462 0xe240d389cf1262 0x112405f80c9016e 0x19d421b844d1b9a) (w 0x1c4f289eb0922 0x389a024c9b502de 0x37342248ed906ce 0x358c465865f0d72)))))))) (q (q (q (q (q (q (q (w 0x1c6c24886730b9e 0x15b40a3895482d7 0xe244e789310a36 0x2fc06480b7034e) (w 0x10dc2268dcd0892 0x5ac4e184910cea 0x1264f580490292 0x47408b80f700c9)) (q (w 0x270c0e28960828f 0x12440a4c44d0cf2 0x34c0a38753086e 0x12424c889d0396) (w 0x1b140ad416b936a 0x301a0adc7ff11c6 0x278c46e818b109e 0x264c2578585061e))) (q (q (w 0x56c4e780b91182 0x51c3a9816b13ca 0x193433c83891386 0x113422589550c96) (w 0x227421b80d30396 0x12444da80490932 0x5c40ef4049800e 0x5ae0a3815b83f2)) (q (w 0x1b244f28239126d 0xb7c3928399067a 0x2ae4424851308d2 0x1e3439f80cb140a) (w 0x1aac00c8e3b1386 0x2ec4f6857912aa 0x2dc1b38273139e 0x1ed424880bf01ae)))) (q (q (q (w 0x125418d816b00d6 0x12444489eb1326 0x5f6392818e82df 0x1e4c3fd8cc913ca) (w 0x270c2dd85850312 0x255433c83890522 0x5bc6b9844d0896 0x124418d84371326)) (q (w 0x5ac035888913d6 0x1c94150416f8092 0x16ec0c483348317 0x19e4187858b1386) (w 0x113425789930712 0x124421b80d31302 0x5ac035888913d6 0x27940e589550522))) (q (q (w 0x1240b7889d0316 0x5ae00383cc8093 0x3b22024c00b0091 0x15413d85cf06f2) (w 0x15633a871b04ea 0x11421280750141 0x129c004404587ee 0xc643bf4075896e)) (q (w 0x3b2403340a18626 0x1c4c74067924a 0x63e003821882df 0xfba0cbc0071341) (w 0x1c53341b7800e 0x7160038b1a8383 0x2f320e8c00716e5 0x1c1a541d5800e))))) (q (q (q (q (w 0x77e00386ba83bb 0x35520f4c0071955 0x1c05941f1800e 0x78600381e08167) (w 0x12c2101c0070589 0x1c02c4207800e 0x25e003809680b3 0x8120bcc00702f1)) (q (w 0x1c0414205800e 0x866003826e8107 0x182001c0070005 0x9841e14007800e) (w 0x8d411b803d0146 0x7141b9835303ba 0x3a1201ec725084e 0x1f9c4e789551452))) (q (q (w 0x389c282868d0d22 0x15c4f68367098e 0x18621b89e5040e 0x23c03082631a15) (w 0x149410186251182 0x49c33a843703f2 0x27944c984150092 0x2c843e14061936a)) (q (w 0x7162c585e7036a 0x389c1bd85250c41 0x3d42244207886e 0x10dc05584690a4a) (w 0x118c0af40f581fa 0x179c06a833901ea 0x3f4103868d139e 0x19d44c989e50b16)))) (q (q (q (w 0x8c605981a68447 0x11ac29284f9055a 0x1a3421b8a511c4e 0x59c21485048467) (w 0xd1405889cf0466 0xbbc11188c1098e 0x1b8c4c984150092 0x27da111c9e5136a)) (q (w 0x40c49882070466 0x1b8c11189550d22 0x373405b42238cea 0xdec292823396c2) (w 0x3f421b868d1c4e 0x9a439f8ee8846b 0x2c0c6b780411012 0x6242c580190e02))) (q (q (w 0x7ea020c2ef0522 0x1cfc4ed8cbd1d9e 0x141450c87ef01d2 0x23040b384c7068a) (w 0xbbc02089cf046a 0x25e44ec80490522 0x27944c9858b082a 0x1122020c9c30312)) (q (w 0x149411a8dcd0906 0x2cd44988e2713ee 0x1044aa86910206 0x26d433a84370446) (w 0x1f5c02540418dc6 0x96c292404b91f2 0x1adc21b8205043a 0x18402089ed149a)))))) (q (q (q (q (q (w 0x192020c89d0d86 0x3f408d86250192 0x7d465c836680c3 0x816344843701ca) (w 0x8761b380b7168d 0x10dc33c820504be 0xd9c0328e308447 0x141425e8a2301ee)) (q (w 0x170404e88470fd6 0x43c4f682231386 0x7e403088c1011e 0x105444e8049086e) (w 0x27944da89eb1326 0x23344aa408f8082 0x2945e98a0f159a 0x25e44ec89cf0176))) (q (q (w 0x4243558993082a 0x2274576883d1452 0x43a04ec9b513d6 0x162c04e410982ce) (w 0x2bb4422881b030a 0x10544f581091182 0x27644e89b51326 0x2fc3a984bd0225)) (q (w 0x81467c8931091a 0x27ac18d804903ea 0x23040b384370d12 0x42644e89b5144a) (w 0x874087c0d700ad 0x42621b86790212 0x1d4c3f48a7d1669 0x62468485c11806)))) (q (q (q (w 0x23040b381091386 0x105444e8049144a 0x264c2c589b513d6 0x104047809d13da) (w 0x9e4282404193ca 0x23cc07e815e811f 0x4344aa83451182 0x283c68c8339097a)) (q (w 0x1aac365883d1452 0x1244e7827313da 0xb8a04ec88913d6 0x5ac46089f5097a) (w 0x1aac365883d1452 0xc6c024821313da 0x2552084c88913d6 0x279404e810904aa))) (q (q (w 0x42644489eb0636 0x43c1a6820f042d 0x43618d8e3b017e 0x40c6b98c4b016d) (w 0x212439f810d12aa 0x1aac4b086cb1386 0x1ac04e807313da 0x22244f5831b0212)) (q (w 0x10444e89e50092 0x3b2410181e68083 0x1040fc812700aa 0x270a02ac675086e) (w 0x12d40b284490722 0xe601c804080e7 0x390c23481db0c6d 0x80c1b3825108a6))))) (q (q (q (q (w 0x1c08781e10b9e 0xd1416f80351386 0x1cc4a180391182 0x19d41bb80550ea6) (w 0x2554020889d0e36 0xe621b86e3139e 0x45465389011771 0x43c33c8de7089a)) (q (w 0x6471d89c3017e 0x230407e80610ea6 0x20f439f8a29140e 0x27ac18d8aed1092) (w 0x26d444e84370072 0x2f2200cc9cf12aa 0x2ae43fd8a430766 0xe62b5878d0f26))) (q (q (w 0x5540a980890249 0x2b1411387fd0136 0x6ec0dc87330e6a 0x15628d8291018e) (w 0xecc39980850075 0x2f2411383b7158a 0x2aac404880113fa 0x30402a83410596)) (q (w 0x179401c82b3164a 0xfac0c7863705ee 0x112c0c0819507c2 0xf441c981fd10ee) (w 0x19400b80d7008a 0x146c2b584bd07ee 0x8a407080f706ce 0x81407289c303ae)))) (q (q (q (w 0x9d40fc82230402 0xa444c9897913b2 0x1c3c3448955139e 0x10403389eb0636) (w 0x27b451288c102ce 0xe644e89b50032 0x19e410280271b0d 0x9e02080670d12)) (q (w 0xe645ba80e11b4d 0x9c4e18939006a 0x27ac18d80390ea6 0x264c020889d00ce) (w 0x27b43448955139e 0x76c29740198032 0x3b242fd83a50c72 0x1c6c13f8275024e))) (q (q (w 0x18446040278082 0x2bb441e8a29140e 0x4fc4f6802713d6 0x9e4da8041113a) (w 0xd621b8ec90465 0x1e6c553813711a9 0x59c1a28ddb059e 0x2edc25e88c10712)) (q (w 0x80c29780ab01c2 0x270c01a83a51c4e 0x3645a089ed027a 0x19d421b80670dfa) (w 0xa444c98041113a 0xd6020871b0d1a 0x2d0406c810f0461 0x1b42da4039886e))))))) (q (q (q (q (q (q (w 0xee02d8b8700de 0xdd431b823702dd 0xec43b842506e6 0x2b6409d81210246) (w 0x1e4c5b6897913b2 0xc6c0fd87950e7a 0x62454189ed0e1e 0x5ba01dc1670522)) (q (w 0x33e432688f5025e 0x2304004803b017e 0x7545128e3908fa 0x2a0c4f6870f0bf2) (w 0x10dc01c89c30312 0x26d4020889d0092 0x1d4c01a89eb0522 0x264c4aa8019004e))) (q (q (w 0x3b243004019936a 0xa3c54a8b6a804f 0x4645f08818806b 0xacc05f81f30c4a) (w 0x20f439f8a29006a 0x26d44f68aed1092 0x1a4421b8e271262 0xc6c59a84bd0206)) (q (w 0xd43878176806b 0x270c0c4802713d6 0x10dc49880391c4e 0x10400d8691113a) (w 0x6408180bb03d2 0x14fa00cc04102fa 0x19443318a85033a 0xe9c7138cb3034e)))) (q (q (q (w 0x9e081869109c2 0xd606982db05c1 0x9c40e2403b8032 0x1c2400c404180b6) (w 0x345c0b6808e808b 0x17243a18ac50ec6 0x1144f586ab014a 0x3540258041067a)) (q (w 0x72c4aa87530522 0x27644bc8049029e 0x10542b880190266 0x27b42f389b51326) (w 0x10601d89cf13ca 0x230405880bb12a9 0x26d44e7803b0082 0x192020c9ed13ca))) (q (q (w 0x12e08d8117018a 0x7c1b380571385 0x34c21b89eb127a 0x255434489cf1b5e) (w 0x279401d80190396 0x1894460401f8082 0x1c2406989eb1666 0x273c0e58955036a)) (q (w 0x255401d87530522 0x742020c0190396 0xfdc07b836700f6 0x34c21b8105127a) (w 0x1044f680830d12 0x7e4da801f0032 0x10607480e30e59 0x230407e84e502c5))))) (q (q (q (q (w 0x179c06a8339068a 0x62c4f6895513ca 0x6400f82730396 0x264c4e7803b0af2) (w 0x2e47138144803f 0x15621b868d01fa 0x27b471c81450291 0x27c713894280af)) (q (w 0xb3c33c81ef01c2 0x215c0678b531386 0x10dc5038345098e 0x1544f588c100ae) (w 0xa4438480d3086e 0x1240e589550ea6 0x26d400f868d0032 0x332a024c9e50076))) (q (q (w 0xdec21b80b91c4e 0x3f400f80190d1a 0x41423e894280ab 0x1a342fc870f1c72) (w 0x2f842354057886e 0xc3c07084af1c4e 0x213c5a982a9059e 0x27b4503834510ae)) (q (w 0xe402b82911386 0x25543a980d3086e 0x6402289eb0396 0x26d44c9801f0d1a) (w 0x15446080490076 0x34c21b8148803f 0x7c0358019095a 0x7c01d888913d6)))) (q (q (q (w 0x6400f818b13ca 0x32c25480088033 0x2c00c401f89c2 0x82c30481788033) (w 0x1a3c0e38db50ab6 0x156a01cc51f04fa 0xee28f81c704fa 0x2692022c40b0aad)) (q (w 0x380a024c0190792 0x15608d811d01ae 0x15e5d38a330309 0x18040ef819706e1) (w 0x7ac0d780dc80cf 0x162c02d827103da 0x1be07d827680db 0x305c1a282ef12d9))) (q (q (w 0x66a039c29101da 0x9fc0e382e900fa 0x32403b407b8d1e 0x18e0318eb480ef) (w 0x1f614e8077022d 0x29a041c1711c06 0x282428988231daa 0x215c42784910e7e)) (q (w 0x134c60b8b83052a 0xa4400c89a513da 0x1244da808113d6 0x31a40fe40859182) (w 0x23e064807700ca 0x273c0a888130499 0x1bd4043826b0d0e 0x1aa431e85c50122)))))) (q (q (q (q (q (w 0x25e466286cb0d9e 0x159422c83b8810f 0x2c4416a81ad03fe 0x21c424884316a6) (w 0x47422780510712 0x9741ba822f011e 0x21dc19c816f0436 0x386472c8a110026)) (q (w 0x127c2ab840f07fe 0x134452985150922 0x3b414884bd0996 0x53404289a51182) (w 0xc6c04189930032 0x1244da808113d6 0x7dc05a405192aa 0x19e422486630512))) (q (q (w 0x23c117816e8123 0xe3a047c37306ea 0x20743e88c410c7e 0x187c40b88151412) (w 0x2444e18bcb0b82 0xf8c225808f04ca 0x208c2078e8107be 0x269428b851315d6)) (q (w 0x27ac18d89e50032 0x27602489b50102 0x21e36586ad010d 0x26c2d685c500e1) (w 0xe240438849108a 0x86c12e808f089e 0x4c43b833902de 0xffc70c8e591422)))) (q (q (q (w 0xfc42738193081e 0x124424f85570952 0x5340428051013a 0x27944ec89791326) (w 0x26d404089eb0636 0x12404188c101da 0x227400c89a512aa 0x12240a685168027)) (q (w 0x20c06980970ca2 0x1464da84ad02e2 0x4a038c25d02dd 0x4e024801900a2) (w 0x208c08f8ed90121 0x21612e89fb15d6 0xbf419b80831de9 0x9d41ba808106e6))) (q (q (w 0x1244da80130e4a 0x4c392808102d2 0x640288049136a 0x208c6a040138092) (w 0x3a02028c4df0a2e 0x20e289851707be 0x2542009c2550025 0x187430f86cb0afa)) (q (w 0x206c424818703b2 0x1cfc5808057140a 0x9c420c878d0f26 0x342418d88771c76) (w 0x2fc064889d00c6 0x25e402a811705c2 0x1ac00c89a513b2 0x27ac35580130b16))))) (q (q (q (q (w 0x230402489b50102 0x269404089eb00e6 0x264c02489b50026 0x27b44f289550032) (w 0x21e21189fa80af 0x145437d83ff0aad 0x21a047c71114a6 0x11645a640878952)) (q (w 0x20c4c040918772 0x1b2041c89d095a 0x21dc5028b6d015a 0xcec3c687930f2a) (w 0xc6c52c8e3b00c6 0x230444e80bf0192 0xb8408d811713d6 0x26944ec808102c2))) (q (q (w 0xa44009806b0032 0x15c02489b513ca 0x76202bc99312aa 0x1cfc5928e3b0182) (w 0x1b2c424883d16a6 0x34244e182ad0922 0x26944ec89790636 0x1aac009806b0032)) (q (w 0x26e02489b5002e 0x2274256881900a9 0x26d404089eb0136 0x1cc4608e030092) (w 0x255400c8013134a 0x1244da808113d6 0x3a04043887680ab 0x2db4056808f00da)))) (q (q (q (w 0x1e5419c833b140a 0x38ec52c878d0f26 0x1ac00c89a513b2 0x27ac18d82910026) (w 0x1b602489b50102 0x1e843dd875f0121 0x287c10d83890f3e 0x284419c816f089e)) (q (w 0x3a0421583ff011e 0x270c33c834d0326 0x16c13884190582 0x26944ec897910ee) (w 0x4c2c5806b0032 0x2044f5831b0e22 0x230403680c3017e 0x279402489b502c2))) (q (q (w 0x1d340ae406d9326 0x1ce04381931d02 0x1c44039806d0105 0x1544f68049136a) (w 0x15c07089e512aa 0xb4022802080ab 0x179414584270f5a 0x2d3437889c310ee)) (q (w 0x1d7c42b81fb056e 0x1e845a980c3154e 0xd1450f8a590f36 0x12f472488c101da) (w 0x27ac14f86ab0636 0x25e404087250a6e 0x1ac00c89a513b2 0x227402489b50026))))))))) (q (q (q (q (q (q (q (q (w 0x1222016c9550043 0x14dc411851702e6 0x12b406988190e4a 0x1244da802d1832) (w 0x2e14206809e805b 0x14dc41180511286 0x34c4c084ad0e4a 0x255400c802d0042)) (q (w 0x8602489b500aa 0x1c3429b8e81053d 0x27b402489b5005b 0x2432010c0550042) (w 0x1d8459388570bde 0xd4c01988c109a6 0x9dc03480bf0672 0x27644bc8c4b022e))) (q (q (w 0x162c0358019134a 0x2044f5831b0042 0x4c1388049136a 0x264c03188770832) (w 0x198c44081568067 0xab401281350922 0x19e4019895d072a 0x342413884191386)) (q (w 0x2f44f5806310ee 0x8403580811bba 0x26d44c980130b16 0x964f689e50092) (w 0x4746cf88191551 0x227406984ad1bba 0x8402489b5004a 0x8402489b502fe)))) (q (q (q (w 0x2242f883f8804b 0x145c364840f044a 0x125424d8a0911ba 0x86c42788530922) (w 0xce40ee89f3145e 0x39243f088c10006 0xa7c29b81c1097a 0x184c01089790e4a)) (q (w 0x1aac18d8579073a 0x4c035871913d6 0x273c0128019134a 0x1244da8993113a) (w 0xf2001c87713da 0x26d400180338516 0xe01280210092 0x8dc32987690a11))) (q (q (w 0x1a40f48a39045e 0x145c40c817312ba 0x70405e85371046 0x9401080130e4a) (w 0xe3a01ec049136a 0x23543e885bb0c8e 0x1dcc3b880e1154e 0x18dc13282851602)) (q (w 0x270c09881890b0a 0x141c20484030a9a 0xa7c29b8557097a 0x4c0358019134a) (w 0x1c940e0868f1326 0x1244da8021004a 0x8ac4f5831b007a 0x21dc02d8019134a))))) (q (q (q (q (w 0xc01989930026 0x940108049136a 0xb40124003913a 0x7c40018049136a) (w 0x8402489b5004a 0x3cc02540038016 0xa6458b80088017 0x6da009c1a509be)) (q (w 0x6606885ff167a 0xba005c0d30015 0x1a3c01d402188f2 0xb604089dc804b) (w 0x2a44019c081134d 0xf60e689ee8077 0x116388835b1c2d 0x12621b867902b1))) (q (q (w 0x2672025c0eb1351 0x22028c9d3001e 0x3c4d3405589b6 0x3c462405793de) (w 0x3c4dc405b9166 0x11dc00140639332 0xbc4104869680d7 0xa8c2dc406d8006)) (q (w 0xa039c691020e 0x12d416b408388f2 0x164400c8140810f 0x1c34296858f083a) (w 0xce01989988033 0xcc00780811371 0x3c4cd408980ae 0x3c4f4408f938e)))) (q (q (q (w 0x73401940919346 0x2760e689848137 0x2964c2800f132d 0x29e450800f111d) (w 0xac2056c4971949 0x2644a240b18e4a 0x17042bd8b2e816b 0xbfc5e940b78006)) (q (w 0x2ae45148ba712ea 0x20b44158d2f1412 0x179c2b780150d2e 0x2e635580030c26) (w 0x3a9c5ba8cf3126d 0x26142c0899a8177 0xc47f801b017b 0xeb2062c0030ad2))) (q (q (w 0x10144d1807b01fe 0x1a3c012821f042a 0x111414d8008804b 0x273408180270d22) (w 0x31401289ad133a 0x2c8c00140278aca 0x1a3c10a898480f7 0x184c2c3807b12ee)) (q (w 0x23fa013c003004e 0xccc00180bd02fa 0x25c14340bd8006 0x31615e82750e4a) (w 0x268c04080c78cf2 0x32605e802f0103 0x1c941b9809306e9 0x17d2049c16b04ea)))))) (q (q (q (q (q (w 0x32e3dc819109aa 0x3c28f81c30125 0x7a067c68d0006 0x34612f821709b6) (w 0x32405e802f019e 0x22244f34027804e 0x5f44e640bd819e 0x9c4d6899d0193)) (q (w 0x9c06f8002804f 0x33c0688986819f 0x9c2c3861300f6 0x9c30989770006) (w 0x6ac15a40278006 0x9d4392817106ea 0x26744d180eb00f7 0x1f841ba40cf805e))) (q (q (w 0x62c13a87250126 0x6e00d8003001e 0x22244ab40938d86 0x35e444801a81ab) (w 0x366498803f0d29 0x20dc10b8b530555 0xd145688697097a 0x22fc06c895305e2)) (q (w 0x24444489e702d6 0x33c013800301ae 0x33e01780cf0192 0xc3c04b80d30691) (w 0x2e84660888f0922 0x282401986ab016e 0x6640178697105a 0xc3206bc99b0006)))) (q (q (q (w 0x9c06b89a90342 0x56c25740d7819e 0x221c248830f086e 0x252c05b8ba11982) (w 0x20b450486ab01b2 0x50a06ec0030d2e 0x17141a2849505f6 0x2cbc45b86cb0272)) (q (w 0x1ed405b831b1c7a 0x20ac51488370e7e 0x20b450486ab174e 0x37e14880030d2e) (w 0x28450e80170081 0x12f46608345042e 0x225c108889310fa 0x3c3da816b01be))) (q (q (w 0x20dc5a9861301b2 0x1aac116882d1412 0xd400186971056 0x56c08b404181ba) (w 0x230c1a28a1d01c2 0x10406a888902d6 0x9c34b883716a6 0x33c06b80d90006)) (q (w 0x10600180d7037a 0x274405b80351129 0x9544a640d99112 0x26ec06c82f101bb) (w 0x35c06780030082 0x56c0b88c328083 0x35c0078041019f 0x3f402740418006))))) (q (q (q (q (w 0x104017404f8006 0x104040899c8083 0x8b40658a9a8103 0x20dc415873f1452) (w 0xc03686ab0d2e 0x254c45f82f1068a 0x1b0c00d816b13aa 0x9c0018025017a)) (q (w 0x6e04080410a46 0x242036c0c90101 0x9400d80bd0126 0x104001808100da) (w 0x223c18d80cc8037 0xcc33c8097130a 0x6c02080270006 0x184c0688040804b))) (q (q (w 0x20b2036c0250036 0x37417886970092 0xd435588950636 0xc036888913a2) (w 0x9e0128041004e 0x9401380d100a1 0x104001801b0c26 0x1ec017401b805e)) (q (w 0x1c9400940258dc6 0x9e03589908027 0x1f2012c01b004a 0x95445581711bd6) (w 0x1040a780048083 0x2dc15d40418006 0x2622024c00305e2 0xc024805188ee)))) (q (q (q (w 0x1240df807c8093 0xc0e681710016 0xc00d80050036 0x96012801b0082) (w 0xa020c71102d1 0x1ea024c01b058e 0x23fc00140438086 0x367c786814a80db)) (q (w 0x17dc256800b05c2 0xf4149831b1142 0xb2422a89c713d2 0x2e017800300da) (w 0x1c441ba807106dd 0x1460288002807b 0x2fc028828d1565 0x9c01e830f13e2))) (q (q (w 0x1b434b882d0016 0x73402482f10086 0xc00d802f004a 0xc0e680c48017) (w 0x6c017800b0cf2 0x9e013801a804b 0x9c00280f900f9 0x2c12f8003004a)) (q (w 0xc401c40258036 0x724026855e804f 0x17434380288063 0x1dc08881c90062) (w 0x139c0f285148053 0x127c00488030d0e 0x474032843b089a 0x3e40a68029069a))))))) (q (q (q (q (q (q (w 0x94063802700fa 0x11540e6867904be 0x9f4001801b005e 0x6c75e800b0a3e) (w 0xfc08c400b8006 0x10dc15f40258206 0x151423c800a804f 0x2a014c003014a)) (q (w 0x11d4014403188ea 0xa62a2800b0006 0xc600185450061 0x11e422880351119) (w 0x151400580398006 0x28a4030837e807b 0x2bb441e847908a2 0xc2a2800b007a))) (q (q (w 0x114400540298052 0xf6201ec0030a8a 0x11340438ae510f2 0x11e44ca8675089e) (w 0x10dc0fc868d00ee 0xc42a2800b007a 0xc82014c0290006 0xf40fc8077004a)) (q (w 0xa42a2800b0006 0xa62288002804b 0x12444cb80851311 0x90c70e806b031a) (w 0x2c9417b80a9003a 0xc3c19b8065197e 0xdcc1b7811d04ba 0x96419c80bf0432)))) (q (q (q (w 0x2d4c39f8a09143a 0xbc43da8837105a 0x38400181cd0522 0x104789401d80fa) (w 0xc6012800312ee 0xc434b801d1565 0x5c403e80f9029a 0x734014800b005e)) (q (w 0x11c00182f10592 0x9540018c730017 0xa612a8946803b 0x22c2005c00b003a) (w 0x31cc001897100d6 0x2c0b8807d01f2 0xc0e68ab30006 0x2bc03e401d84aa))) (q (q (w 0x1a5c41b8b5302e2 0x267400589850aea 0xc178801d004a 0x2e00e80290522) (w 0x7621b80d31845 0xd1416780e100f9 0xc14882f10053 0xf601088b08063)) (q (w 0x20dc5a980610062 0xc178800b0d2e 0xd4005403189fa 0xc4095893e806b) (w 0x21f2018c0250006 0x2bb45038061006a 0x20b44158a091452 0x5641b1403f8016))))) (q (q (q (q (w 0x18433c831b1162 0x11e42b48039086e 0xc4355803f0d2e 0xc17880250016) (w 0x2c00781a8804b 0x227a012c0250006 0xa2018c8911112 0x1a5c41b8b530522)) (q (w 0x230a014c00305e2 0x18403b88b50076 0xa4005845503f2 0x2ea421a80a08053) (w 0x16c42a380e30f4e 0xb3c01b84d5099a 0xd145688e1f1652 0x282439f84550f6a))) (q (q (w 0x20ac55c823f105a 0x20cc41b8b530522 0x2c35582f10d2e 0x18443e40378006) (w 0x51a01ac0350016 0xc01a8e3d017e 0x1cfc01480370016 0xc1788697106e)) (q (w 0xa600584550036 0x15bc4c8817d130d 0xc00d80290aea 0x94067800b08aa) (w 0x73c001800b001e 0x4a404f400b8016 0xc44318401b81a6 0x92407185430d66)))) (q (q (q (w 0xa441a2820d059e 0x20dc5a9882d0f6a 0xc00582f50d2e 0x10dc5288c70804b) (w 0xa6080800b0006 0x26b44a4800d1169 0x36005800300c6 0x22da01ac0251129)) (q (w 0xbd416f81d3068a 0x20dc5a980030016 0x20ac55c882d13fa 0x20dc5a980ba806f) (w 0xbd434b882b1572 0xe62f380030016 0x195432d812d18e9 0x43c03b80e5034e))) (q (q (w 0x2dd401b80e1000e 0xc007800b05ea 0x1a74444883716a6 0x1e38d86fd086e) (w 0x1c45c89c90069 0xbd434b84370d3a 0x2d4c00880030016 0xbd40078697106e)) (q (w 0x82003c0030016 0xb7c19c816309ca 0x2c001899513a2 0xde07e883716a6) (w 0xc22682eb00cd 0x16201dc6750e36 0x58c32a81970bae 0x2ac2798e271082)))))) (q (q (q (q (q (w 0x1bf401d84b5010e 0x10dc01b871b0cea 0xbd434b803781fa 0x1e00380030016) (w 0x41a081831531 0x29c01b805b041a 0x274c02b82df0e12 0x11543da800713c2)) (q (w 0x1a5c41b873f16a6 0xc00582f5001e 0x281c01e40078522 0x1a5c4158a2909fa) (w 0xde001800b05ea 0x115401b817d0019 0xbd434b883716a6 0xde00380030016))) (q (q (w 0x242ea83d10441 0x1e1427984ef015a 0x1ecc19c833d02c6 0x6d416f81d3159a) (w 0x2ae441689fd0f6a 0xbd415b882b1452 0x2c47c873f0006 0x3f4355883716a6)) (q (w 0xec010898a8077 0x175201dc00309fa 0x19e422482210922 0x39c4d58ed907a2) (w 0x58c27284f309de 0xb7c0e98339067a 0x20ac55c882d13fa 0x1cfc00182f5056e)))) (q (q (q (w 0x20dc5a9800b11f2 0xf601d843701fa 0xec01e80b11359 0x1a5c00380370c26) (w 0xde001800b05ea 0xc245db831b0bed 0x13cc2778ed90cf2 0x3c00582f502c6)) (q (w 0x282441b873f0006 0xce4047803b905a 0xb7c0e9805b01c2 0x27844e9800116ea) (w 0x115400382b7006e 0x27f441b873f16a6 0x1a5c4158ab9105a 0xc00582f5001e))) (q (q (w 0xe45c040078522 0x1a5c41b8b5305be 0xde001800b05ea 0x1c2401b80351171) (w 0x44444800d0586 0x206c41b8b5308aa 0xbd400786971066 0x4600380030016)) (q (w 0x2425a83911b6d 0x58c33984f309de 0xe419c89c113ce 0x20dc5a982df03a6) (w 0x20ac55c882d13fa 0xc00582f50d2e 0x2224010403581fa 0x4401a898b13a2))))) (q (q (q (q (w 0x22008c0070006 0xf4400b8bb50036 0x175421982470922 0x38c23480951752) (w 0x12f426a84cd01c2 0x22545948a1d001a 0xd1450389f5041a 0x22e44e489cd004a)) (q (w 0x282422a87b5006e 0xa444158a29105a 0x1cfc5a988f9000e 0x2c17a8697106e) (w 0x3600886ab0006 0xbd434b80390079 0x8200bc0030016 0x56418d8895003a))) (q (q (w 0x10dc12789bb0cf2 0x20b4001800b05ea 0x3400b89cd1316 0xbd434b80110d56) (w 0x3600380030016 0x415b84790111 0x278439f845505ea 0x2c001800f132e)) (q (w 0x58c23182068023 0x115402b867301ea 0x4402d803b0006 0x74c0708339011e) (w 0x344e98b7505be 0x2d4c22a8291000e 0x2ae441689fd106e 0xbd400786971056)))) (q (q (q (w 0x82003c0030016 0x364a2800301aa 0x20c4a24011800e 0x252200dc007002f) (w 0x2e44a9801b02fa 0xbd400789590022 0x253c45580030016 0x254a00ec007129a)) (q (w 0x58c3928339002a 0x252447984e5175a 0x256400582f50036 0x1c4a68003001e) (w 0x1e008801d01fa 0x389c013807f0229 0x10dc5a080770d1a 0x1c24029887c8023))) (q (q (w 0x43c45d88c3116e 0x3dc50e81a7068a 0x20dc5a987b501c2 0xc00582f50d2e) (w 0xc0078010802b 0x92443e4011800e 0x230c45b87090312 0xd140d9810f0586)) (q (w 0x287424081a70c26 0x4407080f7002a 0x206c41b8b530f6a 0x2c17a86971066) (w 0x1c21b8b410006 0x19d412b401589fa 0xdec71380091bce 0x1a34001801501fa)))))))) (q (q (q (q (w 0x1c21b8b4100ee 0x56001800f0352 0x6a450380831161 0x1a5c00a882b1452) (w 0xc00582f5001e 0x69c04680688037 0x223200ec0db00ea 0x7ea010caed0106)) (q (w 0x29c04780358636 0x379c33c801d0042 0xdec71381150012 0x115400a801b01fa) (w 0x20b450488370e7e 0xc00582f50d2e 0x10dc5a080770d1a 0x8c0184015800e))) (q (q (w 0x2cc4254802500d2 0xb400481151186 0x9c00884db1112 0xbd434b882d1c4e) (w 0x2d0403b868d0016 0xc0448007086e 0x2a2a008c01508aa 0x3840278a1d1112)) (q (w 0x2d4c22a80890022 0x2c17a8697106e 0x22fa008c0150006 0x2445b8537055e) (w 0x2a6c45a8445003e 0xbd47138027097a 0x1c34680030016 0x6e0088015086e)))) (q (w 0xabc7508725117d 0x43c29a88b70012 0x28740d387c5068a 0x6c07080f7009e) (w 0xbd434b883716a6 0x10dc5a080030016 0x6e0088015000e 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,589389166230694606219403856973695744811039),(1,983093),(2,5829743150972931858485),(3,1035946124009865269),(4,14631420108),(5,434216),(6,968373983764725813),(7,17114521721),(8,64986478130766066242478133),(9,16175079583),(10,7932919664008403279925),(11,100062068129845),(12,77077913371533560996610089),(13,64986478130767715509919797),(14,539804122674907716312217206825),(15,1031448024693031127),(19,127008492937366),(20,118206560542773),(21,309063388067793831361749934760437430991754424201101356),(23,1835104),(25,117656066457686),(26,93091900251238676331569181),(34,140203706294431),(37,117656200806486),(42,1013432526134952140),(47,52),(49,1008875593884500054),(52,648593671881523241),(53,5839069237),(55,104465886863506),(57,118209782317203),(59,1220742),(69,123709420920918),(71,1026889992394014806),(72,1080933187922559062),(75,16376406173),(76,1013410529593393224),(77,1139528361791397984),(78,139102583201864),(83,702630819223224348),(89,1040457422702567571),(90,1013376444128624694),(102,557137699674391536141433643068),(119,93694961005834405560000519),(120,93095183987895063867220021),(133,118209782366367),(135,15369691269),(174,123709689569425),(185,14161658060),(186,74357424376948135702872105),(189,1153061708514468063),(190,16175079639),(191,140203840512183),(207,123709822853201),(209,604184865318429929678664278057),(211,9798992004),(216,1148541615004549206),(236,309071608233917839066560810585508399901809738808180740),(241,131949516365865),(247,125907839983764),(267,1080990919061856388),(288,77380661375804778315612350),(290,140752589668509),(292,20106723629176317131498320186482860038),(295,1032479775865302696976280100905),(315,104465886789778),(335,140753663434974),(338,1085494519158989007),(343,4612231016111485132841),(347,93091900048576693099929641),(367,11437445230550093045801),(422,125909182554260),(445,1108005919286091926),(546,1108009218089869462),(552,14362288225),(599,990907379360178324),(666,15101173893),(667,16175079629),(898,93092785803076889464971293),(927,3547445),(965,210015244607582),(967,113260906135695),(981,208915598762076),(983,1144032512986611838),(986,67),(987,8302025738899525197974),(994,1040455223410835663),(1027,990907380433846404),(1036,14765072517),(1037,3481969),(1132,125352446599209),(1148,11437553313092724973609),(1155,1144037465621373086),(1176,14429905031),(1208,38388007003766291043885087),(1216,15101100189),(1217,93696437038111870624899103),(1284,3416445),(1295,93694961032856553415680031),(1300,3383679),(1322,140202833838239),(1325,118209782268051),(1328,123709890871368),(1330,1108009217821393055),(1357,314474553374930038865850195999),(1369,138546787590231),(1434,14899929271),(1440,127008023134343),(1449,3547447),(1466,93695551301644764466978838),(1520,9371954918371362455710),(1527,118210789040275),(1573,1228933),(1592,126451958226985),(1627,1657386792460812368),(1774,1499283),(1779,134154513129620),(1811,1108003719927685270),(1822,93091900341310668878880788),(1872,140752589643991),(1885,15033376855),(1900,125908712800453)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2570404 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x23c29b82af13d1 0x9c222801f0012 0xc00784550016 0x7e21b87c50d1a) (w 0xabc75087250121 0x43c29a808f0012 0x18c3e2801f0f5e 0x115400580110036)) (q (w 0x10dc0038003001e 0xd44d54011802a 0x224433a8679136e 0x454004801d1bce) (w 0x3f41bd8a651c4e 0x2d0403b80150022 0x1a5c41b873f086e 0x1a34001800b05ea))) (q (q (w 0x360068011800e 0x85a00ac011002d 0x1dc087834d00aa 0x93c5a087c51296) (w 0xbd434b882d086e 0x3400380030016 0x2524008817d12a6 0x462003c011002a)) (q (w 0x2f8403b88071032 0x2cd44988e27120e 0x13f40818691086e 0xbc0038003001e) (w 0x42c1518276801b 0x1e4051400f86a6 0xe94140878f0012 0x2fbc0ba807314b6)))) (q (q (q (w 0x24c403481a702ba 0x342228c4b0236 0x1c08186910016 0x1e0038103001e) (w 0x69c0d180b31db1 0x1594014810f0cf2 0x78c46c82a50a3e 0x2c001800718e2)) (q (w 0x260018451000f 0xcc04d8ab30005 0x3600180070012 0x4c25e8a9b1165) (w 0x2c17a8725053e 0x22ca007c0070006 0x407083390f6e 0xac0b98b7505be))) (q (q (w 0x7bc4c084ad095e 0xc3c18d899b111e 0x3c4d180cd049e 0x20ac41688f90d56) (w 0xbc15b829116a6 0x1cfc078899f0012 0x2c17a8697106e 0x600389850006)) (q (w 0x29c0f781b10489 0x334127831b1336 0x44d4804b0e22 0x1cfc41680f1130a) (w 0x2c17a8697106e 0x1c004802f0006 0x3e00988b08003 0x2401784771322))))) (q (q (q (q (w 0x1a5c41b8b531306 0xc000800b05ea 0x262433c80968023 0x30c0ec4013911a) (w 0x1ed471e82490182 0xbd4077873f1056 0x2d4c00582910006 0x11dc0094015906e)) (q (w 0xbd4416824f002a 0x4e017800b0006 0x1e2c65b8491033d 0x282400880130f56) (w 0x206c4158a29105a 0x2c17a86971066 0x4004802f0006 0xa7c0bd89968023))) (q (q (w 0x2009c9910e4a 0x4c001800d08ee 0x340088009005e 0x5606981ee8027) (w 0x541a687051119 0x1c444c4898b0482 0x2dd423b8003132e 0x2d4c50f80ed0672)) (q (w 0x4400088370e7e 0x20b4009824f0c26 0xbc00582f50d2e 0x4e00680030012) (w 0x1c4453083ff0a29 0x265c52a84eb008a 0x400984771162 0xc004802f0022)))) (q (q (q (w 0x1ac4a24001801a 0x60008007128e 0xc0038451005d 0x3600380010116) (w 0xa008c0031d76 0x4e00880010132 0x3774002835300dd 0x4c309817f132e)) (q (w 0x44001800d0002 0x6006800308ee 0x42c680070139 0x2612002c00b0006) (w 0xc000858d000e 0x25c4007400d8016 0x78c6388019132e 0x42c68005132a))) (q (q (w 0xbc006800b0006 0x446c80070012 0xbc05a800b0006 0x42c4858d0012) (w 0x2f800b0006 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3786,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1039 u92 92),(R u101 Z1988 101),Z2841⟩,⟨⟨(R Z298 u69 69),Z3942,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u96 Z1222 96),(R u101 Z2304 101),(R u121 Z3027 121)⟩,⟨⟨(R u76 Z547 76),Z4014,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u85 Z1481 85),(R u44 Z2440 44),Z3291⟩,⟨⟨Z883,Z4101,Z883,Z883⟩,(R u101 (R u65 Z1692 65) 101),Z2661,Z3522⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1080 21),Z2051,Z2887⟩,⟨⟨Z402,Z3960,Z402,Z402⟩,(R u121 Z1274 121),Z2358,(R (R Z3101 u92 92) u108 108)⟩,⟨⟨Z619,Z4032,Z619,Z619⟩,(R u96 Z1529 96),Z2537,(R u96 Z3308 96)⟩,⟨⟨Z929,Z4128,Z929,Z929⟩,Z1782,Z2691,Z3578⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1133 21),(R u106 Z2148 106),(R u57 Z2925 57)⟩,⟨⟨Z465,Z3978,Z465,Z465⟩,(R Z1337 u92 92),Z2388,Z3155⟩,⟨⟨Z703,Z4051,Z703,Z703⟩,Z1570,Z2592,Z3341⟩,⟨⟨Z968,Z4144,Z968,Z968⟩,(R u101 Z1891 101),Z2764,Z3661⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3900,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1171 85),Z2211,(R u121 Z2941 121)⟩,⟨⟨Z512,Z3998,Z512,Z512⟩,Z1387,Z2413,Z3210⟩,⟨⟨(R Z774 u80 80),Z4084,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1605,Z2645,Z3467⟩,⟨⟨Z1000,Z4160,Z1000,Z1000⟩,(R u101 Z1933 101),Z2803,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3792,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1998 101),Z2851⟩,⟨⟨Z309,Z3947,Z309,Z309⟩,Z1227,(R u101 Z2316 101),(R u121 Z3037 121)⟩,⟨⟨Z556,Z4018,Z556,Z556⟩,(R u85 Z1490 85),Z2464,Z3296⟩,⟨⟨Z898,(R Z4106 u100 100),Z898,Z898⟩,Z1712,Z2665,Z3540⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1103 85),(R Z2058 u100 100),Z2897⟩,⟨⟨Z406,Z3964,Z406,Z406⟩,Z1288,(R u106 Z2366 106),Z3105⟩,⟨⟨Z650,Z4037,Z650,Z650⟩,(R u96 Z1538 96),(R Z2563 u58 58),Z3317⟩,⟨⟨Z933,Z4132,Z933,Z933⟩,Z1810,(R Z2698 u100 100),Z3596⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1143 21),(R (R u106 Z2164 106) u108 108),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z3982,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,Z1341,Z2394,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z719 u80 80),Z4056,(R Z719 u80 80),(R Z719 u80 80)⟩,(R Z1577 u32 32),(R Z2615 u59 59),Z3394⟩,⟨⟨Z972,Z4148,Z972,Z972⟩,(R u101 Z1896 101),Z2770,Z3670⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3905,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1189,(R Z2218 u108 108),(R u121 Z2945 121)⟩,⟨⟨Z529,Z4002,Z529,Z529⟩,(R Z1391 u92 92),Z2417,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z786,Z4088,Z786,Z786⟩,(R u96 Z1647 96),Z2649,Z3491⟩,⟨⟨Z1013,Z4164,Z1013,Z1013⟩,(R u101 Z1938 101),Z2812,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1066 85),Z2017,Z2858⟩,⟨⟨Z344,Z3952,Z344,Z344⟩,(R u57 Z1239 57),Z2329,(R u121 Z3041 121)⟩,⟨⟨(R u76 Z593 76),Z4024,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1506,(R (R Z2483 u80 80) u108 108),(R u96 Z3300 96)⟩,⟨⟨Z906,(R Z4110 u100 100),Z906,Z906⟩,(R u106 Z1755 106),Z2675,Z3566⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1108 85),(R u57 Z2080 57),Z2906⟩,⟨⟨(R u65 Z437 65),(R Z3969 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1312 u58 58),Z2370,(R u57 Z3117 57)⟩,⟨⟨(R Z670 u69 69),Z4042,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u96 Z1542 96),Z2579,Z3323⟩,⟨⟨Z943,Z4136,Z943,Z943⟩,Z1819,(R u37 (R u21 Z2716 21) 37),Z3635⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,(R u85 Z1157 85),(R u106 Z2168 106),(R u121 Z2933 121)⟩,⟨⟨(R u76 Z497 76),Z3986,(R u76 Z497 76),(R u76 Z497 76)⟩,(R Z1365 u59 59),Z2400,Z3200⟩,⟨⟨Z735,Z4060,Z735,Z735⟩,(R u96 Z1584 96),(R Z2619 u59 59),Z3451⟩,⟨⟨Z983,Z4152,Z983,Z983⟩,Z1905,Z2791,Z3716⟩⟩,⟨⟨⟨Z262,Z3910,Z262,Z262⟩,Z1201,Z2222,(R u121 Z2976 121)⟩,⟨⟨(R Z534 u12 12),Z4006,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1398,Z2425,(R Z3237 u59 59)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4093,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u96 (R Z1656 u80 80) 96),Z2653,Z3508⟩,⟨Z1021,Z1958,Z2823,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3828,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2030,(R Z2881 u64 64)⟩,⟨⟨Z378,Z3956,Z378,Z378⟩,(R u57 Z1251 57),Z2345,Z3083⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4028,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,Z1518,Z2488,Z3304⟩,⟨⟨Z923,Z4124,Z923,Z923⟩,Z1765,Z2682,Z3572⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1128,(R u121 (R u106 Z2096 106) 121),Z2910⟩,⟨⟨(R u65 Z446 65),Z3974,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1331,(R u106 Z2374 106),(R u121 Z3137 121)⟩,⟨⟨Z678,Z4046,Z678,Z678⟩,Z1553,Z2588,Z3331⟩,⟨⟨Z954,Z4140,Z954,Z954⟩,Z1841,(R u101 (R u85 Z2742 85) 101),Z3654⟩⟩,⟨⟨⟨Z157,Z3896,Z157,Z157⟩,(R u85 Z1167 85),(R u44 Z2175 44),(R u121 Z2937 121)⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z3992,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,Z1379,Z2406,Z3206⟩,⟨⟨Z768,Z4064,Z768,Z768⟩,(R u96 Z1588 96),Z2641,Z3460⟩,⟨⟨Z989,Z4156,Z989,Z989⟩,(R u37 Z1911 37),Z2795,Z3722⟩⟩,⟨⟨⟨Z289,Z3916,Z289,Z289⟩,(R u96 Z1216 96),(R u44 Z2240 44),(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u76 Z543 76),Z4010,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u21 Z1449 21),Z2432,Z3260⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4097,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u37 (R u1 Z1666 1) 37),Z2657,Z3515⟩,⟨Z1031,Z1983,Z2837,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3787,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1040 u92 92),(R u101 Z1995 101),Z2842⟩,⟨⟨Z300,Z3943,Z300,Z300⟩,(R u96 Z1223 96),(R u101 Z2310 101),(R u121 Z3028 121)⟩,⟨⟨(R u76 Z548 76),Z4015,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u85 Z1482 85),(R u44 Z2446 44),Z3292⟩,⟨⟨Z894,Z4102,Z894,Z894⟩,(R u101 (R u65 Z1698 65) 101),Z2662,Z3524⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3835,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1081 21),Z2052,Z2888⟩,⟨⟨(R Z403 u80 80),Z3961,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u121 Z1277 121),Z2359,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨Z621,Z4033,Z621,Z621⟩,(R u96 Z1530 96),Z2541,(R u96 Z3309 96)⟩,⟨⟨Z930,Z4129,Z930,Z930⟩,Z1785,(R Z2694 u100 100),Z3579⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3876,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1140 21),(R u106 Z2152 106),(R u57 Z2926 57)⟩,⟨⟨Z476,Z3979,Z476,Z476⟩,(R Z1338 u92 92),Z2389,Z3158⟩,⟨⟨Z705,Z4052,Z705,Z705⟩,Z1571,Z2593,Z3349⟩,⟨⟨Z969,Z4145,Z969,Z969⟩,(R u101 Z1892 101),Z2766,Z3663⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3901,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1180,Z2213,(R u121 Z2942 121)⟩,⟨⟨Z524,Z3999,Z524,Z524⟩,(R Z1388 u92 92),Z2414,Z3211⟩,⟨⟨(R Z775 u80 80),Z4085,(R Z775 u80 80),(R Z775 u80 80)⟩,(R u96 Z1634 96),Z2646,Z3470⟩,⟨⟨Z1007,Z4161,Z1007,Z1007⟩,(R u101 Z1934 101),Z2804,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3810,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1060 85),(R u101 Z1999 101),Z2852⟩,⟨⟨Z332,Z3948,Z332,Z332⟩,(R u96 Z1228 96),(R u101 Z2317 101),(R u121 Z3038 121)⟩,⟨⟨Z557,Z4020,Z557,Z557⟩,(R u85 Z1493 85),Z2469,(R u96 Z3297 96)⟩,⟨⟨Z899,(R Z4107 u100 100),Z899,Z899⟩,Z1724,Z2666,Z3545⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1104 85),(R Z2060 u100 100),Z2901⟩,⟨⟨(R u1 Z408 1),Z3965,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1293,(R u106 Z2367 106),(R u57 Z3106 57)⟩,⟨⟨(R Z666 u69 69),(R Z4038 u100 100),(R Z666 u69 69),(R Z666 u69 69)⟩,(R u96 Z1539 96),(R Z2565 u58 58),Z3318⟩,⟨⟨Z934,Z4133,Z934,Z934⟩,Z1811,(R Z2699 u100 100),Z3610⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1144 21),(R (R u106 Z2165 106) u108 108),(R u121 Z2930 121)⟩,⟨⟨(R u106 Z492 106),Z3983,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1346,Z2395,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z720 u80 80),Z4057,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u96 Z1580 96),(R Z2616 u59 59),Z3399⟩,⟨⟨Z980,Z4149,Z980,Z980⟩,(R u101 Z1898 101),Z2771,Z3675⟩⟩,⟨⟨⟨Z247,(R Z3906 u100 100),Z247,Z247⟩,Z1192,(R Z2219 u108 108),(R u121 Z2973 121)⟩,⟨⟨Z530,Z4003,Z530,Z530⟩,(R Z1392 u92 92),Z2418,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z792,Z4089,Z792,Z792⟩,(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2650,Z3495⟩,⟨⟨Z1014,Z4165,Z1014,Z1014⟩,(R u101 Z1939 101),Z2813,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1068 85),Z2025,Z2859⟩,⟨⟨(R Z348 u69 69),Z3953,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u57 Z1242 57),Z2332,Z3052⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4025,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,Z1507,(R (R Z2484 u80 80) u108 108),Z3301⟩,⟨⟨Z920,(R Z4111 u100 100),Z920,Z920⟩,(R u106 Z1756 106),Z2677,Z3568⟩⟩,⟨⟨⟨Z88,Z3862,Z88,Z88⟩,(R u85 Z1109 85),(R u57 Z2083 57),Z2907⟩,⟨⟨(R u65 Z440 65),Z3971,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1313 u58 58),Z2371,(R u57 Z3118 57)⟩,⟨⟨Z671,Z4043,Z671,Z671⟩,Z1544,Z2580,Z3325⟩,⟨⟨Z944,Z4137,Z944,Z944⟩,(R u44 Z1820 44),(R u37 (R u21 Z2719 21) 37),Z3639⟩⟩,⟨⟨⟨Z147,Z3884,Z147,Z147⟩,(R u85 Z1158 85),(R (R u106 Z2169 106) u108 108),(R u121 Z2934 121)⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z3989,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,(R Z1366 u59 59),Z2401,Z3203⟩,⟨⟨Z747,Z4061,Z747,Z747⟩,(R u96 Z1585 96),Z2627,Z3454⟩,⟨⟨Z984,Z4153,Z984,Z984⟩,(R u37 Z1907 37),Z2792,Z3718⟩⟩,⟨⟨⟨Z285,Z3913,Z285,Z285⟩,(R Z1206 u32 32),(R u44 Z2228 44),(R u121 Z2977 121)⟩,⟨⟨(R u76 Z539 76),Z4007,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1403,Z2426,Z3252⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4094,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2654,Z3509⟩,⟨Z1022,(R u37 Z1960 37),Z2824,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3829,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1076,Z2031,Z2882⟩,⟨⟨Z379,Z3957,Z379,Z379⟩,(R u121 Z1265 121),Z2349,Z3089⟩,⟨⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),Z4029,(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108)⟩,Z1519,(R u57 Z2490 57),(R u96 Z3305 96)⟩,⟨⟨Z924,Z4125,Z924,Z924⟩,Z1771,Z2684,Z3574⟩⟩,⟨⟨⟨Z113,Z3868,Z113,Z113⟩,Z1129,(R u121 (R u106 Z2100 106) 121),Z2911⟩,⟨⟨(R u65 Z447 65),Z3975,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1332,Z2379,(R u121 Z3138 121)⟩,⟨⟨Z694,Z4047,Z694,Z694⟩,Z1565,Z2589,Z3333⟩,⟨⟨Z956,Z4141,Z956,Z956⟩,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2745 85) 101),Z3656⟩⟩,⟨⟨⟨Z160,Z3897,Z160,Z160⟩,(R u85 Z1168 85),Z2183,(R u121 Z2938 121)⟩,⟨⟨(R u106 Z503 106),(R Z3993 u100 100),(R u106 Z503 106),(R u106 Z503 106)⟩,Z1384,Z2409,Z3207⟩,⟨⟨Z769,(R Z4079 u100 100),Z769,Z769⟩,(R u96 Z1589 96),Z2642,Z3463⟩,⟨⟨Z990,Z4157,Z990,Z990⟩,(R u37 Z1913 37),Z2796,Z3724⟩⟩,⟨⟨⟨Z290,Z3917,Z290,Z290⟩,(R u96 Z1217 96),Z2276,(R u121 Z2981 121)⟩,⟨⟨(R u76 Z544 76),Z4011,(R u76 Z544 76),(R u76 Z544 76)⟩,Z1470,Z2434,Z3261⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4098,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u37 (R u1 Z1672 1) 37),Z2658,Z3517⟩,⟨Z1034,(R u101 Z1985 101),Z2838,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1041 u92 92),(R u101 Z1996 101),Z2849⟩,⟨⟨Z305,Z3944,Z305,Z305⟩,(R u96 Z1225 96),(R u101 Z2311 101),(R u121 Z3029 121)⟩,⟨⟨Z551,Z4016,Z551,Z551⟩,(R u85 Z1487 85),(R Z2459 u64 64),Z3293⟩,⟨⟨Z896,(R Z4104 u100 100),Z896,Z896⟩,(R u101 (R u65 Z1703 65) 101),Z2663,Z3525⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3839,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1083 21),Z2053,Z2892⟩,⟨⟨(R Z404 u80 80),Z3962,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u121 Z1280 121),(R u106 Z2361 106),(R (R Z3103 u92 92) u108 108)⟩,⟨⟨Z622,Z4034,Z622,Z622⟩,Z1533,Z2560,(R u96 Z3310 96)⟩,⟨⟨Z931,Z4130,Z931,Z931⟩,Z1808,(R Z2696 u100 100),Z3591⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3877,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1141 21),(R u106 Z2160 106),(R u57 Z2927 57)⟩,⟨⟨(R u76 Z486 76),Z3980,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1339,Z2390,Z3178⟩,⟨⟨Z716,(R Z4053 u100 100),Z716,Z716⟩,Z1572,Z2594,Z3351⟩,⟨⟨Z970,Z4146,Z970,Z970⟩,(R u101 Z1894 101),Z2767,Z3665⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3902,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1182,Z2214,(R u121 Z2943 121)⟩,⟨⟨Z525,Z4000,Z525,Z525⟩,(R Z1389 u92 92),Z2415,Z3225⟩,⟨⟨Z779,Z4086,Z779,Z779⟩,(R u96 Z1636 96),Z2647,Z3488⟩,⟨⟨Z1011,Z4162,Z1011,Z1011⟩,(R u101 Z1936 101),Z2806,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1062 85),(R u101 Z2000 101),Z2855⟩,⟨⟨Z334,(R Z3949 u100 100),Z334,Z334⟩,Z1231,(R u101 Z2320 101),(R u121 Z3039 121)⟩,⟨⟨Z558,Z4021,Z558,Z558⟩,Z1496,Z2475,Z3298⟩,⟨⟨Z901,(R Z4108 u100 100),Z901,Z901⟩,Z1728,Z2667,Z3563⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1106 85),Z2064,Z2903⟩,⟨⟨Z429,Z3967,Z429,Z429⟩,(R Z1310 u58 58),(R u106 Z2368 106),(R u57 Z3111 57)⟩,⟨⟨(R Z668 u69 69),Z4040,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u96 Z1540 96),(R Z2567 u58 58),Z3321⟩,⟨⟨Z936,Z4134,Z936,Z936⟩,(R Z1813 u100 100),Z2700,Z3620⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1154,(R (R u106 Z2166 106) u108 108),(R u121 Z2931 121)⟩,⟨⟨(R u106 Z495 106),Z3984,(R u106 Z495 106),(R u106 Z495 106)⟩,(R Z1363 u59 59),Z2398,(R Z3183 u58 58)⟩,⟨⟨(R Z723 u80 80),Z4058,(R Z723 u80 80),(R Z723 u80 80)⟩,(R u96 Z1582 96),Z2617,Z3408⟩,⟨⟨Z981,Z4150,Z981,Z981⟩,(R u101 Z1901 101),Z2776,Z3684⟩⟩,⟨⟨⟨Z258,Z3908,Z258,Z258⟩,Z1194,(R Z2220 u108 108),(R u121 Z2974 121)⟩,⟨⟨Z531,Z4004,Z531,Z531⟩,Z1393,Z2420,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R (R Z798 u12 12) u32 32),Z4090,(R (R Z798 u12 12) u32 32),(R (R Z798 u12 12) u32 32)⟩,(R u96 (R Z1654 u92 92) 96),Z2651,Z3500⟩,⟨⟨Z1015,Z4166,Z1015,Z1015⟩,(R u101 Z1940 101),Z2814,Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3826,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1069 85),Z2028,Z2860⟩,⟨⟨(R Z352 u69 69),Z3954,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u57 Z1245 57),Z2339,(R u44 Z3072 44)⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z4026,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,Z1510,(R (R Z2486 u80 80) u108 108),Z3302⟩,⟨⟨Z921,(R Z4112 u100 100),Z921,Z921⟩,(R u106 Z1758 106),Z2678,Z3569⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3863,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1110 85),(R Z2086 u42 42),Z2908⟩,⟨⟨(R u65 Z441 65),Z3972,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1314 u58 58),(R u106 Z2372 106),(R u57 Z3124 57)⟩,⟨⟨Z675,Z4044,Z675,Z675⟩,Z1545,Z2583,Z3327⟩,⟨⟨Z945,Z4138,Z945,Z945⟩,Z1822,(R u37 (R u21 Z2720 21) 37),Z3652⟩⟩,⟨⟨⟨Z151,Z3885,Z151,Z151⟩,(R u85 Z1159 85),Z2170,(R u121 Z2935 121)⟩,⟨⟨(R u76 Z499 76),Z3990,(R u76 Z499 76),(R u76 Z499 76)⟩,(R Z1367 u59 59),Z2402,Z3204⟩,⟨⟨Z749,Z4062,Z749,Z749⟩,(R u96 Z1586 96),Z2630,Z3456⟩,⟨⟨Z985,Z4154,Z985,Z985⟩,(R u37 Z1908 37),Z2793,Z3719⟩⟩,⟨⟨⟨Z286,Z3914,Z286,Z286⟩,(R u96 Z1213 96),(R u44 Z2229 44),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u76 Z541 76),Z4008,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1409,Z2427,Z3258⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4095,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2655,Z3510⟩,⟨Z1027,(R u37 Z1970 37),Z2829,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1077 21),Z2045,(R Z2884 u64 64)⟩,⟨⟨(R Z400 u80 80),Z3958,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u121 Z1268 121),(R Z2351 u42 42),(R Z3099 u108 108)⟩,⟨⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z4030,(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108)⟩,Z1520,Z2511,(R u96 Z3306 96)⟩,⟨⟨Z925,Z4126,Z925,Z925⟩,Z1773,Z2686,Z3575⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1130 21),(R u121 Z2102 121),(R u57 Z2923 57)⟩,⟨⟨Z455,Z3976,Z455,Z455⟩,(R Z1335 u92 92),Z2382,(R u121 Z3143 121)⟩,⟨⟨Z695,Z4048,Z695,Z695⟩,Z1566,Z2590,Z3337⟩,⟨⟨Z959,Z4142,Z959,Z959⟩,(R u101 Z1889 101),(R u101 (R u85 Z2746 85) 101),Z3658⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3898,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1169 85),Z2188,(R u121 Z2939 121)⟩,⟨⟨(R u106 Z504 106),(R Z3994 u100 100),(R u106 Z504 106),(R u106 Z504 106)⟩,Z1385,Z2411,Z3208⟩,⟨⟨(R Z771 u80 80),(R Z4080 u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,Z1592,Z2643,Z3464⟩,⟨⟨Z991,Z4158,Z991,Z991⟩,Z1931,Z2797,Z3733⟩⟩,⟨⟨⟨Z291,Z3940,Z291,Z291⟩,(R u96 Z1219 96),(R u37 Z2278 37),(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u76 Z545 76),Z4012,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u85 Z1475 85),Z2435,Z3262⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4099,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u37 (R u1 Z1677 1) 37),Z2659,Z3519⟩,⟨(R Z1036 u92 92),(R u101 Z1986 101),Z2839,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3791,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1049 21),(R u101 Z1997 101),Z2850⟩,⟨⟨Z308,Z3945,Z308,Z308⟩,(R u96 Z1226 96),(R u101 Z2313 101),(R u121 Z3036 121)⟩,⟨⟨Z554,Z4017,Z554,Z554⟩,(R u85 Z1488 85),Z2463,(R u96 Z3294 96)⟩,⟨⟨Z897,(R Z4105 u100 100),Z897,Z897⟩,(R u101 (R u65 Z1704 65) 101),Z2664,Z3539⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3841,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1085 21),Z2057,Z2895⟩,⟨⟨(R Z405 u80 80),Z3963,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1282,(R u106 Z2362 106),(R (R Z3104 u92 92) u108 108)⟩,⟨⟨Z645,Z4036,Z645,Z645⟩,(R u96 Z1537 96),(R Z2562 u58 58),Z3311⟩,⟨⟨Z932,Z4131,Z932,Z932⟩,Z1809,(R Z2697 u100 100),Z3593⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1142 21),(R u106 Z2161 106),(R u57 Z2928 57)⟩,⟨⟨(R u76 Z488 76),Z3981,(R u76 Z488 76),(R u76 Z488 76)⟩,(R Z1340 u92 92),Z2392,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z718 u80 80),Z4055,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1573,Z2607,Z3392⟩,⟨⟨Z971,Z4147,Z971,Z971⟩,(R u101 Z1895 101),Z2768,Z3668⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3904,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1188,(R Z2217 u108 108),(R u121 Z2944 121)⟩,⟨⟨Z528,Z4001,Z528,Z528⟩,(R Z1390 u92 92),Z2416,Z3231⟩,⟨⟨Z781,Z4087,Z781,Z781⟩,(R u96 Z1641 96),Z2648,Z3489⟩,⟨⟨Z1012,Z4163,Z1012,Z1012⟩,(R u101 Z1937 101),Z2811,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3820,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1064 85),Z2011,Z2856⟩,⟨⟨Z336,Z3951,Z336,Z336⟩,Z1235,Z2325,(R u121 Z3040 121)⟩,⟨⟨Z564,(R Z4022 u100 100),Z564,Z564⟩,Z1500,(R Z2482 u108 108),(R u96 Z3299 96)⟩,⟨⟨Z903,(R Z4109 u100 100),Z903,Z903⟩,(R Z1734 u42 42),Z2674,Z3564⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1107 85),(R u57 Z2076 57),Z2904⟩,⟨⟨(R u65 Z434 65),Z3968,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1311 u58 58),Z2369,(R u57 Z3112 57)⟩,⟨⟨(R Z669 u69 69),Z4041,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u96 Z1541 96),Z2577,Z3322⟩,⟨⟨Z941,Z4135,Z941,Z941⟩,(R Z1814 u100 100),(R u37 (R u21 Z2710 21) 37),Z3632⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1156 85),(R (R u106 Z2167 106) u108 108),(R u121 Z2932 121)⟩,⟨⟨(R u76 Z496 76),Z3985,(R u76 Z496 76),(R u76 Z496 76)⟩,(R Z1364 u59 59),Z2399,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z724,Z4059,Z724,Z724⟩,(R u96 Z1583 96),(R Z2618 u59 59),Z3427⟩,⟨⟨Z982,Z4151,Z982,Z982⟩,(R u101 (R Z1904 u69 69) 101),Z2790,Z3701⟩⟩,⟨⟨⟨Z261,Z3909,Z261,Z261⟩,Z1195,(R Z2221 u108 108),(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨Z532,Z4005,Z532,Z532⟩,Z1396,Z2421,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z830,Z4092,Z830,Z830⟩,(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2652,Z3505⟩,⟨⟨Z1018,Z4167,Z1018,Z1018⟩,(R u101 Z1941 101),Z2815,Z3764⟩⟩⟩,⟨⟨⟨⟨Z35,Z3827,Z35,Z35⟩,(R u85 Z1073 85),Z2029,(R Z2880 u64 64)⟩,⟨⟨Z353,Z3955,Z353,Z353⟩,(R u57 Z1248 57),Z2343,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),Z4027,(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108)⟩,Z1517,(R (R Z2487 u80 80) u108 108),(R u96 Z3303 96)⟩,⟨⟨Z922,(R Z4113 u100 100),Z922,Z922⟩,(R Z1761 u100 100),Z2680,Z3570⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3864,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1111 85),(R u121 (R u106 Z2093 106) 121),Z2909⟩,⟨⟨(R u65 Z443 65),Z3973,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1319,(R u106 Z2373 106),(R u121 Z3132 121)⟩,⟨⟨Z677,Z4045,Z677,Z677⟩,Z1551,Z2586,Z3328⟩,⟨⟨Z946,Z4139,Z946,Z946⟩,(R u44 Z1833 44),(R u101 (R u85 Z2736 85) 101),Z3653⟩⟩,⟨⟨⟨Z153,Z3886,Z153,Z153⟩,(R u85 Z1166 85),(R u44 Z2171 44),(R u121 Z2936 121)⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z3991,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,Z1378,Z2404,Z3205⟩,⟨⟨Z750,Z4063,Z750,Z750⟩,(R u96 Z1587 96),Z2639,Z3458⟩,⟨⟨Z988,Z4155,Z988,Z988⟩,(R u37 Z1910 37),Z2794,Z3721⟩⟩,⟨⟨⟨Z288,Z3915,Z288,Z288⟩,Z1215,(R u44 Z2231 44),(R u121 Z2979 121)⟩,⟨⟨(R u76 Z542 76),Z4009,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1447,Z2430,Z3259⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4096,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1659,Z2656,Z3512⟩,⟨Z1028,(R u37 Z1972 37),Z2830,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3832,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1078 21),Z2046,(R Z2885 u64 64)⟩,⟨⟨(R Z401 u80 80),Z3959,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u121 Z1271 121),(R u106 Z2356 106),(R Z3100 u92 92)⟩,⟨⟨Z618,Z4031,Z618,Z618⟩,(R u96 Z1527 96),(R u121 Z2516 121),Z3307⟩,⟨⟨Z927,Z4127,Z927,Z927⟩,Z1775,Z2688,Z3577⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1131 21),(R u121 Z2106 121),(R u57 Z2924 57)⟩,⟨⟨Z459,Z3977,Z459,Z459⟩,(R Z1336 u92 92),Z2385,(R u121 Z3144 121)⟩,⟨⟨Z697,Z4049,Z697,Z697⟩,Z1569,Z2591,Z3339⟩,⟨⟨Z967,Z4143,Z967,Z967⟩,(R u101 Z1890 101),Z2753,Z3660⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3899,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1170 85),(R Z2196 u59 59),(R u121 Z2940 121)⟩,⟨⟨(R u106 Z505 106),Z3997,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1386,Z2412,Z3209⟩,⟨⟨(R Z772 u80 80),Z4083,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1597,Z2644,Z3465⟩,⟨⟨Z994,Z4159,Z994,Z994⟩,(R u101 Z1932 101),Z2802,Z3737⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3941,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1221,Z2299,(R u121 Z3026 121)⟩,⟨⟨(R u76 Z546 76),Z4013,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u85 Z1478 85),(R u44 Z2436 44),Z3263⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4100,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u37 (R u1 Z1678 1) 37),Z2660,Z3521⟩,⟨(R Z1037 u92 92),(R u101 Z1987 101),Z2840,Z3784⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
