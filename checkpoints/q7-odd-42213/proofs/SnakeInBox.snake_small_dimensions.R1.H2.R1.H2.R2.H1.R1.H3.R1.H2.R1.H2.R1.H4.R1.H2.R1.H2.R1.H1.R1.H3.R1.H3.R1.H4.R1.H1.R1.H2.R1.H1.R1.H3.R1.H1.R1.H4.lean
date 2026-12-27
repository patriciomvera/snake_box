import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2739443 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260747) (lf 57349) (lf 57349)) (node (lf 128104984289447) (lf 15772467302) (lf 128104984289447) (lf 128104984289447)) (lf 6241755149) (lf 136904835899561)) (node (node (lf 7379382255801213173892) (lf 3539325) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288702993) (lf 5839151123) (lf 62129856946257)) (node (node (lf 1761439) (lf 10603487262) (lf 1761439) (lf 1761439)) (lf 68723570860085) (lf 139103322218653) (lf 2097401)) (node (node (lf 6509830169) (lf 125356405981236) (lf 6509830169) (lf 6509830169)) (lf 8412634141899923931268) (lf 107598678076773038304280644) (lf 1157563659344281824))) (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (node (lf 1532077) (lf 139654620758136) (lf 1532077) (lf 1532077)) (lf 5302181903) (lf 1941739)) (node (node (lf 44533509398543) (lf 13087408144) (lf 44533509398543) (lf 44533509398543)) (lf 1080961229026328720) (lf 52232775721031) (lf 141303419347177)) (node (node (lf 837756402579759250) (lf 11274616867) (lf 837756402579759250) (lf 837756402579759250)) (lf 851282596235411612) (lf 52232641437727) (lf 68726792364093)) (node (node (lf 319523) (lf 15435874371) (lf 319523) (lf 319523)) (lf 118211393151111) (lf 1892455) (lf 3375385))) (node (node (node (lf 2617319431) (lf 3506535) (lf 2617319431) (lf 2617319431)) (lf 90673421238059478307602444) (lf 62127843434569) (lf 139104396091597)) (node (node (lf 1220629) (lf 98966247473176) (lf 1220629) (lf 1220629)) (lf 103915996881045) (lf 66526963769417) (lf 974947)) (node (node (lf 121508719730829) (lf 15435874339) (lf 121508719730829) (lf 121508719730829)) (lf 140200551768223) (lf 8265145767599913156766) (lf 1139548160517701820)) (node (node (lf 125906229469349) (lf 126457259802696) (lf 125906229469349) (lf 125906229469349)) (lf 99135754527527676485861384) (lf 57731273498697) (lf 3244331))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 40134926082057) (lf 40134926082057)) (lf 7449468967) (lf 123709085556937) (lf 110620845065368920025317422)) (node (node (lf 12147990677) (lf 10940022812) (lf 12147990677) (lf 12147990677)) (lf 991257) (lf 68725987057741) (lf 8389599349)) (node (node (lf 1318945) (lf 13087604776) (lf 1318945) (lf 1318945)) (lf 1630403) (lf 141302345474257) (lf 1153061709118423230)) (node (node (lf 11342766215) (lf 125359358771296) (lf 11342766215) (lf 11342766215)) (lf 1679555) (lf 62129453998121) (lf 3473729)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211601) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128104984289417) (lf 139653412798566) (lf 128104984289417) (lf 128104984289417)) (lf 15906513101) (lf 132506789159081)) (node (node (lf 95117487743109) (lf 3441023) (lf 95117487743109) (lf 95117487743109)) (lf 7583703081) (lf 14698602707) (lf 62129856716849)) (node (node (lf 10330573015638421438472) (lf 10603749406) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 8389107757) (lf 9298167940976811278492) (lf 8523849851)) (node (node (lf 88521357598865) (lf 131953475846196) (lf 88521357598865) (lf 88521357598865)) (lf 56630687899719) (lf 107598678076771388835266596) (lf 3252619))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (lf 1925295) (lf 14027448519) (lf 1941613)) (node (node (lf 6493974569610265067656) (lf 125353990062096) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1482931) (lf 12618104422856315822162) (lf 141303419314353)) (node (node (lf 51129237069845) (lf 548899) (lf 51129237069845) (lf 51129237069845)) (lf 4228341791) (lf 140202833862875) (lf 14020088513050138345532)) (node (node (lf 1368227) (lf 1925315) (lf 1368227) (lf 1368227)) (lf 8486430125394151096454) (lf 108203214782563847118569510) (lf 3391773))) (node (node (node (lf 11208302727) (lf 3309933) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 62128917192781) (lf 139104127590573)) (node (node (lf 10268876947) (lf 117657945423896) (lf 10268876947) (lf 10268876947)) (lf 846776247694688404) (lf 6376104027) (lf 1007699)) (node (node (lf 8117414157133615890572) (lf 1335403) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 516145) (lf 9371950412022486253726) (lf 14093884496544902529118)) (node (node (lf 125905692565637) (lf 136352864600136) (lf 125905692565637) (lf 125905692565637)) (lf 114912455614601) (lf 62129454243881) (lf 3211569))) (node (node (node (lf 92919001325703) (lf 3449251) (lf 92919001325703) (lf 92919001325703)) (lf 11879702671) (lf 132506252353737) (lf 132507192058031)) (node (node (lf 1253523) (lf 13087506460) (lf 1253523) (lf 1253523)) (lf 4228341811) (lf 12839366271999406604316) (lf 8389566517)) (node (node (lf 2214846489) (lf 125355600674856) (lf 2214846489) (lf 2214846489)) (lf 55530505183301) (lf 1153045214564942032) (lf 141304359002353)) (node (node (lf 15503581351) (lf 131956428636256) (lf 15503581351) (lf 15503581351)) (lf 1794255) (lf 128108608659657) (lf 3178821)))) (node (node (node (node (lf 1597573) (lf 3473751) (lf 1597573) (lf 1597573)) (node (lf 1044928033423917192) (lf 16644923512) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 13758931085) (lf 8855486620552901755048)) (node (node (lf 1171471) (lf 83572547584016) (lf 1171471) (lf 1171471)) (lf 97318524493969) (lf 14161584277) (lf 13577312605488242360368)) (node (node (lf 17044376608787) (lf 123155906297886) (lf 17044376608787) (lf 17044376608787)) (lf 68723570745373) (lf 53332690001999) (lf 8523833403)) (node (node (lf 123705863938201) (lf 13422362691) (lf 123705863938201) (lf 123705863938201)) (lf 56630687883271) (lf 130307766132901) (lf 3416479))) (node (node (node (lf 10000375941) (lf 3424613) (lf 10000375941) (lf 10000375941)) (lf 1417261) (lf 16040714439) (lf 68727060930637)) (node (node (lf 7674638256168252850312) (lf 136349106503696) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1466515) (lf 14967038151) (lf 8892402629997261095088)) (node (node (lf 85837127663781805736230924) (lf 13422362659) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 8523341855) (lf 123710025162911) (lf 141304224768189)) (node (node (lf 55528357437477) (lf 16644595832) (lf 55528357437477) (lf 55528357437477)) (lf 44535120453701) (lf 1071984270166999238) (lf 3522847))) (node (node (node (lf 1368199) (lf 3408241) (lf 1368199) (lf 1368199)) (lf 15906349229) (lf 62128917192721) (lf 1957999)) (node (node (lf 86321931657349) (lf 10201423896) (lf 86321931657349) (lf 86321931657349)) (lf 434217) (lf 16846135515) (lf 111830139851395718072385586)) (node (node (lf 10551960982613844549646) (lf 16643981347) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 4094042145) (lf 12986944728738600517664) (lf 14093884494345342271550)) (node (node (lf 8412526037914533249156) (lf 125358687682646) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1044949476249747652) (lf 66528037642341) (lf 3473717))) (node (node (node (lf 110510650499205) (lf 3187075) (lf 110510650499205) (lf 110510650499205)) (lf 16040452263) (lf 8855446076609906966728) (lf 140203773452495)) (node (node (lf 14429708441) (lf 125354795368476) (lf 14429708441) (lf 14429708441)) (lf 12685107379) (lf 123709890977949) (lf 8121147479)) (node (node (lf 18143888220177) (lf 136350717116456) (lf 18143888220177) (lf 18143888220177)) (lf 13758963909) (lf 1153045214564843680) (lf 141304358904033)) (node (node (lf 26940786663461) (lf 126459138850916) (lf 26940786663461) (lf 26940786663461)) (lf 1053962173398220994) (lf 132506789404841) (lf 3375433)))) (node (node (node (node (lf 1335443) (lf 3277149) (lf 1335443) (lf 1335443)) (node (lf 483363) (lf 136355548954736) (lf 483363) (lf 483363)) (lf 1695823) (lf 893035)) (node (node (lf 9961593105863934074886) (lf 10939924496) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 132503030833321) (lf 120960373522580) (lf 132507192107217)) (node (node (lf 10404369013426366930962) (lf 131951999451166) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 103915996946589) (lf 69825498701855) (lf 17114816731)) (node (node (lf 1008894837821505688) (lf 15033172035) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 127008023060679) (lf 1062977070778040484) (lf 3326223))) (node (node (node (lf 13221666949) (lf 3359079) (lf 13221666949) (lf 13221666949)) (lf 4094009381) (lf 16040714383) (lf 110016382146554406048989228)) (node (node (lf 10403094675) (lf 86871619387416) (lf 10403094675) (lf 10403094675)) (lf 3557072917) (lf 53332287348761) (lf 1007733)) (node (node (lf 103914654638229) (lf 15033172003) (lf 103914654638229) (lf 103914654638229)) (lf 140200551866527) (lf 140202699612375) (lf 139104127525053)) (node (node (lf 99517413531813) (lf 17047249022) (lf 99517413531813) (lf 99517413531813)) (lf 48933703852041) (lf 1071983720075411622) (lf 3326247))) (node (node (node (lf 40133852209159) (lf 3506545) (lf 40133852209159) (lf 40133852209159)) (lf 4228259887) (lf 114912858284177) (lf 69826572574799)) (node (node (lf 10268876933) (lf 138548666662936) (lf 10268876933) (lf 10268876933)) (lf 8120606761) (lf 1810525) (lf 1859795)) (node (node (lf 12819095695) (lf 17046683683) (lf 12819095695) (lf 12819095695)) (lf 581699) (lf 141302345490653) (lf 141304358887615)) (node (node (lf 10846892702916925472774) (lf 131955757547606) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1044949476249747592) (lf 66527500738601) (lf 3350935))) (node (node (node (lf 92919001391241) (lf 3416479) (lf 92919001391241) (lf 92919001391241)) (lf 62125695688745) (lf 8855446076609906933904) (lf 8855513644349823500462)) (node (node (lf 1302675) (lf 131951865233436) (lf 1302675) (lf 1302675)) (lf 9224227824150620029082) (lf 16980386013) (lf 2039929)) (node (node (lf 53328528777233) (lf 13087703092) (lf 53328528777233) (lf 53328528777233)) (lf 125907571875973) (lf 15504023779) (lf 141303956250849)) (node (node (lf 89464347790445215167578120) (lf 136354743648356) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 7315529805) (lf 136905372803301) (lf 3490121))))) (node (node (node (node (node (lf 286725) (lf 3293515) (lf 286725) (lf 286725)) (node (lf 97318121808009) (lf 131956831289446) (lf 97318121808009) (lf 97318121808009)) (lf 7315496973) (lf 128108474212521)) (node (node (lf 7379454317793297612932) (lf 3359103) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 7583703085) (lf 1761491) (lf 62129856946225)) (node (node (lf 1761415) (lf 10940039198) (lf 1761415) (lf 1761415)) (lf 68723570860061) (lf 16980353229) (lf 2040040)) (node (node (lf 6509830161) (lf 126455917625396) (lf 6509830161) (lf 6509830161)) (lf 1630279) (lf 107598678076773038304280612) (lf 3162371))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1409392645) (lf 1409392645)) (node (lf 1925293) (lf 139654889193596) (lf 1925293) (lf 1925293)) (lf 7449862223) (lf 1958123)) (node (node (lf 26939175837705) (lf 109960827043856) (lf 26939175837705) (lf 26939175837705)) (lf 1466419) (lf 52232641470535) (lf 141303419347121)) (node (node (lf 981886983952621714) (lf 11275624488) (lf 981886983952621714) (lf 981886983952621714)) (lf 1135011022429913260) (lf 69825364418591) (lf 14020088513050675347548)) (node (node (lf 417827) (lf 15436636262) (lf 417827) (lf 417827)) (lf 127007486173319) (lf 108203214782563847118798918) (lf 3522841))) (node (node (node (lf 2617368583) (lf 3539303) (lf 2617368583) (lf 2617368583)) (lf 11879686309) (lf 62128917192783) (lf 139104396091565)) (node (node (lf 29139004465157) (lf 10201096216) (lf 29139004465157) (lf 29139004465157)) (lf 103366241173668) (lf 53332287234073) (lf 974931)) (node (node (lf 6936696433977169445004) (lf 15436374118) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1144019321196232862) (lf 9371954918371161194654) (lf 1153060608667254972)) (node (node (lf 125905424130181) (lf 13422649416) (lf 125905424130181) (lf 125905424130181)) (lf 128106595147973) (lf 57731273498665) (lf 3309867))) (node (node (node (lf 79791760533807327459983364) (lf 3375481) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7449600047) (lf 132505178579145) (lf 110621361578709332567638062)) (node (node (lf 12147925125) (lf 92369446043676) (lf 12147925125) (lf 12147925125)) (lf 8120508441) (lf 53332555702301) (lf 8121131109)) (node (node (lf 18144022470673) (lf 109962437656616) (lf 18144022470673) (lf 18144022470673)) (lf 1728707) (lf 123709890896033) (lf 1153061708313116862)) (node (node (lf 15503532199) (lf 126458870415456) (lf 15503532199) (lf 15503532199)) (lf 1794253) (lf 66527500509225) (lf 3506497)))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 1106053) (lf 1106053)) (node (lf 792726454291169416) (lf 16107044971) (lf 792726454291169416) (lf 792726454291169416)) (lf 14027432077) (lf 136904835670185)) (node (node (lf 95118293082253) (lf 3473791) (lf 95118293082253) (lf 95118293082253)) (lf 62125695639569) (lf 14698569875) (lf 62129722499121)) (node (node (lf 10805780629) (lf 13087522846) (lf 10805780629) (lf 10805780629)) (lf 8389107741) (lf 1826911) (lf 8389615707)) (node (node (lf 123705863954585) (lf 136351522422836) (lf 123705863954585) (lf 123705863954585)) (lf 47833655336967) (lf 107598678076773038304034852) (lf 3293443))) (node (node (node (lf 10000343173) (lf 3539297) (lf 10000343173) (lf 10000343173)) (lf 1532067) (lf 14966989007) (lf 68727060930661)) (node (node (lf 7674566190327676371080) (lf 126453501706256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550840499) (lf 12618104419557713788998) (lf 141303419117745)) (node (node (lf 51131384569883) (lf 1597475) (lf 51131384569883) (lf 51131384569883)) (lf 8523341883) (lf 123710025195679) (lf 114852565098911132447113276)) (node (node (lf 1466531) (lf 16107044931) (lf 1466531) (lf 1466531)) (lf 8486466154191170060422) (lf 131407277777063) (lf 3522845))) (node (node (node (lf 13355786375) (lf 3211631) (lf 13355786375) (lf 13355786375)) (lf 12684992677) (lf 62128917192777) (lf 8855504637150434525356)) (node (node (lf 99516339626131) (lf 123155503644696) (lf 99516339626131) (lf 99516339626131)) (lf 103366241058964) (lf 6241869851) (lf 1007667)) (node (node (lf 1302559) (lf 1925283) (lf 1302559) (lf 1302559)) (lf 516129) (lf 1843297) (lf 14093884496544902529086)) (node (node (lf 125906229436549) (lf 138551887888456) (lf 125906229436549) (lf 125906229436549)) (lf 128106595147913) (lf 66527500755017) (lf 3244337))) (node (node (node (lf 110511187370119) (lf 3473785) (lf 110511187370119) (lf 110511187370119)) (lf 16040468655) (lf 123709085524113) (lf 140203907735759)) (node (node (lf 14429659283) (lf 109961632350236) (lf 14429659283) (lf 14429659283)) (lf 8254906427) (lf 12839492372788972978204) (lf 7852564533)) (node (node (lf 2214846481) (lf 126455112319016) (lf 2214846481) (lf 2214846481)) (lf 55530236715013) (lf 1013431976714698912) (lf 141304359002337)) (node (node (lf 15503515783) (lf 136354475212896) (lf 15503515783) (lf 15503515783)) (lf 1925327) (lf 128108608659625) (lf 3227973)))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (node (lf 1044931881915957384) (lf 16912449643) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 15906611405) (lf 9150634525732254580904)) (node (node (lf 17043571204103) (lf 85771570872336) (lf 17043571204103) (lf 17043571204103)) (lf 132503030849705) (lf 14765670596) (lf 13577312604388730732592)) (node (node (lf 32437673631771) (lf 125354929586206) (lf 32437673631771) (lf 32437673631771)) (lf 103916399665309) (lf 69825498701911) (lf 17114833147)) (node (node (lf 123705863938193) (lf 13423370312) (lf 123705863938193) (lf 123705863938193)) (lf 98530627489893313900199942) (lf 128108474179749) (lf 3547567))) (node (node (node (lf 11074117765) (lf 3457381) (lf 11074117765) (lf 11074117765)) (lf 3288703013) (lf 13893165199) (lf 68727060930605)) (node (node (lf 7674638256168252833928) (lf 138548129792016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1482805) (lf 122060220809414) (lf 9445818464107209818288)) (node (node (lf 88521223397525) (lf 13423108168) (lf 88521223397525) (lf 88521223397525)) (lf 69823216705567) (lf 140202833862863) (lf 139105067180221)) (node (node (lf 55528894308389) (lf 16912449603) (lf 55528894308389) (lf 55528894308389)) (lf 48933166964805) (lf 1071984270166999206) (lf 3211559))) (node (node (node (lf 1630343) (lf 3441009) (lf 1630343) (lf 1630343)) (lf 15906218125) (lf 101553901283135817486237712) (lf 69826572574823)) (node (node (lf 99516339658901) (lf 15771828248) (lf 99516339658901) (lf 99516339658901)) (lf 434201) (lf 14832853147) (lf 2056419)) (node (node (lf 12819112095) (lf 16644333688) (lf 12819112095) (lf 12819112095)) (lf 1441185969645944864) (lf 12986944728738600452128) (lf 141304358985967)) (node (node (lf 8412526040113556504708) (lf 126458199326806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 936859236700815496) (lf 62129454227529) (lf 3506485))) (node (node (node (lf 92919001325701) (lf 3219847) (lf 92919001325701) (lf 92919001325701)) (lf 12819226767) (lf 8265082710607389065360) (lf 140203773452463)) (node (node (lf 1253511) (lf 126454307012636) (lf 1253511) (lf 1253511)) (lf 12685107355) (lf 16980353243) (lf 8523800679)) (node (node (lf 2214830105) (lf 138549740404776) (lf 2214830105) (lf 2214830105)) (lf 125907840344261) (lf 1153045214430625952) (lf 141304224751857)) (node (node (lf 2751782949) (lf 15301697636) (lf 2751782949) (lf 2751782949)) (lf 1679437) (lf 136904835915977) (lf 3408201)))) (node (node (node (node (lf 1597587) (lf 3211615) (lf 1597587) (lf 1597587)) (node (lf 10994736881380318609442) (lf 138554572243056) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 6376005711) (lf 909419)) (node (node (lf 113809185431687) (lf 92368640737296) (lf 113809185431687) (lf 113809185431687)) (lf 132503030800529) (lf 14765555860) (lf 132507192107185)) (node (node (lf 87421711769747) (lf 136350046027806) (lf 87421711769747) (lf 87421711769747)) (lf 139100905971885) (lf 69825364451415) (lf 17114816699)) (node (node (lf 1008894837821505680) (lf 15033983072) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 118210990497927) (lf 1044961022799544484) (lf 3375377))) (node (node (node (lf 13221798021) (lf 3408231) (lf 13221798021) (lf 13221798021)) (lf 3020201997) (lf 8781650092566125265038) (lf 110016824881924623630434348)) (node (node (lf 14161191059) (lf 10200834072) (lf 14161191059) (lf 14161191059)) (lf 93091568025196665124454420) (lf 66526426882121) (lf 958563)) (node (node (lf 121506840682637) (lf 15033720928) (lf 121506840682637) (lf 121506840682637)) (lf 12819226783) (lf 140202699612319) (lf 1153060609606910172)) (node (node (lf 95119098552453) (lf 117661166649416) (lf 95119098552453) (lf 95119098552453)) (lf 99135754527527676485877828) (lf 1908841) (lf 3408169))) (node (node (node (lf 40133852209157) (lf 3539313) (lf 40133852209157) (lf 40133852209157)) (lf 3288719375) (lf 132506252353743) (lf 69826572574767)) (node (node (lf 12147957909) (lf 139648178307096) (lf 12147957909) (lf 12147957909)) (lf 8120606745) (lf 68725987057755) (lf 1859763)) (node (node (lf 14966579343) (lf 17046986878) (lf 14966579343) (lf 14966579343)) (lf 680003) (lf 123710025212065) (lf 141304358756543)) (node (node (lf 11745435815) (lf 136353804124246) (lf 11745435815) (lf 11745435815)) (lf 1044949476249731208) (lf 57731139051561) (lf 3375425))) (node (node (node (lf 110511187435657) (lf 3441021) (lf 110511187435657) (lf 110511187435657)) (lf 3288719377) (lf 8855446076609772716176) (lf 9372026984762365821102)) (node (node (lf 1761427) (lf 136349911810076) (lf 1761427) (lf 1761427)) (lf 1548349) (lf 15101304989) (lf 13872496543863466164312)) (node (node (lf 6509830173) (lf 109963242962996) (lf 6509830173) (lf 6509830173)) (lf 15369609413) (lf 8634112179769926238370) (lf 1157564759124410592)) (node (node (lf 97318121824421) (lf 138553766936676) (lf 97318121824421) (lf 97318121824421)) (lf 6241755205) (lf 132506789388489) (lf 3162443))))) (node (node (node (node (node (lf 286727) (lf 3342667) (lf 286727) (lf 286727)) (node (lf 128104984289445) (lf 136354877866086) (lf 128104984289445) (lf 128104984289445)) (lf 14027432133) (lf 136905372803273)) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (lf 62125695672337) (lf 1794259) (lf 62129856913489)) (node (node (lf 963857191877623942) (lf 92369580261406) (lf 963857191877623942) (lf 963857191877623942)) (lf 4094074909) (lf 14832738461) (lf 17181909224)) (node (node (lf 88521357631641) (lf 12080472116) (lf 88521357631641) (lf 88521357631641)) (lf 47834058006599) (lf 107598382910851810972958756) (lf 3187075))) (node (node (node (lf 4630683653) (lf 3473761) (lf 4630683653) (lf 4630683653)) (lf 1433763) (lf 7449731087) (lf 1925347)) (node (node (lf 82209907429036952849055752) (lf 117657408552976) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3959857203) (lf 103367511432038939215151174) (lf 132507057660081)) (node (node (lf 1286173) (lf 12080021539) (lf 1286173) (lf 1286173)) (lf 1135011022429847708) (lf 105785658223678075989245982) (lf 14020088513050675347516)) (node (node (lf 811043) (lf 1925187) (lf 811043) (lf 811043)) (lf 127008023044231) (lf 108203214782563847118798886) (lf 3162395))) (node (node (node (lf 4765048839) (lf 3178861) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 53331750395977) (lf 132507057627309)) (node (node (lf 10182728842672787832836) (lf 13087473688) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 103366241173652) (lf 66526963769369) (lf 974899)) (node (node (lf 8117288054694580748428) (lf 876579) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 516157) (lf 9371954918371161129118) (lf 2089087)) (node (node (lf 99517413499013) (lf 15772221512) (lf 99517413499013) (lf 99517413499013)) (lf 110514274869385) (lf 66528037642343) (lf 3326251))) (node (node (node (lf 84122371432583) (lf 3408249) (lf 84122371432583) (lf 84122371432583)) (lf 11879702695) (lf 132506252353741) (lf 140203907735783)) (node (node (lf 6641530511650192507012) (lf 98966515908636) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1531963) (lf 68725987057693) (lf 8121131061)) (node (node (lf 2214846493) (lf 117659019165736) (lf 2214846493) (lf 2214846493)) (lf 1859779) (lf 141302345474209) (lf 1148555359906676926)) (node (node (lf 127004935774343) (lf 15033262176) (lf 127004935774343) (lf 127004935774343)) (lf 1925325) (lf 132506789404901) (lf 3522881)))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (node (lf 1044931881915957412) (lf 16108052592) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 14832738501) (lf 9150666052579048063176)) (node (node (lf 112710479126669) (lf 3506559) (lf 112710479126669) (lf 112710479126669)) (lf 7583703057) (lf 14832787653) (lf 13577312605488510992464)) (node (node (lf 10805780617) (lf 109961766567966) (lf 10805780617) (lf 10805780617)) (lf 68723570810925) (lf 53332690034775) (lf 8389615675)) (node (node (lf 123705863954577) (lf 138550545711156) (lf 123705863954577) (lf 123705863954577)) (lf 56629748359175) (lf 125909316706469) (lf 3326211))) (node (node (node (lf 11074084997) (lf 3375461) (lf 11074084997) (lf 11074084997)) (lf 1925307) (lf 16040730831) (lf 62129722662989)) (node (node (lf 7674638247921714299016) (lf 15771762704) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12148170899) (lf 12618104422856315822150) (lf 9445818464107210014928)) (node (node (lf 33537050976269) (lf 1335363) (lf 33537050976269) (lf 33537050976269)) (lf 4228243487) (lf 123710025162959) (lf 14020088509751603462204)) (node (node (lf 1859747) (lf 16107724912) (lf 1859747) (lf 1859747)) (lf 8486466157489704943750) (lf 128108608413863) (lf 3359007))) (node (node (node (lf 1171591) (lf 3285391) (lf 1171591) (lf 1171591)) (lf 11611185293) (lf 53331750363153) (lf 9298240007368015970476)) (node (node (lf 10537312403) (lf 125354526933016) (lf 10537312403) (lf 10537312403)) (lf 1564839) (lf 14967087323) (lf 811091)) (node (node (lf 10551960982613844549658) (lf 16107044899) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 499761) (lf 53332690051105) (lf 14093884496544902398014)) (node (node (lf 6641602578041397330052) (lf 139651399532616) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 128107132035269) (lf 66527500754985) (lf 3375413))) (node (node (node (lf 110512261111943) (lf 3506553) (lf 110512261111943) (lf 110512261111943)) (lf 12819226791) (lf 132505178546321) (lf 140203907735727)) (node (node (lf 10671562887) (lf 117658213859356) (lf 10671562887) (lf 10671562887)) (lf 94905178124558541550665754) (lf 15101305051) (lf 8523817079)) (node (node (lf 53328528793617) (lf 15771959336) (lf 53328528793617) (lf 53328528793617)) (lf 11953832472922519257092) (lf 1153045214564941984) (lf 141304358969585)) (node (node (lf 8486285992611741450374) (lf 138553498501216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1794243) (lf 136905372803303) (lf 3342661)))) (node (node (node (node (lf 1335431) (lf 3539287) (lf 1335431) (lf 1335431)) (node (lf 1044931881915941000) (lf 16913358972) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 14832738445) (lf 9150666052578913616040)) (node (node (lf 25840603766799) (lf 86871082516496) (lf 25840603766799) (lf 25840603766799)) (lf 132503030849681) (lf 14765670548) (lf 132507192107241)) (node (node (lf 50029859676187) (lf 126454441230366) (lf 50029859676187) (lf 50029859676187)) (lf 139100906021045) (lf 53332690001951) (lf 16980599003)) (node (node (lf 123705863905425) (lf 14362001475) (lf 123705863905425) (lf 123705863905425)) (lf 118211393167559) (lf 130307497435301) (lf 3383707))) (node (node (node (lf 13221601413) (lf 3506533) (lf 13221601413) (lf 13221601413)) (lf 4094042157) (lf 16040845519) (lf 68726792429645)) (node (node (lf 1812111379) (lf 139647641436176) (lf 1812111379) (lf 1812111379)) (lf 3557187621) (lf 53332287348809) (lf 9445818464106941382832)) (node (node (lf 103914386186389) (lf 14362001443) (lf 103914386186389) (lf 103914386186389)) (lf 12819325087) (lf 123710025097375) (lf 141304224653501)) (node (node (lf 55528894341157) (lf 16913031292) (lf 55528894341157) (lf 55528894341157)) (lf 44535120453641) (lf 1044962122311188646) (lf 3227943))) (node (node (node (lf 13356032135) (lf 3457393) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 123709085573321) (lf 62129856897103)) (node (node (lf 10537345173) (lf 131951596797976) (lf 10537345173) (lf 10537345173)) (lf 991285) (lf 16846119067) (lf 2056403)) (node (node (lf 14966595743) (lf 16912449571) (lf 14966595743) (lf 14966595743)) (lf 1597507) (lf 12986944728738332016672) (lf 141304358985951)) (node (node (lf 1368103) (lf 14362173526) (lf 1368103) (lf 1368103)) (lf 8560226109437932765320) (lf 62129454227497) (lf 3522869))) (node (node (node (lf 110511187370117) (lf 3375485) (lf 110511187370117) (lf 110511187370117)) (lf 16040583343) (lf 8855378520966094717072) (lf 140203773255855)) (node (node (lf 14429659271) (lf 10469859356) (lf 14429659271) (lf 14429659271)) (lf 16845873339) (lf 14832853149) (lf 8523800663)) (node (node (lf 53328528777241) (lf 139649252048936) (lf 53328528777241) (lf 53328528777241)) (lf 15369576645) (lf 1859683) (lf 141304224751841)) (node (node (lf 3288670247) (lf 15772450916) (lf 3288670247) (lf 3288670247)) (lf 5436448837) (lf 136904835915945) (lf 3424585)))) (node (node (node (node (lf 873787397950718084) (lf 3318163) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1433773) (lf 139654083887216) (lf 1433773) (lf 1433773)) (lf 7449747535) (lf 876643)) (node (node (lf 96217938927759) (lf 98965710602256) (lf 96217938927759) (lf 96217938927759)) (lf 797232803100295312) (lf 1761367) (lf 141303419363537)) (node (node (lf 102815008792731) (lf 138549069316126) (lf 102815008792731) (lf 102815008792731)) (lf 139100905971869) (lf 52232909938719) (lf 9372081034554964132026)) (node (node (lf 1335331) (lf 15301640259) (lf 1335331) (lf 1335331)) (lf 127007083520135) (lf 1062975421309026468) (lf 3457297))) (node (node (node (lf 7231862348606289805445) (lf 3424615) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315234853) (lf 1712209) (lf 139104396091621)) (node (node (lf 1269907) (lf 10939990040) (lf 1269907) (lf 1269907)) (lf 103915996995749) (lf 48934106505241) (lf 958547)) (node (node (lf 121508719763613) (lf 15301640227) (lf 121508719763613) (lf 121508719763613)) (lf 17114325167) (lf 140202699579599) (lf 1153060609606910140)) (node (node (lf 125905692598437) (lf 123158724870216) (lf 125905692598437) (lf 125905692598437)) (lf 99135754527523827993837576) (lf 62129454243941) (lf 3522857))) (node (node (node (lf 40133852274697) (lf 3359091) (lf 40133852274697) (lf 40133852274697)) (lf 7449485359) (lf 123709085573265) (lf 69826438291535)) (node (node (lf 99516339626117) (lf 86871887822876) (lf 99516339626117) (lf 99516339626117)) (lf 335897) (lf 53332555816989) (lf 1728691)) (node (node (lf 122608365592719) (lf 98967321215016) (lf 122608365592719) (lf 122608365592719)) (lf 811075) (lf 123710025113761) (lf 1153061709118554334)) (node (node (lf 96218610196615) (lf 138552827412566) (lf 96218610196615) (lf 96218610196615)) (lf 12175328519692063703106) (lf 66528037642313) (lf 3408193))) (node (node (node (lf 110512261177481) (lf 3473789) (lf 110512261177481) (lf 110512261177481)) (lf 7583703087) (lf 1728595) (lf 9372022478413690945710)) (node (node (lf 1302663) (lf 138548935098396) (lf 1302663) (lf 1302663)) (lf 4094124061) (lf 139103322218701) (lf 17181909224)) (node (node (lf 2214797329) (lf 117659824472116) (lf 2214797329) (lf 2214797329)) (lf 13758931077) (lf 1876069) (lf 1157564759124345056)) (node (node (lf 128104447402149) (lf 139653278580836) (lf 128104447402149) (lf 128104447402149)) (lf 7315497029) (lf 132506789388457) (lf 3195211))))) (node (node (node (node (node (lf 286739) (lf 3359055) (lf 286739) (lf 286739)) (node (lf 128104447385737) (lf 138553901154406) (lf 128104447385737) (lf 128104447385737)) (lf 14832771277) (lf 136905372803241)) (node (node (lf 86321394720901) (lf 3408255) (lf 86321394720901) (lf 86321394720901)) (lf 3288670225) (lf 1728659) (lf 62129856913457)) (node (node (lf 1253401) (lf 98966650126366) (lf 1253401) (lf 1253401)) (lf 8389107765) (lf 16980353181) (lf 2056315)) (node (node (lf 88521357631633) (lf 15772057652) (lf 88521357631633) (lf 88521357631633)) (lf 56630151028807) (lf 107598678058756990325784612) (lf 3227907))) (node (node (node (lf 4630814725) (lf 3490145) (lf 4630814725) (lf 4630814725)) (lf 1532079) (lf 100949364644900102929432590) (lf 2056427)) (node (node (lf 114910844559501) (lf 123154966773776) (lf 114910844559501) (lf 114910844559501)) (lf 3557187603) (lf 12617996333166656897094) (lf 141303419314385)) (node (node (lf 15944730714125) (lf 12080930868) (lf 15944730714125) (lf 15944730714125)) (lf 1564735) (lf 123710025195735) (lf 14020088513050675216444)) (node (node (lf 1351843) (lf 1597547) (lf 1351843) (lf 1351843)) (lf 7896134315035445444742) (lf 108203214755541699262988326) (lf 3277083))) (node (node (node (lf 1122439) (lf 3195245) (lf 1122439) (lf 1122439)) (lf 11879686285) (lf 62127843418185) (lf 139104127590605)) (node (node (lf 99516071190675) (lf 109961363914776) (lf 99516071190675) (lf 99516071190675)) (lf 99517749035156) (lf 66526426767385) (lf 1007715)) (node (node (lf 8117414155484147122316) (lf 1925155) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 4228358193) (lf 9371954918370892693662) (lf 69826438225983)) (node (node (lf 125906229502117) (lf 131954818023496) (lf 125906229502117) (lf 125906229502117)) (lf 128107132035271) (lf 62129454243913) (lf 3391789))) (node (node (node (lf 92918464454791) (lf 3424633) (lf 92918464454791) (lf 92918464454791)) (lf 12819243183) (lf 123709085556881) (lf 132507192058063)) (node (node (lf 10671562899) (lf 10469531676) (lf 10671562899) (lf 10671562899)) (lf 4228358203) (lf 68725718491165) (lf 8389566565)) (node (node (lf 53328528793629) (lf 123156577386536) (lf 53328528793629) (lf 53328528793629)) (lf 1613893) (lf 141302345375905) (lf 141304359002361)) (node (node (lf 11745419399) (lf 15772418144) (lf 11745419399) (lf 11745419399)) (lf 1695939) (lf 136904835916005) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (node (lf 8560081976655523119240) (lf 16643981419) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15906480325) (lf 9150666052579048063144)) (node (node (lf 918828892453707908) (lf 3539327) (lf 918828892453707908) (lf 918828892453707908)) (lf 91882494582086001678942224) (lf 14832787605) (lf 13577312605488510992432)) (node (node (lf 87971199090824) (lf 117658348077086) (lf 87971199090824) (lf 87971199090824)) (lf 68723570810909) (lf 69825498701915) (lf 8523833435)) (node (node (lf 88521223381137) (lf 139650057355316) (lf 88521223381137) (lf 88521223381137)) (lf 56630687948871) (lf 130307766132933) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3391845) (lf 13221568645) (lf 13221568645)) (lf 1053944579064430754) (lf 14966972615) (lf 62129722662957)) (node (node (lf 7674638256168252850316) (lf 131951059927056) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1532083) (lf 12618104422856248672326) (lf 9445818464107210014896)) (node (node (lf 85837127663781805736280084) (lf 1597603) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8523341871) (lf 140202833862871) (lf 141304224768221)) (node (node (lf 1351717) (lf 16643981379) (lf 1351717) (lf 1351717)) (lf 1646665) (lf 131407143297191) (lf 3440927))) (node (node (node (lf 11208351879) (lf 3375473) (lf 11208351879) (lf 11208351879)) (lf 15906218149) (lf 62127843385361) (lf 9298226494919463764140)) (node (node (lf 12147925139) (lf 126454038577176) (lf 12147925139) (lf 12147925139)) (lf 12752142502) (lf 14832853203) (lf 679987)) (node (node (lf 86441664369572614550798350) (lf 16107462768) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 499745) (lf 12986944728738600517712) (lf 14093884496544365527102)) (node (node (lf 8412490009117514285188) (lf 123159664394326) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 114912455598217) (lf 57731273269289) (lf 3391797))) (node (node (node (lf 84122371432581) (lf 3539321) (lf 84122371432581) (lf 84122371432581)) (lf 11745419407) (lf 132506252353681) (lf 132507191861423)) (node (node (lf 1302681) (lf 123155772080156) (lf 1302681) (lf 1302681)) (lf 12819341499) (lf 139103322218715) (lf 8121147495)) (node (node (lf 6509830175) (lf 131952670539816) (lf 6509830175) (lf 6509830175)) (lf 11953940561512599404548) (lf 9445746397716005126304) (lf 141304358969569)) (node (node (lf 1384489) (lf 139653010145376) (lf 1384489) (lf 1384489)) (lf 1925339) (lf 132506789404873) (lf 3293511)))) (node (node (node (node (lf 1597575) (lf 3178845) (lf 1597575) (lf 1597575)) (node (lf 385059) (lf 17047576702) (lf 385059) (lf 385059)) (lf 15906480269) (lf 1925227)) (node (node (lf 43432789811215) (lf 9663963152) (lf 43432789811215) (lf 43432789811215)) (lf 97318390276241) (lf 14094467220) (lf 141303419363565)) (node (node (lf 32437673615379) (lf 15771877406) (lf 32437673615379) (lf 32437673615379)) (lf 139100906021021) (lf 69825498701903) (lf 16980598971)) (node (node (lf 725166411895472272) (lf 14362894422) (lf 725166411895472272) (lf 725166411895472272)) (lf 113812943986823) (lf 1062977070778040516) (lf 3211529))) (node (node (node (lf 11074183301) (lf 3539301) (lf 11074183301) (lf 11074183301)) (lf 7315267629) (lf 14966972559) (lf 68726792429613)) (node (node (lf 1220755) (lf 85772107743256) (lf 1220755) (lf 1220755)) (lf 33538661834789) (lf 66526963769431) (lf 9445818463007429755056)) (node (node (lf 121508719730843) (lf 14362632278) (lf 121508719730843) (lf 121508719730843)) (lf 17114325179) (lf 140202833862815) (lf 141304224522429)) (node (node (lf 55528894275589) (lf 17046683715) (lf 55528894275589) (lf 55528894275589)) (lf 48933703852101) (lf 1071984270166769830) (lf 3309863))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 132505178595529) (lf 62129856897071)) (node (node (lf 99516071190661) (lf 136349643374616) (lf 99516071190661) (lf 99516071190661)) (lf 3557105689) (lf 9224371956933029675162) (lf 2056371)) (node (node (lf 14966579355) (lf 16912769148) (lf 14966579355) (lf 14966579355)) (lf 565315) (lf 12986944727638820388896) (lf 141304358985919)) (node (node (lf 56628003282983) (lf 15772336214) (lf 56628003282983) (lf 56628003282983)) (lf 1044945627757707400) (lf 66527500738633) (lf 3391803))) (node (node (node (lf 110512261111941) (lf 3391869) (lf 110512261111941) (lf 110512261111941)) (lf 1450033) (lf 8855446076609906966672) (lf 9372026984762366017710)) (node (node (lf 1761433) (lf 15771861020) (lf 1761433) (lf 1761433)) (lf 16845889723) (lf 15101305037) (lf 7986798679)) (node (node (lf 2214830097) (lf 12080144436) (lf 2214830097) (lf 2214830097)) (lf 13490495621) (lf 6913040483) (lf 141304224686305)) (node (node (lf 2751782921) (lf 131956697071716) (lf 2751782921) (lf 2751782921)) (lf 6241787981) (lf 128108608430249) (lf 3457353)))) (node (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (node (lf 1417379) (lf 138555109113976) (lf 1417379) (lf 1417379)) (lf 7449731143) (lf 1007723)) (node (node (lf 927837191354310790) (lf 9664225296) (lf 927837191354310790) (lf 927837191354310790)) (lf 1080961229026328744) (lf 52232775721043) (lf 141303419363505)) (node (node (lf 120407194837147) (lf 139648580960286) (lf 120407194837147) (lf 120407194837147)) (lf 139100905906333) (lf 69825364418639) (lf 2072701)) (node (node (lf 303139) (lf 15302418532) (lf 303139) (lf 303139)) (lf 127008023109831) (lf 1062977070777794724) (lf 3178773))) (node (node (node (lf 1105927) (lf 3457383) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 53331750412361) (lf 132507057823949)) (node (node (lf 1728659) (lf 92369177608216) (lf 1728659) (lf 1728659)) (lf 103915996995733) (lf 66526426882073) (lf 1007735)) (node (node (lf 103914386137229) (lf 15302156388) (lf 103914386137229) (lf 103914386137229)) (lf 17114325151) (lf 140202699514015) (lf 1153060609606779068)) (node (node (lf 99517145063557) (lf 125357748158536) (lf 99517145063557) (lf 99517145063557)) (lf 99135754527527676485877768) (lf 66527500755045) (lf 3195179))) (node (node (node (lf 40134926016521) (lf 3391859) (lf 40134926016521) (lf 40134926016521)) (lf 3154436111) (lf 132505178595473) (lf 69826438291503)) (node (node (lf 10537312389) (lf 10469269532) (lf 10537312389) (lf 10537312389)) (lf 991273) (lf 68725718605853) (lf 137454121795762)) (node (node (lf 8191210140627843104910) (lf 11274838056) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1614019) (lf 141302345490593) (lf 1153061709118554302)) (node (node (lf 127005338443943) (lf 139652339056726) (lf 127005338443943) (lf 127005338443943)) (lf 1695949) (lf 66528037642281) (lf 3440961))) (node (node (node (lf 110512261243017) (lf 3506557) (lf 110512261243017) (lf 110512261243017)) (lf 62125695688721) (lf 6107619411) (lf 1974385)) (node (node (lf 14429708423) (lf 139648446742556) (lf 14429708423) (lf 14429708423)) (lf 8389107771) (lf 123709890863261) (lf 17181909224)) (node (node (lf 53328528744465) (lf 123157382692916) (lf 53328528744465) (lf 53328528744465)) (lf 15369543813) (lf 59930162274341) (lf 1157564758855909600)) (node (node (lf 97318121824393) (lf 15435915366) (lf 97318121824393) (lf 97318121824393)) (lf 7315628109) (lf 136904835899593) (lf 3244363))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28961c484b50949 0x289e1c785110949 0xc143a0850711f5 0x1bc00e4a2985f6) (w 0xc64165406580ca 0xb2a515c0dd038a 0x1d32516c0dd037e 0x34c0e64a2f8e12)) (q (w 0x1b243a64a3181a2 0x21e44174a338d86 0x129a51ac851105f 0x12ca253c4ad0d86) (w 0x221440544ad8a7a 0x21da51cc7f1146f 0x28f64108a3b90f2 0x29062a88a3f8e46))) (q (q (w 0x1d2a521c6db0b65 0x26c0564a458ca6 0x1d7204dc3f1011e 0xe41c04a478daa) (w 0x1cec24984950c7a 0x482524c4850e2a 0x48a099c1330172 0x292e0a2814905e6)) (q (w 0x2936299852907e1 0x1cec527c6d50929 0x294e389873a94a3 0x295606380d70039) (w 0x21d452bc8851105 0x148c393874d14b3 0x125a52dc7090dea 0x1b5452ec0e306ee)))) (q (q (q (w 0x298651d885094bf 0x294a531c68d0e46 0x15dc2d14a658ece 0x1ea643c87a894cf) (w 0x29a6441888510c5 0x1f72535c0db0929 0x1c4c39f4a6d90f2 0x29c6442881e94df)) (q (w 0x29d62aa8a739106 0x1e563ca885d0da1 0x1bf242ec5f30e05 0x215c4084a778ece) (w 0x182c3824a79907e 0x23342ff88d694f7 0x180c2cb4a7d918e 0x29c6538880a94ff))) (q (q (w 0x78c2da4a81894a 0x209e41488269507 0x2a161a985550fc6 0x2a1e44688270aa5) (w 0x1294544c6c90e91 0x2a361b884929517 0x8ba547c7130e79 0x69c0dc81c113ea)) (q (w 0x2a4e44287da9523 0x278254ac76b14dd 0x221443a4a978b7e 0x2a6e30287049533) (w 0x239254ec1b9045d 0xdc424d4a9f81b6 0x2a8e23485729543 0x2a9626c86290e81))))) (q (q (q (q (w 0x25ea553c0db12b9 0x22144274aa981b6 0x1c0a556c8391557 0x36c4c54aaf8c16) (w 0x2ace06d898e9563 0x262255aca350d25 0x207c2aa4ab781b6 0x1f0c40e88029573)) (q (w 0xb1255dc21b07ba 0x7255ec0cf055a 0x10945454abf819e 0xe6c00e4a8b8842) (w 0x2b0e0dc82ca9583 0x1f1610d878f0f89 0x842562c4830929 0xc7439f4ac780aa))) (q (q (w 0x2b2e37a8a209593 0x2a7a566c717045d 0x141c24a4a9f81aa 0x2b4615482c4959f) (w 0x2b4e1eb840507b1 0x1f3a56ac243045d 0x26c400e47cf90f2 0x17444664ad792a6)) (q (w 0xc741624ad991aa 0x8ba56ec0e115b7 0x2a4c4414adf866e 0x2b061b08ac09527) (w 0x2b860d381a90421 0x20e2571c86910cd 0x1c3c3a64ae5910a 0x2b84304894e95cf)))) (q (q (q (w 0x1f0e3e1821a95d3 0x220a575c4f91529 0x2bb63a58aab9556 0x2bbe2fb81e50425) (w 0xfc2578c245045d 0x15cc21784cd081a 0xa6435b4af38ae2 0x28cc2544af58c86)) (q (w 0x240c485801c95ef 0x2b6e1548ada9217 0x2be607980e90039 0x2be257dc4b7094d) (w 0x21a443d4afd9372 0x2afe0718abe95ff 0x1c9a580c5ad0e05 0x134436f4b0389ca))) (q (q (w 0x2c1e2828aa0960b 0x1a4a584c2871149 0x13643934b0b90a2 0x2c3e52c8724961b) (w 0x21da397c72f0dbd 0x3440874a6d94da 0x2c4e207864c9623 0x7258ac3750b35)) (q (w 0x124c24a8039016e 0x22e258bc48309a2 0xd9c1dd4b1982de 0x2c7626c84929637) (w 0x222458fc869101d 0x1fd2591c4a51643 0x2c9e4118b2590d2 0x2cae2aa8b29877e)))))) (q (q (q (q (q (w 0x1e1a596c7130eb9 0x2cbe00487c110c2 0x165c2cd824f0c99 0x92412782149663) (w 0x1c7436f4b338c9a 0xc5418d822e966b 0x155259cc2c5166f 0x28fc2a74b3b904e)) (q (w 0x1e4443b8726947f 0x2cf651e87268f23 0x2a741634b3f8aae 0x7160e282c6953b) (w 0x160a5a0c8610ffd 0xaa41634b438d8e 0x1bd428984a4968b 0x2d263238596968f))) (q (q (w 0x2d2e3a082fb06a5 0xc5e18b831f045d 0x1d320d9c1b30b0d 0x14642aa831f94e6) (w 0x1e3c3c64b4d8662 0x9243518b128f1b 0x7042cc82150b36 0x2c4e18583528f1f)) (q (w 0x204a5a7c2af0dbd 0x37456d48139052 0x2d4e384872696a3 0x15425aaca3d0aad) (w 0x112c2ab4a819502 0x2d6659e855096af 0x2d6e35a82490d59 0x8ba5aec6ad0c9e)))) (q (q (q (w 0x18cc3924b5f8e36 0x1fe641487f896c3 0x15523d1c7930f45 0x1e1c004482988a2) (w 0x18ac4e347878f12 0xaa41614789937e 0x2d96154898696c7 0x8ba5b3c7930f79)) (q (w 0x1e4c3ea4b6983be 0x1f56597821a8f27 0x86a593cb270aad 0xc9c3b247c18f82) (w 0x2dae3638580965f 0xf722edc5db13ed 0xc4c11747ff8ffe 0x29b439643138632))) (q (q (w 0x1b5c17a8a9c94db 0x215c42a4a9d8c4e 0x1a4c5b6c82510ab 0x1db450d4b6f8aae) (w 0x1dcc50e4b718ece 0x135a5b8cb711446 0x14ee38c853b023e 0xb125b9c82f0fe5)) (q (w 0x92c1624b75806e 0x1fde42b87f696ef 0x2de622584511145 0x16625bdc0870291) (w 0x1b2c3a64b7d8c92 0x1e143c1800896ff 0x1e1605f86de8f07 0x1d7a5afc62716bd))))) (q (q (q (q (w 0x136424a4b818e26 0xb74169895c9707 0x6a41548b38970b 0x2e1e1bf859a9673) (w 0x1d925c4c03b0039 0x21c43d24b8b867e 0x129c53885548f4b 0x2e3e1bf849a971b)) (q (w 0x2e464b2851312e9 0x121c5c9c2b10dbd 0x2e5e1688964972b 0x1c8a5ccc06f0155) (w 0x29c42a74b9b8c56 0x2e7e13780a8973b 0x1d925d0c0871731 0x43a5d1c71b066e))) (q (q (w 0xa341a94ba580fe 0x2ea640684aa974f 0xc925d5c6c90949 0x2aac3474bad8496) (w 0xd9c24d4baf8e92 0x2ec636384d90b02 0x20b25d9c483092d 0xcc43a64bb5910a)) (q (w 0x9bc04f4bb78a46 0x2bb6576868e9773 0x2eee00c80150209 0x12f41c48523094d) (w 0x2efe36685a2977b 0x113c1df4bc18956 0xb1c01d84969787 0x2dd65ba8b62978b)))) (q (q (q (w 0x194c3a44bc78552 0x44c08a8aba9793 0x2f365da88829797 0x1d245e7caab0d21) (w 0x2f4e434888897a3 0xa7a5eac7790dfd 0x2f5e13383430442 0x2f6610e82210685)) (q (w 0x179c5edc5790b69 0x34005810497bb 0x73c1258ad097bf 0x7465ef8bbb03a2) (w 0x1c025ddc673045d 0x2bfc4184be18ede 0x2f9629684b297c7 0x1ada5f3c0fb15ad))) (q (q (w 0x22725f4c6b30b56 0x2a6441c4beb889e 0x15dc31585a50e4a 0x2a662ff87029073) (w 0xb0a41cc6e71071 0x2fb611082ab039e 0x2d8c05b803715ad 0x19ea5f7c2a9058a)) (q (w 0x2dcc1de4bf18862 0x169c0f9858297e7 0x21e4434883b1062 0x170c2bb887710f6) (w 0x197432f8aba97eb 0x2fe636685a697ef 0x73a5fdc361157d 0x28e41de4bfd8076))))))) (q (q (q (q (q (q (w 0x30062bc85b297ff 0x1a3c429c86910a5 0x213c3484c03907a 0x300e60185a4980b) (w 0x194c41c4c078c56 0x194c6034c098e12 0xb41634c078aee 0x1a3a605c0d7021e)) (q (w 0x169a606c583146a 0x1b1c2d14c0f83ee 0x304e06d82c69823 0x13f627e84610ae5) (w 0x160a418c8691061 0x7cc6064c1597c6 0x15dc60386e70c56 0x4540974c078ca6))) (q (q (w 0x2f4e5e9883c981b 0x20fa5e8c70917a1 0x14b42b8483f90ae 0x3cc0f64c1788b6) (w 0x306616781a904ca 0x301a60dc0751621 0x2545e54c078de6 0x24c04a87d4983b)) (q (w 0x5340a881130222 0x18ac392409382c6 0x19441c185b8812b 0x288c291891c8fab) (w 0x2f8c3954c1f93ba 0x215c419472b8b16 0x308601784969067 0x1c0a611c4d90935)))) (q (q (q (w 0x17b43824c258bce 0xb141778bac8e0b 0x36c1624bad858e 0x1a4c42987f4984f) (w 0x1fd602f844f0782 0xb3a614c6d70589 0x2bfc4334c2b83d2 0x1b8438486fb0e4e)) (q (w 0x30b651b886295ff 0xe2437d8c2f894e 0x2fc5c44c318976 0x169a5c4c4950936) (w 0x29a437d4c338706 0x1bec61684a894d3 0x47608e82f8986b 0x28ba61bc36707a5))) (q (q (w 0x161a534c6ed14d2 0xaa46134c3986ce 0xd941f68b349877 0x302c57c4b3586c6) (w 0x27641c489c6987b 0x202e5da880a987f 0x16d256ac26715a9 0x36c24b4bb58096)) (q (w 0x1c8c53086929883 0x311617d8b0e9887 0xb1a623c6db0585 0x120c6204c498db6) (w 0x313615682c69897 0x27da3c6c78d0011 0x2842627c5df0bb2 0x1940874c518e02))))) (q (q (q (q (w 0x19607980e914aa 0x276a629c6f5176d 0x220c6298c5581ee 0xcc41a987db110a) (w 0x7b262bc91b0e12 0x1d7c167866d0cca 0x316e19b82f518b3 0x316c0e2c1c50649)) (q (w 0x7bc08580f315f2 0x288438f82a91362 0x64447d830b18ae 0x296a62dc1610316) (w 0xcf456f4c5d8662 0xacc55882c495bf 0xc9262dcc5b0552 0x91414e8c5f844e))) (q (q (w 0x7e40d782c6853b 0x1a4442d87e70f7a 0x2b4c4e4805f089e 0x16bc32885ab149a) (w 0xbd40f6875f0ec2 0x26c450881ef044e 0xaa416781c503aa 0xbbc0e247bd8e3e)) (q (w 0x72c16341c58e3e 0x7143de8a20949b 0x175447d830b18ae 0x2fbc1548a4d13f2) (w 0x42c08680f315f2 0x22c40c581611362 0x316c50c8191032a 0xaa44d88c3c838b)))) (q (q (q (w 0x13e45c441c5838a 0x2b4e13882ce8f7b 0x2fbe389833d0ebe 0x42c07987bd058d) (w 0x1d423dec2a91362 0x2a4e32983531526 0x30f40e287bd143d 0x1920e2c2a91362)) (q (w 0x71414388b1032a 0x15dc2d240659362 0x19616f8064838b 0x219a3decb77058d) (w 0xa24549485390a6 0x148c1988a9290cf 0x196380806496ef 0x302c16385651711))) (q (q (w 0x3cc57c8a5594aa 0x194c3474c3d8552 0xb7c4d88c3c98af 0xa1c45749b180ca) (w 0x4452a42878512 0xb3c0f685e7039e 0x644192822705de 0x3cc381877503de)) (q (w 0xaa41628b450f7a 0x2cd417a86de94ab 0x2be44d4836306ca 0xaa41628a551816) (w 0x19406d87750ede 0x159408740659362 0x1f963f387e49363 0xd4a52ac88f06a6)))))) (q (q (q (q (q (w 0xc9c1674b358662 0x316e2278692987b 0xe24630c5770b4d 0x319639c86b298c7) (w 0x2edc590cb210951 0x1bd43848c678a46 0x31ae121829e98d3 0x2ef2631c6f718c5)) (q (w 0x2cda407c869101e 0x2f12636c2a917de 0x2f1615480e30906 0x31be08180fb003a) (w 0x1c02638c4bd1391 0xa2446a8c738ef2 0xb7403282df11ae 0x31de02882ce98eb))) (q (q (w 0x194c2d48bd30ea1 0x722d4c6f50712 0x235a63cc0f901fa 0xb7403282df0e02) (w 0x16ec6038a7c98f7 0x231c42e8703119e 0x1dd446c876f11b6 0x31f646b877911aa)) (q (w 0x2d140e885930935 0x22dc07084fb0e06 0x127417d835302ca 0x31fe46d88b90662) (w 0x38445b81651625 0x22143ed8c7f058a 0x22e41988bb71106 0x1c2437a82a903de)))) (q (q (q (w 0x21e45d4488391b6 0x1cac62188770762 0x1b9c315847d16a6 0x2e24466849709b2) (w 0x2afc5a28a4d0076 0xaa446280fd18f2 0x20f2589c7090dea 0x6bc5a2483d90d2)) (q (w 0x231407e8b13157e 0x1cac1db8c4290d3 0x233426c86e70c56 0x2d1452681af1712) (w 0x3f463c8869157e 0x1c2415488c505f6 0x2f1c63c472b91b6 0x31f42f088830e56))) (q (q (w 0x1dd43bc88d911aa 0x235c4628c7b0ede 0x31d416e806505be 0x23244628c6e8e57) (w 0x19603282dd0e56 0x1cae0d381ab1825 0x1c0406987750649 0x254c45e82c3058e)) (q (w 0x69c11582df05ba 0x196032821f0356 0x29a2434c4f90929 0x15e42d848838dc2) (w 0x2afe1c484a494d3 0xb7c03282d11315 0x18ac53683529627 0x2e263808b1294db))))) (q (q (q (q (w 0xcc43848a55176d 0xa1c1858ba98dea 0x241c472898d131e 0x1dbc3ba877905a2) (w 0x62c0c881951712 0xa1e589806502c2 0x28ba3d8c7e70f61 0x301c4c04b0f961e)) (q (w 0x19442e85ff1306 0x3bc4834c078b76 0x221c63acc5318df 0x5240148af898f3) (w 0x13644728a9f021e 0x1c9439182fb0616 0x18ac63c887910ee 0x21de38489790dce))) (q (q (w 0x43c5e8806f17d5 0x2be448380d90a46 0x194c37a897901de 0x21dc4c08c251306) (w 0xa242dd8c0712f6 0x26344c789890e06 0x1dd43b7828700ca 0xb445898b890ef2)) (q (w 0x21de07b897c850f 0x2e5a57cc28700ca 0xa1c0f78af901ee 0x2be616e88c0850f) (w 0xa1e1688065050e 0x19414382d1124d 0xa1e3788aca80cb 0x2d7a565c709176d)))) (q (q (q (w 0x2c4e3b187610cda 0x2e26503830b11e5 0x2ede4e5830b11d5 0x1faa5e8c3270ec1) (w 0xb1a5a0c3dd1682 0x1b74321863d17fa 0x13e4535849b14a2 0x16543254beb81b6)) (q (w 0x1b7420782c70f7a 0x13e4535849b14a2 0x18845284bfd81b6 0x2fac06d84f917fa) (w 0xcc12681ce97d7 0x13e0278bb897fb 0x1c725dcc1a717f9 0x188c33e471d8c4e))) (q (q (w 0xeb61b083ac8cfb 0x19da33cc6230cf1 0xd841d446778c46 0x15ee1b2857a8753) (w 0xe021d3c361074d 0x6a40f6438186be 0xeae1b083aa83db 0x192a33dc6230cf5)) (q (w 0x1884326464b8c42 0x193e310864e8c9b 0x7320e7c1a7039d 0x69c0e941cd834e) (w 0x2b560d38ad483a7 0x2a6a5f8c62317e1 0x186431d4bfd8ef2 0x18e630c86388c77)))))))) (q (q (q (q (q (q (q (w 0x28c20ecc1a103b1 0xd5c1b74a31834e 0xe4e1ac839286df 0xdb2331c61b0cc5) (w 0x186c330436d86ae 0x2bbe0368aee8cc3 0x2e8257ec95b15f9 0x17046314ba1831e)) (q (w 0x289637b8a24980f 0x289a631c6f31489 0x1bb43a64a278dee 0x2b2e37a8aca98f3) (w 0x2bca57fc6ed15fd 0x18845994af386be 0x2fb61158bec9667 0x2922604c5bd1811))) (q (q (w 0x147c5454a4987da 0x2c5e1f68b169517 0x1fd2618c6f71861 0x1b9c53647f58516) (w 0x2dde37b8b7694db 0x2a4a433c6f310cd 0x171c2d44a938de6 0x2fde30d8bf68b53)) (q (w 0x26a41cc5bd1071 0x1e2c004409b802e 0x86e3df821a8013 0xbb2120c7c70481) (w 0x1fec1ee42ed8fae 0x1efe3fe83dc8f17 0xf723e3c80107b9 0x20141ee47d79006)))) (q (q (q (w 0x109e403842687bb 0x1eb2368c85f0da1 0x221421347ad910a 0x90643c8240884f) (w 0x1b42176c87905d9 0x215c3ce46d190f2 0x1eae3f387aa8f3b 0x211a3c5c8710f15)) (q (w 0x21cc10d47e790e6 0x1efe43987be8437 0x1faa3dac8610f69 0x21343e347eb90c2) (w 0x1fbe40e87ee8f8f 0x1f5a004c81d0011 0x1f643cc47d7903a 0x1ee63ec87b88f33))) (q (q (w 0x723ecc9a90039 0xd8c00e43e787ce 0xd7e1af801c86c7 0x723fdc92b0039) (w 0xd5400e47fd934e 0xd861b0801c86ab 0x721b2c3650039 0xfb400e43e187c2)) (q (w 0x20064b0801c87db 0x72401c99f0039 0x26d400e48059326 0x20764dc801c900f) (w 0x72423c9ad0039 0x268c00e484d932e 0x217e462801c90af 0x72430c99b0039))))) (q (q (q (q (w 0x228400e487192f2 0x76474801c90e7 0xfc200dc01b07e1 0x441f84879925e) (w 0x5e00b83f08023 0x1f621f8c94b10f1 0x6b42bd47d99296 0x1fee0ce87fa8af7)) (q (w 0xd523fec9490ff9 0x6b41b24355925a 0x2006491880086cb 0x2012401c93f1005) (w 0x255c40348059266 0x20764ad881c900f 0x2132423c94f108d 0x250c42b484d926e))) (q (q (w 0x217e45e885e90af 0x21c2430c93b10c1 0x22644394871924e 0x76470801c90e7) (w 0x292243cc6f31811 0x1bd4545488587c6 0x22860b78b4c9133 0x1fd2462c5cb1861)) (q (w 0x18043c747f58bc2 0x26e005809a8f1f 0x238600b801106c5 0x23a62438a470cd6) (w 0x1904474853311c1 0x294424384850c42 0xd8a470c4f9092a 0x125424d848706ee)))) (q (q (q (w 0x17644df48e989f2 0xdd41ed492b8bc6 0x73a497c4690bf6 0x252616387bd005a) (w 0x4400b801b15ad 0x3a41af49619422 0x3a456b497981e6 0x1b9c04a499381e6)) (q (w 0x14a42998016812b 0x266e128873e932f 0x103c36a899f8c96 0x294424a849b1347) (w 0x99c15049a789f2 0x84412181d29353 0x90e0f285f715de 0x1c6c3de83250589))) (q (q (w 0x704626471b8dae 0x26d61b38496935b 0x26e6146862b18b5 0x2926234860907b1) (w 0x186411b83fd1575 0x260a545c5830b0e 0x1e1a5a6c97b0712 0x12a425384810716)) (q (w 0x262432989829813 0x25e41b083d69863 0xb1a626c0e901e6 0x31ee1548c5b837e) (w 0x31f64c485d11301 0x31fe2e885dd137d 0x32062df85d11405 0x320e183830b11c9)))))) (q (q (q (q (q (w 0x27ea4cfc99f0e75 0x15a2642c6e10dc6 0xd7a643c53308b6 0x126c5358c89890e) (w 0x1b8c37289809917 0x124c207899e991b 0x13e45298713191f 0x25ec2eb89809923)) (q (w 0xb3c19b8ad49927 0x17c452182130422 0x25264ac1e30cca 0x20bc51d872d1762) (w 0x1b9c4dc862b10a2 0x53460e81509763 0x200204bc151012e 0x21c260ec0f301d2))) (q (q (w 0x1a4a64bc0f301d2 0x177422786fb10a6 0x271c14688a290a7 0x326e0f185b29933) (w 0x18a45144c9d8cca 0x2d5e2618b56993f 0x10f40594ca18302 0x99c13980a89947)) (q (w 0xaac01b82c2994b 0x1b1c3914bed97da 0x1b9c4178a3b0b06 0x2c9e59383c0994f) (w 0x1d0c39f82491599 0x32a63898760959b 0x2fb61558bed0589 0xf72655c50f15cd)))) (q (q (q (w 0x1a32656c4430892 0x2a943494caf8c5a 0xaac08e4aa58aae 0x1944285875c823b) (w 0x177c2ea89f89963 0x32d628785509967 0x32d265bc7170e7d 0x194c0e24cb589ba)) (q (w 0x32ee01d83809973 0x125265ec39707a5 0x104c39f4cbf81c2 0x330e1ca84ac9983) (w 0x1252662c5031519 0x5c40e4cc781c6 0x168a664ca170022 0x1d32665c5770ca6))) (q (q (w 0x160c49e43338666 0x532666c19f034a 0x1602667c88f0f62 0x26744d98cd18c56) (w 0x252669c35706ba 0x1c343934cd58e12 0x300a66cc30319af 0x1b1c35f865703ae)) (q (w 0x2f9e0818be683af 0x336e12c825d0e95 0x18643c588450c75 0x12ca66ec237108b) (w 0x1e343f64cdf8732 0x1fb61ab802506da 0x160a670c33f1951 0xbfc66b461d8c3a))))) (q (q (q (q (w 0x97412b81c499af 0x3396419886a99c7 0x1ad2673c3f506d9 0x15dc2c04ce98cca) (w 0x33b61ff8cdc99d7 0x33be30f861b0e91 0x96612c825b02a1 0x187212dc6ef18c1)) (q (w 0x8d4392461d8c32 0x120c65f42358c6e 0x2dae5b5872498c3 0x8d2678c03b06bd) (w 0x200a679c6371686 0x33d6008801b002e 0x1d843b286650f01 0x33e637781c499ef))) (q (q (w 0x1d2a678c1a719e1 0x1034284474b8e22 0x19ac5964cfb892e 0x33fe41f886a99fb) (w 0xc6c680c643151d 0x34165f6822e9a07 0xd82537c76914dd 0x212431c4d078036)) (q (w 0x18a435b4d098fae 0x19a40f485b29a17 0x340e3b48d029a1b 0x6c00880171099) (w 0x2ca42ab4d0f93ae 0x341659b8d049653 0x1d3e3a886bf0e9d 0x1d3a3a8c7170e81)))) (q (q (q (w 0x1b542494d1197a6 0x34561b583bc9a27 0x160268bc50312c1 0x120c66f4d1997c6) (w 0x346e34d873c99bf 0x347622b846312c1 0xd8438e82f5178d 0x1b7c08180fb162e)) (q (w 0x120c3b9876d0966 0x2fb258bc2a90e02 0x10341c04d1f85ea 0x33c690c495092e) (w 0x73c5b14d23801a 0x73a692cb51063a 0x16da693cb63178e 0x1c245ac4d298cd2))) (q (q (w 0x34b600883809a57 0x34be24a8497081a 0x19943ae86d30b65 0x16c2698c5ed0eda) (w 0x1994580875d0da6 0x34c63b685ed1a62 0x143e28b850f0fad 0x332650b801b1991)) (q (w 0x176a699c767151d 0x93c5b145db8bc2 0x34de31586929a6b 0x2aa69cc42908e1) (w 0x154269dc15902a6 0x69c1614d3d89ca 0x1b5c1634d3f8356 0x350e383875e9a83))))))) (q (q (q (q (q (q (w 0x351607080e30039 0x341a6a3c82f0b01 0x2ba683c3950736 0x2db42a94d49852a) (w 0x29726a6c6931a97 0x1c2c3914d4f8906 0x35160678d449aa3 0xf422bdc6250af5)) (q (w 0x1b7a6a9c3d9005e 0x3ec25983650eaa 0x355e06784969aab 0x120c1cd83c306c2) (w 0x9d433c4d599a9e 0x33066608d329ab7 0x1d226aec4d10e39 0x154a539c55114e6))) (q (q (w 0x357e1e984d9087a 0x2d726b0c7090e91 0x140c5294d638cd6 0x31b46934d658c82) (w 0x35a619d8c2a9acf 0x35ae07083130589 0x31b46b38d350e79 0x31aa69ac7670e26)) (q (w 0x2ee405980ab013a 0x35b63b686fc9acf 0x238a6b7c42d0cf5 0x35642594d7198c2) (w 0x18d42c04d738906 0xe026bac6e706d2 0x1141c94d77881e 0x35e642586628727)))) (q (q (q (w 0xd641ab83bb1321 0x2c401480ae9af7 0x35f60ed82ce8053 0x32726bfc5390965) (w 0x2b8c37d4c9d8be2 0x16c458085b29b03 0x361618387249b07 0x12c41d34d8792e6)) (q (w 0x48a258c053085e 0x14545ac4d89817a 0xbdc38e4d8b8972 0x209c43642f78eae) (w 0x363e1ba81ce9b1b 0x15526c8c375092d 0xb126c9c17f089a 0x34c1624d95954e))) (q (q (w 0x366606c810e9b2f 0x1c245d74d9b80ea 0x1c025d7c6f30ca6 0xd343474d9d8eea) (w 0xeb26cfc62b012a 0x1c245764da1885e 0x366c60e4aed8c56 0x1d406b810e9b47)) (q (w 0x1dd438489729b4b 0x1f6c52b870118c6 0x25ac4ba833106a6 0x2ff44b7885d17c2) (w 0x367414689730616 0x126a6d3cbfd12de 0x1c7c32786b30aca 0x1ddc63285689b53))))) (q (q (q (q (w 0x10bc2188da912e6 0xf4c2f783ad07be 0xa344b7846907b6 0x248c4744c6584ee) (w 0xf4a6d4c10b01e6 0x159c2af8ba30b5e 0x354a2afc22703da 0x1d842d585af0aba)) (q (w 0xb3c0f6855f0ebe 0x89c17a8ba912ea 0x36a44b98bad064a 0x259401d82fb18ca) (w 0xb1c3de82c5149a 0x307407b80f3021a 0x6440ca889b0216 0xaa40b0818b120a))) (q (q (w 0x1ddc39d455f92ba 0x25c416a855e8b5f 0x2414471889b1b4e 0x5840c58191032a) (w 0xacc6ca455f9b46 0x12ec57b4ba38552 0x295c07b89650a46 0xa341a987db146e)) (q (w 0x25d44b786ed0662 0x1dd43b5877712e2 0x226c0c5890502c2 0x2fac5d182fb032a) (w 0x172c37d4ba39246 0x2e8c6058c1c97d7 0x2e8e2af89630552 0x1cea632c4f90935)))) (q (q (q (w 0xb544b84d958c7a 0x2e8c4ae8d9d1b47 0x163e2c7899e9747 0x369e1548a4d1839) (w 0x158c27b864f17d1 0x7b45d8849b12de 0x73c07985d70076 0x89c6d382cf12d2)) (q (w 0xb141638325053a 0x2a9c15487bd175a 0x157c4b182d512ba 0x238c18581951136) (w 0xa765d189730322 0xa742afc70112e1 0x193e6128968853b 0x28ec631809512d6))) (q (q (w 0xd4c3ed87dd14ae 0x25bc3848331051a 0x2fa63b7877912ea 0xb1c6d4c03b039d) (w 0x2a9c6d3849b0f7a 0x25c416a895d0552 0xc2c14e856517d2 0x65448288e31136)) (q (w 0x25cc0b0818b0322 0x2524087429d9746 0x2574154895d154e 0x36ac5538da69b57) (w 0x36ae16a8aa792ba 0x1b746204dad853a 0x36c6605802f1b5f 0x226c0b58be90e01)))))) (q (q (q (q (q (w 0x18ac5b54be980de 0x24145f48d989b67 0x2a9c1838c1d01de 0x2e8c4b98dad12e2) (w 0x1245da429d853a 0x2e8e1b38c40954f 0x25ca5dac0d91839 0x1bd44ba87671372)) (q (w 0x17b4254896912de 0x25ac51b8855184a 0x153c1c4881f104a 0x5b423e84d9171a) (w 0x126c28a84b5089a 0x1c044b1889b092e 0x1d4037802f120a 0x3dc60e80ef12ca))) (q (q (w 0x1c0c5f4c5bb021e 0x259c5da8dab12e2 0x16ec3814dab853a 0x36d61c484a69b5b) (w 0x28f42a94db7946e 0x145407789049b73 0xa744b380f712ca 0x1bac1838db29b77)) (q (w 0x36f636484a89b67 0x1d9c4ba86f518a6 0x17b44b78db312e6 0x295c253838912d6) (w 0x207c4178a3b146e 0x1c042dd85511042 0x58407789050e06 0x13644b18969096a)))) (q (q (q (w 0x12541b3837706fe 0x36ac14e8967092e 0x25d26dfcdbb183a 0x12a44b986f50ece) (w 0x20bc51d8a371b66 0x112c2aa8821103e 0x31a44b94db3896a 0x25bc3b6877312ea)) (q (w 0x12d407789051b66 0xddc1bf896312d2 0x34643964db386ce 0x346637583070c56) (w 0x1d9c4b9862b1b0d 0x1bd42f6897512de 0x2894254896b0d7e 0x208440f8a3b146e))) (q (q (w 0x1bac4b384b50aa2 0x154453884a89b0f 0x353431589729b83 0x226c0cd828d0a0e) (w 0x10f4203801108b2 0x13640b0896712da 0x226c0c785089b87 0x154c4ba84510ece)) (q (w 0x28dc41f881f1996 0xeb425783df1022 0x1bdc6e183d30706 0x17cc302896b12de) (w 0x4340778d8712c6 0x1364242849d0016 0x1c0c2dd8db30936 0x259c0b0847d0e02))))) (q (q (q (q (w 0x1bdc1c48a809b0f 0x30944b1896b096a 0x13646c389690bfe 0xa744b38db30936) (w 0x36ec60e8dab02c2 0x1c0438185bb08fa 0x3dc4b24d879b7e 0x15525dacbb51b0e)) (q (w 0x25ba6c3c6fb1b1a 0x368a6d5c9690ba2 0x1b245ac4bb5976a 0x36ce2ee86fa9b47) (w 0x361e2ee844b1b0d 0x3446ddc06f021d 0x59c0b688e31136 0x58460e80ef120a))) (q (q (w 0x370e51b8a249b7f 0x1c026e2c5ed0e05 0x11443494dc78ee6 0x372e03583629b93) (w 0x3736146845116dd 0xe1e32a83870b45 0x14646e7c6530e9d 0x2db42ab4dd18662)) (q (w 0x13646e04dd38d22 0x375e25b8dd588fa 0x25945c88c410936 0x307407b86ed0076) (w 0xaa45f782c712ea 0xc7459b88e302f6 0xa744b3892312da 0x2574380897101b6)))) (q (q (q (w 0x16546d44dd9976a 0x1b7439e8c41049e 0x376416282cb0dae 0x16565da895d01b6) (w 0x1cf65da8c3b12b9 0x1b74163803b1839 0x1cf439b8a6b0936 0x2ed44ae80db0b2a)) (q (w 0xec2c981ce8b2b 0x30ee5f1872c8e7b 0x7b405685ed18d5 0xb3c005819b009e) (w 0x89c4a481cf01de 0x2eb41ef8407082a 0x4f428483251b4e 0x1cf4620849b090a))) (q (q (w 0xb144b3870317d2 0x36c15487bd058e 0x126c3788dd697d3 0xec4b285151882) (w 0x36fc60e80f7120a 0xb1c5f4897101de 0x36c14e89670552 0xa762ca8bb512ba)) (q (w 0x1ef436f858d039d 0x11c087458d858e 0x2ed63648dc08b2b 0xddc6c74be996b2) (w 0x31ae21e83d4983b 0x73a5aacb550e59 0x369e1638d8f8f7a 0x145437d8d8d0a9d))))))))) (q (q (q (q (q (q (q (q (w 0x15e45ca4da98de2 0x375e5fc8a249b7f 0x15526ecc6e11189 0x1bea6edc16f0a2a) (w 0x15e42cc4ddd90c6 0x378651b84a89bbf 0x1db46f1c5f90dfd 0x27413280a89bcb)) (q (w 0x37a637a8a2e9bcf 0x258c23e8c1d092d 0x25ac37b83890952 0xcf416784a703d2) (w 0x3846b58b450f7a 0x12e42a884e511c6 0xaa40c0892312da 0xa7445f82d312ba))) (q (q (w 0x35c26f5c821101a 0x35526b8c4d909ca 0x258c6ac8d4f0206 0x1db44b78d711942) (w 0x248c38084830e06 0x25c4169895d0552 0x1df414e88bf05c2 0x1c044b289630c0a)) (q (w 0x152c25c84c30e06 0xa7445f82e112e2 0x33c424c4d598e3e 0x241423e80f901fa) (w 0x1bd43848c530952 0x2b144b28deb12ea 0x139447180e1168a 0x221c6ac855109b2)))) (q (q (q (w 0x25740c0880d1042 0x356614e88bf05a6 0x2002569c27515a5 0x24140e580f901fa) (w 0x1af43738c6912d2 0x72c31b89689ae3 0x25ac400832b17ee 0x35a407c87491bd2)) (q (w 0x31a44098905111a 0xaa44af89210952 0x24126f5c7090dea 0x31a46f58ded81fa) (w 0x35c4392849508fa 0x356451d89750e12 0xbec5a284e109b6 0x25b44918d6b058a))) (q (q (w 0x2b144b284b90552 0x136427288e301c2 0xa7445f82d312ba 0x55401981449bd7) (w 0x1d94082880102ae 0x79c24a86d5090e 0x2d146f5833d059e 0x2b4c26c80e1158a)) (q (w 0x248c27288e31ad6 0xb4c4ae82a912da 0x125a0abc29d117e 0x125427a871d0b1a) (w 0x89c15482c5064a 0x25a40e5821d0e3e 0x35c26f5cb450dce 0x120c4b28def8972))))) (q (q (q (q (w 0xb1417d8b531bd6 0xb4c4ae82a9168a 0x37ae4ba829d117e 0x2d8c4b28def16a5) (w 0x238c19281030616 0x2dc07180e11002 0x87438f89751bd6 0x22fc169895d044e)) (q (w 0x38c4004deb853a 0x1b246c54def816e 0x12e437b8dc10d7a 0x3ec07c8965120a) (w 0x25bc3b6875e9b17 0x1cb4393862b0e0e 0x20040e589690dce 0x2d1416282fb1b16))) (q (q (w 0x7a40f3896b1bde 0x2b4c6f5833d059e 0xb4c4ae82a90302 0xa7445f82e112e2) (w 0x79e0ab8d591476 0x18ac4b7876d18b1 0x1b9c5a9872d12ea 0x2934117896905ea)) (q (w 0x2f1c07187bd175a 0x238c185871f0016 0x25b415489231ad6 0x25ac17a8dbe98b3) (w 0x1ef46c581cf045e 0x37bc4008b45058a 0x35ac471830b0302 0x31644b682a91246)))) (q (q (q (w 0x356451d815703ce 0xb4c4ae82e112e2 0x226a62cc29d117e 0x42413b80a30152) (w 0x1f943d1808506a6 0x1544060882b0262 0x66425c8327175a 0x3f40238965059e)) (q (w 0x31640818051009a 0x1ea438f81810a96 0x238c18581571ab2 0xaa449181e71ad6) (w 0x22fc169895d12da 0x32c4004085853a 0x1cdc56240a391c6 0xec2c641578e02))) (q (q (w 0x1bd46e0847d0932 0x1cdc398876712ea 0x1c04162815712ca 0x259425c82a9168a) (w 0x2144b9818102ae 0xb4c4ae82a9058a 0xa7445f82e112e2 0x22fc170855e83cf)) (q (w 0x307424d458d853a 0x7a45ee81d08f47 0xe0c1c4896b1ad2 0x1e8c4b1844b171a) (w 0x12e42c6877312de 0x79c26c815712ca 0x2d1416287bd166e 0xaa40c0892312da)))))) (q (q (q (q (q (w 0xb844b882d312ba 0x2144b9829d117e 0x22fc169895d1bde 0x7ac5ee41d1853a) (w 0x1ea61548c7683cf 0x11345eec0b11135 0x31663b98de2983b 0x2f7621e845117b9)) (q (w 0x228440f86c91bc1 0x2f72450c6f50aaa 0x30725ebc67f17ae 0x2a6c682896304ce) (w 0x2f5c4b7877318b2 0x12e45ec88a1087a 0x11c4b289050332 0x25b4081804d01fa))) (q (q (w 0x1ea40c0854b1246 0x2b74170897103a2 0x2574154808512e6 0x25d414e88bf05a6) (w 0x2144b987010ece 0xa7445f82e112e2 0x74621e86b2810b 0x200256ec05103d9)) (q (w 0x2f5e16780b700a2 0x360a18fc31f0aa1 0x109a5eec5e70af2 0x19641c284279132) (w 0x168a44cca57146e 0x31de2538c1d94f2 0x33425e4c6f31791 0x169a668c5770dce)))) (q (q (q (w 0xb3c0ea84a714f2 0x2f24555868c9a0b 0xd9c2494d598ca6 0x36fe24184929b17) (w 0x1ea46f1cdef0f79 0x142c491833f1626 0x25743b682a9010a 0x22fc170897105a6)) (q (w 0x2c5c4b24deb853a 0x15ec6f589050a2a 0x142c4918d311bca 0x25c4169895d010a) (w 0x2c5e14e88bf05c2 0xcfc3d482a91bc5 0xa7445f82d312ba 0x155c63589629bc7))) (q (q (w 0x1cb443f88271942 0x25a401d86e70c56 0x37bc52682c71292 0x2c0447185ab09ca) (w 0x2d7c0f683130eca 0x214285892312da 0x25cc58b896f0302 0x12e4167858d0ece)) (q (w 0x2f1c17d810112ca 0x1ea415480f91002 0x25741708971067e 0x378c14e88bf05a6) (w 0x15dc60a80949603 0x6bc373862b0b7a 0x1c1c52682c712d2 0xc944b5876501ba))))) (q (q (q (q (w 0x2c0411381e915a6 0x20045e382fb1bc6 0xcfc3d482cf01f2 0x257415480850a16) (w 0x25cc58b896f05a6 0xb844b8858d0ece 0x1cf2580c29d117e 0x37bc24b82c70f7a)) (q (w 0xb844b887030906 0x22fc169895d0552 0x145458bc965053a 0x40c0428b01120a) (w 0x2c04482851512ca 0x4044824b01810a 0x2c044ba8b910a32 0x2f5c5684085810a))) (q (q (w 0x124a580c2a916ea 0x121c4004b9186ea 0x2f5e6f78a4d092a 0x2f023d1c7a3058d) (w 0x1a425e0ca3715ca 0x7b260ac56b087a 0x1fc41df4c6b84ca 0x37ae51b84aa9bc7)) (q (w 0x22fc1698b0112b9 0x158424d4b01853a 0x2d144a48d6719e2 0x24146f7818d01f2) (w 0x1c243bc82a918a6 0x1dd44b9876f12ea 0x1ea404289670b1a 0xb844b882d312ba)))) (q (q (q (w 0x226c58b829d117e 0x21f452b88551372 0x15f42e9809510ea 0x25d4384877912de) (w 0x16343ba89730ede 0x21744b18b0105f6 0xaa416787a903da 0xb844b882d312ba)) (q (w 0x2144b3829d117e 0xb3c3d481ed0c9e 0x25c4169895d0552 0x193e14e88bf05c2) (w 0x16a258bc0dd1499 0x259448283310a46 0x2c5c40080fb01f2 0x21e44b48a9912c6))) (q (q (w 0x89c0f4832512d6 0x75417d864f043a 0xaa43d482cf1602 0x1dbc4ba82d312ba) (w 0x1dd44b9877912de 0x22fc17089710b1a 0x193e0428967053a 0x35c462e84d917ad)) (q (w 0x3e44b28905097a 0x2d1416282fb01f6 0xaa458b88010196 0x1dd44b9876f12ea) (w 0x257454c89630b1a 0x22fc170897105a6 0x2c060428967053a 0xaa45808def1759))))))) (q (q (q (q (q (q (w 0x16343ba82d312ba 0xa7445f82e112e2 0x2c06327808512ce 0x2a644b18bbd1bd9) (w 0x25ac6318889163e 0x25bc580805303ce 0x1dd44b987090ef2 0x1dbc4ba864f064e)) (q (w 0x22fc17089710b1a 0x79e0428967053a 0x2c040f3810312c9 0x2b2c6228d2683cf) (w 0x259407e890517b2 0x1c24169895d0206 0x1b9c327876f12ea 0x25bc0f389690c56))) (q (q (w 0x16343ba89730ef2 0xa7445f82e112e2 0x2a2580c08512ce 0x2245e3802b048a) (w 0x54c11788010f7a 0xcd46b480f902b2 0x2c04154892312da 0x21f442a89b91136)) (q (w 0x25ac42e89630ba6 0x1c2443a8a5718c6 0x1dbc4ba864f064e 0x79c4b482d312ba) (w 0x1de44b7877512e6 0x25c404289670b1a 0x54e14e88bf05c2 0x37404389491949)))) (q (q (q (w 0xd0c19288010326 0x349c4b282ef01f6 0x54c4828bd91596 0x258c2e989b91136) (w 0x2154631896b10ba 0xaa443a887d14ae 0x1de44b782d312ba 0x25cc3b789750e12)) (q (w 0xb844b8858d0eea 0x2144b3829d117e 0x79c4b4864f064e 0x28c16241539602) (w 0xaa417d830b178e 0x1dd44b982d312ba 0x22fc17089710b1a 0x2c040428967053a))) (q (q (w 0x28c0a987248147 0x79c4b486e70c56 0x25d44b789730e12 0x16343b787790eea) (w 0x2144b382e112e2 0x160a042c29d117e 0x3702051c5770b7a 0x28f4396415388fe)) (q (w 0x566270863116ae 0x334c0f3cce50df5 0x125214ec99d0ba2 0x2c422c6c4930072) (w 0xab4678464f80e6 0x1d8a44dc2cb058a 0x5b4414496b8cda 0x2c4623485689603))))) (q (q (q (q (w 0x2ef606f83770935 0x1d725ebc46f0add 0x14cc3b14c458cca 0x93c0e64ca58cd6) (w 0x359e283874099cb 0x6ce1ae83570365 0x2b126b8c6051ad9 0x103424b4ded8a0e)) (q (w 0x33ec24a4df1892a 0x37ce5e985a299f7 0x334a6fac06512bd 0x2f22669c99d0dce) (w 0xd741ac86531be6 0x120c2594df38e12 0x37e602984b29bef 0x18f42cc4dfb8906))) (q (q (w 0xa242258b0a9bfb 0x16044af8991105e 0xd5c2dd85f50be6 0x2c2e373862b06ba) (w 0x1d826ffc5231be5 0x165a6adc75d1ab6 0x1cdc1624e0186ea 0x380e620849b0dba)) (q (w 0x120c6624e0581b6 0x38260bf88289c0f 0x120c705c0d5159d 0x383e36a873e9c1b) (w 0x36c708c3750935 0x385624384949c27 0x364270bc2530c99 0x15e42cd4e19890e)))) (q (q (q (w 0x14a438c84d69c37 0x10ac21687629c3b 0x2d861848b609c3f 0x3886146844f0d21) (w 0xd526fcc4891bf1 0x334c4d94e238192 0x389659287de99a7 0x35ea713c6eb0365)) (q (w 0x28942e38a399472 0xd6c4c8844b096a 0x38a62fa87029af7 0x388a715ca750e9d) (w 0x3545624e2381b2 0x17ec1ba83d09c5b 0x1aba717c39508ae 0x14542a84e318cde))) (q (q (w 0x38d61d484b29c67 0x36fa71bc0db1589 0x31c4d64e3986ea 0x166c67285969c77) (w 0xf6a71ec6d919cb 0x14544844e3f88d2 0x7046094e419332 0xaa416f895f1c87)) (q (w 0x842722c2d512ee 0x32470c4e4783c6 0x391438189ae9c33 0x26dc2898d7a9c8b) (w 0x39266ce87671332 0x2f844cc85151af5 0x3bc4848dff136e 0x265437b8e491366)))))) (q (q (q (q (q (w 0x268438084970906 0x392e07983549bff 0x16ec6ff80c901b2 0x17e461285ff1356) (w 0xb644bb4dff9c8a 0x3646c886dd149a 0x257c70c80f306aa 0x37fc4d78e450c06)) (q (w 0x3641548a4c9c9b 0x1bec37289771c9f 0x12ac1aa8a3710c6 0x264425d80f301d2) (w 0x3dc4ca86f11c9a 0x39142dd835b06b2 0x39026ffcdff135e 0x1cea720c1950312))) (q (q (w 0x3916389863d0ed2 0x1c02726c1d50b4d 0x14542574e518ece 0xd64167833f1212) (w 0x136468c4e5386b6 0x1b74154849312ee 0x1bdc2d381d51ca6 0x20b44d08a3715ca)) (q (w 0x39444d98cd31616 0x26741ae835706b2 0x389c4bb4b0b8b76 0x26cc417895f1c0a) (w 0x35ec6f9883b155e 0x1c044ce83591996 0x26dc28986f50b76 0x35ee6ff87031616)))) (q (q (q (w 0x12d42258a390949 0x35ec4d085f31322 0x2c2c4db86f50a26 0xd6c1ac87030b76) (w 0x37ac4314a399bfe 0x12dc2e886fb1617 0x28e44d786f10dc6 0x37fc4ce835b06b2)) (q (w 0x35ee07789089473 0x3a41aa4df38a2a 0xb544bb81bf01e6 0x257c0f1807f0422) (w 0x16ec2eb85d91322 0x129451b88630df6 0xd6c1ac89a11be6 0x37ce25b86e30de2))) (q (q (w 0x1bc41ad83591bd5 0x37cc2df8ddd096e 0x37ce37886e3096e 0x3412713c76d0e01) (w 0x1c2419386d10546 0x1dcc4d986e71bd2 0x2034409888d0e02 0x389c4db8513168e)) (q (w 0x1bdc1ae835b06b2 0xd7630287028547 0xa8a682c4b51322 0x1bfa151cd051b5a) (w 0x37144d04d058ee6 0x26ac6f989af0546 0xa8e6ff899d1472 0x120c0818e23092d))))) (q (q (q (q (w 0xa8e15189951473 0x1bea6f9c0f71329 0x2b2c6bd4cff99fe 0x26ac669882d14ae) (w 0x2f843bc85bb136e 0x26cc6ff87010e06 0x265415189991b3a 0x1fc1ed4a399472)) (q (w 0x28e416a89ae9af7 0x37fe27b84929473 0x294a729c4f90925 0x392a72ac4f90ed6) (w 0x31042438c13037e 0x37d451c89770552 0x25e2151c2a31332 0xa8c4968c130076))) (q (q (w 0xb544bb4a398552 0xf8c2a24a399472 0x392e1bb89789beb 0x37ca72bc2a3125a) (w 0x266472b8991096a 0x2b2c5e68cd29be7 0x3bc4bc890906fe 0x36744d982a3125a)) (q (w 0x1c0c2dd80f7132a 0x1de44d58be1136e 0x28e44d78df30e02 0x2f3630387029213) (w 0x390a6f9c5f90e05 0x202c6694e438552 0x268437b8e490956 0xd645e685f51356)))) (q (q (q (w 0x3dc4ca890906b6 0x24b44bc837706fe 0x1c0c2dd87010546 0x227a1adca39135e) (w 0x129c1de8e4100be 0x20b441a8a370ff2 0x1bac1ad895f0366 0x1c0c08789770b76)) (q (w 0x264451c89af168a 0xdfc0178377133a 0x25e44ca8cf11c46 0xd6407b80f301d2) (w 0x24241518357125a 0xa8e2f68d048367 0x2d121adc53319f9 0x1b4108480b8382))) (q (q (w 0x17dc03b8210913f 0x1c603883d29213 0x1dc41ef845b1ac5 0x47619c811c925b) (w 0xce627f808d0289 0xb0a4afc26b0cf5 0x84a4c8c1c10556 0x16da4cec1df0526)) (q (w 0x9840ec49a18cca 0x2a0a51cc5a30b4e 0x79c2c04cd38af2 0xb1a0f3c6e30c56) (w 0xe1a67ec2a901c2 0x5bc44a43878b8e 0x60458c4d638306 0x8bc18b87509633)))))))) (q (q (q (q (q (q (q (w 0x5c00d885e9c47 0x5a720c8d30022 0x280a724c45508c2 0x2e0272bc5cb0bba) (w 0xbbc1174e5995be 0x396e39f873b04a2 0x82a72ec4b70aa1 0x35fa72fc0370056)) (q (w 0xc3c58144898912 0x5b42aa4b038e12 0x35c3de4d7f889a 0x334e2f58cd29cc3) (w 0x1fea546c4f71519 0x36944a4806b055a 0x16a44a04da5821e 0x68455785f51262))) (q (q (w 0x256443c894c8b53 0x301c53c84a69cc7 0xd744984e658712 0x31cc49c85131cca) (w 0xd760d08879129a 0x399e272830b16b1 0x129a734cd6b11bd 0x17d4735c5b70706)) (q (w 0xd744448941163e 0xbec49e8327145e 0x76c162880b059e 0x237c6b580e115a6) (w 0x251c0ce855109ca 0x144c37a84b90552 0xd7616e80850302 0xb3c27281db1cd1)))) (q (q (q (w 0x1af4193834516a6 0x28dc52b84a9145e 0xd74410881f1476 0x12e41548947033a) (w 0xb7404285130dea 0x1fec59b8bc686bb 0x1ea416780f903b6 0x28cc62983271202)) (q (w 0x28dc52b84a90d92 0x1bd41548947033a 0xb1405b87fa9cd3 0xb3c0ed8b37178e) (w 0xaa44a3819d0f52 0x25343428ccc9cdb 0x1d043b981c10c52 0x67459b8e5b0586))) (q (q (w 0x2841a94685928e 0x53404c81190256 0x1a1419d890102a2 0x20543d387990f62) (w 0x107425487c707ba 0x28cc65587070d72 0x1c002874d0e9e 0x25144948219042e)) (q (w 0x39b419386f50552 0x15541fb882d0fb6 0x39a440f855109b2 0x1bcc65c40078a26) (w 0x17d44a6893d1282 0x1c0c6e385bb0c02 0x2860d08889107a 0x3992095ce5f18f5))))) (q (q (q (q (w 0x24f44988941097a 0x180430585f50a46 0x40c45d8213126a 0x85e0d080f3008e) (w 0x17d44988e651281 0x1a10cc1a10c16 0x1bfc3ba89390142 0x24e2003c5230432)) (q (w 0x5a400384b91b3a 0x26b449a88bb127a 0x1fec07d80e9016e 0x55a003c12b042e) (w 0x12d445d893501b6 0x25042f989310986 0x22ea050c2fb10ce 0x1fec49880f30986))) (q (q (w 0xb1469380b70bfe 0x5bc28c80a1178e 0x36746e38939129a 0x28649082a90e06) (w 0x3a43fd80d71499 0x22ea095c2a901e6 0x866095815785ba 0x66c2268da51261)) (q (w 0x252401980ad112e 0x228406b843d168a 0x3cc07489350ff6 0x146416e88bb01ee) (w 0x237c0b28d9d1272 0x248405082191a4a 0xcf44808959000e 0xcec136827304ce)))) (q (q (q (w 0x1e19382a9043a 0x2fb410b82050e05 0x240416682c30686 0xb1405b87fb01fa) (w 0x1c59b8bc70552 0x8663a2819d128e 0xb0c56f81b91a69 0x6744a38007166e)) (q (w 0x36c0ab46858552 0x8644ac41579242 0x7040ab42198d0a 0x2cdc16282c30432) (w 0xaa44a3819d000e 0x55e07187fa800f 0x39b410cc2dd1241 0x4ae003812b1176))) (q (q (w 0x994019843d0159 0x2524450819b04de 0x2846058b37168a 0x2f1c73080d716a2) (w 0x1fec198816f0a32 0x3dc0748901126a 0x24e416e88bb01de 0xaa416787a90eea)) (q (w 0x4ac69a89591242 0x1c7368947033a 0x85c4ac40078e02 0x6740dc820515be) (w 0x240402887a9128e 0x99c578403381fa 0xcc5b1820b05de 0x67438182dd010a)))))) (q (q (q (q (q (w 0x1ea40288047128e 0x398a019c0b702ae 0x2860d0876f0ef2 0x28449e880b0431) (w 0xb1417d800712aa 0x30944a040a18552 0x2f8c666412b8142 0x1b9c2e9862b012a)) (q (w 0x2174498812b127a 0x253438480a11282 0x25543b7877912b2 0xaa416282fb000e) (w 0x2b7c3be40a18e02 0x6740fe8607059e 0x1e12095c219128e 0x78c3fd8a9d0af6))) (q (q (w 0xb140ce805103b6 0x2d140df880b0552 0x24d407d87fa82af 0x2564109835d008e) (w 0xb3c1778adf15aa 0xb7404281bf02ae 0x1ef44a3819d0256 0xaa416280a11272)) (q (w 0xcc0038955168a 0x112c59440338e02 0x1bdc1c485a68143 0x160a095c1a50342) (w 0x179c49e86e70c56 0x20bc572812b1282 0x12d46ed8821103e 0x112c2dd81a5033e)))) (q (q (q (w 0xcc07b88ba82af 0x11fc3858794833b 0x114403187970f7e 0x21440fc86930892) (w 0x20b4417865516ce 0x1bdc6668c03106e 0x2504373862b0512 0x2abc2f9893d1242)) (q (w 0x24d40ab89311532 0x253438185bb033a 0x68c0d087010eda 0x6940cf80050006) (w 0x1c4aa89451252 0xcc45d80ef1202 0xc5f089388007 0x1607789008007))) (q (q (w 0x169441f888b1596 0x1bd40d281a10ca6 0x17d4032892080c7 0x67607b893482af) (w 0x25340ab894100c6 0x1c0c38085bb0ef2 0xc4ac80331176 0x12031c00712aa)) (q (w 0x20fc4458bc90a32 0x6940d086530b4a 0x11f45d140058de6 0x68c41786d10b0e) (w 0x6720abc1a5033e 0x1b9c0ab883b0256 0x17e4302893d1262 0x22ec2dd8005129a))))) (q (q (q (q (w 0x1c4aa87090066 0x250437980631272 0x16381800312b2 0x17b4019c77d0e01) (w 0x18c00281578e06 0x2bfa001c0070006 0xb1417d849909b2 0x38c62d400581b6)) (q (w 0x18e16f8920800f 0x31ea0cec2e11175 0x3a43fd421781ae 0x35c62d421981e6) (w 0x304a10cc2a90432 0xac108435d8552 0x99c1064685837e 0x254410c819c8f0b))) (q (q (w 0xaa4003419d8006 0x25440ce80628433 0x142c61a40038006 0x3002031c6f10eca) (w 0x654058419d83d2 0x2a24254479588de 0x24c4302894c8f2f 0x6842d2812b0ca6)) (q (w 0x1cea3d3c5bb034a 0x1b74163489789f2 0x24a60e088691203 0x2e024a2c4831b21) (w 0xff41dd49478cca 0x2a7668885a49513 0x35b256ac6010e05 0x144c3a44af18c0e)))) (q (q (q (w 0x77c6944b678e12 0x300606d8ba49747 0x300e49e862b1999 0x35415d830f11bd) (w 0x1ba40cf81a30182 0xe9a62dc003124a 0x2532688c5b30862 0x181c49e8ccd0c56)) (q (w 0x249437485bb0c02 0x24843818ccd8006 0x24943748c029a4b 0x34445414c038006) (w 0xc16a89249a53 0x7941ce85b49adb 0x35b438189509b4b 0xb444924e638b76))) (q (q (w 0x20bc6928e698006 0x39b66b689509a4b 0xb444904d259a4a 0xc4928aaf1cdf) (w 0x39ce2fa8e6e9ce3 0x39c4498812b1282 0x20ec00189250e06 0x4ae6b689511a4a)) (q (w 0x349600182d31249 0xb3a095ce630255 0x94c3254d6d855e 0x209c4204e63882e) (w 0x12d422587a70aaa 0x16a449889410696 0xb44490860b0bea 0x144c3818003124a))))))) (q (q (q (q (q (q (w 0x39446e38959129a 0x4ac4aa8d9d1272 0x13e470788688257 0x1e9e21585728b53) (w 0x1e5a49cc3f709d5 0xb3c36d8afb0faa 0x25423eac513096e 0xc492812b05aa)) (q (w 0x1c163b687048257 0x25440018e731249 0x4ac37b89410de2 0x174c557893095f7) (w 0x248443d88311806 0x1afc49e82d1012a 0x1bdc4a08705129a 0x1bfc3b38955060e))) (q (q (w 0x254437a895915f6 0xc492812b0de2 0xe9c0e189088e0b 0xb3c15880530ff6) (w 0x19c424e81e319a6 0x25043828bdd0eb2 0x254457d86ff0dee 0x4ac37a89590de2)) (q (w 0x4ae00189251cde 0x1c167348bcd1241 0xaec2c380c11369 0x210c41d8793105e) (w 0x194c37983050b4a 0x24f44a089590dd6 0x1c0430085f50ece 0x6940cf81a30342)))) (q (q (q (w 0x1c144a68003124a 0x120c70588df0b76 0x349445d812b126a 0x67e00189251cde) (w 0xd9c26c8d191279 0x248424b84950c02 0x24940d28e6918b6 0x4ac49a84830006)) (q (w 0x25342dd8d251176 0x4ae0cf89550e0a 0x1f444198ccd1cdd 0x255400189250256) (w 0xe7368703033e 0x1ada095c3670b11 0x1d820cfc64108ca 0x2f4c5e441a18e0e))) (q (q (w 0x6960d988c28347 0x251a0d9c4171c2d 0x1dc464344178ed2 0x96e2df825a8d6f) (w 0x2672382c5bf19f1 0x64c19c47598be2 0x1fee2f88ba28673 0x332a421c4f31109)) (q (w 0x174c4dc48858b7a 0x1c6e389871a9177 0x330211ac6e70469 0x130c6c948c38e26) (w 0x24861f5892c91bf 0x2382492c6e91605 0x2c12148e18ee2 0x24b63b58c908487))))) (q (q (q (q (w 0x75a498c0db1915 0x321414e41d784f2 0xa7637b8bc084f3 0x2daa0f3c5d103cd) (w 0x8cc67949358dce 0x25062608d86927b 0x1e5a44cc51f1131 0x144c45047978dea)) (q (w 0x1e8e3de87a29143 0x11e23eac6f10fa9 0x151a23cc47b07be 0x21223dc54307d2) (w 0x1bcc442454385be 0x22162438d228a8f 0x2d9a461c7671185 0x1b412149478dea))) (q (q (w 0x75e2e481d68487 0x226249ec6e71279 0x1f445848998882 0x1b456b494d92e2) (w 0x1bcc54e495192e2 0xc746148ac892ab 0x5224acc50701c2 0x1fac1b6499d9cc6)) (q (w 0x1dac596436d8ffe 0x26d63b88bd68fd7 0x1d0a4dcc6071a09 0x12042554a9d881e) (w 0x2b2637b8389097a 0x83257dc6070dfd 0x164c1c04b038c02 0x18ac5aa4b678076)))) (q (q (q (w 0x1bdc5024b6b8896 0xe242d14ba38de2 0x35ba5ebc5771783 0x27d467a4bdd84d6) (w 0x30a638986de9807 0x316e321831b0e85 0x842642c04103b1 0x2072643c06903c2)) (q (w 0x155a645c0f501d6 0x12aa648c6fb1b1a 0x1252660c6f70712 0x35c6dd4ccb97f6) (w 0x36c6c78c12999b 0x33d61c0849899e7 0x33e628c851513bd 0x33e44878513123d))) (q (q (w 0x27dc2eb89c699f3 0x1d4c36f4c7f98fe 0x2dae3738b6a8ea7 0x129a429c62b10a5) (w 0x2d0c04a4d2394e2 0x30ee61d80a29687 0x2eea61ac4b71869 0x271a5ddc5b90c46)) (q (w 0x15b2692c451089a 0x1d9c59647a78f4e 0x95c13086909adf 0x29d653a8bc89b0f) (w 0x22126c6c3090e4d 0x1d3a4d6c0cf135a 0x18bc55d4bcf979e 0xc2c3858307fa)))))) (q (q (q (q (q (w 0x1c61bb80709b1f 0xc28d851f1575 0x119c22e80109b27 0x15541fb85509b77) (w 0x24e00180929c2f 0x2fda5e5c0031795 0xc5454bf78006 0x1e0e00187829517)) (q (w 0x1e1a3c6c0030f19 0xc00447878006 0x1f0e00187c28013 0x1f1204bc003012d) (w 0xc3e047c58006 0x86e001821a8f83 0x2aea604c0031811 0xc3f64abb8006))) (q (q (w 0x1fb626685408007 0x27da362c6c516fd 0x235a5bfca1915aa 0x39b66e38e6981ee) (w 0x39b44ed8c5913a1 0x124c1b3858916fe 0x27625bfc6c70d72 0x2dfc24189db1b8e)) (q (w 0x287c5e68a1a96ff 0x198451284d916fe 0x212c140823308a6 0x1efc6768abb1012) (w 0x155470b8689083a 0x9740d2861b0aa2 0x190c01d81d288a7 0x1ac410a83db0c7a)))) (q (q (q (w 0x3241af46618c12 0x121424a84930b1a 0x84c68e81e109e6 0x1fc57486090cc2) (w 0x78410946619432 0x12d462a480980d2 0x19863308ae99392 0xfcc10985eb133d)) (q (w 0x2aec03c81e309b2 0x1dfc4588a050aa6 0xa346e886890cb2 0x287c330867f0506) (w 0x5bc2a5874511ae 0x32ac517861b0ca2 0x6943a687110e0e 0xcc43a7825d04ee))) (q (q (w 0x18044f843f38a32 0x33b63818b7f8bea 0x154c55d83fb0b02 0x374434486590d06) (w 0x186c0b782830d0e 0x1c4436386b91956 0xcc43a7825d0e9a 0x138c2a94e6d8a32)) (q (w 0x39be706844511f2 0x12d411989d917ee 0x27dc4e3865d1516 0x182c46a8a1b1406) (w 0x16ec30385f50c02 0x114c1f98e6d0e06 0x209c3ee835304ba 0x1f4c3e78a371066))))) (w 0x28cc0b787cd0fa2 0x1ae46558a2f0e9e 0x14643a687110d8e 0x229c1a50662))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2804229396311583113222),(2,34896210689824454456684251940765106264),(3,99517749076101),(4,1823994134176776196),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(20,7674638256168252850309),(25,1144052860529279200),(39,113260906135695),(49,42374213557361993507322083172036567122),(50,1843241),(56,936859236700397701),(66,1376296),(73,47522051017481406482645614444041871364),(74,14020088513050473963580),(75,389300641935232441916208542080817074249745),(77,38884340957047103400135936313234882695),(80,2292169806060655839924442538180616),(81,107598678099293235598630948),(142,77078245219249011094184093),(149,107601666485343975293861924),(153,837758051981418645),(169,292183169190877666690479087648),(171,1144052860529205472),(172,2535588436701306430498064354770969),(206,1071984270167023791),(207,77380587593332632860598448),(208,1153061707239112827),(209,13245334269153927553118),(210,548888),(217,138554573168781),(226,108203214782563847118823462),(230,810742502202318980),(231,1026915284316102788),(232,9445818464107209556049),(233,1026919682631049348),(235,4538408008270983061545),(236,1324083581899038726),(243,309521584181328974942577557572),(246,1035923583082487942),(267,99517144965253),(268,12148088965),(269,1769972931565568044),(282,14020088513049668231213),(288,126034501461787381667758092),(289,8523422693281852891271),(300,10551960975468025610271),(301,13208413748962578186278),(316,76170738896019683243917379),(323,139654620700759),(334,124825649627337670391423046),(337,139104932995303),(374,126035017979635242799349786),(379,1157563659545428159),(393,8633927506343123763357),(395,9335106447525364908189),(399,2576168112700238546999185020272672),(409,115457101795695840444506143),(412,8301958157414907936913),(426,80273342496835),(429,9445881522748665897167),(430,12148048025),(431,887298196832829572),(432,896305396087570564),(433,950348591616016516),(434,124804368744580),(438,262470492037476336092465086468),(439,1459221259950268420),(448,1026932878649892996),(451,108203214796074095909396553),(457,12027664488512367419431),(467,963883583378350214),(468,1035941177416278150),(469,1035945575462789254),(470,1035945575865442438),(494,15053020595190753755202),(496,923326993851793540),(499,932334193106534532),(502,986377388634980484),(504,119860593524899),(505,34897276860020267605303698089564434612356766752792),(523,1148557009375518910),(531,562209947727087625842204203496954823041094),(553,520002801737783355326028967367119250645016),(572,1080987069898621072),(573,1144037465621446814),(580,140202431144134),(595,1540282755513507910),(598,1148536116574019782),(600,14966915271),(638,9445872500153832251552),(647,122408425186410819356295234),(669,9408830389920510238877),(673,1376377),(675,13208440776058035019846),(687,140748763627560),(701,15436906723),(710,14765670533),(711,5192923331761425261500518847054021),(714,87971199090823),(724,1153060607928795284),(727,9335178533710866424028),(749,1080989261941514281),(782,13134604256868827963428),(796,13429734148748914294828),(797,13429788193594314162220),(805,1080994217999302828),(806,1135039063399170220),(807,761196308493181061),(816,344406966219518254699207170195546329325657),(817,13503584177088541343790),(827,1144046262788341934),(828,1080995317645164718),(829,1144046262788145326),(830,1144045712428351662),(834,8560104494653659848837),(859,1148550411231920335),(866,1720444882952634419),(872,126035018231867610875183154),(898,13208413752811003355174),(909,1148555905836744852),(910,1144052860663316666),(917,12148039833),(919,9482765988852080984242),(926,1049447026616762533),(933,14093884494345342009403),(935,1720444884026638398),(936,1139540462862303419),(937,9482775003198496850098),(940,1085494515534733448),(961,1751936540138848260),(962,8560149533948669903012),(963,1787965337157812228),(964,8855464086055177527368),(965,14352044320389790793794),(966,1842008532686258180),(967,5213203265182545509298726564601992),(968,15385147574505182036028),(969,3547445),(970,72846082459332233862955144),(971,115465033918161135642280023),(972,3350799),(974,3481873),(977,8117472715475053248660),(978,3186971),(979,1153045214430617760),(980,12752167047),(981,3547421),(982,3383583),(984,3547423),(986,3252519),(988,3350823),(990,99517749108884),(991,14499618272979467206722),(992,1783483730447679532),(993,1819512527466643500),(994,1842030525603495980),(995,14794766178158820032578),(1002,7748727289404285895216090713956439),(1003,14942340130748496445506),(1004,129202415255684),(1010,3547457),(1011,3219821),(1013,1148557009174143198),(1014,8265145769249180598430),(1015,3318087),(1018,34156139297190099395354641),(1019,3481929),(1020,3514697),(1021,1085494517078286505),(1022,80273342496875),(1023,14610298737421724516418),(1024,756685010740740136),(1025,1026900988382969956),(1026,900800198816596040),(1027,1134987379439861884),(1028,1044931881915850887),(1029,125906229469332),(1031,127244128451353038138105881),(1033,3514711),(1038,1143994578694602878),(1043,3514721),(1044,106389641527148872540094481),(1047,3416421),(1048,3449189),(1049,3481957),(1052,2535603293493525574025291447631910),(1054,3449191),(1055,3481959),(1057,1153060609002791112),(1058,307042983687519092713074475052),(1059,1080944183911415920),(1062,963850593599782998),(1065,20771641897890264655780924660679835665),(1066,3481969),(1067,1035908187637710950),(1070,16711999689),(1071,684627416702812184),(1072,1008886589873487968),(1075,314470925933343354736590790688),(1076,139103322128532),(1080,810728206269186100),(1081,657604719426961424),(1083,98966314860596),(1084,38388006967746293205008422),(1089,38388007003775639510253630),(1090,125357748822163),(1099,1153060609606910177),(1100,124826276857160326758129737),(1101,887312492832915590),(1103,8560194566646207381639),(1104,38386973837479377283317791),(1117,13577366650332836864017),(1121,1148557009912176828),(1122,4464634540025644245065),(1135,12986944728737324933137),(1136,9408979020803848028308),(1140,9335065921724982919302),(1152,116010624778388),(1156,8523301078498788278405),(1157,711649014467035166),(1168,77078319244940828349309135),(1170,14020097521897922011165),(1172,9335083949318907175060),(1173,1026930674324283433),(1174,9408979020254294057170),(1175,1085493419378811016),(1176,8117382633035467374724),(1178,940942028867007175288410374204),(1180,12839492372788973019164),(1182,114861087508177387602190381),(1184,299617157098894243277373513760),(1186,125908511432852),(1187,14093884498193632993367),(1188,8412530547011919970441),(1190,9150490359409638965264),(1192,74960817064825511073480744),(1194,314470019275912684102266372134),(1196,140754468380829),(1199,1144046262788145329),(1200,1117012568181407864),(1205,9445881516150320775343),(1212,108312768225412),(1224,1031427681311695017),(1225,136349710581880),(1227,9408893443614701092999),(1229,9445872513899875238061),(1230,594282856124500891624589729940),(1231,77380587633869427754893516),(1232,9408924972660920205478),(1233,633901773527709959895014596805),(1235,9445872508401713160340),(1236,1080968925809049744),(1238,109963310866579),(1240,9482639885309171630216),(1242,77077913344508114605703313),(1244,139104932995241),(1298,103366958043230825345597513),(1299,103366958043227526810714191),(1300,76473782579684608089497653),(1301,99517413433477),(1302,846776247090651269),(1303,14093884498194169839678),(1304,6346436656813730635925),(1305,1720444882952806462),(1306,3023205),(1307,3383639),(1308,7261830582517546880698291272876038),(1309,3416445),(1310,3121505),(1311,2535603292888878138225496202870864),(1312,2535603292888878138225496202870816),(1313,1071984270166614182),(1314,115457101795695841719935038),(1315,1153061708313116883),(1316,8892344063958369771656),(1317,544759509646406076895413289100),(1318,1031423832416747653),(1319,16846127252),(1320,1153060608667254932),(1321,1153061709319864540),(1322,1724912746170286112),(1323,3383679),(1324,3137917),(1325,314474553190408551085338230815),(1326,115462211281029),(1327,138002199650437),(1328,3121521),(1329,2535603292889062664220725840937040),(1330,1148557009912430812),(1331,108203214782563847118823494),(1332,1071984270167023814),(1333,120960373399705),(1334,309519165702405850142901403680),(1335,1148557009375428796),(1336,2892119),(1337,2576168112700718175857000131002400),(1338,2576168111189302646921681460396064),(1339,140204713124072),(1340,2941271),(1341,140754200109225),(1342,8596867351469420511256),(1343,8707894651363880632489),(1344,2393564522011669832017055712854048),(1345,1044962122311188649),(1346,240188780625111996147993804832),(1347,14130642861308592652320),(1348,812121612837113087063264665670),(1350,123709152665801),(1351,1153061709319864508),(1352,6863004042621361627236),(1353,314470925933343354736590848032),(1354,1148557008301686972),(1355,8412724170455587283040),(1356,16711983305),(1357,140754200436937),(1358,9445872497405053149372),(1359,84122639171612),(1360,120960038019220),(1361,9445818456959310438560),(1362,4103816276144165773997616754870209056508084256),(1363,1044962122310688903),(1364,900804048113434676),(1365,3137905),(1366,3023207),(1367,16711753897),(1368,1116976830227611700),(1369,1143998427991883828),(1370,13171484234767120597040),(1371,1080948033208582196),(1372,15200554017583478210592),(1373,262470492037476332793191841836),(1374,12617949331),(1375,846786653983331405525146026057),(1376,7933005284632488460420),(1377,846776247359185044),(1378,14765711508),(1379,8560185559446818193543),(1380,12618036865012607426579),(1381,1720444885033213983),(1382,633901773306272447823716139170),(1383,139102315061396),(1384,12617949332),(1385,16040476847),(1386,16711983273),(1387,1116972980930379896),(1388,8855464059666629992472),(1389,139100368904340),(1390,126455515512999),(1391,1148546560659128482),(1392,127554691555464),(1393,3449209),(1394,3383655),(1395,14093884494344268505150),(1396,9150485864606105083993),(1397,140204712927420),(1398,2576175540341064627155385100779568),(1399,1040442026653720711),(1400,140204444623017),(1401,77379886544987041975279776),(1402,77380587593332631719485609),(1403,945889557857612051978576912446),(1404,98966247473193),(1405,140754200436905),(1406,139648245465214),(1407,38388007003775639376035900),(1408,106389641527148872540086289),(1409,9187509969790390550692),(1410,1017935026519163058),(1411,112713432014996),(1412,963849490866249769),(1413,13909376504717382402118),(1414,14020520860264573075516),(1415,2576175541550174941234547688718396),(1416,9445818456959444811977),(1417,77380661380303427791585442),(1418,1044961022799585444),(1419,1031423832416821381),(1420,86871619936289),(1421,99139185693987379016704070),(1422,14094467165),(1423,3449175),(1424,14130737436900499054674),(1425,115759001083088888255889478),(1426,3449161),(1427,2109610786955935926285395390889992),(1428,2109610786955935926285395525107720),(1429,2109610787560398836092710112460808),(1430,1153061709319880926),(1431,1148555359906676799),(1432,623994323983129723818510745796),(1433,76171182140357687318487176),(1434,11806488197315359408159),(1435,9335106447525834768546),(1436,9335106443127318438036),(1437,15827743316089602965536),(1438,13023964333070359429180),(1439,2535603292888472287334577115463712),(1440,11990861078954968186946),(1441,63145550647122476797166260155119534116),(1442,12148048020),(1443,103367843486943064869191750),(1444,9335097462319832735940),(1445,792358098925169008548015112224),(1446,8486403092793753395252),(1447,137454121795771),(1448,139100368904325),(1449,14020097521899197399100),(1450,2535588435190149223542019976560672),(1451,106389641527147772021833753),(1452,2535603292888472296343975930331168),(1453,9445818464106941382829),(1454,5192920853161189796119410466488524),(1455,1148555905367113890),(1456,14020088513050675388461),(1457,12617949348),(1458,15772049460),(1459,1049450876786745509),(1460,70730683680981960566825122),(1461,2535581005434293326934769056317472),(1462,3023201),(1463,2292179711696774792755625400336416),(1464,1157562001888608368),(1465,2924873),(1466,103366241173637),(1467,314470925933311828438882189343),(1468,900799097895395409),(1469,66497856775238581375606917),(1470,9335097462319832473764),(1471,1121524411662123108),(1472,1153061709319880894),(1473,14094073949),(1474,12080971801),(1475,1044961022799282309),(1476,1135033560404377661),(1477,1148555359906676895),(1478,29319919509905216216023072),(1479,125908846542981),(1480,125908847050953),(1481,137454121795731),(1482,16779067539),(1483,117659019165749),(1484,62870046267194771252543621),(1485,114852565098911132782731356),(1486,12654903335411828588624),(1487,53199193175658590463164552),(1488,7674552683927042113669),(1489,136354877857879),(1490,905316444572688532),(1491,11806425148020893155345),(1492,38388006850629059836379167),(1493,103367696007569365969592390),(1494,9298019300196190748820),(1495,314474553079800153585719427120),(1496,366468034729768109081692176401),(1497,14430011540),(1498,304568916554973918433905401888),(1499,1135017067729715261),(1500,125355601207437),(1501,631419243840446821342454792354),(1502,120959769223301),(1503,108203214782563847118676038),(1504,886400735498763035597200875593),(1505,812122821762932697843678453768),(1506,14429888645),(1507,12617949317),(1508,14093884496544566927454),(1509,2150128559605231334346751075393563),(1510,16712081577),(1511,314470926191642825358326612016),(1512,1153061709118423103),(1513,3137895),(1514,136905372795105),(1515,886400735498763035597402202185),(1516,139650795937950),(1517,1044962122512515238),(1518,1144046262788169905),(1519,117658348617861),(1520,17114800353),(1521,3121509),(1522,1013428127752904902),(1523,136353871331448),(1524,20771581045703950444968155034079952928),(1525,113643491687329514750935113),(1526,1026924081684324520),(1527,1153061709319389359),(1528,1144046262788087982),(1529,107900466719729889510457352),(1530,943345977527269471525785878569),(1531,314470321470415540720478142508),(1532,108203214755541698256355366),(1533,896315842521899142),(1534,136905372737737),(1535,103669226351078687398985736),(1536,905323042246492313),(1537,1026940575633997924),(1538,15200626083974682902576),(1539,13208332683068834390054),(1540,8052963399303364421297108674953220),(1541,815249399827603589),(1542,703177750965524787600768081940),(1543,886400735277397600362400391177),(1544,108203399286036679835312198),(1545,99517749035161),(1546,7464483874264993413778714647134256),(1547,9445818456958974943392),(1548,8486358055704008655001),(1549,905311496569036933),(1550,103669742959008987713650758),(1551,9372081014208897974367),(1552,115458654150789),(1553,13154549853),(1554,16711999717),(1555,103366241173657),(1556,1148557008368713906),(1557,127006345150639),(1558,3088727),(1559,1697908742471475270),(1560,8855473082259450224692),(1561,108206203191132585085124646),(1562,299617157098853710880727294034),(1563,936859236700323909),(1564,107601666485341776270606372),(1565,2535588436701712375976671587041316),(1566,11946737727),(1567,8855401035659521876039),(1568,115461875736729),(1569,2535603292889062655211326757535792),(1570,9445881521099398504670),(1571,124807187701924),(1572,124806717800596),(1573,118210654806169),(1574,8560194562797044039812),(1575,1080989263015518249),(1576,17181794424),(1577,1720444884831887391),(1578,136349710483542),(1579,111225861386506744800010288),(1580,139104932995301),(1581,9445872508950931742893),(1582,38388006981251043833643039),(1583,1135011021691650204),(1584,120960708944029),(1585,14093884496544566927422),(1586,139103322013844),(1587,38387896309791601807999007),(1588,4686035993059998187551),(1589,1035925232349929606),(1590,77380661434353220322762914),(1591,98966314582046),(1592,9150485846462082768921),(1593,16712081633),(1594,115459057290184191787065396),(1595,2393596711475411674350242604179526),(1596,14093884496545103724606),(1597,99517144924293),(1598,8855464075059792781364),(1599,1080989268317249641),(1600,1080990362527146085),(1601,98966516506685),(1602,1324083581899038729),(1603,1044928033289609351),(1604,950367834143244420),(1605,1144032513120829566),(1606,125356406153333),(1607,633901773896658357116427010258),(1608,2454463750953809599533818548191264),(1609,8412616116501197168692),(1610,9408924973760431595656),(1611,98966315237428),(1612,1080973871395962929),(1613,1071984270166999209),(1614,1148550411634622633),(1615,76473782579620835676889141),(1616,12987016787981905764377),(1617,6493974569610130817105),(1618,9445881516150522241214),(1619,126035128867289459990429732),(1620,1153061709319749822),(1621,14093884494344469831742),(1622,123314603042287727034376258),(1623,111225344864159682825683021),(1624,1153061709117513823),(1625,1117018059497611305),(1626,106390158035981287140098077),(1627,1153060607593251003),(1628,886403455877045606638934597670),(1629,1026932878649893029),(1630,7674777890300112208007),(1631,120960373399709),(1632,12618036865563303231561),(1633,1148536116574019785),(1634,139102315454665),(1635,120960373399685),(1636,1144034165945630846),(1637,8117513257767505510534),(1638,815239503753126021),(1639,14130629332913497563162),(1640,107599010140684363347304516),(1641,127008962560169),(1642,14020097521898996146236),(1643,1711436585662906427),(1644,14020088509750529450013),(1645,14093884496544902029359),(1646,307042983687519092713074475057),(1647,127008492937417),(1648,1153061709319749791),(1649,108203214755541699464142895),(1650,70126147164355531113824388),(1651,1459210814321369092),(1652,77380661380308928101482672),(1653,107598678076773038438522948),(1654,136900539891812),(1655,1720444884563615838),(1656,108312969494662),(1657,8412530547011920011396),(1658,68916889231294380517785732),(1659,631425591586668718407550746814),(1660,1144031963700273247),(1661,9298167939327006572692),(1662,12148048029),(1663,13245307245357341409368),(1664,9445881522748665594029),(1665,1148557009375109293),(1666,139104932995304),(1667,579421832775745762476176982148),(1668,2271899778577775274351287710793772),(1669,9445818460806795624557),(1670,1085495069049110703),(1671,981902380337037398),(1672,574474002033391393989526339718),(1673,16846127300),(1674,812120101569158100485777981445),(1675,9335169515515287289976),(1676,309519165813126866775161995317),(1677,77380587633869978248642737),(1678,9150670547930928717944),(1679,1130528863346401448),(1680,1026936177184374916),(1681,1589822351414583366),(1682,1080973868241920017),(1683,1026924081281597608),(1684,574474002033391393987513073798),(1685,2576175539736011349473519827648544),(1686,70730573144651400432124101),(1687,70730573144653599589597332),(1688,1148554810352263390),(1689,1148557009912430780),(1690,631425893781167081870488567970),(1691,111225787599528250737033264),(1692,8855446076609772716231),(1693,7674705809612907577480),(1694,106390084249006641569333277),(1695,12617949347),(1696,138000857333908),(1697,1153061708312854651),(1698,99515802632220),(1699,126034796825896133218549828),(1700,72845455265533976401526924),(1701,13614134027244725207072),(1702,2292179711696774801765023678332960),(1703,118210990350469),(1704,14020088509751603462235),(1705,1044949476249747589),(1706,636378257146731710388489994372),(1707,115461875736723),(1708,314473646385435442613838397520),(1709,77380661420845722727334094),(1710,1144052860663341242),(1711,7139955410738580356379543142645792),(1712,14093884498194169970782),(1713,86871083065377),(1714,1153061709319905485),(1715,1139548160517439645),(1716,127005539819679),(1717,8633891475896837357725),(1718,12752216230),(1719,1148557009912447198),(1720,140204444623049),(1721,8597182655676917653666),(1722,107599010100150317097787465),(1723,1067478469435760772),(1724,14462814868921438027822),(1725,8560226109437798326425),(1726,104465551450281),(1727,106389051217824415410806801),(1728,15532703510497325809752),(1729,1121527164670107874),(1730,14020088513050675347509),(1731,13577312602188096593959),(1732,119859250970779),(1733,14765670469),(1734,14020088513050675216429),(1735,32519705027659348935003224510071125509804759826468),(1736,125908175888532),(1737,2576128491667288936085707345477676),(1738,9445872513900143747292),(1739,846776247694631065),(1740,87971198992517),(1741,110511657263237),(1742,16980582625),(1743,940945655644529074519124279397),(1744,1035950524204638342),(1745,2535588431865492539137347690135584),(1746,8560329705973458739335),(1747,8412530547011919970436),(1748,2454458795566616722231602266636319),(1749,8855464068462723014696),(1750,2039913),(1751,107764287692953),(1752,815239503753060485),(1753,113643491687329515422023753),(1754,12618036868861905264713),(1755,15237474527328661594185),(1756,14056855885013754445856),(1757,8634089656273022886021),(1758,12618126954048994869335),(1759,14765711556),(1760,292183169190877665041144496160),(1761,124825391341390493196632137),(1762,16712081639),(1763,16980582641),(1764,111225344855152483302244369),(1765,63778253305456582278062212),(1766,279807093712985204193801535505),(1767,14093884491596093440062),(1768,14093884491596093464607),(1769,2292184663456931934276724996833312),(1770,547233272554991255436640575520),(1771,487341176321185540725606491530273262977062),(1772,4612231010613457510473),(1773,12986944725439730024479),(1774,15200662117170553880664),(1775,1062977070912282788),(1776,15237542081323072151634),(1777,124523196739434889154707464),(1778,140204444623077),(1779,52896666541324006669254792),(1780,14093884498192559169598),(1781,15237542078024470118470),(1782,139102650605716),(1783,815243901531111464),(1784,14094540948),(1785,16712081637),(1786,9371954918370355814558),(1787,14899929286),(1788,122060489285767),(1789,14899929223),(1790,9335137996365948010660),(1791,123709152665796),(1792,1062977070778040521),(1793,9482765972356721746068),(1794,1157564205609951385),(1795,139102650998985),(1796,106389641527148872540037137),(1797,139102315061401),(1798,139102650605721),(1799,1153060607593439420),(1800,125908846977172),(1801,1031445274437263513),(1802,14765162643),(1803,12986944728738331992096),(1804,125907571515539),(1805,1044962122512498852),(1806,9408852908469007302810),(1807,1153061706366836926),(1808,13577312605488242302993),(1809,626468995135826796303411855517),(1810,2695489),(1811,17114800369),(1812,16711999657),(1813,314470019017617729175188652064),(1814,120960708747417),(1815,1085493418707771593),(1816,77380144848956864486310063),(1817,106389051208817217095598111),(1818,69521425950599287018160262),(1819,120960708944025),(1820,125908847091913),(1821,1031423831812808851),(1822,70126147096801536703266948),(1823,8892375602350102446216),(1824,981897982155882520),(1825,125906229469337),(1826,1148557009375502556),(1827,1044962118485704840),(1828,8634089656273023344775),(1829,110514140364953),(1830,108205022599511867673821254),(1831,125906229338245),(1832,17114833145),(1833,139103322128580),(1834,140204713017569),(1835,1080990362527146057),(1836,77380661434355422365843618),(1837,633901773896631326170330546338),(1838,106389936675054052161806368),(1839,792726454291046533),(1840,815249400700018821),(1841,131957302001805),(1842,31133566520766339901628454),(1843,309521886338924840862032855069),(1844,136353871233048),(1845,846822926517796851447824580695),(1846,4259926953500926989395022736391752279772241951),(1847,479159614328358719859750753260680881184800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739443,get4 s2739443 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739443 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27642718e0d11f1 0x34945fb84b50aa6 0xa3c46a8a03138e 0x186c10d87c9034a) (w 0x383447947cd84ba 0x2aec25a84e313a6 0x196446789c10aa6 0x5bc3e68dd10d12)) (q (w 0x1d343888cab0c36 0xcc43a7825d034a 0x374450347cd8a32 0xda42c047cf9436) (w 0x1a0c5bf89c11576 0x32ac30d8dd10cb2 0x1d3438886c70d72 0x1464198874f04ba))) (q (q (w 0x1a0e30585f50b76 0xffc201813111f1 0xda44ec85811c1a 0x27dc4e38bf7096a) (w 0x20bc34188d51406 0x1f3441588210f56 0x17d4300860b0f9e 0x1d3c0b785bb0c0e)) (q (w 0x1b1c35c8cab145e 0xcc428c874d0e22 0x280a3e8c703034a 0x27623e9c6590cba) (w 0x280c5128a8b81ee 0x28dc34188d5138e 0x385c410881f105e 0x17d430587d31576)))) (q (q (q (w 0x8cc3e887030c0e 0x1d3c30d8a3304ba 0xaec0d287111956 0xb4c168808508a6) (w 0x1b14159816f05aa 0xcc428c874d0d72 0x27647378aba8fa3 0x27dc32f8a25036a)) (q (w 0x186c46a89c71406 0x209c3ed8a37034a 0x1a4a737c7d30fc6 0x6d42258abb0c5a) (w 0x2a4c32d8b7f1382 0x182c3e787d31cde 0x16ec30385f50c02 0x28bc3a7861b1466))) (q (q (w 0xaec0d287111956 0xb4c168808508a6 0x1ae436282b305aa 0x1f8442a85190e9a) (w 0x5bc19887d106a6 0xffc55d47d18e06 0x112c0da85530d26 0x17dc2f589c913f2)) (q (w 0x2a4c32d8659140a 0x1f8442a85bb0c36 0x1f4e1a987e3104e 0x11142c083ff0aa5) (w 0x197c0da8abb06d2 0x28144e489f90cba 0x28642f886090bfa 0x1f8c41788270fa6))))) (q (q (q (q (w 0x16ec30d83530fba 0x14641f98d7e8fa7 0x4c470688fa96ff 0x28941ff840313b6) (w 0x1eac4178a370b02 0x2dfc4158821103e 0x27244fc8bf706d2 0x17c430485fd140a)) (q (w 0x28cc0b78a19051e 0x69436386b91956 0x16ec5178a1f11ae 0x97430d821b0f92) (w 0x14643a687110e9e 0x78c10541318662 0x37444588a0500f2 0x9dc1198131051a))) (q (q (w 0x1b1c655874f0fa6 0xaec0d781a50e22 0xacc168808508a6 0xb543e882d311ae) (w 0x1464362874d0d72 0x264a098c33102de 0x9dc10a840380e6 0x8ec55d47d391ae)) (q (w 0x11342a980a50802 0x8ee02b807f1392 0xf5a200ca2518a9 0x3134257838306ee) (w 0x2b8420089c918aa 0x146432e865f0476 0x8ee46b81a50c36 0x852200c4031c8d)))) (q (q (q (w 0x286445880790536 0x100450286530476 0x1f8c51b879d104e 0x1f4c1a987db0fc2) (w 0x6bc3e888d70262 0xb4404284530576 0x5bc15982d505a6 0x32ac3a786c51466)) (q (w 0x14643a687110d72 0x2b144ed41318662 0x35fc2a984b509b2 0x1fc45889c9089a) (w 0x1f1c40c423b80f2 0xae409844019272 0x4a6094814c8807 0x10743c588171272))) (q (q (w 0x114e2a885551c2e 0x209c3ed87ad0c36 0x357c24d465f8fc6 0x12bc4e4838306ee) (w 0x3dc4c989db096a 0x1f8c413823b0cbe 0x17ac109423b8182 0x28144fc807903c6)) (q (w 0x374432c8d8f1162 0x32ac30d828d0d0e 0x1d3438886c70d72 0xcc43a7825d04ee) (w 0x12a44ed46878a32 0x9dc343866101ee 0x235c50f823b06a6 0xacc58f883105aa)))))) (q (q (q (q (q (w 0x1d3c3288a3302de 0x6940988cab145e 0xcc428c840305a6 0xb541f984528477) (w 0x1f7c3d7882306a6 0xacc16981a50476 0x28bc3a7861b02de 0x4c419885191956)) (q (w 0xfce16880848477 0x18044fb423b8476 0x243db81d888a7 0x54405a86618086) (w 0x2d40a64687829a 0x4643d2879e816b 0x10940a740c5818a 0x16243038452829f))) (q (q (w 0x11241fc83f50e06 0x18042c389f687eb 0x109638185bb0c0e 0x1a2434082410f85) (w 0x339a120c61b0cb6 0x1fa41208425076e 0x10741fa878b0fae 0x31409481270aa6)) (q (w 0x69430d8001029a 0x209c3ee8519016a 0xfd43ff40018fc6 0x4a43c38553083a) (w 0x30e05a861b0186 0x8c01282410849 0xfd41ee87d70f1a 0x53a011c61b083a)))) (q (q (q (w 0x205c3d2878b0232 0x33b2062c61b09d6 0xffc21285891ba2 0x8c2a980c507f6) (w 0x14640b780b50e9e 0x209c00080c30662 0x28bc3a787dd0fc6 0x8ec38886c71956)) (q (w 0x100c1f982d3034a 0x5bc098874d0d72 0x27da000c3310a32 0x16ec30386010b06) (w 0x8e11b82830e06 0x169a061c6830e05 0x271c004838d0d0e 0x17d430580251406))) (q (q (w 0x1c0c21285bb0c0e 0x97401187c30186 0x1d3c30d800106a6 0x69411d87110d8e) (w 0x100c1f982d105a6 0x2d4572874d0d72 0x14640b781310f5a 0x12d454540018662)) (q (w 0x181c30588d5138e 0x1f343e740238e06 0xa0c38185f50c16 0xcc428c8a2f0cfe) (w 0x1f9441383530046 0xcc40b78837106a 0xd4c7368022804b 0x9400087db103e))))) (q (q (q (q (w 0xb4c0d282d107e6 0x611d833102de 0x1554410882f0185 0x6940b786890506) (w 0x8e28c83310e9e 0x17d43058c3f1405 0x12745a387030c0e 0x385c09480c4804b)) (q (w 0x1ec440f80b50aa2 0x235205ac815146e 0x9438186071516 0x197c1a98023016a) (w 0x5bc16981a507e6 0x32ac517874f1466 0xcc428c874d0e22 0x6000823b0262))) (q (q (w 0x276a011c0d906c1 0x3dc4e940259cd2 0x2d638185f5119e 0x1bd416983f3004a) (w 0x600086ed0de6 0x15e40f185eb0b65 0x75403c820a804b 0x151c1d985868187)) (q (w 0x221c41786eb0aee 0x2742062c889107a 0x12d42dd80c501ee 0x31625a8a8b035e) (w 0x71208cc6071515 0x3dc4e888a50186 0x31408c828d0ca6 0x20f425a80b50de6)))) (q (q (q (w 0x181c2dd82771112 0x6bc09540b58c02 0x11fc105849319ba 0x301c51281d508fa) (w 0x27dc2bb82770232 0x1c7c2fa8a030c02 0x181c2a587010efa 0x22bc4fb80790dd6)) (q (w 0x35fc26c843f0896 0x2d42a885551c2e 0x221c41785190e8a 0x209c444883d163e) (w 0xb4c0d28353111a 0x1f941f986010c0e 0x5bc1988001111e 0xaec08b8002816b))) (q (q (w 0x18b438882a505da 0x1ecc2c185870436 0x11410581d9035e 0x194c03c81c503aa) (w 0x15dc2a3827d0506 0x271c64c86f30dd6 0x2d44e189c1137e 0x20f4443882f0f26)) (q (w 0xb441a982771112 0x18042fa86070b76 0x223c3f283f30c16 0xe0b783310002) (w 0x3ec081858d10bd 0x154c46484d90906 0x23542a3844b0712 0xc46788cd118e))))))) (q (q (q (q (q (q (w 0x181c2fa86010c16 0x209c444883d0a32 0x41f982d3111a 0xa9415d400382de) (w 0xe0018702816b 0x30e4e5844d1165 0x2ba4062c3771325 0x23ec26c80d50936)) (q (w 0x235c374892516a6 0x49e57488d68233 0x1fc21480c507b5 0xf5c0748cf08253) (w 0x4a603f81290257 0x4a409580f70759 0x1fc10a821303c6 0x9dc46b8809024e))) (q (q (w 0x3dc1d683d88253 0x1fc1ec412b91ae 0x129c4ed413191ae 0x4ac0988383072a) (w 0x202403f821303c6 0x10e4056412b91ae 0x18f471186b1011e 0x342c392413187be)) (q (w 0x287c3bd86e90e12 0x4c40e9414f8e8a 0x161c1d885a68263 0x20bc37585c10aee) (w 0x8ee444883d110e 0x4c4120c67d0d61 0x27e40de81c30c7a 0x2814379814f0476)))) (q (q (q (w 0x6bc0ea81e303b6 0x1e410a821315c2 0x35fc22588b11432 0x136421e812b1392) (w 0xacc09485510aaa 0x28ec28c854b0e8a 0x209c4448b1f110e 0xfcc1a98277111a)) (q (w 0xb5400188d71422 0x444787e505a6 0x2862094c16f0662 0x180c2fe89c90896) (w 0x1a1c05a821a8257 0x8dc1b5828f0f92 0x8ec67185830b0e 0x17c450286f30aee))) (q (q (w 0x1464225844d1432 0x20bc44787930f62 0x283c444883d110e 0x4ac4fc86eb0b76) (w 0x286434580a2816b 0x27242fb8609140a 0x1bac443882f016a 0x32e205ac12b13f2)) (q (w 0x82c50c86f303aa 0x17dc03f8609140a 0x45c17641318b76 0x1f9c10d863b0e1a) (w 0x1f243e587870b02 0x169c147838d0762 0x1bcc2bb81d519c6 0x17c403c8a050416))))) (q (q (q (q (w 0x11342228a191162 0x6dc09889c90896 0x2d40d782b50466 0x20bc09589f90dd6) (w 0x9dc444883d110e 0x74a05ac5bb141e 0x1d0c1258a511cbe 0x6bc0fe85830c52)) (q (w 0x1dfc37581310aee 0x17dc30489f9140a 0x136450f81270c06 0x2d42aa85530232) (w 0xc46b81290b76 0xb4c16883f3034a 0x209c1a9827705aa 0x1f944178a3b107a))) (q (q (w 0x223c4438889111a 0xcc43a282b30002 0x60b785190a96 0x15dc32985bd12a9) (w 0x1f043da81d88007 0x45e2258bce816b 0x1d3a08cc44b0d21 0x5c43041278a26)) (q (w 0x4a64f3801b0022 0x34f2095c78d07b9 0x1af46c0413182f6 0x103454e414f9046) (w 0x8de20383d283fb 0x2da211dc4bb0949 0xa962db828f8352 0x13a215acbf30b01)))) (q (q (q (w 0x167a176c78b102e 0x106c346438d8392 0x218c52b86590e92 0xc821fac86b10aa) (w 0x16d2201c21d044e 0x1ffa206c1e5074a 0x1d92212c5110a1a 0x36424d443995be)) (q (w 0x38c24c445386ee 0x13ae02583a689d3 0x162631286231935 0x36ba31dc5e50b65) (w 0x36c2ca82c51136 0x1b7c05d87d88cbf 0x18943138b75058a 0x19f606988d28177))) (q (q (w 0x43a340c0d511ed 0x3cc3ec4683816e 0x1c24522468781d2 0x1a2e15486de8d13) (w 0x1ac631286211c01 0x1bfa362c65315d9 0x3d43ec478b8c02 0x27123cec6830f1b)) (q (w 0x120c71a479f8d62 0x18cc55d47a59bf6 0x189c31088968f5b 0x1f060f682ce8f5f) (w 0x1e7608780d90f39 0x1f023e3cadd059d 0x261c3e0c7a90552 0x1e7e3cf89f48f93)))))) (q (q (q (q (q (w 0x1b7a3e5c3890775 0xaa431286270906 0x1f3e38487228f9b 0x1f4650a8d6711ed) (w 0x16623e9c62b0d1d 0x120436841fb83f6 0x205e1bf859c8fcf 0xa8240cc0650109)) (q (w 0x360a44bc3d908d6 0x1b7a459c6250c46 0x24e6312862708fa 0x14543b2833f122d) (w 0x255631186270a16 0xe601c80b906c1 0x22cc05cc5431421 0x29161548cf29167))) (q (q (w 0xa7c45985ed0171 0x261a459c2290446 0xd744694a8b85aa 0x81416a82e1130e) (w 0x22cc2fa8a11153b 0x27d4548859895bb 0x1894310822d0452 0xb2c33e88f69523)) (q (w 0x19f60bd8181130e 0x16264598add0b11 0x189c18383050fa1 0x16323e8c2fb0c42) (w 0x234a459c4f90906 0x2ba607b8add85c2 0x2a4244bca49112d 0xb5437d89870dc6)))) (q (q (q (w 0x2d1e0778adc95db 0xeb25b4cc390931 0x1b240314b7f80a6 0x1dac5068a15012a) (w 0x1d945a385410ee2 0xfac31186270ebe 0x219451d89d707de 0x1bbc37185bf0df6)) (q (w 0x2e92031c5891402 0x330434389c50d0a 0x58446982a91272 0x18c193835305c2) (w 0x275c16a898704ee 0x218c51b886f0fca 0x1bbc37185bf0df6 0x234a031c5891402))) (q (q (w 0x2d1c1a14bf381de 0xb3a5a3c22d0452 0x18c5a38c398552 0x2712031c2d5130e) (w 0x14c660849107ae 0x2ec49c86df0406 0x189c1548ad116c6 0x275c2c48a010c4a)) (q (w 0x218c51b806305f6 0x2a4437185bf0df6 0x280437782d5130e 0x8fc2c140638b12) (w 0x2ba403140bb8472 0x234c03f89c480c7 0x312a101c4bf0976 0xf9403f80730702))))) (q (q (q (q (w 0x80e56e820313ae 0x292211cc0eb0f19 0x30040ca82a116fe 0x12dc25d89e7138a) (w 0x8440df823913ae 0x15f410182e111a6 0xfac11482231522 0x18e54580630b12)) (q (w 0x80e2df85cb0f3d 0x234c343c2170d0d 0x1e3616a82e1130e 0x18c3cfc7031421) (w 0x1b162de86c480c7 0x24e603981bf0421 0xb0c16380d30649 0x245a548c22d0446))) (q (q (w 0x1ac44fa4add8662 0x1c0c05c46b18dc6 0x3dc2a0406380c6 0x2d1e1f783eb01de) (w 0x1d72600c3891bad 0x189c17088d3168e 0x285262ac54b0c46 0x31546284c998c56)) (q (w 0x1d9c64c89f498ab 0x1e345084c998c02 0x1aa414f860b0f1b 0x8a4111806318aa) (w 0x1aa43c6829e9937 0x8a4111806318aa 0x261c070849a9973 0xd4c2c087d106ce)))) (q (q (q (w 0x13943f2882f11ee 0x1b9c42d885109b2 0x28543498b6f0aee 0x18043b38c9913ea) (w 0x326c4e2844b1972 0x16ec2c48a0104ee 0x3154354829f141a 0x1f46114822300c6)) (q (w 0x63c1a9830b11ed 0x234c42d879d0fca 0x12d4261869313ae 0x32644e28a150896) (w 0x16ec13b860b0ece 0xa7c10482a1141a 0x1e3411482230d52 0x3154354829f0fa2))) (q (q (w 0x1e36114822300c6 0x1a0c076864f0fb1 0x234c48b88f70c9f 0x5840c0816f02f6) (w 0x189c5a387648f3b 0x1e34193854b0c46 0x8a414f82090f3a 0x18c62a86a90446)) (q (w 0xaa416989868fa3 0x1e743c68327059e 0x88c114829f0412 0x234c0318c550d52) (w 0xaa454842098fa2 0xb54170898711a6 0x1dac508829f040a 0x8a4111876f0d52)))))))) (q (q (q (q (q (q (q (w 0x1e3610489e700c6 0x279c0318a9d1031 0x8263c68c510412 0x88c14f86a90e01) (w 0x245a3c6c0630452 0x216e19887d18202 0x18ac50a87750f5d 0x213c08c868f13ce)) (q (w 0x16ec13b8bc115ca 0x15dc30589c50de6 0x2834329860113ea 0x285c031878d0c0e) (w 0x1ebe2c48a010412 0x279c08b85190fa1 0x216c3628a151b3a 0x283432987af13ae))) (q (q (w 0x182c30389f5138a 0x16ec13b878d0c02 0x82450b86f300c6 0x261a104c5891402) (w 0x150a372c6e50f9a 0x8245088063153a 0x14602883ac80c7 0x279c4e2846b07b2)) (q (w 0xfac24e84b70976 0x7fc10082a10b12 0x18c1148223053e 0x82457489d68413) (w 0x1e3607b89d68413 0x1ebe17088d30976 0x2a2c2418a5d0471 0x279c0288a488473)))) (q (q (q (w 0x16241f589d7096e 0x18c2a181ff0412 0x271411c87af138a 0x14617088d30f5e) (w 0x12602481ff03d9 0x30020ffc10303d9 0x2bb2104ca3715ca 0x1bbc03185430402)) (q (w 0x8e602885891402 0x8220fdc20103f5 0x75411c886312aa 0x28042e586ef00c6) (w 0x18840fd47af8b12 0x1d720fdc0630c4a 0x142c0fd829f0ee2 0x169c4fa86cd0476))) (q (q (w 0x88c51b8ae5180e 0x75411486230c4e 0xe242e586ef00c6 0x1ebc4f385891402) (w 0x8ec43182388477 0x27142e58ae913ae 0x150a11dc5891402 0x75460389f503f6)) (q (w 0x8e44318ae500c6 0x162450089c50b96 0x14c456e8a2e8f5f 0x22cc2598a150a16) (w 0x3ec0f087d90752 0x18c0ff848307d6 0x295c37782290b12 0x8ec50b823910c6))))) (q (q (q (q (w 0x162450089c50b96 0x2d2a0ffc7af13ae 0x15543bd84d90e8e 0x11340c186ad1922) (w 0x283414d88ad08e6 0x7ec4fa81c50ca6 0xf9431186270402 0x75413b862107d6)) (q (w 0x14437786f900c6 0x218c572886f0fca 0x7fc4f3886d104e 0x27142e582390dca) (w 0x8ec50b85891402 0x7fe2a187af13ae 0x2b9412d8383112d 0x754111823910c6))) (q (q (w 0x80c0ff82290092 0x162450080630402 0x8ee2a181fb13ea 0x1d8c390832706a5) (w 0x13241ff850b108a 0x16046488555047a 0xd9c21e86ab0b0e 0x269431183d707b2)) (q (w 0x1ac4028804904ee 0x21bc3f2857703fe 0x21b44138865105e 0xe0c37781c5083e) (w 0x8e44318ae504b6 0x7ec4fa82010406 0x7542c48a010a86 0x279c456818300c6)))) (q (q (q (w 0x8a4150867f0476 0x1b42298ca170446 0xba419485250946 0x2aec1a9881b05d6) (w 0x2a9426482fb0f7e 0x185c3138c910aaa 0x21bc3f28277134a 0x21ac42a886d104e)) (q (w 0x10f40e28657083e 0x1604316862f07b2 0x28543588865105e 0x7fc1eb836703ce) (w 0x96c1c182290092 0x279c11c886315ca 0x75410082030476 0xa6c50686ef00c6))) (q (q (w 0x27d42bb80510a62 0x1624500854303f6 0x6045f9891685d3 0x8ec4f382e902de) (w 0x211417f83528477 0x13241ff874717ee 0x16046488555047a 0xf641b3843d0b0e)) (q (w 0x9dc4d2818307ae 0x1ac402882290092 0x21bc3f2857703fe 0x21b44138865105e) (w 0x22b412d83830cba 0x7143298a0d0536 0x1bbc11c886315ca 0x18c0ea82010406)))))) (q (q (q (q (q (w 0x280411d81fb13ea 0x279a028c5430b12 0xe0c50680511492 0x2b940e2825b0ca6) (w 0x27d411d823910c6 0x150c10081fb0406 0x18c02481d503fe 0x162450086ef0452)) (q (w 0x14632b8aba8093 0x18c10080490f3d 0xa7c354870280c7 0x12450882290446) (w 0x124508870100c6 0x18e38487248093 0x207c3638ae51781 0x112c2e3855514ea))) (q (q (w 0x7ee28986530de6 0x1eda0ffca371981 0x1252100ca390012 0x1e92101c2c50dba) (w 0x38b447b42398a16 0x222211dc4d909ca 0x1b345e0423d901e 0x222458f883d144a)) (q (w 0x96e3798513128e 0x12d4174c5130a9d 0xd1c63142eb8896 0x213c44580950d1e) (w 0x20ec572883f1476 0xca638486530c56 0x60425a89551719 0xd1e4e283890896)))) (q (q (q (w 0x28fc40f86c91b85 0x22b21ffc4b50a9e 0xa3432f88f7030e 0x2d545b782fb0616) (w 0x43c03c88ac830f 0x36c0c381610306 0x22b403c879c830f 0x61c4c3441f8306)) (q (w 0x2d5428a8307122e 0x61e25a844b07fe 0xffe2c08b730775 0x136427286810935) (w 0x107c1ff8367030e 0xe2425a834711a6 0x112c2bb896d0b76 0x27d437389c5141a))) (q (q (w 0xd1e3858aba830f 0x124c26c8a3f19ae 0xd9c32a86570506 0x35d42c0868d0d26) (w 0x20944178a3b10aa 0x1e9428585551042 0x269430b83eb0906 0x28042bb87030b76)) (q (w 0x130c0c086e70896 0x35428444a3938a 0xd9c264c493092e 0x1554410882f0b02) (w 0xf9424187a50a16 0x1c0c2dd83ef07d6 0x1b9c4f38a010aee 0x27144f3844b142a))))) (q (q (q (q (w 0xecc35f8e4c8a4b 0x160439181af0416 0x28ec6538ae500f2 0x208440f88ad105e) (w 0x1246a68553051a 0x8ec373844b0aee 0x107c29287a50a16 0x61c4eb84a311a6)) (q (w 0x394464c89e7142a 0x28042dd83eb0ede 0x271430089f50bea 0x1c043038a0d0c16) (w 0x193a0c3c70312da 0x22b448b88f700f2 0x60c0b7817b11a6 0x7ea1d9c1610302))) (q (q (w 0x216c3a741fb896a 0x155440f841f94ae 0x112c32983eb0472 0x279c1d981fb13ae) (w 0x1c040c38a170eea 0x182c4e28607141a 0x1c0c4b685f51402 0x1e9407885448473)) (q (w 0x8e426184a391a6 0x279c1d981fb13ae 0x28041f783eb0eea 0x283430589c50bea) (w 0x1c0c4b687010c0e 0x1a3211cc187142e 0x20bc42a85810762 0x216c34488871116)))) (q (q (q (w 0xca42a38bd713ae 0x8e450a86e70c56 0x61c50b86f30ca6 0x27d44e28a0d0aee) (w 0x180430586071402 0x1c0c2dd896d0bea 0x8e640c89e6830f 0xbec1838d27130d)) (q (w 0x17e40c381ef0446 0x1c043b98a150e06 0x36240a343b3941a 0x33f401a832301de) (w 0x35424d873d0702 0x88c26c84e511ee 0x7bc1f783e5045a 0x285416e88d30c0a))) (q (q (w 0x1c043bc89e70ee6 0x1c0c0c38a0d0bf2 0x8b60778916828f 0xb74469814718ba) (w 0x1db450b81870766 0x1c043b98a150dce 0x1c0c50685f913ea 0xc8e16e8186828f)) (q (w 0xece28c80f1122d 0xc8c2514525942e 0x1db43bc814713ae 0x28342f686050e02) (w 0x51e38183ef07d6 0x208455d81b1194d 0x110c386870b03ae 0x353452085510892))))))) (q (q (q (q (q (q (w 0x18ac37389a50c2e 0x16046f0882c83af 0x126c24a836708fa 0x139447b85bb01aa) (w 0x1f62251c6e709b2 0x1ec0768c1b0d06 0x5ec456891711ee 0x14c60b0818302de)) (q (w 0x15dc2dd84a303ad 0x14c44aa862b0dee 0x1d9c50a832311a6 0x27d40a381870512) (w 0x17cc50089d70bfe 0x29ca251c7030e02 0x144c32986f7176a 0xbec5bb822c8b0f))) (q (q (w 0x14c42c384d90e82 0x285c3be832311a6 0x189c4eb87010946 0x61c144867f0c42) (w 0x17cc50081470a96 0x35cc4c344a38e06 0x1d941938a6d060e 0x14c411d81d70a16)) (q (w 0x1d9c50a82dd11a6 0x16ec4a586230c4e 0x17cc50081870512 0x1c0438185ff13ea) (w 0x1f220ebc1470946 0xbec433832705a2 0x207c2a884d90e82 0x18841148627083e)))) (q (q (q (w 0x19fc380877d03de 0xb7446985310a96 0x28040eb8a170ca6 0x1c0c0c381470be6) (w 0xb7446983b30946 0x61c25181d7142e 0xece0f783f283af 0xc9c22984d914d9)) (q (w 0x349c3e08a4505f6 0x8a411183b3130e 0x61c0a3828903de 0x1c0c2ff89f50be6) (w 0x75c25c88d30a62 0x1b7439b8a6a883f 0xddc39e8cf30596 0x261a251c0db1c0a))) (q (q (w 0x285438084a307e6 0x88c25c88d3083e 0x1c0c2ff818703de 0xc8c469878d03ae) (w 0x15045978a8483af 0x188c313849d12aa 0x1e342a583ef07d6 0x261c69380ef05f6)) (q (w 0x112c144822305a2 0x15f419188d3138a 0x75c0c381ef028e 0x5740a080ae87df) (w 0x2e046b78a8f0e76 0x188431186270ece 0x1bc1c040498092 0x136406a849b021e))))) (q (q (q (q (w 0xc8c46981d707ca 0xc1c0d7867c815f 0x2bc3968ca705f6 0x18ac34988511476) (w 0x23dc0248a150dce 0x5bc0bd88ad122e 0x1c0c2dd81610306 0xf9423881870512)) (q (w 0x112c1f5854b0cfe 0x15f40a381d7138a 0xecc5b286de8093 0x2be25a89d70906) (w 0x1894313804907de 0x1260eb89c5030e 0xc9c28582fb1509 0x1d9c5c08d6f151e))) (q (q (w 0x61c14486210c46 0x51c0eb89c50896 0xb1451888f68283 0xc9c54282fb0616) (w 0x261c15487c11522 0x7bc114822305a2 0x271422581870512 0xc8c469814703ae)) (q (w 0x1244fa87030bce 0x126a0aec141142a 0x23dc1c480d51636 0x136411d84e513ae) (w 0x1f8c59288270aae 0x8a638185bb0fbe 0x261c47b82a91b2d 0xd4c16882fb0616)))) (q (q (q (w 0x142c3b283270452 0x189c0a08a1502ba 0x112c0c382890c46 0x234c0a381d7138a) (w 0x27d42f38a010646 0x189c05787030092 0x75c4e281870c4a 0x1240b7822c8093)) (q (w 0x8b2024c32311a6 0x285c19188d30662 0x149459d41418092 0x194c4eb811910b2) (w 0x1c0c2dd8a0103f6 0x271422581870512 0xc8c469814703ae 0x2a120aec049142e))) (q (q (w 0x271422582890282 0x349c17d814703ae 0x5742f382d1130e 0x61c0f782230e06) (w 0x504289878c8283 0x12450b832311a6 0x18bc3168aba8093 0x189c05780488283)) (q (w 0x75c4e281870c4a 0x245c1918bf28093 0x2f22024c04902de 0x2f02057c6f31646) (w 0x2bc44486cd107a 0xe2432986f31792 0x7bc0248238828f 0xb845084049830e)))))) (q (q (q (q (q (w 0x1d2a0aec8d30092 0x136c65641878656 0xd1a0ebc5510aaa 0x14c1d342238e1a) (w 0x8b63848bc88453 0x18c439183f70d19 0x21ac42a88651476 0xcbc19587c28473)) (q (w 0xf2c1e2859e8477 0xd1e36385a48647 0x2e21d9c6531792 0x1a1c0ae40b98092) (w 0x1245088a8b0172 0x2e6225854e8093 0x576211841b0d21 0x1c921e5c5371369))) (q (q (w 0x1c3439243e58c6e 0xfbe3468a0a87d7 0xf9220fc28d0d25 0x7c40e243e58612) (w 0x128e077891083e3 0xfaa069c0d315b5 0x3bc48c42ff85fe 0x14c60f585b48a4b)) (q (w 0x161e0c581951129 0x1d3a199c7110665 0x19242ce45898cb6 0x1c44173874c8c2f) (w 0x17943328a6885cf 0x188e0c88aa28c43 0x26044c68e451311 0x14043114625931e)))) (q (q (q (w 0x6ac0d482ce8c47 0x15e4332863a8c4f 0x18be07988608c5b 0x18ee07480f3100d) (w 0x165a327c4a31195 0x17942cb467d8da6 0x1a1e32481cc8d03 0x1a02355c7070eb9)) (q (w 0x12411746818af2 0x26e024809a845f 0x1e3a358c04915e5 0x12418b46e58092) (w 0xc4e0248312862f 0x2d72388c0491661 0x12459c47218092 0x1e360248ade8e97))) (q (q (w 0x31b23c7c049166d 0x12464a479d8092 0x4602480108f3f 0x5a3d7c0491599) (w 0x12400d40178092 0x1f0602489968037 0x34b23e1c0491a5d 0x1246b547c98092)) (q (w 0x1f460248d348f9b 0x396a3ecc0491a0d 0x12472c47df8092 0x203e0248e488fc7) (w 0x10e240dc0491b75 0x12415244398092 0x126024828e854b 0x250a147c0e90c5d))))) (q (q (q (q (w 0x24fc4ad894f0c5a 0x4443848458352 0x225e07788dc90b7 0x10e2456c2890d25) (w 0x17dc1e848b395a6 0x23de2f889a091a7 0x245e03f86091c7d 0x251e00d801710b5)) (q (w 0x252e0d581a7058d 0x25563c7834112d5 0x386a4b5c3070e59 0x1fc524496d8bd6) (w 0x265e336878e930f 0x26962fe863d0b3d 0x224a459c7131165 0x22524e2c1850312))) (q (q (w 0x27164e288dd031e 0x29ba4ebc079021d 0xb3a4aac76912aa 0x182410949e783c2) (w 0x18ac2c549f58536 0x25b60e0896c8b17 0x35f2147c1bf051d 0xc4c5614a018f1a)) (q (w 0x2d32506c33d0f1a 0x8ba508c38319a6 0x2d8a50ac2930532 0xcd41174a178382) (w 0x15dc51c43358676 0x10bc218875c9463 0x10d42a04a41875a 0x299a537cca91702)))) (q (q (q (w 0x202c4f04a738ca2 0x37442f4a7592fe 0x21ca065c8b70196 0x1e403988a91c76) (w 0x2dc3174a8b80d2 0xaa41478217058e 0x11a430486b4851f 0xf4c30484768c5f)) (q (w 0xa643574a9187ae 0xb3a357c5f10cca 0x1b6c1674a9d83c6 0x2b0e05b8870954b) (w 0x2b3607c80fd10c1 0x2b6e07e80f910bd 0x318a56ec8b918f6 0x99c1054adf8d8e))) (q (q (w 0x2fc40124ae98f1e 0x116c2b74aed99a6 0x196c347456f8eee 0xe245ff84a495e7) (w 0x17f431e867c9637 0x93c117467d9b2a 0x2cc61fb83ba965f 0x2cde0d38b45124d)) (q (w 0x2ce607e80f915ad 0x16d25a3ca79180d 0x2d762fa8b4b9a22 0x1f7a5b2cbf10b65) (w 0x6cc01e4b73867a 0x2fce5b6869096ef 0x2ffe07785151235 0x2bea574c2c115d1))))))))) (q (q (q (q (q (q (q (q (w 0x1e3c5d64c018ef2 0x18ac4c04c51858a 0x31b60de8b7c98ab 0x27d264aca610129) (w 0x19a42d949f580fa 0x8bc5af811c9933 0x14540b78dc0823b 0xa4c0ee82129937)) (q (w 0x33760348ad69973 0x3042671c7771b29 0x17f42cc4c118ca6 0x2df41174ce78c7a) (w 0x33b61468a6c96fb 0x1fc4c38609158d 0x26446238b7c958f 0x84410a82650f1e))) (q (q (w 0x2f5a4c8c1c115c2 0x18ac1ff4a7994f2 0x2bca623c44b16fb 0x30043264af399b6) (w 0x166c2cc8251081e 0x7043008c490596 0xaac0dc822e9893 0x1eb266dc2c50596)) (q (w 0x39c43847ad8c62 0x13c427f801a99e7 0x342e3638d8e9a0f 0xd9233ac6750ec9) (w 0x2644673807300d2 0x34460e08e3b0bfa 0x25823f5c6710fd5 0x339a693c5290a66)))) (q (q (q (w 0x2f8450e4d2d8af2 0x10a41d64d2f93d2 0x151a69ac3d707b6 0x19c41d34d3d8712) (w 0x70c1bc859e9abf 0xe2c0954d6b8c06 0xde45bb8d6a8717 0x39c40e4b778386)) (q (w 0x1afc5ac4d6f81da 0x35f60d780a29ae7 0xd8253cca791449 0x17ac7234d7f80a6) (w 0xe2414e8de29b03 0x10cc1e94d898ca6 0x112c5ce8a249b2f 0x30763638c1c973b))) (q (q (w 0x144c0a38389144a 0x11442ab4daf8ca6 0x1ac448b4dbb82fe 0x13aa358c469130e) (w 0x11942b94dc388b6 0x3a407988049baf 0x69c0d4820c9bc7 0x386e5f88a829c03)) (q (w 0x155a711c4510d21 0xa346e4435186a2 0x38ee1988dce9c6b 0x20a2549c28d1525) (w 0x11441468bf30306 0x2bc60e84a49053 0x2be37a86530712 0x253a60ec3170e7d))))) (q (q (q (q (w 0x3782723c1a719ce 0x10d46544e498dea 0x2f02726c7130ebe 0x92c0e64bc18dee) (w 0x39662668960839b 0x1d3432d86591a15 0x166a685c3330e9e 0x2862343c5970d0e)) (q (w 0x166a72dc9f90ba6 0x2121bcc3790396 0x37f449f4e5f85b2 0x69c0d689230bb2) (w 0x313c6d54e698b76 0x78c0868212989f 0x2b8603f8ae09b57 0x19cc2d94e6d9266))) (q (q (w 0x26042ec895c9cdf 0x34b60e08d2c9ce3 0xece5728a570765 0x253a5b2cb650b69) (w 0x39a62ef81ef1cd2 0x6c00880171009 0x27dc2e289f09ce7 0xbc417782ce9ceb)) (q (w 0x190c3574e77942a 0x8bc0248e6e8d5f 0xdce1b98b489cdf 0x34343a18643045d) (w 0x1d0e39f86d30e2e 0x1e343358e590ec1 0x1cfc32186410fc6 0x1da43898953151e)))) (q (q (q (w 0x1a5634a87e29693 0x1a5272cc17311dd 0x343411746958c86 0x377a686c6d30e2e) (w 0x19e45c04ddf8bca 0x115429a85688cf3 0x63c60d8c968a6b 0x39ee204899e9cf3)) (q (w 0x19e273ec1930161 0x1bdc55f46799c9a 0x39fe1778320957f 0x22b273dce7b0e75) (w 0x19646024a35946a 0x2cea32cc4411132 0x46408b88590696 0x19cc0ce41178896))) (q (q (w 0x14632a80508233 0x16d20cec0d116f5 0x1ddc0cf434b8746 0xe8e3768d60833f) (w 0x188a3e7c6e10f9d 0x6341e546238eee 0xf2e0d68e46831b 0x315a59dc6f717ad)) (q (w 0x1b846d94b7b8b8a 0x1b1637986c497af 0x1a22194c5bd0651 0x1b8c5cd46898de6) (w 0x162e373858a980b 0x361208ec3130239 0x1ba44b54c578dd2 0x2e6e3738b9a92d7)))))) (q (q (q (q (q (w 0x336a5bbc07716ed 0x1a8434a4cdb9a7e 0x22860b788a08d2b 0x22ca104c6f70411) (w 0x60c6e648b3843a 0x1eb630c87ac9b0b 0xeca0a0c6190281 0x186c02843b38de6)) (q (w 0x31de37b8c7680a3 0x51a61ac6f11869 0x252c62841478b8e 0x36be37b8dae98a3) (w 0x2ba5cec4b51739 0x58c04b40af8b8e 0x58e30e8d8e812f 0xc7407085070405))) (q (q (w 0x2cee2e08b3a8407 0x36ba459c2251165 0x18146824d8f896a 0x36be0c7810e9a0b) (w 0x13be29584ef0ad1 0x2622295caaf1399 0x38ea6d9c9830546 0x10c41144dcd8a46)) (q (w 0xf62723c02519a6 0x265c3f14e8180d6 0x340c3b489531692 0x255629b8954932f) (w 0xb0c5478bed165d 0x2a3e1548bef0f3a 0x2cbe0bd8181116d 0xd0629f83410ce9)))) (q (q (q (w 0x360a33ace4f1325 0x2d262bc85e70ce2 0x216a5f6c1410b01 0x14cc29487c10036) (w 0x28540ed821290b7 0x2fbe56883150f1e 0x258a66dc78f19b5 0x175c4b44d039256)) (q (w 0x248a495c92b1a06 0xe741b04d039cd2 0x105c357878c9cd3 0x6b464e46af8ed2) (w 0x16fc4c146af8d5e 0x2a5c4f14e839302 0x3a160c586b0952f 0x2302743c5131bc1))) (q (q (w 0x3f440e4e8985c2 0x85e10b8afc9d17 0x3a3646685bf119d 0x32de3c78cb7045d) (w 0x3a3e49f85bf1285 0x16fe2eb85bf1381 0x16fc4df85cb13e1 0x3a4600d890a8b7f)) (q (w 0x6b44ad86650b65 0x13ac1524e938352 0xa9611386690eb2 0x16ec49f85d71cd9) (w 0x6c008836489d7 0x320473a4e95802e 0x39d6369873e9903 0xb3c36d82af1cdd))))) (q (q (q (q (w 0x24fa737c1e30f1a 0x2bb274bc94f0ba2 0xb547444aed84ea 0x26242e289829d13) (w 0x33ce0768cf29d33 0x32dc0ed8785059d 0x167c0d687350e72 0xc6c15481c10b36)) (q (w 0x17144e04735942e 0x2be40424785938e 0x11742b54af987e6 0x2fce5f985548ad7) (w 0x3a6e0668487159d 0x1ad274ecd9d12fd 0xdc24d4e9f8cd2 0x1c4c4cd8a529d43))) (q (q (w 0x3a8e0f4822e9337 0x3a962bc85e91629 0x8ba68bc4f31a2d 0x38a44c54ea784ce) (w 0x34a2754caf905a6 0x70c5c34d2983c6 0x3a247544eab8af2 0x1d243288e6a9d53)) (q (w 0x28dc2898e870d92 0x386c2d9474994ae 0xd941b08a829c37 0x6b41128e1a9507) (w 0x2bb40124e1b83c6 0x39ae202838095db 0x190466286d50b5d 0x314c2918dbc9d0f)))) (q (q (q (w 0xc9c55285b89b7b 0x1e5c51983830ca2 0x28dc52b84a9094e 0x3a2471488d68f2f) (w 0x21c2552caf91d52 0x141c60e4ea9819a 0x126c4d18a50983b 0x31c24d1c507159e)) (q (w 0x6c1af4acf897e 0xdfc1bd83f1002e 0x6c1b1849886f7 0xfc400b80110f92) (w 0x1bd40f187488f93 0xe2a638c5f10e93 0xe2e1e083bf06d2 0x26fa1e0c5230f2d))) (q (q (w 0x176e2ed89c70baa 0x25ea57bc6f515ed 0x38444d14ead90ba 0xf8c2a049a38a0e) (w 0x140c4a3454187be 0xbcc1904eaf89e6 0x3ac60a0868e85e7 0x21821e0c3c110c5)) (q (w 0x26a2759c0c901b2 0xb3c0ca820b17b2 0x319436e810f0076 0x264c06c858d00e6) (w 0x20640f184f905aa 0x27aa4d4caa501de 0x26a64d48eb585aa 0x17743cb8c8d1bb9))))))) (q (q (q (q (q (q (w 0x31944bd852306fe 0x3bc06c8453120e 0x13e440c81e3192e 0x263c4bf898b1312) (w 0x26a61438aa51352 0x2a0a66ec07319b9 0x11941f880170022 0x1ac42b987a71086)) (q (w 0x3a42f8877709f2 0x1d0c73b8daa8d63 0x13e42f881e30d62 0xd7c72946b18eee) (w 0x4400d83f106c6 0x1e9c4218465002e 0x1ddc27c8aa30ae6 0xb544a986b08e87))) (q (q (w 0x3ad44d48aa51032 0x25fc35888189b57 0x2a944d48dab124e 0x36ae1c08e529353) (w 0x25fc73bce2907e5 0x124a4d4c9a91b3a 0xb3a75bc4f3090a 0x1b345b44eb98dba)) (q (w 0x265c4c54b6988fa 0x22c402e89c8932f 0x26e025809a80bb 0x6b41f884850dbd) (w 0x35dc24c4ebb8356 0xc8417886de9d7b 0x1214722899b0af6 0x1c4c20b8a6f09e6)))) (q (q (q (w 0x190c12286b285e3 0x1cfc60e82f08c87 0x29bc5c084f30cda 0x10ac32142f18e26) (w 0xb3c0ea8e648c87 0x19f438a837a94df 0x103c24d467d9b2a 0x294e3898a53133e)) (q (w 0xbc260ec4bb1379 0x190c59642f18f1a 0x3112321c66b0fc6 0x32ec1634d958a52) (w 0x319436e86410f46 0x1e8e27c886914a2 0x232a75fc6bd16d1 0xb544bf4ec185b6))) (q (q (w 0x13cc28181289d87 0x2854718822e9d8b 0x18f4369871718da 0x2cec4634e318bfa) (w 0x12ec4634ec7919e 0x19043e44ec9897e 0x42c765c84314a2 0x3b3e27c87431d9b)) (q (w 0x1e3472085291951 0x13e446d8d651336 0x1ac464383ac9953 0x261c2298af503a6) (w 0x32a476784690c12 0x33d2358c4f9093a 0x3874090800d019e 0xb8442f4121890a))))) (q (q (q (q (w 0x1f2400b801b01b6 0x35944aa81210022 0x316c65b822712b2 0x36c765412189f2) (w 0xb8446d47c989f2 0x48609087c91953 0x33242428a6b1951 0x1824317819f0cda)) (q (w 0x316c65b82930242 0x2b1c1b0412189f2 0x74c24284950192 0x62c4c384530a92) (w 0x74e56986b2833f 0x13e435b82d5131d 0x1b7400383808f93 0x13e453580db18ca))) (q (q (w 0x10ec04d83aa800f 0x1d8c2b7819704e6 0xfa41ef853312aa 0x316c65b866f08b6) (w 0x19bc35a85f11952 0x116c24e8cb70526 0xd6c4ad409b98b6 0x1f244ac80070136)) (q (w 0x65a04dc3df09f2 0xa4c14d87af062e 0x10bc4ad862f130e 0x2c4435b8535086a) (w 0x26e27c809b1546 0xd6e27c858d1b55 0x2f021d5ce310cf9 0x294a21acabf0d9a)))) (q (q (q (w 0x394a2b7c4f901b6 0x382c179462f86c6 0x2a542428e1d14d6 0xd7c24942f389f2) (w 0x291c5358e7e8cdf 0x15a40c8842d1c3e 0x4aa33ec5330f4e 0x3304564838708fe)) (q (w 0x1e1672b87848257 0x39ec529810b0ae5 0x3923d3c4f90e26 0x4e44d147af816e) (w 0x1b541ad44fd89fa 0x25561f883628f93 0x4e473f84030cf1 0x268e27c8a951336))) (q (q (w 0x2b1e105882f1af9 0x32da3f5c5330fd5 0x142c2534ca998b6 0x307625b8c1c9993) (w 0x33d64798175119d 0x138e22284e30aad 0x38ca178c92705e1 0x53c5404d7d82de)) (q (w 0x53e25b86f10aa2 0xf6a6d5c0db0935 0x1b247244e3180f6 0x1b240574e339792) (w 0x344c39f40af828e 0x344e69f8926828f 0x359a69fca571c65 0x299a4cec507133a)))))) (q (q (q (q (q (w 0x126a719c655071e 0x1b642ce4e4981aa 0x39fe5198abe9caf 0x36aa61ac47d1869) (w 0x2914162803b0e6e 0x36ae15480db1826 0x15542a884dd1959 0x1da44cd82f09d97)) (q (w 0x36c5f742f1931e 0x3b4607989309d9f 0x271c4c48ed388a6 0x25e424d4ed5929e) (w 0x391e72389829daf 0xdd403f860307b5 0x36dc63889829db3 0xbc62a5849d05e2))) (q (q (w 0x27c45b4cb690951 0x3b6e0d780db1b6a 0x1af43718abf13e1 0x3b6e3788edb1dbb) (w 0x17c407488091505 0x219476e86fa9013 0xa4c4048edb105e 0xaa44a58cdb1826)) (q (w 0x28dc17880db0432 0x136416a85430de2 0xbc60a584b70aa2 0x22345e08c530cc5) (w 0x28944088813107e 0x1efc3ac884b13e2 0x336c4f98a8b04aa 0x323437180db1296)))) (q (q (q (w 0x1bec35c86bb0d7a 0x150c37882f110c6 0x112c70b8107034a 0x12dc2aa844d087e) (w 0x1b8c10188f085e3 0x378443186fb191a 0x1bc4178847f09ba 0x2da2178c4b70aa2)) (q (w 0x218c0d7882f146e 0xaa437d8c1310ca 0x27dc4c48ab70dc6 0x24523acc4b70de2) (w 0xa4c40480ef1b6a 0x36c4a58cdb0432 0x244a404ca3718de 0x1bec37189f381de))) (q (q (w 0x1d64178880910c6 0x15542a8844b09b2 0xb542a184b70de2 0x1d6635e84a885e3) (w 0x208c51b8ae30df6 0x1bc41788809903e 0x80c63742f1896e 0x2a2e0bd82d5112e)) (q (w 0x39fa178c2f102de 0x31e25b4ca3714ae 0x1bec35c86bd1646 0x18941988b6910c6) (w 0x2844723814f09b2 0x127438f867f1a22 0x15f41d784b70de2 0x2adc405414f85aa))))) (q (q (q (q (w 0xb5450846259312 0x207c51b84a51c86 0x250422586bd0aaa 0xb540a789418c4a) (w 0xebc2a184b70de2 0x3444637414f85e2 0x53c16a894105aa 0xebc2a184b70de2)) (q (w 0x2a2c0b7814f85e2 0xe0c5c6414f829e 0xdd4301843d07ae 0x1bc43ac42f19db2) (w 0x25ec10c8de28eb3 0x150c0a782d51283 0x114c16a8c969423 0x2a2c61a8a6a9517))) (q (q (w 0x12dc51b87591422 0x28462298ed68eb3 0x323449f8ed3137d 0x1d6443186fb0dc6) (w 0x1d660a784b70de2 0x1d6426c88091cb9 0x202a3acc4b70de2 0xbc2404c97b1552)) (q (w 0xb543ac880900fe 0xbc60a78543096e 0x3cc00e81671215 0x1a0c06c80d501de) (w 0x1d660b0807f174a 0x5bc404c0ef1219 0x150c0a782f10eb2 0x186c59d89fe829f)))) (q (q (q (w 0x186430d83ee85e3 0x240c06d8cda87df 0x9846bc461b920e 0xbc459d8c070f7e) (w 0xeec010836e85e3 0xaa44594021877e 0xb5407789070c36 0x150c0a7850b0a2a)) (q (w 0x1d660778cf88c37 0x53e0a7849d0c36 0x264230dc6d906e5 0x30d461448b38c06) (w 0x53c466857b0dc6 0xc6c500878e93ff 0x1e341674a018552 0x2d8c4ff81b903c6))) (q (q (w 0x150c45e8a01142e 0x217a4ffc14f0552 0x2b6c45c4a8b819e 0x295c51b82191b7a) (w 0x150c25b86f115b7 0xb5446089ff11b6 0x2c6c4634b23829e 0x26441b3837500ae)) (q (w 0x23340e085fd134a 0x218c37d86bd0dc6 0x230425b86f11646 0x53c46a854305aa) (w 0x1af45908c789323 0x218c19386fb0d72 0x233c63881e3059e 0x12dc37888d51322)))))))) (q (q (q (q (q (q (w 0x27fc46d82a90a86 0x26460a782d51182 0x1b8c4d2cd3f1bb9 0x224403e88b3119a) (w 0x2bc32988c71052 0x1bea58dc4b70de2 0x23344318b218dc6 0x78c1678aed0f2e)) (q (w 0x264433f8b1b119e 0x230415489ff11b6 0x150c25b86f105aa 0x53c7444991829e) (w 0x2b7407e8a8a93ff 0x22e44ff8a8b8432 0x53c2a189910a2a 0x180c58a414f85c2))) (q (q (w 0x27fe07c8e8a9323 0x38641ba8e6907ad 0x3a62576ceab00fe 0x69c5764b1b85b6) (w 0x295c57b4b239d4a 0x39c1b04af7946e 0xa442db819b073a 0x77c49c821304d6)) (q (w 0x1fc5d2820319b6 0x171446a41df81b6 0x186c6624c35919e 0xf5c21483ad002e) (w 0xdd403f8ed91d6e 0x32043c28c350c37 0xa4c74f4c718b76 0x33c24a4c799952)))) (q (q (q (w 0x25e45524cc5890e 0x3aac69683cb0b2e 0x3a0a688c63d0af2 0x1fc767814f05aa) (w 0x3a3c2df85bb0a86 0x441b14d2d829e 0x34b41708e8c9af3 0x172c4bd4d2d829e)) (q (w 0x53c16a8ddd9306 0x378430d8e889bc3 0x34b40a785bb093a 0x76c1064de18a86) (w 0x285c18a878f142a 0x34b41e58de10382 0x19fc0a785bb0a86 0x285616a8c92862b))) (q (q (w 0x141c696c0ef0335 0x2a0c06c8453174a 0x13ac50a824313ea 0x16ec2a58aa501d2) (w 0x150c18a81e3029e 0x13ac0798a82942b 0x346a275c5bb01d2 0x2fbc5748d0d0d3e)) (q (w 0x11c5ec85b70426 0x1abc54180fd00a6 0x1a7e0f182a9059e 0x1a7c00a81ad1a51) (w 0x125a357c219135a 0x2fbc66d87fb078a 0x86434f8487019e 0x1fee17088bc8d3f))))) (q (q (q (q (w 0x86427586af0d3e 0x53c2dd849d142a 0xc546888543062a 0x53c2dd85430cfe) (w 0xdd439a8b1a862b 0x1274640878518e2 0xc540a785bb0a86 0x77c16a8c7c89d7)) (q (w 0x13ac2dd85430a96 0xc540a78e9718fe 0x77c1708ad883bf 0x2a920efc315029e) (w 0xc567528b230382 0x9466984310452 0x53c2dd84eb03be 0x15220a7c49d0a86))) (q (q (w 0x23842428e81072e 0x36c535818b11d2 0x13e45888aa308d2 0x1b2455f41df8eee) (w 0x295c51b8c530a46 0x1a7e27c8e8689d7 0x394a277c4ef1c81 0x35424a46af8db2)) (q (w 0x39ec4d185728e6b 0x1c4c3b58a530ade 0x121429d456f89f2 0xf6c02583d08a77) (w 0x1e1655988da8097 0x1bc47648cff1d8d 0x1d1c46248e18dc6 0x3b0a3a3c6e31676)))) (q (q (q (w 0x150c465814f051e 0x142c46249a3829e 0xf4c0ea8c32942b 0x247c69e890c94a7) (w 0x26c3584ae99232 0x14d427746b18eee 0x482277c69f08d2 0x48635887770136)) (q (w 0x3aea29ac0e310bd 0x4844ad87131aca 0x261a04dc7770136 0x2432358cb111b42) (w 0x218c57286b10e8e 0x244c07986e30df6 0x1d1e378849d0662 0x19044c3800712f5))) (q (q (w 0x1c1c25285af0706 0x13ac6298a3305aa 0x28dc27c86f10a46 0x3b32519c86314ae) (w 0x2da4285856908b6 0x62c3bb84f9121a 0xe5c0cf4b1b8e86 0x261c35881df15ea)) (q (w 0x2c6c30484691622 0x12744318a331206 0x1d143bb84f90a86 0x3b42519c7430316) (w 0x323449f8b1b8432 0x1d1c51986fb0dc6 0x1ddc27c85430de2 0x25ea3a3c7430316)))))) (q (q (q (q (q (w 0x13e449982d51636 0x540ef819e9467 0x261c3588af5072e 0x13e430484691622) (w 0x28cc0efc7430eee 0x150c24e87470976 0x13e427747478e8a 0xb5446044ef8eee)) (q (w 0x1bc437d886315b6 0x76c4fa4a338dc6 0x3a241018ca9032e 0x28cc7648aa309de) (w 0x26c3a388cd117a 0x268c27c85430eee 0x65e10b898e8137 0x268c2a1856f05aa))) (q (q (w 0x13f447042178136 0x19e450086510806 0x266c3f1878d133e 0x236c389876b152a) (w 0x150c10b88cd117a 0x85e04d89a309f2 0x58c05a823316f5 0xb5476a41638282)) (q (w 0x8ce52b8dcd09d6 0x13be3a280ef15d1 0x3b5c06d82d5120d 0x13bc22980ef1206) (w 0x1bec4318ae50466 0x3b5a119c6e30de2 0x114c64b80db1296 0x12ec27c82d51282)))) (q (q (q (w 0x2602119c4f90466 0x114c76b80db05aa 0x27ca277c93f137e 0x13bc25d80af0a46) (w 0x8ce27c823313ee 0x97c08a811302c5 0x22dc0b28151029a 0x38cc74483910406)) (q (w 0x20bc41e88550a8e 0x221c444888b0f62 0x148c6e68003111e 0x6940f786f10662) (w 0x15dc37188d511a2 0x22e45458e8882c7 0x85c11988cd02c6 0x26e4d185430136))) (q (q (w 0x2c440ef87c10d61 0x16fc74687770d3e 0x268c27c809b1902 0x4204dc543093a) (w 0x34520b1c45708c6 0xe4425341df80b6 0xe245648200842f 0x26e170809a8403)) (q (w 0xf2c27c83ab19c5 0x180c30d42338cfe 0xbcc1bd8c648723 0x13e454a876b0cfa) (w 0x1a3a1d5ce550c92 0xfc431743cb8506 0x32406c801706f6 0x1dac1d5867d05e6))))) (q (q (q (q (w 0x192432384f9152a 0x1bc44d242f39caa 0x8ce3bb82328757 0x13be32983890539) (w 0x8cc4de861b1195 0x13f62dd8c710b96 0x29d22b7cadf1781 0x15f4465897f01b6)) (q (w 0x53c2a1809b05aa 0x186e5e98bc08b7f 0x18be3c28929131d 0x2aa40e0890114d5) (w 0x12ec277467d92f6 0x161c1a48c1489df 0x194c277884f1c42 0x12ec05785230a16))) (q (q (w 0x2b9452b856e89df 0x186c631456f8ca6 0x218c37d86b90d76 0x189432984ef0ade) (w 0xbcc317867d0976 0x13f416a86f10722 0x8cc27c849d029e 0xe462a1809b0b7e)) (q (w 0x13be5c886d91321 0x148c27ec0fd1171 0x280442f88db015e 0x202c10c8a17019e) (w 0x7042778ec9118e 0xe4445e88d51182 0xb542df84f90466 0x26e170809b0a86)))) (q (w 0xf82119c76b0f4d 0x31941c8c37d01e6 0x260c06d8007110a 0x250c2a183af05aa) (w 0x26c0a789e3119e 0x9df 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,572010483016966175),(1,38387564200851427920691238),(2,34896210689824454456684251940765106264),(3,626466576952074130418507784345),(4,1823994134176776196),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,6653432566578965880628686281580614),(17,7342533808598675505286),(18,130857387729065),(20,7674638256168252850309),(25,1144052860529279200),(28,7342691439533838475398),(36,1040433780048076967),(37,1044949476249731207),(39,113260906135695),(40,279808000370424893023302664236),(46,9150485859658302169097),(49,14020097521899197530172),(50,1843241),(56,936859236700397701),(66,1376296),(73,47522051017481406482645614444041871364),(74,14020088513050473963580),(75,47522051017484428944849675546907615249),(77,1139537157682946135),(80,2292169806060655839924442538180616),(81,107598678099293235598630948),(87,38387564200847579227545673),(90,32038674249289998237229062),(92,106389641527148872808988745),(93,107598678058756990325727277),(97,9298059812248247607377),(98,1117003221728174200),(101,6678405983748827086872),(105,139100368904345),(139,2576145827361938038853908814176304),(140,1148545463832322223),(142,77075699505508196780597405),(144,42041723991981110760370947144819597336),(147,14093884489946423287870),(148,1008926177124515936),(149,2194789540082490747309707455685547314382109216396978208772),(152,12987070831177568550941),(153,837758051981418645),(160,279807395833728110513388732462),(163,1153060607593316540),(167,139096341880919),(169,292183169190877666690479087648),(171,1144052860529205472),(172,2535588436701306430498064354770969),(174,13577312602189103489072),(177,1085487370991116421),(195,1720444884563640379),(198,9408924968811890991249),(203,1144007224353341492),(206,66497856775238581711151237),(207,1557195827958684084233594252476466121305796438705493516441),(208,1153061707239112827),(209,13245334269153927553118),(210,548888),(217,138554573168781),(226,108203214782563847118823462),(230,851279296895164548),(231,1026915284316102788),(232,9445818464107209556049),(233,77380144848943668400619695),(235,67797767502730360792979215978949263392),(236,1324083581899038726),(239,812120101569158100485778120709),(243,309521584181328974942577557572),(246,1035923583082487942),(248,7261394825205866787613916289900581),(253,38387564200849228427763744),(254,1153060606586691772),(255,15237474524030059561033),(256,32704912723338460771323661121564106347157825568772),(257,16980025501),(260,1022569908321500267456127115302),(267,12618036868861905264647),(268,12148088965),(269,1769972931565568044),(273,309522188201359284755134529580),(276,117661570236615),(278,14093884498193834369118),(279,102266259734690),(281,9408979020254294057113),(282,14020088513049668231213),(283,8154384229017440518280),(284,933444573054567718107344601165),(285,1819524075560099884),(286,115759333165014060978397209),(288,5152328797761643523430703074508974),(289,8523422693281852891271),(300,10551960975468025610271),(301,314474552969101674194794111049),(316,76170738896019683243917379),(323,139654620700759),(327,1008905833675956320),(334,124825649627337670391423046),(337,139104932995303),(338,4888635188481643205678709427503273),(346,19275996696640531701773550594036367368),(371,14093884494344268259387),(372,106390158035981836896362576),(373,106390158108042179981795401),(374,262472305979671133941301526556),(376,3992146471252161624255490651304732565120294978),(377,1148557008570163353),(379,1157563659545428159),(383,1711436585663037499),(393,851279847053607069),(394,1044962122512539817),(395,1139514621251829917),(399,2576168112700238546999185020272672),(401,8707894637619850805385),(404,13245334270803194994789),(409,14093884494344268242975),(410,105014904504479),(412,8301958157414907936913),(416,1148555357825917087),(419,108203399286036679835312166),(421,8560329705973861367943),(424,106389051208817216626073649),(426,80273342496835),(429,9335079445721226248392),(430,12148048025),(431,887298196832829572),(432,896305396087570564),(433,950348591616016516),(434,124804368744580),(438,262470492037476336092465086468),(439,1459221259950268420),(441,9335097462319832735945),(444,8560320698774204096645),(445,125908712800453),(448,1026932878649892996),(451,108203214796074095909396553),(453,245448422574926069058715598029328151317532899547348996),(454,8707908163811694452869),(456,923346236379177106),(457,12027664488512367419431),(465,14093884498194371297374),(467,963883583378350214),(468,1035941177416278150),(469,2576165636216287407283723330846807),(470,1035945575865442438),(473,124826276857169123925016614),(480,933476611212150526610118467615),(485,13577312605488510992429),(494,15053020595190753755202),(496,923326993851793540),(498,14020088513050675290157),(499,932334193106534532),(501,14020088509751603200059),(502,986377388634980484),(503,1657456611449176144),(504,119860593524899),(505,1376309),(506,933445177517486532621052477519),(511,19275996696640531701773554442528407620),(512,2515281262251981717995589676318748),(513,103915929854108),(518,8560329705974398263431),(523,1148557009375518910),(527,13577312604388730732561),(530,119687567288493311217205314),(531,562209947727087625842204203496954823041094),(538,7261949422343466637973225424478281),(540,9408965508355497230498),(553,120959769190533),(572,1080987069898621072),(573,1144037465621446814),(580,140202431144134),(593,123155570753566),(595,1540282755513507910),(598,1148536116574019782),(600,14966915271),(612,76170591758966841065111705),(625,106389051190796770332639261),(628,990907379897245829),(629,124826276812124330484375583),(631,76473044619786443026931736),(638,83571943653400),(647,122408425186410819356295234),(658,131951663906846),(661,1144051205892194376),(664,1044962122311188615),(666,6678405983749633261592),(669,1148538865956675741),(672,1008928926440464542),(673,1376377),(675,13208440776058035019846),(687,140748763627560),(693,8302034753246746378385),(695,1022576860013929463193266626622),(701,15436906723),(708,14093884491595489198127),(709,107599010140684363212816420),(710,14765670533),(711,5192923331761425261500518847054021),(714,87971199090823),(724,1153060607928795284),(727,9335178533710866424028),(749,1080989268317118505),(779,9335083949869669654692),(782,13134604256868827963428),(784,1148550411634647238),(785,9335137992515777699993),(787,1556643),(790,1148550411634647206),(796,13429734148748914294828),(797,138548733837436),(801,77380661434357069821485218),(805,1080994217999302828),(806,1135039063399170220),(807,123151745007640),(812,314470925970209835031416348720),(815,103366241026201),(816,19948973304261589441044484),(817,13503584177088541343790),(823,8117513237424191357060),(826,1117018613817221240),(827,1144046262788341934),(828,77380661434356521609183406),(829,1144046262788145326),(830,69219120641142796929531956),(832,1085497268072390852),(833,87971199082632),(834,8560104494653659848837),(835,626467786025566774630070681732),(836,14093884498193834369086),(837,137454121795765),(842,9408979020804653916322),(853,1153061708313116795),(855,139103456469188),(859,1148550411231920335),(866,38388006967746293205024816),(872,126035018231867610875183154),(882,636377351706831180215142916232),(898,13208413752811003355174),(904,76171182117838041390874820),(909,1148555905836744852),(910,1144052860663316666),(912,633901471333153050184327495884),(917,12148039833),(919,9482765988852080984242),(922,120960373203097),(926,1049447026616762533),(929,139104395993248),(932,1022608598670418695775146672215),(933,1139510223205359764),(935,1720444884026638398),(936,1139540462862303419),(937,9482775003198496850098),(940,1144031963364728927),(961,1751936540138848260),(963,1787965337157812228),(964,8855464086055177527368),(965,140754200338601),(966,140200551743650),(967,1139514621721690274),(968,15385147574505182036028),(969,3547445),(970,72846082459332233862955144),(971,1022608294040697906403258073175),(972,3350799),(974,9445881522745175875746),(975,1148550411634155656),(977,633901773564562913993902325908),(978,1035949974515990728),(980,12752167047),(981,3547421),(982,309519165997544756919495245870),(983,810733705035423876),(984,3547423),(986,3252519),(988,3350823),(990,99517749108884),(991,14499618272979467206722),(992,1148541615004549255),(993,8412697197792869286036),(994,1842030525603495980),(995,1035932379846656168),(996,9335183030162929844424),(997,812120101642945084477869203524),(998,815249400767201437),(999,14020097521899533074524),(1000,77078356174455570609537186),(1001,111225787599531549473415216),(1002,7748727289404285895216090713956439),(1003,14942340130748496445506),(1004,65894390187793823386845316),(1007,77380587633858430155210914),(1009,9445881522748464136354),(1010,3547457),(1011,1032478869355459468289835941907),(1013,1148557008704381135),(1014,8265145769249180598430),(1015,3318087),(1018,34156139297190099395354641),(1019,3481929),(1020,3514697),(1021,10939990137),(1022,80273342496875),(1023,14610298737421724516418),(1024,756685010740740136),(1025,1026900988382969956),(1026,900800198816596040),(1027,1134987379439861884),(1028,109961431023646),(1029,125906229469332),(1031,1013429776953188487),(1033,3514711),(1035,1062975421308764293),(1036,1843368),(1037,1013429776952729733),(1038,1143994578694602878),(1043,3514721),(1044,34156213156237184156237841),(1047,3416421),(1048,3449189),(1049,3481957),(1052,2535603293493525574025291447631910),(1054,3449191),(1055,3481959),(1057,1153060609002791112),(1058,734156016010969188),(1059,1080944183911415920),(1062,963850593599782998),(1065,20771641897890264655780924660679835665),(1066,3481969),(1067,1035908187637710950),(1069,9408852910117267865652),(1070,16711999689),(1071,684627416702812184),(1072,1008886589873487968),(1075,314470925933343354736590790688),(1076,139103322128532),(1080,810728206269186100),(1081,657604719426961424),(1083,98966314860596),(1084,38388006967746293205008422),(1089,38388007003775639510253630),(1090,125357748822163),(1099,85772174868508),(1100,124826276857160326758129737),(1101,887312492832915590),(1103,8560194566646207381639),(1104,4685909892270431797279),(1110,13577312604388730732585),(1113,9335083936124767641736),(1117,13577366650332836864017),(1121,1148557009912176828),(1122,4464634540025644245065),(1129,8523332621290513662121),(1135,12986944728737324933137),(1140,9335065921724982919302),(1147,9408924972108949561510),(1152,116010624778388),(1156,8523301078498788278405),(1157,711649014467035166),(1163,8892344063958235553945),(1168,77078319244940828349309135),(1170,14020097521897922011165),(1173,1026930677478531177),(1174,9408979020254294057170),(1175,1085493419378811016),(1176,8117382633035467374724),(1178,940942028867007175288410374204),(1180,8560104494653659881605),(1182,114861087508177387602190381),(1186,125908511432852),(1187,981897982156111924),(1188,8412530547011919970441),(1189,12148039828),(1190,9150490359409638965264),(1192,74960817064825511073480744),(1194,65894242622850078675615876),(1196,140754468380829),(1199,1144046262788145329),(1200,1117012568181407864),(1205,1711436585126035509),(1206,1040457421158785193),(1212,108312768225412),(1219,8892344063958369771673),(1224,1031448572972048548),(1225,136349710581880),(1227,9408979024653212123188),(1229,1153061709319733421),(1230,626473226597592412882832957588),(1231,77380587633869427754893516),(1232,9408924972660920205478),(1235,9445872508401713160340),(1236,76776124638460726039216215),(1238,109963310866579),(1240,9482639885309171630216),(1242,77077913344508114605703313),(1244,139104932995241),(1250,725163654659670032),(1259,761196308224704657),(1267,104465551401095),(1273,125354594041886),(1279,139648648118398),(1280,9408978992213592973474),(1286,77076068471913219095765140),(1288,990902429812990100),(1290,8227792856207959187529),(1291,125906699329705),(1298,103366958043230825345597513),(1299,103366958043227526810714191),(1300,76473782579684608089497653),(1301,99517413433477),(1302,846776247090651269),(1303,14093884498194169839678),(1304,7261830582517546880699940540317702),(1306,13171484234767120597033),(1307,3383639),(1308,7261830582517546880698291272876038),(1309,3416445),(1310,3121505),(1311,2535603292888878138225496202870864),(1312,77380661420840224095264902),(1313,1071984270166614182),(1314,1026920232118329476),(1315,1153061708313116883),(1316,8892344063958369771656),(1317,544759509646406076895413289100),(1318,1031423832416747653),(1319,16846127252),(1320,1153060608667254932),(1321,59487172050283684179602609361300283490),(1322,1724912746170286112),(1323,3383679),(1324,3137917),(1325,314474553190408551085338230815),(1326,115462211281029),(1327,138002199650437),(1328,3121521),(1329,2535603292889062664220725840937040),(1330,1148557009912430812),(1331,108203214782563847118823494),(1332,1071984270167023814),(1333,120960373399705),(1334,309519165702405850142901403680),(1335,470471015927901549889426481225),(1336,2892119),(1337,108207678930658481849278534),(1339,140204713124072),(1340,19608344260406572546971165953113079881),(1341,140754200109225),(1342,8596867351469420511256),(1343,8707894651363880632489),(1344,2393564522011669832017055712854048),(1345,70126220694607953212260484),(1346,240188780625111996147993804832),(1347,14130642861308592652320),(1348,812121612837113087063264665670),(1350,123709152665801),(1351,77380661434349921250902178),(1352,4543769844176793034921651578470536),(1353,314470925933343354736590716945),(1354,1148557008301686972),(1355,8486529217774857560160),(1356,16711983305),(1357,140754200436937),(1358,127006345150633),(1359,84122639171612),(1360,120960038019220),(1362,15503622296),(1363,1044962122310688903),(1365,3137905),(1366,3023207),(1367,16711753897),(1368,1116976830227611700),(1369,1143998427991883828),(1370,13171484234767120597040),(1371,1080948033208582196),(1372,15200554017583478210592),(1373,262470492037476332793191841836),(1374,12617949331),(1375,103366958029716727928602697),(1376,7933005284632488460420),(1377,810729855536627764),(1378,14765711508),(1379,69289579402852891287114965495422181477),(1380,12618036865012607426579),(1381,1720444885033213983),(1382,123155973701728),(1383,1117002664724062233),(1384,12617949332),(1385,16040476847),(1386,16711983273),(1387,1116972980930379896),(1388,8855464059666629992472),(1390,6678482546592699367448),(1392,1044945625811280025),(1393,3449209),(1394,3383655),(1395,14093884494344268505150),(1397,140204712927420),(1398,70126220964845372874965145),(1399,1040442026653720711),(1400,140204444623017),(1401,7748791630851748451635522859499567),(1402,77380587593332631719485609),(1403,15237582613719718486078),(1404,12080971928),(1405,140754200436905),(1406,139648245465214),(1407,38388007003775639376035900),(1408,106389641527148872540086289),(1409,9187509969790390550692),(1410,1017935026519163058),(1411,112713432014996),(1412,963849490866249769),(1413,13909376504717382402118),(1414,14020520860264573075516),(1415,2576175541550174941234547688718396),(1416,9445818456959444811977),(1417,77380661380303427791585442),(1418,1044961022799585444),(1419,1031423832416821381),(1420,86871619936289),(1422,14094467165),(1423,3449175),(1424,13872496543862660833368),(1426,3449161),(1427,2109610786955935926285395390889992),(1428,2109610786955935926285395525107720),(1429,2109610787560398836092710112460808),(1430,1153061709319880926),(1431,85772108308513),(1432,812120101274010197505650245700),(1433,76171182140357687318487176),(1434,11806488197315359408159),(1435,10939957300),(1436,136350113235064),(1437,13208364209366677250121),(1438,13023964333070359429180),(1439,2535603292888472287334577115463712),(1440,11990861078954968186946),(1441,63145550647122476797166260155119534116),(1442,12148048020),(1443,12654930360857547841574),(1444,1148554809681158351),(1445,70126220951341722898841734),(1446,8486403092793753395252),(1447,137454121795771),(1448,139100368904325),(1449,14020097521899197399100),(1450,2535588435190149223542019976560672),(1451,106389641527147772021833753),(1452,2535603292888472296343975930331168),(1453,9445818464106941382829),(1454,616563963369094323334083297414),(1455,1148555905367113890),(1456,14020088513050675388461),(1457,12617949348),(1458,76775645027646455489609894),(1459,1049450876786745509),(1460,1022576859644949537476464681022),(1461,2535581005434293326934769056317472),(1462,3023201),(1463,2292179711696774792755625400336416),(1464,1157562001888608368),(1465,77380661434362018496241826),(1466,103366241173637),(1467,76171182104311845520310405),(1468,900799097895395409),(1470,170160459558577920281647429390062890565700),(1471,126458200178887),(1472,1153061709319880894),(1473,14094073949),(1474,12080971801),(1475,1044961022799282309),(1476,1135033560404377661),(1477,1148555359906676895),(1478,29319919509905216216023072),(1479,125908846542981),(1480,125908847050953),(1481,137454121795731),(1482,16779067539),(1483,117659019165749),(1484,62870046267194771252543621),(1485,14020088513050473963612),(1486,279805582297442758076450619465),(1487,53199193175658590463164552),(1488,7674552683927042113669),(1489,136354877857879),(1491,11806425148020893155345),(1492,38388006850629059836379167),(1493,103367696007569365969592390),(1494,9298019300196190748820),(1495,314474553079800153585719427120),(1496,366468034729768109081692176401),(1497,14430011540),(1498,304568916554973918433905401888),(1499,1135017067729715261),(1500,125355601207437),(1501,631419243840446821342454792354),(1502,120959769223301),(1503,108203214782563847118676038),(1504,108202919607636519910301769),(1505,812122821762932697843678453768),(1506,14429888645),(1507,12617949317),(1508,14093884496544566927454),(1509,2150128559605231334346751075393563),(1510,16712081577),(1511,314470926191642825358326612016),(1512,1153061709118423103),(1513,3137895),(1514,136905372795105),(1515,113643639274794003492175945),(1516,139650795937950),(1517,1044962122512515238),(1518,1144046262788169905),(1519,117658348617861),(1520,17114800353),(1521,3121509),(1522,1013428127752904902),(1523,136353871331448),(1524,20771581045703950444968155034079952928),(1525,113643491687329514750935113),(1526,3969690555134157295794631275832247299990831150),(1528,1144046262788087982),(1529,2292184663456931943283924251574304),(1530,943345977527269471525785878569),(1531,314470321470415540720478142508),(1532,108203214755541698256355366),(1533,896315842521899142),(1534,136905372737737),(1535,9150274177280133292119),(1536,136905372737705),(1537,1026940575633997924),(1538,114852565098913881561800796),(1539,13208332683068834390054),(1540,8052963399303364421297108674953220),(1541,815249399827603589),(1542,703177750965524787600768081940),(1543,886400735277397600362400391177),(1544,886403456061535570322036416582),(1545,99517749035161),(1547,9445818456958974943392),(1548,8486358055704008655001),(1549,905311496569036933),(1550,1008916275814670423),(1551,9372081014208897974367),(1552,115458654150789),(1553,13154549853),(1554,16711999717),(1555,103366241173657),(1556,1148557008368713906),(1557,127006345150639),(1558,3088727),(1559,1697908742471475270),(1560,8855473082259450224692),(1562,8855473066865884733464),(1563,936859236700323909),(1564,12752167078),(1565,2535588436701712375976671587041316),(1566,11946737727),(1567,8855401035659521876039),(1568,115461875736729),(1569,2535603292889062655211326757535792),(1570,9445881521099398504670),(1571,170160459558577920281647469926857583411268),(1572,76171514145718367237251220),(1573,118210654806169),(1574,8560194562797044039812),(1575,1080989266169765993),(1576,7047471485557815869588),(1577,1720444884831887391),(1578,8412526014271543156788),(1579,1711436586065690677),(1580,139104932995301),(1581,9445872508950931742893),(1582,38388006981251043833643039),(1583,1135011021691650204),(1584,120960708944029),(1586,139103322013844),(1587,38387896309791601807999007),(1588,4686035993059998187551),(1589,1035925232349929606),(1590,9335097462319832473769),(1591,98966314582046),(1593,16712081633),(1594,115459057290184191787065396),(1595,272378244514564324466952429638),(1596,42540427911504256962016693910248956066),(1597,99517144924293),(1598,8855464075059792781364),(1599,1080989268317249641),(1601,98966516506685),(1602,1324083581899038729),(1603,1044928033289609351),(1604,950367834143244420),(1605,1144032513120829566),(1606,125356406153333),(1607,633901773896658357116427010258),(1608,2454463750953809599533818548191264),(1609,8412616116501197168692),(1610,13614260143428863828028),(1611,98966315237428),(1612,8892375605650314879142),(1613,35666890761361410375696415),(1614,1148550411634622633),(1615,76473782579620835676889141),(1616,12987016787981905764377),(1617,6493974569610130817105),(1618,9445881516150522241214),(1619,126035128867289459990429732),(1620,77380587593326032837787810),(1621,14093884494344469831742),(1622,123314603042287727034376258),(1623,111225344864159682825683021),(1624,1153061709117513823),(1625,1117018059497611305),(1626,106390158035981287140098077),(1627,77380587498728999716487330),(1628,8892375574860163776647),(1629,1026932878649893029),(1630,7674777890300112208007),(1631,120960373399709),(1632,12618036865563303231561),(1633,1148536116574019785),(1634,14765432979),(1635,120960373399685),(1636,1540353674013499462),(1637,8117513257767505510534),(1638,815239503753126021),(1639,14130629332913497563162),(1640,107599010140684363347304516),(1641,127008962560169),(1642,14020097521898996146236),(1643,1711436585662906427),(1644,14020088509750529450013),(1646,9150346253019401756792),(1647,127008492937417),(1648,1153061709319749791),(1650,70126147164355531113824388),(1651,9335137994716478775460),(1652,77380661380308928101482672),(1653,107598678076773038438522948),(1654,309519165702405850142901272593),(1655,1720444884563615838),(1656,108312969494662),(1657,810735354369835060),(1658,8486204919017993150497),(1659,631425591586668718407550746814),(1660,1144031963700273247),(1661,9298167939327006572692),(1662,12148048029),(1664,9445881522748665594029),(1665,1139503075641204841),(1666,139104932995273),(1667,1013431426018943123),(1668,2271899778577775274351287710793772),(1669,2341919588871502902098812046483449289775921500833964130335),(1671,981902380337037398),(1673,12617801780),(1675,1139547059999326328),(1676,309519165813126866775161995317),(1678,9150670547930928717944),(1679,1130528863346401448),(1680,1026936177184374916),(1681,1589822351414583366),(1682,1080973868241920017),(1683,9408956494009484279928),(1685,2576175539736011349473519827648544),(1686,1008894837687263376),(1687,1121528257067221088),(1688,1148554810352263390),(1689,1148557009912430780),(1690,70126184003803232857030790),(1691,111225787599528250737033264),(1692,8855446076609772716231),(1693,7674705809612907577480),(1694,108203546837467422882717769),(1695,124826276857168573565173847),(1696,138000857333908),(1697,1153061708312854651),(1698,99515802632220),(1699,126034796825896133218549828),(1700,72845455265533976401526924),(1701,13614134027244725207072),(1702,2292179711696774801765023678332960),(1703,118210990350469),(1704,14020088509751603462235),(1705,1044949476249747589),(1706,636378257146731710388489994372),(1707,115461875736723),(1708,314473646385435442613838397520),(1709,77380661420845722727334094),(1710,1144052860663341242),(1711,77077839584549018143350918),(1712,14093884498194169970782),(1713,86871083065377),(1714,1153061709319905485),(1715,1139548160517439645),(1716,127005539819679),(1717,1062975419631083653),(1718,12752216230),(1719,1144001726795251838),(1720,140204444623049),(1721,2535595865248236584062326535585824),(1722,107599010100150317097787465),(1723,1067478469435760772),(1724,65894242622850079749456006),(1725,8560226109437798326425),(1726,12986944727638820446239),(1727,109412279795844),(1728,1040457419346706568),(1729,1121527164670107874),(1730,34156139369260889183813649),(1731,13577312602188096593959),(1732,2576145825548512375407572159111176),(1733,14765670469),(1734,14020088513050675216429),(1735,314470925970277394523921989705),(1736,125908175888532),(1737,2576128491667288936085707345477676),(1738,77380661420846272550281435),(1739,7674777890300112265352),(1740,87971198992517),(1741,110511657263237),(1742,16980582625),(1743,940945655644529074519124279397),(1744,1035950524204638342),(1745,2535588431865492539137347690135584),(1746,8560329705973458739335),(1747,8412530547011919970436),(1748,2454458795566616722231602266636319),(1749,9482765989948907913369),(1750,2039913),(1751,707149264069992584),(1752,815239503753060485),(1753,9335173996567811899444),(1754,12618036868861905264713),(1755,15237474527328661594185),(1756,14056855885013754445856),(1757,106389641527147773028409361),(1758,115465033918165533286129695),(1759,14765711556),(1760,292183169190877665041144496160),(1761,72846082630499809720066185),(1762,16712081639),(1763,16980582641),(1764,111225344855152483302244369),(1765,63778253305456582278062212),(1766,14093884491596093382687),(1767,14093884491596093440062),(1768,14093884491596093464607),(1769,2292184663456931934276724996833312),(1770,547233272554991255436640575520),(1771,9445818456959310471328),(1772,4612231010613457510473),(1773,12986944725439730024479),(1774,8486403092796035375156),(1775,1085497268072390820),(1778,140204444623077),(1779,52896666541324006669254792),(1780,14093884498192559169598),(1781,15237542078024470118470),(1782,139102650605716),(1783,815243901531111464),(1784,14094540948),(1785,16712081637),(1786,9371954918370355814558),(1787,14899929286),(1788,122060489285767),(1789,14899929223),(1790,9335137996365948010660),(1791,123709152665796),(1792,127555161366691),(1793,9482765972356721746068),(1794,1157564205609951385),(1795,139102650998985),(1796,106389641527148872540037137),(1797,139102315061401),(1798,139102650605721),(1799,1153060607593439420),(1800,125908846977172),(1801,1031445274437263513),(1802,14765162643),(1804,125907571515539),(1805,9372026980913873494179),(1806,9408852908469007302810),(1807,1153061706366836926),(1808,13577312605488242302993),(1809,111225344864159682556985361),(1810,2695489),(1811,17114800369),(1812,16711999657),(1813,314470019017617729175188652064),(1814,120960708747417),(1815,1085493418707771593),(1816,8560226109437798195345),(1817,886400735609443500039659511887),(1818,13577312604388730871825),(1819,120960708944025),(1820,125908847091913),(1821,14093884491596093440031),(1822,70126147096801536703266948),(1823,8892375602350102446216),(1824,981897982155882520),(1826,1148557009375502556),(1828,120959433679001),(1829,110514140364953),(1830,1153061709319626942),(1831,125906229338245),(1832,17114833145),(1833,139103322128580),(1834,140204713017569),(1835,1062975420302393508),(1836,1008892084880678937),(1837,9150666049822886010953),(1839,11275280437),(1840,815249400700018821),(1841,131957302001805),(1842,31133566520766339901628454),(1843,309521886338924840862032855069),(1845,1026935627428962436),(1846,1044928033222500424),(1847,9408884439710558396578),(1848,8412526037911579992116),(1849,981897982156275784),(1850,1153060608063275196),(1851,16711999541),(1852,7416401851886098063412),(1854,68009751991577410062631048),(1856,8560226109437932413063),(1857,8486529193585601749044),(1858,77380144799400223604727961),(1860,12080840825),(1864,65894058146376852752597022),(1865,1085495069048594558),(1866,124809201172684),(1868,8855473082259047522356),(1869,16979828883),(1870,1139547607002775604),(1872,120959433744517),(1873,1040433780048060578),(1875,860289795288826018),(1876,6641535013599545688116),(1877,1044962122512277637),(1878,1121523312888447028),(1879,1139532215585505332),(1880,500914421684384458613345004665379018375214),(1881,1008890439170834528),(1882,136354475016245),(1883,16980336836),(1884,14161526950),(1886,71637267518371770322288772),(1887,107602515179684354985713700),(1888,1008889887535661109),(1890,1139533865859792992),(1892,900803496478711895),(1893,67797767473017683897890856354648948765),(1896,990891434696712324),(1899,990880988732227716),(1900,1031438677367398553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739443 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x114c16a8ed11305 0x13e44a184ef1382 0x53c04d89e3119e 0x29ac36e8c1289df) (w 0x13bc16a89830382 0x278c27c8543119e 0x26e170814f0136 0xb54465828f12fd)) (q (w 0xa3e0a7854305c2 0x13be03f85f71899 0x3594090884307e1 0x1d14119876b0fd6) (w 0xfc614781070136 0x1d141198e930241 0x486083828f0136 0x26a425d82d512f5))) (q (q (w 0x26c552814f07e2 0x8ac19042338a86 0x2bd438a819f0e7e 0x11a44c3842f0a92) (w 0x1d0c5888e850c46 0x36920cfc4f90eee 0x13ba2a4c6d90bee 0x4840cf85f71c36)) (q (w 0x150c11985f708a6 0x13e404d849d154a 0x1ddc3d14121851e 0x31944a58390833f) (w 0x32a21c8c007110a 0x2672277c22b044e 0x11a463c45878daa 0x2bba2dfc5f70eee)))) (q (q (q (w 0xf64496845512be 0x79403685490b6e 0x116c152461b873a 0x22f4152cca918f2) (w 0x17c42d78641000e 0x1e3bb84f918b6 0x326453588bd196d 0x17c400386d30daa)) (q (w 0x13e462d84ef0092 0x17c415240078eee 0x2a52152c77718b6 0x13e445e88db1402) (w 0x13bc1f8819689df 0x150c09082b3051e 0x2b741e086fa832f 0x3b2446686e303c6))) (q (q (w 0xa3c04d86f10722 0xe460cb85430242 0x3f437d83c11171 0x233442f86e303c6) (w 0x36c06780e31d92 0x26c37881970722 0x30e20cbc5430242 0xb840cb439183c6)) (q (w 0x15244a588e8832f 0x16fc30d43c190d2 0x33c07188bd10be 0x17dc27c83c101b6) (w 0x150c0cb83c185c2 0x65e147809b0242 0x26c24e80070465 0x65c4958c7f051e))))) (q (q (q (q (w 0x24fc2eb8932800f 0x1c0838aa5054a 0x26c24e8c7f1256 0x1e0cb828f09f2) (w 0x9942db839d17f5 0x32a4334819f0d6a 0x340c627877708d2 0x4841e085bb09f2)) (q (w 0x26c1478007032e 0x2a9417989a8800f 0x486003809b029e 0xa3a0a7c1cb102d) (w 0x7941a541218242 0x121c242836306f6 0x3aac2bc886918ca 0xb5433e41978bd6))) (q (q (w 0x13e455281210976 0x150c04d8007051e 0x36c4a581968243 0x290c135820e832f) (w 0xd7c024822f154e 0x482024c2ad0556 0x67e00385431016 0x1242cc87330dbd)) (q (w 0x17ac63681c112da 0x67c2488a170af2 0x4842f5896d1d56 0x1fec04d80070a86) (w 0xa3c2a18121032e 0x150a024c09b000e 0x1c04d85e9062a 0x12d44e440078092)))) (q (q (q (w 0x28d4051404993d6 0x1c0c4c5409b8b86 0x1842090c00707e6 0x48609086131b8e) (w 0x8020cbc513015d 0x207c0cfca3715ca 0x2cac2aa805900b6 0x83e1c486f7096a)) (q (w 0x8ce1598007132d 0x1f6c73281f506a5 0x7d65378db7064e 0x29141548b7505f6) (w 0x5ec1198a210a26 0x27e402488d711f6 0x4842af895913d6 0x25c2147cdc7000e))) (q (q (w 0xa3c00382a585ba 0xbce16e8084851f 0x2882147cdc7051d 0x254c0bd81fb151e) (w 0x256400388fb1432 0x184437f800713d6 0x7d2147c121051e 0xb1447d82fb02f6)) (q (w 0x25c44fc80db01a6 0x235a0fac2a9000e 0x144c0fa831585ba 0x27ac4b880491442) (w 0xa3c09087730ed2 0x2ffc0fa428f800e 0x25c40248315000e 0x1c0c003812113d6)))))) (q (q (q (q (q (w 0x2812090c28f0c22 0x1bfa0fac0071b8e 0x28140fa828f8c22 0x1c0a0fac121000e) (w 0xf063b9834b8c22 0x1c0908a0503ea 0x1c6e389c88243 0x48400389c9051e)) (q (w 0x1c09089c90782 0xfcc4c541219032 0x9cc05641f5800e 0x113416788b104ce) (w 0x1e3c45081e9087a 0x2ee401682c51236 0x304c06d8a4501de 0xb7451082a911ae))) (q (q (w 0x1c4b889530466 0x1c4e4812103ea 0x3bc450891a83eb 0x262c46b8a8f1442) (w 0x25c44a983f305ba 0x1240fa8a190896 0x7d600389c913d6 0xcc4119c0ef1235)) (q (w 0x1cdc24d428f9442 0x304c5ba803b0783 0x235c1548a451562 0x7d41f9898b05ba) (w 0xa8c0fac00712e2 0x22f43e842a38242 0xfc604282dd11b6 0x12460bd81831125)))) (q (q (q (w 0x231a277c70103e9 0x25fa2afc4b50972 0xb741f988cb1b56 0x2b9c68545af92ce) (w 0x31046f88cba8b7f 0x36c16582c50dba 0x1b7439e8c128c27 0xc6c39b8a6b0936)) (q (w 0x13ba30dc0db0c26 0xb7442f45af8b5e 0x2f1c0678def0c47 0xb3c0f4878f0e96) (w 0x2a9415487a90c4e 0x22b2312c121064e 0x295c42a8cab0282 0x196c17e881f104a))) (q (q (w 0x45c32c8a850aaa 0x144c25a82890896 0x235446688b70dea 0xfc42ed81a5118e) (w 0x2cbc312808505ba 0x45e0908aa50406 0x12d407788a1120d 0x263c6d9897b0896)) (q (w 0x16841f987030c36 0x45e08b87670242 0x1c0a090c9c5021d 0x45c2d742fd8c36) (w 0x45e0fa82a309de 0x206408b41f59b3a 0x282c22583ee822f 0xfbe0718a4c8547))))) (q (q (q (q (w 0x192a1f8c6e10df5 0x230c2c8824f0d2a 0x1bfc3ce8b631a66 0x164662b898489df) (w 0x29a22d7c4291bed 0x17cc2d845db8cce 0x18961878b588c37 0x18be4f687791435)) (q (w 0x15521fec3fd0c71 0x13945b546398306 0x2cec0da80508c83 0x2044417883f0146) (w 0x1b2438584ab101a 0x18ac373872507d6 0x20b46ba83890dee 0x175434743eb90ea))) (q (q (w 0x1b943c5464b8c56 0x6ac0d686de8cb3 0x5f40b488948cb7 0x1a561ca84b28cfb) (w 0x1aca34fc82f19d5 0x14b434a46b18862 0x16e40d48ea28d2b 0x5c1d446b38af2)) (q (w 0x1ae439646e58852 0x1a7423847298e52 0x1a763b28761085a 0x1f2a29dc4f50a75) (w 0x3ec1af472d8b8e 0x7c42c147478206 0x221c444882f107a 0x15dc1168653175e)))) (q (q (q (w 0x14220f8c62b0dce 0x1d2e24d8497099e 0x1e1644e807b12f5 0x15631080550c59) (w 0x37c23d1c37b1bfd 0xd8c25947a78dba 0x112465747cb86c2 0x1fee54f82c48fd7)) (q (w 0x1fea40bc3291a79 0x1fee15982fb0616 0x1ffa461c3050001 0x22642548c0908fe) (w 0x28fc40f8631146e 0x112c38486f505d6 0x238618380009133 0x24a6386870b0f59))) (q (q (w 0x376c28a8209103d 0x24b625a81969257 0xfaa49fc0510d19 0x129a1f5c5c10aee) (w 0x250651b829d1962 0x2aea4a5c0b70209 0x146c55f495f9aea 0x1014120499788fe)) (q (w 0x1cc541424187be 0x3a40f18211190e 0xf5c0298d34880b 0x1fc301837515da) (w 0x6a40d685b4933b 0x2696003897c9347 0x20024e2c5f919c9 0x3bc1a149f585a2))))))) (q (q (q (q (q (q (w 0xd0e11582250c4e 0xd0a500c9531c4e 0x1d9c33c43438e8a 0x28d638580509467) (w 0xe2422584b51719 0x248c3058e6c947f 0x145451f893305a2 0x1c043b7893b02de)) (q (w 0xd0c40e80ef1216 0x1cac43880f7126e 0x64007801512a6 0xd0e45e8a01129e) (w 0x545ae85f515c1 0x250c4fa81ad0352 0x3dc39588710686 0x3c00c88bd12a6))) (q (q (w 0x18f46ef4343802a 0x1c4c241865a8e57 0x6a400a8b4a94d3 0xfec5984a75835a) (w 0xb54609892687f7 0x1ca2545c1a70356 0x1662547c49b09b2 0x22f254ac1ad034e)) (q (w 0x2a3a1a1c3431516 0x2c522bfc3670afe 0x2a3e0d681a70bf6 0x8b2551c30f0039) (w 0x20fc368888b093e 0x15dc3848d3d1076 0x7c62e181f0893f 0x2a9617d83071a25)))) (q (q (q (w 0x2a9e4268a6912b5 0x2b5c554c2e10685 0x5400c800f1563 0x240c3b38ce0957f) (w 0x142c289851512b6 0x2aa44a98aa715b7 0x2a9e00a800f0032 0x146456ec1011205)) (q (w 0x254c56d884d154e 0x5400c800f1552 0x2b6e16e8800954f 0x642d98adf8bea) (w 0x6b40d48015001e 0x6456f4ae18686 0x2b9e1a18015001e 0x2b9c3a78a7712b5))) (q (q (w 0x21323a7cae10ca2 0x196c23e8a2514d2 0x215c6e7895b0e26 0x207c51b8a570e9e) (w 0x3c00c8aa70aaa 0xd0c0c0844b002a 0xc9232dcaa912a6 0x1d3e68982c701c2)) (q (w 0x87c1698a69924e 0x29de11581a70356 0x196e32d8aa78686 0x540d58d45058d) (w 0xb4c1a14ae1834e 0x1d4e3a986fc95cf 0x120c0d681ab1b06 0x6b46c189a317e2))))) (q (q (q (q (w 0x6433f8adf044a 0x250c1a18015001e 0x2b761988adc9347 0x2b6a4d1c9a3157d) (w 0x644a189a316ba 0x6b40d48015001e 0x250e55f8343075e 0x69c0d5821f14d1)) (q (w 0x28cc53b49a38456 0x89433f819712b6 0x196c55f83270686 0x1d3a534c9430b42) (w 0x8ac0d381ab043e 0x168433f83271466 0x2b9c49382251286 0x196c55f8add12b6))) (q (q (w 0x640078a69109a 0x130c1a141ab802a 0xe4c2d141ab8356 0x136c6a843938b4a) (w 0x380403e82a08b47 0x6a40d3821f0422 0xb74491860b044a 0x6ac4998abf0686)) (q (w 0x13ec24d41ab8cfe 0x1c2464a868e843f 0xa8631585bd0ca6 0x2a9a32dc6011031) (w 0x2ac40d5893b1b3a 0x6ae00a8019001e 0x2b5a347c2e310bd 0x13ec630474f85c2)))) (q (q (q (w 0x250e16d885e9247 0xb84519c0f71c81 0x6ac1f683e107ce 0x1c041548d5494d3) (w 0x2a9e1698a3294ef 0x2a9c438836314ed 0xf9c534896106c2 0x29a60d583e107da)) (q (w 0x1f2a53bc2a91851 0xf9c1f6854b0a8a 0x2a0a2a2ca690356 0xec42c047cb8bea) (w 0x1b9c2a385771ab2 0x180440288030c56 0x1c0c38485bb0c16 0x221c444882f107a))) (q (q (w 0x20043e588571c76 0x142c6ce880700ca 0x242c2a281290966 0xf841f3836107da) (w 0x29a440e81ab06c6 0xf84519874f0202 0xec60d583ed07ce 0x16d42d882710cf5)) (q (w 0x15161718ad684e3 0x300a519c2db15ad 0x19fc2dd85d10e22 0x2a0e2ff871094d3) (w 0x19ba553c4fb0925 0x11da337c1ab06c6 0x1f61e883d700fa 0x1c28480d51285)))))) (q (q (q (q (q (w 0x19fc03e860b15ae 0xec4687836106be 0xf841f383ed1ce6 0x19bc16888010356) (w 0x2ac616a8ad69287 0x39403f83d70c16 0xd7c24b894309f6 0xacc739836306c2)) (q (w 0xf9c33782d11002 0x3960d583ed07c2 0x124a337c6030e21 0x29ec1e8807d0ac2) (w 0xd8c1b0835f0cfe 0xf9c1f68e730c16 0x126203ec1ab07c2 0x250e26c84e51a8a))) (q (q (w 0x1ca40d782fb16c5 0x29ee51d862b194e 0x219453d866f1805 0x217c26c84bf0df6) (w 0x201c3708c410926 0x2b5c378800714d2 0xd7c1b2867f00fa 0x39cc1d88d0f06c6)) (q (w 0x6ac1f083e707da 0x1a3a03ec0e510e2 0x20041b1835f1882 0x6ac03e80e510e2) (w 0x186c2f987528cdf 0x4d40af81048c37 0xf4c192807b0272 0x21cc21e821d04de)))) (q (q (q (w 0x38d445682cf0f8e 0xec438087550eae 0x186c5f081291002 0xd7c5418d1f0e3a) (w 0xaa436f807d0cfe 0xfb473980e510e2 0xd841b183e107ce 0x2d145b183650356)) (q (w 0x186c42b80a3035e 0x20c442a8d1f0e3a 0x1c1c5cd887b10fa 0x18ac37382a90dbe) (w 0x19bc4b08a831006 0xd841af83650cfe 0xf9c1f68e7306c6 0x39443881ab07c2))) (q (q (w 0xd7c58e871f00fa 0x1c0203dc1ab06c6 0x124c09ac2a90e5e 0x1ec403800712c2) (w 0x343c1b1835f06ca 0xf841f383ed0762 0x1ee07288710356 0x215c5418a7704e1)) (q (w 0x17542e489611806 0x200403d85bb0bbe 0x39cc072887100fa 0xd7c1f683650cfe) (w 0xd8c1f083e706c2 0x25b4400407b8356 0x174c2f088571806 0xf9c1af83ed0b8e))))) (q (q (q (q (w 0x1f603d81ab07c2 0x4aa072c1ab0f95 0x4ae37b8a3715ca 0x300a09cc6010e21) (w 0x208402b8a7b0cb2 0x6042258b571652 0x207461488071286 0x215c1c48365032e)) (q (w 0x310442f84bd01ca 0x1ec1af836300fa 0xf841f383b11a1e 0x1f615481ab07da) (w 0xb3c40181d510f1 0x20746a286010616 0x2f8424b870305ee 0x4a46ce8701100e))) (q (q (w 0x215c15486df00fa 0xd8c1af836501ca 0x6ac1f683e107ce 0xd8c620885f15b6) (w 0x2df203ec1ab06be 0xadc39242718aee 0x20bc51d86d10146 0x1ba43848d3d1076)) (q (w 0xade2bb86f70c56 0x39442b81ff07d5 0xf9c1d88d0f06aa 0x4e4401807b07da) (w 0x6ac1af83e10e3e 0x21c4183867f06ca 0x13645ce40e580fa 0x356c3c5850b133e)))) (q (q (q (w 0x363c40e87130ece 0x171c33f8d9d0252 0xec46878e2910ae 0x6ac1f683e107ce) (w 0x396072880700f6 0x200a0ffce530251 0x201c09c8857056e 0x2f847298e29103a)) (q (w 0x19fc07284b50252 0x343c1b1835f06ca 0xfb41f083e70762 0x1f4438807b0356) (w 0xfac5538aa281cb 0x34f412d8ae50252 0xd7c1aa8653093e 0xf9c1d88d0f06c6))) (q (q (w 0x21c40d583ed07c2 0x1af436186cf00fa 0x4aa12dc07b0ba6 0x217c592838b00b2) (w 0x35443a887b0caa 0x1364284872314c6 0xd543fe8493092e 0x1204364836306be)) (q (w 0xffc1b5836908fe 0x343c1c481290896 0xfb41f083e70762 0x1af4403862b0356) (w 0x2f8403d86cd0ba6 0x4e4401825b103a 0x394403867f06ca 0x12d40d583e106be)))))))) (q (q (q (q (q (q (q (w 0x96c40e8be10252 0xfb41f383b11a1e 0x200c40380e500f6 0x6ac1af83e10272) (w 0x215a072c67f06ca 0x3960d580e50f96 0x12d40cb8e511039 0x343c0728e2910ae)) (q (w 0xfb41f083e70762 0x3940ff807b0356 0xf841f3835f07da 0x21c44fa81ab06c6) (w 0x2bcc55d407d80fa 0x139c26f83030622 0x217c03e874e81cb 0x16c40f186148257))) (q (q (w 0x1f455841398b72 0x1f4620887080fb 0x6ac095836306be 0x4ae0f0820a80fb) (w 0x125a0ffc4c51b75 0x39404a425b81b2 0x18ac38487cf07ea 0x218c52b88651476)) (q (w 0x2132072c86b10aa 0x6fc15bc0e901e6 0x25f417088c90a86 0xb844648c1305aa) (w 0xbde16a897d0552 0x125a181ca3b0e51 0xb2c1aacdf116ce 0xec62ec86fa8717)))) (q (q (q (w 0x1b54207858f0df9 0xfae24a849b14a2 0x120636b87310589 0x35bc24fccf9147d) (w 0x182c0bd8a09139a 0x2dc438189ef1c52 0x277c0038a211b3a 0x23fc38f87371c6e)) (q (w 0x184c38081bf063a 0x10ea26fc1c1155e 0x322c6b7804d08f6 0xf0c27980170cee) (w 0x226c3d3885d079a 0x93c3de82fd0e82 0xec2c9821d0636 0x1dcc3818e030e7a))) (q (q (w 0x367426f87010902 0xbf62b2877c849f 0x1c0c535838b0c0a 0x93c32f8c270dba) (w 0x89c3e3438b8e02 0x1df45d683251b8a 0x369c6058565027a 0xaf41258701049e)) (q (w 0xbf42ca43c38716 0x121c381881d0bf2 0xf3639e870285fb 0xf0c0e582fd1882) (w 0xe2c1258701049e 0xbf41e6849a85fb 0x22d217ec38b0496 0x1c043be88bb032a))))) (q (q (q (q (w 0x18ac2c1882f10a2 0x81c50e89cd021e 0x1c0c2dd86070c16 0x27f450486e70aee) (w 0x288c17e81c11c52 0x263c0d78ab3049e 0x8060ef8200849f 0x20d451b8ae50ff2)) (q (w 0xe2437b8577105a 0xf0451142fd897a 0x160c2c286e706ce 0x1cb46f587f08717) (w 0x27bc24d844b06ce 0x18ac5118d9d0e6e 0xe2425e82fd0716 0x120c16289df0dee))) (q (q (w 0x15dc4db86dd08fa 0x207401f8d210e02 0x182c50e89cd135a 0x27f40f785bb0c0e) (w 0xbf63818e291412 0x40c4ff849f13bd 0x288c6ce817313de 0xe2425e82008717)) (q (w 0x26dc08189df0dee 0x1fe401f857703de 0x20b441a8a3715ca 0xe2c373862b0b06) (w 0x181c3058a1d139a 0x28242bb81af0e06 0x23fc40e8dad1c52 0x6bc17e80e1019e)))) (q (q (q (w 0x8060e089fd037e 0x16c02c86f7033d 0x236c100898e833f 0x25d2100ca21049e) (w 0x155a17ec8db05ba 0xe7c2ed438b89c2 0x93c10082fc8783 0xec75042019442)) (q (w 0x36401689b1049f 0xca17ecafd0e02 0xf365e683c38e3e 0x277c23dc515147d) (w 0x26e450e852b01ee 0x28240b783cd1446 0x247c17e89ef1c52 0x1c0a1e6c3f31442))) (q (q (w 0x3646b74481840e 0x3304538855689bf 0x277c12784b509b2 0x11f424181611ade) (w 0x112c26f8355021e 0x181c3058a1d139a 0x12047148a090e06 0x28841e682fd13de)) (q (w 0x10fc5c642fd87e6 0x1b2c04a43cd8a22 0xec01b84968903 0xb4c46d40378906) (w 0x80610082fd09bf 0x375a17ec39f17c9 0x2f40a1439f89ee 0x134c091452b816e)))))) (q (q (q (q (q (w 0x134e2438d568247 0xc4618886330e51 0x2bf22c2c2e10401 0x150c16a898f037e) (w 0x8062c288db0402 0x1e4c43e84810575 0x1ba405188371066 0xddc12d42bb8c56)) (q (w 0x120606a88fe84b7 0x87a2c2c4f50929 0x2f844f6421f81aa 0x3674511458f9ca2) (w 0x20622ecc58f13de 0x196c4fd45db9c52 0x373c444883d1a7a 0x1c0c31785db140e))) (q (q (w 0x148c19889cb0e02 0x32222eccd9d0bb2 0x16540878495005e 0x177e0c884fb043e) (w 0x2abc2ec80f713b9 0x152c077891d1032 0x1dc467445d99b3a 0xf7c1f485088c27)) (q (w 0x186e2898d2a8c2b 0xe563ec83950021 0x251a32cccdf12f5 0x197e266842b080e) (w 0x2604337cc251305 0x19de4bd85d30b8e 0x1b0e144818117e5 0x4c41b38a9f092d)))) (q (q (q (w 0x216441788270b02 0x18ac37388ad10a2 0x1252098c5750db2 0x15d626c84e5153e) (w 0x4c622584b50261 0x21422c0c4ed128d 0x11744a343038606 0x196c38146cb88ce)) (q (w 0x25f422981168cb7 0x43c01880b28d9b 0x43c03988188063 0xc0c45d46cf81b2) (w 0x6540c8889d1906 0x196c4c0862b0d9e 0xc0e4bd84d90bb2 0xc0c367cc731311))) (q (q (w 0xc0c30588188607 0x25f2181c4530e06 0x34f41c186d19bee 0xc0c4bd83290a8e) (w 0x260c2ec865b1302 0x2f844c787030bea 0xc237ec06512ba 0x113c13b889d032a)) (q (w 0x142c6ac8baf087a 0x2f844c787090dfa 0x25742fa80731306 0x196c4c0862b00ca) (w 0x25ec2ec87030b76 0x263a018c6cf0606 0x13dc4a3430397c2 0xc60188c968beb))))) (q (q (q (q (w 0x196e07a80eb10e1 0x2272367c3290a8d 0x1c765d086fd9b0a 0xe9c21984290c2a) (w 0x12d426c85bb0016 0x25fc2f9897b12fa 0x26044c6862b0062 0x1cb62f689890bce)) (q (w 0x1cbe25a85131131 0xb343b284370e39 0x1c76018897f0b72 0x1c74166865f0d39) (w 0xf7c30a86710b72 0x1bf234ec4d90062 0x15040ad81551732 0x25fc2dc82cd0eca))) (q (q (w 0x320c39441558062 0x194434688511476 0x141420a840702aa 0x1cbc4c7869d128e) (w 0x2634373862b0e5a 0x1b6424281f5096a 0x2ecc24b897d0daa 0x7c714898512ee)) (q (w 0x179c4c085bb192e 0x25ec2f689890896 0xc44bf87030be6 0x1b1c6a3415589b2) (w 0x1b9c3468a6310a2 0x1454098415b8c56 0x34ec16689070b72 0x11c426884cd0eca)))) (q (q (q (w 0xd4017837d0f86 0x1b9c397898f091a 0x25dc4c28c97003e 0x12d431587f5113a) (w 0x26340ad865112ba 0x5541b38e2903ea 0x17cc4bd844b09b2 0x17b44c4803112fe)) (q (w 0x1c0c2dd85e71302 0xd46d78614806b 0x1fd444e8c97005e 0x26344ae84b50c56) (w 0xd9c714897d03ea 0x25fc2f9897b02aa 0x26042f689890062 0x185201ac7030bce))) (q (q (w 0x34e4098c4331742 0x1fd444e8035074e 0x7d425a898d0c56 0x2574018897f12fa) (w 0x179c4c0800b1c52 0x17cc4bd85ed1312 0x5541be83670e06 0x24d201ac0f7192e)) (q (w 0x28ec0c7819d05f6 0x139440688e5105e 0x144c37a872f0952 0x12d400f898512ee) (w 0x22b20aac62b0dce 0x14fc4838ddb16da 0x1b046f5415b8eca 0xe0c1dd83ff0fe2))))))) (q (q (q (q (q (q (w 0x19c40ad82cd0b72 0x1fd444e8155131e 0x251c25a86e70c56 0x25f41b3837d131a) (w 0x1b5423e86d9090a 0x1254562849b0d9a 0x26244bd844b006a 0x179c2f685f31302)) (q (w 0x257464b87030b76 0xd6018897f1c52 0x1a4c26c83510afd 0x215440f849b0146) (w 0x28dc1b3882f1476 0x12ac1ff880d1022 0x1bdc1c484b50896 0x1b9c4c185bd0aee))) (q (q (w 0x556315803112fe 0xf4c44e81310759 0x2c4bf843d08a2 0x365c5d0413180ea) (w 0x43a0adc07508b2 0x329c0d7803d0276 0x2274145869310a2 0x1c7c2de861502b6)) (q (w 0x1d426c862b0062 0x251c1d682368277 0x2c03a81310276 0x4c638f89830062) (w 0x2274145816d1a99 0x10f4203894708b2 0x14c023851507a6 0x4c4679807b120e)))) (q (q (q (w 0x16f44be84d9091a 0xc44bf80351306 0x25ec24284870c56 0x25ec557895d1422) (w 0x25f4493847d02aa 0x1e140874131806a 0x320c364818f02aa 0x38d43948723113a)) (q (w 0x20bc419885110fa 0x125c2ba836719d6 0x260c2de897d0262 0xc44bf86e7006a) (w 0x2abc4ae41318c56 0x556728898c8277 0x2272078c0f1120d 0x20a41c1843d00e2))) (q (q (w 0x12e42898c770d86 0x3f407c897d00f6 0x23042e4897b0202 0x194c198890701de) (w 0xe0c0388c9680f7 0x373c444883d0a8e 0x2f3c21e8451113a 0x17fc4c0857700f6)) (q (w 0x194c2e485130e06 0x25fc4bd885d1306 0x2574144898d1b3a 0x1ee57c8155131e) (w 0x25f40adc0f715f1 0x2634682898900f6 0x1ee4bd8aaf12f6 0x31644c481970cdd))))) (q (q (q (q (w 0x1ec25a8155131e 0x65c4c14237931a 0x7d44dc8e291312 0xebc0aa898f046e) (w 0x65e4c6807b096a 0x14640fac101120d 0x5544c781811c56 0x130c225819712fa)) (q (w 0x1464078423780f6 0x13642c6865a86a3 0x373c44688270aa6 0x3834472817b06a2) (w 0x30c424182371182 0x112c2d08155131e 0x25f403d89b91312 0x7d203dc98d032e))) (q (q (w 0x5544c7807b0662 0x251a03dc19712fa 0x38a44c1415588be 0xb744ae407b80f6) (w 0x3dc460407b80f6 0x65c4be807b03eb 0x116c232894680f7 0x263403d8e9c832f)) (q (w 0x15cc293819680f7 0x305c2fa42378ada 0x8de11b84ed046e 0x120c5468695128d) (w 0x105659e854e86a3 0x28ba22dc85d1305 0x12dc4bf446594aa 0x12a60928a9e891b)))) (q (q (q (w 0x2e4a255c7a3128d 0x120c05b849509a2 0x18fc34044d18af2 0x13441e0894706f6) (w 0x26242068eab10e2 0x178c2ee857912ba 0xf062dd897b1bba 0x337c1cc865f07a1)) (q (w 0x1dc0368ac2881b 0x1a9410a44d187ae 0x3ec1f681c31ad6 0x249c23183c9128e) (w 0x2514268839b1c5e 0x3ec43843c986ea 0xe6c1e483db00ee 0x25741ba894509a2))) (q (q (w 0x10344c18e990b9a 0x16ec1e083751c72 0x234c6a987468783 0x196a1e4c399124e) (w 0xf2432f8e8908a6 0x324c7418e7119be 0xea21e0c5bb0782 0x26221d4c4891bf2)) (q (w 0x31521e4c97b0bba 0x262423888ad1692 0x2154565898f1a62 0x207c4128b4d14ae) (w 0x10f40b78d7d1652 0x1ec203865f09b2 0x25fc4bd84b51316 0x13460378cf2881b)))))) (q (q (q (q (q (w 0x17b46c186d90991 0x2c9c5948367169a 0x12d44c5807b0e3e 0x10b40c1897f12f6) (w 0x227423c847307d2 0x25fc20384d9087a 0x257420689068a7f 0x15c29f807909a2)) (q (w 0x197c2d789a4881b 0x1541d344d19d5e 0x1566ee8c930c42 0x11541e4453f88e2) (w 0x101c2768947032e 0x251c21680248793 0x25ec2f1895d080e 0x207a2b9cc931bba))) (q (q (w 0x263c289854f0e92 0x25742b983e90a7e 0x10f44bd8ddd0bc6 0x12dc2dd840709b2) (w 0xf044be83c912fe 0xdd42bc87108a7f 0x922b9c5bb18fa 0xdd42bc85970d32)) (q (w 0x2a4406480228aeb 0xfa4493807f092e 0x249c6264023890a 0x14fc1bb83cf1d12) (w 0x8c74443cf8b76 0x16ec2ba8243079e 0x14fc203857308da 0x8e2a183c909a2)))) (q (q (q (w 0x17344ae899d1d11 0x249c01189831d06 0x3a62011c53f0782 0x8c4a384570ae6) (w 0x8e26884070a7e 0x227425b81831921 0x251c22a845912fe 0x1b8420384d9087a)) (q (w 0x1bc401184d1131a 0x90e32f8cdf12fa 0x239425b817b1921 0x90c27684f512fe) (w 0x10f466f897d0de2 0x8c370865f09b2 0x37da121c4d1131a 0xbf42c043c19a72))) (q (q (w 0x101c2c042fd8906 0x9fc142895e8793 0x1a4c363870b0e1a 0x28ec417862b180a) (w 0xa16435885510ca 0x25dc14280251301 0x10b420c843d130a 0x21da142c45d113a)) (q (w 0x206414286fb0de2 0x8c37084d90792 0x25ec268898d1312 0x1b42142ce890486) (w 0xcfc70f43c98de2 0xbac483898f0f02 0x1be426c843d1b52 0x21b4413897f12f6))))) (q (q (q (q (w 0x34e423883c90df6 0x197c2038243050a 0x263437089890046 0xa1469c86d109a2) (w 0xa1612184070cbe 0x13044be82fd12fd 0x90c4bd82850976 0x13b40cb4243880e)) (q (w 0x7d2175c243050b 0xbf627a88e502ea 0x324417e85af128d 0x197c26c843d0dda) (w 0x25fc01186e1080e 0xbf6268898d05d6 0x1e7a1e4c65f0b5d 0x11cc2a18e8900f2))) (q (q (w 0x337c17e898f0792 0xbac12184070cbe 0x13d40bd88e485fb 0x117c0c1889c8793) (w 0x1bc464883c9128e 0x136421e82fd12fa 0x90c01186e1080e 0x13444c682eb12fe)) (q (w 0x130432c897c8487 0xbac4bf8243096e 0x96c32d42438cbe 0x25f44bd82eb8906) (w 0x131425b84c11182 0x25ec25d86d085fb 0x13b44a3842908aa 0xbf44bf84070cbe)))) (q (q (q (w 0xf3e27a89468793 0x5d444e88e508b2 0x136421e8c9103fe 0x209c17588c1080e) (w 0x8c4c486fb10da 0x13444c686e10792 0x7fe12189830dde 0x7fc4bf84550b01)) (q (w 0x5fc64841ff880e 0x11b4234889d12fe 0x10f417588c103fe 0x13444c686e109b2) (w 0x90c4c186ef0046 0x117c1e741ff8792 0x5d40bf88e5113a 0x260c3778c91080e))) (q (q (w 0x263437080230486 0xf2426c843d09a2 0x23940b380f082ff 0x101c22f894709ea) (w 0x90c4c186ef1922 0x13444c686e10046 0x23041e484d9087a 0x5b4078416782fe)) (q (w 0x5fc4608167113a 0x1b8426c843d1922 0x1bbc01184d1131a 0x59e1e482431306) (w 0x25fc2b08563046d 0x291c256416782ce 0x263c6188e2082db 0x1b94216889d02da))))))))) (q (q (q (q (q (q (q (q (w 0x158427689470d96 0x215401184070cbe 0x59c4c48bd710d6 0x1bbc0ff897b0792) (w 0x13444c682431306 0x59c203865f0782 0x3bc460416783fe 0x32446d48175120e)) (q (w 0x260c37786e109b2 0x251a0b6c8e5131a 0x10b4355417f9c3e 0x13b464189470e4e) (w 0x197c26c856109f6 0x1bec4328a3b080e 0x263437083c90046 0x90c4c186ef09a2))) (q (q (w 0x13d419f817e83ff 0x1e046d4816d120e 0x10f433f81ff12fe 0x1b8437c840709b2) (w 0xf2412184d1131a 0x5b6011816712fa 0x2274472853b02a9 0x36a40c1817b120e)) (q (w 0x101c26c843d1922 0x90c4c186ef0dc2 0x8c0b3897d0792 0x13444c6816d1312) (w 0x5b44c4828512fe 0x1a4413f8d9282ab 0x336444e8bc90c62 0x239436589891862)))) (q (q (q (w 0x25fc27d84ed050a 0x21543e7823f05d2 0x21ac51d8a57104e 0x1bec432886310da) (w 0x5544c7870915fe 0x1bbc1e4816712fa 0x1b8401182431306 0x26144bb84d1131a)) (q (w 0x262a011c4d9087a 0x1c020aac0230e02 0x8c4c5897f0ac2 0xdbc31883fc82cf) (w 0x21243f48d8d0e46 0x1e0c35d86c70aee 0x16402d819f0012 0x208451d8b290776))) (q (q (w 0x28dc5648823164a 0x60425c8557103e 0x260431588ac8013 0x16ec35385ff1312) (w 0x8c4c5807b087a 0x2abc57c405982aa 0x16e011898b020e 0x16ec4c18b4d0011)) (q (w 0xb744ae87031c52 0x10f44bb805b12f6 0x262c03d816709b2 0x36bc23c405b8046) (w 0x16ec30a80d5081a 0x59c2a587030d4e 0x8c4c5807b0e3e 0x5b60aa805b1182))))) (q (q (q (q (w 0x5b454c81311301 0x35438186a71312 0x152c03d871f0c2a 0x230424e815502ce) (w 0x4c6011898b00b6 0x257443e885500b1 0x320c3818aaf0e52 0x2a644c0862b1cf2)) (q (w 0x13644c4847108ee 0x1ec0b3854b080e 0x1c0a02cc0231316 0x4c402c816d8d4e) (w 0x8c4c5805b1182 0x101c1e0405982aa 0x1644be815502da 0x152c011898b0cbe))) (q (q (w 0xf1c381405b82ce 0x251c267805b0966 0x262c02c897d0b5e 0x8e32f84070046) (w 0x1e9202cc2e11315 0x239202dc3e90a4e 0xa3455a41319c92 0x2274373862b19d6)) (q (w 0x10f45c8846b1302 0x17140118d8b0046 0x59e64b8e8882ab 0x35ea0b6c0f71d11) (w 0x5b44d2417f8c12 0x67e38f807b1316 0xf4a0ffc0751b95 0xf7c6fa423786ee)))) (q (q (q (w 0x90e2a1898a847f 0x15b213fc7691ac9 0x3082142c5710046 0x1a7c42842e981b2) (w 0x1b9c2e088bb0c56 0x13641118b9a85d7 0x20bc2bf849b0176 0x1df205dc3671476)) (q (w 0x1d1438f87010bb6 0x16f4533422380f6 0x26021b7c6f30652 0x20641c1836f15aa) (w 0x1df44c484830966 0x1d1403d871f0e02 0xdbe11189831862 0x26041b3882f19a1))) (q (q (w 0x12ac24988870cee 0x14b42ac822d06a2 0x260c1b7850b0a4e 0x120c4c4877d0446) (w 0x1c0403d871f0e8a 0x88c5e68af88447 0x37c754422381ee 0x37ec05b836086a3)) (q (w 0x5b44c5436f9bee 0xc2455d42238446 0x1d346b0826305ce 0xe426b42638e12) (w 0xfc44c640398926 0x18e370806285cf 0x1634184c7470925 0xf0624184d9124e)))))) (q (q (q (q (q (w 0x1d843ef82751659 0xdbc56243c78e26 0xf1a1e4c4830b1a 0x13b42fa43cf8ed2) (w 0x2be4557898a87e3 0x25fa1fec0f71d12 0x131c261898b17c2 0x3dc46083fd12f6)) (q (w 0x18921fec223131e 0x103638484e50dd2 0x117e4178a3b1269 0x151a13ac2750cf5) (w 0xb3a239ce3b17a6 0x3a9a23bc7650dae 0x82c122c2ef048a 0xbc62d082f085df))) (q (q (w 0x129a23cc17b1ccd 0xe242898889163e 0x13162eb86fa8957 0x14c2267c6e70b45) (w 0x122c58244d1873a 0x1b7c17a8abc8917 0x135e1548579090e 0x166412880cf0591)) (q (w 0x15e40f4822f038e 0x7a626b80190552 0x71c2cc82510591 0xdcc38a801a84a3) (w 0x14ec6ae8cca8a77 0x3ec05f83a70dbe 0x2dc128822f0232 0x7a42da85b30862)))) (q (q (q (w 0x15e4009801909ae 0x1cac4a741198552 0x29d20f4c1a70356 0x9460d5894f151e) (w 0xd7a114c6670451 0x1a3a1d3c59b170e 0x2b5c2f184bb000a 0x18f434b86ff100e)) (q (w 0x2014332820119e2 0xd8c4268cd31002 0x16d40f583a70396 0x15e415481190452) (w 0xe9c678859704a2 0x15e411485b503d6 0xe9a002c2510232 0x16c40f583610396))) (q (q (w 0x94408c85790b66 0x135e03e88468453 0x16d229dc3a70396 0x15e429d81eb00a6) (w 0xf420f5c2510232 0xdd41b085970d32 0x7ac00284d106f2 0x4642bc82510452)) (q (w 0x1a5c37f8544800b 0x312c2cb85b110be 0x72c678880106c2 0x4641d3853b0382) (w 0x20020f5c579000a 0x22f44a982e3041a 0x1a5c34d8e370dfe 0x7a42d9862d1aba))))) (q (q (q (q (w 0x8ac0d5894f152a 0x7ac00781a70352 0x1424186df0232 0x14c208cc5790552) (w 0x15e40028119074a 0x4660d5894e800b 0x35fa0f4c4671cf9 0x8a672781eb81d2)) (q (w 0x179c2a182a511ad 0x179408c82290bd6 0xc2c45b4229800a 0x3b2426389ba8457) (w 0x1aca128cacf13b6 0x1ef417a822f15a6 0x179408c82a9157a 0x2e540678229000a))) (q (q (w 0x140c3a042298af2 0xe962a188d685eb 0xfbc26b80f305ba 0x17ac2f382a9010a) (w 0x1611480050bca 0x185a114c16911b9 0x5ac48841c7838e 0x1e346b643a7914e)) (q (w 0x165a298c22f09a3 0x3641f3453b86f6 0x33c29a453f8192 0xdc423183da8a6b) (w 0x64e0c989b48a8b 0x184c622826716bd 0x158e3b583c68ac3 0xfec3e783f91511)))) (q (q (q (w 0x21b43fc88651476 0x15b637086ed0df6 0x4620d5c1ab1089 0x4622b8ca8b1402) (w 0x13e47624573951e 0x16062f58eaa8aeb 0xada024cc1d0091 0x3841a842b781ee)) (q (w 0x946083825086a3 0x67229ac0db0a69 0x1da4680419d831e 0x166e3b486428b2f) (w 0x13ba2d1c6f71c65 0x174459044ef8ece 0xec637183b08b5f 0x9022b7c5c70add))) (q (q (w 0xe141e64241881e 0x16c637b8a78879b 0x319a2e2c5c71b11 0x1bd46de45cd8dea) (w 0xfde1fb84008baf 0x392200c4b51255 0x1bd43cb40e58ba2 0x98e67782628bc7)) (q (w 0x27a2dfc61d0b7d 0x2ce05980ab04d2 0x24e401d8e3f18f9 0x16ec20281e3189a) (w 0x18642c8426980fe 0x1dc438c8d948b23 0x179e3c68b128bcb 0x135a2f9caa90f19))))))) (q (q (q (q (q (q (w 0x47c08d85f58022 0x47e2728a5a8237 0x2182309c21d18bd 0x2d230bc0eb01ea) (w 0xa0c0228a57030e 0x1b3c141c87504fa 0x26fc66a88390542 0x36c2ef8c49176e)) (q (w 0x38a44e086f30ca6 0x271c4e1893303de 0x1dd44e587090ef2 0x20644bd8be1139a) (w 0x33470a461d8e02 0x18962378d488c43 0xe8e20e841b0745 0xa7a18bc3171acd))) (q (q (w 0x236220dc221044e 0xb4c4c6441d8bb2 0x3e4403862d8432 0x281c0578c1f01fa) (w 0x152c31789731c52 0x12f4380876f1446 0x2abc20e89cb13ba 0x1564184462f92e6)) (q (w 0x120c3168d2106de 0x18043808aaf12ae 0xc264b9862f0e06 0x10722acc19513ad) (w 0x13ec5de43098612 0xc260328308883b 0x18b624284ed1721 0x272a317c18b021d)))) (q (q (q (w 0x18ea31fca07125a 0x17bc1d6464398f6 0x12142768a6a8bdf 0x36c321881889db) (w 0x36c431d465993da 0x287a32dc0db021e 0x2b420d8dc50a86 0x1d2c3e3809f080e)) (q (w 0x66c5d68613064a 0x2ee4127813d0c2a 0x2dd460987bd19e2 0xaa407480f31c9e) (w 0x152c06d86430c76 0x27e32d810d0cb2 0x36c174802d1201 0x27e077809e864b))) (q (q (w 0x106e079853f021d 0xb1c17d81af1875 0x262a31dc62b058a 0xe2a321c97b1ae2) (w 0x144428683dd195a 0x88c4c741d783ae 0x2a7c4938ed68717 0x263426c84e508a6)) (q (w 0x1fc2a1419f833e 0x1232321c64312f6 0x12364ae83b11032 0x260c74c86ef0df5) (w 0x26046f2898a8cb3 0x16841d785c11bba 0x62c29b82848cb7 0xe7c42d82848cbf))))) (q (q (q (q (w 0x37644c5439f8ee2 0x17c440c46678062 0x1e346a1466f8d5a 0x19bc31486450e4a) (w 0x28ec33389830cca 0x249c25d82e710ca 0x251c2ae850b0ee2 0x25f437885330a52)) (q (w 0x26340c88c830dc2 0xc44c5852f134a 0x245c40c455d92fe 0x1572322c97b06e2) (w 0x251c32283af00aa 0x262c29785290a66 0x158202ac97f0062 0x17943b1819716b6))) (q (q (w 0x14a63b889270cca 0x196c2aec643125d 0x14a44c18ddd1d06 0x14a6018898b0b76) (w 0x28ec64187070e4d 0x21940c884d90eba 0xb9c1cf86b70cd6 0x262c4c686e10ee2)) (q (w 0x2f02173c97f0062 0x1b1c385863100a2 0x150a2b0c7270e52 0x260c4c08671004a) (w 0x336439485610c56 0x218c51d8ae50622 0x25dc25d86fb10ca 0x2062012c6f10dc2)))) (q (q (q (w 0x1ca431589811db2 0x106a188c97b12fe 0x944bd854300fe 0x25f449384d907e2) (w 0xa143b8898901ee 0x964bf80311316 0x3a24018c453192d 0x106e3b88b10850b)) (q (w 0x116a142c28512f5 0x2a7c01a445b8aee 0x25ec2258c4309ca 0x1b1c2bb898308b6) (w 0x1ec31586e70baa 0x2be4144881912fe 0x376c637403583de 0x3dc413897d096a))) (q (q (w 0x1754225869310b2 0x2be4144897f0c56 0x3ab403d81ef1032 0xe0c61b8cea88b7) (w 0x1ca443d8bf51062 0x39e44728c8309ca 0x372421e889d0f0a 0x18ac37385d50d26)) (q (w 0xa2440c897f00f6 0x3dc4be86f7075e 0x116c4c181ef15f2 0x75c2508d4c8ac3) (w 0x2aec3e2834f0892 0x4c20ebccd70e52 0x195c0eb84d909ca 0x7cc1b381c50b4e)))))) (q (q (q (q (q (w 0x33ac26785a30362 0x28ec57288270146 0x21444278859105e 0x3dc4be86f70ac2) (w 0x1b9c2ea8977130a 0x20644bf807b0c56 0xd40f78af90512 0x116c1a5845b1306)) (q (w 0xd60f7867f0afa 0xd4098c2df1315 0x111c55a8d74806b 0xd44c041b18c56) (w 0x126a0e2c9890bfe 0x1b3c4c041d786fa 0x38a43008983169a 0x206403d8aaf0e06))) (q (q (w 0x2b4c3e341f38606 0x7cc60089888607 0x10c439041f39032 0x1c043b7838a8697) (w 0xc7a0f9c1f312fa 0x23021a7c16f0a32 0x25fc0c0816f01e2 0x130c0fa40f183e6)) (q (w 0xcc41a7437d92f6 0x2dac1a68b6e869f 0x16ec4c4844b0c56 0x2abc4bd8703179a) (w 0x7cc4bf8ad51302 0x3c607883c100f6 0x25fc0788aaf06f9 0x712078c15b03e6)))) (q (q (q (w 0x1044055415b8c0a 0xdf616e813a838b 0x1b741a8833f13cd 0x124c24d88e5120e) (w 0x83c26c84e50a2a 0x26242bb844b0012 0x2d343be89810b76 0x2b543818bcd1306)) (q (w 0xdf44bd8e290e02 0x25dc1b382dd12ba 0x3c44be807b0e3e 0x260f9897f0302) (w 0x2d342dd86e704e1 0x38a438189811306 0x25f425c807b15aa 0x112c1d7800901e2))) (q (q (w 0x41c57c81f312fe 0x2abc4bd40099312 0x2f3416e895d0012 0x56c3814009970a) (w 0x482138c13b02b7 0x12ac23c8c53153e 0x1db44c787090a26 0x26044c186e70e02)) (q (w 0x17c38185f90bda 0x15c00488c100f6 0x25f4138897b096a 0x4860f9897f01e2) (w 0x4860908bcd12b9 0xd460bd830b0c81 0x3bc26c8c9b120d 0x2a7c24b849b08fa))))) (q (q (q (q (w 0x15dc1ff836706a2 0x18044c086e70c56 0x2d3437b85c70e06 0x1ec4ae8e291306) (w 0x25f425a80091182 0x4844c4844b01e2 0x9c44bd81f312fe 0x239454f8dae86fb)) (q (w 0x2cfc35d8c0e8717 0x195c32a892915ca 0x155c6e98b6f103e 0xe2c0bd830b09ca) (w 0x30944c18b4d0dee 0x12d402b807b12ee 0x25fc22580f112fa 0x22742f0828903e6))) (q (q (w 0x2604138897b00be 0x4844c4837d006a 0x25ea02fc0091182 0x4864bd813b02b6) (w 0x55c4c184ab18e9 0x1ec38f87450e12 0x3c44be8121096a 0x2446081f312fe)) (q (w 0x168c6c380ba8277 0x2b9442c8583180e 0x1fc43fc8369105e 0x15dc1df82b50fe6) (w 0x25747148983169a 0x262401a844b0c56 0x1c0c38085bb0eda 0x261454f813b131e)))) (q (q (q (w 0x17c00488c112ee 0x25f409084b5075e 0x1b9c0f9897f01e2 0xba201ac98100f6) (w 0x43c6798cc108fa 0x20946ed8907030a 0xefc3f887f7146e 0x239402f844b0b8e)) (q (w 0x260c0f9897f096a 0x25f401a8c25169a 0x2a7c09083af01e2 0x2622004c0091182) (w 0x2601a80091be6 0xd628a8d231af9 0x5ec02f8dad1651 0x12d403d800909ca))) (q (q (w 0x7cc4bf80f112fa 0x2ee364879080bf 0x26044c786e70c35 0x1c0c38085f90eda) (w 0xc2c0bd80f112fa 0x25fc03d800909ca 0x3c44be84b503e6 0x17a09dc1f312fe)) (q (w 0xd444c08c25169a 0x12d409d89890896 0x7cc4bf807b075e 0x48400480f112fa) (w 0x143423f8a808013 0x1ee3738c4680bf 0x162078c1bb1211 0x3dc4d240598012)))))))) (q (q (q (q (q (w 0x4c600481308243 0x144c3ea83271bd1 0x218c51b8a5710ee 0x230437686e10df6) (w 0x4c44ae81e300b2 0x244c582fd131e 0x4ec090898c8277 0x16446080091316)) (q (w 0x4ee02c81f48243 0x20bc51d893d0125 0x223c44384650f62 0x2b2c19888e51906) (w 0x148c44e81610322 0x241c4c08559021e 0x7c039858101b2 0x26944c68c9701de))) (q (q (w 0x4844bf813b12fa 0x263c3768977130a 0x4c44ae80091316 0xd3a090c0591182) (w 0x9a44bf82fd033e 0x241c4c68c930e12 0x325c07789a50386 0x262c4c786ed01ee)) (q (w 0x4842dd84050012 0x257449380591182 0x6f420241218262 0xbc1c641318bd6) (w 0xa5c12483230102 0x6f4098820d1b02 0x334c2f580531cde 0x1cc744402f83c6)))) (q (q (q (w 0x2632040c0091316 0x269437884bb10a6 0x16446080f712fa 0x262413b8297113a) (w 0x26040f1879f0416 0x249c090802f191a 0x59a017c0091316 0x262c4bd802f0102)) (q (w 0x164460402f8012 0xbc0dd8c970103 0x19cc2588764805f 0x1b6c157822f1776) (w 0xbc3c68a9d0dae 0xbe0f18121124e 0x17dc73780f102cd 0x244c58927005e))) (q (q (w 0x90a017c1e30242 0x2d3a017c02f0012 0x1e02078c22f16be 0x10fc2aa41218e26) (w 0x26040bf848c8263 0x25ec2348d9106ee 0x148c44488c515c6 0x325c48380d91596)) (q (w 0xbc4c186ef01de 0x26944c686e112fa 0x3a24004898b0446 0x260209dc0091316) (w 0x21544bd8d9f16ee 0x222c46285431476 0x3646e68523110e 0x23040778c97120e))))) (q (q (q (q (w 0x262474c8c3100b2 0x25f401789830276 0x26944c687090dc2 0x166004898b0446) (w 0x241c5de84d9069d 0x3bc64b88e512f6 0x144c4608479118a 0x1644bf82fd05c2)) (q (w 0x26944c686e10e12 0x260c377822312fa 0x166004898b005e 0x8c1e983830069) (w 0xddc229807509b2 0x241c28a88c512f6 0xbc4c180ef192e 0x2634370897d05fa))) (q (q (w 0x244c580f7134a 0xd64bf82e11182 0x158a09dc0091316 0x15dc0f3415b89f2) (w 0x3b641e9898106ce 0x261c03f898902aa 0x260c3778383169a 0x1ca20bfc0091316)) (q (w 0x2394641836d09ce 0xd9c051821f004e 0x26042bb81e70c56 0x241c76c85210a3a) (w 0x26141d780ef02aa 0x3a244c186ef12ee 0x26240b6897d0a86 0x19644328a3b105e)))) (q (q (q (w 0x56c4c686e1005e 0x1644c7813b0a16 0x9e004898b124e 0x150c2ac80d902cd) (w 0x59e004898b1d12 0x87c2498c831619 0x57432b83671252 0xa3471083bb0d26)) (q (w 0x2154013897b089e 0x21b44358a3b0ff2 0x262474c865910ca 0x5fc370898312ee) (w 0x3a242a1816d12fa 0x56c4c680091316 0x249c02c898f0a16 0x4ec0b3889d005e))) (w 0x4f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,572010483016966175),(1,38387564200851427920691238),(2,15504023733),(3,16979533911),(4,16711581748),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,6653432566578965880628686281580614),(17,121510062096436),(18,2843647220278054857375376442134439150532067357),(19,8855383010264755142708),(20,7674638256168252850309),(23,15503622196),(24,990902431020949556),(25,1144052860529279200),(26,123157382897716),(27,14429757573),(28,5071152112789361013403091452731526),(36,1117015866312695895),(37,1044949476249731207),(39,113260906135695),(40,279808000370424893023302664236),(42,631422266044234314934670590004),(44,115460801552436),(45,1035951624051941576),(46,9150485859658302169097),(47,292183169117086185146678820896),(49,14020097521899533074492),(50,1843241),(56,936859236700397701),(61,20771479603946580317182993916293070916),(62,80273342496881),(64,12080840756),(66,1376296),(73,47522051017481406482645614444041871364),(74,14020088513050473963580),(75,47522051017484428944849675546907615249),(77,287236245253572983264370827300),(79,138550613057660),(80,2292169806060655839924442538180616),(81,107598678099293235598630948),(87,38387564200847579227545673),(89,515045321926098099812703469702),(90,32038674249289998237229062),(92,106389641527148872808988745),(93,15385147571205036466236),(97,9298059812248247607377),(98,1117003221728174200),(101,6678405983748827086872),(105,139100368904345),(114,62642445476905408454064726708182335517),(120,9408857406568056324258),(139,1139536063473451095),(140,1966243),(141,72543150154257864512987270),(142,77075699505508196780597405),(143,2576175539736011317931827882352669),(144,9482775009797043257568),(145,995397782834733202),(147,14093884489946423287870),(148,1008926177124515936),(149,792726454156722311),(152,106389051217824415813804064),(153,837758051981418645),(154,9335174021863895089333),(156,614090803816416130059610947782),(157,15033860148),(160,279807395833728110513388732462),(163,1153060607593316540),(167,1062975421308903557),(169,292183169190877666690479087648),(170,37388797204987217361324075533915185204),(171,1144052860529205472),(172,2535588436701306430498064354770969),(173,1148557008301703330),(177,1085487370991116421),(182,14429880441),(191,313097166364396563408984729741659120132148),(195,1720444884563640379),(198,9408924968811890991249),(201,77077913344508114605678737),(203,8892344073304956895284),(206,8117414155484079988869),(208,1153061707239112827),(209,13245334269153927553118),(210,548888),(213,89618654216292),(216,309519165813126866774155403312),(217,138554573168781),(226,62871706672328035255042184),(227,9335083949869669720237),(230,851279296895164548),(231,1026915284316102788),(232,9445818464107209556049),(233,77380144848943668400619695),(235,120960037585029),(236,1324083581899038726),(239,812120101569158100485778120709),(244,68009641311112967805321352),(245,109412279853188),(246,1035923583082487942),(248,314474553264290111771061764137),(253,38387564200849228427763744),(254,1153060606586691772),(255,7785431311701242953865),(256,17047003262),(257,16980025501),(260,1022569908321500267456127115302),(263,1159778962943774404862602389654696777102917657),(267,12618036868861905264647),(268,12148088965),(269,1769972931565568044),(271,123708212748441),(276,711654505246326809),(277,702645113142616088),(278,14093884498193834369118),(279,102266259734690),(281,136349710483486),(282,14020088513049668231213),(283,936859236700323973),(284,933444573054567718107344601165),(285,1819524075560099884),(286,115759333165014060978397209),(287,1144037465621373086),(288,628946386297930151885222052014),(290,105016045478050),(295,14765301893),(296,1117010368754556953),(300,10551960975468025610271),(301,115462211051653),(305,63473212974270073294717581424648011837),(314,1144046262788145343),(316,76170738896019683243917379),(319,140204713058509),(321,63307059457464287693702627509697576999),(322,990890882188771380),(323,139654620700759),(327,1144050655062589503),(334,124825649627337670391423046),(336,38388006967746293205008432),(337,13577884560991651110985),(338,136350717116441),(347,10268737622),(349,309519165776233357734404456468),(371,2843688057486007337031160074693521908400062516),(373,37783101291044111924101137),(374,262472305979671133941301526556),(375,57733181517058012800630920),(376,487305287043602413890328299680920874065986),(377,1376281),(378,1139548160517578940),(379,14362288214),(383,1711436585663037499),(385,1076486767530885288),(388,138555177050236),(392,517263761298929448369448164468445996875828),(393,851279847053607069),(394,136349643374633),(395,9335178530957926088861),(399,2576168112700238546999185020272672),(402,99516071092357),(404,13245334270803194994789),(409,14093884494344268242975),(410,105014904504479),(412,8301958157414907936913),(416,1148555357825917087),(417,1335320),(419,108203399286036679835312166),(421,5192920853160968408155732638793927),(424,37783101282034714652778525),(426,1049454175321366676),(429,9335079445721226248392),(430,12148048025),(431,887298196832829572),(432,896305396087570564),(433,950348591616016516),(434,124804368744580),(438,262470492037476336092465086468),(439,999917325649092740),(441,9335097462319832735945),(444,8560320698774204096645),(445,125908712800453),(448,1026932878649892996),(451,108203214796074095909396553),(456,127006345175209),(457,59489565169092874325779411905010057288),(458,8043748802220925706402),(463,9408924968809206644788),(465,14093884498194371059791),(466,136350717378584),(467,1008893187614048289),(468,77077507502626044510847176),(469,2576165636216287407283723330846807),(470,1035945575865442438),(472,13872496543862459400233),(473,124826276857169123925016614),(481,1144051210657726589),(483,9445881522747390787746),(484,122060556394658),(485,13577312605488510992429),(486,3579064714900919623712),(487,9408979020803647176866),(494,15053020595190753755202),(496,923326993851793540),(498,14020088513050675290157),(499,932334193106534532),(501,9445872513350320750740),(502,986377388634980484),(503,125906229543045),(504,1013431426019131444),(505,1376309),(506,933445177517486532621052477519),(507,307041169708493862060008423452),(509,99135754550050072937701446),(510,118209580310580),(512,257522661590274381332865138719),(513,103915929854108),(518,314474552489441284032781615133),(522,2535603292888472296343975930495036),(523,1148557009375518910),(525,9408924968812025708745),(526,123708548292741),(527,13577312604388730732561),(530,119687567288493311217205314),(531,562209947727087625842204203496954823041094),(538,7261949422343466637973225424478281),(540,9408965508355497230498),(553,120959769190533),(559,126035128867289459990233148),(562,314474553264204520835401515040),(569,38387564200851427920756767),(571,1148548761762906278),(572,37783433390982036238041117),(573,34155954870289455863037983),(576,1143998427991883804),(580,140202431144134),(581,1017935026518900883),(584,85771571437601),(591,5152261925421077733302863183552544),(593,123155570753566),(595,1540282755513507910),(596,86321931657268),(598,1148536116574019782),(600,14966915271),(610,113643491687329514616717385),(612,76170591758966841065111705),(615,14020088505353087230043),(616,1148520720860758178),(617,13154820243),(619,131951194325124),(623,139648178307125),(625,106389051190796770332639261),(628,990907379897245829),(629,124826276812124330484375583),(630,123709756448921),(631,1148557009911980194),(638,83571943653400),(647,122408425186410819356295234),(658,131951663906846),(660,631422266118210452859218894900),(661,846764701413171340),(664,1148513574035177634),(666,99515802632216),(669,8707908163813708087502),(671,932334193576419462),(672,1008928926440464542),(673,1376377),(674,1085495067304075400),(675,13208440776058035019846),(676,1040447525889581191),(684,1013402835159777425),(686,5172611205249416624492231422181428),(687,900803494868099159),(693,8302034753246746378385),(694,314474553374930035568724746310),(695,124826276857168573095288894),(696,1335449),(697,15369576611),(698,139103053660256),(701,15436906723),(703,114853413662641073013882917),(706,120410617389204),(707,626470203840244957347201654932),(708,14093884491595489198127),(709,107599010140684363212816420),(710,14765670533),(711,140204443664480),(712,1711466822836895851),(714,87971199090823),(715,1148557009375166637),(717,9408979020802640289954),(721,108203030288100962368938063),(724,1153060607928795284),(727,13872496543863264813144),(728,2231322579063421640011813977997385),(735,34897321296803696484846055595743661010020081106975),(738,314470925933316346884064354312),(742,4686022482261116076063),(747,14094852773211552800799),(748,136904298406012),(749,16711999713),(751,1013398987137556628),(753,124830114018639879542079575),(755,9445881516150320627874),(759,72846377778403339872559238),(761,140200551743609),(762,8855419053362740609158),(777,138551150108828),(778,1135030266232430748),(779,1008924524299714656),(781,2576175539736011340464121482543136),(782,9187491968584946090036),(784,14765236371),(785,684627416702812201),(786,72846082454832482526281868),(787,1556643),(790,125909182669001),(791,1013397337601638536),(796,12986944728738332016657),(797,3671556889649805476351709518012508),(799,623991300413729154540505931863),(805,111225787599531549271654441),(806,1135039063399170220),(807,123151745007640),(812,931003453578095832842183049268),(815,77380661308222741928943668),(816,19948973304261589441044484),(817,13503584177088541343790),(826,1117018613817221240),(828,77380661434356521609183406),(830,86871082541081),(833,87971199082632),(834,8560104494653659848837),(835,626467786025566774630070681732),(836,14093884498193834369086),(837,137454121795765),(855,139103456469188),(856,77380144848943670346965168),(859,1148550411231920335),(866,38388006967746293205024816),(871,4686036006804967432262),(898,13208413752811003355174),(909,1148555905836744852),(916,1711436585126035516),(922,120960373203097),(929,139104395993248),(933,9298167931629485654164),(935,1116972980930379801),(936,1139540462862303419),(940,1144031963364728927),(963,1787965337157812228),(964,8855464086055177527368),(965,140754200338601),(966,140200551743650),(967,1139514621721690274),(970,72846082459332233862955144),(972,3350799),(974,9445881522745175875746),(980,12752167047),(981,3547421),(982,309519165997544756919495245870),(983,810733705035423876),(984,3547423),(986,3252519),(988,3350823),(990,99517749108884),(991,14499618272979467206722),(992,1148541615004549255),(995,1035932379846656168),(996,9335183030162929844424),(998,815249400767201437),(999,14020097521899533074524),(1000,77078356174455570609537186),(1001,111225787599531549473415216),(1003,14942340130748496445506),(1007,77380587633858430155210914),(1009,9445881522748464136354),(1010,3547457),(1011,1032478869355459468289835941907),(1013,111225344864159682825822285),(1014,8265145769249180598430),(1015,3318087),(1019,3481929),(1020,3514697),(1021,815249399357612093),(1023,14610298737421724516418),(1025,1026900988382969956),(1026,900800198816596040),(1027,1134987379439861884),(1028,109961431023646),(1029,125906229469332),(1031,1013429776953188487),(1033,3514711),(1035,38388006967746293205229641),(1036,1843368),(1037,1013429776952729733),(1043,3514721),(1044,34156213156237184156237841),(1047,3416421),(1048,3449189),(1049,3481957),(1054,3449191),(1055,3481959),(1057,1153060609002791112),(1062,963850593599782998),(1066,3481969),(1067,1035908187637710950),(1070,16711999689),(1071,684627416702812184),(1072,1008886589873487968),(1075,314470925933343354736590790688),(1076,139103322128532),(1081,657604719426961424),(1084,38388006967746293205008422),(1089,38388007003775639510253630),(1090,125357748822163),(1099,85772174868508),(1101,887312492832915590),(1103,8560194566646207381639),(1104,4685909892270431797279),(1110,13577312604388730732585),(1113,9335083936124767641736),(1117,13577366650332836864017),(1121,572010482547023901),(1122,4464634540025644245065),(1135,12986944728737324933137),(1136,572025878662783007),(1140,9335065921724982919302),(1147,9408924972108949561510),(1152,116010624778388),(1157,711649014467035166),(1168,77078319244940828349309135),(1169,123709488013469),(1170,14020097521897922011165),(1174,4685981958111478079561),(1176,8117382633035467374724),(1183,500914421643819640010504582637496452988972),(1184,8377269068686498840691419797708870),(1186,125908511432852),(1188,8412530547011919970441),(1189,963857191877648518),(1190,9150490359409638965264),(1192,74960817064825511073480744),(1194,65894242622850078675615876),(1196,140754468380829),(1200,1117012568181407864),(1205,1711436585126035509),(1212,108312768225412),(1224,1031448572972048548),(1225,136349710581880),(1227,103367843513966311968006217),(1229,1153061709319733421),(1230,8449572666591493243033),(1232,9408924972660920205478),(1233,16912769076),(1234,1139528365549494324),(1235,9445872508401713160340),(1236,76776124638460726039216215),(1238,109963310866579),(1240,9482639885309171630216),(1244,139104932995241),(1250,616566985794377865346520776836),(1273,125354594041886),(1286,77076068471913219095765140),(1290,8227792856207959187529),(1291,125906699329705),(1298,103366958043230825345597513),(1299,103366958043227526810714191),(1300,76473782579684608089497653),(1301,99517413433477),(1302,846776247090651269),(1303,14093884498194169839678),(1304,7261830582517546880699940540317702),(1305,9150242659781671559193),(1306,2535605767862373051751216791896108),(1307,3383639),(1308,7261830582517546880698291272876038),(1309,3416445),(1310,3121505),(1311,34155954870293305093595168),(1312,77380661420840224095264902),(1313,1071984270166614182),(1314,1026920232118329476),(1316,8892344063958369771656),(1317,544759509646406076895413289100),(1318,1031423832416747653),(1319,16846127252),(1320,1153060608667254932),(1321,59487172050283684179602609361300283490),(1323,3383679),(1324,3137917),(1326,115462211281029),(1327,138002199650437),(1328,3121521),(1330,1148557009912430812),(1331,108203214782563847118823494),(1333,120960373399705),(1334,309519165702405850142901403680),(1335,470471015927901549889426481225),(1337,108207678930658481849278534),(1339,1148557008368713909),(1342,8596867351469420511256),(1343,8707894651363880632489),(1344,2393564522011669832017055712854048),(1346,240188780625111996147993804832),(1347,14130642861308592652320),(1353,314470925933343354736590716945),(1354,129757943210147),(1355,8486529217774857560160),(1356,16711983305),(1357,140754200436937),(1358,127006345150633),(1359,84122639171612),(1360,120960038019220),(1362,10939768893),(1364,1335417),(1365,3137905),(1366,3023207),(1367,16711753897),(1371,1080948033208582196),(1372,15200554017583478210592),(1374,12617949331),(1376,7933005284632488460420),(1378,14765711508),(1379,69289579402852891287114965495422181477),(1380,12618036865012607426579),(1381,1720444885033213983),(1382,123155973701728),(1383,1117002664724062233),(1384,12617949332),(1385,16040476847),(1386,16711983273),(1387,1116972980930379896),(1388,8855464059666629992472),(1392,12148039708),(1393,3449209),(1394,3383655),(1395,1335349),(1397,140204712927420),(1400,140204444623017),(1403,15237582613719718486078),(1405,140754200436905),(1408,106389641527148872540086289),(1409,9187509969790390550692),(1411,112713432014996),(1412,963849490866249769),(1413,13909376504717382402118),(1415,2576175541550174941234547688718396),(1418,1044961022799585444),(1419,1031423832416821381),(1420,86871619936289),(1423,3449175),(1426,3449161),(1429,2109610787560398836092710112460808),(1430,1153061709319880926),(1431,85772108308513),(1433,76171182140357687318487176),(1434,11806488197315359408159),(1435,10939957300),(1436,136350113235064),(1437,13208364209366677250121),(1439,2535603292888472287334577115463712),(1440,11990861078954968186946),(1441,63145550647122476797166260155119534116),(1442,12148048020),(1443,12654930360857547841574),(1446,8486403092793753395252),(1447,137454121795771),(1448,139100368904325),(1449,14020097521899197399100),(1450,2535588435190149223542019976560672),(1451,106389641527147772021833753),(1452,2535603292888472296343975930331168),(1455,1148555905367113890),(1456,14020088513050675388461),(1457,12617949348),(1458,76775645027646455489609894),(1460,1022576859644949537476464681022),(1461,2535581005434293326934769056317472),(1464,1157562001888608368),(1465,77380661434362018496241826),(1466,103366241173637),(1468,900799097895395409),(1471,126458200178887),(1472,1153061709319880894),(1473,14094073949),(1474,12080971801),(1476,1135033560404377661),(1477,1148555359906676895),(1478,29319919509905216216023072),(1479,125908846542981),(1480,125908847050953),(1482,16779067539),(1483,117659019165749),(1486,279805582297442758076450619465),(1487,53199193175658590463164552),(1489,136354877857879),(1491,11806425148020893155345),(1492,38388006850629059836379167),(1493,103367696007569365969592390),(1494,9298019300196190748820),(1496,366468034729768109081692176401),(1497,14430011540),(1498,304568916554973918433905401888),(1499,1135017067729715261),(1500,125355601207437),(1501,631419243840446821342454792354),(1502,120959769223301),(1503,108203214782563847118676038),(1505,812122821762932697843678453768),(1506,14429888645),(1507,12617949317),(1508,14093884496544566927454),(1509,2150128559605231334346751075393563),(1510,16712081577),(1511,314470926191642825358326612016),(1512,1153061709118423103),(1514,136905372795105),(1516,139650795937950),(1517,1044962122512515238),(1518,1144046262788169905),(1519,117658348617861),(1520,17114800353),(1521,3121509),(1523,136353871331448),(1524,20771581045703950444968155034079952928),(1525,113643491687329514750935113),(1526,3969690555134157295794631275832247299990831150),(1529,2292184663456931943283924251574304),(1531,314470321470415540720478142508),(1532,108203214755541698256355366),(1533,896315842521899142),(1534,136905372737737),(1536,136905372737705),(1539,13208332683068834390054),(1541,815249399827603589),(1542,703177750965524787600768081940),(1544,886403456061535570322036416582),(1545,99517749035161),(1548,8486358055704008655001),(1549,905311496569036933),(1550,1008916275814670423),(1553,13154549853),(1554,16711999717),(1555,103366241173657),(1557,127006345150639),(1558,3088727),(1559,1697908742471475270),(1562,8855473066865884733464),(1566,11946737727),(1567,8855401035659521876039),(1568,115461875736729),(1574,8560194562797044039812),(1576,7047471485557815869588),(1577,1720444884831887391),(1579,1711436586065690677),(1581,9445872508950931742893),(1582,38388006981251043833643039),(1588,4686035993059998187551),(1589,1035925232349929606),(1593,16712081633),(1595,272378244514564324466952429638),(1597,99517144924293),(1601,98966516506685),(1602,1324083581899038729),(1607,633901773896658357116427010258),(1611,98966315237428),(1614,1148550411634622633),(1615,76473782579620835676889141),(1616,12987016787981905764377),(1617,6493974569610130817105),(1618,9445881516150522241214),(1619,126035128867289459990429732),(1620,77380587593326032837787810),(1625,1117018059497611305),(1626,106390158035981287140098077),(1627,77380587498728999716487330),(1628,8892375574860163776647),(1630,7674777890300112208007),(1631,120960373399709),(1632,12618036865563303231561),(1633,1148536116574019785),(1634,14765432979),(1635,120960373399685),(1636,1540353674013499462),(1637,8117513257767505510534),(1638,815239503753126021),(1639,14130629332913497563162),(1642,14020097521898996146236),(1643,1711436585662906427),(1646,9150346253019401756792),(1651,9335137994716478775460),(1654,309519165702405850142901272593),(1656,108312969494662),(1658,8486204919017993150497),(1659,631425591586668718407550746814),(1660,1144031963700273247),(1661,9298167939327006572692),(1662,12148048029),(1666,139104932995273),(1667,1013431426018943123),(1668,2271899778577775274351287710793772),(1675,1139547059999326328),(1676,309519165813126866775161995317),(1678,9150670547930928717944),(1680,1026936177184374916),(1682,1080973868241920017),(1683,9408956494009484279928),(1686,1008894837687263376),(1687,1121528257067221088),(1690,70126184003803232857030790),(1691,111225787599528250737033264),(1693,7674705809612907577480),(1695,124826276857168573565173847),(1696,138000857333908),(1701,13614134027244725207072),(1703,118210990350469),(1711,77077839584549018143350918),(1713,86871083065377),(1716,127005539819679),(1721,2535595865248236584062326535585824),(1722,107599010100150317097787465),(1723,1067478469435760772),(1724,65894242622850079749456006),(1727,109412279795844),(1731,13577312602188096593959),(1734,14020088513050675216429),(1736,125908175888532),(1737,2576128491667288936085707345477676),(1740,87971198992517),(1741,110511657263237),(1742,16980582625),(1744,1035950524204638342),(1745,2535588431865492539137347690135584),(1747,8412530547011919970436),(1750,2039913),(1754,12618036868861905264713),(1756,14056855885013754445856),(1759,14765711556),(1760,292183169190877665041144496160),(1761,72846082630499809720066185),(1762,16712081639),(1763,16980582641),(1766,14093884491596093382687),(1767,14093884491596093440062),(1768,14093884491596093464607),(1770,547233272554991255436640575520),(1773,12986944725439730024479),(1779,52896666541324006669254792),(1782,139102650605716),(1785,16712081637),(1790,9335137996365948010660),(1794,1157564205609951385),(1795,139102650998985),(1796,106389641527148872540037137),(1797,139102315061401),(1798,139102650605721),(1799,1153060607593439420),(1800,125908846977172),(1801,1031445274437263513),(1804,125907571515539),(1806,9408852908469007302810),(1808,13577312605488242302993),(1809,111225344864159682556985361),(1810,2695489),(1811,17114800369),(1812,16711999657),(1813,314470019017617729175188652064),(1814,120960708747417),(1816,8560226109437798195345),(1818,13577312604388730871825),(1821,14093884491596093440031),(1822,70126147096801536703266948),(1823,8892375602350102446216),(1826,1148557009375502556),(1829,110514140364953),(1830,1153061709319626942),(1831,125906229338245),(1832,17114833145),(1833,139103322128580),(1834,140204713017569),(1835,1062975420302393508),(1836,1008892084880678937),(1837,9150666049822886010953),(1839,11275280437),(1840,815249400700018821),(1841,131957302001805),(1842,31133566520766339901628454),(1845,1026935627428962436),(1850,1153060608063275196),(1851,16711999541),(1856,8560226109437932413063),(1860,12080840825),(1864,65894058146376852752597022),(1866,124809201172684),(1868,8855473082259047522356),(1869,16979828883),(1880,500914421684384458613345004665379018375214),(1881,1008890439170834528),(1882,136354475016245),(1883,16980336836),(1884,14161526950),(1886,71637267518371770322288772),(1887,107602515179684354985713700),(1888,1008889887535661109),(1892,900803496478711895),(1893,67797767473017683897890856354648948765),(1899,990880988732227716),(1900,1031438677367398553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739443 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38741b381330935 0x25ec21e81970776 0x21b420d85690ff2 0x197c37d83f10442) (w 0x14a4173839f0bce 0x25f40bf80270ee2 0x1bbc744854302da 0x1b842a5802f1306)) (q (w 0x4ec285815b131a 0x262c4938059131e 0x18242a140278012 0x157420d83f11242) (w 0x4ce4bd80091316 0xc9c4c08a730ec5 0xa342a183531db2 0x6543f28ae5113a))) (q (q (w 0x220443a81610aca 0x23946418311004a 0x262c37784d909f6 0x5764bd854b0012) (w 0x262474c8155050a 0x1284460897b0266 0xff44be84bf0976 0x142c0ad898d004e)) (q (w 0x260c004898b124e 0x4ec02c898f005e 0xc6018897a804f 0x1d8c4c086510fa5) (w 0xd4c2a183271db2 0x22743f28855051a 0x15940ca888110fa 0x320c012831102c2)))) (q (q (q (w 0xfc427d853311ca 0x3a640aa803109b2 0x263c01789831312 0x263409d854b00b2) (w 0x244c580f7134a 0x154099402592f6 0x269425d8025073e 0x244c580f712fa)) (q (w 0x4ec2a58059131e 0x12fc1fe897c804b 0x244c580251182 0x152c02a839e804b) (w 0xc446281328063 0x9c02c898f1306 0x26944c6897d0dc2 0x244c5808101ee))) (q (q (w 0x1962018c13b005e 0x150c0bf8031185e 0x25f44d2898d0dc2 0x9c012808101ee) (w 0x244c5802f0276 0x1bbc5858658804b 0x1b844be847d1306 0x9424189a5131a)) (q (w 0x9e004898b005e 0x156c62e815d131d 0x43c26c80231906 0x241c06c8453083a) (w 0x25ec0ff80ef192e 0x260c49380270976 0x2634370897d090e 0x26240128483134a))))) (q (q (q (q (w 0x244c5802f1d32 0xddc01183d2804f 0x7fc64b802388a6 0x249c0138383169a) (w 0x120c4be8487005e 0x1cc2a14027804a 0x3302018c0091316 0x1bbc25d8beb185a)) (q (w 0x3174099898e80ab 0x8c26c8c831b42 0x1544bd8453083a 0x325c07989070062) (w 0xbc4c1802701de 0x2634370897d08fa 0x262c0128483134a 0x244c58e890012))) (q (q (w 0x26004898b006a 0x13842a783f90e45 0x96205808e8047 0x9e37884bb0df5) (w 0x75a017cc111791 0x1c6c004403189ee 0x369c06384d6806b 0x37c06684d680b3)) (q (w 0x4ce3848b0e8103 0x144c6e086c9063d 0x36c27b8aa08277 0x56e1cb83d082ab) (w 0x286a0aec2190011 0xa9c3f34167800e 0x40c07d84d682db 0x3314127836282ff)))) (q (q (q (w 0x121c0824197892a 0x75e04f88d8833f 0x27420f3c007139d 0xb4c00441f3800e) (w 0x83618489ec83eb 0x232a111c2d31191 0x35c15b424385a6 0x217408b81568493)) (q (w 0x235407b89d904d3 0x11e435f8bb484e3 0x5bc18988f909ca 0x27c3c686e71856) (w 0x12d428a82710fa2 0x3dc07789d91232 0x3cc02c8bc71cc2 0x46446a885d138e))) (q (q (w 0x27e15489e913ee 0x45a138c33d1855 0xb7404f428590ba 0xfcc004409f92de) (w 0x309471485db013e 0xa9e2c6817e813f 0xa9a15ac4830a0e 0x21744b142a78906)) (q (w 0x25ac43f882716ae 0x60431582a709b2 0x1df2173c96912e6 0x46438087cd04e2) (w 0x130c1a888e30552 0xb9c004885d12c6 0x2412173c97312d2 0x2d8c08080091186)))))) (q (q (q (q (q (w 0x25d401b858d0e6e 0x1c0472888e302fe 0xad61738483056a 0x309415a80f7117d) (w 0xad604f85db1c52 0x22173c5351689 0x5fc01b82e705a2 0x22e215ac2b50206)) (q (w 0x2e12173c0f70202 0x5fc15a8e29178a 0x3a4037807c856b 0x63c03ec10f0b2a) (w 0x1cdc0cb42e981aa 0xd74613870102ae 0xb74464824901e6 0x21408c82690552))) (q (q (w 0xb7446642698012 0x22dc25a835085fb 0xbf617e82dd118e 0x18543f685ab0ec9) (w 0x314438d824f059e 0x36c52280ef0e06 0x21743e682fd06ba 0x4643e882a904e2)) (q (w 0xb740eb42fd810a 0x4643e8808505fa 0x1394653885085fb 0xc4c22588ed115a) (w 0x2d1416289bb035e 0x18ac464824910ba 0x27444ee82dd0baa 0x9a43e8827105fa)))) (q (q (q (w 0x39dc00482a9010a 0x38a408c8c25056a 0x2d0a124c09f0bb6 0x18ac373882f1476) (w 0xed4664876484d3 0x192c45686510772 0x1eec406885103f2 0xb3c0d781d504d2)) (q (w 0xbec3c68b5f168a 0x1645e38e6101ae 0x18ac2ea811901e6 0xa24154827113c2) (w 0xb74465405992ce 0x1664b3805903f3 0x273c02c885d1379 0x16438f815680b3))) (q (q (w 0x16414289ec80b3 0x2f140bf4059939e 0xb444b3405980b2 0x38a404f80590012) (w 0x16612485db184a 0x16204fc1230285 0xc4c0a440599b8a 0x50e16e88da8247)) (q (w 0x55e26d870b0829 0x9a2124c4850b09 0x28ec315845f0afe 0xad61628008850b) (w 0xf1a06dc0db0011 0x203c6bc42c58ece 0x255217ec46108aa 0x93c48043118022))))) (q (q (q (q (w 0x23a191ccc701c6 0x91e05880ab048e 0x13c41a7c0170be9 0xd3a1bec4ff1a0e) (w 0x21c23a434f8036 0x46e005811b028a 0x221c5cd25115d 0x38400442038406)) (q (w 0xc4600b8310871b 0x54e28684dd02a5 0xe7e2798503069d 0x8b41daca5919a9) (w 0xeee55788c68773 0x11c4438277158d 0x78419386890d8a 0x1e2440286e70f52))) (q (q (w 0x26b456a8219137e 0x2f844e680591382 0x36741848c01138e 0xa0c15041f583ea) (w 0xc1c3678c5710f2 0x26fc3c487090ca6 0x300456a85d9138e 0x1bcc0fa88c70c3a)) (q (w 0x1644e189c1139a 0x7d65578be103de 0x346210cc28d1669 0x34d2141c5770b7a) (w 0x141c5de43c186ee 0x13cc01c849487e3 0x18c401040398e2a 0x10c459640218c56)))) (q (q (q (w 0x2c1a1fcc53d095a 0x2dd400443fd81aa 0x101636a849687ff 0x102e05880290105) (w 0x220b6c70d02d9 0x18ec00444159246 0x17e26d805e8837 0xea61f485390751)) (q (w 0x2a02156c2ad0011 0x164c6d3441d9b46 0x126c19189010e06 0x22223c4950dba) (w 0x3840914455978e 0xc606c803081c3 0x22091c3190011 0xb0c00441b98372))) (q (q (w 0xb1e16380088587 0x2218cca2b0011 0xb2c00442c98592 0x116e51680088597) (w 0x2206ec0dd0011 0x33c00440c7818e 0x35e06b8008819f 0x22071c0e30011)) (q (w 0xaa400441bf837e 0xc8615983208553 0x2215ec2bd0011 0xaac00442bf857e) (w 0x7060e080088557 0x220e5c1cb0011 0xb04004445f94be 0xc7618e80088583))))))) (q (q (q (q (q (q (w 0x2218dc31b0011 0x2d8c004446194d6 0x12365a8800888eb 0x22189c3130011) (w 0x310400444ab968a 0x13763de800889b7 0x22278cbad0011 0x1e7400444ff8f1e)) (q (w 0x147660580088a1b 0x22290ca4d0011 0x24c4004452998f6 0x15764a480088ab7) (w 0x222b0cad10011 0x29740044563910a 0x15fe3e680088ad3 0x222c0c7a90011))) (q (q (w 0x381400445859c26 0x169e44d80088b27 0x222d5cb170011 0x304c00445db8d0a) (w 0x179673080088bc3 0x222f6c2b31c79 0x202c00445f59a9e 0x18ee67e80088c3b)) (q (w 0x22320cc5b0011 0x333400446439996 0x192e4ac80088c8b 0x2232ccbfb0011) (w 0x393c00444e989d2 0x100e15984028cb7 0x22069c0d30011 0x47400440cb8196)))) (q (q (q (w 0x197e50b8008823b 0x1a1a333ca0d0011 0x19d4004466f8566 0xde61bc80088ce3) (w 0x26a233accb70011 0xe4400446778566 0x19ee45980088723 0x220a7c14f0011)) (q (w 0x1fec00446819952 0x13be27780088d0b 0x22343c2b31389 0xacc3d7468f95c2) (w 0x1a5e66280088d2b 0x732345c68b0011 0x369c00441cd8566 0x134e26980088d33))) (q (q (w 0x2234dcabd0011 0x29dc0044135826a 0x1600280088d3b 0x22159c2b30b21) (w 0xfbc00445358a6a 0x71e0e3800887df 0x22276c4ed0011 0x240400445919a82)) (q (w 0xc9619280088d3f 0x221aec35d0011 0x65c00441d783ae 0x5560aa8008832f) (w 0x22191c3230011 0x111c00446a5997e 0x260708008888f 0x386243854906c5))))) (q (q (q (q (w 0xe4e2bb86530725 0x152607e80f91099 0x4863b281210ec5 0x1aae00b80111d21) (w 0xee432984a114cd 0x1ab60fa88188943 0x1192359c6670721 0x395a35dc331051a)) (q (w 0x6ce01e84970366 0xd1a360c5df0091 0x144c1d943478d7e 0x133420389608767) (w 0x1b0e2418cc2899b 0x1b6406c81cd0b39 0x2e3a0e6c4930936 0x1b2423c46cb81b2))) (q (q (w 0x175c48d46bd8d7a 0x175e52b8a371672 0x1312366c2d311ad 0x27c0a446d18dc6) (w 0x526237840a813f 0x167e30181c10b3d 0x14a2372c0db0ac1 0x229237ec81901ae)) (q (w 0x171c2ac87119762 0x27744e8830701b2 0x276437e8d9d15aa 0x274c40c81f51802) (w 0x1a2237ec2b700b2 0x1bf44ed43b5876a 0x1c562438d208dfb 0x1a0c08780d91099)))) (q (q (q (w 0x1c6e03c818901da 0x1c764ed8aaf1375 0x4ba390cbcd13b5 0x243c0bd8bcb0572) (w 0x1954174871b11da 0x1a340da88a50cae 0x20c442a85831176 0x220443d887d0f56)) (q (w 0x275468c872906d2 0x1bac2e08577132a 0x2764225862b060e 0x1c7456a89d10e42) (w 0x1644e986fd139e 0x35438846eb93b6 0x1bac27288ed05d2 0x273c183872113b2))) (q (q (w 0x2b544e885c10dfa 0x276c02c89d30e3a 0x1c46077890e8dd7 0x38844278a571ba2) (w 0x194c38e85c1139e 0x276402c89d313be 0x26e47288ad513a2 0x1bf44ed86eb13ba)) (q (w 0x23b4461890e8e3b 0x1c7445282e90e36 0x26e44ec86fd139e 0x1bac4ee8e5113be) (w 0x11c405946eb93b6 0x21c52583e907c6 0x3400580d101de 0x35c15b400d831e)))))) (q (q (q (q (q (w 0x2cc29482b68167 0x371c4ed40b38dd6 0x2e5c22a82b681a3 0x1464198886705f6) (w 0x1644e980b312ca 0x276437e89cf13b6 0x3460b080d107c7 0x277c49b8b9709dd)) (q (w 0x277406880b313b6 0xfa60598b9681a3 0x106a238c65b056d 0x11c44e886e70552) (w 0x274c06d844709b2 0xfa44ed80b300b2 0x389c4ec444781a2 0x2c22223c9db088e))) (q (q (w 0xbec5dc8465015a 0x54422a84ab0122 0x1aa415b810b021a 0x1c0438185f90d4e) (w 0xcc4517888f0f62 0x33e40b080b312ca 0x1644e986f30296 0x1bf44e7844713be)) (q (w 0xf8c4ed83e901a2 0x1c4422389df02c2 0xadc1f482a90a3a 0x2ce39c864c8123) (w 0x3461ef845d048d 0xf2086c0d51b21 0x7260e4859d04a6 0xb22123ced907e5)))) (q (q (q (w 0x91c0e5814f0166 0x14fc1b08e110392 0x1b6436e83df072e 0x7fc1ed85fb07a6) (w 0x2dfc1ba8e190ae6 0xdd41ed83d30bd2 0x38642b981ff0906 0x53e20385088167)) (q (w 0x6f468e84090c99 0xdd44c88aaf14fe 0xfcc05984850db2 0x72e2148010837b) (w 0xc420dece5f0379 0x29fc1eb84090852 0x121436c83750c06 0x2cc70c857303fe))) (q (q (w 0x17b41b981ca848f 0xbd20e5c6d907ae 0xc441cf8409039a 0x1d02129c4850daa) (w 0x3cc1b141cd839a 0x144c6a58690856f 0x10e451042c98ca6 0xadc0e482c905eb)) (q (w 0x22c447d81790516 0x25c44f58a19140a 0x1b642418e5f0122 0x734283848f09b2) (w 0xa2c16441c98daa 0x281445888fb02f2 0x2444b889eb1432 0x49c0ea8c3c82f3))))) (q (q (q (q (w 0x295c36e86530766 0xa2c349884f05ea 0x27ac50c8a051162 0x192472f809112e2) (w 0x116421581c90c52 0x17ec2f48253085a 0x6f40e585bb0bfe 0x7fc24186d506ea)) (q (w 0x15cc05982fd087a 0x49e1238e19090a 0x71c283817905e9 0xb24510417989b2) (w 0x5e43c081830eba 0x27ac04884d9087a 0x2864458828b140a 0x16ec2f4854312e2))) (q (q (w 0x1164214842b07ae 0x2a641888457085a 0x91c0938585080e 0x120c0ff80b305fa) (w 0x15cc36a86d9090a 0xd3a059ce1906ea 0x18b427b880f197a 0x135c0358b9106ea)) (q (w 0x49e059825b1c32 0x1ac301805307ad 0x96c70c84d702f3 0x136a0dec3750166) (w 0x6f41ba80b307e6 0xf440358360837b 0x1fc34341c787b6 0xd8456b836507ae)))) (q (q (q (w 0xdd426d8e190ae6 0x6f42fd80b304b6 0x72e2fd87028393 0xf5c1cd899d07e5) (w 0x17ec26d81c900d6 0x6f42b983750166 0x397c1ba81788393 0xdd405984db0392)) (q (w 0x142403f866e82f3 0xd841f6836507ae 0x71c203846902f2 0x2e4412d81bd0bf6) (w 0x386405984db021a 0x14ea059c3750ae6 0x4362848e950c7a 0xb5405981cb0d99))) (q (q (w 0x6f605986cc82f3 0x56e00b845702b5 0xc440ad837907cd 0x2c1c6c882490db2) (w 0x134c2fd8573071a 0x4320e3c37502f2 0xd8c1e8849308d2 0x15cc1b083e107ce)) (q (w 0xdd40bc84d30bf6 0x118c025410d838e 0x1b642b4404b82b6 0x12c086415b86f2) (w 0x17ec0bc815b06ea 0x43617180848097 0x15cc2fd815b1afd 0x71e1ba817909a6)))))))) (q (q (q (q (q (q (q (w 0xfb40e3804707ad 0x134c2b9815b0096 0x12e1ba85fb02f2 0x56e24384850621) (w 0xb1a0bcc10d0749 0x1e343af41c7819e 0x235c30182a48393 0xb744a841cb8166)) (q (w 0x134a0e6c0b311ae 0xb40e6c1cd05a6 0x235c1ba81cb162a 0xac0e642478166) (w 0xdd412386d91b22 0x135a0e6c0b311ae 0x12c4a285f5019e 0x14c32c849a848f))) (q (q (w 0x2cca129c3750ae6 0xdd42cf867b0812 0x72c1ea82a50096 0x73405988d706ea) (w 0x2cc18a41cb84a6 0x19ec2098b3284a7 0x94c4b886030b3e 0x73402583750396)) (q (w 0x12920dec1bd0097 0xe3c51b8ae5177e 0x2dca0e5c5110caa 0x32920e6c7130eb6) (w 0x113431c42538ee2 0xa965438e3a8517 0x2d2057c4bd015d 0xcbc2c440b5808a)))) (q (q (q (w 0xb26220868c856f 0x16a17acd87068d 0x36d44ed405b80b2 0x1adc4b042fd9392) (w 0x1d0a188c4f904fe 0x1d0c2c343478316 0x64428080d5092a 0x1cfc0fe87c886c3)) (q (w 0x23ea0a3c4f9028e 0xbec46b830506c2 0xc141b088ec83fb 0x9440fe84bb1192) (w 0xebc17d81470eea 0x246c66e862e828f 0x7f643484871b3a 0xf1a1b0c52308e5))) (q (q (w 0x1dac72a86471a4e 0x93c76b437389f2 0x12ba1bac35d01b6 0x28140ea8389168e) (w 0x27e408b8a9d1d72 0x18f436e847d0fbe 0x294443484030e66 0xa1c3a181910b52)) (q (w 0x210c1888a210a46 0xdd41a3891b0eee 0x12425e88d709f2 0x2b5a08bc953075e) (w 0xa1e06c80c901e6 0x45e25e88d7022e 0x235a188c56f1409 0x8621a3c4bd050e))))) (q (q (q (q (w 0x15640fe88b102ca 0x254c27c837507e6 0xde436088fa86f3 0x2fb21bcc04912a6) (w 0x1c3c4fc8e5b0832 0x4415b86b90d8e 0x314c19986cb0062 0x20640fe8ed70a46)) (q (w 0x1f6c3ee8a57105e 0x126c1b38953135e 0xd1c434848509f2 0x12f446b81171432) (w 0x7f637a83af0092 0xdd40a386cb1325 0x13e44a984bd11ae 0x51e24e83af0092))) (q (q (w 0x28641a381fd06f1 0xebc25e88d7022e 0xdcc4d34147828e 0xd1c0a38a210ed6) (w 0x45c1d7804912a6 0x19e4201873e822f 0x68c2a341478e26 0x121c2bd868a8347)) (q (w 0x14d442f861d006a 0xaa41c882cf03c2 0x11c09541fd82ba 0x1e3429a81b90532) (w 0xaa445e81fd09e2 0xcce0ae885e856f 0x22e462e84d90d49 0x236445e84f1066a)))) (q (q (q (w 0xb5415484dd000e 0x231c76484c4868f 0x22244658ae31492 0x236c1988acb023e) (w 0x11c45b82b71172 0xe3446c80fd00a6 0x1be40bc80070a6a 0x8ac37886e305aa)) (q (w 0x1c46c82d5071a 0x233415482b5023f 0xb5437c81790cbe 0x40c07d83328457) (w 0x1be40bc822b05ee 0x40c42f422b85aa 0x1c17b833381f6 0xb3a1b9c2d502ba))) (q (q (w 0x65a1bcc2a90cce 0xece46d8c5d09b2 0x233437188bd06f2 0xeca1e3c2a9058e) (w 0x1b8c17d88bd056e 0xb1c115837311b2 0x233419988c9023e 0x217c07c88b90552)) (q (w 0x1be40bc82d502ba 0x15fc0ed83c68767 0x217c07c88b90766 0xdcc46c82fb117a) (w 0xccc464811f0456 0x5e416a82a902ba 0x220a1d9c8cd0df2 0x182429183311d92)))))) (q (q (q (q (q (w 0xde465c88db0b76 0x78415488bd0afe 0x3ae45c18c5c878f 0xf1c15b84f111b6) (w 0x3f40f080471172 0xccc464811f0766 0x1b8c0ae837311b2 0xaa437c8179119a)) (q (w 0x47e11582fb05aa 0x14d40f080470421 0x47c30e81c10bfa 0x47e16a86f902f2) (w 0x8ae61a800515b1 0x3ae215bc2ef059d 0x65c24a878d03c2 0x106c25084d911b6))) (q (q (w 0x9a441d84dd117a 0x187446682c7035e 0xbbe15482b505f6 0x3841a3878d11b5) (w 0x231c17788cf0722 0x232437880270df6 0x236413488650666 0xbec1b981af0dc6)) (q (w 0xad416384dd119a 0x235415488bd0c3a 0xb540ae811f0456 0x2b2a013c6f902f2) (w 0x11d2070ccd514b2 0x1e34177c1b9056e 0x233445c80e111b6 0xe4400280fd008e)))) (q (q (q (w 0x40c46481e1117a 0x11c17743338552 0xaa445e81fd0f1a 0x128437d41fd83c2) (w 0x1b8437880e50652 0x8ec34440e58616 0x28ec52b87d716c2 0x218c11c851b0a3e)) (q (w 0x1bc437d83ab10ca 0x8ee32987090dc2 0x8ec7648603113d 0x236c07288cd0382) (w 0xc2c19988cf03fa 0x22dc464800711b2 0x14d41c681e10206 0x47c46a822b004e))) (q (q (w 0x69437c817905aa 0xcbc6c9402791a2 0x1a241168239030e 0x2d844318a570ca6) (w 0x39638488651476 0xe8c32e851f084d 0x1b420bcca57146e 0xeec04241878976)) (q (w 0x8ae54c88c683fb 0x3172116c65f0109 0x357c2da423989b2 0x26e4042423b8b66) (w 0x24417988c885df 0x24411143298df2 0x24dc27782238df2 0xcce0e08b02865f))))) (q (q (q (q (w 0xcc448784550a91 0x135c07c894a868f 0x32841c943738b02 0x1edc3df87ef0996) (w 0x97c21081d90f66 0x209c3f5814d02a2 0x1143d8883d10aa 0x223c444888b111a)) (q (w 0x33e46e884730006 0x16f41b98335121e 0x11542b089d10372 0x26544ea865f08ea) (w 0x194c37981ef126e 0x60402c89d313b2 0xd1c37c80911192 0xcbc3ba89cf13be))) (q (q (w 0x1163808dc70652 0x11c05880250151 0x9cc5498105114a 0x66405f8327048a) (w 0x152436f82cf19f2 0x70415e857b03b6 0x277c02c89d3126e 0x1be404888c90302)) (q (w 0x960df82fb139e 0xadc19a80471295 0xaf615f81db06e6 0x76c15e802b056d) (w 0xc7401284ab057e 0x114398831b09fe 0x24449b87010eea 0xca46e389d90df2)))) (q (q (q (w 0x107a012c223065e 0x333c3a64045889e 0xaf60b183d28447 0x21210ac2150109) (w 0xab416341c18382 0x2de41c540c7818e 0x3ac07a8ad6857f 0xaae15582f88653)) (q (w 0x24a17cc6d70569 0x2b5404240938f62 0x43c01684d6865f 0x6f44fc43478b2a) (w 0x1a603480848717 0x177a1c9cc8f0e75 0x139439443a381aa 0x84404243ab861e))) (q (q (w 0xeee0dc84748767 0x120c70380390729 0x1644e940398736 0x171c2ee8a04872b) (w 0x13fc0ed82b6878f 0xaa429483ff0056 0x76c18942b7837e 0xf461548627059e)) (q (w 0x242c043806f0151 0xb3c07980e904de 0xc4c3c683d11832 0x225425482b509ba) (w 0xd0c15480ef112e 0x2a62ae80a887ab 0x47404e81db04ca 0x217c18c85ab010e))))))) (q (q (q (q (q (q (w 0xb3c07e80f90196 0x2244597833f0552 0x5bc0c183d51632 0xf561a1816102f6) (w 0xaa41ff86130f8d 0xf7e0ae881887af 0x232c07e80f910be 0x92400b43e387aa)) (q (w 0x7a60f480b108ba 0x87413584d50871 0x240a28a4b0f82 0x13ec00980a708ce) (w 0x1c6400b4009871a 0xa7c135843b0872 0x22c04687c10326 0xe340f480090156))) (q (q (w 0x134029804709f6 0xf5440c88ca8013 0x22c295809e8027 0xaaa045c2210246) (w 0xbe4117885f017a 0xf440ed808b08b6 0x22dc065866706f2 0xa5c0dc812a811b)) (q (w 0x78403382cf0f1a 0x5ac4488013011a 0xaa41f188b902ca 0x1782009c34302c2) (w 0x1e52046c2a90372 0x21841f3829b009e 0x3a40ae807909ae 0xaa4046878d059e)))) (q (q (q (w 0x3cc07783d50686 0x5ac485404f8026 0x3bc0ae80e910e6 0x13e009804f01e6) (w 0x3cc07486451215 0x5840bb8165112a 0x2442046c01301de 0x87a04fc0ef1032)) (q (w 0x3a4079801d12f2 0x2a7c08780a7864a 0x58404683430157 0x2e7c3e341238026) (w 0x1bc3c68c19059e 0x218425480870116 0x3a409188ef114e 0x3bc1a182a901e6))) (q (q (w 0x13c046809f02d6 0x4e0b083d50026 0x7b42d5809d0151 0x37407e82a918d6) (w 0xaa41678acd010e 0xf4422d404f867e 0x2444566833f009e 0x472027c8ef114e)) (q (w 0x189c16781db0776 0x22e19f82a907a2 0x21cc26b84fb0319 0x33c409b84e8811b) (w 0x1b542c882f902be 0xc0c3e38b8b04de 0x22c04680dd059e 0x14dc19f80fd01f2))))) (q (q (q (q (w 0x5a40b9804f0552 0x584009817d0302 0x1aac299856a8117 0x2f405f83391c3a) (w 0x245ef890b1296 0x76c1bc40099206 0x13ec004838d0afe 0x19f420a89030552)) (q (w 0x5a40b9804f0116 0x4c083817d0302 0xf7c00e400982c2 0x2446e80fd01f2) (w 0x6040b48173009e 0x260b0801302fa 0x2419f83911031 0x35fc2ed85288027))) (q (q (w 0x327447b85f1035a 0x4642bf404f83c6 0xaa440c8271009e 0x2ee4165404f8012) (w 0xaa413883130a56 0x6405b86b3000a 0x13e0048161009e 0x22e0b981651171)) (q (w 0x22e0458229116d 0x22c0b081650155 0x2252046c013009e 0x225c48581770c8a) (w 0x23204fc08b02c2 0x3cc074809f0ae2 0x4e009804f0116 0x2c6448881691195)))) (q (q (q (w 0xcfc1c882f2809f 0xe940048013009e 0x164027833f0722 0x15fa046c0130012) (w 0xaa4046857104e2 0x5bc46e40098012 0x594477408d82f6 0x41c077808d0c9e)) (q (w 0x232a04fc0090026 0x27c054cb2f1cb2 0x235a004c0130012 0x1bc44a4013804e) (w 0x27e46e890b02ee 0x5ac00e806f1125 0x43c074809f02ca 0x3bc06d81610b2a))) (q (q (w 0x41c1a180a6803b 0x584087801d024a 0x242a00ec01d0952 0xe9a037c86102de) (w 0x3a403786451ac6 0x740b080ef01e6 0x1be1708026803b 0x604453409f803a)) (q (w 0x60c46540a79122 0x379c16740ab82fa 0x21c19a8313005a 0x2f626e82b5058e) (w 0xaa41a180cb10be 0x37405e40bf824a 0x2fc0c0893b159a 0x2ac05380fd01f2)))))) (q (q (q (q (q (w 0x740b082a9009e 0x11ac1be811a809f 0xa4312845d08ce 0x29e04e80dd010e) (w 0x2ce426b8bfd0291 0x3f40ed8265014e 0xcec167809d01f2 0xaa42bf409d8552)) (q (w 0x1f1c0418d3a814f 0x16423a813f15f6 0x2cdc2378bfd0ef2 0x3c0d3811912a6) (w 0xaa407e809d014e 0x22f40b489028107 0x246c0b488d6813b 0xaa41c682b4814f))) (q (q (w 0xed419989128157 0x16448a8c011232 0xc9c13682671032 0x171205ec009123e) (w 0x18425e8919087a 0x2a6448681490816 0x2dc07d8699121e 0x16448a82a91216)) (q (w 0x16c40d40b7810a 0x2dc0148bdf08d6 0xb3c1e8826504de 0xc7418480bd0b02) (w 0x247c05582fb0626 0x29c04e82a902d2 0x584004804f0106 0x13a014c01d013e)))) (q (q (q (w 0x2b54466405b9032 0x233c291838908e6 0x32c294409d80b2 0x274464810302fe) (w 0x16c0fa8c0111aa 0x29c01488b911b6 0x7400481610106 0xa6027809f024a)) (q (w 0x32c42f85291031 0x5ac45c80fd01f2 0x13c092801d1122 0x31cc457405b8052) (w 0xbec16781d510f2 0xffc4548309066a 0x374290848d0632 0x16443988ab001e))) (q (q (w 0x22c445a80fd01f2 0xa402d817d0cfa 0x13c04f80090552 0x23ec0b988d68053) (w 0xa407e808a809f 0x13c41eb405b803a 0x16415485351b3a 0x22c07c885f02ba)) (q (w 0x27c027805b0152 0x23c202dc01d0052 0xe2447c86cf15aa 0xc2440c81f51802) (w 0x16447988ed1b3a 0x16c0b988ff0202 0x22c054809f009e 0x2600e80090052))))) (q (q (q (q (w 0xb7404282b702fd 0x7648e867f1206 0x2434014caaf05e5 0x245448f891103f6) (w 0x246c02c84ef1b3a 0x2400e890f000e 0xbca00ec903123a 0x3ec485404f9372)) (q (w 0x243c1798103056e 0x2464027891b000e 0x7648e8903003a 0x13e29c853d069d) (w 0x254a02dc9b912a5 0x135c1af8aa918e6 0x21417183428107 0x276554835e8117))) (q (q (w 0x1c0c30383f31345 0x135c17089531b8e 0x3dc45e409f86be 0x27e1af884d013e) (w 0xb74053c34306bd 0x33c402b82108153 0x21426b86070352 0xd7c04e89530152)) (q (w 0x21cc41288de8157 0x9041de829b0fee 0xd9c40283810712 0x181c05384b9044a) (w 0x215c054808509ae 0xd7c04e895300b2 0x218428987450156 0x214557809f0106)))) (q (q (q (w 0xd7c04e89530152 0x27c578895a813f 0x2a4042809d12a6 0x21204fc35f09ae) (w 0x170c49980a9955e 0x200c02c88570b82 0x29c3a7835f013e 0x1e2c3518b02813f)) (q (w 0x16442b85cf010a 0x2a54402809d12a6 0x16ec1af81a90ae6 0x27626b8cf1013e) (w 0x268a053cae706bd 0x17e41b28cf11bfa 0x29c04f835f09ae 0x1bb437781aa814f))) (q (q (w 0x2de0538a328157 0x1ca205ec4e50d1d 0x17f42cc8629154a 0x135c05b80bd021a) (w 0x27c1af8cf106ca 0x29c56b808310c2 0x1bec43283431476 0x13042be80ab013a)) (q (w 0x27c1af8573100a 0x29c56b808310c2 0x255c673808a8107 0xd9426b80830117) (w 0x2b5c04f835f19e2 0x1b840454083814e 0x27c0538ad70106 0xd9426b8cf106be))))))))) (q (q (q (q (q (q (q (q (w 0x21416e83428107 0x135c554805a8117 0x258202dc08b100e 0x3dc42680071b8e) (w 0xf841f683e709ae 0x1d3a02dc80700b6 0x135c02d885f1b8e 0x1824042405b900e)) (q (w 0x27621584cc8117 0x168a04fc4bb022d 0x187c15940a78b7a 0x2de37881868157) (w 0xf3205ec6f303e1 0x1b9c1f240bf896a 0x3760d381968197 0x16c2086c05919ed))) (q (q (w 0x16414741178b82 0x47618386848237 0x3422091c0590271 0x174c0d8412b8c32) (w 0x4e61ab836c826f 0x86209fc6f70395 0x174c03d414582d6 0x4ee37a813a80f7)) (q (w 0x1aea017c6f3005d 0xe3c0bc414982d6 0x57e241819e82bb 0x2120b4c6070109) (w 0xa64042416b852e 0x5e60dd808482e7 0x2120bec1b90109 0x182c04241878c02)))) (q (q (q (w 0x64e2fe8084831b 0x2120cbc5eb0109 0x17dc042419f8be2 0x6a614d8084834f) (w 0x2120d5c2930109 0x81404241ad8522 0x1e603c80848363 0x21203fc07f0109)) (q (w 0x19c042407380e6 0x1b6036808480cf 0x2120dcc1bf0109 0x77404241bb83b6) (w 0x72e0f28084837f 0x2120edc1e30109 0x1dc04241c38386 0x776103808480ef))) (q (q (w 0x2120f0c1e10109 0x84c04241e38416 0x7960f781ec810b 0x18420e7c1ef039d) (w 0x7bc30741e983de 0x39637980e483db 0x1c0a0f7c1690dfd 0x135c56b81f182d2)) (q (w 0xd0c1b1849683eb 0x41c04182d501b6 0x8160b48bd483f7 0x1c7c04184d70992) (w 0xfb41f0836300b6 0x41c0fd8ad70686 0xd8c04184da80b7 0x16c16881070686))))) (q (q (q (q (w 0x135c16b81f080b7 0x217a041c05b10be 0x188a0fdc05b05a6 0xb840fac1f500b6) (w 0x3ec103c05b10be 0x84603f83b28417 0x84e0b981ab045d 0xba052c12d0149)) (q (w 0x212017c88d1082 0x2c1e0412d83b6 0x1fc04583d88017 0x276c1288db48433) (w 0x10c04c421f9392 0x22c402e8bc28087 0x18a402240999392 0x89632a82c88443))) (q (q (w 0x81a114c1e1059d 0x81a120c68301e6 0x152132c241008e 0x2362135c38917f2) (w 0x76c2f1426d800e 0x37c066820684df 0xa3e2448128819b 0xa462fa84d310c1)) (q (w 0xe3458382490251 0x26f436182db0527 0xa5e25f84c7139e 0x81a149c2d50525) (w 0xa6e079829981d2 0xa7e07680e7040d 0xddc2d3813d0ab5 0x8641ed810f072e)))) (q (q (q (w 0x115c06a807f0116 0x37409e851c8557 0xaa412580f3039e 0x24ec155835d0dca) (w 0xb5414980d50166 0xd1a149c2971196 0x3cc07480dd027a 0xaae06a835d0dca)) (q (w 0xa5c46582d50526 0xace07b89ce8527 0xa5c1498c1d1196 0xa5e05489ea8527) (w 0x232c15bc2dd0526 0x33c431d42c981ee 0x4a425683a101f6 0x1a941c685051766))) (q (q (w 0x120c02c83a90486 0xa4c07b82c913d6 0x12f415b89bc8593 0xade16489cf1196) (w 0x27ac15b8e270555 0x10f452942ab8526 0xb4405442d79076 0xa4c4f582ab05b7)) (q (w 0x63c03c810e8557 0x27a40f482eb114e 0x163c4f080d51c4e 0xaac4de805913c6) (w 0xbae14989eb056e 0x63c03c834703c5 0x1a4c0ea88a704ee 0x20ec4288c071176)))))) (q (q (q (q (q (w 0x4744f482850c56 0x35402c89e302d2 0x389c0f442f38b76 0x1b7424382f305f3) (w 0xbac1b383b7092e 0x273c2c780d513c2 0xaac4de80590592 0xaae14989eb056e)) (q (w 0x374074813d04c9 0x18ec372865b01e6 0xaac0c382d101aa 0x1c0c14989eb056e) (w 0x7d2132c29313d6 0xb3a149c48701e6 0x3cc278861303ca 0x1d9c155c2a90dca))) (q (q (w 0xade06d80590e02 0x27aa155c0db0555 0xb4415b82c985be 0x2f2c09742b784ca) (w 0x2144022412f82ca 0x26f2175c285114e 0xbce54b85cb0166 0xc0e1ce81cb0b6d)) (q (w 0x313218cc1e10109 0x1fc49d831d8016 0xce60dc835c8667 0x3a4430834385aa) (w 0xa5e14b834781e6 0xea467d80d90c2d 0xd3e72880590906 0xd540bc878d1d71)))) (q (q (q (w 0x5ac0d6853086af 0x66c0ea835703c6 0x1cc41d810f180e 0x3a475981f5050a) (w 0xc2c1a789cf01e6 0x5a44f0858f13d2 0x1c0c0c389e30b76 0x23bc49d89eb00b2)) (q (w 0x52e14b89bd0296 0xa5c0a58c1d0565 0x6b613282b70946 0xdc4249814f07a5) (w 0x120c24481291c0e 0x15ec24541298d86 0x15d41568cfb0732 0x190c5608659048e))) (q (q (w 0x24ec2b481290736 0x3b02094c6c30906 0xf14147414f835a 0x1a2a123c6c306e2) (w 0x38c2bd836f0eaa 0x1c043818cfb030e 0x164241893b1ca2 0x1641d481f905a6)) (q (w 0x9944de84c713d6 0x2a4147c1ad1196 0xa5c0a789ea852f 0x1b41238290829f) (w 0xa3c132814f0252 0x4a60d688cb05ba 0x26f405481ad03f1 0x273c25f84bd13d6))))) (q (q (q (q (w 0x4a60d688cb0252 0x3a40798339040d 0x9020a7c2d505be 0xcbc4f041ad9b32) (w 0x91e0f889e883f3 0x27bc19789e1076a 0xc1c02c89e30252 0x9960a789eb05a2)) (q (w 0x9941a482a1048d 0x278c09489ef060e 0xb4419789e100b2 0xd82123c14f13d6) (w 0x244415982658712 0xcbc4f0828f81de 0x1644f1812913de 0x27a4381818d137a))) (q (q (w 0xb4412389ed05de 0x27ba0c6c14f13d6 0x1644f18129051e 0x35c0dc82ca848f) (w 0x53c12389ea851f 0xd741498354848f 0x196c148c70301b6 0xebc12389e1052f)) (q (w 0x91e0a789eb031a 0x1c043be8e4b0b25 0x26f4094867f1276 0x6340a789eb048e) (w 0x93c11c89ce848f 0xa4408e8911006e 0x4a44f780ef06ba 0x278437382a913d6)))) (q (q (q (w 0x371c30285f913da 0x63412389e90e06 0x7d2094c14f13d6 0xdc255414f8206) (w 0x158c0a7803781c6 0x12f44e787030bf2 0x232c4de84c713d6 0x63401b817e831b)) (q (w 0x232c4de84bd139e 0xa609488cb0052 0x232c01482e113d5 0x4a446582d30252) (w 0x3a6c06f81f48053 0x3a443040df9bda 0xbaa035c06b00ea 0x163c174862b060e))) (q (q (w 0xce413289ef0296 0x3bc75981f51222 0x5a44f480f301d2 0xcbc4f085c10e06) (w 0x26f402c89e30df2 0xb5c04d40758152 0x6bc01d8269059e 0x179416382fb0f1a)) (q (w 0x18ac15480d708aa 0x39444f686e705a2 0x1644f185771276 0x10f41c182368137) (w 0x148c1988bcf08e6 0x244404d89ef0ca6 0x3cc07480ef10c2 0x16ec02c89e30dee))))))) (q (q (q (q (q (q (w 0x27a414485ff13c2 0x1ac03a87030c0a 0x26e168807480d7 0x1642be82f90e05) (w 0x7d206bc06b00ea 0xa5a094c0f301d2 0x1be406b89e10136 0x31a44f6409b80d6)) (q (w 0xc8c1aa873708fa 0xa441ae86e51222 0x1c0438180db01de 0x27bc03586f90052) (w 0x1ae03a82d10136 0x22c19940758592 0x7041ae409b937a 0x52e4f082d501af))) (q (q (w 0xb941df821303a1 0x28c43288bf70082 0x1c246038b3b0196 0x18a40a580418712) (w 0x28ec49d830b00c6 0x21b43fc8ae510ca 0xf743dc87450ef6 0x15b40ae8a37132e)) (q (w 0x27a403a809b0712 0x218c4f2899901ca 0xa437086f10df6 0x27ac0f389ed0b42) (w 0x4aa031c49d00d6 0x1f3c6c686290082 0xf743dc806305da 0x26c1c489970ada)))) (q (q (q (w 0x28ec2d087091276 0x5745728a3710ca 0x1dec431886d0ff2 0x266407289e90e8a) (w 0x279401486f10df6 0x27ac0f389ed0dc2 0xbcc03a849d00d6 0x1062d0806b13d6)) (q (w 0x27aa031c1c10955 0xa6203ac06b068e 0x1204dc06900e6 0xa41d889e105b2) (w 0x295c56584a28197 0x278c03a80cb10c6 0x12740f389ed0082 0x10603589eb0de2))) (q (q (w 0x844167824b0be5 0x16ec54b89bd03b6 0x1bc401486fb016e 0x12740f389ed0dc2) (w 0x1044f7806b13d6 0x1e4096407593c2 0x27a445389e3033e 0x95c13e827b0e0a)) (q (w 0x2b941a9827704ba 0x1d443788630fca 0x1ac4f5806313c2 0x2406d86e505f6) (w 0x41c327832d0552 0x1d603589eb05be 0x2de0ed819f0109 0x1ac4f582d500e9))))) (q (q (q (q (w 0x32e50a847680eb 0x278a072c06b1d69 0x2b940ea81db04d6 0x1b8437886fb10c6) (w 0x27ac24e81e713da 0x335a095c02900d6 0x8c43df821b07f6 0x32c33185f31096)) (q (w 0x2314328847f0846 0x218c1c4829d00aa 0x21b43fc88651476 0x15637086f10df6) (w 0x2dc4d0807303d5 0x4ac02a89e3033e 0xa44f2893b1332 0x1ac4f581e713da))) (q (q (w 0x27bc33f8075093a 0x2dc18e40558082 0x1544de807f0116 0xa6202ac49d1276) (w 0x26f403f82150386 0x7844f18a970b96 0x21203ac5bb03b6 0x1542dd80750136)) (q (w 0x81a02ac06b13d6 0x1a403981dd018e 0x3a41a1820680eb 0x26e03589eb03c2) (w 0x26c02084d113dd 0x1540b9893b0426 0x10603589eb05be 0xb7c4f080e501ad)))) (q (q (q (w 0x9a202ac06b13d6 0xaa41ae811d035e 0x174437d886505aa 0x1b8402089e900aa) (w 0x27ac0f386f113da 0x10624e802900d6 0x5f40fa878d0b01 0x2b243c340558372)) (q (w 0xfc3ff838903be 0x2a40fa84e7137a 0x12ac31d80e311de 0x1c1c3858b9500aa) (w 0x335404a872913de 0x20ec41980a710fa 0x9a42c187f3101a 0xa44f2893b1332))) (q (q (w 0x15dc37380411196 0x278c2de857d0af6 0x15631589eb00b2 0x784122804703c5) (w 0x33c07181f506e6 0x1540d784ab08ea 0x19fc020849d1276 0xdcc3c689ee80ab)) (q (w 0x11d415a86c502fa 0xbec1a2834d08aa 0x127449d867f00aa 0x278c16982a905ba) (w 0x232c17089eb00b2 0xb740f840558082 0x10446582e113d6 0x26e0dc8acc80d7)))))) (q (q (q (q (q (w 0x7e2063c0cf040d 0xb7403589e900aa 0x10446582e113d6 0x2b3407184aa80ab) (w 0x2bc29189110136 0x2a44de82ef13d2 0x1544f684ef13de 0xb844f5805913c6)) (q (w 0x232c49d82d305ba 0x6d42c140558082 0x1ac2035c6e90c6e 0x6c103409b8852) (w 0x7ea008c011002e 0x11d200bc06900e6 0x19c0f1401b82fa 0xa8c4e1406983c2))) (q (q (w 0x6e18d801a8197 0x328a072c041139d 0xa347114087810e 0x1fc60d82408257) (w 0x9140f1412d8322 0x394465414b859a 0x5c10980b681cb 0x290c16780e9066e)) (q (w 0x576332819f03b6 0x8ea0c6c5151601 0x15e40cb8bdb00a6 0xe4259419783b6) (w 0x4642418e07009e 0x46607b806e8073 0x81a0e8c4f30021 0x3e00c800f002a)))) (q (q (q (w 0x151200ac0d900b5 0x4e200cc08b00fe 0x6a405b405b981a 0x10fc32e8e2a8273) (w 0x383436641d58a2e 0x23520f3c2ef03bb 0x3fc11f41eb85a6 0x152c2078a6501ff)) (q (w 0x7d402784de83eb 0x13e00783c91b7e 0xe0207fc74501fd 0x2a42a580ff065e) (w 0x36fc2c680df009e 0x79c2418e0d0792 0x13e00784d903ba 0x1b34241858d0651))) (q (q (w 0x3fe07b86cc81bf 0xf1c2de838b1391 0x136406f41dd940a 0x32407a808281bf) (w 0x120c562858d0d2a 0x13e26c804f01be 0x120c47d873511ad 0x13c50f84e505a6)) (q (w 0x1364153404f89b2 0x37e0c386fe8107 0xb4402781f10105 0x23cc06a88ce809f) (w 0x79e24088da8107 0x1c0a0fac8511c69 0x7e602c81e983d2 0x120c562858d0d29))))) (q (q (q (q (w 0x1dcc16881ee83f7 0x23320f7c4d9054e 0xb440f8421185a6 0x86e16988ce8427) (w 0xc1c10881eb0772 0xb4c0f342118a16 0x149c297837b0422 0x36fc56282430a5a)) (q (w 0x83409280590792 0x7bc7168213001e 0x7ea027c04f09b2 0x81a027c04f09b2) (w 0x163406480f581ea 0x13c0f7c483158a 0x13e07b86cd09b2 0x7ee2a58d9d0419))) (q (q (w 0x42108c4cf127d 0x8ba118c50509ea 0x3c189422f801e 0x8ee007878c846f) (w 0x143211fc00f09fd 0x3c6264241801e 0x93e00788e8848f 0x1f8a12bc00f0afd)) (q (w 0x3c5dd425d801e 0x9ae007843884cb 0x19d213dc00f0669 0x3c2cd429d801e) (w 0xa9e0078ed68547 0x7fa159c00f0d01 0x3c1e741ff801e 0x9160078244856f)))) (q (q (q (w 0x3c2164c00f0bcd 0x3c18b40f1801e 0xb6600783a285af 0x7320e4c00f0391) (w 0x3c16241cd801e 0xb960078374858b 0x52a0aec00f02b9 0x3c268414b801e)) (q (w 0x8546788e3e801f 0xbae045820700ee 0xbce1c983f9073d 0xa960b785190549) (w 0xb9a17cc32f01fd 0x235446d844b054a 0x3fc02c82d3119e 0x120c17942a5809e))) (q (q (w 0x3fc3b380df0e26 0x35d410840df854a 0xc344178a3b10aa 0x2dac41088250602) (w 0x15dc22584c316ae 0x4bc45b42118c56 0x2244034808105ce 0x8940d7827704fa)) (q (w 0x1ac0518d371176 0x1eac41888550182 0x220443d887d092e 0xa0c4b5836706d2) (w 0x15dc3158483060e 0x236437482f9119a 0x23542e3844b01be 0xb4c0d288d1119e)))))))) (q (q (q (q (q (q (w 0xb4407f8059009e 0x4be19789be81bf 0x37c13ec2d3118d 0x3fc6ce824281bf) (w 0xcc4344424381be 0x21d40808a571172 0x233c46d830716a6 0x834374805905a6)) (q (w 0x2f84465410183d6 0x37c121810105a6 0x2a407b80ff009e 0x3fc10982d101fe) (w 0x245446188f2809f 0x1740b8810881bf 0x204c51340ff9162 0xe3c0d1802f0d92))) (q (q (w 0x204c5d541018a26 0x2ae2017c02f0346 0x992084c13f0886 0x1c644b0413f8962) (w 0x6760ce899282e3 0xbc20d1c4531325 0x20445c6883f088a 0xbf405f838902a6)) (q (w 0x276c4d789c90092 0x28f405c40bf8a96 0x2d0205cc4e5124a 0x1a4c34880210caa) (w 0x84e6b98be88043 0x153c5ce80bb1041 0x173c59540bb8896 0x376c11942438712)))) (q (q (q (w 0x124289826f103e 0x24b4502844b0a96 0x286416889c913b6 0xa960278a210d9a) (w 0x8ca00ac0c90029 0x3263668a211186 0x141c145819d1161 0x13ac50f82fb103e)) (q (w 0x3bc48d88e10002 0x1244e48a210a26 0x1b342a5804f13b6 0x22c20cec0c911f6) (w 0x264c14580730272 0x674502826f103e 0x272451085130d9a 0x152c02789db0092))) (q (q (w 0xa9a09cc2d1054a 0x67628380d507e2 0xe5c68e86a11d01 0x56c56b877f1452) (w 0xfc47078249149e 0xbec2838e0b1d36 0x246c4708001143e 0x23ec07783fd01aa)) (q (w 0x1b3451081390192 0x3bc36640018a96 0xf1c0cb8e5a8193 0x48209cca191392) (w 0x38845d38651064e 0x264c0bc80f08243 0xb3c75c81e30db6 0x281413b81db0ce6))))) (q (q (q (q (w 0x1d94328843517e6 0x112c2a580490e26 0x68423c40f19392 0x3c450f87810dd2) (w 0x207c5728a370a2a 0x4e409088b100f2 0x20ac3f2882510aa 0x2864024844b1bb6)) (q (w 0x5ec18280c91236 0x402789db1392 0x1832078c6cd0a96 0x85401e81db06fe) (w 0x3640bc808903c6 0xbf201ec16b00f2 0x276c28a854b0092 0xf44c940d9946e))) (q (q (w 0x48445880f10476 0x215441587e5060a 0x112c6ed8139104a 0x1b34064891b02f6) (w 0x276c02489c90002 0xf650c854b009e 0x78c328827717e5 0x99400b81790b72)) (q (w 0xabc15889930962 0x76c28a82cf0db6 0x1b3409c80d9140a 0x112c6ed881f0002) (w 0x28642a580491392 0x276c064891b02f6 0x78a078c03d009e 0x10dc03c80ad049a)))) (q (q (q (w 0x345c04e82771162 0x8ec0e68a85174e 0x287c01e80f1064e 0x76c0cb89f906a2) (w 0x207c3f280d9140a 0x28642258ddb1056 0x152c02489c90002 0x246c28a830502f6)) (q (w 0x1b3402789db0192 0x139435e8a80807b 0x19ac68b409d82f6 0x1da438982b70eba) (w 0x391405f89f881e3 0x97205fc67f0e8a 0x345c151866b0b2e 0x27450f8769017e))) (q (q (w 0x5745028ba30712 0x272400086cd007a 0x14540bd854b0092 0x13c4ed80c91236) (w 0x15ec5a7822e807b 0x56c3368e451336 0x105c7268b811a2e 0x2fe13f87690e26)) (q (w 0x38d201ec2d10079 0x28642a58121193e 0x264a090c0010e26 0x4fa0d0c079001a) (w 0xb3c10e82270db6 0x48431481cd05ae 0x76c0d088b11c6a 0x1f9442a80d9140a)))))) (q (q (q (q (q (w 0x376c415881f104a 0x1c4c077891b02de 0x152c4ed80490a0e 0x2864225803d11f6) (w 0x436681391392 0x13640d04121809e 0x27e445d8b6b1162 0x215406c8a05032e)) (q (w 0x5bc6ed881f104a 0x287c18380ef1236 0x12400086cd0242 0x23ec2a5804f13b6) (w 0x272450c844b007a 0x11345c640d985a2 0x28141c4854b0092 0x272400080d902ba))) (q (q (w 0x1b34077891b0a2a 0x2e32090c04f13b6 0x1e40d48993010e 0x145409088b1031e) (w 0x3bc502891b0712 0x1244e4800102ba 0x3642a5804f13b6 0xb44366803d11f6)) (q (w 0xf40b78232807b 0x54087403d8d9a 0x32448d408781da 0x32602789db0a2a) (w 0x9ac0b580890159 0x1c42188433085e 0x68c68b84591326 0x66a044c71300fe)))) (q (q (q (w 0x6b40778089033a 0x69c1d6408980fe 0xddc03886151c62 0x10f44c980f308a6) (w 0xeac43f88270aa6 0x13c47d819b09ca 0x6b40b080ef0192 0x22450f862b00fe)) (q (w 0x2864366854b0002 0x36601e81bd13f2 0x114c26c8db912d5 0x63c458899308a2) (w 0x22450f862b01b2 0x152c03f81ad02c2 0x1b340648a190002 0xb4401e81bd13f2))) (q (q (w 0x22c00589928113 0x4027807f02ba 0x6366803d0112 0x7342cb82a31a2d) (w 0xf607880bf0476 0x1c430a85ef1c61 0x1c6236845306ee 0x212000c2d10001)) (q (w 0xc42044c3d917ba 0x451086770662 0x32602789db013e 0x32409c82211ca9) (w 0x28643ed87e110aa 0x3bc48d804f1392 0x326366800113d6 0x266c19081db001d))))) (q (w 0x28843b58aeb028e 0x3245d38145064e 0x5941828a1909f2 0x1b34077891b11f6) (w 0x6ca007c00113d6 0x264c085837f0386 0x64c6cd035a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136347495702581),(1,38387564200851427920691238),(2,15504023604),(3,16979533911),(4,426017),(5,8560325195776761331845),(6,4868332968512300235693847414374533),(7,5132063720526286743009754968555537),(8,14631420108),(9,16644243480),(10,10268876934),(11,689131016530862120),(12,1085480223628271656),(13,139099831173160),(14,711636914335367193),(16,2256078886312796880064359934389264081002196696274875990064),(17,7708187196958725059795520710180941),(18,139104932773974),(19,10201538584),(20,15033172057),(23,21103888037224655129748079772831506502),(24,123708816695429),(25,1144052860529279200),(26,1148555904158957620),(27,14429495348),(28,1148557009308278985),(30,1148557009845362808),(32,123155570753623),(33,9961593105865477586959),(34,13577312604388730675217),(36,1117015866312695895),(37,1117018615159128116),(39,14429388853),(40,279808000370424893023302664236),(42,15033172055),(44,2040039),(45,25942836127355921462647578757433330368788488683524),(46,9150485859658302169097),(47,309520676712101926535529283616),(49,125904013918248),(50,1843241),(51,79723788034088),(52,792723704102576168),(53,107599010100150317097590829),(54,110510113611816),(55,1245305),(56,41875570482601152596535602797526171781),(57,84121834528808),(58,1049422835011190824),(59,110510113595432),(60,84122371432488),(61,2535581005434330242940914612355140),(62,720660062952104049),(63,110511187370024),(64,131951932645510),(65,1035909834756816920),(66,1044931881714384936),(67,87971601784968),(68,5152326322788259186771235720724520),(69,132506789158952),(70,86871888371745),(72,117658012811350),(73,71946615440029235647253069176693202948),(74,14020088513050473963580),(75,47522051017484428944849675546907615249),(76,54503378359982797874707006628448223257),(77,9445818463005751959728),(78,309520676712115437334411395101),(79,1139547051139981385),(80,2292169806060655839924442538180616),(81,107598678099293235598630948),(82,5517013501037429796842939644780552),(83,13208377720165559361615),(84,16711753768),(85,208915598762037),(87,38387564200847579160322073),(89,15369576601),(90,32039153918680209994088487),(91,1085494515601571880),(92,2576175538829316984760347916673053),(93,170160459558575443192495483081091736739900),(94,38388006967746293205286953),(95,9408979024653212696696),(97,9298059812248247607377),(98,1117003221728174200),(99,81922609938484),(100,623996742056116320028087197736),(101,13577884612119143186529),(102,10537312390),(103,10000425012),(104,557135585493246925617446846596),(105,139098758258740),(107,125904349462568),(109,10268876852),(110,990882637664010292),(111,69519064501599837467975733),(112,38388006967745192753856543),(113,10000310324),(114,123159664394264),(122,118207768838276),(127,5679688767733557450826603154317332),(128,2576145825548512433959865410052175),(132,2292169807874229063816968638423072),(134,77078319285472674971369662),(139,272377942209317940915126026313),(140,1761401),(141,1144041309213753407),(142,97866803552317),(143,132501352685592),(145,72544330867513709645332678),(147,1080989819751440537),(148,10268737656),(149,13577312605488242499601),(150,1013420427614298152),(151,1121506265089507368),(152,106389051217824415813804064),(153,314474553264303625318252920892),(154,9335174021863895089204),(155,37783101282035263670394928),(156,631424382291761082867443900456),(157,38386973855494326018621472),(160,279807395833728110513388732462),(161,139648178307113),(164,314474553264290106820507459601),(165,860291443683557416),(167,118207298961528),(169,35666890756857810747916317),(170,1013422629590343732),(171,309520072249205631669158674492),(172,2535588436701306430498064354770969),(173,14161658060),(175,116009081176198),(177,1085487370991116421),(179,1080932088410931287),(180,136905372803112),(182,8458074325400159676511986035105811),(184,9408970017451609260152),(185,132503030833192),(188,95118829854760),(190,95118829191208),(191,16107888772),(195,136904835899432),(198,106389641527145573938094097),(201,132506789388328),(207,132506789404712),(209,1117013667357073528),(210,548888),(211,128108608430120),(212,132503030603816),(213,132503030849576),(214,10738671752),(216,128104984256552),(220,90718635196456),(221,11745419304),(223,96218475716648),(224,125905154768936),(226,62871706672328035255042184),(227,97867541930036),(228,1153061709118554284),(229,127004801294376),(231,1026915284114505769),(232,139103053660364),(233,77380144848943668400619695),(234,314467903397406377028096606240),(235,138546787024920),(236,1324083581899038726),(237,15503515688),(238,1117019159479066729),(239,812120101569158100485778120709),(240,11208286248),(241,792724804889280552),(242,1035923583015108649),(243,1143996227424321560),(244,9187559539077065277481),(245,131951596798005),(246,9150666052579048063017),(247,14765711513),(248,16712081448),(249,1139536064412590180),(250,15348200035464847826961),(252,1121528263913046057),(253,16711950460),(254,1121479874931130392),(255,950370032562618505),(256,17047003262),(257,16979828788),(258,136905372737576),(259,9798992004),(260,1022569908321500267456127115302),(261,14429503620),(262,138555176222816),(263,1159778962943774404862602389654696777102917657),(264,1393950399820065494017758088468419013788303385),(265,2535588431865492539137347958571040),(267,12618036868861905264647),(268,8892267502764704342056),(269,126454038577205),(271,846825948168123464490605592601),(273,314473646569839809861641297946),(274,111225344855152483705151561),(276,104465551122472),(277,1121522211497771032),(278,125906698272808),(279,12483674284),(280,14832746653),(281,136349710483486),(282,14020088513049668231213),(283,103915527053364),(284,66797837569716715063312415),(285,17114325164),(286,115759333165014060978397209),(287,139100905914420),(288,1153061709319479348),(289,17115778072221673039444449237940830216),(290,12819341489),(291,1044945624737316996),(295,1139534414272954502),(296,1117010368754556953),(297,1148550411231813822),(299,97868213100596),(300,10551960975468025610271),(301,115462211051653),(305,63473212974270073294717581424648011837),(308,126035128889807458127020068),(310,684615321202122776),(311,124830113842981351730110504),(312,140203236147375),(314,1144046262788145343),(316,76170738896019683243917379),(317,12819202207),(318,109961363914805),(321,37783101291044113199169589),(322,126035977494082992298827836),(323,136349710721144),(327,846760851511083048),(328,9187379352754329681972),(329,116008745468024),(331,9187509982983455965236),(332,10268754052),(333,1253508),(334,9445872497402972569652),(335,10671562884),(336,38388006967746293205008432),(340,1466420),(341,9298194926836084277289),(342,12013690932),(345,9445872508950931685428),(346,103366039601204),(349,309519165776233357734404456468),(350,72845824317529935047622789),(351,1080973871396167761),(352,103914923008052),(353,103366039732276),(354,1148557009912316124),(355,97867541938228),(356,1153061708514443436),(357,103365100077108),(364,15100780697),(365,16711753781),(370,14765203508),(371,14428651544),(372,86321931624561),(373,72846082571934868997980200),(374,262472305979671133941301526556),(375,139104932995112),(378,7464813136390581461053062255345711),(379,14362288214),(382,846825948168123464490605592664),(383,1711436585663037499),(385,8781695141206379520040),(388,138555177050236),(394,136349643374633),(396,1044931879701110824),(399,2576168112700238546999185020272672),(401,14765039668),(402,84121834528820),(407,16711983144),(412,84121565429800),(416,1148555357825917087),(421,5192920853160968408155732638793927),(424,37783101282034714652778525),(429,9335079445721226248392),(430,11007107124),(441,72543445239108800254869556),(451,108203214796074095909396553),(454,10537312308),(458,136903559790678),(469,14020088505352818434077),(473,1044926384022028328),(474,38388006967746293205024828),(481,1144051210657726589),(485,13577312605488510992429),(494,15053020595190753755202),(501,9445872513350320750740),(503,125906027847732),(506,933445177517486532621052477519),(507,307041169708493862060008423452),(511,103366039478324),(512,257522661590274381332865138719),(514,16845930644),(518,314474552489441284032781615133),(526,170160791926406762045179126039183645704224),(530,119687567288493311217205314),(553,120959769190533),(559,138002199257140),(560,120960373170228),(569,38387564200851427920756767),(570,12617809972),(572,37783433390982036238041117),(573,34155954870289455863037983),(584,85771571437601),(591,5152261925421077733302863183552544),(595,1540282755513507910),(597,11007066164),(615,14020088505353087230043),(621,115461875507252),(622,97868145918004),(623,139648178307125),(625,106389051190796770332639261),(630,123709756219444),(632,9298019298545446846516),(638,83571943653400),(647,122408425186410819356295234),(654,801728704870916148),(658,131951663906846),(672,1008928926440464542),(687,900803494868099159),(689,125357748543540),(701,15436906723),(704,12751790132),(709,107599010140684363212816420),(713,1157564205609721908),(714,87971199090823),(727,13872496543863264813144),(735,34897321296803696484846055595743661010020081106975),(742,4686022482261116076063),(747,124830741054816000081068119),(748,136904298406012),(762,118210989957172),(777,138551150108828),(781,2576175539736011340464121482543136),(784,14765236371),(797,11007139892),(799,623991300413729154540505931863),(800,9445872508950931677236),(805,140754468184116),(816,19948973304261589441044484),(824,1117018611937902644),(827,76776124638414546013970485),(843,14765154356),(845,12617670708),(846,1148557008368713780),(847,116009483796532),(850,120960373202996),(854,16711950408),(855,139103456469188),(866,38388006967746293205024816),(870,136349643374645),(871,4686036006804967432262),(882,12617719860),(906,1026930676136566916),(933,9298167931629485654164),(936,1139540462862303419),(940,1144031963364728927),(963,1787965337157812228),(964,8855464086055177527368),(972,3350799),(981,3547421),(982,309519165997544756919495245870),(984,3547423),(986,3252519),(988,3350823),(1003,14942340130748496445506),(1023,14610298737421724516418),(1028,109961431023646),(1035,38388006967746293205229641),(1043,3514721),(1044,34156213156237184156237841),(1047,3416421),(1048,3449189),(1055,3481959),(1066,3481969),(1075,314470925933343354736590790688),(1099,85772174868508),(1104,4685909892270431797279),(1117,13577366650332836864017),(1121,572010482547023901),(1135,12986944728737324933137),(1174,4685981958111478079561),(1184,8377269068686498840691419797708870),(1190,9150490359409638965264),(1205,1711436585126035509),(1225,136349710581880),(1229,1153061709319733421),(1240,9482639885309171630216),(1273,125354594041886),(1298,103366958043230825345597513),(1306,2535605767862373051751216791896108),(1308,7261830582517546880698291272876038),(1309,3416445),(1311,34155954870293305093595168),(1312,77380661420840224095264902),(1323,3383679),(1328,3121521),(1330,1148557009912430812),(1331,108203214782563847118823494),(1334,309519165702405850142901403680),(1335,470471015927901549889426481225),(1342,8596867351469420511256),(1357,140754200436937),(1365,3137905),(1366,3023207),(1371,1080948033208582196),(1381,1720444885033213983),(1383,1117002664724062233),(1385,16040476847),(1387,1116972980930379896),(1394,3383655),(1403,15237582613719718486078),(1423,3449175),(1426,3449161),(1429,2109610787560398836092710112460808),(1436,136350113235064),(1437,13208364209366677250121),(1439,2535603292888472287334577115463712),(1450,2535588435190149223542019976560672),(1452,2535603292888472296343975930331168),(1458,76775645027646455489609894),(1460,1022576859644949537476464681022),(1461,2535581005434293326934769056317472),(1464,1157562001888608368),(1476,1135033560404377661),(1478,29319919509905216216023072),(1482,16779067539),(1491,11806425148020893155345),(1492,38388006850629059836379167),(1499,1135017067729715261),(1509,2150128559605231334346751075393563),(1512,1153061709118423103),(1516,139650795937950),(1519,117658348617861),(1520,17114800353),(1521,3121509),(1523,136353871331448),(1539,13208332683068834390054),(1549,905311496569036933),(1553,13154549853),(1566,11946737727),(1567,8855401035659521876039),(1582,38388006981251043833643039),(1588,4686035993059998187551),(1593,16712081633),(1595,272378244514564324466952429638),(1602,1324083581899038729),(1625,1117018059497611305),(1626,106390158035981287140098077),(1642,14020097521898996146236),(1654,309519165702405850142901272593),(1656,108312969494662),(1658,8486204919017993150497),(1666,139104932995273),(1678,9150670547930928717944),(1682,1080973868241920017),(1683,9408956494009484279928),(1686,1008894837687263376),(1687,1121528257067221088),(1691,111225787599528250737033264),(1695,124826276857168573565173847),(1716,127005539819679),(1723,1067478469435760772),(1731,13577312602188096593959),(1741,110511657263237),(1742,16980582625),(1750,2039913),(1761,72846082630499809720066185),(1763,16980582641),(1766,14093884491596093382687),(1767,14093884491596093440062),(1770,547233272554991255436640575520),(1773,12986944725439730024479),(1785,16712081637),(1796,106389641527148872540037137),(1810,2695489),(1811,17114800369),(1823,8892375602350102446216),(1832,17114833145),(1833,139103322128580),(1837,9150666049822886010953),(1841,131957302001805),(1842,31133566520766339901628454),(1845,1026935627428962436),(1850,1153060608063275196),(1869,16979828883),(1880,500914421684384458613345004665379018375214),(1883,16980336836),(1886,71637267518371770322288772),(1887,107602515179684354985713700),(1893,67797767473017683897890856354648948765)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2739443 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x22ec428810b0509 0x288409c80c913f2 0xa340078a1f1752 0x276c0d681951162) (w 0xc1402789c91432 0x3bc48d88fb02ca 0x3e00089eb0d9a 0x3c064c0e9002d)) (q (w 0x3240d6400f8d9a 0x44f5800f0322 0x13e40d1400f8d9a 0x246c0708a1f01b3) (w 0x10145e88cec81e3 0xddc69384d90aca 0x264c085803108a6 0x3c451080d9143e))) (q (q (w 0x5840ca83051162 0x49c07781ad13f2 0x1fc50c804f13b6 0x27ac007812d11f6) (w 0x2052007c6cd0002 0x264c17e801f0126 0x2da43ed83530502 0x19dc1988523140a)) (q (w 0x26bc01e809f1442 0x3c02789db141e 0x22c40b080ef1236 0x64447d8305032a) (w 0x1b3400089eb035a 0x1ec404b401f9392 0x2ea444784e70502 0xcc4565852318ba)))) (q (q (q (w 0x94c0b88760807b 0x5cc0bc81e3059a 0x28843b88d270592 0x1ba44c98031007a) (w 0x23ec182801f143e 0x5840ca81911162 0x276c50789af035a 0x3bc48d800f009e)) (q (w 0x324366800113d6 0x31471f401f8d9a 0x3c00f807f0116 0x19400089eb0d9a) (w 0x2cfa000c00113d6 0x3e374830f09ca 0x23cc47f892d11d5 0x24b4451401f91f2))) (q (q (w 0x22bc45588b5114e 0x24b44634031914a 0x2e44dd409391aa 0x25e4ec89df11da) (w 0x1641698093119d 0x2ec4e6409389be 0x13942068a09143a 0x13c04b801f061e)) (q (w 0x27e374800100b2 0x23b44dd844b001d 0x2e6289870913b2 0x402780930049) (w 0x4027802500aa 0x277405c80968127 0x18fc50d409793be 0x402c8513013e))))) (q (q (q (q (w 0xcba04fc04f012e 0x84405089fd00c2 0x288c1c485c709ca 0x28244db8a1d139a) (w 0x25c00f809f11b6 0x1860008059009e 0x157c4dd84c31191 0x1860278061013f)) (q (w 0x184050c055139d 0x2e60b0804f0126 0x16449680ef01bd 0x13c0488041018b) (w 0x230c29280010172 0x2e40488041003e 0x3260008059009e 0x6240188dad1051))) (q (q (w 0x27044e3890d0ca6 0x7c28988c30192 0x24400080590082 0x2e2064c04f0172) (w 0x62424f40d99a5a 0x282450e89cd01b2 0x16402081610192 0x13c05c80910002)) (q (w 0x273446188088193 0x7c06484b501b3 0x13c05c80910082 0x25a05cc00100b2) (w 0x27c47688c902ea 0x1860498060812f 0x2354463892d11b5 0x7c030817519ea)))) (q (q (q (w 0x402c804f012e 0x18602780a10126 0x13c04880c50001 0x2caa049c8c30a4a) (w 0x171c0d680570eb2 0x282450e83890896 0x402c801f0126 0x3640278091096a)) (q (w 0x13c048801f02f6 0x244020800100b2 0x7e02780b900c2 0x7e00f8e510001) (w 0xbd202bc079010d 0x21541c387ad00a2 0x1c2c386863315ca 0x207c41286bf0d8e))) (q (q (w 0x155c0078b5502b2 0x5d4374830f09ca 0x2774225809f0b8e 0x2444ca89d31192) (w 0x402c804f13b2 0x21e02c821a80c3 0x2b9442a8d870b49 0x209428887ad00a2)) (q (w 0x1c343198631103e 0x2d542ab80bb0d8e 0x3e272800f00be 0x69446c86e9061e) (w 0x1bdc1c485c705a6 0x5ec22584b5010e 0x7c030800103d6 0x1c0c1688186810f)))))) (q (q (q (q (q (w 0x164503835113e2 0x11ec48e4093896a 0x7c030809301de 0x3a04bc001010e) (w 0x12d418280970dd2 0x1bdc2258107034a 0x21c04985c70712 0x3e000801f00c2)) (q (w 0x21c00780ef0119 0x27428a8524801f 0x280c50d8c3f0dee 0x18425a8087001e) (w 0x7c0008059009e 0x18628a8896801f 0x361c3da82891909 0x2c9442a87ff0042))) (q (q (w 0x207c41188250412 0x17c0848b2b0aaa 0xe2437b844b096a 0x3b400a40218b8e) (w 0x584248808d00fa 0x18405d84e10042 0x1ba416988b7060e 0x23f447388f5096a)) (q (w 0x3c47688f911e6 0x7c0008059009e 0x560c48056801f 0x16a010c5151011) (w 0x154c15c81b70892 0x20c441380a70146 0x21ec43f87ab15ca 0xa0c1d5888110ea)))) (q (q (q (w 0xcbc48689bf0f12 0x1644e089c301de 0x271c272830f0dd2 0x13c4dd802102f6) (w 0x23ac168827d0002 0x3e00f800f1396 0x3e007804f0141 0x3e00782db0001)) (q (w 0x236c48f80151169 0x7e0548000802b 0x8600081fb001d 0x232202bc1fb0001) (w 0x384504405b8122 0x27c40778be1122a 0x1644678059065e 0x13c02d83050002))) (q (q (w 0x65403c81ac80bf 0x148c0a488a900c3 0x1b3c46680ef1226 0x28d453340798dee) (w 0x2b94035809505fe 0x2144427882f1476 0x22d41468045026e 0x27f42bb862b00c2)) (q (w 0xcbc5f0807911b6 0xe2437b86e9034a 0x402f80458b8e 0x1ab4027805b060a) (w 0x3c02b80650002 0x59401e405f85a6 0x1846978919115e 0x282c182854b01de))))) (q (q (q (q (w 0x235402b80650dd2 0xb4c0d2805b00be 0xf60078001009e 0x2f8447886cf11fd) (w 0xe2402c88f3065e 0x164479804f11da 0x2a4475405f8002 0x3c010800100be)) (q (w 0x3e168803d11f2 0x2452010c02513b9 0x61422584b51142 0x2824054810f1382) (w 0x20c74d8e51002e 0x278c50382d3119e 0x43a01ec12500b2 0x247c0738185002e))) (q (q (w 0x49416288db03ce 0x11ec51f850b0a0e 0x19440e4405f925a 0x266c314884f0d1a) (w 0x1c4c3b38a651282 0x17c0b78183002a 0x171c496844b096a 0x373200ac5070712)) (q (w 0x2434018812b1556 0x6140c786530b76 0x394408789cd0e06 0x231c74d80d5002e) (w 0x3c010803d00b2 0x13c16980e50002 0x8401e80150152 0xb4c0728001001e)))) (q (q (q (w 0x11ec4e54015809e 0x3bc48e816f0152 0xb4c072801511b2 0x4010800f007a) (w 0x228200ac2d1009e 0x271c0c784b5057e 0x5c054810f1232 0x2dc416880d501de)) (q (w 0x235406a8e9b07d6 0x27a450d850705a6 0x4010800f002a 0x81a00ac057009e) (w 0x81a018c07700da 0x2984065403d81fa 0x2ab411240578156 0x245202fc5c7014e))) (q (q (w 0x18602c88cf01de 0x301c1df86571909 0x21ec5728b251676 0xe242a6896b10ea) (w 0x231a035c62b0896 0x27cc46640779012 0x35427e808080f3 0x1ac5b584d90936)) (q (w 0xd9c1b484250f6a 0xcbc03c857700f6 0x15c1c48307034a 0x403080770b8e) (w 0x13c02d80e50a2a 0x12d400a800f05a6 0x16c072851500ee 0x28fa035c04f05a6))))))) (q (q (q (q (q (q (w 0xa144f8407d82de 0x2084381832f0b76 0x16404180611bb6 0x1e2030c307024a) (w 0x5b40284079865e 0x45c0da8787101a 0x11f415d803f144a 0x126c24980c10102)) (q (w 0x17c1b3836b0ffe 0x1e42bb862b00f6 0x171c26c84e100ae 0x1bdc03e80bb0712) (w 0x1ba4225815700c2 0x632028c307034a 0xba414288a31042 0x1dc06a812f0b7a))) (q (q (w 0xc1c02889c1118e 0x16c007800100b2 0x13c16980e5002a 0x7d4451405180d6) (w 0x16f431582e9050a 0x3544e08307025e 0x164028855f096a 0x5402d800f0002)) (q (w 0x2a402782d301ca 0x2e32028c2d10002 0x5c149800d057e 0x107426c8621092a) (w 0x3bc48c816f0a2a 0x5418386f70dd2 0x30fc00788d501aa 0x12d400080591406)))) (q (q (q (w 0x39402d8051138e 0xb6c168804f05a6 0x114463400d8002 0xb4c02d82d9119e) (w 0x402c804f060e 0x560068015001e 0x7c00a80650019 0x7aa00ac00d00ca)) (q (w 0x3c006801505b2 0x3e25c8028801b 0x600081f10019 0x231a006c715040d) (w 0xb4400040159536 0x5e0dd82ce8003 0x1f5a00fc119139d 0x138c65a850f0262))) (q (q (w 0xb54000402982f6 0x11628181d08003 0x91a027c11913b1 0x406b40518016) (w 0x4059829680af 0x18c1f780c680bf 0x18600082a90206 0x1c0a031c0fb029d)) (q (w 0x164467892d14fa 0x18616e806080d7 0x71a03bc16f08f5 0x9a03cc001055a) (w 0xeca02bc2df00ae 0x15a03dc1e1008e 0x19c446b405785c2 0x18403ec00100ae))))) (q (q (q (q (w 0x2647128ba680c3 0xc9c12280691162 0x16ec0c98a190452 0x1e417d8ad700f6) (w 0xb7400481c1045a 0x1f412882a907de 0x272403089db0712 0x15c0028a050096)) (q (w 0x13ec35240058002 0x18c02d404b8002 0x1415483ef0df2 0xcbc00240578002) (w 0x3e42c0820680c3 0x18a034c001067e 0x37cc00240638df2 0x10040fb824280f7))) (q (q (w 0x236c03488b90a2a 0x1ec46a806b0896 0x8ac46784b50b9e 0x2416e805701ca) (w 0x1be402f80590afa 0xaa41f7806300ca 0x16000800500c2 0x8ba02bc523015d)) (q (w 0x4161405f8ea2 0x18e00082c680c3 0xb2a034c0010569 0x41c6406b8002) (w 0x1f600080ce80f7 0xaa2040c00101c5 0x422f40838002 0x23600082c0810f)))) (q (q (q (w 0x2ada049c00108c1 0x423a40958002 0x2660008236812f 0x136a04ec0010955) (w 0x426e40a18002 0x29e00084f08147 0x902055c001047d 0x428e40af8002)) (q (w 0xd600080348167 0x95a05cc0010ac5 0x42c040bb8002 0x31600083fe8183) (w 0x17d2063c0010b25 0x431d40c98002 0x33e00086408197 0x34a06ac0010c95))) (q (q (w 0x414e40d38002 0x36600082b281af 0x1a5a06fc0010405 0x434d40e38002) (w 0x39e000813481cb 0x1a7a076c0010d39 0x419240f18002 0x426000835c81f3)) (q (w 0x372085c00103ad 0x40aa40dd8002 0x48600084ec822f 0xc8a06dc00101b5) (w 0x41b941278002 0x76000801c8257 0x22096c0010371 0x417240098002)))))) (q (q (q (q (q (w 0x4c6000817c825f 0x1d209ac0010521 0x437240758002 0x4e6000828e826f) (w 0xaaa00dc0010035 0x401b413f8002 0x60008338806f 0x287a0a2cd9b053d)) (q (w 0xe544ed4147841a 0x7e00f89ea8293 0x7a0aac177174d 0x52a00fc8cb0082) (w 0x6ec167817f0056 0x184c0f2402b8106 0x39406282068083 0x1f4040820682af))) (q (q (w 0x204096806280fb 0x57617b89da82b3 0x20c08181590415 0x3dc08c831482c3) (w 0x1aa0aec15d02c2 0x3941038081025a 0x304066806880d7 0xc7c5ac832705f6)) (q (w 0x572066c0830e12 0x5743a2803303e2 0x3940b0802481cb 0xdc0a7402582ba) (w 0x2f640e740378df2 0xde07d803681cb 0xb7446440fb82ba 0x1be401280fb0122)))) (q (q (q (w 0xe5c103402582ba 0x86404980e302b6 0x42048c01908a6 0x34741ec80118696) (w 0x14045807f0032 0x24e003810a8033 0x3ee46b80010251 0xa620a7c0250126)) (q (w 0x9c0adc0f30002 0x1a8c042402781f6 0x364035874100da 0x1aa0b2c08b0156) (w 0x1ae0dd81e10156 0x596117871702c9 0x6ac04280e30061 0x28e20b2c08b02ca))) (q (q (w 0x4143db883f007e 0xe242e080291022 0x5944e482fd0172 0x2ce440f855109b2) (w 0x144c37a85770bae 0x283c4d7800f020e 0x56400d818113f2 0x1ac06f88fb0106)) (q (w 0xa60028025093a 0x13402381a90161 0x2e446f81051162 0x136421e81651392) (w 0x207c09d81990aaa 0xb3c137832704f6 0x37c0358029140a 0x287c0c0801b0106))))) (q (q (q (q (w 0x144c24e82e11432 0x94013800f020e 0xb840134029800a 0x21403680dc807f) (w 0x6ec04180630116 0x74a09dc4d90356 0x4ec24d8d771cd6 0x6ac17d861b09b2)) (q (w 0x56403d80bb00d2 0x23ec0028083004a 0x2864373818108f2 0x1c243bd803f13f2) (w 0x9c00780290e3e 0x1401285130e8a 0xa6177810a804f 0xfe00080a90269))) (q (q (w 0xa637c802911aa 0x11fc38785cd0039 0x49405d83f70676 0x19c04241258106) (w 0x494053807d03c2 0x2da40d4881f0aa2 0x83c19380c3087e 0x15dc4e585c114de)) (q (w 0x281c0c080830152 0x144c4fd8a131366 0xbbc002816900b2 0x542033c025001e) (w 0xf743d887990086 0x34942228261102a 0x399463b84a702a6 0x9ec10781d51232)))) (q (q (q (w 0x30fc16785c1064e 0x1ac00d88f9138e 0x15dc0c080830152 0x27dc5018a1b01be) (w 0x1bd403389ab1416 0xa400780590a26 0x140128027093a 0x1d140f880328053)) (q (w 0x9e014871f004e 0x1ce40cd82950135 0x31c15e80ef008a 0x12424d80b31d6e) (w 0x4dc05580d30106 0xa6084802d0076 0x10e12d8dd508a5 0x11624d8dd50141))) (q (q (w 0x28c0e7803b0052 0xa1c04180090212 0x42c0038a1911ae 0x9401385130dea) (w 0xa601382dd000a 0x19e60d813d024d 0x4dc08480a3039e 0x21600282870106)) (q (w 0x13941858c5d0465 0x235c373808511f6 0x9402484b713f2 0xec6114049800a) (w 0x28c08e81cf0c36 0xa1c04180090212 0xb7c4fc88d70dce 0x9c00280250092)))))))) (q (q (q (q (q (q (q (w 0xa601382dd0052 0x73a024cd0511f1 0x1b7407880858146 0x26e0028453092a) (w 0x28606d8d0511a9 0x1c0409b87370135 0x271a061cd0511aa 0x28406140d39b8e)) (q (w 0x39a061c4b501a6 0x1bd404d80430526 0x1642bd86f90a26 0x52021c00502f6) (w 0x12402188d50ee6 0x30c1d780a101be 0x1646e381e8802b 0x940858015000a))) (q (q (w 0x49a00ac029004e 0x28c03481cf0e6e 0x143808083013a 0x9c16e80148087) (w 0x1c0c3028032802b 0x5438f80290e8a 0x37411c890c8053 0x424079811d01de)) (q (w 0x26fc06d86e70106 0x1424e84b5013e 0x3cc67880448093 0x36c05c80090212) (w 0x49c0e74045800a 0x32c06680a309b2 0x20c23c88b700f6 0x11446680090dce)))) (q (q (q (w 0x144c37a80290092 0x543848027004a 0x5601382dd000a 0x287a013c26d11ad) (w 0x59c50c402985c2 0x27e40f989fa808b 0x2c7c10b4049800a 0xc6e781d91112)) (q (w 0xcac1a48eb08137 0x136406b82550136 0x3b2c65a85510f72 0x34fc080881f109e) (w 0x2428985bd0ca6 0x2534058409f8036 0x99c22582731392 0x22c426c843d01ae))) (q (q (w 0x38242a885550332 0x9bc167881f04f6 0x283c47d809f140a 0x354035801b135e) (w 0x41c0078029000e 0x19fc3bf8513029e 0x1240418745002a 0xa6012849d0012)) (q (w 0x24b40f6800b1391 0x1433f849d0b42 0x1d3435c85be8017 0x1f6c3ee8a57105e) (w 0x46c6b483531236 0x73c016800b140a 0x28c17d80ab035e 0x36c09b8109000e))))) (q (q (q (q (w 0x1d140d280270216 0x12404185130dea 0xa246598009093a 0x5401482dd000a) (w 0x56c466400b804a 0x12dc07d4029800a 0x133c0118262805b 0x28ec52b882719aa)) (q (w 0x2194431886d07ea 0x1bd4011c5af0ba2 0x1b9c0d287090a26 0xb407d809f8c56) (w 0x2c00a80250052 0x1417089f88053 0x1bd413c8022805b 0x1b9c384871f0a26))) (q (q (w 0x4ca011c0050c56 0x6ec03482fb187a 0x20c47d80bb00f6 0x1b9c315802308f2) (w 0x1bd4014800f005a 0x1c2400a80250a26 0xb7c4fc40238016 0x4740994029800a)) (q (w 0x235c50280830236 0x12dc04f402d8e8a 0x1b9c05e862b005a 0xb7428986f50052) (w 0x2c00a80250046 0x2a449689be8017 0x8e002805913e2 0x7f2000c0010269)))) (q (q (q (w 0x233a014c6f9007e 0xa41d7892d0002 0x10a000c6f900b2 0x3f4072402981b6) (w 0xc9c43382fb012e 0x10c040807d0256 0x1d1401488cf0012 0x402c8513093a)) (q (w 0x608580050cfe 0xa62de86f5005d 0x26c3d8825f02a1 0x373c00e87b9111e) (w 0xc9c13d8ecb0006 0x6c69f82cf103e 0x270c475808300d6 0xd6449680df0152))) (q (q (w 0x8e28980230052 0x112c13d88a10039 0x1ac00d89c1059e 0x8c02c80a90106) (w 0x1d140198181001e 0x5400580010cfe 0x30403e400f804a 0x3c16e8000803b)) (q (w 0xf0c0058015004a 0x2c00a867f0e8a 0x2e055805e8003 0x6012800100a9) (w 0x582007cc7313f1 0x274407b88cd05c6 0x27dc000800f000a 0x36740244015800a)))))) (q (q (q (q (q (w 0x44fd8015093a 0x1cc14f4023800a 0x31744894025821e 0x3bc185802989b2) (w 0x233416c88f1025e 0x5400080230dc2 0x27dc00782e1000a 0x82a007c0050002)) (q (w 0x560418103018a 0x235a011c07d049d 0x1940b0402d823e 0x8140ae402f8002) (w 0x7ba019c00100ca 0xfe03a80db1362 0x194019816113b1 0x36c01240338002))) (q (q (w 0x6fc0b240258316 0x1ddc06780d90046 0x1a403d88fa8087 0x32024c2fb0616) (w 0x43c2ca814501f2 0x15600280db0316 0x17e198852315ed 0x1d6002808500c5)) (q (w 0x9c08584f90121 0x48400c408188d2 0x4410c401991ae 0x640378121022e) (w 0x14032808b08d2 0x1fc4d880908023 0x44016846901b6 0x4603280810e3e)))) (q (q (q (w 0xb406d80f30019 0x19404181590022 0x13e40214011800a 0x20c0ac8b388033) (w 0xbac0188318805b 0x2ea426c827701c6 0x124016891b18ba 0x22c00c8a1f0dce)) (q (w 0x240418065001e 0x4019801105c2 0x54408886608033 0x77c40a87b1029a) (w 0x17041c4821f1cca 0x272456789af093a 0x1ad46e185b68063 0x28140cf80b70cd2))) (q (q (w 0xcc402f87f10062 0x246c12a81ab0a46 0x1ac59c80d911f6 0x3c3bb84f901aa) (w 0x20c0ac8009093a 0x6456782e100ca 0xc601980010022 0x18d41c28bcb05d9)) (q (w 0x2c7c3928259094e 0x11fc43a82350f62 0x2ea4111888f1112 0x2b2c634805f18ba) (w 0x42a585230662 0x1b9c38480330dea 0x2ce448d4043801e 0xc450f80490086))))) (q (q (q (q (w 0x26bc00c8acf1392 0x56400882e1141e 0x20c00080650066 0x403282050012) (w 0x47411c89188023 0x1140418055025e 0x450c800f0dc6 0x286403780110066)) (q (w 0x136409740198022 0x23e448c830b18ba 0x176416c80550dce 0x640088033001e) (w 0x367400c400f8002 0x8f456540318002 0x2e410380fd1232 0xcc0548159138e))) (q (q (w 0x3c46a80591406 0x20c00080310612 0x3e00280190022 0x304167804102ad) (w 0x3a008c08300b2 0x16a007c00100ca 0x3dc009401985ee 0x19401f40318032)) (q (w 0xce00087030e02 0x3c362834d0769 0xfc19882e6807f 0xc2401988cd119e) (w 0x640188d9d00b2 0x18a00cc0050002 0x2ac5f3812d0056 0x19fc6ce8083002a)))) (q (q (q (w 0x152c0a38065001e 0x276a00ac2e10002 0x6417080150042 0xfc1a482a0802b) (w 0x8601f8345001e 0x5401789d10292 0x56002801905c2 0x4ba00cc2e10126)) (q (w 0x54012811d0052 0x403280190dc2 0xa6002808300de 0x38448a81db059d) (w 0x9416c811d014e 0x1c7c00a800f01b6 0x20c037800100ca 0x6600c80290042))) (q (q (w 0x72c1ce80890605 0x3c33f8745034e 0x38448a402180da 0x2f8c66a40259712) (w 0x6bc2dd82fb0b16 0x3c41b3870300d2 0x1ec025849b0dba 0xa6000800f09f6)) (q (w 0x97c0a083cb0169 0x5340a881150226 0x222c1c787b110aa 0x37342398003111e) (w 0x3c50281dd0ca6 0x244fc89af141e 0xcc429180df11f6 0x20c0ac8b391236))))))) (q (q (q (q (q (q (w 0x64000854b028e 0x8a001c005002a 0x3af2010c0010042 0x1b6473a873b011a) (w 0x11c09181e30da6 0x564007867f00a6 0x35c1338ad30042 0xb3c00084f90036)) (q (w 0x8e002806b0106 0x1cec75f87070b99 0x12640318d77035e 0x4bc011807d02be) (w 0x20c0ac800109f2 0x5402f882d0042 0x113c0524023800a 0x17407f828d02aa))) (q (q (w 0x23ec004800f1162 0x1f6c4e4833101be 0x2b3c02f87a10f36 0x4bc01380030042) (w 0x56459c891b09f2 0x42a581470106 0x712015c0150032 0x1b64729835b1cd6)) (q (w 0x1d1406882750246 0x14007867f0002 0x2b4c36c8122805f 0x23c208800b1ca6) (w 0x20c007867f1cc6 0x1406f800109f2 0x35dc3578b648067 0x99c04b800b0362)))) (q (q (q (w 0x159c01980ad048a 0x13e4007867f005e 0x37c00d81590002 0x14c010806b059e) (w 0x1d1402680470106 0x1f4006400b800a 0x396c011802b0016 0xc01089c9159e)) (q (w 0x19fc0ac8b391236 0x9c4fc8083001e 0x152c0a384f9025e 0x1400a80190002) (w 0x246a001c00100ca 0x3c02480e1005a 0xc00c89f9002a 0x403280050106))) (q (q (w 0x152c6ce81468007 0x2e00180190002 0x7f446788171199 0x2c02c8015001e) (w 0xc04181590252 0x244a006c0050032 0x3c4f889bf00ae 0x140018059002a)) (q (w 0xed41c48bb68037 0x1c7c00a800f0d9e 0x6c01480250016 0x4140608327001a) (w 0x56405480b90252 0x6400a849d001e 0x1c7c00180590106 0xf2005c0050016))))) (q (q (q (q (w 0x20c0ac80a90172 0x194002800b0006 0x46446440018002 0x81c01a8b948007) (w 0x20c19e80168017 0x2e03e800a801b 0x8ec098814b012d 0x2c0f082cf008e)) (q (w 0x3404181590176 0x1cc0a581388017 0x11c0a5400d8536 0x20c03c8061040e) (w 0x340b08bdf001f 0xb3c11d833f0262 0xd04118400d83b6 0x7200ac4050936))) (q (q (w 0x8040ac809d001e 0x32007c0010106 0x15ec005400d8106 0x2e002800f001a) (w 0x446d82010211 0xe00188d6801b 0x3d2007ce27138d 0x290200bc0c901d6)) (q (w 0xf6c2d68071018e 0x4f40b182bd0336 0x366c2298087090a 0x27644dd82cf04b6) (w 0x3cc07b80f90476 0x42403a80a30076 0x20c06d80ef026e 0x2a001c0030016)))) (q (q (q (w 0x1c40cd401985be 0x272405f80b300ce 0x3cc11d80191432 0x3bc09b80750146) (w 0xc24e808301b6 0xe009800b001a 0x4dc09f806700e9 0x181446a80950027)) (q (w 0x1647288703001e 0x2c00680830006 0x2c16e800b00ca 0xddc00a8bde8007) (w 0x20c03d80bb00ea 0x4240a1400f8016 0x4100800b0002 0x6e3b480ae802b))) (q (q (w 0x1394138809911f5 0x14545378213140a 0x42c373805b096a 0x7c4fc823b01ee) (w 0x92c48d82fb0036 0x42407781371c4e 0x6e00280090106 0x6400d8e2711ad)) (q (w 0x2a00ac0150006 0x5600a801b85ba 0x1402781f91431 0xb7c50c401d8016) (w 0x8ec5378a0300b2 0x149425a80a30a2a 0xebc46a801d01b6 0x2c50e808313ee)))))) (q (q (q (q (w 0x27a416e80050002 0x1940058003002a 0x7e44e440018016 0x27c2001c00b000a) (w 0x32cc2ea85c900b2 0x14200ac0050016 0x235c0f68b9503fe 0x3944389803901da)) (q (w 0x7600580050af6 0x2c04180db0025 0x13941858a6c8027 0x3c00888b7064e) (w 0x233446588d7006e 0x19fc00e810b0026 0x1400580090512 0x1d2c2a0810c8013))) (q (q (w 0x19c043823b0156 0x1d4051827119e2 0x3a409b80f3002e 0x235c06d810901de) (w 0x64001800900b2 0x433f8083001a 0xb7400580650016 0x1dc50240038016)) (q (w 0x4dc48d80ab04e2 0xc4003802701de 0x42c0068e51003e 0x6c04180030002) (w 0x4741348850800f 0x27e40848d37035e 0x112c041801911ae 0xc1448015003e)))) (w 0x2c0028001000e 0xc1d7867f03f2 0xb74002800b0002 0x580650016)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h64 h75 h91 h96 h106 h108 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2739443 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3666,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1022,Z4149,Z1022,Z1022⟩,(R u37 Z1914 37),Z2688⟩,⟨⟨Z189,Z3879,Z189,Z189⟩,(R u32 Z1196 32),(R u57 Z2080 57),Z2862⟩,⟨⟨(R u91 (R u75 Z557 75) 91),Z3961,(R u91 (R u75 Z557 75) 91),(R u91 (R u75 Z557 75) 91)⟩,Z1507,Z2371,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R u32 Z796 32),Z4042,(R u32 Z796 32),(R u32 Z796 32)⟩,Z1761,Z2562,(R Z3316 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1062 85),Z4166,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u37 Z1971 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z363,Z3905,Z363,Z363⟩,(R Z1232 u96 96),Z2175,Z2896⟩,⟨⟨(R Z665 u69 69),Z3981,(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1547 u96 96),Z2400,Z3178⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4089,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1809,Z2594,Z3432⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3791,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1102,Z2017,Z2793⟩,⟨⟨Z459,Z3923,Z459,Z459⟩,Z1331,Z2240,(R u57 Z2920 57)⟩,⟨⟨Z717,Z4003,Z717,Z717⟩,Z1599,Z2430,(R Z3209 u122 122)⟩,⟨⟨Z924,Z4107,Z924,Z924⟩,Z1844,Z2650,Z3521⟩⟩,⟨⟨⟨Z161,Z3854,Z161,Z161⟩,(R u21 Z1142 21),Z2048,Z2829⟩,⟨⟨(R u106 Z504 106),Z3942,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u32 (R u28 Z1413 28) 32),Z2343,(R u57 Z2947 57)⟩,⟨⟨Z777,Z4021,Z777,Z777⟩,(R u101 (R u65 Z1698 65) 101),Z2475,(R Z3260 u123 123)⟩,⟨⟨(R u91 Z970 91),Z4133,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u101 Z1890 101),Z2666,Z3617⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3690,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1034,Z4153,Z1034,Z1034⟩,(R u101 Z1934 101),Z2692⟩,⟨⟨Z285,Z3883,Z285,Z285⟩,(R u32 Z1200 32),(R u121 Z2102 121),Z2869⟩,⟨⟨(R Z587 u11 11),Z3967,(R Z587 u11 11),(R Z587 u11 11)⟩,(R u32 Z1515 32),Z2379,(R u57 Z3106 57)⟩,⟨⟨Z808,Z4046,Z808,Z808⟩,Z1773,Z2566,Z3322⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1068 85),(R u101 Z1985 101),Z2753⟩,⟨⟨Z400,Z3910,Z400,Z400⟩,(R u121 (R u91 Z1265 91) 121),(R Z2193 u11 11),Z2903⟩,⟨⟨Z678,Z3989,Z678,Z678⟩,(R u32 Z1556 32),Z2411,(R Z3182 u64 64)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4094,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1814,Z2619,Z3452⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1106 85),Z2025,Z2797⟩,⟨⟨(R u106 Z489 106),Z3930,(R u106 Z489 106),(R u106 Z489 106)⟩,(R Z1339 u122 122),(R u37 Z2278 37),(R u57 Z2924 57)⟩,⟨⟨Z723,Z4007,Z723,Z723⟩,(R u32 (R u28 Z1611 28) 32),Z2434,(R Z3232 u64 64)⟩,⟨⟨Z928,Z4111,Z928,Z928⟩,Z1851,Z2654,Z3546⟩⟩,⟨⟨⟨Z175,Z3861,Z175,Z175⟩,(R u85 Z1158 85),Z2054,Z2839⟩,⟨⟨(R u91 (R u75 Z541 75) 91),Z3948,(R u91 (R u75 Z541 75) 91),(R u91 (R u75 Z541 75) 91)⟩,(R u21 Z1458 21),(R Z2351 u42 42),(R u57 Z2953 57)⟩,⟨⟨(R u32 Z783 32),Z4026,(R u32 Z783 32),(R u32 Z783 32)⟩,Z1724,(R Z2482 u108 108),Z3292⟩,⟨⟨(R u91 Z980 91),Z4137,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 Z1895 101),Z2676,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3721,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1039 u92 92),Z4157,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u101 Z1938 101),Z2696⟩,⟨⟨Z300,Z3895,Z300,Z300⟩,Z1214,(R u106 Z2152 106),(R Z2884 u64 64)⟩,⟨⟨Z619,Z3972,Z619,Z619⟩,Z1520,Z2387,(R u57 Z3118 57)⟩,⟨⟨Z816,Z4079,Z816,Z816⟩,Z1785,Z2580,Z3331⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3778,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1076,(R u101 Z1996 101),Z2767⟩,⟨⟨Z404,Z3915,Z404,Z404⟩,(R u121 (R u91 Z1277 91) 121),(R u75 Z2214 75),Z2908⟩,⟨⟨Z697,Z3993,Z697,Z697⟩,(R u32 Z1563 32),Z2415,Z3188⟩,⟨⟨Z896,Z4098,Z896,Z896⟩,Z1819,(R Z2641 u123 123),Z3467⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3827,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u85 Z1111 85),Z2031,Z2806⟩,⟨⟨Z496,Z3934,Z496,Z496⟩,(R u32 (R u28 Z1405 28) 32),(R u101 Z2310 101),(R u57 Z2929 57)⟩,⟨⟨(R Z749 u11 11),Z4011,(R Z749 u11 11),(R Z749 u11 11)⟩,(R u32 Z1620 32),(R Z2458 u64 64),(R Z3236 u64 64)⟩,⟨⟨Z933,Z4125,Z933,Z933⟩,(R Z1865 u108 108),Z2658,Z3568⟩⟩,⟨⟨⟨Z180,Z3866,Z180,Z180⟩,(R u85 Z1168 85),Z2058,Z2849⟩,⟨⟨(R u75 Z545 75),Z3953,(R u75 Z545 75),(R u75 Z545 75)⟩,(R u85 Z1478 85),Z2359,(R u57 Z3002 57)⟩,⟨⟨Z788,Z4031,Z788,Z788⟩,(R u106 Z1749 106),(R Z2486 u108 108),Z3298⟩,⟨⟨Z990,Z4141,Z990,Z990⟩,(R u101 (R Z1904 u69 69) 101),Z2680,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3746,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1053 21),Z4162,(R u21 Z1053 21),(R u21 Z1053 21)⟩,Z1958,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z323 u5 5),Z3899,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1221,(R (R u106 Z2168 106) u122 122),Z2888⟩,⟨⟨(R Z643 u5 5),Z3977,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1543,Z2392,(R u121 Z3143 121)⟩,⟨⟨(R Z826 u96 96),Z4085,(R Z826 u96 96),(R Z826 u96 96)⟩,Z1799,(R Z2589 u122 122),Z3390⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3784,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1081 21),(R u101 Z2000 101),Z2776⟩,⟨⟨(R u65 Z437 65),Z3919,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u28 Z1302 28),Z2230,(R u57 Z2915 57)⟩,⟨⟨Z709,Z3999,Z709,Z709⟩,Z1595,Z2420,Z3204⟩,⟨⟨Z920,Z4102,Z920,Z920⟩,Z1836,(R Z2646 u123 123),Z3506⟩⟩,⟨⟨⟨Z150,Z3831,Z150,Z150⟩,(R u21 Z1131 21),Z2044,Z2814⟩,⟨⟨(R u106 Z500 106),Z3938,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u28 Z1409 28),Z2329,(R u121 Z2942 121)⟩,⟨⟨(R u75 Z767 75),Z4015,(R u75 Z767 75),(R u75 Z767 75)⟩,(R u37 (R u1 Z1672 1) 37),Z2464,Z3246⟩,⟨⟨(R Z957 u27 27),Z4129,(R Z957 u27 27),(R Z957 u27 27)⟩,(R Z1869 u108 108),Z2662,Z3613⟩⟩,⟨⟨⟨Z184,Z3875,Z184,Z184⟩,Z1189,Z2062,Z2855⟩,⟨⟨(R u91 (R u75 Z550 75) 91),Z3957,(R u91 (R u75 Z550 75) 91),(R u91 (R u75 Z550 75) 91)⟩,Z1496,(R u106 Z2367 106),Z3052⟩,⟨⟨Z792,Z4037,Z792,Z792⟩,Z1754,(R u121 Z2516 121),Z3307⟩,⟨⟨Z1012,Z4145,Z1012,Z1012⟩,(R u37 Z1908 37),Z2684,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3668,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1027,Z4150,Z1027,Z1027⟩,(R u37 Z1915 37),Z2689⟩,⟨⟨Z191,Z3880,Z191,Z191⟩,(R u32 Z1197 32),(R u121 (R u106 Z2093 106) 121),Z2863⟩,⟨⟨(R u91 (R u75 Z558 75) 91),Z3962,(R u91 (R u75 Z558 75) 91),(R u91 (R u75 Z558 75) 91)⟩,Z1510,(R u106 Z2372 106),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R u32 Z797 32),Z4043,(R u32 Z797 32),(R u32 Z797 32)⟩,Z1765,Z2563,Z3317⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 Z1064 85),Z4167,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u37 Z1972 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z365,Z3906,Z365,Z365⟩,Z1235,Z2181,Z2900⟩,⟨⟨(R Z670 u69 69),Z3982,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1548 u96 96),Z2401,(R Z3179 u64 64)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4090,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1810,Z2615,Z3439⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3792,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1103 85),Z2019,Z2794⟩,⟨⟨Z476,Z3926,Z476,Z476⟩,(R (R Z1336 u92 92) u122 122),Z2241,(R u57 Z2921 57)⟩,⟨⟨Z718,Z4004,Z718,Z718⟩,(R Z1603 u96 96),Z2431,(R Z3210 u122 122)⟩,⟨⟨Z925,Z4108,Z925,Z925⟩,Z1847,Z2651,Z3524⟩⟩,⟨⟨⟨Z163,Z3858,Z163,Z163⟩,(R u21 Z1144 21),Z2049,Z2830⟩,⟨⟨(R u106 Z505 106),Z3943,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u28 Z1414 28),Z2344,(R u57 Z2948 57)⟩,⟨⟨Z779,Z4022,Z779,Z779⟩,(R u101 (R u65 Z1703 65) 101),Z2476,(R Z3262 u123 123)⟩,⟨⟨(R u91 Z971 91),Z4134,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z1891 101),Z2667,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1036 u92 92),Z4154,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u101 Z1935 101),Z2693⟩,⟨⟨Z287,Z3884,Z287,Z287⟩,Z1201,(R u121 Z2109 121),Z2875⟩,⟨⟨(R u75 Z592 75),Z3968,(R u75 Z592 75),(R u75 Z592 75)⟩,(R u32 Z1516 32),Z2382,(R u57 Z3111 57)⟩,⟨⟨Z810,Z4047,Z810,Z810⟩,Z1774,Z2567,Z3325⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1069 85),(R u101 Z1986 101),Z2764⟩,⟨⟨Z401,Z3911,Z401,Z401⟩,(R u121 Z1268 121),(R Z2194 u11 11),Z2905⟩,⟨⟨Z681,Z3990,Z681,Z681⟩,(R u32 Z1557 32),Z2412,Z3183⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4095,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1815,Z2627,Z3458⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3820,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1107 85),Z2028,Z2802⟩,⟨⟨Z491,Z3931,Z491,Z491⟩,(R (R Z1340 u92 92) u122 122),(R u37 Z2285 37),(R u57 Z2925 57)⟩,⟨⟨Z724,Z4008,Z724,Z724⟩,(R u32 (R u28 Z1612 28) 32),Z2435,(R Z3233 u64 64)⟩,⟨⟨Z929,Z4112,Z929,Z929⟩,Z1854,Z2655,Z3547⟩⟩,⟨⟨⟨Z176,Z3862,Z176,Z176⟩,(R u85 Z1159 85),Z2055,Z2840⟩,⟨⟨(R u75 Z542 75),Z3949,(R u75 Z542 75),(R u75 Z542 75)⟩,(R u21 Z1462 21),(R Z2354 u42 42),(R u57 Z2955 57)⟩,⟨⟨(R u32 Z785 32),Z4027,(R u32 Z785 32),(R u32 Z785 32)⟩,Z1728,(R Z2483 u108 108),Z3293⟩,⟨⟨(R u91 Z982 91),Z4138,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u101 Z1896 101),Z2677,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1040 u92 92),Z4158,(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u101 Z1939 101),Z2697⟩,⟨⟨Z305,Z3896,Z305,Z305⟩,Z1215,(R (R (R u106 Z2164 106) u108 108) u122 122),(R Z2885 u64 64)⟩,⟨⟨Z621,Z3973,Z621,Z621⟩,Z1532,Z2388,(R u121 Z3132 121)⟩,⟨⟨Z818,Z4080,Z818,Z818⟩,Z1787,Z2583,Z3339⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3780,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1077 21),(R u101 Z1997 101),Z2768⟩,⟨⟨Z405,Z3916,Z405,Z405⟩,Z1288,(R (R Z2217 u108 108) u123 123),Z2909⟩,⟨⟨Z698,Z3994,Z698,Z698⟩,Z1569,Z2416,Z3193⟩,⟨⟨Z898,Z4099,Z898,Z898⟩,Z1820,(R Z2642 u123 123),Z3500⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3828,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u85 Z1112 85),Z2034,Z2811⟩,⟨⟨Z497,Z3935,Z497,Z497⟩,(R u32 (R u28 Z1406 28) 32),(R u101 Z2311 101),(R u121 Z2939 121)⟩,⟨⟨(R u75 Z756 75),Z4012,(R u75 Z756 75),(R u75 Z756 75)⟩,(R (R u32 Z1630 32) u64 64),(R Z2459 u64 64),Z3239⟩,⟨⟨Z934,Z4126,Z934,Z934⟩,(R Z1866 u108 108),Z2659,Z3569⟩⟩,⟨⟨⟨Z181,Z3868,Z181,Z181⟩,(R u85 Z1169 85),Z2059,Z2850⟩,⟨⟨(R u91 (R u75 Z546 75) 91),Z3954,(R u91 (R u75 Z546 75) 91),(R u91 (R u75 Z546 75) 91)⟩,(R u85 Z1481 85),(R u106 Z2361 106),(R u57 Z3010 57)⟩,⟨⟨(R u32 Z789 32),Z4032,(R u32 Z789 32),(R u32 Z789 32)⟩,Z1750,(R Z2487 u108 108),Z3301⟩,⟨⟨(R u28 Z991 28),Z4142,(R u28 Z991 28),(R u28 Z991 28)⟩,Z1905,Z2681,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3752,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4163,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u37 Z1960 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z333,Z3900,Z333,Z333⟩,Z1227,(R (R (R u106 Z2169 106) u108 108) u122 122),Z2889⟩,⟨⟨Z645,Z3978,Z645,Z645⟩,Z1544,Z2394,(R u121 Z3144 121)⟩,⟨⟨(R Z827 u96 96),Z4086,(R Z827 u96 96),(R Z827 u96 96)⟩,Z1800,(R Z2591 u122 122),Z3392⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3786,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1082 21),Z2009,Z2777⟩,⟨⟨(R u65 Z441 65),Z3920,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1313,Z2231,(R u57 Z2916 57)⟩,⟨⟨Z712,Z4000,Z712,Z712⟩,(R u91 Z1596 91),Z2424,(R Z3205 u122 122)⟩,⟨⟨Z921,Z4104,Z921,Z921⟩,Z1839,Z2647,Z3509⟩⟩,⟨⟨⟨Z156,Z3832,Z156,Z156⟩,(R u21 Z1132 21),Z2045,Z2815⟩,⟨⟨(R u106 Z501 106),Z3939,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u28 Z1410 28),Z2332,(R u121 Z2943 121)⟩,⟨⟨(R u75 Z768 75),Z4016,(R u75 Z768 75),(R u75 Z768 75)⟩,(R u37 (R u1 Z1677 1) 37),Z2465,Z3247⟩,⟨⟨(R u91 Z967 91),Z4130,(R u91 Z967 91),(R u91 Z967 91)⟩,(R Z1870 u108 108),Z2663,Z3614⟩⟩,⟨⟨⟨Z185,Z3876,Z185,Z185⟩,(R u32 Z1190 32),Z2063,Z2856⟩,⟨⟨(R u91 (R u75 Z554 75) 91),Z3958,(R u91 (R u75 Z554 75) 91),(R u91 (R u75 Z554 75) 91)⟩,Z1500,(R u106 Z2368 106),(R Z3073 u64 64)⟩,⟨⟨(R u32 Z793 32),Z4038,(R u32 Z793 32),(R u32 Z793 32)⟩,(R u106 Z1755 106),Z2537,(R Z3313 u96 96)⟩,⟨⟨Z1016,Z4146,Z1016,Z1016⟩,(R u37 Z1910 37),Z2685,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3670,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1028,Z4151,Z1028,Z1028⟩,(R u101 Z1932 101),Z2690⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,Z1198,(R u121 (R u106 Z2096 106) 121),Z2865⟩,⟨⟨(R u75 Z560 75),Z3963,(R u75 Z560 75),(R u75 Z560 75)⟩,(R u32 Z1512 32),(R u106 Z2373 106),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z804,Z4044,Z804,Z804⟩,Z1770,Z2564,Z3318⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1065 85),(R u37 Z1974 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z379,Z3908,Z379,Z379⟩,(R u57 Z1242 57),Z2191,Z2901⟩,⟨⟨Z671,Z3983,Z671,Z671⟩,(R Z1550 u96 96),Z2408,(R Z3180 u64 64)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4092,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1811,Z2616,Z3441⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3810,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1104 85),Z2022,Z2795⟩,⟨⟨(R Z481 u42 42),Z3927,(R Z481 u42 42),(R Z481 u42 42)⟩,(R (R Z1337 u92 92) u122 122),Z2242,(R u57 Z2922 57)⟩,⟨⟨Z719,Z4005,Z719,Z719⟩,(R u32 (R u28 Z1607 28) 32),Z2432,Z3211⟩,⟨⟨Z926,Z4109,Z926,Z926⟩,Z1848,Z2652,Z3525⟩⟩,⟨⟨⟨Z172,Z3859,Z172,Z172⟩,(R u85 Z1156 85),Z2051,Z2837⟩,⟨⟨Z506,Z3944,Z506,Z506⟩,Z1447,Z2345,(R u57 Z2950 57)⟩,⟨⟨(R u32 Z780 32),Z4024,(R u32 Z780 32),(R u32 Z780 32)⟩,(R u101 (R u65 Z1704 65) 101),Z2477,(R Z3263 u123 123)⟩,⟨⟨Z972,Z4135,Z972,Z972⟩,(R u101 Z1892 101),Z2674,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1037 u92 92),Z4155,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u101 Z1936 101),Z2694⟩,⟨⟨Z288,Z3885,Z288,Z288⟩,(R u32 Z1202 32),(R u106 Z2148 106),(R Z2880 u64 64)⟩,⟨⟨(R u75 Z596 75),Z3969,(R u75 Z596 75),(R u75 Z596 75)⟩,Z1518,Z2383,(R u57 Z3112 57)⟩,⟨⟨Z812,Z4048,Z812,Z812⟩,Z1775,Z2577,Z3327⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3775,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1073 85),(R u101 Z1987 101),Z2765⟩,⟨⟨Z402,Z3913,Z402,Z402⟩,(R u121 Z1271 121),(R Z2195 u11 11),Z2906⟩,⟨⟨Z688,Z3991,Z688,Z688⟩,(R u32 Z1561 32),Z2413,(R Z3184 u64 64)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4096,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1817,Z2630,Z3460⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3823,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R u85 Z1108 85),Z2029,Z2803⟩,⟨⟨(R u106 Z492 106),Z3932,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u91 (R u75 Z1384 75) 91),(R u101 Z2304 101),(R u57 Z2926 57)⟩,⟨⟨(R Z747 u11 11),Z4009,(R Z747 u11 11),(R Z747 u11 11)⟩,(R u32 (R u28 Z1617 28) 32),Z2439,(R Z3234 u64 64)⟩,⟨⟨Z930,Z4113,Z930,Z930⟩,Z1856,Z2656,Z3563⟩⟩,⟨⟨⟨Z177,Z3863,Z177,Z177⟩,(R u85 Z1166 85),Z2056,Z2841⟩,⟨⟨(R u75 Z543 75),Z3951,(R u75 Z543 75),(R u75 Z543 75)⟩,Z1470,(R u106 Z2356 106),(R u57 Z3000 57)⟩,⟨⟨Z786,Z4029,Z786,Z786⟩,(R Z1734 u42 42),(R Z2484 u108 108),Z3295⟩,⟨⟨Z985,Z4139,Z985,Z985⟩,(R u101 Z1898 101),Z2678,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3724,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1041 u92 92),Z4159,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u101 Z1940 101),Z2699⟩,⟨⟨Z308,Z3897,Z308,Z308⟩,Z1218,(R (R (R u106 Z2166 106) u108 108) u122 122),Z2886⟩,⟨⟨Z622,Z3974,Z622,Z622⟩,Z1533,Z2389,(R u121 Z3137 121)⟩,⟨⟨Z821,Z4083,Z821,Z821⟩,Z1796,Z2586,Z3341⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3782,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1078 21),(R u101 Z1998 101),Z2770⟩,⟨⟨(R u1 Z411 1),Z3917,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u28 Z1290 28),Z2228,Z2910⟩,⟨⟨Z703,Z3997,Z703,Z703⟩,(R u91 Z1591 91),Z2417,Z3199⟩,⟨⟨Z901,Z4100,Z901,Z901⟩,Z1825,(R Z2644 u123 123),Z3501⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,Z2042,Z2812⟩,⟨⟨(R u106 Z498 106),Z3936,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u32 (R u28 Z1407 28) 32),(R u101 Z2322 101),(R u121 Z2940 121)⟩,⟨⟨(R u75 Z757 75),Z4013,(R u75 Z757 75),(R u75 Z757 75)⟩,Z1659,(R Z2460 u64 64),Z3240⟩,⟨⟨Z936,Z4127,Z936,Z936⟩,Z1867,Z2660,Z3570⟩⟩,⟨⟨⟨Z182,Z3873,Z182,Z182⟩,(R u85 Z1170 85),Z2060,Z2852⟩,⟨⟨(R u75 Z547 75),Z3955,(R u75 Z547 75),(R u75 Z547 75)⟩,(R u85 Z1482 85),(R u106 Z2362 106),(R u57 Z3011 57)⟩,⟨⟨Z790,Z4033,Z790,Z790⟩,(R u106 Z1752 106),Z2488,Z3302⟩,⟨⟨(R u28 Z994 28),Z4143,(R u28 Z994 28),(R u28 Z994 28)⟩,(R u37 Z1906 37),Z2682,Z3654⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3756,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1060 85),Z4164,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u37 Z1961 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z334,Z3901,Z334,Z334⟩,(R Z1229 u96 96),Z2170,Z2893⟩,⟨⟨Z647,Z3979,Z647,Z647⟩,Z1545,Z2395,Z3155⟩,⟨⟨Z830,Z4087,Z830,Z830⟩,Z1801,(R Z2592 u122 122),Z3395⟩⟩,⟨⟨⟨Z87,Z3787,Z87,Z87⟩,(R u21 Z1083 21),Z2011,Z2790⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z3921,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,Z1319,Z2232,(R u57 Z2917 57)⟩,⟨⟨Z713,Z4001,Z713,Z713⟩,(R u91 Z1597 91),Z2425,(R Z3206 u122 122)⟩,⟨⟨Z922,Z4105,Z922,Z922⟩,Z1842,Z2648,Z3515⟩⟩,⟨⟨⟨Z159,Z3833,Z159,Z159⟩,(R u21 Z1133 21),Z2046,Z2823⟩,⟨⟨Z502,Z3940,Z502,Z502⟩,(R u32 (R u28 Z1411 28) 32),Z2333,(R u121 Z2944 121)⟩,⟨⟨Z770,Z4017,Z770,Z770⟩,(R u37 (R u1 Z1678 1) 37),Z2470,(R Z3258 u123 123)⟩,⟨⟨Z968,Z4131,Z968,Z968⟩,(R u37 (R Z1888 u5 5) 37),Z2664,Z3615⟩⟩,⟨⟨⟨Z186,Z3877,Z186,Z186⟩,(R u32 Z1191 32),Z2064,Z2858⟩,⟨⟨(R u91 (R u75 Z555 75) 91),Z3959,(R u91 (R u75 Z555 75) 91),(R u91 (R u75 Z555 75) 91)⟩,(R u32 Z1503 32),Z2369,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u32 Z794 32),Z4040,(R u32 Z794 32),(R u32 Z794 32)⟩,(R u106 Z1756 106),Z2541,(R Z3314 u96 96)⟩,⟨⟨Z1019,Z4147,Z1019,Z1019⟩,(R u37 Z1911 37),Z2686,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3680,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1031,Z4152,Z1031,Z1031⟩,(R u101 Z1933 101),Z2691⟩,⟨⟨Z284,Z3882,Z284,Z284⟩,(R u32 Z1199 32),(R u121 (R u106 Z2100 106) 121),Z2866⟩,⟨⟨Z565,Z3964,Z565,Z565⟩,(R u32 Z1513 32),(R u106 Z2374 106),Z3105⟩,⟨⟨Z805,Z4045,Z805,Z805⟩,Z1771,Z2565,Z3321⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1066 85),Z1983,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z395,Z3909,Z395,Z395⟩,(R u57 Z1245 57),(R Z2192 u11 11),Z2902⟩,⟨⟨Z676,Z3984,Z676,Z676⟩,Z1553,Z2409,(R Z3181 u64 64)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4093,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1813,Z2618,Z3446⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3811,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u85 Z1105 85),Z2023,Z2796⟩,⟨⟨Z488,Z3928,Z488,Z488⟩,(R (R Z1338 u92 92) u122 122),Z2243,(R u57 Z2923 57)⟩,⟨⟨Z722,Z4006,Z722,Z722⟩,(R u32 Z1608 32),Z2433,Z3231⟩,⟨⟨Z927,Z4110,Z927,Z927⟩,Z1850,Z2653,Z3528⟩⟩,⟨⟨⟨Z173,Z3860,Z173,Z173⟩,(R u85 Z1157 85),Z2052,Z2838⟩,⟨⟨(R u75 Z539 75),Z3947,(R u75 Z539 75),(R u75 Z539 75)⟩,(R u21 Z1449 21),Z2349,(R u57 Z2951 57)⟩,⟨⟨Z781,Z4025,Z781,Z781⟩,Z1712,Z2481,Z3291⟩,⟨⟨(R u91 Z979 91),Z4136,(R u91 Z979 91),(R u91 Z979 91)⟩,(R u101 Z1894 101),Z2675,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1038,Z4156,Z1038,Z1038⟩,(R u101 Z1937 101),Z2695⟩,⟨⟨(R Z298 u69 69),Z3886,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1205,(R u106 Z2150 106),(R Z2881 u64 64)⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z3971,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,Z1519,Z2385,(R u57 Z3117 57)⟩,⟨⟨Z814,Z4049,Z814,Z814⟩,Z1782,Z2579,Z3328⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3776,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1995 101),Z2766⟩,⟨⟨Z403,Z3914,Z403,Z403⟩,(R u121 (R u91 Z1274 91) 121),(R Z2196 u11 11),Z2907⟩,⟨⟨Z694,Z3992,Z694,Z694⟩,(R u32 Z1562 32),Z2414,Z3187⟩,⟨⟨Z883,Z4097,Z883,Z883⟩,Z1818,Z2639,Z3463⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3826,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1109 85),Z2030,Z2804⟩,⟨⟨(R u106 Z495 106),Z3933,(R u106 Z495 106),(R u106 Z495 106)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R u101 Z2307 101),(R u57 Z2928 57)⟩,⟨⟨Z748,Z4010,Z748,Z748⟩,(R u32 (R u28 Z1618 28) 32),(R Z2456 u64 64),(R Z3235 u64 64)⟩,⟨⟨Z932,Z4124,Z932,Z932⟩,Z1857,Z2657,Z3564⟩⟩,⟨⟨⟨Z178,Z3864,Z178,Z178⟩,(R u85 Z1167 85),Z2057,Z2842⟩,⟨⟨(R u91 (R u75 Z544 75) 91),Z3952,(R u91 (R u75 Z544 75) 91),(R u91 (R u75 Z544 75) 91)⟩,(R u85 Z1475 85),Z2358,(R u57 Z3001 57)⟩,⟨⟨(R u32 Z787 32),Z4030,(R u32 Z787 32),(R u32 Z787 32)⟩,(R Z1737 u42 42),Z2485,Z3296⟩,⟨⟨Z989,Z4140,Z989,Z989⟩,(R u101 Z1901 101),Z2679,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3742,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1049 21),Z4161,(R u21 Z1049 21),(R u21 Z1049 21)⟩,(R u101 Z1941 101),Z2700⟩,⟨⟨Z309,Z3898,Z309,Z309⟩,Z1220,(R (R (R u106 Z2167 106) u108 108) u122 122),Z2887⟩,⟨⟨Z630,Z3976,Z630,Z630⟩,Z1536,Z2390,(R u121 Z3138 121)⟩,⟨⟨(R Z824 u96 96),Z4084,(R Z824 u96 96),(R Z824 u96 96)⟩,Z1798,(R Z2588 u122 122),Z3352⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3783,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1080 21),(R u101 Z1999 101),Z2771⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z3918,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z1293,Z2229,Z2911⟩,⟨⟨Z707,Z3998,Z707,Z707⟩,(R u91 Z1592 91),Z2418,Z3200⟩,⟨⟨Z903,Z4101,Z903,Z903⟩,Z1829,(R Z2645 u123 123),Z3505⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,(R u21 Z1130 21),Z2043,Z2813⟩,⟨⟨Z499,Z3937,Z499,Z499⟩,(R u28 Z1408 28),Z2325,(R u121 Z2941 121)⟩,⟨⟨(R u75 Z763 75),Z4014,(R u75 Z763 75),(R u75 Z763 75)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2461 u64 64),Z3241⟩,⟨⟨Z943,Z4128,Z943,Z943⟩,(R Z1868 u108 108),Z2661,Z3591⟩⟩,⟨⟨⟨Z183,Z3874,Z183,Z183⟩,Z1182,Z2061,Z2854⟩,⟨⟨(R u91 (R u75 Z548 75) 91),Z3956,(R u91 (R u75 Z548 75) 91),(R u91 (R u75 Z548 75) 91)⟩,(R u85 Z1488 85),(R u106 Z2366 106),(R u57 Z3013 57)⟩,⟨⟨(R u32 Z791 32),Z4036,(R u32 Z791 32),(R u32 Z791 32)⟩,(R u106 Z1753 106),(R u57 Z2490 57),Z3304⟩,⟨⟨(R u28 Z997 28),Z4144,(R u28 Z997 28),(R u28 Z997 28)⟩,(R u37 Z1907 37),Z2683,Z3656⟩⟩⟩,⟨⟨⟨⟨Z35,Z3758,Z35,Z35⟩,⟨(R u85 Z1061 85),Z4165,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R u37 Z1970 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z352 u69 69),Z3904,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1230 u96 96),Z2171,Z2894⟩,⟨⟨Z648,Z3980,Z648,Z648⟩,Z1546,Z2399,Z3158⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4088,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1808,(R Z2593 u122 122),Z3412⟩⟩,⟨⟨⟨Z88,Z3789,Z88,Z88⟩,(R u21 Z1085 21),Z2016,Z2791⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z3922,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,Z1320,Z2233,(R u57 Z2919 57)⟩,⟨⟨Z714,Z4002,Z714,Z714⟩,(R u91 Z1598 91),Z2428,(R Z3207 u122 122)⟩,⟨⟨Z923,Z4106,Z923,Z923⟩,Z1843,Z2649,Z3519⟩⟩,⟨⟨⟨Z160,Z3835,Z160,Z160⟩,(R u21 Z1141 21),Z2047,Z2824⟩,⟨⟨(R u106 Z503 106),Z3941,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u32 (R u28 Z1412 28) 32),Z2339,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z774,Z4020,Z774,Z774⟩,(R u101 (R u65 Z1692 65) 101),Z2471,(R Z3259 u123 123)⟩,⟨⟨Z969,Z4132,Z969,Z969⟩,(R u101 Z1889 101),Z2665,Z3616⟩⟩,⟨⟨⟨Z187,Z3878,Z187,Z187⟩,Z1192,(R u57 Z2076 57),Z2859⟩,⟨⟨(R u75 Z556 75),Z3960,(R u75 Z556 75),(R u75 Z556 75)⟩,(R u32 Z1504 32),Z2370,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z795,Z4041,Z795,Z795⟩,(R u106 Z1758 106),Z2560,(R Z3315 u96 96)⟩,⟨⟨Z1021,Z4148,Z1021,Z1021⟩,(R u37 Z1913 37),Z2687,Z3665⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
