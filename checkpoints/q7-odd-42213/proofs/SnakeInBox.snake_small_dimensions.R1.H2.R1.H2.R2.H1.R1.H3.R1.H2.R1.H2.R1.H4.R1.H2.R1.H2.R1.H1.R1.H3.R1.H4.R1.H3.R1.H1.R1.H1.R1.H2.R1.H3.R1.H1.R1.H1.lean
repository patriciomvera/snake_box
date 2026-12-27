import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2753178 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178765) (lf 57349) (lf 57349)) (lf 819750800968704134) (lf 118211393151111) (lf 1044961022799544484)) (node (node (lf 112710479093893) (lf 3547567) (lf 112710479093893) (lf 112710479093893)) (lf 11745419407) (lf 12396716473473078771788) (lf 13429788193594314162220)) (node (node (lf 118208171532435) (lf 3359091) (lf 118208171532435) (lf 118208171532435)) (lf 105015777091763) (lf 8120967253) (lf 958515)) (node (node (lf 7010483411371519295630) (lf 126455112319016) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 4228341791) (lf 52232641437727) (lf 14020088513050138345532))) (node (node (node (lf 9463472261) (lf 3359007) (lf 9463472261) (lf 9463472261)) (lf 101716705222823) (lf 745551) (lf 1071984270166999206)) (node (node (lf 82209907429036952849072140) (lf 3391829) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62125695639569) (lf 15101206673) (lf 69826572574823)) (node (node (lf 120407060603027) (lf 3416479) (lf 120407060603027) (lf 120407060603027)) (lf 101717040857256) (lf 53332555817045) (lf 1728691)) (node (node (lf 123705863954577) (lf 123159530176596) (lf 123705863954577) (lf 123705863954577)) (lf 140200551866551) (lf 140202699612319) (lf 14093884496544365527102))) (node (node (node (lf 2617434119) (lf 3195179) (lf 2617434119) (lf 2617434119)) (lf 3288703013) (lf 15906513101) (lf 13282196226605860044840)) (node (node (lf 10403111059) (lf 3490145) (lf 10403111059) (lf 10403111059)) (lf 3959857203) (lf 1744981) (lf 140203773452495)) (node (node (lf 103914654638235) (lf 1376296) (lf 103914654638235) (lf 103914654638235)) (lf 1548349) (lf 123709890978005) (lf 8523800679)) (node (node (lf 125905692598437) (lf 126459138850916) (lf 125905692598437) (lf 125905692598437)) (lf 1441185969645944864) (lf 53332555735073) (lf 141304359002353))) (node (node (node (lf 9731907719) (lf 3424567) (lf 9731907719) (lf 9731907719)) (lf 8707709976289488437388) (lf 14027448519) (lf 136904835899561)) (node (node (lf 117110136348821) (lf 3260777) (lf 117110136348821) (lf 117110136348821)) (lf 11363716799950764670996) (lf 6376054855) (lf 13577312605488242360368)) (node (node (lf 52231030431771) (lf 117658213859356) (lf 52231030431771) (lf 52231030431771)) (lf 68723570745373) (lf 8265136760400524181660) (lf 8389615675)) (node (lf 56627600613383) (lf 125907840311429) (lf 15436906723) (lf 3195139)))) (node (node (node (node (lf 1106053) (lf 3522833) (lf 1106053) (lf 1106053)) (lf 26940786663461) (lf 14027382981) (lf 61029942616103)) (node (node (lf 9961593105863934074886) (lf 3342661) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8781505959783715618958) (lf 16174948559) (lf 132507057823917)) (node (node (lf 118209782210711) (lf 3252619) (lf 118209782210711) (lf 118209782210711)) (lf 105015777091735) (lf 6376104027) (lf 974899)) (node (node (lf 8191210140627843072142) (lf 125356405981236) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 8523341879) (lf 105785658228184424664121374) (lf 141304224522429))) (node (node (node (lf 11074117765) (lf 3227941) (lf 11074117765) (lf 11074117765)) (lf 8560118009301034123428) (lf 1794255) (lf 1908841)) (node (node (lf 6493974569610265067656) (lf 3178841) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849705) (lf 5839167571) (lf 69826572574767)) (node (node (lf 1286173) (lf 3539325) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 51133398294557) (lf 8121131093)) (node (node (lf 1351717) (lf 136353669906516) (lf 1351717) (lf 1351717)) (lf 140200551833759) (lf 140202699514015) (lf 141304358985919))) (node (node (node (lf 10134560903) (lf 3326251) (lf 10134560903) (lf 10134560903)) (lf 4094009381) (lf 15906611405) (lf 15638257893)) (node (node (lf 1220629) (lf 3375461) (lf 1220629) (lf 1220629)) (lf 12282405043) (lf 6241820741) (lf 1144046262788341966)) (node (node (lf 121506840682645) (lf 1753174) (lf 121506840682645) (lf 121506840682645)) (lf 33539064504349) (lf 121510733455517) (lf 7986798647)) (node (node (lf 99517413499013) (lf 139653278580836) (lf 99517413499013) (lf 99517413499013)) (lf 55531042086981) (lf 141302345474257) (lf 141304358904033))) (node (node (node (lf 11342520453) (lf 3391803) (lf 11342520453) (lf 11342520453)) (lf 4228243495) (lf 14966972615) (lf 16175145129)) (node (node (lf 954862087519248530) (lf 3342701) (lf 954862087519248530) (lf 954862087519248530)) (lf 103915996881045) (lf 52232641372183) (lf 141303419363537)) (node (node (lf 86441664369572614550765582) (lf 131951865233436) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139100906021021) (lf 53332690034775) (lf 17114833147)) (node (lf 10847144907794660253702) (lf 56630687948871) (lf 59930162274341) (lf 3293443)))) (node (node (node (node (lf 1089541) (lf 3277079) (lf 1089541) (lf 1089541)) (lf 10920940892388331929636) (lf 14027366537) (lf 108203214782563847118798886)) (node (node (lf 113810124972175) (lf 3342663) (lf 113810124972175) (lf 113810124972175)) (lf 62125695688745) (lf 132505178595473) (lf 139104127590605)) (node (node (lf 1269787) (lf 3449251) (lf 1269787) (lf 1269787)) (lf 855785096552530070) (lf 16846135515) (lf 811059)) (node (node (lf 2214846493) (lf 123157516910646) (lf 2214846493) (lf 2214846493)) (lf 34638576148511) (lf 123710025162959) (lf 1153060609606779068))) (node (node (node (lf 13221798021) (lf 3227943) (lf 13221798021) (lf 13221798021)) (lf 8560118009301034107016) (lf 6241787981) (lf 66528037642343)) (node (node (lf 7674638256168252850312) (lf 3391835) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030833297) (lf 6107586579) (lf 13503521126143398363182)) (node (node (lf 33537319477269) (lf 3441023) (lf 33537319477269) (lf 33537319477269)) (lf 12819341499) (lf 53332555767837) (lf 8389566517)) (node (node (lf 55528894308389) (lf 125358687682646) (lf 55528894308389) (lf 55528894308389)) (lf 1144019321196232862) (lf 9371950412022486253726) (lf 140204578824383))) (node (node (node (lf 11208351879) (lf 3375413) (lf 11208351879) (lf 11208351879)) (lf 12685025453) (lf 1695823) (lf 132506789404841)) (node (node (lf 46732801187861) (lf 3539301) (lf 46732801187861) (lf 46732801187861)) (lf 12282388627) (lf 51132995510293) (lf 1974385)) (node (node (lf 8117414157133615939724) (lf 1966192) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4094074909) (lf 123709890928797) (lf 17181909224)) (node (node (lf 810742502202318980) (lf 139653412798566) (lf 810742502202318980) (lf 810742502202318980)) (lf 14295867589) (lf 1153045214564941984) (lf 141303956250849))) (node (node (node (lf 24740957921293) (lf 3277119) (lf 24740957921293) (lf 24740957921293)) (lf 7449600047) (lf 14966972559) (lf 68727060930661)) (node (node (lf 47830836371475) (lf 3285391) (lf 47830836371475) (lf 47830836371475)) (lf 846776247694688404) (lf 122060220809414) (lf 9445818464107210014896)) (node (node (lf 122608365609119) (lf 116558836432926) (lf 122608365609119) (lf 122608365609119)) (lf 139100905906333) (lf 53332690001951) (lf 17114816699)) (node (lf 127005338443943) (lf 1468229558850871302) (lf 107598678058756990325784612) (lf 3416479)))) (node (node (node (node (lf 4630618117) (lf 3293467) (lf 4630618117) (lf 4630618117)) (lf 10920940892388331913224) (lf 127556637982856) (lf 128108608413863)) (node (node (lf 927837191354310790) (lf 3293515) (lf 927837191354310790) (lf 927837191354310790)) (lf 26941055115281) (lf 132506252353741) (lf 1080994217999302828)) (node (node (lf 10404369013426366930962) (lf 3187075) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 101717107974313) (lf 14698569883) (lf 2056403)) (node (node (lf 6509830173) (lf 136351656640566) (lf 6509830173) (lf 6509830173)) (lf 69823216672799) (lf 123710025097375) (lf 69827243532351))) (node (node (node (lf 2617319431) (lf 3424553) (lf 2617319431) (lf 2617319431)) (lf 1532077) (lf 5167947789) (lf 62129454227497)) (node (node (lf 10134659219) (lf 3211615) (lf 10134659219) (lf 10134659219)) (lf 1080961229026295952) (lf 14698602707) (lf 132507192058031)) (node (node (lf 51131384569877) (lf 1179664) (lf 51131384569877) (lf 51131384569877)) (lf 16845889723) (lf 68725718556749) (lf 8523817079)) (node (node (lf 10773132750418941878276) (lf 139652339056726) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 4094042145) (lf 53332690051105) (lf 1153061709118423230))) (node (node (node (lf 7305658333200028598407) (lf 3506485) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11611185293) (lf 6375989319) (lf 136905372803301)) (node (node (lf 117108525670547) (lf 3457383) (lf 117108525670547) (lf 117108525670547)) (lf 11363464594523139899412) (lf 117112082825364) (lf 62129722499121)) (node (node (lf 52229017165851) (lf 86871887822876) (lf 52229017165851) (lf 52229017165851)) (lf 8389107741) (lf 139103053717709) (lf 140754200363192)) (node (node (lf 30239724216359) (lf 138555109113976) (lf 30239724216359) (lf 30239724216359)) (lf 14295801989) (lf 1859683) (lf 1157564758855909600))) (node (node (node (lf 95117487743109) (lf 3440961) (lf 95117487743109) (lf 95117487743109)) (lf 12819243183) (lf 62128917192783) (lf 68727060930605)) (node (node (lf 47832447049751) (lf 3441009) (lf 47832447049751) (lf 47832447049751)) (lf 11437512784544503578662) (lf 999917328870719638) (lf 9445818463007429755056)) (node (node (lf 105014031999119) (lf 100066832859176) (lf 105014031999119) (lf 105014031999119)) (lf 1135011022429847708) (lf 69825364451415) (lf 68726792364093)) (node (lf 100617059360903) (lf 15503909063) (lf 130307766132901) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 3244303) (lf 155653) (lf 155653)) (lf 1035923583082487942) (lf 127007486173319) (lf 1062975421309026468)) (node (node (lf 112711552835717) (lf 3178821) (lf 112711552835717) (lf 112711552835717)) (lf 16040452263) (lf 12396644407632502292496) (lf 13429788191944442740780)) (node (node (lf 118209782145171) (lf 3391859) (lf 118209782145171) (lf 118209782145171)) (lf 101717107957927) (lf 189124053745748) (lf 1007735)) (node (node (lf 8191075032088930599054) (lf 131952670539816) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 8523341883) (lf 69825364418591) (lf 14020088509751603462204))) (node (node (node (lf 10000343173) (lf 3522847) (lf 10000343173) (lf 10000343173)) (lf 101716168335497) (lf 181425459019852) (lf 1044962122311188646)) (node (node (lf 97316511015049) (lf 3490133) (lf 97316511015049) (lf 97316511015049)) (lf 7583703057) (lf 16174948497) (lf 62129856897103)) (node (node (lf 120409073885339) (lf 3441021) (lf 120409073885339) (lf 120409073885339)) (lf 136351858475188) (lf 68725987057755) (lf 137454121795762)) (node (node (lf 123705863938193) (lf 125358553464916) (lf 123705863938193) (lf 123705863938193)) (lf 140200551866527) (lf 140202699579599) (lf 14093884494345342271550))) (node (node (node (lf 4764917767) (lf 3244331) (lf 4764917767) (lf 4764917767)) (lf 4094042157) (lf 14832738501) (lf 13282196226605860028456)) (node (node (lf 14161207443) (lf 3514795) (lf 14161207443) (lf 14161207443)) (lf 3557187603) (lf 6241820755) (lf 140203773452463)) (node (node (lf 121506572230797) (lf 1474612) (lf 121506572230797) (lf 121506572230797)) (lf 4094124085) (lf 139103322218715) (lf 8523800663)) (node (node (lf 99517145063557) (lf 131956697071716) (lf 99517145063557) (lf 99517145063557)) (lf 175926021586976) (lf 6510223393) (lf 141304359002337))) (node (node (node (lf 11342520455) (lf 3473719) (lf 11342520455) (lf 11342520455)) (lf 3288719399) (lf 14966989007) (lf 15638241449)) (node (node (lf 117110136283269) (lf 3309929) (lf 117110136283269) (lf 117110136283269)) (lf 103916265447589) (lf 6376054807) (lf 13577312604388730732592)) (node (node (lf 86441664234464075638292494) (lf 123155772080156) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 95509714816837451367415836) (lf 9298167940976811278492) (lf 8523833435)) (node (lf 56628540203047) (lf 125908377182341) (lf 1876069) (lf 3227907)))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 1204357) (lf 1204357)) (lf 57727112241189) (lf 13356277897) (lf 56631493189671)) (node (node (lf 9961593105864873598982) (lf 3211591) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1450033) (lf 14027448465) (lf 139104396091597)) (node (node (lf 118209782145159) (lf 3375481) (lf 118209782145159) (lf 118209782145159)) (lf 101717107859607) (lf 104576584825608357357961242) (lf 1007715)) (node (node (lf 8191210140077751713934) (lf 131953475846196) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 4228243487) (lf 123710025195735) (lf 139104127525053))) (node (node (node (lf 13221601413) (lf 3260709) (lf 13221601413) (lf 13221601413)) (lf 8560081976655523119240) (lf 14631420108) (lf 62129454243941)) (node (node (lf 7674566190327676371080) (lf 3211609) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030849681) (lf 6107603027) (lf 69826438291535)) (node (node (lf 18143888236565) (lf 3359103) (lf 18143888236565) (lf 18143888236565)) (lf 4228358203) (lf 68725718605853) (lf 8121131061)) (node (node (lf 29140078370853) (lf 138552693194836) (lf 29140078370853) (lf 29140078370853)) (lf 140200551768223) (lf 9371954918371161194702) (lf 141304358887647))) (node (node (node (lf 11208302727) (lf 3457327) (lf 11208302727) (lf 11208302727)) (lf 7315234853) (lf 14832738445) (lf 128108608659625)) (node (node (lf 29139004465171) (lf 3391845) (lf 29139004465171) (lf 29139004465171)) (lf 12550840499) (lf 6241820693) (lf 1080995317645164718)) (node (node (lf 6936696433977169445004) (lf 1835104) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570860085) (lf 139103053766813) (lf 7986667575)) (node (node (lf 125906229502117) (lf 131956831289446) (lf 125906229502117) (lf 125906229502117)) (lf 55531042021381) (lf 141302345474209) (lf 141304224751857))) (node (node (node (lf 11342585993) (lf 3522875) (lf 11342585993) (lf 11342585993)) (lf 3154436111) (lf 16040714439) (lf 16712016041)) (node (node (lf 954862087519248516) (lf 3162479) (lf 954862087519248516) (lf 954862087519248516)) (lf 846777897163571364) (lf 103367511432038389123694614) (lf 141303419347177)) (node (node (lf 88521357615255) (lf 138548935098396) (lf 88521357615255) (lf 88521357615255)) (lf 103915996946589) (lf 69825498701915) (lf 16980599003)) (node (lf 10847144912193109417990) (lf 47834057990151) (lf 107598678076773038304280644) (lf 3318163)))) (node (node (node (node (lf 1409359877) (lf 3293463) (lf 1409359877) (lf 1409359877)) (lf 89464347790445215167578120) (lf 127557309087940) (lf 108203214755541699262988326)) (node (node (lf 113811198713999) (lf 3162443) (lf 113811198713999) (lf 113811198713999)) (lf 3288719377) (lf 15101206733) (lf 139104127590573)) (node (node (lf 32437673631771) (lf 3473785) (lf 32437673631771) (lf 32437673631771)) (lf 828762948696850582) (lf 14832853147) (lf 679987)) (node (node (lf 2214846481) (lf 125356540198966) (lf 2214846481) (lf 2214846481)) (lf 69823216705591) (lf 140202833862871) (lf 1139548160517701820))) (node (node (node (lf 7231862348606289805445) (lf 3309863) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 385069) (lf 7315529805) (lf 62129454243881)) (node (node (lf 7674638256168252833928) (lf 3178845) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030800529) (lf 14430150867) (lf 13503584176538181550126)) (node (node (lf 51129505521685) (lf 3473791) (lf 51129505521685) (lf 51129505521685)) (lf 12685107355) (lf 68725987057741) (lf 7852564565)) (node (node (lf 55528088969221) (lf 126458199326806) (lf 55528088969221) (lf 55528088969221)) (lf 4228358193) (lf 1843297) (lf 140203773386943))) (node (node (node (lf 11208417415) (lf 3391797) (lf 11208417415) (lf 11208417415)) (lf 11879686285) (lf 5436465223) (lf 16712016103)) (node (node (lf 46732801122309) (lf 3359079) (lf 46732801122309) (lf 46732801122309)) (lf 837769598330101906) (lf 102762974726246480931749908) (lf 62129856946225)) (node (node (lf 8117414155484147122316) (lf 2031736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 8389107765) (lf 139103322218701) (lf 140754200363192)) (node (node (lf 1026915284316102788) (lf 136355548954736) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 15369609413) (lf 9445746397716005126304) (lf 1157564759124410608))) (node (node (node (lf 42333143965709) (lf 3350935) (lf 42333143965709) (lf 42333143965709)) (lf 7449468943) (lf 16040714383) (lf 62129722662989)) (node (node (lf 47832446984211) (lf 3342703) (lf 47832446984211) (lf 47832446984211)) (lf 846777897163456660) (lf 122060220809366) (lf 8892402629997261095088)) (node (node (lf 87421577519247) (lf 123155906297886) (lf 87421577519247) (lf 87421577519247)) (lf 851282596235411612) (lf 69825498701903) (lf 16846119099)) (node (lf 100616656707719) (lf 14430101703) (lf 107598678076771388835266596) (lf 3449251)))) (node (node (node (node (lf 2483200005) (lf 3326235) (lf 2483200005) (lf 2483200005)) (lf 97318121824421) (lf 127557309087880) (lf 127008828350631)) (node (node (lf 1187857) (lf 3342667) (lf 1187857) (lf 1187857)) (lf 7583703085) (lf 123709085556881) (lf 1135039063399170220)) (node (node (lf 87421711769747) (lf 3219847) (lf 87421711769747) (lf 87421711769747)) (lf 136901614297269) (lf 16846119067) (lf 2056371)) (node (node (lf 6509830161) (lf 138550679928886) (lf 6509830161) (lf 6509830161)) (lf 69823216607263) (lf 140202833862815) (lf 14093884496544902529118))) (node (node (node (lf 4764803079) (lf 3457321) (lf 4764803079) (lf 4764803079)) (lf 1532079) (lf 7315628109) (lf 66527500738601)) (node (node (lf 10403094675) (lf 3318163) (lf 10403094675) (lf 10403094675)) (lf 1080961228892078224) (lf 14430134419) (lf 140203907735759)) (node (node (lf 85837127663781805736280084) (lf 131951059927056) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12550824091) (lf 68725718556701) (lf 8121147495)) (node (node (lf 10773348923201055662084) (lf 125359358771296) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 1441185969645944864) (lf 6510338081) (lf 1153061708313116862))) (node (node (node (lf 1122313) (lf 3522869) (lf 1122313) (lf 1122313)) (lf 15906218149) (lf 7449731143) (lf 16175145189)) (node (node (lf 117110136283283) (lf 3506535) (lf 117110136283283) (lf 117110136283283)) (lf 11363716799950764785700) (lf 990909030104334484) (lf 13577312605488510992464)) (node (node (lf 34636831121431) (lf 98966515908636) (lf 34636831121431) (lf 34636831121431)) (lf 33538661785629) (lf 121510330736797) (lf 2056315)) (node (node (lf 56628003282983) (lf 139654620758136) (lf 56628003282983) (lf 56628003282983)) (lf 15369543813) (lf 6913040483) (lf 1157563659344281824))) (node (node (node (lf 95118293082253) (lf 3473729) (lf 95118293082253) (lf 95118293082253)) (lf 11879702671) (lf 62128917192781) (lf 68726792429645)) (node (node (lf 47832446984199) (lf 3457393) (lf 47832446984199) (lf 47832446984199)) (lf 11437512784544503578646) (lf 6510272597) (lf 974965)) (node (node (lf 122606218043535) (lf 117659019165736) (lf 122606218043535) (lf 122606218043535)) (lf 1135011022027194524) (lf 52232909938719) (lf 14020088513050675347548)) (node (lf 127005875364007) (lf 14430036103) (lf 128108474179749) (lf 3178761))))) (node (node (node (node (node (lf 155655) (lf 3293455) (lf 155655) (lf 155655)) (lf 1035927981531652230) (lf 127008023044231) (lf 1062977070777794724)) (node (node (lf 112711552966797) (lf 3227973) (lf 112711552966797) (lf 112711552966797)) (lf 16040583343) (lf 12396716465226540220432) (lf 139104396091621)) (node (node (lf 100615985488007) (lf 3424627) (lf 100615985488007) (lf 100615985488007)) (lf 101717107957911) (lf 189124053827670) (lf 974947)) (node (node (lf 8191210140627843104918) (lf 136350717116456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228309039) (lf 69825364353055) (lf 139105067049149))) (node (node (node (lf 11074084997) (lf 3178789) (lf 11074084997) (lf 11074084997)) (lf 101716168319113) (lf 1695949) (lf 1071984270166769830)) (node (node (lf 114910844559501) (lf 3359063) (lf 114910844559501) (lf 114910844559501)) (lf 91882494582086001678942224) (lf 132506252353681) (lf 62129856897071)) (node (node (lf 837756402579759250) (lf 3473789) (lf 837756402579759250) (lf 837756402579759250)) (lf 136351858475176) (lf 53332555816989) (lf 8389599349)) (node (node (lf 88521290514576) (lf 126458065109076) (lf 88521290514576) (lf 88521290514576)) (lf 105015642808479) (lf 122609976598687) (lf 141304358985967))) (node (node (node (lf 4765048839) (lf 3260715) (lf 4765048839) (lf 4765048839)) (lf 3288702989) (lf 15906480325) (lf 132506789404901)) (node (node (lf 14161240211) (lf 3539297) (lf 14161240211) (lf 14161240211)) (lf 3959873587) (lf 5704933397) (lf 131407143362735)) (node (node (lf 121508719730843) (lf 1490998) (lf 121508719730843) (lf 121508719730843)) (lf 4094124061) (lf 123709890977949) (lf 8523800631)) (node (node (lf 125906229469349) (lf 136354743648356) (lf 125906229469349) (lf 125906229469349)) (lf 175925887369248) (lf 12986944728738600452128) (lf 141304358969585))) (node (node (node (lf 92918464454789) (lf 3506487) (lf 92918464454789) (lf 92918464454789)) (lf 4228259887) (lf 16040730831) (lf 16712081641)) (node (node (lf 810733704834072708) (lf 3178861) (lf 810733704834072708) (lf 810733704834072708)) (lf 103916265447573) (lf 5839052823) (lf 132507192107241)) (node (node (lf 86441664369572614550798358) (lf 125354795368476) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 103916399665309) (lf 9298154428528259072156) (lf 8523833403)) (node (lf 56628540137479) (lf 1026937276964839556) (lf 59930430971941) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 3293461) (lf 1204359) (lf 1204359)) (lf 57727649128457) (lf 14027382921) (lf 61029808136231)) (node (node (lf 87420906365063) (lf 3227975) (lf 87420906365063) (lf 87420906365063)) (lf 3288719401) (lf 132506252353743) (lf 139104396091565)) (node (node (lf 819742003734659206) (lf 3408249) (lf 819742003734659206) (lf 819742003734659206)) (lf 105015642742935) (lf 14967087323) (lf 1007699)) (node (node (lf 1318945) (lf 116560447045686) (lf 1318945) (lf 1318945)) (lf 8523341871) (lf 140202833862875) (lf 1153060609606910172))) (node (node (node (lf 11074183301) (lf 3309861) (lf 11074183301) (lf 11074183301)) (lf 8560118005452542083208) (lf 1679437) (lf 66527500755045)) (node (node (lf 7674638247921714299016) (lf 3227993) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318390276241) (lf 5704933395) (lf 69826438291503)) (node (node (lf 51129505521691) (lf 3383707) (lf 51129505521691) (lf 51129505521691)) (lf 4228341787) (lf 53332555767885) (lf 8389566565)) (node (node (lf 55528357437477) (lf 139652204838996) (lf 55528357437477) (lf 55528357437477)) (lf 860289795624386718) (lf 8265145767599913156766) (lf 141304358887615))) (node (node (node (lf 13355786375) (lf 3211569) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 15906480269) (lf 136905372803303)) (node (node (lf 46732801122323) (lf 3424613) (lf 46732801122323) (lf 46732801122323)) (lf 12148170899) (lf 5704818709) (lf 1144046262788145326)) (node (node (lf 8117288054694580748428) (lf 1867876) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723570860061) (lf 123709890928845) (lf 2039929)) (node (node (lf 125905692565637) (lf 136354877866086) (lf 125905692565637) (lf 125905692565637)) (lf 1459212463857246212) (lf 1153045214564942032) (lf 141304224751841))) (node (node (node (lf 756683911430455428) (lf 3277117) (lf 756683911430455428) (lf 756683911430455428)) (lf 7449468967) (lf 13893165199) (lf 9150666052579048063144)) (node (node (lf 1237015) (lf 3211631) (lf 1237015) (lf 1237015)) (lf 846777897163571348) (lf 118211661586583) (lf 141303419347153)) (node (node (lf 105014166282391) (lf 139648446742556) (lf 105014166282391) (lf 105014166282391)) (lf 139100905971885) (lf 53332690001999) (lf 16980598971)) (node (lf 100617059377319) (lf 56630687883271) (lf 107598678076773038304280612) (lf 3326211)))) (node (node (node (node (lf 2483101701) (lf 3162395) (lf 2483101701) (lf 2483101701)) (lf 10920940888539839889416) (lf 114362498449544) (lf 108203214782563847118569510)) (node (node (lf 96217938911367) (lf 3195211) (lf 96217938911367) (lf 96217938911367)) (lf 7583703087) (lf 16174948557) (lf 130307497500845)) (node (node (lf 50029859676187) (lf 3506553) (lf 50029859676187) (lf 50029859676187)) (lf 855785096552431766) (lf 16846151899) (lf 111830139851395718072385586)) (node (node (lf 6509830175) (lf 126456051843126) (lf 6509830175) (lf 6509830175)) (lf 69823216705567) (lf 123710025162911) (lf 1153060608667254972))) (node (node (node (lf 1105927) (lf 3375401) (lf 1105927) (lf 1105927)) (lf 163831125229612) (lf 6241755205) (lf 66527500754985)) (node (node (lf 1543675923) (lf 3293533) (lf 1543675923) (lf 1543675923)) (lf 797232803100295312) (lf 14698586323) (lf 140203907735783)) (node (node (lf 51131384602653) (lf 3506559) (lf 51131384602653) (lf 51131384602653)) (lf 16845873339) (lf 53332555702301) (lf 7852564533)) (node (node (lf 55528894341157) (lf 131955757547606) (lf 55528894341157) (lf 55528894341157)) (lf 4228358177) (lf 6510338141) (lf 1153061709118554334))) (node (node (node (lf 13355901063) (lf 3424565) (lf 13355901063) (lf 13355901063)) (lf 15906250925) (lf 6376005711) (lf 136904835915945)) (node (node (lf 10182981046450943836164) (lf 3408231) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1482805) (lf 120960574963908) (lf 62129856913457)) (node (node (lf 8117414157133615890572) (lf 2064508) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 4094009373) (lf 123709890863261) (lf 17181909176)) (node (node (lf 1026919682631049348) (lf 138554572243056) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 13758931077) (lf 1153045214564843680) (lf 1157564759124410592))) (node (node (node (lf 9887797121270329483268) (lf 3375425) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 91277957943850287122137102) (lf 8781650092566125265038) (lf 62129722662957)) (node (node (lf 30238650327047) (lf 3375473) (lf 30238650327047) (lf 30238650327047)) (lf 1499191) (lf 118211594469526) (lf 9445818464107209818288)) (node (node (lf 105014032031895) (lf 126454441230366) (lf 105014032031895) (lf 105014032031895)) (lf 1135011022429913260) (lf 53332689936415) (lf 1144052860663316666)) (node (lf 127005875314855) (lf 15503843527) (lf 107598678076773038304034852) (lf 3514795)))) (node (node (node (node (lf 4630683653) (lf 3490077) (lf 4630683653) (lf 4630683653)) (lf 101716168335525) (lf 127557309071496) (lf 131407143297191)) (node (node (lf 44533509398541) (lf 3211601) (lf 44533509398541) (lf 44533509398541)) (lf 3288670225) (lf 132505178579089) (lf 1135037413527748780)) (node (node (lf 102815008792731) (lf 3375485) (lf 102815008792731) (lf 102815008792731)) (lf 136901614297257) (lf 9224371956933029675162) (lf 1859795)) (node (node (lf 88521357631633) (lf 139650191573046) (lf 88521357631633) (lf 88521357631633)) (lf 96114251522628260181950494) (lf 140202699612375) (lf 14093884496544902529086))) (node (node (node (lf 1543626759) (lf 3522857) (lf 1543626759) (lf 1543626759)) (lf 12483674284) (lf 14027432133) (lf 66528037642281)) (node (node (lf 12013707411) (lf 3375457) (lf 12013707411) (lf 12013707411)) (lf 1466419) (lf 14698569875) (lf 140203907735727)) (node (node (lf 85837127663781805736280076) (lf 1277980) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 16845856923) (lf 68725718491165) (lf 8121147479)) (node (node (lf 99517413531813) (lf 126458870415456) (lf 99517413531813) (lf 99517413531813)) (lf 175926021685296) (lf 6510321745) (lf 1148555359906676926))) (node (node (node (lf 1188959098322862084) (lf 3359031) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 15906349229) (lf 7449862223) (lf 132506789388457)) (node (node (lf 99516339626117) (lf 3539303) (lf 99516339626117) (lf 99516339626117)) (lf 11363716799950764785684) (lf 120960574849172) (lf 13577312605488510992432)) (node (node (lf 52229017165847) (lf 100066027552796) (lf 52229017165847) (lf 52229017165847)) (lf 68723570810925) (lf 139103053717661) (lf 8523849851)) (node (node (lf 30239321546759) (lf 139654889193596) (lf 30239321546759) (lf 30239321546759)) (lf 125908377247941) (lf 194620404039779) (lf 3162371))) (node (node (node (lf 112710479126669) (lf 3506497) (lf 112710479126669) (lf 112710479126669)) (lf 16040468655) (lf 53331750395921) (lf 68726792429613)) (node (node (lf 10256777031044682629126) (lf 3482023) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 11437512780695877238806) (lf 8120885333) (lf 1007733)) (node (node (lf 122608365592727) (lf 123156577386536) (lf 122608365592727) (lf 122608365592727)) (lf 1564735) (lf 69825364451359) (lf 14020088513050675347516)) (node (lf 127005338427527) (lf 15503777927) (lf 1062977070778040516) (lf 3211529))))) (node (node (node (node (node (lf 141838207991812) (lf 3457297) (lf 141838207991812) (lf 141838207991812)) (lf 1384489) (lf 1035945575865442438) (lf 1892455)) (node (node (lf 918828892453707908) (lf 3293509) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040452239) (lf 15101206735) (lf 132507057823949)) (node (node (lf 118208171532423) (lf 3539315) (lf 118208171532423) (lf 118208171532423)) (lf 105015777091751) (lf 1794139) (lf 974931)) (node (node (lf 8191210140627843104910) (lf 123157382692916) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 4228309023) (lf 105784551419033653416149022) (lf 141304224653533))) (node (node (node (lf 13221568645) (lf 3195173) (lf 13221568645) (lf 13221568645)) (lf 6789194545579406164104) (lf 1794253) (lf 1071983720075411622)) (node (node (lf 114910844690577) (lf 3490135) (lf 114910844690577) (lf 114910844690577)) (lf 97318524493969) (lf 1728595) (lf 69826572574799)) (node (node (lf 981886983952621714) (lf 3506557) (lf 981886983952621714) (lf 981886983952621714)) (lf 136351858458792) (lf 68725718605909) (lf 8121131109)) (node (node (lf 123156108132496) (lf 131955623329876) (lf 123156108132496) (lf 123156108132496)) (lf 140200551833775) (lf 140202699579551) (lf 141304358985951))) (node (node (node (lf 9597689991) (lf 3309867) (lf 9597689991) (lf 9597689991)) (lf 7315267629) (lf 13758931085) (lf 136904835916005)) (node (node (lf 7748434236364146507923) (lf 3228003) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691405331) (lf 46734814781461) (lf 140203773255855)) (node (node (lf 103914654638229) (lf 1736788) (lf 103914654638229) (lf 103914654638229)) (lf 8389107771) (lf 139103053766869) (lf 7986798679)) (node (node (lf 125905424130181) (lf 138553766936676) (lf 125905424130181) (lf 125905424130181)) (lf 1613893) (lf 141302345490653) (lf 141304358969569))) (node (node (node (lf 9731907717) (lf 3522871) (lf 9731907717) (lf 9731907717)) (lf 7449485359) (lf 14027448463) (lf 136905372803241)) (node (node (lf 954848892909928580) (lf 3309933) (lf 954848892909928580) (lf 954848892909928580)) (lf 101716973625493) (lf 52232641470487) (lf 141303419363565)) (node (node (lf 86441664369572614550798350) (lf 126454307012636) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 139100906021045) (lf 1826911) (lf 8255135803)) (node (lf 10846928735012546469894) (lf 1630279) (lf 57731139018789) (lf 3260675)))) (node (node (node (node (lf 9798992004) (lf 3211543) (lf 9798992004) (lf 9798992004)) (lf 10920688686960707141640) (lf 15637995657) (lf 108203214782563847118798918)) (node (node (lf 96217938927759) (lf 3293511) (lf 96217938927759) (lf 96217938927759)) (lf 26941189333009) (lf 123709085573265) (lf 132507057627309)) (node (node (lf 963857191810515078) (lf 3424633) (lf 963857191810515078) (lf 963857191810515078)) (lf 855785096552530086) (lf 14832853203) (lf 1007667)) (node (node (lf 18144022470673) (lf 117659958689846) (lf 18144022470673) (lf 18144022470673)) (lf 8523341855) (lf 123710025195679) (lf 1153060609606910140))) (node (node (node (lf 13221666949) (lf 3211559) (lf 13221666949) (lf 13221666949)) (lf 8560118009301034123400) (lf 5436448837) (lf 57731273498665)) (node (node (lf 7674638256168252850316) (lf 3277145) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030833321) (lf 5839151123) (lf 69826438094895)) (node (node (lf 51129237069845) (lf 3408255) (lf 51129237069845) (lf 51129237069845)) (lf 94905178124558541550665754) (lf 68725987057749) (lf 8389566549)) (node (node (lf 29139809902597) (lf 123159664394326) (lf 29139809902597) (lf 29139809902597)) (lf 1144019321196298414) (lf 9371954918371161129118) (lf 141304358756543))) (node (node (node (lf 10134610055) (lf 3326257) (lf 10134610055) (lf 10134610055)) (lf 11879686309) (lf 8707854109071898083468) (lf 16175145191)) (node (node (lf 29139004465157) (lf 3457381) (lf 29139004465157) (lf 29139004465157)) (lf 12550856883) (lf 7852433429) (lf 1144045712428351662)) (node (node (lf 8117414157133615939732) (lf 1884262) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094074925) (lf 139103322218709) (lf 1693419988264583272)) (node (node (lf 125906229436549) (lf 138553901154406) (lf 125906229436549) (lf 125906229436549)) (lf 1459221259950268420) (lf 1013431976714698912) (lf 141304224686305))) (node (node (node (lf 15944059559941) (lf 3211583) (lf 15944059559941) (lf 15944059559941)) (lf 4228243471) (lf 16040845519) (lf 1941613)) (node (node (lf 30238650327059) (lf 3244399) (lf 30238650327059) (lf 30238650327059)) (lf 828761849185206420) (lf 122609976533143) (lf 9445818464107210014928)) (node (node (lf 122606352326807) (lf 100066161770526) (lf 122606352326807) (lf 122606352326807)) (lf 139100905971869) (lf 69825498701911) (lf 17114816731)) (node (lf 96218610196615) (lf 1468220762757849094) (lf 107598382910851810972958756) (lf 3350935)))) (node (node (node (node (lf 4630585349) (lf 3277083) (lf 4630585349) (lf 4630585349)) (lf 10920940892388331929608) (lf 1044949476048404616) (lf 131407277777063)) (node (node (lf 927837190414786694) (lf 3244363) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288703017) (lf 14027432081) (lf 139104127393965)) (node (node (lf 10404224882845128286226) (lf 3539321) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855784546461073558) (lf 14967070875) (lf 2056419)) (node (node (lf 2214830097) (lf 131953610063926) (lf 2214830097) (lf 2214830097)) (lf 69823216672815) (lf 140202833862863) (lf 2089087))) (node (node (node (lf 1543577607) (lf 3408169) (lf 1543577607) (lf 1543577607)) (lf 1433773) (lf 7315497029) (lf 66528037642341)) (node (node (lf 1812111379) (lf 3342685) (lf 1812111379) (lf 1812111379)) (lf 1080961229026328744) (lf 14295916691) (lf 132507192058063)) (node (node (lf 51129237020685) (lf 3539327) (lf 51129237020685) (lf 51129237020685)) (lf 12819325083) (lf 68725987057693) (lf 7852433461)) (node (node (lf 55528894275589) (lf 136353804124246) (lf 55528894275589) (lf 55528894275589)) (lf 4228259873) (lf 53332690051153) (lf 1153061709118554302))) (node (node (node (lf 13356032135) (lf 3473717) (lf 13356032135) (lf 13356032135)) (lf 12684992677) (lf 7449747535) (lf 15638257833)) (node (node (lf 99516339626131) (lf 3424615) (lf 99516339626131) (lf 99516339626131)) (lf 29140480991253) (lf 120960574963860) (lf 62129722695729)) (node (node (lf 1302559) (lf 2080894) (lf 1302559) (lf 1302559)) (lf 8389107757) (lf 139103322218653) (lf 16712007864)) (node (node (lf 1368103) (lf 139654083887216) (lf 1368103) (lf 1368103)) (lf 15369674949) (lf 1153045214430625952) (lf 1157564759124345056))) (node (node (node (lf 86321394720901) (lf 3408193) (lf 86321394720901) (lf 86321394720901)) (lf 11879702695) (lf 1712209) (lf 68727060930637)) (node (node (lf 47830836371463) (lf 3408241) (lf 47830836371463) (lf 47830836371463)) (lf 11437260579116744491030) (lf 122060220711062) (lf 9445818464106941382832)) (node (node (lf 122606218076311) (lf 138549069316126) (lf 122606218076311) (lf 122606218076311)) (lf 1135011022429913244) (lf 69825498701855) (lf 2072701)) (node (lf 127004935774343) (lf 13893165191) (lf 130307766132933) (lf 3547567)))) (node (node (node (node (lf 4630814725) (lf 3522845) (lf 4630814725) (lf 4630814725)) (lf 92919941079177) (lf 647245) (lf 1071984270166999238)) (node (node (lf 82208726765350394861289480) (lf 3342673) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 7583703081) (lf 16175079633) (lf 1957999)) (node (node (lf 120407194837147) (lf 3391869) (lf 120407194837147) (lf 120407194837147)) (lf 136901614280873) (lf 1810525) (lf 1859763)) (node (node (lf 123705863954589) (lf 117661971955796) (lf 123705863954589) (lf 123705863954589)) (lf 105015911309471) (lf 122610245099679) (lf 14093884496544902398014))) (node (node (node (lf 4764852231) (lf 3162411) (lf 4764852231) (lf 4764852231)) (lf 1417261) (lf 14832771277) (lf 13282196226605860044900)) (node (node (lf 14161191059) (lf 3408225) (lf 14161191059) (lf 14161191059)) (lf 3691421747) (lf 981902380739747986) (lf 132507191861423)) (node (node (lf 85837127663781805736230924) (lf 1294366) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9224227824150620029082) (lf 105180088500219139439820828) (lf 8121147447)) (node (node (lf 95119098552453) (lf 139653010145376) (lf 95119098552453) (lf 95119098552453)) (lf 175926021685280) (lf 6510321697) (lf 141304359002361))) (node (node (node (lf 92918464454791) (lf 3408183) (lf 92918464454791) (lf 92918464454791)) (lf 15906218125) (lf 7449731087) (lf 16712016101)) (node (node (lf 117108525670533) (lf 3178857) (lf 117108525670533) (lf 117108525670533)) (lf 11363716796102272647188) (lf 1761367) (lf 13577312605488510795824)) (node (node (lf 52231030448159) (lf 116558702215196) (lf 52231030448159) (lf 52231030448159)) (lf 68723570810909) (lf 139103053652125) (lf 8389615707)) (node (lf 56628540153895) (lf 117111747289221) (lf 15504023779) (lf 3187075))) (node (node (node (lf 95118293049477) (lf 3522881) (lf 95118293049477) (lf 95118293049477)) (lf 12819226791) (lf 62128917192721) (lf 13429734148748914294828)) (node (node (lf 100615985488019) (lf 3539313) (lf 100615985488019) (lf 100615985488019)) (lf 11437512784544503480342) (lf 8120967255) (lf 958563)) (node (node (lf 122608365592719) (lf 125355600674856) (lf 122608365592719) (lf 122608365592719)) (lf 4228341815) (lf 69825364418639) (lf 14020088513050675216444)) (node (lf 127005875298439) (lf 127008023109831) (lf 1062977070778040484) (lf 3227913))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x277e0c88387077d 0x27864cf84ff1341 0x278428084fd135d 0x7241b582f293c3) (w 0xb2418849e381ba 0x3740e182f293cb 0x27a63ae879e93cf 0x52a4f5c7450732)) (q (w 0x1e7a4f6c25704b2 0x232a383c7070e1a 0x27be47b88cb9242 0x22924f8c5a309e1) (w 0x1c4417e48a5925a 0x24b442e49f38c26 0x27de2bb89ea93eb 0x54a4fcc921123d))) (q (q (w 0x1e724fdc4470886 0x1c643da49fd8d42 0x554199812693ff 0x1c3c17d4a01829a) (w 0x163c2154a038f3e 0x281e06c800e940b 0x282626a84d7005e 0x165c505c58d0855)) (q (w 0x283e38c84d6941b 0xafc17d4a118f1a 0x1e3250ac0f91427 0x24b44954a178ed2) (w 0x52a50dc91d1433 0x13da50ec11b01ae 0x136250fc59107e6 0x288e0718a2187b2)))) (q (q (q (w 0x1b6c3bd89f911ed 0x289e3df8a16944b 0x242a514c5db0c1d 0x21da515c92b125a) (w 0x246c44a4a2d9242 0x28c63b48790945f 0x22f6495892d1179 0x24063fc89010e29)) (q (w 0x1e42519c7bf0eb1 0x28d63e1876906da 0x1d4251bc3ab0479 0x28ee3298a398f7e) (w 0x1b8251ec91110a9 0x27d44284a3f8c62 0x290e35a87b69483 0xc42522c66b0eb1))) (q (q (w 0x24844504a478752 0x253432f89529143 0x292e0fa86229493 0xfe43114a4d87f2) (w 0x25245268940949f 0x2302528c945129e 0x28b442948c19186 0x295616c83bb14a7)) (q (w 0x24d649a88c10b89 0x253c4a0865714a1 0x295e1fc84f494a3 0x135252cc59509e5) (w 0x1da43c74a5b87a2 0x297e1fd84f694bb 0xe243cf4a618b4e 0x291618f8a4494c7))))) (q (q (q (q (w 0x21d2532c59314bd 0x1f0c5184a67925a 0x29ae39484d294d3 0x21d2536c92d1239) (w 0x28f41704a6f93ea 0x29541dd870110f2 0x29c6332875894ab 0xbe2407c80f01f9)) (q (w 0x1372135c26f04d6 0x217417c426f87a2 0x29d624f85d694e7 0xe7253bc2bf05bd) (w 0x29e638782c10f36 0xb66170870105b1 0x234c170c92d11e9 0x29f6335875694f7))) (q (q (w 0x204a53fc6850f29 0x1fd440e47eb8fd6 0x211c45d88989027 0xc4a540c2350846) (w 0xb341764a8383e6 0x3a543c0db150b 0xfec0074a8981b6 0x2a360de82f29517)) (q (w 0x2122547c3410f21 0x2432424c2350fde 0x135a548c8531242 0x1c442f84a938966) (w 0x2a5e1b78790952b 0xf0a54cc76d0479 0x22f44f54a9b86fa 0x157426b48bd8b8a)))) (q (q (q (w 0x2a7e2ad842a953b 0x10f420d4aa18a92 0x24844294aa38832 0x2a9e3458794954b) (w 0xfec27a4aa98abe 0x2ab606c84dc9557 0x2532557c3d10ab6 0x1892558c9510c6e)) (q (w 0xdbc1764ab383ea 0x2ade1d0823c956b 0xf0c533ca671255 0x2aee52983c49573) (w 0x2532451c8c31145 0x14bc4aa45f38be6 0x2af639084f49187 0x243a55fc66f0f29))) (q (q (w 0x2b0e43c8ac19222 0x2b1e1e18ac58e9e 0x1e7a564c92d11a5 0x1a143774acb8ec6) (w 0x2b3e3908312959b 0x1732568c76b0a39 0xaf41894ad38aa6 0x211e423823495ab)) (q (w 0x24aa56bc54f14d1 0x24ae3ce82e185c2 0x2b6632b81f7045d 0x1b3a56dc557152d) (w 0x110c2154add88d6 0x48428e4adf8a1a 0x234c3074121897a 0xabc37c4ae18ff2)))))) (q (q (q (q (q (w 0x299c4fe4ae38d1a 0x14dc09f4ae58e82 0x2ad61648ab495cf 0x248a574ca6f077d) (w 0x2a845044aeb947a 0x2bb648889229413 0xb64577caeb0efd 0x2a260718a8895e3)) (q (w 0x6c414f8abb05b1 0x2bce29b877e9577 0xde420e802505e1 0xf4426e8559087e) (w 0x12d425b842b001e 0x14443914af58e42 0x3c21582cd15ef 0x136426b83d907a2))) (q (q (w 0x137257aca8915ea 0x156c1374af981be 0x12d457ec42b15f7 0x2c0652982dc95ff) (w 0xa2c581c18d0789 0x2c1e1fc8948960b 0x135a584c51f0efd 0x1dd256fc4d915be)) (q (w 0x1e9e11d85150f4e 0xe1c4ef8a6f05ed 0x2c364fa891c9617 0x24741df85bf0efd) (w 0xbe442e892d10ea 0x2c3e3ae83890e8a 0x1d143bf8b0d05f1 0x2512586c75d0712)))) (q (q (q (w 0x2c4e4a18b118636 0xbe258ac38905f1 0x2c5e3a2838915d2 0x19bc33885ff1299) (w 0x28b6516891e9633 0x248441b4b1b877e 0x18e416d821110a6 0x21e258ec1b1053e)) (q (w 0x251a58fc8391222 0x2c8e5838b2189f6 0x60423485170b55 0x1cc458741818312) (w 0x246441f45ab86a6 0x35411a880b161f 0xb6c0cc829b0036 0xafc58b83bd05ba))) (q (q (w 0x1c8419f4b258712 0xd4449e8a09023a 0x3e449f8b250682 0x1bf427586a901e6) (w 0x229c3cf87070f46 0x1fd442888751262 0x218443287f90fe6 0x15bc3b682f910ba)) (q (w 0xf9c4ab87d70712 0x1d2c02b81d70b66 0x21963688329057e 0x24741df85bf0f05) (w 0xbe442e87f910ea 0x32458083c4914f 0x1374580c2a30336 0x107424b843f1272))))) (q (q (q (q (w 0x24fc2d0842b07a2 0x1cc458c88a7070e 0x1dc44aa87bd06a6 0x13ec0eb88650f7e) (w 0x219615f874b0ea2 0x1f2c4ab85ab12a9 0x8f443289510f8a 0xafc11181f1043a)) (q (w 0x18740eb89450642 0x2c8c3a887570c36 0xb5458383f50c32 0x229e1eb860090cb) (w 0x1bcc49c84970855 0x2824145829d096a 0x14dc2df893d078a 0x248c3be877f0cde))) (q (q (w 0x21543f887f310ee 0x229c4a647f390a6 0x1fca42ac1a90362 0x1f2c4ab89550eba) (w 0x12d421547f38f8a 0x107450484971633 0x6641eb8939127a 0xf144a6805b0336)) (q (w 0x254414f8b1d041e 0x1fc441b88770fe6 0x2c62592c2db10a6 0xf5c2fe87230d22) (w 0x1cd44aa894d0eda 0x111457c4b278e62 0x12dc3c9842b001e 0x1db4504855d096a)))) (q (q (q (w 0xd4c1a88955127a 0x66455d4b298682 0x37c453893d129a 0x254426e80c9005a) (w 0x2cae1e887cb0ab2 0x1d411a8b0f1001 0x4f4146829d052e 0x1fd443b881d078a)) (q (w 0x247c49381110fe2 0x6641bd877f067e 0x1d619481290a6e 0x1d449e855b15f1) (w 0x3c0088b2b12aa 0x10b416a8719096e 0x1fcc16c407587a2 0x1db406487d7027b))) (q (q (w 0x1d439184d90ee2 0x21543a885b307a2 0x1c8a03acb29164e 0x10ac25a87f58ee6) (w 0x2ca4592870f00ea 0x250411e8855164e 0x219418e81fb0606 0x186c30e805703ae)) (q (w 0x186459187570ea2 0x32409e407587ea 0x255426b87d70e62 0x1c8c3b585110ede) (w 0x21543a885b3096a 0xb645778954827b 0x1354064851f0ab2 0x2aec4a8480189b2))))))) (q (q (q (q (q (q (w 0x229c3f98199129a 0x37c01682d9127a 0x83a3f9c8550192 0x1fc413088370516) (w 0x107448f805b004a 0x112421f877f06ee 0x1fcc26e851f0ab6 0x3c595808312aa)) (q (w 0x2c943878801096e 0xf4442a823905aa 0x253434985fc8107 0x20c398873512aa) (w 0xc0c09e842b07a2 0x1d440eb82070402 0x2542041c2370eae 0x125449c84dd1602))) (q (q (w 0xf4420e8497087e 0xb4c05e8ade827b 0x255c3b787230f7a 0x282449e8199162e) (w 0x1cd409e842b096a 0x251445382bf129a 0x250411181f5043a 0xb543ab81d70106)) (q (w 0x1a5c21540838472 0x157438c84b50f26 0xd444aa893d1412 0x1d4041834106a6) (w 0x186c30e861900ae 0xeba03ac3f51646 0xd4c59489550f7e 0x24f425a8a088107)))) (q (q (q (w 0xefc09e81990856 0x253443a87350106 0x87442e88a70ff2 0x1d2c15f82f90446) (w 0xc1c13f89450642 0x75c16a807506fa 0x1d443ab861b00ae 0x2c1c1fa86191646)) (q (w 0x28240708afe80eb 0x80411b823b15ea 0x2c4c4a182f5063e 0x1d5c30d805700ea) (w 0x1d61fa86191646 0x24fa041c18b127d 0x28bc476413d832a 0x876358820f8846))) (q (q (w 0xf0a30dc1a90421 0x1ed23f9c195071e 0x244443048018ed2 0x1e7c17c881d9262) (w 0x217648487e290ab 0x1a6a430c0071086 0x21962fe860104b6 0x20e2504c36d0479)) (q (w 0xd9c50448399222 0x1c42e88969413 0x247c3bf485d8846 0xf8c4324adf8fe2) (w 0x2be615f82da95eb 0xbba57fc70b0bd9 0x1fe45394b018592 0x47c2a5851c8ff3))))) (q (q (q (q (w 0x2c1e3a28b1494e7 0xbe2587c6910bf9 0xafc17c4b238e22 0x2c9e03e80aa964b) (w 0x8f2594c7451649 0xeba1b4c36906e2 0xebe0c48183066e 0x31a3f6c7ef0fd9)) (q (w 0x95c11e47ef859a 0x279417782ed073e 0x35c0074b2b8592 0xb241768b2d81ba) (w 0xd644a18b13127a 0x2cbe17a834106a6 0x1072598c2cf0e45 0x35c5424b3380ce))) (q (q (w 0x2cd60d88210950b 0xb3c11e4b378c72 0x2cee06e8ab49673 0x2ca259ec75d0ef5) (w 0x2c4c4f24b298712 0x1c8a59fc9451286 0x19c44cb4b418ed6 0x2c6c3bf4b439326)) (q (w 0x2d1e52983be968b 0x1a3c2154b4985ba 0x2d2e37b86f108c2 0x2d3637b82550ddd) (w 0x1a7250ac74b1429 0x8025a7c6ef169a 0x8f2110c2770442 0x28b43be4b518ee2)))) (q (q (q (w 0x2d5633c877c96a7 0x1b4c3be4b5786a6 0x1f943f1800696b3 0x1f9608e81848fc7) (w 0x1fd25adc70f05f9 0x212447947f58972 0x2d7e21b877a96bb 0x2d860fd8b390621)) (q (w 0x1c8a5b1c2c905d5 0x8f45b082cf0672 0x1fdc41e4b6183f6 0x219e3fb8866907b) (w 0x1fdc42d4b6585f2 0x2186430823490b7 0x2d8a5b3c66f0ef5 0xc6c5804b698396))) (q (q (w 0x210e421823496d7 0x108a5b6c70b0bd5 0xd9411e4897912e 0x28b43c14b6f86d6) (w 0x23ee47e88fa96e3 0x2dce3df87c513a9 0x14725bac71b05e1 0x2dde3b785a1023e)) (q (w 0x23fa59bc29f166d 0x1fde43f86e30fee 0xbb25bcc02d05d9 0xc6c5b14b7b84ae) (w 0x2dfe18d89e496fb 0x1e7a5c0c6930bfd 0x2c5658a8b838e1e 0x1f763ef87dd000d)))))) (q (q (q (q (q (w 0x20ea3efc8770789 0xd643bf483b91fa 0x1d2c1c382fe970b 0x2e263b487b6970f) (w 0xbde17f870905ed 0x9c4358838316b9 0xbf217fc79b0f3e 0x147c26b4b8b857e)) (q (w 0xf8c3004b8d8192 0xe243808b44971f 0x1df25c8c75d162e 0x2c925c9c73106a6) (w 0x1ec0574ae995d2 0x2e5e387877e972b 0x214c48f8b9985ba 0x246440a47f18fe2))) (q (q (w 0x214e15e8310902b 0x137248fc2b1015d 0xb443914b9b87c6 0x46c0634b9d896e) (w 0x12dc1688b9f81b2 0x2e8e1d187bc9743 0x2e625d2c70f05b9 0x2166398892710b2)) (q (w 0x53a493c92d1069 0x2ec0c14ba7823e 0x2ea61c38b248307 0x1e7a5a3cb4705b5) (w 0x19c43bd4bab871e 0x2ebe25984f2975b 0xcee19e833b0e45 0x28be2118a2f1171)))) (q (q (q (w 0x2e8a1bac33306e9 0xa0404b4ba38ee2 0x2ec614e83c4812f 0xdea5d9c25706f1) (w 0x1b721bbc3770472 0x298a1bdc79b05c2 0x2ed63a1856f0eba 0xbda5dbca4105b9)) (q (w 0x1d425dcc3c314de 0xc6c3a946198c32 0x2ef62ca85ce9777 0x8425dfc3c709b9) (w 0x9420e4bc1907a 0x2f1619087569787 0x252a5e3c4b309b1 0x18644ab87c700ea))) (q (q (w 0x2f2625d87228c33 0x2eaa5e5c7050bd5 0x1c442f64bab8b06 0x1b725e7c2df179b) (w 0x93c175492b9256 0x2f4612a878f0e36 0x10525e9c6a10f35 0x4545404bd58942)) (q (w 0xb8437041138226 0x2f5e488893085c3 0xec25ecc7d10ea5 0x188a5edc2370472) (w 0x2f7e3238bdd8bbe 0x2f860058009021d 0x8f25f1c07b02a9 0x2bb44664be58d86))))) (q (q (q (q (w 0x13c25f4c77d17cf 0x2de45be4beb8b22 0x162c2784b798592 0x12ec27a4bed8972) (w 0x3a5f8c10317df 0x166c3dc4bf38206 0x1df453688d297eb 0x1cb42ed86710c22)) (q (w 0x15402b831294db 0x2fe62b285cc97ef 0x2a025fdc46b0d99 0x183a5fec6ab0d5a) (w 0x18825ffc6dd14f6 0x194c3ab4c018bbe 0x1b7448888f89807 0x9fc1014c0591ae))) (q (q (w 0x301e3908acf0622 0x29b2602cc050c21 0x3012536c75d0d42 0x30262ed86a10ce2) (w 0x13aa4f5c58313d5 0x27bc36e4c0b8e26 0x303e385860e981b 0x154c608c4930bad)) (q (w 0x233648888cc9827 0x235a60ac66f0f1d 0xba43014bd797ae 0x236647e88d885d3) (w 0x305e24685910ba9 0x174260cc5550bad 0x234a60dc58b0a8a 0x19c43be48d3924e)))) (q (q (q (w 0x233e47e88ce924f 0x1d5a60ec51f09b9 0xcc45d94c1f8c8e 0xc3a5d9c2ef05da) (w 0x2bb44874c2183f6 0x2bb608e833e921f 0xbca611c3c70829 0x106a612c023004a)) (q (w 0x1ca44d54c2780da 0x14c1004c298e4a 0x30b613f830d1857 0x2692617c6850f1d) (w 0x188a618c9a70d42 0x1c5c3db4c33809a 0xbaa61bc627186b 0x1fb40034c398e3e))) (q (q (w 0x4fc03881128fdb 0x13da038c18f0276 0x18ec4e14c3b8b26 0x7fc1894c3d8c7a) (w 0x31060478188987f 0x2eaa621c08d0161 0xcc41d84c458e86 0x2ade1d38ab6988f)) (q (w 0xde2624c53b0efd 0x73c1774c4b8476 0x313e23b85d4989b 0x1edc628c283061d) (w 0xc4a629c769074e 0x315616489e504fe 0x1a841e08a670f45 0x1db462a823c98af)))))))) (q (q (q (q (q (q (q (w 0x316e2ed861098b3 0x311e4f28c55188d 0xbba62ec3fd0835 0x164c2794b7b96f6) (w 0x318614f8c5698bf 0x318e0eb837d0629 0x24ea632c6a10db9 0x2d4a49dc29f053a)) (q (w 0x21fa633c72d0ce2 0x24dc1e0887f9102 0x31ae2ed861298d3 0x31b6337875b0f25) (w 0xbb462a8b2b188d 0x1d743bf4b2b8592 0x31c6048847498df 0x314e1648c531411))) (q (q (w 0x31ce24f864f0835 0x31d602580510151 0x39a63bc75b0e45 0xc3a073c00d0012) (w 0x244446b4c7980a6 0x31ee2a784d691af 0x31f634383d30bf9 0x189a63fc5df0c3d)) (q (w 0x2dc41e04c818d3e 0x31a45d543c18ce2 0x31a63a1838f0eba 0x1e32411c8811045) (w 0x1d743ce4c838bee 0x321e1fe8c72990b 0x25725d5c75d1755 0x2d42644c99b06b2)))) (q (q (q (w 0x322e3dd87b90d7a 0x32364e7835912cd 0x1d6c17d837d0f71 0xe3c55c4c8f8e1e) (w 0x28dc6454c919756 0x1ee2649c6b51746 0x32565a8823d0746 0x325e014825903a5)) (q (w 0x29c204bc051012d 0x1cac53b4a718fa2 0x29860838a6094ef 0x2de256cc06315b1) (w 0x1d044fe4b798636 0x326e39c879e9933 0x2e1a531c74514c5 0x1d0c5d54b8781f2))) (q (q (w 0x2f461b68bd09757 0x29b2604c62b1811 0x1d1442a4a6d8c56 0xf0639683c090ab) (w 0x315a630c74118c1 0x1d0c6484c578e82 0x323e3818c8e9923 0x1a53cc2bf14f1)) (q (w 0x1f8400347e98fd2 0x1e3f380068fc3 0x8d23f3c83f0469 0x211411a483f9082) (w 0x9d64258274846b 0xcba420c869065d 0x224c211432f90d6 0x212e44a8422908b))))) (q (q (q (q (w 0x108a434c8990845 0x22c428544239136 0x177646385dc8a17 0x1c52435c9030e29) (w 0x241c38a4893920a 0x208649688208e2b 0x142a420c9211081 0x2484435450b9242)) (q (w 0x201e47e880690d7 0x224a13ac8fd04e9 0x220440f48939222 0x20264408808903f) (w 0x23aa197c881065d 0x24643f348819232 0x211648c88448fcf 0x1f82413c91b104d))) (q (q (w 0x246c41f47e19236 0x212e48d884a907f 0x20a23ffc9090ffd 0x242441848299212) (w 0x221648488849063 0x22b2446c9091119 0x24242ee48959212 0x20ae478882a8bbb)) (q (w 0x1a44cc8f111c1 0x23c411a400791e2 0x201645d8804846b 0x2062406c8bb1019) (w 0x22ec44348199176 0x223e45d888e910f 0x1fa244dc8bb1169 0x22ec43447e99176)))) (q (q (q (w 0x206e439881a90d3 0x3022427c873109d 0x1d0453648738e82 0x22c639a8b1c915b) (w 0x2f3a45ac70914f1 0x1aec21548bb8362 0x19bc30148c793fe 0x136428f871d0f06)) (q (w 0x2b141e248e189ba 0xeee53783ba91d7 0xb6a478c1b10be9 0x10aa47ec1b1152a) (w 0x12d434588c70b2e 0x231e2a784d71422 0x3a481c38f158d 0x241e25b890587b2))) (q (q (w 0x24262a784d709ba 0x24461a8835312d5 0x246616182c110c1 0x246e16c82dd035e) (w 0x127c32d83d70839 0x2dec01281d29243 0x232c47e492d85de 0x107247ec735154a)) (q (w 0x29b632d849f07b6 0x14ec1e287f110ed 0x29e6068873706a2 0x216c4668bcd05b5) (w 0x19c43be89291246 0x2a5639881b10c72 0x2c761c380f905f5 0xbea493c72d124d)))))) (q (q (q (q (q (w 0xe644f5893710ce 0x27ae39e80f9057e 0x1a645e6c25d0f21 0x30262228719179f) (w 0x153c50884d709ba 0x2dec1bc82ec993b 0xb721bcc71b0ee2 0x2a4615f874f1522)) (q (w 0xefa64fcab70621 0xd444754ca19586 0x3286650874e9947 0x1c9c4d14ca5871e) (w 0x10dc5404ca78e52 0x17b42f882471953 0x1ee414283ac9957 0x21a2656c7691002))) (q (q (w 0x2b1a2bdc5810af6 0x2b144ef4ac78546 0x32be0e182ee958b 0x32c64c98637132d) (w 0x256e1a9835912b5 0x271a5e7cbcf0f19 0x1732659c7250e4e 0x32de2cb8cb5891a)) (q (w 0x2626393872b1311 0x1da426a8445179d 0x285265cc54f142e 0x2ede1c382bf176e) (w 0x1c2c42b88cf0bd9 0x1cd431c8a9505b6 0x136a65dc6710362 0x1c3c65d4cbd878e)))) (q (q (q (w 0x31d41894a95952a 0x1e7265fc10b1977 0x1d945314cc18d3e 0x331601682ea9987) (w 0x6cc663c8830799 0x11e42f685eb108a 0x1c2c3af852f0a66 0x23ec49387830dc6)) (q (w 0x21dc43d88cb13f2 0x19c43968639078a 0x325c0aa4cc9853e 0x1c2c3bd4ccb85e6) (w 0x1cb446589f90bda 0x12b4255885c999b 0x334612d8698999f 0x1e543c882551531))) (q (q (w 0x76c0f088609533 0x33563b487b899a7 0xbb4016825b03a5 0x1e543c8871b05d6) (w 0x336602d80b299af 0x176c35081df0c21 0x33762b58aca99b7 0x337e23c847b0845)) (q (w 0x316a670c71909e9 0xb2c5764ce383be 0x339614f83c495db 0x1dac2cf84b914e5) (w 0x12ec08080c694e7 0x339e06b811b059a 0x33a643488e70d05 0x244a675c2c705f5))))) (q (q (q (q (w 0x18e44e24ced9076 0x112434c4cef8c7a 0x33ce2ce842a99e3 0x21b267ac76d0f21) (w 0x74a1b1c363046a 0x111c043486d849e 0x33e62d384f099ef 0x176c67dc1df0c25)) (q (w 0xe642bb87a299fb 0x34061fb841499ff 0x135a66dc74519b5 0x34162ae8d0381c2) (w 0x27c2683c4490f21 0x156452d4d0987e6 0x343607184d69a17 0x1694687c59f0855))) (q (q (w 0xfcc2d284f09a23 0x345638782f89a27 0x2ca68bc1dd05f9 0x310a68cc07700ce) (w 0x1a843074c4380c2 0x1ec0544d1b8bb6 0xe543cf4d1d811a 0x297e0838a5e9a3f)) (q (w 0x17aa501ca191405 0x1d744934d218ce2 0x2aae0838aaa9a47 0xd34692c7610efd) (w 0x404083800e9a4f 0x34ae0858bf29a53 0x1e72696c4b31a05 0xc92697c26504ce)))) (q (q (q (w 0x34c617982f10592 0x34ce42288e50d01 0x9941318d151a5d 0x34de1fc84f09a6b) (w 0x2222340c2470d01 0x34e600e83cd0fda 0x335269dc7c11001 0x1c443094d3d8752)) (q (w 0x350613282f89a7f 0x184a6a1c3471a49 0x98c62d40438086 0x233c4894d4584ce) (w 0x10e02080429a8f 0xbe26a4c42f0799 0x1ad437b4d4b86fa 0x353e2ed85ea9a9b))) (q (q (w 0x354621a843b0be9 0x354e178871b0f21 0x326a6aac84911d1 0x1bca6abc3830eca) (w 0xfe430f4d598946 0x357635a864f1ab7 0x1e32635c73b18d5 0xe0c1df4d5f8cde)) (q (w 0x358e5b6877c9ac3 0xefa6b2c031001d 0x8526b3c3470702 0x1cec62d4d698036) (w 0x33b667682189ad7 0x1e7a6b6c6b50c49 0x42418b4d6f86fa 0xf9c2b384f69ae3))))))) (q (q (q (q (q (q (w 0x27a6bac0ed1ae7 0x15cc3cf408b8116 0x35de1c583c2813f 0x158a6bcc7650f39) (w 0x20026bdc4d90886 0x23644894d7d8d76 0xdb43468a5c9aff 0x24424880ae9b03)) (q (w 0x1adc1ff84749b07 0x36162d280910922 0x361e43488e70cfd 0x13e2479c8f30d61) (w 0x35826c4c7bd185a 0x7ec3104d61868e 0x2640564d8b8d72 0x1e843a086b0815b))) (q (q (w 0x21c41ce4d8d8f3e 0x13e438e861e873b 0x21c632783f90d6a 0x2c7e1e18b1f042d) (w 0x30b46c7c7170f79 0x1ad46b688710c3e 0x219c17b487187f2 0x364e1fd84f09b23)) (q (w 0x36561fd810b09e9 0x1f046c08ab70f71 0x21fc1df4d978ed2 0xe0c3b28d8c9b33) (w 0x23b64258a8111da 0x1e826c6c879077d 0x299c3d0c7a30e06 0x1e4a6cdc3c30f47)))) (q (q (q (w 0x2f5c3d04d9d8eda 0x280e4fa8a029b3f 0x1e7a6d0c74919c5 0x193c4384da39432) (w 0x36965f385ea90e3 0x1cb433d842f0ef6 0x338c22d86129b4f 0x77c3a485db0c5e)) (q (w 0x36a62598d3699c7 0x13da6d5c69f0f35 0x36be0768dad87ce 0x193c6d8c3f90835) (w 0x2c6e58d8c6e9b67 0xa1464a4db58712 0x36066c08cd51002 0xc6c5b18b7903a5))) (q (q (w 0x13c402a810c96f3 0x2f6c5bc4db789e6 0x18825bccb7f188e 0x1f1435a87b50e2e) (w 0x1c5c30f4c478c9a 0x1ad403a8db98f6a 0x311e3e2864d188e 0x322a6ddc86711b9)) (q (w 0xd645a24dbd8756 0x2d4c1df4b458a6e 0x15cc2b5886896a7 0x15cc2b588969b7f) (w 0x17be37f85ee9b83 0x370e35b83f50c49 0x1e723fcc7f91069 0x169c4b84dc58e8a))))) (q (q (q (q (w 0x286458a4dc7935a 0x37263e28750962b 0x1e826e5c9370f41 0x4245234dcd8d3e) (w 0x37463df8a5c9b9f 0x33526e9c1d7163d 0x1c6c1774dd58f7e 0x13e438e86229baf)) (q (w 0x376e071800e9bb3 0x33ea6eec3f30855 0x325c0a54cfb8e92 0x27d417d4ddf85e2) (w 0x1d145014de190ea 0x378e2598a229407 0x379624b83d50839 0xf126f3c75f0ef5))) (q (q (w 0x2dc61ab867916e2 0x13d428b83d11bb9 0x40406384d9175e 0x37a625982cd01b6) (w 0x106a6f5c0610835 0xf9420c4ded8916 0x4040074def9546 0x37a46f1800e9be3)) (q (w 0x280e1c48a029bd3 0x188c30f82830401 0x37960338de49be7 0x37d620d80270825) (w 0xf0a6fbc3e50825 0x37e61c48a0310ea 0x13626fdc1df1771 0x33141764dfd81b6)))) (q (q (q (w 0x37fe14286ca998b 0x3742700ccd51002 0x12420a4e039a0e 0x381e07682f69c0b) (w 0x2b963ae8ae50785 0x1dd260ac3411829 0x42c27b4e098a22 0x12ec0074e0b87f6)) (q (w 0x383e3ae879a9c1b 0x37a26e7c2c91b9d 0x2d3a6f4c4b31556 0x156450b4e118d76) (w 0x23c0574e138d16 0xe946104e158556 0x3845b782ec9c2f 0x15dc1c78d9a9c33))) (q (q (w 0x38761f3841a9c37 0x35da70fc4650d99 0x35141e14d778526 0x388e02283ee9c43) (w 0x1d241c281e305f1 0x389e0f282fc9c4b 0x38a60588021015d 0x13c2715c1ed061d)) (q (w 0x18643104e2d8b3a 0x38c63cb861f1c5f 0x1dd2719c0c1024d 0x74a3d4c7a90672) (w 0x3ec0f44e3587ae 0x2c401080869c6f 0x11f42e24021815e 0x38e624385d4810f)))))) (q (q (q (q (q (w 0x21ac4974e3b8b32 0x1a843ae837a9c7b 0x1f343aa437b8e82 0x39063e387549c7f) (w 0x11c6238804f0131 0x24aa721c469080d 0x2fc2495c6710eba 0x1f3c3c64e4587f2)) (q (w 0x39262a784dc9c8f 0x2f3a725c6850f19 0x12c6194e4d8bee 0x393e0128b8e9867) (w 0x1e0a640cc810f41 0x1cd41a986711b4a 0x39462598d949b4b 0x260a729c66f0bd5))) (q (q (w 0x24ba72ac97f0c6e 0x80a72bc75d15be 0x187602b82830c3a 0x1e8272cc65f0ead) (w 0xe3c2bb8e5b8d42 0xc42fd81d29cbb 0x2f9e5f387828bf7 0x188271ac3d91c69)) (q (w 0x17fa03ac61f00ea 0x177c2fe4e5f8bbe 0x9dc0544e618c8e 0x1d0c4f44e63811e) (w 0x31461428c509ccb 0x1372733c4b309e9 0x7fc5ef4e359c6a 0xb2463c8b7e9cd3)))) (q (q (q (w 0x39ae029820298f3 0x1d2736c1d70629 0x2f4a737c6470bbe 0x1cb46904bd38e82) (w 0x10942b04d218bb6 0x39ce1fc84129ce3 0x2d4273ac4b309a9 0x2adc3dd87b918a2)) (q (w 0x39e61eb84d49cef 0x80a73dce3505dd 0x153c3ca4e7d84ee 0x3a0624f86f89cff) (w 0x2da2741cbd70f39 0x3746264b6986d6 0x3a1e0858e669d0b 0x42c27b859516f1))) (q (q (w 0x17b25bcc2c917ee 0x532744c5db0c56 0x1752745c16f02ee 0x177c3914e8d893e) (w 0x3a461ec84d49d1f 0x592749c3531529 0x15dc49b88230732 0x2d643ce4e9593ee)) (q (w 0x3a5e24f85cc96b3 0x3a6606f83d909b9 0x351e3a78d470bd5 0x3a6e0d184a10b9d) (w 0x1f3c74ec4a50ba5 0x3a861fa861e9d3f 0x1ad43da4ea38d82 0x3a9e0408a009d4b))))) (q (q (q (q (w 0x3aa635d85970f75 0x1362755c35918dd 0x34416e4ead87ae 0x3ac6486874e9d5f) (w 0x1eea759c25b03a1 0xfe420c4eb58b36 0x3ae62ae87929d6f 0x1a2c6fbcdf51bed)) (q (w 0x2b6a75dce81093e 0x177c4534ebd8ed2 0x2f065e088d09d7f 0x2fd2760c3f90c49) (w 0x3b0e3e687690756 0x2342762c7cd15b5 0xfcc27a4ec790b6 0x3b2e3328dc89d93))) (q (q (w 0x1362766c6530ea1 0x135a767c4d70886 0xffc4f84d7b9af6 0x37866f083be9da3) (w 0x2a8a769c29d0785 0x183a76ac3f90ca6 0xcdc3dc4ed78d3e 0x1d74531433d867a)) (q (w 0x3b6e32f87509db3 0x1d4276ecbd70c1d 0x21fc4684edf8c9a 0x3b8e32387509dc3) (w 0x1802627c18d189d 0x3b9e0e78ee587b6 0x1752774c7c70ea1 0x111434c4eeb8342)))) (q (q (q (w 0x41c20084f69ddb 0xe1c0ca83c28803 0x3bc62598d929ddf 0x13dc23184b90855) (w 0x14c20d8aa309ea 0x1f443a84ef38096 0x3bde34285fe9deb 0x13d2779cef30c45)) (q (w 0x67c2e84ef980a6 0xafc1c482fa9df7 0x3bfe38b8e309dfb 0x3c0623b85670b99) (w 0x284472485f70ea1 0x1ed46ff87b89e07 0x23744338b069bff 0xafc39882dc9e0b))) (q (q (w 0x6a406488e09e0f 0xb72784c2db05ba 0x12cc6854f0b86a2 0x3c3e244841c9e1b) (w 0x3c4628c851309ad 0x35fe3a78d7f0c1d 0xb72789c59514bd 0x124c2e74f15857e)) (q (w 0x3c661eb84dc9e2f 0x1d3a78dc4b31cf1 0x164c2e64f1d9216 0x3c8625b84d69e3f) (w 0x1bd2791c4b314ad 0x97c34d4f2584f2 0x3ca625b8eac9e4f 0x173a795c5df0c01))))))))) (q (q (q (q (q (q (q (q (w 0x162c5684f2d8b32 0x3cbe1c483bc95a3 0x3cc62c6876f0a39 0x3cce23184650f75) (w 0x1e3279ac3f309e1 0x195c7604f378e32 0x3cee03e81509e73 0x173a5aac35716a9)) (q (w 0x3baa79ec555033e 0x199477a4eeb8b36 0x3d0632a87569e7f 0x1e0a7a1c29f0dc1) (w 0x219c6e54f4586a6 0xfe47798df29b97 0x3d1e2ef8ef38ca6 0x30ba53fc36f14fd))) (q (q (w 0x1bda7a4c76906de 0x1f046c04f4b8912 0x196c1eb84129b03 0x1bc27a6c3f30912) (w 0xfd420d4f4f8d7e 0x3d4e0cc83be9ea3 0x8b27aac4630829 0xdf418b4f5783ee)) (q (w 0x3d6e25c84f29eb3 0x17f27aec71d0bf9 0x3ace38e86011d66 0x8b27afc49f0839) (w 0x63454d4f6183ea 0x1a143e0878c9537 0x1efc3aa4f638ed2 0x3d9e2a784d49ecb)))) (q (q (q (w 0x3da62a787c3142d 0x16ba7b5c1f50625 0x159c2e74f6d884e 0x3dc61ac88ea9edf) (w 0xc5a6bec5971af9 0xc641764f738752 0xc640e28b009eeb 0x3de61a983be9eef)) (q (w 0x104c6fa844507c9 0x10942468e109ef7 0xe8c5764e118f92 0x2bb611e8b5116de) (w 0x38327bec2b10556 0x3dfe27b84f3080a 0x3e062aa807d0299 0x101a7c1c27d0d99))) (q (q (w 0x104c20e846b009a 0x10ec28484229f0b 0xe4c1cb8a809f0f 0x3e2e01881d09f13) (w 0x183c309826d03cd 0x3e3e2ef8a4a9f1b 0x3672638c48b18e1 0x1fb26cec23d06d2)) (q (w 0x60a7c8c0cd01a6 0x12e456841838172 0x124c2154ad18a86 0x1e4a7cac4871f27) (w 0xba638e871905d2 0x8f27cbcab71711 0x1e443c6825d0662 0x3e6e01182269f33))))) (q (q (q (q (w 0x38b248cc91905b9 0xd7c5794e2d8972 0x192c7c74af38eba 0x3e762a68a5a9f1f) (w 0x345c0dd4f9f8e3a 0x210c3f4882901f6 0x92c3c14fa1908e 0xa1c23986ca9f47)) (q (w 0xd747d182da9f4b 0xfc27d1c9f9154a 0x1bf45314fa788a6 0x3eae18d87549f53) (w 0x32ba7d6c6710bd9 0x42c5414faf81c6 0xd640c88ca09507 0x3ece0c883be9f63))) (q (q (w 0x3ab2600c1fb1801 0x27d478e4fb58966 0x3ee639082ee9f6f 0xc927ddc1cb1701) (w 0x1ad45c44fbd840e 0x3f062ef8d5a9f7f 0x3d026cfcd9f0c21 0x1c6427c4fc3863e)) (q (w 0x19943eb4fc58f7a 0x2f4a7e3c7550eae 0x15bc3cd4fc98ace 0xd645854fcb8eba) (w 0x3f361eb84da9617 0x188a7a5c6bb1e95 0x1d3a7e7c1f707fa 0x110420e4fd18c7a)))) (q (q (q (w 0x3f5622085fc9fa7 0x1d5a7ebc6b51c61 0xd0455f4fd9863a 0x113412f8698957f) (w 0x3f6e3e6875084bf 0x2efa7eec71909b5 0x216c46e4fdf8192 0x3f8e2ae87909fc3)) (q (w 0xefa7f2c4630bad 0x19347eb4fe7871e 0x3a0458285d69faf 0x3fa63328750960b) (w 0x3d4a526c5df1499 0x126437c4feb86a2 0x164c2784fed8d16 0x3cd62c88f349fdf))) (q (q (w 0x11c27f8cbd717a5 0x1134793417b82f6 0x11c618d8c78889b 0x32da63cc7c11f7d) (w 0x18b46354cb78f92 0x35ae3168d6a98d7 0x3e02793c7c11e91 0x192c5264f498346)) (q (w 0x33fe3a28cfe949b 0x346a66dc63319b5 0x1d2c58e4d1b8c56 0x23c639a88f0963b) (w 0x380a1bcc76906f1 0x64c6bb4e038ed2 0x2bce3988af29aef 0x2a42463c7c9118d)))))) (q (q (q (q (q (w 0x1f0c65c4a918e7e 0x2d160cc8b449973 0x34d26d3c4311b4d 0x65470d4d358e8a) (w 0x328e3958ca29c37 0x2b12652c7391949 0x1cd445d4ac58e7e 0x240e39c89029177)) (q (w 0x2dc26b1c72d1ac5 0x2dec73d4b718536 0x3aee3e78eba9cf7 0xae615c82370575) (w 0x3a6074800b01d5 0x346a075c62f1b41 0x1efc70142bb8e82 0x36863a18fca9a37))) (q (q (w 0x2de2548c72b1521 0x18ec4e04b798636 0x2e45f74e038c6a 0x110c223815097df) (w 0x367e3a08d9e888f 0x3e06290852d0845 0x176c0d887350be1 0x29fe2ab8a7e9f7f)) (q (w 0x15740708a0f152d 0x97e12f81549f97 0xcac05a804310c1 0x84416f82db04ca) (w 0x20f442d8b2505fa 0x77c3a482bf10ce 0x84412182da90c3 0xafc41e885b10c2)))) (q (q (q (w 0x1fe4108486183be 0x1d243178d4504e2 0x1fa23fcc0eb03be 0xbf400e8043016a) (w 0x232c4fa82df0be2 0x1cd441b8835154a 0x6c43a485db057e 0xb7a6a2c1df0c5e)) (q (w 0xafc42d88610026 0x1d7c256871490c3 0x1b4c34087e9079a 0x17b46558017086e) (w 0xec43088d10be2 0x23946a282150422 0x1cd442387e7110e 0x77c317861319c6))) (q (q (w 0xafc3fc85db0e92 0x1c52256c0eb0362 0x1c52258c7670962 0x22143b083cd199e) (w 0x1a0621b88971a66 0x1c543ee84ab198d 0x12b434087670962 0x17b421b86d3048e)) (q (w 0x1cd443088d10be2 0xec10880eb19c6 0x77c3178613042a 0xb7a258c5db0e92) (w 0x1f0c4004681836e 0x1fe63e48e9c8ecf 0x554005819f024d 0x239664b81d302a6))))) (q (q (q (q (w 0x32ae3b5854b152d 0x175a667c5e10e45 0x3b1c2f84ce38942 0x1842699c73505be) (w 0x99c1328b239646 0x1cf43a389cc9a8b 0x3fce3b487229d3b 0x3fd6346836d0f29)) (q (w 0x162642588b90b11 0x135a45cc6730bd5 0x12e427c4ff79512 0x3cc16382fc9ff3) (w 0x3ff63d287229ff7 0x3ffe39e873f131d 0x3ffc4cc874b136d 0x400e57f8926a003))) (q (q (w 0x189a5f3cbe71d11 0xafc2d54be597ca 0x3f967f285d08b57 0x1e4a802c7bf1001) (w 0x164c27c50078aae 0x12642aa85d289f3 0x402e46588baa013 0x3f27bac2c91ee9)) (q (w 0x403617d82f90082 0x403e029805709ed 0x4046024804d09ed 0x3dfa515ca2b0e9d) (w 0x404e00585950202 0x2a02170c2e10f41 0x17c42f684370cea 0x405e1fc8beca02b)))) (q (q (q (w 0x40663b185790f35 0x406e2bc857f1501 0x4076494887f0779 0x126c80fc48f0855) (w 0x34f63e18d3ca043 0x1934811c7cb0ea1 0x2e0e3848b82a04b 0x1bf45c181951691)) (q (w 0x409e1c785770f3e 0x40a63f4883303d1 0x2d407a826d0c12 0x27d42bb8a031652) (w 0x253c1ff8bf08c13 0x151c316800f0856 0x136426b894d07b2 0x12cc6858d951d5a))) (q (q (w 0x14044a28949128e 0x13fc30489552057 0x27a43d089530e9e 0x3242bb879f0dfa) (w 0x2b0443a801b040e 0xe3c81383bf10f2 0xf40b34609832a 0x3e4408c902d82ca)) (q (w 0x182451e82daa05f 0x15dc5c1879f0dfa 0xe3c0ca8d8d071e 0x11a428685ae8c13) (w 0x3afc4d94a3d89ea 0x3f044d14d8d9362 0x14042d989a513c2 0x40ac75689c69d7f))))))) (q (q (q (q (q (q (w 0x2c9475f8d8d0966 0x13fc31486350416 0x82e0d881a90e9e 0x254a6c6c6491f81) (w 0x1e8434f89410416 0x15dc3cf86fd13d2 0x21d44fa80c9071e 0x2a9416d88791582)) (q (w 0x65430483bf10ee 0x15dc3cf86fd1706 0x3f62105d027071e 0x197c81146098cd6) (w 0x254275fc97f1306 0x3afc3358fc1a046 0x190c44c88ae9d7f 0x225444b502b8a06))) (q (q (w 0x592818c47b0a06 0x202a05bc0b5016e 0x205606a8119102a 0x3afe0da81ab1d7d) (w 0x337442287e708f6 0x117c139879f0eca 0xe3c3d0819502d2 0x1d3428150338aee)) (q (w 0x225c23e8088a06b 0x13ac01f87e31006 0x171481988a9206a 0x9cc22f8815025e) (w 0x6c383816502d2 0x25540ca80b7114a 0x1d943d08cdd1042 0xe3c2bb89e90f3e)))) (q (q (q (w 0x6ac3218f8c8113 0x23bc42186b1036a 0x6ec31f821682cb 0x190e46f88250c7f) (w 0x19060d886410bd5 0x1ab4133826d0c86 0x11f402e81650466 0x352466f88970866)) (q (w 0x237c44187fb08ae 0x225c22f816682cb 0x5942e28535025e 0x1f8c3f487ed1066) (w 0x2e0c58e84e501ee 0x1c2c37e8cdd0f42 0x202c06a879f0eca 0xe3c2bb8195016e))) (q (q (w 0x1d3445485030036 0x99c320863e82cb 0x10a22fc2330d5a 0x1ac40da81ab2056) (w 0x209c44c845f1086 0x140c45588af112a 0x40c44228433085e 0x205409785c508ae)) (q (w 0x10401b803d02ce 0x59444087dd01ee 0x1d3438586fd0112 0x65405b8ac90036) (w 0x1e8466e882113ea 0xe3c2bb879f0eca 0x117c01b8168807b 0x226411a826d04e6))))) (q (q (q (q (w 0x40b408c88171056 0x9b402e845e8113 0x210c41688e30ffa 0x2243f187e90fc2) (w 0x11ec219847d1d7e 0x40ba044c74d0aee 0x115c04484231036 0x132c26680d10b8a)) (q (w 0x1c2c37e8955007a 0x33743cf87650036 0x208405b87a113d2 0x23041c78577032a) (w 0x21e443e88cb1072 0x6541df887510ee 0x2d1c1059027071e 0x1e7c37e8b83032a))) (q (q (w 0x3f6201ec38f0aee 0x6c45a340898caa 0x192c31040b7930a 0x3ce208cc5df03ea) (w 0x271405b812f83ea 0x26dc4e689991b1a 0x19547ec8944816f 0x1d1405b894f02cb)) (q (w 0x1bec3a187410e72 0x2e0c3d0869f007a 0x59e1c781950aee 0x5a64d881b112f5) (w 0x1c743ab830b14ad 0x194c1fc80750c4a 0x25e40d889928417 0x253c73781690416)))) (q (q (q (w 0x1d1405b8167168e 0x1bec3a187410e72 0x1e845c1869f007a 0xf60ca8577071e) (w 0x24da05bc06b1271 0xe3c01e81679b32 0x49c0a9403d832a 0x54e005802d0052)) (q (w 0x5a612d824f0de5 0x176c350862b1b3d 0x117e3ee87fa8417 0x6ec23ec7e91059) (w 0x210c41881e68a07 0x18fe2b787a083cf 0x190634584950ddd 0x190e2af854b0855))) (q (q (w 0x2b2417e87110c21 0x13ca383c8670df7 0xb7a3fec4bb0206 0x10fc20a48038362) (w 0x3b3c7488023102b 0x1a4007481787a2 0x206e32b8ad9045e 0x2742410c71b0f19)) (q (w 0x14fa413c7390e76 0x140a415c8451166 0x140e16d82dd0036 0x1a9c3cd84550db5) (w 0x244c47d890b1432 0x8dc11d83729103 0x226618c8b629107 0x22a62b68569112d)))))) (q (q (q (q (q (w 0x2ce2358c2670d61 0xc7418a831103da 0x14ec0688b989157 0x1ef2457c9f9154a) (w 0x29bc4ef48b3956e 0x3aba46fc38705f6 0x1052471c73706a2 0x23be1ec84dd0046)) (q (w 0x18824bcc3191f5d 0x77c59249858c8a 0x27f63ae89fc9673 0x1e744f4857d17f9) (w 0x35266d686149733 0x85a6ccc6791501 0x9342564dad83be 0xafc59c82db0726))) (q (q (w 0x2b244fa8aa50e82 0x20dc46585ed106a 0x3abe31785db0362 0x39ae1878e6b0621) (w 0x8425e0cbc10bd9 0x3e2c2fe4eaf9d5e 0x12bc4354ebf8bfe 0x3ce60c8890290d7)) (q (w 0x37e27c5cac10e9d 0x37e62b780f9032a 0xbe01780bb001d 0x245c48588671629) (w 0x2b3e56784f2962b 0xbda7c6c2c9061d 0x9342f64faf89d2 0x154469642498492)))) (q (q (q (w 0xd0c1a78848a04f 0x40b652983bca057 0x77c0d887351d5d 0x34fc5834eaf8c5e) (w 0x245c433874103be 0x224269fc90b1592 0x1fb622d83ef0fda 0x40be1a383571501)) (q (w 0xb1c3f0c7e1101d 0x117e22f805c901f 0x1dea818c7270e9d 0x2152819c75f0a4e) (w 0x2c543a787010dfa 0x219c7d750358ace 0x1d0448b8d3f162a 0x3be27d7c1df0712))) (q (q (w 0x1a945404ef980ae 0x2cd44698c5aa06f 0x40e63ae877c91a7 0xb7417d80b50a05) (w 0x249c0f282bf1672 0x1cc41a98b2916aa 0x24dc42d88670eba 0xe244fe892f13f2)) (q (w 0x40f62918bfca077 0x249c36e83b31931 0x23644fc88f51266 0x1a8433888d51592) (w 0x19cc540503f8eba 0x1cd416d50418cea 0x1d0481d50438362 0x407680e8926a077))))) (q (q (q (q (w 0x1d044fe8a670779 0x176c0d88faca08b 0xb40e84fad8e62 0x412616082daa08f) (w 0x412e2b986ab0f35 0x12dc16880ff173d 0x6cc1e585f0973f 0x15e42bf8896a09b)) (q (w 0x41461c18d78a09f 0x414e42181dd0fc5 0xef282ac29f0dc5 0x14243bd5057853e) (w 0x77c17b50598ebe 0x417618c89e4a0b7 0x2f4a82fc2431501 0x28ac4f450618eba))) (q (q (w 0xef2831c7250e72 0x419e1ab90658536 0x20ba834c03b0fc5 0xdf41df506b907e) (w 0x1dec21886daa0db 0x23ec48689f90cee 0x41ac0f444319226 0x211a838c6a920df)) (q (w 0x3262839c38d0706 0x41de3509075981e 0x2e6a838d0710f41 0x102c3024b9b81be) (w 0x75c30a440f881e 0x41ee3858610a0f3 0x1f8a83ec6a117a6 0xdfc421507f81f6)))) (q (q (q (w 0xef41048b24a103 0x9a413886108413 0x40340038810a107 0xafc7db82fa800f) (w 0x3ede39f90309023 0x6c42ed88610429 0x40360cd8ed290c3 0x211a842c0d30fc5)) (q (w 0x85a843c869035a 0xee1f8803b008a 0x115622e84550dc1 0xef269ec59b1a79) (w 0x1f0c66a41318262 0x1441408202a113 0x1f3c56d508b8312 0xea43e487ba95b7))) (q (q (w 0x423e33e877ca11b 0x42463c9875b0f35 0x1df253fc7cf14fd 0xd4416c50938ec2) (w 0x6d416c50958362 0xd5c8475097869e 0x42663e78a74a11f 0x24f44aa87c31d79)) (q (w 0x3af64a1894b12ae 0x426e4a28d3d127d 0x4276327849f0825 0x1be284fc64f0825) (w 0x1892850c6850cb6 0xd1c8494dcd9b9a 0xfa40ed8a80a127 0x42960ff8622a147)))))))) (q (q (q (q (q (q (q (w 0x35be3ad8d6f0621 0x8626b4c0131ad1 0x1b6a009c0130036 0x210a229c45308b6) (w 0xd3c16c428f851e 0x1d9468f50a78356 0x116c3b184229a3f 0x1e82854c7a10f3e)) (q (w 0x23402c50ab8d52 0x191435a8c7ea15b 0x14e42938896a15f 0xa3e14c828ea163) (w 0xa3c131845f0429 0x412210ac7e31086 0xe2c42142638696 0x854108428f8702))) (q (q (w 0x4cc050421599a6 0x1c3c3bd40a1826e 0xa660288202826f 0xb62824ccd30c21) (w 0x852859c1ab06b6 0x1ad44c242158582 0x77c30a49858bbe 0x42de38b85fca16b)) (q (w 0x17f285cc6c30ecd 0x3cc67550bb8c8a 0x42f634981d099d7 0x4e609c8133077d) (w 0x240285dc5df2175 0xc5285fc761058a 0xe1442350c1820a 0x2a041c88588a187)))) (q (q (q (w 0x426c4ab43919f12 0x35b63288d6c8b13 0x17fa7c4c5450855 0x426e32e81c10d12) (w 0x1812862cfa30a05 0x431e32e81c10d12 0x17b2864c8fb0db9 0xb2c65650cb8bb6)) (q (w 0x433e03b8032a19b 0x3caa868c70f05b5 0x9041de4f2b8c96 0x211a281c2db0a06) (w 0x1dfa869c343069e 0x154c21550d1a1a2 0x1b0c3608f9921ab 0x1f0c3b4876719aa))) (q (q (w 0x43662ed85f0a1af 0x250a86dc3ab0f75 0x250a86ec93d01a2 0x8ba86fc387142a) (w 0x17d2870c2b30cd2 0x2adc71550e38ce2 0x2adc5b78a8c9c57 0x64c49c4a8d874e)) (q (w 0x439e04780a8a1cb 0x43a615482af0479 0x53c03d811d0479 0x6ea875c36902aa) (w 0x16244aa50ed904a 0x43be0e288988b13 0xe7e1d2839f0479 0x108a878c2bf1639))))) (q (q (q (q (w 0xfc1f58163022a 0x1be413e8a08807f 0x1a2c24a86410f1e 0x7bc04a805882c7) (w 0x7be12b8794812b 0x24f21f5ca090f21 0x1d7c2854641965a 0x127c33486f6a1e7)) (q (w 0xd3c0da82daa1eb 0x1ad415786f0a1ef 0x14c44b650f98ca2 0x43f61648f6aa1f7) (w 0x17b287fc2a31945 0x7cc86051018cde 0x2cc12c81d4a207 0x462882c22b1a32))) (q (q (w 0xef2883cf8f17f6 0x2d5c839879d0da6 0x44263ae83530efa 0x1ac63ce86b10779) (w 0x441603584a12209 0x8f2885c48d0ba5 0xef23f2c39f0fca 0x1aa436e510d9a5e)) (q (w 0x197434290b6a21f 0xed416c50b79c96 0x41407f800ea223 0x44565fd8620a227) (w 0x445e302844d0065 0x446624983d50829 0x446e1768a091765 0x28c288ec07f0295)))) (q (q (q (w 0x13f44a94a318f7e 0x44860e08b80a23f 0x1882870c06b21c1 0x11042e951238d72) (w 0x1f0c2cd8bcf0f1a 0x17c68e51258ed2 0x449e3e78e4a9a3b 0x3d5a607c6a1181d)) (q (w 0xf9c2754f578cae 0x2f663338bd8a253 0x23fa5b6cb6d1759 0x224c491512b90fe) (w 0x44be697910ea25b 0x35e2898c6a92051 0x1c3c3ce4e3d9c7a 0x219c50c913385f6))) (q (q (w 0x44de6dd8c5aa26b 0x34727abc0631ead 0x19dc6cc4d1d855a 0x15142aa842a9b33) (w 0x40563859014a273 0x1b7289dc47705c1 0x1ef289ec6e308ae 0xa141b4513f8d8e)) (q (w 0x450e2ab8efaa283 0x181264acdbd1929 0x255a6dec68707a6 0x150c86a51459eca) (w 0x44361c6910ca28f 0x452616e84cb0efd 0x253a887c295221d 0x1184203514b8576)))))) (q (q (q (q (q (w 0x18928a6c419083a 0x13845e9514f8d3e 0x6247d287bca2a3 0x431655290c49f4b) (w 0x3a8a9ce8318b5 0x9dc1024bf797ee 0x238c5758f44a2ab 0x2a028abc7370a76)) (q (w 0x1d5a8acc5390a4e 0x355433f515b8cc2 0x31bc50d8bb49aab 0x457e1d28316a2bb) (w 0x45863a3874b1329 0x24f277dc59b1df5 0xfa442e51638a76 0x2f5c72d485d87da))) (q (q (w 0x459e23f86e0a2cb 0x45a60cd82a30785 0x29a2861c37f2185 0x396a8b5c55706d2) (w 0x1b0408c516d871e 0xb3c891823ca2df 0x45c61cf83170e3e 0x3e628b9c3690f21)) (q (w 0x335486b90b90a86 0xd045db50d78ed2 0x36ac03a5175927e 0x12c656484b09b57) (w 0x1b142378473075d 0xa1c0c08bde875f 0x45de3668283050a 0x2344464883d0961)))) (q (q (q (w 0xafc2ed81b10bda 0x1edc2378cd48963 0xebc8bb51798ed2 0x45de859891a875f) (w 0x22ea8bdc69f00e9 0x2dd255fc2d9157e 0x1adc37b4b75992e 0x1aa43539014a2fb)) (q (w 0x405668f87a10f3e 0x42f62fe90bd0c01 0x253261ecc3d1ca9 0x18f44a84e558c76) (w 0x18f44e5517f9282 0x71c79551819302 0x286483e4f2b87b6 0x1cc03851839592))) (q (q (w 0x44543114071827e 0x461e02d8414a30b 0x43e2850c49f2141 0xf4c58750f98d1a) (w 0x45f6244917c961f 0x362c3ca868d0479 0x46263c887170eda 0xb7a750c6b71d41)) (q (w 0x1af47cb518b9706 0x463e1b48371231b 0x233c865c62f2195 0x464e42b866f2323) (w 0x2e0a35fc6bf0ddd 0x2c5c1df8a6794ce 0x1b947cb51958712 0x8441cf8e6c8dcb))))) (q (q (q (q (w 0x3afc12785fe9cdb 0x1dac2a58792a32f 0x1b9634686e48a97 0x1e7c3cd838317f9) (w 0xe8e1d18a36a333 0x29a251bca1914c5 0x463c86e519b8aae 0x634836518f92ae)) (q (w 0x46761cf8188a0db 0x2aa8cfc6451cbd 0x1d6c6d551a18916 0x23dc36e4dab8e2e) (w 0x46963618f96a347 0x3a225c4c6cb1711 0xb0471e4c0d981a 0x1e3466990730eb6))) (q (q (w 0x1fa4606866f0cea 0x176c35088d303c2 0x6c44a8829f0c72 0x16642e64e3d8e6e) (w 0xada8d4c487234f 0x9ee05980ab04f6 0x8528d5c7e921a5 0x20d442882df0586)) (q (w 0x1a442af878c842b 0x1a84737894ea35b 0xebc73751af8d3e 0x46c634f8e1a875f) (w 0x2c2220c441179d 0x45e45c451b38346 0x46d619883729713 0x37548dbd1791415)))) (q (q (q (w 0x1106220878ca373 0x457a547c75b151d 0x7bc5c0515f83f6 0x27bc82a41ef8d26) (w 0x2e0614a90d293df 0x40da8ddc6c31801 0x1f422750378d46 0x1a441e9855f092e)) (q (w 0x46f60d582da8abf 0x2d228dfd02d05b1 0x146425f4a6794ce 0x23ec82a40c5818a) (w 0x2a945c182dc8a33 0xef443a88771432 0x2cc4062833ea383 0x40b416e51c3859e))) (q (q (w 0x33da8e2c2bf0712 0x16747fc4cf78056 0x25e616489789ff3 0x36f287ec31921f9) (w 0x193c6e14dbd8cb6 0x35f63e18d7ca38f 0x40627dfc62f1f7d 0x1f3c7f650198e86)) (q (w 0x3fee3a58ffa9fdb 0x2cf28e4c7391c1d 0x1d2c6754b3d8e4a 0x3bf63a28efc99d7) (w 0x42828e5c7d11d19 0x1cac78a50a18f9e 0x3a863278ea09e2b 0x3f426c0c5a71b01))))))) (q (q (q (q (q (q (w 0x1cd43404fd18e4a 0x47363188c648d03 0x40fa6d6c6351b59 0x1d044fe503f8c56) (w 0x2ce63a48b3893fb 0x413285ac7492169 0x1cc45ab504d8e66 0x3eb63158fac96af)) (q (w 0x43da825c7412095 0x1cb487150f78e6a 0x3d163988f44a1c7 0x1b925d6c72d1759) (w 0x1cc47d146e58dd6 0x22be39888ae8dd7 0x433258ac7451629 0xc645464fa38592))) (q (q (w 0x43363a09182951b 0x351275dd0a11d75 0x18bc4694d4583c6 0x41f63a0907c91a7) (w 0x12c26b7c71b1add 0x18ac60644b18c5e 0x44160d19104981b 0x3e828c1c7412331)) (q (w 0xdbc5424fa18e96 0x29f618f8a7ca333 0x22ba68ec19d1a39 0x1d246a248af86be) (w 0x12c639a84b09a8b 0x442286bc7c321ad 0x1f3476651098e62 0x335485c8f98a39f)))) (q (q (q (w 0x163c2a185cca173 0x24dc3888b64a3a3 0x2d963508e5b1b3e 0x3d8a23ec47d0371) (w 0x25126cfcd7d228e 0x464442b4f63863a 0x1e348c982d8a323 0x6c48cd85570682)) (q (w 0x220c68d51938ed2 0x29541be8b892372 0x464c49e83510322 0x253c4a88589053e) (w 0x3ba48e782f50cca 0x25044ab83210362 0x1f343bb91451286 0x29247744a558e66))) (q (q (w 0x197c4e4514592ae 0x252c52a9144a327 0x413410a4a5589f6 0x1cdc4978a191196) (w 0x45b210ac5db0362 0x13ec4a551b98b06 0x3f946098a04a3a7 0x28162ab819f2286)) (q (w 0xe0c56490a30575 0xd448bb91bf10a2 0x406449f8a05127a 0x19cc33a82152372) (w 0x234c60681e103b6 0x19944a886a1053e 0x473c4a7862f0ea2 0x1d0c4a189410362))))) (q (q (q (q (w 0x85639991d30f9a 0x46e27c2cf850ddd 0x364250aca15103a 0x36465b288dd09c6) (w 0x253210ac21514a9 0x290459c4a559db6 0x1f3410a8a549483 0x16c6114215a3a6)) (q (w 0x20f4450821709a6 0x11ac07588dd11aa 0x165c24390050d3e 0x346c28f85430856) (w 0x18bc39981df14d2 0xeea611d1cf129e 0x24fc1c38b870322 0x308c1a08a091d86))) (q (q (w 0x3ba43328951053e 0x12a43bb89571d7a 0x3eac4a281df05aa 0x252c8e7894f0f9a) (w 0xbdc27286128777 0x308e3a3885f11aa 0x77c3a38d9119b5 0x254266dc3890c5e)) (q (w 0x253c1dd8cdb1fd2 0x1f347d58945239e 0x1f3452a84fb1296 0x8544a084fb1296) (w 0xeee3358fda842b 0x85452ac4fb1296 0x28561c48a14842b 0x1b326c8c71b062d)))) (q (q (q (w 0x25420d862508ce 0x1661fe81f700b2 0x1f9204ac24d0db9 0x2972126c39f1882) (w 0x18cc10844679a0e 0x1ace5ae86b29883 0x462a5aec11f0309 0x21dc683ca19154a)) (q (w 0x341c41a518b90ea 0x38e2683c1b1106e 0x299c1df51bf8b2e 0x85610a895294cf) (w 0x2f7a8eac1991279 0x10728ebc3fd03fa 0xf0a8ecc0250062 0x44fa098ca6f0262))) (q (q (w 0x1eea89fc5a90756 0x1bc42b082790a1a 0x392c342865b02c6 0x30bc50486bd1e4e) (w 0x46820b1c7c10ed2 0x1b0471845618122 0x2392793c5df0c8e 0x1e546a9876d04b6)) (q (w 0x3b141b788e59956 0x3fa2762c7cd0aae 0x1f3476d51a18f9a 0x1d443328e3ca3b7) (w 0x155c8e7894f0f9a 0x43743a180cd01a6 0x255c4a0894d1286 0x38f68e982150952)))))) (q (q (q (q (q (w 0x28a410c83e7230d 0xa7c24984450e8e 0x253c41b88d50d3e 0x23f47cb8951179e) (w 0xc848c791cf0362 0x1e5c4a0894d1286 0x1e3477486291c82 0xd043e687690aae)) (q (w 0xeb28c3d19b06e2 0x463e4418b890662 0x474c71e918721b9 0x254271ec215099a) (w 0x3eac4a28cdb2342 0x336e8e7894f0f9a 0x308c6e888cb1ca5 0x2fd4761837d1412))) (q (q (w 0x2fd63b485db0f9a 0x24fc1c38131170d 0x19944a8829f17ea 0x18bc66d89571dd2) (w 0x25348e7894f03be 0x3b144a28941127a 0x1f340648e3d1f56 0x85426684cf23a6)) (q (w 0x366a098d1d323b6 0x239454b42158d52 0x401a267c36f0aae 0x155c12f815516ea) (w 0x133e26787cf06de 0x3892098c13112a5 0x23961c486ad1b96 0x3672098ca550261)))) (q (q (q (w 0x4c44a94a558d32 0x25fc31689808263 0x18d44a7497f9c06 0x250254bc9411303) (w 0x18d44c14b759caa 0xed45d249838c62 0x282435e86ee974b 0x1f040b18c2f093e)) (q (w 0x3cb20b1c6850ed2 0x13f40984bf5890e 0x308e1fe800e8263 0x1f0463c90f9156d) (w 0x2534316894e98f3 0x24f43208ab499b7 0x282467a823c9b97 0x38f638b879099eb))) (q (q (w 0x3bf272ac285220d 0x232c55f4ec381da 0x211a55fc1b1154a 0xd0c1a79073042a) (w 0xb640db8918842b 0x852762c735212e 0x2a9480542159702 0x341c55291109e5b)) (q (w 0x468a803c219106e 0xf0a805c6391e5a 0xe40f55097a316 0x441e59b821921f3) (w 0xfd4888c3d10855 0x19bc20d841d0a96 0x18e4170900b08ee 0x20fc41790f8a30f))))) (q (q (q (q (w 0x2cdc8c3826d2317 0xd0c1a783b51a0e 0xa7c39a86070682 0x19d483543b580b6) (w 0x23ec59b905521f2 0x215c1c1838d1076 0xd3c134918a9a0f 0x36ac3c9506b8686)) (q (w 0x20d47968a190cde 0x15744179107106e 0xd441c6893d107e 0x425c1a08343069e) (w 0x6c439a86071576 0x47026d5c639053e 0x181c1da82d91a0e 0x18e414f81b10e6a))) (q (q (w 0x170c0cc893d200e 0x255c3a1856f1b56 0x4c44a386531472 0x18e414f81b10e6a) (w 0x252a1dad02512a2 0x25044a683b5239e 0x38d21dac9531286 0x42f412d8787005a)) (q (w 0xf5c45387510bfa 0x42f40168e488b87 0x177c32483d7114e 0x36ae24785ce9a0f) (w 0x401e2a385590855 0x254c4a386470b85 0xed609883b50bbe 0x425e06c84b71539)))) (q (q (q (w 0xff408280612159 0x1ae437b50bd83fe 0x461e01684dca20f 0x46228c5c3e3171e) (w 0x2f3450b519b8c9e 0x22ec4e14bcd8ed2 0xdf4429498b9316 0xed2429c3bf05ba)) (q (w 0x3f8c49e51a189fe 0xa7c106898a9fc7 0x2d841e1868d0d26 0x19bc188831306fa) (w 0x1e443ca87190e36 0x1f044df420d9c7a 0x2e041e151a38f9e 0x3cb25c0d073077e))) (q (q (w 0x41544c551dd8c76 0x1a343498477187a 0xc4c2b38b610ba6 0x19bc38c871b1ade) (w 0x216c73f8e3d0f22 0x286448688cb122e 0x153c48988fb1216 0xb7c0eb8ad49317)) (q (w 0x216c41e81b1166e 0x1dc06f815495ab 0x5cc81080aa9adf 0x6bc3f451df823e) (w 0x2440c451e1a1a6 0x177c32488a6a3c7 0x2d843498b74a3cb 0x1c6c4c583130e9e)))))))))) (q (q (q (q (q (q (w 0x38f43c889570e32 0x1cac4a08e7f14d2 0x1d34193854f1286 0x2d86683894c9317) (w 0xd0471ec2d90362 0x250c4a0873d1316 0x251c8d0894b128a 0x262e07683b50262)) (q (w 0x1e8416f86a923c1 0x31142c183bd0e1e 0x240c07b80f102b6 0x2d82078c29f0e56) (w 0x1d3c48b80f795aa 0x262c3e7917f12a2 0x250c39589410e7a 0x251c8d0894b128a))) (q (q (w 0xed43a683270262 0x341c5ba498b81da 0x4c44a3873d0e9e 0x374a56ac9430e56) (w 0xc44189829f06fa 0x83438d917f12a2 0xc9c4a087912336 0x3c449f420d8e9a)) (q (w 0x1f3c0cf917f12a2 0x29a4106893d12ae 0x634429834106a2 0x1cac4a080ed1316) (w 0x251c2a789451286 0x245c42d887f0262 0x242c50c890d1196 0xc9c8d0894b15aa)))) (q (q (q (w 0x8f2078c3b50e9a 0x253449f86931c2e 0x1db48bf88bb188a 0x255c337871b0eb6) (w 0x29a473f87912336 0x4c44a3854f1282 0x4c471e8946841b 0x252c56a891710b6)) (q (w 0x25044a183b52342 0x250407b894290a7 0x7ec14440f79296 0x10ac15c823d0d8a) (w 0x5cc03b808100fe 0x55408f811d02ea 0x3fc00780df029e 0x252c2a780f7020a))) (q (q (w 0x223c01d407f92a2 0x13ac22d86a9108e 0xe3c2c1870d0f42 0xee14f873d188a) (w 0xec49f819f00fd 0x255c3e7917f12a2 0xd0c534820d127a 0x3c4429834106a2)) (q (w 0x1d343038327214e 0x250c39589451282 0x20f409889470a9e 0x2434465891710b6) (w 0x2b544858a19114a 0xee1da91a11296 0x8f203fc2350739 0x127c57140f184f2))))) (q (q (q (q (w 0x3a5a07bc1f522e2 0x308a0b7ca7502de 0x1c841688a4b1d22 0xac7ee420d8e3e) (w 0x37c12f81550f26 0x41ca015c54f033e 0x71c5c742358536 0x6fc7b0425f8bbe)) (q (w 0x3fc0078309073e 0x395408c4289820a 0x45ac5e691a48573 0x477a1cec54f0f86) (w 0xf121dac077033e 0x211a11ac3bf046a 0x391a1a4c34906b6 0xd6e3458d0b0e32))) (q (q (w 0x1da43e1859b2171 0x8d411990d290a7 0x64449e42359702 0x1ddc4ab8589073a) (w 0x18c02c488f928a 0x2e8245dc657020a 0xd44007893d0172 0x1c4c25382dd1d22)) (q (w 0x292e84b800e9317 0xd041a8893d0056 0x39e425b800e8057 0x292a571c65704be) (w 0x159c8944a4b81be 0x128403585cf0836 0x292c49e81971272 0x2ac43a7890b114a)))) (q (q (q (w 0x22ec484898b15c6 0x6342a7872b0e7a 0x262e09889470cae 0x107420d83d91845) (w 0x24f4250806b212e 0x195c0c981911272 0x2a945588eb096c3 0x24fc45d898b15c6)) (q (w 0x1cac39e894516c2 0x251c44787970a9e 0x153c0c690990262 0x8aa447c131128e) (w 0xa2c15181a9016e 0xac55888eb05b2 0x1cac0fa88bb15c6 0xae32b89510a9e))) (q (q (w 0x2b1c14591051271 0x250c3958ab11206 0x2b8a05bc38f12a2 0x24f24c5cf8f07fa) (w 0x2dc6528b8186a2 0x245c42d802b127e 0x195c4c58ab10e9e 0x1cac39e894503ea)) (q (w 0x223c09889470a9e 0xae3cb803b1286 0xe3c18b816f127d 0x8342b38a6706fa) (w 0x19448c483411d2e 0x25140fa802b0f9e 0x4c44a3854f0e56 0xae01d8943111e)))))) (q (q (q (q (q (w 0xb74762803f1815 0x208c42d88a51092 0x245c485829b052a 0x2534558874f11d6) (w 0x10ac194842d0d22 0x16341a0893d06e6 0x2f344a885670b2e 0x435c7b48a69073a)) (q (w 0x255c2c48c790f86 0xec3bb888f0056 0x250c395873d128a 0xae09889470a9e) (w 0x10ac017858f0a39 0x1c5c38e8f9f1ece 0x22ec36689090c42 0x83449f915f17ea))) (q (q (w 0x7d40c6865716c2 0x3b409889470a9e 0x441449e403f8f2e 0xefc1e183510516) (w 0x245c563887f1272 0x2ac418b874f06fa 0xfc32b898b041a 0xec4a281f512a2)) (q (w 0x153c4a1872b0e7a 0xfe0768131128e 0x63449f838f14cd 0xd042718a7501ee) (w 0xfc3e786512312 0x250c395803b128a 0x3b409889470a9e 0x2adc1678316807f)))) (q (q (q (w 0x29a41ce8bcd06e6 0x3b401f89570f86 0x25140fa854f0056 0xae09889470076) (w 0x252a01fc2c105b9 0xae01580b789fe 0x2514015808912a5 0x128420e402b8076)) (q (w 0x47479d86988077 0xab4153823d1b3a 0x177c88a8bde8113 0x195411582a70112) (w 0xb6412083c48113 0x1cd440140f7869e 0x836671893882df 0xd44533818d032e))) (q (q (w 0x24fc2718a05127a 0x1cac15f8b1d1dfa 0x251c27f894b0a9e 0x3a194c3890262) (w 0x3d5c38c90971d22 0xd440d48791127a 0x2a9478a8a770682 0x252c2a7832910be)) (q (w 0xca6098894709fe 0x153c429917514d1 0x47121b9c131128e 0x41c21cec34f0536) (w 0x479455845899aae 0x200e53b874f0352 0x24dc498885b1582 0x138c2c448238e56))))) (q (q (q (w 0xe2477e8b2901f6 0x2a9448588028b13 0x208c2c4885f13ea 0xca43e78951073a) (w 0x251c3a58607040e 0x252c1b989570262 0x5ba194c72b09fe 0x2b544a6891710b6)) (q (w 0x252c19489411a0e 0x251c17a832309fe 0xac4a982bf0262 0x195419043299286) (w 0xdce17a8e3f1fb6 0x16261a083511fc5 0x222401cecd0651 0x6a411a893d031a))) (q (q (w 0xb7c3f4834106a2 0x1e5c39a868105ba 0x2b8c4a6408992a2 0x2ca2044c06b0112) (w 0x189211acefd1c6e 0x3a4400781f707fa 0xd4449e855d212e 0x8d442f8aa505ba)) (q (w 0x210c03a88310e3a 0x1d9434f86a9073a 0x181c53187a10dfa 0x15bc0988947057e) (w 0x8d632a82070712 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,51509978373943148108789027979674042372),(9,10920940892388331790341),(16,515044718053547161499015979150),(21,9335092931772841115668),(23,108312298430598),(29,1044958821762605192),(30,572010483016966175),(31,11363716799951167463444),(33,108203214755541699262603271),(44,5152326320672601964820857619546247),(56,47189460025184831154822283122685673489),(58,9187550532977523703905),(63,38083487868852574695555102),(65,8191210137328704143390),(67,106389051217826614702506001),(68,8835273385929275656140348669105281820180117297277523653251837507238248454),(69,370272078236985594391291418254612587675654),(74,111225344864159680141066285),(75,113260906021007),(79,115457101795695840645996606),(80,673467491848248150193405566990),(86,4219251282054889266484086431613062),(91,15033376855),(98,117661972979867),(115,116558702747783),(116,116560313417877),(117,13208364209366676987945),(120,105015844151468),(123,11807303344999421444116),(137,23576857594774246954082331),(140,1071983720276615337),(144,9224371956933029240979),(151,1071983719337091241),(152,16979255381),(155,14020088509751603462195),(156,1441203012210237461),(158,10603995169),(169,544759510679549850211432243333),(177,77078356138428975835414709),(178,136904701190198),(179,210560637960224),(180,8892402627796626940069),(183,11363649242107862130708),(189,122607224676495),(192,5152286701149998147341654684778638),(193,8191075032088595030158),(243,17531416839961858464342022),(247,77380587552798587014054061),(260,6491138631658490816576476275875877),(261,38387564200851427920691238),(262,1153045214430232592),(263,201766424133708),(266,122106193763030707904880672),(270,33854018585810625662386222),(272,833265998501306502),(282,4259786740051580033644418047809839610206789652),(292,107598678058756990325727277),(294,549700692145356836058130727057),(303,8560329707623531487365),(305,11363757363134139375652),(309,11437512780695877312527),(311,120960574922900),(314,128452426897000134244352014),(317,594274089346039146732810502280),(324,574474000741979680196294533256),(327,217707530518559),(332,1035923583082487951),(348,76775645023141754001875113),(349,13208440776058035019846),(364,1387141674136010772),(368,314470926191642825358326612016),(372,626468994951359375908892221589),(379,1396149973036613654),(383,7748194942241508022844499318915116),(404,9335169521010294317076),(407,130870721258093759498174490),(413,124258908332187),(414,1153061707239088283),(420,1819487788119474205),(429,9335137992517053227213),(433,37478951172067865758367772),(436,139100905914525),(441,9335174024612942348343),(442,1135011022027194523),(443,138551150149788),(444,9408969982265559056532),(445,314474553079800153585719427120),(456,1947346557761733558664032065798188),(462,38387674926326574932664340),(463,105015642783903),(465,140200551743647),(471,2832533601332368070894811199346279364909252705),(474,557121078272726585324201902213),(477,139104932864169),(480,309519165702405850142901403680),(501,9445872513898734067886),(512,999917328669073543),(519,1062975419496824969),(529,224306412503116),(536,933444573054567718107344601165),(544,77380587633869427754893521),(547,7564052382712339865754),(550,138554573168781),(553,13577312604388730724423),(554,13577312602189103489072),(559,81073589989720068),(563,9445881522749269713084),(568,1121500773102297223),(574,15717659148632992979664900),(598,886396201694690895436865437737),(600,32644797613767974375989252),(615,626466576951970530033482834068),(636,9408852905719624155286),(641,435612607289646073266241191351213157924870),(645,126035018123768025208995866),(652,15680241428791619616809),(677,1139540462795194525),(687,1139536613564719249),(688,7637672709877039988872),(701,1824010081726464031),(708,9445872513898263322677),(725,4686035998005652791334),(737,626472924070994128540091711656),(750,218259904036963),(759,107598714970261185723138084),(761,107602810183476545084489764),(765,1049447026616762533),(772,16711606441),(780,1121523314164293758),(781,10921215642752396894246),(782,131404995559591),(799,14093884489946423287870),(800,99515802632220),(801,139103053660317),(856,520012275326686678888326205888518318178364),(857,38085258954455229361668140),(863,77380144848956864553672879),(882,9408979020804653916343),(885,15385147558008279416877),(893,8377402724799867251619418779992086),(899,8783305932520993448434993025302550),(906,130568490055422470280331314),(947,1148557009174143198),(976,1720444884026638398),(977,1445725306757038142),(979,1157563659545469103),(980,1157563659545428159),(1006,213856219611140),(1007,228702445502496),(1008,3172975101312455720964),(1009,218254266122244),(1010,549700692219197856098387468438),(1011,213858904293420),(1012,222652312633348),(1013,3318039),(1014,4095564532965345116164),(1015,7748447747163028619411),(1016,126035128903311657187844116),(1017,1441221706256875551),(1018,1017933926738911410),(1019,11843318661460032880688),(1020,77077913344508114605703313),(1022,122060220588179),(1023,3252489),(1024,1153061709319880926),(1025,9445872503450688479252),(1026,3318031),(1027,3481873),(1028,3547409),(1030,3318037),(1031,25993934493262710520725508),(1032,299617157098853691636656283670),(1033,3514653),(1034,995408230879887496),(1035,959382183109771397),(1036,3318043),(1037,8523224521153615020178),(1038,3137847),(1039,3547421),(1040,1153060608667254963),(1043,139653412757623),(1044,3252517),(1045,29017651170518961356374044),(1048,3252519),(1052,3449129),(1053,3481897),(1054,3547433),(1055,216057927548972),(1056,126035017979635242799349786),(1057,217707194990636),(1058,213861052039244),(1059,222105241501740),(1060,224854020571180),(1061,216060075294796),(1063,3350833),(1066,38387896201690914952200230),(1068,15790975927630359339028),(1069,3547445),(1070,31133160660864922755940356),(1072,589428548463757269909757713303278266425382),(1074,76171182117838041390874820),(1075,3547447),(1076,222657145061452),(1077,1032478869355459468289835941907),(1078,1026918033095172228),(1080,9408924972110560551080),(1081,38388006967746293204910118),(1087,3547457),(1088,933445177517486532621052477519),(1089,103915929854108),(1090,3252549),(1091,3318085),(1094,3252551),(1097,127243944051482240049889330),(1098,3252569),(1099,217709342736460),(1100,846777347407683748),(1101,3318109),(1104,3416405),(1105,3514709),(1106,3383639),(1107,1044961022799683748),(1108,1783478785128718412),(1109,9187334333253415149718),(1110,38388006967746293205008422),(1111,1878069769794920477),(1112,34155880916661281571020838),(1113,9408965508355497320620),(1114,7748667831708851914846762539794462),(1116,881448370989392170525762625604),(1118,2576175533993503016825790451154975),(1120,3514721),(1121,138544975421525),(1123,9408979020803848446100),(1125,3416421),(1126,3449189),(1127,3481957),(1129,292187098531873319065309487142),(1131,3449191),(1132,3481959),(1135,35665525535645875176710166),(1136,7707882690308159222093468123693116),(1137,1387155418031472669),(1138,4685936917164583174191),(1141,36574359997418663395590176),(1142,7748194939218307931000001173766188),(1143,990909029970133125),(1144,107598382910851808959569961),(1145,15053047628335000698926),(1149,3481969),(1150,126034354072493372836585513),(1152,124826092412252981700476978),(1153,38387859407305048609521695),(1154,117111210000518),(1155,117112149942406),(1156,1139534415078260870),(1159,3121529),(1160,138548934582325),(1164,6247269378149671555080554283057156),(1165,6247269378149671555080555692457990),(1167,72845455256526777146785932),(1168,1085493419378909320),(1171,14020088513050473963580),(1173,2576175540341064627155385100779568),(1174,68915560935102388437680265),(1178,14130642861308592652320),(1181,131951059410985),(1197,98966516506685),(1212,959367338091946117),(1215,1035953269896061033),(1216,126451958226985),(1217,1080956277666685031),(1218,1148550411634647206),(1220,125356406153333),(1263,1441184869798633501),(1264,123159665344633),(1265,828761848849604741),(1266,855785096552554646),(1267,6936804533563372576901),(1268,14093884498194169839678),(1269,38388007003766291043885087),(1270,6383316631413488566420),(1271,13171484234767120597033),(1272,1148536116574019782),(1273,7261870196598804012851693875413014),(1274,3383607),(1275,14093884498192760234015),(1276,3416445),(1277,7564052382712138514580),(1278,14093884498193834369086),(1279,1153061708313116883),(1280,544759509646406076895413289100),(1281,1860056471401062422),(1282,1153060607928557725),(1283,959353042293014660),(1284,139100905971886),(1285,1148541615004565708),(1286,140202833862860),(1287,138003474981012),(1288,9445872506202152935572),(1289,11437512784544503603222),(1290,38387564200843728721977375),(1291,1153061709319864540),(1292,3383679),(1293,3137917),(1294,56826191963905616159858828),(1295,123709488226454),(1296,117112082432133),(1297,117112082702469),(1298,2535603292889062664220725840937040),(1299,1148557009912430812),(1300,108203214782563847118823494),(1301,1724945185656176744),(1302,3121473),(1303,192970331111500),(1304,1148557009912299708),(1305,1148557009912398008),(1306,9408979012007419617453),(1307,1860056473280430135),(1308,140204713124072),(1309,140204713124071),(1310,628941248031114869486241693846),(1311,111225640025578959729721392),(1312,11400551742402673942569),(1313,9445881521099398504638),(1314,140754199945385),(1315,9408668240540568117398),(1316,15637348452),(1317,1139527814250406022),(1318,1040457422433869993),(1319,1044962122311327910),(1320,1017869596650553384),(1321,2629941),(1322,626470203840285498540880658589),(1323,127008023134358),(1324,1013428127752511638),(1325,120960574963917),(1326,1153061709319864508),(1327,122060220391559),(1328,140202162249863),(1329,1720444884831944759),(1330,1148541614467235975),(1332,1148557008301686972),(1333,102763159193687218027266068),(1334,1085493419378278533),(1335,2629943),(1336,136905372737720),(1337,1139531116677685405),(1338,1153054010859290784),(1339,11363739315200122454036),(1340,4612068853535994019869),(1341,3023207),(1342,16711590057),(1343,9335137994716411764893),(1344,3320765255823988736044),(1345,7932928714643804070023),(1346,846777897163399315),(1347,959370087072440467),(1348,117110136283270),(1349,118210855846020),(1350,77076068480927015890034836),(1351,1153060607592718397),(1352,4464580473187998277652),(1353,120960709206164),(1354,4612194980714644938793),(1355,126455112474729),(1356,9445872497403912134830),(1357,175934679556144),(1358,1139527817807241364),(1359,995415378712182941),(1360,121510330744989),(1361,127557107761288),(1362,3416373),(1363,9445872508950931939516),(1364,9445872508949925167261),(1365,118211594150023),(1366,990909029164490899),(1367,117111746961555),(1368,131956697145449),(1369,8781695141206178586793),(1370,9334881264245931221140),(1371,140200551833772),(1372,210560637861920),(1373,34155880916661280966967316),(1374,118210789007510),(1375,8458398706495535807934369781587988),(1376,3449209),(1377,3088705),(1378,36574286156374983437443101),(1379,299617157098894247123516391441),(1380,3383655),(1381,14093884494344268505150),(1382,77380587593335931865440464),(1383,8191322743814277611670),(1384,1139534415481462938),(1385,9445872500154973159629),(1387,1148557008301629628),(1388,1040432680804884615),(1389,9335178533710127866013),(1390,1144045712428294318),(1391,15385147574505182036028),(1392,124825944802264998271008838),(1394,38388006967746290587664416),(1395,703187724824897537175839735820),(1396,35665599345142918407307296),(1397,3121461),(1398,9408654724793481027741),(1399,11400650854583918886972),(1400,309521886338902304169849552916),(1401,14020097521897922011165),(1402,623994323909329235074650570885),(1403,1017935026519163058),(1404,11363716799950899028004),(1405,117111746961556),(1406,981901830580838548),(1407,107598936367221066481573924),(1408,828762948898160788),(1409,175932665462832),(1410,6491004971315137190306890821271612),(1411,1396185707164614694),(1412,14020520860264573075516),(1413,37780961230006143930310678),(1414,314474553190408536241461411878),(1415,1139538264443338957),(1416,136901614280758),(1417,136901613240372),(1418,13909417040410885677094),(1419,4685743240939793858592),(1420,117112150016204),(1421,38388006981251042155921440),(1422,1396163716932059167),(1423,31434358922440823179313160),(1424,14227873879),(1425,7261870196599025378302320429162534),(1426,11437512784544503603238),(1427,62871706505693199774892168),(1428,1396185707164639270),(1429,9371774752393350267028),(1430,99516339626118),(1431,1121496921522806845),(1432,1126024165750956215),(1433,1044949475913769093),(1434,89464348029142593159110694),(1435,10920981453922841731110),(1436,11437445230550093045801),(1437,9334881264245931221125),(1438,14020097521899533074524),(1439,1121500770886664244),(1440,1139534965237235890),(1441,8855464076159572877366),(1442,4612235521360111583261),(1443,35061136435334504106983456),(1444,35061136435334504106950676),(1445,633898146676441616215547707565),(1446,9445818464106941382829),(1447,633901471333153050184327495884),(1448,140204578291884),(1449,37783433390988081404280864),(1450,14020088513050675388461),(1451,14020088513050473570349),(1452,520014597561169297226174272228399463759921),(1453,11437535333328965910550),(1454,67103463518288104782012566),(1455,114852565098911131373248581),(1457,846777897297813668),(1458,2576158207669025284389225705693222),(1459,14020592917858611003484),(1460,8449437548707872874653),(1461,1121496924677243028),(1462,63145550647122476797166260155119796292),(1463,103915996954781),(1464,4612208498112744235040),(1465,1157565308677881968),(1466,125355600846953),(1467,9408830389920510238877),(1468,5152348602384162128301071193669767),(1469,828761849185280148),(1470,1121499673590669476),(1471,1121500773102297238),(1472,10469482549),(1473,1720444882952634419),(1474,14020088513050675216413),(1475,1396163716931960863),(1476,77380661434356521609183406),(1477,11437512780696078565398),(1478,117112081981461),(1479,8560320698775009263749),(1480,38388006873147058443042848),(1481,1711436586065690677),(1482,62870636653085369849487502),(1483,14020088509750529458227),(1484,519972560685230351204675234091710829395999),(1485,1031445275242373253),(1486,1126024165952250003),(1487,959367336615452819),(1489,1148548761762881695),(1490,93091826531820773950365716),(1491,66499000599473590939918484),(1492,11437512780696078565407),(1493,1720444885033213983),(1494,14020088513050473963612),(1495,122060220833942),(1496,1441184868859117585),(1497,76169374120719644240347284),(1498,14093884498192760496183),(1499,35062058772539289297477652),(1500,2287643989510319243286),(1501,1153058409375260853),(1502,8302025743298779676831),(1503,120960574455877),(1504,2353026940507877404979661744947236),(1505,1044949475913932933),(1506,1121523862779363496),(1507,118211795779732),(1508,1126024166086426771),(1509,107598788793268476805161028),(1510,1153061709319733421),(1511,77380587633869427754893516),(1512,9445872477612233072813),(1513,14093884496544566927454),(1514,1013418780964036744),(1515,3137895),(1516,1121528813467402409),(1517,139650795937950),(1518,1044962122512515238),(1519,1121523316177813670),(1520,117658348609669),(1521,66497856833787026402869393),(1522,77077544414117043620905126),(1523,2535588436701712375976671587041316),(1524,13171538285660035973180),(1525,1013428127752904902),(1526,123709756727494),(1527,118210788761747),(1528,118210789040275),(1529,968374535333134468),(1530,1013430876330262687),(1531,7342632904285098229892),(1532,5192920848324896149781944565596316),(1533,1144046262788087982),(1534,38387490413869084560539692),(1535,2393604140929220610521119093997616),(1536,8781695141208258961583),(1537,16711999672),(1538,2393604140929220610521119093817382),(1539,69521019982603231002017926),(1540,633901773527709959895014596805),(1541,103367511432038388318232598),(1542,287236245327382478658266857508),(1543,886403456061535570322036416582),(1544,1153045214430601376),(1545,1153060607928934560),(1546,1153060609605869629),(1547,9445818456958974943392),(1548,9445746390018416705693),(1549,9445746396066401747101),(1550,117111142907997),(1551,136904701681848),(1552,8523251547150365376687),(1554,846777897163235461),(1555,70125372274988250167296132),(1556,138552693170293),(1557,819750800968704151),(1558,105014636109975),(1559,9445872513900143747260),(1560,8855473099851636269140),(1561,1044962122310688903),(1562,1153061708313157822),(1563,77380661366797577248817318),(1564,1022420481855627428),(1565,1148541614467629206),(1566,1080989266169765993),(1567,8523224525002509566087),(1568,89464680079540369936924708),(1569,7674638256169192398983),(1570,1720444884831887391),(1571,9408961006405741690977),(1572,114852565098911130903347229),(1573,1135011021691650204),(1574,8449437547608159715461),(1575,1153045214563803169),(1576,1076461478293684399),(1577,77380661434328480975610037),(1578,828762948898250902),(1579,314470925933343354736590848032),(1580,76473819184913246393303190),(1581,108203214782563847118823462),(1582,1044962121102721159),(1583,1148541614467727510),(1584,314470925933343354736590790688),(1585,828762946816958503),(1586,111225861386506744800010288),(1587,11843372712352746872892),(1588,38388006850629059836379167),(1589,13208413748962578186278),(1590,1139531664621265005),(1591,14020097521899197399100),(1592,8781650092015765151889),(1593,1085494518890414216),(1594,6494006103054195196039),(1595,124258908258427),(1597,1139534415078768788),(1598,1085495068914893005),(1599,1071984270167023814),(1600,945856013818933400168695578686),(1601,77380587633865579531305157),(1602,14093884498194169970750),(1603,1085494518889906311),(1604,1135007172124975158),(1605,9445881516150320775340),(1606,1135033560404377661),(1607,93701196901639459355156502),(1608,4686035992507624718367),(1609,77380661380308377741394079),(1610,9445881516150320627871),(1611,125355601207437),(1612,14093884496544566927422),(1613,14093884496545103724606),(1614,77380587588826834210037908),(1615,9408668240540568223894),(1616,36574359997418663529906208),(1617,36574359943347429515198493),(1618,38387859407305049414828063),(1619,125358553636981),(1620,32946549349750620708782124),(1621,1153060607526084765),(1622,77380661434346623051677854),(1623,6789217068525546537093),(1624,8855464076159304409142),(1625,138553766912117),(1626,9445818456959444811983),(1627,1148550411231920335),(1628,77078356133923176916361426),(1629,3732416506929978754610264835981447),(1630,990909030103941189),(1631,4361173682034490242070852326752391),(1632,14094388902452215595070),(1633,1720444882952609847),(1634,846777897163571333),(1635,1747442840008957956),(1636,37783101282034712773468192),(1637,4624934140076169162931527503552660),(1638,126035128867289459990429732),(1639,1126026365982359730),(1640,1080994217999302821),(1641,31131979875570177766735876),(1642,1153061709319749822),(1643,633901773084911518939671339176),(1644,7674638256168252833801),(1645,126459139006569),(1646,14093884494344469831742),(1647,1837530776884428881),(1648,138003139313814),(1649,1153045214430232721),(1650,1441214007192395808),(1651,968373436358566035),(1652,37480722248671019093557292),(1653,1396163717401862163),(1654,13909313432329279275016),(1655,1117018059497611305),(1656,1080994217999442092),(1657,1148540514956067020),(1658,9445872497403442348204),(1659,108313439338637),(1660,1148536116573946015),(1661,108202698242201285109932073),(1662,886400735277397602011667947561),(1663,14093884489946423025695),(1664,936862535100989575),(1665,990909030104211613),(1666,1139527817807437981),(1668,140202162667727),(1669,139102516822221),(1670,990909030104211589),(1671,1004420928229703839),(1672,122609976574111),(1673,118211594543263),(1674,11437535333329435811878),(1675,93696104699460626541625351),(1676,7674638256169058181253),(1677,1148557009912176828),(1678,6383334645262242160775),(1679,14093884494344268242975),(1680,107599010140684363347304516),(1681,14020097521898996146236),(1682,14020088509750529458235),(1683,14020088509750529450013),(1684,118208171532420),(1685,118209782145156),(1686,990910129817165981),(1687,14093884496544902029359),(1688,9150431836806961201300),(1689,257522057164172478927826354196),(1690,14094708658021262041135),(1691,127008492937426),(1692,3099395315889445421062),(1693,1148557009375576286),(1694,1148557008301383839),(1695,113945944440104512735600681),(1696,93696104699460627078701094),(1697,1711436585662906427),(1698,108210298305266000844955695),(1699,299617157098871729127997325380),(1700,7261652348470038079608838326902822),(1701,11437841578103627202598),(1702,77380661380308928101482672),(1703,107598678076773038438522948),(1704,107598678058756989990314020),(1705,77380587498732848476881044),(1706,33853944789819433645621292),(1707,1720444884764835899),(1708,8892402629997260832913),(1709,1071984270166999255),(1710,1148550411634622679),(1711,1153060609606778989),(1712,1441221708136013856),(1713,940942028867007175288410374204),(1714,108312969494662),(1715,1441220604194979871),(1716,10920940888539839766533),(1717,13208413752811003355174),(1718,9408924972108949561510),(1719,66498779238544706290983045),(1720,7932955736241568268447),(1721,118207567093831),(1722,118203875909655),(1723,175925014814737),(1724,14093884494345342009403),(1725,76170591758968490734878868),(1726,1148557009375469775),(1727,299617157098880736327386284102),(1728,9408979020803177095327),(1729,72845418376549429549342860),(1730,8892371093253319286929),(1731,33853944789827131569438764),(1732,5172633490890096238072543470485671),(1733,8892375605650314944687),(1734,130857387729111),(1735,1148548762098712766),(1736,1130507972356915350),(1737,122060220809351),(1738,118211594346631),(1739,9408979020803646873781),(1740,37783101318059662709833774),(1741,4685968442362444513312),(1743,1148557009375502561),(1744,14093884498193632993367),(1745,15237582629114894598206),(1746,309519165813126866775161995317),(1747,37783433336941040001228877),(1748,127008492937429),(1749,8302034753246746378385),(1750,89464975227449398050234376),(1751,122060219670551),(1752,1044962121573073032),(1753,1085494518219407496),(1754,38388006981251042021662752),(1755,8191322758107861598354),(1756,77380661366798129219485894),(1757,2941239),(1758,132506520756388),(1759,1824027674583752780),(1760,1783495277937418316),(1761,1085495069048955046),(1762,14093884496544365264951),(1763,8228216247351033626654),(1764,140204444623080),(1765,9334881264245931032604),(1766,945856316234855744563084771390),(1767,9408807852679108141215),(1768,1148557009912430780),(1770,1148557009912316094),(1771,1130504673687797908),(1772,70126220933327874010955926),(1773,959366236432646278),(1774,119861197504711),(1775,4624854909797813294788254985568404),(1776,35665599345142918205931542),(1777,118211795656837),(1778,127557107327109),(1779,14020088509751603462235),(1780,118211795656863),(1781,1044949476047986823),(1782,1044948926292172936),(1783,8560316187477793636484),(1784,968361341193601156),(1785,70126220951332925597876358),(1786,127557309087877),(1787,8560316187478465282246),(1788,4685909891718528237599),(1789,31132127499066211769253910),(1790,959382182505652371),(1791,77380661420845722727334094),(1792,77380661434356521609445582),(1793,1035953266741813289),(1794,936857587298787463),(1795,1396198901773951014),(1796,1144052860663341242),(1797,122060220588167),(1798,118211661054084),(1799,14093884498194169970782),(1800,77078319244940828349309135),(1801,9445881522748665798861),(1802,72845455265533977341075596),(1804,7859141737249454276765),(1805,572017632325533727),(1806,127557308579911),(1807,1144046262788169902),(1808,7261894955399589720474234757963808),(1809,1468220762757849127),(1810,1396172513025081391),(1811,93696104915636158038458375),(1812,7674638256168252850309),(1813,77075810226508335091646633),(1814,140202431144134),(1815,75264413966151874183225470),(1816,9408961004756541432034),(1817,981886983952621719),(1818,8117526753722108256404),(1820,1153045214564835488),(1821,1153045213557817503),(1823,139104932864184),(1824,140204444491960),(1825,1035950524204638342),(1826,127008022913171),(1827,9335178533710866424028),(1828,1139534415078654100),(1829,9445872513900143747292),(1830,5192923331761425261500518847054021),(1831,8560320698775009042565),(1832,118211795673223),(1833,107603142224867673034735684),(1835,14130777986341454708796),(1836,16711983288),(1837,14093884491596093440062),(1838,14093884491596093464607),(1839,1062977070912282788),(1840,1121526065091354820),(1841,52896666541324006669254792),(1842,14093884498192559169598),(1843,118211795796118),(1844,9187519006128649724039),(1845,69520245219352135872135336),(1846,49185168260547003260231689753770401828),(1847,1121527164602982497),(1848,8265136760400524206236),(1849,1044962121573073092),(1850,120960709206212),(1851,77380661294714143680905388),(1852,125908847075538),(1853,66498779220541854063067284),(1854,1035925232349929606),(1855,9445872506202488479932),(1856,9445818463007429894320),(1857,13245334269154263154750),(1858,8449437547608159789189),(1859,968391031162069127),(1860,107598678099293235598630948),(1861,67405731727066671241920652),(1862,1153054010859307168),(1863,1126026915805282482),(1864,120960574963845),(1865,563012082606710825),(1866,314474552489265612859512143894),(1867,1153054010859307228),(1868,120960574529669),(1869,1013431976714281105),(1870,136354877857879),(1871,76473450434700800018350225),(1872,132506655146191),(1873,1148545463832297679),(1874,9445881521099398504670),(1875,4462669916623847844076646281920645),(1876,9445881516150522241214),(1877,14020097521899197399069),(1878,125908377288852),(1879,38387195256937462955900969),(1880,1873563973359403112),(1881,70126147096801536703266948),(1882,9445881514501254660255),(1883,1044962121572974728),(1884,9335178530960543547549),(1885,76473450466227646140825776),(1886,567521729212481564),(1887,71335183677961894102401192),(1888,1071984270166909094),(1889,1396198906136027189),(1890,93091014622874453569339398),(1891,2924853),(1892,118211594543254),(1893,17114800369),(1894,17181909223),(1895,117112082899092),(1896,1148544913002610895),(1897,1441185968370745361),(1898,1121523315238346888),(1899,108207678930658481849253958),(1900,1720444885033271351),(1901,17181909221),(1902,115759001155155279460712518),(1903,140754200436967),(1904,2924865),(1905,140754200355045),(1906,1044961022799282309),(1907,1044961022799421573),(1908,140204444549345),(1909,9445881507353287975057),(1910,1080994217999245484),(1911,1441205210763886623),(1912,122060220833927),(1913,9187519004480523124904),(1914,136905372795105),(1915,9335137996365948010660),(1916,118211594215559),(1917,9445881507354093281437),(1918,1396185707164639254),(1919,9408970018003512787175),(1920,1153045214429700177),(1921,633901773859715322775500136596),(1922,1616862088905768998),(1923,11363757332347545362452),(1924,63144577348982349201706746647331381298),(1925,11363716796102272589844),(1926,139102651064525),(1927,1085495067438252168),(1928,120410818699412),(1929,123709487833223),(1930,11363739317949035880468),(1931,1013431976714674336),(1932,125908847075476),(1933,125908847091925),(1934,1855549574849921128),(1935,9445881507354093740240),(1936,120960574455955),(1937,127008023158934),(1938,77380144857966262831538351),(1939,1148554809681158351),(1940,125908376780947),(1941,127008962322565),(1942,126034501659974902867107860),(1943,1441221703773904944),(1944,9408852908469007302810),(1945,1153061706366836926),(1946,123709488251087),(1947,1153060608667254995),(1948,38387859407305048609513501),(1950,8302034746649542385821),(1951,16712081633),(1952,136904701313193),(1953,13577312605488242360361),(1954,1711436585126035509),(1955,9187519006129790566568),(1956,8301958157414907936913),(1957,9445881516150992003248),(1958,1085493418707820751),(1959,77380144848956864486310063),(1960,1044962121103302792),(1961,1441205211233746973),(1962,1004416529646256264),(1963,1040432680335081607),(1964,824256599484973119),(1965,122060489285782),(1966,1062977070777917636),(1967,1085495068646211720),(1969,136901614182454),(1970,140204713124024),(1971,1139534415078768836),(1972,1148557009039925461),(1973,8523224525002509721750),(1974,9371954918370355814558),(1975,1013430876397371487),(1976,309521584181342487387371208733),(1977,9408663734191356371094),(1978,846777347407683732),(1979,1031424932129874068),(1980,1441220604396478496),(1981,8744801651410431770822),(1982,77077913146324987896111249),(1983,1040453574142902404),(1984,1837521980522930254),(1985,1144046262788145329),(1986,633898146602654646518786162884),(1987,1837528577726980174),(1988,1013431426019328157),(1989,1896081971496255592),(1990,855785096552554662),(1992,1842018980395655174),(1993,123709689569486),(1994,15101280465),(1995,9445881522748464226476),(1996,9445872513898734149806),(1997,55617081717386495296446597),(1998,123709354033357),(2000,421966752096624259329823143097241952206852),(2001,77380661434346622716108958),(2002,5172633491494854327299237135769750),(2003,1468229559052197894),(2004,1720444884496400439),(2005,140754199961781),(2006,107599010140683813456879657),(2007,113945944440104513876451369),(2008,309521584181342487388310724637),(2009,1441185969645805597),(2010,125908511531156),(2011,1693419987324936247),(2012,950360688592978068),(2013,9335097462319832539309),(2014,136351858475049),(2015,13134545706772720951337),(2016,139104932921456),(2017,136904701288617),(2018,77077802650529023699435670),(2019,1144052860529148088),(2020,14094316844858177626215),(2021,1153060607123431581),(2022,1031445275242807444),(2023,1044962122310951047),(2024,13872514559911377379369),(2025,1067480668794552456),(2026,8560320698774741164228),(2027,1148554810352263394),(2028,136904768413865),(2029,139104932921569),(2031,120960573808661),(2032,2941237),(2034,1153045214430617760),(2035,1441221703773716511),(2036,17181909233),(2037,1441205211233689629),(2038,9335137996365679403184),(2039,1148541614467727558),(2040,13245334269153927553118),(2041,1148557008368713906),(2042,9445872508950931742893),(2043,990909030104211590),(2044,1148538315932745878),(2045,1396163716931960851),(2046,9482775003198496850098),(2047,117659958976631),(2048,136353804632183),(2049,63145550647122476797166260155119534116),(2050,1148557009912447198),(2051,139103053717710),(2052,77380144799411770892746909),(2053,279807698323486957053413761044),(2054,1441205211233591313),(2055,122060220457095),(2056,122060220211335),(2057,1040455223410417811),(2058,34897321296803696484846055595743661023214220640287),(2059,127008694296791),(2060,1720444884026613847),(2061,38386900045993434027507756),(2062,37783433377473434231472176),(2063,1013429776953213073),(2064,123709689569425),(2065,139104932995304),(2066,139104932995303),(2067,1013428127954018461),(2068,30829305680793252013326340),(2069,224854221955118),(2070,169878707732528),(2071,4612091385279905505326),(2072,1693419988264484965),(2073,14020088509751603454037),(2074,552159645380695914853813379110),(2075,34156250045217882449068076),(2076,14020097521899197530172),(2077,4686036006804967055413),(2078,2576175538225075449395465706487852),(2079,13245334270803194994789),(2080,34156176249234388490338350),(2081,11363649245956354228265),(2082,38388006967746290587762736),(2083,810742502202318997),(2084,487303957775044286251988552875926588899332),(2085,14093884496543895789647),(2086,107598235323386772274356229),(2087,1783495277803135052),(2088,1720444884563640379),(2089,143617668984422448746939432964),(2090,13577312604388730732585),(2091,1441214007326769193),(2092,14020088509751603486811),(2093,11437445230550092947478),(2094,855784546662424726),(2095,27203708975711765798461486),(2096,14093884498193834369118),(2097,4686036011203080994878),(2098,1441214007326769197),(2099,1441220607819104301),(2100,1787968085936906244),(2101,30829932964675598999150601),(2102,175934679556156),(2103,30829748429675369062522886),(2105,222109872152620),(2106,63477898215840277688793395428265082942),(2107,7748766872050815147554488925601854),(2108,108205022599515166275854406),(2109,108203399286036679835312166),(2110,945894393560867997995703713830),(2111,14647106637931078631428),(2112,1783460090746355756),(2113,108203214755541699262930991),(2114,14647097629632178044934),(2115,250091091644622525645348741157),(2116,1148557008301703358),(2117,569519520464782982939780833430),(2118,77077913403056559163367583),(2119,14020088513050675290157),(2120,7748506937589557275769059312255070),(2121,1711436585663037499),(2122,11363649242107258052628),(2123,139102516387987),(2125,1085493419445690537),(2126,1085494518890414276),(2127,1085494517749563588),(2128,1139543212245655728),(2129,2089311044680134223620899460161575),(2130,8560329705973257527431),(2131,1387137825308483604),(2132,1010274529158647972564272996414),(2133,14093884491595489198127),(2134,59847953106111429574983815),(2135,1148550411634647238),(2136,1783494178157273166),(2137,11363433064927097757716),(2138,108202919607636518030991401),(2139,77380587593330983257538729),(2141,1085497268072390852),(2142,1040432129908023431),(2143,1022576255735541137062188507191),(2144,7010591510957521100935),(2145,222105577119788),(2146,567611759564566626206381511557954121383942),(2147,1085493417432424617),(2148,15680241429891399876656),(2149,107598678076772488547999780),(2150,124826276857169123925016614),(2151,59243416400319521383055493),(2152,940927521757207821935511511076),(2153,222105442885678),(2154,1139534415615705294),(2155,1148557008704381150),(2156,107598678058758090038738980),(2157,9445881514501053210783),(2158,98966516178965),(2159,1396214846370275359),(2160,1085468676608802961),(2161,107599010140684363212816420),(2162,9663946783),(2163,53199193144132843315757192),(2164,132503634845865),(2165,626464157218668824716580651153),(2166,14315123785353289572356),(2167,1031427681043259561),(2168,1396163716932083743),(2169,126035128804232467466305562),(2170,9445818464106471358633),(2171,1387164214124494893),(2172,10847144912193109417993),(2173,9371648620262064889941),(2174,1040432131384615062),(2175,299617156988173222245052948497),(2176,107603142224867673034735652),(2177,7010591510957722427527),(2179,77380144830941916288123055),(2180,8195039380925048233427538233139253),(2181,77380144799411771899764896),(2182,115464222261428491102158895),(2183,13577375657532561621039),(2184,119861063303365),(2185,100615985488004),(2187,5111761501465224958596606862622853),(2188,1013422629388877957),(2189,57732997103667068974366868),(2190,56825896815999337094086789),(2191,16643711061),(2192,9335097462319832473769),(2193,8892375605650314879142),(2194,631425893449098665299302154399),(2195,9335178533710396661980),(2197,3023169),(2198,115154685855335948302827570),(2199,7748791630851748451635522859499567),(2200,2576145827664095450045851241594884),(2201,945879886451055143739527192598),(2202,1072180900298019008480486547478),(2203,93998336402091954316025894),(2204,123709890871453),(2205,517497323985521333182413652016),(2206,13577312604388730724400),(2207,1148555357825917087),(2208,1139542110183596189),(2209,9445872500154972758173),(2210,1121520010730078308),(2211,139103322218702),(2212,7708078258235267946324730235494450),(2213,13208904654516906664006),(2214,8560325195776425787526),(2215,1044962120431878255),(2216,115457101795693092269645895),(2217,2576168112700718207387145928687654),(2218,1035927981732978822),(2219,4612172453919945277469),(2220,37782363340203724858834988),(2221,136904567095465),(2222,314474553190431071833931874359),(2223,8523220018653901873302),(2224,126456051982423),(2225,85770296336469),(2226,13245334264205454065726),(2227,111225344864159682556985361),(2228,1441214009675595793),(2229,1148557008301310109),(2230,14093884491596093440031),(2231,9408879935013768323241),(2233,9445872513898734010525),(2235,6247269378149671555078905619709958),(2236,1153061709319626942),(2237,9187523510829667180641),(2238,9445818460808339382448),(2239,131952670613609),(2240,8855473075661977755750),(2241,945824577910272770929064509484),(2242,76775645027646455489609894),(2243,990909029164556421),(2245,8560320698775479427205),(2246,77380661434357068210757804),(2247,42540468506036443022812783631093973148),(2248,93393799696300595745202212),(2249,1144051210187161700),(2250,4685896366076239069216),(2251,71335183677961894102442152),(2252,1139511872942481555),(2254,67102135271650004401569934),(2255,1085497268072390820),(2257,1157564208629399648),(2259,9445746396615688183967),(2260,1153045214430617759),(2261,2250741493062791380996),(2262,9445872513899338244253),(2263,9187509942848597123169),(2264,1076430136439865375),(2265,68009751991577410062631048),(2266,860291444757594268),(2267,77380661434348274802327742),(2268,14093884491596093382687),(2269,9408884439714383716527),(2270,93091568025196665124528169),(2271,1153061707440578720),(2272,314471832295522556093642702868),(2273,619038331847659695132846284983),(2274,38387674687635794682052628),(2275,132506654990502),(2276,14093884498194371297374),(2277,1121528813467713696),(2278,111225861422538290866479152),(2279,139104932913377),(2280,9445872500154771832991),(2281,15033098325),(2282,10469777441),(2283,1121523316177625223),(2284,127557308817541),(2285,139104932896993),(2286,126034981293335217824931860),(2289,67103020796430335752716433),(2290,127008962683044)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753178,get4 s2753178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2242ae8feb1279 0x3ec0eb806b00b2 0x33ac49c893f01da 0x45a458e8efd1652) (w 0x24dc43f886710b6 0x4c44a38655046a 0xe243cb894b057e 0x146442b405992a2)) (q (w 0x337c0b786392082 0x1a9c1ce8849129a 0x1bf43b286a9235e 0xafc5318cdd0f42) (w 0xebc4a640898712 0x3bf40b7818d01da 0x21fc433885b0786 0x37e449f8089126e))) (q (q (w 0x254402c8941053e 0x137c1c488030f96 0x250c15f874b05ea 0xdcc4a5856f0f2e) (w 0x45ca015c02b0652 0x28ec4ab40598aba 0x2842015c3290056 0x157454e84dd1812)) (q (w 0x8d638c8e788113 0x10aa194c1a31d3d 0x6ac7d0437387ba 0x3b8c64e43af8362) (w 0xff448345198f9a 0x194c20d841d09ae 0x12dc619800e8d03 0x135c26e80270e3a)))) (q (q (q (w 0x1462340c6530d02 0x42940074519a04a 0xf6438e84b70812 0x194c26e84d70d02) (w 0xebe15f83ae9007 0x2262ae8f190111 0x16b621284270b59 0x352411d0ff1271)) (q (w 0x25323eec7dd1016 0x214e0d481b123ca 0xc3a447c19d21d5 0xc9c2e7829f1536) (w 0x189c32b846f1282 0x25441fe81ff0c46 0x75c64048bb9d42 0x3bf41c48b2909c6))) (q (q (w 0x219c50c88bb128a 0x1d3c48b890b10fe 0x3e542158ea11562 0x1c8438e84b507a2) (w 0x31ec72483fd1e32 0x13fc4a589090a9e 0xac06489530e56 0x1d0c09889471286)) (q (w 0x76459244e392ae 0x18e410c48bb872e 0x106c1eb805b129a 0x23042e284770826) (w 0xf1443c887d1072 0xa7c1a8819907ea 0x250449e842b10a6 0x147c2ae85470ab2))))) (q (q (q (q (w 0x14644a588031fb2 0x1566329902512a2 0x187c401c4650855 0x1c7425a843d0812) (w 0x157454e868109ba 0x3ec89849078ca6 0x21d450c8a030f42 0xd440cc8b17077e)) (q (w 0x241c49e80cf0196 0xc8415f8389040e 0x194c3ab8559128a 0x252c2b7902512a2) (w 0x181c4ab84e30a32 0x251c4a1802b0192 0x14d454044e38262 0x165c2c683728a33))) (q (q (w 0x435c4638e49193a 0x28ec4a945598f86 0x138c2ac894b09fe 0x4c401580c9128e) (w 0x19bc23b90548057 0x2aa271c78d0bae 0x10f44014559811a 0x200e07d8d16887b)) (q (w 0x2afc47e80c91979 0x23f47ef82d8918f 0x23ce42488f2920f 0xd2406580cf0fd1) (w 0x262e81690428693 0xf5c32d8f5d1d59 0xb0c69c4a3b8d0a 0x12d426a4a6785b2)))) (q (q (q (w 0x32454e4a9b8a8e 0x1a3412886f495ab 0x2d8607c893e95c7 0x2e8611b82390759) (w 0x5ba604c6910855 0x234441e885b1ad2 0x18bc0d884b12196 0x12c60ef82bf0e6a)) (q (w 0x410a611c717185d 0x12c615f84b1182a 0x392c85b876b06e5 0x2f3c22284dc982b) (w 0x3aa50bc769142e 0xdf434f82f71b76 0x31e60ef8dd5200a 0x136c640c3c711e1))) (q (q (w 0x391a26dc7190cde 0x410c38c87112202 0x6c4465854f118e 0x39fc26d8790918f) (w 0x2afc06488c70682 0x243442d88cb0a9e 0x3b1c16c44db922e 0x32f62c68e96918f)) (q (w 0x32da683c58d1d49 0x32f42154d178a9e 0x153c4ab8e131a2e 0x25148c68cf4997b) (w 0x345e2a78ff512ae 0x153c63d87211cf5 0x43a47a7823c9a73 0x1a1438b876d2242)))))) (q (q (q (q (q (w 0x384c5054d698cba 0x282e2a78e9712ae 0xacc54c83690349 0x46a423790f50552) (w 0x2a662a78a751d2e 0x189a60acd691829 0x7f636281fd0806 0x1eea6b4c4870b99)) (q (w 0x367644191b50d96 0x2226e9c0b901c9 0x1732044cc13028e 0x1c647b34dd58926) (w 0x385e24691a69bf3 0x2a6a71bc54f1e05 0x37e2641c76b1906 0x153c73f87910bee))) (q (q (w 0x302479b8f669bf3 0x3f6a604c54f06e6 0x3fd467a4df99bf2 0x20f40ef886099eb) (w 0x10de21b83cc90c3 0x2ada258ca410961 0xaac0104a41969a 0xa341e14021846e)) (q (w 0x3956070893c9c7b 0x193c8be4e7b9286 0xe3471e4e7f8516 0x3a7e155823c9c7b) (w 0x864763d0f90421 0x3cde12882b69e07 0x10aa6afc75b1abd 0x77c86641fd83fa)))) (q (q (q (w 0x1b1e36390da9e77 0x47327a7c27100fd 0x242c50c8bd31abe 0xb626afc91311f6) (w 0x23f209ac1350266 0x299e0d8904314ce 0x3d7635183e91451 0x10aa010c08f0041)) (q (w 0x40627b0c4970916 0xe6c3d04f8f8d42 0x3f6600d87dc9f3f 0x8aa079c0f320fd) (w 0x122c7a84fdd83ae 0x198c1eb84169ea3 0xdb47158a089fbf 0x229a715c2c90632))) (q (q (w 0xac4a748a78cc6 0x253c31889509fc7 0x33d415491069fd7 0x47940e2802aa05b) (w 0x26ec4308986a0e3 0x25f64de897d1322 0x1f3c4a084db1299 0x261e7d7874e89b7)) (q (w 0x25f426dc4db1285 0x1d3c48b890b1592 0x25fc27f873d1312 0x1f3c8ca8cbc92fb) (w 0x25144a0894f03be 0x6341928cd70682 0x153c74b856714ea 0x2dc3e7874d12fa))))) (q (q (q (q (w 0x153c11a8e4692fb 0x8d64be8685016e 0x1a141eb865b1f09 0x262426d874e92fb) (w 0x153c1ad44db8e7a 0x3f9c5478c4486b7 0x26ee8e8842a9313 0x26244dec93f1c2e)) (q (w 0x245c485887f1432 0x345c4a687270e9e 0x26263e7854f0e7a 0x25f44bf84db06b6) (w 0x1f3c24f8a75031a 0x8d417a80b70a9e 0xd04581423589be 0xa7c3b48a6909c6))) (q (q (w 0x1eec2cd893e89b7 0xf1434f837d0322 0x19bc1a086dd077a 0x24f44ab8f6914d2) (w 0x245c43f8fcb0a9e 0x138e14f891311f6 0x183a4bed0512145 0x1a845648a1922a2)) (q (w 0x2f4a37fc6ff0dfa 0x12d45bb4a8f8e16 0x357c7808f429607 0x23ec26d89570d42) (w 0x1d3c48b891310fe 0x254414f873d0e4e 0x2dc4c1894d0a9e 0x25f226dc2351282)))) (q (q (q (w 0x316c80c86750ce6 0x255c35091cd0576 0x244c5648a1911f6 0x1cf4393874f1216) (w 0x2dc3e182351306 0x25444a68941053e 0x1b8226dc23509b6 0x244c47d8d5f1e02)) (q (w 0x134209497d8d42 0x1bfc47a4b77883a 0x1cf44be91cd0e9e 0x10ac2cb8d6892fb) (w 0x1e3434883d71536 0x255c2a78e790e32 0x260c4a8829f12fa 0x1e3433782351282))) (q (q (w 0x2dc2a78e790e32 0x95c823497d89b6 0x473433786030f26 0x1d3c48988fb12ae) (w 0xf5c4c182d50e56 0x1bfc7c54603853e 0x19bc8e688f511f2 0x180c4ab894305d2)) (q (w 0x260c39e8951053e 0x1c7438c83d71e32 0xc5a174c54f1cf2 0x1f0c1744603820a) (w 0x250405b84db12fa 0x3eca11ac94f046a 0x3cc71342e986a2 0xdfc86188430fd2))))))) (q (q (q (q (q (q (w 0xaec2748e5a89b7 0x1f3c54c8a0a89d3 0x127c8d489ba8dff 0x10946ce48f986b6) (w 0x44942cd8bcf033e 0x1da43e18a69179a 0x13a477e497d8a9e 0x24fc4be89570712)) (q (w 0x253416a82bf163a 0x37545e744e992a2 0x24fc3b487c30b36 0x153c1c4838712ae) (w 0x90400f847c92fb 0xd047448d4f077a 0x153c7b48a690cde 0x160c07c8a028483))) (q (q (w 0xaec2708e5a88fb 0x127c23e89bc9377 0x153c3e786ff06b6 0xd425b8dda937b) (w 0x1f0c1208cb9142e 0x250c67589bb12ae 0x26f44a884e912fa 0x219c4658ac91432)) (q (w 0x245c486890b10fe 0x1cf44a687270e9e 0x2dc2a78235040e 0x1f3c2a788f88483) (w 0xacc02c81a489d3 0x1a7c3ad90f50552 0x159c53a87a1188a 0xe3c3e7854f1d2e)))) (q (q (q (w 0x1c9c274893f1456 0x8d439e86ff129a 0x2244414059816e 0x2adc5e78b891c56) (w 0x1da43e18a69179a 0x153c11a894512ae 0x22602c8241016e 0x79c820829b2399)) (q (w 0x3d7462d901907da 0x2b2450c88fb0576 0x1a8439e890b1226 0x1cf43a7838d0706) (w 0x1bfe3938951040e 0x23e65648a191375 0x254439386ff1e3a 0x90402c8089129a))) (q (q (w 0x16666d82350e7a 0x22624484950855 0x9062a78c15224d 0x1ee237fd1a31296) (w 0x3da43e18691236e 0x1641be89570ed2 0xa8c1064691816e 0xefc0c68951077a)) (q (w 0x245c43f8a690682 0x153c395873d0e9e 0x2dc34889570f86 0x13fc11a80590dfe) (w 0x8d427f86ff1fd6 0x1f3c120420d80b2 0x10ac0cf8bf48483 0x12dc587918b01ca))))) (q (q (q (q (w 0x39e478c8a9b0e3a 0x24fc2a783d70cc6 0x2dc12089512372 0x1cf43a7890b1432) (w 0x1cac16a8059046a 0x9044a5420d841a 0x1c7445342419fd6 0x250c0e286919cf2)) (q (w 0x90410680b70a9e 0x16602c823509fe 0x253a106c2250839 0x9241b1405980b2) (w 0x9060158058846b 0xd8e38e86571f9d 0x1bfe3c98cd105e1 0x7f648481fd1411))) (q (q (w 0x25f605b87cf1979 0x25444ab87c309c5 0x94c67b44e39282 0x94e05880ab082a) (w 0x242a0fec1fd0dfd 0x24fc4be874f08fa 0x253427489890e4e 0xd6c24f82410e7a)) (q (w 0x1f3c2a78a75031a 0x362c504435b816e 0x38d438e83251aa6 0x3fd43278c7b1a72) (w 0x7f2192c7cf0a9e 0x1c8438e84b507a2 0x153c63d8e490e32 0x234030825283fb)))) (q (q (q (w 0x6340cb89390942 0x7fc3014253927a 0xe244a282c909d3 0x24fc12983c306fa) (w 0x3c49e83fd1e72 0x7f406d80e301c2 0x1d3c48b84e310fe 0x25344a88727053e)) (q (w 0x16439e835b1282 0x40b20fec0b70482 0x94e32b87cf093e 0xd6e0fa83191f19) (w 0x392425b83631209 0xb9c11544e398f6 0x121c65c8f8315b2 0x18c1b1841b0c4a))) (q (q (w 0x3c12983fd03ee 0x153c27180db01c6 0x9040fe82538cae 0x2a220fec0b700b2) (w 0x1bdc13b862507fa 0x127c67a86b9064a 0x153c3a68c3d0f9e 0x7f412082530c52)) (q (w 0x1f720fec059016e 0xff420940b5816a 0x2a6c06d800f1f2a 0x73c05b854f1c6a) (w 0x17f483886930482 0x177c8f283d70c92 0x410a02cc05903fa 0x2d1a0fec16f0692)))))) (q (q (q (q (q (w 0x3a22120c3510332 0x410a129c62f13de 0x6641a883c514a6 0xd265659014864b) (w 0x1c8475c84450dfd 0xdbc68284dd0e32 0x1f7a271c55d01c2 0xd0c16d460391fa)) (q (w 0x40a441781b7107e 0x3ec87b873503d2 0x216c5928ceb05f6 0x188a0f4c2bf10ce) (w 0x317a37fc3f90cae 0x243c3a747df8966 0x96c3728698905f 0x2df46e88d1b0bf2))) (q (q (w 0x13c22fccbbb18a6 0x159c3d046998966 0x1b9618a8acf06fa 0x31fa487c6351afd) (w 0xe3c3d0497d8d6e 0xa7c3198bfe9313 0x26f6329861e9377 0x109424a86cf02d1)) (q (w 0x337c2e249ef846e 0x15d62ba85c49417 0x414a50bc3d71cc1 0x19bc5c94a5383b2) (w 0x42c429587dc94d3 0x2e4a53ac7e3112e 0x2864494879d0da6 0xb748e2885110b6)))) (q (q (q (w 0x1d143ae8731057e 0x163c2a085ce9533 0x16662cc8daa9597 0xc92567d0372091) (w 0x17642ff4ad9853e 0x236410886110352 0x18e436e483b9076 0x78c8a94bbb8ce2)) (q (w 0x8025e6c745072e 0x3056310861f00ae 0x380261ec6390be9 0x5040924c458f86) (w 0x1e440b580c10666 0x127c73c8440824b 0x3d6a199c5430ed6 0x17443b58ad1024a))) (q (q (w 0x12d419941258a86 0x26da63dc9a90667 0x173463d8131024a 0x3b6c22041258a86) (w 0x4943b58543093e 0x251a092c5430b9a 0x31ee09889b780b2 0x49463d8f5b1291)) (q (w 0x5ae2a185d102d6 0x5ac63fcad11291 0x2f3a092c12518f6 0x31fa0b5c76b084e) (w 0x4c43b587910282 0x17442e684a1034a 0x1882092c1250a86 0xd4465241418616))))) (q (q (q (q (w 0x1734199894698f7 0xc5a092c1250a86 0x16446b4433380ae 0x32e683d879c98ff) (w 0x9662ff82591d7d 0x1ff465ecdf5001d 0x164424383f31c16 0x335e2c88e3899a3)) (q (w 0x33de278871d0c4d 0x49268bc71d09e1 0x33843c64d398b16 0x357e004810c9aa7) (w 0x1e0a09bc701026d 0x1e82380c7810dfa 0x2c0a3c0c5730d4e 0x198c30247838a92))) (q (q (w 0x1b041ff861e9aff 0xd5c1a3901a9b17 0x1ece3d986cc9b3b 0x187a6d5c5932111) (w 0x26126eac5df0c8e 0x46f202bd0af00ae 0x1c847674ddb86ba 0x108e29184229c2f)) (q (w 0x4072715c72109e1 0x1d3a71ac3890eba 0x1c9c56088cd1796 0x232c3818eb09797) (w 0x248c3938d630efa 0x4c44c64bcb9796 0x23a43414e39931e 0x368c43a46839092)))) (q (q (q (w 0x39261a8803c9b47 0x1802758c3511575 0x45ec7074eb98c8e 0x3c761a9803c9e03) (w 0x1dfc7c1c75f1b31 0x3e0a7c2c5371a4e 0xd4c1de47618ec2 0x3e2e14f90449f07)) (q (w 0x383a7c6c0b9021d 0x29a43024fb38ace 0xb6416e81a90e1e 0x1644d04a6986a6) (w 0x168c6794fcb8262 0x3f3e3e88ede99e7 0x467a3a9c6590ea5 0x28ac3ce4ff58d0a))) (q (q (w 0x1c943ae8739202b 0x161e5178586a03b 0x1c023b3c5930ecd 0xf1c2f484dd0a3e) (w 0x1da43e08c2e8bd3 0x30be3558586945f 0x1a78bc5551e2d 0x40a615f80cd01a6)) (q (w 0x3f12816c4591501 0x3f160c4846d08e6 0x3042824c0cd2109 0x1a8470d4c118a9a) (w 0x183a838c29f20a7 0x379a711c6111c46 0x27e47a24de78a46 0x18847748bfaa0ff)))))))) (q (q (q (q (q (q (q (w 0x37fa842c64717be 0x15042e850898ede 0x2f2e3388bcaa133 0x3cba851c1091ee5) (w 0x1c943ae838916b2 0x3cbe2508bbc96b3 0x4072126c1090499 0x1dfa857c6310d42)) (q (w 0xd4c6f050b78a4e 0xa0c36650b9857e 0x3cea866c6230c3e 0x194c6f94f3b8c66) (w 0x436e03d814aa1af 0x219260ec0c91839 0xa8437150eb8cbe 0xb2439142a188fe))) (q (q (w 0xd848978a80a1eb 0x43e629e852b069a 0x364a87fc5911b25 0x64c64851018b16) (w 0xc640f982269923 0x3f567ea8864a20b 0x1a9c8e451078826 0x1c7403a445588aa)) (q (w 0x193434084d70dd2 0x220487c8926a22b 0x27e4338875d167a 0x23ec4858a19121a) (w 0x420c71050f99226 0x1f1c77d4e218bb6 0x175c2c68f929df7 0x3e4e3e385d11fca)))) (q (q (q (w 0x33922acc0610ab1 0x37da890c701145a 0x4342892c65307ea 0x2e5c82150d193f2) (w 0x2ec25cbcaa513f2 0x2a948684bb18336 0xa740c983c4a1a3 0x44a671b8c9ca24f)) (q (w 0x1c642228e4d0ea1 0x284626b84dd1422 0xd84295853d1501 0xffc4be434d869a) (w 0x77c2ed8bc09c9b 0x2e2e0ef8b8aa263 0x3aca8a8c031230d 0x31028a9cead07ae))) (q (q (w 0x167c7ad4c41853e 0x1cc41a98b46a2e3 0x45d614f8f82a2e7 0xb6c8bec70f124d) (w 0x2344467885b124a 0x461e39886711d12 0x12cc018802d09b1 0x11ac23784f6a313)) (q (w 0x2fae1ff8beaa31b 0x15348cdc5410855 0x34ca8d1d1512343 0x3040a551a58bb6) (w 0x144c09351a78172 0x144e25b8dfc824f 0xd861b086790e01 0x1d3a6fec5511e31))))) (q (q (q (q (w 0xdd40aa4ced99da 0x65c1e24375829a 0x6c48d251a986b2 0x46be2c58f5aa34b) (w 0x46de24687d10b99 0x29a275cc5df1d71 0x245c486885b13f2 0x473618d8756a37b)) (q (w 0x42728e8c59f06e5 0x152426b51df87f2 0x3ab438e8600a3c3 0x173a8f3c3d70cbe) (w 0x36c26b51e98aa2 0x199481151eb896e 0x177c7178dd4a3db 0x3b6422e879c9bab))) (q (q (w 0x32c0208a1914ea 0x378429e88750036 0x36d41df91731692 0x1d143ae82bf162e) (w 0x29d61ac87310712 0x3532717c1931da5 0x1f1c7664d4d8f92 0x47c64ad9120a3df)) (q (w 0x13ca8f9c2f51625 0x10a42b151f58612 0x119489251f7884a 0x26f64de90cd084a) (w 0x41128fcc7ab0fad 0x286c4fe51fb8712 0x256c72b8ed8a3fb 0x109c2aa8ea69caf)))) (q (q (q (w 0x47fe21a882a9d4f 0x3aa143c2870131 0x2c6a741c7411d06 0xd5c8ac5201871e) (w 0x24ac71a86a7068e 0x18e43a28389053e 0x48161c4820aa407 0x1752903c2850479)) (q (w 0x1d8c5e9520982da 0x222c446884b1b82 0xf9c55e8316911b 0x2af6308860f03ae) (w 0x77c3a28d151d05 0x345607588dd10ce 0x167c741cddd09e9 0x4242598f0d175e))) (q (q (w 0xe240ef8b64a417 0x21d25b2c6330e82 0x34a47bf520d9406 0x483e00480e49a53) (w 0x2c8e43388d71645 0x280a908c1090641 0x68c2eb52138ace 0x1bdc12e9206a42b)) (q (w 0x2eba37bc3310df2 0x101474352078212 0x30d661a8074a42f 0x1c1e49487071239) (w 0x24c2529c2c514a5 0x1d143ce89371646 0x22364468e229647 0x52a90ccac91432)))))) (q (q (q (q (q (w 0x64c481521b823a 0x2b7e3818adea43b 0x2f427985150e45 0x20bc59e521f8172) (w 0xa1e2398286a443 0x2b12208c41109b9 0x22f24adc72512b6 0x27fc4f848bd8aee)) (q (w 0x1186232846113e3 0x43aa6e2c3891b89 0x488e75683d70e3a 0x41d282dc38720b5) (w 0x41d63508ac91432 0x1c9439c882f18dd 0x28ae5158e5aa44b 0x2622021c0431c4d))) (q (q (w 0x377420949898aee 0x183a713cf0d07ae 0xa0c311522787ce 0x1b341fc85df0c92) (w 0x128477546c98d92 0x31162c98c44a453 0x3db2915d18d18e1 0x2042274f6d884a)) (q (w 0x168c69d408187aa 0x19147264d3b8d76 0x9360ce824c9c9b 0x3282916c40509e9) (w 0x40c189522f8712 0xfdc7ef523185a2 0xf5c5564fdf80c6 0x29ee53d86da955b)))) (q (q (q (w 0x3a919c0df140d 0x48d67788baf0172 0x483a91bc26d108d 0xbc28e520f801a) (w 0x1644215523989aa 0x318c83e523b8b16 0x1c9481c4c639cb6 0x384e3e08e12a073)) (q (w 0x1ee47cc82851001 0x48d45494f998ed2 0x173a83ec4b31d22 0x1f047cc523d8346) (w 0x49061c4900ca47f 0x1a84591870b1809 0x358a921c7490712 0x1b326b1c8cb13f2))) (q (q (w 0x34ac7915245850a 0x21a2924c3d9248f 0x1dfc2bf90730876 0x4064707879d0efa) (w 0x214442d8a191252 0x3a80cc75d0e86 0x492e05c80230092 0x3c6198825101e1)) (q (w 0x12ec086524d844e 0x493e2c984f11876 0x1cc45aa870f1bb5 0x27e448b885b1bb7) (w 0x125c2ac5251921a 0x379e3968de68ab3 0x1c841f390791ae1 0x41e608484f309ee))))) (q (q (q (q (w 0x1f9a00bc0170799 0x338a1c0c38b0702 0x4292671c1a30aa2 0x3a84215525387fa) (w 0x2bde25e8af6a4ab 0xc1c55b92450c41 0x495e16491c305da 0xb24176830b0fdd)) (q (w 0x300414283168fdf 0x31f492b4c0183f6 0xc5c23583310856 0x8e416485df0c46) (w 0x2fc25d84b70e32 0xbb292bc4bd0186 0x49661648331060e 0x17fc22292550d35))) (q (q (w 0xd9c17192558c02 0x8e42ef91c313ca 0x30c25d84b70e32 0x495c3104367897a) (w 0x177c05f836724b2 0x2fec63e842a86cf 0x1dcc311862108d6 0xb241b3872316a2)) (q (w 0x31f611c823b0bbe 0x2e44f282e724a9 0x1dcc19c8c7d0fde 0x1c8c19d876d066a) (w 0xb242ef823906ce 0x10a47518774866b 0x17344f089528673 0x43346c6833b8812)))) (q (q (q (w 0x14543b786cd0fa6 0x1c8c19c842b0a22 0xbc45be80db017e 0x17fc222825d0d12) (w 0x8f40e58fbb0c02 0xcd416485df03f6 0x17fc34492448673 0x1c8c11e82e70f62)) (q (w 0x2fc60083170626 0x11ac19a82c90172 0x177c19c86210c46 0x17fc12e82f086cf) (w 0x1dac215425d8396 0xcec4324511961e 0x382421385151fee 0x1c8c28887d30eea))) (q (q (w 0x300418d81030186 0x8f48dd912318a2 0x1884235836704ba 0x3419a83390c46) (w 0x494a12ec2c90bbe 0x3b9c12e800f0bbe 0x2e3c007425d8bbe 0x429219ac00f039e)) (q (w 0x12e45a04339880a 0xd9e24d91b28677 0x972019c0dd0065 0x1dc45f2425d8c92) (w 0x1dd421486cc8a23 0x1ec60858c3e8eeb 0x2caa3f7c34119c9 0x2d061648b7b193e))))))) (q (q (q (q (q (q (w 0x2f964a381311291 0x17f2600c9f91611 0x1524907437386e6 0x31f625a84d909aa) (w 0x43ca704c7c71f55 0x872852c4ab0a4e 0x142413386d50876 0x1d3c6378b9308ba)) (q (w 0x24a464d879d077a 0x216c50c8877121a 0x1c9439c8851154a 0x87236ac3530eba) (w 0x99c369845d0a12 0x1ce41de8c9b0f3a 0x242c50c891710fe 0x31bc3ae8b930876))) (q (q (w 0x24344fc872506a6 0x147c0649114a1e7 0x24bc42d90d105b2 0x252c2b789e9126e) (w 0x445639887430fa2 0x8c03a871d09b1 0x106425186e900da 0x46a2891c64f0826)) (q (w 0x125420e51b3853a 0x3b8a922c3d12387 0x10ec10752558fa2 0x1c94912877d0d62) (w 0x1dfc284875d0e72 0x27e448b887f0eba 0x1d3c4858a19121a 0x418c22e87250e72)))) (q (q (q (w 0x191c6ea420fa03a 0x1fe60d187f88d63 0x1d6c3858ed70f79 0xef4123877c9bab) (w 0x9c4707525786ae 0x28b463752599cca 0x28b61c48359077a 0x97a4c1c9832301)) (q (w 0xa143d9425f8c96 0x46063e28ede8f67 0xca2903c595240d 0x1f3471b43298aae) (w 0x37e63e68df89c6f 0x44024bec64512f9 0x68479751018972 0x44a63e691289e5f))) (q (q (w 0x40ca230c5a308c1 0x1d2c40150338e5e 0x320e2a38c829007 0x17e27aec7471eb9) (w 0x16a47e245f98f7e 0x3a9e0058ea69f8b 0x27c237bc0f10ded 0x1c5c28849f18b46)) (q (w 0x58e32d81628a23 0x4492842c5df2109 0x1cc48685125884a 0x1c1e3a48706a1a3) (w 0x41d28d2c62f2349 0x45144a950758e82 0x243e39d890ea28b 0x44c25cbc72d172d))))) (q (q (q (q (w 0x1d2402151318c5e 0x218631788608087 0x2d6287cc63721f1 0x463c1bb4b598e72) (w 0x1c60c7807086ef 0x7a20c7caa514cd 0x1d1c26d41e98e96 0x299e24f8d4c89b7)) (q (w 0x463e86e819f127d 0x341e3e4876f1a0d 0x10aa92dcab71915 0x18827a5c9571e96) (w 0x497638b8b5104ee 0xd7481c824b15f1 0x27e448b885b0e4a 0xf4c215525f921a))) (q (q (w 0x477c726901724c3 0x312e11b8c4aa4c7 0x49963af85090efd 0x499e2c987c31f31) (w 0x113a906d20d1fcd 0x1d745d6444f8d1e 0x35066a08210a4d3 0x293a772c6491dc9)) (q (w 0x25f2527c5df0c92 0x3c21588650806 0x13642898449096a 0x1562201c5df09ba) (w 0xe24591455980fa 0x286466086f292fb 0x2d4c43a86290cde 0x1c943ae83bf1942)))) (q (q (q (w 0x3c8606c8f209983 0x3b4a935c6591de9 0x480c9344ed3832e 0x175c60d9020a407) (w 0x49b663f842a9837 0x1c7c167909b0479 0x42662c79098859f 0x356c68bc3f91a2d)) (q (w 0x49be23085d4a137 0x236443389332265 0x2d22899c38911ba 0x199c77a5271857e) (w 0x188434f8dc4a4e7 0x490c337883aa4eb 0x1a840ef8745053e 0x1a8468a483b8c66))) (q (q (w 0x104c2218df6a487 0x31963198c64a4ef 0x43ac0058427097d 0x43ae32f871d1d66) (w 0x2f1a93cc5511d31 0xc64657527b87c6 0x2b244f94caf8592 0x27ce48b890b10ce)) (q (w 0x147293ecf171bb9 0x39e228ec11f0a8a 0x82293fc4b50a82 0x842104c86710fe) (w 0x389426d5281853e 0x1f1435a8c3489b7 0x3f347fb9046986b 0x411e16483129f9b)))))) (q (q (q (q (q (w 0x1cfc3a78ac31c5d 0xfdc20d4ac3870e 0x18b42ed8d46a507 0x6a45f34d478e4e) (w 0x19c417682ef0682 0x19f4124903897cf 0x4962124c9f91196 0x1f2474b52858ade)) (q (w 0x4a2615191a8a50f 0x37aa422c845198d 0x194c7394cc787fa 0x1a940ed86109bd7) (w 0x3b867708ce49ce7 0x379e3388de719bd 0x39621efc3df09b9 0x3144735528b863a))) (q (q (w 0x3a7e1588e9e98a3 0x28b260cc19f1831 0x1072516c72f0a76 0x1d42946c3db00d2) (w 0x21fc920528f8fae 0x393c7595241926e 0x19646e44e4f8e3a 0x49069208bb48cb3)) (q (w 0x247a948c3891ea5 0x12942e7491f80f6 0x8f45a88b30a527 0x4a5680d91829663) (w 0x1f9a94bc07d015d 0x22141e75299870a 0x34fc6d782f6a537 0x219c1c481df0c6a)))) (q (q (q (w 0x154491e4d3f922e 0x166c0cf91e8a47b 0xe1c0c98ac6a53b 0x10a4844529f8e7e) (w 0x2b363e78acca113 0x764433883d1a81 0x442e2cb910a9a83 0x3c56068835f1e29)) (q (w 0x2d7a22cc4590c1d 0x43fc2154b5f886a 0xe4c42050ffa202 0x42321c9c765058a) (w 0x1f3c56948418d6a 0x3bc07a87dc95a7 0x2d24846cde10036 0x4a861c382bf22e6))) (q (q (w 0x35467583852101 0x6ec4168829101a 0x15245d3480d8036 0x2a0414a8d86905b) (w 0x216c1048af8974f 0x2f5e5eb8cfa8413 0x2f4a675d22d001d 0xde44a14c0f981e)) (q (w 0x294e1638a5286f3 0x2882840c59d2111 0x3c4c0074a2181be 0x14762c7851ca547) (w 0x2a822c7c101175d 0x4a960078e991a26 0x163e2598a5f0b1e 0x1ab40f18d4504e9))))) (q (q (q (q (w 0x9d26a2c39704d6 0x9ac35681e31a6a 0x484545426b872e 0x1372090c76f0b3a) (w 0x9d628f87791902 0x2bba1cbc59d1eb5 0x1cac78a835f0a76 0x9be2a6826e95df)) (q (w 0x441a640c3f70825 0xb0c4354f158bbe 0x3d6e2c9925a90d7 0x1a72417c82f2071) (w 0xfe46fa525b8892 0x1a642b252a78c9e 0x24f263fc59118fe 0xd7c41752a986be))) (q (q (w 0xfcc63f52ab8e56 0x26ca63fc4250852 0x2522956c73d0e76 0x4ac64a392af89fa) (w 0x3a0284ec3f52139 0x187461352b38cb6 0x8dc34e461d83fe 0x4ad68d7842a984f)) (q (w 0x377295bccd11a56 0x4ae60818bf1235e 0x269295dc58b1d2d 0xb6295ec9b309fa) (w 0x40e61ae90390496 0xe6e1ca839b1501 0x4afe8f59151001d 0x26ba960c501128d)))) (q (q (q (w 0x14cc81e4fcb9f96 0x4b0e7b18c1ea07b 0x4b0c962c321183d 0xb9c1718154a587) (w 0x1a6c22484451d72 0x2c4496152c7889a 0x100c7304b11983e 0x47941eb8ee705ce)) (q (w 0x100e60f86470bbe 0x3eca961ca9b0855 0x252416d8d290e12 0x24bc4948da110b6) (w 0xd4c39890d118de 0xb627d9cf1d127e 0xce406489492032 0x2e7c25a8d6509ae))) (q (q (w 0x14dc4a3893d06e6 0x24fc7d9851f0a5e 0xd4c39889571e3a 0xc40d4825d1286) (w 0x3afc11f85df0bfe 0x4a2c77186e70bfa 0x9747eb86b712aa 0x191c2ef80750d3e)) (q (w 0xf8c2248e608dcf 0x191c2ef918b15ea 0x2bd62ef8b9d001e 0x177c1fc83db220d) (w 0x43ac0e68b309f67 0x177c1ed8ee51f66 0x191c8dd928b04ba 0x12f493090ea839b))))))))) (q (q (q (q (q (q (q (q (w 0x3c16887fd1ffa 0x1eac12e8af5039a 0x3c9c2ef80750f4a 0x1b9c2d98ee30fae) (w 0x177c929928b0c8e 0x12f474741cd8c8e 0x30c45546e78ede 0x1a5455b8b3103a2)) (q (w 0x10ac1e98e611d72 0x177c79391bb0dce 0x30e168825d0c8e 0x2f9234ac69b1d7d) (w 0xf6c77280251d6e 0x1a6e2ef81cd0c8e 0x1a6c0078e4517c9 0x177c3239253039a))) (q (q (w 0x4a2c2e1469b9622 0x191c2ef825d0d36 0x3a3a0e6cb11039a 0xce46b282d10976) (w 0x2d722e1c6470bbe 0x9475b469b8b42 0x974730825b03a2 0x34e2373c6471d72)) (q (w 0x8dc34a48ab8f9a 0x3ff419d8bfb1663 0x2f7c1ff84ed0856 0x3b8c60f83050616) (w 0x50412e86470bbe 0x177c69583e1183e 0x356a0a0c6e70c8e 0x2fea182c5df0c8e)))) (q (q (q (w 0x170c11b8ce10f4a 0x191c2ef85ff1d7e 0x2fea1f0cee304ba 0x3ba434a90cd046e) (w 0xf84222894b0f9a 0x5041828ee3231a 0x97432385df0dce 0x31a20a0cb11039a)) (q (w 0x255c49f8b2f053e 0x2524182c9511282 0x62c30e80af031a 0x1c8c25f80c50016) (w 0x10a4237847315ea 0x1dd47348303060e 0x2fec84286cd1c3e 0x1a5411b823904aa))) (q (q (w 0x177c3e68955089a 0x3b8c12e8647183e 0x26bc01587d684ab 0x956222825487c3) (w 0x267c4b0829f14f1 0x68c18289b512f6 0x18740c580af031a 0x11cc57a8723018a)) (q (w 0x39a4181830708de 0x42143668e1f0eea 0xc411b823917f6 0x465c2ff8ebf04b2) (w 0xf843e6895504aa 0x191c60f8ee30bbe 0x2e4a062c25d1286 0x1f1c4a5418b8e1e))))) (q (q (q (q (w 0x2cc2062cee3018a 0x30c1f08bfb0f9a 0x1541e983db001e 0x177c062830b17be) (w 0x307c771864704ba 0x177c7e988648187 0x96c0e880250c8e 0x31675c825d1cc2)) (q (w 0x95601587cd135d 0x24e449d8c91127d 0x67c0d182599282 0x145406385cf01d2) (w 0x2bdc25e8e8f0a36 0xfd4204800f0856 0x177c1eb83d307b6 0xc0c1f089551292))) (q (q (w 0x38c435881ff0616 0x31406186210c3e 0x177c7718c1f04aa 0x7340a0825d0c8e) (w 0x143c74740c39622 0x3f3c4a540c58ee6 0x4a2c0e680c30283 0x95c11440c39622)) (q (w 0x32413a41cd84a2 0x6c44658ccd1e5a 0x3a64790800e84a3 0x1a0425a8f9484ab) (w 0x95e070855109ae 0x48b213ac2d50641 0x3a4c4a04107820e 0xd5c424430382ca)))) (q (q (q (w 0xc0c5898c02860b 0xb72181c0c3129a 0x16548a1418b8316 0xc0c8e7895487c3) (w 0x6c455289068607 0x111428f8b96888b 0xc0e1818950889b 0x33aa239c3a71841)) (q (w 0x425c74884bd9a56 0xac4aa44bf8aba 0x13b64a689491d26 0x402a287c1651281) (w 0x13b428745158cde 0xc6c4a189510186 0x41ac10c44ed928a 0x20dc67283c3166e))) (q (q (w 0xa7c31c81b110ee 0x170e2ae8a928a1f 0x3342ffc93d128e 0x17fa30ec0c90196) (w 0x17fe06480cf01a6 0xf1c5e384cd128d 0xfe44de46218192 0x37442e186958ca6)) (q (w 0x25541a08351127a 0x23f4358c94d1d26 0x23c42f8866f0bb2 0x181c28788cb0c42) (w 0x250c0d8873509da 0x30c4a686390636 0x5944a2894112a2 0x9a40f5450f8192)))))) (q (q (q (q (q (w 0x9a614f88b11316 0x9a41a08dd10d29 0x1fa43ee88330982 0x25542ff861d0c0e) (w 0x2544061894d1d26 0x250c27681651282 0x251428781990636 0x28e434a42698e22)) (q (w 0xf1c5e386218ca6 0x2cdc01c82188dcf 0x6c435888fd106e 0x1ac614f894d0c72) (w 0x234441e845f0431 0x1b9c35882690be2 0xa7c31c81b10e6a 0x25542ff861d0192))) (q (q (w 0x2544061894d1d26 0x250c27681651282 0x2514287819b0636 0x223c764864284d3) (w 0x17c638f871d22be 0x2534749895504d2 0x250c4a089510186 0x66c49c91d50192)) (q (w 0x13b4287813d2422 0x9a60b289450636 0x2cdc10c803908bd 0x1b9c61e88d1107a) (w 0x4844134866f0be2 0x47540cd813d1272 0x32430e85ff0a1e 0x18e40d8873509da)))) (q (q (q (w 0x25347498955053e 0x5944a089510186 0x9a64a2831b1286 0x143e8ea8eb11279) (w 0x24fa25fc4b3097d 0x4244ab86252362 0xfe452b8a390616 0x12fc310871d0ca6)) (q (w 0xa7c4aa82690a1e 0x30c4a0894d1d26 0xc6c4a1895102ca 0x59660184ed128a) (w 0xb041a183831315 0x232c4fc900284d3 0x52a18dc6710e5a 0x1c7452b44bf824e))) (q (q (w 0xc0c0b2894a89db 0xc0e8e6894282cb 0x2502287caeb18dd 0x3f3c0b245f1863a) (w 0x19bc58245ff9296 0x24a46378b930a3e 0x127c552885b10ee 0x55230ec3530eba)) (q (w 0x194115462196de 0x1b9e61386f28d63 0x36841a990d1125d 0x25044a689490362) (w 0x1dd676f81648ee7 0x18923d2caa11d21 0x37aa3eec6b707fe 0x3a84550483387aa))))) (q (q (q (q (w 0x223e5108e990e3a 0x5944a2864d2399 0x234627d89489163 0x1c247804907928e) (w 0x13dc16d871d0ace 0x6c442d8a1914ae 0x2504494891d0212 0x14bc4a6877f127e)) (q (w 0x30c3ae8f1d06a6 0x25142ff81650c9a 0x1f2c4aa873707f2 0x251430481650eea) (w 0x3a4b0c8b11286 0xce421586e91066 0x13dc38e85a500ea 0x25c40848a5722e2))) (q (q (w 0x2fc44b089ab1e3a 0x17fc326890707f2 0x5943ba87cb128a 0x448a19cc8b11286) (w 0x17fc1fc92172492 0x19343ab831d0eea 0x2524419c94502ca 0x223c00749078672)) (q (w 0x24e449e90bd173e 0x21dc4948bb115e6 0xc744a08aa510b6 0x3c7449f83530eae) (w 0x250c3ba87cb12aa 0x193419c85ff1162 0x1dca447c94502ca 0x136428f871d22f6)))) (q (q (q (w 0x20cc2ff80c309ba 0xd4c44782d90192 0x214c3ba87cb12aa 0xce43ab831d1282) (w 0x250c4a281650c9a 0x3c446bd47739162 0x12dc07f8b9f018e 0x13a43b983d9001e)) (q (w 0xb6482180c9057a 0x445449f837d111e 0x25044298f1d06a6 0xc744838955129a) (w 0x22c44a183390eae 0x17fc2d9864d0186 0x5943ba87cb128a 0x31e6958a568187))) (q (q (w 0x1dd43e280c312ad 0x1ba470f40c382ca 0x435c141804b0836 0x177c06182f517be) (w 0xc7614f8bba82cb 0x10aa19cc5572429 0x18400745ffa38e 0xafc56c477380ce)) (q (w 0x20ce011800e8eeb 0x1cb446589f916d9 0x3bfc3de48538ce2 0x10ac55083de911f) (w 0x1b042d4888e87bf 0x22c61a98f06911f 0x2032483d18112a1 0xa6c1db829503d2))))))) (q (q (q (q (q (q (w 0xdf444743b790ce 0x1e0c57d8f830856 0x181c0cc91d5076e 0xb6c4a38655040e) (w 0x241c43f90df127e 0xb7406482d510ce 0xd4c15f873110b6 0x3f7417e480d8186)) (q (w 0x210c49c80f300d6 0xe141bf828b0546 0x43dc40683bf078a 0x1d2c32a91e5129a) (w 0x219c43f8947120e 0xb7416d801b0352 0xd4c15f873110b6 0x253217ec9570186))) (q (q (w 0x241c3378671142e 0x4a82406c94712ae 0x4f47e189430e62 0x223e061874b127e) (w 0x1064312843d0835 0xff403181f7087b 0x147c29b893d04aa 0x223a1fec655128e)) (q (w 0x14dc1fe893d1606 0x24a44068f450a3e 0x3f0c4a1835305fa 0x31ba17ec9470f2e) (w 0x21fc4fc83bf0b7e 0xe245da8937125e 0x1cc4061890712ae 0xff618f894306a6)))) (q (q (q (w 0x3c2cf8a9f1e41 0x41c3ee87a51a52 0x2d1449f81d7127a 0x1d741c4803d0b56) (w 0x2524259918112ae 0x30c398835307fa 0xc7c4a189470caa 0x40944aa43fd8da2)) (q (w 0x292c2e143fd87fa 0x6c06587e08b87 0x3ea23f0c2411692 0x28645d787e10ace) (w 0x378443a80ed0082 0x24f48ea8f53162e 0xf449f81070b86 0x1d144a484b3057e))) (q (q (w 0x33fa3f0c0c30712 0x24fc17d869f103a 0x101408380ed0c4a 0x24f42e1922d1df2) (w 0x1d141c487e106a2 0x25242598a3912ae 0x250c15f89470056 0x2c2454941078186)) (q (w 0x1c0c43b80c913f2 0x65495083bf1692 0x10161a98731057e 0x10123f0c5a71a51) (w 0x1e943f0893f070e 0x12cc76880c3127a 0x3b41cb4405928e 0x1c0c06488df1af6))))) (q (q (q (q (w 0xafc1c38b451692 0x12cc1a987310b66 0x1ac23d2c1990252 0x4a241e289390516) (w 0x19c47a2892910fe 0x97c8c48619129a 0x24fc2d387e109e2 0x101429b81990f4a)) (q (w 0x12cc3a887d70f2e 0x16cc4a380c31292 0x2544083895506a6 0xc7c4a1865507fa) (w 0x101417e928e880b 0x16cc1fe810712aa 0x49d2083c31f0caa 0x2c3448e81d71432))) (q (q (w 0xb6a17ec75d18de 0xefc1de8139076e 0xede15f887f10b6 0x3b642ee8677209d) (w 0x24dc38a8d230efa 0x1c7417e83b71252 0x1cc415f8607094e 0xe2454c875d0e8a)) (q (w 0x139c77e43b786a6 0x24742ec88671202 0x31bc17e8e571252 0xedc26b851f0aa2) (w 0x1d743a28731057e 0xd4c1c48a990192 0x3b3c8cd43b79286 0x25242598beb1526)))) (q (q (q (w 0xe2454c80c9076e 0x25444aa895706a6 0x3f3c3a887cd0f8e 0x251c4a181071296) (w 0x195410380c3063e 0x44340f441079e82 0xede26582fc83d3 0xff64a58fcf12a1)) (q (w 0x2edc42f84cb20fd 0x10161a9872f21e2 0xd4c3ae838903d1 0x44e20f4c87f0e96) (w 0x255c3e38f931c76 0xb748c7893f03d2 0x24a448e885b1432 0x1cbc10386071e8a))) (q (q (w 0x250c2028353057e 0x24fa0f4c0c3020e 0x24a469189571df6 0x147c26582dd10b6) (w 0x41c397840503d2 0x250c1a980c3057e 0x455c4a4893d0ce2 0xff44a581070ce2)) (q (w 0x7a64a180c3057e 0x19544a685df076d 0xd4c06182bf0e5e 0xede083894312ae) (w 0x255c1db83891531 0xede4a183530186 0xedc3e38ee31299 0x3f0c1fe894b03d2)))))) (q (q (q (q (q (w 0x7a45f2895483d3 0x40a20f4c1070982 0x23440f443b78082 0x207477e41e9820e) (w 0x13d42b380ed0f42 0x1a7c1fec38909e2 0x219c1db8efc880b 0x16ac01e8c6f1252)) (q (w 0xd4c39b87450712 0xbec1db82f8894f 0xefc0ca83b7857e 0x2532273c87f10ce) (w 0x13d633786711cbe 0x30c1fc84050c49 0x3b40eb8dd8880b 0x8722eecefd1652))) (q (q (w 0x1c74202461988ba 0x30c2d5807503ae 0x7a47e189430caa 0x16ac939894a8b57) (w 0x31ba2d5d02512aa 0x216c4fc82dd0996 0x1a7c6e28937125e 0x25541a9875d0b56)) (q (w 0x250c39b82bf204a 0x16ae08380c31f86 0xd8c34a8f2b001d 0xfe41fe871d0976) (w 0x3f0c4a184c10186 0x41c0f487970b56 0x118c687810c86c7 0x37bc76a841b0016)))) (q (q (q (w 0x295c27881f70446 0x39bc38e83f9080a 0x3f6c7a0894b00ea 0x130432a80c305ea) (w 0x41c0f48fc31286 0x44b203ac3630d3e 0x131417e8c6f0bb2 0xd4c3ae8a990996)) (q (w 0x16ac4a8807512aa 0xafc32a87450712 0x3f0c4a181070e6e 0x88c31240758186) (w 0x13c421587ab1546 0x3d0476883f91c5a 0x255c32a871d0ea2 0x300a083c1e900ea))) (q (q (w 0x38b42158aa30446 0x41c6c583f90dfe 0x19540f4807512ae 0x255c1ac8e3480eb) (w 0x194c12b8ee9127a 0x30c4a68e931286 0x25047e78951053e 0x100c190410780ea)) (q (w 0x473c4aa8107183e 0x41e03a80c305ea 0xbd460a8bfb02c9 0x3b8c32385df0186) (w 0x10ac28b85ce82cb 0x44e41e98409029e 0x2cb46f98e6107ea 0x59411b91d7258e))))) (q (q (q (q (w 0x177c03a80c305ea 0x59660f86d10c8e 0x67c12c8ef31291 0x1b442ef82f50346) (w 0x30c1ac893d00ea 0xd044a5879702ca 0xd6449e83531286 0x3ba44ab41e992aa)) (q (w 0x7a6323894b03d2 0x67c27a82e302c9 0x11f44fc893f0efa 0x415c49e887510ee) (w 0x45141c4875d145a 0x3d1c19087c71292 0xa7c0f48c031db6 0x250406182f50e9a))) (q (q (w 0x251c4aa872f00ea 0x191c2f1894b020e 0x59492a895082cb 0x47bc4ab41659296) (w 0xa7c0618e3503d3 0x95e03a894112a2 0x9661c483850d65 0x159c78b8f890b9d)) (q (w 0x449477489571db2 0x9641e1818d0ca6 0xc7482a847708ae 0x181c43b88f7125e) (w 0x18e4338829f0186 0xd5c03a894112a2 0x95c1ac893d068e 0x41c0b2894d0282)))) (q (q (q (w 0x480a12bc9551296 0x1d141c4892b0d52 0x27e40f48639053e 0x25340a0895104ae) (w 0x2504061895502ca 0x252c083894700ea 0xbec52982f6820f 0x252c8e781068283)) (q (w 0xa344c5867e820f 0x21a410e88e70466 0x1e74284843b08ba 0x24dc6378b931db2) (w 0x1d143ae82091252 0x5963988353057e 0x216c6a0880303f9 0x1d2c0d882bf10ce))) (q (q (w 0x14dc72a84d683d3 0x7f64a484b30a3e 0x30c17a82d52589 0x474c4a3421d80ea) (w 0x8744a1840304af 0x25243bb81070b66 0xbc40d48bc0843b 0x189438f85d903ae)) (q (w 0xb8e1fa8ea30d82 0x4f217ec4b523c1 0xd045b78cc9227e 0x10ac75182e30e2e) (w 0x251c0708afb05fa 0x19c43968639053e 0x3322171ce931286 0xd8e49e91d506b2)))))))) (q (q (q (q (q (q (q (w 0x13ec3a882e30fad 0x1b443bb85b30ca6 0x1d44a0894d06c6 0x17a418d42e3820e) (w 0xd8e4fc86711ac6 0x8764a4821d05c5 0x3843bd851f0d01 0x24bc49e84a313f2)) (q (w 0x2ed41908b451272 0x300c1c4875d2482 0x13ec8c0894712ae 0x30c17a8941020e) (w 0x8744a8894900ea 0x29c0d342e38e5a 0x30d437886ef02e2 0x16cc3e286b5188e))) (q (q (w 0x17fa053c64d020e 0x2e1c57d82fd03ae 0x219c4a380e1127e 0x13ec4a1893d033a) (w 0x5945a28939126e 0xe243ae9241176a 0x41c30380a712ae 0x254403a80c31282)) (q (w 0x4440708dde814f 0x3a5415e89470682 0x3e458e84fb077e 0x2d1449e893f027a) (w 0x219c43f83890eba 0x1bca088cbb5126e 0x10ac35b91c70442 0x300c2518afb198e)))) (q (q (q (w 0x193406182f5105a 0xaac6ac417181c2 0x19340b88b6f0d72 0x24f4920893912a2) (w 0x250c088875d168a 0x181c4a0838902ca 0x1d4083866f014e 0x41c2d982570186)) (q (w 0x29c8c08956814f 0x25242f1872d05c6 0x100a053c21d12a2 0x41c2d982570eee) (w 0x255c1c481651286 0x29c4a685df1fae 0x25044a4821d12a2 0x29e03a80c30c0e))) (q (q (w 0x255a088cc3318b9 0x30c1be8389186a 0x2e4a0b8c64d020e 0x29a0d3c72d15fe) (w 0x1d406182f51e8e 0x1c7467c87d6843b 0xbd477983f91d9a 0x41c2d980750186)) (q (w 0x95e49f80a70eee 0x251a10ec21d1299 0x41520fec52f03fa 0xaae33886391bce) (w 0x1c7427891f90c49 0x3bcc1fc8ecd03ae 0x250414f8bb90ca6 0x1ddc03a85b305ea))))) (q (q (q (q (w 0x6540618387014e 0x3bca12bc10704ae 0xb8e06182f509da 0x1d412b840381da) (w 0x3db212bc951014e 0x1c7400784f10202 0x3b2c6638df51bee 0x128c77983f905c6)) (q (w 0x16cc17a900d1272 0x178c0b881070186 0x29c12b864d1282 0xbda202c4c100ea) (w 0x423c47981d90806 0x1d143ae879d013e 0x5c436880c30c0e 0x28644fa80751282))) (q (q (w 0x21dc4fc8d4310ea 0x137c12b81fd0e5a 0x255a04fc107014e 0x95c202809f1d96) (w 0x8843738c2a83fb 0x1f742488ec91df2 0x3b3c17e842b0d6e 0x403449e893901c2)) (q (w 0x255c3ae809f168a 0x251c8c087570966 0x1d417a894103fa 0x29c08387770186) (w 0x178c12b81710c9a 0x5944a0409f8e5a 0x27c4a186d10c0e 0x30c03a825702e2)))) (q (q (q (w 0x29e8c08256813f 0x874053809f12ad 0xb2c062842a813f 0x28241f5823d1a36) (w 0x28cc36183211f76 0x39bc79387690f7e 0x25344aa85df0c8e 0x41c03a80c305ea)) (q (w 0x177c58740a7813e 0x31604f89550c8e 0x30c17a8f4717c9 0xf5c04f895500ea) (w 0x2f9425a8fcc82cb 0x10a43668f4723ae 0x30c03a87cb05ea 0x1e1c75c81071cde))) (q (q (w 0x59473086931dc6 0x105a0b8c09f12aa 0x11948c28df30096 0x5c421586c508d6) (w 0x3b8c3e580c502ca 0x25542ef86471cde 0x1d408382f5129a 0x29e06180a7013e)) (q (w 0x421a062c7bf1f31 0x1c2c37185ed08f6 0x298c66190410dfa 0x286446588fb19ba) (w 0x21dc43d86a90d4e 0xa7c1e18d9b10ea 0x25220b2c3890e8a 0x5942b3856f1b52)))))) (q (q (q (q (q (w 0x2544271863923aa 0x41c17a89410642 0x29c2f180c300ea 0x255c8f686530eae) (w 0x27c4aa8ecd0f7e 0x27e04f895482e3 0x194c03a82f51789 0x53a0fec0c305aa)) (q (w 0x2aac0bb8643165a 0x475409e836f1a26 0x13c42b38165031a 0xfe417186390e3a) (w 0x25045f289511de6 0x28e40fe89571286 0x194c0b8809f204a 0xbd403a8107014e))) (q (q (w 0xeac0c340758186 0x2dbc86d409f811e 0x35c08d809f15da 0x52c03d8aec814f) (w 0x3e546fa40c3813e 0x5c61a09120820f 0x5de02480530879 0x16c20fec2fd0855)) (q (w 0x3ee210ec5cd1832 0x88668680e322a2 0x49a212bc1a31835 0xb8e3ae8927069a) (w 0x346c3c8850d0855 0x2c1a190c7690f7e 0xd0c5a4434da0de 0xfae716842a8757)))) (q (q (q (w 0x100e478842f0dc5 0x216c4678929034d 0xd4c39882db10ae 0x10161c390b8834f) (w 0x1f1c7c991bf2271 0x1184904918c8813 0x105e2c98c450ece 0x2fe221ec66b1dd1)) (q (w 0x37fc3da842508ca 0xc7c4a14457a112 0x118650d8d22863f 0x40ec4a7447da0c2) (w 0x31bc09982dc898b 0xd6439882bf14ea 0x13d653e894289db 0x11f44ab45ab86a6))) (q (q (w 0x25144a7928b129a 0x25542b3843d00ea 0x18244a245b192a2 0x25542d585b08bd3) (w 0x16c62308ed88b57 0x358c16e84d10e01 0x17fe3988aa513f2 0x16c61a985b112ad)) (q (w 0x16c4321c74d2289 0x25544a885ab09ea 0x13d4262843d0ace 0x16ac4a8895500ea) (w 0x16c66858bce8b57 0xeee93983bb0b55 0x9f411b869d1d01 0x127c6fb8b4f15ba))))) (q (q (q (q (w 0x253c81d84f48b57 0x3f6c4aa85e900ea 0xd4c58d44f58cd6 0x3f6c4a389550e5e) (w 0x255453a893c8c8f 0x147c323854f0aa2 0x3d8c2e689430712 0x2f6424f8a45031a)) (q (w 0x13d44a887d12396 0x36921ddc66b0776 0x255a27ac5db0c56 0x3c821ddc43d0776) (w 0x45f42ff443d8aa2 0x13ca2ffc67113f2 0x2d22323c4bb0202 0x1072326c2bf0712))) (q (q (w 0x194e1eb927f1f2a 0x19562158f952505 0x12541e9820d1b79 0x247423d9218841b) (w 0x19c43158bad144a 0x1d742ed87410d42 0x16dc53d888c8d03 0x418482586810a66)) (q (w 0x1d7431585db0e82 0x3032340c6a10ce2 0x19d614d8675036a 0x1a4e3a091371651) (w 0x1a566ee85a52455 0x4a6234ec1df1881 0x48e426b46b186fe 0x41da362c76b0a8e)))) (q (q (q (w 0x1b3649b88dd0e82 0x4222373c4b31e69 0x3482378c0750b1a 0x286c93446ff8c56) (w 0x34ca340c72d0d02 0x5aa38ac3cb036e 0x1d6c5b3416b8a8e 0x250a3c3c7b50dea)) (q (w 0x16a48f147a5998a 0x1f1638c84d88f57 0x3b02063d2a7018d 0x3e542e747dd8c9e) (w 0x13da401d27f0fc3 0x405c083480d8202 0x215e3278a66905b 0x3b3c40b8bef001d))) (q (q (w 0x12440a48178966 0x399c1e8881709aa 0x38b42598d090856 0x245c89a890a902b) (w 0x250a40bc7450712 0x3844a1488da04e 0x233e2c891b6911f 0x1eda46fc49915a5)) (q (w 0x3252473c6bd1e4a 0x2f9c4a148f18b4e 0x1fc639887f09203 0x250a483cb7f1285) (w 0x3c405442cd859a 0x3843104187830e 0x6643878b4881c3 0x18863988351168a))))))) (q (q (q (q (q (w 0x24ae05f80b918bd 0x250a1b5c36b1285 0x6f44a141c98392 0xb4e16a82d2837b) (w 0x250a175c2eb1285 0x278c4a142ef85de 0x25c64f2894292c3 0x250a176c2ed1285)) (q (w 0xbcc4a142f185e2 0x25ee50e894285e7 0x3924c5c9e71285 0x3744a140e585aa) (w 0x35e06b894281bb 0x250a06dc0db1285 0x38c4a142e585ca 0xb9e173894281c7))) (q (q (w 0x250a0e1c1c31285 0xb244a143198632 0xb2e16589428593 0x250a1b2c3651285) (w 0x72c4a141c5838a 0x73e0e789428397 0xc8a193c2d5064d 0xb540e8432385aa)) (q (w 0x75616a81d483a3 0x250a1b7c36f1285 0x28d44a1436d86da 0x26f655a8942935f) (w 0x250a4f1cb631285 0x2cec4a149e596fa 0x285e5b7894293cf 0x250a50dcb6b1285)))) (q (q (q (w 0x2f444a14a1d984a 0x28965bd89429443 0x250a519cbb31285 0x2cac4a14a099412) (w 0x29166298942946b 0x250a525cc551285 0x30e44a14a53989a 0x29ee682894294cf)) (q (w 0x250a53ecce71285 0x365c4a1492d925a 0x2a7e6c089429533 0x250a551cd311285) (w 0x2a244a14a239446 0x2ad670c89429513 0x250a238c4711285 0x377c4a14ad39996))) (q (q (w 0x2b766e7894295b3 0x250a57acd2d1285 0x2de44a14aff9bd2 0x2c165b489429607) (w 0x3aca587ce851285 0x378c4a14b1185aa 0x2c6e7bb8942962f 0x250a580cb011285)) (q (w 0x3fdc4a14b2b9efa 0x2cee7ba89429663 0x250a53fca7f1285 0xb540744b4f9956) (w 0x25e64bc894281d3 0x220a44cc8991285 0x41744a1488385aa 0x2d8e62c894296bb))))) (q (q (q (w 0x250a56dcadb1285 0xb5486e4b679f46 0x1906320894296d3 0x250a5b5d0fd1285) (w 0x446c4a14aed95da 0x2dbe877894296db 0x250a546ca8d1285 0x133c4a14a85950a)) (q (w 0x2de68cc8942899f 0xdda5bdcee71285 0x58c4a1437785aa 0x2df66e5894282c7) (w 0x250a5bfc2d52369 0xb547f1435b86b6 0x2ece67a8942975b 0x250a2fcc5f91285))) (q (w 0xb540154bb59f56 0x2ede16a8dd28057 0x250a271c4e31285 0xb541ba4bc5a3d6) (w 0x2f4687a894286eb 0x250a5efd1051285 0x2a1c4a145138a26 0x2f9e16a91f0950f)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,51509978373943148108789027979674042372),(9,10920940892388331790341),(11,1459212463857246217),(16,596749970605233053198351302801),(21,139103723774005),(23,108312298430598),(25,59244043621148172366184581),(29,1044958821762605192),(30,572010483016966175),(31,11363716799951167463444),(33,886458763716739102561779728391),(43,1148550411634647175),(44,139102516093015),(56,5760432131980570209328342092644369),(58,2040039),(63,38083487868852574695555102),(64,8707854109071897763973),(65,8191210137328704143390),(67,106389051217826614702506001),(68,16175022289),(69,370272078236985594391291418254612587675654),(74,111225344864159680141066285),(75,113260906021007),(79,77077212143019243320066193),(80,673467491848248150193405566990),(83,631416522096974570162698215569),(86,4219251282054889266484086431613062),(90,3099179117818564100100),(91,15033376855),(97,42373645526096368687957773918254825617),(98,1148557009912316124),(99,8892371093253521014967),(107,86321663205428),(109,117107988783156),(110,86321663090740),(112,66498779207027205682208908),(113,117107988668468),(114,702643465285042229),(115,116558702747783),(116,116558702747701),(117,13208364209366676987945),(120,12819341489),(121,1787976884513071108),(123,11807303344999421444116),(131,1044958823239434373),(136,1044962122311270535),(137,23576857594774246954082331),(140,1071983720276615337),(144,77077138554231571340304516),(146,1153060607929073883),(147,995397782834733202),(151,1071983719337091241),(152,16979255381),(154,11363613213309903577117),(155,1711436585126035507),(156,1441203012210237461),(158,10603995169),(160,767558489956258389309608083460),(169,544759510679549850211432243333),(177,9408979020804116873268),(178,2576145825548438628967520579952672),(179,210560637960224),(180,8892402627796626940069),(181,9445872508401713111253),(183,11363649242107862130708),(184,57126357171775793587888160),(187,8560329701575210754183),(189,122607224676495),(192,5152286701149998147341654684778638),(193,8191075032088595030158),(195,4503162921708420250694875018789000),(197,940927521757207830731604533268),(199,8458022326779394266463513256206342),(211,37782916828106973113630756),(222,95119098552372),(225,92919806599220),(226,125905424130100),(228,95118829854772),(229,125905692565556),(230,8560140531697485947046),(231,125905155432500),(232,774711505958502453),(234,1026915284114505781),(243,17531416839961858464342022),(244,1072087509819083444718221467677),(247,77380587552798587014054061),(254,959379984019071124),(260,1072091741612741830889848610857),(261,38387564200851427920691238),(262,8892375604549394047145),(263,314474553374966073163514363964),(266,122106193763030707904880672),(270,42540448154296152099453737660669599901),(272,990909028359381125),(282,484582695882368074248633360126632775761948),(288,35062427716426863030337565),(292,8458079279276121550873565743300653),(294,67103315912816914783772817),(296,8458292204962398966890084463714345),(297,287236245253572983264370827300),(298,120960574529670),(299,9445746396616157536401),(300,33551454981412405790564396),(302,127008962437301),(303,1040457422299537541),(305,11363757363134139375652),(308,4685927890723740713001),(309,8620969961438410985317472563249199),(311,123709353992340),(314,101717040758837),(317,594274089346039146732810502280),(323,131402243891334),(324,574474000741979680196294533256),(327,217707530518559),(332,1035923583082487951),(336,111225344855152483302187025),(341,1010273933587100344422119514153),(348,76775645023141754001875113),(349,13208440776058035019846),(356,12282388532),(357,12550823988),(358,12013690932),(359,8892362068459999576233),(361,837769598262722613),(364,1387141674136010772),(368,314470926191642825358326612016),(369,940872817863856754115484172317),(370,103916265185332),(371,101715899752500),(372,1441185969176043549),(373,846777896962129972),(374,846777896961998900),(375,828760198978109492),(376,846774597487591476),(377,846777896022474804),(379,1396149973036613654),(382,120410818715796),(383,7748194942241508022844499318915116),(385,136904768413748),(386,1842040971165384750),(396,101717107875892),(397,126035128889807458127020068),(398,13577366650333441073193),(399,136901614182452),(400,9408979025201760682172),(401,136351858475061),(402,30528955852337957577236509),(403,136351858360373),(404,9335137992517186986129),(407,130870721258093759498174490),(409,7342659925882862485639),(410,70126147164364877029589126),(412,9445872500154033217681),(413,1139534965237276850),(414,1153061707239088283),(420,4259926916113732481060309520964802369118568479),(422,51510160955242453305135406470371016710),(429,1040435979809529908),(432,14020088508101261893661),(433,1032506373524700886170258415676),(434,103916399468596),(435,68009641311112967805321352),(436,139100905914525),(437,103915459944500),(438,139100905906228),(439,139100905775156),(441,71335183677961896652873934),(442,623988277066311086771828523061),(443,5192928280498898702902747494318133),(444,9408969982263881269300),(445,314474553079800153585719427120),(448,213859239821343),(456,1947346557761733558664032065798188),(457,15385156547615750807578),(459,140202431144086),(461,38386715538020300621185055),(462,38387674926326574932664340),(463,105015642783903),(465,140200551743647),(469,35061136430830904479580180),(471,51509349549918677013035279974718914564),(474,557121078272726585324201902213),(475,6287839156976330528628998995689493),(477,16711950505),(480,309519165702405850142901403680),(495,8043739796118229385349),(496,9445872500154502996125),(501,1148536116305559750),(510,64987511328579828742283317),(512,999917328669073543),(513,61151708623732123861249260337978802217),(514,37783285542285675875000342),(516,1148554809277939869),(519,1062975419496824969),(520,990909030036832393),(523,5192928284428276736202994550825119),(529,15053106167432971141196),(536,933444573054567718107344601165),(539,1459226208289464324),(542,123709353599123),(544,77380587633869427754893521),(546,1032508491542867359161358131241),(547,7564052382712339865754),(550,1032506372676056076587421311017),(551,72845898136035275568423052),(553,13577312604388730724423),(554,7748791630851859145610763730280496),(555,42540468503563585627910612355464724636),(556,886400735498763035597200941135),(559,81073589989720068),(560,14130777986341253455932),(563,9445881522749269713084),(568,1121500773101920308),(569,9408879910273146044591),(574,38388006967746293205286972),(595,2576175533993429202830646627966997),(598,886396201694690895436865437737),(600,5192923331756370241040753789149225),(606,8523364151434700537988),(607,4482878044082744748514611005898892),(610,8486074299786130284597),(615,626466576951911978840079106100),(621,6287802019076571733857219320627204),(625,9335133490566223077428),(627,71946858836378165180739819467572682773),(628,8523251546600273862791),(630,114859316629765052525092893),(634,37783101291044113199169589),(636,9408852905719624155286),(641,435612607289646073266241191351213157924870),(645,126035018123768025208995866),(647,11400659863432441069628),(648,9408970008105223291046),(649,117111142899764),(650,586817734834412952495115804692),(652,240188478467435059386320781341),(654,9224385467181551575197),(677,1139540462795194525),(684,7563885733583007129735),(687,1139536613564719249),(688,7637672709877039988872),(698,106389051208812818512216095),(701,1824010081726464031),(707,29017724957496355706208286),(708,9445872513898263322677),(711,999917329071726749),(716,8302025738897511932049),(725,42540448221151261597998151962686292172),(726,1008928926440464542),(728,633901773896658352168087757010),(737,1139528917520195718),(750,6288121451133903653367543031586869),(756,16711491638),(759,107598714970261185723138084),(760,136901614297128),(761,107602810183476545084489764),(764,9408979025199143247924),(765,1049447026616762533),(767,1032479775865302696978226315317),(769,257522056057331805708100116512),(772,16711606441),(780,33854018585813375246762030),(781,10921215642752396894246),(782,6267898465674821210111801543262261),(784,4612122901679660310548),(799,14093884489946423287870),(800,81922609283100),(801,136904298184804),(803,122060220391571),(806,38387674687635794681921556),(809,1044961022732574856),(810,8560302679977849061511),(812,140204444623077),(826,35063018228437495063158829),(832,314474553079777633937912463446),(833,37480722248663321169739820),(840,1031445275242471588),(841,314470019275912685748916494374),(842,65894390201306268851945617),(844,122060220833990),(845,77077101530108795473338518),(846,10920981455022487576612),(856,213859239911468),(857,38085258954455229361668140),(863,77380144848956864553672879),(866,9335052420825128517766),(867,9445881505703953555615),(868,9372026984762030350542),(870,130568674500338612504674366),(874,93394205601241306692567093),(882,945851176566060885467527635054),(883,123709488275663),(885,15385147558008279416877),(888,9445881520549575532763),(891,9445818460806795747517),(893,8377402724799867251619418779992086),(895,13134644792563942072388),(896,1711436585126035516),(899,115154243070420634778779670),(906,257522057164249040121491521541),(937,1153058409979617464),(944,4612240023311276949550),(947,1148557009174143191),(953,9799082121),(954,34155881083295567496683549),(960,14093884491595690663998),(961,1148538315798208669),(963,517271738188302789741651394805917950050396),(976,1720444884026638398),(977,1445725306757038142),(978,846777896961876020),(979,1157563659545469103),(980,1157563659545428159),(981,77076658808251026444042385),(984,8523364137141049639047),(985,1080995317175402687),(994,138003005079700),(1006,1085498367583903910),(1007,1148541614467752086),(1008,1013431976714780832),(1009,218254266122244),(1010,549700692219197856098387468438),(1011,213858904293420),(1012,222652312633348),(1013,3318039),(1014,4095564532965345116164),(1015,1441255792191021088),(1016,15385147558008749203476),(1017,1441221706256875551),(1018,1017933926738911410),(1019,11843318661460032880688),(1020,77077913344508114605678737),(1022,122060220588179),(1023,3252489),(1024,1153061709319880926),(1025,8449622217735689380000),(1026,3318031),(1027,3481873),(1028,3547409),(1030,999917328065093779),(1031,25993934493262710520725508),(1032,299617157098853691636656283670),(1033,3514653),(1034,140202162692294),(1035,1697926885889466390),(1036,3318043),(1037,8523224521153615020178),(1038,3137847),(1039,3547421),(1040,1153060608667254963),(1041,356563305674173427034991362077),(1043,139653412757623),(1044,3252517),(1045,29017651170518961356374044),(1046,8560329705424642687109),(1047,314474553374993101358751350844),(1048,3252519),(1049,81923415285894),(1052,3449129),(1053,1052319159539291687197358874665),(1054,3547433),(1055,216057927548972),(1056,77077913371531361771774111),(1057,217707194990636),(1058,3320792278522472734724),(1059,222105241501740),(1060,224854020571180),(1061,216060075294796),(1063,3350833),(1065,126035128889807458127282244),(1066,38387896201690914952200230),(1067,1148550411634614448),(1068,15790975927630359339028),(1069,3547445),(1070,31133160660864922755940356),(1072,1072164277162103378765041541161),(1074,76171182117838041390874820),(1075,3547447),(1076,222657145061452),(1077,1032478869355459468289835966483),(1078,1026918033095172228),(1080,9408924972110560551080),(1081,38388006967746293204910118),(1087,3547457),(1088,933445177517486532621052477519),(1089,103915594154037),(1090,3252549),(1091,3318085),(1094,1013428127953821748),(1095,117108525670452),(1097,127243944051482240049889330),(1098,3252569),(1099,217709342736460),(1100,846777346602336308),(1101,3318109),(1104,3416405),(1105,3514709),(1106,3383639),(1107,1031448573777354916),(1108,1783478785128718412),(1109,1139547610023682263),(1110,38388006967746293205008422),(1111,1878069769794920477),(1112,1387177408398270484),(1113,9408965508355497320620),(1114,7748667831708851914846762539794462),(1116,881448370989392170525762625604),(1117,93696437024583479422476329),(1118,314474552489432272435614580767),(1120,3514721),(1121,138544975421525),(1123,1607818055877165076),(1125,3416421),(1126,3449189),(1127,9187564039927376830671),(1128,14362091605),(1129,292187098531873319065309487142),(1131,3449191),(1132,3481959),(1135,1139543211977195725),(1136,7707882690308159222093468123693116),(1137,1387155418031472669),(1138,4685936917164583174191),(1139,77380661420846272885686447),(1141,36574359997418663395590176),(1142,7748194939218307931000001173766188),(1143,990909029970133125),(1144,9445881516149850865823),(1145,33854018585804027250196524),(1148,124826276857168574034927678),(1149,3481969),(1150,126034354072493372836585513),(1152,30575854538430549914612132019163594804),(1153,38387859407305048609521695),(1154,117111210000518),(1155,1121500773102043188),(1156,1139534415078260870),(1159,36574286183420223587663913),(1160,138548934582325),(1164,6247269378149671555080554283057156),(1165,6247269378149671555080555692457990),(1167,72845455256526777952116878),(1168,1085493419378909320),(1171,14020088513050473963580),(1173,1148541614467227795),(1174,68915560921586090655162420),(1178,14130642861308592652320),(1181,131951059410985),(1197,445705566861932880662093881373),(1200,828757449729155124),(1208,855785096552300596),(1212,959367337286344756),(1213,56825417196149820548546612),(1214,38387896273771601955577894),(1215,1035953269896061033),(1216,126451958226985),(1217,1080990365681393769),(1218,1148550411634647206),(1219,2576165636820860997555479705477161),(1220,1720444884026662943),(1221,6936804526965497307188),(1239,9408979012007419551796),(1243,139096341798996),(1245,292188005484523999757662208041),(1246,9334881264244320534580),(1263,1441184869798633501),(1264,123159665344633),(1265,846777897297674292),(1266,1121499673590530100),(1267,9334881264244320411700),(1268,14093884498194169839678),(1269,38388007003766291043885087),(1270,6383316631413488566420),(1271,76775681921134051743604901),(1272,9445881514500583710918),(1273,933442456770242035414397665302),(1274,3383607),(1275,14093884498192760234015),(1276,3416445),(1277,7564052382712138514580),(1278,14093884498193834369086),(1279,1153061708313116883),(1280,544759509646406076895413289100),(1281,1860056471401062422),(1282,1153060607928557725),(1283,959353042293014660),(1284,139100905914420),(1285,1010265461698397453190494371872),(1286,140202833862860),(1287,138003474981012),(1288,77380587629365827590594708),(1289,11437512784544503603222),(1290,38387564200843728721977375),(1291,103915527053364),(1292,3383679),(1293,1121496923536261172),(1294,846777894210412596),(1295,123709488226454),(1296,9445872477611964604468),(1297,117112082309172),(1298,828760199582089268),(1299,1148557009912430812),(1300,108203214782563847118823494),(1301,2576165636820861038088427181686846),(1302,4686035991408582983709),(1303,1148557009375502524),(1304,1148557009912299708),(1305,76169374120717993496444980),(1306,9371774752391269875764),(1307,1860056473280430135),(1308,140204713124072),(1309,1139543212245557396),(1310,628941248031114869486241693846),(1311,111225640025578959729721392),(1312,633902378027517761154866208951),(1313,9445881521099398504638),(1314,77380661434328480975609908),(1315,9408668240540568117398),(1316,15637348452),(1317,828762948495392820),(1318,1040457422433869993),(1319,127008962699430),(1320,1017869596650553384),(1321,8449437545956878884916),(1322,626470203840285498540880658589),(1323,127008023134358),(1324,1013428127752511638),(1325,120960574963917),(1326,1153061709319864508),(1327,122060220391559),(1328,140202162249863),(1329,1720444884831944759),(1330,1148541614467235975),(1331,1022420481855488052),(1332,7708078290577981584557798683222036),(1333,102763159193687218027266068),(1334,1085493419378278533),(1335,2629943),(1336,136905372737720),(1337,1139531116677685405),(1338,4686035974915774218269),(1339,11363739315200122454036),(1340,4612068853535994019869),(1341,1139527817807241268),(1342,968361341596360756),(1343,9335137994716411568180),(1344,3320765255823988736044),(1345,7932928714643804070023),(1346,846777895552704564),(1347,959370087072161844),(1348,117107988676660),(1349,118210855846020),(1350,77076068480920418014887988),(1351,14093884491596093481054),(1352,4464580473187998277652),(1353,120960709206164),(1354,4612194980714644938793),(1355,126455112474729),(1356,9408979020803646873652),(1357,139102919499972),(1358,1139527817807241364),(1359,9408979020803176914996),(1360,121510330744989),(1361,9150431829659867054132),(1362,3416373),(1363,9445872508950931939516),(1364,9445872508949925167261),(1365,118211594150023),(1366,1031445275242373267),(1367,117111746961555),(1368,131956697145449),(1369,8781695141206178586793),(1370,7859141735599918260276),(1371,140200551833772),(1372,210560637861920),(1373,34155880916661280966967316),(1374,59487313999912299240833095701996822626),(1375,8458398706495535807934369781587988),(1376,3449209),(1377,36574286156372233718849553),(1378,36574286156374983437443101),(1379,299617157098894247123516391441),(1380,3383655),(1381,8302021238599640678559),(1382,76473450493253093336817872),(1383,32702415033070578003113040758655086730851008004100),(1384,1139534415481462938),(1385,4624934140076169104380334099824692),(1386,1139527817807241237),(1387,1148557008301629628),(1388,4624854908890749959165362425724980),(1389,9335178533710127669300),(1390,9408807852679107960884),(1391,15385147572855914594364),(1392,124825944802264998271008838),(1393,77380587593335930254500013),(1394,38388006967746290587664416),(1395,703187724824897537175839735820),(1396,35665599345142918407307296),(1397,3121461),(1398,9408623198495705374772),(1399,37783433413493434687594525),(1400,309521886338902304169849552916),(1401,14020097521897922011165),(1402,990910129816969268),(1403,1017935026518900883),(1404,11363716799950899028004),(1405,117111746961556),(1406,981901830580838548),(1407,118211795476532),(1408,828762947757178932),(1409,5152348602384162128301070320984116),(1410,8449437548707335872564),(1411,1396185707164614694),(1412,14020520860264573075516),(1413,37780961230006143930310678),(1414,314474553190408536241461411878),(1415,8449437545957482864692),(1416,70126147096801535897665589),(1417,136901613240372),(1418,13909417040410885677094),(1419,118211795263540),(1420,117112150016204),(1421,1031424931324395572),(1422,1396163716932059167),(1423,31434358922440823179313160),(1424,14227873879),(1425,314473646274736963220564008998),(1426,11437512784544503603238),(1427,62871706505693199774892168),(1428,1396185707164639270),(1429,77077913128300693647663156),(1430,99516339626118),(1431,1121496921522806845),(1432,990909030103826484),(1433,1044949475913769093),(1434,89464348029142593159110694),(1435,10920981453922841731110),(1436,11437445230550093045801),(1437,846777346602205236),(1438,14020097521899533074524),(1439,1121500770886664244),(1440,828762948898046100),(1441,8855464076159572877366),(1442,4612235521360111583261),(1443,35061136435334504106983456),(1444,35061136435334504106950676),(1445,633898146676441616215547707565),(1446,9445818464106941382829),(1447,1153060607525888052),(1448,140204578291884),(1449,37783433390988081404280864),(1450,14020088513050675388461),(1451,14020088513050473570349),(1452,7748821399743546596138310986858551),(1453,11437535333328965910550),(1454,855784545856962612),(1455,14020088513050675093573),(1456,86867257516055),(1457,76473819184913245789143092),(1458,4685981958111276490793),(1459,77380661434346622581719092),(1460,85767611654165),(1461,1040432130579152948),(1462,57732997090154069860974644),(1463,1031427681043161140),(1464,4612208498112744235040),(1465,1157565308677881968),(1466,125355600846953),(1467,127557309071495),(1468,1139511871331786804),(1469,1044961022799028276),(1470,9334881264242776244252),(1471,860291444220592181),(1472,10469482549),(1473,1720444882952634419),(1474,14020088513050675216413),(1475,1396163716931960863),(1476,77380661434356521609183406),(1477,93696104915636158239940630),(1478,117112081981461),(1479,8560320698775009263749),(1480,38388006873147058443042848),(1481,1711436586065690677),(1482,62870636653085369849487502),(1483,126035128835757662777286697),(1484,519972560685230351204675234091710829395999),(1485,1031445275242373253),(1486,1126024165952250003),(1487,959367336615452819),(1488,105015575683230),(1489,1148548761762881695),(1490,93091826531820773950365716),(1491,269901155030468521481365495852),(1492,11437512780696078565407),(1493,1720444885033213983),(1494,139095066730549),(1495,122060220833942),(1496,1441205211099373585),(1497,9445872508950931685428),(1498,140754199961652),(1499,702644564997996597),(1500,2287643989510319243286),(1501,111225787599531549271654441),(1502,8302025743298779676831),(1503,120960574455877),(1504,2353026940507877404979661744947236),(1505,1044949475913932933),(1506,120960574447668),(1507,118211795779732),(1508,1126024166086426771),(1509,37783396483986938697121852),(1510,314473646274736963223181254703),(1511,77380587633869427754893516),(1512,1126024165750923316),(1513,14093884496544566927454),(1514,1013418780964036744),(1515,115758484614792717451845673),(1516,1121528813467402409),(1517,139650795937950),(1518,1044962122512515238),(1519,55314850262481736611979316),(1520,117658348609669),(1521,66497856833787026402869393),(1522,16980295892),(1523,386275075358352202929442988064),(1524,13171538285660035973180),(1525,1040455223410835663),(1526,123709756727494),(1527,118210788761747),(1528,118210789040275),(1529,968374535333134468),(1530,1013430876330262687),(1531,7342632904285098229892),(1534,38387490413869084560539692),(1535,2393604140929220610521119093997616),(1536,15385579921719079895100),(1538,2393604140929220610521119093817382),(1539,69521019982603231002017926),(1540,77380587539285588571758798),(1541,103367511432038388318232598),(1542,287236245327382478658266857508),(1543,7748766872050815147554488925798470),(1544,1153045213960839328),(1545,1153060607928934560),(1547,9445818456958974943392),(1548,9445746390018416697501),(1550,117111142457365),(1553,9445872508951536099516),(1556,138552693170293),(1558,105014636109975),(1559,2576140873485865556092630396928030),(1560,8855473099851636269140),(1563,77380661366797577248817318),(1565,1148541614467629206),(1567,8523224525002509566087),(1569,7674638256169192398983),(1570,77078356133924276428005582),(1572,114852565098911130903347229),(1573,138551150108828),(1575,1153045214563803169),(1576,72241804080033096134967464),(1579,314470925933343354736590848032),(1581,108203214782563847118823462),(1583,1148541614467727510),(1584,314470925933343354736590790688),(1585,63477898356985088577031112086896042078),(1586,111225861386506744732450857),(1587,11843372712352746872892),(1589,13208413748962578186278),(1590,1139531664621265005),(1591,14020097521899197399100),(1592,8781650092015765151889),(1593,1085494518890414216),(1594,6494006103054195196039),(1595,124258908258427),(1596,5172640921854877449831331848855574),(1597,314473344264642960957980794909),(1598,986405429537308807),(1599,9445867996554876018844),(1600,1044949476652384391),(1601,9445872504553489522901),(1602,14093884498194169970750),(1603,1085494518889906311),(1604,1135007172124975158),(1605,9445881516150320775340),(1606,1135033560404377661),(1607,93701196901639459355156502),(1608,4686035992507624710161),(1609,77380661380308377741394079),(1611,125355601207437),(1612,14093884496544566927422),(1613,14093884496545103724606),(1614,77380587588826834210037908),(1615,9408668240540568223894),(1616,36574359997418663529906208),(1617,36574359943347429515198493),(1618,38387859407305049414828063),(1619,125358553636981),(1620,32946549349750620708782124),(1622,77380661434346623051677854),(1623,824258248953725061),(1624,8855464076159304409142),(1625,138553766912117),(1626,9445818456959444811983),(1627,1148550411231920335),(1628,7748766872050815134043690043424806),(1629,3732416506929978754610264835981447),(1630,1044949476047995014),(1631,4361173682034490242070852326752391),(1632,40047212550011432054133008817648533536),(1639,1126026365982359730),(1640,1044958823038181559),(1641,31131979875570177766735876),(1642,1153061709319749822),(1643,1153045214095073440),(1644,7674638256168252833801),(1645,126459139006569),(1646,14093884494344469831742),(1647,1837530776884428881),(1649,1153045213960446097),(1650,1441214007192395808),(1652,37480722248671019093557292),(1654,299617157098853683939135225864),(1655,1117018059497611305),(1656,1080994217999442092),(1657,140202699579596),(1659,8781690632659889864870),(1661,108202698242201285109932073),(1662,886400735277397602011667947561),(1663,14093884489946423025695),(1664,936862535100989575),(1665,990909030104211613),(1667,1148550411634614491),(1668,140202162667727),(1669,139102516822221),(1671,1004420928229703839),(1672,122609976574111),(1673,118211594543263),(1674,38387453520386983515840553),(1675,127008828539095),(1676,7674638256169058181253),(1677,1148557009912176828),(1678,6383334645262242160775),(1679,14093884494344268242975),(1681,14020097521898996146236),(1682,14020088509750529458235),(1683,14020088509750529450013),(1684,1040453574142976132),(1685,118209782145156),(1687,14093884496544902029359),(1690,14094708658021262041135),(1691,127008492937426),(1692,1153060607929049303),(1693,1148557009375387855),(1694,1148557008301383839),(1695,933473892936837314568285249577),(1697,1711436585662906427),(1698,70622499146272975151635090492348579887),(1699,4464643549974282149956),(1700,7261652348470038079608838326902822),(1701,11437841578103627202598),(1702,77077913376038260135559344),(1703,107598678076773038438522948),(1704,107598678058756989990314020),(1705,77380587570808036982833302),(1706,33853944789819433645621292),(1707,1720444884764835899),(1710,1148550411634622679),(1711,819742003734659205),(1712,1441221708136013856),(1715,1441220604194979871),(1716,1153045214564942031),(1717,13208413752811003355174),(1718,9408924972108949561510),(1719,66498779238544706290983045),(1720,7932955736241568268447),(1721,118207567093831),(1722,118203875909655),(1723,175925014814737),(1724,14093884494345342009403),(1725,76170591758968490734878868),(1726,1148557009375469775),(1727,1062975419295539364),(1729,72845418376549429549342860),(1730,8892371093253319286929),(1731,33853944789827131569438764),(1732,5172633490890096238072543470485671),(1733,9408884439714182652111),(1734,130857387729111),(1735,1148548762098712766),(1736,1130507972356915350),(1737,122060220809351),(1738,118211594346631),(1740,37783101318059662709833774),(1741,4685968442362444513312),(1742,38388006886672702141603886),(1743,1148557009375502561),(1744,14093884498193632993367),(1745,11843381719552337100862),(1747,37783433336941040001228877),(1748,127008492937429),(1749,1148557008301646014),(1750,89464975227449398050234376),(1751,122060219670551),(1752,1044962121573073032),(1753,1085494518219407496),(1754,38388006981251042021662752),(1755,8191322758107861598354),(1756,77380661366798129219485894),(1757,2941239),(1758,132506520756388),(1759,1824027674583752780),(1760,1783495277937418316),(1761,1085495069048955046),(1762,1720444884832075831),(1763,8228216247351033626654),(1764,140204444623080),(1766,945856316234855744563084771390),(1768,1148557009912430780),(1770,7261734054629726861080875672330310),(1771,1130504673687797908),(1773,114859316620751256066301993),(1774,119861197504711),(1776,35665599345142918205931542),(1778,127557107327109),(1782,1044948926292172936),(1783,8560316187477793636484),(1784,968361341193601156),(1786,127557309087877),(1787,8560316187478465282246),(1788,9335174023513430991036),(1789,31132127499066211769253910),(1790,1031448024021442708),(1791,77380661420845722727334094),(1792,77380661434356521609445582),(1793,1035953266741813289),(1794,936857587298787463),(1795,1396198901773951014),(1796,1148554809278128309),(1797,122060220588167),(1798,118211661054084),(1799,14093884498194169970782),(1800,77078319244940828349309135),(1801,1148557009375371469),(1802,72845455265533977341075596),(1803,117111747141780),(1805,572017632325533727),(1806,127557308579911),(1808,886461786547801479550077362208),(1809,7261909810680282510471119617310798),(1810,1396172513025081391),(1811,76473118411319672397537488),(1812,7674638256168252850309),(1813,122060220711091),(1814,140202431144134),(1815,1441185968370737169),(1817,981886983952621719),(1819,9335174023513430990996),(1820,1139528367697477686),(1822,1441221702901375008),(1823,139104932864184),(1824,140204444491960),(1825,1035950524204638342),(1827,9335178533710866424028),(1828,572010482547023901),(1829,9445872513900143747292),(1830,1085494519158989007),(1831,574473397090852727759310225545),(1832,118211795673223),(1833,107603142224867673034735684),(1836,16711983288),(1837,14093884491596093440062),(1838,14093884491596093464607),(1841,52896666541324006669254792),(1842,14093884498192559169598),(1843,118211795796118),(1845,69520245219352135872135336),(1846,49185168260547003260231689753770401828),(1848,8265136760400524206236),(1849,886400735609443500039457857577),(1850,120960709206212),(1851,77380661294714143680905388),(1852,125908847075538),(1853,117107988004892),(1854,1035925232349929606),(1855,1153054011261837361),(1857,981902930361286806),(1859,968391031162069127),(1860,107598678099293235598630948),(1861,67405731727066671241920652),(1862,1153054010859307168),(1864,120960574963845),(1865,563012082606710825),(1867,1153054010859307228),(1868,120960574529669),(1869,1013431976714281105),(1870,136354877857879),(1871,132503634845841),(1872,132506655146191),(1873,1148545463832297679),(1874,9445881521099398504670),(1875,68009641239055924328562821),(1876,9445881516150522241214),(1877,14020097521899197399069),(1878,125908377288852),(1879,38387195256937462955900969),(1882,9445881514501254660255),(1885,76473450466227646140825776),(1886,567521729212481564),(1889,1396198906136027189),(1890,93091014622874453569339398),(1891,49187399129987718660769329979488239625),(1892,118211594543254),(1893,17114800369),(1895,117112082899092),(1897,1441185968370720785),(1899,108207678930658481849253958),(1900,1720444885033271351),(1901,17181909221),(1902,115759001155155279460712518),(1904,1607847193405104160),(1908,140204444549345),(1909,9445881507353287975057),(1910,1080994217999245484),(1911,1441205210763886623),(1912,122060220833927),(1914,136905372795105),(1915,9335137996365948010660),(1917,9408960997608909955229),(1918,1396185707164639254),(1921,6004321182859828938082193601011748),(1922,1616862088905768998),(1923,11363757332347545362452),(1924,63144577348982349201706746647331381298),(1925,11363716796102272589844),(1926,139102651064525),(1927,1085495067438252168),(1929,123709487833223),(1930,76171182117839141103780036),(1931,1013431975707672733),(1932,125908847075476),(1933,125908847091925),(1934,572025878662783007),(1935,9445881507354093740240),(1936,120960574529683),(1937,127008023158934),(1940,125908376780947),(1943,1013430876867125393),(1944,9408852908469007302810),(1945,1153061706366836926),(1946,123709488251087),(1947,1080967826297438376),(1948,38387859407305048609513501),(1949,124826276857168573564903465),(1950,8302034746649542385821),(1951,16712081633),(1953,13577312605488242360361),(1954,1711436585126035509),(1956,8301958157414907936913),(1957,77380144830934769194107006),(1958,1085493418707820751),(1959,38085258778803848509489182),(1960,1044962121035686024),(1961,1441205211233746973),(1962,1004416529646256264),(1963,1040432680335081607),(1964,824256599484973119),(1965,77380661380305078736838828),(1966,108203030288100962368938063),(1967,1085495068646211720),(1968,14631444625),(1970,140204713124024),(1971,1139534415078768836),(1972,1148557009039925461),(1973,8523224525002509721750),(1975,1013430876397371487),(1976,309521584181342487387371208733),(1977,9408663734191356371094),(1980,1441220604396478496),(1981,8744801651410431770822),(1983,1040453574142902404),(1984,1837521980522930254),(1985,1441220604396478512),(1986,63140865388220205712173265938026971165),(1987,1837528577726980174),(1989,38388006967746290587762729),(1990,963857191810539654),(1991,14093884491596093415511),(1992,1842018980395655174),(1993,1148554809278431392),(1994,15101280465),(1995,9445881522748464226476),(1996,1153061709319749852),(1997,55617081717386495296446597),(1998,123709354033357),(1999,14093884489946221633567),(2000,421966752096624259329823143097241952206852),(2002,5172633491494854327299237135769750),(2003,1468229559052197894),(2006,107599010140683813456879657),(2007,113945944440104513876451369),(2008,309521584181342487388310724637),(2010,125908511531156),(2011,1693419987324936247),(2012,950360688592978068),(2014,136351858475049),(2015,13134545706772720951337),(2016,139104932921456),(2018,77076954032733892203765910),(2019,1144052860529148088),(2020,14094316844858177626215),(2021,1139533865389334624),(2024,13872514559911377379369),(2026,76171182117838041390915780),(2028,3099219652963989602310),(2029,139104932921569),(2031,8449568166842706763911),(2032,2941237),(2034,1153045214430617760),(2035,1441221703773716511),(2036,17181909233),(2037,131956831363177),(2038,9335137996365679403184),(2039,1148541614467727558),(2040,13245334269153927553118),(2041,1148557008368713906),(2042,1139543212379906212),(2044,1148538315932745878),(2045,1396163716931960851),(2047,117659958976631),(2048,136353804632183),(2050,1148557009912447198),(2051,139103053717710),(2052,77380144799411770892746909),(2055,122060220457095),(2056,122060220211335),(2057,1040455223410417811),(2058,314473646680628390387004538942),(2059,127008694296791),(2060,765085332285346270827097063468),(2061,38386900045993434027507756),(2062,4686036011203483729982),(2063,1013429776953213073),(2064,123709689569425),(2065,139104932995304),(2069,224854221955118),(2070,28715308972093318854197292),(2071,4612091385279905505326),(2072,1693419988264484965),(2073,1711436585126027349),(2074,552159645380695914853813379110),(2075,34156250045217882449068076),(2076,940927521831035346569444827156),(2077,4686036006804967055413),(2078,314474553005990655443782287404),(2079,13245334270803194994789),(2082,38388006967746290587762736),(2083,828762948898177174),(2084,1787975784867209222),(2085,14093884496543895789647),(2086,107598235323386772274356229),(2088,1720444884563640379),(2089,4685981958111477760031),(2090,13577312604388730732585),(2091,1441214007326769193),(2092,14020088509751603486811),(2093,11437445226700862644246),(2095,27203708975711765798461486),(2096,14093884498193834369118),(2097,4686036011203080994878),(2098,1441214007326769197),(2099,1441220607819104301),(2100,1787968085936906244),(2102,175934679556156),(2103,30829748429675369062522886),(2104,4685981958111477702687),(2105,222109872152620),(2106,124826276857169123924820030),(2108,59487456038678643604649163526769541223),(2109,108203399286036679835312166),(2110,122060556394709),(2112,9445881515601102069975),(2113,108203214755541699262930991),(2116,9445881515601102094555),(2117,569519520464782982939780833430),(2118,160627235338296661227070977358947600793621),(2119,14020088513050675290157),(2120,7748506937589557275769059312255070),(2121,1711436585663037499),(2122,11363649242107258052628),(2123,139102516387987),(2124,9445746396066267529375),(2125,1071984270166966487),(2126,1085494518890488004),(2127,1085494517749563588),(2128,1139543212245655728),(2129,9408807852129016660127),(2130,15385147559110341468186),(2131,1387137825308483604),(2132,1010274529158647972564272996414),(2133,14093884491595489198127),(2134,59847953106111429574983815),(2135,4686036011203685048382),(2136,1783494178157273166),(2137,11363433064927097757716),(2138,108202919607636518030991401),(2139,114852565098911131306205244),(2140,37783285573811974187515926),(2141,1085497268072390852),(2143,1022576255735541137062188507191),(2144,7010591510957521100935),(2145,222105577119788),(2146,567611759564566626206381511557954121383942),(2147,1085493417432424617),(2148,15680241429891399876656),(2149,107598678076772488547999780),(2151,59243416400319521383055493),(2152,15385147558008749203492),(2153,222105442885678),(2154,1139534415615705294),(2156,107598678058758090038738980),(2160,1085468676608802961),(2161,107599010140684363212816420),(2162,9663946783),(2163,53199193144132843315757192),(2164,132503634845865),(2166,14315123785353289572356),(2169,113945944534690002662572085),(2172,933445177628180510611306487837),(2173,9371648620262064889941),(2175,1013428127752880263),(2176,123709756727431),(2177,7010591510957722427527),(2180,8195039380925048233427538233139253),(2181,77380661380305079072579744),(2182,115464222261428491102158895),(2183,13577375657532561621039),(2184,119861063303365),(2185,100615985488004),(2187,5111761501465224958596606862622853),(2188,1013422629388877957),(2190,56825896815999337094086789),(2191,16643711061),(2192,37783101313557161385992224),(2195,1441184868859109393),(2196,9335174029560744943764),(2197,3023169),(2199,7748791630851748451635522859499567),(2200,287234733911821991750637264932),(2201,13245334266954702577686),(2204,123709890871453),(2205,517497323985521333182413652016),(2206,13577312604388730724400),(2207,1148555357825917087),(2208,1139542110183596189),(2210,123703514824804),(2211,139103322218702),(2212,7708078258235267946324730235494450),(2213,13208904654516906664006),(2214,8560325195776425787526),(2215,1044962120431878255),(2217,70126147105799939059515524),(2218,1035927981732978822),(2220,37782363340203724858834988),(2221,136904567095465),(2222,314474553190431071833931874359),(2223,8523220018653901873302),(2224,126456051982423),(2225,85770296336469),(2226,13245334264205454065726),(2227,111225344864159682556985361),(2228,1441214009675595793),(2229,1148557008301310109),(2230,14093884491596093440031),(2231,9408879935013768323241),(2232,120410952949910),(2233,4611965270744698748960),(2234,11806479219254102499369),(2235,6247269378149671555078905619709958),(2236,1153061709319626942),(2239,131952670613609),(2241,945824577910272770929064509484),(2243,37783101291044111051563044),(2244,118211795525765),(2245,8560320698775479427205),(2246,131406069620886),(2248,93393799696300595745202212),(2249,1144051210187161700),(2250,4685896366076239069216),(2254,67102135271650004401569934),(2255,1085497268072390820),(2256,123709890928846),(2257,1013427027972497541),(2258,31133566403653505653219348),(2259,6936696433976968110220),(2260,1441220603456757777),(2261,2250741493062791380996),(2262,9445872513899338244253),(2263,123709756727446),(2265,1441220602986995729),(2267,9187564039927511089359),(2268,14093884491596093382687),(2270,933476915768205935779273678868),(2272,314471832295522556093642702868),(2273,1085495067304034440),(2274,38387674687635794682052628),(2275,132506654990502),(2276,14093884498194371297374),(2280,69219231389185426411004063),(2281,15033098325),(2282,10469777441),(2284,127557308817541),(2285,139104932896993),(2286,126034981293335217824931860),(2287,1085494518890553540),(2290,127008962683044),(2291,1121522215592165524),(2292,8302034749398522790045),(2294,16980582641),(2297,136901614297140),(2298,8191322758108465799351),(2299,1135030266232430748),(2301,38388006967746290453504048),(2302,14056991010046415265854),(2303,29017651170518961356316700),(2304,38388006981251042021474335),(2306,38387564200851427920633894),(2307,1013428127954034847),(2309,1139528917520408735),(2310,38386863030896550052356118),(2311,98966516703367),(2313,1860109250173788182),(2317,56826413324834500674486412),(2318,38387859407305048609513489),(2319,8338914727846705537171),(2320,314474553374993101358751350876),(2321,76171514195260164309352596),(2322,4686036011203080978492),(2323,108206203191135883687157858),(2324,1153061707440185489),(2327,314473344338484008487773200416),(2328,968375087236694163),(2329,117108525670534),(2330,999917329071644804),(2331,1819515276245696551),(2333,123710025162956),(2334,8302034749398522765457),(2335,1148557009375445212),(2337,38387564200851425773150249),(2338,1085495067840979080),(2339,1040449725718257796),(2340,1040449725718372535),(2341,10134659209),(2342,57733181584613656612864136),(2343,77077323003648562936660102),(2344,13909408043656387338281),(2347,114859759342613977125863469),(2348,115457101809206639326847023),(2349,1135037413527888044),(2350,77078282337941882249027756),(2351,113945944534689999508381741),(2353,1085494519159070935),(2354,14020088509750731038780),(2355,1148557008301686999),(2356,14020097521898996146268),(2357,136905372770529),(2358,9445746396616359338188),(2359,77380661308245835431665824),(2360,35061136435335603819905044),(2363,8560316192426536075462),(2364,123709353599109),(2365,1031442526463230085),(2366,68010268689594547740868765),(2367,125909182669013),(2368,10920981455571303841828),(2369,1044949476651892871),(2370,115457101809206639528173615),(2371,1148550411231936732),(2372,1441220607818833937),(2373,136904567087273),(2374,1044961021591363717),(2376,11806488217657130016797),(2377,8892344075504718184593),(2378,63473212966837899439594280426569842732),(2379,62871706577752443885592718),(2381,1787984032748314628),(2382,9408852904619977990301),(2383,36574286196931569339588625),(2385,1013428124329853060),(2386,64987622063105061868945542),(2388,85770296074293),(2389,314474553374993096960435986461),(2390,126458199482487),(2391,14362288213),(2392,14363033721),(2393,9445818463007228567728),(2394,1013428127484444822),(2395,8560302678328582004868),(2396,1013428127350055059),(2397,9445818456959310586071),(2398,1035945576267456614),(2399,990909028157923462),(2400,14228070497),(2401,1139527817539190980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x250a5fcce091285 0xcc4a14b419682 0xcd619a89428067 0x250a5fdc2d518f9) (w 0xb549074b2d965a 0x97612e89429807 0x250a4adc2d512b5 0x375c4a14c15a08e)) (q (w 0x307e16a8e4e9837 0x250a610cfb91285 0x4afc4a14c25995e 0xb5616a9152984f) (w 0x250a053c0a71285 0x8844a140c38186 0x30ae68189428443 0x2692070c0e11285))) (q (q (w 0xe6a4a1c9a900ea 0x11521cdc5850afa 0x244c47d890b1432 0xcac697905e88ab) (w 0x20bc44086dd20b2 0x244c47d890d13f2 0x242c50c8e0f203a 0x1c9439c874f0862)) (q (w 0x1cac63d432b8eba 0x1c746c486249867 0x362c3608ab30e2e 0x2f2a559c3ff0b46) (w 0x2f2e4a689511562 0x24f461ac3592241 0x175428f8551031a 0x165c2438d690ce2)))) (q (q (q (w 0x9bc894842b12aa 0xeec4a086f112a2 0x30e63e38edb129a 0x112c79b8cd91271) (w 0x312c94482170926 0x21fc41e893d0aca 0x1c040c689290812 0x18ac37883412242)) (q (w 0x19c43bb8075129e 0xa7c3e38edb129a 0x147c1dd894112a2 0x3e4585893c8897) (w 0x164c49f91391292 0x1c6c3da859b0b2e 0x3a4c22582f1057a 0x251c39991310352))) (q (q (w 0xa7c0ef8c050d3e 0x19c42ed83bb1282 0x1d44a7862b0e92 0x25443e38edb129a) (w 0x24fc07c89488897 0xdf42cd85931772 0x4562585c7b70f6a 0xd048908b5306fe)) (q (w 0x2c2c38d875b05e2 0x1a942258f93031a 0x6a40d6869f0d46 0x77c3a49131180a) (w 0x3a4c14f8bf9128a 0x176c1dd89410ce2 0x254403a894f0c56 0x253461c89470e66))))) (q (q (q (q (w 0x2512225c7c71db6 0x287c076830918f2 0x2f946d58593188a 0x30e422589551c7e) (w 0x3b6c4a78941129a 0x112e03a87c70776 0xc2450f4b0b92a6 0x37ea61ccdab188a)) (q (w 0x451c9334c3d853e 0x311e3b386c11883 0x17dc52e83771411 0x404432a841507ca) (w 0x34e42c9924f0012 0x11ac2438425082e 0xa143e1916b188a 0x30d21bbcdab0ece))) (q (q (w 0x1fc443b43e58ce2 0xd04178441799ca 0x2a041e48852890f 0x19c44fc903322b2) (w 0x285c5f18aec8bef 0x2f8e546835a90a7 0xbc2626cb711501 0x4a8a1b2c2cb06ca)) (q (w 0xa040584c5394fa 0x315650b81a304ee 0x3a347ca90172111 0x3ab262cc5930baa) (w 0x13454483350e3a 0x1362898413083a 0xc1219ac70320f5 0x30b43de4305868e)))) (q (q (q (w 0x3a8c360865719ee 0x13c438e871909ee 0x185c6fa4c5d87f2 0x403c616800f0f7a) (w 0x13c425d871909ee 0x27c50b461787f2 0x6d48c3409f8186 0x12473340c386ba)) (q (w 0x281a63cc41518d3 0x77c5c84c7b9d32 0xd64397877e9723 0x32562598d0898fb) (w 0x1cc455289f90315 0x12dc60188328317 0x194e73c86531e32 0xafc5a985e522e5))) (q (q (w 0xd4c3ae872d0712 0x12cc7ce92b89067 0x296e2598a5a9957 0x365400784b31d21) (w 0x41f2655ccab0966 0x296c373842b0b16 0x1b9e05c810c8b17 0x43fc08691af1d05)) (q (w 0x296e50f92b4821b 0x32be3a787f11219 0x25525ccc75d1731 0x10aa661ccdb244a) (w 0x15342a084b31e6a 0x36f495a458b8b16 0x3772662ca6d004a 0x30ba663c5430aa6)))))) (q (q (q (q (q (w 0x489480e90630a56 0x30bc29e9224985f 0x73450e4c2f86b2 0x4141cf8289001e) (w 0xc645b5835b01fe 0x495c80d41cd83ea 0x33ea144c75d13d2 0x332656482f90e22)) (q (w 0x317c1f38ed713fd 0x332e3e485931876 0x33363b7859d0f69 0x43639082cd0219) (w 0x3a6a4d0d2c11341 0x4c44aa4cd98a3e 0x304c092842a99c3 0x1b246c6412599ae))) (q (q (w 0x1cbc1af8c4899af 0x339e2c9926e9893 0x17f225fc4bf02a9 0x1a1e1e986870cb6) (w 0x33ae15f83511bc1 0x490a67ac0c9082d 0x10ec33f4cf98712 0xd4c398877f1726)) (q (w 0x196c044841c9a07 0xdf48fe8b929a0b 0x75c18983150592 0x1a843ae903f18b6) (w 0x27f218ac6710e82 0x3c1419a446188c2 0xe245918d098e1e 0x2c8c46c83349a1b)))) (q (q (q (w 0xe2459486a110c6 0x25f60ef897c91b3 0xd4c253850f05b9 0x43b2253c52f057e) (w 0x139c57c850f8d62 0x1a02358c0d310b6 0x40dc19a46818a5e 0x2ba61a98ae89647)) (q (w 0x1fc2690c43f0ac5 0x1462696c35f0a6e 0x3e45dc45198a4a 0x122c6804bb983be) (w 0x252c27f89489a03 0x17a48ae89569a63 0x24f4398835f1d96 0x25244a5895512a6))) (q (q (w 0x2edc27b8d31093e 0x151c756802300da 0x122421584b50a1a 0x104c21f849f0946) (w 0x147c32d83d70832 0x1c045758a7680db 0x19fc0dd816100fe 0x1cc03785c51b7e)) (q (w 0x20a442682a5013a 0x2124421883f11d2 0x994122832d108e 0xf143108ae70276) (w 0x204c3a7863523aa 0x216443b88bf121a 0xd7c4a7873b1a5a 0x1cac28f86d10bc6))))) (q (q (q (q (w 0x3c34961406f8192 0x2554039cf4d07ae 0x3ed41fc893d00de 0x1be03684ff1292) (w 0x252a04ec54f1f95 0x307c756416180de 0x9161eb80690046 0xefc038837d0105)) (q (w 0x24e48d481970526 0x204c43b8a9700d6 0x46f442c87f10e9e 0x11a4236873d06be) (w 0x24f40648451213a 0x2e4215894912aa 0x9140078f290176 0x584490927f0a9a))) (q (q (w 0x147c32d83d7013a 0x1c6037872b00da 0x1c4041c58b1295 0x1d444a9406f80de) (w 0xb420e86050dda 0x3ed432d83d70046 0xb45db84f2805b 0x742016c4b31f6a)) (q (w 0x3b2c3ab89ef041a 0x944a98dbd0cb6 0x158c6908dbd083a 0xfe4039802d0a1a) (w 0x1b432d83d70b16 0x1bc4a9402d80de 0x1a143e586ee80df 0x10342358f3f23ee)))) (q (q (q (w 0x1bc03a914d080e 0x196c1eb806d005a 0x1a1c4908562805b 0x28ec16a871d00c6) (w 0x246018bfb1d5a 0xb632d83d7005a 0x1c7425b918b01c9 0xf5c01684d509ba)) (q (w 0x3c3c215402d8cb6 0x2c44007868700c6 0x2e6c790871d096a 0xb432d83d709aa) (w 0x3c2448fde80db 0xf5c25b842b1622 0x1224640406f8cb6 0x281c75640718856))) (q (q (w 0x156c2a4807100de 0xf5c32d802d00da 0x1bc1228d0480df 0xf5c016806d0a92) (w 0x144c007402d8cb6 0x1be1eb802d00db 0x1c6038849516ed 0x1ce5bd871d1445)) (q (w 0x1cc1eb807100dd 0x254a037c65b005a 0x364c93f809d9a62 0x144c32d8073001e) (w 0xf5c01684d50a1a 0x181205dc06f096a 0x1d443ab86ed05ce 0x1cc0078b770176))))))) (q (q (q (q (q (q (w 0x1bc25a8ead0a26 0xb61eb865b005a 0x1c8a037c0550665 0x1c943bd4073859a) (w 0x1e2435f8a088177 0x91606c8f2882c3 0x105a132c0611a01 0x33a4371429386a6)) (q (w 0x2c5c06d800e85ab 0x76c8bb432d9f6a 0x24a430a885b03c2 0x1d743f8877f11aa) (w 0xcce1af87310d42 0x223a206d1f30bf1 0x1c6c7678a47064e 0x127c8f444698e32))) (q (q (w 0x12d6016897e88d7 0x360a286c7c91d51 0x3c2a2b1cb2b00ee 0x167436245e98e56) (w 0x342c40a83fb1bba 0x3444362842a8bf3 0x12cc6858d131556 0x1afe49a916c8cff)) (q (w 0x2d5a2fcc4b30bf1 0x1d7442d90191252 0x3e542e646ef8e62 0x2eac1c781668f97) (w 0xb6c12586dc82cf 0x79a125c34f0536 0x368c7f341e7808a 0x14ec63e4815871e)))) (q (q (q (w 0x24863e38eda9053 0x55249ac38d2155 0x185a4bfc07701ba 0x185e80b85931f2a) (w 0x20fc385888b1c45 0x27be3a08d790f3a 0xbc2503c3510c99 0x1045094a3b839e)) (q (w 0x1aec4f84a77964a 0x32417846bb9bba 0x443c44085f693e3 0x19c43ae8b552126) (w 0x23ec48689f90e66 0x45043ca4ae79226 0x155c3e187671b56 0x1c2c72987929623))) (q (q (w 0xdbc3ca4b2b8eb6 0x1bc43e54b9b8f9e 0x2c2c20487c70292 0x380473880c48813) (w 0x2fee03a87bf2102 0x1c344718aeb1891 0x216445184d30e26 0x17843fa90d495d7)) (q (w 0x2d9c35a8cad1f32 0x35f43b38a99153e 0x154c55347f58b26 0x307e0058d5e954f) (w 0x251a30acdaf0c29 0x1cac2814c4996d2 0x1bf451b4503857e 0x220c3c84a3790ea))))) (q (q (q (q (w 0xaea5c4c7691712 0x33c43c84c7d9fe2 0xd4c67247918f1e 0x2f42640c95112aa) (w 0x2c6c1bc84b70bc2 0xc3c0f98a89001e 0x2f464bc82c906b6 0x6f40078b631791)) (q (w 0x2dbc4f187a50bc2 0xb245418f6b1412 0x103c5f84bc99496 0x2fce5418bf2881f) (w 0x32b61648a8d061d 0x33c67f5825d1561 0x6f444c924d061d 0x2f441898ab70092))) (q (q (w 0x406a44cc1f30592 0x41842189051071a 0x242c50c86a113fa 0x1d7448689f916aa) (w 0xaac0cf894a96ab 0x2cec64b894102aa 0x24f428f888f05e2 0x49a48878341060a)) (q (w 0x25343388d2321f2 0x24fc5aa894f04ba 0x27e450c88fb1756 0x24344858913128e) (w 0x1b44678874f09fa 0x1c9416489570e72 0xecc00b82188557 0x1de46a885f50512)))) (q (q (q (w 0x245c41e887f09fa 0x286448689f91196 0x1ce4392874f1216 0x2f461828889068e) (w 0x19ec14483b31e05 0x25044188bd1167a 0xbc459d88430352 0xb2417a8341068e)) (q (w 0x286448b883d10fe 0x24344fc908f1216 0x1d7439287390e9e 0x108427f853e97a3) (w 0x41cc80d889b05fe 0x20bc107867b0706 0x4a44478bd1244a 0x423c27e89470c0e))) (q (q (w 0x9744a6890d13f2 0x1d3c4858a190eba 0x10aa17fc7390e4a 0x68444dc26f1596) (w 0x2a248d98939094a 0xd6c27484511282 0xdf4839894b10d2 0x83c29b852b0a7a)) (q (w 0xbfc49e8359244a 0x251c30389510592 0x423c48b887f09fa 0x9744a6890d13f2) (w 0x28645d5893f0eba 0x1ce4392874f1216 0x634235893c85ff 0x252c2b383c306b2)))))) (q (q (q (q (q (w 0x4a1492c8d2f221a 0x21fc50c82ff071a 0x13f448b890b128e 0x1d7439287390e9e) (w 0x2a1c40d42ff92a2 0x32440b3828b0682 0x13f449c89470326 0x7d40e6893f21c2)) (q (w 0xbfc3148b750632 0xa220b3c95104ba 0x245c43f828d0766 0x242c50c890d13f2) (w 0xc1444441cd868e 0x864108801703b6 0x250486c8b5f039a 0x223c1788b3b0352))) (q (q (w 0xb241a08359127a 0x245c41e84c10eba 0x73648689f91196 0x223c144cbf51135) (w 0x14ac4a5893d093e 0x406c8e49183207a 0xf141de818d0706 0x1d748868bab127e)) (q (w 0x3a17fc51f0e72 0x2e7c0ce8d191886 0x460c0d08f6e9037 0x24f429b852b1296) (w 0x147c3ae84a31036 0x14ac6b092949037 0x440a44dc75d032e 0x2e7c55a800f074a)))) (q (q (q (w 0xc644bc889b127a 0x206c49c829d1282 0x443433d82ff0516 0x24fc0e68cc3105e) (w 0x21fc1248a191756 0x1d3c48b890d1216 0xb44a68cdb0bb6 0x1d7439282c90e72)) (q (w 0x59c4a8894f12aa 0x13f44a3416792aa 0x25541558167039b 0x1645f2416792ae) (w 0x336a0b3c4df02ce 0x25e45f942ab805a 0x2dd417fc31916d6 0x206e16482ab04ba))) (q (q (w 0x491a17fc2c905fd 0x37745f8489b962e 0x3b3c1ec800f0a8e 0xb241788bc7184e) (w 0x2a240b389490966 0x17841f18d2a97a3 0x1e1421587231d92 0x2f1c26b8ecf0a8e)) (q (w 0xb245448bd10966 0x39440b389491136 0xbc2391c1671292 0x84402881a90c82) (w 0x67c2ca81d70312 0xe3c49f81091ae2 0x1e1649e82c906fa 0x1c2c11a825d1299))))) (q (q (q (q (w 0x355c72d879f129e 0x1b446788739126a 0x3740858f7e846b 0x24f412e84cf0c82) (w 0x31946368c98899f 0x8d42b384cf129e 0x1e141e19057031a 0x33c43bb8207053e)) (q (w 0x24f42ab836f0da2 0x245c41e9280846b 0x251c394873b0e9e 0x278c0d48c1503ae) (w 0xcd464c44cf8c66 0x1e163508ac91432 0x25023cfc023178d 0x127c063489b9fa2))) (q (q (w 0xbd431d8a510e3a 0x426a063c9490c0e 0x159c34f8bd18c9e 0x31e0639063203a) (w 0x14044a584fd1292 0x309e1be8bf392a2 0x67c621d27d09ed 0x24fc283894b0212)) (q (w 0x24f45cc8bfd1b7e 0xd641a38a19108e 0x242c356867b0cfa 0x488491289490ace) (w 0x13f48319031203a 0xdf4613894f19b6 0x141e2f187390e4a 0x6340c992931271)))) (q (q (q (w 0x9242c391591ac2 0x243435586ad10fe 0x40c480e8567122e 0x253c66d85db20c6) (w 0x254439c872506fa 0x149c29c851f0bc6 0x31c297894b09fa 0x14bc4a584fd1292)) (q (w 0x31e4a8837d0a0e 0x252c124d2631291 0x48c2283c50109fa 0x1c47af800f043e) (w 0x46bc1e98dbd041a 0x127c9468d2b256e 0x1c943a78629152e 0x1c627e89490e72))) (q (q (w 0x250449f8e2f1271 0x29b4946810900ce 0x1ff4705800f198a 0x159c32d8cd1093e) (w 0x242c43f8a191936 0x13f44a48071122e 0x25444a685070eba 0x836960894a80e3)) (q (w 0xdf426080c700e2 0x12cc2b391f4818f 0x223c4a4906305da 0x24f416481670556) (w 0x1dfc1a0835906a6 0x1d743cb872506fa 0x87e063894712a2 0x252a283c6070555)))))))) (q (q (q (q (q (q (q (w 0x59c81e8949111a 0xd641a98347127a 0x42540b345878f2e 0x65c09c8c2f054a) (w 0x16e4427882b0322 0xef421d8f871b0e 0x14242c38ca1105e 0x1ab492b86ab043e)) (q (w 0x21fc42d89f9203a 0x418c3a78917121a 0x1c941be86070a0e 0x254439c875d0f2e) (w 0x250209cc0c7128e 0x9b417f8aa30c36 0x23cc4a4888f1a5e 0x20f450c8167127a))) (q (q (w 0xd041ac834706ae 0x117448b890b21e6 0x418c80e874f041e 0x1d743cb87250e9a) (w 0x252210fc94f0e72 0x24e217fc1671036 0x127c05086f30566 0x22745ba848105b2)) (q (w 0x178c2f2894b1056 0x10ec6c385b51096 0x2e4c63792650cde 0x28644fc88071936) (w 0xef443a887710f6 0x8cc13382730d5e 0x18a44a8875d0e4a 0x2532050c69f06a6)))) (q (q (q (w 0x6a433785e5233e 0x24a4095832e8467 0x17a41198b9316a6 0xd4c39282c104c6) (w 0x340c2f281348257 0x27e41df8b9318de 0x326c49b892f10fe 0x23cc424845d11d2)) (q (w 0x25443ae87250256 0x4ae36a8353129e 0x159c2dd846b1295 0x24740c68a191936) (w 0x1c941198b9316a6 0x14fa139c3530eba 0x21fc86883bf0b7e 0x22dc64d8937125e))) (q (q (w 0x212420f842108ba 0x24f4139826311e6 0x25443ae87250256 0x2841a9894f128e) (w 0x4642f9412b8daa 0x91c4918941119a 0x98e1de9257052e 0x499421d845d1055)) (q (w 0x27e48688c9b1726 0x98c43a88771432 0x24f42a884dd078e 0xd4c4a3875d0e4a) (w 0x326a131c94b0d3e 0x2864295853d0c32 0xba40c888752402 0x107e1a9875d0e4a))))) (q (q (q (q (w 0xb6438880c904c5 0x107c49e827305b6 0x8fc1cf893f1e3a 0x253c39280a10256) (w 0x87c17f86d506a6 0x1e5c4a880c7128e 0x53a050c13906fa 0x10ac1d885170662)) (q (w 0x48f4379846f050a 0x24e41ba84a500fa 0x6340ab819317b6 0x24fc24f82888257) (w 0x252c064893d0256 0x147c2df82d9026a 0xa2c0c6866f0466 0xef41df8b9318de))) (q (q (w 0x24dc497887f13f2 0xd4c36a80a10f3a 0x253c10f862905fe 0x254406389470272) (w 0x1e5c392877706fa 0x45fa050c7390eba 0x31e5588feb0572 0x223454085331295)) (q (w 0x24f48499059128e 0xb8c3388ae724d2 0x9748338949129a 0x253c43f89f902ce) (w 0x1aa448b890d21e6 0x40743a7845d0d42 0x28436880c720c6 0x1c941be87970e72)))) (q (q (q (w 0x17b4382874e8143 0x21dc43c88cb1582 0x3842a8894a818f 0x31c1e1818d027a) (w 0x25040d48c97053e 0x223c50b8b3b1546 0x2d4a063c94d0e9a 0x644095cca10e06)) (q (w 0x4aa09ac72506b2 0x3e6c26e412b8e4a 0x6a43ef83091a56 0x1c2439e81a71292) (w 0x24f409e894b0aa2 0x64c49c82ad026a 0x24fc1be83530256 0x2844ab8ab70752))) (q (q (w 0x212445b853e8273 0xa543af8435029f 0x3e0c5c98f452126 0x245c486887f13f2) (w 0x4ac09e81390e9e 0x2f2c4a083c703ea 0x251c0638353152a 0x2adc11f83a70e4a)) (q (w 0x19c409a893d0da2 0x255c1d4893f129a 0x17fa095c37d0142 0x1eb42e6413986a6) (w 0xc3462e8cf72272 0x2fb461d85931f2a 0x252428083f91296 0x4d449e812b09fa)))))) (q (q (q (q (q (w 0x24fc1be894d0ce2 0x4ae05089570752 0x293452786171295 0x87e27e89490a02) (w 0x97c3d98d2b175d 0x45d44a0811922de 0x1b44050895706fa 0x2e343bf411984ba)) (q (w 0x1c2438182dd0467 0x2a944fc8ac10e9e 0x12cc08c887710f2 0x251c12e83530e4a) (w 0x4ac0508957043e 0x25040e088a68233 0x1d3c48b887f22ea 0x251c08c89490e7a))) (q (q (w 0x4ac12e85df043e 0x255c55b872506fa 0x154434841198142 0x250427f81c11296) (w 0xdf41749175127a 0x255c1d4893f156e 0x1d3c48b887f0142 0x1c9408c894f0e76)) (q (w 0x2a22095c4fd128e 0x2c6c18c836b1132 0x39ec551421f96de 0x250482b834106b2) (w 0xdf409581cb043e 0x2844ab8ab70e9a 0x1cec3a7891710fe 0x251c3928119129e)))) (q (q (q (w 0x1d7c8ff412b89fa 0x31c5c98f4509fe 0x1bfc7ae8135127a 0x251c095894d0ce2) (w 0x24fc1d3837d09fa 0x232c05089570752 0x242c564890d13f2 0x4644a7873b0e9e)) (q (w 0x4f40a7412b8e4a 0x328414a875f086a 0xd4c7c18b931e8a 0x245c43f84c1018e) (w 0x253433890930252 0x1c943a7890d13f2 0x183c14a81e6818f 0x40dc18e86dd0c22))) (q (q (w 0x31c4a390330792 0x176c33886ff2126 0x27e446582f5129a 0x23ec4858ac9121a) (w 0x1c9439d874f1226 0x44e42c98e9a818f 0x2a0466f84511296 0xa8c14a89391092)) (q (w 0x4d681b86dd0db6 0xd040a7cb6f1281 0x10bc3808f4520aa 0x424c81981350a72) (w 0x252c5328b2c84bf 0x285c09e82f10612 0xf0c16481cb160a 0x245c43f82639f06))))) (q (q (q (q (w 0x2524392873b0e9e 0x4644a780c70256 0xea41d38ab7047e 0x9ce1be80a112ae) (w 0xa7c4a081c11afd 0xf1c12f866f04e6 0x244c47d890d13f2 0x2524392873b0e9e)) (q (w 0x4644a780c70256 0xea41d38ab7047e 0x97e1be80a112ae 0x183a139c75f216d) (w 0x1c2c19a9049008a 0x350c3bf87f11086 0x164c66c835313f2 0x1b4c09e89391296))) (q (q (w 0x3e0c65082a3052a 0x245c43f890d06a6 0x1cec3a7890b1592 0x134a144c9470e4a) (w 0xd1c3bc90370956 0x3244a090571e86 0x2c1450b82f10632 0x8fc14482c90396)) (q (w 0x2434450891710fe 0x1cec3a7891311f6 0xa2633b89470e4a 0x21fc14486d904c5) (w 0x1c9439d874f122e 0x253c063812b1292 0xe9c55b823f0232 0xdf405089570752)))) (q (q (q (w 0x29aa131c94704be 0xd0416481cb13e2 0x2ec3808f450e1a 0x424c81981350a72) (w 0x22844a3825f04c6 0x244c47d890d13f2 0x2524392873b0e9e 0x4644a780c70256)) (q (w 0xea41d38ab7047e 0x2ee1be80a112ae 0x87c4478a171545 0x154465541cb8396) (w 0xd4c650813d1296 0xdf406380bb0396 0x8fc1d383a90e9a 0x1cec0508957156e))) (q (q (w 0x25243928119129e 0x3ec449e40bb8256 0x4644a7873b0176 0xea449f872506fa) (w 0x73205dc0a112ae 0x177c0e08a5123ca 0x18c45588feb22fe 0xbd436880bb0c7a)) (q (w 0x2ee0508957156e 0x31e2ef8d5d2561 0x35b442b83f913c1 0x31c5ba81f521d2) (w 0x215c1fc8d30818f 0x2dd40fa90e91ada 0x3a063c0c7005a 0x2a0c1188119881e))))))) (q (q (q (q (q (q (w 0x18c08c412b87b6 0xf6c09583070456 0x431c3448947255e 0x141c16790e90382) (w 0x31c4a78a9719b6 0x2adc1d083a70c52 0x2ec4a880a112ae 0x4663928fb0818f)) (q (w 0x4ae2cb851f0f0d 0x11c04c82872216 0x1f2403d8b950166 0xa2c4a58939094a) (w 0xef40c6813d0326 0x27e448b887f1942 0x24f4392874f121a 0x5520e0c93f0232))) (q (q (w 0x190404c82870256 0x1f245ca80b3008e 0x24f403d84a50346 0x2bec17e8ddc808f) (w 0x25241848e67111e 0x252c96084ff156a 0x24344fc8939008e 0x46449e87250e9e)) (q (w 0xd4c1648341127e 0x31c4a7873b0382 0xe9c55b80bb12a2 0xdf405089570752) (w 0x251c54192ae8133 0xc645468ab50c82 0x4ae164893d074e 0x38bc49c8e9f0131)))) (q (q (q (w 0x7041a9812b1282 0x1d3c48b887f0232 0x1c941be894f0e76 0x24fc55b83a1074e) (w 0x254405089570752 0x4b0204cc0c70176 0x128c0b441cb911e 0x252c0e582f10c9e)) (q (w 0x38bc49c8e9f008e 0xd0443f89f91282 0x245c486893d0256 0xdf43a781190382) (w 0x24fc1d083a70e4a 0x1ad40638ab70752 0x2ec4a880a112ae 0x2d32023c0990592))) (q (q (w 0x3fe43d7842b092a 0xfe44388ab3185a 0x2adc327812f0fba 0x4ae39e89490d6a) (w 0x25440508957008e 0x702023c0990176 0x26402383530256 0x2adc05d8951018e)) (q (w 0x2844ab83a9074e 0x24ec8b3404786fa 0x26e204cc9511272 0x263a050c9ad0262) (w 0x3fba05dc98d09fa 0x199c81140c787f2 0xfbc63e412b9282 0x3c07f8f8c825f))))) (q (q (q (q (w 0x2baa0b4c471120e 0x1a7c80a41c181a2 0x72e37c86f50c52 0x158c42987db0d8d) (w 0x87e0448414839b 0xbb2118c2311281 0x7144a0425f8e3e 0x98e6dd8cfa838b)) (q (w 0xbb2144c2cb067d 0x456c4a042b98e36 0xb3e25a89828597 0xe4216dcac910c1) (w 0x8cc78342e38afe 0x8ce3988aa513f2 0xbfe1dd8a951281 0xc1e1af85370e01))) (q (q (w 0x3572116c22d1281 0x1ae43ee43359a2e 0x3c343628ddc867f 0x21221bac3fb0966) (w 0xefc1e28383052e 0x23ca1c8ce3d2056 0xfbe6e283b188ba 0x1a0a207c70f1706)) (q (w 0x3b1c676441f8866 0x6e00d80b4885f 0x1d2480080751365 0x7b450b40b585ea) (w 0x10d618c82c9061e 0x2bb403b80251cc5 0x3fc50d8a25001e 0x11c4483830f0c82)))) (q (q (q (w 0x11ae1d482c923e6 0x7b413b892d0151 0x2c3c03b8aed011e 0x3fc320800f12c2) (w 0xb24523830f020a 0x234101446f8752 0x169c1268189046e 0x12743ed44818752)) (q (w 0xa0c13b80af0f6e 0x156c23480e1011e 0x252427e894700b2 0x1eac215807d0902) (w 0xea416483170d36 0x2a8474540af92a6 0x9405544698b52 0x1f6c0a28f3305e2))) (q (q (w 0x5cc1ef8563039a 0x1643c18469013e 0x3c27e8077128e 0x41407f89490c82) (w 0x11bc18c80af0212 0x47541d4846b12a6 0x6640cd813d1272 0x2be0c682c90b66)) (q (w 0x3fc0829279001d 0x30946288eb4828b 0x13f44a991f30f8e 0xb2406e8145128e) (w 0x3c08489490752 0x254a0a2c0ff020a 0x39aa0b9c4fd17f2 0x73616487a51896)))))) (q (q (q (q (q (w 0xf7e84c90211dd5 0xd8c4a683e311c1 0x27e41ef87c912a2 0xa4247827a87c7) (w 0x1f248d181c9004a 0x1d3c48683df07c6 0x2fe44a98725059e 0x5cc4a380e312f2)) (q (w 0x24f41ac81971272 0x25240078747028a 0x634084810501fe 0x252c69e8955129e) (w 0x422c18b4029815e 0x166c1d4802916ba 0x2bc4a5818d0592 0xd9c80f8c548053))) (q (q (w 0x85c0d4805b1546 0x1f244a8829f0422 0x250445987bb0ede 0x126c94b414583ae) (w 0x5142c685970856 0x2a5c3a78917107a 0xa0c140873b0e4a 0x39f41018953046e)) (q (w 0xb2417a8317167e 0x47cc1894145929e 0xe9c023820312a6 0x24f41648641028a) (w 0x47cc1278cba828b 0xdac03d895313ca 0x93e1648ab7008e 0x28340a8851b0f79)))) (q (q (q (w 0x126c89c86cb0856 0x31d405582b1091e 0x546028804b00f6 0x14342528b270855) (w 0xd9c80f80b0859f 0xa2409182cf056e 0x285c0a88b51047a 0xc5c025805103f2)) (q (w 0x24f41648145049e 0x2c424781fc8247 0x146c459414586ce 0x2804506823704fa) (w 0x29424d80e1029a 0x2964478551001a 0x22cc070c76f0855 0x1fe415b827d08ea))) (q (q (w 0x2ac03d807d141a 0x15444478145014a 0x2940b98946814b 0x13c02a80491292) (w 0x24e4091893d0216 0x6443cb8ebd0326 0x2bc4a58029127e 0x469c25f40a5831a)) (q (w 0x51611c836b00f6 0x10ac3b7858d1165 0x2ac13e848f0936 0x129415b41518152) (w 0x2a605480ab02a2 0x254c27e843d128d 0x3c081894917f2 0x5ce054807702a3))))) (q (q (q (q (w 0x5cc03381511295 0x10aa0a8c1451296 0x24e3b78b510126 0x2f8475385931166) (w 0x7e650688b282e7 0x3c0608f490126 0x5140a8828702e6 0x63409180a50c82)) (q (w 0x2bc3cb8ebd1296 0x64c49c8191127a 0xa22049c029127e 0xae411e800f0182) (w 0x10d40f681451316 0x19045468cad12e2 0x2f7a052c319127a 0xc3c55b82ad037a))) (q (q (w 0xc6405281f300be 0x6440c989390126 0x6341648029127e 0x17e04782988053) (w 0xef48498f4f0639 0x21fc4fc88fb035a 0x245c48689130636 0x226c3388359053e)) (q (w 0x254449e87250e7a 0x253455889551292 0x9743cb82f512a6 0x34f42cd884102ae) (w 0xea41ad894100ea 0x49e44a340938052 0x24c4a9894909fa 0x13a408480ff001e)))) (q (q (q (w 0xa403a82c90752 0x2a403e81f8814b 0x13c02981450a22 0x1a7c872804900aa) (w 0x223c48988fb063a 0x13f439e89471136 0x25244a88ebd127e 0x6340878953129a)) (q (w 0xa412e80750f2e 0x250409480a50b66 0x21424c844e8153 0x38cc50684470aaa) (w 0x2adc1d087b506d6 0x1543138c370e2e 0x341c3e4810f00a6 0xa40c680a90d6a))) (q (q (w 0x6f47ab4085814a 0xd6c5468ab7165a 0x21601480850632 0x2adc50b89ed05e5) (w 0xbca054c309074e 0x11cc50b91a7192e 0x2e45f1825d0592 0xfd478b842a815f)) (q (w 0x48e3de876f0a22 0x10ac7a490e5127d 0x1b0c091858d0b2e 0xc2c56c836b142e) (w 0x3045f180a9015e 0x63416480850172 0x216052802904ba 0x24f4054c191127d))))))))) (q (q (q (q (q (q (q (q (w 0x2160528085015f 0x2b4c50e85c904f5 0x11cc73b8a170f92 0x1dc5f1825d0592) (w 0x1b043b887bc8173 0x25fc0a59139024e 0xffc215412380ee 0x1b0c3de876f0a22)) (q (w 0x2e41858123142e 0x24e47538047028a 0x254c0078ebd0c82 0x1d43cb818d0326) (w 0x40c2c985b30052 0x21405780a90216 0x216052893f014a 0x424052c13d1295))) (q (q (w 0xa403a809c8173 0x2562042c0850172 0x252a04ec199032a 0x185c04940b9a3aa) (w 0x2141648f7316d6 0x24e01480af0172 0x3c091c1c905e1 0x285c596811b024f)) (q (w 0x457c2cd81850fca 0x46e16483a909d2 0x15446b7843d001d 0x13f430b894882a3) (w 0x7ec50b8151128e 0xb24023831703fe 0x16cc09487971d7a 0x24e45b5807512a6)))) (q (q (q (w 0x63408d893f0326 0x46e0498029010a 0x24e403d897b024d 0x4a44a586410336) (w 0x285c0528aed031a 0x2941d484e922be 0x21416480930236 0x2f4415b40298052)) (q (w 0xa1c0bd898b1cd6 0x34640558c5504ee 0x3c03b80670942 0xc3c0a281030216) (w 0x26f44aa804712e2 0x64c49c818d0592 0x29401481671292 0x133c4a8408582ae))) (q (q (w 0x285c4aa8b6315b6 0x292c4a0804717b6 0x42c541894f12e2 0x223404286410f62) (w 0x55c05281671292 0x24fc09480290592 0x24e0b38948810b 0x1dc50e83b50295)) (q (w 0x49e01480928237 0xe7c4b08bf709ed 0x4242ca8a7d12e2 0x2161648085024e) (w 0x2882093c19b1295 0x32fc4aa82b10fb2 0x1d34164800f008e 0x25c41cf896100f6))))) (q (q (q (q (w 0xa40c6810914fa 0x2140938939014a 0x2792042c0290126 0x1ec68e8c7510da) (w 0x3743208a17160a 0x28d41898a4b073e 0x6341648953120e 0x29404281290052)) (q (w 0xc3a0a2c1271272 0xe7c50b80251cc6 0x289417682ef00ee 0x4a41648641001e) (w 0x24e40a2810501fe 0x5160c680a5024e 0x444c04784a11c51 0xb241d2830f04ee))) (q (q (w 0x444c06e811a8297 0x2f5208dc14b142e 0x2f6c3ab83bb0bf6 0x2fdc320804908e2) (w 0x254c4f282ed150a 0x46c50b82c90252 0x6340148085028a 0x54653889508297)) (q (w 0xbb44aa83411f16 0x4a4164864116fa 0x25041c78075129e 0x128413c80b082cf) (w 0x13c02484710296 0x255c4a981670012 0x2140a2811b127e 0x254c1dd818d0052)))) (q (q (q (w 0x542027c145010a 0xc3c14e81d710e6 0x30941cf894d1282 0x3c512895514a6) (w 0x41407f864116fa 0x1d40c9894f127e 0xb244a989571272 0x51404281290052)) (q (w 0x19c40a8404f809e 0x18bc4a48bc119c2 0x253458187330bb6 0x250458281a9053a) (w 0x251c0f9839f13ca 0x190449f81d7142e 0x253c1898a4b111e 0x1d44838a350326))) (q (q (w 0xa416489531272 0x13c0a280850252 0x2c43a9886c8237 0x842058c4a50fa2) (w 0x18cc14f8785106a 0x25040d480b112a2 0x12c02881f313ca 0x37432081d7142e)) (q (w 0x253c1898a4b06fa 0x255c03a8907146a 0xa40c682c912a6 0x13c0a280850252) (w 0x39c512404b8236 0xa41648093240e 0x12c057839f0172 0x25441ac8f8a809f)))))) (q (q (q (q (q (w 0x25544ab893d129e 0x1d5471f89410fa2 0x13c4a9831303e6 0x30fc05c802906fa) (w 0x12c05781050592 0x12c057810512e2 0x1e946948202809f 0x11c4aa8a091792)) (q (w 0x165460a8a4b12e2 0xa416480930212 0x13c02580b9015e 0x25344568950810b) (w 0x4a2c5ec81d7165e 0x296460a8955180e 0x1d44a781091c7e 0x292c1dd82028163))) (q (q (w 0x46e03a82c90626 0x2a2471f8a330399 0x61a0a2c0750592 0x5d40bc80790046) (w 0x312c1cf8b6d02fa 0xeec0a28be5039a 0x46c07f800f0f4a 0x24f40cb89390162)) (q (w 0xa40c682c912ae 0x1d402780b9015e 0x12e025808512a6 0x42418b805f0311) (w 0x150c50f842a809f 0x24e40848f2f0aa6 0xa4049893d032e 0x12c8f989530172)))) (q (q (q (w 0x21612e8b7480bf 0xd6429d804f244a 0x24e402f8955008e 0x16549038197128e) (w 0x254c4ab8093127a 0xa40c682c90172 0x13e02591f30632 0x3c50b81230fc9)) (q (w 0x62402882810c82 0xc5c53e81290b2a 0xca02fc1090592 0x112422182610146) (w 0x3c21581550392 0x47c1b5807b0c82 0x61412680510122 0xc5c53e81290312))) (q (q (w 0x4b02019c1090592 0x2bd496040a38ab6 0x167c2d2842b0146 0x49c4a589390066) (w 0x24c0c6804700be 0xa402591f312a6 0x1c8c1064033809e 0x254c014803312aa)) (q (w 0x2e6a051c04b23e6 0x8d2058c5570d1a 0x20f44658a1911f6 0x2434485891310fe) (w 0x45fc4a8874f122e 0x28c02f839f0162 0x255439189470e52 0x255c04987390066))))) (q (q (q (q (w 0x47cc014818d12a6 0x4a402583191282 0x21454b4033809e 0x12c8f989530632) (w 0x29fc0388954809f 0x24fc4ab838f0da2 0x254c049888d128e 0x2bc014804b23e6)) (q (w 0x17e2f18033014a 0x27f4038c23512a9 0x9744a7805f12a2 0xe3c05483191282) (w 0x245c41e887f127e 0x242c50c890d1196 0x1ca43a7891311f6 0x2bc049888d128e))) (q (q (w 0x255c39c804f014a 0x47cc01989530052 0x2b9c038405f8096 0x21fc05483191282) (w 0x24344658917107a 0x244c47d890b1432 0x22344a387290e9e 0x13c05280af0126)) (q (w 0x254c01489570e72 0x253402591f30066 0x2aa491d407180be 0x2161b783290f9e) (w 0x2fcc33d8b99129d 0xe3c39c8b3d1a86 0x33643ae8729211e 0x2144aa90630ace)))) (q (q (q (w 0x17c4a6807112a2 0x243448589f91432 0x251c49c87290e9e 0x1ce41c7888d0326) (w 0xa44ab8093127e 0xcc4a980af014a 0xa6027804b23e6 0x291452e825b13c5)) (q (w 0xce3e18dab156e 0x2b32025c6091281 0x2a9a027c49f0cb6 0x1da4233405f8f9e) (w 0x263c02c8e3880e3 0x28e3e48f1e8127 0x2d2054c6691281 0x1f1c37840b18e96))) (q (q (w 0x46e2d28400816b 0x22ea091c1271271 0x18ac7ae41278e8a 0x52e39f8a12828b) (w 0x16620a8c19d0ab1 0x168c62e41558342 0x5ce397827282cf 0x488a0b1c02d02c5)) (q (w 0x1cb48474179805a 0x5f639d8d4682f7 0x1e720c3c6331ce5 0x1f247ad419b8e72) (w 0x7e61ed8d04839b 0x3aea0fdc73f14ed 0x1ab45e641fd8b16 0x83605f921e83ff))))))) (q (q (q (q (q (q (w 0x27ca11ac7452265 0x1ce4910424d8e92 0x98639c92aa849f 0x256a139c739105d) (w 0x1cd433a42778252 0x9ee069871484f3 0x62a143c1911865 0x1c0c6ea418b86a6)) (q (w 0xa663ae910c8513 0x27a158c741181d 0x1e2c0b0409f833a 0xade37e8b2a82c3) (w 0x28aa15cc7c30fe9 0x6bc1d742cf8e72 0xca639891bc8617 0x3512123c247174d))) (q (q (w 0x1d24135435b8e82 0xd9e339840284d7 0x70218ac62b0629 0x1cc453441c186be) (w 0xe9639c8cc08743 0x11321d7c72d1201 0x199c4a0425184a2 0xab61568940876b)) (q (w 0x2502157c2af1281 0x6f44a041bf837e 0xeee3308940837b 0x25021efc66b1281) (w 0x192c4a043e38cba 0x100e33189408803 0x250221ac6511281 0xacc4a0444f8cae)))) (q (q (q (w 0x86e10d89408567 0x2502154c2a91281 0x1ac4a042a7854e 0x196032894080d7) (w 0x2502031c0631281 0xc644a041c38386 0x7b60f689408633 0x25020f8c1f11281)) (q (w 0x7d44a041f783ee 0x71e0e3894083eb 0x2502034c0691281 0x8944a042238446) (w 0x7ce0f98940844b 0x250218fc31f1281 0x89c4a042298452 0x8be1178940844f))) (q (q (w 0x802115c22b1281 0x81c1014201840e 0x74e10381d28407 0xad20e8c20703a1) (w 0x81c33642b5840e 0xc9e103832688cf 0x2e62103c20704e9 0x1cc430e42758e82)) (q (w 0x11ae3a08b5488d3 0xcca0e5c7390395 0x96c0e843338c66 0x66a12dc6010bfa) (w 0x286456486ad2106 0xd4c226419b8e72 0x802237d031121a 0xc7c3ab447384fe))))) (q (q (q (q (w 0xb14136840e88eb 0x37140bd82fb05ee 0x8aa207c75d0712 0x120615981f5086a) (w 0x10d2247c49f1b61 0x1c5c30f86270402 0x4472100cea50d6a 0x5b41d1817506d6)) (q (w 0x44fc576417581ba 0xdae06e89611836 0x126e15782a90479 0x3f441280030375) (w 0xd0c1a787eb0fce 0x79416e82df21a6 0x1d2417c83b705f6 0x1cdc42d8867057e))) (q (q (w 0x6a482482de8007 0x75c0f2822b1086 0x2ea4145829b0686 0x216c77783bf1c4a) (w 0x65439b887f10ce 0x3f61c382bf0e92 0xf3a0ddc4790ae9 0x221c7a286770ce2)) (q (w 0x2d2442d90c31252 0xd4c15f88b116e2 0x3a8c8a6429b8e62 0x71c1ed9116893b) (w 0xe243a282fa896b 0x133e1da8ef4897f 0x429c84a929b1085 0x1426046820289d3)))) (q (q (q (w 0x2552288c8692211 0x2eac4cd4517936e 0x19c412840938126 0x13da28dc94d04a3) (w 0x3b42b3870b244e 0xe640a582cf0f3a 0x2864564891710ce 0x1ce4395874f1216)) (q (w 0xd3c832453f8d42 0x11940888cbc8a87 0x363432485df0d92 0x2c5c036411187f2) (w 0x15665508e9880db 0x156471685490241 0x18ec2374121992a 0x9444868fd088df))) (q (q (w 0xe1c65042518c76 0x158e1c392708a93 0x101206fc0df2469 0x6a42434405814a) (w 0x18c1298e932242 0x99420c84770246 0x19c439683f716ee 0xbc2129c4dd0a3e)) (q (w 0x94749812302e2 0x3c24e806900ce 0x1c8425b851f04a6 0x5c633884d909ba) (w 0x11ba129c37f0615 0x1cac657430b8e76 0xd44068853b093b 0x1c446a587bc8aeb)))))) (q (q (q (q (q (w 0x2b2485a8cfb0d3e 0x161e0ef874913ea 0x44e0c881130275 0x2e3a09dc2b30461) (w 0x71e20085df038e 0xf4426a8d210829 0x12cc716842b1e1a 0x178457b4401992a)) (q (w 0x401c1668d7b07f2 0x2cc45458a89065a 0x12cc511840107f6 0x102c1f54401992a) (w 0x31a21f5cc9507a2 0xfac036840b87f6 0xf7c23a406d8802 0x159c0eb8d4887d7))) (q (q (w 0x2b2450c8c630dca 0x196c8e144018d42 0x35cc83a43d387a6 0x103a23aca191cb6) (w 0x242c43389f91432 0x3a207c917121a 0x286a2cbcbf71d0e 0xaea2ccc0e32312)) (q (w 0x2ebc1f3856722ca 0x218c17b45c99cce 0x197c18f81df1076 0x8aa2f2c3891cb2) (w 0xaea2f4c1d70352 0xf7c1f3816f1fc2 0x1e722f9c41d082a 0x11d443a45fb9572)))) (q (q (q (w 0x31f458c8c768bfb 0x6041f383f70602 0x6740a8808d215a 0x28641a09090811b) (w 0x60641b8835088a 0x1e7a180c71d04b5 0x88c18b4027804e 0x9fc10144458622)) (q (w 0xb4408192310622 0xe7c0bf891e8c13 0x185e18f8e5882ff 0x8c611891550459) (w 0x39b230cc6a10ddd 0x6ae11f81ab052e 0x83a11fc1c51601 0x2cd230dc38916b2))) (q (q (w 0x9b61488bbb04da 0x10c201fc34b007d 0x3c411442918d66 0x19409d4229861e) (w 0xe343568c8480cb 0x18cc0ef88d88277 0xf5c18084d48c3b 0x420c81643018cbe)) (q (w 0x2ff43ce8a291c1e 0x187e3ae87410bb6 0x1cc433e81b50bd9 0xd7433e8be90bdb) (w 0x10fc473435d8e62 0x1a2c038878d1412 0x1a420e40718ed2 0xb6c485464b8152))))) (q (q (q (q (w 0xcc43c842db922e 0x32d2198c3ad1742 0xad437a46518b22 0x3bda15ac6cf15c6) (w 0xf8c0e281611846 0x7bc01881d082c3 0x164435b8bd08063 0x1a2415786f883a3)) (q (w 0x2d3492e41ef87c6 0x195e35a8d4d055f 0x804313805309f1 0x3a9438b86b513fe) (w 0x1a3c37a40538b26 0xffc21582018932 0x39470b405380a6 0x305c21544f985a2))) (q (q (w 0x23e04785088cbb 0x17542e885411f29 0x1eda284cc11141a 0x16342158f9d0e32) (w 0x278a2a0c50d0f76 0x70c17745d1837a 0x169c1d48fa48cc3 0x7cc0858c148cc7)) (q (w 0xdb42e846678632 0xc6456e45d18632 0x19ae01489448cd3 0x2ea41c381e50a05) (w 0x11942e945038e76 0x1f0c62287670aae 0x41b467344658b26 0x174e3e18c451b56)))) (q (q (q (w 0x24fc58882e91279 0x36ac69e868d06fa 0x451a174c1cd12aa 0x19d67cc866d9afa) (w 0x1e5233ec68b0855 0x1f2469d868d228e 0x8f419b8ad08d1b 0x17c34686bd0856)) (q (w 0xcde6d587671a76 0xae64cd8d9f0571 0x3cc435e833d0759 0x1f2425c8545199a) (w 0x12e428e433d8b26 0x1f2433a43ad8ede 0xa8c8b346758b26 0x1a3e280894a8d1b))) (q (q (w 0x12d41ed80c90741 0x2534007840300d2 0x255409c8e0b0ffa 0xe864fc8951128a) (w 0x174a348cf951779 0x174e93385571702 0x140c375850f076d 0x2be406680d30996)) (q (w 0xd4c09c82bf1522 0x216c2e989550742 0x245c486887f10ce 0x3fac4a8873b0e9e) (w 0x164c26f872b129e 0x15542a28f4a8273 0x12744758b690516 0xe861a9851f0e56)))))))) (q (q (q (q (q (w 0x33443b81e52189 0xafc2b18f7915d2 0x322c4a2893f06fa 0x18b40f781cd11e2) (w 0x1cec1a983a119b6 0x19b40c6894f12aa 0x1f2474b85d50a3e 0x1e5c09c849f0152)) (q (w 0x251c34785930e56 0x100c25a4139a562 0x1e940f68a088743 0x327c55b8d2b061e) (w 0x140e16483190ba2 0x10ac2ce8b670675 0x1f040b180710bc2 0x22e20b1ca9f1a76))) (q (q (w 0x140c1bb450f8792 0x106c2a2927c8a07 0x12840358e9b0346 0x2cb403484b48bab) (w 0x4a7c49f8f1318a6 0x100c36885d51272 0x33443658d8e896b 0x7b42c9840316f6)) (q (w 0x19b61648319061e 0x143c26484531899 0x1bfc7108c6b2066 0x19b44a686710bb6) (w 0x2b2447d8d6703ae 0xc3c43f88cb13f2 0x242c489800f127e 0x11c3fe8917121a)))) (q (q (q (w 0xb2433483190052 0x25144a7874f0cce 0x255436885930e52 0x40dc913841a88a7) (w 0x1c2c33b84a100d6 0xd840b987011272 0xd6494488291a4e 0x100c25a893d0a76)) (q (w 0x27e448b887f12aa 0x1d3c4858ac9121a 0x4d449e43618e52 0x1324380835706b2) (w 0x1bfc81990930a1e 0xd844a686710bb6 0x232c4fc88fb129e 0x114c3a7890d1226))) (q (q (w 0x140c4aa85930e52 0x4d609c868f0da2 0x4d609a873b129d 0x1c021b0ca1705e1) (w 0x42c40b988970cee 0x4e40b1850288a7 0x44e403281a482c7 0x2a4708927717ee)) (q (w 0x1ff40de81ef093e 0xb2433481cd0632 0x1f2474b894518b2 0x12d62c98951093e) (w 0x46417881491279 0x4341be86f7127e 0x7bc6de8c8b11e2 0x3a5c24f80a9038a))))) (q (q (q (q (w 0x5263e48c590b26 0x3b449e8c8f1709 0x38442ed8ccb2272 0x253c28f8149129a) (w 0x254405487c91d2e 0x242c43389f91592 0x164c3a78917121a 0x12d439f82f512aa)) (q (w 0x10aa0a4c13902c6 0x3a5c2aa85450d76 0x3a25ac5930f92 0x1ff40d281bd00ca) (w 0x199c33481cd0632 0x4d40a440658b26 0x13f44a4868f0e52 0xe5c37382f0826b))) (q (q (w 0x4342b286f72202 0x7bc6de88f11916 0x3a5c25a849f038a 0x19466d85930f92) (w 0x3fac3e484b518b2 0x58c09a86290272 0x1964a392b10d1e 0x3c618680f1044d)) (q (w 0x4d639d873f1329 0x41c25d8177001d 0x405c1fc80c71876 0x3fe07f83168273) (w 0x19422781391291 0x10aa032c68f09fa 0x195c6c581498932 0x1f242c98ea50e2e)))) (q (q (q (w 0x333421541639a0e 0x1c669d87c100e2 0x2ca0f7c1f70455 0x2ce0ce807b055a) (w 0x2d2a032c065128d 0x2e8c6498db90936 0x341c21a86b50b36 0x1ff400742278f92)) (q (w 0x25a030c06700c2 0x3f140c48d91011e 0x161a047c1090cc6 0x13cc27b871907ce) (w 0xab60c88ca2812f 0x80a186c3a9011d 0x1bc3de83170506 0xa0e076809680df))) (q (q (w 0x339c62244359716 0x11b405545038f86 0x18403b9139082a 0x449c49c8e9b0942) (w 0x253404783db127e 0x11c1a9818d127a 0x255464088af1f5a 0x1ff470585d3001e)) (w 0x243443f88cb128a 0x1ca439d874f122e 0x19431e868f0b26 0x61929e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,589386175345965061254313895192861027401758),(3,51509978373943148108789027979674042372),(9,10920940892388331790341),(11,1459212463857246217),(13,3099219652964123844614),(16,596749970605233053198351302801),(19,118211795296389),(20,12281348129),(21,139103723774005),(22,16175112405),(23,108312298430598),(24,42540427889220429376047691204699529257),(25,77078356066362032928514100),(29,1044958821762605192),(30,572010483016966175),(31,11363757363134139375636),(33,886458763716739102561779728391),(35,105015642398841),(37,16711606312),(38,8560320691627848400948),(39,1139543212849668321),(41,2854842513474000277851872620734457832185118893),(43,1148550411634647175),(44,139102516093015),(47,1139543211977056444),(48,42374010713466475505754295094355607605),(49,9195020328),(50,140201960611880),(52,9195003944),(53,9731907624),(54,9408848402120197767220),(55,42374213537564627163338301114913308713),(56,9408979020804720877620),(57,1126024165750628404),(58,2040039),(63,38083487868852574695555102),(64,8707854109071897763973),(65,14430150752),(66,76473450434696947499671604),(67,106389051217826614702506001),(68,16175022289),(69,370272078236985594391291418254612587675654),(70,7012935998991562727591082627997072974039609458429679113494732460140568670),(73,945850874260566779193022922783),(74,111225344864159680141066285),(75,8377266582831491193191153260748841),(76,111230030490280091118739497),(78,86871888371745),(79,631416521285304317371212767284),(80,1144053407936053374),(81,9408924968811891450064),(82,15033679905),(83,631416521322206814367086944308),(84,16175145000),(86,4219251282054889266484086431613062),(87,10604478497),(88,14362271799),(89,62870525909568882736169000),(90,1148554810285105371),(91,15033376855),(92,15033663521),(93,963886880704634934),(97,4612194981816908029997),(98,1148557009912316124),(99,1148544913673740498),(107,86321663205428),(109,117107988783156),(110,86321663090740),(111,999917329071710357),(112,140204578554060),(113,117107988668468),(114,702643465285042229),(115,116558702747783),(116,116558702747701),(117,13208364209366676987945),(120,472950223541218124266982146088),(121,1787976884513071108),(123,11807303344999421444116),(126,589407609877630692957803610338733404258335),(127,7010587004609114661011),(131,1044958823239434373),(134,68010010372108977739907124),(136,9372026980363983839378),(137,47189460025189667374672633244995002388),(140,37783396506504934216425501),(141,118211392823431),(144,1148538315932868765),(145,15033565217),(146,9445872500154973216928),(147,11437553313092724973609),(149,139104932995112),(151,54168616996346511123495073786259685382),(152,16979255381),(154,126456051998839),(155,1711436585126035507),(156,1148545463832289495),(157,14093884498194169913391),(158,10603995169),(160,767558489956258389309608083460),(162,13208377720165559361615),(164,1085491219885859022),(165,11437526295343385714710),(167,1031427681042202664),(168,923325345322639495),(169,544759510679549850211432243333),(170,1013430876330254481),(176,5192923329040936266926642786893864),(177,9408924972660920426711),(178,2576145825548438628967520579952672),(179,140203236450511),(180,75263528333258758328188980),(181,9445872508401713111253),(183,11363649242107862130708),(184,23295269539056777232529073987403337608952080556133),(185,1711436583985127484),(186,77076068372827429485453364),(187,8560329701575210754183),(188,9298280535365206507668),(189,1711436586065633325),(190,544994935452770372),(191,4888612898608763952217470113390737),(192,27131945508485612006701016686742695328099204505641),(193,8191075032088595030158),(195,108203214796074095909134377),(197,1878069771338424340),(199,8458022326779394266463513256206342),(205,1022576860346047418264533614639),(211,37782916828106973113630756),(213,6004048859929574453011395905953833),(221,106389641527147772424486943),(222,95118829191208),(223,95118829854760),(224,37783211921960161851645981),(225,90718635196456),(226,125905154768936),(227,1040457422299242536),(228,95118829854772),(229,42540184510202357164639385862770950206),(230,9408924968811555643564),(231,125905155432500),(232,1085494518890553551),(233,1026915284114505769),(234,1026915284114505781),(243,21460573363691889757585447),(244,1072087509819083444718221467677),(246,100617059360808),(247,70126220726134249444401192),(248,127005338427432),(249,100616522227752),(250,127005875298344),(251,127004801294376),(252,1085493418908516485),(253,11437526295343385714695),(254,76473450466227646342152368),(255,38387896246749454301323311),(256,77380144857960215316136109),(257,1035923583015108649),(259,101717039816745),(260,1072091741612741830889848610857),(261,38387564200851427920691238),(262,1017933926738600083),(263,314474553374966073163514363964),(266,122106193763030707904880672),(269,97317987590184),(270,42540448154296152099453737660669599901),(271,1085487370252877960),(272,990909028358987828),(273,101716033871912),(274,101715899654184),(275,9408924972110761418792),(276,574461306762619314506298589224),(277,8560081975006121230376),(278,8560118003803140194344),(279,8560118009300832550952),(280,574473698252265853157117050920),(281,1032506375812097156255091974197),(282,1616862092596797462),(287,8449437548705657290792),(288,35062427716426863030337565),(290,125908376854675),(291,32946918338680239438643249),(292,1085494519159070806),(293,7464689340271032738699967931498541),(294,113945095885355379520225302),(295,38388007003782237519675484),(296,527400240132078506991663095849),(297,6287762397741464527086069668421650),(298,120960574529670),(299,9445746396616157536401),(300,33551454981412405790564396),(301,70126147164355527891656745),(302,127008962437172),(303,1022420481855356980),(304,38388007003777839204311069),(305,93997819861729392307134505),(306,113812608000135),(308,4685927890723740713001),(309,1052364497245899770231578312751),(310,7464659632430172956683038963916841),(311,123709353992340),(313,38388007003782237519675452),(314,7748194943147648823081680679305247),(315,37783396443427600794378269),(316,4169459613248996679725),(317,31435797993682744155455493),(321,8377266582831490986025017424551959),(323,4686017987455299608605),(324,886442145340542829720847048774),(327,217707530518559),(328,34438037446718363979876512228184744485480835694636),(329,37783101241478125596180500),(332,115464222261430140369600559),(333,2535581002713177048481295260352516),(336,111225344855152483302187025),(339,97318524297256),(340,132503030849576),(341,1085493968328663145),(342,36574359943347429515190301),(343,5192928283823850755916473766117553),(344,945894393560867997995703713862),(345,132503030603816),(346,2854841154338435447385114712755921550065139753),(347,881489780646695517812570234948),(348,631422266118178928759392354356),(349,13208440776058035019846),(356,12282388532),(357,136904567095336),(358,12013690932),(359,314473344264683521396938883134),(361,837769598262722613),(362,500916249433725891381393812782068896497708),(364,1387141674136010772),(365,113945538607230190979817513),(368,314470926191642825358326612016),(369,21103441779643301547947994440788197420),(370,103916265185332),(371,101715899752500),(372,792358703055987880199271186485),(373,846777896962129972),(374,846777896961998900),(375,828760198978109492),(376,846774597487591476),(377,846777896022474804),(379,1396149973036613654),(382,120410818715796),(383,75263933868855918030454837),(384,75264081870705449968771113),(385,136904768413748),(386,224858516987950),(387,14020088505352818434077),(389,64379912125489617480097833),(390,5172608729671458891222941181403177),(394,455617248347862558440222941285),(396,101717106917416),(397,126035128889807458127020068),(398,13577366650333441073193),(399,136901613223976),(400,9408979025201760682172),(401,136351858475061),(402,30528955852337957577236509),(403,136351857418281),(404,113949818819361076144414740),(405,38388007003780588386484328),(406,1031442526463115316),(407,130870721258093759498174490),(408,5192923331761425220945029906153630),(409,172884213976875017562918399795935517581332),(410,1148550411634589911),(411,9408979020803848462524),(412,9445872500154033217681),(413,1139534965237276850),(414,5172611204040269507005161776857245),(415,1085494518219137190),(420,4259926916113732481060309520964802369118568479),(422,51510160955242453305135406470371016710),(429,8620910540316525224013882622099503),(430,37783433336941040000999469),(432,6567824606746253623348),(433,1032506373524700886170258415676),(434,842263300809064500),(435,7464808181607777688554819541139497),(436,139100905914525),(437,631411988735849494144059744308),(438,139100905906228),(439,139100905775156),(441,71335183677961896652873934),(442,1139532765945569479),(443,631425893449107672498221777078),(444,9408969982263881269300),(445,314474553079800153585719427120),(448,213859239821343),(456,15090877873997717250080),(457,15385156547615750807578),(459,140202431144086),(461,4685900878472496381983),(462,38387674926326574932664340),(463,105015642783903),(464,76171182104282706247458856),(465,140200551743647),(466,4888575750733817389420529544822816),(469,35061136430830904479580180),(470,9408852907918982635677),(471,3732404118460760474107254697328692),(472,33854018585813373099032620),(474,136905372803112),(475,6287839156976330528628998995689493),(477,136904835899432),(480,309519165702405850142901403680),(489,132506520756360),(495,16712015912),(496,9445872500154502996125),(497,132506789388328),(498,37783101282031962719256605),(501,16710533160),(503,63473212966840619965446290012455157804),(510,64987511328579828742283317),(512,68625756456078315395662742737931534439),(513,15638241320),(514,554644894781942614430752956438),(516,77078208559968937770721400),(517,118211795296391),(518,1148557009911996468),(519,7646782895129944035435735413088278),(520,990909030036832393),(523,309519165370220336678976094228),(527,37480722248666069948809260),(529,15053106167432971141196),(535,3300910481552998296393927656567620767825862692),(536,933444573054567718107344601165),(538,562197982910791166424305245268174619189289),(539,1459226208289464324),(542,123709353599123),(544,77380587633869427754893521),(546,7010587004608040738856),(547,7564052382712339865754),(549,1148554810285105300),(550,1032506372676056076587421311017),(551,15638257704),(553,119697676230356389088313404),(554,933445177628180507861923258416),(555,42540468503563585627910612355464724636),(556,886400735498763035597200941135),(559,81073589989720068),(560,38388006967746293205024828),(562,631425893449107672498221351069),(563,9150666052579048063017),(564,765124324423195948499975774261),(565,933445177628157989863786602583),(567,64379912125497863817306153),(568,1121500773101920308),(569,860287595594170409),(570,1022603457747123634779745738814),(574,38388006967746293205286972),(576,72846303851792363083071528),(579,801730903558037556),(583,8892375605650248097928),(589,132503634845736),(590,309521584181288437595578474516),(595,314474553190431068535262732341),(598,886396201694690895436865437737),(600,5192923331756370241040753789149225),(602,1148550411231879325),(606,8523364151434700537988),(607,1396185707164614678),(610,8486074299786130284597),(615,136905372737576),(621,6287802019076571733857219320627204),(625,9335133490566223077428),(627,71946858836378165180739819467572682773),(628,51176819471702395435077741809009590276),(630,114859316629765052525092893),(634,37783101291044113199169589),(636,64382863883806373038817333),(641,77078356133924276428005536),(643,1085484616305680487),(644,1153061707440627872),(645,126035018123768025208995866),(646,1148550411231813822),(647,881448370989392170525762691149),(648,520014601475679303397798156758848247529525),(649,117111142899764),(650,586817734834412952495115804692),(651,68177841807444),(652,29319882571365127322697757),(653,1032510909394601170611904880681),(654,9224385467181551575197),(671,4361032538129263103672664084357151),(672,77380661380312226233753790),(673,1441214007326711853),(676,299617157098853690537144483871),(677,1139540462795194525),(684,117111814070405),(687,1139536613564719249),(688,7637672709877039988872),(689,35061062625840209923923988),(698,37783396506504935760109597),(701,1824010081726464031),(708,9445872513898263322677),(709,15101255893),(711,999917329071726749),(715,64987621946024667106132100),(716,9187446939737511731252),(725,42540448221151261597998151962686292172),(726,1008928926440464542),(728,633901773896658352168087757010),(737,1139528917520195718),(740,532378597727203238605038067774),(744,1139511322648936488),(746,70125999572398986744700968),(750,6288121451133903653367543031586869),(754,616563355253274272528675012630),(756,8560081958505124519973),(758,107599010100150317097590829),(759,107598714970261185723138084),(760,136901614297128),(761,338955801356834157816193835365467410546708),(763,69288544861295081010345010651770241068),(764,140204712845525),(765,38387896309803694757904416),(766,794822490518613664198306881598),(767,1032479775865302696978226315317),(769,257522056057331805708100116512),(772,69521167556555819269013545),(778,7261652348468857451956025294110743),(779,136904566013992),(780,765085332285332756179924254773),(781,63478344906699133715565038659361538103),(782,4685981958108659228713),(783,520010942184180883266804128604303265316908),(784,4612122901679660310548),(799,14093884489946423287870),(800,81922609283100),(801,136904298184804),(803,122060220391571),(805,1085481872560005160),(806,38387674687635794681921556),(808,9445818456959310553295),(809,70126147159865127840481333),(810,8560302679977849061511),(812,140204444623077),(814,77380144799409572540940448),(816,6789203541231573303336),(819,968374534258720808),(821,3624304673),(826,1148557009375469783),(830,1139543212782469326),(831,139102651064479),(832,314474553079777633937912414293),(833,37480722248663321169739820),(835,132506520928461),(838,13577312605488242499601),(839,15033376853),(840,8302025744948516880543),(841,314470019275912685748916494374),(842,65894390201306268851945617),(844,122060220833990),(846,10920981455022487576612),(856,39553203962141909099522012821036251266362131152917),(857,38085258954455229361668140),(863,2576145825246059586599376893771807),(870,130568674500338612504674366),(893,8377402724799867251619418779992086),(895,13134644792563942072388),(896,1711436585126035516),(899,115154243070420634778779670),(944,4612240023311276949550),(947,1148557009174143191),(953,9799082121),(954,34155881083295567496683549),(960,14093884491595690663998),(961,1148538315798208669),(962,124826276857169123924754470),(976,1720444884026638398),(977,1445725306757038142),(978,846777896961876020),(979,1157563659545469103),(980,1157563659545428159),(994,138003005079700),(997,1153045214564942042),(1008,1013431976714780832),(1009,218254266122244),(1011,213858904293420),(1012,222652312633348),(1014,4095564532965345116164),(1015,1441255792191021088),(1016,15385147558008749203476),(1017,1441221706256875551),(1019,11843318661460032880688),(1022,122060220588179),(1023,3252489),(1024,1153061709319880926),(1025,8449622217735689380000),(1026,3318031),(1028,3547409),(1030,999917328065093779),(1031,25993934493262710520725508),(1032,299617157098853691636656283670),(1033,3514653),(1034,38387896309794898530533407),(1035,1697926885889466390),(1036,3318043),(1038,3137847),(1039,3547421),(1040,1153060608667254963),(1041,356563305674173427034991362077),(1043,139653412757623),(1044,1711436586065502237),(1046,8560329705424642687109),(1048,3252519),(1049,38388006931716393587351584),(1052,3449129),(1054,3547433),(1055,216057927548972),(1057,217707194990636),(1058,3320792278522472734724),(1059,222105241501740),(1060,224854020571180),(1066,38387896201690914952200230),(1067,1148550411634614448),(1068,15790975927630359339028),(1069,3547445),(1070,31133160660864922755940356),(1074,76171182117838041390874820),(1075,3547447),(1076,222657145061452),(1077,1032478869355459468289835966483),(1081,38388006967746293204910118),(1087,3547457),(1088,933445177517486532621052477519),(1089,103915594154037),(1090,3252549),(1091,3318085),(1094,1013428127953821748),(1095,117108525670452),(1097,127243944051482240049889330),(1098,3252569),(1104,3416405),(1105,3514709),(1106,3383639),(1108,1783478785128718412),(1109,1139547610023682263),(1111,1878069769794920477),(1112,1387177408398270484),(1114,7748667831708851914846762539794462),(1118,314474552489432272435614580767),(1120,3514721),(1121,138544975421525),(1123,1607818055877165076),(1125,3416421),(1126,3449189),(1127,9187564039927376830671),(1128,14362091605),(1129,292187098531873319065309487142),(1131,3449191),(1132,38387564205356124442370086),(1135,1139543211977195725),(1137,1387155418031472669),(1138,4685936917164583174191),(1141,36574359997418663395590176),(1142,7748194939218307931000001173766188),(1143,990909029970133125),(1144,9445881516149850865823),(1145,33854018585804027250196524),(1148,124826276857168574034927678),(1149,3481969),(1150,126034354072493372836585513),(1153,38387859407305048609521695),(1154,117111210000518),(1156,1139534415078260870),(1159,36574286183420223587663913),(1160,138548934582325),(1164,6247269378149671555080554283057156),(1165,6247269378149671555080555692457990),(1167,72845455256526777952116878),(1168,140204444524769),(1171,14020088513050473963580),(1173,1148541614467227795),(1178,1720444884227964975),(1181,131951059410985),(1185,116556286443604),(1200,828757449729155124),(1214,38387896273771601955577897),(1216,126451958226985),(1218,1148550411634647206),(1219,2576165636820860997555479705477161),(1220,1720444884026662943),(1232,123159530381396),(1239,9408979012007419551796),(1245,292188005484523999757662208041),(1263,1441184869798633501),(1265,846777897297674292),(1266,1121499673590530100),(1267,9334881264244320411700),(1268,14093884498194169839678),(1269,38388007003766291043885087),(1271,520010942184143745065625499635463871643692),(1274,3383607),(1275,14093884498192760234015),(1276,3416445),(1277,7564052382712138514580),(1281,1860056471401062422),(1282,1153060607928557725),(1283,38387674665116695624130580),(1284,139100905914420),(1285,1010265461698397453190494371872),(1286,140202833862860),(1287,138003474981012),(1288,77380587629365827590594708),(1290,38387564200843728721977375),(1291,103915527053364),(1292,3383679),(1293,1121496923536261172),(1294,846777894210412596),(1298,828760199582089268),(1299,1148557009912430812),(1302,4686035991408582983709),(1303,1148557009375502524),(1304,1148557009912299708),(1306,9371774752391269875764),(1307,1445725307226800183),(1308,140204713124072),(1309,8449455560355388366900),(1310,628941248031114869486241693846),(1311,111225640025578959729721392),(1312,633902378027517761154866208951),(1313,9445881521099398504638),(1316,15637348452),(1317,828762948495392820),(1319,127008962699430),(1320,1017869596650553384),(1322,626470203840285498540880658589),(1323,127008023134358),(1324,1013428127752511638),(1325,123709488201878),(1327,122060220391559),(1328,140202162249863),(1329,1720444884831944759),(1331,1022420481855488052),(1334,1085493419378278533),(1335,2629943),(1337,1139531116677685405),(1338,4686035974915774218269),(1340,4612068853535994019869),(1341,1139527817807241268),(1342,968361341596360756),(1344,3320765255823988736044),(1347,959370087072161844),(1348,117107988676660),(1349,118210855846020),(1351,14093884491596093481054),(1352,4464580473187998277652),(1353,120960709206164),(1354,4612194980714644938793),(1356,9408979020803646873652),(1357,139102919499972),(1358,1139527817807241364),(1360,121510330744989),(1362,3416373),(1364,9445872508949925167261),(1365,118211594150023),(1366,1031445275242373267),(1367,117111746961555),(1368,131956697145449),(1370,7859141735599918260276),(1371,140200551833772),(1373,34155880916661280966967316),(1374,59487313999912299240833095701996822626),(1375,8458398706495535807934369781587988),(1376,3449209),(1377,36574286156372233718849553),(1378,36574286156374983437443101),(1379,299617157098894247123516391441),(1380,3383655),(1381,8302021238599640678559),(1382,76473450493253093336817872),(1383,32702415033070578003113040758655086730851008004100),(1386,1139527817807241237),(1387,1148557008301629628),(1391,15385147572855914594364),(1392,124825944802264998271008838),(1394,38388006967746290587664416),(1399,37783433413493434687594525),(1400,309521886338902304169849552916),(1401,14020097521897922011165),(1402,990910129816969268),(1403,1017935026518900883),(1404,11363716799950899028004),(1405,117111746961556),(1406,981901830580838548),(1407,118211795476532),(1411,1396185707164614694),(1412,14020520860264573075516),(1413,1148549861475516536),(1414,314474553190408536241461411878),(1415,8449437545957482864692),(1417,136901613240372),(1418,13909417040410885677094),(1419,118211795263540),(1420,117112150016204),(1422,1396163716932059167),(1423,31434358922440823179313160),(1424,14227873879),(1425,59485447827562119218148078881163542566),(1426,11437512784544503603238),(1428,1396185707164639270),(1430,86321663098932),(1431,1121496921522806845),(1432,990909030103826484),(1433,1044949475913769093),(1435,10920981453922841731110),(1436,11437445230550093045801),(1438,14020097521899533074524),(1440,828762946817654836),(1441,8855464076159572877366),(1442,4612235521360111583261),(1443,35061136435334504106983456),(1444,35061136435334504106950676),(1446,9445818464106941382829),(1447,1153060607525888052),(1448,140204578291884),(1449,37783433390988081404280864),(1451,14020088513050473570349),(1453,11437535333328965910550),(1455,14020088513050675093573),(1456,86867257516055),(1457,76473819184913245789143092),(1458,4685981958111276490793),(1460,85767611654165),(1464,4612208498112744235040),(1465,1157565308677881968),(1467,127557309071495),(1468,1139511871331786804),(1469,1044961022799028276),(1471,860291444220592181),(1472,10469482549),(1473,1720444882952634419),(1475,1396163716931960863),(1476,5192928284428276736200244093747253),(1477,93696104915636158239940630),(1480,314474552710793190325012996128),(1481,1711436586065690677),(1483,126035128835757662777286697),(1486,1126024165952250003),(1487,959367336615452819),(1490,93091826531820773950365716),(1493,1720444885033213983),(1494,139095066730549),(1495,122060220833942),(1496,1441205211099373585),(1497,9445872508950931685428),(1498,140754199961652),(1499,702644564997996597),(1500,255041944517008944324290019359),(1502,8302025743298779676831),(1503,120960574455877),(1505,1044949475913932933),(1506,120960574447668),(1507,118211795779732),(1509,8855464044823222714428),(1511,77380587633869427754893516),(1513,14093884496544566927454),(1515,115758484614792717451845673),(1517,139650795937950),(1518,1044962122512515238),(1520,117658348609669),(1522,16980295892),(1523,386275075358352202929442988064),(1525,1040455223410835663),(1526,123709756727494),(1527,118210788761747),(1528,118210789040275),(1530,1013430876330262687),(1532,1148554809278128180),(1533,5172640921855542077620071496843420),(1534,38387490413869084560539692),(1535,2393604140929220610521119093997616),(1536,15385579921719079895100),(1537,85771907293237),(1538,2393604140929220610521119093817382),(1540,77380587539285588571758798),(1541,103367511432038388318232598),(1542,287236245327382478658266857508),(1545,1153060607928934560),(1546,828762947891413044),(1548,9445746390018416697501),(1550,117111142457365),(1551,100066162565253),(1552,950360687451996212),(1556,138552693170293),(1557,990909030104014900),(1560,8855473099851636269140),(1562,37783101313557160110850077),(1564,631425893449107672498221555895),(1565,1148541614467629206),(1566,34155954712645874571542550),(1568,1148557008301646030),(1569,68010268689594545123598486),(1571,1148557008704381143),(1572,116558701961237),(1573,138551150108828),(1575,1153045214563803169),(1577,8302003194510894465076),(1579,314470925933343354736590848032),(1580,1153061707440644256),(1581,108203214782563847118823462),(1583,1148541614467727510),(1584,314470925933343354736590790688),(1585,63477898356985088577031112086896042078),(1586,111225861386506744732450857),(1587,11843372712352746872892),(1591,14020097521899197399100),(1592,8781650092015765151889),(1593,1085494518890414216),(1596,7933059332778235560071),(1597,990909026547179654),(1599,9445867996554876018844),(1600,11807051246225162838048),(1601,9445872504553489522901),(1603,1085494518889906311),(1604,1135007172124975158),(1606,1135033560404377661),(1610,140202162692303),(1614,77380587588826834210037908),(1616,36574359997418663529906208),(1618,38387859407305049414828063),(1619,125358553636981),(1620,32946549349750620708782124),(1624,8855464076159304409142),(1625,138553766912117),(1627,1148550411231920335),(1628,7748766872050815134043690043424806),(1635,1139534415615680711),(1636,68627683121558699099494753616242483238),(1639,1126026365982359730),(1640,1044958823038181559),(1641,31131979875570177766735876),(1642,1153061709319749822),(1643,9372026980363983839438),(1645,126459139006569),(1646,14093884494344469831742),(1647,1837530776884428881),(1648,8322211925),(1649,1153045213960446097),(1650,1441214007192395808),(1652,37480722248671019093557292),(1653,35665599322623819349467158),(1655,1117018059497611305),(1656,1080964524003893300),(1657,140202699579596),(1658,368943914808284803894631276576),(1660,4685981958111746252841),(1661,108202698242201285109932073),(1662,886400735277397602011667947561),(1663,14093884489946423025695),(1667,1148550411634614491),(1668,38387933167259749374681126),(1669,139102516822221),(1670,4685968447862754172966),(1671,1004420928229703839),(1673,118211594543263),(1674,38387453520386983515840553),(1677,1148557009912176828),(1679,14093884494344268242975),(1680,9298167940976811319452),(1682,14020088509750529458235),(1683,14020088509750529450013),(1684,1040453574142976132),(1685,118209782145156),(1686,15385147560757058314260),(1687,14093884496544902029359),(1688,15034138745),(1690,14094708658021262041135),(1691,127008492937426),(1692,1153060607929049303),(1693,1148557009375387855),(1695,933473892936837314568285249577),(1697,1711436585662906427),(1703,107598678076773038438522948),(1704,107598678058756989990314020),(1705,77380587570808036982833302),(1706,33853944789819433645621292),(1712,1441221708136013856),(1716,1153045214564942031),(1717,13208413752811003355174),(1720,7932955736241568268447),(1722,118203875909655),(1723,175925014814737),(1725,76170591758968490734878868),(1730,8892371093253319286929),(1731,33853944789827131569438764),(1734,130857387729111),(1737,122060220809351),(1738,118211594346631),(1740,37783101318059662709833774),(1741,4685968442362444513312),(1742,38388006886672702141603886),(1744,14093884498193632993367),(1745,11843381719552337100862),(1747,37783433336941040001228877),(1748,127008492937429),(1749,1148557008301646014),(1750,89464975227449398050234376),(1752,1044962121573073032),(1753,1085494518219407496),(1754,38388006981251042021662752),(1755,8191322758107861598354),(1758,132506520756388),(1759,1824027674583752780),(1760,1783495277937418316),(1761,1085495069048955046),(1762,1720444884832075831),(1763,8228216247351033626654),(1764,140204444623080),(1766,945856316234855744563084771390),(1768,1148557009912430780),(1773,114859316620751256066301993),(1774,119861197504711),(1778,127557107327109),(1782,1044948926292172936),(1783,8560316187477793636484),(1784,968361341193601156),(1786,127557309087877),(1787,8560316187478465282246),(1788,9335174023513430991036),(1789,31132127499066211769253910),(1790,1031448024021442708),(1791,77380661420845722727334094),(1792,77380661434356521609445582),(1793,1035953266741813289),(1794,936857587298787463),(1795,1396198901773951014),(1797,122060220588167),(1798,118211661054084),(1800,77078319244940828349309135),(1801,1148557009375371469),(1802,72845455265533977341075596),(1805,572017632325533727),(1806,127557308579911),(1810,1396172513025081391),(1811,76473118411319672397537488),(1813,122060220711091),(1815,1441185968370737169),(1819,9335174023513430990996),(1822,1441221702901375008),(1823,139104932864184),(1824,140204444491960),(1825,1035950524204638342),(1827,9335178533710866424028),(1828,572010482547023901),(1829,9445872513900143747292),(1830,1085494519158989007),(1836,16711983288),(1837,14093884491596093440062),(1838,14093884491596093464607),(1842,14093884498192559169598),(1850,120960709206212),(1855,1153054011261837361),(1860,107598678099293235598630948),(1864,120960574963845),(1865,563012082606710825),(1867,1153054010859307228),(1868,120960574529669),(1869,1013431976714281105),(1870,136354877857879),(1871,132503634845841),(1872,132506655146191),(1874,9445881521099398504670),(1877,14020097521899197399069),(1878,125908377288852),(1879,38387195256937462955900969),(1886,567521729212481564),(1889,1396198906136027189),(1890,93091014622874453569339398),(1892,118211594543254),(1893,17114800369),(1895,117112082899092),(1897,1441185968370720785),(1900,1720444885033271351),(1901,17181909221),(1902,115759001155155279460712518),(1904,1607847193405104160),(1908,140204444549345),(1910,1080994217999245484),(1911,1441205210763886623),(1912,122060220833927),(1914,136905372795105),(1915,9335137996365948010660),(1917,9408960997608909955229),(1918,1396185707164639254),(1924,63144577348982349201706746647331381298),(1926,139102651064525),(1929,123709487833223),(1930,76171182117839141103780036),(1931,1013431975707672733),(1933,125908847091925),(1934,572025878662783007),(1936,120960574529683),(1937,127008023158934),(1940,125908376780947),(1943,1013430876867125393),(1946,123709488251087),(1948,38387859407305048609513501),(1949,124826276857168573564903465),(1950,8302034746649542385821),(1951,16712081633),(1953,13577312605488242360361),(1954,1711436585126035509),(1960,1044962121035686024),(1961,1441205211233746973),(1962,1004416529646256264),(1964,824256599484973119),(1967,1085495068646211720),(1968,14631444625),(1970,140204713124024),(1971,1139534415078768836),(1972,1148557009039925461),(1976,309521584181342487387371208733),(1981,8744801651410431770822),(1984,1837521980522930254),(1986,63140865388220205712173265938026971165),(1989,38388006967746290587762729),(1990,963857191810539654),(1991,14093884491596093415511),(1992,1842018980395655174),(1994,15101280465),(1995,9445881522748464226476),(1999,14093884489946221633567),(2000,421966752096624259329823143097241952206852),(2003,1468229559052197894),(2007,113945944440104513876451369),(2010,125908511531156),(2011,1693419987324936247),(2014,136351858475049),(2015,13134545706772720951337),(2016,139104932921456),(2019,1144052860529148088),(2020,14094316844858177626215),(2024,13872514559911377379369),(2026,76171182117838041390915780),(2028,3099219652963989602310),(2029,139104932921569),(2034,1153045214430617760),(2035,1441221703773716511),(2036,17181909233),(2037,131956831363177),(2038,9335137996365679403184),(2039,1148541614467727558),(2041,1148557008368713906),(2042,1139543212379906212),(2045,1396163716931960851),(2047,117659958976631),(2048,136353804632183),(2050,1148557009912447198),(2051,139103053717710),(2052,77380144799411770892746909),(2057,1040455223410417811),(2059,127008694296791),(2061,38386900045993434027507756),(2062,4686036011203483729982),(2065,139104932995304),(2071,4612091385279905505326),(2072,1693419988264484965),(2074,552159645380695914853813379110),(2075,34156250045217882449068076),(2076,940927521831035346569444827156),(2077,4686036006804967055413),(2078,314474553005990655443782287404),(2079,13245334270803194994789),(2082,38388006967746290587762736),(2084,1787975784867209222),(2085,14093884496543895789647),(2086,107598235323386772274356229),(2088,1720444884563640379),(2089,4685981958111477760031),(2090,13577312604388730732585),(2091,1441214007326769193),(2093,11437445226700862644246),(2096,14093884498193834369118),(2097,4686036011203080994878),(2099,1441220607819104301),(2100,1787968085936906244),(2103,30829748429675369062522886),(2104,4685981958111477702687),(2105,222109872152620),(2106,124826276857169123924820030),(2108,59487456038678643604649163526769541223),(2110,122060556394709),(2112,9445881515601102069975),(2118,160627235338296661227070977358947600793621),(2121,1711436585663037499),(2122,11363649242107258052628),(2123,139102516387987),(2127,1085494517749563588),(2128,1139543212245655728),(2129,9408807852129016660127),(2130,15385147559110341468186),(2131,1387137825308483604),(2132,1010274529158647972564272996414),(2134,59847953106111429574983815),(2135,4686036011203685048382),(2137,11363433064927097757716),(2138,108202919607636518030991401),(2140,37783285573811974187515926),(2141,1085497268072390852),(2143,1022576255735541137062188507191),(2144,7010591510957521100935),(2145,222105577119788),(2148,15680241429891399876656),(2149,107598678076772488547999780),(2151,59243416400319521383055493),(2152,15385147558008749203492),(2153,222105442885678),(2161,107599010140684363212816420),(2163,53199193144132843315757192),(2173,9371648620262064889941),(2184,119861063303365),(2187,5111761501465224958596606862622853),(2188,1013422629388877957),(2191,16643711061),(2192,37783101313557161385992224),(2196,9335174029560744943764),(2197,3023169),(2199,7748791630851748451635522859499567),(2200,287234733911821991750637264932),(2204,123709890871453),(2205,517497323985521333182413652016),(2206,13577312604388730724400),(2207,1148555357825917087),(2210,123703514824804),(2211,139103322218702),(2212,7708078258235267946324730235494450),(2213,13208904654516906664006),(2214,8560325195776425787526),(2215,1044962120431878255),(2220,37782363340203724858834988),(2222,314474553190431071833931874359),(2224,126456051982423),(2225,85770296336469),(2228,1441214009675595793),(2230,14093884491596093440031),(2232,120410952949910),(2233,4611965270744698748960),(2234,11806479219254102499369),(2236,1153061709319626942),(2241,945824577910272770929064509484),(2243,37783101291044111051563044),(2246,131406069620886),(2248,93393799696300595745202212),(2249,1144051210187161700),(2250,4685896366076239069216),(2254,67102135271650004401569934),(2256,123709890928846),(2258,31133566403653505653219348),(2261,2250741493062791380996),(2262,9445872513899338244253),(2263,123709756727446),(2265,1441220602986995729),(2267,9187564039927511089359),(2268,14093884491596093382687),(2272,314471832295522556093642702868),(2274,38387674687635794682052628),(2275,132506654990502),(2280,69219231389185426411004063),(2281,15033098325),(2282,10469777441),(2284,127557308817541),(2285,139104932896993),(2286,126034981293335217824931860),(2287,1085494518890553540),(2290,127008962683044),(2291,1121522215592165524),(2294,16980582641),(2297,136901614297140),(2301,38388006967746290453504048),(2304,38388006981251042021474335),(2306,38387564200851427920633894),(2309,1139528917520408735),(2310,38386863030896550052356118),(2313,1860109250173788182),(2317,56826413324834500674486412),(2318,38387859407305048609513489),(2322,4686036011203080978492),(2324,1153061707440185489),(2327,314473344338484008487773200416),(2328,968375087236694163),(2329,117108525670534),(2331,1819515276245696551),(2333,123710025162956),(2335,1148557009375445212),(2338,1085495067840979080),(2340,1040449725718372535),(2341,10134659209),(2344,13909408043656387338281),(2347,114859759342613977125863469),(2349,1135037413527888044),(2351,113945944534689999508381741),(2353,1085494519159070935),(2355,1148557008301686999),(2356,14020097521898996146268),(2357,136905372770529),(2358,9445746396616359338188),(2363,8560316192426536075462),(2364,123709353599109),(2365,1031442526463230085),(2366,68010268689594547740868765),(2367,125909182669013),(2369,1044949476651892871),(2371,1148550411231936732),(2372,1441220607818833937),(2376,11806488217657130016797),(2382,9408852904619977990301),(2383,36574286196931569339588625),(2386,64987622063105061868945542),(2388,85770296074293),(2390,126458199482487),(2391,14362288213),(2392,14363033721),(2393,9445818463007228567728),(2396,1013428127350055059),(2397,9445818456959310586071),(2398,1035945576267456614),(2400,14228070497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753178 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x242c4338435129d 0x18439f874f122e 0x164c03287290c7a 0x13f44a489510d1e) (w 0x23e824891880c3 0x182055c6490271 0x4e64aa868f188e 0x18474980ab1299)) (q (w 0x254409c80650d1e 0x311c2814061a55e 0x77c70380968157 0x1cfc1c3811912ce) (w 0x1dbc93e8fee8273 0x310a21ac5930e32 0x25321cbc593072e 0x1a7c47d831d1476))) (q (q (w 0x2cb43de89130682 0x11c695874f11d6 0x1cec16480291c16 0x1ca414f894f128a) (w 0xe5c2b2c5930c7a 0x184232843512aa 0x10aa21ac68f00ca 0x10d478b901702ce)) (q (w 0x3dc221ac68f0b26 0x24f439d8029053e 0x18f44a7894512aa 0x18439480ab08cb) (w 0x2ae21a868f00ca 0x21dc4fc877f12a9 0xd044758ce50e06 0x3c012802305e2)))) (q (q (q (w 0x147c22184150092 0x10ac2e7829f015e 0x38ac61d84bb1f2a 0xfe4063901702ce) (w 0x55c21a80ab188e 0x19431e80610e52 0x24fa21ac68f0b26 0xbbc7de85878212)) (q (w 0x1240078023004a 0x10ac2e78443082a 0x38ac61d84bb1f2a 0xfe4063901702ce) (w 0x1943a684350156 0x2ae347859300c2 0x219c21ad05b129d 0x18f439f874f122e))) (q (q (w 0xdac21545d38e52 0x1a741d68c530352 0x3ef42e9894f127e 0x1d3478b839701da) (w 0x20f417a859300c2 0x2ac39f874f122e 0x1ca4032868f0c7a 0x20a40768b5a86d7)) (q (w 0x24f44aa81df012e 0x164c1b58377129e 0x245c433890b05ea 0x1cfc3a7890d13f2) (w 0x194347863d0156 0x9461040978e52 0x1054024800f0046 0x10ac7de85cf0886))))) (q (q (q (q (w 0x59c27b84bb1f2a 0x25c1fc80c7202e 0x1943a680ab05ea 0x25e347859300c2) (w 0x317c61d871900dd 0x44e40a9406f8b26 0x1dbc3b882f11e6a 0xd0403785650e32)) (q (w 0x1ca44a7873b11d6 0x11c164829f0c7a 0x1e5c2d981291d7a 0x1ff4705800f165a) (w 0xd82037c593128a 0x1ef488c86c3004a 0x405c0b387190856 0x3c03783f9018e))) (q (q (w 0x382c02387fd165a 0x24e456189450592 0x67c0d18ebd127e 0x18439487970252) (w 0x164c2d980650c7a 0x1be3478097031a 0x1ca42328c390065 0x1bc032868f00c2)) (q (w 0x14ec1f24033928a 0x311c12e8955129a 0x1a3c03089450066 0x24f404b818d00ca) (w 0x311c1bb403380de 0x1cfc475835912aa 0x1bc49e803305ea 0x1a3c31e8729053e)))) (q (q (q (w 0x254404b818d00ca 0x116c7a14033a55e 0x1d9c8c68c4080c3 0xce019894680df) (w 0x25e2d0811f013d 0x183443587610db9 0x7ac275860b07d2 0x302a002c005095e)) (q (w 0x3543f182dd008a 0x4009891a808b 0x20c400280448027 0xd5c0148ce4800b) (w 0x11648b887f24a2 0x2ae8ba80290785 0x1867d3806107e1 0x13ac2c082910af5))) (q (q (w 0xc14423889100c2 0x1c4c0ec81df03ba 0x3e458e8b870e1e 0x242c452891710ce) (w 0x1861a3891311f6 0x2532063c6870855 0x1dbc21587170d0e 0x14343e485930f72)) (q (w 0x3561be80330d1e 0x253c1f385db121d 0x1a7c35a80d509e2 0x164c3dc87bb0e32) (w 0x1a3c03287c90e52 0xaba06ac37d0066 0x1ad452188570c9e 0x4aba07cc49f0f92)))))) (q (q (q (q (q (w 0x1dbc06340d581aa 0x58c3dc8e030e2e 0x14343e480650b26 0x4af2063c6290066) (w 0x19431a80c701f2 0x3e495640c78066 0x11ca08fc0330e9e 0x266a02bc98500ae)) (q (w 0xef41a0833705d2 0x19d425a896a82a7 0x2b043a7870911c6 0x54c43b8879154a) (w 0x1a3c06a87290066 0xae454c895482a7 0x1a3c019859302a6 0x45220a9c4fd1292))) (q (q (w 0x2b043a787090e06 0x21dc43c8aa513f2 0x59e3948353077a 0x1f2428680e10f71) (w 0xeb419e40e18b26 0x322480480e10cba 0xf0c1de818d0052 0xcc3e4891710fe)) (q (w 0x253a070c5930eee 0x164c3e487bb0d6a 0x11c19a81348347 0x3843a7873b0346) (w 0x59c39480330b26 0x38606a868f02a6 0x127c35a864f1699 0x1d3c08f92ad156e)))) (q (q (q (w 0xa41e188791582 0x54c0b380e10176 0xcc3e480d50e52 0x1f2462c40e18d1e) (w 0x21fc1e1818d0066 0x38439f874f122e 0x252406a868f0e52 0x15c4c940d589fa)) (q (w 0x6940338a6c81c3 0xea470587fd001e 0x26542c984b518b2 0x19431a92bd1c06) (w 0x35406380330f92 0x3e54520411f8d1e 0x47c35a8d0701c2 0x1f24032863b0c52))) (q (q (w 0x1a3c06a80c70066 0x3544c0806481c3 0x58c02b89b0823f 0x31c07082f5023e) (w 0x18a431d868f09fa 0x15e019806501aa 0xb62063c34b1a49 0x1af450440d589a2)) (q (w 0x23f2038ca2f00e2 0xd4c0d88b9701aa 0xcc33a895481ab 0x38627e89490d1e) (w 0x1f2435a8d0700a5 0x1a249594053846e 0x25140e6894d023f 0xcc34787c90516))))) (q (q (q (q (w 0x19c056415380ae 0x1cec0d1407980f2 0x24341df874f06fa 0x1ca41a98b9710ee) (w 0x31640c6815301c2 0x164c0328e970a3e 0x2b6019868f0f92 0xb2449c90a300f1)) (q (w 0x31fc101800f015a 0x12d424f8e0b046e 0xa2c4a281cd0ffa 0x3843bb80330f92) (w 0x164c02b8065053a 0xa2c01988570d1e 0x73203cc0570d1e 0x58c4ca89c1023e))) (q (q (w 0x1e431486350c76 0x1f2402b828b00ca 0x24e203cc0330d1e 0x4e4056c93f2452) (w 0x38401987c9096a 0x242c2c98057053a 0x1cfc3a7891710ce 0x1ca4032868f00f2)) (q (w 0xbac3d281d2823f 0x2e4c3be83411f7a 0x10ac24c86f50cde 0x2d4413f862707fe) (w 0x191438b871b0eb6 0x341c75280530f76 0x27e408f86b502c6 0x1ca43a6874f121a)))) (q (q (q (w 0x38401987c90516 0x1a3c2c9805700ca 0x14e03c873f05ea 0x18a431a8163129d) (w 0x194347803300a6 0x1052019c947255e 0x3484545800f00c6 0x2c5c26a85131542)) (q (w 0x14e21583d10966 0x34ec91f85470855 0x9dc4b140579c26 0x7141f1822a80cb) (w 0x1dbc2f0807280f3 0x2c5c029832d1516 0x24346008e9080a7 0x1cec3de874f0eb6))) (q (q (w 0x25544a7804706a6 0x1ce019872b0966 0x1d3c1a982331219 0x3fac4aa89450eb6) (w 0x12cc3a687db1bfe 0xcc2c585f9192a 0x1f12070c1350e56 0x1f6c6ff849d0192)) (q (w 0xd7c29b80330e9a 0x15641ec873b127a 0x34ac7f58955129e 0x325425984f301c2) (w 0xcc2c5894b0bf2 0x162c64a85f900a6 0xcc2598d9309e2 0x3772029c0331b52))))))) (q (q (q (q (q (q (w 0x15640908a8b155e 0x2444562411f992a 0x1cac4cd897712d6 0xd4c04e85488243) (w 0x4e6395895d12b2 0xa244ca8ac512e9 0xdf44fc8ac90efe 0x1d3c650890d1216)) (q (w 0xd7c09a872b013a 0x4d609a81390a6e 0x4d44c8806512e5 0x1ba43de40658242) (w 0x6fc3b788f10746 0x1a420e82310112 0x4041918a8b07b2 0x13c41f3811f00ca))) (q (q (w 0x1d340548baf1b26 0xcc02980570966 0x1946d4803280cb 0x40657b8d7a80cb) (w 0x2a2408f8b31059a 0x364c27885e11516 0x15c259802d162e 0x36a4019805300ca)) (q (w 0xaac01940658066 0x36a4032812180a6 0x1ba43dc40658066 0x3c02b804700e6) (w 0x1ff401984b31b26 0x1074044876f12aa 0x1ff400783d900d2 0x15c25980a91b26)))) (q (q (q (w 0x36a4032803300a6 0xcc6d481210066 0x1ce5448b4080a7 0x40c00780e30cc1) (w 0xb2418c866700e6 0x162c019806500a6 0x36a407040538066 0x17e44aa40658066)) (q (w 0x49ec28d40738066 0x1d3c24e890d0192 0x24f439d835f0a6e 0x1cac7f58951129e) (w 0x2ebc2788d2b023e 0xcc02984b31b52 0x1964a5807300ca 0x3864a7830b1299))) (q (q (w 0x14c6d4802d12aa 0x14e019806500ae 0x12cc278837512a9 0x178408040578066) (w 0x47c5448b31059a 0x364c2788a8b065a 0x1ddc2598da9162e 0x162c02b803300a6)) (q (w 0x3c344aa40538066 0x324548894480af 0x2bec63d8d9506a6 0x10ac01984b30ab6) (w 0x19602985a30b3a 0x22fc40981bb0225 0x18843f888590716 0x3b3a080c53706a6))))) (q (q (q (q (w 0x14dc5b881010192 0x1cc0328951127a 0x10ac21680330966 0x1cac02985a30b3a) (w 0x2ac41fc8f148203 0x1cc3bb83d11fd6 0x10ac01981010c52 0x24fc02985a30b3a)) (q (w 0x1112039c0530b4e 0x4644a2837d09f2 0x253c49e873b04ee 0xfe4277811f19b6) (w 0x192c01692450826 0x24fc05483d1092a 0x169c019807300ae 0x14c2d1859d0856))) (q (q (w 0x4061fc909e80e7 0x21dc29b8adf11d5 0x2544640893d053e 0xd4c786872b00ca) (w 0x1674215807300ae 0x19601980530b46 0x1254016810101c1 0x167421583d100ae)) (q (w 0x38601980530b46 0x3844a8863d00c9 0x169c2c980a500e6 0x348463c406580a6) (w 0x13544478a891516 0x3c341e88ecf0a26 0xcc2598065162e 0x168c2ce842b0b26)))) (q (q (q (w 0x31ec5db406580a6 0x5dc034843f0822 0xfe479184190826 0x1944a5407387a2) (w 0x26b2029c0530b26 0x2e943d04065a1f6 0x16948ce40e18f36 0x4242488091123e)) (q (w 0xe447c04091833a 0x2a02080c5730b72 0x46aa089cbfd1f3e 0x1cac1c4820903f6) (w 0x48643381270e7e 0x1a32093c2c10755 0x254a09ad1692256 0x169c49f41398096))) (q (q (w 0x28e44ab4153818a 0x5de4a983df02c7 0x41bc2ed82b71125 0x2ca436d80410d06) (w 0x232c47d8295097e 0x24c449982e110ce 0x1e043538937125e 0x49c10a834110d2)) (q (w 0x16f42da839d0c9a 0x147c26584c90986 0x14b429087370eee 0x49e3a28389057e) (w 0xee442d84e705b9 0x1a8472d82e1126e 0x49c2e085b9129e 0x251415f83890e8a)))))) (q (q (q (q (q (w 0x254c39b84df00ea 0x49e4a8813902ee 0xf41df8a6f076d 0xb7a09cc7450712) (w 0x219c42d8b290bd2 0x4ac4a941778516 0x1932093c1270347 0x5da09cc7370272)) (q (w 0x1a9c49b8d9b0996 0x434c5408dbf0f02 0xafc29685210e6e 0x5de1a1834f0712) (w 0x24e20dfc6292045 0x5dc15181cd80d6 0x18a42da88e51b36 0x1a8409c8389057e))) (q (q (w 0x251403a894f09be 0x12c51c895112ae 0x49c4a981bf0c52 0x396c001893682ef) (w 0xe244a7862b11ca 0x25440258945057e 0x6542dc815312ae 0x254c03a81bf02ee)) (q (w 0xe28f84df024e 0x10aa093c26711e5 0x251a0a9cddd1bda 0x8ec52a40038006) (w 0x10ac19d82d30472 0xfec2f0841b08c6 0x3c3478d804b07be 0x41f42e18f210816)))) (q (q (q (w 0x254c0d180750006 0x169c06241778a3e 0x3142ce867c8347 0x2dfa0dfcd3b144e) (w 0x1efc6798b890d2e 0x1d451380c51462 0x178410641bf837e 0x3c3478d81dd8856)) (q (w 0x12cc5db80e51d92 0x4a4451b864c83d7 0x3a440f541fb86a2 0xc0f5c4b31526) (w 0x147c0bb895300ea 0x1d2484691728007 0xd4c15f8563070e 0x33cc3eb41778e62))) (q (q (w 0x8261ef875107a2 0x16cc28f907d1cea 0x8342978946841b 0xc4aa800312a6) (w 0xed46e48956841b 0x298c119892e842b 0x254c10a820c8457 0x364555800e841b)) (q (w 0x856259895d12de 0x3a4402585670456 0xd4c259907d1526 0x83478e89470eba) (w 0x254c28f852f0a6e 0x3efa001c00312aa 0x4742106c1b1118e 0x255c78e893f0b4a))))) (q (q (q (q (w 0x8344a683dd19e6 0x2a4c1e380c9129e 0x1d41a9907d1cea 0x5de0ca81768457) (w 0x14bc4a9822b128d 0xb52115c0030a3e 0x21ec55288fb214e 0x1452118c29f10ee)) (q (w 0xd3c1a18793206e 0x8ce14f8abb0682 0x8c447d86a31e85 0x33ca118c63310f6) (w 0x1da406287bf235a 0x8e603a894e846f 0x3b84744423b92a6 0x268c0ca81b10e6a))) (q (q (w 0x8dc3378dc70682 0x26b451380c51462 0x1a542154267934e 0x251a13bca730abe) (w 0x9fe28f80c91526 0x33cc4cd8eaf13b9 0x3c6c1e88d95138e 0x41f473a8a932466)) (q (w 0x27544d5829f0966 0x1efc11b85b08523 0x469214ac4b30ed2 0x27244ce82ab857e) (w 0xf1c14a8f1b1b2a 0x12cc73a8a932466 0x365410a426784ce 0x12cc14f861d20a6)))) (q (q (q (w 0x270c1558996842b 0xf1c10a8f1b1b2a 0x39d45498e912466 0xa4413381290966) (w 0x271a10ac9470a3e 0x39d40cc8abb07ae 0x27544d5896b1222 0x2722133c2150a3e)) (q (w 0x66473a8abb07ae 0x25b403289d706a2 0x1d40f540658a3e 0x42cc54041eb8a3e) (w 0x11e42db893520a2 0x21dc1188a19154a 0x6641e28abb10ea 0xa7c29a852506a2))) (q (q (w 0x7ac4d38c3112be 0x99c0df80650e82 0xc28f827f042a 0x8ec4a980750456) (w 0x68c052823280cb 0x25542d989570ed2 0x132c29685210a3e 0x255c11b894c8347)) (q (w 0x68e28f81a312aa 0x270c0d8919105b1 0x28c411b866f0682 0x68c4ea89d7144e) (w 0x68e26587370a3e 0x216c50c88b502dd 0xb847a188ff11ea 0x21bc14f8dbf19be)))))))) (q (q (q (q (q (q (q (w 0x76c4238849107e 0x1d04134827911a6 0xa7c82986a10c66 0x4045478abc83d7) (w 0x8c41be8ac91432 0x26423f813511ea 0x251408482771272 0x18cc3a0894d127e)) (q (w 0x7ac14f90530d42 0x18744aa85210a5a 0x24f44a884cb0346 0x8ac00180650a62) (w 0x2552001c23b12a6 0x254c0018065a3da 0x77c59440038456 0x20e04189468203))) (q (q (w 0x20a0d1c3df1fb5 0x1f4495d40838006 0x1f820a4c149042b 0x1f2a115c10922e2) (w 0x2d63e380b50b26 0xe244fa8ec308e9 0x8ce001894a8463 0x1fba11bca491fb5)) (q (w 0x3d646cd426790fe 0x2040c688211a56 0x75c7ca8c130cde 0x10ac0d888d3181a) (w 0x1f2c2b38591046e 0x22ac39b87410d42 0x81c3e682571276 0x255a040c9511c7e)))) (q (q (q (w 0x3f6c1ef808124ce 0x147c4a791ed0466 0x35c2040c08300ea 0x3c3fe82d102fe) (w 0x37940a88e150406 0x2440ce842b00fa 0x1d408491710946 0x3430440918cca)) (q (w 0x169c186417f80ea 0x95e6d183be846f 0x24fc1c78b470e12 0x1cdc3ae894d0362) (w 0x83213fc56706a6 0x9fc4ab42918992 0x173460c85d7031a 0x85421584990146))) (q (q (w 0x147c93588cf0fa2 0x8ae2ca822a84ff 0xa5611582071cb1 0x264c47a8ac920f1) (w 0x47ec3a08f4306fa 0x18cc14f86a11f16 0x2542155c9c31382 0xa5415542af9d26)) (q (w 0x173c23b835300ea 0xa544e442ab8b2a 0x3bec0cf82af0556 0x24fc1c78f8a852b) (w 0xa541a982ab92a2 0x102214ac075129e 0x9fc14a89570b26 0x20c04089550a3e))))) (q (q (q (q (w 0xe3c4b740838466 0x253c3a082570712 0x6344ab83530eba 0x173460c85d70ace) (w 0x10ac2f884990146 0x233c3e882150eb2 0x2512051c075076a 0x8ac05189512076)) (q (w 0x85603a894f033e 0x1182115c5f11289 0xb2c49f894d071e 0xd4c4a8903b0456) (w 0x1d410a894f0457 0x2d44ab42158146 0x8cc04180a3042a 0x20628f808112aa))) (q (q (w 0x3b2478d83d103b9 0x2a4c7488bb701ca 0x20e03a84b31cea 0x3a7c10040a3928e) (w 0xad43b6823d0d9e 0x126402f8e471106 0x1d4467842b0d16 0x77645587cd037e)) (q (w 0x22ac3e685950f95 0x476c14889c28403 0x1d44e5896906a2 0x77628f81dd16d2) (w 0xe3c3e5856718c1 0x253c49e893f06a2 0x22ac3e6807503ba 0x77628f8201015e)))) (q (q (q (w 0x27441a882912325 0x6fc7ed81dd12da 0x2da403a851f12aa 0x46dc0a441bf9296) (w 0x1f1c2c980b50b9a 0x5268b181be816b 0x5244a581a312a9 0xb2c18a8964837f)) (q (w 0x40ec4ae85f10212 0x25b426789690456 0x5240df853b12ce 0x147c051894b016a) (w 0xe04080750006 0x254a040c49f1779 0x194421540038006 0x28e3e788df1a72))) (q (q (w 0x251a05ac2a721cd 0x458c4a341499186 0x19bc2ec8bfe837f 0xf9c01286050c02) (w 0x961ed8df5083a 0x176447a83e715c1 0x3e547ea86e117da 0x197c1ed802508ee)) (q (w 0x8068d7869083bb 0xf6421483f3043d 0x4a9210ac55900d2 0x87e2598b9f1b2a) (w 0x7f2115c0690741 0x1f3c69c8fed1bba 0x8ce663927683fb 0x13d213fc3f91059)))))) (q (q (q (q (q (w 0xafc0b74291878e 0x141444a884282df 0x32c0678006852b 0x219c42d88b1057e) (w 0x2c340c8892903ca 0xd441c48a7518de 0x1e3988749057e 0xa9e0ca85770d7d)) (q (w 0xabe07a80ef0fc5 0x230466e80870225 0x21d443e86ab1432 0x1d0414e8e2f1c36) (w 0x44e1c78577032a 0x2d41b4921b0479 0xa760fb822e816b 0x24dc3668dc12151))) (q (q (w 0x79443390491f22 0x1d041c488d9076e 0xae62b58ce8856b 0x3a169c3bb0ea1) (w 0x191c77880df24f6 0x16cc05c813d0b4e 0x1a641f3828881bf 0xdf449485a70efe)) (q (w 0x2d2446a885b127e 0x253c3f888b10ac6 0xafc1a9873100ea 0xb5608d800e8513) (w 0x8de0c682370279 0xf9c07682350575 0x12cc1c483fd0b92 0x5b419842358d42)))) (q (q (q (w 0x36ac3b3806f050a 0xb2a037c7690a06 0x17f41e142858be2 0xba61a892908597) (w 0x389c6ee84630d31 0xf5c78d8a9b200e 0x2534185c4b31a16 0xf7c4a38235846a)) (q (w 0x4754503430d92a6 0x54a18acc49127a 0x1b7a191c06b0abe 0x9ac1db84d31952) (w 0x27d450c88a111f6 0x21ec38687630ae6 0x17ec6cd887510ee 0x11fc8b4834f0686))) (q (q (w 0x48c49c81390546 0x1cdc18a8a730646 0xc26f8157061a 0xe243508749057e) (w 0x4e64a983df046a 0x24dc23f81cd01f9 0x251c49f8e5d054e 0xbc22340fd87be)) (q (w 0x17cc05980b50682 0x54424b807d1d8a 0x1ac0a9819d056a 0x214446489390a1e) (w 0x8c409a81e503c6 0x18ac2ed869314e6 0x251c39b894d062a 0x8d407e81570272))))) (q (q (q (q (w 0xc26f86a10712 0xbe15f895307be 0x344c2e190070105 0x255a03ec4b31556) (w 0xbe4a5823b005e 0x253c4ab903b12a9 0xbe4a9802f00ea 0x254c041c04b1289)) (q (w 0x1ac01d402f805e 0x2ce26289568077 0xbfc2f88e591299 0xd4c05980b5928a) (w 0x1d40178fdb12aa 0xbe4a8895307be 0x2a8434c820909a9 0xf7c51c8ee9023e))) (q (q (w 0x3d12059c4b3192a 0x21dc49483c50dae 0xa2445887f110b6 0x2f1c148894c81fb) (w 0x255407e80c91f6a 0x244403a91d5129e 0x252c1ef8a390166 0x191a059c3df1dd2)) (q (w 0x1b5c777893f0b4e 0x10641f38a8b0c1e 0xf3c3028011044a 0x211c2698887078e) (w 0x19e4385870d0d46 0x1dfc3b0866f0cee 0x24a47128f45018e 0x21dc42f88d51146)))) (q (q (q (w 0x22c43f8885910b6 0xd4c3988749057e 0x191c00740118bc6 0x114a07ec5a714c2) (w 0x1ac446289290376 0x4f41a9873116e2 0x3f449f8405055e 0x4406480d30456)) (q (w 0x252c26f85e31cb2 0xf7c51c89551dd2 0x253c3a480b3128e 0x42fc421401180ea) (w 0x216c458808f098e 0x24a448e8e250086 0x9ec7a2885f11aa 0x19c427a80c30bfe))) (q (q (w 0x444a6862b0bb6 0x251c3a4873106a6 0x28e403a894f12aa 0xc05982bf07be) (w 0x254c0418953005e 0x1284599401192a2 0x18cc1ed81dd1276 0x18744a7402f8cbe)) (q (w 0x1d44ab8951011f 0x28647e490788167 0x47e35087411592 0x3d0c36e847b0d05) (w 0x21d442888f501ee 0xdf41c1838d023e 0x1d04319829f0bf6 0xe4450540f78d42))))))) (q (q (q (q (q (q (w 0x237446d887f1182 0x48a09ac799157a 0x4d209cc0b904ee 0x1a843a0870b0ec6) (w 0xa7c31982cb06fa 0x2da413b8098826b 0x4d408f80f711ea 0x161c09c82cb06fa)) (q (w 0x1a848298947127e 0xc2c3bb82390c66 0x178c76d865f0fae 0xa7c05989450b66) (w 0x10843b1812e81ef 0x222c8248dbf03d6 0x20fc4218847128e 0x19cc0ed81e100fa))) (q (q (w 0x303413c88d312aa 0x6c439a8e9304d2 0x1a84829894d127e 0xa7c07b82390e82) (w 0x44001895109be 0x383203ec95712a6 0xd4c1558a591e26 0x476c01789551a56)) (q (w 0x1d44a786a10e82 0x234c0ed8294805f 0xbc4a6826904f2 0x252c4a287410d42) (w 0x2cc03a829f129e 0x1f426f89530022 0x13da017c95712a2 0xfcc2d191790612)))) (q (q (q (w 0x3ed406f8cf480fb 0x3b6c3df895506a6 0x5cc6698b228167 0x2b244fc8d430efe) (w 0x21dc06680d30cee 0x105c5b8912110ea 0x2cc4a382371902 0x1efc4aa873106a6)) (q (w 0x18cc72c8edb040e 0x2ce4a88075129e 0xd0430184cd1575 0x1f421582371a36) (w 0x3d944a39081040e 0x3a4c4aa85f90f7e 0x253c31980b3129a 0x1f64a8829f00ea))) (q (q (w 0x164c225840901d1 0xbc03e894b0b16 0x464a980030022 0x24f2017c7410801) (w 0xc5a03ecc49212a 0x2e743d487a70406 0x491401180e509f2 0x2ebc8b8842b1af6)) (q (w 0x47b40848d13043e 0x1d401685e11fd2 0x19943ab82071b2a 0x79400d40b38966) (w 0x22c45868efd15f2 0x12c4a282bf000e 0x253c26f84c10166 0x24a442d886700ea))))) (q (q (q (q (w 0x1d741a987310efe 0x255478e893f0b66 0x10e42744007a3da 0xfc0e0813f035e) (w 0x31248ea893d05b2 0x12c5d889390122 0x1c4a384a7128a 0x21fc26f8f1d127e)) (q (w 0x4ec494881f10b6 0x1cc43bf891d1432 0x255c3a0875d06a6 0x1d44a791ed12aa) (w 0x6e79f894a800f 0x254c0088003000e 0xe00889531d96 0x4a72003c01f1089))) (q (q (w 0x1fdc1e240119f2a 0x49e45cf800e8123 0x95c37e8b468167 0x1e8206fc389057e) (w 0x1d9450c87e9246e 0x6dc0da80cb0082 0x4654675825710ea 0xd44174824103f6)) (q (w 0x1cd41c482bf0332 0x45742df82568083 0x63a074c3530eba 0xd9c59b82190072) (w 0x21ec465883911f6 0xd44672887710f2 0x6c431c829f0332 0x1cc429d81c08073)))) (q (q (q (w 0x4be0cb8a7481ef 0x255a09ac0031291 0x2eb44e7413b8ade 0x4a4209fc95300ea) (w 0x255c35083890f46 0x4d409d813f06a2 0x479c4e1413f928a 0x7ec02081a90192)) (q (w 0x265c4d3835101be 0x338409d813f13ae 0x254c03a813522c2 0x28e44aa40418332) (w 0x3fec12940df87be 0x77c7128b390d3a 0x1d43df8edb1382 0x27d441c8955057e))) (q (q (w 0x1dd4672887510f2 0x4ee1a8895301be 0x23741bf82970959 0x270c0f484b1064a) (w 0x1da451c8edb0c52 0x4ec4e589d516e6 0x254c06f8075057e 0x4d40208199128a)) (q (w 0x2b2450c8c628083 0x11ec1258a808277 0xe0c38786fd07d2 0x3e3c5e982b10dc2) (w 0x253c3198c570d42 0x23ec4ab856f126a 0x21ec5648a19154a 0xa7c672887510ee)))))) (q (q (q (q (q (w 0x2544025835100ea 0x292451c413f92a6 0x25420b9c95502a7 0x4fc02581730072) (w 0x1040cc8ce112a6 0x29d44a24039826a 0x73420e404192ae 0xc1a09fc47708fe)) (q (w 0x1714494856d1f0a 0x22c445f838510b6 0xd7c3988d2d0c42 0x1c741b941738a6e) (w 0x137421284270892 0x5cc06481791d5a 0xf7c3bb83d7027e 0x32c26d8f52827f))) (q (q (w 0x24a414d887f10ce 0x13d48c38307003e 0xafc09f894d0ce2 0x1d45b88945129e) (w 0x251c29b835f0e62 0x4fe4a884fb12a6 0x18cc42e8cfb1685 0x19dc03a894f23ce)) (q (w 0x26340c38fa082e7 0x1c2c3af8173134a 0x1dfc69381a905ae 0x27d456489f921a2) (w 0x32c067887510ee 0x33945b88a790192 0xa7c20b8be71d26 0x1d48b0835f0e62)))) (q (q (q (w 0xe429b813f12a2 0x4fe0cc8953026a 0x349c385875f159d 0x18cc56489f90efe) (w 0x253c43a88770e8e 0x2dc406580cf0cee 0x12c20b8be719ca 0x14dc1af873100ea)) (q (w 0xe409a895312a2 0x252c49e8199027e 0x32e2bf8d988073 0x38fa067c1a312a5) (w 0xe44aa80cf040e 0x2f4c8c940cf92a6 0x2fc5ce8ff30eb6 0x27040728a19017a))) (q (q (w 0x339455d88ef10ea 0x17340c685671c86 0x3246018f950bae 0xc2a7912902d6) (w 0x1f3476d85e11fb6 0xe44a9804b00ea 0x252409880cf128e 0x2f61a889550006)) (q (w 0x390c25b88ef01c9 0xf1c2e68c031ece 0x270c0b5820d1f2a 0x1d44064865f07be) (w 0x272c4d3854f2252 0x4c43e68351017a 0x1d400189551292 0x272205ec03912a6))))) (q (q (q (q (w 0x255a05fc9932076 0x25141ef8ee92076 0x2f401c89530472 0xd7c05a40cf92a2) (w 0x33c4a8895305ea 0x3a067c0bd0072 0x9423681790306 0x172c8d0854d16ee)) (q (w 0x194c7ca84130b8e 0x49fc1eb8edb0556 0x18cc14f87770cbe 0xd7c4ab894d0d42) (w 0x9611c87471d26 0x4d401287972289 0x2f4749803912a6 0x13840704025819e))) (q (q (w 0x1cc435086190666 0x24bc321874706be 0x34429d88af14f2 0x9409a8239128e) (w 0x33c05e829f1d26 0x964a889530072 0x24f201cc3df0ea1 0x9942154025804a)) (q (w 0x1c747ea40bd9536 0x33e1eb841d09aa 0xe2425f881d0c7d 0x2532068c6a1057e) (w 0x42b41eb83e70576 0x24e40eb8151017a 0x219c46b9169160e 0x3b449b893110fe)))) (q (q (q (w 0xe24068893f0c7e 0xafc4ab86a1142a 0x12c12a8063128a 0x252411c855d01be) (w 0xc4a58953004a 0x3a6418040d192aa 0x23dc046809881bf 0x3efc46488cb0276)) (q (w 0x221410c801700b6 0x19bc33988430302 0x234c60681d703b6 0x1cd40d8826904f2) (w 0x1e5c4a2894d020a 0x178412a86330d42 0xa7c001894b01be 0x1d4012855d0c3a))) (q (q (w 0x15bc829893f12a6 0x8ec3a3894b053e 0xc4a48ce101a2 0x5440918aba811b) (w 0xd04064894d0b5a 0x28c40628a11179e 0x37c4ab87690f7e 0x942ae808d04aa)) (q (w 0x2554001895301a2 0x21ec34f90c8811b 0xdc43378ce51f2e 0xa7c5188a270682) (w 0x2f944d540c58f7e 0xc4a48ce1011a 0x3f94604408d92a2 0x155c6fc8c83028e))))))))) (q (q (q (q (q (q (q (q (w 0x3144ab40d18f9a 0x24e449f81932372 0x2afc6718a05125e 0x18cc7ed80d1129a) (w 0x68c0648951040e 0x253c2ab8e3f2252 0x2f944aa87cd00ea 0xc4a4808d12aa)) (q (w 0x3a046c02512a6 0x2a82034c06900c6 0x33c20c914d07ee 0x1d41eb824500d2) (w 0x122c94140c587be 0x42e2067c1510856 0x3cc86184f50b72 0x15a44548869108a))) (q (q (w 0x69c0db80c30ada 0x30e338862b057e 0xf1c14d80c902e1 0x10b427a81b70856) (w 0x30c2da85bb034e 0x255c4a28783057e 0x25343158671127e 0x13042b8856f0472)) (q (w 0x12c8b083df1296 0x1ddc06285e11292 0x1d40018025011a 0x147c14840c392a6) (w 0x1ac0678255229a 0x23401280750006 0x242067c95307be 0x48c49c847f0546)))) (q (q (q (w 0x24fc4ab8783019e 0x253423e86710c56 0x30c1a98777018a 0x94001894b0472) (w 0x2512061c08d12a6 0x12c11c80c302ee 0x1304012812912a6 0x48a061c94b011a)) (q (w 0x324919829304ca 0x147c550855b02f2 0x1ddc4a683d701be 0x944a980c31d26) (w 0x2fa061c951011a 0xf7c02580c51dd2 0x253c3bb80250006 0x2341a980c305fe))) (q (q (w 0x2532025c95300ea 0xd4c17f804b01be 0x30c2a88953011a 0x251c025c951004a) (w 0xc4a5894909f6 0x8e481d80b4817f 0x254c17f914506a6 0x2d60468353017e)) (q (w 0x460c0d7885d1db9 0xb6438882c32036 0x1cc430c82dd214e 0x1a8431987430eba) (w 0xa7c8228383071a 0x406c85240c386a6 0x45c33b88d50186 0xfb440c89bb0c1e))))) (q (q (q (q (w 0x1c44161891b20e6 0x1d0c39882dd214e 0xe341c786a10c66 0x186414f90450706) (w 0x32c63240c386a6 0x286447d90611f1e 0x30a062c91d124a 0xe0c0628c6f0996)) (q (w 0x251c11c9045071a 0x451414f83530e62 0xc05a8e931292 0x234012812912a6) (w 0x964a880bf0096 0x12e72587171ded 0xafc16e8fd915f1 0x24fc78e8954811b))) (q (q (w 0x2fe016894c816b 0x30e4a9812b0049 0x1964a980650049 0x254c01284cf1295) (w 0x32e9358952818b 0x3a44aa40cf804a 0x20c39a80c30712 0x474c2b78947017e)) (q (w 0x1d1c4ab80251296 0x25244a98075129e 0x16cc06240c38006 0x7421b40c38186) (w 0x248c4668fbf2196 0x40f44438c6f15e2 0x3684732838320e6 0x18bc226835d125e)))) (q (q (q (w 0x1d741a981b10bb6 0x15bc03280bf0e62 0x30c0018949004a 0x255c4a98075129e) (w 0x944a9801b128e 0x109c2aa821c8037 0x25342d5807d084a 0x33c332849f08d2)) (q (w 0x4c467091d30fa2 0x1d44ab801b0982 0xc4a4802512a6 0x944a98ecb0186) (w 0x104c5bb84068007 0x148c44088688037 0x49a433888470a66 0x24344fc875d0696))) (q (q (w 0x961218094803b 0x19635385730f35 0x1cac01f8c1d018d 0x27e448b885b0006) (w 0x5641974095921a 0xd2c1608d1f072a 0x1ce44858a19122e 0xc3a061c75d0006)) (q (w 0x8c448540c583da 0x31e39c872b0e9e 0x3582067c54f0145 0x148c4768a810b72) (w 0xd72068c75d2096 0x451c01840df8bb6 0x19147fa86852176 0xc63e78e4d0bbe)))))) (q (q (q (q (q (w 0x3860e38aad001d 0x113c03584a11b61 0x16942cf8afc81cb 0x425c16a842a81d3) (w 0x3ce5398f0d042a 0x16942cf80730855 0x2fc408840739b52 0x75c2b38dcc8257)) (q (w 0x219c1c48b290bba 0x4c64858a19122e 0x282008c7830021 0xe3465c40a18066) (w 0x18d439d86ad03b6 0x1e843858458826b 0x4fe1c48dc513de 0x51e084819f0401))) (q (q (w 0x14c4df858b1359 0x3a6074858e82a3 0x108a0acc0331359 0x41c694416b8a66) (w 0x5c68098110820f 0x283c58c851d0855 0x5ce2a8826f17ea 0x5de5af867b1a9d)) (q (w 0xc338863704c1 0x2d5c1cd8bd282f3 0x242c21889f91432 0x18c4857874f121a) (w 0xc39c872b0d42 0x163488841818eba 0x67c0b9401b8036 0x4a1c70891a082e7)))) (q (q (q (w 0x255a0c1c0a9005a 0xfe4095418f8066 0x2a54136801c8257 0x23ec48b883d0e72) (w 0x27e45ab863d1226 0x763ae8003121a 0x177c3248bc304b5 0x36f452d41a3a3ca)) (q (w 0x25140d4894d0212 0x2bbc07b8af10bce 0x24f462481bf0aea 0x255c3ae87390e56) (w 0xc2c5894700a6 0x13dc6fa8df081ef 0x3cf404085451bba 0x165478980f7033e))) (q (q (w 0x2bc90040f7893e 0x24fc001872b037e 0x64c4198944834f 0x1ac034893917e2) (w 0x253c10783f9091e 0x2a407b893f071e 0xc029895712a2 0x149c0618bfc835f)) (q (w 0x32943a7901d0a72 0x176c316835d244a 0x1d7439c872b035e 0x24fc1c7858b128e) (w 0x255c4a880a901ee 0x361a0d7c00300a6 0x161455289f92072 0x21dc21d85270996))))) (q (q (q (q (w 0x3f9c5a9920104ae 0xc3ae87390e56 0xf4c91d41b5871e 0x6de054806b0baa) (w 0x6dc49c81930369 0x24fc4a381af129a 0x254405480f7034e 0xc02989570b16)) (q (w 0x66c06841a786a6 0x245c485887f1432 0x48943a780df0a66 0x1cc4a78cdb0bb6) (w 0x14044a380bf005a 0x2a439c872b016a 0x255c3ae877712a2 0x69c4a5800300a6))) (q (q (w 0x251205ac94906a6 0x28c8e2914719a2 0x1cac1f085951892 0x162c001805312ae) (w 0x3460fe828b0f9e 0x6948e085670249 0xe3c2c5872b1892 0xc0298957127e)) (q (w 0x194402f842a81bf 0x1f3c69c855706d2 0xd4406880de824b 0xaa41598125127a) (w 0x2a43e781fd0516 0x336c91740d192aa 0xb49058073128a 0x14c4ab87390e56)))) (q (q (q (w 0x2e496080030152 0x14c4ab803d127e 0x4b0206fc94b0006 0xf449f80df01e6) (w 0x2554001805312ae 0x254405a80d11296 0x37e5c0803d9292 0x1dac2a586ed0b11)) (q (w 0x2a2c20d84890856 0x15c10a909700d2 0x2a40018501128e 0xd04068894b12aa) (w 0x254405a803d01be 0x634411403d9292 0xfe45de8f2f1fd6 0x296c27b85530926))) (q (q (w 0x14c4ab87390212 0x2d62ca86d10006 0x14c7f581711561 0x22bc05a895481a3) (w 0x1d3c548890d128a 0x162c4a38c4901a2 0x14c4ab87390e56 0x2d649e86d10006)) (q (w 0x3faa06fd2c10005 0x100c3a7807380e6 0x5e4491894d1582 0x255c39c872b15e6) (w 0x1b44001894900a6 0x203400740f3807a 0xf646ee85a50236 0x2a4c26c8547200e))))))) (q (q (q (q (q (q (w 0x18a403941258966 0x251409280c91522 0x3cc4aa80572416 0x252405a894b01be) (w 0x24f401e86d10006 0x2942039c93d06a2 0x2ac41a885630bbe 0x2bc1438feb0c62)) (q (w 0xc02989570e56 0x24fc49e803d0da2 0x25242c58c4900e6 0x2d4724894a816b) (w 0x14c4ab8073127e 0x1ce4a4893d0006 0x3ed44858ab10e9d 0x307c0a58bb713ea))) (q (q (w 0xe6439c872b01da 0xc0298957128a 0x42452d40b5927e 0x405c1fc810681bf) (w 0x31a079c595089e 0x37c4a286d101a2 0x1654039819f1e2e 0x255c01e80f3129e)) (q (w 0x31e001894900a6 0x12cc0748aab2465 0x1cc074d2c101a3 0xc063894b1292) (w 0xe645588810818f 0x2fac4a280ed19ae 0x1a425d8bf114ae 0x405c1fc8f951b62)))) (q (q (q (w 0x255c39c872b089e 0xf4368800300a6 0x41e4a480c7127e 0x79c74d8d771271) (w 0x45b483a87850ace 0x28641c790510a86 0x245c485855710fe 0x60429f874f12aa)) (q (w 0x41c4a78feb0d42 0x14c4ab87390e56 0xf436880031292 0x1ce063893f00e6) (w 0x1d3c4858a191311 0x2f743128ab10d3e 0x1ce4395894503ea 0x1cc4a5803d0da2))) (q (q (w 0x14c4ab80c7127e 0x25241fc844f0006 0x33fc40e8b24820f 0x3634527869f03ae) (w 0x52e1cc80030e72 0x28640eb914f19fd 0x2ac43a7890b162a 0xfe408383990296)) (q (w 0x1b4439c872b089e 0x1cc4a58577007a 0x14c4ab80c7127e 0xb3a083c0031292) (w 0x41c4a78feb071e 0x1cac039894b0aee 0xc4a4805312ae 0x31c49f803d0da2))))) (q (q (q (q (w 0x1ce16880fe807b 0x1a47af8c871209 0x11c03940c78152 0x4914215407383ea) (w 0x24e4565806b1ea2 0x2a4020812f031a 0x1cc4a2849f0f2e 0x255426f92b1018e)) (q (w 0x106001803d0056 0x10449e80d902e5 0x137c00192b1018e 0x1202020c94b007a) (w 0x24e403d806b03aa 0x6340c980af029a 0x95c8d08f8d0182 0x471c18b838f06a6))) (q (q (w 0x25140fa804705a2 0x10449f858313d6 0xb4063800b001a 0x1cf426f894b2562) (w 0xac4aa875d0006 0xf400184ff007a 0xacc55781a48017 0x31c708842b0a12)) (q (w 0x341c3e4822710ae 0x2dc006c02d0152 0xac00589570066 0x3582005c03d0006) (w 0x14ac30f803f0266 0x3b12015c0030e56 0x2cc0b980350192 0x24fc33d802b127a)))) (q (q (q (w 0xd4c14c8c6f1726 0x21fc26f92b11756 0x2b244fc891710b6 0x232c2f6890b1432) (w 0x1cf4395874f121a 0x13f428b875d0bb6 0x13b4046402b8006 0x251415f804306a6)) (q (w 0x145c3ae886b0056 0x219c05f85db09fa 0x24344fc891710b6 0x141c3a7890b1592) (w 0x1cac26f894b2562 0x6a015c0030e7a 0xac4ab81831c22 0x4ac424f8059005a))) (q (q (w 0xf426f80031296 0x13fc005894f0152 0x62a005c003007a 0xd4c33883630192) (w 0x107479480688037 0x49fc1948f950192 0x254400d894d07ae 0x145c26f92b10016)) (q (w 0x1cac3a7890d09fa 0xae001803d0e7a 0x6c4a6403f9fd6 0x384329401b8806) (w 0x21947ca854d16ee 0x1642ef83d724fe 0xc01e84df2562 0x2ac40154041889e)))))) (q (q (q (q (q (w 0xc005844f0082 0xd6c21882e28057 0x1a848308f8f24be 0x13f428b90af0eba) (w 0x245c4338913057e 0x1d3c4858a191592 0x106001873d0e56 0x252c015803f0005)) (q (w 0x1d3c486801b0016 0x13f428b802b1fd6 0x137c395894b2562 0x2544001803d0e7a) (w 0xc01e84ff0016 0x6e67085168017 0x245c486885b01a9 0xc395863b0e9e))) (q (q (w 0x149c2c282468057 0x418c0b380c30876 0x32943a78273244a 0x253c49f8635071e) (w 0x253432d926301ee 0x2c39583530056 0x255c39c858b128e 0x38ba015c00300a6)) (q (w 0xce449f8939071e 0x21fc42d807d07c2 0x1cac31d874f122e 0x255c39c858b0016) (w 0x1b3a01ec00300a6 0x2b3401fccd104fa 0x253401890a10cb6 0xac4aa87cf007a)))) (q (q (q (w 0x14c0058951093e 0x132c8ee402b8006 0x24344fc867124d2 0x2c395863d0e9e) (w 0x24fa018c0030e72 0x4ac4a7811f0302 0x1d740238031129a 0x18f43a7890b0da2)) (q (w 0x255c39c800b0e56 0x3a6a018c00300a6 0x38bc1a489390ace 0x155c0a3893f071e) (w 0x216c43f81b100fa 0x286448688cb122e 0x1cac31e874f1216 0x14c4ab87390016))) (q (q (w 0xac01889550006 0x1a0a01ec58b128e 0x161c219838f0a86 0xbc6328f4320a2) (w 0x4ac4a786a1026a 0xc9c14f803d129a 0x2b2450c88fb0062 0x245c485891310fe)) (q (w 0xac368863d0e9e 0x251c005872b0e9a 0x255c39c894b0b16 0x4c2015c00300a6) (w 0xb6c4a783f90c9e 0x253431d874f005f 0x255c39c800b0e56 0x402018c00300a6))))) (q (q (q (q (w 0x18d43a7891710ce 0x1cac0189263129e 0x14c4ab87390016 0x34c09040318006) (w 0x245c42d816f019a 0x2c395863d0e9e 0x3cd201ec0030e72 0x10e66b81110976)) (q (w 0x3cec5c58d752169 0x2534021894f0d42 0x242c4338ac9007a 0x254431e874f122e) (w 0x1ce401589450062 0x14c2c58957128e 0x252c001800b0e56 0x2c23780be8057))) (q (q (w 0x4ac44a4801b0e7a 0x68a018c0030056 0x253493f8f9507ae 0x2c018895104a2) (w 0x4ac44a4873d0036 0xf64a580030056 0x3f4431e872b08d5 0x6c39e803112a2)) (q (w 0xc015800b1292 0x2c2203dc03d129e 0x166c0c388030e16 0x2b24395893f00fe) (w 0x24344fc8ddb1216 0x25341eb809510b6 0x255c01e894f04a2 0x6341a9917500f6)))) (q (q (q (w 0x3f4448b887f1902 0x2c00d873d12a2 0x25244a592b100b2 0x1ee01880030056) (w 0x85c12a803500b9 0x1fec40580050aa2 0xe0414780af0026 0x56c0af81930716)) (q (w 0xd4c03d8157055a 0x1cac640829f22ea 0x21fc31e805909fa 0x23ec48588a5107a) (w 0x376c4a592b11226 0x245c42d890d13f2 0xc44a8873d1fa2 0x2c01589490036))) (q (q (w 0x1cac78440058006 0x4495440138006 0xafc5b089570026 0x253c0028b8b0082) (w 0x216c4fc83d7007a 0x245c486894d10ce 0x254431e8fd104a2 0x4ac439e801b0062)) (q (w 0x2c4a5802b1292 0x11bc4a640058006 0x14c4ab87390016 0xc00292c10006) (w 0x2b5416f40139292 0x15dc7248b83127a 0x1cac905893f071e 0xc0298957000a)))))))) (w 0x2b8966 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,983093),(2,786485),(3,3320792278522472734757),(5,434216),(6,77078319244940278392070184),(8,1148541614333091997),(9,125352714879029),(11,1459212463857246217),(13,8322490455),(14,933445177628144472467364552745),(16,596749970605233053198351302801),(18,13577312605488242204717),(19,118211795296389),(20,12281348129),(21,945879286637161748796570771492),(22,16175112405),(23,7647065172660064102874741282873385),(25,17114497145),(28,17181909032),(29,1044958821762605096),(31,628945781835020355566958993585),(33,9372026980363983921367),(34,13909669259035871125545),(35,105015642398841),(37,77380587593332633129156772),(38,8560320691627848400948),(39,1139543212849668321),(41,17114521721),(43,118211795853436),(44,139102516093015),(47,1139543211977056444),(48,34438037446717699365878619769694813686450176204831),(49,9195020328),(50,115457101795695841719885903),(52,9799016488),(53,9731907624),(54,9408848402120197767220),(55,5192928284428276736204644489552054),(56,9408979020804116897844),(57,69822218307228975781322792),(58,2040039),(60,72846230033291969760231464),(64,8892344074404871012511),(65,16710549544),(66,76473450434696947499671604),(67,106389051217826614702506001),(68,16175022289),(69,370272078236985594391291418254612587675654),(71,8486074293185168187433),(72,34156139369251541187166240),(73,945850874260566779193022922783),(75,77077101390495557019115572),(76,111230030490280091118739497),(78,86871888371745),(79,631416521285304317371212767284),(80,1139528367697019001),(81,9335137992517187502295),(82,15033679905),(83,631416521322206814367086944308),(84,16175145000),(85,96720817640513391661809705),(86,1153061707439128592),(87,10604478497),(88,14362271799),(90,594276206478919535674059317301),(92,15033663521),(93,963886880704634934),(94,9335011880181003591815),(95,16174981220),(98,7010591510958326538280),(99,8892371098751279972392),(101,132506520920184),(103,9335137992517187461333),(104,118211795476637),(107,86321663205428),(109,117107988783156),(110,86321663090740),(111,1013428127350055071),(113,117107988668468),(114,1040455223410303016),(115,116558702747783),(116,968361341596147809),(117,13208364209366676987945),(120,472950223541218124266982146088),(121,1040455223410417704),(124,1148550411634614462),(126,140202162249860),(134,68010010372108977739907124),(136,9372026980363983839378),(137,2576121064631700519975220572053521),(140,37783396506504934216425501),(141,118211392823431),(143,68625756470933596199128701562516209767),(145,15033565217),(146,9335020892328597643412),(147,33854018585804027250221100),(149,9372026980363983839415),(152,933476915842078520599944552501),(155,1711436585126035507),(156,76473007708335578977320993),(157,8377090783556487747642057330319454),(158,10603995169),(159,520010942184163553919679765195544680841260),(160,767558489956258389309608083460),(162,13208377720165559361615),(164,138552692973661),(167,1031427681042202664),(168,968343197238165588),(169,1148557009911480420),(170,1013430876330254481),(172,116556689252436),(176,5192923329040936266926642786893864),(177,139104932921470),(178,2576145825548438628967520579952672),(180,75263528333258758328188980),(181,1837537373954220110),(183,11363649243207575085076),(185,1013427024818315412),(186,77076068372827429485453364),(187,7708197100479039342841568797958221),(189,1711436586065633325),(190,544994935452770372),(191,9187446923794593243177),(193,77078319244936979655860264),(199,14228111481),(213,6004048859929574453011395905953833),(219,72846230253995290946314280),(222,95118829191208),(223,116558702551133),(225,90718635196456),(226,125905154768936),(228,95118829854772),(229,42540184510202357164639385862770950206),(231,125905155432500),(232,1085494518890553551),(233,1026915284114505769),(246,100617059360808),(247,70126220726134249444401192),(248,127005338427432),(249,100616522227752),(250,127005875298344),(251,127004801294376),(252,1085493418908516485),(255,38387896246749454301323311),(257,1035923583015108649),(261,38387564200851427920691238),(263,314474553374966073163514363964),(269,97317987590184),(271,968391030155239581),(272,990909028358987828),(273,101716033871912),(276,574461306762619314506298589224),(278,8560118003803140194344),(279,8560118009300832550952),(281,626467785988668796629268725968),(284,2039910),(285,983142),(287,8449437548705657290792),(292,1085494519159070806),(294,113945095885355379520225302),(295,38388007003782237519675484),(298,120960574529670),(299,38387896309794898664980512),(300,33551454981412405790564396),(302,127008962437172),(303,1022420481855356980),(305,93997819861729392307134505),(307,1950162550083887136),(313,38388007003782237519675452),(314,7748194943147648823081680679305247),(319,1044962122244219013),(321,8377266582831490986025017424551959),(322,136904567087144),(332,115464222261430140369600559),(334,70126220762169643533131816),(336,111225344855152483302187025),(343,1787959290716413956),(347,881489780646695517812570234948),(348,2576173061740423288364258709569580),(349,13208440776058035019846),(356,12282388532),(357,4361089485184458960587253675851808),(358,12013690932),(361,140754200338472),(368,314470926191642825358326612016),(370,103916265185332),(371,101715899752500),(373,846777896962129972),(374,846777896961998900),(375,828760198978109492),(376,846774597487591476),(377,846777896022474804),(379,1396149973036613654),(382,120410818715796),(385,136904768413748),(386,224858516987950),(396,101717106917416),(397,126035128889807458127020068),(398,13577366650333441073193),(399,136901613223976),(400,9408979025201760682172),(403,136351857418281),(405,38388007003780588386484328),(406,1031442526463115316),(415,1085494518219137190),(422,51510160955242453305135406470371016710),(434,842263300809064500),(438,139100905906228),(439,139100905775156),(444,9408969982263881269300),(445,314474553079800153585719427120),(457,15385156547615750807578),(463,105015642783903),(465,140200551743647),(466,4888575750733817389420529544822816),(471,3732404118460760474107254697328692),(472,33854018585813373099032620),(474,136905372803112),(480,309519165702405850142901403680),(495,16712015912),(496,9445872500154502996125),(497,132506789388328),(501,16710533160),(503,63473212966840619965446290012455157804),(513,15638241320),(516,77078208559968937770721400),(517,118211795296391),(518,1148557009911996468),(519,7646782895129944035435735413088278),(527,37480722248666069948809260),(535,3300910481552998296393927656567620767825862692),(536,933444573054567718107344601165),(538,11438017183853538697238),(542,123709353599123),(544,77380587633869427754893521),(549,1148554810285105300),(551,15638257704),(554,933445177628180507861923258416),(555,42540468503563585627910612355464724636),(559,81073589989720068),(560,38388006967746293205024828),(562,5111736719690863821277219252502569),(563,9150666052579048063017),(565,933445177628157989863786602583),(568,1121500773101920308),(570,1022603457747123634779745738814),(579,801730903558037556),(583,8892375605650248097928),(589,132503634845736),(606,8523364151434700537988),(621,6287802019076571733857219320627204),(625,9335133490566223077428),(644,1153061707440627872),(645,126035018123768025208995866),(646,1148550411231813822),(648,520014601475679303397798156758848247529525),(652,29319882571365127322697757),(672,77380661380312226233753790),(688,7637672709877039988872),(707,118209782145054),(709,15101255893),(715,64987621946024667106132100),(716,9187446939737511731252),(744,1139511322648936488),(754,616563355253274272528675012630),(759,107598714970261185723138084),(763,69288544861295081010345010651770241068),(778,7261652348468857451956025294110743),(779,136904566013992),(781,63478344906699133715565038659361538103),(783,520010942184180883266804128604303265316908),(800,81922609283100),(803,122060220391571),(810,8560302679977849061511),(812,140204444623077),(814,77380144799409572540940448),(819,968374534258720808),(821,3624304673),(826,1148557009375469783),(831,139102651064479),(832,314474553079777633937912414293),(835,132506520928461),(838,13577312605488242499601),(839,15033376853),(844,122060220833990),(846,10920981455022487576612),(857,38085258954455229361668140),(893,8377402724799867251619418779992086),(895,13134644792563942072388),(896,1711436585126035516),(899,115154243070420634778779670),(953,9799082121),(962,124826276857169123924754470),(978,846777896961876020),(994,138003005079700),(1011,213858904293420),(1014,4095564532965345116164),(1017,1441221706256875551),(1022,122060220588179),(1023,3252489),(1024,1153061709319880926),(1026,3318031),(1028,3547409),(1031,25993934493262710520725508),(1034,38387896309794898530533407),(1035,1697926885889466390),(1036,3318043),(1038,3137847),(1043,139653412757623),(1044,1711436586065502237),(1048,3252519),(1052,3449129),(1054,3547433),(1055,216057927548972),(1057,217707194990636),(1058,3320792278522472734724),(1059,222105241501740),(1066,38387896201690914952200230),(1069,3547445),(1075,3547447),(1076,222657145061452),(1081,38388006967746293204910118),(1087,3547457),(1088,933445177517486532621052477519),(1094,1013428127953821748),(1095,117108525670452),(1118,314474552489432272435614580767),(1120,3514721),(1125,3416421),(1128,14362091605),(1131,3449191),(1135,1139543211977195725),(1141,36574359997418663395590176),(1145,33854018585804027250196524),(1148,124826276857168574034927678),(1149,3481969),(1153,38387859407305048609521695),(1156,1139534415078260870),(1168,140204444524769),(1171,14020088513050473963580),(1173,1148541614467227795),(1181,131951059410985),(1185,116556286443604),(1200,828757449729155124),(1214,38387896273771601955577897),(1216,126451958226985),(1219,2576165636820860997555479705477161),(1232,123159530381396),(1239,9408979012007419551796),(1263,1441184869798633501),(1265,846777897297674292),(1266,1121499673590530100),(1267,9334881264244320411700),(1268,14093884498194169839678),(1274,3383607),(1275,14093884498192760234015),(1276,3416445),(1277,7564052382712138514580),(1281,1860056471401062422),(1284,139100905914420),(1286,140202833862860),(1291,103915527053364),(1292,3383679),(1293,1121496923536261172),(1294,846777894210412596),(1298,828760199582089268),(1302,4686035991408582983709),(1306,9371774752391269875764),(1309,8449455560355388366900),(1310,628941248031114869486241693846),(1311,111225640025578959729721392),(1316,15637348452),(1317,828762948495392820),(1323,127008023134358),(1327,122060220391559),(1328,140202162249863),(1329,1720444884831944759),(1331,1022420481855488052),(1341,1139527817807241268),(1342,968361341596360756),(1344,3320765255823988736044),(1347,959370087072161844),(1348,117107988676660),(1349,118210855846020),(1357,139102919499972),(1358,1139527817807241364),(1360,121510330744989),(1364,9445872508949925167261),(1365,118211594150023),(1368,131956697145449),(1370,7859141735599918260276),(1371,140200551833772),(1376,3449209),(1378,36574286156374983437443101),(1379,299617157098894247123516391441),(1380,3383655),(1381,8302021238599640678559),(1387,1148557008301629628),(1394,38388006967746290587664416),(1401,14020097521897922011165),(1402,990910129816969268),(1405,117111746961556),(1407,118211795476532),(1411,1396185707164614694),(1413,1148549861475516536),(1415,8449437545957482864692),(1417,136901613240372),(1418,13909417040410885677094),(1419,118211795263540),(1420,117112150016204),(1423,31434358922440823179313160),(1424,14227873879),(1430,86321663098932),(1431,1121496921522806845),(1438,14020097521899533074524),(1440,828762946817654836),(1441,8855464076159572877366),(1442,4612235521360111583261),(1447,1153060607525888052),(1455,14020088513050675093573),(1457,76473819184913245789143092),(1458,4685981958111276490793),(1467,127557309071495),(1468,1139511871331786804),(1469,1044961022799028276),(1473,1720444882952634419),(1480,314474552710793190325012996128),(1486,1126024165952250003),(1493,1720444885033213983),(1497,9445872508950931685428),(1498,140754199961652),(1500,255041944517008944324290019359),(1503,120960574455877),(1506,120960574447668),(1509,8855464044823222714428),(1513,14093884496544566927454),(1515,115758484614792717451845673),(1517,139650795937950),(1520,117658348609669),(1522,16980295892),(1527,118210788761747),(1528,118210789040275),(1532,1148554809278128180),(1533,5172640921855542077620071496843420),(1538,2393604140929220610521119093817382),(1542,287236245327382478658266857508),(1546,828762947891413044),(1556,138552693170293),(1557,990909030104014900),(1562,37783101313557160110850077),(1566,34155954712645874571542550),(1573,138551150108828),(1575,1153045214563803169),(1580,1153061707440644256),(1581,108203214782563847118823462),(1584,314470925933343354736590790688),(1586,111225861386506744732450857),(1587,11843372712352746872892),(1592,8781650092015765151889),(1593,1085494518890414216),(1604,1135007172124975158),(1606,1135033560404377661),(1610,140202162692303),(1614,77380587588826834210037908),(1616,36574359997418663529906208),(1618,38387859407305049414828063),(1619,125358553636981),(1624,8855464076159304409142),(1625,138553766912117),(1627,1148550411231920335),(1635,1139534415615680711),(1636,68627683121558699099494753616242483238),(1639,1126026365982359730),(1642,1153061709319749822),(1645,126459139006569),(1646,14093884494344469831742),(1648,8322211925),(1650,1441214007192395808),(1655,1117018059497611305),(1656,1080964524003893300),(1660,4685981958111746252841),(1662,886400735277397602011667947561),(1668,38387933167259749374681126),(1670,4685968447862754172966),(1671,1004420928229703839),(1674,38387453520386983515840553),(1684,1040453574142976132),(1685,118209782145156),(1687,14093884496544902029359),(1688,15034138745),(1690,14094708658021262041135),(1691,127008492937426),(1692,1153060607929049303),(1695,933473892936837314568285249577),(1704,107598678058756989990314020),(1705,77380587570808036982833302),(1706,33853944789819433645621292),(1712,1441221708136013856),(1716,1153045214564942031),(1717,13208413752811003355174),(1720,7932955736241568268447),(1725,76170591758968490734878868),(1730,8892371093253319286929),(1738,118211594346631),(1740,37783101318059662709833774),(1742,38388006886672702141603886),(1747,37783433336941040001228877),(1748,127008492937429),(1750,89464975227449398050234376),(1753,1085494518219407496),(1754,38388006981251042021662752),(1755,8191322758107861598354),(1758,132506520756388),(1760,1783495277937418316),(1761,1085495069048955046),(1768,1148557009912430780),(1774,119861197504711),(1783,8560316187477793636484),(1787,8560316187478465282246),(1788,9335174023513430991036),(1789,31132127499066211769253910),(1790,1031448024021442708),(1792,77380661434356521609445582),(1794,936857587298787463),(1797,122060220588167),(1806,127557308579911),(1813,122060220711091),(1815,1441185968370737169),(1819,9335174023513430990996),(1822,1441221702901375008),(1823,139104932864184),(1824,140204444491960),(1836,16711983288),(1837,14093884491596093440062),(1838,14093884491596093464607),(1842,14093884498192559169598),(1855,1153054011261837361),(1860,107598678099293235598630948),(1867,1153054010859307228),(1870,136354877857879),(1872,132506655146191),(1877,14020097521899197399069),(1878,125908377288852),(1892,118211594543254),(1893,17114800369),(1895,117112082899092),(1897,1441185968370720785),(1900,1720444885033271351),(1901,17181909221),(1908,140204444549345),(1910,1080994217999245484),(1911,1441205210763886623),(1914,136905372795105),(1926,139102651064525),(1929,123709487833223),(1933,125908847091925),(1937,127008023158934),(1948,38387859407305048609513501),(1950,8302034746649542385821),(1951,16712081633),(1953,13577312605488242360361),(1962,1004416529646256264),(1968,14631444625),(1972,1148557009039925461),(1981,8744801651410431770822),(1990,963857191810539654),(1994,15101280465),(2007,113945944440104513876451369),(2010,125908511531156),(2011,1693419987324936247),(2014,136351858475049),(2015,13134545706772720951337),(2016,139104932921456),(2019,1144052860529148088),(2024,13872514559911377379369),(2026,76171182117838041390915780),(2035,1441221703773716511),(2037,131956831363177),(2045,1396163716931960851),(2047,117659958976631),(2048,136353804632183),(2050,1148557009912447198),(2051,139103053717710),(2059,127008694296791),(2061,38386900045993434027507756),(2062,4686036011203483729982),(2071,4612091385279905505326),(2072,1693419988264484965),(2074,552159645380695914853813379110),(2079,13245334270803194994789),(2086,107598235323386772274356229),(2088,1720444884563640379),(2090,13577312604388730732585),(2091,1441214007326769193),(2097,4686036011203080994878),(2099,1441220607819104301),(2100,1787968085936906244),(2104,4685981958111477702687),(2121,1711436585663037499),(2128,1139543212245655728),(2130,15385147559110341468186),(2135,4686036011203685048382),(2143,1022576255735541137062188507191),(2144,7010591510957521100935),(2151,59243416400319521383055493),(2161,107599010140684363212816420),(2187,5111761501465224958596606862622853),(2191,16643711061),(2192,37783101313557161385992224),(2199,7748791630851748451635522859499567),(2200,287234733911821991750637264932),(2204,123709890871453),(2205,517497323985521333182413652016),(2206,13577312604388730724400),(2207,1148555357825917087),(2211,139103322218702),(2213,13208904654516906664006),(2220,37782363340203724858834988),(2232,120410952949910),(2246,131406069620886),(2256,123709890928846),(2265,1441220602986995729),(2275,132506654990502),(2282,10469777441),(2284,127557308817541),(2285,139104932896993),(2287,1085494518890553540),(2290,127008962683044),(2294,16980582641),(2297,136901614297140),(2304,38388006981251042021474335),(2306,38387564200851427920633894),(2309,1139528917520408735),(2310,38386863030896550052356118),(2313,1860109250173788182),(2318,38387859407305048609513489),(2328,968375087236694163),(2338,1085495067840979080),(2340,1040449725718372535),(2341,10134659209),(2347,114859759342613977125863469),(2349,1135037413527888044),(2357,136905372770529),(2358,9445746396616359338188),(2363,8560316192426536075462),(2364,123709353599109),(2367,125909182669013),(2372,1441220607818833937),(2383,36574286196931569339588625),(2391,14362288213),(2392,14363033721),(2396,1013428127350055059),(2400,14228070497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753178 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2544015802f1289 0x286448b885b0362 0x1cac31d874f1216 0x14c4ab87390016) (w 0x4c4aa92c10006 0xc4a48005129a 0x4c01692c08027 0x13fc001800512a2)) (q (w 0x4aa009c0050006 0xc00980530da2 0x15ac21885108057 0xac4a78bd30d42) (w 0x1d74032891710fe 0x744a6890b1432 0x1ce43a7890d13f2 0x2c009863d0e56))) (q (q (w 0xc0298957000a 0x27dc074893e803b 0x2bcc49e801d128a 0x286448689f9000a) (w 0x255c39c874f1216 0x4c31e872b00a6 0x3d5200ec00b0006 0x12f454d85af004e)) (q (w 0x49246d4920b17e2 0x12013c3f90966 0x9c017c0032582 0xc02980050b66) (w 0x104a013c01d12aa 0x2640178a9b1ec2 0xaec35083c707ce 0x9c4a784671f7e)))) (q (q (q (w 0x1b44002874d129a 0x242c564890d1196 0x1ce43a7891311f6 0x18f4395805312ae) (w 0x255400580030026 0x6ac15c4027803a 0x319423d84790276 0x1d3414f8f43064e)) (q (w 0x245c41e890b000a 0x1ce43a7891311f6 0x74005863d0e56 0xac4a786a10bc6) (w 0x14c4ab8013004e 0x39742c3893f0006 0x14013802b129e 0x1ce43a7890b1432))) (q (q (w 0x18f4395805312ae 0x252400580030026 0x2a7409280b4804f 0x1b442598f0d1e46) (w 0x252400e89550026 0x5bc06492c1004e 0x1d3c48b885b000a 0x252402989570e72)) (q (w 0xc009863d0e56 0x7601389450016 0x744a686490261 0x255c39c874f07f2) (w 0x18f4395894900a6 0x251400580030026 0x9c4a2808f004e 0x4c4a4805312ae))))) (q (q (q (q (w 0x1427f800b0006 0x15431140038006 0x50c2b0400583ee 0x4e2b38d3e8017) (w 0xf5c3248fd50099 0x106200ec0030bbe 0xcb420183fb00c6 0x11d2013c00307ae)) (q (w 0xe24485881701da 0x9c4a4402b8d42 0x8a2013c95500b2 0xc6416481c50806) (w 0xb82017c003029e 0x11fc35083990aee 0x24ec49c894f127e 0x2f431e81110236))) (q (q (w 0x25444a580db200e 0x3ed478d83d7065a 0x255c05f80570b16 0xc02989550bc6) (w 0x36541964027804e 0xc600184b3128a 0x255402c8949004e 0xf60018616804f)) (q (w 0xfec32f840b0831 0x10600183d7065a 0x254a02ac17f0b2d 0x1960208057804e) (w 0x7143e783e30095 0xc0c4a2404b8006 0x253c2b78b651492 0x37e203dc00300ea)))) (q (q (q (w 0xc71b8e3f05ca 0xb403d895080fb 0x252401e80270bc6 0x255402b807d1296) (w 0x54c4ab406580ca 0x15c01385e300ca 0x13fc4a9402792aa 0x42bc8f2894e80af)) (q (w 0x254c1c4802d12a2 0x19600181c5004e 0x1ee93f8f950099 0x1f600183d70806) (w 0x1fe1ac81991721 0xbc2046c6a112f9 0x2c1c10882bd0352 0xd1c09388f303b2))) (q (q (w 0x27e410792570682 0x3ebc43f8867107a 0x40743a78917121a 0x1c941c487450eba) (w 0x744a7408f8006 0xb44a8863d011a 0x9c3ae877712a6 0x18482b406580ca)) (q (w 0x245c43f838720ce 0x2564fa8cc880c3 0x255c04cc0531a61 0x1f4059c95300ca) (w 0x93407d845e80fb 0x105449e83e72366 0x24fc02d80150022 0xa7c030869d1b5a)))))) (q (q (q (q (q (w 0x3fec41e887f0e4a 0x1cfc7e8891710ce 0x255c029894903be 0x253c7f58f9500b7) (w 0xf5c00e927f12a2 0x9c3bb85e3017e 0x1944a9807d0166 0xb3406d82ee803b)) (q (w 0x1f61c490ae80cb 0x3b62032c00300c9 0x1d7471e8d6107de 0x2a240f9802e8167) (w 0xc4a28319047e 0x740188948805f 0x2d66cc90548063 0x37f205bc01d1289))) (q (q (w 0x25442328003111e 0x178c27f894b017e 0xbc01387250eee 0x7405b800304ba) (w 0x10cc6aa401d8062 0x7600e8952805f 0x255a018c5771029 0x1044a440b78cb2)) (q (w 0xf400e4041803a 0x18143378c34817b 0x1fe29b807e817f 0x30e00185511855) (w 0x3262b78b6512a1 0x741eb865f00f5 0x32403dc94b0006 0x253c01680bd0082)))) (q (q (q (w 0x72016c01d00ea 0x475405f4041816e 0x223c173851f127a 0x3f5438e8ead09aa) (w 0x197c72c804d12a2 0x74013877707ae 0xb402080bd0006 0x27d437d402780f6)) (q (w 0x9e0138944805b 0x152020ce590039 0x13600191f30592 0x7401391f30081) (w 0x4b044a9401d8006 0x4c8314027803a 0x4e1c486350e9e 0x18d40ef90351a7d))) (q (q (w 0x6644b340418712 0x1ee319808c80ab 0x1ec0ef86331a11 0x1fb4308408d8d42) (w 0x1a7438880150c26 0x27d4564883905f2 0x21d443c80f501de 0xe1c7778dfb163e)) (q (w 0x77c3a4829f032a 0x28ec00740bd8c66 0x255432f8fc0817f 0x744a340c9804e) (w 0xc30b8026819b 0x38f4017877a81a7 0x24dc497887f13f2 0x24fc09e89f7117a))))) (q (q (q (q (w 0xd1c3ae852f0e5e 0x46c687402f86ae 0x1a1c5bd800f14be 0x190405f40d58006) (w 0x35438f871d1556 0x178c1a0802f14fa 0x13ca017c003127a 0x3b42b380bf8e3a)) (q (w 0x29f417b8ed901aa 0x247405288671432 0xbc3bf8db51252 0x1d7403f8389127a) (w 0x1cbc32f85b3016e 0x253c0ef80cd0a5e 0x2514468800300ea 0x32401380cd01a6))) (q (q (w 0x3b4165402f92a2 0xc7c2f28633053e 0xe2403a8e59129e 0x33844a4802f0006) (w 0x58a05bc027019a 0x255405b80c98cbe 0x190424340b7804e 0x1c7c3378c352242)) (q (w 0x73c1ed8b7b0c0a 0x2f449f80fd14c2 0x39643eb894f063e 0x1d42d984df1db6) (w 0xc32f87770da2 0x33405b852f11a2 0x179205bc027005e 0x253c052813901da)))) (q (q (q (w 0x255467089490192 0x445a064c00300ea 0x2cb40e783db00ce 0x29f43eb8a61001e) (w 0x2344001865f1db6 0x1ddc05291d50246 0x1b4401385b30192 0x251405b80cd005e)) (q (w 0xbe6708948804f 0x12c8a3848d02c1 0xc013894b0f9e 0x19e00181c88097) (w 0xbba05bc00305d5 0xc4b040c98006 0x36600182ec81a7 0xbca070c00305e1))) (q (q (w 0xc44740e98006 0x36e00180da81df 0x38a07ac00305c9 0xc17340e38006) (w 0x3ee00182cc81ef 0xb2207fc0030371 0xc1b741018006 0x446001836c820f)) (q (w 0x278a08dc003135d 0xc4f241218006 0x49e0018b12824b 0x285a095c00313cd) (w 0xc50d412f8006 0x4ce0018a1c8263 0x282209ac0031449 0xc52541398006))))))) (q (q (q (q (q (q (w 0x4f60018a668277 0x29f20a1c00314f5 0xc1bc41478006 0x5360018ab48297) (w 0x1e920a9c00308e1 0xc57a415b8006 0x5860018afe82bf 0x2c5a0b1c003161d)) (q (w 0xc5a741678006 0x5c60018a8882df 0x28d20bcc00316c5 0xc32041818006) (w 0x62e0018b78830f 0x10320ccc0031765 0xc446419b8006 0x69e0018bb48347))) (q (q (w 0x2f120d5c00309c5 0xc54341af8006 0x6d60018bf88363 0x9720dcc0031681) (w 0xc60a41bb8006 0x71e00183ae8383 0x30aa0e4c0030605 0xc06b41cd8006)) (q (w 0x73e00191f281af 0x88204fc003013d 0xc05341d58006 0x76e0018b2c814f) (w 0x43206ec00301b9 0xc1b2410d8006 0x786001831e83bb 0x33c20e2c0030389)))) (q (q (q (w 0xc0b441e58006 0x216001808482d3 0x70a0f3c00304bd 0xc01441c38006) (w 0x7a600183188053 0x53a0dec0030379 0xc11f414f8006 0x7de00185d083d7)) (q (w 0x199a0fdc00307d5 0xc2cc41fd8006 0x1b6001806c8403 0x19aa0bac00302e9) (w 0xc03842078006 0x826001846480e3 0x1e204bc003012d 0x12c4a840038006))) (q (q (w 0x1043a7404b92aa 0x1e63a487290c6a 0x252c5f2926b12a6 0x3344aa8027003a) (w 0x255a025c9510096 0x744a58be50cea 0x25440258955004e 0x2a2c031841a8097)) (q (w 0x4a406e818701ae 0x3ec06a810c81bb 0x15140fc40d58e3e 0x3c4c0408069001e) (w 0x6340c9893f028e 0x3540708341074a 0x24e406e81dd0936 0x7140db849f1b7a))))) (q (q (q (q (w 0x254c00e803312ae 0xf8c013894b1dea 0x84102800281ab 0x2bc49c8f1300d6) (w 0x36d4145818d032e 0x24f40df8359145a 0xe2424f8dbd01aa 0x255c0e2872f0c0e)) (q (w 0x252c77a89530066 0x12c00e83e3004e 0x1f441694003819a 0xc4a484fd12a6) (w 0xe06680271296 0x252010c0271295 0x255a025c1df0e92 0x49ac4a9803300f2))) (q (q (w 0x9c4a580cd003a 0x13f406540038006 0x9c4a580031292 0xec2001c951019a) (w 0x418c80e834706ae 0x6446da4027841e 0x1e6397853b06b2 0x1d44a984fd0491)) (q (w 0x8400180cd129e 0x2be1578140812b 0xcc27e80431369 0x2544e5807513a6) (w 0x7406680030042 0xac3a74003928a 0xc368894f1fd6 0x25606687290e8a)))) (q (q (q (w 0x254065c03d12a5 0x1e5c00186d10086 0x476c4a940d58042 0x10c04a89550042) (w 0xc36880210f2e 0x12ac08a850a812b 0x3763b1857d0a52 0x2543ae807b129d)) (q (w 0x1b4402180d50006 0x10e01087970006 0xb656486150059 0x256021801d2561) (w 0x2344a140cb8196 0x2544a9408d803a 0xbc3ae807b0472 0x25400180cb011a))) (q (q (w 0x5644d440038086 0xe1c0c883c28087 0x2360c7895280f7 0x255a04ac01d0006) (w 0xa0c43a40038006 0x32e14f83c3187a 0x25401089210005 0xf8c4a84003928a)) (q (w 0x255409c81ed0452 0x53c0f481c50202 0x48042c340218006 0x254c04680470622) (w 0xd040f48101003a 0x2360018029029e 0x61c1f1853b0392 0x7a40f581fd12a2)))))) (q (q (q (q (q (w 0x84066872f0006 0x4abc14289528043 0x8600180cd0042 0x4040b180d7001d) (w 0x25600181e903d6 0x25542c3813b0271 0x1ca40f28957194a 0xd040f4801d0066)) (q (w 0xa401086d1029e 0x8c07840d58006 0x7b409d830f1a56 0x40406a89d90272) (w 0x7a40f5814f038a 0x6fc04640238006 0xc0fe8095003a 0x3c2011c0230e5e))) (q (q (w 0x7b409d830f2496 0x7ac0a781c50202 0x332046c00303d2 0x4e2011c03d0046) (w 0xf6001814f011a 0x18c4614846b0e9d 0x267c3a389a90086 0xc0dd89a50046)) (q (w 0x74010803d1356 0x4aba010c003050a 0xa144a980210046 0x26844d440218006) (w 0x3194012841e8047 0x339471e9051147e 0x244c43f8a1911f6 0xa42f189171216)))) (q (q (q (w 0x6ec4138633053e 0x8400e80330006 0x73c72c40258d42 0x23634780cc807b) (w 0x1c44ed409592a6 0xfa038c9d313b2 0x6ec02790a10cb6 0x1d6c0e5403f8006)) (q (w 0x1e5c01f8954809f 0x63a01fc09512a2 0x1c401f8095803a 0x944a7403f807e) (w 0x209c394863d0e9e 0x8406680030376 0x25401f89530f2e 0x196c379402592a6))) (q (q (w 0x2cf43378951093e 0x1a7c22e89f922b2 0xd5c1a3828b051a 0x240c80e9063121a) (w 0x1cbc014874f1942 0xc0dd8827019a 0x234010801d0066 0x6ec4c0403f871e)) (q (w 0x1a1a038c0030042 0x24fc06f8595017e 0x2544001803f0b0e 0x253a01fc08d00e2) (w 0x242c49f8047023e 0xa7c31e8fd11206 0x3343978029007e 0xcc00181bb104e))))) (q (q (q (q (w 0x255c3ae8021003a 0x254c012801d0066 0x33200ec003007a 0x7600e8949223e) (w 0xe00e803d0005 0x252200ecc4b0405 0x860778a9d0966 0x213428c80870549)) (q (w 0x20fc66e86ab10d2 0x23040f1813f108e 0x90c1a28ac91432 0x2b144858915162a) (w 0x1c9c7db89030aee 0x24fc7de893d0712 0x25144a9894d19b6 0x1d043038021013a))) (q (q (w 0x1a411740258006 0xd0405481d70362 0x2b141458041162a 0x1c9c4818fb70aee) (w 0x336c49f893d0712 0x944a28953129a 0x1d043038021013a 0x1d144cc40218006)) (q (w 0x3dc0f740258e72 0x6bc26b800f00d2 0x370c1118db2807b 0xa2c01e90070912) (w 0x3b450188750fe6 0x12cc010894f14ae 0x2a40b38577128a 0x1fca01ecfbd127e)))) (q (q (q (w 0x21fc0e68aa11cfe 0x2d1449b8cdb127a 0x1f543ae89f720c6 0x1c9c2bb803d12aa) (w 0x254c4a6893f0712 0xc2598797128a 0xfe3968eaa807b 0x73455081e71d41)) (q (w 0x336c49e834101de 0x1d748318b450062 0x15dc4a687270966 0x18c14e40318006) (w 0x3edc007828b0c76 0x21d448581b11dde 0x3b49068a030682 0x844a78a570c9e))) (q (q (w 0x15dc0b3803112aa 0x253449f8389014a 0x9401e894512a6 0x25244a880030966) (w 0x24f2010c9471296 0x25543ae8b4501a2 0xe244a687270cfe 0x254c4a389450006)) (q (w 0x17bc2fa40319292 0x252c0188020807b 0x40c51e87fc8043 0x36540b8800f09ae) (w 0xc6259879702ce 0x18e0d8815b001d 0x35ea038c0312581 0x482c10f8aab02e2)))))))) (q (q (q (q (q (q (q (w 0x21e259810922e2 0x322038c0712582 0x254a046c0e30386 0x252c4a4802100e2) (w 0x36a407692128043 0x242c015894f1e46 0x25343688ab11f6e 0x254c01089450006)) (q (w 0x8496089a88043 0xc2010c94b1292 0x25240118021010e 0xe7a010c9530d1e) (w 0x51c188800f01a6 0x7f40f481010212 0x62c095800e8047 0x3c0e180e88063))) (q (q (w 0x7c419f407183b6 0xed40f08756810f 0x2760fd8020812b 0x24fc76c881d0869) (w 0x3f1c03a812712aa 0x5846ee86990ace 0xbf40a1809d0f2e 0x3b2407680ef1d9e)) (q (w 0x8425981cd1542 0x24f403f8944817f 0x1fe03a8955129e 0x8404e8167009a) (w 0x3468f68950819b 0x2fe01080bf019a 0x165a03fc1cf00fd 0x1212066c1010402)))) (q (q (q (w 0x24fc45e81131b4e 0x345435585db014a 0x227c1ab83470712 0x18bc3ae81ff060a) (w 0xbda069c003129a 0x13c407683e704c6 0x476206ac1df09e6 0x1c8425c80e10112)) (q (w 0x297c0ed800f01aa 0x42944344089828e 0x24bc163842d022e 0x167c4f488550856) (w 0x55c04485670b4a 0xd5c423881901a6 0x19940948341068e 0x176c0ef874512a2))) (q (q (w 0x1aac317875d03fe 0x253c1c4894d1a2a 0xc0108075013a 0x128c70e804a8113) (w 0x48c48e81470ee6 0x2245c8877f014a 0x19943ae83890c5e 0x49c4a6894f0e66)) (q (w 0x251c0a4895112aa 0x8405f809d00ea 0x843cb8fc70006 0x1fa025c02101a2) (w 0x2f6c0e9407f81a2 0x29633289508113 0x274025807f0eae 0x39c101404b8042))))) (q (q (q (q (w 0x161c0e081810276 0x12e025894a80ff 0xc4a68cf9129d 0x274069c075017f) (w 0x17206ac04b0042 0x84c826868d0ffe 0x20d446488f51b82 0x75c33987850416)) (q (w 0x6a40e0837d181a 0x2dc695803502a6 0x2554083812b0062 0x3344a386810e66) (w 0x18bc350810102fe 0x253c4a2829f0bb6 0x1d406a8127129a 0xc025809d0042))) (q (q (w 0x1a840ef8d0c8063 0x334838807e806b 0x1d43cb894502fe 0x12c06981270062) (w 0x1d44a78021013a 0x864a4894b0042 0x7cc860403180ae 0xfc49e404b83d2)) (q (w 0x254201fc003129a 0x8202ec031012a 0x7244a2407f9642 0x13945eb8b82812b) (w 0x77c1c482f7160e 0x336001894c813b 0x2552069c13503a5 0x752068c03101a2)))) (q (q (q (w 0x4d406c81d30f12 0x69c0e781010262 0x18bc04e40d58006 0xc4a6894f0bb6) (w 0x1d476c893710ce 0x2740528094813b 0xc402e80210ade 0x6c4a9405d81a2)) (q (w 0x106c145913a812b 0xaec03583e7045e 0x24c434688d71272 0x23e472d81d711ea) (w 0x253c1ef86a1240a 0xe240f080750ade 0xc406682390c56 0x59204ec02100ba))) (q (q (w 0x27431c8cf900aa 0x15bc4aa81ab019a 0x1d402e86d10042 0x22202ac0030062) (w 0xd041898125020a 0xdf41058c6103ae 0x354071817102d2 0x25144a782070202)) (q (w 0x1d42b784df0f2e 0xc04180cd024e 0x174010805512aa 0x2fc01c40558062) (w 0x1ddc3eb803100ea 0x1e5c02e86d100aa 0x2d0c314837a8107 0x69c3ac829f132a)))))) (q (q (q (q (q (w 0x1b442b781270072 0x1f5c041800300ea 0x843cb80550eee 0x1fc018805d0da2) (w 0x8cc74b40219296 0x33c3e7849f0152 0x34ac6a940318006 0x193c13f8f7b24ee)) (q (w 0xc3e7849f07f2 0x37dc1f991388073 0x127c0cf8f3d0102 0x18d44c340558006) (w 0x3bc0b9405d8e86 0x18b4393817680ff 0x842c589488103 0x5bc554926c8107))) (q (q (w 0x2263e78557020e 0x6943e78d390cb9 0x20fc42682a50136 0xd041aa834500be) (w 0x55c03d8ac51a6a 0x286448b886710fe 0x2544044893d1216 0x255439c87270e9e)) (q (w 0xc2044c021019a 0x2544044893f0b2a 0x662018c9550042 0x127c1fc808724ee) (w 0x18a44a88cdb0f9e 0x255404180210062 0x2bc42140318006 0x3ce41aa8345051a)))) (q (q (q (w 0x245c4338389158a 0x72a043c7390e9e 0x6cc01e870b0cde 0x21c14583cb209a) (w 0x214252893d1e72 0x21fc1c48e2f1272 0x1d3c48688cb122e 0x1f3c39c87270c76)) (q (w 0x3b4c49c403d8042 0x253c215893d1b0a 0x10469c83e111be 0x245c43f83890e72) (w 0x24fc01085950f9e 0x1d3c4a88947007a 0x1c9c39c80310c76 0x25244aa8083019a))) (q (q (w 0x56c95c800e8063 0x4ea01ec10100be 0x4e465280418b0e 0x1c9c010803d0682) (w 0xe466d403d8052 0x25140f481fd007a 0xc066802112a2 0x1f3c027878e807b)) (q (w 0xe44a7404f8042 0x114454083c902fa 0x1f3c4a38d390856 0x3741a2804f0cde) (w 0x214252805f127a 0x24e414582970682 0xe3c7178903194a 0x38f44a3890d0042))))) (q (q (q (q (w 0x1d3c48b887f0052 0xe639c87270c76 0x165427b8cc70145 0x251401c893f0b0e) (w 0x2524018803d12a2 0x20c066802112aa 0x9c0408a808063 0x418c697845d0afa)) (q (w 0x232c1c78903203a 0x21fc6b0890b1432 0x24344fc817b122e 0x1d7439c87270e9e) (w 0xdc4074039819a 0x85c1088b07002a 0x103c14681d902ba 0x4c76c80270166))) (q (q (w 0x20f4433887f0712 0x24344fc817b122e 0x242c50c80310eba 0x334393863b0e9e) (w 0xb1413a40138e72 0x57420782fb0102 0x232c48b88670072 0x1d7448689f902f6)) (q (w 0x242c50c8ed90712 0x1ce406687270e9e 0x9e0df803e802b 0x5449f80a900a9) (w 0x25240108ed90ace 0x9c4858a1912a2 0x1c9c3a7890d13f2 0x20c0188739019a)))) (q (q (q (w 0x8c01c893e806f 0x9c01b89450052 0x1ce43a7890d13f2 0xc404180cd0e4e) (w 0xd044fd40239292 0x159c03c8257127a 0x295c69b89450182 0x2fc45f7838f0326)) (q (w 0x10ac49f89390976 0xfe4079806b00d2 0x123c0e891df202e 0x84011862919b6) (w 0x2524018875d0e72 0xc041894712a2 0x8c00989488047 0x3c03380e08027))) (q (q (w 0x14411e812f03b6 0x35c40c4811d0502 0x16540cf8147030a 0x11c01c893f0b0e) (w 0x4c4a281010052 0x1d3c48689f9004e 0xc44a480230c76 0x8439c87270106)) (q (w 0x3cfc4a94013819a 0x4e010801312a2 0x14f44a381a31279 0x8433d824f0a72) (w 0x7d466740238e4e 0x12ec081923102f2 0x7f40fb815b001e 0x9e001810103d2))))))) (q (q (q (q (q (q (w 0x4912018c1711211 0x1fc4a340378c9e 0xe4a01cc02109fa 0x83c30f803d825a) (w 0xfc1ac853d1942 0x286492b8039127a 0x15e443f89f91592 0x245c486890b127e)) (q (w 0x1d0c3a7801520c6 0x25141c480cd0e4e 0x4c00d875d03d2 0xfd41118c72802b) (w 0x31c0d791a1238e 0x13f44a3801519b6 0x5600180130042 0x13e26f809312dd))) (q (q (w 0x6c5d58039127d 0x1d0c3a7890b1432 0x328401e901a8073 0x14f448683891db2) (w 0x245c43f83590532 0x1d0c3a7890b1432 0x187c039894e807b 0x2346b0804b001e)) (q (w 0x25140808029008e 0xfc29e852b007a 0x5ec49f8039127a 0x6c4a3875d1756) (w 0x245c43f801509fa 0x2864564890d13f2 0x334393874f1216 0x1bca01cc0130e86)))) (q (q (q (w 0x496c35b91c70436 0x6bc03281352342 0x127c06380fb01b6 0x6c4a38cdb0eee) (w 0xe4001862909fa 0x254c0098021002a 0xe600d8012802b 0x286476c857f011d)) (q (w 0x1c9c31d874f1216 0xf60098743019a 0x253c56580370855 0x187c0d081550ee6) (w 0x14f42958939035e 0x24f401f91b30a3e 0x21fc010849f00fe 0x1d740bd8ac9122e))) (q (q (w 0x2eac49f890d13f2 0x1d3c4858a190072 0x1d0c06687270c76 0xde0148d610026) (w 0xf6077803d1289 0x24f402e83590c35 0x245c43f803d128a 0x242c50c890d13f2)) (q (w 0x334393863b0e9e 0x21fc01b80130e86 0x18ec3a78039122e 0x1d0c0668727002a) (w 0x4c27e89470026 0x34c064401392a6 0x3cfc01040158006 0x18a009c9510026))))) (q (q (q (q (w 0x1d40a9830f003a 0x253a00ec1cf0202 0x4a7c015893901ca 0x251431b87270e9e) (w 0x844a4894d12a6 0x3ef400180250026 0xac227894e806f 0x18dc393874f1bde)) (q (w 0x254c4a2800907f6 0x1c40348949129a 0x62c08380250026 0x4a004c00312aa) (w 0xf1c15b4035806a 0x1dcc2b3841514c6 0x6342e788cb1432 0x3e54486890b1272))) (q (q (w 0x1c9c3a7921d1206 0x25344a983f9202e 0x251401a894f1292 0x62c0048cef053e) (w 0x840838557006e 0x255404180250026 0x1d3a004c93d0006 0xac01ac003194e)) (q (w 0x4c4d889c50c62 0xac4a440378006 0x254c009862b2062 0x1ac20d4037806e) (w 0x405c22789391f2a 0x18dc3938ac707f2 0x3344a48953129e 0xe6010838f0026)))) (q (q (q (w 0x9401c80371289 0xd44a940378322 0x251403d88791582 0x2401b8cef053e) (w 0xc01280130106 0xd040ad4009927e 0x34a482b8fbd1c56 0x253c43f80f307f2)) (q (w 0x18dc818802b122e 0x25244a689530b2a 0x2401280130042 0x264a280030712) (w 0x1aa41a383570bed 0xcac139890d1102 0x19c431b8947006a 0x25344a9858b0e4e))) (q (q (w 0x9400980211292 0x2600180090eba 0xd0409c8fe70081 0x9601481e9004e) (w 0x13dc1f383f92295 0xc4a689490026 0x240c2c3893f0b2a 0x21fc5648025053e)) (q (w 0x1ce43a789171216 0x25344a987270c6e 0xa400980211292 0x40ba004c0030012) (w 0x251c29386a90d4e 0x20c127832b04e6 0x1c9c33886370046 0x25544a4894d12a6)))))) (q (q (q (q (q (w 0x2600180130012 0x4c4a280bf03f5 0x96004802380ea 0xdf40858b2f08c1) (w 0x316c0eb830f0626 0x253c3a086a1207e 0x38fc3148955129a 0x9408081cf0392)) (q (w 0x8400480751292 0x3fa004c0030026 0x22012c7e7104a 0x41a6401b8036) (w 0x35442f580250e22 0x219c46589f916be 0x245c48686a92036 0x4074831834706ae))) (q (q (w 0x18dc12782730e9e 0x1d7400487430ce2 0x6c009807d0e4a 0x2d2012c0cd0712) (w 0x415c1e18347189e 0x159c2bc887f11f6 0x245c48984550d52 0x3f4414f901d20c6)) (q (w 0x841c480250c7a 0x1b443e980090e86 0x1d3400d87770026 0x5cc02740258f2e) (w 0x242c6448a1901de 0x2d0c05d874f04e6 0x137c01080251962 0x1b4439280090e86)))) (q (q (q (w 0xc00d87770026 0x400c808a804b 0x1b8c24183cd002e 0x227c4028e650766) (w 0xc144238d9d1112 0x13f42d990e31aa2 0xd5c1a387250042 0x19c43ae912f1756)) (q (w 0x18dc00487430036 0x6a409040018026 0x232c50c88fb0002 0x244c44083411012) (w 0x9cc48b890d1216 0x19c431b824f0e9e 0x1d0c00981e9019a 0x6c392875d0012))) (q (q (w 0x382000c0250052 0x6a44a3893d01de 0x11ac4218831085e 0xd041ac83471c7a) (w 0x114475887f107a 0x18f47e8829f122e 0xbd408080290002 0x13f43a18013004a)) (q (w 0x254c00d87250012 0x2552004c0230003 0x40e780211c7e 0x7ec00040178012) (w 0x75c439894c8033 0x404572837d061e 0x4c14f8001039e 0x2401480170032))))) (q (q (q (q (w 0x403a894f0006 0x2522004c9570003 0x254c009c00900a6 0x57a00cc095002f) (w 0x1bfc4a8401b9542 0x13744ab83c7196e 0x2bec4a5842b0aa2 0x10c07784ff05fa)) (q (w 0x232c00c800109fa 0x181c74e9031121a 0x8600b80cd0c5a 0x8e1c381191279) (w 0x7c3af853d1089 0x51474489270e02 0x60c5e589510ce2 0x24fc49e859b06b2))) (q (q (w 0x1cb43bb802312ae 0x24344fc88cb09fa 0x18b4818890b1592 0x13fc4a580010006) (w 0x13f402180190042 0x33430380171d3a 0x664a989450002 0x4c26f80590141)) (q (w 0x2e7200fc00112aa 0x860b8800f0296 0xc3c0f681f3029a 0x7a4046804712ae) (w 0x10a011c0010202 0x7c009802309fa 0xc00c86070bc2 0xe9c06240198002)))) (q (q (q (w 0x48200fc1e90202 0x12455b81bd01e2 0x840f98313061e 0x7a4080808d029a) (w 0x644a9401f803e 0x1a432a800e8033 0x10f417e8afb24f2 0x253c49e844f01de)) (q (w 0xcc00c84ff1296 0x21fc9448938801f 0x1d3c1e389170076 0x344a88ab11796) (w 0xd6465984ff1296 0xcc02c8955001e 0xc00c894f089e 0x2400980532002))) (q (q (w 0x325400d400d92a6 0x274400f8032801f 0x6e00180010bc2 0x70c11682290265) (w 0x7e0fa81e90202 0x324078804902e1 0xcc55b81bd016e 0x7d4189830f0012)) (q (w 0x7a408080190036 0x113c00f401b801a 0x27340fa83131a56 0x1200fc1e90202) (w 0x3a409e8f8d089e 0x2adc0de83a9003e 0x7d4189830f13b6 0x340f48101139a))))))))) (q (q (q (q (q (q (w 0x1600080190036 0x6f4002844f0451 0x27340fa830f156e 0x4040f4801b13b6) (w 0x7ec0008019001a 0x137489f8aa0800b 0x1c744400d8f8a 0x1e33886ff028a)) (q (w 0x13545068d691631 0x1bfc00383c7085a 0x252c02b8016800f 0x141c38bb8802f) (w 0x5c76589508033 0x1c8400a40178012 0x3bc06192791f7a 0x277c056401b800a))) (q (q (w 0x7e00283592366 0x1f244a2801b127a 0x1d3c48b887f012a 0x1cf44a687270c76) (w 0x3b2c4a9858b1292 0x43a00dc003000a 0x10ac18b83d11c0a 0x166c2c681d707ce)) (q (w 0x17342ed8d6b0c1e 0x46844a7869f035e 0x11c28680f90a82 0x242c564801b0202) (w 0x25431d87270e9e 0x3b2c4a489530e7a 0x25442c5849f0f92 0x1400b8009129a)))) (q (q (q (w 0x2f8200bc9470006 0x540dc83d9001a 0x1408080ef029a 0x14100804c801b) (w 0x6e04c8008802b 0x62007c00f00d9 0x4dc26d4019832a 0x27e40b583c31ff6)) (q (w 0x23dc182887f10ce 0x11fc150809111fe 0x8600281df053e 0xfdc3b9800b04a9) (w 0x674638809f014e 0xbf457d842b0b52 0x48c010400b81de 0x6cc0d686391272))) (q (q (w 0xa7c39686712262 0x860028003129a 0x2e449e85371869 0x1a8c35280210016) (w 0x18e43388c050d3e 0x24fc4a685db03be 0xc002829f0032 0xe8c08883208017)) (q (w 0x1da480287b70b52 0x99c6e840218f7e 0x3014075866f11ba 0x6ac05c80210d3e) (w 0x176c49f800b12aa 0x1d44a781df0032 0x2c44a689530c72 0x252c4a4829f0da2))))) (q (q (q (q (w 0x3c4a28003000a 0x2e00480170036 0x18e431980751381 0x3e001800519de) (w 0x1aca00cc0590025 0x254a010d13d04e2 0xd641e040238336 0x7449e837d0a6e)) (q (w 0x254c0e78015001a 0x8c4aa894d1296 0xc0028029053e 0x5c00580090036) (w 0x3bb45bb400b928e 0xc43b4811b0882 0xc3e1854f1ed2 0xf1c23b805a801b))) (q (q (w 0x251433886ff20aa 0x244c46588fb129a 0x344aa8fd1121a 0x181c233873b001e) (w 0x4002874d0da2 0x2efc0be40158006 0x82433880ef0aa2 0x255465982f5129a)) (q (w 0x119c004800d002a 0x1d3400b86d10c0e 0x3600180050016 0xc6c1de81ad04b1) (w 0x24fc008893d06b2 0xc740309093227a 0x23ec4a689450ce2 0x244c43f89f90026)))) (q (q (q (w 0x3ffc7e88917121a 0x32cc4aa829f001e 0xc00080050032 0x19c4010831c8023) (w 0x21fc47d80ab129a 0x245c4898045068e 0x4c39e8fd111d6 0x255465980110052)) (q (w 0x5c14f800f0032 0x3400585b302a2 0xc00280010012 0x3d471f80948003) (w 0x25543e18ad7193a 0x14ac003400d8006 0x30d456488cb0a3e 0x7c0c6887510ee))) (q (q (w 0x6d449e8509128a 0x1cb433880ef0f8e 0x344a68b0b12a6 0x42c589490012) (w 0x1400b86d10016 0x251c000823b0006 0x254a003c4c10003 0x2e00380090066)) (q (w 0x3fec10b906919f9 0x210c42f883711aa 0x44c40d681b30bee 0x301435286a30e66) (w 0x3c33885db03be 0x2472006c001000a 0x176c0069093217e 0x19c414f84a90e66)))))) (q (q (q (q (w 0x3392006c001000a 0x2a008c00518ce 0x4632009c0091d96 0x2fec4008e0102ea) (w 0x1c03a87bf19aa 0x1ef438d80e0802b 0x32c890837d0682 0x10aa00bc005001e)) (q (w 0x25c867856107aa 0x634091877300ee 0x191c53081db002e 0x24f405c8c34802f) (w 0x30140d4869f002e 0x25540a486712262 0x2f449f80fd002a 0xa7c2ed874903be))) (q (q (w 0x25444a78733001e 0x1426f8075129a 0x252c0018001000e 0x253c05e893e801f) (w 0x169c4a5800512a2 0x2c26f8075001e 0x3e4a280130012 0x1d5470587af02a5)) (q (w 0x19c40e38c35030e 0x25344a8894f0292 0xa4080807512aa 0x1c002819b039e) (w 0x4c007894b0006 0x1c1a007c0090016 0x27044b2882903be 0xc00080051326)))) (q (q (q (w 0x23d418e8950802b 0x143a481df005a 0x272c6468010800b 0x4400281268023) (w 0x5b43dd869f002a 0x1d6c2798db701da 0x115c495818d0e32 0x2554204844b18b2)) (q (w 0x1d3403a801300de 0x39040e785930f8e 0x240078ee90c52 0xe00180070016) (w 0x2342002c00d12a1 0x1e4a580010006 0xba006c0031291 0xc058800d000a))) (q (w 0x253c0008013019a 0x3902000c00b00ea 0x1c0058009024e 0x2) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h32 h44 h64 h76 h100 h122 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2753178 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3372,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z983 u81 81),Z1809,(R Z2591 u122 122)⟩,⟨⟨Z291,Z3620,Z291,Z291⟩,(R u85 Z1167 85),(R Z2032 u36 36),(R Z2777 u53 53)⟩,⟨⟨Z551,Z3833,Z551,Z551⟩,Z1368,(R u44 Z2235 44),(R u57 Z2918 57)⟩,⟨⟨Z771,Z4027,Z771,Z771⟩,(R u32 Z1556 32),Z2400,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3460,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1020,(R u37 Z1879 37),(R Z2642 u123 123)⟩,⟨⟨Z377,Z3708,Z377,Z377⟩,Z1201,(R u100 Z2055 100),Z2811⟩,⟨⟨Z651,Z3875,Z651,Z651⟩,(R (R Z1441 u76 76) u96 96),Z2330,(R u121 Z2944 121)⟩,⟨⟨Z812,Z4115,Z812,Z812⟩,Z1592,Z2424,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3519,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1077 21),(R u101 Z1934 101),(R Z2672 u36 36)⟩,⟨⟨(R u65 Z443 65),Z3762,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1242 57),Z2117,Z2849⟩,⟨⟨Z700,(R (R Z3922 u12 12) u76 76),Z700,Z700⟩,Z1500,Z2356,(R u57 Z3010 57)⟩,⟨⟨Z922,Z4141,Z922,Z922⟩,(R (R u32 Z1630 32) u64 64),Z2450,Z3292⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3575,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1128,(R u101 Z1985 101),Z2688⟩,⟨⟨Z504,Z3797,Z504,Z504⟩,(R Z1314 u28 28),(R u44 Z2175 44),(R Z2884 u64 64)⟩,⟨⟨Z740,Z3951,Z740,Z740⟩,Z1520,Z2377,(R u57 Z3112 57)⟩,⟨Z946,Z1757,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3399,(R u65 Z19 65),(R u65 Z19 65)⟩,Z990,(R u100 Z1845 100),Z2601⟩,⟨⟨(R Z323 u5 5),Z3641,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1180,(R u100 Z2043 100),Z2792⟩,⟨⟨Z557,Z3854,Z557,Z557⟩,Z1373,(R u37 Z2278 37),(R u57 Z2922 57)⟩,⟨⟨Z775,Z4042,Z775,Z775⟩,(R u32 Z1560 32),Z2406,Z3200⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3491,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1037,(R u101 Z1895 101),Z2647⟩,⟨⟨Z400,Z3725,Z400,Z400⟩,Z1215,(R u57 Z2067 57),Z2815⟩,⟨⟨Z671,Z3879,Z671,Z671⟩,Z1447,Z2336,(R u57 Z2949 57)⟩,⟨⟨Z883,Z4121,Z883,Z883⟩,Z1598,Z2428,Z3241⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3525,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1081 21),(R u101 Z1939 101),(R u100 Z2676 100)⟩,⟨⟨Z459,Z3775,Z459,Z459⟩,(R u121 Z1265 121),(R u44 Z2128 44),(R Z2853 u117 117)⟩,⟨⟨Z710,(R (R Z3930 u12 12) u76 76),Z710,Z710⟩,Z1506,Z2362,(R u57 Z3014 57)⟩,⟨⟨Z926,Z4147,Z926,Z926⟩,Z1729,Z2475,Z3298⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3591,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1140 21),(R u101 Z1995 101),(R u100 Z2692 100)⟩,⟨⟨(R Z508 u76 76),Z3817,(R Z508 u76 76),(R Z508 u76 76)⟩,Z1331,Z2188,Z2893⟩,⟨⟨Z749,Z3957,Z749,Z749⟩,Z1536,Z2383,(R u121 Z3132 121)⟩,⟨(R Z959 u17 17),Z1782,Z2560,Z3325⟩⟩⟩,⟨⟨⟨⟨Z35,Z3427,Z35,Z35⟩,(R Z1011 u28 28),(R u100 Z1857 100),Z2616⟩,⟨⟨Z335,Z3651,Z335,Z335⟩,Z1189,Z2047,Z2796⟩,⟨⟨Z618,Z3861,Z618,Z618⟩,(R Z1390 u123 123),(R u101 Z2310 101),(R u57 Z2927 57)⟩,⟨⟨(R u32 Z780 32),Z4056,(R u32 Z780 32),(R u32 Z780 32)⟩,Z1565,Z2413,(R Z3207 u122 122)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3501,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1041,(R u37 Z1907 37),Z2652⟩,⟨⟨Z404,Z3735,Z404,Z404⟩,Z1224,(R u57 Z2083 57),(R Z2829 u53 53)⟩,⟨⟨Z683,Z3883,Z683,Z683⟩,(R u85 Z1475 85),Z2342,(R u57 Z2953 57)⟩,⟨⟨Z898,Z4125,Z898,Z898⟩,(R Z1603 u96 96),Z2434,Z3252⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3563,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1104 85),Z1958,Z2680⟩,⟨⟨Z478,Z3783,Z478,Z478⟩,(R u121 Z1277 121),Z2135,Z2859⟩,⟨⟨Z721,(R (R Z3936 u12 12) u76 76),Z721,Z721⟩,(R u32 Z1512 32),Z2368,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z930 u81 81),Z4153,(R Z930 u81 81),(R Z930 u81 81)⟩,(R u100 Z1749 100),(R Z2484 u108 108),Z3307⟩⟩,⟨⟨⟨Z261,Z3610,Z261,Z261⟩,(R u21 Z1144 21),(R u101 Z1999 101),Z2764⟩,⟨⟨Z525,Z3823,Z525,Z525⟩,(R Z1339 u122 122),(R (R Z2217 u108 108) u123 123),Z2907⟩,⟨⟨Z760,Z3970,Z760,Z760⟩,Z1546,Z2389,(R u121 Z3144 121)⟩,⟨Z969,(R (R Z1788 u33 33) u36 36),Z2565,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3447,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1015 u28 28),(R (R u100 Z1868 100) u108 108),Z2630⟩,⟨⟨(R Z352 u69 69),Z3668,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1194,Z2051,(R Z2802 u117 117)⟩,⟨⟨(R Z643 u5 5),Z3866,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1422,(R u101 Z2320 101),(R u121 Z2940 121)⟩,⟨⟨(R u32 Z793 32),Z4062,(R u32 Z793 32),(R u32 Z793 32)⟩,Z1572,Z2417,Z3227⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3510,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1062 85),(R u37 Z1912 37),Z2660⟩,⟨⟨(R u65 Z434 65),Z3752,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1233 u96 96),(R u121 Z2102 121),Z2839⟩,⟨⟨Z690,(R (R Z3895 u12 12) u76 76),Z690,Z690⟩,(R u85 Z1488 85),Z2346,(R u57 Z3000 57)⟩,⟨⟨(R Z904 u17 17),Z4132,(R Z904 u17 17),(R Z904 u17 17)⟩,(R u32 Z1620 32),Z2439,(R Z3260 u123 123)⟩⟩,⟨⟨⟨Z139,Z3569,Z139,Z139⟩,(R u85 Z1108 85),(R u37 Z1969 37),Z2684⟩,⟨⟨Z492,Z3789,Z492,Z492⟩,(R Z1309 u28 28),(R (R Z2167 u108 108) u122 122),Z2875⟩,⟨⟨Z728,Z3940,Z728,Z728⟩,(R u32 Z1516 32),Z2372,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z941,Z4165,Z941,Z941⟩,(R u100 Z1753 100),Z2488,(R Z3315 u96 96)⟩⟩,⟨⟨⟨Z285,Z3616,Z285,Z285⟩,(R u85 Z1157 85),Z2019,Z2768⟩,⟨⟨Z531,Z3828,Z531,Z531⟩,(R Z1363 u28 28),(R Z2222 u123 123),Z2911⟩,⟨⟨Z767,Z4018,Z767,Z767⟩,(R Z1550 u96 96),Z2394,Z3178⟩,⟨Z979,(R u100 Z1799 100),Z2580,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3385,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z985 u81 81),Z1810,(R Z2592 u122 122)⟩,⟨⟨Z292,Z3632,Z292,Z292⟩,(R u85 Z1168 85),(R Z2033 u36 36),(R Z2778 u53 53)⟩,⟨⟨Z554,Z3835,Z554,Z554⟩,Z1369,(R u44 (R (R Z2247 u12 12) u36 36) 44),(R u57 Z2919 57)⟩,⟨⟨Z772,Z4030,Z772,Z772⟩,(R u32 Z1557 32),Z2401,(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3467,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1023,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2644 u123 123)⟩,⟨⟨Z385,Z3713,Z385,Z385⟩,(R u32 Z1202 32),(R u100 Z2056 100),Z2812⟩,⟨⟨Z654,Z3876,Z654,Z654⟩,(R (R Z1443 u76 76) u96 96),Z2332,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z818,Z4116,Z818,Z818⟩,Z1595,Z2425,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3521,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1078 21),(R u101 Z1936 101),(R Z2673 u36 36)⟩,⟨⟨(R u65 Z447 65),Z3763,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 Z1245 57),(R u44 Z2118 44),Z2850⟩,⟨⟨Z706,(R (R Z3923 u12 12) u76 76),Z706,Z706⟩,(R u32 Z1501 32),Z2358,(R u57 Z3011 57)⟩,⟨⟨Z923,Z4144,Z923,Z923⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u44 Z2453 44),Z3293⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3577,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1130 21),(R u101 Z1986 101),(R u100 Z2689 100)⟩,⟨⟨Z505,Z3799,Z505,Z505⟩,Z1325,(R u44 Z2177 44),(R Z2885 u64 64)⟩,⟨⟨Z746,Z3952,Z746,Z746⟩,Z1525,Z2379,(R u57 Z3117 57)⟩,⟨Z954,Z1758,Z2541,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,(R u65 Z21 65),(R u65 Z21 65)⟩,Z993,(R u100 Z1848 100),Z2610⟩,⟨⟨(R Z326 u5 5),Z3644,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1182,(R u100 Z2044 100),Z2793⟩,⟨⟨Z558,Z3858,Z558,Z558⟩,Z1375,Z2299,(R u57 Z2923 57)⟩,⟨⟨Z776,Z4046,Z776,Z776⟩,(R u32 Z1561 32),Z2409,Z3204⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3493,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1038,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2648⟩,⟨⟨Z401,Z3726,Z401,Z401⟩,Z1218,(R u57 Z2070 57),Z2823⟩,⟨⟨Z672,Z3880,Z672,Z672⟩,(R u21 Z1449 21),Z2339,(R u57 Z2950 57)⟩,⟨⟨Z894,Z4122,Z894,Z894⟩,Z1599,Z2429,Z3245⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3540,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1083 21),(R u101 Z1940 101),Z2677⟩,⟨⟨Z465,Z3776,Z465,Z465⟩,(R u121 Z1268 121),(R u44 Z2130 44),(R Z2855 u117 117)⟩,⟨⟨Z718,(R (R Z3931 u12 12) u76 76),Z718,Z718⟩,Z1507,Z2365,(R u57 Z3015 57)⟩,⟨⟨Z927,Z4150,Z927,Z927⟩,Z1732,Z2477,Z3301⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3596,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1141 21),(R u101 Z1996 101),(R u100 Z2693 100)⟩,⟨⟨(R Z511 u76 76),Z3818,(R Z511 u76 76),(R Z511 u76 76)⟩,(R Z1336 u122 122),Z2196,Z2896⟩,⟨⟨Z751,Z3959,Z751,Z751⟩,Z1543,Z2385,(R u121 Z3137 121)⟩,⟨(R Z962 u17 17),Z1783,Z2562,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3428,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1012,(R (R u100 Z1865 100) u108 108),Z2618⟩,⟨⟨Z336,Z3661,Z336,Z336⟩,(R u32 Z1190 32),(R u100 Z2048 100),Z2797⟩,⟨⟨Z621,Z3862,Z621,Z621⟩,(R Z1391 u123 123),(R u101 Z2311 101),(R u57 Z2928 57)⟩,⟨⟨(R u32 Z785 32),Z4057,(R u32 Z785 32),(R u32 Z785 32)⟩,Z1566,Z2414,(R Z3209 u122 122)⟩⟩,⟨⟨⟨Z87,Z3505,Z87,Z87⟩,(R u21 Z1044 21),(R u37 Z1908 37),Z2654⟩,⟨⟨Z405,Z3742,Z405,Z405⟩,Z1227,(R u121 Z2093 121),(R Z2832 u53 53)⟩,⟨⟨Z684,Z3884,Z684,Z684⟩,(R u85 Z1481 85),Z2343,(R u57 Z2954 57)⟩,⟨⟨Z899,Z4126,Z899,Z899⟩,(R u32 Z1608 32),Z2435,Z3257⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3564,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1105 85),(R u37 Z1959 37),(R u100 Z2681 100)⟩,⟨⟨Z479,Z3784,Z479,Z479⟩,(R Z1282 u81 81),Z2142,Z2863⟩,⟨⟨Z722,(R (R Z3937 u12 12) u76 76),Z722,Z722⟩,(R u32 Z1513 32),Z2369,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z932 u81 81),Z4162,(R Z932 u81 81),(R Z932 u81 81)⟩,(R u100 Z1750 100),Z2485,(R Z3312 u96 96)⟩⟩,⟨⟨⟨Z262,Z3613,Z262,Z262⟩,(R u21 Z1145 21),(R u101 Z2000 101),Z2765⟩,⟨⟨Z528,Z3825,Z528,Z528⟩,(R Z1340 u122 122),(R (R Z2219 u108 108) u123 123),Z2908⟩,⟨⟨Z761,Z3972,Z761,Z761⟩,(R Z1547 u96 96),Z2390,(R u121 Z3150 121)⟩,⟨Z970,(R u100 Z1796 100),Z2566,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3449,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1016,(R (R u100 Z1869 100) u108 108),Z2636⟩,⟨⟨Z353,Z3670,Z353,Z353⟩,(R u32 Z1197 32),Z2052,(R Z2803 u117 117)⟩,⟨⟨Z645,Z3868,Z645,Z645⟩,Z1424,(R u101 Z2322 101),(R u121 Z2941 121)⟩,⟨⟨(R u32 Z797 32),Z4063,(R u32 Z797 32),(R u32 Z797 32)⟩,Z1573,Z2418,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3512,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1066 85),(R u37 Z1913 37),Z2662⟩,⟨⟨(R u65 Z437 65),Z3756,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1234 u96 96),(R u121 Z2106 121),Z2840⟩,⟨⟨Z694,Z3914,Z694,Z694⟩,(R u85 Z1490 85),Z2348,(R u57 Z3001 57)⟩,⟨⟨(R Z906 u17 17),Z4133,(R Z906 u17 17),(R Z906 u17 17)⟩,(R u32 (R Z1627 u28 28) 32),(R u44 Z2442 44),(R Z3262 u123 123)⟩⟩,⟨⟨⟨Z141,Z3570,Z141,Z141⟩,(R u85 Z1109 85),(R u37 Z1970 37),(R u100 Z2685 100)⟩,⟨⟨Z495,Z3791,Z495,Z495⟩,(R Z1310 u28 28),(R Z2168 u122 122),(R Z2880 u64 64)⟩,⟨⟨Z730,Z3944,Z730,Z730⟩,Z1517,Z2373,Z3105⟩,⟨⟨Z943,Z4166,Z943,Z943⟩,(R u100 Z1754 100),(R u57 Z2490 57),(R Z3316 u96 96)⟩⟩,⟨⟨⟨Z287,Z3617,Z287,Z287⟩,(R u85 Z1158 85),Z2025,Z2770⟩,⟨⟨Z532,Z3829,Z532,Z532⟩,(R Z1364 u28 28),(R u44 Z2224 44),(R u57 Z2914 57)⟩,⟨⟨Z768,Z4024,Z768,Z768⟩,(R Z1552 u96 96),Z2395,(R Z3179 u64 64)⟩,⟨Z980,(R u100 Z1800 100),Z2583,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3388,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z988 u81 81),Z1811,(R Z2593 u122 122)⟩,⟨⟨Z293,Z3635,Z293,Z293⟩,(R u85 Z1170 85),(R Z2034 u36 36),Z2790⟩,⟨⟨Z555,Z3837,Z555,Z555⟩,Z1370,(R u44 (R (R Z2248 u12 12) u36 36) 44),(R u57 Z2920 57)⟩,⟨⟨Z773,Z4031,Z773,Z773⟩,(R u32 Z1558 32),Z2402,Z3194⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3488,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1029,(R u101 Z1889 101),(R Z2645 u123 123)⟩,⟨⟨Z395,Z3716,Z395,Z395⟩,Z1205,Z2057,Z2813⟩,⟨⟨(R Z665 u69 69),Z3877,(R Z665 u69 69),(R Z665 u69 69)⟩,(R (R Z1445 u76 76) u96 96),Z2333,(R u57 Z2947 57)⟩,⟨⟨(R (R Z824 u76 76) u96 96),Z4117,(R (R Z824 u76 76) u96 96),(R (R Z824 u76 76) u96 96)⟩,Z1596,Z2426,Z3239⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3522,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1079 21),(R u101 Z1937 101),Z2674⟩,⟨⟨(R u65 Z450 65),Z3764,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1248 57),(R u44 Z2121 44),Z2851⟩,⟨⟨Z707,(R (R Z3924 u12 12) u76 76),Z707,Z707⟩,(R u32 Z1503 32),Z2359,(R u57 Z3012 57)⟩,⟨⟨Z924,Z4145,Z924,Z924⟩,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z2459 u64 64),Z3295⟩⟩,⟨⟨⟨Z179,Z3578,Z179,Z179⟩,(R u21 Z1131 21),(R u101 Z1987 101),(R u100 Z2690 100)⟩,⟨⟨(R Z506 u76 76),Z3810,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1326,(R u44 Z2179 44),Z2886⟩,⟨⟨Z747,Z3953,Z747,Z747⟩,Z1532,Z2380,(R u57 Z3118 57)⟩,⟨Z956,(R Z1763 u97 97),Z2554,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3418,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1008,(R u100 Z1851 100),Z2613⟩,⟨⟨Z331,Z3645,Z331,Z331⟩,(R u32 Z1187 32),Z2045,Z2794⟩,⟨⟨(R Z559 u76 76),Z3859,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1384,(R u101 Z2304 101),(R u57 Z2924 57)⟩,⟨⟨Z777,Z4054,Z777,Z777⟩,(R u32 Z1562 32),Z2411,(R Z3205 u122 122)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1039,Z1905,Z2649⟩,⟨⟨Z402,Z3727,Z402,Z402⟩,Z1220,(R u57 Z2074 57),Z2824⟩,⟨⟨Z675,Z3881,Z675,Z675⟩,(R u21 Z1461 21),Z2340,(R u57 Z2951 57)⟩,⟨⟨Z896,Z4123,Z896,Z896⟩,(R Z1600 u96 96),Z2430,Z3246⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3546,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1085 21),(R u101 Z1941 101),Z2678⟩,⟨⟨Z469,Z3778,Z469,Z469⟩,(R u121 Z1271 121),(R u44 Z2132 44),(R Z2856 u117 117)⟩,⟨⟨Z719,(R (R Z3932 u12 12) u76 76),Z719,Z719⟩,Z1510,Z2366,Z3052⟩,⟨⟨Z928,Z4151,Z928,Z928⟩,(R (R Z1734 u33 33) u36 36),(R Z2482 u108 108),Z3302⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3602,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u21 Z1142 21),(R u101 Z1997 101),Z2695⟩,⟨⟨Z512,Z3820,Z512,Z512⟩,(R Z1337 u122 122),Z2211,Z2899⟩,⟨⟨Z756,Z3960,Z756,Z756⟩,Z1544,Z2387,(R u121 Z3138 121)⟩,⟨Z967,Z1785,Z2563,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3441,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1013 u28 28),(R (R u100 Z1866 100) u108 108),Z2619⟩,⟨⟨Z343,Z3663,Z343,Z343⟩,(R u32 Z1191 32),(R u100 Z2049 100),Z2798⟩,⟨⟨Z622,Z3863,Z622,Z622⟩,(R Z1392 u123 123),(R u101 Z2316 101),(R u57 Z2929 57)⟩,⟨⟨(R u32 Z787 32),Z4058,(R u32 Z787 32),(R u32 Z787 32)⟩,Z1569,Z2415,(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z88,Z3508,Z88,Z88⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1910 37),Z2656⟩,⟨⟨(R u1 Z408 1),Z3747,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1229 u96 96),(R u121 Z2096 121),Z2837⟩,⟨⟨Z687,Z3885,Z687,Z687⟩,(R u85 Z1482 85),Z2344,(R u57 Z2955 57)⟩,⟨⟨Z901,Z4129,Z901,Z901⟩,(R u32 Z1609 32),(R u44 Z2436 44),(R Z3258 u123 123)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3566,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1106 85),(R u37 Z1960 37),Z2682⟩,⟨⟨(R Z481 u12 12),Z3786,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1288,(R (R Z2164 u108 108) u122 122),Z2866⟩,⟨⟨Z723,(R (R Z3938 u12 12) u76 76),Z723,Z723⟩,(R u32 Z1514 32),Z2370,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z934 u81 81),Z4163,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u100 Z1751 100),(R Z2486 u108 108),(R Z3313 u96 96)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3614,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1154,Z2009,Z2766⟩,⟨⟨Z529,Z3826,Z529,Z529⟩,Z1341,(R (R Z2220 u108 108) u123 123),Z2909⟩,⟨⟨Z762,Z3974,Z762,Z762⟩,(R Z1548 u96 96),Z2391,(R Z3155 u117 117)⟩,⟨Z971,(R u100 Z1797 100),Z2567,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3456,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1017,(R (R u100 Z1870 100) u108 108),Z2639⟩,⟨⟨Z369,Z3690,Z369,Z369⟩,(R u32 Z1199 32),Z2053,(R Z2804 u117 117)⟩,⟨⟨Z647,Z3873,Z647,Z647⟩,Z1429,Z2325,(R u121 Z2942 121)⟩,⟨⟨Z805,Z4064,Z805,Z805⟩,Z1579,Z2420,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3515,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1932 101),Z2665⟩,⟨⟨(R u65 Z440 65),Z3758,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1235,(R u121 Z2109 121),Z2841⟩,⟨⟨Z695,(R (R Z3918 u12 12) u76 76),Z695,Z695⟩,(R u85 Z1493 85),Z2349,(R u57 Z3002 57)⟩,⟨⟨Z920,Z4134,Z920,Z920⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u44 Z2446 44),(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3572,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u85 Z1111 85),(R u37 Z1972 37),Z2686⟩,⟨⟨Z502,Z3792,Z502,Z502⟩,(R Z1311 u28 28),(R (R Z2169 u108 108) u122 122),(R Z2881 u64 64)⟩,⟨⟨Z731,Z3945,Z731,Z731⟩,Z1518,Z2374,(R u57 Z3106 57)⟩,⟨⟨Z944,Z4167,Z944,Z944⟩,Z1755,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3317⟩⟩,⟨⟨⟨Z288,Z3618,Z288,Z288⟩,(R u85 Z1159 85),Z2026,Z2771⟩,⟨⟨(R Z534 u12 12),Z3830,(R Z534 u12 12),(R Z534 u12 12)⟩,(R Z1365 u28 28),(R u44 Z2226 44),(R u57 Z2915 57)⟩,⟨⟨Z769,Z4025,Z769,Z769⟩,Z1553,Z2398,(R Z3180 u64 64)⟩,⟨Z981,(R u100 Z1801 100),(R Z2588 u122 122),Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3395,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z989,(R Z1817 u97 97),Z2594⟩,⟨⟨(R Z298 u69 69),Z3639,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1171 85),(R u100 Z2042 100),Z2791⟩,⟨⟨Z556,Z3841,Z556,Z556⟩,Z1372,Z2276,(R u57 Z2921 57)⟩,⟨⟨Z774,Z4041,Z774,Z774⟩,(R u32 Z1559 32),Z2404,Z3198⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3489,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1036,(R u101 Z1891 101),(R Z2646 u123 123)⟩,⟨⟨Z399,Z3722,Z399,Z399⟩,Z1214,Z2064,Z2814⟩,⟨⟨(R Z670 u69 69),Z3878,(R Z670 u69 69),(R Z670 u69 69)⟩,(R (R Z1446 u76 76) u96 96),Z2335,(R u57 Z2948 57)⟩,⟨⟨(R (R Z828 u76 76) u96 96),Z4120,(R (R Z828 u76 76) u96 96),(R (R Z828 u76 76) u96 96)⟩,Z1597,Z2427,Z3240⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3524,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1080 21),(R u101 Z1938 101),Z2675⟩,⟨⟨Z455,Z3769,Z455,Z455⟩,(R u57 Z1251 57),Z2126,Z2852⟩,⟨⟨Z709,(R (R Z3929 u12 12) u76 76),Z709,Z709⟩,(R u32 Z1504 32),Z2361,(R u57 Z3013 57)⟩,⟨⟨Z925,Z4146,Z925,Z925⟩,Z1712,Z2464,Z3296⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3579,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1133 21),(R u101 Z1988 101),Z2691⟩,⟨⟨(R Z507 u76 76),Z3816,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1328,Z2183,Z2887⟩,⟨⟨Z748,Z3954,Z748,Z748⟩,Z1533,Z2382,(R u57 Z3124 57)⟩,⟨(R Z957 u17 17),Z1765,Z2557,Z3323⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3424,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z1010 u28 28),(R u100 Z1854 100),Z2615⟩,⟨⟨Z334,Z3649,Z334,Z334⟩,Z1188,Z2046,Z2795⟩,⟨⟨(R Z560 u76 76),Z3860,(R Z560 u76 76),(R Z560 u76 76)⟩,(R Z1389 u123 123),(R u101 Z2307 101),(R u57 Z2925 57)⟩,⟨⟨Z779,Z4055,Z779,Z779⟩,(R u32 Z1563 32),Z2412,(R Z3206 u122 122)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3500,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1040,(R u37 Z1906 37),Z2651⟩,⟨⟨Z403,Z3729,Z403,Z403⟩,Z1221,(R u57 Z2080 57),Z2826⟩,⟨⟨Z678,Z3882,Z678,Z678⟩,Z1470,Z2341,(R u57 Z2952 57)⟩,⟨⟨Z897,Z4124,Z897,Z897⟩,(R Z1601 u96 96),Z2432,Z3247⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3551,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1103 85),Z1957,(R u100 Z2679 100)⟩,⟨⟨Z476,Z3780,Z476,Z476⟩,(R u121 Z1274 121),(R u44 Z2133 44),(R Z2858 u117 117)⟩,⟨⟨Z720,(R (R Z3933 u12 12) u76 76),Z720,Z720⟩,(R u32 Z1511 32),Z2367,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z929,Z4152,Z929,Z929⟩,(R (R Z1735 u33 33) u36 36),(R Z2483 u108 108),Z3304⟩⟩,⟨⟨⟨Z258,Z3608,Z258,Z258⟩,(R u21 Z1143 21),(R u101 Z1998 101),Z2753⟩,⟨⟨Z524,Z3821,Z524,Z524⟩,(R Z1338 u122 122),Z2214,Z2906⟩,⟨⟨Z757,Z3965,Z757,Z757⟩,Z1545,Z2388,(R u121 Z3143 121)⟩,⟨Z968,(R (R Z1787 u33 33) u36 36),Z2564,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3446,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1014 u28 28),(R u100 Z1867 100),Z2627⟩,⟨⟨(R Z349 u69 69),Z3665,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u32 Z1193 32),(R u100 Z2050 100),Z2799⟩,⟨⟨(R Z639 u5 5),Z3864,(R Z639 u5 5),(R Z639 u5 5)⟩,(R Z1393 u123 123),(R u101 Z2317 101),(R u121 Z2939 121)⟩,⟨⟨(R u32 Z791 32),Z4061,(R u32 Z791 32),(R u32 Z791 32)⟩,Z1571,Z2416,Z3211⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3509,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1060 85),(R u37 Z1911 37),Z2658⟩,⟨⟨(R u1 Z411 1),Z3749,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1230 u96 96),(R u121 Z2100 121),Z2838⟩,⟨⟨Z689,Z3886,Z689,Z689⟩,(R u85 Z1487 85),Z2345,(R u57 Z2956 57)⟩,⟨⟨Z903,Z4130,Z903,Z903⟩,(R u32 Z1614 32),Z2437,(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3568,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1107 85),(R u37 Z1961 37),(R u100 Z2683 100)⟩,⟨⟨Z491,Z3787,Z491,Z491⟩,Z1296,(R (R Z2166 u108 108) u122 122),Z2872⟩,⟨⟨Z724,(R (R Z3939 u12 12) u76 76),Z724,Z724⟩,(R u32 Z1515 32),Z2371,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z936,Z4164,Z936,Z936⟩,(R u100 Z1752 100),(R Z2487 u108 108),(R Z3314 u96 96)⟩⟩,⟨⟨⟨Z284,Z3615,Z284,Z284⟩,(R u85 Z1156 85),Z2011,Z2767⟩,⟨⟨Z530,Z3827,Z530,Z530⟩,(R Z1362 u28 28),(R (R Z2221 u108 108) u123 123),Z2910⟩,⟨⟨Z763,Z3979,Z763,Z763⟩,(R Z1549 u96 96),Z2392,Z3158⟩,⟨Z972,(R u100 Z1798 100),Z2579,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3458,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1018,(R u37 Z1873 37),(R Z2641 u123 123)⟩,⟨⟨Z374,Z3696,Z374,Z374⟩,(R u32 Z1200 32),(R u100 Z2054 100),Z2806⟩,⟨⟨Z648,Z3874,Z648,Z648⟩,Z1435,Z2329,(R u121 Z2943 121)⟩,⟨⟨Z807,Z4114,Z807,Z807⟩,Z1591,Z2421,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3517,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1076,(R u101 Z1933 101),(R Z2668 u36 36)⟩,⟨⟨(R u65 Z441 65),Z3759,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1239 57),(R Z2112 u97 97),Z2842⟩,⟨⟨Z697,(R (R Z3919 u12 12) u76 76),Z697,Z697⟩,Z1496,Z2351,(R u57 Z3003 57)⟩,⟨⟨Z921,Z4140,Z921,Z921⟩,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u44 Z2448 44),Z3291⟩⟩,⟨⟨⟨Z173,Z3574,Z173,Z173⟩,(R u85 Z1112 85),(R u37 Z1974 37),(R u100 Z2687 100)⟩,⟨⟨Z503,Z3793,Z503,Z503⟩,(R Z1312 u28 28),Z2170,(R Z2883 u64 64)⟩,⟨⟨Z734,Z3950,Z734,Z734⟩,Z1519,Z2375,(R u57 Z3111 57)⟩,⟨Z945,Z1756,(R u121 Z2516 121),Z3318⟩⟩,⟨⟨⟨Z290,Z3619,Z290,Z290⟩,(R u85 Z1166 85),Z2031,(R Z2776 u53 53)⟩,⟨⟨Z550,Z3832,Z550,Z550⟩,(R Z1366 u28 28),(R u44 Z2229 44),(R u57 Z2916 57)⟩,⟨⟨Z770,Z4026,Z770,Z770⟩,(R u32 Z1554 32),Z2399,(R Z3181 u64 64)⟩,⟨Z982,Z1808,(R Z2589 u122 122),Z3353⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
