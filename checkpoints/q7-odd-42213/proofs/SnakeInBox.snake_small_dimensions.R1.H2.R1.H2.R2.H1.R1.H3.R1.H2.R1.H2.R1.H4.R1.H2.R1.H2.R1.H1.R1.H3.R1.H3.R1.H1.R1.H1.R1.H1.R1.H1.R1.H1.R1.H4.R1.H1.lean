import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3490079) (lf 286725) (lf 286725)) (node (lf 56628540153895) (lf 15435874371) (lf 56628540153895) (lf 56628540153895)) (lf 47834057990151) (lf 9076870068535266394278)) (node (node (lf 1187977) (lf 3359067) (lf 1187977) (lf 1187977)) (node (lf 11611185293) (lf 16913465468) (lf 11611185293) (lf 11611185293)) (lf 14966972615) (lf 62129856897071)) (node (node (lf 10537312389) (lf 98965710602256) (lf 10537312389) (lf 10537312389)) (lf 103915996995733) (lf 118211661586583) (lf 16712114405)) (node (node (lf 121506572181645) (lf 15302156388) (lf 121506572181645) (lf 121506572181645)) (lf 139100905971885) (lf 140202833862863) (lf 14093884496544365527102))) (node (node (node (lf 4630618117) (lf 3440941) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 126458065109076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 15638077639) (lf 16712016103)) (node (node (lf 918828892453707908) (lf 3539301) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040468655) (lf 14027448465) (lf 8855513644349823500462)) (node (node (lf 47832447049751) (lf 92369446043676) (lf 47832447049751) (lf 47832447049751)) (lf 100617327796375) (lf 14698569883) (lf 16577781975)) (node (node (lf 122606218076311) (lf 11274838056) (lf 122606218076311) (lf 122606218076311)) (lf 12819292335) (lf 53332690051153) (lf 17249067257))) (node (node (node (lf 1105927) (lf 3440955) (lf 1105927) (lf 1105927)) (node (lf 97318121824421) (lf 125359358771296) (lf 97318121824421) (lf 97318121824421)) (lf 1794255) (lf 909419)) (node (node (lf 114908697059465) (lf 3482023) (lf 114908697059465) (lf 114908697059465)) (lf 11215841098488869093392) (lf 5704933395) (lf 141303419347121)) (node (node (lf 118209782145159) (lf 10940039198) (lf 118209782145159) (lf 118209782145159)) (lf 12819341499) (lf 121510733455517) (lf 8523833403)) (node (node (lf 811043) (lf 116560312827956) (lf 811043) (lf 811043)) (lf 17248526513) (lf 1876069) (lf 3187075))) (node (node (node (lf 13355901063) (lf 3244363) (lf 13355901063) (lf 13355901063)) (node (lf 1532067) (lf 15772467302) (lf 1532067) (lf 1532067)) (lf 15906480325) (lf 110016824868412175078228012)) (node (node (lf 14161240211) (lf 3441021) (lf 14161240211) (lf 14161240211)) (lf 3691405331) (lf 117112149942421) (lf 2056437)) (node (node (lf 102814874558611) (lf 11274616867) (lf 102814874558611) (lf 102814874558611)) (lf 68723570745373) (lf 69825498701915) (lf 141304224653501)) (node (node (lf 125905692598437) (lf 125356540198966) (lf 125905692598437) (lf 125905692598437)) (lf 1613893) (lf 9003056068993060733092) (lf 3440913)))) (node (node (node (node (lf 1204357) (lf 3375401) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 1925315) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14430101703) (lf 9076870067985174806694)) (node (node (lf 15944059559941) (lf 3318163) (lf 15944059559941) (lf 15944059559941)) (lf 15906218125) (lf 14966972559) (lf 69826438291503)) (node (node (lf 14295408773) (lf 116557896908816) (lf 14295408773) (lf 14295408773)) (lf 846776247694688404) (lf 1108007568553951382) (lf 16980549845)) (node (node (lf 990895282651873428) (lf 1335403) (lf 990895282651873428) (lf 990895282651873428)) (lf 1564735) (lf 122610245099679) (lf 9445881521099734106334))) (node (node (node (lf 78582687194285503361908741) (lf 3391797) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 31339370061863) (lf 16644735060) (lf 31339370061863) (lf 31339370061863)) (lf 15638077577) (lf 16175145189)) (node (node (lf 87420906365063) (lf 3457383) (lf 87420906365063) (lf 87420906365063)) (lf 12819226767) (lf 16174948557) (lf 62129856946225)) (node (node (lf 12282159251) (lf 116558702215196) (lf 12282159251) (lf 12282159251)) (lf 855784546461073558) (lf 68725718605909) (lf 141303956283625)) (node (node (lf 999903581552459926) (lf 123156577386536) (lf 999903581552459926) (lf 999903581552459926)) (lf 17114325167) (lf 6510223393) (lf 141304224751857))) (node (node (node (lf 4764852231) (lf 3350935) (lf 4764852231) (lf 4764852231)) (node (lf 792726454291169416) (lf 131956428636256) (lf 792726454291169416) (lf 792726454291169416)) (lf 1053962173398220994) (lf 1958123)) (node (node (lf 936845489248256136) (lf 3391859) (lf 936845489248256136) (lf 936845489248256136)) (lf 11879686313) (lf 14698586323) (lf 8892402629997261095088)) (node (node (lf 10067542152) (lf 10603749406) (lf 10067542152) (lf 10067542152)) (lf 12819325083) (lf 123709890928797) (lf 16980598971)) (node (node (lf 1859747) (lf 126455917625396) (lf 1859747) (lf 1859747)) (lf 140750240579760) (lf 13134568226422340206660) (lf 3293443))) (node (node (node (lf 22541129293829) (lf 3375445) (lf 22541129293829) (lf 22541129293829)) (node (lf 3288703013) (lf 139653412798566) (lf 3288703013) (lf 3288703013)) (lf 15906480269) (lf 139104396091597)) (node (node (lf 46732801122323) (lf 3359103) (lf 46732801122323) (lf 46732801122323)) (lf 12550856883) (lf 1098999269653364884) (lf 2056439)) (node (node (lf 981871590655615122) (lf 12214255651) (lf 981871590655615122) (lf 981871590655615122)) (lf 12685107357) (lf 53332689936415) (lf 9445872513900345131196)) (node (node (lf 125906229502117) (lf 131953610063926) (lf 125906229502117) (lf 125906229502117)) (lf 11953940561512599404548) (lf 57731273482279) (lf 3473683)))) (node (node (node (node (lf 1335431) (lf 3506473) (lf 1335431) (lf 1335431)) (node (lf 127005875314855) (lf 2031811) (lf 127005875314855) (lf 127005875314855)) (lf 14430036103) (lf 62129454243881)) (node (node (lf 9887797121270329483268) (lf 3490145) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449485359) (lf 53331750412305) (lf 132507192058063)) (node (node (lf 117110136348821) (lf 15771762704) (lf 117110136348821) (lf 117110136348821)) (lf 1098981675319459988) (lf 1794139) (lf 16443416757)) (node (node (lf 52231030448159) (lf 2031651) (lf 52231030448159) (lf 52231030448159)) (lf 34638307647519) (lf 140202699514015) (lf 9445881518900173848766))) (node (node (node (lf 13221568645) (lf 3522869) (lf 13221568645) (lf 13221568645)) (node (lf 31338833158153) (lf 125358687682646) (lf 31338833158153) (lf 31338833158153)) (lf 127557309087880) (lf 15638241449)) (node (node (lf 113810124955783) (lf 3342701) (lf 113810124955783) (lf 113810124955783)) (lf 1450033) (lf 16175079633) (lf 13577312605488510795824)) (node (node (lf 14429708439) (lf 126454307012636) (lf 14429708439) (lf 14429708439)) (lf 1107989974220062870) (lf 68725987057693) (lf 136905708437736)) (node (node (lf 18144022470673) (lf 15771959336) (lf 18144022470673) (lf 18144022470673)) (lf 105015642808479) (lf 141302345474257) (lf 17249050865))) (node (node (node (lf 9597689991) (lf 3260741) (lf 9597689991) (lf 9597689991)) (node (lf 10994736881380318609442) (lf 126459138850916) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 7315529805) (lf 68727060930661)) (node (node (lf 82814444134824463330082835) (lf 3539315) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16174686377) (lf 14698569875) (lf 1007715)) (node (node (lf 1212552) (lf 123155906297886) (lf 1212552) (lf 1212552)) (lf 9224227824150620029082) (lf 139103053717709) (lf 2072701)) (node (node (lf 29139809902597) (lf 16644472884) (lf 29139809902597) (lf 29139809902597)) (lf 565315) (lf 13134568226422339960868) (lf 3416479))) (node (node (node (lf 11342520455) (lf 3490133) (lf 11342520455) (lf 11342520455)) (node (lf 7315365933) (lf 2031851) (lf 7315365933) (lf 7315365933)) (lf 6376005711) (lf 139104127590573)) (node (node (lf 46732801122309) (lf 3473791) (lf 46732801122309) (lf 46732801122309)) (lf 33538930286629) (lf 5839151175) (lf 2056419)) (node (node (lf 33537051025429) (lf 1597603) (lf 33537051025429) (lf 33537051025429)) (lf 139100906021021) (lf 69825364418591) (lf 9445872510601273245884)) (node (node (lf 8412526040113757855906) (lf 14227767363) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 15369674949) (lf 13208364209916567371814) (lf 3375389)))) (node (node (node (node (lf 873787397950718084) (lf 3244331) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875298439) (lf 17047249022) (lf 127005875298439) (lf 127005875298439)) (lf 127007486173319) (lf 15638257893)) (node (node (lf 112710479126669) (lf 3391845) (lf 112710479126669) (lf 112710479126669)) (lf 91277957943850287122137102) (lf 62128917192721) (lf 132507191861423)) (node (node (lf 30238650327059) (lf 139647641436176) (lf 30238650327059) (lf 30238650327059)) (lf 11437233557518980268054) (lf 16846135515) (lf 16712130743)) (node (node (lf 86441664234464075638292494) (lf 17046683683) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 11732696719070832476190) (lf 9371954918370892693662) (lf 141304359002337))) (node (node (node (lf 11074183301) (lf 3473719) (lf 11074183301) (lf 11074183301)) (node (lf 89464347790445215167578120) (lf 131955757547606) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1679555) (lf 16712016041)) (node (node (lf 927837191354310790) (lf 3375473) (lf 927837191354310790) (lf 927837191354310790)) (lf 26941055115281) (lf 8855446076609906966672) (lf 132507192074449)) (node (node (lf 118208171532435) (lf 16644276252) (lf 118208171532435) (lf 118208171532435)) (lf 171527639564328) (lf 123709890978005) (lf 8523849851)) (node (node (lf 1335331) (lf 139649252048936) (lf 1335331) (lf 1335331)) (lf 9371806279240076607646) (lf 140752589652176) (lf 17249018081))) (node (node (node (lf 10134610055) (lf 3227975) (lf 10134610055) (lf 10134610055)) (node (lf 1925293) (lf 16644866148) (lf 1925293) (lf 1925293)) (lf 14832771277) (lf 68727060930605)) (node (node (lf 14161191059) (lf 3219847) (lf 14161191059) (lf 14161191059)) (lf 3691421747) (lf 5704818709) (lf 811059)) (node (node (lf 50029859676187) (lf 131951999451166) (lf 50029859676187) (lf 50029859676187)) (lf 68723570860061) (lf 8265136760400524181660) (lf 1711436586065690684)) (node (node (lf 55528894275589) (lf 13087719478) (lf 55528894275589) (lf 55528894275589)) (lf 1614019) (lf 128108474179749) (lf 3383707))) (node (node (node (lf 9731907717) (lf 3424599) (lf 9731907717) (lf 9731907717)) (node (lf 12685025453) (lf 17047576702) (lf 12685025453) (lf 12685025453)) (lf 14027448519) (lf 9298226494919463764140)) (node (node (lf 14295408787) (lf 86871082516496) (lf 14295408787) (lf 14295408787)) (lf 11363446580124630417428) (lf 5839052823) (lf 1859763)) (node (node (lf 85837127663781805736280084) (lf 14362632278) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12684992669) (lf 123710025195679) (lf 1720444884832075870)) (node (node (lf 1368103) (lf 15033172035) (lf 1368103) (lf 1368103)) (lf 125908377182341) (lf 131407277777095) (lf 3359007))))) (node (node (node (node (node (lf 286739) (lf 3522847) (lf 286739) (lf 286739)) (node (lf 56627600613383) (lf 15436636262) (lf 56627600613383) (lf 56627600613383)) (lf 56630687883271) (lf 8781695141208057757862)) (node (node (lf 11342585993) (lf 3391835) (lf 11342585993) (lf 11342585993)) (node (lf 15906218149) (lf 17047683198) (lf 15906218149) (lf 15906218149)) (lf 16040714439) (lf 69826572574799)) (node (node (lf 12147990677) (lf 100065222246416) (lf 12147990677) (lf 12147990677)) (lf 103915996881045) (lf 122609976533143) (lf 16712114389)) (node (node (lf 121508719730837) (lf 15435874339) (lf 121508719730837) (lf 121508719730837)) (lf 139100905971869) (lf 123710025097375) (lf 141304358887647))) (node (node (node (lf 2483200005) (lf 3440943) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 14227955796) (lf 1384489) (lf 1384489)) (lf 15637995657) (lf 136904835915945)) (node (node (lf 17043571204103) (lf 3359079) (lf 17043571204103) (lf 17043571204103)) (lf 12819226791) (lf 132506252353743) (lf 9372026984762365821102)) (node (node (lf 47832446984199) (lf 98966515908636) (lf 47832446984199) (lf 47832446984199)) (lf 105015642742935) (lf 9224371956933029675162) (lf 16577781943)) (node (node (lf 122606218043535) (lf 13087604776) (lf 122606218043535) (lf 122606218043535)) (lf 12819292319) (lf 6510338129) (lf 141304358904033))) (node (node (node (lf 1543577607) (lf 3178813) (lf 1543577607) (lf 1543577607)) (node (lf 128104984289447) (lf 126458870415456) (lf 128104984289447) (lf 128104984289447)) (lf 1925327) (lf 876643)) (node (node (lf 792713258540826760) (lf 3506545) (lf 792713258540826760) (lf 792713258540826760)) (lf 11879702697) (lf 6107619411) (lf 132507057660081)) (node (node (lf 7896026205551422750854) (lf 92369580261406) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12685107379) (lf 139103053766813) (lf 8255135803)) (node (node (lf 1351843) (lf 117659824472116) (lf 1351843) (lf 1351843)) (lf 12752224432) (lf 59930162520133) (lf 3227907))) (node (node (node (lf 13356032135) (lf 3293515) (lf 13356032135) (lf 13356032135)) (node (lf 1925307) (lf 131956831289446) (lf 1925307) (lf 1925307)) (lf 13758931085) (lf 139104396091621)) (node (node (lf 7748434236364146507923) (lf 3473789) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282405043) (lf 121510330671253) (lf 2007267)) (node (node (lf 120407060603027) (lf 11275624488) (lf 120407060603027) (lf 120407060603027)) (lf 11658617006051033448476) (lf 69825498701911) (lf 141304224522429)) (node (node (lf 99517145063557) (lf 126456051843126) (lf 99517145063557) (lf 99517145063557)) (lf 55531042086981) (lf 9003074083391570215076) (lf 3522833)))) (node (node (node (node (lf 1335429) (lf 3408169) (lf 1335429) (lf 1335429)) (node (lf 100617059377319) (lf 16107044931) (lf 100617059377319) (lf 100617059377319)) (lf 15503843527) (lf 1908841)) (node (node (lf 24740957921293) (lf 3375457) (lf 24740957921293) (lf 24740957921293)) (lf 1433647) (lf 16040714383) (lf 110620845065368920025317422)) (node (node (lf 14295670933) (lf 117657408552976) (lf 14295670933) (lf 14295670933)) (lf 1098981675319574692) (lf 1108003719927611542) (lf 16980549813)) (node (node (lf 990895282651873420) (lf 1925283) (lf 990895282651873420) (lf 990895282651873420)) (lf 34638576148511) (lf 140202699579599) (lf 9445881521099734106302))) (node (node (node (lf 9463472261) (lf 3424565) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 138552693194836) (lf 26940786663433) (lf 26940786663433)) (lf 127557309087940) (lf 132506789388457)) (node (node (lf 96217938927759) (lf 3506535) (lf 96217938927759) (lf 96217938927759)) (lf 16040583343) (lf 14027432081) (lf 13577312605488510992464)) (node (node (lf 14429642899) (lf 117658213859356) (lf 14429642899) (lf 14429642899)) (lf 1107989974220161190) (lf 68725987057749) (lf 1153058410315284712)) (node (node (lf 999903581552459918) (lf 125355600674856) (lf 999903581552459918) (lf 999903581552459918)) (lf 17114325151) (lf 12986944728738600452128) (lf 141304224751841))) (node (node (node (lf 2617434119) (lf 3547567) (lf 2617434119) (lf 2617434119)) (node (lf 1044928033423917192) (lf 16644833376) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1679437) (lf 1925347)) (node (node (lf 936845489248239752) (lf 3424627) (lf 936845489248239752) (lf 936845489248239752)) (lf 11879686289) (lf 14295916691) (lf 9445818464107209818288)) (node (node (lf 1228948) (lf 13087522846) (lf 1228948) (lf 1228948)) (lf 16845889723) (lf 139103322218701) (lf 17114816731)) (node (node (lf 1351717) (lf 12080472116) (lf 1351717) (lf 1351717)) (lf 17181425840) (lf 13134568226422340206628) (lf 3326211))) (node (node (node (lf 1188959098322862084) (lf 3391829) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 4094042157) (lf 16107044971) (lf 4094042157) (lf 4094042157)) (lf 8707854109071898083468) (lf 139104396091565)) (node (node (lf 29139004465157) (lf 3383707) (lf 29139004465157) (lf 29139004465157)) (lf 12282388627) (lf 1098995421161226388) (lf 2023651)) (node (node (lf 981886983818403986) (lf 12215148598) (lf 981886983818403986) (lf 981886983818403986)) (lf 16980091067) (lf 69825498701855) (lf 9445872513900345000124)) (node (node (lf 125905692565637) (lf 16644489270) (lf 125905692565637) (lf 125905692565637)) (lf 14295867589) (lf 61029808365639) (lf 3490067)))) (node (node (node (node (lf 1597575) (lf 3522857) (lf 1597575) (lf 1597575)) (node (lf 127004935774343) (lf 16912449603) (lf 127004935774343) (lf 127004935774343)) (lf 15503777927) (lf 62129454227497)) (node (node (lf 86321394720901) (lf 3514795) (lf 86321394720901) (lf 86321394720901)) (lf 4228243495) (lf 62128917192781) (lf 132507192058031)) (node (node (lf 117110136283269) (lf 131951059927056) (lf 117110136283269) (lf 117110136283269)) (lf 1499191) (lf 104576584825608357357961242) (lf 17114800375)) (node (node (lf 17044242358287) (lf 2031779) (lf 17044242358287) (lf 17044242358287)) (lf 69823216672815) (lf 8265145767599913156766) (lf 9408965512754617893054))) (node (node (node (lf 10000375941) (lf 3359031) (lf 10000375941) (lf 10000375941)) (node (lf 57728186064937) (lf 126458199326806) (lf 57728186064937) (lf 57728186064937)) (lf 127557309071496) (lf 16712081641)) (node (node (lf 927828394321764486) (lf 3211631) (lf 927828394321764486) (lf 927828394321764486)) (lf 26941189333009) (lf 15101206673) (lf 13577312605488242360368)) (node (node (lf 12282159239) (lf 10469859356) (lf 12282159239) (lf 12282159239)) (lf 9076653868811560468630) (lf 68725718556749) (lf 140754200477928)) (node (node (lf 53328528793629) (lf 131952670539816) (lf 53328528793629) (lf 53328528793629)) (lf 140200551833775) (lf 123709958095056) (lf 17249050849))) (node (node (node (lf 10134560903) (lf 3293509) (lf 10134560903) (lf 10134560903)) (node (lf 1433773) (lf 15301697636) (lf 1433773) (lf 1433773)) (lf 5436448781) (lf 62129722662989)) (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (lf 16174686353) (lf 1744981) (lf 1007699)) (node (node (lf 1269787) (lf 125354929586206) (lf 1269787) (lf 1269787)) (lf 1548349) (lf 121510330736797) (lf 68727732019261)) (node (node (lf 55528894308389) (lf 138550545711156) (lf 55528894308389) (lf 55528894308389)) (lf 581699) (lf 125909316706469) (lf 3449251))) (node (node (node (lf 1122439) (lf 3539285) (lf 1122439) (lf 1122439)) (node (lf 7315234829) (lf 16912449643) (lf 7315234829) (lf 7315234829)) (lf 7449747535) (lf 139104127393965)) (node (node (lf 10182981046450943836164) (lf 3506559) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 33538930286613) (lf 5839151127) (lf 2056403)) (node (node (lf 33537051025421) (lf 14227767331) (lf 33537051025421) (lf 33537051025421)) (lf 12685058221) (lf 69825364353055) (lf 2089087)) (node (node (lf 8412490009117514285188) (lf 14228676692) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14295801989) (lf 108202919607636519910162470) (lf 3440925)))) (node (node (node (node (lf 1089541) (lf 3260715) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 117661971955796) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 127008023044231) (lf 136905372803303)) (node (node (lf 112711552868493) (lf 3424613) (lf 112711552868493) (lf 112711552868493)) (lf 11879702695) (lf 12396716465226540220432) (lf 140203773452495)) (node (node (lf 47832446984211) (lf 86871887822876) (lf 47832446984211) (lf 47832446984211)) (lf 11437260579666835849238) (lf 14832853147) (lf 17114783975)) (node (node (lf 86441664369572614550798358) (lf 17046986878) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12819325111) (lf 9371950412022486253726) (lf 17249067261))) (node (node (node (lf 13221666949) (lf 3506487) (lf 13221666949) (lf 13221666949)) (node (lf 89464347826474012186542088) (lf 16644751446) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1794253) (lf 9150666052579048063144)) (node (node (lf 1187857) (lf 3408241) (lf 1187857) (lf 1187857)) (lf 62125695672361) (lf 1728595) (lf 132507192074417)) (node (node (lf 118209782145171) (lf 138548935098396) (lf 118209782145171) (lf 118209782145171)) (lf 4228358203) (lf 139103322218715) (lf 8389615707)) (node (node (lf 303139) (lf 100067638165556) (lf 303139) (lf 303139)) (lf 12819341489) (lf 1859683) (lf 17248952545))) (node (node (node (lf 11208351879) (lf 3342663) (lf 11208351879) (lf 11208351879)) (node (lf 1433763) (lf 138553766936676) (lf 1433763) (lf 1433763)) (lf 15906513101) (lf 68726792429645)) (node (node (lf 10403111059) (lf 3375485) (lf 10403111059) (lf 10403111059)) (lf 3959857203) (lf 51132995510293) (lf 679987)) (node (node (lf 87421711769747) (lf 16644292638) (lf 87421711769747) (lf 87421711769747)) (lf 33538661785629) (lf 9298167940976811278492) (lf 1711436586065559612)) (node (node (lf 88255274378863047984037892) (lf 116560447045686) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1630403) (lf 9003074085041039229124) (lf 3178761))) (node (node (node (lf 11342520453) (lf 3473751) (lf 11342520453) (lf 11342520453)) (node (lf 11879686285) (lf 16644964464) (lf 11879686285) (lf 11879686285)) (lf 14966989007) (lf 1957999)) (node (node (lf 99516339626131) (lf 9663963152) (lf 99516339626131) (lf 99516339626131)) (lf 11363464594523139899412) (lf 52232641372183) (lf 1728691)) (node (node (lf 85837127663780156267462668) (lf 15033172003) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 16980091053) (lf 123710025162959) (lf 1720444884832075838)) (node (node (lf 30239724216359) (lf 15033983072) (lf 30239724216359) (lf 30239724216359)) (lf 8412670172895966150788) (lf 131407277777063) (lf 3408159))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178789) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540203047) (lf 1925187) (lf 56628540203047) (lf 56628540203047)) (lf 12027664488512300269574) (lf 9076843046387410583718)) (node (node (lf 1384585) (lf 3440987) (lf 1384585) (lf 1384585)) (node (lf 12684992653) (lf 139654889193596) (lf 12684992653) (lf 12684992653)) (lf 13893165199) (lf 69826572574767)) (node (node (lf 14295474325) (lf 9664225296) (lf 14295474325) (lf 14295474325)) (lf 134702859460773) (lf 1108007568553951430) (lf 16712114357)) (node (node (lf 846763051944411276) (lf 15436374118) (lf 846763051944411276) (lf 846763051944411276)) (lf 139100905906333) (lf 140202833862815) (lf 141304358887615))) (node (node (node (lf 4630683653) (lf 3178801) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663461) (lf 15772319828) (lf 26940786663461) (lf 26940786663461)) (lf 15638077637) (lf 15638257833)) (node (node (lf 25840603766799) (lf 3408231) (lf 25840603766799) (lf 25840603766799)) (lf 11745419407) (lf 123709085573265) (lf 9372022478413690945710)) (node (node (lf 10256777031044682629126) (lf 100066027552796) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 135802505322663) (lf 1810525) (lf 16577650871)) (node (node (lf 855771350710796430) (lf 116559507521576) (lf 855771350710796430) (lf 855771350710796430)) (lf 17114325175) (lf 6510321745) (lf 17249067249))) (node (node (node (lf 4764803079) (lf 3277117) (lf 4764803079) (lf 4764803079)) (node (lf 128104984289445) (lf 15033262176) (lf 128104984289445) (lf 128104984289445)) (lf 1794243) (lf 1007723)) (node (node (lf 936828446616682632) (lf 3539313) (lf 936828446616682632) (lf 936828446616682632)) (lf 11879702673) (lf 6107586579) (lf 132506789224625)) (node (node (lf 10134659209) (lf 98966650126366) (lf 10134659209) (lf 10134659209)) (lf 12685107355) (lf 123709890928845) (lf 17114833147)) (node (node (lf 1368227) (lf 123157382692916) (lf 1368227) (lf 1368227)) (lf 140750240579760) (lf 55531981545509) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 3342667) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053944579064430754) (lf 16644882534) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 15906611405) (lf 132507057823949)) (node (node (lf 1220629) (lf 3506557) (lf 1220629) (lf 1220629)) (lf 12550840499) (lf 1098999269653364932) (lf 2007251)) (node (node (lf 120407194820755) (lf 12080021539) (lf 120407194820755) (lf 120407194820755)) (lf 11658900734477227884572) (lf 53332690001951) (lf 139104127525053)) (node (node (lf 125906229469349) (lf 12214689846) (lf 125906229469349) (lf 125906229469349)) (lf 55531042021381) (lf 9003074085041038983332) (lf 3358995)))) (node (node (node (node (lf 1597573) (lf 3424553) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 16107724912) (lf 127005338443943) (lf 127005338443943)) (lf 13893165191) (lf 62129454243941)) (node (node (lf 42333143965709) (lf 3408225) (lf 42333143965709) (lf 42333143965709)) (lf 3288719399) (lf 1712209) (lf 110621361574202983892762670)) (node (node (lf 99516339626117) (lf 125353990062096) (lf 99516339626117) (lf 99516339626117)) (lf 1098981675319574676) (lf 1108007568553853078) (lf 16443547861)) (node (node (lf 990895282651824268) (lf 16107044899) (lf 990895282651824268) (lf 990895282651824268)) (lf 69823216705591) (lf 122609976598687) (lf 9445881521099733975230))) (node (node (node (lf 10000343173) (lf 3473717) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174537) (lf 139652204838996) (lf 31338833174537) (lf 31338833174537)) (lf 114362498449544) (lf 16712016101)) (node (node (lf 113810124972175) (lf 3539303) (lf 113810124972175) (lf 113810124972175)) (lf 16040452239) (lf 132506252353741) (lf 13577312605488510992432)) (node (node (lf 10671546503) (lf 123155772080156) (lf 10671546503) (lf 10671546503)) (lf 1107989974220161174) (lf 53332555767837) (lf 1153058410315284712)) (node (node (lf 999903581552427150) (lf 126455112319016) (lf 999903581552427150) (lf 999903581552427150)) (lf 140200551866551) (lf 141302345490653) (lf 17249050873))) (node (node (node (lf 4764917767) (lf 3178821) (lf 4764917767) (lf 4764917767)) (node (lf 1044931881915957384) (lf 138553498501216) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 5436448837) (lf 2056427)) (node (node (lf 1204243) (lf 3473779) (lf 1204243) (lf 1204243)) (lf 16174686381) (lf 14698602707) (lf 9445818464106941382832)) (node (node (lf 10067542152) (lf 116558836432926) (lf 10067542152) (lf 10067542152)) (lf 12550824091) (lf 123709890863261) (lf 17114816699)) (node (node (lf 29140078370853) (lf 15772057652) (lf 29140078370853) (lf 29140078370853)) (lf 17181409456) (lf 13134550210374361710628) (lf 3350935))) (node (node (node (lf 9731907719) (lf 3424597) (lf 9731907719) (lf 9731907719)) (node (lf 7315267629) (lf 16108052592) (lf 7315267629) (lf 7315267629)) (lf 1695823) (lf 132507057627309)) (node (node (lf 46731190509573) (lf 3408255) (lf 46731190509573) (lf 46731190509573)) (lf 12550824083) (lf 1098999269653250196) (lf 2023635)) (node (node (lf 981886983952621714) (lf 1597475) (lf 981886983952621714) (lf 981886983952621714)) (lf 103916399665309) (lf 69825364451415) (lf 9445872513899808129212)) (node (node (lf 125906229436549) (lf 138550679928886) (lf 125906229436549) (lf 125906229436549)) (lf 15369609413) (lf 56631493189671) (lf 3277077)))) (node (node (node (node (lf 1335443) (lf 3162411) (lf 1335443) (lf 1335443)) (node (lf 100617059360903) (lf 16913031292) (lf 100617059360903) (lf 100617059360903)) (lf 127008023109831) (lf 132506789404901)) (node (node (lf 112709673787525) (lf 3539297) (lf 112709673787525) (lf 112709673787525)) (lf 7449468967) (lf 53331750395921) (lf 140203907735759)) (node (node (lf 7822230220957683957892) (lf 16644177936) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11437260579666835947558) (lf 14967087323) (lf 16712130791)) (node (node (lf 34636696870935) (lf 16912449571) (lf 34636696870935) (lf 34636696870935)) (lf 69823216672799) (lf 9371954918371161194654) (lf 141304359002361))) (node (node (node (lf 11074117765) (lf 3408183) (lf 11074117765) (lf 11074117765)) (node (lf 89462576903014139050622984) (lf 14362173526) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 12175328519692063703106) (lf 136905372803241)) (node (node (lf 927837190414786694) (lf 3285391) (lf 927837190414786694) (lf 927837190414786694)) (lf 62125695688745) (lf 16174948497) (lf 13577312604388730732592)) (node (node (lf 14429642887) (lf 15771861020) (lf 14429642887) (lf 14429642887)) (lf 31339772813353) (lf 51132995575837) (lf 140754200461544)) (node (node (lf 53328528793617) (lf 16644374568) (lf 53328528793617) (lf 53328528793617)) (lf 140200551833759) (lf 140752589668572) (lf 141303956250849))) (node (node (node (lf 11208302727) (lf 3342661) (lf 11208302727) (lf 11208302727)) (node (lf 1417379) (lf 15772450916) (lf 1417379) (lf 1417379)) (lf 7315497029) (lf 62129722662957)) (node (node (lf 10403094675) (lf 3449251) (lf 10403094675) (lf 10403094675)) (lf 8855234388183685070992) (lf 6241820741) (lf 1007667)) (node (node (lf 17044376608787) (lf 126454441230366) (lf 17044376608787) (lf 17044376608787)) (lf 33539064504349) (lf 139103053717661) (lf 68726792364093)) (node (node (lf 55528088969221) (lf 139650057355316) (lf 55528088969221) (lf 55528088969221)) (lf 680003) (lf 130307766132933) (lf 3514795))) (node (node (node (lf 11342520455) (lf 3359063) (lf 11342520455) (lf 11342520455)) (node (lf 90673421238059478307602444) (lf 16913358972) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 6375989319) (lf 8855504637150434525356)) (node (node (lf 10537312403) (lf 3539327) (lf 10537312403) (lf 10537312403)) (lf 11363464596172608782372) (lf 6376054855) (lf 2056371)) (node (node (lf 51131384569883) (lf 14228414548) (lf 51131384569883) (lf 51131384569883)) (lf 12685058205) (lf 123710025195735) (lf 69827243663423)) (node (node (lf 8412526037914533249156) (lf 14362001475) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 15369543813) (lf 13208337187768711561254) (lf 3490077)))) (node (node (node (node (lf 1409359877) (lf 3309867) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707362447522) (lf 123159530176596) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 8486466157489704943750) (lf 16175145191)) (node (node (lf 95118293049477) (lf 3457381) (lf 95118293049477) (lf 95118293049477)) (lf 12819243183) (lf 15101206735) (lf 140203773452463)) (node (node (lf 30238650327047) (lf 10469269532) (lf 30238650327047) (lf 30238650327047)) (lf 11437260579116744491030) (lf 14967070931) (lf 17114783959)) (node (node (lf 86441664369572614550798350) (lf 98967321215016) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 12819325087) (lf 1843297) (lf 141304358969585))) (node (node (node (lf 13221798021) (lf 3522871) (lf 13221798021) (lf 13221798021)) (node (lf 89464347826477860678582280) (lf 138552827412566) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1925325) (lf 1925227)) (node (node (lf 82209907429036952849055752) (lf 3441009) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62125695672337) (lf 5839167571) (lf 132507191877809)) (node (node (lf 118208171532423) (lf 139648446742556) (lf 118208171532423) (lf 118208171532423)) (lf 8254906427) (lf 123709890977949) (lf 8389615675)) (node (node (lf 319523) (lf 12080144436) (lf 319523) (lf 319523)) (lf 17248542909) (lf 6913040483) (lf 9482770506747171700960))) (node (node (node (lf 13355835527) (lf 3162443) (lf 13355835527) (lf 13355835527)) (node (lf 1532079) (lf 139653278580836) (lf 1532079) (lf 1532079)) (lf 14027432077) (lf 68726792429613)) (node (node (lf 12013723795) (lf 3391869) (lf 12013723795) (lf 12013723795)) (lf 3557187603) (lf 12544200348022960848916) (lf 1666398938913718322)) (node (node (lf 102815008792731) (lf 138549069316126) (lf 102815008792731) (lf 102815008792731)) (lf 68723570810925) (lf 9298154428528259072156) (lf 14020088513050138345532)) (node (node (lf 99517413531813) (lf 117659958689846) (lf 99517413531813) (lf 99517413531813)) (lf 1728707) (lf 9003074085041039229092) (lf 3178765))) (node (node (node (lf 1122437) (lf 3490135) (lf 1122437) (lf 1122437)) (node (lf 15906250925) (lf 138554572243056) (lf 15906250925) (lf 15906250925)) (lf 16040730831) (lf 69826572574823)) (node (node (lf 117108525670547) (lf 10939924496) (lf 117108525670547) (lf 117108525670547)) (lf 11363464596172608667668) (lf 12617996332616565440534) (lf 9224480056518695862450)) (node (node (lf 85837127663781805736230924) (lf 15033720928) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 16980091037) (lf 140202833862871) (lf 1720444884831944766)) (node (node (lf 56628003282983) (lf 15301640259) (lf 56628003282983) (lf 56628003282983)) (lf 1630279) (lf 128108608413863) (lf 3440927))))) (node (node (node (node (node (lf 1106053) (lf 3227943) (lf 1106053) (lf 1106053)) (node (lf 56628540137479) (lf 1597547) (lf 56628540137479) (lf 56628540137479)) (lf 12027736546106338197510) (lf 9076870068535266164902)) (node (node (lf 1155085) (lf 3490139) (lf 1155085) (lf 1155085)) (lf 15906349229) (lf 16040845519) (lf 69826438291535)) (node (node (lf 12147925125) (lf 13087408144) (lf 12147925125) (lf 12147925125)) (lf 134702859460757) (lf 999917328870719638) (lf 16980549861)) (node (node (lf 990878240020267148) (lf 1925155) (lf 990878240020267148) (lf 990878240020267148)) (lf 9298010295745849426076) (lf 140202699612375) (lf 140203773386943))) (node (node (node (lf 4630814725) (lf 3375413) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174565) (lf 131955623329876) (lf 31338833174565) (lf 31338833174565)) (lf 15637979273) (lf 136905372803301)) (node (node (lf 43432789811215) (lf 3424615) (lf 43432789811215) (lf 43432789811215)) (lf 16040452263) (lf 15101206733) (lf 1974385)) (node (node (lf 10671546515) (lf 10469531676) (lf 10671546515) (lf 10671546515)) (lf 135802505322647) (lf 68725987057755) (lf 141303956300009)) (node (node (lf 999886538786652302) (lf 117659019165736) (lf 999886538786652302) (lf 999886538786652302)) (lf 12819226783) (lf 6510321697) (lf 17249067233))) (node (node (node (lf 1543626759) (lf 3277119) (lf 1543626759) (lf 1543626759)) (node (lf 128104984289417) (lf 15772418144) (lf 128104984289417) (lf 128104984289417)) (lf 1925339) (lf 1941739)) (node (node (lf 936845489248256140) (lf 3359091) (lf 936845489248256140) (lf 936845489248256140)) (lf 16174686383) (lf 14430150867) (lf 9445818464107210014896)) (node (node (lf 10067542152) (lf 100066161770526) (lf 10067542152) (lf 10067542152)) (lf 16845873339) (lf 139103322218709) (lf 16980599003)) (node (node (lf 1466531) (lf 125356405981236) (lf 1466531) (lf 1466531)) (lf 17181425852) (lf 59930162274341) (lf 3260675))) (node (node (node (lf 1122313) (lf 3178833) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 138553901154406) (lf 1417261) (lf 1417261)) (lf 14832738445) (lf 132507057823917)) (node (node (lf 29139004465171) (lf 3539325) (lf 29139004465171) (lf 29139004465171)) (lf 12148170899) (lf 990909030104334484) (lf 2007219)) (node (node (lf 837756402579759250) (lf 12080930868) (lf 837756402579759250) (lf 837756402579759250)) (lf 12685107381) (lf 69825498701903) (lf 9445872513900345131228)) (node (node (lf 125905424130181) (lf 15772074038) (lf 125905424130181) (lf 125905424130181)) (lf 11953868503918561476612) (lf 1892455) (lf 3424531)))) (node (node (node (node (lf 1204359) (lf 3457321) (lf 1204359) (lf 1204359)) (node (lf 100616656707719) (lf 2031683) (lf 100616656707719) (lf 100616656707719)) (lf 15503909063) (lf 57731273498665)) (node (node (lf 42334217805837) (lf 3473761) (lf 42334217805837) (lf 42334217805837)) (lf 4228259887) (lf 62128917192783) (lf 140203907735783)) (node (node (lf 117108525670533) (lf 126453501706256) (lf 117108525670533) (lf 117108525670533)) (lf 1098977826827436180) (lf 6510272597) (lf 16443547829)) (node (node (lf 1302559) (lf 16107462768) (lf 1302559) (lf 1302559)) (lf 69823216705567) (lf 140202699579551) (lf 9445881521099197104318))) (node (node (node (lf 11074084997) (lf 3506485) (lf 11074084997) (lf 11074084997)) (node (lf 31339370061861) (lf 123159664394326) (lf 31339370061861) (lf 31339370061861)) (lf 127556637982856) (lf 136904835899561)) (node (node (lf 96217938911367) (lf 3178861) (lf 96217938911367) (lf 96217938911367)) (lf 8781505959783715618958) (lf 123709085556881) (lf 111225344864161882050265136)) (node (node (lf 12282224791) (lf 125354795368476) (lf 12282224791) (lf 12282224791)) (lf 1107986125593821334) (lf 68725987057741) (lf 140754200477940)) (node (node (lf 8191210140077751713934) (lf 11275165736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 140200551866527) (lf 141302345490641) (lf 141304224686305))) (node (node (node (lf 4765048839) (lf 3227973) (lf 4765048839) (lf 4765048839)) (node (lf 1044931881915941000) (lf 139653010145376) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 6241787981) (lf 1941613)) (node (node (lf 1543675923) (lf 3506547) (lf 1543675923) (lf 1543675923)) (lf 11879653521) (lf 14430134419) (lf 9445818463007429755056)) (node (node (lf 1228936) (lf 117658348077086) (lf 1228936) (lf 1228936)) (lf 16845856923) (lf 139103322218653) (lf 9372081034554964132026)) (node (node (lf 55528357437477) (lf 131953475846196) (lf 55528357437477) (lf 55528357437477)) (lf 1597507) (lf 13134568224772871192612) (lf 3391749))) (node (node (node (lf 9731907719) (lf 3473749) (lf 9731907719) (lf 9731907719)) (node (lf 4094009381) (lf 2031723) (lf 4094009381) (lf 4094009381)) (lf 5436465223) (lf 139104127590605)) (node (node (lf 46732801187861) (lf 3441023) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 1761367) (lf 2023603)) (node (node (lf 1286173) (lf 1335363) (lf 1286173) (lf 1286173)) (lf 139100906021045) (lf 52232641437727) (lf 9335178535360133824700)) (node (node (lf 6641602578041397330052) (lf 139650191573046) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 13758931077) (lf 13208364209916567371846) (lf 3277079)))) (node (node (node (node (lf 1597587) (lf 3195179) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 17046683715) (lf 127005875364007) (lf 127005875364007)) (lf 118211393151111) (lf 136904835916005)) (node (node (lf 95118293082253) (lf 3375461) (lf 95118293082253) (lf 95118293082253)) (lf 7449600047) (lf 62127843418129) (lf 140203907735727)) (node (node (lf 1237015) (lf 138548129792016) (lf 1237015) (lf 1237015)) (lf 11437260579666835947542) (lf 14832853203) (lf 16712130775)) (node (node (lf 52231030431771) (lf 16912769148) (lf 52231030431771) (lf 52231030431771)) (lf 69823216607263) (lf 9371954918371161129118) (lf 141304359002353))) (node (node (node (lf 13221601413) (lf 3424567) (lf 13221601413) (lf 13221601413)) (node (lf 89464347826477860678582308) (lf 15772336214) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1695949) (lf 16175145129)) (node (node (lf 927837191354318991) (lf 3342703) (lf 927837191354318991) (lf 927837191354318991)) (lf 62125695688721) (lf 132506252353681) (lf 132507192107217)) (node (node (lf 14429905047) (lf 131951865233436) (lf 14429905047) (lf 14429905047)) (lf 171527639580712) (lf 68725718556701) (lf 2056315)) (node (node (lf 53328528777233) (lf 138549740404776) (lf 53328528777233) (lf 53328528777233)) (lf 140200551768223) (lf 140752589668560) (lf 17249018097))) (node (node (node (lf 13355786375) (lf 3211591) (lf 13355786375) (lf 13355786375)) (node (lf 1532077) (lf 131956697071716) (lf 1532077) (lf 1532077)) (lf 14027432133) (lf 68727060930637)) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (lf 1466419) (lf 6241820693) (lf 811091)) (node (node (lf 32437673631771) (lf 15771877406) (lf 32437673631771) (lf 32437673631771)) (lf 68723570860085) (lf 139103053652125) (lf 1711436586065690716)) (node (node (lf 55528894341157) (lf 12214362166) (lf 55528894341157) (lf 55528894341157)) (lf 811075) (lf 130307766132901) (lf 3547567))) (node (node (node (lf 9731907717) (lf 3408215) (lf 9731907717) (lf 9731907717)) (node (lf 11879686309) (lf 17046683755) (lf 11879686309) (lf 11879686309)) (lf 7449731143) (lf 9298240007368015970476)) (node (node (lf 12147925139) (lf 85771570872336) (lf 12147925139) (lf 12147925139)) (lf 11363464596172608782356) (lf 6376054807) (lf 1859795)) (node (node (lf 51131384602653) (lf 14362001443) (lf 51131384602653) (lf 51131384602653)) (lf 16980091061) (lf 140202833862875) (lf 69826438225983)) (node (node (lf 8412526040113556504708) (lf 14362894422) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 125908377247941) (lf 13208364209916567142438) (lf 3522845)))) (node (node (node (node (lf 4630585349) (lf 3326251) (lf 4630585349) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 125358553464916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13356277897) (lf 132506789404841)) (node (node (lf 112710479093893) (lf 3506533) (lf 112710479093893) (lf 112710479093893)) (lf 11879702671) (lf 16174948559) (lf 9372026984762366017742)) (node (node (lf 47830836371463) (lf 10940022812) (lf 47830836371463) (lf 47830836371463)) (lf 105015642841255) (lf 14967070875) (lf 17114783927)) (node (node (lf 86441664369572614550765582) (lf 100066832859176) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 17114325179) (lf 6510338141) (lf 141304358969569))) (node (node (node (lf 7231862348606289805445) (lf 3326265) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 89464347826477860678565896) (lf 139652339056726) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1695939) (lf 893035)) (node (node (lf 97316511015053) (lf 3457393) (lf 97316511015053) (lf 97316511015053)) (lf 62125695639569) (lf 6107603027) (lf 132507057856721)) (node (node (lf 118209782210711) (lf 10603487262) (lf 118209782210711) (lf 118209782210711)) (lf 94905178124558541550665754) (lf 139103053766869) (lf 8523833435)) (node (node (lf 417827) (lf 13087703092) (lf 417827) (lf 417827)) (lf 17248542897) (lf 15504023779) (lf 3162371))) (node (node (node (lf 11208417415) (lf 3195211) (lf 11208417415) (lf 11208417415)) (node (lf 1925295) (lf 15435915366) (lf 1925295) (lf 1925295)) (lf 14832738501) (lf 110016824881924623630434348)) (node (node (lf 14161207443) (lf 3416479) (lf 14161207443) (lf 14161207443)) (lf 3959873587) (lf 121510330785941) (lf 2023669)) (node (node (lf 120407194837147) (lf 139648580960286) (lf 120407194837147) (lf 120407194837147)) (lf 68723570810909) (lf 1826911) (lf 1711436585126035516)) (node (node (lf 95119098552453) (lf 123157516910646) (lf 95119098552453) (lf 95119098552453)) (lf 1859779) (lf 8707908163813707907236) (lf 3326221))) (node (node (node (lf 11342585993) (lf 3539287) (lf 11342585993) (lf 11342585993)) (node (lf 12684992677) (lf 139654083887216) (lf 12684992677) (lf 12684992677)) (lf 14027448463) (lf 62129856897103)) (node (node (lf 117110136283283) (lf 92368640737296) (lf 117110136283283) (lf 117110136283283)) (lf 103915996995749) (lf 122609976631447) (lf 16980582645)) (node (node (lf 121506572230805) (lf 15301640227) (lf 121506572230805) (lf 121506572230805)) (lf 103915996946589) (lf 123710025162911) (lf 1720444884026638398)) (node (node (lf 30239321546759) (lf 15302418532) (lf 30239321546759) (lf 30239321546759)) (lf 56630687948871) (lf 9076870068535266394310) (lf 3473695))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a1e03680770031 0xca619486ef0661 0xc2618486e70621 0xc22198c2e30659) (w 0x1df2544c10d03c6 0x2a361ca8a8b8e72 0x2a3e13f82810309 0x2a461cf83a904c9)) (q (w 0x62549c6d30ef9 0x16e254ac07300fa 0x237c44c4a978f4e 0x1db254dc8bb1533) (w 0xc323b6c7710dc2 0x162c282477186ea 0x23ac43a4a9d8e3a 0x2a864758832953f))) (q (q (w 0x2372551c56b1519 0x2a9e4468aa591be 0x177e2ef86e30bc9 0x9441c981fb0629) (w 0x1f14402881903b6 0x143df87c30f82 0x179615680b483b7 0x201637786f90c01)) (q (w 0x1e22554c67d0ef5 0xc5a555c6ed0de6 0x20ec556c77d0daa 0x21f43e987d511de) (w 0x15e42244aaf90f2 0x15dc2244ab18b06 0x1b942734ab38b02 0x1bcc27444e789da)))) (q (q (q (w 0x48416c831689db 0x1c243a28766956b 0x2ae638e8508956f 0x41c00c4abb8262) (w 0x23ac4744abd81ee 0x1df4560c8db157f 0x1ce42b88ac38eb6 0x49c0968018958b)) (q (w 0x141c376850c958f 0x15ec286c4090a0f 0x2b2e1f984ea9593 0x2a9445d4acd8226) (w 0x2b463558757159f 0x274c37f87ad0ecd 0x1c2c5404ad393a2 0x1ee45264ad58e0a))) (q (q (w 0x2b6639a8ad78f5a 0x292c54087b30ecd 0x2b76374876695b7 0x99256fc7ad0e5e) (w 0x17ba570c39d074e 0x1e6c3b54ae38b7a 0x42c2744ae58e8a 0x18e437f873495cf)) (q (w 0x27144ce89d30f56 0x23543f94ae993a2 0x18cc53f4aeb9056 0x2bb639787350e26) (w 0x2bbe3d087ad1509 0x1cce39a86df0e65 0x2b7a39ac8d910bd 0xeac0d24af18dfe))))) (q (q (q (q (w 0x23a4475888a95e7 0x1f6446386dc95eb 0x2be63d385b495ef 0x1e3257dc8d51055) (w 0x1e6c5414afd8756 0x209a57fcaef1502 0x18e43994b019542 0x2c164cf89eb1607)) (q (w 0x2c1e4ad8b031285 0x176a584c8df10d5 0x2bac17d4b0b8c62 0x1f644134aeb82fa) (w 0x2c3e2078604961b 0x16ac448c8931121 0xcb2589c8f31623 0x22342d54b158e4a))) (q (q (w 0x2c66207850a962f 0x21b258dc6ff0e5d 0x13743f98b1d91aa 0xfac2724b1f82fa) (w 0x2c8e3a287689643 0x141a573c71115cd 0x23ac46d4b258822 0x2ca63198732964f)) (q (w 0x2cae491810b1251 0x139a596c2c904c9 0xb441e64b2f87d6 0x2cce41983149663) (w 0x28fa59ac4b10b71 0x267259bc7130e2e 0x22e259cc9a50216 0x2cf64518b3b91d6)))) (q (q (q (w 0x2cfe38286ff13a5 0x2d064dd810b13b5 0x18e45a1c7190e61 0x27440858a28968b) (w 0x2d26331876c968f 0x9423eac7d50fe9 0x28a23fac35b06aa 0x274a5a5c6ff0e12)) (q (w 0x28b25a6ca2b0216 0x289a5a7c9d50216 0x218a5a8c9cf0216 0x10d45a9c81d1112) (w 0x1c5c3974b5584a2 0x1c2c37f89d096af 0x2d6e38c872e96b3 0x625aec2e70619))) (q (q (w 0x18e43984b5f81fe 0x2d8e16883c496c3 0xbea5b2c4110031 0xeac1e54b678daa) (w 0x9443e6881e96d3 0x2dae54984dc903f 0x13a25b6c6e50a15 0x1c7c1964b6f898e)) (q (w 0x2dce031824a96e3 0x1daa5bac6d90b99 0x9921c1c3830e16 0x163c55d4b778e92) (w 0x16ac57a8a8c9577 0x40c08289c095eb 0x1b9c1974b2b9656 0x10bc22b843096f3)))))) (q (q (q (q (q (w 0x2df613b826496f7 0x625bfc8df1051 0x1daa5c0c9931422 0x19a43b64b838dca) (w 0x224c4174b858aae 0x23044374b8790e2 0xeb41324b89913a 0x21c644988709717)) (q (w 0x92a5b2c3db16c9 0x1db25c6c1c3038a 0x15d45924b8f8c9e 0x151429c84489723) (w 0xe7413e82649727 0x23ac451439d874e 0x1df25cac897074f 0x1bec1974b978e7e))) (q (q (w 0x3540d24b998dda 0x2e7638f832e9737 0x1cba5cfc81d04a1 0x3d40a44ba18e26) (w 0x2e962c285b69747 0x16d259dcb3b11d1 0x2cec3bd4ba78a36 0x1894109824c9753)) (q (w 0xe0e2a783829757 0x120428a845f0891 0x1a825d6c5b70b72 0x1d2c3c4878d0556) (w 0x127425384491566 0x13440b18522975f 0x4d4095801882c7 0x2ec6081815089a3)))) (q (q (q (w 0x25064a0894b0031 0x252e09881350256 0x25e44fb8ac7129d 0x14c40be4bb39296) (w 0x25d4563894c976b 0x1c941974bb793e6 0x2ee60e281c712d6 0x2eee09981290031)) (q (w 0x2ef631b82d10499 0x2efe50c8bbb13dd 0x23825e0c37d0799 0x23544704bc395f6) (w 0x2f1e5e1875a978b 0x1d6a5afc11316bd 0x1eb451e4bc98a62 0x154c5974bcb86be))) (q (q (w 0x2f3e0408148979b 0x2f462fe87150e61 0x1ddc5e9c1b70b55 0xac416786b11216) (w 0x10cc127892b091a 0xc7401d80390202 0x53c08b8ac702a2 0x277416c8aa3129e)) (q (w 0x7e40e280850422 0x123403384328eef 0x53a5eac6b50472 0x242c1918bd78102) (w 0x2f5415882bf0786 0xbe41a9833513ba 0x1b641f084d905f6 0x74c30985cb0ba2))))) (q (q (q (q (w 0x20ac44d8777134e 0x23a4405888d1176 0x1f643e887d31066 0x1d5c46d88dd11c2) (w 0x28fc51c87390ca2 0x14ac39987a10f6e 0x28f44e18a1b1462 0x1bfc38287030e02)) (q (w 0x7e41ed840f17a2 0x1c0c39847778bfa 0x2f56292875a97a3 0x2b0a5eccac10eb1) (w 0x19445134bdb8e72 0x1d642958a1f0f6e 0xa6c1e14bdd8eb6 0x1e845164bdf8546))) (q (q (w 0x20a446f880a97c3 0x2f963b98be097c7 0x45c5f3c0e50299 0x20cc415831905ee) (w 0x236c47087d90fa6 0x62415c2d917ba 0x53c0a880d30202 0x20ac5f4c35f1252)) (q (w 0x1c144e08701010a 0x2fae1a98bde9057 0x2fac5ee8bc305e9 0x20ac4d2821b03a6) (w 0x7145f28a2d0e72 0xb643808a1f03f2 0x20ae38289c113b6 0x12342988bd31211)))) (q (q (q (w 0x93c2198929059e 0x54401c803b0202 0x2a8c4a6814f158e 0x1f643e888e9111a) (w 0x2f9604288db11ba 0x19445f28be90eb1 0x1ce42b18085144e 0xcd45f089a50f6e)) (q (w 0x27040e289db1056 0x143c3808a1f0e0a 0x2f9608081509057 0x2fa60948bbb152a) (w 0x53c0a580f51529 0xd7c4948beb97d2 0x2fbe08b84fc97db 0x172c1c486d7065a))) (q (q (w 0x21d4474889b1516 0x236c47087d90fa6 0x158c328861317ba 0x1edc5f08a270e72) (w 0x26940e98bed143e 0x270450f882b0422 0xf6c37387050e02 0x143c39981c507fa)) (q (w 0x1c5403185fd0eee 0x20ae23086768fa7 0x143c51587d30e61 0x1eb438a85fd0eee) (w 0x21fa3bbc5fd0e66 0x1f4e41e84fd0fae 0x17f438a8bd10eed 0x21fe1f885e08eef))))))) (q (q (q (q (q (q (w 0xd7c2988bc705e9 0x10d439a88b2978f 0x235443c47358d16 0x2f763a287889167) (w 0x23bc5f6c8d5106d 0x2fce3be831517e3 0x2fd61c7839704a1 0x20645fbc8d30f85)) (q (w 0xa0c33b4bf9800a 0x1bf25fdc5db0bc2 0xe041324bfd8e9e 0x300646a880c97ff) (w 0x21821b7c36f17fd 0x2fde21a800517ee 0x2ffe3e888dd0eb5 0xbd2601caa70eb5))) (q (q (w 0x234c4304c0585b2 0x302636885ca980f 0x148a605c2e3061d 0x176a606c15f0a86) (w 0xb6418a4c0f8cde 0xdc41c282649823 0xe160e985cc86e3 0x20aa3e5c7cd0f95)) (q (w 0x93c2f0827d0d82 0x1bf2360c1e50bba 0x224c43e47cd85d2 0x3ee07d8b5c9057) (w 0x9925aec1d3046d 0xe545f94c1385d2 0xf1a60ac7390ad6 0xd4c1e44c178736)))) (q (q (q (w 0x278432889e89833 0x11e433684489837 0x30761ed86cd0d8e 0x2b8260fc74d04c9) (w 0x30861e683cb06f2 0x2382611c7050e59 0x1f0c0024c25963a 0x1f6459947c58f8a)) (q (w 0x2cce38085da8fb3 0x309e151829b0789 0x1b1c366845b0cf1 0x30ae0ae81a89853) (w 0x71410b8c130659 0x30b6171830a9827 0x20f2409c7d71025 0xb9c00c4c2f8fae))) (q (q (w 0x1edc32889b29863 0x5740c54c339356 0x1f5e3eb88308317 0x9425fccbf904a1) (w 0x1b6418a48199032 0x30de36885c8986b 0x99261cc8610869 0xdb41324c3b86ce)) (q (w 0x230445f436d86fe 0x202a61ec88f06ff 0xe41864c3f9532 0x310e13f830c9883) (w 0x1772622c0930319 0x1b543be4c478ce2 0x1f043df80049893 0x2cfc0e98a5a8f7f))))) (q (q (q (q (w 0x230440747c18e02 0x31361a983c29897 0xe943c54c4f8562 0x307e3268c1e98a3) (w 0xc62629c7450f15 0x14942744c5585b2 0x12342194c5781ca 0x316e018801898b3)) (q (w 0x2b1262ec3f90bc1 0xf400c4c5f872a 0x1f4446e875698c3 0xed43c94c638ca2) (w 0x319e373832c98cb 0x1d6a04bc097018d 0x31ae17b8c698daa 0x1f463e8882911ba))) (q (q (w 0x20a64d385631371 0x31aa636c15b01c5 0x312637c8e5105e 0x23ac4044c7180ee) (w 0x13a2419c83318e7 0x3940a54c758aaa 0x31e608b814e98ef 0x142263dc6510ead)) (q (w 0x1c545e84c7d898e 0x320616c8c1498ff 0x320e32c835d0eb1 0x2d2642c09318e1) (w 0x2140a84c87854a 0x322e38287309913 0x6b40d5812702d5 0x30ee1b98c3a991b)))) (q (q (q (w 0x323e3bc8b3b0d59 0xbda648c685056a 0x15fc2d94c939602 0x325e1f084e6992b) (w 0xcb264cc813046d 0x1b642e54c9b825e 0x226c64fc2f9193b 0x238442588d51062)) (q (w 0x136c17c483191ce 0x1d5c2e585d10db2 0x74c46d8827112e 0x1b1a650c6510c26) (w 0x2e2651c6cd08b6 0x9dc0f94ca5854a 0xc2c1e6810d194f 0x1aba086c375061a))) (q (q (w 0xddc24689ed1836 0xf4017830d085a 0x27a44b581f30072 0x1ce460d87589953) (w 0x306e1a9837713da 0x32a4655c2770799 0x238445e8c1b0616 0x32ac0f94c1b93de)) (q (w 0x1ab2654c30d0072 0x1b443c04ba99752 0xb1461d4cab8bde 0xc2a656c3cb078e) (w 0x1ba437787690bae 0x32be38287330e5e 0xf1c1e682cb1521 0xc2c37c85e29963)))))) (q (q (q (q (q (w 0xf3454881e904fa 0x9dc1854cb3878e 0x32d613e87690dea 0xf1c65481e915c1) (w 0x19f43bc4cb78616 0x32ee259842c9973 0x32f60ab815916a9 0x18ea65fcb3b0d65)) (q (w 0x3306216842f0962 0x19f4661ccbf0ef1 0x1ce424684b114f6 0x10d45a98bf4998b) (w 0x331e046808b16a7 0x23ba664c49d0859 0x12c43514ccb91aa 0x1c0c3974ccd893a))) (q (q (w 0x1cb2668c7b9199f 0x9e416a4cd38f6a 0x33561e583c70542 0x226a66bc7b916ad) (w 0x33663ac8bc5978a 0x270a66dc57b0a09 0x31046164cdd99ae 0x15d42824c4185c6)) (q (w 0x133c2854cdf899a 0x338e392813b19c3 0x33961e682770611 0x1e9c3ad87391505) (w 0x33a62658b8099cf 0x33ae1bb8a751875 0x33b61b4837904c9 0x10c2677c5850f19)))) (q (q (q (w 0x2c9c4514cf18c5a 0x16f432885f10eb2 0xb940f9830a964f 0x1b843c54cf384ae) (w 0x33de654830a99eb 0x33e628a84810b35 0x33ee0308063065d 0x2d5267ec4830d45)) (q (w 0x33a267fc6870d12 0xfc418784eb03da 0x2d7e387899316be 0x22f2674c6210e61) (w 0x22f645386ad11aa 0xcb4680c2a3043d 0x2d52681c6fb1732 0x19641c683930ada))) (q (q (w 0x1dec3bc847108a2 0x22e447786b30d5a 0x228c45388eb11aa 0x19f439c82010bee) (w 0x11c645e85f088a3 0x340245ec055029d 0x142c197832d19f6 0x22f410f4cfb826e)) (q (w 0x3406197832d0546 0x2c9e39c867d164d 0x20b45b3cb670eb9 0x341646a88c111c2) (w 0x16f433e865108e1 0x544017830e9a0f 0x15c45464d09820e 0x34366848ac69a17))))) (q (q (q (q (w 0x21ec18e86db09f9 0x1b5418e46db9072 0x23bc41c87811a1f 0x229c45488d51182) (w 0x2a6e54d86ac9a23 0xb1c1e54d138b96 0xdcc61d8ae11a2b 0x1ee43994d17996e)) (q (w 0xf341d08cec9a33 0x33b460b4d1b8796 0x346c16682c704ca 0x347636885ee982f) (w 0x347e5708373196d 0xe5409085710db5 0x348e2b88d109a43 0x45c686895d072a))) (q (q (w 0x2af42f88073029e 0x7cc52d830f0b7a 0x34243058a150c5a 0x254a692c6df0dde) (w 0x53c29b8d0d18be 0x2af40858073143e 0x24bc0f989ff061e 0x349e36f86ef1a12)) (q (w 0x212c36c883d0639 0x342c68888f50be2 0x20f61ca81210ae2 0x6b40d2857902d5) (w 0x34a61e580f7053e 0x3494683862d1a4d 0x2602695c67d0c16 0x34ac4cb8d070c5a)))) (q (q (q (w 0x182c1bb837506e6 0x129c2dc4d2b86a6 0x3232697c54b1a5b 0x2b841e5829f1562) (w 0x4846914c8d84ca 0x32344a28d23872a 0x34bc33a8ad30a76 0x274c1bd837d06d6)) (q (w 0x271c2de8b270be2 0x259c4df89cd0c5a 0x182c3dc83531a56 0x2b4e33e86a70dd2) (w 0x1da4697827d0ce9 0x18b44e38d0713a6 0x1ba436f860b139a 0x18b46544d2b8d4e))) (q (q (w 0xf34695830b0386 0x1bbc36f87b915a6 0x32a668885f095a7 0x1d72688c1590a25) (w 0x196c612c4dd184a 0x235444d4d2b87c6 0x1d745e285ca9a63 0x242699c65d039e)) (q (w 0x5e426e80210362 0x5ee3f8886902f6 0x220446b88eb0fba 0x9440ac8d11102a) (w 0x23544204d3599fe 0x55c18e833f106e 0x32a46998d3505be 0x34344ac83950ae2)))))))) (q (q (q (q (q (q (q (w 0x14dc0a78d2b022e 0x3dc5a88a95097a 0x7cc145830f01ca 0x24dc1a983731876) (w 0x16f40868cf70e72 0x2834535898d14fa 0x18b43198a57131e 0x80430587b90446)) (q (w 0xcfe36f86ef1a12 0x33da41bc63314d9 0xddc657830b0386 0x1ee4111833f1083) (w 0xcfe41b86ef0dbe 0xcfe19f8633139d 0x8041e9822315a6 0x341c3168a309a6b))) (q (q (w 0x33da69bc7170c16 0x28f469cc377195e 0x270c3198a391a6e 0x1ee41118d3512f2) (w 0x80438b86ef0dbe 0xb841f28bf89a6b 0x21b436e84dd05be 0x238447588d5118e)) (q (w 0x34de699875d11b6 0x172c1f181cf16a9 0x34ee436889b09ba 0x20740be808b04a1) (w 0x218c48c88890362 0xf8c21684350966 0x29dc1fe83d307c2 0x2e242e44d3d9332)))) (q (q (q (w 0x23543f98d3d09ba 0x34dc39d873d1a76 0x14dc0a78d0d12be 0x3dc5a78a95097a) (w 0xa2c328830f01ca 0x30ec49e8a8503e6 0x16f41a9837706e6 0x18b452e8cf7021a)) (q (w 0xffc2018d0915da 0x266c53b899914f2 0x34d451f89d51432 0x182c3dc8223066a) (w 0x1c4c37786df1a32 0x344a086c3d30e2e 0x16f46838651044e 0x5640bc42278cfa))) (q (q (w 0x207443087f5086a 0x1f243e1888911a6 0x33448180050362 0xf942168a950102) (w 0x3bc26e83e107c6 0x251c4ed8925097a 0x2ac429285470a9e 0x7f424685b70b72)) (q (w 0x21bc2f886af1376 0x229445d87f31836 0x227446f88d51182 0x276411188991136) (w 0x27944b489e712d6 0x27a433e89e10b7a 0x33da3facd2f13de 0x1fd42e5489986ee))))) (q (q (q (q (w 0x22644dd81d30b7a 0x1fd64f0822312d6 0x1e0417d8b0d11d1 0x9445fa874105b6) (w 0x2204475817a9563 0x10d439f81591a22 0x235c44487dd10c6 0x15c45588815103a)) (q (w 0x323425e80ef128e 0x14942a3853b13b6 0x24941328adf0516 0xdec1be836b0cea) (w 0x27bc36f87b906a6 0x276438b89dd0e26 0x27944b489e712d6 0x193c3b4417b8e32))) (q (q (w 0x194c32a817b0fbb 0x1c5c4ee86e90fea 0x34bc4f789e90cfa 0x25ac44c89bb03a6) (w 0x1ee436f86ef0e26 0x27b438c89e10446 0x18cc4f089e9044e 0x27741ff84030c5a)) (q (w 0xf4c1fe810d13de 0x1c5c3898d190c16 0x18cc4f4410d8e32 0x22644f687f5844e) (w 0x182c3dc82231376 0x20762e0896b13de 0x1fd2440cccb114d 0x1c4c38c89ef0c16)))) (q (q (q (w 0x14ec23684488feb 0x19543b48adf02f6 0x225c2e5864f0ca6 0x34bc2f788a311d6) (w 0x27b431989e90cfa 0x16f440e81d30fea 0x346430587b90b82 0x43437786e90dbe)) (q (w 0x279c4ec871313de 0x16da0bdc71913ae 0x1acc3bc848d0abe 0x207639c8cc28feb) (w 0x5ec44cc62d13c1 0x28f20bdc7191a32 0x34e44e14ab195a6 0x1b7c3dc8ad312f2))) (q (q (w 0x1c5c55887170dde 0x266c69c8a849563 0x2102569c7b913aa 0x210637786df0f72) (w 0xf1c1e682cd15c1 0x2b8468a826495bf 0x251456f837b06d6 0x17d445488c11a42)) (q (w 0x273c31389c70b7a 0x21044b389cd19ba 0x2bb636f860b0f72 0x17d45c4c8c11151) (w 0x296c4ae85bd1a42 0x265c53a86271a2e 0x2bb451e89d314fa 0x182c3dc8ad31562)))))) (q (q (q (q (q (w 0x1c5c38986ef0dbe 0x1b5c3e9831c9563 0x230445485f50db2 0x4842b88d21072a) (w 0x182c3198a3914fe 0x1f4e10087170e26 0xdd41b38d291875 0x343465b8d1f0296)) (q (w 0x29b4506895915a7 0x1ee411187d30c66 0x29e23e9c6df0dde 0x261c5028a3708a2) (w 0x23bc3fa463d8c7a 0x229c47588d51172 0x1ce433e85f71146 0x261e31681f28feb))) (q (q (w 0x88c187830d04fe 0x65c0bc4aed9a12 0x21ec18e84fd0322 0x23ac46087f11072) (w 0x34dc45188a90daa 0x16f4328828b0bea 0x33dc52e83531876 0x12f429b80410c5a)) (q (w 0x40c5a78abd127a 0x257c0908aed01ca 0x266450b8a3f15a6 0x18f43fa8a1914ee) (w 0x182c3dc82230fa6 0x1c5c38986ef0dbe 0x114419f41918402 0x26244cd8979032f)))) (q (q (q (w 0x182c0c881b912de 0x27520c8c7170e26 0x26f44e58cdd032e 0xcd4558819112ca) (w 0x1c4c086817b0402 0x346430582230dbe 0x5ee2bf85b6821b 0x2ee20c8c3611a65)) (q (w 0x18f667d8197826e 0x1f4e251857b0b6d 0x12b43f8c54d0b71 0x2ac629e85b48feb) (w 0x31cc4514aed8aea 0x196c16d8cfe97eb 0x1d746888cab0dba 0x221447788ab119e))) (q (q (w 0x23ac46a889311b6 0x13f443a887910fa 0x21f62b887390b7a 0x231a60dc633144d) (w 0xb7436e82fb161a 0x218446987c3000a 0x129c2248511086a 0xffc201842d093a)) (q (w 0x99c695887d07fa 0xe8453f82650e72 0x263c1c483a50736 0x282c4c68a6b141a) (w 0x14dc1af84bd0b7a 0xa6c10f487d81de 0xec43e83cb0656 0x256454a801b02a2))))) (q (q (q (q (w 0x4a45dd8133126e 0x2fac51c8117025e 0x74c4f48cfb1a02 0x273c53e8a57066a) (w 0x306c319898f141a 0x1b943058223106e 0x1c0c38086ff0dce 0x21f63dc872f0e0a)) (q (w 0x71414d8133043d 0x1072463c32b065a 0xfbc003842d0a06 0x157408a84370872) (w 0x54428a80d30306 0x2042db85b9029e 0x1f45f24b0d8966 0x27bc19a89d498e7))) (q (q (w 0x2cfc19a89ec991b 0xcd44e34cab8dfe 0x32ac1138cb793c2 0xb54150878b191a) (w 0xf1c13c88c7161a 0x1b9c37082230796 0x1c1438187010dfe 0x330e35387b90e5e)) (q (w 0x1b5416f8d111a75 0x220c2e4831d09b2 0x237c46a88971076 0x1fec3fe88eb1126) (w 0x32f40cd87f91002 0x8042de86810cfe 0x32f2665c121097a 0x66c1ff8cdd814a)))) (q (q (q (w 0x23043fe86db033e 0x17c445388a911aa 0x48449181b11996 0x14944e1844b0a9a) (w 0x24042af857d1566 0x99c16585b70b72 0x272c4a28a91175e 0x26fc4e68965137a)) (q (w 0x1a9c100833512ce 0x1b6e1d585bd0712 0x24941af80ef16cd 0x23042a688e1105a) (w 0x2274559852511aa 0x172c2db85b91136 0x27644f381d3175e 0x323436d8b679376))) (q (q (w 0x32dc2de8651044e 0x1cbc38287011956 0x341236dc6a70f72 0x22741af853701de) (w 0x2fac2e5893d1136 0x275450c899b03a6 0x226e2de8651044e 0x34161af85371589)) (q (w 0x28c44a98beb125e 0x26044e389ff14ba 0x2945fc4d139136 0x67c0ab81550146) (w 0x1dfa051c1b10336 0x28c400889311e6 0xb2c49d801b122e 0x19f408b8bbb04ce))))))) (q (q (q (q (q (q (w 0x34041328beb0ae2 0x285451e895d150a 0x29d44ca8a1314e6 0xe941cd8d13132e) (w 0x1b6c189863d0746 0x1b9c3728223053a 0x1cbc38287010dfe 0x1b6e66183890f72)) (q (w 0x23cc17d86d50f01 0x20044758893104e 0x15c433e80a30ff2 0x2a1400d826701de) (w 0x2eec1c3893b12ba 0xe8c1d28a3d022e 0x245c67d8d011a36 0x284c5398a151956))) (q (q (w 0x1f044cb8a75132a 0x1b9c3728223167e 0xe2439787050dfe 0x1ee41e6834106a6) (w 0x33ec1d18d129a2f 0x1dcc1138981196e 0x297267dc3890446 0x1d7244dcc8d1136)) (q (w 0x230446d88391a1e 0x17c445188a911d6 0x16f40d88ccb0242 0x2512454c2010ca2) (w 0x270c22588a90756 0x157c2be8ab30a4a 0x99c2db85b91246 0x24045488baf19da)))) (q (q (q (w 0x27344b289bd1396 0x2d9c19a8967137e 0xea465b85bd0ca2 0x345c67d889b074a) (w 0x1b6c1e68353161a 0x1c0437f86e70dca 0x1ee439787050e06 0x1b6e66183890d4e)) (q (w 0x89c4ed83a51459 0x27045158a1f066a 0x1c1443e8cc30db6 0x1cbc37f87010e06) (w 0x1ee468c860b021a 0x54421384ea821b 0xcd44e4810b0db7 0x1cbc376871913c6))) (q (q (w 0x1d6244dc7330e06 0x29441a988a98ca2 0x23ac46d862d19ee 0x2b4c4aa8d0b11d2) (w 0x278c39c83351392 0x1c5c38c8a691466 0x88c36f86ef0e26 0x1ccc5018a61130a)) (q (w 0x34144984ad38f72 0x2fac519895514d2 0x278c31e83a3074a 0x1b9c38289c9066a) (w 0x88c569872f0dca 0x226c5108a03130a 0x298a44dc3890f72 0x1ee4399889b0c66))))) (q (q (q (q (w 0xb1c61d89c89137 0x2b4c4f18a63066a 0xf2c53089850e32 0x2b4e3dc889b078e) (w 0x2d9e4e4833513c5 0x1cbc3738705118e 0x88c44d83cb15a6 0x21045b3489b8f72)) (q (w 0x299c37f872f0e32 0x88c3dc810d1136 0x210633d8788821b 0x1ee4569c6210e65) (w 0x1e2c2fd832a96cf 0x15c44ae45fb874a 0x1372661ca3d150a 0x17f41974b87970e))) (q (q (w 0x2272665c1370a16 0xb40a5489d9182 0x1c043984cf7829e 0x343e38a861719f7) (w 0x1ed4689c61b0e65 0x52c07b8a869a2f 0x2d9c0864d1f829e 0x348614d83ca821b)) (q (w 0x34a61b98c3b15c2 0xf1c1e682cb15c1 0xb1405582ae9a67 0xdcc61d8d2915c2) (w 0xb2c1e640ab9a66 0x32b41d48a911876 0x34a613e83cc855f 0xe6c1d082cd04c9)))) (q (q (q (w 0x33b269ac3c7079a 0x318269bcd1b058e 0x37e27484e701be 0xd42630c39b04c9) (w 0xf842164d3982ba 0x1c7c1d2832a9a77 0xb401783089a7b 0x35060ae81889a7f)) (q (w 0x87c00981331a3d 0x8645c04d4385aa 0x41c07b8d431a8b 0xb8c616830d04ee) (w 0x17c45e4d438446 0x1eec6a1821b1a8f 0x88c5ef83c3078e 0x352645e8abc9a87))) (q (q (w 0x3dc08388bd1701 0x35365048d489a97 0x3dc6a5805f1701 0x11145fe4d4b820e) (w 0x13aa5fec3dd07be 0x316e37d82e718b6 0xc3c6848b5f03e5 0x353e0a88a1118b6)) (q (w 0x13444ad8d0b1475 0x284417f802f1a1a 0xc3c1738a949aa3 0x237446f88ed1aa2) (w 0x353c514853719ce 0xdcc1a9822302a2 0x24e41bb8a811422 0x353e3d38a8306ea)))))) (q (q (q (q (q (w 0xa6c1e5814b00be 0x52a6a8ca711876 0x2c9c52c81ed1776 0x85c1878a650c22) (w 0x2a0c6a889eb05c6 0xf2c3dd87a714f6 0x28445408c3b0536 0xd4c1bb8d4b14e2)) (q (w 0x86a6a1c1f91a86 0xc340a382e300aa 0xc8c02f821a9a97 0x198c3b44d518546) (w 0xa8c45e821a9aa7 0x99245ec2231aa2 0x30b41e682771a9a 0x35240a54c2d9a96))) (q (q (w 0x30b66168c3b1412 0x3556513867d1441 0x352c6a68bfd1a91 0xc9461687b3077a) (w 0x22f417183a50736 0x88c6a182a31aa2 0xe0e3d98382864b 0x181245ec29d16f9)) (q (w 0x9dc1884b7d80ae 0x22f25fec373079a 0xf34186831105ca 0x30b654a814e8623) (w 0x13aa6a1c14b01ee 0x12940624d498216 0x28402c866305aa 0x51455e81f30892)))) (q (q (q (w 0x152c29d829d04fa 0xf341e383110616 0xddc1c1876b0ed2 0x347c16a43838f66) (w 0x33cc1c187690cc6 0x32d413282e50696 0xc441e68107053a 0x28445408377078e)) (q (w 0xd2e0868a710446 0x4341a587b31501 0x1d5c56786b48697 0x18646628a648707) (w 0x13741f0842f085a 0x342c47488eb10d2 0x256c51d84bd0ae2 0x51456384d10a6e))) (q (q (w 0xbbc0728107168e 0x24e44f58a831422 0x5440298d4e998b 0xc3469f8c309a97) (w 0x14c6a5cd4b1863 0x27ac5088cc502a2 0x30c26a6c70f0f4e 0xdd40818bb100a6)) (q (w 0x2af46a581509a9f 0x1c3c6a78d4d00c2 0x353608689eb1422 0x28ec3ab8ac11a15) (w 0x2b1c268853712b6 0x54449c8107168e 0x1ce450882ef1762 0x342c1a98bd89aaf))))) (q (q (q (q (w 0x7cc51d895b0612 0x2a5403e812b024e 0x19440a287391422 0xee41e14d5994b2) (w 0x34fc13b8ac71ab7 0x94c12b83730612 0x19446ab81451ab2 0x28441118d4d14b2)) (q (w 0x2a0c3dd8a7b13d6 0x2af26a6c7a7021a 0x35346a14d5d80e6 0x148a6a1c10d1422) (w 0x3334224825d02ce 0x1bb42d785b1093a 0x180c2188b7b0dd2 0x2af456380610c0a))) (q (q (w 0x2ec40a8810701ee 0x52a666c7a7029e 0x33340398abd1a96 0x29642df870f064a) (w 0x182c308861314ca 0x28444f58a7b1a86 0x33363dd810d14e2 0x52a6a1c3f109d5)) (q (w 0x1bc43c54d4b9aba 0xfea6a6c71b0c12 0x15726aeccc116f6 0x16e4216851508be) (w 0x3426afc4b10b6e 0x1f0c00282e102aa 0x15bc21a886111a6 0x13741f283e30146)))) (q (q (q (w 0x230443787ff0fd2 0x1abc2ae88bf0a22 0x16dc2da848d094e 0xe2425e867b0f0e) (w 0x357631d8d5c8fd3 0x358637186f90615 0x1fa46ae871b0c11 0x109455985b68fd3)) (q (w 0x1bac5d74d6387da 0x1e3a5d7c42d0bc6 0x358c55985dd0de2 0x2a5a5d7cbaf07da) (w 0x2ebc33b84a708ca 0x2a441e582a11a9a 0x1c3c1b98c3b0606 0x9f46b085dc975f))) (q (q (w 0x32cc5488d6303d2 0x357c5d783c7079a 0x1a746a641e98e1e 0x2ebe1b98c3b1522) (w 0x99c13b8d610fd1 0x2ebc1e383cd1522 0x355c54182af122a 0x357453d86130ca2)) (q (w 0x29bc3a882231abe 0x14dc0728991141e 0x256c2688a3b1272 0x10402f8061158e) (w 0xbbc5a38a11157a 0x53c08b81070216 0x27ac52c8bb102a2 0xf8443484dc855f))))))))) (q (q (q (q (q (q (q (q (w 0x182c474842f11d6 0x7a45418cc51a16 0x42c07289eb0ea2 0x17c5d889390a6e) (w 0x2b1c4ad8abd00c2 0x41c2688a3b097a 0x5445a38a11029e 0xc220f4c2af05de)) (q (w 0x29c40f442af994e 0xc3a0f4c10d199a 0x19e23f4c6e30df2 0x12c436585b908ca) (w 0x19e616383cb0556 0x2a441e582a10f15 0x29ec6ac8a8311d3 0xc3c36f86e10cf2))) (q (q (w 0x1f400c81f305ce 0x1d4411183731876 0x14c0a289eb1422 0xf3469f82ae975f) (w 0xabe0a28223175e 0x16dc2dc85150ab9 0x16e235fc6650d7e 0x19dc2328baf88b6)) (q (w 0x178c2f08c5b0d7e 0xbc0188d090fd2 0x12c436646bf8e1e 0xb1c1e582ab0c52) (w 0x1f2e3e580048fd3 0x5e40be808b1979 0x1cec6884ca78362 0x1f0c4698861086a)))) (q (q (q (w 0x100c65380ed000a 0x221443d84fd07fe 0x203c46a88c10fe6 0x8042258239101a) (w 0x1e3c532855f1566 0x284453786e90e36 0x12f429b8991141e 0x8e41008a6481db)) (q (w 0x237c2ed880b0c32 0x1d6c2dc88dd08ca 0x1bc455984a707da 0x3b43c587910e6e) (w 0x14dc62f8a831422 0x16fc38d860081db 0x3b4305861114ca 0x2a0c14583cb0542))) (q (q (w 0x2a0c548853718be 0x2454514853718be 0x19c508808116be 0x72c3f48a7b0e1e) (w 0x28ec06682e7061e 0x2b1c268801912b6 0x24e41a98c3b0d7e 0xc946a78c3117fa)) (q (w 0x51402982af0e1e 0x33343a88a71022e 0x7a408689eb1422 0xabe2ba850681db) (w 0x329a192c7390705 0x29c0528cbd06c2 0x1fcc3fe819f0336 0x3b46a546bf8362))))) (q (q (q (q (w 0x3b60f4810d1422 0x7a61a98389078d 0xd2a3e1c2c71875 0xcaa076c0ed15aa) (w 0x30b21a5c3a11a42 0x284408380f71776 0x5440948a94901f 0x434508880f0296)) (q (w 0x1b7c62840ed81da 0x154197480f8dc2 0x8641974861829e 0x2d7e3828b5a958f) (w 0xdcc1d0826514e2 0x2ff61e683cb06ce 0x4a455e8a8702a1 0xafc48a8d1f0266))) (q (q (w 0x1ee43dd8a1114f6 0x30ea5fec2b117fa 0x30b61e683cb0742 0x24625fecbfd01d9) (w 0x2a1c618ca7f057e 0x19e461d4a879432 0x1c143878a7118a3 0x32ce1e6837306ee)) (q (w 0xddc61d87e90cf1 0x1bbc686467986e6 0x282453883b90e5e 0xd9c1e5867904be) (w 0x2e845384679879a 0x32cc33c87e99522 0x19e61e683730796 0x317c03b84d11475)))) (q (q (q (w 0xafc541895b122a 0x29ec5488ae10a6e 0x28444f589391452 0x32ce382871114e2) (w 0x1dc662c2bf1229 0x4ac5ab8b8114f6 0x2b144ad4ccd80a6 0x28a457085371a43)) (q (w 0x29c449c8a831476 0x19f441e4d4b8712 0x34244c3830e907b 0x352c399872f0dde) (w 0xdd41b98cb3199a 0x19e41e583cd06a6 0x54411182b117fa 0x1294063498781da))) (q (q (w 0x151429c80a10892 0x3424187891501be 0x30ec62d82bf0552 0xf2c5388a1114f6) (w 0xac41e6837306ea 0x7ca06fc15100a6 0x13ac684830f0bb2 0x1ccc39786ed0dde)) (q (w 0xf341b9822301be 0x1fa44c340df8562 0x54433c8cb301be 0xdd41a983cb17fa) (w 0x3b415883cd06e6 0x256c5628a3a81bf 0x2b8426885371506 0x284449c8a291522)))))) (q (q (q (q (q (w 0xee2268c38914e2 0x19e612f8a091a1a 0x282c4f4833f1471 0x27846938a308fd3) (w 0x88c31687e9164e 0x12cc064498785de 0x2ca44c38c3118b7 0x1c5461d889b0552)) (q (w 0x2d5c39787130cf2 0xc0418384d10e66 0x37c083810b028a 0xd4c5fe82290466) (w 0xf341b9836706ea 0x37e07682b10796 0x3dc0a78a111529 0xddc62843018296))) (q (q (w 0xf34399862706e6 0xc0439988370562 0xc0607680df0d4e 0x284453d8d1f1989) (w 0x1fa415f890689a3 0x1c4c5438a950102 0x2d5c39787151136 0xc1c18084d10e66)) (q (w 0x37c0a5814f01ee 0xac41e68bfd05de 0x19f469240df81da 0x2a14533863314fa) (w 0x1cbc5488a3d0e2a 0x2b5453a873316ae 0xdcc06f89ed1502 0x88c1e683cb06ee)))) (q (q (q (w 0x2ff407682290562 0xc06040815081bf 0x51455e805918b5 0x134415f89150602) (w 0x1ee43dd8a1114f6 0x37e07682b101be 0x87a076c0a90191 0x1e2c19586970d1e)) (q (w 0xc1e1d683470e3e 0x1d6a1d6c3b31715 0x7b418744d18a6e 0xa9c19546798e1e) (w 0x261e2de85f08fd3 0xc3a543c4130861 0x1c0a14abd9886 0xe241944b8b8012))) (q (q (w 0xa940d64bfd83f2 0xca21d8c3b10652 0x32946384c438536 0x1e345598581012a) (w 0x207204ac71f0656 0x1c7c1984c518ae2 0x307c3c54c5b874a 0x13ac1f881f298e3)) (q (w 0x1ee45ad4ca5861e 0x29f2666c7051967 0x243a686c917057e 0x289a68fca63057e) (w 0x10c2692c909057e 0x2432693c4b10c3a 0xf2a486ca57057e 0x17c1954d4b95c2))))) (q (q (q (q (w 0x353e440877e9a9b 0x65a453c8d5114d 0x33344c94d578626 0x18b459389809ab3) (w 0x1ee4399896f067e 0x265c44d87131336 0xd4c1bb89790e2a 0x2d5c39782330452)) (q (w 0x1c143dc810d0616 0xbbc6ac896b1326 0x37e06f81c3038e 0xba418381330659) (w 0x9e41d282c704ca 0xc1e1508c1e8467 0x6219fc0f91529 0xdac132489b80aa))) (q (q (w 0x15c00c4d5986f6 0x1c9437d82eb0a16 0x358e03e81509abb 0x33dc44d4d658212) (w 0x103c10f489b829e 0xe8444d805519c6 0x33dc6ae832d065e 0x35763928137029e)) (q (w 0x330422484790865 0x2b6c2f1853b0c76 0x2a045088a710b3a 0x2f466380a295b7) (w 0xbec1ff8231039a 0x1ffc41687e309fa 0x1444460884b10f6 0x1abc2cd88bf118a)))) (q (q (q (w 0x16d42dc848d08f6 0x19f456d864f0eca 0x12f4277822314ca 0x6c407785710ee6) (w 0xdf449c8a7b1a5e 0x37c4e8895b06a6 0x2a045378a0f1322 0x16dc29d859a8463)) (q (w 0x1804210840b0b72 0xe401d82310c12 0x1dcc00d84ef02a2 0xb1448a807d1502) (w 0xc8415882c70542 0xb5c37a86e70df2 0x35641d0834b0796 0x2eec08b8a711502))) (q (q (w 0xe1a3ffc12f1422 0x357a6b3c25304ba 0x2a542dc85b719f2 0x28445388d370962) (w 0x1dcc269812909de 0x2fa267cc751025e 0xff465d4be99422 0x9e401d84fd05aa)) (q (w 0x237c1e5815110ee 0x2b1446e8389152a 0x24e46b385370eb6 0x4a408b8cf917d2) (w 0x15c425e8a111776 0x1d441a9812f12b6 0x37c11187ff0e72 0x18043088a648fff))))))) (q (q (q (q (q (q (w 0xc8416382a114f6 0xe841a583cb0df2 0x116c33b4be98c16 0xec2ef8433050e) (w 0x184c0a88a590072 0x2a0467c8a7b152a 0x1ffc3058be91ab2 0x28445dd812914e2)) (q (w 0xff454a8cc88fff 0x21e426e84fd07c2 0x1ff447588d510d2 0x112407780a30ff2) (w 0x153c2a5853b1272 0x29c4537876d0a4a 0x12f44c88a0f1422 0x32ee5f5893897d3))) (q (q (w 0x23d442588030146 0x24545f48a811516 0x99413382cb04fa 0xf1c1c4839b0742) (w 0x29bc2b887ff079a 0x27444c88a0f14e2 0x256c094811701be 0x28445dd801b025e)) (q (w 0x2fa637a878a8fff 0xe941e5834b0542 0x1e342578ab29993 0x307c16a82e9012a) (w 0x9e41198cc904ca 0x2a0c1d283c70796 0x4bc53882230ffe 0x2565088bbb0266)))) (q (q (q (w 0x14a432c868316a5 0x1d6454587790a66 0x235446d88ef19ce 0x29bc43a887911d6) (w 0x1eec53d8991141e 0x2a0c3d98a810e72 0x1a0c65e42338f4e 0x1acc0bc86590cae)) (q (w 0x1fdc15f81b10d6a 0x237c42589151176 0xe5c24684b30c16 0x10b421788dd11ce) (w 0x14dc01d8ce7158a 0x2a5449c815101de 0x8cc27e83fd17d6 0x45c4c88a0f14de))) (q (q (w 0x12f45088bbb0252 0x1eec53d87b31502 0x256c3d38a830ae2 0x28445f54233825e) (w 0x2a04119835f1272 0x274404a82338f66 0x3594514409581be 0x2565088bbb012a)) (q (w 0x1ffe1d08c430795 0x21d61c483a31a41 0x14dc08a82eb065a 0x33b449c835309a6) (w 0x29c43ff8d591502 0x28a243cccf70296 0x53c43c833f867e 0x37c04a8a110296))))) (q (q (q (q (w 0x9e4174838690f3 0x5f404480a291bb 0x2ace0d887f30ffa 0xf8452c86190855) (w 0x21b411c84dd03a6 0x125c65e480d901a 0x67c0b980a5017a 0x1f843fe8ab30336)) (q (w 0xf8421540a58362 0x21b440684dd0c16 0x32f4342829882e7 0x5e40be8193011a) (w 0x1cfc68841938362 0xf941f18bf68533 0xf84215861914b2 0x125e4c88a0f14de))) (q (q (w 0x184c2ff85bf14b1 0x237c40582390c16 0xa6424b84dd10d6 0x29408f819305e2) (w 0x23543f98823110a 0x7e42db848702e6 0xcbc680840b093a 0x12f406682eb08da)) (q (w 0x28a408a89390892 0x151c2a7854b0a76 0x29bc111876d0a4a 0xac44c88a0f1422) (w 0x15c469a8a7b0712 0x9f413383a312b6 0xe6c13282cb122a 0xf3453887ff078e)))) (q (q (q (w 0x52c0728cf710f2 0x37c4e8814f00ce 0x341465d40a5812a 0x2a040b9ca11023f) (w 0xe241d1895b014a 0x37c4e88879078e 0x28440a5814f067e 0x356446e40a5812a)) (q (w 0xf1c1e5832d19da 0x1ffc0528a83074a 0x29604a80df14e2 0xcb419482eb1135) (w 0x64c1c4811e8327 0xe8c4ad833f1422 0x28440a5814f0326 0x1ecc3d38a811506))) (q (q (w 0x37c4e88095014a 0x331c11680bc812b 0x13f43c085f107fe 0x21ec47887e31146) (w 0x1444460884b11d6 0x112445f88c51172 0x16e4246847b0d5e 0x1b6432787650b6a)) (q (w 0xec1188adb0daa 0x2a5469781510072 0x28445388a6f0446 0x15c400d8991141e) (w 0x19f43088a81097a 0x256c0d88a6514f6 0x356416382c5122a 0x2961588a711502)))))) (q (q (q (q (q (w 0x33e46b38b0d05a9 0x88c49c80a50ea2 0x2a0c37586e90dbe 0x4bc08b87230e3e) (w 0x9e45088bbb0252 0x25419383c70796 0x28445f580df09a6 0x2f601884ea814b)) (q (w 0x1b7c08fc1091595 0x8cc05241938dda 0x28445dd81931452 0x29604a80df13a2) (w 0x14dc10f88750651 0x24e408a8a81001e 0x29c41a98ced1ab2 0x8b626987ff1506))) (q (q (w 0x29642ee84270bc5 0x9f43b48a81044e 0x29ec13288bd0c22 0xf1c69a82b10736) (w 0xcfa113ca71079a 0x88c3ff8227045a 0x1bac37486df1422 0x1c8c532871f1506)) (q (w 0x53c0a58cf7012a 0x87a113c0df014a 0x226c02a80f51ace 0x53c0a583bd0652) (w 0x2f7c02a821e845b 0x256c0b9833e8463 0x8c419483890746 0x89c3d98a81045a)))) (q (q (q (w 0x88c052814b029e 0x2a0c06f89d11422 0x25604a87230e3e 0x284404a8d5d1475) (w 0x2c9c43e40958446 0x347c686890d1862 0x1bfc06f8621161a 0x182c39787030e02)) (q (w 0xf341a982290e66 0x296319810d0562 0xf2c1d287330e32 0x5ce04a810d0562) (w 0x52a113c84b1005 0x1ee40b94229825e 0xcd44f54095812a 0x2ca2116c9d102e7))) (q (q (w 0x37c11682318f72 0x3241548d588467 0x188404084b3161a 0x1ee439983cd0796) (w 0xac44e6823989a6 0x8cc4e782bf1202 0x37c04a822d021a 0x3242448b928533)) (q (w 0x20425985b90b6e 0x240414c89c1067f 0x26fc11989cf057e 0x1ee408682b1139a) (w 0xa6606f8095045a 0x240c15889e70471 0x43411989e9057e 0xcd404a80df045a))))) (q (q (q (q (w 0x17543b342398532 0x125e39c877a877b 0x276411c833f13b5 0x240c3dc82b113ce) (w 0x43411989e9057e 0xcd404a80df045a 0x29439940958532 0x25ac3dc87191a7a)) (q (w 0x7144b383351326 0x25606f8095038e 0x307a052c4131a4d 0x37e3c8878d0d2e) (w 0x1d2c3048a030891 0x4363c4864d0de2 0xfa421a8c07109d 0x30b43e18d34845b))) (q (q (w 0xdcc16683cc8467 0x1bd432387688473 0xddc1e3830d0622 0x1e3c37487908533) (w 0xb8c17381428623 0xfa62b88a8a867f 0x144601a828103e5 0x1b8436f83a90f19)) (q (w 0x179624585e48f1f 0x35423c8c05b190d 0x70c28847c3838a 0x8760e2821c8a23) (w 0x1a923a7c64d0e9d 0x192434f46a58c92 0x10761ed841c8d3f 0xfea350c6490d41)))) (q (q (q (w 0x71410d43fb87b2 0x8860e282208437 0x1a8a10fc1c5043d 0x191c33a46a38c92) (w 0x19de32386768ceb 0x7ba0f9c1c303e5 0x70c0fa41ef8386 0x7de0e181f683eb)) (q (w 0xcc20f8c1c303e1 0x1bfc3e047e18e32 0x1f8e3828c0a8f83 0x22f23fec71717a1) (w 0x192467e48038386 0x1dc60818770901b 0x197a330c63f0cc1 0x6f4104465f8c7e))) (q (q (w 0x10161e984048413 0xf9a203c3d3080d 0x190434643e787a2 0x1a2e320868a8d1b) (w 0x2efa411c0751755 0x1c3443f486b9336 0x21d63838c4690db 0x317243cc7191935)) (q (w 0x1c64633487d8e1a 0x221638a8ce890ff 0x32d244dc7111a91 0x1c1456c43818702) (w 0x22f61ec8bac9147 0x307245fc7231825 0x98467948c184b2 0x23763068d0684c3)))))))) (q (q (q (q (q (q (q (w 0x340a508c60d164d 0x14cc6954a958dda 0x2b663908cca9567 0x33fa2fdc71f0bf5) (w 0x1c143604adb8c82 0x18f6189863c8d83 0x76a228c61108a1 0x1f2400241db8376)) (q (w 0x163e380048f93 0x342014c7cf0051 0x1f9c06847c78fca 0x3463f580d08f9f) (w 0x9423f2c81504a1 0x206c12847e7902e 0x9d6410827484a3 0x10d23f5c85d0869))) (q (q (w 0x218c21a481590be 0x10d64328434902f 0x144a40dc8830a25 0x232436e4513910e) (w 0x217646586dc9043 0x1b7242fc8d10db9 0x233436e4863919e 0x1fe647587f88dbb)) (q (w 0xa23e3c8eb0f8d 0x237c40d402991be 0x208646f88209037 0x21723e7c8d50f9d) (w 0x224c400485d91aa 0x34644980d09003 0x1fda289c8930a25 0x235c3f247f79096)))) (q (q (q (w 0x1fae46b87ea8fcb 0x20523f3c8d90fcd 0x234c403481591b2 0x212e469884e900f) (w 0x2142427c8d310b1 0x22d40024851916a 0x94645a8250800b 0x1f22429c88910a5)) (q (w 0x222440b47c99112 0x1f7e42487de902f 0x6241fc849107d 0x10fc00c48499412) (w 0xf761ee8018887f 0x621ecc3d90031 0x281c00c485992da 0xf3e1e7801890cb))) (q (q (w 0x621edc3db0031 0x10e400c43df87be 0x111622280188873 0x62441c9a30031) (w 0x27cc00c488793fe 0x224e50a80189113 0x6245aca190031 0x27dc00c48c9941a)) (q (w 0x23364ec80189197 0x62467ca030031 0x26fc00c48d193f6 0x66483801891a7) (w 0x112200bc0170891 0x3422448d592e2 0x4e0098448801b 0x2122224c98b11a9))))) (q (q (q (q (w 0x6e442c48499316 0x21664c488648373 0xf7a1e7c96f079d 0x1c1462043df8392) (w 0x220e4b1888290cb 0x2222443c981110d 0x265c449488992ea 0x22d64cd88b49127)) (q (w 0x232a464c98f1191 0x25ac46648cb92f2 0x233e4c288ce919b 0x234a468c97d11a1) (w 0x23f400c48d392ce 0xe0638583808033 0x1b0245fc8bf0651 0x1c9431e46c18c5e))) (q (q (w 0x23560e98c9e8c7b 0xbd246bc1d30ba1 0x29246cc1d316ea 0xb6c5fc40a580e6) (w 0xbf417b81d105ba 0x2af401781f291bf 0x2a6446c48eb861e 0x5c5c048d996fe)) (q (w 0x23f6538800d0026 0x18a425883f50865 0x4cc09483d8920f 0x4cc0948b8092db) (w 0x34c464e82f492e3 0x1d6447388e10fae 0x26260e986130ca2 0x262e10887230c09)))) (q (q (q (w 0x268e47a8c2f062d 0x26fe2bb85810025 0x19d44ecc2870ed5 0x22a40ba875693e7) (w 0x23b41138aa50336 0x15c41ca8d0b11ea 0x7da4fbc6510e72 0x208c4fdc24b04ee)) (q (w 0x2dc2411c2130c4a 0x42444149ff875a 0x18dc2184a0381f2 0x11545aa4a078962) (w 0x172c2e6863f04da 0x273c33e89c89413 0x27ce4f98766941b 0x27ca50ac4cb07b1))) (q (q (w 0x1d1450cc4e508c2 0x2c362a38709156e 0x2c9e1f28089163d 0x1f1e16e81550f8d) (w 0x29c0cd8cdd033d 0x324c55a40a7833e 0x4a4441419f85b2 0x9e41834b538266)) (q (w 0xf1c3c683078622 0x1c742c783ab0796 0x20b444e85ca96eb 0x262417a8b938da2) (w 0x2eae32881d30c26 0xf1c16282cb18c1 0xe841e54bad879a 0x2eb46ac82c51777)))))) (q (q (q (q (q (w 0x262436a8baa977f 0xa7415480c29313 0x2eae01c830a8187 0x994130c26105ca) (w 0xf341e38381053a 0x21341f34bdf8532 0xc24288818c909b 0x172c36887568a23)) (q (w 0x2fda5f5ca99154a 0x19d25fbc4c1097e 0x1dac18584650506 0x301e37486ef0ed2) (w 0x1db43b5827d16ed 0x302e38b8cce96ef 0x304e0fe820317f1 0x2f7a60ec7450f19))) (q (q (w 0xc325efc3770e16 0x992130c2e504c2 0xf0a616c2cb058a 0x8042f84c318712) (w 0x10d2620c5bd0cfa 0x1aaa621c48f0926 0x1bcc2854c478ca6 0x3186100898698bb)) (q (w 0x319e0de81bb046d 0x1d1c2c484cd1819 0x133c09c80e2981b 0x326e1d1832c990f) (w 0x307264ec61314b1 0x119433a4c9f8e3a 0x32ee2c388fc996b 0x1e6c2c783ab193d)))) (q (q (q (w 0x332613b81f2998f 0x282665c2cb0141 0x8042fa446388c6 0xe542b5877e99bb) (w 0x33ce206842c99cf 0x2a7267cc4650ed5 0x15445904cfd8812 0x340e08984e899ff)) (q (w 0x341e2c6858911f9 0xc62688c1591885 0x4c45a4d1f83fe 0x32a690ca79001a) (w 0x3072049c09300f2 0x1bc0764d278f36 0x34ae1d583c881db 0x16f469bc67d0bdd))) (q (q (w 0x35461c7877c9a93 0x6ec0e085cb12fd 0x357e20789309abb 0x17226b4c13d1649) (w 0x27f45098d6b8ca2 0x29ca6b6c3d107ae 0x35be31f86450eb2 0x287c6b8c7391151)) (q (w 0x210c1b14d739456 0xf0c1d287bc86c7 0x14ac5f54843879a 0x9444234d758ca2) (w 0x141a1ccc33b0732 0x1cf43ad48478b1a 0x10ca1acc3591aef 0x3b45c04d7987e6))))) (q (q (q (q (w 0x1c4456640ed8126 0x4e409e8b80959b 0x35ee3cd8b22827b 0x22bc32f4d7d8cd6) (w 0x34aa6bfc63f0fd6 0x1fac4334d2b8f4a 0xe3418a449b8936 0x197e136865e8fd7)) (q (w 0x21523f5c2df0fd5 0xf4401283e70f96 0x219e3cb8bdc90ab 0xc526c0c6430b95) (w 0x6ec11d4d83851e 0x1342fa4d85837a 0xa441468986809b 0x12e025804c9b0f))) (q (q (w 0x1b32026c44d07cd 0x16f42e44d898d1e 0x363620785fe9b17 0x1d626c0c63f1b01) (w 0xf41ec4c37986e 0x364633581f29b1f 0x221a011c0230475 0x364e00680170026)) (q (w 0x33aa6cac4c71631 0x363a675c377132e 0x1d043bd4d8f8386 0x13ac22f855a9b2f) (w 0x366e00b83da9b33 0xeac06f82cd0791 0x22dc3454d9d8f4a 0x1a4c10b86008d17)))) (q (q (q (w 0x3400988ca9b3f 0x32926d0ca37002e 0x1c4417380ff157a 0x50428540ff959a) (w 0x10b26d1c7250822 0x14c47e84a907d6 0x33f4282850b0b0e 0x369620884c70e3a)) (q (w 0x369e2ab854311f9 0x141a6d4cd4f18c1 0x37a09ec13d1a0e 0x31c26d5c7a51522) (w 0x1e9416682c71522 0x173461f823a98e3 0x23f261fc5bd0402 0x2f142e44dad8e8e))) (q (q (w 0x36be32d844d0eae 0x183c63084770be9 0x141a6d8c2010b7a 0x103c2184db387fa) (w 0x12a447e4db58c3a 0xd1c1304db7893e 0x36ee3a487689b73 0x36f64ae856b1509)) (q (w 0x22b26dfc0131b1d 0x158440b4dc1985e 0x158461c48178ace 0x1f644044dc38ace) (w 0x29e400b8d208fb3 0x285c2c789489a43 0x371e32886b49b8b 0x2ac65682ab1875))))))) (q (q (q (q (q (w 0xb1c13240ab9a66 0x1e2453c4d33859a 0x70c1854dc98c9a 0x19246e44dcb838e) (w 0x373637a830e9b93 0x247e48f83751b95 0x366e20484111b35 0x29b400b80131191)) (q (w 0x30f661e85aa9b9f 0xfbc2194dd18d6a 0x1cec3ab4dd38956 0x31661f08c589bab) (w 0x14126ebc40f0a0d 0x10ba6ecc4090b1a 0x86a6edcb7b07f6 0x377630285ff054e))) (q (q (w 0x12e26e9c0791ba5 0x10aa6efc43116f6 0x10aa6f0c4310062 0xd4c3af4de387f6) (w 0x14045dc8a949bcb 0x2eac18645018626 0x2ee615586a09757 0x10b264fcc9f17ba)) (q (w 0x12ac2164de780a6 0x37ae03c83ef1bd3 0xc6a3eec3530fb9 0x8943564ded9b82) (w 0x37be1bf85cb130e 0x1de26f8c4cf07b9 0x1a5c3c54df38e72 0x19a42a88ab69beb)))) (q (q (q (w 0x1c4c3ce872a8cd3 0x2eac6c8830a9bef 0x364637486ef0ed2 0x10126fcc47d0d45) (w 0x11bc2f74dfb809e 0x82c1954dfd88e6 0x38062c385049bff 0x380e347861d0bfd)) (q (w 0x7ca702c0db02d9 0x1edc3994e0787e2 0x282705c6331c13 0x383606380c90056) (w 0x383e39984290b71 0x26944db85371241 0x220c50187ab01ea 0x52c0a780731c1e))) (q (q (w 0x27ca708c52519ee 0x1bfc397862d0dd2 0x26dc3d687331a5e 0x54408489a50a6e) (w 0x220c639807d1242 0x14947088127025a 0x12742db4e118462 0x2b4270ac5831c27)) (q (w 0x2bf270bc67d0e72 0x194470b89b90e26 0x16d429d8519136e 0x1234253800d0af2) (w 0x26ac70a841d085a 0x182c310862d135a 0x54401d87b90e66 0x4b4098888300fa))))) (q (q (w 0x8c44d989b1024e 0xaa405a4afd9c22 0x15e4708c1a9034e 0x127425380171c33) (w 0x38662208e189c37 0x38542d987ab0ab9 0x23b270ec0170b06 0x2a2c2de8e1f9042)) (w 0xb644d689ab0e72 0x267c310862d136e 0x1ee41d187331a5e 0xe218712))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372529668),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,657604719426961424),(17,732891937394475107831146151941),(20,126033025614159698469126149),(37,13208337187768711176199),(38,1459212464192790532),(73,936845490053587077),(74,15099961385),(75,7674638263315883761806),(81,3189150858733221330172583010611119795462086660),(82,132506655137927),(83,26125523834744210752942738446213621525698821931025),(85,9445786907568770375825),(94,9002970490149545255045),(97,860283745827127432),(104,129660319644891343849947155),(111,633902378211998707192077582498),(118,74961075454362628134158481),(125,1098981675319402643),(127,7859258830839094722707),(134,42540468488704677714836320578067284070),(143,134154714497157),(158,9150553446643297149060),(177,9224371956933029240979),(185,1116992766971650089),(189,1153045214095081631),(197,8117414171977157157004),(200,2535603289261842429467073706270749),(201,16577634437),(203,118209782243382),(207,215420307399721715249061290004),(220,80273342496803),(237,231981141728482844655400983932343267865469223761395716),(244,17180385341),(247,810742502202318980),(248,1026919682631073957),(249,1026915284316102788),(250,1026919682362613892),(251,1026919682631049348),(260,10846928735012546469894),(269,819750800968704134),(270,1035927981531660455),(271,1035923583082487942),(272,1035927981531652230),(275,3547423),(276,12282224788),(278,262473514794756239832709087236),(280,16712081633),(281,9445818461904629571746),(284,140753663074477),(296,14794766160564486242338),(304,9003038032051945513128),(314,126941195826498353548787724),(332,9445872510597581783188),(343,1013430327111630998),(384,1212561),(387,633902378396380561943999946914),(388,103366241058964),(392,1153061708313116862),(402,314474553079800153584981114928),(404,104465886920854),(408,1107989974220185750),(415,7896021713497137275014),(421,1153056756819443887),(428,1711436584052023325),(433,14314948152665208881180),(438,8633927506343123763357),(439,9335106447525834768546),(440,9335106447525364908189),(447,3481969),(448,1153060604975915181),(449,309521886228293921513503588400),(450,107598235323386771133603881),(460,311992928758700115104102629406),(462,8744810638266372210847),(467,3383655),(470,9408893424920318804130),(472,999899734335545494),(478,633901773896676369315980345541),(487,80273342496835),(492,887298196832829572),(493,896305396087570564),(494,950348591616016516),(495,124804368744580),(499,1459212463857246212),(500,14093884498192089202719),(509,1026937276964839556),(514,1468220762757849094),(515,1468229558850871302),(526,1035945575865442438),(538,15053020595190753755202),(540,923326993851793540),(543,932334193106534532),(546,986377388634980484),(548,119860593524899),(552,1416267480067650669641118391654492923136122914),(561,887303695062114436),(568,279807698323500495343442067494),(587,1720444885033402430),(589,277330608654923736974124138512),(616,14020088513048594579485),(627,120960574849172),(630,1130537661654278292),(640,69521167678161807717236870),(643,122060220711062),(646,122060220784790),(648,68916889132202542184505492),(649,129661795582611912733114394),(751,1062977070777794724),(754,131401304367238),(765,77380661420841874503426226),(798,8486470663287281696936),(815,13429788193594314162225),(816,13429788191944442740780),(820,9445881522748665798861),(826,1080994217999302828),(827,1135039063399170220),(828,1031423832416747653),(837,15053047628335000698926),(838,13503584176538181550126),(847,1144046262788341966),(848,1080995317645164718),(849,1144046262788145326),(850,1144045712428351662),(863,314292731255246468189317730161955249549109068986220561),(864,5213203265182545509298726564601992),(877,1099006416478945428),(878,1909593318791725106),(921,17181909224),(922,2271904730338006202848682145497134),(935,1144052860663316666),(950,1153060608667254972),(952,134152566751389),(955,1121523314164293729),(967,1153061708782878895),(968,113260906021007),(991,14351864145614343290884),(992,1121531005711491109),(993,105014636109975),(994,14647012050793696116740),(995,1022563257384520706310814203923),(996,14942159955973048942596),(997,15089733908562725355524),(998,75566940623001156505264311),(999,127242468005662085500534803),(1000,126035128795207673676472340),(1001,1153054010859249871),(1002,3514653),(1003,3547445),(1004,10957645233750387605542),(1006,9445872513900344090685),(1007,3350797),(1008,1121500773102297238),(1009,1121496924677243028),(1010,14352044302795457003554),(1011,14499618255385133416482),(1012,9076874549041927962799),(1013,11437553315291949621286),(1016,1153045213625295005),(1018,1153054010859167901),(1019,3547421),(1020,3383583),(1022,136904768676053),(1023,140749770711190),(1024,3514655),(1025,1053947328648847525),(1026,1071984270166614182),(1027,3252519),(1030,1144046262788087982),(1031,1153061708783009975),(1033,3547433),(1034,14499618272979467206722),(1035,122408425186410819356295234),(1036,14610298719827390726178),(1037,126035018123768025208995866),(1038,314474553079809160784370073648),(1039,15089914065743839068194),(1040,1878068121400131634),(1041,69823878608783297181966468),(1044,9371909852130196578344),(1045,3514711),(1048,943342954769967026144683524116),(1049,2548009),(1051,136904970150000),(1054,2576175538829575279709225532833823),(1055,3350841),(1056,9445881521099733975151),(1057,76171477301769266433286320),(1059,968387732626989206),(1060,129202415255684),(1061,3252549),(1062,1747442840008957956),(1063,3252551),(1064,3285317),(1065,3318085),(1066,25390246427773483916345350),(1068,80273342496875),(1070,1896082519909613618),(1071,1945622115810689074),(1072,1107986125593690247),(1073,1927607717301207090),(1074,1121499673590669445),(1075,9408979023553701462238),(1077,1143997327339405366),(1078,1044961022799683748),(1080,3514709),(1082,9335097462319832473764),(1084,1121500773102272671),(1086,8560320698775009263749),(1087,1121531010141839510),(1088,3137895),(1089,756685010740740136),(1090,16712106215),(1091,1026900988382969956),(1092,954843394345042004),(1096,3514721),(1097,1134987379439861884),(1100,1121524412534521910),(1101,117112082825397),(1102,3481957),(1105,1121523862711795808),(1107,3449191),(1108,14020088513050473963580),(1113,3449175),(1114,1143994578694602878),(1118,9445786931761113522373),(1119,8634116662475879710870),(1120,633898146676441616215547707565),(1123,74357424264358147099336872),(1124,1080944183911415920),(1125,963850593599782998),(1126,819735405523927094),(1127,1035908187637710950),(1128,1008886589873487968),(1129,810728206269186100),(1130,7221300422609028972431230869250068),(1131,107598382910851808959569961),(1132,1032473428561865710277509947433),(1134,38388006967746293204910118),(1135,3434459051264638490172088500874364156452700166),(1140,633902378359595184375953981602),(1141,73752887527039391577047177),(1150,136354073264332),(1155,1085493419378278533),(1158,8855464055267173736489),(1167,134152566628380),(1184,711649014467035166),(1189,118207634505758),(1206,887309742778802308),(1208,136351724003460),(1219,13208364209916567396390),(1220,37783101282014371540017193),(1221,8560329705973257527465),(1233,14130485214428430483478),(1247,9408893443614701092999),(1260,77380587633871627382128813),(1273,633901773896676373164203933900),(1275,21104030014090973406573326401458642966),(1277,574473093641759578005508784260),(1279,77077654900915705845399702),(1281,959359089606967336),(1283,1085491218543353992),(1284,3969674219586581375372662935562599130225475618),(1286,8855473082259450224692),(1288,38388006967746293205008422),(1290,7859263343234412232836),(1292,42540427933790804778730348264128422098),(1347,1044962121102721159),(1348,846776247090651269),(1349,1720444885033271358),(1350,14093884498192558907423),(1351,779213455781740692),(1352,1148546560659128482),(1353,1720444882952806462),(1354,69521019978091384634785926),(1355,140202833838288),(1356,3416421),(1357,13171484235866900856880),(1358,1148536116574019782),(1359,3383639),(1360,3383607),(1361,14093884498192760234015),(1362,3416445),(1363,3121505),(1364,14093884496544566927422),(1365,1153061708313116883),(1366,945879886450947030959788580886),(1367,103670074928321627548999702),(1368,1153045214564933789),(1369,309521885785468468857410125844),(1370,93694961032856553415680031),(1371,9445881522748330311893),(1372,1148539965200285846),(1373,140202162667679),(1374,1098977826827509908),(1375,3383679),(1376,3137917),(1377,38388007008273741445054524),(1378,38388006873161902319960095),(1379,9076838516396282527879),(1380,123709488226454),(1381,1098995421160833157),(1382,117112082702469),(1383,3121521),(1384,309521886228302930912586989648),(1385,17181909223),(1386,16443154556),(1387,141303955292256),(1388,8597223188074167984306),(1389,2576140873485644109582156943425570),(1390,9445872512251077689564),(1391,9445818461904964960415),(1392,1053947327709200543),(1393,13208364209916567396422),(1394,1148557009576755388),(1395,120960574963893),(1396,810716109090488360),(1397,1866130252360779871084523250941964),(1398,1153045214363574429),(1399,141303955308668),(1400,139104932954332),(1401,1148505326489878670),(1402,2576175533993503016825790451154975),(1403,1860053722890649650),(1404,140202833854684),(1405,3449141),(1406,9187491950993163345960),(1407,17248010364),(1408,2548021),(1409,17181909161),(1410,140749702610984),(1411,140748091883550),(1412,3416405),(1413,9003074083391570215081),(1414,633902378470248623925267964114),(1415,9076843046387410722982),(1416,15827743316089871400992),(1417,14130642861308592652320),(1418,968378385771675798),(1419,15348127970173423058976),(1420,1108012516356276374),(1421,140754468937974),(1422,3449173),(1423,1866192158128120523177374324523020),(1424,1098999269653364941),(1425,9445881522748867313852),(1426,122060220317831),(1427,16783369638942690720659733891573227525),(1428,17181909233),(1429,81919253839900),(1430,8633913993345218453666),(1431,120960574922900),(1432,140753663131817),(1433,9187541525778134745284),(1434,140753663434972),(1435,136905774579798),(1436,756686656652083240),(1437,3137905),(1438,3023207),(1439,136905640345652),(1440,819737051435286580),(1441,136905574121655),(1442,136905573720233),(1443,136349441753140),(1444,9445872508951536042172),(1445,16980549716),(1446,1134989028035821620),(1447,1143996227424780340),(1448,1080945831702069300),(1449,824251100920053800),(1450,2150158270771006118241827568320546),(1451,140754200461527),(1452,16980549684),(1453,140754200461495),(1454,732891939054749636707565772838),(1455,140754199961781),(1456,136905708437673),(1457,1153054008510218409),(1458,968383332164452484),(1459,16711999713),(1460,140754602557599),(1461,7748722306208515335563014614532116),(1462,1108020212937572502),(1463,1098999269787607188),(1464,1148522370866495638),(1465,8560185559446818193543),(1466,1153061706769121439),(1467,5192923329947815094563755007525026),(1468,1108020210789826710),(1469,127557107761288),(1470,74357498236005665354096775),(1471,3416373),(1472,136349240836228),(1473,9445872513898734313660),(1474,9445872508949925167261),(1475,11400502215452968648724),(1476,3481959),(1477,963870386419851397),(1478,127554691555464),(1479,1153060607593250925),(1480,1013430327111237767),(1481,11400641839687277518884),(1482,2941285),(1483,1720444882952871998),(1484,116010759012502),(1485,7010478902823754031246),(1486,1148518522240155798),(1487,14905446625006743552034),(1488,140754603155700),(1489,86321730314376),(1490,1153061707440586911),(1491,1153045214564933787),(1492,314473646385444452012183240752),(1493,1098981675319574661),(1494,9445786911418470383761),(1495,1153051811836035277),(1496,12147990664),(1497,83021986971678),(1498,703187724824897537175839735820),(1499,954846142989500446),(1500,1080995317645164735),(1501,140749770719407),(1502,132502493905032),(1503,9445872505100157862033),(1504,140754468339869),(1505,3121461),(1506,3121509),(1507,309521885637763895933809229853),(1508,14020088513049399885853),(1509,77682671352606235182931997),(1510,117111746961556),(1511,10067542161),(1512,136905708339413),(1513,106389051217826614903808017),(1514,1711489362825265212),(1515,1228945),(1516,1724947384947802172),(1517,4686035996358868451388),(1518,9445881522749001547998),(1519,77380587561805233492656290),(1520,1157562007659987028),(1521,2531625),(1522,10537205893),(1523,10067443733),(1524,9445881518900173586611),(1525,126035128867289459990429732),(1526,3449143),(1527,12618253041643951898694),(1528,3137847),(1529,314473645684251975838515740710),(1530,2941225),(1531,2150145892881844370974053398265860),(1532,2150098843603384418178676142686212),(1533,5111771407403575510474127448834244),(1534,100615380787239),(1535,1878069772278267964),(1536,3449129),(1537,1589839396126556220),(1538,11363464596172743024676),(1539,633901773785995908721946362037),(1540,13134635782615975370788),(1541,140754200223957),(1542,1139531116677685405),(1543,76473561146694288360972484),(1544,11437260579666835972134),(1545,17614360195764927671581866039235985412),(1546,314474552489270129104798400543),(1547,9445818461904629416093),(1548,140750240481341),(1549,1121524414547886164),(1550,9445881522749001416894),(1551,1148555905367113890),(1552,9445786904819991306397),(1553,1153058410315186357),(1554,2535603290470436149136084938752020),(1555,140750106255527),(1556,5192920853161189796119410466226348),(1557,8191210155471250104470),(1558,1053944579265675409),(1559,3547447),(1560,12617908287),(1561,77682671415701714238283816),(1562,11437427216151650689062),(1563,940942028867007175288410374204),(1564,14610298737421724516418),(1565,1053946228801650850),(1566,13614134027244725207072),(1567,2109625644955752467122372967956488),(1568,886403455692537632955302338601),(1569,123314603042287727034376258),(1570,8117414155483744444549),(1571,111225344864159682825683021),(1572,1720444882952634419),(1573,3481897),(1574,12752126013),(1575,12751183921),(1576,2576175538829796645141711352627231),(1577,9445881522749001547966),(1578,11437233557519181594646),(1579,1098995421160382485),(1580,127552476291141),(1581,140200014946454),(1582,1130538760830238870),(1583,38388006873161902185701407),(1584,108202919607636520111366185),(1585,15385147574504980783196),(1586,77078245480485829779841183),(1587,10920940896786848227363),(1588,1711436584052031539),(1589,940927521757099717952000139284),(1590,63475173286816934754680979),(1591,129359674799147903906914324),(1592,77078097884015242771832994),(1593,1286277),(1594,9335151496718194024596),(1595,1228821),(1596,1114135),(1597,14020088513050473963612),(1598,1108007568553975958),(1599,136904768807125),(1600,314474552489270129104999727135),(1601,14020088513050473570349),(1602,936835043887792261),(1603,7932901679850289528979),(1604,1384596),(1605,136905708339381),(1606,9371765743541136334889),(1607,314473646385444452012183502896),(1608,314473646385435442613234032681),(1609,11474145060614866092052),(1610,1013430876867526815),(1611,120960574455877),(1612,130870057148278909912268836),(1613,1107986125593763990),(1614,1117018059497611305),(1615,5192928284428498142170624588177614),(1616,8356662278590716477052135865229353),(1617,9445818464106941358256),(1618,40545774544675038890379295277219741828),(1619,25942836127355921462632720756362311845709443399697),(1620,21103725755664602793293956060455157782),(1621,9187582030679942570025),(1622,9445786912517847793809),(1623,9445872513349582291125),(1624,9445881512299748147345),(1625,136905574064311),(1626,1080994217999442092),(1627,8412535051706494820393),(1628,14093884496544566927454),(1629,9408956492909435797708),(1630,17613853160286055090968586459025743899),(1631,14130714927699528908848),(1632,614087781132905173920030982280),(1633,9372081014208897974367),(1634,1116971880008785961),(1635,140204712845471),(1636,1026918033095172228),(1637,7527068804979180544132),(1638,136904298651829),(1639,140754200477909),(1640,136905708282069),(1641,9187586568372283572449),(1642,9445813961054250926224),(1643,136905574064343),(1644,1607853794636169276),(1645,9076811512392852299974),(1646,108202698242201285109932073),(1647,1108009218089869510),(1648,1108003719121911955),(1649,118210789040275),(1650,1153024870847979668),(1651,14093884489946423025695),(1652,136905708437735),(1653,103915996954748),(1654,1053946228331790493),(1655,77380661420849020926410911),(1656,1121522215256899720),(1657,936862535100989575),(1658,9445881518900643741886),(1659,1228933),(1660,77380587633871627382005948),(1661,136905708339429),(1662,140202162667727),(1663,1139544860439232717),(1664,74357424232830200257462422),(1665,9003002017000365400197),(1666,314474552120465855868293079069),(1667,1117015317564457119),(1668,134152566751365),(1669,14093884498192089145375),(1670,9298239956233342033961),(1671,16711999717),(1672,8275502924778873281878434290835483),(1673,140754200436967),(1674,140753663148207),(1675,136905372786913),(1676,16712007905),(1677,9445786908669221552285),(1678,13208422760010325221446),(1679,93693817303195486557224967),(1680,1144034165945630846),(1681,108505778278851482113851423),(1682,8855391997672062066729),(1683,1148557009710989502),(1684,140753394696365),(1685,1148550408748531871),(1686,140752589652173),(1687,140754468741325),(1688,3449189),(1689,1085496165540438178),(1690,9445818461904965132450),(1691,108203546837467972772839494),(1692,75564874335441879278280861),(1693,114362497957957),(1694,140200014921894),(1695,103366240837765),(1696,8117414171977157157012),(1697,1099004217455689876),(1698,9150625492690382504068),(1699,1368199),(1700,108203546837467972772864070),(1701,9445786904820662419615),(1702,9076653868811560345735),(1703,1616862092597116990),(1704,14093884496543291498527),(1705,77380587633871627650638012),(1706,8855473099851636269140),(1707,14429905059),(1708,1139539361270186146),(1709,76773726359070265446875294),(1710,1603406818918072355),(1711,968383331761438748),(1712,124807187701924),(1713,1212549),(1714,1745029),(1715,1135011022027219100),(1716,122060220391559),(1717,107599010140684363213062212),(1718,13135216812939207835715),(1719,208924121587772),(1720,14020097521898996146236),(1721,940910600596194861120471334972),(1722,1032479775865302696979031826468),(1723,1711436584052031547),(1724,1044952225498071173),(1725,1148557009576886460),(1726,9408979022454189424813),(1727,307042983687519092713074475052),(1728,1603340298196131876),(1729,93693817303195487094300710),(1730,10920940896786378416136),(1731,13208337187768912715823),(1732,77380661380308928101482672),(1733,13134568226422474448964),(1734,9076870068535266394327),(1735,108312969494662),(1736,5192923330854878488753784225177768),(1737,8634103167071704154212),(1738,1108012516356300950),(1739,1720444884026376251),(1740,5111771402567392553610502351323284),(1741,70730204196258027511496836),(1742,77078097884006443591680159),(1743,74357830281905344559374511),(1744,981902380337037398),(1745,118211594346631),(1746,9408956502805040504967),(1747,1139547059999326365),(1748,2576138397908276721676565002772521),(1749,77078097884013042943230114),(1750,1139548711078707404),(1751,309521885896220999690805190733),(1752,13208332683068297371689),(1753,122060220317767),(1754,1085494518219407496),(1755,136355616866513),(1756,9261364528668149719208),(1757,9445872510601272983739),(1758,9372080983420290474079),(1759,70730204155725630730969234),(1760,2941239),(1761,119688342092277903713206338),(1762,1004420922859872286),(1763,111225787599528250737033264),(1764,1153056760309465214),(1765,134153036538019),(1766,1130537659036631188),(1767,8855419053362740494448),(1768,2292179711696774801765023678332960),(1769,127557107327109),(1770,1711436585126035547),(1771,127008492937366),(1772,1108003719927685279),(1773,8560316187477793636484),(1774,609136625549358428175966994566),(1775,72544109475047531231707272),(1776,127557309087877),(1777,70126110207823587592159364),(1778,1711471770639106140),(1779,936857587298787463),(1780,923346788416626824),(1781,112713230590085),(1782,13245041498890371907606),(1783,578539513939224389471367449420518606520361),(1784,968389929234120836),(1785,1720444885033402462),(1786,77380661420849022000152751),(1787,1148554810553671912),(1788,1144046262788169902),(1789,1468220762757849127),(1790,13208337187768711651407),(1791,9076653868811560542377),(1792,9408947483511157833926),(1793,9408947495606859612358),(1794,981886983952621719),(1795,7859200279096136605828),(1796,16712081640),(1797,2040049),(1798,62871669684270893469147278),(1799,1153058408905801865),(1800,67102983763327300746215558),(1801,140752589668559),(1802,140752589545631),(1803,314474553079800153585719410768),(1804,68010157743384189075587206),(1805,4746640983444410133443991275962502),(1806,41376968009791672992956667538854609043),(1807,1724945734069534770),(1808,338958626149003072992797041188509703381032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d414f87b90795 0x26e425e8e21034a 0x157c2bf8585134e 0x386470e84371c22) (w 0x3dc4d28e1b133a 0x220c50180d501ea 0x52c0a780730102 0x2bf64d88afd19ee)) (q (w 0x28c653808f02f9 0x23e0d882270fee 0x1f2c3f981550f9d 0x1cfc1f18435194e) (w 0x23c439885f09ba 0x12f46548b27040e 0x11b416c839501de 0x267c09089a50cfa))) (q (q (w 0x151c29d89b90b36 0x1c4c38c89a70a4a 0x19d43978b5715e2 0x359c0d88d2f0dfe) (w 0x26bc4d089611242 0xbbc4a182311366 0x26b42de860b06a6 0x1ccc31689ab0c42)) (q (w 0x323a047c28b0abe 0x1cba3e5c67d0e72 0x1f2c4dc871319ea 0x23c1be89b70ca2) (w 0x26cc47f82d50542 0x9e4158860b0462 0x18844d683c70796 0x1ee4399862d1356)))) (q (q (q (w 0x1a843c547cf8abe 0x26e42c087f38e26 0xd1c4db86510f96 0x1f3c1628c2d1ab2) (w 0x26cc4b189b10abe 0xac430583c70462 0x26ac31089ad0796 0xd1e3dc87330c5a)) (q (w 0x151c29d800d0229 0x53c0c180d31ace 0x129c21482d502a2 0x16dc2da84b3093a) (w 0x1ccc1e58279068e 0x8c44d887b9078e 0x1eac58d418385de 0x23b455288a8868f))) (q (q (w 0x60e57e81828f9f 0x19443e582b10795 0x2f7c4db48738ae2 0x269c4d589b910e6) (w 0x2d5c305862d0e26 0x258c4d887330e5e 0x2bf44a182311366 0x26743828885135a)) (q (w 0x166a0c1c7b90306 0x117c2dc85b30f3e 0x10b41fd84370876 0x323e3cf8ba090e7) (w 0x269431e8d05134d 0x26e44db86e50dce 0x1cbc667899d1242 0x333468d83a5068e))))) (q (q (q (q (w 0xe244b189b10e32 0x23465e4cf58f72 0x28c0be81790ade 0x15be0d882270fee) (w 0x2c9c2b788e70ebd 0xadc15e8121097a 0x3bc29b86510362 0x141421085b6856f)) (q (w 0x269415b89a70afa 0x1c4c3978ccf0dca 0x25843a88d670772 0x8c44d989af1342) (w 0x18b44d583891286 0x267c1a083530e66 0x53a15bc921133a 0x10a400980170286))) (q (q (w 0x27cc2db853b093a 0xdec5ab86e9011e 0x34bc37f83471ab2 0x258c4d882b7136e) (w 0xac467a83cd0c5a 0x250c3dc87330c42 0x1dea15bc99d0462 0x26e433e873917b2)) (q (w 0x33b44db83a90ca2 0x258c4d882b71782 0xd4c31689ab0712 0x8c44d982b1079a) (w 0x1ee43998621135a 0x6c409089f6856f 0xea449089a71372 0x30ec1ba8b57136e)))) (q (q (q (w 0x26c415b870506ee 0xf3431689ab12c6 0x18841588cf5133e 0x26cc4a187b90e66) (w 0x16405c42b78462 0x15be24482a9057b 0x20406485b7029e 0xac415b88ff0966)) (q (w 0x122415e42b78f72 0x119c0c080a0857b 0x314064827b0066 0x5440a7856f0303) (w 0x12cc04085b70b72 0x140c240841c8adf 0x34c441803b085a 0x10b4271887293ef))) (q (q (w 0x27dc003813500c2 0x13aa439c151029e 0x8145aa49f78e06 0xc7439d873d07fe) (w 0x22cc5f6885d09fa 0x153449080ef0d7e 0x160413380170896 0xb643e589b91522)) (q (w 0x1c144db899d0ca2 0x26844b089b10dfe 0x16f41c48963135e 0x12f428a85250abe) (w 0xd0416a83cc90bb 0xbac6804b2784ae 0x2f664b1871916a6 0x269c4d2812110b9)))))) (q (q (q (q (q (w 0x1c4c2be872f199e 0x220c5ec899f0772 0x16e4439807d00e6 0x182c4a189b30b6e) (w 0x18b44d58621135a 0x15bc59388ff0e66 0x50a42ec2310f72 0x1b843c489bf0afa)) (q (w 0x1ee438983a50e5e 0x2f6632887ca90e7 0xd1c4d389b70ae2 0x26e41dc8719026e) (w 0x5440a780d310e6 0x127425384290d42 0x26cc4d88b2710ba 0x26b430589430462))) (q (q (w 0x1ccc31689ab0c42 0x2ea242ec7b90ade 0x452439c6510e72 0x5440a78b279716) (w 0x16dc214849d002e 0x2bc404785470a76 0x2f0433a8b57133a 0x26dc69786ff17be)) (q (w 0x26e41e6867d10e6 0x94c1d4829d0742 0xadc2b788ff10ba 0x188431689ad1356) (w 0xe243dc87330c16 0x8c44d98afd0306 0x220a047c9631362 0x53c07b818380e6)))) (q (q (q (w 0x3d40c142b78296 0x31cc5a9814b029e 0x18f42078ce28307 0x3644d28d05134e) (w 0x1cc4418a0305d6 0x248467b814b029e 0x41c0a840d98306 0xadc2b7c07d0307)) (q (w 0x2a441b98ce4856f 0x1c2c14c485d8f4e 0x26d2578c7b30533 0x1544414afd811e) (w 0x339638c83469753 0x2eea67ac6630ecd 0x34d41b58d591a66 0x34d647581509a0b))) (q (q (w 0x3092563c723158d 0x137236bc6d10dae 0x1b4c44f8c2590e2 0x172636b875d0b92) (w 0x31c270dc1370295 0x2ea270ec71b0d1e 0x33dc196832905d6 0x1545be4ba9826e)) (q (w 0x388633286ce96fb 0xbea711c701191d 0x53a712c1cb0fae 0x38a60968e2780e6) (w 0x236c55f8aa31286 0x38ae29887390eb6 0x38aa5d0c7a11741 0x12345894e2b86be))))) (q (q (q (q (w 0x250c2168ce70366 0x18433e852509c6 0x53c4d989f3025a 0x33fc03986330c5a) (w 0x1ba408289211406 0x20a43978715135a 0x38ac4db87ad1816 0x26a44da8ba11372)) (q (w 0x4144908a0315fa 0x4245a98e269627 0x38ac4db4b539406 0x1cbc716c9b90f5a) (w 0x2c4c4da86ed1742 0x24845018afd1352 0x2d4c4cf4b13820a 0x26d2589cb1316a7))) (q (q (w 0x38b2589cb130e06 0x26d439987031742 0x24845018afd1352 0x2c4e5a98b13020a) (w 0x2fe25a9c71917a1 0x21c10282070052 0x24846178185063a 0xbc417988f511da)) (q (w 0xd4c1ab835d06be 0xe544db8ac51516 0x49c06d89430f5a 0xf8429282d9019a) (w 0x13a44cf89ad1106 0x13ac4dc8829134e 0x1bb438c87150326 0x2f4438187130ffa)))) (q (q (q (w 0x26bc4d089610e66 0x45c0338afd1352 0x2c4c0a8814b00a6 0x3365d089b88053) (w 0x220c265842713ed 0x14c4da80291ac6 0xa658981510296 0x532103caa70b55)) (q (w 0x1cba178c32f00aa 0x4dc2844aa78f5a 0x38b607282fa9627 0x2f6a5ffcbff11d9) (w 0x53a5edc53106be 0x2ea639281371752 0x3412717c79b18a5 0x1dc0a84d058f62))) (q (q (w 0x87a719c1011c63 0xcac2fd8133054e 0x1b843738733065a 0x1c645d087a1101e) (w 0x38de28789a69c6b 0x2ea44d34e39826e 0x1bfc5534ba98a1e 0x2bf45d489a8954f)) (q (w 0x220a5d4c029134a 0x4dc06c4e3b81ea 0x2a9c4db850f134e 0x269457e89a90e32) (w 0xe944dc83890052 0x26d45d483a31286 0x4dc5cc850a81b3 0xf1c1ce87689753))))))) (q (q (q (q (q (q (w 0x26a21cecc2106fa 0xa44d28afd1c6e 0x120c2fc86a09c7b 0x1b84282878f0f12) (w 0x126435a45f98dca 0x32c41e688ff0562 0x33b23c7c9631362 0x2c42474c37911d2)) (q (w 0x157c3c788c30932 0x182c35386510bf2 0x26c44b18cb111fe 0x23fc0da8d331366) (w 0xf1c65883cd073e 0x26c455d894311d2 0x1e3e37286e112c6 0x52c28580571c75))) (q (q (w 0x23a6098814f19ee 0x1d5c32886331365 0x250c55188ed154a 0x1e3c4dc873911d2) (w 0x269455389b70a56 0x1c044d586e50e66 0x2423c7c7170e5e 0x12642498c430fbe)) (q (w 0x26e42fc855f0b56 0x2a8c0ec81d702b2 0x224417d8bb502f2 0x23943eb87f7157e) (w 0x19443af88e711b6 0x26840d986331366 0x14ac38b82d9135e 0x269407787011356)))) (q (q (q (w 0x108c285409186be 0x38ee098814f0fbf 0x1e3c49080911286 0x26dc399872f0dca) (w 0x26b2048c717154e 0x157c3bc867d081e 0x220c267850b0a12 0x250c0988e2b19ee)) (q (w 0x1d6c46d8abf1546 0x26cc4d2852b06be 0x1e844dc87390f6e 0x1c5c55389b70122) (w 0x38ae03983dc8f1f 0x4c4474814f099e 0x33ea474cc7312c6 0x1d5c6198e3f8c5a))) (q (q (w 0x250c55188ed154a 0x1ce43c7892111d2 0x14ac04887a11372 0x38f438b8aa7136e) (w 0x269406c899f136a 0xa657e89a90052 0x1dc4547870f03e5 0xc2444182e701b6)) (q (w 0xdd40a580531a7e 0x38da048c1031762 0x2444ce40d98e2e 0x1dc441478f8052) (w 0x52c0a88127025a 0x1b4096814e91d3 0x30ce33e877e951f 0xadc2b781271105))))) (q (q (q (q (w 0x41c07b88829c6f 0xf1a474ca8f11d2 0x23fa71ec2391522 0x6cc0db894311d2) (w 0x390609a814e91d3 0x53a721c0f70295 0x34442d54e4580ae 0x23cc11388910336)) (q (w 0x15ac1ca8aa311ea 0x250c0968e369a23 0x26dc3db89b31a22 0x267c06c8aa70e5e) (w 0x26bc4d081171c72 0x26e447489a50a5a 0x36615b87051742 0x32bc15bcd91180d))) (q (q (w 0x362474caa706ee 0x24844da8339107e 0x267457e89a90f1e 0x1cc0a840d98052) (w 0xb9c44d8d8f0673 0x42c18683090df6 0x267406c878f8e22 0xa44ce83770052)) (q (w 0xf42ec81f29a23 0x38de09a814c9b23 0x34240a880531105 0x42c37d84cb0296) (w 0x174c0f94e398e22 0x174e1878abd0dfa 0x174c17383391105 0x156c28c87110216)))) (q (q (q (w 0x3444048889b08be 0x36471c8ae715fa 0x542048c029133a 0x38e444d80910062) (w 0xa44ce80d90216 0x2af401e8ca48123 0x1bb4377889b061e 0x1c4408589630122)) (q (w 0xa6014899d01b2 0x381a048c1310295 0x1e945b440d987e6 0x174e55e81f28a33) (w 0x1c8c10f4ae7861e 0x1c441864ca5854a 0x381e38a872c9a23 0x38e62ff87770c01))) (q (q (w 0x142a3f4c2ab0fd1 0x35343f04e47898e 0x1a826a6c2e30e32 0x2fa469e4e49890e) (w 0x87a5f4c2170d3a 0x15545724e4b80be 0x16fc71c4e4d86fa 0xf12727c7150c2e)) (q (w 0x16f46b54e5184fa 0x2cee59d86aa9ad7 0x1392729c67d1972 0x2af46c84e55898e) (w 0x395e61683c29b23 0x139272cc7a10f19 0xa6c10f4e5b87e2 0x5d60ba819a9cbb)))))) (q (q (q (q (q (w 0x1ce429b835f1585 0x397e440877a9587 0x39862de860d0b95 0xc52731c4b10b6d) (w 0x16d2732c1bd037e 0xec2744e678f72 0x39ae3818e6989ca 0x39b628d851f1ccd)) (q (w 0x23d411383950335 0x17e2737caa30ad6 0x1e845d087330c66 0x2ec44de45f98e2e) (w 0x241449382d900ee 0x23b40da81b31042 0x285c55187391cde 0x27e45538a130bf2))) (q (q (w 0xf3c09889491cda 0xf54284811701b6 0x14840a989d707ae 0x27e22fcc7170a3e) (w 0x2abc27e4bb19cce 0x3541e74aaf8ae2 0x1c0c28789f09ce3 0x39d63d08a169ce7)) (q (w 0x1c0c2748e6b1ce1 0x393a290c51b0a42 0x1eb45094e4f8cf6 0x27c428789f49cef) (w 0x147c5d885f90a42 0x42473845218a36 0x2ec606d814a8bf3 0x14845074e7981aa)))) (q (q (q (w 0x43c1f984e68a43 0x39f620585fe9cf7 0x1e2273fc71b0d36 0x2aea740c71b0d1e) (w 0x12742d94abb898e 0x1c846c64e838af6 0xf541e98aae9d0b 0x15f42db4aaf8242)) (q (w 0x5c00683ce9d0f 0x281422c84a31d13 0x16dc23f81ac9d17 0x3a3e69f81509d1b) (w 0xf3a748c0ef05ed 0x1c842854e939ac6 0x3a5e14181ee9d2b 0x2c6274cc37d0ed9))) (q (q (w 0xf4c66e4b198e42 0xdf43b54e9b87ae 0x1a542c883109d3b 0x378e6f08de28b23) (w 0x1c1c3a2837b0ed1 0x43c1e74e9f8ce2 0x18845004ea181aa 0xf5c1e883849d47)) (q (w 0x326664c88a09d4b 0x4040c6802b0291 0xe743748aa68057 0x25bc1e3834902da) (w 0xdf43d686ff140a 0x22821ceca0f0a42 0xd241e34ea78fae 0x1eb41ce816b068a))))) (q (q (q (q (w 0x142a1ceca0f0a42 0x1eb41e34ea98812 0x3ab638b85089d57 0x3abe57b882705ed) (w 0x1eb4758c6ff16ad 0x3bc5c382f69d67 0x52a5c3c3d107aa 0x39e41ce4eb581aa)) (q (w 0x36666cc84e8873b 0xf7273cc07b02a1 0x17e46cc80e11ac6 0x3a4a2fcc70312de) (w 0x283c1ce85f91d42 0xc344de4d638a42 0x3a845d88d629d27 0xe7450785210bf2))) (q (q (w 0x2ec616c8af68bf3 0x1c141868bab1ce1 0xb643ad89bd06a6 0x1c5c7544bab85ae) (w 0x32140da89049ac7 0x285c244847b1cde 0x33f4282894902d2 0x54c4eb84091bb2)) (q (w 0x1c5c1ce8a130a42 0x36c1e78117141e 0x321650789f91ac6 0x3a3c41082d91379) (w 0x2a8c080834511da 0x4c44a4816902da 0x133c1ee83d707aa 0x39626b1c73912de)))) (q (q (q (w 0x285c098816d0692 0x14844eb84ff1ac6 0x1c5c4fc839d1426 0x321426786f3141e) (w 0x358e2c5850c89ff 0x137416c80e51d25 0xd144768b091042 0xf544a4816d1546)) (q (w 0x1ce429583d707a2 0x39c42c6850c9ce3 0x133c27f8d63142e 0x275c64286e50df6) (w 0x17e44f889f90a42 0x13fe4fa839d1426 0xf5439c8bab15ed 0x23944348a1307ae))) (q (q (w 0x35b4505450d90e2 0x1c0430586bb0b1b 0x2d5c3c58733078a 0xd3c1a487170f42) (w 0x31dc26e4bab868a 0xf441ea8dc50a1a 0x4c40c78a130a56 0x2f9c26e4c8593ea)) (q (w 0x14ac1e883d50a1a 0x14364fa81311426 0x182c3088df71415 0x137443483a71d36) (w 0x26842868a1717ce 0x103c5b0807d1402 0x141c37284cf07ba 0x25bc0988c850a12)))))))) (q (q (q (q (q (q (q (w 0x284c29583d107aa 0x52a286c9f50e2e 0x240b48c858202 0x1e743088a0a8013) (w 0x108c4d087331d36 0x2c64500814d010a 0xf3c06a80e10a16 0x285c1d387170012)) (q (w 0x25244348abf1546 0x103c3108b7a8013 0x245d58e0481c3 0x2afc44e8aa3142e) (w 0x2524509886910de 0x39bc3c98a168013 0x12a428181b50d42 0x374c2198b7b120a))) (q (q (w 0xc32434c3ef022e 0x18e40f88bab8e0a 0xfc07088690c5a 0x3403e809f07de) (w 0xd341a2834f0692 0xf3c0b4825704ba 0x54c50280db1c0a 0x3940a589490e2e)) (q (w 0x13fc286800909ba 0x275c1e883d513ea 0x27e42958a0f0a42 0xe7450985f913e2) (w 0x27e42fc89f10a1e 0xd3c1a4878c8013 0x5b47028eb4813f 0x7c644085ee81c3)))) (q (q (q (w 0x21dc1188a990b19 0x25244fa812109fa 0xf4c2af85850afa 0xeac07044ff87aa) (w 0x1b8427f8e59013e 0x1ee43898c8f1c46 0x225a04fcd190c16 0x1c046b689bd1762)) (q (w 0x3861eb83d50e0a 0x143615883890795 0x22e447886b30ef6 0x19f42f783a71712) (w 0x38439787151402 0x16dc2468e8b1416 0x1ee41eb83d31cce 0x284c39c8d190c16))) (q (q (w 0x19f40f88cb88bf3 0x7c639c83d707a6 0x7c4434c2311415 0x1ee439787151402) (w 0x3a6a5d8cd190c16 0x208450089a1114a 0x282c16c8d170c6a 0x2ec438280e1137a)) (q (w 0x285c39c85f90abe 0xf5468c860b013e 0x283c29089d707ae 0x26004839d1426) (w 0xf5c1ea82d910c5 0x2e5474d409f8e72 0x2102070c9a11ada 0xe9c57b85ef0e6e))))) (q (q (q (q (w 0xe761eb83d507a6 0x148628280610a11 0x389a2fcc1351649 0x3845054737826a) (w 0x182c070c6330c72 0x275c420c62d1d46 0x105e20b850690c7 0x1482431ceb310c5)) (q (w 0x20ea592c717098e 0x15c2854bb19002 0x4d4398814f0dca 0x218e43180090e2e) (w 0x141c23d84cd0025 0x1c5c2188b7b0a16 0x334a68bc05500be 0x17c2854cd38e2e))) (q (q (w 0x188473987309ac7 0x1ee44fc4dc58e2a 0x2df46ed4dc59b8a 0x1cac37187030e02) (w 0x1c5400386210826 0x218c4fa80091b8a 0x374e31387329b8b 0x147c23d84ad0025)) (q (w 0x1fca738c5b50b72 0x166c12e834f0692 0x39c428f847b02da 0xd2600785b50b72) (w 0xd3e3c48bb90f19 0x28141a447f38e26 0x2eac4de434993f2 0x13f450b882b013e)))) (q (q (q (w 0x12742db855f137e 0x5fc2a68a130026 0x5a41a683450a9e 0xf4c1a4851b02da) (w 0x27e400783d5140a 0x1ee44fa89490242 0x182c399409f93f2 0x282c33e85ef0693)) (q (w 0xb6436e8b890462 0x1ce41eb83d507a6 0xafc46e89fc869b 0x24143168a0b0402) (w 0x2ac39982311342 0x25bc1a689bd1606 0x39b400940ab940a 0x2ac5098e151a5e))) (q (q (w 0x27e43dc809f140a 0x244318dc51402 0x38543f940ab93ae 0x1bfc3a2872b0c66) (w 0x3821a6c5850e26 0x1fca070c60b0c5a 0x1b8470a85b70962 0x16141a680e10e56)) (q (w 0x1ee40558a170e26 0x218c00489f9013e 0x27e6e28a0113ae 0x3a6a055ce290011) (w 0x13f443d8b890692 0x4841e983d50aca 0xd3658189a08693 0x27d405589490692)))))) (q (q (q (q (q (w 0x371450089d710c6 0x1ce473b40ab813e 0x13f21a4c5631972 0xd2447788b318f2) (w 0x21ee2b183d507a6 0x285c43d87b71415 0x1c0c31c87310e26 0x241628789f100e6)) (q (w 0x18441a488811d35 0x268473a87b71416 0x280404f80ab120a 0x275c43189f51b8a) (w 0x1c412640098012 0x1bec3b1830c813f 0x2ae085889b09ce 0x33fa1a4c70d1a85))) (q (q (w 0x218e26387638e12 0x2416384810518e9 0xd7c17b4c75898e 0x2e0e3798b8299ff) (w 0x10ba6a1c6950621 0x1c1c67a4dc58826 0x66c5d8831699eb 0x39b63d985b49763)) (q (w 0xbda738c2d91041 0x147c5d34e7585b2 0x39de25385b2974f 0x3a2e25383ed0859) (w 0x16e2004c009141d 0xfc42734e8f8f76 0x3a3a750c10b1d27 0x2e440094e8f8962)))) (q (q (q (w 0x132c2744b919592 0x3a260098e889d6b 0x3a226ddc6631b75 0x4d420b4a05940a) (w 0x241e03e8906882f 0x4d42088e8b1721 0x17c1254b9180e6 0x132c1a44e89829e)) (q (w 0x354e3838d529d17 0x3ade2ba857b1409 0xc42726c7091c99 0x2e1a75cc47b08fa) (w 0x3aee4938b8786be 0x14ec75ec49d1409 0x3b0603e842c9d7f 0x10ac38b80730839))) (q (q (w 0x28040708c8b0866 0x3462070c705110a 0x25457e8ec38c72 0x3b1e3dc85b69d8b) (w 0x182c31786350b19 0x2bf44378733113a 0x3bc5c384dd012a 0x284c1e883d505b2)) (q (w 0x163407089bc8b1b 0x117c2d689f1124e 0x14942a2854b0a9a 0x16e2070cec7086e) (w 0x283c4eb80e10f72 0x16363978a0e81c3 0x352450b84ff0739 0x3a8c4fe83a707a6))))) (q (q (q (q (w 0x1bfc38089bd05b2 0x283c4eb858d0e0a 0x34dc500439d8c16 0xe743898715142e) (w 0x283c1eb83d30c16 0x14f475d439d874e 0xe7439944ff8a4a 0x18344fe439d941e)) (q (w 0x163637f87011ada 0x323a437c733141d 0x283c1ce88970b1a 0x160c4a44afd942e) (w 0x145427e8a050242 0x27d42db85b90abe 0x17bc455882b16ae 0xf4c2c68afd0cfa))) (q (q (w 0x283c4eb83d707aa 0x182c1ce889701c2 0x1c1439740e190de 0x21bc0708ea2873b) (w 0x3865078869141e 0x3822c6c2870ced 0xf3a070ca0f0f72 0x16c4397486981f2)) (q (w 0x21bc7338a0e90df 0x1cca437c0e1141e 0x148c2d88afd9082 0x244eb86e90dda) (w 0x16c63a880e1141e 0x26f44f882d909fd 0x1b9438287030a46 0x3af42d8886f0dc2)))) (q (q (q (w 0x384507800913ae 0xd1c50944ff812a 0x3af22d8ca0f09fe 0x1bb475f80090a46) (w 0x13fc50985b10dd2 0xe54557400981c2 0x15dc2bc8a171292 0x3adc23d89f5140a)) (q (w 0x3844eb80950012 0x13fe31a8a0a8013 0x1ed42d8c6350e65 0x2526311873090df) (w 0x1ee450780090699 0x2607084a7141e 0x26f43978377056d 0x21044528a991d4a))) (q (q (w 0x268450089fd1d36 0x275c31c86210c5a 0x1c5439740e18c16 0x3860708732869b) (w 0x38437f8afd13ad 0x18840f88a0081c3 0x158c3d68a130c16 0x27e407087a1142e)) (q (w 0x21443d4a058012 0x28040f886111342 0x39cc50287310e2a 0x1eb450b8a130ac6) (w 0x38400489f90f42 0x28162678b1890f7 0x1c5c6ee8d170c09 0x21a2557c621081e))))))) (q (q (q (q (q (q (w 0x45c18b48698212 0x2e1e3d680e095fb 0x2e242f7860b0e61 0x285c39c867d0dba) (w 0xf5c1ea83d30f42 0x21ec4fa871701c2 0x284c38189d705b2 0x182c6b646dd970e)) (q (w 0x2bdc44b87311a1e 0xf543d08a170e72 0x27d438b80e107ae 0x1b745008a1310f6) (w 0x275c16c8703170e 0x236c63d89fc8dbb 0x14ac3988af70e02 0x285c50988410e72))) (q (q (w 0x1b744f887a10f5a 0x275c1eb83d505b2 0x1c5c070800913f2 0x2102004c87b13ea) (w 0x244de8c8b0f5a 0x38443d89f50e2e 0x382c505400993ae 0x4145b740098012)) (q (w 0x127c36640e18e06 0x1b3c23e86c687af 0x21062df85da8dbb 0x141c039847b0859) (w 0x1cc0a4487b826a 0x260048a0e93af 0x33f25c3c10b02a1 0xb4c0654d17898e)))) (q (q (q (w 0x39561f88e549a6f 0x24739c137029d 0x133c58c863c9d37 0x21403983cf05d6) (w 0x3a6e00481371d36 0x3a6a75bc4cd0a11 0x3a6e004813719ee 0x1bdc2f08e970bb5)) (q (w 0x12c42194ebb8dca 0x3afe108824a9d7b 0x389a745c0f91d15 0x1c6467d4e278266) (w 0x3b260048a0f1d8f 0x3b22178c13305e1 0x1ad2764ca0f0c5a 0x1cba765c76f0c9e))) (q (q (w 0x20323cac6ff0f2a 0x1e843974ecd8f42 0x3b3e00487190e06 0x26840558ea51379) (w 0x22945b08a131532 0x27f41e98d4903e2 0x158c30587030e5e 0x1c645e88ecf142e)) (q (w 0x3b2428789f10012 0x143c4f88bd11d46 0x2ae50780090e32 0x143c4f8863317a1) (w 0x38220f8c0090e32 0x7c45074ea38c36 0x22055c0ab1416 0x3b3e05589f51c36))))) (q (q (q (q (w 0x142c7678e4510d1 0x2409b8725098e 0xca2434c0ab13ea 0x389c10f4e45874a) (w 0x1cc4151862116c2 0x14b46124ecf8e4a 0x4047528927113e 0x5344de83cf01ca)) (q (w 0x18f421182e305d6 0xf441ea850b1b46 0x182c00481370e4a 0x3b3c1964c259342) (w 0x2d8461286fb1732 0x4dc392873119d2 0x283c76489fd0012 0x21a44f880ab13ea))) (q (q (w 0x3096042814e90d3 0x1b943738b190c7a 0x2ac4fa813710d2 0x1ee439740ab8012) (w 0x2ac65989f890d3 0x383c0a74ce98012 0xf441ea84dd0a4a 0x35b427f89a09c1f)) (q (w 0x13fe30589fd1d4a 0x137263bcc771c1d 0xf441ea80ef0a6e 0x35b463989269adb) (w 0x31dc0998129079e 0x1ca427f889f10e2 0x2ac4fc8ce51426 0x1c144de8ec90012)))) (q (q (q (w 0x3464674870313e2 0x1392055c0ab13f2 0xcba1e7c5470e12 0x1c4418744ff8422) (w 0x1b9458c49278216 0x2ae0558a0e98ef 0x33a6018803b0299 0x1c9402a80571751)) (q (w 0x383e21d85969adb 0xe9c6a48ba1142d 0x42c4de8ea5112e 0x25b44d0814d1402) (w 0x182c213862113fa 0x2f441f883f316c2 0x7c44f88a0b0e06 0xf4c74d89f50a1e))) (q (q (w 0x283c38c80ab12de 0x53a0f8c9f90012 0x10745bd49f99ada 0x340431c8085041e) (w 0x1b9c1978e9b12de 0x1c041fd84370e32 0x2ac0048a0f19d2 0x27f650781f116ce)) (q (w 0x27f43988427029d 0x2450787190156 0xc401d815093fb 0x2ac4b789fd12da) (w 0x1c640f88cd10012 0x31f2055c009141e 0x1c6466741f18e4a 0x27f67288b2292df)))))) (q (q (q (q (q (w 0x38fa500c719154d 0x1c7c6324a0b8e32 0x1e603c842c98cb 0x4c00680171111) (w 0x41c4444cd1944a 0x106c6f84d0181ee 0x37c639085070a12 0x3a6e07a81011111)) (q (w 0xc2a752c2a10d45 0x2cb2764c1e505ca 0x1c8c1954b2d8586 0x1c5437f87309d9f) (w 0xec27183fa9da3 0x36563908d949da7 0x181a3e6c7230f99 0x2d5276ac68f0e36))) (q (q (w 0x7ba76bc38d0726 0x1ec43b64ed9807a 0x129c0094edb86fa 0xd041324edd893a) (w 0x1dac3b382871dbf 0x29b40068dce9dc3 0x16409780b29b9f 0x3952059c7910652)) (q (w 0x133470047918e1a 0x3e42754e018e3a 0xa6272ac6ed0dbe 0xd7c5e44ee38f5a) (w 0xd743ad4bc98e72 0x2c862a28b209dcb 0x3b9e156848b0d41 0x101a774c6f50695)))) (q (q (q (w 0x3d40dc440788de 0x6e2775c14b19ee 0x2a3c77581271c66 0x4a463981b89c67) (w 0x6fc0de8c1512d2 0xafc11a4eeb80a6 0x20e4776c9611896 0x25a40dc831900f6)) (q (w 0x38cc097812711f6 0x19c0298eeb127e 0x6f40a58151022e 0x23ea719c1bb037e) (w 0x1dc03d88391dda 0x25a40dc80670632 0x4bc093812d02a2 0x45c0dd81bf037a))) (q (q (w 0xb8c68481b89dd7 0x30544b481330252 0x25940de8eeb127e 0x1ce4719891d178e) (w 0x1c140a581bb037e 0x38cc48e8bc712ca 0x25ec4ca898d0e72 0x1ee43d687b71332)) (q (w 0x38ce0dd81bf0f42 0x37fa33cc1070cf1 0x19442e54dff8742 0x3bb6319898c9dd7) (w 0x19446ae8bc50ead 0x4dc2854eef92fe 0x2b6656c863c9de3 0x260c779c67d0be1))))) (q (q (q (q (w 0x4cc09481b89deb 0x85c1d0832a8373 0x19f47764ef78e46 0x182c0e081bd0be2) (w 0x3be637d830e9ddb 0x3bee2a586750ed1 0x1436732850d18cd 0x1cba77ec1e510d9)) (q (w 0xddc385862d056e 0x314a15bc7331606 0x264277fc68f0e36 0x1eb44c842b7856e) (w 0x36362df8d8c9e03 0x3bf64b98efd12fd 0xada6a7cd4f0be1 0x1c145ab42b79e02))) (q (q (w 0x3c0e5f8877a9e03 0x3c02782c6f30a11 0x44448e4f078f42 0x2654292853116de) (w 0x14ac4b98705056e 0x182c4c6862d1dde 0x1ce439787310f6e 0xadc4ca8f071332)) (q (w 0x25ea088c7170e0a 0x446382811119ae 0x1ccc4cc8eed1305 0x25cc66787130e2a) (w 0x6fc1d38af7097a 0x381c4c14f078382 0x225c2e58e610c16 0x7040dd86511e0e)))) (q (q (q (w 0x3c263168d189e0f 0x3c1c39c8c8f1331 0xadc4ca8f0912fe 0x1ee408889770e0a) (w 0x3c1c118898c9e0f 0x6fc25e88209e0f 0x2e844cc4f0b8382 0x172c44b83a71dda)) (q (w 0x260c4c6897f0ca2 0x6ec31086330c5a 0x1c1415b89950382 0x1c4c6674f0d8c16) (w 0x1ce42b18cb89e1f 0x1c4c38a89991306 0x3c4e3d089989e23 0x3bce0e081bd1de5))) (q (q (w 0x25cc7798c7f1305 0x1e844cc87391e16 0x23b447788a70e66 0x4444bb82b7132a) (w 0x158c3bc4f159e1a 0x1e846114f178e72 0x3c5478887309e33 0x3c3408889770e0a)) (q (w 0x3c1c4bd82b7132a 0x3c6e7868c8a9e2b 0x18347858efd12c1 0x3c444c188ed0c22) (w 0x1ce478d86eb0e2a 0x4444bb82b7132a 0x3c547868f0712f6 0x26643898f188223))))))))) (q (q (q (q (q (q (q (q (w 0x3822088cf0d0222 0x446088898d1e1a 0x3fa15bc10b1911 0x19446ae40ff8996) (w 0x1a3c6144d5d92fe 0xd9c7644c298f4a 0x2141274efd8e1e 0x30ec5488d149e0f)) (q (w 0x264268ace3d0472 0xd7c48e41118222 0x6fc072810505f6 0x38f608889650376) (w 0x6e44b0833512d1 0x2594639814b1912 0x1edc4c841b98222 0xac415f83cd131a))) (q (q (w 0x23ec41c8c4b046a 0x45c03380810632 0x6fc0de814b02a2 0x196c1f348fb8376) (w 0x6ec00085cd0b96 0x31fc4c84f0b8382 0x3c36305860f1306 0x3c2c7868c8912c1)) (q (w 0xbe407987ed10a2 0x6fc1af891d0372 0x25940dd80030002 0x2dfc71e8a990222) (w 0x1c0c4c8400192e6 0x38f45528bd509d2 0xd244bf800116fe 0x12ec4b98b7f1c7a)))) (q (q (q (w 0x60df81c11042 0x1edc4bd8f111319 0x3ce34a83d68007 0x26640dcc7a11e1d) (w 0x25cc00089910e72 0xf5e3198df68003 0xe8c4cc83e9127d 0x260a3f6c389074a)) (q (w 0x1c4c38a89991de6 0x260c7768f1290a3 0x21446678bd10c42 0x25cc4c88001114a) (w 0x1c5430d8bd0923b 0x260c7768e088c37 0x26341eb89990c36 0x1c0c00088a5123a))) (q (q (w 0xa1ebc9731322 0x182c5e887331a32 0x4476899107ae 0x143c4bd400192e6) (w 0x23ea001c0011a32 0xbe417a80e506a6 0x258445083350fae 0x6fc31686391aba)) (q (w 0x18cc4c6860b0376 0x264408889650006 0xe001899087af 0x42878ec312f5) (w 0x1fb41e3461b9322 0x262444b8353157e 0x254316897f1aba 0x25a4287897b0f72))))) (q (q (q (q (w 0x182c30d896107ae 0x26440018633131a 0x608889650002 0x2e3a001c35305f5) (w 0xa2433a43d786a6 0xac460c446988d2 0x399463382f50712 0x6fc61788130fae)) (q (w 0x4444b283350376 0x26344b08851115a 0x1ccc1188b030c16 0x153c3b5461b8e5e) (w 0x339430d89688fdb 0x1bfc287897b0f56 0x186e00089951322 0x44ca87ad0e65))) (q (q (w 0x24760728c9691f7 0x1c640008aa71329 0x1da40728002927f 0x172c1f0864f09d6) (w 0x22943eb8a990b9a 0x1ba43768851115a 0x18d4667897f131a 0xcd44b087ad0c5e)) (q (w 0x25940e081bb037e 0xe30587090222 0x2f9a428c63911f5 0x361417c811700ce) (w 0x30bc40987d70632 0x25940dd81bf037a 0x25a4001860b0222 0x44ca88fb127e)))) (q (q (q (w 0x186c4b9885112c2 0x1eb43768cce971f 0x186c4b98001132a 0x2a84625850c97ab) (w 0x39417c8827105a 0x17341f08bd513ee 0x6ec0df8b8f1142 0x186c4b980030382)) (q (w 0x25a442889610f5a 0x182c0008995127e 0x6088896511f6 0x23ec000862d12fd) (w 0xe34b8d588003 0x27ca286c47b0b71 0x44c8461b9cb6 0x16c63db85b08003))) (q (q (w 0x21460008eb312ed 0x22746ae86171de9 0x6f4413882d074e 0x182c705898d0382) (w 0xcd470d89688c2f 0x1494777862f12c2 0x185c71e8e3309d2 0x2d5c5d089990e72)) (q (w 0x25943058851132a 0x131c705898d0222 0x2f4400089770e06 0x214600089770e2e) (w 0x1d5c3288cfb12fd 0x26544bd87390a56 0x1e843d687b91332 0x1c5c31c873311f7)))))) (q (q (q (q (q (w 0x382c4c6800112ee 0x1f5c473885112e6 0x25dc38b88fa927f 0x25cc705898d0002) (w 0x23ee3eb88e710a2 0x25fc4ca86131ab9 0x382c4c687010dfe 0x24fc4b0882d113a)) (q (w 0x1c5c47d872a927f 0x23ee49f800112ee 0x24fc0008b5712ed 0x266430b8994927f) (w 0x23ec49f87a10f5a 0x14ac3168eee8c2f 0x26644ca897b0e72 0x26343d087ad0f72))) (q (q (w 0x21444b9860b1c16 0xd4c15883cc91f7 0x25a419a82f5046e 0x204c31c896115b2) (w 0x1c044ca8d5d1142 0x2d5c55386e50dce 0x1c5c0dd81bf037a 0x382c4c6800112ee)) (q (w 0x182c30b811112ca 0xf84217411191f6 0x260c2e78085081e 0x184c3068d3112c2) (w 0x1ce43ab8eef11c2 0x14ac4bf89990ca2 0x26544bd87010f42 0x2a9c68c87310e66)))) (q (q (q (w 0x25dc38b81c10376 0x25cc705898d0002 0x2812000c11110a2 0x11f435241118256) (w 0x8ea0ddc6c70d9e 0x12dc2db41bd80ce 0x7061be8b84837f 0xf32256c4ad0b71)) (q (w 0x44c845cf86a6 0x185e1d28b708003 0x3b4a0d1c1a30579 0x1c0c5b742bd88be) (w 0x23ee2638eac90a3 0x3bfa49fc79b1d3d 0x42c68049618f2e 0x1e56389879492cb))) (q (q (w 0x38e20e0c7b10381 0x1c3472d49698e2a 0x25de3898e5892e7 0x340a4bdc7071b75) (w 0x1884768497f8e22 0x26363878ec89307 0x31023e3c0e70f8d 0x18346a449918c22)) (q (w 0x3fe00a80fe932b 0x208a4ccc7251751 0x1e645864823800e 0x2c3636f8c06940b) (w 0x327a227c44f1b5d 0x1e9468a4b6f8e3a 0x2e3e3918be8970b 0x36a25d4c7b3177d))))) (q (q (q (q (w 0x183c61f4bbf8c1e 0x1654220859897ab 0x180c37586068b2b 0x180e3078c608b33) (w 0x2e3a303c0751045 0xec6ed48238766 0x20c48a4b8f885e 0x1d45c04083936a)) (q (w 0x34c6704be7936a 0xe162de838497d3 0x632603c0171b7d 0x30663b6846988d2) (w 0xcec067804b17f1 0x8dc17c82f5051e 0x204c3eb8c110632 0x410082d9185e))) (q (q (w 0x8dc13582f497f3 0xb6440987d717f2 0x1f6411b4bf98402 0x8043078d87052e) (w 0x33c3e447d98c06 0x173418c80250096 0x2dfc54c8aa105f2 0x2416c880b1012)) (q (w 0x183c0e985bd0626 0xbe2012c0010402 0xb643eb8bf9003a 0x217a025c3130012) (w 0x1f241f3873b0982 0x7c22a86a90cbe 0x22842e685cb1412 0x8ec11b80450096)))) (q (q (q (w 0x1f9442988af004a 0x36c41898009173e 0x16f4100860f0bea 0x19040e982d90fb2) (w 0x217a012c0010c06 0x217a067c743098a 0x212c39e83e717ee 0x422a8c391afe)) (q (w 0x1efc25f884c87cf 0xf9c3a180cf10be 0x1154354826d004a 0x12c45085cd0b96) (w 0x19046d883130012 0x8ec02282370c06 0x16f4100860f0bea 0x80418c40458002))) (q (q (w 0x33e230876c8097 0x1bbc44d8d91124d 0xf9e085872f0dda 0x12fe17c8ea70b99) (w 0x37e2260cc350be1 0x29546c944c58542 0x12c42a485b88cbf 0x1c08a46a98f76)) (q (w 0xb8418c4743801e 0x41c718411b8236 0x212e0958e428fb3 0x42c38885d3124d) (w 0x15ac2b28a3e8ba7 0x253c2b1895e909b 0x14c462f484d909a 0x282660488a8915f))))))) (q (q (q (q (q (q (w 0x2fe647c81b71235 0x2fe40d981b511ed 0x1b9c36f84fe91ef 0x3400b801889ff) (w 0x16d25fcc9110026 0xa54359450d8a1a 0xeac677428d851a 0x235654c88d49813)) (q (w 0x62415482851dbd 0x61e0d481a7030e 0x30d602980570a0d 0x2d5261cccbf0efd) (w 0x17342e584550caa 0x103c66f44558002 0x48418d4c3f8e42 0xfcc03c4c41872a))) (q (q (w 0x1cfc2b6877880f3 0x28e00080a28adb 0x1afa630c0011979 0x465346bf8002) (w 0x1146000845098cf 0x237a56dc00115b5 0x460948df8002 0x1efe00087be9827)) (q (w 0x2fda002c0010009 0x43e24bf78002 0x1f2600087c88f8b 0x29a5cfc001173d) (w 0x440f40a78002 0x20660008818903f 0x1f9a3f2c0010fc9 0x412847e78002)))) (q (q (q (w 0x2d560008b5484a3 0xe6242ac00110a9 0x476b43998002 0x325e3178b428003) (w 0x2d0c398871513c5 0x3d40808b80993f 0x66c023819c994f 0x67630c8d8c808f)) (q (w 0xcba65ec7c9173d 0x74c4d34805900a 0x18e47834cbf9462 0xa0c13b86c899c3) (w 0x19f43068d4e8d93 0x1efc3ed4cef8b7a 0x206440382088f7f 0x1f6e2b1877e8413))) (q (q (w 0x201e389871514d1 0x5c006801311a1 0x1b642f84d01948e 0x340e61783a70632) (w 0x1a241c98f031821 0x117c0674689840a 0x34560e982f8819f 0x10b2001c0031c5d)) (q (w 0xa1c0c64d4988b2 0x4dc1964d5d8512 0x7c26bfc6fb0dda 0xa1c72841f1826e) (w 0x36360f585de9b0b 0x2dfc29b80ef18d5 0xeb43c94c6b954a 0xfcc08484e69b23))))) (q (q (q (q (w 0x139c016842c9b27 0x30044774da987e6 0x1844100877b046e 0x2b4a600c7390cfa) (w 0x1c1c3b44daf877e 0x29c26d8c6470c9a 0x1840a74daf9b5e 0x36fe09a8b189b77)) (q (w 0x164a0c1cd3f0305 0x110c53c8dc90756 0x3744244593888e 0x37619c814b061a) (w 0x2a3c0f9862705a9 0xc2c1dc8849048a 0x374377871901ee 0x1c145d087330e5e))) (q (q (w 0x60c131825f04b2 0x37653883bf0776 0x60e0a780d302a1 0x80460888330479) (w 0x19c12389b1066a 0xbe2419c60b0562 0xcd40e983171602 0x1c0432f86391362)) (q (w 0x212409683b91742 0x5440c1811701ca 0xc4c16c8833029e 0x110c21e826304be) (w 0x36bc5308389088e 0x29c439980dd139a 0x4cc4244263877e 0x91c10f48498252)))) (q (q (q (w 0x21240a7832f00aa 0x279c38c872f0dce 0x97c538873304c6 0x20da123cdaf077e) (w 0x1c0453a865f17b2 0x110c21e872f154e 0x98e538860b088e 0x98c580c73314e1)) (q (w 0x29e44ab8a370ae2 0xe941d18137064e 0x36bc53083bf0562 0x1da2131c24719ee) (w 0x2c0c53843278dfe 0x29d25ecc3bf12af 0x295449a8db119fe 0x5440e980e50202))) (q (q (w 0xac43058833046e 0x312c41a8b7f0402 0xb6419a83171072 0x26c45808cf7022e) (w 0x91c13189e717b2 0x29841dd83bf0712 0x37606e89cd1b5e 0x2aa2123c2011821)) (q (w 0xb8c37e42638e72 0xfc438685da8777 0x21ca419c64b0c8e 0x19341934aa98cfa) (w 0x1edc6e943278c8e 0x80419589e69603 0x2c045384bd983f2 0x29543808a709603)))))) (q (q (q (q (q (w 0x36be3168a7099ff 0x191c11b81cb0bba 0x26c453686110c96 0x177401e88489b63) (w 0xca432586471b5e 0x7e44d8820113ce 0x54401c88489b5f 0x191c0338daf0bc6)) (q (w 0x8044f383290c96 0x21226d7c1f91362 0x8fc0e585e307ea 0x8044f383291b5e) (w 0xac467f8db103f2 0x184406e864b0c8e 0x26c452a8b0114da 0x33fe38b8e3e9093))) (q (q (w 0x29e433e8f171b42 0x1ee43d08a751a02 0x202455f8a710f5a 0x111c221843d1092) (w 0x212652a8b0114da 0x2892580cdb30bed 0x18b451b88330a1e 0x2546808a7119fe)) (q (w 0x111c221843d1092 0x2d52424ca551362 0x18b43994daf8cb2 0x295453888491b63) (w 0x1e84389878a9093 0x372621381509b67 0x87c1954dd3857a 0x19346d98a709bef)))) (q (q (q (w 0x52a704c0dd0c92 0xff44ca4e318256 0x1c941718bd89c67 0xe34138802497b3) (w 0x2dfc16c824705ea 0x172c40483a71542 0x16f40e9880b1532 0x1eb41934e398c1e)) (q (w 0x29b43db83c69c7b 0xd4c71e8a750ca2 0x392c1964e3d81ba 0xbd416b8e438656) (w 0x172c71c89e71c7a 0x97c4058b7f1532 0x183c2de85e701ba 0x368438b8e0914f2))) (q (q (w 0x29c421e8443088e 0xb5e42489b103a6 0x279c71ec1370651 0xb5c11b81f90402) (w 0x183c06e82b103a6 0x111c6d089b11092 0x279a16bc43d0886 0x172a5ecc20117b2)) (q (w 0x237453a4c999932 0x39463db87ad14da 0x111c6d08bd91e02 0x273272cc43d0886) (w 0x3741588e5905ae 0x382453c88491362 0x18c10f42d794e2 0x4dc6bf83290a16))))) (q (q (q (q (w 0x26c412f833513ce 0xb8c6fb4e598e2e 0x39443974df79a9a 0x39644e6870517b2) (w 0x3684538871705ae 0x111c221843d0562 0x21244d885e701ba 0x37da16bce0914f2)) (q (w 0x237441b4bd98e32 0x19342ac876714ea 0x37de3238447087a 0x157453686c50b71) (w 0xd4c67583771422 0xf9c3b88df7078e 0x1bbc3998447087a 0x80472887050e5e))) (q (q (w 0x3742f38bd913ce 0x382453c89b104be 0xc9a362c2b11092 0x2f6612f8a7519d6) (w 0xb8c1988e4b0655 0x1b163628a708663 0x5422e9cacd0ba5 0x158c3e54acd8212)) (q (w 0x1ee45368d010ca2 0x111c221843d0f6e 0x2a9c3978a751bef 0x29c438c8e430dce) (w 0x179c06e825f0562 0xb5c7048a790c1e 0x8da06ec8491362 0x80419a825f9c72)))) (q (q (q (w 0x27340e980dd13ce 0x212430782b10d8a 0x3767048a791362 0x29c416bc7ad1605) (w 0x372362c0dd14ea 0x33fc52a484992ae 0x167c6d08e170ca2 0x340424c881d0ac6)) (q (w 0x2fe41588a710f72 0x10f42238443059e 0x29b47048a790cfa 0x212436280dd05a2) (w 0x34042878a368d8b 0x20cc3dc8cff144a 0x182c3068a5514e2 0x1b142238443087a))) (q (q (w 0x37442482d114da 0x8fc5f182f481bb 0x1e2a221c1d305b2 0x1bfc3b346c58e36) (w 0x176a419c6470c9a 0x964424c5dd1db2 0x38ba12cc64b0c8e 0x25401449578e36)) (q (w 0x382607c814a97f3 0x29c463fc62118fd 0x291a717c0dd14c2 0x28942878a7116ce) (w 0x28dc06e8a611c5e 0x38be06e8a61081e 0x1342725c71514e1 0x33ae1a98ceb0e72)))))))) (q (q (q (q (q (q (q (w 0x392c728c6210bfd 0x3745308e2f0c92 0x53206eca710c96 0xf6a717c12b01f2) (w 0xf6a01dc03b01aa 0x392e0a4810101ea 0x53a72ccb990a11 0x18420e4e5b825e)) (q (w 0x9bc13885ca9ccb 0x20ce4198a7484e3 0xcaa554c60d1551 0x74c12f4e9f8dce) (w 0x10c212fc60f0402 0xb746094ead8102 0x1efc0354ec985b6 0x1494295883280d7))) (q (q (w 0x1cec29487568f7f 0x3b4e78089cc9067 0xc2a76bc1310a0d 0x358a185c6df0dde) (w 0x1a045aa4d6380c6 0x2d745fa89869db3 0x39845ca802497eb 0x26241ae835703a6)) (q (w 0x96452a8b958ca2 0x366212cc9b1139a 0x42c37686ef0ee2 0x143c5234d9997a2) (w 0x1cc276fc7330f72 0x9644f34eed8e2e 0x24d40828c8916a6 0x2a946cc89cd1792)))) (q (q (q (w 0x3c5c76f88ed144a 0x29d42238eed146e 0x25a4530867d0f5a 0x192c32487b9148e) (w 0x1e8453c87b714da 0x38cc75642598e66 0x126446d8911074e 0x14ac5688757091a)) (q (w 0x295451286510c1a 0x964488c7010e06 0x19f43d68a750e72 0x1ee4523896914c2) (w 0x1edc536864b0c92 0x96639987a114f2 0x24d4719c1051911 0x273419a8bc91362))) (q (q (w 0x2a945a98d9913ce 0x3c5c76f88ed144a 0x29d42238eed146e 0x25a4530867d0f5a) (w 0x192c32487b9148e 0x1e8453c87b714da 0x1ce448882590e66 0x298433e87ad14ea)) (q (w 0x19243dc8a4712d2 0x29e43db8a6d0c96 0x10ba12cc7330f42 0x264441b464b810a) (w 0x74c17a8827074e 0xb6412c8b031362 0x366658189b09223 0xd4c1a6891114c1))))) (q (q (q (q (w 0x279c3898a790dfe 0xddc4e68aa70e32 0x962488c7ad064e 0x244452a4ead8c5a) (w 0x188412c49119d5a 0x398411285f09d5b 0x23bc4d88a99114e 0x37dc78b863911da)) (q (w 0x19442de82590c16 0x29e43db8a6d0cfa 0x34c46f74df78f42 0x236c47088e3074e) (w 0x38449a4def8b7a 0x14942958531144a 0x18e44d88def0eae 0x9643058df7146e))) (q (q (w 0x29b433e86510e72 0x29843d08a790f6e 0x29d4756872f01c3 0x20dc12c49359222) (w 0x20dc5ca8d98906f 0x192453c880f13ce 0x3ab453082590e52 0x29d449a8705139a)) (q (w 0x18e44d84a379222 0x194433e87571bde 0x298451b8739106e 0x1c0c51287bf1d5a) (w 0x96430589350e52 0x291a3dfc91114ea 0x29e249ac7bf10d2 0x3741e54a2584c6)))) (q (q (q (w 0x279c1d28a24946f 0x225c6178abf048e 0x26c40e98e611142 0x194451b83890c72) (w 0x27347568a61106e 0x291c3dc89350e0a 0x244453a82590f7e 0x3742e78a108f7f)) (q (w 0x24d41008d98926b 0x29e453089e7106e 0x1c4c38a87270e32 0x244453a82590f7e) (w 0xe2440b8bf28f7f 0xd4c1ab83c3173e 0x24d63168a549223 0x3b4a3dfc2590f7e))) (q (q (w 0xe942c989e7066a 0x289631c82588b27 0x19f439c87cf0ef5 0xcd44b789e68f9f) (w 0x1d9c1be89cd0ab2 0x29d45ec86ff064e 0x191c223843d0c9a 0x1efc5128bf91362)) (q (w 0x1c4c2c98db2864f 0x10f6324864d14f2 0x19446f785cf1151 0x19f439c893501ba) (w 0x298412c860b087a 0x2fe44d888371d5a 0x37619387bf144a 0x142428380631529)))))) (q (q (q (q (q (w 0x38449a43279cb2 0x29d43dc8a4704b2 0x37675680dd0f5a 0x52a070c1050ab5) (w 0x33dc6f84259820a 0x74c17a443d8262 0x16f40e98eea888f 0x191e1a982f68b27)) (q (w 0x1de2324c2db05e9 0x17322b3c5670d0e 0x1f120eac1d507ca 0xc6a326c81903fe) (w 0xd5c3ac46878402 0x20de5aa87bf8e7a 0x1aaa49ac7391971 0x3a624d8c6b304da))) (q (q (w 0x177a4e6c7b30a9e 0x1b2a20fc423083e 0x1b442f849e7896e 0x28de33e8cb9144b) (w 0x322523c52716a9 0xa5c2f84a558102 0x4240a642938526 0x29b638385dc94c3)) (q (w 0x211206ec0dd14e1 0x37a128c36504a2 0x2cd206fcd9d06f2 0x8944c343658f5e) (w 0x1874258842a844b 0x29c60398892908b 0x144608183750a21 0xf3253ac7b11691)))) (q (q (q (w 0x2d5253cc3770f66 0x30ca54ac3ff03fa 0x18125ecca3717fa 0x7141324bf38432) (w 0xcb4197839b0742 0x740114bfd81ba 0x366630e8ed48047 0x11be23784770d55)) (q (w 0x3542159c2b31031 0xe8c1e348198e82 0xb640e681da9aa3 0x2a403241db83a6) (w 0x36ce1be89249b3b 0x1922159c2b90565 0x1d942f142b986ae 0xcf457b46498e0e))) (q (q (w 0x153c59a433d862a 0x1c7c1d28d268ecb 0x304e60985f09bef 0x3a660e6835b05f9) (w 0x1b12756c27d0785 0xe943c64ed38d1e 0x8042fb4ed58e3e 0x329602d8ca49dbf)) (q (w 0xf1a775c1331125 0x7ba42ec0dd10ba 0x3745484eed8ce2 0x99606e82649523) (w 0x2b8245ec0dd1179 0x37445f4ae181ba 0x308606e8c20917f 0xdc2360c0dd0d81))))) (q (q (q (q (w 0x3741b6437181ba 0x2fee06e8bfa86db 0x33b261dc0dd1875 0x37468d4ced81ba) (w 0x2b7e06e8ade9a37 0x200a119c0dd0465 0x3741d6480381ba 0x352e06e8d4a875b)) (q (w 0xdba6acc0dd1ab1 0x374656436f81ba 0x27fe06e89fe995b 0x2f7a006c0dd0019) (w 0x3745d64bdf81ba 0x32c606e8cb0975b 0x30b25bbc0dd16ed 0x3740094c2d81ba))) (q (q (w 0x5e06e80168027 0x31c24dfc0dd137d 0x3746d54c7181ba 0x34ce06e8d329b57) (w 0x38725c2c0dd1709 0x3746824e1d81ba 0x305e06e8c169a0b 0x2e426cdc0dd1b35)) (q (w 0x37472b4b9181ba 0x2ea606e8ba89caf 0x2aba770c0dd1dc1 0x3745964aaf81ba) (w 0x3b7606e8edc965b 0x301a0c3c0dd030d 0x3746144c0781ba 0x364606e8d909853)))) (q (q (q (w 0xaca001c0dd0005 0x1f14035822b0fd6 0xb7c19e40dd8156 0x1a3415a86b48457) (w 0xa8461d42b38d56 0xcf63d3885d0796 0x1c7c1d2834b1c85 0x1eec119468d85c6)) (q (w 0x1f1600688d28467 0xca41968ca50359 0x1fae171812f0746 0x2332652c70f0ee1) (w 0x1f941b14eef9a7a 0x3bce6e58bde86c7 0x306277ac3770e16 0x5c4664eff86fa))) (q (q (w 0x3c1e76e8f03801a 0x34785c0171125 0x3c36253849d1dba 0x3400b8013119d) (w 0x3c460fc89869e1f 0xf34789c3731521 0x2a441e34f158796 0x3c5416182c91876)) (q (w 0xf341bc8a909e2b 0x18dc75e4f198796 0x4c3e24f1b810a 0xb2454847c5802e) (w 0x3bba78ec3c7079a 0x71c0058011038a 0x5c4414eef802a 0x2cb41e54f1f801a))))))) (q (q (q (w 0x1d2477d4f219522 0xe045968b771dfa 0xddc53c8b310586 0xe6c5964efb8e16) (w 0x2eea791c3cd078e 0x3c8c1b58d59165a 0x3c8e2de85ca9777 0x3c2a792c6d505e9)) (q (w 0x1d6a785c00d0026 0x2145034f259e4a 0x71c0e1830e940f 0x3ca677381ac9e4f) (w 0x1742795c7a71e29 0xde479045d18ca2 0x1e9c1b4cf1d06d2 0x3d408088d09e3b))) (w 0x6640ac84349e43 0x52a024c0490802 0x56c0c3419981ea 0x30f)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2576128490155799620174094440783916),(1,77078356160951919157158050),(2,1805979735667294212),(4,1491011),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(17,89464347826474012186419205),(18,7261357684282907819923501408944169),(20,11274756136),(21,990895282651840645),(29,7342691439533838475398),(34,487333532955966191557898434356806246760452),(35,86441664369572614550798343),(36,37271480902796758061489407976490776195775143788551),(37,93695551301644764265652246),(38,1459212464192790532),(53,2435051291319650533380),(60,959381083127947397),(65,136348636086288),(71,136904298528808),(72,14429708436),(73,936845490053587077),(74,15099961385),(75,7674638263315883761806),(79,1044931881915957383),(81,389300641935207681905832873525591345864708),(82,132506655137927),(83,3189150858733424164177580376726053472253952017),(85,67),(89,927845989125062799),(94,9002970490149545255045),(97,860283745827127432),(102,1121530458909163560),(103,1153060606586691772),(104,129660319644891343849947155),(108,959375034069352613),(110,421971238626470864130081873959527490043908),(111,5192928282312693409317498884710557),(112,76170591772482038597779605),(118,74961075454362628134158481),(121,9445881516150992003248),(125,1098981675319402643),(127,117110136438931),(134,42540468488704677714836320578067284070),(136,15503909011),(141,11437373169657520111635),(143,134154714497157),(158,9150553446643297149060),(177,9224371956933029240979),(185,1116992766971650089),(186,5801001907481576369783034735730710),(189,1153045214095081631),(192,8154397711225463095432),(193,1204360),(195,549711874340248885204196950163),(197,8117414171977157157004),(200,2535603289261842429467073706270749),(201,16577634437),(203,118209782243382),(204,10537320595),(206,1108016365720871127),(207,215420307399721715249061290004),(209,122607224676495),(220,17114800341),(221,633902075796053850299794063534),(222,89465565527763905669283876),(223,1153054010859307153),(224,139104395829405),(234,107598235323386772274356229),(237,28318010464897041616727438137292993056726893772804),(244,17180385341),(247,810742502202318980),(248,122060220833975),(249,1026915284316102788),(250,1026919682362613892),(251,1026919682631049348),(259,14056855885013754445856),(260,262460819745340580137078677510),(269,819750800968704134),(270,1035927981531660455),(271,1035923583082487942),(272,1035927981531652230),(274,886398317425758372751909134373),(275,3547423),(276,12282224788),(277,1022632167816675406883584401446),(278,262473514794756239832709087236),(280,16712081633),(281,1085491217536819362),(284,140753663074477),(291,93695551328666912121331753),(296,37480611392548597035008028),(300,14295474326),(303,314467903544836201234215338025),(304,9003038032051945513128),(305,14093884498193834369086),(306,102266259734690),(312,13134550210374361653293),(314,126941195826498353548787724),(326,13577312602188096593959),(329,13208337187768711503919),(332,1153060604975792276),(343,1013430327111630998),(345,61151911480016112704235382378603331625),(347,14295670953),(348,11363757331797856657444),(350,125359158239381),(363,16980582569),(376,1107986125593673863),(384,1212561),(387,633902378396380561943999946914),(388,103366241058964),(389,135802303979684),(392,1153061708313116862),(402,314474553079800153584981114928),(403,609136020754357679691429855382),(404,104465886920854),(408,74357424264358147300638888),(412,1212551),(414,77077839557514224964223124),(415,7896021713497137275014),(419,139104933036257),(420,125908377288852),(421,1153056756819443887),(422,140754200461543),(423,633902378359595187678180262094),(428,1711436584052023325),(433,32038784983802034472189980),(434,139104395993308),(436,1153061703682113693),(438,851279847053607069),(439,1139514621721690274),(440,1139514621251829917),(447,3481969),(448,1153060604975915181),(449,309521886228293921513503588400),(450,107598235332395619655786537),(460,38085074311364760144543774),(462,140754200477877),(467,3383655),(470,1148522920622260386),(472,999899734335545494),(477,75566940623001156505231541),(478,633901773896676369315980345541),(487,1139534415078768836),(491,1153060607592603709),(492,887298196832829572),(493,896305396087570564),(494,950348591616016516),(495,124804368744580),(499,77380440032891391016607912),(500,14093884498192089202719),(509,1026937276964839556),(514,1468220762757849094),(515,1468229559052197894),(523,122060220784775),(526,1035945575865442438),(527,1062975419496824969),(538,15053020595190753755202),(540,923326993851793540),(542,1040453574143000735),(543,932334193106534532),(545,2109620680803662948188856632287240),(546,986377388634980484),(547,93091014622876103306788905),(548,119860593524899),(551,37783433336941040001228877),(552,172884213875445638383925584918761343156265),(554,3969686470582679748221268326546125840978395172),(561,887303695062114436),(564,72544293960510362747117716),(567,13577312604388730724423),(568,279807698323500495343442067494),(587,1720444885033402430),(589,277330608654923736974124138512),(598,1153054010859290829),(607,2109620692288900960889202582781972),(608,7261870194180952373618037546737702),(610,1144046262788169905),(616,14020088513048594579485),(627,120960574849172),(630,1130537661654278292),(639,1103508914581086358),(640,69521167678161807717236870),(643,122060220711062),(646,140752589652175),(648,1026941673467609245),(649,129661795582611912733114394),(652,140203907219615),(656,1108007568553951367),(691,14093884496543895789647),(694,1720444884026613847),(695,1482885),(710,1135039063399170237),(712,9445881516149314142367),(713,881451091072486304541118472233),(714,1144037465621446814),(716,1071984270166769830),(728,16712081577),(740,63140865368410444705342629295335899156),(743,17181311037),(744,107599010140684363212816420),(745,8412674679793054531752),(751,1062977070777794724),(754,131401304367238),(764,14899929223),(765,77380661420841874503426226),(769,13208364209366676987945),(771,1040456870329131143),(779,140200014921878),(781,5192923331761572848956760110285004),(798,8486470663287281696936),(803,11364045560524539576340),(804,76473007717346079250292900),(805,127556637982889),(806,17613609726801645310645872814238875652),(815,1026940575633997924),(816,13429788191944442740780),(820,9445881522748665798861),(826,1080994217999302828),(827,1135039063399170220),(828,125906229543045),(835,93695551328666912121233430),(836,38387896242220013063675951),(837,15053047628335000698926),(838,9445881510100389503144),(847,1144046262788341966),(848,1080995317645164718),(849,1144046262788145326),(850,1144045712428351662),(852,132506252386461),(863,38365811920806453636391324482660539411576364630033),(864,636377351706831180215142916232),(866,9445881521099197178046),(868,8892402627796626940069),(875,309517654471344368206515503124),(877,1099006416478945428),(878,9445818463007429746864),(921,17181909224),(922,2271904730338006202848682145497134),(923,1761415),(929,954862087519248519),(935,1144052860663316666),(945,139102516822221),(946,1153060609002840221),(950,1153060608667254972),(952,134152566751389),(955,1121523314164293729),(967,14295728309),(968,125908847091925),(970,17114833145),(991,1711436585125765173),(992,1121531005711491109),(993,105014636109975),(994,981897982156111924),(995,124824616379946375282081811),(996,1823994134176776196),(997,314474553079800153585719427120),(998,75566866777478066511241399),(999,38388006967746293205024828),(1000,126035128795207673676472340),(1001,1153054010859249871),(1002,3514653),(1003,3547445),(1004,12147892357),(1005,14093884489946423287870),(1006,9445872513900344090685),(1007,9076847541189870796937),(1008,1121500773102297238),(1009,1121496924677243028),(1010,1751958533056086060),(1011,1769972931565568044),(1012,1108016912255041711),(1013,999899734738272415),(1014,77380587633871626576560285),(1016,1153045213625295005),(1017,633902378359608698477062373582),(1018,1153054010859167901),(1019,3547421),(1020,3383583),(1022,136904768676053),(1023,140749770711190),(1024,3514655),(1025,105015844151461),(1026,74357719601440899416244374),(1027,136905774579814),(1030,1144046262788087982),(1031,1153061708783009975),(1033,3547433),(1034,14499618272979467206722),(1035,122408425186410819356295234),(1036,1720444882952609823),(1037,126035018123768025208995866),(1038,314474553079809160784370073648),(1039,1842030525603495980),(1040,1878068121400131634),(1041,1153061707843035311),(1044,9371909852130196578344),(1045,3514711),(1048,943342954769967026144683524116),(1049,1711436585126027349),(1051,517249969098023311461261407400700556984364),(1054,2576175538829575279709225532833823),(1055,3350841),(1056,9003074085041173471428),(1057,76171477301769266433286320),(1058,1085494518890414276),(1059,968387732626989206),(1060,604186074354943536044875022504),(1061,14429888659),(1062,1144031963700273247),(1063,3252551),(1064,1121517267924459668),(1065,3318085),(1066,3099395315889445421062),(1068,80273342496875),(1070,77380661308227141451923604),(1071,1945622115810689074),(1072,1107986125593690247),(1073,139102651064525),(1074,1121499673590669445),(1075,9408979023553701462238),(1076,136905708437729),(1077,1143997327339405366),(1078,1044961022799683748),(1079,136905372737705),(1080,3514709),(1081,314474553079809160784839688240),(1082,9335097462319832473764),(1084,1121500773102272671),(1085,968387732627292295),(1086,8560320698775009263749),(1087,1121531010141839510),(1088,3137895),(1089,756685010740740136),(1090,16712106215),(1091,1026900988382969956),(1092,954843394345042004),(1096,3514721),(1097,1134987379439861884),(1100,1121524412534521910),(1101,117112082825397),(1102,3481957),(1105,1121523862711795808),(1107,3449191),(1108,14020088513050473963580),(1111,314474552489409743442361442333),(1113,3449175),(1114,1143994578694602878),(1118,1153045213625245893),(1119,1040435979809554582),(1120,633898146676441616215547707565),(1123,74357424264358147099336872),(1124,1080944183911415920),(1125,963850593599782998),(1126,819735405523927094),(1127,1035908187637710950),(1128,1008886589873487968),(1129,810728206269186100),(1130,8458527408431780868292013197697044),(1131,107598382910851808959569961),(1132,1032473428561865710277509947433),(1134,38388006967746293204910118),(1135,419245489656327940694835022079390155702278),(1140,9445872513350588866728),(1141,73752887527039391577047177),(1147,711654512695975969),(1149,1121518367436087446),(1150,136354073264332),(1154,139102516822173),(1155,132506520920197),(1158,8855464055267173736489),(1160,8838937844706456308254810157446419722999414005042991549743142),(1166,120960573808661),(1167,134152566628380),(1171,117110136520868),(1178,14093884498193834369118),(1183,140204712960173),(1184,711649014467035166),(1188,1121531563521925289),(1189,118207634505758),(1195,1148557009174192318),(1200,1148557009375518910),(1202,99515802632276),(1204,9187550532977523703905),(1206,887309742778802308),(1207,140754200207543),(1208,136351724003460),(1209,125908847075538),(1211,1148555360644874430),(1213,9445872508951535780027),(1215,990909030104211589),(1217,16980582631),(1219,13208364209916567396390),(1220,37783101282014371540017193),(1221,8560329705973257527465),(1222,1031427681311695017),(1224,108203546837467422882455593),(1226,13208440776058035019846),(1228,118210789040294),(1233,14130485214428430483478),(1240,13577312605488242360365),(1247,1148541615004549255),(1254,139104060448925),(1259,10067542151),(1260,77380587633871627382128813),(1267,77380144857966263972266129),(1273,633901773896676373164203933900),(1275,1121513419298078868),(1276,118209782136967),(1277,574473093641759578005508784260),(1278,77380661434358717948068013),(1279,9408663734191759048854),(1280,16980582583),(1281,959359089606967336),(1282,77078356133923176916361426),(1283,132506252263593),(1284,7708197100478707265419444872511524),(1285,16711983287),(1286,8855473082259450224692),(1288,38388006967746293205008422),(1290,7859263343234412232836),(1292,42540427933790804778730348264128422098),(1298,13208422760010325221414),(1307,945894393560867997995703713830),(1315,20771337609745775615891122542405337132),(1322,114361021636750),(1328,117108055801989),(1334,9335115478367811158180),(1336,1134987379641188476),(1338,1139543212245614780),(1340,139103321890992),(1347,1044962121102721159),(1348,846776247090651269),(1349,1720444885033271358),(1350,14093884498192558907423),(1351,10671497351),(1352,140200551743650),(1353,1720444882952806462),(1354,144296839210555928168030771995941166981159),(1355,140202833838288),(1356,3416421),(1357,13171484235866900856880),(1358,1148536116574019782),(1359,3383639),(1360,3383607),(1361,14093884498192760234015),(1362,3416445),(1363,16980582646),(1364,38388006967746293205024816),(1365,1153061708313116883),(1366,945879886450947030959788580886),(1367,9187519004480523124904),(1368,1153045214564933789),(1369,309521885785468468857410125844),(1370,93694961032856553415680031),(1371,9445881522748330311893),(1372,1148539965200285846),(1373,140202162692255),(1374,1098977826827509908),(1375,3383679),(1376,3137917),(1377,38388006882168002063015965),(1378,38388006873161902319960095),(1379,1040432131183132807),(1380,123709488226454),(1381,1098995421160833157),(1382,14295302277),(1383,3121521),(1384,309521886228302930912586989648),(1385,17181909223),(1386,16443154556),(1387,141303955292256),(1388,8597151127729539006632),(1389,314470321470415540720478142508),(1390,9445872512251077689564),(1391,1153054008375787679),(1392,105014904504479),(1393,13208364209916567396422),(1394,1148557009576755388),(1395,73752887527039391577047172),(1396,810716109090488360),(1397,1866130252360779871084523250941964),(1398,1153045214363574429),(1399,141303955308668),(1400,1139534412930891924),(1401,1148505326489878670),(1402,2576175533993503016825790451154975),(1403,1860053722890649650),(1404,140202833854684),(1405,3449141),(1406,11437661403332273954866),(1407,17248010364),(1408,886432171444096440866301599782),(1409,17181909161),(1410,140749702610984),(1411,140748091883550),(1412,3416405),(1413,9003074083391570215081),(1414,77380587620358628872519861),(1415,9076843046387410722982),(1416,15827743316089871400992),(1417,1108007568553951415),(1418,968378385771675798),(1419,15348127970173423058976),(1420,127008023134358),(1421,140754468937974),(1422,3449173),(1423,1866192158128120523177374324523020),(1424,1099002018432434381),(1425,9445881522748867313852),(1426,1121518367436087431),(1427,4340960596770880803947945057755282),(1428,17181909233),(1429,81919253839900),(1430,102266461036706),(1431,120960574922900),(1432,140753663131817),(1433,9187541525778134745284),(1434,140753663434972),(1435,136905774579798),(1436,756686656652083240),(1437,14130714927699797540944),(1438,3023207),(1439,136905640345652),(1440,819737051435286580),(1441,136905574121655),(1442,136905573720233),(1443,136349441753140),(1444,9445872508951536042172),(1445,16980549716),(1446,1134989028035821620),(1447,1143996227424780340),(1448,1080945831702069300),(1449,136904768659639),(1450,262470492037476332793191841836),(1451,140754200461527),(1452,16980549684),(1453,140754200461495),(1454,732891939054749636707565772838),(1455,140754199961781),(1456,136905708437673),(1457,1153054008510218409),(1458,968383332164452484),(1459,16711999713),(1460,140754602557599),(1461,7748722306208515335563014614532116),(1462,1108020212937572502),(1463,633902378470248625024578281678),(1464,1148522370866495638),(1465,8560185559446818193543),(1466,1153061706769121439),(1467,633901773675207329297907171490),(1468,1108020210789826710),(1469,127557107761288),(1470,9076843046387410083975),(1471,3416373),(1472,136349240836228),(1473,1153060607593439420),(1474,140203907260578),(1475,14295670920),(1476,3481959),(1477,963870386419851397),(1478,127554691555464),(1479,8560316187477793742984),(1480,125909182636167),(1481,11400641839687277518884),(1482,309519165776233355535515557929),(1483,1720444882952871998),(1484,116010759012502),(1485,7010478902823754031246),(1486,1148518522240155798),(1487,1819512527466643500),(1488,17114800372),(1489,86321730314376),(1490,1153061707440586911),(1491,140752589643931),(1492,1139534413065109649),(1493,1121499673456427156),(1494,1153024870982107281),(1495,1153051811836035277),(1496,1906700024235119248655621244010518),(1497,83021986971678),(1498,703187724824897537175839735820),(1499,954846142989500446),(1500,1080995317645164735),(1501,1153060605110067362),(1502,132502493905032),(1503,314470019239010186554421731369),(1504,140754468339869),(1505,3121461),(1506,3121509),(1507,309521885637763895933809229853),(1508,14020097521897922011165),(1509,77682671352606235182931997),(1510,117111746961556),(1511,10067542161),(1512,136905708339413),(1513,106389051217826614903808017),(1514,255046175978743031858834210824),(1515,1228945),(1516,7748766888976957276835357435682910),(1517,38388006895683748747452445),(1518,9445881522749001547998),(1519,9445872501801488810146),(1520,1157562007659987028),(1521,2531625),(1522,10537205893),(1523,1116972981131706408),(1524,1108003719121903763),(1525,126035128867289459990429732),(1526,3449143),(1527,12618253041643951898694),(1528,3137847),(1529,74357498236005667501957255),(1530,2231322579063421455341686649856038),(1531,262468981064678267941168398340),(1532,15100870713),(1533,623995533130310267332200071364),(1534,1107986125593870486),(1535,1724947384947671100),(1536,21104030014091576947150446275720454180),(1537,1589839396126556220),(1538,11363464596172743024676),(1539,981897982156251301),(1540,9445881521099733999775),(1541,140754200223957),(1542,1139531116677685405),(1543,76473561146694288360972484),(1544,11437260579666835972134),(1545,3991983132392807325053001755931206494487461892),(1546,314474552489270129104798400543),(1547,1153054008040243357),(1548,633901773527669423098173825172),(1549,1121524414547886164),(1550,9445881522749001416894),(1551,1148555905367113890),(1552,1153018272503029917),(1553,1153058410315186357),(1554,1384598),(1555,140750106255527),(1556,631425591254555267487008948396),(1557,8191210155471250104470),(1558,102266460979345),(1559,3547447),(1560,12617908287),(1561,14093884491596093440062),(1562,122060220211335),(1563,940942028867007175288410374204),(1564,314470926191642825358326612016),(1565,103915996954786),(1566,13614134027244725207072),(1567,127008694296791),(1568,93696436884972440863948831),(1569,123314603042287727034376258),(1570,8117414155483744444549),(1571,111225344864159682825683021),(1572,1720444882952634419),(1573,3481897),(1574,12752126013),(1575,12751183921),(1576,2576175538829796645141711352627231),(1577,9445881522749001547966),(1578,11437233557519181594646),(1579,1098995421160382485),(1580,127552476291141),(1581,140200014946454),(1582,1130538760830238870),(1583,38388006873161902185701407),(1584,2150128559605231334346751075393563),(1585,15385147574504980783196),(1586,9408965508355497320607),(1587,3166850113202627131669033295454382120826470417),(1588,1711436584052031539),(1589,126035128763682476284878877),(1590,63475173286816934754680979),(1591,129359674799147903906914324),(1592,9408947495607328972962),(1593,1286277),(1594,139102651064477),(1595,134705678311574),(1596,1114135),(1597,14020088513050473963612),(1598,1108007568553975958),(1599,16711999701),(1600,314474552489270129104999727135),(1601,14020088513050473570349),(1602,10537320581),(1603,7932901679850289528979),(1604,1384596),(1605,136905708339381),(1606,9371765743541136334889),(1607,140204444647649),(1608,314473646385435442613234032681),(1609,11474145060614866092052),(1610,1013430876867526815),(1611,1121530463003271337),(1612,2190757759251544524219286053765156),(1613,1107986125593763990),(1614,1117018059497611305),(1615,1121530463203934262),(1616,8356662278590716477052135865229353),(1617,9445818464106941358256),(1618,125906229543069),(1619,136349979156614),(1620,21103725755664602793293956060455157782),(1621,9187582030679942570025),(1622,1153025970359517329),(1623,9445872513349582291125),(1624,1153061704957182097),(1625,136905574064311),(1626,1080994217999442092),(1627,8412535051706494820393),(1628,14093884496544566927454),(1629,9408956492909435797708),(1630,262463237744553761983627837444),(1631,8412679160296561352741),(1632,614087781132905173920030982280),(1633,9372081014208897974367),(1634,1116971880008785961),(1635,140204712845471),(1636,1026918033095172228),(1637,7527068804979180544132),(1638,136904298651829),(1639,140754200477909),(1640,981901280825409620),(1641,9187577559523157352663),(1642,9445813961054250926224),(1643,136905574064343),(1644,1607853794636169276),(1645,9076811512392852299974),(1646,108202698242201285109932073),(1647,1108009218089869510),(1648,136901010202788),(1649,118210789040275),(1650,139104932864183),(1651,14093884489946423025695),(1652,13221675141),(1653,114854926547896832396795933),(1654,103915527094429),(1655,38387564200851427920691238),(1656,1121522215256899720),(1657,936862535100989575),(1658,9445872513900143747292),(1659,1228933),(1660,77380587633871627382005948),(1661,136905708339429),(1662,140202162667727),(1663,16711983319),(1664,1008926177124515936),(1665,8783305930102920443747412010647574),(1666,139104395649186),(1667,1117015317564457119),(1668,134152566751365),(1669,14093884498192089145375),(1670,9298239956233342033961),(1671,16711999717),(1672,959370086871089300),(1673,140754200436967),(1674,93091014604860055328464916),(1675,140202162692303),(1676,16712007905),(1677,1153022121733275805),(1678,13208422760010325221446),(1679,93693817303195486557224967),(1680,1144034165945630846),(1681,108505778278851482113851423),(1682,8855391997672062066729),(1683,1148557009710989502),(1684,140753394696365),(1685,1148550408748531871),(1686,140752589652173),(1687,140754468741325),(1688,3449189),(1689,132503634845858),(1690,9003038028203050729620),(1691,1085481869137510536),(1692,75564874335441879278280861),(1693,114362497957957),(1694,140200014921894),(1695,103366240837765),(1696,8117414171977157157012),(1697,9445881516150320914622),(1698,9150625492690382504068),(1699,1368199),(1700,995408230879887496),(1701,1153018273174143135),(1702,1121500773102297223),(1703,314470019275912684102266372134),(1704,140750106321055),(1705,9445872513900143747260),(1706,8855473099851636269140),(1707,14429905059),(1708,139100905914530),(1709,76773726359070265446875294),(1710,1067474069576982676),(1711,968383331761438748),(1712,124807187701924),(1713,1108003719927357575),(1714,1745029),(1715,1135011022027219100),(1716,122060220391559),(1717,107599010140684363347304516),(1718,118209782030471),(1719,208924121587772),(1720,14020097521898996146236),(1721,940910600596194861120471334972),(1722,1032479775865302696979031826468),(1723,1711436584052031547),(1724,1044952225498071173),(1725,1148557009576886460),(1726,9408979022454189424813),(1727,118211661512887),(1728,1603340298196131876),(1729,93693817303195487094300710),(1730,140753394712749),(1731,13208337187768912715823),(1732,77380661380308928101482672),(1733,13134568226422474448964),(1734,8707908163811694452869),(1735,108312969494662),(1736,631424986976139917556459077794),(1737,14765695109),(1738,127008023158934),(1739,1720444884026376251),(1740,1148550411634393254),(1741,8043748802220791185540),(1742,59847953106111429574983815),(1743,74357830281905344559374511),(1744,981902380337037398),(1745,118211594346631),(1746,9408956502805040504967),(1747,1139547059999326365),(1748,990909029970133125),(1749,9408947495606255190178),(1750,1139548711078707404),(1751,20771479616327491572077834781940203566),(1752,17181909221),(1753,1139514621787815964),(1754,1085494518219407496),(1755,136355616866513),(1756,9261364528668149719208),(1757,13355778183),(1758,9372080983420290474079),(1759,127008023134343),(1760,2941239),(1761,119688342092277903713206338),(1762,1044962120297414791),(1763,111225787599528250737033264),(1764,15637979284),(1765,134153036538019),(1766,1130537659036631188),(1767,1080983771162443888),(1768,2292179711696774801765023678332960),(1769,128108407267525),(1770,1711436585126035547),(1771,127008492937366),(1772,1108003719927685279),(1773,8560316187477793636484),(1774,609136625549358428175966994566),(1775,72544109475047531231707272),(1776,127557309087877),(1777,8560316187478465282246),(1778,1711471770639106140),(1779,936857587298787463),(1780,923346788416626824),(1781,112713230590085),(1782,13245041498890371907606),(1783,943344466148634024904693162025),(1784,8523395679379461947524),(1785,1720444885033402462),(1786,77380661420849022000152751),(1787,140204712902839),(1788,1144046262788169902),(1789,1468220762757849127),(1790,13208337187768711651407),(1791,1107986125593895081),(1792,140202431144134),(1793,9408947495606859612358),(1794,981886983952621719),(1795,1153058410180968679),(1796,14295416979),(1797,2040049),(1798,62871669684270893469147278),(1799,9371954918370355814558),(1800,67102983763327300746215558),(1801,140752589668559),(1802,140752589545631),(1803,314474553079800153585719410768),(1804,68010157743384189075587206),(1805,14429905044),(1806,1148550411634221218),(1807,1724945734069534770),(1808,77380144830940816776732848),(1809,140204444524769),(1810,15975623494759893843988),(1811,1499271),(1812,1302663),(1813,950348591616041092),(1814,11363865418738468012068),(1815,118211795378312),(1816,14429618323),(1817,14295572637),(1818,1148554806929318056),(1819,118207433212039),(1820,735374770530772821302925762601),(1821,1108013615867904159),(1822,118210252169382),(1823,16712122597),(1824,14429520007),(1825,74357424264358147099312296),(1826,140200014823574),(1827,1108003720128938134),(1828,1080995317645303982),(1829,7342533810797765787782),(1830,140204712829085),(1831,1121523316177100897),(1832,9187586565073077551302),(1833,314473646385435442613838397520),(1834,135803981824147),(1835,855787295776981137),(1836,9076798001592157913238),(1837,12282224776),(1838,1035925232349929606),(1839,1616862093402554430),(1840,13134590746619634556964),(1841,140753663434974),(1842,1035945575865442455),(1843,136904298971356),(1844,1098999269653364869),(1845,1121517267790217349),(1846,139103322226908),(1847,314474552489265612859512143894),(1848,15385134050509878386741),(1849,14429905032),(1850,11363464596172743024660),(1851,123709958095053),(1852,11342610565),(1853,120960574529669),(1854,9076870068535266394319),(1855,1148545463832297679),(1856,9445881521099398504670),(1857,123709823836367),(1858,1071984270166999255),(1859,1153061707440644304),(1860,1044928033289470087),(1861,15369674899),(1862,77379554490082365961134230),(1863,16175079644),(1864,93090424327065744601137181),(1865,125908847075476),(1866,1040449725517054102),(1867,1067452079008948356),(1868,93089354384378223936118804),(1869,954849442665644116),(1870,9445872513900345000093),(1871,1108020211259728038),(1872,125908847075509),(1873,16712081639),(1874,1144046262788145329),(1875,2924853),(1876,1108003719927685270),(1877,139104932577468),(1878,130304880115885),(1879,302086991293749620346058063892),(1880,140754468937943),(1881,16980582615),(1882,1098999269652856979),(1883,1108007568822427798),(1884,1153061706366836926),(1885,70126147096801536703266948),(1886,1085495068646211720),(1887,8560329682331811217544),(1888,114362498449541),(1889,16711950505),(1890,16711950393),(1891,136904768790711),(1892,2150190453584401461496005454520324),(1893,61149619874779626261293144548225712176),(1894,9482747982151360766126),(1895,1040435979809603750),(1896,139104932921575),(1897,9445881521099398504638),(1898,1153061709118423223),(1899,122060220711071),(1900,18777597050402363529304283675741339692),(1901,1139543212715376797),(1902,123709689569415),(1903,108202919607636518030991401),(1904,633901773896676362166604251298),(1905,1139547607070425236),(1906,14020088513049064284205),(1907,131957436235919),(1908,1153059509826412719),(1909,9297983254904349687932),(1910,76473302878739515617616004),(1911,17114095670),(1912,1108003719927611575),(1913,77380587606841230236229800),(1914,1153060608130064552),(1915,127005875388591),(1916,1098994319703179412),(1917,9445872500152221376674),(1918,125906632220841),(1919,77380587588826833874034836),(1920,140754200223925),(1921,8043708269823003770934),(1922,1130538761300140182),(1923,68010121075104613951520822),(1924,16711983329),(1925,1135026966690889852),(1926,1135030815786934396),(1927,1035947774888738918),(1928,13208620918393929523301),(1929,1148522921024987298),(1930,1153061704487477410),(1931,14093884498193632993367),(1932,1153061704151875741),(1933,132506252247209),(1934,1148541611380326557),(1935,8043708269822064246824),(1936,1008892638194090080),(1937,13134568226422474448932),(1938,940927521757099717952000139300),(1939,134152566628500),(1940,72544367756494956485927062),(1941,1148541612185690274)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x71c0e28b9d12d5 0x2e7677589ec8803 0x34bc775c0131e3d 0x3c0e0098f029e3f) (w 0x1aca796c39b04c9 0x1ecc77d4f2f8d02 0x35606a81a89df7 0x3bf43188b2d049d)) (q (w 0x49c0c341a983ca 0xf341648ae0830f 0x2cb46a54efd878e 0x1ecc77e837b06d6) (w 0x3cb61d08f2c9dfb 0x3cc63858dcb1df5 0x61a799c6850ef5 0x160c3e24187802a))) (q (q (w 0x1eec60b4f358af2 0x3a40788cbc9e6f 0x3cee0818c889e73 0x70c4b387e31325) (w 0x4a467288928fc7 0x188c4e44f3d8266 0x129c1f7842c9e7f 0xb8c55e8bfc9e83)) (q (w 0x37fe6ff8c3a957b 0x14d41f1808d163d 0x2c7e1718dfe8a6b 0x1fb26ffcee70355) (w 0x1c644a447ed8f56 0x53c2b789709e87 0x1c145b04f45810a 0x3d167a287191e8f)))) (q (q (q (w 0x27447a4cec31389 0x381a7a2c50f1e8a 0x393c4e44e078c46 0x22a2727ccb90ef2) (w 0x4b45c04f4b959e 0x14f447e4f4d824e 0x3d4644089869e9f 0x16042bb854d11f9)) (q (w 0x3d562b78f4c9ea7 0x30927abc4b70b71 0x160c47e4f559eaa 0x5960b28e189eb3) (w 0x99268ec67d1a39 0x21d41324e198ce2 0x281c31b8b729eb7 0x318c53d4b73810a))) (q (q (w 0x342c5b988ed18c7 0x60c54181430e72 0x27ac2778f2b184a 0x3d544ad80851326) (w 0x292c79d89390a6e 0x2ef46314b738a1e 0x1ce46858d4711da 0x3cac0c18a831702)) (q (w 0x264c4f58b7303c6 0x14dc7aa895b010a 0x143c5258f3b1272 0x2dcc0d48a5896e7) (w 0x2e3a5b9c0851326 0x2a025dec6250826 0x143c5258b731df6 0x3d6a5b9c9931e8a))))) (q (q (q (q (w 0xa6c1b7898d1ac2 0x23321b7c24b049e 0x1c445a498d824e 0xfee1fd843298c7) (w 0xa6c5c780630441 0x18e4670824b061e 0x2d8438a86ef010a 0x11e41fd4f2b8e0a)) (q (w 0x10721fdcddb086e 0x376c1fd8f3b9b76 0x1ccc3608f2b03c6 0x1d9a360c6eb0e2a) (w 0xdba5d7c9f3175e 0x1b021b7c1e5171a 0x134c31c8b61010a 0x2c32360c70509de))) (q (q (w 0x31643594f5586ee 0x2a6445c82b10b9a 0x18c45283a7049a 0xfec1fe841d132a) (w 0x78c2de867d1bb6 0x293c5218a490396 0x1eac3d48f2b1482 0x2144c18b0306de)) (q (w 0x143c36087950c72 0x2dcc7a284ef09a6 0xdbe38a894883c7 0x365a134c2690d59) (w 0xfee3a082df1c3e 0xc2417281dd04c9 0x29a20eec36d061a 0x8142f8436d8f42)))) (q (q (q (w 0x195c6d745cd8d02 0x1d0609388d28d83 0x5a4a4c27f0799 0x9325b9c53d0a9a) (w 0xeac4bb49fb93f6 0x36be3d68e0698b3 0x3d22703c6d108a9 0x78e0f189d10a1e)) (q (w 0x22f270fc4991229 0x3cae78d8a070962 0x177a7a2c54d1e9d 0x23f27a4c66507da) (w 0x15627a7c5770b02 0x323c53f4f5b8a2a 0x7941854f5d9492 0x14ec2a587c49ebf))) (q (q (w 0x10cc23c841c9ec3 0x19ec2cc4f63885e 0x13fe27f8f429ecb 0x3d9e0d68ee70f25) (w 0x3d8a7b4c4a711f9 0x4cc0f383f51d7e 0x3afe042863112e2 0x3dae36f86eb0bc1)) (q (w 0x26327b6c1e707ea 0x49c45a498d825a 0x397c4c34f6f825a 0x3dc614d8220930f) (w 0x2d527b9c24f0496 0x33ea299c5330a52 0xd4c6184cfb8c5e 0xebe1d78c2a9863)))))) (q (q (q (q (q (w 0x1b3a615c71b1bfd 0x30ac6044dff8952 0x3ae447e874b174e 0xc442da85b708b2) (w 0x23f2615c3ab0b0a 0x188c3994f758aee 0x3de6380872c9eef 0x3b54407820b1c91)) (q (w 0x392637386e11a7a 0x29027bdcd19149d 0x2b0463d4f7d9a32 0x3d961fe8f649eff) (w 0x23f27c0c12f12b5 0x23f27c1c53b0a96 0x34bc2da8e150a76 0x3e1e6978a4a9f0b))) (q (q (w 0x3e2670a857911f9 0x3e2e4ad812113d5 0x292a7c6c69b17b9 0x3e1c7c44f859f0a) (w 0x2dda7c2ca4b1f0a 0x3e265e0837d0586 0x3db20bac17702e9 0x264c5dd41778c62)) (q (w 0x37de6fb8a829edb 0x9be19d826f04a1 0x11219dc0ef1279 0x209c1f28f8f874e) (w 0x16f471c82f9097e 0x3e4619a82d903a6 0x3720edc1d103b5 0x38e411d80451b82)))) (q (q (q (w 0x80416c81d304be 0xd344f140dd866a 0x24946d987ec9f27 0x1bfc374871913be) (w 0x225c4098f8e8fdb 0x16f40e985cb1142 0x24fc5484db385b2 0x2b927c7c78d127f)) (q (w 0x1aec6384f9586fa 0x8ae550822a8d77 0x1d143c584871839 0x31c66948674983b) (w 0x16dc70a853b1e0d 0x15e47814d298b6a 0x38547b08e669e0f 0x3e5e3d68d2f1e6a))) (q (q (w 0x3e661958c271c85 0x25a27cdce9911bd 0x9f45484f9d8cf6 0xdf45e08b23078e) (w 0x3e8615386a09f3f 0x1bfc77d8caf1de5 0x1662779c3770f5a 0x19ac5484fa38d22)) (q (w 0x271411889ce9f4b 0x3ea613f81ee9f4f 0x25864b08fa51645 0x34ca366c6910d99) (w 0x24e27d2c3c91a72 0x1a0c7034fab8a5a 0x20643bf877d0d0a 0x176c77685e08efb))))) (q (q (q (q (w 0x153c7c44e078e0e 0x3e260398b809ddb 0x301a7d6c05f0c09 0x1d1c69983ed0dba) (w 0x932603c5dd0bb6 0x301a7d7cb8d165a 0x1c1c6a9897b0de2 0x1a744ab4c078cc6)) (q (w 0x2e360428b8c92af 0x312c5c481d50089 0x16f441a88391532 0x1a827d8c2d903a6) (w 0x2afc51b46a18542 0x2346334fb3874e 0x2a444ab4fb582fa 0x301a4abcd5906f6))) (q (q (w 0x19c2164c078c52 0x3ee673889ca9f6f 0x3562746c5831d19 0x34ca349c6c70d26) (w 0x102c7d1497b92f6 0x303e1f68c0e9f47 0x2ef2366c49f0d99 0x19ac132407580ea)) (q (w 0x20163918804977b 0x39f27c4c07d1f11 0x312417c4e7d8d22 0x91a7dec8f31f77) (w 0x183c7914fbf9f62 0x1d1c2a1876e9e47 0x3f0e5ad89e89f83 0x1ab27e2c60f1f21)))) (q (q (q (w 0x2a8455a4fc79176 0x2a6e54d8e609f93 0x389c45a886b0331 0x38627e5c9ef18e6) (w 0x155c3b34e198e92 0x34a44a34fcd8cde 0x2fc46194d2993be 0x34bc6944fcf848e)) (q (w 0x34bc79a4d2993be 0x3cd670a8f610b6a 0x1db27e8c45b13e5 0x38661b8876b1c32) (w 0x3b627e8cfd10ecd 0x3ca46324ed98cfe 0x16d21dac3b5025e 0x73417a4f299eea))) (q (q (w 0x31160808c449eeb 0x3e1c3b5850d1b59 0x118a6d6ca4b0a9e 0x41474d4463806e) (w 0x3f4e38b83469d37 0x19e20cec7210339 0x4bc4c6467985c6 0x3d263148f48931b)) (q (w 0xe127d1c61d1f45 0x1e9c60443858c1e 0x1d963d787649813 0x39f26cfc7231b3d) (w 0x1c1c7e64e7d8c3a 0xf561ea8bf69f9b 0x36421f3c70307cd 0x1c9472c4bf78e3e))))))) (q (q (q (q (q (q (w 0x1ae055806a9b23 0x164a12fc33504bd 0x3c0b245938c1a 0x77679381dc82cb) (w 0x9270cc7071c31 0xf441164025866a 0xf4619a8b94845b 0x10f25cac3351c71)) (q (w 0x1e9c42e443d8afe 0x38e63cd8f9e90bb 0x30aa360c63f0d81 0xcd47d84c2b8f4e) (w 0x3b663208ed89cb3 0x37a5fac60f17e9 0x183c6d940df8756 0xfee1c683fa9b67))) (q (q (w 0x11254dc60d1535 0x18446f7404583a6 0xf4e1e98a949bdf 0x76a053c1b1014d) (w 0x360422a41db866a 0xa1c594867488ab 0x118439985d50ed6 0x151c3b386ed09ca)) (q (w 0x1eac37f8ccf0dd2 0x91e19a82468bab 0x31aa54ac3771e61 0x3d40c34c6b86be) (w 0x39663078e58830f 0x3bb206fc7a501bd 0xcd40224eed8f66 0x3c9e19a8fce808b)))) (q (q (q (w 0x3cc637f87ab0699 0x2ef23d4c7a91651 0x2ef63b5876d0e92 0x18b452e437186e2) (w 0x389c790814a9f3f 0x3c7a7d8c951025e 0x3c1c6944f1f9c2a 0x2eba694ce151a5e)) (q (w 0x34a25d7c7470a76 0x3e445204d29831e 0x36c44ef8a4f0c16 0x2d6c5d08a430e66) (w 0x3c1e4d489c5069a 0x2a9a7c8c79513dd 0x312c0224807900e 0x20b41f28fcf874e))) (q (q (w 0x74c17c84bf104e 0x26e27eac2d90b7a 0x1e544ea4fd78f2a 0x182c4038fd71faa) (w 0x2fe46728f911a32 0x1bfc28787ad1e0e 0x34643ca8f9e900f 0x143c3d68f07100e)) (q (w 0x13e476f48078dfe 0x80441a88a50632 0x31c663887689f23 0x10b463380811205) (w 0x1f541c283e107c6 0xa2c416882f113a 0x31c41a98d5905fa 0x11b424e85b70902))))) (q (q (q (q (w 0x27cc5d785251e06 0x34bc31986e90fda 0x74c68c8aa7128e 0x25ac4f28f931a52) (w 0x2fe43d686ff133e 0x2ad23f6c5c119ca 0x3c3c70a8955072a 0xbe44138aa11a5e)) (q (w 0x25ae16c81d31f8a 0x31c455a83531925 0x2c1c69786e9072a 0x2ebc4b58f1f154e) (w 0x1fb416c8d190c66 0x17044038bf90156 0x143c3d68f071e62 0x283465447ed8dfe))) (q (q (w 0x18cc0908571072a 0x25142de860f0402 0x26744dd89c91a32 0x201c79887ed1f2e) (w 0x143c3d68f0719ca 0x226468c47ed8dfe 0x1eb468c8f069133 0x191a583c6ff0a1e)) (q (w 0x1ba47c88c7116fe 0x2a9c16c867d1a5e 0x26ac4e38a5114ae 0x2c1c30586330c5a) (w 0x339444c8bf91e62 0x1bfc28787ad1e0e 0x1cba323c8070fda 0x228c3d6862d1eaa)))) (q (q (q (w 0x143c37f87510f52 0x2ad2323c6470f53 0xb5c32347ed97e2 0x1ba437a83328c8f) (w 0x201e2bc8f588667 0x228e253849d0019 0x6b2583ccf91645 0x1c6c7c643b7876e)) (q (w 0x2ebe5bf8fba9647 0x3e8c366829b0435 0x2afc5d74bf18c3a 0x2042598d3a975f) (w 0x2fc2649c91509ba 0x301c52c4bf1814a 0xe540cf896b06a6 0x3e0c68289eb17e2))) (q (q (w 0x26d44c983650a76 0x3e144ad8a8317f2 0x191c2878a4b0f66 0x202c5d7880886cb) (w 0x54415e842c92d7 0x25ae0e9896a857b 0x1fec4008b7f1f79 0x22c57d8274975f)) (q (w 0xafc74c835b0caa 0x2ebc051427583a6 0x329c08b893904ea 0x19c0348151029e) (w 0x283c537896b047e 0x1a60e98613057e 0x6c27e80490f91 0x1f1c29a881f173e)))))) (q (q (q (q (q (w 0x45c4b887f9153e 0x1ffc41381b104ea 0xdf46ac82fd1272 0xe3c1cb83c706a6) (w 0x12f40e980690712 0x2fe44da8a0f14de 0x1ecc7c2895b0ae2 0x389c1b28a7b1506)) (q (w 0x292c4c98ba9122a 0x53a024c6470a1e 0x178c21383f512da 0x19c43b486f110ea) (w 0xf1c1cd8f2d1006 0xd2a034c707079a 0x13f213ac6eb0df2 0x1f5c54f8f9b0806))) (q (q (w 0x19f435788c51172 0x18642dc8a65091a 0x1784324864f0c16 0x54401c82750bc6) (w 0x45c4b8807d07ea 0x356449c828b0ffe 0x1c1c034835306fa 0x245415f804914b2)) (q (w 0x283c53784bd1752 0x15c45fc89b51326 0x292c3d98f8512b6 0xd9453d8a830a1e) (w 0x28c64940498c8e 0x1c1c6d6893902ea 0x7340e883fd14b2 0x20ac17c84fd03a6)))) (q (q (q (w 0x20ec5bf8b091002 0x67c55a8353106a 0x27ac16c83950242 0x283c53784bd0092) (w 0x256c2b88bf9136a 0x143c52587b31f0a 0x16da024c6471506 0x12cc0c0814f0346)) (q (w 0x2e0416a8b7700e6 0xf1c07b8c07053a 0xa642b7838117be 0x27445ac8a7906ee) (w 0x292c4c987b30092 0x3ca2024c6470a1e 0x160470941758a1a 0x3e1c0ba8f830347))) (q (q (w 0x1240baca4b0f32 0x19d2024c6470a1e 0x4544e68bc10592 0x5440c18c251716) (w 0x13bc7958f871eda 0x1240428a4b09a6 0x191c2878f850b82 0x191c2878a4b0f66)) (q (w 0x74675f8c24839b 0x5440c18b271849 0x13bc0e88efd1dda 0x143c525899309a6) (w 0x29643838049010a 0x292c77d8647039a 0x191c02489930a1e 0x8046f689908093))))) (q (q (q (q (w 0xac412f8a40839b 0xd345e08db11486 0x2714077892d15ae 0x1ea44d48a4f13be) (w 0x1243a88a010a1e 0x143c52541d18dfe 0x292a0e8c1d104eb 0x7460e8850f0f2a)) (q (w 0x1bfc1a386ef1a69 0x153c59a8efe8533 0x3740918318868f 0x1eac072834681bb) (w 0xe6e077892486cb 0xcec4ea44279376 0x272407789308677 0x191e077892e8a6b))) (q (q (w 0x24cc06e4649938e 0x3a407882d91cb2 0x376307820101de 0x3cd44a28d230c05) (w 0x80411880dd141a 0xd3429a8ce5084e 0x37632486ff0f56 0x37449080ef15d1)) (q (w 0x1243a883650676 0x3760e88bf90b3a 0x37219dc3fd1f6d 0x74407282990f2a) (w 0x7443d58db10092 0x24e43d9834681bb 0x12407289d101de 0x1ecc77a80dd03a2)))) (q (q (q (w 0xdf46d6429983a2 0x1244e880ef1272 0xa6438381d10b3a 0x1240728af101ba) (w 0x1ecc06e899303a2 0x1240728c8903a2 0x14ec2bc85b48093 0x1bac37c832c81bb)) (q (w 0xa6620983da83a3 0xd1e37886e30ed5 0x23521a6c12d0e81 0x184c7e3836596fe) (w 0x14d63a389f2884f 0x2b92324c3a51839 0xe4273467192ae 0x34bc40385b48e83))) (q (q (w 0x1ea652587b312b6 0x1c243a289d9156d 0x235616383c890eb 0xcba1b8c37d06e2) (w 0x33424b5c1c7038a 0x21b22a5c53b0a96 0x23f24e6c5bf0c32 0x9924ecc53f0aa2)) (q (w 0x1d8c47e4a79853a 0x21f255bc6f30e8e 0x2e7a43ec5bf03ce 0xbda1aac35506b6) (w 0x3f45c042db85b6 0x2ba660e89d886b7 0x1124009801707b1 0x1f121fbc3f907ee)))))))) (q (q (q (q (q (q (q (w 0x192578c53f0aa2 0x106620c86090916 0x2c9e07c810911a1 0x347a054c0a90189) (w 0x151c59a41238246 0x247417e47af8f5e 0x207c345491d91b2 0x2d6679688be8d17)) (q (w 0x39e07380eb0f91 0x39411f8be305f9 0x2dde0a7814b00ce 0x111a073c0e706a9) (w 0x2dfc68a435585b2 0x2ec441a81711753 0x2ebe2aa818882e3 0xf2c1e682a31ab1))) (q (q (w 0x2f8e07c84e897bf 0x174a324c71f0c91 0x1cca2e9c6ed0dde 0xb7442a43e787ce) (w 0x132427242dd85fa 0x232242ac7090a7e 0x3ac0224bf181f2 0x2dfc6258b891a2a)) (q (w 0xcd416c88351072 0x25864ab8960808b 0xee2649c47b0d95 0xa1dcc25304ae) (w 0xa2001c37b1522 0x8c68a4ca9866a 0x3c8c45088130fae 0xb6430781d31b66)))) (q (q (q (w 0x1f742234cf98402 0x3a723eec2d919f2 0x235a68fc7090aaa 0x3a9c17e4d2387c2) (w 0x36b62bb8e809a53 0x16425decd591779 0xddc7af45918756 0x1d1c1de88549b67)) (q (w 0x11241ee43bd8e12 0x7361ca81cc9bdb 0x38aa740c2c71ab1 0x364c27481490996) (w 0x4b409383d89d33 0x3a666c98e9909ce 0x1b3274ec1050aaa 0x361433a46cd8c3a))) (q (q (w 0x3616040842c8ceb 0x259a75fc2011f65 0x7e47d94dcb9b96 0x111c16e88d89ddb) (w 0xffc57142dd83a6 0x128477548d98cfe 0x4245f84efb8956 0x3a763848e9c97e3)) (q (w 0x25b6273896d0299 0xfc404286310865 0x3bfe37b8c0e9dfb 0x10ba781c63110d9) (w 0x21474583f10532 0x132c5f1429990fa 0x116c22b85da90fb 0x27340e1829888af))))) (q (q (q (q (w 0x4c77f87628533 0x21542178479083a 0xfc438480851dfa 0x2f8e00683dc939b) (w 0x30ca77fc1091d75 0x318a783c99509ea 0x2afc7834c6381f2 0x12a40064f07874e)) (q (w 0x39c2234f1f893e 0x33e452e40e79a2a 0x1f944124f2994d2 0x1df65cb877c8fcb) (w 0x992412c1371631 0x1d346cf85ff1182 0x387436286f10e96 0x1b161d287a50d1e))) (q (q (w 0x23063928b6d1685 0x185c5b6c6e71741 0x29bc51a8137172f 0x29826cfca7713ca) (w 0x131c2824f2b80fa 0x3d46b688589e63 0x24cc0a58cf7029e 0x1dfa499c13706be)) (q (w 0xca46c883890abe 0x3cd63928aa69adb 0xbac6b18cf710b1 0x4dc392832d0df6) (w 0x353c4428a5e9eab 0x1904321860b0e52 0x191449988a88e53 0x353c3db8a6a9a9f)))) (q (q (q (w 0x3b1c6458a531396 0x1dfc4768aa50e52 0xe240fc87250c82 0x1ca679a8a731eaa) (w 0x17f452f8e5f0be5 0xff43728b430c16 0x1ca42af85070a12 0x1c9432186410c8a)) (q (w 0x3d541c481f9026e 0x1b9431c8ad88be7 0xc7c2f98b570e66 0x24cc6b7431f9eaa) (w 0x272c6b688ed154a 0x29cc18f832f05c6 0x4dc39286411e6a 0x141218fc9e514de))) (q (q (w 0x37841ec45f38dca 0x28d418f8d9e8bfb 0x12a435286c8863f 0x16aa352c253086e) (w 0x7ec32645698ad2 0x139c77f84e48c9b 0x194430986ac8d93 0xe4c10289868e53)) (q (w 0x1ba43778d389267 0xbdc5e1875c930f 0x1d761af80ef0a6e 0x352c529c3671a65) (w 0x3f4211cc23915be 0x14ec3a384b112e6 0x34e65148b4b0992 0x1db26a5c53b1cd9)))))) (q (q (q (q (q (w 0x19ae3358d4f86f6 0x270a6a5c5751a95 0x3a7a6b7c9c10092 0x1245a54d9f8dbe) (w 0x15dc76a4e5f9476 0x352c6728a3a9cdb 0x2d6c69c85b89d3f 0x1ecc74f80491696)) (q (w 0x1244ba453b8a76 0x10242824d3992f2 0x3b1e24186ca9d3f 0x384a74fc57b1d3d) (w 0x366c4224ed58af6 0x346e78f0f07b2 0x25e277fc013002e 0x33945144f0f9aae))) (q (q (w 0x4dc51d4f358a8e 0x1ecc0348d590ffe 0x124787804919ca 0x5c08a40699e6a) (w 0x4dc76a814b19ee 0x28a40248a3a8fff 0x153c3ff8ce51e1f 0x3bd42a3853b1a5e)) (q (w 0x452034c7b300d2 0x2eec54a81830016 0x153c03480851912 0x3bc2034c7b30a8e) (w 0x33440248da10e4a 0xf641ed83dd079e 0x14342248017001a 0x1ecc7138d2f00d2)))) (q (q (q (w 0x12466840698a76 0x1bdc304453b9b42 0x2b722a7c7210a0a 0x1b7c2f947ff8dbe) (w 0x352c69788fc8be7 0x2a563d98eb11daa 0x317256ec803078d 0x14742cb4bbb8dd2)) (q (w 0x172a28ec5070a16 0x23bc54c88a7044a 0x24d433e87cb11da 0x156a112c6510b7a) (w 0x1c4427384eb0a2e 0x317604089008a2f 0x1f447c81270031 0x5440a583390102))) (q (q (w 0x23e61bd8ae08033 0xb5258ac3a31629 0x3dd212ec25704ba 0xf742824cd186ba) (w 0x22c43304d4b87b6 0x124c6234661903e 0x4a468488889163 0x1c1417182f1157a)) (q (w 0x4cc4304abd8e32 0xb8c38c8abd12ca 0x2af638c8c9a90c3 0x28aa623c35f1311) (w 0x1b9c2fd4ef5954e 0x28b45f0872f0dc2 0x2f843994f358e32 0xd0c2fd4f359e6a))))) (q (q (q (q (w 0xf1c13c8265183e 0xd0e1d288230796 0x291a2fdc6211685 0x320c4588c9106ae) (w 0xdfc3098d730eae 0x23b447889a5154a 0x194478b846d1316 0x19ec3f486a3101a)) (q (w 0x1b9c3808969143e 0x28ac39c85fb0dc6 0x4bc50d884d1da2 0x1c6451189f1026e) (w 0x18843b988611382 0x2d622fdcf350d4e 0x21cc1588d25012e 0x37e41c486130916))) (q (q (w 0xcb450f867b0d46 0x1b8c373870112d2 0x269435386210e32 0x17ec79a877309fe) (w 0x25e3108b4312ea 0x85c45f82ab1009 0x18842fd809704a6 0x7447ce8df2812f)) (q (w 0x2f6c46d8389157e 0x270404b89291792 0x158c2fd862110c2 0x3b4451540979e6a) (w 0x2de204bc621012e 0x286c46087310eee 0x188438c85fb012e 0x25c68c8a1c812f)))) (q (q (q (w 0x3a8c51340978c42 0x1edc60b4097812e 0x13fe1748d32842f 0x17ee39e873b0d81) (w 0x157c2b883271435 0x282c50f432792ea 0x289c4d28611044a 0x28b41938e0b1442)) (q (w 0x1c6404b8c25172e 0x2222193c7191dea 0xbac67b832900aa 0x1c6464d83a3029e) (w 0x87a193c327129a 0x2e84581880f0fd2 0x25c38c8a2d17c2 0x1fa619383210266))) (q (q (w 0x1fa46aa8f511e2d 0x2a9c50f8a2b0c1a 0x382c51387191416 0x288419381371436) (w 0x231a3f4c1f9012e 0x1ee468c83cb0486 0xc8c19087e9143a 0xc8619380970e32)) (q (w 0x269404281df0491 0x15c43e582250562 0x287c7968a2d0ca2 0x1b9c3808d9f1a7a) (w 0x34645158b5b0c16 0x289c4ba8ce50f72 0x2224097894d1c16 0x4dc50d81290266))))))) (q (q (q (q (q (q (w 0xc8404b8a21064e 0x24a41588d1a8647 0x28b43288bdb0f96 0x367c69e8a1f0712) (w 0x2d6c30586e70e02 0x21844e089750e66 0x25c5108e0b144e 0xc8c50e85650642)) (q (w 0x4bc4a681371436 0xc865008a2b064e 0x2a945e48c731251 0x2f846aa8f1711da) (w 0x28745008a2b0642 0x25c43089c10646 0x222409b8a1b1c16 0x25e19381290266))) (q (q (w 0x1cba190cced078d 0x2d6a191c7191b3e 0x72430243278f6e 0x25e4390840f038a) (w 0x162c2c387c48fd3 0x10ac6b185fc900b 0x10ae20787210222 0x1c042f08e971665)) (q (w 0x3f4c69c45fd8c4e 0x189c7bc480f8baa 0x215c11587e69047 0x2ca2115c40507aa) (w 0x65c46643d58f3a 0x65e008800b002a 0x101627385250ebd 0x1e760e181c7124d)))) (q (q (q (w 0x10161f085c70809 0x2d522e3c54d1ced 0x30c4131447588ea 0x70c314886c8fcf) (w 0x18e45c648618392 0x22fe2a28d2c90e7 0x221a460c5451d1d 0x36c4441898f07a2)) (q (w 0x2c00a86391652 0x1ee468c89970022 0x74c0de480f901e 0x221c0a7860f172a) (w 0x2c00a8cff1296 0x21b20dec2010022 0x22241e889810c5a 0x30540de89790a1e))) (q (q (w 0x32a416c81c90386 0x2c43988830402 0x382c4c780150022 0x6f64cd880f12fa) (w 0x221c7c88b7f0fb9 0x2a9c6d889790dd2 0x265c37f87ad1d62 0x263c33e8611037a)) (q (w 0x21cc4418ca91c16 0x4400580151336 0xf444c741bd85b2 0x5443983d51106) (w 0x1c0444380110016 0x6f43ca8ba1132e 0x4400580151326 0x203e3078224837b))))) (q (q (q (q (w 0x220c4c78887132e 0x21cc7058a0b154e 0x2ff44c689410ae2 0x266c0e382550e32) (w 0x23346ab89791dde 0x2e0400a80110016 0x6f400880150016 0x9563dd8e62837b)) (q (w 0x259c1bb870b1b95 0x263c508888690db 0xd4c4cb8e0b1b62 0x1c14647899b1b96) (w 0x182c0f188830402 0x25d478089791a32 0x23340e381c3124e 0x21b44c987b916be))) (q (q (w 0x4400581bd12ce 0x264444348c7802a 0x3c5c465819719fe 0x33ac46d83a7157e) (w 0x220c4c7899b0cfa 0x25f44398e0b1742 0x1c1448f8dcb118e 0x25d443689971326)) (q (w 0x540de8967124e 0x70c008800b038e 0x1e9c743419784b6 0x71e0cb88ce837b) (w 0x71a160c7e50581 0x71e008800b002a 0x1cca3f2c38d1b2d 0x1c5430286011d9a)))) (q (q (q (w 0x7140cb89850c42 0x96e353825b0392 0x21ce2f88dfb0bdd 0x21b2293c5271ba9) (w 0x3f3c416486d85de 0x8ea463c2d9104e 0x1524273491f972a 0x266e1ca8f269303)) (q (w 0x19f439c8f4b0d59 0x16d2523c6510c1a 0x96c5c04b338a72 0x96e00880150016) (w 0x1d6a5a1c7170a09 0xe5446645298a52 0x2de627781371766 0xf6c28587171701))) (q (q (w 0x2de65bc825b07ba 0x18142ff82a70d45 0x2e5e3088ebe971b 0x30bc5c488f5146d) (w 0xf6c7784a379072 0x30c612d871707ba 0x30bc18b863917f1 0x234c54582d911ea)) (q (w 0x34647588f011126 0x1ee42af850b022e 0x96c1ee83db1686 0x30c4466871716f2) (w 0xf6c5d9850a9687 0x96c38b84ef07ba 0x2d0c3b98597031e 0x352c12d8445087e)))))) (q (q (q (q (q (w 0xf322cbc25b0e2e 0x2e025a1c3c71006 0x1e8460545978b2e 0x233c1e8888296f3) (w 0x4dc46686211606 0x142c39988d3110e 0x2d5c78088930e02 0xf741ed87a10f2a)) (q (w 0x165c45a871d04b6 0x18846ee45979702 0x25041f488b49863 0xf1c6a88389074a) (w 0x233444b8353157e 0x221c1e885931312 0x1ee4310862d119e 0x10fc2cb8da11a32))) (q (q (w 0x25412d84450872 0x18b43808bfa9283 0x11144a088fc97f7 0x250612d8439087e) (w 0x250444983cf0a75 0x10fc2cb83dd07b2 0xf3e12d84450872 0x165c6d0850f1111)) (q (w 0x10e421f83cf1a02 0x3824a0c25b088a 0xf3c21c84450ea2 0xf7438184e513ee) (w 0x3864a0825b07b2 0xcd41e7ca011199 0x345416c83ce9923 0x264446643cf9922)))) (q (q (q (w 0x1c5438c88b5119e 0x209c1d38aa71742 0x18b470343cf879e 0x38444983cf0cbe) (w 0x250438189f701ca 0xbbc1ee83d907be 0x111421c843f0446 0x192a070cb8104b6)) (q (w 0x38444188fd0c72 0x10fc22283db07b2 0x192a070c25b0872 0x96c31c83db07b2) (w 0x2e8447e43cf9702 0x96c21c843f088a 0x233c38a8c308c97 0x31ec46d83a71322))) (q (q (w 0xc4c32588b50e72 0x221c1e7888307b6 0x11143a888fd17f6 0x96c1ec8439087e) (w 0x1d3a325c6a707be 0xf645fd8db91742 0xb8c37e83cf0d4e 0x111438c80e111a6)) (q (w 0xf7c12d83dd0872 0x111447e864b119a 0x1d4412d8439087e 0x36e4647874e8c97) (w 0x1d445fd80e111a6 0xf3c1ec86a707be 0x197e12d8439088a 0x222429588691a01))))) (q (q (q (q (w 0x10fc1ec83dd09ca 0x149412d84450872 0xfec1b146fd8c96 0x284433e82b50576) (w 0x22d42de820111ba 0x1bf438a8713119e 0x220c0708859119a 0x1d445fd8887079e)) (q (w 0x368425e86a707be 0x139444485370b2e 0x10e421f84450a4a 0x192c12d83d907ba) (w 0xd8c38c83ba86c7 0x22242958d010cbe 0xf741ec83df09ca 0x96c21c843f088a))) (q (q (w 0x192c29280e111a6 0x226c29d43639702 0xf741ec83631126 0x10e421f84450b2e) (w 0xd8e07088d304b6 0x234c1b187051701 0x15ec29040e181c2 0xeee2ba852086c7)) (q (w 0x34f21e7c7bb1ead 0x11161718c5b00be 0x148607b81071195 0x14ee09481331195) (w 0x232a2cbc10b1a21 0x232a036c07700da 0x382325c07100f6 0x5c32fcdcf001a)))) (q (q (q (w 0x15dc37ec4a71dba 0x1e7c2da850d0b72 0x2a603780a88e9f 0x2166310840b1bc5) (w 0x2dfc5528c69088d 0x2dfc5528f2490d3 0xbfc3818d34910f 0xce445a49418f1e)) (q (w 0x7b45fdc3490996 0x28b45a782b71282 0xa0c0dd494193aa 0x32625a7c25304ee) (w 0x2a0a618c2010b7a 0x17640fa49419282 0x80462a4c5b807a 0xf601e874098ab))) (q (q (w 0x33b23a0c3f11d75 0x9fc3b44c91858a 0x4240fa81ef0bae 0x1bb43998c5b09d6) (w 0x1c0c55387ad0dd2 0x7bc13b89488baf 0x27bc4cc8a3e9293 0xff40fc820107a6)) (q (w 0x195c76c85ef0be2 0x1d7c1ac86d10e76 0x22943eb88e70eb6 0x14c41af888705fa) (w 0x4140f7893d04ce 0x285c53b80e50212 0x26e430882ef0396 0x17be017815087a7))))))))) (q (q (q (q (q (q (q (q (w 0x1edc53f83d317f6 0x2a146878a691b62 0x25221e9c2ef0bae 0x175e3dc8ccf0326) (w 0xf4c6468f9f16a5 0x293c4dc81f50b82 0x17ba0fac2ef0bae 0x7d60fa83d38212)) (q (w 0x3ada2ebc7410691 0x7d454145ef8b12 0x64c13f81f683eb 0x18bc1228ccf079a) (w 0x52a3a0cd190f72 0xf4c7b7814f18c6 0x1d06177874087a7 0x53c43581091cf1))) (q (q (w 0x9fc6ad486b8626 0x4240fb825304ae 0x21ac317824502a2 0x1842208dde848b) (w 0x60c08288b502d2 0xf041df835102a2 0x5a61268faf059e 0x5a402f81831169)) (q (w 0x1ff437486ef1716 0x21ac122873317a2 0x7d43a082ef029e 0x7d454185b11506) (w 0x7d41e981f5010a 0x7d636a88a882d3 0x22743eb88e305ea 0x9163288e611142)))) (q (q (q (w 0x2f421e9c4c713ed 0x5a44a045b18c72 0xba41324169945a 0x121c282462f97fa) (w 0x37722ffc7210bfe 0x150400647419f5a 0x105466d486b8aa6 0x16f425f48878e42)) (q (w 0x22d62a284ac9153 0x19320b6c51b02d9 0x19643af494186ae 0xe473c436186c2) (w 0x22a60e988a88cb3 0xbea4a4c5751d6d 0x22743eb88e303ea 0x7d63288e611142))) (q (q (w 0x3dca422c40f1089 0x13a24ccc24b1ac6 0x4144c04a17820a 0xe406b83da9303) (w 0x28746478a2c97f7 0x1e546478a4c97fb 0x293c2ea8a8498b7 0x29c25fecbfd18b6)) (q (w 0x53c0a58cf701f2 0x36c452d4c5b8baa 0x2fe44db8317008a 0x2574761839505b2) (w 0x316c5338117025a 0x2ff456b872f0e2a 0x224c2698b4d0b3a 0x41449d810901f2))))) (q (q (q (q (w 0xc450a4b4d8baa 0x260419c815109d2 0x2d3436d40318a92 0x346439789ed0dda) (w 0x16742ea8ad716b6 0x260640b8b9e8db7 0x142a336c66d1bfd 0x11042ad4a158256)) (q (w 0x11ec25c4b4d886e 0x366c204800c97fb 0x10dc23e885898b7 0x1f1242cce51171a) (w 0x318e28a847b08b2 0x14942988b2b09d1 0x7a45544c8d89a6 0x2b041314a47948e))) (q (q (w 0xf2c1a983890eb2 0x194452382b1079a 0x1a9c7d347598e72 0x1b6c6b74a478b3a) (w 0x2e2554c9d31d62 0x1eac5544c99855a 0x2a323d5c9d3167e 0x336e39c8c9b9efe)) (q (w 0x27543a7879f0959 0x20ec40080a6895b 0x804618831b039e 0x272c4de86211392) (w 0x1e2a672c1210c16 0x33944dd4cd599aa 0x1b8466a8389074a 0x273c32882bf1742)))) (q (q (q (w 0x3c244e3879f0e26 0x248c05d80950446 0x107205dc44b0c66 0x188421680c500ba) (w 0x270c05d890118ba 0x182c0f140bb9a32 0x270405d899d0e66 0x153422f846713a6)) (q (w 0x12b47b08c630a8a 0x16044a287c51386 0x1e7c2c285770afa 0x272205dc55f13aa) (w 0x18cc4e782250c42 0x35bc0f189d3133a 0x12b630584ef1382 0x1f162ce82251f4d))) (q (q (w 0x26744378759139d 0x1cbc38a89c90f8a 0x12b4381854713a6 0x157c78489c70c16) (w 0x12b668c85ad0176 0x25143198c9b139d 0x271c39987390afe 0x14942af80bb1e12)) (q (w 0x16b42bd8f6113a6 0x2b623e2c4ad1386 0x1f144dd8137184a 0x1ccc39786e50dce) (w 0x16b425689c30e2e 0x16b63418532895b 0x184c1128b671391 0x3c244e3855f0176)))))) (q (q (q (q (q (w 0x1ee43ac8f3e8f8b 0x21be78489c71a32 0x2ee05d87c5133a 0x2ec4e787b51669) (w 0x399c05dc7ab095a 0x1eae3108bb8895b 0x1b843c4897708fa 0x1ed63998713191e)) (q (w 0xc9443782bf1339 0x194448087b513aa 0x1ccc3058f09138e 0x273c29285b7091a) (w 0x16dc25984ad0176 0x2aa205dc9d30176 0x2ee05d87510dfe 0x2ea256c12b11a5))) (q (q (w 0x4d425640bb948e 0x1ed60828dda895b 0x336a05dc7b90175 0x10746a447c58ad6) (w 0x894644899c90df 0x27140dc89d50ac6 0x272430689c30176 0x1e544e9422598fe)) (q (w 0x24fe49f8c1c91a7 0x25de59f87ad16ad 0x1cfc65c4a4793a6 0x215c42788151b86) (w 0x73e0e784548e7f 0x274c26989771add 0x205605d89c488ab 0x23c42b681cf0001)))) (q (q (q (w 0xe4c1c6846d1162 0x2bc444b88b91712 0x3afc2de899119de 0x8042b189c713e6) (w 0x18b44e78a0d0ec6 0x1bb44dd89c30c16 0x291c3998b290dd2 0x26f43d68aa716b6)) (q (w 0x234c4ea8b3f1396 0x274c2ea89c5133a 0x11544e08c7f1392 0x73c16b89d2839f) (w 0x30bc45384c0839f 0x130629589c088ab 0x2afc63d8e4f138d 0x1756446888b154a))) (q (q (w 0x38419280f90981 0x31740398499057e 0x19440a78cf70296 0x31dc44244c18c26) (w 0x273c26081ce909f 0x130667f89c71c16 0x14942958d931381 0x25144dd856b19b6)) (q (w 0x12b609884ad026e 0x12b42608c251339 0x273c0e78cff138e 0x143c4e044ad9c16) (w 0x1cc07080f90983 0x215e0a78cf70296 0x17560e787390ba9 0x25144918c730699))))) (q (q (q (q (w 0x12642d581b5036e 0x6cc1a6894491a7 0xd364e08b2b0212 0x32406283eb1995) (w 0x12340308059085a 0x41408485ab01c2 0x54428789c1069a 0x234c4808c5d0306)) (q (w 0x270c2b188570baa 0xd3670589cf095a 0x2cac7498225138d 0x149429585311382) (w 0x382c4e784ad069a 0x18346c54225839e 0x3b1411289c4869b 0x317406544ad93a2))) (q (q (w 0xe7c5488c2d0136 0x126433d89010f16 0x8bc35a8729091a 0x238c698837f1cc2) (w 0x1944370896711c2 0x99c548409b933a 0x175633d8ed90f16 0x1a863c586a10789)) (q (w 0x2294238822f1ae9 0xe944dd86030402 0x1cf41a985d50d42 0x26c63d875f0e76) (w 0x1fcc2de88050896 0x18842958cfd1392 0x1b94328899d0c16 0x2c0c39989c10dc2)))) (q (q (q (w 0x33fc5bc8b57138e 0x1e843898967137a 0x73c76289c50d4e 0x2e8438184c08137) (w 0x26c4e18ec5138a 0x26e4e884ad13aa 0x275404d83d5139d 0x271204dc9d1095a)) (q (w 0x1c0c4e080bb0a1e 0x8be5d089c313a2 0x340c46d43d593a2 0xb7c32644ad91ce) (w 0x37e2c780de85bf 0x3c62260c4ff0789 0x1c4c4b387330d76 0x2ae227fc9d10f42))) (q (q (w 0x23142af8c2f15fa 0xe0c35a8dd10daa 0x30b44808499036a 0x251404d8389073e) (w 0x6e44e0852b16ea 0x26ec30580bb138a 0x1ccc1b486e515b2 0x1c044e386510dce)) (q (w 0x13fc4e783d516ae 0x1e8478c82b1039e 0x33b20dcc96713a2 0x6e43c583c70542) (w 0x259c5ab86e11e32 0xf544e887a10e26 0x27443d08b028373 0x2d5424785aa86d3))))))) (q (q (q (q (q (q (w 0x22ac1b082b51122 0x17543018def08e2 0x1944298873b0e7a 0x11a1c1c2010b7a) (w 0x1e2c630822b0712 0x19fc34085f503aa 0x89c1d38d310cf6 0x239c46d88e11bde)) (q (w 0x8041c18c7b0322 0x112c0d98ad91376 0x157c2c78805128a 0x19444e487f30b7a) (w 0x273c305862119fa 0x1b8437286e7138e 0x2d5c67f8e0b0e66 0x2de44e08369133a))) (q (q (w 0x26c4b389cb137a 0x14c427787a10e26 0x6e449180bb138a 0x274411789d1039e) (w 0x23d422a88ee808f 0x8944e8409b8ef6 0x1cc2023c04713aa 0x2ee38a89690dc6)) (q (w 0x2afc0c8c73f10e5 0xb1c67641b9874e 0x2eb20eacc2115be 0x2052112cd1b1922) (w 0x3882023c9d1008e 0x35644bd422b8952 0xbb4071422f858e 0xda62458c9885db)))) (q (q (q (w 0x3d8a1c1c7251625 0x15ac57a43d587ea 0x11e45558a9c88ab 0x4c475b447188fa) (w 0x1c5c798448b8e2e 0x175624c8bd289ff 0x24fa117c7b1045d 0x4c40a745f58e3a)) (q (w 0x1e6c38e8f8e8c07 0x17d63cd85f48d43 0x181235dcc5b0a0d 0x103c2df8619054e) (w 0x1a7e34f86a30e42 0x10ba39ec0730859 0x1f4715473f9b1e 0x201621b8e0e8fe7))) (q (q (w 0x1a542c5871d10cd 0x20562b88cda8d2b 0x3a5242bc71d1b55 0x4ec197441b8836) (w 0x279a433c72505d6 0x2f2439c2d30f76 0x2cf435540bd8212 0x23ec06983da91a7)) (q (w 0x148a27fc4ff164a 0x62a01dc4e50076 0x62e1628c2d19da 0x139247dc74b069d) (w 0x1e5c33449018e06 0x3b841558bdc8cd3 0x2142491c7450f1a 0x13fe2638e6b09fe))))) (q (q (q (q (w 0x1e5e38487971245 0x214654c8aa5186d 0x376a351c2ab0d45 0x248e042840f0c4a) (w 0x1cfe088840f0e7d 0xd061a0827914f1 0x24fe38b84cf0fbd 0x2fca054c4ab0151)) (q (w 0x263a255c7230826 0x2322430c25b10c2 0x96c4c748c981c2 0x259e2a8876e928b) (w 0x269a4bbc133158d 0x10fa4bdc9a50092 0x200a4cec0f90212 0x187421749bb85d2))) (q (q (w 0x26f61ed83d91192 0xfac254c4a90865 0x19ce3398d4e9383 0x7b418682e701c1) (w 0x29b20f6c3090e1e 0x7240e186630c52 0x37ca0e4c25b131e 0x23f212dca8b052e)) (q (w 0x6aa14bc5390a8a 0x62c065498f82ba 0x270e37f8e5e8317 0x19224e2c6ff1b5d) (w 0x1e942c846498f36 0x152e2a3854a8b23 0x2fea29dc1370a75 0x162424549c78386)))) (q (q (q (w 0x16264368ee28917 0x303a436c86d1de5 0xcd467c49c98e0e 0xa6631882989397) (w 0x2c524e7c74b1cd9 0x1c0c36d413f827e 0xeee26683ba8db7 0x2852115c6290455)) (q (w 0x162c23849d1899e 0x259e384896688e3 0x301a4b0c79b12c1 0x1bfc47449d58f62) (w 0x279e3d88bbc91d3 0xef24f9c1c517bd 0x1c7c36243bd8a7e 0x198631f86608d8b))) (q (q (w 0x27e22ffc4150bfd 0x190434549f98266 0x110e19a84428d17 0x3ca214cc2991399) (w 0x1eec11c49cd866a 0x11262248efe8473 0x22a20e2c1c50855 0x1ec41b8442b8c1e)) (q (w 0x1b2638686c886e3 0x1f72454c60f1861 0x6c47da47dd866a 0xb765bf82dc941b) (w 0x1df242cc71510b1 0xa7c05c477d9b02 0x279205cc0cb018a 0x191632286431f72)))))) (q (q (q (q (q (w 0x36b20d5c3450355 0x2cd250ac7a30e96 0x1eec523c2550a2a 0x29e621b855c94db) (w 0x2e9254ec5311589 0x1c5c7a34aa98f46 0x2af63738abc9557 0x31ea563cf2d0655)) (q (w 0x360c11b4ad98e72 0x16fc30c8b0e95e3 0x2640544af58e42 0x7c00e84be8153) (w 0x2e54602823b118e 0x74c2de82d90402 0x7e07e8eb4803b 0x295c4d98fbf14c5))) (q (q (w 0x2045c34b0f93d2 0x2c5659f872e9627 0x334a592c5791665 0x108439946338c66) (w 0x11642388f0b19be 0x1e7c38985b50b6e 0x11642db4b298afa 0x3b0c4db4b338b6a)) (q (w 0x2cfe36d8a2a967b 0xd0c1a5821f1a79 0x12c53343438266 0x34544138ad31542) (w 0x3bc1a189ed05b2 0x265c2dc854d1276 0x45c59e80950446 0x15dc7858713162a)))) (q (q (q (w 0x323c37387330b02 0x3c345158e2314b6 0x1ae43d5404b8aee 0x1e2439985b708fa) (w 0x1c4c64786e10f1a 0x2cfc269804b0d73 0x8c40408cd48097 0x209c5508ab50712)) (q (w 0x185c4f682d905f2 0x2ca451e80950446 0x1b840a78713162a 0x2cf464787c10dce) (w 0x12e025814b01ca 0x12c4ae85850d71 0x4bc55e8b5a8097 0x73c2b788928d73))) (q (q (w 0x60c0a7825f025a 0x34342148a5b14ce 0x12cc3998db115a6 0x12c5428b3d0962) (w 0x1d0c06080b4839f 0x8a472d83b1034e 0x73c4f6812f16be 0x15e45588ba7164a)) (q (w 0x299a060cf0d0882 0x36c45698a5b1f8a 0x3bc0258a85167a 0x24ec2a28a2b13a6) (w 0x15e42c18f0b0a9a 0x27b406085b90b6e 0x3dc47540c18d72 0x1cc56a88931b62))))) (q (q (q (q (w 0x1bbc6848b3d0446 0x3041778b1515aa 0x53c0968892839f 0x1bbc68481cf0306) (w 0x3041778ad5162a 0x140c2408e648183 0x16dc2dc814f057a 0x2b4c6d884b30102)) (q (w 0x3b245d487fa839f 0xe2479682670146 0x4dc0fc8cc30646 0x274c49d89ed17ea) (w 0x6c2b78c73039a 0x544449811701ca 0x284c5398183029e 0x3044ae8095132e))) (q (q (w 0x29f433e8db114b6 0x2b4c533804b150a 0x8c40e78d0d122e 0x7345ce43b1967a) (w 0x3c003814f022e 0x12c54280950762 0x36c452d80c112ba 0x8c453e8ad314ce)) (q (w 0x24fc51e43b1967a 0x299c0e681170242 0x145453c859a839b 0x664240c5b70b72) (w 0x7344f68f3d19c6 0x10a421180731126 0x296c53e83b100fa 0x2546d88ad30462)))) (q (q (q (w 0x25740258a85167a 0x2b5c39986db0182 0x22f475e404b8b3a 0x57c29e85228183) (w 0x132429c897282bf 0xec60258a80839b 0xec61d8850f1499 0x108e08380f71125)) (q (w 0x10a609482eb0c2d 0x1aa35cc3e5118d 0x1ae11d8237057e 0xb5211dc07d14e1) (w 0xf1c13c8cd51dd2 0x21e23c4c3a50796 0xadc51547ab8746 0x187420e47c18762))) (q (q (w 0x2f437d8d088ff7 0x15bc19c8892817b 0x1f041d88a2b01fe 0x21e63d28d888f83) (w 0x224e09a812b1125 0x2f444987c11479 0x1c44085814b02a2 0x93c35e8e84817b)) (q (w 0x1af631b8f731bc2 0x18dc35e840f1ee5 0x1f063708dcc8d7b 0x28f2449c6e51df1) (w 0x2f451583b10e6e 0x544425823a917b 0x22f421183b1147a 0x2ab205ec0bd1456)))))))) (q (q (q (q (q (q (q (w 0x90c1a1423b872a 0xe9438f872d0796 0x90e30b8d3d0f42 0xaf21a1c37b13f9) (w 0x12c455444238c52 0x22f608281508e5b 0x31cc0c180611191 0x1bb44fb493f829e)) (q (w 0x214c419804c932f 0x1362268b9f16aa 0x113634081fd0be1 0x392a2f8c701192d) (w 0x141c419c4110102 0x9dc01c81f690a7 0x2e3c3bb824d0496 0x147c3c942778c72))) (q (q (w 0x273e3d389ce93a7 0x1f361328c1f0f99 0x241c3528f1b03dd 0x241e3148f4907da) (w 0x1e224fecd7f0705 0x1e9c78e8789844a 0x23ee22088fa9427 0x1aac359826d0581)) (q (w 0x52c07b88ca8583 0x253c3ec8a8f1766 0x6140ae8e568fb3 0x1f660c787d882bb) (w 0x29c617380f71755 0x30c064845d0141 0xdcc1a082a908bb 0xb1422e43419876)))) (q (q (q (w 0x118c21642c584a6 0x22442d5848d018a 0x28e45198c3311e6 0x18470588850772) (w 0x28fc426813300b2 0x253c0d98ba1029e 0x1c1451787d90a5a 0x42c50d81031256)) (q (w 0x3dc03681071196 0x72c600445d8712 0x28e44d38bf91466 0xb4c16787150616) (w 0x2f451f89dd0562 0x323c66683cd0e5e 0xd0422e87b910da 0x40c38289790712))) (q (q (w 0xd0607b806d020e 0x1154518848d19e1 0x213403081b319b6 0x14c43ec8bd7129e) (w 0x28fc51c80bd145e 0x1edc3d687b913ba 0xd046568d4d0f42 0x40c495897900da)) (q (w 0xd0607b81071196 0xf2a22ec3771d55 0x118e3db83c714a6 0x1c2c11782611a65) (w 0x1c2e1e682d106ee 0x1f664bc83770f62 0x2bc2529c739178d 0x7ee0fd8c2f1026))))) (q (q (q (q (w 0x11a409cb85008d 0x1f640234a739876 0x29e61bb80468fb3 0xd8e1dd83630025) (w 0xeee38d874b0f19 0x263a547c52d1455 0xb2e61682cb15c2 0x2322554c58b1975)) (q (w 0x347465c441b8836 0xb7e17082de955b 0x29fa170c2e3124d 0x382c4ac49279c16) (w 0x2ac61d28e3494ff 0x97c15885cf0039 0x45c5eb8cd48b9f 0x396458783190712))) (q (q (w 0x27a416c8ca90402 0x26cc558804714c6 0x306c52b860b0c42 0x1ccc58186e10e0a) (w 0x1e845d08ccf1c7e 0x298a55ece0b0e26 0x295c4d98ca90b9e 0x36c4581860b0c42)) (q (w 0x244256ace0b0e66 0x1a24158826d0cb6 0x183c10089cb003a 0xcd439c82d904be) (w 0x2abc2878a3884db 0x31fc4428a270dc6 0x2ac111826d14c6 0x29f43dc8a4914d6)))) (q (q (q (w 0x382c4f48ad50f5a 0x31fc13b81509223 0x25640968f7284ef 0x2afc17d8aa30396) (w 0x2f2447388db0fae 0x2bc64f482d906be 0x24dc639893f0f69 0x322461280e515e2)) (q (w 0x26cc31c808504ee 0x292417785c11222 0x2b543d68a7d0f72 0x382c4f48abd124e) (w 0x4142878a268f6b 0x49c63649119912 0x256471488c901ea 0x26cc6548201182a))) (q (q (w 0x244616c8c731222 0x30940728ca905ed 0xf52578c2d90296 0x2bc409388c900fa) (w 0xe543eb89591c52 0xd7c5e48bdb11ce 0x28e42b18911126e 0x33fc37686ef14c6)) (q (w 0x295c71f8d0f0c5a 0x1eb45248a7d0f6a 0x382c4f48ad50f72 0x23223dacabd124e) (w 0x2922488ce29024e 0x2b9c54e8db10f72 0x4ac1738c891472 0xb9e3828e0b01ee)))))) (q (q (q (q (q (w 0x2acc4accbed0d7d 0x244c1008a571882 0x1ee40e789b31b62 0x12f45248ec51d86) (w 0x2d442b88a9d0a6e 0x1cdc19c8a3901ca 0x29ac05582e71192 0x382c382888514c6)) (q (w 0xe5408b80470ade 0x200c18542e78e72 0x1cbc1e683c704c2 0x292476187b91b62) (w 0x232439b8a390a1e 0x382c3c78a71144e 0x24da130c56f0e0a 0x382c1a9837505ce))) (q (q (w 0x382c4f48261008e 0x32bc5864261808e 0xb9e55383770f5a 0x53c130c26114fd) (w 0x2af449380731c52 0x1ed402382e714fa 0x24441304a639c16 0x298c46480f70296)) (q (w 0x29f455e89270ade 0x382c3da804705ce 0x28e454e8a4884c3 0x87c310884f1a32) (w 0x29fc1c483a106be 0x1eac196832f126e 0x33dc46482eb01ea 0x2af4493814b184a)))) (q (q (q (w 0x382c5008a7d0e32 0x1afa3dac2611c4e 0xd2c57d8e430712 0x244c0e986e705fa) (w 0x73c4d98fc315a6 0x2acc7628ec30f72 0x143c25e85371492 0xd7c0728bf1144e)) (q (w 0x31cc03e893702a2 0x29fc51c88c90ae2 0x45c09781370252 0xc4c53580ab0f6a) (w 0x1ce45058a570e32 0x249c7058a0114fa 0xd2e1308e27157a 0x1afe57380f71191))) (q (q (w 0x1c14171856f168a 0x282c713834b008e 0x28aa130ce0b04c2 0x1c2a1a5ca3d0762) (w 0x161c47d437786ee 0x345435c842a8e17 0x18b439546b985b2 0x43c565472b8e02)) (q (w 0x1ed61f08384821f 0x213e37386e11f49 0x3162489c8310ead 0x2f0c77249278b1e) (w 0x7ec42f493799a2 0x48422383990ea6 0x19740788319118e 0x272c35c8e591f7e))))) (q (q (q (q (w 0x74c10085bd0c1e 0x8821ccc2d9097a 0x1b8c55744478546 0xe6665483988ea7) (w 0x321a0afc57902bd 0x3f40ad8c7d0dde 0x376443540fd8272 0x23240878e7b0dbe)) (q (w 0x3f62638d6901fa 0x1d2c2c3816316c9 0x1d5469184e6821f 0x1cf446441398a4a) (w 0x23220b1c111081e 0x32140a4857980e6 0x1c742c38eb68e7b 0x231e29c8af890bf))) (q (q (w 0x232252bc545165d 0x298e2b7884b0e6e 0x2322535c0850351 0x3cac31e8da305d6) (w 0x29c609b84c71b2a 0xbac08884cf0c79 0x1cdc6128cf71192 0x154216463d826e)) (q (w 0x4ec4644a7f80c6 0x4a44644aaf8282 0x2af61308a7a9567 0x3782260c4c11f31) (w 0x19b256ac61d081e 0x1fec7a042cd859a 0x10dc003807d1d7a 0x14c194466d87de)))) (q (q (q (w 0x18743f4405580aa 0x1fee0948e088fd3 0xb1c6998ced1a81 0x14ac298892895e3) (w 0xb6016843e961f 0x1cca58ac04b1499 0x180424186a30f0a 0x1c543718d9f1316)) (q (w 0x120e7a182110c46 0x27742ff840f1719 0x2b6446d8abf1e2e 0x25a44ed852b0cf6) (w 0x1b9438189ef13be 0x27b43d087b90dc6 0x179c4e28f77193e 0x343c4f086230e2a))) (q (q (w 0x4e2241c48313d2 0x2a645f5836501ca 0x7c070413983a6 0x1d4c442401f9cf6) (w 0x143c5b389de86cb 0x17fc1b289dc8bff 0x31fc4ed45ff8906 0x1c0c65945ff8bfe)) (q (w 0x74c5bf891c8ea7 0x1e1429288688f0b 0x106e557841a8f0b 0x21a6310840f10b1) (w 0x1b8c2f987330f06 0x1884442840f0176 0x247675989b68f07 0x1c544e8877710cd))))))) (q (q (q (q (q (w 0x38410c8b988eef 0x1ddc67b841b8836 0xd0a3bbcabd0bfe 0x4dc3bb4343874a) (w 0x31fc3c147778bfe 0x219477b8c3a9317 0x1e843c4486585c6 0x4a403b80e08f13)) (q (w 0x1de0a581510672 0x31fc518850f143d 0x31fc287809693a3 0x168c35549e98bfe) (w 0x16ec4b4867b0ef2 0x23b44708d310b96 0x14ac6ba8ad91176 0x260c1a586510e72))) (q (q (w 0x31fc31089e91436 0x1ddc4e881d30c26 0x1cca2d1cd0f157a 0x1ddc3108a3f0f42) (w 0x31fc04b850f0b46 0x203442c45a38bfe 0x143c4d245bb8c42 0x120c2d189a718fe)) (q (w 0x219435f45a38eee 0xb8c382894512ee 0x343c2d180470d7f 0x28222d1c5ff0906) (w 0x1dde3288a99154a 0x3c8407081290295 0x2fba3bcc92d18e6 0xe243bb887f10ee)))) (q (q (q (w 0x15c43bc8ac306be 0x28bc1fe8951097a 0x12ac43488590f56 0x2ac437186e7149e) (w 0x74c3098621110a 0x1afc02389a909a6 0x3acc51744ab9482 0x12ae2558a4d0092)) (q (w 0x2af42558c7f1439 0x2d9c68784830bfe 0x5b40c244838b46 0x30625880c082db) (w 0x16620c2cd130905 0x61220ac691082a 0x3dda0c2c4830f6e 0x2e3a241ca4f0f72))) (q (q (w 0x343c13b44ab927e 0x143c7bd45a3810a 0xdba2ffca3f0c42 0x1cfc35e46918e0a) (w 0x248c30387830dc6 0x614189836f010a 0x17fc348862109a6 0x61418983650906)) (q (w 0x120e38a8e3f0bfe 0x120e2418c7f1459 0x17fe16c81d3097d 0x74c68a8ea70ba1) (w 0x1af63d08f768c0f 0x9da35fcc83106d 0x346450e85c1010a 0x9de6878a1f0c46))))) (q (w 0x834161809f1111 0xdd40ee80fb1512 0x188c13b87050206 0x3c5c33d80ba81f7) (w 0x11c5e488db157e 0x286c35e84830d22 0x271451580fb1252 0x3ee3118d19143a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2576128490155799620174094440783916),(1,9408979023553701060770),(2,1805979735667294212),(4,1491011),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,9932357648),(14,2576123542325499870564838168502313),(15,9003002016996808245361),(17,89464347826474012186419205),(18,886396201694690895436865437737),(20,11274756136),(21,990895282651840645),(22,7637681711578803675270),(24,9003024534995280830612),(29,340322912878049595222002457726033773895814),(30,120960574595205),(34,93997782959210404992327709),(35,1474612),(36,16979255381),(37,138555177050236),(38,4237311746851006945207732484035279731477020676),(42,104465886683271),(52,16980385975),(53,49183728013835554581836639879672414212),(54,963850594338021462),(58,8523422699328428482695),(59,100615247241329),(60,959381083127947397),(65,136348636086288),(71,136904298528808),(72,14429708436),(73,936845490053587077),(74,15099961385),(75,136903426236500),(77,2576168110282645202702860428959782),(79,1044931881915957383),(81,389300641935207681905832873525591345864708),(82,132506655137927),(83,389300641935232441916208542080267184160785),(84,923325345322639495),(85,67),(89,927845989125062799),(92,62871743390167550533894278),(93,1121527164670107745),(94,16912916604),(96,9445818460807936663688),(97,860283745827127432),(102,1121530458909163560),(103,1153060606586691772),(104,129660319644891343849947155),(106,8191210140077483270291),(108,959375034069352613),(110,1153060607929049247),(111,77078097884002593556127901),(112,80273342496881),(115,419245490366227132103114929496340761387014),(118,74961075454362628134158481),(121,9445881516150992003248),(125,9187518997883251925076),(126,8855437072709656502429),(127,117110136438931),(134,42540468488704677714836320578067284070),(135,631415919036265032420110344324),(136,15503909011),(141,11437373169657520111635),(143,134154714497157),(145,93694961005834405560000519),(156,69290329743051972336763571926949339177),(158,9150553446643297149060),(159,118209782366367),(174,470474040419427630577121108108),(175,9224385467181551575197),(177,8855477605105967595652),(178,8302021208908934307984),(180,139649050722388),(182,547226323740560419559297925260),(184,232727055492779409290515403421915832835597604177027094),(185,1116992766971650089),(186,140204713115744),(187,135805055344773),(189,1153045214095081631),(192,8154397711225463095432),(193,1204360),(194,16711999542),(195,999920074226901139),(197,544756487405648520216740724872),(200,285879038751113741322322270426359037289875089757143106),(201,16577634437),(203,1335399),(204,10537320595),(206,130857387729111),(207,215420307399721715249061290004),(209,140754602959055),(212,1031423831812882568),(213,8191210156572640796814),(220,37726427264749947154101270990001396369246539841602),(221,633902075796053850299794063534),(222,140202833797328),(223,1153054010859307153),(224,139104395829405),(226,8560329699926749085863),(227,1884323),(228,16980418723),(230,125909182669013),(231,140754200305809),(232,124807321936022),(234,1153054006630932637),(237,421971238626495623837783361260723659489286),(241,761165517469425716),(244,17180385341),(246,8449455562004655816817),(247,810742502202318980),(248,122060220833975),(249,1026915284316102788),(250,309519165776233357734404456468),(251,1026919682631049348),(253,1072087508158732360147104243748),(259,14056855885013754445856),(260,262460819745340580137078677510),(267,1121528810648649885),(269,819750800968704134),(270,1035927981531660455),(271,1035923583082487942),(272,1035927981531652230),(274,1153022120793710737),(275,3547423),(276,12282224788),(277,1153054011127603376),(278,32040223973969267557703684),(279,1139543212245262498),(280,16712081633),(281,1085491217536819362),(284,1085491217402445983),(285,945879886450947027661186392086),(289,9408961008051787546786),(290,309519165776233357734605922340),(291,11437445230550093045801),(296,37480611392548597035008028),(298,16175079646),(300,14295474326),(301,1720444885033271343),(302,1080966726785761424),(303,38387195256937462955900969),(304,2039920),(305,14093884498193834369086),(306,102266259734690),(308,111225344864161882049978405),(310,21104029996760417836185813808983744553),(311,37480611401557445557133340),(312,13134550210374361653293),(314,136354474942549),(326,13577312602188096593959),(329,13208337187768711503919),(331,1117016417478811854),(332,9335097462319027495081),(343,1013430327111630998),(345,61151911480016112704235382378603331625),(347,14295670953),(348,11363757331797856657444),(350,1026942225035608200),(352,61146779990770191806619566153929130000),(354,57732664949665607428669572),(357,67101913865684573723173006),(358,1153054011328929965),(363,16980582569),(365,11363464597822077575188),(366,69288118900976797830869102244915388422),(367,262463237633895815541051154436),(368,117110270763172),(371,139104932987061),(374,7748474768760792842387),(376,1107986125593673863),(384,1212561),(387,633902378396380561943999946914),(388,103366241058964),(389,135802303979684),(392,1153061708313116862),(399,7181353014),(400,1153025969889755293),(401,1153058406556688550),(402,314474553079800153584981114928),(403,136905574195383),(404,104465886920854),(408,74357424264358147300638888),(409,1130507972356915350),(412,1212551),(413,114362363207689),(414,77077839557514224964223124),(415,7896021713497137275014),(416,9187442418543416713302),(417,9445881522748866879661),(419,1153060608063275196),(420,125908377288852),(421,138552828133500),(422,13134590746619634556996),(423,633902378359595187678180262094),(426,93091014622876103441031209),(428,1711436584052023325),(429,9150544413602230616196),(432,14020088508101261893661),(433,9076811512392852275335),(434,1121523315238158504),(436,131402243891334),(438,1157562008867946598),(439,136905574113449),(440,76473561187221734788710557),(443,1153060609002479778),(447,3481969),(448,1153060604975915181),(449,122060220809399),(450,13134545706772720951337),(460,228690688447367934750739764006523773558825),(461,6715317451105015078933),(462,140754200477877),(467,3383655),(470,1148522920622260386),(471,9408839379524156366998),(472,138546787311701),(474,77078245453459833969107103),(475,9408839372927086542990),(476,1144019320927789214),(477,9445881510652762874046),(478,9445872504553489522901),(487,132506252443793),(488,37783101291044110716018729),(489,1121514519011033236),(490,70126184071364370066620549),(491,1153060607592603709),(492,887298196832829572),(493,896305396087570564),(494,950348591616016516),(495,124804368744580),(499,1153058408100176040),(500,14093884498192089202719),(507,1031444175731146949),(509,4685968444562810036279),(512,140198672515126),(514,940898810617582739228304310309),(515,1468229559052197894),(522,8892375605649576943782),(523,122060220784775),(524,609136323133350497794323972231),(525,594281042255989469686505963633),(526,1035945575865442438),(527,1062975419496824969),(529,8892380103751176339592),(531,2292184664666005165695113661587476),(532,17114259603),(533,255046175978743030759926603796),(538,15053020595190753755202),(540,923326993851793540),(542,1040455223410442399),(543,932334193106534532),(545,257522055762161382530610438152),(546,140200014946439),(547,1035932929870848134),(548,68010121102126211715170406),(550,108203030288100962167283753),(551,37783433336941040001228877),(552,172884213875445638383925584918761343156265),(554,314474552489432272435614580767),(555,9003056068993060839629),(558,139104932577461),(561,1121528811118567586),(564,72544293960510362747117716),(567,13577312604388730724423),(568,1153061706769506511),(570,2150170653798176453410861072367660),(576,5192925808245413236151834838810780),(577,139654688727166),(581,136903896260767),(587,1720444885033402430),(589,277330608654923736974124138512),(596,1085495067304034440),(597,72544109493065225524650120),(598,943343559232885840658659852310),(607,2109620692288900960889202582781972),(608,5192905997880423025468356443832482),(610,1144046262788169905),(616,14020088513048594579485),(627,120960574849172),(630,1130537661654278292),(639,9187478468785342161058),(640,69521167678161807717236870),(643,122060220711062),(646,140752589652175),(648,1026941673467609245),(649,129661795582611912733114394),(651,623989487504961895271482228884),(652,140203907219615),(654,628947897159989211547749826710),(656,963869836059918422),(659,1711436585126076507),(660,14020088513048997437500),(665,2535563671855448907461402672087084),(666,633901773675297423283573186764),(669,100615448461398),(677,1139534415615606868),(679,8781690632659889864870),(691,14093884496543895789647),(692,106389051208812818512216095),(694,1720444884026613847),(695,1482885),(700,131951194349700),(708,139104932503700),(710,1135039063399170237),(712,140203907473567),(713,107599010140683813456879657),(714,1144037465621446814),(715,117110606307506),(716,1071984270166769830),(721,1121523312889241697),(726,172884213875458018691234231915361341915180),(728,136905708183721),(733,5152348606011456168061358655045806),(739,123709957972125),(740,63140865368410444705342629295335899156),(742,108203030288100962167349295),(743,5192611326740677909274215798186025),(744,107599010140684363212816420),(745,1112514466581749928),(746,106389641527148872808505361),(747,70126147105799939059515524),(751,1062977070777794724),(754,131401304367238),(759,1108005919286091926),(760,136904567087273),(761,134705074331846),(762,9408979014206107541666),(764,14899929223),(765,37783470270965980770877486),(766,616566985794377865346520776836),(767,2109620692288900960890302295777300),(769,14429708424),(771,20771479603946579210193682666000556052),(779,140200014921878),(781,5192923331761572848956760110285004),(791,9076622338665963864214),(793,1121530463808921815),(798,16107888823),(802,1878101112252096594),(803,8412417914134711410709),(804,140204712779959),(805,963863238788849750),(806,2150098843603716459575852614696964),(812,11342749829),(815,8855419053362740609158),(816,37480722248663321169739820),(820,1148557009375371469),(821,1153060609002799277),(822,1085491219617390725),(824,9408979022453518598306),(825,1153060607593390253),(826,9445813959957289730238),(827,1135039063399170220),(828,125906363785349),(835,93695551328666912121233430),(836,38387896242220013063675951),(837,33854018585804027250196524),(838,9445881510100389503144),(840,136904701288617),(841,5192923329041194570895913798467746),(842,1148557009375387855),(847,9372026984762030350542),(848,77078356178959722744570018),(849,1144046262788145343),(850,76775681921134051743604901),(852,132506252386461),(860,255046176605932330365764313108),(861,8191336271656999207062),(862,140204444541097),(863,4237311749177297981555786200275051154778791982),(864,309519165997544756919495245870),(866,9408924972660920082594),(868,70126147137343280272277672),(870,1153054011261837488),(875,309517654471344368206515503124),(877,136904298897532),(878,9445818463007429746864),(894,1080987620258488526),(901,77380661402831324217827543),(916,111225787599531549271654441),(917,140754200477925),(918,140203907621023),(921,17181909224),(922,2271904730338006202848682145497134),(923,1761415),(926,1080950232299241618),(927,8560329699923728597126),(928,609136625549358428175966994583),(929,954862087519248519),(935,1148554810285105372),(937,136904298897591),(940,9445304991619027361893),(942,309521886043722871594081992733),(945,139102516822221),(946,139104395993245),(950,1153060608667254972),(952,134152566751389),(955,126035128889807458127020068),(958,520010609877152226476819235011253307211807),(962,8458292204962251379404155581276201),(964,631424684744693999656936685725),(967,14295728309),(968,125908847091925),(970,17114833145),(971,631425893670518139329705582754),(974,14295670947),(980,1139547059931316254),(981,136901480038559),(983,139104395993301),(986,13134969046239419998249),(991,1711436585125765173),(992,138000857333908),(993,105014636109975),(994,314474553079768624539298619423),(995,124824616379946375282081811),(996,1823994134176776196),(997,314474553079800153585719427120),(998,5172618633494152180603390147264674),(999,38388006967746293205024828),(1000,126035128795207673676472340),(1001,1153054010859249871),(1002,3514653),(1003,3547445),(1004,1139543211237883956),(1005,14093884489946423287870),(1006,51180470761051022679028470000407453737),(1007,9076847541189870796937),(1008,1121500773102297238),(1009,100616253898804),(1010,1720444884026351671),(1011,115458909599136911683543101),(1012,132506654629974),(1013,999899734738272415),(1014,115757857240823535854067743),(1016,1153045213625295005),(1017,116009349562505),(1018,1153054010859167901),(1019,3547421),(1020,3383583),(1021,14295687315),(1022,136904768676053),(1023,1153060609405583580),(1024,3514655),(1025,105015844151461),(1026,1144037465621373086),(1027,1117016417612955807),(1031,38388006967746293205286953),(1033,140203907104820),(1034,314474553079768621790184005663),(1035,122408425186410819356295234),(1036,1720444882952609823),(1037,126035018123768025208995866),(1038,314474553079809160784370073648),(1039,1842030525603495980),(1040,1878068121400131634),(1041,1153058410315260133),(1042,127008023134391),(1044,9371909852130196578344),(1045,3514711),(1048,943342954769967026144683524116),(1049,7932996257091933094033),(1054,2576175538829575279709225532833823),(1055,3350841),(1056,9003074085041173471428),(1057,76171477301769266433286320),(1058,1085494518890553540),(1059,968387732626989206),(1060,604186074354943536044875022504),(1061,14429888659),(1062,1144031963700273247),(1063,633899355712752527607472578717),(1064,126035128867289459990233148),(1065,8191322731717904744593),(1066,139102919499972),(1067,9408924967162288111778),(1068,5152348606011197913644326721323206),(1070,9408852890874270728340),(1071,140202431144086),(1072,15369674915),(1073,139102651064525),(1075,118209782268051),(1076,628948804444721802568881856724),(1077,995412629462950021),(1078,139104932864181),(1079,569519219118942952499522371718),(1080,3514709),(1081,1085498367919530129),(1082,9445881522747256512685),(1084,9408924972660920287408),(1085,968387732627292295),(1086,134155184283795),(1088,3137895),(1089,756685010740740136),(1090,16712106215),(1091,1040455223410835663),(1096,3514721),(1097,116010624778388),(1100,1121520014488010806),(1101,117112082825397),(1102,3481957),(1105,123709689569413),(1107,3449191),(1108,267426182051991750787713015844),(1111,314474552489409743442361442333),(1112,111225344864159682825822285),(1113,3449175),(1114,1153054010859233485),(1118,14295474312),(1119,140752589594829),(1120,132506252386509),(1123,1148541614937563349),(1124,131951194325124),(1125,963850593599782998),(1126,819735405523927094),(1127,1035908187637710950),(1128,1008886589873487968),(1129,13245271212161739063376),(1130,1153054008510218415),(1131,107598382910851808959569961),(1132,108203030288100962368938063),(1134,38388006967746293204910118),(1135,419245489656327940694835022079390155702278),(1140,1153060609539350696),(1141,73752887527039391577047177),(1147,711654512695975969),(1148,1139515721770090655),(1149,77380661402831324217852123),(1150,136354073264332),(1152,1121517267790217412),(1154,139102516822173),(1155,76775681912126304075489460),(1158,8855464055267173736489),(1160,131952066879620),(1161,20771662155537440301522491463220625428),(1166,1121514515990544424),(1167,172880724449120213336790605715457687453704),(1171,1148555360644817055),(1177,314473646274736963223181254703),(1178,14093884498193834369118),(1179,309521885453296455196713787433),(1183,131954751283336),(1184,170158797070203461017491916287379673071620),(1186,1966243),(1188,1108009218089869462),(1189,118207634505758),(1195,1148557008704086178),(1196,28409332016489677506128721559780861340170324181009),(1200,9408979022454189777058),(1202,99515802632276),(1203,9335178530960543686844),(1205,135252212474006),(1206,66498779216027807061704836),(1207,140754200207543),(1208,136351724003460),(1209,125908847075538),(1211,127005875388551),(1213,1139528367697362984),(1215,990909030104211589),(1216,2576128492272046993798201285656620),(1219,9113547359708362563741),(1220,37783101282014371540017193),(1221,9187559539626821214305),(1222,87421308928054),(1223,8191210155471250104462),(1224,108203546837467422882455593),(1226,13208440776058035019846),(1227,1121532111197077652),(1228,4990047236197707014387438311473288),(1229,314470925933343350887830331423),(1230,959380530956247174),(1233,14130485214428430483478),(1240,13577312605488242360365),(1245,860288146155643045),(1246,8523125425466923597956),(1247,1148541615004549255),(1248,1085495067840979080),(1249,16980549846),(1250,139104932913321),(1251,896314743211597958),(1252,1139538264443338957),(1253,3984960646211910934569),(1254,628943061603883831368224251945),(1255,140202833830071),(1257,77078245480485829578571931),(1258,1139543212245352610),(1259,10067542151),(1260,1139547059999383758),(1267,9335151512112028041378),(1273,140754468339879),(1275,1121513419298078868),(1276,14429905031),(1277,70126110063686956488917124),(1278,122060220645559),(1279,9408663734191759048854),(1280,16980582583),(1281,959359089606967336),(1282,77078356133923176916361426),(1283,132506252263593),(1285,16711983287),(1286,386578382959305066761281567924922548912145),(1288,38388006967746293205008422),(1289,77078097879504492896207005),(1290,1148550411634614491),(1291,1098999269653364893),(1292,42540427933790804778730348264128422098),(1298,13208422760010325221414),(1307,93998668456996079970009126),(1315,140753663434971),(1321,314474552489270128005286756381),(1322,114361021636750),(1323,123709353992340),(1328,117108055801989),(1329,16107888821),(1333,125906229469346),(1334,16175079643),(1336,1080982122364592296),(1337,103915527094324),(1338,1139543212245614780),(1340,16980090932),(1343,114362363994247),(1347,1044962121102721159),(1349,1720444885033271358),(1350,14093884498192558907423),(1351,9298113844446847803421),(1352,140200551743650),(1353,1720444882952806462),(1354,16980386007),(1355,140202833838288),(1356,3416421),(1357,34156213174254881670037540),(1358,314474552489409744542208614429),(1359,3383639),(1360,3383607),(1361,14093884498192760234015),(1362,3416445),(1363,16980582646),(1364,1148554259388358860),(1365,136903627546793),(1366,945894393560867997995703713862),(1367,1080982120351064196),(1368,140204444147880),(1369,1080964526017396868),(1370,93694961032856553415680031),(1371,1139548711078764750),(1372,1148539965200285846),(1373,140202162692255),(1374,1966192),(1375,3383679),(1376,3137917),(1377,38388006882168002063015965),(1378,38388006873161902319960095),(1379,9076622340864987152546),(1380,123709488226454),(1381,1098995421160833157),(1382,14295302277),(1383,3121521),(1384,309521886228302930912586989648),(1385,17181909223),(1386,1085494518219407493),(1387,141303955292256),(1388,14020097521898996146268),(1389,314470321470415540720478142508),(1390,1153024871183556773),(1391,1153054008375787679),(1392,105014904504479),(1393,13208364209916567396422),(1394,1148557009576755388),(1395,73752887527039391577047172),(1396,633902378470284662617623142590),(1397,1866130252360779871084523250941964),(1398,1153045214363574429),(1399,141303955308668),(1400,72845897996400045136781460),(1401,1148505326489878670),(1402,127008962699430),(1403,1860053722890649650),(1404,140202833854684),(1405,3449141),(1406,11437661403332273954866),(1407,17248010364),(1408,886432171444096440866301599782),(1409,17181909161),(1410,140749702610984),(1411,77380661434362020106969276),(1412,3416405),(1413,9003074083391570215081),(1414,77380587620358628872519861),(1415,954848891298914397),(1416,15827743316089871400992),(1417,14295670929),(1418,138555176222816),(1419,15348127970173423058976),(1420,127008023134358),(1421,140754468937974),(1422,3449173),(1423,9076649365212134449314),(1424,1099002018432434381),(1425,9445881522747994783951),(1427,1008923424519667808),(1429,81919253839900),(1430,102266461036706),(1432,140753663131817),(1433,140752589668557),(1434,140753663434972),(1435,136905774579798),(1436,756686656652083240),(1437,14130714927699797540944),(1440,819737051435286580),(1441,140750106345637),(1442,136905573720233),(1443,136349441753140),(1444,9445872508951536042172),(1445,16980549716),(1446,1135030266232430748),(1447,77380624486820780614983845),(1449,136904768659639),(1450,262470492037476332793191841836),(1452,1040432130780577942),(1453,140754200461495),(1454,732891939054749636707565772838),(1456,136905708437673),(1457,1153054008510218409),(1458,968383332164452484),(1459,16711999713),(1460,140754602557599),(1461,7748722306208515335563014614532116),(1462,17114800307),(1463,633902378470248625024578281678),(1464,1148522370866495638),(1465,1013431426018943123),(1466,1153061706769121439),(1467,371413446070785582392838266916),(1468,140204444410069),(1469,127557107761288),(1470,9076843046387410083975),(1471,3416373),(1472,136349240836228),(1473,1153060607593439420),(1476,3481959),(1477,963870386419851397),(1479,8560316187477793742984),(1480,125909182636167),(1481,11400641839687277518884),(1483,124826276857168573564903465),(1485,7010478902823754031246),(1486,9297839136966555172918),(1487,1819512527466643500),(1488,17114800372),(1489,86321730314376),(1493,1121499673456427156),(1494,1153024870982107281),(1495,9335011871382293397652),(1496,1906700024235119248655621244010518),(1497,83021986971678),(1498,703187724824897537175839735820),(1499,954846142989500446),(1501,138003139313814),(1503,314470019239010186554421731369),(1504,140754468339869),(1505,3121461),(1506,3121509),(1507,309521885637763895933809229853),(1508,14020097521897922011165),(1509,77682671352606235182931997),(1510,117111746961556),(1511,10067542161),(1512,136905708339413),(1514,255046175978743031858834210824),(1515,1228945),(1516,7748766888976957276835357435682910),(1517,38388006895683748747452445),(1518,9445881522749001547998),(1520,1157562007659987028),(1521,65894242622850079749456006),(1522,10537205893),(1523,1116972981131706408),(1524,1108003719121903763),(1525,126035128867289459990429732),(1531,77078245444448234050519202),(1532,15100870713),(1534,8855446084306689687696),(1535,1724947384947671100),(1537,1589839396126556220),(1540,1148555360443572383),(1541,140754200223957),(1542,1139531116677685405),(1544,11437260579666835972134),(1545,3991983132392807325053001755931206494487461892),(1546,314474552489270129104798400543),(1547,1153054008040243357),(1548,633901773527669423098173825172),(1550,9445881522749001294014),(1551,1148555905367113890),(1552,1153018272503029917),(1553,1153058410315186357),(1554,1384598),(1555,140750106255527),(1556,631425591254555267487008948396),(1557,1148554260529291423),(1558,102266460979345),(1559,3547447),(1561,14093884491596093440062),(1562,122060220211335),(1564,314470926191642825358326612016),(1566,13614134027244725207072),(1567,127008694296791),(1569,123314603042287727034376258),(1570,990895282651799685),(1571,37783101282012172315336733),(1572,1720444882952634419),(1573,3481897),(1574,12752126013),(1575,12751183921),(1576,2576175538829796645141711352627231),(1577,9445881522749001547966),(1578,93695551301644764466978838),(1579,1098995421160382485),(1581,981902929958592674),(1583,38388006873161902185701407),(1584,2150128559605231334346751075393563),(1586,9408965508355497320607),(1587,3166850113202627131669033295454382120826470417),(1588,1711436584052031539),(1589,15385147554160190070813),(1591,129359674799147903906914324),(1592,633901773896676373164203802812),(1593,1286277),(1594,139102651064477),(1596,1114135),(1597,14020088513050473963612),(1599,16711999701),(1600,314474552489270129104999727135),(1601,14020088513050473570349),(1602,10537320581),(1603,7932901679850289528979),(1604,1384596),(1605,136905708339381),(1606,73752334255292427660927028),(1607,140204444647649),(1609,77380144857966263838302384),(1610,1013430876867526815),(1614,1117018059497611305),(1616,8356662278590716477052135865229353),(1617,9445818464106941358256),(1618,125906229543069),(1619,136349979156614),(1620,92362802389045),(1621,9187582030679942570025),(1622,1153025970359517329),(1624,1153061704957182097),(1626,1080994217999442092),(1627,8412535051706494820393),(1628,14093884496544566927454),(1630,262463237744553761983627837444),(1631,8412679160296561352741),(1632,614087781132905173920030982280),(1634,1116971880008785961),(1635,140204712845471),(1636,1026918033095172228),(1638,136904298651829),(1639,140754200477909),(1640,93091900048575593386975273),(1642,633902378359595187675495465104),(1643,136905574064343),(1644,1607853794636169276),(1645,314474553079768622890031177759),(1646,108202698242201285109932073),(1647,1108009218089869510),(1648,136901010202788),(1651,14093884489946423025695),(1652,13221675141),(1654,103915527094429),(1655,38387564200851427920691238),(1657,936862535100989575),(1658,9445872513900143747292),(1659,1228933),(1661,136905708314793),(1662,140202162667727),(1663,16711983319),(1666,139104395649186),(1667,1117015317564457119),(1668,134152566751365),(1669,14093884498192089145375),(1670,9298239956233342033961),(1671,16711999717),(1674,93091014604860055328464916),(1675,140202162692303),(1676,16712007905),(1679,1153060609606721693),(1680,1144034165945630846),(1683,1148557009710989502),(1684,13171245515396144726036),(1685,1148550408748531871),(1687,140754468741325),(1688,3449189),(1689,132503634845858),(1691,1085481869137510536),(1693,114362497957957),(1694,140200014921894),(1695,103366240837765),(1697,9445881516150320914622),(1698,9150625492690382504068),(1699,1368199),(1702,1121500773102297223),(1705,9445872513900143747260),(1706,8855473099851636269140),(1708,139100905914530),(1710,1067474069576982676),(1711,968383331761438748),(1712,124807187701924),(1713,1108003719927357575),(1714,1745029),(1715,1135011022027219100),(1717,107599010140684363347304516),(1718,115460348697398782632910958),(1720,14020097521898996146236),(1722,1032479775865302696979031826468),(1723,1711436584052031547),(1724,1044952225498071173),(1725,1148557009576886460),(1726,9408979022454189424813),(1727,118211661512887),(1730,114362498449553),(1731,13208337187768912715823),(1733,13134568226422474448964),(1734,8707908163811694452869),(1736,999917327058518166),(1737,14765695109),(1738,127008023158934),(1740,1148550411634393254),(1742,59847953106111429574983815),(1745,118211594346631),(1746,9408956502805040504967),(1747,1139547059999326365),(1748,990909029970133125),(1749,9408947495606255190178),(1752,17181909221),(1753,1139546510780178601),(1754,1085494518219407496),(1755,136355616866513),(1757,13355778183),(1758,9372080983420290474079),(1759,127008023134343),(1760,2941239),(1762,1044962120297414791),(1763,111225787599528250737033264),(1764,15637979284),(1768,2292179711696774801765023678332960),(1769,128108407267525),(1771,127008492937366),(1773,8560316187477793636484),(1775,72544109475047531231707272),(1776,127557309087877),(1777,8560316187478465282246),(1778,1711471770639106140),(1779,936857587298787463),(1780,923346788416626824),(1781,112713230590085),(1782,65894242622850078675615876),(1783,115154353777909426801123369),(1784,8523395679379461947524),(1785,1720444885033402462),(1786,77380661420849022000152751),(1787,1139547060066246782),(1790,13208337187768711651407),(1792,140202431144134),(1793,9408947495606859612358),(1794,981886983952621719),(1796,14295416979),(1797,2040049),(1798,62871669684270893469147278),(1800,67102983763327300746215558),(1801,140752589668559),(1802,140752589545631),(1803,314474553079800153585719410768),(1804,77380587539282836839481501),(1805,14429905044),(1806,1148550411634221218),(1807,1116971880009179217),(1810,15975623494759893843988),(1811,1499271),(1812,1302663),(1814,11363865418738468012068),(1815,118211795378312),(1816,14429618323),(1817,14295572637),(1819,118207433212039),(1820,1148557009576280221),(1821,1108013615867904159),(1822,118210252169382),(1823,16712122597),(1824,14429520007),(1825,74357424264358147099312296),(1826,140200014823574),(1827,1108003720128938134),(1828,77380661398327724590162089),(1830,140204712829085),(1833,314473646385435442613838397520),(1834,135803981824147),(1835,855787295776981137),(1836,93997782959226897801060393),(1837,12282224776),(1838,1035925232349929606),(1840,13134590746619634556964),(1841,140753663434974),(1843,136904298971356),(1844,1098999269653364869),(1847,314474552489265612859512143894),(1848,15385134050509878386741),(1849,14429905032),(1850,11363464596172743024660),(1853,120960574529669),(1854,1108018014988288207),(1855,1148545463832297679),(1856,1139543209560907938),(1857,123709823836367),(1858,1071984270166999255),(1860,1044928033289470087),(1861,15369674899),(1862,9445746389467654250646),(1864,93090424327065744601137181),(1865,125908847075476),(1868,9003002016997143994516),(1869,86321663098964),(1870,1139527814586032285),(1871,1108009217821393103),(1872,125908847075509),(1873,16712081639),(1874,1144046262788145329),(1876,1108003719927685270),(1878,130304880115885),(1879,302086991293749620346058063892),(1881,16980582615),(1883,1108007568822427798),(1884,1153061706366836926),(1885,70126147096801536703266948),(1888,114362498449541),(1889,16711950505),(1890,16711950393),(1891,77380144848943670346965168),(1893,61149619874779626261293144548225712176),(1895,1040435979809603750),(1897,9445881521099398504638),(1898,140752589611215),(1899,122060220711071),(1900,279808000370424893023302664236),(1901,1139543212715376797),(1902,123709689569415),(1903,108202919607636518030991401),(1907,131957436235919),(1909,981897982156013608),(1910,124827752659750363341840478),(1915,127005875388591),(1916,1098994319703179412),(1917,981899629007347752),(1918,125908377272489),(1920,140754200223925),(1921,1031448573777354916),(1922,1130538761300140182),(1923,124826276857168574034927678),(1924,16711983329),(1927,139104865665236),(1928,13208620918393929523301),(1929,1148522921024987298),(1930,1153061704487477410),(1931,14093884498193632993367),(1932,1153061704151875741),(1935,132505782591621),(1936,1008892638194090080),(1937,13134568225872583925796),(1939,314470925933343354736255344681),(1941,14295416965),(1942,105015642783906),(1943,111225344837137533896097839),(1945,14093884496544566591535),(1947,1085491217536663709),(1948,2150145887743171664255145149112326),(1949,1035945575865442440),(1954,1117016417478754461),(1956,132506520756388),(1958,136350113390724),(1959,1148554259522642124),(1961,9408956494009484419229),(1965,8265145769249046364316),(1966,9187577558966287073376),(1969,8560325195776425787526),(1970,1044962118283944007),(1971,5172633493308612027649046307135638),(1972,1117016417277452494),(1973,1112516666678870180),(1976,1035927981732978822),(1977,70126183859670450447646854),(1982,1121523865865715808),(1984,136351724003358),(1988,16644194441),(1989,1116992773749923863),(1992,8437754773363609411126034650513449),(1994,1148557009576755357),(1997,419245489656327940694835022077740082954246),(1999,1144051210187161700),(2000,1080995317645164711),(2001,132506654990502),(2004,851279296895164548),(2005,1116978476005171285),(2007,1044937379474096264),(2008,1008906932381810718),(2009,124826276857169123925016614),(2015,2109625644956379683443027552411689),(2016,9335151509363181977757),(2018,314467903544966805623409025044),(2020,124824800887933254664364063),(2021,139648513851446),(2022,9445872513899338244253),(2024,633901773896676373164203933905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ec6878ea31315 0x2f443118d19143a 0x168a07dc6230e2a 0x346451741dd8d22) (w 0xbec2e286d6841b 0x239c46d87d715ee 0x14dc077835f0eb6 0x9dc49f892c84ef)) (q (w 0x1b8c023885905b2 0x194444280850d22 0x3ec25e84d31efa 0x9843538739030a) (w 0x343c31184831a32 0x3ec26989c50696 0x1af431181dd041a 0x3a8c3d0886883bb))) (q (q (w 0xdbc3998d0f0dc6 0x188c07d84d303ba 0x77609a88c881f7 0x3ec0c2831306c9) (w 0xdbe488814a86cb 0x25422d1cc731e42 0x342c468814b024e 0x24b455f8c731e42)) (q (w 0x32a413b8ca10826 0x1b8c023885905b2 0x1ce431088851916 0x134c38a87a10906) (w 0x12f40c280fb1352 0x29243288365145e 0x2b4c6878a411d46 0x334415c8f3884ef)))) (q (q (q (w 0x30bc3eb81fb0246 0x2446b86071142 0x74c16c86510626 0x9de5b382768573) (w 0x28721cec39d008d 0x9dc3108d1917a2 0x2a9c58a42778e2a 0xc6a13bc71504ee)) (q (w 0xc4c004831705be 0x120e0ee8df085bf 0x39a2e0c89d0ef9 0x30bc3eb81fb0246) (w 0x74c16c83130012 0x241ae894081cf 0x7ee17a81238626 0xbd6241812b1be1))) (q (q (w 0x211a241cc4d1311 0x31fc1a546238262 0x1a461b28715154e 0x32b235ecca901cd) (w 0x287a36bccb11e26 0x1de665489a50906 0x143c4d384831461 0x32a415082ab0ef2)) (q (w 0x1b8c3d080470b76 0x22143998c8b0176 0x1c54130862117a2 0xd9413b80fb030a) (w 0x2ee3488d0f1d46 0x3ee07480f10245 0x194442884050eed 0x2df45434123954a))))) (q (q (q (q (w 0x9de5d58046830b 0x2f8a1b2c8a31bc1 0x1016253849d1dba 0x120e2098b7d085d) (w 0x3be22ddc00d1bd9 0xf64bf8113007a 0x324062827b0141 0x326009865e8143)) (q (w 0x44e2a68b730a7a 0x2f72064c0170191 0x205a29ec69b0b16 0x4c2dd46218cae) (w 0x150c2ab80c88b77 0x14fc2a880c88aaf 0x1a464188ad88cbf 0xc62303c6130c0d))) (q (q (w 0xb6461787d703f6 0x1b8e328875c83f7 0x44a0eac7b703a9 0x68e3cf874f0346) (w 0x24d438acac11ae1 0x11bc0ec804c8ef3 0x24cc729834d0f7e 0x2432889951cc2)) (q (w 0x229c54c867d0626 0x320c478837f11de 0x24d44768aa50e72 0x1363dc87588013) (w 0x13722f4c5e90639 0x382c2c6478387c2 0x177418583ed0ec2 0x1c0431c81e51ed6)))) (q (q (q (w 0x79671f86eb1606 0x30bc41085e91039 0x23d447682b1091a 0xfa42b8809f0862) (w 0x25446a38061072a 0x60c488811711a2 0xb64042867d184a 0x12f428789df1486)) (q (w 0x17c431c8ec30176 0x1edc1308e3f02ee 0xfa602387391606 0x242c2f4c1b50b55) (w 0x10c444882cf091a 0x351c03088f3013e 0x2ecc464884d1546 0x18e461281831222))) (q (q (w 0x21458187b70ee6 0xfa410689dd0a56 0x5dc67f85f10c72 0x1d542f443e99c7e) (w 0x72c358890905f6 0x27c12582b1059e 0x3a6c2188d47091a 0x2edc644893f01ca)) (q (w 0x22445e48929029e 0x23cc3eb8aa506fe 0x158c47a88ed11e2 0x28740428f1705b2) (w 0xfa46aa89db1436 0x1eb413087b70696 0x38fc0bb81e5008e 0x3b0c05d8b0319fe)))))) (q (q (q (q (q (w 0x6e204fc5f10c72 0x31ec56888db0926 0x16f433e86510c1a 0x234c0c841778e72) (w 0x159c0bb852f0b42 0x1ce430685bd126a 0x361c35f41778ca2 0x265445886ad08de)) (q (w 0x2a94453837f0a4e 0x5dc47688ef11e2 0x27c450d8aab008e 0x18347618a1d1446) (w 0x194439c80bb1442 0x24bc2558c888323 0x24d44768aa51792 0x180c02389530ad6))) (q (q (w 0x2142878a311556 0x18e405d8a5b14a2 0x6e658187ad1c16 0x39844aa87c513c5) (w 0x180c31e89990396 0x34c470580bb010a 0x1ce4328875711c2 0x18e438b87310dca)) (q (w 0x5de33e817683cb 0x2ec0f28a351466 0x1d5c46d8abf0156 0x143c39c82610ca2) (w 0x19644fd41e58a56 0x26641ca8cef03f2 0x18f46de895d13da 0x21439886030dca)))) (q (q (q (w 0x299c1a580bd0e2e 0x18e405d81b903ca 0x382c130809f0ee6 0xd320dccb030f5a) (w 0x123454c843307c2 0x183449a8e5311da 0x33820f2c6510e72 0x398435681cb0562)) (q (w 0x23b44788a9906fe 0x7e446e434d8c1a 0x18e4670824b0562 0x3c4412643e9810a) (w 0x2a6c44b82b1074e 0x2141f481cb1cc2 0x290433e860d0ca2 0x18e405d8a4315ae))) (q (q (w 0x6442b181e488df 0x355450f8a2b010a 0x1eb423781b91442 0x27c1308e0b1606) (w 0x27e31c8ec30176 0x322c7b180070bad 0x2ec4fb86ed0fe6 0x64674583f10c5a)) (q (w 0x34ea0dcc3f31ec5 0x9f46c641e587fa 0x12ae38e88fa88df 0x14fc384803b09d1) (w 0xdd4023403b8e8e 0x21245a785dc86eb 0x1c0441186270dd6 0x10ec29a45278176))))) (q (q (q (q (w 0x3bc1c4819e8877 0xf9c023453586be 0x16863c7804687cf 0x2b622ebc60d1ad5) (w 0x32320bbc1771582 0x5dc4cf859f0012 0x131c5bc89b914e2 0x26a44d789a10e06)) (q (w 0x26b44d5860d011e 0x13bc70589b30176 0x2e401988828013 0x20439b818302a2) (w 0x26cc246849911fe 0x167e04789a91c16 0xac46358f191241 0x167c2d58dd1111a))) (q (q (w 0x249c67e834f0abe 0x3c0437086e5008e 0x5dc4dc87a11742 0x1c5c00489a50a56) (w 0x26bc01489a109de 0x183404789a912c6 0x26ac32880bb135a 0x2b62004ce0b1366)) (q (w 0x394c47685a5154a 0x20a433e87391e2e 0x26943818ba11372 0x194400489a70a1e) (w 0x2ec4d689ab0c1a 0x382c4d9808f1352 0x2ce45e489208013 0x23b40c88aa5020a)))) (q (q (q (w 0x269c2878f17134a 0x26e433e8cff12c6 0x2ec4d687011742 0x382c4d9808f1352) (w 0x2040c188828b3f 0x6d449088ff18e6 0x2dd439b89430366 0x333c4d2850f134e)) (q (w 0x385c4dc87a10e26 0x183432885a90b4e 0x258c2cf89ab0012 0x382c4d980bb135a) (w 0x12fa004c08f1352 0x10ea0ecc3e503b2 0x2448e44bf8a7e 0x21541f8843a8a7f))) (q (q (w 0x1bb4397443b8dfe 0x197c21d8eeb0ec6 0x25ec3d686ff1c16 0x10ee00489b70a7e) (w 0x186a2cfcb1b136d 0x1bfc2cf86e90dda 0x138c6e4459f936e 0x10ec21b859f0e66)) (q (w 0x1eb429f8e0b12f6 0x22d2c009136e 0x9c43ed856d1162 0x2a6455f837f05ee) (w 0x2234445888f0fae 0x3bec47f85d5112a 0x280c039840d085a 0x26bc01489a101ca))))))) (q (q (q (q (q (q (w 0x158c236844105b2 0x44cb8aa68003 0x36c430589ab0b7a 0x155449087330b4a) (w 0x26cc33e859f0a4a 0x11c04789a91c16 0x28044cf87ad11d2 0x269c4bd80bb135a)) (q (w 0x10dc00489b70a7e 0x26dc37f80cd0876 0x4145e640018012 0xa64358d928013) (w 0x16da047c3a51afd 0x1b5c02340cd8f4e 0x10ee204862284e3 0x14fe1e58e81078d))) (q (q (w 0x26d2071c6e701c5 0x102443d40018002 0x195413485ca8adb 0x167e1f886c884d3) (w 0x364428380630a01 0x11a1c1c1370706 0x1f8402341038206 0x1cc42ec8ae68a03)) (q (w 0x1bb4273803d1126 0xf638184e90df6 0x19aa2d2c7b10a7d 0x1e9c23845a78f62) (w 0x4d46ca4471837a 0x17a63b880468bb3 0x11a187c30f008d 0xd9c023430d861a)))) (q (q (q (w 0xdce1b9804686cf 0x11a085c10b008d 0xbbc08a43098612 0x3de07b8046822b) (w 0x11a083c107008d 0x1c4402345f18e0a 0x188e38780468c37 0xe1a171c2e3008d)) (q (w 0xbfc023438785de 0xb96172804685ff 0x7da0f7c2ef03dd 0xc0c02341f785de) (w 0xc1618280468607 0x11a335cc23008d 0xbbc65b46b1999a 0x1b2669f80468d7f))) (q (q (w 0x11a36bc89b008d 0x342402343818702 0x1c1665680468dff 0x359a387cd61008d) (w 0x2c34023471185de 0xcfe19f80468e63 0x11a3b0c8eb008d 0x353402340ff81fe)) (q (w 0x15be2b780468ee3 0x11a3c7cea1008d 0x3c0402345898b12 0x1efe4b280468f3f) (w 0x11a3e2c2ef1d75 0x212c02342b7856e 0x1d0e17787428fc3 0x11a198c331008d))))) (q (q (q (q (w 0x19e4023430b8616 0x203642e80468cf3 0x11a288c511008d 0x1fac023433d867a) (w 0x1a3634680468fd7 0x11a411cb1f008d 0x6a40234829994a 0x20c678a80468353)) (q (w 0x11a119c233008d 0x165c023483790da 0x211e6d980468b2f 0x11a2e9c5d3008d) (w 0xbbc2fe42398472 0x1e763ce80468bfb 0x3ea228bc517008d 0x1114023484985de))) (q (q (w 0x19161778644888b 0x11a425c2ef13f5 0xbbc48341ed83da 0x2156589804690a3) (w 0x11a05ec0bd008d 0x224c02347c18f82 0xb86170804690b3 0x11a42eca63008d)) (q (w 0x118c023437786ee 0x1486290804688c7 0x11a1a0c341008d 0x29ac023445d88ba) (w 0xb9e173804690cb 0x167a293c2ef0a4d 0xf402342ef85de 0x28a405d8a20807b)))) (q (q (q (w 0x167e16c8e90808f 0x1eec59a84230861 0x1d0c19c44238962 0xe2c1c88b9e90d3) (w 0x143e487ef024a 0x4961c681da800b 0x11842c68ead0ced 0x76e3758f6b0bba)) (q (w 0x19f449a87e51301 0x123459d8c328b1b 0x19f42da85b90abe 0x3e46a388ca8dd7) (w 0x14ee29d814b0652 0x392451c804d147d 0x28cc0348a3d0c6a 0x2d6c3808a310176))) (q (q (w 0x1d6413046358f72 0x18d45588a3f0fdf 0x2d6c51987011462 0x28ec05d820d0f72) (w 0x18d65178069147a 0x21ae4a68049129d 0x21b602380491465 0x67a37ec49d0df9)) (q (w 0x12aa43dc0ef06be 0x16dc73186fd187e 0x3da42dc44ab8afa 0x21fe76a8f4515da) (w 0x58a441c5631f65 0x1db20b1c40f1d82 0x264c5408aff12ae 0x163c76b48858ee6)))))) (q (q (q (q (q (w 0x153c3e187929113 0x141c73f869b0c4a 0x1c8428286f70de6 0x81c5e4454f881e) (w 0x39ec1ad42078a62 0x16fc38d874086b7 0x362c5e285c88d37 0x42442485e28b93)) (q (w 0x1d0627284e70dee 0x1f0e6d48cdf0df9 0x322319c7030c65 0x2992224c4490d4e) (w 0x30fc2ba898509fe 0x2992224ce830892 0x131c22483eb1202 0x10b402988c889ff))) (q (q (w 0x365420787c301a6 0x2c8436f84ff108a 0x112425383eb14ae 0x379c7234053898e) (w 0x65c1ed40d38822 0x10e2224cd9301f2 0x34c6c980f9032e 0xfac52b8b210dbe)) (q (w 0x34e02984c7094e 0x104456482af0025 0x18cc0a28cc0855f 0x23241ec8e47140e) (w 0x1e4426383630892 0x3e46c980d30bce 0xaba0a2c053032e 0x1b7c27283d9026a)))) (q (q (q (w 0x364c07c8197028a 0x5160698053098e 0xfcc029819707b1 0x13a436f836309ce) (w 0x14e06984c7028a 0x15d475b80db0a45 0x1b8474f8053002e 0x34c0a284e90dbe)) (q (w 0x4ac5644053898e 0x14c2a28539002e 0x10b461a802c81a7 0xfcc0ee402d89c6) (w 0x15ec2f9802d09d6 0x32437e8c5b1592 0x151429c84c7128a 0x233a06dc0d300a6))) (q (q (w 0xb427583f3026a 0x12c40698053130a 0x17cc4438ac901b6 0x51626384090af6) (w 0x131c0168acb087d 0x105c0cb84090be6 0x34c029857b028a 0x18cc14b80db0962)) (q (w 0x5ea016c05301b6 0x792029c4b10f76 0x269457185d7010a 0x37bc24683a71a62) (w 0x2b6456888db11c2 0x1ce430685e71aaa 0x28a2069ca270ca2 0x211c39840db8462))))) (q (q (q (q (w 0x29e43d686390cd6 0x1ec41bb41459452 0x52a0a2c975028a 0x15bc71489110f7e) (w 0x7761738a2882f7 0x14120f2c4111bb5 0x1241d84231883e 0x1b7c377830e855f)) (q (w 0xd8e1af84d0861f 0xdde2b5839519dd 0x52c0a780f500d9 0xec64b8814a80db) (w 0x149429b85111271 0xfae3d88a8087b3 0x95c1bc816d0319 0xd0e3cd834282db))) (q (q (w 0xc621bcc1951821 0xc620ffc1ff023a 0x3421bcc2d906f2 0x1432068c11902aa) (w 0x105e21b84410aba 0x15f40de845915f1 0x199431485da883f 0x1cc71b443f87da)) (q (w 0x40407a84388893 0x13463d288d48873 0xd243768e3f1475 0x18a478f843289ff) (w 0x14fc47c8ade8a23 0x1fbc51e455d8f62 0x2ec5198a31106e 0x2fe42e745758f72)))) (q (q (q (w 0x28cc2ba8ec3134e 0x27743dc8a310176 0x1674106860b0c6a 0xe4479c45759476) (w 0x7fc35c865d0716 0x2fe44e58e591f7e 0x30244a78ec3134e 0x1b8451e82d91436)) (q (w 0x2e843ca839d199e 0x182c2ba8a3f166e 0x18d43dc820d13ba 0x28cc4fa8a351462) (w 0x3c2451d859d0176 0x2e24512420d9476 0x28ea1c8c8390136 0x14ac0bb45758b62))) (q (q (w 0x28d42ba8a1b02ef 0x28bc05d8a3313ea 0x28e43d08a3f041a 0x28c45818a3b0f6e) (w 0x28ea2baca3b19f6 0x2a9c51e457b9606 0x15d651d85750afb 0x3dca16bc2d71475)) (q (w 0x2ecc096864b0cb2 0x2ec0c78c25024e 0x28ec2bd87270e32 0x2e2c67b45cf8aea) (w 0x3d45ed892a8baf 0x52c038864b0a42 0x6d47374633829e 0xb3c1a8890b02a6)))))))) (q (q (q (q (q (q (q (w 0x9347d783bf0782 0x2140c188cb1a8e 0xe542eb8633022e 0x1c9c2e7894f109a) (w 0x28bc16b8a3d0af6 0x2cdc37786e9041a 0x15d438c89dd0e26 0x198c29342d79476)) (q (w 0x1f6412380451462 0xb5c4d380bb1466 0x30e21a8ca3b0f5a 0x184433e8499057e) (w 0xf0676c8a24877f 0x286a293c72b1475 0x14c42958b2b007a 0xb5c1068a2f0a4a))) (q (q (w 0x974132403d9476 0xd041e68381053a 0x1eb422e87d914f2 0x28ec16b89790b12) (w 0x200c185839c853b 0xf1c1a082d704ba 0x28ec7058a3b079a 0x2074714884c84bb)) (q (w 0x19f430882bf0932 0x1e843db8a3f1472 0x14841a0890b04ba 0x83451780bb1466) (w 0x28f451d82d7134e 0xce40f6425d853a 0x27d451a81771462 0x83451780bb1466)))) (q (q (q (w 0x1edc51c825d03db 0x28f451d87a1147e 0x168450d4341853a 0xe041a08b428703) (w 0x97413b830905ca 0x2ffc551425d9476 0x28fc4a789dd0e72 0x25e41d48ae10742)) (q (w 0x1d821a0c353147a 0x1ccc2f881510c5a 0x1aca1cec39d0dde 0x1ce433e875b159e) (w 0x184424c8ba1147e 0x1c1451c82b11216 0x28cc1a084630796 0x269c1068a2f0176))) (q (q (w 0xf451d85f105ae 0x29cc1a9829d147a 0xd0612e837312f2 0x1ab424982bb0b19) (w 0x27743f286c11c2e 0x157c42685610fd6 0x2afc1bf89350ace 0x28d43ad88db11c6)) (q (w 0xf41068a2f13ea 0x19f414e8a3d0e72 0xb5c4d38611147e 0x28e451d80bb1466) (w 0xa2c1a087a10f6e 0x25e412e835314e6 0x32a473a403d9476 0x394084853b13ba))))) (q (q (q (q (w 0x164c1c48a3109fe 0x269c05d8a3304c6 0x1c0c5d08a3f05ae 0x28c212eca3b1436) (w 0x1ccc4ee862704da 0x97451c87b7064e 0x23843eb8abf1a62 0xd7c5e488e711b6)) (q (w 0x2ec51989f5146a 0xb5c4d3820d145e 0x1c0c5d08a3f007a 0x14fa12eca3b1436) (w 0x2e844bc83510712 0x27743d68a1b0e06 0x28ec12e8a3d1402 0x8041c88246864f))) (q (q (w 0x6941de816a8683 0x2ddc14f80f9197e 0xd4c6ac836b0296 0xf1c4a78bb30562) (w 0xd041c483950796 0x32a41938a390cfa 0x1ccc0c989dd0c16 0x28f43d68aa71402)) (q (w 0x1c0c5d08a3f04ba 0x2ec51989791436 0x5bc51d82d7134e 0x72c529416b807a) (w 0x38fc3d681db147a 0x8345178db10c5a 0x28c438082d90d4e 0xf40778ca90d72)))) (q (q (q (w 0x28cc0b582d7134e 0x28fa0d2ca3b0176 0x28c438081a51742 0xf40778ca90d72) (w 0x28cc0b582d7134e 0x36c20d2ca3b0176 0x20d45bf82f71796 0x28c40d28389048e)) (q (w 0x3bc16c8ca90d72 0xb5c4d3803d02d6 0xf651d80bb1466 0x28c20d2ca011475) (w 0x28f412ec1771416 0x28cc4fa8a35034a 0x5ac01e89dd0176 0x5ae51d820d145e))) (q (q (w 0x27740b58ab1147d 0x98451d82d7007a 0x98451d403d9476 0x28fc640894e82d7) (w 0x2f0478c8c21147a 0x24ac1068a2f12f2 0x28cc4d38201007a 0xb5c6548a3b0176)) (q (w 0x97c6d88a30834b 0x28ec05d8a33134e 0x6960d282b105ae 0x269c1e885271461) (w 0x69459b80bb1466 0xa7e51d82d702d6 0x28f2193c9c31c71 0x69451f8327053e)))))) (q (q (q (q (q (w 0x69601e892b12f2 0x24ac50d810509fd 0x31cc5d9429f807a 0x320401e892b00da) (w 0x269c1068a2f0402 0x2ec51987ad147a 0x1e8451f82d71952 0xc92036ca3b034a)) (q (w 0xafc24c881d0c42 0x24dc5cf806d1216 0x1a241c6829f0a56 0x9b439c83411462) (w 0x1eb451f8a3d0cfa 0xb6465481a50f42 0x83451789f5146a 0xb5c4d3816b0c22))) (q (q (w 0x1b651d80bb1466 0x28cc4fa8a3504b9 0x28bc0b58a3b0176 0x1c643c441a5841a) (w 0x8a4426880e84bb 0x286c14f81051462 0x269c1068a2f034a 0x5ac353825d147e)) (q (w 0x25e416b803d1256 0x15f451d80bb1466 0x5aa0d2ca3b0e32 0x40c1c08a3b03da) (w 0x28f401e892b06ea 0x6944ee806d053a 0x1e8456e8f1882d7 0xb94184816b147e)))) (q (q (q (w 0x17c42f483750206 0x24ac0d289dd00da 0xf64bc8a3b007a 0x1b63e0830f19a9) (w 0xd220b5cb630981 0xeac5c541a5820a 0xa2401f41ed829a 0x7b201fc1eb0bc6)) (q (w 0x5420f5c79317ee 0x1fcc216840d133a 0x7b643083f11d16 0x976492835f13d9) (w 0x10b430c81ed1e75 0x1fcc26383f10866 0x237a0f6ce8b10c2 0x1a0415d861702e6))) (q (q (w 0x1f5c1bf86ab0d6a 0x385c47388e31506 0x9b653780ab0ebe 0x2f1c45286d119b9) (w 0x27ac0b982d90fa2 0x2a72144c53106be 0x390c0b4895b0712 0xa2414ec6171cb6)) (q (w 0x178c0e581ef04a6 0xd7c298826d0c9e 0x292c49c8a6514f6 0x18a402089b51502) (w 0x4243e283dd0c5a 0xfc438684d301ca 0x1fcc37b86fb0dda 0x21840f68405091a))))) (q (q (q (q (w 0x131c01e8e8b0992 0xa7e22c855a8513 0x6cc2b28b1118dd 0x3d344b8895b02e6) (w 0x17ea15dc53106be 0x2f1c45286d10b9a 0x27ac0b982d90fa2 0xa7216bc53106be)) (q (w 0x72c0f782d704a6 0xa2432783ff0bc6 0xaec30c8a6504da 0x24e453d835f0a62) (w 0x18a44da8a811496 0x1c3426982ef0c5a 0x1bec37680ab07e2 0xf424687f30dee))) (q (q (w 0x10474980e5098e 0x101414f8d9307ba 0x218474584c903da 0x9b622d867684a7) (w 0x2d8458581e11b6e 0x1bb41f8870d1e06 0xa260f684c90dee 0x21843f988bd04a5)) (q (w 0x32129c2891d16 0x1f1422c829d88f2 0x94c30582ef085e 0x1fcc26483f10512) (w 0x94e0f68e8b10c2 0x1f42144c2b51e5d 0x16ea16bc35f0a62 0x2c2c217845b08f2)))) (q (q (q (w 0x1bdc1f8870d0c62 0x3a2c43087f30992 0x272414e42ef83da 0xa7637b842f0f8a) (w 0x197c22d874112cd 0x1324379870d0b76 0x1c343a0876e861f 0x27ac1ca8340864b)) (q (w 0x3d344b8867d12b6 0x29ec3a8814d15fe 0xc9c1788172864f 0xbc637d86ed07ba) (w 0x19f42b18c3d0d65 0xc9c0f58a82864f 0x6dc15f82f1007e 0x29ec53289151272))) (q (q (w 0x1bb401e89b51496 0x149437b870d098e 0x1bcc192855509be 0x7ae15f8326807f) (w 0x299448a8939036e 0xf44da8a4b14f6 0xfc5ee816905e3 0x178c19285250aaa)) (q (w 0x1bcc376870d09a6 0x27aa01fc4c70dee 0x7e410083890656 0x1bb433e88830fb6) (w 0x2f72192cabf0df6 0xc94193ca8315fe 0x245415f86b51172 0x26d45258a7b14ca))))))) (q (q (q (q (q (q (w 0x11ec01f864f007a 0x1864187847d0942 0xa74305862d0c52 0x1bb41f882530ea2) (w 0x101424687f3098e 0x3a2c264886103da 0xbc4193403f85de 0x94e29287510aaa)) (q (w 0x12341298829053d 0x11ec217860b0c32 0x127c23e84a108f2 0x42c22c81910b76) (w 0x1014177803f0f1e 0x132426387f303da 0xfc443086ed0df6 0x33cc064403f9d16))) (q (q (w 0xfc40e685451dba 0x3a2c464807312e6 0x646386803f023e 0x6020e6c4a119e5) (w 0x37120c0c42d00ba 0x145414f41ed8c32 0x15b4283842d0cbe 0x94e03981350822)) (q (w 0xa760308bd70971 0x3bf42178b4d08b2 0x94c03986310532 0x47c74588c90322) (w 0xfc0d289730e1a 0x159458b429987e2 0x2a044ad82d70366 0xa7214fca4b1272)))) (q (q (q (w 0x3a2c464819108f2 0x25cc22c870d023e 0xaec5eb429d807e 0x123432f84b91502) (w 0x26d449c8a4b08b2 0x31941db821c8577 0x28341a98d7a843b 0x193c3fb837f0512)) (q (w 0x16ac6e88895111e 0x6dc15f8a6f0aca 0x3d3410e80648513 0x2a0c3a2828912b6) (w 0x11f423f891505e2 0x11b4250847b169a 0x299449c89b50576 0x182c3168a4b14f6))) (q (q (w 0x2ac246829d085e 0x14941a480e50dae 0x94c01e807303da 0x47c74588c90322) (w 0xfc0d289730e1a 0x16aa10ec29907e2 0x12640db831909ee 0x80448a8835111a)) (q (w 0x27ac0c082d705b2 0x14940728e5b02e6 0x3914541428980e6 0x2a0414f820702e6) (w 0x256c2b289390366 0x60448a429d9496 0x2a04144829d0932 0x299449c89b50cbe))))) (q (q (q (q (w 0x10340308a4b14f6 0x10cc2168a7f0c5a 0x94c01e8299043a 0x2324039819103da) (w 0x6941f886d71d16 0xd24072870d023e 0x60601f89730a4a 0xf7c21780850bf9)) (q (w 0x3a2c43083db1702 0xfc08f83f10dae 0xfe0c086290e1a 0xfc0398dbb085d) (w 0xfe0c083f10c52 0x60626584c90b75 0x2b1a0d2c7a51be9 0x8561718331042a))) (q (q (w 0x73210ec3fd08a1 0x3d3c066406f80de 0x73630c869a819b 0x1f5c10181fd1f35) (w 0x1d6c45288e70bee 0xd7c33e87390fa2 0x3f668380fc83fb 0x822101c56b1031)) (q (w 0x2c4032404f809e 0x270c64781748413 0x3482129c59d152a 0xfc28687af097e) (w 0x12451685470e12 0x94c54a8a3f1a5e 0x12fc06442538f66 0x151c01f850d0f5e)))) (q (q (q (w 0x28a2144c7b31a5e 0x11c375860b0e66 0x12410642998f66 0x193c1ca8298841b) (w 0x1d1c06e876710d6 0x2cd42dc8abd0dfa 0xa2410682530f66 0x47618f0e81bb)) (q (w 0x36c55e81dd1e4e 0x16dc435855f072a 0x3742a5849d1c2a 0x94c3d98289008e) (w 0x2a541068b4b041a 0x3763d78f0e81b7 0x77637f8bb70295 0x1daa034c06913d5))) (q (q (w 0x1772106c769196a 0x1d6a129c5e3084a 0x1cec294428998ae 0x2c3c547893a8533) (w 0x10dc2208558853b 0x93e1278000853f 0xaee230845b0859 0x106430482ad016d)) (q (w 0x1fa446440b780ca 0x1c5c67d42d7937a 0x1cdc3f08b8085df 0x4ac09a8b8085e3) (w 0xf42b782f0861f 0x1e7c3db885c85e3 0x20145fe842c864b 0xc9417843278a06)))))) (q (q (q (q (q (w 0x1b240a842f1807a 0xcc628782f0864b 0xfc1a4c50f1451 0x38a42b78b8086a3) (w 0xdae51482b701fe 0xdaa1c0cc030ba9 0x28a21b5c2f10a1e 0x292c1c8c5a10662)) (q (w 0x70c40682748743 0xede13b82f10612 0x20345a187a104e9 0xb9417883090386) (w 0x215448a43b7876e 0x2fac44683bd8baa 0x292c17885650a62 0x194415b8001193a))) (q (q (w 0x2db41d043db94b2 0x70e18481c3101a 0x70c13b85971451 0x15944a641c3876e) (w 0x80441e4277943a 0x7cc1dc83c28743 0xc3409486231992 0x52c017833f1192)) (q (w 0xbc4277833902a2 0xdbc64481c30612 0x382c1c841c3864a 0x7ce0e18e0b1496) (w 0xc34311856f1991 0x2d0c1e68b3105ca 0xc240e181f30f76 0x7ce20b859a8387)))) (q (q (q (w 0x50c00a80ff1026 0xdd453c82f109de 0x3d343dd8a4704aa 0x2992172c56f1c16) (w 0x8fc100860b1082 0x31a418c4235846a 0xff40e68a650402 0x2a945508a9f09fa)) (q (w 0x119411a880b1012 0xc1437e83ed0b72 0x15dc7a78cc90396 0xc441e5806d0abe) (w 0x2a0c1d487a7067a 0x12f429b82bf18be 0x256c4f58a29122a 0xdd41a982f11272))) (q (q (w 0x2fe40008a79017a 0x45c0a8808100ce 0x25145398911157a 0x52c17288c901fe) (w 0x322419c856f0386 0x8d43dc839c846b 0x17c45d042359912 0xb9613a82f0847f)) (q (w 0x25d2184c235047e 0xc24409830d8f3a 0x188c5d08a28864b 0x2a943af8651143e) (w 0x289c58785d5111a 0x287449482771212 0x2f41ba835305e2 0x36442c427794f2))))) (q (q (q (q (w 0xcf630d84e709d2 0xf2a19fc03f1481 0xc2418683731522 0xfc1ed436f8386) (w 0xdd449c895b14f6 0x9dc1f38a79017a 0xc9403681cb046a 0xdbc1b38b2d185a)) (q (w 0xdcc184830d1522 0xfc52c42778386 0x2a943af86510723 0x14c42ea83b7911a) (w 0x292c49c891514f6 0x2f41ba835307ce 0x30b4192823514f2 0xc442af8367165a))) (q (q (w 0x2a44539836f0542 0x70c1b98309061a 0xc1413b818f03ba 0x2cb4616806d05fe) (w 0xc34548832506de 0x70c1b383730612 0x1ce42b1838080db 0x24a45168909161e)) (q (w 0xdac22a895a83bb 0x12640db89eb1506 0x245453c80bd0a62 0x77415b83e71272) (w 0x2f41ba835305e2 0xf9c525427794f2 0x9de13b8a1d056e 0xf2c596839d1495)))) (q (q (q (w 0x14dc62f895115c2 0xbc452789df125a 0xd9c1b9837506a6 0x1b413b86a7128a) (w 0x70c53c80bd046a 0x8d417882770a1e 0x317a13bc1c300da 0x277c49689510a6e)) (q (w 0xe8217fc50f149e 0xc0413b43058c22 0xc261b58a4a84ef 0xc3613b823504c2) (w 0x2a0a192c03f1439 0x292c4f58939115e 0xdd41a982f112b6 0x8d40e18a79017a))) (q (q (w 0x9dc130830d00da 0xbfc1928a4080db 0x1edc5218abd0f9e 0x2f41ba83530176) (w 0x277c1ca877314f2 0x70c52582f112a2 0x292a13bc23500da 0x8d413b8a4f0f42)) (q (w 0xedc1de427780da 0x159413a85311452 0x1e844ad8a7b1272 0xdd41a982f10f4a) (w 0x1b411a8a79017a 0x38217fc2770386 0xadc19c85d701fe 0x77207fc2f109de))))))))) (q (q (q (q (q (q (q (q (w 0xd4c07f850f0602 0x70c53c80bd06ea 0x3fe178827705fe 0x256c4f588af1271) (w 0x3fc55e87b71506 0x2f41ba835305e2 0x9dc03681c314f2 0x143c0bd40ff85fe)) (q (w 0x3fc18487b705e2 0x24420bdc06d046a 0x28b20eec14b0ade 0x1edc0ee42778a1e) (w 0x5ec52580ff00da 0x203c130406d846a 0x446886791482 0x254441181290ae2))) (q (q (w 0x1c642808771149e 0x292c2f882430f56 0x29cc7968ef71486 0x2f41b982f112fa) (w 0x1b417181c314f2 0x25c51440ff8662 0x21ba07fc06d01fe 0x145c3b08215169a)) (q (w 0xfc2e9833d01b2 0xdd453c82f109de 0x3cb417082b70c36 0x1e745398ef706e6) (w 0x1b417181c301fe 0x1e9c418868c81b3 0x1ac433c83b081ff 0xca20bdc06d01b2)))) (q (q (q (w 0x1de40fc85711f02 0x2a0c0bd8a591422 0x3bdc53d8a6501fe 0x1f8c5398f2d0466) (w 0x2f41b9835305e2 0x1ac417181c314f2 0x7ca036c06d01b2 0x1eec11c8255148e)) (q (w 0x28b42f88c8e81b3 0x33207fc10b168e 0x1c3c2f1825307da 0xf1c1e6839f1006) (w 0x1d5c52c83530c9e 0x5ee3d38c7b0eb6 0x19fc18d81e91419 0x12b461787f70d02))) (q (q (w 0x9c65e41c391ce 0x34426e8237089a 0x20ec5848c4b1712 0x1b4418c88351072) (w 0xd641b0817b0daa 0x14dc1008a6f0c22 0x70c3538c2b12b6 0x14dc15f895b0242)) (q (w 0x29bc48a8c2b0402 0x2ac64789eb1272 0x1a9c15784bd01ca 0x3dc07084450082) (w 0x18445fc8271020e 0x40c0cb88310002 0x9e17887a700da 0x112c09089590635))))) (q (q (q (q (w 0x3d3c4ad83890402 0x29bc48a83d90abe 0x302466a89eb1272 0x1b842f88623069e) (w 0x2ac20b80270dbe 0x179c085810301ca 0x1a9c1788049055e 0x41c07b80e1088a)) (q (w 0x2fe4000827100da 0x9e0cb87a71062 0x45c18581c31bc9 0x22a40a7895f0396) (w 0x3e7c0398e290ca2 0x38407280ab057e 0x17c4397810701ee 0x40c49e85370f72))) (q (q (w 0x41008bf9055e 0xbc468c860b03c6 0x2a0c35889ef14ee 0x10603680ff004e) (w 0x1ee402081cf1231 0x1b407f80271506 0x9c1308a82804f 0x29ec2f88f5c8083)) (q (w 0x65c01380411026 0x36453d40278b3a 0xbc427782611e1e 0x65c036810b0206) (w 0x1a1a020c0270ee6 0x30bc0d4800117f2 0x342c40a88f514b2 0x256c0398121072a)))) (q (q (q (w 0x1040708027032e 0x2f429b810701ee 0xbc427789391e1e 0x1b45a381030216) (w 0x3dc0708e2913d6 0x389c020806d020e 0x41c07b804101c2 0x38a407040d180da)) (q (w 0x1b408380f70082 0x2434628895281b3 0x2c0c0e78db10002 0x182c06c8481091a) (w 0x346402587b9009a 0x1a9c33e80d1106e 0x13bc01387730082 0xbc4036810b0206))) (q (q (w 0x277c2878b40804f 0x143c4a64041860a 0x106085804112a2 0x38a40208277149d) (w 0x8fc17380bd1c4e 0x1a9c013810b05e2 0x1b408380f701c2 0x10401382e48083)) (q (w 0x40368041168e 0x9c13082748083 0x2d1c020804b85e2 0x106036804104c2) (w 0x12c0368261168d 0x3460f182f08097 0x296411f809f14b9 0x1b408580d10c1a)))))) (q (q (q (q (q (w 0x12c0cb804110ca 0x8fc0698a2c81a3 0x287414e804b0d4e 0x219450f8103004e) (w 0x3440a280bd032e 0x2d1c020806d0216 0x2013c06d01a2 0x219403a404180e2)) (q (w 0x41c5c089930216 0x9c532806d01ee 0x76c18183c28097 0x73430286a31d4a) (w 0x188c2df849d0b32 0x2e3c2188d47029e 0xcc452580a51c4e 0x42c03984130096))) (q (q (w 0x2e0430582f10092 0x299403680f7020e 0xb8c4bb404b804e 0x1d615e85b880e3) (w 0x2c2416f83e509b9 0x99c46288bb185e 0x19ec1c48a910d5e 0x1bf44df810d0776)) (q (w 0x194403a848d094e 0x73448a8a59057e 0x53c20b8271022e 0x3945fc87a71a8e) (w 0x425e80490216 0x14dc537899303c6 0x27ac15781031272 0x2e04209807300e2)))) (q (q (q (w 0x1c6c03680f7020e 0x9c178804b14ca 0x12617882750d4e 0x264c02488131579) (w 0x299405282748093 0x3dc0838b81004e 0x1e0a025c2f100da 0x296447681ed1612)) (q (w 0x38a44ad88151a16 0x124541804b14f6 0x14dc03889eb00e6 0x12f45c0893914ca) (w 0x41c07282f1055e 0x9c03680f70206 0x9c036810b008e 0x29447848a428093))) (q (q (w 0x278c4aa88150a1e 0x389c1308a691c52 0x41c07b88cf047e 0x13bc43680bd0a6e) (w 0x2884081893105e2 0x1b408580490176 0x14d44984027804e 0x30240d18cd512aa)) (q (w 0x32a42878a43039e 0x2e8455886e113c6 0x9c1308b030d4e 0x12638987a10176) (w 0xe6c12e8a0d1249 0x68c2928903128e 0x11343a781cf1812 0xe9c4ef89e511b2))))) (q (q (q (q (w 0x228444b89cb0fee 0x2ac2de85930ca2 0x1c4c3d08751004e 0x24ba024c6a70092) (w 0x68c66a89530a6a 0x290435f81cf1812 0x4558804913c2 0x1b843538713004e)) (q (w 0x1ccc3058ba10e02 0x9843d08b030f42 0x1d6449740498a1e 0x662025c931127a) (w 0x31cc71388c90252 0x278c3ac889880db 0x9840258fcb00da 0x12405d8e0b1b62))) (q (q (w 0x1d646d88a4080db 0x24b452782171492 0x71c0368a4313be 0x1b628780490176) (w 0x1b43dc850f1259 0x2904407800080e3 0x3ec471f809f0ae2 0x277c5278a490e32)) (q (w 0x1edc038850f1486 0x134c05d806d0f72 0x38fc520406d8092 0x2c0c72e40718f72) (w 0x1c6403883cb0646 0x22644ef40718176 0xe244ca886900e2 0x134c49a826309ea)))) (q (q (q (w 0x236c55f83a702de 0x1b4013873906c6 0x44c48a5080e3 0x1ee47618db11d8a) (w 0xd7c05d80711486 0x34a2038c02700da 0x3b14000859303a6 0x2d6c3808a5d1d86)) (q (w 0x293c53489ef0f72 0xd7c02480bb00e2 0x984013806d01de 0xe64000406d8a1e) (w 0x2ec5348ec31f3e 0x9c5278d1914ee 0x126287806d0092 0x71c0ea8e290b45))) (q (q (w 0xffc29940718176 0x136448940bd88a2 0x19440e982b909aa 0x36c4305800114a2) (w 0x34643dc8ec31d8a 0x9c05d8a5f1486 0x98439c850f00da 0x2f43ad40d18092)) (q (w 0xf2c66883530562 0x2dfc5528645078e 0xd047c88389071a 0x1ee4761860b0002) (w 0xc4c25e80ab1a32 0x1ce4344867d05b2 0x344036802704c2 0x1c449640bd8092))))))) (q (q (q (q (q (q (w 0xc147c8895118d6 0x2f404f80010c22 0x143c03682d909a6 0x124068867d004e) (w 0x27c654407184c2 0x9c036804900e2 0x134c04f404989a6 0xf8449f842e80db)) (q (w 0xd7c17984dd127a 0x238c63d875f0da6 0x398444f889d10e2 0x266429586510396) (w 0xdb43728a4f14ba 0x2c0c0428b610f42 0x1c5c01380bb0c72 0x12401e82ef0d4e))) (q (q (w 0x9c6548ec300da 0x2322038c31304c2 0x24f463987370306 0x26640e5824506be) (w 0x1e841b686e514ba 0x18e4581808516c2 0x2ec01382ef00da 0x1a9c024803d0e2e)) (q (w 0x1b6038831304c2 0x2f653483d114b9 0x1cdc46484391c61 0x34605d81c718e6) (w 0x34e3ea837902f1 0x6cc6358c6f106a 0x14ac497864706be 0x8041e88a4112a6)))) (q (q (q (w 0x24c46238a5081b3 0x32406880d981b2 0x1b84372892719fa 0x2f43d08ba10e16) (w 0x1c5c05d802719fe 0x9843538049007a 0x2f6036800100e2 0x184449a88811dbd)) (q (w 0x1b8c52840f78cfa 0xff42af80f71abe 0x3442678be90a12 0x10ec67b80c91192) (w 0x38a4098848b0122 0x98435387170176 0x1ce4000802705b2 0x1c403680bd19fe))) (q (q (w 0x66205ec049007a 0x31cc39b88c90256 0x467f80bd01b2 0xf405d802700da) (w 0x1c413086a70092 0x4ac3ef818280db 0x34639c8362817b 0x3447cf86511399)) (q (w 0xd7c2cf8afb11c2 0x2f40708c730096 0x1c0425580010e6e 0x34643dc8ec30dca) (w 0x2ec038806d19ae 0x12401e8717004e 0x18f44f7404b84c2 0xd7c07781f480db))))) (q (q (q (q (w 0x24946d889e103a6 0x33dc09b89e3160a 0x134c013886901c2 0x1b9405e804b04c2) (w 0x1c5c3d087331742 0x1c605d8049007a 0x1c439b8c7301c1 0x2e8439986e5017a)) (q (w 0x12401e87170f42 0x5dc4ef407184c2 0x18f44f189e1009a 0xc7c05d80ab19fe) (w 0x1a9c025807100da 0x126024803d04c2 0x293a025c56b040d 0x2026c7b90f42))) (q (q (w 0x27c52d89ed1f8a 0xf42698cff0c7a 0x39405d8a67055e 0x3acc013895d0122) (w 0x1a9c02482af007a 0x41ca8bbe80db 0x18f404f8a5b13da 0x134c036856b19fe)) (q (w 0x299c33e8b150d4e 0x2ec157803d1d66 0x32ac35c406d8092 0x9c0008ab113da) (w 0x1c0452d80bb14ce 0xabc01e8eb31742 0x3bc49d40718092 0x2c0c464807118e6)))) (q (q (q (w 0x1ccc37280bd0e6e 0x1b45428aef1742 0x3acc38b80270d4e 0x98402482af007a) (w 0x1b638b8e3a8093 0x4538899b13d9 0x1b44ae8dbd0b62 0x1ff454287b714fa)) (q (w 0x2c542638b791816 0x1c5c7598a2b14ce 0x1c602480bb004e 0x97c00e8389189d) (w 0x9c0008ca91e4e 0x24440a740bd8c1a 0x212c0fc837712ba 0x18e404286ed023e))) (q (q (w 0x158c01380bd0b62 0x1edc53e803f14b6 0x2c5405d8a67007a 0xd2c3818ba1150a) (w 0x3bb419440d980e2 0xefc35983891172 0x2f5c48b8d0d0932 0x2e72070ca7d0cfa)) (q (w 0x407081291aca 0x183406c89ed168a 0x1edc53e803f14b6 0x2a142b180bb14ce) (w 0xf41a587031742 0x296a06ccb1500e2 0xfc5818261017a 0x2a142b180bb14ce)))))) (q (q (q (q (q (w 0x2c5401e87031742 0xd2c06c896f13da 0x28643b340bd80e2 0x240c24681ea81b3) (w 0x1cc206806f085a 0x1c4c4f78e55119a 0x251a070c0bb13c6 0x38446681b31c52)) (q (w 0x277c4928dd31caa 0x24144b786db007a 0x98408f87330c16 0x1d8c0648b030002) (w 0xfc06c8525097e 0x2a9c37486ed1c16 0x2f403889c30f5a 0x3ecc3ee8f9e81c3))) (q (q (w 0x16ac44a888b0fae 0x213421688f7091a 0x1cc714840d00de 0x1c4c0138e551192) (w 0x47c399860b120a 0x12fc3b180c904c2 0x382c01f80d90a4a 0x270c55386e90dda)) (q (w 0x4070820100e2 0x374c05e87ad1606 0x382c01f80d90e66 0x270c55386e90dda) (w 0x1be05e87ad00e2 0x24b44c886bd1159 0x1bc5278a41148a 0x1b6c038803d004e)))) (q (q (q (w 0x2a9c37689050e26 0x98401f87330c16 0x2f43d68b030002 0x121415e406f81c2) (w 0x243c04084a10142 0x158c35e88950baa 0x29a45218a511262 0x1494070806f14be)) (q (w 0x12fc06c80010192 0x2c0c08f876304c2 0x24143058e0b007e 0x1ccc37486ed0e26) (w 0x2ec01386db154e 0x1eb4038803d1386 0x2e5c413406f817a 0x287c00086e90fba))) (q (q (w 0x158c6d8809f154e 0x1c401e89c3004e 0x36c50e80470f5a 0x1bc05e809713b6) (w 0x1e5451640718092 0x1bc02480bd00e2 0x382c513406f84c2 0x27c5f040718092)) (q (w 0x2f60248db1013f 0x494035802305f1 0x202441384030236 0x158c44180f7146e) (w 0x1ce404d82d90156 0x184433e82011952 0x33fc01e40238002 0x1ee45f08a1d0046))))) (q (q (q (q (w 0x1c40138a2300de 0x25c4ed8047017a 0x39473a406b8092 0x1ae0358db08137) (w 0x19444e58b030001 0x25c4ed806f00e2 0x11c0358a1f004e 0x272c000809f0092)) (q (w 0x1c40358a1f0ca2 0x9c023809713b6 0x1f9a023c06f0092 0xfa41a68a110482) (w 0x212c0fc867d00de 0x1c0c2d886ed023e 0x11c01f80850c72 0x149450b406b804e))) (q (q (w 0x2a945e48757125e 0x1ac5208f1711da 0x1bc39c8703004e 0x1bb4761803f0cfa) (w 0x18e43fe803d0b62 0x38cc497406b808e 0x3c5c4768aa51792 0xf403586511482)) (q (w 0xfc31c8ec30ffa 0x19f4023806f004e 0x335c1c189de80d7 0x1c602387030176) (w 0x8a472d8055164d 0x3a3204bc9df12a2 0x251c29c80c9131a 0x1d4c7338b330326)))) (q (q (q (w 0x15c404b87b9199e 0xe242af8071007a 0x11c0378263126a 0x11a038c06b0d4e) (w 0x1d4c44c4097867e 0x2a642c98047012e 0x1c4476806b0002 0x39ca038c02700de)) (q (w 0x254204bc1370fbe 0x335c26387fd00da 0x39d204fc0470e06 0x2f65bf8aa50512) (w 0xc6476f84fb1269 0x19f441a88a511da 0x2f2070c2010c22 0xf1c1a980e10dda))) (q (q (w 0xf419f87b9199e 0xd041c48395013e 0x1c416c8ca907a2 0x1ce40238703004e) (w 0x4308867d00de 0x18fc3e5407180d6 0x430885630046 0x252c1fc83d2813f)) (q (w 0x254c48d8259020a 0x27c01e87fd00da 0x2f41a983c30562 0xf4439c80470e06) (w 0x184433e83410712 0x32a46408aa51792 0x1bc03580010402 0x8a04fc02700e2)))))))) (q (q (q (q (w 0x131c410803d0c86 0x1ce4023809f0976 0xb64038806b00de 0x1c5c7234023804e) (w 0x3b7c01e811707fa 0x20d445280e10632 0xb6465482010046 0x19f4023806f004e)) (q (w 0x8e03580010c22 0x157c2b58383128d 0x131c38b8096813f 0x278204bc0470ffa) (w 0x203c04b80bd807e 0x131c3fe806d013e 0x4023806f0176 0x25e011807100d6))) (q (q (w 0x9646398e271565 0x11c01f892f013f 0x203c5528bc9017a 0xf478b856311da) (w 0x40388023012e 0x1bc013867d00d6 0xf2011c6a7008e 0x1ae2af856303e2)) (q (w 0x1da038c09f008d 0x172c48786d91c5a 0x22343eb8d310baa 0x14c43bb88e711c2) (w 0x1c4498835f1792 0x2944000865103a6 0x290c035803f0c72 0x2ec5a987530c16)))) (q (q (q (w 0x1bc3538047004e 0x42448840778046 0x11c487801917ae 0x175200cc0bb12aa) (w 0x262400040978a62 0x290c04fcec317f2 0x22445468019012e 0x35c446d88e5157e)) (q (w 0x1bc353802706be 0xfc528807713c6 0x6605d8023008e 0x255400f852519b5) (w 0x31cc08289110672 0x1bc00c893104b2 0x1dc4f186a70e06 0x8c023803f14a2))) (q (q (w 0x15ac52140198176 0x414488803112aa 0x2ec0e3825918e6 0x8c35380470e06) (w 0x335c01e401f8032 0x2ec2b585711486 0x1ff2018c0470e06 0x158c01e84c700da)) (q (w 0xc44aa809f1486 0x6400f893106be 0x2ec013803f14a2 0x984011806f008e) (w 0x33 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1376296),(1,9408979023553701060770),(2,17614015394803177156301048845757890564),(4,14295867549),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,2039935),(14,2576123542325499870564838168502313),(18,886396201694690895436865437737),(19,52),(20,117111814070405),(21,990895282651840645),(22,15101255893),(29,626464763342024317485643481222),(31,1876181),(32,9195020328),(34,93997782959210404992327709),(35,2040020),(36,2039893),(37,314474552489378214395135647773),(38,141303955308640),(39,262464748901864310168371920935),(41,132506252402847),(42,104465886683271),(52,139104865755190),(53,959367334467477599),(55,2039932),(56,136905305284765),(58,9445759910163349291144),(60,959381083127947397),(65,136348636086288),(71,140202162675895),(72,14429708436),(73,936845490053587077),(74,15099961385),(77,11363865418738669379637),(80,62871669594184056575164548),(81,389300641935207681905832873525591345864708),(82,132506655137927),(83,389300641935232441916208542080267184160785),(84,923325345322639495),(85,67),(89,927845989125062799),(91,40878446666613352337753491002952319111),(92,62871743390167550533894278),(93,2040039),(96,9445818460807936663688),(97,860283745827127432),(100,131956026753228),(102,1148554259522519244),(103,1153060606586691772),(104,14020097521897116704797),(105,4783931810507139662322766878123825097089458196),(106,8191210140077483270291),(108,5192923331761572848961158626582738),(109,16980385847),(110,1139547061341659350),(111,77078097884002593556127901),(113,9039850436711890976915),(115,71946615464798615456273562756710735901),(118,74961075454362628134158481),(121,9445881516150992003248),(125,2535563669436711720926666868187157),(126,74962256221653420981084317),(135,631415919036265032420110344324),(136,15503909011),(137,1080987620459790493),(138,7822122130718134927413),(143,134154714497157),(145,1032506373524700886170258415676),(156,69290329743051972336763571926949339177),(158,9150553446643297149060),(159,118209782366367),(174,470474040419427630577121108108),(175,9224385467181551575197),(177,1080990918592037060),(178,8302021208908934307984),(180,139649050722388),(181,633899657944387576351117729954),(182,6383285104566225485964),(184,232727055492779409290515403421915832835597604177027094),(185,1116992766971650089),(186,140204713115744),(192,117112150016204),(193,1204360),(194,9076843046387410665607),(195,999920074226901139),(197,544756487405648520216740724872),(200,131956765106389),(201,16577634437),(206,130857387729111),(207,215420307399721715249061290004),(210,9408965512754818957487),(213,8191210156572640796814),(220,70126184003809825900249221),(221,633902075796053850299794063534),(222,140202833797328),(223,1153054010859307153),(224,139104395829405),(226,8560329699926749085863),(228,16980418723),(232,124807321936022),(236,2109620692289528150187708707405829),(242,70126110221336580933607556),(246,1040457421158416519),(247,774711505958502453),(250,309519165776233357734404456468),(251,1026915284114505781),(253,589389830844573641925241528826678533570564),(254,95044101707482679754932815450784071648215305583566868),(255,93693817303195486557298695),(257,1720444883153936415),(259,314474552489441279634735104029),(260,62569216823395208158838919),(262,633901773896676373164203671724),(269,819750800968704134),(270,270885868099081109402000475304615513292841),(271,1035923583082487942),(272,1035927981531652230),(274,1153022120793710737),(275,3547423),(276,12282224788),(277,1153054011127603376),(278,32040223973969267557703684),(279,1139543212245262498),(280,609137834401373061459521863817),(285,945879886450947027661186392086),(291,11437445230550093045801),(295,1044931881580167208),(296,37480611392548597035008028),(298,16175079646),(300,14295474326),(301,1720444885033271343),(303,38387195256937462955900969),(304,2039920),(305,14093884498193834369086),(306,102266259734690),(308,911231467481445198121057140781),(310,1135039063399211180),(311,37480611401557445557133340),(326,13577312602188096593959),(329,13208337187768711503919),(331,1117016417478811854),(332,1711436583985127484),(335,1008927826794635420),(343,8322211925),(345,61151911480016112704235382378603331625),(349,130305886830728),(350,1026942225035608200),(352,61146779990770191806619566153929130000),(354,57732664949665607428669572),(357,67101913865684573723173006),(358,1153054011328929965),(363,8523053362375193296982),(365,11363464597822077575188),(366,69288118900976797830869102244915388422),(374,7748474768760792842387),(378,8855477608954727776388),(387,633902378396380561943999946914),(391,136353871487108),(392,1153061708313116862),(400,1153025969889755293),(403,42207857199140498512874244329132130440),(404,104465886920854),(409,1130507972356915350),(413,114362363207689),(416,2576138397908276546015288344617001),(417,1148557009576452269),(419,1153060608063275196),(420,136353669718103),(423,633902378359595187678180262094),(424,136354810568791),(426,93091014622876103441031209),(429,9150575969586484781190),(432,14020088508101261893661),(434,1044958823239434373),(436,131402243891334),(440,76473561187221734788710557),(447,3481969),(450,13134545706772720951337),(451,9298010295745312423989),(456,16644743268),(467,3383655),(470,1148522920622260386),(471,9408839379524156366998),(472,136351723978884),(474,77078245453459833969107103),(476,1144019320927789214),(480,487304788603388880635069062198890726785062),(487,132506252443793),(488,37783101291044110716018729),(490,70126184071364370066620549),(491,1153060607592603709),(501,141303889141884),(507,1031444175731146949),(509,4685968444562810036279),(512,140198672515126),(515,1468229559052197894),(522,8892375605649576943782),(523,9445867996554674692252),(525,594281042255989469686505963633),(526,1035945575865442438),(527,140202833797325),(529,132506252263560),(531,2292184664666005165695113661587476),(532,17114259603),(533,255046175978743030759926603796),(538,15053020595190753755202),(541,14430101663),(542,1040455223410442399),(543,1099010815599329485),(545,257522055762161382530610438152),(547,1035932929870848134),(548,14429618311),(551,37783433336941040001228877),(552,172884213875445638383925584918761343156265),(555,9003056068993060839629),(564,72544293960510362747117716),(567,8560320682279919001733),(568,140202833797327),(570,2150170653798176453410861072367660),(577,9076843046387410567303),(587,1720444885033402430),(589,277330608654923736974124138512),(596,1085495067304034440),(597,140754602959063),(610,1144046262788169905),(616,1148550408882847919),(627,120960574849172),(630,1130537661654278292),(648,8892362087702593601669),(649,129661795582611912733114394),(652,140203907219615),(654,628947897159989211547749826710),(670,77380661434359820211380431),(679,1148544913472413903),(683,1139542661952815261),(686,139104395477151),(691,14093884496543895789647),(692,106389051208812818512216095),(700,131951194349700),(712,140203907473567),(713,107599010140683813456879657),(714,1144037465621446814),(716,1071984270166769830),(719,93090424327065744735379485),(722,139104395706530),(723,139104395952301),(726,172884213875458018691234231915361341915180),(736,578543496978539943169106604862463350702111),(739,123709957972125),(740,20771378191899166632398626289141383188),(744,107599010140684363212816420),(746,106389641527148872808505361),(747,117659959279749),(748,127008023158919),(751,1062977070777794724),(754,131401304367238),(759,1108005919286091926),(761,134705074331846),(762,9408979014206107541666),(764,14899929223),(767,2109620692288900960890302295777300),(769,14429708424),(771,2535581005433223253629664319840276),(779,140200014921878),(791,9076622338665963864214),(798,16107888823),(804,140204712779959),(806,2150098843603716459575852614696964),(816,37480722248663321169739820),(820,1148557009375371469),(822,1085491219617390725),(824,9408979022453518598306),(825,1153060607593390253),(826,9445813959957289730238),(837,33854018585804027250196524),(840,172884213875450590446830789251276210470932),(841,5192923329041194570895913798467746),(842,1148557009375387855),(847,9372026984762030350542),(848,77078356178959722744570018),(850,76775681921134051743604901),(852,132506252386461),(860,255046176605932330365764313108),(861,8191336271656999207062),(866,9408924972660920082594),(870,1153054011261837488),(878,9445818463007429746864),(894,131956496613585),(901,77380661402831324217827543),(904,1135011021691519029),(906,14130777986341253455932),(916,111225787599531549271654441),(918,140203907621023),(922,2271904730338006202848682145497134),(923,1761415),(926,1080950232299241618),(927,8560329699923728597126),(929,954848892909838389),(942,309521886043722871594081992733),(946,139104395993245),(950,1153060608667254972),(958,520010609877152226476819235011253307211807),(962,8458292204962251379404155581276201),(971,631425893670518139329705582754),(980,1139547059931316254),(986,13134969046239419998249),(995,124824616379946375282081811),(996,1823994134176776196),(998,5172618633494152180603390147264674),(1001,1153054010859249871),(1002,3514653),(1003,3547445),(1007,9076847541189870796937),(1014,115757857240823535854067743),(1016,1153045213625295005),(1017,116009349562505),(1018,1153054010859167901),(1019,3547421),(1020,3383583),(1021,14295687315),(1023,1153060609405583580),(1024,3514655),(1027,1117016417612955807),(1035,122408425186410819356295234),(1036,1720444882952609823),(1037,126035018123768025208995866),(1038,314474553079809160784370073648),(1039,1842030525603495980),(1042,127008023134391),(1045,3514711),(1049,7932996257091933094033),(1055,3350841),(1057,76171477301769266433286320),(1063,633899355712752527607472578717),(1064,76775681912126304075489333),(1065,8191322731717904744593),(1067,9408924967162288111778),(1071,140202431144086),(1073,139102651064525),(1075,118209782268051),(1080,3514709),(1081,1085498367919530129),(1082,9445881522747256512685),(1084,9408924972660920287408),(1085,2535516627715255774469068064808989),(1086,134155184283795),(1087,1153057859149947037),(1090,9408956500057335234684),(1092,140202162569375),(1096,3514721),(1102,3481957),(1107,3449191),(1112,111225344864159682825822285),(1113,3449175),(1114,1153054010859233485),(1118,14295474312),(1119,140752589594829),(1120,132506252386509),(1123,1148541614937563349),(1124,131951194325124),(1132,108203030288100962368938063),(1147,711654512695975969),(1150,136354073264332),(1161,20771662155537440301522491463220625428),(1167,172880724449120213336790605715457687453704),(1178,14093884498193834369118),(1179,309521885453296455196713787433),(1183,131954751283336),(1186,1966243),(1188,1108009218089869462),(1195,1148557008704086178),(1200,9408979022454189777058),(1205,135252212474006),(1206,66498779216027807061704836),(1207,140754200207543),(1208,136351724003460),(1211,127005875388551),(1219,9113547359708362563741),(1220,37783101282014371540017193),(1223,8191210155471250104462),(1226,13208440776058035019846),(1229,314470925933343350887830331423),(1230,959380530956247174),(1233,14130485214428430483478),(1240,13577312605488242360365),(1245,860288146155643045),(1248,1085495067840979080),(1251,896314743211597958),(1253,3984960646211910934569),(1255,140202833830071),(1257,77078245480485829578571931),(1258,1139543212245352610),(1259,10067542151),(1260,1139547059999383758),(1267,9335151512112028041378),(1273,140754468339879),(1276,14429905031),(1278,122060220645559),(1279,9408663734191759048854),(1282,77078356133923176916361426),(1286,386578382959305066761281567924922548912145),(1289,77078097879504492896207005),(1290,1148550411634614491),(1322,114361021636750),(1328,117108055801989),(1334,16175079643),(1338,1139543212245614780),(1349,1720444885033271358),(1350,14093884498192558907423),(1352,140200551743650),(1353,1720444882952806462),(1354,16980386007),(1355,140202833838288),(1356,3416421),(1359,3383639),(1360,3383607),(1361,14093884498192760234015),(1364,1148554259388358860),(1366,945894393560867997995703713862),(1367,1080982120351064196),(1370,93694961032856553415680031),(1371,1139548711078764750),(1372,1148539965200285846),(1373,140202162692255),(1375,3383679),(1377,38388006882168002063015965),(1378,38388006873161902319960095),(1380,123709488226454),(1382,14295302277),(1386,1085494518219407493),(1388,14020097521898996146268),(1389,314470321470415540720478142508),(1391,1153054008375787679),(1392,105014904504479),(1393,13208364209916567396422),(1394,1148557009576755388),(1396,633902378470284662617623142590),(1397,1866130252360779871084523250941964),(1398,1153045214363574429),(1400,72845897996400045136781460),(1401,1148505326489878670),(1402,127008962699430),(1403,1860053722890649650),(1404,140202833854684),(1406,11437661403332273954866),(1407,17248010364),(1408,886432171444096440866301599782),(1411,77380661434362020106969276),(1412,3416405),(1416,15827743316089871400992),(1420,127008023134358),(1422,3449173),(1425,9445881522747994783951),(1434,140753663434972),(1442,136905573720233),(1444,9445872508951536042172),(1445,16980549716),(1446,1135030266232430748),(1447,77380624486820780614983845),(1450,262470492037476332793191841836),(1452,1040432130780577942),(1454,732891939054749636707565772838),(1458,968383332164452484),(1460,140754602557599),(1461,7748722306208515335563014614532116),(1463,633902378470248625024578281678),(1464,1148522370866495638),(1469,127557107761288),(1471,3416373),(1472,136349240836228),(1473,1153060607593439420),(1477,963870386419851397),(1480,125909182636167),(1481,11400641839687277518884),(1483,124826276857168573564903465),(1485,7010478902823754031246),(1487,1819512527466643500),(1488,17114800372),(1489,86321730314376),(1494,1153024870982107281),(1495,9335011871382293397652),(1496,1906700024235119248655621244010518),(1498,703187724824897537175839735820),(1501,138003139313814),(1504,140754468339869),(1505,3121461),(1506,3121509),(1508,14020097521897922011165),(1510,117111746961556),(1511,10067542161),(1514,255046175978743031858834210824),(1515,1228945),(1516,7748766888976957276835357435682910),(1517,38388006895683748747452445),(1518,9445881522749001547998),(1522,10537205893),(1523,1116972981131706408),(1540,1148555360443572383),(1542,1139531116677685405),(1545,3991983132392807325053001755931206494487461892),(1546,314474552489270129104798400543),(1547,1153054008040243357),(1548,633901773527669423098173825172),(1550,9445881522749001294014),(1551,1148555905367113890),(1552,1153018272503029917),(1555,140750106255527),(1556,631425591254555267487008948396),(1557,1148554260529291423),(1559,3547447),(1561,14093884491596093440062),(1567,127008694296791),(1569,123314603042287727034376258),(1570,990895282651799685),(1571,37783101282012172315336733),(1572,1720444882952634419),(1577,9445881522749001547966),(1578,93695551301644764466978838),(1581,981902929958592674),(1583,38388006873161902185701407),(1584,2150128559605231334346751075393563),(1587,3166850113202627131669033295454382120826470417),(1589,15385147554160190070813),(1591,129359674799147903906914324),(1592,633901773896676373164203802812),(1593,1286277),(1594,139102651064477),(1596,1114135),(1597,14020088513050473963612),(1602,10537320581),(1603,7932901679850289528979),(1609,77380144857966263838302384),(1610,1013430876867526815),(1614,1117018059497611305),(1617,9445818464106941358256),(1619,136349979156614),(1620,92362802389045),(1628,14093884496544566927454),(1634,1116971880008785961),(1635,140204712845471),(1640,93091900048575593386975273),(1644,1607853794636169276),(1646,108202698242201285109932073),(1651,14093884489946423025695),(1652,13221675141),(1654,103915527094429),(1655,38387564200851427920691238),(1658,9445872513900143747292),(1659,1228933),(1662,140202162667727),(1666,139104395649186),(1667,1117015317564457119),(1669,14093884498192089145375),(1674,93091014604860055328464916),(1675,140202162692303),(1679,1153060609606721693),(1683,1148557009710989502),(1684,13171245515396144726036),(1685,1148550408748531871),(1689,132503634845858),(1691,1085481869137510536),(1694,140200014921894),(1697,9445881516150320914622),(1698,9150625492690382504068),(1699,1368199),(1705,9445872513900143747260),(1708,139100905914530),(1710,1067474069576982676),(1713,1108003719927357575),(1718,115460348697398782632910958),(1722,1032479775865302696979031826468),(1723,1711436584052031547),(1724,1044952225498071173),(1725,1148557009576886460),(1726,9408979022454189424813),(1727,118211661512887),(1730,114362498449553),(1737,14765695109),(1738,127008023158934),(1740,1148550411634393254),(1742,59847953106111429574983815),(1745,118211594346631),(1746,9408956502805040504967),(1747,1139547059999326365),(1749,9408947495606255190178),(1754,1085494518219407496),(1755,136355616866513),(1759,127008023134343),(1760,2941239),(1763,111225787599528250737033264),(1768,2292179711696774801765023678332960),(1771,127008492937366),(1775,72544109475047531231707272),(1776,127557309087877),(1777,8560316187478465282246),(1780,923346788416626824),(1781,112713230590085),(1785,1720444885033402462),(1787,1139547060066246782),(1790,13208337187768711651407),(1792,140202431144134),(1793,9408947495606859612358),(1794,981886983952621719),(1796,14295416979),(1798,62871669684270893469147278),(1800,67102983763327300746215558),(1801,140752589668559),(1803,314474553079800153585719410768),(1804,77380587539282836839481501),(1805,14429905044),(1806,1148550411634221218),(1807,1116971880009179217),(1810,15975623494759893843988),(1811,1499271),(1812,1302663),(1815,118211795378312),(1822,118210252169382),(1824,14429520007),(1826,140200014823574),(1830,140204712829085),(1835,855787295776981137),(1836,93997782959226897801060393),(1837,12282224776),(1841,140753663434974),(1844,1098999269653364869),(1848,15385134050509878386741),(1850,11363464596172743024660),(1854,1108018014988288207),(1858,1071984270166999255),(1860,1044928033289470087),(1868,9003002016997143994516),(1870,1139527814586032285),(1876,1108003719927685270),(1879,302086991293749620346058063892),(1884,1153061706366836926),(1891,77380144848943670346965168),(1893,61149619874779626261293144548225712176),(1895,1040435979809603750),(1897,9445881521099398504638),(1899,122060220711071),(1901,1139543212715376797),(1903,108202919607636518030991401),(1907,131957436235919),(1922,1130538761300140182),(1923,124826276857168574034927678),(1927,139104865665236),(1932,1153061704151875741),(1937,13134568225872583925796),(1941,14295416965),(1942,105015642783906),(1945,14093884496544566591535),(1947,1085491217536663709),(1956,132506520756388),(1958,136350113390724),(1959,1148554259522642124),(1961,9408956494009484419229),(1965,8265145769249046364316),(1970,1044962118283944007),(1971,5172633493308612027649046307135638),(1976,1035927981732978822),(1977,70126183859670450447646854),(1988,16644194441),(1989,1116992773749923863),(1994,1148557009576755357),(2000,1080995317645164711),(2001,132506654990502),(2005,1116978476005171285),(2009,124826276857169123925016614),(2015,2109625644956379683443027552411689),(2016,9335151509363181977757),(2018,314467903544966805623409025044),(2020,124824800887933254664364063),(2022,9445872513899338244253),(2024,633901773896676373164203933905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24f41af809b0295 0x80418c811704b2 0x1bc01382d91952 0x2e8405d801914d2) (w 0x20b441c80470e06 0xfc023401f8002 0xd7c298875e8047 0x2147448f728063)) (q (w 0x5a405d83130c72 0x11c3818ba10032 0x2d144f7403d8092 0x1c0c5d0803d0093) (w 0x24f2036c019008e 0x25bc02680710062 0x1944036801f13de 0x9c471802314ba))) (q (q (w 0x11c3818ba100de 0x7e13086a70032 0x42c9803f14b9 0x64534802700de) (w 0x11c3818ba10176 0x7e00f889d04c2 0x640244023807a 0x7c02387031742)) (q (w 0x199c36540198046 0x20bc55080d2803f 0x92c0004023904e 0x13bc08882d6807b) (w 0x218c01d8c5a808f 0x28ea01dc411098e 0x24e4653850f0e6e 0x15ac00c839517b6)))) (q (q (q (w 0x1cdc6534049804e 0x74c19b404d8032 0xbec26e883f045a 0x3124549843505ee) (w 0x5e41cb808902b2 0x2afc58e8c67176a 0x125424887d70fee 0x81c47388db11c2)) (q (w 0x13449c8bc906be 0x4dc5eb8915036a 0x1244f5850f1476 0x6453780ab0a56) (w 0x12601380e50ad6 0x1b64ec8ab70ed5 0x1be32b852f1c2d 0x322038c745160d))) (q (q (w 0x361203bc5870b16 0x18dc0004097896a 0x27e25886fc8137 0x236205dc1c913a9) (w 0x1c7438540bd8c1a 0x38638d853c81a7 0x153a07bc33506a9 0xea426840ff8b16)) (q (w 0x41e1d481a48207 0x1ae2085c7450d41 0x25ac317410d866a 0x4964a282f48237) (w 0x3efa094c3f50a21 0x190439a4145866a 0x5de19a85fe82d3 0x7620bdc2a90589))))) (q (q (q (q (w 0x21ec15740f181e2 0x76307801c832f 0xd020cccaaf0835 0x1c2406c41a3866a) (w 0x16055800481b3 0x7ea09cc1390f09 0x10044ff41a5866a 0xb2400041a98626)) (q (w 0x71e0ef80008387 0x20e4c2c30001 0xb4400041cd859e 0x7563158000839f) (w 0x20ecc6310001 0x189400041db8c3e 0x1fe03f800083bb 0x2042c0850001))) (q (q (w 0x82c000407b80f6 0x78e109800083bf 0x20f4c2110001 0x79c00041e183c2) (w 0x7ae107800083cf 0x20f8c2490001 0x88c10d4001849a 0x7ee111821e83e7)) (q (w 0xb520f7c22303dd 0x88c31d420b8446 0x8461938594841f 0x213a0fec61103f9) (w 0xa0c0f7421395c2 0x210ac5e10bb6 0x2142174217839e 0x380a10fc09b0437)))) (q (q (q (w 0xe940b542238e36 0x1e940e78f1882d7 0x160218004845b 0x3cb2021c0191701) (w 0x8ce01e8ecf038e 0x10a11ac6c304d9 0x22ac556423783d6 0x264c35d423991e6)) (q (w 0x15a211fc441086e 0x1c0dc4241891e 0x21404d84308373 0x9160f48d3c8487) (w 0x1460658051018d 0x11ac140803503dd 0x1ec56642498bc6 0x936020814e8497))) (q (q (w 0x10a129c0430266 0x9760c1814f0266 0x15612e80550085 0x94e12587fb04a5) (w 0x33dc4fc80f50085 0x7c2130c1371c36 0x194409c426d838e 0x9c60208e408273)) (q (w 0x5060f581410651 0x10a13ac0f90085 0x1a7c23e81851bc2 0x1c840ce86190b7e) (w 0x33a40b14185881e 0x1504087427788f6 0xa668b80291c02 0x542087c3530311)))))) (q (q (q (q (q (w 0x7ea140c105010a 0xbac4338b710766 0x21403980430222 0xa2609b814d00fa) (w 0x155c1508e191831 0xdf46298c1d0792 0x27604e816c853b 0x33720b0c16105d9)) (q (w 0x2a841d3831909f2 0xb6407b88270402 0xcaa0b6c60f0b7a 0x23c41242a183f6) (w 0x104c0f18598811f 0xade03d8a608553 0x4ce09981eb1c89 0x7ca15ccd630441))) (q (q (w 0x2140a7429b8536 0x157c0fc8b008587 0xe9c55f8bd91ada 0x121c64942c58cfa) (w 0xb3e072810c8593 0x8ca168c6a503dd 0x7240fb826505d2 0x7a4000803d0386)) (q (w 0x18a4254423383ba 0x4440c242d587da 0xb5e566825c830b 0x7ea16fc8090479) (w 0x4ec433832d0546 0x3ecc16f413b85d6 0x48c45d42a38c22 0x93c7b8803c8247)))) (q (q (q (w 0xcbc4dd800085bf 0x77c13242e18652 0x27fc1d682e90652 0x7a40ed800085c7) (w 0xb9e0e5803c85cb 0xad4394829516b9 0x70c03d826c852b 0x1bec17587cd0086)) (q (w 0x4cc0f486e70df2 0xd5c16d426d848a 0x1be40ee8600856b 0x9b412281e90d3a) (w 0xa4c23a42458e36 0x2b6c3bd8ae31be6 0x172a136c7390b7a 0x197466c865d03ae))) (q (q (w 0x11e4763429386ba 0xbb60e78bc085b7 0x37a177c71d0005 0x1f5c07b40df8e3a) (w 0xbce0e581f085e3 0x41c3c5868f03f5 0x38f409b86170dea 0x40a083c71d074a)) (q (w 0xdec1e641038e22 0x198c34980ba85eb 0x10a17fc22f0c2a 0x360068013002e) (w 0x4e069841f0191 0x1d3434e81c304c9 0x5e3c683110792 0x32009c4710025))))) (q (q (q (q (w 0x73c43c8ca30946 0x76e3478a1503b6 0x5400580110085 0x461af859e8017) (w 0x16d425185390019 0xa8200ac5b7116a 0x34cc003819305d2 0x1fec1e58055039e)) (q (w 0x2bb43fa800c8327 0x14e404f42a18fa6 0x32180c5b70b6a 0x22fc18085810aee) (w 0x10403d80428603 0x9f4141824e8083 0xb840e382368507 0x4b609685e4838f))) (q (q (w 0x71e17181c7049d 0x97211bc09f1929 0xb86042825d98e6 0xf601e806305bd) (w 0x17d40698fcd0019 0xb8e4a2879b0e8a 0x1c1c06980710019 0x34e4a2879b0bea)) (q (w 0x4cc31e83d50085 0xc0e0ec80850852 0xc161e581c90641 0x4cc03a84170839) (w 0x284c3d380850026 0x273c04f89450e3e 0x199c118824e8027 0x161c266885703c2)))) (q (q (q (w 0x73c079822b001a 0x1d638e87a50136 0x2142148137038d 0x30421141338e3e) (w 0x11a060c09b010a 0x774042821b07ea 0x11e57a81e3081e 0x380407f8b7b0191)) (q (w 0x32620781dd010a 0x1c42c385570ab1 0x255c383810b0ce2 0x3863cd80e10016) (w 0x71e3d381db0191 0x9120edc00b0d89 0xc1c00b41e18016 0x16141d58c0916d2))) (q (q (w 0x45200bc7a70e36 0x4560c181510bae 0x10dc204847d1bc5 0x42c5b78bdd041e) (w 0x42e3cd871d0016 0x1c740988f051ecd 0x7ea107c58f0756 0x155c3b741fb854a)) (q (w 0x9163d384aa8463 0x34a152c2010781 0x1a740f940d381c2 0x2bd430c85bf0906) (w 0x38638e83ed033a 0x7ea0ceccf700a9 0x6b41da833300b6 0xb64668405b825e))))))) (q (q (q (q (q (q (w 0x7ce1ab8d76835b 0xe940838d7f1b45 0xec28241078f4a 0x131c38e886300ee) (w 0x38bc5b2403b928a 0x4dc0428f2b0a16 0x7dc0f84077898e 0xc1e566804283f7)) (q (w 0x1ec0ec81e7049d 0xc2e08480428613 0x8b2183ce2f060d 0x2144e0422d8016) (w 0x1ec4176430d8136 0xc6e005855c85db 0xbe218fc00b1a09 0x13a137c2f704de))) (q (q (w 0x1b943b7404f851a 0x2a60548ca6851b 0x1bc434c84570019 0x2aa217cc6cf0d8e) (w 0x2c38e87970cd2 0x299430683908643 0x3e46df80428647 0x2f3447e4325898e)) (q (w 0x369467e802906b6 0xe12193c00b098e 0x2282195c1d31a52 0x23b45ec42f185e2) (w 0x12bc006432f914a 0x60c0214331894a 0xcce0428c730e6e 0x13344a486e902bd)))) (q (q (q (w 0x33d433182f882bf 0x169c570837085f3 0xf5c00e43378016 0x3e843c543399396) (w 0xcf65b883290dea 0x33d40ea874705f1 0x2c3d889e7039e 0x80c134804e85f3)) (q (w 0x19f42de8fb30472 0x13e3068abf0ad6 0x8cc433807b17cd 0xcda101c00b03d2) (w 0x2c2d3837d0426 0x70455488568427 0x85a11cc00b0b4e 0x1a202bc1eb00ae))) (q (q (w 0x262452c406981b6 0x7ae34285ac81b7 0x13a4734827104e9 0x85e5148b4b098e) (w 0x85c29683331271 0xcce5408a4b0a4a 0xe4219bc56b1335 0x27ac0b982d90856)) (q (w 0xf840218a6513f2 0x139407280f9064a 0x2d2c26384e91cd2 0xcfe54085251452) (w 0x2eec10a84210491 0xfb4337876f0de2 0x1494015843b11fa 0x3034098870706fa))))) (q (q (q (q (w 0xcfc29689391502 0x2992124ca4b0666 0x9844f58337030a 0x3e54541824912b6) (w 0x2a0453d85250e0e 0xccc19f852d1272 0x145ea42499496 0x315407484db0caa)) (q (w 0x5144e58e5901e2 0x27ac0b982d9021a 0x29bc27785bd04c2 0x160e9852d1272) (w 0x1fcc15d8bbb0519 0x341c088840f1632 0x1494098802b024a 0x2c296893906fa))) (q (q (w 0x3f043a48e048057 0x624234873d0ede 0x3c6088837d009a 0x306401b879b0421) (w 0x329c622807d031a 0x17cc2858dbf061e 0xac20780f10dca 0x32740028a650e42)) (q (w 0x24e41be824914b2 0x29ec199833f0a5a 0x165408a4b0a4a 0x14941768fab042d) (w 0xfdc1878ea88057 0x14b45148e6909ca 0x1ffc37987471272 0x29d43318cf506fa)))) (q (q (q (w 0xde3d885250e0e 0x16f4307817713d5 0x10c1f08a6513f2 0x139407280f9064a) (w 0x2d2c26384e91cd2 0x23f2078c5251452 0x5de75485090a3e 0x2ec462281b51229)) (q (w 0x54c0bb8117061e 0x2e0c6df8ca70312 0xb644e58a650e42 0x27ac0b983950ad6) (w 0x305c3278a8312b6 0x70476d82390426 0x3c4296893906fa 0x1ec4015803714b2))) (q (q (w 0x292c2928a81000a 0x4ac02040058016 0xbc2015c1510296 0xde4e583850eaa) (w 0x29946c9830f1b29 0xf8452c802b006e 0x13a427389eb0e1a 0x24e4263810504c2)) (q (w 0x1429585311452 0x9d2002c5251496 0x93201bc2710496 0x24e40808ca7061e) (w 0xac01b8a290a6e 0xae0028a951502 0x2a0429b802d1451 0xa8201bc005152a)))))) (q (q (q (q (q (w 0xb400240f18f76 0x145c88a5882ef 0x84601b8939194e 0xf8443f85af02c5) (w 0x4343038a650bf2 0x2a040728ca70422 0xb640158095152a 0x3c453d826113d6)) (q (w 0x28a400280371272 0x57c11b421182ee 0x68c1ca895b0262 0x21fc3d38a830cfa) (w 0xac2928a650c22 0x3c453d826113d6 0x84e00280371272 0x52a10bc00b0879))) (q (q (w 0x135c15a42118422 0x23d40d6849703d6 0xc5c41a8c2f16fe 0x29bc0558211022e) (w 0x28a416c802b012a 0x2a545408a7b02ee 0x2a0c10b895b072a 0x27ac0788213048a)) (q (w 0x1401b893904c2 0x1b744ec40058032 0x73c17c81d50cc6 0x126a015c7090f62) (w 0x159c0ac8453141a 0x2afc1cb817902fa 0x236c1038bdb0fee 0x2f2439c856b11ce)))) (q (q (q (w 0x1504006403786be 0x154c00640ab8aa6 0x2c1938d170052 0x1a544ec8320801b) (w 0x5de2c58d428053 0x1bcc16d82c90a09 0x2d246a98da70dd2 0x2c1be8663045e)) (q (w 0x81e3418a0c83ab 0x8460e986510d21 0x57e564815f11f9 0x992109c00b1521) (w 0x2c57042378016 0x9260058c208473 0x33b2132c00b183d 0x2c56f42758016))) (q (q (w 0xa860058d58851b 0x36aa15ac00b1759 0x2c69942c98016 0xbb60058e1c85b7) (w 0x395a178c00b182d 0x2c79642f98016 0xc9600589608643 0x19c2193c00b12ad)) (q (w 0x2c00143338016 0xcfe0058e9c8007 0x2d621a0c00b1d31 0x2c4b6434b8016) (w 0xd560058f36869b 0x8921acc00b1e31 0x2c0c542258016 0xd6e00587f28317))))) (q (q (q (q (w 0x2672117c00b045d 0x2c41943638016 0x576005815c86cf 0xb2a1b5c00b15e1) (w 0x2c2d242cb8016 0xdbe005885286db 0x5aa1b8c00b16c9 0x2c099416b8016)) (q (w 0x1d600580748267 0xc1206fc00b01bd 0x2c0c943058016 0xa76005829c8327) (w 0xbba119c00b0465 0x2c17f42ef8016 0x5e005801685ff 0x842005c00b00ed))) (q (q (w 0x21ca03bca59193a 0xa1c02880c706d2 0xf2c1d18321050a 0x1463dd84b7056a) (w 0x16f456d80211825 0x12a010c3850c1e 0x47c021404b8366 0x2d2c26382711c5e)) (q (w 0x1782063c0851452 0x142c0a681d1138e 0x1c9409b832d07c2 0x27ac6bf814109ba) (w 0x32e467383890da6 0x11c532867d1866 0x15ac06381d90e0e 0x2c24042860312b6)))) (q (q (q (w 0x11e4458abf111a 0x2afc33e8ce7009d 0xf841ca8b6a809f 0x774101821b13d6) (w 0x29640278a65081e 0x2a6455f837f008e 0x222c44788911612 0x29bc00285ab111a)) (q (w 0x180c4ad856b018e 0xcc1874047810a 0x7345eb80cb02a2 0x2142468499122a) (w 0x33f41bd8b828067 0x349c1a78213053e 0xbca027c7450e3a 0x314c17d81c9054e))) (q (q (w 0x1db410983530542 0xaec21684590ce6 0x214187850307de 0xb641618aa90e3a) (w 0x22543eb80c701de 0x4dc1d2833c8197 0x32c2d541418e3a 0x157c2c5814113d6)) (q (w 0x2a0c57f80c9009e 0x134c0778033008e 0x180c4ad81b3018e 0x29ec49c8005010a) (w 0x22e2023c7511496 0x97c35989eb058a 0x19f45eb8915057e 0x2c645328bd71c3e)))))))) (q (q (q (q (q (q (q (w 0x296464e8a83061e 0x131c01f803b023e 0xee53d8a291696 0x157c4ad83fd1dad) (w 0x27ac2d583371dbe 0x230c1d382c51122 0x6dc15f86b31172 0x18440028bd7122a)) (q (w 0xcdc4ad404f8cfa 0x32e09b813113d6 0x13e065804f1271 0x12640e8cbd71229) (w 0xbda027c0cb009e 0x296406983530046 0x5cc16c8201021a 0x162c0d9814113d6))) (q (q (w 0x2bfc663810b12b6 0x14532804f1506 0x3bc269875114f6 0x24e452580470076) (w 0x15ac76b895a8047 0x33dc021404f8abe 0x3452085c1311c52 0x14720a0c2d9066a)) (q (w 0x4dc0cc8dd704ee 0x666088840f0e42 0x209c4168abf0b81 0x6644f583950282) (w 0x74c027810b12b6 0x1dcc0c28a59193a 0xec0778a7b141e 0x103c49c8a4b008e)))) (q (q (q (w 0x221201dc0230222 0x33c0b1845b08b2 0x3fc1938e0111fa 0x103c01d8a8315fe) (w 0xc1a011c7510046 0x2ae201dc08504e2 0x79c1878043099e 0x76404285f905be)) (q (w 0x2254712803c8087 0x157c55485ab16f6 0x7644f582d90086 0xcc04280050606) (w 0xa44630403d94f6 0x5e46e386ab0482 0xf8c3fb837f1122 0x75c47388e311ca))) (q (q (w 0x18340fa80310b92 0x3bc01e8a590ca2 0x12c541803b1452 0xcc301895b0366) (w 0x283c5378005010a 0xee5328a7b06be 0xff44fe8edf13d5 0x98c2af804f0712)) (q (w 0x236c1d38abf126a 0xf63088bc90cfa 0x7d40b980e50511 0x10e1af81d3188e) (w 0x1d7c14c86570549 0x239c1b081f30eb6 0x167c63587d7114a 0xd7c50789eb02e6))))) (q (q (q (q (w 0x28a431e80478c22 0x2a0c0218a59007e 0x14532803b007a 0x256a01dca7b1272) (w 0xcc0858a830096 0xce0888a7b0192 0x311c0b9810b0331 0x44453d818514b2)) (q (w 0x5cc07080da807b 0x3fc70088fd011e 0xec2078033007a 0x24e40118a8106be) (w 0x8fa011ca4b14f6 0x7340f840338b16 0xc7450681f9122a 0x54408b80ef0072))) (q (q (w 0x92c03d8cf71452 0x3ccc2af8573024a 0x29bc16c8395151a 0x30bc10b895b141e) (w 0x236c55f88e70fee 0x71c54187390eb6 0x2a041af800514f6 0xe544ad403b952a)) (q (w 0x21455f860304c6 0x14068804711b6 0x25401d403d93d6 0x27ac01e801114ca) (w 0x344473863d0fae 0x2a5454082451506 0x8c0168a2914f6 0xe40bd40239272)))) (q (q (q (w 0xf340a381f10542 0x73c03f89f306da 0xa8401a80c28073 0xdb41e6830f03e2) (w 0x73c03f803913e6 0x22c044864c806b 0xee4ec85a68073 0x1d0c5cf828b0441)) (q (w 0x4640ab814d0f92 0x29c0bc8117023a 0x23404487f90faa 0x2bac413882f0116) (w 0x111a01ec2d905f6 0x2ec1e281f7000e 0x3bc48a803d06a6 0x31c01a82f509a6))) (q (q (w 0xe545ed8a810f62 0x29bc507800513d6 0x73c12781cb0002 0x24e40d980230136) (w 0x180c4ad8a830ad6 0xfac5a74035810a 0x534514811b0092 0x4dc392800b03be)) (q (w 0x41278a83006a 0x256c011809b039e 0x35f2005c0850c06 0x309c10982b90dca) (w 0x1e9438e82ef078a 0x1c6d281e4806b 0x4cc01a81030442 0x214000800b00ea)))))) (q (q (q (q (q (w 0x1e011809b039e 0x27641ca843b12b5 0x29640228339048e 0x5cc4f58939007e) (w 0x45c0d7895a8017 0x3d6c1238c55072a 0x209c67a8aa10a36 0xab4155859f0e8e)) (q (w 0x6ec11583531b6e 0x198c05d86cf0d8e 0x3f1452c8629045e 0x1ec40058a2901de) (w 0x299454180231272 0x292c003817313d6 0xfc2cf8a288017 0x744738a590fae))) (q (q (w 0x2c540835f1792 0x299449c89eb02e6 0x2e5418a4b000e 0x27e4795813b1701) (w 0x8201ac725026e 0x9cc0ac815702aa 0x1f54791817902fa 0x20bc1f183a7113a)) (q (w 0xbf41958827105a 0x8a010c1d301de 0x24201ec00b063e 0x256c09f810b01ae) (w 0x3bc01e8a81006e 0x24540db80351452 0x2a0c005813717ae 0x24e45378a0f000a)))) (q (q (q (w 0x1c53280230d4e 0x2294012400b9496 0x91c0ff82dd0716 0x183c1af865b0cba) (w 0x256c54089cb008a 0xfc55d802914b2 0xb64011893909a6 0xd617780ba8053)) (q (w 0x3d2416a802f03dd 0x5dc42f88fd059a 0x91c62a8389022e 0x2a0400888271542) (w 0x43452c8629006a 0x5cc0148a2901de 0x2c08387a513d6 0x292c0118939000e))) (q (q (w 0x1f4168400794ca 0x2e31482d51e92 0x93c00081e30e7d 0xa630e81cf010a) (w 0x2c646db835b1b69 0x44439081310bde 0x1c2408f8b80805f 0xd608885d9098e)) (q (w 0x7e408b84150a39 0x209c5508315062e 0xbfc0778a590282 0x2a043d880351452) (w 0x5cc16c839517b6 0x1c8430e893913d6 0x2a0c027802f12b6 0x1c0148a4b081e))))) (q (q (q (q (w 0x1bdc73e40298046 0x1c8409b88250a3a 0xbc0148035881e 0x712014c023000e) (w 0x366470086f71b6e 0x103c01480378446 0x1e01180070c3a 0x27ac0d8813703a1)) (q (w 0xd7c52c810d0042 0x3045408851012a 0x2a543e9895b11fa 0x140298a6d0f76) (w 0x3bc0118a6f141e 0x24e4003802d1452 0x12c40de8a8314ca 0x2e02010c0070046))) (q (q (w 0x8408880a515aa 0x1e01180070962 0x70c13a8239078d 0x102010c2490392) (w 0x8e0a7814b01ea 0x4ac187804117c9 0x512014c0070046 0xb8c14e8a590712)) (q (w 0x1dcc5328a8115fe 0xb22016c0070e3a 0x2407e403d813a 0x13c0c383708083) (w 0x2640c540438abe 0x123424c89150102 0x13641c28660808f 0x9bc02389b10d56)))) (q (q (q (w 0x2e5c41388971172 0x369c47e844b0086 0x5bc5378a81181a 0x32c642817305b2) (w 0x18440d18393071a 0xcdc4ad843b0cfa 0x1c13089eb0052 0x207403788168087)) (q (w 0x184433e82bf0932 0x2f3c0548d06808f 0x2e7c023891506de 0x28a40218739126e) (w 0x256c1c683930082 0x32c0b983370346 0x27ac16c80290c22 0x29bc507800504c2))) (q (q (w 0x29ec541867d000e 0xb3c01640419496 0x31d41718a2914b2 0x299430880071502) (w 0x134003402d94f6 0x20442af8b108087 0x19c267823d1572 0x126402181490e7a)) (q (w 0x184400281b5057e 0x83c4ad817314f6 0x1c13089eb0402 0x299452580410052) (w 0x2041b38de8808f 0x23f41f68047122a 0x104003803310be 0x31cc187404794ca))))))) (q (q (q (q (q (q (w 0x29ec1e88a59008e 0x1c13089eb005a 0xb653280410052 0xa3c135838d04a1) (w 0x97c3078145003a 0x1ec451481d514b2 0x5bc5378a8118ea 0x1c130817313d6)) (q (w 0x2c52c401d8052 0x28a41b88fc5027a 0x3214072810501ea 0x7460a895b0262) (w 0x2a0c5258173005a 0x9844f5820105b2 0x2e0038a650052 0x29640e9860f123d))) (q (q (w 0x1b9c37c8d07087e 0x19c0ad8c871c22 0x2f3c22481491702 0x4c421d8c850016) (w 0x2a0c00e8c1512b6 0xb640b9802d1496 0x1c13089eb0402 0x8da005ca650052)) (q (w 0xb6c65182cd0d2e 0x2e0426781610fbe 0x23f402184490292 0x1c74019885f190a) (w 0xb4003800b0f4a 0x4a42c3803c803b 0x329c03e8e5914b2 0x4ac09a830f18aa)))) (q (q (q (w 0x37c514801d022e 0x5cc005871d001a 0x1c014826113d6 0x57a005c02d14ca) (w 0x36098857f0b8e 0x19f41ca86110345 0x3c454189eb14f6 0x2994014824504c2)) (q (w 0x1c005800d12b6 0x2a041be82308017 0xd6c07282bb00ee 0x23f454181850dca) (w 0x222458c8bbb0e7a 0x14098843b0bde 0x2c20781110e42 0x1c31e817314f6))) (q (q (w 0x23d43be400d8052 0xc5c41a8c2f1532 0x1cf40e98117003b 0x13c1ca8a59193a) (w 0x283c5418185009a 0x29ec005840f0222 0xb6401481731496 0x256c003863d13d6)) (q (w 0x36fc653400d801a 0x1e6c2ab8c191706 0xdf400680ff01a6 0xb6003800b18ea) (w 0x74c4898b930281 0xafc6f589148067 0x3ec2248b5d1702 0x35d4405803301ca))))) (q (q (q (q (w 0x28a40e986511312 0x3840048a59193a 0x3407f8e0111fa 0x27ac0b9802d1502) (w 0x1c53780050c7a 0x29ec005840f0222 0x1742006ca4b0052 0x327463d81d3178a)) (q (w 0x2a0c0c2873914b2 0x1454a82451502 0x58c1f0802914f6 0x2c0068c3f013e) (w 0xd1c35b8e84800b 0x378c6db85431db6 0x1ec41be81c105fe 0x3630e840f18ea))) (q (q (w 0x3e8c6178afd0a39 0x305455181f911ea 0xb61ca840f0e42 0xb64016800d1501) (w 0x2a0c01a89eb02e6 0x14017895b000e 0x1e0148a4b0016 0x3630e840f006d)) (q (w 0x30fc05283651701 0x1430e800d000e 0x640058111081e 0x3445e18010800b) (w 0x2e37084ec800f 0x7a404181cd0001 0xa52006c91503ba 0xa5a014c80b1176)))) (q (q (q (w 0x1034104402d8912 0x72415083c6805f 0xce3cd8b690756 0xd62af806b1bed) (w 0x1594541803312b5 0x4247a640378ac6 0x2eba01ec14f02a2 0x318449c810506fa)) (q (w 0x9a40cd80bd02a6 0x22e411388a71162 0x23d44778205112e 0x30cc33e8cef1e0e) (w 0x283c53283230b7a 0x13f2020c39514de 0x2a4c3bf81f91eca 0x2a8454f8abf063a))) (q (q (w 0x78c17382fa8087 0x5442eb8b8101ca 0x77402188270306 0xb641898a3b006e) (w 0x21401e895b072a 0x11e0028a811e1e 0x16a40da83fb0581 0xdfc4ca804109e2)) (q (w 0x23bc4788205114e 0x16f4619867d19de 0xe540238a650646 0xfc52c8a7b14de) (w 0xf44ad8a3b006e 0x145408f0f010a 0x3f44270842c806f 0xea4150404781b2)))))) (q (q (q (q (q (w 0x154415e8c711d72 0x2e04030804713b2 0x53c0c181510bae 0xfc51d82af1696) (w 0x2a043a28f0f007a 0xdc5418aff008f 0xde00280850626 0x214024c2d713d5)) (q (w 0x21401b8048809b 0xde0028a811e1e 0x126415f82a11d95 0xbc48a80af156e) (w 0x2e042098d9d00ca 0x364c1a08f4d01f2 0xbe01f8a590c26 0x12603c80ad0141))) (q (q (w 0x1754205848d122a 0x14944ec85510b56 0x13e19f8939005e 0x19c0408cc50885) (w 0x122029ca590c26 0x6dc20589150942 0xbc02789d90aa2 0xe544ad833f1272)) (q (w 0x1c6c574402f8ac6 0xbc5418aff0666 0x29941c481f900a6 0x224462a83170632) (w 0x20b44178aa106fe 0xb6419a80f7104e 0x29ec51d82af1696 0x2a04787803f14b2)))) (q (q (q (w 0x3c3a017c037000a 0x1ed4275403785ae 0xcbc07c84cb1532 0x1f403989711192) (w 0xabc5a58a65006e 0xfc52c86131476 0x14787803514f6 0x1be405b40359502)) (q (w 0x2e044bb84130432 0x364c1a6897101f2 0x130c40d40378e46 0x1cc3fd88c88093) (w 0x2a0478782d700fa 0xbc4f5804f800a 0x7dc5c582b6805f 0x2d3c0fb405385ea))) (q (q (w 0x93c02982e50372 0x1ec43b980850136 0x3c3c015831b039e 0xec0fb4053800a) (w 0x26c079824f0372 0x14c5418325010a 0x1478781cf0056 0xc7c4f5402b8f62)) (q (w 0x8ec18d895a8077 0x3dc4138aa1157e 0x3c3c01f8a59066a 0x28ec2b1803b000a) (w 0xc0b54053800a 0x1141c840038e3e 0xc4f5817318aa 0x3934192893914ca))))) (q (q (q (q (w 0x1ec401580531506 0xabc7878b4b005e 0xbe0028a3b1502 0x3b9c0e181ab070d) (w 0xc445b48021078e 0x31448a40218756 0x16ac2ea8087091a 0x23943fb8891176a)) (q (w 0x14c40d9803111ce 0x4140a1893900b2 0xb5c0a7818301ca 0x256c328856502a2) (w 0x28ec01f803d14b2 0x143c51d4031800a 0x1160188a29000a 0x29ec04280310691))) (q (q (w 0x14e01780051476 0x196287803d1451 0xfcc5a683630699 0x27ac1198057083a) (w 0xe5401f82430866 0x12c5ed8a29091a 0x1d442ce89390a1e 0x2a0c2b2809b010a)) (q (w 0xd2202bc0051476 0x256c02b8067917a 0x1451d808500ca 0x30a414186c680af) (w 0x1ae3d281cf0d1e 0x53410f84e30a45 0x3c02f806302ce 0xf141d287870442)))) (q (q (q (w 0x95c141827f0d8e 0x1d2c03581b903ee 0xfc18688fd0302 0x2141278001000a) (w 0x1e9404d81cf01e6 0x15c1a4822d0206 0x28ec029808500ca 0x3e0178751000a)) (q (w 0x14e00280651475 0x15e51482591271 0x143c0a580f91451 0x1f40398f4d1192) (w 0x14e0028a3b00a6 0x296464e81231b8d 0x143c514803f01f2 0x24544648499057e))) (q (q (w 0x114040807d00e6 0xbc0028a3b14f6 0x25c412c4045801e 0x28a2031c93918e6) (w 0x19608183a50326 0x1f47a68e091701 0x5b201ec03d1c52 0x130c289406b866a)) (q (w 0x2afc6fe826d18c2 0x23941cb838f074e 0x2f245ed844f11b6 0xa4c2b285310096) (w 0x27ac03187390b7a 0x29bc507860f00d6 0xf44ad803f14b2 0x28ec541850f1452))))))))) (q (q (q (q (q (q (q (w 0x10c413406f800a 0x10e16c80f7072a 0xd2c4b8807d1af1 0x37cc239868b04ce) (w 0x236c1cb838f157e 0x12c5e48bdb091a 0x28ec01e895b0aca 0x27ac0318a65000a)) (q (w 0x1bc532861d0086 0xfc52c86a71506 0x28a401e895b0aca 0x10e0028a3b0a1e) (w 0x1ac4f582f100c9 0x29640028a3b14ca 0x12e3d28a29007e 0xf1441383891f91))) (q (q (w 0x27ac0b9828701ee 0xbb40ed8c290d8e 0x1e94025861d0d1e 0x296401e895b0086) (w 0x1142878a29007e 0x28ec0178751001e 0x21463c400f800a 0x2e02021c00f005f)) (q (w 0xde01b807310fa 0x6545aa87750091 0x1df440c86b3072e 0x194c54c8abf06fe) (w 0x11b4446888b111e 0x14944ec85ab1ba2 0xd41a58267006e 0xafc24c812113d6)))) (q (q (q (w 0x245447b895b03a6 0x96401e8a59193a 0x2d2c01f8f2b17ae 0x283c54082af1e1e) (w 0x2a0c2b1811714de 0xd653d80051476 0xcd44c4835114b1 0x1451d8043006f)) (q (w 0x14ac2988056808b 0x232479583488093 0x1c8c10c832d05d6 0x32e41c48a650652) (w 0x1d6c46d8abf1516 0x1ce402289eb0092 0x3c08b8a7b006a 0x28ec54185630086))) (q (q (w 0x48401d4035800a 0x2a04787803d12b6 0x5a2022c0051476 0x1bc24884950a26) (w 0x256c2d5819509e6 0x96401e891511ee 0x23944488a0f17ae 0x2afc12d8df31516)) (q (w 0x45c024875b11b6 0x28ec54185630e72 0x1a9c0228349000a 0x3c0028a3b006a) (w 0xd2c19e40358086 0x1c7c1d283430c92 0xf44ad812113d6 0xabc57f8f0f1696))))) (q (q (q (q (w 0x1dcc08b8a3b1502 0x1401b8a3a808b 0xc47958578806f 0x27ac214834914f6) (w 0x28ec53d8045006e 0x10c0078117000a 0xf47c54031806a 0x3c3c5a583250006)) (q (w 0x1e9451d8a81055e 0x2bcc71480b48007 0xb4c16d82c7068a 0x1e9428c8591051a) (w 0xd642878064806f 0x1bd41748ed305b6 0x4844f58617074a 0xc3a8803712b6))) (q (q (w 0x45c01a80310f4a 0xe0028a3b001e 0xebc3c9812d131d 0x2fc653815c801f) (w 0xbe416583af00b2 0x3a018c3ab0786 0x99411b8939130e 0x7340e481c306be)) (q (w 0xd4c01983c31502 0xfc33a400f8756 0x3c3c5a58d7b00e2 0x28ec54082af15fe) (w 0x4e445d40339506 0xfc52c8c9d1b8e 0x24541a48499057e 0x15944ad800f066a)))) (q (q (q (w 0x1451d85631506 0x351201ac0030abe 0x16c0978329190a 0xc401a89eb0852) (w 0x3c019835f1272 0x1594541895b0756 0x1451d855f0ac6 0x3e53d800306a6)) (q (w 0x14540804d1e1d 0x377c23e84308063 0x7740a180610552 0x6d4020814f0306) (w 0x256c007859d122a 0xfc52c8a3b00a6 0x2140028a811e1e 0x2a0c0188313005e))) (q (q (w 0x17c0fd402f94f6 0x60c1e181430772 0xbc0e68bd70bae 0xd4c04280310626) (w 0x3c3c01f80530006 0x72017c0051502 0x5cc16c8121072a 0x32740e9804f13d6)) (q (w 0x29ec5078a83005e 0x14c4ad800f1476 0x2a04787803f14b2 0x214023401d800a) (w 0x3c3c3cd806d0c92 0x2a0451d82af1696 0x122452a8914805f 0x225459185d508f6)))))) (q (q (q (q (q (w 0x5cc4e580e714ca 0x9f44f5802f193a 0x834292864f0c92 0x2b946bd893900da) (w 0x7472687450f36 0x3c3c5a5803f14b2 0xd4c5378a81055e 0x1451d8a7b0006)) (q (w 0x214033401d801e 0x268a018ca3b005f 0x4846858395066a 0x4140c6403385b2) (w 0x143c2d58a290a4a 0x2a2c13d88f31122 0xe241908499036a 0x210c11283c7122a))) (q (q (w 0x1ef4018803313d6 0x29ec1a9859d1506 0x256c00780051476 0xd7c49c875100a6) (w 0xc201ac003003a 0x741af8939000a 0x2c4e940318006 0x11b405588fd0312)) (q (w 0x1dcc35582b30cf6 0x13f201bca650e36 0xdc62184070986 0x207c1c4885b116e) (w 0x22ec01481ff156a 0xf4409c883510ee 0x2452c8c9d0ca2 0x29bc507803f020a)))) (q (q (q (w 0xd5c0078a7b06a6 0x741af893906ba 0x48416c80350006 0x1451d805312b6) (w 0x28ec1a48031066a 0x31cc02a400f800a 0x3c4f58429074a 0x741af8939006a)) (q (w 0x2d2c015800f8006 0x1451d82af1502 0x6cc0b88316803b 0xa344ad8121072a) (w 0x2a0405d8a590f62 0x158c007800306a6 0xb640028a3b1506 0x347a014c01d066a))) (q (q (w 0x2e2aa81050016 0x2c49c80290075 0x14787800f0f62 0x272c4f5400b9502) (w 0xc94324864f14ca 0x296400e800b1af6 0x2d2c3d880bb00da 0x28ec54082af1e1e)) (q (w 0x3c0018353000a 0xd7c01789388017 0x2c0028a3b0006 0x946e08c54803b) (w 0xf41a44025866a 0x2a8a014c0051476 0xa44ad83950fda 0x1451d801d066a))))) (q (q (q (q (w 0xb5a00eca830016 0xd24014c7fb1f12 0x1451d801d13d6 0x1644055836a803b) (w 0x2ac6ae402b9a56 0xbb461486c701e6 0x94532861d0d1e 0x2964015895b0242)) (q (w 0x8b451d803f020a 0x143d282f113d6 0xd7449c801d0692 0x2c3a8835f06ae) (w 0x28ec0018353001e 0x3e41854003800a 0x92c7a6824d0296 0x3e38a8d0a8017))) (q (q (w 0x3c54187a70601 0x2c4ad819114b2 0x29ec4f580051476 0x292c0348a8106be) (w 0x8d4219400b8006 0x76418485df08de 0x72c1f085c514b2 0xb0c17d84dd1e9a)) (q (w 0x1f5c57b8b1d010a 0x256c47388db11c2 0xb6439c8c5f01a2 0x28ec25e835f13d6) (w 0x2a0429b80ef000a 0x3e0018a4b00d2 0x1e9c00b85850041 0x5c0428114802f)))) (q (q (q (w 0x2c514800f1506 0x292c03480051272 0x1ec5f2400b8006 0x3e00580231e9a) (w 0xd6418281c30425 0x10c42628000802f 0x17b453281dd0b32 0x39c4459831d09fa)) (q (w 0x23d447688ef185e 0x1ce468583950ae2 0x1a454082d91506 0x27ac4ad8121097a) (w 0x5446538d47127e 0x3c51d8a29010a 0x292c002800b0502 0x1e9c00b40018006))) (q (q (w 0xc525800b0002 0x2e3dd80c08003 0x60018a4b0002 0x1bec43a89710351) (w 0x151c50287991b26 0x94c000400f8322 0x2994506800c802f 0x13f449a8df308ee)) (q (w 0xe5c3fb8a9f157e 0x15c456288e711b6 0x29bc5078a8301a2 0x14dc07784bd14f6) (w 0x5c51482af06be 0xb8449c80051476 0x53c08b8e5b12b6 0x4a006c001010a))))))) (q (q (q (q (q (q (w 0x292c00681e10606 0x5c78780010006 0xc525800b000a 0x5fc05881a68003) (w 0x15142578a968017 0x3d3c4638330801b 0x3832006c00d019a 0x12dc1e7801f005a)) (q (w 0x296448a867b05a6 0x3dc0d680a30f02 0x3ac5bf880111ea 0x67c41a883b185e) (w 0x256c0908395156a 0x1ce41af855f100e 0x1eec4608a81002a 0x28ec5378a0f00d2))) (q (q (w 0x292c0008095000a 0x27ac009c9390006 0x2e0058ca6802b 0x52c1d180f50339) (w 0xb4c0284017825e 0x7e2a38f0e803b 0x1e8c45a8f4f037d 0x29640c88a288043)) (q (w 0x404a8c47000e 0x1e53d80031496 0x63c00387a91501 0x8e49c8a830006) (w 0xcc012c0691501 0xc525802312b6 0x1451d8a830002 0x5947c48e5a8047)))) (q (q (q (w 0x292c09785b3013e 0x81c6f9402b8006 0xe5c63788ed0faa 0x2b0c077853718d6) (w 0xa45408a2906be 0x2545378a0f00d2 0xb60018a4b0002 0x1451d8a830ae2)) (q (w 0x27ac015895b005f 0x24e448a8a7b0046 0x2cc5cd819c8057 0xc609783a30296) (w 0xc52580358b06 0x256c0168a82806f 0x157c01189eb006e 0x24e448a8a7b0056))) (q (q (w 0x8a406a819c8047 0xc42c1812f0746 0x1c4f5802f12b6 0x24e4011801f1502) (w 0x2a0c0018a4b000a 0x329a003ca7b122a 0x61c7c481511c52 0x4047a6800a803f)) (q (w 0x102c2288a648017 0x8e5378a0f07fa 0x2b6407481a511cd 0xfd452c807703a6) (w 0x3e2400d8023085a 0x52c08b81271e9a 0x44c514849d0016 0x2a0400f85250a92))))) (q (q (q (q (w 0x404a8a6f00d2 0x29ec0028a3b1506 0x2e4f580031496 0x6e00180251495) (w 0xfb45cb81ed14c9 0x262473a8a59104e 0xc5258001012a 0x874532401f80e6)) (q (w 0x283c1f681ed085a 0x7ac213402394de 0x8c52c80770ca2 0x1cc00f835706ba) (w 0x29bc50780e5194e 0x404a80051476 0x292c0048a29094e 0x1b9407140098006))) (q (q (w 0x3e247a6821502b6 0x18642df843300fa 0xcec151401f8002 0x7c532820108a2) (w 0x28ec5378a0f07da 0x129c0008095000a 0x7e00480031496 0x43c0ad81a10e79)) (q (w 0x2400f8a591312 0x2c2af88070a9a 0x27ac00d803312b6 0x28ec5418001012a) (w 0xc5258a7b000a 0x31cc65383b08013 0xafc00380091c4e 0x1e48a800114f6)))) (q (q (q (w 0x18a47a482cd03dd 0x21c426e85c314b2 0x443ae8eaf105e 0x19b429284bd01de) (w 0x4c4038b351452 0x25416c82550f76 0x24e41af8a3b0002 0x1c06e8a810e72)) (q (w 0x2a0c00280031496 0x27ac01a82548017 0x1c0018a4b0016 0xc0348a4a8017) (w 0x105c0148014803f 0x7c53687bb0b36 0xc525800b04aa 0x2e00380051506))) (q (q (w 0x5600182551495 0x5440387bb0fe1 0xc525800b0962 0xa6c3664015800e) (w 0x17ac53280a51f46 0x20ac47a84fd0f02 0x20d441d8c2f1ce2 0x4841ca8ab5097a)) (q (w 0x1aa42cd89eb1452 0x95453687bb06aa 0x1ce400a895b0ae2 0x1c00587651502) (w 0xc5258001012a 0x1e0028a3b1506 0xff430c81fd14c9 0x13741f0842d0866)))))) (q (q (q (q (q (w 0x3bc29b8c6f10e2 0x29640c88a29097a 0x7c540835f1312 0x2545378a0f1272) (w 0x1451d8a830002 0x2040018a4b0966 0x2e8a005ca7b000e 0xac404980ed1e9a)) (q (w 0x20425980170012 0x2c0018a4b000e 0xcc12e89ea8013 0x2c00d800912b6) (w 0x1451d8a830002 0x201a004c0070102 0x9541e78d3708ce 0x1c00480810966))) (q (q (w 0x28a2005c0031496 0x256c1ca8013032e 0x404a89eb0016 0x28ec54180031496) (w 0x7449c8009000a 0xc52580070012 0x30bc47a8d0a800f 0x404a8395156a)) (q (w 0x292c00480dd1502 0x2a0c005895b0006 0x27aa005c0051476 0x24003800b06aa) (w 0x292a003c0031496 0x2600380031856 0x1f5418c803902f9 0x20bc1c58aa10f8e)))) (q (q (q (w 0x14dc0088197104e 0xd7c51484bd01de 0x1a43d38a810602 0x283c4f582d90242) (w 0x2540028a3b14de 0x1c0018a4b0002 0x3c787400b8362 0x9e4105400f9496)) (q (w 0x1e9c1e583c70e22 0x256c005800f074a 0x292c00289150012 0x24e400380010006) (w 0x31402e842c8003 0x105c233845f0172 0x343d38a97019a 0x5d400480810966))) (q (q (w 0x1c0018a4b0002 0x2be470981128003 0x153454b40098f4e 0x40048f4f094e) (w 0x600380031496 0x4396800b12b5 0x260018a4b000e 0x2421483a500a9)) (q (w 0x147318f4f0cda 0x292c00380010f46 0x275a002c9390006 0x2e404b874300c2) (w 0x105c7a7846708be 0x8459a81bf02ea 0x12c400289150102 0x1c00087a30e5a))))) (q (w 0x398a002c0031496 0x1e8c0028b351ea6 0xc52580070002 0x270032) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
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
  intro h44 h58 h59 h60 h64 h76 h80 h92 h96 h100
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3465,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z945,Z4089,Z945,Z945⟩,Z1783,Z2642⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3733,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u85 Z1108 85),(R Z4165 u60 60),(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u101 Z1995 101),Z2813⟩,⟨⟨(R u76 Z496 76),Z3901,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1320,Z2211,(R u121 Z2974 121)⟩,⟨⟨Z715,Z4002,Z715,Z715⟩,Z1544,Z2416,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3530,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z988,Z4117,Z988,Z988⟩,(R u100 Z1850 100),(R u100 Z2681 100)⟩,⟨⟨(R Z298 u69 69),Z3783,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1159 85),(R u100 Z2044 100),Z2855⟩,⟨⟨Z531,Z3943,Z531,Z531⟩,Z1381,(R u101 Z2320 101),(R u121 Z3039 121)⟩,⟨⟨Z763,Z4020,Z763,Z763⟩,(R u96 Z1584 96),Z2437,(R u96 Z3297 96)⟩⟩,⟨⟨⟨Z88,Z3593,Z88,Z88⟩,⟨Z1016,Z4133,Z1016,Z1016⟩,(R u101 Z1895 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z386,Z3830,Z386,Z386⟩,(R Z1203 u32 32),(R u57 Z2074 57),Z2900⟩,⟨⟨Z558,Z3962,Z558,Z558⟩,(R u85 Z1475 85),Z2362,(R u57 Z3118 57)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4039,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u96 Z1647 96),Z2541,Z3318⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3665,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1069 85),Z4149,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u101 Z1937 101),Z2778⟩,⟨⟨(R u65 Z450 65),Z3876,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1251 57),Z2152,(R u121 Z2931 121)⟩,⟨⟨Z650,Z3981,Z650,Z650⟩,Z1520,Z2385,Z3199⟩,⟨⟨Z922,Z4057,Z922,Z922⟩,Z1712,Z2591,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3508,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z957,Z4094,Z957,Z957⟩,(R u100 Z1796 100),Z2646⟩,⟨⟨Z258,Z3756,Z258,Z258⟩,(R u85 Z1112 85),(R u101 Z1999 101),Z2824⟩,⟨⟨(R u76 Z500 76),Z3907,(R u76 Z500 76),(R u76 Z500 76)⟩,(R Z1335 u92 92),(R Z2219 u108 108),(R u121 Z2978 121)⟩,⟨⟨(R Z720 u80 80),Z4007,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1553,Z2421,Z3258⟩⟩,⟨⟨⟨Z61,Z3564,Z61,Z61⟩,⟨Z994,(R Z4121 u60 60),Z994,Z994⟩,(R u100 Z1863 100),(R u100 Z2685 100)⟩,⟨⟨Z331,Z3789,Z331,Z331⟩,(R u85 Z1169 85),(R u100 Z2049 100),Z2863⟩,⟨⟨(R u76 Z541 76),Z3950,(R u76 Z541 76),(R u76 Z541 76)⟩,(R Z1388 u92 92),Z2335,Z3089⟩,⟨⟨(R Z773 u80 80),Z4025,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u96 Z1588 96),(R u44 Z2453 44),Z3301⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3613,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1036 u92 92),Z4137,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z404 u80 80),Z3835,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u96 Z1219 96),(R u121 Z2096 121),Z2908⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z3967,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,(R u85 Z1487 85),Z2368,(R u121 Z3138 121)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4043,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u96 (R Z1656 u80 80) 96),(R Z2562 u58 58),Z3325⟩⟩,⟨⟨⟨Z153,Z3707,Z153,Z153⟩,⟨(R u21 Z1077 21),Z4153,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u101 Z1941 101),Z2793⟩,⟨⟨Z469,Z3880,Z469,Z469⟩,(R u121 Z1274 121),(R Z2166 u108 108),(R u121 Z2935 121)⟩,⟨⟨(R Z666 u69 69),Z3985,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u96 Z1529 96),Z2391,Z3206⟩,⟨⟨Z927,Z4061,Z927,Z927⟩,(R Z1735 u36 36),Z2598,Z3407⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3514,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z971,(R Z4098 u60 60),Z971,Z971⟩,(R u100 Z1800 100),Z2654⟩,⟨⟨(R Z270 u5 5),Z3762,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1133 21),Z2020,Z2838⟩,⟨⟨Z504,Z3913,Z504,Z504⟩,(R Z1340 u92 92),Z2276,(R u121 Z2982 121)⟩,⟨⟨Z734,(R Z4011 u60 60),Z734,Z734⟩,Z1570,Z2428,Z3262⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3570,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1003,Z4125,Z1003,Z1003⟩,(R (R u100 Z1869 100) u108 108),(R u100 Z2689 100)⟩,⟨⟨Z344,Z3817,Z344,Z344⟩,Z1182,(R u100 Z2054 100),(R Z2883 u64 64)⟩,⟨⟨(R u76 Z545 76),Z3954,(R u76 Z545 76),(R u76 Z545 76)⟩,(R Z1392 u92 92),Z2345,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨Z779,Z4029,Z779,Z779⟩,Z1596,Z2475,(R u96 Z3305 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3637,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4141,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u37 Z1908 37),Z2764⟩,⟨⟨Z429,Z3841,Z429,Z429⟩,(R u96 Z1226 96),(R u121 Z2109 121),(R u57 Z2923 57)⟩,⟨⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z3972,(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108)⟩,Z1496,Z2372,Z3158⟩,⟨⟨Z897,(R Z4047 u60 60),Z897,Z897⟩,(R u37 (R u1 Z1666 1) 37),(R Z2567 u58 58),Z3331⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3713,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u21 Z1085 21),(R Z4157 u60 60),(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u37 Z1960 37),Z2797⟩,⟨⟨Z479,Z3884,Z479,Z479⟩,Z1299,(R u44 Z2172 44),(R u121 Z2939 121)⟩,⟨⟨Z677,Z3992,Z677,Z677⟩,Z1536,Z2401,Z3210⟩,⟨⟨Z931,Z4081,Z931,Z931⟩,(R u100 Z1752 100),(R Z2616 u59 59),Z3451⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3521,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z982,Z4102,Z982,Z982⟩,Z1810,(R u100 Z2676 100)⟩,⟨⟨Z288,Z3776,Z288,Z288⟩,Z1154,Z2031,Z2842⟩,⟨⟨Z524,Z3917,Z524,Z524⟩,(R Z1365 u59 59),(R u101 Z2310 101),(R u121 Z3029 121)⟩,⟨⟨Z746,Z4015,Z746,Z746⟩,(R Z1577 u32 32),Z2433,Z3293⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3577,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1012,Z4129,Z1012,Z1012⟩,(R u101 Z1890 101),(R u100 Z2693 100)⟩,⟨⟨(R Z352 u69 69),Z3826,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1194,Z2061,Z2891⟩,⟨⟨Z551,(R Z3958 u60 60),Z551,Z551⟩,(R (R (R Z1420 u12 12) u32 32) u60 60),Z2356,(R u57 Z3106 57)⟩,⟨⟨Z830,Z4033,Z830,Z830⟩,Z1605,(R (R Z2487 u80 80) u108 108),(R u96 Z3309 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3645,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1064 85),(R Z4145 u60 60),(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u101 Z1933 101),Z2768⟩,⟨⟨(R u65 Z441 65),Z3868,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1239 57),(R u44 Z2132 44),(R u57 Z2927 57)⟩,⟨⟨Z622,Z3977,Z622,Z622⟩,Z1510,Z2377,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z903,Z4052,Z903,Z903⟩,(R u101 (R u65 Z1692 65) 101),Z2583,Z3341⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3719,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u85 Z1104 85),Z4161,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u101 Z1985 101),Z2804⟩,⟨⟨(R u76 Z489 76),Z3897,(R u76 Z489 76),(R u76 Z489 76)⟩,(R Z1312 u58 58),(R u44 Z2179 44),(R u121 Z2943 121)⟩,⟨⟨Z694,Z3998,Z694,Z694⟩,(R u96 Z1540 96),Z2412,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z936,Z4085,Z936,Z936⟩,Z1758,Z2626,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3467,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z946,Z4090,Z946,Z946⟩,Z1785,Z2643⟩,⟨⟨(R u100 Z186 100),Z3735,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u85 Z1109 85),(R Z4166 u60 60),(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u101 Z1996 101),Z2814⟩,⟨⟨(R u76 Z497 76),Z3902,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1331,Z2214,(R u121 Z2975 121)⟩,⟨⟨Z716,Z4003,Z716,Z716⟩,Z1545,Z2417,Z3245⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3539,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z989,Z4118,Z989,Z989⟩,(R u100 Z1854 100),Z2682⟩,⟨⟨Z305,Z3784,Z305,Z305⟩,(R u85 Z1166 85),Z2045,Z2856⟩,⟨⟨Z532,Z3944,Z532,Z532⟩,Z1384,Z2325,(R u121 Z3040 121)⟩,⟨⟨Z768,Z4021,Z768,Z768⟩,(R u96 Z1585 96),(R u44 Z2440 44),Z3298⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3598,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1022,Z4134,Z1022,Z1022⟩,(R u101 Z1896 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z400 u80 80),Z3831,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u96 Z1213 96),(R u57 Z2076 57),Z2901⟩,⟨⟨Z564,Z3963,Z564,Z564⟩,(R u85 Z1478 85),Z2365,(R u57 Z3124 57)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4040,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2547,Z3321⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3668,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1073 85),Z4150,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u101 Z1938 101),Z2790⟩,⟨⟨Z455,Z3877,Z455,Z455⟩,(R u121 Z1265 121),Z2161,(R u121 Z2932 121)⟩,⟨⟨Z651,Z3982,Z651,Z651⟩,(R Z1521 u32 32),Z2388,Z3200⟩,⟨⟨Z923,Z4058,Z923,Z923⟩,Z1729,Z2592,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3509,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z967,Z4095,Z967,Z967⟩,(R u100 Z1797 100),Z2647⟩,⟨⟨Z261,Z3758,Z261,Z261⟩,Z1129,(R u101 Z2000 101),Z2829⟩,⟨⟨(R u76 Z501 76),Z3908,(R u76 Z501 76),(R u76 Z501 76)⟩,(R Z1336 u92 92),(R Z2220 u108 108),(R u121 Z2979 121)⟩,⟨⟨(R Z721 u80 80),Z4008,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1565,Z2425,Z3259⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z995,Z4122,Z995,Z995⟩,(R (R u100 Z1865 100) u108 108),Z2686⟩,⟨⟨Z334,Z3791,Z334,Z334⟩,(R u85 Z1170 85),(R u100 Z2050 100),(R Z2880 u64 64)⟩,⟨⟨(R u76 Z542 76),Z3951,(R u76 Z542 76),(R u76 Z542 76)⟩,(R Z1389 u92 92),Z2341,(R Z3099 u108 108)⟩,⟨⟨(R Z774 u80 80),Z4026,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u96 Z1589 96),(R Z2459 u64 64),Z3302⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3620,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1039 u92 92),(R Z4138 u60 60),(R Z1039 u92 92),(R Z1039 u92 92)⟩,Z1905,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z405 u80 80),Z3837,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u96 Z1222 96),(R u121 Z2100 121),Z2909⟩,⟨⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),Z3968,(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108)⟩,(R u85 Z1488 85),Z2369,(R u121 Z3143 121)⟩,⟨⟨Z883,Z4044,Z883,Z883⟩,(R u96 (R (R Z1657 u80 80) u92 92) 96),(R Z2563 u58 58),Z3327⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3708,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u21 Z1078 21),Z4154,(R u21 Z1078 21),(R u21 Z1078 21)⟩,Z1957,Z2794⟩,⟨⟨Z476,Z3881,Z476,Z476⟩,(R u121 Z1277 121),(R Z2167 u108 108),(R u121 Z2936 121)⟩,⟨⟨(R Z669 u69 69),Z3986,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u96 Z1530 96),Z2392,Z3207⟩,⟨⟨Z928,(R Z4062 u60 60),Z928,Z928⟩,(R u100 Z1749 100),Z2606,Z3408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3515,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z972,Z4099,Z972,Z972⟩,(R u100 Z1801 100),Z2660⟩,⟨⟨Z284,Z3763,Z284,Z284⟩,(R u21 Z1140 21),Z2025,Z2839⟩,⟨⟨Z505,Z3914,Z505,Z505⟩,Z1341,Z2299,(R u121 Z3026 121)⟩,⟨⟨Z735,(R Z4012 u60 60),Z735,Z735⟩,Z1571,Z2430,Z3263⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1007,Z4126,Z1007,Z1007⟩,(R (R u100 Z1870 100) u108 108),(R u100 Z2690 100)⟩,⟨⟨(R Z348 u69 69),Z3820,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1188,(R u100 Z2055 100),(R Z2884 u64 64)⟩,⟨⟨(R u76 Z546 76),Z3955,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1393,Z2346,(R (R Z3103 u92 92) u108 108)⟩,⟨⟨Z781,Z4030,Z781,Z781⟩,Z1597,(R (R Z2483 u80 80) u108 108),(R u96 Z3306 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1060 85),Z4142,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u37 Z1909 37),Z2765⟩,⟨⟨(R u65 Z434 65),Z3854,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u96 Z1228 96),Z2117,(R u57 Z2924 57)⟩,⟨⟨Z618,Z3973,Z618,Z618⟩,Z1500,Z2373,Z3167⟩,⟨⟨Z898,Z4048,Z898,Z898⟩,(R u37 (R u1 Z1672 1) 37),Z2577,Z3333⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3715,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u21 Z1086 21),Z4158,(R u21 Z1086 21),(R u21 Z1086 21)⟩,(R u37 Z1961 37),Z2799⟩,⟨⟨(R Z481 u12 12),Z3885,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1300,(R u44 Z2174 44),(R u121 Z2940 121)⟩,⟨⟨Z679,Z3995,Z679,Z679⟩,(R u96 Z1537 96),Z2402,Z3211⟩,⟨⟨Z932,Z4082,Z932,Z932⟩,(R u100 Z1753 100),Z2617,Z3454⟩⟩⟩,⟨⟨⟨⟨Z35,Z3522,Z35,Z35⟩,⟨Z983,Z4114,Z983,Z983⟩,Z1811,Z2678⟩,⟨⟨Z289,Z3778,Z289,Z289⟩,(R u85 Z1156 85),(R Z2034 u36 36),Z2849⟩,⟨⟨Z528,Z3940,Z528,Z528⟩,(R Z1366 u59 59),(R u101 Z2311 101),(R u121 Z3036 121)⟩,⟨⟨Z747,Z4016,Z747,Z747⟩,(R u96 Z1580 96),Z2434,(R u96 Z3294 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3578,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1013,(R Z4130 u60 60),Z1013,Z1013⟩,(R u101 Z1891 101),Z2695⟩,⟨⟨Z353,Z3827,Z353,Z353⟩,Z1195,Z2064,Z2892⟩,⟨⟨Z554,Z3959,Z554,Z554⟩,(R u21 Z1449 21),Z2358,(R u57 Z3111 57)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4034,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u96 Z1634 96),Z2488,(R u96 Z3310 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1065 85),Z4146,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R u101 Z1934 101),Z2770⟩,⟨⟨(R u65 Z443 65),Z3873,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1242 57),Z2135,(R u57 Z2928 57)⟩,⟨⟨Z645,(R Z3978 u60 60),Z645,Z645⟩,Z1517,Z2379,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z906,Z4054,Z906,Z906⟩,(R u101 (R u65 Z1698 65) 101),Z2588,Z3351⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3721,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u85 Z1105 85),(R Z4162 u60 60),(R u85 Z1105 85),(R u85 Z1105 85)⟩,(R u101 Z1986 101),Z2806⟩,⟨⟨Z491,Z3898,Z491,Z491⟩,(R Z1313 u58 58),Z2188,(R u121 Z2944 121)⟩,⟨⟨Z696,Z3999,Z696,Z696⟩,(R u96 Z1541 96),Z2413,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z941,Z4086,Z941,Z941⟩,Z1763,Z2627,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3488,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z954,Z4092,Z954,Z954⟩,(R Z1787 u36 36),Z2644⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z3737,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨(R u85 Z1110 85),Z4167,(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R u101 Z1997 101),Z2815⟩,⟨⟨(R u76 Z498 76),Z3904,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1332,(R Z2217 u108 108),(R u121 Z2976 121)⟩,⟨⟨(R Z718 u80 80),Z4004,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1546,Z2418,Z3246⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3545,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z990,Z4119,Z990,Z990⟩,(R u100 Z1856 100),(R u100 Z2683 100)⟩,⟨⟨Z308,Z3786,Z308,Z308⟩,(R u85 Z1167 85),Z2046,Z2858⟩,⟨⟨(R Z534 u12 12),Z3945,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1385,Z2329,(R u121 Z3041 121)⟩,⟨⟨(R Z771 u80 80),Z4023,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u96 Z1586 96),(R u44 Z2446 44),(R u96 Z3299 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3602,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1028,Z4135,Z1028,Z1028⟩,(R u101 Z1898 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z401 u80 80),Z3832,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u96 Z1216 96),(R u57 Z2083 57),Z2904⟩,⟨⟨(R u76 Z593 76),Z3964,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u85 Z1481 85),Z2366,(R u121 Z3132 121)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4041,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u96 (R Z1654 u92 92) 96),Z2551,Z3322⟩⟩,⟨⟨⟨Z139,Z3670,Z139,Z139⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z4151 u60 60),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u101 Z1939 101),Z2791⟩,⟨⟨Z459,Z3878,Z459,Z459⟩,(R u121 Z1268 121),(R Z2164 u108 108),(R u121 Z2933 121)⟩,⟨⟨Z657,Z3983,Z657,Z657⟩,(R Z1524 u32 32),Z2389,Z3204⟩,⟨⟨Z924,Z4059,Z924,Z924⟩,Z1732,Z2593,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3510,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,Z4096,Z969,Z969⟩,(R u100 Z1798 100),Z2648⟩,⟨⟨Z262,Z3759,Z262,Z262⟩,(R u21 Z1130 21),Z2011,Z2832⟩,⟨⟨Z502,Z3910,Z502,Z502⟩,(R Z1337 u92 92),(R Z2221 u108 108),(R u121 Z2980 121)⟩,⟨⟨(R Z723 u80 80),Z4009,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1566,Z2426,Z3260⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3568,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z997,Z4123,Z997,Z997⟩,(R (R u100 Z1866 100) u108 108),(R u100 Z2687 100)⟩,⟨⟨Z335,Z3792,Z335,Z335⟩,(R u85 Z1171 85),Z2051,(R Z2881 u64 64)⟩,⟨⟨(R u76 Z543 76),Z3952,(R u76 Z543 76),(R u76 Z543 76)⟩,(R Z1390 u92 92),Z2342,(R Z3100 u92 92)⟩,⟨⟨(R Z775 u80 80),Z4027,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1592,Z2464,(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3632,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1040 u92 92),Z4139,(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u37 Z1906 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z406,Z3839,Z406,Z406⟩,(R u96 Z1223 96),(R u121 Z2102 121),Z2910⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z3970,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,(R u85 Z1490 85),Z2370,(R u121 Z3144 121)⟩,⟨⟨Z894,Z4045,Z894,Z894⟩,(R u96 (R (R Z1658 u80 80) u92 92) 96),(R Z2565 u58 58),Z3328⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3710,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u21 Z1080 21),Z4155,(R u21 Z1080 21),(R u21 Z1080 21)⟩,Z1958,Z2795⟩,⟨⟨Z477,Z3882,Z477,Z477⟩,(R u121 Z1280 121),(R Z2169 u108 108),(R u121 Z2937 121)⟩,⟨⟨(R Z670 u69 69),Z3990,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1532,Z2394,Z3208⟩,⟨⟨Z929,Z4063,Z929,Z929⟩,(R u100 Z1750 100),Z2610,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3517,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z979,Z4100,Z979,Z979⟩,Z1808,Z2674⟩,⟨⟨Z286,Z3764,Z286,Z286⟩,(R u21 Z1142 21),Z2026,Z2840⟩,⟨⟨Z510,(R Z3915 u60 60),Z510,Z510⟩,(R Z1363 u59 59),(R u101 Z2304 101),(R u121 Z3027 121)⟩,⟨⟨Z736,Z4013,Z736,Z736⟩,Z1572,Z2431,Z3291⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3574,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1010,Z4127,Z1010,Z1010⟩,(R u37 (R Z1888 u5 5) 37),Z2691⟩,⟨⟨(R Z349 u69 69),Z3823,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1189,(R u100 Z2056 100),(R Z2885 u64 64)⟩,⟨⟨(R u76 Z547 76),Z3956,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1396,Z2347,(R (R Z3104 u92 92) u108 108)⟩,⟨⟨Z786,(R Z4031 u60 60),Z786,Z786⟩,Z1598,(R (R Z2484 u80 80) u108 108),Z3307⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1061 85),Z4143,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R u37 Z1911 37),Z2766⟩,⟨⟨(R u65 Z437 65),Z3861,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1231,(R u44 Z2128 44),(R u57 Z2925 57)⟩,⟨⟨Z619,Z3974,Z619,Z619⟩,Z1506,Z2374,Z3178⟩,⟨⟨Z899,Z4049,Z899,Z899⟩,(R u37 (R u1 Z1677 1) 37),Z2579,Z3337⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3716,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1102,Z4159,Z1102,Z1102⟩,(R u37 Z1969 37),Z2802⟩,⟨⟨(R u76 Z486 76),Z3886,(R u76 Z486 76),(R u76 Z486 76)⟩,(R Z1310 u58 58),(R u44 Z2175 44),(R u121 Z2941 121)⟩,⟨⟨Z681,Z3996,Z681,Z681⟩,(R u96 Z1538 96),Z2409,Z3226⟩,⟨⟨Z933,Z4083,Z933,Z933⟩,(R u100 Z1754 100),(R Z2618 u59 59),Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3524,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z984,Z4115,Z984,Z984⟩,Z1817,(R u100 Z2679 100)⟩,⟨⟨Z290,Z3780,Z290,Z290⟩,(R u85 Z1157 85),(R u100 Z2042 100),Z2850⟩,⟨⟨Z529,Z3941,Z529,Z529⟩,(R Z1367 u59 59),(R u101 Z2313 101),(R u121 Z3037 121)⟩,⟨⟨Z748,Z4017,Z748,Z748⟩,(R u96 Z1582 96),Z2435,Z3295⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3579,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1014,Z4131,Z1014,Z1014⟩,(R u101 Z1892 101),Z2700⟩,⟨⟨Z379,Z3828,Z379,Z379⟩,Z1198,(R u57 Z2067 57),Z2895⟩,⟨⟨Z556,Z3960,Z556,Z556⟩,(R u21 Z1462 21),Z2359,(R u57 Z3112 57)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4036,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u96 Z1636 96),(R u57 Z2490 57),Z3311⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1066 85),Z4147,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u101 Z1935 101),Z2771⟩,⟨⟨(R u65 Z446 65),Z3874,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u57 Z1245 57),(R Z2142 u58 58),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z647,Z3979,Z647,Z647⟩,Z1518,Z2380,(R Z3183 u58 58)⟩,⟨⟨Z920,Z4055,Z920,Z920⟩,(R u101 (R u65 Z1703 65) 101),Z2589,Z3372⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3722,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u85 Z1106 85),Z4163,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u101 Z1987 101),Z2811⟩,⟨⟨Z492,Z3899,Z492,Z492⟩,(R Z1314 u58 58),(R Z2196 u59 59),(R u121 Z2945 121)⟩,⟨⟨Z697,Z4000,Z697,Z697⟩,(R u96 Z1542 96),Z2414,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z943,Z4087,Z943,Z943⟩,Z1765,Z2630,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3501,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z956,Z4093,Z956,Z956⟩,(R Z1788 u36 36),Z2645⟩,⟨⟨Z247,Z3739,Z247,Z247⟩,(R u85 Z1111 85),(R u101 Z1998 101),Z2823⟩,⟨⟨(R u76 Z499 76),Z3905,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1333,(R Z2218 u108 108),(R u121 Z2977 121)⟩,⟨⟨(R Z719 u80 80),Z4006,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1551,Z2420,Z3257⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3563,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z991,Z4120,Z991,Z991⟩,(R u100 Z1860 100),Z2684⟩,⟨⟨Z309,Z3787,Z309,Z309⟩,(R u85 Z1168 85),(R u100 Z2048 100),Z2859⟩,⟨⟨(R u76 Z539 76),Z3947,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1386,Z2332,Z3083⟩,⟨⟨(R Z772 u80 80),Z4024,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u96 Z1587 96),(R u44 Z2448 44),(R u96 Z3300 96)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3610,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1034,Z4136,Z1034,Z1034⟩,(R u101 Z1901 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z403 u80 80),Z3833,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u96 Z1217 96),(R u121 Z2093 121),Z2907⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z3965,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,(R u85 Z1482 85),Z2367,(R u121 Z3137 121)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4042,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2560,Z3323⟩⟩,⟨⟨⟨Z141,Z3689,Z141,Z141⟩,⟨Z1076,Z4152,Z1076,Z1076⟩,(R u101 Z1940 101),Z2792⟩,⟨⟨Z465,Z3879,Z465,Z465⟩,(R u121 Z1271 121),(R Z2165 u108 108),(R u121 Z2934 121)⟩,⟨⟨(R Z665 u69 69),Z3984,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u96 Z1527 96),Z2390,Z3205⟩,⟨⟨Z925,Z4060,Z925,Z925⟩,(R Z1734 u36 36),Z2594,Z3405⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3512,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,(R Z4097 u60 60),Z970,Z970⟩,(R u100 Z1799 100),Z2651⟩,⟨⟨Z267,Z3761,Z267,Z267⟩,(R u21 Z1131 21),Z2019,Z2837⟩,⟨⟨Z503,Z3911,Z503,Z503⟩,(R Z1338 u92 92),(R u44 Z2224 44),(R u121 Z2981 121)⟩,⟨⟨Z724,Z4010,Z724,Z724⟩,Z1569,Z2427,Z3261⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3569,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1000,Z4124,Z1000,Z1000⟩,(R (R u100 Z1868 100) u108 108),Z2688⟩,⟨⟨Z343,Z3810,Z343,Z343⟩,Z1180,Z2052,Z2882⟩,⟨⟨(R u76 Z544 76),Z3953,(R u76 Z544 76),(R u76 Z544 76)⟩,(R Z1391 u92 92),Z2343,(R (R Z3101 u92 92) u108 108)⟩,⟨⟨Z776,Z4028,Z776,Z776⟩,Z1595,Z2469,Z3304⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3635,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1041 u92 92),Z4140,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u37 Z1907 37),Z2753⟩,⟨⟨(R u1 Z408 1),Z3840,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u96 Z1225 96),(R u121 Z2106 121),Z2911⟩,⟨⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),Z3971,(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108)⟩,(R u85 Z1493 85),Z2371,Z3155⟩,⟨⟨Z896,Z4046,Z896,Z896⟩,Z1659,(R Z2566 u58 58),Z3330⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3712,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u21 Z1081 21),(R Z4156 u60 60),(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u37 Z1959 37),Z2796⟩,⟨⟨Z478,Z3883,Z478,Z478⟩,Z1288,Z2170,(R u121 Z2938 121)⟩,⟨⟨Z671,Z3991,Z671,Z671⟩,Z1533,Z2400,Z3209⟩,⟨⟨Z930,Z4064,Z930,Z930⟩,(R u100 Z1751 100),(R Z2615 u59 59),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3519,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z980,Z4101,Z980,Z980⟩,Z1809,Z2675⟩,⟨⟨Z287,Z3775,Z287,Z287⟩,(R u21 Z1144 21),Z2027,Z2841⟩,⟨⟨Z512,Z3916,Z512,Z512⟩,(R Z1364 u59 59),(R u101 Z2307 101),(R u121 Z3028 121)⟩,⟨⟨Z740,Z4014,Z740,Z740⟩,Z1573,Z2432,Z3292⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1011,Z4128,Z1011,Z1011⟩,(R u101 Z1889 101),(R u100 Z2692 100)⟩,⟨⟨(R Z350 u69 69),Z3825,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1192,Z2057,Z2888⟩,⟨⟨(R u76 Z548 76),Z3957,(R u76 Z548 76),(R u76 Z548 76)⟩,(R (R (R Z1419 u12 12) u32 32) u60 60),Z2348,Z3105⟩,⟨⟨Z792,Z4032,Z792,Z792⟩,Z1599,(R (R Z2486 u80 80) u108 108),(R u96 Z3308 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3644,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1062 85),Z4144,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u101 Z1932 101),Z2767⟩,⟨⟨(R u65 Z440 65),Z3866,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1235,(R u44 Z2130 44),(R u57 Z2926 57)⟩,⟨⟨Z621,Z3976,Z621,Z621⟩,Z1507,Z2375,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z901,Z4051,Z901,Z901⟩,(R u37 (R u1 Z1678 1) 37),Z2580,Z3339⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3718,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u85 Z1103 85),Z4160,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u37 Z1970 37),Z2803⟩,⟨⟨(R u76 Z488 76),Z3896,(R u76 Z488 76),(R u76 Z488 76)⟩,(R Z1311 u58 58),(R u44 Z2177 44),(R u121 Z2942 121)⟩,⟨⟨Z687,Z3997,Z687,Z687⟩,(R u96 Z1539 96),Z2411,Z3231⟩,⟨⟨Z934,Z4084,Z934,Z934⟩,Z1755,(R Z2619 u59 59),Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3525,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z985,Z4116,Z985,Z985⟩,(R u100 Z1848 100),Z2680⟩,⟨⟨Z291,Z3782,Z291,Z291⟩,(R u85 Z1158 85),(R u100 Z2043 100),Z2853⟩,⟨⟨Z530,Z3942,Z530,Z530⟩,Z1378,(R u101 Z2317 101),(R u121 Z3038 121)⟩,⟨⟨Z749,Z4018,Z749,Z749⟩,(R u96 Z1583 96),(R u44 Z2436 44),Z3296⟩⟩,⟨⟨⟨Z87,Z3587,Z87,Z87⟩,⟨Z1015,Z4132,Z1015,Z1015⟩,(R u101 Z1894 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z382,Z3829,Z382,Z382⟩,Z1201,(R u57 Z2070 57),Z2897⟩,⟨⟨Z557,Z3961,Z557,Z557⟩,Z1470,Z2361,(R u57 Z3117 57)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4037,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u96 Z1641 96),(R u121 Z2516 121),Z3317⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3663,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u85 Z1068 85),Z4148,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u101 Z1936 101),Z2777⟩,⟨⟨(R u65 Z447 65),Z3875,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 Z1248 57),Z2150,(R u121 Z2930 121)⟩,⟨⟨Z648,Z3980,Z648,Z648⟩,Z1519,Z2382,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z921,Z4056,Z921,Z921⟩,(R u101 (R u65 Z1704 65) 101),Z2590,Z3380⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3724,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u85 Z1107 85),Z4164,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u101 Z1988 101),Z2812⟩,⟨⟨Z495,Z3900,Z495,Z495⟩,Z1319,Z2209,(R u121 Z2973 121)⟩,⟨⟨Z704,Z4001,Z704,Z704⟩,Z1543,Z2415,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z944,Z4088,Z944,Z944⟩,Z1782,Z2641,Z3464⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
